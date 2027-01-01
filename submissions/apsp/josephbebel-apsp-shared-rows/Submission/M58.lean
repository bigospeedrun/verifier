module

public import Mathlib
public import Submission.M19
public import Submission.M25
public import Submission.M26
public import Submission.M76
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/Basic.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/CATZero.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/TangentRay.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/TangentCone.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/ConeData.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/CATZeroFurther.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/PriceLimit.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/PriceBlowup.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Analysis/AffineBernstein/SphereIsometry.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/WidthSphere.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/GeometricAction.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/FiniteLaw.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/MetricHexagon.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/MetricProduct.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/MetricLimitPrice.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/MacroCertificate.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/MacroCycle.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/Template.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/CoreFan.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/ConditionalStar.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/Graph.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/GraphAction.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/Random.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/Moment.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/GenericTable.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/Candidate.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/Budget.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/StarBudget.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/Conditioning.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/Chernoff.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/OrbitLimit.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/GraphLimit.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/CyclicLink.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/LinkApex.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/FanApex.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/WeightedCoincidence.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/SeparatorRecursion.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/SeparatorBudget.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/SeparatorDecomposition.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/SeparatorCutoff.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/PlanarPartitionBridge.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/BalancedGrouping.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/SeparatorGrouping.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/ConnectedLevels.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/SeparatorComponents.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/GraphSeparatorTransfer.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/BFSLevels.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/AnnularSeparator.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/FiniteFlatFacets.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

section

@[expose] public section


namespace OAI



section

section

/-!
Finite complexes are standard barycentric realizations of finite abstract
simplicial complexes. Area-counted elementary edge homotopies encode the
usual triangular disk diagrams, allowing spurs and collapsed edges. Null edge
loops (equivalently closed lifts to the universal cover) are those admitting
such a disk, without any area bound. Asphericity is vanishing of all higher
homotopy groups of this finite polyhedron. The CAT conditions use the standard
squared-distance / hyperbolic-cosh comparison formulations.
-/

noncomputable section
open scoped Topology ContinuousMap

namespace HyperbolicObstruction

structure FiniteComplex where
  n : ℕ
  complex : AbstractSimplicialComplex (Fin n)

namespace FiniteComplex

abbrev Vertex (K : FiniteComplex) := Fin K.n

def Carrier (K : FiniteComplex) :=
  {x : K.Vertex → ℝ // (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧
    ∃ s ∈ K.complex.faces, ∀ i, i ∉ s → x i = 0}

instance (K : FiniteComplex) : TopologicalSpace K.Carrier :=
  inferInstanceAs (TopologicalSpace (Subtype _))

def Edge (K : FiniteComplex) (a b : K.Vertex) : Prop :=
  {a, b} ∈ K.complex.faces



/-- An elementary disk move. A noncollapsed triangular face costs one;
    a spur or a collapsed edge costs zero. Contexts are unchanged. -/
inductive DiskMove (K : FiniteComplex) : List K.Vertex → List K.Vertex → ℕ → Prop
  | stutter (l r) (a) :
      DiskMove K (l ++ [a, a] ++ r) (l ++ [a] ++ r) 0
  | spur (l r) (a b) (h : K.Edge a b) :
      DiskMove K (l ++ [a, b, a] ++ r) (l ++ [a] ++ r) 0
  | triangle (l r) (a b c) (h : {a, b, c} ∈ K.complex.faces)
      (hne : ({a, b, c} : Finset K.Vertex).card = 3) :
      DiskMove K (l ++ [a, b, c] ++ r) (l ++ [a, c] ++ r) 1

/-- A disk certificate obtained by elementary triangle attachments/removals,
    with spurs/collapses allowed. The index is the number of triangular faces. -/
inductive DiskHomotopy (K : FiniteComplex) : List K.Vertex → List K.Vertex → ℕ → Prop
  | refl (p) : DiskHomotopy K p p 0
  | move {p q n} : DiskMove K p q n → DiskHomotopy K p q n
  | symm {p q n} : DiskHomotopy K p q n → DiskHomotopy K q p n
  | trans {p q r m n} : DiskHomotopy K p q m → DiskHomotopy K q r n →
      DiskHomotopy K p r (m + n)




end FiniteComplex

/-- A constant-speed metric segment, parametrized on [0,1]. -/
def IsSegment {X : Type*} [MetricSpace X] (γ : ℝ → X) (x y : X) : Prop :=
  γ 0 = x ∧ γ 1 = y ∧
  ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    dist (γ s) (γ t) = |s - t| * dist x y

def IsGeodesic (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ, IsSegment γ x y

/-- The CN characterization of CAT(0), with whole metric segments. -/
def CATZero (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ, IsSegment γ x y ∧
    ∀ z : X, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      dist z (γ t) ^ 2 ≤ (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 -
        t * (1 - t) * dist x y ^ 2


/-- A proper, cocompact isometric action of a discrete group. -/
structure GeometricAction (G X : Type*) [Group G] [MetricSpace X] where
  act : G →* (X ≃ᵢ X)
  proper : ∀ C : Set X, IsCompact C →
    {g : G | ∃ x ∈ C, act g x ∈ C}.Finite
  cocompact : ∃ C : Set X, IsCompact C ∧ ∀ x : X, ∃ g : G, ∃ y ∈ C, act g y = x

universe u


def WordLength {G : Type*} [Group G] (S : Finset G) (g : G) : ℕ :=
  sInf {n | ∃ w : List G, w.length = n ∧
    (∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) ∧ w.prod = g}

def WordDistance {G : Type*} [Group G] (S : Finset G) (g h : G) : ℝ :=
  WordLength S (g⁻¹ * h)





end HyperbolicObstruction


end
end
end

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


namespace OAI

section
section
noncomputable section
open scoped Topology ContinuousMap

noncomputable section
namespace HyperbolicObstruction
namespace CATZero

variable {X : Type*} [MetricSpace X]

/-- The comparison segment chosen from the CAT(0) comparison condition. -/
def segment (h : CATZero X) (x y : X) : ℝ → X := (h x y).choose

theorem segment_spec (h : CATZero X) (x y : X) :
    IsSegment (segment h x y) x y := (h x y).choose_spec.1

theorem segment_cn (h : CATZero X) (x y z : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist z (segment h x y t) ^ 2 ≤
      (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2 :=
  (h x y).choose_spec.2 z t ht

theorem segment_left (h : CATZero X) (x y : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist x (segment h x y t) = t * dist x y := by
  have hs := (segment_spec h x y).2.2 0 (by norm_num) t ht
  rw [(segment_spec h x y).1] at hs
  simpa only [zero_sub, abs_neg, abs_of_nonneg ht.1] using hs

theorem segment_right (h : CATZero X) (x y : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist (segment h x y t) y = (1 - t) * dist x y := by
  have hs := (segment_spec h x y).2.2 t ht 1 (by norm_num)
  rw [(segment_spec h x y).2.1] at hs
  rw [abs_of_nonpos (sub_nonpos.mpr ht.2)] at hs
  simpa only [neg_sub] using hs

/-- CAT(0) comparison applies to any point with the prescribed division
    distances, rather than just to the initially chosen segment. -/
theorem eq_segment_of_dist (h : CATZero X) {x y p : X} {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hx : dist x p = t * dist x y)
    (hy : dist p y = (1 - t) * dist x y) :
    p = segment h x y t := by
  have hc := segment_cn h x y p ht
  rw [dist_comm p x, hx, hy] at hc
  have hz : dist p (segment h x y t) ^ 2 ≤ 0 := by nlinarith [hc]
  have hn : 0 ≤ dist p (segment h x y t) := dist_nonneg
  exact dist_eq_zero.mp (by nlinarith)


/-- Metric midpoint, available without completeness or properness. -/
def mid (h : CATZero X) (x y : X) : X := segment h x y (1 / 2)

theorem dist_left_mid (h : CATZero X) (x y : X) :
    dist x (mid h x y) = dist x y / 2 := by
  simpa [mid, div_eq_mul_inv, mul_comm] using segment_left h x y (t := 1 / 2) (by norm_num)

theorem dist_mid_right (h : CATZero X) (x y : X) :
    dist (mid h x y) y = dist x y / 2 := by
  have hs := segment_right h x y (t := 1 / 2) (by norm_num)
  norm_num at hs
  simpa [mid, div_eq_mul_inv, mul_comm] using hs

theorem mid_cn (h : CATZero X) (x y z : X) :
    dist z (mid h x y) ^ 2 ≤
      (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  have hc := segment_cn h x y z (t := 1 / 2) (by norm_num)
  dsimp [mid]
  linarith [hc]

/-- Source Lemma `energy:quadrilateral`, with its midpoint error retained. -/
theorem quadrilateral (h : CATZero X) (a b c d : X) :
    dist a c ^ 2 + dist b d ^ 2 + 4 * dist (mid h a c) (mid h b d) ^ 2 ≤
      dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 := by
  have hb := mid_cn h a c b
  have hd := mid_cn h a c d
  have hm := mid_cn h b d (mid h a c)
  rw [dist_comm b (mid h a c), dist_comm b a] at hb
  rw [dist_comm d (mid h a c), dist_comm d c] at hd
  linarith

end CATZero
end HyperbolicObstruction

noncomputable section
namespace HyperbolicObstruction

/-- The metric description of nonnegative radial dilations in a Euclidean
cone, with the angular cosine eliminated by polarization. No linear or
associative addition is included. -/
structure ConeData (X : Type*) [MetricSpace X] where
  vertex : X
  scale : ℝ → X → X
  scale_zero : ∀ x, scale 0 x = vertex
  scale_one : ∀ x, scale 1 x = x
  radial_metric : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → ∀ x y : X,
    dist (scale r x) (scale s y) ^ 2 =
      (r ^ 2 - r * s) * dist vertex x ^ 2 +
      (s ^ 2 - r * s) * dist vertex y ^ 2 + r * s * dist x y ^ 2

namespace ConeData
variable {X : Type*} [MetricSpace X] (T : ConeData X)

def normSq (x : X) : ℝ := dist T.vertex x ^ 2

def pairing (x y : X) : ℝ := (T.normSq x + T.normSq y - dist x y ^ 2) / 2

theorem normSq_nonneg (x : X) : 0 ≤ T.normSq x := sq_nonneg _

theorem pairing_comm (x y : X) : T.pairing x y = T.pairing y x := by
  simp only [pairing, dist_comm x y]
  ring

@[simp] theorem pairing_self (x : X) : T.pairing x x = T.normSq x := by
  simp [pairing]

@[simp] theorem normSq_vertex : T.normSq T.vertex = 0 := by simp [normSq]

@[simp] theorem pairing_vertex (x : X) : T.pairing T.vertex x = 0 := by
  simp [pairing, normSq]

theorem dist_sq (x y : X) :
    dist x y ^ 2 = T.normSq x + T.normSq y - 2 * T.pairing x y := by
  dsimp [pairing]
  ring

theorem normSq_scale {r : ℝ} (hr : 0 ≤ r) (x : X) :
    T.normSq (T.scale r x) = r ^ 2 * T.normSq x := by
  have hc := T.radial_metric r 0 hr (by norm_num) x x
  simpa [T.scale_zero, normSq, dist_comm] using hc

theorem pairing_scale {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (x y : X) :
    T.pairing (T.scale r x) (T.scale s y) = r * s * T.pairing x y := by
  unfold pairing
  rw [T.normSq_scale hr, T.normSq_scale hs, T.radial_metric r s hr hs]
  dsimp [normSq]
  ring

theorem pairing_scale_left {r : ℝ} (hr : 0 ≤ r) (x y : X) :
    T.pairing (T.scale r x) y = r * T.pairing x y := by
  simpa [T.scale_one] using T.pairing_scale hr (show (0 : ℝ) ≤ 1 by norm_num) x y

theorem pairing_scale_right {r : ℝ} (hr : 0 ≤ r) (x y : X) :
    T.pairing x (T.scale r y) = r * T.pairing x y := by
  rw [T.pairing_comm, T.pairing_scale_left hr, T.pairing_comm y x]

/-- In a CAT(0) Euclidean cone, comparison towards the vertex is an equality.
The reverse bound is obtained by comparing towards twice the division point;
no flat-sector theorem is assumed. -/
theorem normSq_segment (h : CATZero X) (x y : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    T.normSq (CATZero.segment h x y t) =
      (1 - t) * T.normSq x + t * T.normSq y - t * (1 - t) * dist x y ^ 2 := by
  let p := CATZero.segment h x y t
  have hp : p = CATZero.segment h x y t := rfl
  have hleft := CATZero.segment_left h x y ht
  have hright := CATZero.segment_right h x y ht
  have lower := CATZero.segment_cn h x y T.vertex ht
  have upper := CATZero.segment_cn h x y (T.scale 2 p) ht
  have hpp := T.radial_metric 2 1 (by norm_num) (by norm_num) p p
  have hpx := T.radial_metric 2 1 (by norm_num) (by norm_num) p x
  have hpy := T.radial_metric 2 1 (by norm_num) (by norm_num) p y
  simp only [T.scale_one, dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, add_zero] at hpp
  simp only [T.scale_one] at hpx hpy
  rw [dist_comm p x, hp, hleft] at hpx
  rw [hp, hright] at hpy
  change T.normSq p ≤ _ at lower
  change dist (T.scale 2 p) p ^ 2 ≤ _ at upper
  rw [hpp, hpx, hpy] at upper
  dsimp only [normSq, p] at *
  nlinarith [lower, upper]


@[simp] theorem normSq_eq_zero (x : X) : T.normSq x = 0 ↔ x = T.vertex := by
  simp [normSq, dist_eq_zero, eq_comm]

@[simp] theorem scale_vertex {r : ℝ} (hr : 0 ≤ r) :
    T.scale r T.vertex = T.vertex := by
  apply (T.normSq_eq_zero _).mp
  rw [T.normSq_scale hr, T.normSq_vertex, mul_zero]

theorem scale_mul {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (x : X) :
    T.scale r (T.scale s x) = T.scale (r * s) x := by
  have hd := T.dist_sq (T.scale r (T.scale s x)) (T.scale (r * s) x)
  rw [T.normSq_scale hr, T.normSq_scale hs, T.normSq_scale (mul_nonneg hr hs),
    T.pairing_scale hr (mul_nonneg hr hs), T.pairing_scale_left hs,
    T.pairing_self] at hd
  apply dist_eq_zero.mp
  nlinarith [sq_nonneg (dist (T.scale r (T.scale s x)) (T.scale (r * s) x))]

/-- Scalar-product concavity, derived directly from CN and radial equality. -/
theorem pairing_segment (h : CATZero X) (w x y : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) * T.pairing w x + t * T.pairing w y ≤
      T.pairing w (CATZero.segment h x y t) := by
  have hc := CATZero.segment_cn h x y w ht
  unfold pairing
  rw [T.normSq_segment h x y ht]
  nlinarith [hc]

/-- The manuscript's two-vector cone addition (not an associative operation). -/
def add (h : CATZero X) (x y : X) : X := T.scale 2 (CATZero.mid h x y)

theorem normSq_mid (h : CATZero X) (x y : X) :
    T.normSq (CATZero.mid h x y) =
      (T.normSq x + T.normSq y) / 2 - dist x y ^ 2 / 4 := by
  have hm := T.normSq_segment h x y (t := 1 / 2) (by norm_num)
  change T.normSq (CATZero.mid h x y) = _ at hm
  linarith

theorem normSq_add (h : CATZero X) (x y : X) :
    T.normSq (T.add h x y) = T.normSq x + T.normSq y + 2 * T.pairing x y := by
  unfold add
  rw [T.normSq_scale (by norm_num), T.normSq_mid h, T.dist_sq x y]
  ring

theorem pairing_add_left (h : CATZero X) (x y : X) :
    T.pairing x (T.add h x y) = T.normSq x + T.pairing x y := by
  unfold add
  rw [T.pairing_scale_right (by norm_num)]
  unfold pairing
  rw [T.normSq_mid h, CATZero.dist_left_mid h]
  ring

theorem pairing_add_right (h : CATZero X) (x y : X) :
    T.pairing y (T.add h x y) = T.pairing x y + T.normSq y := by
  unfold add
  rw [T.pairing_scale_right (by norm_num)]
  unfold pairing
  rw [T.normSq_mid h, dist_comm y (CATZero.mid h x y), CATZero.dist_mid_right h]
  ring

/-- Source Equation `geom:sum-concavity`. -/
theorem pairing_add (h : CATZero X) (w x y : X) :
    T.pairing w x + T.pairing w y ≤ T.pairing w (T.add h x y) := by
  have hc := T.pairing_segment h w x y (t := 1 / 2) (by norm_num)
  change (1 - (1 / 2 : ℝ)) * T.pairing w x + (1 / 2 : ℝ) * T.pairing w y ≤
    T.pairing w (CATZero.mid h x y) at hc
  unfold add
  rw [T.pairing_scale_right (by norm_num)]
  linarith




@[simp] theorem add_vertex (h : CATZero X) (x : X) :
    T.add h x T.vertex = x := by
  have hn := T.normSq_add h x T.vertex
  have hp := T.pairing_add_left h x T.vertex
  rw [T.pairing_comm x T.vertex, T.pairing_vertex] at hn hp
  rw [T.normSq_vertex] at hn
  have hd := T.dist_sq x (T.add h x T.vertex)
  rw [hn, hp] at hd
  symm
  exact dist_eq_zero.mp (by nlinarith [dist_nonneg (x := x) (y := T.add h x T.vertex)])

/-- Equal-length opposite points of a cone. The zero pair is permitted. -/
def Opposite (c d : X) : Prop :=
  T.normSq c = T.normSq d ∧ T.pairing c d = -T.normSq c

theorem Opposite.symm {c d : X} (hop : T.Opposite c d) : T.Opposite d c := by
  refine ⟨hop.1.symm, ?_⟩
  rw [T.pairing_comm, hop.2, hop.1]

theorem add_opposite (h : CATZero X) {c d : X} (hop : T.Opposite c d) :
    T.add h c d = T.vertex := by
  apply (T.normSq_eq_zero _).mp
  rw [T.normSq_add h, hop.2, ← hop.1]
  ring

theorem opposite_pairing (h : CATZero X) {c d : X} (hop : T.Opposite c d) (x : X) :
    T.pairing c x + T.pairing d x ≤ 0 := by
  have ha := T.pairing_add h x c d
  rw [T.add_opposite h hop, T.pairing_comm x T.vertex, T.pairing_vertex,
    T.pairing_comm x c, T.pairing_comm x d] at ha
  exact ha

/-- The zero set of the sum of the two Busemann coordinates of an axis.
All splitting identities used below are proved from CN, not assumed. -/
def Parallel (c d x : X) : Prop := T.pairing c x + T.pairing d x = 0

theorem Parallel.symm {c d x : X} (hx : T.Parallel c d x) : T.Parallel d c x := by
  unfold Parallel at *
  linarith

def translate (h : CATZero X) (c : X) (t : ℝ) (x : X) : X :=
  T.add h x (T.scale t c)

theorem normSq_translate (h : CATZero X) (c x : X) {t : ℝ} (ht : 0 ≤ t) :
    T.normSq (T.translate h c t x) =
      T.normSq x + t ^ 2 * T.normSq c + 2 * t * T.pairing c x := by
  unfold translate
  rw [T.normSq_add h, T.normSq_scale ht, T.pairing_scale_right ht,
    T.pairing_comm x c]
  ring

theorem pairing_translate_base (h : CATZero X) (c x : X) {t : ℝ} (ht : 0 ≤ t) :
    T.pairing x (T.translate h c t x) = T.normSq x + t * T.pairing c x := by
  unfold translate
  rw [T.pairing_add_left h, T.pairing_scale_right ht, T.pairing_comm x c]

theorem pairing_translate_axis (h : CATZero X) (c x : X) {t : ℝ} (ht : 0 ≤ t) :
    T.pairing c (T.translate h c t x) = T.pairing c x + t * T.normSq c := by
  rcases eq_or_lt_of_le ht with he | hpos
  · subst t
    simp [translate, T.scale_zero, T.add_vertex]
  · have hp := T.pairing_add_right h x (T.scale t c)
    rw [T.pairing_scale_left ht, T.pairing_scale_right ht, T.normSq_scale ht,
      T.pairing_comm x c] at hp
    change t * T.pairing c (T.translate h c t x) = _ at hp
    nlinarith

theorem pairing_translate_ge (h : CATZero X) (c x w : X) {t : ℝ} (ht : 0 ≤ t) :
    T.pairing w x + t * T.pairing w c ≤ T.pairing w (T.translate h c t x) := by
  have hp := T.pairing_add h w x (T.scale t c)
  rwa [T.pairing_scale_right ht] at hp

/-- Translating towards either end of an axis preserves its parallel set. -/
theorem parallel_translate (h : CATZero X) {c d x : X} (hop : T.Opposite c d)
    (hx : T.Parallel c d x) {t : ℝ} (ht : 0 ≤ t) :
    T.Parallel c d (T.translate h c t x) := by
  have hz := T.opposite_pairing h hop (T.translate h c t x)
  have hp := T.pairing_translate_ge h c x d ht
  rw [T.pairing_comm d c, hop.2] at hp
  unfold Parallel at hx ⊢
  rw [T.pairing_translate_axis h c x ht] at hz ⊢
  nlinarith

/-- The two cone translations are inverse on the parallel set. -/
theorem translate_inverse (h : CATZero X) {c d x : X} (hop : T.Opposite c d)
    (hx : T.Parallel c d x) {t : ℝ} (ht : 0 ≤ t) :
    T.translate h d t (T.translate h c t x) = x := by
  have hyp := T.parallel_translate h hop hx ht
  have hyc := T.pairing_translate_axis h c x ht
  have hy := T.normSq_translate h c x ht
  have hz := T.normSq_translate h d (T.translate h c t x) ht
  have hzx := T.pairing_translate_ge h d (T.translate h c t x) x ht
  rw [T.pairing_translate_base h c x ht, T.pairing_comm x d] at hzx
  have hd := T.dist_sq x (T.translate h d t (T.translate h c t x))
  unfold Parallel at hx hyp
  rw [← hop.1] at hz
  have hnorm : T.normSq (T.translate h d t (T.translate h c t x)) = T.normSq x := by
    nlinarith
  rw [hnorm] at hd
  symm
  apply dist_eq_zero.mp
  nlinarith [dist_nonneg (x := x) (y := T.translate h d t (T.translate h c t x))]

/-- Exact scalar-product translation formula on the parallel set. It is the
needed parallel-set splitting identity, proved without a product theorem. -/
theorem pairing_translate (h : CATZero X) {c d x y : X} (hop : T.Opposite c d)
    (hx : T.Parallel c d x) (hy : T.Parallel c d y) {t : ℝ} (ht : 0 ≤ t) :
    T.pairing x (T.translate h c t y) = T.pairing x y + t * T.pairing c x := by
  have hlo := T.pairing_translate_ge h c y x ht
  have hhi := T.pairing_translate_ge h d (T.translate h c t y) x ht
  rw [T.translate_inverse h hop hy ht, T.pairing_comm x d] at hhi
  rw [T.pairing_comm x c] at hlo
  unfold Parallel at hx
  nlinarith


theorem add_comm (h : CATZero X) (x y : X) : T.add h x y = T.add h y x := by
  have hm : CATZero.mid h y x = CATZero.mid h x y := by
    apply CATZero.eq_segment_of_dist h (t := 1 / 2) (by norm_num)
    · rw [dist_comm x (CATZero.mid h y x), CATZero.dist_mid_right h, dist_comm y x]
      ring
    · rw [dist_comm (CATZero.mid h y x) y, CATZero.dist_left_mid h, dist_comm y x]
      ring
  unfold add
  rw [hm]

theorem pairing_translates_same (h : CATZero X) {c d x y : X}
    (hop : T.Opposite c d) (hx : T.Parallel c d x) (hy : T.Parallel c d y)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    T.pairing (T.translate h c s x) (T.translate h c t y) =
      T.pairing x y + s * T.pairing c y + t * T.pairing c x +
        s * t * T.normSq c := by
  rw [T.pairing_translate h hop (T.parallel_translate h hop hx hs) hy ht,
    T.pairing_comm (T.translate h c s x) y, T.pairing_translate h hop hy hx hs,
    T.pairing_translate_axis h c x hs, T.pairing_comm y x]
  ring

theorem pairing_translates_opposite (h : CATZero X) {c d x y : X}
    (hop : T.Opposite c d) (hx : T.Parallel c d x) (hy : T.Parallel c d y)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    T.pairing (T.translate h c s x) (T.translate h d t y) =
      T.pairing x y + s * T.pairing c y - t * T.pairing c x -
        s * t * T.normSq c := by
  have hpx := T.parallel_translate h hop hx hs
  have hc := T.pairing_translate_axis h c x hs
  rw [T.pairing_translate h (hop.symm T) (hpx.symm T) (hy.symm T) ht,
    T.pairing_comm (T.translate h c s x) y, T.pairing_translate h hop hy hx hs,
    T.pairing_comm y x]
  unfold Parallel at hpx
  nlinarith











end ConeData
end HyperbolicObstruction

noncomputable section

end
end
end
end
end
end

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


namespace OAI

section
section
noncomputable section
open scoped Topology ContinuousMap
noncomputable section
noncomputable section
noncomputable section

namespace HyperbolicObstruction
namespace CATZero
variable {X : Type*} [MetricSpace X]

theorem segment_dist (h : CATZero X) (x y : X) {s t : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist (segment h x y s) (segment h x y t) = |s - t| * dist x y :=
  (segment_spec h x y).2.2 s hs t ht

theorem segment_mul (h : CATZero X) (x y : X) {s t : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    segment h x (segment h x y t) s = segment h x y (s * t) := by
  have hst : s * t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hs.1 ht.1, by nlinarith [ht.2, mul_nonneg (sub_nonneg.mpr hs.2) ht.1]⟩
  symm
  apply eq_segment_of_dist h hs
  · rw [segment_left h x y hst, segment_left h x y ht]
    ring
  · rw [segment_dist h x y hst ht, segment_left h x y ht,
      abs_of_nonpos (by nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) ht.1])]
    ring

/-- Radial contraction, used in the construction of the tangent pseudometric. -/
theorem radial_contraction (h : CATZero X) (o x y : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist (segment h o x t) (segment h o y t) ≤ t * dist x y := by
  have ha := segment_cn h o y (segment h o x t) ht
  have hb := segment_cn h o x y ht
  rw [dist_comm (segment h o x t) o, segment_left h o x ht,
    dist_comm (segment h o x t) y] at ha
  rw [dist_comm y o, dist_comm y x] at hb
  have hab : dist (segment h o x t) (segment h o y t) ^ 2 ≤ t ^ 2 * dist x y ^ 2 := by
    nlinarith [mul_nonneg ht.1
      (show 0 ≤ (1 - t) * dist o y ^ 2 + t * dist x y ^ 2 -
        t * (1 - t) * dist o x ^ 2 - dist y (segment h o x t) ^ 2 by linarith)]
  nlinarith [dist_nonneg (x := segment h o x t) (y := segment h o y t),
    mul_nonneg ht.1 (dist_nonneg (x := x) (y := y))]

/-- A comparison scalar product at two positive positions on radial segments.
Its supremum as the positions decrease is the tangent scalar product. -/
def radialPairing (h : CATZero X) (o x y : X) (a b : ℝ) : ℝ :=
  (a ^ 2 * dist o x ^ 2 + b ^ 2 * dist o y ^ 2 -
    dist (segment h o x a) (segment h o y b) ^ 2) / (2 * a * b)

theorem radialPairing_comm (h : CATZero X) (o x y : X) (a b : ℝ) :
    radialPairing h o x y a b = radialPairing h o y x b a := by
  unfold radialPairing
  rw [dist_comm (segment h o x a) (segment h o y b)]
  ring


theorem radialPairing_upper (h : CATZero X) (o x y : X) {a b : ℝ}
    (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hb : b ∈ Set.Ioc (0 : ℝ) 1) :
    radialPairing h o x y a b ≤ dist o x * dist o y := by
  have hdx := dist_triangle o (segment h o y b) (segment h o x a)
  have hdy := dist_triangle o (segment h o x a) (segment h o y b)
  rw [segment_left h o x ⟨ha.1.le, ha.2⟩, segment_left h o y ⟨hb.1.le, hb.2⟩,
    dist_comm (segment h o y b) (segment h o x a)] at hdx
  rw [segment_left h o x ⟨ha.1.le, ha.2⟩, segment_left h o y ⟨hb.1.le, hb.2⟩] at hdy
  unfold radialPairing
  apply (div_le_iff₀ (mul_pos (mul_pos (by norm_num) ha.1) hb.1)).mpr
  have hs : (a * dist o x - b * dist o y) ^ 2 ≤
      dist (segment h o x a) (segment h o y b) ^ 2 := by
    have hp := mul_nonneg
      (show 0 ≤ dist (segment h o x a) (segment h o y b) -
        (a * dist o x - b * dist o y) by linarith)
      (show 0 ≤ dist (segment h o x a) (segment h o y b) +
        (a * dist o x - b * dist o y) by linarith)
    nlinarith
  nlinarith [hs]

/-- Comparison products increase when either point moves towards the base. -/
theorem radialPairing_antitone_left (h : CATZero X) (o x y : X)
    {a a' b : ℝ} (ha : 0 < a) (haa : a ≤ a') (ha' : a' ≤ 1)
    (hb : b ∈ Set.Ioc (0 : ℝ) 1) :
    radialPairing h o x y a' b ≤ radialPairing h o x y a b := by
  have hap : 0 < a' := lt_of_lt_of_le ha haa
  have ht : a / a' ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(div_pos ha hap).le, (div_le_one hap).mpr haa⟩
  have hc := segment_cn h o (segment h o x a') (segment h o y b) ht
  rw [segment_mul h o x ht ⟨hap.le, ha'⟩, div_mul_cancel₀ a hap.ne',
    dist_comm (segment h o y b) o, segment_left h o y ⟨hb.1.le, hb.2⟩,
    segment_left h o x ⟨hap.le, ha'⟩,
    dist_comm (segment h o y b) (segment h o x a),
    dist_comm (segment h o y b) (segment h o x a')] at hc
  unfold radialPairing
  apply (div_le_div_iff₀ (mul_pos (mul_pos (by norm_num) hap) hb.1)
    (mul_pos (mul_pos (by norm_num) ha) hb.1)).mpr
  have hc' := mul_le_mul_of_nonneg_left hc hap.le
  field_simp at hc'
  nlinarith [mul_nonneg hb.1.le (sub_nonneg.mpr hc')]

theorem radialPairing_antitone_right (h : CATZero X) (o x y : X)
    {a b b' : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1)
    (hb : 0 < b) (hbb : b ≤ b') (hb' : b' ≤ 1) :
    radialPairing h o x y a b' ≤ radialPairing h o x y a b := by
  rw [radialPairing_comm h o x y a b', radialPairing_comm h o x y a b]
  exact radialPairing_antitone_left h o y x hb hbb hb' ha

/-- Definition by bounded supremum, so no completeness of the ambient CAT(0)
space is required to form comparison products in its tangent cone. -/
def tangentPairing (h : CATZero X) (o x y : X) : ℝ :=
  sSup {v | ∃ a ∈ Set.Ioc (0 : ℝ) 1, ∃ b ∈ Set.Ioc (0 : ℝ) 1,
    v = radialPairing h o x y a b}

theorem tangentPairing_set_nonempty (h : CATZero X) (o x y : X) :
    Set.Nonempty {v | ∃ a ∈ Set.Ioc (0 : ℝ) 1, ∃ b ∈ Set.Ioc (0 : ℝ) 1,
      v = radialPairing h o x y a b} :=
  ⟨_, 1, by norm_num, 1, by norm_num, rfl⟩

theorem tangentPairing_set_bddAbove (h : CATZero X) (o x y : X) :
    BddAbove {v | ∃ a ∈ Set.Ioc (0 : ℝ) 1, ∃ b ∈ Set.Ioc (0 : ℝ) 1,
      v = radialPairing h o x y a b} := by
  refine ⟨dist o x * dist o y, ?_⟩
  rintro v ⟨a, ha, b, hb, rfl⟩
  exact radialPairing_upper h o x y ha hb

theorem radialPairing_le_tangentPairing (h : CATZero X) (o x y : X) {a b : ℝ}
    (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hb : b ∈ Set.Ioc (0 : ℝ) 1) :
    radialPairing h o x y a b ≤ tangentPairing h o x y :=
  le_csSup (tangentPairing_set_bddAbove h o x y) ⟨a, ha, b, hb, rfl⟩

theorem tangentPairing_upper (h : CATZero X) (o x y : X) :
    tangentPairing h o x y ≤ dist o x * dist o y := by
  apply csSup_le (tangentPairing_set_nonempty h o x y)
  rintro v ⟨a, ha, b, hb, rfl⟩
  exact radialPairing_upper h o x y ha hb


theorem tangentPairing_comm (h : CATZero X) (o x y : X) :
    tangentPairing h o x y = tangentPairing h o y x := by
  unfold tangentPairing
  congr 1
  ext v
  constructor <;> rintro ⟨a, ha, b, hb, rfl⟩
  · exact ⟨b, hb, a, ha, radialPairing_comm h o x y a b⟩
  · exact ⟨b, hb, a, ha, radialPairing_comm h o y x a b⟩

theorem tangentPairing_self (h : CATZero X) (o x : X) :
    tangentPairing h o x x = dist o x ^ 2 := by
  apply le_antisymm
  · simpa only [pow_two] using tangentPairing_upper h o x x
  · have hl := radialPairing_le_tangentPairing h o x x (a := 1) (b := 1)
      (by norm_num) (by norm_num)
    simpa [radialPairing] using hl


open Filter Topology

theorem radialPairing_tendsto (h : CATZero X) (o x y : X)
    {ι : Type*} {F : Filter ι} {a b : ι → ℝ}
    (ha : Tendsto a F (𝓝 0)) (hb : Tendsto b F (𝓝 0))
    (hap : ∀ᶠ i in F, 0 < a i) (hbp : ∀ᶠ i in F, 0 < b i) :
    Tendsto (fun i => radialPairing h o x y (a i) (b i)) F
      (𝓝 (tangentPairing h o x y)) := by
  apply tendsto_order.mpr
  constructor
  · intro v hv
    obtain ⟨w, ⟨a', ha', b', hb', rfl⟩, hvw⟩ :=
      exists_lt_of_lt_csSup (tangentPairing_set_nonempty h o x y) hv
    filter_upwards [hap, hbp, ha.eventually (gt_mem_nhds ha'.1),
      hb.eventually (gt_mem_nhds hb'.1)] with i hai hbi hai' hbi'
    exact hvw.trans_le ((radialPairing_antitone_left h o x y hai hai'.le ha'.2 hb').trans
      (radialPairing_antitone_right h o x y ⟨hai, hai'.le.trans ha'.2⟩
        hbi hbi'.le hb'.2))
  · intro v hv
    filter_upwards [hap, hbp, ha.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      hb.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with i hai hbi hai' hbi'
    exact (radialPairing_le_tangentPairing h o x y ⟨hai, hai'.le⟩ ⟨hbi, hbi'.le⟩).trans_lt hv

/-- Distance between formal nonnegative multiples of two radial directions. -/
def tangentDist (h : CATZero X) (o x y : X) (r s : ℝ) : ℝ :=
  Real.sqrt (r ^ 2 * dist o x ^ 2 + s ^ 2 * dist o y ^ 2 -
    2 * r * s * tangentPairing h o x y)

theorem tangentDist_sq_nonneg (h : CATZero X) (o x y : X) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    0 ≤ r ^ 2 * dist o x ^ 2 + s ^ 2 * dist o y ^ 2 -
      2 * r * s * tangentPairing h o x y := by
  have hh := tangentPairing_upper h o x y
  nlinarith [mul_nonneg (mul_nonneg hr hs) (sub_nonneg.mpr hh),
    sq_nonneg (r * dist o x - s * dist o y)]

theorem tangentDist_sq (h : CATZero X) (o x y : X) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    tangentDist h o x y r s ^ 2 = r ^ 2 * dist o x ^ 2 + s ^ 2 * dist o y ^ 2 -
      2 * r * s * tangentPairing h o x y :=
  Real.sq_sqrt (tangentDist_sq_nonneg h o x y hr hs)

theorem tangentDist_comm (h : CATZero X) (o x y : X) (r s : ℝ) :
    tangentDist h o x y r s = tangentDist h o y x s r := by
  unfold tangentDist
  rw [tangentPairing_comm h o x y]
  congr 1
  ring

@[simp] theorem tangentDist_zero_left (h : CATZero X) (o x y : X) {s : ℝ}
    (hs : 0 ≤ s) : tangentDist h o x y 0 s = s * dist o y := by
  unfold tangentDist
  have he : (0 : ℝ) ^ 2 * dist o x ^ 2 + s ^ 2 * dist o y ^ 2 -
      2 * 0 * s * tangentPairing h o x y = (s * dist o y) ^ 2 := by ring
  rw [he, Real.sqrt_sq (mul_nonneg hs dist_nonneg)]

@[simp] theorem tangentDist_zero_right (h : CATZero X) (o x y : X) {r : ℝ}
    (hr : 0 ≤ r) : tangentDist h o x y r 0 = r * dist o x := by
  rw [tangentDist_comm, tangentDist_zero_left h o y x hr]

theorem tangentDist_tendsto_pos (h : CATZero X) (o x y : X) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) :
    Tendsto (fun t : ℝ => dist (segment h o x (t * r)) (segment h o y (t * s)) / t)
      (𝓝[>] 0) (𝓝 (tangentDist h o x y r s)) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have htp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  have htr : Tendsto (fun t : ℝ => t * r) (𝓝[>] 0) (𝓝 0) := by
    simpa using ht.mul_const r
  have hts : Tendsto (fun t : ℝ => t * s) (𝓝[>] 0) (𝓝 0) := by
    simpa using ht.mul_const s
  have hp := radialPairing_tendsto h o x y htr hts
    (htp.mono fun _ hx => mul_pos hx hr) (htp.mono fun _ hx => mul_pos hx hs)
  have hl : Tendsto (fun t : ℝ => Real.sqrt
      (r ^ 2 * dist o x ^ 2 + s ^ 2 * dist o y ^ 2 -
        2 * r * s * radialPairing h o x y (t * r) (t * s))) (𝓝[>] 0)
      (𝓝 (tangentDist h o x y r s)) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.mul hp)).sqrt
  apply hl.congr'
  filter_upwards [htp] with t htp'
  unfold radialPairing
  have he : r ^ 2 * dist o x ^ 2 + s ^ 2 * dist o y ^ 2 -
      2 * r * s * (( (t * r) ^ 2 * dist o x ^ 2 + (t * s) ^ 2 * dist o y ^ 2 -
        dist (segment h o x (t * r)) (segment h o y (t * s)) ^ 2) /
          (2 * (t * r) * (t * s))) =
      (dist (segment h o x (t * r)) (segment h o y (t * s)) / t) ^ 2 := by
    field_simp
    ring
  rw [he, Real.sqrt_sq (div_nonneg dist_nonneg htp'.le)]

theorem tangentDist_tendsto_zero_left (h : CATZero X) (o x y : X) {s : ℝ}
    (hs : 0 ≤ s) :
    Tendsto (fun t : ℝ => dist (segment h o x (t * 0)) (segment h o y (t * s)) / t)
      (𝓝[>] 0) (𝓝 (tangentDist h o x y 0 s)) := by
  rw [tangentDist_zero_left h o x y hs]
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have htp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  have hts : Tendsto (fun t : ℝ => t * s) (𝓝[>] 0) (𝓝 0) := by
    simpa using ht.mul_const s
  apply tendsto_const_nhds.congr'
  filter_upwards [htp, hts.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with t htp' hts'
  rw [mul_zero, (segment_spec h o x).1,
    segment_left h o y ⟨mul_nonneg htp'.le hs, hts'⟩]
  field_simp

theorem tangentDist_tendsto (h : CATZero X) (o x y : X) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Tendsto (fun t : ℝ => dist (segment h o x (t * r)) (segment h o y (t * s)) / t)
      (𝓝[>] 0) (𝓝 (tangentDist h o x y r s)) := by
  rcases eq_or_lt_of_le hr with he | hr
  · subst r
    exact tangentDist_tendsto_zero_left h o x y hs
  rcases eq_or_lt_of_le hs with he | hs
  · subst s
    simpa only [dist_comm, tangentDist_comm h o x y r 0] using
      tangentDist_tendsto_zero_left h o y x hr.le
  exact tangentDist_tendsto_pos h o x y hr hs

theorem tangentDist_triangle (h : CATZero X) (o x y z : X) {r s t : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    tangentDist h o x z r t ≤ tangentDist h o x y r s + tangentDist h o y z s t := by
  apply le_of_tendsto_of_tendsto (tangentDist_tendsto h o x z hr ht)
    ((tangentDist_tendsto h o x y hr hs).add (tangentDist_tendsto h o y z hs ht))
  filter_upwards [show ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a from eventually_mem_nhdsWithin]
    with a ha
  simpa only [add_div] using div_le_div_of_nonneg_right
    (dist_triangle (segment h o x (a * r)) (segment h o y (a * s))
      (segment h o z (a * t))) ha.le

theorem tangentDist_same (h : CATZero X) (o x : X) (r s : ℝ) :
    tangentDist h o x x r s = |r - s| * dist o x := by
  unfold tangentDist
  rw [tangentPairing_self]
  have he : r ^ 2 * dist o x ^ 2 + s ^ 2 * dist o x ^ 2 -
      2 * r * s * dist o x ^ 2 = ((r - s) * dist o x) ^ 2 := by ring
  rw [he, Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg dist_nonneg]

theorem tangentDist_quadrilateral (h : CATZero X) (o a b c d : X)
    {r s t u : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    tangentDist h o a c r t ^ 2 + tangentDist h o b d s u ^ 2 ≤
      tangentDist h o a b r s ^ 2 + tangentDist h o b c s t ^ 2 +
        tangentDist h o c d t u ^ 2 + tangentDist h o d a u r ^ 2 := by
  apply le_of_tendsto_of_tendsto
    (((tangentDist_tendsto h o a c hr ht).pow 2).add
      ((tangentDist_tendsto h o b d hs hu).pow 2))
    (((((tangentDist_tendsto h o a b hr hs).pow 2).add
      ((tangentDist_tendsto h o b c hs ht).pow 2)).add
      ((tangentDist_tendsto h o c d ht hu).pow 2)).add
      ((tangentDist_tendsto h o d a hu hr).pow 2))
  filter_upwards [show ∀ᶠ k : ℝ in 𝓝[>] 0, 0 < k from eventually_mem_nhdsWithin]
    with k hk
  have hq := quadrilateral h (segment h o a (k * r)) (segment h o b (k * s))
    (segment h o c (k * t)) (segment h o d (k * u))
  have hq' : dist (segment h o a (k * r)) (segment h o c (k * t)) ^ 2 +
      dist (segment h o b (k * s)) (segment h o d (k * u)) ^ 2 ≤
      dist (segment h o a (k * r)) (segment h o b (k * s)) ^ 2 +
      dist (segment h o b (k * s)) (segment h o c (k * t)) ^ 2 +
      dist (segment h o c (k * t)) (segment h o d (k * u)) ^ 2 +
      dist (segment h o d (k * u)) (segment h o a (k * r)) ^ 2 := by
    nlinarith [sq_nonneg (dist
      (mid h (segment h o a (k * r)) (segment h o c (k * t)))
      (mid h (segment h o b (k * s)) (segment h o d (k * u))))]
  simpa only [div_pow, add_div] using div_le_div_of_nonneg_right hq' (sq_nonneg k)

theorem tangentDist_radial_left (h : CATZero X) (o x y : X) {a r s : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    tangentDist h o (segment h o x a) y r s = tangentDist h o x y (r * a) s := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have htp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  have htr : Tendsto (fun t : ℝ => t * r) (𝓝[>] 0) (𝓝 0) := by
    simpa using ht.mul_const r
  have he : (fun t : ℝ =>
      dist (segment h o (segment h o x a) (t * r)) (segment h o y (t * s)) / t)
      =ᶠ[𝓝[>] 0] (fun t : ℝ =>
      dist (segment h o x (t * (r * a))) (segment h o y (t * s)) / t) := by
    filter_upwards [htp, htr.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))]
      with t ht' htr'
    rw [segment_mul h o x ⟨mul_nonneg ht'.le hr, htr'⟩ ha, mul_assoc]
  exact tendsto_nhds_unique ((tangentDist_tendsto h o (segment h o x a) y hr hs).congr' he)
    (tangentDist_tendsto h o x y (mul_nonneg hr ha.1) hs)


/-- Metric form of the log comparison, for any common radial factor. -/
theorem tangentDist_le (h : CATZero X) (o x y : X) {r : ℝ} (hr : 0 ≤ r) :
    tangentDist h o x y r r ≤ r * dist x y := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have htp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  have htr : Tendsto (fun t : ℝ => t * r) (𝓝[>] 0) (𝓝 0) := by
    simpa using ht.mul_const r
  apply le_of_tendsto_of_tendsto (tangentDist_tendsto h o x y hr hr) tendsto_const_nhds
  filter_upwards [htp, htr.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with t ht' htr'
  apply (div_le_iff₀ ht').mpr
  calc
    dist (segment h o x (t * r)) (segment h o y (t * r)) ≤ (t * r) * dist x y :=
      radial_contraction h o x y ⟨mul_nonneg ht'.le hr, htr'⟩
    _ = (r * dist x y) * t := by ring

end CATZero
end HyperbolicObstruction

noncomputable section
namespace HyperbolicObstruction
open Filter Topology UniformSpace
open scoped NNReal
variable {X : Type*} [MetricSpace X]

/-- Represented directions with an arbitrary nonnegative radial length factor.
Zero-distance representatives are identified by the Hausdorff completion. -/
structure TangentRay (h : CATZero X) (o : X) where
  weight : ℝ≥0
  point : X

namespace TangentRay
variable (h : CATZero X) (o : X)

instance : PseudoMetricSpace (TangentRay h o) where
  dist p q := CATZero.tangentDist h o p.point q.point p.weight q.weight
  dist_self p := by rw [CATZero.tangentDist_same]; simp
  dist_comm p q := CATZero.tangentDist_comm h o p.point q.point p.weight q.weight
  dist_triangle p q r := CATZero.tangentDist_triangle h o p.point q.point r.point
    p.weight.coe_nonneg q.weight.coe_nonneg r.weight.coe_nonneg

def vertex : TangentRay h o := ⟨0, o⟩
def log (x : X) : TangentRay h o := ⟨1, x⟩
def scale (r : ℝ≥0) (p : TangentRay h o) : TangentRay h o := ⟨r * p.weight, p.point⟩

theorem dist_def (p q : TangentRay h o) :
    dist p q = CATZero.tangentDist h o p.point q.point p.weight q.weight := rfl

theorem dist_sq (p q : TangentRay h o) :
    dist p q ^ 2 = (p.weight : ℝ) ^ 2 * dist o p.point ^ 2 +
      (q.weight : ℝ) ^ 2 * dist o q.point ^ 2 -
        2 * (p.weight : ℝ) * (q.weight : ℝ) * CATZero.tangentPairing h o p.point q.point :=
  CATZero.tangentDist_sq h o p.point q.point p.weight.coe_nonneg q.weight.coe_nonneg

theorem dist_vertex (p : TangentRay h o) :
    dist (vertex h o) p = (p.weight : ℝ) * dist o p.point :=
  CATZero.tangentDist_zero_left h o o p.point p.weight.coe_nonneg

theorem radial_metric (r s : ℝ≥0) (p q : TangentRay h o) :
    dist (scale h o r p) (scale h o s q) ^ 2 =
      ((r : ℝ) ^ 2 - (r : ℝ) * (s : ℝ)) * dist (vertex h o) p ^ 2 +
      ((s : ℝ) ^ 2 - (r : ℝ) * (s : ℝ)) * dist (vertex h o) q ^ 2 +
      (r : ℝ) * (s : ℝ) * dist p q ^ 2 := by
  rw [dist_sq, dist_vertex, dist_vertex, dist_sq]
  dsimp only [scale, NNReal.coe_mul]
  ring

theorem dist_scale (r : ℝ≥0) (p q : TangentRay h o) :
    dist (scale h o r p) (scale h o r q) = (r : ℝ) * dist p q := by
  have he := radial_metric h o r r p q
  have hn := dist_nonneg (x := scale h o r p) (y := scale h o r q)
  have hn' := mul_nonneg r.coe_nonneg (dist_nonneg (x := p) (y := q))
  nlinarith

theorem scale_lipschitz (r : ℝ≥0) : LipschitzWith r (scale h o r) :=
  LipschitzWith.of_dist_le_mul fun p q => (dist_scale h o r p q).le

theorem quadrilateral (a b c d : TangentRay h o) :
    dist a c ^ 2 + dist b d ^ 2 ≤
      dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 :=
  CATZero.tangentDist_quadrilateral h o a.point b.point c.point d.point
    a.weight.coe_nonneg b.weight.coe_nonneg c.weight.coe_nonneg d.weight.coe_nonneg

end TangentRay

/-- The completed cone of represented directions, built from radial CAT(0)
comparison limits rather than postulated to exist. -/
abbrev TangentCone (h : CATZero X) (o : X) := Completion (TangentRay h o)


end HyperbolicObstruction
end
end
end
end
end
end
end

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


namespace OAI

section
section
noncomputable section
open scoped Topology ContinuousMap
noncomputable section
noncomputable section
noncomputable section
noncomputable section
namespace HyperbolicObstruction
open Filter Topology UniformSpace
open scoped NNReal
variable {X : Type*} [MetricSpace X]

namespace TangentCone
variable (h : CATZero X) (o : X)

def vertex : TangentCone h o := (TangentRay.vertex h o : TangentRay h o)
def log (x : X) : TangentCone h o := (TangentRay.log h o x : TangentRay h o)
def scaleN (r : ℝ≥0) : TangentCone h o → TangentCone h o :=
  Completion.map (TangentRay.scale h o r)

theorem scaleN_coe (r : ℝ≥0) (p : TangentRay h o) :
    scaleN h o r p = (TangentRay.scale h o r p : TangentRay h o) :=
  Completion.map_coe (TangentRay.scale_lipschitz h o r).uniformContinuous p

@[fun_prop] theorem continuous_scaleN (r : ℝ≥0) : Continuous (scaleN h o r) := Completion.continuous_map

theorem scaleN_zero (x : TangentCone h o) : scaleN h o 0 x = vertex h o := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (continuous_scaleN h o 0) continuous_const
  | ih p =>
    rw [scaleN_coe]
    apply dist_eq_zero.mp
    rw [vertex, Completion.dist_eq, dist_comm, TangentRay.dist_vertex]
    simp [TangentRay.scale]

theorem scaleN_one (x : TangentCone h o) : scaleN h o 1 x = x := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (continuous_scaleN h o 1) continuous_id
  | ih p =>
    rw [scaleN_coe]
    congr 1
    cases p
    simp [TangentRay.scale]

theorem radial_metric (r s : ℝ≥0) (x y : TangentCone h o) :
    dist (scaleN h o r x) (scaleN h o s y) ^ 2 =
      ((r : ℝ) ^ 2 - (r : ℝ) * (s : ℝ)) * dist (vertex h o) x ^ 2 +
      ((s : ℝ) ^ 2 - (r : ℝ) * (s : ℝ)) * dist (vertex h o) y ^ 2 +
      (r : ℝ) * (s : ℝ) * dist x y ^ 2 := by
  induction x, y using Completion.induction_on₂ with
  | hp =>
    apply isClosed_eq <;> fun_prop
  | ih p q =>
    rw [scaleN_coe, scaleN_coe]
    simpa only [vertex, Completion.dist_eq] using TangentRay.radial_metric h o r s p q

/-- The required radial metric law, with no asserted CAT(0) axiom.
The CAT(0) property is a separate construction below. -/
def coneData : ConeData (TangentCone h o) where
  vertex := vertex h o
  scale r := scaleN h o r.toNNReal
  scale_zero := by simpa only [Real.toNNReal_zero] using scaleN_zero h o
  scale_one := by simpa only [Real.toNNReal_one] using scaleN_one h o
  radial_metric r s hr hs := by
    simpa only [Real.toNNReal_of_nonneg hr, Real.toNNReal_of_nonneg hs, NNReal.coe_mk]
      using radial_metric h o r.toNNReal s.toNNReal

theorem dist_log_le (x y : X) : dist (log h o x) (log h o y) ≤ dist x y := by
  rw [log, log, Completion.dist_eq]
  change CATZero.tangentDist h o x y 1 1 ≤ dist x y
  simpa only [one_mul] using CATZero.tangentDist_le h o x y (r := 1) (by norm_num)


theorem dist_vertex_log (x : X) : dist (vertex h o) (log h o x) = dist o x := by
  rw [vertex, log, Completion.dist_eq, TangentRay.dist_vertex]
  simp only [TangentRay.log, NNReal.coe_one, one_mul]

theorem normSq_log (x : X) : (coneData h o).normSq (log h o x) = dist o x ^ 2 := by
  change dist (vertex h o) (log h o x) ^ 2 = _
  rw [dist_vertex_log]

theorem pairing_log (x y : X) :
    (coneData h o).pairing (log h o x) (log h o y) = CATZero.tangentPairing h o x y := by
  unfold ConeData.pairing
  rw [normSq_log, normSq_log, log, log, Completion.dist_eq, TangentRay.dist_sq]
  dsimp only [TangentRay.log, NNReal.coe_one]
  ring

end TangentCone
end HyperbolicObstruction

noncomputable section
namespace HyperbolicObstruction
open Filter Topology UniformSpace
open scoped NNReal

/-- Quadrilateral comparison and approximate midpoints give a convergent
midpoint sequence in a complete metric space. -/
theorem midpoint_limit {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    (quad : ∀ a b c d : Y, dist a c ^ 2 + dist b d ^ 2 ≤
      dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2)
    (x y : Y) (u : ℕ → Y) (b : ℕ → ℝ)
    (hb : Tendsto b atTop (𝓝 (dist x y)))
    (hu : ∀ᶠ n in atTop, dist x (u n) ≤ b n / 2 ∧ dist y (u n) ≤ b n / 2) :
    ∃ m, Tendsto u atTop (𝓝 m) ∧ dist x m = dist x y / 2 ∧
      dist y m = dist x y / 2 := by
  have hc : CauchySeq u := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    have hev : ∀ᶠ n in atTop, b n ^ 2 < dist x y ^ 2 + ε ^ 2 :=
      (hb.pow 2).eventually (gt_mem_nhds (by nlinarith [sq_pos_of_pos hε]))
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hu.and hev)
    refine ⟨N, ?_⟩
    intro i hi j hj
    obtain ⟨⟨hix, hiy⟩, hbi⟩ := hN i hi
    obtain ⟨⟨hjx, hjy⟩, hbj⟩ := hN j hj
    have hq := quad x (u i) y (u j)
    rw [dist_comm (u i) y, dist_comm (u j) x] at hq
    have hix' := sq_le_sq₀ (dist_nonneg (x := x) (y := u i))
      (le_trans dist_nonneg hix) |>.mpr hix
    have hiy' := sq_le_sq₀ (dist_nonneg (x := y) (y := u i))
      (le_trans dist_nonneg hiy) |>.mpr hiy
    have hjx' := sq_le_sq₀ (dist_nonneg (x := x) (y := u j))
      (le_trans dist_nonneg hjx) |>.mpr hjx
    have hjy' := sq_le_sq₀ (dist_nonneg (x := y) (y := u j))
      (le_trans dist_nonneg hjy) |>.mpr hjy
    nlinarith [dist_nonneg (x := u i) (y := u j)]
  obtain ⟨m, hm⟩ := cauchySeq_tendsto_of_complete hc
  have hx : dist x m ≤ dist x y / 2 :=
    le_of_tendsto_of_tendsto (tendsto_const_nhds.dist hm) (hb.div_const 2)
      (hu.mono fun _ hh => hh.1)
  have hy : dist y m ≤ dist x y / 2 :=
    le_of_tendsto_of_tendsto (tendsto_const_nhds.dist hm) (hb.div_const 2)
      (hu.mono fun _ hh => hh.2)
  have ht := dist_triangle x m y
  rw [dist_comm m y] at ht
  exact ⟨m, hm, by linarith, by linarith⟩

namespace TangentCone
variable {X : Type*} [MetricSpace X] (h : CATZero X) (o : X)

def atScale (k : ℝ) (p : TangentRay h o) : X :=
  CATZero.segment h o p.point (k * (p.weight : ℝ))

def rescale (k : ℝ) (x : X) : TangentCone h o :=
  (⟨Real.toNNReal k⁻¹, x⟩ : TangentRay h o)

theorem rescale_atScale {k : ℝ} (hk : 0 < k) (p : TangentRay h o)
    (hp : k * (p.weight : ℝ) ≤ 1) : rescale h o k (atScale h o k p) = p := by
  apply dist_eq_zero.mp
  rw [rescale, Completion.dist_eq, TangentRay.dist_def]
  dsimp only [atScale]
  rw [Real.coe_toNNReal _ (le_of_lt (inv_pos.mpr hk)),
    CATZero.tangentDist_radial_left h o p.point p.point
      ⟨mul_nonneg hk.le p.weight.coe_nonneg, hp⟩ (inv_nonneg.mpr hk.le)
      p.weight.coe_nonneg]
  rw [← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul, CATZero.tangentDist_same]
  simp

theorem dist_rescale_le {k : ℝ} (hk : 0 < k) (x y : X) :
    dist (rescale h o k x) (rescale h o k y) ≤ dist x y / k := by
  rw [rescale, rescale, Completion.dist_eq, TangentRay.dist_def]
  dsimp only
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr hk.le)]
  simpa only [div_eq_mul_inv, mul_comm] using
    CATZero.tangentDist_le h o x y (inv_nonneg.mpr hk.le)

def shrink (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

theorem shrink_pos (n : ℕ) : 0 < shrink n := by
  unfold shrink
  positivity

theorem shrink_tendsto : Tendsto shrink atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Filter.Eventually.of_forall shrink_pos⟩

theorem shrink_weight (p : TangentRay h o) :
    ∀ᶠ n in atTop, shrink n * (p.weight : ℝ) ≤ 1 := by
  have ht : Tendsto (fun n => shrink n * (p.weight : ℝ)) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_nhds_of_tendsto_nhdsWithin shrink_tendsto).mul_const
      (p.weight : ℝ)
  exact ht.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))

def approxMid (p q : TangentRay h o) (n : ℕ) : TangentCone h o :=
  rescale h o (shrink n) (CATZero.mid h (atScale h o (shrink n) p)
    (atScale h o (shrink n) q))

def approxDist (p q : TangentRay h o) (n : ℕ) : ℝ :=
  dist (atScale h o (shrink n) p) (atScale h o (shrink n) q) / shrink n

theorem approxDist_tendsto (p q : TangentRay h o) :
    Tendsto (approxDist h o p q) atTop (𝓝 (dist p q)) :=
  (CATZero.tangentDist_tendsto h o p.point q.point
    p.weight.coe_nonneg q.weight.coe_nonneg).comp shrink_tendsto

theorem approxMid_bound (p q : TangentRay h o) :
    ∀ᶠ n in atTop, dist (p : TangentCone h o) (approxMid h o p q n) ≤
        approxDist h o p q n / 2 ∧
      dist (q : TangentCone h o) (approxMid h o p q n) ≤ approxDist h o p q n / 2 := by
  filter_upwards [shrink_weight h o p, shrink_weight h o q] with n hp hq
  constructor
  · rw [← rescale_atScale h o (shrink_pos n) p hp]
    have hh := dist_rescale_le h o (shrink_pos n) (atScale h o (shrink n) p)
      (CATZero.mid h (atScale h o (shrink n) p) (atScale h o (shrink n) q))
    rw [CATZero.dist_left_mid] at hh
    exact hh.trans_eq (by unfold approxDist; ring)
  · rw [← rescale_atScale h o (shrink_pos n) q hq]
    have hh := dist_rescale_le h o (shrink_pos n) (atScale h o (shrink n) q)
      (CATZero.mid h (atScale h o (shrink n) p) (atScale h o (shrink n) q))
    rw [dist_comm (atScale h o (shrink n) q), CATZero.dist_mid_right] at hh
    exact hh.trans_eq (by unfold approxDist; ring)

theorem quadrilateral (a b c d : TangentCone h o) :
    dist a c ^ 2 + dist b d ^ 2 ≤
      dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 := by
  induction a using Completion.induction_on with
  | hp => apply isClosed_le <;> fun_prop
  | ih a =>
    induction b, c, d using Completion.induction_on₃ with
    | hp => apply isClosed_le <;> fun_prop
    | ih b c d =>
      simpa only [Completion.dist_eq] using TangentRay.quadrilateral h o a b c d

theorem represented_midpoint_limit (p q : TangentRay h o) :
    ∃ m : TangentCone h o, Tendsto (approxMid h o p q) atTop (𝓝 m) ∧
      dist (p : TangentCone h o) m = dist p q / 2 ∧
      dist (q : TangentCone h o) m = dist p q / 2 := by
  simpa only [Completion.dist_eq] using midpoint_limit (quadrilateral h o)
    (p : TangentCone h o) (q : TangentCone h o) (approxMid h o p q) (approxDist h o p q)
    (by simpa only [Completion.dist_eq] using approxDist_tendsto h o p q)
    (approxMid_bound h o p q)


theorem approxMid_cn (p q z : TangentRay h o) :
    ∀ᶠ n in atTop, dist (z : TangentCone h o) (approxMid h o p q n) ^ 2 ≤
      (approxDist h o z p n ^ 2 + approxDist h o z q n ^ 2) / 2 -
        approxDist h o p q n ^ 2 / 4 := by
  filter_upwards [shrink_weight h o z] with n hz
  rw [← rescale_atScale h o (shrink_pos n) z hz]
  apply (sq_le_sq₀ dist_nonneg (div_nonneg dist_nonneg (shrink_pos n).le) |>.mpr
    (dist_rescale_le h o (shrink_pos n) (atScale h o (shrink n) z)
      (CATZero.mid h (atScale h o (shrink n) p) (atScale h o (shrink n) q)))).trans
  have hc := div_le_div_of_nonneg_right
    (CATZero.mid_cn h (atScale h o (shrink n) p) (atScale h o (shrink n) q)
      (atScale h o (shrink n) z)) (sq_nonneg (shrink n))
  convert hc using 1
  · simp only [div_pow]
  · simp only [approxDist, div_pow]
    ring

theorem exists_represented_mid (p q : TangentRay h o) :
    ∃ m : TangentCone h o,
      dist (p : TangentCone h o) m = dist p q / 2 ∧
      dist (q : TangentCone h o) m = dist p q / 2 ∧
      ∀ z : TangentCone h o, dist z m ^ 2 ≤
        (dist z p ^ 2 + dist z q ^ 2) / 2 - dist p q ^ 2 / 4 := by
  obtain ⟨m, hm, hmp, hmq⟩ := represented_midpoint_limit h o p q
  refine ⟨m, hmp, hmq, ?_⟩
  intro z
  induction z using Completion.induction_on with
  | hp => apply isClosed_le <;> fun_prop
  | ih z =>
    have ht := (((approxDist_tendsto h o z p).pow 2).add
      ((approxDist_tendsto h o z q).pow 2)).div_const 2
    have ht' := ((approxDist_tendsto h o p q).pow 2).div_const 4
    have hl := le_of_tendsto_of_tendsto ((tendsto_const_nhds.dist hm).pow 2)
      (ht.sub ht') (approxMid_cn h o p q z)
    simpa only [Completion.dist_eq] using hl

def representedMid (p q : TangentRay h o) : TangentCone h o :=
  (exists_represented_mid h o p q).choose

theorem representedMid_left (p q : TangentRay h o) :
    dist (p : TangentCone h o) (representedMid h o p q) = dist p q / 2 :=
  (exists_represented_mid h o p q).choose_spec.1

theorem representedMid_right (p q : TangentRay h o) :
    dist (q : TangentCone h o) (representedMid h o p q) = dist p q / 2 :=
  (exists_represented_mid h o p q).choose_spec.2.1

theorem representedMid_cn (p q : TangentRay h o) (z : TangentCone h o) :
    dist z (representedMid h o p q) ^ 2 ≤ (dist z p ^ 2 + dist z q ^ 2) / 2 -
      dist p q ^ 2 / 4 := (exists_represented_mid h o p q).choose_spec.2.2 z

theorem representedMid_swap (p q : TangentRay h o) :
    representedMid h o p q = representedMid h o q p := by
  have hc := representedMid_cn h o q p (representedMid h o p q)
  rw [dist_comm (representedMid h o p q) q, representedMid_right,
    dist_comm (representedMid h o p q) p, representedMid_left, dist_comm q p] at hc
  apply dist_eq_zero.mp
  nlinarith [dist_nonneg (x := representedMid h o p q) (y := representedMid h o q p)]

theorem representedMid_contraction (p q r : TangentRay h o) :
    dist (representedMid h o p q) (representedMid h o p r) ≤ dist q r / 2 := by
  have hc := representedMid_cn h o p r (representedMid h o p q)
  have hc' := representedMid_cn h o p q (r : TangentCone h o)
  rw [dist_comm (representedMid h o p q) p, representedMid_left,
    dist_comm (representedMid h o p q) r] at hc
  simp only [Completion.dist_eq] at hc'
  rw [dist_comm r p, dist_comm r q] at hc'
  have hn := dist_nonneg (x := q) (y := r)
  nlinarith [dist_nonneg (x := representedMid h o p q) (y := representedMid h o p r)]

theorem representedMid_lipschitz :
    LipschitzWith 1 (fun p : TangentRay h o × TangentRay h o => representedMid h o p.1 p.2) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  have h1 := representedMid_contraction h o p.2 p.1 q.1
  rw [representedMid_swap h o p.2 p.1, representedMid_swap h o p.2 q.1] at h1
  have h2 := representedMid_contraction h o q.1 p.2 q.2
  have ht := dist_triangle (representedMid h o p.1 p.2) (representedMid h o q.1 p.2)
    (representedMid h o q.1 q.2)
  rw [NNReal.coe_one, one_mul, Prod.dist_eq]
  have ha := le_max_left (dist p.1 q.1) (dist p.2 q.2)
  have hb := le_max_right (dist p.1 q.1) (dist p.2 q.2)
  linarith

def coneMid : TangentCone h o → TangentCone h o → TangentCone h o :=
  Completion.extension₂ (representedMid h o)

@[fun_prop] theorem continuous_coneMid :
    Continuous (fun p : TangentCone h o × TangentCone h o => coneMid h o p.1 p.2) :=
  (Completion.uniformContinuous_extension₂ (representedMid h o)).uniformContinuous.continuous

theorem coneMid_coe (p q : TangentRay h o) : coneMid h o p q = representedMid h o p q :=
  Completion.extension₂_coe_coe (f := representedMid h o)
    (representedMid_lipschitz h o).uniformContinuous p q

theorem coneMid_left (x y : TangentCone h o) :
    dist x (coneMid h o x y) = dist x y / 2 := by
  induction x, y using Completion.induction_on₂ with
  | hp => apply isClosed_eq <;> fun_prop
  | ih p q => rw [coneMid_coe, representedMid_left, Completion.dist_eq]


theorem coneMid_cn (x y z : TangentCone h o) :
    dist z (coneMid h o x y) ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  induction x, y using Completion.induction_on₂ with
  | hp => apply isClosed_le <;> fun_prop
  | ih p q =>
    rw [coneMid_coe, Completion.dist_eq]
    exact representedMid_cn h o p q z

end TangentCone
end HyperbolicObstruction

noncomputable section
namespace HyperbolicObstruction
open Filter Topology

/-- The complete-space direct method for a squared-distance strongly convex
functional. No local compactness is used. -/
theorem strongly_convex_minimum {Y : Type*} [MetricSpace Y] [CompleteSpace Y] [Nonempty Y]
    (M : Y → Y → Y) (f : Y → ℝ) (hf : Continuous f)
    (hb : BddBelow (Set.range f))
    (hc : ∀ x y, f (M x y) ≤ (f x + f y) / 2 - dist x y ^ 2 / 4) :
    ∃ p, ∀ z, f p ≤ f z := by
  obtain ⟨v, _, hv, hvr⟩ := exists_seq_tendsto_sInf (Set.range_nonempty f) hb
  choose u hu using hvr
  have hlow (z : Y) : sInf (Set.range f) ≤ f z := csInf_le hb (Set.mem_range_self z)
  have hC : CauchySeq u := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    have he := hv.eventually (gt_mem_nhds
      (show sInf (Set.range f) < sInf (Set.range f) + ε ^ 2 / 4 by
        nlinarith [sq_pos_of_pos hε]))
    obtain ⟨N, hN⟩ := eventually_atTop.mp he
    refine ⟨N, ?_⟩
    intro i hi j hj
    have hi' := hN i hi
    have hj' := hN j hj
    have hl := hlow (M (u i) (u j))
    have hc' := hc (u i) (u j)
    rw [hu i, hu j] at hc'
    nlinarith [dist_nonneg (x := u i) (y := u j)]
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hC
  have he : f p = sInf (Set.range f) := tendsto_nhds_unique
    ((hf.tendsto p).comp hp) (hv.congr' (Filter.Eventually.of_forall fun n => (hu n).symm))
  exact ⟨p, fun z => he ▸ hlow z⟩

/-- Iterating midpoints toward a minimizer sharpens the one-step midpoint
inequality to the exact variance inequality. -/
theorem strongly_convex_variance {Y : Type*} [MetricSpace Y]
    (M : Y → Y → Y) (hM : ∀ x y, dist x (M x y) = dist x y / 2)
    (f : Y → ℝ)
    (hc : ∀ x y, f (M x y) ≤ (f x + f y) / 2 - dist x y ^ 2 / 4)
    (p : Y) (hp : ∀ z, f p ≤ f z) (z : Y) : f p + dist p z ^ 2 ≤ f z := by
  let u : ℕ → Y := fun n => (M p)^[n] z
  have hd (n : ℕ) : dist p (u n) = (1 / 2 : ℝ) ^ n * dist p z := by
    induction n with
    | zero => simp [u]
    | succ n hn =>
      change dist p ((M p)^[n + 1] z) = _
      rw [Function.iterate_succ_apply', hM]
      change dist p (u n) / 2 = _
      rw [hn, pow_succ]
      ring
  have hf (n : ℕ) : f (u n) ≤ (1 - (1 / 2 : ℝ) ^ n) * f p +
      (1 / 2 : ℝ) ^ n * f z -
        (1 / 2 : ℝ) ^ n * (1 - (1 / 2 : ℝ) ^ n) * dist p z ^ 2 := by
    induction n with
    | zero => simp [u]
    | succ n hn =>
      have hh := hc p (u n)
      rw [hd n] at hh
      change f ((M p)^[n + 1] z) ≤ _
      rw [Function.iterate_succ_apply']
      change f (M p (u n)) ≤ _
      rw [pow_succ]
      nlinarith
  have hh (n : ℕ) : (1 - (1 / 2 : ℝ) ^ n) * dist p z ^ 2 ≤ f z - f p := by
    apply (mul_le_mul_iff_of_pos_left (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n)).mp
    nlinarith [hp (u n), hf n]
  have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim : Tendsto (fun n : ℕ => (1 - (1 / 2 : ℝ) ^ n) * dist p z ^ 2)
      atTop (𝓝 (dist p z ^ 2)) := by
    simpa only [sub_zero, one_mul] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).mul_const (dist p z ^ 2)
  have hh' := le_of_tendsto hlim (Filter.Eventually.of_forall hh)
  linarith

/-- Full CAT(0) comparison from complete CN midpoints. The division point
is constructed by minimizing a weighted squared-distance functional. -/
theorem catZero_of_midpoints {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    (M : Y → Y → Y)
    (hM : ∀ x y, dist x (M x y) = dist x y / 2)
    (hCN : ∀ x y z, dist z (M x y) ^ 2 ≤
      (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4) : CATZero Y := by
  intro x y
  let : Nonempty Y := ⟨x⟩
  have hpoint (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ∃ p : Y, dist x p = t * dist x y ∧ dist p y = (1 - t) * dist x y ∧
        ∀ z, dist z p ^ 2 ≤ (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 -
          t * (1 - t) * dist x y ^ 2 := by
    let f : Y → ℝ := fun z => (1 - t) * dist z x ^ 2 + t * dist z y ^ 2
    have hf : Continuous f := by dsimp only [f]; fun_prop
    have hb : BddBelow (Set.range f) := ⟨0, by
      rintro _ ⟨z, rfl⟩
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg _))
        (mul_nonneg ht.1 (sq_nonneg _))⟩
    have hc (a b : Y) : f (M a b) ≤ (f a + f b) / 2 - dist a b ^ 2 / 4 := by
      have h1 := mul_le_mul_of_nonneg_left (hCN a b x) (sub_nonneg.mpr ht.2)
      have h2 := mul_le_mul_of_nonneg_left (hCN a b y) ht.1
      simp only [dist_comm x, dist_comm y] at h1 h2
      dsimp only [f]
      nlinarith
    obtain ⟨p, hp⟩ := strongly_convex_minimum M f hf hb hc
    have hv := strongly_convex_variance M hM f hc p hp
    have hx := hv x
    have hy := hv y
    have hx' := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht.2)
    have hy' := mul_le_mul_of_nonneg_left hy ht.1
    simp only [f, dist_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero,
      zero_add, add_zero, dist_comm y x] at hx hy hx' hy'
    have hupper : f p ≤ t * (1 - t) * dist x y ^ 2 := by
      dsimp only [f]
      nlinarith
    have htri := dist_triangle x p y
    rw [dist_comm x p] at htri
    have hs : dist x y ^ 2 ≤ (dist p x + dist p y) ^ 2 :=
      (sq_le_sq₀ dist_nonneg (add_nonneg dist_nonneg dist_nonneg)).mpr htri
    have hs' := mul_le_mul_of_nonneg_left hs (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))
    have hlower : t * (1 - t) * dist x y ^ 2 ≤ f p := by
      dsimp only [f]
      nlinarith [sq_nonneg ((1 - t) * dist p x - t * dist p y)]
    have hfx : f p = t * (1 - t) * dist x y ^ 2 := le_antisymm hupper hlower
    have hpx : dist p x ≤ t * dist x y := by
      have hl := hlower
      dsimp only [f] at hl
      nlinarith [dist_nonneg (x := p) (y := x),
        mul_nonneg ht.1 (dist_nonneg (x := x) (y := y))]
    have hpy : dist p y ≤ (1 - t) * dist x y := by
      have hl := hlower
      dsimp only [f] at hl
      nlinarith [dist_nonneg (x := p) (y := y),
        mul_nonneg (sub_nonneg.mpr ht.2) (dist_nonneg (x := x) (y := y))]
    refine ⟨p, ?_, by linarith, ?_⟩
    · rw [dist_comm]
      linarith
    · intro z
      have hz := hv z
      rw [hfx, dist_comm p z] at hz
      exact (le_sub_iff_add_le.mpr (by simpa only [f, add_comm] using hz))
  choose point hleft hright hcomp using hpoint
  let γ : ℝ → Y := fun t => if ht : t ∈ Set.Icc (0 : ℝ) 1 then point t ht else x
  have hγ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : γ t = point t ht := dif_pos ht
  have hL (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : dist x (γ t) = t * dist x y := by
    rw [hγ t ht]; exact hleft t ht
  have hR (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : dist (γ t) y = (1 - t) * dist x y := by
    rw [hγ t ht]; exact hright t ht
  have hC (z : Y) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      dist z (γ t) ^ 2 ≤ (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 -
        t * (1 - t) * dist x y ^ 2 := by rw [hγ t ht]; exact hcomp t ht z
  refine ⟨γ, ⟨?_, ?_, ?_⟩, hC⟩
  · apply (dist_eq_zero.mp ?_).symm
    simpa only [zero_mul] using hL 0 (by norm_num)
  · apply dist_eq_zero.mp
    simpa only [sub_self, zero_mul] using hR 1 (by norm_num)
  · intro s hs t ht
    have hCN' := hC (γ s) t ht
    rw [dist_comm (γ s) x, hL s hs, hR s hs] at hCN'
    have ha : dist (γ s) (γ t) ≤ |s - t| * dist x y := by
      nlinarith [sq_abs (s - t), mul_nonneg (abs_nonneg (s - t)) (dist_nonneg (x := x) (y := y)),
        dist_nonneg (x := γ s) (y := γ t)]
    have hb1 := dist_triangle x (γ t) (γ s)
    have hb2 := dist_triangle x (γ s) (γ t)
    rw [hL s hs, hL t ht, dist_comm (γ t) (γ s)] at hb1
    rw [hL s hs, hL t ht] at hb2
    rcases le_total t s with hts | hst
    · rw [abs_of_nonneg (sub_nonneg.mpr hts)] at ha ⊢
      linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr hst)] at ha ⊢
      linarith


end HyperbolicObstruction
end
end
end
end
end
end
end
end
end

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


namespace OAI

section
section
noncomputable section
open scoped Topology ContinuousMap
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
namespace HyperbolicObstruction
open Filter Topology

namespace TangentCone
variable {X : Type*} [MetricSpace X] (h : CATZero X) (o : X)

/-- The constructed completed tangent cone is CAT(0). -/
theorem catZero : CATZero (TangentCone h o) :=
  catZero_of_midpoints (coneMid h o) (coneMid_left h o) (coneMid_cn h o)

end TangentCone
end HyperbolicObstruction

noncomputable section
namespace HyperbolicObstruction
namespace ConeData
variable {X : Type*} [MetricSpace X] (T : ConeData X)

/-- Two-vector affine combinations in a metric cone agree with its metric
segments; associativity has not been assumed. -/
theorem segment_eq_add_scale (h : CATZero X) (x y : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    CATZero.segment h x y t = T.add h (T.scale (1 - t) x) (T.scale t y) := by
  let z := T.add h (T.scale (1 - t) x) (T.scale t y)
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hn := T.normSq_add h (T.scale (1 - t) x) (T.scale t y)
  rw [T.normSq_scale ht', T.normSq_scale ht.1, T.pairing_scale ht' ht.1] at hn
  have hpx := T.pairing_add h x (T.scale (1 - t) x) (T.scale t y)
  rw [T.pairing_scale_right ht', T.pairing_scale_right ht.1, T.pairing_self] at hpx
  have hpy := T.pairing_add h y (T.scale (1 - t) x) (T.scale t y)
  rw [T.pairing_scale_right ht', T.pairing_scale_right ht.1, T.pairing_self,
    T.pairing_comm y x] at hpy
  have hxz := T.dist_sq x z
  have hyz := T.dist_sq y z
  have hxy := T.dist_sq x y
  change T.normSq z = _ at hn
  change _ ≤ T.pairing x z at hpx
  change _ ≤ T.pairing y z at hpy
  have hx : dist x z ≤ t * dist x y := by
    nlinarith [mul_nonneg ht.1 (dist_nonneg (x := x) (y := y)),
      dist_nonneg (x := x) (y := z)]
  have hy : dist z y ≤ (1 - t) * dist x y := by
    rw [dist_comm]
    nlinarith [mul_nonneg ht' (dist_nonneg (x := x) (y := y)),
      dist_nonneg (x := y) (y := z)]
  have htri := dist_triangle x z y
  symm
  exact CATZero.eq_segment_of_dist h ht (by linarith) (by linarith)

theorem parallel_scale {c d x : X} (hx : T.Parallel c d x) {r : ℝ} (hr : 0 ≤ r) :
    T.Parallel c d (T.scale r x) := by
  unfold Parallel at hx ⊢
  rw [T.pairing_scale_right hr, T.pairing_scale_right hr]
  nlinarith



end ConeData

namespace CATZero
variable {X : Type*} [MetricSpace X]

/-- Restricting a chosen CAT(0) segment gives the chosen segment, including
reversed subsegments. -/
theorem segment_between (h : CATZero X) (x y : X) {s u t : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    segment h (segment h x y s) (segment h x y u) t =
      segment h x y ((1 - t) * s + t * u) := by
  have hm : (1 - t) * s + t * u ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hs.1) (mul_nonneg ht.1 hu.1)
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hs.2),
        mul_nonneg ht.1 (sub_nonneg.mpr hu.2)]
  symm
  apply eq_segment_of_dist h ht
  · rw [(segment_spec h x y).2.2 s hs _ hm, (segment_spec h x y).2.2 s hs u hu]
    rw [show s - ((1 - t) * s + t * u) = t * (s - u) by ring, abs_mul,
      abs_of_nonneg ht.1]
    ring
  · rw [(segment_spec h x y).2.2 _ hm u hu, (segment_spec h x y).2.2 s hs u hu]
    rw [show (1 - t) * s + t * u - u = (1 - t) * (s - u) by ring, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr ht.2)]
    ring


end CATZero
end HyperbolicObstruction

noncomputable section
namespace HyperbolicObstruction
open Filter Topology UniformSpace
namespace TangentCone
variable {X : Type*} [MetricSpace X] (h : CATZero X)

/-- The log based at any point of a segment is distance preserving on that
segment, including pairs lying on opposite sides of the basepoint. -/
theorem log_dist_on_segment (x y : X) {v s u : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    dist (log h (CATZero.segment h x y v) (CATZero.segment h x y s))
      (log h (CATZero.segment h x y v) (CATZero.segment h x y u)) =
        dist (CATZero.segment h x y s) (CATZero.segment h x y u) := by
  rw [log, log, Completion.dist_eq, TangentRay.dist_def]
  change CATZero.tangentDist h (CATZero.segment h x y v)
    (CATZero.segment h x y s) (CATZero.segment h x y u) 1 1 = _
  apply tendsto_nhds_unique (CATZero.tangentDist_tendsto h (CATZero.segment h x y v)
    (CATZero.segment h x y s) (CATZero.segment h x y u) (by norm_num) (by norm_num))
  apply tendsto_const_nhds.congr'
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from eventually_mem_nhdsWithin,
    ht.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))] with t ht0 ht1
  rw [mul_one, CATZero.segment_between h x y hv hs ⟨ht0.le, ht1⟩,
    CATZero.segment_between h x y hv hu ⟨ht0.le, ht1⟩]
  have hv' (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
      (1 - t) * v + t * a ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) hv.1) (mul_nonneg ht0.le ha.1)
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hv.2),
        mul_nonneg ht0.le (sub_nonneg.mpr ha.2)]
  rw [(CATZero.segment_spec h x y).2.2 _ (hv' s hs) _ (hv' u hu),
    (CATZero.segment_spec h x y).2.2 s hs u hu,
    show (1 - t) * v + t * s - ((1 - t) * v + t * u) = t * (s - u) by ring,
    abs_mul, abs_of_pos ht0]
  field_simp

theorem log_dist_mid_endpoints (x y : X) :
    dist (log h (CATZero.mid h x y) x) (log h (CATZero.mid h x y) y) = dist x y := by
  have he := log_dist_on_segment h x y
    (v := 1 / 2) (s := 0) (u := 1) (by norm_num) (by norm_num) (by norm_num)
  change dist (log h (CATZero.mid h x y) (CATZero.segment h x y 0))
    (log h (CATZero.mid h x y) (CATZero.segment h x y 1)) =
      dist (CATZero.segment h x y 0) (CATZero.segment h x y 1) at he
  rw [(CATZero.segment_spec h x y).1, (CATZero.segment_spec h x y).2.1] at he
  exact he

theorem opposite_mid_logs (x y : X) :
    (coneData h (CATZero.mid h x y)).Opposite
      (log h (CATZero.mid h x y) x) (log h (CATZero.mid h x y) y) := by
  constructor
  · rw [normSq_log, normSq_log, CATZero.dist_mid_right,
      dist_comm (CATZero.mid h x y) x, CATZero.dist_left_mid]
  · unfold ConeData.pairing
    rw [normSq_log, normSq_log, log_dist_mid_endpoints, CATZero.dist_mid_right,
      dist_comm (CATZero.mid h x y) x, CATZero.dist_left_mid]
    ring

theorem pairing_log_ge (o x y : X) :
    (dist o x ^ 2 + dist o y ^ 2 - dist x y ^ 2) / 2 ≤
      (coneData h o).pairing (log h o x) (log h o y) := by
  have hd := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr (dist_log_le h o x y)
  unfold ConeData.pairing
  rw [normSq_log, normSq_log]
  linarith

/-- Equality in the original midpoint CN comparison puts the opposite
endpoint logs and the third log in their common parallel set, and the log
preserves both remaining triangle sides. -/
theorem midpoint_equality_parallel (o x y : X)
    (heq : dist o (CATZero.mid h x y) ^ 2 =
      (dist o x ^ 2 + dist o y ^ 2) / 2 - dist x y ^ 2 / 4) :
    (coneData h (CATZero.mid h x y)).Parallel
      (log h (CATZero.mid h x y) x) (log h (CATZero.mid h x y) y)
        (log h (CATZero.mid h x y) o) ∧
    dist (log h (CATZero.mid h x y) o) (log h (CATZero.mid h x y) x) = dist o x ∧
    dist (log h (CATZero.mid h x y) o) (log h (CATZero.mid h x y) y) = dist o y := by
  let m := CATZero.mid h x y
  let T := coneData h m
  let H := catZero h m
  have hop := opposite_mid_logs h x y
  have hc := T.opposite_pairing H hop (log h m o)
  have hx := pairing_log_ge h m x o
  have hy := pairing_log_ge h m y o
  have hmx : dist m x = dist x y / 2 := by
    rw [dist_comm]; exact CATZero.dist_left_mid h x y
  have hmy : dist m y = dist x y / 2 := CATZero.dist_mid_right h x y
  have hmo : dist m o ^ 2 = (dist o x ^ 2 + dist o y ^ 2) / 2 - dist x y ^ 2 / 4 := by
    rwa [dist_comm] at heq
  rw [hmx, hmo, dist_comm x o] at hx
  rw [hmy, hmo, dist_comm y o] at hy
  have hpar : T.Parallel (log h m x) (log h m y) (log h m o) := by
    unfold ConeData.Parallel
    dsimp only [T] at hc ⊢
    linarith
  refine ⟨hpar, ?_, ?_⟩
  · have hd := T.dist_sq (log h m x) (log h m o)
    dsimp only [T] at hd
    rw [normSq_log, normSq_log, hmx, hmo, dist_comm (log h m x) (log h m o)] at hd
    nlinarith [dist_nonneg (x := log h m o) (y := log h m x), dist_nonneg (x := o) (y := x)]
  · have hd := T.dist_sq (log h m y) (log h m o)
    dsimp only [T] at hd
    rw [normSq_log, normSq_log, hmy, hmo, dist_comm (log h m y) (log h m o)] at hd
    nlinarith [dist_nonneg (x := log h m o) (y := log h m y), dist_nonneg (x := o) (y := y)]




end TangentCone
end HyperbolicObstruction

noncomputable section
namespace HyperbolicObstruction
namespace CATZero
variable {X : Type*} [MetricSpace X]




end CATZero

namespace TangentCone
variable {X : Type*} [MetricSpace X] (h : CATZero X)


end TangentCone
end HyperbolicObstruction

noncomputable section
namespace HyperbolicObstruction
namespace ConeData
variable {X : Type*} [MetricSpace X] (T : ConeData X)




end ConeData

namespace TangentCone
open Filter Topology UniformSpace
variable {X : Type*} [MetricSpace X] (h : CATZero X)

theorem log_radial (o x : X) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    log h o (CATZero.segment h o x t) = (coneData h o).scale t (log h o x) := by
  change log h o (CATZero.segment h o x t) = scaleN h o t.toNNReal (log h o x)
  rw [log, log, scaleN_coe]
  apply dist_eq_zero.mp
  rw [Completion.dist_eq, TangentRay.dist_def]
  dsimp only [TangentRay.log, TangentRay.scale, NNReal.coe_one, NNReal.coe_mul, mul_one]
  rw [Real.coe_toNNReal _ ht.1, mul_one,
    CATZero.tangentDist_radial_left h o x x ht (by norm_num) ht.1,
    one_mul, CATZero.tangentDist_same]
  simp



end TangentCone
end HyperbolicObstruction

noncomputable section

end
end
end
end
end
end
end
end
end
end
end
end
end
end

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


namespace OAI

section
section
noncomputable section
open scoped Topology ContinuousMap
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section

namespace HyperbolicObstruction
namespace CATZero
variable {X : Type*} [MetricSpace X]


end CATZero
namespace TangentCone
variable {X : Type*} [MetricSpace X] (h : CATZero X)




end TangentCone
end HyperbolicObstruction

noncomputable section
namespace HyperbolicObstruction

/-- Squared metric data for the unit square, in cyclic order. -/
structure MetricSquare {X : Type*} [MetricSpace X] (p q r s : X) : Prop where
  side₀ : dist p q ^ 2 = 1
  side₁ : dist q r ^ 2 = 1
  side₂ : dist r s ^ 2 = 1
  side₃ : dist s p ^ 2 = 1
  diagonal₀ : dist p r ^ 2 = 2
  diagonal₁ : dist q s ^ 2 = 2


/-- Full incidences among the six lines AB, AC, AD, BC, BD, CD at A,B,C,D.
These are exactly the doubled fans of the source. -/
def fullLines : Fin 4 → Finset (Fin 6) :=
  ![{0, 1, 2}, {0, 3, 4}, {1, 3, 5}, {2, 4}]

/-- The specific subconfiguration used by the source obstruction. This is
metric input to a contradiction, not an assumed existence assertion. All its
conditions are consequences asserted by source Proposition `configuration`;
the existence-from-actions direction remains a separate obligation. -/
structure FiniteObstructionData {X : Type*} [MetricSpace X] (h : CATZero X) where
  c : X
  x : Fin 4 → X
  y : Fin 4 → X
  line : Fin 6 → X
  radiusX : ∀ i, dist c (x i) ^ 2 = 3 / 4
  radiusY : ∀ i, dist c (y i) ^ 2 = 3 / 4
  radiusLine : ∀ i, dist c (line i) ^ 2 = 3 / 4
  lineDist : ∀ a b, a ≠ b → dist (line a) (line b) ^ 2 = 2
  lineFlat : ∀ a b, a ≠ b → dist c (CATZero.mid h (line a) (line b)) ^ 2 = 1 / 4
  square : ∀ i a b, a ∈ fullLines i → b ∈ fullLines i → a ≠ b →
    MetricSquare (x i) (line a) (y i) (line b)
  twoStepX : dist (x 2) (x 3) ^ 2 = 2
  twoStepY : dist (y 2) (x 3) ^ 2 = 2
  loose : dist (line 5) (x 3) ^ 2 = 1
  missing : 3 ≤ dist (y 3) (line 5) ^ 2
  fractional : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
    t ^ 2 * (1 / 2 + 1) ≤
      dist (CATZero.segment h (line 5) (CATZero.mid h (x 2) (y 2)) t)
        (CATZero.segment h (line 5) (x 3) t) ^ 2


end HyperbolicObstruction

noncomputable section
namespace HyperbolicObstruction
namespace CATZero
open Filter Topology
variable {X : Type*} [MetricSpace X]

/-- The elementary endpoint estimate behind first variation: fixing one
radial endpoint changes a comparison product by at most a first-order error.
It follows from the triangle inequality and convexity of the real square. -/
theorem radialPairing_endpoint_gap (h : CATZero X) (o x y : X) {a b : ℝ}
    (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hb : b ∈ Set.Ioc (0 : ℝ) 1) :
    2 * b * (radialPairing h o x y a b - radialPairing h o x y a 1) ≤
      a * dist o x ^ 2 := by
  let u := dist (segment h o x a) (segment h o y b)
  let v := dist (segment h o x a) y
  have htri : v ≤ u + (1 - b) * dist o y := by
    have he := dist_triangle (segment h o x a) (segment h o y b) y
    rw [segment_right h o y ⟨hb.1.le, hb.2⟩] at he
    exact he
  have huv : v ^ 2 ≤ (u + (1 - b) * dist o y) ^ 2 := by
    have hv : 0 ≤ v := dist_nonneg
    have hu : 0 ≤ u := dist_nonneg
    nlinarith [mul_nonneg (sub_nonneg.mpr hb.2) (dist_nonneg (x := o) (y := y))]
  have hs : b * v ^ 2 ≤ u ^ 2 + b * (1 - b) * dist o y ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left huv hb.1.le,
      mul_nonneg (sub_nonneg.mpr hb.2) (sq_nonneg (u - b * dist o y))]
  have he₁ : 2 * a * radialPairing h o x y a 1 =
      a ^ 2 * dist o x ^ 2 + dist o y ^ 2 - v ^ 2 := by
    dsimp [radialPairing, v]
    rw [(segment_spec h o y).2.1]
    field_simp [ha.1.ne', hb.1.ne']
  have he₂ : 2 * a * b * radialPairing h o x y a b =
      a ^ 2 * dist o x ^ 2 + b ^ 2 * dist o y ^ 2 - u ^ 2 := by
    dsimp [radialPairing, u]
    field_simp [ha.1.ne', hb.1.ne']
  apply (mul_le_mul_iff_of_pos_left ha.1).mp
  have he₁' := congrArg (fun z : ℝ => b * z) he₁
  nlinarith [mul_nonneg hb.1.le (mul_nonneg (sq_nonneg a) (sq_nonneg (dist o x)))]

/-- First-variation comparison product along a quadratic radial parameter.
This suffices for the minimizer argument and avoids any assumed angle theorem. -/
theorem radialPairing_endpoint_tendsto (h : CATZero X) (o x y : X) :
    Tendsto (fun t : ℝ => radialPairing h o x y (t ^ 2) 1) (𝓝[>] 0)
      (𝓝 (tangentPairing h o x y)) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have htp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  have hlim := radialPairing_tendsto h o x y (by simpa using ht.pow 2) ht
    (htp.mono fun _ hh => sq_pos_of_pos hh) htp
  have hlo : Tendsto (fun t : ℝ => radialPairing h o x y (t ^ 2) t -
      t * dist o x ^ 2 / 2) (𝓝[>] 0) (𝓝 (tangentPairing h o x y)) := by
    simpa using hlim.sub ((ht.mul_const (dist o x ^ 2)).div_const 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
  · filter_upwards [htp, ht.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))]
      with t ht0 ht1
    have hts : t ^ 2 ∈ Set.Ioc (0 : ℝ) 1 := ⟨sq_pos_of_pos ht0, by nlinarith⟩
    have he := radialPairing_endpoint_gap h o x y hts ⟨ht0, ht1⟩
    apply (mul_le_mul_iff_of_pos_left ht0).mp
    nlinarith
  · filter_upwards [htp, ht.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))]
      with t ht0 ht1
    exact radialPairing_le_tangentPairing h o x y ⟨sq_pos_of_pos ht0, by nlinarith⟩
      (by norm_num)

end CATZero
end HyperbolicObstruction

noncomputable section
namespace HyperbolicObstruction
namespace CATZero
open Filter Topology
variable {X : Type*} [MetricSpace X] {ι : Type*} [Fintype ι]


end CATZero
end HyperbolicObstruction

noncomputable section
namespace HyperbolicObstruction
namespace TangentCone
open UniformSpace
variable {X : Type*} [MetricSpace X] (h : CATZero X) (o : X)

theorem pairing_ray_log (p : TangentRay h o) (y : X) :
    (coneData h o).pairing (p : TangentCone h o) (log h o y) =
      (p.weight : ℝ) * CATZero.tangentPairing h o p.point y := by
  unfold ConeData.pairing ConeData.normSq
  change (dist (vertex h o) (p : TangentCone h o) ^ 2 +
    dist (vertex h o) (log h o y) ^ 2 - dist (p : TangentCone h o) (log h o y) ^ 2) / 2 = _
  rw [dist_vertex_log, vertex, log, Completion.dist_eq, Completion.dist_eq,
    TangentRay.dist_vertex, TangentRay.dist_sq]
  dsimp only [TangentRay.log, NNReal.coe_one]
  ring



end TangentCone
end HyperbolicObstruction

noncomputable section

end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end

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
# Joint limits of placement prices in a pointed rescaling

The transport bound for the price of a placed tensor controls its rescaled
value by the sum of the rescaled distances of the indices to a single site.
Thus one ultrafilter can be used for every placement and every tensor. The
transport bound and the zero price of a collapsed placement pass to the limit.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Topology HyperbolicObstruction


/-- The limit along a common ultrafilter of the price of a placed tensor. -/
noncomputable def blowupPriceFamily {I Y A : Type*} {X : I → Type*} (u : Ultrafilter I) (scale : I → ℝ)
    (point : ∀ i, Y → X i) (price : ∀ i, (A → X i) → ℝ) (x : A → Y) : ℝ :=
  limUnder (u : Filter I) (fun i => price i (point i ∘ x) / scale i)

/-- A price obeying the finite weighted transport bound has a limit at every
placement in a pointed blowup. In the spectral-space application the weight of
an index is the base-two logarithm of its local dimension. -/
theorem blowupPriceFamily_spec {I Y A : Type*} {X : I → Type*} [∀ i, PseudoMetricSpace (X i)] [PseudoMetricSpace Y]
    [Fintype A] (u : Ultrafilter I) (scale : I → ℝ) (hs : ∀ i, 0 < scale i)
    (point : ∀ i, Y → X i) (y₀ : Y)
    (hdist : ∀ p q, Tendsto (fun i => dist (point i p) (point i q) / scale i)
      (u : Filter I) (𝓝 (dist p q)))
    (w : A → ℝ) (price : ∀ i, (A → X i) → ℝ)
    (hzero : ∀ i (p : X i), price i (fun _ => p) = 0)
    (htransport : ∀ i x y, dist (price i x) (price i y) ≤ ∑ a, dist (x a) (y a) * w a) :
    (∀ x : A → Y, Tendsto (fun i => price i (point i ∘ x) / scale i)
      (u : Filter I) (𝓝 (blowupPriceFamily u scale point price x))) ∧
    (∀ y : Y, blowupPriceFamily u scale point price (fun _ => y) = 0) ∧
    ∀ x y : A → Y, dist (blowupPriceFamily u scale point price x) (blowupPriceFamily u scale point price y)
      ≤ ∑ a, dist (x a) (y a) * w a := by
  let v (x : A → Y) (i : I) := price i (point i ∘ x) / scale i
  let cost (x y : A → Y) (i : I) := ∑ a, (dist (point i (x a)) (point i (y a)) / scale i) * w a
  have hcost (x y : A → Y) : Tendsto (cost x y) (u : Filter I) (𝓝 (∑ a, dist (x a) (y a) * w a)) :=
    tendsto_finsetSum _ (fun a _ => (hdist (x a) (y a)).mul_const (w a))
  have hle (x y : A → Y) (i : I) : dist (v x i) (v y i) ≤ cost x y i := by
    have hh := div_le_div_of_nonneg_right (htransport i (point i ∘ x) (point i ∘ y)) (hs i).le
    simp only [v, cost, Real.dist_eq, ← sub_div, abs_div, abs_of_pos (hs i)]
    simpa only [Real.dist_eq, Finset.sum_div, div_mul_eq_mul_div, Function.comp_apply] using hh
  have hconstant (y : Y) (i : I) : v (fun _ => y) i = 0 := by
    change price i (fun _ => point i y) / scale i = 0
    rw [hzero, zero_div]
  have hlim (x : A → Y) : Tendsto (v x) (u : Filter I) (𝓝 (blowupPriceFamily u scale point price x)) := by
    let c : A → Y := fun _ => y₀
    let B := (∑ a, dist (x a) (c a) * w a) + 1
    have hB : ∀ᶠ i in (u : Filter I), cost x c i < B :=
      (hcost x c).eventually (gt_mem_nhds (lt_add_one _))
    have hmem : Metric.closedBall (0 : ℝ) B ∈ u.map (v x) := by
      apply hB.mono
      intro i hi
      have h := hle x c i
      rw [show v c i = 0 from hconstant y₀ i] at h
      exact h.trans hi.le
    obtain ⟨a, _, ha⟩ := (isCompact_closedBall (0 : ℝ) B).ultrafilter_le_nhds' _ hmem
    exact tendsto_nhds_limUnder ⟨a, ha⟩
  refine ⟨hlim, fun y => tendsto_nhds_unique (hlim _)
    (tendsto_const_nhds.congr fun i => (hconstant y i).symm), ?_⟩
  exact fun x y => le_of_tendsto_of_tendsto ((hlim x).dist (hlim y)) (hcost x y)
    (Eventually.of_forall (hle x y))


/-- Compatibility of prices with grouping sites or inserting trivial slots
passes through a blowup along the same map of site labels. -/
theorem blowupPriceFamily_reindex {I Y A B : Type*} {X : I → Type*} (u : Ultrafilter I) (scale : I → ℝ)
    (point : ∀ i, Y → X i) (e : A → B) (P : ∀ i, (A → X i) → ℝ) (Q : ∀ i, (B → X i) → ℝ)
    (he : ∀ i (x : B → X i), P i (x ∘ e) = Q i x) (y : B → Y) :
    blowupPriceFamily u scale point P (y ∘ e) = blowupPriceFamily u scale point Q y := by
  unfold blowupPriceFamily
  congr 1
  funext i
  rw [← he i (point i ∘ y)]
  rfl

/-- A wire, whose price is the distance of its two endpoints, retains exactly
the distance of the limiting placement. -/
theorem blowupPriceFamily_wire {I Y : Type*} {X : I → Type*} [∀ i, PseudoMetricSpace (X i)] [PseudoMetricSpace Y]
    (u : Ultrafilter I) (scale : I → ℝ) (point : ∀ i, Y → X i)
    (hdist : ∀ p q, Tendsto (fun i => dist (point i p) (point i q) / scale i)
      (u : Filter I) (𝓝 (dist p q))) (x : Fin 2 → Y) :
    blowupPriceFamily u scale point (fun i (z : Fin 2 → X i) => dist (z 0) (z 1)) x = dist (x 0) (x 1) :=
  (hdist (x 0) (x 1)).limUnder_eq

/-- On a fixed set of sites, joint convergence of tensor prices and their
common normalization gives a single spectral point for all the limiting
prices. Only tensors admitting a restriction to the unit need a log-price.
The limiting normalization may vanish. -/
theorem normalizedSpectralPrice_limit {I S R : Type*} [Semiring S]
    (restricts : S → S → Prop) (hrank : ∀ x, ∃ n : ℕ, restricts x n)
    (u : Ultrafilter I) (φ : I → normalizedSpectrum restricts) {c : I → ℝ} {d : ℝ}
    (hc : Tendsto c (u : Filter I) (𝓝 d)) (tensor : R → S) (hunit : ∀ t, restricts 1 (tensor t))
    (price : R → ℝ)
    (hprice : ∀ x, Tendsto (fun i => c i * Real.logb 2 ((φ i).val (tensor x) : ℝ))
      (u : Filter I) (𝓝 (price x))) :
    ∃ ψ : normalizedSpectrum restricts, ∀ x, price x = d * Real.logb 2 (ψ.val (tensor x) : ℝ) := by
  let : CompactSpace (normalizedSpectrum restricts) :=
    isCompact_iff_compactSpace.mp (isCompact_normalizedSpectrum restricts hrank)
  obtain ⟨ψ, _, hψ⟩ := isCompact_univ.ultrafilter_le_nhds' (u.map φ) (show Set.univ ∈ u.map φ from Filter.univ_mem)
  have hφ : Tendsto φ (u : Filter I) (𝓝 ψ) := hψ
  exact ⟨ψ, fun x => tendsto_nhds_unique (hprice x)
    (hc.mul (((continuous_log_price (hunit x)).tendsto ψ).comp hφ))⟩

/-- Finite sets of distinct limiting sites have distinct representatives
eventually, even when the maps approximating the entire cone are not injective. -/
theorem eventually_injOn_of_rescaled_dist {I Y : Type*} {X : I → Type*} [∀ i, PseudoMetricSpace (X i)] [MetricSpace Y]
    (l : Filter I) (scale : I → ℝ) (point : ∀ i, Y → X i)
    (hdist : ∀ p q, Tendsto (fun i => dist (point i p) (point i q) / scale i)
      l (𝓝 (dist p q))) (s : Finset Y) :
    ∀ᶠ i in l, Set.InjOn (point i) s := by
  have hev (p q : Y) : ∀ᶠ i in l, point i p = point i q → p = q := by
    by_cases hpq : p = q
    · exact Eventually.of_forall fun _ _ => hpq
    · filter_upwards [(hdist p q).eventually (lt_mem_nhds (dist_pos.mpr hpq))] with i hi he
      simp [he] at hi
  filter_upwards [(s.eventually_all).2 fun p _ => (s.eventually_all).2 fun q _ => hev p q]
    with i hi
  exact fun p hp q hq => hi p hp q hq

/-- If the original prices on each placement of distinct sites admit a common
spectral point normalized by the binary full diagonal, the same is true after
rescaling and passing to the tangent limit. All tensors on the finite set of
sites use the same limiting spectral point. -/
theorem blowupPriceFamily_spectral {I Y A S R : Type*} {X : I → Type*}
    [∀ i, PseudoMetricSpace (X i)] [MetricSpace Y] [Fintype A] [Semiring S]
    (restricts : S → S → Prop) (hrank : ∀ x, ∃ n : ℕ, restricts x n)
    (u : Ultrafilter I) (scale : I → ℝ) (point : ∀ i, Y → X i)
    (hdist : ∀ p q, Tendsto (fun i => dist (point i p) (point i q) / scale i)
      (u : Filter I) (𝓝 (dist p q)))
    (tensor : R → S) (hunit : ∀ t, restricts 1 (tensor t))
    (δ : ∀ i, (A → X i) → ℝ) (price : R → ∀ i, (A → X i) → ℝ)
    (hnormal : ∀ i (x : A → X i), Function.Injective x → ∃ φ : normalizedSpectrum restricts,
      ∀ t, price t i x = δ i x * Real.logb 2 (φ.val (tensor t) : ℝ))
    (p : A → Y) (hp : Function.Injective p)
    (hδ : Tendsto (fun i => δ i (point i ∘ p) / scale i) (u : Filter I)
      (𝓝 (blowupPriceFamily u scale point δ p)))
    (hprice : ∀ t, Tendsto (fun i => price t i (point i ∘ p) / scale i)
      (u : Filter I) (𝓝 (blowupPriceFamily u scale point (price t) p))) :
    ∃ ψ : normalizedSpectrum restricts, ∀ t,
      blowupPriceFamily u scale point (price t) p = blowupPriceFamily u scale point δ p * Real.logb 2 (ψ.val (tensor t) : ℝ) := by
  classical
  let valid (i : I) (φ : normalizedSpectrum restricts) :=
    ∀ t, price t i (point i ∘ p) = δ i (point i ∘ p) * Real.logb 2 (φ.val (tensor t) : ℝ)
  have hvalid : ∀ᶠ i in (u : Filter I), ∃ φ, valid i φ := by
    filter_upwards [eventually_injOn_of_rescaled_dist (u : Filter I) scale point hdist
      (Finset.univ.image p)] with i hi
    apply hnormal
    intro a b he
    exact hp (hi (Finset.mem_image_of_mem p (Finset.mem_univ a))
      (Finset.mem_image_of_mem p (Finset.mem_univ b)) he)
  obtain ⟨_, φ₀, _⟩ := hvalid.exists
  let φ (i : I) := if h : ∃ φ, valid i φ then h.choose else φ₀
  have he : ∀ᶠ i in (u : Filter I), valid i (φ i) := hvalid.mono fun i hi => by
    simpa only [φ, dif_pos hi] using hi.choose_spec
  apply normalizedSpectralPrice_limit restricts hrank u φ hδ tensor hunit
  intro t
  apply (hprice t).congr'
  filter_upwards [he] with i hi
  rw [hi t]
  ring


end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

@[expose] public section


/-!
# Spectral prices on metric blowups

All placed tensors on all finite site sets use one ultrafilter. A finite
placement of distinct sites stays injective eventually, so compactness of the
normalized spectrum in its original tensor semiring supplies its limiting
spectral point. The completed CAT(0) tangent cone is such a blowup.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace SpectralPlacementPrices

open Filter Topology HyperbolicObstruction SiteTensor

variable {K X Y L : Type*} [Field K] [PseudoMetricSpace X] [MetricSpace Y]

/-- Spectral placement prices on a space whose distances are ultralimits of
rescaled distances in a family of spectral spaces. -/
def blowupFamily {Z : L → Type*} [∀ i, PseudoMetricSpace (Z i)]
    (H : ∀ i, SpectralPlacementPrices K (Z i))
    (u : Ultrafilter L) (scale : L → ℝ) (hs : ∀ i, 0 < scale i)
    (point : ∀ i, Y → Z i) (y₀ : Y)
    (hdist : ∀ p q, Tendsto (fun i => dist (point i p) (point i q) / scale i)
      (u : Filter L) (𝓝 (dist p q))) :
    SpectralPlacementPrices K Y := by
  have spec {I : Type} [Fintype I] (T : Raw.{0} I K) :=
    blowupPriceFamily_spec u scale hs point y₀ hdist _ (fun i => (H i).price T)
      (fun i => (H i).collapsed T) (fun i => (H i).transport T)
  refine {
    price := fun T => blowupPriceFamily u scale point (fun i => (H i).price T)
    zero_tensor := ?_
    collapsed := fun T => (spec T).2.1
    group := fun T σ => blowupPriceFamily_reindex u scale point σ _ _ (fun i => (H i).group T σ)
    wire := ?_
    transport := fun T => (spec T).2.2
    dist_le_diagonal := ?_
    normalized := ?_ }
  · intro I _ T h x
    apply tendsto_nhds_unique ((spec T).1 x)
    simpa only [fun i => (H i).zero_tensor T h, zero_div] using
      (tendsto_const_nhds (x := (0 : ℝ)) : Tendsto _ (u : Filter L) _)
  · intro x
    rw [show (fun i => (H i).price (Raw.diagonal (Fin 2) K (Fin 2))) =
        (fun i (y : Fin 2 → Z i) => dist (y 0) (y 1)) from
      funext fun i => funext (H i).wire]
    exact blowupPriceFamily_wire u scale point hdist x
  · intro I _ x a b
    apply le_of_tendsto_of_tendsto (hdist (x a) (x b)) ((spec _).1 x)
    exact Eventually.of_forall fun i => div_le_div_of_nonneg_right
      ((H i).dist_le_diagonal (point i ∘ x) a b) (hs i).le
  · intro I _ _ x
    let R := {T : Raw.{0} I K // T.coeff ≠ 0}
    obtain ⟨ψ, hψ⟩ := blowupPriceFamily_spectral (fun a b : TensorClass.{0} I K => a ≤ b) exists_le_natCast
      u scale point hdist (fun T : R => ofRaw T.val)
      (fun T => ofRaw_one_le_of_nonzero T.val T.prop)
      (fun i => (H i).price (Raw.diagonal I K (Fin 2))) (fun (T : R) i => (H i).price T.val)
      (fun i x hx => by
        obtain ⟨φ, hφ⟩ := (H i).normalized ⟨x, hx⟩
        exact ⟨φ, fun T => hφ T.val T.prop⟩)
      x x.injective ((spec _).1 x) (fun T => (spec T.val).1 x)
    exact ⟨ψ, fun T hT => hψ ⟨T, hT⟩⟩

/-- Representatives of a placement compute the price of its tensor in the
resulting spectral space, jointly along the given ultrafilter. -/
theorem tendsto_blowupFamily_price {Z : L → Type*} [∀ i, PseudoMetricSpace (Z i)]
    (H : ∀ i, SpectralPlacementPrices K (Z i)) (u : Ultrafilter L)
    (scale : L → ℝ) (hs : ∀ i, 0 < scale i) (point : ∀ i, Y → Z i) (y₀ : Y)
    (hdist : ∀ p q, Tendsto (fun i => dist (point i p) (point i q) / scale i)
      (u : Filter L) (𝓝 (dist p q)))
    {A : Type} [Fintype A] (T : Raw.{0} A K) (p : A → Y) :
    Tendsto (fun i => (H i).price T (point i ∘ p) / scale i) (u : Filter L)
      (𝓝 ((blowupFamily H u scale hs point y₀ hdist).price T p)) :=
  (blowupPriceFamily_spec u scale hs point y₀ hdist _ (fun i => (H i).price T)
    (fun i => (H i).collapsed T) (fun i => (H i).transport T)).1 p

/-- Spectral placement prices on a space whose distances are ultralimits of
rescaled distances in a spectral space. -/
def blowup (H : SpectralPlacementPrices K X)
    (u : Ultrafilter L) (scale : L → ℝ) (hs : ∀ i, 0 < scale i)
    (point : L → Y → X) (y₀ : Y)
    (hdist : ∀ p q, Tendsto (fun i => dist (point i p) (point i q) / scale i)
      (u : Filter L) (𝓝 (dist p q))) :
    SpectralPlacementPrices K Y :=
  blowupFamily (fun _ => H) u scale hs point y₀ hdist


end SpectralPlacementPrices

end

end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

@[expose] public section


namespace OAI

noncomputable section
open Set MeasureTheory
open scoped BigOperators ContDiff ENNReal
namespace AffineBernstein
open intervalIntegral
open scoped Pointwise

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def linearIsometrySphereHomeomorph (f : E ≃ₗᵢ[ℝ] F) :
    Metric.sphere (0:E) 1 ≃ₜ Metric.sphere (0:F) 1 :=
  f.toHomeomorph.sets (by ext x; simp)

@[simp] lemma linearIsometrySphereHomeomorph_coe (f : E ≃ₗᵢ[ℝ] F)
    (e : Metric.sphere (0:E) 1) :
    ((linearIsometrySphereHomeomorph f e : Metric.sphere (0:F) 1) : F) = f e := rfl


variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]

/- The Haar-induced sphere measure is preserved by every linear isometry.
No surface-measure normalization or Jacobian identity is assumed. -/

end AffineBernstein
end

end OAI

end
end

section

@[expose] public section


/-! # Surface measure in the flat diagonal law

The area measure on the unit sphere is scaled by the reciprocal of the mean
support of a unit segment, so that every segment has width equal to its length.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory Metric AffineBernstein
open scoped ENNReal InnerProductSpace

section
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local notation "S" => sphere (0 : E) 1
local notation "σ₀" => Measure.toSphere (volume : Measure E)

/-- The support integral of a unit segment against surface area. -/
def segmentMoment (e : S) := ∫ n : S, max 0 ⟪(n : E), (e : E)⟫_ℝ ∂σ₀

theorem segmentMoment_pos (e : S) : 0 < segmentMoment e := by
  have he : ‖(e : E)‖ = 1 := by simp
  apply Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := e)
  · exact continuous_const.max (continuous_subtype_val.inner continuous_const)
  · exact HasCompactSupport.of_compactSpace _
  · exact fun _ ↦ le_max_left _ _
  · simp [he]


/-- The rotation-invariant surface measure in the sphere formula for mean width. -/
def widthSphereMeasure (e : S) : Measure S := ENNReal.ofReal (segmentMoment e)⁻¹ • σ₀


instance (e : S) : IsFiniteMeasure (widthSphereMeasure e) :=
  Measure.smul_finite σ₀ ENNReal.ofReal_ne_top

instance (e : S) : Measure.IsOpenPosMeasure (widthSphereMeasure e) :=
  Measure.isOpenPosMeasure_smul σ₀ (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr (segmentMoment_pos e)))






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
# ZbChordTri (T2): supplementary angles at differentiability points (ModZt)

Let `P` be the `l`-point of a geodesic `[x, y]` in a CAT(0) space, `0 < l < 1`, and let
`f(μ) = d(z, [x,y](μ))²` be differentiable at `l`. Then, in the completed tangent cone at `P`,

`(1-l)·|log x - log z|² + l·|log y - log z|² ≤ l(1-l)·d(x,y)² + d(P,z)²`.

Together with the reverse inequality (`opposite_pairing`, i.e. CN in the cone) this says that
`log z` lies in the parallel set of the opposite pair `log x, log y` (supplementary angles).

The proof is metric. For each side `a ∈ {x, y}` apply CN at the `t`-point of `[P, z]` from the
`t`-point of `[P, a]`, which is a point of `[x, y]` (`zt_tangent_side`). Divide by `t²` and pass to
the limit with the one-sided derivative of `f`. The two first-order terms cancel in the weighted sum.
-/

namespace APSPResearch
namespace Modular

open Filter Topology UniformSpace
open OAI OAI.HyperbolicObstruction

section
variable {Y : Type*} [MetricSpace Y] (hY : CATZero Y)

theorem zt_dist_log_tendsto (P a b : Y) :
    Tendsto (fun t => dist (CATZero.segment hY P a t) (CATZero.segment hY P b t) / t)
      (𝓝[>] 0) (𝓝 (dist (TangentCone.log hY P a) (TangentCone.log hY P b))) := by
  have h := CATZero.tangentDist_tendsto hY P a b (r := 1) (s := 1) (by norm_num) (by norm_num)
  simp only [mul_one] at h
  convert h using 2
  rw [TangentCone.log, TangentCone.log, Completion.dist_eq]
  rfl

/-- One side of the tangent triangle: an upper bound from CN and the one-sided derivative. -/
theorem zt_tangent_side (x y z a : Y) {l h f' : ℝ}
    (hf : HasDerivAt (fun μ => dist z (CATZero.segment hY x y μ) ^ 2) f' l)
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, CATZero.segment hY (CATZero.segment hY x y l) a t =
      CATZero.segment hY x y (l + h * t))
    (hPa : dist (CATZero.segment hY x y l) a = |h| * dist x y) :
    dist (TangentCone.log hY (CATZero.segment hY x y l) a)
        (TangentCone.log hY (CATZero.segment hY x y l) z) ^ 2 ≤
      h ^ 2 * dist x y ^ 2 + h * f' + dist z (CATZero.segment hY x y l) ^ 2 := by
  set P := CATZero.segment hY x y l
  set f := fun μ => dist z (CATZero.segment hY x y μ) ^ 2 with hfdef
  -- the slope along the side
  have hg : HasDerivAt (f ∘ fun t => l + h * t) (f' * h) 0 := by
    apply HasDerivAt.comp_of_eq (0 : ℝ) hf
    · simpa using ((hasDerivAt_id (0 : ℝ)).const_mul h).const_add l
    · simp
  have hslope := hg.tendsto_slope_zero_right
  simp only [Function.comp_apply, zero_add, mul_zero, add_zero, smul_eq_mul] at hslope
  -- the comparison bound
  set F := fun t : ℝ => (1 - t) * (h ^ 2 * dist x y ^ 2) + t⁻¹ * (f (l + h * t) - f l) + f l
  have hF : Tendsto F (𝓝[>] 0) (𝓝 ((1 - 0) * (h ^ 2 * dist x y ^ 2) + f' * h + f l)) := by
    refine ((Tendsto.mul ?_ tendsto_const_nhds).add hslope).add tendsto_const_nhds
    exact ((continuous_const.sub continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim := (zt_dist_log_tendsto hY P a z).pow 2
  have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (dist (CATZero.segment hY P a t) (CATZero.segment hY P z t) / t) ^ 2 ≤ F t := by
    filter_upwards [self_mem_nhdsWithin, (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))
      (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)))] with t ht0 ht1
    have ht0' : (0 : ℝ) < t := ht0
    have ht1' : t < 1 := ht1
    have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht0'.le, ht1'.le⟩
    have hcn := CATZero.segment_cn hY P z (CATZero.segment hY P a t) ht
    have hAP : dist (CATZero.segment hY P a t) P = t * (|h| * dist x y) := by
      rw [dist_comm, CATZero.segment_left hY P a ht, hPa]
    rw [hAP, dist_comm (CATZero.segment hY P a t) z, hseg t ht] at hcn
    change _ ≤ (1 - t) * (t * (|h| * dist x y)) ^ 2 + t * f (l + h * t) -
      t * (1 - t) * dist P z ^ 2 at hcn
    have hPz : dist P z ^ 2 = f l := by simp only [hfdef, P]; rw [dist_comm]
    rw [hPz] at hcn
    rw [div_pow, div_le_iff₀ (by positivity)]
    simp only [F]
    have habs : |h| ^ 2 = h ^ 2 := sq_abs h
    have e1 : (1 - t) * (t * (|h| * dist x y)) ^ 2 = (1 - t) * (h ^ 2 * dist x y ^ 2) * t ^ 2 := by
      rw [mul_pow, mul_pow, habs]; ring
    have e2 : t⁻¹ * (f (l + h * t) - f l) * t ^ 2 = t * (f (l + h * t) - f l) := by
      field_simp
    rw [add_mul, add_mul, e2, hseg t ht]
    nlinarith [e1]
  have := le_of_tendsto_of_tendsto hlim hF hle
  simp only [sub_zero, one_mul] at this
  have hfl : f l = dist z P ^ 2 := rfl
  rw [hfl] at this
  linarith

/-- **T2. Supplementary angles.** At a differentiability point the tangent triangle satisfies
the reverse CN inequality at the base point. -/
theorem zt_parallel_bound (x y z : Y) {l f' : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    (hf : HasDerivAt (fun μ => dist z (CATZero.segment hY x y μ) ^ 2) f' l) :
    (1 - l) * dist (TangentCone.log hY (CATZero.segment hY x y l) x)
        (TangentCone.log hY (CATZero.segment hY x y l) z) ^ 2 +
      l * dist (TangentCone.log hY (CATZero.segment hY x y l) y)
        (TangentCone.log hY (CATZero.segment hY x y l) z) ^ 2 ≤
      l * (1 - l) * dist x y ^ 2 + dist (CATZero.segment hY x y l) z ^ 2 := by
  have hl : l ∈ Set.Icc (0 : ℝ) 1 := ⟨hl0.le, hl1.le⟩
  have hsx := zt_tangent_side hY x y z x (h := -l) hf
    (fun t ht => by
      have e := CATZero.segment_between hY x y (s := l) (u := 0) (t := t) hl
        ⟨le_rfl, zero_le_one⟩ ht
      rw [(CATZero.segment_spec hY x y).1] at e
      rw [e]; congr 1; ring)
    (by rw [dist_comm, CATZero.segment_left hY x y hl, abs_neg, abs_of_pos hl0])
  have hsy := zt_tangent_side hY x y z y (h := 1 - l) hf
    (fun t ht => by
      have e := CATZero.segment_between hY x y (s := l) (u := 1) (t := t) hl
        ⟨zero_le_one, le_rfl⟩ ht
      rw [(CATZero.segment_spec hY x y).2.1] at e
      rw [e]; congr 1; ring)
    (by rw [CATZero.segment_right hY x y hl, abs_of_pos (by linarith)])
  rw [dist_comm (CATZero.segment hY x y l) z]
  have h1 : 0 ≤ 1 - l := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hsx h1, mul_le_mul_of_nonneg_left hsy hl0.le]

end

end Modular
end APSPResearch

end
end

section

@[expose] public section


namespace OAI

section
section
noncomputable section
open scoped Topology ContinuousMap
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section

namespace HyperbolicObstruction
namespace CATZero
variable {X : Type*} [MetricSpace X]





end CATZero


end HyperbolicObstruction

noncomputable section
namespace HyperbolicObstruction
namespace GeometricAction
open Filter Topology
variable {G X : Type*} [Group G] [MetricSpace X]



end GeometricAction
end HyperbolicObstruction

noncomputable section
namespace HyperbolicObstruction
namespace GeometricAction
variable {G X : Type*} [Group G] [MetricSpace X]


end GeometricAction
end HyperbolicObstruction

noncomputable section
namespace HyperbolicObstruction
open scoped BigOperators


namespace ConeData
variable {X : Type*} [MetricSpace X] (T : ConeData X)








end ConeData
end HyperbolicObstruction

noncomputable section
namespace HyperbolicObstruction
open scoped BigOperators

/-- A finite probability law, retaining real weights for the conditional
couplings. Uniform laws are exactly the table match distributions. -/
structure FiniteLaw (α : Type*) [Fintype α] where
  mass : α → ℝ
  nonneg : ∀ a, 0 ≤ mass a
  sum_one : (∑ a, mass a) = 1

namespace FiniteLaw
variable {α β : Type*} [Fintype α] [Fintype β]

def expect (μ : FiniteLaw α) (f : α → ℝ) : ℝ := ∑ a, μ.mass a * f a

def uniform [Nonempty α] : FiniteLaw α where
  mass _ := 1 / (Fintype.card α : ℝ)
  nonneg _ := by positivity
  sum_one := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hh : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hh]


theorem expect_const (μ : FiniteLaw α) (c : ℝ) : μ.expect (fun _ => c) = c := by
  rw [expect, ← Finset.sum_mul, μ.sum_one, one_mul]

theorem expect_add (μ : FiniteLaw α) (f g : α → ℝ) :
    μ.expect (fun a => f a + g a) = μ.expect f + μ.expect g := by
  simp [expect, mul_add, Finset.sum_add_distrib]

theorem expect_sub (μ : FiniteLaw α) (f g : α → ℝ) :
    μ.expect (fun a => f a - g a) = μ.expect f - μ.expect g := by
  simp [expect, mul_sub, Finset.sum_sub_distrib]

theorem expect_mul (μ : FiniteLaw α) (c : ℝ) (f : α → ℝ) :
    μ.expect (fun a => c * f a) = c * μ.expect f := by
  simp [expect, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem expect_sum (μ : FiniteLaw α) {ι : Type*} [Fintype ι] (f : ι → α → ℝ) :
    μ.expect (fun a => ∑ i, f i a) = ∑ i, μ.expect (f i) := by
  simp only [expect, Finset.mul_sum]
  exact Finset.sum_comm

theorem expect_mono (μ : FiniteLaw α) {f g : α → ℝ} (hle : ∀ a, f a ≤ g a) :
    μ.expect f ≤ μ.expect g :=
  Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hle a) (μ.nonneg a)

theorem expect_nonneg (μ : FiniteLaw α) {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    0 ≤ μ.expect f := Finset.sum_nonneg fun a _ => mul_nonneg (μ.nonneg a) (hf a)

def map (μ : FiniteLaw α) (f : α → β) : FiniteLaw β := by
  classical
  exact {
    mass := fun b => ∑ a, if f a = b then μ.mass a else 0
    nonneg := fun b => Finset.sum_nonneg fun a _ => by
      split
      · exact μ.nonneg a
      · exact le_rfl
    sum_one := by rw [Finset.sum_comm]; simpa using μ.sum_one }


def totalVariation (μ ν : FiniteLaw α) : ℝ := (∑ a, |μ.mass a - ν.mass a|) / 2

theorem totalVariation_nonneg (μ ν : FiniteLaw α) : 0 ≤ μ.totalVariation ν := by
  exact div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)


/-- Finite-probability Cauchy--Schwarz in the scalar form needed for cone
norms under arbitrary conditional couplings. -/
theorem expect_le_sqrt (μ : FiniteLaw α) (f : α → ℝ) :
    μ.expect f ≤ Real.sqrt (μ.expect (fun a => f a ^ 2)) := by
  have hn := μ.expect_nonneg (fun a => sq_nonneg (f a - μ.expect f))
  have he : μ.expect (fun a => (f a - μ.expect f) ^ 2) =
      μ.expect (fun a => f a ^ 2) - μ.expect f ^ 2 := by
    simp_rw [sub_sq, show ∀ a, 2 * f a * μ.expect f = (2 * μ.expect f) * f a by intro a; ring]
    rw [μ.expect_add, μ.expect_sub, μ.expect_mul, μ.expect_const]
    ring
  rw [he] at hn
  have hpos := μ.expect_nonneg (fun a => sq_nonneg (f a))
  have hs := Real.sq_sqrt hpos
  have hs' := Real.sqrt_nonneg (μ.expect (fun a => f a ^ 2))
  nlinarith

end FiniteLaw
end HyperbolicObstruction

noncomputable section

end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end

end OAI

end
end

section

@[expose] public section


namespace OAI

section
section
noncomputable section
open scoped Topology ContinuousMap
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section

namespace HyperbolicObstruction
open scoped BigOperators

namespace FiniteLaw
variable {α β : Type*} [Fintype α] [Fintype β]




end FiniteLaw

namespace ConeData
variable {X : Type*} [MetricSpace X] (T : ConeData X)





end ConeData
end HyperbolicObstruction

noncomputable section
namespace HyperbolicObstruction
open scoped BigOperators
open Filter Topology


namespace FiniteLaw
variable {α β : Type*} [Fintype α] [Fintype β]



end FiniteLaw

namespace GeometricAction
variable {G X : Type*} [Group G] [MetricSpace X]





end GeometricAction
end HyperbolicObstruction

noncomputable section
namespace HyperbolicObstruction
namespace CATZero
variable {X : Type*} [MetricSpace X]


end CATZero

/-- Six cyclic vertices, with exactly the path information obtained from the
square decorations and admissible three-edge paths. -/
structure MetricHexagon {X : Type*} [MetricSpace X] (z : Fin 6 → X) : Prop where
  side : ∀ i, dist (z i) (z (i + 1)) ^ 2 = 1
  twoStep : ∀ i, dist (z i) (z (i + 2)) ^ 2 = 2
  opposite : ∀ i, 3 ≤ dist (z i) (z (i + 3)) ^ 2




namespace MetricHexagon
variable {X : Type*} [MetricSpace X] {z : Fin 6 → X}



end MetricHexagon
end HyperbolicObstruction

noncomputable section

end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end

end OAI

end
end

section

@[expose] public section


namespace OAI

section
section
noncomputable section
open scoped Topology ContinuousMap
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section

namespace HyperbolicObstruction
namespace MetricHexagon
variable {X : Type*} [MetricSpace X] {z : Fin 6 → X}



end MetricHexagon
end HyperbolicObstruction


noncomputable section
namespace HyperbolicObstruction
namespace IncidenceTemplate
open scoped BigOperators

/-- Points A,B,C,D followed by the three remaining nonzero vectors. -/
def vector : Fin 7 → Fin 3 → ZMod 2 :=
  ![![1,0,0], ![0,1,0], ![0,0,1], ![1,1,1], ![1,1,0], ![1,0,1], ![0,1,1]]

/-- Lines are the kernels of the seven nonzero linear functionals. -/
def Incident (i l : Fin 7) : Prop := ∑ j, vector i j * vector l j = 0

instance (i l : Fin 7) : Decidable (Incident i l) := inferInstanceAs (Decidable (_ = _))

/-- X representatives occupy 0,...,6 and the four Y representatives 7,...,10. -/
def pointOfRepresentative (r : Fin 11) : Fin 7 :=
  if h : r.val < 7 then ⟨r.val, h⟩ else ⟨r.val - 7, by omega⟩

end IncidenceTemplate
namespace CoreGeometry
open IncidenceTemplate
abbrev Vertex := Fin 11 ⊕ Fin 7
instance : DecidableEq Vertex := instDecidableEqSum

def Adjacent : Vertex → Vertex → Prop
  | .inl r, .inr l => Incident (pointOfRepresentative r) l ∧ (r,l) ≠ (10,4)
  | .inr l, .inl r => Incident (pointOfRepresentative r) l ∧ (r,l) ≠ (10,4)
  | _, _ => False
instance (v w : Vertex) : Decidable (Adjacent v w) := by
  cases v <;> cases w <;> unfold Adjacent <;> infer_instance

def Opposite : Vertex → Vertex → Prop
  | .inl r, .inr l => ¬Incident (pointOfRepresentative r) l
  | .inr l, .inl r => ¬Incident (pointOfRepresentative r) l
  | _, _ => False
instance (v w : Vertex) : Decidable (Opposite v w) := by
  cases v <;> cases w <;> unfold Opposite <;> infer_instance

structure HexagonCode where
  a : Fin 11
  ab : Fin 7
  b : Fin 11
  bc : Fin 7
  c : Fin 11
  ca : Fin 7

def HexagonCode.vertices (H : HexagonCode) : Fin 6 → Vertex :=
  ![.inl H.a, .inr H.ab, .inl H.b, .inr H.bc, .inl H.c, .inr H.ca]

def Valid (H : HexagonCode) : Prop :=
  (∀ i : Fin 6, Adjacent (H.vertices i) (H.vertices (i+1))) ∧
  (∀ i : Fin 6, H.vertices i ≠ H.vertices (i+2)) ∧
  (∀ i : Fin 6, Opposite (H.vertices i) (H.vertices (i+3)))
instance (H : HexagonCode) : Decidable (Valid H) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))















end CoreGeometry
end HyperbolicObstruction


noncomputable section
namespace HyperbolicObstruction
namespace CoreGeometry
open IncidenceTemplate

/-- Membership of an (unoriented) core edge in the fan over `i`. Adjacency is
imposed separately. The exceptional loose edge belongs to no fan. -/
def InFan (i : Fin 7) : Vertex → Vertex → Prop
  | .inl r, .inr l => pointOfRepresentative r = i ∧ (r,l) ≠ (3,4)
  | .inr l, .inl r => pointOfRepresentative r = i ∧ (r,l) ≠ (3,4)
  | _, _ => False

instance (i : Fin 7) (a b : Vertex) : Decidable (InFan i a b) := by
  cases a <;> cases b <;> unfold InFan <;> infer_instance

lemma Adjacent.symm {a b : Vertex} (hab : Adjacent a b) : Adjacent b a := by
  cases a <;> cases b <;> exact hab

lemma Opposite.symm {a b : Vertex} (hab : Opposite a b) : Opposite b a := by
  cases a <;> cases b <;> exact hab


/-- The three-edge fan quota, expressed without choosing an orientation for
its fields. With distinct successive fields this says at most two per fan. -/
def ThreeQuota (a b c d : Vertex) : Prop :=
  ∀ i, ¬ (InFan i a b ∧ InFan i b c ∧ InFan i c d)

instance (a b c d : Vertex) : Decidable (ThreeQuota a b c d) :=
  inferInstanceAs (Decidable (∀ _i, ¬ (_ ∧ _ ∧ _)))


/-- Exactly the core path distances in Proposition `configuration` (i).
The third condition uses distinct fields and the actual fan quota; the
exceptional loose edge is not charged to the D fan. -/
structure MetricCore {X : Type*} [MetricSpace X] (z : Vertex → X) : Prop where
  side : ∀ a b, Adjacent a b → dist (z a) (z b) ^ 2 = 1
  twoStep : ∀ a b c, Adjacent a b → Adjacent b c → a ≠ c →
    dist (z a) (z c) ^ 2 = 2
  threeStep : ∀ a b c d, Adjacent a b → Adjacent b c → Adjacent c d →
    a ≠ c → b ≠ d → ThreeQuota a b c d → 3 ≤ dist (z a) (z d) ^ 2

namespace MetricCore
variable {X : Type*} [MetricSpace X] {z : Vertex → X} (D : MetricCore z)
include D










end MetricCore
end CoreGeometry
end HyperbolicObstruction

noncomputable section
namespace HyperbolicObstruction
namespace CoreGeometry




namespace MetricCore
variable {X : Type*} [MetricSpace X] {z : Vertex → X} (D : MetricCore z)


include D


end MetricCore
end CoreGeometry
end HyperbolicObstruction


noncomputable section
open scoped BigOperators ENNReal
namespace HyperbolicObstruction
namespace MetricScale
universe u
@[ext] structure Space (r : ℝ) (hr : 0 < r) (X : Type u) where
  val : X

variable {r : ℝ} {hr : 0 < r} {X : Type u} [MetricSpace X]

instance : MetricSpace (Space r hr X) where
  dist x y := r * dist x.val y.val
  dist_self x := by simp
  dist_comm x y := by simp only [dist_comm]
  dist_triangle x y z := by
    simpa only [mul_add] using mul_le_mul_of_nonneg_left
      (dist_triangle x.val y.val z.val) hr.le
  eq_of_dist_eq_zero {x y} h := by
    apply Space.ext
    exact dist_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hr.ne')

lemma dist_eq (x y : Space r hr X) : dist x y = r * dist x.val y.val := rfl

variable (h : CATZero X)
include h



end MetricScale


end HyperbolicObstruction
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end

end OAI

end
end

section

@[expose] public section


namespace OAI

section
section
noncomputable section
open scoped Topology ContinuousMap
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open scoped BigOperators ENNReal
namespace HyperbolicObstruction

namespace MetricProduct
universe u v
variable {ι : Type u} [Fintype ι] {X : ι → Type v} [∀ i, MetricSpace (X i)]

lemma dist_sq (x y : PiLp 2 X) : dist x y ^ 2 = ∑ i, dist (x i) (y i) ^ 2 := by
  have he : dist x y = Real.sqrt (∑ i, dist (x i) (y i) ^ 2) := by
    rw [PiLp.dist_eq_sum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.sqrt_eq_rpow]
  rw [he, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

variable (h : ∀ i, CATZero (X i))

def segment (x y : PiLp 2 X) (t : ℝ) : PiLp 2 X :=
  WithLp.toLp 2 (fun i => CATZero.segment (h i) (x i) (y i) t)






include h


end MetricProduct
end HyperbolicObstruction

noncomputable section
namespace HyperbolicObstruction
namespace MeanProduct
open scoped BigOperators
universe u v
variable (ι : Type u) [Fintype ι] [Nonempty ι]

def factor : ℝ := 1 / Real.sqrt (Fintype.card ι)

lemma factor_pos : 0 < factor ι := by
  unfold factor
  positivity

lemma factor_sq : factor ι ^ 2 = 1 / (Fintype.card ι : ℝ) := by
  rw [factor, div_pow, Real.sq_sqrt (by positivity), one_pow]

variable (X : ι → Type v) [∀ i, MetricSpace (X i)]

abbrev Space := MetricScale.Space (factor ι) (factor_pos ι) (PiLp 2 X)

def ofFn (x : ∀ i, X i) : Space ι X := ⟨WithLp.toLp 2 x⟩

variable {ι X}

def apply (x : Space ι X) (i : ι) : X i := x.val i


lemma dist_sq (x y : Space ι X) : dist x y ^ 2 = 𝔼 i, dist (apply x i) (apply y i) ^ 2 := by
  rw [MetricScale.dist_eq, mul_pow, factor_sq, MetricProduct.dist_sq,
    Fintype.expect_eq_sum_div_card]
  exact one_div_mul_eq_div _ _

lemma dist_le_of_forall (x y : Space ι X) {R : ℝ} (hR : 0 ≤ R)
    (hxy : ∀ i, dist (apply x i) (apply y i) ≤ R) : dist x y ≤ R := by
  have he : dist x y ^ 2 ≤ R ^ 2 := by
    rw [dist_sq]
    calc
      _ ≤ 𝔼 i : ι, R ^ 2 := Finset.expect_le_expect fun i _ =>
        (sq_le_sq₀ dist_nonneg hR).mpr (hxy i)
      _ = _ := Fintype.expect_const _
  exact (sq_le_sq₀ dist_nonneg hR).mp he

variable (h : ∀ i, CATZero (X i))
include h



end MeanProduct
end HyperbolicObstruction


noncomputable section
open Filter Topology
namespace HyperbolicObstruction
namespace MetricLimit
universe u
variable (U : Ultrafilter ℕ) (X : ℕ → Type u) [∀ n, MetricSpace (X n)] (o : ∀ n, X n)

/-- Uniformly bounded pointed sections of the actual varying action spaces. -/
@[ext] structure Bounded (U : Ultrafilter ℕ) (X : ℕ → Type u)
    [∀ n, MetricSpace (X n)] (o : ∀ n, X n) where
  val : ∀ n, X n
  bound : ∃ R : ℝ, ∀ n, dist (o n) (val n) ≤ R

variable {U X o}

lemma bounded_dist (x y : Bounded U X o) :
    ∃ R : ℝ, ∀ n, dist (x.val n) (y.val n) ∈ Set.Icc 0 R := by
  obtain ⟨R, hR⟩ := x.bound
  obtain ⟨S, hS⟩ := y.bound
  exact ⟨R + S, fun n => ⟨dist_nonneg, (dist_triangle (x.val n) (o n) (y.val n)).trans
    (by rw [dist_comm (x.val n)]; exact add_le_add (hR n) (hS n))⟩⟩

/-- Real ultrafilter distance; boundedness proves convergence rather than
assuming existence of a limiting metric. -/
def preDist (x y : Bounded U X o) : ℝ :=
  limUnder (U : Filter ℕ) (fun n => dist (x.val n) (y.val n))

lemma tendsto_dist (x y : Bounded U X o) :
    Tendsto (fun n => dist (x.val n) (y.val n)) (U : Filter ℕ) (𝓝 (preDist x y)) := by
  obtain ⟨R, hR⟩ := bounded_dist x y
  have hh := isCompact_Icc.ultrafilter_le_nhds' (U.map (fun n => dist (x.val n) (y.val n)))
    (show Set.Icc (0 : ℝ) R ∈ U.map (fun n => dist (x.val n) (y.val n)) from
      by
        change ∀ᶠ n in (U : Filter ℕ), dist (x.val n) (y.val n) ∈ Set.Icc (0 : ℝ) R
        exact Filter.Eventually.of_forall hR)
  obtain ⟨a, ha, ht⟩ := hh
  exact tendsto_nhds_limUnder ⟨a, ht⟩

instance : PseudoMetricSpace (Bounded U X o) where
  dist := preDist
  dist_self x := by
    exact tendsto_nhds_unique (tendsto_dist x x) (by simpa only [dist_self] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) U (𝓝 0)))
  dist_comm x y := by simp only [preDist, dist_comm]
  dist_triangle x y z := le_of_tendsto_of_tendsto (tendsto_dist x z)
    ((tendsto_dist x y).add (tendsto_dist y z))
    (Filter.Eventually.of_forall fun n => dist_triangle (x.val n) (y.val n) (z.val n))

/-- The separated metric ultralimit. Completeness is not needed for the finite
obstruction; all segment and CN comparisons are established below. -/
abbrev Space := SeparationQuotient (Bounded U X o)

def point (x : Bounded U X o) : Space (U := U) (X := X) (o := o) := SeparationQuotient.mk x

lemma tendsto_point_dist (x y : Bounded U X o) :
    Tendsto (fun n => dist (x.val n) (y.val n)) U (𝓝 (dist (point x) (point y))) :=
  tendsto_dist x y

variable (h : ∀ n, CATZero (X n))







include h



end MetricLimit
end HyperbolicObstruction

noncomputable section
namespace HyperbolicObstruction
open Filter Topology


namespace MetricLimit
universe u
variable {U : Ultrafilter ℕ} {X : ℕ → Type u} [∀ n, MetricSpace (X n)] {o : ∀ n, X n}




end MetricLimit
end HyperbolicObstruction



noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace MetricScale
universe u
variable {r : ℝ} {hr : 0 < r} {X : Type u} [MetricSpace X]




end MetricScale

namespace IsometricAction
variable {G X : Type*} [Group G] [MetricSpace X]

theorem displacement_inv (A : G →* (X ≃ᵢ X)) (x : X) (g : G) :
    dist x (A g⁻¹ x) = dist x (A g x) := by
  have hh := (A g).isometry.dist_eq x (A g⁻¹ x)
  have he : A g (A g⁻¹ x) = x := by
    rw [← IsometryEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  rw [he, dist_comm] at hh
  exact hh.symm

theorem displacement_mul_le (A : G →* (X ≃ᵢ X)) (x : X) (g k : G) :
    dist x (A (g * k) x) ≤ dist x (A g x) + dist x (A k x) := by
  calc
    _ ≤ dist x (A g x) + dist (A g x) (A (g * k) x) := dist_triangle _ _ _
    _ = _ := by rw [map_mul, IsometryEquiv.mul_apply, (A g).isometry.dist_eq]




end IsometricAction
end HyperbolicObstruction


noncomputable section
open scoped BigOperators
open Filter Topology

end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end

end OAI

end
end

section

@[expose] public section


/-!
# Placement prices on a pointed metric ultralimit

For a fixed tensor, the vanishing of its price at a collapsed placement and
the finite-index transport inequality both pass to the metric ultralimit.
Every choice of bounded representatives yields the same price. The proof
uses a single ultrafilter for all finite index types and all price functions.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open Filter Topology HyperbolicObstruction MetricLimit

universe u v
variable {U : Ultrafilter ℕ} {X : ℕ → Type u} [∀ n, MetricSpace (X n)] {o : ∀ n, X n}
variable {A : Type v} [Fintype A]

private def sectionCost (w : A → ℝ) (p q : A → Bounded U X o) (n : ℕ) : ℝ :=
  ∑ a, dist ((p a).val n) ((q a).val n) * w a

private theorem tendsto_sectionCost (w : A → ℝ) (p q : A → Bounded U X o) :
    Tendsto (sectionCost w p q) (U : Filter ℕ)
      (𝓝 (∑ a, dist (point (p a)) (point (q a)) * w a)) :=
  tendsto_finsetSum _ (fun a _ ↦ (tendsto_point_dist (p a) (q a)).mul_const (w a))

def sectionPrice (H : (n : ℕ) → (A → X n) → ℝ) (p : A → Bounded U X o) : ℝ :=
  limUnder (U : Filter ℕ) (fun n ↦ H n (fun a ↦ (p a).val n))

private theorem tendsto_sectionPrice (w : A → ℝ) (H : (n : ℕ) → (A → X n) → ℝ)
    (hzero : ∀ n (x : X n), H n (fun _ ↦ x) = 0)
    (hmove : ∀ n p q, dist (H n p) (H n q) ≤ ∑ a, dist (p a) (q a) * w a)
    (p : A → Bounded U X o) :
    Tendsto (fun n ↦ H n (fun a ↦ (p a).val n)) (U : Filter ℕ) (𝓝 (sectionPrice H p)) := by
  let base : Bounded U X o := ⟨o, 0, by simp⟩
  let B := (∑ a, dist (point (p a)) (point base) * w a) + 1
  have hb : ∀ᶠ n in (U : Filter ℕ), sectionCost w p (fun _ ↦ base) n < B :=
    (tendsto_sectionCost w p (fun _ ↦ base)).eventually_lt_const (lt_add_one _)
  let f (n : ℕ) := H n (fun a ↦ (p a).val n)
  have hm : Metric.closedBall (0 : ℝ) B ∈ U.map f := by
    apply hb.mono
    intro n hn
    have h := hmove n (fun a ↦ (p a).val n) (fun _ ↦ o n)
    rw [hzero] at h
    exact h.trans hn.le
  obtain ⟨_, _, ht⟩ := (isCompact_closedBall (0 : ℝ) B).ultrafilter_le_nhds' _ hm
  exact tendsto_nhds_limUnder ⟨_, ht⟩

private theorem dist_sectionPrice_le (w : A → ℝ) (H : (n : ℕ) → (A → X n) → ℝ)
    (hzero : ∀ n (x : X n), H n (fun _ ↦ x) = 0)
    (hmove : ∀ n p q, dist (H n p) (H n q) ≤ ∑ a, dist (p a) (q a) * w a)
    (p q : A → Bounded U X o) :
    dist (sectionPrice H p) (sectionPrice H q) ≤ ∑ a, dist (point (p a)) (point (q a)) * w a :=
  le_of_tendsto_of_tendsto' ((tendsto_sectionPrice w H hzero hmove p).dist
    (tendsto_sectionPrice w H hzero hmove q)) (tendsto_sectionCost w p q)
    (fun n ↦ hmove n _ _)

def representative (x : Space (U := U) (X := X) (o := o)) : Bounded U X o :=
  (SeparationQuotient.surjective_mk x).choose

private theorem point_representative (x : Space (U := U) (X := X) (o := o)) :
    point (representative x) = x := (SeparationQuotient.surjective_mk x).choose_spec

/-- The ultralimit price at a placement of points of the separated metric ultralimit. -/
def metricLimitPrice (H : (n : ℕ) → (A → X n) → ℝ)
    (q : A → Space (U := U) (X := X) (o := o)) : ℝ :=
  sectionPrice H (representative ∘ q)

/-- For any bounded representatives of the placed indices, the prices
converge to their value on the separated metric ultralimit. -/
theorem tendsto_metricLimitPrice (w : A → ℝ) (H : (n : ℕ) → (A → X n) → ℝ)
    (hzero : ∀ n (x : X n), H n (fun _ ↦ x) = 0)
    (hmove : ∀ n p q, dist (H n p) (H n q) ≤ ∑ a, dist (p a) (q a) * w a)
    (p : A → Bounded U X o) :
    Tendsto (fun n ↦ H n (fun a ↦ (p a).val n)) (U : Filter ℕ)
      (𝓝 (metricLimitPrice H (point ∘ p))) := by
  have h := dist_sectionPrice_le w H hzero hmove p (representative ∘ point ∘ p)
  simp only [Function.comp_apply, point_representative, dist_self, zero_mul, Finset.sum_const_zero,
    dist_le_zero] at h
  rw [metricLimitPrice, ← h]
  exact tendsto_sectionPrice w H hzero hmove p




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

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction.MacroGraph
open IncidenceTemplate

/-- The literal 15-vertex macro graph: point and line vertices, and the single
subdivision vertex of the exceptional incidence D--CD. -/
abbrev Vertex := (Fin 7 ⊕ Fin 7) ⊕ Unit

def point (i : Fin 7) : Vertex := .inl (.inl i)
def line (l : Fin 7) : Vertex := .inl (.inr l)
def exceptional : Vertex := .inr ()

def Adjacent : Vertex → Vertex → Prop
  | .inl (.inl i), .inl (.inr l) => Incident i l ∧ (i,l) ≠ (3,4)
  | .inl (.inr l), .inl (.inl i) => Incident i l ∧ (i,l) ≠ (3,4)
  | .inl (.inl i), .inr _ => i = 3
  | .inr _, .inl (.inl i) => i = 3
  | .inl (.inr l), .inr _ => l = 4
  | .inr _, .inl (.inr l) => l = 4
  | _, _ => False
instance (a b : Vertex) : Decidable (Adjacent a b) := by
  rcases a with ((i|l)|⟨⟩) <;> rcases b with ((j|m)|⟨⟩) <;> unfold Adjacent <;> infer_instance

lemma adjacent_symm {a b : Vertex} (h : Adjacent a b) : Adjacent b a := by
  rcases a with ((i|l)|⟨⟩) <;> rcases b with ((j|m)|⟨⟩) <;> exact h

lemma adjacent_ne {a b : Vertex} (h : Adjacent a b) : a ≠ b := by
  rintro rfl
  rcases a with ((i|l)|⟨⟩) <;> exact h

/-- Keep at most the specified two points, but retain every line and the
subdivision vertex. Such an induced graph is a forest. -/
def Allowed (p q : Fin 7) : Vertex → Prop
  | .inl (.inl i) => i = p ∨ i = q
  | _ => True
instance (p q : Fin 7) (a : Vertex) : Decidable (Allowed p q a) := by
  rcases a with ((i|l)|⟨⟩) <;> unfold Allowed <;> infer_instance

/-- A leaf-elimination certificate, rooted at p. Ranks strictly rise towards
the unique common line and the root; the exceptional rank subdivides its edge.
This is a formula on the actual seven Fano vectors, not a graph hypothesis. -/
def rank (p q : Fin 7) : Vertex → ℕ
  | .inl (.inl i) => if i = p then 8 else if i = q then 4 else 0
  | .inl (.inr l) => if p ≠ q ∧ Incident p l ∧ Incident q l then 6 else 2
  | .inr _ => if (3:Fin 7) = p ∨ (3:Fin 7) = q then
      if p ≠ q ∧ Incident p 4 ∧ Incident q 4 then if p = 3 then 7 else 5 else 3
    else 1

def Certificate (p q : Fin 7) : Prop :=
  ∀ v a b : Vertex, (Allowed p q v ∧ Allowed p q a ∧ Allowed p q b ∧
    Adjacent v a ∧ Adjacent v b ∧ rank p q v ≤ rank p q a ∧ rank p q v ≤ rank p q b) → a = b
instance (p q : Fin 7) : Decidable (Certificate p q) := by
  unfold Certificate
  infer_instance

private lemma certificate_0_0 : Certificate 0 0 := by decide
private lemma certificate_0_1 : Certificate 0 1 := by decide
private lemma certificate_0_2 : Certificate 0 2 := by decide
private lemma certificate_0_3 : Certificate 0 3 := by decide
private lemma certificate_0_4 : Certificate 0 4 := by decide
private lemma certificate_0_5 : Certificate 0 5 := by decide
private lemma certificate_0_6 : Certificate 0 6 := by decide
private lemma certificate_1_0 : Certificate 1 0 := by decide
private lemma certificate_1_1 : Certificate 1 1 := by decide
private lemma certificate_1_2 : Certificate 1 2 := by decide
private lemma certificate_1_3 : Certificate 1 3 := by decide
private lemma certificate_1_4 : Certificate 1 4 := by decide
private lemma certificate_1_5 : Certificate 1 5 := by decide
private lemma certificate_1_6 : Certificate 1 6 := by decide
private lemma certificate_2_0 : Certificate 2 0 := by decide
private lemma certificate_2_1 : Certificate 2 1 := by decide
private lemma certificate_2_2 : Certificate 2 2 := by decide
private lemma certificate_2_3 : Certificate 2 3 := by decide
private lemma certificate_2_4 : Certificate 2 4 := by decide
private lemma certificate_2_5 : Certificate 2 5 := by decide
private lemma certificate_2_6 : Certificate 2 6 := by decide
private lemma certificate_3_0 : Certificate 3 0 := by decide
private lemma certificate_3_1 : Certificate 3 1 := by decide
private lemma certificate_3_2 : Certificate 3 2 := by decide
private lemma certificate_3_3 : Certificate 3 3 := by decide
private lemma certificate_3_4 : Certificate 3 4 := by decide
private lemma certificate_3_5 : Certificate 3 5 := by decide
private lemma certificate_3_6 : Certificate 3 6 := by decide
private lemma certificate_4_0 : Certificate 4 0 := by decide
private lemma certificate_4_1 : Certificate 4 1 := by decide
private lemma certificate_4_2 : Certificate 4 2 := by decide
private lemma certificate_4_3 : Certificate 4 3 := by decide
private lemma certificate_4_4 : Certificate 4 4 := by decide
private lemma certificate_4_5 : Certificate 4 5 := by decide
private lemma certificate_4_6 : Certificate 4 6 := by decide
private lemma certificate_5_0 : Certificate 5 0 := by decide
private lemma certificate_5_1 : Certificate 5 1 := by decide
private lemma certificate_5_2 : Certificate 5 2 := by decide
private lemma certificate_5_3 : Certificate 5 3 := by decide
private lemma certificate_5_4 : Certificate 5 4 := by decide
private lemma certificate_5_5 : Certificate 5 5 := by decide
private lemma certificate_5_6 : Certificate 5 6 := by decide
private lemma certificate_6_0 : Certificate 6 0 := by decide
private lemma certificate_6_1 : Certificate 6 1 := by decide
private lemma certificate_6_2 : Certificate 6 2 := by decide
private lemma certificate_6_3 : Certificate 6 3 := by decide
private lemma certificate_6_4 : Certificate 6 4 := by decide
private lemma certificate_6_5 : Certificate 6 5 := by decide
private lemma certificate_6_6 : Certificate 6 6 := by decide

lemma certificate (p q : Fin 7) : Certificate p q := by
  fin_cases p <;> fin_cases q
  · exact certificate_0_0
  · exact certificate_0_1
  · exact certificate_0_2
  · exact certificate_0_3
  · exact certificate_0_4
  · exact certificate_0_5
  · exact certificate_0_6
  · exact certificate_1_0
  · exact certificate_1_1
  · exact certificate_1_2
  · exact certificate_1_3
  · exact certificate_1_4
  · exact certificate_1_5
  · exact certificate_1_6
  · exact certificate_2_0
  · exact certificate_2_1
  · exact certificate_2_2
  · exact certificate_2_3
  · exact certificate_2_4
  · exact certificate_2_5
  · exact certificate_2_6
  · exact certificate_3_0
  · exact certificate_3_1
  · exact certificate_3_2
  · exact certificate_3_3
  · exact certificate_3_4
  · exact certificate_3_5
  · exact certificate_3_6
  · exact certificate_4_0
  · exact certificate_4_1
  · exact certificate_4_2
  · exact certificate_4_3
  · exact certificate_4_4
  · exact certificate_4_5
  · exact certificate_4_6
  · exact certificate_5_0
  · exact certificate_5_1
  · exact certificate_5_2
  · exact certificate_5_3
  · exact certificate_5_4
  · exact certificate_5_5
  · exact certificate_5_6
  · exact certificate_6_0
  · exact certificate_6_1
  · exact certificate_6_2
  · exact certificate_6_3
  · exact certificate_6_4
  · exact certificate_6_5
  · exact certificate_6_6


end HyperbolicObstruction.MacroGraph
end
end

section

end
end

end OAI

end
end

section

@[expose] public section


namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction.MacroGraph
open IncidenceTemplate

/-- Every nonempty vertex subset all of whose vertices have two distinct
neighbors in the subset contains at least three point vertices. -/
theorem three_points (S : Finset Vertex) (hne : S.Nonempty)
    (hn : ∀ v ∈ S, ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ Adjacent v a ∧ Adjacent v b) :
    3 ≤ (Finset.univ.filter (fun i => point i ∈ S)).card := by
  classical
  by_contra! hc
  let P := Finset.univ.filter (fun i => point i ∈ S)
  have hP : P.card ≤ 2 := by dsimp [P]; omega
  obtain ⟨p,q,hpq⟩ : ∃ p q : Fin 7, ∀ i ∈ P, i = p ∨ i = q := by
    rcases Nat.lt_or_eq_of_le hP with h | h
    · have h' : P.card ≤ 1 := by omega
      by_cases hp : P.Nonempty
      · obtain ⟨p,hp⟩ := hp
        exact ⟨p,p,fun i hi => Or.inl ((Finset.card_le_one.mp h') i hi p hp)⟩
      · exact ⟨0,0,fun i hi => False.elim (hp ⟨i,hi⟩)⟩
    · obtain ⟨p,q,_,hpq⟩ := Finset.card_eq_two.mp h
      refine ⟨p,q,?_⟩
      intro i hi
      simpa only [hpq,Finset.mem_insert,Finset.mem_singleton] using hi
  have ha : ∀ v ∈ S, Allowed p q v := by
    intro v hv
    rcases v with ((i|l)|⟨⟩)
    · apply hpq i
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
    · trivial
    · trivial
  obtain ⟨v,hv,hmin⟩ := Finset.exists_min_image S (rank p q) hne
  obtain ⟨a,haS,b,hbS,hab,hva,hvb⟩ := hn v hv
  exact hab (certificate p q v a b ⟨ha v hv, ha a haS, ha b hbS, hva, hvb,
    hmin a haS, hmin b hbS⟩)

/-- A cyclic simple macro polygon with at least three sides, expressed by its
actual vertices and successor. The normal-form splitting must produce this
data; all template bounds below are derived. -/
structure Polygon where
  n : ℕ
  vertex : Fin n → Vertex
  next : Equiv.Perm (Fin n)
  injective : Function.Injective vertex
  adjacent : ∀ i, Adjacent (vertex i) (vertex (next i))
  no_backtrack : ∀ i, next (next i) ≠ i

namespace Polygon
variable (P : Polygon)

def vertices : Finset Vertex := Finset.univ.image P.vertex

def points : Finset (Fin 7) := Finset.univ.filter (fun i => point i ∈ P.vertices)

lemma perimeter_le : P.n ≤ 15 := by
  have h := Fintype.card_le_of_injective P.vertex P.injective
  simpa [Vertex] using h

lemma two_neighbors : ∀ v ∈ P.vertices, ∃ a ∈ P.vertices, ∃ b ∈ P.vertices,
    a ≠ b ∧ Adjacent v a ∧ Adjacent v b := by
  intro v hv
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
  refine ⟨P.vertex (P.next i),Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩,
    P.vertex (P.next.symm i),Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩,?_,P.adjacent i,?_⟩
  · intro h
    have hi := P.injective h
    have he := congrArg P.next hi
    simp only [Equiv.apply_symm_apply] at he
    exact P.no_backtrack i he
  · have h := adjacent_symm (P.adjacent (P.next.symm i))
    simpa only [Equiv.apply_symm_apply] using h

lemma points_ge (h : 0 < P.n) : 3 ≤ P.points.card := by
  apply three_points P.vertices _ P.two_neighbors
  exact ⟨P.vertex ⟨0,h⟩,Finset.mem_image.mpr ⟨⟨0,h⟩,Finset.mem_univ _,rfl⟩⟩

end Polygon
end HyperbolicObstruction.MacroGraph
end
end

section

end
end

end OAI

end
end

section

@[expose] public section


namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction
namespace IncidenceTemplate
open scoped BigOperators
/-- All incidences except Y_D--CD. Both sides have fixed named positions. -/
abbrev Edge := {p : Fin 11 × Fin 7 // Incident (pointOfRepresentative p.1) p.2 ∧ p ≠ (10,4)}

def isLoose (e : Edge) : Prop := e.val = (3,4)

instance (e : Edge) : Decidable (isLoose e) := inferInstanceAs (Decidable (_ = _))

def fan (i : Fin 7) : Finset Edge :=
  Finset.univ.filter (fun e => pointOfRepresentative e.val.1 = i ∧ ¬isLoose e)

lemma card_edges : Fintype.card Edge = 32 := by decide

lemma card_fan : ∀ i : Fin 7, (fan i).card = ![6,6,6,4,3,3,3] i := by decide

def code (e : Edge) : ℕ := 7 * e.val.1.val + e.val.2.val

/-- One canonical orientation of each unoriented nonbacktracking two-edge path. -/
abbrev TwoPath := {p : Edge × Edge // code p.1 < code p.2 ∧
  (p.1.val.1 = p.2.val.1 ∨ p.1.val.2 = p.2.val.2)}

lemma card_twoPaths : Fintype.card TwoPath = 90 := by decide

abbrev Field := Edge ⊕ (TwoPath × Fin 2)

instance instFieldDecidableEq : DecidableEq Field := instDecidableEqSum

lemma card_fields : Fintype.card Field = 212 := by
  simp [Fintype.card_sum, Fintype.card_prod, card_twoPaths, card_edges]


/-- The fan membership partition includes the unique loose edge separately. -/
lemma partition_per_edge : ∀ e : Edge,
    (if isLoose e then 1 else 0) + (∑ i, if e ∈ fan i then 1 else 0) = (1 : ℕ) := by
  decide

def fanCount (W : Finset Edge) (i : Fin 7) : ℕ := (W ∩ fan i).card

def looseCount (W : Finset Edge) : ℕ := (W.filter isLoose).card

lemma count_partition (W : Finset Edge) :
    W.card = looseCount W + ∑ i, fanCount W i := by
  classical
  calc
    W.card = ∑ e ∈ W, (1 : ℕ) := by simp
    _ = ∑ e ∈ W, ((if isLoose e then 1 else 0) +
        ∑ i, if e ∈ fan i then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro e _
      exact (partition_per_edge e).symm
    _ = looseCount W + ∑ i, fanCount W i := by
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      congr 1
      · simp [looseCount]
      · apply Finset.sum_congr rfl
        intro i _
        simp [fanCount]

lemma fanCount_le (W : Finset Edge) (i : Fin 7) : fanCount W i ≤ (fan i).card :=
  Finset.card_le_card Finset.inter_subset_right

lemma fanCount_eq_iff (W : Finset Edge) (i : Fin 7) :
    fanCount W i = (fan i).card ↔ fan i ⊆ W := by
  unfold fanCount
  constructor
  · intro hc
    have he := Finset.eq_of_subset_of_card_le Finset.inter_subset_right hc.ge
    exact Finset.inter_eq_right.mp he
  · intro hs
    rw [Finset.inter_eq_right.mpr hs]

lemma fan_card_lower (i : Fin 7) : 3 ≤ (fan i).card := by
  rw [card_fan]
  fin_cases i <;> decide

/-- Each fan retains two units of critical exponent even when fully charged. -/
def fanScore (W : Finset Edge) (i : Fin 7) : ℤ :=
  fanCount W i - if fan i ⊆ W then ((fan i).card : ℤ) - 2 else 0

lemma fanScore_lower (W : Finset Edge) (i : Fin 7) :
    (min (fanCount W i) 2 : ℕ) ≤ fanScore W i := by
  have ha := fanCount_le W i
  have hk := fan_card_lower i
  unfold fanScore
  by_cases h : fan i ⊆ W
  · have he := (fanCount_eq_iff W i).mpr h
    simp only [h, ite_true]
    omega
  · simp only [h, ite_false, sub_zero]
    exact_mod_cast min_le_left (fanCount W i) 2


def coreExponent (W : Finset Edge) : ℤ :=
  W.card - (∑ i, if fan i ⊆ W then ((fan i).card : ℤ) - 2 else 0) -
    if W = Finset.univ then 12 else 0

lemma coreExponent_decompose (W : Finset Edge) :
    coreExponent W = looseCount W + ∑ i, fanScore W i -
      if W = Finset.univ then 12 else 0 := by
  unfold coreExponent fanScore
  rw [count_partition W, Nat.cast_add, Nat.cast_sum, Finset.sum_sub_distrib]
  ring

lemma coreExponent_univ : coreExponent Finset.univ = 3 := by
  decide

lemma min_sum_le_sum_min {ι : Type*} (s : Finset ι) (a : ι → ℕ) :
    min (∑ i ∈ s, a i) 2 ≤ ∑ i ∈ s, min (a i) 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi hs =>
    simp only [Finset.sum_insert hi]
    omega

lemma coreExponent_lower (W : Finset Edge) :
    (min W.card 2 : ℕ) ≤ coreExponent W := by
  by_cases h : W = Finset.univ
  · subst W
    rw [coreExponent_univ]
    have hmin := min_le_right (Finset.univ : Finset Edge).card 2
    omega
  · rw [coreExponent_decompose, if_neg h, sub_zero]
    have hs : (∑ i, (min (fanCount W i) 2 : ℕ) : ℤ) ≤ ∑ i, fanScore W i :=
      Finset.sum_le_sum (fun i _ => fanScore_lower W i)
    have hs' := min_sum_le_sum_min Finset.univ (fanCount W)
    have hw := count_partition W
    have hm : min W.card 2 ≤ looseCount W + ∑ i, min (fanCount W i) 2 := by omega
    have hc : ((min W.card 2 : ℕ) : ℤ) ≤ (looseCount W : ℤ) +
        ((∑ i, min (fanCount W i) 2 : ℕ) : ℤ) := by exact_mod_cast hm
    rw [Nat.cast_sum] at hc
    linarith

/-- Admissibility of core-field sets, retaining the exact three/two quotas. -/
def CoreAdmissible (S : Finset Edge) : Prop :=
  S.card ≤ 3 ∧ ∀ i, fanCount S i ≤ 2

lemma coreExponent_admissible (S W : Finset Edge) (hS : CoreAdmissible S)
    (hSW : S ⊆ W) : (S.card : ℤ) ≤ coreExponent W := by
  by_cases h : W = Finset.univ
  · subst W
    rw [coreExponent_univ]
    exact_mod_cast hS.1
  · rw [coreExponent_decompose, if_neg h, sub_zero, count_partition S,
      Nat.cast_add, Nat.cast_sum]
    apply add_le_add
    · exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hSW)
    · apply Finset.sum_le_sum
      intro i _
      have hm : fanCount S i ≤ fanCount W i :=
        Finset.card_le_card (Finset.inter_subset_inter_right hSW)
      have ha := hS.2 i
      have hmin : fanCount S i ≤ min (fanCount W i) 2 := le_min hm ha
      exact (by exact_mod_cast hmin : (fanCount S i : ℤ) ≤
        (min (fanCount W i) 2 : ℕ)).trans (fanScore_lower W i)


/-- The four coordinates of a square row: two core fields and two private ones. -/
def squareSupport (τ : TwoPath) : Finset Field :=
  {Sum.inl τ.val.1, Sum.inl τ.val.2, Sum.inr (τ, 0), Sum.inr (τ, 1)}

def freshFields (W : Finset Field) (τ : TwoPath) : Finset (Fin 2) :=
  Finset.univ.filter (fun j : Fin 2 => (Sum.inr (τ, j) : Field) ∈ W)

def freshCount (W : Finset Field) (τ : TwoPath) : ℕ := (freshFields W τ).card


lemma freshCount_eq_two_iff (W : Finset Field) (τ : TwoPath) :
    freshCount W τ = 2 ↔ ∀ j : Fin 2, Sum.inr (τ, j) ∈ W := by
  classical
  simpa only [freshCount, freshFields, Finset.card_univ, Fintype.card_fin,
    Finset.mem_univ, forall_const] using
    (Finset.card_filter_eq_iff (s := (Finset.univ : Finset (Fin 2)))
      (p := fun j => (Sum.inr (τ, j) : Field) ∈ W))

private lemma card_sum_prod {E T J : Type*} [Fintype E] [Fintype T] [Fintype J]
    [DecidableEq E] [DecidableEq T] [DecidableEq J] (W : Finset (E ⊕ (T × J))) :
    W.card = W.toLeft.card + ∑ t, (Finset.univ.filter
      (fun j => (Sum.inr (t, j) : E ⊕ (T × J)) ∈ W)).card := by
  classical
  calc
    W.card = ∑ x : E ⊕ (T × J), if x ∈ W then (1 : ℕ) else 0 := by simp
    _ = _ := by
      rw [Fintype.sum_sum_type]
      congr 1
      · have he : (Finset.univ.filter (fun a : E =>
              (Sum.inl a : E ⊕ (T × J)) ∈ W)) = W.toLeft := by ext; simp
        simp only [Finset.sum_boole]
        exact congrArg Finset.card he
      · rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro t _
        simp

lemma count_split (W : Finset Field) :
    W.card = W.toLeft.card + ∑ τ, freshCount W τ := by
  have hc := card_sum_prod (E := Edge) (T := TwoPath) (J := Fin 2) W
  exact hc

def freshScore (W : Finset Field) (τ : TwoPath) : ℤ :=
  freshCount W τ - if squareSupport τ ⊆ W then 2 else 0

lemma freshScore_nonneg (W : Finset Field) (τ : TwoPath) : 0 ≤ freshScore W τ := by
  unfold freshScore
  by_cases h : squareSupport τ ⊆ W
  · have hc : freshCount W τ = 2 := by
      rw [freshCount_eq_two_iff]
      intro j
      apply h
      fin_cases j <;> simp [squareSupport]
    simp [h, hc]
  · simp [h]

lemma twoPath_ne (τ : TwoPath) : τ.val.1 ≠ τ.val.2 := by
  intro he
  have hlt := τ.property.1
  rw [he] at hlt
  exact (lt_irrefl _ hlt)

lemma no_square_of_small_core (W : Finset Field) (hW : W.toLeft.card < 2)
    (τ : TwoPath) : ¬squareSupport τ ⊆ W := by
  intro h
  have hs : {τ.val.1, τ.val.2} ⊆ W.toLeft := by
    intro e he
    rw [Finset.mem_toLeft]
    apply h
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> simp [squareSupport]
  have hc := Finset.card_le_card hs
  rw [Finset.card_pair (twoPath_ne τ)] at hc
  omega

lemma coreExponent_small (W : Finset Edge) (hW : W.card < 2) :
    coreExponent W = W.card := by
  have hn (i : Fin 7) : ¬fan i ⊆ W := by
    intro hs
    have hcard := Finset.card_le_card hs
    have hl := fan_card_lower i
    omega
  have hu : W ≠ Finset.univ := by
    intro he
    subst W
    have hc := card_edges
    simp only [Finset.card_univ] at hW
    omega
  simp [coreExponent, hn, hu]

def criticalExponent (W : Finset Field) : ℤ :=
  coreExponent W.toLeft + ∑ τ, freshScore W τ

/-- Source Lemma `sample:lem-budget`, first inequality, for the actual template. -/
theorem criticalExponent_lower (W : Finset Field) :
    ((min 2 W.card : ℕ) : ℤ) ≤ criticalExponent W := by
  have hnonneg : 0 ≤ ∑ τ, freshScore W τ :=
    Finset.sum_nonneg (fun τ _ => freshScore_nonneg W τ)
  by_cases hW : W.toLeft.card < 2
  · have he : criticalExponent W = W.card := by
      simp only [criticalExponent, coreExponent_small _ hW, freshScore,
        no_square_of_small_core W hW, ite_false, sub_zero]
      rw [count_split W, Nat.cast_add, Nat.cast_sum]
    rw [he]
    exact_mod_cast min_le_right 2 W.card
  · have hc := coreExponent_lower W.toLeft
    have hm : min W.toLeft.card 2 = 2 := by omega
    rw [hm] at hc
    have hmin : ((min 2 W.card : ℕ) : ℤ) ≤ 2 := by exact_mod_cast min_le_left 2 W.card
    unfold criticalExponent
    omega

/-- Exact admissibility from Definition 2.3 of the manuscript. -/
def Admissible (S : Finset Field) : Prop :=
  (S.toRight = ∅ ∧ CoreAdmissible S.toLeft) ∨
    ∃ τ : TwoPath, S ⊆ squareSupport τ ∧ S.card ≤ 2

/-- Source Lemma `sample:lem-budget`, the strengthened admissible-set budget. -/
theorem criticalExponent_admissible (S W : Finset Field) (hS : Admissible S)
    (hSW : S ⊆ W) : (S.card : ℤ) ≤ criticalExponent W := by
  rcases hS with ⟨hS0, hcore⟩ | ⟨τ, _, hc⟩
  · have he : S.card = S.toLeft.card := by
      have hh := Finset.card_toLeft_add_card_toRight (u := S)
      rw [hS0, Finset.card_empty, add_zero] at hh
      exact hh.symm
    rw [he]
    have hbase := coreExponent_admissible S.toLeft W.toLeft hcore
      (Finset.toLeft_subset_toLeft hSW)
    have hz : 0 ≤ ∑ τ, freshScore W τ :=
      Finset.sum_nonneg (fun τ _ => freshScore_nonneg W τ)
    unfold criticalExponent
    omega
  · have hcard := Finset.card_le_card hSW
    have hi : S.card ≤ min 2 W.card := le_min hc hcard
    exact (by exact_mod_cast hi : (S.card : ℤ) ≤
      ((min 2 W.card : ℕ) : ℤ)).trans (criticalExponent_lower W)

end IncidenceTemplate
end HyperbolicObstruction
end
end

section

end
end

end OAI

end
end

section

@[expose] public section


namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction
namespace CoreGeometry
open IncidenceTemplate

/-- The actual vertices of the seven fan templates. The punctured D fan has
only its two non-CD ports. All representatives of its point are retained. -/
def IsFanVertex (i : Fin 7) : Vertex → Prop
  | .inl r => pointOfRepresentative r = i
  | .inr l => Incident i l ∧ (i,l) ≠ (3,4)

instance (i : Fin 7) (v : Vertex) : Decidable (IsFanVertex i v) := by
  cases v <;> unfold IsFanVertex <;> infer_instance

abbrev FanVertex (i : Fin 7) := {v : Vertex // IsFanVertex i v}

lemma card_fanVertex : ∀ i : Fin 7, Fintype.card (FanVertex i) = ![5,5,5,4,4,4,4] i := by
  decide

lemma card_fanVertex_le (i : Fin 7) : Fintype.card (FanVertex i) ≤ 5 := by
  rw [card_fanVertex]; fin_cases i <;> decide

lemma edge_fan_vertices (e : Edge) (i : Fin 7) (h : e ∈ fan i) :
    IsFanVertex i (.inl e.val.1) ∧ IsFanVertex i (.inr e.val.2) := by
  have certificate : ∀ (e : Edge) (i : Fin 7), e ∈ fan i →
      IsFanVertex i (.inl e.val.1) ∧ IsFanVertex i (.inr e.val.2) := by decide
  exact certificate e i h

/-- The undirected fan graph is a literal simple bipartite subgraph, not its
quotient by letter labels (which need not be injective). -/
def FanAdjacent (i : Fin 7) (a b : FanVertex i) : Prop := Adjacent a.val b.val
instance (i : Fin 7) (a b : FanVertex i) : Decidable (FanAdjacent i a b) :=
  inferInstanceAs (Decidable (Adjacent _ _))

def linePart : Vertex → Bool
  | .inl _ => false
  | .inr _ => true




end CoreGeometry
end HyperbolicObstruction
end
end

section

end
end

end OAI

end
end

section

@[expose] public section


namespace OAI

section
section
noncomputable section
open scoped Topology ContinuousMap
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open scoped BigOperators ENNReal
noncomputable section
noncomputable section
open Filter Topology
noncomputable section
noncomputable section
open scoped BigOperators
noncomputable section
open scoped BigOperators
open Filter Topology

namespace HyperbolicObstruction

/-- A conditional star: branches agree exactly on the named fields.
The finite law placed on it below need not be uniform. -/
def ConditionalStar {F L Ω : Type*} [DecidableEq F] (label : Ω → F → L)
    (I : Finset F) (k : ℕ) :=
  {b : Fin (k + 1) → Ω // ∀ j i, i ∈ I → label (b j) i = label (b 0) i}

namespace ConditionalStar
variable {F L Ω : Type*} [DecidableEq F] {label : Ω → F → L} {I : Finset F} {k : ℕ}
instance [Fintype Ω] [DecidableEq L] : Fintype (ConditionalStar label I k) :=
  inferInstanceAs (Fintype {branches : Fin (k + 1) → Ω //
    ∀ branch field, field ∈ I → label (branches branch) field = label (branches 0) field})

def branch (j : Fin (k + 1)) (b : ConditionalStar label I k) : Ω := b.val j


end ConditionalStar

/-- Only combinatorial sampling assertions occur here, independent of the action
that may be chosen after the random tables have been exposed. This is not a
replacement for the random-table producer. -/
structure SamplingSequence (F : Type*) [DecidableEq F] (Admissible : Finset F → Prop)
    (L Ω : ℕ → Type*) [∀ n, Fintype (L n)] [∀ n, Nonempty (L n)]
    [∀ n, DecidableEq (L n)] [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]
    (label : ∀ n, Ω n → F → L n) where
  singleton : ∀ e : F, Tendsto (fun n =>
    ((FiniteLaw.uniform : FiniteLaw (Ω n)).map (fun a => label n a e)).totalVariation
      FiniteLaw.uniform) atTop (𝓝 0)
  star : ∀ (I : Finset F) (e : F), e ∉ I → Admissible (insert e I) → ∀ k : ℕ,
    ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      ∃ κ : FiniteLaw (ConditionalStar (label n) I k),
        (∀ j, (κ.map (ConditionalStar.branch j)).totalVariation FiniteLaw.uniform ≤ η n) ∧
        (κ.map (fun b j => label n (ConditionalStar.branch j b) e)).totalVariation
          (FiniteLaw.uniform : FiniteLaw (Fin (k + 1) → L n)) ≤ η n

/-- Actual normalized orbit points along a symmetric finite generator list. -/
structure EnergyOrbit (L X : Type*) [Fintype L] [MetricSpace X] (M : ℝ) where
  cat : CATZero X
  base : X
  isom : L → X ≃ᵢ X
  inverse : L ≃ L
  symmetric : ∀ i, isom (inverse i) = (isom i).symm
  minimum : ∀ y : X, (∑ i, dist base (isom i base) ^ 2) ≤ ∑ i, dist y (isom i y) ^ 2
  energy : (𝔼 i, dist base (isom i base) ^ 2) = 1
  bound : ∀ i, dist base (isom i base) ≤ M

namespace EnergyOrbit
variable {L X : Type*} [Fintype L] [MetricSpace X] {M : ℝ} (O : EnergyOrbit L X M)

abbrev Cone := TangentCone O.cat O.base
abbrev cone : ConeData O.Cone := TangentCone.coneData O.cat O.base








end EnergyOrbit

namespace SamplingSequence
universe u v w
variable {F : Type u} [DecidableEq F] {Admissible : Finset F → Prop}
  {L Ω : ℕ → Type v} [∀ n, Fintype (L n)] [∀ n, Nonempty (L n)]
  [∀ n, DecidableEq (L n)] [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]
  {label : ∀ n, Ω n → F → L n} (S : SamplingSequence F Admissible L Ω label)
  {X : ℕ → Type w} [∀ n, MetricSpace (X n)] {M : ℝ}
  (O : ∀ n, EnergyOrbit (L n) (X n) M)

include S



end SamplingSequence
end HyperbolicObstruction


noncomputable section
open scoped BigOperators
open Filter Topology
namespace HyperbolicObstruction
namespace EnergyOrbit


end EnergyOrbit

namespace IsometricAction
variable {G X : Type*} [Group G] [MetricSpace X]


end IsometricAction

namespace OrbitWord
variable {F L Ω G X : Type*} [Group G]






end OrbitWord

namespace SamplingSequence
universe u v w z
variable {F : Type u} [DecidableEq F] {Admissible : Finset F → Prop}
  {L Ω : ℕ → Type v} [∀ n, Fintype (L n)] [∀ n, Nonempty (L n)]
  [∀ n, DecidableEq (L n)] [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]
  {label : ∀ n, Ω n → F → L n} (S : SamplingSequence F Admissible L Ω label)
  {X : ℕ → Type w} [∀ n, MetricSpace (X n)] {M : ℝ}
  (O : ∀ n, EnergyOrbit (L n) (X n) M)
  {G : ℕ → Type z} [∀ n, Group (G n)]
  (A : ∀ n, G n →* (X n ≃ᵢ X n)) (letter : ∀ n, L n → G n)
  (hact : ∀ n i, A n (letter n i) = (O n).isom i)
include S hact


end SamplingSequence
end HyperbolicObstruction

noncomputable section
open scoped BigOperators
open Filter Topology
namespace HyperbolicObstruction
namespace CATZero
variable {X : Type*} [MetricSpace X]



end CATZero

namespace SamplingSequence
universe u v w
variable {F : Type u} [DecidableEq F] {Admissible : Finset F → Prop}
  {L Ω : ℕ → Type v} [∀ n, Fintype (L n)] [∀ n, Nonempty (L n)]
  [∀ n, DecidableEq (L n)] [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]
  {label : ∀ n, Ω n → F → L n} (S : SamplingSequence F Admissible L Ω label)
  {X : ℕ → Type w} [∀ n, MetricSpace (X n)] {M : ℝ}
  (O : ∀ n, EnergyOrbit (L n) (X n) M)
include S


end SamplingSequence
end HyperbolicObstruction
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end

section

end
end

end OAI

end
end

section

@[expose] public section


namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction
namespace MasterGraph
open IncidenceTemplate
abbrev Vertex := CoreGeometry.Vertex ⊕ TwoPath

def left (τ : TwoPath) : CoreGeometry.Vertex :=
  if τ.val.1.val.1 = τ.val.2.val.1 then .inr τ.val.1.val.2 else .inl τ.val.1.val.1
def middle (τ : TwoPath) : CoreGeometry.Vertex :=
  if τ.val.1.val.1 = τ.val.2.val.1 then .inl τ.val.1.val.1 else .inr τ.val.1.val.2
def right (τ : TwoPath) : CoreGeometry.Vertex :=
  if τ.val.1.val.1 = τ.val.2.val.1 then .inr τ.val.2.val.2 else .inl τ.val.2.val.1

def source : Field → Vertex
  | .inl e => .inl (.inl e.val.1)
  | .inr (τ, j) => if j = 0 then .inl (right τ) else .inr τ

def target : Field → Vertex
  | .inl e => .inl (.inr e.val.2)
  | .inr (τ, j) => if j = 0 then .inr τ else .inl (left τ)

/-- An oriented traversal of one of the fixed master fields. -/
structure Step (a b : Vertex) where
  field : Field
  forward : Bool
  endpoints : if forward then source field = a ∧ target field = b
    else target field = a ∧ source field = b

namespace Step

def pos (f : Field) : Step (source f) (target f) := ⟨f, true, by simp⟩
def neg (f : Field) : Step (target f) (source f) := ⟨f, false, by simp⟩
def symm {a b : Vertex} (s : Step a b) : Step b a :=
  ⟨s.field, !s.forward, by
    have hs := s.endpoints
    cases h : s.forward <;> simp only [h, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte] at hs ⊢ <;> exact hs.symm⟩

variable {a b : Vertex}
lemma endpoints_pos (s : Step a b) (h : s.forward = true) : source s.field = a ∧ target s.field = b := by
  simpa only [h, Bool.true_eq, ↓reduceIte] using s.endpoints
lemma endpoints_neg (s : Step a b) (h : s.forward = false) : target s.field = a ∧ source s.field = b := by
  simpa only [h, Bool.false_eq_true, ↓reduceIte] using s.endpoints
end Step

/-- Finite paths, with edges carrying their actual named fields. -/
inductive Path : Vertex → Vertex → Type
  | nil (a : Vertex) : Path a a
  | cons {a b c : Vertex} (s : Step a b) (p : Path b c) : Path a c

namespace Path
variable {a b c : Vertex}
def length : {a b : Vertex} → Path a b → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ p => p.length + 1

def fields : {a b : Vertex} → Path a b → List Field
  | _, _, .nil _ => []
  | _, _, .cons s p => s.field :: p.fields


def append : {a b c : Vertex} → Path a b → Path b c → Path a c
  | _, _, _, .nil _, q => q
  | _, _, _, .cons s p, q => .cons s (append p q)

def symm : {a b : Vertex} → Path a b → Path b a
  | _, _, .nil a => .nil a
  | _, _, .cons s p => p.symm.append (.cons s.symm (.nil _))
end Path

/-- Core adjacency corresponds to the unique actual core field. -/
def coreStep {a b : CoreGeometry.Vertex} (h : CoreGeometry.Adjacent a b) : Step (.inl a) (.inl b) := by
  cases a with
  | inl r =>
    cases b with
    | inl r' => exact h.elim
    | inr l => exact Step.pos (.inl ⟨(r,l), h⟩)
  | inr l =>
    cases b with
    | inl r => exact Step.neg (.inl ⟨(r,l), h⟩)
    | inr l' => exact h.elim

/-- The unoriented field of a core adjacency. -/
def coreEdge {a b : CoreGeometry.Vertex} (h : CoreGeometry.Adjacent a b) : Edge := by
  cases a with
  | inl r =>
    cases b with
    | inl _ => exact h.elim
    | inr l => exact ⟨(r,l), h⟩
  | inr l =>
    cases b with
    | inl r => exact ⟨(r,l), h⟩
    | inr _ => exact h.elim

lemma coreStep_field {a b : CoreGeometry.Vertex} (h : CoreGeometry.Adjacent a b) :
    (coreStep h).field = .inl (coreEdge h) := by
  cases a <;> cases b <;> first | exact h.elim | rfl







/-- The actual two core sides of a decoration. -/
def first (τ : TwoPath) : Step (.inl (left τ)) (.inl (middle τ)) :=
  ⟨.inl τ.val.1, if τ.val.1.val.1 = τ.val.2.val.1 then false else true, by
    by_cases h : τ.val.1.val.1 = τ.val.2.val.1 <;>
      simp [h, source, target, left, middle]⟩

def second (τ : TwoPath) : Step (.inl (middle τ)) (.inl (right τ)) :=
  ⟨.inl τ.val.2, if τ.val.1.val.1 = τ.val.2.val.1 then true else false, by
    by_cases h : τ.val.1.val.1 = τ.val.2.val.1
    · simp [h, source, target, middle, right]
    · have he := τ.property.2.resolve_left h
      simp [h, he, source, target, middle, right]⟩

lemma first_field (τ : TwoPath) : (first τ).field = .inl τ.val.1 := rfl
lemma second_field (τ : TwoPath) : (second τ).field = .inl τ.val.2 := rfl

/-- A fixed anchor and genuine paths in the finite literal core graph. -/
def root : Vertex := .inl (.inl 0)

theorem corePath_nonempty (v : CoreGeometry.Vertex) : Nonempty (Path root (.inl v)) := by
  rcases v with r | l
  · fin_cases r
    · exact ⟨(.nil _)⟩
    · exact ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 2)) (by decide)) (.cons (coreStep (a := (.inr 2)) (b := (.inl 1)) (by decide)) (.nil _)))⟩
    · exact ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 1)) (by decide)) (.cons (coreStep (a := (.inr 1)) (b := (.inl 2)) (by decide)) (.nil _)))⟩
    · exact ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 6)) (by decide)) (.cons (coreStep (a := (.inr 6)) (b := (.inl 3)) (by decide)) (.nil _)))⟩
    · exact ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 2)) (by decide)) (.cons (coreStep (a := (.inr 2)) (b := (.inl 4)) (by decide)) (.nil _)))⟩
    · exact ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 1)) (by decide)) (.cons (coreStep (a := (.inr 1)) (b := (.inl 5)) (by decide)) (.nil _)))⟩
    · exact ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 6)) (by decide)) (.cons (coreStep (a := (.inr 6)) (b := (.inl 6)) (by decide)) (.nil _)))⟩
    · exact ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 1)) (by decide)) (.cons (coreStep (a := (.inr 1)) (b := (.inl 7)) (by decide)) (.nil _)))⟩
    · exact ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 2)) (by decide)) (.cons (coreStep (a := (.inr 2)) (b := (.inl 8)) (by decide)) (.nil _)))⟩
    · exact ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 1)) (by decide)) (.cons (coreStep (a := (.inr 1)) (b := (.inl 9)) (by decide)) (.nil _)))⟩
    · exact ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 6)) (by decide)) (.cons (coreStep (a := (.inr 6)) (b := (.inl 10)) (by decide)) (.nil _)))⟩
  · fin_cases l
    · exact ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 1)) (by decide)) (.cons (coreStep (a := (.inr 1)) (b := (.inl 2)) (by decide)) (.cons (coreStep (a := (.inl 2)) (b := (.inr 0)) (by decide)) (.nil _))))⟩
    · exact ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 1)) (by decide)) (.nil _))⟩
    · exact ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 2)) (by decide)) (.nil _))⟩
    · exact ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 1)) (by decide)) (.cons (coreStep (a := (.inr 1)) (b := (.inl 5)) (by decide)) (.cons (coreStep (a := (.inl 5)) (b := (.inr 3)) (by decide)) (.nil _))))⟩
    · exact ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 1)) (by decide)) (.cons (coreStep (a := (.inr 1)) (b := (.inl 2)) (by decide)) (.cons (coreStep (a := (.inl 2)) (b := (.inr 4)) (by decide)) (.nil _))))⟩
    · exact ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 1)) (by decide)) (.cons (coreStep (a := (.inr 1)) (b := (.inl 5)) (by decide)) (.cons (coreStep (a := (.inl 5)) (b := (.inr 5)) (by decide)) (.nil _))))⟩
    · exact ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 6)) (by decide)) (.nil _))⟩


def corePath (v : CoreGeometry.Vertex) : Path root (.inl v) := Classical.choice (corePath_nonempty v)

def route (v : Vertex) : Path root v :=
  match v with
  | .inl v => corePath v
  | .inr τ => (corePath (right τ)).append (.cons (Step.pos (.inr (τ,0))) (.nil _))




end MasterGraph
end HyperbolicObstruction
end
end

section

end
end

end OAI

end
end

section

@[expose] public section


namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction
namespace MasterGraph
open IncidenceTemplate

namespace Step
variable {G L : Type*} [Group G]
def value {a b : Vertex} (s : Step a b) (label : Field → L) (letter : L → G) : G :=
  if s.forward then letter (label s.field) else (letter (label s.field))⁻¹

end Step

namespace Path
variable {G L : Type*} [Group G] {a b c : Vertex}
def eval (label : Field → L) (letter : L → G) : {a b : Vertex} → Path a b → G
  | _, _, .nil _ => 1
  | _, _, .cons s p => s.value label letter * p.eval label letter








lemma bound {X : Type*} [MetricSpace X] (A : G →* (X ≃ᵢ X)) (o : X)
    (label : Field → L) (letter : L → G) {M : ℝ}
    (hb : ∀ i, dist o (A (letter i) o) ≤ M) (p : Path a b) :
    dist o (A (p.eval label letter) o) ≤ p.length * M := by
  induction p with
  | nil => simp [eval, length]
  | cons s p ih =>
    have hs : dist o (A (s.value label letter) o) ≤ M := by
      cases h : s.forward
      · simpa only [Step.value, h, Bool.false_eq_true, ↓reduceIte,
          IsometricAction.displacement_inv] using hb (label s.field)
      · simpa only [Step.value, h, ↓reduceIte] using hb (label s.field)
    have hh := (IsometricAction.displacement_mul_le A o _ _).trans (add_le_add hs ih)
    simpa [eval, length, add_mul, add_comm M] using hh
end Path

/-- Actual consistency of the labelled graph in a group, not a metric
configuration or a conclusion of the sampling argument. -/
structure Potential {L G : Type*} [Group G] (label : Field → L) (letter : L → G) where
  val : Vertex → G
  root_one : val root = 1
  edge : ∀ f, val (target f) = val (source f) * letter (label f)

namespace Potential
variable {L G : Type*} [Group G] {label : Field → L} {letter : L → G}
  (g : Potential label letter)

lemma step {a b : Vertex} (s : Step a b) : g.val b = g.val a * s.value label letter := by
  cases h : s.forward
  · obtain ⟨ha,hb⟩ := s.endpoints_neg h
    simp only [Step.value, h, Bool.false_eq_true, ↓reduceIte]
    have hh := g.edge s.field
    simp only [ha,hb] at hh
    rw [hh, mul_assoc, mul_inv_cancel, mul_one]
  · obtain ⟨ha,hb⟩ := s.endpoints_pos h
    simp only [Step.value, h, ↓reduceIte]
    simpa only [ha,hb] using g.edge s.field

lemma path {a b : Vertex} (p : Path a b) : g.val b = g.val a * p.eval label letter := by
  induction p with
  | nil => simp [Path.eval]
  | cons s p ih => rw [ih, g.step s, mul_assoc]; rfl

lemma route (v : Vertex) : g.val v = (MasterGraph.route v).eval label letter := by
  simpa only [g.root_one, one_mul] using g.path (MasterGraph.route v)



end Potential
end MasterGraph
end HyperbolicObstruction
end
end

section

end
end

end OAI

end
end

section

@[expose] public section


namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction
open scoped BigOperators
namespace FiniteLaw
variable {α : Type*} [Fintype α]
/-- Product of the independent Bernoulli trials in the source table model. -/
def bernoulliProduct {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) : FiniteLaw (I → Bool) where
  mass w := ∏ i, if w i then p i else 1 - p i
  nonneg w := Finset.prod_nonneg (fun i _ => by
    split_ifs
    · exact (hp i).1
    · exact sub_nonneg.mpr (hp i).2)
  sum_one := by
    rw [← Fintype.prod_sum (fun i (b : Bool) => if b then p i else 1 - p i)]
    simp

lemma bernoulliProduct_expect_product {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (f : I → Bool → ℝ) :
    (bernoulliProduct p hp).expect (fun w => ∏ i, f i (w i)) =
      ∏ i, ((1 - p i) * f i false + p i * f i true) := by
  unfold expect bernoulliProduct
  simp only
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (b : Bool) => (if b then p i else 1 - p i) * f i b)]
  simp [add_comm]

/-- Probability of simultaneous inclusion for any specified, distinct trials. -/
lemma bernoulliProduct_all {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (s : Finset I) :
    (bernoulliProduct p hp).expect (fun w => if ∀ i ∈ s, w i = true then 1 else 0) =
      ∏ i ∈ s, p i := by
  classical
  have hprod (w : I → Bool) :
      (if ∀ i ∈ s, w i = true then (1 : ℝ) else 0) =
        ∏ i, if i ∈ s → w i = true then (1 : ℝ) else 0 := by
    rw [Fintype.prod_boole]
  rw [show (fun w : I → Bool => if ∀ i ∈ s, w i = true then (1 : ℝ) else 0) =
      (fun w => ∏ i, if i ∈ s → w i = true then (1 : ℝ) else 0) from funext hprod]
  rw [bernoulliProduct_expect_product p hp (fun i b => if i ∈ s → b = true then 1 else 0)]
  calc
    _ = ∏ i, if i ∈ s then p i else 1 := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases h : i ∈ s <;> simp [h]
    _ = ∏ i ∈ s, p i := by simp

/-- Probability, in real rather than ENNReal coordinates, of a finite event. -/
def prob (μ : FiniteLaw α) (E : α → Prop) [DecidablePred E] : ℝ :=
  μ.expect (fun a => if E a then 1 else 0)



/-- The finite union bound; no independence is assumed here. -/
lemma prob_exists_le {J : Type*} [Fintype J] (μ : FiniteLaw α)
    (E : J → α → Prop) [∀ j, DecidablePred (E j)] :
    μ.prob (fun a => ∃ j, E j a) ≤ ∑ j, μ.prob (E j) := by
  classical
  unfold prob expect
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro a _
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (μ.nonneg a)
  by_cases h : ∃ j, E j a
  · obtain ⟨j, hj⟩ := h
    simp only [show ∃ j, E j a from ⟨j, hj⟩, ↓reduceIte]
    exact (Finset.single_le_sum (f := fun j => if E j a then (1 : ℝ) else 0)
      (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ j)).trans' (by simp [hj])
  · simp only [h, ↓reduceIte]
    exact Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num

end FiniteLaw

namespace TableModel
variable {F R A : Type*} [Fintype F] [Fintype R] [Fintype A]
  [DecidableEq F] [DecidableEq R] [DecidableEq A]

/-- Each table has a distinct type, but all its coordinate fields use the same
alphabet. Coinciding numerical values at different fields are permitted. -/
abbrev Entry (support : R → Finset F) := Σ r, (support r → A)

def row (support : R → Finset F) (σ : F → A) (r : R) : Entry (A := A) support :=
  ⟨r, fun j => σ j⟩

omit [Fintype F] [Fintype R] [Fintype A] [DecidableEq F] [DecidableEq R] [DecidableEq A] in
lemma row_injective (support : R → Finset F) (σ : F → A) :
    Function.Injective (row support σ) := by
  intro r s he
  exact congrArg Sigma.fst he

def law (support : R → Finset F) (p : R → ℝ)
    (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) :
    FiniteLaw (Entry (A := A) support → Bool) :=
  FiniteLaw.bernoulliProduct (fun e => p e.1) (fun e => hp e.1)

def IsMatch (support : R → Finset F) (w : Entry (A := A) support → Bool)
    (σ : F → A) : Prop := ∀ r, w (row support σ r) = true

instance (support : R → Finset F) (w : Entry (A := A) support → Bool) (σ : F → A) :
    Decidable (IsMatch support w σ) := inferInstanceAs (Decidable (∀ r, w (row support σ r) = true))




end TableModel
end HyperbolicObstruction

noncomputable section
namespace HyperbolicObstruction
open scoped BigOperators
namespace TableModel
variable {F R A : Type*} [Fintype F] [Fintype R] [Fintype A]
  [DecidableEq F] [DecidableEq R] [DecidableEq A]






end TableModel
end HyperbolicObstruction

noncomputable section
namespace HyperbolicObstruction
open scoped BigOperators
namespace TableModel
variable {F R A : Type*} [Fintype F] [Fintype R] [Fintype A]
  [DecidableEq F] [DecidableEq R] [DecidableEq A]

/-- Coincidence counting uses equality only within each coordinate field;
the letters in other fields range independently over the very same alphabet. -/
lemma sum_coincidence (σ : F → A) (W : Finset F) :
    (∑ τ : F → A, if ∀ i ∈ W, τ i = σ i then (1 : ℝ) else 0) =
      (Fintype.card A : ℝ) ^ (Fintype.card F - W.card) := by
  classical
  have he (τ : F → A) :
      (if ∀ i ∈ W, τ i = σ i then (1 : ℝ) else 0) =
      ∏ i, if i ∈ W → τ i = σ i then (1 : ℝ) else 0 := by
    rw [Fintype.prod_boole]
  simp_rw [he]
  rw [← Fintype.prod_sum (fun i (a : A) => if i ∈ W → a = σ i then (1 : ℝ) else 0)]
  calc
    _ = ∏ i : F, if i ∈ W then (1 : ℝ) else Fintype.card A := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ W <;> simp [hi]
    _ = _ := by
      rw [Finset.prod_ite]
      simp [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.subset_univ W)]





end TableModel
end HyperbolicObstruction
end
end
end
end

section

end
end

end OAI

end
end

section

@[expose] public section


namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace FiniteLaw
variable {α : Type*} [Fintype α]

def variance (μ : FiniteLaw α) (f : α → ℝ) : ℝ :=
  μ.expect (fun a => (f a - μ.expect f) ^ 2)


lemma variance_eq (μ : FiniteLaw α) (f : α → ℝ) :
    μ.variance f = μ.expect (fun a => f a ^ 2) - μ.expect f ^ 2 := by
  unfold variance
  simp_rw [sub_sq, show ∀ a, 2 * f a * μ.expect f = (2 * μ.expect f) * f a by intro a; ring]
  rw [μ.expect_add, μ.expect_sub, μ.expect_mul, μ.expect_const]
  ring

lemma expect_abs_sub_le (μ : FiniteLaw α) (f : α → ℝ) :
    μ.expect (fun a => |f a - μ.expect f|) ≤ Real.sqrt (μ.variance f) := by
  simpa only [sq_abs, variance] using μ.expect_le_sqrt (fun a => |f a - μ.expect f|)

lemma markov (μ : FiniteLaw α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) {c : ℝ}
    (hc : 0 < c) : μ.prob (fun a => c ≤ f a) ≤ μ.expect f / c := by
  classical
  apply (le_div_iff₀ hc).mpr
  rw [prob]
  calc
    _ = μ.expect (fun a => c * if c ≤ f a then 1 else 0) := by
      rw [μ.expect_mul]; ring
    _ ≤ μ.expect f := μ.expect_mono fun a => by
      split_ifs with h <;> simp_all


end FiniteLaw

namespace TableModel
variable {F R A : Type*} [Fintype F] [Fintype R] [Fintype A]
  [DecidableEq F] [DecidableEq R] [DecidableEq A]




/-- Arbitrary fixed named fields, not pairwise-distinct numerical letters. -/
def pinCandidates (P : Finset F) (ξ : F → A) : Finset (F → A) :=
  Finset.univ.filter (fun σ => ∀ i ∈ P, σ i = ξ i)

lemma card_pinCandidates (P : Finset F) (ξ : F → A) :
    ((pinCandidates P ξ).card : ℝ) = (Fintype.card A : ℝ) ^ (Fintype.card F - P.card) := by
  rw [← sum_coincidence ξ P]
  simp [pinCandidates]





end TableModel
end HyperbolicObstruction
end
end

section

end
end

end OAI

end
end

section

@[expose] public section


namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace BernoulliCandidates
variable {V S I A : Type*} [Fintype V] [Fintype S] [Fintype I] [Fintype A]
  [DecidableEq V] [DecidableEq S] [DecidableEq I] [DecidableEq A]

/-- Row positions of a candidate may belong to the same array. Actual trials,
not row positions, are the independent Bernoulli variables. -/
def Present (row : (V → A) → S → I) (w : I → Bool) (σ : V → A) : Prop :=
  ∀ s, w (row σ s) = true

instance (row : (V → A) → S → I) (w : I → Bool) (σ : V → A) :
    Decidable (Present row w σ) := inferInstanceAs (Decidable (∀ position, w (row σ position) = true))

def count (row : (V → A) → S → I) (C : Finset (V → A)) (w : I → Bool) : ℕ :=
  (C.filter (Present row w)).card

def shared (row : (V → A) → S → I) (σ τ : V → A) : Finset S :=
  Finset.univ.filter (fun s => ∃ r, row τ s = row σ r)

omit [Fintype V] [Fintype I] [Fintype A] [DecidableEq V] [DecidableEq S] [DecidableEq A] in
lemma shared_image (row : (V → A) → S → I) (σ τ : V → A) :
    (Finset.univ.image (row σ)) ∩ (Finset.univ.image (row τ)) =
      (shared row σ τ).image (row τ) := by
  classical
  ext i
  simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
    shared, Finset.mem_filter]
  constructor
  · rintro ⟨⟨r,hr⟩,⟨s,hs⟩⟩
    exact ⟨s, ⟨r, hs.trans hr.symm⟩, hs⟩
  · rintro ⟨s, ⟨r,he⟩,hs⟩
    exact ⟨⟨r, he.symm.trans hs⟩,⟨s,hs⟩⟩

omit [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq S] [DecidableEq A] in
lemma prob_present (row : (V → A) → S → I) (p : I → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (σ : V → A)
    (hi : Function.Injective (row σ)) :
    (FiniteLaw.bernoulliProduct p hp).prob (fun w => Present row w σ) =
      ∏ s, p (row σ s) := by
  classical
  have he (w : I → Bool) : Present row w σ ↔
      ∀ i ∈ Finset.univ.image (row σ), w i = true := by
    simp [Present]
  simp only [FiniteLaw.prob, he]
  rw [FiniteLaw.bernoulliProduct_all,
    Finset.prod_image (fun _ _ _ _ h => hi h)]

omit [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq S] [DecidableEq A] in
lemma prob_pair (row : (V → A) → S → I) (p : I → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (σ τ : V → A)
    (hσ : Function.Injective (row σ)) (hτ : Function.Injective (row τ))
    (hpos : ∀ s, 0 < p (row τ s)) :
    (FiniteLaw.bernoulliProduct p hp).prob (fun w => Present row w σ ∧ Present row w τ) =
      (∏ s, p (row σ s)) * (∏ s, p (row τ s)) *
        (∏ s ∈ shared row σ τ, p (row τ s))⁻¹ := by
  classical
  have he (w : I → Bool) : Present row w σ ∧ Present row w τ ↔
      ∀ i ∈ Finset.univ.image (row σ) ∪ Finset.univ.image (row τ), w i = true := by
    simp only [Present, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hσ, hτ⟩ i (⟨r, hr⟩ | ⟨r, hr⟩)
      · simpa only [← hr] using hσ r
      · simpa only [← hr] using hτ r
    · intro hh
      exact ⟨fun r => hh _ (Or.inl ⟨r, rfl⟩), fun r => hh _ (Or.inr ⟨r, rfl⟩)⟩
  have hov : (∏ i ∈ (Finset.univ.image (row σ)) ∩ (Finset.univ.image (row τ)), p i) =
      ∏ s ∈ shared row σ τ, p (row τ s) := by
    rw [shared_image, Finset.prod_image (fun _ _ _ _ h => hτ h)]
  have hne : (∏ s ∈ shared row σ τ, p (row τ s)) ≠ 0 :=
    ne_of_gt (Finset.prod_pos (fun s _ => hpos s))
  apply (eq_mul_inv_iff_mul_eq₀ hne).mpr
  simp only [FiniteLaw.prob, he]
  rw [FiniteLaw.bernoulliProduct_all, ← hov, Finset.prod_union_inter,
    Finset.prod_image (fun _ _ _ _ h => hσ h),
    Finset.prod_image (fun _ _ _ _ h => hτ h)]

omit [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq S] [DecidableEq A] in
lemma expect_count (row : (V → A) → S → I) (p : I → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (C : Finset (V → A))
    (hi : ∀ σ ∈ C, Function.Injective (row σ)) (q : S → ℝ)
    (hq : ∀ σ ∈ C, ∀ s, p (row σ s) = q s) :
    (FiniteLaw.bernoulliProduct p hp).expect (fun w => (count row C w : ℝ)) =
      C.card * ∏ s, q s := by
  classical
  have he (w : I → Bool) : (count row C w : ℝ) =
      ∑ σ ∈ C, if Present row w σ then 1 else 0 := by simp [count]
  simp_rw [he]
  unfold FiniteLaw.expect
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ σ ∈ C, ∏ s, q s := by
      apply Finset.sum_congr rfl
      intro σ hσ
      change (FiniteLaw.bernoulliProduct p hp).prob _ = _
      rw [prob_present row p hp σ (hi σ hσ)]
      simp_rw [hq σ hσ]
    _ = _ := by simp

omit [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq S] [DecidableEq A] in
lemma variance_count (row : (V → A) → S → I) (p : I → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (C : Finset (V → A))
    (hi : ∀ σ ∈ C, Function.Injective (row σ)) (q : S → ℝ) (hpos : ∀ s, 0 < q s)
    (hq : ∀ σ ∈ C, ∀ s, p (row σ s) = q s) :
    (FiniteLaw.bernoulliProduct p hp).variance (fun w => (count row C w : ℝ)) =
      (∏ s, q s) ^ 2 * ∑ σ ∈ C, ∑ τ ∈ C, ((∏ s ∈ shared row σ τ, q s)⁻¹ - 1) := by
  classical
  have hc (w : I → Bool) : (count row C w : ℝ) ^ 2 =
      ∑ σ ∈ C, ∑ τ ∈ C, if Present row w σ ∧ Present row w τ then 1 else 0 := by
    have hc : (count row C w : ℝ) = ∑ σ ∈ C, if Present row w σ then 1 else 0 := by simp [count]
    rw [hc, pow_two, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro τ _
    by_cases hσ : Present row w σ <;> by_cases hτ : Present row w τ <;> simp [hσ,hτ]
  have hs : (FiniteLaw.bernoulliProduct p hp).expect (fun w => (count row C w : ℝ) ^ 2) =
      (∏ s, q s) ^ 2 * ∑ σ ∈ C, ∑ τ ∈ C, (∏ s ∈ shared row σ τ, q s)⁻¹ := by
    simp_rw [hc]
    unfold FiniteLaw.expect
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro σ hσ
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro τ hτ
    change (FiniteLaw.bernoulliProduct p hp).prob _ = _
    rw [prob_pair row p hp σ τ (hi σ hσ) (hi τ hτ)
      (fun s => by rw [hq τ hτ]; exact hpos s)]
    simp_rw [hq σ hσ, hq τ hτ]
    ring
  rw [FiniteLaw.variance_eq, hs, expect_count row p hp C hi q hq]
  simp_rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  ring

/-- A fixed, finite overcount of all nonempty matching types. Types with
incompatible coordinate constraints simply have zero realizations. -/
abbrev OverlapType (S : Type*) [Fintype S] := {J : Finset S // J.Nonempty} × (S → S)

def OverlapEvent (row : (V → A) → S → I) (σ τ : V → A) (o : OverlapType S) : Prop :=
  ∀ s ∈ o.1.val, row τ s = row σ (o.2 s)

instance (row : (V → A) → S → I) (σ τ : V → A) (o : OverlapType S) :
    Decidable (OverlapEvent row σ τ o) := inferInstanceAs (Decidable (∀ s ∈ o.1.val, _))

omit [Fintype V] [Fintype I] [Fintype A] [DecidableEq V] [DecidableEq A] in
lemma inverse_overlap_le (row : (V → A) → S → I) (σ τ : V → A)
    (q : S → ℝ) (hq : ∀ s, 0 < q s) :
    (∏ s ∈ shared row σ τ, q s)⁻¹ - 1 ≤
      ∑ o : OverlapType S, if OverlapEvent row σ τ o then (∏ s ∈ o.1.val, q s)⁻¹ else 0 := by
  classical
  have hn (o : OverlapType S) :
      0 ≤ if OverlapEvent row σ τ o then (∏ s ∈ o.1.val, q s)⁻¹ else 0 := by
    split_ifs
    · exact inv_nonneg.mpr (Finset.prod_nonneg fun s _ => (hq s).le)
    · norm_num
  by_cases he : (shared row σ τ).Nonempty
  · let f (s : S) : S := if hs : ∃ r, row τ s = row σ r then Classical.choose hs else s
    let o : OverlapType S := (⟨shared row σ τ, he⟩, f)
    have ho : OverlapEvent row σ τ o := by
      intro s hs
      have hh : ∃ r, row τ s = row σ r := (Finset.mem_filter.mp hs).2
      exact by simpa [o,f,hh] using Classical.choose_spec hh
    have hsingle := Finset.single_le_sum (fun o _ => hn o) (Finset.mem_univ o)
    simp only [ho, ↓reduceIte] at hsingle
    exact (sub_le_self _ zero_le_one).trans hsingle
  · rw [Finset.not_nonempty_iff_eq_empty.mp he]
    simp only [Finset.prod_empty, inv_one, sub_self]
    exact Finset.sum_nonneg fun o _ => hn o

omit [Fintype I] in
/-- Once one admissible second assignment is fixed, every other realization of
an overlap type agrees with it on the union of the selected row supports. This
is a counting fact, not an independence claim about different coordinate fields. -/
lemma overlap_assignment_count (row : (V → A) → S → I) (support : S → Finset V)
    (read : ∀ σ τ s, row σ s = row τ s → ∀ v ∈ support s, σ v = τ v)
    (C : Finset (V → A)) (σ : V → A) (o : OverlapType S) :
    (∑ τ ∈ C, if OverlapEvent row σ τ o then (1 : ℝ) else 0) ≤
      (Fintype.card A : ℝ) ^ (Fintype.card V - (o.1.val.biUnion support).card) := by
  classical
  by_cases he : ∃ τ ∈ C, OverlapEvent row σ τ o
  · obtain ⟨τ₀,hτ₀,he₀⟩ := he
    rw [← TableModel.sum_coincidence τ₀ (o.1.val.biUnion support)]
    calc
      _ ≤ ∑ τ ∈ C, if ∀ v ∈ o.1.val.biUnion support, τ v = τ₀ v then (1 : ℝ) else 0 := by
        apply Finset.sum_le_sum
        intro τ _
        by_cases hh : OverlapEvent row σ τ o
        · have hread : ∀ v ∈ o.1.val.biUnion support, τ v = τ₀ v := by
            intro v hv
            obtain ⟨s,hs,hv⟩ := Finset.mem_biUnion.mp hv
            exact read τ τ₀ s ((hh s hs).trans (he₀ s hs).symm) v hv
          rw [if_pos hh, if_pos hread]
        · simp only [hh, ↓reduceIte]
          split_ifs <;> norm_num
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C)
        (fun _ _ _ => by split_ifs <;> norm_num)
  · have hz : ∀ τ ∈ C, ¬OverlapEvent row σ τ o := by simpa using he
    simp only [Finset.sum_eq_zero (fun τ hτ => if_neg (hz τ hτ))]
    positivity

end BernoulliCandidates
end HyperbolicObstruction
end
end

section

end
end

end OAI

end
end

section

@[expose] public section


namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace BernoulliCandidates
variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq A]

/-- A convenient subset of the actual fieldwise-injective candidates consists
of globally injective free values avoiding every pinned letter. This is only a
lower bound; the actual candidate set does not prohibit cross-field coincidences. -/
lemma card_lower_of_embeddings (C : Finset (V → A)) (B : Finset A)
    (hC : ∀ f : V ↪ {a : A // a ∉ B}, (fun v => (f v).val) ∈ C) :
    ((Fintype.card A - B.card).descFactorial (Fintype.card V)) ≤ C.card := by
  classical
  have hi : Function.Injective (fun f : V ↪ {a : A // a ∉ B} =>
      (⟨fun v => (f v).val, hC f⟩ : C)) := by
    intro f g h
    apply DFunLike.ext
    intro v
    exact Subtype.ext (congrFun (congrArg Subtype.val h) v)
  have hh := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_embedding_eq] at hh
  have hb : Fintype.card {a : A // a ∉ B} = Fintype.card A - B.card := by
    simp
  simpa only [hb, Fintype.card_coe] using hh

lemma real_descFactorial_lower (N b v : ℕ) (h : 2 * (b + v) ≤ N) :
    ((N : ℝ) / 2) ^ v ≤ ((N - b).descFactorial v : ℝ) := by
  have hb : b ≤ N := by omega
  have hnv : v ≤ N - b + 1 := by omega
  have hs : (N : ℝ) / 2 ≤ (N - b + 1 - v : ℕ) := by
    rw [Nat.cast_sub hnv, Nat.cast_add, Nat.cast_sub hb]
    push_cast
    have h' : (2 : ℝ) * (b + v) ≤ N := by exact_mod_cast h
    linarith
  exact (pow_le_pow_left₀ (by positivity) hs v).trans
    (by exact_mod_cast (N - b).pow_sub_le_descFactorial v)

lemma card_lower_half (C : Finset (V → A)) (B : Finset A)
    (hC : ∀ f : V ↪ {a : A // a ∉ B}, (fun v => (f v).val) ∈ C)
    (h : 2 * (B.card + Fintype.card V) ≤ Fintype.card A) :
    ((Fintype.card A : ℝ) / 2) ^ Fintype.card V ≤ C.card := by
  exact (real_descFactorial_lower _ _ _ h).trans
    (by exact_mod_cast card_lower_of_embeddings C B hC)

end BernoulliCandidates
end HyperbolicObstruction
end
end

section

end
end

end OAI

end
end

section

@[expose] public section


namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction
namespace SparsePattern
open scoped BigOperators

/-- Independent table entry types, with their coordinate supports and critical costs.
The table model of Sections 2 and 4 is a concrete instance. -/
structure Pattern (F R : Type*) [Fintype F] [Fintype R] where
  support : R → Finset F
  cost : R → ℤ
  nonneg : ∀ r, 0 ≤ cost r

variable {F R : Type*} [Fintype F] [Fintype R] [DecidableEq F]

namespace Pattern

def exponent (P : Pattern F R) (W : Finset F) : ℤ :=
  W.card - ∑ r, if P.support r ⊆ W then P.cost r else 0


lemma exponent_eq_card (P : Pattern F R) (I : Finset F)
    (hI : ∀ r, ¬P.support r ⊆ I) : P.exponent I = I.card := by
  simp [exponent, hI]

/-- The maximal critical closure in Section 4. The conclusions retain a full
unit integer margin, not merely strictness. -/
theorem critical_closure (P : Pattern F R) (I : Finset F) (e : F)
    (he : e ∉ I) (hI : P.exponent I = I.card)
    (hbudget : ∀ W, I ⊆ W → (I.card : ℤ) ≤ P.exponent W)
    (htest : ∀ W, insert e I ⊆ W → ((insert e I).card : ℤ) ≤ P.exponent W) :
    ∃ U : Finset F, I ⊆ U ∧ P.exponent U = I.card ∧ e ∉ U ∧
      ∀ V : Finset F, V.Nonempty → Disjoint V U →
        1 ≤ P.exponent (U ∪ V) - P.exponent U := by
  classical
  let B : Finset (Finset F) := Finset.univ.filter (fun U => I ⊆ U ∧ P.exponent U = I.card)
  have hmem : I ∈ B := by simp [B, hI]
  obtain ⟨U, hU, hmax⟩ := B.exists_max_image Finset.card ⟨I, hmem⟩
  have hU' : I ⊆ U ∧ P.exponent U = I.card := (Finset.mem_filter.mp hU).2
  refine ⟨U, hU'.1, hU'.2, ?_, ?_⟩
  · intro heU
    have hh := htest U (Finset.insert_subset heU hU'.1)
    rw [Finset.card_insert_of_notMem he, Nat.cast_add, Nat.cast_one, hU'.2] at hh
    omega
  · intro V hV hd
    have hsub : I ⊆ U ∪ V := hU'.1.trans Finset.subset_union_left
    have hb := hbudget (U ∪ V) hsub
    have hne : P.exponent (U ∪ V) ≠ (I.card : ℤ) := by
      intro heq
      have hm : U ∪ V ∈ B := by simp [B, hsub, heq]
      have hm' := hmax (U ∪ V) hm
      have hc : (U ∪ V).card = U.card + V.card :=
        Finset.card_union_of_disjoint hd.symm
      have hv := Finset.card_pos.mpr hV
      omega
    rw [hU'.2]
    omega

end Pattern
end SparsePattern


end HyperbolicObstruction
end
end
end

end OAI

end
end

section

@[expose] public section


namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction
namespace SparsePattern.Pattern
open scoped BigOperators
variable {F R B : Type*} [Fintype F] [Fintype R] [Fintype B] [DecidableEq F]
  (P : SparsePattern.Pattern F R)

/-- Cost of the unconditioned entries of one star branch supported in A∪V. -/
def branchCost (U A V : Finset F) : ℤ :=
  ∑ r, if P.support r ⊆ A ∪ V ∧ ¬P.support r ⊆ U then P.cost r else 0

/-- Exact critical exponent of a star-coordinate subset. Central coordinates
are counted once, and outside coordinates separately in each branch. -/
def starExponent (U A : Finset F) (V : B → Finset F) : ℤ :=
  P.exponent A + ∑ j, ((V j).card - P.branchCost U A (V j))

lemma branchCost_mono {U A A' V : Finset F} (hA : A ⊆ A') :
    P.branchCost U A V ≤ P.branchCost U A' V := by
  classical
  apply Finset.sum_le_sum
  intro r _
  by_cases h : P.support r ⊆ A ∪ V ∧ ¬P.support r ⊆ U
  · have h' : P.support r ⊆ A' ∪ V ∧ ¬P.support r ⊆ U :=
      ⟨h.1.trans (Finset.union_subset_union_left hA), h.2⟩
    simp [h, h']
  · simp only [h, ↓reduceIte]
    split_ifs <;> simp [P.nonneg]

lemma increment_eq {U V : Finset F} (hd : Disjoint U V) :
    P.exponent (U ∪ V) - P.exponent U = (V.card : ℤ) - P.branchCost U U V := by
  classical
  have hc : ((U ∪ V).card : ℤ) = U.card + V.card := by
    exact_mod_cast Finset.card_union_of_disjoint hd
  have he : (∑ r, if P.support r ⊆ U ∪ V then P.cost r else 0) =
      (∑ r, if P.support r ⊆ U then P.cost r else 0) + P.branchCost U U V := by
    rw [branchCost, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    by_cases hu : P.support r ⊆ U
    · simp [hu, hu.trans Finset.subset_union_left]
    · simp [hu]
  unfold exponent
  rw [hc, he]
  ring

lemma starExponent_lower {U A : Finset F} {V : B → Finset F} (hA : A ⊆ U)
    (hd : ∀ j, Disjoint U (V j)) :
    P.exponent A + ∑ j, (P.exponent (U ∪ V j) - P.exponent U) ≤ P.starExponent U A V := by
  unfold starExponent
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro j _
  rw [P.increment_eq (hd j)]
  exact sub_le_sub_left (P.branchCost_mono hA) _

lemma branchCost_empty {U V : Finset F} (hd : Disjoint U V)
    (hne : ∀ r, (P.support r).Nonempty) :
    P.branchCost U ∅ V = ∑ r, if P.support r ⊆ V then P.cost r else 0 := by
  classical
  apply Finset.sum_congr rfl
  intro r _
  simp only [Finset.empty_union]
  by_cases hv : P.support r ⊆ V
  · have hu : ¬P.support r ⊆ U := by
      intro hu
      obtain ⟨x,hx⟩ := hne r
      exact Finset.disjoint_left.mp hd (hu hx) (hv hx)
    simp [hv, hu]
  · simp [hv]

lemma starExponent_empty {U : Finset F} {V : B → Finset F}
    (hd : ∀ j, Disjoint U (V j)) (hne : ∀ r, (P.support r).Nonempty) :
    P.starExponent U ∅ V = ∑ j, P.exponent (V j) := by
  have hp : P.exponent ∅ = 0 := by
    unfold exponent
    simp only [Finset.card_empty, Nat.cast_zero, Finset.subset_empty]
    have ht (r : R) : P.support r ≠ ∅ := Finset.nonempty_iff_ne_empty.mp (hne r)
    simp [ht]
  unfold starExponent
  rw [hp, zero_add]
  apply Finset.sum_congr rfl
  intro j _
  rw [P.branchCost_empty (hd j) hne]
  rfl

/-- Extension overlaps retain at least one full integer of critical margin. -/
lemma extension_margin {U : Finset F} {V : B → Finset F}
    (hd : ∀ j, Disjoint U (V j)) (ha : ∃ j, (V j).Nonempty)
    (gap : ∀ W, W.Nonempty → Disjoint U W → 1 ≤ P.exponent (U ∪ W) - P.exponent U) :
    1 ≤ ∑ j, ((V j).card - P.branchCost U U (V j)) := by
  classical
  have hnon (j : B) : 0 ≤ (V j).card - P.branchCost U U (V j) := by
    rw [← P.increment_eq (hd j)]
    by_cases hv : (V j).Nonempty
    · exact (gap _ hv (hd j)).trans' (by norm_num)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hv, Finset.union_empty, sub_self]
  obtain ⟨j,hj⟩ := ha
  have hh := gap _ hj (hd j)
  rw [P.increment_eq (hd j)] at hh
  exact hh.trans (Finset.single_le_sum (fun i _ => hnon i) (Finset.mem_univ j))

/-- The leaf overlap margin, including the separate A=∅ case. The `active`
assumption records that W is a union of supports of shared entries, rather than
an arbitrary nonempty collection of coordinates. -/
theorem leaf_margin {U A : Finset F} {V : B → Finset F} {e : F}
    (hA : A ⊆ U) (hd : ∀ j, Disjoint U (V j))
    (budget : ∀ W : Finset F, (min 2 W.card : ℕ) ≤ P.exponent W)
    (supports : ∀ r, 3 ≤ (P.support r).card)
    (gap : ∀ W, W.Nonempty → Disjoint U W → 1 ≤ P.exponent (U ∪ W) - P.exponent U)
    (active : A = ∅ → (∃ j, (V j).Nonempty) ∧ ∀ j, (V j).Nonempty → 3 ≤ (V j).card) :
    1 ≤ P.starExponent U A V - ∑ j, if e ∈ V j then (1 : ℤ) else 0 := by
  classical
  by_cases hA0 : A = ∅
  · subst A
    have hne : ∀ r, (P.support r).Nonempty := fun r => Finset.card_pos.mp (by have := supports r; omega)
    rw [P.starExponent_empty hd hne, ← Finset.sum_sub_distrib]
    obtain ⟨⟨j,hj⟩, hv⟩ := active rfl
    have hlo (i : B) : 0 ≤ P.exponent (V i) - (if e ∈ V i then 1 else 0) := by
      have hh := budget (V i)
      by_cases hi : (V i).Nonempty
      · have hc := hv i hi
        have hm : min 2 (V i).card = 2 := by omega
        rw [hm] at hh
        split_ifs <;> omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hi] at hh ⊢
        simp only [Finset.notMem_empty, ↓reduceIte, sub_zero]
        simpa using hh
    have hc := hv j hj
    have hh := budget (V j)
    have hm : min 2 (V j).card = 2 := by omega
    rw [hm] at hh
    have hone : 1 ≤ P.exponent (V j) - (if e ∈ V j then 1 else 0) := by split_ifs <;> omega
    exact hone.trans (Finset.single_le_sum (fun i _ => hlo i) (Finset.mem_univ j))
  · have hcard : 0 < A.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA0)
    have hb := budget A
    have hone : 1 ≤ P.exponent A := by omega
    have hi (j : B) : (if e ∈ V j then (1 : ℤ) else 0) ≤
        P.exponent (U ∪ V j) - P.exponent U := by
      by_cases hv : (V j).Nonempty
      · have hh := gap _ hv (hd j)
        split_ifs <;> omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hv]
        simp
    have hs := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hi j)
    have hl := P.starExponent_lower hA hd
    omega

end SparsePattern.Pattern
end HyperbolicObstruction
end
end

section

end
end

end OAI

end
end

section

@[expose] public section


namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace FiniteLaw
variable {I : Type*} [DecidableEq I]

def joinTables (S : Finset I) (a : S → Bool) (b : {i : I // i ∉ S} → Bool) : I → Bool :=
  (Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun _ => Bool)).symm (a,b)

@[simp] lemma joinTables_in (S : Finset I) (a : S → Bool) (b : {i : I // i ∉ S} → Bool)
    (i : S) : joinTables S a b i.val = a i := by
  simp [joinTables,Equiv.piEquivPiSubtypeProd_symm_apply,i.property]

@[simp] lemma joinTables_out (S : Finset I) (a : S → Bool) (b : {i : I // i ∉ S} → Bool)
    (i : {i : I // i ∉ S}) : joinTables S a b i.val = b i := by
  simp [joinTables,Equiv.piEquivPiSubtypeProd_symm_apply,i.property]

variable [Fintype I]

lemma bernoulliProduct_mass_join (p : I → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (S : Finset I) (a : S → Bool) (b : {i : I // i ∉ S} → Bool) :
    (bernoulliProduct p hp).mass (joinTables S a b) =
      (bernoulliProduct (fun i : S => p i.val) (fun i => hp i.val)).mass a *
      (bernoulliProduct (fun i : {i : I // i ∉ S} => p i.val) (fun i => hp i.val)).mass b := by
  change (∏ i, if joinTables S a b i then p i else 1 - p i) = _
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ S)]
  simp only [joinTables_in,joinTables_out,bernoulliProduct]
  congr 1
  apply Finset.prod_congr (by ext; simp)
  intros
  rfl

lemma bernoulliProduct_expect_split (p : I → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (S : Finset I) (f : (I → Bool) → ℝ) :
    (bernoulliProduct p hp).expect f =
      (bernoulliProduct (fun i : S => p i.val) (fun i => hp i.val)).expect (fun a =>
        (bernoulliProduct (fun i : {i : I // i ∉ S} => p i.val) (fun i => hp i.val)).expect
          (fun b => f (joinTables S a b))) := by
  unfold expect
  rw [← (Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun _ => Bool)).symm.sum_comp
    (fun w => (bernoulliProduct p hp).mass w * f w),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  change (bernoulliProduct p hp).mass (joinTables S a b) * f (joinTables S a b) = _
  rw [bernoulliProduct_mass_join]
  ring

/-- Exact independence of an arbitrary outside-trial statistic from the event
that every trial in S is present. -/
theorem bernoulliProduct_event_mul (p : I → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (S : Finset I) (f : (I → Bool) → ℝ)
    (depends : ∀ w z, (∀ i, i ∉ S → w i = z i) → f w = f z) :
    (bernoulliProduct p hp).expect (fun w => if ∀ i ∈ S, w i = true then f w else 0) =
      (∏ i ∈ S, p i) * (bernoulliProduct p hp).expect f := by
  let μ₁ := bernoulliProduct (fun i : S => p i.val) (fun i => hp i.val)
  let μ₂ := bernoulliProduct (fun i : {i : I // i ∉ S} => p i.val) (fun i => hp i.val)
  let g (b : {i : I // i ∉ S} → Bool) := f (joinTables S (fun _ => true) b)
  have hf (a : S → Bool) (b : {i : I // i ∉ S} → Bool) : f (joinTables S a b) = g b := by
    apply depends
    intro i hi
    exact (joinTables_out S a b ⟨i,hi⟩).trans (joinTables_out S (fun _ => true) b ⟨i,hi⟩).symm
  have he (a : S → Bool) (b : {i : I // i ∉ S} → Bool) :
      (∀ i ∈ S, joinTables S a b i = true) ↔ ∀ i, a i = true := by
    constructor
    · intro h i
      simpa only [joinTables_in] using h i.val i.property
    · intro h i hi
      exact (joinTables_in S a b ⟨i,hi⟩).trans (h ⟨i,hi⟩)
  have hmean : (bernoulliProduct p hp).expect f = μ₂.expect g := by
    rw [bernoulliProduct_expect_split p hp S]
    simp only [hf]
    exact μ₁.expect_const _
  have hprob : μ₁.expect (fun a => if ∀ i, a i = true then (1 : ℝ) else 0) = ∏ i ∈ S, p i := by
    have h := bernoulliProduct_all p hp S
    rw [bernoulliProduct_expect_split p hp S] at h
    simp only [he] at h
    simp only [expect_const] at h
    exact h
  rw [bernoulliProduct_expect_split p hp S,hmean]
  simp only [hf,he]
  have hs : ∀ a : S → Bool,
      μ₂.expect (fun b => if ∀ i, a i = true then g b else 0) =
      (if ∀ i, a i = true then (1 : ℝ) else 0) * μ₂.expect g := by
    intro a
    split_ifs <;> simp [expect_const]
  change μ₁.expect (fun a => μ₂.expect (fun b => if ∀ i, a i = true then g b else 0)) = _
  simp_rw [hs]
  calc
    _ = μ₁.expect (fun a => μ₂.expect g * (if ∀ i, a i = true then (1 : ℝ) else 0)) := by
      congr 1; funext a; ring
    _ = μ₂.expect g * μ₁.expect (fun a => if ∀ i, a i = true then (1 : ℝ) else 0) := μ₁.expect_mul _ _
    _ = _ := by rw [hprob]; ring

end FiniteLaw
end HyperbolicObstruction
end
end

section

end
end

end OAI

end
end

section

@[expose] public section


namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace FiniteLaw
variable {α : Type*} [Fintype α]

lemma prob_mono (μ : FiniteLaw α) {E F : α → Prop} [DecidablePred E] [DecidablePred F]
    (h : ∀ a, E a → F a) : μ.prob E ≤ μ.prob F := by
  apply μ.expect_mono
  intro a
  by_cases he : E a
  · simp [he,h a he]
  · simp [he]
    split_ifs <;> norm_num

lemma prob_or_le (μ : FiniteLaw α) (E F : α → Prop) [DecidablePred E] [DecidablePred F] :
    μ.prob (fun a => E a ∨ F a) ≤ μ.prob E + μ.prob F := by
  rw [prob, prob, prob, ← μ.expect_add]
  apply μ.expect_mono
  intro a
  by_cases he : E a <;> by_cases hf : F a <;> simp [he,hf]

lemma bernoulli_centered_exp_le {p t : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (ht : |t| ≤ 1) :
    (1-p)*Real.exp (t*(0-p)) + p*Real.exp (t*(1-p)) ≤ Real.exp (p*t^2) := by
  have he : Real.exp t - 1 - t ≤ t^2 :=
    (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le ht)
  calc
    _ = Real.exp (-t*p) * (1+p*(Real.exp t-1)) := by
      rw [show t*(1-p) = -t*p+t by ring, show t*(0-p) = -t*p by ring, Real.exp_add]
      ring
    _ ≤ Real.exp (-t*p) * Real.exp (p*(Real.exp t-1)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      have hh := Real.add_one_le_exp (p*(Real.exp t-1))
      linarith
    _ = Real.exp (p*(Real.exp t-1-t)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left he hp.1)

/-- The centered Bernoulli count in a specified trial set. Trials belonging to
other table entries are integrated out, not made dependent. -/
def centeredCount {I : Type*} [Fintype I] (p : I → ℝ) (S : Finset I) (w : I → Bool) : ℝ :=
  ∑ i ∈ S, ((if w i then (1:ℝ) else 0) - p i)

lemma centeredCount_mgf {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (S : Finset I) {t : ℝ} (ht : |t| ≤ 1) :
    (bernoulliProduct p hp).expect (fun w => Real.exp (t*centeredCount p S w)) ≤
      Real.exp ((∑ i ∈ S, p i)*t^2) := by
  classical
  have hx (w : I → Bool) : Real.exp (t*centeredCount p S w) =
      ∏ i, Real.exp (t*(if i ∈ S then (if w i then (1:ℝ) else 0)-p i else 0)) := by
    rw [← Real.exp_sum]
    congr 1
    simp only [centeredCount,Finset.mul_sum,mul_ite,mul_zero]
    simp only [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  simp_rw [hx]
  rw [bernoulliProduct_expect_product p hp
    (fun i (b : Bool) => Real.exp (t*(if i ∈ S then (if b then (1:ℝ) else 0)-p i else 0)))]
  calc
    _ ≤ ∏ i, Real.exp (if i ∈ S then p i*t^2 else 0) := by
      apply Finset.prod_le_prod
      · intro i _
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr (hp i).2) (Real.exp_pos _).le)
          (mul_nonneg (hp i).1 (Real.exp_pos _).le)
      · intro i _
        by_cases hi : i ∈ S
        · simpa [hi] using bernoulli_centered_exp_le (hp i) ht
        · simp [hi]
    _ = _ := by
      rw [← Real.exp_sum]
      congr 1
      simp [Finset.sum_mul]

/-- Two-sided multiplicative Chernoff estimate, with an explicit constant 4.
It suffices for the simultaneous six-letter pair counts. -/
theorem centeredCount_chernoff {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (S : Finset I)
    {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 2) :
    (bernoulliProduct p hp).prob (fun w => ε*(∑ i ∈ S, p i) ≤ |centeredCount p S w|) ≤
      2*Real.exp (-ε^2*(∑ i ∈ S, p i)/4) := by
  classical
  let μ := bernoulliProduct p hp
  let m := ∑ i ∈ S, p i
  let t := ε/2
  have ht : 0 < t := half_pos hε
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  have htail (s : ℝ) (hs : |s| = t) :
      μ.prob (fun w => t*ε*m ≤ s*centeredCount p S w) ≤ Real.exp (-ε^2*m/4) := by
    have hh := μ.markov (fun w => Real.exp (s*centeredCount p S w))
      (fun _ => (Real.exp_pos _).le) (Real.exp_pos (t*ε*m))
    have hm := centeredCount_mgf p hp S (show |s| ≤ 1 by rw [hs]; exact ht1)
    have hsq : s^2 = t^2 := by rw [← sq_abs,hs]
    have he : μ.prob (fun w => t*ε*m ≤ s*centeredCount p S w) =
        μ.prob (fun w => Real.exp (t*ε*m) ≤ Real.exp (s*centeredCount p S w)) := by
      congr 1; funext w; exact propext Real.exp_le_exp.symm
    rw [he]
    apply hh.trans
    apply (div_le_div_of_nonneg_right hm (Real.exp_pos _).le).trans
    rw [← Real.exp_sub,hsq]
    apply le_of_eq
    congr 1
    dsimp [t,m]
    ring
  have hu := htail t (abs_of_pos ht)
  have hl := htail (-t) (by rw [abs_neg,abs_of_pos ht])
  have hh : μ.prob (fun w => ε*m ≤ |centeredCount p S w|) ≤
      μ.prob (fun w => t*ε*m ≤ t*centeredCount p S w ∨ t*ε*m ≤ -t*centeredCount p S w) := by
    apply μ.prob_mono
    intro w hw
    rcases le_abs.mp hw with h | h
    · left; nlinarith
    · right; nlinarith
  exact hh.trans ((μ.prob_or_le _ _).trans (by linarith))

end FiniteLaw
end HyperbolicObstruction
end
end

section

end
end

end OAI

end
end

section

@[expose] public section


namespace OAI

section
section


noncomputable section
open scoped BigOperators
open Filter Topology
namespace HyperbolicObstruction
namespace OrbitLimit
universe u v
variable {L Ω : ℕ → Type u} [∀ n, Fintype (L n)]
  [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]
  {X : ℕ → Type v} [∀ n, MetricSpace (X n)] {M : ℝ}
  (O : ∀ n, EnergyOrbit (L n) (X n) M)

/-- Actual orbit-coordinate arrays with a uniform bound from the minimizing
basepoints, before taking any product or limiting metric. -/
@[ext] structure Array where
  val : ∀ n, Ω n → X n
  bound : ∃ R : ℝ, 0 ≤ R ∧ ∀ n m, dist (O n).base (val n m) ≤ R

abbrev Product (n : ℕ) := MeanProduct.Space (Ω n) (fun _ => X n)
def origin (n : ℕ) : Product (Ω := Ω) (X := X) n :=
  MeanProduct.ofFn _ _ (fun _ => (O n).base)

variable (U : Ultrafilter ℕ)
def boundedSection (x : Array (Ω := Ω) O) : MetricLimit.Bounded U _ (origin (Ω := Ω) O) :=
  ⟨fun n => MeanProduct.ofFn _ _ (x.val n), by
    obtain ⟨R, hR, hx⟩ := x.bound
    exact ⟨R, fun n => MeanProduct.dist_le_of_forall _ _ hR (hx n)⟩⟩

abbrev Space := MetricLimit.Space (U := U) (X := Product (Ω := Ω) (X := X))
  (o := origin (Ω := Ω) O)
def point (x : Array (Ω := Ω) O) : Space (Ω := Ω) O U := MetricLimit.point (boundedSection O U x)

variable {O U}







end OrbitLimit
end HyperbolicObstruction

noncomputable section
open scoped BigOperators
open Filter Topology
namespace HyperbolicObstruction
namespace SamplingSequence
open OrbitLimit
universe u v w z
variable {F : Type u} [DecidableEq F] {Admissible : Finset F → Prop}
  {L Ω : ℕ → Type v} [∀ n, Fintype (L n)] [∀ n, Nonempty (L n)]
  [∀ n, DecidableEq (L n)] [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]
  {label : ∀ n, Ω n → F → L n} (S : SamplingSequence F Admissible L Ω label)
  {X : ℕ → Type w} [∀ n, MetricSpace (X n)] {M : ℝ}
  (O : ∀ n, EnergyOrbit (L n) (X n) M)
  {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
include S hU




end SamplingSequence
end HyperbolicObstruction
end
end
end

section

end
end

end OAI

end
end

section

@[expose] public section


namespace OAI

section
section


noncomputable section
open scoped BigOperators
open Filter Topology
namespace HyperbolicObstruction
namespace MasterGraph
open IncidenceTemplate OrbitLimit
universe u v w
variable {L Ω : ℕ → Type u} [∀ n, Fintype (L n)] [∀ n, Nonempty (L n)]
  [∀ n, DecidableEq (L n)] [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]
  {label : ∀ n, Ω n → Field → L n}
  {X : ℕ → Type v} [∀ n, MetricSpace (X n)] {M : ℝ}
  (O : ∀ n, EnergyOrbit (L n) (X n) M)
  {G : ℕ → Type w} [∀ n, Group (G n)]
  (A : ∀ n, G n →* (X n ≃ᵢ X n)) (letter : ∀ n, L n → G n)
  (hact : ∀ n i, A n (letter n i) = (O n).isom i)
  (g : ∀ n m, Potential (label n m) (letter n)) (hM : 0 ≤ M)

/-- The actual graph-valued orbit array, uniformly bounded using the fixed
finite route to each vertex. -/
def array (v : Vertex) : OrbitLimit.Array (Ω := Ω) O where
  val n m := A n ((g n m).val v) (O n).base
  bound := by
    refine ⟨(route v).length * M, mul_nonneg (by positivity) hM, fun n m => ?_⟩
    rw [(g n m).route v]
    exact Path.bound (A n) (O n).base _ _
      (fun i => by rw [hact]; exact (O n).bound i) _

variable (S : SamplingSequence Field Admissible L Ω label)
  {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
  (inv : ∀ n, L n ≃ L n) (hinv : ∀ n i, letter n (inv n i) = (letter n i)⁻¹)

abbrev limit (v : Vertex) : OrbitLimit.Space (Ω := Ω) O U :=
  OrbitLimit.point O U (array O A letter hact g hM v)





end MasterGraph
end HyperbolicObstruction
end
end

section

end
end

end OAI

end
end

section

@[expose] public section


namespace OAI

section
section


/-! Finite cyclic-link counting used at the literal fan apices.  No planarity,
normal-form, or diagram conclusions are postulated here. -/
noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace FanLink

inductive State
  | absent | triangle | other | dominant
  deriving DecidableEq

namespace State

def active : State → Bool
  | absent => false
  | _ => true

def d : State → ℕ
  | dominant => 1
  | _ => 0

def n : State → ℕ
  | other => 1
  | _ => 0

def f : State → ℕ
  | triangle => 1
  | _ => 0

def turn : State → ℕ
  | other | dominant => 1
  | _ => 0

def bit (b : Bool) : ℕ := if b then 1 else 0

def boundary (a b : State) : ℕ := if a.active = b.active then 0 else 1

lemma endpoint_bound (a b : State) (L : Bool)
    (h : ¬ (a = dominant ∧ b = dominant)) :
    d a + d b ≤ n a + n b + f a * bit L + f b * bit L +
      turn a * bit (!L) + turn b * bit (!L) + boundary a b := by
  cases a <;> cases b <;> cases L <;>
    simp_all [d,n,f,turn,bit,boundary,active]

lemma fan_partition (s : State) (L R : Bool)
    (h : s = triangle → L ≠ R) :
    f s * bit L + f s * bit R = f s := by
  cases s <;> cases L <;> cases R <;> simp_all [f,bit]

end State
open State

variable {V : Type*} [Fintype V]

def D (s : V → State) : ℕ := ∑ i, (s i).d
def N (s : V → State) : ℕ := ∑ i, (s i).n
def Q (s : V → State) : ℕ := ∑ i, (s i).f
def P (next : Equiv.Perm V) (s : V → State) (line : V → Bool) : ℕ :=
  ∑ i, (s i).turn * (bit (!(line i)) + bit (!(line (next i))))
def B (next : Equiv.Perm V) (s : V → State) : ℕ :=
  ∑ i, State.boundary (s i) (s (next i))

/-- Direct endpoint charging proves the dominant-turn bound. A selected
triangle has one line endpoint. A nonline endpoint of a top turn incurs its
exceptional loose-side payment. No two dominant turns share a radial side.
This works even before the five-step bound and allows any selection of steps. -/
theorem dominant_endpoint_bound (next : Equiv.Perm V) (s : V → State) (line : V → Bool)
    (hcancel : ∀ i, ¬ (s i = dominant ∧ s (next i) = dominant))
    (hbip : ∀ i, s i = triangle → line i ≠ line (next i)) :
    2 * D s ≤ 2 * N s + Q s + P next s line + B next s := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => endpoint_bound (s i) (s (next i)) (line (next i)) (hcancel i))
  have hfan : (∑ i, (s i).f * bit (line i)) +
      (∑ i, (s i).f * bit (line (next i))) = Q s := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => fan_partition _ _ _ (hbip i))
  have hpay : (∑ i, (s i).turn * bit (!(line i))) +
      (∑ i, (s i).turn * bit (!(line (next i)))) = P next s line := by
    simp only [P,Nat.mul_add,Finset.sum_add_distrib]
  simp only [Finset.sum_add_distrib] at h
  rw [Equiv.sum_comp next (fun i => (s i).d),
    Equiv.sum_comp next (fun i => (s i).n),
    Equiv.sum_comp next (fun i => (s i).f * bit (line i)),
    Equiv.sum_comp next (fun i => (s i).turn * bit (!(line i)))] at h
  dsimp [D,N,B] at *
  omega

/-- One connected cyclic order, including the one-element cycle. -/
def IsCyclic (next : Equiv.Perm V) : Prop :=
  ∀ i j, ∃ k : ℕ, (next ^ k) i = j

def enter (a b : Bool) : ℕ := if a = false ∧ b = true then 1 else 0
def leave (a b : Bool) : ℕ := if a = true ∧ b = false then 1 else 0

lemma transition_balance (a b : Bool) : bit a + enter a b = bit b + leave a b := by
  cases a <;> cases b <;> decide

lemma transition_split (a b : State) :
    boundary a b = enter a.active b.active + leave a.active b.active := by
  cases a <;> cases b <;> decide

lemma total_balance (next : Equiv.Perm V) (sel : V → Bool) :
    (∑ i, enter (sel i) (sel (next i))) = ∑ i, leave (sel i) (sel (next i)) := by
  have h := congrArg (fun f : V → ℕ => ∑ i, f i)
    (funext (fun i => transition_balance (sel i) (sel (next i))))
  simp only [Finset.sum_add_distrib] at h
  rw [Equiv.sum_comp next (fun i => bit (sel i))] at h
  omega

lemma boundary_eq_twice (next : Equiv.Perm V) (s : V → State) :
    B next s = 2 * ∑ i, leave (s i).active (s (next i)).active := by
  simp only [B,transition_split,Finset.sum_add_distrib,total_balance,two_mul]

lemma boundary_le_four (next : Equiv.Perm V) (s : V → State)
    (hcard : Fintype.card V ≤ 5) : B next s ≤ 4 := by
  have ha : (∑ i, leave (s i).active (s (next i)).active) ≤ ∑ i, bit (s i).active := by
    apply Finset.sum_le_sum
    intro i _
    cases h : (s i).active <;> cases h' : (s (next i)).active <;> decide
  have hb : (∑ i, enter (s i).active (s (next i)).active) ≤ ∑ i, bit (!(s i).active) := by
    apply Finset.sum_le_sum
    intro i _
    cases h : (s i).active <;> cases h' : (s (next i)).active <;> decide
  have hab : (∑ i, bit (s i).active) + (∑ i, bit (!(s i).active)) = Fintype.card V := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _ : V, 1 := Finset.sum_congr rfl (fun i _ => by cases (s i).active <;> decide)
      _ = _ := by simp
  rw [total_balance] at hb
  rw [boundary_eq_twice]
  omega

lemma selected_of_no_leave (next : Equiv.Perm V) (sel : V → Bool)
    (hz : (∑ i, leave (sel i) (sel (next i))) = 0) {i : V} (hi : sel i = true) :
    sel (next i) = true := by
  have hz' : leave (sel i) (sel (next i)) = 0 :=
    (Finset.sum_eq_zero_iff.mp hz) i (Finset.mem_univ _)
  cases h : sel (next i)
  · simp [leave,hi,h] at hz'
  · rfl

lemma partial_boundary (next : Equiv.Perm V) (hc : IsCyclic next) (s : V → State)
    (ha : ∃ i, (s i).active = true) (hb : ∃ j, (s j).active = false) :
    2 ≤ B next s := by
  rw [boundary_eq_twice]
  suffices 0 < ∑ i, leave (s i).active (s (next i)).active by omega
  by_contra! hz
  have hz' : (∑ i, leave (s i).active (s (next i)).active) = 0 := Nat.eq_zero_of_le_zero hz
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  obtain ⟨k,hk⟩ := hc i j
  have hi' : ∀ k : ℕ, (s ((next^k) i)).active = true := by
    intro k
    induction k with
    | zero => simpa using hi
    | succ k ih =>
      simpa [pow_succ',Equiv.Perm.mul_apply] using selected_of_no_leave next (fun i => (s i).active) hz' ih
  have := hi' k
  rw [hk,hj] at this
  cases this


lemma boundary_full (next : Equiv.Perm V) (s : V → State)
    (h : ∀ i, (s i).active = true) : B next s = 0 := by
  simp [B,boundary,h]

end FanLink
end HyperbolicObstruction
end
end

section

end
end

end OAI

end
end

section

@[expose] public section


namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction.FanLink
open State
variable {V : Type*} [Fintype V]

def T (s : V → State) : ℕ := ∑ i, (s i).turn

def allDominant : State → State
  | .other => .dominant
  | a => a

lemma turn_eq (a : State) : a.turn = a.d + a.n := by cases a <;> rfl
lemma T_eq (s : V → State) : T s = D s + N s := by
  simp only [T,turn_eq,Finset.sum_add_distrib,D,N]
lemma D_allDominant (s : V → State) : D (allDominant ∘ s) = T s := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.comp_apply]
  cases s i <;> rfl
lemma N_allDominant (s : V → State) : N (allDominant ∘ s) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  simp only [Function.comp_apply]
  cases s i <;> rfl
lemma Q_allDominant (s : V → State) : Q (allDominant ∘ s) = Q s := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.comp_apply]
  cases s i <;> rfl
lemma P_allDominant (next : Equiv.Perm V) (s : V → State) (line : V → Bool) :
    P next (allDominant ∘ s) line = P next s line := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.comp_apply]
  cases s i <;> rfl
lemma active_allDominant (a : State) : (allDominant a).active = a.active := by
  cases a <;> rfl

lemma two_turns_le (s : V → State) {i j : V} (hne : i ≠ j)
    (hi : (s i).turn = 1) (hj : (s j).turn = 1) : 2 ≤ T s := by
  classical
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (show ({i,j} : Finset V) ⊆ Finset.univ from Finset.subset_univ _)
    (fun i _ _ => Nat.zero_le ((s i).turn))
  simpa [T,hne,hi,hj] using h

/-- A full triangle-only normalized fan link has at least four steps. The
normality condition rules out immediate reversal of the same indexed triangle;
the fan's bipartition rules out odd circuits. -/
lemma triangle_only_four (next : Equiv.Perm V) (line : V → Bool) [Nonempty V]
    (hbip : ∀ i, line i ≠ line (next i))
    (hback : ∀ i, next (next i) ≠ i) : 4 ≤ Fintype.card V := by
  classical
  obtain ⟨i⟩ := ‹Nonempty V›
  have h01 : i ≠ next i := fun h => hbip i (congrArg line h)
  have h12 : next i ≠ next (next i) := fun h => hbip (next i) (congrArg line h)
  have h02 : i ≠ next (next i) := (hback i).symm
  have hcard : 3 ≤ Fintype.card V := by
    have h := Finset.card_le_card (show ({i,next i,next (next i)} : Finset V) ⊆ Finset.univ from
      Finset.subset_univ _)
    simpa [h01,h12,h02] using h
  have parity : 2 * (∑ i, bit (line i)) = Fintype.card V := by
    have hh : (∑ i, (bit (line i) + bit (line (next i)))) = ∑ _ : V, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro i _
      have hi := hbip i
      cases he : line i <;> cases he' : line (next i) <;> simp_all [bit]
    simp only [Finset.sum_add_distrib] at hh
    rw [Equiv.sum_comp next (fun i => bit (line i))] at hh
    simpa [two_mul] using hh
  omega

/-- The full-link inequality in the r-dominant case.
The assumptions are only the ordinary indexed-side normality and the fan's
bipartition, not a pre-assumed apex or isoperimetric inequality. -/
theorem full_instance_bound (next : Equiv.Perm V) (s : V → State) (line : V → Bool)
    [Nonempty V] (hfull : ∀ i, (s i).active = true)
    (hfix : ∀ i, next i ≠ i)
    (hbip : ∀ i, s i = triangle → line i ≠ line (next i))
    (hback : ∀ i, s i = triangle → s (next i) = triangle → next (next i) ≠ i) :
    (4 : ℝ) - 2 * T s ≤ (Q s : ℝ) + P next s line := by
  rcases Nat.lt_trichotomy (T s) 1 with ht | ht | ht
  · have ht0 : T s = 0 := by omega
    have htri : ∀ i, s i = triangle := by
      intro i
      have hi : (s i).turn = 0 := (Finset.sum_eq_zero_iff.mp ht0) i (Finset.mem_univ _)
      have ha := hfull i
      cases he : s i <;> simp_all [State.turn,State.active]
    have hh := triangle_only_four next line (fun i => hbip i (htri i))
      (fun i => hback i (htri i) (htri (next i)))
    have hq : Q s = Fintype.card V := by simp [Q,htri,State.f]
    rw [ht0,hq]
    have hq' : (4:ℝ) ≤ Fintype.card V := by exact_mod_cast hh
    have hp : (0:ℝ) ≤ P next s line := Nat.cast_nonneg _
    linarith
  · have hcancel : ∀ i, ¬ (allDominant (s i) = dominant ∧
        allDominant (s (next i)) = dominant) := by
      intro i ⟨hi,hj⟩
      have hai : (s i).turn = 1 := by cases he : s i <;> simp_all [allDominant,State.turn]
      have haj : (s (next i)).turn = 1 := by cases he : s (next i) <;> simp_all [allDominant,State.turn]
      have hh := two_turns_le s (hfix i).symm hai haj
      omega
    have hbip' : ∀ i, (allDominant ∘ s) i = triangle → line i ≠ line (next i) := by
      intro i hi
      apply hbip i
      cases he : s i <;> simp_all [allDominant]
    have hh := dominant_endpoint_bound next (allDominant ∘ s) line hcancel hbip'
    rw [D_allDominant,N_allDominant,Q_allDominant,P_allDominant,
      boundary_full next (allDominant ∘ s) (fun i => (active_allDominant _).trans (hfull i)),ht] at hh
    have hh' : (2:ℝ) ≤ (Q s:ℝ) + P next s line := by exact_mod_cast (by simpa using hh : 2 ≤ Q s + P next s line)
    rw [ht]
    norm_num
    exact hh'
  · have hh : (2:ℝ) ≤ (T s:ℝ) := by exact_mod_cast (show 2 ≤ T s by omega)
    have hq : (0:ℝ) ≤ Q s := Nat.cast_nonneg _
    have hp : (0:ℝ) ≤ P next s line := Nat.cast_nonneg _
    linarith

end HyperbolicObstruction.FanLink
end
end

section

end
end

end OAI

end
end

section

@[expose] public section


namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction.FanLink
open State

inductive Mark (F : Type*)
  | absent | triangle | top (f : F)
  deriving DecidableEq

namespace Mark
variable {F O : Type*}
def plain : Mark F → State
  | absent => .absent
  | triangle => .triangle
  | top _ => .dominant

def color [DecidableEq O] (occ : F → O) (a : O) : Mark F → State
  | absent => .absent
  | triangle => .triangle
  | top f => if occ f = a then .dominant else .other

lemma color_active [DecidableEq O] (occ : F → O) (a : O) (m : Mark F) :
    (m.color occ a).active = m.plain.active := by
  cases m with
  | absent => rfl
  | triangle => rfl
  | top f => by_cases h : occ f = a <;> simp [color,plain,State.active,h]
lemma color_f [DecidableEq O] (occ : F → O) (a : O) (m : Mark F) :
    (m.color occ a).f = m.plain.f := by
  cases m with
  | absent => rfl
  | triangle => rfl
  | top f => by_cases h : occ f = a <;> simp [color,plain,State.f,h]
lemma color_turn [DecidableEq O] (occ : F → O) (a : O) (m : Mark F) :
    (m.color occ a).turn = m.plain.turn := by
  cases m with
  | absent => rfl
  | triangle => rfl
  | top f => by_cases h : occ f = a <;> simp [color,plain,State.turn,h]
end Mark

/-- Combinatorial data at ONE fan occurrence in a fragment of a normalized
picture. `S` indexes all selected top faces whose occurrence has this fan slot,
including top faces that do not actually turn at this fan. The injectivity
condition is that a simple macro polygon turns at a fan at most once. -/
structure FanData (r S o : ℕ) where
  n : Fin r → ℕ
  next : (z : Fin r) → Equiv.Perm (Fin (n z))
  cyclic : ∀ z, IsCyclic (next z)
  mark : (z : Fin r) → Fin (n z) → Mark (Fin S)
  line : (z : Fin r) → Fin (n z) → Bool
  occurrence : Fin S → Fin o
  represented : ∀ z, ∃ i, mark z i ≠ .absent
  card_le : ∀ z, n z ≤ 5
  no_fixed : ∀ z i, next z i ≠ i
  bipartite : ∀ z i, mark z i = .triangle → line z i ≠ line z (next z i)
  no_backtrack : ∀ z i, mark z i = .triangle → mark z (next z i) = .triangle →
    next z (next z i) ≠ i
  no_same_side : ∀ z i f g, mark z i = .top f → mark z (next z i) = .top g →
    occurrence f ≠ occurrence g
  unique_turn : ∀ (p q : Σ z, Fin (n z)) f,
    mark p.1 p.2 = .top f → mark q.1 q.2 = .top f → p = q

namespace FanData
variable {r S o : ℕ} (L : FanData r S o)

def state (z : Fin r) := Mark.plain ∘ L.mark z
def colored (a : Fin o) (z : Fin r) := Mark.color L.occurrence a ∘ L.mark z

def triangles : ℕ := ∑ z, Q (L.state z)
def turns : ℕ := ∑ z, T (L.state z)
def payments : ℕ := ∑ z, P (L.next z) (L.state z) (L.line z)
def boundary : ℕ := ∑ z, B (L.next z) (L.state z)
def isPartial (z : Fin r) : Prop := ∃ i, L.mark z i = .absent
instance partialDecidable (z : Fin r) : Decidable (L.isPartial z) := inferInstanceAs (Decidable (∃ i, L.mark z i = .absent))
def partialCount : ℕ := ∑ z, if L.isPartial z then 1 else 0

def multiplicity (a : Fin o) : ℕ := Fintype.card {f : Fin S // L.occurrence f = a}
def maxMultiplicity : ℕ := Finset.univ.sup L.multiplicity
def weight : ℕ := max r L.maxMultiplicity

lemma count_le (R : Fin S → Prop) [DecidablePred R] :
    (∑ z, ∑ i, match L.mark z i with
      | .top f => if R f then (1:ℕ) else 0
      | _ => 0) ≤ Fintype.card {f : Fin S // R f} := by
  classical
  let Idx := {p : Σ z, Fin (L.n z) // ∃ f, L.mark p.1 p.2 = .top f ∧ R f}
  let g : Idx → {f : Fin S // R f} := fun p =>
    ⟨p.property.choose,p.property.choose_spec.2⟩
  have hg : Function.Injective g := by
    intro p q hpq
    apply Subtype.ext
    apply L.unique_turn p.val q.val p.property.choose p.property.choose_spec.1
    have hval := congrArg Subtype.val hpq
    change p.property.choose = q.property.choose at hval
    rw [hval]
    exact q.property.choose_spec.1
  have h := Fintype.card_le_of_injective g hg
  have hcard : Fintype.card Idx = (∑ z, ∑ i, match L.mark z i with
      | .top f => if R f then (1:ℕ) else 0
      | _ => 0) := by
    rw [show Fintype.card Idx = _ from Fintype.card_subtype _]
    have hh := Finset.sum_boole (R := ℕ)
      (fun p : Σ z, Fin (L.n z) => ∃ f, L.mark p.1 p.2 = .top f ∧ R f) Finset.univ
    simp only [Nat.cast_id] at hh
    rw [← hh,Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro i _
    cases L.mark z i <;> simp
  rwa [hcard] at h

lemma turns_le : L.turns ≤ S := by
  have h := L.count_le (fun _ => True)
  simp only [Fintype.card_subtype_true,Fintype.card_fin,ite_true] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro i _
  cases he : L.mark z i <;> simp [state,Mark.plain,State.turn,he]

lemma color_counts (a : Fin o) :
    (∑ z, D (L.colored a z)) + (∑ z, N (L.colored a z)) = L.turns := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  rw [← T_eq]
  apply Finset.sum_congr rfl
  intro i _
  exact Mark.color_turn _ _ _

lemma other_count_le (a : Fin o) : (∑ z, N (L.colored a z)) ≤ S - L.multiplicity a := by
  have h := L.count_le (fun f => L.occurrence f ≠ a)
  rw [Fintype.card_subtype_compl,Fintype.card_fin] at h
  convert h using 1
  · apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro i _
    cases he : L.mark z i with
    | absent => simp [colored,Mark.color,State.n,he]
    | triangle => simp [colored,Mark.color,State.n,he]
    | top f => by_cases hf : L.occurrence f = a <;> simp [colored,Mark.color,State.n,he,hf]
  · rfl

lemma multiplicity_le (a : Fin o) : L.multiplicity a ≤ S := by
  simpa [multiplicity] using (Fintype.card_le_of_injective
    (Subtype.val : {f : Fin S // L.occurrence f = a} → Fin S) Subtype.val_injective)

lemma color_Q (a : Fin o) (z : Fin r) : Q (L.colored a z) = Q (L.state z) := by
  apply Finset.sum_congr rfl
  intro i _
  exact Mark.color_f _ _ _
lemma color_P (a : Fin o) (z : Fin r) :
    P (L.next z) (L.colored a z) (L.line z) = P (L.next z) (L.state z) (L.line z) := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [colored,state,Function.comp_apply,Mark.color_turn]
lemma color_B (a : Fin o) (z : Fin r) :
    B (L.next z) (L.colored a z) = B (L.next z) (L.state z) := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [State.boundary,colored,state,Function.comp_apply,Mark.color_active]
  rfl

lemma state_full (z : Fin r) (h : ¬ L.isPartial z) : ∀ i, (L.state z i).active = true := by
  intro i
  have hi : L.mark z i ≠ .absent := fun hi => h ⟨i,hi⟩
  cases he : L.mark z i <;> simp_all [state,Mark.plain,State.active]

lemma boundary_le (z : Fin r) :
    B (L.next z) (L.state z) ≤ 4 * (if L.isPartial z then 1 else 0) := by
  split_ifs with hp
  · simpa using boundary_le_four (L.next z) (L.state z) (by simpa using L.card_le z)
  · rw [boundary_full _ _ (L.state_full z hp)]

lemma partial_le_boundary : 2 * L.partialCount ≤ L.boundary := by
  have h : ∀ z, 2 * (if L.isPartial z then 1 else 0) ≤ B (L.next z) (L.state z) := by
    intro z
    split_ifs with hp
    · obtain ⟨j,hj⟩ := hp
      obtain ⟨i,hi⟩ := L.represented z
      apply partial_boundary (L.next z) (L.cyclic z) (L.state z)
      · refine ⟨i,?_⟩
        cases he : L.mark z i <;> simp_all [state,Mark.plain,State.active]
      · exact ⟨j,by simp [state,hj,Mark.plain,State.active]⟩
    · simp
  simpa only [partialCount,boundary,Finset.mul_sum] using Finset.sum_le_sum (s := Finset.univ) (fun z _ => h z)

lemma one_instance_bound (z : Fin r) :
    (4:ℝ) - 2 * T (L.state z) ≤ (Q (L.state z):ℝ) + P (L.next z) (L.state z) (L.line z) +
      4 * (if L.isPartial z then 1 else 0) := by
  by_cases hp : L.isPartial z
  · simp only [hp,ite_true,mul_one]
    have ht : (0:ℝ) ≤ T (L.state z) := Nat.cast_nonneg _
    have hq : (0:ℝ) ≤ Q (L.state z) := Nat.cast_nonneg _
    have hp : (0:ℝ) ≤ P (L.next z) (L.state z) (L.line z) := Nat.cast_nonneg _
    linarith
  · simp only [hp,ite_false,mul_zero,add_zero]
    obtain ⟨i,_⟩ := L.represented z
    let : Nonempty (Fin (L.n z)) := ⟨i⟩
    apply full_instance_bound (L.next z) (L.state z) (L.line z) (L.state_full z hp) (L.no_fixed z)
    · intro i hi
      apply L.bipartite z i
      cases he : L.mark z i <;> simp_all [state,Mark.plain]
    · intro i hi hj
      apply L.no_backtrack z i
      · cases he : L.mark z i <;> simp_all [state,Mark.plain]
      · cases he : L.mark z (L.next z i) <;> simp_all [state,Mark.plain]

lemma r_case_bound :
    (4:ℝ) * r - 2 * L.turns ≤ (L.triangles:ℝ) + L.payments + 4 * L.partialCount := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun z _ => L.one_instance_bound z)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have hj : (∑ z : Fin r, if L.isPartial z then (1:ℝ) else 0) = (L.partialCount : ℝ) := by
    simp [partialCount]
  simp only [hj] at h
  simpa [turns,triangles,payments,Nat.cast_sum,mul_comm] using h

lemma dominant_bound (a : Fin o) :
    2 * (∑ z, D (L.colored a z)) ≤ 2 * (∑ z, N (L.colored a z)) +
      L.triangles + L.payments + 4 * L.partialCount := by
  have h : ∀ z, 2 * D (L.colored a z) ≤ 2 * N (L.colored a z) + Q (L.state z) +
      P (L.next z) (L.state z) (L.line z) + 4 * (if L.isPartial z then 1 else 0) := by
    intro z
    have hc : ∀ i, ¬ (L.colored a z i = dominant ∧ L.colored a z (L.next z i) = dominant) := by
      intro i ⟨hi,hj⟩
      obtain ⟨f,hf,hfa⟩ : ∃ f, L.mark z i = .top f ∧ L.occurrence f = a := by
        cases he : L.mark z i <;> simp_all [colored,Mark.color]
      obtain ⟨g,hg,hga⟩ : ∃ g, L.mark z (L.next z i) = .top g ∧ L.occurrence g = a := by
        cases he : L.mark z (L.next z i) <;> simp_all [colored,Mark.color]
      exact L.no_same_side z i f g hf hg (hfa.trans hga.symm)
    have hb : ∀ i, L.colored a z i = triangle → L.line z i ≠ L.line z (L.next z i) := by
      intro i hi
      apply L.bipartite z i
      cases he : L.mark z i with
      | absent => simp_all [colored,Mark.color]
      | triangle => rfl
      | top f => by_cases hf : L.occurrence f = a <;> simp_all [colored,Mark.color]
    have hh := dominant_endpoint_bound (L.next z) (L.colored a z) (L.line z) hc hb
    rw [L.color_Q a z,L.color_P a z,L.color_B a z] at hh
    exact hh.trans (Nat.add_le_add_left (L.boundary_le z) _)
  simpa only [triangles,payments,partialCount,Finset.sum_add_distrib,← Finset.mul_sum]
    using Finset.sum_le_sum (s := Finset.univ) (fun z _ => h z)

/-- Full source per-fan apex inequality, including omission of the fan by some
selected top faces and shared dominant occurrences. It follows from the actual
cyclic-link/side conditions and the simple-polygon injection above. -/
theorem apex_bound :
    (L.turns:ℝ) + 2 * ((L.weight:ℝ) - S) ≤
      ((L.triangles:ℝ) + L.payments) / 2 + 2 * L.partialCount := by
  by_cases hm : L.maxMultiplicity ≤ r
  · have hw : L.weight = r := max_eq_left hm
    rw [hw]
    have ht : (L.turns:ℝ) ≤ S := by exact_mod_cast L.turns_le
    have hh := L.r_case_bound
    linarith
  · have hm' : r < L.maxMultiplicity := lt_of_not_ge hm
    have ho : 0 < o := by
      by_contra! ho
      have ho' : o = 0 := Nat.eq_zero_of_le_zero ho
      subst o
      simp [maxMultiplicity] at hm'
    have hne : (Finset.univ : Finset (Fin o)).Nonempty := ⟨⟨0,ho⟩,Finset.mem_univ _⟩
    obtain ⟨a,_,ha⟩ := Finset.exists_mem_eq_sup Finset.univ hne L.multiplicity
    have hw : L.weight = L.multiplicity a := (max_eq_right (le_of_lt hm')).trans ha
    rw [hw]
    have hn := L.other_count_le a
    have hmS := L.multiplicity_le a
    have hn' : ((∑ z, N (L.colored a z)):ℝ) ≤ (S:ℝ) - L.multiplicity a := by
      have hh : (((∑ z, N (L.colored a z)) + L.multiplicity a : ℕ):ℝ) ≤ S := by
        exact_mod_cast (show (∑ z, N (L.colored a z)) + L.multiplicity a ≤ S by omega)
      push_cast at hh
      linarith
    have hc : ((∑ z, D (L.colored a z)):ℝ) + (∑ z, N (L.colored a z)) = L.turns := by
      exact_mod_cast L.color_counts a
    have hd : 2 * ((∑ z, D (L.colored a z)):ℝ) ≤ 2 * ((∑ z, N (L.colored a z)):ℝ) +
        L.triangles + L.payments + 4 * L.partialCount := by exact_mod_cast L.dominant_bound a
    push_cast at hn' hc hd ⊢
    linarith

lemma triangles_le : L.triangles ≤ 5 * L.weight := by
  have h : ∀ z, Q (L.state z) ≤ 5 := by
    intro z
    calc
      _ ≤ ∑ _ : Fin (L.n z), 1 := by
        apply Finset.sum_le_sum
        intro i _
        cases L.state z i <;> decide
      _ = L.n z := by simp
      _ ≤ 5 := L.card_le z
  have hh : L.triangles ≤ 5*r := by
    simpa [triangles,mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun z _ => h z)
  exact hh.trans (Nat.mul_le_mul_left 5 (le_max_left _ _))

end FanData
end HyperbolicObstruction.FanLink
end
end

section

end
end

end OAI

end
end

section

@[expose] public section


namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace Coincidence

variable {V C E : Type*} [Fintype V] [DecidableEq C]

/-- Coincidence rank on an actual subset of field positions. -/
def rankOn (c : V → C) (s : Finset V) : ℕ := s.card - (s.image c).card

/-- A maximum-weight representative of each nonempty unsigned class. -/
def maxRepresentative (c : V → C) (w : V → ℕ) (v : V) : V :=
  Classical.choose (Finset.exists_max_image (Finset.univ.filter (fun x => c x = c v)) w
    (by exact ⟨v,by simp⟩))

lemma maxRepresentative_mem (c : V → C) (w : V → ℕ) (v : V) :
    c (maxRepresentative c w v) = c v := by
  have h := (Classical.choose_spec (Finset.exists_max_image
    (Finset.univ.filter (fun x => c x = c v)) w (by exact ⟨v,by simp⟩))).1
  exact (Finset.mem_filter.mp h).2

lemma le_maxRepresentative (c : V → C) (w : V → ℕ) (v : V) :
    w v ≤ w (maxRepresentative c w v) := by
  exact (Classical.choose_spec (Finset.exists_max_image
    (Finset.univ.filter (fun x => c x = c v)) w (by exact ⟨v,by simp⟩))).2 v (by simp)

lemma maxRepresentative_eq (c : V → C) (w : V → ℕ) {u v : V} (h : c u = c v) :
    maxRepresentative c w u = maxRepresentative c w v := by
  unfold maxRepresentative
  congr 2
  ext x
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  rw [h]

lemma maxRepresentative_idem (c : V → C) (w : V → ℕ) (v : V) :
    maxRepresentative c w (maxRepresentative c w v) = maxRepresentative c w v :=
  maxRepresentative_eq c w (maxRepresentative_mem c w v)

variable [DecidableEq V]

/-- The representative/nonrepresentative partition computes rank at every
level. A maximal position remains selected whenever any class member does. -/
lemma rank_level (c : V → C) (w : V → ℕ) (j : ℕ) :
    rankOn c (Finset.univ.filter (fun v => j < w v)) =
      (Finset.univ.filter (fun v => j < w v ∧ v ≠ maxRepresentative c w v)).card := by
  let s : Finset V := Finset.univ.filter (fun v => j < w v)
  let t := s.filter (fun v => v = maxRepresentative c w v)
  have ht : s.image c = t.image c := by
    ext a
    constructor
    · intro ha
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ha
      refine Finset.mem_image.mpr ⟨maxRepresentative c w v,?_,maxRepresentative_mem c w v⟩
      simp only [t,Finset.mem_filter,s,Finset.mem_univ,true_and]
      exact ⟨lt_of_lt_of_le (Finset.mem_filter.mp hv).2 (le_maxRepresentative c w v),
        (maxRepresentative_idem c w v).symm⟩
    · intro ha
      obtain ⟨v,hv,hv'⟩ := Finset.mem_image.mp ha
      exact Finset.mem_image.mpr ⟨v,(Finset.mem_filter.mp hv).1,hv'⟩
  have hi : Set.InjOn c t := by
    intro u hu v hv hc
    rw [(Finset.mem_filter.mp hu).2,(Finset.mem_filter.mp hv).2]
    exact maxRepresentative_eq c w hc
  have hh := Finset.card_filter_add_card_filter_not
    (s := s) (p := fun v => v = maxRepresentative c w v)
  change s.card - (s.image c).card = _
  rw [ht,Finset.card_image_of_injOn hi]
  have hfilter : s.filter (fun v => ¬v = maxRepresentative c w v) =
      Finset.univ.filter (fun v => j < w v ∧ v ≠ maxRepresentative c w v) := by
    ext v
    simp [s]
  change t.card + _ = s.card at hh
  rw [hfilter] at hh
  omega

omit [Fintype V] [DecidableEq V] in
lemma layer_cake (s : Finset V) (w : V → ℕ) (K : ℕ) (hK : ∀ v ∈ s, w v ≤ K) :
    ∑ j ∈ Finset.range K, (s.filter (fun v => j < w v)).card = ∑ v ∈ s, w v := by
  simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v hv
  have hf : (Finset.range K).filter (fun j => j < w v) = Finset.range (w v) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_range]
    have hh := hK v hv
    omega
  rw [← Finset.sum_filter,hf]
  simp

/-- Exact integer layer-cake identity. -/
theorem sum_rank_levels (c : V → C) (w : V → ℕ) (K : ℕ) (hK : ∀ v, w v ≤ K) :
    ∑ j ∈ Finset.range K, rankOn c (Finset.univ.filter (fun v => j < w v)) =
      ∑ v ∈ Finset.univ.filter (fun v => v ≠ maxRepresentative c w v), w v := by
  simp_rw [rank_level]
  have he (j : ℕ) : Finset.univ.filter (fun v => j < w v ∧ v ≠ maxRepresentative c w v) =
      (Finset.univ.filter (fun v => v ≠ maxRepresentative c w v)).filter (fun v => j < w v) := by
    ext v
    simp [and_comm]
  simp_rw [he]
  exact layer_cake _ w K (fun v _ => hK v)

/-- Each letter contact is charged to an endpoint other than the class maximum.
This uses actual side capacities, not a forest assumption on the contact graph. -/
def contactCharge (c : V → C) (w : V → ℕ) (l r : E → V) (e : E) : V :=
  if l e = maxRepresentative c w (l e) then r e else l e

lemma contactCharge_endpoint (c : V → C) (w : V → ℕ) (l r : E → V) (e : E) :
    contactCharge c w l r e = l e ∨ contactCharge c w l r e = r e := by
  unfold contactCharge
  split_ifs <;> simp

lemma contactCharge_not_max (c : V → C) (w : V → ℕ) (l r : E → V)
    (hneq : ∀ e, l e ≠ r e) (hc : ∀ e, c (l e) = c (r e)) (e : E) :
    contactCharge c w l r e ≠ maxRepresentative c w (contactCharge c w l r e) := by
  unfold contactCharge
  split_ifs with h
  · intro h'
    apply hneq e
    exact h.trans ((maxRepresentative_eq c w (hc e)).trans h'.symm)
  · exact h

variable [Fintype E]

/-- The contact bound, valid for arbitrary cycles, multiple edges and repeats
of cell copies. Normality is precisely the inequality of the two field indices. -/
theorem contacts_le_weighted_rank (c : V → C) (w : V → ℕ) (l r : E → V)
    (hneq : ∀ e, l e ≠ r e) (hc : ∀ e, c (l e) = c (r e))
    (hcap : ∀ v, (Finset.univ.filter (fun e => l e = v ∨ r e = v)).card ≤ w v)
    (K : ℕ) (hK : ∀ v, w v ≤ K) :
    Fintype.card E ≤ ∑ j ∈ Finset.range K,
      rankOn c (Finset.univ.filter (fun v => j < w v)) := by
  rw [sum_rank_levels c w K hK]
  let f := contactCharge c w l r
  let s := Finset.univ.filter (fun v => v ≠ maxRepresentative c w v)
  have hf (e : E) : f e ∈ s := by
    simp only [s,Finset.mem_filter,Finset.mem_univ,true_and]
    exact contactCharge_not_max c w l r hneq hc e
  have hcard : Fintype.card E = ∑ v ∈ s, (Finset.univ.filter (fun e => f e = v)).card := by
    simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
    rw [Finset.sum_comm]
    simp [hf]
  rw [hcard]
  apply Finset.sum_le_sum
  intro v hv
  apply le_trans (Finset.card_le_card ?_) (hcap v)
  intro e he
  have hh := (Finset.mem_filter.mp he).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(contactCharge_endpoint c w l r e).imp
    (fun h => h.symm.trans hh) (fun h => h.symm.trans hh)⟩

end Coincidence
end HyperbolicObstruction
end
end

section

end
end

end OAI

end
end

section

@[expose] public section


namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction.PlanarRecursion
attribute [local instance] Classical.propDecidable
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite partition with a recorded set of removed separator vertices.
Edges between distinct labels must meet that set. This is only the recursive
combinatorial stage; no planar separator is supplied by this definition. -/
structure CutPartition (G : SimpleGraph V) (U : Finset V) (K : ℕ) where
  label : V → ℕ
  removed : Finset V
  removed_subset : removed ⊆ U
  small : ∀ i, (U.filter (fun x => label x = i)).card ≤ K
  edge_const : ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → x ∉ removed → y ∉ removed → label x = label y

namespace CutPartition
variable {G : SimpleGraph V} {U : Finset V} {K : ℕ}

def trivial (h : U.card ≤ K) : CutPartition G U K where
  label := fun _ => 0
  removed := ∅
  removed_subset := Finset.empty_subset _
  small := fun i => (Finset.card_le_card (Finset.filter_subset _ _)).trans h
  edge_const := by intros; rfl

end CutPartition

def region (U : Finset V) (t : V → Fin 3) (i : Fin 3) := U.filter (fun x => t x = i)

omit [Fintype V] [DecidableEq V] in
lemma mem_region {U : Finset V} {t : V → Fin 3} {i : Fin 3} {x : V} :
    x ∈ region U t i ↔ x ∈ U ∧ t x = i := Finset.mem_filter

def vertexNumber (x : V) : ℕ := (Fintype.equivFin V x).val

omit [DecidableEq V] in
lemma vertexNumber_injective : Function.Injective (vertexNumber (V := V)) :=
  fun _ _ h => (Fintype.equivFin V).injective (Fin.ext h)

def coloredLabel (t : V → Fin 3) (p q : V → ℕ) (x : V) : ℕ :=
  if t x = 0 then 3 * vertexNumber x else if t x = 1 then 3 * p x + 1 else 3 * q x + 2

omit [DecidableEq V] in
lemma coloredLabel_mod (t : V → Fin 3) (p q : V → ℕ) (x : V) :
    coloredLabel t p q x % 3 = (t x).val := by
  have hx := (t x).isLt
  have h0 : t x = 0 ↔ (t x).val = 0 := Fin.ext_iff
  have h1 : t x = 1 ↔ (t x).val = 1 := Fin.ext_iff
  simp only [coloredLabel]
  split_ifs <;> omega

omit [DecidableEq V] in
lemma coloredLabel_tag {t : V → Fin 3} {p q : V → ℕ} {x y : V}
    (h : coloredLabel t p q x = coloredLabel t p q y) : t x = t y := by
  apply Fin.ext
  rw [← coloredLabel_mod t p q x,← coloredLabel_mod t p q y,h]

omit [DecidableEq V] in
lemma coloredLabel_zero {t : V → Fin 3} {p q : V → ℕ} {x y : V}
    (hx : t x = 0) (h : coloredLabel t p q x = coloredLabel t p q y) : x = y := by
  have hy : t y = 0 := (coloredLabel_tag h).symm.trans hx
  simp only [coloredLabel,hx,hy,ite_true] at h
  exact vertexNumber_injective (by omega)

omit [DecidableEq V] in
lemma coloredLabel_one {t : V → Fin 3} {p q : V → ℕ} {x y : V}
    (hx : t x = 1) (h : coloredLabel t p q x = coloredLabel t p q y) : p x = p y := by
  have hy : t y = 1 := (coloredLabel_tag h).symm.trans hx
  norm_num [coloredLabel,hx,hy] at h
  omega

omit [DecidableEq V] in
lemma coloredLabel_two {t : V → Fin 3} {p q : V → ℕ} {x y : V}
    (hx : t x = 2) (h : coloredLabel t p q x = coloredLabel t p q y) : q x = q y := by
  have hy : t y = 2 := (coloredLabel_tag h).symm.trans hx
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [coloredLabel,hx,hy,h20,h21,ite_false] at h
  omega

omit [Fintype V] [DecidableEq V] in
/-- The three literal regions partition the carrier. -/
lemma region_card (U : Finset V) (t : V → Fin 3) :
    (region U t 0).card + (region U t 1).card + (region U t 2).card = U.card := by
  have h := Finset.sum_card_fiberwise_eq_card_filter U (Finset.univ : Finset (Fin 3)) t
  simp only [Finset.mem_univ,Finset.filter_true] at h
  simpa only [Fin.sum_univ_three,region] using h

lemma tag_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

namespace CutPartition
variable {G : SimpleGraph V} {U : Finset V} {K : ℕ} (t : V → Fin 3)
variable (P : CutPartition G (region U t 1) K) (Q : CutPartition G (region U t 2) K)

omit [DecidableEq V] in
lemma merge_small (hK : 0 < K) (i : ℕ) :
    (U.filter (fun x => coloredLabel t P.label Q.label x = i)).card ≤ K := by
  let F := U.filter (fun x => coloredLabel t P.label Q.label x = i)
  by_cases hF : F.Nonempty
  · obtain ⟨x,hxF⟩ := hF
    obtain ⟨hxU,hxi⟩ := Finset.mem_filter.mp hxF
    rcases tag_cases (t x) with hx | hx | hx
    · have hsub : F ⊆ {x} := by
        intro y hy
        obtain ⟨hyU,hyi⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_singleton.mpr (coloredLabel_zero hx (hxi.trans hyi.symm)).symm
      exact (Finset.card_le_card hsub).trans (by simpa only [Finset.card_singleton] using (show 1 ≤ K by omega))
    · apply (Finset.card_le_card (show F ⊆ (region U t 1).filter (fun y => P.label y = P.label x) from ?_)).trans (P.small _)
      intro y hy
      obtain ⟨hyU,hyi⟩ := Finset.mem_filter.mp hy
      have hxy := hxi.trans hyi.symm
      exact Finset.mem_filter.mpr ⟨mem_region.mpr ⟨hyU,(coloredLabel_tag hxy).symm.trans hx⟩,
        (coloredLabel_one hx hxy).symm⟩
    · apply (Finset.card_le_card (show F ⊆ (region U t 2).filter (fun y => Q.label y = Q.label x) from ?_)).trans (Q.small _)
      intro y hy
      obtain ⟨hyU,hyi⟩ := Finset.mem_filter.mp hy
      have hxy := hxi.trans hyi.symm
      exact Finset.mem_filter.mpr ⟨mem_region.mpr ⟨hyU,(coloredLabel_tag hxy).symm.trans hx⟩,
        (coloredLabel_two hx hxy).symm⟩
  · have he := Finset.not_nonempty_iff_eq_empty.mp hF
    change F.card ≤ K
    rw [he,Finset.card_empty]
    exact Nat.zero_le _

/-- One literal recursive step: every separator vertex becomes a singleton,
while the two nonadjacent sides retain their recursively constructed parts. -/
def merge (hK : 0 < K)
    (hsep : ∀ x ∈ region U t 1, ∀ y ∈ region U t 2, ¬ G.Adj x y) :
    CutPartition G U K where
  label := coloredLabel t P.label Q.label
  removed := region U t 0 ∪ P.removed ∪ Q.removed
  removed_subset := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_union.mp hx with hx | hx
      · exact (mem_region.mp hx).1
      · exact (mem_region.mp (P.removed_subset hx)).1
    · exact (mem_region.mp (Q.removed_subset hx)).1
  small := merge_small t P Q hK
  edge_const := by
    intro x hxU y hyU hxy hxR hyR
    have hxr : x ∉ region U t 0 ∧ x ∉ P.removed ∧ x ∉ Q.removed := by
      simpa only [Finset.mem_union,not_or,and_assoc] using hxR
    have hyr : y ∉ region U t 0 ∧ y ∉ P.removed ∧ y ∉ Q.removed := by
      simpa only [Finset.mem_union,not_or,and_assoc] using hyR
    have hx0 : t x ≠ 0 := fun h => hxr.1 (mem_region.mpr ⟨hxU,h⟩)
    have hy0 : t y ≠ 0 := fun h => hyr.1 (mem_region.mpr ⟨hyU,h⟩)
    rcases (tag_cases (t x)).resolve_left hx0 with hx | hx
    <;> rcases (tag_cases (t y)).resolve_left hy0 with hy | hy
    · have h := P.edge_const x (mem_region.mpr ⟨hxU,hx⟩) y (mem_region.mpr ⟨hyU,hy⟩) hxy hxr.2.1 hyr.2.1
      simp [coloredLabel,hx,hy,h]
    · exact (hsep x (mem_region.mpr ⟨hxU,hx⟩) y (mem_region.mpr ⟨hyU,hy⟩) hxy).elim
    · exact (hsep y (mem_region.mpr ⟨hyU,hy⟩) x (mem_region.mpr ⟨hxU,hx⟩) hxy.symm).elim
    · have h := Q.edge_const x (mem_region.mpr ⟨hxU,hx⟩) y (mem_region.mpr ⟨hyU,hy⟩) hxy hxr.2.2 hyr.2.2
      have h20 : (2 : Fin 3) ≠ 0 := by decide
      have h21 : (2 : Fin 3) ≠ 1 := by decide
      simp only [coloredLabel,hx,hy,h20,h21,ite_false,h]

lemma merge_removed_card (hK : 0 < K)
    (hsep : ∀ x ∈ region U t 1, ∀ y ∈ region U t 2, ¬ G.Adj x y) :
    (merge t P Q hK hsep).removed.card ≤
      (region U t 0).card + P.removed.card + Q.removed.card := by
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)

end CutPartition
end HyperbolicObstruction.PlanarRecursion
end
end

section

end
end

end OAI

end
end

section

@[expose] public section


namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion

/-- A charging potential for the recursive separator construction. The
constant is deliberately inessential: only existence of K is required. -/
def budget (c K n : ℝ) : ℝ := 16 * c * n / Real.sqrt K - 8 * c * Real.sqrt n

lemma budget_nonneg {c K n : ℝ} (hc : 0 ≤ c) (hK : 0 < K)
    (hn : 0 ≤ n) (hlow : K ≤ 4 * n) : 0 ≤ budget c K n := by
  have hk := Real.sqrt_pos.2 hK
  have hx := Real.sqrt_nonneg n
  have hks := Real.sq_sqrt hK.le
  have hxs := Real.sq_sqrt hn
  have hbound : Real.sqrt K ≤ 2 * Real.sqrt n := by nlinarith
  have hprod : Real.sqrt n * Real.sqrt K ≤ 2 * n := by
    nlinarith [mul_nonneg (Real.sqrt_nonneg n) (sub_nonneg.mpr hbound)]
  have hmul := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 8*c by positivity)
  unfold budget
  apply sub_nonneg.mpr
  apply (le_div_iff₀ hk).mpr
  nlinarith

lemma sqrt_split_gain {n s a b : ℝ} (hn : 0 ≤ n) (ha : n/4 ≤ a) (hb : n/4 ≤ b)
    (hs : s ≤ n/12) (hsum : s+a+b=n) :
    (9/8 : ℝ) * Real.sqrt n ≤ Real.sqrt a + Real.sqrt b := by
  have ha0 : 0 ≤ a := le_trans (by positivity) ha
  have hb0 : 0 ≤ b := le_trans (by positivity) hb
  have hx := Real.sqrt_nonneg a
  have hy := Real.sqrt_nonneg b
  have hz := Real.sqrt_nonneg n
  have hxs := Real.sq_sqrt ha0
  have hys := Real.sq_sqrt hb0
  have hzs := Real.sq_sqrt hn
  have hzx : Real.sqrt n / 2 ≤ Real.sqrt a := by nlinarith
  have hzy : Real.sqrt n / 2 ≤ Real.sqrt b := by nlinarith
  have hp := mul_le_mul hzx hzy (by positivity : 0 ≤ Real.sqrt n / 2) hx
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith

lemma split_numeric {c K n s a b : ℝ} (hc : 0 ≤ c) (hn : 0 ≤ n)
    (hK : 144*c^2 ≤ K) (hKn : K ≤ n) (hsep : s ≤ c * Real.sqrt n)
    (hsum : s+a+b=n) (ha : 3*a ≤ 2*n) (hb : 3*b ≤ 2*n) :
    s ≤ n/12 ∧ n/4 ≤ a ∧ n/4 ≤ b := by
  have hz := Real.sqrt_nonneg n
  have hzs := Real.sq_sqrt hn
  have hzc : 12*c ≤ Real.sqrt n := by
    apply (mul_self_le_mul_self_iff (mul_nonneg (by norm_num) hc) hz).mpr
    nlinarith
  have hs : s ≤ n/12 := by
    nlinarith [mul_nonneg (Real.sqrt_nonneg n) (sub_nonneg.mpr hzc)]
  exact ⟨hs,by linarith,by linarith⟩

lemma budget_step {c K n s a b : ℝ} (hc : 0 ≤ c) (hK : 0 < K) (hn : 0 ≤ n)
    (hs0 : 0 ≤ s) (ha : n/4 ≤ a) (hb : n/4 ≤ b)
    (hs : s ≤ n/12) (hsep : s ≤ c * Real.sqrt n) (hsum : s+a+b=n) :
    s + budget c K a + budget c K b ≤ budget c K n := by
  have hg := sqrt_split_gain hn ha hb hs hsum
  have hp : s ≤ 8*c*(Real.sqrt a+Real.sqrt b-Real.sqrt n) := by
    have hh := mul_le_mul_of_nonneg_left hg (show 0 ≤ 8*c by positivity)
    nlinarith
  have hnon : 0 ≤ 16*c*s/Real.sqrt K := by positivity
  have hid : s + budget c K a + budget c K b = budget c K n +
      (s-8*c*(Real.sqrt a+Real.sqrt b-Real.sqrt n)-16*c*s/Real.sqrt K) := by
    unfold budget
    rw [← hsum]
    ring
  rw [hid]
  linarith

end HyperbolicObstruction.PlanarRecursion
end
end

section

end
end

end OAI

end
end

section

@[expose] public section


namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
attribute [local instance] Classical.propDecidable
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Balanced vertex separators of size at most the square-root bound. -/
def HasBalancedSeparators (G : SimpleGraph V) (c : ℝ) : Prop :=
  ∀ U : Finset V, ∃ t : V → Fin 3,
    ((region U t 0).card : ℝ) ≤ c * Real.sqrt U.card ∧
    3 * (region U t 1).card ≤ 2 * U.card ∧
    3 * (region U t 2).card ≤ 2 * U.card ∧
    ∀ x ∈ region U t 1, ∀ y ∈ region U t 2, ¬G.Adj x y

/-- Recursive charging for finite parts and removed vertices using balanced
separators and a finite cutoff. -/
theorem partition_of_balanced_separators {G : SimpleGraph V} {c : ℝ} (hc : 0 ≤ c)
    (hsep : HasBalancedSeparators G c) (K : ℕ) (hK : 0 < K)
    (hcap : 144*c^2 ≤ (K : ℝ)) (U : Finset V) :
    ∃ P : CutPartition G U K, (P.removed.card : ℝ) ≤ 16*c*U.card/Real.sqrt K := by
  have strong : ∀ n : ℕ, ∀ W : Finset V, W.card = n → (K : ℝ) ≤ 4*(n : ℝ) →
      ∃ P : CutPartition G W K, (P.removed.card : ℝ) ≤ budget c K n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro W hW hlow
      subst n
      by_cases hsmall : W.card ≤ K
      · refine ⟨CutPartition.trivial hsmall,?_⟩
        simpa only [CutPartition.trivial,Finset.card_empty,Nat.cast_zero] using
          (budget_nonneg hc (by exact_mod_cast hK) (by positivity) hlow)
      · have hlarge : K < W.card := Nat.lt_of_not_ge hsmall
        obtain ⟨t,hs,ha,hb,hnoedge⟩ := hsep W
        have hsum : ((region W t 0).card : ℝ) + (region W t 1).card +
            (region W t 2).card = W.card := by exact_mod_cast region_card W t
        have hnum := split_numeric hc (show 0 ≤ (W.card : ℝ) by positivity) hcap
          (show (K : ℝ) ≤ W.card by exact_mod_cast hlarge.le) hs hsum
          (show (3 : ℝ)*(region W t 1).card ≤ 2*W.card by exact_mod_cast ha)
          (show (3 : ℝ)*(region W t 2).card ≤ 2*W.card by exact_mod_cast hb)
        have ha_lt : (region W t 1).card < W.card := by omega
        have hb_lt : (region W t 2).card < W.card := by omega
        have hKr : (K : ℝ) ≤ W.card := by exact_mod_cast hlarge.le
        have ha_low : (K : ℝ) ≤ 4*((region W t 1).card : ℝ) := by linarith [hnum.2.1]
        have hb_low : (K : ℝ) ≤ 4*((region W t 2).card : ℝ) := by linarith [hnum.2.2]
        obtain ⟨P,hP⟩ := ih _ ha_lt (region W t 1) rfl ha_low
        obtain ⟨Q,hQ⟩ := ih _ hb_lt (region W t 2) rfl hb_low
        refine ⟨P.merge t Q hK hnoedge,?_⟩
        have hcount : ((P.merge t Q hK hnoedge).removed.card : ℝ) ≤
            (region W t 0).card + (P.removed.card : ℝ) + Q.removed.card := by
          exact_mod_cast CutPartition.merge_removed_card t P Q hK hnoedge
        have hstep := budget_step hc (show (0 : ℝ) < K by exact_mod_cast hK)
          (show 0 ≤ (W.card : ℝ) by positivity)
          (show 0 ≤ ((region W t 0).card : ℝ) by positivity)
          hnum.2.1 hnum.2.2 hnum.1 hs hsum
        linarith
  by_cases hsmall : U.card ≤ K
  · refine ⟨CutPartition.trivial hsmall,?_⟩
    simp only [CutPartition.trivial,Finset.card_empty,Nat.cast_zero]
    positivity
  · have hlarge : K < U.card := Nat.lt_of_not_ge hsmall
    have hlow : (K : ℝ) ≤ 4*(U.card : ℝ) := by
      have hh : (K : ℝ) ≤ U.card := by exact_mod_cast hlarge.le
      linarith [show 0 ≤ (U.card : ℝ) by positivity]
    obtain ⟨P,hP⟩ := strong U.card U rfl hlow
    refine ⟨P,hP.trans ?_⟩
    unfold budget
    exact sub_le_self _ (by positivity)

end HyperbolicObstruction.PlanarRecursion
end
end

section

end
end

end OAI

end
end

section

@[expose] public section


namespace OAI

section
section


noncomputable section
universe vertexUniverse
namespace HyperbolicObstruction.PlanarRecursion

lemma exists_separator_cutoff (c d eta : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) (heta : 0 < eta) :
    ∃ K : ℕ, 0 < K ∧ 144*c^2 ≤ (K : ℝ) ∧ d*(16*c/Real.sqrt K) ≤ eta := by
  let r := 16*c*d/eta
  obtain ⟨K,hK⟩ := exists_nat_gt (max (144*c^2) (max 1 (r^2)))
  have hcap : 144*c^2 ≤ (K : ℝ) := le_trans (le_max_left _ _) hK.le
  have hpos : (1 : ℝ) < K := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hK
  have hk : 0 < K := by exact_mod_cast (lt_trans (by norm_num : (0 : ℝ) < 1) hpos)
  have hsq : r^2 ≤ (K : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hK.le
  have hroot : r ≤ Real.sqrt K := by
    exact (Real.le_sqrt (by dsimp [r]; positivity) (by positivity)).mpr hsq
  have hh := mul_le_mul_of_nonneg_right hroot heta.le
  have hid : r*eta = 16*c*d := by dsimp only [r]; field_simp
  rw [hid] at hh
  refine ⟨K,hk,hcap,?_⟩
  calc
    d*(16*c/Real.sqrt K) = (16*c*d)/Real.sqrt K := by ring
    _ ≤ eta := (div_le_iff₀ (Real.sqrt_pos.2 (by exact_mod_cast hk))).mpr (by nlinarith)

/-- Uniform recursive partition theorem from balanced separators. The cutoff is
chosen before the finite vertex type, graph, and all recursive subproblems. -/
theorem uniform_bounded_partition (c d eta : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) (heta : 0 < eta) :
    ∃ K : ℕ, 0 < K ∧ ∀ (V : Type vertexUniverse) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      HasBalancedSeparators G c → ∀ U : Finset V,
      ∃ P : CutPartition G U K, d*(P.removed.card : ℝ) ≤ eta*U.card := by
  obtain ⟨K,hK,hcap,hcoef⟩ := exists_separator_cutoff c d eta hc hd heta
  refine ⟨K,hK,?_⟩
  intro V _ _ G hsep U
  obtain ⟨P,hP⟩ := partition_of_balanced_separators hc hsep K hK hcap U
  refine ⟨P,?_⟩
  calc
    d*(P.removed.card : ℝ) ≤ d*(16*c*U.card/Real.sqrt K) := mul_le_mul_of_nonneg_left hP hd
    _ = (d*(16*c/Real.sqrt K))*U.card := by ring
    _ ≤ eta*U.card := mul_le_mul_of_nonneg_right hcoef (by positivity)

end HyperbolicObstruction.PlanarRecursion
end
end

section

end
end

end OAI

end
end

section

@[expose] public section


namespace OAI

universe u

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
open Finset
attribute [local instance] Classical.propDecidable
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace CutPartition
variable {G : SimpleGraph V} {U : Finset V} {K : ℕ} (P : CutPartition G U K)

abbrev Label := ↑(Finset.univ.image P.label)
def finiteLabel (v : V) : P.Label :=
  ⟨P.label v,Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩⟩

omit [DecidableEq V] in
lemma finiteLabel_small (i : P.Label) :
    (U.filter (fun x => P.finiteLabel x = i)).card ≤ K := by
  have he : U.filter (fun x => P.finiteLabel x = i) = U.filter (fun x => P.label x = i.val) := by
    ext x
    simp only [Finset.mem_filter]
    exact and_congr_right (fun _ => Subtype.ext_iff)
  rw [he]
  exact P.small _

end CutPartition
end HyperbolicObstruction.PlanarRecursion

namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm PlanarRecursion
attribute [local instance] Classical.propDecidable

/-- Full uniform partition-to-multigraph-cut bridge. The required planar
separator producer remains EXPLICIT in the hypothesis; this theorem proves
all its downstream recursion, finite labeling and parallel-edge accounting.
The cutoff is chosen before the graph, its dart type, and its active carrier. -/
theorem uniform_relative_cut_partition (c : ℝ) (d : ℕ) (eta : ℝ)
    (hc : 0 ≤ c) (heta : 0 < eta) :
    ∃ K : ℕ, 0 < K ∧ ∀ (D : Type u) [Fintype D] [DecidableEq D] (M : PictureMap D),
      HasBalancedSeparators M.underlyingGraph c → ∀ U : Finset M.GraphVertex,
      (∀ v ∈ U, Nat.card {x : D // M.vertexClass x = v} ≤ d) →
      ∃ (I : Type) (_ : Fintype I) (part : M.GraphVertex → I),
        (∀ i, (U.filter (fun x => part x = i)).card ≤ K) ∧
        (Fintype.card (RelativeCutContact M (fun x => M.vertexClass x ∈ U)
          (part ∘ M.vertexClass)) : ℝ) ≤ eta * U.card := by
  obtain ⟨K,hK,huniform⟩ := uniform_bounded_partition c d eta hc (by positivity) heta
  refine ⟨K,hK,?_⟩
  intro D _ _ M hsep U hdegree
  classical
  obtain ⟨P,hP⟩ := huniform M.GraphVertex M.underlyingGraph hsep U
  refine ⟨P.Label,inferInstance,P.finiteLabel,?_,?_⟩
  · intro i
    convert P.finiteLabel_small i using 1
    congr 1
    ext x
    simp only [Finset.mem_filter]
  ·
    have hcut := M.relative_cuts_le_separator (fun x => M.vertexClass x ∈ U)
      P.finiteLabel P.removed d (fun v hv => hdegree v (P.removed_subset hv)) ?_
    · have hcR : (Fintype.card (RelativeCutContact M (fun x => M.vertexClass x ∈ U)
          (P.finiteLabel ∘ M.vertexClass)) : ℝ) ≤ d * (P.removed.card : ℝ) := by
        exact_mod_cast hcut
      exact hcR.trans hP
    · intro x hx he hne
      by_contra h
      push Not at h
      have hlabels := P.edge_const (M.vertexClass x) hx (M.vertexClass (M.edge x)) he
        (show M.underlyingGraph.Adj (M.vertexClass x) (M.vertexClass (M.edge x)) from
          ⟨fun hh => hne (congrArg P.finiteLabel hh),x,rfl,rfl⟩) h.1 h.2
      exact hne (Subtype.ext hlabels)

end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI

end
end

section

@[expose] public section


namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
attribute [local instance] Classical.propDecidable
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Group blocks of size at most half into two groups of size at most two
thirds. The total may be less than n because removed vertices are absent. -/
theorem balanced_grouping (w : I → ℕ) (n : ℕ) (htotal : ∑ i, w i ≤ n)
    (hblock : ∀ i, 2*w i ≤ n) :
    ∃ A : Finset I, 3*(∑ i ∈ A, w i) ≤ 2*n ∧ 3*(∑ i ∈ Aᶜ, w i) ≤ 2*n := by
  classical
  by_cases hsmall : 3*(∑ i, w i) ≤ 2*n
  · exact ⟨∅,by simp,by simpa using hsmall⟩
  by_cases hlarge : ∃ i, n ≤ 3*w i
  · obtain ⟨i,hi⟩ := hlarge
    refine ⟨{i},?_,?_⟩
    · simp only [Finset.sum_singleton]
      have hh := hblock i
      omega
    · have hs := Finset.sum_add_sum_compl ({i} : Finset I) w
      simp only [Finset.sum_singleton] at hs
      omega
  push Not at hlarge
  let P := (Finset.univ : Finset I).powerset.filter (fun A => n ≤ 3*(∑ i ∈ A, w i))
  have hP : P.Nonempty := ⟨Finset.univ,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),by omega⟩⟩
  obtain ⟨A,hAP,hmin⟩ := Finset.exists_min_image P Finset.card hP
  have hAn := (Finset.mem_filter.mp hAP).2
  have hAne : A.Nonempty := by
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    simp only [he,Finset.sum_empty,mul_zero] at hAn
    omega
  obtain ⟨a,ha⟩ := hAne
  have hremove : 3*(∑ i ∈ A.erase a, w i) < n := by
    by_contra h
    have hm := hmin (A.erase a) (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),by omega⟩)
    have hcard := Finset.card_erase_lt_of_mem ha
    omega
  have hs : w a + ∑ i ∈ A.erase a, w i = ∑ i ∈ A, w i := Finset.add_sum_erase A w ha
  have ha' := hlarge a
  have hcompl := Finset.sum_add_sum_compl A w
  exact ⟨A,by omega,by omega⟩

end HyperbolicObstruction.PlanarRecursion
end
end

section

end
end

end OAI

end
end

section

@[expose] public section


namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
open SimpleGraph
attribute [local instance] Classical.propDecidable
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Convert the connected-remainder formulation into the literal three
regions required by the recursive partition theorem. -/
theorem label_of_component_separator (G : SimpleGraph V) (U S : Finset V)
    (hSU : S ⊆ U)
    (hsep : ∀ W : Finset V, W ⊆ U → Disjoint W S →
      (G.induce (W : Set V)).Preconnected → 2*W.card ≤ U.card) :
    ∃ t : V → Fin 3, region U t 0 = S ∧
      3*(region U t 1).card ≤ 2*U.card ∧
      3*(region U t 2).card ≤ 2*U.card ∧
      ∀ x ∈ region U t 1, ∀ y ∈ region U t 2, ¬G.Adj x y := by
  classical
  let R := U \ S
  let H := G.induce (R : Set V)
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let color : V → Option H.ConnectedComponent := fun v =>
    if hv : v ∈ R then some (H.connectedComponentMk ⟨v,hv⟩) else none
  have hcolor (v : V) (hv : v ∈ R) : color v = some (H.connectedComponentMk ⟨v,hv⟩) :=
    dif_pos hv
  let fiber := fun i => R.filter (fun v => color v = i)
  have htotal : ∑ i, (fiber i).card ≤ U.card := by
    have he := Finset.sum_card_fiberwise_eq_card_filter R
      (Finset.univ : Finset (Option H.ConnectedComponent)) color
    simp only [Finset.mem_univ,Finset.filter_true] at he
    exact he.le.trans (Finset.card_le_card Finset.sdiff_subset)
  have hblock : ∀ i, 2*(fiber i).card ≤ U.card := by
    intro i
    have hsub : fiber i ⊆ U := (Finset.filter_subset _ _).trans Finset.sdiff_subset
    have hdisj : Disjoint (fiber i) S := by
      apply Finset.disjoint_left.mpr
      intro v hv hvs
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2 hvs
    cases i with
    | none =>
      have he : fiber none = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro v hv
        have hvR := (Finset.mem_filter.mp hv).1
        have hn := (Finset.mem_filter.mp hv).2
        rw [hcolor v hvR] at hn
        cases hn
      simp [he]
    | some c =>
      apply hsep _ hsub hdisj
      let g : c.toSimpleGraph →g G.induce (fiber (some c) : Set V) := {
        toFun := fun v => ⟨v.val.val,Finset.mem_filter.mpr ⟨v.val.property,by
          rw [hcolor _ v.val.property]
          exact congrArg some v.property⟩⟩
        map_rel' := fun h => h }
      apply c.connected_toSimpleGraph.preconnected.map g
      intro v
      have hvR := (Finset.mem_filter.mp v.property).1
      have hvC := (Finset.mem_filter.mp v.property).2
      rw [hcolor v.val hvR] at hvC
      exact ⟨⟨⟨v.val,hvR⟩,Option.some.inj hvC⟩,Subtype.ext rfl⟩
  obtain ⟨A,hA,hAc⟩ := balanced_grouping (fun i => (fiber i).card) U.card htotal hblock
  let t : V → Fin 3 := fun v => if v ∈ S then 0 else if color v ∈ A then 1 else 2
  have hzero : region U t 0 = S := by
    ext v
    simp only [mem_region,t]
    by_cases hs : v ∈ S
    · simp [hs,hSU hs]
    · by_cases hc : color v ∈ A <;> simp [hs,hc]
  have hone : region U t 1 = R.filter (fun v => color v ∈ A) := by
    ext v
    simp only [mem_region,Finset.mem_filter,Finset.mem_sdiff,t,R]
    by_cases hs : v ∈ S <;> by_cases hc : color v ∈ A <;> simp [hs,hc]
  have htwo : region U t 2 = R.filter (fun v => color v ∈ Aᶜ) := by
    ext v
    simp only [mem_region,Finset.mem_filter,Finset.mem_sdiff,t,R,Finset.mem_compl]
    by_cases hs : v ∈ S <;> by_cases hc : color v ∈ A <;> simp [hs,hc]
  have hcardA := Finset.sum_card_fiberwise_eq_card_filter R A color
  have hcardAc := Finset.sum_card_fiberwise_eq_card_filter R Aᶜ color
  refine ⟨t,hzero,?_,?_,?_⟩
  · rw [hone,← hcardA]
    exact hA
  · rw [htwo,← hcardAc]
    exact hAc
  · intro x hx y hy hadj
    rw [hone] at hx
    rw [htwo] at hy
    obtain ⟨hxR,hxA⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyR,hyA⟩ := Finset.mem_filter.mp hy
    have he : color x = color y := by
      rw [hcolor x hxR,hcolor y hyR]
      exact congrArg some (ConnectedComponent.sound (show H.Reachable ⟨x,hxR⟩ ⟨y,hyR⟩ from
        (show H.Adj ⟨x,hxR⟩ ⟨y,hyR⟩ from hadj).reachable))
    rw [← he] at hyA
    exact Finset.mem_compl.mp hyA hxA

/-- A uniform sqrt component-separator theorem supplies the exact recursive
separator interface, with no factor depending on the carrier or graph. -/
theorem balanced_separators_of_component_separators (G : SimpleGraph V) (c : ℕ)
    (h : ∀ U : Finset V, ∃ S : Finset V, S ⊆ U ∧ S.card ≤ c*Nat.sqrt U.card ∧
      ∀ W : Finset V, W ⊆ U → Disjoint W S →
        (G.induce (W : Set V)).Preconnected → 2*W.card ≤ U.card) :
    HasBalancedSeparators G c := by
  intro U
  obtain ⟨S,hSU,hSc,hsep⟩ := h U
  obtain ⟨t,ht,h1,h2,hno⟩ := label_of_component_separator G U S hSU hsep
  refine ⟨t,?_,h1,h2,hno⟩
  rw [ht]
  have hroot : (Nat.sqrt U.card : ℝ) ≤ Real.sqrt U.card := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    have hh := Nat.sqrt_le U.card
    norm_cast
    simpa only [pow_two] using hh
  have hh : (S.card : ℝ) ≤ (c : ℝ)*(Nat.sqrt U.card : ℝ) := by exact_mod_cast hSc
  exact hh.trans (mul_le_mul_of_nonneg_left hroot (by positivity))

end HyperbolicObstruction.PlanarRecursion
end
end

section

end
end

end OAI

end
end

section

@[expose] public section


namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
open SimpleGraph
variable {V C : Type*}

lemma preconnected_color_constant (G : SimpleGraph V) (U : Set V)
    (hc : (G.induce U).Preconnected) (color : V → C)
    (hcolor : ∀ v ∈ U, ∀ w ∈ U, G.Adj v w → color v = color w) :
    ∀ v ∈ U, ∀ w ∈ U, color v = color w := by
  have hp : ∀ {v w : U}, (G.induce U).Walk v w → color v.val = color w.val := by
    intro v w p
    induction p with
    | nil => rfl
    | @cons v w u h p ih => exact (hcolor _ v.property _ w.property h).trans ih
  intro v hv w hw
  obtain ⟨p⟩ := hc ⟨v,hv⟩ ⟨w,hw⟩
  exact hp p

/-- A connected set avoiding an integer level cannot pass from below to
above it when adjacent depths differ by at most one. Isolated/empty
induced graphs are covered by Preconnected, with no global connectedness
or positivity assumption. -/
theorem connected_avoids_level (G : SimpleGraph V) (depth : V → ℤ)
    (hd : ∀ v w, G.Adj v w → depth v ≤ depth w+1 ∧ depth w ≤ depth v+1)
    (U : Set V) (hc : (G.induce U).Preconnected) (z : ℤ)
    (hz : ∀ v ∈ U, depth v ≠ z) :
    ∀ v ∈ U, ∀ w ∈ U, (depth v < z ↔ depth w < z) := by
  have hh := preconnected_color_constant G U hc (fun v => depth v < z) (by
    intro v hv w hw hadj
    apply propext
    have hvz := hz v hv
    have hwz := hz w hw
    have hdist := hd v w hadj
    omega)
  intro v hv w hw
  exact Iff.of_eq (hh v hv w hw)

lemma graph_dist_int_adj (G : SimpleGraph V) (r : V) :
    ∀ v w, G.Adj v w → (G.dist r v : ℤ) ≤ (G.dist r w : ℤ)+1 ∧
      (G.dist r w : ℤ) ≤ (G.dist r v : ℤ)+1 := by
  intro v w h
  have hh := h.diff_dist_adj (u := r)
  omega

end HyperbolicObstruction.PlanarRecursion
end
end

section

end
end

end OAI

end
end

section

@[expose] public section


namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
open SimpleGraph
attribute [local instance] Classical.propDecidable
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- At most one original connected component can occupy more than half of
a specified carrier. Thus a uniform separator theorem for the actual
connected components extends with the SAME constant to disconnected graphs. -/
theorem component_separators_union (G : SimpleGraph V) (c : ℕ)
    (hcomp : ∀ C : G.ConnectedComponent, ∀ U : Finset C.supp,
      ∃ S : Finset C.supp, S ⊆ U ∧ S.card ≤ c*Nat.sqrt U.card ∧
        ∀ W : Finset C.supp, W ⊆ U → Disjoint W S →
          (C.toSimpleGraph.induce (W : Set C.supp)).Preconnected → 2*W.card ≤ U.card)
    (U : Finset V) :
    ∃ S : Finset V, S ⊆ U ∧ S.card ≤ c*Nat.sqrt U.card ∧
      ∀ W : Finset V, W ⊆ U → Disjoint W S →
        (G.induce (W : Set V)).Preconnected → 2*W.card ≤ U.card := by
  classical
  have hcolor (W : Finset V) (hc : (G.induce (W : Set V)).Preconnected) :
      ∀ v ∈ W, ∀ w ∈ W, G.connectedComponentMk v = G.connectedComponentMk w :=
    preconnected_color_constant G (W : Set V) hc G.connectedComponentMk
      (fun _ _ _ _ hadj => ConnectedComponent.sound hadj.reachable)
  by_cases hbig : ∃ C : G.ConnectedComponent, U.card < 2*(U.filter (fun v => G.connectedComponentMk v = C)).card
  · obtain ⟨C,hbig⟩ := hbig
    let UC : Finset C.supp := Finset.univ.filter (fun v => v.val ∈ U)
    have hUCimage : UC.image Subtype.val = U.filter (fun v => G.connectedComponentMk v = C) := by
      ext v
      simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,UC]
      constructor
      · rintro ⟨w,hw,rfl⟩
        exact ⟨hw,w.property⟩
      · intro hv
        exact ⟨⟨v,hv.2⟩,hv.1,rfl⟩
    have hUCcard : UC.card = (U.filter (fun v => G.connectedComponentMk v = C)).card := by
      rw [← hUCimage,Finset.card_image_of_injective _ Subtype.val_injective]
    have hUCle : UC.card ≤ U.card := hUCcard.trans_le (Finset.card_filter_le _ _)
    obtain ⟨SC,hSCU,hSCcard,hSCsep⟩ := hcomp C UC
    let S := SC.image Subtype.val
    have hSU : S ⊆ U := by
      intro v hv
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp (hSCU hw)).2
    refine ⟨S,hSU,?_,?_⟩
    · rw [Finset.card_image_of_injective _ Subtype.val_injective]
      exact hSCcard.trans (Nat.mul_le_mul_left c (Nat.sqrt_le_sqrt hUCle))
    · intro W hWU hWS hc
      by_cases hmeet : ∃ v ∈ W, G.connectedComponentMk v = C
      · obtain ⟨v,hv,hvC⟩ := hmeet
        have hall : ∀ w ∈ W, w ∈ C.supp := by
          intro w hw
          exact (hcolor W hc w hw v hv).trans hvC
        let WC : Finset C.supp := Finset.univ.filter (fun w => w.val ∈ W)
        have hWCimage : WC.image Subtype.val = W := by
          ext w
          simp only [Finset.mem_image,WC,Finset.mem_filter,Finset.mem_univ,true_and]
          constructor
          · rintro ⟨z,hz,rfl⟩; exact hz
          · intro hw; exact ⟨⟨w,hall w hw⟩,hw,rfl⟩
        have hWCcard : WC.card = W.card := by
          rw [← hWCimage,Finset.card_image_of_injective _ Subtype.val_injective]
        have hWCU : WC ⊆ UC := by
          intro w hw
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hWU (Finset.mem_filter.mp hw).2⟩
        have hWCdisj : Disjoint WC SC := by
          apply Finset.disjoint_left.mpr
          intro w hw hwS
          exact Finset.disjoint_left.mp hWS (Finset.mem_filter.mp hw).2
            (Finset.mem_image.mpr ⟨w,hwS,rfl⟩)
        have hWCconn : (C.toSimpleGraph.induce (WC : Set C.supp)).Preconnected := by
          let g : G.induce (W : Set V) →g C.toSimpleGraph.induce (WC : Set C.supp) := {
            toFun := fun w => ⟨⟨w.val,hall w.val w.property⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,w.property⟩⟩
            map_rel' := fun h => h }
          apply hc.map g
          intro w
          exact ⟨⟨w.val.val,(Finset.mem_filter.mp w.property).2⟩,Subtype.ext (Subtype.ext rfl)⟩
        have hh := hSCsep WC hWCU hWCdisj hWCconn
        rw [hWCcard] at hh
        exact hh.trans hUCle
      · have hdisj : Disjoint W (U.filter (fun v => G.connectedComponentMk v = C)) := by
          apply Finset.disjoint_left.mpr
          intro v hv hvC
          exact hmeet ⟨v,hv,(Finset.mem_filter.mp hvC).2⟩
        have hsub : W ∪ U.filter (fun v => G.connectedComponentMk v = C) ⊆ U :=
          Finset.union_subset hWU (Finset.filter_subset _ _)
        have hh := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj] at hh
        omega
  · refine ⟨∅,Finset.empty_subset _,by simp,?_⟩
    intro W hWU _ hc
    by_cases he : W.Nonempty
    · obtain ⟨v,hv⟩ := he
      have hsub : W ⊆ U.filter (fun w => G.connectedComponentMk w = G.connectedComponentMk v) := by
        intro w hw
        exact Finset.mem_filter.mpr ⟨hWU hw,hcolor W hc w hw v hv⟩
      have hh := Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)
      have hn := not_lt.mp (fun h => hbig ⟨G.connectedComponentMk v,h⟩)
      exact hh.trans hn
    · rw [Finset.not_nonempty_iff_eq_empty.mp he]
      simp

end HyperbolicObstruction.PlanarRecursion
end
end

section

end
end

end OAI

end
end

section

@[expose] public section


namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
open SimpleGraph
attribute [local instance] Classical.propDecidable
variable {V W : Type*} [DecidableEq W]

lemma preconnected_image (G : SimpleGraph V) (H : SimpleGraph W) (f : G →g H)
    (U : Finset V) (hc : (G.induce (U : Set V)).Preconnected) :
    (H.induce (U.image f : Set W)).Preconnected := by
  let g : G.induce (U : Set V) →g H.induce (U.image f : Set W) := {
    toFun := fun v => ⟨f v,Finset.mem_image.mpr ⟨v,v.property,rfl⟩⟩
    map_rel' := fun h => f.map_adj h }
  apply hc.map g
  intro w
  obtain ⟨v,hv,he⟩ := Finset.mem_image.mp w.property
  exact ⟨⟨v,hv⟩,Subtype.ext he⟩

/-- Stability of the actual component-separator conclusion under an
injective graph homomorphism; separator vertices outside the given carrier
are not charged. -/
theorem component_separator_pullback (G : SimpleGraph V) (H : SimpleGraph W)
    (f : G →g H) (hinj : Function.Injective f) (c : ℕ)
    (hH : ∀ U : Finset W, ∃ S : Finset W, S ⊆ U ∧ S.card ≤ c*Nat.sqrt U.card ∧
      ∀ A : Finset W, A ⊆ U → Disjoint A S →
        (H.induce (A : Set W)).Preconnected → 2*A.card ≤ U.card)
    (U : Finset V) :
    ∃ S : Finset V, S ⊆ U ∧ S.card ≤ c*Nat.sqrt U.card ∧
      ∀ A : Finset V, A ⊆ U → Disjoint A S →
        (G.induce (A : Set V)).Preconnected → 2*A.card ≤ U.card := by
  classical
  obtain ⟨S,hSU,hSc,hsep⟩ := hH (U.image f)
  let S' := U.filter (fun v => f v ∈ S)
  have he : S'.image f = S := by
    apply Finset.Subset.antisymm
    · intro w hw
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
      exact (Finset.mem_filter.mp hv).2
    · intro w hw
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (hSU hw)
      exact Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨hv,hw⟩,rfl⟩
  have hcS : S'.card = S.card := (Finset.card_image_of_injective S' hinj).symm.trans (congrArg Finset.card he)
  have hcU := Finset.card_image_of_injective U hinj
  refine ⟨S',Finset.filter_subset _ _,?_,?_⟩
  · rw [hcS]
    simpa only [hcU] using hSc
  · intro A hAU hAS hconn
    have hh := hsep (A.image f) (Finset.image_mono f hAU) (by
      apply Finset.disjoint_left.mpr
      intro w hw hwS
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
      exact Finset.disjoint_left.mp hAS hv (Finset.mem_filter.mpr ⟨hAU hv,hwS⟩))
      (preconnected_image G H f A hconn)
    simpa only [Finset.card_image_of_injective _ hinj] using hh

end HyperbolicObstruction.PlanarRecursion
end
end

section

end
end

end OAI

end
end

section

@[expose] public section


namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
attribute [local instance] Classical.propDecidable
variable {V : Type*}

/-- A median BFS level, with both strict exterior sides at most half.
This applies to any specified vertex subset, not just the full graph. -/
theorem median_level (U : Finset V) (depth : V → ℕ) :
    ∃ m : ℕ, 2*(U.filter (fun v => depth v < m)).card ≤ U.card ∧
      2*(U.filter (fun v => m < depth v)).card ≤ U.card := by
  have hex : ∃ m : ℕ, U.card ≤ 2*(U.filter (fun v => depth v ≤ m)).card := by
    refine ⟨U.sup depth,?_⟩
    have he : U.filter (fun v => depth v ≤ U.sup depth) = U :=
      Finset.filter_eq_self.mpr (fun v hv => Finset.le_sup hv)
    rw [he]; omega
  let m := Nat.find hex
  have hm : U.card ≤ 2*(U.filter (fun v => depth v ≤ m)).card := Nat.find_spec hex
  refine ⟨m,?_,?_⟩
  · by_cases hz : m = 0
    · simp [hz]
    · have hmin := Nat.find_min hex (show m-1 < m by omega)
      have he : U.filter (fun v => depth v ≤ m-1) = U.filter (fun v => depth v < m) := by
        ext v
        simp only [Finset.mem_filter]
        have hmpos : 0 < m := Nat.pos_of_ne_zero hz
        rw [Nat.le_sub_one_iff_lt hmpos]
      rw [he] at hmin
      omega
  · have hh := U.card_filter_add_card_filter_not (fun v => depth v ≤ m)
    simp only [not_le] at hh
    omega

lemma sparse_level_in_interval (U : Finset V) (depth : V → ℤ) (l h : ℤ) (hlh : l ≤ h) :
    ∃ t ∈ Finset.Icc l h, (Finset.Icc l h).card * (U.filter (fun v => depth v = t)).card ≤ U.card := by
  classical
  obtain ⟨t,ht,hmin⟩ := Finset.exists_min_image (Finset.Icc l h)
    (fun t => (U.filter (fun v => depth v = t)).card) ⟨l,Finset.mem_Icc.mpr ⟨le_rfl,hlh⟩⟩
  refine ⟨t,ht,?_⟩
  calc
    _ = ∑ s ∈ Finset.Icc l h, (U.filter (fun v => depth v = t)).card := by simp
    _ ≤ ∑ s ∈ Finset.Icc l h, (U.filter (fun v => depth v = s)).card :=
      Finset.sum_le_sum (fun s hs => hmin s hs)
    _ = (U.filter (fun v => depth v ∈ Finset.Icc l h)).card :=
      Finset.sum_card_fiberwise_eq_card_filter U _ depth
    _ ≤ U.card := Finset.card_filter_le _ _

/-- Two sparse integer levels bracketing an arbitrary median. Negative
levels are permitted (their fibers are empty for graph distances), avoiding
an endpoint exception at the root. -/
theorem two_sparse_levels (U : Finset V) (depth : V → ℤ) (m : ℤ) (a : ℕ) :
    ∃ L H : ℤ, L ≤ m ∧ m ≤ H ∧ H-L ≤ 2*a ∧
      (a+1)*(U.filter (fun v => depth v = L)).card ≤ U.card ∧
      (a+1)*(U.filter (fun v => depth v = H)).card ≤ U.card := by
  have ha : (0 : ℤ) ≤ a := by positivity
  obtain ⟨L,hL,hLc⟩ := sparse_level_in_interval U depth (m-a) m (by omega)
  obtain ⟨H,hH,hHc⟩ := sparse_level_in_interval U depth m (m+a) (by omega)
  have hcardL : (Finset.Icc (m-(a : ℤ)) m).card = a+1 := by rw [Int.card_Icc]; omega
  have hcardH : (Finset.Icc m (m+(a : ℤ))).card = a+1 := by rw [Int.card_Icc]; omega
  rw [hcardL] at hLc
  rw [hcardH] at hHc
  have hLd := Finset.mem_Icc.mp hL
  have hHd := Finset.mem_Icc.mp hH
  exact ⟨L,H,hLd.2,hHd.1,by omega,hLc,hHc⟩

end HyperbolicObstruction.PlanarRecursion
end
end

section

end
end

end OAI

end
end

section

@[expose] public section


namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
open SimpleGraph
attribute [local instance] Classical.propDecidable
variable {V : Type*} [DecidableEq V]

/-- Truncate a root-path separator between two sparse BFS levels.  No
contraction, new embedding, or connectedness of the specified set is needed. -/
theorem annular_separator (G : SimpleGraph V) (U B : Finset V) (depth : V → ℤ)
    (hd : ∀ v w, G.Adj v w → depth v ≤ depth w+1 ∧ depth w ≤ depth v+1)
    (m L H : ℤ) (hLm : L ≤ m) (hmH : m ≤ H)
    (hbelow : 2*(U.filter (fun v => depth v < m)).card ≤ U.card)
    (habove : 2*(U.filter (fun v => m < depth v)).card ≤ U.card)
    (hB : ∀ W : Finset V, W ⊆ U → Disjoint W B →
      (G.induce (W : Set V)).Preconnected → 2*W.card ≤ U.card) :
    ∃ S : Finset V, S ⊆ U ∧
      S.card ≤ (U.filter (fun v => depth v = L)).card +
        (U.filter (fun v => depth v = H)).card +
        (B.filter (fun v => L ≤ depth v ∧ depth v ≤ H)).card ∧
      ∀ W : Finset V, W ⊆ U → Disjoint W S →
        (G.induce (W : Set V)).Preconnected → 2*W.card ≤ U.card := by
  classical
  let A := U.filter (fun v => depth v = L)
  let C := U.filter (fun v => depth v = H)
  let I := B.filter (fun v => L ≤ depth v ∧ depth v ≤ H)
  let S := (A ∪ C) ∪ (U ∩ I)
  have hSU : S ⊆ U := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · rcases Finset.mem_union.mp hv with hv | hv
      · exact (Finset.mem_filter.mp hv).1
      · exact (Finset.mem_filter.mp hv).1
    · exact (Finset.mem_inter.mp hv).1
  refine ⟨S,hSU,?_,?_⟩
  · calc
      S.card ≤ (A ∪ C).card + (U ∩ I).card := Finset.card_union_le _ _
      _ ≤ A.card+C.card+I.card := Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_le_card Finset.inter_subset_right)
  · intro W hWU hWS hc
    have hWL : ∀ v ∈ (W : Set V), depth v ≠ L := by
      intro v hv he
      apply Finset.disjoint_left.mp hWS hv
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hWU hv,he⟩))
    have hWH : ∀ v ∈ (W : Set V), depth v ≠ H := by
      intro v hv he
      apply Finset.disjoint_left.mp hWS hv
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hWU hv,he⟩))
    have hcl := connected_avoids_level G depth hd (W : Set V) hc L hWL
    have hch := connected_avoids_level G depth hd (W : Set V) hc H hWH
    by_cases he : W.Nonempty
    · obtain ⟨v,hv⟩ := he
      by_cases hvl : depth v < L
      · have hsub : W ⊆ U.filter (fun w => depth w < m) := by
          intro w hw
          have hwl := (hcl v hv w hw).mp hvl
          exact Finset.mem_filter.mpr ⟨hWU hw,lt_of_lt_of_le hwl hLm⟩
        exact (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)).trans hbelow
      · by_cases hvh : H < depth v
        · have hsub : W ⊆ U.filter (fun w => m < depth w) := by
            intro w hw
            have hwne := hWH w hw
            have hiff := hch v hv w hw
            exact Finset.mem_filter.mpr ⟨hWU hw,by omega⟩
          exact (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)).trans habove
        · apply hB W hWU _ hc
          apply Finset.disjoint_left.mpr
          intro w hw hwB
          have hwL := hWL w hw
          have hwH := hWH w hw
          have hvL := hWL v hv
          have hvH := hWH v hv
          have hliff := hcl v hv w hw
          have hhiff := hch v hv w hw
          have hband : L ≤ depth w ∧ depth w ≤ H := by omega
          apply Finset.disjoint_left.mp hWS hw
          exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hWU hw,
            Finset.mem_filter.mpr ⟨hwB,hband⟩⟩)
    · rw [Finset.not_nonempty_iff_eq_empty.mp he]
      simp

/-- Uniform sqrt-cardinality bound from one balanced root-path hull; the
hull may be arbitrarily large, provided each integer depth strip has k
vertices per level. -/
theorem sqrt_separator_of_banded_hull (G : SimpleGraph V) (U B : Finset V)
    (depth : V → ℕ) (k : ℕ)
    (hd : ∀ v w, G.Adj v w → (depth v : ℤ) ≤ (depth w : ℤ)+1 ∧
      (depth w : ℤ) ≤ (depth v : ℤ)+1)
    (hband : ∀ L H : ℤ, (B.filter (fun v => L ≤ (depth v : ℤ) ∧ (depth v : ℤ) ≤ H)).card ≤
      k*(H-L+1).toNat)
    (hB : ∀ W : Finset V, W ⊆ U → Disjoint W B →
      (G.induce (W : Set V)).Preconnected → 2*W.card ≤ U.card) :
    ∃ S : Finset V, S ⊆ U ∧ S.card ≤ (3*k+2)*Nat.sqrt U.card ∧
      ∀ W : Finset V, W ⊆ U → Disjoint W S →
        (G.induce (W : Set V)).Preconnected → 2*W.card ≤ U.card := by
  classical
  by_cases hU : U = ∅
  · subst U
    refine ⟨∅,Finset.Subset.refl _,by simp,?_⟩
    intro W hW _ _
    have : W = ∅ := Finset.subset_empty.mp hW
    simp [this]
  let a := Nat.sqrt U.card
  obtain ⟨m,hml,hmh⟩ := median_level U depth
  obtain ⟨L,H,hLm,hmH,hwidth,hLc,hHc⟩ := two_sparse_levels U (fun v => (depth v : ℤ)) m a
  have hml' : 2*(U.filter (fun v => (depth v : ℤ) < (m : ℤ))).card ≤ U.card := by
    simpa only [Nat.cast_lt] using hml
  have hmh' : 2*(U.filter (fun v => (m : ℤ) < (depth v : ℤ))).card ≤ U.card := by
    simpa only [Nat.cast_lt] using hmh
  obtain ⟨S,hSU,hSc,hsep⟩ := annular_separator G U B (fun v => (depth v : ℤ)) hd m L H hLm hmH hml' hmh' hB
  refine ⟨S,hSU,?_,hsep⟩
  have hroot : U.card < (a+1)*(a+1) := Nat.lt_succ_sqrt U.card
  have hLsmall : (U.filter (fun v => (depth v : ℤ) = L)).card ≤ a := by nlinarith
  have hHsmall : (U.filter (fun v => (depth v : ℤ) = H)).card ≤ a := by nlinarith
  have ha : 1 ≤ a := Nat.sqrt_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hU))
  have hwidth' : (H-L+1).toNat ≤ 2*a+1 := by omega
  have hh := (hband L H).trans (Nat.mul_le_mul_left k hwidth')
  nlinarith

end HyperbolicObstruction.PlanarRecursion
end
end

section

end
end

end OAI

end
end

section

@[expose] public section


namespace OAI

section


noncomputable section
namespace HyperbolicObstruction
variable {V G : Type*} [DecidableEq V] [Group G]
variable (f : V → V → G) (hs : ∀ a, f a a = 1)
  (hr : ∀ a b, f b a = (f a b)⁻¹)

include hs hr

lemma flat_three_potential {a b c : V} (h : f a b * f b c = f a c)
    {x y : V} (hx : x ∈ ({a,b,c} : Finset V)) (hy : y ∈ ({a,b,c} : Finset V)) :
    f x y = (f a x)⁻¹ * f a y := by
  have hbc : f b c = (f a b)⁻¹ * f a c := by rw [← h]; simp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
  rcases hx with hx|hx|hx <;> rcases hy with hy|hy|hy <;> subst x <;> subst y
  · simp [hs]
  · simp [hs]
  · simp [hs]
  · simp [hs,hr a b]
  · simp [hs]
  · exact hbc
  · simp [hs,hr a c]
  · rw [hr b c,hbc,mul_inv_rev,inv_inv]
  · simp [hs]

lemma flat_three {a b c : V} (h : f a b * f b c = f a c)
    {x y z : V} (hx : x ∈ ({a,b,c} : Finset V)) (hy : y ∈ ({a,b,c} : Finset V))
    (hz : z ∈ ({a,b,c} : Finset V)) : f x y * f y z = f x z := by
  rw [flat_three_potential f hs hr h hx hy,flat_three_potential f hs hr h hy hz,
    flat_three_potential f hs hr h hx hz]
  simp [mul_assoc]

lemma flat_two {a b x y z : V} (hx : x ∈ ({a,b} : Finset V))
    (hy : y ∈ ({a,b} : Finset V)) (hz : z ∈ ({a,b} : Finset V)) :
    f x y * f y z = f x z := by
  exact flat_three f hs hr (a := a) (b := b) (c := b) (by simp [hs])
    (by simpa using hx) (by simpa using hy) (by simpa using hz)
end HyperbolicObstruction
end
end

section

end

end OAI

end
end

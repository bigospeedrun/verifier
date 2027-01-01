module

public import Mathlib
set_option autoImplicit true
set_option maxHeartbeats 800000


-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/FinitePolyhedron.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/FinitePolyhedronLocal.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/FinitePolyhedronVoltage.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/PathInSet.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/FinitePolyhedronPaths.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/PathLocalToGlobal.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/FinitePolyhedronEdgePaths.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/ClosedCoverGluing.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/FinitePolygonModel.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/TriangleSquare.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/SimplexCoordinates.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

section

@[expose] public section


namespace OAI

section


/-! Literal barycentric realizations of finite abstract complexes. No abstract
CW or homotopy replacement is used in the definitions. -/
noncomputable section
open scoped Topology
namespace HyperbolicObstruction.FinitePolyhedron
variable {V : Type*} [Fintype V]

def simplex (s : Finset V) : Set (V → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧ ∀ i, i ∉ s → x i = 0}

def carrierSet (K : AbstractSimplicialComplex V) : Set (V → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧
    ∃ s ∈ K.faces, ∀ i, i ∉ s → x i = 0}

abbrev Carrier (K : AbstractSimplicialComplex V) := carrierSet K

lemma simplex_convex (s : Finset V) : Convex ℝ (simplex s) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ←Finset.mul_sum, hx.2.1, hy.2.1, mul_one, hab]
  · intro i hi
    simp [hx.2.2 i hi, hy.2.2 i hi]

lemma simplex_closed (s : Finset V) : IsClosed (simplex s) := by
  change IsClosed ({point : V → ℝ | ∀ index, 0 ≤ point index} ∩
    ({point : V → ℝ | (∑ index, point index) = 1} ∩
      {point : V → ℝ | ∀ index, index ∉ s → point index = 0}))
  apply IsClosed.inter
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun index =>
      isClosed_le continuous_const (continuous_apply index)
  · apply IsClosed.inter
    · exact isClosed_eq (by fun_prop) continuous_const
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun index => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply index) continuous_const

lemma simplex_compact (s : Finset V) : IsCompact (simplex s) := by
  refine (isCompact_Icc : IsCompact (Set.Icc (0 : V → ℝ) 1)).of_isClosed_subset
    (simplex_closed s) ?_
  intro point hpoint
  refine ⟨hpoint.1, fun index => ?_⟩
  calc
    point index ≤ ∑ other, point other :=
      Finset.single_le_sum (fun other _ => hpoint.1 other) (Finset.mem_univ index)
    _ = 1 := hpoint.2.1

lemma carrierSet_eq_union (K : AbstractSimplicialComplex V) :
    carrierSet K = ⋃ s ∈ K.faces, simplex s := by
  ext x
  simp only [carrierSet, Set.mem_ofPred_eq, Set.mem_iUnion, simplex]
  exact ⟨fun ⟨h0,h1,s,hs,hx⟩ => ⟨s,hs,h0,h1,hx⟩,
    fun ⟨s,hs,h0,h1,hx⟩ => ⟨h0,h1,s,hs,hx⟩⟩

lemma carrierSet_compact (K : AbstractSimplicialComplex V) : IsCompact (carrierSet K) := by
  rw [carrierSet_eq_union]
  exact Set.toFinite K.faces |>.isCompact_biUnion (fun s _ => simplex_compact s)

instance (K : AbstractSimplicialComplex V) : CompactSpace (Carrier K) :=
  isCompact_iff_compactSpace.mp (carrierSet_compact K)

def vertex (K : AbstractSimplicialComplex V) (v : V) : Carrier K := by
  classical
  exact ⟨Pi.single v 1, by
    refine ⟨?_, ?_, {v}, K.singleton_mem v, ?_⟩
    · intro i
      simp only [Pi.single_apply]
      split_ifs <;> norm_num
    · simp
    · intro i hi
      simp only [Finset.mem_singleton] at hi
      simp [hi]⟩

lemma vertex_mem_simplex (K : AbstractSimplicialComplex V) {s : Finset V} {v : V} (hv : v ∈ s) :
    (vertex K v).val ∈ simplex s := by
  refine ⟨(vertex K v).property.1, (vertex K v).property.2.1, ?_⟩
  intro i hi
  have hne : i ≠ v := by rintro rfl; exact hi hv
  simp [vertex, hne]

lemma simplex_subset_carrier (K : AbstractSimplicialComplex V) {s : Finset V} (hs : s ∈ K.faces) :
    simplex s ⊆ carrierSet K :=
  fun _ hx => ⟨hx.1,hx.2.1,s,hs,hx.2.2⟩

lemma joined_of_simplex (K : AbstractSimplicialComplex V) {s : Finset V} (hs : s ∈ K.faces)
    (x y : Carrier K) (hx : x.val ∈ simplex s) (hy : y.val ∈ simplex s) : Joined x y := by
  exact (((simplex_convex s).isPathConnected ⟨x.val,hx⟩).joinedIn x.val hx y.val hy).mono
    (simplex_subset_carrier K hs) |>.joined_subtype

lemma vertex_joined_of_edge [DecidableEq V] (K : AbstractSimplicialComplex V) {a b : V}
    (hab : {a,b} ∈ K.faces) : Joined (vertex K a) (vertex K b) :=
  joined_of_simplex K hab _ _ (vertex_mem_simplex K (by simp)) (vertex_mem_simplex K (by simp))

lemma exists_joined_vertex (K : AbstractSimplicialComplex V) (x : Carrier K) :
    ∃ v : V, Joined x (vertex K v) := by
  obtain ⟨s,hs,hx⟩ := x.property.2.2
  obtain ⟨v,hv⟩ := (K.isRelLowerSet_faces hs).1
  exact ⟨v,joined_of_simplex K hs x _ ⟨x.property.1,x.property.2.1,hx⟩ (vertex_mem_simplex K hv)⟩

lemma pathConnected_of_vertex_connected (K : AbstractSimplicialComplex V) (v : V)
    (h : ∀ w, Joined (vertex K v) (vertex K w)) : PathConnectedSpace (Carrier K) := by
  refine ⟨⟨vertex K v⟩, fun x y => ?_⟩
  obtain ⟨a,ha⟩ := exists_joined_vertex K x
  obtain ⟨b,hb⟩ := exists_joined_vertex K y
  exact ha.trans ((h a).symm.trans ((h b).trans hb.symm))

end HyperbolicObstruction.FinitePolyhedron
end
end

section

end

end OAI

end
end

section

@[expose] public section


namespace OAI

/-! Finite barycentric carriers are strongly locally contractible. The
contracting neighborhoods retain every positive coordinate of their center,
so straight contraction never crosses a missing simplex. -/
noncomputable section

open scoped Topology
open Set
namespace HyperbolicObstruction.FinitePolyhedron
variable {V : Type*} [Fintype V] (K : AbstractSimplicialComplex V)

def wideStar (x : Carrier K) : Set (V → ℝ) :=
  {y | ∀ i, 0 < x.val i → 0 < y i}

lemma wideStar_open (x : Carrier K) : IsOpen (wideStar K x) := by
  have he : wideStar K x = ⋂ i : V, {y : V → ℝ | 0 < x.val i → 0 < y i} := by
    ext y; simp [wideStar]
  rw [he]
  apply isOpen_iInter_of_finite
  intro i
  by_cases hi : 0 < x.val i
  · simpa only [hi, true_implies] using isOpen_lt continuous_const (continuous_apply i)
  · simp [hi]

lemma self_mem_wideStar (x : Carrier K) : x.val ∈ wideStar K x := fun _ hi => hi

lemma supported_on_face (x : Carrier K) {y : V → ℝ} (hy : y ∈ wideStar K x)
    {s : Finset V} (hs : ∀ i, i ∉ s → y i = 0) : x.val ∈ simplex s := by
  refine ⟨x.property.1, x.property.2.1, ?_⟩
  intro i hi
  have hn : ¬ 0 < x.val i := by
    intro h
    have hp := hy i h
    rw [hs i hi] at hp
    exact lt_irrefl _ hp
  exact le_antisymm (not_lt.mp hn) (x.property.1 i)

lemma wideStar_starConvex (x : Carrier K) :
    StarConvex ℝ x.val (carrierSet K ∩ wideStar K x) := by
  rintro y ⟨hy,hxy⟩ a b ha hb hab
  obtain ⟨s,hs,hys⟩ := hy.2.2
  have hx := supported_on_face K x hxy hys
  have hi := simplex_convex s hx ⟨hy.1,hy.2.1,hys⟩ ha hb hab
  refine ⟨simplex_subset_carrier K hs hi,?_⟩
  intro i hxi
  change 0 < a * x.val i + b * y i
  have hyi := hxy i hxi
  by_cases hap : a = 0
  · have hb1 : b = 1 := by linarith
    simpa [hap,hb1] using hyi
  · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ha (Ne.symm hap)) hxi) (mul_nonneg hb hyi.le)

/-- Intersection of a straight-contraction star with an arbitrarily small
ambient ball. -/
def smallStar (x : Carrier K) (ε : ℝ) : Set (Carrier K) :=
  {y | y.val ∈ wideStar K x ∧ dist y x < ε}

def smallStarAmbient (x : Carrier K) (ε : ℝ) : Set (V → ℝ) :=
  (carrierSet K ∩ wideStar K x) ∩ Metric.ball x.val ε

lemma smallStarAmbient_starConvex (x : Carrier K) {ε : ℝ} (hε : 0 < ε) :
    StarConvex ℝ x.val (smallStarAmbient K x ε) :=
  (wideStar_starConvex K x).inter ((convex_ball x.val ε).starConvex (Metric.mem_ball_self hε))

lemma smallStarAmbient_mem (x : Carrier K) {ε : ℝ} (hε : 0 < ε) :
    x.val ∈ smallStarAmbient K x ε :=
  ⟨⟨x.property,self_mem_wideStar K x⟩,Metric.mem_ball_self hε⟩

/-- Flatten the two subtypes without changing their subspace topology. -/
def smallStarHomeomorph (x : Carrier K) (ε : ℝ) :
    smallStar K x ε ≃ₜ smallStarAmbient K x ε where
  toFun y := ⟨y.val.val,⟨y.val.property,y.property.1⟩,y.property.2⟩
  invFun y := ⟨⟨y.val,y.property.1.1⟩,y.property.1.2,y.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

lemma smallStar_contractible (x : Carrier K) {ε : ℝ} (hε : 0 < ε) :
    ContractibleSpace (smallStar K x ε) := by
  have : ContractibleSpace (smallStarAmbient K x ε) :=
    (smallStarAmbient_starConvex K x hε).contractibleSpace ⟨x.val,smallStarAmbient_mem K x hε⟩
  exact (smallStarHomeomorph K x ε).contractibleSpace

lemma smallStar_nhds (x : Carrier K) {ε : ℝ} (hε : 0 < ε) :
    smallStar K x ε ∈ 𝓝 x := by
  apply IsOpen.mem_nhds
  · exact ((wideStar_open K x).preimage continuous_subtype_val).inter Metric.isOpen_ball
  · exact ⟨self_mem_wideStar K x,by simpa using hε⟩

instance stronglyLocallyContractible : StronglyLocallyContractibleSpace (Carrier K) where
  contractible_basis x := by
    rw [Filter.hasBasis_self]
    intro U hU
    obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hU
    exact ⟨smallStar K x ε,smallStar_nhds K x hε,smallStar_contractible K x hε,
      fun y hy => hsub hy.2⟩

end HyperbolicObstruction.FinitePolyhedron
end

end OAI

end
end

section

@[expose] public section


namespace OAI

/-! A literal flat principal covering of a barycentric polyhedron, obtained
from edge voltages satisfying exactly the two-dimensional face relations.
The topology is Mathlib's fiber-bundle gluing topology, not the product.
This construction does not assert that the cover is simply connected. -/
noncomputable section

open scoped Topology
open Set
namespace HyperbolicObstruction.FinitePolyhedron
variable {V : Type*} [Fintype V] (K : AbstractSimplicialComplex V)

/-- The open star of a vertex in the actual barycentric realization. -/
def openStar (v : V) : Set (Carrier K) := {x | 0 < x.val v}

lemma openStar_isOpen (v : V) : IsOpen (openStar K v) :=
  isOpen_lt continuous_const ((continuous_apply v).comp continuous_subtype_val)

lemma exists_positive (x : Carrier K) : ∃ v, 0 < x.val v := by
  by_contra! h
  have hz : ∀ v, x.val v = 0 := fun v => le_antisymm (h v) (x.property.1 v)
  have hh := x.property.2.1
  simp only [hz,Finset.sum_const_zero] at hh
  norm_num at hh

variable [DecidableEq V]

lemma face_of_positive (x : Carrier K) {s : Finset V} (hs : s.Nonempty)
    (hpos : ∀ v ∈ s, 0 < x.val v) : s ∈ K.faces := by
  obtain ⟨t,ht,hxt⟩ := x.property.2.2
  refine (K.isRelLowerSet_faces ht).2 ?_ hs
  intro v hv
  by_contra hn
  have hp := hpos v hv
  rw [hxt v hn] at hp
  exact lt_irrefl _ hp

lemma triangle_of_positive (x : Carrier K) {a b c : V}
    (ha : 0 < x.val a) (hb : 0 < x.val b) (hc : 0 < x.val c) :
    {a,b,c} ∈ K.faces := by
  apply face_of_positive K x (by simp)
  intro v hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl|rfl <;> assumption

variable (G : Type*) [Group G]

/-- An edge-voltage cocycle. Values off the edge set are immaterial. -/
structure Voltage where
  value : V → V → G
  self : ∀ v, value v v = 1
  triangle : ∀ a b c, {a,b,c} ∈ K.faces → value a b * value b c = value a c

namespace Voltage
variable {K G} (v : Voltage K G)

omit [Fintype V] in
lemma reverse {a b : V} (h : {a,b} ∈ K.faces) : v.value b a = (v.value a b)⁻¹ := by
  have hh := v.triangle a b a (by
    have hf : ({a,b,a} : Finset V) = {a,b} := by ext z; simp; tauto
    rw [hf]; exact h)
  rw [v.self] at hh
  exact eq_inv_of_mul_eq_one_right hh

variable [TopologicalSpace G] [DiscreteTopology G]

/-- Charts retain the positive barycentric coordinate of their chosen vertex.
Multiplicative transition functions are locally constant, with the literal
triangular relation providing their cocycle identity. -/
def core : FiberBundleCore V (Carrier K) G where
  baseSet := openStar K
  isOpen_baseSet := openStar_isOpen K
  indexAt x := (exists_positive K x).choose
  mem_baseSet_at x := (exists_positive K x).choose_spec
  coordChange i j _ g := g * v.value i j
  coordChange_self i _ _ g := by rw [v.self,mul_one]
  continuousOn_coordChange i j :=
    ((continuous_of_discreteTopology : Continuous (fun g : G => g * v.value i j)).comp continuous_snd).continuousOn
  coordChange_comp i j k x hx g := by
    rw [mul_assoc,v.triangle i j k (triangle_of_positive K x hx.1.1 hx.1.2 hx.2)]

abbrev TotalSpace := v.core.TotalSpace
abbrev proj : v.TotalSpace → Carrier K := v.core.proj

lemma isCoveringMap : IsCoveringMap v.proj := FiberBundle.isCoveringMap

lemma proj_surjective : Function.Surjective v.proj := fun x => ⟨⟨x,(1 : G)⟩,rfl⟩

end Voltage
end HyperbolicObstruction.FinitePolyhedron
end

end OAI

end
end

section

@[expose] public section


namespace OAI

/-! Endpoint-preserving restrictions and homotopies inside a simply connected
subspace. Used to turn coordinate-star homotopies into actual path homotopies. -/
noncomputable section

open Set
namespace HyperbolicObstruction.PathInSet
variable {X : Type*} [TopologicalSpace X] {x y : X} (s : Set X)

def restrict (p : Path x y) (hx : x ∈ s) (hy : y ∈ s) (hp : ∀ t, p t ∈ s) :
    Path (⟨x,hx⟩ : s) ⟨y,hy⟩ where
  toFun t := ⟨p t,hp t⟩
  continuous_toFun := p.continuous.subtype_mk _
  source' := Subtype.ext p.source
  target' := Subtype.ext p.target

@[simp] lemma restrict_map (p : Path x y) (hx : x ∈ s) (hy : y ∈ s) (hp : ∀ t, p t ∈ s) :
    (restrict s p hx hy hp).map continuous_subtype_val = p := by ext; rfl

lemma homotopic [SimplyConnectedSpace s] (p q : Path x y)
    (hp : ∀ t, p t ∈ s) (hq : ∀ t, q t ∈ s) : p.Homotopic q := by
  have hx : x ∈ s := p.source ▸ hp 0
  have hy : y ∈ s := p.target ▸ hp 1
  have hh := SimplyConnectedSpace.paths_homotopic
    (restrict s p hx hy hp) (restrict s q hx hy hq)
  simpa using hh.map ⟨Subtype.val,continuous_subtype_val⟩

end HyperbolicObstruction.PathInSet
end

end OAI

end
end

section

@[expose] public section


namespace OAI

/-! Canonical straight paths and the actual contractible open vertex stars.
There are no combinatorial-to-topological equivalences assumed here. -/
noncomputable section

open scoped Topology
open Set
namespace HyperbolicObstruction.FinitePolyhedron
variable {V : Type*} [Fintype V] [DecidableEq V] (K : AbstractSimplicialComplex V)

lemma wideStar_vertex (v : V) : wideStar K (vertex K v) = {y | 0 < y v} := by
  ext y
  simp only [wideStar,vertex,mem_ofPred_eq,Pi.single_apply]
  constructor
  · intro h; simpa using h v (by simp)
  · intro h i hi
    by_cases hv : i = v
    · subst i; exact h
    · simp [hv] at hi

lemma openStar_ambient_starConvex (v : V) :
    StarConvex ℝ (vertex K v).val (carrierSet K ∩ {y | 0 < y v}) := by
  simpa only [wideStar_vertex] using wideStar_starConvex K (vertex K v)

omit [DecidableEq V] in
lemma vertex_mem_openStar (v : V) : vertex K v ∈ openStar K v := by
  simp [openStar,vertex]

def openStarHomeomorph (v : V) :
    openStar K v ≃ₜ ((carrierSet K ∩ {y : V → ℝ | 0 < y v}) : Set (V → ℝ)) where
  toFun x := ⟨x.val.val,x.val.property,x.property⟩
  invFun x := ⟨⟨x.val,x.property.1⟩,x.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

instance openStar_contractible (v : V) : ContractibleSpace (openStar K v) := by
  have : ContractibleSpace ((carrierSet K ∩ {y : V → ℝ | 0 < y v}) : Set (V → ℝ)) :=
    (openStar_ambient_starConvex K v).contractibleSpace
      ⟨(vertex K v).val,(vertex K v).property,vertex_mem_openStar K v⟩
  exact (openStarHomeomorph K v).contractibleSpace

/-- The affine path when its entire segment lies in the actual carrier. -/
def straight (x y : Carrier K) (h : segment ℝ x.val y.val ⊆ carrierSet K) : Path x y where
  toFun t := ⟨Path.segment x.val y.val t,h (Path.range_segment x.val y.val ▸ mem_range_self t)⟩
  continuous_toFun := (Path.segment x.val y.val).continuous.subtype_mk _
  source' := Subtype.ext (Path.segment x.val y.val).source
  target' := Subtype.ext (Path.segment x.val y.val).target

omit [DecidableEq V] in
@[simp] lemma straight_val (x y : Carrier K) (h) (t) :
    (straight K x y h t).val = AffineMap.lineMap x.val y.val (t : ℝ) := rfl

omit [DecidableEq V] in
lemma straight_in_face {s : Finset V} (hs : s ∈ K.faces) (x y : Carrier K)
    (hx : x.val ∈ simplex s) (hy : y.val ∈ simplex s) :
    segment ℝ x.val y.val ⊆ carrierSet K :=
  ((simplex_convex s).segment_subset hx hy).trans (simplex_subset_carrier K hs)

def facePath {s : Finset V} (hs : s ∈ K.faces) (x y : Carrier K)
    (hx : x.val ∈ simplex s) (hy : y.val ∈ simplex s) : Path x y :=
  straight K x y (straight_in_face K hs x y hx hy)

def edgePath {a b : V} (h : {a,b} ∈ K.faces) : Path (vertex K a) (vertex K b) :=
  facePath K h _ _ (vertex_mem_simplex K (by simp)) (vertex_mem_simplex K (by simp))

/-- The radial path from a star-center to a point in its open star. -/
def starPath (v : V) (x : Carrier K) (hx : x ∈ openStar K v) : Path (vertex K v) x :=
  straight K _ _ (((openStar_ambient_starConvex K v).segment_subset ⟨x.property,hx⟩).trans inter_subset_left)

lemma starPath_mem (v : V) (x : Carrier K) (hx : x ∈ openStar K v) (t) :
    starPath K v x hx t ∈ openStar K v :=
  ((openStar_ambient_starConvex K v).segment_subset ⟨x.property,hx⟩
    (Path.range_segment (vertex K v).val x.val ▸ mem_range_self t)).2

lemma homotopic_in_star (v : V) {x y : Carrier K} (p q : Path x y)
    (hp : ∀ t, p t ∈ openStar K v) (hq : ∀ t, q t ∈ openStar K v) : p.Homotopic q :=
  PathInSet.homotopic (openStar K v) p q hp hq

end HyperbolicObstruction.FinitePolyhedron
end

end OAI

end
end

section

@[expose] public section


namespace OAI

/-! A finite-partition local-to-global principle for homotopy classes of actual
continuous paths. This will convert open-star control into edge generation. -/
noncomputable section

open Set
open scoped unitInterval
namespace HyperbolicObstruction.PathLocalToGlobal
variable {X : Type*} [TopologicalSpace X]
abbrev Q (x y : X) := Path.Homotopic.Quotient x y
variable (R : ∀ x y : X, Q x y → Prop)

lemma cast {x y x' y' : X} {p : Q x y} (hx : x' = x) (hy : y' = y)
    (h : R x y p) : R x' y' (p.cast hx hy) := by
  subst x'; subst y'; simpa using h

/-- No subdivision or simplicial approximation assumption is made: the
partition is obtained from compactness of the actual unit interval. -/
theorem of_open_cover {ι : Type*} (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (cover : ∀ x, ∃ i, x ∈ U i)
    (hrefl : ∀ x, R x x (.refl x))
    (htrans : ∀ {x y z} {p : Q x y} {q : Q y z}, R x y p → R y z q → R x z (p.trans q))
    (hlocal : ∀ i {x y} (p : Path x y), (∀ t, p t ∈ U i) → R x y (.mk p))
    {x y : X} (p : Path x y) : R x y (.mk p) := by
  obtain ⟨t,ht0,hmono,⟨N,hN⟩,ht⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (fun i => (hU i).preimage p.continuous)
      (show univ ⊆ ⋃ i, p ⁻¹' U i from by
        intro s _
        obtain ⟨i,hi⟩ := cover (p s)
        exact mem_iUnion.mpr ⟨i,hi⟩)
  have hall (n : ℕ) : R (p (t 0)) (p (t n)) (.mk (p.subpath (t 0) (t n))) := by
    induction n with
    | zero => simpa using hrefl (p (t 0))
    | succ n ih =>
      obtain ⟨i,hi⟩ := ht n
      have hs : ∀ s, p.subpath (t n) (t (n+1)) s ∈ U i := by
        intro s
        have hr := mem_range_self (f := p.subpath (t n) (t (n+1))) s
        rw [p.range_subpath_of_le _ _ (hmono (Nat.le_succ n))] at hr
        obtain ⟨r,hr,he⟩ := hr
        exact he ▸ hi hr
      have hh := htrans ih (hlocal i _ hs)
      have he : Path.Homotopic.Quotient.mk ((p.subpath (t 0) (t n)).trans (p.subpath (t n) (t (n+1)))) =
          Path.Homotopic.Quotient.mk (p.subpath (t 0) (t (n+1))) :=
        Path.Homotopic.Quotient.eq.mpr ⟨Path.Homotopy.subpathTransSubpath p _ _ _⟩
      exact he ▸ hh
  have hlast := hall N
  rw [ht0,hN N le_rfl,Path.subpath_zero_one] at hlast
  have hh := cast R p.source.symm p.target.symm hlast
  simpa using hh

end HyperbolicObstruction.PathLocalToGlobal
end

end OAI

end
end

section

@[expose] public section


namespace OAI

/-! Edge paths generate the actual path homotopy groupoid of a finite
barycentric realization. -/
noncomputable section

open Set
namespace HyperbolicObstruction.FinitePolyhedron
variable {V : Type*} [Fintype V] [DecidableEq V] (K : AbstractSimplicialComplex V)

abbrev inFace (s : Finset V) : Set (Carrier K) := {x | x.val ∈ simplex s}

def inFaceHomeomorph {s : Finset V} (hs : s ∈ K.faces) : inFace K s ≃ₜ simplex s where
  toFun x := ⟨x.val.val,x.property⟩
  invFun x := ⟨⟨x.val,simplex_subset_carrier K hs x.property⟩,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

omit [DecidableEq V] in
lemma inFace_contractible {s : Finset V} (hs : s ∈ K.faces) : ContractibleSpace (inFace K s) := by
  obtain ⟨i,hi⟩ := (K.isRelLowerSet_faces hs).1
  have : Nonempty (simplex s) := ⟨⟨(vertex K i).val,vertex_mem_simplex K hi⟩⟩
  have : ContractibleSpace (simplex s) := (simplex_convex s).contractibleSpace ⟨(vertex K i).val,vertex_mem_simplex K hi⟩
  exact (inFaceHomeomorph K hs).contractibleSpace

omit [DecidableEq V] in
lemma homotopic_in_face {s : Finset V} (hs : s ∈ K.faces) {x y : Carrier K}
    (p q : Path x y) (hp : ∀ t, p t ∈ inFace K s) (hq : ∀ t, q t ∈ inFace K s) : p.Homotopic q := by
  have := inFace_contractible K hs
  exact PathInSet.homotopic (inFace K s) p q hp hq

omit [DecidableEq V] in
lemma straight_mem_face {s : Finset V} {x y : Carrier K} (h)
    (hx : x ∈ inFace K s) (hy : y ∈ inFace K s) (t) : straight K x y h t ∈ inFace K s :=
  (simplex_convex s).segment_subset hx hy
    (Path.range_segment x.val y.val ▸ mem_range_self t)

lemma positive_mem_face {s : Finset V} (x : Carrier K)
    (hx : x ∈ inFace K s) {a : V} (ha : x ∈ openStar K a) : a ∈ s := by
  by_contra hn
  have hp : 0 < x.val a := ha
  rw [hx.2.2 a hn] at hp
  exact lt_irrefl _ hp

lemma commonStar_edge (x : Carrier K) {a b : V}
    (ha : x ∈ openStar K a) (hb : x ∈ openStar K b) : {a,b} ∈ K.faces := by
  apply face_of_positive K x (by simp)
  intro i hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl <;> assumption

lemma radial_bridge (x : Carrier K) {a b : V}
    (ha : x ∈ openStar K a) (hb : x ∈ openStar K b) :
    ((starPath K a x ha).trans (starPath K b x hb).symm).Homotopic
      (edgePath K (commonStar_edge K x ha hb)) := by
  obtain ⟨s,hs,hxs⟩ := x.property.2.2
  have hx : x ∈ inFace K s := ⟨x.property.1,x.property.2.1,hxs⟩
  have hsa := vertex_mem_simplex K (positive_mem_face K x hx ha)
  have hsb := vertex_mem_simplex K (positive_mem_face K x hx hb)
  apply homotopic_in_face K hs
  · intro t
    have ht := mem_range_self (f := (starPath K a x ha).trans (starPath K b x hb).symm) t
    rw [Path.trans_range] at ht
    rcases ht with ⟨u,heq⟩|⟨u,heq⟩
    · rw [←heq]; exact straight_mem_face K _ hsa hx u
    · rw [←heq]
      change starPath K b x hb (unitInterval.symm u) ∈ inFace K s
      exact straight_mem_face K _ hsb hx _
  · intro t
    unfold edgePath facePath
    exact straight_mem_face K _ hsa hsb t

/-- A genuine finite vertex edge path. -/
inductive EdgeChain : V → V → Type _
  | nil (a) : EdgeChain a a
  | cons {a b c} (edge : {a,b} ∈ K.faces) (tail : EdgeChain b c) : EdgeChain a c

end HyperbolicObstruction.FinitePolyhedron
end

end OAI

end
end

section

@[expose] public section


namespace OAI

section


/-! Literal continuous gluing on locally finite closed covers. This is used for
cell-by-cell homotopies; it does not assume cell extensions exist. -/
noncomputable section
open scoped Topology unitInterval
namespace HyperbolicObstruction.ClosedCoverGluing
variable {J X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  (S : J → Set X) (φ : ∀ j, C(S j,Y))
  (agree : ∀ i j x (hi : x ∈ S i) (hj : x ∈ S j), φ i ⟨x,hi⟩ = φ j ⟨x,hj⟩)
  (cover : ⋃ j, S j = Set.univ) (closed : ∀ j, IsClosed (S j))
  (finite : LocallyFinite S)

/-- Gluing is with the actual source topology, not a replacement quotient. -/
def glue : C(X,Y) where
  toFun := Set.liftCover S (fun j => φ j) agree cover
  continuous_toFun := by
    apply finite.continuous cover closed
    intro j
    rw [continuousOn_iff_continuous_domRestrict]
    have he : (S j).domRestrict (Set.liftCover S (fun j => φ j) agree cover) = φ j := by
      funext x
      exact Set.liftCover_coe x
    rw [he]
    exact (φ j).continuous

@[simp] lemma glue_apply (j : J) (x : S j) :
    glue S φ agree cover closed finite x = φ j x := by
  change Set.liftCover S (fun j => φ j) agree cover x = φ j x
  exact Set.liftCover_coe x

lemma glue_eq (j : J) (x : X) (hx : x ∈ S j) :
    glue S φ agree cover closed finite x = φ j ⟨x,hx⟩ :=
  glue_apply S φ agree cover closed finite j ⟨x,hx⟩



end HyperbolicObstruction.ClosedCoverGluing
end
end

section

end

end OAI

end
end

section

@[expose] public section


namespace OAI

/-! A finite simplicial model of a literal finite polygon incidence system.
All edges are split three times, and every boundary occurrence has its own
collar vertex. Thus loops, repeated boundary vertices and parallel edges are
not silently identified. The carrier/homotopy comparison is a later theorem. -/
noncomputable section

namespace HyperbolicObstruction.FinitePolygonModel
open FinitePolyhedron

structure Data (V E C : Type*) where
  size : C → ℕ
  positive : ∀ c, 0 < size c
  start : E × Bool → V
  side : (c : C) → Fin (size c) → E × Bool
  closed : ∀ c i, start (side c (finRotate (size c) i)) =
    start ((side c i).1, !(side c i).2)

namespace Data
variable {V E C : Type*}
variable (P : Data V E C)

abbrev Position := (c : C) × (Fin (P.size c) × Fin 3)
abbrev GraphVertex := V ⊕ (E × Bool)
abbrev Vertex := GraphVertex (V := V) (E := E) ⊕ (C ⊕ P.Position)

abbrev graph (v : GraphVertex (V := V) (E := E)) : P.Vertex := .inl v
abbrev old (v : V) : P.Vertex := P.graph (.inl v)
abbrev mid (e : E) (b : Bool) : P.Vertex := P.graph (.inr (e,b))
abbrev apex (c : C) : P.Vertex := .inr (.inl c)
abbrev outer (q : P.Position) : P.Vertex := .inr (.inr q)

def next (q : P.Position) : P.Position :=
  ⟨q.1, if h : q.2.2.val = 2 then (finRotate (P.size q.1) q.2.1,0)
    else (q.2.1,⟨q.2.2.val+1,by omega⟩)⟩

lemma next_ne (q : P.Position) : P.next q ≠ q := by
  rcases q with ⟨c,i,j⟩
  intro h
  have hh := congrArg (fun a : P.Position => a.2.2.val) h
  simp only [Data.next] at hh
  split_ifs at hh with hj
  · change (0 : ℕ) = j.val at hh
    omega
  · change j.val + 1 = j.val at hh
    omega

/-- Start of one of the three subdivided segments of a signed old edge. -/
def dartStart (e : E × Bool) (j : Fin 3) : P.Vertex :=
  if j.val = 0 then P.old (P.start e)
  else if j.val = 1 then P.mid e.1 e.2 else P.mid e.1 (!e.2)

def base (q : P.Position) : P.Vertex := P.dartStart (P.side q.1 q.2.1) q.2.2

variable [DecidableEq V] [DecidableEq E] [DecidableEq C]

/-- The three positive graph segments. -/
def graphFace (e : E) (j : Fin 3) : Finset P.Vertex :=
  if j.val = 0 then {P.old (P.start (e,true)),P.mid e true}
  else if j.val = 1 then {P.mid e true,P.mid e false}
  else {P.mid e false,P.old (P.start (e,false))}

/-- Two simplices in each mapping-cylinder rectangle and one cap simplex. -/
def collarFace (q : P.Position) (j : Fin 3) : Finset P.Vertex :=
  if j.val = 0 then {P.outer q,P.base q,P.base (P.next q)}
  else if j.val = 1 then {P.outer q,P.outer (P.next q),P.base (P.next q)}
  else {P.outer q,P.outer (P.next q),P.apex q.1}

abbrev Facet := (E × Fin 3) ⊕ (P.Position × Fin 3)
def facet : P.Facet → Finset P.Vertex
  | .inl e => P.graphFace e.1 e.2
  | .inr q => P.collarFace q.1 q.2

def complex : AbstractSimplicialComplex P.Vertex where
  faces := {s | s.Nonempty ∧ (s.card ≤ 1 ∨ ∃ f : P.Facet, s ⊆ P.facet f)}
  isRelLowerSet_faces := by
    rintro s ⟨hs,h⟩
    refine ⟨hs,fun t hts ht => ⟨ht,?_⟩⟩
    rcases h with h|⟨f,hf⟩
    · exact Or.inl ((Finset.card_le_card hts).trans h)
    · exact Or.inr ⟨f,hts.trans hf⟩
  singleton_mem := fun v => ⟨Finset.singleton_nonempty v,Or.inl (by simp)⟩

lemma facet_face (f : P.Facet) : P.facet f ∈ P.complex.faces := by
  refine ⟨?_,Or.inr ⟨f,Finset.Subset.refl _⟩⟩
  cases f with
  | inl e => dsimp [facet,graphFace]; split_ifs <;> simp
  | inr q => dsimp [facet,collarFace]; split_ifs <;> simp


lemma edge_of_facet (f : P.Facet) {a b : P.Vertex} (ha : a ∈ P.facet f) (hb : b ∈ P.facet f) :
    {a,b} ∈ P.complex.faces := by
  refine ⟨by simp,Or.inr ⟨f,?_⟩⟩
  intro i hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl <;> assumption

variable [Fintype V] [Fintype E] [Fintype C]

lemma joined_of_facet (f : P.Facet) {a b : P.Vertex} (ha : a ∈ P.facet f) (hb : b ∈ P.facet f) :
    Joined (vertex P.complex a) (vertex P.complex b) :=
  vertex_joined_of_edge P.complex (P.edge_of_facet f ha hb)

lemma mid_joined_start (e : E) (b : Bool) :
    Joined (vertex P.complex (P.mid e b)) (vertex P.complex (P.old (P.start (e,b)))) := by
  cases b
  · exact P.joined_of_facet (.inl (e,2)) (by simp [facet,graphFace]) (by simp [facet,graphFace])
  · exact P.joined_of_facet (.inl (e,0)) (by simp [facet,graphFace]) (by simp [facet,graphFace])

lemma endpoints_joined (e : E) :
    Joined (vertex P.complex (P.old (P.start (e,true))))
      (vertex P.complex (P.old (P.start (e,false)))) :=
  (P.mid_joined_start e true).symm.trans
    ((P.joined_of_facet (.inl (e,1)) (by simp [facet,graphFace]) (by simp [facet,graphFace])).trans
      (P.mid_joined_start e false))

lemma outer_joined_base (q : P.Position) :
    Joined (vertex P.complex (P.outer q)) (vertex P.complex (P.base q)) :=
  P.joined_of_facet (.inr (q,0)) (by simp [facet,collarFace]) (by simp [facet,collarFace])

lemma apex_joined_outer (c : C) :
    Joined (vertex P.complex (P.apex c))
      (vertex P.complex (P.outer ⟨c,(⟨0,P.positive c⟩,0)⟩)) :=
  P.joined_of_facet (.inr (⟨c,(⟨0,P.positive c⟩,0)⟩,2))
    (by simp [facet,collarFace]) (by simp [facet,collarFace])

/-- Connectedness is reduced exactly to the old graph, not assumed for the
new carrier. -/
lemma pathConnected_of_graph (v : V)
    (h : ∀ w : V, Joined (vertex P.complex (P.old v)) (vertex P.complex (P.old w))) :
    PathConnectedSpace (Carrier P.complex) := by
  have hm : ∀ e b, Joined (vertex P.complex (P.old v)) (vertex P.complex (P.mid e b)) :=
    fun e b => (h (P.start (e,b))).trans (P.mid_joined_start e b).symm
  have hb : ∀ q, Joined (vertex P.complex (P.old v)) (vertex P.complex (P.base q)) := by
    intro q
    dsimp [base,dartStart]
    split_ifs
    · exact h _
    · exact hm _ _
    · exact hm _ _
  have ho : ∀ q, Joined (vertex P.complex (P.old v)) (vertex P.complex (P.outer q)) :=
    fun q => (hb q).trans (P.outer_joined_base q).symm
  apply pathConnected_of_vertex_connected P.complex (P.old v)
  rintro ((w|⟨e,b⟩)|(c|q))
  · exact h w
  · exact hm e b
  · exact (ho _).trans (P.apex_joined_outer c).symm
  · exact ho q

end Data
end HyperbolicObstruction.FinitePolygonModel
end

end OAI

end
end

section

@[expose] public section


namespace OAI

section


/-! A literal closed triangle is the compact quotient of a square collapsing
only its upper edge. Continuous face homotopies therefore descend with their
three prescribed edge tracks. -/
noncomputable section
open scoped Topology unitInterval
open Topology
namespace HyperbolicObstruction.TriangleSquare
abbrev Triangle := { coords : Fin 3 → ℝ | (∀ index, 0 ≤ coords index) ∧ ∑ index, coords index = 1 }

lemma sum_coords (z : Triangle) : z.val 0 + z.val 1 + z.val 2 = 1 := by
  simpa [Fin.sum_univ_succ,add_assoc] using z.property.2
lemma coord_le_one (z : Triangle) (i : Fin 3) : z.val i ≤ 1 := by
  have h := sum_coords z
  have h0 := z.property.1 0
  have h1 := z.property.1 1
  have h2 := z.property.1 2
  fin_cases i <;> dsimp <;> linarith

instance : CompactSpace Triangle := by
  refine isCompact_iff_compactSpace.mp
    (IsCompact.of_isClosed_subset
      (isCompact_Icc : IsCompact (Set.Icc (0 : Fin 3 → ℝ) 1)) ?_ ?_)
  · change IsClosed ({ coords : Fin 3 → ℝ | ∀ index, 0 ≤ coords index } ∩
      { coords | ∑ index, coords index = 1 })
    apply IsClosed.inter
    · rw [Set.ofPred_forall]
      exact isClosed_iInter (fun index => isClosed_le continuous_const (continuous_apply index))
    · exact isClosed_eq (by fun_prop) continuous_const
  · intro coords property
    exact ⟨property.1, fun index => coord_le_one ⟨coords, property⟩ index⟩

def quotient : C(I × I,Triangle) where
  toFun z := ⟨![(1-(z.2:ℝ))*(1-(z.1:ℝ)),(1-(z.2:ℝ))*(z.1:ℝ),(z.2:ℝ)],by
    constructor
    · intro i; fin_cases i <;> dsimp
      · exact mul_nonneg (sub_nonneg.mpr z.2.property.2) (sub_nonneg.mpr z.1.property.2)
      · exact mul_nonneg (sub_nonneg.mpr z.2.property.2) z.1.property.1
      · exact z.2.property.1
    · simp [Fin.sum_univ_succ]; ring⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i <;> dsimp <;> fun_prop

@[simp] lemma quotient_zero (x : I) : (quotient (x,0)).val = ![1-(x:ℝ),(x:ℝ),0] := by
  ext i; fin_cases i <;> simp [quotient]
@[simp] lemma quotient_left (y : I) : (quotient (0,y)).val = ![1-(y:ℝ),0,(y:ℝ)] := by
  ext i; fin_cases i <;> simp [quotient]
@[simp] lemma quotient_right (y : I) : (quotient (1,y)).val = ![0,1-(y:ℝ),(y:ℝ)] := by
  ext i; fin_cases i <;> simp [quotient]
@[simp] lemma quotient_one (x : I) : quotient (x,1) = quotient (0,1) := by
  apply Subtype.ext; ext i; fin_cases i <;> simp [quotient]

lemma quotient_surjective : Function.Surjective quotient := by
  intro z
  let y : I := ⟨z.val 2,z.property.1 2,coord_le_one z 2⟩
  have hs := sum_coords z
  by_cases hy : z.val 2 = 1
  · have hz0 : z.val 0 = 0 := by linarith [z.property.1 0,z.property.1 1]
    have hz1 : z.val 1 = 0 := by linarith [z.property.1 0,z.property.1 1]
    refine ⟨(0,1),?_⟩
    apply Subtype.ext; ext i; fin_cases i <;> simp [quotient,hz0,hz1,hy]
  · have hp : 0 < 1-z.val 2 := sub_pos.mpr (lt_of_le_of_ne (coord_le_one z 2) hy)
    let x : I := ⟨z.val 1/(1-z.val 2),div_nonneg (z.property.1 1) hp.le,
      (div_le_one hp).mpr (by linarith [z.property.1 0])⟩
    have hx : (1-z.val 2)*(x:ℝ) = z.val 1 := by
      dsimp [x]; field_simp
    refine ⟨(x,y),?_⟩
    apply Subtype.ext
    ext i; fin_cases i <;> dsimp [quotient,y]
    · nlinarith
    · exact hx

lemma quotient_fiber {z z' : I × I} (h : quotient z = quotient z') :
    z.2 = z'.2 ∧ (z.1 = z'.1 ∨ z.2 = 1) := by
  have hy : z.2 = z'.2 := Subtype.ext (congrArg (fun p : Triangle => p.val 2) h)
  refine ⟨hy,?_⟩
  by_cases h1 : z.2 = 1
  · exact Or.inr h1
  left
  have hh := congrArg (fun p : Triangle => p.val 1) h
  change (1-(z.2:ℝ))*(z.1:ℝ) = (1-(z'.2:ℝ))*(z'.1:ℝ) at hh
  rw [←hy] at hh
  apply Subtype.ext
  exact (mul_left_cancel₀ (by intro he; exact h1 (Subtype.ext (by change (z.2:ℝ) = 1; linarith)))) hh


variable {T X : Type*} [TopologicalSpace T] [TopologicalSpace X]
def paramQuotient : C(T × (I × I),T × Triangle) := (ContinuousMap.id T).prodMap quotient
lemma paramQuotient_surjective : Function.Surjective (paramQuotient (T := T)) := by
  rintro ⟨t,z⟩
  obtain ⟨w,rfl⟩ := quotient_surjective z
  exact ⟨(t,w),rfl⟩
lemma paramQuotient_isQuotientMap [CompactSpace T] [T2Space T] :
    IsQuotientMap (paramQuotient (T := T)) :=
  paramQuotient.continuous.isClosedMap.isQuotientMap paramQuotient.continuous paramQuotient_surjective

variable (F : C(T × (I × I),X)) (ht : ∀ t x, F (t,(x,1)) = F (t,(0,1)))
include ht in
lemma fiber_constant (t : T) {z z' : I × I} (h : quotient z = quotient z') : F (t,z) = F (t,z') := by
  obtain ⟨hy,hx|h1⟩ := quotient_fiber h
  · exact congrArg F (Prod.ext rfl (Prod.ext hx hy))
  · have h1' : z'.2 = 1 := hy.symm.trans h1
    calc F (t,z) = F (t,(z.1,1)) := by rw [←h1]
         _ = F (t,(0,1)) := ht _ _
         _ = F (t,(z'.1,1)) := (ht _ _).symm
         _ = F (t,z') := by rw [←h1']

variable [CompactSpace T] [T2Space T]

def descend : C(T × Triangle,X) where
  toFun tz := F (tz.1,(quotient_surjective tz.2).choose)
  continuous_toFun := by
    apply paramQuotient_isQuotientMap.continuous_iff.mpr
    convert F.continuous using 1
    funext tz
    exact fiber_constant F ht tz.1 (quotient_surjective (quotient tz.2)).choose_spec

@[simp] lemma descend_quotient (t : T) (z : I × I) : descend F ht (t,quotient z) = F (t,z) :=
  fiber_constant F ht t (quotient_surjective (quotient z)).choose_spec

end HyperbolicObstruction.TriangleSquare
end
end

section

end

end OAI

end
end

section

@[expose] public section


namespace OAI

section


/-! Explicit finite simplex coordinates, with the actual barycentric subspace
topology. No CW coordinate comparison is assumed. -/
noncomputable section
open scoped Topology
namespace HyperbolicObstruction.FinitePolyhedron
variable {V : Type*} [DecidableEq V] {n : ℕ}

def barycentric (e : Fin n → V) (z : Fin n → ℝ) : V → ℝ := fun j =>
  ∑ i, if e i = j then z i else 0

lemma barycentric_continuous (e : Fin n → V) : Continuous (barycentric e) := by
  apply continuous_pi
  intro j
  unfold barycentric
  apply continuous_finsetSum
  intro i hi
  split_ifs <;> fun_prop

lemma barycentric_off {e : Fin n → V} (z : Fin n → ℝ) {j : V}
    (hj : j ∉ Finset.univ.image e) : barycentric e z j = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro i hi
  exact if_neg (fun h => hj (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,h⟩))

variable [Fintype V]

lemma barycentric_sum (e : Fin n → V) (z : Fin n → ℝ) :
    ∑ j, barycentric e z j = ∑ i, z i := by
  simp [barycentric,Finset.sum_comm]

lemma barycentric_mem (e : Fin n → V)
    (z : {weights : Fin n → ℝ // (∀ index, 0 ≤ weights index) ∧ ∑ index, weights index = 1}) :
    barycentric e z ∈ simplex (Finset.univ.image e) := by
  refine ⟨fun j => Finset.sum_nonneg (fun i hi => ?_),?_,?_⟩
  · split_ifs <;> first | exact z.property.1 i | exact le_refl 0
  · exact (barycentric_sum e z).trans z.property.2
  · exact fun j hj => barycentric_off z.val hj



variable (K : AbstractSimplicialComplex V)
/-- The closed simplex in the carrier and its ambient barycentric subtype
carry exactly the same topology. -/
def closedSimplexHomeomorph {s : Finset V} (hs : s ∈ K.faces) :
    simplex s ≃ₜ {x : Carrier K // x.val ∈ simplex s} where
  toFun x := ⟨⟨x.val,simplex_subset_carrier K hs x.property⟩,x.property⟩
  invFun x := ⟨x.val.val,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

end HyperbolicObstruction.FinitePolyhedron
end
end

section

end

end OAI

end
end

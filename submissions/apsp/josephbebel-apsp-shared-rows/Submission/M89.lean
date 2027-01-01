module

public import Mathlib
public import Submission.M40
public import Submission.M76
public import Submission.M80
set_option autoImplicit true
set_option maxHeartbeats 800000


-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/PictureTriangulation.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/PictureTriangulationEuler.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/PictureStarGraph.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/CyclicTriangleBoundary.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/CyclicTriangleCochains.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/LoopSpaceReversal.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

section

@[expose] public section


namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*}
namespace PictureMap
variable (M : PictureMap D)

/-- Three individually indexed sides for each old side: its old edge, and
two radii to the new center of the old face. This is literal face starring. -/
abbrev StarDart (D : Type*) := D ⊕ (D ⊕ D)

def starFace : Perm (StarDart D) where
  toFun := fun x => match x with
    | .inl x => .inr (.inl x)
    | .inr (.inl x) => .inr (.inr x)
    | .inr (.inr x) => .inl x
  invFun := fun x => match x with
    | .inl x => .inr (.inr x)
    | .inr (.inl x) => .inl x
    | .inr (.inr x) => .inr (.inl x)
  left_inv := by rintro (x | (x | x)) <;> rfl
  right_inv := by rintro (x | (x | x)) <;> rfl

def starEdgeFun : StarDart D → StarDart D
  | .inl x => .inl (M.edge x)
  | .inr (.inl x) => .inr (.inr (M.face x))
  | .inr (.inr x) => .inr (.inl (M.face⁻¹ x))

lemma starEdge_sq (x : StarDart D) : M.starEdgeFun (M.starEdgeFun x) = x := by
  rcases x with x | (x | x) <;> simp only [starEdgeFun,M.edge_edge,Perm.inv_def,
    Equiv.symm_apply_apply,Equiv.apply_symm_apply]

def starEdge : Perm (StarDart D) where
  toFun := M.starEdgeFun
  invFun := M.starEdgeFun
  left_inv := M.starEdge_sq
  right_inv := M.starEdge_sq

/-- A triangular rotation system obtained by starring every face; old edge
copies are preserved, and each old face has a distinct new center. -/
def triangulation : PictureMap (StarDart D) where
  face := starFace
  edge := M.starEdge
  edge_sq := by ext x; exact M.starEdge_sq x
  edge_ne := by
    rintro (x | (x | x)) h
    · exact M.edge_ne x (Sum.inl.inj h)
    · exact Sum.inr_ne_inl (Sum.inr.inj h)
    · exact Sum.inl_ne_inr (Sum.inr.inj h)

@[simp] lemma triangulation_face_left (x : D) :
    M.triangulation.face (.inl x) = .inr (.inl x) := rfl
@[simp] lemma triangulation_face_middle (x : D) :
    M.triangulation.face (.inr (.inl x)) = .inr (.inr x) := rfl
@[simp] lemma triangulation_face_right (x : D) :
    M.triangulation.face (.inr (.inr x)) = .inl x := rfl
@[simp] lemma triangulation_vertex_left (x : D) :
    M.triangulation.vertex (.inl x) = .inr (.inl (M.edge x)) := rfl
@[simp] lemma triangulation_vertex_middle (x : D) :
    M.triangulation.vertex (.inr (.inl x)) = .inl (M.face x) := rfl
@[simp] lemma triangulation_vertex_right (x : D) :
    M.triangulation.vertex (.inr (.inr x)) = .inr (.inr (M.face⁻¹ x)) := rfl

def starIndex : StarDart D → D := Sum.elim id (Sum.elim id id)

lemma star_face_to_left (x : StarDart D) :
    M.triangulation.face.SameCycle x (.inl (starIndex x)) := by
  rcases x with x | (x | x)
  · exact SameCycle.rfl
  · exact (SameCycle.rfl (x := Sum.inl x)).apply_left
  · exact (SameCycle.rfl (x := Sum.inr (Sum.inr x))).apply_right

lemma triangulation_face_cycle (x y : StarDart D) :
    M.triangulation.face.SameCycle x y ↔ starIndex x = starIndex y := by
  constructor
  · intro h
    apply sameCycle_one.mp (semiconj_perm_sameCycle
      (t := (1 : Perm D)) (j := starIndex) ?_ h)
    rintro (z | (z | z)) <;> rfl
  · intro h
    exact (M.star_face_to_left x).trans (by rw [h]; exact (M.star_face_to_left y).symm)

variable [DecidableEq D] [Fintype D]

lemma triangulation_face_cycles : cycles M.triangulation.face = (Fintype.card D : ℤ) := by
  rw [cycles_eq_card_classes,card_quotient_of_classifier _ starIndex M.triangulation_face_cycle ?_]
  · rw [Nat.card_eq_fintype_card]
  · intro x; exact ⟨.inl x,rfl⟩

/-- All new faces have exactly three sides, including when the old map had
loops, multiple edges, or monogons. -/
lemma triangulation_face_degree (x : StarDart D) :
    Fintype.card {y : StarDart D // M.triangulation.face.SameCycle x y} = 3 := by
  rw [Fintype.card_of_subtype
    ({.inl (starIndex x),.inr (.inl (starIndex x)),.inr (.inr (starIndex x))} : Finset (StarDart D))
    (by
      rintro (y | (y | y)) <;> rw [M.triangulation_face_cycle] <;>
        simp [starIndex,eq_comm])]
  simp

end PictureMap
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
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]
namespace PictureMap
variable (M : PictureMap D)

omit [DecidableEq D] in
lemma star_vertex_lift : SameCycle.setoid M.vertex ≤
    Setoid.comap Sum.inl (SameCycle.setoid M.triangulation.vertex) := by
  apply sameCycle_le_of_apply
  intro x
  have h : M.triangulation.vertex.SameCycle (.inl x)
      (M.triangulation.vertex (M.triangulation.vertex (.inl x))) :=
    SameCycle.rfl.apply_right.apply_right
  rw [M.triangulation_vertex_left,M.triangulation_vertex_middle] at h
  exact h

omit [DecidableEq D] [Fintype D] in
lemma star_center_lift {x y : D} (h : M.face.SameCycle x y) :
    M.triangulation.vertex.SameCycle (.inr (.inr x)) (.inr (.inr y)) :=
  semiconj_perm_sameCycle (f := M.face⁻¹) (t := M.triangulation.vertex)
    (j := fun x => Sum.inr (Sum.inr x)) (fun _ => rfl) h.inv

/-- The new vertices are exactly the old vertices plus the separate centers
of the old faces. This retains all original vertex identifications. -/
def starVertexClass : StarDart D → M.GraphVertex ⊕ Quotient (SameCycle.setoid M.face)
  | .inl x => .inl (M.vertexClass x)
  | .inr (.inl x) => .inl (M.vertexClass (M.face x))
  | .inr (.inr x) => .inr (Quotient.mk _ x)

omit [DecidableEq D] [Fintype D] in
lemma starVertexClass_step (z : StarDart D) :
    M.starVertexClass (M.triangulation.vertex z) = M.starVertexClass z := by
  rcases z with z | (z | z)
  · change Sum.inl (M.vertexClass (M.vertex z)) = Sum.inl (M.vertexClass z)
    exact congrArg Sum.inl (Quotient.sound SameCycle.rfl.apply_left)
  · rfl
  · change Sum.inr (Quotient.mk (SameCycle.setoid M.face) (M.face⁻¹ z)) =
      Sum.inr (Quotient.mk (SameCycle.setoid M.face) z)
    exact congrArg Sum.inr (Quotient.sound SameCycle.rfl.symm_apply_left)

omit [DecidableEq D] in
lemma star_vertex_cycle (x y : StarDart D) :
    M.triangulation.vertex.SameCycle x y ↔ M.starVertexClass x = M.starVertexClass y := by
  constructor
  · intro h
    exact sameCycle_one.mp (semiconj_perm_sameCycle (t := (1 : Perm (M.GraphVertex ⊕ Quotient (SameCycle.setoid M.face))))
      (j := M.starVertexClass) M.starVertexClass_step h)
  · rcases x with x | (x | x) <;> rcases y with y | (y | y)
    · intro h; exact M.star_vertex_lift (Quotient.exact (Sum.inl.inj h))
    · intro h
      have hh := M.star_vertex_lift (Quotient.exact (Sum.inl.inj h))
      change M.triangulation.vertex.SameCycle (.inl x)
        (M.triangulation.vertex (.inr (.inl y))) at hh
      exact hh.of_apply_right
    · intro h; exact False.elim (Sum.inl_ne_inr h)
    · intro h
      have hh := M.star_vertex_lift (Quotient.exact (Sum.inl.inj h))
      change M.triangulation.vertex.SameCycle
        (M.triangulation.vertex (.inr (.inl x))) (.inl y) at hh
      exact hh.of_apply_left
    · intro h
      have hh := M.star_vertex_lift (Quotient.exact (Sum.inl.inj h))
      change M.triangulation.vertex.SameCycle
        (M.triangulation.vertex (.inr (.inl x)))
        (M.triangulation.vertex (.inr (.inl y))) at hh
      exact hh.of_apply_left.of_apply_right
    · intro h; exact False.elim (Sum.inl_ne_inr h)
    · intro h; exact False.elim (Sum.inr_ne_inl h)
    · intro h; exact False.elim (Sum.inr_ne_inl h)
    · intro h; exact M.star_center_lift (Quotient.exact (Sum.inr.inj h))

omit [DecidableEq D] [Fintype D] in
lemma starVertexClass_surjective : Function.Surjective M.starVertexClass := by
  intro z
  rcases z with z | z
  · obtain ⟨x,rfl⟩ := Quotient.exists_rep z
    exact ⟨.inl x,rfl⟩
  · obtain ⟨x,rfl⟩ := Quotient.exists_rep z
    exact ⟨.inr (.inr x),rfl⟩

lemma triangulation_vertex_cycles : cycles M.triangulation.vertex = cycles M.vertex + cycles M.face := by
  rw [cycles_eq_card_classes,
    card_quotient_of_classifier _ M.starVertexClass M.star_vertex_cycle M.starVertexClass_surjective,
    Nat.card_sum,Nat.cast_add,← cycles_eq_card_classes,← cycles_eq_card_classes]

omit [DecidableEq D] in
lemma star_components_lift : M.components ≤ Setoid.comap Sum.inl M.triangulation.components := by
  apply M.components_le
  · intro x
    apply M.triangulation.components.trans'
      (M.triangulation.face_le_components
        (show M.triangulation.face.SameCycle (.inl x) (.inr (.inl x)) from SameCycle.rfl.apply_right))
    exact M.triangulation.vertex_le_components
      (show M.triangulation.vertex.SameCycle (.inr (.inl x)) (.inl (M.face x)) from SameCycle.rfl.apply_right)
  · intro x
    exact M.triangulation.edge_le_components
      (show M.triangulation.edge.SameCycle (.inl x) (.inl (M.edge x)) from SameCycle.rfl.apply_right)

def starComponent (x : StarDart D) : Quotient M.components :=
  Quotient.mk M.components (starIndex x)

omit [DecidableEq D] in
lemma star_components (x y : StarDart D) :
    M.triangulation.components x y ↔ M.starComponent x = M.starComponent y := by
  have hle : M.triangulation.components ≤ Setoid.ker M.starComponent := by
    apply M.triangulation.components_le
    · rintro (z | (z | z)) <;> rfl
    · rintro (z | (z | z))
      · exact Quotient.sound (M.edge_le_components SameCycle.rfl.apply_right)
      · exact Quotient.sound (M.face_le_components SameCycle.rfl.apply_right)
      · exact Quotient.sound (M.face_le_components SameCycle.rfl.symm_apply_right)
  refine ⟨fun h => hle h,?_⟩
  intro h
  exact M.triangulation.components.trans'
    (M.triangulation.face_le_components (M.star_face_to_left x))
    (M.triangulation.components.trans'
      (M.star_components_lift (Quotient.exact h))
      (M.triangulation.face_le_components (M.star_face_to_left y).symm))

omit [DecidableEq D] in
lemma triangulation_components_card : Nat.card (Quotient M.triangulation.components) =
    Nat.card (Quotient M.components) := by
  apply card_quotient_of_classifier _ M.starComponent M.star_components
  intro z
  obtain ⟨x,rfl⟩ := Quotient.exists_rep z
  exact ⟨.inl x,rfl⟩

lemma triangulation_euler : M.triangulation.euler = M.euler := by
  obtain ⟨k,hk⟩ := M.card_darts_even
  rw [euler,euler,M.triangulation_vertex_cycles,M.triangulation_face_cycles]
  change cycles M.vertex + cycles M.face + (Fintype.card D : ℤ) -
    (Fintype.card (D ⊕ (D ⊕ D)) : ℤ) / 2 = _
  rw [Fintype.card_sum,Fintype.card_sum,Nat.cast_add,Nat.cast_add]
  omega

/-- Literal face starring preserves genus zero and connected-component count;
its dual is therefore a genuine degree-three genus-zero ribbon graph. -/
theorem triangulation_genusZero (h : M.GenusZero) : M.triangulation.GenusZero := by
  change M.triangulation.euler = 2*(Nat.card (Quotient M.triangulation.components) : ℤ)
  rw [M.triangulation_euler,M.triangulation_components_card]
  exact h

end PictureMap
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
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]
variable (M : PictureMap D)

def starOldVertex : M.GraphVertex → M.triangulation.GraphVertex :=
  Quotient.map Sum.inl (fun _ _ h => M.star_vertex_lift h)


omit [DecidableEq D] in
lemma starOldVertex_injective : Function.Injective M.starOldVertex := by
  intro v w
  induction v using Quotient.inductionOn with | _ x =>
    induction w using Quotient.inductionOn with | _ y =>
      intro h
      have hh := (M.star_vertex_cycle (.inl x) (.inl y)).mp (Quotient.exact h)
      exact Sum.inl.inj hh

def starOldHom : M.underlyingGraph →g M.triangulation.underlyingGraph where
  toFun := M.starOldVertex
  map_rel' := by
    intro v w h
    obtain ⟨hne,x,rfl,rfl⟩ := h
    exact ⟨fun he => hne (M.starOldVertex_injective he),.inl x,rfl,rfl⟩

omit [DecidableEq D] in
lemma triangulation_connected (hc : M.underlyingGraph.Connected) :
    M.triangulation.underlyingGraph.Connected := by
  have : Nonempty M.triangulation.GraphVertex := by
    obtain ⟨v⟩ := hc.nonempty
    exact ⟨M.starOldVertex v⟩
  apply SimpleGraph.Connected.mk
  intro v w
  induction v using Quotient.inductionOn with | _ x =>
    induction w using Quotient.inductionOn with | _ y =>
      apply (M.triangulation.underlying_reachable_iff x y).mpr
      apply (M.star_components x y).mpr
      exact Quotient.sound ((M.underlying_reachable_iff _ _).mp (hc _ _))

end HyperbolicObstruction.PictureSwitch.PictureMap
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


/-! Integral boundary elimination for a collared fan triangulation of a
polygon. Independent lifted polygons may index `C`; there is no finite-cover
or coefficient-identification assumption. This is chain algebra, not a claim
of topological Hurewicz or cellular approximation. -/
noncomputable section
namespace HyperbolicObstruction.CyclicTriangleBoundary
attribute [local instance] Classical.propDecidable
variable {C A : Type*} (size : C → ℕ) (pos : ∀ c, 0 < size c)
abbrev Corner := (c : C) × Fin (size c)
abbrev Triangle := Corner size × Fin 3

def next (q : Corner size) : Corner size := ⟨q.1,finRotate _ q.2⟩
def first (c : C) : Triangle size := (⟨c,⟨0,pos c⟩⟩,0)








variable (edge : Corner size → A →₀ ℤ)

def polygonBoundary (c : C) : A →₀ ℤ := ∑ i, edge ⟨c,i⟩



/-- The previous boundary occurrence, within the same independent polygon. -/
def prev (q : Corner size) : Corner size := ⟨q.1,(finRotate _).symm q.2⟩

@[simp] lemma prev_next (q : Corner size) : prev size (next size q) = q := by
  rcases q with ⟨c,i⟩
  exact congrArg (fun j : Fin (size c) => (⟨c,j⟩ : Corner size))
    ((finRotate (size c)).symm_apply_apply i)
@[simp] lemma next_prev (q : Corner size) : next size (prev size q) = q := by
  rcases q with ⟨c,i⟩
  exact congrArg (fun j : Fin (size c) => (⟨c,j⟩ : Corner size))
    ((finRotate (size c)).apply_symm_apply i)



end HyperbolicObstruction.CyclicTriangleBoundary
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


/-! Explicit obstruction cochains for every individual collared-fan triangle. -/
noncomputable section
namespace HyperbolicObstruction.CyclicTriangleBoundary
attribute [local instance] Classical.propDecidable
variable {B : Type*} [AddCommGroup B]



variable {C E : Type*} (size : C → ℕ) (pos : ∀ c, 0 < size c)
  (edge : Corner size → E →₀ ℤ) (weight : Triangle size → B)
  (L : (E →₀ ℤ) →ₗ[ℤ] B)
  (hL : ∀ c, L (polygonBoundary size edge c) = ∑ i : Fin (size c), ∑ j : Fin 3, weight (⟨c,i⟩,j))





end HyperbolicObstruction.CyclicTriangleBoundary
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

/-! Reversing the spatial coordinate of an actual two-loop negates its genuine
fundamental class in the compact-open loop space. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.LoopSpaceReversal
variable {X : Type*} [TopologicalSpace X] (b : X)
local notation "e" => (Path.refl b)
local notation "Q" => Path.Homotopic.Quotient.mk

def reverse (u : Path e e) : Path e e :=
  (u.map Path.continuous_symm).cast Path.refl_symm.symm Path.refl_symm.symm

@[simp] lemma reverse_apply (u : Path e e) (t s : I) : reverse b u t s = u t (unitInterval.symm s) := rfl



end HyperbolicObstruction.LoopSpaceReversal
end

end OAI

end
end

module

public import Mathlib
public import Submission.M26
public import Submission.M37
public import Submission.M39
public import Submission.M40
public import Submission.M58
public import Submission.M76
public meta import Submission.M8
public import Submission.M80
public import Submission.M92
set_option autoImplicit true
set_option maxHeartbeats 800000


-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/PictureDual.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/PairingTreeCotree.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/SubpairingTree.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/TreeSubpairingLift.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/SubpairingCopies.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/SubpairingDarts.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/PictureBoundaryHull.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/PictureCotreeColor.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/PictureCotreeTree.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/PictureOutsideColor.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/PictureFaceCorners.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/PictureRadiusSeparator.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/PictureBFSSeparator.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/PictureRootSeparator.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/PictureSqrtSeparator.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/Selection.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/IntegralCellularBoundary.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/Polygons.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/FinitePolygonVoltage.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/EdgeContraction.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/NormPatch.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/SpectralMetricLimit.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/MidpointTower/GeodesicExtensionUnion.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

section

@[expose] public section


namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
namespace PictureMap
variable {D : Type*} (P : PictureMap D)

/-- Literal rotation-system duality: faces and vertices exchange, while
individual edge-side copies and their pairing are unchanged. -/
def dual : PictureMap D where
  face := P.vertex
  edge := P.edge
  edge_sq := P.edge_sq
  edge_ne := P.edge_ne

@[simp] lemma dual_edge : P.dual.edge = P.edge := rfl
@[simp] lemma dual_face : P.dual.face = P.vertex := rfl
@[simp] lemma dual_vertex : P.dual.vertex = P.face := by
  change (P.face * P.edge) * P.edge = P.face
  rw [mul_assoc,P.edge_sq,mul_one]
@[simp] lemma dual_dual : P.dual.dual = P := by
  cases P
  simp only [dual,vertex,mul_assoc]
  congr 1
  rename_i f e hs hn
  rw [hs,mul_one]

variable [Fintype D]

lemma dual_components : P.dual.components = P.components := by
  apply le_antisymm
  · apply P.dual.components_le
    · intro x
      exact P.vertex_le_components (SameCycle.rfl.apply_right)
    · intro x
      exact P.edge_le_components (SameCycle.rfl.apply_right)
  · apply P.components_le
    · intro x
      apply P.dual.vertex_le_components
      rw [P.dual_vertex]
      exact SameCycle.rfl.apply_right
    · intro x
      exact P.dual.edge_le_components (SameCycle.rfl.apply_right)

variable [DecidableEq D]

@[simp] lemma dual_euler : P.dual.euler = P.euler := by
  simp only [euler,dual_vertex,dual_face]
  omega

lemma dual_genusZero (h : P.GenusZero) : P.dual.GenusZero := by
  change P.dual.euler = 2 * (Nat.card (Quotient P.dual.components) : ℤ)
  rw [P.dual_euler,P.dual_components]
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
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]

namespace PictureMap
variable (M : PictureMap D)

omit [DecidableEq D] in
lemma subpairing_components_le (q : Perm D) (hq : ∀ x, q x = x ∨ q x = M.edge x) :
    SameCycle.setoid M.vertex ⊔ SameCycle.setoid q ≤ M.components := by
  apply sup_le M.vertex_le_components
  apply sameCycle_le_of_apply
  intro x
  rcases hq x with hx | hx
  · rw [hx]
  · rw [hx]; exact M.edge_le_components SameCycle.rfl.apply_right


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
variable {D : Type*} [DecidableEq D] [Fintype D] [Nonempty D]

omit [DecidableEq D] [Fintype D] in
lemma card_quotient_top_one : Nat.card (Quotient (⊤ : Setoid D)) = 1 := by
  apply Nat.card_eq_one_iff_unique.mpr
  constructor
  · constructor
    intro a b
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    exact Quotient.sound trivial
  · exact ⟨Quotient.mk _ (Classical.arbitrary D)⟩

namespace PictureMap
variable (M : PictureMap D)

/-- A literal one-boundary spanning subpairing of a connected genus-zero
map is a tree on the actual rotation vertices. This also rules out retained
loops and duplicate edges: the edge-count bound and connectivity force equality. -/
theorem subpairing_isTree (hG : M.GenusZero) (q : Perm D)
    (hsub : ∀ x, q x = x ∨ q x = M.edge x)
    (hspan : SameCycle.setoid M.vertex ⊔ SameCycle.setoid q = ⊤)
    (hboundary : cycles (M.vertex*q) = 1) :
    (M.subpairingGraph q (M.subpairing_sq q hsub)).IsTree := by
  have hconn := M.subpairing_connected q (M.subpairing_sq q hsub) hspan
  obtain ⟨l,hl,hn,hpairs⟩ := involution_pairs q (M.subpairing_sq q hsub)
  have hedge := M.subpairing_edge_card_le q (M.subpairing_sq q hsub) l hl
    (fun ab hab => (hpairs ab hab).2)
  have heuler := M.subpairing_euler q hsub hG
  rw [hspan,card_quotient_top_one,hboundary,cycles_eq_card_classes] at heuler
  change (Nat.card M.GraphVertex : ℤ) + 1 - (q.support.card : ℤ)/2 = 2 at heuler
  have hnZ : (q.support.card : ℤ) = 2*(l.length : ℤ) := by exact_mod_cast hn.symm
  have hdiv : (q.support.card : ℤ)/2 = (l.length : ℤ) := by
    rw [hnZ]
    omega
  rw [hdiv] at heuler
  have hv : Nat.card M.GraphVertex = l.length+1 := by
    have hh : (Nat.card M.GraphVertex : ℤ) = (l.length : ℤ)+1 := by linarith
    exact_mod_cast hh
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨hconn,?_⟩
  have hlo := hconn.card_vert_le_card_edgeSet_add_one
  omega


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
variable {D : Type*} [DecidableEq D] [Fintype D] [Nonempty D]
variable (M : PictureMap D)

/-- Every spanning tree of the actual underlying graph lifts to a genuine
one-boundary dart subpairing. Kruskal is applied ONLY to actual copies of
its own edges; connectedness then forces equality with the selected tree.
This permits a shortest-path tree, rather than an arbitrary-radius tree. -/
theorem lift_spanning_tree (T : SimpleGraph M.GraphVertex)
    (hle : T ≤ M.underlyingGraph) (hT : T.IsTree) :
    ∃ q : Perm D, ∃ hq : ∀ x, q x = x ∨ q x = M.edge x,
      SameCycle.setoid M.vertex ⊔ SameCycle.setoid q = ⊤ ∧
      cycles (M.vertex*q) = 1 ∧
      M.subpairingGraph q (M.subpairing_sq q hq) = T := by
  let p := M.graphPairing T
  have hp := M.graphPairing_sub T
  have hpg := M.graphPairing_graph T hle
  have hspan := M.subpairing_span_of_connected p (M.subpairing_sq p hp)
    (hpg ▸ hT.connected)
  obtain ⟨l,hl,hn,hpairs⟩ := involution_pairs p (M.subpairing_sq p hp)
  let t := forestEdges (SameCycle.setoid M.vertex) l
  let q := swaps t
  have hmem : ∀ ab ∈ l, M.edge ab.1 = ab.2 := by
    intro ab hab
    rcases hp ab.1 with he | he
    · exact ((hpairs ab hab).1 (he.symm.trans (hpairs ab hab).2)).elim
    · exact he.symm.trans (hpairs ab hab).2
  have hq := M.swaps_subpairing t (fun ab hab => hmem ab ((forestEdges_sublist _ l).subset hab))
  have hjoin : joins (SameCycle.setoid M.vertex) l = ⊤ :=
    (joins_pairing M.vertex p l hl (fun ab hab => (hpairs ab hab).2)).trans hspan
  have hb : cycles (M.vertex*q) = 1 := by
    have hc := forestEdges_cycles M.vertex (SameCycle.setoid M.vertex) le_rfl l
    have hd := forestEdges_card (SameCycle.setoid M.vertex) l
    rw [hjoin,card_quotient_top_one,← cycles_eq_card_classes] at hd
    change cycles (M.vertex*q) = _ at hc
    omega
  have hqs : SameCycle.setoid M.vertex ⊔ SameCycle.setoid q = ⊤ := by
    have hs : SameCycle.setoid (M.vertex*q) = ⊤ := by
      apply setoid_eq_of_card_eq le_top
      rw [cycles_eq_card_classes] at hb
      have hc : Nat.card (Quotient (SameCycle.setoid (M.vertex*q))) = 1 := by exact_mod_cast hb
      exact hc.trans card_quotient_top_one.symm
    exact top_unique (hs ▸ sameCycle_mul_le (p := M.vertex) (q := q) le_sup_left le_sup_right)
  let Q := M.subpairingGraph q (M.subpairing_sq q hq)
  have hQT : Q ≤ T := by
    rintro v w ⟨hne,x,rfl,rfl⟩
    have hx : q x ≠ x := fun he => hne (congrArg M.vertexClass he.symm)
    have hqx : q x = M.edge x := (hq x).resolve_left hx
    rw [hqx]
    have hex : ∃ ab ∈ t, x = ab.1 ∨ x = ab.2 := by
      by_contra hh
      push Not at hh
      exact hx (swaps_fix_of_outside t x hh)
    obtain ⟨ab,hab,ha | ha⟩ := hex
    all_goals
      have habl := (forestEdges_sublist _ l).subset hab
      have hpab := (hpairs ab habl).2
      have ht : T.Adj (M.vertexClass ab.1) (M.vertexClass ab.2) := by
        rw [show p ab.1 = if T.Adj (M.vertexClass ab.1) (M.vertexClass (M.edge ab.1))
          then M.edge ab.1 else ab.1 from rfl] at hpab
        split_ifs at hpab with hadj
        · rwa [hpab] at hadj
        · exact ((hpairs ab habl).1 hpab).elim
    · simpa only [ha,hmem ab habl] using ht
    · have haedge : M.edge ab.2 = ab.1 := by rw [← hmem ab habl,M.edge_edge]
      simpa only [ha,haedge] using ht.symm
  have hQc : Q.Connected := M.subpairing_connected q (M.subpairing_sq q hq) hqs
  have hmin := SimpleGraph.isTree_iff_minimal_connected.mp hT
  have hEQ : Q = T := le_antisymm hQT (hmin.2 hQc hQT)
  exact ⟨q,hq,hqs,hb,hEQ⟩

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
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D] [Nonempty D]
variable (M : PictureMap D) (q : Perm D) (hq : ∀ x, q x = x ∨ q x = M.edge x)

abbrev RetainedContact := M.Contact (fun _ => True) (fun x => q x ≠ x)

def retainedContactEdge (a : M.RetainedContact q) : Sym2 M.GraphVertex :=
  s(M.vertexClass a.val, M.vertexClass (M.edge a.val))

include hq in
omit [DecidableEq D] [Fintype D] [Nonempty D] in
lemma retained_raw_edge (x : D) : q (M.edge x) ≠ M.edge x ↔ q x ≠ x := by
  rw [M.subpairing_edge q hq]
  exact not_congr M.edge.injective.eq_iff

include hq in
omit [Nonempty D] in
lemma retained_contact_card : q.support.card = 2 * Fintype.card (M.RetainedContact q) := by
  have hh := M.internal_card (fun _ => True) (fun x => q x ≠ x)
    (M.retained_raw_edge q hq)
  have he : q.support.card = Fintype.card {x : D // q x ≠ x} := by
    simpa only [mem_support] using (Fintype.card_coe q.support).symm
  rw [he]
  simpa only [← Nat.card_eq_fintype_card,InternalSide,and_true] using hh

include hq in
omit [DecidableEq D] [Nonempty D] in
lemma retained_contact_covers (x : D) (hx : q x ≠ x) :
    ∃ a : M.RetainedContact q, a.val = x ∨ a.val = M.edge x := by
  by_cases hn : M.number x < M.number (M.edge x)
  · exact ⟨⟨x,hx,trivial,trivial,hn⟩,Or.inl rfl⟩
  · refine ⟨⟨M.edge x,(M.retained_raw_edge q hq x).mpr hx,trivial,trivial,?_⟩,Or.inr rfl⟩
    rw [M.edge_edge]
    exact lt_of_le_of_ne (le_of_not_gt hn) (M.number_ne x).symm

omit [Nonempty D] in
lemma subpairing_edges_subset_retained :
    (M.subpairingGraph q (M.subpairing_sq q hq)).edgeFinset ⊆
      Finset.univ.image (M.retainedContactEdge q) := by
  intro e he
  induction e using Sym2.inductionOn with
  | hf v w =>
    have hadj : (M.subpairingGraph q (M.subpairing_sq q hq)).Adj v w := by simpa using he
    obtain ⟨hne,x,rfl,rfl⟩ := hadj
    have hx : q x ≠ x := fun hh => hne (congrArg M.vertexClass hh.symm)
    have hxe : q x = M.edge x := (hq x).resolve_left hx
    obtain ⟨a,ha | ha⟩ := M.retained_contact_covers q hq x hx
    · exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,by simp [retainedContactEdge,ha,hxe]⟩
    · exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,by
        simp only [retainedContactEdge,ha,M.edge_edge,hxe]
        exact Sym2.eq_swap⟩

/-- A one-boundary spanning subpairing has exactly one retained contact for
each edge of its underlying tree. Euler and connectivity rule out BOTH
loops and parallel copies, rather than silently forgetting them. -/
theorem tree_retained_contacts_bijective (hG : M.GenusZero)
    (hspan : SameCycle.setoid M.vertex ⊔ SameCycle.setoid q = ⊤)
    (hboundary : cycles (M.vertex*q) = 1) :
    Function.Injective (M.retainedContactEdge q) ∧
    (M.subpairingGraph q (M.subpairing_sq q hq)).edgeFinset =
      Finset.univ.image (M.retainedContactEdge q) := by
  classical
  have heuler := M.subpairing_euler q hq hG
  rw [hspan,card_quotient_top_one,hboundary,cycles_eq_card_classes] at heuler
  change (Nat.card M.GraphVertex : ℤ) + 1 - (q.support.card : ℤ)/2 = 2 at heuler
  have hc := M.retained_contact_card q hq
  have hcZ : (q.support.card : ℤ) = 2*(Fintype.card (M.RetainedContact q) : ℤ) := by
    exact_mod_cast hc
  rw [hcZ] at heuler
  have hv : Fintype.card M.GraphVertex = Fintype.card (M.RetainedContact q) + 1 := by
    rw [Nat.card_eq_fintype_card] at heuler
    omega
  have hconn := M.subpairing_connected q (M.subpairing_sq q hq) hspan
  have hlo := hconn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card] at hlo
  have hs := M.subpairing_edges_subset_retained q hq
  have hle := Finset.card_le_card hs
  have hi := Finset.card_image_le (s := Finset.univ) (f := M.retainedContactEdge q)
  rw [Finset.card_univ] at hi
  have heq : (M.subpairingGraph q (M.subpairing_sq q hq)).edgeFinset = Finset.univ.image (M.retainedContactEdge q) := by
    apply Finset.eq_of_subset_of_card_le hs
    omega
  refine ⟨?_,heq⟩
  have hic : (Finset.univ.image (M.retainedContactEdge q)).card =
      (Finset.univ : Finset (M.RetainedContact q)).card := by
    rw [Finset.card_univ]
    rw [← heq]
    omega
  have hinj := Finset.card_image_iff.mp hic
  exact fun a b hab => hinj (Finset.mem_univ a) (Finset.mem_univ b) hab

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
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D] [Nonempty D]
variable (M : PictureMap D) (q : Perm D) (hq : ∀ x, q x = x ∨ q x = M.edge x)
variable (hG : M.GenusZero) (hspan : SameCycle.setoid M.vertex ⊔ SameCycle.setoid q = ⊤)
variable (hboundary : cycles (M.vertex*q) = 1)

omit [DecidableEq D] [Nonempty D] in
lemma retained_contact_edge_of_covers (x : D) (a : M.RetainedContact q)
    (ha : a.val = x ∨ a.val = M.edge x) :
    M.retainedContactEdge q a = s(M.vertexClass x,M.vertexClass (M.edge x)) := by
  rcases ha with ha | ha
  · simp only [retainedContactEdge,ha]
  · simp only [retainedContactEdge,ha,M.edge_edge]
    exact Sym2.eq_swap

include hq hG hspan hboundary in
lemma tree_retained_loopless (x : D) (hx : q x ≠ x) :
    M.vertexClass x ≠ M.vertexClass (M.edge x) := by
  obtain ⟨a,ha⟩ := M.retained_contact_covers q hq x hx
  have he := (M.tree_retained_contacts_bijective q hq hG hspan hboundary).2
  have hm : s(M.vertexClass x,M.vertexClass (M.edge x)) ∈
      (M.subpairingGraph q (M.subpairing_sq q hq)).edgeFinset := by
    rw [he]
    exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,M.retained_contact_edge_of_covers q x a ha⟩
  have hadj : (M.subpairingGraph q (M.subpairing_sq q hq)).Adj
      (M.vertexClass x) (M.vertexClass (M.edge x)) := by simpa using hm
  exact hadj.1

include hq hG hspan hboundary in
/-- Exact oriented dart-copy uniqueness in the primal spanning tree. It is
stronger than acyclicity of the simplified graph: parallel copies cannot
be discarded before using a boundary-conservation argument. -/
theorem tree_retained_dart_unique (x y : D) (hx : q x ≠ x) (hy : q y ≠ y)
    (hv : M.vertexClass x = M.vertexClass y)
    (hw : M.vertexClass (M.edge x) = M.vertexClass (M.edge y)) : x = y := by
  obtain ⟨a,ha⟩ := M.retained_contact_covers q hq x hx
  obtain ⟨b,hb⟩ := M.retained_contact_covers q hq y hy
  have hab : a = b := (M.tree_retained_contacts_bijective q hq hG hspan hboundary).1 (by
    rw [M.retained_contact_edge_of_covers q x a ha,
      M.retained_contact_edge_of_covers q y b hb,hv,hw])
  have habv := congrArg Subtype.val hab
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact ha.symm.trans (habv.trans hb)
  · have he : x = M.edge y := ha.symm.trans (habv.trans hb)
    exact False.elim (M.tree_retained_loopless q hq hG hspan hboundary y hy
      (hv.symm.trans (congrArg M.vertexClass he)))
  · have he : M.edge x = y := ha.symm.trans (habv.trans hb)
    exact False.elim (M.tree_retained_loopless q hq hG hspan hboundary x hx
      (hv.trans (congrArg M.vertexClass he).symm))
  · exact M.edge.injective (ha.symm.trans (habv.trans hb))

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
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm PlanarRecursion
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D] [Nonempty D]
variable (M : PictureMap D) (q : Perm D) (hq : ∀ x, q x = x ∨ q x = M.edge x)

/-- The topological separation mechanism behind the tree--cotree separator.
A face coloring can change across tree edges only inside the root-path hull
of its non-tree changes. Proof: literal vertex-rotation conservation gives
two distinct boundary Dart copies at every unprotected boundary vertex;
exact tree-copy uniqueness turns them into two distinct tree neighbors,
contradicting a furthest-vertex argument. -/
theorem face_color_boundary_in_hull (hG : M.GenusZero)
    (hspan : SameCycle.setoid M.vertex ⊔ SameCycle.setoid q = ⊤)
    (hboundary : cycles (M.vertex*q) = 1)
    (root : M.GraphVertex) (S : Set M.GraphVertex)
    (hS : RootClosed (M.subpairingGraph q (M.subpairing_sq q hq)) root S)
    {C : Type*} (color : D → C) (hface : ∀ x, color (M.face x) = color x)
    (hother : ∀ x, q x = x → color (M.edge x) ≠ color x → M.vertexClass x ∈ S) :
    ∀ x, color (M.edge x) ≠ color x → M.vertexClass x ∈ S := by
  let G := M.subpairingGraph q (M.subpairing_sq q hq)
  have hT : G.IsTree := M.subpairing_isTree hG q hq hspan hboundary
  let B : M.GraphVertex → Prop := fun v => ∃ x, M.vertexClass x = v ∧ color (M.edge x) ≠ color x
  have hb : ∀ v, B v → v ∈ S := by
    apply tree_boundary_in_hull hT root S hS B
    intro v hv hvS
    obtain ⟨x,hxv,hxc⟩ := hv
    have hxq : q x ≠ x := fun he => hvS (hxv ▸ hother x he hxc)
    obtain ⟨y,hyx,hyv,hyc⟩ := M.boundary_dart_not_unique color hface x hxc
    have hyq : q y ≠ y := fun he => hvS ((hyv.trans hxv) ▸ hother y he hyc)
    have hxe : q x = M.edge x := (hq x).resolve_left hxq
    have hye : q y = M.edge y := (hq y).resolve_left hyq
    refine ⟨M.vertexClass (M.edge x),M.vertexClass (M.edge y),?_,?_,?_,?_,?_⟩
    · intro he
      exact hyx (M.tree_retained_dart_unique q hq hG hspan hboundary x y hxq hyq hyv.symm he).symm
    · refine ⟨?_,x,hxv,?_⟩
      · rw [← hxv]
        exact M.tree_retained_loopless q hq hG hspan hboundary x hxq
      · rw [hxe]
    · refine ⟨?_,y,hyv.trans hxv,?_⟩
      · rw [← hxv,← hyv]
        exact M.tree_retained_loopless q hq hG hspan hboundary y hyq
      · rw [hye]
    · refine ⟨M.edge x,rfl,?_⟩
      rw [M.edge_edge]
      exact hxc.symm
    · refine ⟨M.edge y,rfl,?_⟩
      rw [M.edge_edge]
      exact hyc.symm
  intro x hx
  exact hb _ ⟨x,rfl,hx⟩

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
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm PlanarRecursion
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]
variable (M : PictureMap D)

omit [DecidableEq D] [Fintype D] in
lemma vertexClass_vertex (x : D) : M.vertexClass (M.vertex x) = M.vertexClass x :=
  (M.vertexClass_eq_iff _ _).mpr SameCycle.rfl.apply_left

omit [DecidableEq D] [Fintype D] in
lemma dual_vertexClass_face (x : D) : M.dual.vertexClass (M.face x) = M.dual.vertexClass x := by
  apply (M.dual.vertexClass_eq_iff _ _).mpr
  rw [M.dual_vertex]
  exact SameCycle.rfl.apply_left

/-- The actual corners of a selected dual vertex (primal face). -/
def faceCorners (f : M.dual.GraphVertex) : Finset M.GraphVertex :=
  (Finset.univ.filter (fun x => M.dual.vertexClass x = f)).image M.vertexClass

omit [DecidableEq D] in
lemma corner_mem (f : M.dual.GraphVertex) (x : D) (hx : M.dual.vertexClass x = f) :
    M.vertexClass x ∈ M.faceCorners f :=
  Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,rfl⟩

omit [DecidableEq D] in
lemma corner_opposite_mem (f : M.dual.GraphVertex) (x : D)
    (hx : M.dual.vertexClass (M.edge x) = f) : M.vertexClass x ∈ M.faceCorners f := by
  have hh := M.corner_mem f (M.face (M.edge x)) ((M.dual_vertexClass_face _).trans hx)
  change M.vertexClass (M.vertex x) ∈ M.faceCorners f at hh
  rwa [M.vertexClass_vertex] at hh

variable (q : Perm D) (hq : ∀ x, q x = x ∨ q x = M.edge x)

def cotreeGraph : SimpleGraph M.dual.GraphVertex :=
  M.dual.subpairingGraph (q*M.edge) (M.subpairing_sq (q*M.edge) (M.complement_subpairing q hq))

/-- Colors are ACTUAL components of the complementary dual graph after
isolating one specified face; the face itself receives its isolated color. -/
def cotreeColor (f : M.dual.GraphVertex) (x : D) :
    ((M.cotreeGraph q hq).deleteIncidenceSet f).ConnectedComponent :=
  ((M.cotreeGraph q hq).deleteIncidenceSet f).connectedComponentMk (M.dual.vertexClass x)

omit [DecidableEq D] [Fintype D] in
lemma cotreeColor_face (f : M.dual.GraphVertex) (x : D) :
    M.cotreeColor q hq f (M.face x) = M.cotreeColor q hq f x := by
  unfold cotreeColor
  rw [M.dual_vertexClass_face]

omit [DecidableEq D] [Fintype D] in
lemma cotreeColor_fixed_edge (f : M.dual.GraphVertex) (x : D)
    (hx : q x = x) (hf : M.dual.vertexClass x ≠ f)
    (he : M.dual.vertexClass (M.edge x) ≠ f) :
    M.cotreeColor q hq f (M.edge x) = M.cotreeColor q hq f x := by
  by_cases hc : M.dual.vertexClass x = M.dual.vertexClass (M.edge x)
  · exact congrArg (((M.cotreeGraph q hq).deleteIncidenceSet f).connectedComponentMk) hc.symm
  · apply SimpleGraph.ConnectedComponent.sound
    apply SimpleGraph.Adj.reachable
    apply SimpleGraph.deleteIncidenceSet_adj.mpr
    refine ⟨?_,he,hf⟩
    apply SimpleGraph.Adj.symm
    refine ⟨hc,x,rfl,?_⟩
    rw [mul_apply,M.subpairing_edge q hq,hx]

variable [Nonempty D]

/-- The rooted paths to the corners of a dual-tree vertex contain every
edge across which the associated deleted-dual-component color changes.
Unlike an abstract Jordan-curve assumption, this follows from the exact
rotation permutations, genus-zero Euler formula and tree copy counts. -/
theorem cotree_color_boundary_in_path_hull (hG : M.GenusZero)
    (hspan : SameCycle.setoid M.vertex ⊔ SameCycle.setoid q = ⊤)
    (hboundary : cycles (M.vertex*q) = 1) (root : M.GraphVertex)
    (f : M.dual.GraphVertex) :
    ∀ x, M.cotreeColor q hq f (M.edge x) ≠ M.cotreeColor q hq f x →
      M.vertexClass x ∈ treePathHull (M.subpairingGraph q (M.subpairing_sq q hq))
        (M.subpairing_isTree hG q hq hspan hboundary) root (M.faceCorners f) := by
  apply M.face_color_boundary_in_hull q hq hG hspan hboundary root _
    (treePathHull_rootClosed _ _ root _) (M.cotreeColor q hq f) (M.cotreeColor_face q hq f)
  intro x hx hc
  by_cases hf : M.dual.vertexClass x = f
  · exact subset_treePathHull _ _ _ _ (M.corner_mem f x hf)
  · by_cases he : M.dual.vertexClass (M.edge x) = f
    · exact subset_treePathHull _ _ _ _ (M.corner_opposite_mem f x he)
    · exact (hc (M.cotreeColor_fixed_edge q hq f x hx hf he)).elim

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
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D] [Nonempty D]
variable (M : PictureMap D) (q : Perm D) (hq : ∀ x, q x = x ∨ q x = M.edge x)

include hq in
omit [DecidableEq D] [Fintype D] [Nonempty D] in
lemma complement_boundary_eq : M.face * (q*M.edge) = M.vertex*q := by
  have hcomm : q*M.edge = M.edge*q := by
    ext x; exact M.subpairing_edge q hq x
  have hface : M.face = M.vertex*M.edge := by
    rw [vertex,mul_assoc,M.edge_sq,mul_one]
  rw [hface]
  calc
    _ = M.vertex * (M.edge*q) * M.edge := by simp only [mul_assoc]
    _ = M.vertex * (q*M.edge) * M.edge := by rw [← hcomm]
    _ = (M.vertex*q) * (M.edge*M.edge) := by simp only [mul_assoc]
    _ = M.vertex*q := by rw [M.edge_sq,mul_one]

/-- The complement of ANY literal spanning-tree subpairing is a dual tree,
not just the particular Kruskal forest supplied by tree_cotree. This is
needed when the primal tree is chosen for a radius bound. -/
theorem cotree_isTree (hG : M.GenusZero)
    (hspan : SameCycle.setoid M.vertex ⊔ SameCycle.setoid q = ⊤)
    (hboundary : cycles (M.vertex*q) = 1) : (M.cotreeGraph q hq).IsTree := by
  have hconn : M.components = ⊤ := top_unique (hspan ▸ M.subpairing_components_le q hq)
  let r := q*M.edge
  have hr := M.complement_subpairing q hq
  have hrb : cycles (M.face*r) = 1 := by
    rw [show M.face*r = M.vertex*q from M.complement_boundary_eq q hq,hboundary]
  have hqE := M.subpairing_euler q hq hG
  rw [hspan,card_quotient_top_one,hboundary] at hqE
  have hrE := M.dual.subpairing_euler r hr (M.dual_genusZero hG)
  rw [M.dual_vertex,hrb] at hrE
  have hE := hG
  change cycles M.vertex + cycles M.face - (Fintype.card D : ℤ)/2 =
    2*(Nat.card (Quotient M.components) : ℤ) at hE
  rw [hconn,card_quotient_top_one] at hE
  have hsupp : q.support.card + r.support.card = Fintype.card D := by
    rw [show r.support = Finset.univ \ q.support from M.complement_support q hq,
      Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]
    have hh := Finset.card_le_card (Finset.subset_univ q.support)
    rw [Finset.card_univ] at hh
    omega
  obtain ⟨l,_,hl,_⟩ := involution_pairs q (M.subpairing_sq q hq)
  obtain ⟨t,_,ht,_⟩ := involution_pairs r (M.subpairing_sq r hr)
  have hc : Nat.card (Quotient (SameCycle.setoid M.face ⊔ SameCycle.setoid r)) = 1 := by omega
  have hds : SameCycle.setoid M.face ⊔ SameCycle.setoid r = ⊤ :=
    setoid_eq_of_card_eq le_top (hc.trans card_quotient_top_one.symm)
  apply M.dual.subpairing_isTree (M.dual_genusZero hG) r hr
  · simpa only [M.dual_vertex] using hds
  · simpa only [M.dual_vertex] using hrb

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
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm PlanarRecursion
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]
variable (M : PictureMap D)

def vertexRepresentative (v : M.GraphVertex) : D := Quotient.out v
omit [DecidableEq D] [Fintype D] in
lemma vertexClass_representative (v : M.GraphVertex) :
    M.vertexClass (M.vertexRepresentative v) = v := Quotient.out_eq v

def vertexColor {C : Type*} (color : D → C) (v : M.GraphVertex) : C :=
  color (M.vertexRepresentative v)

omit [DecidableEq D]

/-- Outside a set containing every edge-color boundary, incident face
colors agree around the ENTIRE literal vertex rotation orbit. -/
lemma color_eq_on_vertex_outside {C : Type*} (color : D → C)
    (hface : ∀ x, color (M.face x) = color x) (S : Set M.GraphVertex)
    (hboundary : ∀ x, color (M.edge x) ≠ color x → M.vertexClass x ∈ S)
    (x y : D) (hv : M.vertexClass x = M.vertexClass y) (hx : M.vertexClass x ∉ S) :
    color x = color y := by
  classical
  let f : D → Option C := fun z => if M.vertexClass z ∈ S then none else some (color z)
  have hf : ∀ z, f (M.vertex z) = f z := by
    intro z
    simp only [f,M.vertexClass_vertex]
    by_cases hz : M.vertexClass z ∈ S
    · rw [if_pos hz,if_pos hz]
    · rw [if_neg hz,if_neg hz]
      congr 1
      have he : color (M.edge z) = color z := by
        by_contra hh
        exact hz (hboundary z hh)
      exact (hface (M.edge z)).trans he
  have he : f x = f y := (sameCycle_le_of_apply (s := Setoid.ker f)
    (fun z => (hf z).symm)) ((M.vertexClass_eq_iff _ _).mp hv)
  have hy : M.vertexClass y ∉ S := hv ▸ hx
  simp only [f,if_neg hx,if_neg hy,Option.some.injEq] at he
  exact he

lemma vertexColor_eq_dart_outside {C : Type*} (color : D → C)
    (hface : ∀ x, color (M.face x) = color x) (S : Set M.GraphVertex)
    (hboundary : ∀ x, color (M.edge x) ≠ color x → M.vertexClass x ∈ S)
    (x : D) (hx : M.vertexClass x ∉ S) :
    M.vertexColor color (M.vertexClass x) = color x := by
  apply M.color_eq_on_vertex_outside color hface S hboundary
  · exact M.vertexClass_representative _
  · rwa [M.vertexClass_representative]

lemma vertexColor_adj_outside {C : Type*} (color : D → C)
    (hface : ∀ x, color (M.face x) = color x) (S : Set M.GraphVertex)
    (hboundary : ∀ x, color (M.edge x) ≠ color x → M.vertexClass x ∈ S)
    {v w : M.GraphVertex} (hadj : M.underlyingGraph.Adj v w) (hv : v ∉ S) (hw : w ∉ S) :
    M.vertexColor color v = M.vertexColor color w := by
  obtain ⟨hne,x,rfl,rfl⟩ := hadj
  rw [M.vertexColor_eq_dart_outside color hface S hboundary _ hv,
    M.vertexColor_eq_dart_outside color hface S hboundary _ hw]
  by_contra he
  exact hv (hboundary x (fun hh => he hh.symm))

/-- A connected set of primal vertices off the rooted separator carries
one deleted-dual-component color. This closes the actual separation bridge
from rotation-system boundaries to the underlying graph. -/
theorem vertexColor_connected_outside {C : Type*} (color : D → C)
    (hface : ∀ x, color (M.face x) = color x) (S : Set M.GraphVertex)
    (hboundary : ∀ x, color (M.edge x) ≠ color x → M.vertexClass x ∈ S)
    (U : Set M.GraphVertex) (hU : ∀ v ∈ U, v ∉ S)
    (hconn : (M.underlyingGraph.induce U).Preconnected) :
    ∀ v ∈ U, ∀ w ∈ U, M.vertexColor color v = M.vertexColor color w := by
  have hpath : ∀ {a b : U}, (M.underlyingGraph.induce U).Walk a b →
      M.vertexColor color a.val = M.vertexColor color b.val := by
    intro a b p
    induction p with
    | nil => rfl
    | @cons a b c h p ih =>
      exact (M.vertexColor_adj_outside color hface S hboundary h
        (hU a.val a.property) (hU b.val b.property)).trans ih
  intro v hv w hw
  obtain ⟨p⟩ := hconn ⟨v,hv⟩ ⟨w,hw⟩
  exact hpath p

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
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [Fintype D]
variable (M : PictureMap D)

lemma faceCorners_card_le_fiber (f : M.dual.GraphVertex) :
    (M.faceCorners f).card ≤ Nat.card {x : D // M.dual.vertexClass x = f} := by
  have hh := Finset.card_image_le (f := M.vertexClass)
    (s := Finset.univ.filter (fun x => M.dual.vertexClass x = f))
  change (M.faceCorners f).card ≤ _ at hh
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  exact hh

/-- A bound on the literal side-degree of each face bounds the number of
its distinct corner vertices, even for faces touching the same vertex
repeatedly or traversing both sides of a loop. -/
theorem faceCorners_card_le (k : ℕ)
    (hdegree : ∀ x : D, Fintype.card {y : D // M.face.SameCycle x y} ≤ k)
    (f : M.dual.GraphVertex) : (M.faceCorners f).card ≤ k := by
  have hh := M.faceCorners_card_le_fiber f
  let x := M.dual.vertexRepresentative f
  have hx : M.dual.vertexClass x = f := M.dual.vertexClass_representative f
  have he : Nat.card {y : D // M.dual.vertexClass y = f} =
      Nat.card {y : D // M.face.SameCycle x y} := by
    rw [← hx,Nat.card_congr (M.dual.vertex_fiber_equiv x),M.dual_vertex]
  rw [he,Nat.card_eq_fintype_card] at hh
  exact hh.trans (hdegree x)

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
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm PlanarRecursion
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D] [Nonempty D]
variable (M : PictureMap D) (q : Perm D) (hq : ∀ x, q x = x ∨ q x = M.edge x)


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
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm PlanarRecursion
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D] [Nonempty D]
variable (M : PictureMap D)

/-- Radius-preserving literal dart-tree producer. The finite graph BFS
construction is lifted without forgetting actual parallel edge copies. -/
theorem bfs_subpairing (hc : M.underlyingGraph.Connected) (root : M.GraphVertex) :
    ∃ q : Perm D, ∃ hq : ∀ x, q x = x ∨ q x = M.edge x,
      SameCycle.setoid M.vertex ⊔ SameCycle.setoid q = ⊤ ∧
      cycles (M.vertex*q) = 1 ∧
      ∀ v, (M.subpairingGraph q (M.subpairing_sq q hq)).dist root v =
        M.underlyingGraph.dist root v := by
  obtain ⟨T,hle,hT,hdepth⟩ := exists_bfs_tree M.underlyingGraph hc root
  obtain ⟨q,hq,hspan,hb,he⟩ := M.lift_spanning_tree T hle hT
  exact ⟨q,hq,hspan,hb,fun v => by rw [he]; exact hdepth v⟩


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
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm PlanarRecursion
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D] [Nonempty D]
variable (M : PictureMap D) (q : Perm D) (hq : ∀ x, q x = x ∨ q x = M.edge x)

/-- A dual centroid gives a separator consisting of the actual root paths
to one face. No radius hypothesis is imposed; a later annulus argument
counts only the portion between two selected BFS levels. -/
theorem root_path_weighted_separator (hG : M.GenusZero)
    (hspan : SameCycle.setoid M.vertex ⊔ SameCycle.setoid q = ⊤)
    (hboundary : cycles (M.vertex*q) = 1)
    (root : M.GraphVertex)
    (weight : M.GraphVertex → ℝ) (hw : ∀ v, 0 ≤ weight v) :
    ∃ f : M.dual.GraphVertex, ∀ U : Finset M.GraphVertex,
      Disjoint U (treePathHull _ (M.subpairing_isTree hG q hq hspan hboundary) root (M.faceCorners f)) →
      (M.underlyingGraph.induce (U : Set M.GraphVertex)).Preconnected →
      2 * ∑ v ∈ U, weight v ≤ ∑ v : M.GraphVertex, weight v := by
  classical
  let T := M.subpairingGraph q (M.subpairing_sq q hq)
  have hT : T.IsTree := M.subpairing_isTree hG q hq hspan hboundary
  let A : M.GraphVertex → M.dual.GraphVertex :=
    fun v => M.dual.vertexClass (M.vertexRepresentative v)
  let mass := pushMass A weight
  have hm : ∀ f, 0 ≤ mass f := pushMass_nonneg A weight hw
  obtain ⟨f,hf⟩ := weighted_tree_component_separator (M.cotreeGraph q hq)
    (M.cotree_isTree q hq hG hspan hboundary) mass hm
  let S := treePathHull T hT root (M.faceCorners f)
  refine ⟨f,?_⟩
  intro U hUS hconn
  have hout : ∀ v ∈ U, v ∉ (S : Set M.GraphVertex) := by
    intro v hv hs
    exact Finset.disjoint_left.mp hUS hv hs
  have hbound : ∀ x, M.cotreeColor q hq f (M.edge x) ≠ M.cotreeColor q hq f x →
      M.vertexClass x ∈ (S : Set M.GraphVertex) :=
    M.cotree_color_boundary_in_path_hull q hq hG hspan hboundary root f
  have hcolor := M.vertexColor_connected_outside (M.cotreeColor q hq f)
    (M.cotreeColor_face q hq f) (S : Set M.GraphVertex) hbound
    (U : Set M.GraphVertex) hout hconn
  by_cases hU : U.Nonempty
  · obtain ⟨v,hv⟩ := hU
    let H := (M.cotreeGraph q hq).deleteIncidenceSet f
    let C := H.connectedComponentMk (A v)
    have hAf : A v ≠ f := by
      intro he
      have hcorner := M.corner_mem f (M.vertexRepresentative v) he
      rw [M.vertexClass_representative] at hcorner
      exact hout v hv (subset_treePathHull T hT root (M.faceCorners f) hcorner)
    have hC : C ≠ H.connectedComponentMk f := by
      intro he
      exact hAf ((deleteIncidence_center_component_iff (M.cotreeGraph q hq) f (A v)).mp he)
    have hUC : ∀ w ∈ U, A w ∈ C.supp.toFinset := by
      intro w hwU
      rw [Set.mem_toFinset]
      exact hcolor w hwU v hv
    calc
      2 * ∑ v ∈ U, weight v ≤ 2 * ∑ g ∈ C.supp.toFinset, mass g :=
        mul_le_mul_of_nonneg_left (mass_le_pushMass A weight hw U C.supp.toFinset hUC) (by norm_num)
      _ ≤ ∑ g : M.dual.GraphVertex, mass g := hf C hC
      _ = ∑ v : M.GraphVertex, weight v := pushMass_total A weight
  · rw [Finset.not_nonempty_iff_eq_empty.mp hU]
    simp only [Finset.sum_empty,mul_zero]
    exact Finset.sum_nonneg (fun v _ => hw v)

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
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm PlanarRecursion
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D] [Nonempty D]
variable (M : PictureMap D)

/-- A sqrt-cardinality separator of EVERY specified vertex carrier in a
connected literal genus-zero map. Unlike the radius precursor, this has no
tree, diameter, radius, or separator assumption. -/
theorem sqrt_component_separator (hG : M.GenusZero) (hc : M.underlyingGraph.Connected)
    (k : ℕ) (hdegree : ∀ x : D, Fintype.card {y : D // M.face.SameCycle x y} ≤ k)
    (U : Finset M.GraphVertex) :
    ∃ S : Finset M.GraphVertex, S ⊆ U ∧ S.card ≤ (3*k+2)*Nat.sqrt U.card ∧
      ∀ W : Finset M.GraphVertex, W ⊆ U → Disjoint W S →
        (M.underlyingGraph.induce (W : Set M.GraphVertex)).Preconnected →
        2*W.card ≤ U.card := by
  classical
  let root : M.GraphVertex := M.vertexClass (Classical.choice inferInstance)
  obtain ⟨q,hq,hspan,hb,hd⟩ := M.bfs_subpairing hc root
  let T := M.subpairingGraph q (M.subpairing_sq q hq)
  have hT : T.IsTree := M.subpairing_isTree hG q hq hspan hb
  let weight : M.GraphVertex → ℝ := fun v => if v ∈ U then 1 else 0
  have hw : ∀ v, 0 ≤ weight v := by intro v; dsimp [weight]; split_ifs <;> norm_num
  obtain ⟨f,hf⟩ := M.root_path_weighted_separator q hq hG hspan hb root weight hw
  let B := treePathHull T hT root (M.faceCorners f)
  apply sqrt_separator_of_banded_hull M.underlyingGraph U B (M.underlyingGraph.dist root) k
    (graph_dist_int_adj M.underlyingGraph root)
  · intro L H
    have he : ∀ v, M.underlyingGraph.dist root v = T.dist root v := fun v => (hd v).symm
    simp only [he]
    exact (treePathHull_intBand_card_le T hT root (M.faceCorners f) L H).trans
      (Nat.mul_le_mul_right _ (M.faceCorners_card_le k (fun dart => by
        simpa only [← Nat.card_eq_fintype_card] using hdegree dart) f))
  · intro W hWU hWB hconn
    have hh := hf W hWB hconn
    have htotal : ∑ v : M.GraphVertex, weight v = (U.card : ℝ) := by
      simp [weight]
    have hpart : ∑ v ∈ W, weight v = (W.card : ℝ) := by
      calc
        _ = ∑ v ∈ W, (1 : ℝ) := Finset.sum_congr rfl (fun vertex hvertex => if_pos (hWU hvertex))
        _ = _ := by simp
    rw [htotal,hpart] at hh
    exact_mod_cast hh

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
section


noncomputable section
open Filter Topology
namespace HyperbolicObstruction

universe a b c
/-- A genuine action on an arbitrary chosen space in the specified universe. -/
structure CATActionWitness (G : Type a) [Group G] where
  Space : Type b
  metric : MetricSpace Space
  nonempty : Nonempty Space
  proper : ProperSpace Space
  complete : CompleteSpace Space
  cat : CATZero Space
  action : GeometricAction G Space

attribute [instance] CATActionWitness.metric CATActionWitness.nonempty
  CATActionWitness.proper CATActionWitness.complete


namespace SamplingSequence
variable {F : Type*} [DecidableEq F] {Adm : Finset F → Prop}
  {L Ω : ℕ → Type*} [∀ n, Fintype (L n)] [∀ n, Nonempty (L n)]
  [∀ n, DecidableEq (L n)] [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]
  {label : ∀ n, Ω n → F → L n}

end SamplingSequence

namespace MasterGraph
open IncidenceTemplate
variable {L Ω : ℕ → Type a} [∀ n, Fintype (L n)] [∀ n, Nonempty (L n)]
  [∀ n, DecidableEq (L n)] [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]
  {label : ∀ n, Ω n → Field → L n}
  {G : ℕ → Type c} [∀ n, Group (G n)] [∀ n, Infinite (G n)]
  (letter : ∀ n, L n → G n) (inv : ∀ n, L n ≃ L n)
  (hinv : ∀ n i, letter n (inv n i) = (letter n i)⁻¹)
  (hgen : ∀ n, Subgroup.closure (Set.range (letter n)) = ⊤)
  (g : ∀ n m, Potential (label n m) (letter n))
  (S : SamplingSequence Field Admissible L Ω label)
  (Row : ∀ n, L n → Type a) [∀ n i, Fintype (Row n i)]
  (κ : ∀ n i, FiniteLaw (Row n i)) (row : ∀ n i, Row n i → Fin 5 → L n)
  (hrow : ∀ n i r, (List.ofFn (letter n ∘ row n i r)).prod = (letter n i)⁻¹)
  (hmarg : ∀ n i j l, ((κ n i).map (fun r => row n i r j)).mass l ≤ 2 / Fintype.card (L n))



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


/-!
Integral chains for a polygon incidence system, with all lifted edges independent.
This is the algebraic cellular boundary needed for the source's cycle producer.
It does not identify these chains with a topological homology theory.
-/
noncomputable section
namespace HyperbolicObstruction
namespace IntegralIncidence

variable {E V G C : Type*} [Group G]

/-- Formal dart reversal. Loop edges and parallel indexed edges remain distinct. -/
def reverse (e : E × Bool) : E × Bool := (e.1, !e.2)

@[simp] theorem reverse_reverse (e : E × Bool) : reverse (reverse e) = e := by
  rcases e with ⟨e,b⟩; cases b <;> rfl

variable (start : E × Bool → V) (voltage : E × Bool → G)

def liftedReverse (e : G × (E × Bool)) : G × (E × Bool) :=
  (e.1 * voltage e.2, reverse e.2)

variable (hv : ∀ e, voltage (reverse e) = (voltage e)⁻¹)

include hv in
@[simp] theorem liftedReverse_reverse (e : G × (E × Bool)) :
    liftedReverse voltage (liftedReverse voltage e) = e := by
  apply Prod.ext
  · simp [liftedReverse, hv]
  · exact reverse_reverse e.2

/-- Signed contribution of a lifted dart to the free integral edge module.
A negative dart is indexed at the start of its *positive* reverse. -/
def edgeChain (e : G × (E × Bool)) : (G × E) →₀ ℤ :=
  if e.2.2 then Finsupp.single (e.1,e.2.1) 1
  else -Finsupp.single (e.1 * voltage e.2,e.2.1) 1

include hv in
@[simp] theorem edgeChain_reverse (e : G × (E × Bool)) :
    edgeChain voltage (liftedReverse voltage e) = -edgeChain voltage e := by
  rcases e with ⟨g,e,b⟩
  have ht : voltage (e,false) = (voltage (e,true))⁻¹ := hv (e,true)
  cases b <;> simp [edgeChain,liftedReverse,reverse,ht]




/-- An indexed polygonal attaching system, before topological realization. -/
structure Polygons (E V C : Type*) where
  start : E × Bool → V
  size : C → ℕ
  positive : ∀ c, 0 < size c
  side : (c : C) → Fin (size c) → E × Bool
  closed : ∀ c i, start (side c (finRotate _ i)) = start (reverse (side c i))

lemma group_prefix_rotate {G : Type*} [Group G] {m : ℕ} (p : Fin m → G)
    (hp : (List.ofFn p).prod = 1) (i : Fin m) :
    ((List.ofFn p).take ((finRotate m i).val)).prod =
      ((List.ofFn p).take i.val).prod * p i := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    have hs := List.prod_take_succ (List.ofFn p) i.val (by simpa only [List.length_ofFn] using i.isLt)
    have he : (List.ofFn p)[i.val] = p i := List.getElem_ofFn (by simpa only [List.length_ofFn] using i.isLt)
    rw [he] at hs
    by_cases hi : i = Fin.last m
    · subst i
      rw [finRotate_apply,Fin.val_add_one,if_pos rfl]
      have hlen : (Fin.last m).val + 1 = (List.ofFn p).length := by simp only [Fin.val_last,List.length_ofFn]
      rw [hlen,List.take_length,hp] at hs
      simpa only [List.take_zero,List.prod_nil] using hs
    · rw [finRotate_apply,Fin.val_add_one,if_neg hi]
      exact hs


end IntegralIncidence
end HyperbolicObstruction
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
namespace IntegralIncidence
variable {E V G C : Type*} [Group G]
variable (start : E × Bool → V) (voltage : E × Bool → G)
variable (hv : ∀ e, voltage (reverse e) = (voltage e)⁻¹)

namespace Polygons
variable (B : Polygons E V C)

/-- Basing a lift at the first boundary vertex fixes every corner lift. -/
def offset (c : C) (i : Fin (B.size c)) : G :=
  ((List.ofFn (fun j => voltage (B.side c j))).take i.val).prod

def liftedSide (c : G × C) (i : Fin (B.size c.2)) : G × (E × Bool) :=
  (c.1 * B.offset voltage c.2 i, B.side c.2 i)

def faceBoundary (c : G × C) : (G × E) →₀ ℤ :=
  ∑ i, edgeChain voltage (B.liftedSide voltage c i)

def d₂ : ((G × C) →₀ ℤ) →ₗ[ℤ] ((G × E) →₀ ℤ) :=
  Finsupp.linearCombination ℤ (B.faceBoundary voltage)

variable (hc : ∀ c, (List.ofFn (fun i => voltage (B.side c i))).prod = 1)






end Polygons
end IntegralIncidence
end HyperbolicObstruction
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

/-! Literal source voltages on the mapping-cylinder triangulation. -/
noncomputable section

namespace HyperbolicObstruction.FinitePolygonModel.Data
open FinitePolyhedron
variable {V E C G : Type*} [Group G]
variable (P : Data V E C) (v : E → G)

def signed (e : E × Bool) : G := if e.2 then v e.1 else (v e.1)⁻¹

def segment (q : P.Position) : G := if q.2.2.val = 1 then signed v (P.side q.1 q.2.1) else 1

def cornerOffset (q : P.Position) : G :=
  ((List.ofFn (fun i => signed v (P.side q.1 i))).take q.2.1.val).prod *
    (if q.2.2.val = 2 then signed v (P.side q.1 q.2.1) else 1)

lemma cornerOffset_next (h : ∀ c, (List.ofFn (fun i => signed v (P.side c i))).prod = 1)
    (q : P.Position) : P.cornerOffset v (P.next q) = P.cornerOffset v q * P.segment v q := by
  rcases q with ⟨c,i,j⟩
  fin_cases j
  · simp [next,cornerOffset,segment]
  · simp [next,cornerOffset,segment]
  · simpa [next,cornerOffset,segment] using IntegralIncidence.group_prefix_rotate
      (fun i => signed v (P.side c i)) (h c) i

lemma next_next_ne (q : P.Position) : P.next (P.next q) ≠ q := by
  rcases q with ⟨c,i,j⟩
  intro h
  have hh := congrArg (fun a : P.Position => a.2.2.val) h
  fin_cases j <;> simp [next] at hh

lemma base_next (q : P.Position) : P.base (P.next q) =
    if q.2.2.val = 2 then P.old (P.start ((P.side q.1 q.2.1).1, !(P.side q.1 q.2.1).2))
    else if q.2.2.val = 0 then P.mid (P.side q.1 q.2.1).1 (P.side q.1 q.2.1).2
    else P.mid (P.side q.1 q.2.1).1 (!(P.side q.1 q.2.1).2) := by
  rcases q with ⟨c,i,j⟩
  fin_cases j
  · simp [base,next,dartStart]
  · simp [base,next,dartStart]
  · simpa [base,next,dartStart] using congrArg P.old (P.closed c i)

lemma base_ne_next (q : P.Position) : P.base q ≠ P.base (P.next q) := by
  rw [base_next]
  rcases q with ⟨c,i,j⟩
  rcases he : P.side c i with ⟨e,b⟩
  fin_cases j <;> cases b <;> simp [base,dartStart,he]

variable [DecidableEq E]

/-- Only the middle third of each graph edge carries its original voltage. -/
def graphValue : (V ⊕ (E × Bool)) → (V ⊕ (E × Bool)) → G
  | .inr (e,a), .inr (f,b) => if e = f ∧ a ≠ b then signed v (e,a) else 1
  | _,_ => 1

lemma graphValue_self (a : (V ⊕ (E × Bool))) : graphValue (V := V) v a a = 1 := by
  rcases a with a|⟨e,b⟩ <;> simp [graphValue]

lemma graphValue_reverse (a b : (V ⊕ (E × Bool))) : graphValue (V := V) v b a = (graphValue (V := V) v a b)⁻¹ := by
  rcases a with a|⟨e,a⟩ <;> rcases b with b|⟨f,b⟩ <;> try simp [graphValue]
  by_cases h : e = f
  · subst f; cases a <;> cases b <;> simp [signed]
  · simp [h,Ne.symm h]

variable [DecidableEq V] [DecidableEq C]

/-- The collar and cap formulas retain each occurrence's independent cornerOffset. -/
def value : P.Vertex → P.Vertex → G
  | .inl a, .inl b => graphValue (V := V) v a b
  | .inr (.inr q), .inl b => if P.graph b = P.base (P.next q) then P.segment v q else 1
  | .inl a, .inr (.inr q) => (if P.graph a = P.base (P.next q) then P.segment v q else 1)⁻¹
  | .inr (.inr q), .inr (.inr r) =>
      if r = P.next q then P.segment v q else if q = P.next r then (P.segment v r)⁻¹ else 1
  | .inr (.inl c), .inr (.inr q) => if c = q.1 then P.cornerOffset v q else 1
  | .inr (.inr q), .inr (.inl c) => (if c = q.1 then P.cornerOffset v q else 1)⁻¹
  | _,_ => 1

lemma value_self (a : P.Vertex) : P.value v a a = 1 := by
  rcases a with a|(c|q)
  · exact graphValue_self (V := V) v a
  · rfl
  · simp [value,Ne.symm (P.next_ne q)]

lemma value_reverse (a b : P.Vertex) : P.value v b a = (P.value v a b)⁻¹ := by
  rcases a with a|(c|q) <;> rcases b with b|(d|r) <;> first | exact graphValue_reverse v _ _ | simp only [value,inv_inv,inv_one]
  by_cases h : r = P.next q
  · subst r
    simp [Ne.symm (P.next_next_ne q)]
  · by_cases h' : q = P.next r
    · subst q; simp [h]
    · simp [h,h']

omit [DecidableEq V] [DecidableEq E] [DecidableEq C] in
lemma base_graph (q : P.Position) : ∃ b : V ⊕ (E × Bool), P.base q = P.graph b := by
  dsimp [base,dartStart]
  split_ifs <;> exact ⟨_,rfl⟩

lemma value_outer_base (q : P.Position) : P.value v (P.outer q) (P.base q) = 1 := by
  obtain ⟨b,hb⟩ := P.base_graph q
  have hn := P.base_ne_next q
  rw [hb] at hn ⊢
  simp [value,hn]

lemma value_outer_nextbase (q : P.Position) :
    P.value v (P.outer q) (P.base (P.next q)) = P.segment v q := by
  obtain ⟨b,hb⟩ := P.base_graph (P.next q)
  rw [hb]
  simp [value,hb]

lemma value_outer_next (q : P.Position) :
    P.value v (P.outer q) (P.outer (P.next q)) = P.segment v q := by simp [value]

lemma value_apex_outer (q : P.Position) :
    P.value v (P.apex q.1) (P.outer q) = P.cornerOffset v q := by simp [value]

lemma value_base_next (q : P.Position) :
    P.value v (P.base q) (P.base (P.next q)) = P.segment v q := by
  rw [base_next]
  rcases q with ⟨c,i,j⟩
  fin_cases j <;> simp [base,dartStart,value,graphValue,segment]

lemma collar_ordered (h : ∀ c, (List.ofFn (fun i => signed v (P.side c i))).prod = 1)
    (q : P.Position) :
    P.value v (P.outer q) (P.base q) * P.value v (P.base q) (P.base (P.next q)) =
      P.value v (P.outer q) (P.base (P.next q)) ∧
    P.value v (P.outer q) (P.outer (P.next q)) * P.value v (P.outer (P.next q)) (P.base (P.next q)) =
      P.value v (P.outer q) (P.base (P.next q)) ∧
    P.value v (P.outer q) (P.outer (P.next q)) * P.value v (P.outer (P.next q)) (P.apex q.1) =
      P.value v (P.outer q) (P.apex q.1) := by
  refine ⟨by simp [value_outer_base,value_base_next,value_outer_nextbase],
    by simp [value_outer_next,value_outer_base,value_outer_nextbase],?_⟩
  have hc : (P.next q).1 = q.1 := rfl
  rw [value_outer_next,P.value_reverse v (P.apex q.1) (P.outer (P.next q)),
    P.value_reverse v (P.apex q.1) (P.outer q)]
  rw [← hc, value_apex_outer,hc,value_apex_outer,cornerOffset_next P v h]
  simp

lemma facet_flat (h : ∀ c, (List.ofFn (fun i => signed v (P.side c i))).prod = 1)
    (f : P.Facet) {a b c : P.Vertex} (ha : a ∈ P.facet f) (hb : b ∈ P.facet f)
    (hc : c ∈ P.facet f) : P.value v a b * P.value v b c = P.value v a c := by
  cases f with
  | inl e =>
    dsimp [facet,graphFace] at ha hb hc
    split_ifs at ha hb hc <;> exact flat_two (P.value v) (P.value_self v) (P.value_reverse v) ha hb hc
  | inr q =>
    obtain ⟨h0,h1,h2⟩ := P.collar_ordered v h q.1
    dsimp [facet,collarFace] at ha hb hc
    split_ifs at ha hb hc
    · exact flat_three (P.value v) (P.value_self v) (P.value_reverse v) h0 ha hb hc
    · exact flat_three (P.value v) (P.value_self v) (P.value_reverse v) h1 ha hb hc
    · exact flat_three (P.value v) (P.value_self v) (P.value_reverse v) h2 ha hb hc

/-- Every literal source relation gives a genuine topological voltage cover of
its finite simplicial mapping-cylinder realization. -/
def voltage (h : ∀ c, (List.ofFn (fun i => signed v (P.side c i))).prod = 1) :
    Voltage P.complex G where
  value := P.value v
  self := P.value_self v
  triangle a b c ht := by
    rcases ht.2 with hsmall|⟨f,hf⟩
    · have hab : a = b := Finset.card_le_one.mp hsmall a (by simp) b (by simp)
      have hbc : b = c := Finset.card_le_one.mp hsmall b (by simp) c (by simp)
      subst b; subst c
      simp [value_self]
    · exact P.facet_flat v h f (hf (by simp)) (hf (by simp)) (hf (by simp))

end HyperbolicObstruction.FinitePolygonModel.Data
end

end OAI

end
end

section

@[expose] public section


namespace OAI

section


/-! In a genuinely simply connected space, individual graph edges contract
with arbitrary prescribed vertex tracks. -/
noncomputable section
open scoped Topology unitInterval
namespace HyperbolicObstruction.EdgeContraction
variable {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
  {a b z : X} (p : Path a b) (pa : Path a z) (pb : Path b z)

def square : C(I × I,X) := SquarePathFilling.fill
  (SimplyConnectedSpace.paths_homotopic (p.trans pb) (pa.trans (Path.refl z))).some

def contraction : C(I × I,X) := (square p pa pb).comp ⟨Prod.swap,continuous_swap⟩
@[simp] lemma contraction_initial (s : I) : contraction p pa pb (0,s) = p s :=
  SquarePathFilling.fill_bottom _ s
@[simp] lemma contraction_final (s : I) : contraction p pa pb (1,s) = z :=
  SquarePathFilling.fill_top _ s
@[simp] lemma contraction_left (t : I) : contraction p pa pb (t,0) = pa t :=
  SquarePathFilling.fill_left _ t
@[simp] lemma contraction_right (t : I) : contraction p pa pb (t,1) = pb t :=
  SquarePathFilling.fill_right _ t

end HyperbolicObstruction.EdgeContraction
end
end

section

end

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


/-! # Finite spectral realizations on an open patch of a normed space -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Set Topology

universe w
variable {K V : Type*} [Field K] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Each nonempty finite subset of a patch has the distances, up to positive scale,
of a configuration in a spectral space over the fixed field. Values of the placement
away from the finite subset are unrestricted. -/
def HasFiniteSpectralRealizationsOn (K : Type*) [Field K] {Y : Type*} [MetricSpace Y]
    (U : Set Y) : Prop :=
  ∀ S : Finset Y, S.Nonempty → (S : Set Y) ⊆ U →
    ∃ (X : Type w) (_ : MetricSpace X) (_ : SpectralPlacementPrices K X) (c : ℝ),
      0 < c ∧ ∃ f : Y → X, ∀ p ∈ S, ∀ q ∈ S, dist (f p) (f q) = c * dist p q




/-- An ultrafilter on finite subsets makes all the finite realizations compatible.
Each fixed pair of distances agrees exactly after rescaling on a tail. -/
theorem HasFiniteSpectralRealizationsOn.prices {Y : Type*} [MetricSpace Y] [Nonempty Y]
    (h : HasFiniteSpectralRealizationsOn.{w} K (Set.univ : Set Y)) :
    Nonempty (SpectralPlacementPrices K Y) := by
  classical
  let o : Y := Classical.arbitrary Y
  choose X m P c hc f hf using fun S : Finset Y ↦
    h (insert o S) (Finset.insert_nonempty _ _) (Set.subset_univ _)
  let ω := Ultrafilter.of (atTop : Filter (Finset Y))
  refine ⟨SpectralPlacementPrices.blowupFamily P ω c hc f o fun x y ↦ ?_⟩
  apply Tendsto.mono_left _ (Ultrafilter.of_le _)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop ({x,y} : Finset Y)] with S hS
  rw [hf _ _ (Finset.mem_insert_of_mem (hS (by simp))) _
    (Finset.mem_insert_of_mem (hS (by simp))), mul_div_cancel_left₀ _ (hc S).ne']


/-- A finite metric model in a spectral space inherits global spectral prices over the
same field. The individual placements in the model may be unrelated. -/
theorem spectralPrices_of_finite_scaled_models {X : Type w} [PseudoMetricSpace X]
    {Y : Type*} [MetricSpace Y] [Nonempty Y] (h : ScaledFiniteMetricModel X Y)
    (P : SpectralPlacementPrices K X) : Nonempty (SpectralPlacementPrices K Y) := by
  classical
  apply HasFiniteSpectralRealizationsOn.prices.{w}
  intro S hS _
  obtain ⟨o, ho⟩ := hS
  let e : (↑S : Set Y) ≃ Fin S.card := Fintype.equivFinOfCardEq (by simp)
  obtain ⟨c, hc, q, hq⟩ := h (fun i ↦ (e.symm i).val)
  let j (x : Y) : (↑S : Set Y) := if hx : x ∈ S then ⟨x, hx⟩ else ⟨o, ho⟩
  refine ⟨SeparationQuotient X, inferInstance, P.separationQuotient, c, hc,
    fun x ↦ SeparationQuotient.mk (q (e (j x))), ?_⟩
  intro x hx y hy
  simp [SeparationQuotient.dist_mk, hq, j, hx, hy]

/-- Isometric finite metric models give the scale-one case. -/
theorem FiniteMetricModel.spectralPrices {X : Type w} [PseudoMetricSpace X]
    {Y : Type*} [MetricSpace Y] [Nonempty Y] (h : FiniteMetricModel X Y)
    (P : SpectralPlacementPrices K X) : Nonempty (SpectralPlacementPrices K Y) := by
  apply spectralPrices_of_finite_scaled_models _ P
  intro I _ p
  obtain ⟨q, hq⟩ := h p
  exact ⟨1, zero_lt_one, q, by simpa using hq⟩

end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

@[expose] public section


/-! # Spectral structure on the pointed ultralimit of varying spectral spaces

Using the coordinate representatives with unit scale in the spectral blowup
construction puts spectral prices on the separated metric ultralimit.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace SpectralPlacementPrices

open Filter Topology HyperbolicObstruction MetricLimit SiteTensor

variable {K : Type*} [Field K] {X : ℕ → Type*} [∀ n, MetricSpace (X n)] {o : ∀ n, X n}

def rep {U : Ultrafilter ℕ} (x : Space (U := U) (X := X) (o := o)) : Bounded U X o :=
  (SeparationQuotient.surjective_mk x).choose

theorem point_rep {U : Ultrafilter ℕ} (x : Space (U := U) (X := X) (o := o)) :
    point (rep x) = x := (SeparationQuotient.surjective_mk x).choose_spec

/-- All tensor prices on the actual separated ultralimit of the varying
pointed spaces `(X n, o n)`. -/
def metricLimit (U : Ultrafilter ℕ) (P : ∀ n, SpectralPlacementPrices K (X n)) :
    SpectralPlacementPrices K (Space (U := U) (X := X) (o := o)) :=
  blowupFamily P U (fun _ ↦ 1) (fun _ ↦ zero_lt_one) (fun n x ↦ (rep x).val n)
    (point (⟨o, 0, by simp⟩ : Bounded U X o))
    (fun x y ↦ by simpa only [div_one, point_rep] using tendsto_point_dist (rep x) (rep y))

/-- The ultralimit prices simultaneously agree with the limits on every
bounded representative of every finite placed tensor. -/
theorem metricLimit_price_tendsto (U : Ultrafilter ℕ) (P : ∀ n, SpectralPlacementPrices K (X n))
    {I : Type} [Fintype I] (T : Raw.{0} I K) (p : I → Bounded U X o) :
    Tendsto (fun n ↦ (P n).price T (fun i ↦ (p i).val n)) (U : Filter ℕ)
      (𝓝 ((metricLimit U P).price T (point ∘ p))) := by
  change Tendsto _ _ (𝓝 (limUnder (U : Filter ℕ)
    (fun n ↦ (P n).price T (fun i ↦ (rep (point (p i))).val n) / 1)))
  simp only [div_one]
  exact tendsto_metricLimitPrice _ _ (fun n ↦ (P n).collapsed T) (fun n ↦ (P n).transport T) p

end SpectralPlacementPrices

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


/-! # The increasing union of finite spectral extensions

Each stage embeds into a single pointed ultralimit by following the site
through all later stages. The union of these images is closed under taking
midpoints and inherits every tensor price from the ultralimit.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace MidpointTower

open Filter Topology HyperbolicObstruction MetricLimit SiteTensor

variable {K : Type*} [Field K] (T : MidpointTower K)

def push {n m : ℕ} (h : n ≤ m) (x : (T.stage n).carrier) : (T.stage m).carrier :=
  Nat.leRecOn (C := fun i ↦ (T.stage i).carrier) h (fun {i} ↦ (T.step i).map) x

private theorem push_trans {n m k : ℕ} (h : n ≤ m) (h' : m ≤ k) (x : (T.stage n).carrier) :
    T.push (h.trans h') x = T.push h' (T.push h x) :=
  Nat.leRecOn_trans (C := fun i ↦ (T.stage i).carrier) h h' x

private def pushEmbedding {n m : ℕ} (h : n ≤ m) :
    PriceEmbedding (T.stage n).prices (T.stage m).prices where
  map := T.push h
  isometry := by
    induction m, h using Nat.le_induction with
    | base =>
      apply Isometry.of_dist_eq
      intro x y
      simp only [push, Nat.leRecOn_self]
    | succ m h ih =>
      apply Isometry.of_dist_eq
      intro x y
      simpa only [push, Nat.leRecOn_succ h, (T.step m).isometry.dist_eq] using ih.dist_eq x y
  price := by
    intro I _ R p
    induction m, h using Nat.le_induction with
    | base => simp [push, Function.comp_def, Nat.leRecOn_self]
    | succ m h ih =>
      rw [← ih, ← (T.step m).price R (T.push h ∘ p)]
      simp only [push, Function.comp_def, Nat.leRecOn_succ h]

variable (o : (T.stage 0).carrier)

abbrev basepoint (n : ℕ) := T.push (Nat.zero_le n) o

abbrev tailU := Ultrafilter.of (atTop : Filter ℕ)

private def sectionAt (n : ℕ) (x : (T.stage n).carrier) :
    Bounded tailU (fun i ↦ (T.stage i).carrier) (T.basepoint o) where
  val k := if h : n ≤ k then T.push h x else T.basepoint o k
  bound := by
    refine ⟨dist (T.basepoint o n) x, fun k ↦ ?_⟩
    split_ifs with h
    · change dist (T.push (Nat.zero_le k) o) _ ≤ _
      rw [T.push_trans (Nat.zero_le n) h]
      exact ((T.pushEmbedding h).isometry.dist_eq _ _).le
    · simp [dist_nonneg]

abbrev ambient := Space (U := tailU) (X := fun i ↦ (T.stage i).carrier) (o := T.basepoint o)

abbrev prices : SpectralPlacementPrices K (T.ambient o) :=
  SpectralPlacementPrices.metricLimit tailU (fun n ↦ (T.stage n).prices)

private def embed (n : ℕ) : PriceEmbedding (T.stage n).prices (T.prices o) where
  map x := point (T.sectionAt o n x)
  isometry := by
    apply Isometry.of_dist_eq
    intro x y
    apply tendsto_nhds_unique (tendsto_point_dist (T.sectionAt o n x) (T.sectionAt o n y))
    apply tendsto_const_nhds.congr'
    filter_upwards [Ultrafilter.of_le (atTop : Filter ℕ) (eventually_ge_atTop n)] with k hk
    simpa only [sectionAt, dif_pos hk, pushEmbedding] using ((T.pushEmbedding hk).isometry.dist_eq x y).symm
  price := by
    intro I _ R p
    apply tendsto_nhds_unique (SpectralPlacementPrices.metricLimit_price_tendsto tailU
      (fun k ↦ (T.stage k).prices) R (T.sectionAt o n ∘ p))
    apply tendsto_const_nhds.congr'
    filter_upwards [Ultrafilter.of_le (atTop : Filter ℕ) (eventually_ge_atTop n)] with k hk
    exact (by simpa only [Function.comp_def, sectionAt, dif_pos hk, pushEmbedding] using
      ((T.pushEmbedding hk).price R p).symm)

private theorem embed_push {n m : ℕ} (h : n ≤ m) (x : (T.stage n).carrier) :
    (T.embed o m).map (T.push h x) = (T.embed o n).map x := by
  apply dist_eq_zero.mp
  apply tendsto_nhds_unique (tendsto_point_dist (T.sectionAt o m (T.push h x)) (T.sectionAt o n x))
  apply tendsto_const_nhds.congr'
  filter_upwards [Ultrafilter.of_le (atTop : Filter ℕ) (eventually_ge_atTop m)] with k hk
  simp only [sectionAt, dif_pos hk, dif_pos (h.trans hk), T.push_trans h hk, dist_self]

/-- The union of the finite stages is a metric spectral space with exact
midpoints, preserving the placement prices of the first stage. -/
theorem exists_midpoint_union (o : (T.stage 0).carrier) :
    ∃ (X : Type) (_ : MetricSpace X) (P : SpectralPlacementPrices K X),
      Nonempty (PriceEmbedding (T.stage 0).prices P) ∧
      ∀ a b : X, ∃ m, IsWireMidpoint a b m := by
  classical
  let S : Set (T.ambient o) := ⋃ n, Set.range (T.embed o n).map
  let ι (n : ℕ) (x : (T.stage n).carrier) : S :=
    ⟨(T.embed o n).map x, Set.mem_iUnion.mpr ⟨n, x, rfl⟩⟩
  let P := (T.prices o).pullback (Subtype.val : S → _) isometry_subtype_coe
  let f : PriceEmbedding (T.stage 0).prices P := {
    map := ι 0
    isometry := (T.embed o 0).isometry
    price := (T.embed o 0).price }
  refine ⟨S, inferInstance, P, ⟨f⟩, ?_⟩
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  obtain ⟨i, x, rfl⟩ := Set.mem_iUnion.mp ha
  obtain ⟨j, y, rfl⟩ := Set.mem_iUnion.mp hb
  let k := max i j
  let u := T.push (le_max_left i j) x
  let v := T.push (le_max_right i j) y
  obtain ⟨m, hm⟩ := T.midpoint k u v
  refine ⟨ι (k+1) m, ?_⟩
  change IsWireMidpoint ((T.embed o i).map x) ((T.embed o j).map y) ((T.embed o (k+1)).map m)
  have eqstep (w : (T.stage k).carrier) :
      (T.embed o (k+1)).map ((T.step k).map w) = (T.embed o k).map w := by
    simpa only [push, Nat.leRecOn_succ'] using T.embed_push o (Nat.le_succ k) w
  have h := hm.map (T.embed o (k+1)).isometry
  rw [eqstep, eqstep] at h
  dsimp only [u, v, k] at h
  rwa [T.embed_push, T.embed_push] at h

end MidpointTower

end

end SpectralBooks
end LinearAlgebra
end OAI

end
end

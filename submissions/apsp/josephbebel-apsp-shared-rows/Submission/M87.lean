module

public import Mathlib
public import Submission.M58
public import Submission.M76
public import Submission.M80
public import Submission.M81
public import Submission.M82
public import Submission.M84
public import Submission.M86
public import Submission.M92
set_option autoImplicit true
set_option maxHeartbeats 800000


-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/FiniteFanData.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/ConeApexProducer.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/IndexedFanCounts.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/IndexedFanCards.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/WalkTurnTransport.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/WalkRadialBoundary.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/WalkApexAggregate.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/ActualWeights.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/WalkTriangleTransport.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/ActualFaceCounts.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/FanActivation.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/ActualLayers.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/ActualContact.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/IndexedPayment.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/WalkPayment.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/ActualRawCount.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/ActualRawAccount.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/ActualFragment.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/ActualPartition.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/ActualDegree.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/RelativeApexProducer.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/RelativeTurnTransport.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/RelativeRadialBoundary.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/RelativeApexAggregate.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/RelativeTriangleTransport.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/RelativeWeights.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/RelativeContact.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/RelativeFaceCounts.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/RelativeLayers.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/RelativePayment.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/RelativeRawCount.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/RelativeRawAccount.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/RelativeFragment.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/RelativePartitionEstimate.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/RelativeInteriorCount.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/RelativeGlobalStep.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/BasedTriangleContraction.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

section

@[expose] public section


namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.FanLink
open Equiv
namespace Mark
variable {F G : Type*}
def map (e : F ≃ G) : Mark F → Mark G
  | absent => absent
  | triangle => triangle
  | top f => top (e f)
@[simp] lemma map_absent (e : F ≃ G) (m : Mark F) : map e m = absent ↔ m = absent := by cases m <;> simp [map]
@[simp] lemma map_triangle (e : F ≃ G) (m : Mark F) : map e m = triangle ↔ m = triangle := by cases m <;> simp [map]
@[simp] lemma map_top (e : F ≃ G) (m : Mark F) (g : G) : map e m = top g ↔ m = top (e.symm g) := by
  cases m <;> simp [map,Equiv.eq_symm_apply]
end Mark

/-- The same local finite-link data, with natural geometric index types.
`toFin` is only a change of finite coordinates, not an additional assumption. -/
structure IndexedFanData (I F O : Type*) (L : I → Type*) [Fintype I] [Fintype F] [Fintype O]
    [∀ z, Fintype (L z)] where
  next : (z : I) → Equiv.Perm (L z)
  cyclic : ∀ z, IsCyclic (next z)
  mark : (z : I) → L z → Mark F
  line : (z : I) → L z → Bool
  occurrence : F → O
  represented : ∀ z, ∃ i, mark z i ≠ .absent
  card_le : ∀ z, Fintype.card (L z) ≤ 5
  no_fixed : ∀ z i, next z i ≠ i
  bipartite : ∀ z i, mark z i = .triangle → line z i ≠ line z (next z i)
  no_backtrack : ∀ z i, mark z i = .triangle → mark z (next z i) = .triangle → next z (next z i) ≠ i
  no_same_side : ∀ z i f g, mark z i = .top f → mark z (next z i) = .top g → occurrence f ≠ occurrence g
  unique_turn : ∀ (p q : Σ z, L z) f, mark p.1 p.2 = .top f → mark q.1 q.2 = .top f → p = q

namespace IndexedFanData
variable {I F O : Type*} {L : I → Type*} [Fintype I] [Fintype F] [Fintype O]
  [∀ z, Fintype (L z)] (D : IndexedFanData I F O L)

def numberLink (_D : IndexedFanData I F O L) (z : Fin (Fintype.card I)) : ℕ := Fintype.card (L ((Fintype.equivFin I).symm z))

def linkEquiv (z : Fin (Fintype.card I)) :
    L ((Fintype.equivFin I).symm z) ≃ Fin (D.numberLink z) := Fintype.equivFin _

def nextFin (z : Fin (Fintype.card I)) : Equiv.Perm (Fin (D.numberLink z)) :=
  (D.linkEquiv z).permCongr (D.next ((Fintype.equivFin I).symm z))

lemma nextFin_symm (z : Fin (Fintype.card I)) (i : Fin (D.numberLink z)) :
    (D.linkEquiv z).symm (D.nextFin z i) =
      D.next ((Fintype.equivFin I).symm z) ((D.linkEquiv z).symm i) := by
  simp [nextFin,Equiv.permCongr_apply]

lemma nextFin_cyclic (z : Fin (Fintype.card I)) : IsCyclic (D.nextFin z) := by
  intro i j
  obtain ⟨k,hk⟩ := D.cyclic ((Fintype.equivFin I).symm z)
    ((D.linkEquiv z).symm i) ((D.linkEquiv z).symm j)
  refine ⟨k,?_⟩
  have he : D.nextFin z ^ k = (D.linkEquiv z).permCongr
      (D.next ((Fintype.equivFin I).symm z) ^ k) :=
    (map_pow (D.linkEquiv z).permCongrHom _ _).symm
  rw [he,Equiv.permCongr_apply,hk,Equiv.apply_symm_apply]

def markFin (z : Fin (Fintype.card I)) (i : Fin (D.numberLink z)) : Mark (Fin (Fintype.card F)) :=
  Mark.map (Fintype.equivFin F) (D.mark ((Fintype.equivFin I).symm z) ((D.linkEquiv z).symm i))

def decode : (Σ z, Fin (D.numberLink z)) → Σ z, L z := fun p =>
  ⟨(Fintype.equivFin I).symm p.1,(D.linkEquiv p.1).symm p.2⟩

lemma decode_injective : Function.Injective D.decode := by
  intro p q h
  have hz : p.1 = q.1 := (Fintype.equivFin I).symm.injective (congrArg Sigma.fst h)
  rcases p with ⟨z,i⟩; rcases q with ⟨y,j⟩
  dsimp at hz
  subst y
  have h' := Sigma.mk.inj h
  have hij : i = j := (D.linkEquiv z).symm.injective (eq_of_heq h'.2)
  subst j
  rfl

/-- Transport to the already proved finite-coordinate fan inequality. -/
def toFin : FanData (Fintype.card I) (Fintype.card F) (Fintype.card O) where
  n := D.numberLink
  next := D.nextFin
  cyclic := D.nextFin_cyclic
  mark := D.markFin
  line := fun z i => D.line ((Fintype.equivFin I).symm z) ((D.linkEquiv z).symm i)
  occurrence := fun f => Fintype.equivFin O (D.occurrence ((Fintype.equivFin F).symm f))
  represented := by
    intro z
    obtain ⟨x,hx⟩ := D.represented ((Fintype.equivFin I).symm z)
    refine ⟨D.linkEquiv z x,?_⟩
    simpa only [markFin,ne_eq,Mark.map_absent,Equiv.symm_apply_apply] using hx
  card_le := fun z => D.card_le _
  no_fixed := by
    intro z i h
    have hh := congrArg (D.linkEquiv z).symm h
    rw [D.nextFin_symm] at hh
    exact D.no_fixed _ _ hh
  bipartite := by
    intro z i h
    simp only [markFin,Mark.map_triangle] at h
    simpa only [D.nextFin_symm] using D.bipartite _ _ h
  no_backtrack := by
    intro z i hi hj he
    simp only [markFin,Mark.map_triangle,D.nextFin_symm] at hi hj
    have hh := congrArg (D.linkEquiv z).symm he
    simp only [D.nextFin_symm] at hh
    exact D.no_backtrack _ _ hi hj hh
  no_same_side := by
    intro z i f g hf hg he
    simp only [markFin,Mark.map_top,D.nextFin_symm] at hf hg
    exact D.no_same_side _ _ _ _ hf hg ((Fintype.equivFin O).injective he)
  unique_turn := by
    intro p q f hp hq
    simp only [markFin,Mark.map_top] at hp hq
    exact D.decode_injective (D.unique_turn (D.decode p) (D.decode q) _ hp hq)

end IndexedFanData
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
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation
open PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{u} (walkTarget n w d c hc f))
variable (select : P.Face → Bool)

abbrev SelectedOccurrence := {a : Top n w // ∃ F : P.Face, select F = true ∧ P.faceKind F = .inl a}

noncomputable instance : Fintype (SelectedOccurrence n w d c hc f P select) := Fintype.ofFinite _

variable (b : Fan n w)

def selectedOccurrence' (F : SelectedTop n w d c hc f P select b) :
    SelectedOccurrence n w d c hc f P select :=
  ⟨selectedOccurrence n w d c hc f P select b F,F.val,F.property.1,
    selectedOccurrence_kind n w d c hc f P select b F⟩

/-- The actual selected fragment of an actual normalized genus-zero mapped
picture supplies EVERY field of the local fan-link data. No apex bound,
no triangle-link normality and no contact separation is assumed. -/
def indexedFanData (hs : P.Simple) (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w)) :
    FanLink.IndexedFanData (ApexInstance n w d c hc f P select b)
      (SelectedTop n w d c hc f P select b) (SelectedOccurrence n w d c hc f P select)
      (fun z => P.Link z.val) where
  next := fun z => P.linkNext z.val
  cyclic := fun z => P.link_cyclic z.val
  mark := fragmentMark n w d c hc f P select b
  line := fun _ x => dartPart n w (walkLabel n w d (P.index x.val))
  occurrence := selectedOccurrence' n w d c hc f P select b
  represented := fragment_represented n w d c hc f P select b
  card_le := fragment_card n w d c hc f P select b hrad
  no_fixed := fragment_no_fixed n w d c hc f P select b hm hred
  bipartite := fragment_bipartite n w d c hc f P select b hm
  no_backtrack := fragment_no_backtrack n w d c hc f P select b hm hred
  no_same_side := by
    intro z x F G hx hy h
    exact fragment_no_same_side n w d c hc f P select b hred z x F G hx hy (congrArg Subtype.val h)
  unique_turn := fragment_unique_turn n w d c hc f P select b hs



end HyperbolicObstruction.ConeSkeleton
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
attribute [local instance] Classical.propDecidable
namespace Mark
@[simp] lemma plain_map {F G : Type*} (e : F ≃ G) (m : Mark F) :
    (map e m).plain = m.plain := by cases m <;> rfl
end Mark
namespace IndexedFanData
variable {I F O : Type*} {L : I → Type*} [Fintype I] [Fintype F] [Fintype O]
  [∀ z, Fintype (L z)] (D : IndexedFanData I F O L)

def state (z : I) := Mark.plain ∘ D.mark z
def triangles : ℕ := ∑ z, Q (D.state z)
def turns : ℕ := ∑ z, T (D.state z)
def payments : ℕ := ∑ z, P (D.next z) (D.state z) (D.line z)
def boundary : ℕ := ∑ z, B (D.next z) (D.state z)
def isPartial (z : I) : Prop := ∃ i, D.mark z i = .absent
def partialCount : ℕ := ∑ z, if D.isPartial z then 1 else 0
def multiplicity (a : O) : ℕ := Fintype.card {f : F // D.occurrence f = a}
def maxMultiplicity : ℕ := Finset.univ.sup D.multiplicity
def weight : ℕ := max (Fintype.card I) D.maxMultiplicity

lemma sum_transport (g : (z : I) → L z → ℕ) :
    (∑ z : Fin (Fintype.card I), ∑ i : Fin (D.numberLink z),
      g ((Fintype.equivFin I).symm z) ((D.linkEquiv z).symm i)) = ∑ z, ∑ i, g z i := by
  calc
    _ = ∑ z : Fin (Fintype.card I), ∑ i, g ((Fintype.equivFin I).symm z) i :=
      Finset.sum_congr rfl (fun z _ => Equiv.sum_comp (D.linkEquiv z).symm _)
    _ = _ := Equiv.sum_comp (Fintype.equivFin I).symm (fun z : I => ∑ i : L z, g z i)


lemma triangles_toFin : D.toFin.triangles = D.triangles := by
  change (∑ z : Fin (Fintype.card I), ∑ i : Fin (D.numberLink z), (D.markFin z i).plain.f) = _
  simp only [markFin,Mark.plain_map]
  exact D.sum_transport (fun z i => (D.state z i).f)
lemma turns_toFin : D.toFin.turns = D.turns := by
  change (∑ z : Fin (Fintype.card I), ∑ i : Fin (D.numberLink z), (D.markFin z i).plain.turn) = _
  simp only [markFin,Mark.plain_map]
  exact D.sum_transport (fun z i => (D.state z i).turn)
lemma payments_toFin : D.toFin.payments = D.payments := by
  change (∑ z : Fin (Fintype.card I), ∑ i : Fin (D.numberLink z), (D.markFin z i).plain.turn *
    (State.bit (!(D.line ((Fintype.equivFin I).symm z) ((D.linkEquiv z).symm i))) +
     State.bit (!(D.line ((Fintype.equivFin I).symm z) ((D.linkEquiv z).symm (D.nextFin z i)))))) = _
  simp only [markFin,Mark.plain_map,D.nextFin_symm]
  exact D.sum_transport (fun z i => (D.state z i).turn *
    (State.bit (!(D.line z i)) + State.bit (!(D.line z (D.next z i)))))
lemma boundary_toFin : D.toFin.boundary = D.boundary := by
  change (∑ z : Fin (Fintype.card I), ∑ i : Fin (D.numberLink z),
    State.boundary (D.markFin z i).plain (D.markFin z (D.nextFin z i)).plain) = _
  simp only [markFin,Mark.plain_map,D.nextFin_symm]
  exact D.sum_transport (fun z i => State.boundary (D.state z i) (D.state z (D.next z i)))

lemma partial_toFin (z : Fin (Fintype.card I)) :
    D.toFin.isPartial z ↔ D.isPartial ((Fintype.equivFin I).symm z) := by
  simp only [FanData.isPartial,toFin,markFin,Mark.map_absent,isPartial]
  constructor
  · rintro ⟨i,hi⟩; exact ⟨(D.linkEquiv z).symm i,hi⟩
  · rintro ⟨i,hi⟩; exact ⟨D.linkEquiv z i,by simpa only [Equiv.symm_apply_apply] using hi⟩
lemma partialCount_toFin : D.toFin.partialCount = D.partialCount := by
  simp only [FanData.partialCount,D.partial_toFin,partialCount]
  exact Equiv.sum_comp (Fintype.equivFin I).symm (fun z : I => if D.isPartial z then (1 : ℕ) else 0)
lemma multiplicity_toFin (a : Fin (Fintype.card O)) :
    D.toFin.multiplicity a = D.multiplicity ((Fintype.equivFin O).symm a) := by
  apply Fintype.card_congr
  apply Equiv.subtypeEquiv (Fintype.equivFin F).symm
  intro f
  change Fintype.equivFin O (D.occurrence ((Fintype.equivFin F).symm f)) = a ↔ _
  exact (Equiv.eq_symm_apply _).symm
lemma maxMultiplicity_toFin : D.toFin.maxMultiplicity = D.maxMultiplicity := by
  change Finset.univ.sup (fun a => D.toFin.multiplicity a) = Finset.univ.sup D.multiplicity
  simp_rw [D.multiplicity_toFin]
  apply le_antisymm
  · apply Finset.sup_le
    intro a _
    exact Finset.le_sup (f := D.multiplicity) (Finset.mem_univ _)
  · apply Finset.sup_le
    intro a _
    have hh := Finset.le_sup (s := Finset.univ) (f := fun a => D.multiplicity ((Fintype.equivFin O).symm a))
      (Finset.mem_univ (Fintype.equivFin O a))
    simpa only [Equiv.symm_apply_apply] using hh
lemma weight_toFin : D.toFin.weight = D.weight := by
  simp only [FanData.weight,weight,D.maxMultiplicity_toFin]

/-- Coordinate-free apex estimate. -/
theorem apex_bound :
    (D.turns : ℝ) + 2 * ((D.weight : ℝ) - Fintype.card F) ≤
      ((D.triangles : ℝ) + D.payments) / 2 + 2 * D.partialCount := by
  simpa only [D.turns_toFin,D.weight_toFin,D.triangles_toFin,D.payments_toFin,D.partialCount_toFin]
    using D.toFin.apex_bound
lemma triangles_le : D.triangles ≤ 5 * D.weight := by
  simpa only [D.triangles_toFin,D.weight_toFin] using D.toFin.triangles_le
lemma partial_le_boundary : 2 * D.partialCount ≤ D.boundary := by
  simpa only [D.partialCount_toFin,D.boundary_toFin] using D.toFin.partial_le_boundary

end IndexedFanData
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
namespace HyperbolicObstruction.FanLink.IndexedFanData
attribute [local instance] Classical.propDecidable
variable {I F O : Type*} {L : I → Type*} [Fintype I] [Fintype F] [Fintype O]
  [∀ z, Fintype (L z)] (D : IndexedFanData I F O L)

abbrev TurnIndex := {p : Σ z,L z // ∃ f, D.mark p.1 p.2 = Mark.top f}
abbrev TriangleIndex := {p : Σ z,L z // D.mark p.1 p.2 = Mark.triangle}

lemma turnIndex_card : Fintype.card D.TurnIndex = D.turns := by
  rw [show Fintype.card D.TurnIndex = _ from Fintype.card_subtype _]
  have hh := Finset.sum_boole (R := ℕ)
    (fun p : Σ z,L z => ∃ f, D.mark p.1 p.2 = Mark.top f) Finset.univ
  simp only [Nat.cast_id] at hh
  rw [← hh,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro i _
  cases he : D.mark z i <;> simp [he,state,Mark.plain,State.turn]

lemma triangleIndex_card : Fintype.card D.TriangleIndex = D.triangles := by
  rw [show Fintype.card D.TriangleIndex = _ from Fintype.card_subtype _]
  have hh := Finset.sum_boole (R := ℕ)
    (fun p : Σ z,L z => D.mark p.1 p.2 = Mark.triangle) Finset.univ
  simp only [Nat.cast_id] at hh
  rw [← hh,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro i _
  cases he : D.mark z i <;> simp [he,state,Mark.plain,State.f]

abbrev BoundaryIndex := {p : Σ z,L z // (D.state p.1 p.2).active ≠
  (D.state p.1 (D.next p.1 p.2)).active}

lemma boundaryIndex_card : Fintype.card D.BoundaryIndex = D.boundary := by
  rw [show Fintype.card D.BoundaryIndex = _ from Fintype.card_subtype _]
  have hh := Finset.sum_boole (R := ℕ)
    (fun p : Σ z,L z => (D.state p.1 p.2).active ≠ (D.state p.1 (D.next p.1 p.2)).active) Finset.univ
  simp only [Nat.cast_id] at hh
  rw [← hh,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : (D.state z i).active = (D.state z (D.next z i)).active <;>
    simp [State.boundary,h]

section Family
variable {J : Type*} [Fintype J] {I F : J → Type*} {O : Type*}
  {L : (j : J) → I j → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (F j)]
  [Fintype O] [∀ j z, Fintype (L j z)]
  (D : (j : J) → IndexedFanData (I j) (F j) O (L j))
lemma family_turnIndex_card : Fintype.card (Σ j, (D j).TurnIndex) = ∑ j, (D j).turns := by
  rw [Fintype.card_sigma]
  exact Finset.sum_congr rfl (fun j _ => (D j).turnIndex_card)
lemma family_natTurnIndex_card : Nat.card (Σ j, (D j).TurnIndex) = ∑ j, (D j).turns := by
  rw [Nat.card_eq_fintype_card]
  exact family_turnIndex_card D
lemma family_natBoundaryIndex_card : Nat.card (Σ j, (D j).BoundaryIndex) = ∑ j, (D j).boundary := by
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma]
  exact Finset.sum_congr rfl (fun j _ => (D j).boundaryIndex_card)
lemma family_natTriangleIndex_card : Nat.card (Σ j, (D j).TriangleIndex) = ∑ j, (D j).triangles := by
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma]
  exact Finset.sum_congr rfl (fun j _ => (D j).triangleIndex_card)
end Family
end HyperbolicObstruction.FanLink.IndexedFanData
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
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{u} (walkTarget n w d c hc f))
variable (select : P.Face → Bool)


variable (hs : P.Simple) (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
  (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w))

abbrev AllTurnIndex := Σ b : Fan n w,
  (indexedFanData n w d c hc f P select b hs hm hred hrad).TurnIndex

def allTurnDart (p : AllTurnIndex n w d c hc f P select hs hm hred hrad) :
    TopTurnDart n w d c hc f P select := by
  refine ⟨p.2.val.2.val,?_,instance_apex n w d c hc f P select p.1 p.2.val.1 p.2.val.2,?_⟩
  · by_contra hh
    have he := (mark_absent n w d c hc f P select p.1 p.2.val.1 p.2.val.2).mpr hh
    obtain ⟨F,hF⟩ := p.2.property
    change fragmentMark n w d c hc f P select p.1 p.2.val.1 p.2.val.2 = .top F at hF
    rw [he] at hF
    cases hF
  · obtain ⟨F,hF⟩ := p.2.property
    obtain ⟨e,he⟩ := mark_top_index n w d c hc f P select p.1 p.2.val.1 p.2.val.2 F hF
    rw [he]; rfl

lemma allTurnDart_surjective : Function.Surjective
    (allTurnDart n w d c hc f P select hs hm hred hrad) := by
  intro x
  obtain ⟨b,hb⟩ : ∃ b, start n w (walkLabel n w d (P.index x.val)) = .inr b := by
    cases he : start n w (walkLabel n w d (P.index x.val)) with
    | inl a => have hh := x.property.2.1; rw [he] at hh; cases hh
    | inr b => exact ⟨b,rfl⟩
  let z := apexInstanceAt n w d c hc f P select b x.val x.property.1 hb
  let y : P.Link z.val := ⟨x.val,rfl⟩
  have ht : ∃ a e, P.index x.val = .inl (a,e) := by
    cases he : P.index x.val with
    | inl s => exact ⟨s.1,s.2,rfl⟩
    | inr s => have hh := x.property.2.2; rw [he] at hh; cases hh
  have hmark : ∃ F, fragmentMark n w d c hc f P select b z y = .top F := by
    unfold fragmentMark
    exact ⟨_,by rw [dif_pos x.property.1,dif_pos ht]⟩
  exact ⟨⟨b,⟨⟨z,y⟩,hmark⟩⟩,Subtype.ext rfl⟩

lemma allTurnIndex_card :
    Fintype.card (AllTurnIndex n w d c hc f P select hs hm hred hrad) =
      ∑ b : Fan n w, (indexedFanData n w d c hc f P select b hs hm hred hrad).turns := by
  rw [← Nat.card_eq_fintype_card]
  exact FanLink.IndexedFanData.family_natTurnIndex_card
    (fun b => indexedFanData n w d c hc f P select b hs hm hred hrad)

/-- All selected top apex darts are really fan turns. Together with the
actual macro cycle bound this supplies the source `sum d_z >= 3T`. -/
theorem actual_turns_ge (hb : P.NoBigon) :
    3 * Fintype.card (SelectedTopFace n w d c hc f P select) ≤
      ∑ b : Fan n w, (indexedFanData n w d c hc f P select b hs hm hred hrad).turns := by
  have h1 := selected_top_turns_ge n w d c hc f P select hs hb
  have h2 := Fintype.card_le_of_surjective _
    (allTurnDart_surjective n w d c hc f P select hs hm hred hrad)
  exact h1.trans (h2.trans_eq (allTurnIndex_card n w d c hc f P select hs hm hred hrad))

end HyperbolicObstruction.ConeSkeleton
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
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{u} (walkTarget n w d c hc f))
variable (select : P.Face → Bool)

def walkApex (x : P.Dart) := isApex n w (start n w (walkLabel n w d (P.index x)))
def walkSelected (x : P.Dart) := select (P.faceClass x)
def walkRadial (x : P.Dart) : Prop := isLetter n w (walkLabel n w d (P.index x)) = false

abbrev RadialBoundarySide := P.pairing.BoundarySide (fun x => walkSelected n w d c hc f P select x = true)
  (walkRadial n w d c hc f P)

lemma walk_apex_previous (x : P.Dart) :
    walkApex n w d c hc f P (P.pairing.vertex⁻¹ x) = walkApex n w d c hc f P x := by
  exact congrArg (isApex n w) (walk_start_link_constant n w d c hc f P
    (sameCycle_inv.mp (SameCycle.rfl.apply_left)))
lemma walk_apex_paired (x : P.Dart) (hx : walkApex n w d c hc f P x = true) :
    walkApex n w d c hc f P (P.pairing.edge x) = false := by
  change isApex n w (start n w (walkLabel n w d (P.index (P.pairing.edge x)))) = false
  have he : walkLabel n w d (P.index (P.pairing.edge x)) = rev n w (walkLabel n w d (P.index x)) := P.paired x
  rw [he]
  exact radial n w _ hx
lemma walk_apex_radial (x : P.Dart) (hx : walkApex n w d c hc f P x = true) :
    walkRadial n w d c hc f P x := by
  change isApex n w (start n w (walkLabel n w d (P.index x))) = true at hx
  change isLetter n w (walkLabel n w d (P.index x)) = false
  generalize hh : walkLabel n w d (P.index x) = l at *
  rcases l with ⟨e,o⟩
  cases e with
  | inl a => cases hx
  | inr e => rfl
lemma walk_radial_paired (x : P.Dart) :
    walkRadial n w d c hc f P (P.pairing.edge x) ↔ walkRadial n w d c hc f P x := by
  unfold walkRadial
  have he : walkLabel n w d (P.index (P.pairing.edge x)) = rev n w (walkLabel n w d (P.index x)) := P.paired x
  rw [he]
  rfl

lemma walk_transitions_le_boundary : Fintype.card
    (P.pairing.VertexTransition (walkApex n w d c hc f P) (walkSelected n w d c hc f P select)) ≤
    Fintype.card (RadialBoundarySide n w d c hc f P select) := by
  apply P.pairing.vertex_transitions_le_boundary
  · intro x; exact congrArg select (P.faceClass_apply x)
  · exact walk_apex_previous n w d c hc f P
  · exact walk_apex_paired n w d c hc f P
  · exact walk_apex_radial n w d c hc f P
  · exact walk_radial_paired n w d c hc f P

lemma fragment_active (b : Fan n w) (z : ApexInstance n w d c hc f P select b) (x : P.Link z.val) :
    (fragmentMark n w d c hc f P select b z x).plain.active = select (P.faceClass x.val) := by
  unfold fragmentMark
  split_ifs with hs ht <;> simp_all [FanLink.Mark.plain,FanLink.State.active]

/-- Tags on actual apex corners are determined by their source dart. -/
lemma apexCorner_injective : Function.Injective
    (fun p : Σ b : Fan n w, Σ z : ApexInstance n w d c hc f P select b, P.Link z.val => p.2.2.val) := by
  rintro ⟨b,z,x⟩ ⟨a,y,k⟩ h
  have hb : b = a := Sum.inr.inj ((instance_start n w d c hc f P select b z x).symm.trans
    ((congrArg (fun t => start n w (walkLabel n w d (P.index t))) h).trans
      (instance_start n w d c hc f P select a y k)))
  subst a
  have hz : z = y := Subtype.ext (x.property.symm.trans ((congrArg P.vertexClass h).trans k.property))
  subst y
  exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Subtype.ext h))))

variable (hs : P.Simple) (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
  (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w))

abbrev AllBoundaryIndex := Σ b : Fan n w,
  (indexedFanData n w d c hc f P select b hs hm hred hrad).BoundaryIndex

def boundaryTransition (p : AllBoundaryIndex n w d c hc f P select hs hm hred hrad) :
    P.pairing.VertexTransition (walkApex n w d c hc f P) (walkSelected n w d c hc f P select) := by
  refine ⟨p.2.val.2.val,instance_apex n w d c hc f P select p.1 p.2.val.1 p.2.val.2,?_⟩
  have hh := p.2.property
  change (fragmentMark n w d c hc f P select p.1 p.2.val.1 p.2.val.2).plain.active ≠
    (fragmentMark n w d c hc f P select p.1 p.2.val.1 (P.linkNext p.2.val.1.val p.2.val.2)).plain.active at hh
  rw [fragment_active,fragment_active] at hh
  exact hh

lemma boundaryTransition_injective : Function.Injective
    (boundaryTransition n w d c hc f P select hs hm hred hrad) := by
  intro p q h
  have hh : (⟨p.1,p.2.val⟩ : Σ b : Fan n w, Σ z : ApexInstance n w d c hc f P select b, P.Link z.val) =
      ⟨q.1,q.2.val⟩ := apexCorner_injective n w d c hc f P select (congrArg Subtype.val h)
  rcases p with ⟨b,x⟩; rcases q with ⟨a,y⟩
  have hb : b = a := congrArg Sigma.fst hh
  subst a
  have hv : x.val = y.val := eq_of_heq (Sigma.mk.inj_iff.mp hh).2
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext hv))

lemma allBoundaryIndex_card : Fintype.card (AllBoundaryIndex n w d c hc f P select hs hm hred hrad) =
    ∑ b : Fan n w, (indexedFanData n w d c hc f P select b hs hm hred hrad).boundary := by
  rw [← Nat.card_eq_fintype_card]
  exact FanLink.IndexedFanData.family_natBoundaryIndex_card
    (fun b => indexedFanData n w d c hc f P select b hs hm hred hrad)

/-- The partial-apex error is paid by actual radial boundary sides. No
radial-side accounting identity is supplied as an extra hypothesis. -/
theorem actual_radial_sides :
    (∑ b : Fan n w, (indexedFanData n w d c hc f P select b hs hm hred hrad).boundary) ≤
      Fintype.card (RadialBoundarySide n w d c hc f P select) := by
  rw [← allBoundaryIndex_card n w d c hc f P select hs hm hred hrad]
  exact (Fintype.card_le_of_injective _
    (boundaryTransition_injective n w d c hc f P select hs hm hred hrad)).trans
    (walk_transitions_le_boundary n w d c hc f P select)

end HyperbolicObstruction.ConeSkeleton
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
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{u} (walkTarget n w d c hc f)) (select : P.Face → Bool)
variable (hs : P.Simple) (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
  (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w))

/-- The summed apex estimate is now a theorem about the actual selected
mixed-picture faces. All nominal slots, turns, partial links and radial
boundary sides are extracted from the picture itself. -/
theorem actual_nominal_apex (hb : P.NoBigon) :
    3 * (Fintype.card (SelectedTopFace n w d c hc f P select) : ℝ) +
      2 * ((∑ b : Fan n w, ((indexedFanData n w d c hc f P select b hs hm hred hrad).weight : ℝ)) -
        7 * Fintype.card (SelectedTopFace n w d c hc f P select)) ≤
    ((∑ b : Fan n w, ((indexedFanData n w d c hc f P select b hs hm hred hrad).triangles : ℝ)) +
      ∑ b : Fan n w, ((indexedFanData n w d c hc f P select b hs hm hred hrad).payments : ℝ))/2 +
      2 * ∑ b : Fan n w, ((indexedFanData n w d c hc f P select b hs hm hred hrad).partialCount : ℝ) := by
  have ha := Finset.sum_le_sum (s := Finset.univ)
    (fun b _ => (indexedFanData n w d c hc f P select b hs hm hred hrad).apex_bound)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_div,← Finset.mul_sum] at ha
  have ht : 3 * (Fintype.card (SelectedTopFace n w d c hc f P select) : ℝ) ≤
      ∑ b : Fan n w, ((indexedFanData n w d c hc f P select b hs hm hred hrad).turns : ℝ) := by
    exact_mod_cast actual_turns_ge n w d c hc f P select hs hm hred hrad hb
  have hslot : (∑ b : Fan n w, (Fintype.card (SelectedTop n w d c hc f P select b) : ℝ)) =
      7 * Fintype.card (SelectedTopFace n w d c hc f P select) := by
    have h0 : (∑ b : Fan n w, Fintype.card (SelectedTop n w d c hc f P select b)) =
        7 * Fintype.card (SelectedTopFace n w d c hc f P select) := by
      convert fragment_slots_eq n w d c hc f P select using 3
    exact_mod_cast h0
  rw [hslot] at ha
  linarith

lemma actual_triangles_le :
    (∑ b : Fan n w, (indexedFanData n w d c hc f P select b hs hm hred hrad).triangles) ≤
      5 * ∑ b : Fan n w, (indexedFanData n w d c hc f P select b hs hm hred hrad).weight := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun b _ => (indexedFanData n w d c hc f P select b hs hm hred hrad).triangles_le)
  simpa only [← Finset.mul_sum] using h

lemma actual_partial_le :
    2 * (∑ b : Fan n w, (indexedFanData n w d c hc f P select b hs hm hred hrad).partialCount) ≤
      Fintype.card (RadialBoundarySide n w d c hc f P select) := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun b _ => (indexedFanData n w d c hc f P select b hs hm hred hrad).partial_le_boundary)
  have h' : 2 * (∑ b : Fan n w, (indexedFanData n w d c hc f P select b hs hm hred hrad).partialCount) ≤
      ∑ b : Fan n w, (indexedFanData n w d c hc f P select b hs hm hred hrad).boundary := by
    simpa only [← Finset.mul_sum] using h
  exact h'.trans (actual_radial_sides n w d c hc f P select hs hm hred hrad)

end HyperbolicObstruction.ConeSkeleton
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

noncomputable section

open scoped BigOperators
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{u} (walkTarget n w d c hc f)) (select : P.Face → Bool)
variable (hs : P.Simple) (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
  (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w))

lemma top_count_le_slot (a : Top n w) (i : Fin 7) :
    Fintype.card (KindFace n w d c hc f P select (.inl a)) ≤
      (indexedFanData n w d c hc f P select (slot n w a i) hs hm hred hrad).weight := by
  by_cases he : Nonempty (KindFace n w d c hc f P select (.inl a))
  · let F := Classical.choice he
    let ao : SelectedOccurrence n w d c hc f P select := ⟨a,F.val,F.property⟩
    let b := slot n w a i
    let D := indexedFanData n w d c hc f P select b hs hm hred hrad
    let g : KindFace n w d c hc f P select (.inl a) →
        {H : SelectedTop n w d c hc f P select b // D.occurrence H = ao} := fun H =>
      ⟨⟨H.val,H.property.1,a,H.property.2,i,rfl⟩,by
        apply Subtype.ext
        exact Sum.inl.inj ((selectedOccurrence_kind n w d c hc f P select b _).symm.trans H.property.2)⟩
    have hcount : Fintype.card (KindFace n w d c hc f P select (.inl a)) ≤ D.multiplicity ao := by
      apply Fintype.card_le_of_injective g
      intro H K h
      exact Subtype.ext (congrArg (fun z => z.val.val) h)
    exact hcount.trans ((Finset.le_sup (f := D.multiplicity) (Finset.mem_univ ao)).trans (le_max_right _ _))
  · have hi : IsEmpty (KindFace n w d c hc f P select (.inl a)) := not_nonempty_iff.mp he
    have hzero : Fintype.card (KindFace n w d c hc f P select (.inl a)) = 0 := Fintype.card_eq_zero_iff.mpr hi
    rw [hzero]
    exact Nat.zero_le _

lemma indexed_weight_congr {b b' : Fan n w} (h : b = b') :
    (indexedFanData n w d c hc f P select b hs hm hred hrad).weight =
    (indexedFanData n w d c hc f P select b' hs hm hred hrad).weight := by
  cases h
  rfl

/-- Weights are the literal selected-face multiplicities and maximum of actual
apex count / same-top slot multiplicity. No contact capacity is a field. -/
def actualWeights : (occurrenceShape n w).Weights (v := Fintype.card (Six n d)) where
  top := fun a => Fintype.card (KindFace n w d c hc f P select (.inl ((enumTop n w).symm a)))
  fan := fun b => (indexedFanData n w d c hc f P select ((enumFan n w).symm b) hs hm hred hrad).weight
  square := fun q => Fintype.card (KindFace n w d c hc f P select (.inr (.inr (.inl ((enumSquare n w).symm q)))))
  six := fun q => Fintype.card (KindFace n w d c hc f P select (.inr (.inr (.inr ((enumSix n d).symm q)))))
  slot := by
    intro a i
    change _ ≤ (indexedFanData n w d c hc f P select
      ((enumFan n w).symm ((enumFan n w) (slot n w ((enumTop n w).symm a) i))) hs hm hred hrad).weight
    rw [indexed_weight_congr n w d c hc f P select hs hm hred hrad ((enumFan n w).symm_apply_apply _)]
    exact top_count_le_slot n w d c hc f P select hs hm hred hrad _ i

lemma actual_position_capacity (hb : P.NoBigon) (p : RawPosition n w d) :
    Fintype.card (RawPositionSide n w d c hc f P select p) ≤
      (actualWeights n w d c hc f P select hs hm hred hrad).position (rawToPosition n w d p) := by
  rcases p with a | (g | (⟨q,i⟩ | ⟨q,i⟩))
  · have hh := raw_multiplicity_le_faces n w d c hc f P select hs hb hm (.inl a)
    simp only [← Nat.card_eq_fintype_card] at hh
    simpa only [actualWeights,Occurrences.Shape.Weights.position,rawToPosition,Equiv.symm_apply_apply,
      rawRepresentative,walkKind,FanLink.IndexedFanData.weight, ← Nat.card_eq_fintype_card] using hh
  · have hh := raw_fan_multiplicity_le n w d c hc f P select hm hred hrad g
    change _ ≤ (indexedFanData n w d c hc f P select
      ((enumFan n w).symm ((enumFan n w) g.1)) hs hm hred hrad).weight
    rw [indexed_weight_congr n w d c hc f P select hs hm hred hrad ((enumFan n w).symm_apply_apply _)]
    exact hh.trans (le_max_left _ _)
  · have hh := raw_multiplicity_le_faces n w d c hc f P select hs hb hm (.inr (.inr (.inl (q,i))))
    simp only [← Nat.card_eq_fintype_card] at hh
    simpa only [actualWeights,Occurrences.Shape.Weights.position,rawToPosition,Equiv.symm_apply_apply,
      rawRepresentative,walkKind,FanLink.IndexedFanData.weight, ← Nat.card_eq_fintype_card] using hh
  · have hh := raw_multiplicity_le_faces n w d c hc f P select hs hb hm (.inr (.inr (.inr (q,i))))
    simp only [← Nat.card_eq_fintype_card] at hh
    simpa only [actualWeights,Occurrences.Shape.Weights.position,rawToPosition,Equiv.symm_apply_apply,
      rawRepresentative,walkKind,FanLink.IndexedFanData.weight, ← Nat.card_eq_fintype_card] using hh

end HyperbolicObstruction.ConeSkeleton
end

end OAI

end
end

section

@[expose] public section


namespace OAI

noncomputable section

open scoped BigOperators
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{u} (walkTarget n w d c hc f)) (select : P.Face → Bool)
variable (hs : P.Simple) (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
  (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w))

abbrev AllTriangleIndex := Σ b : Fan n w,
  (indexedFanData n w d c hc f P select b hs hm hred hrad).TriangleIndex
abbrev triangleCorner (p : AllTriangleIndex n w d c hc f P select hs hm hred hrad) := p.2.val.2.val

def triangleRawDart (p : AllTriangleIndex n w d c hc f P select hs hm hred hrad) : P.Dart :=
  P.pairing.face (triangleCorner n w d c hc f P select hs hm hred hrad p)

lemma triangle_selected (p : AllTriangleIndex n w d c hc f P select hs hm hred hrad) :
    select (P.faceClass (triangleCorner n w d c hc f P select hs hm hred hrad p)) = true := by
  by_contra hh
  have hx := (mark_absent n w d c hc f P select p.1 p.2.val.1 p.2.val.2).mpr hh
  have ht := p.2.property
  change fragmentMark n w d c hc f P select p.1 p.2.val.1 p.2.val.2 = .triangle at ht
  rw [hx] at ht
  cases ht

lemma triangle_raw_index (p : AllTriangleIndex n w d c hc f P select hs hm hred hrad) :
    ∃ g o, P.index (triangleRawDart n w d c hc f P select hs hm hred hrad p) =
      .inr ⟨.inl g,o,(1 : Fin 3)⟩ := by
  obtain ⟨g,o,hx⟩ := mark_triangle_corner n w d c hc f P select p.1 p.2.val.1 p.2.val.2 p.2.property
  have he := hm.commute ⟨p.2.val.2.val,by rw [hx]; rfl⟩
  change P.index (P.pairing.face p.2.val.2.val) =
    (walkFrozenTarget n w d c hc f).next (P.index p.2.val.2.val) at he
  refine ⟨g,o,?_⟩
  change P.index (P.pairing.face p.2.val.2.val) = _
  rw [he,hx]
  cases o <;> rfl

lemma triangleRawDart_injective : Function.Injective
    (triangleRawDart n w d c hc f P select hs hm hred hrad) := by
  intro p q h
  have hh := apexCorner_injective n w d c hc f P select
    (a₁ := ⟨p.1,p.2.val⟩) (a₂ := ⟨q.1,q.2.val⟩) (P.pairing.face.injective h)
  rcases p with ⟨b,x⟩; rcases q with ⟨a,y⟩
  have hb : b = a := congrArg Sigma.fst hh
  subst a
  have hv : x.val = y.val := eq_of_heq (Sigma.mk.inj_iff.mp hh).2
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext hv))

lemma allTriangleIndex_card :
    Fintype.card (AllTriangleIndex n w d c hc f P select hs hm hred hrad) =
      ∑ b : Fan n w, (indexedFanData n w d c hc f P select b hs hm hred hrad).triangles := by
  rw [← Nat.card_eq_fintype_card]
  exact FanLink.IndexedFanData.family_natTriangleIndex_card
    (fun b => indexedFanData n w d c hc f P select b hs hm hred hrad)

abbrev SelectedTriangleFace := {F : P.Face // select F = true ∧
  ∃ g : FanTriangle n w, P.faceKind F = .inr (.inl g)}
noncomputable instance : Fintype (SelectedTriangleFace n w d c hc f P select) := Fintype.ofFinite _

def triangleFace (p : AllTriangleIndex n w d c hc f P select hs hm hred hrad) :
    SelectedTriangleFace n w d c hc f P select := by
  refine ⟨P.faceClass (triangleCorner n w d c hc f P select hs hm hred hrad p),
    triangle_selected n w d c hc f P select hs hm hred hrad p,?_⟩
  obtain ⟨g,o,hx⟩ := mark_triangle_corner n w d c hc f P select p.1 p.2.val.1 p.2.val.2 p.2.property
  refine ⟨g,?_⟩
  change walkKind n w d (P.index p.2.val.2.val) = _
  rw [hx]
  rfl

lemma triangleFace_surjective : Function.Surjective
    (triangleFace n w d c hc f P select hs hm hred hrad) := by
  intro F
  obtain ⟨g,hg⟩ := F.property.2
  have ho := P.faceClass_out F.val
  have hg' : walkKind n w d (P.index F.val.out) = .inr (.inl g) := by
    change P.faceKind (P.faceClass F.val.out) = _
    rw [ho]
    exact hg
  obtain ⟨o,i,hi⟩ : ∃ (o : Bool) (i : Fin 3), P.index F.val.out = .inr ⟨.inl g,o,i⟩ := by
    cases h : P.index F.val.out with
    | inl x => rw [h] at hg'; cases hg'
    | inr s =>
      rcases s with ⟨k,o,i⟩
      have hk : k = .inl g := Sum.inr.inj (by simpa only [h,walkKind] using hg')
      subst k
      exact ⟨o,i,rfl⟩
  obtain ⟨y,hy,he⟩ := frozen_side_exists n w d c hc f P hm hi (if o then (0 : Fin 3) else (2 : Fin 3))
  have hface : P.faceClass y = F.val := ((P.faceClass_eq).mpr hy).symm.trans ho
  have hsel : select (P.faceClass y) = true := by rw [hface]; exact F.property.1
  have hstart : start n w (walkLabel n w d (P.index y)) = .inr g.1 := by
    change P.index y = frozenCorner n w d g o at he
    rw [he,frozenCorner_label]
    cases o <;> rfl
  let z := apexInstanceAt n w d c hc f P select g.1 y hsel hstart
  let x : P.Link z.val := ⟨y,rfl⟩
  have hnot : ¬∃ a e, P.index y = .inl (a,e) := by rw [he]; simp
  have hmark : fragmentMark n w d c hc f P select g.1 z x = .triangle := by
    unfold fragmentMark
    rw [dif_pos hsel,dif_neg hnot]
  refine ⟨⟨g.1,⟨⟨z,x⟩,hmark⟩⟩,?_⟩
  exact Subtype.ext hface


lemma triangleFace_injective (hb : P.NoBigon) : Function.Injective
    (triangleFace n w d c hc f P select hs hm hred hrad) := by
  intro p q he
  apply triangleRawDart_injective n w d c hc f P select hs hm hred hrad
  have hface := congrArg Subtype.val he
  change P.faceClass p.2.val.2.val = P.faceClass q.2.val.2.val at hface
  have hf : P.faceClass (triangleRawDart n w d c hc f P select hs hm hred hrad p) =
      P.faceClass (triangleRawDart n w d c hc f P select hs hm hred hrad q) := by
    simpa only [triangleRawDart,P.faceClass_apply] using hface
  obtain ⟨g,o,hp⟩ := triangle_raw_index n w d c hc f P select hs hm hred hrad p
  obtain ⟨g',o',hq⟩ := triangle_raw_index n w d c hc f P select hs hm hred hrad q
  have hk := congrArg P.faceKind hf
  change walkKind n w d (P.index (triangleRawDart n w d c hc f P select hs hm hred hrad p)) =
    walkKind n w d (P.index (triangleRawDart n w d c hc f P select hs hm hred hrad q)) at hk
  rw [hp,hq] at hk
  have hg : g = g' := Sum.inl.inj (Sum.inr.inj hk)
  apply raw_position_once_per_face n w d c hc f P hs hb hm (P.faceClass_eq.mp hf)
  · rw [hp]; cases o <;> rfl
  · rw [hq]; cases o' <;> rfl
  · rw [hp,hq,hg]; rfl

lemma selectedTriangles_eq (hb : P.NoBigon) :
    Fintype.card (SelectedTriangleFace n w d c hc f P select) =
      ∑ b : Fan n w, (indexedFanData n w d c hc f P select b hs hm hred hrad).triangles := by
  rw [← allTriangleIndex_card n w d c hc f P select hs hm hred hrad]
  exact (Fintype.card_congr (Equiv.ofBijective _
    ⟨triangleFace_injective n w d c hc f P select hs hm hred hrad hb,
     triangleFace_surjective n w d c hc f P select hs hm hred hrad⟩)).symm

end HyperbolicObstruction.ConeSkeleton
end

end OAI

end
end

section

@[expose] public section


namespace OAI

noncomputable section

open scoped BigOperators
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{u} (walkTarget n w d c hc f)) (select : P.Face → Bool)

lemma count_faces_in {K : Type*} [Fintype K] (g : K → WalkKind n w d) (hg : Function.Injective g) :
    (∑ k, Fintype.card (KindFace n w d c hc f P select (g k))) =
      Fintype.card {F : P.Face // select F = true ∧ ∃ k, P.faceKind F = g k} := by
  rw [← Fintype.card_sigma]
  let v : (Σ k, KindFace n w d c hc f P select (g k)) →
      {F : P.Face // select F = true ∧ ∃ k, P.faceKind F = g k} :=
    fun p => ⟨p.2.val,p.2.property.1,p.1,p.2.property.2⟩
  apply Fintype.card_congr (Equiv.ofBijective v ?_)
  constructor
  · rintro ⟨k,F⟩ ⟨l,G⟩ h
    have hFG : F.val = G.val := congrArg Subtype.val h
    have hkl : k = l := hg (F.property.2.symm.trans ((congrArg P.faceKind hFG).trans G.property.2))
    subst l
    have hh : F = G := Subtype.ext hFG
    subst G
    rfl
  · rintro ⟨F,hF,k,hk⟩
    exact ⟨⟨k,F,hF,hk⟩,rfl⟩

abbrev SelectedFace := {F : P.Face // select F = true}
noncomputable instance : Fintype (SelectedFace n w d c hc f P select) := Fintype.ofFinite _

def actualTopCount : ℕ := Fintype.card (SelectedTopFace n w d c hc f P select)
def actualTriangleCount : ℕ := Fintype.card (SelectedTriangleFace n w d c hc f P select)
def actualSquareCount : ℕ := ∑ q : Square n w, Fintype.card (KindFace n w d c hc f P select (.inr (.inr (.inl q))))
def actualSixCount : ℕ := ∑ q : Six n d, Fintype.card (KindFace n w d c hc f P select (.inr (.inr (.inr q))))
def actualArea : ℕ := Fintype.card (SelectedFace n w d c hc f P select)

lemma sum_top_count : (∑ a : Top n w, Fintype.card (KindFace n w d c hc f P select (.inl a))) =
    actualTopCount n w d c hc f P select := by
  simpa only [actualTopCount,← Nat.card_eq_fintype_card] using
    count_faces_in n w d c hc f P select Sum.inl Sum.inl_injective
lemma sum_triangle_count : (∑ g : FanTriangle n w, Fintype.card (KindFace n w d c hc f P select (.inr (.inl g)))) =
    actualTriangleCount n w d c hc f P select := by
  simpa only [actualTriangleCount,Function.comp_apply,← Nat.card_eq_fintype_card] using
    count_faces_in n w d c hc f P select (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective)

lemma actual_area_eq : actualArea n w d c hc f P select = actualTopCount n w d c hc f P select +
    actualTriangleCount n w d c hc f P select + actualSquareCount n w d c hc f P select +
    actualSixCount n w d c hc f P select := by
  have hh := count_faces_in n w d c hc f P select id Function.injective_id
  have he : Fintype.card {F : P.Face // select F = true ∧ ∃ k, P.faceKind F = id k} =
      actualArea n w d c hc f P select := by
    apply Fintype.card_congr
    exact { toFun := fun F => ⟨F.val,F.property.1⟩
            invFun := fun F => ⟨F.val,F.property,P.faceKind F.val,rfl⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
  rw [he] at hh
  simp only [id_eq,Fintype.sum_sum_type] at hh
  rw [sum_top_count n w d c hc f P select,sum_triangle_count n w d c hc f P select] at hh
  unfold actualSquareCount actualSixCount
  omega

variable (hs : P.Simple) (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
  (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w))

lemma actual_weights_top : (∑ a, (actualWeights n w d c hc f P select hs hm hred hrad).top a) =
    actualTopCount n w d c hc f P select := by
  change (∑ a, Fintype.card (KindFace n w d c hc f P select (.inl ((enumTop n w).symm a)))) = _
  exact (Equiv.sum_comp (enumTop n w).symm (fun a => Fintype.card (KindFace n w d c hc f P select (.inl a)))).trans
    (sum_top_count n w d c hc f P select)
lemma actual_weights_square : (∑ q, (actualWeights n w d c hc f P select hs hm hred hrad).square q) =
    actualSquareCount n w d c hc f P select := by
  exact Equiv.sum_comp (enumSquare n w).symm (fun q => Fintype.card (KindFace n w d c hc f P select (.inr (.inr (.inl q)))))
lemma actual_weights_six : (∑ q, (actualWeights n w d c hc f P select hs hm hred hrad).six q) =
    actualSixCount n w d c hc f P select := by
  exact Equiv.sum_comp (enumSix n d).symm (fun q => Fintype.card (KindFace n w d c hc f P select (.inr (.inr (.inr q)))))
lemma actual_weights_fan : (∑ b, (actualWeights n w d c hc f P select hs hm hred hrad).fan b) =
    ∑ b : Fan n w, (indexedFanData n w d c hc f P select b hs hm hred hrad).weight := by
  exact Equiv.sum_comp (enumFan n w).symm (fun b => (indexedFanData n w d c hc f P select b hs hm hred hrad).weight)

end HyperbolicObstruction.ConeSkeleton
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
namespace HyperbolicObstruction.FanLink.IndexedFanData
attribute [local instance] Classical.propDecidable
variable {I F O : Type*} {L : I → Type*} [Fintype I] [Fintype F] [Fintype O]
  [∀ z, Fintype (L z)] (D : IndexedFanData I F O L)

lemma multiplicity_le_card (a : O) : D.multiplicity a ≤ Fintype.card F := by
  exact Fintype.card_subtype_le _
lemma maxMultiplicity_le_card : D.maxMultiplicity ≤ Fintype.card F := by
  apply Finset.sup_le
  intro a _
  exact D.multiplicity_le_card a

/-- A positive-weight nominal fan is supported either by a selected top slot
or by a selected fan triangle. This includes slots omitted by a top boundary. -/
lemma activation_bound (h : 0 < D.weight) : 1 ≤ Fintype.card F + D.triangles := by
  by_cases hf : 0 < Fintype.card F
  · omega
  have hf0 : Fintype.card F = 0 := by omega
  have hm := D.maxMultiplicity_le_card
  have hi : 0 < Fintype.card I := by
    unfold weight at h
    omega
  obtain ⟨z⟩ := Fintype.card_pos_iff.mp hi
  obtain ⟨x,hx⟩ := D.represented z
  have hx' : D.mark z x = .triangle := by
    cases he : D.mark z x with
    | absent => exact False.elim (hx he)
    | triangle => rfl
    | top f => exact False.elim ((Fintype.card_eq_zero_iff.mp hf0).false f)
  have ht : 0 < Fintype.card D.TriangleIndex := Fintype.card_pos_iff.mpr ⟨⟨⟨z,x⟩,hx'⟩⟩
  rw [D.triangleIndex_card] at ht
  omega

end HyperbolicObstruction.FanLink.IndexedFanData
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

noncomputable section

open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace HyperbolicObstruction

lemma card_layer_le_support {I : Type*} [Fintype I] (r s : I → ℕ) (j : ℕ)
    (h : ∀ i, 0 < r i → 1 ≤ s i) : Fintype.card {i // j < r i} ≤ ∑ i, s i := by
  rw [Fintype.card_subtype]
  have he := Finset.sum_boole (R := ℕ) (fun i => j < r i) Finset.univ
  simp only [Nat.cast_id] at he
  rw [← he]
  apply Finset.sum_le_sum
  intro i _
  split_ifs with hi
  · exact h i (lt_of_le_of_lt (Nat.zero_le j) hi)
  · exact Nat.zero_le _

namespace ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{u} (walkTarget n w d c hc f)) (select : P.Face → Bool)
variable (hs : P.Simple) (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
  (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w))

lemma actual_top_layer (j : ℕ) :
    Fintype.card ((actualWeights n w d c hc f P select hs hm hred hrad).TopAt j) ≤
      actualTopCount n w d c hc f P select := by
  rw [← actual_weights_top n w d c hc f P select hs hm hred hrad]
  exact card_layer_le_support _ _ j (fun _ h => h)
lemma actual_square_layer (j : ℕ) :
    Fintype.card ((actualWeights n w d c hc f P select hs hm hred hrad).SquareAt j) ≤
      actualSquareCount n w d c hc f P select := by
  rw [← actual_weights_square n w d c hc f P select hs hm hred hrad]
  exact card_layer_le_support _ _ j (fun _ h => h)
lemma actual_six_layer (j : ℕ) :
    Fintype.card ((actualWeights n w d c hc f P select hs hm hred hrad).SixAt j) ≤
      actualSixCount n w d c hc f P select := by
  rw [← actual_weights_six n w d c hc f P select hs hm hred hrad]
  exact card_layer_le_support _ _ j (fun _ h => h)

lemma actual_fan_layer (hb : P.NoBigon) (j : ℕ) :
    Fintype.card ((actualWeights n w d c hc f P select hs hm hred hrad).FanAt j) ≤
      7 * actualTopCount n w d c hc f P select + actualTriangleCount n w d c hc f P select := by
  let D := fun b => indexedFanData n w d c hc f P select b hs hm hred hrad
  have hh := card_layer_le_support (fun b => (actualWeights n w d c hc f P select hs hm hred hrad).fan b)
    (fun b => Fintype.card (SelectedTop n w d c hc f P select ((enumFan n w).symm b)) +
      (D ((enumFan n w).symm b)).triangles) j (fun b hb => (D _).activation_bound hb)
  have he := Equiv.sum_comp (enumFan n w).symm (fun b =>
    Fintype.card (SelectedTop n w d c hc f P select b) + (D b).triangles)
  rw [he,Finset.sum_add_distrib] at hh
  have hslot : (∑ b : Fan n w, Fintype.card (SelectedTop n w d c hc f P select b)) =
      7 * actualTopCount n w d c hc f P select := by
    have h0 := fragment_slots_eq n w d c hc f P select
    simp only [actualTopCount,← Nat.card_eq_fintype_card] at h0 ⊢
    convert h0 using 1
    all_goals (congr 1; ext face; simp)
  rw [hslot] at hh
  have ht : actualTriangleCount n w d c hc f P select = ∑ b, (D b).triangles := by
    have h0 := selectedTriangles_eq n w d c hc f P select hs hm hred hrad hb
    simp only [actualTriangleCount,← Nat.card_eq_fintype_card] at h0 ⊢
    convert h0 using 1
    all_goals (congr 1; ext face; simp)
  rw [← ht] at hh
  exact hh

lemma actual_layer_bounds {M : ℕ} (hb : P.NoBigon) (hM : 8 * actualArea n w d c hc f P select ≤ M) (j : ℕ) :
    let W := actualWeights n w d c hc f P select hs hm hred hrad
    Fintype.card (W.TopAt j) ≤ M ∧ Fintype.card (W.FanAt j) ≤ M ∧
      Fintype.card (W.SquareAt j) ≤ M ∧ Fintype.card (W.SixAt j) ≤ M := by
  have ht := actual_top_layer n w d c hc f P select hs hm hred hrad j
  have hf := actual_fan_layer n w d c hc f P select hs hm hred hrad hb j
  have hq := actual_square_layer n w d c hc f P select hs hm hred hrad j
  have hv := actual_six_layer n w d c hc f P select hs hm hred hrad j
  rw [actual_area_eq n w d c hc f P select] at hM
  dsimp only
  omega

end ConeSkeleton
end HyperbolicObstruction
end

end OAI

end
end

section

@[expose] public section


namespace OAI

noncomputable section

open scoped BigOperators
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{u} (walkTarget n w d c hc f)) (select : P.Face → Bool)

def selectedDart (x : P.Dart) : Prop := select (P.faceClass x) = true
def rawDart (x : P.Dart) : Prop := isLetter n w (walkLabel n w d (P.index x)) = true
lemma rawDart_pair (x : P.Dart) : rawDart n w d c hc f P (P.pairing.edge x) ↔ rawDart n w d c hc f P x := by
  unfold rawDart
  have h : walkLabel n w d (P.index (P.pairing.edge x)) = rev n w (walkLabel n w d (P.index x)) := P.paired x
  rw [h]
  rfl

abbrev ActualContact := P.pairing.Contact (selectedDart n w d c hc f P select) (rawDart n w d c hc f P)
abbrev ActualRawSide := PictureMap.SelectedSide (selectedDart n w d c hc f P select) (rawDart n w d c hc f P)
abbrev ActualRawBoundary := P.pairing.BoundarySide (selectedDart n w d c hc f P select) (rawDart n w d c hc f P)
def contactLeft (e : ActualContact n w d c hc f P select) := rawToPosition n w d (rawPosition n w d (P.index e.val))
def contactRight (e : ActualContact n w d c hc f P select) := rawToPosition n w d (rawPosition n w d (P.index (P.pairing.edge e.val)))

lemma actual_contact_ne (hred : P.FullyReduced) (e : ActualContact n w d c hc f P select) :
    contactLeft n w d c hc f P select e ≠ contactRight n w d c hc f P select e := by
  intro h
  exact contact_different n w d c hc f P hred e.val e.property.1 ((rawToPosition_injective n w d) h)

lemma actual_contact_value (e : ActualContact n w d c hc f P select) :
    (occurrenceValues n w d (contactLeft n w d c hc f P select e)).1 =
      (occurrenceValues n w d (contactRight n w d c hc f P select e)).1 := by
  have hl := raw_label_value n w d (P.index e.val) e.property.1
  have hr := raw_label_value n w d (P.index (P.pairing.edge e.val))
    ((rawDart_pair n w d c hc f P e.val).mpr e.property.1)
  have he := congrArg Prod.fst (P.paired e.val)
  have hh : Sum.inl ((occurrenceValues n w d (contactRight n w d c hc f P select e)).1) =
      (Sum.inl ((occurrenceValues n w d (contactLeft n w d c hc f P select e)).1) : ConeSkeleton.Edge n w) := by
    exact hr.symm.trans (he.trans hl)
  exact (Sum.inl.inj hh).symm

variable (hs : P.Simple) (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
  (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w))

lemma actual_contact_capacity (hb : P.NoBigon) (p : (occurrenceShape n w).Pos (Fintype.card (Six n d))) :
    (Finset.univ.filter (fun e : ActualContact n w d c hc f P select =>
      contactLeft n w d c hc f P select e = p ∨ contactRight n w d c hc f P select e = p)).card ≤
      (actualWeights n w d c hc f P select hs hm hred hrad).position p := by
  obtain ⟨r,rfl⟩ := rawToPosition_surjective n w d p
  have heq (e : ActualContact n w d c hc f P select) :
      (contactLeft n w d c hc f P select e = rawToPosition n w d r ∨
      contactRight n w d c hc f P select e = rawToPosition n w d r) ↔
      (rawPosition n w d (P.index e.val) = r ∨ rawPosition n w d (P.index (P.pairing.edge e.val)) = r) := by
    simp only [contactLeft,contactRight,(rawToPosition_injective n w d).eq_iff]
  simp_rw [heq]
  rw [← Fintype.card_subtype]
  have hh := P.pairing.contact_capacity (selectedDart n w d c hc f P select) (rawDart n w d c hc f P)
    (rawDart_pair n w d c hc f P) (fun x => rawPosition n w d (P.index x)) r
  have hcard : Fintype.card (PictureMap.PositionSide (selectedDart n w d c hc f P select)
      (rawDart n w d c hc f P) (fun x => rawPosition n w d (P.index x)) r) =
      Fintype.card (RawPositionSide n w d c hc f P select r) := by
    apply Fintype.card_congr
    exact { toFun := fun x => ⟨x.val.val,x.val.property.2,x.val.property.1,x.property⟩
            invFun := fun x => ⟨⟨x.val,x.property.2.1,x.property.1⟩,x.property.2.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
  rw [hcard] at hh
  simpa only [← Nat.card_eq_fintype_card] using
    hh.trans (actual_position_capacity n w d c hc f P select hs hm hred hrad hb r)

/-- The contact-counting estimate for the literal normalized mixed picture.
Only the stochastic rank event and layer-size bounds remain here; no side
capacity, radial accounting, or label-incidence premise is assumed. -/
theorem actual_contact_bound {M : ℕ} {α β δ : ℝ}
    (hgood : Occurrences.GoodUpTo M α β δ (Sum.elim w d)) (hb : P.NoBigon)
    (ht : ∀ j, Fintype.card ((actualWeights n w d c hc f P select hs hm hred hrad).TopAt j) ≤ M)
    (hf : ∀ j, Fintype.card ((actualWeights n w d c hc f P select hs hm hred hrad).FanAt j) ≤ M)
    (hq : ∀ j, Fintype.card ((actualWeights n w d c hc f P select hs hm hred hrad).SquareAt j) ≤ M)
    (hv : ∀ j, Fintype.card ((actualWeights n w d c hc f P select hs hm hred hrad).SixAt j) ≤ M) :
    let W := actualWeights n w d c hc f P select hs hm hred hrad
    (Fintype.card (ActualContact n w d c hc f P select) : ℝ) ≤
      ((3-β)-7*(2-α)) * (∑ a, (W.top a : ℝ)) + (2-α) * (∑ b, (W.fan b : ℝ)) +
      (2-δ) * (∑ q, (W.square q : ℝ)) + (3-δ) * (∑ q, (W.six q : ℝ)) := by
  let W := actualWeights n w d c hc f P select hs hm hred hrad
  let K := Finset.univ.sup W.top + Finset.univ.sup W.fan + Finset.univ.sup W.square + Finset.univ.sup W.six
  have htK (a) : W.top a ≤ K := by
    have h := Finset.le_sup (f := W.top) (Finset.mem_univ a)
    dsimp [K]; omega
  have hfK (b) : W.fan b ≤ K := by
    have h := Finset.le_sup (f := W.fan) (Finset.mem_univ b)
    dsimp [K]; omega
  have hqK (q) : W.square q ≤ K := by
    have h := Finset.le_sup (f := W.square) (Finset.mem_univ q)
    dsimp [K]; omega
  have hvK (q) : W.six q ≤ K := by
    have h := Finset.le_sup (f := W.six) (Finset.mem_univ q)
    dsimp [K]; omega
  exact W.contact_bound_local hgood ht hf hq hv (occurrenceValues n w d)
    (occurrence_row_injective n w d) (occurrence_present n w d) htK hfK hqK hvK
    (contactLeft n w d c hc f P select) (contactRight n w d c hc f P select)
    (actual_contact_ne n w d c hc f P select hred) (actual_contact_value n w d c hc f P select)
    (by
      intro p
      convert actual_contact_capacity n w d c hc f P select hs hm hred hrad hb p using 1
      exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _))

lemma actual_boundary_contacts_eq :
    Fintype.card (ActualRawBoundary n w d c hc f P select) +
      2 * Fintype.card (ActualContact n w d c hc f P select) =
    Fintype.card (ActualRawSide n w d c hc f P select) :=
  P.pairing.boundary_contacts_eq (selectedDart n w d c hc f P select) (rawDart n w d c hc f P)
    (rawDart_pair n w d c hc f P)

end HyperbolicObstruction.ConeSkeleton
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
namespace HyperbolicObstruction.FanLink.IndexedFanData
attribute [local instance] Classical.propDecidable
variable {I F O : Type*} {L : I → Type*} [Fintype I] [Fintype F] [Fintype O]
  [∀ z, Fintype (L z)] (D : IndexedFanData I F O L)

/-- Outgoing and incoming exceptional-port incidences of selected top turns. -/
abbrev PaymentIndex := {p : (Σ z,L z) × Bool //
  (∃ f, D.mark p.1.1 p.1.2 = Mark.top f) ∧
    D.line p.1.1 (if p.2 then p.1.2 else D.next p.1.1 p.1.2) = false}

lemma paymentIndex_card : Fintype.card D.PaymentIndex = D.payments := by
  rw [show Fintype.card D.PaymentIndex = _ from Fintype.card_subtype _]
  have hh := Finset.sum_boole (R := ℕ) (fun p : (Σ z,L z) × Bool =>
    (∃ f, D.mark p.1.1 p.1.2 = Mark.top f) ∧
      D.line p.1.1 (if p.2 then p.1.2 else D.next p.1.1 p.1.2) = false) Finset.univ
  simp only [Nat.cast_id] at hh
  rw [← hh,Fintype.sum_prod_type,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  cases he : D.mark z i <;> cases hx : D.line z i <;> cases hy : D.line z (D.next z i) <;>
    simp [he, hx, hy, state, Mark.plain, State.turn,State.bit]

section Family
variable {J : Type*} [Fintype J] {I F : J → Type*} {O : Type*}
  {L : (j : J) → I j → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (F j)]
  [Fintype O] [∀ j z, Fintype (L j z)]
  (D : (j : J) → IndexedFanData (I j) (F j) O (L j))
lemma family_natPaymentIndex_card : Nat.card (Σ j, (D j).PaymentIndex) = ∑ j, (D j).payments := by
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma]
  exact Finset.sum_congr rfl (fun j _ => (D j).paymentIndex_card)
end Family
end HyperbolicObstruction.FanLink.IndexedFanData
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
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{u} (walkTarget n w d c hc f))
variable (select : P.Face → Bool)

lemma top_exceptional_incoming {x : P.Dart} {a : Top n w} {e : MacroGraph.graph.Dart}
    (hx : P.index x = .inl (a,e))
    (ha : isApex n w (start n w (walkLabel n w d (P.index x))) = true)
    (hl : dartPart n w (walkLabel n w d (P.index (P.pairing.vertex⁻¹ x))) = false) :
    P.index (P.pairing.face⁻¹ x) = .inl (a,exceptionalMacro.symm) := by
  obtain ⟨k,hk⟩ := same_top_face n w d c hc f P hx
    (sameCycle_inv.mp (SameCycle.rfl.apply_right))
  have hei : walkLabel n w d (P.index (P.pairing.vertex⁻¹ x)) =
      rev n w (walkLabel n w d (P.index (P.pairing.face⁻¹ x))) := by
    rw [walk_vertex_inverse]
    exact P.paired _
  have hax : isApex n w (start n w (walkLabel n w d (P.index (P.pairing.vertex⁻¹ x)))) = true :=
    (walk_apex_previous n w d c hc f P x).trans ha
  rw [hei,hk] at hl hax
  have hlab : macroStep n w a k.symm.adj = rev n w (macroStep n w a k.adj) :=
    macroStep_reverse n w a k.adj
  have he : k.symm = exceptionalMacro := macro_exceptional_port n w a k.symm
    (by rw [hlab]; exact hax)
    (by rw [hlab]; exact hl)
  have hh : k = exceptionalMacro.symm := congrArg SimpleGraph.Dart.symm he
  rw [hk,hh]

variable (hs : P.Simple) (hb : P.NoBigon)
  (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
  (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w))

abbrev AllPaymentIndex := Σ b : Fan n w,
  (indexedFanData n w d c hc f P select b hs hm hred hrad).PaymentIndex

abbrev paymentCorner (p : AllPaymentIndex n w d c hc f P select hs hm hred hrad) := p.2.val.1.2.val
abbrev paymentBool (p : AllPaymentIndex n w d c hc f P select hs hm hred hrad) := p.2.val.2

def paymentRawDart (p : AllPaymentIndex n w d c hc f P select hs hm hred hrad) : P.Dart :=
  if paymentBool n w d c hc f P select hs hm hred hrad p then
    P.pairing.face (paymentCorner n w d c hc f P select hs hm hred hrad p)
  else P.pairing.face⁻¹ (P.pairing.face⁻¹ (paymentCorner n w d c hc f P select hs hm hred hrad p))

include hb in
lemma payment_raw_index (p : AllPaymentIndex n w d c hc f P select hs hm hred hrad) :
    ∃ a, P.index (paymentRawDart n w d c hc f P select hs hm hred hrad p) =
      .inl (a,if paymentBool n w d c hc f P select hs hm hred hrad p then looseMacro else looseMacro.symm) := by
  obtain ⟨F,hF⟩ := p.2.property.1
  obtain ⟨e,he⟩ := mark_top_index n w d c hc f P select p.1 p.2.val.1.1 p.2.val.1.2 F hF
  let a := selectedOccurrence n w d c hc f P select p.1 F
  refine ⟨a,?_⟩
  have ha := instance_apex n w d c hc f P select p.1 p.2.val.1.1 p.2.val.1.2
  have hl := p.2.property.2
  cases ho : paymentBool n w d c hc f P select hs hm hred hrad p
  · have hl' : dartPart n w (walkLabel n w d (P.index (P.pairing.vertex⁻¹ p.2.val.1.2.val))) = false := by
      simpa only [indexedFanData,ho,Bool.false_eq_true,↓reduceIte,P.linkNext_val] using hl
    have hx := top_exceptional_incoming n w d c hc f P he ha hl'
    simpa only [paymentRawDart,ho,Bool.false_eq_true,↓reduceIte] using
      exceptional_previous n w d c hc f P hs hb hx
  · have hl' : dartPart n w (macroStep n w a e.adj) = false := by
      simpa only [indexedFanData,ho,↓reduceIte,he,walkLabel] using hl
    have hh : e = exceptionalMacro := macro_exceptional_port n w a e
      (by simpa only [he,walkLabel] using ha) hl'
    have hx : P.index p.2.val.1.2.val = .inl (a,exceptionalMacro) := by rw [he,hh]
    simpa only [paymentRawDart,ho,↓reduceIte] using
      exceptional_next n w d c hc f P hs hb hx

lemma payment_selected (p : AllPaymentIndex n w d c hc f P select hs hm hred hrad) :
    select (P.faceClass (paymentRawDart n w d c hc f P select hs hm hred hrad p)) = true := by
  obtain ⟨F,hF⟩ := p.2.property.1
  have hf := mark_top_face n w d c hc f P select p.1 p.2.val.1.1 p.2.val.1.2 F hF
  have hx : select (P.faceClass p.2.val.1.2.val) = true := by rw [← hf]; exact F.property.1
  unfold paymentRawDart
  split_ifs <;> simpa only [P.faceClass_apply,P.faceClass_previous] using hx

lemma payment_param_injective : Function.Injective (fun p : AllPaymentIndex n w d c hc f P select hs hm hred hrad =>
    (paymentCorner n w d c hc f P select hs hm hred hrad p,paymentBool n w d c hc f P select hs hm hred hrad p)) := by
  rintro ⟨b,⟨⟨⟨z,x⟩,o⟩,hp⟩⟩ ⟨a,⟨⟨⟨y,k⟩,q⟩,hq⟩⟩ hh
  obtain ⟨hx,ho⟩ := Prod.mk.inj hh
  have hv := apexCorner_injective n w d c hc f P select (a₁ := ⟨b,z,x⟩) (a₂ := ⟨a,y,k⟩) hx
  have hb : b = a := congrArg Sigma.fst hv
  subst a
  have hz : z = y := congrArg Sigma.fst (eq_of_heq (Sigma.mk.inj_iff.mp hv).2)
  subst y
  have hk : x = k := Subtype.ext hx
  subst k
  change o = q at ho
  subst q
  rfl

include hb in
lemma paymentRawDart_injective : Function.Injective
    (paymentRawDart n w d c hc f P select hs hm hred hrad) := by
  intro p q he
  apply payment_param_injective n w d c hc f P select hs hm hred hrad
  have ho : paymentBool n w d c hc f P select hs hm hred hrad p =
      paymentBool n w d c hc f P select hs hm hred hrad q := by
    obtain ⟨a,ha⟩ := payment_raw_index n w d c hc f P select hs hb hm hred hrad p
    obtain ⟨b,hb⟩ := payment_raw_index n w d c hc f P select hs hb hm hred hrad q
    have hh := congrArg P.index he
    rw [ha,hb] at hh
    have hh' := congrArg (fun t : Top n w × MacroGraph.graph.Dart => t.2.fst) (Sum.inl.inj hh)
    cases hp : paymentBool n w d c hc f P select hs hm hred hrad p <;>
      cases hq : paymentBool n w d c hc f P select hs hm hred hrad q <;>
      simp only [hp,hq,Bool.false_eq_true,↓reduceIte] at hh' ⊢
    all_goals cases hh'
  refine Prod.ext ?_ ho
  unfold paymentRawDart at he
  rw [ho] at he
  split_ifs at he
  · exact P.pairing.face.injective he
  · exact (P.pairing.face⁻¹).injective ((P.pairing.face⁻¹).injective he)

lemma allPaymentIndex_card :
    Fintype.card (AllPaymentIndex n w d c hc f P select hs hm hred hrad) =
      ∑ b : Fan n w, (indexedFanData n w d c hc f P select b hs hm hred hrad).payments := by
  rw [← Nat.card_eq_fintype_card]
  exact FanLink.IndexedFanData.family_natPaymentIndex_card
    (fun b => indexedFanData n w d c hc f P select b hs hm hred hrad)

end HyperbolicObstruction.ConeSkeleton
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

noncomputable section

open scoped BigOperators
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{u} (walkTarget n w d c hc f)) (select : P.Face → Bool)
variable (hs : P.Simple) (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
  (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w))

abbrev DecorationSideIndex := Σ k : Square n w ⊕ Six n d,
  KindFace n w d c hc f P select (.inr (.inr k)) × Fin ((frozenBoundary n w d).size (.inr k))

def decorationRawDart (p : DecorationSideIndex n w d c hc f P select) : P.Dart :=
  frozenFaceDart n w d c hc f P select hm (.inr p.1) p.2.1 p.2.2

lemma decorationRawDart_injective : Function.Injective
    (decorationRawDart n w d c hc f P select hm) := by
  rintro ⟨k,F,j⟩ ⟨k',F',j'⟩ hh
  obtain ⟨o,ho⟩ := frozenFaceDart_index n w d c hc f P select hm (.inr k) F j
  obtain ⟨o',ho'⟩ := frozenFaceDart_index n w d c hc f P select hm (.inr k') F' j'
  have he := congrArg P.index hh
  change P.index (frozenFaceDart n w d c hc f P select hm (.inr k) F j) =
    P.index (frozenFaceDart n w d c hc f P select hm (.inr k') F' j') at he
  rw [ho,ho'] at he
  have hk : k = k' := Sum.inr.inj (congrArg Sigma.fst (Sum.inr.inj he))
  subst k'
  exact Sigma.ext rfl (heq_of_eq (frozenFaceDart_injective n w d c hc f P select hm (.inr k) hh))

lemma decorationRawDart_raw (p : DecorationSideIndex n w d c hc f P select) :
    rawDart n w d c hc f P (decorationRawDart n w d c hc f P select hm p) := by
  obtain ⟨o,ho⟩ := frozenFaceDart_index n w d c hc f P select hm (.inr p.1) p.2.1 p.2.2
  unfold rawDart decorationRawDart
  rw [ho]
  rcases p with ⟨k,F,j⟩
  rcases k with k | k
  · change Fin 4 at j
    fin_cases j <;> cases o <;> rfl
  · cases o <;> rfl

abbrev RawAccountIndex := AllPaymentIndex n w d c hc f P select hs hm hred hrad ⊕
  (AllTriangleIndex n w d c hc f P select hs hm hred hrad ⊕
    DecorationSideIndex n w d c hc f P select)

def accountDart : RawAccountIndex n w d c hc f P select hs hm hred hrad → P.Dart :=
  Sum.elim (paymentRawDart n w d c hc f P select hs hm hred hrad)
    (Sum.elim (triangleRawDart n w d c hc f P select hs hm hred hrad)
      (decorationRawDart n w d c hc f P select hm))

lemma accountDart_injective (hb : P.NoBigon) : Function.Injective
    (accountDart n w d c hc f P select hs hm hred hrad) := by
  intro p q hh
  have hi := congrArg P.index hh
  rcases p with p | (p | p) <;> rcases q with q | (q | q)
  all_goals dsimp only [accountDart,Sum.elim,decorationRawDart] at hh hi
  · exact congrArg Sum.inl (paymentRawDart_injective n w d c hc f P select hs hb hm hred hrad hh)
  · obtain ⟨a,ha⟩ := payment_raw_index n w d c hc f P select hs hb hm hred hrad p
    obtain ⟨g,o,hg⟩ := triangle_raw_index n w d c hc f P select hs hm hred hrad q
    change P.index (paymentRawDart _ _ _ _ _ _ _ _ _ _ _ _ p) = _ at hi
    rw [ha,hg] at hi; cases hi
  · obtain ⟨a,ha⟩ := payment_raw_index n w d c hc f P select hs hb hm hred hrad p
    obtain ⟨o,hg⟩ := frozenFaceDart_index n w d c hc f P select hm (.inr q.1) q.2.1 q.2.2
    change P.index (paymentRawDart _ _ _ _ _ _ _ _ _ _ _ _ p) = _ at hi
    rw [ha,hg] at hi; cases hi
  · obtain ⟨a,ha⟩ := payment_raw_index n w d c hc f P select hs hb hm hred hrad q
    obtain ⟨g,o,hg⟩ := triangle_raw_index n w d c hc f P select hs hm hred hrad p
    change P.index (triangleRawDart _ _ _ _ _ _ _ _ _ _ _ _ p) = _ at hi
    rw [ha,hg] at hi; cases hi
  · exact congrArg (Sum.inr ∘ Sum.inl) (triangleRawDart_injective n w d c hc f P select hs hm hred hrad hh)
  · obtain ⟨g,o,hg⟩ := triangle_raw_index n w d c hc f P select hs hm hred hrad p
    obtain ⟨o',hk⟩ := frozenFaceDart_index n w d c hc f P select hm (.inr q.1) q.2.1 q.2.2
    change P.index (triangleRawDart _ _ _ _ _ _ _ _ _ _ _ _ p) = _ at hi
    rw [hg,hk] at hi
    have he := congrArg Sigma.fst (Sum.inr.inj hi)
    cases he
  · obtain ⟨a,ha⟩ := payment_raw_index n w d c hc f P select hs hb hm hred hrad q
    obtain ⟨o,hg⟩ := frozenFaceDart_index n w d c hc f P select hm (.inr p.1) p.2.1 p.2.2
    change P.index (frozenFaceDart _ _ _ _ _ _ _ _ _ _ p.2.1 p.2.2) = _ at hi
    rw [ha,hg] at hi; cases hi
  · obtain ⟨g,o,hg⟩ := triangle_raw_index n w d c hc f P select hs hm hred hrad q
    obtain ⟨o',hk⟩ := frozenFaceDart_index n w d c hc f P select hm (.inr p.1) p.2.1 p.2.2
    change P.index (frozenFaceDart _ _ _ _ _ _ _ _ _ _ p.2.1 p.2.2) = _ at hi
    rw [hg,hk] at hi
    have he := congrArg Sigma.fst (Sum.inr.inj hi)
    cases he
  · exact congrArg (Sum.inr ∘ Sum.inr) (decorationRawDart_injective n w d c hc f P select hm hh)

lemma accountDart_selected (p : RawAccountIndex n w d c hc f P select hs hm hred hrad) :
    selectedDart n w d c hc f P select (accountDart n w d c hc f P select hs hm hred hrad p) := by
  rcases p with p | (p | p)
  · exact payment_selected n w d c hc f P select hs hm hred hrad p
  · change select (P.faceClass (P.pairing.face _)) = true
    rw [P.faceClass_apply]
    exact triangle_selected n w d c hc f P select hs hm hred hrad p
  · exact frozenFaceDart_selected n w d c hc f P select hm (.inr p.1) p.2.1 p.2.2

lemma accountDart_raw (hb : P.NoBigon)
    (p : RawAccountIndex n w d c hc f P select hs hm hred hrad) :
    rawDart n w d c hc f P (accountDart n w d c hc f P select hs hm hred hrad p) := by
  rcases p with p | (p | p)
  · obtain ⟨a,ha⟩ := payment_raw_index n w d c hc f P select hs hb hm hred hrad p
    change isLetter n w (walkLabel n w d (P.index (paymentRawDart _ _ _ _ _ _ _ _ _ _ _ _ p))) = true
    rw [ha]
    cases ho : paymentBool n w d c hc f P select hs hm hred hrad p <;> rfl
  · obtain ⟨g,o,hg⟩ := triangle_raw_index n w d c hc f P select hs hm hred hrad p
    change isLetter n w (walkLabel n w d (P.index (triangleRawDart _ _ _ _ _ _ _ _ _ _ _ _ p))) = true
    rw [hg]
    cases o <;> rfl
  · exact decorationRawDart_raw n w d c hc f P select hm p

lemma actual_raw_account_le (hb : P.NoBigon) :
    Fintype.card (RawAccountIndex n w d c hc f P select hs hm hred hrad) ≤
      Fintype.card (ActualRawSide n w d c hc f P select) := by
  let g : RawAccountIndex n w d c hc f P select hs hm hred hrad → ActualRawSide n w d c hc f P select :=
    fun p => ⟨accountDart n w d c hc f P select hs hm hred hrad p,
      accountDart_raw n w d c hc f P select hs hm hred hrad hb p,
      accountDart_selected n w d c hc f P select hs hm hred hrad p⟩
  exact Fintype.card_le_of_injective g (fun _ _ hh =>
    accountDart_injective n w d c hc f P select hs hm hred hrad hb (congrArg Subtype.val hh))

end HyperbolicObstruction.ConeSkeleton
end

end OAI

end
end

section

@[expose] public section


namespace OAI

noncomputable section

open scoped BigOperators
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{u} (walkTarget n w d c hc f)) (select : P.Face → Bool)
variable (hs : P.Simple) (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
  (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w))

lemma decorationSideIndex_card :
    Fintype.card (DecorationSideIndex n w d c hc f P select) =
      4 * actualSquareCount n w d c hc f P select + 6 * actualSixCount n w d c hc f P select := by
  rw [Fintype.card_sigma,Fintype.sum_sum_type]
  simp only [Fintype.card_prod,Fintype.card_fin]
  change (∑ q : Square n w, Fintype.card (KindFace n w d c hc f P select (.inr (.inr (.inl q)))) * 4) +
    (∑ q : Six n d, Fintype.card (KindFace n w d c hc f P select (.inr (.inr (.inr q)))) * 6) = _
  rw [← Finset.sum_mul,← Finset.sum_mul]
  change actualSquareCount n w d c hc f P select * 4 + actualSixCount n w d c hc f P select * 6 = _
  omega

lemma actual_raw_lower (hb : P.NoBigon) :
    (∑ b : Fan n w, (indexedFanData n w d c hc f P select b hs hm hred hrad).payments) +
      actualTriangleCount n w d c hc f P select + 4 * actualSquareCount n w d c hc f P select +
      6 * actualSixCount n w d c hc f P select ≤ Fintype.card (ActualRawSide n w d c hc f P select) := by
  have hh := actual_raw_account_le n w d c hc f P select hs hm hred hrad hb
  change Fintype.card (AllPaymentIndex n w d c hc f P select hs hm hred hrad ⊕
    (AllTriangleIndex n w d c hc f P select hs hm hred hrad ⊕ DecorationSideIndex n w d c hc f P select)) ≤ _ at hh
  rw [Fintype.card_sum,Fintype.card_sum] at hh
  have hp : Fintype.card (AllPaymentIndex n w d c hc f P select hs hm hred hrad) =
      ∑ b : Fan n w, (indexedFanData n w d c hc f P select b hs hm hred hrad).payments := by
    have h0 := allPaymentIndex_card n w d c hc f P select hs hm hred hrad
    simp only [← Nat.card_eq_fintype_card] at h0 ⊢
    convert h0 using 1
    all_goals (congr 1; ext index; simp)
  have ht : Fintype.card (AllTriangleIndex n w d c hc f P select hs hm hred hrad) =
      actualTriangleCount n w d c hc f P select := by
    have h0 := (allTriangleIndex_card n w d c hc f P select hs hm hred hrad).trans
      (selectedTriangles_eq n w d c hc f P select hs hm hred hrad hb).symm
    simpa only [actualTriangleCount,← Nat.card_eq_fintype_card] using h0
  rw [hp,ht,decorationSideIndex_card n w d c hc f P select] at hh
  omega

end HyperbolicObstruction.ConeSkeleton
end

end OAI

end
end

section

@[expose] public section


namespace OAI

noncomputable section

open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace HyperbolicObstruction
open IncidenceTemplate.Occurrences.Shape

lemma fragment_numeric_bound {α β δ : ℝ} (ha : 0 ≤ α)
    (T Q E V W S J I Br Bd : ℕ)
    (hI : (I : ℝ) ≤ ((3-β)-7*(2-α))*T + (2-α)*W + (2-δ)*E + (3-δ)*V)
    (hA : 3*(T : ℝ) + 2*((W : ℝ)-7*T) ≤ ((Q : ℝ)+S)/2 + 2*J)
    (hQ : Q ≤ 5*W) (hJ : 2*J ≤ Bd)
    (hR : S+Q+4*E+6*V ≤ Br+2*I) :
    defectConstant α β δ * (T+Q+E+V : ℕ) ≤ (Br+Bd : ℕ) := by
  have h1 : defectConstant α β δ ≤ β-7*α := min_le_left _ _
  have h2 : defectConstant α β δ ≤ α/5 := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : defectConstant α β δ ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
  have hQ' : (Q : ℝ) ≤ 5*W := by exact_mod_cast hQ
  have hQa : α/5*(Q : ℝ) ≤ α*W := by nlinarith
  have ht1 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) T)
  have ht2 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) Q)
  have ht3 := mul_le_mul_of_nonneg_right h3 (show (0:ℝ) ≤ (E:ℝ)+V by positivity)
  have hJ' : 2*(J : ℝ) ≤ Bd := by exact_mod_cast hJ
  have hR' : (S : ℝ)+Q+4*E+6*V ≤ (Br : ℝ)+2*I := by exact_mod_cast hR
  have hBr : (0 : ℝ) ≤ Br := Nat.cast_nonneg _
  push_cast
  nlinarith

namespace ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{u} (walkTarget n w d c hc f)) (select : P.Face → Bool)
variable (hs : P.Simple) (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
  (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w))

def actualFanWeight := ∑ b : Fan n w, (indexedFanData n w d c hc f P select b hs hm hred hrad).weight
def actualPayments := ∑ b : Fan n w, (indexedFanData n w d c hc f P select b hs hm hred hrad).payments
def actualPartialCount := ∑ b : Fan n w, (indexedFanData n w d c hc f P select b hs hm hred hrad).partialCount
def actualBoundary := Fintype.card (ActualRawBoundary n w d c hc f P select) +
  Fintype.card (RadialBoundarySide n w d c hc f P select)

lemma actual_contacts_le {M : ℕ} {α β δ : ℝ}
    (hgood : Occurrences.GoodUpTo M α β δ (Sum.elim w d)) (hb : P.NoBigon)
    (hM : 8 * actualArea n w d c hc f P select ≤ M) :
    (Fintype.card (ActualContact n w d c hc f P select) : ℝ) ≤
      ((3-β)-7*(2-α)) * actualTopCount n w d c hc f P select +
      (2-α) * actualFanWeight n w d c hc f P select hs hm hred hrad +
      (2-δ) * actualSquareCount n w d c hc f P select +
      (3-δ) * actualSixCount n w d c hc f P select := by
  have hl := actual_layer_bounds n w d c hc f P select hs hm hred hrad hb hM
  have hh := actual_contact_bound n w d c hc f P select hs hm hred hrad hgood hb
    (fun j => (hl j).1) (fun j => (hl j).2.1) (fun j => (hl j).2.2.1) (fun j => (hl j).2.2.2)
  dsimp only at hh
  have ht : (∑ a, ((actualWeights n w d c hc f P select hs hm hred hrad).top a : ℝ)) =
      actualTopCount n w d c hc f P select := by
    exact_mod_cast actual_weights_top n w d c hc f P select hs hm hred hrad
  have hf : (∑ b, ((actualWeights n w d c hc f P select hs hm hred hrad).fan b : ℝ)) =
      actualFanWeight n w d c hc f P select hs hm hred hrad := by
    exact_mod_cast actual_weights_fan n w d c hc f P select hs hm hred hrad
  have hq : (∑ q, ((actualWeights n w d c hc f P select hs hm hred hrad).square q : ℝ)) =
      actualSquareCount n w d c hc f P select := by
    exact_mod_cast actual_weights_square n w d c hc f P select hs hm hred hrad
  have hv : (∑ q, ((actualWeights n w d c hc f P select hs hm hred hrad).six q : ℝ)) =
      actualSixCount n w d c hc f P select := by
    exact_mod_cast actual_weights_six n w d c hc f P select hs hm hred hrad
  rwa [ht,hf,hq,hv] at hh

include hs hm hred hrad in
/-- The full fragment estimate for the literal normalized mixed
picture, for ANY selected faces. All counts, weights, normal fan links,
indexed coincidences and size bounds are produced, not assumed. -/
theorem actual_fragment_bound {M : ℕ} {α β δ : ℝ} (ha : 0 ≤ α)
    (hgood : Occurrences.GoodUpTo M α β δ (Sum.elim w d)) (hb : P.NoBigon)
    (hM : 8 * actualArea n w d c hc f P select ≤ M) :
    defectConstant α β δ * actualArea n w d c hc f P select ≤
      actualBoundary n w d c hc f P select := by
  have hI := actual_contacts_le n w d c hc f P select hs hm hred hrad hgood hb hM
  have hA := actual_nominal_apex n w d c hc f P select hs hm hred hrad hb
  have hQ := actual_triangles_le n w d c hc f P select hs hm hred hrad
  have hJ := actual_partial_le n w d c hc f P select hs hm hred hrad
  have hR := actual_raw_lower n w d c hc f P select hs hm hred hrad hb
  have hC := actual_boundary_contacts_eq n w d c hc f P select
  rw [← hC] at hR
  have hT := selectedTriangles_eq n w d c hc f P select hs hm hred hrad hb
  have hu : @Finset.univ (Fan n w) (Subtype.fintype _) =
      @Finset.univ (Fan n w) inferInstance := by ext x; simp
  try simp only [hu] at hA hQ hJ hT
  have hA' : 3*(actualTopCount n w d c hc f P select : ℝ) +
      2*((actualFanWeight n w d c hc f P select hs hm hred hrad : ℝ)-7*actualTopCount n w d c hc f P select) ≤
      ((actualTriangleCount n w d c hc f P select : ℝ)+actualPayments n w d c hc f P select hs hm hred hrad)/2 +
      2*actualPartialCount n w d c hc f P select hs hm hred hrad := by
    have ht' : (∑ b : Fan n w, ((indexedFanData n w d c hc f P select b hs hm hred hrad).triangles : ℝ)) =
        actualTriangleCount n w d c hc f P select := by
      have ht0 : (∑ b : Fan n w, (indexedFanData n w d c hc f P select b hs hm hred hrad).triangles) =
          actualTriangleCount n w d c hc f P select := by
        simpa only [actualTriangleCount,← Nat.card_eq_fintype_card] using hT.symm
      exact_mod_cast ht0
    simpa only [actualTopCount,actualFanWeight,actualPayments,actualPartialCount,Nat.cast_sum,ht',← Nat.card_eq_fintype_card] using hA
  have hQ' : actualTriangleCount n w d c hc f P select ≤
      5 * actualFanWeight n w d c hc f P select hs hm hred hrad := by
    change Fintype.card (SelectedTriangleFace n w d c hc f P select) ≤ _
    rw [hT]
    simpa only [actualFanWeight] using hQ
  change 2 * actualPartialCount n w d c hc f P select hs hm hred hrad ≤ _ at hJ
  rw [actual_area_eq n w d c hc f P select]
  exact fragment_numeric_bound ha _ _ _ _ _ _ _ _ _ _ hI hA' hQ' hJ hR

end ConeSkeleton
end HyperbolicObstruction
end

end OAI

end
end

section

@[expose] public section


namespace OAI

noncomputable section

open scoped BigOperators
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
open Occurrences.Shape
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{u} (walkTarget n w d c hc f))

lemma actual_boundary_card (select : P.Face → Bool) :
    actualBoundary n w d c hc f P select =
      Fintype.card {x : P.Dart // select (P.faceClass x) = true ∧
        select (P.faceClass (P.pairing.edge x)) ≠ true} := by
  rw [actualBoundary,← Fintype.card_sum]
  let g : ActualRawBoundary n w d c hc f P select ⊕ RadialBoundarySide n w d c hc f P select →
      {x : P.Dart // select (P.faceClass x) = true ∧ select (P.faceClass (P.pairing.edge x)) ≠ true} :=
    Sum.elim (fun x => ⟨x.val,x.property.2⟩) (fun x => ⟨x.val,x.property.2⟩)
  apply Fintype.card_congr (Equiv.ofBijective g ?_)
  constructor
  · intro x y h
    have he := congrArg Subtype.val h
    rcases x with x | x <;> rcases y with y | y
    · exact congrArg Sum.inl (Subtype.ext he)
    · have hx := x.property.1
      have hy := y.property.1
      change x.val = y.val at he
      dsimp only [rawDart] at hx
      dsimp only [walkRadial] at hy
      rw [he,hy] at hx
      cases hx
    · have hx := x.property.1
      have hy := y.property.1
      change x.val = y.val at he
      dsimp only [rawDart] at hy
      dsimp only [walkRadial] at hx
      rw [he,hy] at hx
      cases hx
    · exact congrArg Sum.inr (Subtype.ext he)
  · rintro ⟨x,hx,he⟩
    cases hr : isLetter n w (walkLabel n w d (P.index x)) with
    | false => exact ⟨.inr ⟨x,hr,hx,he⟩,rfl⟩
    | true => exact ⟨.inl ⟨x,hr,hx,he⟩,rfl⟩

variable {I : Type*} [Fintype I] (part : P.Face → I)

def partSelect (i : I) (F : P.Face) : Bool := decide (part F = i)

omit [Fintype I] in
lemma part_area (i : I) : actualArea n w d c hc f P (partSelect n w d c hc f P part i) =
    Fintype.card {F : P.Face // part F = i} := by
  apply Fintype.card_congr (Equiv.subtypeEquivRight _)
  intro F
  simp only [partSelect,decide_eq_true_eq]

omit [Fintype I] in
lemma part_boundary (i : I) : actualBoundary n w d c hc f P (partSelect n w d c hc f P part i) =
    Fintype.card (PartBoundary P.pairing (part ∘ P.faceClass) i) := by
  rw [actual_boundary_card]
  apply Fintype.card_congr (Equiv.subtypeEquivRight _)
  intro x
  simp [partSelect,Function.comp_apply]

lemma sum_part_area : (∑ i, actualArea n w d c hc f P (partSelect n w d c hc f P part i)) =
    Fintype.card P.Face := by
  simp only [part_area]
  exact sum_part_sizes part

lemma sum_part_boundary : (∑ i, actualBoundary n w d c hc f P (partSelect n w d c hc f P part i)) =
    2 * Fintype.card (CutContact P.pairing (part ∘ P.faceClass)) := by
  simp only [part_boundary]
  exact (PictureSwitch.sum_part_boundary P.pairing (part ∘ P.faceClass)).trans
    (cut_sides_twice P.pairing (part ∘ P.faceClass))

/-- Summing fragment bounds over a partition of faces bounds the total defect
by twice the number of cut contacts. -/
theorem actual_partition_bound {M : ℕ} {α β δ : ℝ} (ha : 0 ≤ α)
    (hgood : Occurrences.GoodUpTo M α β δ (Sum.elim w d))
    (hs : P.Simple) (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w)) (hb : P.NoBigon)
    (hM : ∀ i, 8 * Fintype.card {F : P.Face // part F = i} ≤ M) :
    defectConstant α β δ * Fintype.card P.Face ≤
      2 * (Fintype.card (CutContact P.pairing (part ∘ P.faceClass)) : ℝ) := by
  have hi (i : I) := actual_fragment_bound n w d c hc f P (partSelect n w d c hc f P part i)
    hs hm hred hrad ha hgood hb (by rw [part_area]; exact hM i)
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun i _ => hi i)
  rw [← Finset.mul_sum,← Nat.cast_sum,← Nat.cast_sum,sum_part_area,sum_part_boundary] at h
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using h

end HyperbolicObstruction.ConeSkeleton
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
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
open Occurrences.Shape
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{u} (walkTarget n w d c hc f))

lemma same_frozen_face {x y : P.Dart} {k : FrozenCell n w d} {o : Bool}
    {i : Fin ((frozenBoundary n w d).size k)} (hx : P.index x = .inr ⟨k,o,i⟩)
    (hxy : P.pairing.face.SameCycle x y) :
    ∃ o' i', P.index y = .inr ⟨k,o',i'⟩ := by
  have hk := walkKind_cycle n w d c hc f P hxy
  rw [hx] at hk
  cases hy : P.index y with
  | inl s => rw [hy] at hk; cases hk
  | inr s =>
    rcases s with ⟨k',o',i'⟩
    rw [hy] at hk
    have he : k = k' := Sum.inr.inj hk
    subst k'
    exact ⟨o',i',rfl⟩

lemma frozen_face_degree_le (hs : P.Simple) (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    (x : P.Dart) (k : FrozenCell n w d) (o : Bool) (i : Fin ((frozenBoundary n w d).size k))
    (hx : P.index x = .inr ⟨k,o,i⟩) :
    Fintype.card {y : P.Dart // P.pairing.face.SameCycle x y} ≤ 12 := by
  let F := {y : P.Dart // P.pairing.face.SameCycle x y}
  have hF (y : F) : ∃ p : Bool × Fin ((frozenBoundary n w d).size k), P.index y.val = .inr ⟨k,p.1,p.2⟩ := by
    obtain ⟨o',i',he⟩ := same_frozen_face n w d c hc f P hx y.property
    exact ⟨⟨o',i'⟩,he⟩
  let g : F → Bool × Fin ((frozenBoundary n w d).size k) := fun y => (hF y).choose
  have hg (y : F) : P.index y.val = .inr ⟨k,(g y).1,(g y).2⟩ := (hF y).choose_spec
  have hinj : Function.Injective g := by
    intro y z he
    apply Subtype.ext
    apply P.normalized_index_inj hs _ hm (y.property.symm.trans z.property)
    rw [hg,hg,he]
  have hcard := Fintype.card_le_of_injective g hinj
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at hcard
  have hk : (frozenBoundary n w d).size k ≤ 6 := by rcases k with k | (k | k) <;> norm_num [frozenBoundary,frozenCell,size]
  exact hcard.trans (by omega)

/-- The uniform degree bound for the literal dual multigraph.
Degree counts side copies, so parallel edges and loops are not discarded. -/
theorem actual_face_degree_le (hs : P.Simple) (hb : P.NoBigon)
    (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f)) (F : P.Face) :
    Fintype.card {y : P.Dart // P.faceClass y = F} ≤ 15 := by
  have he : Fintype.card {y : P.Dart // P.faceClass y = F} =
      Fintype.card {y : P.Dart // P.pairing.face.SameCycle F.out y} := by
    apply Fintype.card_congr (Equiv.subtypeEquivRight _)
    intro y
    rw [← P.faceClass_eq,P.faceClass_out,eq_comm]
  rw [he]
  cases hx : P.index F.out with
  | inl s =>
    let B := mappedMacroPolygon n w d c hc f P hs hb F.out s.1 s.2 hx
    exact B.perimeter_le
  | inr s =>
    rcases s with ⟨k,o,i⟩
    exact (frozen_face_degree_le n w d c hc f P hs hm F.out k o i hx).trans (by decide)

/-- With a small sparse partition, the closed normal picture is empty. -/
theorem normal_empty_of_sparse_partition {I : Type*} [Fintype I] (part : P.Face → I)
    {K : ℕ} {α β δ η : ℝ} (ha : 0 < α) (hbeta : 7*α < β) (hd : 0 < δ)
    (heta : 2*η < defectConstant α β δ)
    (hgood : Occurrences.GoodUpTo (8*K) α β δ (Sum.elim w d))
    (hs : P.Simple) (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w)) (hb : P.NoBigon)
    (hsize : ∀ i, Fintype.card {F : P.Face // part F = i} ≤ K)
    (hcut : (Fintype.card (CutContact P.pairing (part ∘ P.faceClass)) : ℝ) ≤ η*Fintype.card P.Face) :
    IsEmpty P.Dart := by
  have halpha : 0 ≤ α := by
    have hdefect := defectConstant_pos ha hbeta hd
    have hbound : defectConstant α β δ ≤ α / 5 :=
      (min_le_right _ _).trans (min_le_left _ _)
    linarith only [hdefect, hbound]
  have h := actual_partition_bound n w d c hc f P part halpha hgood hs hm hred hrad hb
    (fun i => Nat.mul_le_mul_left 8 (hsize i))
  simp only [← Nat.card_eq_fintype_card] at h hcut
  have hz : (Nat.card P.Face : ℝ) = 0 := by
    have hnonneg := Nat.cast_nonneg (α := ℝ) (Nat.card P.Face)
    nlinarith
  have hf : Fintype.card P.Face = 0 := by rw [← Nat.card_eq_fintype_card]; exact_mod_cast hz
  have : IsEmpty P.Face := Fintype.card_eq_zero_iff.mp hf
  exact ⟨fun x => isEmptyElim (P.faceClass x)⟩

end HyperbolicObstruction.ConeSkeleton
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

noncomputable section

namespace HyperbolicObstruction.ConeSkeleton.RelDisk
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → Alphabet n)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{0} (target n w d ell hell word c hc f))

variable (select : P.Face → Bool)

abbrev SelectedOccurrence := {a : Top n w // ∃ F : P.Face, select F = true ∧ P.faceKind F = .inl (.inl a)}

noncomputable instance : Fintype (SelectedOccurrence n w d ell hell word c hc f P select) := Fintype.ofFinite _

variable (b : Fan n w)

def selectedOccurrence' (F : SelectedTop n w d ell hell word c hc f P select b) :
    SelectedOccurrence n w d ell hell word c hc f P select :=
  ⟨selectedOccurrence n w d ell hell word c hc f P select b F,F.val,F.property.1,
    selectedOccurrence_kind n w d ell hell word c hc f P select b F⟩

/-- The actual selected fragment of an actual normalized genus-zero mapped
picture supplies EVERY field of the local fan-link data. No apex bound,
no triangle-link normality and no contact separation is assumed. -/
def indexedFanData (hs : P.Simple) (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
    (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w)) :
    FanLink.IndexedFanData (ApexInstance n w d ell hell word c hc f P select b)
      (SelectedTop n w d ell hell word c hc f P select b) (SelectedOccurrence n w d ell hell word c hc f P select)
      (fun z => P.Link z.val) where
  next := fun z => P.linkNext z.val
  cyclic := fun z => P.link_cyclic z.val
  mark := fragmentMark n w d ell hell word c hc f P select b
  line := fun _ x => dartPart n w ((target n w d ell hell word c hc f).label (P.index x.val))
  occurrence := selectedOccurrence' n w d ell hell word c hc f P select b
  represented := fragment_represented n w d ell hell word c hc f P select b
  card_le := fragment_card n w d ell hell word c hc f P select b hrad
  no_fixed := fragment_no_fixed n w d ell hell word c hc f P select b hm hred
  bipartite := fragment_bipartite n w d ell hell word c hc f P select b hm
  no_backtrack := fragment_no_backtrack n w d ell hell word c hc f P select b hm hred
  no_same_side := by
    intro z x F G hx hy h
    exact fragment_no_same_side n w d ell hell word c hc f P select b hred z x F G hx hy (congrArg Subtype.val h)
  unique_turn := fragment_unique_turn n w d ell hell word c hc f P select b hs



end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI

end
end

section

@[expose] public section


namespace OAI

noncomputable section
open scoped BigOperators

namespace HyperbolicObstruction.ConeSkeleton.RelDisk
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → Alphabet n)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{0} (target n w d ell hell word c hc f))

variable (select : P.Face → Bool)

variable (hs : P.Simple) (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
  (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w))

abbrev AllTurnIndex := Σ b : Fan n w,
  (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).TurnIndex

def allTurnDart (p : AllTurnIndex n w d ell hell word c hc f P select hs hm hred hrad) :
    TopTurnDart n w d ell hell word c hc f P select := by
  refine ⟨p.2.val.2.val,?_,instance_apex n w d ell hell word c hc f P select p.1 p.2.val.1 p.2.val.2,?_⟩
  · by_contra hh
    have he := (mark_absent n w d ell hell word c hc f P select p.1 p.2.val.1 p.2.val.2).mpr hh
    obtain ⟨F,hF⟩ := p.2.property
    change fragmentMark n w d ell hell word c hc f P select p.1 p.2.val.1 p.2.val.2 = .top F at hF
    rw [he] at hF
    cases hF
  · obtain ⟨F,hF⟩ := p.2.property
    obtain ⟨e,he⟩ := mark_top_index n w d ell hell word c hc f P select p.1 p.2.val.1 p.2.val.2 F hF
    rw [he]; rfl

lemma allTurnDart_surjective : Function.Surjective
    (allTurnDart n w d ell hell word c hc f P select hs hm hred hrad) := by
  intro x
  obtain ⟨b,hb⟩ : ∃ b, start n w ((target n w d ell hell word c hc f).label (P.index x.val)) = .inr b := by
    cases he : start n w ((target n w d ell hell word c hc f).label (P.index x.val)) with
    | inl a => have hh := x.property.2.1; rw [he] at hh; cases hh
    | inr b => exact ⟨b,rfl⟩
  let z := apexInstanceAt n w d ell hell word c hc f P select b x.val x.property.1 hb
  let y : P.Link z.val := ⟨x.val,rfl⟩
  have ht : ∃ a e, P.index x.val = .inl (.inl (a,e)) := by
    cases he : P.index x.val with
    | inl s =>
      cases s with
      | inl s => exact ⟨s.1,s.2,rfl⟩
      | inr s => have hh := x.property.2.2; rw [he] at hh; cases hh
    | inr s => have hh := x.property.2.2; rw [he] at hh; cases hh

  have hmark : ∃ F, fragmentMark n w d ell hell word c hc f P select b z y = .top F := by
    unfold fragmentMark
    exact ⟨_,by rw [dif_pos x.property.1,dif_pos ht]⟩
  exact ⟨⟨b,⟨⟨z,y⟩,hmark⟩⟩,Subtype.ext rfl⟩

lemma allTurnIndex_card :
    Fintype.card (AllTurnIndex n w d ell hell word c hc f P select hs hm hred hrad) =
      ∑ b : Fan n w, (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).turns := by
  rw [← Nat.card_eq_fintype_card]
  exact FanLink.IndexedFanData.family_natTurnIndex_card
    (fun b => indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad)

/-- All selected top apex darts are really fan turns. Together with the
actual macro cycle bound this supplies the source `sum d_z >= 3T`. -/
theorem actual_turns_ge (hb : P.NoBigon) :
    3 * Fintype.card (SelectedTopFace n w d ell hell word c hc f P select) ≤
      ∑ b : Fan n w, (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).turns := by
  have h1 := selected_top_turns_ge n w d ell hell word c hc f P select hs hb
  have h2 := Fintype.card_le_of_surjective _
    (allTurnDart_surjective n w d ell hell word c hc f P select hs hm hred hrad)
  exact h1.trans (h2.trans_eq (allTurnIndex_card n w d ell hell word c hc f P select hs hm hred hrad))

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI

end
end

section

@[expose] public section


namespace OAI

noncomputable section
open scoped BigOperators

namespace HyperbolicObstruction.ConeSkeleton.RelDisk
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → Alphabet n)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{0} (target n w d ell hell word c hc f))

variable (select : P.Face → Bool)

def walkApex (x : P.Dart) := isApex n w (start n w ((target n w d ell hell word c hc f).label (P.index x)))
def walkSelected (x : P.Dart) := select (P.faceClass x)
def walkRadial (x : P.Dart) : Prop := isLetter n w ((target n w d ell hell word c hc f).label (P.index x)) = false

abbrev RadialBoundarySide := P.pairing.BoundarySide (fun x => walkSelected n w d ell hell word c hc f P select x = true)
  (walkRadial n w d ell hell word c hc f P)

lemma walk_apex_previous (x : P.Dart) :
    walkApex n w d ell hell word c hc f P (P.pairing.vertex⁻¹ x) = walkApex n w d ell hell word c hc f P x := by
  exact congrArg (isApex n w) (start_link_constant n w d ell hell word c hc f P
    (sameCycle_inv.mp (SameCycle.rfl.apply_left)))
lemma walk_apex_paired (x : P.Dart) (hx : walkApex n w d ell hell word c hc f P x = true) :
    walkApex n w d ell hell word c hc f P (P.pairing.edge x) = false := by
  change isApex n w (start n w ((target n w d ell hell word c hc f).label (P.index (P.pairing.edge x)))) = false
  have he : (target n w d ell hell word c hc f).label (P.index (P.pairing.edge x)) = rev n w ((target n w d ell hell word c hc f).label (P.index x)) := P.paired x
  rw [he]
  exact radial n w _ hx
lemma walk_apex_radial (x : P.Dart) (hx : walkApex n w d ell hell word c hc f P x = true) :
    walkRadial n w d ell hell word c hc f P x := by
  change isApex n w (start n w ((target n w d ell hell word c hc f).label (P.index x))) = true at hx
  change isLetter n w ((target n w d ell hell word c hc f).label (P.index x)) = false
  generalize hh : (target n w d ell hell word c hc f).label (P.index x) = l at *
  rcases l with ⟨e,o⟩
  cases e with
  | inl a => cases hx
  | inr e => rfl
lemma walk_radial_paired (x : P.Dart) :
    walkRadial n w d ell hell word c hc f P (P.pairing.edge x) ↔ walkRadial n w d ell hell word c hc f P x := by
  unfold walkRadial
  have he : (target n w d ell hell word c hc f).label (P.index (P.pairing.edge x)) = rev n w ((target n w d ell hell word c hc f).label (P.index x)) := P.paired x
  rw [he]
  rfl

lemma walk_transitions_le_boundary : Fintype.card
    (P.pairing.VertexTransition (walkApex n w d ell hell word c hc f P) (walkSelected n w d ell hell word c hc f P select)) ≤
    Fintype.card (RadialBoundarySide n w d ell hell word c hc f P select) := by
  apply P.pairing.vertex_transitions_le_boundary
  · intro x; exact congrArg select (P.faceClass_apply x)
  · exact walk_apex_previous n w d ell hell word c hc f P
  · exact walk_apex_paired n w d ell hell word c hc f P
  · exact walk_apex_radial n w d ell hell word c hc f P
  · exact walk_radial_paired n w d ell hell word c hc f P

lemma fragment_active (b : Fan n w) (z : ApexInstance n w d ell hell word c hc f P select b) (x : P.Link z.val) :
    (fragmentMark n w d ell hell word c hc f P select b z x).plain.active = select (P.faceClass x.val) := by
  unfold fragmentMark
  split_ifs with hs ht <;> simp_all [FanLink.Mark.plain,FanLink.State.active]

/-- Tags on actual apex corners are determined by their source dart. -/
lemma apexCorner_injective : Function.Injective
    (fun p : Σ b : Fan n w, Σ z : ApexInstance n w d ell hell word c hc f P select b, P.Link z.val => p.2.2.val) := by
  rintro ⟨b,z,x⟩ ⟨a,y,k⟩ h
  have hb : b = a := Sum.inr.inj ((instance_start n w d ell hell word c hc f P select b z x).symm.trans
    ((congrArg (fun t => start n w ((target n w d ell hell word c hc f).label (P.index t))) h).trans
      (instance_start n w d ell hell word c hc f P select a y k)))
  subst a
  have hz : z = y := Subtype.ext (x.property.symm.trans ((congrArg P.vertexClass h).trans k.property))
  subst y
  exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Subtype.ext h))))

variable (hs : P.Simple) (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
  (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w))

abbrev AllBoundaryIndex := Σ b : Fan n w,
  (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).BoundaryIndex

def boundaryTransition (p : AllBoundaryIndex n w d ell hell word c hc f P select hs hm hred hrad) :
    P.pairing.VertexTransition (walkApex n w d ell hell word c hc f P) (walkSelected n w d ell hell word c hc f P select) := by
  refine ⟨p.2.val.2.val,instance_apex n w d ell hell word c hc f P select p.1 p.2.val.1 p.2.val.2,?_⟩
  have hh := p.2.property
  change (fragmentMark n w d ell hell word c hc f P select p.1 p.2.val.1 p.2.val.2).plain.active ≠
    (fragmentMark n w d ell hell word c hc f P select p.1 p.2.val.1 (P.linkNext p.2.val.1.val p.2.val.2)).plain.active at hh
  rw [fragment_active,fragment_active] at hh
  exact hh

lemma boundaryTransition_injective : Function.Injective
    (boundaryTransition n w d ell hell word c hc f P select hs hm hred hrad) := by
  intro p q h
  have hh : (⟨p.1,p.2.val⟩ : Σ b : Fan n w, Σ z : ApexInstance n w d ell hell word c hc f P select b, P.Link z.val) =
      ⟨q.1,q.2.val⟩ := apexCorner_injective n w d ell hell word c hc f P select (congrArg Subtype.val h)
  rcases p with ⟨b,x⟩; rcases q with ⟨a,y⟩
  have hb : b = a := congrArg Sigma.fst hh
  subst a
  have hv : x.val = y.val := eq_of_heq (Sigma.mk.inj_iff.mp hh).2
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext hv))

lemma allBoundaryIndex_card : Fintype.card (AllBoundaryIndex n w d ell hell word c hc f P select hs hm hred hrad) =
    ∑ b : Fan n w, (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).boundary := by
  rw [← Nat.card_eq_fintype_card]
  exact FanLink.IndexedFanData.family_natBoundaryIndex_card
    (fun b => indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad)

/-- The partial-apex error is paid by actual radial boundary sides. No
radial-side accounting identity is supplied as an extra hypothesis. -/
theorem actual_radial_sides :
    (∑ b : Fan n w, (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).boundary) ≤
      Fintype.card (RadialBoundarySide n w d ell hell word c hc f P select) := by
  rw [← allBoundaryIndex_card n w d ell hell word c hc f P select hs hm hred hrad]
  exact (Fintype.card_le_of_injective _
    (boundaryTransition_injective n w d ell hell word c hc f P select hs hm hred hrad)).trans
    (walk_transitions_le_boundary n w d ell hell word c hc f P select)

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI

end
end

section

@[expose] public section


namespace OAI

noncomputable section
open scoped BigOperators

namespace HyperbolicObstruction.ConeSkeleton.RelDisk
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → Alphabet n)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{0} (target n w d ell hell word c hc f))

variable (select : P.Face → Bool)
variable (hs : P.Simple) (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
  (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w))

/-- The summed apex estimate is now a theorem about the actual selected
mixed-picture faces. All nominal slots, turns, partial links and radial
boundary sides are extracted from the picture itself. -/
theorem actual_nominal_apex (hb : P.NoBigon) :
    3 * (Fintype.card (SelectedTopFace n w d ell hell word c hc f P select) : ℝ) +
      2 * ((∑ b : Fan n w, ((indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).weight : ℝ)) -
        7 * Fintype.card (SelectedTopFace n w d ell hell word c hc f P select)) ≤
    ((∑ b : Fan n w, ((indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).triangles : ℝ)) +
      ∑ b : Fan n w, ((indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).payments : ℝ))/2 +
      2 * ∑ b : Fan n w, ((indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).partialCount : ℝ) := by
  have ha := Finset.sum_le_sum (s := Finset.univ)
    (fun b _ => (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).apex_bound)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_div,← Finset.mul_sum] at ha
  have ht : 3 * (Fintype.card (SelectedTopFace n w d ell hell word c hc f P select) : ℝ) ≤
      ∑ b : Fan n w, ((indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).turns : ℝ) := by
    exact_mod_cast actual_turns_ge n w d ell hell word c hc f P select hs hm hred hrad hb
  have hslot : (∑ b : Fan n w, (Fintype.card (SelectedTop n w d ell hell word c hc f P select b) : ℝ)) =
      7 * Fintype.card (SelectedTopFace n w d ell hell word c hc f P select) := by
    have h0 : (∑ b : Fan n w, Fintype.card (SelectedTop n w d ell hell word c hc f P select b)) =
        7 * Fintype.card (SelectedTopFace n w d ell hell word c hc f P select) := by
      convert fragment_slots_eq n w d ell hell word c hc f P select using 3
    exact_mod_cast h0
  rw [hslot] at ha
  linarith

lemma actual_triangles_le :
    (∑ b : Fan n w, (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).triangles) ≤
      5 * ∑ b : Fan n w, (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).weight := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun b _ => (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).triangles_le)
  simpa only [← Finset.mul_sum] using h

lemma actual_partial_le :
    2 * (∑ b : Fan n w, (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).partialCount) ≤
      Fintype.card (RadialBoundarySide n w d ell hell word c hc f P select) := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun b _ => (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).partial_le_boundary)
  have h' : 2 * (∑ b : Fan n w, (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).partialCount) ≤
      ∑ b : Fan n w, (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).boundary := by
    simpa only [← Finset.mul_sum] using h
  exact h'.trans (actual_radial_sides n w d ell hell word c hc f P select hs hm hred hrad)

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI

end
end

section

@[expose] public section


namespace OAI

noncomputable section
open scoped BigOperators

namespace HyperbolicObstruction.ConeSkeleton.RelDisk
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → Alphabet n)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{0} (target n w d ell hell word c hc f))

variable (select : P.Face → Bool)
variable (hs : P.Simple) (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
  (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w))

abbrev AllTriangleIndex := Σ b : Fan n w,
  (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).TriangleIndex
abbrev triangleCorner (p : AllTriangleIndex n w d ell hell word c hc f P select hs hm hred hrad) := p.2.val.2.val

def triangleRawDart (p : AllTriangleIndex n w d ell hell word c hc f P select hs hm hred hrad) : P.Dart :=
  P.pairing.face (triangleCorner n w d ell hell word c hc f P select hs hm hred hrad p)

lemma triangle_selected (p : AllTriangleIndex n w d ell hell word c hc f P select hs hm hred hrad) :
    select (P.faceClass (triangleCorner n w d ell hell word c hc f P select hs hm hred hrad p)) = true := by
  by_contra hh
  have hx := (mark_absent n w d ell hell word c hc f P select p.1 p.2.val.1 p.2.val.2).mpr hh
  have ht := p.2.property
  change fragmentMark n w d ell hell word c hc f P select p.1 p.2.val.1 p.2.val.2 = .triangle at ht
  rw [hx] at ht
  cases ht

lemma triangle_raw_index (p : AllTriangleIndex n w d ell hell word c hc f P select hs hm hred hrad) :
    ∃ g o, P.index (triangleRawDart n w d ell hell word c hc f P select hs hm hred hrad p) =
      .inl (.inr ⟨.inl g,o,(1 : Fin 3)⟩) := by
  obtain ⟨g,o,hx⟩ := mark_triangle_corner n w d ell hell word c hc f P select p.1 p.2.val.1 p.2.val.2 p.2.property
  have he := hm.commute ⟨p.2.val.2.val,by rw [hx]; rfl⟩
  change P.index (P.pairing.face p.2.val.2.val) =
    (frozen n w d ell hell word c hc f).next (P.index p.2.val.2.val) at he
  refine ⟨g,o,?_⟩
  change P.index (P.pairing.face p.2.val.2.val) = _
  rw [he,hx]
  cases o <;> rfl

lemma triangleRawDart_injective : Function.Injective
    (triangleRawDart n w d ell hell word c hc f P select hs hm hred hrad) := by
  intro p q h
  have hh := apexCorner_injective n w d ell hell word c hc f P select
    (a₁ := ⟨p.1,p.2.val⟩) (a₂ := ⟨q.1,q.2.val⟩) (P.pairing.face.injective h)
  rcases p with ⟨b,x⟩; rcases q with ⟨a,y⟩
  have hb : b = a := congrArg Sigma.fst hh
  subst a
  have hv : x.val = y.val := eq_of_heq (Sigma.mk.inj_iff.mp hh).2
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext hv))

lemma allTriangleIndex_card :
    Fintype.card (AllTriangleIndex n w d ell hell word c hc f P select hs hm hred hrad) =
      ∑ b : Fan n w, (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).triangles := by
  rw [← Nat.card_eq_fintype_card]
  exact FanLink.IndexedFanData.family_natTriangleIndex_card
    (fun b => indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad)

abbrev SelectedTriangleFace := {F : P.Face // select F = true ∧
  ∃ g : FanTriangle n w, P.faceKind F = .inl (.inr (.inl g))}
noncomputable instance : Fintype (SelectedTriangleFace n w d ell hell word c hc f P select) := Fintype.ofFinite _

def triangleFace (p : AllTriangleIndex n w d ell hell word c hc f P select hs hm hred hrad) :
    SelectedTriangleFace n w d ell hell word c hc f P select := by
  refine ⟨P.faceClass (triangleCorner n w d ell hell word c hc f P select hs hm hred hrad p),
    triangle_selected n w d ell hell word c hc f P select hs hm hred hrad p,?_⟩
  obtain ⟨g,o,hx⟩ := mark_triangle_corner n w d ell hell word c hc f P select p.1 p.2.val.1 p.2.val.2 p.2.property
  refine ⟨g,?_⟩
  change (target n w d ell hell word c hc f).kind (P.index p.2.val.2.val) = _
  rw [hx]
  rfl

lemma triangleFace_surjective : Function.Surjective
    (triangleFace n w d ell hell word c hc f P select hs hm hred hrad) := by
  intro F
  obtain ⟨g,hg⟩ := F.property.2
  have ho := P.faceClass_out F.val
  have hg' : (target n w d ell hell word c hc f).kind (P.index F.val.out) = .inl (.inr (.inl g)) := by
    change P.faceKind (P.faceClass F.val.out) = _
    rw [ho]
    exact hg
  obtain ⟨o,i,hi⟩ : ∃ (o : Bool) (i : Fin 3), P.index F.val.out = .inl (.inr ⟨.inl g,o,i⟩) := by
    cases h : P.index F.val.out with
    | inl s =>
      cases s with
      | inl x => rw [h] at hg'; cases hg'
      | inr s =>
        rcases s with ⟨k,o,i⟩
        rw [h] at hg'
        have hk : k = .inl g := Sum.inr.inj (Sum.inl.inj hg')
        subst k
        exact ⟨o,i,rfl⟩
    | inr s => rw [h] at hg'; cases hg'

  obtain ⟨y,hy,he⟩ := frozen_side_exists n w d ell hell word c hc f P hm hi (if o then (0 : Fin 3) else (2 : Fin 3))
  have hface : P.faceClass y = F.val := ((P.faceClass_eq).mpr hy).symm.trans ho
  have hsel : select (P.faceClass y) = true := by rw [hface]; exact F.property.1
  have hstart : start n w ((target n w d ell hell word c hc f).label (P.index y)) = .inr g.1 := by
    change P.index y = .inl (frozenCorner n w d g o) at he
    rw [he,corner_label]
    cases o <;> rfl
  let z := apexInstanceAt n w d ell hell word c hc f P select g.1 y hsel hstart
  let x : P.Link z.val := ⟨y,rfl⟩
  have hnot : ¬∃ a e, P.index y = .inl (.inl (a,e)) := by rw [he]; simp
  have hmark : fragmentMark n w d ell hell word c hc f P select g.1 z x = .triangle := by
    unfold fragmentMark
    rw [dif_pos hsel,dif_neg hnot]
  refine ⟨⟨g.1,⟨⟨z,x⟩,hmark⟩⟩,?_⟩
  exact Subtype.ext hface


lemma triangleFace_injective (hb : P.NoBigon) : Function.Injective
    (triangleFace n w d ell hell word c hc f P select hs hm hred hrad) := by
  intro p q he
  apply triangleRawDart_injective n w d ell hell word c hc f P select hs hm hred hrad
  have hface := congrArg Subtype.val he
  change P.faceClass p.2.val.2.val = P.faceClass q.2.val.2.val at hface
  have hf : P.faceClass (triangleRawDart n w d ell hell word c hc f P select hs hm hred hrad p) =
      P.faceClass (triangleRawDart n w d ell hell word c hc f P select hs hm hred hrad q) := by
    simpa only [triangleRawDart,P.faceClass_apply] using hface
  obtain ⟨g,o,hp⟩ := triangle_raw_index n w d ell hell word c hc f P select hs hm hred hrad p
  obtain ⟨g',o',hq⟩ := triangle_raw_index n w d ell hell word c hc f P select hs hm hred hrad q
  have hk := congrArg P.faceKind hf
  change (target n w d ell hell word c hc f).kind (P.index (triangleRawDart n w d ell hell word c hc f P select hs hm hred hrad p)) =
    (target n w d ell hell word c hc f).kind (P.index (triangleRawDart n w d ell hell word c hc f P select hs hm hred hrad q)) at hk
  rw [hp,hq] at hk
  have hg : g = g' := Sum.inl.inj (Sum.inr.inj (Sum.inl.inj hk))
  apply raw_position_once_per_face n w d ell hell word c hc f P hs hb hm
    (p := .inr (.inl g)) (P.faceClass_eq.mp hf)
  · rw [hp]; cases o <;> rfl
  · rw [hq]; cases o' <;> rfl
  · rw [hp]; rfl
  · rw [hq,hg]; rfl

lemma selectedTriangles_eq (hb : P.NoBigon) :
    Fintype.card (SelectedTriangleFace n w d ell hell word c hc f P select) =
      ∑ b : Fan n w, (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).triangles := by
  rw [← allTriangleIndex_card n w d ell hell word c hc f P select hs hm hred hrad]
  exact (Fintype.card_congr (Equiv.ofBijective _
    ⟨triangleFace_injective n w d ell hell word c hc f P select hs hm hred hrad hb,
     triangleFace_surjective n w d ell hell word c hc f P select hs hm hred hrad⟩)).symm

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI

end
end

section

@[expose] public section


namespace OAI

noncomputable section
open scoped BigOperators

namespace HyperbolicObstruction.ConeSkeleton.RelDisk
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → Alphabet n)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{0} (target n w d ell hell word c hc f))

variable (select : P.Face → Bool)
variable (hs : P.Simple) (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
  (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w))

lemma top_count_le_slot (a : Top n w) (i : Fin 7) :
    Fintype.card (KindFace n w d ell hell word c hc f P select (.inl a)) ≤
      (indexedFanData n w d ell hell word c hc f P select (slot n w a i) hs hm hred hrad).weight := by
  by_cases he : Nonempty (KindFace n w d ell hell word c hc f P select (.inl a))
  · let F := Classical.choice he
    let ao : SelectedOccurrence n w d ell hell word c hc f P select := ⟨a,F.val,F.property⟩
    let b := slot n w a i
    let D := indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad
    let g : KindFace n w d ell hell word c hc f P select (.inl a) →
        {H : SelectedTop n w d ell hell word c hc f P select b // D.occurrence H = ao} := fun H =>
      ⟨⟨H.val,H.property.1,a,H.property.2,i,rfl⟩,by
        apply Subtype.ext
        exact Sum.inl.inj (Sum.inl.inj ((selectedOccurrence_kind n w d ell hell word c hc f P select b _).symm.trans H.property.2))⟩
    have hcount : Fintype.card (KindFace n w d ell hell word c hc f P select (.inl a)) ≤ D.multiplicity ao := by
      apply Fintype.card_le_of_injective g
      intro H K h
      exact Subtype.ext (congrArg (fun z => z.val.val) h)
    exact hcount.trans ((Finset.le_sup (f := D.multiplicity) (Finset.mem_univ ao)).trans (le_max_right _ _))
  · have hi : IsEmpty (KindFace n w d ell hell word c hc f P select (.inl a)) := not_nonempty_iff.mp he
    have hzero : Fintype.card (KindFace n w d ell hell word c hc f P select (.inl a)) = 0 := Fintype.card_eq_zero_iff.mpr hi
    rw [hzero]
    exact Nat.zero_le _

lemma indexed_weight_congr {b b' : Fan n w} (h : b = b') :
    (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).weight =
    (indexedFanData n w d ell hell word c hc f P select b' hs hm hred hrad).weight := by
  cases h
  rfl

/-- Weights are the literal selected-face multiplicities and maximum of actual
apex count / same-top slot multiplicity. No contact capacity is a field. -/
def actualWeights : (occurrenceShape n w).Weights (v := Fintype.card (Six n d)) where
  top := fun a => Fintype.card (KindFace n w d ell hell word c hc f P select (.inl ((enumTop n w).symm a)))
  fan := fun b => (indexedFanData n w d ell hell word c hc f P select ((enumFan n w).symm b) hs hm hred hrad).weight
  square := fun q => Fintype.card (KindFace n w d ell hell word c hc f P select (.inr (.inr (.inl ((enumSquare n w).symm q)))))
  six := fun q => Fintype.card (KindFace n w d ell hell word c hc f P select (.inr (.inr (.inr ((enumSix n d).symm q)))))
  slot := by
    intro a i
    change _ ≤ (indexedFanData n w d ell hell word c hc f P select
      ((enumFan n w).symm ((enumFan n w) (slot n w ((enumTop n w).symm a) i))) hs hm hred hrad).weight
    rw [indexed_weight_congr n w d ell hell word c hc f P select hs hm hred hrad ((enumFan n w).symm_apply_apply _)]
    exact top_count_le_slot n w d ell hell word c hc f P select hs hm hred hrad _ i

lemma actual_position_capacity (hb : P.NoBigon) (p : RawPosition n w d) :
    Fintype.card (RawPositionSide n w d ell hell word c hc f P select p) ≤
      (actualWeights n w d ell hell word c hc f P select hs hm hred hrad).position (rawToPosition n w d p) := by
  rcases p with a | (g | (⟨q,i⟩ | ⟨q,i⟩))
  · have hh := raw_multiplicity_le_faces n w d ell hell word c hc f P select hs hb hm (.inl a)
    simp only [← Nat.card_eq_fintype_card] at hh
    simpa only [actualWeights,Occurrences.Shape.Weights.position,rawToPosition,Equiv.symm_apply_apply,
      rawRepresentative,walkKind,FanLink.IndexedFanData.weight, ← Nat.card_eq_fintype_card] using hh
  · have hh := raw_fan_multiplicity_le n w d ell hell word c hc f P select hm hred hrad g
    change _ ≤ (indexedFanData n w d ell hell word c hc f P select
      ((enumFan n w).symm ((enumFan n w) g.1)) hs hm hred hrad).weight
    rw [indexed_weight_congr n w d ell hell word c hc f P select hs hm hred hrad ((enumFan n w).symm_apply_apply _)]
    exact hh.trans (le_max_left _ _)
  · have hh := raw_multiplicity_le_faces n w d ell hell word c hc f P select hs hb hm (.inr (.inr (.inl (q,i))))
    simp only [← Nat.card_eq_fintype_card] at hh
    simpa only [actualWeights,Occurrences.Shape.Weights.position,rawToPosition,Equiv.symm_apply_apply,
      rawRepresentative,walkKind,FanLink.IndexedFanData.weight, ← Nat.card_eq_fintype_card] using hh
  · have hh := raw_multiplicity_le_faces n w d ell hell word c hc f P select hs hb hm (.inr (.inr (.inr (q,i))))
    simp only [← Nat.card_eq_fintype_card] at hh
    simpa only [actualWeights,Occurrences.Shape.Weights.position,rawToPosition,Equiv.symm_apply_apply,
      rawRepresentative,walkKind,FanLink.IndexedFanData.weight, ← Nat.card_eq_fintype_card] using hh

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI

end
end

section

@[expose] public section


namespace OAI

noncomputable section
open scoped BigOperators

namespace HyperbolicObstruction.ConeSkeleton.RelDisk
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → Alphabet n)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{0} (target n w d ell hell word c hc f))

variable (select : P.Face → Bool)

def selectedDart (x : P.Dart) : Prop := select (P.faceClass x) = true
def rawDart (x : P.Dart) : Prop := isLetter n w ((target n w d ell hell word c hc f).label (P.index x)) = true
lemma rawDart_pair (x : P.Dart) : rawDart n w d ell hell word c hc f P (P.pairing.edge x) ↔ rawDart n w d ell hell word c hc f P x := by
  unfold rawDart
  have h : (target n w d ell hell word c hc f).label (P.index (P.pairing.edge x)) = rev n w ((target n w d ell hell word c hc f).label (P.index x)) := P.paired x
  rw [h]
  rfl

abbrev ActualContact := P.pairing.Contact (selectedDart n w d ell hell word c hc f P select) (rawDart n w d ell hell word c hc f P)
abbrev ActualRawSide := PictureMap.SelectedSide (selectedDart n w d ell hell word c hc f P select) (rawDart n w d ell hell word c hc f P)
abbrev ActualRawBoundary := P.pairing.BoundarySide (selectedDart n w d ell hell word c hc f P select) (rawDart n w d ell hell word c hc f P)

/-- Only genuine disk-interior cells belong to a fragment. -/
def InteriorSelection : Prop := ∀ F : P.Face, select F = true → ∃ k, P.faceKind F = .inl k

variable (hsel : InteriorSelection n w d ell hell word c hc f P select)

include hsel in
lemma selected_interior {x : P.Dart} (hx : selectedDart n w d ell hell word c hc f P select x) :
    ∃ s, P.index x = .inl s := by
  obtain ⟨k,hk⟩ := hsel (P.faceClass x) hx
  change (target n w d ell hell word c hc f).kind (P.index x) = .inl k at hk
  cases hi : P.index x with
  | inl s => exact ⟨s,rfl⟩
  | inr s => rw [hi] at hk; cases hk

def selectedStep (x : P.Dart) (hx : selectedDart n w d ell hell word c hc f P select x) :
    WalkStep n w d := (selected_interior n w d ell hell word c hc f P select hsel hx).choose
lemma selectedStep_index (x : P.Dart) (hx : selectedDart n w d ell hell word c hc f P select x) :
    P.index x = .inl (selectedStep n w d ell hell word c hc f P select hsel x hx) :=
  (selected_interior n w d ell hell word c hc f P select hsel hx).choose_spec

def selectedPosition (x : P.Dart) (hx : selectedDart n w d ell hell word c hc f P select x) :
    RawPosition n w d := rawPosition n w d (selectedStep n w d ell hell word c hc f P select hsel x hx)
lemma selectedPosition_eq (x : P.Dart) (hx : selectedDart n w d ell hell word c hc f P select x) :
    stepPosition n w d ell hell word c hc f (P.index x) =
      some (selectedPosition n w d ell hell word c hc f P select hsel x hx) := by
  rw [selectedStep_index n w d ell hell word c hc f P select hsel x hx]
  rfl

lemma selectedPosition_value (x : P.Dart) (hx : selectedDart n w d ell hell word c hc f P select x)
    (hr : rawDart n w d ell hell word c hc f P x) :
    ((target n w d ell hell word c hc f).label (P.index x)).1 =
      .inl ((occurrenceValues n w d (rawToPosition n w d
        (selectedPosition n w d ell hell word c hc f P select hsel x hx))).1) := by
  have hi := selectedStep_index n w d ell hell word c hc f P select hsel x hx
  change isLetter n w ((target n w d ell hell word c hc f).label (P.index x)) = true at hr
  rw [hi] at hr ⊢
  exact raw_label_value n w d _ hr

def contactLeft (e : ActualContact n w d ell hell word c hc f P select) :=
  rawToPosition n w d (selectedPosition n w d ell hell word c hc f P select hsel e.val e.property.2.1)
def contactRight (e : ActualContact n w d ell hell word c hc f P select) :=
  rawToPosition n w d (selectedPosition n w d ell hell word c hc f P select hsel
    (P.pairing.edge e.val) e.property.2.2.1)

lemma actual_contact_ne (hred : P.FullyReduced) (e : ActualContact n w d ell hell word c hc f P select) :
    contactLeft n w d ell hell word c hc f P select hsel e ≠
      contactRight n w d ell hell word c hc f P select hsel e := by
  intro h
  have hp := (rawToPosition_injective n w d) h
  have hl := selectedPosition_eq n w d ell hell word c hc f P select hsel e.val e.property.2.1
  have hr := selectedPosition_eq n w d ell hell word c hc f P select hsel
    (P.pairing.edge e.val) e.property.2.2.1
  rw [← hp] at hr
  exact contact_position_different n w d ell hell word c hc f P hred e.property.1 hl hr

lemma actual_contact_value (e : ActualContact n w d ell hell word c hc f P select) :
    (occurrenceValues n w d (contactLeft n w d ell hell word c hc f P select hsel e)).1 =
      (occurrenceValues n w d (contactRight n w d ell hell word c hc f P select hsel e)).1 := by
  have hl := selectedPosition_value n w d ell hell word c hc f P select hsel
    e.val e.property.2.1 e.property.1
  have hr := selectedPosition_value n w d ell hell word c hc f P select hsel
    (P.pairing.edge e.val) e.property.2.2.1
    ((rawDart_pair n w d ell hell word c hc f P e.val).mpr e.property.1)
  have he := congrArg Prod.fst (P.paired e.val)
  exact (Sum.inl.inj (hr.symm.trans (he.trans hl))).symm

variable (hs : P.Simple) (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
  (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w))

lemma actual_contact_capacity (hb : P.NoBigon) (p : (occurrenceShape n w).Pos (Fintype.card (Six n d))) :
    (Finset.univ.filter (fun e : ActualContact n w d ell hell word c hc f P select =>
      contactLeft n w d ell hell word c hc f P select hsel e = p ∨
      contactRight n w d ell hell word c hc f P select hsel e = p)).card ≤
      (actualWeights n w d ell hell word c hc f P select hs hm hred hrad).position p := by
  obtain ⟨r,rfl⟩ := rawToPosition_surjective n w d p
  have heq (e : ActualContact n w d ell hell word c hc f P select) :
      (contactLeft n w d ell hell word c hc f P select hsel e = rawToPosition n w d r ∨
      contactRight n w d ell hell word c hc f P select hsel e = rawToPosition n w d r) ↔
      (stepPosition n w d ell hell word c hc f (P.index e.val) = some r ∨
      stepPosition n w d ell hell word c hc f (P.index (P.pairing.edge e.val)) = some r) := by
    rw [selectedPosition_eq n w d ell hell word c hc f P select hsel e.val e.property.2.1,
      selectedPosition_eq n w d ell hell word c hc f P select hsel (P.pairing.edge e.val) e.property.2.2.1]
    simp only [contactLeft,contactRight,(rawToPosition_injective n w d).eq_iff,Option.some.injEq]
  simp_rw [heq]
  rw [← Fintype.card_subtype]
  have hh := P.pairing.contact_capacity (selectedDart n w d ell hell word c hc f P select)
    (rawDart n w d ell hell word c hc f P) (rawDart_pair n w d ell hell word c hc f P)
    (fun x => stepPosition n w d ell hell word c hc f (P.index x)) (some r)
  have hcard : Fintype.card (PictureMap.PositionSide (selectedDart n w d ell hell word c hc f P select)
      (rawDart n w d ell hell word c hc f P)
      (fun x => stepPosition n w d ell hell word c hc f (P.index x)) (some r)) =
      Fintype.card (RawPositionSide n w d ell hell word c hc f P select r) := by
    apply Fintype.card_congr
    exact { toFun := fun x => ⟨x.val.val,x.val.property.2,x.val.property.1,x.property⟩
            invFun := fun x => ⟨⟨x.val,x.property.2.1,x.property.1⟩,x.property.2.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
  simp only [← Nat.card_eq_fintype_card] at hcard hh
  rw [hcard] at hh
  have hp := actual_position_capacity n w d ell hell word c hc f P select hs hm hred hrad hb r
  simp only [← Nat.card_eq_fintype_card] at hp
  simpa only [← Nat.card_eq_fintype_card] using hh.trans hp

include hsel in
/-- The contact-counting estimate for the literal normalized mixed picture.
Only the stochastic rank event and layer-size bounds remain here; no side
capacity, radial accounting, or label-incidence premise is assumed. -/
theorem actual_contact_bound {M : ℕ} {α β δ : ℝ}
    (hgood : Occurrences.GoodUpTo M α β δ (Sum.elim w d)) (hb : P.NoBigon)
    (ht : ∀ j, Fintype.card ((actualWeights n w d ell hell word c hc f P select hs hm hred hrad).TopAt j) ≤ M)
    (hf : ∀ j, Fintype.card ((actualWeights n w d ell hell word c hc f P select hs hm hred hrad).FanAt j) ≤ M)
    (hq : ∀ j, Fintype.card ((actualWeights n w d ell hell word c hc f P select hs hm hred hrad).SquareAt j) ≤ M)
    (hv : ∀ j, Fintype.card ((actualWeights n w d ell hell word c hc f P select hs hm hred hrad).SixAt j) ≤ M) :
    let W := actualWeights n w d ell hell word c hc f P select hs hm hred hrad
    (Fintype.card (ActualContact n w d ell hell word c hc f P select) : ℝ) ≤
      ((3-β)-7*(2-α)) * (∑ a, (W.top a : ℝ)) + (2-α) * (∑ b, (W.fan b : ℝ)) +
      (2-δ) * (∑ q, (W.square q : ℝ)) + (3-δ) * (∑ q, (W.six q : ℝ)) := by
  let W := actualWeights n w d ell hell word c hc f P select hs hm hred hrad
  let K := Finset.univ.sup W.top + Finset.univ.sup W.fan + Finset.univ.sup W.square + Finset.univ.sup W.six
  have htK (a) : W.top a ≤ K := by
    have h := Finset.le_sup (f := W.top) (Finset.mem_univ a)
    dsimp [K]; omega
  have hfK (b) : W.fan b ≤ K := by
    have h := Finset.le_sup (f := W.fan) (Finset.mem_univ b)
    dsimp [K]; omega
  have hqK (q) : W.square q ≤ K := by
    have h := Finset.le_sup (f := W.square) (Finset.mem_univ q)
    dsimp [K]; omega
  have hvK (q) : W.six q ≤ K := by
    have h := Finset.le_sup (f := W.six) (Finset.mem_univ q)
    dsimp [K]; omega
  exact W.contact_bound_local hgood ht hf hq hv (occurrenceValues n w d)
    (occurrence_row_injective n w d) (occurrence_present n w d) htK hfK hqK hvK
    (contactLeft n w d ell hell word c hc f P select hsel) (contactRight n w d ell hell word c hc f P select hsel)
    (actual_contact_ne n w d ell hell word c hc f P select hsel hred) (actual_contact_value n w d ell hell word c hc f P select hsel)
    (by
      intro p
      convert actual_contact_capacity n w d ell hell word c hc f P select hsel hs hm hred hrad hb p using 1
      exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _))

lemma actual_boundary_contacts_eq :
    Fintype.card (ActualRawBoundary n w d ell hell word c hc f P select) +
      2 * Fintype.card (ActualContact n w d ell hell word c hc f P select) =
    Fintype.card (ActualRawSide n w d ell hell word c hc f P select) :=
  P.pairing.boundary_contacts_eq (selectedDart n w d ell hell word c hc f P select) (rawDart n w d ell hell word c hc f P)
    (rawDart_pair n w d ell hell word c hc f P)

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI

end
end

section

@[expose] public section


namespace OAI

noncomputable section
open scoped BigOperators

namespace HyperbolicObstruction.ConeSkeleton.RelDisk
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → Alphabet n)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{0} (target n w d ell hell word c hc f))

variable (select : P.Face → Bool)

lemma count_faces_in {K : Type*} [Fintype K] (g : K → WalkKind n w d) (hg : Function.Injective g) :
    (∑ k, Fintype.card (KindFace n w d ell hell word c hc f P select (g k))) =
      Fintype.card {F : P.Face // select F = true ∧ ∃ k, P.faceKind F = .inl (g k)} := by
  rw [← Fintype.card_sigma]
  let v : (Σ k, KindFace n w d ell hell word c hc f P select (g k)) →
      {F : P.Face // select F = true ∧ ∃ k, P.faceKind F = .inl (g k)} :=
    fun p => ⟨p.2.val,p.2.property.1,p.1,p.2.property.2⟩
  apply Fintype.card_congr (Equiv.ofBijective v ?_)
  constructor
  · rintro ⟨k,F⟩ ⟨l,G⟩ h
    have hFG : F.val = G.val := congrArg Subtype.val h
    have hkl : k = l := hg (Sum.inl.inj (F.property.2.symm.trans ((congrArg P.faceKind hFG).trans G.property.2)))
    subst l
    have hh : F = G := Subtype.ext hFG
    subst G
    rfl
  · rintro ⟨F,hF,k,hk⟩
    exact ⟨⟨k,F,hF,hk⟩,rfl⟩

abbrev SelectedFace := {F : P.Face // select F = true}
noncomputable instance : Fintype (SelectedFace n w d ell hell word c hc f P select) := Fintype.ofFinite _

def actualTopCount : ℕ := Fintype.card (SelectedTopFace n w d ell hell word c hc f P select)
def actualTriangleCount : ℕ := Fintype.card (SelectedTriangleFace n w d ell hell word c hc f P select)
def actualSquareCount : ℕ := ∑ q : Square n w, Fintype.card (KindFace n w d ell hell word c hc f P select (.inr (.inr (.inl q))))
def actualSixCount : ℕ := ∑ q : Six n d, Fintype.card (KindFace n w d ell hell word c hc f P select (.inr (.inr (.inr q))))
def actualArea : ℕ := Fintype.card (SelectedFace n w d ell hell word c hc f P select)

lemma sum_top_count : (∑ a : Top n w, Fintype.card (KindFace n w d ell hell word c hc f P select (.inl a))) =
    actualTopCount n w d ell hell word c hc f P select := by
  simpa only [actualTopCount,← Nat.card_eq_fintype_card] using
    count_faces_in n w d ell hell word c hc f P select Sum.inl Sum.inl_injective
lemma sum_triangle_count : (∑ g : FanTriangle n w, Fintype.card (KindFace n w d ell hell word c hc f P select (.inr (.inl g)))) =
    actualTriangleCount n w d ell hell word c hc f P select := by
  simpa only [actualTriangleCount,Function.comp_apply,← Nat.card_eq_fintype_card] using
    count_faces_in n w d ell hell word c hc f P select (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective)

lemma actual_area_eq (hsel : InteriorSelection n w d ell hell word c hc f P select) : actualArea n w d ell hell word c hc f P select = actualTopCount n w d ell hell word c hc f P select +
    actualTriangleCount n w d ell hell word c hc f P select + actualSquareCount n w d ell hell word c hc f P select +
    actualSixCount n w d ell hell word c hc f P select := by
  have hh := count_faces_in n w d ell hell word c hc f P select id Function.injective_id
  have he : Fintype.card {F : P.Face // select F = true ∧ ∃ k, P.faceKind F = .inl (id k)} =
      actualArea n w d ell hell word c hc f P select := by
    apply Fintype.card_congr
    exact { toFun := fun F => ⟨F.val,F.property.1⟩
            invFun := fun F => ⟨F.val,F.property,(hsel F.val F.property).choose,(hsel F.val F.property).choose_spec⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
  rw [he] at hh
  simp only [id_eq,Fintype.sum_sum_type] at hh
  rw [sum_top_count n w d ell hell word c hc f P select,sum_triangle_count n w d ell hell word c hc f P select] at hh
  unfold actualSquareCount actualSixCount
  omega

variable (hs : P.Simple) (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
  (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w))

lemma actual_weights_top : (∑ a, (actualWeights n w d ell hell word c hc f P select hs hm hred hrad).top a) =
    actualTopCount n w d ell hell word c hc f P select := by
  change (∑ a, Fintype.card (KindFace n w d ell hell word c hc f P select (.inl ((enumTop n w).symm a)))) = _
  exact (Equiv.sum_comp (enumTop n w).symm (fun a => Fintype.card (KindFace n w d ell hell word c hc f P select (.inl a)))).trans
    (sum_top_count n w d ell hell word c hc f P select)
lemma actual_weights_square : (∑ q, (actualWeights n w d ell hell word c hc f P select hs hm hred hrad).square q) =
    actualSquareCount n w d ell hell word c hc f P select := by
  exact Equiv.sum_comp (enumSquare n w).symm (fun q => Fintype.card (KindFace n w d ell hell word c hc f P select (.inr (.inr (.inl q)))))
lemma actual_weights_six : (∑ q, (actualWeights n w d ell hell word c hc f P select hs hm hred hrad).six q) =
    actualSixCount n w d ell hell word c hc f P select := by
  exact Equiv.sum_comp (enumSix n d).symm (fun q => Fintype.card (KindFace n w d ell hell word c hc f P select (.inr (.inr (.inr q)))))
lemma actual_weights_fan : (∑ b, (actualWeights n w d ell hell word c hc f P select hs hm hred hrad).fan b) =
    ∑ b : Fan n w, (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).weight := by
  exact Equiv.sum_comp (enumFan n w).symm (fun b => (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).weight)

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI

end
end

section

@[expose] public section


namespace OAI

noncomputable section
open scoped BigOperators

namespace HyperbolicObstruction.ConeSkeleton.RelDisk
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → Alphabet n)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{0} (target n w d ell hell word c hc f))

variable (select : P.Face → Bool)
variable (hs : P.Simple) (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
  (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w))

lemma actual_top_layer (j : ℕ) :
    Fintype.card ((actualWeights n w d ell hell word c hc f P select hs hm hred hrad).TopAt j) ≤
      actualTopCount n w d ell hell word c hc f P select := by
  rw [← actual_weights_top n w d ell hell word c hc f P select hs hm hred hrad]
  exact card_layer_le_support _ _ j (fun _ h => h)
lemma actual_square_layer (j : ℕ) :
    Fintype.card ((actualWeights n w d ell hell word c hc f P select hs hm hred hrad).SquareAt j) ≤
      actualSquareCount n w d ell hell word c hc f P select := by
  rw [← actual_weights_square n w d ell hell word c hc f P select hs hm hred hrad]
  exact card_layer_le_support _ _ j (fun _ h => h)
lemma actual_six_layer (j : ℕ) :
    Fintype.card ((actualWeights n w d ell hell word c hc f P select hs hm hred hrad).SixAt j) ≤
      actualSixCount n w d ell hell word c hc f P select := by
  rw [← actual_weights_six n w d ell hell word c hc f P select hs hm hred hrad]
  exact card_layer_le_support _ _ j (fun _ h => h)

lemma actual_fan_layer (hb : P.NoBigon) (j : ℕ) :
    Fintype.card ((actualWeights n w d ell hell word c hc f P select hs hm hred hrad).FanAt j) ≤
      7 * actualTopCount n w d ell hell word c hc f P select + actualTriangleCount n w d ell hell word c hc f P select := by
  let D := fun b => indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad
  have hh := card_layer_le_support (fun b => (actualWeights n w d ell hell word c hc f P select hs hm hred hrad).fan b)
    (fun b => Fintype.card (SelectedTop n w d ell hell word c hc f P select ((enumFan n w).symm b)) +
      (D ((enumFan n w).symm b)).triangles) j
        (fun fan hactive => (D ((enumFan n w).symm fan)).activation_bound hactive)
  have he := Equiv.sum_comp (enumFan n w).symm (fun b =>
    Fintype.card (SelectedTop n w d ell hell word c hc f P select b) + (D b).triangles)
  rw [he,Finset.sum_add_distrib] at hh
  have hslot : (∑ b : Fan n w, Fintype.card (SelectedTop n w d ell hell word c hc f P select b)) =
      7 * actualTopCount n w d ell hell word c hc f P select := by
    have h0 := fragment_slots_eq n w d ell hell word c hc f P select
    simp only [actualTopCount,← Nat.card_eq_fintype_card] at h0 ⊢
    convert h0 using 1
    all_goals (congr 1; ext face; simp)
  rw [hslot] at hh
  have ht : actualTriangleCount n w d ell hell word c hc f P select = ∑ b, (D b).triangles := by
    have h0 := selectedTriangles_eq n w d ell hell word c hc f P select hs hm hred hrad hb
    simp only [actualTriangleCount,← Nat.card_eq_fintype_card] at h0 ⊢
    convert h0 using 1
    all_goals (congr 1; ext face; simp)
  rw [← ht] at hh
  exact hh

lemma actual_layer_bounds (hsel : InteriorSelection n w d ell hell word c hc f P select) {M : ℕ} (hb : P.NoBigon) (hM : 8 * actualArea n w d ell hell word c hc f P select ≤ M) (j : ℕ) :
    let W := actualWeights n w d ell hell word c hc f P select hs hm hred hrad
    Fintype.card (W.TopAt j) ≤ M ∧ Fintype.card (W.FanAt j) ≤ M ∧
      Fintype.card (W.SquareAt j) ≤ M ∧ Fintype.card (W.SixAt j) ≤ M := by
  have ht := actual_top_layer n w d ell hell word c hc f P select hs hm hred hrad j
  have hf := actual_fan_layer n w d ell hell word c hc f P select hs hm hred hrad hb j
  have hq := actual_square_layer n w d ell hell word c hc f P select hs hm hred hrad j
  have hv := actual_six_layer n w d ell hell word c hc f P select hs hm hred hrad j
  rw [actual_area_eq n w d ell hell word c hc f P select hsel] at hM
  dsimp only
  omega

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI

end
end

section

@[expose] public section


namespace OAI

noncomputable section
open scoped BigOperators

namespace HyperbolicObstruction.ConeSkeleton.RelDisk
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → Alphabet n)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{0} (target n w d ell hell word c hc f))

variable (select : P.Face → Bool)

lemma top_exceptional_incoming {x : P.Dart} {a : Top n w} {e : MacroGraph.graph.Dart}
    (hx : P.index x = .inl (.inl (a,e)))
    (ha : isApex n w (start n w ((target n w d ell hell word c hc f).label (P.index x))) = true)
    (hl : dartPart n w ((target n w d ell hell word c hc f).label (P.index (P.pairing.vertex⁻¹ x))) = false) :
    P.index (P.pairing.face⁻¹ x) = .inl (.inl (a,exceptionalMacro.symm)) := by
  obtain ⟨k,hk⟩ := exterior_same_top n w d ell hell (letterDart n w ∘ word) (letterWordClosed n w ell word) c hc f P hx
    (sameCycle_inv.mp (SameCycle.rfl.apply_right))
  have hei : (target n w d ell hell word c hc f).label (P.index (P.pairing.vertex⁻¹ x)) =
      rev n w ((target n w d ell hell word c hc f).label (P.index (P.pairing.face⁻¹ x))) := by
    rw [vertex_inverse]
    exact P.paired _
  have hax : isApex n w (start n w ((target n w d ell hell word c hc f).label (P.index (P.pairing.vertex⁻¹ x)))) = true :=
    (walk_apex_previous n w d ell hell word c hc f P x).trans ha
  rw [hei,hk] at hl hax
  have hlab : macroStep n w a k.symm.adj = rev n w (macroStep n w a k.adj) :=
    macroStep_reverse n w a k.adj
  have he : k.symm = exceptionalMacro := macro_exceptional_port n w a k.symm
    (by rw [hlab]; exact hax)
    (by rw [hlab]; exact hl)
  have hh : k = exceptionalMacro.symm := congrArg SimpleGraph.Dart.symm he
  rw [hk,hh]

variable (hs : P.Simple) (hb : P.NoBigon)
  (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
  (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w))

abbrev AllPaymentIndex := Σ b : Fan n w,
  (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).PaymentIndex

abbrev paymentCorner (p : AllPaymentIndex n w d ell hell word c hc f P select hs hm hred hrad) := p.2.val.1.2.val
abbrev paymentBool (p : AllPaymentIndex n w d ell hell word c hc f P select hs hm hred hrad) := p.2.val.2

def paymentRawDart (p : AllPaymentIndex n w d ell hell word c hc f P select hs hm hred hrad) : P.Dart :=
  if paymentBool n w d ell hell word c hc f P select hs hm hred hrad p then
    P.pairing.face (paymentCorner n w d ell hell word c hc f P select hs hm hred hrad p)
  else P.pairing.face⁻¹ (P.pairing.face⁻¹ (paymentCorner n w d ell hell word c hc f P select hs hm hred hrad p))

include hb in
lemma payment_raw_index (p : AllPaymentIndex n w d ell hell word c hc f P select hs hm hred hrad) :
    ∃ a, P.index (paymentRawDart n w d ell hell word c hc f P select hs hm hred hrad p) =
      .inl (.inl (a,if paymentBool n w d ell hell word c hc f P select hs hm hred hrad p then looseMacro else looseMacro.symm)) := by
  obtain ⟨F,hF⟩ := p.2.property.1
  obtain ⟨e,he⟩ := mark_top_index n w d ell hell word c hc f P select p.1 p.2.val.1.1 p.2.val.1.2 F hF
  let a := selectedOccurrence n w d ell hell word c hc f P select p.1 F
  refine ⟨a,?_⟩
  have ha := instance_apex n w d ell hell word c hc f P select p.1 p.2.val.1.1 p.2.val.1.2
  have hl := p.2.property.2
  cases ho : paymentBool n w d ell hell word c hc f P select hs hm hred hrad p
  · have hl' : dartPart n w ((target n w d ell hell word c hc f).label (P.index (P.pairing.vertex⁻¹ p.2.val.1.2.val))) = false := by
      simpa only [indexedFanData,ho,Bool.false_eq_true,↓reduceIte,P.linkNext_val] using hl
    have hx := top_exceptional_incoming n w d ell hell word c hc f P he ha hl'
    simpa only [paymentRawDart,ho,Bool.false_eq_true,↓reduceIte] using
      exceptional_previous n w d ell hell word c hc f P hs hb hx
  · have hl' : dartPart n w (macroStep n w a e.adj) = false := by
      simpa only [indexedFanData,ho,↓reduceIte,he,target,exteriorWalkTarget,WalkCellTarget.withExterior,Sum.elim_inl,walkTarget,walkLabel] using hl
    have hh : e = exceptionalMacro := macro_exceptional_port n w a e
      (by simpa only [he,target,exteriorWalkTarget,WalkCellTarget.withExterior,Sum.elim_inl,walkTarget,walkLabel] using ha) hl'
    have hx : P.index p.2.val.1.2.val = .inl (.inl (a,exceptionalMacro)) := by rw [he,hh]
    simpa only [paymentRawDart,ho,↓reduceIte] using
      exceptional_next n w d ell hell word c hc f P hs hb hx

lemma payment_selected (p : AllPaymentIndex n w d ell hell word c hc f P select hs hm hred hrad) :
    select (P.faceClass (paymentRawDart n w d ell hell word c hc f P select hs hm hred hrad p)) = true := by
  obtain ⟨F,hF⟩ := p.2.property.1
  have hf := mark_top_face n w d ell hell word c hc f P select p.1 p.2.val.1.1 p.2.val.1.2 F hF
  have hx : select (P.faceClass p.2.val.1.2.val) = true := by rw [← hf]; exact F.property.1
  unfold paymentRawDart
  split_ifs <;> simpa only [P.faceClass_apply,P.faceClass_previous] using hx

lemma payment_param_injective : Function.Injective (fun p : AllPaymentIndex n w d ell hell word c hc f P select hs hm hred hrad =>
    (paymentCorner n w d ell hell word c hc f P select hs hm hred hrad p,paymentBool n w d ell hell word c hc f P select hs hm hred hrad p)) := by
  rintro ⟨b,⟨⟨⟨z,x⟩,o⟩,hp⟩⟩ ⟨a,⟨⟨⟨y,k⟩,q⟩,hq⟩⟩ hh
  obtain ⟨hx,ho⟩ := Prod.mk.inj hh
  have hv := apexCorner_injective n w d ell hell word c hc f P select (a₁ := ⟨b,z,x⟩) (a₂ := ⟨a,y,k⟩) hx
  have hb : b = a := congrArg Sigma.fst hv
  subst a
  have hz : z = y := congrArg Sigma.fst (eq_of_heq (Sigma.mk.inj_iff.mp hv).2)
  subst y
  have hk : x = k := Subtype.ext hx
  subst k
  change o = q at ho
  subst q
  rfl

include hb in
lemma paymentRawDart_injective : Function.Injective
    (paymentRawDart n w d ell hell word c hc f P select hs hm hred hrad) := by
  intro p q he
  apply payment_param_injective n w d ell hell word c hc f P select hs hm hred hrad
  have ho : paymentBool n w d ell hell word c hc f P select hs hm hred hrad p =
      paymentBool n w d ell hell word c hc f P select hs hm hred hrad q := by
    obtain ⟨a,ha⟩ := payment_raw_index n w d ell hell word c hc f P select hs hb hm hred hrad p
    obtain ⟨b,hb⟩ := payment_raw_index n w d ell hell word c hc f P select hs hb hm hred hrad q
    have hh := congrArg P.index he
    rw [ha,hb] at hh
    have hh' := congrArg (fun t : Top n w × MacroGraph.graph.Dart => t.2.fst) (Sum.inl.inj (Sum.inl.inj hh))
    cases hp : paymentBool n w d ell hell word c hc f P select hs hm hred hrad p <;>
      cases hq : paymentBool n w d ell hell word c hc f P select hs hm hred hrad q <;>
      simp only [hp,hq,Bool.false_eq_true,↓reduceIte] at hh' ⊢
    all_goals cases hh'
  refine Prod.ext ?_ ho
  unfold paymentRawDart at he
  rw [ho] at he
  split_ifs at he
  · exact P.pairing.face.injective he
  · exact (P.pairing.face⁻¹).injective ((P.pairing.face⁻¹).injective he)

lemma allPaymentIndex_card :
    Fintype.card (AllPaymentIndex n w d ell hell word c hc f P select hs hm hred hrad) =
      ∑ b : Fan n w, (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).payments := by
  rw [← Nat.card_eq_fintype_card]
  exact FanLink.IndexedFanData.family_natPaymentIndex_card
    (fun b => indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad)

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI

end
end

section

@[expose] public section


namespace OAI

noncomputable section
open scoped BigOperators

namespace HyperbolicObstruction.ConeSkeleton.RelDisk
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → Alphabet n)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{0} (target n w d ell hell word c hc f))

variable (select : P.Face → Bool)
variable (hs : P.Simple) (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
  (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w))

abbrev DecorationSideIndex := Σ k : Square n w ⊕ Six n d,
  KindFace n w d ell hell word c hc f P select (.inr (.inr k)) × Fin ((frozenBoundary n w d).size (.inr k))

def decorationRawDart (p : DecorationSideIndex n w d ell hell word c hc f P select) : P.Dart :=
  frozenFaceDart n w d ell hell word c hc f P select hm (.inr p.1) p.2.1 p.2.2

lemma decorationRawDart_injective : Function.Injective
    (decorationRawDart n w d ell hell word c hc f P select hm) := by
  rintro ⟨k,F,j⟩ ⟨k',F',j'⟩ hh
  obtain ⟨o,ho⟩ := frozenFaceDart_index n w d ell hell word c hc f P select hm (.inr k) F j
  obtain ⟨o',ho'⟩ := frozenFaceDart_index n w d ell hell word c hc f P select hm (.inr k') F' j'
  have he := congrArg P.index hh
  change P.index (frozenFaceDart n w d ell hell word c hc f P select hm (.inr k) F j) =
    P.index (frozenFaceDart n w d ell hell word c hc f P select hm (.inr k') F' j') at he
  rw [ho,ho'] at he
  have hk : k = k' := Sum.inr.inj (congrArg Sigma.fst (Sum.inr.inj (Sum.inl.inj he)))
  subst k'
  exact Sigma.ext rfl (heq_of_eq (frozenFaceDart_injective n w d ell hell word c hc f P select hm (.inr k) hh))

lemma decorationRawDart_raw (p : DecorationSideIndex n w d ell hell word c hc f P select) :
    rawDart n w d ell hell word c hc f P (decorationRawDart n w d ell hell word c hc f P select hm p) := by
  obtain ⟨o,ho⟩ := frozenFaceDart_index n w d ell hell word c hc f P select hm (.inr p.1) p.2.1 p.2.2
  unfold rawDart decorationRawDart
  rw [ho]
  rcases p with ⟨k,F,j⟩
  rcases k with k | k
  · change Fin 4 at j
    fin_cases j <;> cases o <;> rfl
  · cases o <;> rfl

abbrev RawAccountIndex := AllPaymentIndex n w d ell hell word c hc f P select hs hm hred hrad ⊕
  (AllTriangleIndex n w d ell hell word c hc f P select hs hm hred hrad ⊕
    DecorationSideIndex n w d ell hell word c hc f P select)

def accountDart : RawAccountIndex n w d ell hell word c hc f P select hs hm hred hrad → P.Dart :=
  Sum.elim (paymentRawDart n w d ell hell word c hc f P select hs hm hred hrad)
    (Sum.elim (triangleRawDart n w d ell hell word c hc f P select hs hm hred hrad)
      (decorationRawDart n w d ell hell word c hc f P select hm))

lemma accountDart_injective (hb : P.NoBigon) : Function.Injective
    (accountDart n w d ell hell word c hc f P select hs hm hred hrad) := by
  intro p q hh
  have hi := congrArg P.index hh
  rcases p with p | (p | p) <;> rcases q with q | (q | q)
  all_goals dsimp only [accountDart,Sum.elim,decorationRawDart] at hh hi
  · exact congrArg Sum.inl (paymentRawDart_injective n w d ell hell word c hc f P select hs hb hm hred hrad hh)
  · obtain ⟨a,ha⟩ := payment_raw_index n w d ell hell word c hc f P select hs hb hm hred hrad p
    obtain ⟨g,o,hg⟩ := triangle_raw_index n w d ell hell word c hc f P select hs hm hred hrad q
    change P.index (paymentRawDart _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p) = _ at hi
    rw [ha,hg] at hi; cases hi
  · obtain ⟨a,ha⟩ := payment_raw_index n w d ell hell word c hc f P select hs hb hm hred hrad p
    obtain ⟨o,hg⟩ := frozenFaceDart_index n w d ell hell word c hc f P select hm (.inr q.1) q.2.1 q.2.2
    change P.index (paymentRawDart _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p) = _ at hi
    rw [ha,hg] at hi; cases hi
  · obtain ⟨a,ha⟩ := payment_raw_index n w d ell hell word c hc f P select hs hb hm hred hrad q
    obtain ⟨g,o,hg⟩ := triangle_raw_index n w d ell hell word c hc f P select hs hm hred hrad p
    change P.index (triangleRawDart _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p) = _ at hi
    rw [ha,hg] at hi; cases hi
  · exact congrArg (Sum.inr ∘ Sum.inl) (triangleRawDart_injective n w d ell hell word c hc f P select hs hm hred hrad hh)
  · obtain ⟨g,o,hg⟩ := triangle_raw_index n w d ell hell word c hc f P select hs hm hred hrad p
    obtain ⟨o',hk⟩ := frozenFaceDart_index n w d ell hell word c hc f P select hm (.inr q.1) q.2.1 q.2.2
    change P.index (triangleRawDart _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p) = _ at hi
    rw [hg,hk] at hi
    have he := congrArg Sigma.fst (Sum.inr.inj (Sum.inl.inj hi))
    cases he
  · obtain ⟨a,ha⟩ := payment_raw_index n w d ell hell word c hc f P select hs hb hm hred hrad q
    obtain ⟨o,hg⟩ := frozenFaceDart_index n w d ell hell word c hc f P select hm (.inr p.1) p.2.1 p.2.2
    change P.index (frozenFaceDart _ _ _ _ _ _ _ _ _ _ _ _ _ p.2.1 p.2.2) = _ at hi
    rw [ha,hg] at hi; cases hi
  · obtain ⟨g,o,hg⟩ := triangle_raw_index n w d ell hell word c hc f P select hs hm hred hrad q
    obtain ⟨o',hk⟩ := frozenFaceDart_index n w d ell hell word c hc f P select hm (.inr p.1) p.2.1 p.2.2
    change P.index (frozenFaceDart _ _ _ _ _ _ _ _ _ _ _ _ _ p.2.1 p.2.2) = _ at hi
    rw [hg,hk] at hi
    have he := congrArg Sigma.fst (Sum.inr.inj (Sum.inl.inj hi))
    cases he
  · exact congrArg (Sum.inr ∘ Sum.inr) (decorationRawDart_injective n w d ell hell word c hc f P select hm hh)

lemma accountDart_selected (p : RawAccountIndex n w d ell hell word c hc f P select hs hm hred hrad) :
    selectedDart n w d ell hell word c hc f P select (accountDart n w d ell hell word c hc f P select hs hm hred hrad p) := by
  rcases p with p | (p | p)
  · exact payment_selected n w d ell hell word c hc f P select hs hm hred hrad p
  · change select (P.faceClass (P.pairing.face _)) = true
    rw [P.faceClass_apply]
    exact triangle_selected n w d ell hell word c hc f P select hs hm hred hrad p
  · exact frozenFaceDart_selected n w d ell hell word c hc f P select hm (.inr p.1) p.2.1 p.2.2

lemma accountDart_raw (hb : P.NoBigon)
    (p : RawAccountIndex n w d ell hell word c hc f P select hs hm hred hrad) :
    rawDart n w d ell hell word c hc f P (accountDart n w d ell hell word c hc f P select hs hm hred hrad p) := by
  rcases p with p | (p | p)
  · obtain ⟨a,ha⟩ := payment_raw_index n w d ell hell word c hc f P select hs hb hm hred hrad p
    change isLetter n w ((target n w d ell hell word c hc f).label (P.index (paymentRawDart _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p))) = true
    rw [ha]
    cases ho : paymentBool n w d ell hell word c hc f P select hs hm hred hrad p <;> rfl
  · obtain ⟨g,o,hg⟩ := triangle_raw_index n w d ell hell word c hc f P select hs hm hred hrad p
    change isLetter n w ((target n w d ell hell word c hc f).label (P.index (triangleRawDart _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p))) = true
    rw [hg]
    cases o <;> rfl
  · exact decorationRawDart_raw n w d ell hell word c hc f P select hm p

lemma actual_raw_account_le (hb : P.NoBigon) :
    Fintype.card (RawAccountIndex n w d ell hell word c hc f P select hs hm hred hrad) ≤
      Fintype.card (ActualRawSide n w d ell hell word c hc f P select) := by
  let g : RawAccountIndex n w d ell hell word c hc f P select hs hm hred hrad → ActualRawSide n w d ell hell word c hc f P select :=
    fun p => ⟨accountDart n w d ell hell word c hc f P select hs hm hred hrad p,
      accountDart_raw n w d ell hell word c hc f P select hs hm hred hrad hb p,
      accountDart_selected n w d ell hell word c hc f P select hs hm hred hrad p⟩
  exact Fintype.card_le_of_injective g (fun _ _ hh =>
    accountDart_injective n w d ell hell word c hc f P select hs hm hred hrad hb (congrArg Subtype.val hh))

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI

end
end

section

@[expose] public section


namespace OAI

noncomputable section
open scoped BigOperators

namespace HyperbolicObstruction.ConeSkeleton.RelDisk
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → Alphabet n)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{0} (target n w d ell hell word c hc f))

variable (select : P.Face → Bool)
variable (hs : P.Simple) (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
  (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w))

lemma decorationSideIndex_card :
    Fintype.card (DecorationSideIndex n w d ell hell word c hc f P select) =
      4 * actualSquareCount n w d ell hell word c hc f P select + 6 * actualSixCount n w d ell hell word c hc f P select := by
  rw [Fintype.card_sigma,Fintype.sum_sum_type]
  simp only [Fintype.card_prod,Fintype.card_fin]
  change (∑ q : Square n w, Fintype.card (KindFace n w d ell hell word c hc f P select (.inr (.inr (.inl q)))) * 4) +
    (∑ q : Six n d, Fintype.card (KindFace n w d ell hell word c hc f P select (.inr (.inr (.inr q)))) * 6) = _
  rw [← Finset.sum_mul,← Finset.sum_mul]
  change actualSquareCount n w d ell hell word c hc f P select * 4 + actualSixCount n w d ell hell word c hc f P select * 6 = _
  omega

lemma actual_raw_lower (hb : P.NoBigon) :
    (∑ b : Fan n w, (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).payments) +
      actualTriangleCount n w d ell hell word c hc f P select + 4 * actualSquareCount n w d ell hell word c hc f P select +
      6 * actualSixCount n w d ell hell word c hc f P select ≤ Fintype.card (ActualRawSide n w d ell hell word c hc f P select) := by
  have hh := actual_raw_account_le n w d ell hell word c hc f P select hs hm hred hrad hb
  change Fintype.card (AllPaymentIndex n w d ell hell word c hc f P select hs hm hred hrad ⊕
    (AllTriangleIndex n w d ell hell word c hc f P select hs hm hred hrad ⊕ DecorationSideIndex n w d ell hell word c hc f P select)) ≤ _ at hh
  rw [Fintype.card_sum,Fintype.card_sum] at hh
  have hp : Fintype.card (AllPaymentIndex n w d ell hell word c hc f P select hs hm hred hrad) =
      ∑ b : Fan n w, (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).payments := by
    have h0 := allPaymentIndex_card n w d ell hell word c hc f P select hs hm hred hrad
    simp only [← Nat.card_eq_fintype_card] at h0 ⊢
    convert h0 using 1
    all_goals (congr 1; ext index; simp)
  have ht : Fintype.card (AllTriangleIndex n w d ell hell word c hc f P select hs hm hred hrad) =
      actualTriangleCount n w d ell hell word c hc f P select := by
    have h0 := (allTriangleIndex_card n w d ell hell word c hc f P select hs hm hred hrad).trans
      (selectedTriangles_eq n w d ell hell word c hc f P select hs hm hred hrad hb).symm
    simpa only [actualTriangleCount,← Nat.card_eq_fintype_card] using h0
  rw [hp,ht,decorationSideIndex_card n w d ell hell word c hc f P select] at hh
  omega

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI

end
end

section

@[expose] public section


namespace OAI

noncomputable section
open scoped BigOperators

namespace HyperbolicObstruction.ConeSkeleton.RelDisk
open IncidenceTemplate.Occurrences.Shape
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → Alphabet n)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{0} (target n w d ell hell word c hc f))

variable (select : P.Face → Bool)
variable (hsel : InteriorSelection n w d ell hell word c hc f P select)
variable (hs : P.Simple) (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
  (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w))

def actualFanWeight := ∑ b : Fan n w, (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).weight
def actualPayments := ∑ b : Fan n w, (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).payments
def actualPartialCount := ∑ b : Fan n w, (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).partialCount
def actualBoundary := Fintype.card (ActualRawBoundary n w d ell hell word c hc f P select) +
  Fintype.card (RadialBoundarySide n w d ell hell word c hc f P select)

include hsel in
lemma actual_contacts_le {M : ℕ} {α β δ : ℝ}
    (hgood : Occurrences.GoodUpTo M α β δ (Sum.elim w d)) (hb : P.NoBigon)
    (hM : 8 * actualArea n w d ell hell word c hc f P select ≤ M) :
    (Fintype.card (ActualContact n w d ell hell word c hc f P select) : ℝ) ≤
      ((3-β)-7*(2-α)) * actualTopCount n w d ell hell word c hc f P select +
      (2-α) * actualFanWeight n w d ell hell word c hc f P select hs hm hred hrad +
      (2-δ) * actualSquareCount n w d ell hell word c hc f P select +
      (3-δ) * actualSixCount n w d ell hell word c hc f P select := by
  have hl := actual_layer_bounds n w d ell hell word c hc f P select hs hm hred hrad hsel hb hM
  have hh := actual_contact_bound n w d ell hell word c hc f P select hsel hs hm hred hrad hgood hb
    (fun j => (hl j).1) (fun j => (hl j).2.1) (fun j => (hl j).2.2.1) (fun j => (hl j).2.2.2)
  dsimp only at hh
  have ht : (∑ a, ((actualWeights n w d ell hell word c hc f P select hs hm hred hrad).top a : ℝ)) =
      actualTopCount n w d ell hell word c hc f P select := by
    exact_mod_cast actual_weights_top n w d ell hell word c hc f P select hs hm hred hrad
  have hf : (∑ b, ((actualWeights n w d ell hell word c hc f P select hs hm hred hrad).fan b : ℝ)) =
      actualFanWeight n w d ell hell word c hc f P select hs hm hred hrad := by
    exact_mod_cast actual_weights_fan n w d ell hell word c hc f P select hs hm hred hrad
  have hq : (∑ q, ((actualWeights n w d ell hell word c hc f P select hs hm hred hrad).square q : ℝ)) =
      actualSquareCount n w d ell hell word c hc f P select := by
    exact_mod_cast actual_weights_square n w d ell hell word c hc f P select hs hm hred hrad
  have hv : (∑ q, ((actualWeights n w d ell hell word c hc f P select hs hm hred hrad).six q : ℝ)) =
      actualSixCount n w d ell hell word c hc f P select := by
    exact_mod_cast actual_weights_six n w d ell hell word c hc f P select hs hm hred hrad
  rwa [ht,hf,hq,hv] at hh

include hs hm hred hrad hsel in
/-- The full fragment estimate for the literal normalized mixed
picture, for any selected interior faces, with boundary contacts to the protected exterior counted. All counts, weights, normal fan links,
indexed coincidences and size bounds are produced, not assumed. -/
theorem actual_fragment_bound {M : ℕ} {α β δ : ℝ} (ha : 0 ≤ α)
    (hgood : Occurrences.GoodUpTo M α β δ (Sum.elim w d)) (hb : P.NoBigon)
    (hM : 8 * actualArea n w d ell hell word c hc f P select ≤ M) :
    defectConstant α β δ * actualArea n w d ell hell word c hc f P select ≤
      actualBoundary n w d ell hell word c hc f P select := by
  have hI := actual_contacts_le n w d ell hell word c hc f P select hsel hs hm hred hrad hgood hb hM
  have hA := actual_nominal_apex n w d ell hell word c hc f P select hs hm hred hrad hb
  have hQ := actual_triangles_le n w d ell hell word c hc f P select hs hm hred hrad
  have hJ := actual_partial_le n w d ell hell word c hc f P select hs hm hred hrad
  have hR := actual_raw_lower n w d ell hell word c hc f P select hs hm hred hrad hb
  have hC := actual_boundary_contacts_eq n w d ell hell word c hc f P select
  rw [← hC] at hR
  have hT := selectedTriangles_eq n w d ell hell word c hc f P select hs hm hred hrad hb
  have hu : @Finset.univ (Fan n w) (Subtype.fintype _) =
      @Finset.univ (Fan n w) inferInstance := by ext x; simp
  try simp only [hu] at hA hQ hJ hT
  have hA' : 3*(actualTopCount n w d ell hell word c hc f P select : ℝ) +
      2*((actualFanWeight n w d ell hell word c hc f P select hs hm hred hrad : ℝ)-7*actualTopCount n w d ell hell word c hc f P select) ≤
      ((actualTriangleCount n w d ell hell word c hc f P select : ℝ)+actualPayments n w d ell hell word c hc f P select hs hm hred hrad)/2 +
      2*actualPartialCount n w d ell hell word c hc f P select hs hm hred hrad := by
    have ht' : (∑ b : Fan n w, ((indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).triangles : ℝ)) =
        actualTriangleCount n w d ell hell word c hc f P select := by
      have ht0 : (∑ b : Fan n w, (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).triangles) =
          actualTriangleCount n w d ell hell word c hc f P select := by
        simpa only [actualTriangleCount,← Nat.card_eq_fintype_card] using hT.symm
      exact_mod_cast ht0
    simpa only [actualTopCount,actualFanWeight,actualPayments,actualPartialCount,Nat.cast_sum,ht',← Nat.card_eq_fintype_card] using hA
  have hQ' : actualTriangleCount n w d ell hell word c hc f P select ≤
      5 * actualFanWeight n w d ell hell word c hc f P select hs hm hred hrad := by
    change Fintype.card (SelectedTriangleFace n w d ell hell word c hc f P select) ≤ _
    rw [hT]
    simpa only [actualFanWeight] using hQ
  change 2 * actualPartialCount n w d ell hell word c hc f P select hs hm hred hrad ≤ _ at hJ
  rw [actual_area_eq n w d ell hell word c hc f P select hsel]
  exact fragment_numeric_bound ha _ _ _ _ _ _ _ _ _ _ hI hA' hQ' hJ hR

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI

end
end

section

@[expose] public section


namespace OAI

noncomputable section
open scoped BigOperators

namespace HyperbolicObstruction.ConeSkeleton.RelDisk

section
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → Alphabet n)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{0} (target n w d ell hell word c hc f))

lemma actual_boundary_card (select : P.Face → Bool) :
    actualBoundary n w d ell hell word c hc f P select =
      Fintype.card {x : P.Dart // select (P.faceClass x) = true ∧
        select (P.faceClass (P.pairing.edge x)) ≠ true} := by
  rw [actualBoundary,← Fintype.card_sum]
  let g : ActualRawBoundary n w d ell hell word c hc f P select ⊕ RadialBoundarySide n w d ell hell word c hc f P select →
      {x : P.Dart // select (P.faceClass x) = true ∧ select (P.faceClass (P.pairing.edge x)) ≠ true} :=
    Sum.elim (fun x => ⟨x.val,x.property.2⟩) (fun x => ⟨x.val,x.property.2⟩)
  apply Fintype.card_congr (Equiv.ofBijective g ?_)
  constructor
  · intro x y h
    have he := congrArg Subtype.val h
    rcases x with x | x <;> rcases y with y | y
    · exact congrArg Sum.inl (Subtype.ext he)
    · have hx := x.property.1
      have hy := y.property.1
      change x.val = y.val at he
      dsimp only [rawDart] at hx
      dsimp only [walkRadial] at hy
      rw [he,hy] at hx
      cases hx
    · have hx := x.property.1
      have hy := y.property.1
      change x.val = y.val at he
      dsimp only [rawDart] at hy
      dsimp only [walkRadial] at hx
      rw [he,hy] at hx
      cases hx
    · exact congrArg Sum.inr (Subtype.ext he)
  · rintro ⟨x,hx,he⟩
    cases hr : isLetter n w ((target n w d ell hell word c hc f).label (P.index x)) with
    | false => exact ⟨.inr ⟨x,hr,hx,he⟩,rfl⟩
    | true => exact ⟨.inl ⟨x,hr,hx,he⟩,rfl⟩

end

open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
open scoped BigOperators
open Occurrences.Shape
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → Alphabet n)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{0} (target n w d ell hell word c hc f))

/-- Literal interior cells: the exterior cell kind is not selected. -/
def Interior (F : P.Face) : Prop := ∃ k, P.faceKind F = .inl k
abbrev InteriorFace := {F : P.Face // Interior n w d ell hell word c hc f P F}
instance : Fintype (InteriorFace n w d ell hell word c hc f P) := Fintype.ofFinite _

lemma interior_iff (x : P.Dart) : Interior n w d ell hell word c hc f P (P.faceClass x) ↔
    ¬ (walkTarget n w d c hc f).isExterior ell hell (letterDart n w ∘ word)
      (letterWordClosed n w ell word) (P.index x) := by
  change (∃ k, (target n w d ell hell word c hc f).kind (P.index x) = .inl k) ↔ _
  cases hi : P.index x with
  | inl s =>
    change (∃ k, (Sum.inl (walkKind n w d s) : WalkKind n w d ⊕ Unit) = .inl k) ↔ ¬ False
    exact ⟨fun _ => not_false,fun _ => ⟨_,rfl⟩⟩
  | inr s =>
    change (∃ k, (Sum.inr () : WalkKind n w d ⊕ Unit) = .inl k) ↔ ¬ True
    simp only [Sum.inr_ne_inl,exists_false,not_true]

variable {I : Type*} (part : P.Face → I)
def partSelect (i : I) (F : P.Face) : Bool :=
  decide (Interior n w d ell hell word c hc f P F ∧ part F = i)

lemma part_interior (i : I) : InteriorSelection n w d ell hell word c hc f P
    (partSelect n w d ell hell word c hc f P part i) := by
  intro F hF
  exact (of_decide_eq_true hF).1

lemma part_area (i : I) : actualArea n w d ell hell word c hc f P
    (partSelect n w d ell hell word c hc f P part i) =
    Fintype.card {F : InteriorFace n w d ell hell word c hc f P // part F.val = i} := by
  apply Fintype.card_congr
  exact {
    toFun := fun F => ⟨⟨F.val,(of_decide_eq_true F.property).1⟩,(of_decide_eq_true F.property).2⟩
    invFun := fun F => ⟨F.val.val,decide_eq_true ⟨F.val.property,F.property⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

lemma part_boundary (i : I) : actualBoundary n w d ell hell word c hc f P
    (partSelect n w d ell hell word c hc f P part i) =
    Fintype.card (RelativePartBoundary P.pairing
      (Interior n w d ell hell word c hc f P ∘ P.faceClass) (part ∘ P.faceClass) i) := by
  rw [actual_boundary_card]
  apply Fintype.card_congr (Equiv.subtypeEquivRight _)
  intro x
  simp only [partSelect,ne_eq,decide_eq_true_eq,Function.comp_apply]
  tauto

variable [Fintype I]

lemma sum_part_area : (∑ i, actualArea n w d ell hell word c hc f P
    (partSelect n w d ell hell word c hc f P part i)) =
    Fintype.card (InteriorFace n w d ell hell word c hc f P) := by
  simp only [part_area]
  exact sum_part_sizes (fun F : InteriorFace n w d ell hell word c hc f P => part F.val)

lemma sum_part_boundary : (∑ i, actualBoundary n w d ell hell word c hc f P
    (partSelect n w d ell hell word c hc f P part i)) =
    Fintype.card (OutsideContact P.pairing (Interior n w d ell hell word c hc f P ∘ P.faceClass)) +
      2 * Fintype.card (RelativeCutContact P.pairing
        (Interior n w d ell hell word c hc f P ∘ P.faceClass) (part ∘ P.faceClass)) := by
  simp only [part_boundary]
  exact sum_relative_part_boundary P.pairing _ _

/-- The genuine relative summation identity applied to all small fragments.
This does NOT assume that a low-cut partition exists. -/
theorem actual_partition_bound {M : ℕ} {α β δ : ℝ} (ha : 0 ≤ α)
    (hgood : Occurrences.GoodUpTo M α β δ (Sum.elim w d))
    (hs : P.Simple) (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
    (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w)) (hb : P.NoBigon)
    (hM : ∀ i, 8 * Fintype.card {F : InteriorFace n w d ell hell word c hc f P // part F.val = i} ≤ M) :
    defectConstant α β δ * Fintype.card (InteriorFace n w d ell hell word c hc f P) ≤
      (Fintype.card (OutsideContact P.pairing (Interior n w d ell hell word c hc f P ∘ P.faceClass)) : ℝ) +
      2 * Fintype.card (RelativeCutContact P.pairing
        (Interior n w d ell hell word c hc f P ∘ P.faceClass) (part ∘ P.faceClass)) := by
  have hi (i : I) := actual_fragment_bound n w d ell hell word c hc f P
    (partSelect n w d ell hell word c hc f P part i)
    (part_interior n w d ell hell word c hc f P part i) hs hm hred hrad ha hgood hb
    (by rw [part_area]; exact hM i)
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun i _ => hi i)
  rw [← Finset.mul_sum,← Nat.cast_sum,← Nat.cast_sum,sum_part_area,sum_part_boundary] at h
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using h

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI

end
end

section

@[expose] public section


namespace OAI

noncomputable section

namespace HyperbolicObstruction.ConeSkeleton.RelDisk
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → Alphabet n)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{0} (target n w d ell hell word c hc f))
variable (xs : List P.Dart) (hx : IsBoundary P.pairing.face xs)
  (hw : xs.map ((target n w d ell hell word c hc f).label ∘ P.index) =
    List.ofFn (letterDart n w ∘ word))
  (ht : ∀ x, (walkTarget n w d c hc f).isExterior ell hell (letterDart n w ∘ word)
    (letterWordClosed n w ell word) (P.index x) ↔ x ∈ xs)

include hw in
lemma exterior_length : xs.length = ell := by
  simpa only [List.length_map,List.length_ofFn] using congrArg List.length hw

include ht in
lemma interior_mem (x : P.Dart) : Interior n w d ell hell word c hc f P (P.faceClass x) ↔ x ∉ xs := by
  rw [interior_iff,ht]

include hx hw ht in
lemma exterior_face_unique : ∃! F : P.Face, ¬ Interior n w d ell hell word c hc f P F := by
  have hl := exterior_length n w d ell hell word c hc f P xs hw
  have hn : xs ≠ [] := by intro he; simp [he] at hl; omega
  obtain ⟨x,hxm⟩ := List.exists_mem_of_ne_nil xs hn
  refine ⟨P.faceClass x,?_,?_⟩
  · change ¬ Interior n w d ell hell word c hc f P (P.faceClass x)
    exact fun hi => (interior_mem n w d ell hell word c hc f P xs ht x).mp hi hxm
  · intro F hF
    have hF' : ¬ Interior n w d ell hell word c hc f P (P.faceClass F.out) := by
      rwa [P.faceClass_out]
    rw [interior_mem n w d ell hell word c hc f P xs ht] at hF'
    have hFm := Classical.not_not.mp hF'
    rw [← P.faceClass_out F,P.faceClass_eq]
    exact hx.sameCycle hFm hxm

include hx hw ht in
/-- Exactly one face is exterior, even with free outside-to-outside folds. -/
lemma interior_card : (Fintype.card (InteriorFace n w d ell hell word c hc f P) : ℤ) =
    cycles P.pairing.face - 1 := by
  obtain ⟨F,hF,huniq⟩ := exterior_face_unique n w d ell hell word c hc f P xs hx hw ht
  have he : Fintype.card {G : P.Face // ¬ Interior n w d ell hell word c hc f P G} = 1 := by
    have : Unique {G : P.Face // ¬ Interior n w d ell hell word c hc f P G} := {
      default := ⟨F,hF⟩
      uniq := fun G => Subtype.ext (huniq G.val G.property) }
    exact Fintype.card_unique
  have hsum := Fintype.card_subtype_compl (Interior n w d ell hell word c hc f P)
  rw [he] at hsum
  rw [cycles_eq_card_classes]
  change (Fintype.card (InteriorFace n w d ell hell word c hc f P) : ℤ) = (Nat.card P.Face : ℤ) - 1
  rw [Nat.card_eq_fintype_card]
  have hle := Fintype.card_subtype_le (Interior n w d ell hell word c hc f P)
  simp only [← Nat.card_eq_fintype_card] at hsum hle
  have hh : Fintype.card (InteriorFace n w d ell hell word c hc f P) + 1 = Fintype.card P.Face := by
    simp only [← Nat.card_eq_fintype_card]
    change Nat.card {G : P.Face // Interior n w d ell hell word c hc f P G} + 1 = Nat.card P.Face
    omega
  have hh' : (Fintype.card (InteriorFace n w d ell hell word c hc f P) : ℤ) + 1 = Fintype.card P.Face := by exact_mod_cast hh
  omega

include hw ht in
lemma outside_contacts_le :
    Fintype.card (OutsideContact P.pairing (Interior n w d ell hell word c hc f P ∘ P.faceClass)) ≤ ell := by
  exact (outside_contacts_le_length P.pairing _ xs (interior_mem n w d ell hell word c hc f P xs ht)).trans_eq
    (exterior_length n w d ell hell word c hc f P xs hw)

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI

end
end

section

@[expose] public section


namespace OAI

noncomputable section

namespace HyperbolicObstruction.ConeSkeleton.RelDisk
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm WordPictures
open scoped BigOperators
open Occurrences.Shape
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → Alphabet n)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{0} (target n w d ell hell word c hc f))
variable (xs : List P.Dart) (hx : IsBoundary P.pairing.face xs)
  (hw : xs.map ((target n w d ell hell word c hc f).label ∘ P.index) =
    List.ofFn (letterDart n w ∘ word))
  (ht : ∀ x, (walkTarget n w d c hc f).isExterior ell hell (letterDart n w ∘ word)
    (letterWordClosed n w ell word) (P.index x) ↔ x ∈ xs)
variable {I : Type*} [Fintype I] (part : P.Face → I)

include hw ht in
/-- The protected exterior contributes at most the literal outside word length.
The cut term is the number of unordered genuine interior contacts, not darts. -/
theorem partition_face_bound {M : ℕ} {α β δ : ℝ} (ha : 0 ≤ α)
    (hgood : Occurrences.GoodUpTo M α β δ (Sum.elim w d))
    (hs : P.Simple) (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
    (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w)) (hb : P.NoBigon)
    (hM : ∀ i, 8 * Fintype.card {F : InteriorFace n w d ell hell word c hc f P // part F.val = i} ≤ M) :
    defectConstant α β δ * Fintype.card (InteriorFace n w d ell hell word c hc f P) ≤
      (ell : ℝ) + 2 * Fintype.card (RelativeCutContact P.pairing
        (Interior n w d ell hell word c hc f P ∘ P.faceClass) (part ∘ P.faceClass)) := by
  have hp := actual_partition_bound n w d ell hell word c hc f P part ha hgood hs hm hred hrad hb hM
  have he : (Fintype.card (OutsideContact P.pairing
      (Interior n w d ell hell word c hc f P ∘ P.faceClass)) : ℝ) ≤ ell := by
    exact_mod_cast outside_contacts_le n w d ell hell word c hc f P xs hw ht
  linarith

include hx hw ht in
/-- Actual relator filling with its exact fragment-cut cost. This is valid for
every small partition, without assuming that a low-cut separator exists. -/
theorem partition_filling_bound {M : ℕ} {α β δ : ℝ} (ha : 0 ≤ α)
    (hk : 0 ≤ defectConstant α β δ)
    (hgood : Occurrences.GoodUpTo M α β δ (Sum.elim w d))
    (hs : P.Simple) (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
    (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w)) (hb : P.NoBigon)
    (hM : ∀ i, 8 * Fintype.card {F : InteriorFace n w d ell hell word c hc f P // part F.val = i} ≤ M) :
    ∃ a, Homotopy (SimpleWordRelator n w d) (List.ofFn word) [] a ∧
      defectConstant α β δ * a ≤ 30 * ((ell : ℝ) +
        2 * Fintype.card (RelativeCutContact P.pairing
          (Interior n w d ell hell word c hc f P ∘ P.faceClass) (part ∘ P.faceClass))) := by
  obtain ⟨a,hfill,ha'⟩ := normal_disk_area n w d ell hell (letterDart n w ∘ word)
    (letterWordClosed n w ell word) c hc f P hm hs hb xs hx hw ht
  have he : (List.ofFn (letterDart n w ∘ word)).flatMap (collapse n w) = List.ofFn word := by
    rw [← List.map_ofFn]
    exact collapse_letter_word n w (List.ofFn word)
  rw [he] at hfill
  refine ⟨a,hfill,?_⟩
  rw [← interior_card n w d ell hell word c hc f P xs hx hw ht] at ha'
  have haR : (a : ℝ) ≤ 30 * Fintype.card (InteriorFace n w d ell hell word c hc f P) := by
    exact_mod_cast ha'
  have hp := partition_face_bound n w d ell hell word c hc f P xs hw ht part ha hgood hs hm hred hrad hb hM
  calc
    defectConstant α β δ * a ≤ defectConstant α β δ *
      (30 * Fintype.card (InteriorFace n w d ell hell word c hc f P)) := mul_le_mul_of_nonneg_left haR hk
    _ = 30 * (defectConstant α β δ * Fintype.card (InteriorFace n w d ell hell word c hc f P)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by norm_num)

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI

end
end

section

@[expose] public section


namespace OAI

/-! The actual triangular pi2 obstruction has a literal contracting prism
when the three oriented edge corrections have the prescribed coboundary. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.BasedTriangleContraction
open TriangleSquare HSpacePathObstruction
variable {X : Type*} [TopologicalSpace X] (b : X)
local notation "e" => Path.refl b
variable (f : C(Triangle,X))
  (hb : ∀ s, f (quotient (s,0)) = b)
  (hl : ∀ s, f (quotient (0,s)) = b)
  (hr : ∀ s, f (quotient (1,s)) = b)

include hr in
lemma top_const (s : I) : f (quotient (s,1)) = b := by
  rw [quotient_one,←quotient_one (1 : I)]
  exact hr 1

def theta : FundamentalGroup (Path b b) e :=
  BasedSquareContraction.faceObstruction b (p:=e) (q:=e) (r:=e) (s:=e) (f.comp quotient) hb hl hr (top_const b f hr)
    (Path.refl e) (Path.refl e) (Path.refl e) (Path.refl e)

variable (u01 u02 u12 : Path (Path.refl b) (Path.refl b))
  (hu : loopClass u02 * theta b f hb hl hr = loopClass u01 * loopClass u12)






end HyperbolicObstruction.BasedTriangleContraction
end

end OAI

end
end

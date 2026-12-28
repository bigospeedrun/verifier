module

public import Mathlib
public import Submission.M40
public import Submission.M58
public import Submission.M79
public import Submission.M80
public import Submission.M82
set_option autoImplicit true
set_option maxHeartbeats 800000


-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/ConeCellTarget.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/ConeFanGroup.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/ConeDecorationGroup.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/ConeWalkTarget.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/ConeFrozenTarget.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/ConeMappedWalk.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/ConeFullNormal.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/ConeFanCorner.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/WalkFanCorner.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/WalkFanIncoming.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/MacroRadialIndex.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/WalkConeLink.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/WalkFragment.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/WalkInstanceAt.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/FragmentSlots.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/WalkTopTurns.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/WalkRawPosition.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/ActualOccurrenceShape.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/ActualPosition.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/WalkFacePosition.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/WalkFanCapacity.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/WalkMultiplicity.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/FrozenSideExists.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/ActualLabel.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/MacroExceptional.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/FrozenFaceSide.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/ConeCellWalk.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/ConeExteriorWalk.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/ConeDiskNormal.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/FaceChainSelection.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/IndexedPictureClosed.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

section

@[expose] public section


namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

abbrev TopPolygon := Top n w × ConeWalks.Circuit MacroGraph.graph
abbrev Square := Σ τ : TwoPath,
  {r : rowSupport (.inr (.inr τ)) → Alphabet n // w ⟨.inr (.inr τ),r⟩ = true}
abbrev Six := {r : Fin 6 → Alphabet n // d r = true}

/-- Only actual positions index rows; this extension is a device for reading
an oriented word and cannot introduce duplicate row occurrences. -/
def extendRow (r : Row) (l : rowSupport r → Alphabet n) : Field → Alphabet n :=
  fun f => if h : f ∈ rowSupport r then l ⟨f,h⟩ else (0,true)

lemma row_extend (r : Row) (l : rowSupport r → Alphabet n) :
    TableModel.row rowSupport (extendRow n r l) r = ⟨r,l⟩ := by
  change (⟨r, fun f => extendRow n r l f.val⟩ : TableModel.Entry (A := Alphabet n) rowSupport) = ⟨r,l⟩
  congr 1
  funext f
  simp [extendRow,f.property]

def squareSide (s : Square n w) : Fin 4 → Dart n w :=
  let l := extendRow n (.inr (.inr s.1)) s.2.val
  ![letterDart n w (stepLetter n l (MasterGraph.first s.1)),
    letterDart n w (stepLetter n l (MasterGraph.second s.1)),
    letterDart n w (l (.inr (s.1,0))),letterDart n w (l (.inr (s.1,1)))]

lemma squareSide_start (s : Square n w) (i : Fin 4) :
    start n w (squareSide n w s i) = .inl () := by
  fin_cases i <;> exact start_letter n w _

lemma squareSide_end (s : Square n w) (i : Fin 4) :
    start n w (rev n w (squareSide n w s i)) = .inl () := by
  fin_cases i <;> exact start_letter n w (inverseLetter n _)

def topSide (a : TopPolygon n w) (i : Fin a.2.2.val.length) : Dart n w :=
  macroStep n w a.1 ((MacroGraph.ofCycle a.2.2.val a.2.2.property).adjacent i)

lemma topSide_closed (a : TopPolygon n w) (i : Fin a.2.2.val.length) :
    start n w (topSide n w a (finRotate _ i)) = start n w (rev n w (topSide n w a i)) := by
  rw [topSide,macroStep_start,topSide,macroStep_end]
  rfl

/-- The three actual kinds of faces AFTER radial top triangles have been
assembled and the closed macro walks split into simple cycles. Such assembly
and its genus preservation are separate obligations, not fields here. -/
abbrev Cell := FanTriangle n w ⊕ (TopPolygon n w ⊕ (Square n w ⊕ Six n d))

def size : Cell n w d → ℕ
  | .inl _ => 3
  | .inr (.inl a) => a.2.2.val.length
  | .inr (.inr (.inl _)) => 4
  | .inr (.inr (.inr _)) => 6

def side : (c : Cell n w d) → Fin (size n w d c) → Dart n w
  | .inl f => fanSide n w f
  | .inr (.inl a) => topSide n w a
  | .inr (.inr (.inl s)) => squareSide n w s
  | .inr (.inr (.inr s)) => fun i => letterDart n w (s.val i)

lemma size_positive (c : Cell n w d) : 0 < size n w d c := by
  rcases c with f | (a | (s | s))
  · change 0 < 3; decide
  · exact lt_of_lt_of_le (by decide : 0 < 3) a.2.2.property.three_le_length
  · change 0 < 4; decide
  · change 0 < 6; decide


lemma side_closed (c : Cell n w d) (i : Fin (size n w d c)) :
    start n w (side n w d c (finRotate _ i)) = start n w (rev n w (side n w d c i)) := by
  rcases c with f | (a | (s | s))
  · exact fanSide_closed n w f i
  · exact topSide_closed n w a i
  · exact (squareSide_start n w s _).trans (squareSide_end n w s i).symm
  · exact (start_letter n w _).trans (start_letter n w (inverseLetter n _)).symm

def boundary : PictureSwitch.PolygonTarget.Boundary (Cell n w d) (Dart n w) (Vertex n w) where
  size := size n w d
  positive := size_positive n w d
  label := side n w d
  start := start n w
  rev := rev n w
  inv := rev_rev n w
  closed := side_closed n w d

/-- Fully specified indexed oriented boundaries for actual included rows.
This is a concrete instantiation of normal-picture cancellation, not an
abstract diagram carrying the desired fan bound or isoperimetry. -/
def target {A : Type*} [AddCommGroup A] (weight : Cell n w d → A) :=
  (boundary n w d).target weight (isApex n w) (radial n w)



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

namespace HyperbolicObstruction
namespace MasterGraph
open IncidenceTemplate
variable {H : Type*} [_root_.Group H]

lemma Path.eval_potential (U : Vertex → H) (l : Field → H)
    {a b : Vertex} (p : Path a b)
    (h : ∀ f ∈ p.fields, U (source f) * l f = U (target f)) :
    U a * p.eval l id = U b := by
  induction p with
  | nil => simp [Path.eval]
  | @cons a b c s p ih =>
    have hs := h s.field List.mem_cons_self
    have ht : U a * s.value l id = U b := by
      cases hh : s.forward
      · obtain ⟨ha,hb⟩ := s.endpoints_neg hh
        rw [ha,hb] at hs
        simpa only [Step.value,hh,Bool.false_eq_true,ite_false,id_eq] using
          (eq_mul_inv_iff_mul_eq.mpr hs).symm
      · obtain ⟨ha,hb⟩ := s.endpoints_pos hh
        rw [ha,hb] at hs
        simpa only [Step.value,hh,ite_true,id_eq] using hs
    rw [Path.eval,← mul_assoc,ht]
    exact ih (fun f hf => h f (List.mem_cons_of_mem _ hf))

lemma Path.eval_comp {n : ℕ} (l : Field → LetterPresentation.Alphabet n)
    (r : LetterPresentation.Alphabet n → H) {a b : Vertex} (p : Path a b) :
    p.eval (r ∘ l) id = p.eval l r := by
  induction p with
  | nil => rfl
  | cons s p ih => simp only [Path.eval,Step.value,Function.comp_apply,id_eq,ih]

end MasterGraph
namespace ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {H : Type*} [_root_.Group H] (c : Dart n w → H)
  (hc : ∀ e, c (rev n w e) = (c e)⁻¹)
  (hcell : ∀ a : Cell n w d, (List.ofFn (fun i => c (side n w d a i))).prod = 1)

def radialValue (b : Fan n w) (v : FanVertex b.val.1) : H := c (.inr ⟨b,v⟩,true)

include hc hcell in
lemma fanTriangle_relation (f : FanTriangle n w) :
    radialValue n w c f.1 (fanLeft n w f) * c (letterDart n w (fanLetter n w f)) =
      radialValue n w c f.1 (fanRight n w f) := by
  have he := hcell (.inl f)
  change c (.inr ⟨f.1,fanLeft n w f⟩,true) *
    (c (letterDart n w (fanLetter n w f)) *
      (c (.inr ⟨f.1,fanRight n w f⟩,false) * 1)) = 1 at he
  have hr := hc (.inr ⟨f.1,fanRight n w f⟩,true)
  change c (.inr ⟨f.1,fanRight n w f⟩,false) = _ at hr
  rw [hr,mul_one,← mul_assoc] at he
  exact mul_inv_eq_one.mp he

def fanPotential (b : Fan n w) : MasterGraph.Vertex → H
  | .inl v => if hv : IsFanVertex b.val.1 v then radialValue n w c b ⟨v,hv⟩ else 1
  | .inr _ => 1

include hc hcell in
lemma fanPotential_edge (b : Fan n w) (e : IncidenceTemplate.Edge) (he : e ∈ fan b.val.1) :
    fanPotential n w c b (MasterGraph.source (.inl e)) *
      c (letterDart n w (b.val.2 ⟨.inl e,by simpa [rowSupport] using he⟩)) =
    fanPotential n w c b (MasterGraph.target (.inl e)) := by
  have hf := fanTriangle_relation n w d c hc hcell ⟨b,⟨e,he⟩⟩
  simpa only [fanPotential,MasterGraph.source,MasterGraph.target,
    dif_pos (edge_fan_vertices e b.val.1 he).1,
    dif_pos (edge_fan_vertices e b.val.1 he).2,
    fanLetter,fanLeft,fanRight] using hf

include hc hcell in
lemma fan_relator_value (l : Field → Alphabet n) (i : Fin 7)
    (present : w (TableModel.row rowSupport l (.inl i)) = true)
    (v : MasterGraph.Vertex) (p : MasterGraph.Path v v)
    (fields : p.fields.toFinset ⊆ rowSupport (.inl i)) :
    p.eval l (c ∘ letterDart n w) = 1 := by
  let b : Fan n w := ⟨⟨i,fun f => l f.val⟩,present⟩
  have hp : fanPotential n w c b v * p.eval ((c ∘ letterDart n w) ∘ l) id =
      fanPotential n w c b v := by
    apply p.eval_potential
    intro f hf
    have hh : f ∈ (fan i).map Function.Embedding.inl := fields (List.mem_toFinset.mpr hf)
    obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp hh
    exact fanPotential_edge n w d c hc hcell b e he
  rw [MasterGraph.Path.eval_comp] at hp
  exact mul_left_cancel (hp.trans (mul_one _).symm)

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

namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {H : Type*} [_root_.Group H] (c : Dart n w → H)
  (hc : ∀ e, c (rev n w e) = (c e)⁻¹)
  (hcell : ∀ a : Cell n w d, (List.ofFn (fun i => c (side n w d a i))).prod = 1)

include hc in
lemma stepLetter_value {a b : MasterGraph.Vertex} (s : MasterGraph.Step a b)
    (l : Field → Alphabet n) :
    c (letterDart n w (stepLetter n l s)) = s.value l (c ∘ letterDart n w) := by
  have hr : ∀ a, c (letterDart n w (inverseLetter n a)) = (c (letterDart n w a))⁻¹ :=
    fun a => hc (letterDart n w a)
  cases h : s.forward <;> simp only [stepLetter,MasterGraph.Step.value,h,
    Bool.false_eq_true,ite_false,ite_true,hr,Function.comp_apply]

include hc hcell in
lemma square_relator_value (l : Field → Alphabet n) (τ : TwoPath)
    (present : w (TableModel.row rowSupport l (.inr (.inr τ))) = true) :
    MasterGraph.squareWord l (c ∘ letterDart n w) τ = 1 := by
  let s : Square n w := ⟨τ,⟨fun f => l f.val,present⟩⟩
  let l' := extendRow n (.inr (.inr τ)) s.2.val
  have hf := hcell (.inr (.inr (.inl s)))
  change c (letterDart n w (stepLetter n l' (MasterGraph.first τ))) *
    (c (letterDart n w (stepLetter n l' (MasterGraph.second τ))) *
      (c (letterDart n w (l' (.inr (τ,0)))) *
        (c (letterDart n w (l' (.inr (τ,1)))) * 1))) = 1 at hf
  rw [stepLetter_value n w c hc,stepLetter_value n w c hc,mul_one] at hf
  have hl : ∀ f ∈ squareSupport τ, l' f = l f := by
    intro f hf
    simp only [l',extendRow,show f ∈ rowSupport (.inr (.inr τ)) from hf,dif_pos,s]
  have h1 := hl (MasterGraph.first τ).field (by simp [MasterGraph.first_field,squareSupport])
  have h2 := hl (MasterGraph.second τ).field (by simp [MasterGraph.second_field,squareSupport])
  have h3 := hl (.inr (τ,0)) (by simp [squareSupport])
  have h4 := hl (.inr (τ,1)) (by simp [squareSupport])
  simp only [MasterGraph.Step.value,Function.comp_apply,h1,h2,h3,h4] at hf
  simpa only [MasterGraph.squareWord,MasterGraph.Step.value,Function.comp_apply,mul_assoc] using hf

include hcell in
lemma six_relator_value (x : Fin 6 → Alphabet n) (present : d x = true) :
    (List.ofFn ((c ∘ letterDart n w) ∘ x)).prod = 1 := by
  exact hcell (.inr (.inr (.inr ⟨x,present⟩)))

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
open IncidenceTemplate CoreGeometry LetterPresentation
open PictureSwitch
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

/-- Actual non-top cells; these faces must not be split during macro surgery. -/
abbrev FrozenCell := FanTriangle n w ⊕ (Square n w ⊕ Six n d)

def frozenCell : FrozenCell n w d → Cell n w d
  | .inl f => .inl f
  | .inr e => .inr (.inr e)

def frozenBoundary : PolygonTarget.Boundary (FrozenCell n w d) (Dart n w) (Vertex n w) where
  size c := size n w d (frozenCell n w d c)
  positive cell := size_positive n w d (frozenCell n w d cell)
  label c := side n w d (frozenCell n w d c)
  start := start n w
  rev := rev n w
  inv := rev_rev n w
  closed cell := side_closed n w d (frozenCell n w d cell)

abbrev WalkStep := (Top n w × MacroGraph.graph.Dart) ⊕ (frozenBoundary n w d).Side
abbrev WalkKind := Top n w ⊕ FrozenCell n w d
abbrev WalkVertex := (Top n w × MacroGraph.Vertex) ⊕ Vertex n w

def walkKind : WalkStep n w d → WalkKind n w d
  | .inl s => .inl s.1
  | .inr s => .inr s.1

def walkFree : WalkKind n w d → Bool
  | .inl _ => true
  | .inr _ => false

def walkFront : WalkStep n w d → WalkVertex n w
  | .inl s => .inl (s.1,s.2.fst)
  | .inr s => .inr (start n w ((frozenBoundary n w d).sideLabel s))

def walkBack : WalkStep n w d → WalkVertex n w
  | .inl s => .inl (s.1,s.2.snd)
  | .inr s => .inr (start n w (rev n w ((frozenBoundary n w d).sideLabel s)))

def walkVertex : WalkVertex n w → Vertex n w
  | .inl s => macroVertex n w s.1 s.2
  | .inr v => v

def walkLabel : WalkStep n w d → Dart n w
  | .inl s => macroStep n w s.1 s.2.adj
  | .inr s => (frozenBoundary n w d).sideLabel s

def walkOpposite : WalkStep n w d → WalkStep n w d
  | .inl s => .inl (s.1,s.2.symm)
  | .inr s => .inr ((frozenBoundary n w d).opposite s)

lemma walkOpposite_kind (s : WalkStep n w d) :
    walkKind n w d (walkOpposite n w d s) = walkKind n w d s := by
  cases s <;> rfl

lemma walkOpposite_label (s : WalkStep n w d) :
    walkLabel n w d (walkOpposite n w d s) = rev n w (walkLabel n w d s) := by
  rcases s with s | s
  · exact macroStep_reverse n w s.1 s.2.adj
  · exact (frozenBoundary n w d).edge_opposite s

lemma walkOpposite_front (s : WalkStep n w d) :
    walkFront n w d (walkOpposite n w d s) = walkBack n w d s := by
  rcases s with s | s
  · rfl
  · change Sum.inr (start n w ((frozenBoundary n w d).sideLabel
        ((frozenBoundary n w d).opposite s))) = _
    rw [(frozenBoundary n w d).edge_opposite]; rfl

lemma walkOpposite_back (s : WalkStep n w d) :
    walkBack n w d (walkOpposite n w d s) = walkFront n w d s := by
  rcases s with s | s
  · rfl
  · change Sum.inr (start n w (rev n w ((frozenBoundary n w d).sideLabel
        ((frozenBoundary n w d).opposite s)))) = _
    rw [(frozenBoundary n w d).edge_opposite]
    change Sum.inr (start n w (rev n w (rev n w _))) = _
    rw [rev_rev]; rfl

lemma walk_loopless (s : WalkStep n w d) (hs : walkFree n w d (walkKind n w d s) = true) :
    walkFront n w d s ≠ walkBack n w d s := by
  rcases s with s | s
  · intro he
    exact s.2.fst_ne_snd (congrArg Prod.snd (Sum.inl.inj he))
  · cases hs

lemma walk_simple (s t : WalkStep n w d) (hs : walkFree n w d (walkKind n w d s) = true)
    (hk : walkKind n w d s = walkKind n w d t)
    (hf : walkFront n w d s = walkFront n w d t)
    (hb : walkBack n w d s = walkBack n w d t) : s = t := by
  rcases s with s | s
  · rcases t with t | t
    · have hf' : s.2.fst = t.2.fst :=
        congrArg (fun q : Top n w × MacroGraph.Vertex => q.2) (Sum.inl.inj hf)
      have hb' : s.2.snd = t.2.snd :=
        congrArg (fun q : Top n w × MacroGraph.Vertex => q.2) (Sum.inl.inj hb)
      exact congrArg Sum.inl (Prod.ext (Sum.inl.inj hk)
        (SimpleGraph.Dart.ext s.2 t.2 (Prod.ext hf' hb')))
    · cases hk
  · cases hs

variable {A : Type*} [AddCommGroup A]

/-- A frozen oriented face contributes its cellular coefficient once, at its
zero-th POSITION, not once per side. Top steps contribute their individually
indexed oriented elementary cone triangles. -/
def walkWeight (c : Top n w → MacroGraph.graph.Dart → A) (f : FrozenCell n w d → A) :
    WalkStep n w d → A
  | .inl s => c s.1 s.2
  | .inr s => if s.2.2.val = 0 then (frozenBoundary n w d).weight f s else 0

lemma walkWeight_opposite (c : Top n w → MacroGraph.graph.Dart → A)
    (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A) (s : WalkStep n w d) :
    walkWeight n w d c f s + walkWeight n w d c f (walkOpposite n w d s) = 0 := by
  rcases s with s | ⟨s,b,i⟩
  · change c s.1 s.2 + c s.1 s.2.symm = 0
    rw [hc,add_neg_cancel]
  · by_cases hi : i.val = 0 <;> cases b <;> simp [walkWeight,walkOpposite,PolygonTarget.Boundary.opposite,
      PolygonTarget.Boundary.weight,hi]

/-- Literal target for the actual top occurrences and their subdivided macro
edges. No simple-cycle or normal-picture assertion is included in this data.
In particular two DISTINCT top polygons using a common indexed cone side are
recognized as cancellable. -/
def walkTarget (c : Top n w → MacroGraph.graph.Dart → A)
    (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A) :
    WalkCellTarget (WalkStep n w d) (WalkKind n w d) (WalkVertex n w)
      (Dart n w) (Vertex n w) A where
  kind := walkKind n w d
  free := walkFree n w d
  front := walkFront n w d
  back := walkBack n w d
  vertex := walkVertex n w
  label := walkLabel n w d
  start := start n w
  rev := rev n w
  rev_rev := rev_rev n w
  front_label := by
    rintro (s | s)
    · exact macroStep_start n w s.1 s.2.adj
    · rfl
  back_label := by
    rintro (s | s)
    · exact macroStep_end n w s.1 s.2.adj
    · rfl
  opposite := walkOpposite n w d
  opposite_kind := walkOpposite_kind n w d
  opposite_front := walkOpposite_front n w d
  opposite_back := walkOpposite_back n w d
  opposite_label := walkOpposite_label n w d
  loopless := walk_loopless n w d
  simple := walk_simple n w d
  weight := walkWeight n w d c f
  opposite_weight := fun s _ => walkWeight_opposite n w d c hc f s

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
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation
open PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

def freeReverse : Perm (Top n w × MacroGraph.graph.Dart) where
  toFun s := (s.1,s.2.symm)
  invFun s := (s.1,s.2.symm)
  left_inv := by intro s; rcases s with ⟨a,e⟩; rfl
  right_inv := by intro s; rcases s with ⟨a,e⟩; rfl

variable {A : Type*} [AddCommGroup A]

def walkFrozenTarget (c : Top n w → MacroGraph.graph.Dart → A)
    (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A) :
    FrozenTarget (walkTarget n w d c hc f) where
  next := Equiv.sumCongr 1 (frozenBoundary n w d).next
  reverse := Equiv.sumCongr (freeReverse n w) (frozenBoundary n w d).opposite
  reverse_eq := by rintro (s | s) <;> rfl
  reverse_sq := by
    apply Equiv.ext
    rintro (⟨a,e⟩ | ⟨a,b,i⟩)
    · rfl
    · cases b <;> rfl
  reverse_next := by
    rintro (s | s)
    · rfl
    · exact congrArg Sum.inr ((frozenBoundary n w d).reverse_next s)
  opposite_cycle := by
    let F : WalkStep n w d → Option (Top n w × MacroGraph.graph.Dart) :=
      fun s => match s with | .inl a => some a | .inr _ => none
    let G : WalkStep n w d → Option Bool :=
      fun s => match s with | .inl _ => none | .inr a => some a.2.1
    have hF : ∀ s, F ((Equiv.sumCongr (1 : Perm (Top n w × MacroGraph.graph.Dart)) (frozenBoundary n w d).next) s) = F s := by
      rintro (s | s) <;> rfl
    have hG : ∀ s, G ((Equiv.sumCongr (1 : Perm (Top n w × MacroGraph.graph.Dart)) (frozenBoundary n w d).next) s) = G s := by
      rintro (s | s) <;> rfl
    rintro (⟨a,e⟩ | ⟨a,b,i⟩) h
    · have hh := sameCycle_one.mp (semiconj_perm_sameCycle (t := (1 : Perm (Option (Top n w × MacroGraph.graph.Dart)))) hF h)
      have he : e = e.symm := congrArg Prod.snd (Option.some.inj hh)
      exact e.fst_ne_snd (congrArg (fun e : MacroGraph.graph.Dart => e.fst) he)
    · have hh := sameCycle_one.mp (semiconj_perm_sameCycle (t := (1 : Perm (Option Bool))) hG h)
      cases b <;> cases hh
  opposite_weight := by
    rintro (s | s)
    · exact walkWeight_opposite n w d c hc f (.inl s)
    · exact walkWeight_opposite n w d c hc f (.inr s)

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

lemma walkKind_cycle {x y : P.Dart} (h : P.pairing.face.SameCycle x y) :
    walkKind n w d (P.index x) = walkKind n w d (P.index y) := by
  exact sameCycle_one.mp (semiconj_perm_sameCycle
    (t := (1 : Perm (WalkKind n w d))) P.kind h)

lemma same_top_face {x y : P.Dart} {a : Top n w} {e : MacroGraph.graph.Dart}
    (hx : P.index x = .inl (a,e)) (h : P.pairing.face.SameCycle x y) :
    ∃ e', P.index y = .inl (a,e') := by
  have hk := walkKind_cycle n w d c hc f P h
  rw [hx] at hk
  cases hy : P.index y with
  | inl s =>
    rw [hy] at hk
    have hs : a = s.1 := Sum.inl.inj hk
    exact ⟨s.2,by rw [hs]⟩
  | inr s => rw [hy] at hk; cases hk

/-- The actual simple macro polygon carried by one free source face. Its
vertices are the original TEMPLATE vertices in their original cyclic order,
not the possibly identified letter-bouquet vertices. This supplies the finite
macro-cycle perimeter/three-fan bounds from the produced normal picture. -/
noncomputable def mappedMacroPolygon (hs : P.Simple) (hb : P.NoBigon)
    (x : P.Dart) (a : Top n w) (e : MacroGraph.graph.Dart) (hx : P.index x = .inl (a,e)) :
    MacroGraph.Polygon := by
  let I := {y : P.Dart // P.pairing.face.SameCycle x y}
  let j : I → MacroGraph.graph.Dart := fun y =>
    (same_top_face n w d c hc f P hx y.property).choose
  have hj (y : I) : P.index y.val = .inl (a,j y) :=
    (same_top_face n w d c hc f P hx y.property).choose_spec
  let q : Perm I := P.pairing.face.subtypePerm (fun _ => sameCycle_apply_right)
  let b : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  have hfree (y : I) : (walkTarget n w d c hc f).free
      ((walkTarget n w d c hc f).kind (P.index y.val)) = true := by
    rw [hj]; rfl
  have hclose (y : I) : (j (q y)).fst = (j y).snd := by
    have h := P.closed y.val
    change walkFront n w d (P.index (q y).val) = walkBack n w d (P.index y.val) at h
    rw [hj,hj] at h
    exact congrArg Prod.snd (Sum.inl.inj h)
  exact {
    n := Fintype.card I
    vertex := fun i => (j (b i)).fst
    next := b.trans (q.trans b.symm)
    injective := by
      intro i k hik
      apply b.injective
      apply Subtype.ext
      apply P.simple_front hs (hfree (b i)) ((b i).property.symm.trans (b k).property)
      change walkFront n w d (P.index (b i).val) = walkFront n w d (P.index (b k).val)
      rw [hj,hj]
      exact congrArg Sum.inl (Prod.ext rfl hik)
    adjacent := by
      intro i
      change MacroGraph.Adjacent (j (b i)).fst (j (b (b.symm (q (b i))))).fst
      rw [b.apply_symm_apply,hclose]
      exact (j (b i)).adj
    no_backtrack := by
      intro i hi
      have hv := congrArg (fun k => (b k).val) hi
      simp only [Equiv.trans_apply,Equiv.apply_symm_apply] at hv
      exact hb (b i).val (hfree (b i)) hv }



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

/-- Full actual mixed-cell normal form, with literal complete frozen face
maps as the only raw indexing condition. Every finite genus-zero input is
normalized by the checked surgeries, without assuming any fan link data,
contact bound, or filling estimate. -/
theorem normalizedPicture (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f)) :
    ∃ Q : WalkPicture.{u} (walkTarget n w d c hc f),
      Nonempty (P.Survives Q) ∧ Q.FrozenMapped (walkFrozenTarget n w d c hc f) ∧
      Q.Simple ∧ Q.NoBigon ∧ Q.FullyReduced ∧ Q.RadialInjective (isApex n w) ∧
      Q.chain = P.chain ∧
      ∀ (hs : Q.Simple) (hb : Q.NoBigon) (x : Q.Dart) (a : Top n w)
        (e : MacroGraph.graph.Dart) (hx : Q.index x = .inl (a,e)),
        Fintype.card {y : Q.Dart // Q.pairing.face.SameCycle x y} ≤ 15 ∧
          3 ≤ (mappedMacroPolygon n w d c hc f Q hs hb x a e hx).points.card := by
  obtain ⟨Q,hr,hm,hs,hb,hred,hrad,hchain⟩ := P.normalize_full
    (walkFrozenTarget n w d c hc f) hm (isApex n w)
    (fun s => radial n w (walkLabel n w d s))
  refine ⟨Q,hr,hm,hs,hb,hred,hrad,hchain,?_⟩
  intro hs hb x a e hx
  let B := mappedMacroPolygon n w d c hc f Q hs hb x a e hx
  constructor
  · exact B.perimeter_le
  · apply B.points_ge
    change 0 < Fintype.card {y : Q.Dart // Q.pairing.face.SameCycle x y}
    exact Fintype.card_pos_iff.mpr ⟨⟨x,SameCycle.rfl⟩⟩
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
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation
open PictureSwitch PictureSwitch.PolygonTarget
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

def leftDart (f : FanTriangle n w) : Dart n w := (.inr ⟨f.1,fanLeft n w f⟩,true)
def rightDart (f : FanTriangle n w) : Dart n w := (.inr ⟨f.1,fanRight n w f⟩,true)

def dartPart (l : Dart n w) : Bool :=
  match l.1 with
  | .inl _ => false
  | .inr v => linePart v.2.val


lemma endpoints_injective {f g : FanTriangle n w}
    (hl : leftDart n w f = leftDart n w g) (hr : rightDart n w f = rightDart n w g) : f = g := by
  rcases f with ⟨b,e⟩; rcases g with ⟨c,k⟩
  have hb : b = c := Sum.inr.inj (congrArg (start n w) hl)
  subst c
  have hleft : fanLeft n w ⟨b,e⟩ = fanLeft n w ⟨b,k⟩ :=
    (radialLabel_bijective n w b).1 (Subtype.ext hl)
  have hright : fanRight n w ⟨b,e⟩ = fanRight n w ⟨b,k⟩ :=
    (radialLabel_bijective n w b).1 (Subtype.ext hr)
  have he : e = k := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact Sum.inl.inj (congrArg Subtype.val hleft)
    · exact Sum.inr.inj (congrArg Subtype.val hright)
  cases he
  rfl

def corner (f : FanTriangle n w) (o : Bool) : (boundary n w d).Side :=
  ⟨.inl f,o,if o then (0 : Fin 3) else (2 : Fin 3)⟩

def cornerOut (f : FanTriangle n w) (o : Bool) : Dart n w :=
  if o then leftDart n w f else rightDart n w f

def cornerIn (f : FanTriangle n w) (o : Bool) : Dart n w :=
  if o then rightDart n w f else leftDart n w f




/-- These are precisely the two orientations of the apex corner of an
actual indexed fan triangle. No quotient by generator labels is made. -/
lemma apex_side_corner (f : FanTriangle n w) (o : Bool) (i : Fin 3)
    (ha : isApex n w (start n w ((boundary n w d).sideLabel ⟨.inl f,o,i⟩)) = true) :
    (⟨.inl f,o,i⟩ : (boundary n w d).Side) = corner n w d f o := by
  cases o <;> fin_cases i
  · cases ha
  · simp [Boundary.sideLabel,boundary,side,fanSide,rev_letter,start_letter,isApex] at ha
  · rfl
  · rfl
  · simp [Boundary.sideLabel,boundary,side,fanSide,start_letter,isApex] at ha
  · cases ha

lemma corner_bipartite (f : FanTriangle n w) (o : Bool) :
    dartPart n w (cornerOut n w f o) ≠ dartPart n w (cornerIn n w f o) := by
  cases o
  · change true ≠ false
    decide
  · change false ≠ true
    decide

/-- A reversed pair of apex corner ports determines the SAME fan triangle
with opposite orientation. This is the actual simple bipartite fan graph
fact that rules out a triangle-only two-step link in a reduced picture. -/
lemma reverse_corner_unique {f g : FanTriangle n w} {o p : Bool}
    (hout : cornerOut n w f o = cornerIn n w g p)
    (hin : cornerIn n w f o = cornerOut n w g p) : g = f ∧ p = !o := by
  cases o <;> cases p
  · have he := congrArg (dartPart n w) hout
    cases he
  · exact ⟨(endpoints_injective n w hin hout).symm,rfl⟩
  · exact ⟨(endpoints_injective n w hout hin).symm,rfl⟩
  · have he := congrArg (dartPart n w) hout
    cases he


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

lemma walk_start_link_constant {x y : P.Dart} (h : P.pairing.vertex.SameCycle x y) :
    start n w (walkLabel n w d (P.index x)) = start n w (walkLabel n w d (P.index y)) := by
  exact (sameCycle_le_of_apply
    (s := Setoid.ker (fun x => start n w (walkLabel n w d (P.index x))))
    (fun x => (P.respects.1 x).symm)) h

lemma walk_index_edge_previous (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    (x : P.Dart) (hy : walkFree n w d (walkKind n w d (P.index (P.pairing.vertex x))) = false) :
    P.index (P.pairing.edge x) =
      (walkFrozenTarget n w d c hc f).next⁻¹ (P.index (P.pairing.vertex x)) := by
  have he : walkFree n w d (walkKind n w d (P.index (P.pairing.edge x))) = false := by
    have hk := P.kind (P.pairing.edge x)
    change walkKind n w d (P.index (P.pairing.vertex x)) =
      walkKind n w d (P.index (P.pairing.edge x)) at hk
    rw [← hk]; exact hy
  apply (walkFrozenTarget n w d c hc f).next.injective
  simp only [Perm.inv_def,apply_symm_apply]
  exact (hm.commute ⟨P.pairing.edge x,he⟩).symm

variable {c hc f}
def frozenCorner (g : FanTriangle n w) (o : Bool) : WalkStep n w d :=
  .inr ⟨.inl g,o,if o then (0 : Fin 3) else (2 : Fin 3)⟩

lemma frozenCorner_label (g : FanTriangle n w) (o : Bool) :
    walkLabel n w d (frozenCorner n w d g o) = cornerOut n w g o := by
  cases o <;> rfl

lemma frozenCorner_previous (g : FanTriangle n w) (o : Bool) :
    rev n w (walkLabel n w d ((walkFrozenTarget n w d c hc f).next⁻¹
      (frozenCorner n w d g o))) = cornerIn n w g o := by
  cases o <;> rfl

lemma frozenCorner_reverse (g : FanTriangle n w) (o : Bool) :
    (walkFrozenTarget n w d c hc f).next⁻¹ (frozenCorner n w d g (!o)) =
      walkOpposite n w d (frozenCorner n w d g o) := by
  cases o <;> rfl

variable (c hc f)
lemma walk_corner_ports (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    {x : P.Dart} {g h : FanTriangle n w} {o p : Bool}
    (hx : P.index x = frozenCorner n w d g o)
    (hy : P.index (P.pairing.vertex x) = frozenCorner n w d h p) :
    cornerOut n w g o = cornerIn n w h p := by
  have he : walkLabel n w d (P.index (P.pairing.edge x)) =
      rev n w (walkLabel n w d (P.index x)) := P.respects.2 x
  rw [walk_index_edge_previous n w d c hc f P hm x (by rw [hy]; rfl),hy,hx,
    frozenCorner_label] at he
  have hh := congrArg (rev n w) he
  rw [frozenCorner_previous,rev_rev] at hh
  exact hh.symm

lemma walk_corner_no_two_step (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    (hred : P.FullyReduced) {x : P.Dart}
    {g h : FanTriangle n w} {o p : Bool}
    (hx : P.index x = frozenCorner n w d g o)
    (hy : P.index (P.pairing.vertex x) = frozenCorner n w d h p) :
    P.pairing.vertex (P.pairing.vertex x) ≠ x := by
  intro hh
  have hxy := walk_corner_ports n w d c hc f P hm hx hy
  have hyx := walk_corner_ports n w d c hc f P hm hy (by rw [hh]; exact hx)
  obtain ⟨rfl,rfl⟩ := reverse_corner_unique n w hxy hyx.symm
  apply hred x
  change P.index (P.pairing.edge x) = walkOpposite n w d (P.index x)
  rw [walk_index_edge_previous n w d c hc f P hm x (by rw [hy]; rfl),hy,hx,
    frozenCorner_reverse]

lemma walk_fan_corner {x : P.Dart} {g : FanTriangle n w} {o : Bool} {i : Fin 3}
    (hx : P.index x = .inr ⟨.inl g,o,i⟩)
    (ha : isApex n w (start n w (walkLabel n w d (P.index x))) = true) :
    P.index x = frozenCorner n w d g o := by
  rw [hx]
  have hh := apex_side_corner n w d g o i (by rw [hx] at ha; exact ha)
  cases o <;> fin_cases i <;> first | rfl | cases hh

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

lemma walk_vertex_inverse (x : P.Dart) :
    P.pairing.vertex⁻¹ x = P.pairing.edge (P.pairing.face⁻¹ x) := by
  apply P.pairing.vertex.injective
  rw [Perm.inv_def,apply_symm_apply]
  change x = P.pairing.face (P.pairing.edge (P.pairing.edge (P.pairing.face⁻¹ x)))
  rw [P.pairing.edge_edge,Perm.inv_def,apply_symm_apply]

lemma walk_index_previous (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    (x : P.Dart) (hx : walkFree n w d (walkKind n w d (P.index x)) = false) :
    P.index (P.pairing.face⁻¹ x) = (walkFrozenTarget n w d c hc f).next⁻¹ (P.index x) := by
  have he : walkFree n w d (walkKind n w d (P.index (P.pairing.face⁻¹ x))) = false := by
    have hk := P.kind (P.pairing.face⁻¹ x)
    rw [Perm.inv_def,apply_symm_apply] at hk
    change walkKind n w d (P.index x) = walkKind n w d (P.index (P.pairing.face⁻¹ x)) at hk
    rw [← hk]; exact hx
  apply (walkFrozenTarget n w d c hc f).next.injective
  have hh := (hm.commute ⟨P.pairing.face⁻¹ x,he⟩).symm
  change (walkFrozenTarget n w d c hc f).next (P.index (P.pairing.face⁻¹ x)) =
    P.index (P.pairing.face (P.pairing.face⁻¹ x)) at hh
  simpa only [Perm.inv_def,apply_symm_apply] using hh

lemma walk_corner_incoming (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    {x : P.Dart} {g : FanTriangle n w} {o : Bool}
    (hx : P.index x = frozenCorner n w d g o) :
    walkLabel n w d (P.index (P.pairing.vertex⁻¹ x)) = cornerIn n w g o := by
  rw [walk_vertex_inverse]
  have hh := P.paired (P.pairing.face⁻¹ x)
  change walkLabel n w d (P.index (P.pairing.edge (P.pairing.face⁻¹ x))) =
    rev n w (walkLabel n w d (P.index (P.pairing.face⁻¹ x))) at hh
  rw [hh,walk_index_previous n w d c hc f P hm x (by rw [hx]; rfl),hx,
    frozenCorner_previous]

lemma walk_triangle_bipartite (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    {x : P.Dart} {g : FanTriangle n w} {o : Bool}
    (hx : P.index x = frozenCorner n w d g o) :
    dartPart n w (walkLabel n w d (P.index x)) ≠
      dartPart n w (walkLabel n w d (P.index (P.pairing.vertex⁻¹ x))) := by
  rw [walk_corner_incoming n w d c hc f P hm hx,hx,frozenCorner_label]
  exact corner_bipartite n w g o

lemma walk_triangle_inverse_no_two (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    (hred : P.FullyReduced) {x : P.Dart} {g h : FanTriangle n w} {o p : Bool}
    (hx : P.index x = frozenCorner n w d g o)
    (hy : P.index (P.pairing.vertex⁻¹ x) = frozenCorner n w d h p) :
    P.pairing.vertex⁻¹ (P.pairing.vertex⁻¹ x) ≠ x := by
  intro he
  have hn := walk_corner_no_two_step n w d c hc f P hm hred hy
    (by rw [Perm.inv_def,apply_symm_apply]; exact hx)
  rw [Perm.inv_def,apply_symm_apply] at hn
  have hh := congrArg P.pairing.vertex he
  simp only [Perm.inv_def,apply_symm_apply] at hh
  exact hn hh.symm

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
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)

/-- Read only the indexed radial port, not its numerical letter assignment,
back into the subdivided macro template. -/
def radialTemplate : Dart n w → Option (MacroGraph.Vertex × MacroGraph.Vertex)
  | (.inl _,_) => none
  | (.inr ⟨b,v⟩,true) => some (MacroGraph.point b.val.1,
      match v.val with | .inl _ => .inr () | .inr l => .inl (.inr l))
  | (.inr _,false) => none

lemma macroStep_radialTemplate (a : Top n w) (e : MacroGraph.graph.Dart)
    (ha : isApex n w (start n w (macroStep n w a e.adj)) = true) :
    radialTemplate n w (macroStep n w a e.adj) = some e.toProd := by
  rcases e with ⟨⟨u,v⟩,h⟩
  change MacroGraph.Adjacent u v at h
  change isApex n w (start n w (macroStep n w a h)) = true at ha
  change radialTemplate n w (macroStep n w a h) = some (u,v)
  rw [macroStep_start] at ha
  rcases u with ((i|l)|⟨⟩)
  · rcases v with ((j|m)|⟨⟩)
    · exact h.elim
    · rfl
    · have hi : i = 3 := h; subst i; rfl
  · cases ha
  · cases ha

lemma macroStep_radial_injective (a : Top n w) (e k : MacroGraph.graph.Dart)
    (ha : isApex n w (start n w (macroStep n w a e.adj)) = true)
    (h : macroStep n w a e.adj = macroStep n w a k.adj) : e = k := by
  have hb : isApex n w (start n w (macroStep n w a k.adj)) = true := by rw [← h]; exact ha
  have hh := congrArg (radialTemplate n w) h
  rw [macroStep_radialTemplate n w a e ha,macroStep_radialTemplate n w a k hb] at hh
  exact SimpleGraph.Dart.ext e k (Option.some.inj hh)

lemma macroVertex_at_apex (a : Top n w) (u : MacroGraph.Vertex) (b : Fan n w)
    (h : macroVertex n w a u = .inr b) : u = MacroGraph.point b.val.1 := by
  rcases u with ((i|l)|⟨⟩)
  · have hb : slot n w a i = b := Sum.inr.inj h
    have hi := congrArg (fun b : Fan n w => b.val.1) hb
    exact congrArg MacroGraph.point hi
  · cases h
  · cases h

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

lemma walk_apex_cases (x : P.Dart)
    (ha : isApex n w (start n w (walkLabel n w d (P.index x))) = true) :
    (∃ a e, P.index x = .inl (a,e)) ∨ ∃ g o, P.index x = frozenCorner n w d g o := by
  cases hx : P.index x with
  | inl s => exact Or.inl ⟨s.1,s.2,rfl⟩
  | inr s =>
    rcases s with ⟨g,o,i⟩
    rcases g with g | (s | z)
    · exact Or.inr ⟨g,o,by
        have h := walk_fan_corner n w d c hc f P hx ha
        rw [hx] at h
        exact h⟩
    · exfalso
      change Fin 4 at i
      rw [hx] at ha
      cases o with
      | false =>
        change isApex n w (start n w (rev n w (squareSide n w s i))) = true at ha
        rw [squareSide_end] at ha
        cases ha
      | true =>
        change isApex n w (start n w (squareSide n w s i)) = true at ha
        rw [squareSide_start] at ha
        cases ha
    · exfalso
      change Fin 6 at i
      rw [hx] at ha
      cases o with
      | false =>
        change isApex n w (start n w (rev n w (letterDart n w (z.val i)))) = true at ha
        rw [rev_letter,start_letter] at ha
        cases ha
      | true =>
        change isApex n w (start n w (letterDart n w (z.val i))) = true at ha
        rw [start_letter] at ha
        cases ha

/-- Consecutive top turns in one normalized apex link cannot belong to the
same top occurrence, even when their simple macro polygons are different. -/
lemma walk_top_adjacent_different (hred : P.FullyReduced) {x : P.Dart}
    {a b : Top n w} {e k : MacroGraph.graph.Dart}
    (hx : P.index x = .inl (a,e)) (hy : P.index (P.pairing.vertex x) = .inl (b,k))
    (ha : isApex n w (start n w (walkLabel n w d (P.index x))) = true) : a ≠ b := by
  intro hab; subst b
  obtain ⟨j,hj⟩ := same_top_face n w d c hc f P hy
    ((SameCycle.rfl (f := P.pairing.face) (x := P.pairing.edge x)).apply_left)
  have hpair := P.paired x
  change walkLabel n w d (P.index (P.pairing.edge x)) = rev n w (walkLabel n w d (P.index x)) at hpair
  rw [hj,hx] at hpair
  change macroStep n w a j.adj = rev n w (macroStep n w a e.adj) at hpair
  have hj' : macroStep n w a j.symm.adj = macroStep n w a e.adj := by
    exact (macroStep_reverse n w a j.adj).trans
      ((congrArg (rev n w) hpair).trans (rev_rev n w _))
  have he : e = j.symm := macroStep_radial_injective n w a e j.symm
    (by rw [hx] at ha; exact ha) hj'.symm
  have hje : j = e.symm := by rw [he]; rfl
  apply hred x
  rw [hj,hx,hje]
  rfl

/-- Two turns of one simple source top face over the same ACTUAL fan are
identical. The argument retains the indexed fan type even if numerical
letters and row fields repeat. -/
lemma walk_top_unique_turn (hs : P.Simple) {x y : P.Dart} {a : Top n w}
    {e : MacroGraph.graph.Dart} (hx : P.index x = .inl (a,e))
    (hxy : P.pairing.face.SameCycle x y) (b : Fan n w)
    (hax : start n w (walkLabel n w d (P.index x)) = .inr b)
    (hay : start n w (walkLabel n w d (P.index y)) = .inr b) : x = y := by
  obtain ⟨k,hk⟩ := same_top_face n w d c hc f P hx hxy
  rw [hx] at hax
  rw [hk] at hay
  change start n w (macroStep n w a e.adj) = .inr b at hax
  change start n w (macroStep n w a k.adj) = .inr b at hay
  have hax := (macroStep_start n w a e.adj).symm.trans hax
  have hay := (macroStep_start n w a k.adj).symm.trans hay
  have he : e.fst = k.fst := (macroVertex_at_apex n w a e.fst b hax).trans
    (macroVertex_at_apex n w a k.fst b hay).symm
  apply P.simple_front hs (by rw [hx]; rfl) hxy
  change walkFront n w d (P.index x) = walkFront n w d (P.index y)
  rw [hx,hk]
  exact congrArg Sum.inl (Prod.ext rfl he)

lemma walk_apex_no_fixed (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    (hred : P.FullyReduced) (x : P.Dart)
    (ha : isApex n w (start n w (walkLabel n w d (P.index x))) = true) :
    P.pairing.vertex x ≠ x := by
  intro he
  rcases walk_apex_cases n w d c hc f P x ha with ⟨a,e,hx⟩ | ⟨g,o,hx⟩
  · exact walk_top_adjacent_different n w d c hc f P hred hx (by rw [he]; exact hx) ha rfl
  · have hports := walk_corner_ports n w d c hc f P hm hx (by rw [he]; exact hx)
    exact corner_bipartite n w g o (congrArg (dartPart n w) hports)

lemma walk_link_card (hrad : P.RadialInjective (isApex n w)) (a : P.Dart) (b : Fan n w)
    (ha : start n w (walkLabel n w d (P.index a)) = .inr b) :
    Fintype.card {x : P.Dart // P.pairing.vertex.SameCycle a x} ≤ 5 := by
  let j : {x : P.Dart // P.pairing.vertex.SameCycle a x} → Outgoing n w b := fun x =>
    ⟨walkLabel n w d (P.index x.val),
      (walk_start_link_constant n w d c hc f P x.property).symm.trans ha⟩
  have hj : Function.Injective j := by
    intro x y hxy
    apply Subtype.ext
    apply hrad x.val y.val
    · change isApex n w (start n w (walkLabel n w d (P.index x.val))) = true
      rw [← walk_start_link_constant n w d c hc f P x.property,ha]; rfl
    · exact x.property.symm.trans y.property
    · exact congrArg Subtype.val hxy
  exact (Fintype.card_le_of_injective j hj).trans (card_outgoing n w b)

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
variable (select : P.Face → Bool) (b : Fan n w)

lemma macroVertex_fan_slot (a : Top n w) (v : MacroGraph.Vertex)
    (h : macroVertex n w a v = .inr b) : ∃ i, slot n w a i = b := by
  rcases v with ((i|l)|⟨⟩)
  · exact ⟨i,Sum.inr.inj h⟩
  · cases h
  · cases h

/-- ALL selected top polygons incident to this fan occurrence, not only those
whose boundary actually visits it. -/
abbrev SelectedTop := {z : P.Face // select z = true ∧ ∃ a : Top n w,
  P.faceKind z = .inl a ∧ ∃ i, slot n w a i = b}

/-- Actual source vertices over this fan, represented in the chosen fragment. -/
abbrev ApexInstance := {z : P.Vertex //
  start n w (walkLabel n w d (P.index z.out)) = .inr b ∧
    ∃ x, P.vertexClass x = z ∧ select (P.faceClass x) = true}

noncomputable instance : Fintype (SelectedTop n w d c hc f P select b) := Fintype.ofFinite _
noncomputable instance : Fintype (ApexInstance n w d c hc f P select b) := Fintype.ofFinite _

def selectedOccurrence (F : SelectedTop n w d c hc f P select b) : Top n w :=
  F.property.2.choose

lemma selectedOccurrence_kind (F : SelectedTop n w d c hc f P select b) :
    P.faceKind F.val = .inl (selectedOccurrence n w d c hc f P select b F) :=
  F.property.2.choose_spec.1

lemma instance_start (z : ApexInstance n w d c hc f P select b) (x : P.Link z.val) :
    start n w (walkLabel n w d (P.index x.val)) = .inr b := by
  have hh : P.pairing.vertex.SameCycle z.val.out x.val :=
    P.vertexClass_eq.mp ((P.vertexClass_out _).trans x.property.symm)
  exact (walk_start_link_constant n w d c hc f P hh).symm.trans z.property.1

lemma instance_apex (z : ApexInstance n w d c hc f P select b) (x : P.Link z.val) :
    isApex n w (start n w (walkLabel n w d (P.index x.val))) = true := by
  rw [instance_start n w d c hc f P select b z x]; rfl

def selectedTopAt (z : ApexInstance n w d c hc f P select b) (x : P.Link z.val)
    (hs : select (P.faceClass x.val) = true)
    (ht : ∃ a e, P.index x.val = .inl (a,e)) : SelectedTop n w d c hc f P select b := by
  refine ⟨P.faceClass x.val,hs,?_⟩
  obtain ⟨a,e,hx⟩ := ht
  refine ⟨a,?_,?_⟩
  · change walkKind n w d (P.index x.val) = .inl a
    rw [hx]; rfl
  · apply macroVertex_fan_slot n w b a e.fst
    have hh := instance_start n w d c hc f P select b z x
    rw [hx] at hh
    exact (macroStep_start n w a e.adj).symm.trans hh

def fragmentMark (z : ApexInstance n w d c hc f P select b) (x : P.Link z.val) :
    FanLink.Mark (SelectedTop n w d c hc f P select b) :=
  if hs : select (P.faceClass x.val) = true then
    if ht : ∃ a e, P.index x.val = .inl (a,e) then
      .top (selectedTopAt n w d c hc f P select b z x hs ht)
    else .triangle
  else .absent

lemma mark_absent (z : ApexInstance n w d c hc f P select b) (x : P.Link z.val) :
    fragmentMark n w d c hc f P select b z x = .absent ↔ select (P.faceClass x.val) ≠ true := by
  unfold fragmentMark
  split_ifs <;> simp_all

lemma mark_top_face (z : ApexInstance n w d c hc f P select b) (x : P.Link z.val)
    (F : SelectedTop n w d c hc f P select b)
    (h : fragmentMark n w d c hc f P select b z x = .top F) :
    F.val = P.faceClass x.val := by
  unfold fragmentMark at h
  split_ifs at h with hs ht
  exact congrArg Subtype.val (FanLink.Mark.top.inj h).symm

lemma mark_top_index (z : ApexInstance n w d c hc f P select b) (x : P.Link z.val)
    (F : SelectedTop n w d c hc f P select b)
    (h : fragmentMark n w d c hc f P select b z x = .top F) :
    ∃ e, P.index x.val = .inl (selectedOccurrence n w d c hc f P select b F,e) := by
  have hk := selectedOccurrence_kind n w d c hc f P select b F
  rw [mark_top_face n w d c hc f P select b z x F h] at hk
  change walkKind n w d (P.index x.val) = .inl _ at hk
  cases hx : P.index x.val with
  | inl s =>
    rw [hx] at hk
    change Sum.inl s.1 = Sum.inl _ at hk
    exact ⟨s.2,congrArg Sum.inl (Prod.ext (Sum.inl.inj hk) rfl)⟩
  | inr s => rw [hx] at hk; cases hk

lemma mark_triangle_corner (z : ApexInstance n w d c hc f P select b) (x : P.Link z.val)
    (h : fragmentMark n w d c hc f P select b z x = .triangle) :
    ∃ g o, P.index x.val = frozenCorner n w d g o := by
  rcases walk_apex_cases n w d c hc f P x.val
    (instance_apex n w d c hc f P select b z x) with ⟨a,e,hx⟩ | hh
  · have ht : ∃ a e, P.index x.val = .inl (a,e) := ⟨a,e,hx⟩
    unfold fragmentMark at h
    split_ifs at h with hs
  · exact hh

lemma fragment_represented (z : ApexInstance n w d c hc f P select b) :
    ∃ x, fragmentMark n w d c hc f P select b z x ≠ .absent := by
  obtain ⟨x,hx,hs⟩ := z.property.2
  exact ⟨⟨x,hx⟩,fun h => (mark_absent n w d c hc f P select b z ⟨x,hx⟩).mp h hs⟩

lemma fragment_card (hrad : P.RadialInjective (isApex n w))
    (z : ApexInstance n w d c hc f P select b) : Fintype.card (P.Link z.val) ≤ 5 := by
  rw [P.link_card]
  exact walk_link_card n w d c hc f P hrad z.val.out b z.property.1

lemma fragment_no_fixed (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    (hred : P.FullyReduced) (z : ApexInstance n w d c hc f P select b) (x : P.Link z.val) :
    P.linkNext z.val x ≠ x := by
  intro he
  have he' := congrArg Subtype.val he
  change P.pairing.vertex⁻¹ x.val = x.val at he'
  have hh := congrArg P.pairing.vertex he'
  simp only [Perm.inv_def,apply_symm_apply] at hh
  exact walk_apex_no_fixed n w d c hc f P hm hred x.val
    (instance_apex n w d c hc f P select b z x) hh.symm

lemma fragment_bipartite (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    (z : ApexInstance n w d c hc f P select b) (x : P.Link z.val)
    (h : fragmentMark n w d c hc f P select b z x = .triangle) :
    dartPart n w (walkLabel n w d (P.index x.val)) ≠
      dartPart n w (walkLabel n w d (P.index (P.linkNext z.val x).val)) := by
  obtain ⟨g,o,hx⟩ := mark_triangle_corner n w d c hc f P select b z x h
  exact walk_triangle_bipartite n w d c hc f P hm hx

lemma fragment_no_backtrack (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    (hred : P.FullyReduced) (z : ApexInstance n w d c hc f P select b) (x : P.Link z.val)
    (hx : fragmentMark n w d c hc f P select b z x = .triangle)
    (hy : fragmentMark n w d c hc f P select b z (P.linkNext z.val x) = .triangle) :
    P.linkNext z.val (P.linkNext z.val x) ≠ x := by
  obtain ⟨g,o,hg⟩ := mark_triangle_corner n w d c hc f P select b z x hx
  obtain ⟨h,p,hh⟩ := mark_triangle_corner n w d c hc f P select b z (P.linkNext z.val x) hy
  intro he
  exact walk_triangle_inverse_no_two n w d c hc f P hm hred hg hh (congrArg Subtype.val he)

lemma fragment_no_same_side (hred : P.FullyReduced)
    (z : ApexInstance n w d c hc f P select b) (x : P.Link z.val)
    (F G : SelectedTop n w d c hc f P select b)
    (hx : fragmentMark n w d c hc f P select b z x = .top F)
    (hy : fragmentMark n w d c hc f P select b z (P.linkNext z.val x) = .top G) :
    selectedOccurrence n w d c hc f P select b F ≠ selectedOccurrence n w d c hc f P select b G := by
  obtain ⟨e,he⟩ := mark_top_index n w d c hc f P select b z x F hx
  obtain ⟨k,hk⟩ := mark_top_index n w d c hc f P select b z (P.linkNext z.val x) G hy
  exact Ne.symm (walk_top_adjacent_different n w d c hc f P hred hk
    (by simpa only [P.linkNext_val,Perm.inv_def,apply_symm_apply] using he)
    (instance_apex n w d c hc f P select b z (P.linkNext z.val x)))

lemma fragment_unique_turn (hs : P.Simple)
    (p q : Σ z : ApexInstance n w d c hc f P select b, P.Link z.val)
    (F : SelectedTop n w d c hc f P select b)
    (hp : fragmentMark n w d c hc f P select b p.1 p.2 = .top F)
    (hq : fragmentMark n w d c hc f P select b q.1 q.2 = .top F) : p = q := by
  obtain ⟨e,he⟩ := mark_top_index n w d c hc f P select b p.1 p.2 F hp
  have hface := (mark_top_face n w d c hc f P select b p.1 p.2 F hp).symm.trans
    (mark_top_face n w d c hc f P select b q.1 q.2 F hq)
  have hd := walk_top_unique_turn n w d c hc f P hs he (P.faceClass_eq.mp hface) b
    (instance_start n w d c hc f P select b p.1 p.2)
    (instance_start n w d c hc f P select b q.1 q.2)
  have hz : p.1 = q.1 := Subtype.ext (p.2.property.symm.trans
    ((congrArg P.vertexClass hd).trans q.2.property))
  rcases p with ⟨z,x⟩; rcases q with ⟨y,k⟩
  dsimp at hz hd
  subst y
  exact congrArg (Sigma.mk z) (Subtype.ext hd)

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

def apexInstanceAt (b : Fan n w) (x : P.Dart)
    (hs : select (P.faceClass x) = true)
    (hx : start n w (walkLabel n w d (P.index x)) = .inr b) :
    ApexInstance n w d c hc f P select b :=
  ⟨P.vertexClass x,by
    have hh : P.pairing.vertex.SameCycle (P.vertexClass x).out x :=
      P.vertexClass_eq.mp (P.vertexClass_out _)
    exact (walk_start_link_constant n w d c hc f P hh).trans hx,
    x,rfl,hs⟩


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
open IncidenceTemplate CoreGeometry LetterPresentation
open PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{u} (walkTarget n w d c hc f)) (select : P.Face → Bool)

abbrev SelectedTopFace := {F : P.Face // select F = true ∧ ∃ a : Top n w, P.faceKind F = .inl a}
noncomputable instance : Fintype (SelectedTopFace n w d c hc f P select) := Fintype.ofFinite _

def faceOccurrence (F : SelectedTopFace n w d c hc f P select) : Top n w := F.property.2.choose
lemma faceOccurrence_kind (F : SelectedTopFace n w d c hc f P select) :
    P.faceKind F.val = .inl (faceOccurrence n w d c hc f P select F) := F.property.2.choose_spec

def topSlot (F : SelectedTopFace n w d c hc f P select) (i : Fin 7) :
    Σ b : Fan n w, SelectedTop n w d c hc f P select b :=
  ⟨slot n w (faceOccurrence n w d c hc f P select F) i,
    F.val,F.property.1,faceOccurrence n w d c hc f P select F,
    faceOccurrence_kind n w d c hc f P select F,i,rfl⟩

lemma topSlot_injective : Function.Injective
    (fun p : SelectedTopFace n w d c hc f P select × Fin 7 => topSlot n w d c hc f P select p.1 p.2) := by
  intro p q h
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg (fun z : Σ b : Fan n w, SelectedTop n w d c hc f P select b => z.2.val) h
  · exact congrArg (fun z : Σ b : Fan n w, SelectedTop n w d c hc f P select b => z.1.val.1) h

lemma topSlot_surjective : Function.Surjective
    (fun p : SelectedTopFace n w d c hc f P select × Fin 7 => topSlot n w d c hc f P select p.1 p.2) := by
  rintro ⟨b,F⟩
  obtain ⟨a,ha,i,hi⟩ := F.property.2
  let H : SelectedTopFace n w d c hc f P select := ⟨F.val,F.property.1,a,ha⟩
  have hocc : faceOccurrence n w d c hc f P select H = a :=
    Sum.inl.inj ((faceOccurrence_kind n w d c hc f P select H).symm.trans ha)
  have hslot : slot n w (faceOccurrence n w d c hc f P select H) i = b := by rw [hocc,hi]
  refine ⟨(H,i),?_⟩
  apply Sigma.ext hslot
  apply (Subtype.heq_iff_coe_eq (fun z => by change (select z = true ∧ ∃ a, P.faceKind z = .inl a ∧ ∃ j, slot n w a j = slot n w (faceOccurrence n w d c hc f P select H) i) ↔ _; rw [hslot])).mpr
  rfl

/-- Each selected top polygon contributes all seven indexed fan slots,
including the fan slots its simple boundary omits. -/
theorem fragment_slots_eq :
    (∑ b : Fan n w, Fintype.card (SelectedTop n w d c hc f P select b)) =
      7 * Fintype.card (SelectedTopFace n w d c hc f P select) := by
  rw [← Fintype.card_sigma]
  have h := Fintype.card_congr (Equiv.ofBijective _
    ⟨topSlot_injective n w d c hc f P select,topSlot_surjective n w d c hc f P select⟩)
  simpa only [Fintype.card_prod,Fintype.card_fin,Nat.mul_comm] using h.symm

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

/-- Actual source-face cardinal bound, not an assumed macro polygon. -/
lemma top_face_apex_card_ge (hs : P.Simple) (hb : P.NoBigon)
    (x : P.Dart) (a : Top n w) (e : MacroGraph.graph.Dart) (hx : P.index x = .inl (a,e)) :
    3 ≤ Fintype.card {y : P.Dart // P.pairing.face.SameCycle x y ∧
      isApex n w (start n w (walkLabel n w d (P.index y))) = true} := by
  let I := {y : P.Dart // P.pairing.face.SameCycle x y}
  let R := mappedMacroPolygon n w d c hc f P hs hb x a e hx
  let b : Fin R.n ≃ I := (Fintype.equivFin I).symm
  let j (y : I) : MacroGraph.graph.Dart := (same_top_face n w d c hc f P hx y.property).choose
  have hj (y : I) : P.index y.val = .inl (a,j y) :=
    (same_top_face n w d c hc f P hx y.property).choose_spec
  have hv (i : Fin R.n) : R.vertex i = (j (b i)).fst := rfl
  let : Nonempty I := ⟨⟨x,SameCycle.rfl⟩⟩
  have hn : 0 < R.n := Fintype.card_pos
  have hp := R.points_ge hn
  have hex (p : {p : Fin 7 // p ∈ R.points}) : ∃ i : Fin R.n, R.vertex i = MacroGraph.point p.val := by
    have hmem : MacroGraph.point p.val ∈ R.vertices := (Finset.mem_filter.mp p.property).2
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hmem
    exact ⟨i,hi⟩
  let choose (p : {p : Fin 7 // p ∈ R.points}) : Fin R.n := (hex p).choose
  have hchoose (p : {p : Fin 7 // p ∈ R.points}) : (j (b (choose p))).fst = MacroGraph.point p.val := by
    exact (hv _).symm.trans (hex p).choose_spec
  let g : {p : Fin 7 // p ∈ R.points} → {y : P.Dart // P.pairing.face.SameCycle x y ∧
      isApex n w (start n w (walkLabel n w d (P.index y))) = true} := fun p =>
    ⟨(b (choose p)).val,(b (choose p)).property,by
      rw [hj]
      change isApex n w (start n w (macroStep n w a (show MacroGraph.Adjacent _ _ from (j (b (choose p))).adj))) = true
      rw [macroStep_start,hchoose]
      rfl⟩
  have hg : Function.Injective g := by
    intro p q he
    have hh := congrArg Subtype.val he
    change (b (choose p)).val = (b (choose q)).val at hh
    have hb : b (choose p) = b (choose q) := Subtype.ext hh
    have hpp : MacroGraph.point p.val = MacroGraph.point q.val :=
      (hchoose p).symm.trans ((congrArg (fun y => (j y).fst) hb).trans (hchoose q))
    exact Subtype.ext (Sum.inl.inj (Sum.inl.inj hpp))
  have hcard := Fintype.card_le_of_injective g hg
  exact hp.trans (by simpa only [Fintype.card_coe] using hcard)

variable (select : P.Face → Bool)
abbrev TopTurnDart := {x : P.Dart // select (P.faceClass x) = true ∧
  isApex n w (start n w (walkLabel n w d (P.index x))) = true ∧
  walkFree n w d (walkKind n w d (P.index x)) = true}
noncomputable instance : Fintype (TopTurnDart n w d c hc f P select) := Fintype.ofFinite _

abbrev FaceApexDart (F : SelectedTopFace n w d c hc f P select) :=
  {x : P.Dart // P.faceClass x = F.val ∧ isApex n w (start n w (walkLabel n w d (P.index x))) = true}
noncomputable instance (F : SelectedTopFace n w d c hc f P select) :
    Fintype (FaceApexDart n w d c hc f P select F) := Fintype.ofFinite _

lemma face_apex_card_ge (hs : P.Simple) (hb : P.NoBigon)
    (F : SelectedTopFace n w d c hc f P select) :
    3 ≤ Fintype.card (FaceApexDart n w d c hc f P select F) := by
  obtain ⟨a,ha⟩ := F.property.2
  have hk : walkKind n w d (P.index F.val.out) = .inl a := by
    change P.faceKind (P.faceClass F.val.out) = _
    rw [P.faceClass_out]; exact ha
  obtain ⟨e,he⟩ : ∃ e, P.index F.val.out = .inl (a,e) := by
    cases ht : P.index F.val.out with
    | inl s =>
      rw [ht] at hk
      exact ⟨s.2,congrArg Sum.inl (Prod.ext (Sum.inl.inj hk) rfl)⟩
    | inr s => rw [ht] at hk; cases hk
  have h := top_face_apex_card_ge n w d c hc f P hs hb F.val.out a e he
  convert h using 1
  apply Fintype.card_congr
  apply Equiv.subtypeEquivRight
  intro x
  rw [← P.faceClass_eq,P.faceClass_out]
  exact and_congr eq_comm Iff.rfl

/-- The bound `sum d_z >= 3 T` at the actual selected top faces. The following
apex transport identifies these darts with the indexed fan-turn counts. -/
lemma selected_top_turns_ge (hs : P.Simple) (hb : P.NoBigon) :
    3 * Fintype.card (SelectedTopFace n w d c hc f P select) ≤
      Fintype.card (TopTurnDart n w d c hc f P select) := by
  let I := Σ F : SelectedTopFace n w d c hc f P select, FaceApexDart n w d c hc f P select F
  let g : I → TopTurnDart n w d c hc f P select := fun p => ⟨p.2.val,by
    refine ⟨?_,p.2.property.2,?_⟩
    · rw [p.2.property.1]; exact p.1.property.1
    · have hk : walkKind n w d (P.index p.2.val) = .inl (faceOccurrence n w d c hc f P select p.1) := by
        change P.faceKind (P.faceClass p.2.val) = _
        rw [p.2.property.1]; exact faceOccurrence_kind n w d c hc f P select p.1
      rw [hk]; rfl⟩
  have hg : Function.Injective g := by
    rintro ⟨F,x⟩ ⟨G,y⟩ h
    have hv : x.val = y.val := congrArg Subtype.val h
    have hf : F = G := Subtype.ext (x.property.1.symm.trans ((congrArg P.faceClass hv).trans y.property.1))
    subst G
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext hv))
  have hh := Finset.sum_le_sum (s := Finset.univ)
    (fun F _ => face_apex_card_ge n w d c hc f P select hs hb F)
  have hh' : 3 * Fintype.card (SelectedTopFace n w d c hc f P select) ≤ Fintype.card I := by
    rw [Fintype.card_sigma]
    simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.mul_comm] using hh
  exact hh'.trans (Fintype.card_le_of_injective g hg)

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
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

def isLetter (l : Dart n w) : Bool := match l.1 with | .inl _ => true | .inr _ => false

/-- Indexed positions, NOT generator labels. Two fields carrying an equal
numerical letter remain distinct positions. -/
abbrev RawPosition := Top n w ⊕ (FanTriangle n w ⊕ ((Square n w × Fin 4) ⊕ (Six n d × Fin 6)))

def rawPosition : WalkStep n w d → RawPosition n w d
  | .inl s => .inl s.1
  | .inr ⟨.inl g,_,_⟩ => .inr (.inl g)
  | .inr ⟨.inr (.inl s),_,i⟩ => .inr (.inr (.inl (s,i)))
  | .inr ⟨.inr (.inr s),_,i⟩ => .inr (.inr (.inr (s,i)))

def looseMacro : MacroGraph.graph.Dart :=
  ⟨(MacroGraph.exceptional,MacroGraph.line 4),rfl⟩

def rawRepresentative : RawPosition n w d → WalkStep n w d
  | .inl a => .inl (a,looseMacro)
  | .inr (.inl g) => .inr ⟨.inl g,true,(1 : Fin 3)⟩
  | .inr (.inr (.inl p)) => .inr ⟨.inr (.inl p.1),true,p.2⟩
  | .inr (.inr (.inr p)) => .inr ⟨.inr (.inr p.1),true,p.2⟩

lemma macro_letter_cases (a : Top n w) (e : MacroGraph.graph.Dart)
    (hr : isLetter n w (macroStep n w a e.adj) = true) :
    e = looseMacro ∨ e = looseMacro.symm := by
  rcases e with ⟨⟨u,v⟩,h⟩
  rcases u with ((i|l)|⟨⟩) <;> rcases v with ((j|m)|⟨⟩)
  · cases h
  · cases hr
  · have hi : i = 3 := h
    subst i
    cases hr
  · cases hr
  · cases h
  · have hl : l = 4 := h
    subst l
    exact Or.inr rfl
  · have hj : j = 3 := h
    subst j
    cases hr
  · have hm : m = 4 := h
    subst m
    exact Or.inl rfl
  · cases h

lemma fan_letter_index (g : FanTriangle n w) (o : Bool) (i : Fin 3)
    (hr : isLetter n w (walkLabel n w d (.inr ⟨.inl g,o,i⟩)) = true) : i = 1 := by
  cases o <;> fin_cases i
  · cases hr
  · rfl
  · cases hr
  · cases hr
  · rfl
  · cases hr

lemma walkOpposite_twice (s : WalkStep n w d) :
    walkOpposite n w d (walkOpposite n w d s) = s := by
  rcases s with s | ⟨c,o,i⟩
  · rfl
  · cases o <;> rfl

lemma raw_step_cases (s : WalkStep n w d) (hr : isLetter n w (walkLabel n w d s) = true) :
    s = rawRepresentative n w d (rawPosition n w d s) ∨
      s = walkOpposite n w d (rawRepresentative n w d (rawPosition n w d s)) := by
  rcases s with ⟨a,e⟩ | ⟨g,o,i⟩
  · rcases macro_letter_cases n w a e hr with he | he
    · subst e; exact Or.inl rfl
    · subst e; exact Or.inr rfl
  · rcases g with g | (q | q)
    · have hi := fan_letter_index n w d g o i hr
      subst i
      cases o
      · exact Or.inr rfl
      · exact Or.inl rfl
    · cases o
      · exact Or.inr rfl
      · exact Or.inl rfl
    · cases o
      · exact Or.inr rfl
      · exact Or.inl rfl

lemma rev_ne (l : Dart n w) : rev n w l ≠ l := by
  intro h
  have hh := congrArg Prod.snd h
  cases hc : l.2 <;> simp [rev,hc] at hh

/-- Reversed label sides at the SAME indexed position are literally opposite
indexed steps. This excludes indexed loops in the coincidence-contact graph. -/
lemma raw_position_reverse {s t : WalkStep n w d}
    (hs : isLetter n w (walkLabel n w d s) = true)
    (ht : isLetter n w (walkLabel n w d t) = true)
    (hp : rawPosition n w d s = rawPosition n w d t)
    (he : walkLabel n w d t = rev n w (walkLabel n w d s)) :
    t = walkOpposite n w d s := by
  have hc := raw_step_cases n w d s hs
  have hd := raw_step_cases n w d t ht
  rw [← hp] at hd
  rcases hc with hc | hc <;> rcases hd with hd | hd
  · rw [hc,hd] at he
    exact False.elim (rev_ne n w _ he.symm)
  · rw [hc,hd]
  · rw [hc,hd,walkOpposite_twice]
  · rw [hc,hd] at he
    exact False.elim (rev_ne n w _ he.symm)

universe u
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{u} (walkTarget n w d c hc f))

lemma contact_different (hred : P.FullyReduced) (x : P.Dart)
    (hx : isLetter n w (walkLabel n w d (P.index x)) = true) :
    rawPosition n w d (P.index x) ≠ rawPosition n w d (P.index (P.pairing.edge x)) := by
  intro hp
  have he : walkLabel n w d (P.index (P.pairing.edge x)) = rev n w (walkLabel n w d (P.index x)) := P.paired x
  apply hred x
  apply raw_position_reverse n w d hx _ hp he
  rw [he]
  exact hx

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
open IncidenceTemplate CoreGeometry LetterPresentation
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

noncomputable instance : Fintype (Top n w) := Fintype.ofFinite _
noncomputable instance : Fintype (Fan n w) := Fintype.ofFinite _
noncomputable instance : Fintype (Square n w) := Fintype.ofFinite _
noncomputable instance : Fintype (Six n d) := Fintype.ofFinite _

abbrev enumTop := Fintype.equivFin (Top n w)
abbrev enumFan := Fintype.equivFin (Fan n w)
abbrev enumSquare := Fintype.equivFin (Square n w)
abbrev enumSix := Fintype.equivFin (Six n d)

/-- One index for every actual included trial, with all seven fan slots and
no duplication of a top by its boundary cycle or by decoration coordinates. -/
def occurrenceShape : Occurrences.Shape (Fintype.card (Top n w))
    (Fintype.card (Fan n w)) (Fintype.card (Square n w)) :=
  ⟨fun b => ((enumFan n w).symm b).val.1,
    (fun a i => ⟨enumFan n w (slot n w ((enumTop n w).symm a) i), by
      simp only [Equiv.symm_apply_apply]; rfl⟩),
    fun e => ((enumSquare n w).symm e).1⟩

/-- The literal signed values at original field positions. -/
def occurrenceValues : (occurrenceShape n w).Pos (Fintype.card (Six n d)) → Alphabet n
  | .inl a => ((enumTop n w).symm a).val loose
  | .inr (.inl ⟨b,f⟩) => ((enumFan n w).symm b).val.2 f
  | .inr (.inr (.inl ⟨e,f⟩)) => ((enumSquare n w).symm e).2.val f
  | .inr (.inr (.inr (e,i))) => ((enumSix n d).symm e).val i

lemma loose_unique (e : IncidenceTemplate.Edge) (he : isLoose e) : e = loose := by
  exact Subtype.ext he

lemma fan_value_congr {b b' : Fan n w} (hb : b = b') (e : IncidenceTemplate.Edge)
    (he : Sum.inl e ∈ rowSupport (.inl b.val.1))
    (he' : Sum.inl e ∈ rowSupport (.inl b'.val.1)) :
    b.val.2 ⟨.inl e,he⟩ = b'.val.2 ⟨.inl e,he'⟩ := by
  cases hb
  rfl

lemma occurrence_core_value (a : Fin (Fintype.card (Top n w))) (e : IncidenceTemplate.Edge) :
    occurrenceValues n w d ((occurrenceShape n w).coreCoord a e) = ((enumTop n w).symm a).val e := by
  unfold Occurrences.Shape.coreCoord
  split_ifs with he
  · change ((enumTop n w).symm a).val loose = _
    rw [loose_unique e he]
  · apply fan_value_congr n w ((enumFan n w).symm_apply_apply
      (slot n w ((enumTop n w).symm a) (pointOfRepresentative e.val.1))) e
    simp [rowSupport, slot, fan]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, rfl, he⟩

abbrev OccurrenceTrial := Occurrences.Shape.Trial (Fintype.card (Top n w))
  (Fintype.card (Fan n w)) (Fintype.card (Square n w)) (Fintype.card (Six n d))

def occurrenceTrial : OccurrenceTrial n w d → Occurrences.Entry (Alphabet n)
  | .inl a => .inl (TableModel.row rowSupport (extendCore n ((enumTop n w).symm a).val) (.inr (.inl ())))
  | .inr (.inl b) => .inl ⟨.inl ((enumFan n w).symm b).val.1, ((enumFan n w).symm b).val.2⟩
  | .inr (.inr (.inl e)) => .inl ⟨.inr (.inr ((enumSquare n w).symm e).1), ((enumSquare n w).symm e).2.val⟩
  | .inr (.inr (.inr e)) => .inr ((enumSix n d).symm e).val

lemma occurrence_row (r : OccurrenceTrial n w d) :
    (occurrenceShape n w).row (occurrenceValues n w d) r = occurrenceTrial n w d r := by
  rcases r with a | (b | (e | e))
  · apply congrArg Sum.inl
    change (⟨.inr (.inl ()),_⟩ : TableModel.Entry rowSupport) = ⟨.inr (.inl ()),_⟩
    refine Sigma.ext rfl ?_
    apply heq_of_eq
    funext f
    rcases f with ⟨f,hf⟩
    rcases f with e | g
    · exact occurrence_core_value n w d a e
    · simp [rowSupport] at hf
  · rfl
  · rfl
  · rfl

lemma occurrenceTrial_injective : Function.Injective (occurrenceTrial n w d) := by
  intro x y h
  rcases x with a | (b | (e | f)) <;> rcases y with a' | (b' | (e' | f'))
  · apply congrArg Sum.inl
    apply (enumTop n w).symm.injective
    apply Subtype.ext
    exact top_row_injective n (Sum.inl.inj h)
  · cases (congrArg Sigma.fst (Sum.inl.inj h))
  · cases (congrArg Sigma.fst (Sum.inl.inj h))
  · cases h
  · cases (congrArg Sigma.fst (Sum.inl.inj h))
  · apply congrArg (Sum.inr ∘ Sum.inl)
    apply (enumFan n w).symm.injective
    apply Subtype.ext
    have hh := Sum.inl.inj h
    change (⟨.inl _,_⟩ : TableModel.Entry rowSupport) = ⟨.inl _,_⟩ at hh
    have hb := Sum.inl.inj (congrArg Sigma.fst hh)
    apply Sigma.ext hb
    exact (Sigma.mk.inj_iff.mp hh).2
  · cases (congrArg Sigma.fst (Sum.inl.inj h))
  · cases h
  · cases (congrArg Sigma.fst (Sum.inl.inj h))
  · cases (congrArg Sigma.fst (Sum.inl.inj h))
  · apply congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inl)
    apply (enumSquare n w).symm.injective
    have hinj : Function.Injective (fun x : Square n w =>
        (⟨.inr (.inr x.1),x.2.val⟩ : TableModel.Entry rowSupport)) := by
      rintro ⟨e,⟨v,hv⟩⟩ ⟨e',⟨v',hv'⟩⟩ hh
      have he : e = e' := Sum.inr.inj (Sum.inr.inj (congrArg Sigma.fst hh))
      subst e'
      have hvv : v = v' := eq_of_heq (Sigma.mk.inj_iff.mp hh).2
      subst v'
      rfl
    exact hinj (Sum.inl.inj h)
  · cases h
  · cases h
  · cases h
  · cases h
  · apply congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr)
    apply (enumSix n d).symm.injective
    exact Subtype.ext (Sum.inr.inj h)

lemma occurrence_row_injective : Function.Injective ((occurrenceShape n w).row (occurrenceValues n w d)) := by
  intro x y h
  rw [occurrence_row,occurrence_row] at h
  exact occurrenceTrial_injective n w d h

lemma occurrence_present : BernoulliCandidates.Present (occurrenceShape n w).row
    (Sum.elim w d) (occurrenceValues n w d) := by
  intro r
  rw [occurrence_row]
  rcases r with a | (b | (e | e))
  · exact ((enumTop n w).symm a).property.1
  · exact ((enumFan n w).symm b).property
  · exact ((enumSquare n w).symm e).2.property
  · exact ((enumSix n d).symm e).property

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
open IncidenceTemplate CoreGeometry LetterPresentation
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

def squareField (τ : TwoPath) (i : Fin 4) : rowSupport (.inr (.inr τ)) :=
  ⟨![Sum.inl τ.val.1,Sum.inl τ.val.2,Sum.inr (τ,0),Sum.inr (τ,1)] i,by
    fin_cases i <;> simp [rowSupport,squareSupport]⟩

lemma squareField_injective (τ : TwoPath) : Function.Injective (squareField τ) := by
  intro i j h
  have hh := congrArg Subtype.val h
  fin_cases i <;> fin_cases j <;> simp [squareField,twoPath_ne τ,Ne.symm (twoPath_ne τ)] at hh ⊢

lemma squareField_surjective (τ : TwoPath) : Function.Surjective (squareField τ) := by
  rintro ⟨v,hv⟩
  have hh : v = Sum.inl τ.val.1 ∨ v = Sum.inl τ.val.2 ∨
      v = Sum.inr (τ,0) ∨ v = Sum.inr (τ,1) := by simpa [rowSupport,squareSupport] using hv
  rcases hh with hh | hh | hh | hh
  · exact ⟨0,Subtype.ext hh.symm⟩
  · exact ⟨1,Subtype.ext hh.symm⟩
  · exact ⟨2,Subtype.ext hh.symm⟩
  · exact ⟨3,Subtype.ext hh.symm⟩

/-- Reindexing uses the original edge/decoration field, never its label value. -/
def rawToPosition : RawPosition n w d → (occurrenceShape n w).Pos (Fintype.card (Six n d))
  | .inl a => .inl (enumTop n w a)
  | .inr (.inl ⟨b,e⟩) => .inr (.inl ⟨enumFan n w b,⟨.inl e.val,by
      simpa only [occurrenceShape,Equiv.symm_apply_apply,rowSupport,Finset.mem_map,
        Function.Embedding.inl_apply,Sum.inl.injEq,exists_eq_right] using e.property⟩⟩)
  | .inr (.inr (.inl (s,i))) => .inr (.inr (.inl ⟨enumSquare n w s,⟨(squareField s.1 i).val,by
      simpa only [occurrenceShape,Equiv.symm_apply_apply,rowSupport] using (squareField s.1 i).property⟩⟩))
  | .inr (.inr (.inr (s,i))) => .inr (.inr (.inr (enumSix n d s,i)))

lemma rawToPosition_injective : Function.Injective (rawToPosition n w d) := by
  intro x y h
  rcases x with a | (⟨b,e⟩ | (⟨q,i⟩ | ⟨v,i⟩)) <;>
    rcases y with a' | (⟨b',e'⟩ | (⟨q',i'⟩ | ⟨v',i'⟩)) <;>
    simp only [rawToPosition,Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl] at h ⊢
  · exact (enumTop n w).injective h
  · have hb : b = b' := (enumFan n w).injective (congrArg Sigma.fst h)
    subst b'
    have hf := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    have he : e = e' := Subtype.ext (Sum.inl.inj (congrArg Subtype.val hf))
    subst e'
    rfl
  · have hq : q = q' := (enumSquare n w).injective (congrArg Sigma.fst h)
    subst q'
    have hf := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    have hv := congrArg Subtype.val hf
    have hi : i = i' := squareField_injective q.1 (Subtype.ext hv)
    exact Prod.ext rfl hi
  · obtain ⟨hv,hi⟩ := Prod.mk.inj h
    exact Prod.ext ((enumSix n d).injective hv) hi

lemma rawToPosition_surjective : Function.Surjective (rawToPosition n w d) := by
  intro p
  rcases p with a | (⟨b,⟨f,hf⟩⟩ | (⟨q,f⟩ | ⟨v,i⟩))
  · exact ⟨.inl ((enumTop n w).symm a),by simp only [rawToPosition,Equiv.apply_symm_apply]⟩
  · rcases f with e | r
    · have he : e ∈ fan (((enumFan n w).symm b).val.1) := by
        simpa only [occurrenceShape,rowSupport,Finset.mem_map,Function.Embedding.inl_apply,
          Sum.inl.injEq,exists_eq_right] using hf
      refine ⟨.inr (.inl ⟨(enumFan n w).symm b,⟨e,he⟩⟩),?_⟩
      simp only [rawToPosition,Sum.inr.injEq,Sum.inl.injEq]
      refine Sigma.ext ((enumFan n w).apply_symm_apply b) ?_
      exact (Subtype.heq_iff_coe_eq (by intro v; simp only [Equiv.apply_symm_apply])).mpr rfl
    · simp [rowSupport] at hf
  · have hf : f.val ∈ rowSupport (.inr (.inr (((enumSquare n w).symm q).1))) := f.property
    obtain ⟨i,hi⟩ := squareField_surjective (((enumSquare n w).symm q).1) ⟨f.val,hf⟩
    refine ⟨.inr (.inr (.inl ((enumSquare n w).symm q,i))),?_⟩
    simp only [rawToPosition,Sum.inr.injEq,Sum.inl.injEq]
    refine Sigma.ext ((enumSquare n w).apply_symm_apply q) ?_
    exact (Subtype.heq_iff_coe_eq (by intro v; simp only [Equiv.apply_symm_apply])).mpr
      (congrArg Subtype.val hi)
  · exact ⟨.inr (.inr (.inr ((enumSix n d).symm v,i))),by simp only [rawToPosition,Equiv.apply_symm_apply]⟩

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
namespace HyperbolicObstruction.PictureSwitch.WalkPicture
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u v w z k t r
variable {S : Type v} {C : Type w} {W : Type z} {L : Type k} {V : Type t}
  {A : Type r} [AddCommMonoid A]
variable {T : WalkCellTarget S C W L V A} (P : WalkPicture.{u} T)

lemma free_sameface_not_opposite (hs : P.Simple) (hb : P.NoBigon)
    {x y : P.Dart} (hx : T.free (T.kind (P.index x)) = true)
    (hxy : P.pairing.face.SameCycle x y) : P.index y ≠ T.opposite (P.index x) := by
  intro hop
  have hy : T.free (T.kind (P.index y)) = true := by rw [hop,T.opposite_kind]; exact hx
  have h1 : P.pairing.face x = y := by
    apply P.simple_front hs (P.free_face hx) hxy.apply_left
    rw [hop,T.opposite_front]
    exact P.closed x
  have h2 : P.pairing.face y = x := by
    apply P.simple_front hs (P.free_face hy) hxy.symm.apply_left
    calc
      _ = T.back (P.index y) := P.closed y
      _ = _ := by rw [hop,T.opposite_back]
  exact hb x hx (by rw [h1,h2])

lemma frozen_sameface_not_opposite (B : FrozenTarget T) (hm : P.FrozenMapped B)
    {x y : P.Dart} (hx : T.free (T.kind (P.index x)) = false)
    (hxy : P.pairing.face.SameCycle x y) : P.index y ≠ T.opposite (P.index x) := by
  intro hop
  let x' : P.FrozenDart := ⟨x,hx⟩
  let y' : P.FrozenDart := ⟨y,P.opposite_frozen hx hop⟩
  have hh : P.frozenFace.SameCycle x' y' := hxy.subtypePerm
  have ht := semiconj_perm_sameCycle hm.commute hh
  change B.next.SameCycle (P.index x) (P.index y) at ht
  rw [hop,← B.reverse_eq] at ht
  exact B.opposite_cycle _ ht

lemma normalized_index_inj (hs : P.Simple) (B : FrozenTarget T) (hm : P.FrozenMapped B)
    {x y : P.Dart} (hxy : P.pairing.face.SameCycle x y)
    (he : P.index x = P.index y) : x = y := by
  cases hf : T.free (T.kind (P.index x)) with
  | true => exact P.simple_front hs hf hxy (congrArg T.front he)
  | false =>
    let x' : P.FrozenDart := ⟨x,hf⟩
    let y' : P.FrozenDart := ⟨y,by rw [← he]; exact hf⟩
    have hh : P.frozenFace.SameCycle x' y' := hxy.subtypePerm
    have h := hm.injective hh (show P.index x = P.index y from he)
    exact congrArg Subtype.val h

lemma normalized_sameface_not_opposite (hs : P.Simple) (hb : P.NoBigon)
    (B : FrozenTarget T) (hm : P.FrozenMapped B)
    {x y : P.Dart} (hxy : P.pairing.face.SameCycle x y) :
    P.index y ≠ T.opposite (P.index x) := by
  cases hf : T.free (T.kind (P.index x)) with
  | true => exact P.free_sameface_not_opposite hs hb hf hxy
  | false => exact P.frozen_sameface_not_opposite B hm hf hxy
end HyperbolicObstruction.PictureSwitch.WalkPicture

namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{u} (walkTarget n w d c hc f))

/-- Every individual source face uses each indexed letter position at most
once. For a top this uses simplicity AND absence of two-step polygons. -/
lemma raw_position_once_per_face (hs : P.Simple) (hb : P.NoBigon)
    (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    {x y : P.Dart} (hxy : P.pairing.face.SameCycle x y)
    (hx : isLetter n w (walkLabel n w d (P.index x)) = true)
    (hy : isLetter n w (walkLabel n w d (P.index y)) = true)
    (hp : rawPosition n w d (P.index x) = rawPosition n w d (P.index y)) : x = y := by
  have hcx := raw_step_cases n w d (P.index x) hx
  have hcy := raw_step_cases n w d (P.index y) hy
  rw [← hp] at hcy
  rcases hcx with hcx | hcx <;> rcases hcy with hcy | hcy
  · exact P.normalized_index_inj hs _ hm hxy (hcx.trans hcy.symm)
  · exact False.elim (P.normalized_sameface_not_opposite hs hb _ hm hxy (by
      change P.index y = walkOpposite n w d (P.index x)
      rw [hcx,hcy]))
  · exact False.elim (P.normalized_sameface_not_opposite hs hb _ hm hxy.symm (by
      change P.index x = walkOpposite n w d (P.index y)
      rw [hcx,hcy]))
  · exact P.normalized_index_inj hs _ hm hxy (hcx.trans hcy.symm)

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

lemma frozenCorner_start (g : FanTriangle n w) (o : Bool) :
    start n w (walkLabel n w d (frozenCorner n w d g o)) = .inr g.1 := by
  rw [frozenCorner_label]
  cases o <;> rfl

/-- The same indexed fan field occurs at most once at one normalized apex
instance, INCLUDING opposite triangle orientations. Opposite orientations
would force a canceling two-step vertex link. -/
lemma fan_field_once (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w))
    {x y : P.Dart} {g : FanTriangle n w} {o p : Bool}
    (hx : P.index x = frozenCorner n w d g o)
    (hy : P.index y = frozenCorner n w d g p)
    (hxy : P.pairing.vertex.SameCycle x y) : x = y := by
  have hax : isApex n w (start n w (walkLabel n w d (P.index x))) = true := by
    rw [hx,frozenCorner_start]; rfl
  by_cases hop : o = p
  · apply hrad x y hax hxy
    change walkLabel n w d (P.index x) = walkLabel n w d (P.index y)
    rw [hx,hy,hop]
  · have hprev : ∀ z : P.Dart, P.pairing.vertex.SameCycle (P.pairing.vertex⁻¹ z) z :=
      fun z => sameCycle_inv.mp (SameCycle.rfl (x := z)).apply_left
    have hp : p = !o := by cases o <;> cases p <;> simp_all
    have h1 : P.pairing.vertex⁻¹ x = y := by
      refine hrad _ _ ?_ ((hprev x).trans hxy) ?_
      · change isApex n w (start n w (walkLabel n w d (P.index (P.pairing.vertex⁻¹ x)))) = true
        rw [walk_start_link_constant n w d c hc f P (hprev x)]
        exact hax
      · change walkLabel n w d (P.index (P.pairing.vertex⁻¹ x)) = walkLabel n w d (P.index y)
        rw [walk_corner_incoming n w d c hc f P hm hx,hy,frozenCorner_label,hp]
        cases o <;> rfl
    have h2 : P.pairing.vertex⁻¹ y = x := by
      refine hrad _ _ ?_ ((hprev y).trans hxy.symm) ?_
      · change isApex n w (start n w (walkLabel n w d (P.index (P.pairing.vertex⁻¹ y)))) = true
        rw [walk_start_link_constant n w d c hc f P ((hprev y).trans hxy.symm)]
        exact hax
      · change walkLabel n w d (P.index (P.pairing.vertex⁻¹ y)) = walkLabel n w d (P.index x)
        rw [walk_corner_incoming n w d c hc f P hm hy,hx,frozenCorner_label,hp]
        cases o <;> rfl
    exact False.elim (walk_triangle_inverse_no_two n w d c hc f P hm hred hx
      (by rw [h1]; exact hy) (by rw [h1,h2]))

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

abbrev RawPositionSide (p : RawPosition n w d) := {x : P.Dart // select (P.faceClass x) = true ∧
  isLetter n w (walkLabel n w d (P.index x)) = true ∧ rawPosition n w d (P.index x) = p}
noncomputable instance (p : RawPosition n w d) : Fintype (RawPositionSide n w d c hc f P select p) :=
  Fintype.ofFinite _

abbrev KindFace (k : WalkKind n w d) := {F : P.Face // select F = true ∧ P.faceKind F = k}
noncomputable instance (k : WalkKind n w d) : Fintype (KindFace n w d c hc f P select k) :=
  Fintype.ofFinite _

lemma raw_kind (s : WalkStep n w d) : walkKind n w d s =
    walkKind n w d (rawRepresentative n w d (rawPosition n w d s)) := by
  rcases s with ⟨a,e⟩ | ⟨g,o,i⟩
  · rfl
  · rcases g with g | (q | q) <;> rfl

/-- Top loose fields and every decoration field occur at most once in each
selected source face of that occurrence. -/
lemma raw_multiplicity_le_faces (hs : P.Simple) (hb : P.NoBigon)
    (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f)) (p : RawPosition n w d) :
    Fintype.card (RawPositionSide n w d c hc f P select p) ≤
      Fintype.card (KindFace n w d c hc f P select (walkKind n w d (rawRepresentative n w d p))) := by
  let g : RawPositionSide n w d c hc f P select p →
      KindFace n w d c hc f P select (walkKind n w d (rawRepresentative n w d p)) := fun x =>
    ⟨P.faceClass x.val,x.property.1,by
      change walkKind n w d (P.index x.val) = _
      rw [raw_kind n w d (P.index x.val),x.property.2.2]⟩
  apply Fintype.card_le_of_injective g
  intro x y h
  apply Subtype.ext
  exact raw_position_once_per_face n w d c hc f P hs hb hm
    (P.faceClass_eq.mp (congrArg Subtype.val h)) x.property.2.1 y.property.2.1
    (x.property.2.2.trans y.property.2.2.symm)

lemma raw_fan_index {x : P.Dart} {g : FanTriangle n w}
    (hr : isLetter n w (walkLabel n w d (P.index x)) = true)
    (hp : rawPosition n w d (P.index x) = .inr (.inl g)) :
    ∃ o, P.index x = .inr ⟨.inl g,o,(1 : Fin 3)⟩ := by
  cases he : P.index x with
  | inl s => rw [he] at hp; cases hp
  | inr s =>
    rcases s with ⟨k,o,i⟩
    rcases k with h | (q | q)
    · rw [he] at hp hr
      have hg : h = g := Sum.inl.inj (Sum.inr.inj hp)
      have hi := fan_letter_index n w d h o i hr
      subst h; subst i
      exact ⟨o,rfl⟩
    · rw [he] at hp; cases hp
    · rw [he] at hp; cases hp

lemma raw_fan_previous (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    {x : P.Dart} {g : FanTriangle n w} {o : Bool}
    (hx : P.index x = .inr ⟨.inl g,o,(1 : Fin 3)⟩) :
    P.index (P.pairing.face⁻¹ x) = frozenCorner n w d g o := by
  rw [P.frozen_previous_index (walkFrozenTarget n w d c hc f) hm (by rw [hx]; rfl),hx]
  cases o <;> rfl

lemma raw_fan_previous_start (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    (g : FanTriangle n w) (x : RawPositionSide n w d c hc f P select (.inr (.inl g))) :
    start n w (walkLabel n w d (P.index (P.pairing.face⁻¹ x.val))) = .inr g.1 := by
  obtain ⟨o,ho⟩ := raw_fan_index n w d c hc f P x.property.2.1 x.property.2.2
  rw [raw_fan_previous n w d c hc f P hm ho,frozenCorner_start]

/-- A fan field's selected copies inject into the ACTUAL represented apex
instances, not into an assumed nominal collection of links. -/
lemma raw_fan_multiplicity_le (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w)) (g : FanTriangle n w) :
    Fintype.card (RawPositionSide n w d c hc f P select (.inr (.inl g))) ≤
      Fintype.card (ApexInstance n w d c hc f P select g.1) := by
  let j : RawPositionSide n w d c hc f P select (.inr (.inl g)) →
      ApexInstance n w d c hc f P select g.1 := fun x =>
    apexInstanceAt n w d c hc f P select g.1 (P.pairing.face⁻¹ x.val)
      (by rw [P.faceClass_previous]; exact x.property.1)
      (raw_fan_previous_start n w d c hc f P select hm g x)
  apply Fintype.card_le_of_injective j
  intro x y h
  obtain ⟨o,ho⟩ := raw_fan_index n w d c hc f P x.property.2.1 x.property.2.2
  obtain ⟨p,hp⟩ := raw_fan_index n w d c hc f P y.property.2.1 y.property.2.2
  have hv : P.vertexClass (P.pairing.face⁻¹ x.val) = P.vertexClass (P.pairing.face⁻¹ y.val) :=
    congrArg Subtype.val h
  have hh := fan_field_once n w d c hc f P hm hred hrad
    (raw_fan_previous n w d c hc f P hm ho) (raw_fan_previous n w d c hc f P hm hp)
    (P.vertexClass_eq.mp hv)
  exact Subtype.ext ((P.pairing.face⁻¹).injective hh)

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
namespace HyperbolicObstruction.PictureSwitch.PolygonTarget.Boundary
open Equiv Equiv.Perm
variable {C L V : Type*} (B : Boundary C L V)
lemma side_sameCycle (c : C) (o : Bool) (i j : Fin (B.size c)) :
    B.next.SameCycle ⟨c,o,i⟩ ⟨c,o,j⟩ := by
  have hr : (finRotate (B.size c)).SameCycle i j := by
    by_cases hh : 2 ≤ B.size c
    · apply (isCycle_finRotate_of_le hh).sameCycle
      · exact mem_support.mp (by rw [support_finRotate_of_le hh]; exact Finset.mem_univ i)
      · exact mem_support.mp (by rw [support_finRotate_of_le hh]; exact Finset.mem_univ j)
    · have hij : i = j := Fin.ext (by omega)
      exact hij.sameCycle _
  cases o
  · apply sameCycle_inv.mp
    apply semiconj_perm_sameCycle (f := finRotate (B.size c))
      (j := fun i => (⟨c,false,i⟩ : B.Side)) _ hr
    intro i
    rfl
  · apply semiconj_perm_sameCycle (f := finRotate (B.size c))
      (j := fun i => (⟨c,true,i⟩ : B.Side)) _ hr
    intro i
    rfl
end HyperbolicObstruction.PictureSwitch.PolygonTarget.Boundary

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

lemma frozen_side_exists (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    {x : P.Dart} {k : FrozenCell n w d} {o : Bool} {i : Fin ((frozenBoundary n w d).size k)}
    (hx : P.index x = .inr ⟨k,o,i⟩) (j : Fin ((frozenBoundary n w d).size k)) :
    ∃ y, P.pairing.face.SameCycle x y ∧ P.index y = .inr ⟨k,o,j⟩ := by
  let x' : P.FrozenDart := ⟨x,by rw [hx]; rfl⟩
  have hh : (walkFrozenTarget n w d c hc f).next.SameCycle (P.index x) (.inr ⟨k,o,j⟩) := by
    rw [hx]
    apply semiconj_perm_sameCycle (f := (frozenBoundary n w d).next)
      (j := Sum.inr) (fun s => rfl) ((frozenBoundary n w d).side_sameCycle k o i j)
  obtain ⟨y,hy,he⟩ := hm.orbit_surjective x' hh
  exact ⟨y.val,sameCycle_subtypePerm.mp hy,he⟩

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

namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

lemma squareSide_field (q : Square n w) (i : Fin 4) :
    (squareSide n w q i).1 = .inl ((q.2.val (squareField q.1 i)).1) := by
  fin_cases i <;>
    simp only [squareSide,letterDart,stepLetter,apply_ite,inverseLetter]
  all_goals simp [extendRow,squareField,rowSupport,squareSupport,MasterGraph.first,MasterGraph.second]
  all_goals split_ifs <;> rfl

lemma square_value_congr {q q' : Square n w} (h : q = q') (v : Field)
    (h1 : v ∈ rowSupport (.inr (.inr q.1))) (h2 : v ∈ rowSupport (.inr (.inr q'.1))) :
    q.2.val ⟨v,h1⟩ = q'.2.val ⟨v,h2⟩ := by
  cases h
  rfl

lemma representative_value (p : RawPosition n w d) :
    (walkLabel n w d (rawRepresentative n w d p)).1 =
      .inl ((occurrenceValues n w d (rawToPosition n w d p)).1) := by
  rcases p with a | (⟨b,e⟩ | (⟨q,i⟩ | ⟨q,i⟩))
  · change Sum.inl (a.val loose).1 = _
    simp only [rawToPosition,occurrenceValues,Equiv.symm_apply_apply]
  · change Sum.inl ((fanLetter n w ⟨b,e⟩).1) = _
    simp only [rawToPosition,occurrenceValues]
    apply congrArg Sum.inl
    apply congrArg Prod.fst
    exact fan_value_congr n w (Equiv.symm_apply_apply (enumFan n w) b).symm e.val _ _
  · change (squareSide n w q i).1 = _
    rw [squareSide_field]
    simp only [rawToPosition,occurrenceValues]
    apply congrArg Sum.inl
    apply congrArg Prod.fst
    exact square_value_congr n w ((enumSquare n w).symm_apply_apply q).symm _ _ _
  · change Sum.inl (q.val i).1 = _
    simp only [rawToPosition,occurrenceValues,Equiv.symm_apply_apply]

/-- Contact labels are compared only after forgetting orientation. Equal
unsigned labels are not used to identify distinct indexed positions. -/
lemma raw_label_value (s : WalkStep n w d) (hr : isLetter n w (walkLabel n w d s) = true) :
    (walkLabel n w d s).1 =
      .inl ((occurrenceValues n w d (rawToPosition n w d (rawPosition n w d s))).1) := by
  rcases raw_step_cases n w d s hr with h | h
  · conv_lhs => rw [h]
    exact representative_value n w d _
  · conv_lhs => rw [h,walkOpposite_label]
    exact representative_value n w d _

end HyperbolicObstruction.ConeSkeleton
end

end OAI

end
end

section

@[expose] public section


namespace OAI

noncomputable section
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)

def exceptionalMacro : MacroGraph.graph.Dart :=
  ⟨(MacroGraph.point 3,MacroGraph.exceptional),rfl⟩

lemma macro_exceptional_port (a : Top n w) (e : MacroGraph.graph.Dart)
    (ha : isApex n w (start n w (macroStep n w a e.adj)) = true)
    (hp : dartPart n w (macroStep n w a e.adj) = false) : e = exceptionalMacro := by
  have ha := (congrArg (isApex n w) (macroStep_start n w a e.adj)).symm.trans ha
  rcases e with ⟨⟨u,v⟩,h⟩
  rcases u with ((i|l)|⟨⟩)
  · rcases v with ((j|m)|⟨⟩)
    · cases h
    · cases hp
    · have hi : i = 3 := h
      subst i
      rfl
  · cases ha
  · cases ha

lemma exceptional_successor (e : MacroGraph.graph.Dart) (hf : e.fst = MacroGraph.exceptional)
    (hn : e ≠ exceptionalMacro.symm) : e = looseMacro := by
  rcases e with ⟨⟨u,v⟩,h⟩
  change u = MacroGraph.exceptional at hf
  subst u
  rcases v with ((i|l)|⟨⟩)
  · have hi : i = 3 := h
    subst i
    exact False.elim (hn rfl)
  · have hl : l = 4 := h
    subst l
    rfl
  · cases h

lemma exceptional_predecessor (e : MacroGraph.graph.Dart) (hf : e.snd = MacroGraph.exceptional)
    (hn : e ≠ exceptionalMacro) : e = looseMacro.symm := by
  have hh := exceptional_successor e.symm hf (fun he => hn (by
    have ht := congrArg SimpleGraph.Dart.symm he
    exact ht))
  exact congrArg SimpleGraph.Dart.symm hh

universe u
variable (d : (Fin 6 → Alphabet n) → Bool)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{u} (walkTarget n w d c hc f))

lemma exceptional_next (hs : P.Simple) (hb : P.NoBigon)
    {x : P.Dart} {a : Top n w} (hx : P.index x = .inl (a,exceptionalMacro)) :
    P.index (P.pairing.face x) = .inl (a,looseMacro) := by
  obtain ⟨e,he⟩ := same_top_face n w d c hc f P hx (SameCycle.rfl.apply_right)
  have hh := P.closed x
  change walkFront n w d (P.index (P.pairing.face x)) = walkBack n w d (P.index x) at hh
  rw [he,hx] at hh
  have hf : e.fst = MacroGraph.exceptional := congrArg Prod.snd (Sum.inl.inj hh)
  have hn : e ≠ exceptionalMacro.symm := by
    intro hh
    apply P.free_sameface_not_opposite hs hb (x := x) (y := P.pairing.face x) (by rw [hx]; rfl)
      (SameCycle.rfl.apply_right)
    change P.index (P.pairing.face x) = walkOpposite n w d (P.index x)
    rw [he,hx,hh]; rfl
  rw [he,exceptional_successor e hf hn]

lemma exceptional_previous (hs : P.Simple) (hb : P.NoBigon)
    {x : P.Dart} {a : Top n w} (hx : P.index x = .inl (a,exceptionalMacro.symm)) :
    P.index (P.pairing.face⁻¹ x) = .inl (a,looseMacro.symm) := by
  have hxy : P.pairing.face.SameCycle x (P.pairing.face⁻¹ x) :=
    sameCycle_inv.mp (SameCycle.rfl.apply_right)
  obtain ⟨e,he⟩ := same_top_face n w d c hc f P hx hxy
  have hh := P.closed (P.pairing.face⁻¹ x)
  rw [Perm.inv_def,apply_symm_apply] at hh
  change walkFront n w d (P.index x) = walkBack n w d (P.index (P.pairing.face⁻¹ x)) at hh
  rw [he,hx] at hh
  have hf : e.snd = MacroGraph.exceptional := (congrArg Prod.snd (Sum.inl.inj hh)).symm
  have hn : e ≠ exceptionalMacro := by
    intro hh
    apply P.free_sameface_not_opposite hs hb (x := x) (y := P.pairing.face⁻¹ x) (by rw [hx]; rfl) hxy
    change P.index (P.pairing.face⁻¹ x) = walkOpposite n w d (P.index x)
    rw [he,hx,hh]; rfl
  rw [he,exceptional_predecessor e hf hn]

end HyperbolicObstruction.ConeSkeleton
end

end OAI

end
end

section

@[expose] public section


namespace OAI

noncomputable section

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
variable (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))

include hm in
lemma frozenFaceSide_exists (k : FrozenCell n w d)
    (F : KindFace n w d c hc f P select (.inr k)) (j : Fin ((frozenBoundary n w d).size k)) :
    ∃ y, P.faceClass y = F.val ∧ ∃ o, P.index y = .inr ⟨k,o,j⟩ := by
  have ho := P.faceClass_out F.val
  have hk : walkKind n w d (P.index F.val.out) = .inr k := by
    change P.faceKind (P.faceClass F.val.out) = _
    rw [ho]
    exact F.property.2
  obtain ⟨o,i,hi⟩ : ∃ (o : Bool) (i : Fin ((frozenBoundary n w d).size k)),
      P.index F.val.out = .inr ⟨k,o,i⟩ := by
    cases h : P.index F.val.out with
    | inl a => rw [h] at hk; cases hk
    | inr s =>
      rcases s with ⟨k',o,i⟩
      have hh : k' = k := Sum.inr.inj (by simpa only [h,walkKind] using hk)
      subst k'
      exact ⟨o,i,rfl⟩
  obtain ⟨y,hy,he⟩ := frozen_side_exists n w d c hc f P hm hi j
  exact ⟨y,((P.faceClass_eq).mpr hy).symm.trans ho,o,he⟩

def frozenFaceDart (k : FrozenCell n w d)
    (F : KindFace n w d c hc f P select (.inr k)) (j : Fin ((frozenBoundary n w d).size k)) : P.Dart :=
  (frozenFaceSide_exists n w d c hc f P select hm k F j).choose
lemma frozenFaceDart_face (k : FrozenCell n w d)
    (F : KindFace n w d c hc f P select (.inr k)) (j : Fin ((frozenBoundary n w d).size k)) :
    P.faceClass (frozenFaceDart n w d c hc f P select hm k F j) = F.val :=
  (frozenFaceSide_exists n w d c hc f P select hm k F j).choose_spec.1
lemma frozenFaceDart_index (k : FrozenCell n w d)
    (F : KindFace n w d c hc f P select (.inr k)) (j : Fin ((frozenBoundary n w d).size k)) :
    ∃ o, P.index (frozenFaceDart n w d c hc f P select hm k F j) = .inr ⟨k,o,j⟩ :=
  (frozenFaceSide_exists n w d c hc f P select hm k F j).choose_spec.2
lemma frozenFaceDart_selected (k : FrozenCell n w d)
    (F : KindFace n w d c hc f P select (.inr k)) (j : Fin ((frozenBoundary n w d).size k)) :
    select (P.faceClass (frozenFaceDart n w d c hc f P select hm k F j)) = true := by
  rw [frozenFaceDart_face]
  exact F.property.1

lemma frozenFaceDart_injective (k : FrozenCell n w d) : Function.Injective
    (fun p : KindFace n w d c hc f P select (.inr k) × Fin ((frozenBoundary n w d).size k) =>
      frozenFaceDart n w d c hc f P select hm k p.1 p.2) := by
  intro p q h
  apply Prod.ext
  · apply Subtype.ext
    have hf := congrArg P.faceClass h
    simpa only [frozenFaceDart_face] using hf
  · obtain ⟨o,ho⟩ := frozenFaceDart_index n w d c hc f P select hm k p.1 p.2
    obtain ⟨o',ho'⟩ := frozenFaceDart_index n w d c hc f P select hm k q.1 q.2
    have hh := congrArg P.index h
    rw [ho,ho'] at hh
    have he : (o, p.2) = (o', q.2) := eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj hh)).2
    exact congrArg (fun t : Bool × Fin ((frozenBoundary n w d).size k) => t.2) he

end HyperbolicObstruction.ConeSkeleton
end

end OAI

end
end

section

@[expose] public section


namespace OAI

noncomputable section

namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

/-- The actual oriented macro edge in the indexed attaching polygon. -/
def topDart (a : TopPolygon n w) (i : Fin a.2.2.val.length) : MacroGraph.graph.Dart :=
  ⟨(a.2.2.val.getVert i.val,
    a.2.2.val.getVert ((finRotate a.2.2.val.length) i).val),
    (MacroGraph.ofCycle a.2.2.val a.2.2.property).adjacent i⟩

/-- Forget only the choice of simple circuit surrounding a top step.
Frozen fan/decorative cell identities and all their positions are retained. -/
def cellWalkStep : (boundary n w d).Side → WalkStep n w d
  | ⟨.inl a,b,i⟩ => .inr ⟨.inl a,b,i⟩
  | ⟨.inr (.inl a),b,i⟩ => .inl (a.1,if b then topDart n w a i else (topDart n w a i).symm)
  | ⟨.inr (.inr a),b,i⟩ => .inr ⟨.inr a,b,i⟩

lemma cellWalkStep_label (s : (boundary n w d).Side) :
    walkLabel n w d (cellWalkStep n w d s) = (boundary n w d).sideLabel s := by
  rcases s with ⟨a,b,i⟩
  rcases a with a | (a | a)
  · rfl
  · cases b with
    | false => exact macroStep_reverse n w a.1 _
    | true => rfl
  · rfl

lemma cellWalkStep_kind (s : (boundary n w d).Side) :
    walkKind n w d (cellWalkStep n w d ((boundary n w d).next s)) =
      walkKind n w d (cellWalkStep n w d s) := by
  rcases s with ⟨a,b,i⟩
  rcases a with a | (a | a) <;> rfl

lemma cellWalkStep_closed (s : (boundary n w d).Side) :
    walkFront n w d (cellWalkStep n w d ((boundary n w d).next s)) =
      walkBack n w d (cellWalkStep n w d s) := by
  rcases s with ⟨a,b,i⟩
  rcases a with a | (a | a)
  · exact congrArg Sum.inr ((frozenBoundary n w d).next_start ⟨.inl a,b,i⟩)
  · cases b with
    | false =>
      change Sum.inl (a.1,a.2.2.val.getVert
        ((finRotate a.2.2.val.length) ((finRotate a.2.2.val.length)⁻¹ i)).val) =
          Sum.inl (a.1,a.2.2.val.getVert i.val)
      change Fin a.2.2.val.length at i
      rw [Perm.inv_def,Equiv.apply_symm_apply]
    | true => rfl
  · exact congrArg Sum.inr ((frozenBoundary n w d).next_start ⟨.inr a,b,i⟩)

lemma cellWalkStep_frozen_next (s : (boundary n w d).Side)
    (h : walkFree n w d (walkKind n w d (cellWalkStep n w d s)) = false) :
    cellWalkStep n w d ((boundary n w d).next s) =
      (Equiv.sumCongr (1 : Perm (Top n w × MacroGraph.graph.Dart)) (frozenBoundary n w d).next)
        (cellWalkStep n w d s) := by
  rcases s with ⟨a,b,i⟩
  rcases a with a | (a | a)
  · rfl
  · cases h
  · rfl

lemma cellWalkStep_frozen_inj {s t : (boundary n w d).Side}
    (h : walkFree n w d (walkKind n w d (cellWalkStep n w d s)) = false)
    (he : cellWalkStep n w d s = cellWalkStep n w d t) : s = t := by
  rcases s with ⟨a,b,i⟩
  rcases t with ⟨a',b',i'⟩
  rcases a with a | (a | a)
  · rcases a' with a' | (a' | a')
    · have hh := Sum.inr.inj he
      have ha : a = a' := Sum.inl.inj (Sigma.mk.inj hh).1
      subst a'
      have hi := eq_of_heq (Sigma.mk.inj hh).2
      cases hi
      rfl
    · cases he
    · have hh := (Sigma.mk.inj (Sum.inr.inj he)).1
      cases hh
  · cases h
  · rcases a' with a' | (a' | a')
    · have hh := (Sigma.mk.inj (Sum.inr.inj he)).1
      cases hh
    · cases he
    · have hh := Sum.inr.inj he
      have ha : a = a' := Sum.inr.inj (Sigma.mk.inj hh).1
      subst a'
      have hi := eq_of_heq (Sigma.mk.inj hh).2
      cases hi
      rfl

variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (weight : Cell n w d → A)
universe u
variable (P : CellPicture.{u} (target n w d weight))



end HyperbolicObstruction.ConeSkeleton
end

end OAI

end
end

section

@[expose] public section


namespace OAI

noncomputable section

namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → Dart n w)
  (closed : ∀ i, start n w (word (finRotate ell i)) = start n w (rev n w (word i)))
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)

abbrev OutsideCellSide := ((boundary n w d).withOutside ell hell word closed).Side
abbrev exteriorWalkTarget := (walkTarget n w d c hc f).withExterior ell hell word closed
abbrev exteriorWalkFrozen := (walkTarget n w d c hc f).exteriorFrozen ell hell word closed
  (walkFrozenTarget n w d c hc f)

def exteriorCellStep : OutsideCellSide n w d ell hell word closed →
    (WalkStep n w d ⊕ (walkTarget n w d c hc f).ExteriorSide ell hell word closed)
  | ⟨.inl a,b,i⟩ => .inl (cellWalkStep n w d ⟨a,b,i⟩)
  | ⟨.inr a,b,i⟩ => .inr ⟨a,b,i⟩

lemma exteriorCellStep_label (s : OutsideCellSide n w d ell hell word closed) :
    (exteriorWalkTarget n w d ell hell word closed c hc f).label
      (exteriorCellStep n w d ell hell word closed c hc f s) =
      ((boundary n w d).withOutside ell hell word closed).sideLabel s := by
  rcases s with ⟨a,b,i⟩
  rcases a with a | a
  · exact cellWalkStep_label n w d ⟨a,b,i⟩
  · rfl

lemma exteriorCellStep_kind (s : OutsideCellSide n w d ell hell word closed) :
    (exteriorWalkTarget n w d ell hell word closed c hc f).kind
      (exteriorCellStep n w d ell hell word closed c hc f
        (((boundary n w d).withOutside ell hell word closed).next s)) =
    (exteriorWalkTarget n w d ell hell word closed c hc f).kind
      (exteriorCellStep n w d ell hell word closed c hc f s) := by
  rcases s with ⟨a,b,i⟩
  rcases a with a | a
  · exact congrArg Sum.inl (cellWalkStep_kind n w d ⟨a,b,i⟩)
  · rfl

lemma exteriorCellStep_closed (s : OutsideCellSide n w d ell hell word closed) :
    (exteriorWalkTarget n w d ell hell word closed c hc f).front
      (exteriorCellStep n w d ell hell word closed c hc f
        (((boundary n w d).withOutside ell hell word closed).next s)) =
    (exteriorWalkTarget n w d ell hell word closed c hc f).back
      (exteriorCellStep n w d ell hell word closed c hc f s) := by
  rcases s with ⟨a,b,i⟩
  rcases a with a | a
  · exact congrArg Sum.inl (cellWalkStep_closed n w d ⟨a,b,i⟩)
  · exact congrArg Sum.inr
      (((walkTarget n w d c hc f).exteriorBoundary ell hell word closed).next_start ⟨a,b,i⟩)

lemma exteriorCellStep_frozen_next (s : OutsideCellSide n w d ell hell word closed)
    (h : (exteriorWalkTarget n w d ell hell word closed c hc f).free
      ((exteriorWalkTarget n w d ell hell word closed c hc f).kind
        (exteriorCellStep n w d ell hell word closed c hc f s)) = false) :
    exteriorCellStep n w d ell hell word closed c hc f
      (((boundary n w d).withOutside ell hell word closed).next s) =
    (exteriorWalkFrozen n w d ell hell word closed c hc f).next
      (exteriorCellStep n w d ell hell word closed c hc f s) := by
  rcases s with ⟨a,b,i⟩
  rcases a with a | a
  · exact congrArg Sum.inl (cellWalkStep_frozen_next n w d ⟨a,b,i⟩ h)
  · rfl

lemma exteriorCellStep_frozen_inj {s t : OutsideCellSide n w d ell hell word closed}
    (h : (exteriorWalkTarget n w d ell hell word closed c hc f).free
      ((exteriorWalkTarget n w d ell hell word closed c hc f).kind
        (exteriorCellStep n w d ell hell word closed c hc f s)) = false)
    (he : exteriorCellStep n w d ell hell word closed c hc f s =
      exteriorCellStep n w d ell hell word closed c hc f t) : s = t := by
  rcases s with ⟨a,b,i⟩
  rcases t with ⟨a',b',i'⟩
  rcases a with a | a <;> rcases a' with a' | a'
  · have hh := cellWalkStep_frozen_inj n w d h (Sum.inl.inj he)
    have ha := (Sigma.mk.inj hh).1
    subst a'
    have hi := eq_of_heq (Sigma.mk.inj hh).2
    cases hi
    rfl
  · cases he
  · cases he
  · have hh := Sum.inr.inj he
    have ha := (Sigma.mk.inj hh).1
    subst a'
    have hi := eq_of_heq (Sigma.mk.inj hh).2
    cases hi
    rfl

variable (weight : Cell n w d → A)
abbrev exteriorCellTarget := (boundary n w d).outsideTarget ell hell word closed weight
  (isApex n w) (radial n w)
universe u
variable (P : CellPicture.{u} (exteriorCellTarget n w d ell hell word closed weight))

/-- Transfer keeps the raw diagram and arbitrary outside word literally,
while opening top polygon steps to the checked cone surgeries. -/
def exteriorCellToWalk : WalkPicture.{u} (exteriorWalkTarget n w d ell hell word closed c hc f) where
  Dart := P.Dart
  pairing := P.pairing
  index := exteriorCellStep n w d ell hell word closed c hc f ∘ P.index
  closed := by
    intro x
    change (exteriorWalkTarget n w d ell hell word closed c hc f).front
      (exteriorCellStep n w d ell hell word closed c hc f (P.index (P.pairing.face x))) = _
    rw [P.mapped.commute]
    exact exteriorCellStep_closed n w d ell hell word closed c hc f _
  kind := by
    intro x
    change (exteriorWalkTarget n w d ell hell word closed c hc f).kind
      (exteriorCellStep n w d ell hell word closed c hc f (P.index (P.pairing.face x))) = _
    rw [P.mapped.commute]
    exact exteriorCellStep_kind n w d ell hell word closed c hc f _
  paired := by
    intro x
    change (exteriorWalkTarget n w d ell hell word closed c hc f).label
      (exteriorCellStep n w d ell hell word closed c hc f (P.index (P.pairing.edge x))) =
      rev n w ((exteriorWalkTarget n w d ell hell word closed c hc f).label
        (exteriorCellStep n w d ell hell word closed c hc f (P.index x)))
    rw [exteriorCellStep_label,exteriorCellStep_label]
    exact P.respects.2 x
  genusZero := P.genusZero

lemma exteriorCellToWalk_frozen :
    (exteriorCellToWalk n w d ell hell word closed c hc f weight P).FrozenMapped
      (exteriorWalkFrozen n w d ell hell word closed c hc f) := by
  constructor
  · intro x
    exact (congrArg (exteriorCellStep n w d ell hell word closed c hc f)
      (P.mapped.commute x.val)).trans
      (exteriorCellStep_frozen_next n w d ell hell word closed c hc f _ x.property)
  · intro x y hxy he
    apply Subtype.ext
    apply P.mapped.injective
    · exact semiconj_perm_sameCycle
        (j := fun x : (exteriorCellToWalk n w d ell hell word closed c hc f weight P).FrozenDart => (x.val : P.Dart))
        (t := P.pairing.face) (fun _ => rfl) hxy
    · exact exteriorCellStep_frozen_inj n w d ell hell word closed c hc f x.property he

lemma exteriorCellToWalk_tag (xs : List P.Dart)
    (hp : ∀ x, (boundary n w d).outsideTag ell hell word closed (P.index x) =
      if x ∈ xs then some true else none) :
    ∀ x s, (exteriorCellToWalk n w d ell hell word closed c hc f weight P).index x = .inr s →
      s.2.1 = true := by
  intro x s he
  have hx := hp x
  cases hxi : P.index x with
  | mk a bi =>
    rcases bi with ⟨b,i⟩
    cases a with
    | inl a =>
      change exteriorCellStep n w d ell hell word closed c hc f (P.index x) = _ at he
      rw [hxi] at he
      cases he
    | inr a =>
      change exteriorCellStep n w d ell hell word closed c hc f (P.index x) = _ at he
      rw [hxi] at he
      have hs : (⟨a,b,i⟩ : (walkTarget n w d c hc f).ExteriorSide ell hell word closed) = s := Sum.inr.inj he
      rw [← hs]
      rw [hxi] at hx
      change some b = _ at hx
      split_ifs at hx with hm
      · exact Option.some.inj hx

end HyperbolicObstruction.ConeSkeleton
end

end OAI

end
end

section

@[expose] public section


namespace OAI

noncomputable section

namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → Dart n w)
  (closed : ∀ i, start n w (word (finRotate ell i)) = start n w (rev n w (word i)))
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)

lemma exteriorCellToWalk_exterior_iff
    (weight : Cell n w d → A)
    (P : CellPicture (exteriorCellTarget n w d ell hell word closed weight))
    (xs : List P.Dart)
    (hp : ∀ x, (boundary n w d).outsideTag ell hell word closed (P.index x) =
      if x ∈ xs then some true else none) :
    ∀ x, (walkTarget n w d c hc f).isExterior ell hell word closed
      ((exteriorCellToWalk n w d ell hell word closed c hc f weight P).index x) ↔ x ∈ xs := by
  intro x
  have ht : (walkTarget n w d c hc f).isExterior ell hell word closed
      ((exteriorCellToWalk n w d ell hell word closed c hc f weight P).index x) ↔
      (boundary n w d).outsideTag ell hell word closed (P.index x) ≠ none := by
    rcases hxi : P.index x with ⟨a,b,i⟩
    cases a with
    | inl a =>
      change (walkTarget n w d c hc f).isExterior ell hell word closed
        (exteriorCellStep n w d ell hell word closed c hc f (P.index x)) ↔ _
      rw [hxi]
      simp only [exteriorCellStep,WalkCellTarget.isExterior,Sum.elim_inl,
        PolygonTarget.Boundary.outsideTag,ne_eq,not_true_eq_false]
    | inr a =>
      change (walkTarget n w d c hc f).isExterior ell hell word closed
        (exteriorCellStep n w d ell hell word closed c hc f (P.index x)) ↔ _
      rw [hxi]
      simp only [exteriorCellStep,WalkCellTarget.isExterior,Sum.elim_inr,
        PolygonTarget.Boundary.outsideTag,ne_eq,Option.some_ne_none,not_false_eq_true]
  refine ht.trans ⟨?_, ?_⟩
  · intro h
    by_contra hnot
    exact h ((hp x).trans (if_neg hnot))
  · intro h he
    exact (Option.some_ne_none true) (((hp x).trans (if_pos h)).symm.trans he)

/-- Disk producer for the finite polygonal cone target:
a nonempty closed literal nullword has a genus-zero mixed picture in the
full normal form, with all outside positions and labels preserved. No
existence of a disk diagram, normal form, or boundary matching is assumed. -/
theorem nullWord_normal_picture
    (h : PresentedGroup.mk (FreeGroup.mk '' Set.range (boundary n w d).attachingWord)
      (FreeGroup.mk (List.ofFn word)) = 1) :
    ∃ (Q : WalkPicture.{0} (exteriorWalkTarget n w d ell hell word closed c hc f))
      (xs : List Q.Dart),
      Q.FrozenMapped (exteriorWalkFrozen n w d ell hell word closed c hc f) ∧
      Q.Simple ∧ Q.NoBigon ∧ Q.FullyReduced ∧ Q.RadialInjective (isApex n w) ∧
      IsBoundary Q.pairing.face xs ∧
      xs.map ((exteriorWalkTarget n w d ell hell word closed c hc f).label ∘ Q.index) = List.ofFn word ∧
      (∀ x, (walkTarget n w d c hc f).isExterior ell hell word closed (Q.index x) ↔ x ∈ xs) ∧
      (∀ x s, Q.index x = .inr s → s.2.1 = true) := by
  let wt : Cell n w d → A := fun _ => 0
  obtain ⟨P,xs,hb,hl,ht⟩ := (boundary n w d).nullWord_picture ell hell word closed wt
    (isApex n w) (radial n w) rfl h
  let P' := exteriorCellToWalk n w d ell hell word closed c hc f wt P
  have hm := exteriorCellToWalk_frozen n w d ell hell word closed c hc f wt P
  have hp := exteriorCellToWalk_tag n w d ell hell word closed c hc f wt P xs ht
  have hk := exteriorCellToWalk_exterior_iff n w d ell hell word closed c hc f wt P xs ht
  obtain ⟨Q,⟨hr⟩,hqm,hqs,hqb,hqr,hqa,hchain⟩ :=
    (walkTarget n w d c hc f).normalize_exterior ell hell word closed
      (walkFrozenTarget n w d c hc f) P' hm hp (isApex n w) (radial n w)
  obtain ⟨ys,hy,he,hword,hkeep⟩ := hr.boundary
    ((walkTarget n w d c hc f).exterior_frozen ell hell word closed) xs hb hk
  refine ⟨Q,ys,hqm,hqs,hqb,hqr,hqa,hy,?_,hkeep,?_⟩
  · rw [hword]
    have hv : (exteriorWalkTarget n w d ell hell word closed c hc f).label ∘ P'.index =
        (exteriorCellTarget n w d ell hell word closed wt).edge ∘ P.index := by
      funext x
      exact exteriorCellStep_label n w d ell hell word closed c hc f _
    rw [hv]
    exact hl
  · intro x s hx
    apply hp (hr.map x) s
    rw [← hr.index]
    exact hx

end HyperbolicObstruction.ConeSkeleton
end

end OAI

end
end

section

@[expose] public section


namespace OAI

section


/-! Counting one selected position on each actual indexed face. -/
noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D S A : Type*} [Fintype D] [DecidableEq D] [AddCommMonoid A]

omit [DecidableEq D] in
lemma faceChain_eq_selected (f : Perm D) (w : D → A) (hw : ∀ x, w (f x) = w x)
    (p : D → Prop) (hp : ∀ a, ∃! b, f.SameCycle a b ∧ p b) :
    faceChain f w hw = ∑ x : Subtype p, w x.val := by
  let j : Subtype p → Quotient (SameCycle.setoid f) := fun x => Quotient.mk _ x.val
  have hj : Function.Bijective j := by
    constructor
    · intro x y he
      have hxy : f.SameCycle x.val y.val := Quotient.exact he
      obtain ⟨b,hb,hub⟩ := hp x.val
      exact Subtype.ext ((hub x.val ⟨SameCycle.rfl,x.property⟩).trans
        (hub y.val ⟨hxy,y.property⟩).symm)
    · intro q
      induction q using Quotient.inductionOn with | h a =>
        obtain ⟨b,hb,_⟩ := hp a
        exact ⟨⟨b,hb.2⟩,Quotient.sound hb.1.symm⟩
  let e := Equiv.ofBijective j hj
  unfold faceChain classSum
  exact (Fintype.sum_equiv e (fun x : Subtype p => w x.val) _ (fun x => rfl)).symm

omit [DecidableEq D] in
lemma faceChain_eq_ite (f : Perm D) (w : D → A) (hw : ∀ x, w (f x) = w x)
    (p : D → Prop) (hp : ∀ a, ∃! b, f.SameCycle a b ∧ p b) :
    faceChain f w hw = ∑ x : D, if p x then w x else 0 := by
  rw [faceChain_eq_selected f w hw p hp]
  exact HyperbolicObstruction.sum_subtype_eq_ite p w

omit [Fintype D] [DecidableEq D] in
lemma IndexedFaceMap.selected (f : Perm D) (t : Perm S) (j : D → S)
    (hm : IndexedFaceMap f t j) (p : S → Prop)
    (hp : ∀ s, ∃! z, t.SameCycle s z ∧ p z) :
    ∀ a, ∃! b, f.SameCycle a b ∧ p (j b) := by
  intro a
  obtain ⟨s,hs,hus⟩ := hp (j a)
  obtain ⟨b,hb,hjb⟩ := hm.orbit_surjective a hs.1
  refine ⟨b,⟨hb,hjb ▸ hs.2⟩,?_⟩
  intro y hy
  have hys := hus (j y) ⟨semiconj_perm_sameCycle hm.commute hy.1,hy.2⟩
  exact hm.injective (hy.1.symm.trans hb) (hys.trans hjb.symm)

namespace PolygonTarget.Boundary
variable {C L V : Type*} (B : Boundary C L V)

lemma cell_cycle {s t : B.Side} (h : B.next.SameCycle s t) : s.1 = t.1 := by
  exact sameCycle_one.mp (semiconj_perm_sameCycle
    (t := (1 : Perm C)) (j := fun s : B.Side => s.1) (fun _ => rfl) h)

lemma marked_unique (mark : ∀ c, Fin (B.size c)) (s : B.Side) :
    ∃! t : B.Side, B.next.SameCycle s t ∧ t.2.2 = mark t.1 := by
  rcases s with ⟨c,b,i⟩
  refine ⟨⟨c,b,mark c⟩,⟨B.side_sameCycle c b i (mark c),rfl⟩,?_⟩
  rintro ⟨a,z,j⟩ ⟨hh,hj⟩
  have ha := B.cell_cycle hh
  have hz := B.orientation_cycle hh
  dsimp at ha hz hj
  subst a; subst z; subst j
  rfl
end PolygonTarget.Boundary
end HyperbolicObstruction.PictureSwitch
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

noncomputable section

namespace HyperbolicObstruction.WordPictures.WordPicture
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {C E V : Type*} {R : Set (Word E)}
  {B : PolygonTarget.Boundary C (E × Bool) V} {P : WordPicture R []}
namespace Indexing
variable (I : Indexing B P)

lemma closed_index_exists (x : P.Dart) : ∃ s, I.index x = some s := by
  have hout : P.outside = [] := List.map_eq_nil_iff.mp P.word
  cases hx : I.index x with
  | none => have hh := (I.outside x).mp hx; simp [hout] at hh
  | some s => exact ⟨s,rfl⟩

def closedIndex (x : P.Dart) : B.Side := (I.closed_index_exists x).choose
lemma closedIndex_spec (x : P.Dart) : I.index x = some (I.closedIndex x) :=
  (I.closed_index_exists x).choose_spec

lemma closed_mapped : IndexedFaceMap P.pairing.face B.next I.closedIndex := by
  constructor
  · intro x
    apply Option.some.inj
    rw [← I.closedIndex_spec, I.commute,I.closedIndex_spec]
    rfl
  · intro x y hxy he
    exact I.injective hxy (I.closedIndex x) (I.closedIndex_spec x)
      ((I.closedIndex_spec y).trans (congrArg some he.symm))

variable {A : Type*} [AddCommGroup A]
  (hrev : B.rev = invLetter) (weight : C → A)

def closedPicture : CellPicture (B.target weight (fun _ => false) (by intro _ impossible; cases impossible)) where
  Dart := P.Dart
  pairing := P.pairing
  genusZero := P.genusZero
  index := I.closedIndex
  mapped := I.closed_mapped
  respects := (B.target weight (fun _ => false) (by intro _ impossible; cases impossible)).respects_of_edge
    P.pairing I.closedIndex I.closed_mapped (by
      intro x
      change B.sideLabel (I.closedIndex (P.pairing.edge x)) = B.rev (B.sideLabel (I.closedIndex x))
      rw [← I.label _ _ (I.closedIndex_spec _),← I.label _ _ (I.closedIndex_spec _),hrev]
      exact P.paired x)

lemma closed_chain : (I.closedPicture hrev weight).chain = I.chain weight := by
  let T := B.target weight (fun _ => false) (by intro _ impossible; cases impossible)
  have hh := faceChain_eq_ite P.pairing.face (B.weight weight ∘ I.closedIndex)
    (fun x => by rw [Function.comp_apply,I.closed_mapped.commute]; rfl)
    (fun x => (I.closedIndex x).2.2 = (⟨0,B.positive (I.closedIndex x).1⟩ : Fin _))
    (I.closed_mapped.selected _ _ _ _ (B.marked_unique (fun c => ⟨0,B.positive c⟩)))
  change faceChain P.pairing.face (B.weight weight ∘ I.closedIndex) _ = _
  rw [hh]
  apply Finset.sum_congr rfl
  intro x _
  rw [I.closedIndex_spec]
  simp only [cornerWeight,Function.comp_apply,Fin.ext_iff]

end Indexing
end HyperbolicObstruction.WordPictures.WordPicture
end

end OAI

end
end

module

public import Mathlib
public import Submission.M40
public import Submission.M58
public import Submission.M80
public import Submission.M82
public import Submission.M84
public import Submission.M85
set_option autoImplicit true
set_option maxHeartbeats 800000


-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/MacroGroup.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/ConeTopGroup.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/ConePresentationGroup.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/CoreWordGraph.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/FanRoute.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/SimpleLetterPresentation.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/ConeLetterCollapse.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/ConeTopCollapse.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/MacroFaceFilling.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/ConeCellCollapse.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/NormalFaceFilling.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/NormalDiskArea.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/LetterNormalPicture.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/RelativeApexLocal.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/RelativeFanLink.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/RelativeInstanceAt.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/RelativeSlots.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/RelativeMacroPolygon.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/RelativeTopTurns.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/RelativeRawPosition.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/RelativeFrozenSide.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/RelativeFanCapacity.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/RelativeMultiplicity.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/RelativeExceptional.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/RelativeFaceSide.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/RelativeDegree.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

section

@[expose] public section


namespace OAI

noncomputable section

namespace HyperbolicObstruction
namespace MacroGraph

lemma route_exists (v : Vertex) : Nonempty (graph.Walk (point 0) v) := by
  rcases v with ((i|l)|⟨⟩)
  · fin_cases i
    · exact ⟨SimpleGraph.Walk.nil⟩
    · exact ⟨(SimpleGraph.Walk.cons (show graph.Adj (point 0) (line 2) from by simp only [graph]; decide) (SimpleGraph.Walk.cons (show graph.Adj (line 2) (point 1) from by simp only [graph]; decide) SimpleGraph.Walk.nil))⟩
    · exact ⟨(SimpleGraph.Walk.cons (show graph.Adj (point 0) (line 1) from by simp only [graph]; decide) (SimpleGraph.Walk.cons (show graph.Adj (line 1) (point 2) from by simp only [graph]; decide) SimpleGraph.Walk.nil))⟩
    · exact ⟨(SimpleGraph.Walk.cons (show graph.Adj (point 0) (line 6) from by simp only [graph]; decide) (SimpleGraph.Walk.cons (show graph.Adj (line 6) (point 3) from by simp only [graph]; decide) SimpleGraph.Walk.nil))⟩
    · exact ⟨(SimpleGraph.Walk.cons (show graph.Adj (point 0) (line 2) from by simp only [graph]; decide) (SimpleGraph.Walk.cons (show graph.Adj (line 2) (point 4) from by simp only [graph]; decide) SimpleGraph.Walk.nil))⟩
    · exact ⟨(SimpleGraph.Walk.cons (show graph.Adj (point 0) (line 1) from by simp only [graph]; decide) (SimpleGraph.Walk.cons (show graph.Adj (line 1) (point 5) from by simp only [graph]; decide) SimpleGraph.Walk.nil))⟩
    · exact ⟨(SimpleGraph.Walk.cons (show graph.Adj (point 0) (line 6) from by simp only [graph]; decide) (SimpleGraph.Walk.cons (show graph.Adj (line 6) (point 6) from by simp only [graph]; decide) SimpleGraph.Walk.nil))⟩
  · fin_cases l
    · exact ⟨(SimpleGraph.Walk.cons (show graph.Adj (point 0) (line 1) from by simp only [graph]; decide) (SimpleGraph.Walk.cons (show graph.Adj (line 1) (point 2) from by simp only [graph]; decide) (SimpleGraph.Walk.cons (show graph.Adj (point 2) (line 0) from by simp only [graph]; decide) SimpleGraph.Walk.nil)))⟩
    · exact ⟨(SimpleGraph.Walk.cons (show graph.Adj (point 0) (line 1) from by simp only [graph]; decide) SimpleGraph.Walk.nil)⟩
    · exact ⟨(SimpleGraph.Walk.cons (show graph.Adj (point 0) (line 2) from by simp only [graph]; decide) SimpleGraph.Walk.nil)⟩
    · exact ⟨(SimpleGraph.Walk.cons (show graph.Adj (point 0) (line 1) from by simp only [graph]; decide) (SimpleGraph.Walk.cons (show graph.Adj (line 1) (point 5) from by simp only [graph]; decide) (SimpleGraph.Walk.cons (show graph.Adj (point 5) (line 3) from by simp only [graph]; decide) SimpleGraph.Walk.nil)))⟩
    · exact ⟨(SimpleGraph.Walk.cons (show graph.Adj (point 0) (line 1) from by simp only [graph]; decide) (SimpleGraph.Walk.cons (show graph.Adj (line 1) (point 2) from by simp only [graph]; decide) (SimpleGraph.Walk.cons (show graph.Adj (point 2) (line 4) from by simp only [graph]; decide) SimpleGraph.Walk.nil)))⟩
    · exact ⟨(SimpleGraph.Walk.cons (show graph.Adj (point 0) (line 1) from by simp only [graph]; decide) (SimpleGraph.Walk.cons (show graph.Adj (line 1) (point 5) from by simp only [graph]; decide) (SimpleGraph.Walk.cons (show graph.Adj (point 5) (line 5) from by simp only [graph]; decide) SimpleGraph.Walk.nil)))⟩
    · exact ⟨(SimpleGraph.Walk.cons (show graph.Adj (point 0) (line 6) from by simp only [graph]; decide) SimpleGraph.Walk.nil)⟩
  · exact ⟨(SimpleGraph.Walk.cons (show graph.Adj (point 0) (line 6) from by simp only [graph]; decide) (SimpleGraph.Walk.cons (show graph.Adj (line 6) (point 3) from by simp only [graph]; decide) (SimpleGraph.Walk.cons (show graph.Adj (point 3) (exceptional) from by simp only [graph]; decide) SimpleGraph.Walk.nil)))⟩

def route (v : Vertex) : graph.Walk (point 0) v := Classical.choice (route_exists v)

end MacroGraph
namespace ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

lemma macro_darts (a : Top n w) {u : MacroGraph.Vertex}
    (p : MacroGraph.graph.Walk u u) (hp : p.IsCycle) :
    p.darts.map (fun e => macroStep n w a e.adj) = List.ofFn (topSide n w (a,⟨u,⟨p,hp⟩⟩)) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hil : i < p.length := by simpa using hi
    have hid : i < p.darts.length := by simpa only [List.length_map] using hi
    simp only [List.getElem_map,List.getElem_ofFn,topSide]
    have he : p.darts[i]'hid = ⟨⟨p.getVert i,p.getVert (finRotate p.length ⟨i,hil⟩).val⟩,
        (MacroGraph.ofCycle p hp).adjacent ⟨i,hil⟩⟩ := by
      rw [SimpleGraph.Walk.darts_getElem_eq_getVert i hid]
      apply SimpleGraph.Dart.ext
      apply Prod.ext
      · rfl
      · change p.getVert (i+1) = p.getVert (finRotate p.length ⟨i,hil⟩).val
        have hn : 0 < p.length := lt_of_lt_of_le (by decide : 0 < 3) hp.three_le_length
        have : NeZero p.length := ⟨by omega⟩
        rw [finRotate_apply,Fin.val_add]
        have hone : ((1 : Fin p.length) : ℕ) = 1 := by
          change 1 % p.length = 1
          exact Nat.mod_eq_of_lt (by have := hp.three_le_length; omega)
        rw [hone]
        by_cases hh : i+1 < p.length
        · rw [Nat.mod_eq_of_lt hh]
        · have he : i+1 = p.length := by simp only [List.length_map,SimpleGraph.Walk.length_darts] at hi; omega
          rw [he,Nat.mod_self,SimpleGraph.Walk.getVert_length,SimpleGraph.Walk.getVert_zero]
    exact congrArg (fun e : MacroGraph.graph.Dart => macroStep n w a e.adj) he

variable {H : Type*} [_root_.Group H] (c : Dart n w → H)
  (hc : ∀ e, c (rev n w e) = (c e)⁻¹)
  (hcell : ∀ a : Cell n w d, (List.ofFn (fun i => c (side n w d a i))).prod = 1)

def macroValue (a : Top n w) : MacroGraph.graph.Dart → H := fun e => c (macroStep n w a e.adj)
include hc in
lemma macroValue_symm (a : Top n w) (e : MacroGraph.graph.Dart) :
    macroValue n w c a e.symm = (macroValue n w c a e)⁻¹ := by
  exact (congrArg c (macroStep_reverse n w a e.adj)).trans (hc _)

include hcell in
lemma macro_cycle (a : Top n w) (u : MacroGraph.Vertex)
    (p : MacroGraph.graph.Walk u u) (hp : p.IsCycle) :
    GraphGroupWalk.eval (macroValue n w c a) p = 1 := by
  have hf := hcell (.inr (.inl (a,⟨u,⟨p,hp⟩⟩)))
  change (List.ofFn (fun i => c (topSide n w (a,⟨u,⟨p,hp⟩⟩) i))).prod = 1 at hf
  have hm := congrArg (fun l : List (Dart n w) => (l.map c).prod) (macro_darts n w a p hp)
  have hh : ((List.ofFn (topSide n w (a,⟨u,⟨p,hp⟩⟩))).map c).prod = 1 := by
    simpa only [List.map_ofFn,Function.comp_def] using hf
  change (List.map (fun e : MacroGraph.graph.Dart => c (macroStep n w a e.adj)) p.darts).prod = 1
  simpa only [List.map_map,Function.comp_def] using hm.trans hh

def macroPotential (a : Top n w) (v : MacroGraph.Vertex) : H :=
  GraphGroupWalk.eval (macroValue n w c a) (MacroGraph.route v)

include hc hcell in
lemma macroPotential_edge (a : Top n w) {u v : MacroGraph.Vertex} (h : MacroGraph.Adjacent u v) :
    macroPotential n w c a u * c (macroStep n w a h) = macroPotential n w c a v := by
  exact GraphGroupWalk.route_edge (macroValue n w c a) (macroValue_symm n w c hc a)
    (macro_cycle n w d c hcell a) (MacroGraph.route u) (MacroGraph.route v) h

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

def topPotential (a : Top n w) : MasterGraph.Vertex → H
  | .inl (.inl r) => macroPotential n w c a (MacroGraph.point (pointOfRepresentative r)) *
      radialValue n w c (slot n w a (pointOfRepresentative r)) ⟨.inl r,rfl⟩
  | .inl (.inr l) => macroPotential n w c a (MacroGraph.line l)
  | .inr _ => 1

include hc hcell in
lemma topPotential_edge (a : Top n w) (e : IncidenceTemplate.Edge) :
    topPotential n w c a (MasterGraph.source (.inl e)) * c (letterDart n w (a.val e)) =
    topPotential n w c a (MasterGraph.target (.inl e)) := by
  by_cases he : isLoose e
  · have he' : e = loose := Subtype.ext he
    subst e
    have hp := macroPotential_edge n w d c hc hcell a
      (show MacroGraph.Adjacent (MacroGraph.point 3) MacroGraph.exceptional from rfl)
    have hl := macroPotential_edge n w d c hc hcell a
      (show MacroGraph.Adjacent MacroGraph.exceptional (MacroGraph.line 4) from rfl)
    change (macroPotential n w c a (MacroGraph.point 3) *
      c (.inr ⟨slot n w a 3,⟨.inl 3,by change IsFanVertex 3 (.inl 3); decide⟩⟩,true)) * c (letterDart n w (a.val loose)) = _
    change macroPotential n w c a (MacroGraph.point 3) *
      c (.inr ⟨slot n w a 3,⟨.inl 3,by change IsFanVertex 3 (.inl 3); decide⟩⟩,true) = _ at hp
    rw [hp]
    exact hl
  · let i := pointOfRepresentative e.val.1
    have hf : e ∈ fan i := by simp [fan,i,he]
    have htri := fanTriangle_relation n w d c hc hcell ⟨slot n w a i,⟨e,hf⟩⟩
    have hadj : MacroGraph.Adjacent (MacroGraph.point i) (MacroGraph.line e.val.2) :=
      (edge_fan_vertices e i hf).2
    have hrad := macroPotential_edge n w d c hc hcell a hadj
    change (macroPotential n w c a (MacroGraph.point i) *
      radialValue n w c (slot n w a i) ⟨.inl e.val.1,rfl⟩) *
      c (letterDart n w (a.val e)) = macroPotential n w c a (MacroGraph.line e.val.2)
    rw [mul_assoc]
    change radialValue n w c (slot n w a i) ⟨.inl e.val.1,rfl⟩ *
      c (letterDart n w (a.val e)) =
      radialValue n w c (slot n w a i) ⟨.inr e.val.2,hadj⟩ at htri
    rw [htri]
    exact hrad

lemma row_extendCore_fan (l : Field → Alphabet n) (i : Fin 7) :
    TableModel.row rowSupport (extendCore n (fun e => l (.inl e))) (.inl i) =
    TableModel.row rowSupport l (.inl i) := by
  unfold TableModel.row
  apply congrArg (Sigma.mk _)
  funext f
  rcases f with ⟨e | s,h⟩
  · rfl
  · simp [rowSupport] at h

lemma row_extendCore_top (l : Field → Alphabet n) :
    TableModel.row rowSupport (extendCore n (fun e => l (.inl e))) (.inr (.inl ())) =
    TableModel.row rowSupport l (.inr (.inl ())) := by
  unfold TableModel.row
  apply congrArg (Sigma.mk _)
  funext f
  rcases f with ⟨e | s,h⟩
  · rfl
  · simp [rowSupport] at h

include hc hcell in
lemma top_relator_value (l : Field → Alphabet n)
    (present : w (TableModel.row rowSupport l (.inr (.inl ()))) = true)
    (fans : ∀ i : Fin 7, w (TableModel.row rowSupport l (.inl i)) = true)
    (v : MasterGraph.Vertex) (p : MasterGraph.Path v v) (core : p.IsCore) :
    p.eval l (c ∘ letterDart n w) = 1 := by
  let a : Top n w := ⟨fun e => l (.inl e),by
    constructor
    · simpa only [row_extendCore_top] using present
    · intro i; simpa only [row_extendCore_fan] using fans i⟩
  have hp : topPotential n w c a v * p.eval ((c ∘ letterDart n w) ∘ l) id =
      topPotential n w c a v := by
    apply p.eval_potential
    intro f hf
    obtain ⟨e,rfl⟩ := core f hf
    exact topPotential_edge n w d c hc hcell a e
  rw [MasterGraph.Path.eval_comp] at hp
  exact mul_left_cancel (hp.trans (mul_one _).symm)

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
open IncidenceTemplate CoreGeometry LetterPresentation
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

/-- The actual indexed polygon words. Radial edges are not silently equated
or turned into extra letter relators. This bouquet presentation has extra
free factors relative to the graph fundamental group, but the original
letter relations still hold in it, which is all the disk producer needs. -/
abbrev PolygonGroup := PresentedGroup (FreeGroup.mk '' Set.range (boundary n w d).attachingWord)

def polygonValue (e : Dart n w) : PolygonGroup n w d := PresentedGroup.mk _ (FreeGroup.mk [e])

lemma polygonValue_rev (e : Dart n w) :
    polygonValue n w d (rev n w e) = (polygonValue n w d e)⁻¹ := by
  unfold polygonValue
  rw [← map_inv]
  congr 1

lemma polygonValue_word (z : List (Dart n w)) :
    PresentedGroup.mk (FreeGroup.mk '' Set.range (boundary n w d).attachingWord)
      (FreeGroup.mk z) = (z.map (polygonValue n w d)).prod := by
  induction z with
  | nil => exact map_one _
  | cons a z ih =>
    change PresentedGroup.mk _ (FreeGroup.mk ([a]++z)) = _
    rw [← FreeGroup.mul_mk,map_mul,ih]
    rfl

lemma polygonValue_cell (a : Cell n w d) :
    (List.ofFn (fun i => polygonValue n w d (side n w d a i))).prod = 1 := by
  have he := PresentedGroup.one_of_mem (show FreeGroup.mk (List.ofFn (side n w d a)) ∈
      FreeGroup.mk '' Set.range (boundary n w d).attachingWord from
    ⟨(boundary n w d).attachingWord a,⟨a,rfl⟩,rfl⟩)
  rw [polygonValue_word,List.map_ofFn] at he
  exact he

def freeComparison : FreeGroup (Fin (n+1)) →* PolygonGroup n w d :=
  (PresentedGroup.mk _).comp (FreeGroup.map (Sum.inl : Fin (n+1) → Edge n w))

lemma freeComparison_letter (a : Alphabet n) :
    freeComparison n w d (freeLetter n a) = polygonValue n w d (letterDart n w a) := by
  rw [freeLetter_mk]
  simp only [freeComparison,MonoidHom.comp_apply,FreeGroup.map.mk,List.map_cons,List.map_nil]
  rfl

lemma freeComparison_word (z : List (Alphabet n)) :
    freeComparison n w d (FreeGroup.mk z) =
    PresentedGroup.mk (FreeGroup.mk '' Set.range (boundary n w d).attachingWord)
      (FreeGroup.mk (z.map (letterDart n w))) := by
  simp only [freeComparison,MonoidHom.comp_apply,FreeGroup.map.mk]
  rfl

/-- Both arbitrary closed-walk relator families, including the exceptional
loose edge, and both decoration families are consequences of the literal
fan triangles and simple macro polygons. -/
lemma freeComparison_relator (r : FreeGroup (Fin (n+1))) (hr : Relator n w d r) :
    freeComparison n w d r = 1 := by
  have hc := polygonValue_rev n w d
  have hcell := polygonValue_cell n w d
  cases hr with
  | fan l i present v p fields =>
    rw [MasterGraph.Path.eval_map]
    simp only [freeComparison_letter]
    exact fan_relator_value n w d (polygonValue n w d) hc hcell l i present v p fields
  | top l present fans v p core =>
    rw [MasterGraph.Path.eval_map]
    simp only [freeComparison_letter]
    exact top_relator_value n w d (polygonValue n w d) hc hcell l present fans v p core
  | square l τ present =>
    rw [MasterGraph.squareWord_map]
    simp only [freeComparison_letter]
    exact square_relator_value n w d (polygonValue n w d) hc hcell l τ present
  | six x present =>
    rw [map_list_prod,List.map_ofFn]
    simp only [Function.comp_def,freeComparison_letter]
    exact six_relator_value n w d (polygonValue n w d) hcell x present

lemma relator_normalClosure_le :
    Subgroup.normalClosure (Relator n w d) ≤ (freeComparison n w d).ker := by
  apply Subgroup.normalClosure_le_normal
  intro r hr
  exact freeComparison_relator n w d r hr

/-- No round trip or presentation-equivalence assumption: every original
null letter word is an actual cone-polygon nullword. -/
theorem nullWord_to_polygon (z : List (Alphabet n))
    (hz : PresentedGroup.mk (Relator n w d) (FreeGroup.mk z) = 1) :
    PresentedGroup.mk (FreeGroup.mk '' Set.range (boundary n w d).attachingWord)
      (FreeGroup.mk (z.map (letterDart n w))) = 1 := by
  have hh := relator_normalClosure_le n w d (PresentedGroup.mk_eq_one_iff.mp hz)
  change freeComparison n w d (FreeGroup.mk z) = 1 at hh
  rwa [freeComparison_word] at hh

end HyperbolicObstruction.ConeSkeleton
end

end OAI

end
end

section

@[expose] public section


namespace OAI

noncomputable section

namespace HyperbolicObstruction.CoreWordGraph
open IncidenceTemplate CoreGeometry MasterGraph LetterPresentation SimpleGraph
variable (S : Finset IncidenceTemplate.Edge)

def adj : CoreGeometry.Vertex → CoreGeometry.Vertex → Prop
  | .inl r,.inr l => ∃ e : IncidenceTemplate.Edge, e.val = (r,l) ∧ e ∈ S
  | .inr l,.inl r => ∃ e : IncidenceTemplate.Edge, e.val = (r,l) ∧ e ∈ S
  | _,_ => False

def graph : SimpleGraph CoreGeometry.Vertex where
  Adj := adj S
  symm := ⟨by intro a b h; cases a <;> cases b <;> exact h⟩
  loopless := ⟨by intro a; cases a <;> exact id⟩

lemma core_adj {a b : CoreGeometry.Vertex} (h : (graph S).Adj a b) :
    CoreGeometry.Adjacent a b := by
  cases a <;> cases b <;> try exact h.elim
  all_goals
    obtain ⟨e,he,hm⟩ := h
    have hh := e.property
    rw [he] at hh
    exact hh

lemma core_edge_mem {a b : CoreGeometry.Vertex} (h : (graph S).Adj a b) :
    MasterGraph.coreEdge (core_adj S h) ∈ S := by
  cases a <;> cases b <;> try exact h.elim
  all_goals
    have hold := h
    obtain ⟨e,he,hm⟩ := h
    have hh : MasterGraph.coreEdge (core_adj S hold) = e := Subtype.ext he.symm
    rwa [hh]

def projection : MasterGraph.Vertex → CoreGeometry.Vertex
  | .inl x => x
  | .inr _ => .inl 0

lemma oriented_adj {a b : MasterGraph.Vertex} (s : Step a b)
    (e : IncidenceTemplate.Edge) (he : s.field = .inl e) (hm : e ∈ S) :
    (graph S).Adj (projection a) (projection b) := by
  rcases s with ⟨f,o,hh⟩
  dsimp at he
  subst f
  cases o <;> simp only [Bool.false_eq_true,↓reduceIte,source,target] at hh
  all_goals rcases hh with ⟨rfl,rfl⟩; exact ⟨e,rfl,hm⟩

def label (n : ℕ) (l : Field → Alphabet n) (e : (graph S).Dart) : Alphabet n :=
  stepLetter n l (coreStep (core_adj S e.adj))

lemma label_rev (n : ℕ) (l : Field → Alphabet n) (e : (graph S).Dart) :
    label S n l e.symm = ((label S n l e).1,!(label S n l e).2) := by
  rcases e with ⟨⟨a,b⟩,h⟩
  cases a <;> cases b <;> try exact h.elim
  all_goals
    dsimp [label,SimpleGraph.Dart.symm,coreStep,stepLetter,Step.pos,Step.neg,inverseLetter] <;>
      simp only [Bool.not_not]

lemma oriented_label (n : ℕ) (l : Field → Alphabet n)
    {a b : MasterGraph.Vertex} (s : Step a b)
    (e : IncidenceTemplate.Edge) (he : s.field = .inl e) (hm : e ∈ S) :
    label S n l ⟨(projection a,projection b),oriented_adj S s e he hm⟩ = stepLetter n l s := by
  rcases s with ⟨f,o,hh⟩
  dsimp at he
  subst f
  cases o <;> simp only [Bool.false_eq_true,↓reduceIte,source,target] at hh
  all_goals rcases hh with ⟨rfl,rfl⟩; rfl

abbrev Fields {a b : MasterGraph.Vertex} (p : MasterGraph.Path a b) : Prop :=
  ∀ f ∈ p.fields, ∃ e : IncidenceTemplate.Edge, f = .inl e ∧ e ∈ S

def path {a b : MasterGraph.Vertex} (p : MasterGraph.Path a b) (hp : Fields S p) :
    (graph S).Walk (projection a) (projection b) := by
  induction p with
  | nil a => exact .nil
  | cons s p ih =>
    let hh := hp _ List.mem_cons_self
    let e := Classical.choose hh
    exact .cons (oriented_adj S s e (Classical.choose_spec hh).1 (Classical.choose_spec hh).2) (ih (fun f hf => hp f (List.mem_cons_of_mem _ hf)))

lemma path_length {a b : MasterGraph.Vertex} (p : MasterGraph.Path a b) (hp : Fields S p) :
    (path S p hp).length = p.length := by
  induction p with
  | nil => rfl
  | cons s p ih =>
    change (path S p (fun f hf => hp f (List.mem_cons_of_mem _ hf))).length + 1 = p.length + 1
    rw [ih]

lemma path_word (n : ℕ) (l : Field → Alphabet n)
    {a b : MasterGraph.Vertex} (p : MasterGraph.Path a b) (hp : Fields S p) :
    GraphWordFilling.word (label S n l) (path S p hp) = pathWord n l p := by
  induction p with
  | nil => rfl
  | cons s p ih =>
    let hh := hp _ List.mem_cons_self
    let ht : Fields S p := fun f hf => hp f (List.mem_cons_of_mem _ hf)
    change label S n l ⟨_,oriented_adj S s (Classical.choose hh)
      (Classical.choose_spec hh).1 (Classical.choose_spec hh).2⟩ ::
      GraphWordFilling.word (label S n l) (path S p ht) = _ :: _
    rw [oriented_label S n l s (Classical.choose hh) (Classical.choose_spec hh).1 (Classical.choose_spec hh).2,ih]

def toMaster : {a b : CoreGeometry.Vertex} → (graph S).Walk a b → MasterGraph.Path (.inl a) (.inl b)
  | _,_,.nil => .nil _
  | _,_,.cons h p => .cons (coreStep (core_adj S h)) (toMaster p)

lemma toMaster_fields {a b : CoreGeometry.Vertex} (p : (graph S).Walk a b) :
    Fields S (toMaster S p) := by
  induction p with
  | nil => simp [toMaster,Fields,Path.fields]
  | cons h p ih =>
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact ⟨_,coreStep_field _,core_edge_mem S h⟩
    · exact ih f hf

lemma toMaster_word (n : ℕ) (l : Field → Alphabet n)
    {a b : CoreGeometry.Vertex} (p : (graph S).Walk a b) :
    pathWord n l (toMaster S p) = GraphWordFilling.word (label S n l) p := by
  induction p with
  | nil => rfl
  | cons h p ih => change _ :: _ = _ :: _; exact congrArg (List.cons _) ih


end HyperbolicObstruction.CoreWordGraph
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
namespace HyperbolicObstruction.CoreWordGraph
open IncidenceTemplate CoreGeometry SimpleGraph

def base (i : Fin 7) : Fin 11 := ⟨i.val,lt_trans i.isLt (by decide)⟩
def common (i : Fin 7) : Fin 7 := ![1,2,1,6,2,1,6] i

lemma base_to_port (i l : Fin 7) (h : IsFanVertex i (.inr l)) :
    (graph (fan i)).Adj (.inl (base i)) (.inr l) := by
  have cert : ∀ i l : Fin 7, IsFanVertex i (.inr l) →
      ∃ e : IncidenceTemplate.Edge, e.val = (base i,l) ∧ e ∈ fan i := by decide
  exact cert i l h

lemma common_port (i : Fin 7) : IsFanVertex i (.inr (common i)) := by
  have cert : ∀ i : Fin 7, IsFanVertex i (.inr (common i)) := by decide
  exact cert i

lemma common_to_rep (i : Fin 7) (r : Fin 11) (h : IsFanVertex i (.inl r)) :
    (graph (fan i)).Adj (.inr (common i)) (.inl r) := by
  have cert : ∀ (i : Fin 7) (r : Fin 11), IsFanVertex i (.inl r) →
      ∃ e : IncidenceTemplate.Edge, e.val = (r,common i) ∧ e ∈ fan i := by decide
  exact cert i r h

/-- The source's fixed fan paths, length at most two, in the actual indexed
fan before its edge labels are identified in the bouquet. -/
def fanRoute (i : Fin 7) (v : FanVertex i) : (graph (fan i)).Walk (.inl (base i)) v.val := by
  rcases v with ⟨r|l,h⟩
  · exact .cons (base_to_port i (common i) (common_port i)) (.cons (common_to_rep i r h) .nil)
  · exact .cons (base_to_port i l h) .nil

lemma fanRoute_length (i : Fin 7) (v : FanVertex i) : (fanRoute i v).length ≤ 2 := by
  rcases v with ⟨r|l,h⟩ <;> simp [fanRoute]

/-- Inclusion in the core does not alter the orientation or the literal
random field used by an edge. -/
def inclusion (S : Finset IncidenceTemplate.Edge) : graph S →g graph Finset.univ where
  toFun := id
  map_rel' := by
    intro a b h
    cases a <;> cases b <;> try exact h.elim
    all_goals obtain ⟨e,he,hm⟩ := h; exact ⟨e,he,Finset.mem_univ _⟩


lemma inclusion_word (S : Finset IncidenceTemplate.Edge) (n : ℕ)
    (l : Field → LetterPresentation.Alphabet n) {a b : CoreGeometry.Vertex} (p : (graph S).Walk a b) :
    GraphWordFilling.word (label Finset.univ n l) (p.map (inclusion S)) =
      GraphWordFilling.word (label S n l) p := by
  induction p with
  | nil => rfl
  | cons h p ih => simp only [SimpleGraph.Walk.map_cons,GraphWordFilling.word_cons,ih]; rfl

end HyperbolicObstruction.CoreWordGraph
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

namespace HyperbolicObstruction.LetterPresentation
open IncidenceTemplate CoreGeometry MasterGraph SimpleGraph
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

/-- Exactly the source03 finite presentation: all simple cycles of each
included fan and compatible included top graph, plus the two decorations.
The underlying template graph is not quotiented by its random labels. -/
inductive SimpleWordRelator : List (Alphabet n) → Prop
  | fan (l : Field → Alphabet n) (i : Fin 7)
      (present : w (TableModel.row rowSupport l (.inl i)) = true)
      (v : CoreGeometry.Vertex) (p : (CoreWordGraph.graph (fan i)).Walk v v)
      (simple : p.IsCycle) :
      SimpleWordRelator (GraphWordFilling.word (CoreWordGraph.label (fan i) n l) p)
  | top (l : Field → Alphabet n)
      (present : w (TableModel.row rowSupport l (.inr (.inl ()))) = true)
      (fans : ∀ i : Fin 7, w (TableModel.row rowSupport l (.inl i)) = true)
      (v : CoreGeometry.Vertex) (p : (CoreWordGraph.graph Finset.univ).Walk v v)
      (simple : p.IsCycle) :
      SimpleWordRelator (GraphWordFilling.word (CoreWordGraph.label Finset.univ n l) p)
  | square (l : Field → Alphabet n) (τ : TwoPath)
      (present : w (TableModel.row rowSupport l (.inr (.inr τ))) = true) :
      SimpleWordRelator (literalSquare n l τ)
  | six (x : Fin 6 → Alphabet n) (present : d x = true) : SimpleWordRelator (List.ofFn x)



lemma simpleWordRelator_original {z : List (Alphabet n)} (hz : SimpleWordRelator n w d z) :
    WordRelator n w d z := by
  cases hz with
  | fan l i present v p simple =>
    rw [← CoreWordGraph.toMaster_word]
    apply WordRelator.fan l i present (.inl v)
    intro f hf
    have hm := CoreWordGraph.toMaster_fields (fan i) p f (List.mem_toFinset.mp hf)
    obtain ⟨e,rfl,he⟩ := hm
    simpa [rowSupport] using he
  | top l present fans v p simple =>
    rw [← CoreWordGraph.toMaster_word]
    apply WordRelator.top l present fans (.inl v)
    intro f hf
    obtain ⟨e,rfl,he⟩ := CoreWordGraph.toMaster_fields Finset.univ p f hf
    exact ⟨e,rfl⟩
  | square l τ present => exact WordRelator.square l τ present
  | six x present => exact WordRelator.six x present

lemma fan_fields {v z : MasterGraph.Vertex} (i : Fin 7)
    (p : MasterGraph.Path v z) (hp : p.fields.toFinset ⊆ rowSupport (.inl i)) :
    CoreWordGraph.Fields (fan i) p := by
  intro f hf
  have hh := hp (List.mem_toFinset.mpr hf)
  rcases f with e | x
  · exact ⟨e,rfl,by simpa [rowSupport] using hh⟩
  · simp [rowSupport] at hh

lemma top_fields {v z : MasterGraph.Vertex} (p : MasterGraph.Path v z) (hp : p.IsCore) :
    CoreWordGraph.Fields Finset.univ p := by
  intro f hf
  obtain ⟨e,rfl⟩ := hp f hf
  exact ⟨e,rfl,Finset.mem_univ _⟩

/-- Every ORIGINAL relator has a quantitative derivation in the finite
simple-cycle presentation. The bound is its literal length (zero included). -/
theorem relator_simple_filling {z : List (Alphabet n)} (hz : WordRelator n w d z) :
    ∃ a ≤ z.length, WordPictures.Homotopy (SimpleWordRelator n w d) z [] a := by
  cases hz with
  | fan l i present v p fields =>
    have hp := fan_fields i p fields
    obtain ⟨a,ha,hh⟩ := GraphWordFilling.closed_filling (CoreWordGraph.label (fan i) n l)
      (CoreWordGraph.label_rev _ _ _) (SimpleWordRelator n w d)
      (fun v p h => SimpleWordRelator.fan l i present v p h) (CoreWordGraph.path _ p hp)
    rw [CoreWordGraph.path_word] at hh
    rw [CoreWordGraph.path_length] at ha
    exact ⟨a,by simpa only [pathWord_length] using ha,hh⟩
  | top l present fans v p core =>
    have hp := top_fields p core
    obtain ⟨a,ha,hh⟩ := GraphWordFilling.closed_filling (CoreWordGraph.label Finset.univ n l)
      (CoreWordGraph.label_rev _ _ _) (SimpleWordRelator n w d)
      (fun v p h => SimpleWordRelator.top l present fans v p h) (CoreWordGraph.path _ p hp)
    rw [CoreWordGraph.path_word] at hh
    rw [CoreWordGraph.path_length] at ha
    exact ⟨a,by simpa only [pathWord_length] using ha,hh⟩
  | square l τ present =>
    refine ⟨1,by simp [literalSquare],?_⟩
    simpa only [List.nil_append,List.append_nil] using
      (WordPictures.Homotopy.move (WordPictures.Move.face [] [] _
        (SimpleWordRelator.square l τ present)))
  | six x present =>
    refine ⟨1,by simp,?_⟩
    simpa only [List.nil_append,List.append_nil] using
      (WordPictures.Homotopy.move (WordPictures.Move.face [] [] _
        (SimpleWordRelator.six x present)))

/-- Exact normal-closure equality, giving the same original marked group,
not merely a surjection from a conveniently chosen finite presentation. -/
theorem simple_presentation_normalClosure :
    Subgroup.normalClosure (FreeGroup.mk '' SimpleWordRelator n w d) =
    Subgroup.normalClosure (Relator n w d) := by
  apply le_antisymm
  · apply Subgroup.normalClosure_mono
    rintro _ ⟨z,hz,rfl⟩
    rw [← wordRelator_image]
    exact ⟨z,simpleWordRelator_original n w d hz,rfl⟩
  · apply Subgroup.normalClosure_le_normal
    intro g hg
    rw [← wordRelator_image] at hg
    obtain ⟨z,hz,rfl⟩ := hg
    obtain ⟨a,ha,hh⟩ := relator_simple_filling n w d hz
    apply PresentedGroup.mk_eq_one_iff.mp
    have he := WordPictures.sound hh
    exact he

end HyperbolicObstruction.LetterPresentation
end

end OAI

end
end

section

@[expose] public section


namespace OAI

noncomputable section

namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation SimpleGraph
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

def radialWord (f : Fan n w) (v : FanVertex f.val.1) : List (Alphabet n) :=
  GraphWordFilling.word (CoreWordGraph.label (fan f.val.1) n (extendRow n (.inl f.val.1) f.val.2))
    (CoreWordGraph.fanRoute f.val.1 v)

/-- Literal radial-path collapse of the actual cone one-skeleton. It fixes
all letter edges, and does not identify two indexed radial positions. -/
def collapse : Dart n w → List (Alphabet n)
  | (.inl a,b) => [(a,b)]
  | (.inr ⟨f,v⟩,true) => radialWord n w f v
  | (.inr ⟨f,v⟩,false) => FreeGroup.invRev (radialWord n w f v)

lemma collapse_rev (e : Dart n w) : collapse n w (rev n w e) = FreeGroup.invRev (collapse n w e) := by
  rcases e with ⟨a|⟨f,v⟩,b⟩ <;> cases b <;>
    simp only [collapse,rev,Bool.not_false,Bool.not_true,FreeGroup.invRev_invRev] <;> rfl

lemma collapse_letter (a : Alphabet n) : collapse n w (letterDart n w a) = [a] := rfl


def collapsedBoundary (c : Cell n w d) : List (Alphabet n) :=
  (List.ofFn (side n w d c)).flatMap (collapse n w)

lemma fan_edge_adj (f : FanTriangle n w) :
    (CoreWordGraph.graph (fan f.1.val.1)).Adj (fanLeft n w f).val (fanRight n w f).val :=
  ⟨f.2.val,rfl,f.2.property⟩

lemma fan_edge_label (f : FanTriangle n w) :
    CoreWordGraph.label (fan f.1.val.1) n (extendRow n (.inl f.1.val.1) f.1.val.2)
      ⟨((fanLeft n w f).val,(fanRight n w f).val),fan_edge_adj n w f⟩ = fanLetter n w f := by
  change extendRow n (.inl f.1.val.1) f.1.val.2 (.inl f.2.val) = _
  simp [extendRow,fanLetter,show (.inl f.2.val : Field) ∈ rowSupport (.inl f.1.val.1) from
    by simp [rowSupport]]

def fanCollapsedWalk (f : FanTriangle n w) :
    (CoreWordGraph.graph (fan f.1.val.1)).Walk (.inl (CoreWordGraph.base f.1.val.1))
      (.inl (CoreWordGraph.base f.1.val.1)) :=
  (CoreWordGraph.fanRoute f.1.val.1 (fanLeft n w f)).append
    (.cons (fan_edge_adj n w f) (CoreWordGraph.fanRoute f.1.val.1 (fanRight n w f)).reverse)

lemma fanCollapsedWalk_length (f : FanTriangle n w) : (fanCollapsedWalk n w f).length ≤ 5 := by
  have hl := CoreWordGraph.fanRoute_length f.1.val.1 (fanLeft n w f)
  have hr := CoreWordGraph.fanRoute_length f.1.val.1 (fanRight n w f)
  simp only [fanCollapsedWalk,Walk.length_append,Walk.length_cons,Walk.length_reverse]
  omega

lemma fanCollapsedWalk_word (f : FanTriangle n w) :
    GraphWordFilling.word (CoreWordGraph.label (fan f.1.val.1) n (extendRow n (.inl f.1.val.1) f.1.val.2))
      (fanCollapsedWalk n w f) = collapsedBoundary n w d (.inl f) := by
  rw [fanCollapsedWalk,GraphWordFilling.word_append,GraphWordFilling.word_cons,
    GraphWordFilling.word_reverse _ (CoreWordGraph.label_rev _ _ _),fan_edge_label]
  change _ = radialWord n w f.1 (fanLeft n w f) ++
    ([fanLetter n w f] ++ (FreeGroup.invRev (radialWord n w f.1 (fanRight n w f)) ++ []))
  simp only [List.append_nil, List.singleton_append, radialWord]

/-- The actual source fan-triangle substitution, including backtracking fan
paths, needs no more than five faces of the finite simple-cycle presentation. -/
theorem fan_collapse_filling (f : FanTriangle n w) :
    ∃ a ≤ 5, WordPictures.Homotopy (SimpleWordRelator n w d)
      (collapsedBoundary n w d (.inl f)) [] a := by
  let l := extendRow n (.inl f.1.val.1) f.1.val.2
  have hp : w (TableModel.row rowSupport l (.inl f.1.val.1)) = true := by
    simpa only [l,row_extend] using f.1.property
  obtain ⟨a,ha,hh⟩ := GraphWordFilling.closed_filling
    (CoreWordGraph.label (fan f.1.val.1) n l) (CoreWordGraph.label_rev _ _ _)
    (SimpleWordRelator n w d) (fun v p h => SimpleWordRelator.fan l f.1.val.1 hp v p h)
    (fanCollapsedWalk n w f)
  refine ⟨a,ha.trans (fanCollapsedWalk_length n w f),?_⟩
  dsimp only [l] at hh
  rw [fanCollapsedWalk_word n w d f] at hh
  exact hh

end HyperbolicObstruction.ConeSkeleton
end

end OAI

end
end

section

@[expose] public section


namespace OAI

noncomputable section

namespace HyperbolicObstruction
namespace CoreWordGraph
open IncidenceTemplate CoreGeometry LetterPresentation SimpleGraph

lemma label_congr (S : Finset IncidenceTemplate.Edge) (n : ℕ)
    (l k : Field → Alphabet n) (h : ∀ e ∈ S, l (.inl e) = k (.inl e)) (e : (graph S).Dart) :
    label S n l e = label S n k e := by
  unfold label stepLetter
  rw [MasterGraph.coreStep_field,h _ (core_edge_mem S e.adj)]

lemma word_congr (S : Finset IncidenceTemplate.Edge) (n : ℕ)
    (l k : Field → Alphabet n) (h : ∀ e ∈ S, l (.inl e) = k (.inl e))
    {a b : CoreGeometry.Vertex} (p : (graph S).Walk a b) :
    GraphWordFilling.word (label S n l) p = GraphWordFilling.word (label S n k) p := by
  unfold GraphWordFilling.word
  apply List.map_congr_left
  intro e he
  exact label_congr S n l k h e

end CoreWordGraph
namespace ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation SimpleGraph
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

lemma slot_radial_word (a : Top n w) (i : Fin 7) (v : FanVertex i) :
    GraphWordFilling.word (CoreWordGraph.label Finset.univ n (extendCore n a.val))
      ((CoreWordGraph.fanRoute i v).map (CoreWordGraph.inclusion (fan i))) =
      radialWord n w (slot n w a i) v := by
  rw [CoreWordGraph.inclusion_word]
  apply CoreWordGraph.word_congr
  intro e he
  simp [extendRow,slot,show (.inl e : Field) ∈ rowSupport (.inl i) from by simpa [rowSupport] using he]

def macroBase : MacroGraph.Vertex → CoreGeometry.Vertex
  | .inl (.inl i) => .inl (CoreWordGraph.base i)
  | .inl (.inr l) => .inr l
  | .inr _ => .inl 3

/-- Send apex i to its fixed actual fan base and expand radial edges by
fixed fan paths. The exceptional two-step incidence uses the genuine loose
letter, not a fictitious eighth fan. -/
def macroRoute {u v : MacroGraph.Vertex} (h : MacroGraph.Adjacent u v) :
    (CoreWordGraph.graph Finset.univ).Walk (macroBase u) (macroBase v) := by
  rcases u with ((i|l)|⟨⟩) <;> rcases v with ((j|m)|⟨⟩)
  · exact h.elim
  · exact (CoreWordGraph.fanRoute i ⟨.inr m,h⟩).map (CoreWordGraph.inclusion (fan i))
  · have hi : i = 3 := h
    subst i
    exact (CoreWordGraph.fanRoute 3 ⟨.inl 3,by decide⟩).map (CoreWordGraph.inclusion (fan 3))
  · exact ((CoreWordGraph.fanRoute j ⟨.inr l,h⟩).map (CoreWordGraph.inclusion (fan j))).reverse
  · exact h.elim
  · have hl : l = 4 := h
    subst l
    exact .cons (show (CoreWordGraph.graph Finset.univ).Adj (.inr 4) (.inl 3) from
      ⟨loose,rfl,Finset.mem_univ _⟩) .nil
  · have hj : j = 3 := h
    subst j
    exact ((CoreWordGraph.fanRoute 3 ⟨.inl 3,by decide⟩).map (CoreWordGraph.inclusion (fan 3))).reverse
  · have hm : m = 4 := h
    subst m
    exact .cons (show (CoreWordGraph.graph Finset.univ).Adj (.inl 3) (.inr 4) from
      ⟨loose,rfl,Finset.mem_univ _⟩) .nil
  · exact h.elim

lemma macroRoute_length {u v : MacroGraph.Vertex} (h : MacroGraph.Adjacent u v) :
    (macroRoute h).length ≤ 2 := by
  have mapped_length (i : Fin 7) (v : FanVertex i) :
      ((CoreWordGraph.fanRoute i v).map (CoreWordGraph.inclusion (fan i))).length ≤ 2 :=
    (Walk.length_map (CoreWordGraph.inclusion (fan i)) (CoreWordGraph.fanRoute i v)).trans_le
      (CoreWordGraph.fanRoute_length i v)
  rcases u with ((i|l)|⟨⟩) <;> rcases v with ((j|m)|⟨⟩)
  · exact h.elim
  · exact mapped_length i ⟨.inr m, h⟩
  · have hi : i = 3 := h; subst i
    exact mapped_length 3 ⟨.inl 3, by decide⟩
  · exact (Walk.length_reverse _).trans_le (mapped_length j ⟨.inr l, h⟩)
  · exact h.elim
  · have hl : l = 4 := h; subst l
    change (1 : ℕ) ≤ 2
    decide
  · have hj : j = 3 := h; subst j
    exact (Walk.length_reverse _).trans_le (mapped_length 3 ⟨.inl 3, by decide⟩)
  · have hm : m = 4 := h; subst m
    change (1 : ℕ) ≤ 2
    decide
  · exact h.elim

lemma macroRoute_word (a : Top n w) {u v : MacroGraph.Vertex} (h : MacroGraph.Adjacent u v) :
    GraphWordFilling.word (CoreWordGraph.label Finset.univ n (extendCore n a.val)) (macroRoute h) =
      collapse n w (macroStep n w a h) := by
  rcases u with ((i|l)|⟨⟩) <;> rcases v with ((j|m)|⟨⟩)
  · exact h.elim
  · exact slot_radial_word n w a i ⟨.inr m,h⟩
  · have hi : i = 3 := h; subst i
    exact slot_radial_word n w a 3 ⟨.inl 3,by decide⟩
  · change GraphWordFilling.word _ ((CoreWordGraph.fanRoute j ⟨.inr l,h⟩).map _).reverse = _
    rw [GraphWordFilling.word_reverse _ (CoreWordGraph.label_rev _ _ _),slot_radial_word]
    rfl
  · exact h.elim
  · have hl : l = 4 := h; subst l
    change [inverseLetter n (a.val loose)] = _
    rfl
  · have hj : j = 3 := h; subst j
    change GraphWordFilling.word _ ((CoreWordGraph.fanRoute 3 ⟨.inl 3,by decide⟩).map _).reverse = _
    rw [GraphWordFilling.word_reverse _ (CoreWordGraph.label_rev _ _ _),slot_radial_word]
    rfl
  · have hm : m = 4 := h; subst m
    rfl
  · exact h.elim

def topCollapsedWalk (a : TopPolygon n w) :
    (CoreWordGraph.graph Finset.univ).Walk (macroBase a.2.1) (macroBase a.2.1) :=
  GraphWordFilling.expand macroBase (fun {_ _} h => macroRoute h) a.2.2.val

lemma topCollapsedWalk_length (a : TopPolygon n w) : (topCollapsedWalk n w a).length ≤ 30 := by
  have hl := GraphWordFilling.expand_length macroBase (fun {_ _} h => macroRoute h)
    2 (fun {_ _} h => macroRoute_length h) a.2.2.val
  have hp := MacroGraph.cycle_perimeter a.2.2.val a.2.2.property
  exact hl.trans (by omega)

lemma topCollapsedWalk_word (a : TopPolygon n w) :
    GraphWordFilling.word (CoreWordGraph.label Finset.univ n (extendCore n a.1.val))
      (topCollapsedWalk n w a) = collapsedBoundary n w d (.inr (.inl a)) := by
  rw [topCollapsedWalk,GraphWordFilling.expand_word]
  change _ = (List.ofFn (topSide n w a)).flatMap (collapse n w)
  rw [← macro_darts n w a.1 a.2.2.val a.2.2.property,List.flatMap_map]
  apply List.flatMap_congr
  intro e he
  exact macroRoute_word n w a.1 e.adj

/-- Every actual simple top polygon collapses to a core closed walk of length
at most thirty, and hence to at most thirty exact finite-presentation faces. -/
theorem top_collapse_filling (a : TopPolygon n w) :
    ∃ k ≤ 30, WordPictures.Homotopy (SimpleWordRelator n w d)
      (collapsedBoundary n w d (.inr (.inl a))) [] k := by
  obtain ⟨k,hk,hh⟩ := GraphWordFilling.closed_filling
    (CoreWordGraph.label Finset.univ n (extendCore n a.1.val)) (CoreWordGraph.label_rev _ _ _)
    (SimpleWordRelator n w d)
    (fun v p h => SimpleWordRelator.top (extendCore n a.1.val) a.1.property.1 a.1.property.2 v p h)
    (topCollapsedWalk n w a)
  exact ⟨k,hk.trans (topCollapsedWalk_length n w a),by rw [topCollapsedWalk_word n w d a] at hh; exact hh⟩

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
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {D : Type*} [Fintype D] [DecidableEq D]

omit [DecidableEq D] in
/-- The source's fifteen-side bound read directly from the actual cyclic
macro-face parametrization, without identifying random letters. -/
lemma macro_parametrization_card (p : Perm D) (j : D → MacroGraph.graph.Dart)
    (hc : ∀ x, (j (p x)).fst = (j x).snd)
    (hi : Function.Injective (fun x => (j x).fst))
    (hb : ∀ x, p (p x) ≠ x) : Fintype.card D ≤ 15 := by
  let b := (Fintype.equivFin D).symm
  let Q : MacroGraph.Polygon := {
    n := Fintype.card D
    vertex := fun i => (j (b i)).fst
    next := b.trans (p.trans b.symm)
    injective := hi.comp b.injective
    adjacent := by
      intro i
      change MacroGraph.Adjacent (j (b i)).fst (j (b (b.symm (p (b i))))).fst
      rw [b.apply_symm_apply,hc]
      exact (j (b i)).adj
    no_backtrack := by
      intro i he
      have hh := congrArg b he
      simp only [Equiv.trans_apply,Equiv.apply_symm_apply] at hh
      exact hb (b i) hh }
  exact Q.perimeter_le

/-- A literal bounded free macro face has a cost at most thirty in the exact
finite simple-cycle presentation, via genuine core-graph routes. -/
theorem macro_boundary_filling (a : Top n w) (p : Perm D) (j : D → MacroGraph.graph.Dart)
    (hc : ∀ x, (j (p x)).fst = (j x).snd)
    (hi : Function.Injective (fun x => (j x).fst))
    (hb : ∀ x, p (p x) ≠ x)
    (xs : List D) (hx : IsBoundary p xs) (hne : xs ≠ []) :
    ∃ k ≤ 30, WordPictures.Homotopy (SimpleWordRelator n w d)
      ((xs.map (fun x => macroStep n w a (j x).adj)).flatMap (collapse n w)) [] k := by
  obtain ⟨v,q,hq⟩ := hx.graph_closed_walk j (fun x _ => hc x) hne
  have hl : q.length ≤ 15 := by
    rw [← SimpleGraph.Walk.length_darts,hq,List.length_map]
    exact (List.Nodup.length_le_card hx.nodup).trans (macro_parametrization_card p j hc hi hb)
  let q' := GraphWordFilling.expand macroBase (fun {_ _} h => macroRoute h) q
  have hlen : q'.length ≤ 30 := by
    have h := GraphWordFilling.expand_length macroBase (fun {_ _} h => macroRoute h)
      2 (fun {_ _} h => macroRoute_length h) q
    exact h.trans (by omega)
  obtain ⟨k,hk,hh⟩ := GraphWordFilling.closed_filling
    (CoreWordGraph.label Finset.univ n (extendCore n a.val)) (CoreWordGraph.label_rev _ _ _)
    (SimpleWordRelator n w d)
    (fun v p h => SimpleWordRelator.top (extendCore n a.val) a.property.1 a.property.2 v p h) q'
  refine ⟨k,hk.trans hlen,?_⟩
  have hword : GraphWordFilling.word (CoreWordGraph.label Finset.univ n (extendCore n a.val)) q' =
      ((xs.map (fun x => macroStep n w a (j x).adj)).flatMap (collapse n w)) := by
    simp only [q',GraphWordFilling.expand_word,hq,List.flatMap_map]
    apply List.flatMap_congr
    intro x hx
    exact macroRoute_word n w a (j x).adj
  rwa [hword] at hh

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
open IncidenceTemplate CoreGeometry LetterPresentation
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

lemma square_collapsedBoundary (s : Square n w) :
    collapsedBoundary n w d (.inr (.inr (.inl s))) =
      literalSquare n (extendRow n (.inr (.inr s.1)) s.2.val) s.1 := by
  rfl

lemma six_collapsedBoundary (s : Six n d) :
    collapsedBoundary n w d (.inr (.inr (.inr s))) = List.ofFn s.val := by
  rfl

/-- Uniform factor 30 for every actual bounded normal-form cell. The
fan paths, macro walk, exceptional loose edge and both decoration families
have all been expanded literally into the finite simple-cycle presentation. -/
theorem cell_collapse_filling (a : Cell n w d) :
    ∃ k ≤ 30, WordPictures.Homotopy (SimpleWordRelator n w d)
      (collapsedBoundary n w d a) [] k := by
  rcases a with f | (a | (s | s))
  · obtain ⟨k,hk,hh⟩ := fan_collapse_filling n w d f
    exact ⟨k,by omega,hh⟩
  · exact top_collapse_filling n w d a
  · rw [square_collapsedBoundary]
    have hp : w (TableModel.row rowSupport (extendRow n (.inr (.inr s.1)) s.2.val)
        (.inr (.inr s.1))) = true := by
      simpa only [row_extend] using s.2.property
    refine ⟨1,by decide,?_⟩
    simpa only [List.nil_append,List.append_nil] using
      WordPictures.Homotopy.move (WordPictures.Move.face [] [] _
        (SimpleWordRelator.square _ s.1 hp))
  · rw [six_collapsedBoundary]
    refine ⟨1,by decide,?_⟩
    simpa only [List.nil_append,List.append_nil] using
      WordPictures.Homotopy.move (WordPictures.Move.face [] [] _
        (SimpleWordRelator.six s.val s.property))

lemma collapse_letter_word (z : List (Alphabet n)) :
    (z.map (letterDart n w)).flatMap (collapse n w) = z := by
  induction z with
  | nil => rfl
  | cons a z ih => simp only [List.map_cons,List.flatMap_cons,collapse_letter,List.singleton_append,ih]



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
variable (P : WalkPicture.{0} (exteriorWalkTarget n w d ell hell word closed c hc f))

lemma exterior_same_top {x y : P.Dart} {a : Top n w} {e : MacroGraph.graph.Dart}
    (hx : P.index x = .inl (.inl (a,e))) (h : P.pairing.face.SameCycle x y) :
    ∃ e', P.index y = .inl (.inl (a,e')) := by
  have hk := sameCycle_one.mp (semiconj_perm_sameCycle
    (t := (1 : Perm (WalkKind n w d ⊕ Unit))) P.kind h)
  dsimp only [Function.comp_apply] at hk
  rw [hx] at hk
  cases hy : P.index y with
  | inl s =>
    cases s with
    | inl s =>
      rw [hy] at hk
      have hs : a = s.1 := Sum.inl.inj (Sum.inl.inj hk)
      exact ⟨s.2,by rw [hs]⟩
    | inr s => rw [hy] at hk; cases hk
  | inr s => rw [hy] at hk; cases hk

/-- Local source03 cost for an ACTUAL free face in a protected normal disk.
Simplicity is read in the template, never in the random bouquet labels. -/
theorem exterior_top_filling (hs : P.Simple) (hb : P.NoBigon)
    (x : P.Dart) (a : Top n w) (e : MacroGraph.graph.Dart)
    (hx : P.index x = .inl (.inl (a,e))) :
    ∃ ys : List P.Dart, IsBoundary P.pairing.face ys ∧ x ∈ ys ∧
      ∃ k ≤ 30, WordPictures.Homotopy (SimpleWordRelator n w d)
        ((ys.map ((exteriorWalkTarget n w d ell hell word closed c hc f).label ∘ P.index)).flatMap
          (collapse n w)) [] k := by
  let I := {y : P.Dart // P.pairing.face.SameCycle x y}
  let j : I → MacroGraph.graph.Dart := fun y =>
    (exterior_same_top n w d ell hell word closed c hc f P hx y.property).choose
  have hj (y : I) : P.index y.val = .inl (.inl (a,j y)) :=
    (exterior_same_top n w d ell hell word closed c hc f P hx y.property).choose_spec
  let q : Perm I := P.pairing.face.subtypePerm (fun _ => sameCycle_apply_right)
  have hfree (y : I) : (exteriorWalkTarget n w d ell hell word closed c hc f).free
      ((exteriorWalkTarget n w d ell hell word closed c hc f).kind (P.index y.val)) = true := by
    rw [hj]; rfl
  have hclose (y : I) : (j (q y)).fst = (j y).snd := by
    have h := P.closed y.val
    change (exteriorWalkTarget n w d ell hell word closed c hc f).front
      (P.index (q y).val) = (exteriorWalkTarget n w d ell hell word closed c hc f).back
        (P.index y.val) at h
    rw [hj,hj] at h
    exact congrArg Prod.snd (Sum.inl.inj (Sum.inl.inj h))
  have hinj : Function.Injective (fun y : I => (j y).fst) := by
    intro i k hik
    apply Subtype.ext
    apply P.simple_front hs (hfree i) (i.property.symm.trans k.property)
    rw [hj,hj]
    exact congrArg Sum.inl (congrArg Sum.inl (Prod.ext rfl hik))
  have hnobig : ∀ y, q (q y) ≠ y := by
    intro y he
    exact hb y.val (hfree y) (congrArg Subtype.val he)
  obtain ⟨zs,hzs,hm⟩ := exists_boundary q (⟨x,SameCycle.rfl⟩ : I)
  obtain ⟨k,hk,hfill⟩ := macro_boundary_filling n w d a q j hclose hinj hnobig zs hzs
    (by intro he; rw [he] at hm; cases hm)
  refine ⟨zs.map Subtype.val,hzs.map Subtype.val Subtype.val_injective (fun _ => rfl),
    List.mem_map_of_mem hm,k,hk,?_⟩
  convert hfill using 1
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro y hy
  dsimp only [Function.comp_apply]
  rw [hj]
  rfl

/-- Frozen triangles and decorations retain the complete indexed attaching
polygon. Pulling that literal boundary back preserves its true local cost. -/
theorem exterior_frozen_filling
    (hm : P.FrozenMapped (exteriorWalkFrozen n w d ell hell word closed c hc f))
    (x : P.Dart) (s : (frozenBoundary n w d).Side)
    (hx : P.index x = .inl (.inr s)) :
    ∃ ys : List P.Dart, IsBoundary P.pairing.face ys ∧ x ∈ ys ∧
      ∃ k ≤ 30, WordPictures.Homotopy (SimpleWordRelator n w d)
        ((ys.map ((exteriorWalkTarget n w d ell hell word closed c hc f).label ∘ P.index)).flatMap
          (collapse n w)) [] k := by
  obtain ⟨ys,hys,hmem,hrel⟩ := (frozenBoundary n w d).relator_boundary rfl s.1
    (R := Set.range (frozenBoundary n w d).attachingWord) ⟨s.1,rfl⟩ s.2.1 s.2.2
  have hlocal : ∀ r ∈ Set.range (frozenBoundary n w d).attachingWord,
      ∃ k ≤ 30, WordPictures.Homotopy (SimpleWordRelator n w d)
        (r.flatMap (collapse n w)) [] k := by
    rintro r ⟨z,rfl⟩
    exact cell_collapse_filling n w d (frozenCell n w d z)
  obtain ⟨k,hk,hfill⟩ := hrel.filling.substitute (collapse n w)
    (fun e => collapse_rev n w e) hlocal
  have hxF : (exteriorWalkTarget n w d ell hell word closed c hc f).free
      ((exteriorWalkTarget n w d ell hell word closed c hc f).kind (P.index x)) = false := by
    rw [hx]; rfl
  let j : (frozenBoundary n w d).Side →
      WalkStep n w d ⊕ (walkTarget n w d c hc f).ExteriorSide ell hell word closed :=
    fun z => .inl (.inr z)
  have hj : Function.Injective j := Sum.inl_injective.comp Sum.inr_injective
  have hys' : IsBoundary (exteriorWalkFrozen n w d ell hell word closed c hc f).next
      (ys.map j) := hys.map j hj (fun _ => rfl)
  obtain ⟨zs,hzs,hzm,hmap⟩ := hm.pullback_boundary (⟨x,hxF⟩ : P.FrozenDart) hys'
    (by change P.index x ∈ ys.map j; rw [hx]; exact List.mem_map_of_mem hmem)
  have hlabel : (zs.map Subtype.val).map
        ((exteriorWalkTarget n w d ell hell word closed c hc f).label ∘ P.index) =
      ys.map (frozenBoundary n w d).sideLabel := by
    have hh := congrArg
      (List.map (exteriorWalkTarget n w d ell hell word closed c hc f).label) hmap
    simp only [List.map_map] at hh ⊢
    convert hh using 1
    congr 1
    apply List.map_congr_left
    intro z hz
    rfl
  refine ⟨zs.map Subtype.val,hzs.map Subtype.val Subtype.val_injective (fun _ => rfl),
    List.mem_map_of_mem hzm,k,by simpa using hk,?_⟩
  rw [hlabel]
  exact hfill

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
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm WordPictures
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

/-- It is used for derivation substitution, not to alter either presentation. -/
def BoundedConeRelator : Set (List (Dart n w)) :=
  {r | ∃ k ≤ 30, Homotopy (SimpleWordRelator n w d) (r.flatMap (collapse n w)) [] k}

variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → Dart n w)
  (closed : ∀ i, start n w (word (finRotate ell i)) = start n w (rev n w (word i)))
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{0} (exteriorWalkTarget n w d ell hell word closed c hc f))
variable (hm : P.FrozenMapped (exteriorWalkFrozen n w d ell hell word closed c hc f))
  (hs : P.Simple) (hb : P.NoBigon)
variable (xs : List P.Dart) (hx : IsBoundary P.pairing.face xs)
  (hw : xs.map ((exteriorWalkTarget n w d ell hell word closed c hc f).label ∘ P.index) =
    List.ofFn word)
  (ht : ∀ x, (walkTarget n w d c hc f).isExterior ell hell word closed (P.index x) ↔ x ∈ xs)

/-- A normalized actual cone disk defines a word picture whose every interior
face has a proved cost30 replacement. The protected exterior is EXCLUDED. -/
def normalWordPicture : WordPicture (BoundedConeRelator n w d) (List.ofFn word) where
  Dart := P.Dart
  pairing := P.pairing
  genusZero := P.genusZero
  label := (exteriorWalkTarget n w d ell hell word closed c hc f).label ∘ P.index
  paired := P.paired
  outside := xs
  boundary := hx
  word := hw
  interior := by
    intro x hxo
    cases hi : P.index x with
    | inl s =>
      cases s with
      | inl s =>
        obtain ⟨ys,hys,hym,hfill⟩ := exterior_top_filling n w d ell hell word closed c hc f P hs hb
          x s.1 s.2 hi
        exact ⟨ys,hys,hym,Or.inl hfill⟩
      | inr s =>
        obtain ⟨ys,hys,hym,hfill⟩ := exterior_frozen_filling n w d ell hell word closed c hc f P hm x s hi
        exact ⟨ys,hys,hym,Or.inl hfill⟩
    | inr s =>
      have he : (walkTarget n w d c hc f).isExterior ell hell word closed (P.index x) := by
        rw [hi]; trivial
      exact False.elim (hxo ((ht x).mp he))

include hm hs hb xs hx hw ht in
/-- The genuine normalized cone disk costs at most
THIRTY times its number of INTERIOR cells in the finite simple presentation.
No bound on the number of diagram cells is assumed or claimed here. -/
theorem normal_disk_area :
    ∃ a, Homotopy (SimpleWordRelator n w d) ((List.ofFn word).flatMap (collapse n w)) [] a ∧
      (a : ℤ) ≤ 30 * (cycles P.pairing.face - 1) := by
  let Q := normalWordPicture n w d ell hell word closed c hc f P hm hs hb xs hx hw ht
  have ho : Q.outside ≠ [] := by
    intro he
    have hh := hw
    change xs = [] at he
    rw [he,List.map_nil] at hh
    have hl := congrArg List.length hh
    simp only [List.length_nil,List.length_ofFn] at hl
    omega
  obtain ⟨k,hk,he,hF⟩ := Q.filling_interior ho
  obtain ⟨a,ha,hfill⟩ := hk.substitute (collapse n w) (fun e => collapse_rev n w e)
    (fun r hr => hr)
  refine ⟨a,hfill,?_⟩
  have hb' : (a : ℤ) ≤ 30 * (k : ℤ) := by exact_mod_cast ha
  change (k : ℤ) + 1 ≤ cycles P.pairing.face at hF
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

namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable (ell : ℕ) (word : Fin ell → Alphabet n)

theorem letterWordClosed : ∀ i,
    start n w ((letterDart n w ∘ word) (finRotate ell i)) =
    start n w (rev n w ((letterDart n w ∘ word) i)) := by
  intro i
  exact (start_letter n w _).trans (start_letter n w (inverseLetter n _)).symm

variable (hell : 0 < ell)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)

/-- Diagram existence and normalization for the original letter
presentation, not merely for a surrogate cone presentation. All literal
outside positions survive. Every mixed interior face maps to an actual
included source row, and no injectivity of random letter labels is assumed. -/
theorem null_letter_word_normal_picture
    (h : PresentedGroup.mk (Relator n w d) (FreeGroup.mk (List.ofFn word)) = 1) :
    ∃ (Q : WalkPicture.{0} (exteriorWalkTarget n w d ell hell (letterDart n w ∘ word)
        (letterWordClosed n w ell word) c hc f)) (xs : List Q.Dart),
      Q.FrozenMapped (exteriorWalkFrozen n w d ell hell (letterDart n w ∘ word)
        (letterWordClosed n w ell word) c hc f) ∧
      Q.Simple ∧ Q.NoBigon ∧ Q.FullyReduced ∧ Q.RadialInjective (isApex n w) ∧
      IsBoundary Q.pairing.face xs ∧
      xs.map ((exteriorWalkTarget n w d ell hell (letterDart n w ∘ word)
        (letterWordClosed n w ell word) c hc f).label ∘ Q.index) =
        List.ofFn (letterDart n w ∘ word) ∧
      (∀ x, (walkTarget n w d c hc f).isExterior ell hell (letterDart n w ∘ word)
        (letterWordClosed n w ell word) (Q.index x) ↔ x ∈ xs) ∧
      (∀ x s, Q.index x = .inr s → s.2.1 = true) := by
  apply nullWord_normal_picture n w d ell hell (letterDart n w ∘ word)
    (letterWordClosed n w ell word) c hc f
  have hh := nullWord_to_polygon n w d (List.ofFn word) h
  simpa only [List.map_ofFn] using hh

end HyperbolicObstruction.ConeSkeleton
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
abbrev target := exteriorWalkTarget n w d ell hell (letterDart n w ∘ word)
  (letterWordClosed n w ell word) c hc f
abbrev frozen := exteriorWalkFrozen n w d ell hell (letterDart n w ∘ word)
  (letterWordClosed n w ell word) c hc f
variable (P : WalkPicture.{0} (target n w d ell hell word c hc f))

lemma start_link_constant {x y : P.Dart} (h : P.pairing.vertex.SameCycle x y) :
    start n w ((target n w d ell hell word c hc f).label (P.index x)) = start n w ((target n w d ell hell word c hc f).label (P.index y)) := by
  exact (sameCycle_le_of_apply
    (s := Setoid.ker (fun x => start n w ((target n w d ell hell word c hc f).label (P.index x))))
    (fun x => (P.respects.1 x).symm)) h

lemma apex_interior (x : P.Dart)
    (ha : isApex n w (start n w ((target n w d ell hell word c hc f).label (P.index x))) = true) :
    ∃ s, P.index x = .inl s := by
  cases hx : P.index x with
  | inl s => exact ⟨s,rfl⟩
  | inr s =>
    rcases s with ⟨a,o,i⟩
    rw [hx] at ha
    cases o <;> change false = true at ha <;> cases ha

lemma index_edge_previous (hm : P.FrozenMapped (frozen n w d ell hell word c hc f)) (x : P.Dart)
    (hy : (target n w d ell hell word c hc f).free ((target n w d ell hell word c hc f).kind (P.index (P.pairing.vertex x))) = false) :
    P.index (P.pairing.edge x) = (frozen n w d ell hell word c hc f).next⁻¹ (P.index (P.pairing.vertex x)) := by
  have he : (target n w d ell hell word c hc f).free ((target n w d ell hell word c hc f).kind (P.index (P.pairing.edge x))) = false := by
    have hk := P.kind (P.pairing.edge x)
    change (target n w d ell hell word c hc f).kind (P.index (P.pairing.vertex x)) = (target n w d ell hell word c hc f).kind (P.index (P.pairing.edge x)) at hk
    rw [← hk]; exact hy
  apply (frozen n w d ell hell word c hc f).next.injective
  simp only [Perm.inv_def,apply_symm_apply]
  exact (hm.commute ⟨P.pairing.edge x,he⟩).symm

lemma corner_previous (g : FanTriangle n w) (o : Bool) :
    rev n w ((target n w d ell hell word c hc f).label ((frozen n w d ell hell word c hc f).next⁻¹ (.inl (frozenCorner n w d g o)))) = cornerIn n w g o := by
  cases o <;> rfl
lemma corner_reverse (g : FanTriangle n w) (o : Bool) :
    (frozen n w d ell hell word c hc f).next⁻¹ (.inl (frozenCorner n w d g (!o))) = (target n w d ell hell word c hc f).opposite (.inl (frozenCorner n w d g o)) := by
  cases o <;> rfl
lemma corner_label (g : FanTriangle n w) (o : Bool) :
    (target n w d ell hell word c hc f).label (.inl (frozenCorner n w d g o)) = cornerOut n w g o := by
  cases o <;> rfl

lemma corner_ports (hm : P.FrozenMapped (frozen n w d ell hell word c hc f)) {x : P.Dart}
    {g h : FanTriangle n w} {o p : Bool}
    (hx : P.index x = .inl (frozenCorner n w d g o))
    (hy : P.index (P.pairing.vertex x) = .inl (frozenCorner n w d h p)) :
    cornerOut n w g o = cornerIn n w h p := by
  have he : (target n w d ell hell word c hc f).label (P.index (P.pairing.edge x)) = rev n w ((target n w d ell hell word c hc f).label (P.index x)) := P.paired x
  rw [index_edge_previous n w d ell hell word c hc f P hm x (by rw [hy]; rfl),hy,hx,
    corner_label] at he
  have hh := congrArg (rev n w) he
  rw [corner_previous,rev_rev] at hh
  exact hh.symm

lemma corner_no_two_step (hm : P.FrozenMapped (frozen n w d ell hell word c hc f)) (hred : P.FullyReduced) {x : P.Dart}
    {g h : FanTriangle n w} {o p : Bool}
    (hx : P.index x = .inl (frozenCorner n w d g o))
    (hy : P.index (P.pairing.vertex x) = .inl (frozenCorner n w d h p)) :
    P.pairing.vertex (P.pairing.vertex x) ≠ x := by
  intro hh
  have hxy := corner_ports n w d ell hell word c hc f P hm hx hy
  have hyx := corner_ports n w d ell hell word c hc f P hm hy (by rw [hh]; exact hx)
  obtain ⟨rfl,rfl⟩ := reverse_corner_unique n w hxy hyx.symm
  apply hred x
  rw [index_edge_previous n w d ell hell word c hc f P hm x (by rw [hy]; rfl),hy,hx,corner_reverse]

lemma fan_corner {x : P.Dart} {g : FanTriangle n w} {o : Bool} {i : Fin 3}
    (hx : P.index x = .inl (.inr ⟨.inl g,o,i⟩))
    (ha : isApex n w (start n w ((target n w d ell hell word c hc f).label (P.index x))) = true) :
    P.index x = .inl (frozenCorner n w d g o) := by
  rw [hx]
  have hh := apex_side_corner n w d g o i (by rw [hx] at ha; exact ha)
  cases o <;> fin_cases i <;> first | rfl | cases hh

lemma apex_cases (x : P.Dart)
    (ha : isApex n w (start n w ((target n w d ell hell word c hc f).label (P.index x))) = true) :
    (∃ a e, P.index x = .inl (.inl (a,e))) ∨
      ∃ g o, P.index x = .inl (frozenCorner n w d g o) := by
  obtain ⟨s,hx⟩ := apex_interior n w d ell hell word c hc f P x ha
  cases s with
  | inl s => exact Or.inl ⟨s.1,s.2,hx⟩
  | inr s =>
    rcases s with ⟨g,o,i⟩
    rcases g with g | (s | z)
    · exact Or.inr ⟨g,o,fan_corner n w d ell hell word c hc f P hx ha⟩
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

lemma top_adjacent_different (hred : P.FullyReduced) {x : P.Dart}
    {a b : Top n w} {e k : MacroGraph.graph.Dart}
    (hx : P.index x = .inl (.inl (a,e)))
    (hy : P.index (P.pairing.vertex x) = .inl (.inl (b,k)))
    (ha : isApex n w (start n w ((target n w d ell hell word c hc f).label (P.index x))) = true) : a ≠ b := by
  intro hab; subst b
  obtain ⟨j,hj⟩ := exterior_same_top n w d ell hell (letterDart n w ∘ word)
    (letterWordClosed n w ell word) c hc f P hy
    ((SameCycle.rfl (f := P.pairing.face) (x := P.pairing.edge x)).apply_left)
  have hpair := P.paired x
  change (target n w d ell hell word c hc f).label (P.index (P.pairing.edge x)) = rev n w ((target n w d ell hell word c hc f).label (P.index x)) at hpair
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

lemma top_unique_turn (hs : P.Simple) {x y : P.Dart} {a : Top n w}
    {e : MacroGraph.graph.Dart} (hx : P.index x = .inl (.inl (a,e)))
    (hxy : P.pairing.face.SameCycle x y) (b : Fan n w)
    (hax : start n w ((target n w d ell hell word c hc f).label (P.index x)) = .inr b)
    (hay : start n w ((target n w d ell hell word c hc f).label (P.index y)) = .inr b) : x = y := by
  obtain ⟨k,hk⟩ := exterior_same_top n w d ell hell (letterDart n w ∘ word)
    (letterWordClosed n w ell word) c hc f P hx hxy
  rw [hx] at hax
  rw [hk] at hay
  change start n w (macroStep n w a e.adj) = .inr b at hax
  change start n w (macroStep n w a k.adj) = .inr b at hay
  have hax := (macroStep_start n w a e.adj).symm.trans hax
  have hay := (macroStep_start n w a k.adj).symm.trans hay
  have he : e.fst = k.fst := (macroVertex_at_apex n w a e.fst b hax).trans
    (macroVertex_at_apex n w a k.fst b hay).symm
  apply P.simple_front hs (by rw [hx]; rfl) hxy
  rw [hx,hk]
  exact congrArg Sum.inl (congrArg Sum.inl (Prod.ext rfl he))

lemma apex_no_fixed (hm : P.FrozenMapped (frozen n w d ell hell word c hc f)) (hred : P.FullyReduced) (x : P.Dart)
    (ha : isApex n w (start n w ((target n w d ell hell word c hc f).label (P.index x))) = true) :
    P.pairing.vertex x ≠ x := by
  intro he
  rcases apex_cases n w d ell hell word c hc f P x ha with ⟨a,e,hx⟩ | ⟨g,o,hx⟩
  · exact top_adjacent_different n w d ell hell word c hc f P hred hx (by rw [he]; exact hx) ha rfl
  · have hports := corner_ports n w d ell hell word c hc f P hm hx (by rw [he]; exact hx)
    exact corner_bipartite n w g o (congrArg (dartPart n w) hports)

lemma link_card (hrad : P.RadialInjective (isApex n w)) (a : P.Dart) (b : Fan n w)
    (ha : start n w ((target n w d ell hell word c hc f).label (P.index a)) = .inr b) :
    Fintype.card {x : P.Dart // P.pairing.vertex.SameCycle a x} ≤ 5 := by
  let j : {x : P.Dart // P.pairing.vertex.SameCycle a x} → Outgoing n w b := fun x =>
    ⟨(target n w d ell hell word c hc f).label (P.index x.val),(start_link_constant n w d ell hell word c hc f P x.property).symm.trans ha⟩
  have hj : Function.Injective j := by
    intro x y hxy
    apply Subtype.ext
    apply hrad x.val y.val
    · change isApex n w (start n w ((target n w d ell hell word c hc f).label (P.index x.val))) = true
      rw [← start_link_constant n w d ell hell word c hc f P x.property,ha]; rfl
    · exact x.property.symm.trans y.property
    · exact congrArg Subtype.val hxy
  exact (Fintype.card_le_of_injective j hj).trans (card_outgoing n w b)

lemma vertex_inverse (x : P.Dart) :
    P.pairing.vertex⁻¹ x = P.pairing.edge (P.pairing.face⁻¹ x) := by
  apply P.pairing.vertex.injective
  rw [Perm.inv_def,apply_symm_apply]
  change x = P.pairing.face (P.pairing.edge (P.pairing.edge (P.pairing.face⁻¹ x)))
  rw [P.pairing.edge_edge,Perm.inv_def,apply_symm_apply]

lemma corner_incoming (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
    {x : P.Dart} {g : FanTriangle n w} {o : Bool}
    (hx : P.index x = .inl (frozenCorner n w d g o)) :
    (target n w d ell hell word c hc f).label (P.index (P.pairing.vertex⁻¹ x)) = cornerIn n w g o := by
  rw [vertex_inverse]
  have hh := P.paired (P.pairing.face⁻¹ x)
  change (target n w d ell hell word c hc f).label (P.index (P.pairing.edge (P.pairing.face⁻¹ x))) =
    rev n w ((target n w d ell hell word c hc f).label (P.index (P.pairing.face⁻¹ x))) at hh
  rw [hh,P.frozen_previous_index (frozen n w d ell hell word c hc f) hm (by rw [hx]; rfl),hx,corner_previous]

lemma triangle_bipartite (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
    {x : P.Dart} {g : FanTriangle n w} {o : Bool}
    (hx : P.index x = .inl (frozenCorner n w d g o)) :
    dartPart n w ((target n w d ell hell word c hc f).label (P.index x)) ≠
      dartPart n w ((target n w d ell hell word c hc f).label (P.index (P.pairing.vertex⁻¹ x))) := by
  rw [corner_incoming n w d ell hell word c hc f P hm hx,hx,corner_label]
  exact corner_bipartite n w g o

lemma triangle_inverse_no_two (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
    (hred : P.FullyReduced) {x : P.Dart} {g h : FanTriangle n w} {o p : Bool}
    (hx : P.index x = .inl (frozenCorner n w d g o))
    (hy : P.index (P.pairing.vertex⁻¹ x) = .inl (frozenCorner n w d h p)) :
    P.pairing.vertex⁻¹ (P.pairing.vertex⁻¹ x) ≠ x := by
  intro he
  have hn := corner_no_two_step n w d ell hell word c hc f P hm hred hy
    (by rw [Perm.inv_def,apply_symm_apply]; exact hx)
  rw [Perm.inv_def,apply_symm_apply] at hn
  have hh := congrArg P.pairing.vertex he
  simp only [Perm.inv_def,apply_symm_apply] at hh
  exact hn hh.symm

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
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → Alphabet n)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{0} (target n w d ell hell word c hc f))

variable (select : P.Face → Bool) (b : Fan n w)

/-- ALL selected top polygons incident to this fan occurrence, not only those
whose boundary actually visits it. This implements source03's nominal weight. -/
abbrev SelectedTop := {z : P.Face // select z = true ∧ ∃ a : Top n w,
  P.faceKind z = .inl (.inl a) ∧ ∃ i, slot n w a i = b}

/-- Actual source vertices over this fan, represented in the chosen fragment. -/
abbrev ApexInstance := {z : P.Vertex //
  start n w ((target n w d ell hell word c hc f).label (P.index z.out)) = .inr b ∧
    ∃ x, P.vertexClass x = z ∧ select (P.faceClass x) = true}

noncomputable instance : Fintype (SelectedTop n w d ell hell word c hc f P select b) := Fintype.ofFinite _
noncomputable instance : Fintype (ApexInstance n w d ell hell word c hc f P select b) := Fintype.ofFinite _

def selectedOccurrence (F : SelectedTop n w d ell hell word c hc f P select b) : Top n w :=
  F.property.2.choose

lemma selectedOccurrence_kind (F : SelectedTop n w d ell hell word c hc f P select b) :
    P.faceKind F.val = .inl (.inl (selectedOccurrence n w d ell hell word c hc f P select b F)) :=
  F.property.2.choose_spec.1

lemma instance_start (z : ApexInstance n w d ell hell word c hc f P select b) (x : P.Link z.val) :
    start n w ((target n w d ell hell word c hc f).label (P.index x.val)) = .inr b := by
  have hh : P.pairing.vertex.SameCycle z.val.out x.val :=
    P.vertexClass_eq.mp ((P.vertexClass_out _).trans x.property.symm)
  exact (start_link_constant n w d ell hell word c hc f P hh).symm.trans z.property.1

lemma instance_apex (z : ApexInstance n w d ell hell word c hc f P select b) (x : P.Link z.val) :
    isApex n w (start n w ((target n w d ell hell word c hc f).label (P.index x.val))) = true := by
  rw [instance_start n w d ell hell word c hc f P select b z x]; rfl

def selectedTopAt (z : ApexInstance n w d ell hell word c hc f P select b) (x : P.Link z.val)
    (hs : select (P.faceClass x.val) = true)
    (ht : ∃ a e, P.index x.val = .inl (.inl (a,e))) : SelectedTop n w d ell hell word c hc f P select b := by
  refine ⟨P.faceClass x.val,hs,?_⟩
  obtain ⟨a,e,hx⟩ := ht
  refine ⟨a,?_,?_⟩
  · change (target n w d ell hell word c hc f).kind (P.index x.val) = .inl (.inl a)
    rw [hx]; rfl
  · apply macroVertex_fan_slot n w b a e.fst
    have hh := instance_start n w d ell hell word c hc f P select b z x
    rw [hx] at hh
    exact (macroStep_start n w a e.adj).symm.trans hh

def fragmentMark (z : ApexInstance n w d ell hell word c hc f P select b) (x : P.Link z.val) :
    FanLink.Mark (SelectedTop n w d ell hell word c hc f P select b) :=
  if hs : select (P.faceClass x.val) = true then
    if ht : ∃ a e, P.index x.val = .inl (.inl (a,e)) then
      .top (selectedTopAt n w d ell hell word c hc f P select b z x hs ht)
    else .triangle
  else .absent

lemma mark_absent (z : ApexInstance n w d ell hell word c hc f P select b) (x : P.Link z.val) :
    fragmentMark n w d ell hell word c hc f P select b z x = .absent ↔ select (P.faceClass x.val) ≠ true := by
  unfold fragmentMark
  split_ifs <;> simp_all

lemma mark_top_face (z : ApexInstance n w d ell hell word c hc f P select b) (x : P.Link z.val)
    (F : SelectedTop n w d ell hell word c hc f P select b)
    (h : fragmentMark n w d ell hell word c hc f P select b z x = .top F) :
    F.val = P.faceClass x.val := by
  unfold fragmentMark at h
  split_ifs at h with hs ht
  exact congrArg Subtype.val (FanLink.Mark.top.inj h).symm

lemma mark_top_index (z : ApexInstance n w d ell hell word c hc f P select b) (x : P.Link z.val)
    (F : SelectedTop n w d ell hell word c hc f P select b)
    (h : fragmentMark n w d ell hell word c hc f P select b z x = .top F) :
    ∃ e, P.index x.val = .inl (.inl (selectedOccurrence n w d ell hell word c hc f P select b F,e)) := by
  have hk := selectedOccurrence_kind n w d ell hell word c hc f P select b F
  rw [mark_top_face n w d ell hell word c hc f P select b z x F h] at hk
  change (target n w d ell hell word c hc f).kind (P.index x.val) = .inl (.inl _) at hk
  cases hx : P.index x.val with
  | inl s =>
    cases s with
    | inl s =>
      rw [hx] at hk
      have ha := Sum.inl.inj (Sum.inl.inj hk)
      exact ⟨s.2,congrArg Sum.inl (congrArg Sum.inl (Prod.ext ha rfl))⟩
    | inr s => rw [hx] at hk; cases hk
  | inr s => rw [hx] at hk; cases hk

lemma mark_triangle_corner (z : ApexInstance n w d ell hell word c hc f P select b) (x : P.Link z.val)
    (h : fragmentMark n w d ell hell word c hc f P select b z x = .triangle) :
    ∃ g o, P.index x.val = .inl (frozenCorner n w d g o) := by
  rcases apex_cases n w d ell hell word c hc f P x.val
    (instance_apex n w d ell hell word c hc f P select b z x) with ⟨a,e,hx⟩ | hh
  · have ht : ∃ a e, P.index x.val = .inl (.inl (a,e)) := ⟨a,e,hx⟩
    unfold fragmentMark at h
    split_ifs at h with hs
  · exact hh

lemma fragment_represented (z : ApexInstance n w d ell hell word c hc f P select b) :
    ∃ x, fragmentMark n w d ell hell word c hc f P select b z x ≠ .absent := by
  obtain ⟨x,hx,hs⟩ := z.property.2
  exact ⟨⟨x,hx⟩,fun h => (mark_absent n w d ell hell word c hc f P select b z ⟨x,hx⟩).mp h hs⟩

lemma fragment_card (hrad : P.RadialInjective (isApex n w))
    (z : ApexInstance n w d ell hell word c hc f P select b) : Fintype.card (P.Link z.val) ≤ 5 := by
  rw [P.link_card]
  exact link_card n w d ell hell word c hc f P hrad z.val.out b z.property.1

lemma fragment_no_fixed (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
    (hred : P.FullyReduced) (z : ApexInstance n w d ell hell word c hc f P select b) (x : P.Link z.val) :
    P.linkNext z.val x ≠ x := by
  intro he
  have he' := congrArg Subtype.val he
  change P.pairing.vertex⁻¹ x.val = x.val at he'
  have hh := congrArg P.pairing.vertex he'
  simp only [Perm.inv_def,apply_symm_apply] at hh
  exact apex_no_fixed n w d ell hell word c hc f P hm hred x.val
    (instance_apex n w d ell hell word c hc f P select b z x) hh.symm

lemma fragment_bipartite (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
    (z : ApexInstance n w d ell hell word c hc f P select b) (x : P.Link z.val)
    (h : fragmentMark n w d ell hell word c hc f P select b z x = .triangle) :
    dartPart n w ((target n w d ell hell word c hc f).label (P.index x.val)) ≠
      dartPart n w ((target n w d ell hell word c hc f).label (P.index (P.linkNext z.val x).val)) := by
  obtain ⟨g,o,hx⟩ := mark_triangle_corner n w d ell hell word c hc f P select b z x h
  exact triangle_bipartite n w d ell hell word c hc f P hm hx

lemma fragment_no_backtrack (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
    (hred : P.FullyReduced) (z : ApexInstance n w d ell hell word c hc f P select b) (x : P.Link z.val)
    (hx : fragmentMark n w d ell hell word c hc f P select b z x = .triangle)
    (hy : fragmentMark n w d ell hell word c hc f P select b z (P.linkNext z.val x) = .triangle) :
    P.linkNext z.val (P.linkNext z.val x) ≠ x := by
  obtain ⟨g,o,hg⟩ := mark_triangle_corner n w d ell hell word c hc f P select b z x hx
  obtain ⟨h,p,hh⟩ := mark_triangle_corner n w d ell hell word c hc f P select b z (P.linkNext z.val x) hy
  intro he
  exact triangle_inverse_no_two n w d ell hell word c hc f P hm hred hg hh (congrArg Subtype.val he)

lemma fragment_no_same_side (hred : P.FullyReduced)
    (z : ApexInstance n w d ell hell word c hc f P select b) (x : P.Link z.val)
    (F G : SelectedTop n w d ell hell word c hc f P select b)
    (hx : fragmentMark n w d ell hell word c hc f P select b z x = .top F)
    (hy : fragmentMark n w d ell hell word c hc f P select b z (P.linkNext z.val x) = .top G) :
    selectedOccurrence n w d ell hell word c hc f P select b F ≠ selectedOccurrence n w d ell hell word c hc f P select b G := by
  obtain ⟨e,he⟩ := mark_top_index n w d ell hell word c hc f P select b z x F hx
  obtain ⟨k,hk⟩ := mark_top_index n w d ell hell word c hc f P select b z (P.linkNext z.val x) G hy
  exact Ne.symm (top_adjacent_different n w d ell hell word c hc f P hred hk
    (by simpa only [P.linkNext_val,Perm.inv_def,apply_symm_apply] using he)
    (instance_apex n w d ell hell word c hc f P select b z (P.linkNext z.val x)))

lemma fragment_unique_turn (hs : P.Simple)
    (p q : Σ z : ApexInstance n w d ell hell word c hc f P select b, P.Link z.val)
    (F : SelectedTop n w d ell hell word c hc f P select b)
    (hp : fragmentMark n w d ell hell word c hc f P select b p.1 p.2 = .top F)
    (hq : fragmentMark n w d ell hell word c hc f P select b q.1 q.2 = .top F) : p = q := by
  obtain ⟨e,he⟩ := mark_top_index n w d ell hell word c hc f P select b p.1 p.2 F hp
  have hface := (mark_top_face n w d ell hell word c hc f P select b p.1 p.2 F hp).symm.trans
    (mark_top_face n w d ell hell word c hc f P select b q.1 q.2 F hq)
  have hd := top_unique_turn n w d ell hell word c hc f P hs he (P.faceClass_eq.mp hface) b
    (instance_start n w d ell hell word c hc f P select b p.1 p.2)
    (instance_start n w d ell hell word c hc f P select b q.1 q.2)
  have hz : p.1 = q.1 := Subtype.ext (p.2.property.symm.trans
    ((congrArg P.vertexClass hd).trans q.2.property))
  rcases p with ⟨z,x⟩; rcases q with ⟨y,k⟩
  dsimp at hz hd
  subst y
  exact congrArg (Sigma.mk z) (Subtype.ext hd)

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

def apexInstanceAt (b : Fan n w) (x : P.Dart)
    (hs : select (P.faceClass x) = true)
    (hx : start n w ((target n w d ell hell word c hc f).label (P.index x)) = .inr b) :
    ApexInstance n w d ell hell word c hc f P select b :=
  ⟨P.vertexClass x,by
    have hh : P.pairing.vertex.SameCycle (P.vertexClass x).out x :=
      P.vertexClass_eq.mp (P.vertexClass_out _)
    exact (start_link_constant n w d ell hell word c hc f P hh).trans hx,
    x,rfl,hs⟩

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

abbrev SelectedTopFace := {F : P.Face // select F = true ∧ ∃ a : Top n w, P.faceKind F = .inl (.inl a)}
noncomputable instance : Fintype (SelectedTopFace n w d ell hell word c hc f P select) := Fintype.ofFinite _

def faceOccurrence (F : SelectedTopFace n w d ell hell word c hc f P select) : Top n w := F.property.2.choose
lemma faceOccurrence_kind (F : SelectedTopFace n w d ell hell word c hc f P select) :
    P.faceKind F.val = .inl (.inl (faceOccurrence n w d ell hell word c hc f P select F)) := F.property.2.choose_spec

def topSlot (F : SelectedTopFace n w d ell hell word c hc f P select) (i : Fin 7) :
    Σ b : Fan n w, SelectedTop n w d ell hell word c hc f P select b :=
  ⟨slot n w (faceOccurrence n w d ell hell word c hc f P select F) i,
    F.val,F.property.1,faceOccurrence n w d ell hell word c hc f P select F,
    faceOccurrence_kind n w d ell hell word c hc f P select F,i,rfl⟩

lemma topSlot_injective : Function.Injective
    (fun p : SelectedTopFace n w d ell hell word c hc f P select × Fin 7 => topSlot n w d ell hell word c hc f P select p.1 p.2) := by
  intro p q h
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg (fun z : Σ b : Fan n w, SelectedTop n w d ell hell word c hc f P select b => z.2.val) h
  · exact congrArg (fun z : Σ b : Fan n w, SelectedTop n w d ell hell word c hc f P select b => z.1.val.1) h

lemma topSlot_surjective : Function.Surjective
    (fun p : SelectedTopFace n w d ell hell word c hc f P select × Fin 7 => topSlot n w d ell hell word c hc f P select p.1 p.2) := by
  rintro ⟨b,F⟩
  obtain ⟨a,ha,i,hi⟩ := F.property.2
  let H : SelectedTopFace n w d ell hell word c hc f P select := ⟨F.val,F.property.1,a,ha⟩
  have hocc : faceOccurrence n w d ell hell word c hc f P select H = a :=
    Sum.inl.inj (Sum.inl.inj ((faceOccurrence_kind n w d ell hell word c hc f P select H).symm.trans ha))
  have hslot : slot n w (faceOccurrence n w d ell hell word c hc f P select H) i = b := by rw [hocc,hi]
  refine ⟨(H,i),?_⟩
  apply Sigma.ext hslot
  apply (Subtype.heq_iff_coe_eq (fun z => by change (select z = true ∧ ∃ a, P.faceKind z = .inl (.inl a) ∧ ∃ j, slot n w a j = slot n w (faceOccurrence n w d ell hell word c hc f P select H) i) ↔ _; rw [hslot])).mpr
  rfl

/-- Each selected top polygon contributes all seven indexed fan slots,
including the fan slots its simple boundary omits. -/
theorem fragment_slots_eq :
    (∑ b : Fan n w, Fintype.card (SelectedTop n w d ell hell word c hc f P select b)) =
      7 * Fintype.card (SelectedTopFace n w d ell hell word c hc f P select) := by
  rw [← Fintype.card_sigma]
  have h := Fintype.card_congr (Equiv.ofBijective _
    ⟨topSlot_injective n w d ell hell word c hc f P select,topSlot_surjective n w d ell hell word c hc f P select⟩)
  simpa only [Fintype.card_prod,Fintype.card_fin,Nat.mul_comm] using h.symm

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

/-- The actual simple macro polygon carried by one free source face. Its
vertices are the original TEMPLATE vertices in their original cyclic order,
not the possibly identified letter-bouquet vertices. This supplies the finite
macro-cycle perimeter/three-fan bounds from the produced normal picture. -/
noncomputable def mappedMacroPolygon (hs : P.Simple) (hb : P.NoBigon)
    (x : P.Dart) (a : Top n w) (e : MacroGraph.graph.Dart) (hx : P.index x = .inl (.inl (a,e))) :
    MacroGraph.Polygon := by
  let I := {y : P.Dart // P.pairing.face.SameCycle x y}
  let j : I → MacroGraph.graph.Dart := fun y =>
    (exterior_same_top n w d ell hell (letterDart n w ∘ word) (letterWordClosed n w ell word) c hc f P hx y.property).choose
  have hj (y : I) : P.index y.val = .inl (.inl (a,j y)) :=
    (exterior_same_top n w d ell hell (letterDart n w ∘ word) (letterWordClosed n w ell word) c hc f P hx y.property).choose_spec
  let q : Perm I := P.pairing.face.subtypePerm (fun _ => sameCycle_apply_right)
  let b : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  have hfree (y : I) : (target n w d ell hell word c hc f).free
      ((target n w d ell hell word c hc f).kind (P.index y.val)) = true := by
    rw [hj]; rfl
  have hclose (y : I) : (j (q y)).fst = (j y).snd := by
    have h := P.closed y.val
    change (target n w d ell hell word c hc f).front (P.index (q y).val) = (target n w d ell hell word c hc f).back (P.index y.val) at h
    rw [hj,hj] at h
    exact congrArg Prod.snd (Sum.inl.inj (Sum.inl.inj h))
  exact {
    n := Fintype.card I
    vertex := fun i => (j (b i)).fst
    next := b.trans (q.trans b.symm)
    injective := by
      intro i k hik
      apply b.injective
      apply Subtype.ext
      apply P.simple_front hs (hfree (b i)) ((b i).property.symm.trans (b k).property)
      rw [hj,hj]
      exact congrArg Sum.inl (congrArg Sum.inl (Prod.ext rfl hik))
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

/-- Actual source-face cardinal bound, not an assumed macro polygon. -/
lemma top_face_apex_card_ge (hs : P.Simple) (hb : P.NoBigon)
    (x : P.Dart) (a : Top n w) (e : MacroGraph.graph.Dart) (hx : P.index x = .inl (.inl (a,e))) :
    3 ≤ Fintype.card {y : P.Dart // P.pairing.face.SameCycle x y ∧
      isApex n w (start n w ((target n w d ell hell word c hc f).label (P.index y))) = true} := by
  let I := {y : P.Dart // P.pairing.face.SameCycle x y}
  let R := mappedMacroPolygon n w d ell hell word c hc f P hs hb x a e hx
  let b : Fin R.n ≃ I := (Fintype.equivFin I).symm
  let j (y : I) : MacroGraph.graph.Dart := (exterior_same_top n w d ell hell (letterDart n w ∘ word) (letterWordClosed n w ell word) c hc f P hx y.property).choose
  have hj (y : I) : P.index y.val = .inl (.inl (a,j y)) :=
    (exterior_same_top n w d ell hell (letterDart n w ∘ word) (letterWordClosed n w ell word) c hc f P hx y.property).choose_spec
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
      isApex n w (start n w ((target n w d ell hell word c hc f).label (P.index y))) = true} := fun p =>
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
  isApex n w (start n w ((target n w d ell hell word c hc f).label (P.index x))) = true ∧
  (target n w d ell hell word c hc f).free ((target n w d ell hell word c hc f).kind (P.index x)) = true}
noncomputable instance : Fintype (TopTurnDart n w d ell hell word c hc f P select) := Fintype.ofFinite _

abbrev FaceApexDart (F : SelectedTopFace n w d ell hell word c hc f P select) :=
  {x : P.Dart // P.faceClass x = F.val ∧ isApex n w (start n w ((target n w d ell hell word c hc f).label (P.index x))) = true}
noncomputable instance (F : SelectedTopFace n w d ell hell word c hc f P select) :
    Fintype (FaceApexDart n w d ell hell word c hc f P select F) := Fintype.ofFinite _

lemma face_apex_card_ge (hs : P.Simple) (hb : P.NoBigon)
    (F : SelectedTopFace n w d ell hell word c hc f P select) :
    3 ≤ Fintype.card (FaceApexDart n w d ell hell word c hc f P select F) := by
  obtain ⟨a,ha⟩ := F.property.2
  have hk : (target n w d ell hell word c hc f).kind (P.index F.val.out) = .inl (.inl a) := by
    change P.faceKind (P.faceClass F.val.out) = _
    rw [P.faceClass_out]; exact ha
  obtain ⟨e,he⟩ : ∃ e, P.index F.val.out = .inl (.inl (a,e)) := by
    cases ht : P.index F.val.out with
    | inl s =>
      cases s with
      | inl s =>
        rw [ht] at hk
        exact ⟨s.2,congrArg Sum.inl (congrArg Sum.inl (Prod.ext (Sum.inl.inj (Sum.inl.inj hk)) rfl))⟩
      | inr s => rw [ht] at hk; cases hk
    | inr s => rw [ht] at hk; cases hk

  have h := top_face_apex_card_ge n w d ell hell word c hc f P hs hb F.val.out a e he
  convert h using 1
  apply Fintype.card_congr
  apply Equiv.subtypeEquivRight
  intro x
  rw [← P.faceClass_eq,P.faceClass_out]
  exact and_congr eq_comm Iff.rfl

/-- Source `sum d_z >= 3 T` at the actual selected top faces. The following
apex transport identifies these darts with the indexed fan-turn counts. -/
lemma selected_top_turns_ge (hs : P.Simple) (hb : P.NoBigon) :
    3 * Fintype.card (SelectedTopFace n w d ell hell word c hc f P select) ≤
      Fintype.card (TopTurnDart n w d ell hell word c hc f P select) := by
  let I := Σ F : SelectedTopFace n w d ell hell word c hc f P select, FaceApexDart n w d ell hell word c hc f P select F
  let g : I → TopTurnDart n w d ell hell word c hc f P select := fun p => ⟨p.2.val,by
    refine ⟨?_,p.2.property.2,?_⟩
    · rw [p.2.property.1]; exact p.1.property.1
    · have hk : (target n w d ell hell word c hc f).kind (P.index p.2.val) = .inl (.inl (faceOccurrence n w d ell hell word c hc f P select p.1)) := by
        change P.faceKind (P.faceClass p.2.val) = _
        rw [p.2.property.1]; exact faceOccurrence_kind n w d ell hell word c hc f P select p.1
      rw [hk]; rfl⟩
  have hg : Function.Injective g := by
    rintro ⟨F,x⟩ ⟨G,y⟩ h
    have hv : x.val = y.val := congrArg Subtype.val h
    have hf : F = G := Subtype.ext (x.property.1.symm.trans ((congrArg P.faceClass hv).trans y.property.1))
    subst G
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext hv))
  have hh := Finset.sum_le_sum (s := Finset.univ)
    (fun F _ => face_apex_card_ge n w d ell hell word c hc f P select hs hb F)
  have hh' : 3 * Fintype.card (SelectedTopFace n w d ell hell word c hc f P select) ≤ Fintype.card I := by
    rw [Fintype.card_sigma]
    simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.mul_comm] using hh
  exact hh'.trans (Fintype.card_le_of_injective g hg)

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
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → Alphabet n)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)

/-- The outside has no occurrence position. Its letters are genuine boundary
penalties, and cannot be silently identified with a random row field. -/
def stepPosition : WalkStep n w d ⊕ (walkTarget n w d c hc f).ExteriorSide ell hell
    (letterDart n w ∘ word) (letterWordClosed n w ell word) → Option (RawPosition n w d)
  | .inl s => some (rawPosition n w d s)
  | .inr _ => none

variable (P : WalkPicture.{0} (target n w d ell hell word c hc f))

lemma stepPosition_some {x : P.Dart} {p : RawPosition n w d}
    (hp : stepPosition n w d ell hell word c hc f (P.index x) = some p) :
    ∃ s, P.index x = .inl s ∧ rawPosition n w d s = p := by
  cases hi : P.index x with
  | inl s => exact ⟨s,rfl,Option.some.inj (by rw [hi] at hp; exact hp)⟩
  | inr s => rw [hi] at hp; cases hp

lemma raw_position_once_per_face (hs : P.Simple) (hb : P.NoBigon)
    (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
    {x y : P.Dart} {p : RawPosition n w d} (hxy : P.pairing.face.SameCycle x y)
    (hx : isLetter n w ((target n w d ell hell word c hc f).label (P.index x)) = true)
    (hy : isLetter n w ((target n w d ell hell word c hc f).label (P.index y)) = true)
    (hpx : stepPosition n w d ell hell word c hc f (P.index x) = some p)
    (hpy : stepPosition n w d ell hell word c hc f (P.index y) = some p) : x = y := by
  obtain ⟨s,hxs,hps⟩ := stepPosition_some n w d ell hell word c hc f P hpx
  obtain ⟨t,hyt,hpt⟩ := stepPosition_some n w d ell hell word c hc f P hpy
  rw [hxs] at hx; rw [hyt] at hy
  have hcx := raw_step_cases n w d s hx
  have hcy := raw_step_cases n w d t hy
  rw [hps] at hcx; rw [hpt] at hcy
  rcases hcx with hcx | hcx <;> rcases hcy with hcy | hcy
  · exact P.normalized_index_inj hs _ hm hxy (by rw [hxs,hyt,hcx,hcy])
  · exact False.elim (P.normalized_sameface_not_opposite hs hb _ hm hxy (by
      rw [hxs,hyt,hcx,hcy]; rfl))
  · exact False.elim (P.normalized_sameface_not_opposite hs hb _ hm hxy.symm (by
      rw [hxs,hyt,hcx,hcy]; rfl))
  · exact P.normalized_index_inj hs _ hm hxy (by rw [hxs,hyt,hcx,hcy])

lemma contact_position_different (hred : P.FullyReduced) {x : P.Dart}
    {p : RawPosition n w d}
    (hx : isLetter n w ((target n w d ell hell word c hc f).label (P.index x)) = true)
    (hpx : stepPosition n w d ell hell word c hc f (P.index x) = some p)
    (hpy : stepPosition n w d ell hell word c hc f (P.index (P.pairing.edge x)) = some p) : False := by
  obtain ⟨s,hxs,hps⟩ := stepPosition_some n w d ell hell word c hc f P hpx
  obtain ⟨t,hyt,hpt⟩ := stepPosition_some n w d ell hell word c hc f P hpy
  have he := P.paired x
  rw [hxs,hyt] at he
  change walkLabel n w d t = rev n w (walkLabel n w d s) at he
  rw [hxs] at hx
  have ht : isLetter n w (walkLabel n w d t) = true := by rw [he]; exact hx
  have hp := raw_position_reverse n w d hx ht (hps.trans hpt.symm) he
  apply hred x
  rw [hxs,hyt,hp]
  rfl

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

lemma frozen_side_exists (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
    {x : P.Dart} {k : FrozenCell n w d} {o : Bool} {i : Fin ((frozenBoundary n w d).size k)}
    (hx : P.index x = .inl (.inr ⟨k,o,i⟩)) (j : Fin ((frozenBoundary n w d).size k)) :
    ∃ y, P.pairing.face.SameCycle x y ∧ P.index y = .inl (.inr ⟨k,o,j⟩) := by
  let x' : P.FrozenDart := ⟨x,by rw [hx]; rfl⟩
  have hh : (frozen n w d ell hell word c hc f).next.SameCycle (P.index x) (.inl (.inr ⟨k,o,j⟩)) := by
    rw [hx]
    apply semiconj_perm_sameCycle (f := (frozenBoundary n w d).next)
      (j := Sum.inl ∘ Sum.inr) (fun s => rfl) ((frozenBoundary n w d).side_sameCycle k o i j)
  obtain ⟨y,hy,he⟩ := hm.orbit_surjective x' hh
  exact ⟨y.val,sameCycle_subtypePerm.mp hy,he⟩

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

lemma frozenCorner_start (g : FanTriangle n w) (o : Bool) :
    start n w ((target n w d ell hell word c hc f).label (.inl (frozenCorner n w d g o))) = .inr g.1 := by
  rw [corner_label]
  cases o <;> rfl

/-- The same indexed fan field occurs at most once at one normalized apex
instance, INCLUDING opposite triangle orientations. Opposite orientations
would force a canceling two-step vertex link. -/
lemma fan_field_once (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
    (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w))
    {x y : P.Dart} {g : FanTriangle n w} {o p : Bool}
    (hx : P.index x = .inl (frozenCorner n w d g o))
    (hy : P.index y = .inl (frozenCorner n w d g p))
    (hxy : P.pairing.vertex.SameCycle x y) : x = y := by
  have hax : isApex n w (start n w ((target n w d ell hell word c hc f).label (P.index x))) = true := by
    rw [hx,frozenCorner_start]; rfl
  by_cases hop : o = p
  · apply hrad x y hax hxy
    rw [hx,hy,hop]
  · have hprev : ∀ z : P.Dart, P.pairing.vertex.SameCycle (P.pairing.vertex⁻¹ z) z :=
      fun z => sameCycle_inv.mp (SameCycle.rfl (x := z)).apply_left
    have hp : p = !o := by cases o <;> cases p <;> simp_all
    have h1 : P.pairing.vertex⁻¹ x = y := by
      refine hrad _ _ ?_ ((hprev x).trans hxy) ?_
      · change isApex n w (start n w ((target n w d ell hell word c hc f).label (P.index (P.pairing.vertex⁻¹ x)))) = true
        rw [start_link_constant n w d ell hell word c hc f P (hprev x)]
        exact hax
      · rw [corner_incoming n w d ell hell word c hc f P hm hx,hy,corner_label,hp]
        cases o <;> rfl
    have h2 : P.pairing.vertex⁻¹ y = x := by
      refine hrad _ _ ?_ ((hprev y).trans hxy.symm) ?_
      · change isApex n w (start n w ((target n w d ell hell word c hc f).label (P.index (P.pairing.vertex⁻¹ y)))) = true
        rw [start_link_constant n w d ell hell word c hc f P ((hprev y).trans hxy.symm)]
        exact hax
      · rw [corner_incoming n w d ell hell word c hc f P hm hy,hx,corner_label,hp]
        cases o <;> rfl
    exact False.elim (triangle_inverse_no_two n w d ell hell word c hc f P hm hred hx
      (by rw [h1]; exact hy) (by rw [h1,h2]))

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

abbrev RawPositionSide (p : RawPosition n w d) := {x : P.Dart // select (P.faceClass x) = true ∧
  isLetter n w ((target n w d ell hell word c hc f).label (P.index x)) = true ∧ stepPosition n w d ell hell word c hc f (P.index x) = some p}
noncomputable instance (p : RawPosition n w d) : Fintype (RawPositionSide n w d ell hell word c hc f P select p) :=
  Fintype.ofFinite _

abbrev KindFace (k : WalkKind n w d) := {F : P.Face // select F = true ∧ P.faceKind F = .inl k}
noncomputable instance (k : WalkKind n w d) : Fintype (KindFace n w d ell hell word c hc f P select k) :=
  Fintype.ofFinite _

/-- Top loose fields and every decoration field occur at most once in each
selected source face of that occurrence. -/
lemma raw_multiplicity_le_faces (hs : P.Simple) (hb : P.NoBigon)
    (hm : P.FrozenMapped (frozen n w d ell hell word c hc f)) (p : RawPosition n w d) :
    Fintype.card (RawPositionSide n w d ell hell word c hc f P select p) ≤
      Fintype.card (KindFace n w d ell hell word c hc f P select (walkKind n w d (rawRepresentative n w d p))) := by
  let g : RawPositionSide n w d ell hell word c hc f P select p →
      KindFace n w d ell hell word c hc f P select (walkKind n w d (rawRepresentative n w d p)) := fun x =>
    ⟨P.faceClass x.val,x.property.1,by
      obtain ⟨s,hi,hp⟩ := stepPosition_some n w d ell hell word c hc f P x.property.2.2
      change (target n w d ell hell word c hc f).kind (P.index x.val) = _
      rw [hi]
      change Sum.inl (walkKind n w d s) = _
      rw [ConeSkeleton.raw_kind n w d s,hp]⟩
  apply Fintype.card_le_of_injective g
  intro x y h
  apply Subtype.ext
  exact raw_position_once_per_face n w d ell hell word c hc f P hs hb hm
    (P.faceClass_eq.mp (congrArg Subtype.val h)) x.property.2.1 y.property.2.1
    x.property.2.2 y.property.2.2

lemma raw_fan_index {x : P.Dart} {g : FanTriangle n w}
    (hr : isLetter n w ((target n w d ell hell word c hc f).label (P.index x)) = true)
    (hp : stepPosition n w d ell hell word c hc f (P.index x) = some (.inr (.inl g))) :
    ∃ o, P.index x = .inl (.inr ⟨.inl g,o,(1 : Fin 3)⟩) := by
  obtain ⟨s,he,hp⟩ := stepPosition_some n w d ell hell word c hc f P hp
  rw [he] at hr
  cases s with
  | inl s => cases hp
  | inr s =>
    rcases s with ⟨k,o,i⟩
    rcases k with h | (q | q)
    · have hg : h = g := Sum.inl.inj (Sum.inr.inj hp)
      have hi := fan_letter_index n w d h o i hr
      subst h; subst i
      exact ⟨o,he⟩
    · cases hp
    · cases hp

lemma raw_fan_previous (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
    {x : P.Dart} {g : FanTriangle n w} {o : Bool}
    (hx : P.index x = .inl (.inr ⟨.inl g,o,(1 : Fin 3)⟩)) :
    P.index (P.pairing.face⁻¹ x) = .inl (frozenCorner n w d g o) := by
  rw [P.frozen_previous_index (frozen n w d ell hell word c hc f) hm (by rw [hx]; rfl),hx]
  cases o <;> rfl

lemma raw_fan_previous_start (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
    (g : FanTriangle n w) (x : RawPositionSide n w d ell hell word c hc f P select (.inr (.inl g))) :
    start n w ((target n w d ell hell word c hc f).label (P.index (P.pairing.face⁻¹ x.val))) = .inr g.1 := by
  obtain ⟨o,ho⟩ := raw_fan_index n w d ell hell word c hc f P x.property.2.1 x.property.2.2
  rw [raw_fan_previous n w d ell hell word c hc f P hm ho,frozenCorner_start]

/-- A fan field's selected copies inject into the ACTUAL represented apex
instances, not into an assumed nominal collection of links. -/
lemma raw_fan_multiplicity_le (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
    (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w)) (g : FanTriangle n w) :
    Fintype.card (RawPositionSide n w d ell hell word c hc f P select (.inr (.inl g))) ≤
      Fintype.card (ApexInstance n w d ell hell word c hc f P select g.1) := by
  let j : RawPositionSide n w d ell hell word c hc f P select (.inr (.inl g)) →
      ApexInstance n w d ell hell word c hc f P select g.1 := fun x =>
    apexInstanceAt n w d ell hell word c hc f P select g.1 (P.pairing.face⁻¹ x.val)
      (by rw [P.faceClass_previous]; exact x.property.1)
      (raw_fan_previous_start n w d ell hell word c hc f P select hm g x)
  apply Fintype.card_le_of_injective j
  intro x y h
  obtain ⟨o,ho⟩ := raw_fan_index n w d ell hell word c hc f P x.property.2.1 x.property.2.2
  obtain ⟨p,hp⟩ := raw_fan_index n w d ell hell word c hc f P y.property.2.1 y.property.2.2
  have hv : P.vertexClass (P.pairing.face⁻¹ x.val) = P.vertexClass (P.pairing.face⁻¹ y.val) :=
    congrArg Subtype.val h
  have hh := fan_field_once n w d ell hell word c hc f P hm hred hrad
    (raw_fan_previous n w d ell hell word c hc f P hm ho) (raw_fan_previous n w d ell hell word c hc f P hm hp)
    (P.vertexClass_eq.mp hv)
  exact Subtype.ext ((P.pairing.face⁻¹).injective hh)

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

lemma exceptional_next (hs : P.Simple) (hb : P.NoBigon)
    {x : P.Dart} {a : Top n w} (hx : P.index x = .inl (.inl (a,exceptionalMacro))) :
    P.index (P.pairing.face x) = .inl (.inl (a,looseMacro)) := by
  obtain ⟨e,he⟩ := exterior_same_top n w d ell hell (letterDart n w ∘ word) (letterWordClosed n w ell word) c hc f P hx (SameCycle.rfl.apply_right)
  have hh := P.closed x
  change (target n w d ell hell word c hc f).front (P.index (P.pairing.face x)) = (target n w d ell hell word c hc f).back (P.index x) at hh
  rw [he,hx] at hh
  have hf : e.fst = MacroGraph.exceptional := congrArg Prod.snd (Sum.inl.inj (Sum.inl.inj hh))
  have hn : e ≠ exceptionalMacro.symm := by
    intro hh
    apply P.free_sameface_not_opposite hs hb (x := x) (y := P.pairing.face x) (by rw [hx]; rfl)
      (SameCycle.rfl.apply_right)
    rw [he,hx,hh]; rfl
  rw [he,exceptional_successor e hf hn]

lemma exceptional_previous (hs : P.Simple) (hb : P.NoBigon)
    {x : P.Dart} {a : Top n w} (hx : P.index x = .inl (.inl (a,exceptionalMacro.symm))) :
    P.index (P.pairing.face⁻¹ x) = .inl (.inl (a,looseMacro.symm)) := by
  have hxy : P.pairing.face.SameCycle x (P.pairing.face⁻¹ x) :=
    sameCycle_inv.mp (SameCycle.rfl.apply_right)
  obtain ⟨e,he⟩ := exterior_same_top n w d ell hell (letterDart n w ∘ word) (letterWordClosed n w ell word) c hc f P hx hxy
  have hh := P.closed (P.pairing.face⁻¹ x)
  rw [Perm.inv_def,apply_symm_apply] at hh
  change (target n w d ell hell word c hc f).front (P.index x) = (target n w d ell hell word c hc f).back (P.index (P.pairing.face⁻¹ x)) at hh
  rw [he,hx] at hh
  have hf : e.snd = MacroGraph.exceptional := (congrArg Prod.snd (Sum.inl.inj (Sum.inl.inj hh))).symm
  have hn : e ≠ exceptionalMacro := by
    intro hh
    apply P.free_sameface_not_opposite hs hb (x := x) (y := P.pairing.face⁻¹ x) (by rw [hx]; rfl) hxy
    rw [he,hx,hh]; rfl
  rw [he,exceptional_predecessor e hf hn]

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
variable (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))

include hm in
lemma frozenFaceSide_exists (k : FrozenCell n w d)
    (F : KindFace n w d ell hell word c hc f P select (.inr k)) (j : Fin ((frozenBoundary n w d).size k)) :
    ∃ y, P.faceClass y = F.val ∧ ∃ o, P.index y = .inl (.inr ⟨k,o,j⟩) := by
  have ho := P.faceClass_out F.val
  have hk : (target n w d ell hell word c hc f).kind (P.index F.val.out) = .inl (.inr k) := by
    change P.faceKind (P.faceClass F.val.out) = _
    rw [ho]
    exact F.property.2
  obtain ⟨o,i,hi⟩ : ∃ (o : Bool) (i : Fin ((frozenBoundary n w d).size k)),
      P.index F.val.out = .inl (.inr ⟨k,o,i⟩) := by
    cases h : P.index F.val.out with
    | inl s =>
      cases s with
      | inl a => rw [h] at hk; cases hk
      | inr s =>
        rcases s with ⟨k',o,i⟩
        rw [h] at hk
        have hh : k' = k := Sum.inr.inj (Sum.inl.inj hk)
        subst k'
        exact ⟨o,i,rfl⟩
    | inr s => rw [h] at hk; cases hk

  obtain ⟨y,hy,he⟩ := frozen_side_exists n w d ell hell word c hc f P hm hi j
  exact ⟨y,((P.faceClass_eq).mpr hy).symm.trans ho,o,he⟩

def frozenFaceDart (k : FrozenCell n w d)
    (F : KindFace n w d ell hell word c hc f P select (.inr k)) (j : Fin ((frozenBoundary n w d).size k)) : P.Dart :=
  (frozenFaceSide_exists n w d ell hell word c hc f P select hm k F j).choose
lemma frozenFaceDart_face (k : FrozenCell n w d)
    (F : KindFace n w d ell hell word c hc f P select (.inr k)) (j : Fin ((frozenBoundary n w d).size k)) :
    P.faceClass (frozenFaceDart n w d ell hell word c hc f P select hm k F j) = F.val :=
  (frozenFaceSide_exists n w d ell hell word c hc f P select hm k F j).choose_spec.1
lemma frozenFaceDart_index (k : FrozenCell n w d)
    (F : KindFace n w d ell hell word c hc f P select (.inr k)) (j : Fin ((frozenBoundary n w d).size k)) :
    ∃ o, P.index (frozenFaceDart n w d ell hell word c hc f P select hm k F j) = .inl (.inr ⟨k,o,j⟩) :=
  (frozenFaceSide_exists n w d ell hell word c hc f P select hm k F j).choose_spec.2
lemma frozenFaceDart_selected (k : FrozenCell n w d)
    (F : KindFace n w d ell hell word c hc f P select (.inr k)) (j : Fin ((frozenBoundary n w d).size k)) :
    select (P.faceClass (frozenFaceDart n w d ell hell word c hc f P select hm k F j)) = true := by
  rw [frozenFaceDart_face]
  exact F.property.1

lemma frozenFaceDart_injective (k : FrozenCell n w d) : Function.Injective
    (fun p : KindFace n w d ell hell word c hc f P select (.inr k) × Fin ((frozenBoundary n w d).size k) =>
      frozenFaceDart n w d ell hell word c hc f P select hm k p.1 p.2) := by
  intro p q h
  apply Prod.ext
  · apply Subtype.ext
    have hf := congrArg P.faceClass h
    simpa only [frozenFaceDart_face] using hf
  · obtain ⟨o,ho⟩ := frozenFaceDart_index n w d ell hell word c hc f P select hm k p.1 p.2
    obtain ⟨o',ho'⟩ := frozenFaceDart_index n w d ell hell word c hc f P select hm k q.1 q.2
    have hh := congrArg P.index h
    rw [ho,ho'] at hh
    have he : (o, p.2) = (o', q.2) := eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inl.inj hh))).2
    exact congrArg (fun t : Bool × Fin ((frozenBoundary n w d).size k) => t.2) he

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI

end
end

section

@[expose] public section


namespace OAI

noncomputable section

namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
namespace PolygonTarget.Boundary
variable {C L V : Type*} (B : Boundary C L V)

/-- The two orientations have exactly the same indexed perimeter. -/
lemma oriented_boundary (s : B.Side) :
    ∃ ys : List B.Side, IsBoundary B.next ys ∧ s ∈ ys ∧ ys.length = B.size s.1 := by
  rcases s with ⟨c,b,i⟩
  cases b with
  | true =>
    refine ⟨B.positiveSides c,B.positiveSides_boundary c,?_,?_⟩
    · exact List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩
    · simp only [positiveSides,List.length_map,List.length_finRange]
  | false =>
    have hp := B.positiveSides_boundary c
    have hh : IsBoundary B.next ((B.positiveSides c).reverse.map B.opposite) := by
      apply hp.reverse.map B.opposite B.opposite.injective
      intro s
      simpa only [Perm.inv_def,Equiv.apply_symm_apply] using
        (congrArg B.next (B.reverse_next (B.next⁻¹ s))).symm
    refine ⟨(B.positiveSides c).reverse.map B.opposite,hh,?_,?_⟩
    · apply List.mem_map.mpr
      refine ⟨⟨c,true,i⟩,List.mem_reverse.mpr ?_,rfl⟩
      exact List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩
    · simp only [List.length_map,List.length_reverse,positiveSides,List.length_finRange]
end PolygonTarget.Boundary

namespace WalkPicture
universe u v w z k t r
variable {S : Type v} {C : Type w} {W : Type z} {L : Type k} {V : Type t}
  {A : Type r} [AddCommMonoid A] [DecidableEq S]
variable {T : WalkCellTarget S C W L V A} (P : WalkPicture.{u} T) {B : FrozenTarget T}

lemma FrozenMapped.face_card (hm : P.FrozenMapped B) (x : P.FrozenDart)
    (ys : List S) (hy : IsBoundary B.next ys) (hx : P.index x.val ∈ ys) :
    Fintype.card {y : P.Dart // P.pairing.face.SameCycle x.val y} = ys.length := by
  obtain ⟨zs,hzs,hzm,hmap⟩ := hm.pullback_boundary x hy hx
  have hb : IsBoundary P.pairing.face (zs.map Subtype.val) :=
    hzs.map Subtype.val Subtype.val_injective (fun _ => rfl)
  rw [← hb.length_eq_card (List.mem_map_of_mem hzm),List.length_map]
  simpa only [List.length_map] using congrArg List.length hmap
end WalkPicture
end HyperbolicObstruction.PictureSwitch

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
variable (P : WalkPicture.{0} (exteriorWalkTarget n w d ell hell word closed c hc f))

lemma exterior_top_degree (hs : P.Simple) (hb : P.NoBigon)
    (x : P.Dart) (a : Top n w) (e : MacroGraph.graph.Dart)
    (hx : P.index x = .inl (.inl (a,e))) :
    Fintype.card {y : P.Dart // P.pairing.face.SameCycle x y} ≤ 15 := by
  let I := {y : P.Dart // P.pairing.face.SameCycle x y}
  let j : I → MacroGraph.graph.Dart := fun y =>
    (exterior_same_top n w d ell hell word closed c hc f P hx y.property).choose
  have hj (y : I) : P.index y.val = .inl (.inl (a,j y)) :=
    (exterior_same_top n w d ell hell word closed c hc f P hx y.property).choose_spec
  let q : Perm I := P.pairing.face.subtypePerm (fun _ => sameCycle_apply_right)
  have hfree (y : I) : (exteriorWalkTarget n w d ell hell word closed c hc f).free
      ((exteriorWalkTarget n w d ell hell word closed c hc f).kind (P.index y.val)) = true := by
    rw [hj]; rfl
  apply macro_parametrization_card q j
  · intro y
    have h := P.closed y.val
    change (exteriorWalkTarget n w d ell hell word closed c hc f).front
      (P.index (q y).val) = (exteriorWalkTarget n w d ell hell word closed c hc f).back
        (P.index y.val) at h
    rw [hj,hj] at h
    exact congrArg Prod.snd (Sum.inl.inj (Sum.inl.inj h))
  · intro i k hik
    apply Subtype.ext
    apply P.simple_front hs (hfree i) (i.property.symm.trans k.property)
    rw [hj,hj]
    exact congrArg Sum.inl (congrArg Sum.inl (Prod.ext rfl hik))
  · intro y he
    exact hb y.val (hfree y) (congrArg Subtype.val he)

lemma exterior_frozen_degree
    (hm : P.FrozenMapped (exteriorWalkFrozen n w d ell hell word closed c hc f))
    (x : P.Dart) (s : (frozenBoundary n w d).Side)
    (hx : P.index x = .inl (.inr s)) :
    Fintype.card {y : P.Dart // P.pairing.face.SameCycle x y} ≤ 6 := by
  obtain ⟨ys,hys,hmem,hlen⟩ := (frozenBoundary n w d).oriented_boundary s
  have hxF : (exteriorWalkTarget n w d ell hell word closed c hc f).free
      ((exteriorWalkTarget n w d ell hell word closed c hc f).kind (P.index x)) = false := by
    rw [hx]; rfl
  let j : (frozenBoundary n w d).Side →
      WalkStep n w d ⊕ (walkTarget n w d c hc f).ExteriorSide ell hell word closed :=
    fun z => .inl (.inr z)
  have hj : Function.Injective j := Sum.inl_injective.comp Sum.inr_injective
  have hys' : IsBoundary (exteriorWalkFrozen n w d ell hell word closed c hc f).next
      (ys.map j) := hys.map j hj (fun _ => rfl)
  have hh := hm.face_card P (⟨x,hxF⟩ : P.FrozenDart) (ys.map j) hys'
    (by change P.index x ∈ ys.map j; rw [hx]; exact List.mem_map_of_mem hmem)
  rw [List.length_map,hlen] at hh
  rw [hh]
  rcases s with ⟨a,b,i⟩
  rcases a with a | (a | a) <;> norm_num [frozenBoundary,frozenCell,size]

/-- The actual interior dual multigraph of a protected normal disk has the
source's uniform bound15. The arbitrary exterior degree is not bounded. -/
theorem exterior_interior_degree (hs : P.Simple) (hb : P.NoBigon)
    (hm : P.FrozenMapped (exteriorWalkFrozen n w d ell hell word closed c hc f))
    (x : P.Dart)
    (hx : ¬ (walkTarget n w d c hc f).isExterior ell hell word closed (P.index x)) :
    Fintype.card {y : P.Dart // P.pairing.face.SameCycle x y} ≤ 15 := by
  cases hi : P.index x with
  | inl s =>
    cases s with
    | inl s => exact exterior_top_degree n w d ell hell word closed c hc f P hs hb x s.1 s.2 hi
    | inr s => exact (exterior_frozen_degree n w d ell hell word closed c hc f P hm x s hi).trans (by decide)
  | inr s => rw [hi] at hx; exact False.elim (hx trivial)

end HyperbolicObstruction.ConeSkeleton
end

end OAI

end
end

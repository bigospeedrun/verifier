module

public import Mathlib
public import Submission.M40
public import Submission.M80
public import Submission.M82
public import Submission.M84
public import Submission.M86
public import Submission.M87
public import Submission.M88
public import Submission.M89
public import Submission.M90
public import Submission.M92
set_option autoImplicit true
set_option maxHeartbeats 800000


-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/GlobalClosedPicture.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/LiftedClosedPicture.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/ConeCover.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/CoverBoundary.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/SelectedPresentation.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/RelativeSmallPartition.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/OriginalLinearFilling.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/DiagramSampling.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/ActualLiftedChain.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/LiftedDiagramSampling.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/LiftedBasis.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/LetterCover.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/ElementaryCone.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/ElementaryCover.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/PolygonTriangleCochains.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

section

@[expose] public section


namespace OAI

noncomputable section

namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
open Occurrences.Shape
attribute [local instance] Classical.propDecidable
universe u v

/-- Unbounded normal spherical-picture vanishing. The size cutoff is in the
rank EVENT, not in the picture: the theorem applies to every finite normal
picture for that realization, without any assumed separator interface. -/
theorem uniform_normal_picture_empty {α β δ : ℝ}
    (ha : 0 < α) (hb : 7*α < β) (hd : 0 < δ) :
    ∃ K : ℕ, 0 < K ∧ ∀ (n : ℕ)
      (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
      (d : (Fin 6 → Alphabet n) → Bool),
      Occurrences.GoodUpTo (8*K) α β δ (Sum.elim w d) →
      ∀ (A : Type v) [AddCommGroup A]
        (c : Top n w → MacroGraph.graph.Dart → A)
        (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
        (P : WalkPicture.{u} (walkTarget n w d c hc f)),
        P.Simple → P.FrozenMapped (walkFrozenTarget n w d c hc f) →
        P.FullyReduced → P.RadialInjective (isApex n w) → P.NoBigon → IsEmpty P.Dart := by
  have hk := defectConstant_pos ha hb hd
  obtain ⟨K,hK,hh⟩ := uniform_genusZero_face_partition.{u} 15
    (defectConstant α β δ / 4) (div_pos hk (by norm_num))
  refine ⟨K,hK,?_⟩
  intro n w d hgood A _ c hc f P hs hm hred hrad hbig
  let U : Finset P.Face := Finset.univ
  have hdegree (F : P.Face) (_ : F ∈ U) :
      Nat.card {x : P.Dart // P.faceClass x = F} ≤ 15 := by
    rw [Nat.card_eq_fintype_card]
    exact actual_face_degree_le n w d c hc f P hs hbig hm F
  obtain ⟨I,inst,part,hsize,hcut⟩ := hh P.Dart P.pairing P.genusZero U hdegree
  let := inst
  apply normal_empty_of_sparse_partition n w d c hc f P part ha hb hd
    (η := defectConstant α β δ / 4) (by linarith) hgood hs hm hred hrad hbig
  · intro i
    simpa only [U,← Fintype.card_subtype] using hsize i
  · simp only [← Nat.card_eq_fintype_card] at hcut ⊢
    simpa only [U,Finset.mem_univ,Finset.card_univ,RelativeCutContact,CutContact,
      true_and,WalkPicture.faceClass,Function.comp_apply,← Nat.card_eq_fintype_card] using hcut

/-- Every literal genus-zero closed picture carries zero chain, after the
proved finite normal-form surgeries. This is not yet the topological theorem
that a nonzero Hurewicz cycle admits such a picture. -/
theorem uniform_closed_picture_chain_zero {α β δ : ℝ}
    (ha : 0 < α) (hb : 7*α < β) (hd : 0 < δ) :
    ∃ M : ℕ, 0 < M ∧ ∀ (n : ℕ)
      (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
      (d : (Fin 6 → Alphabet n) → Bool),
      Occurrences.GoodUpTo M α β δ (Sum.elim w d) →
      ∀ (A : Type v) [AddCommGroup A]
        (c : Top n w → MacroGraph.graph.Dart → A)
        (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
        (P : WalkPicture.{u} (walkTarget n w d c hc f)),
        P.FrozenMapped (walkFrozenTarget n w d c hc f) → P.chain = 0 := by
  obtain ⟨K,hK,hh⟩ := uniform_normal_picture_empty.{u,v} ha hb hd
  refine ⟨8*K,Nat.mul_pos (by decide) hK,?_⟩
  intro n w d hgood A _ c hc f P hm
  obtain ⟨Q,_,hmQ,hsQ,hbQ,hrQ,hradQ,hchain,_⟩ := normalizedPicture n w d c hc f P hm
  have : IsEmpty Q.Dart := hh n w d hgood A c hc f Q hsQ hmQ hrQ hradQ hbQ
  rw [← hchain]
  simp only [WalkPicture.chain,Finset.univ_eq_empty,Finset.sum_empty]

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
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch
attribute [local instance] Classical.propDecidable
universe u v z

/-- Zero coefficients specify the base indexing target only: the cover
has arbitrary independent weights for each lifted step. -/
def indexingTarget (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
    (d : (Fin 6 → Alphabet n) → Bool) :=
  walkTarget n w d (fun _ _ => (0 : ℤ)) (by simp) (fun _ => 0)

def indexingFrozenTarget (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
    (d : (Fin 6 → Alphabet n) → Bool) :=
  walkFrozenTarget n w d (fun _ _ => (0 : ℤ)) (by simp) (fun _ => 0)

/-- Normal-form vanishing holds in every regular voltage cover, with each
signed lifted cell retained separately. This is stronger than vanishing of
the projected base-cell chain. -/
theorem uniform_lifted_picture_chain_zero {α β δ : ℝ}
    (ha : 0 < α) (hb : 7*α < β) (hd : 0 < δ) :
    ∃ M : ℕ, 0 < M ∧ ∀ (n : ℕ)
      (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
      (d : (Fin 6 → Alphabet n) → Bool),
      Occurrences.GoodUpTo M α β δ (Sum.elim w d) →
      ∀ (G : Type v) [Group G] (B : Type z) [AddCommMonoid B]
        (H : WalkCellCover (indexingTarget n w d) G) (weight : G → WalkStep n w d → B)
        (hw : ∀ g s, weight g s + weight g (walkOpposite n w d s) = 0)
        (P : WalkPicture.{u} (H.target weight (fun g s _ => hw g s))),
        P.FrozenMapped (H.frozenTarget weight (fun g s _ => hw g s)
          (indexingFrozenTarget n w d) hw) → P.chain = 0 := by
  obtain ⟨K,hK,hh⟩ := uniform_normal_picture_empty.{u,0} ha hb hd
  refine ⟨8*K,Nat.mul_pos (by decide) hK,?_⟩
  intro n w d hgood G _ B _ H weight hw P hm
  let T := H.target weight (fun g s _ => hw g s)
  let F := H.frozenTarget weight (fun g s _ => hw g s) (indexingFrozenTarget n w d) hw
  obtain ⟨Q,_,hmQ,hsQ,hbQ,hrQ,hradQ,hchain⟩ :=
    P.normalize_full F hm (isApex n w ∘ Prod.snd) (by
      intro s hs
      exact radial n w (walkLabel n w d s.2) hs)
  let R := H.forget weight (fun g s _ => hw g s) Q
  have hR : IsEmpty R.Dart := hh n w d hgood ℤ (fun _ _ => 0) (by simp) (fun _ => 0) R
    (H.forget_simple _ _ Q hsQ)
    (H.forget_frozenMapped _ _ Q (indexingFrozenTarget n w d) hw hmQ)
    (H.forget_fullyReduced _ _ Q hrQ)
    (H.forget_radialInjective _ _ Q (isApex n w) hradQ)
    (H.forget_noBigon _ _ Q hbQ)
  have : IsEmpty Q.Dart := hR
  rw [← hchain]
  simp only [WalkPicture.chain,Finset.univ_eq_empty,Finset.sum_empty]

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
variable {G : Type*} [Group G] (v : Dart n w → G)
  (hv : ∀ e, v (rev n w e) = (v e)⁻¹)
  (hcell : ∀ a : Cell n w d, (List.ofFn (fun i => v (side n w d a i))).prod = 1)

/-- Cell lift coordinate at a frozen side, measured from its indexed first
vertex. Reversing orientation changes the initial point but not the cell lift. -/
def frozenOffset (s : (frozenBoundary n w d).Side) : G :=
  let p := (((List.ofFn ((frozenBoundary n w d).label s.1)).take s.2.2.val).map v).prod
  if s.2.1 then p else p * v ((frozenBoundary n w d).label s.1 s.2.2)

include hv in
lemma frozenOffset_opposite (s : (frozenBoundary n w d).Side) :
    frozenOffset n w d v ((frozenBoundary n w d).opposite s) =
      frozenOffset n w d v s * v ((frozenBoundary n w d).sideLabel s) := by
  rcases s with ⟨a,b,i⟩
  cases b with
  | false =>
    change _ = (_ * v ((frozenBoundary n w d).label a i)) * v (rev n w ((frozenBoundary n w d).label a i))
    rw [hv,mul_inv_cancel_right]
    rfl
  | true => rfl

def coverOffset : WalkStep n w d → G
  | .inl s => macroPotential n w v s.1 s.2.fst
  | .inr s => frozenOffset n w d v s

include hv hcell in
lemma coverOffset_opposite (s : WalkStep n w d) :
    coverOffset n w d v (walkOpposite n w d s) =
      coverOffset n w d v s * v (walkLabel n w d s) := by
  rcases s with ⟨a,e⟩ | s
  · exact (macroPotential_edge n w d v hv hcell a e.adj).symm
  · exact frozenOffset_opposite n w d v hv s

/-- The actual regular covering target, constructed from ordinary group edge
values satisfying the ORIGINAL cell equations. No lifted-chain conclusion is
assumed. In particular it applies to quotient group values, not only to the
bouquet auxiliary group. -/
def actualCellCover : WalkCellCover (indexingTarget n w d) G where
  voltage := v
  voltage_rev := hv
  offset := coverOffset n w d v
  offset_opposite := coverOffset_opposite n w d v hv hcell
  free_back := by
    rintro (⟨a,e⟩ | s) (⟨b,f⟩ | t) hs hk he
    · change Sum.inl (a,e.snd) = (Sum.inl (b,f.snd) : WalkVertex n w) at he
      have hh := Sum.inl.inj he
      exact congrArg (fun p : Top n w × MacroGraph.Vertex => macroPotential n w v p.1 p.2) hh
    · cases hk
    · cases hs
    · cases hs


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

/-- Prefix coordinates really close at the last side. This uses the entire
cell relation, including the wraparound endpoint, not a weakened path equation. -/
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

variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {G : Type*} [Group G] (v : Dart n w → G)
  (hv : ∀ e, v (rev n w e) = (v e)⁻¹)
  (hcell : ∀ a : Cell n w d, (List.ofFn (fun i => v (side n w d a i))).prod = 1)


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
open Filter Topology
namespace HyperbolicObstruction
namespace IncidenceTemplate
namespace SamplingStage
variable {δ : ℕ → ℝ} (s : ∀ m, SamplingStage m (δ m))

abbrev LetterGroup (m : ℕ) := LetterPresentation.Group (s m).size (s m).master (s m).six






abbrev Rows (m : ℕ) (u : (Alphabet s) m) := SixTable.Rows (s m).six u
instance (m : ℕ) (u : (Alphabet s) m) : Nonempty (Rows s m u) :=
  SixTable.rows_nonempty ((stageError_le_third m).trans_lt (by norm_num)) (s m).six_good u






end SamplingStage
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

noncomputable section

namespace HyperbolicObstruction.ConeSkeleton.RelDisk
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- The random-data-independent cutoff for literal small interior fragments.
The genus-zero planar partition producer is proved, not a hypothesis. -/
theorem uniform_small_interior_partition (eta : ℝ) (heta : 0 < eta) :
    ∃ K : ℕ, 0 < K ∧
    ∀ (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
      (d : (Fin 6 → Alphabet n) → Bool) (ell : ℕ) (hell : 0 < ell)
      (word : Fin ell → Alphabet n)
      (c : Top n w → MacroGraph.graph.Dart → ℤ)
      (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → ℤ)
      (P : WalkPicture.{0} (target n w d ell hell word c hc f)),
      P.Simple → P.NoBigon → P.FrozenMapped (frozen n w d ell hell word c hc f) →
      ∃ (I : Type) (_ : Fintype I) (part : P.Face → I),
        (∀ i, Fintype.card {F : InteriorFace n w d ell hell word c hc f P // part F.val = i} ≤ K) ∧
        (Fintype.card (RelativeCutContact P.pairing
          (Interior n w d ell hell word c hc f P ∘ P.faceClass) (part ∘ P.faceClass)) : ℝ) ≤
          eta * Fintype.card (InteriorFace n w d ell hell word c hc f P) := by
  obtain ⟨K,hK,hh⟩ := uniform_genusZero_face_partition.{0} 15 eta heta
  refine ⟨K,hK,?_⟩
  intro n w d ell hell word c hc f P hs hb hm
  let U : Finset P.Face := Finset.univ.filter (Interior n w d ell hell word c hc f P)
  have hUm (F : P.Face) : F ∈ U ↔ Interior n w d ell hell word c hc f P F := by simp [U]
  have hd (F : P.Face) (hF : F ∈ U) :
      Nat.card {x : P.Dart // P.faceClass x = F} ≤ 15 := by
    have hi : ¬ (walkTarget n w d c hc f).isExterior ell hell (letterDart n w ∘ word)
        (letterWordClosed n w ell word) (P.index F.out) := by
      apply (interior_iff n w d ell hell word c hc f P F.out).mp
      rw [P.faceClass_out]
      exact (hUm F).mp hF
    have he : {x : P.Dart // P.faceClass x = F} ≃
        {x : P.Dart // P.pairing.face.SameCycle F.out x} :=
      Equiv.subtypeEquivRight (fun x => by
        rw [← P.faceClass_eq]
        exact ⟨fun h => (P.faceClass_out F).trans h.symm,
          fun h => h.symm.trans (P.faceClass_out F)⟩)
    rw [Nat.card_congr he,Nat.card_eq_fintype_card]
    exact exterior_interior_degree n w d ell hell (letterDart n w ∘ word)
      (letterWordClosed n w ell word) c hc f P hs hb hm F.out hi
  obtain ⟨I,inst,part,hsize,hcut⟩ := hh P.Dart P.pairing P.genusZero U hd
  let := inst
  have hcard : U.card = Fintype.card (InteriorFace n w d ell hell word c hc f P) := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight hUm)
  refine ⟨I,inst,part,?_,?_⟩
  · intro i
    have e : {F : InteriorFace n w d ell hell word c hc f P // part F.val = i} ≃
        {F // F ∈ U.filter (fun x => part x = i)} := {
      toFun := fun F => ⟨F.val.val,Finset.mem_filter.mpr ⟨(hUm _).mpr F.val.property,F.property⟩⟩
      invFun := fun F => ⟨⟨F.val,(hUm _).mp (Finset.mem_filter.mp F.property).1⟩,
        (Finset.mem_filter.mp F.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    rw [Fintype.card_congr e,Fintype.card_coe]
    exact hsize i
  · rw [hcard] at hcut
    simp only [← Nat.card_eq_fintype_card] at hcut ⊢
    simpa only [hUm,Function.comp_apply,WalkPicture.faceClass,RelativeCutContact] using hcut

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI

end
end

section

@[expose] public section


namespace OAI

noncomputable section

namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch WordPictures
open Occurrences.Shape
attribute [local instance] Classical.propDecidable

/-- Deterministic linear filling theorem, with a uniform cutoff for
all random tables and all original-letter null words, including the empty word. -/
theorem original_letter_linear_filling {α β δ : ℝ}
    (ha : 0 < α) (hb : 7*α < β) (hd : 0 < δ) :
    ∃ M : ℕ, 0 < M ∧ ∀ (n : ℕ)
      (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
      (d : (Fin 6 → Alphabet n) → Bool),
      Occurrences.GoodUpTo M α β δ (Sum.elim w d) →
      ∀ (ell : ℕ) (word : Fin ell → Alphabet n),
      PresentedGroup.mk (Relator n w d) (FreeGroup.mk (List.ofFn word)) = 1 →
      ∃ a, Homotopy (SimpleWordRelator n w d) (List.ofFn word) [] a ∧
        defectConstant α β δ * a ≤ 60 * (ell : ℝ) := by
  have hk := defectConstant_pos ha hb hd
  obtain ⟨K,hK,hpart⟩ := RelDisk.uniform_small_interior_partition
    (defectConstant α β δ / 4) (div_pos hk (by norm_num))
  refine ⟨8*K,Nat.mul_pos (by decide) hK,?_⟩
  intro n w d hgood ell word hnull
  rcases Nat.eq_zero_or_pos ell with he | hell
  · subst ell
    refine ⟨0,?_,by simp⟩
    simpa only [List.ofFn_zero] using (WordPictures.Homotopy.refl (R := SimpleWordRelator n w d) [])
  let c : Top n w → MacroGraph.graph.Dart → ℤ := fun _ _ => 0
  have hc : ∀ a e, c a e.symm = -c a e := by intros; simp [c]
  let f : FrozenCell n w d → ℤ := fun _ => 0
  obtain ⟨P,xs,hm,hs,hbig,hred,hrad,hboundary,hword,htag,_hor⟩ :=
    null_letter_word_normal_picture n w d ell word hell c hc f hnull
  obtain ⟨I,inst,part,hsize,hcut⟩ := hpart n w d ell hell word c hc f P hs hbig hm
  let := inst
  have hM (i : I) : 8 * Fintype.card
      {F : RelDisk.InteriorFace n w d ell hell word c hc f P // part F.val = i} ≤ 8*K :=
    Nat.mul_le_mul_left 8 (hsize i)
  have hface := RelDisk.partition_face_bound n w d ell hell word c hc f P xs hword htag
    part ha.le hgood hs hm hred hrad hbig hM
  obtain ⟨a,hfill,ha'⟩ := RelDisk.partition_filling_bound n w d ell hell word c hc f P
    xs hboundary hword htag part ha.le hk.le hgood hs hm hred hrad hbig hM
  refine ⟨a,hfill,?_⟩
  nlinarith

/-- The same theorem in list-word form, with an explicit positive
linear constant depending only on the fixed parameters. -/
theorem original_letter_linear_filling_list {α β δ : ℝ}
    (ha : 0 < α) (hb : 7*α < β) (hd : 0 < δ) :
    ∃ (M : ℕ) (C : ℝ), 0 < M ∧ 0 < C ∧ ∀ (n : ℕ)
      (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
      (d : (Fin 6 → Alphabet n) → Bool),
      Occurrences.GoodUpTo M α β δ (Sum.elim w d) →
      ∀ word : List (Alphabet n),
      PresentedGroup.mk (Relator n w d) (FreeGroup.mk word) = 1 →
      ∃ a, Homotopy (SimpleWordRelator n w d) word [] a ∧ (a : ℝ) ≤ C * word.length := by
  obtain ⟨M,hM,hh⟩ := original_letter_linear_filling ha hb hd
  have hk := defectConstant_pos ha hb hd
  refine ⟨M,60 / defectConstant α β δ,hM,div_pos (by norm_num) hk,?_⟩
  intro n w d hgood word hnull
  have he : List.ofFn word.get = word := List.ofFn_get word
  obtain ⟨a,hfill,ha'⟩ := hh n w d hgood word.length word.get (by rwa [he])
  refine ⟨a,he ▸ hfill,?_⟩
  calc
    (a : ℝ) ≤ (60 * word.length) / defectConstant α β δ :=
      (le_div_iff₀ hk).mpr (by nlinarith)
    _ = _ := by ring

end HyperbolicObstruction.ConeSkeleton
end

end OAI

end
end

section

@[expose] public section


namespace OAI

noncomputable section

namespace HyperbolicObstruction.IncidenceTemplate
open CoreGeometry LetterPresentation ConeSkeleton PictureSwitch WordPictures
open Occurrences.Shape
attribute [local instance] Classical.propDecidable

/-- One cutoff simultaneously enforces the original-letter linear filling and
unbounded closed-picture chain vanishing. It is selected before each alphabet
and realization. -/
def diagramCutoff (m : ℕ) : ℕ :=
  max (original_letter_linear_filling_list (samplingParameter_pos m)
      (by linarith [samplingParameter_pos m] : 7*samplingParameter m < 8*samplingParameter m)
      (samplingParameter_pos m)).choose
    (uniform_closed_picture_chain_zero.{0,0} (samplingParameter_pos m)
      (by linarith [samplingParameter_pos m] : 7*samplingParameter m < 8*samplingParameter m)
      (samplingParameter_pos m)).choose





end HyperbolicObstruction.IncidenceTemplate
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
universe u v z
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {G : Type v} [Group G] (voltage : Dart n w → G)
  (hv : ∀ e, voltage (rev n w e) = (voltage e)⁻¹)
  (hcell : ∀ a : Cell n w d, (List.ofFn (fun i => voltage (side n w d a i))).prod = 1)
variable {A : Type z} [AddCommGroup A]
  (c : G → Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ g a e, c g a e.symm = -c g a e) (f : G → FrozenCell n w d → A)

def liftedWalkTarget :=
  (actualCellCover n w d voltage hv hcell).target
    (fun g => walkWeight n w d (c g) (f g))
    (fun g s _ => walkWeight_opposite n w d (c g) (hc g) (f g) s)

def liftedFrozenTarget : FrozenTarget (liftedWalkTarget n w d voltage hv hcell c hc f) :=
  (actualCellCover n w d voltage hv hcell).frozenTarget
    (fun g => walkWeight n w d (c g) (f g))
    (fun g s _ => walkWeight_opposite n w d (c g) (hc g) (f g) s)
    (indexingFrozenTarget n w d)
    (fun g s => walkWeight_opposite n w d (c g) (hc g) (f g) s)

/-- Source closed-picture conclusion with independent signed coefficients for
EACH lift of every elementary cone triangle and frozen cell, and actual
prefix-product and cone-route coordinates. The cutoff is selected before
the realization, deck group, voltage and coefficients. -/
theorem uniform_actual_lifted_chain_zero {α β δ : ℝ}
    (ha : 0 < α) (hb : 7*α < β) (hd : 0 < δ) :
    ∃ M : ℕ, 0 < M ∧ ∀ (n : ℕ)
      (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
      (d : (Fin 6 → Alphabet n) → Bool),
      Occurrences.GoodUpTo M α β δ (Sum.elim w d) →
      ∀ (G : Type v) [Group G] (A : Type z) [AddCommGroup A]
        (voltage : Dart n w → G) (hv : ∀ e, voltage (rev n w e) = (voltage e)⁻¹)
        (hcell : ∀ a : Cell n w d, (List.ofFn (fun i => voltage (side n w d a i))).prod = 1)
        (c : G → Top n w → MacroGraph.graph.Dart → A)
        (hc : ∀ g a e, c g a e.symm = -c g a e) (f : G → FrozenCell n w d → A)
        (P : WalkPicture.{u} (liftedWalkTarget n w d voltage hv hcell c hc f)),
        P.FrozenMapped (liftedFrozenTarget n w d voltage hv hcell c hc f) → P.chain = 0 := by
  obtain ⟨M,hM,hh⟩ := uniform_lifted_picture_chain_zero.{u,v,z} ha hb hd
  refine ⟨M,hM,?_⟩
  intro n w d hgood G _ A _ voltage hv hcell c hc f P hm
  exact hh n w d hgood G A (actualCellCover n w d voltage hv hcell)
    (fun g => walkWeight n w d (c g) (f g))
    (fun g s => walkWeight_opposite n w d (c g) (hc g) (f g) s) P hm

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
namespace HyperbolicObstruction.IncidenceTemplate
open CoreGeometry LetterPresentation ConeSkeleton PictureSwitch WordPictures
open Occurrences.Shape
attribute [local instance] Classical.propDecidable

/-- A single diagonal cutoff for filling and the full LIFTED chain statement.
Nothing about a future picture, action, word, or deck group is sampled later. -/
def finalDiagramCutoff (m : ℕ) : ℕ :=
  max (diagramCutoff m)
    (uniform_actual_lifted_chain_zero.{0,0,0} (samplingParameter_pos m)
      (by linarith [samplingParameter_pos m] : 7*samplingParameter m < 8*samplingParameter m)
      (samplingParameter_pos m)).choose

def finalDiagramStage (m : ℕ) : SamplingStage m (samplingParameter m) :=
  rankSelectedStage finalDiagramCutoff m

lemma finalDiagramStage_good (m : ℕ) :
    Occurrences.GoodUpTo (finalDiagramCutoff m) (samplingParameter m) (8*samplingParameter m)
      (samplingParameter m) (Sum.elim (finalDiagramStage m).master (finalDiagramStage m).six) :=
  rankSelectedStage_good finalDiagramCutoff m


/-- All lifted cellular coefficients vanish for every mapped spherical picture
for the final selected arrays. Unlike projected chain sums, coefficients for
different deck translates of one cell may be chosen independently. -/
theorem finalDiagramStage_lifted_chain_zero (m : ℕ)
    (G : Type) [Group G] (A : Type) [AddCommGroup A]
    (voltage : Dart (finalDiagramStage m).size (finalDiagramStage m).master → G)
    (hv : ∀ e, voltage (rev (finalDiagramStage m).size (finalDiagramStage m).master e) = (voltage e)⁻¹)
    (hcell : ∀ a : Cell (finalDiagramStage m).size (finalDiagramStage m).master (finalDiagramStage m).six,
      (List.ofFn (fun i => voltage (side (finalDiagramStage m).size (finalDiagramStage m).master
        (finalDiagramStage m).six a i))).prod = 1)
    (c : G → Top (finalDiagramStage m).size (finalDiagramStage m).master → MacroGraph.graph.Dart → A)
    (hc : ∀ g a e, c g a e.symm = -c g a e)
    (f : G → FrozenCell (finalDiagramStage m).size (finalDiagramStage m).master (finalDiagramStage m).six → A)
    (P : WalkPicture.{0} (liftedWalkTarget (finalDiagramStage m).size (finalDiagramStage m).master
      (finalDiagramStage m).six voltage hv hcell c hc f))
    (hm : P.FrozenMapped (liftedFrozenTarget (finalDiagramStage m).size (finalDiagramStage m).master
      (finalDiagramStage m).six voltage hv hcell c hc f)) : P.chain = 0 := by
  let h := uniform_actual_lifted_chain_zero.{0,0,0} (samplingParameter_pos m)
    (by linarith [samplingParameter_pos m] : 7*samplingParameter m < 8*samplingParameter m)
    (samplingParameter_pos m)
  exact h.choose_spec.2 (finalDiagramStage m).size (finalDiagramStage m).master (finalDiagramStage m).six
    ((finalDiagramStage_good m).mono (le_max_right _ _)) G A voltage hv hcell c hc f P hm



end HyperbolicObstruction.IncidenceTemplate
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
universe u v

/-- One (unoriented) elementary top triangle per actual macro edge. The finite
vertex numbering only chooses signs; it does not identify different edges. -/
abbrev MacroCell := {e : Sym2 MacroGraph.Vertex // e ∈ MacroGraph.graph.edgeSet}

def macroCell (e : MacroGraph.graph.Dart) : MacroCell := ⟨e.edge,e.edge_mem⟩
lemma macroCell_symm (e : MacroGraph.graph.Dart) : macroCell e.symm = macroCell e := by
  apply Subtype.ext
  exact e.edge_symm

def macroOrientation (e : MacroGraph.graph.Dart) : ℤ :=
  if Fintype.equivFin MacroGraph.Vertex e.fst < Fintype.equivFin MacroGraph.Vertex e.snd
    then 1 else -1

lemma macroOrientation_symm (e : MacroGraph.graph.Dart) :
    macroOrientation e.symm = -macroOrientation e := by
  have hne : Fintype.equivFin MacroGraph.Vertex e.fst ≠ Fintype.equivFin MacroGraph.Vertex e.snd :=
    fun h => e.fst_ne_snd ((Fintype.equivFin _).injective h)
  change (if Fintype.equivFin MacroGraph.Vertex e.snd < Fintype.equivFin MacroGraph.Vertex e.fst
    then (1:ℤ) else -1) = - (if Fintype.equivFin MacroGraph.Vertex e.fst <
      Fintype.equivFin MacroGraph.Vertex e.snd then 1 else -1)
  rcases lt_or_gt_of_ne hne with h | h
  · rw [if_pos h,if_neg (not_lt_of_ge h.le)]
  · rw [if_pos h,if_neg (not_lt_of_ge h.le)]; norm_num

variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool) (G : Type v)

/-- Integral chains with independent coordinates for every deck translate of
an elementary top triangle, fan triangle, square, or six-cell. No topological
realization or equation on these chains is part of the definition. -/
abbrev LiftedCellularChain := (G × ((Top n w × MacroCell) ⊕ FrozenCell n w d)) →₀ ℤ




variable [Group G] (voltage : Dart n w → G)
  (hv : ∀ e, voltage (rev n w e) = (voltage e)⁻¹)
  (hcell : ∀ a : Cell n w d, (List.ofFn (fun i => voltage (side n w d a i))).prod = 1)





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
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

/-- The actual original marked presentation supplies the deck labels, via
fixed fan routes; the larger auxiliary polygon bouquet group is not used. -/
def letterVoltage (e : Dart n w) : LetterPresentation.Group n w d :=
  PresentedGroup.mk (Relator n w d) (FreeGroup.mk (collapse n w e))

lemma letterVoltage_rev (e : Dart n w) :
    letterVoltage n w d (rev n w e) = (letterVoltage n w d e)⁻¹ := by
  simp only [letterVoltage,collapse_rev,← FreeGroup.inv_mk,map_inv]

lemma letterVoltage_word (z : List (Dart n w)) :
    (z.map (letterVoltage n w d)).prod =
      PresentedGroup.mk (Relator n w d) (FreeGroup.mk (z.flatMap (collapse n w))) := by
  induction z with
  | nil => simp only [List.map_nil,List.prod_nil,List.flatMap_nil,← FreeGroup.one_eq_mk,map_one]
  | cons e z ih =>
    simp only [List.map_cons,List.prod_cons,List.flatMap_cons,← FreeGroup.mul_mk,map_mul,← ih]
    rfl

lemma letterVoltage_cell (a : Cell n w d) :
    (List.ofFn (fun i => letterVoltage n w d (side n w d a i))).prod = 1 := by
  have heq := letterVoltage_word n w d (List.ofFn (side n w d a))
  simp only [List.map_ofFn,Function.comp_def] at heq
  rw [heq]
  obtain ⟨_, _, filling⟩ := cell_collapse_filling n w d a
  have he := WordPictures.sound filling
  apply PresentedGroup.mk_eq_one_iff.mpr
  have hm := PresentedGroup.mk_eq_one_iff.mp he
  rw [simple_presentation_normalClosure] at hm
  exact hm

lemma letterVoltage_letter (a : Alphabet n) :
    letterVoltage n w d (letterDart n w a) = LetterPresentation.letter n w d a := by
  simp only [letterVoltage,collapse_letter,LetterPresentation.letter,freeLetter_mk]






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

lemma macroCell_representative (c : MacroCell) :
    ∃ e : MacroGraph.graph.Dart, macroCell e = c ∧ macroOrientation e = 1 := by
  have h : ∃ e : MacroGraph.graph.Dart, macroCell e = c := by
    rcases c with ⟨c,hc⟩
    induction c using Sym2.inductionOn with
    | hf a b => exact ⟨⟨(a,b),hc⟩,rfl⟩
  obtain ⟨e,he⟩ := h
  by_cases ho : macroOrientation e = 1
  · exact ⟨e,he,ho⟩
  · refine ⟨e.symm,(macroCell_symm e).trans he,?_⟩
    rw [macroOrientation_symm]
    have hn : macroOrientation e = -1 := by
      have hh : macroOrientation e = 1 ∨ macroOrientation e = -1 := by
        unfold macroOrientation
        split_ifs <;> simp
      exact hh.resolve_left ho
    rw [hn]; norm_num

/-- A canonical positive orientation, with exactly ONE elementary triangle
per unoriented macro edge. No redundant simple-cycle disks are introduced. -/
def macroCellDart (c : MacroCell) : MacroGraph.graph.Dart := (macroCell_representative c).choose
lemma macroCellDart_cell (c : MacroCell) : macroCell (macroCellDart c) = c :=
  (macroCell_representative c).choose_spec.1
lemma macroCellDart_orientation (c : MacroCell) : macroOrientation (macroCellDart c) = 1 :=
  (macroCell_representative c).choose_spec.2

variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

/-- The actual pre-compression finite incidence data:
old fan apices, separate top apices, every labelled radial edge, and elementary
triangles. This data is not claimed to be a constructed topological CW space. -/
abbrev ElementaryVertex := Vertex n w ⊕ Top n w
abbrev ElementaryEdge := Edge n w ⊕ (Top n w × MacroGraph.Vertex)
abbrev ElementaryDart := ElementaryEdge n w × Bool
abbrev ElementaryCell := (Top n w × MacroCell) ⊕ FrozenCell n w d

def elementaryOld (e : Dart n w) : ElementaryDart n w := (.inl e.1,e.2)
def elementaryRev (e : ElementaryDart n w) : ElementaryDart n w := (e.1,!e.2)
def elementaryStart : ElementaryDart n w → ElementaryVertex n w
  | (.inl e,b) => .inl (start n w (e,b))
  | (.inr a,true) => .inr a.1
  | (.inr a,false) => .inl (macroVertex n w a.1 a.2)

lemma elementaryRev_rev (e : ElementaryDart n w) :
    elementaryRev n w (elementaryRev n w e) = e := by
  rcases e with ⟨e,b⟩; cases b <;> rfl

lemma elementaryOld_rev (e : Dart n w) :
    elementaryOld n w (rev n w e) = elementaryRev n w (elementaryOld n w e) := rfl

/-- The three literal sides of a top cone triangle, including its two new
radial edges; arbitrary repeated OLD endpoints remain allowed. -/
def elementaryTriangle (a : Top n w) (e : MacroGraph.graph.Dart) : Fin 3 → ElementaryDart n w :=
  ![(.inr (a,e.fst),true), elementaryOld n w (macroStep n w a e.adj), (.inr (a,e.snd),false)]

lemma elementaryTriangle_closed (a : Top n w) (e : MacroGraph.graph.Dart) (i : Fin 3) :
    elementaryStart n w (elementaryTriangle n w a e (finRotate 3 i)) =
      elementaryStart n w (elementaryRev n w (elementaryTriangle n w a e i)) := by
  fin_cases i
  · change Sum.inl (start n w (macroStep n w a e.adj)) = Sum.inl (macroVertex n w a e.fst)
    exact congrArg Sum.inl (macroStep_start n w a e.adj)
  · change Sum.inl (macroVertex n w a e.snd) = Sum.inl (start n w (rev n w (macroStep n w a e.adj)))
    exact congrArg Sum.inl (macroStep_end n w a e.adj).symm
  · rfl

def elementarySize : ElementaryCell n w d → ℕ
  | .inl _ => 3
  | .inr a => (frozenBoundary n w d).size a

def elementarySide : (a : ElementaryCell n w d) → Fin (elementarySize n w d a) → ElementaryDart n w
  | .inl a => elementaryTriangle n w a.1 (macroCellDart a.2)
  | .inr a => fun i => elementaryOld n w ((frozenBoundary n w d).label a i)

/-- Full boundary certificate for the actual elementary two-cells. -/
def elementaryBoundary : PolygonTarget.Boundary (ElementaryCell n w d) (ElementaryDart n w)
    (ElementaryVertex n w) where
  size := elementarySize n w d
  positive := by rintro (a|a); exact Nat.zero_lt_succ _; exact (frozenBoundary n w d).positive a
  label := elementarySide n w d
  start := elementaryStart n w
  rev := elementaryRev n w
  inv := elementaryRev_rev n w
  closed := by
    rintro (a|a) i
    · exact elementaryTriangle_closed n w a.1 (macroCellDart a.2) i
    · exact congrArg Sum.inl ((frozenBoundary n w d).closed a i)


variable {G : Type*} [Group G] (v : Dart n w → G)
  (hv : ∀ e, v (rev n w e) = (v e)⁻¹)
  (hcell : ∀ a : Cell n w d, (List.ofFn (fun i => v (side n w d a i))).prod = 1)

/-- Extension to the actual top radial edges. Deck coordinates of a top lift
are measured at its apex, so all of its elementary triangles have the same
apex coordinate used by `LiftedCellularChain`. -/
def elementaryVoltage : ElementaryDart n w → G
  | (.inl e,b) => v (e,b)
  | (.inr a,true) => macroPotential n w v a.1 a.2
  | (.inr a,false) => (macroPotential n w v a.1 a.2)⁻¹

include hv in
lemma elementaryVoltage_rev (e : ElementaryDart n w) :
    elementaryVoltage n w v (elementaryRev n w e) = (elementaryVoltage n w v e)⁻¹ := by
  rcases e with ⟨e|a,b⟩
  · exact hv (e,b)
  · cases b <;> simp [elementaryVoltage,elementaryRev]

include hv hcell in
lemma elementaryVoltage_triangle (a : Top n w) (e : MacroGraph.graph.Dart) :
    (List.ofFn (fun i => elementaryVoltage n w v (elementaryTriangle n w a e i))).prod = 1 := by
  have he := macroPotential_edge n w d v hv hcell a e.adj
  simp only [elementaryTriangle,List.ofFn_succ,List.ofFn_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,
    List.prod_cons,List.prod_nil,elementaryOld,elementaryVoltage,mul_one]
  rw [← mul_assoc,he,mul_inv_cancel]

include hv hcell in
lemma elementaryVoltage_cell (a : ElementaryCell n w d) :
    (List.ofFn (fun i => elementaryVoltage n w v (elementarySide n w d a i))).prod = 1 := by
  rcases a with a|a
  · exact elementaryVoltage_triangle n w d v hv hcell a.1 (macroCellDart a.2)
  · exact hcell (frozenCell n w d a)

/-- Unconditional original-group values on the actual pre-compression cells. -/
lemma elementaryLetterVoltage_cell (a : ElementaryCell n w d) :
    (List.ofFn (fun i => elementaryVoltage n w (letterVoltage n w d)
      (elementarySide n w d a i))).prod = 1 :=
  elementaryVoltage_cell n w d (letterVoltage n w d)
    (letterVoltage_rev n w d) (letterVoltage_cell n w d) a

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
variable {G : Type*} [Group G] (v : Dart n w → G)
  (hv : ∀ e, v (rev n w e) = (v e)⁻¹)
  (hcell : ∀ a : Cell n w d, (List.ofFn (fun i => v (side n w d a i))).prod = 1)

/-- Deck offset from the specified basepoint of each literal elementary cell.
For a triangle, that basepoint is its top apex; for a frozen cell it is the
initial vertex of the fixed boundary indexing. -/
def elementaryOffset (a : ElementaryCell n w d) (i : Fin (elementarySize n w d a)) : G :=
  ((List.ofFn (fun j => elementaryVoltage n w v (elementarySide n w d a j))).take i.val).prod

include hv hcell in
lemma elementaryOffset_next (a : ElementaryCell n w d) (i : Fin (elementarySize n w d a)) :
    elementaryOffset n w d v a (finRotate _ i) =
      elementaryOffset n w d v a i * elementaryVoltage n w v (elementarySide n w d a i) :=
  group_prefix_rotate _ (elementaryVoltage_cell n w d v hv hcell a) i

/-- Apex coordinate of a triangle lift is exactly its independent chain index. -/
lemma elementaryOffset_triangle_zero (a : Top n w) (c : MacroCell) :
    elementaryOffset n w d v (.inl (a,c)) (0 : Fin 3) = 1 := rfl

lemma elementaryOffset_triangle_one (a : Top n w) (c : MacroCell) :
    elementaryOffset n w d v (.inl (a,c)) (1 : Fin 3) =
      macroPotential n w v a (macroCellDart c).fst := by
  change ((List.ofFn (fun j : Fin 3 => elementaryVoltage n w v
    (elementaryTriangle n w a (macroCellDart c) j))).take 1).prod = _
  simp [elementaryTriangle,List.ofFn_succ,elementaryVoltage]

include hv hcell in
lemma elementaryOffset_triangle_two (a : Top n w) (c : MacroCell) :
    elementaryOffset n w d v (.inl (a,c)) (2 : Fin 3) =
      macroPotential n w v a (macroCellDart c).snd := by
  have he := macroPotential_edge n w d v hv hcell a (macroCellDart c).adj
  change ((List.ofFn (fun j : Fin 3 => elementaryVoltage n w v
    (elementaryTriangle n w a (macroCellDart c) j))).take 2).prod = _
  simpa [elementaryTriangle,List.ofFn_succ,elementaryVoltage,elementaryOld] using he

/-- Literal elementary boundary incidence in the voltage cover, at every deck
translate, including the wraparound side. No covering-space or CW-realization
assertion is made by this finite incidence construction. -/
def elementaryLiftedBoundary : PolygonTarget.Boundary
    (G × ElementaryCell n w d) (G × ElementaryDart n w) (G × ElementaryVertex n w) where
  size a := elementarySize n w d a.2
  positive a := (elementaryBoundary n w d).positive a.2
  label a i := (a.1 * elementaryOffset n w d v a.2 i, elementarySide n w d a.2 i)
  start e := (e.1, elementaryStart n w e.2)
  rev e := (e.1 * elementaryVoltage n w v e.2, elementaryRev n w e.2)
  inv e := by
    apply Prod.ext
    · simp only [elementaryVoltage_rev n w v hv,mul_inv_cancel_right]
    · exact elementaryRev_rev n w e.2
  closed a i := by
    apply Prod.ext
    · exact (congrArg (a.1 * ·) (elementaryOffset_next n w d v hv hcell a.2 i)).trans
        (mul_assoc _ _ _).symm
    · exact (elementaryBoundary n w d).closed a.2 i

/-- The actual original quotient supplies every triangle and frozen-cell lift;
no relator equations or nonvacuity properties are added as hypotheses. -/
def elementaryLetterLiftedBoundary :=
  elementaryLiftedBoundary n w d (letterVoltage n w d)
    (letterVoltage_rev n w d) (letterVoltage_cell n w d)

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

/-! Cochain extension with literal initial-sheet coordinates for every collar
triangle. Its only algebraic input is the precise polygon boundary equation. -/
noncomputable section

namespace HyperbolicObstruction.FinitePolygonModel.Data
variable {V E C G B : Type*}
  [DecidableEq V] [DecidableEq E] [DecidableEq C] [Group G] [AddCommGroup B]
  (P : Data V E C) (v : E → G) (w : G × E → B)

def signedCochain (g : G) (e : E × Bool) : B :=
  if e.2 then w (g,e.1) else -w (g*(v e.1)⁻¹,e.1)


variable (T : G → P.Position → Fin 3 → B)
def triangleWeight (g : G) (q : P.Position) : B := T g q 0 - T g q 1 + T g q 2




variable (hc : ∀ c, (List.ofFn (fun i => signed v (P.side c i))).prod = 1)
variable (hw : ∀ d c, (∑ i : Fin (P.size c),
    signedCochain v w (d*((List.ofFn (fun i => signed v (P.side c i))).take i.val).prod) (P.side c i)) =
    ∑ i : Fin (P.size c), ∑ j : Fin 3,
      P.triangleWeight T (d*P.cornerOffset v ⟨c,(i,j)⟩) ⟨c,(i,j)⟩)




end HyperbolicObstruction.FinitePolygonModel.Data
end

end OAI

end
end

module

public import Mathlib
public import Submission.M40
public import Submission.M58
public import Submission.M76
public import Submission.M80
public import Submission.M81
public import Submission.M83
set_option autoImplicit true
set_option maxHeartbeats 800000


-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/Pinned.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/StarModelFurther.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/StarActual.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/StarVariance.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/ExtensionConditioning.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/StarFiber.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/LeafFiber.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/Deviation.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/StarMean.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/StarError.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/StarRate.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/StarCoupling.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/CouplingError.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/Test.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/FiniteSelection.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/TableSelection.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/Presentation.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/ConeSkeleton.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/ConeGraph.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/PresentationDisk.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/Coincidence.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/Occurrence.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/Shape.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/RankCollection.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/RestrictOccurrence.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/WeightedRank.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/LocalWeightedRank.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/Fragment.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/FiniteSampling.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/DiagonalSampling.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/SamplingStage.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/RankSelection.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/RankSampling.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/IndexedPictureFold.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/IndexedPictureReduction.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/IndexedDiskUniqueness.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

section

@[expose] public section


namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace PinnedAssignments
variable {W F A : Type*} [Fintype W] [Fintype A]
  [DecidableEq W] [DecidableEq F] [DecidableEq A]

abbrev Free (P : Finset W) := {v : W // v ∉ P}

def extend (P : Finset W) (ξ : W → A) (σ : Free P → A) (v : W) : A :=
  if h : v ∈ P then ξ v else σ ⟨v,h⟩

omit [Fintype W] [Fintype A] [DecidableEq A] in
@[simp] lemma extend_free (P : Finset W) (ξ : W → A) (σ : Free P → A) (v : Free P) :
    extend P ξ σ v.val = σ v := by simp [extend,v.property]

omit [Fintype W] [Fintype A] [DecidableEq A] in
@[simp] lemma extend_pin (P : Finset W) (ξ : W → A) (σ : Free P → A) (v : W) (h : v ∈ P) :
    extend P ξ σ v = ξ v := by simp [extend,h]

def support (P E : Finset W) : Finset (Free P) := Finset.univ.filter (fun v => v.val ∈ E)

@[simp] lemma mem_support (P E : Finset W) (v : Free P) : v ∈ support P E ↔ v.val ∈ E := by
  simp [support]

lemma card_support (P E : Finset W) : (support P E).card = (E \ P).card := by
  classical
  let e : (support P E) ≃ ↥(E \ P) :=
    { toFun := fun v => ⟨v.val.val,Finset.mem_sdiff.mpr ⟨(mem_support _ _ _).mp v.property,v.val.property⟩⟩
      invFun := fun v => ⟨⟨v.val,(Finset.mem_sdiff.mp v.property).2⟩,
        (mem_support _ _ _).mpr (Finset.mem_sdiff.mp v.property).1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [Fintype.card_coe] using Fintype.card_congr e

lemma support_biUnion {S : Type*} [DecidableEq S] (P : Finset W)
    (J : Finset S) (E : S → Finset W) :
    J.biUnion (fun s => support P (E s)) = support P (J.biUnion E) := by
  ext v
  simp

/-- Injectivity is imposed separately on each coordinate field, not globally. -/
def Fieldwise (tag : W → F) (σ : W → A) : Prop :=
  ∀ v w, tag v = tag w → σ v = σ w → v = w

instance (tag : W → F) (σ : W → A) : Decidable (Fieldwise tag σ) :=
  inferInstanceAs (Decidable (∀ v w, tag v = tag w → σ v = σ w → v = w))

def PinFieldwise (tag : W → F) (P : Finset W) (ξ : W → A) : Prop :=
  ∀ v ∈ P, ∀ w ∈ P, tag v = tag w → ξ v = ξ w → v = w

def candidates (tag : W → F) (P : Finset W) (ξ : W → A) : Finset (Free P → A) :=
  Finset.univ.filter (fun σ => Fieldwise tag (extend P ξ σ))

lemma embedding_mem (tag : W → F) (P : Finset W) (ξ : W → A)
    (hξ : PinFieldwise tag P ξ)
    (f : Free P ↪ {a : A // a ∉ P.image ξ}) :
    (fun v => (f v).val) ∈ candidates tag P ξ := by
  classical
  simp only [candidates, Finset.mem_filter, Finset.mem_univ, true_and]
  intro v w ht he
  by_cases hv : v ∈ P <;> by_cases hw : w ∈ P
  · exact hξ v hv w hw ht (by simpa [extend,hv,hw] using he)
  · have hh : ξ v = (f ⟨w,hw⟩).val := by simpa [extend,hv,hw] using he
    exact False.elim ((f ⟨w,hw⟩).property (hh ▸ Finset.mem_image_of_mem ξ hv))
  · have hh : (f ⟨v,hv⟩).val = ξ w := by simpa [extend,hv,hw] using he
    exact False.elim ((f ⟨v,hv⟩).property (hh.symm ▸ Finset.mem_image_of_mem ξ hw))
  · have hh : f ⟨v,hv⟩ = f ⟨w,hw⟩ := Subtype.ext (by simpa [extend,hv,hw] using he)
    exact congrArg Subtype.val (f.injective hh)

lemma candidates_lower (tag : W → F) (P : Finset W) (ξ : W → A)
    (hξ : PinFieldwise tag P ξ) (hN : 4 * Fintype.card W ≤ Fintype.card A) :
    ((Fintype.card A : ℝ) / 2) ^ Fintype.card (Free P) ≤ (candidates tag P ξ).card := by
  apply BernoulliCandidates.card_lower_half _ (P.image ξ) (embedding_mem tag P ξ hξ)
  have h₁ := Finset.card_image_le (s := P) (f := ξ)
  have h₂ := Finset.card_le_univ P
  have h₃ := Fintype.card_subtype_le (fun v : W => v ∉ P)
  change Fintype.card (Free P) ≤ Fintype.card W at h₃
  omega

omit [Fintype A] [DecidableEq W] [DecidableEq F] [DecidableEq A] in
lemma permutations (tag : W → F) (P : Finset W) (ξ ζ : W → A)
    (hξ : PinFieldwise tag P ξ) (hζ : PinFieldwise tag P ζ) :
    ∃ π : F → Equiv.Perm A, ∀ v ∈ P, π (tag v) (ξ v) = ζ v := by
  classical
  have h (f : F) : ∃ π : Equiv.Perm A, ∀ v : {v : P // tag v.val = f},
      π (ξ v.val.val) = ζ v.val.val := by
    apply Equiv.Perm.exists_extending_pair
    · intro v w he
      apply Subtype.ext
      apply Subtype.ext
      exact hξ _ v.val.property _ w.val.property (v.property.trans w.property.symm) he
    · intro v w he
      apply Subtype.ext
      apply Subtype.ext
      exact hζ _ v.val.property _ w.val.property (v.property.trans w.property.symm) he
  choose π hπ using h
  exact ⟨π,fun v hv => hπ (tag v) ⟨⟨v,hv⟩,rfl⟩⟩

lemma card_candidates_eq (tag : W → F) (P : Finset W) (ξ ζ : W → A)
    (hξ : PinFieldwise tag P ξ) (hζ : PinFieldwise tag P ζ) :
    (candidates tag P ξ).card = (candidates tag P ζ).card := by
  classical
  obtain ⟨π,hπ⟩ := permutations tag P ξ ζ hξ hζ
  let e : (Free P → A) ≃ (Free P → A) := Equiv.piCongrRight (fun v => π (tag v.val))
  have hext (σ : Free P → A) (v : W) : extend P ζ (e σ) v = π (tag v) (extend P ξ σ v) := by
    by_cases hv : v ∈ P
    · simp [extend,hv,hπ v hv]
    · simp [extend,hv,e]
  have hm (σ : Free P → A) : e σ ∈ candidates tag P ζ ↔ σ ∈ candidates tag P ξ := by
    simp only [candidates, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h v w ht hvw
      apply h v w ht
      simp only [hext, ht, hvw]
    · intro h v w ht hvw
      rw [hext,hext,ht] at hvw
      exact h v w ht ((π (tag w)).injective hvw)
  let ec : (candidates tag P ξ) ≃ (candidates tag P ζ) :=
    { toFun := fun σ => ⟨e σ.val,(hm σ.val).mpr σ.property⟩
      invFun := fun τ => ⟨e.symm τ.val,(hm (e.symm τ.val)).mp (by simp [τ.property])⟩
      left_inv := fun σ => Subtype.ext (e.symm_apply_apply σ.val)
      right_inv := fun τ => Subtype.ext (e.apply_symm_apply τ.val) }
  simpa only [Fintype.card_coe] using Fintype.card_congr ec

end PinnedAssignments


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
open scoped BigOperators
namespace HyperbolicObstruction

namespace StarModel
variable {F B A : Type*}

lemma fieldwise_iff (U : Finset F) (σ : Var (B := B) U → A) :
    PinnedAssignments.Fieldwise (field U) σ ↔ InjectiveFields U σ := by
  constructor
  · intro h f j k he
    have hh := h (.inr (j,f)) (.inr (k,f)) rfl he
    exact congrArg (fun v : B × {f : F // f ∉ U} => v.1) (Sum.inr.inj hh)
  · intro h v w ht he
    cases v with
    | inl f =>
      cases w with
      | inl g => exact congrArg Sum.inl (Subtype.ext ht)
      | inr kg => exact False.elim (kg.2.property ((show f.val = kg.2.val from ht) ▸ f.property))
    | inr jf =>
      cases w with
      | inl g => exact False.elim (jf.2.property ((show g.val = jf.2.val from ht.symm) ▸ g.property))
      | inr kg =>
        obtain ⟨j,f⟩ := jf
        obtain ⟨k,g⟩ := kg
        have hfg : f = g := Subtype.ext ht
        subst g
        exact congrArg (fun j => Sum.inr (j,f)) (h f he)

end StarModel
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
namespace StarModel
variable {F R B : Type*} [Fintype F] [Fintype R] [Fintype B]
  [DecidableEq F] [DecidableEq R] [DecidableEq B] [Nonempty B]

omit [Fintype F] [DecidableEq R] [DecidableEq B] in
lemma sum_array_le (support : R → Finset F) (U : Finset F) (c : R → ℝ)
    (hc : ∀ r, 0 ≤ c r) (J : Finset (Pos (B := B) support U)) :
    (∑ s ∈ J, c (array support U s)) ≤ (Fintype.card B : ℝ) * ∑ r, c r := by
  calc
    _ ≤ ∑ s : Pos (B := B) support U, c (array support U s) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun s _ _ => hc _)
    _ ≤ _ := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      change (∑ r : {r : R // support r ⊆ U}, c r.val) +
        (∑ _j : B, ∑ r : {r : R // ¬support r ⊆ U}, c r.val) ≤ _
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Fintype.sum_subtype_add_sum_subtype (fun r => support r ⊆ U) c]
      have hn : (1 : ℝ) ≤ Fintype.card B := by exact_mod_cast Fintype.card_pos (α := B)
      have ha : 0 ≤ ∑ r : {r : R // support r ⊆ U}, c r.val := Finset.sum_nonneg (fun _ _ => hc _)
      nlinarith

end StarModel
namespace IncidenceTemplate
variable {B : Type*} [Fintype B] [DecidableEq B] [Nonempty B]

omit [DecidableEq B] in
lemma star_surcharge {α β δ : ℝ} (ha : 0 ≤ α) (hb : 7 * α ≤ β) (hd : 0 ≤ δ)
    (U : Finset Field) (J : Finset (StarModel.Pos (B := B) rowSupport U)) :
    (∑ s ∈ J, rowSurcharge α β δ (StarModel.array rowSupport U s)) ≤
      (Fintype.card B : ℝ) * (β + 90 * δ) := by
  rw [← rowSurcharge_sum]
  exact StarModel.sum_array_le rowSupport U _ (rowSurcharge_nonneg ha hb hd) J

lemma star_leaf_actual_gap {α β δ : ℝ} (ha : 0 ≤ α) (hb : 7 * α ≤ β) (hd : 0 ≤ δ)
    (U : Finset Field) (e : Field) (he : e ∉ U)
    (gap : ∀ W, W.Nonempty → Disjoint U W → 1 ≤ pattern.exponent (U ∪ W) - pattern.exponent U)
    (J : Finset (StarModel.Pos (B := B) rowSupport U)) (hJ : J.Nonempty) :
    1 - (Fintype.card B : ℝ) * (β + 90 * δ) ≤
      (((J.biUnion (StarModel.rowSupport rowSupport U)) \ StarModel.leafPins U e).card : ℝ) -
        ∑ s ∈ J, actualRowCost α β δ (StarModel.array rowSupport U s) := by
  have hcrit := StarModel.leaf_critical_gap pattern U e he
    (fun W => by rw [pattern_exponent]; exact criticalExponent_lower W) rowSupport_card gap J hJ
  have hc : (1 : ℝ) ≤
      (((J.biUnion (StarModel.rowSupport rowSupport U)) \ StarModel.leafPins U e).card : ℝ) -
        ∑ s ∈ J, (rowCost (StarModel.array rowSupport U s) : ℝ) := by
    exact_mod_cast hcrit
  have hs := star_surcharge ha hb hd U J
  simp only [actualRowCost,Finset.sum_add_distrib]
  linarith

end IncidenceTemplate

namespace PinnedAssignments
variable {W F A S I : Type*} [Fintype W] [Fintype F] [Fintype A] [Fintype S] [Fintype I]
  [DecidableEq W] [DecidableEq F] [DecidableEq A] [DecidableEq S] [DecidableEq I] [Nonempty A]

omit [Fintype F] in
/-- The generic variance estimate after pinning named coordinates, with the
cardinality bound produced from fieldwise injectivity. -/
theorem relative_variance (tag : W → F) (P : Finset W) (ξ : W → A)
    (hξ : PinFieldwise tag P ξ) (hN : 4 * Fintype.card W ≤ Fintype.card A)
    (row : (W → A) → S → I) (E : S → Finset W)
    (read : ∀ σ τ s, row σ s = row τ s → ∀ v ∈ E s, σ v = τ v)
    (inj : ∀ σ, Fieldwise tag σ → Function.Injective (row σ))
    (p : I → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (c : S → ℝ)
    (prob : ∀ σ s, p (row σ s) = (Fintype.card A : ℝ) ^ (-c s))
    {ε : ℝ} (gap : ∀ J : Finset S, J.Nonempty →
      ε ≤ (((J.biUnion E) \ P).card : ℝ) - ∑ s ∈ J, c s) :
    (FiniteLaw.bernoulliProduct p hp).variance
      (fun w => (BernoulliCandidates.count (fun σ => row (extend P ξ σ)) (candidates tag P ξ) w : ℝ)) ≤
    Fintype.card (BernoulliCandidates.OverlapType S) * 2 ^ Fintype.card (Free P) *
      (Fintype.card A : ℝ) ^ (-ε) *
      ((FiniteLaw.bernoulliProduct p hp).expect
        (fun w => (BernoulliCandidates.count (fun σ => row (extend P ξ σ)) (candidates tag P ξ) w : ℝ))) ^ 2 := by
  apply BernoulliCandidates.relative_variance_power
    (fun σ => row (extend P ξ σ)) (fun s => support P (E s))
    _ p hp (candidates tag P ξ) _ c _ (candidates_lower tag P ξ hξ hN)
  · intro J hJ
    rw [support_biUnion,card_support]
    exact gap J hJ
  · intro σ τ s he v hv
    have hh := read (extend P ξ σ) (extend P ξ τ) s he v.val ((mem_support _ _ _).mp hv)
    simpa only [extend_free] using hh
  · intro σ hσ
    exact inj _ (Finset.mem_filter.mp hσ).2
  · intro σ _ s
    exact prob _ s

end PinnedAssignments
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
namespace StarModel
variable {F R B A : Type*} [Fintype F] [Fintype R] [Fintype B] [Fintype A]
  [DecidableEq F] [DecidableEq R] [DecidableEq B] [DecidableEq A] [Nonempty B]

abbrev leafCount (support : R → Finset F) (U : Finset F) (e : F) (ξ : Var (B := B) U → A) :=
  BernoulliCandidates.count
    (fun σ => row support U (PinnedAssignments.extend (leafPins U e) ξ σ))
    (PinnedAssignments.candidates (field U) (leafPins U e) ξ)

abbrev extensionCount (support : R → Finset F) (U : Finset F) (j₀ : B) (ξ : Var (B := B) U → A) :=
  BernoulliCandidates.count
    (fun σ s => row support U (PinnedAssignments.extend (branchPins U j₀) ξ σ) (extPos support U j₀ s))
    (PinnedAssignments.candidates (field U) (branchPins U j₀) ξ)

omit [Fintype B] [Fintype A] [DecidableEq A] [Nonempty B] in
lemma branch_pin_fieldwise (U : Finset F) (j₀ : B) (ξ : Var (B := B) U → A) :
    PinnedAssignments.PinFieldwise (field U) (branchPins U j₀) ξ := by
  intro v hv w hw ht _
  obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hw
  simp only [field_coord] at ht
  exact congrArg (coord U j₀) ht

omit [Fintype F] [Fintype R] [Fintype B] [Fintype A]
    [DecidableEq R] [DecidableEq B] [DecidableEq A] in
lemma ext_injective (support : R → Finset F) (U : Finset F) (j₀ : B)
    (σ : Var (B := B) U → A) (hσ : PinnedAssignments.Fieldwise (field U) σ) :
    Function.Injective (fun s => row support U σ (extPos support U j₀ s)) :=
  (row_injective support U σ ((fieldwise_iff U σ).mp hσ)).comp (extPos_injective support U j₀)

omit [Fintype F] in
lemma ext_surcharge_le (support : R → Finset F) (U : Finset F) (j₀ : B) (c : R → ℝ)
    (hc : ∀ r, 0 ≤ c r) (J : Finset (ExtPos support U j₀)) :
    (∑ s ∈ J, c s.2.val) ≤ (Fintype.card B : ℝ) * ∑ r, c r := by
  have hsum : (∑ s ∈ J, c s.2.val) =
      ∑ s ∈ J.image (extPos support U j₀), c (array support U s) := by
    rw [Finset.sum_image (fun _ _ _ _ h => extPos_injective support U j₀ h)]
    rfl
  rw [hsum]
  exact sum_array_le support U c hc _

end StarModel
namespace IncidenceTemplate

/-- Named finite instances avoid repeatedly synthesizing the literal nested subtype. -/
instance instRowFintype : Fintype Row := inferInstance
instance instFieldFintype : Fintype Field := inferInstance

variable {B A : Type*} [Fintype B] [Fintype A] [DecidableEq B] [DecidableEq A]
  [Nonempty B] [Nonempty A]

lemma star_extension_actual_gap {α β δ : ℝ} (ha : 0 ≤ α) (hb : 7 * α ≤ β) (hd : 0 ≤ δ)
    (U : Finset Field) (j₀ : B)
    (gap : ∀ W, W.Nonempty → Disjoint U W → 1 ≤ pattern.exponent (U ∪ W) - pattern.exponent U)
    (J : Finset (StarModel.ExtPos rowSupport U j₀)) (hJ : J.Nonempty) :
    1 - (Fintype.card B : ℝ) * (β + 90 * δ) ≤
      (((J.biUnion (fun s => StarModel.rowSupport rowSupport U (StarModel.extPos rowSupport U j₀ s))) \ StarModel.branchPins U j₀).card : ℝ) -
        ∑ s ∈ J, actualRowCost α β δ s.2.val := by
  have hcrit := StarModel.extension_critical_gap pattern U j₀ gap J hJ
  have hc : (1 : ℝ) ≤
      (((J.biUnion (fun s => StarModel.rowSupport rowSupport U (StarModel.extPos rowSupport U j₀ s))) \ StarModel.branchPins U j₀).card : ℝ) -
        ∑ s ∈ J, (rowCost s.2.val : ℝ) := by exact_mod_cast hcrit
  have hs := StarModel.ext_surcharge_le rowSupport U j₀ (rowSurcharge α β δ) (rowSurcharge_nonneg ha hb hd) J
  rw [rowSurcharge_sum] at hs
  simp only [actualRowCost,Finset.sum_add_distrib]
  linarith

/-- Relative variance for the literal fieldwise-injective leaf count. The
alphabet size threshold and constants are independent of pinned letter values. -/
theorem leaf_variance_bound {α β δ : ℝ} (ha : 0 ≤ α) (hb : 7 * α ≤ β) (hd : 0 ≤ δ)
    (hsmall : (Fintype.card B : ℝ) * (β + 90 * δ) ≤ 1 / 2)
    (U : Finset Field) (e : Field) (he : e ∉ U)
    (gap : ∀ W, W.Nonempty → Disjoint U W → 1 ≤ pattern.exponent (U ∪ W) - pattern.exponent U)
    (ξ : StarModel.Var (B := B) U → A)
    (hξ : PinnedAssignments.PinFieldwise (StarModel.field U) (StarModel.leafPins U e) ξ)
    (hN : 4 * Fintype.card (StarModel.Var (B := B) U) ≤ Fintype.card A) :
    let hp := fun r => TableModel.powerProbability_mem
      (show (1 : ℝ) ≤ Fintype.card A by exact_mod_cast Fintype.card_pos (α := A)) (actualRowCost_nonneg ha hb hd r)
    let μ := TableModel.law rowSupport (fun r => (Fintype.card A : ℝ) ^ (-actualRowCost α β δ r)) hp
    let X := fun w => (StarModel.leafCount rowSupport U e ξ w : ℝ)
    μ.variance X ≤ Fintype.card (BernoulliCandidates.OverlapType (StarModel.Pos (B := B) rowSupport U)) *
      2 ^ Fintype.card (PinnedAssignments.Free (StarModel.leafPins (B := B) U e)) *
      (Fintype.card A : ℝ) ^ (-(1 / 2 : ℝ)) * μ.expect X ^ 2 := by
  apply PinnedAssignments.relative_variance (StarModel.field U) (StarModel.leafPins U e) ξ hξ hN
    (StarModel.row rowSupport U) (StarModel.rowSupport rowSupport U) (StarModel.read_row rowSupport U)
    (fun σ hσ => StarModel.row_injective rowSupport U σ ((StarModel.fieldwise_iff U σ).mp hσ))
    _ _ (fun s => actualRowCost α β δ (StarModel.array rowSupport U s)) (fun _ _ => rfl)
  intro J hJ
  have hh := star_leaf_actual_gap ha hb hd U e he gap J hJ
  linarith

/-- Unconditioned variance for the residual trials of an extension. The next
conditioning identity identifies this with variance given the fixed match. -/
theorem extension_variance_bound {α β δ : ℝ} (ha : 0 ≤ α) (hb : 7 * α ≤ β) (hd : 0 ≤ δ)
    (hsmall : (Fintype.card B : ℝ) * (β + 90 * δ) ≤ 1 / 2)
    (U : Finset Field) (j₀ : B)
    (gap : ∀ W, W.Nonempty → Disjoint U W → 1 ≤ pattern.exponent (U ∪ W) - pattern.exponent U)
    (ξ : StarModel.Var (B := B) U → A)
    (hN : 4 * Fintype.card (StarModel.Var (B := B) U) ≤ Fintype.card A) :
    let hp := fun r => TableModel.powerProbability_mem
      (show (1 : ℝ) ≤ Fintype.card A by exact_mod_cast Fintype.card_pos (α := A)) (actualRowCost_nonneg ha hb hd r)
    let μ := TableModel.law rowSupport (fun r => (Fintype.card A : ℝ) ^ (-actualRowCost α β δ r)) hp
    let X := fun w => (StarModel.extensionCount rowSupport U j₀ ξ w : ℝ)
    μ.variance X ≤ Fintype.card (BernoulliCandidates.OverlapType (StarModel.ExtPos rowSupport U j₀)) *
      2 ^ Fintype.card (PinnedAssignments.Free (StarModel.branchPins U j₀)) *
      (Fintype.card A : ℝ) ^ (-(1 / 2 : ℝ)) * μ.expect X ^ 2 := by
  apply PinnedAssignments.relative_variance (StarModel.field U) (StarModel.branchPins U j₀) ξ
    (StarModel.branch_pin_fieldwise U j₀ ξ) hN
    (fun σ s => StarModel.row rowSupport U σ (StarModel.extPos rowSupport U j₀ s))
    (fun s => StarModel.rowSupport rowSupport U (StarModel.extPos rowSupport U j₀ s))
    (fun σ τ s => StarModel.read_row rowSupport U σ τ (StarModel.extPos rowSupport U j₀ s))
    (StarModel.ext_injective rowSupport U j₀)
    _ _ (fun s => actualRowCost α β δ s.2.val) (fun _ _ => rfl)
  intro J hJ
  have hh := star_extension_actual_gap ha hb hd U j₀ gap J hJ
  linarith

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
open scoped BigOperators
namespace HyperbolicObstruction
namespace StarModel
variable {F R B A : Type*} [Fintype F] [Fintype R] [Fintype B] [Fintype A]
  [DecidableEq F] [DecidableEq R] [DecidableEq B] [DecidableEq A] [Nonempty B]

omit [Fintype R] [DecidableEq R] in
lemma residual_ne_branch (support : R → Finset F) (U : Finset F) (j₀ : B)
    (ξ : Var (B := B) U → A) (σ : PinnedAssignments.Free (branchPins U j₀) → A)
    (hσ : σ ∈ PinnedAssignments.candidates (field U) (branchPins U j₀) ξ)
    (s : ExtPos support U j₀) (r : R) :
    row support U (PinnedAssignments.extend (branchPins U j₀) ξ σ) (extPos support U j₀ s) ≠
      TableModel.row support (fun f => ξ (coord U j₀ f)) r := by
  intro he
  have hr : s.2.val = r := congrArg Sigma.fst he
  subst r
  have hf : ∃ f ∈ support s.2.val, f ∉ U := by
    simpa [Finset.subset_iff] using s.2.property
  obtain ⟨f,hf,hfu⟩ := hf
  have hex : (fun f : support s.2.val =>
      PinnedAssignments.extend (branchPins U j₀) ξ σ (coord U s.1.val f.val)) =
      (fun f : support s.2.val => ξ (coord U j₀ f.val)) := eq_of_heq (Sigma.mk.inj he).2
  have hread := congrFun hex ⟨f,hf⟩
  have hpin : coord U j₀ f ∈ branchPins U j₀ := Finset.mem_image_of_mem _ (Finset.mem_univ f)
  have hp := PinnedAssignments.extend_pin (branchPins U j₀) ξ σ _ hpin
  have hi := (Finset.mem_filter.mp hσ).2
  have hcoord := hi (coord U s.1.val f) (coord U j₀ f) (by simp) (hread.trans hp.symm)
  have hj : s.1.val = j₀ := by simpa [coord,hfu] using hcoord
  exact s.1.property hj

lemma extension_depends (support : R → Finset F) (U : Finset F) (j₀ : B)
    (ξ : Var (B := B) U → A) (w z : TableModel.Entry (A := A) support → Bool)
    (hwz : ∀ i, i ∉ Finset.univ.image (TableModel.row support (fun f => ξ (coord U j₀ f))) → w i = z i) :
    extensionCount support U j₀ ξ w = extensionCount support U j₀ ξ z := by
  unfold extensionCount BernoulliCandidates.count
  congr 1
  apply Finset.filter_congr
  intro σ hσ
  have ht (s : ExtPos support U j₀) :
      w (row support U (PinnedAssignments.extend (branchPins U j₀) ξ σ) (extPos support U j₀ s)) =
      z (row support U (PinnedAssignments.extend (branchPins U j₀) ξ σ) (extPos support U j₀ s)) := by
    apply hwz
    rintro hm
    obtain ⟨r,_,hr⟩ := Finset.mem_image.mp hm
    exact residual_ne_branch support U j₀ ξ σ hσ s r hr.symm
  simp only [BernoulliCandidates.Present,ht]

/-- The entire law of the residual extension count is unchanged by conditioning
on the fixed branch being an actual match. -/
theorem extension_conditioning (support : R → Finset F) (U : Finset F) (j₀ : B)
    (ξ : Var (B := B) U → A) (p : R → ℝ) (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1)
    (g : ℕ → ℝ) :
    (TableModel.law support p hp).expect (fun w =>
      if TableModel.IsMatch support w (fun f => ξ (coord U j₀ f)) then
        g (extensionCount support U j₀ ξ w) else 0) =
      (∏ r, p r) * (TableModel.law support p hp).expect (fun w => g (extensionCount support U j₀ ξ w)) := by
  have hh := FiniteLaw.bernoulliProduct_event_mul (fun i : TableModel.Entry (A := A) support => p i.1)
    (fun i => hp i.1) (Finset.univ.image (TableModel.row support (fun f => ξ (coord U j₀ f))))
    (fun w => g (extensionCount support U j₀ ξ w))
    (fun w z h => congrArg g (extension_depends support U j₀ ξ w z h))
  have he (w : TableModel.Entry (A := A) support → Bool) :
      (∀ i ∈ Finset.univ.image (TableModel.row support (fun f => ξ (coord U j₀ f))), w i = true) ↔
        TableModel.IsMatch support w (fun f => ξ (coord U j₀ f)) := by
    simp [TableModel.IsMatch]
  simp only [he,Finset.prod_image (fun _ _ _ _ h => TableModel.row_injective support _ h)] at hh
  exact hh

lemma leaf_expect (support : R → Finset F) (U : Finset F) (e : F)
    (ξ : Var (B := B) U → A) (p : R → ℝ) (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) :
    (TableModel.law support p hp).expect (fun w => (leafCount support U e ξ w : ℝ)) =
      (PinnedAssignments.candidates (field U) (leafPins U e) ξ).card *
        ∏ s : Pos (B := B) support U, p (array support U s) := by
  apply BernoulliCandidates.expect_count
  · intro σ hσ
    exact row_injective support U _ ((fieldwise_iff U _).mp (Finset.mem_filter.mp hσ).2)
  · intros; rfl

lemma extension_expect (support : R → Finset F) (U : Finset F) (j₀ : B)
    (ξ : Var (B := B) U → A) (p : R → ℝ) (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) :
    (TableModel.law support p hp).expect (fun w => (extensionCount support U j₀ ξ w : ℝ)) =
      (PinnedAssignments.candidates (field U) (branchPins U j₀) ξ).card *
        ∏ s : ExtPos support U j₀, p s.2.val := by
  apply BernoulliCandidates.expect_count
  · intro σ hσ
    exact ext_injective support U j₀ _ (Finset.mem_filter.mp hσ).2
  · intros; rfl

lemma leaf_expect_eq (support : R → Finset F) (U : Finset F) (e : F)
    (ξ ζ : Var (B := B) U → A) (p : R → ℝ) (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1)
    (hξ : PinnedAssignments.PinFieldwise (field U) (leafPins U e) ξ)
    (hζ : PinnedAssignments.PinFieldwise (field U) (leafPins U e) ζ) :
    (TableModel.law support p hp).expect (fun w => (leafCount support U e ξ w : ℝ)) =
      (TableModel.law support p hp).expect (fun w => (leafCount support U e ζ w : ℝ)) := by
  rw [leaf_expect,leaf_expect,PinnedAssignments.card_candidates_eq _ _ ξ ζ hξ hζ]

lemma extension_expect_eq (support : R → Finset F) (U : Finset F) (j₀ : B)
    (ξ ζ : Var (B := B) U → A) (p : R → ℝ) (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) :
    (TableModel.law support p hp).expect (fun w => (extensionCount support U j₀ ξ w : ℝ)) =
      (TableModel.law support p hp).expect (fun w => (extensionCount support U j₀ ζ w : ℝ)) := by
  rw [extension_expect,extension_expect,PinnedAssignments.card_candidates_eq _ _ ξ ζ
    (branch_pin_fieldwise U j₀ ξ) (branch_pin_fieldwise U j₀ ζ)]

end StarModel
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
namespace PinnedAssignments
variable {W F A : Type*} [Fintype W] [Fintype F] [Fintype A]
  [DecidableEq W] [DecidableEq F] [DecidableEq A]

omit [Fintype W] [Fintype A] [DecidableEq A] in
lemma extend_restrict (P : Finset W) (ξ σ : W → A) (hσ : ∀ v ∈ P, σ v = ξ v) :
    extend P ξ (fun v : Free P => σ v.val) = σ := by
  funext v
  by_cases hv : v ∈ P
  · simp [extend,hv,hσ v hv]
  · simp [extend,hv]

/-- No incidence or probabilistic assumption is hidden in the pinned-fiber
bijection: free assignments extend uniquely, with the original fieldwise rule. -/
def fiberEquiv (tag : W → F) (P : Finset W) (ξ : W → A) (H : (W → A) → Prop) :
    {σ : W → A // Fieldwise tag σ ∧ (∀ v ∈ P, σ v = ξ v) ∧ H σ} ≃
      {τ : Free P → A // τ ∈ candidates tag P ξ ∧ H (extend P ξ τ)} where
  toFun σ := ⟨fun v => σ.val v.val,by
    have he := extend_restrict P ξ σ.val σ.property.2.1
    constructor
    · simp only [candidates,Finset.mem_filter,Finset.mem_univ,true_and,he]
      exact σ.property.1
    · rw [he]; exact σ.property.2.2⟩
  invFun τ := ⟨extend P ξ τ.val,by
    exact ⟨(Finset.mem_filter.mp τ.property.1).2,
      fun v hv => extend_pin P ξ τ.val v hv,τ.property.2⟩⟩
  left_inv σ := Subtype.ext (extend_restrict P ξ σ.val σ.property.2.1)
  right_inv τ := by
    apply Subtype.ext
    funext v
    exact extend_free P ξ τ.val v

end PinnedAssignments
namespace StarModel
variable {F R B A : Type*} [Fintype F] [Fintype R] [Fintype B] [Fintype A]
  [DecidableEq F] [DecidableEq R] [DecidableEq B] [DecidableEq A] [Nonempty B]

omit [Fintype B] [Fintype A] [DecidableEq A] [Nonempty B] in
lemma branch_eq_iff (U : Finset F) (j₀ : B) (ξ σ : Var (B := B) U → A) :
    (∀ f, σ (coord U j₀ f) = ξ (coord U j₀ f)) ↔
      ∀ v ∈ branchPins U j₀, σ v = ξ v := by
  constructor
  · intro h v hv
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hv
    exact h f
  · intro h f
    exact h _ (Finset.mem_image_of_mem _ (Finset.mem_univ f))

omit [Fintype R] [Fintype B] [Fintype A] [DecidableEq R] [DecidableEq A] in
lemma fixed_branch_present (support : R → Finset F) (U : Finset F) (j₀ : B)
    (ξ : Var (B := B) U → A) (τ : PinnedAssignments.Free (branchPins U j₀) → A)
    (w : TableModel.Entry (A := A) support → Bool)
    (hm : TableModel.IsMatch support w (fun f => ξ (coord U j₀ f))) :
    BernoulliCandidates.Present (row support U) w (PinnedAssignments.extend (branchPins U j₀) ξ τ) ↔
      BernoulliCandidates.Present
        (fun τ s => row support U (PinnedAssignments.extend (branchPins U j₀) ξ τ) (extPos support U j₀ s)) w τ := by
  constructor
  · intro h s
    exact h _
  · intro h
    apply (present_iff support U _ w).mpr
    intro j r
    by_cases hr : support r ⊆ U
    · have he : TableModel.row support (fun f => PinnedAssignments.extend (branchPins U j₀) ξ τ (coord U j f)) r =
          TableModel.row support (fun f => ξ (coord U j₀ f)) r := by
        unfold TableModel.row
        congr 1
        funext f
        have hf := hr f.property
        have hc : coord U j f.val = coord U j₀ f.val := by simp [coord,hf]
        dsimp only
        rw [hc]
        exact PinnedAssignments.extend_pin _ _ _ _ (by
          exact Finset.mem_image_of_mem (coord U j₀) (Finset.mem_univ f.val))
      rw [he]
      exact hm r
    · by_cases hj : j = j₀
      · subst j
        have he : TableModel.row support (fun f => PinnedAssignments.extend (branchPins U j₀) ξ τ (coord U j₀ f)) r =
            TableModel.row support (fun f => ξ (coord U j₀ f)) r := by
          unfold TableModel.row
          congr 1
          funext f
          exact PinnedAssignments.extend_pin _ _ _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ f.val))
        rw [he]
        exact hm r
      · exact h (⟨j,hj⟩,⟨r,hr⟩)

abbrev Stars (support : R → Finset F) (U : Finset F)
    (w : TableModel.Entry (A := A) support → Bool) :=
  {σ : Var (B := B) U → A // PinnedAssignments.Fieldwise (field U) σ ∧ BernoulliCandidates.Present (row support U) w σ}

abbrev Matches (support : R → Finset F) (w : TableModel.Entry (A := A) support → Bool) :=
  {σ : F → A // TableModel.IsMatch support w σ}

instance (support : R → Finset F) (U : Finset F) (w : TableModel.Entry (A := A) support → Bool) :
    Fintype (Stars (B := B) support U w) :=
  inferInstanceAs (Fintype {assignment : Var (B := B) U → A //
    PinnedAssignments.Fieldwise (field U) assignment ∧
      BernoulliCandidates.Present (row support U) w assignment})

instance (support : R → Finset F) (w : TableModel.Entry (A := A) support → Bool) :
    Fintype (Matches support w) :=
  inferInstanceAs (Fintype {assignment : F → A // TableModel.IsMatch support w assignment})

def starBranch (support : R → Finset F) (U : Finset F) (w : TableModel.Entry (A := A) support → Bool)
    (j : B) (σ : Stars (B := B) support U w) : Matches support w :=
  ⟨fun f => σ.val (coord U j f), (present_iff support U σ.val w).mp σ.property.2 j⟩

def branchValues (U : Finset F) (σ : F → A) : Var (B := B) U → A := fun v => σ (field U v)

omit [Fintype F] [Fintype B] [Fintype A] [DecidableEq B] [DecidableEq A] [Nonempty B] in
@[simp] lemma branchValues_coord (U : Finset F) (σ : F → A) (j : B) (f : F) :
    branchValues U σ (coord U j f) = σ f := by simp [branchValues]

omit [DecidableEq R] in
/-- The fixed-match extension statistic is exactly the size of the branch fiber
of actual, present, fieldwise-injective stars. -/
theorem card_branch_fiber (support : R → Finset F) (U : Finset F)
    (w : TableModel.Entry (A := A) support → Bool) (j₀ : B) (σ : Matches support w) :
    Fintype.card {z : Stars (B := B) support U w // starBranch support U w j₀ z = σ} =
      extensionCount support U j₀ (branchValues U σ.val) w := by
  classical
  let ξ := branchValues (B := B) U σ.val
  let H : (Var (B := B) U → A) → Prop := BernoulliCandidates.Present (row support U) w
  let E := {z : Var (B := B) U → A // PinnedAssignments.Fieldwise (field U) z ∧
    (∀ v ∈ branchPins U j₀, z v = ξ v) ∧ H z}
  let e₁ : {z : Stars (B := B) support U w // starBranch support U w j₀ z = σ} ≃ E :=
    { toFun := fun z => ⟨z.val.val,z.val.property.1,
        (branch_eq_iff U j₀ ξ z.val.val).mp (fun f => by
          have hh := congrFun (congrArg Subtype.val z.property) f
          simpa [starBranch,ξ] using hh),z.val.property.2⟩
      invFun := fun z => ⟨⟨z.val,z.property.1,z.property.2.2⟩,by
        apply Subtype.ext
        funext f
        simpa [starBranch,ξ] using (branch_eq_iff U j₀ ξ z.val).mpr z.property.2.1 f⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hm : TableModel.IsMatch support w (fun f => ξ (coord U j₀ f)) := by
    simpa [ξ] using σ.property
  let e₂ := PinnedAssignments.fiberEquiv (field U) (branchPins U j₀) ξ H
  let C := PinnedAssignments.candidates (field U) (branchPins U j₀) ξ
  let row' := fun τ s => row support U (PinnedAssignments.extend (branchPins U j₀) ξ τ) (extPos support U j₀ s)
  let e₃ : {τ : PinnedAssignments.Free (branchPins U j₀) → A // τ ∈ C ∧ H (PinnedAssignments.extend (branchPins U j₀) ξ τ)} ≃
      ↥(C.filter (BernoulliCandidates.Present row' w)) :=
    { toFun := fun τ => ⟨τ.val,Finset.mem_filter.mpr ⟨τ.property.1,
        (fixed_branch_present support U j₀ ξ τ.val w hm).mp τ.property.2⟩⟩
      invFun := fun τ => ⟨τ.val,(Finset.mem_filter.mp τ.property).1,
        (fixed_branch_present support U j₀ ξ τ.val w hm).mpr (Finset.mem_filter.mp τ.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [Fintype.card_coe,extensionCount,BernoulliCandidates.count,C,row',ξ] using Fintype.card_congr ((e₁.trans e₂).trans e₃)

end StarModel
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
namespace StarModel
variable {F R B A : Type*} [Fintype F] [Fintype R] [Fintype B] [Fintype A]
  [DecidableEq F] [DecidableEq R] [DecidableEq B] [DecidableEq A] [Nonempty B]

/-- A total extension of the specified distinct leaf values. The filler only
occupies other field names and plays no part in the pinned statistic. -/
def leafValues (U : Finset F) (b : B ↪ A) (a₀ : A) : Var (B := B) U → A
  | .inl _ => a₀
  | .inr jf => b jf.1

omit [Fintype F] [Fintype B] [Fintype A] [DecidableEq F] [DecidableEq B]
  [DecidableEq A] [Nonempty B] in
lemma leafValues_fieldwise (U : Finset F) (b : B ↪ A) (a₀ : A) :
    PinnedAssignments.Fieldwise (field U) (leafValues U b a₀) := by
  apply (fieldwise_iff U _).mpr
  intro f j k h
  exact b.injective h

omit [Fintype A] [DecidableEq B] [DecidableEq A] [Nonempty B] in
lemma leaf_pin_fieldwise (U : Finset F) (e : F) (b : B ↪ A) (a₀ : A) :
    PinnedAssignments.PinFieldwise (field U) (leafPins U e) (leafValues U b a₀) := by
  intro v _ w _
  exact leafValues_fieldwise U b a₀ v w

def starLeaves (support : R → Finset F) (U : Finset F) (e : F) (he : e ∉ U)
    (w : TableModel.Entry (A := A) support → Bool) (z : Stars (B := B) support U w) : B ↪ A where
  toFun j := z.val (coord U j e)
  inj' := by
    intro j k h
    exact (fieldwise_iff U z.val).mp z.property.1 ⟨e,he⟩ (by simpa [coord,he] using h)

omit [Fintype A] [DecidableEq B] [DecidableEq A] [Nonempty B] in
lemma leaves_eq_iff (U : Finset F) (e : F) (he : e ∉ U) (b : B ↪ A) (a₀ : A)
    (σ : Var (B := B) U → A) :
    (∀ j, σ (coord U j e) = b j) ↔ ∀ v ∈ leafPins U e, σ v = leafValues U b a₀ v := by
  constructor
  · intro h v hv
    have ht := (mem_leafPins U e v).mp hv
    cases v with
    | inl f => exact False.elim (he ((show f.val = e from ht) ▸ f.property))
    | inr jf =>
      obtain ⟨j,f⟩ := jf
      have hf : f = ⟨e,he⟩ := Subtype.ext ht
      subst f
      simpa [coord,he,leafValues] using h j
  · intro h j
    have hv : coord (B := B) U j e ∈ leafPins U e := by simp
    simpa [coord,he,leafValues] using h _ hv

omit [DecidableEq R] in
/-- The leaf count is the exact fiber size of the uniform present-star law,
not the count of a surrogate independently resampled star. -/
theorem card_leaf_fiber (support : R → Finset F) (U : Finset F) (e : F) (he : e ∉ U)
    (w : TableModel.Entry (A := A) support → Bool) (b : B ↪ A) (a₀ : A) :
    Fintype.card {z : Stars (B := B) support U w // starLeaves support U e he w z = b} =
      leafCount support U e (leafValues U b a₀) w := by
  classical
  let ξ := leafValues U b a₀
  let H : (Var (B := B) U → A) → Prop := BernoulliCandidates.Present (row support U) w
  let E := {z : Var (B := B) U → A // PinnedAssignments.Fieldwise (field U) z ∧
    (∀ v ∈ leafPins U e, z v = ξ v) ∧ H z}
  let e₁ : {z : Stars (B := B) support U w // starLeaves support U e he w z = b} ≃ E :=
    { toFun := fun z => ⟨z.val.val,z.val.property.1,
        (leaves_eq_iff U e he b a₀ z.val.val).mp (fun j => by
          have hh := congrArg (fun f : B ↪ A => f j) z.property
          exact hh),z.val.property.2⟩
      invFun := fun z => ⟨⟨z.val,z.property.1,z.property.2.2⟩,by
        apply DFunLike.ext
        intro j
        exact (leaves_eq_iff U e he b a₀ z.val).mpr z.property.2.1 j⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e₂ := PinnedAssignments.fiberEquiv (field U) (leafPins U e) ξ H
  let C := PinnedAssignments.candidates (field U) (leafPins U e) ξ
  let row' := fun τ => row support U (PinnedAssignments.extend (leafPins U e) ξ τ)
  let e₃ : {τ : PinnedAssignments.Free (leafPins U e) → A // τ ∈ C ∧ H (PinnedAssignments.extend (leafPins U e) ξ τ)} ≃
      ↥(C.filter (BernoulliCandidates.Present row' w)) :=
    { toFun := fun τ => ⟨τ.val,Finset.mem_filter.mpr τ.property⟩
      invFun := fun τ => ⟨τ.val,Finset.mem_filter.mp τ.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [Fintype.card_coe,leafCount,BernoulliCandidates.count,C,row',ξ] using
    Fintype.card_congr ((e₁.trans e₂).trans e₃)

end StarModel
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
namespace StarModel
variable {F R B A : Type*} [Fintype F] [Fintype R] [Fintype B] [Fintype A]
  [DecidableEq F] [DecidableEq R] [DecidableEq B] [DecidableEq A] [Nonempty B]

def branchDeviation (support : R → Finset F) (U : Finset F) (j : B) (a : ℝ)
    (w : TableModel.Entry (A := A) support → Bool) : ℝ :=
  ∑ σ : F → A, if TableModel.IsMatch support w σ then
    |(extensionCount support U j (branchValues U σ) w : ℝ) - a| else 0

def leafDeviation (support : R → Finset F) (U : Finset F) (e : F) (a₀ : A) (b : ℝ)
    (w : TableModel.Entry (A := A) support → Bool) : ℝ :=
  ∑ a : B ↪ A, |(leafCount support U e (leafValues U a a₀) w : ℝ) - b|

omit [DecidableEq R] in
lemma branchDeviation_nonneg (support : R → Finset F) (U : Finset F) (j : B) (a : ℝ)
    (w : TableModel.Entry (A := A) support → Bool) : 0 ≤ branchDeviation support U j a w := by
  apply Finset.sum_nonneg
  intro σ _
  split_ifs <;> positivity

omit [DecidableEq R] in
lemma leafDeviation_nonneg (support : R → Finset F) (U : Finset F) (e : F) (a₀ : A) (b : ℝ)
    (w : TableModel.Entry (A := A) support → Bool) : 0 ≤ leafDeviation (B := B) support U e a₀ b w := by
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Summing the conditional first-moment bounds costs the expected number of
master matches, *not* the number of all assignments without its match factor. -/
theorem expect_branchDeviation (support : R → Finset F) (U : Finset F) (j : B)
    (p : R → ℝ) (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) (ξ : Var (B := B) U → A)
    {r : ℝ} (hr : 0 ≤ r)
    (hv : ∀ σ : F → A,
      (TableModel.law support p hp).variance (fun w => (extensionCount support U j (branchValues U σ) w : ℝ)) ≤
        r * (TableModel.law support p hp).expect (fun w => (extensionCount support U j (branchValues U σ) w : ℝ)) ^ 2) :
    let μ := TableModel.law (A := A) support p hp
    let a := μ.expect (fun w => (extensionCount support U j ξ w : ℝ))
    μ.expect (branchDeviation support U j a) ≤
      ((Fintype.card (F → A) : ℝ) * ∏ r, p r) * Real.sqrt r * a := by
  dsimp only
  let μ := TableModel.law (A := A) support p hp
  let a := μ.expect (fun w => (extensionCount support U j ξ w : ℝ))
  change μ.expect (branchDeviation support U j a) ≤ _
  have hs (σ : F → A) : μ.expect (fun w => if TableModel.IsMatch support w σ then
      |(extensionCount support U j (branchValues U σ) w : ℝ) - a| else 0) ≤
        (∏ s, p s) * (Real.sqrt r * a) := by
    have hc := extension_conditioning support U j (branchValues (B := B) U σ) p hp (fun n => |(n : ℝ) - a|)
    simp only [branchValues_coord] at hc
    rw [show μ.expect (fun w => if TableModel.IsMatch support w σ then
      |(extensionCount support U j (branchValues U σ) w : ℝ) - a| else 0) =
      (∏ s, p s) * μ.expect (fun w => |(extensionCount support U j (branchValues U σ) w : ℝ) - a|) from hc]
    apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun s _ => (hp s).1)
    have he : μ.expect (fun w => (extensionCount support U j (branchValues U σ) w : ℝ)) = a :=
      extension_expect_eq support U j _ ξ p hp
    have hh := μ.expect_abs_sub_le_relative (fun w => (extensionCount support U j (branchValues U σ) w : ℝ))
      hr (μ.expect_nonneg fun _ => Nat.cast_nonneg _) (hv σ)
    simpa only [he] using hh
  unfold branchDeviation
  rw [μ.expect_sum]
  calc
    _ ≤ ∑ _σ : F → A, (∏ s, p s) * (Real.sqrt r * a) := Finset.sum_le_sum fun σ _ => hs σ
    _ = _ := by simp [a,μ]; ring

/-- The corresponding unconditional L1 bound for ordered-distinct leaf lists. -/
theorem expect_leafDeviation (support : R → Finset F) (U : Finset F) (e : F)
    (p : R → ℝ) (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) (ξ : Var (B := B) U → A)
    (hξ : PinnedAssignments.PinFieldwise (field U) (leafPins U e) ξ) (a₀ : A)
    {r : ℝ} (hr : 0 ≤ r)
    (hv : ∀ a : B ↪ A,
      (TableModel.law support p hp).variance (fun w => (leafCount support U e (leafValues U a a₀) w : ℝ)) ≤
        r * (TableModel.law support p hp).expect (fun w => (leafCount support U e (leafValues U a a₀) w : ℝ)) ^ 2) :
    let μ := TableModel.law (A := A) support p hp
    let b := μ.expect (fun w => (leafCount support U e ξ w : ℝ))
    μ.expect (leafDeviation (B := B) support U e a₀ b) ≤
      (Fintype.card (B ↪ A) : ℝ) * Real.sqrt r * b := by
  dsimp only
  let μ := TableModel.law (A := A) support p hp
  let b := μ.expect (fun w => (leafCount support U e ξ w : ℝ))
  change μ.expect (leafDeviation support U e a₀ b) ≤ _
  unfold leafDeviation
  rw [μ.expect_sum]
  calc
    _ ≤ ∑ _a : B ↪ A, Real.sqrt r * b := by
      apply Finset.sum_le_sum
      intro a _
      have he : μ.expect (fun w => (leafCount support U e (leafValues U a a₀) w : ℝ)) = b :=
        leaf_expect_eq support U e _ ξ p hp (leaf_pin_fieldwise U e a a₀) hξ
      have hh := μ.expect_abs_sub_le_relative (fun w => (leafCount support U e (leafValues U a a₀) w : ℝ))
        hr (μ.expect_nonneg fun _ => Nat.cast_nonneg _) (hv a)
      simpa only [he] using hh
    _ = _ := by simp [b,μ]; ring

end StarModel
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

lemma sum_subtype_eq_ite {α M : Type*} [Fintype α] [AddCommMonoid M]
    (P : α → Prop) [DecidablePred P] (f : α → M) :
    (∑ a : {a // P a}, f a.val) = ∑ a, if P a then f a else 0 := by
  classical
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter P) (by simp) f).symm

namespace StarModel
variable {F R B A : Type*} [Fintype F] [Fintype R] [Fintype B] [Fintype A]
  [DecidableEq F] [DecidableEq R] [DecidableEq B] [DecidableEq A] [Nonempty B]

abbrev starCount (support : R → Finset F) (U : Finset F)
    (w : TableModel.Entry (A := A) support → Bool) := Fintype.card (Stars (B := B) support U w)

omit [DecidableEq R] in
lemma starCount_branch (support : R → Finset F) (U : Finset F) (j : B)
    (w : TableModel.Entry (A := A) support → Bool) :
    (starCount (B := B) support U w : ℝ) = ∑ σ : F → A, if TableModel.IsMatch support w σ then
      (extensionCount support U j (branchValues U σ) w : ℝ) else 0 := by
  classical
  calc
    _ = ∑ σ : Matches support w, (Fintype.card {z : Stars (B := B) support U w // starBranch support U w j z = σ} : ℝ) := by
      rw [← Nat.cast_sum,FiniteLaw.card_fibers]
    _ = ∑ σ : Matches support w, (extensionCount support U j (branchValues U σ.val) w : ℝ) := by
      simp only [card_branch_fiber]
    _ = _ := sum_subtype_eq_ite (TableModel.IsMatch support w)
      (fun σ : F → A => (extensionCount support U j (branchValues U σ) w : ℝ))

omit [DecidableEq R] in
lemma starCount_leaf (support : R → Finset F) (U : Finset F) (e : F) (he : e ∉ U)
    (w : TableModel.Entry (A := A) support → Bool) (a₀ : A) :
    (starCount (B := B) support U w : ℝ) = ∑ b : B ↪ A, (leafCount support U e (leafValues U b a₀) w : ℝ) := by
  classical
  calc
    _ = ∑ b : B ↪ A, (Fintype.card {z : Stars (B := B) support U w // starLeaves support U e he w z = b} : ℝ) := by
      rw [← Nat.cast_sum,FiniteLaw.card_fibers]
    _ = _ := by simp only [card_leaf_fiber (a₀ := a₀)]

omit [DecidableEq R] in
lemma branchDeviation_subtype (support : R → Finset F) (U : Finset F) (j : B) (a : ℝ)
    (w : TableModel.Entry (A := A) support → Bool) :
    branchDeviation support U j a w =
      ∑ σ : Matches support w, |(extensionCount support U j (branchValues U σ.val) w : ℝ) - a| :=
  (sum_subtype_eq_ite _ _).symm

lemma expect_starCount_branch (support : R → Finset F) (U : Finset F) (j : B)
    (p : R → ℝ) (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) (ξ : Var (B := B) U → A) :
    let μ := TableModel.law (A := A) support p hp
    μ.expect (fun w => (starCount (B := B) support U w : ℝ)) =
      ((Fintype.card (F → A) : ℝ) * ∏ r, p r) *
        μ.expect (fun w => (extensionCount support U j ξ w : ℝ)) := by
  dsimp only
  let μ := TableModel.law (A := A) support p hp
  simp_rw [starCount_branch support U j]
  rw [μ.expect_sum]
  have he (σ : F → A) : μ.expect (fun w => if TableModel.IsMatch support w σ then
      (extensionCount support U j (branchValues U σ) w : ℝ) else 0) =
      (∏ r, p r) * μ.expect (fun w => (extensionCount support U j ξ w : ℝ)) := by
    have hh := extension_conditioning support U j (branchValues (B := B) U σ) p hp (fun n => (n : ℝ))
    simp only [branchValues_coord] at hh
    exact hh.trans (congrArg ((∏ r, p r) * ·) (extension_expect_eq support U j _ ξ p hp))
  simp_rw [he]
  simp
  ring

lemma expect_starCount_leaf (support : R → Finset F) (U : Finset F) (e : F) (he : e ∉ U)
    (p : R → ℝ) (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) (ξ : Var (B := B) U → A)
    (hξ : PinnedAssignments.PinFieldwise (field U) (leafPins U e) ξ) (a₀ : A) :
    let μ := TableModel.law (A := A) support p hp
    μ.expect (fun w => (starCount (B := B) support U w : ℝ)) =
      (Fintype.card (B ↪ A) : ℝ) * μ.expect (fun w => (leafCount support U e ξ w : ℝ)) := by
  dsimp only
  let μ := TableModel.law (A := A) support p hp
  simp_rw [starCount_leaf support U e he _ a₀]
  rw [μ.expect_sum]
  have hh (b : B ↪ A) : μ.expect (fun w => (leafCount support U e (leafValues U b a₀) w : ℝ)) =
      μ.expect (fun w => (leafCount support U e ξ w : ℝ)) :=
    leaf_expect_eq support U e _ ξ p hp (leaf_pin_fieldwise U e b a₀) hξ
  simp_rw [hh]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rfl

lemma extensionMean_pos [Nonempty A] (support : R → Finset F) (U : Finset F) (j : B)
    (p : R → ℝ) (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) (hpos : ∀ r, 0 < p r)
    (ξ : Var (B := B) U → A) (hN : 4 * Fintype.card (Var (B := B) U) ≤ Fintype.card A) :
    0 < (TableModel.law (A := A) support p hp).expect (fun w => (extensionCount support U j ξ w : ℝ)) := by
  rw [extension_expect]
  apply mul_pos
  · have hh := PinnedAssignments.candidates_lower (field U) (branchPins U j) ξ (branch_pin_fieldwise U j ξ) hN
    have hn : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos (α := A)
    exact lt_of_lt_of_le (pow_pos (half_pos hn) _) hh
  · exact Finset.prod_pos fun s _ => hpos s.2.val

lemma starMean_pos [Nonempty A] (support : R → Finset F) (U : Finset F) (j : B)
    (p : R → ℝ) (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) (hpos : ∀ r, 0 < p r)
    (ξ : Var (B := B) U → A) (hN : 4 * Fintype.card (Var (B := B) U) ≤ Fintype.card A) :
    0 < (TableModel.law (A := A) support p hp).expect (fun w => (starCount (B := B) support U w : ℝ)) := by
  rw [expect_starCount_branch (A := A) support U j p hp ξ]
  apply mul_pos
  · exact mul_pos (by exact_mod_cast Fintype.card_pos (α := F → A)) (Finset.prod_pos fun r _ => hpos r)
  · exact extensionMean_pos support U j p hp hpos ξ hN

end StarModel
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
lemma expect_div (μ : FiniteLaw α) (f : α → ℝ) (c : ℝ) :
    μ.expect (fun a => f a / c) = μ.expect f / c := by
  simp only [expect, mul_div_assoc, Finset.sum_div]

lemma exists_lt_of_expect_lt (μ : FiniteLaw α) (f : α → ℝ) (t : ℝ)
    (h : μ.expect f < t) : ∃ a, f a < t := by
  by_contra! hn
  have hh := μ.expect_mono hn
  rw [μ.expect_const] at hh
  exact (not_lt_of_ge hh) h
end FiniteLaw

namespace StarModel
variable {F R B A : Type*} [Fintype F] [Fintype R] [Fintype B] [Fintype A]
  [DecidableEq F] [DecidableEq R] [DecidableEq B] [DecidableEq A] [Nonempty B]

/-- A single error statistic for the actual table, scaled by its nonrandom
expected star count. The leaf mean, not a fresh independent table, supplies the
normalizing-total estimate. -/
def normalizedError (support : R → Finset F) (U : Finset F) (e : F)
    (p : R → ℝ) (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) (a₀ : A) (b₀ : B ↪ A)
    (w : TableModel.Entry (A := A) support → Bool) : ℝ :=
  let μ := TableModel.law (A := A) support p hp
  ((∑ j : B, branchDeviation support U j
    (μ.expect (fun w => (extensionCount support U j (fun _ => a₀) w : ℝ))) w) +
    leafDeviation (B := B) support U e a₀
      (μ.expect (fun w => (leafCount support U e (leafValues U b₀ a₀) w : ℝ))) w) /
    μ.expect (fun w => (starCount (B := B) support U w : ℝ))

lemma normalizedError_nonneg (support : R → Finset F) (U : Finset F) (e : F)
    (p : R → ℝ) (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) (a₀ : A) (b₀ : B ↪ A)
    (w : TableModel.Entry (A := A) support → Bool) :
    0 ≤ normalizedError support U e p hp a₀ b₀ w := by
  unfold normalizedError
  apply div_nonneg
  · exact add_nonneg (Finset.sum_nonneg fun j _ => branchDeviation_nonneg _ _ _ _ _)
      (leafDeviation_nonneg _ _ _ _ _ _)
  · exact FiniteLaw.expect_nonneg _ (fun _ => Nat.cast_nonneg _)

lemma expect_normalizedError_le (support : R → Finset F) (U : Finset F) (e : F) (he : e ∉ U)
    (p : R → ℝ) (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) (a₀ : A) (b₀ : B ↪ A)
    (rE : B → ℝ) (rL : ℝ) (hrE : ∀ j, 0 ≤ rE j) (hrL : 0 ≤ rL)
    (hM : 0 < (TableModel.law (A := A) support p hp).expect (fun w => (starCount (B := B) support U w : ℝ)))
    (hvE : ∀ j (σ : F → A),
      (TableModel.law (A := A) support p hp).variance (fun w => (extensionCount support U j (branchValues U σ) w : ℝ)) ≤
        rE j * (TableModel.law (A := A) support p hp).expect (fun w => (extensionCount support U j (branchValues U σ) w : ℝ)) ^ 2)
    (hvL : ∀ b : B ↪ A,
      (TableModel.law (A := A) support p hp).variance (fun w => (leafCount support U e (leafValues U b a₀) w : ℝ)) ≤
        rL * (TableModel.law (A := A) support p hp).expect (fun w => (leafCount support U e (leafValues U b a₀) w : ℝ)) ^ 2) :
    (TableModel.law (A := A) support p hp).expect (normalizedError support U e p hp a₀ b₀) ≤
      (∑ j, Real.sqrt (rE j)) + Real.sqrt rL := by
  let μ := TableModel.law (A := A) support p hp
  let M := μ.expect (fun w => (starCount (B := B) support U w : ℝ))
  have hE (j : B) : μ.expect (branchDeviation support U j
      (μ.expect (fun w => (extensionCount support U j (fun _ => a₀) w : ℝ)))) ≤ Real.sqrt (rE j) * M := by
    have hh := expect_branchDeviation support U j p hp (fun _ => a₀) (hrE j) (hvE j)
    have hm := expect_starCount_branch support U j p hp (fun _ => a₀)
    dsimp only at hh hm
    change M = _ at hm
    rw [hm]
    convert hh using 1
    ring
  have hL : μ.expect (leafDeviation (B := B) support U e a₀
      (μ.expect (fun w => (leafCount support U e (leafValues U b₀ a₀) w : ℝ)))) ≤ Real.sqrt rL * M := by
    have hh := expect_leafDeviation (B := B) support U e p hp (leafValues U b₀ a₀)
      (leaf_pin_fieldwise U e b₀ a₀) a₀ hrL hvL
    have hm := expect_starCount_leaf support U e he p hp (leafValues U b₀ a₀)
      (leaf_pin_fieldwise U e b₀ a₀) a₀
    dsimp only at hh hm
    change M = _ at hm
    rw [hm]
    convert hh using 1
    ring
  unfold normalizedError
  rw [μ.expect_div, μ.expect_add, μ.expect_sum]
  apply (div_le_iff₀ hM).mpr
  calc
    _ ≤ (∑ j, Real.sqrt (rE j) * M) + Real.sqrt rL * M :=
      add_le_add (Finset.sum_le_sum fun j _ => hE j) hL
    _ = _ := by rw [← Finset.sum_mul]; ring

lemma starCount_lower (support : R → Finset F) (U : Finset F) (e : F) (he : e ∉ U)
    (p : R → ℝ) (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) (a₀ : A) (b₀ : B ↪ A)
    (w : TableModel.Entry (A := A) support → Bool) :
    (TableModel.law (A := A) support p hp).expect (fun w => (starCount (B := B) support U w : ℝ)) -
      leafDeviation (B := B) support U e a₀ ((TableModel.law (A := A) support p hp).expect
        (fun w => (leafCount support U e (leafValues U b₀ a₀) w : ℝ))) w ≤
      (starCount (B := B) support U w : ℝ) := by
  rw [expect_starCount_leaf support U e he p hp (leafValues U b₀ a₀)
    (leaf_pin_fieldwise U e b₀ a₀) a₀, starCount_leaf support U e he w a₀]
  have hh := FiniteLaw.abs_sum_sub_const
    (fun b : B ↪ A => (leafCount support U e (leafValues U b a₀) w : ℝ))
    ((TableModel.law (A := A) support p hp).expect (fun w => (leafCount support U e (leafValues U b₀ a₀) w : ℝ)))
  have hlo := (abs_le.mp hh).1
  unfold leafDeviation
  linarith

lemma deviations_le_of_error (support : R → Finset F) (U : Finset F) (e : F)
    (p : R → ℝ) (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) (a₀ : A) (b₀ : B ↪ A)
    (w : TableModel.Entry (A := A) support → Bool) {ε : ℝ}
    (hM : 0 < (TableModel.law (A := A) support p hp).expect (fun w => (starCount (B := B) support U w : ℝ)))
    (hε : normalizedError support U e p hp a₀ b₀ w ≤ ε) :
    (∀ j : B, branchDeviation support U j
      ((TableModel.law (A := A) support p hp).expect (fun w => (extensionCount support U j (fun _ => a₀) w : ℝ))) w ≤
      ε * (TableModel.law (A := A) support p hp).expect (fun w => (starCount (B := B) support U w : ℝ))) ∧
    leafDeviation (B := B) support U e a₀ ((TableModel.law (A := A) support p hp).expect
      (fun w => (leafCount support U e (leafValues U b₀ a₀) w : ℝ))) w ≤
      ε * (TableModel.law (A := A) support p hp).expect (fun w => (starCount (B := B) support U w : ℝ)) := by
  have hh := (div_le_iff₀ hM).mp hε
  constructor
  · intro j
    have hsum := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) =>
      branchDeviation_nonneg support U j
        ((TableModel.law (A := A) support p hp).expect (fun w => (extensionCount support U j (fun _ => a₀) w : ℝ))) w)
      (Finset.mem_univ j)
    exact hsum.trans ((le_add_of_nonneg_right (leafDeviation_nonneg _ _ _ _ _ _)).trans hh)
  · exact (le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => branchDeviation_nonneg _ _ _ _ _)).trans hh

lemma starCount_pos_of_error (support : R → Finset F) (U : Finset F) (e : F) (he : e ∉ U)
    (p : R → ℝ) (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) (a₀ : A) (b₀ : B ↪ A)
    (w : TableModel.Entry (A := A) support → Bool) {ε : ℝ} (hε1 : ε < 1)
    (hM : 0 < (TableModel.law (A := A) support p hp).expect (fun w => (starCount (B := B) support U w : ℝ)))
    (hε : normalizedError support U e p hp a₀ b₀ w ≤ ε) :
    0 < starCount (B := B) support U w := by
  have hl := starCount_lower support U e he p hp a₀ b₀ w
  have hd := (deviations_le_of_error support U e p hp a₀ b₀ w hM hε).2
  have hs : 0 < (starCount (B := B) support U w : ℝ) := by nlinarith
  exact_mod_cast hs

end StarModel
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
namespace IncidenceTemplate
variable {B A : Type*} [Fintype B] [Fintype A] [DecidableEq B] [DecidableEq A]
  [Nonempty B] [Nonempty A]

abbrev actualProbability (α β δ : ℝ) (A : Type*) [Fintype A] (r : Row) : ℝ :=
  (Fintype.card A : ℝ) ^ (-actualRowCost α β δ r)

omit [DecidableEq A] in
lemma actualProbability_mem {α β δ : ℝ} (ha : 0 ≤ α) (hb : 7*α ≤ β) (hd : 0 ≤ δ) (r : Row) :
    actualProbability α β δ A r ∈ Set.Icc (0:ℝ) 1 :=
  TableModel.powerProbability_mem
    (by exact_mod_cast Fintype.card_pos (α := A)) (actualRowCost_nonneg ha hb hd r)

omit [DecidableEq A] in
lemma actualProbability_pos (α β δ : ℝ) (r : Row) : 0 < actualProbability α β δ A r :=
  Real.rpow_pos_of_pos (by exact_mod_cast Fintype.card_pos (α := A)) _

def extensionRate (U : Finset Field) (j : B) (N : ℕ) : ℝ :=
  Fintype.card (BernoulliCandidates.OverlapType (StarModel.ExtPos rowSupport U j)) *
    2 ^ Fintype.card (PinnedAssignments.Free (StarModel.branchPins U j)) * (N : ℝ) ^ (-(1/2:ℝ))

def leafRate (U : Finset Field) (e : Field) (N : ℕ) : ℝ :=
  Fintype.card (BernoulliCandidates.OverlapType (StarModel.Pos (B := B) rowSupport U)) *
    2 ^ Fintype.card (PinnedAssignments.Free (StarModel.leafPins (B := B) U e)) * (N : ℝ) ^ (-(1/2:ℝ))

def errorRate (U : Finset Field) (e : Field) (N : ℕ) : ℝ :=
  (∑ j : B, Real.sqrt (extensionRate U j N)) + Real.sqrt (leafRate (B := B) U e N)

omit [Nonempty B] in
lemma errorRate_tendsto (U : Finset Field) (e : Field) :
    Tendsto (errorRate (B := B) U e) atTop (𝓝 0) := by
  have hn : Tendsto (fun N : ℕ => (N : ℝ)^(-(1/2:ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).comp tendsto_natCast_atTop_atTop
  have he (j : B) : Tendsto (fun N => Real.sqrt (extensionRate U j N)) atTop (𝓝 0) := by
    have hh := Real.continuous_sqrt.continuousAt.tendsto.comp (hn.const_mul
      ((Fintype.card (BernoulliCandidates.OverlapType (StarModel.ExtPos rowSupport U j)) : ℝ) *
        2 ^ Fintype.card (PinnedAssignments.Free (StarModel.branchPins U j))))
    simpa only [mul_zero,Real.sqrt_zero,Function.comp_def,extensionRate] using hh
  have hl : Tendsto (fun N => Real.sqrt (leafRate (B := B) U e N)) atTop (𝓝 0) := by
    have hh := Real.continuous_sqrt.continuousAt.tendsto.comp (hn.const_mul
      ((Fintype.card (BernoulliCandidates.OverlapType (StarModel.Pos (B := B) rowSupport U)) : ℝ) *
        2 ^ Fintype.card (PinnedAssignments.Free (StarModel.leafPins (B := B) U e))))
    simpa only [mul_zero,Real.sqrt_zero,Function.comp_def,leafRate] using hh
  unfold errorRate
  simpa only [Finset.sum_const_zero,zero_add] using
    (tendsto_finsetSum Finset.univ (fun j _ => he j)).add hl

/-- All constants in the error estimate are independent of the alphabet,
parameters and the pinned values. Only the fixed finite star template remains. -/
theorem expectedError_le {α β δ : ℝ} (ha : 0 ≤ α) (hb : 7*α ≤ β) (hd : 0 ≤ δ)
    (hsmall : (Fintype.card B : ℝ) * (β+90*δ) ≤ 1/2)
    (U : Finset Field) (e : Field) (he : e ∉ U)
    (gap : ∀ W, W.Nonempty → Disjoint U W → 1 ≤ pattern.exponent (U ∪ W) - pattern.exponent U)
    (a₀ : A) (b₀ : B ↪ A) (hN : 4 * Fintype.card (StarModel.Var (B := B) U) ≤ Fintype.card A) :
    let p := actualProbability α β δ A
    let hp := actualProbability_mem (A := A) ha hb hd
    (TableModel.law rowSupport p hp).expect (StarModel.normalizedError rowSupport U e p hp a₀ b₀) ≤
      errorRate (B := B) U e (Fintype.card A) := by
  apply StarModel.expect_normalizedError_le rowSupport U e he
    (actualProbability α β δ A) (actualProbability_mem (A := A) ha hb hd) a₀ b₀
    (fun j => extensionRate U j (Fintype.card A)) (leafRate (B := B) U e (Fintype.card A))
  · intro j; unfold extensionRate; positivity
  · unfold leafRate; positivity
  · exact StarModel.starMean_pos rowSupport U (Classical.choice inferInstance) _ _
      (actualProbability_pos α β δ) (fun _ => a₀) hN
  · intro j σ
    exact extension_variance_bound ha hb hd hsmall U j gap (StarModel.branchValues U σ) hN
  · intro b
    exact leaf_variance_bound ha hb hd hsmall U e he gap (StarModel.leafValues U b a₀)
      (StarModel.leaf_pin_fieldwise U e b a₀) hN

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
open scoped BigOperators
namespace HyperbolicObstruction
namespace StarModel
variable {F R A : Type*} [Fintype F] [Fintype R] [Fintype A]
  [DecidableEq F] [DecidableEq A] {k : ℕ}

/-- Forgetting the auxiliary injectivity retains an actual conditional star of
master matches. Its common tuple is named by I. -/
def toConditional (support : R → Finset F) (U I : Finset F) (hI : I ⊆ U)
    (w : TableModel.Entry (A := A) support → Bool) (z : Stars (B := Fin (k+1)) support U w) :
    ConditionalStar (fun a : Matches support w => a.val) I k :=
  ⟨fun j => starBranch support U w j z,by
    intro j f hf
    have hu := hI hf
    simp [starBranch,coord,hu]⟩

def coupling (support : R → Finset F) (U I : Finset F) (hI : I ⊆ U)
    (w : TableModel.Entry (A := A) support → Bool)
    [Nonempty (Stars (B := Fin (k+1)) support U w)] :
    FiniteLaw (ConditionalStar (fun a : Matches support w => a.val) I k) :=
  (FiniteLaw.uniform : FiniteLaw (Stars (B := Fin (k+1)) support U w)).map (toConditional support U I hI w)

lemma coupling_branch (support : R → Finset F) (U I : Finset F) (hI : I ⊆ U)
    (w : TableModel.Entry (A := A) support → Bool)
    [Nonempty (Stars (B := Fin (k+1)) support U w)] (j : Fin (k+1)) :
    (coupling support U I hI w).map (ConditionalStar.branch j) =
      (FiniteLaw.uniform : FiniteLaw (Stars (B := Fin (k+1)) support U w)).map (starBranch support U w j) := by
  rw [coupling,FiniteLaw.map_map]
  rfl

lemma coupling_branch_bound (support : R → Finset F) (U I : Finset F) (hI : I ⊆ U)
    (w : TableModel.Entry (A := A) support → Bool)
    [Nonempty (Stars (B := Fin (k+1)) support U w)] [Nonempty (Matches support w)]
    (j : Fin (k+1)) (a : ℝ) :
    ((coupling support U I hI w).map (ConditionalStar.branch j)).totalVariation FiniteLaw.uniform ≤
      (∑ σ : Matches support w, |(extensionCount support U j (branchValues U σ.val) w : ℝ) - a|) /
        Fintype.card (Stars (B := Fin (k+1)) support U w) := by
  rw [coupling_branch]
  simpa only [card_branch_fiber] using FiniteLaw.uniform_map_bound (starBranch support U w j) a

lemma coupling_leaves (support : R → Finset F) (U I : Finset F) (hI : I ⊆ U)
    (e : F) (he : e ∉ U) (w : TableModel.Entry (A := A) support → Bool)
    [Nonempty (Stars (B := Fin (k+1)) support U w)] :
    (coupling support U I hI w).map (fun z j => (ConditionalStar.branch j z).val e) =
      ((FiniteLaw.uniform : FiniteLaw (Stars (B := Fin (k+1)) support U w)).map
        (starLeaves support U e he w)).map (fun b : Fin (k+1) ↪ A => (b : Fin (k+1) → A)) := by
  rw [coupling,FiniteLaw.map_map,FiniteLaw.map_map]
  rfl

lemma leaf_distribution_bound (support : R → Finset F) (U : Finset F)
    (e : F) (he : e ∉ U) (w : TableModel.Entry (A := A) support → Bool)
    [Nonempty (Stars (B := Fin (k+1)) support U w)] [Nonempty (Fin (k+1) ↪ A)]
    (a₀ : A) (b : ℝ) :
    ((FiniteLaw.uniform : FiniteLaw (Stars (B := Fin (k+1)) support U w)).map
      (starLeaves support U e he w)).totalVariation FiniteLaw.uniform ≤
      (∑ a : Fin (k+1) ↪ A, |(leafCount support U e (leafValues U a a₀) w : ℝ) - b|) /
        Fintype.card (Stars (B := Fin (k+1)) support U w) := by
  have hh := FiniteLaw.uniform_map_bound (starLeaves (B := Fin (k+1)) support U e he w) b
  have hc (a : Fin (k+1) ↪ A) :
      Fintype.card {z : Stars (B := Fin (k+1)) support U w // starLeaves support U e he w z = a} =
        leafCount support U e (leafValues U a a₀) w :=
    card_leaf_fiber support U e he w a a₀
  simp_rw [hc] at hh
  exact hh

/-- Both quantitative conclusions of the deterministic normalization lemma.
The last term is solely the distinct-versus-iid error; no conditional
independence from the common tuple has been assumed. -/
lemma coupling_leaves_bound (support : R → Finset F) (U I : Finset F) (hI : I ⊆ U)
    (e : F) (he : e ∉ U) (w : TableModel.Entry (A := A) support → Bool)
    [Nonempty (Stars (B := Fin (k+1)) support U w)] [Nonempty (Fin (k+1) ↪ A)] [Nonempty A]
    (a₀ : A) (b : ℝ) :
    ((coupling support U I hI w).map (fun z j => (ConditionalStar.branch j z).val e)).totalVariation
      (FiniteLaw.uniform : FiniteLaw (Fin (k+1) → A)) ≤
      (∑ a : Fin (k+1) ↪ A, |(leafCount support U e (leafValues U a a₀) w : ℝ) - b|) /
        Fintype.card (Stars (B := Fin (k+1)) support U w) +
      ((FiniteLaw.uniform : FiniteLaw (Fin (k+1) ↪ A)).map
        (fun a : Fin (k+1) ↪ A => (a : Fin (k+1) → A))).totalVariation
        (FiniteLaw.uniform : FiniteLaw (Fin (k+1) → A)) := by
  rw [coupling_leaves support U I hI e he w]
  apply (FiniteLaw.totalVariation_triangle _
    ((FiniteLaw.uniform : FiniteLaw (Fin (k+1) ↪ A)).map (fun a : Fin (k+1) ↪ A => (a : Fin (k+1) → A))) _).trans
  apply add_le_add _ le_rfl
  apply (FiniteLaw.totalVariation_map_le _ _ (fun a : Fin (k+1) ↪ A => (a : Fin (k+1) → A))).trans
  exact leaf_distribution_bound support U e he w a₀ b

end StarModel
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

lemma ratio_error_bound {M Z D ε : ℝ} (hM : 0 < M) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hZ : (1-ε)*M ≤ Z) (hD : D ≤ ε*M) : D/Z ≤ ε/(1-ε) := by
  have hp : 0 < 1-ε := sub_pos.mpr hε1
  have hZp := lt_of_lt_of_le (mul_pos hp hM) hZ
  apply (div_le_div_iff₀ hZp hp).mpr
  have h₁ := mul_le_mul_of_nonneg_right hD hp.le
  have h₂ := mul_le_mul_of_nonneg_left hZ hε0
  nlinarith

namespace StarModel
variable {F R A : Type*} [Fintype F] [Fintype R] [Fintype A]
  [DecidableEq F] [DecidableEq R] [DecidableEq A] [Nonempty A] {k : ℕ}

/-- The error statistic constructs the source coupling on the very same table.
There is no independent choice of a table for different branch marginals. -/
lemma coupling_of_error (support : R → Finset F) (U I : Finset F) (hI : I ⊆ U)
    (e : F) (he : e ∉ U) (p : R → ℝ) (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1)
    (a₀ : A) (b₀ : Fin (k+1) ↪ A) (w : TableModel.Entry (A := A) support → Bool)
    [Nonempty (Stars (B := Fin (k+1)) support U w)] [Nonempty (Matches support w)]
    {ε : ℝ} (hε1 : ε < 1)
    (hM : 0 < (TableModel.law (A := A) support p hp).expect
      (fun w => (starCount (B := Fin (k+1)) support U w : ℝ)))
    (hε : normalizedError support U e p hp a₀ b₀ w ≤ ε) :
    (∀ j : Fin (k+1), ((coupling (k := k) support U I hI w).map (ConditionalStar.branch j)).totalVariation
      FiniteLaw.uniform ≤ ε/(1-ε)) ∧
    ((coupling (k := k) support U I hI w).map (fun z j => (ConditionalStar.branch j z).val e)).totalVariation
      (FiniteLaw.uniform : FiniteLaw (Fin (k+1) → A)) ≤ ε/(1-ε) +
        (1 - ((Fintype.card A).descFactorial (k+1) : ℝ) / (Fintype.card A : ℝ)^(k+1)) := by
  let : Nonempty (Fin (k+1) ↪ A) := ⟨b₀⟩
  let μ := TableModel.law (A := A) support p hp
  let M := μ.expect (fun w => (starCount (B := Fin (k+1)) support U w : ℝ))
  let Z : ℝ := starCount (B := Fin (k+1)) support U w
  have hε0 := (normalizedError_nonneg support U e p hp a₀ b₀ w).trans hε
  obtain ⟨hE,hL⟩ := deviations_le_of_error support U e p hp a₀ b₀ w hM hε
  have hZ : (1-ε)*M ≤ Z := by
    have hl := starCount_lower support U e he p hp a₀ b₀ w
    change M - _ ≤ Z at hl
    change _ ≤ ε*M at hL
    linarith
  constructor
  · intro j
    apply (coupling_branch_bound support U I hI w j
      (μ.expect (fun w => (extensionCount support U j (fun _ => a₀) w : ℝ)))).trans
    rw [← branchDeviation_subtype]
    exact ratio_error_bound hM hε0 hε1 hZ (hE j)
  · have hh := coupling_leaves_bound (k := k) support U I hI e he w a₀
      (μ.expect (fun w => (leafCount support U e (leafValues U b₀ a₀) w : ℝ)))
    rw [FiniteLaw.distinct_tv] at hh
    simp only [Fintype.card_fin] at hh
    apply hh.trans
    exact add_le_add (ratio_error_bound hM hε0 hε1 hZ hL) le_rfl

end StarModel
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
namespace IncidenceTemplate

/-- A literal conditional test of Section 4, with k+1 branches. -/
structure ConditionalTest where
  fields : Finset Field
  leaf : Field
  newLeaf : leaf ∉ fields
  admissible : Admissible (insert leaf fields)
  k : ℕ

namespace ConditionalTest

def closure (t : ConditionalTest) : Finset Field :=
  (exists_critical_closure t.fields t.leaf t.newLeaf t.admissible).choose

lemma closure_spec (t : ConditionalTest) : t.fields ⊆ t.closure ∧
    criticalExponent t.closure = t.fields.card ∧ t.leaf ∉ t.closure ∧
    ∀ W, W.Nonempty → Disjoint W t.closure →
      1 ≤ criticalExponent (t.closure ∪ W) - criticalExponent t.closure :=
  (exists_critical_closure t.fields t.leaf t.newLeaf t.admissible).choose_spec

lemma closure_gap (t : ConditionalTest) (W : Finset Field) (hW : W.Nonempty) (hd : Disjoint t.closure W) :
    1 ≤ pattern.exponent (t.closure ∪ W) - pattern.exponent t.closure := by
  simp only [pattern_exponent]
  exact t.closure_spec.2.2.2 W hW hd.symm

def threshold (t : ConditionalTest) : ℕ :=
  max (4 * Fintype.card (StarModel.Var (B := Fin (t.k+1)) t.closure)) (t.k+1)

def rate (t : ConditionalTest) (N : ℕ) : ℝ :=
  errorRate (B := Fin (t.k+1)) t.closure t.leaf N

lemma rate_tendsto (t : ConditionalTest) : Tendsto t.rate atTop (𝓝 0) :=
  errorRate_tendsto t.closure t.leaf

variable {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]

def embedding (t : ConditionalTest) (hN : t.threshold ≤ Fintype.card A) : Fin (t.k+1) ↪ A :=
  Classical.choice (Function.Embedding.nonempty_of_card_le
    (by simpa only [Fintype.card_fin] using (le_max_right _ _).trans hN :
      Fintype.card (Fin (t.k+1)) ≤ Fintype.card A))

def error (t : ConditionalTest) (α β δ : ℝ) (ha : 0 ≤ α) (hb : 7*α ≤ β) (hd : 0 ≤ δ)
    (hN : t.threshold ≤ Fintype.card A) (w : TableModel.Entry (A := A) rowSupport → Bool) : ℝ :=
  StarModel.normalizedError rowSupport t.closure t.leaf (actualProbability α β δ A)
    (actualProbability_mem ha hb hd) (Classical.choice inferInstance) (t.embedding hN) w

lemma error_nonneg (t : ConditionalTest) (α β δ : ℝ) (ha : 0 ≤ α) (hb : 7*α ≤ β) (hd : 0 ≤ δ)
    (hN : t.threshold ≤ Fintype.card A) (w : TableModel.Entry (A := A) rowSupport → Bool) :
    0 ≤ t.error α β δ ha hb hd hN w := StarModel.normalizedError_nonneg _ _ _ _ _ _ _ _

lemma expectedError (t : ConditionalTest) {α β δ : ℝ} (ha : 0 ≤ α) (hb : 7*α ≤ β) (hd : 0 ≤ δ)
    (hsmall : (t.k+1:ℝ)*(β+90*δ) ≤ 1/2) (hN : t.threshold ≤ Fintype.card A) :
    (TableModel.law rowSupport (actualProbability α β δ A) (actualProbability_mem ha hb hd)).expect
      (t.error α β δ ha hb hd hN) ≤ t.rate (Fintype.card A) := by
  apply expectedError_le ha hb hd (by simpa using hsmall)
    t.closure t.leaf t.closure_spec.2.2.1 t.closure_gap
  exact (le_max_left _ _).trans hN

/-- The coupling is on actual master matches. Its branches agree on exactly the
prescribed named fields, with no assumptions about numerical cross-field values. -/
def Satisfies (t : ConditionalTest) (w : TableModel.Entry (A := A) rowSupport → Bool) (η : ℝ) : Prop :=
  ∃ h : Nonempty (StarModel.Matches rowSupport w), letI := h
    ∃ κ : FiniteLaw (ConditionalStar (fun a : StarModel.Matches rowSupport w => a.val) t.fields t.k),
      (∀ j, (κ.map (ConditionalStar.branch j)).totalVariation FiniteLaw.uniform ≤ η) ∧
      (κ.map (fun z j => (ConditionalStar.branch j z).val t.leaf)).totalVariation
        (FiniteLaw.uniform : FiniteLaw (Fin (t.k+1) → A)) ≤ η

lemma satisfies_of_error (t : ConditionalTest) {α β δ ε : ℝ} (ha : 0 ≤ α) (hb : 7*α ≤ β) (hd : 0 ≤ δ)
    (hN : t.threshold ≤ Fintype.card A) (w : TableModel.Entry (A := A) rowSupport → Bool)
    (hε : ε < 1) (hw : t.error α β δ ha hb hd hN w ≤ ε) :
    t.Satisfies w (ε/(1-ε) +
      (1-((Fintype.card A).descFactorial (t.k+1):ℝ)/(Fintype.card A:ℝ)^(t.k+1))) := by
  let a₀ : A := Classical.choice inferInstance
  let b₀ : Fin (t.k+1) ↪ A := t.embedding hN
  let : Nonempty (Fin (t.k+1) ↪ A) := ⟨b₀⟩
  have hM := StarModel.starMean_pos rowSupport t.closure (0 : Fin (t.k+1))
    (actualProbability α β δ A) (actualProbability_mem ha hb hd)
    (actualProbability_pos α β δ) (fun _ => a₀) ((le_max_left _ _).trans hN)
  have hz := StarModel.starCount_pos_of_error rowSupport t.closure t.leaf t.closure_spec.2.2.1
    (actualProbability α β δ A) (actualProbability_mem ha hb hd) a₀ b₀ w hε hM hw
  let : Nonempty (StarModel.Stars (B := Fin (t.k+1)) rowSupport t.closure w) := Fintype.card_pos_iff.mp hz
  let : Nonempty (StarModel.Matches rowSupport w) :=
    ⟨StarModel.starBranch rowSupport t.closure w (0 : Fin (t.k+1)) (Classical.choice inferInstance)⟩
  have hh := StarModel.coupling_of_error rowSupport t.closure t.fields t.closure_spec.1
    t.leaf t.closure_spec.2.2.1 (actualProbability α β δ A) (actualProbability_mem ha hb hd)
    a₀ b₀ w hε hM hw
  refine ⟨inferInstance,StarModel.coupling (k := t.k) rowSupport t.closure t.fields t.closure_spec.1 w,?_,?_⟩
  · intro j
    apply (hh.1 j).trans
    have he := (FiniteLaw.distinct_tv (α := Fin (t.k+1)) (β := A))
    have hp := FiniteLaw.totalVariation_nonneg
      (((FiniteLaw.uniform : FiniteLaw (Fin (t.k+1) ↪ A)).map (fun b => (b : Fin (t.k+1) → A))))
      FiniteLaw.uniform
    rw [he] at hp
    simp only [Fintype.card_fin] at hp
    linarith
  · exact hh.2

end ConditionalTest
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
open scoped BigOperators
namespace HyperbolicObstruction
namespace FiniteLaw
variable {α β J : Type*} [Fintype α] [Fintype β] [Fintype J]

/-- All finite tests and any additional table event can be imposed at once.
The only premise is the actual expectation/probability estimate, not the
existence of a good table. -/
theorem exists_good_simultaneously (μ : FiniteLaw α) (f : J → α → ℝ)
    (hf : ∀ j a, 0 ≤ f j a) (bad : α → Prop) [DecidablePred bad]
    {ε : ℝ} (hε : 0 < ε)
    (h : (∑ j, μ.expect (f j)) + ε*μ.prob bad < ε) :
    ∃ a, ¬bad a ∧ ∀ j, f j a < ε := by
  let F (a : α) := (∑ j, f j a) + ε*(if bad a then 1 else 0)
  have he : μ.expect F < ε := by
    dsimp [F]
    rw [μ.expect_add,μ.expect_sum,μ.expect_mul]
    exact h
  obtain ⟨a,ha⟩ := μ.exists_lt_of_expect_lt F ε he
  have hs : 0 ≤ ∑ j, f j a := Finset.sum_nonneg fun j _ => hf j a
  have hb : ¬bad a := by
    intro hb
    dsimp [F] at ha
    simp only [hb,↓reduceIte,mul_one] at ha
    linarith
  refine ⟨a,hb,fun j => ?_⟩
  have hj : f j a ≤ ∑ j, f j a :=
    Finset.single_le_sum (fun j _ => hf j a) (Finset.mem_univ j)
  have hind : 0 ≤ ε * (if bad a then 1 else 0) :=
    mul_nonneg hε.le (by split_ifs; norm_num)
  exact (hj.trans (le_add_of_nonneg_right hind)).trans_lt ha

/-- Product law for the independent master and six-letter arrays. -/
def prod (μ : FiniteLaw α) (ν : FiniteLaw β) : FiniteLaw (α × β) where
  mass a := μ.mass a.1 * ν.mass a.2
  nonneg a := mul_nonneg (μ.nonneg _) (ν.nonneg _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum,ν.sum_one,mul_one]
    exact μ.sum_one

lemma expect_prod (μ : FiniteLaw α) (ν : FiniteLaw β) (f : α × β → ℝ) :
    (μ.prod ν).expect f = μ.expect (fun a => ν.expect (fun b => f (a,b))) := by
  unfold expect prod
  simp only [Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

lemma expect_prod_fst (μ : FiniteLaw α) (ν : FiniteLaw β) (f : α → ℝ) :
    (μ.prod ν).expect (fun a => f a.1) = μ.expect f := by
  rw [expect_prod]
  simp only [expect_const]

lemma expect_prod_snd (μ : FiniteLaw α) (ν : FiniteLaw β) (f : β → ℝ) :
    (μ.prod ν).expect (fun a => f a.2) = ν.expect f := by
  rw [expect_prod]
  change μ.expect (fun _ => ν.expect f) = _
  exact μ.expect_const _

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
namespace IncidenceTemplate
variable {J A : Type*} [Fintype J] [Fintype A] [DecidableEq A] [Nonempty A]


/-- The alphabet of rank n+1, including each generator and its formal inverse.
This is an arbitrarily large cofinal set of the literal source alphabets. -/
abbrev SymmetricAlphabet (n : ℕ) := Fin (n+1) × Bool

lemma card_symmetricAlphabet (n : ℕ) : Fintype.card (SymmetricAlphabet n) = 2*(n+1) := by
  simp [Fintype.card_prod,Nat.mul_comm]

lemma alphabet_size_tendsto : Tendsto (fun n => Fintype.card (SymmetricAlphabet n)) atTop atTop := by
  apply tendsto_atTop_mono (f := fun n : ℕ => n) _ tendsto_id
  intro n
  rw [card_symmetricAlphabet]
  omega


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
namespace MasterGraph
open IncidenceTemplate

namespace Path
variable {a b c : Vertex}
def IsCore (p : Path a b) : Prop := ∀ f ∈ p.fields, ∃ e : Edge, f = .inl e

lemma eval_map {G H L : Type*} [Group G] [Group H] (f : G →* H)
    (l : Field → L) (r : L → G) (p : Path a b) :
    f (p.eval l r) = p.eval l (fun i => f (r i)) := by
  induction p with
  | nil => exact map_one f
  | cons s p ih =>
    simp only [eval,map_mul,ih]
    congr 1
    cases h : s.forward <;> simp [Step.value,h]
end Path



/-- The oriented source four-letter decoration, including the two given core sides. -/
def squareWord {G L : Type*} [Group G] (l : Field → L) (r : L → G) (τ : TwoPath) : G :=
  (first τ).value l r * (second τ).value l r * r (l (.inr (τ,0))) * r (l (.inr (τ,1)))

lemma squareWord_map {G H L : Type*} [Group G] [Group H] (f : G →* H)
    (l : Field → L) (r : L → G) (τ : TwoPath) :
    f (squareWord l r τ) = squareWord l (fun i => f (r i)) τ := by
  simp only [squareWord,map_mul,Step.value]
  split_ifs <;> simp

end MasterGraph

namespace LetterPresentation
open IncidenceTemplate MasterGraph
variable (n : ℕ)
abbrev Alphabet := SymmetricAlphabet n

def freeLetter (a : Alphabet n) : FreeGroup (Fin (n+1)) :=
  if a.2 then FreeGroup.of a.1 else (FreeGroup.of a.1)⁻¹

def inverseLetter : Alphabet n ≃ Alphabet n where
  toFun a := (a.1,!a.2)
  invFun a := (a.1,!a.2)
  left_inv := by rintro ⟨a,b⟩; cases b <;> rfl
  right_inv := by rintro ⟨a,b⟩; cases b <;> rfl

lemma freeLetter_inv (a : Alphabet n) : freeLetter n (inverseLetter n a) = (freeLetter n a)⁻¹ := by
  rcases a with ⟨i,b⟩
  cases b <;> simp [freeLetter,inverseLetter]

variable (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

/-- The literal source letter relators: all included fans, all included top
occurrences (with all seven fan slots), and every included square/six-letter
row, even rows that do not occur in any master match. -/
inductive Relator : FreeGroup (Fin (n+1)) → Prop
  | fan (l : Field → Alphabet n) (i : Fin 7)
      (present : w (TableModel.row rowSupport l (.inl i)) = true)
      (v : MasterGraph.Vertex) (p : MasterGraph.Path v v)
      (fields : p.fields.toFinset ⊆ rowSupport (.inl i)) : Relator (p.eval l (freeLetter n))
  | top (l : Field → Alphabet n)
      (present : w (TableModel.row rowSupport l (.inr (.inl ()))) = true)
      (fans : ∀ i : Fin 7, w (TableModel.row rowSupport l (.inl i)) = true)
      (v : MasterGraph.Vertex) (p : MasterGraph.Path v v) (core : p.IsCore) :
      Relator (p.eval l (freeLetter n))
  | square (l : Field → Alphabet n) (τ : TwoPath)
      (present : w (TableModel.row rowSupport l (.inr (.inr τ))) = true) :
      Relator (MasterGraph.squareWord l (freeLetter n) τ)
  | six (x : Fin 6 → Alphabet n) (present : d x = true) :
      Relator ((List.ofFn (freeLetter n ∘ x)).prod)

abbrev Group := PresentedGroup (Relator n w d)
instance group : _root_.Group (Group n w d) := instGroupPresentedGroup _

def letter (a : Alphabet n) : Group n w d := PresentedGroup.mk _ (freeLetter n a)













end LetterPresentation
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
attribute [local instance] Classical.propDecidable
namespace HyperbolicObstruction
namespace ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation

variable (n : ℕ)
abbrev FanRow := Σ i : Fin 7, rowSupport (.inl i) → Alphabet n
variable (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)

/-- Fan occurrences are the actual included rows, counted once even if several
top occurrences use them. Positions are NOT identified by generator labels. -/
abbrev Fan := {b : FanRow n // w ⟨.inl b.1,b.2⟩ = true}

abbrev Vertex := Unit ⊕ Fan n w
abbrev Edge := Fin (n+1) ⊕ (Σ b : Fan n w, FanVertex b.val.1)
abbrev Dart := Edge n w × Bool

def start : Dart n w → Vertex n w
  | (.inl _,_) => .inl ()
  | (.inr b,true) => .inr b.1
  | (.inr _,false) => .inl ()

def rev (l : Dart n w) : Dart n w := (l.1,!l.2)
def isApex : Vertex n w → Bool
  | .inl _ => false
  | .inr _ => true

lemma radial (l : Dart n w) (h : isApex n w (start n w l) = true) :
    isApex n w (start n w (rev n w l)) = false := by
  rcases l with ⟨e,b⟩; cases e <;> cases b <;> simp_all [start,isApex,rev]

abbrev Outgoing (f : Fan n w) := {l : Dart n w // start n w l = .inr f}

def radialLabel (f : Fan n w) (v : FanVertex f.val.1) : Outgoing n w f :=
  ⟨(.inr ⟨f,v⟩,true),rfl⟩

lemma radialLabel_bijective (f : Fan n w) : Function.Bijective (radialLabel n w f) := by
  constructor
  · intro a b h
    have hs : (⟨f,a⟩ : Σ b : Fan n w, FanVertex b.val.1) = ⟨f,b⟩ :=
      Sum.inr.inj (congrArg (fun d => d.val.1) h)
    exact eq_of_heq (Sigma.mk.inj_iff.mp hs).2
  · rintro ⟨⟨e,b⟩,h⟩
    rcases e with e | ⟨f',v⟩
    · simp [start] at h
    · cases b with
      | false => simp [start] at h
      | true =>
        have he : f' = f := Sum.inr.inj h
        subst f'
        exact ⟨v,rfl⟩

instance (f : Fan n w) : Fintype (Outgoing n w f) :=
  Fintype.ofEquiv (FanVertex f.val.1) (Equiv.ofBijective _ (radialLabel_bijective n w f))

lemma card_outgoing (f : Fan n w) : Fintype.card (Outgoing n w f) ≤ 5 := by
  classical
  rw [← Fintype.card_congr (Equiv.ofBijective _ (radialLabel_bijective n w f))]
  exact card_fanVertex_le f.val.1


end ConeSkeleton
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
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)

abbrev CoreRow := IncidenceTemplate.Edge → Alphabet n

def extendCore (a : CoreRow n) : Field → Alphabet n
  | .inl e => a e
  | .inr _ => (0,true)

/-- Only the 32 actual top fields index a top occurrence. Decorations are NOT
extra coordinates indexing redundant copies of a top cone. -/
abbrev Top := {a : CoreRow n //
  w (TableModel.row rowSupport (extendCore n a) (.inr (.inl ()))) = true ∧
  ∀ i : Fin 7, w (TableModel.row rowSupport (extendCore n a) (.inl i)) = true}

def slot (a : Top n w) (i : Fin 7) : Fan n w :=
  ⟨⟨i,fun f => extendCore n a.val f.val⟩,a.property.2 i⟩


lemma top_row_injective : Function.Injective
    (fun a : CoreRow n => TableModel.row rowSupport (extendCore n a) (.inr (.inl ()))) := by
  intro a b he
  funext e
  have hh := Sigma.mk.inj he
  have hh' : (fun f : rowSupport (.inr (.inl ())) => extendCore n a f.val) =
      (fun f : rowSupport (.inr (.inl ())) => extendCore n b f.val) := eq_of_heq hh.2
  exact congrFun hh' ⟨.inl e,by simp [rowSupport]⟩

def letterDart (a : Alphabet n) : Dart n w := (.inl a.1,a.2)

lemma rev_rev (l : Dart n w) : rev n w (rev n w l) = l := by
  rcases l with ⟨e,b⟩; cases b <;> rfl

lemma rev_letter (a : Alphabet n) : rev n w (letterDart n w a) =
    letterDart n w (inverseLetter n a) := rfl

lemma start_letter (a : Alphabet n) : start n w (letterDart n w a) = .inl () := by
  rcases a with ⟨e,b⟩; cases b <;> rfl

def macroVertex (a : Top n w) : MacroGraph.Vertex → Vertex n w
  | .inl (.inl i) => .inr (slot n w a i)
  | _ => .inl ()

def loose : IncidenceTemplate.Edge := ⟨(3,4),by decide⟩

/-- The literal map of the subdivided incidence graph from source02:72--79.
The exceptional two-edge path is radial X_D followed by the loose letter. -/
def macroStep (a : Top n w) {u v : MacroGraph.Vertex} (h : MacroGraph.Adjacent u v) : Dart n w := by
  rcases u with ((i|l)|⟨⟩) <;> rcases v with ((j|m)|⟨⟩)
  · exact h.elim
  · exact (.inr ⟨slot n w a i,⟨.inr m,h⟩⟩,true)
  · have hi : i = 3 := h
    subst i
    exact (.inr ⟨slot n w a 3,⟨.inl 3,by change IsFanVertex 3 (.inl 3); decide⟩⟩,true)
  · exact (.inr ⟨slot n w a j,⟨.inr l,h⟩⟩,false)
  · exact h.elim
  · exact rev n w (letterDart n w (a.val loose))
  · have hj : j = 3 := h
    subst j
    exact (.inr ⟨slot n w a 3,⟨.inl 3,by change IsFanVertex 3 (.inl 3); decide⟩⟩,false)
  · exact letterDart n w (a.val loose)
  · exact h.elim

lemma macroStep_start (a : Top n w) {u v : MacroGraph.Vertex} (h : MacroGraph.Adjacent u v) :
    start n w (macroStep n w a h) = macroVertex n w a u := by
  rcases u with ((i|l)|⟨⟩) <;> rcases v with ((j|m)|⟨⟩)
  · exact h.elim
  · rfl
  · have hi : i = 3 := h; subst i; rfl
  · rfl
  · exact h.elim
  · exact start_letter n w (inverseLetter n (a.val loose))
  · have hj : j = 3 := h; subst j; rfl
  · exact start_letter n w _
  · exact h.elim

lemma macroStep_reverse (a : Top n w) {u v : MacroGraph.Vertex} (h : MacroGraph.Adjacent u v) :
    macroStep n w a (MacroGraph.adjacent_symm h) = rev n w (macroStep n w a h) := by
  rcases u with ((i|l)|⟨⟩) <;> rcases v with ((j|m)|⟨⟩)
  · exact h.elim
  · rfl
  · have hi : i = 3 := h; subst i; rfl
  · rfl
  · exact h.elim
  · exact (rev_rev n w _).symm
  · have hj : j = 3 := h; subst j; rfl
  · rfl
  · exact h.elim

lemma macroStep_end (a : Top n w) {u v : MacroGraph.Vertex} (h : MacroGraph.Adjacent u v) :
    start n w (rev n w (macroStep n w a h)) = macroVertex n w a v := by
  rw [← macroStep_reverse]
  exact macroStep_start n w a _

/-- Each fan triangle retains its original edge field and BOTH distinct
radial ports, independently of repetitions in the assigned generator row. -/
abbrev FanTriangle := Σ b : Fan n w, {e : IncidenceTemplate.Edge // e ∈ fan b.val.1}

def fanLetter (f : FanTriangle n w) : Alphabet n :=
  f.1.val.2 ⟨.inl f.2.val,by simp [rowSupport]⟩

def fanLeft (f : FanTriangle n w) : FanVertex f.1.val.1 :=
  ⟨.inl f.2.val.val.1,(edge_fan_vertices _ _ f.2.property).1⟩
def fanRight (f : FanTriangle n w) : FanVertex f.1.val.1 :=
  ⟨.inr f.2.val.val.2,(edge_fan_vertices _ _ f.2.property).2⟩

def fanSide (f : FanTriangle n w) : Fin 3 → Dart n w :=
  ![(.inr ⟨f.1,fanLeft n w f⟩,true),letterDart n w (fanLetter n w f),
    (.inr ⟨f.1,fanRight n w f⟩,false)]

lemma fanSide_closed (f : FanTriangle n w) (i : Fin 3) :
    start n w (fanSide n w f (finRotate 3 i)) = start n w (rev n w (fanSide n w f i)) := by
  fin_cases i
  · exact start_letter n w _
  · exact (start_letter n w (inverseLetter n (fanLetter n w f))).symm
  · rfl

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
namespace HyperbolicObstruction
namespace LetterPresentation
open IncidenceTemplate MasterGraph
variable (n : ℕ)

lemma freeLetter_mk (a : Alphabet n) : freeLetter n a = FreeGroup.mk [a] := by
  rcases a with ⟨i,b⟩
  cases b <;> rfl

lemma mk_prod (w : List (Alphabet n)) :
    FreeGroup.mk w = (w.map (freeLetter n)).prod := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change FreeGroup.mk ([a]++w) = freeLetter n a * (w.map (freeLetter n)).prod
    rw [← FreeGroup.mul_mk,← freeLetter_mk,ih]

def stepLetter {a b : MasterGraph.Vertex} (l : Field → Alphabet n) (s : MasterGraph.Step a b) :
    Alphabet n := if s.forward then l s.field else inverseLetter n (l s.field)

lemma mk_stepLetter {a b : MasterGraph.Vertex} (l : Field → Alphabet n) (s : MasterGraph.Step a b) :
    FreeGroup.mk [stepLetter n l s] = s.value l (freeLetter n) := by
  rw [← freeLetter_mk]
  cases h : s.forward <;> simp [stepLetter,Step.value,h,freeLetter_inv]

def pathWord (l : Field → Alphabet n) : {a b : MasterGraph.Vertex} → MasterGraph.Path a b → List (Alphabet n)
  | _,_,.nil _ => []
  | _,_,.cons s p => stepLetter n l s :: pathWord l p

lemma pathWord_length {a b : MasterGraph.Vertex} (l : Field → Alphabet n) (p : MasterGraph.Path a b) :
    (pathWord n l p).length = p.length := by
  induction p with
  | nil => rfl
  | cons s p ih => simp [pathWord,Path.length,ih]

lemma mk_pathWord {a b : MasterGraph.Vertex} (l : Field → Alphabet n) (p : MasterGraph.Path a b) :
    FreeGroup.mk (pathWord n l p) = p.eval l (freeLetter n) := by
  induction p with
  | nil => rfl
  | cons s p ih =>
    change FreeGroup.mk ([stepLetter n l s] ++ pathWord n l p) = _
    rw [← FreeGroup.mul_mk,mk_stepLetter,ih]
    rfl

def literalSquare (l : Field → Alphabet n) (τ : TwoPath) : List (Alphabet n) :=
  [stepLetter n l (first τ), stepLetter n l (second τ), l (.inr (τ,0)), l (.inr (τ,1))]

lemma mk_literalSquare (l : Field → Alphabet n) (τ : TwoPath) :
    FreeGroup.mk (literalSquare n l τ) = squareWord l (freeLetter n) τ := by
  rw [mk_prod]
  simp only [literalSquare,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  rw [freeLetter_mk,freeLetter_mk,mk_stepLetter,mk_stepLetter]
  simp only [squareWord,mul_assoc]

variable (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

/-- Literal boundaries, retaining every side index of its graph walk or row.
The arbitrary fan/top walks will later be reduced to a finite list of defining
cycles; the disk theorem here has no area estimate. -/
inductive WordRelator : List (Alphabet n) → Prop
  | fan (l : Field → Alphabet n) (i : Fin 7)
      (present : w (TableModel.row rowSupport l (.inl i)) = true)
      (v : MasterGraph.Vertex) (p : MasterGraph.Path v v)
      (fields : p.fields.toFinset ⊆ rowSupport (.inl i)) : WordRelator (pathWord n l p)
  | top (l : Field → Alphabet n)
      (present : w (TableModel.row rowSupport l (.inr (.inl ()))) = true)
      (fans : ∀ i : Fin 7, w (TableModel.row rowSupport l (.inl i)) = true)
      (v : MasterGraph.Vertex) (p : MasterGraph.Path v v) (core : p.IsCore) :
      WordRelator (pathWord n l p)
  | square (l : Field → Alphabet n) (τ : TwoPath)
      (present : w (TableModel.row rowSupport l (.inr (.inr τ))) = true) :
      WordRelator (literalSquare n l τ)
  | six (x : Fin 6 → Alphabet n) (present : d x = true) : WordRelator (List.ofFn x)

lemma mk_ofFn (x : Fin 6 → Alphabet n) :
    FreeGroup.mk (List.ofFn x) = (List.ofFn (freeLetter n ∘ x)).prod := by
  rw [mk_prod,List.map_ofFn]

lemma wordRelator_image : FreeGroup.mk '' WordRelator n w d = Relator n w d := by
  ext g
  constructor
  · rintro ⟨v,hv,rfl⟩
    cases hv with
    | fan l i present v p fields =>
      rw [mk_pathWord]
      exact Relator.fan l i present v p fields
    | top l present fans v p core =>
      rw [mk_pathWord]
      exact Relator.top l present fans v p core
    | square l τ present =>
      rw [mk_literalSquare]
      exact Relator.square l τ present
    | six x present =>
      rw [mk_ofFn]
      exact Relator.six x present
  · intro hg
    cases hg with
    | fan l i present v p fields =>
      exact ⟨_,WordRelator.fan l i present v p fields,mk_pathWord n l p⟩
    | top l present fans v p core =>
      exact ⟨_,WordRelator.top l present fans v p core,mk_pathWord n l p⟩
    | square l τ present =>
      exact ⟨_,WordRelator.square l τ present,mk_literalSquare n l τ⟩
    | six x present => exact ⟨_,WordRelator.six x present,mk_ofFn n x⟩


end LetterPresentation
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
namespace Coincidence

variable {V S I : Type*} [Fintype V] [Fintype S] [Fintype I]
  [DecidableEq V] [DecidableEq S] [DecidableEq I]

/-- Signs remain separate at every position, even inside one unsigned class. -/
def signedAssignment {k n : ℕ} (c : V → Fin k) (ε : V → Bool) (a : Fin k → Fin (n+1)) :
    V → IncidenceTemplate.SymmetricAlphabet n := fun v => (a (c v), ε v)

def unsignedValues {n : ℕ} (σ : V → IncidenceTemplate.SymmetricAlphabet n) : Finset (Fin (n+1)) :=
  Finset.univ.image (fun v => (σ v).1)

def unsignedRank {n : ℕ} (σ : V → IncidenceTemplate.SymmetricAlphabet n) : ℕ :=
  Fintype.card V - (unsignedValues σ).card

omit [DecidableEq V] in
lemma unsignedValues_card_le {n : ℕ} (σ : V → IncidenceTemplate.SymmetricAlphabet n) :
    (unsignedValues σ).card ≤ Fintype.card V := Finset.card_image_le

omit [DecidableEq V] in
lemma signed_factorization {n : ℕ} (σ : V → IncidenceTemplate.SymmetricAlphabet n) :
    ∃ (c : V → Fin (unsignedValues σ).card) (ε : V → Bool)
      (a : Fin (unsignedValues σ).card → Fin (n+1)), signedAssignment c ε a = σ := by
  let e : unsignedValues σ ≃ Fin (unsignedValues σ).card :=
    (Fintype.equivFin _).trans (finCongr (Fintype.card_coe _))
  refine ⟨fun v => e ⟨(σ v).1,Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩⟩,
    fun v => (σ v).2, fun i => (e.symm i).val, ?_⟩
  funext v
  simp only [signedAssignment,Equiv.symm_apply_apply,Prod.eta]

omit [Fintype V] [DecidableEq V] [DecidableEq S] in
/-- A specified unsigned coincidence pattern is rare exactly when its number
of classes is smaller than the total independent trial cost. Distinctness is
explicit, so repeated occurrences are not incorrectly charged twice. -/
theorem signed_pattern_bound {k n : ℕ} (c : V → Fin k) (ε : V → Bool)
    (row : (V → IncidenceTemplate.SymmetricAlphabet n) → S → I)
    (p : I → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (q : S → ℝ) (hq : ∀ σ s, p (row σ s) = q s) :
    (FiniteLaw.bernoulliProduct p hp).prob (fun w => ∃ a : Fin k → Fin (n+1),
      Function.Injective (row (signedAssignment c ε a)) ∧
      BernoulliCandidates.Present row w (signedAssignment c ε a)) ≤
      (n+1:ℝ)^k * ∏ s, q s := by
  classical
  let μ := FiniteLaw.bernoulliProduct p hp
  apply (μ.prob_exists_le (fun a w => Function.Injective (row (signedAssignment c ε a)) ∧
    BernoulliCandidates.Present row w (signedAssignment c ε a))).trans
  have hq0 : 0 ≤ ∏ s, q s := by
    exact Finset.prod_nonneg fun s _ =>
      (hq (signedAssignment c ε (fun _ => 0)) s ▸ (hp _).1)
  calc
    _ ≤ ∑ a : Fin k → Fin (n+1), ∏ s, q s := by
      apply Finset.sum_le_sum
      intro a _
      by_cases hi : Function.Injective (row (signedAssignment c ε a))
      · simp only [hi,true_and]
        change (FiniteLaw.bernoulliProduct p hp).prob _ ≤ _
        rw [BernoulliCandidates.prob_present row p hp _ hi]
        simp only [hq,le_refl]
      · simp only [hi,false_and,FiniteLaw.prob,ite_false,FiniteLaw.expect_const]
        exact hq0
    _ = _ := by simp [Nat.cast_pow,Nat.cast_add]


omit [DecidableEq S] in
lemma patterns_bound {k n : ℕ}
    (row : (V → IncidenceTemplate.SymmetricAlphabet n) → S → I)
    (p : I → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (q : S → ℝ) (hq : ∀ σ s, p (row σ s) = q s) :
    (FiniteLaw.bernoulliProduct p hp).prob (fun w => ∃ (c : V → Fin k) (ε : V → Bool)
      (a : Fin k → Fin (n+1)), Function.Injective (row (signedAssignment c ε a)) ∧
      BernoulliCandidates.Present row w (signedAssignment c ε a)) ≤
      (k:ℝ)^Fintype.card V * 2^Fintype.card V * ((n+1:ℝ)^k * ∏ s, q s) := by
  classical
  let μ := FiniteLaw.bernoulliProduct p hp
  apply (μ.prob_exists_le _).trans
  calc
    _ ≤ ∑ c : V → Fin k, ∑ ε : V → Bool, ((n+1:ℝ)^k * ∏ s, q s) := by
      apply Finset.sum_le_sum
      intro c _
      exact (μ.prob_exists_le _).trans (Finset.sum_le_sum fun ε _ =>
        signed_pattern_bound c ε row p hp q hq)
    _ = _ := by simp [Nat.cast_pow,mul_assoc]

def rankRate (J : ℕ) (cost N : ℝ) : ℝ :=
  ∑ k : Fin (J+1), if (k:ℝ)+cost < 0 then
    (k:ℝ)^J * 2^J * N^((k:ℝ)+cost) else 0


lemma rankRate_tendsto (J : ℕ) (cost : ℝ) :
    Tendsto (rankRate J cost) atTop (𝓝 0) := by
  unfold rankRate
  have hh (k : Fin (J+1)) : Tendsto (fun N : ℝ => if (k:ℝ)+cost < 0 then
      (k:ℝ)^J * 2^J * N^((k:ℝ)+cost) else 0) atTop (𝓝 0) := by
    split_ifs with h
    · have ht := (tendsto_rpow_neg_atTop (neg_pos.mpr h)).const_mul ((k:ℝ)^J * 2^J)
      simpa only [neg_neg,mul_zero] using ht
    · exact tendsto_const_nhds
  simpa only [rankRate,Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun k _ => hh k)

/-- Concrete bad event: an included collection of distinct trials has more
unsigned coincidences than its information budget permits. -/
def RankBad {n : ℕ} (row : (V → IncidenceTemplate.SymmetricAlphabet n) → S → I)
    (cost : ℝ) (w : I → Bool) : Prop :=
  ∃ σ, Function.Injective (row σ) ∧ BernoulliCandidates.Present row w σ ∧
    (Fintype.card V:ℝ)+cost < unsignedRank σ

instance {n : ℕ} (row : (V → IncidenceTemplate.SymmetricAlphabet n) → S → I)
    (cost : ℝ) : DecidablePred (RankBad row cost) := fun _ => Classical.propDecidable _

omit [Fintype S] [Fintype I] [DecidableEq V] [DecidableEq S] [DecidableEq I] in
lemma rank_bad_classes {n : ℕ}
    (row : (V → IncidenceTemplate.SymmetricAlphabet n) → S → I) (cost : ℝ) (w : I → Bool)
    (h : RankBad row cost w) :
    ∃ k : Fin (Fintype.card V+1), (k:ℝ)+cost < 0 ∧
      ∃ (c : V → Fin k) (ε : V → Bool) (a : Fin k → Fin (n+1)),
        Function.Injective (row (signedAssignment c ε a)) ∧
        BernoulliCandidates.Present row w (signedAssignment c ε a) := by
  obtain ⟨σ,hi,hp,hr⟩ := h
  have hk := unsignedValues_card_le σ
  have hr' : ((unsignedValues σ).card:ℝ)+cost < 0 := by
    rw [unsignedRank,Nat.cast_sub hk] at hr
    linarith
  obtain ⟨c,ε,a,ha⟩ := signed_factorization σ
  exact ⟨⟨_,Nat.lt_succ_of_le hk⟩,hr',c,ε,a,by simpa only [ha] using hi,by simpa only [ha] using hp⟩

omit [DecidableEq S] in
/-- The finite first-moment coincidence estimate, including every sign choice
and every unsigned partition. -/
theorem rank_bad_bound {n : ℕ}
    (row : (V → IncidenceTemplate.SymmetricAlphabet n) → S → I)
    (p : I → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (cost : S → ℝ) (hq : ∀ σ s,
      p (row σ s) = (Fintype.card (IncidenceTemplate.SymmetricAlphabet n):ℝ)^(cost s)) :
    (FiniteLaw.bernoulliProduct p hp).prob (RankBad row (∑ s, cost s)) ≤
      rankRate (Fintype.card V) (∑ s, cost s)
        (Fintype.card (IncidenceTemplate.SymmetricAlphabet n)) := by
  classical
  let μ := FiniteLaw.bernoulliProduct p hp
  let N : ℝ := Fintype.card (IncidenceTemplate.SymmetricAlphabet n)
  have hN : 0 < N := by dsimp [N]; exact_mod_cast Fintype.card_pos
  have hbase : (n+1:ℝ) ≤ N := by
    dsimp [N]
    rw [IncidenceTemplate.card_symmetricAlphabet]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  let E (k : Fin (Fintype.card V+1)) (w : I → Bool) : Prop :=
    (k:ℝ)+(∑ s, cost s) < 0 ∧
      ∃ (c : V → Fin k) (ε : V → Bool) (a : Fin k → Fin (n+1)),
        Function.Injective (row (signedAssignment c ε a)) ∧
        BernoulliCandidates.Present row w (signedAssignment c ε a)
  have hmono : μ.prob (RankBad row (∑ s, cost s)) ≤
      μ.prob (fun w => ∃ k, E k w) :=
    μ.prob_mono (fun w h => rank_bad_classes row (∑ s, cost s) w h)
  have hunion : μ.prob (fun w => ∃ k, E k w) ≤ ∑ k, μ.prob (E k) := by
    convert μ.prob_exists_le E using 1
    congr 1
  apply hmono.trans (hunion.trans _)
  unfold rankRate
  apply Finset.sum_le_sum
  intro k _
  dsimp only [E]
  by_cases hk : (k:ℝ)+(∑ s, cost s) < 0
  · simp only [hk,true_and,ite_true]
    apply (patterns_bound row p hp (fun s => N^(cost s)) hq).trans
    have hpow : (n+1:ℝ)^k.val ≤ N^k.val := pow_le_pow_left₀ (by positivity) hbase _
    have he : N^k.val * (∏ s, N^(cost s)) = N^((k:ℝ)+(∑ s, cost s)) := by
      rw [← Real.rpow_sum_of_pos hN,← Real.rpow_natCast,← Real.rpow_add hN]
    rw [← he]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hpow (Finset.prod_nonneg fun s _ => Real.rpow_nonneg hN.le _))
      (by positivity)
  · simp only [hk,false_and,ite_false,FiniteLaw.prob,FiniteLaw.expect_const,le_refl]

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
open Filter Topology
namespace HyperbolicObstruction
namespace IncidenceTemplate
namespace Occurrences

/-- Table types and the incidence of all seven fan slots of every top. Fans
are indexed once, including those used by more than one top. -/
abbrev Shape (s u q : ℕ) := Σ t : Fin u → Fin 7,
  (Fin s → (i : Fin 7) → {b : Fin u // t b = i}) × (Fin q → TwoPath)

abbrev Entry (A : Type*) := TableModel.Entry (A := A) rowSupport ⊕ (Fin 6 → A)

def probability (α β δ : ℝ) (A : Type*) [Fintype A] : Entry A → ℝ
  | .inl e => actualProbability α β δ A e.1
  | .inr _ => SixTable.probability (A := A) δ

lemma probability_mem {α β δ : ℝ} {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    (ha : 0 ≤ α) (hb : 7*α ≤ β) (hd : 0 ≤ δ) (e : Entry A) :
    probability α β δ A e ∈ Set.Icc (0:ℝ) 1 := by
  cases e with
  | inl e => exact actualProbability_mem ha hb hd e.1
  | inr _ => exact SixTable.probability_mem hd


end Occurrences
end IncidenceTemplate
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

noncomputable section
open scoped BigOperators
open Filter Topology
namespace HyperbolicObstruction
namespace IncidenceTemplate
namespace Occurrences

namespace Shape
variable {s u q v : ℕ} (T : Shape s u q)

/-- Literal field positions in source diagram:rank. -/
abbrev Pos (v : ℕ) := Fin s ⊕ ((Σ b : Fin u, rowSupport (.inl (T.1 b))) ⊕
  ((Σ e : Fin q, squareSupport (T.2.2 e)) ⊕ (Fin v × Fin 6)))

abbrev Trial (s u q v : ℕ) := Fin s ⊕ (Fin u ⊕ (Fin q ⊕ Fin v))

def coreCoord (a : Fin s) (e : Edge) : T.Pos v :=
  if he : isLoose e then .inl a else
    .inr (.inl ⟨(T.2.1 a (pointOfRepresentative e.val.1)).val,
      ⟨.inl e, by
        simp only [rowSupport,Finset.mem_map,Function.Embedding.inl_apply,
          Sum.inl.injEq]
        refine ⟨e,?_,rfl⟩
        simp only [fan,Finset.mem_filter,Finset.mem_univ,true_and]
        exact ⟨(T.2.1 a (pointOfRepresentative e.val.1)).property.symm,he⟩⟩⟩)

def topCoord (a : Fin s) (f : rowSupport (.inr (.inl ()))) : T.Pos v :=
  match f with
  | ⟨.inl e,_⟩ => T.coreCoord a e
  | ⟨.inr _,h⟩ => False.elim (by simp [rowSupport] at h)

/-- Every position refers to the original arrays. A top is its independent
mark, not a new independent copy of its correlated fan entries. -/
def row {A : Type*} (σ : T.Pos v → A) : Trial s u q v → Entry A
  | .inl a => .inl ⟨.inr (.inl ()),fun f => σ (T.topCoord a f)⟩
  | .inr (.inl b) => .inl ⟨.inl (T.1 b),fun f => σ (.inr (.inl ⟨b,f⟩))⟩
  | .inr (.inr (.inl e)) => .inl ⟨.inr (.inr (T.2.2 e)),fun f => σ (.inr (.inr (.inl ⟨e,f⟩)))⟩
  | .inr (.inr (.inr e)) => .inr (fun i => σ (.inr (.inr (.inr (e,i)))))

def cost (α β δ : ℝ) : Trial s u q v → ℝ
  | .inl _ => -actualRowCost α β δ (.inr (.inl ()))
  | .inr (.inl b) => -actualRowCost α β δ (.inl (T.1 b))
  | .inr (.inr (.inl e)) => -actualRowCost α β δ (.inr (.inr (T.2.2 e)))
  | .inr (.inr (.inr _)) => -3-δ

lemma probability_row {A : Type*} [Fintype A] (α β δ : ℝ) (σ : T.Pos v → A)
    (r : Trial s u q v) : probability α β δ A (T.row σ r) =
      (Fintype.card A:ℝ)^(T.cost α β δ r) := by
  rcases r with a | (b | (e | e)) <;> rfl

lemma square_card (τ : TwoPath) : (squareSupport τ).card = 4 := by
  simp [squareSupport,twoPath_ne τ]

lemma cardinal_positions : Fintype.card (T.Pos v) = s + (∑ b, (fan (T.1 b)).card) + 4*q + 6*v := by
  rw [← Nat.card_eq_fintype_card]
  simp only [Pos, Nat.card_sum, Nat.card_sigma, Nat.card_prod, Nat.card_fin]
  simp only [Nat.card_eq_fintype_card, Fintype.card_coe, rowSupport, Finset.card_map,
    square_card, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

/-- Cancellation of the field count with the exact negative Bernoulli costs.
This is the source rank budget, with p=3-beta and f=2-alpha. -/
lemma rank_budget (α β δ : ℝ) : (Fintype.card (T.Pos v):ℝ) + ∑ r : Trial s u q v, T.cost α β δ r =
    ((3-β)-7*(2-α))*s + (2-α)*u + (2-δ)*q + (3-δ)*v := by
  rw [cardinal_positions]
  simp only [cost,Fintype.sum_sum_type,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,actualRowCost,rowCost,rowSurcharge]
  push_cast
  rw [Finset.sum_neg_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

/-- The source good-rank condition for this literal collection shape. -/
def Good {n : ℕ} (α β δ : ℝ) (w : Entry (SymmetricAlphabet n) → Bool) : Prop :=
  ∀ σ : T.Pos v → SymmetricAlphabet n,
    Function.Injective (T.row σ) → BernoulliCandidates.Present T.row w σ →
      (Coincidence.unsignedRank σ : ℝ) ≤
        ((3-β)-7*(2-α))*s + (2-α)*u + (2-δ)*q + (3-δ)*v

instance {n : ℕ} (α β δ : ℝ) : DecidablePred (T.Good (v := v) (n := n) α β δ) :=
  fun _ => Classical.propDecidable _

lemma not_good_iff {n : ℕ} (α β δ : ℝ) (w : Entry (SymmetricAlphabet n) → Bool) :
    ¬T.Good (v := v) α β δ w ↔ Coincidence.RankBad (T.row (v := v)) (∑ r : Trial s u q v, T.cost α β δ r) w := by
  classical
  simp only [Good,Coincidence.RankBad,T.rank_budget,not_forall,not_le]
  aesop

/-- Source diagram:rank for a fixed shape, uniformly over all literal signed
assignments and all distinct actual trials. -/
theorem bad_bound {n : ℕ} {α β δ : ℝ}
    (ha : 0 ≤ α) (hb : 7*α ≤ β) (hd : 0 ≤ δ) :
    (FiniteLaw.bernoulliProduct (probability α β δ (SymmetricAlphabet n))
      (probability_mem ha hb hd)).prob (fun w => ¬T.Good (v := v) α β δ w) ≤
      Coincidence.rankRate (Fintype.card (T.Pos v)) (∑ r : Trial s u q v, T.cost α β δ r)
        (Fintype.card (SymmetricAlphabet n)) := by
  classical
  simp_rw [T.not_good_iff]
  exact Coincidence.rank_bad_bound T.row _ _ (T.cost α β δ) (T.probability_row α β δ)

end Shape
end Occurrences
end IncidenceTemplate
end HyperbolicObstruction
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
namespace IncidenceTemplate.Occurrences

instance shapeFintype (s u q : ℕ) : Fintype (Shape s u q) := by
  classical
  unfold Shape
  letI (t : Fin u → Fin 7) : Fintype ((Fin s → (i : Fin 7) → {b : Fin u // t b = i}) ×
      (Fin q → TwoPath)) := inferInstance
  infer_instance

/-- Each count is bounded separately. Thus every collection of at most M
occurrences is included, with all its retained fan slots. This harmless stronger
finite family needs no union over diagram copies or equality guesses. -/
abbrev BoundedShape (M : ℕ) := Σ s : Fin (M+1), Σ u : Fin (M+1),
  Σ q : Fin (M+1), Σ _ : Fin (M+1), Shape s u q

instance (M : ℕ) : Fintype (BoundedShape M) := by
  classical
  unfold BoundedShape
  infer_instance

namespace BoundedShape
variable {M : ℕ} (b : BoundedShape M)
abbrev tops := b.1.val
abbrev fans := b.2.1.val
abbrev squares := b.2.2.1.val
abbrev sixes := b.2.2.2.1.val
abbrev shape : Shape b.tops b.fans b.squares := b.2.2.2.2

def Good {n : ℕ} (α β δ : ℝ) (w : Entry (SymmetricAlphabet n) → Bool) :=
  b.shape.Good (v := b.sixes) α β δ w
instance {n : ℕ} (α β δ : ℝ) : DecidablePred (b.Good (n := n) α β δ) :=
  fun _ => Classical.propDecidable _

def rate (α β δ N : ℝ) : ℝ :=
  Coincidence.rankRate (Fintype.card (b.shape.Pos b.sixes))
    (∑ r : Shape.Trial b.tops b.fans b.squares b.sixes, b.shape.cost α β δ r) N


lemma rate_tendsto (α β δ : ℝ) : Tendsto (b.rate α β δ) atTop (𝓝 0) :=
  Coincidence.rankRate_tendsto _ _

lemma bad_bound {n : ℕ} {α β δ : ℝ} (ha : 0 ≤ α) (hb : 7*α ≤ β) (hd : 0 ≤ δ) :
    (FiniteLaw.bernoulliProduct (probability α β δ (SymmetricAlphabet n))
      (probability_mem ha hb hd)).prob (fun w => ¬b.Good α β δ w) ≤
      b.rate α β δ (Fintype.card (SymmetricAlphabet n)) :=
  b.shape.bad_bound ha hb hd
end BoundedShape

/-- The exact source diagram:rank conclusion at any fixed finite size. -/
def GoodUpTo (M : ℕ) {n : ℕ} (α β δ : ℝ) (w : Entry (SymmetricAlphabet n) → Bool) :=
  ∀ b : BoundedShape M, b.Good α β δ w
instance (M : ℕ) {n : ℕ} (α β δ : ℝ) : DecidablePred (GoodUpTo M (n := n) α β δ) :=
  fun _ => Classical.propDecidable _

def rankRate (M : ℕ) (α β δ N : ℝ) : ℝ := ∑ b : BoundedShape M, b.rate α β δ N


lemma rankRate_tendsto (M : ℕ) (α β δ : ℝ) : Tendsto (rankRate M α β δ) atTop (𝓝 0) := by
  unfold rankRate
  simpa only [rankRate,Finset.sum_const_zero] using
    tendsto_finsetSum (Finset.univ : Finset (BoundedShape M)) (fun b _ => b.rate_tendsto α β δ)

/-- The bounded-rank bad-event probability tends to zero, with literal costs
and original full probability space. -/
theorem rank_bad_bound (M : ℕ) {n : ℕ} {α β δ : ℝ}
    (ha : 0 ≤ α) (hb : 7*α ≤ β) (hd : 0 ≤ δ) :
    (FiniteLaw.bernoulliProduct (probability α β δ (SymmetricAlphabet n))
      (probability_mem ha hb hd)).prob (fun w => ¬GoodUpTo M α β δ w) ≤
      rankRate M α β δ (Fintype.card (SymmetricAlphabet n)) := by
  classical
  simp only [GoodUpTo,not_forall]
  exact (FiniteLaw.prob_exists_le _ _).trans (Finset.sum_le_sum fun b _ => b.bad_bound ha hb hd)

lemma GoodUpTo.rank_bound {M n s u q v : ℕ} {α β δ : ℝ}
    {w : Entry (SymmetricAlphabet n) → Bool} (h : GoodUpTo M α β δ w)
    (T : Shape s u q) (hs : s ≤ M) (hu : u ≤ M) (hq : q ≤ M) (hv : v ≤ M) :
    T.Good (v := v) α β δ w :=
  h ⟨⟨s,Nat.lt_succ_of_le hs⟩,⟨u,Nat.lt_succ_of_le hu⟩,
    ⟨q,Nat.lt_succ_of_le hq⟩,⟨v,Nat.lt_succ_of_le hv⟩,T⟩

lemma GoodUpTo.mono {M L n : ℕ} {α β δ : ℝ} {w : Entry (SymmetricAlphabet n) → Bool}
    (h : GoodUpTo M α β δ w) (hLM : L ≤ M) : GoodUpTo L α β δ w := by
  intro b
  exact h.rank_bound b.shape ((Nat.le_of_lt_succ b.1.isLt).trans hLM)
    ((Nat.le_of_lt_succ b.2.1.isLt).trans hLM)
    ((Nat.le_of_lt_succ b.2.2.1.isLt).trans hLM)
    ((Nat.le_of_lt_succ b.2.2.2.1.isLt).trans hLM)

end IncidenceTemplate.Occurrences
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
open scoped BigOperators
namespace HyperbolicObstruction
namespace IncidenceTemplate.Occurrences.Shape

variable {s u q v : ℕ} (T : Shape s u q)

/-- Integer weights on the occurrences, with fan slots retained at every level. -/
structure Weights where
  top : Fin s → ℕ
  fan : Fin u → ℕ
  square : Fin q → ℕ
  six : Fin v → ℕ
  slot : ∀ a i, top a ≤ fan (T.2.1 a i).val

namespace Weights
variable {T}
variable (W : T.Weights (v := v))
local instance : DecidableEq (T.Pos v) := Classical.typeDecidableEq _

def position : T.Pos v → ℕ
  | .inl a => W.top a
  | .inr (.inl ⟨b,_⟩) => W.fan b
  | .inr (.inr (.inl ⟨e,_⟩)) => W.square e
  | .inr (.inr (.inr (e,_))) => W.six e

abbrev TopAt (j : ℕ) := {a : Fin s // j < W.top a}
abbrev FanAt (j : ℕ) := {b : Fin u // j < W.fan b}
abbrev SquareAt (j : ℕ) := {e : Fin q // j < W.square e}
abbrev SixAt (j : ℕ) := {e : Fin v // j < W.six e}

abbrev topEnum (j : ℕ) := Fintype.equivFin (W.TopAt j)
abbrev fanEnum (j : ℕ) := Fintype.equivFin (W.FanAt j)
abbrev squareEnum (j : ℕ) := Fintype.equivFin (W.SquareAt j)
abbrev sixEnum (j : ℕ) := Fintype.equivFin (W.SixAt j)

abbrev topIndex (j : ℕ) (a : Fin (Fintype.card (W.TopAt j))) : Fin s := ((W.topEnum j).symm a).val
abbrev fanIndex (j : ℕ) (b : Fin (Fintype.card (W.FanAt j))) : Fin u := ((W.fanEnum j).symm b).val
abbrev squareIndex (j : ℕ) (e : Fin (Fintype.card (W.SquareAt j))) : Fin q := ((W.squareEnum j).symm e).val
abbrev sixIndex (j : ℕ) (e : Fin (Fintype.card (W.SixAt j))) : Fin v := ((W.sixEnum j).symm e).val

/-- The literal collection at level j; a retained top keeps every fan slot. -/
def atLevel (j : ℕ) : Shape (Fintype.card (W.TopAt j)) (Fintype.card (W.FanAt j))
    (Fintype.card (W.SquareAt j)) :=
  ⟨fun b => T.1 (W.fanIndex j b),
    (fun a i => ⟨W.fanEnum j ⟨(T.2.1 (W.topIndex j a) i).val,
      lt_of_lt_of_le ((W.topEnum j).symm a).property (W.slot _ i)⟩, by
        simp only [fanIndex,Equiv.symm_apply_apply]
        exact (T.2.1 (W.topIndex j a) i).property⟩),
    fun e => T.2.2 (W.squareIndex j e)⟩

/-- Positions and trials embed in the unchanged original arrays. -/
def embedPosition (j : ℕ) : (W.atLevel j).Pos (Fintype.card (W.SixAt j)) → T.Pos v
  | .inl a => .inl (W.topIndex j a)
  | .inr (.inl ⟨b,f⟩) => .inr (.inl ⟨W.fanIndex j b,f⟩)
  | .inr (.inr (.inl ⟨e,f⟩)) => .inr (.inr (.inl ⟨W.squareIndex j e,f⟩))
  | .inr (.inr (.inr (e,i))) => .inr (.inr (.inr (W.sixIndex j e,i)))

def embedTrial (j : ℕ) : Trial (Fintype.card (W.TopAt j)) (Fintype.card (W.FanAt j))
    (Fintype.card (W.SquareAt j)) (Fintype.card (W.SixAt j)) → Trial s u q v
  | .inl a => .inl (W.topIndex j a)
  | .inr (.inl b) => .inr (.inl (W.fanIndex j b))
  | .inr (.inr (.inl e)) => .inr (.inr (.inl (W.squareIndex j e)))
  | .inr (.inr (.inr e)) => .inr (.inr (.inr (W.sixIndex j e)))

lemma embedPosition_injective (j : ℕ) : Function.Injective (W.embedPosition j) := by
  intro x y h
  rcases x with a | (⟨b,f⟩ | (⟨e,f⟩ | ⟨e,i⟩)) <;>
    rcases y with a' | (⟨b',f'⟩ | (⟨e',f'⟩ | ⟨e',i'⟩)) <;>
    simp only [embedPosition,Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl] at h ⊢
  · exact (W.topEnum j).symm.injective (Subtype.ext h)
  · have hb : b = b' := (W.fanEnum j).symm.injective (Subtype.ext (congrArg Sigma.fst h))
    subst b'
    cases h
    rfl
  · have he : e = e' := (W.squareEnum j).symm.injective (Subtype.ext (congrArg Sigma.fst h))
    subst e'
    cases h
    rfl
  · obtain ⟨he,hi⟩ := Prod.mk.inj h
    exact Prod.ext ((W.sixEnum j).symm.injective (Subtype.ext he)) hi

lemma embedTrial_injective (j : ℕ) : Function.Injective (W.embedTrial j) := by
  intro x y h
  rcases x with a | (b | (e | e)) <;>
    rcases y with a' | (b' | (e' | e')) <;>
    simp only [embedTrial,Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl] at h ⊢
  · exact (W.topEnum j).symm.injective (Subtype.ext h)
  · exact (W.fanEnum j).symm.injective (Subtype.ext h)
  · exact (W.squareEnum j).symm.injective (Subtype.ext h)
  · exact (W.sixEnum j).symm.injective (Subtype.ext h)

lemma image_embedPosition (j : ℕ) : Finset.univ.image (W.embedPosition j) =
    Finset.univ.filter (fun p => j < W.position p) := by
  ext p
  simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_filter]
  constructor
  · rintro ⟨x,rfl⟩
    rcases x with a | (⟨b,f⟩ | (⟨e,f⟩ | ⟨e,i⟩))
    · exact ((W.topEnum j).symm a).property
    · exact ((W.fanEnum j).symm b).property
    · exact ((W.squareEnum j).symm e).property
    · exact ((W.sixEnum j).symm e).property
  · intro hp
    rcases p with a | (⟨b,f⟩ | (⟨e,f⟩ | ⟨e,i⟩))
    · exact ⟨.inl (W.topEnum j ⟨a,hp⟩),by simp only [embedPosition,topIndex,Equiv.symm_apply_apply]⟩
    · refine ⟨.inr (.inl ⟨W.fanEnum j ⟨b,hp⟩,⟨f.val,?_⟩⟩),?_⟩
      · simpa only [atLevel,fanIndex,Equiv.symm_apply_apply] using f.property
      · simp only [embedPosition,Sum.inr.injEq,Sum.inl.injEq]
        refine Sigma.ext ?_ ?_
        · exact congrArg Subtype.val ((W.fanEnum j).symm_apply_apply ⟨b,hp⟩)
        · refine (Subtype.heq_iff_coe_eq ?_).mpr ?_
          · intro x; simp only [fanIndex,Equiv.symm_apply_apply]
          · rfl
    · refine ⟨.inr (.inr (.inl ⟨W.squareEnum j ⟨e,hp⟩,⟨f.val,?_⟩⟩)),?_⟩
      · simpa only [atLevel,squareIndex,Equiv.symm_apply_apply] using f.property
      · simp only [embedPosition,Sum.inr.injEq,Sum.inl.injEq]
        refine Sigma.ext ?_ ?_
        · exact congrArg Subtype.val ((W.squareEnum j).symm_apply_apply ⟨e,hp⟩)
        · refine (Subtype.heq_iff_coe_eq ?_).mpr ?_
          · intro x; simp only [squareIndex,Equiv.symm_apply_apply]
          · rfl
    · exact ⟨.inr (.inr (.inr (W.sixEnum j ⟨e,hp⟩,i))),by simp only [embedPosition,sixIndex,Equiv.symm_apply_apply]⟩

lemma coreCoord_embed (j : ℕ) (a : Fin (Fintype.card (W.TopAt j))) (e : Edge) :
    W.embedPosition j ((W.atLevel j).coreCoord (v := Fintype.card (W.SixAt j)) a e) =
      T.coreCoord (v := v) (W.topIndex j a) e := by
  simp only [coreCoord]
  split_ifs <;> simp [embedPosition,atLevel,fanIndex]
  refine (Subtype.heq_iff_coe_eq ?_).mpr ?_
  · intro f; simp only [Equiv.symm_apply_apply]
  · rfl

lemma row_embed {A : Type*} (j : ℕ) (σ : T.Pos v → A)
    (r : Trial (Fintype.card (W.TopAt j)) (Fintype.card (W.FanAt j))
    (Fintype.card (W.SquareAt j)) (Fintype.card (W.SixAt j))) :
    (W.atLevel j).row (σ ∘ W.embedPosition j) r = T.row σ (W.embedTrial j r) := by
  rcases r with a | (b | (e | e))
  · simp only [row,embedTrial]
    apply congrArg Sum.inl
    refine Sigma.ext ?_ ?_
    · rfl
    apply heq_of_eq
    funext f
    rcases f with ⟨f,hf⟩
    rcases f with e | x
    · simp only [Function.comp_apply,topCoord,coreCoord_embed]
    · simp [rowSupport] at hf
  · rfl
  · rfl
  · rfl

lemma rank_embed {n : ℕ} (j : ℕ) (σ : T.Pos v → SymmetricAlphabet n) :
    Coincidence.unsignedRank (σ ∘ W.embedPosition j) =
      Coincidence.rankOn (fun p => (σ p).1) (Finset.univ.filter (fun p => j < W.position p)) := by
  rw [← image_embedPosition]
  simp only [Coincidence.unsignedRank,Coincidence.rankOn,Coincidence.unsignedValues,
    Finset.card_image_of_injective _ (W.embedPosition_injective j),Finset.card_univ,
    Finset.image_image,Function.comp_def]


end Weights
end IncidenceTemplate.Occurrences.Shape
end HyperbolicObstruction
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
namespace IncidenceTemplate.Occurrences.Shape.Weights

variable {s u q v : ℕ} {T : Shape s u q} (W : T.Weights (v := v))
local instance : DecidableEq (T.Pos v) := Classical.typeDecidableEq _

lemma positions_le {K : ℕ} (ht : ∀ a, W.top a ≤ K) (hf : ∀ b, W.fan b ≤ K)
    (hq : ∀ e, W.square e ≤ K) (hd : ∀ e, W.six e ≤ K) (p : T.Pos v) : W.position p ≤ K := by
  rcases p with a | (⟨b,f⟩ | (⟨e,f⟩ | ⟨e,i⟩))
  · exact ht a
  · exact hf b
  · exact hq e
  · exact hd e

lemma layer_card {I : Type*} [Fintype I] (r : I → ℕ) (K : ℕ) (h : ∀ i, r i ≤ K) :
    (∑ j ∈ Finset.range K, (Fintype.card {i : I // j < r i} : ℝ)) = ∑ i, (r i : ℝ) := by
  classical
  have hh := Coincidence.layer_cake Finset.univ r K (fun i _ => h i)
  exact_mod_cast (by simpa only [Fintype.card_subtype] using hh :
    (∑ j ∈ Finset.range K, Fintype.card {i : I // j < r i}) = ∑ i, r i)



end IncidenceTemplate.Occurrences.Shape.Weights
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
namespace HyperbolicObstruction.IncidenceTemplate.Occurrences.Shape.Weights
attribute [local instance] Classical.propDecidable
variable {s u q v : ℕ} {T : Shape s u q} (W : T.Weights (v := v))
local instance : DecidableEq (T.Pos v) := Classical.typeDecidableEq _

/-- Only the occurrence collections retained at each positive weight level
need be small; the complete alphabet's array is not bounded by the fragment.
This is the literal layer application of source diagram:weighted-rank. -/
theorem rank_level_bound_local {M n : ℕ} {α β δ : ℝ} {w : Entry (SymmetricAlphabet n) → Bool}
    (h : GoodUpTo M α β δ w) (j : ℕ)
    (hs : Fintype.card (W.TopAt j) ≤ M) (hu : Fintype.card (W.FanAt j) ≤ M)
    (hq : Fintype.card (W.SquareAt j) ≤ M) (hv : Fintype.card (W.SixAt j) ≤ M)
    (σ : T.Pos v → SymmetricAlphabet n) (hi : Function.Injective (T.row σ))
    (hp : BernoulliCandidates.Present T.row w σ) :
    (Coincidence.rankOn (fun p => (σ p).1) (Finset.univ.filter (fun p => j < W.position p)) : ℝ) ≤
      ((3-β)-7*(2-α)) * Fintype.card (W.TopAt j) + (2-α) * Fintype.card (W.FanAt j) +
        (2-δ) * Fintype.card (W.SquareAt j) + (3-δ) * Fintype.card (W.SixAt j) := by
  rw [← W.rank_embed j σ]
  apply h.rank_bound (v := Fintype.card (W.SixAt j)) (W.atLevel j) hs hu hq hv
  · intro a b hab
    simp only [W.row_embed] at hab
    exact W.embedTrial_injective j (hi hab)
  · intro r
    rw [W.row_embed]
    exact hp _

theorem weighted_rank_bound_local {M n K : ℕ} {α β δ : ℝ} {w : Entry (SymmetricAlphabet n) → Bool}
    (h : GoodUpTo M α β δ w)
    (hs : ∀ j, Fintype.card (W.TopAt j) ≤ M) (hu : ∀ j, Fintype.card (W.FanAt j) ≤ M)
    (hq : ∀ j, Fintype.card (W.SquareAt j) ≤ M) (hv : ∀ j, Fintype.card (W.SixAt j) ≤ M)
    (σ : T.Pos v → SymmetricAlphabet n) (hi : Function.Injective (T.row σ))
    (hp : BernoulliCandidates.Present T.row w σ)
    (htK : ∀ a, W.top a ≤ K) (hfK : ∀ b, W.fan b ≤ K)
    (hqK : ∀ e, W.square e ≤ K) (hdK : ∀ e, W.six e ≤ K) :
    ((∑ j ∈ Finset.range K, Coincidence.rankOn (fun p => (σ p).1)
      (Finset.univ.filter (fun p => j < W.position p)) : ℕ) : ℝ) ≤
      ((3-β)-7*(2-α)) * (∑ a, (W.top a : ℝ)) + (2-α) * (∑ b, (W.fan b : ℝ)) +
        (2-δ) * (∑ e, (W.square e : ℝ)) + (3-δ) * (∑ e, (W.six e : ℝ)) := by
  push_cast
  have hh := Finset.sum_le_sum (s := Finset.range K)
    (fun j _ => W.rank_level_bound_local h j (hs j) (hu j) (hq j) (hv j) σ hi hp)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hh
  simpa only [TopAt,FanAt,SquareAt,SixAt,layer_card W.top K htK,layer_card W.fan K hfK,
    layer_card W.square K hqK,layer_card W.six K hdK] using hh

theorem contact_bound_local {M n K : ℕ} {α β δ : ℝ} {w : Entry (SymmetricAlphabet n) → Bool}
    (h : GoodUpTo M α β δ w)
    (hs : ∀ j, Fintype.card (W.TopAt j) ≤ M) (hu : ∀ j, Fintype.card (W.FanAt j) ≤ M)
    (hq : ∀ j, Fintype.card (W.SquareAt j) ≤ M) (hv : ∀ j, Fintype.card (W.SixAt j) ≤ M)
    (σ : T.Pos v → SymmetricAlphabet n) (hi : Function.Injective (T.row σ))
    (hp : BernoulliCandidates.Present T.row w σ)
    (htK : ∀ a, W.top a ≤ K) (hfK : ∀ b, W.fan b ≤ K)
    (hqK : ∀ e, W.square e ≤ K) (hdK : ∀ e, W.six e ≤ K)
    {E : Type*} [Fintype E] [DecidableEq E] (l r : E → T.Pos v)
    (hne : ∀ e, l e ≠ r e) (hc : ∀ e, (σ (l e)).1 = (σ (r e)).1)
    (hcap : ∀ p, (Finset.univ.filter (fun e => l e = p ∨ r e = p)).card ≤ W.position p) :
    (Fintype.card E : ℝ) ≤ ((3-β)-7*(2-α)) * (∑ a, (W.top a : ℝ)) +
      (2-α) * (∑ b, (W.fan b : ℝ)) + (2-δ) * (∑ e, (W.square e : ℝ)) +
      (3-δ) * (∑ e, (W.six e : ℝ)) := by
  have hh := Coincidence.contacts_le_weighted_rank (fun p => (σ p).1) W.position l r hne hc hcap K
    (W.positions_le htK hfK hqK hdK)
  exact (Nat.cast_le.mpr hh).trans (W.weighted_rank_bound_local h hs hu hq hv σ hi hp htK hfK hqK hdK)
end HyperbolicObstruction.IncidenceTemplate.Occurrences.Shape.Weights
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
attribute [local instance] Classical.propDecidable
namespace HyperbolicObstruction
namespace IncidenceTemplate.Occurrences.Shape

/-- Exact source defect constant. It depends on the fixed parameters, not on
alphabet size, the picture or fragment. -/
def defectConstant (α β δ : ℝ) : ℝ := min (β-7*α) (min (α/5) δ)

lemma defectConstant_pos {α β δ : ℝ} (ha : 0 < α) (hb : 7*α < β) (hd : 0 < δ) :
    0 < defectConstant α β δ := by
  exact lt_min (sub_pos.mpr hb) (lt_min (div_pos ha (by norm_num)) hd)

/-- Per-fan normal link data, all indexed sides, and elementary side counts of
an actual fragment. No filling or area inequality is a field of this structure. -/
structure FragmentData {s u q v : ℕ} (T : Shape s u q) (W : T.Weights (v := v)) where
  r : Fin u → ℕ
  slots : Fin u → ℕ
  links : (b : Fin u) → FanLink.FanData (r b) (slots b) s
  weight_eq : ∀ b, (links b).weight = W.fan b
  slots_eq : (∑ b, slots b) = 7 * ∑ a, W.top a
  turns_ge : 3 * (∑ a, W.top a) ≤ ∑ b, (links b).turns
  contacts : ℕ
  left : Fin contacts → T.Pos v
  right : Fin contacts → T.Pos v
  different : ∀ e, left e ≠ right e
  capacity : ∀ p, (Finset.univ.filter (fun e => left e = p ∨ right e = p)).card ≤ W.position p
  rawBoundary : ℕ
  radialBoundary : ℕ
  raw_sides : rawBoundary + 2*contacts = (∑ b, (links b).triangles) +
    (∑ b, (links b).payments) + 4*(∑ e, W.square e) + 6*(∑ e, W.six e)
  radial_sides : (∑ b, (links b).boundary) ≤ radialBoundary

namespace FragmentData
variable {s u q v : ℕ} {T : Shape s u q} {W : T.Weights (v := v)} (F : FragmentData T W)









end FragmentData
end IncidenceTemplate.Occurrences.Shape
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
namespace IncidenceTemplate

namespace ConditionalTest
variable {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
lemma satisfies_mono (t : ConditionalTest) {w : TableModel.Entry (A := A) rowSupport → Bool}
    {η ξ : ℝ} (h : t.Satisfies w η) (hη : η ≤ ξ) : t.Satisfies w ξ := by
  obtain ⟨hne,κ,hb,hl⟩ := h
  exact ⟨hne,κ,fun i => (hb i).trans hη,hl.trans hη⟩
end ConditionalTest


lemma admissible_singleton (e : Field) : Admissible {e} := by
  rcases e with e | ⟨τ,j⟩
  · left
    have hl : ({Sum.inl e} : Finset Field).toLeft = {e} := by ext; simp
    have hr : ({Sum.inl e} : Finset Field).toRight = ∅ := by ext; simp
    refine ⟨hr,?_,?_⟩
    · rw [hl]; simp
    · intro i
      rw [hl]
      have h := Finset.card_le_card (Finset.inter_subset_left : {e} ∩ fan i ⊆ {e})
      exact h.trans (by simp)
  · right
    refine ⟨τ,?_,by simp⟩
    rw [Finset.singleton_subset_iff]
    fin_cases j <;> simp [squareSupport]

/-- The finite named-field part of a conditional test. -/
abbrev ConditionalData := {p : Finset Field × Field // p.2 ∉ p.1 ∧ Admissible (insert p.2 p.1)}
instance : Fintype ConditionalData := Fintype.ofFinite _

abbrev ConditionalData.test (p : ConditionalData) (k : ℕ) : ConditionalTest :=
  ⟨p.val.1,p.val.2,p.property.1,p.property.2,k⟩

abbrev singletonData (e : Field) : ConditionalData :=
  ⟨(∅,e),by simp,by simpa using admissible_singleton e⟩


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
open scoped BigOperators
open Filter Topology
namespace HyperbolicObstruction
namespace IncidenceTemplate

def stageError (m : ℕ) : ℝ := 1 / (m+4:ℝ)
lemma stageError_pos (m : ℕ) : 0 < stageError m := by unfold stageError; positivity
lemma stageError_le_third (m : ℕ) : stageError m ≤ 1/3 := by
  unfold stageError
  apply one_div_le_one_div_of_le (by norm_num)
  nlinarith [Nat.cast_nonneg (α := ℝ) m]

/-- All finitely many requested tests and the actual six-letter array at one
stage. This is selected below, not an assumption about a desired action. -/
structure SamplingStage (m : ℕ) (δ : ℝ) where
  size : ℕ
  large : m ≤ size
  master : TableModel.Entry (A := SymmetricAlphabet size) rowSupport → Bool
  six : (Fin 6 → SymmetricAlphabet size) → Bool
  nonempty : Nonempty (StarModel.Matches rowSupport master)
  six_good : ¬SixTable.BadPairs δ (stageError m) six
  tests : ∀ p : ConditionalData, ∀ k : ℕ, k ≤ m → (p.test k).Satisfies master (stageError m)



end IncidenceTemplate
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
open scoped BigOperators
open Filter Topology
namespace HyperbolicObstruction
namespace IncidenceTemplate

namespace SamplingStage
variable {δ : ℕ → ℝ} (s : ∀ m, SamplingStage m (δ m))
abbrev Alphabet (m : ℕ) := SymmetricAlphabet (s m).size
abbrev Matches (m : ℕ) := StarModel.Matches rowSupport (s m).master
instance (m : ℕ) : Nonempty ((Matches s) m) := (s m).nonempty




end SamplingStage

/-- One admissible positive parameter sequence. Later diagram restrictions may
be imposed by choosing smaller parameters before each finite selection. -/
def samplingParameter (m : ℕ) : ℝ := 1 / (1000*(m+1:ℝ))
lemma samplingParameter_pos (m : ℕ) : 0 < samplingParameter m := by unfold samplingParameter; positivity
lemma samplingParameter_lt_one (m : ℕ) : samplingParameter m < 1 := by
  unfold samplingParameter
  rw [div_lt_one (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℝ) m]
lemma samplingParameter_small (m : ℕ) : (m+1:ℝ)*(98*samplingParameter m) ≤ 1/2 := by
  unfold samplingParameter
  have hp : (m+1:ℝ) ≠ 0 := by positivity
  field_simp
  nlinarith [Nat.cast_nonneg (α := ℝ) m]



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
open scoped BigOperators
open Filter Topology
namespace HyperbolicObstruction
namespace FiniteLaw

lemma bernoulliProduct_sum_expect {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (p : I → ℝ) (q : J → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1)
    (f : (I ⊕ J → Bool) → ℝ) :
    (bernoulliProduct (Sum.elim p q) (fun i => by cases i <;> simp_all)).expect f =
      ((bernoulliProduct p hp).prod (bernoulliProduct q hq)).expect
        (fun z => f (Sum.elim z.1 z.2)) := by
  unfold expect
  rw [← (Equiv.sumArrowEquivProdArrow I J Bool).symm.sum_comp
    (fun w => (bernoulliProduct (Sum.elim p q) _).mass w * f w)]
  apply Finset.sum_congr rfl
  intro z _
  simp only [bernoulliProduct,prod,Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr]
  rfl

end FiniteLaw
namespace IncidenceTemplate
namespace Occurrences

lemma expect_join {n : ℕ} {α β δ : ℝ} (ha : 0 ≤ α) (hb : 7*α ≤ β) (hd : 0 ≤ δ)
    (f : (Entry (SymmetricAlphabet n) → Bool) → ℝ) :
    (FiniteLaw.bernoulliProduct (probability α β δ (SymmetricAlphabet n))
      (probability_mem ha hb hd)).expect f =
    ((TableModel.law rowSupport (actualProbability α β δ (SymmetricAlphabet n))
      (actualProbability_mem ha hb hd)).prod (SixTable.law (A := SymmetricAlphabet n) δ hd)).expect
        (fun z => f (Sum.elim z.1 z.2)) := by
  convert FiniteLaw.bernoulliProduct_sum_expect
    (fun e : TableModel.Entry (A := SymmetricAlphabet n) rowSupport => actualProbability α β δ (SymmetricAlphabet n) e.1)
    (fun _ : Fin 6 → SymmetricAlphabet n => SixTable.probability (A := SymmetricAlphabet n) δ)
    (fun e => actualProbability_mem ha hb hd e.1) (fun _ => SixTable.probability_mem hd) f using 1
  · congr 2
    funext e
    cases e <;> rfl
  · rfl

lemma rank_bad_join_bound (M : ℕ) {n : ℕ} {α β δ : ℝ}
    (ha : 0 ≤ α) (hb : 7*α ≤ β) (hd : 0 ≤ δ) :
    ((TableModel.law rowSupport (actualProbability α β δ (SymmetricAlphabet n))
      (actualProbability_mem ha hb hd)).prod (SixTable.law (A := SymmetricAlphabet n) δ hd)).prob
        (fun z => ¬GoodUpTo M α β δ (Sum.elim z.1 z.2)) ≤
      rankRate M α β δ (Fintype.card (SymmetricAlphabet n)) := by
  have hh := rank_bad_bound M (n := n) ha hb hd
  unfold FiniteLaw.prob at *
  rw [expect_join ha hb hd] at hh
  exact hh

/-- Simultaneous selection with the genuine bounded-rank event, not independent
new copies of the arrays used for sampling. -/
theorem exists_tables_of_estimate {J : Type*} [Fintype J]
    (T : J → ConditionalTest) (M n : ℕ) {α β δ ε τ : ℝ}
    (ha : 0 ≤ α) (hb : 7*α ≤ β) (hd : 0 ≤ δ)
    (hsmall : ∀ j, ((T j).k+1:ℝ)*(β+90*δ) ≤ 1/2)
    (hN : ∀ j, (T j).threshold ≤ Fintype.card (SymmetricAlphabet n))
    (hε0 : 0 < ε) (hε1 : ε < 1) (hτ0 : 0 < τ) (hτ2 : τ ≤ 2)
    (hest : (∑ j, (T j).rate (Fintype.card (SymmetricAlphabet n))) +
      ε*(60*(Fintype.card (SymmetricAlphabet n):ℝ)^2*
        Real.exp (-τ^2*(Fintype.card (SymmetricAlphabet n):ℝ)^(1-δ)/4) +
        rankRate M α β δ (Fintype.card (SymmetricAlphabet n))) < ε) :
    ∃ (w : TableModel.Entry (A := SymmetricAlphabet n) rowSupport → Bool)
      (d : (Fin 6 → SymmetricAlphabet n) → Bool),
      ¬SixTable.BadPairs δ τ d ∧ GoodUpTo M α β δ (Sum.elim w d) ∧
      ∀ j, (T j).Satisfies w
        (ε/(1-ε) + (1-((Fintype.card (SymmetricAlphabet n)).descFactorial ((T j).k+1):ℝ)/
          (Fintype.card (SymmetricAlphabet n):ℝ)^((T j).k+1))) := by
  classical
  let A := SymmetricAlphabet n
  let μ : FiniteLaw (TableModel.Entry (A := A) rowSupport → Bool) :=
    TableModel.law rowSupport (actualProbability α β δ A) (actualProbability_mem ha hb hd)
  let ν := SixTable.law (A := A) δ hd
  let E (j : J) (w : TableModel.Entry (A := A) rowSupport → Bool) :=
    (T j).error α β δ ha hb hd (hN j) w
  have hx (j : J) : (μ.prod ν).expect (fun z => E j z.1) ≤ (T j).rate (Fintype.card A) := by
    rw [FiniteLaw.expect_prod_fst]
    exact ConditionalTest.expectedError _ ha hb hd (hsmall j) (hN j)
  let B (z : (TableModel.Entry (A := A) rowSupport → Bool) × ((Fin 6 → A) → Bool)) :=
    SixTable.BadPairs δ τ z.2 ∨ ¬GoodUpTo M α β δ (Sum.elim z.1 z.2)
  have hb' : (μ.prod ν).prob B ≤
      60*(Fintype.card A:ℝ)^2*Real.exp (-τ^2*(Fintype.card A:ℝ)^(1-δ)/4) +
        rankRate M α β δ (Fintype.card A) := by
    apply (FiniteLaw.prob_or_le (μ.prod ν) _ _).trans
    apply add_le_add _ (rank_bad_join_bound M ha hb hd)
    unfold FiniteLaw.prob
    rw [FiniteLaw.expect_prod_snd μ ν (fun d => if SixTable.BadPairs δ τ d then 1 else 0)]
    exact SixTable.badPairs_bound hd hτ0 hτ2
  have hh : (∑ j, (μ.prod ν).expect (fun z => E j z.1)) + ε*(μ.prod ν).prob B < ε :=
    lt_of_le_of_lt (add_le_add (Finset.sum_le_sum fun j _ => hx j)
      (mul_le_mul_of_nonneg_left hb' hε0.le)) hest
  obtain ⟨⟨w,d⟩,hw,hE⟩ := FiniteLaw.exists_good_simultaneously (μ.prod ν) (fun j z => E j z.1)
    (fun j z => ConditionalTest.error_nonneg _ _ _ _ _ _ _ _ _) B hε0 hh
  refine ⟨w,d,fun h => hw (Or.inl h),not_not.mp (fun h => hw (Or.inr h)),?_⟩
  exact fun j => (T j).satisfies_of_error ha hb hd (hN j) w hε1 (hE j).le

end Occurrences
end IncidenceTemplate
end HyperbolicObstruction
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
namespace IncidenceTemplate
namespace Occurrences

theorem eventually_exists_tables {J : Type*} [Fintype J]
    (T : J → ConditionalTest) (M : ℕ) {α β δ ε τ : ℝ}
    (ha : 0 ≤ α) (hb : 7*α ≤ β) (hd : 0 ≤ δ) (hd1 : δ < 1)
    (hsmall : ∀ j, ((T j).k+1:ℝ)*(β+90*δ) ≤ 1/2)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hτ0 : 0 < τ) (hτ2 : τ ≤ 2) :
    ∀ᶠ n in atTop, ∃ (w : TableModel.Entry (A := SymmetricAlphabet n) rowSupport → Bool)
      (d : (Fin 6 → SymmetricAlphabet n) → Bool),
      ¬SixTable.BadPairs δ τ d ∧ GoodUpTo M α β δ (Sum.elim w d) ∧
      ∀ j, (T j).Satisfies w
        (ε/(1-ε) + (1-((Fintype.card (SymmetricAlphabet n)).descFactorial ((T j).k+1):ℝ)/
          (Fintype.card (SymmetricAlphabet n):ℝ)^((T j).k+1))) := by
  have hs : Tendsto (fun N => ∑ j, (T j).rate N) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun j _ => (T j).rate_tendsto)
  have hr := (rankRate_tendsto M α β δ).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hd' := ((SixTable.badPairs_rate_tendsto hd1 hτ0).add hr).const_mul ε
  have hh : Tendsto (fun N : ℕ => (∑ j, (T j).rate N) +
      ε*(60*(N:ℝ)^2*Real.exp (-τ^2*(N:ℝ)^(1-δ)/4) + rankRate M α β δ N)) atTop (𝓝 0) := by
    simpa only [zero_add,mul_zero,Function.comp_def] using hs.add hd'
  have he := (hh.comp alphabet_size_tendsto).eventually (gt_mem_nhds hε0)
  let K : ℕ := Finset.univ.sup (fun j => (T j).threshold)
  have hK := alphabet_size_tendsto.eventually (eventually_ge_atTop K)
  filter_upwards [he,hK] with n hn hN
  exact exists_tables_of_estimate T M n ha hb hd hsmall
    (fun j => (Finset.le_sup (f := fun j => (T j).threshold) (Finset.mem_univ j)).trans hN)
    hε0 hε1 hτ0 hτ2 hn

/-- Arbitrary finite conditional sampling data and the literal bounded-rank
producer are simultaneous on arbitrarily large original signed alphabets. -/
theorem eventually_exists_tables_precision {J : Type*} [Fintype J]
    (T : J → ConditionalTest) (M : ℕ) {α β δ ξ τ : ℝ}
    (ha : 0 ≤ α) (hb : 7*α ≤ β) (hd : 0 ≤ δ) (hd1 : δ < 1)
    (hsmall : ∀ j, ((T j).k+1:ℝ)*(β+90*δ) ≤ 1/2)
    (hξ : 0 < ξ) (hτ0 : 0 < τ) (hτ2 : τ ≤ 2) :
    ∀ᶠ n in atTop, ∃ (w : TableModel.Entry (A := SymmetricAlphabet n) rowSupport → Bool)
      (d : (Fin 6 → SymmetricAlphabet n) → Bool),
      ¬SixTable.BadPairs δ τ d ∧ GoodUpTo M α β δ (Sum.elim w d) ∧
      ∀ j, (T j).Satisfies w ξ := by
  let ε : ℝ := min (ξ/4) (1/4)
  have he0 : 0 < ε := lt_min (by positivity) (by norm_num)
  have he4 : ε ≤ 1/4 := min_le_right _ _
  have he1 : ε < 1 := lt_of_le_of_lt he4 (by norm_num)
  have hq : ε/(1-ε) ≤ ξ/2 := by
    have hε : ε ≤ ξ/4 := min_le_left _ _
    have hh : ε/(1-ε) ≤ 2*ε := by
      rw [div_le_iff₀ (by linarith : 0 < 1-ε)]
      nlinarith
    exact hh.trans (by linarith)
  have hd' : ∀ᶠ n in atTop, ∀ j : J,
      1 - ((Fintype.card (SymmetricAlphabet n)).descFactorial ((T j).k+1):ℝ)/
        (Fintype.card (SymmetricAlphabet n):ℝ)^((T j).k+1) < ξ/2 := by
    rw [Filter.eventually_all]
    intro j
    exact ((FiniteLaw.distinct_error_tendsto ((T j).k+1)).comp alphabet_size_tendsto).eventually
      (gt_mem_nhds (by positivity))
  filter_upwards [eventually_exists_tables T M ha hb hd hd1 hsmall he0 he1 hτ0 hτ2,hd'] with n hn hdn
  obtain ⟨w,d,hw,hR,ht⟩ := hn
  refine ⟨w,d,hw,hR,fun j => (T j).satisfies_mono (ht j) ?_⟩
  linarith [hdn j]

end Occurrences

/-- A genuine stage with a bounded-rank certificate for the same arrays. The
size cutoff is arbitrary and fixed before the alphabet is selected. -/
structure RankSamplingStage (m M : ℕ) (φ : ℝ) extends SamplingStage m φ where
  rank_good : Occurrences.GoodUpTo M φ (8*φ) φ (Sum.elim master six)

lemma exists_rankSamplingStage (m M : ℕ) {φ : ℝ} (hφ : 0 < φ) (hφ1 : φ < 1)
    (hsmall : (m+1:ℝ)*(98*φ) ≤ 1/2) : Nonempty (RankSamplingStage m M φ) := by
  let T (j : ConditionalData × Fin (m+1)) := j.1.test j.2.val
  have hest : ∀ j, ((T j).k+1:ℝ)*(8*φ+90*φ) ≤ 1/2 := by
    intro j
    have hk : ((T j).k+1:ℝ) ≤ m+1 := by
      dsimp [T,ConditionalData.test]
      exact_mod_cast Nat.succ_le_succ (Nat.le_of_lt_succ j.2.isLt)
    have hh := mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ 98*φ)
    nlinarith
  have hh := Occurrences.eventually_exists_tables_precision T M hφ.le (by linarith : 7*φ ≤ 8*φ)
    hφ.le hφ1 hest (stageError_pos m) (stageError_pos m)
    ((stageError_le_third m).trans (by norm_num : (1:ℝ)/3 ≤ 2))
  obtain ⟨n,hn,hw⟩ := (hh.and (eventually_ge_atTop m)).exists
  obtain ⟨w,d,hd,hR,ht⟩ := hn
  have ht' (p : ConditionalData) (k : ℕ) (hk : k ≤ m) :
      (p.test k).Satisfies w (stageError m) := ht (p,⟨k,Nat.lt_succ_of_le hk⟩)
  have he : Nonempty Field := Fintype.card_pos_iff.mp (by rw [card_fields]; decide)
  let e : Field := Classical.choice he
  have hne := (ht' (singletonData e) 0 (Nat.zero_le _)).choose
  exact ⟨⟨⟨n,hw,w,d,hne,hd,ht'⟩,hR⟩⟩

/-- Diagonalizing in the desired diagram size imposes no additional sampling
hypothesis, and does not change the defining presentation. -/
def actualRankSamplingStage (M : ℕ → ℕ) (m : ℕ) : RankSamplingStage m (M m) (samplingParameter m) :=
  Classical.choice (exists_rankSamplingStage m (M m) (samplingParameter_pos m)
    (samplingParameter_lt_one m) (samplingParameter_small m))

def rankSelectedStage (M : ℕ → ℕ) (m : ℕ) : SamplingStage m (samplingParameter m) :=
  (actualRankSamplingStage M m).toSamplingStage

lemma rankSelectedStage_good (M : ℕ → ℕ) (m : ℕ) :
    Occurrences.GoodUpTo (M m) (samplingParameter m) (8*samplingParameter m) (samplingParameter m)
      (Sum.elim (rankSelectedStage M m).master (rankSelectedStage M m).six) :=
  (actualRankSamplingStage M m).rank_good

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

namespace HyperbolicObstruction.WordPictures.WordPicture
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {C E V : Type*} {R : Set (Word E)} {w : Word E}
  {B : PolygonTarget.Boundary C (E × Bool) V} {P : WordPicture R w}
namespace Indexing
variable (I : Indexing B P) {l r : List P.Dart} {a b : P.Dart}
  (he : P.outside = l++a::b::r) (hc : P.label a = invLetter (P.label b))

lemma fold_outside (x : (P.foldAt he hc).Dart) :
    x.val ∈ P.outside ↔ x ∈ (P.foldAt he hc).outside := by
  change {x : P.Dart // OffPair a b x} at x
  change x.val ∈ P.outside ↔ x ∈ (l++r).attachWith (OffPair a b) _
  rw [List.mem_attachWith,he]
  simp only [List.mem_append,List.mem_cons,x.property.1,x.property.2,false_or]

def foldAt : Indexing B (P.foldAt he hc) where
  index x := I.index x.val
  outside x := (I.outside x.val).trans (fold_outside he hc x)
  commute x := by
    by_cases hxo : x.val ∈ P.outside
    · have hxo' := (fold_outside he hc x).mp hxo
      have hfo := (P.foldAt he hc).boundary.invariant hxo'
      have hh := (fold_outside he hc _).mpr hfo
      rw [(I.outside _).mpr hh,(I.outside _).mpr hxo]
      rfl
    · have hb : IsBoundary P.pairing.face (l++a::b::r) := he ▸ P.boundary
      have hab : a ≠ b := by
        have hn := (List.nodup_append.mp hb.nodup).2.1
        exact fun h => (List.nodup_cons.mp hn).1 (by simp [h])
      have hh := P.pairing.boundaryFold_other_face hab hb.middle_next x (by
        intro hh
        exact hxo (P.boundary.mem_of_sameCycle (by rw [he]; simp) hh))
      change I.index ((P.pairing.boundaryFold hab hb.middle_next).face x).val = _
      rw [hh]
      exact I.commute x.val
  injective hxy s hx hy := by
    have hb : IsBoundary P.pairing.face (l++a::b::r) := he ▸ P.boundary
    have hab : a ≠ b := by
      have hn := (List.nodup_append.mp hb.nodup).2.1
      exact fun h => (List.nodup_cons.mp hn).1 (by simp [h])
    apply Subtype.ext
    apply I.injective _ s hx hy
    exact (P.pairing.boundaryFold_face_orbits hab hb.middle_next _ _).mp hxy
  label x s hx := I.label x.val s hx

variable {A : Type*} [AddCommGroup A]
lemma fold_chain (weight : C → A) : (I.foldAt he hc).chain weight = I.chain weight := by
  have ha : I.index a = none := (I.outside a).mpr (by rw [he]; simp)
  have hb : I.index b = none := (I.outside b).mpr (by rw [he]; simp)
  change (∑ x : {x : P.Dart // OffPair a b x}, cornerWeight weight (I.index x.val)) = _
  erw [HyperbolicObstruction.sum_subtype_eq_ite (OffPair a b)
    (fun x : P.Dart => cornerWeight weight (I.index x))]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hxa : x = a
  · subst x; simp [OffPair,ha,cornerWeight]
  by_cases hxb : x = b
  · subst x; simp [OffPair,hb,cornerWeight]
  simp [OffPair,hxa,hxb]

end Indexing
end HyperbolicObstruction.WordPictures.WordPicture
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
variable {C E V A : Type*} [AddCommGroup A]
  {R : Set (Word E)} {w : Word E}
  {B : PolygonTarget.Boundary C (E × Bool) V} {P : WordPicture R w}
namespace Indexing
variable (I : Indexing B P) (weight : C → A)

lemma of_eq {v : Word E} (hw : w = v) :
    ∃ Q : WordPicture R v, ∃ J : Indexing B Q, J.chain weight = I.chain weight := by
  subst v
  exact ⟨P,I,rfl⟩

lemma of_step {v : Word E} (h : FreeGroup.Red.Step w v) :
    ∃ Q : WordPicture R v, ∃ J : Indexing B Q, J.chain weight = I.chain weight := by
  cases h with
  | @not l r x b =>
    obtain ⟨ls,rs,he,hl,hrs⟩ := List.map_eq_append_iff.mp P.word
    obtain ⟨a,rs',hr,ha,hrs'⟩ := List.map_eq_cons_iff.mp hrs
    obtain ⟨b',rs'',hr',hb,hrs''⟩ := List.map_eq_cons_iff.mp hrs'
    have hout : P.outside = ls++a::b'::rs'' := by rw [he,hr,hr']
    have hc : P.label a = invLetter (P.label b') := by rw [ha,hb]; simp [invLetter]
    have hw : (ls++rs'').map P.label = l++r := by rw [List.map_append,hl,hrs'']
    obtain ⟨Q,J,hJ⟩ := (I.foldAt hout hc).of_eq weight hw
    exact ⟨Q,J,hJ.trans (I.fold_chain hout hc weight)⟩

lemma of_red {v : Word E} (h : FreeGroup.Red w v) :
    ∃ Q : WordPicture R v, ∃ J : Indexing B Q, J.chain weight = I.chain weight := by
  induction h with
  | refl => exact ⟨P,I,rfl⟩
  | tail h h' ih =>
    obtain ⟨Q,J,hJ⟩ := ih
    obtain ⟨S,K,hK⟩ := J.of_step weight h'
    exact ⟨S,K,hK.trans hJ⟩

end Indexing
end HyperbolicObstruction.WordPictures.WordPicture
end

end OAI

end
end

section

@[expose] public section


namespace OAI

/-! Disk-chain uniqueness follows from actual genus-zero sphere vanishing.
All operations retain the originally chosen precise interior cell identities. -/
noncomputable section

namespace HyperbolicObstruction.WordPictures.WordPicture.Indexing
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {C E V A : Type*} [AddCommGroup A]
  {R : Set (Word E)} {B : PolygonTarget.Boundary C (E × Bool) V}
  (hrev : B.rev = invLetter) (weight : C → A)
  (H : ∀ (S : WordPicture R []) (K : Indexing B S), K.chain weight = 0)

include hrev H in
lemma chain_unique {w : Word E} (P Q : WordPicture R w)
    (I : Indexing B P) (J : Indexing B Q) : I.chain weight = J.chain weight := by
  classical
  by_cases hw : w = []
  · subst w
    rw [H P I,H Q J]
  have hp : P.outside ≠ [] := by
    intro hp; apply hw; rw [← P.word,hp]; rfl
  have hq : Q.mirror.outside ≠ [] := by
    intro hq
    have hq' : Q.outside = [] := List.reverse_eq_nil_iff.mp hq
    apply hw; rw [← Q.word,hq']; rfl
  let K := I.appendNonempty (J.mirror hrev) hp hq
  have hred : FreeGroup.Red (w ++ FreeGroup.invRev w) [] := by
    have he : FreeGroup.reduce (w ++ FreeGroup.invRev w) = [] := by
      rw [← FreeGroup.toWord_mk,← FreeGroup.mul_mk,← FreeGroup.inv_mk,mul_inv_cancel,FreeGroup.toWord_one]
    simpa only [he] using (FreeGroup.reduce.red (L := w ++ FreeGroup.invRev w))
  obtain ⟨S,L,hL⟩ := K.of_red weight hred
  have hz := H S L
  rw [hL] at hz
  change (I.appendNonempty (J.mirror hrev) hp hq).chain weight = 0 at hz
  rw [append_chain,mirror_chain] at hz
  exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using hz)

include hrev H in
lemma chain_free_eq {u v : Word E} (P : WordPicture R u) (Q : WordPicture R v)
    (I : Indexing B P) (J : Indexing B Q) (he : FreeGroup.mk u = FreeGroup.mk v) :
    I.chain weight = J.chain weight := by
  obtain ⟨w,hu,hv⟩ := FreeGroup.Red.exact.mp he
  obtain ⟨P',I',hI⟩ := I.of_red weight hu
  obtain ⟨Q',J',hJ⟩ := J.of_red weight hv
  exact hI.symm.trans ((chain_unique hrev weight H P' Q' I' J').trans hJ)

end HyperbolicObstruction.WordPictures.WordPicture.Indexing
end

end OAI

end
end

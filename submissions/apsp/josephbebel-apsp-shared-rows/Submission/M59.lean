module

public import Submission.M12
public import Submission.M19
public import Submission.M25
public import Submission.M26
public import Submission.M60
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/SiteRestrictionBridge.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/StretchClassPrice.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/PlacementPullback.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/Prices.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/MarkedPower.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/MarkedRelocation.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/SiteTensor/Select.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/SpectralPlacementPrices/ShortenPrice.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/ShiftedCrossing/ShortenTensor.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/ShiftedCrossing/ShortenWires.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/ShiftedCrossing/ShortenFinite.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/SiteTensor/NodeChild.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/SiteTensor/WireRoot.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

section

@[expose] public section


/-!
# Restriction at the common site and the two private site families

A tensor with a distinguished site and two private site families is a tensor on
their disjoint union. This identifies the two matrix descriptions of tensor restriction.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open scoped BigOperators Classical
open MatrixMultiplication.Foundation

section

universe u v

/-- The common site, followed by the two families of private sites. -/
abbrev BookSite (B C : Type*) := Unit ⊕ (B ⊕ C)

/-- The basis at each site, with no grouping of private sites. -/
def bookLeg {B C : Type*} (U : Type u) (X : B → Type u) (Y : C → Type u) :
    BookSite B C → Type u
  | .inl _ => U
  | .inr (.inl b) => X b
  | .inr (.inr c) => Y c

instance {B C : Type*} {U : Type u} {X : B → Type u} {Y : C → Type u}
    [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)] :
    ∀ i, Fintype (bookLeg U X Y i)
  | .inl _ => inferInstanceAs (Fintype U)
  | .inr (.inl b) => inferInstanceAs (Fintype (X b))
  | .inr (.inr c) => inferInstanceAs (Fintype (Y c))

variable {K B C : Type*}
variable {U : Type u} {X : B → Type u} {Y : C → Type u}
variable {U' : Type v} {X' : B → Type v} {Y' : C → Type v}



variable [CommSemiring K] [Fintype B] [Fintype C]
  [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]

local instance (priority := 4000) {A : Type*} : DecidableEq A := Classical.decEq A



end

end

end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

@[expose] public section


/-! # Coordinate evaluation of a spectral price on nonzero tensor classes -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open MatrixMultiplication.Foundation
open scoped Classical BigOperators NNReal

section
open SiteTensor

namespace SiteTensor

universe v
variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]

/-- Extend a price from the nonzero tensor classes by zero. -/
def classPrice (g : NonzeroProduct.{v} I K →+ ℝ) (x : TensorClass.{v} I K) : ℝ :=
  if h : x = 0 then 0 else g (Additive.ofMul (⟨x, h⟩ : nonzeroClasses I K))

@[simp] theorem classPrice_eq (g : NonzeroProduct.{v} I K →+ ℝ) (x : NonzeroProduct.{v} I K) :
    classPrice g (classOfProduct x) = g x := by
  have h : classOfProduct x ≠ 0 := x.toMul.property
  simp only [classPrice, h, ↓reduceDIte]
  rfl

@[simp] theorem classPrice_zero (x : TensorClass.{v} I K) :
    classPrice 0 x = 0 := by
  simp [classPrice]

theorem classPrice_scaled_log (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → _))
    (c : ℝ) (x : TensorClass.{v} I K) :
    classPrice (c • logPoint φ) x = c * Real.logb 2 (φ.val x : ℝ) := by
  by_cases hx : x = 0
  · simp [classPrice, hx, φ.property.1]
  · simp only [classPrice, hx, ↓reduceDIte]
    rfl

end SiteTensor

namespace SitePriceEval

variable {K : Type*} [Field K] {B C O : Type} [Fintype B] [Fintype C] [Fintype O]
variable (g : NonzeroProduct.{0} (BookSite B C ⊕ O) K →+ ℝ)
variable (hg : IsSpectralPrice unit_le_nonzeroClass g)








end SitePriceEval
end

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


/-! # Pulling a price back to the indices of a placement

A placement can list the same metric point many times. Factor it through the
finite set of occupied points. On that set the injective placement supplies
a normalized spectral point; grouping along the surjection pulls this point
back to the original tensor semiring.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace SpectralPlacementPrices

open SiteTensor

variable {I : Type} [Fintype I] [Nonempty I] {X K : Type*} [MetricSpace X] [Field K]

/-- All tensors placed according to a fixed list are priced by a single
spectral price on the original finite set of indices. The list may have
repetitions, and a constant list yields the zero price. -/
theorem exists_spectralPrice_of_placement (P : SpectralPlacementPrices K X) (σ : I → X) :
    ∃ g : NonzeroProduct.{0} I K →+ ℝ, IsSpectralPrice unit_le_nonzeroClass g ∧
      ∀ T : Raw.{0} I K, P.price T σ = classPrice g (ofRaw T) := by
  classical
  let A := Set.range σ
  let : Fintype A := Fintype.ofFinite A
  let J := Fin (Fintype.card A)
  let e : A ≃ J := Fintype.equivFin A
  let v : J ↪ X := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let q : I → J := e ∘ Set.rangeFactorization σ
  have hq : Function.Surjective q := e.surjective.comp Set.rangeFactorization_surjective
  have hvq : v ∘ q = σ := funext fun i => congrArg Subtype.val (e.symm_apply_apply _)
  let : Nonempty J := ⟨q (Classical.arbitrary I)⟩
  rcases subsingleton_or_nontrivial J with hJ | hJ
  · let i := Classical.arbitrary I
    have hs : σ = fun _ => σ i := by
      rw [← hvq]
      exact funext fun j => congrArg v (Subsingleton.elim (q j) (q i))
    refine ⟨0, Or.inl rfl, fun T => ?_⟩
    exact (congrArg (P.price T) hs).trans <|
      (P.collapsed T (σ i)).trans (classPrice_zero _).symm
  · obtain ⟨φ, hpos, hφ⟩ := P.normalized_group v
    let ψ := groupSpectralPoint q hq φ
    let d := P.price (Raw.diagonal J K (Fin 2)) v
    refine ⟨d • logPoint ψ, Or.inr ⟨ψ, d, hpos, rfl⟩, fun T => ?_⟩
    by_cases hT : T.coeff = 0
    · rw [P.zero_tensor T hT σ, (ofRaw_eq_zero_iff T).mpr hT]
      simp [classPrice]
    rw [← hvq, hφ q T hT, classPrice_scaled_log]
    rfl

end SpectralPlacementPrices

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


/-! # Prices for the exterior-algebra relocation argument

Tensor powers and wire dimensions may change at each depth of the exterior
splitting argument. A fixed finite list of sites supplies one common scaling
factor for the ordinary addition loss throughout the argument.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

section
namespace SiteTensor

variable {I J : Type} [Fintype I] [Fintype J] {K : Type*} [Field K]

/-- Group the copies of each leg of a tensor power into one leg. -/
def Raw.powerTensor (T : Raw.{0} I K) (n : ℕ) : Raw.{0} I K :=
  ⟨fun i ↦ Fin n → T.Leg i, fun _ ↦ inferInstance, groupedPower n T.coeff⟩

omit [Fintype I] in
theorem Raw.powerTensor_ne_zero (T : Raw.{0} I K) (hT : T.coeff ≠ 0) (n : ℕ) :
    (T.powerTensor n).coeff ≠ 0 := by
  obtain ⟨x, hx⟩ : ∃ x, T.coeff x ≠ 0 := Function.ne_iff.mp hT
  intro h
  have hz := congrFun h (fun i _ ↦ x i)
  change (∏ _ : Fin n, T.coeff x) = 0 at hz
  exact (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hx) hz

variable [Nonempty I] [Nonempty J]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ)

/-- Every placement multiplies its log price by the exponent of the tensor power. -/
theorem rawLogPrice_group_powerTensor (T : Raw.{0} I K) (σ : I → J) (n : ℕ) :
    rawLogPrice φ c ((T.powerTensor n).group σ) = n * rawLogPrice φ c (T.group σ) := by
  let v := (normalizedSpectrum.toRingHom φ).toMonoidHom.comp (groupMulHom (K := K) σ)
  have he (S : Raw.{0} I K) : φ.val (ofRaw (S.group σ)) = v (ofRaw S) := rfl
  simp only [rawLogPrice, he, Raw.powerTensor, ofRaw_groupedPower, map_pow, NNReal.coe_pow,
    Real.logb_pow]
  ring

/-- A nonzero ordinary sum of two arrays is priced within one normalization
factor of a nonzero summand. The two arrays share their format. -/
theorem rawLogPrice_add_select (hc : 0 ≤ c) {A : J → Type} [∀ j, Fintype (A j)]
    (U V : (∀ j, A j) → K) (hne : U + V ≠ 0) :
    (U ≠ 0 ∧ rawLogPrice φ c ⟨A, inferInstance, U + V⟩ ≤
      rawLogPrice φ c ⟨A, inferInstance, U⟩ + c) ∨
    (V ≠ 0 ∧ rawLogPrice φ c ⟨A, inferInstance, U + V⟩ ≤
      rawLogPrice φ c ⟨A, inferInstance, V⟩ + c) := by
  classical
  let T : Fin 2 → (∀ j, A j) → K := ![U,V]
  have hsum : ∑ i, T i = U + V := by simp [T, Fin.sum_univ_two]
  obtain ⟨i, hi, hp⟩ := ordinary_sum_logb_le φ T (hsum ▸ hne) hc
  rw [hsum] at hp
  fin_cases i
  · left
    exact ⟨hi, by simpa [rawLogPrice, coeffValue, ofCoeffs, T,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using hp⟩
  · right
    exact ⟨hi, by simpa [rawLogPrice, coeffValue, ofCoeffs, T,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using hp⟩

end SiteTensor

namespace SpectralPlacementPrices
open SiteTensor

variable {K X : Type*} [Field K] [MetricSpace X] (P : SpectralPlacementPrices K X)

/-- For a finite list of sites, either every grouped price vanishes or one
positively scaled normalized spectral point gives all grouped prices, even
when the original list has repetitions. -/
theorem zero_or_common_group_price {J : Type} [Fintype J] [Nonempty J] (p : J → X) :
    (∀ {I : Type} [Fintype I] (T : Raw.{0} I K) (σ : I → J), P.price T (p ∘ σ) = 0) ∨
    ∃ (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ),
      0 < c ∧ ∀ {I : Type} [Fintype I] (T : Raw.{0} I K) (σ : I → J),
        P.price T (p ∘ σ) = rawLogPrice φ c (T.group σ) := by
  obtain ⟨g, hg, hprice⟩ := P.exists_spectralPrice_of_placement p
  rcases hg with rfl | ⟨φ, c, hc, rfl⟩
  · left
    intro I _ T σ
    simp only [P.group, hprice, classPrice_zero]
  · refine Or.inr ⟨φ, c, hc, ?_⟩
    intro I _ T σ
    rw [P.group, hprice, classPrice_scaled_log]
    rfl


end SpectralPlacementPrices
end

end

end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

@[expose] public section


/-! # A finite marked basis for tensor powers

Writing the powered marked leg as a single finite type supplies precisely
the basis labels used by the exterior operators.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace SiteTensor.Relocation

variable {I J Q : Type} {A : I → Type} [Fintype I] [Fintype J] [Fintype Q]
variable [∀ i, Fintype (A i)] {K : Type*} [Field K]

/-- Coefficients of a tensor power in background and marked coordinates. -/
def powerCoeff (n : ℕ) (T : (∀ i, A i) → Q → K) (x : ∀ i, Fin n → A i) (q : Fin n → Q) : K :=
  ∏ k, T (fun i => x i k) (q k)

/-- Enumerate the powered marked basis. -/
def powerMarkEquiv (Q : Type) [Fintype Q] (n : ℕ) : Fin ((Fintype.card Q)^n) ≃ (Fin n → Q) :=
  (Fintype.equivFinOfCardEq (by simp)).symm

/-- Coefficients of the marked power with its marked basis enumerated. -/
def finPowerCoeff (n : ℕ) (T : (∀ i, A i) → Q → K) (x : ∀ i, Fin n → A i)
    (q : Fin ((Fintype.card Q)^n)) : K :=
  powerCoeff n T x (powerMarkEquiv Q n q)

variable (n : ℕ) (T : (∀ i, A i) → Q → K)

/-- The marked power with any equivalent marking basis has the tensor power's class. -/
theorem marked_power_equivalent {D : Type} [Fintype D] (e : D ≃ (Fin n → Q)) :
    (marked (fun i => Fin n → A i) D (fun x q => powerCoeff n T x (e q))).Equivalent
      ((marked A Q T).powerTensor n) := by
  let f (i : I ⊕ Unit) :
      (marked (fun i => Fin n → A i) D (fun x q => powerCoeff n T x (e q))).Leg i ≃
        ((marked A Q T).powerTensor n).Leg i := by
    rcases i with i | ⟨⟩
    · exact Equiv.refl _
    · exact e
  apply Raw.reindex_equivalent f
  intro x
  rfl

variable [Nonempty J] (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ)

private theorem price_power_basis {D : Type} [Fintype D] (e : D ≃ (Fin n → Q)) (σ : I ⊕ Unit → J) :
    rawLogPrice φ c ((marked (fun i => Fin n → A i) D (fun x q => powerCoeff n T x (e q))).group σ) =
      n * rawLogPrice φ c ((marked A Q T).group σ) := by
  have h := congrArg (groupClass (K := K) σ) (ofRaw_eq_iff.mpr (marked_power_equivalent n T e))
  change ofRaw _ = ofRaw _ at h
  rw [← rawLogPrice_group_powerTensor φ c (marked A Q T) σ n]
  exact congrArg (fun S => c * Real.logb 2 (φ.val S : ℝ)) h


/-- Enumerating the powered marked basis preserves the price at every placement. -/
theorem rawLogPrice_marked_finPower (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop))
    (c : ℝ) (n : ℕ) (T : (∀ i, A i) → Q → K) (σ : I ⊕ Unit → J) :
    rawLogPrice φ c ((marked (fun i => Fin n → A i) (Fin ((Fintype.card Q)^n))
      (finPowerCoeff n T)).group σ) = n * rawLogPrice φ c ((marked A Q T).group σ) :=
  price_power_basis n T φ c (powerMarkEquiv Q n) σ

/-- The enumerated marked power of a nonzero tensor is nonzero. -/
theorem marked_finPower_ne_zero (hT : (marked A Q T).coeff ≠ 0) :
    (marked (fun i => Fin n → A i) (Fin ((Fintype.card Q)^n)) (finPowerCoeff n T)).coeff ≠ 0 := by
  have h := ofRaw_eq_iff.mpr (marked_power_equivalent n T (powerMarkEquiv Q n))
  intro hz
  have he := (ofRaw_eq_zero_iff _).mpr hz
  exact (Raw.powerTensor_ne_zero _ hT n) ((ofRaw_eq_zero_iff _).mp (h.symm.trans he))

end SiteTensor.Relocation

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


/-! # Separating a distinguished factor of a placed tensor

Splitting off an arbitrary index preserves the restriction class after grouping
at the occupied sites. This allows the exterior factorizations to apply to an
update of any single index in a placement.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace SiteTensor.Relocation

variable {I J : Type} {K : Type*} [Fintype I] [Fintype J]

/-- Coefficients of the tensor with factor `i` separated from its complement. -/
def markCoeff (T : Raw.{0} I K) (i : I)
    (x : ∀ j : {j // j ≠ i}, T.Leg j.1) (q : T.Leg i) : K :=
  T.coeff (fun j => if h : j = i then h.symm ▸ q else x ⟨j,h⟩)

/-- Placing the separated factor back at its original index restores the tensor. -/
theorem marked_group_equivalent [DecidableEq I] [CommSemiring K] (T : Raw.{0} I K) (i : I) :
    ((marked (fun j : {j // j ≠ i} => T.Leg j.1) (T.Leg i) (markCoeff T i)).group
      (placeMark Subtype.val i)).Equivalent T := by
  classical
  let U := marked (fun j : {j // j ≠ i} => T.Leg j.1) (T.Leg i) (markCoeff T i)
  let p := placeMark (Subtype.val : {j // j ≠ i} → I) i
  let e (j : I) : (U.group p).Leg j ≃ T.Leg j := {
    toFun := fun z => if h : j = i then h.symm ▸ z ⟨.inr (), h.symm⟩
      else z ⟨.inl ⟨j,h⟩, rfl⟩
    invFun := fun x t => match t with
      | ⟨.inl ⟨k,_⟩,h⟩ => cast (congrArg T.Leg (show j = k from h.symm)) x
      | ⟨.inr (),h⟩ => cast (congrArg T.Leg (show j = i from h.symm)) x
    left_inv := by
      intro z
      funext t
      rcases t with ⟨⟨k,hk⟩ | ⟨⟩,h⟩
      · change k = j at h
        subst j
        simp [hk]
        rfl
      · change i = j at h
        subst j
        simp
        rfl
    right_inv := by
      intro x
      by_cases h : j = i
      · subst j
        simp
        rfl
      · simp [h]
        rfl }
  apply Raw.reindex_equivalent (X := U.group p) (Y := T) e
  intro x
  apply congrArg T.coeff
  funext j
  by_cases h : j = i
  · subst j
    simp [e]
    rfl
  · simp [e,h]
    rfl

/-- The two groupings have the same class at any update of the marked index. -/
theorem ofRaw_update_eq_mark [DecidableEq I] [Field K] (T : Raw.{0} I K) (i : I)
    (σ : I → J) (p : J) :
    ofRaw (T.group (Function.update σ i p)) =
      ofRaw ((marked (fun j : {j // j ≠ i} => T.Leg j.1) (T.Leg i) (markCoeff T i)).group
        (placeMark (σ ∘ Subtype.val) p)) := by
  classical
  let U := marked (fun j : {j // j ≠ i} => T.Leg j.1) (T.Leg i) (markCoeff T i)
  let q := placeMark (Subtype.val : {j // j ≠ i} → I) i
  have hp : (Function.update σ i p) ∘ q = placeMark (σ ∘ Subtype.val) p := by
    funext j
    rcases j with ⟨j,h⟩ | ⟨⟩
    · exact Function.update_of_ne h _ _
    · exact Function.update_self ..
  let f := groupClass (K := K) (Function.update σ i p)
  have h : f (ofRaw (U.group q)) = f (ofRaw T) := congrArg f
    (ofRaw_eq_iff.mpr (marked_group_equivalent T i))
  calc
    _ = f (ofRaw (U.group q)) := h.symm
    _ = ofRaw (U.group ((Function.update σ i p) ∘ q)) :=
      ofRaw_eq_iff.mpr (Raw.group_group_equivalent U q (Function.update σ i p))
    _ = _ := congrArg (fun s => ofRaw (U.group s)) hp

/-- Log price at an updated placement, expressed using a separate marked leg. -/
theorem rawLogPrice_update_eq_mark [DecidableEq I] [Nonempty J] [Field K]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ)
    (T : Raw.{0} I K) (i : I) (σ : I → J) (p : J) :
    rawLogPrice φ c (T.group (Function.update σ i p)) =
      rawLogPrice φ c ((marked (fun j : {j // j ≠ i} => T.Leg j.1) (T.Leg i)
        (markCoeff T i)).group (placeMark (σ ∘ Subtype.val) p)) := by
  simp only [rawLogPrice, ofRaw_update_eq_mark T i σ p]

/-- Changing the basis of the marked leg alone preserves mutual restriction. -/
theorem marked_reindex {A : I → Type} [∀ j, Fintype (A j)] {Q D : Type}
    [Fintype Q] [Fintype D] [CommSemiring K] (T : (∀ j, A j) → Q → K) (e : Q ≃ D) :
    (marked A Q T).Equivalent (marked A D (fun x d => T x (e.symm d))) := by
  let f (k : I ⊕ Unit) : (marked A Q T).Leg k ≃ (marked A D (fun x d => T x (e.symm d))).Leg k := by
    rcases k with k | ⟨⟩
    · exact Equiv.refl _
    · exact e
  apply Raw.reindex_equivalent f
  intro x
  exact congrArg (T (fun j => x (.inl j))) (e.symm_apply_apply _).symm

/-- For any placement, enumerate the selected factor with a finite ordinal. -/
theorem ofRaw_group_eq_markFin [DecidableEq I] [Field K] (T : Raw.{0} I K) (i : I)
    {n : ℕ} (e : T.Leg i ≃ Fin n) (σ : I → J) :
    ofRaw (T.group σ) =
      ofRaw ((marked (fun j : {j // j ≠ i} => T.Leg j.1) (Fin n)
        (fun x q => markCoeff T i x (e.symm q))).group (placeMark (σ ∘ Subtype.val) (σ i))) := by
  have h := ofRaw_update_eq_mark T i σ (σ i)
  rw [Function.update_eq_self] at h
  exact h.trans (congrArg (groupClass (K := K) (placeMark (σ ∘ Subtype.val) (σ i)))
    (ofRaw_eq_iff.mpr (marked_reindex (markCoeff T i) e)))

/-- Separating the marked leg preserves nonvanishing. -/
theorem marked_ne_zero [DecidableEq I] [Field K] (T : Raw.{0} I K) (i : I) (hT : T.coeff ≠ 0) :
    (marked (fun j : {j // j ≠ i} => T.Leg j.1) (T.Leg i) (markCoeff T i)).coeff ≠ 0 := by
  let : Nonempty I := ⟨i⟩
  let U := marked (fun j : {j // j ≠ i} => T.Leg j.1) (T.Leg i) (markCoeff T i)
  let q := placeMark (Subtype.val : {j // j ≠ i} → I) i
  apply (U.group_ne_zero_iff q).mp
  intro hz
  exact hT ((ofRaw_eq_zero_iff T).mp ((ofRaw_eq_iff.mpr (marked_group_equivalent T i)).symm.trans
    ((ofRaw_eq_zero_iff _).mpr hz)))

/-- Enumerating a marked factor preserves nonvanishing. -/
theorem marked_fin_ne_zero [DecidableEq I] [Field K] (T : Raw.{0} I K) (i : I) {n : ℕ}
    (e : T.Leg i ≃ Fin n) (hT : T.coeff ≠ 0) :
    (marked (fun j : {j // j ≠ i} => T.Leg j.1) (Fin n)
      (fun x q => markCoeff T i x (e.symm q))).coeff ≠ 0 := by
  intro hz
  exact marked_ne_zero T i hT ((ofRaw_eq_zero_iff _).mp
    ((ofRaw_eq_iff.mpr (marked_reindex (markCoeff T i) e)).trans ((ofRaw_eq_zero_iff _).mpr hz)))

/-- One enumerated marked power gives the powered prices for all placements of
the selected leg, while the background placement stays fixed. -/
theorem exists_finPower_update [DecidableEq I] [Nonempty J] [Field K]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ)
    (T : Raw.{0} I K) (hT : T.coeff ≠ 0) (i : I) (x : I → J) (n : ℕ) :
    ∃ S : (∀ j : {j // j ≠ i}, Fin n → T.Leg j.1) → Fin ((Fintype.card (T.Leg i))^n) → K,
      (marked _ _ S).coeff ≠ 0 ∧ ∀ p : J,
        rawLogPrice φ c ((marked _ _ S).group (placeMark (x ∘ Subtype.val) p)) =
          n * rawLogPrice φ c (T.group (Function.update x i p)) := by
  refine ⟨finPowerCoeff n (markCoeff T i), marked_finPower_ne_zero n _ (marked_ne_zero T i hT), ?_⟩
  intro p
  rw [rawLogPrice_marked_finPower, rawLogPrice_update_eq_mark φ c T i x p]

end SiteTensor.Relocation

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


/-! # Following a nonzero child of an exterior split

At a chosen placement, ordinary addition selects a nonzero child within one
scale factor of the parent tensored with the exterior-level wire.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace SiteTensor.Relocation

open Exterior

variable {I J : Type} {K : Type*} {A : I → Type} [Fintype I] [Fintype J]
  [Nonempty J] [∀ i, Fintype (A i)] [Field K] {Q b : ℕ}

/-- A winning child is nonzero before grouping, so it may be used at any
subsequent placement in the splitting recursion. -/
theorem select_split (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop))
    {scale : ℝ} (hscale : 0 ≤ scale) (T : (∀ i, A i) → Fin Q → K)
    (hT : (marked A (Fin Q) T).coeff ≠ 0) [Nonempty (Level Q (b + 1))]
    (σ : I → J) (c a d : J) :
    let parent := (marked A (Fin Q) T).group (placeMark σ c)
    let W := wire K (Level Q (b + 1)) a d
    let upper := split A (Fin Q) (Level Q (b + 1)) (plusCoeff T (create K) (contract K))
    let lower := split A (Fin Q) (Level Q (b + 1)) (minusCoeff T (contract K) (create K))
    (upper.coeff ≠ 0 ∧ rawLogPrice φ scale parent + rawLogPrice φ scale W ≤
      rawLogPrice φ scale (upper.group (placeSplit σ c a d)) + scale) ∨
    (lower.coeff ≠ 0 ∧ rawLogPrice φ scale parent + rawLogPrice φ scale W ≤
      rawLogPrice φ scale (lower.group (placeSplit σ c a d)) + scale) := by
  let H := Level Q (b + 1)
  let f := placeSplit σ c a d
  let V (v : (∀ i, A i) → Fin Q → H → H → K) := (split A (Fin Q) H v).group f
  let P := V (fun x i α β => T x i * if α = β then 1 else 0)
  let U := (marked A (Fin Q) T).group (placeMark σ c)
  let W := wire K H a d
  have hw : W.coeff ≠ 0 := by
    apply (Raw.group_ne_zero_iff ..).mpr
    intro h
    have hz := congrFun h (fun _ => Classical.arbitrary H)
    change (Raw.diagonal (Fin 2) K H).coeff (fun _ => Classical.arbitrary H) = 0 at hz
    simp [Raw.diagonal_coeff_at (0 : Fin 2)] at hz
  have hu : U.coeff ≠ 0 := (Raw.group_ne_zero_iff ..).mpr hT
  have hp : ofRaw P = ofRaw U * ofRaw W := grouped_split_eq_mul T H σ c a d
  have hpn : P.coeff ≠ 0 := by
    apply (ofRaw_eq_zero_iff P).not.mp
    rw [hp]
    exact mul_ne_zero ((ofRaw_eq_zero_iff U).not.mpr hu) ((ofRaw_eq_zero_iff W).not.mpr hw)
  have hpprice : rawLogPrice φ scale P = rawLogPrice φ scale U + rawLogPrice φ scale W := by
    rw [← rawLogPrice_mul φ scale U W hu hw]
    simp only [rawLogPrice, ofRaw_mul, hp]
  let s : (∀ j, P.Leg j) → K := (V (plusCoeff T (create K) (contract K))).coeff
  let t : (∀ j, P.Leg j) → K := (V (minusCoeff T (contract K) (create K))).coeff
  have he : P.coeff = s + t := funext fun _ => (plus_add_minus_eq T _ _ _ _).symm
  have hval : rawLogPrice φ scale ⟨P.Leg, P.finiteLeg, s + t⟩ = rawLogPrice φ scale P := by
    rw [← he]
  rcases rawLogPrice_add_select φ scale hscale s t (he ▸ hpn) with ⟨hs, hb⟩ | ⟨ht, hb⟩
  · rw [hval, hpprice] at hb
    exact Or.inl ⟨(Raw.group_ne_zero_iff ..).mp hs, hb⟩
  · rw [hval, hpprice] at hb
    exact Or.inr ⟨(Raw.group_ne_zero_iff ..).mp ht, hb⟩

end SiteTensor.Relocation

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


/-! # Placement prices used in the two-cut comparison -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace SpectralPlacementPrices

open SiteTensor

variable {I : Type} [Fintype I] [Nonempty I] {E K : Type*} [MetricSpace E] [Field K]
    (P : SpectralPlacementPrices K E)

/-- A single price normalization applies to all formats at a fixed placement.
The constant placement has price zero on all tensors. -/
theorem all_zero_or_normalized_at (p : I → E) :
    (∀ T : Raw.{0} I K, P.price T p = 0) ∨
      ∃ (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop)) (c : ℝ),
        0 < c ∧ ∀ T : Raw.{0} I K, P.price T p = rawLogPrice φ c T := by
  obtain ⟨g, hg, hp⟩ := P.exists_spectralPrice_of_placement p
  rcases hg with rfl | ⟨φ, c, hc, rfl⟩
  · exact Or.inl fun T => (hp T).trans (classPrice_zero _)
  · exact Or.inr ⟨φ, c, hc, fun T => (hp T).trans (classPrice_scaled_log φ c _)⟩

theorem placed_mono (p : I → E) {X Y : Raw.{0} I K} (h : X.Restricts Y) :
    P.price X p ≤ P.price Y p := by
  rcases P.all_zero_or_normalized_at p with hz | ⟨φ, c, hc, hp⟩
  · simp [hz]
  · simpa only [hp] using rawLogPrice_mono φ hc.le h

theorem placed_product (p : I → E) {X Y : Raw.{0} I K} (hx : X.coeff ≠ 0) (hy : Y.coeff ≠ 0) :
    P.price (X.mul Y) p = P.price X p + P.price Y p := by
  rcases P.all_zero_or_normalized_at p with hz | ⟨φ, c, _, hp⟩
  · simp [hz]
  · simp only [hp, rawLogPrice_mul φ c X Y hx hy]

/-- A fixed placement costs at most one constant extra for a sum of two tensors,
independently of all leg dimensions. -/
theorem exists_binary_sum_overhead (p : I → E) : ∃ C : ℝ,
    ∀ {A : I → Type} [∀ i, Fintype (A i)] (T U : (∀ i, A i) → K), T + U ≠ 0 →
      P.price ⟨A, inferInstance, T + U⟩ p ≤
        max (P.price ⟨A, inferInstance, T⟩ p) (P.price ⟨A, inferInstance, U⟩ p) + C := by
  rcases P.all_zero_or_normalized_at p with hz | ⟨φ, c, hc, hp⟩
  · exact ⟨0, fun _ _ _ => by simp [hz]⟩
  refine ⟨c, ?_⟩
  intro A _ T U h
  let H : Fin 2 → (∀ i, A i) → K := ![T,U]
  have hs : ∑ i, H i = T + U := by simp [Fin.sum_univ_two, H]
  obtain ⟨j, _, hj⟩ := ordinary_sum_logb_le φ H (hs ▸ h) hc.le
  rw [hs] at hj
  simp only [hp]
  fin_cases j <;> simp [H] at hj
  · exact hj.trans (add_le_add_left (le_max_left _ _) _)
  · exact hj.trans (add_le_add_left (le_max_right _ _) _)

/-- A two-terminal identity wire of dimension q. -/
theorem placed_diagonal_pair (p : Fin 2 → E) (q : ℕ) :
    P.price (Raw.diagonal (Fin 2) K (Fin q)) p = dist (p 0) (p 1) * Real.logb 2 q := by
  rw [← P.wire p]
  rcases P.all_zero_or_normalized_at p with hz | ⟨φ, c, _, hp⟩
  · simp [hz]
  simp only [hp, rawLogPrice, ofRaw_diagonal_fin_eq_natCast, Nat.cast_ofNat]
  have he (n : ℕ) : φ.val (n : TensorClass.{0} (Fin 2) K) = n :=
    map_natCast (normalizedSpectrum.toRingHom φ) n
  rw [he q, show (2 : TensorClass.{0} (Fin 2) K) = ((2 : ℕ) : TensorClass.{0} (Fin 2) K) from rfl,
      he 2]
  norm_num [Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)]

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


/-! # The four-terminal tensor and its two opposite cuts -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators

namespace ShiftedCrossing

open SiteTensor

local instance (priority := 4000) {α : Type*} : DecidableEq α := Classical.decEq α

abbrev Site := Fin 2 ⊕ Fin 2

/-- Each wire carries its own dimension at both ends. -/
def Leg (dX dY : ℕ) : Site → Type := Sum.elim (fun _ ↦ Fin dX) (fun _ ↦ Fin dY)

instance (dX dY : ℕ) : ∀ i, Fintype (Leg dX dY i)
  | .inl _ => inferInstanceAs (Fintype (Fin dX))
  | .inr _ => inferInstanceAs (Fintype (Fin dY))

variable {K : Type*} [Field K] {dX dY r : ℕ}

def target (K : Type*) [Field K] (dX dY : ℕ) : Raw Site K :=
  ⟨Leg dX dY, inferInstance, fun a =>
    if a (.inl 0) = a (.inl 1) ∧ a (.inr 0) = a (.inr 1) then 1 else 0⟩

/-- On the minus cut the second pair of terminals is exchanged. -/
def partner : Bool → Fin 2 → Fin 2
  | false => id
  | true => Fin.rev

@[simp] theorem partner_partner (b : Bool) (i : Fin 2) : partner b (partner b i) = i := by
  cases b <;> simp [partner]

def cut (b : Bool) : Site → Fin 2 := Sum.elim id (partner b)

def term (b : Bool) (W : Fin 2 → Fin dX → Fin dY → Fin r → K) : Raw Site K :=
  ⟨Leg dX dY, inferInstance, fun a =>
    ∑ k, ∏ j, W j (a (.inl j)) (a (.inr (partner b j))) k⟩

/-- At the two centers, the matrices of the stated factorization are precisely the
two local maps from the diagonal on the shared index. -/
theorem term_group_restricts (b : Bool) (W : Fin 2 → Fin dX → Fin dY → Fin r → K) :
    ((term b W).group (cut b)).Restricts (Raw.diagonal (Fin 2) K (Fin r)) := by
  let M (j : Fin 2) (z : ((term b W).group (cut b)).Leg j) (k : Fin r) :=
    W j (z ⟨.inl j, rfl⟩) (z ⟨.inr (partner b j), partner_partner b j⟩) k
  refine ⟨M, fun x => ?_⟩
  change _ = ∑ a : Fin 2 → Fin r, (∑ k, if a = fun _ => k then (1 : K) else 0) *
    ∏ j, M j (x j) (a j)
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  dsimp only [Raw.group, term]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.prod_congr rfl
  intro j _
  dsimp only [M]
  cases b <;> fin_cases j <;> rfl

/-- Ordinary sum decomposition into two factorizations on their respective cuts. -/
structure Factorization (K : Type*) [Field K] (dX dY rp rm : ℕ) where
  plus : Fin 2 → Fin dX → Fin dY → Fin rp → K
  minus : Fin 2 → Fin dX → Fin dY → Fin rm → K
  identity : ∀ x : ∀ i, Leg dX dY i, (target K dX dY).coeff x =
    (term false plus).coeff x + (term true minus).coeff x

theorem target_ne_zero (hx : 0 < dX) (hy : 0 < dY) : (target K dX dY).coeff ≠ 0 := by
  let a : ∀ j, Leg dX dY j
    | .inl _ => ⟨0,hx⟩
    | .inr _ => ⟨0,hy⟩
  intro h
  have hh := congrFun h a
  change (if _ then (1 : K) else 0) = 0 at hh
  rw [if_pos ⟨rfl, rfl⟩] at hh
  exact one_ne_zero hh

/-- The integral matrix identity yields exactly the two fixed-format tensors over each field. -/
def Factorization.ofInt {rp rm : ℕ}
    (Lp Rp : Fin dX → Fin dY → Fin rp → ℤ) (Lm Rm : Fin dX → Fin dY → Fin rm → ℤ)
    (h : ∀ i j a b, (if i = j ∧ a = b then (1 : ℤ) else 0) =
      (∑ k, Lp i a k * Rp j b k) + ∑ k, Lm i b k * Rm j a k) :
    Factorization K dX dY rp rm where
  plus j i a k := (![Lp,Rp] j i a k : ℤ)
  minus j i a k := (![Lm,Rm] j i a k : ℤ)
  identity := by
    intro x
    let i : Fin dX := x (.inl 0)
    let j : Fin dX := x (.inl 1)
    let a : Fin dY := x (.inr 0)
    let b : Fin dY := x (.inr 1)
    have p := h i j a b
    change (if i = j ∧ a = b then (1 : K) else 0) =
      (∑ k, ∏ s, ((![Lp,Rp] s (x (.inl s)) (x (.inr (partner false s))) k : ℤ) : K)) +
        ∑ k, ∏ s, ((![Lm,Rm] s (x (.inl s)) (x (.inr (partner true s))) k : ℤ) : K)
    simp only [Fin.prod_univ_two]
    change (if i = j ∧ a = b then (1 : K) else 0) =
      (∑ k, (Lp i a k : K) * (Rp j b k : K)) + ∑ k, (Lm i b k : K) * (Rm j a k : K)
    split_ifs at p ⊢ with he
    · simpa using congrArg (Int.castRingHom K) p
    · simpa using congrArg (Int.castRingHom K) p

end ShiftedCrossing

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


/-! # The price of the two original opposite wires -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace ShiftedCrossing

open SiteTensor

variable {K E : Type*} [Field K] [MetricSpace E]

private abbrev wireX (K : Type*) [Field K] (q : ℕ) : Raw Site K :=
  (Raw.diagonal (Fin 2) K (Fin q)).group Sum.inl

private abbrev wireY (K : Type*) [Field K] (q : ℕ) : Raw Site K :=
  (Raw.diagonal (Fin 2) K (Fin q)).group Sum.inr

private def pairLegEquiv (dX dY : ℕ) : ∀ i : Site,
    Leg dX dY i ≃ ((wireX K dX).mul (wireY K dY)).Leg i
  | .inl j =>
    { toFun := fun x => (fun _ => x, fun h => nomatch h.property)
      invFun := fun w => w.1 ⟨j,rfl⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨a,b⟩
        apply Prod.ext
        · funext ⟨i,hi⟩
          cases Sum.inl.inj hi
          rfl
        · funext h
          exact nomatch h.property }
  | .inr j =>
    { toFun := fun x => ((fun h => nomatch h.property), fun _ => x)
      invFun := fun w => w.2 ⟨j,rfl⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨a,b⟩
        apply Prod.ext
        · funext h
          exact nomatch h.property
        · funext ⟨i,hi⟩
          cases Sum.inr.inj hi
          rfl }

private theorem wire_coeff {q : ℕ} (v : Fin 2 → Fin q) :
    (Raw.diagonal (Fin 2) K (Fin q)).coeff v = if v 0 = v 1 then 1 else 0 := by
  have h (a : Fin q) : v = (fun _ => a) ↔ v 0 = a ∧ v 1 = a := by
    constructor
    · rintro rfl; simp
    · intro he
      funext i
      fin_cases i <;> simp [he]
  simp only [Raw.diagonal, h, ite_and]
  simp [eq_comm]

private theorem target_product (dX dY : ℕ) : (target K dX dY).Equivalent
    ((wireX K dX).mul (wireY K dY)) := by
  apply Raw.reindex_equivalent (pairLegEquiv dX dY)
  intro a
  change (if a (.inl 0) = a (.inl 1) ∧ a (.inr 0) = a (.inr 1) then (1 : K) else 0) =
    (Raw.diagonal (Fin 2) K (Fin dX)).coeff (fun j => a (.inl j)) *
    (Raw.diagonal (Fin 2) K (Fin dY)).coeff (fun j => a (.inr j))
  erw [wire_coeff (K := K) (fun j => a (.inl j)), wire_coeff (K := K) (fun j => a (.inr j))]
  have h (v : Fin 2 → Fin dX) (w : Fin 2 → Fin dY) :
      (if v 0 = v 1 ∧ w 0 = w 1 then (1 : K) else 0) =
      (if v 0 = v 1 then 1 else 0) * (if w 0 = w 1 then 1 else 0) := by
    split_ifs <;> simp_all
  convert! h (fun j => a (.inl j)) (fun j => a (.inr j))

private theorem wire_ne_zero {q : ℕ} (hq : 0 < q) :
    (Raw.diagonal (Fin 2) K (Fin q)).coeff ≠ 0 := by
  intro h
  have hh := congrFun h (fun _ => (⟨0,hq⟩ : Fin q))
  rw [wire_coeff, if_pos rfl] at hh
  exact one_ne_zero hh

theorem target_price (P : SpectralPlacementPrices K E) (p : Site → E)
    {dX dY : ℕ} (hX : 0 < dX) (hY : 0 < dY) :
    P.price (target K dX dY) p =
      dist (p (.inl 0)) (p (.inl 1)) * Real.logb 2 dX +
      dist (p (.inr 0)) (p (.inr 1)) * Real.logb 2 dY := by
  have eqv := target_product (K := K) dX dY
  rw [le_antisymm (P.placed_mono p eqv.1) (P.placed_mono p eqv.2), P.placed_product p
    ((Raw.group_ne_zero_iff _ _).mpr (wire_ne_zero hX))
    ((Raw.group_ne_zero_iff _ _).mpr (wire_ne_zero hY))]
  rw [← P.group, ← P.group, P.placed_diagonal_pair, P.placed_diagonal_pair]
  rfl

end ShiftedCrossing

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


/-! # The finite two-center estimate for shifted crossing -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
namespace ShiftedCrossing

open SiteTensor

variable {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Field K]

private def ends (v : E) : Fin 2 → E := ![v,-v]

private def terminals (x y : E) : Site → E := Sum.elim (ends x) (ends y)

private theorem dist_opposite (v : E) : dist v (-v) = 2 * ‖v‖ := by
  rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ v, norm_smul]
  norm_num

private theorem cost_of_term {dx dy r : ℕ} (P : SpectralPlacementPrices K E)
    (x y z : E) (b : Bool) (W : Fin 2 → Fin dx → Fin dy → Fin r → K) :
    P.price (term b W) (terminals x y) ≤
      2 * (Real.logb 2 dx * ‖x-z‖ + Real.logb 2 dy * ‖(if b then -y else y)-z‖ +
        ‖z‖ * Real.logb 2 r) := by
  let T := term b W
  have hr := P.placed_mono (ends z) (term_group_restricts b W)
  rw [P.placed_diagonal_pair] at hr
  have ht := P.transport T (terminals x y) (ends z ∘ cut b)
  rw [Real.dist_eq, P.group] at ht
  have hu := (abs_le.mp ht).2
  have hd : dist (ends z 0) (ends z 1) = 2 * ‖z‖ := dist_opposite z
  rw [hd] at hr
  have hsum : (∑ i : Site, dist (terminals x y i) ((ends z ∘ cut b) i) *
      Real.logb 2 (Fintype.card (T.Leg i))) =
      2 * (Real.logb 2 dx * ‖x-z‖ + Real.logb 2 dy * ‖(if b then -y else y)-z‖) := by
    have cardX (j : Fin 2) : Fintype.card (T.Leg (.inl j)) = dx := Fintype.card_fin dx
    have cardY (j : Fin 2) : Fintype.card (T.Leg (.inr j)) = dy := Fintype.card_fin dy
    have hd (v w : E) : dist v (-w) = dist (-v) w := by rw [← dist_neg_neg v (-w), neg_neg]
    cases b <;> simp [Fintype.sum_sum_type, Fin.sum_univ_two, terminals, cut, partner, ends,
      cardX, cardY, ← dist_eq_norm, hd y z] <;> ring
  rw [hsum] at hu
  dsimp only [T] at hu
  linarith

/-- The two cut costs bound the original wires up to one placement-dependent
constant. The same constant works for every choice of dimensions and factors. -/
theorem exists_finite_placement_bound (P : SpectralPlacementPrices K E) (x y p m : E)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∃ C : ℝ, ∀ {dx dy rp rm : ℕ}, 0 < dx → 0 < dy → Factorization K dx dy rp rm →
    2 * (Real.logb 2 dx + Real.logb 2 dy) ≤
      max (2 * (Real.logb 2 dx * ‖x-p‖ + Real.logb 2 dy * ‖y-p‖ + ‖p‖ * Real.logb 2 rp))
        (2 * (Real.logb 2 dx * ‖x-m‖ + Real.logb 2 dy * ‖-y-m‖ + ‖m‖ * Real.logb 2 rm)) + C := by
  obtain ⟨C, hC⟩ := P.exists_binary_sum_overhead (terminals x y)
  refine ⟨C, ?_⟩
  intro dx dy rp rm hdx hdy F
  let U : (∀ i, Leg dx dy i) → K := (term false F.plus).coeff
  let V : (∀ i, Leg dx dy i) → K := (term true F.minus).coeff
  have hid : (target K dx dy).coeff = U + V := funext F.identity
  have hs := hC U V (hid ▸ target_ne_zero hdx hdy)
  have heq : (⟨Leg dx dy, inferInstance, U + V⟩ :
      Raw Site K) = target K dx dy := by
    exact congrArg (fun f => (⟨Leg dx dy, inferInstance, f⟩ : Raw Site K)) hid.symm
  rw [heq, target_price P _ hdx hdy] at hs
  change dist x (-x) * _ + dist y (-y) * _ ≤
    max (P.price (term false F.plus) _) (P.price (term true F.minus) _) + C at hs
  rw [dist_opposite, dist_opposite, hx, hy, mul_one, ← mul_add] at hs
  exact hs.trans <| add_le_add_left (max_le_max (cost_of_term P x y p false F.plus)
    (cost_of_term P x y m true F.minus)) C

end ShiftedCrossing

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


/-! # Reindexing an exterior child as a new two-mark node -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace SiteTensor.Relocation
namespace WireNode

variable {K : Type*} [Field K] {J : Type} [Fintype J] [Nonempty J] {Q : ℕ}

/-- Treat the exterior row and column of a split array as new background
coordinates, fixing their sites. The fresh mark replaces the old one. -/
def child {H : Type} [Fintype H] (N : WireNode K J Q)
    (S : (∀ i, N.A i) → Fin Q → H → H → K)
    (hS : (split N.A (Fin Q) H S).coeff ≠ 0) (a b : J) (loss : ℝ) :
    WireNode K J Q := by
  let W := split N.A (Fin Q) H S
  let m : N.I ⊕ Fin 3 := .inr 0
  let σ := placeSplit N.site a a b
  let A' := fun i : {i : N.I ⊕ Fin 3 // i ≠ m} => W.Leg i.1
  let S' := markCoeff W m
  refine { I := {i : N.I ⊕ Fin 3 // i ≠ m}, A := A', other := ⟨.inl N.other, by simp [m]⟩,
           site := σ ∘ Subtype.val, T := S', nonzero := ?_, offset := N.offset + loss }
  exact marked_ne_zero W m hS

theorem cost_child {H : Type} [Fintype H]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ)
    (N : WireNode K J Q) (S : (∀ i, N.A i) → Fin Q → H → H → K)
    (hS : (split N.A (Fin Q) H S).coeff ≠ 0) (a b : J) (loss : ℝ) (p v : J) :
    cost φ c (N.child S hS a b loss) p v =
      rawLogPrice φ c ((split N.A (Fin Q) H S).group
        (placeSplit (Function.update N.site N.other v) p a b)) - (N.offset + loss) := by
  classical
  let W := split N.A (Fin Q) H S
  let m : N.I ⊕ Fin 3 := .inr 0
  let σ := placeSplit (Function.update N.site N.other v) p a b
  have hp : Function.update σ m p = σ := by
    apply Function.update_eq_self_iff.mpr
    rfl
  have h := rawLogPrice_update_eq_mark φ c W m σ p
  rw [hp] at h
  unfold cost
  apply congrArg (· - (N.offset + loss))
  refine Eq.trans ?_ h.symm
  apply congrArg (fun s => rawLogPrice φ c ((marked _ _ (markCoeff W m)).group (placeMark s p)))
  let o : {i : N.I ⊕ Fin 3 // i ≠ m} := ⟨.inl N.other, by simp [m]⟩
  let : DecidableEq {i : N.I ⊕ Fin 3 // i ≠ m} := fun _ _ => Classical.propDecidable _
  change Function.update (placeSplit N.site a a b ∘ Subtype.val) o v = σ ∘ Subtype.val
  funext i
  rcases i with ⟨i | k, hi⟩
  · by_cases he : i = N.other
    · subst i
      change Function.update (placeSplit N.site a a b ∘ Subtype.val) o v o = Function.update N.site N.other v N.other
      simp
    · have hne : (⟨Sum.inl i, hi⟩ : {i : N.I ⊕ Fin 3 // i ≠ m}) ≠ o :=
        fun h => he (Sum.inl.inj (congrArg Subtype.val h))
      rw [Function.update_of_ne hne]
      exact (Function.update_of_ne he _ _).symm
  · have hne : (⟨Sum.inr k, hi⟩ : {i : N.I ⊕ Fin 3 // i ≠ m}) ≠ o := by
      intro h
      have hv := congrArg Subtype.val h
      cases hv
    rw [Function.update_of_ne hne]
    fin_cases k
    · exact (hi rfl).elim
    all_goals rfl

end WireNode
end SiteTensor.Relocation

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


/-! # The identity wire at the root of the relocation tree

Mark one end of a binary wire of width `n`, leaving the other end as the
only background index. Its value at arbitrary placements of the two ends
is exactly `n` times their wire distance.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace SiteTensor.Relocation.WireNode

variable {K : Type*} [Field K] {J : Type}

/-- Initial node of width `n`, before any exterior splitting. -/
def root (base : J) (n : ℕ) : WireNode K J (2^n) := by
  let W := Raw.diagonal (Fin 2) K (Fin (2^n))
  let i : Fin 2 := 0
  refine ⟨{j : Fin 2 // j ≠ i}, fun j => W.Leg j.1,
    ⟨1, by decide⟩, fun _ => base, markCoeff W i, ?_, 0⟩
  intro hz
  have hW : ofRaw W = 0 := (ofRaw_eq_iff.mpr (marked_group_equivalent W i)).symm.trans
    ((ofRaw_eq_zero_iff _).mpr (funext fun x => congrFun hz (fun k => x ((placeMark Subtype.val i) k) ⟨k, rfl⟩)))
  let label : Fin (2^n) := ⟨0, pow_pos (by decide) _⟩
  have h := congrFun ((ofRaw_eq_zero_iff W).mp hW) (fun _ => label)
  change (Raw.diagonal (Fin 2) K (Fin (2^n))).coeff (fun _ => label) = 0 at h
  simp [Raw.diagonal_coeff_at i] at h

variable [Fintype J] [Nonempty J]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop))

/-- The exponent table at the root consists of the pairwise distances times
the wire width, at every choice of the two marked locations. -/
theorem cost_root (c : ℝ) (base : J) (n : ℕ) (p q : J) :
    cost φ c (root base n) p q = n * rawWireDistance φ c p q := by
  let W := Raw.diagonal (Fin 2) K (Fin (2^n))
  let σ : Fin 2 → J := ![p,q]
  have hup : Function.update σ 0 p = σ := Function.update_eq_self_iff.mpr rfl
  have hg := rawLogPrice_update_eq_mark φ c W 0 σ p
  rw [hup] at hg
  let : DecidableEq {j : Fin 2 // j ≠ 0} := fun _ _ => Classical.propDecidable _
  have hb : Function.update (fun _ : {j : Fin 2 // j ≠ 0} => base) ⟨1, by decide⟩ q =
      σ ∘ Subtype.val := by
    funext j
    obtain ⟨j, hj⟩ := j
    fin_cases j
    · exact (hj rfl).elim
    · exact Function.update_self ..
  unfold cost root
  dsimp only
  rw [sub_zero]
  erw [hb, ← hg]
  have : Nonempty (Fin (2^n)) := ⟨⟨0, pow_pos (by decide) _⟩⟩
  rw [rawLogPrice_group_diagonal φ σ c]
  simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  exact mul_comm _ _

end SiteTensor.Relocation.WireNode

end

end SpectralBooks
end LinearAlgebra
end OAI

end
end

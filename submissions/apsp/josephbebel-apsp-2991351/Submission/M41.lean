import Mathlib.Data.Nat.Pairing
import Mathlib.Order.Hom.PowersetCard
import Mathlib.Order.PiLex
import Submission.M29
import Submission.M31
import Submission.M32
import Submission.M33
import Submission.M36
import Submission.M4
import Submission.M8

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `WalshGlobalOperands` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open scoped BigOperators Matrix
open APSP.PriceCertificate

/-- The possible good-set blocks in a physical band. -/
abbrev WalshBandBlock (M k : ℕ) :=
  {Q : Finset (Fin (M+k)) // Q.card = M}

/-- The opposite index of each good-set block has already undergone the
unnormalized Walsh transform. The normal index is still the physical one. -/
abbrev WalshBandTransform (R : Type*) (M k : ℕ) :=
  WalshBandBlock M k → (Fin k → Bool) → (Fin k → Bool) →
    ((Fin M → Bool) × (Fin M → Bool)) → R

/-- Apply one of the global binary address maps to the indicator of a
particular raw letter. -/
def walshRawAddress {M k d l : ℕ}
    (map : Matrix (Fin d) (Fin (M+k)) (ZMod 2))
    (word : Fin (M+k) → Fin l) (letter : Fin l) : Fin d → Bool :=
  (walshVectorEquiv d).symm (map *ᵥ fun i => walshBitEquiv (decide (word i = letter)))

/-- Find the normal word's own good-set block, then extract its normal
bits, the opposite word's frequency address, and the two middle addresses.
The right operand reverses the two middle coordinates. -/
def walshGlobalRead {R : Type*} [Zero R] {M k : ℕ}
    (reverseMiddle : Bool) (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (band : WalshBandTransform R M k)
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3) : R :=
  if hc : (alignedNormalPrivate normal).card = M then
    let Q : WalshBandBlock M k := ⟨alignedNormalPrivate normal, hc⟩
    if Q ∈ good then
      let e := binaryLocatorIndex M k Q
      let bits := fun j : Fin k => decide (normal (e (.inr j)) = 1)
      let freq := walshRawAddress Ξ opposite 1
      let middle := (walshRawAddress Γ normal 3, walshRawAddress Γ opposite 2)
      band Q bits freq (if reverseMiddle then middle.swap else middle)
    else 0
  else 0

/-- The signed run is measured on the same globally indexed raw words
used to fill the band tables. -/
def walshGlobalRun {M k : ℕ} (reverseMiddle : Bool)
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3) : ℤ :=
  let n := ((alignedNormalRare normal).card : ℤ)
  let o := ((alignedOppositeRare opposite).card : ℤ)
  if reverseMiddle then n - o else o - n

/-- Raw left and right array entries for one run. -/
def walshGlobalOperand {R : Type*} [CommRing R] {M k : ℕ}
    (reverseMiddle : Bool) (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (band : WalshBandTransform R M k) (run : ℤ)
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3) : R :=
  if walshGlobalRun reverseMiddle normal opposite = run then
    (2 : R)^(alignedNormalRare normal).card *
      walshGlobalRead reverseMiddle good Γ Ξ band normal opposite
  else 0

/-- The global encoder only reads bands whose block is in the good catalog. -/
theorem walshGlobalOperand_congr_on {R : Type*} [CommRing R] {M k : ℕ}
    (reverseMiddle : Bool) (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform R M k) (run : ℤ)
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (h : ∀ Q ∈ good, left Q = right Q) :
    walshGlobalOperand reverseMiddle good Γ Ξ left run normal opposite =
      walshGlobalOperand reverseMiddle good Γ Ξ right run normal opposite := by
  unfold walshGlobalOperand walshGlobalRead
  split
  · congr 1
    split
    · dsimp only
      split
      · rename_i hg
        rw [h _ hg]
      · rfl
    · rfl
  · rfl

private theorem walshGlobal_normalPrivate_reindex {M k : ℕ}
    (e : Fin M ⊕ Fin k ≃ Fin (M+k)) (u : Fin M ⊕ Fin k → Fin 4) :
    alignedNormalPrivate (u ∘ e.symm) = (alignedNormalPrivate u).map e.toEmbedding := by
  ext x
  constructor
  · intro hx
    refine Finset.mem_map.mpr ⟨e.symm x, ?_, e.apply_symm_apply x⟩
    simpa [alignedNormalPrivate, Function.comp_def] using hx
  · intro hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    simpa [alignedNormalPrivate, Function.comp_def] using hi

private theorem walshGlobal_normalPrivate_halfWords {M k : ℕ}
    (Q : WalshBandBlock M k) (normalBits : Fin k → Bool)
    (bits : (Fin M → Bool) × (Fin k → Bool)) :
    let e := binaryLocatorIndex M k Q
    alignedNormalPrivate ((alignedHalfWords normalBits bits).1 ∘ e.symm) = Q.val := by
  let e := binaryLocatorIndex M k Q
  change alignedNormalPrivate ((alignedHalfWords normalBits bits).1 ∘ e.symm) = Q.val
  rw [show alignedNormalPrivate ((alignedHalfWords normalBits bits).1 ∘ e.symm) =
    (alignedNormalPrivate (alignedHalfWords normalBits bits).1).map e.toEmbedding
    from walshGlobal_normalPrivate_reindex e _]
  ext x
  obtain ⟨j,rfl⟩ := e.surjective x
  have hinj (i : Fin M ⊕ Fin k) : e.toEmbedding i = e j ↔ i = j := e.injective.eq_iff
  rw [Finset.mem_map]
  simp only [hinj, exists_eq_right]
  cases j with
  | inl t =>
    have ht := binaryLocatorIndex_left M k Q t
    change e (.inl t) ∈ Q.val at ht
    simp only [ht, iff_true]
    simp only [alignedNormalPrivate, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hb : bits.1 t <;> simp [alignedHalfWords, hb]
  | inr t =>
    have ht := binaryLocatorIndex_right M k Q t
    change e (.inr t) ∉ Q.val at ht
    simp only [ht, iff_false]
    simp only [alignedNormalPrivate, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hb : normalBits t <;> simp [alignedHalfWords, hb]

/-- For a supported normal half-word, the global encoder uses exactly
the specified good-set block and the normal bits of the requested address. -/
theorem walshGlobalRead_halfWords {R : Type*} [Zero R] {M k : ℕ}
    (reverseMiddle : Bool) (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (band : WalshBandTransform R M k) (Q : WalshBandBlock M k) (hq : Q ∈ good)
    (normalBits : Fin k → Bool) (bits : (Fin M → Bool) × (Fin k → Bool))
    (opposite : Fin (M+k) → Fin 3) :
    let e := binaryLocatorIndex M k Q
    let normal := (alignedHalfWords normalBits bits).1 ∘ e.symm
    let middle := (walshRawAddress Γ normal 3, walshRawAddress Γ opposite 2)
    walshGlobalRead reverseMiddle good Γ Ξ band normal opposite =
      band Q normalBits (walshRawAddress Ξ opposite 1)
        (if reverseMiddle then middle.swap else middle) := by
  dsimp only
  let e := binaryLocatorIndex M k Q
  let normal := (alignedHalfWords normalBits bits).1 ∘ e.symm
  have hset : alignedNormalPrivate normal = Q.val :=
    walshGlobal_normalPrivate_halfWords Q normalBits bits
  have hc : (alignedNormalPrivate normal).card = M := hset ▸ Q.property
  have hQ : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) = Q := Subtype.ext hset
  have hbits : (fun j : Fin k => decide (normal (binaryLocatorIndex M k Q (.inr j)) = 1)) = normalBits := by
    funext t
    change decide ((alignedHalfWords normalBits bits).1 (e.symm (e (.inr t))) = 1) = normalBits t
    rw [Equiv.symm_apply_apply]
    simp only [alignedHalfWords, Sum.elim_inr]
    have hb (b : Bool) : decide ((if b then (1 : Fin 4) else 0) = 1) = b := by
      cases b <;> decide
    exact hb (normalBits t)
  change walshGlobalRead reverseMiddle good Γ Ξ band normal opposite =
    band Q normalBits (walshRawAddress Ξ opposite 1)
      (if reverseMiddle then (walshRawAddress Γ normal 3, walshRawAddress Γ opposite 2).swap
        else (walshRawAddress Γ normal 3, walshRawAddress Γ opposite 2))
  unfold walshGlobalRead
  simp only [dif_pos hc, hQ, if_pos hq, hbits]

def walshInnerRestriction {M k : ℕ} (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Q : WalshBandBlock M k) : Matrix (Fin M) (Fin M) (ZMod 2) :=
  (binaryColumnSplit (binaryLocatorIndex M k Q) Γ).1

def walshOuterRestriction {M k : ℕ} (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (Q : WalshBandBlock M k) : Matrix (Fin k) (Fin k) (ZMod 2) :=
  (binaryColumnSplit ((Equiv.sumComm _ _).trans (binaryLocatorIndex M k Q)) Ξ).1

theorem walshRestrictions_unit {M k : ℕ}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (Q : WalshBandBlock M k) (h : binaryLocatorGood (Γ,Ξ) Q = true) :
    IsUnit (walshInnerRestriction Γ Q) ∧ IsUnit (walshOuterRestriction Ξ Q) := by
  have hh := (binaryLocatorGood_iff_index (Γ,Ξ) Q _ (binaryLocatorIndex_left M k Q)
    (binaryLocatorIndex_right M k Q)).mp h
  simpa [goodRestriction, walshInnerRestriction, walshOuterRestriction] using hh

private theorem walshRawAddress_split {N d e l : ℕ}
    (index : Fin d ⊕ Fin e ≃ Fin N)
    (map : Matrix (Fin d) (Fin N) (ZMod 2))
    (word : Fin N → Fin l) (letter : Fin l) (bits : Fin d → Bool)
    (h : ∀ t, decide (word (index t) = letter) = Sum.elim bits (fun _ => false) t) :
    (walshVectorEquiv d).symm (map *ᵥ fun i => walshBitEquiv (decide (word i = letter))) =
      (walshVectorEquiv d).symm ((binaryColumnSplit index map).1 *ᵥ walshVectorEquiv d bits) := by
  apply congrArg (walshVectorEquiv d).symm
  have he : (fun i => walshBitEquiv (decide (word i = letter))) =
      Sum.elim (walshVectorEquiv d bits) (0 : Fin e → ZMod 2) ∘ index.symm := by
    funext i
    obtain ⟨t,rfl⟩ := index.surjective i
    rw [h]
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    cases t <;> rfl
  rw [he, binaryColumnSplit_mulVec, Matrix.mulVec_zero, add_zero]

@[simp] theorem walshRawAddress_normal_halfWords {M k : ℕ}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : WalshBandBlock M k)
    (normalBits : Fin k → Bool) (bits : (Fin M → Bool) × (Fin k → Bool)) :
    walshRawAddress Γ ((alignedHalfWords normalBits bits).1 ∘ (binaryLocatorIndex M k Q).symm) 3 =
      (walshVectorEquiv M).symm (walshInnerRestriction Γ Q *ᵥ walshVectorEquiv M bits.1) := by
  unfold walshRawAddress walshInnerRestriction
  apply walshRawAddress_split
  intro t
  simp only [Function.comp_apply, Equiv.symm_apply_apply, alignedHalfWords]
  cases t with
  | inl i =>
    have h (b : Bool) : decide ((if b then (3 : Fin 4) else 2) = 3) = b := by
      cases b <;> decide
    exact h (bits.1 i)
  | inr j =>
    have h (b : Bool) : decide ((if b then (1 : Fin 4) else 0) = 3) = false := by
      cases b <;> decide
    exact h (normalBits j)

@[simp] theorem walshRawAddress_opposite_rare_halfWords {M k : ℕ}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : WalshBandBlock M k)
    (normalBits : Fin k → Bool) (bits : (Fin M → Bool) × (Fin k → Bool)) :
    walshRawAddress Γ ((alignedHalfWords normalBits bits).2 ∘ (binaryLocatorIndex M k Q).symm) 2 =
      (walshVectorEquiv M).symm (walshInnerRestriction Γ Q *ᵥ walshVectorEquiv M bits.1) := by
  unfold walshRawAddress walshInnerRestriction
  apply walshRawAddress_split
  intro t
  simp only [Function.comp_apply, Equiv.symm_apply_apply, alignedHalfWords]
  cases t with
  | inl i =>
    have h (b : Bool) : decide ((if b then (2 : Fin 3) else 0) = 2) = b := by
      cases b <;> decide
    exact h (bits.1 i)
  | inr j =>
    have h (b : Bool) : decide ((if b then (1 : Fin 3) else 0) = 2) = false := by
      cases b <;> decide
    exact h (bits.2 j)

@[simp] theorem walshRawAddress_opposite_frequency_halfWords {M k : ℕ}
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2)) (Q : WalshBandBlock M k)
    (normalBits : Fin k → Bool) (bits : (Fin M → Bool) × (Fin k → Bool)) :
    walshRawAddress Ξ ((alignedHalfWords normalBits bits).2 ∘ (binaryLocatorIndex M k Q).symm) 1 =
      (walshVectorEquiv k).symm (walshOuterRestriction Ξ Q *ᵥ walshVectorEquiv k bits.2) := by
  unfold walshRawAddress walshOuterRestriction
  apply walshRawAddress_split
  intro t
  simp only [Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply, alignedHalfWords]
  cases t with
  | inl j =>
    have h (b : Bool) : decide ((if b then (1 : Fin 3) else 0) = 1) = b := by
      cases b <;> decide
    exact h (bits.2 j)
  | inr i =>
    have h (b : Bool) : decide ((if b then (2 : Fin 3) else 0) = 1) = false := by
      cases b <;> decide
    exact h (bits.1 i)

/-- Specify the transformed band table by the unnormalized Walsh transform
of each physical opposite-index vector. -/
def walshTransformBand {R : Type*} [CommRing R] {M k : ℕ}
    (source : WalshBandTransform R M k) : WalshBandTransform R M k :=
  fun Q normal freq h => ∑ a, binaryWalsh a freq * source Q normal a h

/-- The left operand takes its normal word from the first kernel half
and its opposite word from the second half. The right operand does the reverse. -/
def walshGlobalPairRead {R : Type*} [CommRing R] {M k : ℕ}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform R M k)
    (QL QR : WalshBandBlock M k) (l r : AlignedRawHalf M k) : R :=
  let eL := binaryLocatorIndex M k QL
  let eR := binaryLocatorIndex M k QR
  walshGlobalRead false good Γ Ξ left (l.1 ∘ eL.symm) (r.2 ∘ eR.symm) *
    walshGlobalRead true good Γ Ξ right (r.1 ∘ eR.symm) (l.2 ∘ eL.symm)

theorem walshGlobalPairRead_halfWords {R : Type*} [CommRing R] {M k : ℕ}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform R M k)
    (QL QR : WalshBandBlock M k) (hL : QL ∈ good) (hR : QR ∈ good)
    (normalL normalR : Fin k → Bool)
    (a b : (Fin M → Bool) × (Fin k → Bool)) :
    let h :=
      ((walshVectorEquiv M).symm (walshInnerRestriction Γ QL *ᵥ walshVectorEquiv M a.1),
       (walshVectorEquiv M).symm (walshInnerRestriction Γ QR *ᵥ walshVectorEquiv M b.1))
    let fL := (walshVectorEquiv k).symm (walshOuterRestriction Ξ QR *ᵥ walshVectorEquiv k b.2)
    let fR := (walshVectorEquiv k).symm (walshOuterRestriction Ξ QL *ᵥ walshVectorEquiv k a.2)
    walshGlobalPairRead good Γ Ξ left right QL QR
      (alignedHalfWords normalL a) (alignedHalfWords normalR b) =
      left QL normalL fL h * right QR normalR fR h := by
  dsimp only [walshGlobalPairRead]
  rw [walshGlobalRead_halfWords false good Γ Ξ left QL hL,
    walshGlobalRead_halfWords true good Γ Ξ right QR hR]
  simp only [walshRawAddress_normal_halfWords, walshRawAddress_opposite_rare_halfWords,
    walshRawAddress_opposite_frequency_halfWords, Bool.false_eq_true, ite_false, ite_true, Prod.swap]

/-- Kernel support forces the normal word to use its designated phase mask. -/
theorem walshGlobal_normalPrivate_supported {M k : ℕ}
    (Q : WalshBandBlock M k) (normalBits : Fin k → Bool) (word : AlignedRawHalf M k)
    (h : alignedHalfWordSupported normalBits word) :
    alignedNormalPrivate (word.1 ∘ (binaryLocatorIndex M k Q).symm) = Q.val := by
  obtain ⟨bits,hBits⟩ := (alignedHalfWordEquiv normalBits).surjective ⟨word,h⟩
  have hWord : alignedHalfWords normalBits bits = word := congrArg Subtype.val hBits
  rw [← hWord]
  exact walshGlobal_normalPrivate_halfWords Q normalBits bits

/-- With the phase mask fixed, the catalog and singleton reads have the same address. -/
theorem walshGlobalRead_eq_singleton_of_private {R : Type*} [Zero R] {M k : ℕ}
    (right : Bool) (good : Finset (WalshBandBlock M k)) (phase : WalshBandBlock M k)
    (hPhase : phase ∈ good) (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2)) (band : WalshBandTransform R M k)
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (hPrivate : alignedNormalPrivate normal = phase.val) :
    walshGlobalRead right good Γ Ξ band normal opposite =
      walshGlobalRead right {phase} Γ Ξ band normal opposite := by
  have hc : (alignedNormalPrivate normal).card = M := hPrivate ▸ phase.property
  have hBlock : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) = phase :=
    Subtype.ext hPrivate
  simp only [walshGlobalRead,dif_pos hc,hBlock,if_pos hPhase,Finset.mem_singleton,
    if_true]

/-- Restricting each operand to its phase mask preserves the contraction term.
The kernel supplies the support condition even though the raw arrays include
words with other masks. -/
theorem walshGlobalPairRead_singleton_term {R : Type*} [CommRing R] {M k : ℕ}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform R M k)
    (QL QR : WalshBandBlock M k) (hL : QL ∈ good) (hR : QR ∈ good)
    (normalL normalR signsL signsR : Fin k → Bool) (l r : AlignedRawHalf M k) :
    let restrict (l r : AlignedRawHalf M k) :=
      walshGlobalRead false {QL} Γ Ξ left (l.1 ∘ (binaryLocatorIndex M k QL).symm)
        (r.2 ∘ (binaryLocatorIndex M k QR).symm) *
      walshGlobalRead true {QR} Γ Ξ right (r.1 ∘ (binaryLocatorIndex M k QR).symm)
        (l.2 ∘ (binaryLocatorIndex M k QL).symm)
    alignedRawPairTerm normalL normalR signsL signsR
      (walshGlobalPairRead good Γ Ξ left right QL QR) l r =
      alignedRawPairTerm normalL normalR signsL signsR restrict l r := by
  intro restrict
  by_cases hs : alignedHalfWordSupported normalL l ∧ alignedHalfWordSupported normalR r
  · have hLeft := walshGlobal_normalPrivate_supported QL normalL l hs.1
    have hRight := walshGlobal_normalPrivate_supported QR normalR r hs.2
    have hPayload : walshGlobalPairRead good Γ Ξ left right QL QR l r = restrict l r := by
      dsimp only [walshGlobalPairRead,restrict]
      rw [walshGlobalRead_eq_singleton_of_private false good QL hL Γ Ξ left _ _ hLeft,
        walshGlobalRead_eq_singleton_of_private true good QR hR Γ Ξ right _ _ hRight]
    simp only [alignedRawPairTerm,hPayload]
  · have hz₁ : alignedRawPairTerm normalL normalR signsL signsR
        (walshGlobalPairRead good Γ Ξ left right QL QR) l r = 0 := by
      by_contra hn
      exact hs (alignedRawPairTerm_supported _ _ _ _ _ _ _ hn)
    have hz₂ : alignedRawPairTerm normalL normalR signsL signsR restrict l r = 0 := by
      by_contra hn
      exact hs (alignedRawPairTerm_supported _ _ _ _ _ _ _ hn)
    exact hz₁.trans hz₂.symm

/-- Reading the global band arrays at a selected locator yields the scaled
entry of the corresponding pair of physical bands. -/
theorem walshGlobalContraction_correct {R : Type*} [CommRing R] {M k : ℕ}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform R M k)
    (QL QR : WalshBandBlock M k) (hL : QL ∈ good) (hR : QR ∈ good)
    (hgL : binaryLocatorGood (Γ,Ξ) QL = true) (hgR : binaryLocatorGood (Γ,Ξ) QR = true)
    (normalL normalR aL aR : Fin k → Bool) :
    let signsL := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QL)ᵀ *ᵥ walshVectorEquiv k aR)
    let signsR := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QR)ᵀ *ᵥ walshVectorEquiv k aL)
    (∑ l, ∑ r, alignedRawPairTerm normalL normalR signsL signsR
      (walshGlobalPairRead good Γ Ξ (walshTransformBand left) (walshTransformBand right) QL QR)
      l r) =
      4^(M+k) * ∑ h : (Fin M → Bool) × (Fin M → Bool),
        left QL normalL aL h * right QR normalR aR h := by
  obtain ⟨hΓL,hΞL⟩ := walshRestrictions_unit Γ Ξ QL hgL
  obtain ⟨hΓR,hΞR⟩ := walshRestrictions_unit Γ Ξ QR hgR
  let ΓL := walshInnerRestriction Γ QL
  let ΓR := walshInnerRestriction Γ QR
  let ΞL := walshOuterRestriction Ξ QL
  let ΞR := walshOuterRestriction Ξ QR
  let localLeft := fun h b => left QL normalL b h
  let localRight := fun h b => right QR normalR b h
  have hlocal := alignedRawMatrixContraction normalL normalR aL aR ΓL ΓR ΞL ΞR
      hΓL hΓR hΞL hΞR localLeft localRight
  dsimp only at hlocal ⊢
  rw [← hlocal]
  simp only [alignedRawPair_sum_weights]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [walshGlobalPairRead_halfWords good Γ Ξ _ _ QL QR hL hR]
  simp only [alignedRareBits_halfWords, alignedFrequencyBits_halfWords]
  rfl

/-- The two run-masked operand arrays contribute together in exactly one
run when their signed guards agree. -/
theorem walshGlobalOperand_pair_sum {R : Type*} [CommRing R] {M k : ℕ}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform R M k)
    (uL uR : Fin (M+k) → Fin 4) (vL vR : Fin (M+k) → Fin 3)
    (runs : Finset ℤ) (hmem : walshGlobalRun false uL vL ∈ runs) :
    (∑ s ∈ runs, walshGlobalOperand false good Γ Ξ left s uL vL *
      walshGlobalOperand true good Γ Ξ right s uR vR) =
    if walshGlobalRun false uL vL = walshGlobalRun true uR vR then
      ((2 : R)^(alignedNormalRare uL).card * walshGlobalRead false good Γ Ξ left uL vL) *
        ((2 : R)^(alignedNormalRare uR).card * walshGlobalRead true good Γ Ξ right uR vR)
    else 0 := by
  rw [Finset.sum_eq_single_of_mem (walshGlobalRun false uL vL) hmem]
  · simp [walshGlobalOperand, eq_comm]
  · intro s _ hs
    simp [walshGlobalOperand, Ne.symm hs]

theorem walshGlobalRun_mem {M k : ℕ} (reverseMiddle : Bool)
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3) :
    walshGlobalRun reverseMiddle normal opposite ∈ Finset.Icc (-((M+k : ℕ) : ℤ)) (M+k : ℕ) := by
  have hn : (alignedNormalRare normal).card ≤ M+k :=
    (Finset.card_filter_le _ _).trans_eq (by simp)
  have ho : (alignedOppositeRare opposite).card ≤ M+k :=
    (Finset.card_filter_le _ _).trans_eq (by simp)
  simp only [walshGlobalRun, Finset.mem_Icc, Nat.cast_add]
  split <;> omega

private theorem walsh_card_filter_comp {U V : Type*} [Fintype U] [Fintype V]
    (e : U ≃ V) (p : U → Prop) [DecidablePred p] :
    ((Finset.univ : Finset V).filter (p ∘ e.symm)).card =
      ((Finset.univ : Finset U).filter p).card := by
  have hm : (Finset.univ : Finset V).filter (p ∘ e.symm) =
      ((Finset.univ : Finset U).filter p).map e.toEmbedding := by
    ext v
    constructor
    · intro hv
      refine Finset.mem_map.mpr ⟨e.symm v, ?_, e.apply_symm_apply v⟩
      simpa using hv
    · rintro hv
      obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hv
      simpa using hu
  rw [hm, Finset.card_map]

theorem walshRare_normal_card {M k : ℕ}
    (e : Fin M ⊕ Fin k ≃ Fin (M+k)) (u : Fin M ⊕ Fin k → Fin 4) :
    (alignedNormalRare (u ∘ e.symm)).card = (alignedNormalRare u).card :=
  walsh_card_filter_comp e (fun i => u i = 3)

theorem walshRare_opposite_card {M k : ℕ}
    (e : Fin M ⊕ Fin k ≃ Fin (M+k)) (v : Fin M ⊕ Fin k → Fin 3) :
    (alignedOppositeRare (v ∘ e.symm)).card = (alignedOppositeRare v).card :=
  walsh_card_filter_comp e (fun i => v i = 2)

private theorem walshPrivate_card {M k : ℕ}
    (e : Fin M ⊕ Fin k ≃ Fin (M+k)) (u : Fin M ⊕ Fin k → Fin 4) :
    (alignedNormalPrivate (u ∘ e.symm)).card = (alignedNormalPrivate u).card := by
  rw [walshGlobal_normalPrivate_reindex, Finset.card_map]

/-- The coefficient of a pair of local raw half-words, excluding the normal
rare weights already included in the operand arrays. -/
def walshHalfKernel {M k : ℕ} (normalBits signs : Fin k → Bool)
    (word : AlignedRawHalf M k) : ℤ :=
  (∏ i : Fin M, alignedInnerCoefficient (word.1 (.inl i)) (word.2 (.inl i))) *
    (∏ j : Fin k, alignedOuterCoefficient (normalBits j, signs j)
      (word.1 (.inr j)) (word.2 (.inr j)))

private theorem walshHalfKernel_weight {M k : ℕ} (normalBits signs : Fin k → Bool)
    (word : AlignedRawHalf M k) :
    alignedHalfWordWeight normalBits signs word =
      (2 : ℤ)^((Finset.univ.filter fun i : Fin M => word.1 (.inl i) = 3).card) *
        walshHalfKernel normalBits signs word := by
  rw [alignedHalfWordWeight, walshHalfKernel, mul_assoc]

private theorem walshRare_normal_card_supported {M k : ℕ}
    (normalBits : Fin k → Bool) (word : AlignedRawHalf M k)
    (h : alignedHalfWordSupported normalBits word) :
    (alignedNormalRare word.1).card =
      (Finset.univ.filter fun i : Fin M => word.1 (.inl i) = 3).card := by
  have he : alignedNormalRare word.1 =
      (Finset.univ.filter fun i : Fin M => word.1 (.inl i) = 3).map
        (Function.Embedding.inl : Fin M ↪ Fin M ⊕ Fin k) := by
    ext j
    cases j with
    | inl i => simp [alignedNormalRare]
    | inr i =>
      have hn : word.1 (.inr i) ≠ 3 := by
        rw [h.2.1]
        cases normalBits i <;> decide
      simp [alignedNormalRare, hn]
  rw [he, Finset.card_map]

/-- A successful translation test bounds the number of raw normal rare
letters in the decoded half-word at that shifted middle address. -/
theorem walshTranslatedNormal_cap {M k : ℕ}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : WalshBandBlock M k)
    (hgood : goodRestriction (binaryLocatorIndex M k Q) Γ = true)
    (normalBits : Fin k → Bool) (bits : (Fin M → Bool) × (Fin k → Bool))
    (address shift : Fin M → ZMod 2) (cap : ℕ)
    (haddress : address + shift = walshVectorEquiv M
      (walshRawAddress Γ ((alignedHalfWords normalBits bits).1 ∘ (binaryLocatorIndex M k Q).symm) 3))
    (haccept : binaryTranslationGood (binaryLocatorIndex M k Q) Γ 0 address cap shift = true) :
    (alignedNormalRare
      ((alignedHalfWords normalBits bits).1 ∘ (binaryLocatorIndex M k Q).symm)).card ≤ cap := by
  let e := binaryLocatorIndex M k Q
  have he : address + shift = Γ *ᵥ (Sum.elim (walshVectorEquiv M bits.1)
      (0 : Fin k → ZMod 2) ∘ e.symm) := by
    rw [haddress, walshRawAddress_normal_halfWords, Equiv.apply_symm_apply,
      binaryColumnSplit_mulVec, Matrix.mulVec_zero, add_zero]
    rfl
  obtain ⟨x,hx,hcap⟩ := (binaryTranslationGood_iff e Γ 0 address cap shift).mp haccept
  rw [he, decodeBinaryAddress_correct e Γ hgood] at hx
  cases hx
  have hcard :
      (Finset.univ.filter (fun i : Fin M => (alignedHalfWords normalBits bits).1 (.inl i) = 3)).card =
        binaryWeight (walshVectorEquiv M bits.1) := by
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases hb : bits.1 i <;> simp [alignedHalfWords, walshVectorEquiv, walshBitEquiv, hb]
  rwa [walshRare_normal_card, walshRare_normal_card_supported normalBits (alignedHalfWords normalBits bits)
    ((alignedHalfWordEquiv normalBits bits).property), hcard]

/-- Decode once and check the rare count on each prescribed physical region. -/
def walshRegionalTranslationGood {M k : ℕ} {Region : Type*}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : WalshBandBlock M k)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ)
    (address shift : Fin M → ZMod 2) : Bool :=
  let e := binaryLocatorIndex M k Q
  ((decodeBinaryAddress e Γ 0 (address + shift)).map fun x =>
    decide (∀ r ∈ regions, ((sites r).filter (fun i =>
      Sum.elim x (0 : Fin k → ZMod 2) (e.symm i) ≠ 0)).card ≤ cap r)).getD false

/-- Evaluate the regional test with the complementary contribution
fixed to zero. Count address additions, elimination work, and region scans,
allowing one unit for each inspected coordinate or cap check. -/
def walshRegionalTranslationGoodWithWork {M k : ℕ} {Region : Type*}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : WalshBandBlock M k)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ)
    (address shift : Fin M → ZMod 2) : Bool × ℕ :=
  let e := binaryLocatorIndex M k Q
  let decoded := binarySolveWithWork M (binaryColumnSplit e Γ).1.col (address + shift)
  let accepted := (decoded.1.map fun x => decide (∀ r ∈ regions,
    ((sites r).filter (fun i =>
      Sum.elim x (0 : Fin k → ZMod 2) (e.symm i) ≠ 0)).card ≤ cap r)).getD false
  (accepted, M + decoded.2 + ∑ r ∈ regions, ((sites r).card + 1))

theorem walshRegionalTranslationGoodWithWork_spec {M k : ℕ} {Region : Type*}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : WalshBandBlock M k)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ)
    (address shift : Fin M → ZMod 2) :
    let tested := walshRegionalTranslationGoodWithWork Γ Q regions sites cap address shift
    tested.1 = walshRegionalTranslationGood Γ Q regions sites cap address shift ∧
      tested.2 ≤ M + (M+1)^3 + regions.card*(M+k+1) := by
  dsimp only [walshRegionalTranslationGoodWithWork, walshRegionalTranslationGood, decodeBinaryAddress]
  obtain ⟨hout, hwork⟩ := binarySolveWithWork_spec M
    (binaryColumnSplit (binaryLocatorIndex M k Q) Γ).1.col (address + shift)
  constructor
  · rw [hout, Matrix.mulVec_zero, sub_zero]
  · apply Nat.add_le_add
    · apply Nat.add_le_add_left
      simpa only [pow_succ, pow_zero, one_mul, Nat.mul_comm] using hwork
    · calc
        _ ≤ ∑ _r ∈ regions, (M+k+1) :=
          Finset.sum_le_sum fun r _ => Nat.add_le_add_right
            (by simpa using (Finset.card_le_univ (sites r))) 1
        _ = _ := by simp

/-- Route one request through the regional shift list with the same
acceptance rule and an explicit bound on the work of the scan. -/
theorem walshRegionalRouteWithWork_spec {M k : ℕ} {Region : Type*}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : WalshBandBlock M k)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ)
    (address : Fin M → ZMod 2) (shifts : List (Fin M → ZMod 2)) :
    let test := walshRegionalTranslationGoodWithWork Γ Q regions sites cap address
    let routed := routeTranslationWithWork test shifts
    routed.1 = routeTranslation shifts
      (fun q => walshRegionalTranslationGood Γ Q regions sites cap q) address ∧
      routed.2 ≤ shifts.length * (M + (M+1)^3 + regions.card*(M+k+1)) := by
  dsimp only
  have hs := routeTranslationWithWork_spec
    (walshRegionalTranslationGoodWithWork Γ Q regions sites cap address) shifts
    (M + (M+1)^3 + regions.card*(M+k+1))
    (fun t _ => (walshRegionalTranslationGoodWithWork_spec Γ Q regions sites cap address t).2)
  refine ⟨hs.1.trans ?_, hs.2⟩
  unfold routeTranslation
  congr 1
  funext t
  exact (walshRegionalTranslationGoodWithWork_spec Γ Q regions sites cap address t).1

/-- Number of binary retained vectors meeting a block's regional caps. -/
def walshRegionalVolume {M k : ℕ} {Region : Type*} (Q : WalshBandBlock M k)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ) : ℕ :=
  (Finset.univ.filter fun x : Fin M → ZMod 2 => ∀ r ∈ regions,
    ((sites r).filter fun i => Sum.elim x (0 : Fin k → ZMod 2)
      ((binaryLocatorIndex M k Q).symm i) ≠ 0).card ≤ cap r).card

open Classical in
/-- A partition of the retained coordinates into two regions makes the
regional acceptance volume the product of the two binary ball volumes. -/
theorem walshRegionalVolume_two {M k a b : ℕ} (Q : WalshBandBlock M k)
    (split : Fin a ⊕ Fin b ≃ Fin M) (sites : Bool → Finset (Fin (M+k))) (cap : Bool → ℕ)
    (hleft : ∀ j, binaryLocatorIndex M k Q (.inl j) ∈ sites false ↔
      ∃ i, split (.inl i) = j)
    (hright : ∀ j, binaryLocatorIndex M k Q (.inl j) ∈ sites true ↔
      ∃ i, split (.inr i) = j) :
    walshRegionalVolume Q Finset.univ sites cap =
      binaryBallVolume a (cap false) * binaryBallVolume b (cap true) := by
  let e := binaryLocatorIndex M k Q
  have hweight {n : ℕ} (f : Fin n ↪ Fin M) (region : Bool)
      (hf : ∀ j, e (.inl j) ∈ sites region ↔ ∃ i, f i = j)
      (x : Fin M → ZMod 2) :
      ((sites region).filter fun i => Sum.elim x (0 : Fin k → ZMod 2)
        (e.symm i) ≠ 0).card = binaryWeight (x ∘ f) := by
    let embed : Fin n ↪ Fin (M+k) :=
      (f.trans Function.Embedding.inl).trans e.toEmbedding
    have heq : (sites region).filter (fun i => Sum.elim x (0 : Fin k → ZMod 2)
        (e.symm i) ≠ 0) = (Finset.univ.filter fun i => x (f i) ≠ 0).map embed := by
      ext z
      obtain ⟨j, rfl⟩ := e.surjective z
      cases j with
      | inl j =>
        simp only [Finset.mem_filter, Equiv.symm_apply_apply, Sum.elim_inl, hf,
          Finset.mem_map, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨i, rfl⟩, hx⟩
          exact ⟨i, hx, rfl⟩
        · rintro ⟨i, hx, hi⟩
          have hj : f i = j := Sum.inl.inj (e.injective hi)
          exact ⟨⟨i, hj⟩, hj ▸ hx⟩
      | inr j =>
        simp only [Finset.mem_filter, Equiv.symm_apply_apply, Sum.elim_inr, Pi.zero_apply,
          ne_eq, not_true_eq_false, and_false, Finset.mem_map, Finset.mem_univ, true_and]
        refine ⟨False.elim, ?_⟩
        rintro ⟨i, _, hi⟩
        have hh : Sum.inl (f i) = Sum.inr j := e.injective hi
        cases hh
    rw [heq, Finset.card_map]
    rfl
  let l : Fin a ↪ Fin M := Function.Embedding.inl.trans split.toEmbedding
  let r : Fin b ↪ Fin M := Function.Embedding.inr.trans split.toEmbedding
  let separate : (Fin M → ZMod 2) ≃ ((Fin a → ZMod 2) × (Fin b → ZMod 2)) :=
    (Equiv.arrowCongr split.symm (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have hc (x : Fin M → ZMod 2) :
      (∀ region ∈ (Finset.univ : Finset Bool), ((sites region).filter fun i =>
        Sum.elim x (0 : Fin k → ZMod 2) (e.symm i) ≠ 0).card ≤ cap region) ↔
        binaryWeight (separate x).1 ≤ cap false ∧ binaryWeight (separate x).2 ≤ cap true := by
    simp only [Finset.mem_univ, true_implies, Bool.forall_bool]
    exact and_congr (by rw [hweight l false hleft]; rfl) (by rw [hweight r true hright]; rfl)
  let restricted := Equiv.subtypeEquiv
    (p := fun x => ∀ region ∈ (Finset.univ : Finset Bool), ((sites region).filter fun i =>
      Sum.elim x (0 : Fin k → ZMod 2) (e.symm i) ≠ 0).card ≤ cap region)
    (q := fun xy => binaryWeight xy.1 ≤ cap false ∧ binaryWeight xy.2 ≤ cap true) separate hc
  let prod : {xy : (Fin a → ZMod 2) × (Fin b → ZMod 2) //
      binaryWeight xy.1 ≤ cap false ∧ binaryWeight xy.2 ≤ cap true} ≃
      ({x : Fin a → ZMod 2 // binaryWeight x ≤ cap false} ×
        {y : Fin b → ZMod 2 // binaryWeight y ≤ cap true}) :=
    { toFun := fun x => (⟨x.val.1, x.property.1⟩, ⟨x.val.2, x.property.2⟩)
      invFun := fun x => ⟨(x.1.val, x.2.val), x.1.property, x.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard := Fintype.card_congr (restricted.trans prod)
  convert hcard using 1
  · unfold walshRegionalVolume
    rw [Fintype.card_subtype]
    congr 1
    ext x
    simp [e]
  · rw [Fintype.card_prod, Fintype.card_subtype, Fintype.card_subtype]
    unfold binaryBallVolume
    rfl

open Classical in
/-- The two regional dimensions can be read directly from the physical
block, independently of the ordering used by the locator. -/
theorem walshRegionalVolume_two_of_card {M k a b : ℕ} (Q : WalshBandBlock M k)
    (sites : Bool → Finset (Fin (M+k))) (cap : Bool → ℕ)
    (hcover : ∀ i ∈ Q.val, i ∈ sites false ∨ i ∈ sites true)
    (hdisjoint : Disjoint (sites false) (sites true))
    (ha : (Q.val ∩ sites false).card = a) (hb : (Q.val ∩ sites true).card = b) :
    walshRegionalVolume Q Finset.univ sites cap =
      binaryBallVolume a (cap false) * binaryBallVolume b (cap true) := by
  let e := binaryLocatorIndex M k Q
  let retained := fun j : Fin M => e (.inl j)
  have hret (j : Fin M) : retained j ∈ Q.val := binaryLocatorIndex_left M k Q j
  have hbij (region : Bool) : Function.Bijective
      (fun j : {j // retained j ∈ sites region} =>
        (⟨retained j.val, Finset.mem_inter.mpr ⟨hret j.val, j.property⟩⟩ :
          ↥(Q.val ∩ sites region))) := by
    constructor
    · intro x y h
      have hv : retained x.val = retained y.val := congrArg (fun z : ↥(Q.val ∩ sites region) => z.val) h
      exact Subtype.ext (Sum.inl.inj (e.injective hv))
    · rintro ⟨z, hz⟩
      obtain ⟨j, rfl⟩ := e.surjective z
      cases j with
      | inl j => exact ⟨⟨j, (Finset.mem_inter.mp hz).2⟩, rfl⟩
      | inr j => exact (binaryLocatorIndex_right M k Q j (Finset.mem_inter.mp hz).1).elim
  let index (region : Bool) (n : ℕ) (h : (Q.val ∩ sites region).card = n) :
      Fin n ≃ {j // retained j ∈ sites region} :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans h)).symm.trans (Equiv.ofBijective _ (hbij region)).symm
  have hcomplement (j : Fin M) : retained j ∈ sites true ↔ retained j ∉ sites false := by
    constructor
    · exact fun ht hf => Finset.disjoint_left.mp hdisjoint hf ht
    · intro hf
      exact (hcover _ (hret j)).resolve_left hf
  let right := (index true b hb).trans (Equiv.subtypeEquivRight hcomplement)
  let split := (Equiv.sumCongr (index false a ha) right).trans
    (Equiv.sumCompl (fun j => retained j ∈ sites false))
  apply walshRegionalVolume_two Q split sites cap
  · intro j
    constructor
    · intro hj
      exact ⟨(index false a ha).symm ⟨j,hj⟩, congrArg Subtype.val
        ((index false a ha).apply_symm_apply ⟨j,hj⟩)⟩
    · rintro ⟨i, rfl⟩
      exact (index false a ha i).property
  · intro j
    constructor
    · intro hj
      exact ⟨right.symm ⟨j,(hcomplement j).mp hj⟩, congrArg Subtype.val
        (right.apply_symm_apply ⟨j,(hcomplement j).mp hj⟩)⟩
    · rintro ⟨i, rfl⟩
      exact (hcomplement _).mpr (right i).property

theorem walshRegionalTranslationGood_card {M k : ℕ} {Region : Type*}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : WalshBandBlock M k)
    (hgood : goodRestriction (binaryLocatorIndex M k Q) Γ = true)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ)
    (address : Fin M → ZMod 2) :
    (Finset.univ.filter fun shift =>
      walshRegionalTranslationGood Γ Q regions sites cap address shift = true).card =
        walshRegionalVolume Q regions sites cap := by
  unfold walshRegionalTranslationGood walshRegionalVolume
  dsimp only
  rw [binaryDecodedTranslation_card _ _ hgood]
  congr 1
  ext x
  simp

/-- Greedy regional routing covers all requests given a uniform lower
bound on the number of accepted decoded vectors per block. -/
theorem walshRegionalTranslationCover {M k : ℕ} {Region Request : Type*}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (block : Request → WalshBandBlock M k) (address : Request → Fin M → ZMod 2)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ)
    (requests : Finset Request) (volume requestBits : ℕ)
    (hgood : ∀ q ∈ requests, goodRestriction (binaryLocatorIndex M k (block q)) Γ = true)
    (hv : 0 < volume) (hva : volume ≤ 2^M)
    (hvol : ∀ q ∈ requests, volume ≤ walshRegionalVolume (block q) regions sites cap)
    (hsize : requests.card < 2^requestBits) :
    let accept := fun q => walshRegionalTranslationGood Γ (block q) regions sites cap (address q)
    let rounds := translationCoverRounds (2^M) volume requestBits
    let shifts := translationCover (binaryColumnCandidates M) 0 accept rounds requests
    shifts.length ≤ rounds ∧ ∀ q ∈ requests, ∃ t ∈ shifts, accept q t = true := by
  dsimp only
  refine ⟨translationCover_length_le _ _ _ _ _, ?_⟩
  apply translationCover_complete (binaryColumnCandidates M) 0 (mem_binaryColumnCandidates M)
    _ volume _ requests
  · intro q hq
    rw [walshRegionalTranslationGood_card Γ (block q) (hgood q hq)]
    exact hvol q hq
  · simpa only [Fintype.card_fun, Fintype.card_fin, ZMod.card] using
      translationCoverRounds_suffice (2^M) volume requestBits requests.card hv hva hsize

/-- Cover a two-region batch with the explicit product of ball volumes. -/
theorem walshRegionalTranslationCover_two {a b k : ℕ} {Request : Type*}
    (Γ : Matrix (Fin (a+b)) (Fin (a+b+k)) (ZMod 2))
    (block : Request → WalshBandBlock (a+b) k) (address : Request → Fin (a+b) → ZMod 2)
    (sites : Bool → Finset (Fin (a+b+k))) (cap : Bool → ℕ)
    (requests : Finset Request) (requestBits : ℕ)
    (hgood : ∀ q ∈ requests, goodRestriction (binaryLocatorIndex (a+b) k (block q)) Γ = true)
    (hcover : ∀ q ∈ requests, ∀ i ∈ (block q).val, i ∈ sites false ∨ i ∈ sites true)
    (hdisjoint : Disjoint (sites false) (sites true))
    (ha : ∀ q ∈ requests, ((block q).val ∩ sites false).card = a)
    (hb : ∀ q ∈ requests, ((block q).val ∩ sites true).card = b)
    (hsize : requests.card < 2^requestBits) :
    let accept := fun q => walshRegionalTranslationGood Γ (block q) Finset.univ sites cap (address q)
    let volume := binaryBallVolume a (cap false) * binaryBallVolume b (cap true)
    let rounds := translationCoverRounds (2^(a+b)) volume requestBits
    let shifts := translationCover (binaryColumnCandidates (a+b)) 0 accept rounds requests
    shifts.length ≤ rounds ∧ ∀ q ∈ requests, ∃ t ∈ shifts, accept q t = true := by
  apply walshRegionalTranslationCover Γ block address Finset.univ sites cap requests _ requestBits hgood
  · exact Nat.mul_pos (binaryBallVolume_pos _ _) (binaryBallVolume_pos _ _)
  · rw [pow_add]
    exact Nat.mul_le_mul (binaryBallVolume_le _ _) (binaryBallVolume_le _ _)
  · intro q hq
    rw [walshRegionalVolume_two_of_card (block q) sites cap
      (hcover q hq) hdisjoint (ha q hq) (hb q hq)]
  · exact hsize

/-- Every request in the two-region batch receives a shift index,
and the work of routing the batch is linear in the list length. -/
theorem walshRegionalTranslationCover_two_routes {a b k : ℕ} {Request : Type*}
    (Γ : Matrix (Fin (a+b)) (Fin (a+b+k)) (ZMod 2))
    (block : Request → WalshBandBlock (a+b) k) (address : Request → Fin (a+b) → ZMod 2)
    (sites : Bool → Finset (Fin (a+b+k))) (cap : Bool → ℕ)
    (requests : Finset Request) (requestBits : ℕ)
    (hgood : ∀ q ∈ requests, goodRestriction (binaryLocatorIndex (a+b) k (block q)) Γ = true)
    (hcover : ∀ q ∈ requests, ∀ i ∈ (block q).val, i ∈ sites false ∨ i ∈ sites true)
    (hdisjoint : Disjoint (sites false) (sites true))
    (ha : ∀ q ∈ requests, ((block q).val ∩ sites false).card = a)
    (hb : ∀ q ∈ requests, ((block q).val ∩ sites true).card = b)
    (hsize : requests.card < 2^requestBits) :
    let accept := fun q => walshRegionalTranslationGood Γ (block q) Finset.univ sites cap (address q)
    let volume := binaryBallVolume a (cap false) * binaryBallVolume b (cap true)
    let rounds := translationCoverRounds (2^(a+b)) volume requestBits
    let shifts := translationCover (binaryColumnCandidates (a+b)) 0 accept rounds requests
    let routed := fun q => routeTranslationWithWork
      (walshRegionalTranslationGoodWithWork Γ (block q) Finset.univ sites cap (address q)) shifts
    (∀ q ∈ requests, ∃ i : Fin shifts.length, (routed q).1 = some i.val ∧
      accept q (shifts.get i) = true) ∧
      (∑ q ∈ requests, (routed q).2) ≤
        requests.card * rounds * ((a+b) + (a+b+1)^3 + 2*(a+b+k+1)) := by
  dsimp only
  obtain ⟨hlen, hcovered⟩ := walshRegionalTranslationCover_two Γ block address sites cap
    requests requestBits hgood hcover hdisjoint ha hb hsize
  constructor
  · intro q hq
    obtain ⟨t, hm, ht⟩ := hcovered q hq
    have hi := List.findIdx?_eq_some_of_exists ⟨t, hm, ht⟩
    obtain ⟨hlt, htest, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
    refine ⟨⟨_, hlt⟩, ?_, htest⟩
    rw [(walshRegionalRouteWithWork_spec Γ (block q) Finset.univ sites cap (address q) _).1]
    exact hi
  · calc
      _ ≤ ∑ _q ∈ requests, (translationCoverRounds (2^(a+b))
          (binaryBallVolume a (cap false) * binaryBallVolume b (cap true)) requestBits) *
            ((a+b) + (a+b+1)^3 + 2*(a+b+k+1)) := by
        apply Finset.sum_le_sum
        intro q _
        let shifts := translationCover (binaryColumnCandidates (a+b)) 0
          (fun q => walshRegionalTranslationGood Γ (block q) Finset.univ sites cap (address q))
          (translationCoverRounds (2^(a+b))
            (binaryBallVolume a (cap false) * binaryBallVolume b (cap true)) requestBits) requests
        have hw := (walshRegionalRouteWithWork_spec Γ (block q) Finset.univ sites cap (address q) shifts).2
        rw [Finset.card_univ, Fintype.card_bool] at hw
        exact hw.trans (Nat.mul_le_mul_right _ hlen)
      _ = _ := by simp [Nat.mul_assoc]

/-- Count the acceptance tests in the two-region greedy construction,
using both the alphabet bound and the volume-based round bound. -/
theorem walshRegionalTranslationCover_two_tests {a b k : ℕ} {Request : Type*}
    (Γ : Matrix (Fin (a+b)) (Fin (a+b+k)) (ZMod 2))
    (block : Request → WalshBandBlock (a+b) k) (address : Request → Fin (a+b) → ZMod 2)
    (sites : Bool → Finset (Fin (a+b+k))) (cap : Bool → ℕ)
    (requests : Finset Request) (requestBits : ℕ)
    (hgood : ∀ q ∈ requests, goodRestriction (binaryLocatorIndex (a+b) k (block q)) Γ = true)
    (hcover : ∀ q ∈ requests, ∀ i ∈ (block q).val, i ∈ sites false ∨ i ∈ sites true)
    (hdisjoint : Disjoint (sites false) (sites true))
    (ha : ∀ q ∈ requests, ((block q).val ∩ sites false).card = a)
    (hb : ∀ q ∈ requests, ((block q).val ∩ sites true).card = b) :
    let accept := fun q => walshRegionalTranslationGood Γ (block q) Finset.univ sites cap (address q)
    let volume := binaryBallVolume a (cap false) * binaryBallVolume b (cap true)
    let rounds := translationCoverRounds (2^(a+b)) volume requestBits
    translationCoverTests (binaryColumnCandidates (a+b)) 0 accept rounds requests ≤
      (2^(a+b)+1)*requests.card*min (2^(a+b)) rounds := by
  dsimp only
  let accept := fun q => walshRegionalTranslationGood Γ (block q) Finset.univ sites cap (address q)
  let volume := binaryBallVolume a (cap false) * binaryBallVolume b (cap true)
  let rounds := translationCoverRounds (2^(a+b)) volume requestBits
  have hv : 0 < volume := Nat.mul_pos (binaryBallVolume_pos _ _) (binaryBallVolume_pos _ _)
  have hvol : ∀ q ∈ requests, volume ≤ (Finset.univ.filter fun t => accept q t = true).card := by
    intro q hq
    dsimp only [accept]
    rw [walshRegionalTranslationGood_card Γ (block q) (hgood q hq),
      walshRegionalVolume_two_of_card (block q) sites cap
        (hcover q hq) hdisjoint (ha q hq) (hb q hq)]
  have halphabet := translationCover_length_le_alphabet (binaryColumnCandidates (a+b)) 0
    (mem_binaryColumnCandidates (a+b)) accept volume rounds requests hv hvol
  have hrounds := translationCover_length_le (binaryColumnCandidates (a+b)) 0 accept rounds requests
  have hlength : (translationCover (binaryColumnCandidates (a+b)) 0 accept rounds requests).length ≤
      min (2^(a+b)) rounds := le_min
    (by simpa only [Fintype.card_fun, Fintype.card_fin, ZMod.card] using halphabet) hrounds
  exact (translationCoverTests_le (binaryColumnCandidates (a+b)) 0 accept rounds requests).trans
    (by rw [binaryColumnCandidates_length]; exact Nat.mul_le_mul_left _ hlength)

/-- Bound the scalar work of the two-region candidate and residual scans. -/
theorem walshRegionalTranslationCover_two_work {a b k : ℕ} {Request : Type*}
    (Γ : Matrix (Fin (a+b)) (Fin (a+b+k)) (ZMod 2))
    (block : Request → WalshBandBlock (a+b) k) (address : Request → Fin (a+b) → ZMod 2)
    (sites : Bool → Finset (Fin (a+b+k))) (cap : Bool → ℕ)
    (requests : Finset Request) (requestBits : ℕ)
    (hgood : ∀ q ∈ requests, goodRestriction (binaryLocatorIndex (a+b) k (block q)) Γ = true)
    (hcover : ∀ q ∈ requests, ∀ i ∈ (block q).val, i ∈ sites false ∨ i ∈ sites true)
    (hdisjoint : Disjoint (sites false) (sites true))
    (ha : ∀ q ∈ requests, ((block q).val ∩ sites false).card = a)
    (hb : ∀ q ∈ requests, ((block q).val ∩ sites true).card = b) :
    let accept := fun q => walshRegionalTranslationGood Γ (block q) Finset.univ sites cap (address q)
    let cost := fun q t =>
      (walshRegionalTranslationGoodWithWork Γ (block q) Finset.univ sites cap (address q) t).2
    let volume := binaryBallVolume a (cap false) * binaryBallVolume b (cap true)
    let rounds := translationCoverRounds (2^(a+b)) volume requestBits
    translationCoverWork (binaryColumnCandidates (a+b)) 0 accept cost rounds requests ≤
      (2^(a+b)+1)*requests.card*min (2^(a+b)) rounds *
        ((a+b) + (a+b+1)^3 + 2*(a+b+k+1)) := by
  dsimp only
  refine (translationCoverWork_le _ _ _ _ _ _ _ ?_).trans (Nat.mul_le_mul_right _
    (walshRegionalTranslationCover_two_tests Γ block address sites cap requests requestBits
      hgood hcover hdisjoint ha hb))
  intro q _ t
  have h := (walshRegionalTranslationGoodWithWork_spec Γ (block q)
    Finset.univ sites cap (address q) t).2
  simpa only [Finset.card_univ, Fintype.card_bool] using h

/-- The two-region alphabet-to-volume ratio incurs the sum of the two
complementary entropies, with a polynomial factor in the region sizes. -/
theorem walshRegionalTranslationRatio_upper (a b ca cb : ℕ) (ha : ca ≤ a) (hb : cb ≤ b) :
    (2 : ℝ)^(a+b) / ((binaryBallVolume a ca : ℝ) * binaryBallVolume b cb) ≤
      ((a : ℝ)+1) * ((b : ℝ)+1) *
        Real.exp (a * Real.log 2 - selectionEntropy a ca +
          (b * Real.log 2 - selectionEntropy b cb)) := by
  rw [pow_add, mul_div_mul_comm, Real.exp_add]
  calc
    _ ≤ (((a : ℝ)+1) * Real.exp (a * Real.log 2 - selectionEntropy a ca)) *
        (((b : ℝ)+1) * Real.exp (b * Real.log 2 - selectionEntropy b cb)) :=
      mul_le_mul (binaryTranslationRatio_upper a ca ha)
        (binaryTranslationRatio_upper b cb hb) (by positivity) (by positivity)
    _ = _ := by ring

/-- An accepted regional translation bounds the rare positions of every
supported normal word at its shifted address. -/
theorem walshRegionalTranslatedNormal_cap {M k : ℕ} {Region : Type*}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : WalshBandBlock M k)
    (hgood : goodRestriction (binaryLocatorIndex M k Q) Γ = true)
    (normalBits : Fin k → Bool) (word : AlignedRawHalf M k)
    (hs : alignedHalfWordSupported normalBits word)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ)
    (address shift : Fin M → ZMod 2)
    (haddress : address + shift = walshVectorEquiv M
      (walshRawAddress Γ (word.1 ∘ (binaryLocatorIndex M k Q).symm) 3))
    (haccept : walshRegionalTranslationGood Γ Q regions sites cap address shift = true) :
    ∀ r ∈ regions,
      (alignedNormalRare (word.1 ∘ (binaryLocatorIndex M k Q).symm) ∩ sites r).card ≤ cap r := by
  obtain ⟨bits, hbits⟩ := (alignedHalfWordEquiv normalBits).surjective ⟨word, hs⟩
  have hw : alignedHalfWords normalBits bits = word := congrArg Subtype.val hbits
  subst word
  let e := binaryLocatorIndex M k Q
  have he : address + shift = Γ *ᵥ (Sum.elim (walshVectorEquiv M bits.1)
      (0 : Fin k → ZMod 2) ∘ e.symm) := by
    rw [haddress, walshRawAddress_normal_halfWords, Equiv.apply_symm_apply,
      binaryColumnSplit_mulVec, Matrix.mulVec_zero, add_zero]
    rfl
  unfold walshRegionalTranslationGood at haccept
  dsimp only at haccept
  rw [he, decodeBinaryAddress_correct e Γ hgood] at haccept
  simp only [Option.map_some, Option.getD_some, decide_eq_true_eq] at haccept
  intro r hr
  have hsites :
      alignedNormalRare ((alignedHalfWords normalBits bits).1 ∘ e.symm) ∩ sites r =
        (sites r).filter (fun i =>
          Sum.elim (walshVectorEquiv M bits.1) (0 : Fin k → ZMod 2) (e.symm i) ≠ 0) := by
    ext i
    obtain ⟨j, rfl⟩ := e.surjective i
    simp only [Finset.mem_inter, alignedNormalRare, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.comp_apply, Equiv.symm_apply_apply]
    rw [and_comm]
    cases j with
    | inl j =>
      cases hb : bits.1 j <;> simp [alignedHalfWords, walshVectorEquiv, walshBitEquiv, hb]
    | inr j =>
      cases hb : normalBits j <;> simp [alignedHalfWords, hb]
  rw [hsites]
  exact haccept r hr

/-- In every allowed nonzero term, the two kernel halves pair their
normal and opposite rare sites exactly. -/
theorem walshRawPair_rare_match {R : Type*} [CommRing R] {M k : ℕ}
    (normalL normalR signsL signsR : Fin k → Bool)
    (payload : AlignedRawHalf M k → AlignedRawHalf M k → R) (l r : AlignedRawHalf M k)
    (hnz : alignedRawPairTerm normalL normalR signsL signsR payload l r ≠ 0) :
    alignedOppositeRare l.2 = alignedNormalRare l.1 ∧
    alignedOppositeRare r.2 = alignedNormalRare r.1 := by
  obtain ⟨hl, hr⟩ := alignedRawPairTerm_supported _ _ _ _ _ _ _ hnz
  have matchHalf (bits : Fin k → Bool) (w : AlignedRawHalf M k)
      (hw : alignedHalfWordSupported bits w) :
      alignedOppositeRare w.2 = alignedNormalRare w.1 := by
    ext i
    simp only [alignedOppositeRare, alignedNormalRare, Finset.mem_filter,
      Finset.mem_univ, true_and]
    cases i with
    | inl i =>
      rcases (alignedInnerCoefficient_ne_zero _ _).mp (hw.1 i) with h | h
      · rw [h.1]
        have hn : w.2 (.inl i) ≠ 2 := fun he => by rw [he] at h; omega
        simp [hn]
      · simp [h.1, h.2]
    | inr j =>
      have hn : w.1 (.inr j) ≠ 3 := by
        rw [hw.2.1]
        cases bits j <;> decide
      rcases hw.2.2 j with h | h <;> simp [h, hn]
  exact ⟨matchHalf normalL l hl, matchHalf normalR r hr⟩

/-- A normal-letter cap on the two operands allows the opposite-letter
cap to be enforced in the same contraction. -/
theorem walshRawPair_crop_opposite {R : Type*} [CommRing R] {M k : ℕ}
    (normalL normalR signsL signsR : Fin k → Bool)
    (payload : AlignedRawHalf M k → AlignedRawHalf M k → R) (l r : AlignedRawHalf M k)
    (capL capR : ℕ) :
    let term := alignedRawPairTerm normalL normalR signsL signsR payload l r
    (if (alignedNormalRare l.1).card ≤ capL ∧ (alignedNormalRare r.1).card ≤ capR ∧
        (alignedOppositeRare l.2).card ≤ capL ∧ (alignedOppositeRare r.2).card ≤ capR
      then term else 0) =
    (if (alignedNormalRare l.1).card ≤ capL ∧ (alignedNormalRare r.1).card ≤ capR
      then term else 0) := by
  dsimp only
  by_cases h : alignedRawPairTerm normalL normalR signsL signsR payload l r = 0
  · simp [h]
  · obtain ⟨hl, hr⟩ := walshRawPair_rare_match normalL normalR signsL signsR payload l r h
    simp [hl, hr, and_left_comm]

/-- Contract a pair using the global arrays in each compatible signed run.
The band contributes zero if a word's own private set is not good. -/
def walshGlobalPairRunTerm {R : Type*} [CommRing R] {M k : ℕ}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform R M k) (QL QR : WalshBandBlock M k)
    (normalL normalR signsL signsR : Fin k → Bool)
    (l r : AlignedRawHalf M k) (run : ℤ) : R :=
  let eL := (binaryLocatorIndex M k QL).symm
  let eR := (binaryLocatorIndex M k QR).symm
  (↑(walshHalfKernel normalL signsL l * walshHalfKernel normalR signsR r) : R) *
    (walshGlobalOperand false good Γ Ξ left run (l.1 ∘ eL) (r.2 ∘ eR) *
      walshGlobalOperand true good Γ Ξ right run (r.1 ∘ eR) (l.2 ∘ eL))

/-- A nonzero half-kernel forces the phase mask whenever the physical read
has the required private cardinality. -/
theorem walshGlobalOperand_eq_singleton_of_kernel {R : Type*} [CommRing R] {M k : ℕ}
    (rev : Bool) (good : Finset (WalshBandBlock M k)) (Q : WalshBandBlock M k)
    (hQ : Q ∈ good) (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2)) (band : WalshBandTransform R M k)
    (run : ℤ) (normalBits signs : Fin k → Bool) (w : AlignedRawHalf M k)
    (opposite : Fin (M+k) → Fin 3) (hKernel : walshHalfKernel normalBits signs w ≠ 0) :
    let normal := w.1 ∘ (binaryLocatorIndex M k Q).symm
    walshGlobalOperand rev good Γ Ξ band run normal opposite =
      walshGlobalOperand rev {Q} Γ Ξ band run normal opposite := by
  intro normal
  by_cases hc : (alignedNormalPrivate normal).card = M
  · have hSub : Q.val ⊆ alignedNormalPrivate normal := by
      intro x hx
      obtain ⟨j,rfl⟩ := (binaryLocatorIndex M k Q).surjective x
      cases j with
      | inr j => exact (binaryLocatorIndex_right M k Q j hx).elim
      | inl i =>
        have hnz := Finset.prod_ne_zero_iff.mp
          (left_ne_zero_of_mul hKernel) i (Finset.mem_univ i)
        have hn := (alignedInnerCoefficient_ne_zero _ _).mp hnz
        simpa [normal,alignedNormalPrivate,Function.comp_def] using hn.imp And.left And.left
    have hPriv := (Finset.eq_of_subset_of_card_le hSub (hc.trans Q.property.symm).le).symm
    unfold walshGlobalOperand
    rw [walshGlobalRead_eq_singleton_of_private rev good Q hQ Γ Ξ band normal opposite hPriv]
  · simp only [walshGlobalOperand,walshGlobalRead,dif_neg hc]

/-- The two phase-local operands give the same contribution in each signed run. -/
theorem walshGlobalPairRunTerm_eq_singleton {R : Type*} [CommRing R] {M k : ℕ}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform R M k) (QL QR : WalshBandBlock M k)
    (hL : QL ∈ good) (hR : QR ∈ good)
    (normalL normalR signsL signsR : Fin k → Bool)
    (l r : AlignedRawHalf M k) (run : ℤ) :
    let eL := (binaryLocatorIndex M k QL).symm
    let eR := (binaryLocatorIndex M k QR).symm
    walshGlobalPairRunTerm good Γ Ξ left right QL QR normalL normalR signsL signsR l r run =
      (↑(walshHalfKernel normalL signsL l * walshHalfKernel normalR signsR r) : R) *
        (walshGlobalOperand false {QL} Γ Ξ left run (l.1 ∘ eL) (r.2 ∘ eR) *
          walshGlobalOperand true {QR} Γ Ξ right run (r.1 ∘ eR) (l.2 ∘ eL)) := by
  dsimp only [walshGlobalPairRunTerm]
  by_cases h : walshHalfKernel normalL signsL l * walshHalfKernel normalR signsR r = 0
  · simp [h]
  · rw [walshGlobalOperand_eq_singleton_of_kernel false good QL hL Γ Ξ left run normalL signsL
      l _ (left_ne_zero_of_mul h),
      walshGlobalOperand_eq_singleton_of_kernel true good QR hR Γ Ξ right run normalR signsR
      r _ (right_ne_zero_of_mul h)]

theorem walshGlobalPairRunTerm_sum {R : Type*} [CommRing R] {M k : ℕ}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform R M k) (QL QR : WalshBandBlock M k)
    (normalL normalR signsL signsR : Fin k → Bool)
    (l r : AlignedRawHalf M k) :
    (∑ run ∈ Finset.Icc (-((M+k : ℕ) : ℤ)) (M+k : ℕ),
      walshGlobalPairRunTerm good Γ Ξ left right QL QR normalL normalR signsL signsR l r run) =
    alignedRawPairTerm normalL normalR signsL signsR
      (walshGlobalPairRead good Γ Ξ left right QL QR) l r := by
  let eL := binaryLocatorIndex M k QL
  let eR := binaryLocatorIndex M k QR
  let uL := l.1 ∘ eL.symm
  let vL := r.2 ∘ eR.symm
  let uR := r.1 ∘ eR.symm
  let vR := l.2 ∘ eL.symm
  let readL := walshGlobalRead false good Γ Ξ left uL vL
  let readR := walshGlobalRead true good Γ Ξ right uR vR
  let kernel := walshHalfKernel normalL signsL l * walshHalfKernel normalR signsR r
  let runs := Finset.Icc (-((M+k : ℕ) : ℤ)) (M+k : ℕ)
  have hrun : walshGlobalRun false uL vL = walshGlobalRun true uR vR ↔
      ((alignedOppositeRare r.2).card : ℤ) - (alignedNormalRare l.1).card =
        ((alignedNormalRare r.1).card : ℤ) - (alignedOppositeRare l.2).card := by
    simp only [uL,vL,uR,vR,walshGlobalRun, Bool.false_eq_true, ite_false, ite_true,
      walshRare_normal_card,walshRare_opposite_card]
  change (∑ run ∈ runs, (kernel : R) *
        (walshGlobalOperand false good Γ Ξ left run uL vL *
          walshGlobalOperand true good Γ Ξ right run uR vR)) = _
  rw [← Finset.mul_sum, walshGlobalOperand_pair_sum good Γ Ξ left right uL uR vL vR runs
    (walshGlobalRun_mem false uL vL)]
  by_cases hL : (alignedNormalPrivate l.1).card = M
  · by_cases hR : (alignedNormalPrivate r.1).card = M
    · by_cases hs : walshGlobalRun false uL vL = walshGlobalRun true uR vR
      · have hallow : alignedRawPairAllowed l r := ⟨hL,hR,hrun.mp hs⟩
        rw [if_pos hs, alignedRawPairTerm, if_pos hallow]
        by_cases hk : kernel = 0
        · have hw : alignedHalfWordWeight normalL signsL l *
              alignedHalfWordWeight normalR signsR r = 0 := by
            rw [walshHalfKernel_weight, walshHalfKernel_weight]
            have he : (2 : ℤ)^((Finset.univ.filter fun i : Fin M => l.1 (.inl i) = 3).card) *
                walshHalfKernel normalL signsL l *
                (2 ^ ((Finset.univ.filter fun i : Fin M => r.1 (.inl i) = 3).card) *
                 walshHalfKernel normalR signsR r) =
                (2^((Finset.univ.filter fun i : Fin M => l.1 (.inl i) = 3).card) *
                 2^((Finset.univ.filter fun i : Fin M => r.1 (.inl i) = 3).card)) * kernel := by
              dsimp [kernel]; ring
            rw [he, hk, mul_zero]
          simp [hk,hw]
        · have hw (normal signs : Fin k → Bool) (w : AlignedRawHalf M k)
              (h : walshHalfKernel normal signs w ≠ 0) :
              alignedHalfWordWeight normal signs w ≠ 0 := by
            rw [walshHalfKernel_weight]
            exact mul_ne_zero (pow_ne_zero _ (by decide)) h
          have hterm : alignedRawPairTerm normalL normalR signsL signsR
              (fun _ _ => (1 : ℤ)) l r ≠ 0 := by
            simp only [alignedRawPairTerm, if_pos hallow, Int.cast_id, mul_one]
            exact mul_ne_zero (hw _ _ _ (left_ne_zero_of_mul hk)) (hw _ _ _ (right_ne_zero_of_mul hk))
          obtain ⟨hl,hr⟩ := alignedRawPairTerm_supported normalL normalR signsL signsR _ l r hterm
          simp only [uL,uR,walshRare_normal_card, walshHalfKernel_weight, Int.cast_mul, Int.cast_pow,
            Int.cast_ofNat, ← walshRare_normal_card_supported normalL l hl,
            ← walshRare_normal_card_supported normalR r hr]
          change (kernel : R) * ((2^(alignedNormalRare l.1).card * readL) *
            (2^(alignedNormalRare r.1).card * readR)) = _
          unfold walshGlobalPairRead
          dsimp only [kernel,readL,readR,uL,vL,uR,vR,eL,eR]
          simp only [Int.cast_mul]
          ring
      · have hn : ¬ alignedRawPairAllowed l r := fun ha => hs (hrun.mpr ha.2.2)
        simp [hs,alignedRawPairTerm,hn]
    · have hn : ¬ alignedRawPairAllowed l r := fun ha => hR ha.2.1
      have hz : readR = 0 := by
        simp only [readR,walshGlobalRead, uR, walshPrivate_card, dif_neg hR]
      by_cases hs : walshGlobalRun false uL vL = walshGlobalRun true uR vR
      · rw [if_pos hs, alignedRawPairTerm, if_neg hn]
        change (kernel : R) * (((2 : R)^(alignedNormalRare uL).card * readL) *
          (2^(alignedNormalRare uR).card * readR)) = _
        simp [hz]
      · simp [hs,alignedRawPairTerm,hn]
  · have hn : ¬ alignedRawPairAllowed l r := fun ha => hL ha.1
    have hz : readL = 0 := by
      simp only [readL,walshGlobalRead,uL,walshPrivate_card,dif_neg hL]
    by_cases hs : walshGlobalRun false uL vL = walshGlobalRun true uR vR
    · rw [if_pos hs, alignedRawPairTerm, if_neg hn]
      change (kernel : R) * (((2 : R)^(alignedNormalRare uL).card * readL) *
        (2^(alignedNormalRare uR).card * readR)) = _
      simp [hz]
    · simp [hs,alignedRawPairTerm,hn]

/-- Summing the actual run-dependent global raw operands recovers the
scaled component product. -/
theorem walshGlobalRunBatch_correct {R : Type*} [CommRing R] {M k : ℕ}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform R M k)
    (QL QR : WalshBandBlock M k) (hL : QL ∈ good) (hR : QR ∈ good)
    (hgL : binaryLocatorGood (Γ,Ξ) QL = true) (hgR : binaryLocatorGood (Γ,Ξ) QR = true)
    (normalL normalR aL aR : Fin k → Bool) :
    let signsL := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QL)ᵀ *ᵥ walshVectorEquiv k aR)
    let signsR := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QR)ᵀ *ᵥ walshVectorEquiv k aL)
    (∑ run ∈ Finset.Icc (-((M+k : ℕ) : ℤ)) (M+k : ℕ), ∑ l, ∑ r,
      walshGlobalPairRunTerm good Γ Ξ (walshTransformBand left) (walshTransformBand right)
        QL QR normalL normalR signsL signsR l r run) =
      4^(M+k) * ∑ h : (Fin M → Bool) × (Fin M → Bool),
        left QL normalL aL h * right QR normalR aR h := by
  dsimp only
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm
    (s := Finset.Icc (-((M+k : ℕ) : ℤ)) (M+k : ℕ))
    (t := (Finset.univ : Finset (AlignedRawHalf M k))), walshGlobalPairRunTerm_sum]
  exact walshGlobalContraction_correct good Γ Ξ left right QL QR hL hR hgL hgR
    normalL normalR aL aR

/-- Phase-local signed-run operands recover the same scaled component product
as the global-catalog arrays. -/
theorem walshGlobalRunBatch_singleton_correct {R : Type*} [CommRing R] {M k : ℕ}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform R M k)
    (QL QR : WalshBandBlock M k) (hL : QL ∈ good) (hR : QR ∈ good)
    (hgL : binaryLocatorGood (Γ,Ξ) QL = true) (hgR : binaryLocatorGood (Γ,Ξ) QR = true)
    (normalL normalR aL aR : Fin k → Bool) :
    let signsL := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QL)ᵀ *ᵥ walshVectorEquiv k aR)
    let signsR := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QR)ᵀ *ᵥ walshVectorEquiv k aL)
    let eL := (binaryLocatorIndex M k QL).symm
    let eR := (binaryLocatorIndex M k QR).symm
    (∑ run ∈ Finset.Icc (-((M+k : ℕ) : ℤ)) (M+k : ℕ),
      ∑ l : AlignedRawHalf M k, ∑ r : AlignedRawHalf M k,
        (↑(walshHalfKernel normalL signsL l * walshHalfKernel normalR signsR r) : R) *
          (walshGlobalOperand false {QL} Γ Ξ (walshTransformBand left) run (l.1 ∘ eL) (r.2 ∘ eR) *
           walshGlobalOperand true {QR} Γ Ξ (walshTransformBand right) run (r.1 ∘ eR) (l.2 ∘ eL))) =
      4^(M+k) * ∑ h : (Fin M → Bool) × (Fin M → Bool),
        left QL normalL aL h * right QR normalR aR h := by
  intro signsL signsR eL eR
  have hBatch := walshGlobalRunBatch_correct good Γ Ξ left right QL QR hL hR hgL hgR
    normalL normalR aL aR
  refine Eq.trans ?_ hBatch
  apply Finset.sum_congr rfl
  intro run _
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro r _
  exact (walshGlobalPairRunTerm_eq_singleton good Γ Ξ _ _ QL QR hL hR
    normalL normalR signsL signsR l r run).symm

/-- Crop the four independently stored raw words before summing the
signed runs. Their opposite caps are the normal caps of the other operand. -/
theorem walshGlobalPairRunTerm_sum_cropped {R : Type*} [CommRing R] {M k : ℕ}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform R M k) (QL QR : WalshBandBlock M k)
    (normalL normalR signsL signsR : Fin k → Bool)
    (l r : AlignedRawHalf M k) (capL capR : ℕ) :
    (∑ run ∈ Finset.Icc (-((M+k : ℕ) : ℤ)) (M+k : ℕ),
      if (alignedNormalRare l.1).card ≤ capL ∧ (alignedNormalRare r.1).card ≤ capR ∧
          (alignedOppositeRare l.2).card ≤ capL ∧ (alignedOppositeRare r.2).card ≤ capR then
        walshGlobalPairRunTerm good Γ Ξ left right QL QR normalL normalR signsL signsR l r run
      else 0) =
    if (alignedNormalRare l.1).card ≤ capL ∧ (alignedNormalRare r.1).card ≤ capR then
      alignedRawPairTerm normalL normalR signsL signsR
        (walshGlobalPairRead good Γ Ξ left right QL QR) l r
    else 0 := by
  rw [← walshRawPair_crop_opposite normalL normalR signsL signsR
    (walshGlobalPairRead good Γ Ξ left right QL QR) l r capL capR]
  split_ifs
  · exact walshGlobalPairRunTerm_sum good Γ Ξ left right QL QR normalL normalR signsL signsR l r
  · simp

/-- Apply a routing mask to the signed runs. If retained nonzero terms
meet the normal cap, the four cropped arrays recover the routed summand. -/
theorem walshGlobalPairRunTerm_sum_routed_crop {R : Type*} [CommRing R] {M k : ℕ}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform R M k) (QL QR : WalshBandBlock M k)
    (normalL normalR signsL signsR : Fin k → Bool)
    (l r : AlignedRawHalf M k) (capL capR : ℕ)
    (keep : Prop) [Decidable keep]
    (hcap : keep →
      alignedRawPairTerm normalL normalR signsL signsR
        (walshGlobalPairRead good Γ Ξ left right QL QR) l r ≠ 0 →
      (alignedNormalRare l.1).card ≤ capL ∧ (alignedNormalRare r.1).card ≤ capR) :
    (∑ run ∈ Finset.Icc (-((M+k : ℕ) : ℤ)) (M+k : ℕ),
      if keep ∧ (alignedNormalRare l.1).card ≤ capL ∧ (alignedNormalRare r.1).card ≤ capR ∧
          (alignedOppositeRare l.2).card ≤ capL ∧ (alignedOppositeRare r.2).card ≤ capR then
        walshGlobalPairRunTerm good Γ Ξ left right QL QR normalL normalR signsL signsR l r run
      else 0) =
    if keep then alignedRawPairTerm normalL normalR signsL signsR
      (walshGlobalPairRead good Γ Ξ left right QL QR) l r else 0 := by
  by_cases hk : keep
  · simp only [hk, true_and, ite_true]
    rw [walshGlobalPairRunTerm_sum_cropped]
    split_ifs with hn
    · rfl
    · exact (not_not.mp (fun hz => hn (hcap hk hz))).symm
  · simp [hk]

/-- The first accepted translation index certifies the raw normal cap for
the half-word that encodes the resulting shifted address. -/
theorem walshRoutedNormal_cap {Qry : Type*}
    {M k : ℕ}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : WalshBandBlock M k)
    (hgood : goodRestriction (binaryLocatorIndex M k Q) Γ = true)
    (normalBits : Fin k → Bool) (bits : (Fin M → Bool) × (Fin k → Bool))
    (shifts : List (Fin M → ZMod 2)) (address : Qry → Fin M → ZMod 2) (cap : ℕ)
    (q : Qry) (i : Fin shifts.length)
    (hroute : routeTranslation shifts
      (fun query shift => binaryTranslationGood (binaryLocatorIndex M k Q) Γ 0 (address query) cap shift)
      q = some i.val)
    (haddress : address q + shifts.get i = walshVectorEquiv M
      (walshRawAddress Γ ((alignedHalfWords normalBits bits).1 ∘ (binaryLocatorIndex M k Q).symm) 3)) :
    (alignedNormalRare
      ((alignedHalfWords normalBits bits).1 ∘ (binaryLocatorIndex M k Q).symm)).card ≤ cap := by
  have htest := (List.findIdx?_eq_some_iff_getElem.mp hroute).2.1
  exact walshTranslatedNormal_cap Γ Q hgood normalBits bits (address q) (shifts.get i) cap haddress htest

/-- Recover the local cap directly on a surviving half-word, without
requiring the caller to supply its rare and frequency bit representation. -/
theorem walshRoutedSupportedNormal_cap {Qry : Type*} {M k : ℕ}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : WalshBandBlock M k)
    (hgood : goodRestriction (binaryLocatorIndex M k Q) Γ = true)
    (normalBits : Fin k → Bool) (word : AlignedRawHalf M k)
    (hs : alignedHalfWordSupported normalBits word)
    (shifts : List (Fin M → ZMod 2)) (address : Qry → Fin M → ZMod 2) (cap : ℕ)
    (q : Qry) (i : Fin shifts.length)
    (hroute : routeTranslation shifts
      (fun query shift => binaryTranslationGood (binaryLocatorIndex M k Q) Γ 0 (address query) cap shift)
      q = some i.val)
    (haddress : address q + shifts.get i = walshVectorEquiv M
      (walshRawAddress Γ (word.1 ∘ (binaryLocatorIndex M k Q).symm) 3)) :
    (alignedNormalRare word.1).card ≤ cap := by
  obtain ⟨bits, hbits⟩ := (alignedHalfWordEquiv normalBits).surjective ⟨word, hs⟩
  have hw : alignedHalfWords normalBits bits = word := congrArg Subtype.val hbits
  rw [← hw] at haddress ⊢
  have hc := walshRoutedNormal_cap Γ Q hgood normalBits bits shifts address cap q i hroute haddress
  rwa [walshRare_normal_card] at hc

/-- Shift a physical middle coordinate by adding a binary vector. Reading
through the inverse shift converts an encoded address back to its source. -/
def walshMiddleShift {M : ℕ} (shift : Fin M → ZMod 2) : (Fin M → Bool) ≃ (Fin M → Bool) :=
  (walshVectorEquiv M).trans ((Equiv.addRight shift).trans (walshVectorEquiv M).symm)

theorem walshMiddleShift_address {M : ℕ} (shift : Fin M → ZMod 2) (x : Fin M → Bool) :
    walshVectorEquiv M x + shift =
      walshVectorEquiv M (walshMiddleShift shift x) := by
  simp [walshMiddleShift]

/-- A routed entry of the translated table meets the raw cap when its
source address is computed by the inverse middle shift. -/
theorem walshInverseShift_routed_cap {M k : ℕ}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : WalshBandBlock M k)
    (hgood : goodRestriction (binaryLocatorIndex M k Q) Γ = true)
    (normalBits : Fin k → Bool) (word : AlignedRawHalf M k)
    (hs : alignedHalfWordSupported normalBits word)
    (shifts : List (Fin M → ZMod 2)) (cap : ℕ) (i : Fin shifts.length)
    (hroute : let shifted := walshRawAddress Γ (word.1 ∘ (binaryLocatorIndex M k Q).symm) 3
      let source := (walshMiddleShift (shifts.get i)).symm shifted
      routeTranslation shifts
        (fun q shift => binaryTranslationGood (binaryLocatorIndex M k Q) Γ 0
          (walshVectorEquiv M q) cap shift) source = some i.val) :
    (alignedNormalRare word.1).card ≤ cap := by
  apply walshRoutedSupportedNormal_cap Γ Q hgood normalBits word hs shifts
    (walshVectorEquiv M) cap _ i hroute
  rw [walshMiddleShift_address, Equiv.apply_symm_apply]

/-- The first accepted regional shift guarantees every crop cap for a
supported word read at the inverse-shifted source address. -/
theorem walshInverseShift_regionalRouted_cap {M k : ℕ} {Region : Type*}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : WalshBandBlock M k)
    (hgood : goodRestriction (binaryLocatorIndex M k Q) Γ = true)
    (normalBits : Fin k → Bool) (word : AlignedRawHalf M k)
    (hs : alignedHalfWordSupported normalBits word)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ)
    (shifts : List (Fin M → ZMod 2)) (i : Fin shifts.length)
    (hroute : let shifted := walshRawAddress Γ (word.1 ∘ (binaryLocatorIndex M k Q).symm) 3
      let source := (walshMiddleShift (shifts.get i)).symm shifted
      routeTranslation shifts
        (fun q shift => walshRegionalTranslationGood Γ Q regions sites cap
          (walshVectorEquiv M q) shift) source = some i.val) :
    ∀ r ∈ regions,
      (alignedNormalRare (word.1 ∘ (binaryLocatorIndex M k Q).symm) ∩ sites r).card ≤ cap r := by
  dsimp only at hroute
  have htest := (List.findIdx?_eq_some_iff_getElem.mp hroute).2.1
  apply walshRegionalTranslatedNormal_cap Γ Q hgood normalBits word hs regions sites cap _ _ _ htest
  rw [walshMiddleShift_address]
  change walshVectorEquiv M ((walshMiddleShift (shifts.get i)) ((walshMiddleShift (shifts.get i)).symm _)) = _
  rw [Equiv.apply_symm_apply]

/-- Populate a translated table by reading the unshifted payload at the
inverse translation of its middle coordinate. -/
def walshTranslatedBand {R : Type*} {M k : ℕ} (band : WalshBandTransform R M k)
    (s t : Fin M → ZMod 2) : WalshBandTransform R M k :=
  fun Q normal freq h => band Q normal freq
    ((walshMiddleShift s).symm h.1, (walshMiddleShift t).symm h.2)

@[simp] theorem walshTranslatedBand_read {R : Type*} {M k : ℕ} (band : WalshBandTransform R M k)
    (s t : Fin M → ZMod 2) (Q : WalshBandBlock M k) (normal freq : Fin k → Bool)
    (x y : Fin M → Bool) :
    walshTranslatedBand band s t Q normal freq (walshMiddleShift s x, walshMiddleShift t y) =
      band Q normal freq (x, y) := by
  simp [walshTranslatedBand]

open Classical in
/-- Enumerating the translated middle entries and keeping their assigned
pair recovers the original middle product once per entry. -/
theorem walshTranslatedBand_routed_sum {R : Type*} [CommRing R] {M k : ℕ}
    (left right : WalshBandTransform R M k) (QL QR : WalshBandBlock M k)
    (normalL normalR freqL freqR : Fin k → Bool)
    (shiftsL shiftsR : List (Fin M → ZMod 2))
    (acceptL acceptR : (Fin M → Bool) → (Fin M → ZMod 2) → Bool)
    (hL : ∀ h, ∃ s ∈ shiftsL, acceptL h s = true)
    (hR : ∀ h, ∃ t ∈ shiftsR, acceptR h t = true) :
    (∑ i : Fin shiftsL.length, ∑ j : Fin shiftsR.length,
      ∑ shifted : (Fin M → Bool) × (Fin M → Bool),
        let s := shiftsL.get i
        let t := shiftsR.get j
        let h := ((walshMiddleShift s).symm shifted.1, (walshMiddleShift t).symm shifted.2)
        if routeTranslation shiftsL acceptL h.1 = some i.val ∧
            routeTranslation shiftsR acceptR h.2 = some j.val then
          walshTranslatedBand left s t QL normalL freqL shifted *
            walshTranslatedBand right s t QR normalR freqR shifted
        else 0) =
    ∑ h, left QL normalL freqL h * right QR normalR freqR h := by
  rw [← sum_routedTranslationPair shiftsL shiftsR (fun h => acceptL h.1) (fun h => acceptR h.2) Finset.univ
    (fun h => left QL normalL freqL h * right QR normalR freqR h)
    (fun h _ => hL h.1) (fun h _ => hR h.2)]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  let e := Equiv.prodCongr (walshMiddleShift (shiftsL.get i)) (walshMiddleShift (shiftsR.get j))
  apply Fintype.sum_equiv e.symm
  intro shifted
  rfl

/-- The route mask gates the translated middle entry independently of
its frequency coordinate. -/
def walshMaskBand {R : Type*} [Zero R] {M k : ℕ} (band : WalshBandTransform R M k)
    (keep : ((Fin M → Bool) × (Fin M → Bool)) → Bool) : WalshBandTransform R M k :=
  fun Q normal freq h => if keep h then band Q normal freq h else 0

/-- Gate a band using its own source block and middle address. -/
def walshMaskBandByBlock {R : Type*} [Zero R] {M k : ℕ}
    (band : WalshBandTransform R M k)
    (keep : WalshBandBlock M k → ((Fin M → Bool) × (Fin M → Bool)) → Bool) :
    WalshBandTransform R M k :=
  fun Q normal freq h => if keep Q h then band Q normal freq h else 0

/-- The two routing tests may travel with the two source operands.
The full contraction only reads supported word pairs, where the source
blocks equal the requested blocks and the two reads share the middle address. -/
theorem walshGlobalPairTerm_splitBlockGates {R : Type*} [CommRing R] {M k : ℕ}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform R M k) (QL QR : WalshBandBlock M k)
    (hL : QL ∈ good) (hR : QR ∈ good)
    (normalL normalR signsL signsR : Fin k → Bool) (l r : AlignedRawHalf M k)
    (keepL keepR : WalshBandBlock M k → (Fin M → Bool) → Bool) :
    alignedRawPairTerm normalL normalR signsL signsR
      (walshGlobalPairRead good Γ Ξ
        (walshMaskBandByBlock left (fun Q h => keepL Q h.1))
        (walshMaskBandByBlock right (fun Q h => keepR Q h.2)) QL QR) l r =
    alignedRawPairTerm normalL normalR signsL signsR
      (walshGlobalPairRead good Γ Ξ
        (walshMaskBand left (fun h => keepL QL h.1 && keepR QR h.2)) right QL QR) l r := by
  classical
  by_cases hs : alignedHalfWordSupported normalL l ∧ alignedHalfWordSupported normalR r
  · obtain ⟨a, ha⟩ := (alignedHalfWordEquiv normalL).surjective ⟨l, hs.1⟩
    obtain ⟨b, hb⟩ := (alignedHalfWordEquiv normalR).surjective ⟨r, hs.2⟩
    have hal : alignedHalfWords normalL a = l := congrArg Subtype.val ha
    have hbr : alignedHalfWords normalR b = r := congrArg Subtype.val hb
    rw [← hal, ← hbr]
    unfold alignedRawPairTerm
    simp only [walshGlobalPairRead_halfWords good Γ Ξ _ _ QL QR hL hR, walshMaskBandByBlock,
      walshMaskBand]
    split <;> simp_all only [Bool.and_eq_true]
    split_ifs <;> simp_all
  · have hZero (payload : AlignedRawHalf M k → AlignedRawHalf M k → R) :
        alignedRawPairTerm normalL normalR signsL signsR payload l r = 0 :=
      not_not.mp (fun h => hs (alignedRawPairTerm_supported _ _ _ _ _ _ _ h))
    rw [hZero, hZero]

/-- Keep a shifted middle address precisely for the pair selected at
its original middle address. -/
def walshKeepTranslation {M k : ℕ}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (QL QR : WalshBandBlock M k)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (capL capR : ℕ) (shifted : (Fin M → Bool) × (Fin M → Bool)) : Bool :=
      decide (routeTranslation shiftsL
        (fun q shift => binaryTranslationGood (binaryLocatorIndex M k QL) Γ 0
          (walshVectorEquiv M q) capL shift) ((walshMiddleShift (shiftsL.get i)).symm shifted.1) = some i.val ∧
        routeTranslation shiftsR
        (fun q shift => binaryTranslationGood (binaryLocatorIndex M k QR) Γ 0
          (walshVectorEquiv M q) capR shift) ((walshMiddleShift (shiftsR.get j)).symm shifted.2) = some j.val)

/-- Translate and transform a band, then apply the first-accept gate
indexed by the block read on this operand's own axis. -/
def walshRegionalSourceGatedBand {R : Type*} [CommRing R] {M k : ℕ} {Region : Type*}
    (right : Bool) (band : WalshBandTransform R M k)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ) :
    WalshBandTransform R M k :=
  walshMaskBandByBlock
    (walshTranslatedBand (walshTransformBand band) (shiftsL.get i) (shiftsR.get j))
    (fun Q h =>
      if right then
        decide (routeTranslation shiftsR
          (fun q shift => walshRegionalTranslationGood Γ Q regions sites cap (walshVectorEquiv M q) shift)
          ((walshMiddleShift (shiftsR.get j)).symm h.2) = some j.val)
      else
        decide (routeTranslation shiftsL
          (fun q shift => walshRegionalTranslationGood Γ Q regions sites cap (walshVectorEquiv M q) shift)
          ((walshMiddleShift (shiftsL.get i)).symm h.1) = some i.val))

/-- With the routing test in the left band table, any surviving raw term
automatically satisfies both normal caps. -/
theorem walshMaskedTranslatedPair_caps {R : Type*} [CommRing R] {M k : ℕ}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform R M k) (QL QR : WalshBandBlock M k)
    (hL : QL ∈ good) (hR : QR ∈ good)
    (hgL : goodRestriction (binaryLocatorIndex M k QL) Γ = true)
    (hgR : goodRestriction (binaryLocatorIndex M k QR) Γ = true)
    (normalL normalR signsL signsR : Fin k → Bool) (l r : AlignedRawHalf M k)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (capL capR : ℕ) :
    let s := shiftsL.get i
    let t := shiftsR.get j
    let keep := walshKeepTranslation Γ QL QR shiftsL shiftsR i j capL capR
    alignedRawPairTerm normalL normalR signsL signsR
        (walshGlobalPairRead good Γ Ξ (walshMaskBand (walshTranslatedBand left s t) keep)
          (walshTranslatedBand right s t) QL QR) l r ≠ 0 →
      (alignedNormalRare l.1).card ≤ capL ∧ (alignedNormalRare r.1).card ≤ capR := by
  dsimp only
  intro hnz
  obtain ⟨hl, hr⟩ := alignedRawPairTerm_supported _ _ _ _ _ _ _ hnz
  obtain ⟨a, ha⟩ := (alignedHalfWordEquiv normalL).surjective ⟨l, hl⟩
  obtain ⟨b, hb⟩ := (alignedHalfWordEquiv normalR).surjective ⟨r, hr⟩
  have hal : alignedHalfWords normalL a = l := congrArg Subtype.val ha
  have hbr : alignedHalfWords normalR b = r := congrArg Subtype.val hb
  rw [← hal, ← hbr] at hnz
  simp only [alignedRawPairTerm] at hnz
  split at hnz
  · rw [walshGlobalPairRead_halfWords good Γ Ξ _ _ QL QR hL hR] at hnz
    simp only [walshMaskBand, walshKeepTranslation, decide_eq_true_eq] at hnz
    split_ifs at hnz with hroute
    · have hc := hroute
      rw [← hal, ← hbr]
      constructor
      · apply walshInverseShift_routed_cap Γ QL hgL normalL _ _ shiftsL capL i
        · simpa only [walshRawAddress_normal_halfWords] using hc.1
        · exact (alignedHalfWordEquiv normalL a).property
      · apply walshInverseShift_routed_cap Γ QR hgR normalR _ _ shiftsR capR j
        · simpa only [walshRawAddress_normal_halfWords] using hc.2
        · exact (alignedHalfWordEquiv normalR b).property
    · simp at hnz
  · exact (hnz rfl).elim

def walshKeepRegionalTranslation {M k : ℕ} {Region : Type*}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (QL QR : WalshBandBlock M k)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ) (shifted : (Fin M → Bool) × (Fin M → Bool)) : Bool :=
      decide (routeTranslation shiftsL
        (fun q shift => walshRegionalTranslationGood Γ QL regions sites
          capL (walshVectorEquiv M q) shift) ((walshMiddleShift (shiftsL.get i)).symm shifted.1) = some i.val ∧
        routeTranslation shiftsR
        (fun q shift => walshRegionalTranslationGood Γ QR regions sites
          capR (walshVectorEquiv M q) shift) ((walshMiddleShift (shiftsR.get j)).symm shifted.2) = some j.val)

/-- With the routing test in the left band table, any surviving raw term
automatically satisfies both normal caps. -/
theorem walshMaskedRegionalTranslatedPair_caps {R : Type*} [CommRing R] {M k : ℕ} {Region : Type*}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform R M k) (QL QR : WalshBandBlock M k)
    (hL : QL ∈ good) (hR : QR ∈ good)
    (hgL : goodRestriction (binaryLocatorIndex M k QL) Γ = true)
    (hgR : goodRestriction (binaryLocatorIndex M k QR) Γ = true)
    (normalL normalR signsL signsR : Fin k → Bool) (l r : AlignedRawHalf M k)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ) :
    let s := shiftsL.get i
    let t := shiftsR.get j
    let keep := walshKeepRegionalTranslation Γ QL QR shiftsL shiftsR i j regions sites capL capR
    alignedRawPairTerm normalL normalR signsL signsR
        (walshGlobalPairRead good Γ Ξ (walshMaskBand (walshTranslatedBand left s t) keep)
          (walshTranslatedBand right s t) QL QR) l r ≠ 0 →
      (∀ u ∈ regions, (alignedNormalRare (l.1 ∘ (binaryLocatorIndex M k QL).symm) ∩ sites u).card ≤ capL u) ∧
      (∀ u ∈ regions, (alignedNormalRare (r.1 ∘ (binaryLocatorIndex M k QR).symm) ∩ sites u).card ≤ capR u) := by
  dsimp only
  intro hnz
  obtain ⟨hl, hr⟩ := alignedRawPairTerm_supported _ _ _ _ _ _ _ hnz
  obtain ⟨a, ha⟩ := (alignedHalfWordEquiv normalL).surjective ⟨l, hl⟩
  obtain ⟨b, hb⟩ := (alignedHalfWordEquiv normalR).surjective ⟨r, hr⟩
  have hal : alignedHalfWords normalL a = l := congrArg Subtype.val ha
  have hbr : alignedHalfWords normalR b = r := congrArg Subtype.val hb
  rw [← hal, ← hbr] at hnz
  simp only [alignedRawPairTerm] at hnz
  split at hnz
  · rw [walshGlobalPairRead_halfWords good Γ Ξ _ _ QL QR hL hR] at hnz
    simp only [walshMaskBand, walshKeepRegionalTranslation, decide_eq_true_eq] at hnz
    split_ifs at hnz with hroute
    · have hc := hroute
      rw [← hal, ← hbr]
      constructor
      · apply walshInverseShift_regionalRouted_cap Γ QL hgL normalL _ _ regions sites capL shiftsL i
        · simpa only [walshRawAddress_normal_halfWords] using hc.1
        · exact (alignedHalfWordEquiv normalL a).property
      · apply walshInverseShift_regionalRouted_cap Γ QR hgR normalR _ _ regions sites capR shiftsR j
        · simpa only [walshRawAddress_normal_halfWords] using hc.2
        · exact (alignedHalfWordEquiv normalR b).property
    · simp at hnz
  · exact (hnz rfl).elim

open Classical in
/-- The routed and cropped signed runs recover the scaled physical
component product. The two shift lists must cover the respective half-addresses. -/
theorem walshRoutedRunBatch_correct {R : Type*} [CommRing R] {M k : ℕ}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform R M k) (QL QR : WalshBandBlock M k)
    (hL : QL ∈ good) (hR : QR ∈ good)
    (hgL : binaryLocatorGood (Γ,Ξ) QL = true) (hgR : binaryLocatorGood (Γ,Ξ) QR = true)
    (hrL : goodRestriction (binaryLocatorIndex M k QL) Γ = true)
    (hrR : goodRestriction (binaryLocatorIndex M k QR) Γ = true)
    (normalL normalR aL aR : Fin k → Bool)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (capL capR : ℕ)
    (coverL : ∀ q, ∃ s ∈ shiftsL, binaryTranslationGood (binaryLocatorIndex M k QL) Γ 0
      (walshVectorEquiv M q) capL s = true)
    (coverR : ∀ q, ∃ t ∈ shiftsR, binaryTranslationGood (binaryLocatorIndex M k QR) Γ 0
      (walshVectorEquiv M q) capR t = true) :
    let signsL := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QL)ᵀ *ᵥ walshVectorEquiv k aR)
    let signsR := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QR)ᵀ *ᵥ walshVectorEquiv k aL)
    (∑ i : Fin shiftsL.length, ∑ j : Fin shiftsR.length,
      let left' := walshMaskBand (walshTranslatedBand left (shiftsL.get i) (shiftsR.get j))
        (walshKeepTranslation Γ QL QR shiftsL shiftsR i j capL capR)
      let right' := walshTranslatedBand right (shiftsL.get i) (shiftsR.get j)
      ∑ l, ∑ r, ∑ run ∈ Finset.Icc (-((M+k : ℕ) : ℤ)) (M+k : ℕ),
        if (alignedNormalRare l.1).card ≤ capL ∧ (alignedNormalRare r.1).card ≤ capR ∧
            (alignedOppositeRare l.2).card ≤ capL ∧ (alignedOppositeRare r.2).card ≤ capR then
          walshGlobalPairRunTerm good Γ Ξ (walshTransformBand left') (walshTransformBand right')
            QL QR normalL normalR signsL signsR l r run
        else 0) =
      4^(M+k) * ∑ h, left QL normalL aL h * right QR normalR aR h := by
  dsimp only
  have htransform (band : WalshBandTransform R M k) (s t : Fin M → ZMod 2)
      (keep : ((Fin M → Bool) × (Fin M → Bool)) → Bool) :
      walshTransformBand (walshMaskBand (walshTranslatedBand band s t) keep) =
        walshMaskBand (walshTranslatedBand (walshTransformBand band) s t) keep := by
    funext Q n f h
    by_cases hh : keep h = true <;> simp [walshTransformBand, walshMaskBand, walshTranslatedBand, hh]
  have hshift (s t : Fin M → ZMod 2) :
      walshTransformBand (walshTranslatedBand right s t) =
        walshTranslatedBand (walshTransformBand right) s t := rfl
  simp_rw [walshGlobalPairRunTerm_sum_cropped]
  have hdrop (i : Fin shiftsL.length) (j : Fin shiftsR.length) (l r : AlignedRawHalf M k) :
      let term := alignedRawPairTerm normalL normalR
        ((walshVectorEquiv k).symm ((walshOuterRestriction Ξ QL)ᵀ *ᵥ walshVectorEquiv k aR))
        ((walshVectorEquiv k).symm ((walshOuterRestriction Ξ QR)ᵀ *ᵥ walshVectorEquiv k aL))
        (walshGlobalPairRead good Γ Ξ
          (walshTransformBand (walshMaskBand (walshTranslatedBand left (shiftsL.get i) (shiftsR.get j))
            (walshKeepTranslation Γ QL QR shiftsL shiftsR i j capL capR)))
          (walshTransformBand (walshTranslatedBand right (shiftsL.get i) (shiftsR.get j))) QL QR) l r
      (if (alignedNormalRare l.1).card ≤ capL ∧ (alignedNormalRare r.1).card ≤ capR
        then term else 0) = term := by
    dsimp only
    rw [htransform, hshift]
    split_ifs with hc
    · rfl
    · exact (not_not.mp (fun hnz => hc (walshMaskedTranslatedPair_caps good Γ Ξ _ _
        QL QR hL hR hrL hrR normalL normalR _ _ l r shiftsL shiftsR i j capL capR hnz))).symm
  simp_rw [hdrop, walshGlobalContraction_correct good Γ Ξ _ _ QL QR hL hR hgL hgR]
  simp only [← Finset.mul_sum]
  congr 1
  simpa [walshMaskBand, walshKeepTranslation, ite_mul] using
    (walshTranslatedBand_routed_sum left right QL QR normalL normalR aL aR shiftsL shiftsR
      (fun h shift => binaryTranslationGood (binaryLocatorIndex M k QL) Γ 0
        (walshVectorEquiv M h) capL shift)
      (fun h shift => binaryTranslationGood (binaryLocatorIndex M k QR) Γ 0
        (walshVectorEquiv M h) capR shift)
      coverL coverR)

/-- One translation request for every good block and every physical half-address. -/
def walshTranslationRequests {M k : ℕ} (good : Finset (WalshBandBlock M k)) :
    Finset (WalshBandBlock M k × (Fin M → Bool)) :=
  good ×ˢ Finset.univ

theorem walshTranslationRequests_card {M k : ℕ} (good : Finset (WalshBandBlock M k)) :
    (walshTranslationRequests good).card = good.card * 2^M := by
  simp [walshTranslationRequests]

/-- The same deterministically constructed list serves both operands and
all normal and frequency keys. -/
def walshTranslationList {M k : ℕ} (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (cap requestBits : ℕ) :
    List (Fin M → ZMod 2) :=
  binaryTranslationCover M cap requestBits (walshTranslationRequests good)
    (fun q shift => binaryTranslationGood (binaryLocatorIndex M k q.1) Γ 0
      (walshVectorEquiv M q.2) cap shift)

theorem walshTranslationList_covers {M k : ℕ} (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (cap requestBits : ℕ)
    (hsize : good.card * 2^M < 2^requestBits)
    (hgood : ∀ Q ∈ good, goodRestriction (binaryLocatorIndex M k Q) Γ = true)
    (Q : WalshBandBlock M k) (hQ : Q ∈ good) (address : Fin M → Bool) :
    ∃ s ∈ walshTranslationList good Γ cap requestBits,
      binaryTranslationGood (binaryLocatorIndex M k Q) Γ 0 (walshVectorEquiv M address) cap s = true := by
  exact binaryTranslationCover_complete M cap requestBits (walshTranslationRequests good)
    (by rwa [walshTranslationRequests_card])
    (fun q => binaryLocatorIndex M k q.1) (fun _ => Γ) (fun _ => 0)
    (fun q => walshVectorEquiv M q.2)
    (fun q hq => hgood q.1 (Finset.mem_product.mp hq).1) (Q, address)
    (by simp [walshTranslationRequests, hQ])

theorem walshTranslationList_length {M k : ℕ} (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (cap requestBits : ℕ) :
    (walshTranslationList good Γ cap requestBits).length ≤
      translationCoverRounds (2^M) (binaryBallVolume M cap) requestBits :=
  binaryTranslationCover_length_le _ _ _ _ _

/-- The shared deterministic translation list supplies both coverage
hypotheses in the cropped, routed contraction. -/
theorem walshCoveredRunBatch_correct {R : Type*} [CommRing R] {M k : ℕ}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform R M k) (QL QR : WalshBandBlock M k)
    (hL : QL ∈ good) (hR : QR ∈ good)
    (hgL : binaryLocatorGood (Γ,Ξ) QL = true) (hgR : binaryLocatorGood (Γ,Ξ) QR = true)
    (hgood : ∀ Q ∈ good, goodRestriction (binaryLocatorIndex M k Q) Γ = true)
    (normalL normalR aL aR : Fin k → Bool) (cap requestBits : ℕ)
    (hsize : good.card * 2^M < 2^requestBits) :
    let shiftsL := walshTranslationList good Γ cap requestBits
    let shiftsR := shiftsL
    let signsL := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QL)ᵀ *ᵥ walshVectorEquiv k aR)
    let signsR := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QR)ᵀ *ᵥ walshVectorEquiv k aL)
    (∑ i : Fin shiftsL.length, ∑ j : Fin shiftsR.length,
      let left' := walshMaskBand (walshTranslatedBand left (shiftsL.get i) (shiftsR.get j))
        (walshKeepTranslation Γ QL QR shiftsL shiftsR i j cap cap)
      let right' := walshTranslatedBand right (shiftsL.get i) (shiftsR.get j)
      ∑ l, ∑ r, ∑ run ∈ Finset.Icc (-((M+k : ℕ) : ℤ)) (M+k : ℕ),
        if (alignedNormalRare l.1).card ≤ cap ∧ (alignedNormalRare r.1).card ≤ cap ∧
            (alignedOppositeRare l.2).card ≤ cap ∧ (alignedOppositeRare r.2).card ≤ cap then
          walshGlobalPairRunTerm good Γ Ξ (walshTransformBand left') (walshTransformBand right')
            QL QR normalL normalR signsL signsR l r run
        else 0) =
      4^(M+k) * ∑ h, left QL normalL aL h * right QR normalR aR h :=
  walshRoutedRunBatch_correct good Γ Ξ left right QL QR hL hR hgL hgR
    (hgood QL hL) (hgood QR hR) normalL normalR aL aR _ _ cap cap
    (walshTranslationList_covers good Γ cap requestBits hsize hgood QL hL)
    (walshTranslationList_covers good Γ cap requestBits hsize hgood QR hR)

end APSPResearch

end

/-! ### merged from `WalshButterfly` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open scoped Matrix

/-- Rank a binary word by its explicit base-two digit representation. -/
def walshWordIndex (n : ℕ) : (Fin n → Bool) ≃ Fin (2^n) :=
  (Equiv.arrowCongr (Equiv.refl (Fin n)) finTwoEquiv.symm).trans finFunctionFinEquiv

/-- Embed ranked genuine addresses into a larger Walsh address space. -/
def embedWalshAddress {A H : Type*} {used capacity : ℕ}
    (rank : A ≃ Fin used) (layout : H ≃ Fin capacity) (fit : used ≤ capacity) : A ↪ H where
  toFun a := layout.symm (Fin.castLE fit (rank a))
  inj' := fun _ _ h => rank.injective (Fin.ext
    (congrArg (fun i : Fin capacity => i.val) (layout.symm.injective h)))

/-- Decode the same ranked addresses, returning no input at padding. -/
def decodeWalshAddress {A H : Type*} {used capacity : ℕ}
    (rank : A ≃ Fin used) (layout : H ≃ Fin capacity) (h : H) : Option A :=
  let i := layout h
  if hi : i.val < used then some (rank.symm ⟨i.val,hi⟩) else none

theorem decodeWalshAddress_correct {A H : Type*} {used capacity : ℕ}
    (rank : A ≃ Fin used) (layout : H ≃ Fin capacity) (fit : used ≤ capacity)
    (a : A) (h : H) :
    decodeWalshAddress rank layout h = some a ↔ embedWalshAddress rank layout fit a = h := by
  unfold decodeWalshAddress
  change (if hi : (layout h).val < used then some (rank.symm ⟨(layout h).val,hi⟩) else none) =
      some a ↔ _
  by_cases hi : (layout h).val < used
  · rw [dif_pos hi, Option.some.injEq]
    constructor
    · intro he
      apply layout.injective
      change layout (layout.symm _) = layout h
      rw [Equiv.apply_symm_apply]
      exact Fin.ext (congrArg (fun i : Fin used => i.val) (rank.symm_apply_eq.mp he).symm)
    · intro he
      apply rank.injective
      rw [Equiv.apply_symm_apply]
      apply Fin.ext
      have hh := congrArg layout he
      change layout (layout.symm _) = layout h at hh
      rw [Equiv.apply_symm_apply] at hh
      exact (congrArg Fin.val hh).symm
  · rw [dif_neg hi]
    constructor
    · intro he
      cases he
    · intro he
      have hh := congrArg layout he
      change layout (layout.symm _) = layout h at hh
      rw [Equiv.apply_symm_apply] at hh
      exact (hi ((congrArg Fin.val hh) ▸ (rank a).isLt)).elim

/-- The rare bits on the two sides jointly encode the padded middle index. -/
def walshMiddleLayout (M : ℕ) :
    ((Fin M → Bool) × (Fin M → Bool)) ≃ Fin (2^M * 2^M) :=
  (Equiv.prodCongr (walshWordIndex M) (walshWordIndex M)).trans finProdFinEquiv

/-- Rank a middle coordinate and residue as one contiguous address. -/
def walshMiddleRank {K : Type*} {inner d : ℕ} [NeZero d]
    (rank : K ≃ Fin inner) : (K × ZMod d) ≃ Fin (inner*d) :=
  (Equiv.prodCongr rank (ZMod.finEquiv d).toEquiv.symm).trans finProdFinEquiv

private def walshWordSplit (n : ℕ) : (Fin (n+1) → Bool) ≃ Bool × (Fin n → Bool) where
  toFun f := (f 0, fun i => f i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv f := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  right_inv p := by simp

/-- Materialize both recursive halves once, then combine each pair of entries
by one addition or subtraction. -/
def walshButterfly {R : Type} [CommRing R] :
    (n : ℕ) → ((Fin n → Bool) → R) → Vector R (2^n)
  | 0, input => Vector.ofFn fun p => input ((walshWordIndex 0).symm p)
  | n+1, input =>
    let first := walshButterfly n (fun x => input (Fin.cons false x))
    let second := walshButterfly n (fun x => input (Fin.cons true x))
    Vector.ofFn fun p =>
      let word := (walshWordIndex (n+1)).symm p
      let tail := walshWordIndex n (fun i => word i.succ)
      if word 0 then first.get tail - second.get tail
      else first.get tail + second.get tail

private theorem binaryWalsh_cons {R : Type} [CommRing R] {n : ℕ}
    (b : Bool) (x : Fin n → Bool) (p : Fin (n+1) → Bool) :
    (binaryWalsh (Fin.cons b x) p : R) =
      (if b && p 0 then -1 else 1) * binaryWalsh x (fun i => p i.succ) := by
  simp [binaryWalsh, Fin.prod_univ_succ]

theorem walshButterfly_get {R : Type} [CommRing R] (n : ℕ)
    (input : (Fin n → Bool) → R) (p : Fin n → Bool) :
    (walshButterfly n input).get (walshWordIndex n p) = ∑ x, binaryWalsh x p * input x := by
  induction n with
  | zero =>
    simp only [walshButterfly, alignedVector_get_ofFn, Equiv.symm_apply_apply]
    rw [Fintype.sum_unique]
    simp [binaryWalsh]
    exact congrArg input (Subsingleton.elim _ _)
  | succ n ih =>
    simp only [walshButterfly, alignedVector_get_ofFn, Equiv.symm_apply_apply, ih]
    let f (x : Fin (n+1) → Bool) := (binaryWalsh x p : R) * input x
    have hsum : (∑ x : Bool × (Fin n → Bool), f ((walshWordSplit n).symm x)) = ∑ x, f x :=
      Equiv.sum_comp (walshWordSplit n).symm f
    change _ = ∑ x, f x
    rw [← hsum, Fintype.sum_prod_type, Fintype.sum_bool]
    cases hp : p 0 <;>
      simp [f, walshWordSplit, binaryWalsh_cons, hp, Finset.sum_neg_distrib, sub_eq_add_neg, add_comm]

/-- Count the additions and subtractions in the butterfly, excluding input
loads and indexing. -/
def walshButterflyArithmetic : ℕ → ℕ
  | 0 => 0
  | n+1 => 2 * walshButterflyArithmetic n + 2^(n+1)

theorem walshButterflyArithmetic_eq (n : ℕ) :
    walshButterflyArithmetic n = n * 2^n := by
  induction n with
  | zero => simp [walshButterflyArithmetic]
  | succ n ih => rw [walshButterflyArithmetic, ih, pow_succ]; ring

/-- Every integer butterfly output is bounded by the number of input
coefficients times their maximum magnitude. The same bound applies at
each recursive level with its own depth. -/
theorem walshButterfly_natAbs_le (n : ℕ) (input : (Fin n → Bool) → ℤ) (U : ℕ)
    (hinput : ∀ x, (input x).natAbs ≤ U) (p : Fin (2^n)) :
    ((walshButterfly n input).get p).natAbs ≤ 2^n * U := by
  induction n with
  | zero =>
    simp only [walshButterfly, alignedVector_get_ofFn, pow_zero, one_mul]
    exact hinput _
  | succ n ih =>
    simp only [walshButterfly, alignedVector_get_ofFn]
    let word := (walshWordIndex (n+1)).symm p
    let tail := walshWordIndex n (fun i => word i.succ)
    let a := (walshButterfly n (fun x => input (Fin.cons false x))).get tail
    let b := (walshButterfly n (fun x => input (Fin.cons true x))).get tail
    change (if word 0 then a-b else a+b).natAbs ≤ _
    have ha : a.natAbs ≤ 2^n * U := ih _ (fun x => hinput (Fin.cons false x)) tail
    have hb : b.natAbs ≤ 2^n * U := ih _ (fun x => hinput (Fin.cons true x)) tail
    have hsum : a.natAbs + b.natAbs ≤ 2^(n+1)*U := by
      rw [pow_succ, Nat.mul_assoc, Nat.mul_comm 2 U, ← Nat.mul_assoc, Nat.mul_two]
      exact Nat.add_le_add ha hb
    split
    · exact (Int.natAbs_sub_le a b).trans hsum
    · exact (Int.natAbs_add_le a b).trans hsum

theorem walshButterfly_signed_word (n : ℕ) (input : (Fin n → Bool) → ℤ) (U : ℕ)
    (hinput : ∀ x, (input x).natAbs ≤ U) (p : Fin (2^n)) :
    let w := (n+(Nat.log 2 U).succ).succ
    let x := (walshButterfly n input).get p
    (BitVec.ofInt w x).toInt = x := by
  dsimp only
  let x := (walshButterfly n input).get p
  have hlt : x.natAbs < 2^(n+(Nat.log 2 U).succ) := by
    rw [pow_add]
    exact (walshButterfly_natAbs_le n input U hinput p).trans_lt
      (Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self (by decide) U) (by positivity))
  have habs : |x| < (2 : ℤ)^(n+(Nat.log 2 U).succ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hlt
  apply BitVec.toInt_ofInt_eq_self (Nat.succ_pos _)
  all_goals rw [Nat.succ_sub_one]
  · exact (abs_lt.mp habs).1.le
  · exact (abs_lt.mp habs).2

/-- Middle addresses have two binary words. The transform for each address
is stored separately, so all requests can reuse it. -/
def walshMiddleIndex (M : ℕ) :
    ((Fin M → Bool) × (Fin M → Bool)) ≃ Fin (2^M * 2^M) :=
  (Equiv.prodCongr (walshWordIndex M) (walshWordIndex M)).trans finProdFinEquiv

def walshOperandTable {R : Type} [CommRing R] (M k : ℕ)
    (operand : ((Fin M → Bool) × (Fin M → Bool)) → (Fin k → Bool) → R) :
    Vector (Vector R (2^k)) (2^M * 2^M) :=
  Vector.ofFn fun i => walshButterfly k (operand ((walshMiddleIndex M).symm i))

theorem walshOperandTable_get {R : Type} [CommRing R] (M k : ℕ)
    (operand : ((Fin M → Bool) × (Fin M → Bool)) → (Fin k → Bool) → R)
    (h : (Fin M → Bool) × (Fin M → Bool)) (p : Fin k → Bool) :
    ((walshOperandTable M k operand).get (walshMiddleIndex M h)).get (walshWordIndex k p) =
      ∑ x, binaryWalsh x p * operand h x := by
  simp only [walshOperandTable, alignedVector_get_ofFn, Equiv.symm_apply_apply, walshButterfly_get]

/-- Store a Walsh table for each normal address of each allocated block.
The number of allocated blocks is supplied by the band layout. -/
def walshBandTables {R : Type} [CommRing R] (blocks M k : ℕ)
    (input : Fin blocks → (Fin k → Bool) →
      ((Fin M → Bool) × (Fin M → Bool)) → (Fin k → Bool) → R) :
    Vector (Vector (Vector (Vector R (2^k)) (2^M * 2^M)) (2^k)) blocks :=
  Vector.ofFn fun block =>
    Vector.ofFn fun normal =>
      walshOperandTable M k (input block ((walshWordIndex k).symm normal))

theorem walshBandTables_get {R : Type} [CommRing R] (blocks M k : ℕ)
    (input : Fin blocks → (Fin k → Bool) →
      ((Fin M → Bool) × (Fin M → Bool)) → (Fin k → Bool) → R)
    (block : Fin blocks) (normal freq : Fin k → Bool)
    (h : (Fin M → Bool) × (Fin M → Bool)) :
    ((((walshBandTables blocks M k input).get block).get (walshWordIndex k normal)).get
      (walshMiddleIndex M h)).get (walshWordIndex k freq) =
        ∑ b, binaryWalsh b freq * input block normal h b := by
  simp only [walshBandTables, alignedVector_get_ofFn, Equiv.symm_apply_apply, walshOperandTable_get]

/-- Store the first accepted shift once for each address of a block. -/
def walshRegionalRouteTable {M k : ℕ} {Region : Type*}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : WalshBandBlock M k)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ)
    (shifts : List (Fin M → ZMod 2)) : Vector (Option ℕ) (2^M) :=
  Vector.ofFn fun i =>
    (APSP.PriceCertificate.routeTranslationWithWork (walshRegionalTranslationGoodWithWork Γ Q regions sites cap
      (walshVectorEquiv M ((walshWordIndex M).symm i))) shifts).1

theorem walshRegionalRouteTable_get {M k : ℕ} {Region : Type*}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : WalshBandBlock M k)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ)
    (shifts : List (Fin M → ZMod 2)) (h : Fin M → Bool) :
    (walshRegionalRouteTable Γ Q regions sites cap shifts).get (walshWordIndex M h) =
      APSP.PriceCertificate.routeTranslation shifts
        (fun q shift => walshRegionalTranslationGood Γ Q regions sites cap
          (walshVectorEquiv M q) shift) h := by
  simp only [walshRegionalRouteTable, alignedVector_get_ofFn, Equiv.symm_apply_apply]
  exact (walshRegionalRouteWithWork_spec Γ Q regions sites cap (walshVectorEquiv M h) shifts).1

/-- The mask for one translated band reads two cached source routes. -/
def walshCachedTranslationMask {M : ℕ}
    (routesL routesR : Vector (Option ℕ) (2^M))
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (h : (Fin M → Bool) × (Fin M → Bool)) : Bool :=
  decide (routesL.get (walshWordIndex M ((walshMiddleShift (shiftsL.get i)).symm h.1)) = some i.val ∧
    routesR.get (walshWordIndex M ((walshMiddleShift (shiftsR.get j)).symm h.2)) = some j.val)

theorem walshCachedTranslationMask_correct {M k : ℕ} {Region : Type*}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (QL QR : WalshBandBlock M k)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ) :
    walshCachedTranslationMask (walshRegionalRouteTable Γ QL regions sites capL shiftsL)
      (walshRegionalRouteTable Γ QR regions sites capR shiftsR) shiftsL shiftsR i j =
        walshKeepRegionalTranslation Γ QL QR shiftsL shiftsR i j regions sites capL capR := by
  funext h
  simp only [walshCachedTranslationMask, walshRegionalRouteTable_get, walshKeepRegionalTranslation]

/-- Materialize the translated and masked Walsh operand at one block.
Route lookups use the cached source addresses for every normal row. -/
def walshCachedRegionalOperandTable {R : Type} [CommRing R] {M k : ℕ}
    (band : WalshBandTransform R M k) (Q : WalshBandBlock M k)
    (routesL routesR : Vector (Option ℕ) (2^M))
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length) :
    Vector (Vector (Vector R (2^k)) (2^M * 2^M)) (2^k) :=
  let masked := walshMaskBand (walshTranslatedBand band (shiftsL.get i) (shiftsR.get j))
    (walshCachedTranslationMask routesL routesR shiftsL shiftsR i j)
  Vector.ofFn fun normal =>
    walshOperandTable M k (fun h freq => masked Q ((walshWordIndex k).symm normal) freq h)

theorem walshCachedRegionalOperandTable_get {R : Type} [CommRing R] {M k : ℕ}
    {Region : Type*} (band : WalshBandTransform R M k)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q QL QR : WalshBandBlock M k)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ)
    (normal freq : Fin k → Bool) (h : (Fin M → Bool) × (Fin M → Bool)) :
    let routesL := walshRegionalRouteTable Γ QL regions sites capL shiftsL
    let routesR := walshRegionalRouteTable Γ QR regions sites capR shiftsR
    (((walshCachedRegionalOperandTable band Q routesL routesR shiftsL shiftsR i j).get
      (walshWordIndex k normal)).get (walshMiddleIndex M h)).get (walshWordIndex k freq) =
      walshTransformBand
        (walshMaskBand (walshTranslatedBand band (shiftsL.get i) (shiftsR.get j))
          (walshKeepRegionalTranslation Γ QL QR shiftsL shiftsR i j regions sites capL capR))
        Q normal freq h := by
  simp only [walshCachedRegionalOperandTable, alignedVector_get_ofFn, Equiv.symm_apply_apply,
    walshOperandTable_get, walshCachedTranslationMask_correct, walshTransformBand]

/-- The existing cached operand table can implement either source-local
gate. A constant accepted route on the other axis leaves that axis free. -/
theorem walshCachedRegionalOperandTable_sourceGated_get
    {R : Type} [CommRing R] {M k : ℕ} {Region : Type*}
    (right : Bool) (band : WalshBandTransform R M k)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : WalshBandBlock M k)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ)
    (normal freq : Fin k → Bool) (h : (Fin M → Bool) × (Fin M → Bool)) :
    let routesL := if right then Vector.ofFn (fun _ : Fin (2^M) => some i.val)
      else walshRegionalRouteTable Γ Q regions sites cap shiftsL
    let routesR := if right then walshRegionalRouteTable Γ Q regions sites cap shiftsR
      else Vector.ofFn (fun _ : Fin (2^M) => some j.val)
    (((walshCachedRegionalOperandTable band Q routesL routesR shiftsL shiftsR i j).get
      (walshWordIndex k normal)).get (walshMiddleIndex M h)).get (walshWordIndex k freq) =
      walshRegionalSourceGatedBand right band Γ shiftsL shiftsR i j regions sites cap Q normal freq h := by
  cases right <;>
    simp [walshCachedRegionalOperandTable, alignedVector_get_ofFn, walshOperandTable_get,
      walshRegionalSourceGatedBand, walshCachedTranslationMask, walshRegionalRouteTable_get,
      walshMaskBand, walshMaskBandByBlock, walshTransformBand, walshTranslatedBand,
      Finset.sum_ite_irrel]

/-- Read materialized block tables using the indices expected by the
global operand encoder. The table family can be shared across lookups. -/
def walshIndexedOperandBand {R : Type} {M k : ℕ}
    (tables : WalshBandBlock M k →
      Vector (Vector (Vector R (2^k)) (2^M * 2^M)) (2^k)) : WalshBandTransform R M k :=
  fun Q normal freq h => (((tables Q).get (walshWordIndex k normal)).get
    (walshMiddleIndex M h)).get (walshWordIndex k freq)

theorem walshIndexedCachedRegionalBand_correct {R : Type} [CommRing R] {M k : ℕ}
    {Region : Type*} (band : WalshBandTransform R M k)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (QL QR : WalshBandBlock M k)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ) :
    let routesL := walshRegionalRouteTable Γ QL regions sites capL shiftsL
    let routesR := walshRegionalRouteTable Γ QR regions sites capR shiftsR
    walshIndexedOperandBand
      (fun Q => walshCachedRegionalOperandTable band Q routesL routesR shiftsL shiftsR i j) =
      walshTransformBand
        (walshMaskBand (walshTranslatedBand band (shiftsL.get i) (shiftsR.get j))
          (walshKeepRegionalTranslation Γ QL QR shiftsL shiftsR i j regions sites capL capR)) := by
  funext Q normal freq h
  exact walshCachedRegionalOperandTable_get band Γ Q QL QR shiftsL shiftsR i j
    regions sites capL capR normal freq h

/-- Allocate the cached operand tables in block slots and read them
through the catalog lookup supplied by the band layout. -/
def walshCachedRegionalCatalogBand {R : Type} [CommRing R] {M k blocks : ℕ}
    (band : WalshBandTransform R M k) (block : Fin blocks → WalshBandBlock M k)
    (slot : WalshBandBlock M k → Option (Fin blocks))
    (routesL routesR : Vector (Option ℕ) (2^M))
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length) :
    WalshBandTransform R M k :=
  let stored := Vector.ofFn fun u =>
    walshCachedRegionalOperandTable band (block u) routesL routesR shiftsL shiftsR i j
  fun Q normal freq h =>
    match slot Q with
    | none => 0
    | some u => ((((stored.get u).get (walshWordIndex k normal)).get
      (walshMiddleIndex M h)).get (walshWordIndex k freq))

theorem walshCachedRegionalCatalogOperand_correct {R : Type} [CommRing R] {M k blocks : ℕ}
    {Region : Type*} (reverseMiddle : Bool) (good : Finset (WalshBandBlock M k))
    (band : WalshBandTransform R M k) (block : Fin blocks → WalshBandBlock M k)
    (slot : WalshBandBlock M k → Option (Fin blocks))
    (hslot : ∀ Q ∈ good, ∃ u, slot Q = some u ∧ block u = Q)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (QL QR : WalshBandBlock M k)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ)
    (run : ℤ) (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3) :
    let routesL := walshRegionalRouteTable Γ QL regions sites capL shiftsL
    let routesR := walshRegionalRouteTable Γ QR regions sites capR shiftsR
    walshGlobalOperand reverseMiddle good Γ Ξ
      (walshCachedRegionalCatalogBand band block slot routesL routesR shiftsL shiftsR i j)
      run normal opposite =
    walshGlobalOperand reverseMiddle good Γ Ξ
      (walshTransformBand
        (walshMaskBand (walshTranslatedBand band (shiftsL.get i) (shiftsR.get j))
          (walshKeepRegionalTranslation Γ QL QR shiftsL shiftsR i j regions sites capL capR)))
      run normal opposite := by
  dsimp only
  apply walshGlobalOperand_congr_on
  intro Q hQ
  obtain ⟨u, hu, hblock⟩ := hslot Q hQ
  funext n f h
  simp only [walshCachedRegionalCatalogBand, hu, alignedVector_get_ofFn, hblock]
  exact walshCachedRegionalOperandTable_get band Γ Q QL QR shiftsL shiftsR i j
    regions sites capL capR n f h

/-- Arithmetic charge for the independent butterfly transforms in one band. -/
theorem walshBandTables_arithmetic (blocks M k : ℕ) :
    blocks * 2^k * (2^M * 2^M) * walshButterflyArithmetic k =
      blocks * k * 2^(2*M+2*k) := by
  rw [walshButterflyArithmetic_eq, pow_add, Nat.mul_comm 2 M, Nat.mul_comm 2 k,
    pow_mul (2 : ℕ) M 2, pow_mul (2 : ℕ) k 2]
  simp only [pow_two]
  ring

/-- The integer-ring Walsh design can reuse materialized operand transforms
at both of its frequency locators. -/
def walshButterflyMatrixContraction {R : Type} [CommRing R] {M k : ℕ}
    (normalL normalR aL aR : Fin k → Bool)
    (ΓL ΓR : Matrix (Fin M) (Fin M) (ZMod 2)) (ΞL ΞR : Matrix (Fin k) (Fin k) (ZMod 2))
    (left right : ((Fin M → Bool) × (Fin M → Bool)) → (Fin k → Bool) → R) : R :=
  let leftTable := walshOperandTable M k left
  let rightTable := walshOperandTable M k right
  let locate {n : ℕ} (G : Matrix (Fin n) (Fin n) (ZMod 2)) (p : Fin n → Bool) :=
    (walshVectorEquiv n).symm (G *ᵥ walshVectorEquiv n p)
  let middle (h : (Fin M → Bool) × (Fin M → Bool)) := (locate ΓL h.1, locate ΓR h.2)
  let freqL := locate ΞR
  let freqR := locate ΞL
  let signsL := (walshVectorEquiv k).symm (ΞLᵀ *ᵥ walshVectorEquiv k aR)
  let signsR := (walshVectorEquiv k).symm (ΞRᵀ *ᵥ walshVectorEquiv k aL)
  ∑ l, ∑ r, alignedRawPairTerm normalL normalR signsL signsR (fun l r =>
    let h := walshMiddleIndex M (middle (alignedRareBits l, alignedRareBits r))
    (leftTable.get h).get (walshWordIndex k (freqL (alignedFrequencyBits r))) *
      (rightTable.get h).get (walshWordIndex k (freqR (alignedFrequencyBits l)))) l r

theorem walshButterflyMatrixContraction_eq {R : Type} [CommRing R] {M k : ℕ}
    (normalL normalR aL aR : Fin k → Bool)
    (ΓL ΓR : Matrix (Fin M) (Fin M) (ZMod 2)) (ΞL ΞR : Matrix (Fin k) (Fin k) (ZMod 2))
    (hΓL : IsUnit ΓL) (hΓR : IsUnit ΓR) (hΞL : IsUnit ΞL) (hΞR : IsUnit ΞR)
    (left right : ((Fin M → Bool) × (Fin M → Bool)) → (Fin k → Bool) → R) :
    walshButterflyMatrixContraction normalL normalR aL aR ΓL ΓR ΞL ΞR left right =
      4^(M+k) * ∑ h : (Fin M → Bool) × (Fin M → Bool), left h aL * right h aR := by
  unfold walshButterflyMatrixContraction
  simp only [walshOperandTable_get]
  exact alignedRawMatrixContraction normalL normalR aL aR ΓL ΓR ΞL ΞR hΓL hΓR hΞL hΞR left right

private theorem cyclicWalshScale_cancel {q : ℕ} (P : AddMonoidAlgebra ℤ (ZMod q))
    (t : ZMod q) (a : ℕ) (ha : 0 < a) :
    ((a : AddMonoidAlgebra ℤ (ZMod q)) * P).coeff t / (a : ℤ) = P.coeff t := by
  rw [← nsmul_eq_mul, AddMonoidAlgebra.coeff_smul_apply, nsmul_eq_mul]
  exact Int.mul_ediv_cancel_left _ (by exact_mod_cast ha.ne')

theorem cyclicWalshButterflyMatrix_readout {I J K : Type} {M k : ℕ}
    (block : Finset K) (A : I → K → ℤ) (B : K → J → ℤ) (T : I → J → ℤ)
    (d q width height : ℕ) [NeZero d] [NeZero q] (hw : 0 < width)
    (fit : d ≤ height*width) (coprime : Nat.Coprime d q)
    (e : (block × ZMod d) ↪ ((Fin M → Bool) × (Fin M → Bool)))
    (decodeMiddle : ((Fin M → Bool) × (Fin M → Bool)) → Option (block × ZMod d))
    (hmid : ∀ t u, decodeMiddle u = some t ↔ e t = u)
    (row : (Fin k → Bool) → Option (I × Fin width))
    (col : (Fin k → Bool) → Option (J × Fin height))
    (i : I) (j : J) (normalL normalR aL aR : Fin k → Bool)
    (haL : row aL = some (cyclicRequestPosition T d width height hw fit i j).1)
    (haR : col aR = some (cyclicRequestPosition T d width height hw fit i j).2)
    (ΓL ΓR : Matrix (Fin M) (Fin M) (ZMod 2)) (ΞL ΞR : Matrix (Fin k) (Fin k) (ZMod 2))
    (hΓL : IsUnit ΓL) (hΓR : IsUnit ΓR) (hΞL : IsUnit ΞL) (hΞR : IsUnit ΞR) :
    (walshButterflyMatrixContraction normalL normalR aL aR ΓL ΓR ΞL ΞR
      (cyclicWalshLeftOperand block A d q width decodeMiddle row)
      (cyclicWalshRightOperand block B d q width height decodeMiddle col)).coeff (T i j : ZMod q) /
        (4 : ℤ)^(M+k) =
      (totalWitnessCount block (fun s => A i s+B s j-T i j) (d*q) : ℤ) := by
  rw [walshButterflyMatrixContraction_eq normalL normalR aL aR ΓL ΓR ΞL ΞR hΓL hΓR hΞL hΞR]
  simp only [← Nat.cast_ofNat (R := AddMonoidAlgebra ℤ (ZMod q)) (n := 4),
    ← Nat.cast_ofNat (R := ℤ) (n := 4), ← Nat.cast_pow]
  rw [cyclicWalshScale_cancel _ _ _ (by positivity)]
  exact cyclicWalshOperands_readout block A B T d q width height hw fit coprime e decodeMiddle hmid
    row col i j aL aR haL haR

/-- Run the scalar butterfly at the packed full-fold addresses. The
three capacity inequalities are the only address-padding premises. -/
theorem packedFullFoldWalshButterfly_readout {I J K : Type} {M k inner rows cols : ℕ}
    (block : Finset K) (A : I → K → ℤ) (B : K → J → ℤ) (T : I → J → ℤ)
    (d width height : ℕ) [NeZero d] (hw : 0 < width) (fit : d ≤ height*width)
    (rankMiddle : block ≃ Fin inner) (rankRow : (I × Fin width) ≃ Fin rows)
    (rankCol : (J × Fin height) ≃ Fin cols)
    (fitMiddle : inner*d ≤ 2^M * 2^M) (fitRow : rows ≤ 2^k) (fitCol : cols ≤ 2^k)
    (i : I) (j : J) (normalL normalR : Fin k → Bool)
    (ΓL ΓR : Matrix (Fin M) (Fin M) (ZMod 2)) (ΞL ΞR : Matrix (Fin k) (Fin k) (ZMod 2))
    (hΓL : IsUnit ΓL) (hΓR : IsUnit ΓR) (hΞL : IsUnit ΞL) (hΞR : IsUnit ΞR) :
    let middle := decodeWalshAddress (walshMiddleRank rankMiddle) (walshMiddleLayout M)
    let row := decodeWalshAddress rankRow (walshWordIndex k)
    let col := decodeWalshAddress rankCol (walshWordIndex k)
    let pos := cyclicRequestPosition T d width height hw fit i j
    let aL := embedWalshAddress rankRow (walshWordIndex k) fitRow pos.1
    let aR := embedWalshAddress rankCol (walshWordIndex k) fitCol pos.2
    walshButterflyMatrixContraction normalL normalR aL aR ΓL ΓR ΞL ΞR
      (fullFoldWalshLeftOperand block A d width middle row)
      (fullFoldWalshRightOperand block B d width height middle col) =
        (4 : ℤ)^(M+k) * totalWitnessCount block (fun h => A i h+B h j-T i j) d := by
  intro middle row col pos aL aR
  rw [walshButterflyMatrixContraction_eq normalL normalR aL aR ΓL ΓR ΞL ΞR hΓL hΓR hΞL hΞR]
  simp_rw [fullFoldWalshLeftOperand_eq_coeff, fullFoldWalshRightOperand_eq_coeff]
  rw [fullFoldWalshOperands_readout block A B T d width height hw fit
    (embedWalshAddress (walshMiddleRank rankMiddle) (walshMiddleLayout M) fitMiddle) middle
    (decodeWalshAddress_correct _ _ fitMiddle) row col i j aL aR
    ((decodeWalshAddress_correct rankRow (walshWordIndex k) fitRow pos.1 aL).2 rfl)
    ((decodeWalshAddress_correct rankCol (walshWordIndex k) fitCol pos.2 aR).2 rfl)]

/-- Rank middle vertices by their offset from the start of the block.
The last block is truncated at `n`, and a block past `n` is empty. -/
def blockMajorMiddleRank (n blockSize block : ℕ) :
    ((Finset.range n).filter
      (fun k => block*blockSize ≤ k ∧ k < (block+1)*blockSize) : Finset ℕ) ≃
      Fin (min blockSize (n-block*blockSize)) := by
  let first := block*blockSize
  let count := min blockSize (n-first)
  have hend : (block+1)*blockSize = first+blockSize := by
    simp [first, Nat.add_mul]
  have interval (k : ℕ) :
      k ∈ (Finset.range n).filter (fun k => block*blockSize ≤ k ∧ k < (block+1)*blockSize) ↔
        first ≤ k ∧ k-first < count := by
    simp only [Finset.mem_filter, Finset.mem_range, hend, count, lt_min_iff]
    change k < n ∧ first ≤ k ∧ k < first+blockSize ↔
      first ≤ k ∧ k-first < blockSize ∧ k-first < n-first
    omega
  refine ⟨fun k => ⟨k.val-first, ((interval k.val).1 k.property).2⟩,
    fun a => ⟨first+a.val, (interval _).2 ⟨by omega, by
      have ha : a.val < count := a.isLt
      omega⟩⟩, ?_, ?_⟩
  · intro k
    apply Subtype.ext
    have hk := ((interval k.val).1 k.property).1
    change first + (k.val-first) = k.val
    omega
  · intro a
    apply Fin.ext
    change first + a.val - first = a.val
    omega

/-- A single padded shape serves all blocks and all positive trial
moduli bounded by the schedule's largest modulus. -/
def fullFoldAddressShape (n blockSize maxModulus : ℕ) : ℕ × ℕ × ℕ :=
  let side := rationalPowerBlockSize maxModulus 1 2
  (side, Nat.clog 4 (blockSize*maxModulus), Nat.clog 2 (n*side))

theorem fullFoldAddressShape_fits (n blockSize maxModulus inner d : ℕ)
    (hmax : 0 < maxModulus) (hin : inner ≤ blockSize) (hd : d ≤ maxModulus) :
    let (side, M, k) := fullFoldAddressShape n blockSize maxModulus
    0 < side ∧ d ≤ side*side ∧ inner*d ≤ 2^M*2^M ∧ n*side ≤ 2^k := by
  dsimp only [fullFoldAddressShape]
  let side := rationalPowerBlockSize maxModulus 1 2
  let M := Nat.clog 4 (blockSize*maxModulus)
  let k := Nat.clog 2 (n*side)
  have hside : 0 < side := Nat.succ_pos _
  have hsquare : maxModulus ≤ side*side := by
    have hh := Nat.lt_pow_nthRoot_add_one (by decide : (2 : ℕ) ≠ 0) (maxModulus-1)
    change maxModulus-1 < (Nat.nthRoot 2 (maxModulus-1)+1)^2 at hh
    have hb : maxModulus ≤ (Nat.nthRoot 2 (maxModulus-1)+1)^2 := by omega
    simpa [side, rationalPowerBlockSize, pow_two] using hb
  have hmiddle : blockSize*maxModulus ≤ 2^M*2^M := by
    have hh := Nat.le_pow_clog (by decide : 1 < (4 : ℕ)) (blockSize*maxModulus)
    change _ ≤ 4^M at hh
    rwa [show 4^M = 2^M*2^M from (mul_pow (2 : ℕ) 2 M)] at hh
  exact ⟨hside, hd.trans hsquare, (Nat.mul_le_mul hin hd).trans hmiddle,
    Nat.le_pow_clog (by decide) (n*side)⟩

private theorem roundedAddressPower_lt {base n : ℕ} (hb : 1 < base) (hn : 0 < n) :
    base^Nat.clog base n < base*n := by
  by_cases h : 1 < n
  · have hp : 0 < Nat.clog base n :=
      (Nat.lt_clog_iff_pow_lt hb).2 (by simpa using h)
    have hpred := Nat.pow_pred_clog_lt_self hb h
    have he : Nat.clog base n = Nat.clog base n - 1 + 1 := by omega
    calc
      _ = base^(Nat.clog base n - 1)*base :=
        (congrArg (fun k : ℕ => base^k) he).trans (pow_succ base _)
      _ < _ := by
        rw [Nat.mul_comm base n]
        exact Nat.mul_lt_mul_of_pos_right (by simpa only [Nat.pred_eq_sub_one] using hpred) (by omega)
  · have he : n = 1 := by omega
    simpa [he] using hb

/-- Power-of-two outer padding and power-of-four middle padding cost
only fixed multiplicative factors in the corresponding volumes. -/
theorem fullFoldAddressShape_overhead (n blockSize maxModulus : ℕ)
    (hn : 0 < n) (hs : 0 < blockSize) (hd : 0 < maxModulus) :
    let (side, M, k) := fullFoldAddressShape n blockSize maxModulus
    (side : ℝ) < (maxModulus : ℝ)^((1 : ℝ)/2)+1 ∧
      2^k < 2*(n*side) ∧ 4^M < 4*(blockSize*maxModulus) := by
  dsimp only [fullFoldAddressShape]
  refine ⟨?_, roundedAddressPower_lt (by decide) (Nat.mul_pos hn (Nat.succ_pos _)),
    roundedAddressPower_lt (by decide) (Nat.mul_pos hs hd)⟩
  simpa only [Nat.cast_one, Nat.cast_ofNat] using
    (rationalPowerBlockSize_rounding maxModulus 1 2 hd (by decide)).2

/-- The concrete ranks for a block-major trial discharge all the packed
address capacities with the common shape. -/
theorem blockMajorPackedWalsh_readout (n blockSize maxModulus d blockId : ℕ)
    [NeZero d] (hmax : 0 < maxModulus) (hd : d ≤ maxModulus)
    (A : Fin n → ℕ → ℤ) (B : ℕ → Fin n → ℤ) (T : Fin n → Fin n → ℤ)
    (i j : Fin n) :
    let shape := fullFoldAddressShape n blockSize maxModulus
    let side := shape.1
    let M := shape.2.1
    let k := shape.2.2
    ∀ (normalL normalR : Fin k → Bool)
      (ΓL ΓR : Matrix (Fin M) (Fin M) (ZMod 2)) (ΞL ΞR : Matrix (Fin k) (Fin k) (ZMod 2))
      (hΓL : IsUnit ΓL) (hΓR : IsUnit ΓR) (hΞL : IsUnit ΞL) (hΞR : IsUnit ΞR),
    let hfit := fullFoldAddressShape_fits n blockSize maxModulus
      (min blockSize (n-blockId*blockSize)) d hmax (min_le_left _ _) hd
    let block := (Finset.range n).filter fun v =>
      blockId*blockSize ≤ v ∧ v < (blockId+1)*blockSize
    let middle := decodeWalshAddress (walshMiddleRank (blockMajorMiddleRank n blockSize blockId))
      (walshMiddleLayout M)
    let outer := decodeWalshAddress (finProdFinEquiv : Fin n × Fin side ≃ Fin (n*side))
      (walshWordIndex k)
    let pos := cyclicRequestPosition T d side side hfit.1 hfit.2.1 i j
    let aL := embedWalshAddress finProdFinEquiv (walshWordIndex k) hfit.2.2.2 pos.1
    let aR := embedWalshAddress finProdFinEquiv (walshWordIndex k) hfit.2.2.2 pos.2
    walshButterflyMatrixContraction normalL normalR aL aR ΓL ΓR ΞL ΞR
      (fullFoldWalshLeftOperand block A d side middle outer)
      (fullFoldWalshRightOperand block B d side side middle outer) =
        (4 : ℤ)^(M+k) * totalWitnessCount block (fun v => A i v+B v j-T i j) d := by
  intro shape side M k normalL normalR ΓL ΓR ΞL ΞR hΓL hΓR hΞL hΞR hfit block middle outer pos aL aR
  exact packedFullFoldWalshButterfly_readout block A B T d _ _ hfit.1 hfit.2.1
    (blockMajorMiddleRank n blockSize blockId) finProdFinEquiv finProdFinEquiv
    hfit.2.2.1 hfit.2.2.2 hfit.2.2.2 i j normalL normalR ΓL ΓR ΞL ΞR hΓL hΓR hΞL hΞR

/-- Prepare only the good-set blocks belonging to this physical band.
The layout supplies the enumeration used to store and retrieve those blocks. -/
def walshPrepareGoodBand {R : Type} [CommRing R] {M k : ℕ}
    (good : Finset (WalshBandBlock M k)) (e : Fin good.card ≃ good)
    (source : WalshBandTransform R M k) : WalshBandTransform R M k :=
  let table := walshBandTables good.card M k (fun b normal h a => source (e b).val normal a h)
  fun Q normal freq h =>
    if hQ : Q ∈ good then
      (((table.get (e.symm ⟨Q,hQ⟩)).get (walshWordIndex k normal)).get
        (walshMiddleIndex M h)).get (walshWordIndex k freq)
    else 0

theorem walshPrepareGoodBand_get {R : Type} [CommRing R] {M k : ℕ}
    (good : Finset (WalshBandBlock M k)) (e : Fin good.card ≃ good)
    (source : WalshBandTransform R M k) (Q : WalshBandBlock M k) (hQ : Q ∈ good)
    (normal freq : Fin k → Bool) (h : (Fin M → Bool) × (Fin M → Bool)) :
    walshPrepareGoodBand good e source Q normal freq h =
      walshTransformBand source Q normal freq h := by
  simp only [walshPrepareGoodBand, dif_pos hQ, walshBandTables_get,
    Equiv.apply_symm_apply, walshTransformBand]

theorem walshGlobalRead_prepared {R : Type} [CommRing R] {M k : ℕ}
    (reverseMiddle : Bool) (good : Finset (WalshBandBlock M k)) (e : Fin good.card ≃ good)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (source : WalshBandTransform R M k)
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3) :
    walshGlobalRead reverseMiddle good Γ Ξ (walshPrepareGoodBand good e source) normal opposite =
      walshGlobalRead reverseMiddle good Γ Ξ (walshTransformBand source) normal opposite := by
  unfold walshGlobalRead
  split
  · rename_i hc
    by_cases hQ : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good
    · simp only [hQ, ite_true, walshPrepareGoodBand_get good e source _ hQ]
    · simp only [hQ, ite_false]
  · rfl

theorem walshPreparedGlobalContraction_correct {R : Type} [CommRing R] {M k : ℕ}
    (good : Finset (WalshBandBlock M k)) (e : Fin good.card ≃ good)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform R M k)
    (QL QR : WalshBandBlock M k) (hL : QL ∈ good) (hR : QR ∈ good)
    (hgL : APSP.PriceCertificate.binaryLocatorGood (Γ,Ξ) QL = true)
    (hgR : APSP.PriceCertificate.binaryLocatorGood (Γ,Ξ) QR = true)
    (normalL normalR aL aR : Fin k → Bool) :
    let signsL := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QL)ᵀ *ᵥ walshVectorEquiv k aR)
    let signsR := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QR)ᵀ *ᵥ walshVectorEquiv k aL)
    (∑ l, ∑ r, alignedRawPairTerm normalL normalR signsL signsR
      (walshGlobalPairRead good Γ Ξ (walshPrepareGoodBand good e left)
        (walshPrepareGoodBand good e right) QL QR) l r) =
      4^(M+k) * ∑ h : (Fin M → Bool) × (Fin M → Bool),
        left QL normalL aL h * right QR normalR aR h := by
  have he : walshGlobalPairRead good Γ Ξ (walshPrepareGoodBand good e left)
      (walshPrepareGoodBand good e right) QL QR =
      walshGlobalPairRead good Γ Ξ (walshTransformBand left) (walshTransformBand right) QL QR := by
    funext l r
    simp only [walshGlobalPairRead, walshGlobalRead_prepared]
  rw [he]
  exact walshGlobalContraction_correct good Γ Ξ left right QL QR hL hR hgL hgR normalL normalR aL aR

/-- The physical left-band entries obtained from the original cyclic input. -/
noncomputable def cyclicWalshLeftBand {I K : Type} {M k : ℕ}
    (block : Finset K) (A : I → K → ℤ) (d q width : ℕ)
    (middle : ((Fin M → Bool) × (Fin M → Bool)) → Option (block × ZMod d))
    (row : WalshBandBlock M k → (Fin k → Bool) → (Fin k → Bool) → Option (I × Fin width)) :
    WalshBandTransform (AddMonoidAlgebra ℤ (ZMod q)) M k :=
  fun Q normal a h => cyclicWalshLeftOperand block A d q width middle (row Q normal) h a

/-- The physical right-band entries obtained from the original cyclic input. -/
noncomputable def cyclicWalshRightBand {J K : Type} {M k : ℕ}
    (block : Finset K) (B : K → J → ℤ) (d q width height : ℕ)
    (middle : ((Fin M → Bool) × (Fin M → Bool)) → Option (block × ZMod d))
    (col : WalshBandBlock M k → (Fin k → Bool) → (Fin k → Bool) → Option (J × Fin height)) :
    WalshBandTransform (AddMonoidAlgebra ℤ (ZMod q)) M k :=
  fun Q normal a h => cyclicWalshRightOperand block B d q width height middle (col Q normal) h a

theorem cyclicPreparedWalshRunReadout {I J K : Type} {M k : ℕ}
    (block : Finset K) (A : I → K → ℤ) (B : K → J → ℤ) (T : I → J → ℤ)
    (d q width height : ℕ) [NeZero d] [NeZero q] (hw : 0 < width)
    (fit : d ≤ height*width) (coprime : Nat.Coprime d q)
    (middleEmb : (block × ZMod d) ↪ ((Fin M → Bool) × (Fin M → Bool)))
    (middle : ((Fin M → Bool) × (Fin M → Bool)) → Option (block × ZMod d))
    (hmid : ∀ t u, middle u = some t ↔ middleEmb t = u)
    (row : WalshBandBlock M k → (Fin k → Bool) → (Fin k → Bool) → Option (I × Fin width))
    (col : WalshBandBlock M k → (Fin k → Bool) → (Fin k → Bool) → Option (J × Fin height))
    (good : Finset (WalshBandBlock M k)) (e : Fin good.card ≃ good)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (QL QR : WalshBandBlock M k) (hL : QL ∈ good) (hR : QR ∈ good)
    (hgL : APSP.PriceCertificate.binaryLocatorGood (Γ,Ξ) QL = true)
    (hgR : APSP.PriceCertificate.binaryLocatorGood (Γ,Ξ) QR = true)
    (i : I) (j : J) (normalL normalR aL aR : Fin k → Bool)
    (haL : row QL normalL aL = some (cyclicRequestPosition T d width height hw fit i j).1)
    (haR : col QR normalR aR = some (cyclicRequestPosition T d width height hw fit i j).2) :
    let left := walshPrepareGoodBand good e (cyclicWalshLeftBand block A d q width middle row)
    let right := walshPrepareGoodBand good e (cyclicWalshRightBand block B d q width height middle col)
    let signsL := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QL)ᵀ *ᵥ walshVectorEquiv k aR)
    let signsR := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QR)ᵀ *ᵥ walshVectorEquiv k aL)
    (∑ run ∈ Finset.Icc (-((M+k : ℕ) : ℤ)) (M+k : ℕ), ∑ l, ∑ r,
      walshGlobalPairRunTerm good Γ Ξ left right QL QR normalL normalR signsL signsR l r run).coeff
        (T i j : ZMod q) / (4 : ℤ)^(M+k) =
      (totalWitnessCount block (fun s => A i s+B s j-T i j) (d*q) : ℤ) := by
  dsimp only
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm
    (s := Finset.Icc (-((M+k : ℕ) : ℤ)) (M+k : ℕ))
    (t := (Finset.univ : Finset (AlignedRawHalf M k))), walshGlobalPairRunTerm_sum]
  rw [walshPreparedGlobalContraction_correct good e Γ Ξ _ _ QL QR hL hR hgL hgR]
  simp only [← Nat.cast_ofNat (R := AddMonoidAlgebra ℤ (ZMod q)) (n := 4),
    ← Nat.cast_ofNat (R := ℤ) (n := 4), ← Nat.cast_pow, cyclicWalshLeftBand, cyclicWalshRightBand]
  rw [cyclicWalshScale_cancel _ _ _ (by positivity)]
  exact cyclicWalshOperands_readout block A B T d q width height hw fit coprime middleEmb middle hmid
    (row QL normalL) (col QR normalR) i j aL aR haL haR

end APSPResearch

end

/-! ### merged from `OracleWalshSignTable` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- The low-bit-first signed Walsh prefix. Each stage appends a signed copy
of the preceding prefix. -/
def walshSignPrefix (factor : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, _ => 1
  | k+1, i => if i < 2^k then walshSignPrefix factor k i
      else factor k * walshSignPrefix factor k (i-2^k)

theorem walshSignPrefix_abs (factor : ℕ → ℤ) (hf : ∀ j, |factor j| = 1) (k i : ℕ) :
    |walshSignPrefix factor k i| = 1 := by
  induction k generalizing i with
  | zero => simp [walshSignPrefix]
  | succ k ih =>
    rw [walshSignPrefix]
    split <;> simp [abs_mul,hf,ih]

/-- Append one signed copy in an adjacent range. -/
def walshSignExtendBody : Stmt :=
  .for 3 (v 1)
    (.store (v 0 +' v 1 +' v 3) (v 2 *' M (v 0 +' v 3))) ;;
  .set 0 (k 0)

theorem walshSignExtend_meets
    {lim : Limits} {P : Program} {d entry base width : ℕ} {μ : ℕ → ℤ}
    (f : ℕ → ℤ) (s : ℤ)
    (he : P[entry]? = some walshSignExtendBody)
    (hregion : base+width+width ≤ lim.space) (hspace : (lim.space : ℤ) ≤ lim.word)
    (hword : 1 ≤ lim.word) (hs : |s| = 1)
    (hread : ∀ i < width, μ (base+i) = f i ∧ |f i| = 1) :
    Meets lim P entry d [base,width,s] μ (30*width+20) (fun _ mem =>
      (∀ i < width, mem (base+width+i) = s*f i) ∧ SameOutside μ mem (base+width) width) := by
  apply Meets.of_body he
  let Inv (j : ℕ) (mem : ℕ → ℤ) := mem = wrote μ (base+width) (fun i => s*f i) j
  have hs' := abs_le.mp hs.le
  have hwidth : (width : ℤ) ≤ lim.word := by omega
  unfold walshSignExtendBody
  refine Ends.next (30*width+10) (Ends.forScratch [] Inv width 22
    (by simp [Inv,wrote_zero]) ?_ ?_ (by intros; light_side) (by simp) (by simp) hwidth ?_) ?_
  · intro j loc mem hj hInv
    change mem = _ at hInv
    subst mem
    obtain ⟨hv,habs⟩ := hread j hj
    have hRead : wrote μ (base+width) (fun i => s*f i) j (base+j) = f j := by
      rw [wrote_rest (by unfold Outside; omega),hv]
    have hReadz : wrote μ (base+width) (fun i => s*f i) j ((base : ℤ)+(j : ℤ)).toNat = f j := by
      rw [show ((base : ℤ)+(j : ℤ)).toNat = base+j by omega,hRead]
    have hfa := abs_le.mp habs.le
    have hprod : |s*f j| = 1 := by rw [abs_mul,hs,habs,one_mul]
    have hpa := abs_le.mp hprod.le
    light_store (base+width+j) (s*f j) using Nat.cast_add,hReadz,hRead
    exact wrote_succ
  · intro loc mem h
    change mem = _ at h
    subst mem
    refine Ends.setTo 0 ?_ (by light_side) (by light_time)
    exact ⟨fun i hi => by change wrote μ (base+width) (fun i => s*f i) width (base+width+i) = s*f i; exact wrote_done hi,fun i ho => by change wrote μ (base+width) (fun i => s*f i) width i = μ i; exact wrote_rest ho⟩
  · simp only [Expr.cost]
    omega
  · light_time

/-- Read one factor per stage. The appended half reuses all signs already
materialized in memory. -/
def walshSignTableBody (pExtend : ℕ) : Stmt :=
  .store (v 0) (k 1) ;;
  .set 3 (k 0) ;;
  .set 4 (k 1) ;;
  .while (v 3 <' v 2)
    (.call pExtend [v 0,v 4,M (v 1 +' v 3)] 5 ;;
      .set 4 (v 4 +' v 4) ;;
      .set 3 (v 3 +' k 1)) ;;
  .set 0 (v 4)

def walshSignTableTime (k : ℕ) : ℕ := 30*2^k+80*k+40

private theorem walshSignStageSum (k : ℕ) :
    (∑ i ∈ Finset.range k, (30*2^i+75)) + 30 = 30*2^k+75*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,pow_succ,Nat.mul_add]
    omega

theorem walshSignTable_meets
    {lim : Limits} {P : Program} {d entry pExtend dst factors bits : ℕ} {μ : ℕ → ℤ}
    (factor : ℕ → ℤ)
    (he : P[entry]? = some (walshSignTableBody pExtend))
    (hext : P[pExtend]? = some walshSignExtendBody) (hdepth : d < lim.depth)
    (hdst : dst+2^bits ≤ lim.space) (hfactors : factors+bits ≤ lim.space)
    (hsep : Apart factors bits dst (2^bits)) (hspace : (lim.space : ℤ) ≤ lim.word)
    (hload : ∀ j < bits, μ (factors+j) = factor j)
    (hf : ∀ j, |factor j| = 1) :
    Meets lim P entry d [dst,factors,bits] μ (walshSignTableTime bits) (fun ret mem =>
      ret = ((2^bits : ℕ) : ℤ) ∧
      (∀ i < 2^bits, mem (dst+i) = walshSignPrefix factor bits i) ∧ SameOutside μ mem dst (2^bits)) := by
  apply Meets.of_body he
  let len (j : ℕ) : ℕ := 2^j
  let Inv (j : ℕ) (σ : State) : Prop :=
    ∃ (scratch : ℤ) (ν : ℕ → ℤ), σ = ⟨frame [dst,factors,bits,j,len j,scratch],ν⟩ ∧
      (∀ i < len j, ν (dst+i) = walshSignPrefix factor j i) ∧ SameOutside μ ν dst (len j)
  have h1 : (1 : ℤ) ≤ lim.word := by
    have : 0 < (2^bits : ℕ) := by positivity
    omega
  have hk : bits ≤ 2^bits := (Nat.lt_two_pow_self (n := bits)).le
  have hpw (j : ℕ) (hj : j ≤ bits) : len j ≤ len bits := Nat.pow_le_pow_right (by decide) hj
  have hdstLen : dst+len bits ≤ lim.space := hdst
  have hkW : (bits : ℤ) ≤ lim.word := by omega
  unfold walshSignTableBody walshSignTableTime
  have hdst' : dst < lim.space := by
    have hh : 0 < (2^bits : ℕ) := by positivity
    omega
  light_store dst (1 : ℤ)
  light_set (0 : ℤ)
  light_set (1 : ℤ)
  have hloop :
      Ends lim P d (.while (v 3 <' v 2)
        (.call pExtend [v 0,v 4,M (v 1 +' v 3)] 5 ;;
          .set 4 (v 4 +' v 4) ;; .set 3 (v 3 +' k 1)))
        ⟨frame [dst,factors,bits,0,1],Function.update μ dst 1⟩ (30*2^bits+80*bits+10) (Inv bits) := by
    refine (Ends.while Inv bits (fun j => 30*2^j+70) ?_ ?_ ?_).mono ?_ (fun _ h => h)
    · refine ⟨0,Function.update μ dst 1,?_,?_,?_⟩
      · exact congrArg (fun l => State.mk l (Function.update μ dst 1))
          (frame_append_zeros [↑dst,↑factors,↑bits,(0 : ℤ),1] 1).symm
      · intro i hi
        have hz : i=0 := by dsimp [len] at hi; omega
        subst i
        simp [walshSignPrefix]
      · intro i hi
        exact Function.update_of_ne (by unfold Outside at hi; dsimp [len] at hi; omega) _ _
    · intro j σ hj hInv
      obtain ⟨scratch,ν,rfl,harr,hframe⟩ := hInv
      have hlenLe := hpw j hj.le
      have hnLet := hpw (j+1) (by omega)
      have hwidth : len (j+1) = len j+len j := by simp [len,pow_succ,Nat.mul_two]
      have hwidthW : (len (j+1) : ℤ) ≤ lim.word := by
        omega
      have hregion : dst+len j+len j ≤ lim.space := by
        omega
      have hread : ν (factors+j) = factor j := by
        rw [hframe _ (by unfold Apart Outside at *; change Apart factors bits dst (len bits) at hsep; omega),hload _ hj]
      have hreadz : ν ((factors : ℤ)+(j : ℤ)).toNat = factor j := by
        rw [show ((factors : ℤ)+(j : ℤ)).toNat = factors+j by omega,hread]
      have hfsmall := abs_le.mp (hf j).le
      have hext' := walshSignExtend_meets (d := d+1) (walshSignPrefix factor j) (factor j)
        hext hregion hspace h1 (hf j) (fun i hi => ⟨harr i hi,walshSignPrefix_abs _ hf _ _⟩)
      refine ⟨by light_side,by light_side,?_⟩
      have hwidthCast : (len (j+1) : ℤ) = (len j : ℤ)+len j := by exact_mod_cast hwidth
      have hCurrentW : (len j : ℤ)+(len j : ℤ) ≤ lim.word := hwidthCast ▸ hwidthW
      have hlenEq : len j = 2^j := rfl
      light_call hext' using hreadz,len with ret ν' hp
      obtain ⟨hnew,hkept⟩ := hp
      light_set (len (j+1) : ℤ) using hwidthCast
      light_set ((j+1 : ℕ) : ℤ)
      refine ⟨ret,ν',rfl,?_,?_⟩
      · intro i hi
        rw [walshSignPrefix]
        by_cases hsmall : i < len j
        · rw [if_pos hsmall, hkept _ (by unfold Outside; omega), harr _ hsmall]
        · rw [if_neg hsmall]
          have eq : dst+i = dst+len j+(i-len j) := by omega
          rw [eq]
          exact hnew _ (by omega)
      · intro i hi
        unfold Outside at *
        rw [hkept _ (by omega)]
        exact hframe _ (by omega)
    · intro σ h
      obtain ⟨scratch,ν,rfl,harr,hframe⟩ := h
      exact ⟨by light_side,by light_side,⟨scratch,ν,rfl,harr,hframe⟩⟩
    · have hsum := walshSignStageSum bits
      simp only [Cond.cost,Expr.cost]
      have hle := Finset.sum_le_sum (s := Finset.range bits) (fun (i : ℕ) _ =>
        (show 1+1+1+1+(30*2^i+70) ≤ 30*2^i+75 by omega))
      omega
  refine Ends.pieceThen hloop ?_ (by light_time)
  intro σ h
  obtain ⟨scratch,ν,rfl,harr,hframe⟩ := h
  have hlenW : (len bits : ℤ) ≤ lim.word := by omega
  light_set (len bits : ℤ)
  exact ⟨rfl,harr,hframe⟩

/-- The native doubling order is the low-bit-first order of packed
Walsh ranks. -/
theorem walshSignPrefix_word (factor : ℕ → ℤ) (bits : ℕ) (a freq : Fin bits → Bool)
    (hf : ∀ i : Fin bits, factor i.val = if freq i then -1 else 1) :
    walshSignPrefix factor bits (walshWordIndex bits a).val = (binaryWalsh a freq : ℤ) := by
  induction bits with
  | zero => simp [walshSignPrefix,binaryWalsh]
  | succ bits ih =>
    let low := walshWordIndex bits (fun i => a i.castSucc)
    have hRank : (walshWordIndex (bits+1) a).val =
        low.val + (if a (Fin.last bits) then 2^bits else 0) := by
      simp only [walshWordIndex,Equiv.trans_apply,Equiv.arrowCongr_apply,Equiv.refl_symm,
        Equiv.refl_apply,finFunctionFinEquiv_apply,Fin.sum_univ_castSucc,Fin.val_castSucc,
        Fin.val_last,low,Function.comp_apply]
      cases a (Fin.last bits) <;> simp [finTwoEquiv]
    have hLow := ih (fun i => a i.castSucc) (fun i => freq i.castSucc) (fun i => hf i.castSucc)
    change walshSignPrefix factor bits low.val = _ at hLow
    have hfLast := hf (Fin.last bits)
    simp only [Fin.val_last] at hfLast
    rw [hRank,binaryWalsh,Fin.prod_univ_castSucc]
    cases a (Fin.last bits)
    · simp
      rw [walshSignPrefix,if_pos low.isLt,hLow]
      simp [binaryWalsh]
    · simp only [Bool.true_and,ite_true,eq_self]
      rw [walshSignPrefix,if_neg (by omega),Nat.add_sub_cancel,hfLast,hLow,binaryWalsh]
      exact mul_comm _ _

/-- Generate the exact sign array expected by the compact Walsh evaluator. -/
theorem walshSignTable_frequency_meets
    {lim : Limits} {P : Program} {d entry pExtend dst factors bits : ℕ} {μ : ℕ → ℤ}
    (freq : Fin bits → Bool)
    (he : P[entry]? = some (walshSignTableBody pExtend))
    (hext : P[pExtend]? = some walshSignExtendBody) (hdepth : d < lim.depth)
    (hdst : dst+2^bits ≤ lim.space) (hfactors : factors+bits ≤ lim.space)
    (hsep : Apart factors bits dst (2^bits)) (hspace : (lim.space : ℤ) ≤ lim.word)
    (hload : ∀ j : Fin bits, μ (factors+j.val) = if freq j then -1 else 1) :
    Meets lim P entry d [dst,factors,bits] μ (walshSignTableTime bits) (fun ret mem =>
      ret = ((2^bits : ℕ) : ℤ) ∧
      (∀ i : Fin (2^bits), mem (dst+i.val) = binaryWalsh ((walshWordIndex bits).symm i) freq) ∧
      SameOutside μ mem dst (2^bits)) := by
  let factor (j : ℕ) : ℤ := if hj : j < bits then if freq ⟨j,hj⟩ then -1 else 1 else 1
  have hval (j : Fin bits) : factor j.val = if freq j then -1 else 1 := dif_pos j.isLt
  have hf (j : ℕ) : |factor j| = 1 := by
    unfold factor
    split
    · split <;> simp
    · simp
  refine (walshSignTable_meets factor he hext hdepth hdst hfactors hsep hspace
    (fun j hj => (hload ⟨j,hj⟩).trans (hval ⟨j,hj⟩).symm) hf).mono le_rfl ?_
  rintro ret mem ⟨hr,ha,hframe⟩
  refine ⟨hr,?_,hframe⟩
  intro i
  rw [ha _ i.isLt]
  have h := walshSignPrefix_word factor bits ((walshWordIndex bits).symm i) freq hval
  simpa only [Equiv.apply_symm_apply] using h

end APSPResearch

end

/-! ### merged from `OracleWalshButterflyRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Replace two adjacent halves by their pointwise sums and differences.
Both inputs for a pair are loaded before either word is overwritten. -/
def walshButterflyBlockBody : Stmt :=
  .for 2 (v 1)
    (.set 3 (M (v 0 +' v 2)) ;;
      .set 4 (M (v 0 +' v 1 +' v 2)) ;;
      .store (v 0 +' v 2) (v 3 +' v 4) ;;
      .store (v 0 +' v 1 +' v 2) (v 3 -' v 4)) ;;
  .set 0 (k 0)

def walshButterflyBlockTime (width : ℕ) : ℕ := 48*width+20

theorem walshButterflyBlock_meets
    {lim : Limits} {P : Program} {d entry base width : ℕ} {μ : ℕ → ℤ}
    (left right : ℕ → ℤ) (B : ℕ)
    (he : P[entry]? = some walshButterflyBlockBody)
    (hregion : base+width+width ≤ lim.space) (hspace : (lim.space : ℤ) ≤ lim.word)
    (hword : (2 : ℤ)*B ≤ lim.word)
    (hleft : ∀ j < width, μ (base+j) = left j ∧ |left j| ≤ (B : ℤ))
    (hright : ∀ j < width, μ (base+width+j) = right j ∧ |right j| ≤ (B : ℤ)) :
    Meets lim P entry d [base,width] μ (walshButterflyBlockTime width) (fun _ mem =>
      (∀ j < width, mem (base+j) = left j+right j ∧ mem (base+width+j) = left j-right j) ∧
      SameOutside μ mem base (2*width)) := by
  apply Meets.of_body he
  let both (j : ℕ) (mem : ℕ → ℤ) :=
    (∀ i < j, mem (base+i) = left i+right i ∧ mem (base+width+i) = left i-right i) ∧
     SameOutside2 μ mem base j (base+width) j
  have hWidth : (width : ℤ) ≤ lim.word := by omega
  unfold walshButterflyBlockBody walshButterflyBlockTime
  refine Ends.next (48*width+10) (Ends.forScratch [3,4] both width 38
    ⟨by simp,fun _ _ => rfl⟩ ?_ ?_ (by intros; light_side) (by simp) (by simp) hWidth ?_) ?_
  · intro j loc mem hj hInv
    obtain ⟨hDone,hFrame⟩ := hInv
    obtain ⟨hLv,hLw⟩ := hleft j hj
    obtain ⟨hRv,hRw⟩ := hright j hj
    have hLw' := abs_le.mp hLw
    have hRw' := abs_le.mp hRw
    have hReadL : mem (base+j) = left j := by
      rw [hFrame _ ⟨by unfold Outside; omega,by unfold Outside; omega⟩,hLv]
    have hReadR : mem (base+width+j) = right j := by
      rw [hFrame _ ⟨by unfold Outside; omega,by unfold Outside; omega⟩,hRv]
    have hReadLz : mem ((base : ℤ)+(j : ℤ)).toNat = left j := by
      rw [show ((base : ℤ)+(j : ℤ)).toNat = base+j by omega,hReadL]
    have hReadRz : mem ((base : ℤ)+(width : ℤ)+(j : ℤ)).toNat = right j := by
      rw [show ((base : ℤ)+(width : ℤ)+(j : ℤ)).toNat = base+width+j by omega,hReadR]
    light_set (left j) using hReadL,hReadLz,Nat.cast_add
    light_set (right j) using hReadR,hReadRz,Nat.cast_add
    light_store (base+j) (left j+right j) using Nat.cast_add
    light_store (base+width+j) (left j-right j) using Nat.cast_add
    refine ⟨?_,?_⟩
    · intro i hi
      dsimp only
      by_cases hij : i=j
      · subst i
        refine ⟨?_,Function.update_self _ _ _⟩
        rw [Function.update_of_ne (by omega),Function.update_self]
      · obtain ⟨hl,hr⟩ := hDone i (by omega)
        refine ⟨?_,?_⟩
        · rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega),hl]
        · rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega),hr]
    · intro i hi
      dsimp only
      obtain ⟨hlo,hhi⟩ := hi
      unfold Outside at hlo hhi
      rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
      exact hFrame i ⟨by unfold Outside; omega,by unfold Outside; omega⟩
  · intro loc mem h
    obtain ⟨hDone,hFrame⟩ := h
    refine Ends.setTo 0 ⟨hDone,?_⟩ (by light_side) (by light_time)
    intro i hi
    exact hFrame i ⟨by unfold Outside at *; omega,by unfold Outside at *; omega⟩
  · simp only [Expr.cost]
    omega
  · light_time

/-- Execute one butterfly stage over consecutive blocks of size twice the
half width. All blocks use the same arithmetic program. -/
def walshButterflyStageBody (pBlock : ℕ) : Stmt :=
  .set 3 (v 1 +' v 1) ;;
  .for 4 (v 2) (.call pBlock [v 0 +' v 4 *' v 3,v 1] 5) ;;
  .set 0 (k 0)

def walshButterflyStageTime (width blocks : ℕ) : ℕ :=
  blocks*(48*width+50)+25

theorem walshButterflyStage_meets
    {lim : Limits} {P : Program} {d entry pBlock base width blocks : ℕ} {μ : ℕ → ℤ}
    (left right : ℕ → ℕ → ℤ) (B : ℕ)
    (he : P[entry]? = some (walshButterflyStageBody pBlock))
    (hb : P[pBlock]? = some walshButterflyBlockBody)
    (hdepth : d < lim.depth)
    (hregion : base+blocks*(2*width) ≤ lim.space) (hspace : (lim.space : ℤ) ≤ lim.word)
    (hwords : ((2*width : ℕ) : ℤ) ≤ lim.word ∧ (blocks : ℤ) ≤ lim.word)
    (hword : (2 : ℤ)*B ≤ lim.word)
    (hleft : ∀ b < blocks, ∀ j < width, μ (base+b*(2*width)+j) = left b j ∧ |left b j| ≤ (B : ℤ))
    (hright : ∀ b < blocks, ∀ j < width, μ (base+b*(2*width)+width+j) = right b j ∧ |right b j| ≤ (B : ℤ)) :
    Meets lim P entry d [base,width,blocks] μ (walshButterflyStageTime width blocks) (fun _ mem =>
      (∀ b < blocks, ∀ j < width, mem (base+b*(2*width)+j) = left b j+right b j ∧
        mem (base+b*(2*width)+width+j) = left b j-right b j) ∧
      SameOutside μ mem base (blocks*(2*width))) := by
  apply Meets.of_body he
  let stride := 2*width
  let Inv (n : ℕ) (mem : ℕ → ℤ) :=
    (∀ b < n, ∀ j < width, mem (base+b*stride+j) = left b j+right b j ∧
      mem (base+b*stride+width+j) = left b j-right b j) ∧
    SameOutside μ mem base (n*stride)
  change base+blocks*stride ≤ lim.space at hregion
  have hstride : (stride : ℤ) = (width : ℤ)+width := by simp [stride,two_mul]
  unfold walshButterflyStageBody walshButterflyStageTime
  light_set (stride : ℤ) using hstride
  refine Ends.next (blocks*(48*width+50)+10) (Ends.forScratch [5] Inv blocks (48*width+40)
    ⟨by simp,fun _ _ => rfl⟩ ?_ ?_ (by intros; light_side) (by simp) (by simp) hwords.2 ?_) ?_
  · intro b loc mem hb' hInv
    obtain ⟨hDone,hFrame⟩ := hInv
    let start := base+b*stride
    have hbound : (b+1)*stride ≤ blocks*stride := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul,Nat.one_mul] at hbound
    have hreg : start+width+width ≤ lim.space := by
      have hs : stride = width+width := two_mul _
      dsimp [start]
      omega
    have hl (j : ℕ) (hj : j < width) :
        mem (start+j) = left b j ∧ |left b j| ≤ (B : ℤ) := by
      rw [hFrame _ (by unfold Outside; dsimp [start]; omega)]
      exact hleft b hb' j hj
    have hr (j : ℕ) (hj : j < width) :
        mem (start+width+j) = right b j ∧ |right b j| ≤ (B : ℤ) := by
      rw [hFrame _ (by unfold Outside; dsimp [start]; omega)]
      exact hright b hb' j hj
    have he' := walshButterflyBlock_meets (d := d+1) (left b) (right b) B hb hreg hspace hword hl hr
    have hcast : ((start : ℕ) : ℤ) = (base : ℤ)+(b : ℤ)*(stride : ℤ) := by simp [start]
    refine Ends.callTo he' ?_ (by light_side [hcast]) hdepth (by light_time [walshButterflyBlockTime])
    intro ret mem' hPost
    obtain ⟨hArr,hKeep⟩ := hPost
    refine ⟨?_,?_⟩
    · intro b' hb'' j hj
      dsimp only
      by_cases hSame : b'=b
      · subst b'
        exact hArr j hj
      · have hprior : (b'+1)*stride ≤ b*stride := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul,Nat.one_mul] at hprior
        have hs : stride = width+width := two_mul _
        have hLkeep := hKeep (base+b'*stride+j) (by unfold Outside; dsimp [start]; omega)
        have hRkeep := hKeep (base+b'*stride+width+j) (by unfold Outside; dsimp [start]; omega)
        rw [hLkeep,hRkeep]
        exact hDone b' (by omega) j hj
    · intro i hi
      dsimp only
      unfold Outside at hi
      rw [Nat.add_mul,Nat.one_mul] at hi
      have hs : stride = width+width := two_mul _
      rw [hKeep _ (by unfold Outside; dsimp [start]; omega)]
      exact hFrame _ (by unfold Outside; omega)
  · intro loc mem h
    exact Ends.setTo 0 h (by light_side) (by light_time)
  · simp only [Expr.cost]
    have hh := Nat.mul_le_mul_left blocks (show 1+(48*width+40)+7 ≤ 48*width+50 by omega)
    omega
  · light_time

end APSPResearch

end

/-! ### merged from `OracleWalshButterflyLoop` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- The half width doubles after each stage. The block count is the
corresponding descending power of two in a reusable powers table. -/
def walshButterflyLoopBody (pStage : ℕ) : Stmt :=
  .set 3 (k 1) ;;
  .for 4 (v 1)
    (.set 6 (M (v 2 +' (v 1 -' k 1 -' v 4))) ;;
      .call pStage [v 0,v 3,v 6] 5 ;;
      .set 3 (v 3 +' v 3)) ;;
  .set 0 (v 3)

def walshButterflyLoopTime (bits : ℕ) : ℕ :=
  bits*(64*2^bits+110)+25

/-- Execute the stage schedule with one fixed RAM procedure. The abstract
invariant belongs to the transform, and this theorem verifies stage arguments,
frame threading, and the complete loop fuel independently. -/
theorem walshButterflyLoop_meets
    {lim : Limits} {P : Program} {d entry pStage base bits powers : ℕ} {μ : ℕ → ℤ}
    (inv : ℕ → (ℕ → ℤ) → Prop)
    (he : P[entry]? = some (walshButterflyLoopBody pStage))
    (hdepth : d < lim.depth)
    (hspace : (lim.space : ℤ) ≤ lim.word)
    (hbase : base+2^bits ≤ lim.space) (hpowSpace : powers+bits ≤ lim.space)
    (hpow : Seg μ powers (powList 2 bits))
    (hinit : inv 0 μ)
    (hStage : ∀ j < bits, ∀ mem, inv j mem → Seg mem powers (powList 2 bits) →
      Meets lim P pStage (d+1) [base,((2^j : ℕ) : ℤ),((2^(bits-1-j) : ℕ) : ℤ)] mem
        (64*2^bits+60) (fun _ out => inv (j+1) out ∧ Seg out powers (powList 2 bits))) :
    Meets lim P entry d [base,bits,powers] μ (walshButterflyLoopTime bits) (fun ret mem =>
      ret = ((2^bits : ℕ) : ℤ) ∧ inv bits mem ∧ Seg mem powers (powList 2 bits)) := by
  apply Meets.of_body he
  let width (j : ℕ) : ℕ := 2^j
  let total := width bits
  let roundTime := 64*total+100
  have htotal : (total : ℤ) ≤ lim.word := by change base+total ≤ lim.space at hbase; omega
  have htotal1 : 1 ≤ total := Nat.succ_le_of_lt (by dsimp [total,width]; positivity)
  have hOne : (1 : ℤ) ≤ lim.word := by omega
  have hbits : (bits : ℤ) ≤ lim.word := by omega
  have hwidth (j : ℕ) (hj : j ≤ bits) : (width j : ℤ) ≤ lim.word :=
    (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hj : (width j : ℤ) ≤ total).trans htotal
  let Inv (j : ℕ) (σ : State) : Prop :=
    ∃ (ret count : ℤ) (mem : ℕ → ℤ),
      σ = ⟨frame [base,bits,powers,width j,j,ret,count],mem⟩ ∧
      inv j mem ∧ Seg mem powers (powList 2 bits)
  unfold walshButterflyLoopBody walshButterflyLoopTime
  light_set (1 : ℤ) using total,width
  have hloop :
      Ends lim P d (.for 4 (v 1)
        (.set 6 (M (v 2 +' (v 1 -' k 1 -' v 4))) ;;
          .call pStage [v 0,v 3,v 6] 5 ;;
          .set 3 (v 3 +' v 3)))
        ⟨frame [base,bits,powers,1],μ⟩ (bits*(roundTime+8)+6) (Inv bits) := by
    refine Ends.for Inv bits roundTime ?_ ?_ ?_ ?_ hbits ?_
    · refine ⟨0,0,μ,?_,hinit,hpow⟩
      simpa [width,update_frame_setLocal] using congrArg (fun loc => State.mk loc μ)
        (frame_append_zeros [↑base,↑bits,↑powers,(1 : ℤ),0] 2).symm
    · intro j σ hj _ hInv
      obtain ⟨scratch,count,mem,rfl,hInv,hPow⟩ := hInv
      let rev := bits-1-j
      have hrev : rev < bits := by dsimp [rev]; omega
      have hrevCast : (rev : ℤ) = (bits : ℤ)-1-(j : ℤ) := by
        have hi : 1 ≤ bits := by omega
        have hj' : j ≤ bits-1 := by omega
        simp only [rev,Nat.cast_sub hi,Nat.cast_sub hj',Nat.cast_one]
      have haddr : powers+rev < lim.space := by omega
      have hread : mem (powers+rev) = (width rev : ℤ) := by
        rw [hPow.get (by simpa using hrev),getElem_powList]
      have hReadz : mem ((powers : ℤ)+((bits : ℤ)-1-(j : ℤ))).toNat = (width rev : ℤ) := by
        rw [← hrevCast, ← Nat.cast_add, Int.toNat_natCast, hread]
      have hW := hwidth j hj.le
      have hC := hwidth rev hrev.le
      have hN := hwidth (j+1) (by omega)
      have hWNext : (width (j+1) : ℤ) = (width j : ℤ)+(width j : ℤ) := by
        simp [width,pow_succ,two_mul,mul_comm]
      have hT := hStage j hj mem hInv hPow
      change Meets lim P pStage (d+1) [base,width j,width rev] mem (64*total+60) _ at hT
      light_set (width rev : ℤ) using hReadz,hrevCast,Nat.cast_add
      light_call hT using roundTime with ret mem' post
      obtain ⟨hNext,hPowNext⟩ := post
      light_set (width (j+1) : ℤ) using hWNext,roundTime
      refine ⟨rfl,ret,(width rev : ℤ),mem',?_,hNext,hPowNext⟩
      simp [update_frame_setLocal,setLocal,Nat.cast_add]
    · intro σ _ h
      exact h
    · rintro j σ _ _ ⟨ret,count,mem,rfl,_,_⟩
      light_side
    · simp only [Expr.cost]
      rw [show 1+roundTime+7 = roundTime+8 by omega]
  refine Ends.pieceThen hloop ?_ ?_
  · intro σ h
    obtain ⟨ret,count,mem,rfl,hInv,hPow⟩ := h
    light_set (total : ℤ) using roundTime,total,width
    exact ⟨rfl,hInv,hPow⟩
  · have hTime : roundTime+8 ≤ 64*2^bits+110 := by
      dsimp [roundTime,total,width]
      omega
    have hMul := Nat.mul_le_mul_left bits hTime
    simp only [Expr.cost]
    omega

end APSPResearch

end

/-! ### merged from `OracleWalshButterflyInit` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Initialize a reusable powers table and run the fixed butterfly
controller on the disjoint arena. -/
def walshButterflyInitBody (pPow pLoop : ℕ) : Stmt :=
  .call pPow [v 2,v 1,k 2] 3 ;;
  .call pLoop [v 0,v 1,v 2] 0

def walshButterflyInitTime (bits : ℕ) : ℕ :=
  powTableTime bits+walshButterflyLoopTime bits+20

theorem walshButterflyInit_meets
    {lim : Limits} {P : Program} {d entry pPow pLoop pStage base bits powers : ℕ} {μ : ℕ → ℤ}
    (inv : ℕ → (ℕ → ℤ) → Prop)
    (he : P[entry]? = some (walshButterflyInitBody pPow pLoop))
    (hp : P[pPow]? = some powTableBody)
    (hl : P[pLoop]? = some (walshButterflyLoopBody pStage))
    (hdepth : d+1 < lim.depth)
    (htwo : (2 : ℤ) ≤ lim.word) (hspace : (lim.space : ℤ) ≤ lim.word)
    (hbase : base+2^bits ≤ lim.space) (hpowSpace : powers+bits ≤ lim.space)
    (hsep : Apart base (2^bits) powers bits)
    (hinit : ∀ mem, (∀ i < 2^bits, mem (base+i) = μ (base+i)) → inv 0 mem)
    (hStage : ∀ j < bits, ∀ mem, inv j mem →
      Meets lim P pStage (d+2) [base,((2^j : ℕ) : ℤ),((2^(bits-1-j) : ℕ) : ℤ)] mem
        (64*2^bits+60) (fun _ out => inv (j+1) out ∧ SameOutside mem out base (2^bits))) :
    Meets lim P entry d [base,bits,powers] μ (walshButterflyInitTime bits) (fun ret mem =>
      ret = ((2^bits : ℕ) : ℤ) ∧ inv bits mem ∧ Seg mem powers (powList 2 bits) ∧
      SameOutside2 μ mem base (2^bits) powers bits) := by
  apply Meets.of_body he
  have hpw (j : ℕ) (hj : j ≤ bits) : ((2^j : ℕ) : ℤ) ≤ lim.word := by
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hj
    omega
  have hPow := powTable_meets (d := d+1) (μ := μ) (dst := powers) (L := bits)
    hp hspace hpowSpace hpw
  unfold walshButterflyInitBody walshButterflyInitTime
  light_call hPow with ret mem hPost
  obtain ⟨hpow,hframe⟩ := hPost
  let N : ℕ := 2^bits
  have hArena (i : ℕ) (hi : i < N) : mem (base+i) = μ (base+i) :=
    hframe _ (by unfold Apart Outside at *; omega)
  let I (j : ℕ) (out : ℕ → ℤ) := inv j out ∧ SameOutside mem out base N
  have hInit : I 0 mem := ⟨hinit mem hArena,SameOn.refl⟩
  have hEach (j : ℕ) (hj : j < bits) (ν : ℕ → ℤ) (hi : I j ν)
      (hpowers : Seg ν powers (powList 2 bits)) :
      Meets lim P pStage ((d+1)+1) [base,((2^j : ℕ) : ℤ),((2^(bits-1-j) : ℕ) : ℤ)] ν
        (64*2^bits+60) (fun _ out => I (j+1) out ∧ Seg out powers (powList 2 bits)) := by
    refine (hStage j hj ν hi.1).mono le_rfl ?_
    rintro _ out ⟨hI,hKeep⟩
    refine ⟨⟨hI,hi.2.trans hKeep⟩,?_⟩
    apply hpowers.congr
    intro i hi
    rw [length_powList] at hi
    exact hKeep _ (by unfold Apart Outside at *; omega)
  have hLoop := walshButterflyLoop_meets (d := d+1) I hl hdepth hspace hbase hpowSpace hpow hInit hEach
  refine Ends.callTo hLoop ?_ (by light_side) (by omega) (by light_time)
  rintro result out ⟨hr,hi,hpOut⟩
  exact ⟨hr,hi.1,hpOut,fun k hk => (hi.2 k hk.1).trans (hframe k hk.2)⟩

end APSPResearch

end

/-! ### merged from `OracleWalshStageBounds` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- A stage of width `2^stage` covers the same table at every step. -/
theorem walshStageGeometry {bits stage : ℕ} (hs : stage < bits) :
    2^(bits-(stage+1)) * (2*2^stage) = (2 : ℕ)^bits := by
  rw [← pow_succ', ← pow_add]
  congr 1
  omega

/-- This numerical invariant supplies each stage's signed data fit from a
single bound on the final width. -/
theorem walshStageMagnitudeFits {bits stage B : ℕ} {word : ℤ}
    (hs : stage < bits) (hword : ((2^bits*B : ℕ) : ℤ) ≤ word) :
    (2 : ℤ) * ((2^stage*B : ℕ) : ℤ) ≤ word := by
  have h : (2 : ℕ)^stage.succ * B ≤ 2^bits * B :=
    Nat.mul_le_mul_right B (Nat.pow_le_pow_right (by decide) hs)
  apply le_trans _ hword
  exact_mod_cast (show 2*(2^stage*B) ≤ 2^bits*B by
    rw [← Nat.mul_assoc, ← pow_succ']
    exact h)

/-- Every position in a block belongs to exactly one of the two half-width
address forms used by the stage primitive. -/
theorem walshStageIndex {width blocks i : ℕ} (hw : 0 < width)
    (hi : i < blocks*(2*width)) :
    ∃ b < blocks, ∃ j < width, i = b*(2*width)+j ∨ i = b*(2*width)+width+j := by
  let stride := 2*width
  have hs : 0 < stride := by positivity
  have hb : i/stride < blocks := (Nat.div_lt_iff_lt_mul hs).mpr hi
  have hr := Nat.mod_lt i hs
  have he : i = i/stride*stride + i%stride := by
    rw [Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]
  refine ⟨i/stride, hb, ?_⟩
  by_cases hl : i%stride < width
  · exact ⟨i%stride, hl, Or.inl he⟩
  · refine ⟨i%stride-width, ?_, Or.inr ?_⟩
    · have hstride : stride = 2*width := rfl
      rw [← hstride] at hi
      clear hi
      have hs' : stride = width+width := two_mul _
      omega
    · change i = i/stride*stride+width+(i%stride-width)
      omega

/-- One stage preserves the dyadic absolute-value invariant and frames the
entire table. The functional output specification keeps both signs. -/
theorem walshButterflyStage_bounded_meets
    {lim : Limits} {P : Program} {d entry pBlock base bits stage B : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (walshButterflyStageBody pBlock))
    (hb : P[pBlock]? = some walshButterflyBlockBody)
    (hdepth : d < lim.depth) (hs : stage < bits)
    (hregion : base+2^bits ≤ lim.space) (hspace : (lim.space : ℤ) ≤ lim.word)
    (hword : ((2^bits*B : ℕ) : ℤ) ≤ lim.word)
    (hinput : ∀ i < 2^bits, |μ (base+i)| ≤ ((2^stage*B : ℕ) : ℤ)) :
    let width := 2^stage
    let blocks : ℕ := 2^(bits-(stage+1))
    let lo := fun b j => μ (base+b*(2*width)+j)
    let hi := fun b j => μ (base+b*(2*width)+width+j)
    Meets lim P entry d [base,width,blocks] μ (walshButterflyStageTime width blocks) (fun _ mem =>
      (∀ b < blocks, ∀ j < width, mem (base+b*(2*width)+j) = lo b j+hi b j ∧
        mem (base+b*(2*width)+width+j) = lo b j-hi b j) ∧
      (∀ i < 2^bits, |mem (base+i)| ≤ ((2^(stage+1)*B : ℕ) : ℤ)) ∧
      SameOutside μ mem base (2^bits)) := by
  intro width blocks lo hi
  have hw : 0 < width := by dsimp [width]; positivity
  have hbs : 0 < blocks := by dsimp [blocks]; positivity
  have hspan : blocks*(2*width) = 2^bits := walshStageGeometry hs
  have hfit : ((2*width : ℕ) : ℤ) ≤ lim.word ∧ (blocks : ℤ) ≤ lim.word := by
    have h1 : 2*width ≤ blocks*(2*width) := Nat.le_mul_of_pos_left _ hbs
    have h2 : blocks ≤ blocks*(2*width) := Nat.le_mul_of_pos_right _ (by positivity)
    rw [hspan] at h1 h2
    exact ⟨by omega, by omega⟩
  have hLeft (b : ℕ) (hb : b < blocks) (j : ℕ) (hj : j < width) :
      b*(2*width)+j < 2^bits := by
    have hm := Nat.mul_le_mul_right (2*width) (show b+1 ≤ blocks by omega)
    rw [Nat.add_mul, Nat.one_mul, hspan] at hm
    omega
  have hRight (b : ℕ) (hb : b < blocks) (j : ℕ) (hj : j < width) :
      b*(2*width)+width+j < 2^bits := by
    have hm := Nat.mul_le_mul_right (2*width) (show b+1 ≤ blocks by omega)
    rw [Nat.add_mul, Nat.one_mul, hspan] at hm
    omega
  have h := walshButterflyStage_meets lo hi (width*B) he hb hdepth
    (by rwa [hspan]) hspace hfit (walshStageMagnitudeFits hs hword)
    (fun b hb j hj => ⟨rfl, by simpa only [lo, width, Nat.add_assoc] using hinput _ (hLeft b hb j hj)⟩)
    (fun b hb j hj => ⟨rfl, by simpa only [hi, width, Nat.add_assoc] using hinput _ (hRight b hb j hj)⟩)
  refine h.mono le_rfl fun _ mem ⟨hvals,hframe⟩ =>
    ⟨hvals, ?_, (hspan ▸ hframe)⟩
  intro i hi'
  obtain ⟨b,hb,j,hj,ha | ha⟩ := walshStageIndex hw (hspan.symm ▸ hi')
  all_goals
    have hl : |lo b j| ≤ ((width*B : ℕ) : ℤ) := by
      simpa only [lo, width, Nat.add_assoc] using hinput _ (hLeft b hb j hj)
    have hr : |hi b j| ≤ ((width*B : ℕ) : ℤ) := by
      simpa only [hi, width, Nat.add_assoc] using hinput _ (hRight b hb j hj)
    have hpow : ((2^(stage+1)*B : ℕ) : ℤ) = 2 * ((width*B : ℕ) : ℤ) := by
      rw [pow_succ', Nat.mul_assoc, Nat.cast_mul]
      rfl
    rw [ha, hpow, ← Nat.add_assoc]
  · rw [(hvals b hb j hj).1]
    have := abs_add_le (lo b j) (hi b j)
    omega
  · rw [← Nat.add_assoc, (hvals b hb j hj).2]
    have := abs_sub (lo b j) (hi b j)
    omega


/-- The width and block counters for the next stage are obtained by doubling
the width and halving the current block count. -/
theorem walshStageCounters {bits stage : ℕ} (hs : stage + 1 < bits) :
    (2 : ℕ)^stage * 2 = 2^(stage+1) ∧
      2^(bits-(stage+1))/2 = 2^(bits-(stage+2)) := by
  refine ⟨(pow_succ _ _).symm, ?_⟩
  rw [show bits-(stage+1) = (bits-(stage+2))+1 by omega, pow_succ]
  simp

/-- Positive stage widths give a bound proportional to the table size,
independent of where the stage occurs. -/
theorem walshButterflyStageTime_le {bits stage : ℕ} (hs : stage < bits) :
    walshButterflyStageTime (2^stage) (2^(bits-(stage+1))) ≤ 74*2^bits := by
  let width := (2 : ℕ)^stage
  let blocks := (2 : ℕ)^(bits-(stage+1))
  have hvol : blocks*(2*width) = 2^bits := walshStageGeometry hs
  have hw : 0 < width := by dsimp [width]; positivity
  have hb : 0 < blocks := by dsimp [blocks]; positivity
  have hmul : blocks * (48*width+50) ≤ 49*(blocks*(2*width)) := by
    calc
      _ ≤ blocks*(49*(2*width)) := Nat.mul_le_mul_left blocks (by omega)
      _ = _ := by ring
  have hpos : 0 < (2 : ℕ)^bits := by positivity
  change blocks*(48*width+50)+25 ≤ _
  rw [hvol] at hmul
  omega

/-- Centering is optional for correctness: integer butterflies commute with
reduction to any modulus, including when intermediate differences are negative. -/
theorem walshButterfly_add_sub_mod (m x y : ℤ) :
    (x+y)%m = (x%m+y%m)%m ∧ (x-y)%m = (x%m-y%m)%m := by
  exact ⟨Int.add_emod x y m, Int.sub_emod x y m⟩


@[simp]
theorem walshStageLastBlocks {bits stage : ℕ} (hs : stage+1 = bits) :
    (2 : ℕ)^(bits-(stage+1)) = 1 := by
  rw [hs, Nat.sub_self, pow_zero]

end APSPResearch

end

/-! ### merged from `WalshContiguousButterfly` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- Appending the last bit adds exactly the contiguous half-table offset. -/
theorem walshWordIndex_snoc {n : ℕ} (word : Fin n → Bool) (b : Bool) :
    (walshWordIndex (n+1) (Fin.snoc word b)).val =
      (walshWordIndex n word).val+(if b then 2^n else 0) := by
  simp only [walshWordIndex, Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.refl_symm,
    Equiv.refl_apply, finFunctionFinEquiv_apply, Function.comp_apply, Fin.sum_univ_castSucc,
    Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
  cases b <;> simp [finTwoEquiv]

private def walshWordSnocEquiv (n : ℕ) : ((Fin n → Bool) × Bool) ≃ (Fin (n+1) → Bool) where
  toFun p := Fin.snoc p.1 p.2
  invFun f := (fun i => f i.castSucc, f (Fin.last n))
  left_inv p := by simp
  right_inv f := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

/-- The same Walsh transform can be computed from two contiguous halves.
This is the recurrence for the increasing-stride in-place butterfly. -/
theorem walshContiguousButterfly_get {R : Type} [CommRing R] (n : ℕ)
    (input : (Fin (n+1) → Bool) → R) (word : Fin n → Bool) (high : Bool) :
    (walshButterfly (n+1) input).get (walshWordIndex (n+1) (Fin.snoc word high)) =
      let lo := (walshButterfly n (fun x => input (Fin.snoc x false))).get (walshWordIndex n word)
      let hi := (walshButterfly n (fun x => input (Fin.snoc x true))).get (walshWordIndex n word)
      if high then lo-hi else lo+hi := by
  simp only [walshButterfly_get]
  let f := fun x : Fin (n+1) → Bool => (binaryWalsh x (Fin.snoc word high) : R)*input x
  change (∑ x, f x) = _
  rw [← Equiv.sum_comp (walshWordSnocEquiv n) f, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, f, walshWordSnocEquiv, Equiv.coe_fn_mk,
    binaryWalsh, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  cases high <;> simp [Finset.sum_add_distrib, sub_eq_add_neg, add_comm]

/-- The contiguous recurrence in natural-address form for one transformed block. -/
def walshAddressValue {R : Type} [CommRing R] (n : ℕ) (input : ℕ → R)
    (frequency : Fin (2^n)) : R :=
  (walshButterfly n (fun x => input (walshWordIndex n x).val)).get frequency

theorem walshAddressValue_step {R : Type} [CommRing R] (n : ℕ) (input : ℕ → R)
    (frequency : Fin (2^n)) (high : Bool) :
    walshAddressValue (n+1) input
      ⟨frequency.val+(if high then 2^n else 0), by
        rw [pow_succ]; cases high <;> simp <;> omega⟩ =
      if high then walshAddressValue n input frequency -
        walshAddressValue n (fun k => input (k+2^n)) frequency
      else walshAddressValue n input frequency +
        walshAddressValue n (fun k => input (k+2^n)) frequency := by
  let word := (walshWordIndex n).symm frequency
  have hfrequency : walshWordIndex n word = frequency := Equiv.apply_symm_apply _ _
  have hindex : walshWordIndex (n+1) (Fin.snoc word high) =
      ⟨frequency.val+(if high then 2^n else 0), by
        rw [pow_succ]; cases high <;> simp <;> omega⟩ := by
    apply Fin.ext
    rw [walshWordIndex_snoc, hfrequency]
  unfold walshAddressValue
  rw [← hindex, walshContiguousButterfly_get]
  simp [walshWordIndex_snoc, hfrequency]

/-- The value at a block-local frequency after transforming each block of width `2^n`. -/
def walshBlockValue {R : Type} [CommRing R] (n : ℕ) (input : ℕ → R)
    (block : ℕ) (frequency : Fin (2^n)) : R :=
  walshAddressValue n (fun k => input (block * 2^n + k)) frequency

@[simp] theorem walshBlockValue_zero {R : Type} [CommRing R] (input : ℕ → R)
    (block : ℕ) (frequency : Fin (2^0)) : walshBlockValue 0 input block frequency = input block := by
  have hfreq : walshWordIndex 0 (fun i => Fin.elim0 i) = frequency := by
    apply Fin.ext
    have h₁ := (walshWordIndex 0 (fun i => Fin.elim0 i)).isLt
    have h₂ := frequency.isLt
    simp only [pow_zero] at h₁ h₂
    omega
  unfold walshBlockValue walshAddressValue
  rw [← hfreq, walshButterfly_get, Fintype.sum_unique]
  simp [binaryWalsh]

theorem walshBlockValue_step {R : Type} [CommRing R] (n : ℕ) (input : ℕ → R)
    (block : ℕ) (frequency : Fin (2^n)) (high : Bool) :
    walshBlockValue (n+1) input block
      ⟨frequency.val+(if high then 2^n else 0), by
        rw [pow_succ]; cases high <;> simp <;> omega⟩ =
      if high then walshBlockValue n input (2*block) frequency -
        walshBlockValue n input (2*block+1) frequency
      else walshBlockValue n input (2*block) frequency +
        walshBlockValue n input (2*block+1) frequency := by
  have hleft (k : ℕ) : block * 2^(n+1) + k = (2*block) * 2^n + k := by
    rw [pow_succ]; ac_rfl
  have hright (k : ℕ) : block * 2^(n+1) + (k + 2^n) = (2*block+1) * 2^n + k := by
    rw [Nat.add_mul, Nat.one_mul, ← hleft]
    ac_rfl
  unfold walshBlockValue
  rw [walshAddressValue_step]
  simp only [hright, hleft]

end APSPResearch

end

/-! ### merged from `OracleWalshStageSemantics` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- After a stage, each aligned block contains its Walsh transform in
block-local frequency order. All addresses are relative to the table base. -/
def WalshTableSemantics (base bits stage : ℕ) (input mem : ℕ → ℤ) : Prop :=
  ∀ (block : ℕ) (frequency : Fin (2^stage)),
    block*2^stage + frequency.val < 2^bits →
    mem (base + (block*2^stage + frequency.val)) = walshBlockValue stage input block frequency

/-- At width one the table is just its own input. -/
theorem walshTableSemantics_initial {base bits : ℕ} {input mem : ℕ → ℤ}
    (h : ∀ i < 2^bits, mem (base+i) = input i) : WalshTableSemantics base bits 0 input mem := by
  intro block frequency hIndex
  have haddr : block*2^0+frequency.val = block := by simp
  rw [haddr, walshBlockValue_zero]
  exact h block (haddr ▸ hIndex)

/-- A stage's low/high halves are consecutive old blocks, and its two
paired stores implement the Walsh block recurrence at each frequency. -/
theorem walshTableSemantics_step {base bits stage : ℕ} {input mem out : ℕ → ℤ}
    (hs : stage < bits) (h : WalshTableSemantics base bits stage input mem)
    (pairs : ∀ b < 2^(bits-(stage+1)), ∀ j < 2^stage,
      out (base+b*(2*2^stage)+j) =
        mem (base+b*(2*2^stage)+j)+mem (base+b*(2*2^stage)+2^stage+j) ∧
      out (base+b*(2*2^stage)+2^stage+j) =
        mem (base+b*(2*2^stage)+j)-mem (base+b*(2*2^stage)+2^stage+j)) :
    WalshTableSemantics base bits (stage+1) input out := by
  let width := (2 : ℕ)^stage
  let blocks := (2 : ℕ)^(bits-(stage+1))
  have hspan : blocks*(2*width) = 2^bits := walshStageGeometry hs
  have hpow : (2 : ℕ)^(stage+1) = 2*width := pow_succ' _ _
  intro b k hk
  have hb : b < blocks := by
    by_contra! hbig
    have hbad := Nat.mul_le_mul_right (2*width) hbig
    rw [hspan] at hbad
    have he := congrArg (fun n => b*n) hpow
    omega
  have hend : b*(2*width)+2*width ≤ 2^bits := by
    have hh := Nat.mul_le_mul_right (2*width) (show b+1 ≤ blocks by omega)
    rwa [Nat.add_mul, Nat.one_mul, hspan] at hh
  have hleft (j : Fin width) :
      mem (base+b*(2*width)+j.val) = walshBlockValue stage input (2*b) j := by
    have ha : (2*b)*2^stage = b*(2*width) := by dsimp [width]; ring
    simpa only [ha, ← Nat.add_assoc] using
      (h (2*b) j (by rw [ha]; have := j.isLt; omega))
  have hright (j : Fin width) :
      mem (base+b*(2*width)+width+j.val) = walshBlockValue stage input (2*b+1) j := by
    have ha : (2*b+1)*2^stage = b*(2*width)+width := by dsimp [width]; ring
    simpa only [ha, ← Nat.add_assoc] using
      (h (2*b+1) j (by rw [ha]; have := j.isLt; omega))
  by_cases hlo : k.val < width
  · let j : Fin width := ⟨k.val, hlo⟩
    have he : k = ⟨j.val+(if false then 2^stage else 0), by
        simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
        rw [hpow]
        have := j.isLt
        omega⟩ := by
      apply Fin.ext
      simp [j]
    have hrec := walshBlockValue_step stage input b j false
    simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at he hrec
    have hresult := (pairs b hb j.val j.isLt).1
    change out (base+b*(2*width)+j.val) =
      mem (base+b*(2*width)+j.val)+mem (base+b*(2*width)+width+j.val) at hresult
    rw [hleft, hright] at hresult
    have hA : base + (b * 2^(stage+1) + k.val) = base+b*(2*width)+j.val := by
      have hB := congrArg (fun n => b*n) hpow
      have hJ : j.val = k.val := rfl
      omega
    rw [hA, he, hrec]
    exact hresult
  · have hbound : k.val < 2*width := hpow ▸ (k.isLt : k.val < 2^(stage+1))
    let j : Fin width := ⟨k.val - width, by omega⟩
    have he : k = ⟨j.val+(if true then 2^stage else 0), by
        simp only [ite_true]
        rw [hpow]
        have := j.isLt
        omega⟩ := by
      apply Fin.ext
      change k.val = k.val-width+width
      omega
    have hrec := walshBlockValue_step stage input b j true
    simp only [ite_true] at he hrec
    have hresult := (pairs b hb j.val j.isLt).2
    change out (base+b*(2*width)+width+j.val) =
      mem (base+b*(2*width)+j.val)-mem (base+b*(2*width)+width+j.val) at hresult
    rw [hleft, hright] at hresult
    have hA : base + (b * 2^(stage+1) + k.val) = base+b*(2*width)+width+j.val := by
      have hB := congrArg (fun n => b*n) hpow
      have hJ : j.val = k.val-width := rfl
      omega
    rw [hA, he, hrec]
    exact hresult


/-- When the block width reaches the table size there is a single block,
giving the full table transform. -/
theorem walshTableSemantics_final {base bits : ℕ} {input mem : ℕ → ℤ}
    (h : WalshTableSemantics base bits bits input mem) (k : Fin (2^bits)) :
    mem (base+k.val) = walshAddressValue bits input k := by
  have hex := h 0 k (by simp)
  simpa [walshBlockValue] using hex

end APSPResearch

end

/-! ### merged from `OracleWalshTransformRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

theorem walshButterflyStageTime_le_loopBudget {j bits : ℕ} (hj : j < bits) :
    walshButterflyStageTime (2^j) (2^(bits-(j+1))) ≤ 64*2^bits+60 := by
  let blocks : ℕ := 2^(bits-(j+1))
  let width : ℕ := 2^j
  have hgeometry : blocks * (2*width) = 2^bits := walshStageGeometry hj
  have hwidth : 1 ≤ width := Nat.succ_le_of_lt (by dsimp [width]; positivity)
  have hblocks : blocks ≤ blocks*width := by
    simpa using Nat.mul_le_mul_left blocks hwidth
  have hdouble : 2*(blocks*width) = 2^bits := by
    rw [← hgeometry]
    ac_rfl
  change blocks*(48*width+50)+25 ≤ 64*2^bits+60
  rw [Nat.mul_add, show blocks*(48*width) = 48*(blocks*width) by ac_rfl,
    Nat.mul_comm blocks 50]
  omega

/-- The in-place RAM transform evaluates the Walsh coefficients in natural address order. -/
theorem walshTransform_meets
    {lim : Limits} {P : Program} {d entry pPow pLoop pStage pBlock base bits powers B : ℕ}
    {μ : ℕ → ℤ}
    (he : P[entry]? = some (walshButterflyInitBody pPow pLoop))
    (hp : P[pPow]? = some powTableBody)
    (hl : P[pLoop]? = some (walshButterflyLoopBody pStage))
    (hs : P[pStage]? = some (walshButterflyStageBody pBlock))
    (hb : P[pBlock]? = some walshButterflyBlockBody)
    (hdepth : d+2 < lim.depth)
    (htwo : (2 : ℤ) ≤ lim.word) (hspace : (lim.space : ℤ) ≤ lim.word)
    (hbase : base+2^bits ≤ lim.space) (hpowSpace : powers+bits ≤ lim.space)
    (hsep : Apart base (2^bits) powers bits)
    (hword : ((2^bits*B : ℕ) : ℤ) ≤ lim.word)
    (hinput : ∀ i < 2^bits, |μ (base+i)| ≤ (B : ℤ)) :
    Meets lim P entry d [base,bits,powers] μ (walshButterflyInitTime bits) (fun ret mem =>
      ret = ((2^bits : ℕ) : ℤ) ∧
      (∀ i : Fin (2^bits), mem (base+i.val) =
        walshAddressValue bits (fun k => μ (base+k)) i) ∧
      Seg mem powers (powList 2 bits) ∧ SameOutside2 μ mem base (2^bits) powers bits) := by
  let inv (j : ℕ) (mem : ℕ → ℤ) := WalshTableSemantics base bits j (fun k => μ (base+k)) mem ∧
    ∀ i < 2^bits, |mem (base+i)| ≤ ((2^j*B : ℕ) : ℤ)
  have hinit (mem : ℕ → ℤ) (h : ∀ i < 2^bits, mem (base+i) = μ (base+i)) : inv 0 mem := by
    refine ⟨walshTableSemantics_initial h, ?_⟩
    intro i hi
    simpa [h i hi] using hinput i hi
  have hstep (j : ℕ) (hj : j < bits) (mem : ℕ → ℤ) (hi : inv j mem) :
      Meets lim P pStage (d+2) [base,((2^j : ℕ) : ℤ),((2^(bits-1-j) : ℕ) : ℤ)] mem
        (64*2^bits+60) (fun _ out => inv (j+1) out ∧ SameOutside mem out base (2^bits)) := by
    rw [show bits-1-j = bits-(j+1) by omega]
    refine (walshButterflyStage_bounded_meets hs hb hdepth hj hbase hspace hword hi.2).mono
      (walshButterflyStageTime_le_loopBudget hj) ?_
    rintro _ out ⟨hpairs, hbound, hframe⟩
    exact ⟨⟨walshTableSemantics_step hj hi.1 hpairs, hbound⟩, hframe⟩
  refine (walshButterflyInit_meets inv he hp hl (by omega) htwo hspace hbase hpowSpace hsep
    hinit hstep).mono le_rfl ?_
  rintro ret mem ⟨hret, hsem, hpow, hframe⟩
  exact ⟨hret, walshTableSemantics_final hsem.1, hpow, hframe⟩

end APSPResearch

end

/-! ### merged from `HighRunDictionary` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open scoped BigOperators Matrix
open APSP.PriceCertificate

def highNormalWeight {R : Type} [CommRing R]
    (label : Option (Bool × Bool)) (a : Fin 4) : R :=
  alignedNormalForm label (fun x => if x = a then 1 else 0)

def highOppositeWeight {R : Type} [CommRing R]
    (label : Option (Bool × Bool)) (b : Fin 3) : R :=
  alignedOppositeForm label (fun x => if x = b then 1 else 0)

def highWalshKernel {R : Type} [CommRing R]
    (label : Option (Bool × Bool)) (a : Fin 4) (b : Fin 3) : R :=
  match label with
  | none => (alignedInnerCoefficient a b : R)
  | some p => (alignedOuterCoefficient p a b : R)

private theorem highWalshKernel_eq_sum {R : Type} [CommRing R]
    (label : Option (Bool × Bool)) (a : Fin 4) (b : Fin 3) :
    (∑ s : Option (Bool × Bool), if label = none ∨ s = label then
      (highNormalWeight s a : R) * highOppositeWeight s b else 0) =
      highWalshKernel label a b := by
  cases label with
  | none =>
    simp only [true_or, ite_true, highNormalWeight, highOppositeWeight, highWalshKernel]
    rw [alignedFiveTerm]
    fin_cases a <;> fin_cases b <;> simp [alignedInnerKernel, alignedInnerCoefficient]
  | some p =>
    simp only [Option.some_ne_none, false_or, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      highWalshKernel, highNormalWeight, highOppositeWeight]
    rcases p with ⟨p,q⟩
    cases p <;> cases q <;> fin_cases a <;> fin_cases b <;>
      norm_num [alignedOuterCoefficient, alignedNormalForm, alignedOppositeForm]

open Classical in
/-- The tensor of the locator kernels is the sum of the matched normal and
opposite product forms on the locator's descendants. -/
theorem highWalshKernel_tensor {I R : Type} [Fintype I] [DecidableEq I] [CommRing R]
    (query : I → Option (Bool × Bool)) (x : I → Fin 4) (y : I → Fin 3) :
    (∑ leaf : I → Option (Bool × Bool), if AlignedDescends query leaf then
      (∏ i, (highNormalWeight (leaf i) (x i) : R)) *
        (∏ i, highOppositeWeight (leaf i) (y i)) else 0) =
      ∏ i, highWalshKernel (query i) (x i) (y i) := by
  simp_rw [← highWalshKernel_eq_sum]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro leaf _
  have he (i : I) : query i = none ∨ leaf i = query i ↔
      ∀ label, query i = some label → leaf i = some label := by
    cases query i <;> simp
  by_cases h : AlignedDescends query leaf
  · rw [if_pos h, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    exact (if_pos ((he i).2 (h i))).symm
  · rw [if_neg h]
    have hn : ¬ ∀ i, query i = none ∨ leaf i = query i := by
      intro hall
      exact h (fun i => (he i).1 (hall i))
    obtain ⟨i,hi⟩ := not_forall.mp hn
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

abbrev WalshSuffixLeaf (L : ℕ) := (Fin L ⊕ Fin L) → Option (Bool × Bool)

abbrev WalshOperandWords (L : ℕ) := (Fin L → Fin 4) × (Fin L → Fin 3)

/-- The left constant-coefficient dictionary applies the normal forms on the
first half of the suffix base and the opposite forms on the second half. -/
noncomputable def highWalshLeftDictionary {R : Type} [CommRing R] {L : ℕ}
    (operand : WalshOperandWords L → R) (leaf : WalshSuffixLeaf L) : R :=
  ∑ raw, operand raw * ((∏ i, highNormalWeight (leaf (.inl i)) (raw.1 i)) *
    (∏ i, highOppositeWeight (leaf (.inr i)) (raw.2 i)))

/-- The right operand supplies the opposite forms on the first half and
the normal forms on the second half. -/
noncomputable def highWalshRightDictionary {R : Type} [CommRing R] {L : ℕ}
    (operand : WalshOperandWords L → R) (leaf : WalshSuffixLeaf L) : R :=
  ∑ raw, operand raw * ((∏ i, highOppositeWeight (leaf (.inl i)) (raw.2 i)) *
    (∏ i, highNormalWeight (leaf (.inr i)) (raw.1 i)))

set_option backward.isDefEq.respectTransparency false in
open Classical in
/-- A global leaf filter can be applied either to dictionary products
or to the tensor of letter weights inside the raw-word contraction. -/
theorem highWalshDictionary_filtered_sum {R : Type} [CommRing R] {L : ℕ}
    (left right : WalshOperandWords L → R) (keep : WalshSuffixLeaf L → Prop) [DecidablePred keep] :
    (∑ leaf, if keep leaf then
      highWalshLeftDictionary left leaf * highWalshRightDictionary right leaf else 0) =
    ∑ u : WalshOperandWords L, ∑ v : WalshOperandWords L, left u * right v *
      ∑ leaf, if keep leaf then
        ((∏ i, highNormalWeight (leaf (.inl i)) (u.1 i)) *
          ∏ i, highNormalWeight (leaf (.inr i)) (v.1 i)) *
        ((∏ i, highOppositeWeight (leaf (.inl i)) (v.2 i)) *
          ∏ i, highOppositeWeight (leaf (.inr i)) (u.2 i)) else 0 := by
  let W (leaf : WalshSuffixLeaf L) (u v : WalshOperandWords L) :=
    (left u * ((∏ i, highNormalWeight (leaf (.inl i)) (u.1 i)) *
      (∏ i, highOppositeWeight (leaf (.inr i)) (u.2 i)))) *
    (right v * ((∏ i, highOppositeWeight (leaf (.inl i)) (v.2 i)) *
      (∏ i, highNormalWeight (leaf (.inr i)) (v.1 i))))
  have hs (leaf : WalshSuffixLeaf L) :
      (if keep leaf then
        highWalshLeftDictionary left leaf * highWalshRightDictionary right leaf else 0) =
      ∑ u, ∑ v, if keep leaf then W leaf u v else 0 := by
    by_cases h : keep leaf
    · simp only [h, ite_true, highWalshLeftDictionary, highWalshRightDictionary, W]
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
    · simp [h]
  simp_rw [hs, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro leaf _
  by_cases h : keep leaf
  · simp only [h, ite_true, W]
    ac_rfl
  · simp [h]

set_option backward.isDefEq.respectTransparency false in
open Classical in
theorem highWalshDictionary_pair_sum {R : Type} [CommRing R] {L : ℕ}
    (left right : WalshOperandWords L → R) (query : WalshSuffixLeaf L) :
    (∑ leaf, if AlignedDescends query leaf then
      highWalshLeftDictionary left leaf * highWalshRightDictionary right leaf else 0) =
      ∑ u : WalshOperandWords L, ∑ v : WalshOperandWords L, left u * right v *
        ((∏ i, highWalshKernel (query (.inl i)) (u.1 i) (v.2 i)) *
         (∏ i, highWalshKernel (query (.inr i)) (v.1 i) (u.2 i))) := by
  let norm (u v : WalshOperandWords L) : Fin L ⊕ Fin L → Fin 4 := Sum.elim u.1 v.1
  let opp (u v : WalshOperandWords L) : Fin L ⊕ Fin L → Fin 3 := Sum.elim v.2 u.2
  have hkernel (u v : WalshOperandWords L) :=
    highWalshKernel_tensor (R := R) query (norm u v) (opp u v)
  simp only [Fintype.prod_sum_type, norm, opp, Sum.elim_inl, Sum.elim_inr] at hkernel
  rw [highWalshDictionary_filtered_sum]
  simp_rw [hkernel]

def highWalshQueryHalf {M k : ℕ} (Q : WalshBandBlock M k)
    (normal signs : Fin k → Bool) : Fin (M+k) → Option (Bool × Bool) :=
  (Sum.elim (fun _ : Fin M => none) (fun j : Fin k => some (normal j,signs j))) ∘
    (binaryLocatorIndex M k Q).symm

private theorem highWalshQueryHalf_kernel {R : Type} [CommRing R] {M k : ℕ}
    (Q : WalshBandBlock M k) (normal signs : Fin k → Bool) (w : AlignedRawHalf M k) :
    (∏ i : Fin (M+k), (highWalshKernel (highWalshQueryHalf Q normal signs i)
      (w.1 ((binaryLocatorIndex M k Q).symm i))
      (w.2 ((binaryLocatorIndex M k Q).symm i)) : R)) =
      (walshHalfKernel normal signs w : R) := by
  let e := binaryLocatorIndex M k Q
  rw [← Equiv.prod_comp e (fun i => (highWalshKernel (highWalshQueryHalf Q normal signs i)
    (w.1 (e.symm i)) (w.2 (e.symm i)) : R))]
  simp only [Fintype.prod_sum_type, highWalshQueryHalf, Function.comp_apply,
    Equiv.symm_apply_apply, highWalshKernel, Sum.elim_inl, Sum.elim_inr,
    walshHalfKernel, Int.cast_mul, Int.cast_prod, e]

private def highWalshRawHalfEquiv {M k : ℕ} (Q : WalshBandBlock M k) :
    AlignedRawHalf M k ≃ WalshOperandWords (M+k) :=
  Equiv.prodCongr
    (Equiv.arrowCongr (binaryLocatorIndex M k Q) (Equiv.refl (Fin 4)))
    (Equiv.arrowCongr (binaryLocatorIndex M k Q) (Equiv.refl (Fin 3)))

private def highWalshRawPairEquiv {M k : ℕ} (QL QR : WalshBandBlock M k) :
    (AlignedRawHalf M k × AlignedRawHalf M k) ≃
      (WalshOperandWords (M+k) × WalshOperandWords (M+k)) :=
  (Equiv.prodCongr (highWalshRawHalfEquiv QL) (highWalshRawHalfEquiv QR)).trans
    ⟨fun p => ((p.1.1,p.2.2),(p.2.1,p.1.2)), fun p => ((p.1.1,p.2.2),(p.2.1,p.1.2)),
      fun _ => rfl, fun _ => rfl⟩

set_option backward.isDefEq.respectTransparency false in
open Classical in
/-- The descendant dictionary identity applies to any two raw operand
arrays, including arrays cropped independently before encoding. -/
theorem highWalshRawDictionary_correct {R : Type} [CommRing R] {M k : ℕ}
    (leftRaw rightRaw : WalshOperandWords (M+k) → R) (QL QR : WalshBandBlock M k)
    (normalL normalR signsL signsR : Fin k → Bool) :
    let query := Sum.elim (highWalshQueryHalf QL normalL signsL)
      (highWalshQueryHalf QR normalR signsR)
    let eL := (binaryLocatorIndex M k QL).symm
    let eR := (binaryLocatorIndex M k QR).symm
    (∑ l : AlignedRawHalf M k, ∑ r : AlignedRawHalf M k,
      (↑(walshHalfKernel normalL signsL l * walshHalfKernel normalR signsR r) : R) *
      (leftRaw (l.1 ∘ eL, r.2 ∘ eR) * rightRaw (r.1 ∘ eR, l.2 ∘ eL))) =
      ∑ leaf, if AlignedDescends query leaf then
        highWalshLeftDictionary leftRaw leaf * highWalshRightDictionary rightRaw leaf else 0 := by
  dsimp only
  rw [highWalshDictionary_pair_sum]
  let eL := (binaryLocatorIndex M k QL).symm
  let eR := (binaryLocatorIndex M k QR).symm
  let f (p : AlignedRawHalf M k × AlignedRawHalf M k) :=
    (↑(walshHalfKernel normalL signsL p.1 * walshHalfKernel normalR signsR p.2) : R) *
      (leftRaw (p.1.1 ∘ eL, p.2.2 ∘ eR) * rightRaw (p.2.1 ∘ eR, p.1.2 ∘ eL))
  let g (p : WalshOperandWords (M+k) × WalshOperandWords (M+k)) :=
    leftRaw p.1 * rightRaw p.2 *
    ((∏ i, highWalshKernel (highWalshQueryHalf QL normalL signsL i) (p.1.1 i) (p.2.2 i)) *
     (∏ i, highWalshKernel (highWalshQueryHalf QR normalR signsR i) (p.2.1 i) (p.1.2 i)))
  change (∑ l, ∑ r, f (l,r)) = (∑ u, ∑ v, g (u,v))
  rw [← Fintype.sum_prod_type f, ← Fintype.sum_prod_type g]
  apply Fintype.sum_equiv (highWalshRawPairEquiv QL QR)
  rintro ⟨l,r⟩
  dsimp only [f]
  unfold g
  have hL := highWalshQueryHalf_kernel (R := R) QL normalL signsL l
  have hR := highWalshQueryHalf_kernel (R := R) QR normalR signsR r
  let A := leftRaw (l.1 ∘ eL, r.2 ∘ eR)
  let B := rightRaw (r.1 ∘ eR, l.2 ∘ eL)
  change (↑(walshHalfKernel normalL signsL l * walshHalfKernel normalR signsR r) : R) *
      (A * B) = A * B *
        ((∏ i, highWalshKernel (highWalshQueryHalf QL normalL signsL i)
          (l.1 (eL i)) (l.2 (eL i))) *
         (∏ i, highWalshKernel (highWalshQueryHalf QR normalR signsR i)
          (r.1 (eR i)) (r.2 (eR i))))
  rw [hL,hR,Int.cast_mul]
  ac_rfl

set_option backward.isDefEq.respectTransparency false in
open Classical in
/-- A fixed run's signed-word contraction equals the sum of matched base
products extending its global locator. The two dictionaries are independent
of the locator and can be reused for every request in the band pair. -/
theorem highWalshRunDictionary_correct {R : Type} [CommRing R] {M k : ℕ}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform R M k) (QL QR : WalshBandBlock M k)
    (normalL normalR signsL signsR : Fin k → Bool) (run : ℤ) :
    let query := Sum.elim (highWalshQueryHalf QL normalL signsL)
      (highWalshQueryHalf QR normalR signsR)
    let leftRaw (u : WalshOperandWords (M+k)) :=
      walshGlobalOperand false good Γ Ξ left run u.1 u.2
    let rightRaw (v : WalshOperandWords (M+k)) :=
      walshGlobalOperand true good Γ Ξ right run v.1 v.2
    (∑ l, ∑ r, walshGlobalPairRunTerm good Γ Ξ left right QL QR normalL normalR signsL signsR l r run) =
      ∑ leaf, if AlignedDescends query leaf then
        highWalshLeftDictionary leftRaw leaf * highWalshRightDictionary rightRaw leaf else 0 :=
  highWalshRawDictionary_correct
    (fun u => walshGlobalOperand false good Γ Ξ left run u.1 u.2)
    (fun v => walshGlobalOperand true good Γ Ξ right run v.1 v.2)
    QL QR normalL normalR signsL signsR

/-- Crop one operand using its own two globally indexed raw words. -/
def highWalshCrop {R : Type} [Zero R] {L : ℕ} (normalCap oppositeCap : ℕ)
    (operand : WalshOperandWords L → R) (word : WalshOperandWords L) : R :=
  if (alignedNormalRare word.1).card ≤ normalCap ∧ (alignedOppositeRare word.2).card ≤ oppositeCap
    then operand word else 0

open Classical in
/-- The cropped run used by the translated batch is a descendant sum
of products of independently cropped dictionaries. -/
theorem highWalshCroppedRunDictionary_correct {R : Type} [CommRing R] {M k : ℕ}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform R M k) (QL QR : WalshBandBlock M k)
    (normalL normalR signsL signsR : Fin k → Bool) (run : ℤ) (capL capR : ℕ) :
    let query := Sum.elim (highWalshQueryHalf QL normalL signsL)
      (highWalshQueryHalf QR normalR signsR)
    let leftRaw := highWalshCrop capL capR (fun u => walshGlobalOperand false good Γ Ξ left run u.1 u.2)
    let rightRaw := highWalshCrop capR capL (fun v => walshGlobalOperand true good Γ Ξ right run v.1 v.2)
    (∑ l, ∑ r, if (alignedNormalRare l.1).card ≤ capL ∧ (alignedNormalRare r.1).card ≤ capR ∧
        (alignedOppositeRare l.2).card ≤ capL ∧ (alignedOppositeRare r.2).card ≤ capR then
      walshGlobalPairRunTerm good Γ Ξ left right QL QR normalL normalR signsL signsR l r run
      else 0) =
    ∑ leaf, if AlignedDescends query leaf then
      highWalshLeftDictionary leftRaw leaf * highWalshRightDictionary rightRaw leaf else 0 := by
  dsimp only
  rw [← highWalshRawDictionary_correct _ _ QL QR normalL normalR signsL signsR]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro r _
  simp only [highWalshCrop, walshRare_normal_card, walshRare_opposite_card, walshGlobalPairRunTerm]
  split_ifs <;> simp_all

/-- Reindexing the sites of a query preserves exactly its descendant set. -/
theorem highWalsh_descends_reindex {I : Type} {L : ℕ}
    (position : (Fin L ⊕ Fin L) ≃ I) (query word : I → Option (Bool × Bool)) :
    AlignedDescends (query ∘ position) (word ∘ position) ↔ AlignedDescends query word := by
  constructor
  · intro h i label hi
    have h' := h (position.symm i) label
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at h'
    exact h' hi
  · intro h i label hi
    exact h (position i) label hi

open Classical in
/-- A shared table can be seeded with an integer observation of the matched
dictionary products, for example a selected cyclic coefficient. The site
equivalence lets the table use its own linear order for offset ranking. -/
theorem highWalshDictionary_redistribution {I G R : Type} [Fintype I] [LinearOrder I]
    [CommRing R] {L : ℕ} (position : (Fin L ⊕ Fin L) ≃ I)
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (query : I → Option (Bool × Bool)) (a t : ℕ) (hat : a ≤ t)
    (left right : WalshOperandWords L → R) (observe : R → ℤ)
    (hc : ∀ key : AlignedHighBoxKey (alignedBasePrivateSites query) a,
      AlignedBaseWithinCaps sites cap
        ((alignedDescendantEquiv query).symm ((alignedTargetOrderEquiv a).symm key).val).val) :
    let value := fun leaf : I → Option (Bool × Bool) =>
      observe (highWalshLeftDictionary left (leaf ∘ position) *
        highWalshRightDictionary right (leaf ∘ position))
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let H := Fintype.card (alignedBasePrivateSites query)
    let seed := alignedSharedRedistributionSeed H (ordinaryLeafSites query).card a t value
    let table := alignedCappedZetaTable sites cap seed
    (∑ key : AlignedHighBoxKey (alignedBasePrivateSites query) a,
      let base := (alignedDescendantEquiv query).symm ((alignedTargetOrderEquiv a).symm key).val
      table.get (ranking ⟨base.val, hc key⟩)) =
      (H.factorial : ℤ) *
        ∑ u ∈ Finset.univ.filter
          (fun u : alignedBasePrivateSites query → Option (Bool × Bool) =>
            t ≤ (ordinaryLeafSites u).card), value ((alignedDescendantEquiv query).symm u).val :=
  alignedSharedRedistribution_keySum sites cap query a t hat
    (fun leaf => observe (highWalshLeftDictionary left (leaf ∘ position) *
      highWalshRightDictionary right (leaf ∘ position))) hc

/-- When the query has a private block and a fixed ordinary block, its
descendants are determined by the labels on the private block. -/
def highWalshFixedOuterEquiv {A B I : Type*} (position : A ⊕ B ≃ I)
    (labels : B → Bool × Bool) :
    (A → Option (Bool × Bool)) ≃
      {word // AlignedDescends (Sum.elim (fun _ => none) (some ∘ labels) ∘ position.symm) word} where
  toFun inner := ⟨Sum.elim inner (some ∘ labels) ∘ position.symm, by
    intro i label hi
    obtain ⟨j,rfl⟩ := position.surjective i
    cases j <;> simp at hi ⊢
    exact hi⟩
  invFun word i := word.val (position (.inl i))
  left_inv inner := by
    funext i
    simp
  right_inv word := by
    apply Subtype.ext
    funext i
    obtain ⟨j,rfl⟩ := position.surjective i
    cases j with
    | inl j => simp
    | inr j =>
      have hq : (Sum.elim (fun _ : A => none) (some ∘ labels) ∘ position.symm)
          (position (.inr j)) = some (labels j) := by simp
      simpa using (word.property _ _ hq).symm

/-- The inner-site count agrees with the global count at the same cutoff. -/
theorem highWalshFixedOuterEquiv_count {A B I : Type*} [Fintype A] [Fintype I]
    [DecidableEq I] (position : A ⊕ B ≃ I) (labels : B → Bool × Bool)
    (inner : A → Option (Bool × Bool)) :
    (Finset.univ.filter (fun i =>
      (Sum.elim (fun _ => none) (some ∘ labels) ∘ position.symm) i = none ∧
      (highWalshFixedOuterEquiv position labels inner).val i ≠ none)).card =
    (Finset.univ.filter (fun a => inner a ≠ none)).card := by
  let e := Function.Embedding.inl.trans position.toEmbedding
  have hmap : (Finset.univ.filter (fun a => inner a ≠ none)).map e =
      Finset.univ.filter (fun i =>
        (Sum.elim (fun _ => none) (some ∘ labels) ∘ position.symm) i = none ∧
        (highWalshFixedOuterEquiv position labels inner).val i ≠ none) := by
    ext i
    rw [Finset.mem_filter]
    obtain ⟨j,rfl⟩ := position.surjective i
    cases j with
    | inl a =>
      simp [e, highWalshFixedOuterEquiv, Finset.mem_map, Finset.mem_filter]
    | inr b =>
      simp [e, highWalshFixedOuterEquiv, Finset.mem_map, Finset.mem_filter]
  rw [← hmap, Finset.card_map]

/-- Transport a product of letter weights to the two local blocks. -/
theorem highWalshFixedOuter_product {A B I R : Type*} [Fintype A] [Fintype B] [Fintype I]
    [CommMonoid R] (position : A ⊕ B ≃ I) (inner : A → Option (Bool × Bool))
    (labels : B → Bool × Bool) (weight : I → Option (Bool × Bool) → R) :
    (∏ i, weight i ((Sum.elim inner (some ∘ labels) ∘ position.symm) i)) =
      (∏ a, weight (position (.inl a)) (inner a)) *
      ∏ b, weight (position (.inr b)) (some (labels b)) := by
  rw [← Equiv.prod_comp position]
  simp only [Fintype.prod_sum_type, Function.comp_apply, Equiv.symm_apply_apply,
    Sum.elim_inl, Sum.elim_inr]

open Classical in
/-- Sum the cutoff-filtered global leaf weights in local inner coordinates. -/
theorem highWalshFixedOuter_sum {A B I R : Type*} [Fintype A] [Fintype I] [DecidableEq A]
    [DecidableEq I] [AddCommMonoid R] (position : A ⊕ B ≃ I) (labels : B → Bool × Bool)
    (cutoff : ℕ) (weight : (I → Option (Bool × Bool)) → R) :
    let query := Sum.elim (fun _ : A => none) (some ∘ labels) ∘ position.symm
    (∑ word : I → Option (Bool × Bool),
      if AlignedDescends query word ∧
        cutoff ≤ (Finset.univ.filter (fun i => query i = none ∧ word i ≠ none)).card then
        weight word else 0) =
      ∑ inner : A → Option (Bool × Bool),
        if cutoff ≤ (Finset.univ.filter (fun i => inner i ≠ none)).card then
          weight (Sum.elim inner (some ∘ labels) ∘ position.symm) else 0 := by
  dsimp only
  symm
  let e := highWalshFixedOuterEquiv position labels
  apply Fintype.sum_of_injective (Subtype.val ∘ e) (Subtype.val_injective.comp e.injective)
  · intro word hout
    have hn : ¬AlignedDescends (Sum.elim (fun _ : A => none) (some ∘ labels) ∘ position.symm) word := by
      intro h
      obtain ⟨inner, hi⟩ := e.surjective ⟨word, h⟩
      exact hout ⟨inner, congrArg Subtype.val hi⟩
    simp [hn]
  · intro inner
    have h := (e inner).property
    simp only [Function.comp_apply, h, true_and, e]
    erw [highWalshFixedOuterEquiv_count position labels inner]
    by_cases hc : cutoff ≤ (Finset.univ.filter (fun a => inner a ≠ none)).card <;>
      simp [hc, highWalshFixedOuterEquiv]

/-- Place the two inner halves first and the two fixed outer halves last,
then map them to the two global band locators. -/
def highWalshSiteEquiv {M k : ℕ} (QL QR : WalshBandBlock M k) :
    ((Fin M ⊕ Fin M) ⊕ (Fin k ⊕ Fin k)) ≃ (Fin (M+k) ⊕ Fin (M+k)) :=
  (Equiv.sumSumSumComm (Fin M) (Fin M) (Fin k) (Fin k)).trans
    (Equiv.sumCongr (binaryLocatorIndex M k QL) (binaryLocatorIndex M k QR))

theorem highWalshQuery_eq_fixedOuter {M k : ℕ} (QL QR : WalshBandBlock M k)
    (normalL normalR signsL signsR : Fin k → Bool) :
    Sum.elim (highWalshQueryHalf QL normalL signsL) (highWalshQueryHalf QR normalR signsR) =
      (Sum.elim (fun _ => none) (some ∘
        Sum.elim (fun j => (normalL j, signsL j)) (fun j => (normalR j, signsR j)))) ∘
        (highWalshSiteEquiv QL QR).symm := by
  funext i
  obtain ⟨j,rfl⟩ := (highWalshSiteEquiv QL QR).surjective i
  rcases j with (j | j) | (j | j) <;>
    simp [highWalshQueryHalf, highWalshSiteEquiv, Equiv.sumSumSumComm]

open Classical in
/-- Expand a cutoff-filtered dictionary over its actual raw operand words.
The outer factors are fixed by the locator and the cutoff is entirely on
the two inner halves. -/
theorem highWalshDictionary_local_sum {R : Type} [CommRing R] {M k : ℕ}
    (left right : WalshOperandWords (M+k) → R) (QL QR : WalshBandBlock M k)
    (normalL normalR signsL signsR : Fin k → Bool) (cutoff : ℕ) :
    let query := Sum.elim (highWalshQueryHalf QL normalL signsL)
      (highWalshQueryHalf QR normalR signsR)
    let position := highWalshSiteEquiv QL QR
    let labels := Sum.elim (fun j => (normalL j, signsL j)) (fun j => (normalR j, signsR j))
    let weight := fun (u v : WalshOperandWords (M+k)) i label =>
      match i with
      | .inl j => highNormalWeight label (u.1 j) * highOppositeWeight label (v.2 j)
      | .inr j => highNormalWeight label (v.1 j) * highOppositeWeight label (u.2 j)
    (∑ word, if AlignedDescends query word ∧
        cutoff ≤ (Finset.univ.filter (fun i => query i = none ∧ word i ≠ none)).card then
      highWalshLeftDictionary left word * highWalshRightDictionary right word else 0) =
    ∑ u, ∑ v, left u * right v *
      ((∏ j, weight u v (position (.inr j)) (some (labels j))) *
        ∑ inner : (Fin M ⊕ Fin M) → Option (Bool × Bool),
          if cutoff ≤ (Finset.univ.filter (fun i => inner i ≠ none)).card then
            ∏ i, weight u v (position (.inl i)) (inner i) else 0) := by
  dsimp only
  let query := Sum.elim (highWalshQueryHalf QL normalL signsL)
      (highWalshQueryHalf QR normalR signsR)
  erw [highWalshDictionary_filtered_sum left right
    (fun word => AlignedDescends query word ∧
      cutoff ≤ (Finset.univ.filter (fun i => query i = none ∧ word i ≠ none)).card)]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  congr 1
  have hp (word : WalshSuffixLeaf (M+k)) :
      ((∏ i, (highNormalWeight (word (.inl i)) (u.1 i) : R)) *
        ∏ i, highNormalWeight (word (.inr i)) (v.1 i)) *
      ((∏ i, highOppositeWeight (word (.inl i)) (v.2 i)) *
        ∏ i, highOppositeWeight (word (.inr i)) (u.2 i)) =
      ∏ i : Fin (M+k) ⊕ Fin (M+k), match i with
        | .inl j => highNormalWeight (word i) (u.1 j) * highOppositeWeight (word i) (v.2 j)
        | .inr j => highNormalWeight (word i) (v.1 j) * highOppositeWeight (word i) (u.2 j) := by
    rw [Fintype.prod_sum_type]
    simp only [Finset.prod_mul_distrib]
    ac_rfl
  simp_rw [hp]
  dsimp only [query]
  simp only [highWalshQuery_eq_fixedOuter]
  erw [highWalshFixedOuter_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro inner _
  split_ifs
  · let weight (i : Fin (M+k) ⊕ Fin (M+k)) (label : Option (Bool × Bool)) : R :=
      match i with
      | .inl j => highNormalWeight label (u.1 j) * highOppositeWeight label (v.2 j)
      | .inr j => highNormalWeight label (v.1 j) * highOppositeWeight label (u.2 j)
    exact (highWalshFixedOuter_product (highWalshSiteEquiv QL QR) inner
      (Sum.elim (fun j => (normalL j, signsL j)) (fun j => (normalR j, signsR j))) weight).trans
      (mul_comm _ _)
  · rw [mul_zero]

/-- The local ordinary count can be computed directly from the global
query and descendant words. Only positions private in the query count. -/
theorem highWalsh_descendantOrdinary_card {I : Type*} [Fintype I] [DecidableEq I]
    (query : I → Option (Bool × Bool)) (word : {word // AlignedDescends query word}) :
    (ordinaryLeafSites (alignedDescendantEquiv query word)).card =
      (Finset.univ.filter (fun i => query i = none ∧ word.val i ≠ none)).card := by
  have hmap :
      (ordinaryLeafSites (alignedDescendantEquiv query word)).map
        (Function.Embedding.subtype (· ∈ alignedBasePrivateSites query)) =
      Finset.univ.filter (fun i => query i = none ∧ word.val i ≠ none) := by
    ext i
    constructor
    · intro hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
      have hq := j.property
      have hw := (Finset.mem_filter.mp hj).2
      simp only [alignedDescendantEquiv] at hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨(Finset.mem_filter.mp hq).2, Option.isSome_iff_ne_none.mp hw⟩⟩
    · intro hi
      obtain ⟨_,hq,hw⟩ := Finset.mem_filter.mp hi
      have hq' : i ∈ alignedBasePrivateSites query :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩
      refine Finset.mem_map.mpr ⟨⟨i,hq'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      exact Option.isSome_iff_ne_none.mpr hw
  rw [← hmap, Finset.card_map]

open Classical in
/-- A cutoff on the local descendant sites can be evaluated as a sum in
the global dictionary coordinates. This is the same cutoff used by the
shared redistribution theorem. -/
theorem highWalshDictionary_cutoff_reindex {I R : Type} [Fintype I] [DecidableEq I]
    [CommRing R] {L : ℕ} (position : (Fin L ⊕ Fin L) ≃ I)
    (query : I → Option (Bool × Bool)) (t : ℕ)
    (left right : WalshOperandWords L → R) (observe : R → ℤ) :
    (∑ u ∈ Finset.univ.filter
      (fun u : alignedBasePrivateSites query → Option (Bool × Bool) =>
        t ≤ (ordinaryLeafSites u).card),
      observe (highWalshLeftDictionary left (((alignedDescendantEquiv query).symm u).val ∘ position) *
        highWalshRightDictionary right (((alignedDescendantEquiv query).symm u).val ∘ position))) =
    ∑ word : I → Option (Bool × Bool),
      if AlignedDescends query word then
        if t ≤ (Finset.univ.filter (fun i => query i = none ∧ word i ≠ none)).card then
          observe (highWalshLeftDictionary left (word ∘ position) *
            highWalshRightDictionary right (word ∘ position)) else 0
      else 0 := by
  rw [Finset.sum_filter]
  calc
    _ = ∑ word : {word // AlignedDescends query word},
      if t ≤ (ordinaryLeafSites ((alignedDescendantEquiv query) word)).card then
        observe (highWalshLeftDictionary left (word.val ∘ position) *
          highWalshRightDictionary right (word.val ∘ position)) else 0 := by
      apply Fintype.sum_equiv (alignedDescendantEquiv query).symm
      intro u
      simp only [Equiv.apply_symm_apply]
    _ = _ := by
      apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
      · intro word hn
        have h : ¬AlignedDescends query word := fun hp => hn ⟨⟨word, hp⟩, rfl⟩
        simp [h]
      · intro word
        simp only [word.property, ite_true, highWalsh_descendantOrdinary_card]

open Classical in
/-- Reading and summing compatible table entries gives the factorial-scaled
high contribution in global dictionary coordinates. -/
theorem highWalshDictionary_redistribution_global {I G R : Type} [Fintype I] [LinearOrder I]
    [CommRing R] {L : ℕ} (position : (Fin L ⊕ Fin L) ≃ I)
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (query : I → Option (Bool × Bool)) (a t : ℕ) (hat : a ≤ t)
    (left right : WalshOperandWords L → R) (observe : R → ℤ)
    (hc : ∀ key : AlignedHighBoxKey (alignedBasePrivateSites query) a,
      AlignedBaseWithinCaps sites cap
        ((alignedDescendantEquiv query).symm ((alignedTargetOrderEquiv a).symm key).val).val) :
    let value := fun leaf : I → Option (Bool × Bool) =>
      observe (highWalshLeftDictionary left (leaf ∘ position) *
        highWalshRightDictionary right (leaf ∘ position))
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let H := Fintype.card (alignedBasePrivateSites query)
    let seed := alignedSharedRedistributionSeed H (ordinaryLeafSites query).card a t value
    let table := alignedCappedZetaTable sites cap seed
    (∑ key : AlignedHighBoxKey (alignedBasePrivateSites query) a,
      let base := (alignedDescendantEquiv query).symm ((alignedTargetOrderEquiv a).symm key).val
      table.get (ranking ⟨base.val, hc key⟩)) =
      (H.factorial : ℤ) *
        ∑ word : I → Option (Bool × Bool),
          if AlignedDescends query word then
            if t ≤ (Finset.univ.filter (fun i => query i = none ∧ word i ≠ none)).card then
              value word else 0
          else 0 := by
  dsimp only
  rw [highWalshDictionary_redistribution position sites cap query a t hat left right observe hc]
  rw [highWalshDictionary_cutoff_reindex position query t left right observe]

end APSPResearch

end

/-! ### merged from `SelectorCoefficientBatch` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- Each batch row is stored once, with a direct lookup of its position
inside the coefficient bucket. -/
structure SelectorCoefficientBuckets (rows coeffs : ℕ) where
  buckets : Vector (Array (Fin rows)) coeffs
  offsets : Vector ℕ rows

def SelectorCoefficientBuckets.empty (rows coeffs : ℕ) : SelectorCoefficientBuckets rows coeffs :=
  ⟨Vector.replicate coeffs #[], Vector.replicate rows 0⟩

private def modifyCoefficientBucket {α : Type} {n : ℕ} (xs : Vector α n)
    (i : Fin n) (f : α → α) : Vector α n :=
  ⟨xs.toArray.modify i.val f, by simp⟩

private theorem modifyCoefficientBucket_eq_set {α : Type} {n : ℕ} (xs : Vector α n)
    (i : Fin n) (f : α → α) :
    modifyCoefficientBucket xs i f = xs.set i.val (f xs[i.val]) := by
  apply Vector.ext
  intro j hj
  simp only [modifyCoefficientBucket, Vector.getElem_mk, Array.getElem_modify, Vector.getElem_toArray,
    Vector.getElem_set]
  split
  · rename_i he
    subst j
    rfl
  · rfl

def SelectorCoefficientBuckets.push {rows coeffs : ℕ} (tag : Fin rows → Fin coeffs)
    (s : SelectorCoefficientBuckets rows coeffs) (u : Fin rows) :
    SelectorCoefficientBuckets rows coeffs :=
  let c := tag u
  let offset := s.buckets[c.val].size
  ⟨modifyCoefficientBucket s.buckets c (fun b => b.push u), s.offsets.set u.val offset⟩

def SelectorCoefficientBuckets.lookup {rows coeffs : ℕ} (tag : Fin rows → Fin coeffs)
    (s : SelectorCoefficientBuckets rows coeffs) (u : Fin rows) : Option (Fin rows) :=
  (s.buckets[(tag u).val])[s.offsets[u.val]]?

theorem SelectorCoefficientBuckets.lookup_push_self {rows coeffs : ℕ} (tag : Fin rows → Fin coeffs)
    (s : SelectorCoefficientBuckets rows coeffs) (u : Fin rows) :
    (s.push tag u).lookup tag u = some u := by
  simp only [push, modifyCoefficientBucket_eq_set, lookup, Vector.getElem_set_self, Array.getElem?_push_size]

set_option backward.isDefEq.respectTransparency false in
theorem SelectorCoefficientBuckets.lookup_push_other {rows coeffs : ℕ}
    (tag : Fin rows → Fin coeffs) (s : SelectorCoefficientBuckets rows coeffs)
    (u v : Fin rows) (hne : u ≠ v) (h : s.lookup tag v = some v) :
    (s.push tag u).lookup tag v = some v := by
  have huv : u.val ≠ v.val := fun h => hne (Fin.ext h)
  simp only [push, modifyCoefficientBucket_eq_set, lookup, Vector.getElem_set, if_neg huv]
  by_cases hc : (tag u).val = (tag v).val
  · have ha : tag u = tag v := Fin.ext hc
    have hb : s.buckets[(tag u).val] = s.buckets[(tag v).val] :=
      congrArg s.buckets.get ha
    rw [if_pos hc]
    refine (congrArg (fun b : Array (Fin rows) => (b.push u)[s.offsets[v.val]]?) hb).trans ?_
    rw [Array.getElem?_push]
    have hlt := (Array.getElem?_eq_some_iff.1 h).1
    rw [if_neg hlt.ne]
    exact h
  · rw [if_neg hc]
    exact h

def SelectorCoefficientBuckets.build {rows coeffs : ℕ} (tag : Fin rows → Fin coeffs) :
    SelectorCoefficientBuckets rows coeffs :=
  (List.finRange rows).foldl (push tag) (empty rows coeffs)

private theorem SelectorCoefficientBuckets.lookup_fold {rows coeffs : ℕ}
    (tag : Fin rows → Fin coeffs) (l : List (Fin rows))
    (s : SelectorCoefficientBuckets rows coeffs) (u : Fin rows)
    (hu : u ∈ l ∨ s.lookup tag u = some u) :
    (l.foldl (push tag) s).lookup tag u = some u := by
  induction l generalizing s with
  | nil => simpa using hu
  | cons v l ih =>
    apply ih (s.push tag v)
    by_cases h : v = u
    · subst v
      exact Or.inr (lookup_push_self tag s u)
    · rcases hu with hu | hu
      · exact Or.inl ((List.mem_cons.mp hu).resolve_left (Ne.symm h))
      · exact Or.inr (lookup_push_other tag s v u h hu)

theorem SelectorCoefficientBuckets.lookup_build {rows coeffs : ℕ}
    (tag : Fin rows → Fin coeffs) (u : Fin rows) : (build tag).lookup tag u = some u :=
  lookup_fold tag _ _ _ (Or.inl (List.mem_finRange u))

private theorem SelectorCoefficientBuckets.sum_size_push {rows coeffs : ℕ}
    (tag : Fin rows → Fin coeffs) (s : SelectorCoefficientBuckets rows coeffs)
    (u : Fin rows) :
    (∑ c : Fin coeffs, (s.push tag u).buckets[c.val].size) =
      (∑ c : Fin coeffs, s.buckets[c.val].size)+1 := by
  have h (c : Fin coeffs) : (s.push tag u).buckets[c.val].size =
      s.buckets[c.val].size + if c = tag u then 1 else 0 := by
    by_cases hc : c = tag u
    · subst c
      simp [push, modifyCoefficientBucket_eq_set]
    · have hv : (tag u).val ≠ c.val := fun he => hc (Fin.ext he.symm)
      simp [push, modifyCoefficientBucket_eq_set, hc, hv]
  simp_rw [h,Finset.sum_add_distrib]
  simp

private theorem SelectorCoefficientBuckets.sum_size_fold {rows coeffs : ℕ}
    (tag : Fin rows → Fin coeffs) (l : List (Fin rows))
    (s : SelectorCoefficientBuckets rows coeffs) :
    (∑ c : Fin coeffs, ((l.foldl (push tag) s).buckets[c.val]).size) =
      (∑ c : Fin coeffs, s.buckets[c.val].size) + l.length := by
  induction l generalizing s with
  | nil => simp
  | cons u l ih =>
    simp only [List.foldl_cons, ih, sum_size_push, List.length_cons]
    omega

theorem SelectorCoefficientBuckets.sum_sizes {rows coeffs : ℕ}
    (tag : Fin rows → Fin coeffs) :
    (∑ c : Fin coeffs, (build tag).buckets[c.val].size) = rows := by
  rw [build,sum_size_fold]
  simp [empty]

/-- Multiply each coefficient's compact selector by only that coefficient
of the shared job columns. Materialize the product rows for direct lookup. -/
def SelectorCoefficientBuckets.products {rows coeffs bases jobs : ℕ}
    (s : SelectorCoefficientBuckets rows coeffs)
    (run : ∀ m : ℕ, Matrix (Fin m) (Fin bases) ℤ → Matrix (Fin bases) (Fin jobs) ℤ →
      Matrix (Fin m) (Fin jobs) ℤ)
    (selector : Matrix (Fin rows) (Fin bases) ℤ)
    (column : Fin coeffs → Matrix (Fin bases) (Fin jobs) ℤ) :
    Vector (Array (Vector ℤ jobs)) coeffs :=
  Vector.ofFn fun c =>
    let bucket := s.buckets[c.val]
    let product := run bucket.size (fun u k => selector bucket[u.val] k) (column c)
    (Vector.ofFn fun u => Vector.ofFn (product u)).toArray

def coefficientSelectorBatch {rows coeffs bases jobs : ℕ} (tag : Fin rows → Fin coeffs)
    (run : ∀ m : ℕ, Matrix (Fin m) (Fin bases) ℤ → Matrix (Fin bases) (Fin jobs) ℤ →
      Matrix (Fin m) (Fin jobs) ℤ)
    (selector : Matrix (Fin rows) (Fin bases) ℤ)
    (column : Fin coeffs → Matrix (Fin bases) (Fin jobs) ℤ) :
    Matrix (Fin rows) (Fin jobs) ℤ :=
  let s := SelectorCoefficientBuckets.build tag
  let values := s.products run selector column
  fun u j =>
    match values[(tag u).val][s.offsets[u.val]]? with
    | some row => row.get j
    | none => 0

set_option backward.isDefEq.respectTransparency false in
theorem coefficientSelectorBatch_correct {rows coeffs bases jobs : ℕ} (tag : Fin rows → Fin coeffs)
    (run : ∀ m : ℕ, Matrix (Fin m) (Fin bases) ℤ → Matrix (Fin bases) (Fin jobs) ℤ →
      Matrix (Fin m) (Fin jobs) ℤ)
    (hrun : ∀ m (D : Matrix (Fin m) (Fin bases) ℤ) (E : Matrix (Fin bases) (Fin jobs) ℤ),
      run m D E = D*E)
    (selector : Matrix (Fin rows) (Fin bases) ℤ)
    (column : Fin coeffs → Matrix (Fin bases) (Fin jobs) ℤ) (u : Fin rows) (j : Fin jobs) :
    coefficientSelectorBatch tag run selector column u j =
      ∑ k, selector u k * column (tag u) k j := by
  let s := SelectorCoefficientBuckets.build tag
  let bucket := s.buckets[(tag u).val]
  obtain ⟨hi,he⟩ := Array.getElem?_eq_some_iff.1 (SelectorCoefficientBuckets.lookup_build tag u)
  change s.offsets[u.val] < bucket.size at hi
  change bucket[s.offsets[u.val]] = u at he
  change (match ((s.products run selector column).get (tag u))[s.offsets[u.val]]? with
    | some row => row.get j
    | none => 0) = _
  simp only [SelectorCoefficientBuckets.products, alignedVector_get_ofFn]
  rw [Array.getElem?_eq_getElem (by simpa using hi)]
  simp only [Vector.getElem_toArray, Vector.getElem_ofFn, alignedVector_get_ofFn, hrun,
    Matrix.mul_apply]
  dsimp only [bucket] at he
  rw [he]

/-- Use the executable integer selector tile kernel inside each coefficient
bucket. Outputs depend only on the coefficient requested by their row. -/
def tiledCoefficientSelectorBatch {i k j r rows coeffs bases jobs : ℕ}
    (F : ScaledIntegerSelectorFormula i k j r) (n height width : ℕ)
    (hh : 0 < height) (hw : 0 < width) (hrows : height ≤ i^n) (hcols : width ≤ j^n)
    (tag : Fin rows → Fin coeffs) (selector : Matrix (Fin rows) (Fin bases) ℤ)
    (column : Fin coeffs → Matrix (Fin bases) (Fin jobs) ℤ) :
    Matrix (Fin rows) (Fin jobs) ℤ :=
  coefficientSelectorBatch tag
    (fun _ A B => F.tiledProduct n height width hh hw hrows hcols A B) selector column

set_option backward.isDefEq.respectTransparency false in
theorem tiledCoefficientSelectorBatch_correct {i k j r rows coeffs bases jobs q : ℕ}
    (F : ScaledIntegerSelectorFormula i k j r) (n height width : ℕ)
    (hh : 0 < height) (hw : 0 < width)
    (hrows : height ≤ i^n) (hinner : bases ≤ k^n) (hcols : width ≤ j^n)
    (tag : Fin rows → Fin coeffs) (index : Fin coeffs → ZMod q)
    (selector : Matrix (Fin rows) (Fin bases) ℤ)
    (value : Fin bases → Fin jobs → AddMonoidAlgebra ℤ (ZMod q))
    (u : Fin rows) (j₁ : Fin jobs) :
    tiledCoefficientSelectorBatch F n height width hh hw hrows hcols tag selector
      (fun c b j₂ => (value b j₂).coeff (index c)) u j₁ =
      (∑ b, selector u b • value b j₁).coeff (index (tag u)) := by
  change coefficientSelectorBatch tag
    (fun _ A B => F.tiledProduct n height width hh hw hrows hcols A B) selector
    (fun c b j₂ => (value b j₂).coeff (index c)) u j₁ = _
  rw [coefficientSelectorBatch_correct]
  · simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_smul_apply]
    simp only [zsmul_eq_mul, Int.cast_id]
  · intro m A B
    exact F.tiledProduct_correct n height width hh hw hrows hinner hcols A B

theorem coefficientSelectorScalarWork_log_le (i k j r rows coeffs bases jobs : ℕ)
    (tag : Fin rows → Fin coeffs) (a b W : ℝ)
    (hk : 1 < k) (hbase : 0 < bases)
    (hik : i*k ≤ r) (hkj : k*j ≤ r) (hij : i*j ≤ r) (hr : 0 < r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hW : 0 ≤ W) (hrank : (r : ℝ) ≤ (k : ℝ)^W)
    (hjobs : (bases : ℝ)^b ≤ jobs) :
    let n := (Nat.log k bases).succ
    let C : ℝ := ((2*(i*k+k*j+r)+1)*n+2 : ℕ) * (k : ℝ)^W
    let bucket := (SelectorCoefficientBuckets.build tag).buckets
    (∑ c : Fin coeffs, (tiledSelectorScalarWork i k j r n bucket[c.val].size jobs
      ⌊(bases : ℝ)^a⌋₊ ⌊(bases : ℝ)^b⌋₊ : ℝ)) ≤
      8*C*(jobs : ℝ)*((coeffs : ℝ)*(bases : ℝ)^(W-b)+(rows : ℝ)*(bases : ℝ)^(W-b-a)) := by
  dsimp only
  let n := (Nat.log k bases).succ
  let C : ℝ := ((2*(i*k+k*j+r)+1)*n+2 : ℕ) * (k : ℝ)^W
  let s := SelectorCoefficientBuckets.build tag
  have hsum : (∑ c : Fin coeffs, (s.buckets[c.val].size : ℝ)) = rows := by
    exact_mod_cast SelectorCoefficientBuckets.sum_sizes tag
  calc
    _ ≤ ∑ c : Fin coeffs, 8*C*(jobs : ℝ)*
        ((bases : ℝ)^(W-b)+(s.buckets[c.val].size : ℝ)*(bases : ℝ)^(W-b-a)) := by
      apply Finset.sum_le_sum
      intro c _
      exact tiledSelectorScalarWork_log_le i k j r _ bases jobs a b W hk hbase hik hkj hij hr
        ha hb hW hrank hjobs
    _ = _ := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum]
      rfl

/-- Materialize each owner group's coefficient batches and sum the entries
only over the groups to which the row is routed. -/
def ownerCoefficientBatches {groups rows coeffs jobs : ℕ}
    (bases routedRows : Fin groups → ℕ) (route : Fin rows → Finset (Fin groups))
    (routed : ∀ g, Fin (routedRows g) ≃ {u // g ∈ route u})
    (tag : Fin rows → Fin coeffs)
    (run : ∀ g m, Matrix (Fin m) (Fin (bases g)) ℤ →
      Matrix (Fin (bases g)) (Fin jobs) ℤ → Matrix (Fin m) (Fin jobs) ℤ)
    (select : Fin rows → ∀ g, Fin (bases g) → Bool)
    (columns : ∀ g, Fin coeffs → Matrix (Fin (bases g)) (Fin jobs) ℤ) :
    Matrix (Fin rows) (Fin jobs) ℤ :=
  let products : Vector (Array (Vector ℤ jobs)) groups := Vector.ofFn fun g =>
    let batch := coefficientSelectorBatch (fun u => tag (routed g u).val) (run g)
      (fun u b => if select (routed g u).val g b then 1 else 0) (columns g)
    (Vector.ofFn fun u => Vector.ofFn (batch u)).toArray
  fun u j => ∑ g ∈ (route u).attach,
    match products[g.val.val][((routed g.val).symm ⟨u,g.property⟩).val]? with
    | some row => row.get j
    | none => 0

set_option backward.isDefEq.respectTransparency false in
open Classical in
theorem ownerCoefficientBatches_correct {B : Type} [Fintype B] {groups rows coeffs jobs : ℕ}
    (bases routedRows : Fin groups → ℕ) (route : Fin rows → Finset (Fin groups))
    (routed : ∀ g, Fin (routedRows g) ≃ {u // g ∈ route u})
    (tag : Fin rows → Fin coeffs)
    (run : ∀ g m, Matrix (Fin m) (Fin (bases g)) ℤ →
      Matrix (Fin (bases g)) (Fin jobs) ℤ → Matrix (Fin m) (Fin jobs) ℤ)
    (hrun : ∀ g m (D : Matrix (Fin m) (Fin (bases g)) ℤ)
      (E : Matrix (Fin (bases g)) (Fin jobs) ℤ), run g m D E = D*E)
    (select : Fin rows → ∀ g, Fin (bases g) → Bool)
    (columns : ∀ g, Fin coeffs → Matrix (Fin (bases g)) (Fin jobs) ℤ)
    (copied : Fin groups → B → Prop) (key : ∀ g, B → Fin (bases g))
    (value : B → Fin coeffs → Fin jobs → ℤ)
    (hcolumn : ∀ g c b j, columns g c b j =
      alignedCompressedOwnerValue copied key (fun x => value x c j) g b)
    (incident : Fin rows → B → Prop) (owner : Fin rows → B → Fin groups)
    (hcopy : ∀ u b, incident u b → copied (owner u b) b)
    (hselect : ∀ u g b, copied g b →
      (select u g (key g b) = true ↔ incident u b ∧ owner u b = g))
    (hroute : ∀ u g b, select u g b = true → g ∈ route u)
    (u : Fin rows) (j : Fin jobs) :
    ownerCoefficientBatches bases routedRows route routed tag run select columns u j =
      ∑ b, if incident u b then value b (tag u) j else 0 := by
  classical
  rw [← alignedOwnerCoefficientProduct_readout copied key route tag
    (fun u g b => select u g b = true) value incident owner hcopy hselect hroute u j]
  unfold ownerCoefficientBatches
  apply Finset.sum_congr rfl
  intro g _
  let pos := (routed g.val).symm ⟨u,g.property⟩
  have hpos : (routed g.val pos).val = u := by simp [pos]
  simp only [Vector.getElem_ofFn]
  rw [Array.getElem?_eq_getElem (by simpa using pos.isLt)]
  simp only [Vector.getElem_toArray, Vector.getElem_ofFn, alignedVector_get_ofFn]
  change coefficientSelectorBatch (fun u => tag (routed g.val u).val) (run g.val)
    (fun u b => if select (routed g.val u).val g.val b then 1 else 0) (columns g.val) pos j = _
  rw [coefficientSelectorBatch_correct _ _ (hrun g.val), hpos]
  simp only [alignedOwnerCoefficientProduct, Matrix.mul_apply, hcolumn]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : select u g.val b = true <;> simp [hb]

open Classical in
/-- A row indexed by its compatible anchor keys reads each corresponding
base once, even when those bases are copied to several owner groups. -/
theorem ownerCoefficientBatches_anchor_read {B : Type} [Fintype B] {groups rows coeffs jobs : ℕ}
    (K : Fin rows → Type) [∀ u, Fintype (K u)] (base : ∀ u, K u ↪ B)
    (bases routedRows : Fin groups → ℕ) (route : Fin rows → Finset (Fin groups))
    (routed : ∀ g, Fin (routedRows g) ≃ {u // g ∈ route u})
    (tag : Fin rows → Fin coeffs)
    (run : ∀ g m, Matrix (Fin m) (Fin (bases g)) ℤ →
      Matrix (Fin (bases g)) (Fin jobs) ℤ → Matrix (Fin m) (Fin jobs) ℤ)
    (hrun : ∀ g m (D : Matrix (Fin m) (Fin (bases g)) ℤ)
      (E : Matrix (Fin (bases g)) (Fin jobs) ℤ), run g m D E = D*E)
    (select : Fin rows → ∀ g, Fin (bases g) → Bool)
    (columns : ∀ g, Fin coeffs → Matrix (Fin (bases g)) (Fin jobs) ℤ)
    (copied : Fin groups → B → Prop) (key : ∀ g, B → Fin (bases g))
    (value : B → Fin coeffs → Fin jobs → ℤ)
    (hcolumn : ∀ g c b j, columns g c b j =
      alignedCompressedOwnerValue copied key (fun x => value x c j) g b)
    (owner : Fin rows → B → Fin groups)
    (hcopy : ∀ u b, b ∈ Set.range (base u) → copied (owner u b) b)
    (hselect : ∀ u g b, copied g b →
      (select u g (key g b) = true ↔ b ∈ Set.range (base u) ∧ owner u b = g))
    (hroute : ∀ u g b, select u g b = true → g ∈ route u)
    (u : Fin rows) (j : Fin jobs) :
    ownerCoefficientBatches bases routedRows route routed tag run select columns u j =
      ∑ anchor : K u, value (base u anchor) (tag u) j := by
  rw [ownerCoefficientBatches_correct bases routedRows route routed tag run hrun select columns
    copied key value hcolumn (fun u b => b ∈ Set.range (base u)) owner hcopy hselect hroute]
  symm
  apply Fintype.sum_of_injective (base u) (base u).injective
  · intro b hb
    simp [hb]
  · intro anchor
    simp

/-- The anchor keys of a query embed in the global capped table. Each
step is an inverse of an existing coordinate equivalence. -/
def alignedAnchorCappedBase {I G : Type*} [Fintype I] [DecidableEq I]
    (sites : G → Finset I) (cap : G → ℕ)
    (query : I → Option (Bool × Bool)) (anchor : ℕ)
    (hc : ∀ key : AlignedHighBoxKey (alignedBasePrivateSites query) anchor,
      AlignedBaseWithinCaps sites cap
        ((alignedDescendantEquiv query).symm ((alignedTargetOrderEquiv anchor).symm key).val).val) :
    AlignedHighBoxKey (alignedBasePrivateSites query) anchor ↪
      {base // AlignedBaseWithinCaps sites cap base} where
  toFun key := ⟨((alignedDescendantEquiv query).symm ((alignedTargetOrderEquiv anchor).symm key).val).val,
    hc key⟩
  inj' := by
    intro a b h
    apply (alignedTargetOrderEquiv anchor).symm.injective
    apply Subtype.ext
    apply (alignedDescendantEquiv query).symm.injective
    exact Subtype.ext (congrArg (fun x : {base // AlignedBaseWithinCaps sites cap base} => x.val) h)

/-- The compatible bases are exactly the descendants at the target order. -/
theorem alignedAnchorCappedBase_mem_range {I G : Type*} [Fintype I] [DecidableEq I]
    (sites : G → Finset I) (cap : G → ℕ)
    (query : I → Option (Bool × Bool)) (anchor : ℕ)
    (hc : ∀ key : AlignedHighBoxKey (alignedBasePrivateSites query) anchor,
      AlignedBaseWithinCaps sites cap
        ((alignedDescendantEquiv query).symm ((alignedTargetOrderEquiv anchor).symm key).val).val)
    (base : {base // AlignedBaseWithinCaps sites cap base}) :
    base ∈ Set.range (alignedAnchorCappedBase sites cap query anchor hc) ↔
      AlignedDescends query base.val ∧
        (ordinaryLeafSites base.val).card - (ordinaryLeafSites query).card = anchor := by
  constructor
  · rintro ⟨key,rfl⟩
    let localWord := (alignedTargetOrderEquiv anchor).symm key
    let word := (alignedDescendantEquiv query).symm localWord.val
    refine ⟨word.property, ?_⟩
    change (ordinaryLeafSites word.val).card - (ordinaryLeafSites query).card = anchor
    rw [← alignedDescendantEquiv_order query word]
    exact (congrArg (fun w => (ordinaryLeafSites w).card)
      ((alignedDescendantEquiv query).apply_symm_apply localWord.val)).trans localWord.property
  · rintro ⟨hd,ho⟩
    let word : {word // AlignedDescends query word} := ⟨base.val, hd⟩
    let localWord := alignedDescendantEquiv query word
    have hl : (ordinaryLeafSites localWord).card = anchor :=
      (alignedDescendantEquiv_order query word).trans ho
    refine ⟨alignedTargetOrderEquiv anchor ⟨localWord,hl⟩, Subtype.ext ?_⟩
    change ((alignedDescendantEquiv query).symm
      ((alignedTargetOrderEquiv anchor).symm (alignedTargetOrderEquiv anchor ⟨localWord,hl⟩)).val).val = _
    rw [Equiv.symm_apply_apply]
    exact congrArg Subtype.val ((alignedDescendantEquiv query).symm_apply_apply word)

/-- On hidden-safe copies, anchor membership is constant on each compressed
key. The key fixes the private mask, hence the target-order test. -/
theorem alignedAnchorCappedBase_safe_iff_of_key {I G : Type*} [Fintype I] [DecidableEq I]
    (sites : G → Finset I) (cap : G → ℕ)
    (query owner : I → Option (Bool × Bool)) (anchor : ℕ)
    (hc : ∀ key : AlignedHighBoxKey (alignedBasePrivateSites query) anchor,
      AlignedBaseWithinCaps sites cap
        ((alignedDescendantEquiv query).symm ((alignedTargetOrderEquiv anchor).symm key).val).val)
    (b c : {base // AlignedBaseWithinCaps sites cap base})
    (he : alignedOwnerCompressionKey owner b.val = alignedOwnerCompressionKey owner c.val) :
    (AlignedOwnerHiddenSafe query owner b.val ∧
      b ∈ Set.range (alignedAnchorCappedBase sites cap query anchor hc)) ↔
    (AlignedOwnerHiddenSafe query owner c.val ∧
      c ∈ Set.range (alignedAnchorCappedBase sites cap query anchor hc)) := by
  rw [alignedAnchorCappedBase_mem_range, alignedAnchorCappedBase_mem_range,
    ← and_assoc, ← and_assoc, alignedOwnerSafeDescends_iff_of_key query owner b.val c.val he]
  have hmask : alignedBasePrivateSites b.val = alignedBasePrivateSites c.val :=
    congrArg Prod.fst he
  have hcompl (w : I → Option (Bool × Bool)) :
      ordinaryLeafSites w = (alignedBasePrivateSites w)ᶜ := by
    ext i
    cases hw : w i <;> simp [ordinaryLeafSites, alignedBasePrivateSites, hw]
  rw [hcompl b.val, hcompl c.val, hmask]

/-- The full sampled selector for a group agrees across its compressed
fiber, including the anchor-order and canonical-owner tests. -/
theorem alignedAnchorCanonicalSelector_iff_of_key {I G M L : Type*} [Fintype I] [DecidableEq I]
    [LinearOrder M] [LinearOrder L]
    (sites : G → Finset I) (cap : G → ℕ)
    (query owner : I → Option (Bool × Bool)) (anchor : ℕ)
    (hc : ∀ key : AlignedHighBoxKey (alignedBasePrivateSites query) anchor,
      AlignedBaseWithinCaps sites cap
        ((alignedDescendantEquiv query).symm ((alignedTargetOrderEquiv anchor).symm key).val).val)
    (b c : {base // AlignedBaseWithinCaps sites cap base})
    (he : alignedOwnerCompressionKey owner b.val = alignedOwnerCompressionKey owner c.val)
    (masksB masksC : Finset M) (labelsB labelsC : M → Finset L) (mask : M) (label : L)
    (hm : masksB = masksC) (hl : labelsB mask = labelsC mask) :
    ((AlignedOwnerHiddenSafe query owner b.val ∧
        b ∈ Set.range (alignedAnchorCappedBase sites cap query anchor hc)) ∧
      alignedCanonicalOwner masksB labelsB = some (mask,label)) ↔
    ((AlignedOwnerHiddenSafe query owner c.val ∧
        c ∈ Set.range (alignedAnchorCappedBase sites cap query anchor hc)) ∧
      alignedCanonicalOwner masksC labelsC = some (mask,label)) :=
  and_congr (alignedAnchorCappedBase_safe_iff_of_key sites cap query owner anchor hc b c he)
    (alignedCanonicalOwner_eq_of_candidates masksB masksC labelsB labelsC mask label hm hl)

/-- Test a compressed key using one copied representative, supplied by
the group dictionary. Empty keys never select. -/
def compressedOwnerSelector {B G : Type*} {K : G → Type*}
    (representative : ∀ g, K g → Option B) (test : G → B → Bool) (g : G) (k : K g) : Bool :=
  (representative g k).elim false (test g)

/-- Representatives produce the copy, selector and route contracts used
by the batched read. Both the incidence test and the canonical owner test
can be implemented through a fiber-invariant predicate. -/
theorem compressedOwnerSelector_contract {B G : Type*} {K : G → Type*} [DecidableEq G]
    (copied : G → B → Prop) (key : ∀ g, B → K g)
    (representative : ∀ g, K g → Option B) (test : G → B → Bool)
    (incident : B → Prop) (owner : B → G) (route : Finset G)
    (hcopy : ∀ b, incident b → copied (owner b) b)
    (hownerRoute : ∀ b, incident b → owner b ∈ route)
    (hrepr : ∀ g k b, representative g k = some b → copied g b ∧ key g b = k)
    (hcover : ∀ g b, copied g b → ∃ c, representative g (key g b) = some c)
    (htest : ∀ g b, copied g b → (test g b = true ↔ incident b ∧ owner b = g))
    (hfiber : ∀ g b c, copied g b → copied g c → key g b = key g c → test g b = test g c) :
    (∀ b, incident b → copied (owner b) b) ∧
    (∀ g b, copied g b →
      (compressedOwnerSelector representative test g (key g b) = true ↔ incident b ∧ owner b = g)) ∧
    (∀ g k, compressedOwnerSelector representative test g k = true → g ∈ route) := by
  refine ⟨hcopy, ?_, ?_⟩
  · intro g b hb
    obtain ⟨c,hc⟩ := hcover g b hb
    obtain ⟨hcopyC,hkey⟩ := hrepr g (key g b) c hc
    simp only [compressedOwnerSelector, hc, Option.elim_some]
    rw [hfiber g c b hcopyC hb hkey]
    exact htest g b hb
  · intro g k h
    unfold compressedOwnerSelector at h
    cases hr : representative g k with
    | none => simp [hr] at h
    | some b =>
      have hb : test g b = true := by simpa only [hr, Option.elim_some] using h
      obtain ⟨hi,he⟩ := (htest g b (hrepr g k b hr).1).mp hb
      exact he ▸ hownerRoute b hi

/-- The computed two-stage route contains the sampled canonical owner,
and its size is bounded by the product of the mask and label bounds. -/
theorem alignedSampledSelector_route {M L B : Type*} [LinearOrder M] [LinearOrder L]
    (sampleMasks routeMasks : Finset M) (sampleLabels routeLabels : M → Finset L)
    (eligibleMasks : B → Finset M) (eligibleLabels : B → M → Finset L)
    (incident : B → Prop) (maskBound labelBound : ℕ)
    (hm : (sampleMasks ∩ routeMasks).card ≤ maskBound)
    (hl : ∀ m ∈ sampleMasks ∩ routeMasks, (sampleLabels m ∩ routeLabels m).card ≤ labelBound)
    (hrouteM : ∀ b, incident b → eligibleMasks b ⊆ routeMasks)
    (hrouteL : ∀ b, incident b → ∀ m ∈ eligibleMasks b, eligibleLabels b m ⊆ routeLabels m)
    (hcoverM : ∀ b, incident b → (sampleMasks ∩ eligibleMasks b).Nonempty)
    (hcoverL : ∀ b, incident b → ∀ m ∈ sampleMasks ∩ eligibleMasks b,
      (sampleLabels m ∩ eligibleLabels b m).Nonempty) :
    let route := (sampleMasks ∩ routeMasks).sigma (fun m => sampleLabels m ∩ routeLabels m)
    route.card ≤ maskBound * labelBound ∧
      ∀ b, incident b → ∃ group ∈ route,
        alignedCanonicalOwner (sampleMasks ∩ eligibleMasks b)
          (fun m => sampleLabels m ∩ eligibleLabels b m) = some (group.1, group.2) := by
  dsimp only
  refine ⟨alignedTwoStageRoute_card_le sampleMasks routeMasks sampleLabels routeLabels
    maskBound labelBound hm hl, ?_⟩
  intro b hb
  obtain ⟨m,_,l,_,h⟩ := alignedSampledOwner_exists sampleMasks (eligibleMasks b)
    sampleLabels (eligibleLabels b) (hcoverM b hb) (hcoverL b hb)
  exact ⟨⟨m,l⟩, alignedSampledOwner_mem_route sampleMasks (eligibleMasks b) routeMasks
    sampleLabels (eligibleLabels b) routeLabels (hrouteM b hb) (hrouteL b hb) m l h, h⟩

/-- Store one representative per compressed key. Traversal is in copy
list order, so a repeated key simply overwrites its earlier representative. -/
def compressedRepresentativeTable {B : Type*} {width : ℕ}
    (key : B → Fin width) (copies : List B) : Vector (Option B) width :=
  copies.foldl (fun table b => table.set (key b).val (some b)) (Vector.replicate width none)

private theorem compressedRepresentative_fold_sound {B : Type*} {width : ℕ}
    (key : B → Fin width) (copies : List B) (start : Vector (Option B) width)
    (k : Fin width) (b : B)
    (h : (copies.foldl (fun table x => table.set (key x).val (some x)) start)[k.val] = some b) :
    (b ∈ copies ∧ key b = k) ∨ start[k.val] = some b := by
  induction copies generalizing start with
  | nil => exact Or.inr h
  | cons a rest ih =>
    rcases ih (start.set (key a).val (some a)) h with ⟨hb,hk⟩ | hs
    · exact Or.inl ⟨List.mem_cons_of_mem _ hb, hk⟩
    · by_cases hk : key a = k
      · have hab : a = b := by
          simpa [Vector.getElem_set, hk] using hs
        subst b
        exact Or.inl ⟨List.mem_cons_self, hk⟩
      · have hv : (key a).val ≠ k.val := fun h => hk (Fin.ext h)
        exact Or.inr (by simpa [Vector.getElem_set, hv] using hs)

private theorem compressedRepresentative_fold_complete {B : Type*} {width : ℕ}
    (key : B → Fin width) (copies : List B) (start : Vector (Option B) width) (k : Fin width)
    (h : (∃ b ∈ copies, key b = k) ∨ (start[k.val]).isSome) :
    ((copies.foldl (fun table x => table.set (key x).val (some x)) start)[k.val]).isSome := by
  induction copies generalizing start with
  | nil => simpa using h
  | cons a rest ih =>
    apply ih (start.set (key a).val (some a))
    by_cases hk : key a = k
    · exact Or.inr (by simp [Vector.getElem_set, hk])
    · rcases h with ⟨b,hb,hkb⟩ | hs
      · refine Or.inl ⟨b, (List.mem_cons.mp hb).resolve_left ?_, hkb⟩
        rintro rfl
        exact hk hkb
      · have hv : (key a).val ≠ k.val := fun h => hk (Fin.ext h)
        exact Or.inr (by simpa [Vector.getElem_set, hv] using hs)

/-- Lookup witnesses belong to the supplied copy list and match their key. -/
theorem compressedRepresentativeTable_sound {B : Type*} {width : ℕ}
    (key : B → Fin width) (copies : List B) (k : Fin width) (b : B)
    (h : (compressedRepresentativeTable key copies)[k.val] = some b) :
    b ∈ copies ∧ key b = k := by
  have hs := compressedRepresentative_fold_sound key copies (Vector.replicate width none) k b h
  exact hs.resolve_right (by simp)

/-- Every copied entry's key is occupied after the pass. -/
theorem compressedRepresentativeTable_complete {B : Type*} {width : ℕ}
    (key : B → Fin width) (copies : List B) (b : B) (hb : b ∈ copies) :
    ∃ c, (compressedRepresentativeTable key copies)[(key b).val] = some c := by
  exact Option.isSome_iff_exists.mp (compressedRepresentative_fold_complete key copies
    (Vector.replicate width none) (key b) (Or.inl ⟨b,hb,rfl⟩))

/-- The table built by the copy pass supplies the representative lookup
used by the compressed selector. The same table is reused for all rows. -/
theorem compressedRepresentative_selector_contract {B G : Type*} [DecidableEq G]
    (width : G → ℕ) (copies : G → List B) (key : ∀ g, B → Fin (width g))
    (test : G → B → Bool) (incident : B → Prop) (owner : B → G) (route : Finset G)
    (hcopy : ∀ b, incident b → b ∈ copies (owner b))
    (hownerRoute : ∀ b, incident b → owner b ∈ route)
    (htest : ∀ g b, b ∈ copies g → (test g b = true ↔ incident b ∧ owner b = g))
    (hfiber : ∀ g b c, b ∈ copies g → c ∈ copies g → key g b = key g c → test g b = test g c) :
    let tables := fun g => compressedRepresentativeTable (key g) (copies g)
    let select := compressedOwnerSelector (fun g k => (tables g)[k.val]) test
    (∀ g b, b ∈ copies g → (select g (key g b) = true ↔ incident b ∧ owner b = g)) ∧
    (∀ g k, select g k = true → g ∈ route) :=
  (compressedOwnerSelector_contract (fun g b => b ∈ copies g) key
    (fun g k => (compressedRepresentativeTable (key g) (copies g))[k.val])
    test incident owner route hcopy hownerRoute
    (fun g k b => compressedRepresentativeTable_sound (key g) (copies g) k b)
    (fun g b => compressedRepresentativeTable_complete (key g) (copies g) b)
    htest hfiber).2

/-- Build one dictionary per group and share it across all selector rows. -/
def indexedCompressedOwnerSelector {B : Type*} {groups rows : ℕ}
    (width : Fin groups → ℕ) (copies : Fin groups → List B)
    (key : ∀ g, B → Fin (width g)) (test : Fin rows → Fin groups → B → Bool) :
    Fin rows → ∀ g, Fin (width g) → Bool :=
  let dictionaries := Vector.ofFn fun g =>
    let entries := compressedRepresentativeTable (key g) (copies g)
    fun k : ℕ => entries[k]?.getD none
  fun u g k => (dictionaries[g.val] k.val).elim false (test u g)

theorem indexedCompressedOwnerSelector_eq {B : Type*} {groups rows : ℕ}
    (width : Fin groups → ℕ) (copies : Fin groups → List B)
    (key : ∀ g, B → Fin (width g)) (test : Fin rows → Fin groups → B → Bool)
    (u : Fin rows) (g : Fin groups) (k : Fin (width g)) :
    indexedCompressedOwnerSelector width copies key test u g k =
      compressedOwnerSelector (fun g (k : Fin (width g)) =>
        (compressedRepresentativeTable (key g) (copies g))[k.val])
        (test u) g k := by
  simp only [indexedCompressedOwnerSelector, Vector.getElem_ofFn, compressedOwnerSelector]
  rw [Vector.getElem?_eq_getElem k.isLt]
  rfl

/-- Accumulate one coefficient column with a single indexed addition per
copy. Equal compressed keys intentionally receive the sum of their values. -/
def compressedCoefficientColumn {B : Type*} {width : ℕ}
    (key : B → Fin width) (value : B → ℤ) (copies : List B) : Vector ℤ width :=
  copies.foldl (fun table b => modifyCoefficientBucket table (key b) (· + value b))
    (Vector.replicate width 0)

private theorem compressedCoefficientColumn_fold {B : Type*} [DecidableEq B] {width : ℕ}
    (key : B → Fin width) (value : B → ℤ) (copies : List B) (hn : copies.Nodup)
    (start : Vector ℤ width) (k : Fin width) :
    (copies.foldl (fun table b => modifyCoefficientBucket table (key b) (· + value b)) start)[k.val] =
      start[k.val] + ∑ b ∈ copies.toFinset, if key b = k then value b else 0 := by
  induction copies generalizing start with
  | nil => simp
  | cons b rest ih =>
    have hnmem : b ∉ rest.toFinset := by
      simpa using (List.nodup_cons.mp hn).1
    rw [List.foldl_cons, ih (List.nodup_cons.mp hn).2, List.toFinset_cons, Finset.sum_insert hnmem]
    rw [modifyCoefficientBucket_eq_set, Vector.getElem_set]
    by_cases hk : key b = k
    · subst k
      simp only [ite_true]
      omega
    · have hv : (key b).val ≠ k.val := fun h => hk (Fin.ext h)
      simp [hk,hv]

open Classical in
/-- An enumerated duplicate-free copy list implements the column in the
owner-batch correctness theorem. -/
theorem compressedCoefficientColumn_correct {B G : Type*} [Fintype B] {width : G → ℕ}
    (copies : G → List B) (hn : ∀ g, (copies g).Nodup)
    (key : ∀ g, B → Fin (width g)) (value : B → ℤ)
    (g : G) (k : Fin (width g)) :
    (compressedCoefficientColumn (key g) value (copies g))[k.val] =
      alignedCompressedOwnerValue (fun g b => b ∈ copies g) key value g k := by
  unfold compressedCoefficientColumn alignedCompressedOwnerValue
  rw [compressedCoefficientColumn_fold _ _ _ (hn g)]
  simp only [Vector.getElem_replicate, zero_add, ← Finset.sum_filter]
  congr 1
  ext b
  simp

/-- Form the owner matrices by accumulating each selected coefficient
and job column once and then indexing the resulting vector. -/
def compressedCoefficientMatrices {B : Type*} {groups coeffs jobs : ℕ}
    (width : Fin groups → ℕ) (copies : Fin groups → List B)
    (key : ∀ g, B → Fin (width g)) (value : B → Fin coeffs → Fin jobs → ℤ) :
    ∀ g, Fin coeffs → Matrix (Fin (width g)) (Fin jobs) ℤ :=
  let groupsWithColumns := Vector.ofFn fun g =>
    let columns := Vector.ofFn fun c : Fin coeffs => Vector.ofFn fun j : Fin jobs =>
      compressedCoefficientColumn (key g) (fun b => value b c j) (copies g)
    fun (c : Fin coeffs) (k : ℕ) (j : Fin jobs) => columns[c.val][j.val][k]?.getD 0
  fun g c k j => groupsWithColumns[g.val] c k.val j

theorem compressedCoefficientMatrices_correct {B : Type*} [Fintype B] {groups coeffs jobs : ℕ}
    (width : Fin groups → ℕ) (copies : Fin groups → List B) (hn : ∀ g, (copies g).Nodup)
    (key : ∀ g, B → Fin (width g)) (value : B → Fin coeffs → Fin jobs → ℤ)
    (g : Fin groups) (c : Fin coeffs) (k : Fin (width g)) (j : Fin jobs) :
    compressedCoefficientMatrices width copies key value g c k j =
      alignedCompressedOwnerValue (fun g b => b ∈ copies g) key (fun b => value b c j) g k := by
  simp only [compressedCoefficientMatrices, Vector.getElem_ofFn]
  rw [Vector.getElem?_eq_getElem k.isLt]
  exact compressedCoefficientColumn_correct copies hn key (fun b => value b c j) g k

/-- Rank the enumerated copies, sort their ranks, and decode only the
occupied entries. No traversal of the full capped table is required. -/
def alignedOwnerCopyList {I G : Type*} [Fintype I] [LinearOrder I]
    (sites : G → Finset I) (cap : G → ℕ)
    (admit : Finset I → Prop) [DecidablePred admit]
    (owner : I → Option (Bool × Bool)) (l d j : ℕ)
    (ha : ∀ w, admit (alignedBasePrivateSites w) → AlignedBaseWithinCaps sites cap w)
    {width : ℕ} (rank : {base // AlignedBaseWithinCaps sites cap base} ≃ Fin width) :
    List {base // AlignedBaseWithinCaps sites cap base} :=
  let copies := alignedOwnerCopies admit owner l d j
  let rankCopy : copies ↪ Fin width :=
    { toFun := fun w => rank ⟨w.val, ha w.val ((alignedOwnerCopies_spec admit owner w.val l d j).mp
        w.property).1⟩
      inj' := fun _ _ h => Subtype.ext (congrArg (fun w : {base // AlignedBaseWithinCaps sites cap base} => w.val) (rank.injective h)) }
  ((copies.attach.map rankCopy).sort).map rank.symm

theorem alignedOwnerCopyList_spec {I G : Type*} [Fintype I] [LinearOrder I]
    (sites : G → Finset I) (cap : G → ℕ)
    (admit : Finset I → Prop) [DecidablePred admit]
    (owner : I → Option (Bool × Bool)) (l d j : ℕ)
    (ha : ∀ w, admit (alignedBasePrivateSites w) → AlignedBaseWithinCaps sites cap w)
    {width : ℕ} (rank : {base // AlignedBaseWithinCaps sites cap base} ≃ Fin width)
    (w : {base // AlignedBaseWithinCaps sites cap base}) :
    w ∈ alignedOwnerCopyList sites cap admit owner l d j ha rank ↔
      AlignedOwnerCopyProfile admit owner w.val l d j := by
  unfold alignedOwnerCopyList
  dsimp only
  constructor
  · intro hw
    obtain ⟨r,hr,he⟩ := List.mem_map.mp hw
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp ((Finset.mem_sort _).mp hr)
    have hx := (alignedOwnerCopies_spec admit owner x.val l d j).mp x.property
    have hwval : x.val = w.val := by
      exact congrArg Subtype.val ((rank.symm_apply_apply ⟨x.val, ha x.val hx.1⟩).symm.trans he)
    exact hwval ▸ hx
  · intro hw
    have hx := (alignedOwnerCopies_spec admit owner w.val l d j).mpr hw
    apply List.mem_map.mpr
    refine ⟨rank w, (Finset.mem_sort _).mpr (Finset.mem_map.mpr
      ⟨⟨w.val,hx⟩, Finset.mem_attach _ _, rfl⟩), rank.symm_apply_apply w⟩

theorem alignedOwnerCopyList_nodup {I G : Type*} [Fintype I] [LinearOrder I]
    (sites : G → Finset I) (cap : G → ℕ)
    (admit : Finset I → Prop) [DecidablePred admit]
    (owner : I → Option (Bool × Bool)) (l d j : ℕ)
    (ha : ∀ w, admit (alignedBasePrivateSites w) → AlignedBaseWithinCaps sites cap w)
    {width : ℕ} (rank : {base // AlignedBaseWithinCaps sites cap base} ≃ Fin width) :
    (alignedOwnerCopyList sites cap admit owner l d j ha rank).Nodup := by
  unfold alignedOwnerCopyList
  exact List.Nodup.map rank.symm.injective (Finset.sort_nodup _ _)

theorem alignedOwnerCopyList_length {I G : Type*} [Fintype I] [LinearOrder I]
    (sites : G → Finset I) (cap : G → ℕ)
    (admit : Finset I → Prop) [DecidablePred admit]
    (owner : I → Option (Bool × Bool)) (l d j : ℕ)
    (ha : ∀ w, admit (alignedBasePrivateSites w) → AlignedBaseWithinCaps sites cap w)
    {width : ℕ} (rank : {base // AlignedBaseWithinCaps sites cap base} ≃ Fin width) :
    (alignedOwnerCopyList sites cap admit owner l d j ha rank).length =
      (alignedOwnerCopies admit owner l d j).card := by
  simp [alignedOwnerCopyList, Finset.length_sort]

/-- Select the least sampled mask and then the least sampled owner label
that realizes the prescribed edit counts. Mask and label indices carry
the deterministic order of the sampled catalogs. -/
def alignedProfiledSampleOwner {I M L : Type*} [Fintype I] [DecidableEq I]
    [LinearOrder M] [LinearOrder L]
    (maskOf : M → Finset I) (wordOf : M → L → I → Option (Bool × Bool))
    (sampleMasks : Finset M) (sampleLabels : M → Finset L)
    (query base : I → Option (Bool × Bool)) (l d j₀ j₁ : ℕ) : Option (M × L) :=
  letI : DecidablePred (fun m => AlignedOwnerMaskEligible (alignedBasePrivateSites query)
      (alignedBasePrivateSites base) (maskOf m) l d) := fun m => by
    unfold AlignedOwnerMaskEligible
    infer_instance
  alignedCanonicalOwner
    (sampleMasks.filter (fun m => AlignedOwnerMaskEligible
      (alignedBasePrivateSites query) (alignedBasePrivateSites base) (maskOf m) l d))
    (fun m => (sampleLabels m).filter (fun label =>
      alignedBasePrivateSites (wordOf m label) = maskOf m ∧
      (alignedOwnerRelabelSites query (wordOf m label) base true).card = j₀ ∧
      (alignedOwnerRelabelSites query (wordOf m label) base false).card = j₁))

/-- The owner found by the actual edit tests has a stored copy and cannot
hide an ordinary query coordinate. -/
theorem alignedProfiledSampleOwner_copy {I M L : Type*} [Fintype I] [DecidableEq I]
    [LinearOrder M] [LinearOrder L]
    (maskOf : M → Finset I) (wordOf : M → L → I → Option (Bool × Bool))
    (sampleMasks : Finset M) (sampleLabels : M → Finset L)
    (query base : I → Option (Bool × Bool)) (l d j₀ j₁ : ℕ)
    (admit : Finset I → Prop) [DecidablePred admit] (ha : admit (alignedBasePrivateSites base))
    (m : M) (label : L)
    (h : alignedProfiledSampleOwner maskOf wordOf sampleMasks sampleLabels query base l d j₀ j₁ =
      some (m,label)) :
    base ∈ alignedOwnerCopies admit (wordOf m label) l d (j₀ + j₁) ∧
      AlignedOwnerHiddenSafe query (wordOf m label) base := by
  letI : DecidablePred (fun m => AlignedOwnerMaskEligible (alignedBasePrivateSites query)
      (alignedBasePrivateSites base) (maskOf m) l d) := fun m => by
    unfold AlignedOwnerMaskEligible
    infer_instance
  unfold alignedProfiledSampleOwner at h
  have howner := (alignedCanonicalOwner_eq_iff _ _ _ _).mp h
  have hm := (Finset.mem_filter.mp howner.1.1).2
  obtain ⟨he,h₀,h₁⟩ := (Finset.mem_filter.mp howner.2.1).2
  rw [← he] at hm
  exact ⟨(alignedOwnerCopies_spec _ _ _ _ _ _).mpr
      (alignedOwnerCopyProfile_of_eligible admit query _ base l d j₀ j₁ ha hm h₀ h₁),
    alignedOwnerHiddenSafe_of_private_subset query _ base hm.1⟩

/-- If the two sampled catalogs cover the actual edit predicates, the
computed owner is present in the bounded route and has a stored copy. -/
theorem alignedProfiledSampleOwner_covered {I M L : Type*} [Fintype I] [DecidableEq I]
    [LinearOrder M] [LinearOrder L]
    (maskOf : M → Finset I) (wordOf : M → L → I → Option (Bool × Bool))
    (sampleMasks routeMasks : Finset M) (sampleLabels routeLabels : M → Finset L)
    (query base : I → Option (Bool × Bool)) (l d j₀ j₁ : ℕ)
    (admit : Finset I → Prop) [DecidablePred admit] (ha : admit (alignedBasePrivateSites base))
    (hMask : ∃ m ∈ sampleMasks, AlignedOwnerMaskEligible (alignedBasePrivateSites query)
      (alignedBasePrivateSites base) (maskOf m) l d)
    (hLabel : ∀ m ∈ sampleMasks, AlignedOwnerMaskEligible (alignedBasePrivateSites query)
      (alignedBasePrivateSites base) (maskOf m) l d → ∃ v ∈ sampleLabels m,
        alignedBasePrivateSites (wordOf m v) = maskOf m ∧
        (alignedOwnerRelabelSites query (wordOf m v) base true).card = j₀ ∧
        (alignedOwnerRelabelSites query (wordOf m v) base false).card = j₁)
    (hMaskRoute : ∀ m ∈ sampleMasks, AlignedOwnerMaskEligible (alignedBasePrivateSites query)
      (alignedBasePrivateSites base) (maskOf m) l d → m ∈ routeMasks)
    (hLabelRoute : ∀ m ∈ sampleMasks, AlignedOwnerMaskEligible (alignedBasePrivateSites query)
      (alignedBasePrivateSites base) (maskOf m) l d → ∀ v ∈ sampleLabels m,
        alignedBasePrivateSites (wordOf m v) = maskOf m →
        (alignedOwnerRelabelSites query (wordOf m v) base true).card = j₀ →
        (alignedOwnerRelabelSites query (wordOf m v) base false).card = j₁ → v ∈ routeLabels m) :
    ∃ m v, alignedProfiledSampleOwner maskOf wordOf sampleMasks sampleLabels query base l d j₀ j₁ =
        some (m,v) ∧
      (⟨m,v⟩ : Σ _ : M, L) ∈
        (sampleMasks ∩ routeMasks).sigma (fun m => sampleLabels m ∩ routeLabels m) ∧
      base ∈ alignedOwnerCopies admit (wordOf m v) l d (j₀ + j₁) ∧
      AlignedOwnerHiddenSafe query (wordOf m v) base := by
  letI : DecidablePred (fun m => AlignedOwnerMaskEligible (alignedBasePrivateSites query)
      (alignedBasePrivateSites base) (maskOf m) l d) := fun m => by
    unfold AlignedOwnerMaskEligible
    infer_instance
  let masks := sampleMasks.filter fun m => AlignedOwnerMaskEligible (alignedBasePrivateSites query)
    (alignedBasePrivateSites base) (maskOf m) l d
  let labels := fun m => (sampleLabels m).filter fun v =>
    alignedBasePrivateSites (wordOf m v) = maskOf m ∧
    (alignedOwnerRelabelSites query (wordOf m v) base true).card = j₀ ∧
    (alignedOwnerRelabelSites query (wordOf m v) base false).card = j₁
  have hm : masks.Nonempty := by
    obtain ⟨m, hs, he⟩ := hMask
    exact ⟨m, Finset.mem_filter.mpr ⟨hs, he⟩⟩
  have hl m (hm : m ∈ masks) : (labels m).Nonempty := by
    obtain ⟨hs, he⟩ := Finset.mem_filter.mp hm
    obtain ⟨v, hv, he'⟩ := hLabel m hs he
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, he'⟩⟩
  obtain ⟨m, hm, v, hv, ho⟩ := alignedCanonicalOwner_exists masks labels hm hl
  have howner : alignedProfiledSampleOwner maskOf wordOf sampleMasks sampleLabels query base l d j₀ j₁ =
      some (m,v) := ho
  obtain ⟨hms, hme⟩ := Finset.mem_filter.mp hm
  obtain ⟨hvs, hvq, hv₀, hv₁⟩ := Finset.mem_filter.mp hv
  exact ⟨m, v, howner, Finset.mem_sigma.mpr
    ⟨Finset.mem_inter.mpr ⟨hms, hMaskRoute m hms hme⟩,
      Finset.mem_inter.mpr ⟨hvs, hLabelRoute m hms hme v hvs hvq hv₀ hv₁⟩⟩,
    alignedProfiledSampleOwner_copy maskOf wordOf sampleMasks sampleLabels query base l d j₀ j₁
      admit ha m v howner⟩

/-- The route can be computed before seeing an incident base. Its mask
filter uses only the query and the prescribed base-private count. -/
def alignedProfiledSampleRoute {I M L : Type*} [Fintype I] [DecidableEq I]
    [LinearOrder M] [LinearOrder L]
    (maskOf : M → Finset I) (wordOf : M → L → I → Option (Bool × Bool))
    (sampleMasks : Finset M) (sampleLabels : M → Finset L)
    (query : I → Option (Bool × Bool)) (basePrivateCount l d j₁ : ℕ) : Finset (Σ _ : M, L) :=
  let privateSites := alignedBasePrivateSites query
  let masks := sampleMasks.filter fun m => maskOf m ⊆ privateSites ∧
    (maskOf m).card = privateSites.card - (privateSites.card - basePrivateCount + l - d)
  masks.sigma fun m => (sampleLabels m).filter fun v =>
    alignedBasePrivateSites (wordOf m v) = maskOf m ∧
      (alignedOwnerRelabelSites query (wordOf m v) query false).card = j₁

theorem alignedProfiledSampleOwner_mem_profiledRoute {I M L : Type*} [Fintype I] [DecidableEq I]
    [LinearOrder M] [LinearOrder L]
    (maskOf : M → Finset I) (wordOf : M → L → I → Option (Bool × Bool))
    (sampleMasks : Finset M) (sampleLabels : M → Finset L)
    (query base : I → Option (Bool × Bool)) (l d j₀ j₁ : ℕ)
    (descends : AlignedDescends query base) (m : M) (v : L)
    (howner : alignedProfiledSampleOwner maskOf wordOf sampleMasks sampleLabels query base l d j₀ j₁ =
      some (m,v)) :
    (⟨m,v⟩ : Σ _ : M, L) ∈ alignedProfiledSampleRoute maskOf wordOf sampleMasks sampleLabels
      query (alignedBasePrivateSites base).card l d j₁ := by
  letI : DecidablePred (fun m => AlignedOwnerMaskEligible (alignedBasePrivateSites query)
      (alignedBasePrivateSites base) (maskOf m) l d) := fun m => by
    unfold AlignedOwnerMaskEligible
    infer_instance
  unfold alignedProfiledSampleOwner at howner
  have h := (alignedCanonicalOwner_eq_iff _ _ _ _).mp howner
  obtain ⟨hms, hm⟩ := Finset.mem_filter.mp h.1.1
  obtain ⟨hvs, hmask, _, hv⟩ := Finset.mem_filter.mp h.2.1
  have hbase : alignedBasePrivateSites base ⊆ alignedBasePrivateSites query := by
    intro i hi
    simp only [alignedBasePrivateSites, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    cases hq : query i with
    | none => rfl
    | some label => rw [descends i label hq] at hi; contradiction
  unfold alignedProfiledSampleRoute
  exact Finset.mem_sigma.mpr
    ⟨Finset.mem_filter.mpr ⟨hms, hm.1, alignedOwnerMaskEligible_querySize _ _ _ l d hbase hm⟩,
      Finset.mem_filter.mpr ⟨hvs, hmask,
        (congrArg Finset.card (alignedOwnerQueryRelabelSites_eq query (wordOf m v) base descends)).symm.trans hv⟩⟩

/-- The sampled mask and label caps compose directly into a cap on the
concrete route. The hypotheses are the list events of the two samplers. -/
theorem alignedProfiledSampleRoute_card_le_of_caps {I M L : Type*} [Fintype I] [DecidableEq I]
    [LinearOrder M] [LinearOrder L]
    (maskOf : M → Finset I) (wordOf : M → L → I → Option (Bool × Bool))
    (sampleMasks : Finset M) (sampleLabels : M → Finset L)
    (query : I → Option (Bool × Bool)) (basePrivateCount l d j₁ maskBound labelBound : ℕ) :
    let q := alignedBasePrivateSites query
    let masks := sampleMasks.filter fun m => maskOf m ⊆ q ∧
      (maskOf m).card = q.card - (q.card - basePrivateCount + l - d)
    let labels := fun m => (sampleLabels m).filter fun v =>
      alignedBasePrivateSites (wordOf m v) = maskOf m ∧
      (alignedOwnerRelabelSites query (wordOf m v) query false).card = j₁
    masks.card ≤ maskBound → (∀ m ∈ masks, (labels m).card ≤ labelBound) →
      (alignedProfiledSampleRoute maskOf wordOf sampleMasks sampleLabels query
        basePrivateCount l d j₁).card ≤ maskBound * labelBound := by
  intro q masks labels hm hl
  change (masks.sigma labels).card ≤ _
  rw [Finset.card_sigma]
  calc
    _ ≤ ∑ _m ∈ masks, labelBound := Finset.sum_le_sum hl
    _ = masks.card * labelBound := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hm

open Classical in
/-- Transfer cap events on the sampled masks and words to their injective
catalog indices. These are the types used by the deterministic samplers. -/
theorem alignedProfiledSampleRoute_card_le_of_image_caps {I M L : Type*}
    [Fintype I] [DecidableEq I] [LinearOrder M] [LinearOrder L]
    (maskOf : M → Finset I) (wordOf : M → L → I → Option (Bool × Bool))
    (sampleMasks : Finset M) (sampleLabels : M → Finset L)
    (query : I → Option (Bool × Bool)) (basePrivateCount l d j₁ maskBound labelBound : ℕ)
    (maskInj : Function.Injective maskOf)
    (labelInj : ∀ m, Set.InjOn (wordOf m) ↑(sampleLabels m)) :
    let q := alignedBasePrivateSites query
    let maskOK := fun mask : Finset I => mask ⊆ q ∧
      mask.card = q.card - (q.card - basePrivateCount + l - d)
    let labelOK := fun m word => alignedBasePrivateSites word = maskOf m ∧
      (alignedOwnerRelabelSites query word query false).card = j₁
    ((sampleMasks.image maskOf).filter maskOK).card ≤ maskBound →
    (∀ m ∈ sampleMasks, maskOK (maskOf m) →
      ((sampleLabels m).image (wordOf m) |>.filter (labelOK m)).card ≤ labelBound) →
      (alignedProfiledSampleRoute maskOf wordOf sampleMasks sampleLabels query
        basePrivateCount l d j₁).card ≤ maskBound * labelBound := by
  intro q maskOK labelOK hm hl
  apply alignedProfiledSampleRoute_card_le_of_caps maskOf wordOf sampleMasks sampleLabels
    query basePrivateCount l d j₁ maskBound labelBound
  · rw [Finset.filter_image, Finset.card_image_of_injective _ maskInj] at hm
    exact hm
  · intro m hm
    obtain ⟨hs, hok⟩ := Finset.mem_filter.mp hm
    have hc := hl m hs hok
    rw [Finset.filter_image, Finset.card_image_of_injOn
      ((labelInj m).mono (Finset.filter_subset _ _))] at hc
    exact hc

/-- Bound the concrete routed list by the unrestricted query-mask and
query-label counts. The sampled sizes can be bounded more tightly
before taking their product. -/
theorem alignedProfiledSampleRoute_card_le {I M L : Type*} [Fintype I] [DecidableEq I]
    [LinearOrder M] [LinearOrder L]
    (maskOf : M → Finset I) (wordOf : M → L → I → Option (Bool × Bool))
    (sampleMasks : Finset M) (sampleLabels : M → Finset L)
    (query : I → Option (Bool × Bool)) (basePrivateCount l d j₁ : ℕ)
    (maskInj : Function.Injective maskOf) (labelInj : ∀ m, Function.Injective (wordOf m)) :
    let q := (alignedBasePrivateSites query).card
    let resolved := q - basePrivateCount + l - d
    resolved ≤ q →
      (alignedProfiledSampleRoute maskOf wordOf sampleMasks sampleLabels query
        basePrivateCount l d j₁).card ≤
        q.choose resolved * (4 ^ resolved * (Fintype.card I - q).choose j₁ * 3 ^ j₁) := by
  intro q resolved hresolved
  let privateSites := alignedBasePrivateSites query
  let masks := sampleMasks.filter fun m => maskOf m ⊆ privateSites ∧
    (maskOf m).card = q - resolved
  let labels := fun m => (sampleLabels m).filter fun v =>
    alignedBasePrivateSites (wordOf m v) = maskOf m ∧
      (alignedOwnerRelabelSites query (wordOf m v) query false).card = j₁
  have hm : masks.card ≤ q.choose resolved := by
    let toMask : ↥masks → {m : Finset I // m ⊆ privateSites ∧ m.card = q - resolved} :=
      fun m => ⟨maskOf m, (Finset.mem_filter.mp m.property).2⟩
    have hinj : Function.Injective toMask := fun _ _ he =>
      Subtype.ext (maskInj (congrArg Subtype.val he))
    have hc := Nat.card_le_card_of_injective toMask hinj
    rw [alignedOwnerQueryMaskList_card_resolved privateSites resolved hresolved] at hc
    simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using hc
  have hl m (mem : m ∈ masks) :
      (labels m).card ≤ 4 ^ resolved * (Fintype.card I - q).choose j₁ * 3 ^ j₁ := by
    obtain ⟨hsub, hsize⟩ := (Finset.mem_filter.mp mem).2
    have hdifference : (privateSites \ maskOf m).card = resolved := by
      rw [Finset.card_sdiff_of_subset hsub, hsize]
      change q - (q - resolved) = resolved
      omega
    let toWord : ↥(labels m) → {owner // alignedBasePrivateSites owner = maskOf m ∧
        (alignedOwnerRelabelSites query owner query false).card = j₁} :=
      fun v => ⟨wordOf m v, (Finset.mem_filter.mp v.property).2⟩
    have hinj : Function.Injective toWord := fun _ _ he =>
      Subtype.ext (labelInj m (congrArg Subtype.val he))
    have hc := Nat.card_le_card_of_injective toWord hinj
    rw [alignedOwnerQueryLabelList_card query (maskOf m) resolved j₁ hsub hdifference] at hc
    simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using hc
  change (masks.sigma labels).card ≤ _
  rw [Finset.card_sigma]
  calc
    _ ≤ ∑ _m ∈ masks, (4 ^ resolved * (Fintype.card I - q).choose j₁ * 3 ^ j₁) :=
      Finset.sum_le_sum hl
    _ = masks.card * (4 ^ resolved * (Fintype.card I - q).choose j₁ * 3 ^ j₁) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hm

/-- Testing the concrete sampled owner against a given group uses only
the compressed key of that group. -/
theorem alignedProfiledSampleOwner_iff_of_key {I M L : Type*} [Fintype I] [DecidableEq I]
    [LinearOrder M] [LinearOrder L]
    (maskOf : M → Finset I) (wordOf : M → L → I → Option (Bool × Bool))
    (sampleMasks : Finset M) (sampleLabels : M → Finset L)
    (query b c : I → Option (Bool × Bool)) (l d j₀ j₁ : ℕ) (m : M) (label : L)
    (hmask : alignedBasePrivateSites (wordOf m label) = maskOf m)
    (hkey : alignedOwnerCompressionKey (wordOf m label) b =
      alignedOwnerCompressionKey (wordOf m label) c) :
    alignedProfiledSampleOwner maskOf wordOf sampleMasks sampleLabels query b l d j₀ j₁ =
      some (m,label) ↔
    alignedProfiledSampleOwner maskOf wordOf sampleMasks sampleLabels query c l d j₀ j₁ =
      some (m,label) := by
  unfold alignedProfiledSampleOwner
  apply alignedCanonicalOwner_eq_of_candidates
  · have he := congrArg Prod.fst hkey
    change alignedBasePrivateSites b = alignedBasePrivateSites c at he
    rw [he]
  · ext x
    by_cases hx : alignedBasePrivateSites (wordOf m x) = maskOf m
    · have hx' : alignedOwnerCompressionKey (wordOf m x) b =
          alignedOwnerCompressionKey (wordOf m x) c := by
        refine Prod.ext ?_ ?_
        · change alignedBasePrivateSites b = alignedBasePrivateSites c
          exact congrArg Prod.fst hkey
        funext i
        have hprivate : wordOf m x i = none ↔ wordOf m label i = none := by
          have hm := Finset.ext_iff.mp (hx.trans hmask.symm) i
          simpa [alignedBasePrivateSites] using hm
        change (if wordOf m x i = none then none else b i) =
          (if wordOf m x i = none then none else c i)
        simp only [hprivate]
        exact congrFun (congrArg Prod.snd hkey) i
      simp only [Finset.mem_filter, hx, true_and,
        alignedOwnerRelabelSites_eq_of_key query (wordOf m x) b c true hx',
        alignedOwnerRelabelSites_eq_of_key query (wordOf m x) b c false hx']
    · simp [hx]

/-- Rank the ordinary labels of a fixed private mask in site order. -/
def alignedFixedOwnerRank {I : Type*} [Fintype I] [LinearOrder I] (mask : Finset I) :
    {word // alignedBasePrivateSites word = mask} ≃ Fin (4 ^ (maskᶜ : Finset I).card) :=
  (alignedOwnerFixedMaskEquiv mask).trans <|
    (Equiv.arrowCongr ((maskᶜ : Finset I).orderIsoOfFin rfl).toEquiv.symm
      (Equiv.refl (Bool × Bool))).trans (alignedLabelRank (maskᶜ : Finset I).card)

/-- The decoder accepts exactly the ranks of the fixed-mask catalog.
The fallback is never read by a sampled selector. -/
def alignedIndexedOwnerWord {I : Type*} [Fintype I] [LinearOrder I]
    (mask : Finset I) (label : ℕ) : I → Option (Bool × Bool) :=
  if hl : label < 4 ^ (maskᶜ : Finset I).card then
    ((alignedFixedOwnerRank mask).symm ⟨label,hl⟩).val
  else fun _ => none

/-- Convert sampled labels to numeric indices without visiting unsampled ranks. -/
def alignedSampledLabelIndices {I : Type*} [Fintype I] [LinearOrder I]
    (mask : Finset I) (sample : Finset (I → Option (Bool × Bool))) : Finset ℕ :=
  let valid := sample.filter (fun word => alignedBasePrivateSites word = mask)
  valid.attach.map {
    toFun := fun (word : ↥valid) => (alignedFixedOwnerRank mask ⟨word.val, (Finset.mem_filter.mp word.property).2⟩).val
    inj' := fun x y h => Subtype.ext
      (congrArg (fun w : {word // alignedBasePrivateSites word = mask} => w.val)
        ((alignedFixedOwnerRank mask).injective (Fin.ext h))) }

theorem alignedSampledLabelIndices_decode {I : Type*} [Fintype I] [LinearOrder I]
    (mask : Finset I) (sample : Finset (I → Option (Bool × Bool))) (word : I → Option (Bool × Bool))
    (hw : word ∈ sample) (hm : alignedBasePrivateSites word = mask) :
    let index := (alignedFixedOwnerRank mask ⟨word,hm⟩).val
    index ∈ alignedSampledLabelIndices mask sample ∧ alignedIndexedOwnerWord mask index = word := by
  dsimp only
  constructor
  · unfold alignedSampledLabelIndices
    apply Finset.mem_map.mpr
    exact ⟨⟨word,Finset.mem_filter.mpr ⟨hw,hm⟩⟩, Finset.mem_attach _ _, rfl⟩
  · unfold alignedIndexedOwnerWord
    rw [dif_pos (alignedFixedOwnerRank mask ⟨word,hm⟩).isLt]
    exact congrArg Subtype.val ((alignedFixedOwnerRank mask).symm_apply_apply ⟨word,hm⟩)

/-- Every occupied label index decodes to a sampled word of the given mask. -/
theorem alignedSampledLabelIndices_sound {I : Type*} [Fintype I] [LinearOrder I]
    (mask : Finset I) (sample : Finset (I → Option (Bool × Bool))) (index : ℕ)
    (hi : index ∈ alignedSampledLabelIndices mask sample) :
    alignedIndexedOwnerWord mask index ∈ sample ∧
      alignedBasePrivateSites (alignedIndexedOwnerWord mask index) = mask := by
  unfold alignedSampledLabelIndices at hi
  obtain ⟨word,_,rfl⟩ := Finset.mem_map.mp hi
  have hw := Finset.mem_filter.mp word.property
  let k := (alignedFixedOwnerRank mask ⟨word.val,hw.2⟩).val
  change alignedIndexedOwnerWord mask k ∈ sample ∧
    alignedBasePrivateSites (alignedIndexedOwnerWord mask k) = mask
  rw [(alignedSampledLabelIndices_decode mask sample word.val hw.1 hw.2).2]
  exact hw

/-- Two-stage coverage on unindexed samples supplies an owner in the
numeric catalogs, with no extra coverage assumption after indexing. -/
theorem alignedIndexedSampleOwner_exists {I : Type*} [Fintype I] [LinearOrder I]
    (masks : Finset (Finset I)) (labels : Finset I → Finset (I → Option (Bool × Bool)))
    (query base : I → Option (Bool × Bool)) (l d j₀ j₁ : ℕ)
    (hm : ∃ m ∈ masks, AlignedOwnerMaskEligible
      (alignedBasePrivateSites query) (alignedBasePrivateSites base) m l d)
    (hl : ∀ m ∈ masks, AlignedOwnerMaskEligible
      (alignedBasePrivateSites query) (alignedBasePrivateSites base) m l d →
      ∃ w ∈ labels m, alignedBasePrivateSites w = m ∧
        (alignedOwnerRelabelSites query w base true).card = j₀ ∧
        (alignedOwnerRelabelSites query w base false).card = j₁) :
    ∃ group, alignedProfiledSampleOwner
      (alignedMaskCode (I := I)).symm
      (fun m => alignedIndexedOwnerWord ((alignedMaskCode (I := I)).symm m))
      (masks.map (alignedMaskCode (I := I)).toEmbedding)
      (fun m => alignedSampledLabelIndices ((alignedMaskCode (I := I)).symm m) (labels ((alignedMaskCode (I := I)).symm m)))
      query base l d j₀ j₁ = some group := by
  let code := alignedMaskCode (I := I)
  letI : DecidablePred (fun m : Fin (2 ^ Fintype.card I) =>
    AlignedOwnerMaskEligible (alignedBasePrivateSites query) (alignedBasePrivateSites base)
      (code.symm m) l d) := fun _ => by unfold AlignedOwnerMaskEligible; infer_instance
  unfold alignedProfiledSampleOwner
  dsimp only
  obtain ⟨m,hm,he⟩ := hm
  have hmask : ((masks.map code.toEmbedding).filter (fun i => AlignedOwnerMaskEligible
    (alignedBasePrivateSites query) (alignedBasePrivateSites base) (code.symm i) l d)).Nonempty :=
    ⟨code m, Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨m,hm,rfl⟩, by simpa using he⟩⟩
  let choices := fun i =>
    (alignedSampledLabelIndices (code.symm i) (labels (code.symm i))).filter (fun j =>
      alignedBasePrivateSites (alignedIndexedOwnerWord (code.symm i) j) = code.symm i ∧
      (alignedOwnerRelabelSites query (alignedIndexedOwnerWord (code.symm i) j) base true).card = j₀ ∧
      (alignedOwnerRelabelSites query (alignedIndexedOwnerWord (code.symm i) j) base false).card = j₁)
  obtain ⟨i,_,j,_,h⟩ := alignedCanonicalOwner_exists _ choices hmask (by
    intro i hi
    obtain ⟨hs,he⟩ := Finset.mem_filter.mp hi
    obtain ⟨m,hm,rfl⟩ := Finset.mem_map.mp hs
    have he' : AlignedOwnerMaskEligible (alignedBasePrivateSites query)
        (alignedBasePrivateSites base) m l d := by simpa using he
    obtain ⟨w,hw,hwm,h₀,h₁⟩ := hl m hm he'
    have hd := alignedSampledLabelIndices_decode m (labels m) w hw hwm
    refine ⟨(alignedFixedOwnerRank m ⟨w,hwm⟩).val, Finset.mem_filter.mpr ⟨?_,?_⟩⟩
    · simpa using hd.1
    · simpa only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply, hd.2, hwm, h₀, h₁, and_self])
  exact ⟨(i,j),h⟩

/-- The executable local samplers supply a canonical indexed owner for
every compatible incidence, and the query-only route contains it. -/
theorem alignedProfileSampleIndexedOwner_routed {I : Type*} [Fintype I] [LinearOrder I]
    (incidences : Finset ((I → Option (Bool × Bool)) × (I → Option (Bool × Bool))))
    (bases queries : Finset (I → Option (Bool × Bool)))
    (schedule : List (Finset I)) (hs : schedule.Nodup) (hall : schedule.toFinset = Finset.univ)
    (b h τ l d j₀ j₁ : ℕ)
    (hprof : ∀ pair ∈ incidences, AlignedDescends pair.1 pair.2 ∧
      (alignedBasePrivateSites pair.2).card = b ∧ (alignedBasePrivateSites pair.1).card = h ∧
      (alignedBasePrivateSites pair.1).card - (alignedBasePrivateSites pair.2).card = τ)
    (remove : l ≤ b) (add : d ≤ τ) (privateChanges : j₀ ≤ τ - d)
    (ordinaryChanges : j₁ ≤ Fintype.card I - h)
    (query base : I → Option (Bool × Bool)) (incident : (query, base) ∈ incidences) :
    let margin := 5 * Fintype.card I + 2
    let masks := alignedProfileMaskSample incidences bases queries schedule b τ l d margin
    let labels := fun m => alignedProfileLabelSample incidences bases queries m h τ l d j₀ j₁ margin
    let maskOf := (alignedMaskCode (I := I)).symm
    let wordOf := fun m => alignedIndexedOwnerWord (maskOf m)
    let sampleMasks := masks.map (alignedMaskCode (I := I)).toEmbedding
    let sampleLabels := fun m => alignedSampledLabelIndices (maskOf m) (labels (maskOf m));
    ∃ m v, alignedProfiledSampleOwner maskOf wordOf sampleMasks sampleLabels query base l d j₀ j₁ =
        some (m,v) ∧
      (⟨m,v⟩ : Σ _ : Fin (2 ^ Fintype.card I), ℕ) ∈
        alignedProfiledSampleRoute maskOf wordOf sampleMasks sampleLabels query b l d j₁ := by
  intro margin masks labels maskOf wordOf sampleMasks sampleLabels
  have positive := alignedProfileCoverageDenominators_pos (Fintype.card I) b h τ l d j₀ j₁
    remove add privateChanges ordinaryChanges
  have sample := alignedTwoStageOwnerSample_profileLimits incidences bases queries schedule hs hall
    b h τ l d j₀ j₁ margin (by dsimp [margin]; omega) hprof positive.1 positive.2
    (alignedProfileEventCount_lt_exp incidences bases queries)
  obtain ⟨⟨m,v⟩, howner⟩ := alignedIndexedSampleOwner_exists masks labels query base l d j₀ j₁
    (sample.1 (query,base) incident) (sample.2.1 (query,base) incident)
  obtain ⟨descends, hbase, _, _⟩ := hprof (query,base) incident
  refine ⟨m, v, howner, ?_⟩
  simpa only [hbase] using alignedProfiledSampleOwner_mem_profiledRoute maskOf wordOf
    sampleMasks sampleLabels query base l d j₀ j₁ descends m v howner

open Classical in
/-- Decoding indexed sampled labels recovers exactly the words of the
requested mask in the original sample. -/
theorem alignedSampledLabelIndices_image {I : Type*} [Fintype I] [LinearOrder I]
    (mask : Finset I) (sample : Finset (I → Option (Bool × Bool))) :
    (alignedSampledLabelIndices mask sample).image (alignedIndexedOwnerWord mask) =
      sample.filter (fun w => alignedBasePrivateSites w = mask) := by
  ext word
  constructor
  · intro h
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_filter.mpr (alignedSampledLabelIndices_sound mask sample k hk)
  · intro h
    obtain ⟨hw, hm⟩ := Finset.mem_filter.mp h
    have hdecode := alignedSampledLabelIndices_decode mask sample word hw hm
    exact Finset.mem_image.mpr ⟨_, hdecode.1, hdecode.2⟩

theorem alignedIndexedOwnerWord_injOn_sample {I : Type*} [Fintype I] [LinearOrder I]
    (mask : Finset I) (sample : Finset (I → Option (Bool × Bool))) :
    Set.InjOn (alignedIndexedOwnerWord mask) ↑(alignedSampledLabelIndices mask sample) := by
  intro i hi j hj he
  have within {k : ℕ} (hk : k ∈ alignedSampledLabelIndices mask sample) :
      k < 4 ^ (maskᶜ : Finset I).card := by
    unfold alignedSampledLabelIndices at hk
    obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hk
    exact (alignedFixedOwnerRank mask ⟨w.val, (Finset.mem_filter.mp w.property).2⟩).isLt
  rw [alignedIndexedOwnerWord, dif_pos (within hi), alignedIndexedOwnerWord,
    dif_pos (within hj)] at he
  exact congrArg Fin.val ((alignedFixedOwnerRank mask).symm.injective (Subtype.ext he))

open Classical in
/-- The local samplers' cap events bound the actual numeric route. -/
theorem alignedProfileSampleIndexedRoute_card_le {I : Type*} [Fintype I] [LinearOrder I]
    (incidences : Finset ((I → Option (Bool × Bool)) × (I → Option (Bool × Bool))))
    (bases queries : Finset (I → Option (Bool × Bool)))
    (schedule : List (Finset I)) (hs : schedule.Nodup) (hall : schedule.toFinset = Finset.univ)
    (b h τ l d j₀ j₁ : ℕ)
    (hprof : ∀ pair ∈ incidences, AlignedDescends pair.1 pair.2 ∧
      (alignedBasePrivateSites pair.2).card = b ∧ (alignedBasePrivateSites pair.1).card = h ∧
      (alignedBasePrivateSites pair.1).card - (alignedBasePrivateSites pair.2).card = τ)
    (remove : l ≤ b) (add : d ≤ τ) (privateChanges : j₀ ≤ τ - d)
    (ordinaryChanges : j₁ ≤ Fintype.card I - h)
    (query : I → Option (Bool × Bool)) (hquery : query ∈ queries) (labelBound : ℕ) :
    let margin := 5 * Fintype.card I + 2
    let masks := alignedProfileMaskSample incidences bases queries schedule b τ l d margin
    let labels := fun m => alignedProfileLabelSample incidences bases queries m h τ l d j₀ j₁ margin
    let maskOf := (alignedMaskCode (I := I)).symm
    let wordOf := fun m => alignedIndexedOwnerWord (maskOf m)
    let sampleMasks := masks.map (alignedMaskCode (I := I)).toEmbedding
    let sampleLabels := fun m => alignedSampledLabelIndices (maskOf m) (labels (maskOf m));
    (∀ m ∈ masks, m ∈ alignedProfileMaskLimit b l d (.inr query) →
      alignedUniformSampleBound
        (4 ^ l * ((τ - d).choose j₀ * (Fintype.card I - h).choose j₁) * 3 ^ (j₀ + j₁))
        margin (alignedProfileLabelLimit m j₀ j₁ (.inr query)).card ≤ labelBound) →
    (alignedProfiledSampleRoute maskOf wordOf sampleMasks sampleLabels query b l d j₁).card ≤
      alignedUniformSampleBound (b.choose l * τ.choose d) margin
        (alignedProfileMaskLimit b l d (.inr query)).card * labelBound := by
  intro margin masks labels maskOf wordOf sampleMasks sampleLabels hlabel
  have positive := alignedProfileCoverageDenominators_pos (Fintype.card I) b h τ l d j₀ j₁
    remove add privateChanges ordinaryChanges
  have sample := alignedTwoStageOwnerSample_profileLimits incidences bases queries schedule hs hall
    b h τ l d j₀ j₁ margin (by dsimp [margin]; omega) hprof positive.1 positive.2
    (alignedProfileEventCount_lt_exp incidences bases queries)
  have hlimit : Sum.inr query ∈ bases.disjSum queries := Finset.mem_disjSum.mpr (by simp [hquery])
  have hmaskImage : sampleMasks.image maskOf = masks := by
    ext x
    constructor
    · intro hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp hk
      simpa [maskOf] using hm
    · intro hx
      exact Finset.mem_image.mpr ⟨alignedMaskCode x, Finset.mem_map.mpr ⟨x,hx,rfl⟩,
        (alignedMaskCode (I := I)).symm_apply_apply x⟩
  apply alignedProfiledSampleRoute_card_le_of_image_caps maskOf wordOf sampleMasks sampleLabels
    query b l d j₁ _ labelBound maskOf.injective
    (fun m => alignedIndexedOwnerWord_injOn_sample (maskOf m) (labels (maskOf m)))
  · apply le_trans (Finset.card_le_card _) (Nat.le_of_lt (sample.2.2.1 _ hlimit))
    rw [hmaskImage]
    intro m hm
    obtain ⟨hs, hp⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_inter.mpr ⟨hs, Finset.mem_powersetCard.mpr hp⟩
  · intro m hm hmOK
    obtain ⟨x, hx, he⟩ := Finset.mem_map.mp hm
    have hm' : maskOf m ∈ masks := by
      simpa [maskOf, ← he] using hx
    have hmLimit : maskOf m ∈ alignedProfileMaskLimit b l d (.inr query) :=
      Finset.mem_powersetCard.mpr hmOK
    refine (Finset.card_le_card ?_).trans ((Nat.le_of_lt (sample.2.2.2 _ _ hlimit)).trans
      (hlabel (maskOf m) hm' hmLimit))
    change ((alignedSampledLabelIndices (maskOf m) (labels (maskOf m))).image
      (alignedIndexedOwnerWord (maskOf m))).filter _ ⊆ _
    rw [alignedSampledLabelIndices_image]
    intro w hw
    obtain ⟨hw', quality⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hw').1, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, quality⟩⟩

/-- The local inputs and feasibility conditions needed by the two-stage
owner sampler on one block. -/
structure AlignedLocalOwnerProfile (I : Type*) [Fintype I] [LinearOrder I] where
  incidences : Finset ((I → Option (Bool × Bool)) × (I → Option (Bool × Bool)))
  bases : Finset (I → Option (Bool × Bool))
  queries : Finset (I → Option (Bool × Bool))
  schedule : List (Finset I)
  scheduleNodup : schedule.Nodup
  scheduleComplete : schedule.toFinset = Finset.univ
  basePrivate : ℕ
  queryPrivate : ℕ
  difference : ℕ
  remove : ℕ
  add : ℕ
  privateChanges : ℕ
  ordinaryChanges : ℕ
  incidenceProfile : ∀ p ∈ incidences, AlignedDescends p.1 p.2 ∧
    (alignedBasePrivateSites p.2).card = basePrivate ∧
    (alignedBasePrivateSites p.1).card = queryPrivate ∧
    (alignedBasePrivateSites p.1).card - (alignedBasePrivateSites p.2).card = difference
  removeFeasible : remove ≤ basePrivate
  addFeasible : add ≤ difference
  privateChangesFeasible : privateChanges ≤ difference - add
  ordinaryChangesFeasible : ordinaryChanges ≤ Fintype.card I - queryPrivate

namespace AlignedLocalOwnerProfile

variable {I : Type*} [Fintype I] [LinearOrder I]

def sampleMasks (p : AlignedLocalOwnerProfile I) : Finset (Fin (2 ^ Fintype.card I)) :=
  (alignedProfileMaskSample p.incidences p.bases p.queries p.schedule
    p.basePrivate p.difference p.remove p.add (5 * Fintype.card I + 2)).map
      (alignedMaskCode (I := I)).toEmbedding

def sampleLabels (p : AlignedLocalOwnerProfile I) (m : Fin (2 ^ Fintype.card I)) : Finset ℕ :=
  let mask := (alignedMaskCode (I := I)).symm m
  alignedSampledLabelIndices mask (alignedProfileLabelSample p.incidences p.bases p.queries mask
    p.queryPrivate p.difference p.remove p.add p.privateChanges p.ordinaryChanges
    (5 * Fintype.card I + 2))

def route (p : AlignedLocalOwnerProfile I) (query : I → Option (Bool × Bool)) :
    Finset (Σ _ : Fin (2 ^ Fintype.card I), ℕ) :=
  alignedProfiledSampleRoute (alignedMaskCode (I := I)).symm
    (fun m => alignedIndexedOwnerWord ((alignedMaskCode (I := I)).symm m))
    p.sampleMasks p.sampleLabels query p.basePrivate p.remove p.add p.ordinaryChanges

def owner (p : AlignedLocalOwnerProfile I) (query base : I → Option (Bool × Bool)) :
    Option (Fin (2 ^ Fintype.card I) × ℕ) :=
  alignedProfiledSampleOwner (alignedMaskCode (I := I)).symm
    (fun m => alignedIndexedOwnerWord ((alignedMaskCode (I := I)).symm m))
    p.sampleMasks p.sampleLabels query base p.remove p.add p.privateChanges p.ordinaryChanges

theorem owner_routed (p : AlignedLocalOwnerProfile I) (query base : I → Option (Bool × Bool))
    (incident : (query, base) ∈ p.incidences) :
    ∃ g ∈ p.route query, p.owner query base = some (g.1,g.2) := by
  obtain ⟨m, v, howner, hroute⟩ := alignedProfileSampleIndexedOwner_routed
    p.incidences p.bases p.queries p.schedule p.scheduleNodup p.scheduleComplete
    p.basePrivate p.queryPrivate p.difference p.remove p.add p.privateChanges p.ordinaryChanges
    p.incidenceProfile p.removeFeasible p.addFeasible p.privateChangesFeasible
    p.ordinaryChangesFeasible query base incident
  exact ⟨⟨m,v⟩, hroute, howner⟩

theorem route_card_le (p : AlignedLocalOwnerProfile I) (query : I → Option (Bool × Bool))
    (hquery : query ∈ p.queries) (labelBound : ℕ) :
    let margin := 5 * Fintype.card I + 2
    let masks := alignedProfileMaskSample p.incidences p.bases p.queries p.schedule
      p.basePrivate p.difference p.remove p.add margin
    let maskLimit := alignedProfileMaskLimit p.basePrivate p.remove p.add (.inr query)
    (∀ m ∈ masks, m ∈ maskLimit →
      alignedUniformSampleBound
        (4 ^ p.remove * ((p.difference - p.add).choose p.privateChanges *
          (Fintype.card I - p.queryPrivate).choose p.ordinaryChanges) *
          3 ^ (p.privateChanges + p.ordinaryChanges)) margin
        (alignedProfileLabelLimit m p.privateChanges p.ordinaryChanges (.inr query)).card ≤ labelBound) →
    (p.route query).card ≤ alignedUniformSampleBound
      (p.basePrivate.choose p.remove * p.difference.choose p.add) margin maskLimit.card * labelBound :=
  alignedProfileSampleIndexedRoute_card_le p.incidences p.bases p.queries p.schedule
    p.scheduleNodup p.scheduleComplete p.basePrivate p.queryPrivate p.difference
    p.remove p.add p.privateChanges p.ordinaryChanges p.incidenceProfile
    p.removeFeasible p.addFeasible p.privateChangesFeasible p.ordinaryChangesFeasible query hquery labelBound

end AlignedLocalOwnerProfile

/-- The blockwise product of the concrete local routes contains the tuple
of chosen owners and obeys the product of the local list bounds. -/
theorem alignedLocalOwnerProfile_productRoute {B : Type*} [Fintype B] [DecidableEq B]
    {I : B → Type*} [∀ b, Fintype (I b)] [∀ b, LinearOrder (I b)]
    (profile : ∀ b, AlignedLocalOwnerProfile (I b))
    (query base : ∀ b, I b → Option (Bool × Bool))
    (incidence : ∀ b, (query b, base b) ∈ (profile b).incidences)
    (bound : B → ℕ) (cap : ∀ b, ((profile b).route (query b)).card ≤ bound b) :
    let routes := fun b => (profile b).route (query b)
    (Fintype.piFinset routes).card ≤ ∏ b, bound b ∧
      ∃ owner ∈ Fintype.piFinset routes, ∀ b,
        (profile b).owner (query b) (base b) = some ((owner b).1, (owner b).2) := by
  intro routes
  choose owner hroute howner using fun b => (profile b).owner_routed (query b) (base b) (incidence b)
  exact ⟨alignedBlockOwnerRoute_card_le routes bound cap,
    owner, alignedBlockOwnerRoute_mem routes owner hroute, howner⟩

/-- An injective numeric encoding of an occupied mask-label pair. The
canonical choice continues to use mask order followed by label order. -/
def alignedSampledGroupCode (maskCount : ℕ) : (Σ _ : Fin maskCount, ℕ) ↪ ℕ where
  toFun p := Nat.pair p.1.val p.2
  inj' := by
    rintro ⟨m,l⟩ ⟨n,k⟩ h
    have he : (m.val,l) = (n.val,k) := Nat.pairEquiv.injective h
    have hm : m = n := Fin.ext (congrArg Prod.fst he)
    subst n
    have hl : l = k := congrArg Prod.snd he
    subst k
    rfl

/-- Flatten only sampled pairs, then order their codes to obtain the
dense group coordinates used by the coefficient batches. -/
def alignedSampledGroupRanks {maskCount : ℕ}
    (masks : Finset (Fin maskCount)) (labels : Fin maskCount → Finset ℕ) :
    (masks.sigma labels : Finset (Σ _ : Fin maskCount, ℕ)) ≃ Fin ((masks.sigma labels).card) :=
  let codes := (masks.sigma labels).map (alignedSampledGroupCode maskCount)
  let source := masks.sigma labels
  let encode : source ≃ codes := {
    toFun := fun p => ⟨alignedSampledGroupCode maskCount p.val, Finset.mem_map.mpr ⟨p.val,p.property,rfl⟩⟩
    invFun := fun c =>
      let p := Nat.pairEquiv.symm c.val
      have h : ∃ g ∈ source, alignedSampledGroupCode maskCount g = c.val := Finset.mem_map.mp c.property
      have hbound : p.1 < maskCount := by
        obtain ⟨⟨m,l⟩,_,hc⟩ := h
        have hp : p = (m.val,l) := by
          change Nat.pair m.val l = c.val at hc
          exact (congrArg Nat.pairEquiv.symm hc).symm.trans
            (Nat.pairEquiv.symm_apply_apply (m.val,l))
        rw [hp]
        exact m.isLt
      ⟨⟨⟨p.1,hbound⟩,p.2⟩, by
        obtain ⟨⟨m,l⟩,hm,hc⟩ := h
        have hp : p = (m.val,l) := by
          change Nat.pair m.val l = c.val at hc
          exact (congrArg Nat.pairEquiv.symm hc).symm.trans
            (Nat.pairEquiv.symm_apply_apply (m.val,l))
        simpa only [hp] using hm⟩
    left_inv := by
      intro p
      rcases p with ⟨⟨m,l⟩,hp⟩
      apply Subtype.ext
      change (⟨⟨(Nat.pairEquiv.symm (Nat.pair m.val l)).1,_⟩,
        (Nat.pairEquiv.symm (Nat.pair m.val l)).2⟩ : Σ _ : Fin maskCount, ℕ) = ⟨m,l⟩
      have he : Nat.pairEquiv.symm (Nat.pair m.val l) = (m.val,l) :=
        Nat.pairEquiv.symm_apply_apply (m.val,l)
      exact Sigma.ext (Fin.ext (congrArg Prod.fst he)) (heq_of_eq (congrArg Prod.snd he))
    right_inv := by
      intro c
      apply Subtype.ext
      exact Nat.pairEquiv.apply_symm_apply c.val }
  encode.trans (codes.orderIsoOfFin (Finset.card_map _)).symm.toEquiv

/-- Convert a query's bounded mask-label route into dense group indices.
The map preserves the number of routed groups. -/
def alignedSampledGroupRoute {maskCount : ℕ}
    (masks : Finset (Fin maskCount)) (labels : Fin maskCount → Finset ℕ)
    (routeMasks : Finset (Fin maskCount)) (routeLabels : Fin maskCount → Finset ℕ) :
    Finset (Fin ((masks.sigma labels).card)) :=
  let route := (masks ∩ routeMasks).sigma (fun m => labels m ∩ routeLabels m)
  let includeRoute : route ↪ (masks.sigma labels : Finset (Σ _ : Fin maskCount, ℕ)) :=
    { toFun := fun group => ⟨group.val, by
        obtain ⟨hm, hl⟩ := Finset.mem_sigma.mp group.property
        exact Finset.mem_sigma.mpr ⟨(Finset.mem_inter.mp hm).1, (Finset.mem_inter.mp hl).1⟩⟩
      inj' := fun _ _ h => Subtype.ext (congrArg (fun x : ↥(masks.sigma labels) => x.val) h) }
  route.attach.map (includeRoute.trans (alignedSampledGroupRanks masks labels).toEmbedding)

theorem alignedSampledGroupRoute_card {maskCount : ℕ}
    (masks : Finset (Fin maskCount)) (labels : Fin maskCount → Finset ℕ)
    (routeMasks : Finset (Fin maskCount)) (routeLabels : Fin maskCount → Finset ℕ) :
    (alignedSampledGroupRoute masks labels routeMasks routeLabels).card =
      ((masks ∩ routeMasks).sigma (fun m => labels m ∩ routeLabels m)).card := by
  simp [alignedSampledGroupRoute]

theorem alignedSampledGroupRoute_mem {maskCount : ℕ}
    (masks : Finset (Fin maskCount)) (labels : Fin maskCount → Finset ℕ)
    (routeMasks : Finset (Fin maskCount)) (routeLabels : Fin maskCount → Finset ℕ)
    (g : (masks.sigma labels : Finset (Σ _ : Fin maskCount, ℕ))) :
    alignedSampledGroupRanks masks labels g ∈ alignedSampledGroupRoute masks labels routeMasks routeLabels ↔
      g.val ∈ (masks ∩ routeMasks).sigma (fun m => labels m ∩ routeLabels m) := by
  unfold alignedSampledGroupRoute
  dsimp only
  rw [Finset.mem_map]
  constructor
  · rintro ⟨x,_,hx⟩
    have he : x.val = g.val := by
      exact congrArg (fun z : ↥(masks.sigma labels) => z.val)
        ((alignedSampledGroupRanks masks labels).injective hx)
    exact he ▸ x.property
  · intro h
    exact ⟨⟨g.val,h⟩, Finset.mem_attach _ _, rfl⟩

/-- Binary lookup in a cached sorted code vector. The interval is
represented by its starting position and length. -/
def sortedCodeLookup {n : ℕ} (codes : Vector ℕ n) (target lo span : ℕ)
    (h : lo + span ≤ n) : Option ℕ :=
  if hz : span = 0 then none
  else
    let half := span / 2
    let mid := lo + half
    have hm : mid < n := by dsimp [mid, half]; omega
    let value := codes[mid]
    if value < target then
      sortedCodeLookup codes target (mid+1) (span-half-1) (by dsimp [mid, half]; omega)
    else if target < value then
      sortedCodeLookup codes target lo half (by dsimp [half]; omega)
    else some mid
termination_by span
decreasing_by all_goals omega

theorem sortedCodeLookup_correct {n : ℕ} (codes : Vector ℕ n)
    (hs : StrictMono codes.get) (i : Fin n) (lo span : ℕ)
    (h : lo + span ≤ n) (hlo : lo ≤ i.val) (hhi : i.val < lo + span) :
    sortedCodeLookup codes (codes.get i) lo span h = some i.val := by
  rw [sortedCodeLookup]
  simp only [dif_neg (show span ≠ 0 by omega)]
  have hmid : lo + span / 2 < n := by omega
  let mid : Fin n := ⟨lo + span / 2, hmid⟩
  change (if codes.get mid < codes.get i then _ else
    if codes.get i < codes.get mid then _ else _) = _
  split
  · rename_i ht
    have hi : mid < i := hs.lt_iff_lt.mp ht
    have hmid' : lo + span / 2 < i.val := hi
    exact sortedCodeLookup_correct codes hs i _ _ _ (by omega) (by omega)
  · rename_i ht
    split
    · rename_i ht'
      have hi : i < mid := hs.lt_iff_lt.mp ht'
      have hmid' : i.val < lo + span / 2 := hi
      exact sortedCodeLookup_correct codes hs i _ _ _ hlo (by omega)
    · rename_i ht'
      have he : codes.get mid = codes.get i := le_antisymm (Nat.le_of_not_gt ht') (Nat.le_of_not_gt ht)
      exact congrArg (fun k : Fin n => some k.val) (hs.injective he)
termination_by span
decreasing_by all_goals omega

namespace AlignedLocalOwnerProfile

variable {I : Type*} [Fintype I] [LinearOrder I]

/-- Materialize labels only for sampled masks. Binary search locates the
mask's retained label table by its existing numeric code. -/
def prepareLabels (p : AlignedLocalOwnerProfile I) :
    Fin (2 ^ Fintype.card I) → Finset ℕ :=
  let masks := p.sampleMasks
  let order := masks.orderIsoOfFin rfl
  let codes := Vector.ofFn fun i => (order i).val.val
  let labels := Vector.ofFn fun i => p.sampleLabels (order i).val
  fun m => match sortedCodeLookup codes m.val 0 masks.card (by omega) with
    | none => ∅
    | some k => if hk : k < masks.card then labels.get ⟨k,hk⟩ else ∅

theorem prepareLabels_eq (p : AlignedLocalOwnerProfile I) (m : Fin (2 ^ Fintype.card I))
    (hm : m ∈ p.sampleMasks) : p.prepareLabels m = p.sampleLabels m := by
  let masks := p.sampleMasks
  let order := masks.orderIsoOfFin rfl
  let codes := Vector.ofFn fun i => (order i).val.val
  let i := order.symm ⟨m,hm⟩
  have hi : (order i).val = m := congrArg Subtype.val (order.apply_symm_apply ⟨m,hm⟩)
  have hcode : codes.get i = m.val := by
    simp only [codes, alignedVector_get_ofFn, hi]
  have hmono : StrictMono codes.get := by
    intro a b hab
    simp only [codes, alignedVector_get_ofFn]
    exact order.strictMono hab
  have hlookup : sortedCodeLookup codes m.val 0 masks.card (by omega) = some i.val := by
    rw [← hcode]
    exact sortedCodeLookup_correct codes hmono i 0 masks.card (by omega) (by omega) (by simpa using i.isLt)
  change (match sortedCodeLookup codes m.val 0 masks.card (by omega) with
    | none => ∅
    | some k => if hk : k < masks.card then
        (Vector.ofFn fun j => p.sampleLabels (order j).val).get ⟨k,hk⟩ else ∅) = _
  rw [hlookup]
  simp only [dif_pos i.isLt, alignedVector_get_ofFn]
  exact congrArg p.sampleLabels hi

/-- Return a reusable query-route function with the local label tables
already materialized. -/
def prepareRoute (p : AlignedLocalOwnerProfile I) :
    (I → Option (Bool × Bool)) → Finset (Σ _ : Fin (2 ^ Fintype.card I), ℕ) :=
  let labels := p.prepareLabels
  let masks := p.sampleMasks
  fun query => alignedProfiledSampleRoute (alignedMaskCode (I := I)).symm
    (fun m => alignedIndexedOwnerWord ((alignedMaskCode (I := I)).symm m))
    masks labels query p.basePrivate p.remove p.add p.ordinaryChanges

theorem prepareRoute_eq (p : AlignedLocalOwnerProfile I) (query : I → Option (Bool × Bool)) :
    p.prepareRoute query = p.route query := by
  ext g
  rcases g with ⟨m,v⟩
  simp only [prepareRoute, route, alignedProfiledSampleRoute, Finset.mem_sigma]
  constructor <;> rintro ⟨hm, hv⟩
  · have hs := (Finset.mem_filter.mp hm).1
    exact ⟨hm, by rwa [p.prepareLabels_eq m hs] at hv⟩
  · have hs := (Finset.mem_filter.mp hm).1
    exact ⟨hm, by rwa [p.prepareLabels_eq m hs]⟩

/-- Reuse the same materialized label tables for canonical owner tests. -/
def prepareOwner (p : AlignedLocalOwnerProfile I) :
    (I → Option (Bool × Bool)) → (I → Option (Bool × Bool)) →
      Option (Fin (2 ^ Fintype.card I) × ℕ) :=
  let labels := p.prepareLabels
  let masks := p.sampleMasks
  fun query base => alignedProfiledSampleOwner (alignedMaskCode (I := I)).symm
    (fun m => alignedIndexedOwnerWord ((alignedMaskCode (I := I)).symm m))
    masks labels query base p.remove p.add p.privateChanges p.ordinaryChanges

theorem prepareOwner_eq (p : AlignedLocalOwnerProfile I) (query base : I → Option (Bool × Bool)) :
    p.prepareOwner query base = p.owner query base := by
  letI : DecidablePred (fun m : Fin (2 ^ Fintype.card I) =>
    AlignedOwnerMaskEligible (alignedBasePrivateSites query) (alignedBasePrivateSites base)
      ((alignedMaskCode (I := I)).symm m) p.remove p.add) :=
    fun _ => by unfold AlignedOwnerMaskEligible; infer_instance
  unfold prepareOwner owner alignedProfiledSampleOwner alignedCanonicalOwner
  dsimp only
  split
  · rename_i hm
    have hmin := Finset.min'_mem _ hm
    simp only [Finset.mem_filter] at hmin
    let m := (p.sampleMasks.filter (fun m =>
      AlignedOwnerMaskEligible (alignedBasePrivateSites query) (alignedBasePrivateSites base)
        ((alignedMaskCode (I := I)).symm m) p.remove p.add)).min' hm
    let mask := (alignedMaskCode (I := I)).symm m
    exact congrArg (fun labels : Finset ℕ =>
      let eligible := labels.filter fun label =>
        alignedBasePrivateSites (alignedIndexedOwnerWord mask label) = mask ∧
          (alignedOwnerRelabelSites query (alignedIndexedOwnerWord mask label) base true).card =
            p.privateChanges ∧
          (alignedOwnerRelabelSites query (alignedIndexedOwnerWord mask label) base false).card =
            p.ordinaryChanges
      if hl : eligible.Nonempty then some (m, eligible.min' hl) else none)
        (p.prepareLabels_eq m hmin.1)
  · rfl

end AlignedLocalOwnerProfile

/-- Prepare one local route function per block and share the array
across queries. The block tag reconnects the dependent output type. -/
def prepareProfiledBlockRoutes {blocks : ℕ} {I : Fin blocks → Type*}
    [∀ b, Fintype (I b)] [∀ b, LinearOrder (I b)]
    (profiles : ∀ b, AlignedLocalOwnerProfile (I b)) :
    (∀ b, I b → Option (Bool × Bool)) →
      Finset (∀ b, Σ _ : Fin (2 ^ Fintype.card (I b)), ℕ) :=
  let routes := Vector.ofFn fun b => (⟨b, (profiles b).prepareRoute⟩ :
    Σ b : Fin blocks, (I b → Option (Bool × Bool)) →
      Finset (Σ _ : Fin (2 ^ Fintype.card (I b)), ℕ))
  fun query => Fintype.piFinset fun b =>
    let entry := routes.get b
    if tag : entry.1 = b then (tag ▸ entry.2) (query b) else ∅

theorem prepareProfiledBlockRoutes_eq {blocks : ℕ} {I : Fin blocks → Type*}
    [∀ b, Fintype (I b)] [∀ b, LinearOrder (I b)]
    (profiles : ∀ b, AlignedLocalOwnerProfile (I b))
    (query : ∀ b, I b → Option (Bool × Bool)) :
    prepareProfiledBlockRoutes profiles query =
      Fintype.piFinset (fun b => (profiles b).route (query b)) := by
  unfold prepareProfiledBlockRoutes
  congr 1
  funext b
  let table := Vector.ofFn fun b => (⟨b, (profiles b).prepareRoute⟩ :
    Σ b : Fin blocks, (I b → Option (Bool × Bool)) →
      Finset (Σ _ : Fin (2 ^ Fintype.card (I b)), ℕ))
  have he : table.get b = ⟨b, (profiles b).prepareRoute⟩ := alignedVector_get_ofFn _ _
  calc
    _ = (profiles b).prepareRoute (query b) := by
      have hlookup := congrArg (fun entry : Σ b : Fin blocks, (I b → Option (Bool × Bool)) →
        Finset (Σ _ : Fin (2 ^ Fintype.card (I b)), ℕ) =>
          if tag : entry.1 = b then (tag ▸ entry.2) (query b) else ∅) he
      simpa only [dif_pos (rfl : b = b), dite_true] using hlookup
    _ = _ := (profiles b).prepareRoute_eq (query b)

theorem prepareProfiledBlockRoutes_correct {blocks : ℕ} {I : Fin blocks → Type*}
    [∀ b, Fintype (I b)] [∀ b, LinearOrder (I b)]
    (profiles : ∀ b, AlignedLocalOwnerProfile (I b))
    (query base : ∀ b, I b → Option (Bool × Bool))
    (incidence : ∀ b, (query b, base b) ∈ (profiles b).incidences)
    (bound : Fin blocks → ℕ) (cap : ∀ b, ((profiles b).route (query b)).card ≤ bound b) :
    (prepareProfiledBlockRoutes profiles query).card ≤ ∏ b, bound b ∧
      ∃ owner ∈ prepareProfiledBlockRoutes profiles query, ∀ b,
        (profiles b).prepareOwner (query b) (base b) = some ((owner b).1, (owner b).2) := by
  simp only [prepareProfiledBlockRoutes_eq, AlignedLocalOwnerProfile.prepareOwner_eq]
  exact alignedLocalOwnerProfile_productRoute profiles query base incidence bound cap

/-- Materialize the sorted sampled-group codes once for indexed lookups. -/
def alignedSampledGroupCodeVector {maskCount : ℕ}
    (masks : Finset (Fin maskCount)) (labels : Fin maskCount → Finset ℕ) :
    Vector ℕ ((masks.sigma labels).card) :=
  ⟨((masks.sigma labels).map (alignedSampledGroupCode maskCount)).sort.toArray,
    by simp [Finset.length_sort]⟩

private theorem alignedSampledGroupCodeVector_get {maskCount : ℕ}
    (masks : Finset (Fin maskCount)) (labels : Fin maskCount → Finset ℕ)
    (i : Fin ((masks.sigma labels).card)) :
    (alignedSampledGroupCodeVector masks labels).get i =
      alignedSampledGroupCode maskCount ((alignedSampledGroupRanks masks labels).symm i).val := by
  let codes := (masks.sigma labels).map (alignedSampledGroupCode maskCount)
  change codes.sort[i.val]'(by simpa only [codes, Finset.length_sort, Finset.card_map] using i.isLt) =
    Nat.pairEquiv (Nat.pairEquiv.symm ((codes.orderIsoOfFin (Finset.card_map _)) i).val)
  rw [Equiv.apply_symm_apply]
  rfl

/-- Searching the cached array recovers the assigned dense group rank
without calling the linear lookup in the order-isomorphism specification. -/
theorem alignedSampledGroupLookup_correct {maskCount : ℕ}
    (masks : Finset (Fin maskCount)) (labels : Fin maskCount → Finset ℕ)
    (group : (masks.sigma labels : Finset (Σ _ : Fin maskCount, ℕ))) :
    sortedCodeLookup (alignedSampledGroupCodeVector masks labels)
      (alignedSampledGroupCode maskCount group.val) 0 ((masks.sigma labels).card)
      (by omega) = some (alignedSampledGroupRanks masks labels group).val := by
  let i := alignedSampledGroupRanks masks labels group
  have hcode := alignedSampledGroupCodeVector_get masks labels i
  dsimp only [i] at hcode
  rw [Equiv.symm_apply_apply] at hcode
  rw [← hcode]
  apply sortedCodeLookup_correct
  · intro a b hab
    let codes := (masks.sigma labels).map (alignedSampledGroupCode maskCount)
    change codes.sort[a.val]'(by simpa only [codes, Finset.length_sort, Finset.card_map] using a.isLt) <
      codes.sort[b.val]'(by simpa only [codes, Finset.length_sort, Finset.card_map] using b.isLt)
    change codes.orderEmbOfFin (Finset.card_map _) a < codes.orderEmbOfFin (Finset.card_map _) b
    exact (codes.orderEmbOfFin (Finset.card_map _)).strictMono hab
  · omega
  · simpa using i.isLt

/-- Look up the dense rank of a sampled group in a shared cached array. -/
def alignedSampledGroupCachedRank {maskCount : ℕ}
    (masks : Finset (Fin maskCount)) (labels : Fin maskCount → Finset ℕ)
    (codes : Vector ℕ ((masks.sigma labels).card))
    (hcodes : codes = alignedSampledGroupCodeVector masks labels)
    (group : (masks.sigma labels : Finset (Σ _ : Fin maskCount, ℕ))) :
    Fin ((masks.sigma labels).card) :=
  ⟨(sortedCodeLookup codes (alignedSampledGroupCode maskCount group.val)
      0 ((masks.sigma labels).card) (by omega)).getD 0, by
    subst codes
    rw [alignedSampledGroupLookup_correct masks labels group]
    exact (alignedSampledGroupRanks masks labels group).isLt⟩

theorem alignedSampledGroupCachedRank_eq {maskCount : ℕ}
    (masks : Finset (Fin maskCount)) (labels : Fin maskCount → Finset ℕ)
    (codes : Vector ℕ ((masks.sigma labels).card))
    (hcodes : codes = alignedSampledGroupCodeVector masks labels)
    (group : (masks.sigma labels : Finset (Σ _ : Fin maskCount, ℕ))) :
    alignedSampledGroupCachedRank masks labels codes hcodes group =
      alignedSampledGroupRanks masks labels group := by
  subst codes
  apply Fin.ext
  exact congrArg (fun x : Option ℕ => x.getD 0)
    (alignedSampledGroupLookup_correct masks labels group)

/-- Assemble a route from just its sampled pairs, using a previously
materialized group code vector shared across rows. -/
def alignedSampledGroupCachedRoute {maskCount : ℕ}
    (masks : Finset (Fin maskCount)) (labels : Fin maskCount → Finset ℕ)
    (codes : Vector ℕ ((masks.sigma labels).card))
    (hcodes : codes = alignedSampledGroupCodeVector masks labels)
    (routeMasks : Finset (Fin maskCount)) (routeLabels : Fin maskCount → Finset ℕ) :
    Finset (Fin ((masks.sigma labels).card)) :=
  let route := (masks ∩ routeMasks).sigma (fun m => labels m ∩ routeLabels m)
  let includeRoute : route ↪ (masks.sigma labels : Finset (Σ _ : Fin maskCount, ℕ)) :=
    { toFun := fun group => ⟨group.val, by
        obtain ⟨hm, hl⟩ := Finset.mem_sigma.mp group.property
        exact Finset.mem_sigma.mpr ⟨(Finset.mem_inter.mp hm).1, (Finset.mem_inter.mp hl).1⟩⟩
      inj' := fun _ _ h => Subtype.ext (congrArg (fun x : ↥(masks.sigma labels) => x.val) h) }
  let rank : ↥(masks.sigma labels) ↪ Fin ((masks.sigma labels).card) :=
    { toFun := alignedSampledGroupCachedRank masks labels codes hcodes
      inj' := by
        intro a b h
        apply (alignedSampledGroupRanks masks labels).injective
        simpa only [alignedSampledGroupCachedRank_eq] using h }
  route.attach.map (includeRoute.trans rank)

theorem alignedSampledGroupCachedRoute_eq {maskCount : ℕ}
    (masks : Finset (Fin maskCount)) (labels : Fin maskCount → Finset ℕ)
    (codes : Vector ℕ ((masks.sigma labels).card))
    (hcodes : codes = alignedSampledGroupCodeVector masks labels)
    (routeMasks : Finset (Fin maskCount)) (routeLabels : Fin maskCount → Finset ℕ) :
    alignedSampledGroupCachedRoute masks labels codes hcodes routeMasks routeLabels =
      alignedSampledGroupRoute masks labels routeMasks routeLabels := by
  unfold alignedSampledGroupCachedRoute alignedSampledGroupRoute
  dsimp only
  congr 1
  ext group
  exact congrArg Fin.val (alignedSampledGroupCachedRank_eq masks labels codes hcodes _)

/-- Enumerate only row-group incidences in the supplied routes. -/
def ownerRouteIncidences {groups rows : ℕ} (route : Fin rows → Finset (Fin groups)) :
    List (Fin rows × Fin groups) :=
  (List.finRange rows).flatMap (fun u => (route u).sort.map (fun g => (u,g)))

theorem ownerRouteIncidences_mem {groups rows : ℕ} (route : Fin rows → Finset (Fin groups))
    (u : Fin rows) (g : Fin groups) : (u,g) ∈ ownerRouteIncidences route ↔ g ∈ route u := by
  simp [ownerRouteIncidences]

theorem ownerRouteIncidences_nodup {groups rows : ℕ} (route : Fin rows → Finset (Fin groups)) :
    (ownerRouteIncidences route).Nodup := by
  rw [ownerRouteIncidences, List.nodup_flatMap]
  refine ⟨fun u _ => List.Nodup.map (fun a b h => congrArg Prod.snd h) (Finset.sort_nodup _ _), ?_⟩
  apply (List.nodup_finRange _).pairwise_of_forall_ne
  intro u _ v _ huv
  change List.Disjoint _ _
  rw [List.disjoint_left]
  intro p hp hq
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp hp
  obtain ⟨k,_,he⟩ := List.mem_map.mp hq
  exact huv (congrArg Prod.fst he).symm

theorem ownerRouteIncidences_length {groups rows : ℕ} (route : Fin rows → Finset (Fin groups)) :
    (ownerRouteIncidences route).length = ∑ u, (route u).card := by
  simp only [ownerRouteIncidences, List.length_flatMap, List.length_map, Finset.length_sort]
  rw [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]

/-- Bucket the sparse incidence list by owner group. Offsets are written
at the same time as entries are appended. -/
def ownerRouteBuckets {groups rows : ℕ} (route : Fin rows → Finset (Fin groups)) :
    SelectorCoefficientBuckets (ownerRouteIncidences route).length groups :=
  let incidences := (ownerRouteIncidences route).toArray
  SelectorCoefficientBuckets.build (fun i => (incidences[i.val]'(by simp only [incidences, List.size_toArray]; exact i.isLt)).2)

theorem ownerRouteBuckets_sum_sizes {groups rows : ℕ} (route : Fin rows → Finset (Fin groups)) :
    (∑ g : Fin groups, (ownerRouteBuckets route).buckets[g.val].size) =
      ∑ u, (route u).card := by
  rw [ownerRouteBuckets, SelectorCoefficientBuckets.sum_sizes, ownerRouteIncidences_length]

private theorem SelectorCoefficientBuckets.entries_fold {rows groups : ℕ}
    (tag : Fin rows → Fin groups) (entries : List (Fin rows))
    (start : SelectorCoefficientBuckets rows groups) (g : Fin groups) :
    ((entries.foldl (push tag) start).buckets[g.val]).toList =
      start.buckets[g.val].toList ++ entries.filter (fun row => decide (tag row = g)) := by
  induction entries generalizing start with
  | nil => simp
  | cons row rest ih =>
    rw [List.foldl_cons, ih]
    by_cases hg : tag row = g
    · have hv : (tag row).val = g.val := congrArg Fin.val hg
      simp [push, modifyCoefficientBucket_eq_set, Vector.getElem_set, hv, hg, List.append_assoc]
    · have hv : (tag row).val ≠ g.val := fun he => hg (Fin.ext he)
      simp [push, modifyCoefficientBucket_eq_set, Vector.getElem_set, hv, hg]

theorem SelectorCoefficientBuckets.entries {rows groups : ℕ}
    (tag : Fin rows → Fin groups) (g : Fin groups) :
    ((build tag).buckets[g.val]).toList =
      (List.finRange rows).filter (fun row => decide (tag row = g)) := by
  rw [build, entries_fold]
  simp [empty]

/-- Each group bucket contains exactly the incidence indices whose row
routes to that group. No row-group pair is duplicated. -/
theorem ownerRouteBuckets_mem {groups rows : ℕ} (route : Fin rows → Finset (Fin groups))
    (i : Fin (ownerRouteIncidences route).length) (g : Fin groups) :
    i ∈ ((ownerRouteBuckets route).buckets[g.val]).toList ↔
      ((ownerRouteIncidences route).get i).2 = g := by
  rw [ownerRouteBuckets, SelectorCoefficientBuckets.entries]
  simp

private def ownerIncidenceCode {groups rows : ℕ} (p : Fin rows × Fin groups) : ℕ :=
  p.1.val * groups + p.2.val

private theorem ownerRouteIncidences_sorted {groups rows : ℕ}
    (route : Fin rows → Finset (Fin groups)) :
    (ownerRouteIncidences route).Pairwise (fun a b => ownerIncidenceCode a < ownerIncidenceCode b) := by
  rw [ownerRouteIncidences, List.pairwise_flatMap]
  constructor
  · intro u _
    rw [List.pairwise_map]
    exact ((route u).sortedLT_sort).pairwise.imp fun h =>
      Nat.add_lt_add_left h (u.val * groups)
  · apply (List.pairwise_lt_finRange rows).imp
    intro u v huv p hp q hq
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hq
    change u.val * groups + g.val < v.val * groups + k.val
    calc
      _ < (u.val+1) * groups := by rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left g.isLt _
      _ ≤ v.val * groups := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt huv)
      _ ≤ _ := Nat.le_add_right _ _

/-- Cache the codes in the same order as the flat incidence offsets. -/
def ownerRouteCodeVector {groups rows : ℕ} (route : Fin rows → Finset (Fin groups)) :
    Vector ℕ (ownerRouteIncidences route).length :=
  ⟨((ownerRouteIncidences route).map ownerIncidenceCode).toArray, by simp⟩

/-- A routed pair's incidence ID is found by binary search in the cached
row-major code vector. -/
theorem ownerRouteLookup_correct {groups rows : ℕ} (route : Fin rows → Finset (Fin groups))
    (i : Fin (ownerRouteIncidences route).length) :
    sortedCodeLookup (ownerRouteCodeVector route)
      (ownerIncidenceCode ((ownerRouteIncidences route).get i)) 0
      (ownerRouteIncidences route).length (by omega) = some i.val := by
  have hget (j : Fin (ownerRouteIncidences route).length) :
      (ownerRouteCodeVector route).get j = ownerIncidenceCode ((ownerRouteIncidences route).get j) := by
    change ((ownerRouteIncidences route).map ownerIncidenceCode).toArray[j.val]'(by simpa using j.isLt) = _
    simp
  rw [← hget]
  apply sortedCodeLookup_correct
  · intro a b hab
    rw [hget,hget]
    exact List.pairwise_iff_get.mp (ownerRouteIncidences_sorted route) a b hab
  · omega
  · simpa using i.isLt

/-- Decode a group-local row directly from the bucket, using the stored
global incidence ID. -/
def ownerRouteBucketRow {groups rows : ℕ} (route : Fin rows → Finset (Fin groups))
    (incidences : Vector (Fin rows × Fin groups) (ownerRouteIncidences route).length)
    (buckets : SelectorCoefficientBuckets (ownerRouteIncidences route).length groups)
    (g : Fin groups) (i : Fin buckets.buckets[g.val].size) : Fin rows :=
  incidences[buckets.buckets[g.val][i.val].val].1

/-- An incidence's recorded offset reads its original row in its group. -/
theorem ownerRouteBucketRow_lookup {groups rows : ℕ} (route : Fin rows → Finset (Fin groups))
    (i : Fin (ownerRouteIncidences route).length) :
    let buckets := ownerRouteBuckets route
    let incidences : Vector _ (ownerRouteIncidences route).length :=
      ⟨(ownerRouteIncidences route).toArray, by simp⟩
    let g := (incidences.get i).2
    let offset := buckets.offsets[i.val]
    buckets.buckets[g.val][offset]? = some i := by
  dsimp only
  exact SelectorCoefficientBuckets.lookup_build _ i

/-- The bucket positions and their global entry IDs are inverse via the
offset array written during construction. -/
def SelectorCoefficientBuckets.indexedEquiv {rows groups : ℕ}
    (tag : Fin rows → Fin groups) (s : SelectorCoefficientBuckets rows groups)
    (hs : s = build tag) (g : Fin groups) :
    Fin (s.buckets[g.val].size) ≃ {i // tag i = g} := by
  let bucket := s.buckets[g.val]
  have hmem (i : Fin bucket.size) : tag bucket[i.val] = g := by
    have hs' : bucket[i.val] ∈ bucket.toList := by
      exact List.get_mem bucket.toList ⟨i.val, by rw [Array.length_toList]; exact i.isLt⟩
    have hlist : bucket.toList = (List.finRange rows).filter (fun row => decide (tag row = g)) := by
      dsimp only [bucket]
      rw [hs, entries]
    rw [hlist] at hs'
    exact of_decide_eq_true (List.mem_filter.mp hs').2
  have hread (i : {i // tag i = g}) : bucket[s.offsets[i.val.val]]? = some i.val := by
    have h := lookup_build tag i.val
    simpa only [lookup, i.property, hs, bucket] using h
  have hnd : bucket.toList.Nodup := by
    dsimp only [bucket]
    rw [hs, entries]
    exact (List.nodup_finRange _).filter _
  refine {
    toFun := fun i => ⟨bucket[i.val], hmem i⟩
    invFun := fun i => ⟨s.offsets[i.val.val], (Array.getElem?_eq_some_iff.mp (hread i)).1⟩
    left_inv := ?_
    right_inv := ?_ }
  · intro i
    apply Fin.ext
    let j : Fin bucket.toList.length :=
      ⟨s.offsets[bucket[i.val].val], by
        rw [Array.length_toList]
        exact (Array.getElem?_eq_some_iff.mp (hread ⟨bucket[i.val], hmem i⟩)).1⟩
    let k : Fin bucket.toList.length := ⟨i.val, by rw [Array.length_toList]; exact i.isLt⟩
    have he := hnd.injective_get (a₁ := j) (a₂ := k)
      ((Array.getElem?_eq_some_iff.mp (hread ⟨bucket[i.val], hmem i⟩)).2)
    exact congrArg Fin.val he
  · intro i
    exact Subtype.ext (Array.getElem?_eq_some_iff.mp (hread i)).2

/-- The cached incidence payload stores the original row and group at
each binary-search position. -/
def ownerRouteIncidenceVector {groups rows : ℕ} (route : Fin rows → Finset (Fin groups)) :
    Vector (Fin rows × Fin groups) (ownerRouteIncidences route).length :=
  ⟨(ownerRouteIncidences route).toArray, by simp⟩

/-- Translate a group-tagged incidence ID to a row and back using the
cached incidence payload and binary-search codes. -/
def ownerRouteIncidenceEquiv {groups rows : ℕ} (route : Fin rows → Finset (Fin groups))
    (entries : Vector (Fin rows × Fin groups) (ownerRouteIncidences route).length)
    (codes : Vector ℕ (ownerRouteIncidences route).length)
    (he : entries = ownerRouteIncidenceVector route) (hc : codes = ownerRouteCodeVector route)
    (g : Fin groups) :
    {i : Fin (ownerRouteIncidences route).length // (entries.get i).2 = g} ≃
      {u : Fin rows // g ∈ route u} := by
  have hget (i : Fin (ownerRouteIncidences route).length) :
      entries.get i = (ownerRouteIncidences route).get i := by
    rw [he]
    rfl
  let find := fun u : Fin rows =>
    sortedCodeLookup codes (ownerIncidenceCode (u,g)) 0 (ownerRouteIncidences route).length (by omega)
  have hfind (u : {u // g ∈ route u}) :
      ∃ i : Fin (ownerRouteIncidences route).length,
        find u.val = some i.val ∧ entries.get i = (u.val,g) := by
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp ((ownerRouteIncidences_mem route u.val g).mpr u.property)
    refine ⟨i,?_,(hget i).trans hi⟩
    dsimp only [find]
    rw [hc, ← hi]
    exact ownerRouteLookup_correct route i
  let index (u : {u // g ∈ route u}) : Fin (ownerRouteIncidences route).length :=
    ⟨(find u.val).getD 0, by obtain ⟨i,hi,_⟩ := hfind u; rw [hi]; exact i.isLt⟩
  have hindex (u : {u // g ∈ route u}) : entries.get (index u) = (u.val,g) := by
    obtain ⟨i,hi,hp⟩ := hfind u
    have h : index u = i := Fin.ext (by change (find u.val).getD 0 = i.val; rw [hi]; rfl)
    rw [h,hp]
  refine {
    toFun := fun i => ⟨(entries.get i.val).1, by
      have hm := List.get_mem (ownerRouteIncidences route) i.val
      rw [← hget i.val] at hm
      let p := entries.get i.val
      have hpm : (p.1,p.2) ∈ ownerRouteIncidences route := hm
      have hp := (ownerRouteIncidences_mem route p.1 p.2).mp hpm
      have hg : p.2 = g := i.property
      exact Eq.mp (congrArg (fun x => x ∈ route p.1) hg) hp⟩
    invFun := fun u => ⟨index u, congrArg Prod.snd (hindex u)⟩
    left_inv := ?_
    right_inv := ?_ }
  · intro i
    apply Subtype.ext
    apply (ownerRouteIncidences_nodup route).injective_get
    rw [← hget, ← hget, hindex]
    exact Prod.ext rfl i.property.symm
  · intro u
    exact Subtype.ext (congrArg Prod.fst (hindex u))

/-- Materialize the sparse route and its inverse indices before evaluating
the group-local selector products. -/
def ownerCoefficientBatchesIndexed {groups rows coeffs jobs : ℕ}
    (bases : Fin groups → ℕ) (route : Fin rows → Finset (Fin groups))
    (tag : Fin rows → Fin coeffs)
    (run : ∀ g m, Matrix (Fin m) (Fin (bases g)) ℤ →
      Matrix (Fin (bases g)) (Fin jobs) ℤ → Matrix (Fin m) (Fin jobs) ℤ)
    (select : Fin rows → ∀ g, Fin (bases g) → Bool)
    (columns : ∀ g, Fin coeffs → Matrix (Fin (bases g)) (Fin jobs) ℤ) :
    Matrix (Fin rows) (Fin jobs) ℤ :=
  let entries := ownerRouteIncidenceVector route
  let codes := ownerRouteCodeVector route
  let groupOf := fun i => (entries.get i).2
  let buckets := SelectorCoefficientBuckets.build groupOf
  ownerCoefficientBatches bases (fun g => buckets.buckets[g.val].size) route
    (fun g => (SelectorCoefficientBuckets.indexedEquiv groupOf buckets rfl g).trans
      (ownerRouteIncidenceEquiv route entries codes rfl rfl g))
    tag run select columns

open Classical in
/-- The indexed implementation returns the same selected owner sums as
the specification parameterized by group-local row equivalences. -/
theorem ownerCoefficientBatchesIndexed_correct {B : Type} [Fintype B] {groups rows coeffs jobs : ℕ}
    (bases : Fin groups → ℕ) (route : Fin rows → Finset (Fin groups))
    (tag : Fin rows → Fin coeffs)
    (run : ∀ g m, Matrix (Fin m) (Fin (bases g)) ℤ →
      Matrix (Fin (bases g)) (Fin jobs) ℤ → Matrix (Fin m) (Fin jobs) ℤ)
    (hrun : ∀ g m (D : Matrix (Fin m) (Fin (bases g)) ℤ)
      (E : Matrix (Fin (bases g)) (Fin jobs) ℤ), run g m D E = D*E)
    (select : Fin rows → ∀ g, Fin (bases g) → Bool)
    (columns : ∀ g, Fin coeffs → Matrix (Fin (bases g)) (Fin jobs) ℤ)
    (copied : Fin groups → B → Prop) (key : ∀ g, B → Fin (bases g))
    (value : B → Fin coeffs → Fin jobs → ℤ)
    (hcolumn : ∀ g c b j, columns g c b j =
      alignedCompressedOwnerValue copied key (fun x => value x c j) g b)
    (incident : Fin rows → B → Prop) (owner : Fin rows → B → Fin groups)
    (hcopy : ∀ u b, incident u b → copied (owner u b) b)
    (hselect : ∀ u g b, copied g b →
      (select u g (key g b) = true ↔ incident u b ∧ owner u b = g))
    (hroute : ∀ u g b, select u g b = true → g ∈ route u)
    (u : Fin rows) (j : Fin jobs) :
    ownerCoefficientBatchesIndexed bases route tag run select columns u j =
      ∑ b, if incident u b then value b (tag u) j else 0 :=
  ownerCoefficientBatches_correct bases _ route _ tag run hrun select columns copied key
    value hcolumn incident owner hcopy hselect hroute u j

open Classical in
/-- The indexed evaluator reads a compatible-anchor sum using its own
materialized group-local positions. -/
theorem ownerCoefficientBatchesIndexed_anchor_read {B : Type} [Fintype B] {groups rows coeffs jobs : ℕ}
    (K : Fin rows → Type) [∀ u, Fintype (K u)] (base : ∀ u, K u ↪ B)
    (bases : Fin groups → ℕ) (route : Fin rows → Finset (Fin groups))
    (tag : Fin rows → Fin coeffs)
    (run : ∀ g m, Matrix (Fin m) (Fin (bases g)) ℤ →
      Matrix (Fin (bases g)) (Fin jobs) ℤ → Matrix (Fin m) (Fin jobs) ℤ)
    (hrun : ∀ g m (D : Matrix (Fin m) (Fin (bases g)) ℤ)
      (E : Matrix (Fin (bases g)) (Fin jobs) ℤ), run g m D E = D*E)
    (select : Fin rows → ∀ g, Fin (bases g) → Bool)
    (columns : ∀ g, Fin coeffs → Matrix (Fin (bases g)) (Fin jobs) ℤ)
    (copied : Fin groups → B → Prop) (key : ∀ g, B → Fin (bases g))
    (value : B → Fin coeffs → Fin jobs → ℤ)
    (hcolumn : ∀ g c b j, columns g c b j =
      alignedCompressedOwnerValue copied key (fun x => value x c j) g b)
    (owner : Fin rows → B → Fin groups)
    (hcopy : ∀ u b, b ∈ Set.range (base u) → copied (owner u b) b)
    (hselect : ∀ u g b, copied g b →
      (select u g (key g b) = true ↔ b ∈ Set.range (base u) ∧ owner u b = g))
    (hroute : ∀ u g b, select u g b = true → g ∈ route u)
    (u : Fin rows) (j : Fin jobs) :
    ownerCoefficientBatchesIndexed bases route tag run select columns u j =
      ∑ anchor : K u, value (base u anchor) (tag u) j :=
  ownerCoefficientBatches_anchor_read K base bases _ route _ tag run hrun select columns
    copied key value hcolumn owner hcopy hselect hroute u j

open Classical in
/-- Each job and coefficient builds a shared table for a common cutoff,
private count and baseline. Owner selection on its ranked bases reads
the factorial-scaled high descendant sum for each routed query. -/
theorem ownerRedistributionBatch_correct {I G : Type} [Fintype I] [LinearOrder I]
    {groups rows coeffs jobs : ℕ}
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (query : Fin rows → I → Option (Bool × Bool)) (H baseline a t : ℕ) (hat : a ≤ t)
    (hH : ∀ u, Fintype.card (alignedBasePrivateSites (query u)) = H)
    (hBaseline : ∀ u, (ordinaryLeafSites (query u)).card = baseline)
    (hc : ∀ u (anchor : AlignedHighBoxKey (alignedBasePrivateSites (query u)) a),
      AlignedBaseWithinCaps sites cap
        ((alignedDescendantEquiv (query u)).symm ((alignedTargetOrderEquiv a).symm anchor).val).val)
    (bases : Fin groups → ℕ) (route : Fin rows → Finset (Fin groups))
    (tag : Fin rows → Fin coeffs)
    (run : ∀ g m, Matrix (Fin m) (Fin (bases g)) ℤ →
      Matrix (Fin (bases g)) (Fin jobs) ℤ → Matrix (Fin m) (Fin jobs) ℤ)
    (hrun : ∀ g m (D : Matrix (Fin m) (Fin (bases g)) ℤ)
      (E : Matrix (Fin (bases g)) (Fin jobs) ℤ), run g m D E = D*E)
    (select : Fin rows → ∀ g, Fin (bases g) → Bool)
    (copies : Fin groups → List {base // AlignedBaseWithinCaps sites cap base})
    (hn : ∀ g, (copies g).Nodup) (key : ∀ g, {base // AlignedBaseWithinCaps sites cap base} → Fin (bases g))
    (raw : Fin coeffs → Fin jobs → (I → Option (Bool × Bool)) → ℤ)
    (owner : Fin rows → {base // AlignedBaseWithinCaps sites cap base} → Fin groups)
    (hcopy : ∀ u b, b ∈ Set.range (alignedAnchorCappedBase sites cap (query u) a (hc u)) →
      b ∈ copies (owner u b))
    (hselect : ∀ u g b, b ∈ copies g → (select u g (key g b) = true ↔
      b ∈ Set.range (alignedAnchorCappedBase sites cap (query u) a (hc u)) ∧ owner u b = g))
    (hroute : ∀ u g b, select u g b = true → g ∈ route u)
    (u : Fin rows) (j : Fin jobs) :
    let rank := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let tables := fun c j => alignedCappedZetaTable sites cap
      (alignedSharedRedistributionSeed H baseline a t (raw c j))
    let columns := compressedCoefficientMatrices bases copies key
      (fun x c j => (tables c j).get (rank x))
    ownerCoefficientBatchesIndexed bases route tag run select columns u j =
      (H.factorial : ℤ) *
        ∑ descendant ∈ Finset.univ.filter
          (fun v : alignedBasePrivateSites (query u) → Option (Bool × Bool) =>
            t ≤ (ordinaryLeafSites v).card),
          raw (tag u) j ((alignedDescendantEquiv (query u)).symm descendant).val := by
  dsimp only
  rw [ownerCoefficientBatchesIndexed_anchor_read
    (fun u => AlignedHighBoxKey (alignedBasePrivateSites (query u)) a)
    (fun u => alignedAnchorCappedBase sites cap (query u) a (hc u))
    bases route tag run hrun select _ (fun g b => b ∈ copies g) key _
    (compressedCoefficientMatrices_correct bases copies hn key _) owner hcopy hselect hroute]
  rw [← hH u, ← hBaseline u]
  exact alignedSharedRedistribution_keySum sites cap (query u) a t hat (raw (tag u) j) (hc u)

open Classical in
/-- Build the copy lists, representatives, and coefficient columns from
the owner profiles before performing the routed redistribution read. -/
theorem enumeratedOwnerRedistributionBatch_correct {I G : Type} [Fintype I] [LinearOrder I]
    {groups rows coeffs jobs : ℕ}
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (query : Fin rows → I → Option (Bool × Bool)) (H baseline a t : ℕ) (hat : a ≤ t)
    (hH : ∀ u, Fintype.card (alignedBasePrivateSites (query u)) = H)
    (hBaseline : ∀ u, (ordinaryLeafSites (query u)).card = baseline)
    (hc : ∀ u (anchor : AlignedHighBoxKey (alignedBasePrivateSites (query u)) a),
      AlignedBaseWithinCaps sites cap
        ((alignedDescendantEquiv (query u)).symm ((alignedTargetOrderEquiv a).symm anchor).val).val)
    (bases : Fin groups → ℕ) (route : Fin rows → Finset (Fin groups))
    (tag : Fin rows → Fin coeffs)
    (run : ∀ g m, Matrix (Fin m) (Fin (bases g)) ℤ →
      Matrix (Fin (bases g)) (Fin jobs) ℤ → Matrix (Fin m) (Fin jobs) ℤ)
    (hrun : ∀ g m (D : Matrix (Fin m) (Fin (bases g)) ℤ)
      (E : Matrix (Fin (bases g)) (Fin jobs) ℤ), run g m D E = D*E)
    (admit : Finset I → Prop) [DecidablePred admit]
    (ha : ∀ w, admit (alignedBasePrivateSites w) → AlignedBaseWithinCaps sites cap w)
    (groupWord : Fin groups → I → Option (Bool × Bool)) (l d changes : ℕ)
    (key : ∀ g, {base // AlignedBaseWithinCaps sites cap base} → Fin (bases g))
    (raw : Fin coeffs → Fin jobs → (I → Option (Bool × Bool)) → ℤ)
    (owner : Fin rows → {base // AlignedBaseWithinCaps sites cap base} → Fin groups)
    (test : Fin rows → Fin groups → {base // AlignedBaseWithinCaps sites cap base} → Bool)
    (hcopy : ∀ u b, b ∈ Set.range (alignedAnchorCappedBase sites cap (query u) a (hc u)) →
      AlignedOwnerCopyProfile admit (groupWord (owner u b)) b.val l d changes)
    (hownerRoute : ∀ u b, b ∈ Set.range (alignedAnchorCappedBase sites cap (query u) a (hc u)) →
      owner u b ∈ route u)
    (htest : ∀ u g b, AlignedOwnerCopyProfile admit (groupWord g) b.val l d changes →
      (test u g b = true ↔
        b ∈ Set.range (alignedAnchorCappedBase sites cap (query u) a (hc u)) ∧ owner u b = g))
    (hfiber : ∀ u g b c, AlignedOwnerCopyProfile admit (groupWord g) b.val l d changes →
      AlignedOwnerCopyProfile admit (groupWord g) c.val l d changes →
      key g b = key g c → test u g b = test u g c)
    (u : Fin rows) (j : Fin jobs) :
    let rank := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let copies := fun g => alignedOwnerCopyList sites cap admit (groupWord g) l d changes ha rank
    let representatives := fun g => compressedRepresentativeTable (key g) (copies g)
    let select := fun u => compressedOwnerSelector (fun g k => (representatives g)[k.val]) (test u)
    let tables := fun c j => alignedCappedZetaTable sites cap
      (alignedSharedRedistributionSeed H baseline a t (raw c j))
    let columns := compressedCoefficientMatrices bases copies key
      (fun x c j => (tables c j).get (rank x))
    ownerCoefficientBatchesIndexed bases route tag run select columns u j =
      (H.factorial : ℤ) *
        ∑ descendant ∈ Finset.univ.filter
          (fun v : alignedBasePrivateSites (query u) → Option (Bool × Bool) =>
            t ≤ (ordinaryLeafSites v).card),
          raw (tag u) j ((alignedDescendantEquiv (query u)).symm descendant).val := by
  dsimp only
  let rank := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
  let copies := fun g => alignedOwnerCopyList sites cap admit (groupWord g) l d changes ha rank
  have hspec g b : b ∈ copies g ↔ AlignedOwnerCopyProfile admit (groupWord g) b.val l d changes :=
    alignedOwnerCopyList_spec sites cap admit (groupWord g) l d changes ha rank b
  have hcopies u b (hb : b ∈ Set.range (alignedAnchorCappedBase sites cap (query u) a (hc u))) :
      b ∈ copies (owner u b) := (hspec _ _).mpr (hcopy u b hb)
  have hcontract u := compressedRepresentative_selector_contract bases copies key (test u)
    (fun b => b ∈ Set.range (alignedAnchorCappedBase sites cap (query u) a (hc u)))
    (owner u) (route u) (hcopies u) (hownerRoute u)
    (fun g b hb => htest u g b ((hspec g b).mp hb))
    (fun g b c hb hc he => hfiber u g b c ((hspec g b).mp hb) ((hspec g c).mp hc) he)
  exact ownerRedistributionBatch_correct sites cap query H baseline a t hat hH hBaseline hc
    bases route tag run hrun _ copies
    (fun g => alignedOwnerCopyList_nodup sites cap admit (groupWord g) l d changes ha rank)
    key raw owner hcopies (fun u => (hcontract u).1) (fun u => (hcontract u).2) u j

/-- Count the midpoint reads made by the binary-search control flow. -/
def sortedCodeLookupProbes {n : ℕ} (codes : Vector ℕ n) (target lo span : ℕ)
    (h : lo + span ≤ n) : ℕ :=
  if hz : span = 0 then 0
  else
    let half := span / 2
    let mid := lo + half
    have hm : mid < n := by dsimp [mid, half]; omega
    let value := codes[mid]
    if value < target then
      sortedCodeLookupProbes codes target (mid+1) (span-half-1) (by dsimp [mid, half]; omega) + 1
    else if target < value then
      sortedCodeLookupProbes codes target lo half (by dsimp [half]; omega) + 1
    else 1
termination_by span
decreasing_by all_goals omega

theorem sortedCodeLookupProbes_le_of_lt_pow {n : ℕ} (codes : Vector ℕ n)
    (target lo span fuel : ℕ) (h : lo + span ≤ n) (hs : span < 2^fuel) :
    sortedCodeLookupProbes codes target lo span h ≤ fuel := by
  induction fuel generalizing lo span with
  | zero =>
    have hz : span = 0 := by simpa using hs
    subst span
    rw [sortedCodeLookupProbes]
    simp
  | succ fuel ih =>
    rw [sortedCodeLookupProbes]
    split
    · omega
    · dsimp only
      have hh : span / 2 < 2^fuel := by
        rw [pow_succ] at hs
        omega
      split
      · have hsmall : span - span / 2 - 1 < 2^fuel := by omega
        exact Nat.add_le_add_right (ih _ _ _ hsmall) 1
      · split
        · exact Nat.add_le_add_right (ih _ _ _ hh) 1
        · omega

/-- Each search makes at most one midpoint read per binary digit of the
initial interval length, including a possible final successful probe. -/
theorem sortedCodeLookupProbes_log_le {n : ℕ} (codes : Vector ℕ n)
    (target lo span : ℕ) (h : lo + span ≤ n) :
    sortedCodeLookupProbes codes target lo span h ≤ (Nat.log 2 span).succ :=
  sortedCodeLookupProbes_le_of_lt_pow codes target lo span _ h
    (Nat.lt_pow_succ_log_self (by decide) span)

/-- Scalar multiplication work for the same group-local and
coefficient-local row lists that the sparse evaluator constructs. -/
noncomputable def ownerIndexedScalarWork {groups rows coeffs : ℕ}
    (i k j r jobs : ℕ) (bases : Fin groups → ℕ)
    (route : Fin rows → Finset (Fin groups)) (tag : Fin rows → Fin coeffs)
    (a b : ℝ) : ℕ :=
  let entries := ownerRouteIncidenceVector route
  let buckets := ownerRouteBuckets route
  ∑ g : Fin groups,
    let localTag := fun u => tag (ownerRouteBucketRow route entries buckets g u)
    let localBuckets := (SelectorCoefficientBuckets.build localTag).buckets
    ∑ c : Fin coeffs, tiledSelectorScalarWork i k j r (Nat.log k (bases g)).succ
      localBuckets[c.val].size jobs ⌊(bases g : ℝ)^a⌋₊ ⌊(bases g : ℝ)^b⌋₊

/-- Startup is paid per coefficient and group. The row-dependent term is
paid once per routed incidence, including when a row has several owners. -/
theorem ownerIndexedScalarWork_le {groups rows coeffs : ℕ}
    (i k j r jobs maxBases : ℕ) (bases : Fin groups → ℕ)
    (route : Fin rows → Finset (Fin groups)) (tag : Fin rows → Fin coeffs)
    (a b W : ℝ) (hk : 1 < k)
    (hik : i*k ≤ r) (hkj : k*j ≤ r) (hij : i*j ≤ r) (hr : 0 < r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hW : 0 ≤ W) (hread : 0 ≤ W-b-a)
    (hrank : (r : ℝ) ≤ (k : ℝ)^W)
    (hbase : ∀ g, 0 < bases g) (hmax : ∀ g, bases g ≤ maxBases)
    (hjobs : ∀ g, (bases g : ℝ)^b ≤ jobs) :
    let C : ℝ := ((2*(i*k+k*j+r)+1)*(Nat.log k maxBases).succ+2 : ℕ) * (k : ℝ)^W
    (ownerIndexedScalarWork i k j r jobs bases route tag a b : ℝ) ≤
      8*C*(jobs : ℝ)*((groups : ℝ)*(coeffs : ℝ)*(maxBases : ℝ)^(W-b) +
        (∑ u, ((route u).card : ℝ)) * (maxBases : ℝ)^(W-b-a)) := by
  dsimp only [ownerIndexedScalarWork]
  let C : ℝ := ((2*(i*k+k*j+r)+1)*(Nat.log k maxBases).succ+2 : ℕ) * (k : ℝ)^W
  let buckets := ownerRouteBuckets route
  let entries := ownerRouteIncidenceVector route
  let nrows (g : Fin groups) := buckets.buckets[g.val].size
  let Cg (g : Fin groups) : ℝ :=
    ((2*(i*k+k*j+r)+1)*(Nat.log k (bases g)).succ+2 : ℕ) * (k : ℝ)^W
  push_cast
  calc
    _ ≤ ∑ g : Fin groups, 8*C*(jobs : ℝ)*
        ((coeffs : ℝ)*(maxBases : ℝ)^(W-b)+(nrows g : ℝ)*(maxBases : ℝ)^(W-b-a)) := by
      apply Finset.sum_le_sum
      intro g _
      have hg := coefficientSelectorScalarWork_log_le i k j r (nrows g) coeffs (bases g) jobs
        (fun u => tag (ownerRouteBucketRow route entries buckets g u)) a b W hk (hbase g)
        hik hkj hij hr ha hb hW hrank (hjobs g)
      refine hg.trans ?_
      have hC : Cg g ≤ C := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast Nat.add_le_add_right
          (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.log_mono_right (hmax g)))) 2
      have hmaxR : (bases g : ℝ) ≤ (maxBases : ℝ) := by exact_mod_cast hmax g
      have hstartup := Real.rpow_le_rpow (show 0 ≤ (bases g : ℝ) by positivity)
        hmaxR (show 0 ≤ W-b by linarith)
      have hrow := Real.rpow_le_rpow (show 0 ≤ (bases g : ℝ) by positivity) hmaxR hread
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC (by positivity)) (by positivity)
      · exact add_le_add (mul_le_mul_of_nonneg_left hstartup (by positivity))
          (mul_le_mul_of_nonneg_left hrow (by positivity))
      · positivity
      · positivity
    _ = _ := by
      have hsum : (∑ g, (nrows g : ℝ)) = ∑ u, ((route u).card : ℝ) := by
        exact_mod_cast ownerRouteBuckets_sum_sizes route
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, hsum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [C]
      push_cast
      ring

end APSPResearch

end

/-! ### merged from `SelectorSubsetEnumeration` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

def SelectorSubsetValid (n k : ℕ) (a : ℕ → ℕ) : Prop :=
  (∀ i < k, a i < n) ∧ ∀ i j, i < j → j < k → a i < a j

def SelectorSubsetLexLT (k : ℕ) (a b : ℕ → ℕ) : Prop :=
  ∃ j < k, a j < b j ∧ ∀ i < j, a i = b i

def selectorSubsetNext (a : ℕ → ℕ) (n k : ℕ) : ℕ → ℕ :=
  fun j =>
    let i := selectorSubsetPivot a n k k - 1
    if j < i then a j else a i + 1 + (j - i)

theorem SelectorSubsetValid.gap {n k a} (h : SelectorSubsetValid n k a)
    {i j : ℕ} (hij : i ≤ j) (hj : j < k) : a i + (j - i) ≤ a j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i
    simp
  | succ j ih =>
    by_cases hi : i ≤ j
    · have hprev := ih hi (by omega)
      have hinc := h.2 j (j + 1) (by omega) hj
      omega
    · have : i = j + 1 := by omega
      subst i
      simp

theorem SelectorSubsetValid.cap {n k a} (h : SelectorSubsetValid n k a)
    (hkn : k ≤ n) {j : ℕ} (hj : j < k) : a j ≤ n - k + j := by
  have hlast := h.1 (k - 1) (by omega)
  have hgap := h.gap (i := j) (j := k - 1) (by omega) (by omega)
  omega

theorem SelectorSubsetValid.floor {n k a} (h : SelectorSubsetValid n k a)
    {j : ℕ} (hj : j < k) : j ≤ a j := by
  have hg := h.gap (i := 0) (j := j) (by omega) hj
  omega

theorem selectorSubsetPivot_eq_zero_iff {n k a} (h : SelectorSubsetValid n k a)
    (hkn : k ≤ n) : selectorSubsetPivot a n k k = 0 ↔
      ∀ j < k, a j = n - k + j := by
  obtain ⟨hp, hlast, hsmall⟩ := selectorSubsetPivot_spec a n k k
  constructor
  · intro hz j hj
    have hc := h.cap hkn hj
    by_contra hne
    have hlt : a j < n - k + j := by omega
    have := hlast j hj hlt
    omega
  · intro hmax
    by_contra hne
    have hpos : 0 < selectorSubsetPivot a n k k := by omega
    have he := hmax (selectorSubsetPivot a n k k - 1) (by omega)
    have := hsmall hpos
    omega

theorem selectorSubsetNext_valid {n k a} (h : SelectorSubsetValid n k a)
    (hkn : k ≤ n) (hp : 0 < selectorSubsetPivot a n k k) :
    SelectorSubsetValid n k (selectorSubsetNext a n k) := by
  obtain ⟨hpk, _, hsmall⟩ := selectorSubsetPivot_spec a n k k
  let i := selectorSubsetPivot a n k k - 1
  have hik : i < k := by dsimp [i]; omega
  have hsmall' : a i < n - k + i := hsmall hp
  change SelectorSubsetValid n k (fun j => if j < i then a j else a i + 1 + (j - i))
  constructor
  · intro j hj
    change (if j < i then a j else a i + 1 + (j - i)) < n
    split
    · exact h.1 j hj
    · omega
  · intro j l hjl hl
    by_cases hli : l < i
    · simpa [if_pos hli, if_pos (show j < i by omega)] using h.2 j l hjl hl
    · by_cases hji : j < i
      · have hji' := h.2 j i hji hik
        simp only [if_pos hji, if_neg hli]
        omega
      · simp only [if_neg hji, if_neg hli]
        omega

theorem selectorSubsetNext_lt {n k a}
    (hp : 0 < selectorSubsetPivot a n k k) :
    SelectorSubsetLexLT k a (selectorSubsetNext a n k) := by
  obtain ⟨hpk, _, _⟩ := selectorSubsetPivot_spec a n k k
  let i := selectorSubsetPivot a n k k - 1
  have hik : i < k := by dsimp [i]; omega
  refine ⟨i, hik, ?_, ?_⟩
  · change a i < (if i < i then a i else a i + 1 + (i - i))
    simp
  · intro j hj
    change a j = (if j < i then a j else a i + 1 + (j - i))
    simp [hj]

theorem selectorSubsetNext_immediate {n k a b}
    (hb : SelectorSubsetValid n k b) (hkn : k ≤ n)
    (hp : 0 < selectorSubsetPivot a n k k)
    (hab : SelectorSubsetLexLT k a b) :
    ¬ SelectorSubsetLexLT k b (selectorSubsetNext a n k) := by
  obtain ⟨_, hlast, _⟩ := selectorSubsetPivot_spec a n k k
  obtain ⟨j, hjk, hjlt, hjpre⟩ := hab
  let i := selectorSubsetPivot a n k k - 1
  have hji : j ≤ i := by
    have hc := hb.cap hkn hjk
    have hlt := hlast j hjk (by omega : a j < n - k + j)
    dsimp [i]
    omega
  intro hbn
  obtain ⟨l, hlk, hllt, hlpre⟩ := hbn
  change b l < (if l < i then a l else a i + 1 + (l - i)) at hllt
  change ∀ x < l, b x = (if x < i then a x else a i + 1 + (x - i)) at hlpre
  by_cases hjlt' : j < i
  · by_cases hlj : l < j
    · rw [if_pos (show l < i by omega), ← hjpre l hlj] at hllt
      omega
    · by_cases heq : l = j
      · subst l
        rw [if_pos hjlt'] at hllt
        omega
      · have he := hlpre j (by omega)
        rw [if_pos hjlt'] at he
        omega
  · have heq : j = i := by omega
    by_cases hli : l < i
    · rw [if_pos hli, ← hjpre l (by omega)] at hllt
      omega
    · subst j
      have hgap := hb.gap (i := i) (j := l) (by omega) hlk
      rw [if_neg hli] at hllt
      omega


/-- Increasing, fixed-length subsets, ordered lexicographically by their entries. -/
def SelectorSubset (n k : ℕ) :=
  { a : Lex (Fin k → Fin n) // StrictMono (ofLex a) }
noncomputable instance (n k : ℕ) : LinearOrder (SelectorSubset n k) :=
  inferInstanceAs (LinearOrder { a : Lex (Fin k → Fin n) // StrictMono (ofLex a) })

instance {n k : ℕ} : Finite (SelectorSubset n k) :=
  Finite.of_injective (fun a => ofLex a.val) (fun _ _ h => Subtype.ext (congrArg toLex h))

noncomputable instance {n k : ℕ} : Fintype (SelectorSubset n k) := Fintype.ofFinite _

def SelectorSubset.coords {n k : ℕ} (a : SelectorSubset n k) (i : ℕ) : ℕ :=
  if hi : i < k then (ofLex a.val ⟨i, hi⟩).val else 0

theorem SelectorSubset.coords_valid {n k : ℕ} (a : SelectorSubset n k) :
    SelectorSubsetValid n k a.coords := by
  constructor
  · intro i hi
    simp [coords, hi]
  · intro i j hij hj
    have hi : i < k := hij.trans hj
    simpa [coords, hi, hj] using a.prop (show (⟨i, hi⟩ : Fin k) < ⟨j, hj⟩ from hij)

def SelectorSubset.ofCoords {n k : ℕ} {a : ℕ → ℕ} (h : SelectorSubsetValid n k a) :
    SelectorSubset n k :=
  ⟨toLex (fun i => ⟨a i, h.1 i i.isLt⟩), fun i j hij => h.2 i j hij j.isLt⟩

theorem SelectorSubset.ofCoords_coords {n k : ℕ} {a : ℕ → ℕ}
    (h : SelectorSubsetValid n k a) {i : ℕ} (hi : i < k) :
    (ofCoords h).coords i = a i := by simp [coords, hi, ofCoords]

theorem SelectorSubset.lt_iff_coords {n k : ℕ} {a b : SelectorSubset n k} :
    a < b ↔ SelectorSubsetLexLT k a.coords b.coords := by
  change Pi.Lex (· < ·) (· < ·) (ofLex a.val) (ofLex b.val) ↔ _
  constructor
  · rintro ⟨i, hpre, hi⟩
    refine ⟨i.val, i.isLt, ?_, ?_⟩
    · simpa [coords, i.isLt] using hi
    · intro j hj
      have hjk : j < k := hj.trans i.isLt
      simpa [coords, hjk] using congrArg Fin.val (hpre ⟨j, hjk⟩ hj)
  · rintro ⟨i, hik, hi, hpre⟩
    refine ⟨⟨i, hik⟩, ?_, ?_⟩
    · intro j hj
      apply Fin.ext
      simpa [coords, j.isLt] using hpre j.val hj
    · simpa [coords, hik] using hi

def SelectorSubset.embeddingEquiv (n k : ℕ) : SelectorSubset n k ≃ (Fin k ↪o Fin n) where
  toFun a := OrderEmbedding.ofStrictMono (ofLex a.val) a.prop
  invFun a := ⟨toLex a, a.strictMono⟩
  left_inv _ := rfl
  right_inv a := by ext i; rfl

theorem SelectorSubset.card (n k : ℕ) : Fintype.card (SelectorSubset n k) = n.choose k := by
  classical
  refine (Fintype.card_congr ((embeddingEquiv n k).trans Set.powersetCard.ofFinEmbEquiv)).trans ?_
  rw [← Nat.card_eq_fintype_card, Set.powersetCard.card]
  simp

noncomputable def SelectorSubset.enumerate (n k : ℕ) :
    Fin (n.choose k) ≃o SelectorSubset n k := by
  classical
  refine ((Finset.univ : Finset (SelectorSubset n k)).orderIsoOfFin (by simp [card])).trans ?_
  exact { toEquiv := ⟨Subtype.val, fun x => ⟨x, Finset.mem_univ x⟩, fun _ => rfl, fun _ => rfl⟩
          map_rel_iff' := Iff.rfl }


theorem SelectorSubset.initial_rank {n k : ℕ} (hkn : k ≤ n) :
    ((enumerate n k).symm (ofCoords (a := id) (by
      exact ⟨fun i hi => hi.trans_le hkn, fun _ _ hij _ => hij⟩))).val = 0 := by
  let a := ofCoords (a := id) (by
    exact ⟨fun i hi => hi.trans_le hkn, fun _ _ hij _ => hij⟩)
  let r := (enumerate n k).symm a
  change r.val = 0
  by_contra h
  have hz : 0 < n.choose k := by have := r.isLt; omega
  let z : Fin (n.choose k) := ⟨0, hz⟩
  have hza : enumerate n k z < a := by
    rw [← (enumerate n k).apply_symm_apply a]
    exact (enumerate n k).strictMono (show z < r from Nat.pos_of_ne_zero h)
  obtain ⟨j, hj, hlt, _⟩ := lt_iff_coords.mp hza
  have hf := (enumerate n k z).coords_valid.floor hj
  have he : a.coords j = j := ofCoords_coords _ hj
  omega

theorem SelectorSubset.pivot_zero_iff_last {n k : ℕ} (a : SelectorSubset n k)
    (hkn : k ≤ n) :
    selectorSubsetPivot a.coords n k k = 0 ↔
      ((enumerate n k).symm a).val + 1 = n.choose k := by
  let r := (enumerate n k).symm a
  have hr : r.val < n.choose k := r.isLt
  change selectorSubsetPivot a.coords n k k = 0 ↔ r.val + 1 = n.choose k
  constructor
  · intro hp
    by_contra he
    let s : Fin (n.choose k) := ⟨r.val + 1, by omega⟩
    have hlt := (enumerate n k).strictMono (show r < s from Nat.lt_succ_self _)
    have ha : enumerate n k r = a := (enumerate n k).apply_symm_apply a
    rw [ha] at hlt
    obtain ⟨j, hj, hlt, _⟩ := lt_iff_coords.mp hlt
    have hmax := (selectorSubsetPivot_eq_zero_iff a.coords_valid hkn).mp hp j hj
    have hcap := (enumerate n k s).coords_valid.cap hkn hj
    omega
  · intro he
    by_contra hp
    have hp' : 0 < selectorSubsetPivot a.coords n k k := Nat.pos_of_ne_zero hp
    let b := ofCoords (selectorSubsetNext_valid a.coords_valid hkn hp')
    have hlt : a < b := by
      obtain ⟨j, hj, hlt, hpre⟩ := selectorSubsetNext_lt hp'
      apply lt_iff_coords.mpr
      refine ⟨j, hj, ?_, fun i hi => ?_⟩
      · simpa only [b, ofCoords_coords _ hj] using hlt
      · simpa only [b, ofCoords_coords _ (hi.trans hj)] using hpre i hi
    have hlarge := (enumerate n k).symm.strictMono hlt
    have hbound := ((enumerate n k).symm b).isLt
    change r.val < ((enumerate n k).symm b).val at hlarge
    omega

theorem SelectorSubset.next_rank {n k : ℕ} (a : SelectorSubset n k) (hkn : k ≤ n)
    (hp : 0 < selectorSubsetPivot a.coords n k k) :
    ((enumerate n k).symm (ofCoords
      (selectorSubsetNext_valid a.coords_valid hkn hp))).val =
      ((enumerate n k).symm a).val + 1 := by
  let b := ofCoords (selectorSubsetNext_valid a.coords_valid hkn hp)
  let r := (enumerate n k).symm a
  let s := (enumerate n k).symm b
  have hr : enumerate n k r = a := (enumerate n k).apply_symm_apply a
  have hs : enumerate n k s = b := (enumerate n k).apply_symm_apply b
  have hlt : a < b := by
    obtain ⟨j, hj, hlt, hpre⟩ := selectorSubsetNext_lt hp
    apply lt_iff_coords.mpr
    refine ⟨j, hj, ?_, fun i hi => ?_⟩
    · simpa only [b, ofCoords_coords _ hj] using hlt
    · simpa only [b, ofCoords_coords _ (hi.trans hj)] using hpre i hi
  have hrs : r.val < s.val := (enumerate n k).symm.strictMono hlt
  change s.val = r.val + 1
  by_contra he
  have hsbound : s.val < n.choose k := s.isLt
  let t : Fin (n.choose k) := ⟨r.val + 1, by omega⟩
  have hrt : r < t := Nat.lt_succ_self _
  have hts : t < s := by change r.val + 1 < s.val; omega
  let c := enumerate n k t
  have hac : a < c := hr ▸ (enumerate n k).strictMono hrt
  have hcb : c < b := hs ▸ (enumerate n k).strictMono hts
  have hnext := selectorSubsetNext_immediate c.coords_valid hkn hp (lt_iff_coords.mp hac)
  apply hnext
  obtain ⟨j, hj, hlt, hpre⟩ := lt_iff_coords.mp hcb
  refine ⟨j, hj, ?_, fun i hi => ?_⟩
  · simpa only [b, ofCoords_coords _ hj] using hlt
  · simpa only [b, ofCoords_coords _ (hi.trans hj)] using hpre i hi


/-- The terminal index repeats the final subset, so a stop leaves the table intact. -/
noncomputable def selectorSubsetSequence {n k : ℕ} (hkn : k ≤ n) (j : ℕ) :
    SelectorSubset n k :=
  SelectorSubset.enumerate n k
    ⟨min j (n.choose k - 1), by have := Nat.choose_pos hkn; omega⟩

theorem selectorSubsetSequence_rank {n k : ℕ} (hkn : k ≤ n) (j : ℕ) :
    ((SelectorSubset.enumerate n k).symm (selectorSubsetSequence hkn j)).val =
      min j (n.choose k - 1) := by
  simp [selectorSubsetSequence]

theorem selectorSubsetSequence_first {n k : ℕ} (hkn : k ≤ n) :
    ∀ i < k, (selectorSubsetSequence hkn 0).coords i = i := by
  let a := SelectorSubset.ofCoords (a := id) (by
    exact ⟨fun i hi => hi.trans_le hkn, fun _ _ hij _ => hij⟩)
  have he : selectorSubsetSequence hkn 0 = a := by
    apply (SelectorSubset.enumerate n k).symm.injective
    apply Fin.ext
    rw [selectorSubsetSequence_rank, Nat.zero_min]
    exact (SelectorSubset.initial_rank hkn).symm
  intro i hi
  rw [he]
  exact SelectorSubset.ofCoords_coords _ hi

theorem selectorSubsetSequence_stop {n k : ℕ} (hkn : k ≤ n) {j : ℕ}
    (hj : j < n.choose k) :
    selectorSubsetPivot (selectorSubsetSequence hkn j).coords n k k = 0 ↔
      ¬ j + 1 < n.choose k := by
  rw [SelectorSubset.pivot_zero_iff_last _ hkn, selectorSubsetSequence_rank]
  omega

theorem selectorSubsetSequence_step {n k : ℕ} (hkn : k ≤ n) {j : ℕ}
    (hj : j < n.choose k) {i : ℕ} (hi : i < k) :
    let a := (selectorSubsetSequence hkn j).coords
    let p := selectorSubsetPivot a n k k
    (selectorSubsetSequence hkn (j+1)).coords i =
      if p = 0 ∨ i < p-1 then a i else a (p-1)+1+(i-(p-1)) := by
  let a := selectorSubsetSequence hkn j
  let p := selectorSubsetPivot a.coords n k k
  change (selectorSubsetSequence hkn (j+1)).coords i =
    if p = 0 ∨ i < p-1 then a.coords i else a.coords (p-1)+1+(i-(p-1))
  by_cases hp : p = 0
  · have hlast := (selectorSubsetSequence_stop hkn hj).mp hp
    have he : selectorSubsetSequence hkn (j+1) = a := by
      apply (SelectorSubset.enumerate n k).symm.injective
      apply Fin.ext
      change ((SelectorSubset.enumerate n k).symm (selectorSubsetSequence hkn (j+1))).val =
        ((SelectorSubset.enumerate n k).symm (selectorSubsetSequence hkn j)).val
      rw [selectorSubsetSequence_rank, selectorSubsetSequence_rank]
      omega
    simp [he, hp]
  · have hp' : 0 < p := Nat.pos_of_ne_zero hp
    have hnext : j + 1 < n.choose k := by
      by_contra hh
      exact hp ((selectorSubsetSequence_stop hkn hj).mpr hh)
    let b := SelectorSubset.ofCoords (selectorSubsetNext_valid a.coords_valid hkn hp')
    have he : selectorSubsetSequence hkn (j+1) = b := by
      apply (SelectorSubset.enumerate n k).symm.injective
      apply Fin.ext
      rw [selectorSubsetSequence_rank, show ((SelectorSubset.enumerate n k).symm b).val =
        ((SelectorSubset.enumerate n k).symm a).val + 1 from a.next_rank hkn hp']
      change min (j+1) (n.choose k-1) =
        ((SelectorSubset.enumerate n k).symm (selectorSubsetSequence hkn j)).val + 1
      rw [selectorSubsetSequence_rank]
      omega
    rw [he, show b.coords i = selectorSubsetNext a.coords n k i from
      SelectorSubset.ofCoords_coords _ hi]
    simp [selectorSubsetNext, ← show p = selectorSubsetPivot a.coords n k k from rfl, hp]

theorem selectorSubsetSequence_unique {n k : ℕ} (hkn : k ≤ n) (a : SelectorSubset n k) :
    ∃! j, j < n.choose k ∧ selectorSubsetSequence hkn j = a := by
  let r := (SelectorSubset.enumerate n k).symm a
  have hr := r.isLt
  refine ⟨r.val, ⟨hr, ?_⟩, ?_⟩
  · apply (SelectorSubset.enumerate n k).symm.injective
    apply Fin.ext
    rw [selectorSubsetSequence_rank]
    change min r.val (n.choose k - 1) = r.val
    omega
  · rintro j ⟨hj, he⟩
    have he' := congrArg (fun x => ((SelectorSubset.enumerate n k).symm x).val) he
    change ((SelectorSubset.enumerate n k).symm (selectorSubsetSequence hkn j)).val = r.val at he'
    rw [selectorSubsetSequence_rank] at he'
    omega

end APSPResearch

end

/-! ### merged from `SelectorSubsetVisitor` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp

/-- Visit every size-`k` subset exactly once in lexicographic order.
All enumeration state is maintained by the fixed in-place RAM routine. -/
theorem selectorVisitAllSubsets_meets {lim : Limits} {P : Program}
    {d entry pInit pLoop pVisit pStep pPivot pSuffix k n ptr ctx : ℕ} {μ : ℕ → ℤ}
    (work : ℕ → ℕ) (acc : ℕ → (ℕ → ℤ) → Prop)
    (hentry : P[entry]? = some (selectorInitVisitSubsetsBody pInit pLoop))
    (hInit : P[pInit]? = some selectorSubsetSuffixBody)
    (hLoop : P[pLoop]? = some (selectorVisitSubsetsBody pVisit pStep))
    (hstepCode : P[pStep]? = some (selectorSubsetStepBody pPivot pSuffix))
    (hpivot : P[pPivot]? = some selectorSubsetPivotBody)
    (hsuffix : P[pSuffix]? = some selectorSubsetSuffixBody)
    (hinitFrame : ∀ mem, SameOutside μ mem ptr k → acc 0 mem)
    (hk : k ≤ n) (hp : ptr+k ≤ lim.space) (hn : (n : ℤ) ≤ lim.word)
    (hctx : (ctx : ℤ) ≤ lim.word) (hw : (lim.space : ℤ) ≤ lim.word)
    (hone : 1 ≤ lim.word) (hdepth : d+2 < lim.depth)
    (hvisit : ∀ j < n.choose k, ∀ mem, acc j mem → (∀ i < k, mem (ptr+i) = ((selectorSubsetSequence hk j).coords i : ℤ)) →
      Meets lim P pVisit (d+2) [k,ptr,ctx] mem (work j) fun _ out =>
        acc (j+1) out ∧ (∀ i < k, out (ptr+i) = ((selectorSubsetSequence hk j).coords i : ℤ)))
    (hstable : ∀ j ≤ n.choose k, ∀ mem out, acc j mem → SameOutside mem out ptr k → acc j out) :
    Meets lim P entry d [k,n,ptr,ctx] μ
      (16*k+(∑ j ∈ Finset.range (n.choose k), (work j+(60*k+95)+40))+65) fun _ out => acc (n.choose k) out := by
  exact selectorInitVisitSubsetSequence_meets work ((fun j => (selectorSubsetSequence hk j).coords)) acc
    hentry hInit hLoop hstepCode hpivot hsuffix (Nat.choose_pos hk)
    (selectorSubsetSequence_first hk) hinitFrame
    (fun j _ i hi => (selectorSubsetSequence hk j).coords_valid.1 i hi)
    hk hp hn hctx hw hone hdepth
    (fun _ hj _ hi => selectorSubsetSequence_step hk hj hi)
    (fun _ hj => selectorSubsetSequence_stop hk hj) hvisit hstable

/-- An outer subset visitor runs the inner visitor using three dimensions
loaded from a shared context. The outer coordinates remain available to
the inner callback through that context. -/
def selectorVisitNestedSubsetsBody (pInner : ℕ) : Stmt :=
  .call pInner [M (v 2),M (v 2 +' k 1),M (v 2 +' k 2),v 2] 0

theorem selectorVisitNestedSubsets_meets {lim : Limits} {P : Program}
    {d entry pInner outerSize outerPtr ctx innerSize innerUniverse innerPtr T : ℕ}
    {μ : ℕ → ℤ} {Q : ℤ → (ℕ → ℤ) → Prop}
    (hentry : P[entry]? = some (selectorVisitNestedSubsetsBody pInner))
    (hsize : μ ctx = (innerSize : ℤ)) (huniverse : μ (ctx+1) = (innerUniverse : ℤ))
    (hptr : μ (ctx+2) = (innerPtr : ℤ))
    (hctx : ctx+3 ≤ lim.space)
    (_hsizeFit : (innerSize : ℤ) ≤ lim.word)
    (_huniverseFit : (innerUniverse : ℤ) ≤ lim.word)
    (_hptrFit : (innerPtr : ℤ) ≤ lim.word)
    (_hw : (lim.space : ℤ) ≤ lim.word) (_hone : 2 ≤ lim.word) (hdepth : d < lim.depth)
    (hinner : Meets lim P pInner (d+1) [innerSize,innerUniverse,innerPtr,ctx] μ T Q) :
    Meets lim P entry d [outerSize,outerPtr,ctx] μ (T+25) Q := by
  apply Meets.of_body hentry
  unfold selectorVisitNestedSubsetsBody
  refine Ends.callTo hinner ?_ ?_ hdepth ?_
  · intro ret mem hh
    exact hh
  · have hptr' : μ (((ctx : ℤ)+2).toNat) = (innerPtr : ℤ) := by
      have hc : ((ctx : ℤ)+2).toNat = ctx+2 := by omega
      rwa [hc]
    light_side [hsize,huniverse,hptr,hptr']
  · light_time

/-- Dense-disjoint inner and outer buffers allow the inner loop to run
without damaging the current outer subset. The charged total is the
product of the two exact binomial visit counts, plus loop overhead. -/
theorem selectorNestedSubsetFuel_le
    (n k m l T : ℕ) (work : ℕ → ℕ → ℕ)
    (hwork : ∀ i < n.choose k, ∀ j < m.choose l, work i j ≤ T) :
    16*k + (∑ i ∈ Finset.range (n.choose k),
      ((16*l+(∑ j ∈ Finset.range (m.choose l), (work i j+(60*l+95)+40))+65+25)+(60*k+95)+40)) + 65 ≤
    16*k + n.choose k*(m.choose l*(T+60*l+135)+16*l+60*k+225) + 65 := by
  gcongr
  calc
    _ ≤ ∑ _i ∈ Finset.range (n.choose k),
        (m.choose l*(T+60*l+135)+16*l+60*k+225) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hsum : (∑ j ∈ Finset.range (m.choose l), (work i j+(60*l+95)+40)) ≤
          m.choose l*(T+60*l+135) := by
        calc
          _ ≤ ∑ _j ∈ Finset.range (m.choose l), (T+60*l+135) :=
            Finset.sum_le_sum fun j hj => by
              have hh := hwork i hi' j (Finset.mem_range.mp hj)
              omega
          _ = _ := by simp
      omega
    _ = _ := by simp

end APSPResearch

end

/-! ### merged from `SelectorSubsetMaskRoute` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- Transport a fixed-size index subset through a packed table of distinct sites. -/
def selectorSubsetPackedEquiv {I : Type*} {s : Finset I} {n : ℕ}
    (decode : Fin n ≃ ↥s) (k : ℕ) :
    Set.powersetCard (Fin n) k ≃ ↥(s.powersetCard k) := by
  let e := decode.finsetCongr.trans (Equiv.finsetSubtypeComm (· ∈ s))
  have hc (a : Finset (Fin n)) : (e a).val.card = a.card := by
    simp [e, Equiv.finsetSubtypeComm]
  let ec := e.subtypeEquiv (p := fun a => a.card = k) (q := fun b => b.val.card = k)
    (fun a => by rw [hc a])
  exact ec.trans
    { toFun := fun a => ⟨a.val.val, Finset.mem_powersetCard.mpr ⟨a.val.prop, a.prop⟩⟩
      invFun := fun a =>
        ⟨⟨a.val, (Finset.mem_powersetCard.mp a.prop).1⟩, (Finset.mem_powersetCard.mp a.prop).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

noncomputable def selectorSubsetPackedRoute {I : Type*} {s : Finset I} {n : ℕ}
    (decode : Fin n ≃ ↥s) (k : ℕ) :
    Fin (n.choose k) ≃ ↥(s.powersetCard k) :=
  (((SelectorSubset.enumerate n k).toEquiv.trans (SelectorSubset.embeddingEquiv n k)).trans
    Set.powersetCard.ofFinEmbEquiv).trans (selectorSubsetPackedEquiv decode k)

theorem selectorSubsetPackedRoute_apply {I : Type*} {s : Finset I} {n k : ℕ}
    (decode : Fin n ≃ ↥s) (j : Fin (n.choose k)) :
    (selectorSubsetPackedRoute decode k j).val =
      Finset.univ.map (((SelectorSubset.embeddingEquiv n k (SelectorSubset.enumerate n k j)).toEmbedding.trans
        decode.toEmbedding).trans (Function.Embedding.subtype _)) := by
  let f := (SelectorSubset.embeddingEquiv n k (SelectorSubset.enumerate n k j)).toEmbedding
  change (((Set.powersetCard.ofFinEmb k (Fin n) f).val.map decode.toEmbedding).map
    (Function.Embedding.subtype _)) = Finset.univ.map ((f.trans decode.toEmbedding).trans _)
  rw [Set.powersetCard.val_ofFinEmb, Finset.map_map, Finset.map_map]
  rfl

/-- The array of coordinates seen by the runtime visitor selects exactly the
site set indexed by this round's packed-route ordinal. -/
theorem selectorSubsetPackedRoute_mem_coords {I : Type*} {s : Finset I} {n k : ℕ}
    (decode : Fin n ≃ ↥s) (hkn : k ≤ n) (j : Fin (n.choose k)) (x : I) :
    x ∈ (selectorSubsetPackedRoute decode k j).val ↔
      ∃ i : Fin k, (decode ⟨(selectorSubsetSequence hkn j.val).coords i.val,
        (selectorSubsetSequence hkn j.val).coords_valid.1 i.val i.isLt⟩).val = x := by
  have hj : min j.val (n.choose k - 1) = j.val := by have := j.isLt; omega
  have hs : selectorSubsetSequence hkn j.val = SelectorSubset.enumerate n k j := by
    unfold selectorSubsetSequence
    congr
  rw [selectorSubsetPackedRoute_apply, Finset.mem_map]
  simp only [Finset.mem_univ, true_and]
  apply exists_congr
  intro i
  rw [hs]
  simp [SelectorSubset.coords, i.isLt, SelectorSubset.embeddingEquiv]
  rfl

/-- The two fixed-size visits make precisely the prescribed deletion/insertion family. -/
noncomputable def selectorOwnerEditRoute {I : Type*} [Fintype I] [DecidableEq I]
    {original : Finset I} {n₀ n₁ : ℕ} (remove add : ℕ)
    (deleted : Fin n₀ ≃ ↥original) (inserted : Fin n₁ ≃ ↥(Finset.univ \ original)) :
    (Fin (n₀.choose remove) × Fin (n₁.choose add)) ≃ ↥(alignedOwnerEditMasks original remove add) :=
  ((Equiv.prodCongr (selectorSubsetPackedRoute deleted remove) (selectorSubsetPackedRoute inserted add)).trans
    (alignedOwnerMaskEligibleEquiv Finset.univ original (Finset.subset_univ _) remove add).symm).trans
      (Equiv.subtypeEquivRight fun _ =>
        ⟨fun h => (alignedOwnerEditMasks_spec _ _ _ _).mpr h.2,
          fun h => ⟨Finset.subset_univ _, (alignedOwnerEditMasks_spec _ _ _ _).mp h⟩⟩)

theorem selectorOwnerEditRoute_apply {I : Type*} [Fintype I] [DecidableEq I]
    {original : Finset I} {n₀ n₁ : ℕ} (remove add : ℕ)
    (deleted : Fin n₀ ≃ ↥original) (inserted : Fin n₁ ≃ ↥(Finset.univ \ original))
    (j : Fin (n₀.choose remove) × Fin (n₁.choose add)) :
    (selectorOwnerEditRoute remove add deleted inserted j).val =
      (original \ (selectorSubsetPackedRoute deleted remove j.1).val) ∪
        (selectorSubsetPackedRoute inserted add j.2).val := rfl

end APSPResearch

end

/-! ### merged from `SelectorMaskEditsRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp

/-- Apply one set of insertions or deletions to a dense mask. -/
def selectorApplyMaskEditsBody : Stmt :=
  .for 7 (v 0) (
    .store (v 3 +' M (v 2 +' M (v 1 +' v 7))) (v 4)) ;;
  .set 0 (k 0)

private def editedMask (μ : ℕ → ℤ) (base : ℕ) (site : ℕ → ℕ)
    (value : ℤ) (done x : ℕ) : ℤ :=
  if ∃ i < done, x = base+site i then value else μ x

private theorem editedMask_succ (μ : ℕ → ℤ) (base : ℕ) (site : ℕ → ℕ)
    (value : ℤ) (j : ℕ) :
    Function.update (editedMask μ base site value j) (base+site j) value =
      editedMask μ base site value (j+1) := by
  funext x
  by_cases he : x = base+site j
  · subst x
    rw [Function.update_self, editedMask, if_pos (show ∃ i < j+1, base+site j = base+site i from ⟨j,by omega,rfl⟩)]
  · have hh : (∃ i < j+1, x = base+site i) ↔ ∃ i < j, x = base+site i := by
      constructor
      · rintro ⟨i,hi,hx⟩
        refine ⟨i,?_,hx⟩
        by_contra! hh
        have hEq : i = j := by omega
        exact he (hEq ▸ hx)
      · rintro ⟨i,hi,hx⟩
        exact ⟨i,by omega,hx⟩
    rw [Function.update_of_ne he]
    unfold editedMask
    simp only [hh]

theorem selectorApplyMaskEdits_meets {lim : Limits} {P : Program}
    {d entry count coords sites mask siteCount size : ℕ} {value : ℤ} {μ : ℕ → ℤ}
    (coord site : ℕ → ℕ)
    (hentry : P[entry]? = some selectorApplyMaskEditsBody)
    (hc : ∀ i < count, μ (coords+i) = (coord i : ℤ))
    (hs : ∀ i < siteCount, μ (sites+i) = (site i : ℤ))
    (hcoord : ∀ i < count, coord i < siteCount)
    (hsite : ∀ i < siteCount, site i < size)
    (hcs : coords+count ≤ lim.space) (hss : sites+siteCount ≤ lim.space)
    (hms : mask+size ≤ lim.space)
    (hmc : Apart mask size coords count) (hmt : Apart mask size sites siteCount)
    (hfit : |value| ≤ lim.word) (hw : (lim.space : ℤ) ≤ lim.word) :
    Meets lim P entry d [count,coords,sites,mask,value] μ (35*count+20) fun _ mem =>
      (∀ x, mem x = if ∃ i < count, x = mask+site (coord i) then value else μ x) ∧
      SameOutside μ mem mask size := by
  classical
  apply Meets.of_body hentry
  unfold selectorApplyMaskEditsBody
  let siteOf := fun i => site (coord i)
  let f := editedMask μ mask siteOf value
  have initial : μ = f 0 := by funext x; simp [f,editedMask]
  have keep (j x : ℕ) (hj : j ≤ count) (hx : x < mask ∨ mask+size ≤ x) : f j x = μ x := by
    unfold f editedMask
    refine if_neg fun ⟨i,hi,he⟩ => ?_
    have hh := hsite (coord i) (hcoord i (by omega))
    change x = mask+site (coord i) at he
    omega
  refine Ends.next (35*count+10)
    (Ends.forScratch [] (fun j mem => mem = f j) count 25
      initial ?_ ?_ ?_ (by simp) (by simp) (by omega) ?_) ?_
  · intro j loc mem hj hm
    subst mem
    have hcj := hcoord j hj
    have hsj := hsite _ hcj
    have hc' : f j (coords+j) = (coord j : ℤ) :=
      (keep _ _ hj.le (by unfold Apart at hmc; omega)).trans (hc j hj)
    have hs' : f j (sites+coord j) = (site (coord j) : ℤ) :=
      (keep _ _ hj.le (by unfold Apart at hmt; omega)).trans (hs _ hcj)
    refine Ends.storeTo (mask+site (coord j)) value ?_ (by light_side [hc',hs']) (by light_time)
    exact editedMask_succ μ mask siteOf value j
  · intro loc mem hm
    subst mem
    exact Ends.setTo 0 ⟨fun _ => rfl,fun x hx => keep count x le_rfl hx⟩
      (by light_side) (by light_time)
  · intros
    light_side
  · light_time
  · light_time

/-- Apply the packed deletion list followed by the packed insertion list. -/
def selectorApplyOwnerEditsBody (pEdit : ℕ) : Stmt :=
  .call pEdit [v 0,v 1,v 2,v 6,k 0] 7 ;;
  .call pEdit [v 3,v 4,v 5,v 6,k 1] 0

theorem selectorApplyOwnerEdits_meets {lim : Limits} {P : Program}
    {d entry pEdit remove add delCoords delSites insCoords insSites mask delCount insCount size : ℕ}
    {μ : ℕ → ℤ} (delCoord delSite insCoord insSite : ℕ → ℕ) (original : ℕ → Prop)
    [DecidablePred original]
    (hentry : P[entry]? = some (selectorApplyOwnerEditsBody pEdit))
    (hcode : P[pEdit]? = some selectorApplyMaskEditsBody)
    (hOrig : ∀ x < size, μ (mask+x) = if original x then 1 else 0)
    (hDelCoord : ∀ i < remove, μ (delCoords+i) = (delCoord i : ℤ))
    (hDelSites : ∀ i < delCount, μ (delSites+i) = (delSite i : ℤ))
    (hInsCoord : ∀ i < add, μ (insCoords+i) = (insCoord i : ℤ))
    (hInsSites : ∀ i < insCount, μ (insSites+i) = (insSite i : ℤ))
    (hdc : ∀ i < remove, delCoord i < delCount) (hds : ∀ i < delCount, delSite i < size)
    (hic : ∀ i < add, insCoord i < insCount) (his : ∀ i < insCount, insSite i < size)
    (hdcs : delCoords+remove ≤ lim.space) (hdss : delSites+delCount ≤ lim.space)
    (hics : insCoords+add ≤ lim.space) (hiss : insSites+insCount ≤ lim.space)
    (hms : mask+size ≤ lim.space)
    (hmdc : Apart mask size delCoords remove) (hmds : Apart mask size delSites delCount)
    (hmic : Apart mask size insCoords add) (hmis : Apart mask size insSites insCount)
    (hw : (lim.space : ℤ) ≤ lim.word) (hone : 1 ≤ lim.word) (hdepth : d < lim.depth) :
    Meets lim P entry d [remove,delCoords,delSites,add,insCoords,insSites,mask] μ
      (35*(remove+add)+60) fun _ mem =>
      (∀ x < size, mem (mask+x) = if
        (original x ∧ ¬ ∃ i < remove, x = delSite (delCoord i)) ∨
          (∃ i < add, x = insSite (insCoord i)) then 1 else 0) ∧
      SameOutside μ mem mask size := by
  classical
  apply Meets.of_body hentry
  unfold selectorApplyOwnerEditsBody
  refine Ends.callToThen (selectorApplyMaskEdits_meets (value := 0) delCoord delSite hcode
    hDelCoord hDelSites hdc hds hdcs hdss hms hmdc hmds (by simp; omega) hw) ?_ ?_ hdepth ?_
  · rintro _ mid ⟨hDel,hFrame⟩
    have hCoord (i : ℕ) (hi : i < add) : mid (insCoords+i) = (insCoord i : ℤ) :=
      (hFrame _ (by unfold Apart at hmic; omega)).trans (hInsCoord i hi)
    have hSites (i : ℕ) (hi : i < insCount) : mid (insSites+i) = (insSite i : ℤ) :=
      (hFrame _ (by unfold Apart at hmis; omega)).trans (hInsSites i hi)
    refine Ends.callTo (selectorApplyMaskEdits_meets (value := 1) insCoord insSite hcode
      hCoord hSites hic his hics hiss hms hmic hmis (by simpa using hone) hw) ?_ ?_ hdepth ?_
    · rintro _ mem ⟨hIns,hFrame'⟩
      refine ⟨?_,fun z hz => (hFrame' z hz).trans (hFrame z hz)⟩
      intro x hx
      dsimp only
      rw [hIns,hDel,hOrig x hx]
      simp only [Nat.add_right_inj]
      by_cases hi : ∃ i < add, x = insSite (insCoord i)
      · simp only [hi,or_true,ite_true]
      · by_cases hd : ∃ i < remove, x = delSite (delCoord i)
        · simp only [hi,hd,ite_false,ite_true,not_true_eq_false,and_false,or_false]
        · simp only [hi,hd,ite_false,not_false_eq_true,and_true,or_false]
    · light_side
    · light_time
  · light_side
  · light_time

/-- Materialize a routed mask in scratch, leaving the original and the
coordinate lists reusable for the next visitor call. -/
def selectorMaterializeOwnerMaskBody (pCopy pApply : ℕ) : Stmt :=
  .call pCopy [v 7,v 6,v 8] 9 ;;
  .call pApply [v 0,v 1,v 2,v 3,v 4,v 5,v 6] 0

theorem selectorMaterializeOwnerMask_meets {lim : Limits} {P : Program}
    {d entry pCopy pApply pEdit originalPtr remove add delCoords delSites insCoords insSites mask delCount insCount size : ℕ}
    {μ : ℕ → ℤ} (delCoord delSite insCoord insSite : ℕ → ℕ) (original : ℕ → Prop)
    [DecidablePred original]
    (hentry : P[entry]? = some (selectorMaterializeOwnerMaskBody pCopy pApply))
    (hcopy : P[pCopy]? = some copyBody)
    (happly : P[pApply]? = some (selectorApplyOwnerEditsBody pEdit))
    (hcode : P[pEdit]? = some selectorApplyMaskEditsBody)
    (hOrig : ∀ x < size, μ (originalPtr+x) = if original x then 1 else 0)
    (hDelCoord : ∀ i < remove, μ (delCoords+i) = (delCoord i : ℤ))
    (hDelSites : ∀ i < delCount, μ (delSites+i) = (delSite i : ℤ))
    (hInsCoord : ∀ i < add, μ (insCoords+i) = (insCoord i : ℤ))
    (hInsSites : ∀ i < insCount, μ (insSites+i) = (insSite i : ℤ))
    (hdc : ∀ i < remove, delCoord i < delCount) (hds : ∀ i < delCount, delSite i < size)
    (hic : ∀ i < add, insCoord i < insCount) (his : ∀ i < insCount, insSite i < size)
    (hdcs : delCoords+remove ≤ lim.space) (hdss : delSites+delCount ≤ lim.space)
    (hics : insCoords+add ≤ lim.space) (hiss : insSites+insCount ≤ lim.space)
    (hms : mask+size ≤ lim.space) (hos : originalPtr+size ≤ lim.space)
    (hom : Apart originalPtr size mask size)
    (hmdc : Apart mask size delCoords remove) (hmds : Apart mask size delSites delCount)
    (hmic : Apart mask size insCoords add) (hmis : Apart mask size insSites insCount)
    (hw : (lim.space : ℤ) ≤ lim.word) (hone : 1 ≤ lim.word) (hdepth : d+1 < lim.depth) :
    Meets lim P entry d [remove,delCoords,delSites,add,insCoords,insSites,mask,originalPtr,size] μ
      (35*(remove+add)+copyTime size+100) fun _ mem =>
      (∀ x < size, mem (mask+x) = if
        (original x ∧ ¬ ∃ i < remove, x = delSite (delCoord i)) ∨
          (∃ i < add, x = insSite (insCoord i)) then 1 else 0) ∧
      SameOutside μ mem mask size := by
  apply Meets.of_body hentry
  unfold selectorMaterializeOwnerMaskBody
  refine Ends.callToThen (copy_meets hcopy hw hos hms hom) ?_ ?_ (by omega) ?_
  · rintro _ mid ⟨hBits,hFrame⟩
    have hdc' (i : ℕ) (hi : i < remove) : mid (delCoords+i) = (delCoord i : ℤ) :=
      (hFrame _ (by unfold Apart at hmdc; omega)).trans (hDelCoord i hi)
    have hds' (i : ℕ) (hi : i < delCount) : mid (delSites+i) = (delSite i : ℤ) :=
      (hFrame _ (by unfold Apart at hmds; omega)).trans (hDelSites i hi)
    have hic' (i : ℕ) (hi : i < add) : mid (insCoords+i) = (insCoord i : ℤ) :=
      (hFrame _ (by unfold Apart at hmic; omega)).trans (hInsCoord i hi)
    have his' (i : ℕ) (hi : i < insCount) : mid (insSites+i) = (insSite i : ℤ) :=
      (hFrame _ (by unfold Apart at hmis; omega)).trans (hInsSites i hi)
    refine Ends.callTo (selectorApplyOwnerEdits_meets delCoord delSite insCoord insSite original
      happly hcode (fun i hi => (hBits i hi).trans (hOrig i hi)) hdc' hds' hic' his'
      hdc hds hic his hdcs hdss hics hiss hms hmdc hmds hmic hmis hw hone hdepth) ?_ ?_ (by omega) ?_
    · rintro _ mem ⟨hOut,hKeep⟩
      exact ⟨hOut,fun x hx => (hKeep x hx).trans (hFrame x hx)⟩
    · light_side
    · light_time
  · light_side
  · light_time

/-- Return the binary key of the materialized owner mask. -/
def selectorMaterializeOwnerMaskKeyBody (pMask pRank : ℕ) : Stmt :=
  .call pMask [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8] 10 ;;
  .call pRank [v 8,v 9,v 6] 0

theorem selectorBinaryKeySpace (len : ℕ) : selectorKeySpace (fun _ => 2) len = 2^len := by
  induction len with
  | zero => rfl
  | succ len ih => rw [selectorKeySpace,ih,pow_succ]

theorem selectorMaterializeOwnerMaskKey_meets {lim : Limits} {P : Program}
    {d entry pMask pRank pCopy pApply pEdit radices originalPtr remove add delCoords delSites insCoords insSites mask delCount insCount size : ℕ}
    {μ : ℕ → ℤ} (delCoord delSite insCoord insSite : ℕ → ℕ) (original : ℕ → Prop)
    [DecidablePred original]
    (hentry : P[entry]? = some (selectorMaterializeOwnerMaskKeyBody pMask pRank))
    (hMask : P[pMask]? = some (selectorMaterializeOwnerMaskBody pCopy pApply))
    (hRank : P[pRank]? = some selectorKeyRankBody)
    (hRadices : ∀ i < size, μ (radices+i) = 2)
    (hRadicesSpace : radices+size ≤ lim.space)
    (hRadicesApart : Apart mask size radices size)
    (hCapacity : ((2^size : ℕ) : ℤ) ≤ lim.word)
    (hTwo : 2 ≤ lim.word)
    (hcopy : P[pCopy]? = some copyBody)
    (happly : P[pApply]? = some (selectorApplyOwnerEditsBody pEdit))
    (hcode : P[pEdit]? = some selectorApplyMaskEditsBody)
    (hOrig : ∀ x < size, μ (originalPtr+x) = if original x then 1 else 0)
    (hDelCoord : ∀ i < remove, μ (delCoords+i) = (delCoord i : ℤ))
    (hDelSites : ∀ i < delCount, μ (delSites+i) = (delSite i : ℤ))
    (hInsCoord : ∀ i < add, μ (insCoords+i) = (insCoord i : ℤ))
    (hInsSites : ∀ i < insCount, μ (insSites+i) = (insSite i : ℤ))
    (hdc : ∀ i < remove, delCoord i < delCount) (hds : ∀ i < delCount, delSite i < size)
    (hic : ∀ i < add, insCoord i < insCount) (his : ∀ i < insCount, insSite i < size)
    (hdcs : delCoords+remove ≤ lim.space) (hdss : delSites+delCount ≤ lim.space)
    (hics : insCoords+add ≤ lim.space) (hiss : insSites+insCount ≤ lim.space)
    (hms : mask+size ≤ lim.space) (hos : originalPtr+size ≤ lim.space)
    (hom : Apart originalPtr size mask size)
    (hmdc : Apart mask size delCoords remove) (hmds : Apart mask size delSites delCount)
    (hmic : Apart mask size insCoords add) (hmis : Apart mask size insSites insCount)
    (hw : (lim.space : ℤ) ≤ lim.word) (hone : 1 ≤ lim.word) (hdepth : d+2 < lim.depth) :
    let edited := fun x => (original x ∧ ¬ ∃ i < remove, x = delSite (delCoord i)) ∨
      (∃ i < add, x = insSite (insCoord i))
    let digit := fun x => if edited x then (1 : ℕ) else 0
    Meets lim P entry d [remove,delCoords,delSites,add,insCoords,insSites,mask,originalPtr,size,radices] μ
      (35*(remove+add)+copyTime size+40*size+160) fun ret mem =>
      ret = (selectorKeyRank (fun _ => 2) digit size : ℤ) ∧
      (∀ x < size, mem (mask+x) = (digit x : ℤ)) ∧ SameOutside μ mem mask size := by
  classical
  dsimp only
  apply Meets.of_body hentry
  unfold selectorMaterializeOwnerMaskKeyBody
  let digit := fun x => if
    (original x ∧ ¬ ∃ i < remove, x = delSite (delCoord i)) ∨
      (∃ i < add, x = insSite (insCoord i)) then (1 : ℕ) else 0
  refine Ends.callToThen (selectorMaterializeOwnerMask_meets delCoord delSite insCoord insSite original
    hMask hcopy happly hcode hOrig hDelCoord hDelSites hInsCoord hInsSites hdc hds hic his
    hdcs hdss hics hiss hms hos hom hmdc hmds hmic hmis hw hone hdepth) ?_ ?_ (by omega) ?_
  · rintro _ mid ⟨hBits,hKeep⟩
    have hrad (i : ℕ) (hi : i < size) : mid (radices+i) = ((2 : ℕ) : ℤ) :=
      (hKeep _ (by unfold Apart at hRadicesApart; omega)).trans (hRadices i hi)
    have hdigits (i : ℕ) (hi : i < size) : mid (mask+i) = (digit i : ℤ) := by
      rw [hBits i hi]
      unfold digit
      split <;> simp
    have hcap (i : ℕ) (hi : i ≤ size) : (selectorKeySpace (fun _ => 2) i : ℤ) ≤ lim.word := by
      rw [selectorBinaryKeySpace]
      exact (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hi :
        ((2^i : ℕ) : ℤ) ≤ ((2^size : ℕ) : ℤ)).trans hCapacity
    refine Ends.callTo (selectorKeyRank_meets (radix := fun _ => 2) (digit := digit)
      hRank hrad hdigits (fun i _ => by unfold digit; split <;> decide) hcap
      (fun _ _ => hTwo) hRadicesSpace hms hw) ?_ ?_ (by omega) ?_
    · rintro _ _ ⟨rfl,rfl⟩
      exact ⟨rfl,hdigits,hKeep⟩
    · light_side
    · light_time
  · light_side
  · light_time

/-- The two RAM edit lists select the mathematical route at the two
visitor ordinals. -/
theorem selectorOwnerEditRoute_runtimeBits {size n₀ n₁ remove add : ℕ}
    {original : Finset (Fin size)}
    (deleted : Fin n₀ ≃ ↥original) (inserted : Fin n₁ ≃ ↥(Finset.univ \ original))
    (hd : remove ≤ n₀) (hi : add ≤ n₁)
    (ord : Fin (n₀.choose remove) × Fin (n₁.choose add))
    (delSite insSite : ℕ → ℕ)
    (hDel : ∀ j : Fin n₀, delSite j.val = (deleted j).val.val)
    (hIns : ∀ j : Fin n₁, insSite j.val = (inserted j).val.val)
    (x : Fin size) :
    x ∈ (selectorOwnerEditRoute remove add deleted inserted ord).val ↔
      (x ∈ original ∧ ¬ ∃ i < remove,
        x.val = delSite ((selectorSubsetSequence hd ord.1.val).coords i)) ∨
      (∃ i < add, x.val = insSite ((selectorSubsetSequence hi ord.2.val).coords i)) := by
  have hdel : x ∈ (selectorSubsetPackedRoute deleted remove ord.1).val ↔
      ∃ i < remove, x.val = delSite ((selectorSubsetSequence hd ord.1.val).coords i) := by
    rw [selectorSubsetPackedRoute_mem_coords deleted hd ord.1 x]
    constructor
    · rintro ⟨i,he⟩
      exact ⟨i.val,i.isLt,((hDel _).trans (congrArg Fin.val he)).symm⟩
    · rintro ⟨i,hlt,he⟩
      refine ⟨⟨i,hlt⟩,Fin.ext ?_⟩
      exact (hDel _).symm.trans he.symm
  have hins : x ∈ (selectorSubsetPackedRoute inserted add ord.2).val ↔
      ∃ i < add, x.val = insSite ((selectorSubsetSequence hi ord.2.val).coords i) := by
    rw [selectorSubsetPackedRoute_mem_coords inserted hi ord.2 x]
    constructor
    · rintro ⟨i,he⟩
      exact ⟨i.val,i.isLt,((hIns _).trans (congrArg Fin.val he)).symm⟩
    · rintro ⟨i,hlt,he⟩
      refine ⟨⟨i,hlt⟩,Fin.ext ?_⟩
      exact (hIns _).symm.trans he.symm
  rw [selectorOwnerEditRoute_apply, Finset.mem_union, Finset.mem_sdiff, hdel, hins]

/-- Equal binary keys identify exactly the same finite mask. -/
theorem selectorBinaryMaskKey_injective {size : ℕ} (left right : Finset (Fin size))
    (hkey : selectorKeyRank (fun _ => 2)
      (fun i => if h : i < size then if (⟨i,h⟩ : Fin size) ∈ left then 1 else 0 else 0) size =
      selectorKeyRank (fun _ => 2)
      (fun i => if h : i < size then if (⟨i,h⟩ : Fin size) ∈ right then 1 else 0 else 0) size) :
    left = right := by
  ext x
  have h := selectorKeyRank_injective (fun _ => 2) _ _ size
    (fun j hj => by simp only [dif_pos hj]; split <;> decide)
    (fun j hj => by simp only [dif_pos hj]; split <;> decide) hkey x.val x.isLt
  simp only [dif_pos x.isLt,Fin.eta] at h
  by_cases hL : x ∈ left <;> by_cases hR : x ∈ right <;> simp_all

/-- The binary catalog uses the same key for a finite mask and its dense runtime digits. -/
def selectorFiniteMaskKey {size : ℕ} (mask : Finset (Fin size)) : ℤ :=
  (selectorKeyRank (fun _ => 2)
    (fun i => if h : i < size then if (⟨i,h⟩ : Fin size) ∈ mask then 1 else 0 else 0)
    size : ℤ)

theorem selectorFiniteMaskKey_eq_digits {size : ℕ} (mask : Finset (Fin size))
    (pred : ℕ → Prop) [DecidablePred pred]
    (hmask : ∀ x : Fin size, x ∈ mask ↔ pred x.val) :
    selectorFiniteMaskKey mask =
      (selectorKeyRank (fun _ => 2) (fun i => if pred i then 1 else 0) size : ℤ) := by
  unfold selectorFiniteMaskKey
  congr 1
  apply selectorKeyRank_congr
  intro i hi
  simp only [dif_pos hi, hmask]

theorem selectorFiniteMaskKey_injective {size : ℕ} :
    Function.Injective (selectorFiniteMaskKey (size := size)) := by
  intro left right h
  apply selectorBinaryMaskKey_injective
  unfold selectorFiniteMaskKey at h
  exact_mod_cast h

theorem selectorOwnerEditRoute_runtimeKey {size n₀ n₁ remove add : ℕ}
    {original : Finset (Fin size)}
    (deleted : Fin n₀ ≃ ↥original) (inserted : Fin n₁ ≃ ↥(Finset.univ \ original))
    (hd : remove ≤ n₀) (hi : add ≤ n₁)
    (ord : Fin (n₀.choose remove) × Fin (n₁.choose add))
    (delSite insSite : ℕ → ℕ)
    (hDel : ∀ j : Fin n₀, delSite j.val = (deleted j).val.val)
    (hIns : ∀ j : Fin n₁, insSite j.val = (inserted j).val.val)
    (source : ℕ → Prop) [DecidablePred source]
    (hSource : ∀ x : Fin size, x ∈ original ↔ source x.val) :
    let edited := fun x => (source x ∧ ¬ ∃ i < remove,
      x = delSite ((selectorSubsetSequence hd ord.1.val).coords i)) ∨
      (∃ i < add, x = insSite ((selectorSubsetSequence hi ord.2.val).coords i))
    haveI : DecidablePred edited := Classical.decPred edited
    selectorFiniteMaskKey (selectorOwnerEditRoute remove add deleted inserted ord).val =
      (selectorKeyRank (fun _ => 2) (fun i => if edited i then 1 else 0) size : ℤ) := by
  intro edited
  refine @selectorFiniteMaskKey_eq_digits size _ edited (Classical.decPred edited) ?_
  intro x
  rw [selectorOwnerEditRoute_runtimeBits deleted inserted hd hi ord delSite insSite hDel hIns,
    hSource]

/-- The catalog cut is an exact membership test on masks, even with duplicate keys. -/
theorem selectorFiniteMaskCatalog_hit_iff {size count cut : ℕ}
    (catalog : ℕ → Finset (Fin size)) (mask : Finset (Fin size))
    (hmono : ∀ i j, i ≤ j → j < count →
      selectorFiniteMaskKey (catalog i) ≤ selectorFiniteMaskKey (catalog j))
    (hbelow : ∀ j < count, selectorFiniteMaskKey (catalog j) < selectorFiniteMaskKey mask ↔
      j < cut) :
    (cut < count ∧ selectorFiniteMaskKey (catalog cut) = selectorFiniteMaskKey mask) ↔
      ∃ j < count, catalog j = mask := by
  constructor
  · rintro ⟨hcut, heq⟩
    exact ⟨cut, hcut, selectorFiniteMaskKey_injective heq⟩
  · rintro ⟨j, hj, heq⟩
    have hcj : cut ≤ j := by
      apply Nat.le_of_not_gt
      intro hjc
      simpa [heq] using (hbelow j hj).2 hjc
    have hcut := lt_of_le_of_lt hcj hj
    refine ⟨hcut, le_antisymm ?_ ?_⟩
    · simpa [heq] using hmono cut j hcj hj
    · exact le_of_not_gt fun hlt => (Nat.lt_irrefl cut) ((hbelow cut hcut).1 hlt)

/-- Interpret a RAM lookup result as the tag of the routed mask, or zero on a miss.
Repeated masks are allowed when they have the same tag. -/
theorem selectorFiniteMaskCatalog_tag {size count cut : ℕ}
    (catalog : ℕ → Finset (Fin size)) (mask : Finset (Fin size))
    (tag : ℕ → ℤ) (ret : ℤ)
    (hmono : ∀ i j, i ≤ j → j < count →
      selectorFiniteMaskKey (catalog i) ≤ selectorFiniteMaskKey (catalog j))
    (hbelow : ∀ j < count, selectorFiniteMaskKey (catalog j) < selectorFiniteMaskKey mask ↔
      j < cut)
    (hret : ret = if cut < count ∧
      selectorFiniteMaskKey (catalog cut) = selectorFiniteMaskKey mask then tag cut else 0)
    (hpositive : ∀ j < count, 0 < tag j)
    (hconsistent : ∀ i < count, ∀ j < count, catalog i = catalog j → tag i = tag j) :
    (0 < ret ↔ ∃ j < count, catalog j = mask) ∧
    (ret = 0 ↔ ∀ j < count, catalog j ≠ mask) ∧
    (∀ j < count, catalog j = mask → ret = tag j) := by
  classical
  have hhit := selectorFiniteMaskCatalog_hit_iff catalog mask hmono hbelow
  by_cases h : cut < count ∧ selectorFiniteMaskKey (catalog cut) = selectorFiniteMaskKey mask
  · rw [if_pos h] at hret
    have hpos : 0 < ret := hret.symm ▸ hpositive cut h.1
    have hmask := selectorFiniteMaskKey_injective h.2
    refine ⟨?_, ?_, ?_⟩
    · exact ⟨fun _ => hhit.mp h, fun _ => hpos⟩
    · exact ⟨fun hz => (ne_of_gt hpos hz).elim,
        fun hn => (hn cut h.1 hmask).elim⟩
    · intro j hj hm
      exact hret.trans (hconsistent cut h.1 j hj (hmask.trans hm.symm))
  · rw [if_neg h] at hret
    have hmiss : ¬ ∃ j < count, catalog j = mask := fun hex => h (hhit.mpr hex)
    refine ⟨?_, ?_, ?_⟩
    · exact ⟨fun hp => (ne_of_gt hp hret).elim, fun hex => (hmiss hex).elim⟩
    · exact ⟨fun _ j hj hm => hmiss ⟨j,hj,hm⟩, fun _ => hret⟩
    · exact fun j hj hm => (hmiss ⟨j,hj,hm⟩).elim

/-- Discharge the logical lookup postcondition from its concrete RAM rows. -/
theorem selectorMaskCatalog_decode {size count cut keys payload : ℕ}
    (mem : ℕ → ℤ) (catalog : ℕ → Finset (Fin size)) (mask : Finset (Fin size))
    (target ret : ℤ) (htarget : target = selectorFiniteMaskKey mask)
    (hrows : ∀ j < count, mem (keys+j) = selectorFiniteMaskKey (catalog j))
    (hmono : ∀ i j, i ≤ j → j < count → mem (keys+i) ≤ mem (keys+j))
    (hbelow : ∀ j < count, mem (keys+j) < target ↔ j < cut)
    (hret : ret = if cut < count ∧ mem (keys+cut) = target then mem (payload+cut) else 0)
    (hpositive : ∀ j < count, 0 < mem (payload+j))
    (hconsistent : ∀ i < count, ∀ j < count,
      catalog i = catalog j → mem (payload+i) = mem (payload+j)) :
    (0 < ret ↔ ∃ j < count, catalog j = mask) ∧
    (ret = 0 ↔ ∀ j < count, catalog j ≠ mask) ∧
    (∀ j < count, catalog j = mask → ret = mem (payload+j)) := by
  classical
  apply selectorFiniteMaskCatalog_tag (cut := cut) catalog mask (fun j => mem (payload+j)) ret
  · intro i j hij hj
    rw [← hrows i (lt_of_le_of_lt hij hj), ← hrows j hj]
    exact hmono i j hij hj
  · intro j hj
    rw [← hrows j hj, ← htarget]
    exact hbelow j hj
  · by_cases hc : cut < count
    · simpa only [hrows cut hc, htarget] using hret
    · simpa [hc] using hret
  · exact hpositive
  · exact hconsistent

/-- One binary-lifting decision for a sparse sorted catalog.
The stored cursor is the number of entries known to be below the key. -/
def selectorMaskLookupStepBody : Stmt :=
  .ite (v 0 +' v 1 ≤' v 2)
    (.ite (M (v 3 +' (v 0 +' v 1 -' k 1)) <' v 4) (.set 0 (v 0 +' v 1)) .skip)
    .skip

theorem selectorMaskLookupStep_meets {lim : Limits} {P : Program}
    {d entry lo stride count ptr cut : ℕ} {target : ℤ} {μ : ℕ → ℤ}
    (hentry : P[entry]? = some selectorMaskLookupStepBody)
    (hcut : cut ≤ count) (hlo : lo ≤ cut) (hs : 0 < stride)
    (hfit : (lo+stride : ℕ) ≤ lim.word) (hcountFit : (count+1 : ℕ) ≤ lim.word)
    (hp : ptr+count ≤ lim.space)
    (hkey : ∀ j < count, |μ (ptr+j)| ≤ lim.word ∧ (μ (ptr+j) < target ↔ j < cut))
    (ht : |target| ≤ lim.word) (hw : (lim.space : ℤ) ≤ lim.word) (hone : 1 ≤ lim.word) :
    Meets lim P entry d [lo,stride,count,ptr,target] μ 35 fun ret mem =>
      ret = ((if lo+stride ≤ cut then lo+stride else lo : ℕ) : ℤ) ∧ mem = μ := by
  apply Meets.of_body hentry
  unfold selectorMaskLookupStepBody
  refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
  · intro hIn
    have hc : lo+stride ≤ count := by
      have hc' : (lo : ℤ)+stride ≤ count := by simpa [Cond.Holds,Expr.val,Op.eval,frame] using hIn
      exact_mod_cast hc' 
    have hj : lo+stride-1 < count := by omega
    obtain ⟨hword,hmatch⟩ := hkey (lo+stride-1) hj
    have hcNat : ((ptr : ℤ)+((lo : ℤ)+stride-1)).toNat = ptr+(lo+stride-1) := by omega
    refine Ends.iteLast ?_ ?_ (by light_side [hcNat]) (by light_time)
    · intro hBelow
      have hb : μ (ptr+(lo+stride-1)) < target := by
        simpa [Cond.Holds,Expr.val,Op.eval,frame,hcNat] using hBelow
      have hle := hmatch.mp hb
      have hdec : lo+stride ≤ cut := by omega
      exact Ends.setTo ((lo+stride : ℕ) : ℤ)
        ⟨by simp [setLocal,hdec],rfl⟩ (by light_side) (by light_time)
    · intro hBelow
      have hb : ¬ μ (ptr+(lo+stride-1)) < target := by
        simpa [Cond.Holds,Expr.val,Op.eval,frame,hcNat] using hBelow
      have hdec : ¬ lo+stride ≤ cut := by
        intro hh
        exact hb (hmatch.mpr (by omega))
      exact Ends.skip ⟨by simp [hdec],rfl⟩
  · intro hIn
    have hc : ¬ lo+stride ≤ count := by
      have hc' : (count : ℤ) < (lo : ℤ)+stride := by
        simpa [Cond.Holds,Expr.val,Op.eval,frame] using hIn
      exact Nat.not_le.mpr (by exact_mod_cast hc')
    have hdec : ¬ lo+stride ≤ cut := by omega
    exact Ends.skip ⟨by simp [hdec],rfl⟩

private def selectorLookupCursor (cut levels : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 =>
    let lo := selectorLookupCursor cut levels j
    let stride := 2^(levels-(j+1))
    if lo+stride ≤ cut then lo+stride else lo

private theorem selectorLookupCursor_bounds (cut levels : ℕ) (hc : cut < 2^levels) :
    ∀ j ≤ levels, selectorLookupCursor cut levels j ≤ cut ∧
      cut < selectorLookupCursor cut levels j + 2^(levels-j) := by
  intro j
  induction j with
  | zero => simp [selectorLookupCursor,hc]
  | succ j ih =>
    intro hj
    obtain ⟨hlo,hu⟩ := ih (by omega)
    have he : levels-j = (levels-(j+1))+1 := by omega
    rw [he,pow_succ] at hu
    unfold selectorLookupCursor
    dsimp only
    split <;> omega

/-- Binary-lift through a table of powers from largest to smallest. -/
def selectorMaskLookupBody (pStep : ℕ) : Stmt :=
  .for 6 (v 0) (.call pStep [v 5,M (v 4 +' (v 0 -' v 6 -' k 1)),v 1,v 2,v 3] 5) ;;
  .set 0 (v 5)

theorem selectorMaskLookup_meets {lim : Limits} {P : Program}
    {d entry pStep levels count ptr cut powers : ℕ} {target : ℤ} {μ : ℕ → ℤ}
    (hentry : P[entry]? = some (selectorMaskLookupBody pStep))
    (hstep : P[pStep]? = some selectorMaskLookupStepBody)
    (hcut : cut ≤ count) (hbits : count < 2^levels) (hLevels : (levels : ℤ) ≤ lim.word)
    (hfit : (count+2^levels : ℕ) ≤ lim.word)
    (hp : ptr+count ≤ lim.space) (hpowers : powers+levels ≤ lim.space)
    (hPow : ∀ i < levels, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hkey : ∀ j < count, |μ (ptr+j)| ≤ lim.word ∧ (μ (ptr+j) < target ↔ j < cut))
    (ht : |target| ≤ lim.word) (hw : (lim.space : ℤ) ≤ lim.word) (hone : 1 ≤ lim.word)
    (hdepth : d < lim.depth) :
    Meets lim P entry d [levels,count,ptr,target,powers] μ (70*levels+20) fun ret mem =>
      ret = (cut : ℤ) ∧ mem = μ := by
  apply Meets.of_body hentry
  unfold selectorMaskLookupBody
  let cursor := selectorLookupCursor cut levels
  let state := fun j lo => State.mk (frame [levels,count,ptr,target,powers,lo,j]) μ
  have hb := selectorLookupCursor_bounds cut levels (hcut.trans_lt hbits)
  refine Ends.next (70*levels+10) (Ends.for
    (fun j σ => σ = state j (cursor j)) levels 60 ?_ ?_ ?_ ?_ hLevels (by light_time)) (by light_time)
  · change (⟨Function.update (frame [levels,count,ptr,target,powers]) 6 0, μ⟩ : State) = state 0 0
    congr 1
    funext x
    have hfr := frame_append_zeros [↑levels,↑count,↑ptr,target,↑powers] 2
    rw [Function.update_apply]
    by_cases hx : x = 6
    · subst x
      rfl
    · simpa [state,hx] using congrFun hfr.symm x
  · rintro j σ hj _ rfl
    let i := levels-(j+1)
    let stride : ℕ := 2^i
    have hi : i < levels := by dsimp [i]; omega
    have hs : 0 < stride := by positivity
    have hle := (hb j hj.le).1
    have hpowle : stride ≤ 2^levels := Nat.pow_le_pow_right (by decide) hi.le
    have hcap : ((cursor j+stride : ℕ) : ℤ) ≤ lim.word := by
      change cursor j ≤ cut at hle
      omega
    have hcountFit : ((count+1 : ℕ) : ℤ) ≤ lim.word := by omega
    have hread := hPow i hi
    have hcast : ((powers : ℤ)+((levels : ℤ)-j-1)).toNat = powers+i := by dsimp [i]; omega
    refine Ends.callTo (selectorMaskLookupStep_meets (stride := stride) hstep hcut hle hs hcap
      hcountFit hp hkey ht hw hone) ?_ ?_ hdepth ?_
    · rintro ret mem ⟨rfl,rfl⟩
      simp [state,setLocal,update_frame_setLocal,cursor,selectorLookupCursor,i,stride]
    · have hloc : (state (j : ℤ) (cursor j : ℤ)).loc 6 = (j : ℤ) := rfl
      light_side [state,hcast,hread,stride,cursor,hloc]
    · light_time
  · rintro σ _ rfl
    have he : cursor levels = cut := by
      have h := hb levels le_rfl
      rw [Nat.sub_self,pow_zero] at h
      change cursor levels ≤ cut ∧ cut < cursor levels+1 at h
      exact Nat.le_antisymm h.1 (by omega)
    refine Ends.setTo (cut : ℤ) ⟨by simp [setLocal],rfl⟩ (by light_side [state,he]) (by light_time)
  · rintro j σ hj _ rfl
    light_side [state]

theorem selectorMaskCatalog_lowerBound (key : ℕ → ℤ) (count : ℕ) (target : ℤ)
    (hmono : ∀ i j, i ≤ j → j < count → key i ≤ key j) :
    ∃ cut ≤ count, ∀ j < count, key j < target ↔ j < cut := by
  classical
  have he : ∃ i, i = count ∨ (i < count ∧ target ≤ key i) := ⟨count,Or.inl rfl⟩
  let cut := Nat.find he
  have hc : cut ≤ count := Nat.find_min' he (Or.inl rfl)
  refine ⟨cut,hc,?_⟩
  intro j hj
  constructor
  · intro hlt
    by_contra! hn
    rcases Nat.find_spec he with h | h
    · change cut = count at h
      omega
    · exact (not_le.mpr hlt) (h.2.trans (hmono cut j hn hj))
  · intro hlt
    by_contra! hn
    exact (Nat.not_le.mpr hlt) (Nat.find_min' he (Or.inr ⟨hj,hn⟩))

/-- Find the key and return its tagged payload, or zero on a miss. -/
def selectorMaskCatalogFindBody (pLookup : ℕ) : Stmt :=
  .call pLookup [v 0,v 1,v 2,v 3,v 4] 6 ;;
  .ite (v 6 <' v 1)
    (.ite (M (v 2 +' v 6) =' v 3) (.set 0 (M (v 5 +' v 6))) (.set 0 (k 0)))
    (.set 0 (k 0))

theorem selectorMaskCatalogFind_meets {lim : Limits} {P : Program}
    {d entry pLookup pStep levels count ptr powers payload : ℕ}
    {target : ℤ} {μ : ℕ → ℤ}
    (hentry : P[entry]? = some (selectorMaskCatalogFindBody pLookup))
    (hlookup : P[pLookup]? = some (selectorMaskLookupBody pStep))
    (hstep : P[pStep]? = some selectorMaskLookupStepBody)
    (hmono : ∀ i j, i ≤ j → j < count → μ (ptr+i) ≤ μ (ptr+j))
    (hbits : count < 2^levels) (hLevels : (levels : ℤ) ≤ lim.word)
    (hfit : (count+2^levels : ℕ) ≤ lim.word)
    (hp : ptr+count ≤ lim.space) (hpay : payload+count ≤ lim.space)
    (hpowers : powers+levels ≤ lim.space)
    (hPow : ∀ i < levels, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hkey : ∀ j < count, |μ (ptr+j)| ≤ lim.word)
    (hpayload : ∀ j < count, |μ (payload+j)| ≤ lim.word)
    (ht : |target| ≤ lim.word) (hw : (lim.space : ℤ) ≤ lim.word) (hone : 1 ≤ lim.word)
    (hdepth : d+1 < lim.depth) :
    Meets lim P entry d [levels,count,ptr,target,powers,payload] μ (70*levels+65) fun ret mem =>
      mem = μ ∧ (∃ cut ≤ count, (∀ j < count, μ (ptr+j) < target ↔ j < cut) ∧
        ret = if cut < count ∧ μ (ptr+cut) = target then μ (payload+cut) else 0) := by
  obtain ⟨cut,hcut,hbelow⟩ := selectorMaskCatalog_lowerBound
    (fun j => μ (ptr+j)) count target hmono
  classical
  apply Meets.of_body hentry
  unfold selectorMaskCatalogFindBody
  refine Ends.callToThen (selectorMaskLookup_meets hlookup hstep hcut hbits hLevels hfit
    hp hpowers hPow (fun j hj => ⟨hkey j hj,hbelow j hj⟩) ht hw hone hdepth) ?_ ?_ (by omega) ?_
  · rintro _ mid ⟨rfl,hm⟩
    subst mid
    refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
    · intro htest
      have hc : cut < count := by simpa [Cond.Holds,Expr.val,frame,setLocal] using htest
      have hb := hkey cut hc
      refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
      · intro he
        have hm : μ (ptr+cut) = target := by
          simpa [Cond.Holds,Expr.val,Op.eval,frame,setLocal] using he
        have hval := hpayload cut hc
        refine Ends.setTo (μ (payload+cut)) ⟨rfl,cut,hcut,hbelow,?_⟩
          (by light_side) (by light_time)
        simp [hc,hm,setLocal]
      · intro he
        have hm : μ (ptr+cut) ≠ target := by
          simpa [Cond.Holds,Expr.val,Op.eval,frame,setLocal] using he
        exact Ends.setTo 0 ⟨rfl,cut,hcut,hbelow,by simp [hm,setLocal]⟩
          (by light_side) (by light_time)
    · intro he
      have hc : ¬ cut < count := by simpa [Cond.Holds,Expr.val,frame,setLocal] using he
      exact Ends.setTo 0 ⟨rfl,cut,hcut,hbelow,by simp [hc,setLocal]⟩
        (by light_side) (by light_time)
  · light_side
  · light_time

/-- Materialize an edited mask and pass its key directly to a sparse
catalog lookup. -/
def selectorRouteMaskCatalogBody (pKey pFind : ℕ) : Stmt :=
  .call pKey [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9] 15 ;;
  .call pFind [v 10,v 11,v 12,v 15,v 13,v 14] 0

theorem selectorRouteMaskCatalog_meets {lim : Limits} {P : Program}
    {d entry pKey pFind pLookup pStep pMask pRank pCopy pApply pEdit radices
      levels count catalog powers payload originalPtr remove add delCoords delSites insCoords insSites mask delCount insCount size : ℕ}
    {μ : ℕ → ℤ} (delCoord delSite insCoord insSite : ℕ → ℕ) (original : ℕ → Prop)
    [DecidablePred original]
    (hentry : P[entry]? = some (selectorRouteMaskCatalogBody pKey pFind))
    (hKey : P[pKey]? = some (selectorMaterializeOwnerMaskKeyBody pMask pRank))
    (hFind : P[pFind]? = some (selectorMaskCatalogFindBody pLookup))
    (hLookup : P[pLookup]? = some (selectorMaskLookupBody pStep))
    (hStep : P[pStep]? = some selectorMaskLookupStepBody)
    (hMask : P[pMask]? = some (selectorMaterializeOwnerMaskBody pCopy pApply))
    (hRank : P[pRank]? = some selectorKeyRankBody)
    (hRadices : ∀ i < size, μ (radices+i) = 2)
    (hRadicesSpace : radices+size ≤ lim.space)
    (hRadicesApart : Apart mask size radices size)
    (hCapacity : ((2^size : ℕ) : ℤ) ≤ lim.word)
    (hTwo : 2 ≤ lim.word)
    (hcopy : P[pCopy]? = some copyBody)
    (happly : P[pApply]? = some (selectorApplyOwnerEditsBody pEdit))
    (hcode : P[pEdit]? = some selectorApplyMaskEditsBody)
    (hOrig : ∀ x < size, μ (originalPtr+x) = if original x then 1 else 0)
    (hDelCoord : ∀ i < remove, μ (delCoords+i) = (delCoord i : ℤ))
    (hDelSites : ∀ i < delCount, μ (delSites+i) = (delSite i : ℤ))
    (hInsCoord : ∀ i < add, μ (insCoords+i) = (insCoord i : ℤ))
    (hInsSites : ∀ i < insCount, μ (insSites+i) = (insSite i : ℤ))
    (hdc : ∀ i < remove, delCoord i < delCount) (hds : ∀ i < delCount, delSite i < size)
    (hic : ∀ i < add, insCoord i < insCount) (his : ∀ i < insCount, insSite i < size)
    (hdcs : delCoords+remove ≤ lim.space) (hdss : delSites+delCount ≤ lim.space)
    (hics : insCoords+add ≤ lim.space) (hiss : insSites+insCount ≤ lim.space)
    (hms : mask+size ≤ lim.space) (hos : originalPtr+size ≤ lim.space)
    (hom : Apart originalPtr size mask size)
    (hmdc : Apart mask size delCoords remove) (hmds : Apart mask size delSites delCount)
    (hmic : Apart mask size insCoords add) (hmis : Apart mask size insSites insCount)
    (hw : (lim.space : ℤ) ≤ lim.word) (hone : 1 ≤ lim.word) (hdepth : d+3 < lim.depth)
    (hmono : ∀ i j, i ≤ j → j < count → μ (catalog+i) ≤ μ (catalog+j))
    (hbits : count < 2^levels) (hlevelFit : (levels : ℤ) ≤ lim.word)
    (hlookupFit : (count+2^levels : ℕ) ≤ lim.word)
    (hcat : catalog+count ≤ lim.space) (hpay : payload+count ≤ lim.space)
    (hpow : powers+levels ≤ lim.space)
    (hcatApart : Apart mask size catalog count)
    (hpayApart : Apart mask size payload count)
    (hpowApart : Apart mask size powers levels)
    (hPow : ∀ i < levels, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hcatWord : ∀ j < count, |μ (catalog+j)| ≤ lim.word)
    (hpayWord : ∀ j < count, |μ (payload+j)| ≤ lim.word) :
    let edited := fun x => (original x ∧ ¬ ∃ i < remove, x = delSite (delCoord i)) ∨
      (∃ i < add, x = insSite (insCoord i))
    let digit := fun x => if edited x then (1 : ℕ) else 0
    let key := (selectorKeyRank (fun _ => 2) digit size : ℤ)
    Meets lim P entry d
      [remove,delCoords,delSites,add,insCoords,insSites,mask,originalPtr,size,radices,
        levels,count,catalog,powers,payload] μ
      (35*(remove+add)+copyTime size+40*size+70*levels+280) fun ret mem =>
      (∀ x < size, mem (mask+x) = (digit x : ℤ)) ∧ SameOutside μ mem mask size ∧
      (∃ cut ≤ count, (∀ j < count, μ (catalog+j) < key ↔ j < cut) ∧
        ret = if cut < count ∧ μ (catalog+cut) = key then μ (payload+cut) else 0) := by
  classical
  dsimp only
  apply Meets.of_body hentry
  unfold selectorRouteMaskCatalogBody
  refine Ends.callToThen (selectorMaterializeOwnerMaskKey_meets delCoord delSite insCoord insSite original
    hKey hMask hRank hRadices hRadicesSpace hRadicesApart hCapacity hTwo
    hcopy happly hcode hOrig hDelCoord hDelSites hInsCoord hInsSites hdc hds hic his
    hdcs hdss hics hiss hms hos hom hmdc hmds hmic hmis hw hone hdepth) ?_ ?_ (by omega) ?_
  · rintro _ mid ⟨rfl,hBits,hFrame⟩
    let digit := fun x => if
      (original x ∧ ¬ ∃ i < remove, x = delSite (delCoord i)) ∨
        (∃ i < add, x = insSite (insCoord i)) then (1 : ℕ) else 0
    let key := (selectorKeyRank (fun _ => 2) digit size : ℤ)
    have hkey : |key| ≤ lim.word := by
      have hb := selectorKeyRank_lt (fun _ => 2) digit size
        (fun i _ => by unfold digit; split <;> decide)
      rw [selectorBinaryKeySpace] at hb
      change |(selectorKeyRank (fun _ => 2) digit size : ℤ)| ≤ lim.word
      rw [abs_of_nonneg (by positivity)]
      exact (by exact_mod_cast hb.le : (selectorKeyRank (fun _ => 2) digit size : ℤ) ≤
        ((2^size : ℕ) : ℤ)).trans hCapacity
    have hC (i : ℕ) (hi : i < count) : mid (catalog+i) = μ (catalog+i) :=
      hFrame _ (by unfold Apart at hcatApart; omega)
    have hP (i : ℕ) (hi : i < count) : mid (payload+i) = μ (payload+i) :=
      hFrame _ (by unfold Apart at hpayApart; omega)
    have hW (i : ℕ) (hi : i < levels) : mid (powers+i) = μ (powers+i) :=
      hFrame _ (by unfold Apart at hpowApart; omega)
    refine Ends.callTo (selectorMaskCatalogFind_meets (target := key) hFind hLookup hStep
      (fun i j hij hj => by rw [hC i (by omega),hC j hj]; exact hmono i j hij hj)
      hbits hlevelFit hlookupFit hcat hpay hpow
      (fun i hi => (hW i hi).trans (hPow i hi))
      (fun i hi => by rw [hC i hi]; exact hcatWord i hi)
      (fun i hi => by rw [hP i hi]; exact hpayWord i hi) hkey hw hone (by omega)) ?_ ?_ (by omega) ?_
    · rintro ret out ⟨rfl,cut,hcut,hbelow,hval⟩
      refine ⟨hBits,hFrame,cut,hcut,?_,?_⟩
      · intro j hj
        rw [← hC j hj]
        exact hbelow j hj
      · change ret = if cut < count ∧ μ (catalog+cut) = key then μ (payload+cut) else 0
        by_cases hc : cut < count
        · simpa only [hC cut hc,hP cut hc] using hval
        · simpa [hc] using hval
    · light_side [key,digit]
    · light_time
  · light_side
  · light_time

end APSPResearch

end

/-! ### merged from `OracleWalshScaleLowRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Scale the contiguous low numerators in place. The arguments are the
low-array base, the request count and the positive scaling factor. -/
def walshScaleLowBody : Stmt :=
  .for 3 (v 1) (.store (v 0 +' v 3) (v 2 *' M (v 0 +' v 3))) ;;
  .set 0 (k 0)

def walshScaleLowTime (len : ℕ) : ℕ := 30*len+20

theorem walshScaleLow_meets {lim : Limits} {P : Program}
    {d entry lo len factor : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some walshScaleLowBody)
    (hRegion : lo+len ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFactorPos : 0 < factor) (hFactor : (factor : ℤ) ≤ lim.word)
    (hProduct : ∀ i < len, |(factor : ℤ)*μ (lo+i)| ≤ lim.word) :
    Meets lim P entry d [lo,len,factor] μ (walshScaleLowTime len) (fun ret out =>
      ret = 0 ∧ (∀ i < len, out (lo+i) = (factor : ℤ)*μ (lo+i)) ∧
      SameOutside μ out lo len) := by
  apply Meets.of_body he
  let value : ℕ → ℤ := fun i => (factor : ℤ)*μ (lo+i)
  let Inv (i : ℕ) (mem : ℕ → ℤ) := mem = wrote μ lo value i
  have hFactorOne : (1 : ℤ) ≤ factor := by exact_mod_cast hFactorPos
  have hOne : 1 ≤ lim.word := hFactorOne.trans hFactor
  have hLen : (len : ℤ) ≤ lim.word := by omega
  unfold walshScaleLowBody walshScaleLowTime
  refine Ends.next (30*len+10) (Ends.forScratch [] Inv len 22
    (by simp [Inv,wrote_zero]) ?_ ?_ (by intros; light_side) (by simp) (by simp) hLen ?_) ?_
  · intro i loc mem hi hm
    change mem = _ at hm
    subst mem
    have hread : wrote μ lo value i (lo+i) = μ (lo+i) :=
      wrote_rest (by unfold Outside; omega)
    have hreadZ : wrote μ lo value i ((lo : ℤ)+(i : ℤ)).toNat = μ (lo+i) := by
      rw [show ((lo : ℤ)+(i : ℤ)).toNat = lo+i by omega,hread]
    have hprod : |value i| ≤ lim.word := hProduct i hi
    have hinput : |μ (lo+i)| ≤ lim.word := by
      calc
        _ = 1*|μ (lo+i)| := by simp
        _ ≤ (factor : ℤ)*|μ (lo+i)| :=
          mul_le_mul_of_nonneg_right hFactorOne (abs_nonneg _)
        _ = |value i| := by
          change (factor : ℤ)*|μ (lo+i)| = |(factor : ℤ)*μ (lo+i)|
          rw [abs_mul,abs_of_nonneg (by positivity : (0 : ℤ) ≤ factor)]
        _ ≤ _ := hprod
    have hprod' := abs_le.mp (hProduct i hi)
    have hinput' := abs_le.mp hinput
    light_store (lo+i) (value i) using value,hreadZ,hread
    exact wrote_succ
  · intro loc mem hm
    change mem = _ at hm
    subst mem
    refine Ends.setTo 0 ⟨rfl,?_,?_⟩ (by light_side) (by light_time)
    · intro i hi
      exact wrote_done (μ := μ) (dst := lo) (f := value) hi
    · exact sameOutside_wrote (μ := μ) (dst := lo) (f := value) (j := len) le_rfl
  · simp only [Expr.cost]
    omega
  · light_time

/-- The factorial form used immediately before the paired normalizer. -/
theorem walshScaleLow_factorial_meets {lim : Limits} {P : Program}
    {d entry lo len H : ℕ} {μ : ℕ → ℤ} (low : ℕ → ℤ)
    (he : P[entry]? = some walshScaleLowBody)
    (hRegion : lo+len ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFactor : (H.factorial : ℤ) ≤ lim.word)
    (hLoad : ∀ i < len, μ (lo+i) = low i)
    (hProduct : ∀ i < len, |(H.factorial : ℤ)*low i| ≤ lim.word) :
    Meets lim P entry d [lo,len,H.factorial] μ (walshScaleLowTime len) (fun ret out =>
      ret = 0 ∧ (∀ i < len, out (lo+i) = (H.factorial : ℤ)*low i) ∧
      SameOutside μ out lo len) := by
  refine (walshScaleLow_meets he hRegion hSpace (Nat.factorial_pos H) hFactor
    (fun i hi => by rw [hLoad i hi]; exact hProduct i hi)).mono le_rfl ?_
  rintro ret out ⟨hret,hout,hframe⟩
  exact ⟨hret,fun i hi => by rw [hout i hi, hLoad i hi],hframe⟩

end APSPResearch

end

/-! ### merged from `OracleWalshDenseBand` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Fill the local vector directly from contiguous native ranks, then
perform one in-place Walsh transform. There is no support array. -/
def walshDenseBandBody (pIndicator pTransform : ℕ) : Stmt :=
  .for 16 (v 13)
    (.call pIndicator [v 0 +' v 16,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11] 17 ;;
      .store (v 12 +' v 16) (v 17)) ;;
  .call pTransform [v 12,v 14,v 15] 0

def walshDenseBandTime (k indicatorTime : ℕ) : ℕ :=
  2^k*(indicatorTime+60)+walshButterflyInitTime k+30

theorem walshDenseBand_meets
    {lim : Limits} {P : Program}
    {d entry pIndicator pTransform pPow pLoop pStage pBlock
      first side n vertex residue cache modulus fr divPowers divBits tmp arena k walshPowers B indicatorTime : ℕ}
    {μ : ℕ → ℤ} (shift : ℤ) (value : ℕ → ℤ)
    (he : P[entry]? = some (walshDenseBandBody pIndicator pTransform))
    (hTransform : P[pTransform]? = some (walshButterflyInitBody pPow pLoop))
    (hPow : P[pPow]? = some powTableBody)
    (hLoop : P[pLoop]? = some (walshButterflyLoopBody pStage))
    (hStage : P[pStage]? = some (walshButterflyStageBody pBlock))
    (hBlock : P[pBlock]? = some walshButterflyBlockBody)
    (hDepth : d+3 < lim.depth) (hTwo : (2 : ℤ) ≤ lim.word)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFree : fr ≤ lim.space)
    (hFirst : ((first+2^k : ℕ) : ℤ) ≤ lim.word)
    (hArena : arena+2^k ≤ fr) (hWalshPowers : walshPowers+k ≤ fr)
    (hSep : Apart arena (2^k) walshPowers k) (hTmpSep : Outside arena (2^k) tmp)
    (hWord : ((2^k*B : ℕ) : ℤ) ≤ lim.word)
    (hValue : ∀ i < 2^k, |value i| ≤ (B : ℤ))
    (hIndicator : ∀ i < 2^k, ∀ mem,
      (∀ z < fr, Outside arena (2^k) z → z ≠ tmp → mem z = μ z) →
      Meets lim P pIndicator (d+1)
        [((first+i : ℕ) : ℤ),side,n,vertex,residue,cache,modulus,shift,fr,divPowers,divBits,tmp]
        mem indicatorTime (fun ret out => ret = value i ∧ ∀ z < fr, z ≠ tmp → out z = mem z))
    (hArgs : ∀ a ∈ ([side,n,vertex,residue,cache,modulus,shift,fr,divPowers,divBits,tmp] : List ℤ),
      |a| ≤ lim.word) :
    Meets lim P entry d
      [first,side,n,vertex,residue,cache,modulus,shift,fr,divPowers,divBits,tmp,arena,((2^k : ℕ) : ℤ),k,walshPowers]
      μ (walshDenseBandTime k indicatorTime) (fun ret mem =>
        ret = ((2^k : ℕ) : ℤ) ∧
        (∀ i : Fin (2^k), mem (arena+i.val) = walshAddressValue k value i) ∧
        Seg mem walshPowers (powList 2 k) ∧
        (∀ z < fr, Outside arena (2^k) z → Outside walshPowers k z → z ≠ tmp → mem z = μ z)) := by
  apply Meets.of_body he
  let count := 2^k
  let args : List ℤ :=
    [first,side,n,vertex,residue,cache,modulus,shift,fr,divPowers,divBits,tmp,arena,count,k,walshPowers]
  let Inv (i : ℕ) (σ : State) : Prop :=
    ∃ (scratch : ℤ) (mem : ℕ → ℤ), σ = ⟨frame (args ++ [(i : ℤ),scratch]),mem⟩ ∧
      (∀ j < i, mem (arena+j) = value j) ∧
      (∀ z < fr, Outside arena count z → z ≠ tmp → mem z = μ z)
  have hCount : (count : ℤ) ≤ lim.word := by omega
  have hB : (B : ℤ) ≤ lim.word := by
    have h : B ≤ 2^k*B := by
      have hPow : (1 : ℕ) ≤ 2^k := Nat.succ_le_of_lt (by positivity)
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right B hPow
    exact (by exact_mod_cast h : (B : ℤ) ≤ ((2^k*B : ℕ) : ℤ)).trans hWord
  have hA (a : ℤ) (ha : a ∈ ([side,n,vertex,residue,cache,modulus,shift,fr,divPowers,divBits,tmp] : List ℤ)) :
      -lim.word ≤ a ∧ a ≤ lim.word := abs_le.mp (hArgs a ha)
  have hFill :
      Ends lim P d (.for 16 (v 13)
        (.call pIndicator [v 0 +' v 16,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11] 17 ;;
          .store (v 12 +' v 16) (v 17)))
        ⟨frame args,μ⟩ (count*(indicatorTime+60)+10) (Inv count) := by
    refine Ends.for Inv count (indicatorTime+50) ?_ ?_ ?_ ?_ hCount ?_
    · refine ⟨0,μ,?_,by simp,fun _ _ _ _ => rfl⟩
      simp only [update_frame_setLocal,args,setLocal]
      exact congrArg (fun loc => State.mk loc μ)
        (frame_append_zeros (args ++ [0]) 1).symm
    · intro i σ hi _ hInv
      obtain ⟨scratch,mem,rfl,hFilled,hFrame⟩ := hInv
      have hCall := hIndicator i hi mem hFrame
      have hv := (hValue i hi).trans hB
      have hv' := abs_le.mp hv
      have hRank : ((first+i : ℕ) : ℤ) ≤ lim.word := by omega
      have hRank' : (first : ℤ) ≤ lim.word := by omega
      have hiW : (i : ℤ) ≤ lim.word := by omega
      have h1 := hA side (by simp)
      have h2 := hA n (by simp)
      have h3 := hA vertex (by simp)
      have h4 := hA residue (by simp)
      have h5 := hA cache (by simp)
      have h6 := hA modulus (by simp)
      have h7 := hA shift (by simp)
      have h8 := hA fr (by simp)
      have h9 := hA divPowers (by simp)
      have h10 := hA divBits (by simp)
      have h11 := hA tmp (by simp)
      light_call hCall using args,Nat.cast_add with ret out hPost
      obtain ⟨rfl,hKeep⟩ := hPost
      light_store (arena+i) (value i) using args,Nat.cast_add
      refine ⟨rfl,value i,Function.update out (arena+i) (value i),?_,?_,?_⟩
      · simp [args,update_frame_setLocal,setLocal,Nat.cast_add]
      · intro j hj
        by_cases heq : j=i
        · subst j
          exact Function.update_self ..
        · have hNe : arena+j ≠ tmp := by unfold Outside at hTmpSep; omega
          rw [Function.update_of_ne (by omega),hKeep _ (by omega) hNe,hFilled _ (by omega)]
      · intro z hz hf hn
        rw [Function.update_of_ne (by unfold Outside at hf; omega),hKeep z hz hn]
        exact hFrame z hz hf hn
    · exact fun _ _ h => h
    · rintro i _ _ _ ⟨scratch,mem,rfl,_,_⟩
      light_side [args]
    · simp only [Expr.cost]
      have h := Nat.mul_le_mul_left count (show 1+(indicatorTime+50)+7 ≤ indicatorTime+60 by omega)
      omega
  unfold walshDenseBandBody walshDenseBandTime
  refine Ends.pieceThen hFill ?_ (by light_time [count])
  rintro _ ⟨scratch,mem,rfl,hFilled,hFrame⟩
  have hInput (i : ℕ) (hi : i < count) : |mem (arena+i)| ≤ (B : ℤ) := by
    rw [hFilled i hi]
    exact hValue i hi
  have hTransformRun := walshTransform_meets (d := d+1) hTransform hPow hLoop hStage hBlock
    (by omega) hTwo hSpace (hArena.trans hFree) (hWalshPowers.trans hFree) hSep hWord hInput
  refine Ends.callTo hTransformRun ?_ (by light_side [args]) (by omega) (by light_time [count])
  rintro ret out ⟨hRet,hWalsh,hTable,hKeep⟩
  refine ⟨hRet,?_,hTable,fun z hz ha hp ht => (hKeep z ⟨ha,hp⟩).trans (hFrame z hz ha ht)⟩
  intro i
  change out (arena+i.val) = _
  rw [hWalsh i]
  unfold walshAddressValue
  congr 2
  funext a
  exact hFilled _ (walshWordIndex k a).isLt

end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1bStatus` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true
/-!
# H2 / Q3, bank fill F1b `dict`: status of the L1b files (comment only)

Prefix `h2q3k1l` / `h2q3k1bl`; files `FrontierH2_Q3_DictBankL1b*.lean`.

## Done (sorry-free)

* `h2Q3K1b_sweep_done` (`SwSpec`), built with bq.sh. Chain: `SwLib`, `SwNum`, `SwCode`, `SwRun`,
  `SwPow`, `SwHalf`, `SwAd` (library and its pieces), `SwAdOk` (adapter prefix is `smOk`),
  `SwAdRun` (adapter `IMeets` from the prefix and the two entry calls), `SwAdSw` (register
  values equal the legacy sweep arguments; generic `h2q3k1l_ad_sweep`), `SwClk` (clock
  `c = 20000`), `Rec` (the record facts F1b reads), `SwSpec` (restriction to
  `h2Q3KLim lim (w+ColWs)`, `H2Q3KSub` with `len = 58`, `ent = ![56]`).
* `h2Q3K1b_top_done` (`Top`, with `Tail`): `c = cs+cw+300`; two calls and the copy loop;
  values through `h2q3k1b_dictVal`, `h2Q3KT_leaf_done`, `selectorHighDictionaryPhysicalCanonicalValue`.

## Seed progress (granular IMeets route; files `FrontierH2_Q3_DictBankL1bSd*.lean`, prefix `h2q3k1bs_`)

Built, sorry-free pieces (the monolithic legacy chain is NOT used: its `hPhysical` ranges over
arbitrary memory and it gives no frame above `fr`):
* `SdRead`: `h2q3k1bs_readjob`, `IMeets` of `walshWeightedReadJobBody` from an `IMeets` of the reader.
* `SdLeaf`: `h2q3k1bs_powers/desc/rows/map`, reader-free procedures via `IMeets.of_meets` at
  `h2Q3KLim lim top` + `h2Q3K_imeets_restrict` (post includes upper frame `top <= z -> mu' z = mu z`).
* `SdScat`: `h2q3k1bs_scatter`, the scatter loop (fill, then per-row readjob) as `IMeets`; the
  reader is given per row as `hRd` (frame outside `[fr, fr+RW)`).
* `SdSeq`: `h2q3k1bs_two`, two consecutive calls (second writes local 0).
* `SdBridge`: `h2q3k1bs_reader`, `H2Q3KOperOK` -> reader `IMeets` at descriptor words of row `i`.
* `SdChain`: layout `SdLay` and stage relations `SdPow/SdDesc/SdRows/SdMap/SdScat`.

* `SdCanon`: `h2q3k1bs_canon` (scatter with canonical stage-zero values).
* `SdProg`: `SdProg` (21 procedure indices) and `SdInst P s` (bodies installed).
* `SdMapped`: `h2q3k1bs_vargs`, `h2q3k1bs_call2` (two calls with local args; `mapped` unused).
* `SdPost`: `SdPostM`, `SdPostF` (postconditions).
* Spine (all sorry-free; compiled with lc.sh, bq of StW requested):
  `SdStM` (map + canon scatter, reader through the bridge), `SdStR` (rows + mapped), `SdStP`
  (descriptors + raw), `SdStW` (powers + prepared) = **`h2q3k1bs_stW`**: IMeets of the legacy entry
  `s.ent` on the 21 args `[L, ra^L, rb^L, pa, pb, ra, rb, fr, pw, bits, dig, dst, cap, cnt, rc, mp,
  L+L, locbit, run, ctx, bl]`, concluding `SdPostF` (values at `dst`, frame `z < pa ∨ top ≤ z`,
  live growth, span). Layout chain: `tb ≤ pa`, `pa+L ≤ pb`, `pb+L ≤ pw`, `pw+bl ≤ dst`,
  `dst+cap ≤ rc`, `rc+7*12^L ≤ mp`, `mp+12^L ≤ dig`, `dig+(L+L)*12^L ≤ fr`, `fr+ReadWs ≤ top`.
  Needs depth `d+18`.

DONE (this stage): **`h2Q3K1b_seed_done`** in `SdSpec` (c = 200000, library of 23 bodies at base
`A.seed-21`, entry `![21]`). Remaining files: `SdDescW` (legacy descriptors lemma with `ctx` only
word-sized, the spec gives no `ctx <= space`; threaded through Leaf/StM/StR/StP/StW), `SdNum`
(word facts, `Emod.Pre`), `SdGeom` (header layout `Ta,Tb,Pa,Pb,Pw,Dst,Rc,Mp,Dig,Fr`), `SdAd`/`SdAdOk`
(adapter Sm program, registers, memory, `smOk`), `SdAdRun` (adapter `IMeets` from `smIEnds`),
`SdLib` (`h2q3k1sLib`, `SdInst`), `SdAdSd` (`h2q3k1s_ad_seed`, generic layout), `SdClk` (clock),
`SdSpec`. Axioms: the only `sorryAx` is the stub `h2Q3K_imeets_restrict` (the sweep has the same
dependency); a `_final` assembly must use `h2Q3K_imeets_restrict_final` (LFinal) in `SdLeaf` copies.

## Not done: `h2Q3K1b_seed` (no stub was found false)

The adapter body is small (read `S` and `count`, lay out the header, one call). The cost is the
callee. The legacy `selectorHighDictionarySeedPhysicalPipeline_meets` is in `Meets` form, but an
`IMeets` also needs an initialized run (`OracleNativeInitializedExec`) for each procedure. The legacy
initialized chain (`OracleLightHighDictionarySeedBuffers.lean`:
`oracleLightHighDictionaryPoweredSeedPipeline_initialized`, `..SeedScatter_initialized`,
`seedScatterLoop_initialized`, `..ReadJob_initialized`) takes a per-`Exec` reader hypothesis
`hPhysical` over every `mem`. `H2Q3KOperOK` does not give that directly. Plan:

1. Bridge lemma: from `H2Q3KOperOK` at `ctx, top = oc+ColWs`, derive `hPhysical`. The memory at
   the read agrees with `μ₀` below `top` because the seed writes only at or above `w`
   (`oc+ColWs ≤ w`) and every reader keeps outside `[fr, fr+ReadWs)`. Use `Exec` determinism to
   match the given `Exec` with the `IMeets` run, with `r := live`.
2. Reader-free procedures (powers, descriptors, records, raw rows, map): `IMeets.of_meets` with
   the existing `_initialized` lemmas.
3. Backing `[(0, w)]`; arena layer 0 at `h2q3k1bArena w S`.
-/

end

-- ported by pkg/scripts/port.py

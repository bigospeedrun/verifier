module

public import Mathlib.Data.Bool.Count
public import Mathlib.Data.List.Iterate
public import Submission.M10
public import Submission.M11
public import Submission.M17
public import Submission.M20
public import Submission.M21
public import Submission.M22
public import Submission.M23
public import Submission.M29
public import Submission.M9
set_option autoImplicit true
set_option maxHeartbeats 800000


/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/

section

/-!
# The shared stage with pruned encodings, as Section 4 uses it

The shared stage of Section 4 (`Sec2.SharedReadyP`) writes the encodings only at the leaves with at
most m nines, the retained leaves; the other cells of the encoding areas hold whatever was there.
The routines of Section 4 are handed what the memory holds (`memEnc`, which is a segment of the
memory by definition, `seg_memEnc`), and this agrees with the true encodings at the retained leaves
(`memEnc_eq`), which are the only ones that the data structure reads (`Spec.RetAgree`).

* The number of nines of the code of a leaf is the number of its digits 9 (`ninesIdx_ofDigitList`).
* `SharedReadyP` depends only on the cells of the shared block, without cell 31 of the directory
  (`SharedReadyP.congr`, `SharedReadyP.of_agree`), as `SharedReady` does.
-/

@[expose] public section

namespace Light.Sec2

open ThreeSumApsp ThreeSumApsp.Spec

/-! ## Nines of a code -/

/-- A first digit d in front of the list l. -/
theorem ofDigitList_ten_cons (d : ℕ) (l : List ℕ) :
    ofDigitList 10 (d :: l) = d * 10 ^ l.length + ofDigitList 10 l := by
  induction l using List.reverseRecOn with
  | nil => simp [ofDigitList]
  | append_singleton l x ih =>
    rw [← List.cons_append, ofDigitList_append_singleton, ofDigitList_append_singleton, ih,
      List.length_append, List.length_singleton, pow_succ]
    ring

/-- The number of nines among the L digits of the code of a list of L digits is the number of its
digits 9. -/
theorem ninesIdx_ofDigitList (l : List ℕ) (hd : ∀ d ∈ l, d < 10) :
    ninesIdx l.length (ofDigitList 10 l) = l.count 9 := by
  induction l with
  | nil => simp [ninesIdx]
  | cons d l ih =>
    have hd' := hd d (by simp)
    have hlt := ofDigitList_lt l fun x hx => hd x (by simp [hx])
    have hpos : 0 < 10 ^ l.length := Nat.pos_of_ne_zero (by positivity)
    have hdiv : (d * 10 ^ l.length + ofDigitList 10 l) / 10 ^ l.length = d := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt, Nat.zero_add]
    have hmod : (d * 10 ^ l.length + ofDigitList 10 l) % 10 ^ l.length = ofDigitList 10 l := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
    rw [List.length_cons, ninesIdx, ofDigitList_ten_cons, hdiv, hmod,
      ih fun x hx => hd x (by simp [hx]), List.count_cons]
    by_cases h9 : d = 9 <;> simp [h9, Nat.add_comm]

/-- The number of nines of the code of a leaf. -/
theorem ninesIdx_codeT {L : ℕ} (τ : Leaf L) : ninesIdx L (codeT τ) = (digitsT τ).count 9 := by
  have h := ninesIdx_ofDigitList (digitsT τ) (digitsT_lt τ)
  rwa [length_digitsT, ofDigitList_digitsT] at h

/-! ## Pruned segments -/

/-- A pruned segment stays where it is if its cells do not change. -/
theorem RetSeg.congr {L r : ℕ} {μ μ' : ℕ → ℤ} {a : ℕ} {l : List ℤ} (h : RetSeg L r μ a l)
    (he : ∀ i < l.length, μ' (a + i) = μ (a + i)) : RetSeg L r μ' a l :=
  fun i hi h9 => (he i hi).trans (h i hi h9)

/-- A pruned segment of an encoding holds its number at a leaf with at most r symbols P₀. -/
theorem RetSeg.read {L r : ℕ} {μ : ℕ → ℤ} {a : ℕ} {enc : Leaf L → ℤ}
    (h : RetSeg L r μ a (arrT enc)) (τ : Leaf L) (hτ : (digitsT τ).count 9 ≤ r) :
    μ (a + codeT τ) = enc τ := by
  rw [h (codeT τ) (by rw [length_arrT]; exact codeT_lt τ) (by rwa [ninesIdx_codeT]), getD_arrT]

/-! ## What the shared stage leaves behind -/

variable {p : Par} {hmL : p.m ≤ p.L} {aX aY b0 : ℕ}
  {X : Matrix (Fin p.N) (Fin (ThreeSumApsp.D p.m)) ℤ}
  {Y : Matrix (Fin (ThreeSumApsp.D p.m)) (Fin p.N) ℤ} {μ μ' : ℕ → ℤ}

/-- Cell j of the directory, with the address in the form in which the evaluation of mem[b0 + j]
meets it. -/
theorem SharedReadyP.dir_read (h : SharedReadyP p hmL aX aY b0 X Y μ) {j : ℕ} (hj : j < 31) :
    μ ((b0 : ℤ) + j).toNat = ((dirList p aX aY b0).getD j 0 : ℕ) := by
  rw [toNat_natCast_add_natCast]
  exact h.dir.read (by simpa [dirList] using hj)

/-- What the shared stage leaves behind is kept by a memory that agrees on the cells of the shared
block, but for cell 31 of the directory, which the shared stage does not use. -/
theorem SharedReadyP.congr (h : SharedReadyP p hmL aX aY b0 X Y μ)
    (hag : ∀ a, b0 ≤ a → a < p.sharedEnd b0 → a ≠ b0 + 31 → μ' a = μ a) :
    SharedReadyP p hmL aX aY b0 X Y μ' := by
  have hplaces := p.places b0
  have tb : SharedTables p b0 μ' :=
    h.toSharedTables.congr fun x hlo hx => hag x (by omega) (by omega) (by omega)
  have henc : ∀ {a β i : ℕ}, p.aENCA b0 ≤ a → a + p.nB * p.T ≤ p.sharedEnd b0 → β < p.nB →
      i < p.T → μ' (a + β * p.T + i) = μ (a + β * p.T + i) := fun ha hend hβ hi => by
    have := Nat.mul_add_lt_mul hβ hi
    exact hag _ (by omega) (by omega) (by omega)
  refine
    { tb with
      dir := h.dir.congr fun i hi => ?_
      encA := fun β hβ => (h.encA β hβ).congr fun i hi =>
        henc le_rfl (by omega) hβ (by rwa [Spec.length_arrT] at hi)
      encB := fun β hβ => (h.encB β hβ).congr fun i hi =>
        henc (by omega) (by omega) hβ (by rwa [Spec.length_arrT] at hi) }
  simp only [dirList, List.length_map, List.length_cons, List.length_nil] at hi
  simp only [Par.aDIR]
  exact hag _ (by omega) (by omega) (by omega)

/-- What the shared stage leaves behind is kept by a memory that agrees on all cells below the end
of the shared block, but for cell 31 of the directory. -/
theorem SharedReadyP.of_agree (h : SharedReadyP p hmL aX aY b0 X Y μ)
    (hag : ∀ a, a < p.sharedEnd b0 → a ≠ b0 + 31 → μ' a = μ a) :
    SharedReadyP p hmL aX aY b0 X Y μ' :=
  h.congr fun a _ => hag a

end Light.Sec2

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

/-! ## The encodings that the routines are handed -/

/-- The cells from a, read as an array on the leaves of depth L: what the memory holds where an
encoding should be. -/
def memEnc (μ : ℕ → ℤ) (a L : ℕ) : Leaf L → ℤ := fun τ => μ (a + codeT τ)

/-- The memory holds this array. -/
theorem seg_memEnc (μ : ℕ → ℤ) (a L : ℕ) : Seg μ a (arrT (memEnc μ a L)) := by
  intro i hi
  have hi' : i < 10 ^ L := by rwa [length_arrT] at hi
  rw [← List.getD_eq_getElem _ 0 hi, arrT, getD_arrStr_of_lt termEquiv _ hi', memEnc]
  exact congrArg (fun j => μ (a + j)) (codeStr_decodeStr termEquiv hi').symm

/-- If the memory holds a pruned segment of an encoding, the array agrees with the encoding at the
leaves with at most r symbols P₀. -/
theorem memEnc_eq {L r : ℕ} {μ : ℕ → ℤ} {a : ℕ} {enc : Leaf L → ℤ}
    (h : Sec2.RetSeg L r μ a (arrT enc)) (τ : Leaf L) (hτ : (digitsT τ).count 9 ≤ r) :
    memEnc μ a L τ = enc τ :=
  h.read τ hτ

end Light.Sec4

end
end

section

/-!
# Theorem 30 in the light language: the memory map and the invariant of the data structure

The data structure occupies one block of the memory, from a base address b0 on. First comes the
shared block of Section 2 (directory, tables, the encodings of all bands, written by the pruned
shared stage only at the leaves with at most m nines), and behind it the areas of Section 4:

    WD (L) | CUR (L) | BOX (L) | SS (m) | FP (1) | ROOTS (nB²) | TR (cap)

WD holds the digits of the output string of a query; CUR, BOX and SS are scratch strings; FP holds
the length of the trie array; ROOTS holds the roots of the tries, that of tile (β, β') in the cell
β nB + β'; TR is the trie area. Cell 31 of the directory holds t. `Areas` says where the tables that
the routines of Section 4 read and the areas of Section 4 lie, and `areas` proves it.

Two routines know this map: preCore(L, m, t, N, D, aX, aY, b0) builds the block from the matrices at
aX and aY, which lie below b0, and queryAt(I, J, b0) answers a query from it. They are relocatable,
so that Theorem 30, its offline form and Corollary 26 use the same two routines. The main procedures
of Theorem 30's programs only read the sizes from the input and compute the addresses. For Corollary
26 a routine of its own stands in between: it finds m and, from the threshold of the proof on, L and
t, writes padded copies of the matrices, and runs `preCore` on them.

Section 4.3: "Our data structure consists of three components: the list of the K₀² subsets Q
assigned to the block products of a tile […], the encodings of all row bands and all column bands,
and for every tile, the values of all its boxes". In the invariant DSReady the field shared holds
the first two, and the fields roots and trie hold the third: "for each tile we store its boxes, with
their values, in a standard trie on their strings of L symbols". The tries of all tiles lie in one
array (trie), and the table roots has the root of the trie of each tile. The invariant depends only
on the cells from b0 on, without the scratch strings (`DSReady.congr`).

The routines are handed the encodings as the memory holds them (`memRow`, `memCol`). These agree
with the true encodings at the leaves with at most m nines (`memRow_eq`, `memCol_eq`), the only
ones that the data structure reads, so they give the same tries (`allTries_mem_eq`).
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

/-! ## The map -/

/-- The digits of the output string of a query: L cells. -/
def aWD (p : Sec2.Par) (b0 : ℕ) : ℕ := p.sharedEnd b0
/-- Scratch of the preprocessing, the current leaf: L cells. -/
def aCUR (p : Sec2.Par) (b0 : ℕ) : ℕ := aWD p b0 + p.L
/-- Scratch, the current box: L cells. -/
def aBOX (p : Sec2.Par) (b0 : ℕ) : ℕ := aCUR p b0 + p.L
/-- Scratch of a query, the current string on the levels of Q: m cells. -/
def aSS (p : Sec2.Par) (b0 : ℕ) : ℕ := aBOX p b0 + p.L
/-- The cell that holds the length of the trie array. -/
def aFP (p : Sec2.Par) (b0 : ℕ) : ℕ := aSS p b0 + p.m
/-- The roots of the tries: one cell for each tile. -/
def aROOTS (p : Sec2.Par) (b0 : ℕ) : ℕ := aFP p b0 + 1
/-- The trie area. -/
def aTR (p : Sec2.Par) (b0 : ℕ) : ℕ := aROOTS p b0 + p.nB * p.nB
/-- The capacity of the trie area (`Spec.length_allTries_le`). -/
def trieCap (p : Sec2.Par) (t : ℕ) : ℕ :=
  1 + p.nB * p.nB * (11 * (1 + p.L * (boxes p.L p.m t).card))
/-- The first address behind the block (one cell is left unused, so that every address of the block
is strictly below it). -/
def top (p : Sec2.Par) (t b0 : ℕ) : ℕ := aTR p b0 + trieCap p t + 1

/-! ## Where the areas lie -/

/-- What the routines of Section 4 need of the map: the tables that they read lie one behind the
other between the directory and WD, and the areas of Section 4 behind WD. -/
structure Areas (p : Sec2.Par) (t b0 : ℕ) : Prop where
  dir : b0 + 32 ≤ p.aMASK b0
  mask : p.aMASK b0 + p.KK * p.L = p.aBAND b0
  band : p.aBAND b0 + p.N = p.aBLOCK b0
  block : p.aBLOCK b0 + p.N = p.aDIG3 b0
  dig3 : p.aDIG3 b0 + p.N * p.Lo ≤ p.aENCA b0
  enca : p.aENCA b0 + p.nB * p.T = p.aENCB b0
  encb : p.aENCB b0 + p.nB * p.T ≤ aWD p b0
  cur : aCUR p b0 = aWD p b0 + p.L
  box : aBOX p b0 = aWD p b0 + 2 * p.L
  ss : aSS p b0 = aWD p b0 + 3 * p.L
  fp : aFP p b0 = aWD p b0 + 3 * p.L + p.m
  roots : aROOTS p b0 = aWD p b0 + 3 * p.L + p.m + 1
  tr : aTR p b0 = aROOTS p b0 + p.nB * p.nB
  top : top p t b0 = aTR p b0 + trieCap p t + 1

/-- The tables and the areas lie as Areas says. -/
theorem areas (p : Sec2.Par) (t b0 : ℕ) : Areas p t b0 := by
  have hplaces := p.places b0
  have hWD : aWD p b0 = p.sharedEnd b0 := rfl
  have hCUR : aCUR p b0 = aWD p b0 + p.L := rfl
  have hBOX : aBOX p b0 = aCUR p b0 + p.L := rfl
  have hSS : aSS p b0 = aBOX p b0 + p.L := rfl
  have hFP : aFP p b0 = aSS p b0 + p.m := rfl
  have hROOTS : aROOTS p b0 = aFP p b0 + 1 := rfl
  have hTR : aTR p b0 = aROOTS p b0 + p.nB * p.nB := rfl
  have hTOP : top p t b0 = aTR p b0 + trieCap p t + 1 := rfl
  constructor <;> omega

/-- The directory lies before the areas of Section 4. -/
theorem wd_ge (p : Sec2.Par) (b0 : ℕ) : b0 + 32 ≤ aWD p b0 := by
  obtain ⟨⟩ := areas p 0 b0
  omega

/-- The shared block ends behind its base address. -/
theorem base_le_sharedEnd (p : Sec2.Par) (b0 : ℕ) : b0 ≤ p.sharedEnd b0 :=
  (Nat.le_add_right b0 32).trans (wd_ge p b0)

/-- The block holds more than its directory. -/
theorem base_add_lt_top (p : Sec2.Par) (t b0 : ℕ) : b0 + 32 < top p t b0 := by
  obtain ⟨⟩ := areas p t b0
  omega

/-- The block is not empty. -/
theorem base_lt_top (p : Sec2.Par) (t b0 : ℕ) : b0 < top p t b0 :=
  (Nat.le_add_right b0 32).trans_lt (base_add_lt_top p t b0)

/-- The block ends behind its base address. -/
theorem base_le_top (p : Sec2.Par) (t b0 : ℕ) : b0 ≤ top p t b0 := (base_lt_top p t b0).le

/-- The scratch strings of a query lie in the block. -/
theorem scratch_in_block (p : Sec2.Par) (t b0 : ℕ) :
    b0 ≤ aWD p b0 ∧ aWD p b0 + (3 * p.L + p.m) ≤ top p t b0 := by
  obtain ⟨⟩ := areas p t b0
  omega

/-! ## The directory -/

namespace Dir

/-- The cells of the directory, the first 32 cells of the block, that the routines of Section 4 use.
They hold L, m, L - m, K₀, nB, 10^L, the addresses of the tables MASK, BAND, BLOCK, DIG3 and of the
encodings ENCA, ENCB, the end of the shared block (which is the address of WD), and t. All but the
last are written by the shared stage. -/
abbrev levels : ℕ := 0
@[inherit_doc levels] abbrev inner : ℕ := 1
@[inherit_doc levels] abbrev outer : ℕ := 4
@[inherit_doc levels] abbrev blocks : ℕ := 7
@[inherit_doc levels] abbrev bands : ℕ := 9
@[inherit_doc levels] abbrev leaves : ℕ := 10
@[inherit_doc levels] abbrev mask : ℕ := 21
@[inherit_doc levels] abbrev band : ℕ := 22
@[inherit_doc levels] abbrev block : ℕ := 23
@[inherit_doc levels] abbrev digits : ℕ := 24
@[inherit_doc levels] abbrev encA : ℕ := 26
@[inherit_doc levels] abbrev encB : ℕ := 27
@[inherit_doc levels] abbrev sharedEnd : ℕ := 30
@[inherit_doc levels] abbrev switch : ℕ := 31

end Dir

/-! ## The invariant -/

/-- The encoding of the row band β. -/
def encRow (p : Sec2.Par) (hmL : p.m ≤ p.L) (X : Matrix (Fin p.N) (Fin (D p.m)) ℤ)
    (β : ℕ) : Leaf p.L → ℤ :=
  encodingL (bandArrayL (stdLayout hmL) X β)

/-- The encoding of the column band β. -/
def encCol (p : Sec2.Par) (hmL : p.m ≤ p.L) (Y : Matrix (Fin (D p.m)) (Fin p.N) ℤ)
    (β : ℕ) : Leaf p.L → ℤ :=
  encodingR (bandArrayR (stdLayout hmL) Y β)

/-- The tries of all tiles, and their roots. -/
def dsTries (p : Sec2.Par) (t : ℕ) (hmL : p.m ≤ p.L) (X : Matrix (Fin p.N) (Fin (D p.m)) ℤ)
    (Y : Matrix (Fin (D p.m)) (Fin p.N) ℤ) :
    TrieStore :=
  allTries p.L p.m t (tileList p.nB (encRow p hmL X) (encCol p hmL Y))

/-- **The block from b0 on holds the data structure for X and Y.** The preprocessing establishes
this, and every query needs it and keeps it. -/
structure DSReady (p : Sec2.Par) (t : ℕ) (hmL : p.m ≤ p.L) (aX aY b0 : ℕ)
    (X : Matrix (Fin p.N) (Fin (D p.m)) ℤ)
    (Y : Matrix (Fin (D p.m)) (Fin p.N) ℤ) (μ : ℕ → ℤ) : Prop where
  shared : Sec2.SharedReadyP p hmL aX aY b0 X Y μ
  cellT : μ (b0 + 31) = t
  roots : SegN μ (aROOTS p b0) (dsTries p t hmL X Y).roots
  trie : Seg μ (aTR p b0) (dsTries p t hmL X Y).cells

/-- What the memory holds where the encoding of the row band β should be. -/
def memRow (p : Sec2.Par) (b0 : ℕ) (μ : ℕ → ℤ) (β : ℕ) : Leaf p.L → ℤ :=
  memEnc μ (p.aENCA b0 + β * p.T) p.L

/-- What the memory holds where the encoding of the column band β should be. -/
def memCol (p : Sec2.Par) (b0 : ℕ) (μ : ℕ → ℤ) (β : ℕ) : Leaf p.L → ℤ :=
  memEnc μ (p.aENCB b0 + β * p.T) p.L

section

variable {p : Sec2.Par} {t : ℕ} {hmL : p.m ≤ p.L} {aX aY b0 : ℕ}
  {X : Matrix (Fin p.N) (Fin (D p.m)) ℤ} {Y : Matrix (Fin (D p.m)) (Fin p.N) ℤ} {μ μ' : ℕ → ℤ}

/-- After the shared stage the memory holds the encoding of a row band at the leaves with at most m
symbols P₀. -/
theorem memRow_eq (h : Sec2.SharedReadyP p hmL aX aY b0 X Y μ) {β : ℕ} (hβ : β < p.nB)
    (τ : Leaf p.L) (hτ : (digitsT τ).count 9 ≤ p.m) : memRow p b0 μ β τ = encRow p hmL X β τ :=
  memEnc_eq (h.encA β hβ) τ hτ

/-- The same for a column band. -/
theorem memCol_eq (h : Sec2.SharedReadyP p hmL aX aY b0 X Y μ) {β : ℕ} (hβ : β < p.nB)
    (τ : Leaf p.L) (hτ : (digitsT τ).count 9 ≤ p.m) : memCol p b0 μ β τ = encCol p hmL Y β τ :=
  memEnc_eq (h.encB β hβ) τ hτ

/-- The tries built from the encodings as the memory holds them are the tries of the data
structure. -/
theorem allTries_mem_eq (h : Sec2.SharedReadyP p hmL aX aY b0 X Y μ) :
    allTries p.L p.m t (tileList p.nB (memRow p b0 μ) (memCol p b0 μ)) = dsTries p t hmL X Y :=
  allTries_tileList_congr t p.nB (fun _ hβ τ hτ => memRow_eq h hβ τ hτ)
    (fun _ hβ τ hτ => memCol_eq h hβ τ hτ)

/-- The invariant depends only on the cells from b0 on, without the scratch strings WD, CUR, BOX,
SS. -/
theorem DSReady.congr (h : DSReady p t hmL aX aY b0 X Y μ)
    (he : ∀ a, b0 ≤ a → Outside (aWD p b0) (3 * p.L + p.m) a → μ' a = μ a) :
    DSReady p t hmL aX aY b0 X Y μ' := by
  have hend : p.sharedEnd b0 = aWD p b0 := rfl
  obtain ⟨⟩ := areas p t b0
  exact ⟨h.shared.congr fun a ha hlt _ => he a ha (by omega),
    by rw [he _ (by omega) (by omega)]; exact h.cellT,
    h.roots.congr fun i _ => he _ (by omega) (by omega),
    h.trie.congr fun i _ => he _ (by omega) (by omega)⟩

/-- A memory that differs from one that holds the data structure only on the scratch strings WD,
CUR, BOX, SS holds it too. -/
theorem DSReady.of_same (h : DSReady p t hmL aX aY b0 X Y μ)
    (hs : SameOutside μ μ' (aWD p b0) (3 * p.L + p.m)) : DSReady p t hmL aX aY b0 X Y μ' :=
  h.congr fun a _ ha => hs a ha

/-- The invariant of the data structure only depends on the cells from b0 on. -/
theorem dsReady_congr (h : DSReady p t hmL aX aY b0 X Y μ) (he : ∀ a, b0 ≤ a → μ' a = μ a) :
    DSReady p t hmL aX aY b0 X Y μ' :=
  h.congr fun a ha _ => he a ha

end

/-- The limits that the two routines need: U bounds the entries of X and Y. -/
structure Lim30 (lim : Limits) (p : Sec2.Par) (t b0 : ℕ) (U : ℤ) : Prop where
  std : Std lim
  space : top p t b0 ≤ lim.space
  /-- Every value and every partial sum fits in a word. -/
  value : 10 ^ p.m * ((7 ^ p.L * U) * (7 ^ p.L * U)) ≤ lim.word
  /-- The shared stage can compute the encodings. -/
  enc : 7 ^ (p.L + 1) * U ≤ lim.word
  /-- The shared stage can compute the table of the powers of 10. -/
  pow : ((10 ^ (p.L + 1) : ℕ) : ℤ) ≤ lim.word

/-! ## The two routines that know the map -/

/-- The numbers of the two routines. -/
abbrev Proc.preCore : ℕ := 54
@[inherit_doc Proc.preCore] abbrev Proc.queryAt : ℕ := 55

/-- The time of `queryAt`. -/
def tQueryAt (L m t : ℕ) : ℕ := tOutDigits L + tQueryCore L m t + 400

/-- The time of `preCore`; c is the constant of the shared stage (`Sec2.SharedSpecP`). -/
def tPreCore (c : ℕ) (p : Sec2.Par) (t : ℕ) : ℕ :=
  c * Sec2.sharedShapeP p + tAllTiles p.L p.m t p.nB + 300

/-- queryAt(I, J, b0) returns (XY)[I, J] from the block at b0, of which it changes only cells of the
scratch strings WD to SS. -/
def QueryAtSpec (lim : Limits) (P : Program) : Prop :=
  ∀ (p : Sec2.Par) (t : ℕ) (hmL : p.m ≤ p.L) (aX aY b0 : ℕ) (X : Matrix (Fin p.N) (Fin (D p.m)) ℤ)
    (Y : Matrix (Fin (D p.m)) (Fin p.N) ℤ) (U : ℤ) (μ : ℕ → ℤ) (I J : Fin p.N),
    t ≤ p.m → Lim30 lim p t b0 U → (∀ i j, |X i j| ≤ U) → (∀ i j, |Y i j| ≤ U) →
    DSReady p t hmL aX aY b0 X Y μ →
    ∀ d, d + 2 ≤ lim.depth →
    Meets lim P Proc.queryAt d [(I : ℕ), (J : ℕ), b0] μ (tQueryAt p.L p.m t) fun r μ' =>
      r = (X * Y) I J ∧ DSReady p t hmL aX aY b0 X Y μ' ∧
        SameOutside μ μ' (aWD p b0) (3 * p.L + p.m)

/-- preCore(L, m, t, N, D, aX, aY, b0) builds the data structure for the matrices at aX and aY in
the block from b0 on. Nothing is assumed about the content of the block. -/
def PreCoreSpec (lim : Limits) (P : Program) (c : ℕ) : Prop :=
  ∀ (p : Sec2.Par) (t : ℕ) (hmL : p.m ≤ p.L) (aX aY b0 : ℕ) (X : Matrix (Fin p.N) (Fin (D p.m)) ℤ)
    (Y : Matrix (Fin (D p.m)) (Fin p.N) ℤ) (U : ℤ) (μ : ℕ → ℤ),
    t ≤ p.m → Lim30 lim p t b0 U → (∀ i j, |X i j| ≤ U) → (∀ i j, |Y i j| ≤ U) →
    MatAt μ aX X → MatAt μ aY Y → aX + p.N * p.D ≤ b0 → aY + p.D * p.N ≤ b0 →
    ∀ d, d + (p.L + 6) ≤ lim.depth →
    Meets lim P Proc.preCore d [p.L, p.m, t, p.N, p.D, aX, aY, b0] μ
      (tPreCore c p t) fun _ μ' =>
      DSReady p t hmL aX aY b0 X Y μ' ∧ SameOutside μ μ' b0 (top p t b0 - b0)

end Light.Sec4

end
end

section

/-!
# Corollaries 26 and 31 in the light language: m, the places of the padded matrices, the query

m = ⌈log₄ D⌉ (`logFour`), the places of the padded matrices and of the block of Theorem 30 behind
the free pointer (`paddedXAt`, `paddedYAt`, `blockAt`), the text of the query, and the bounds on the
entries of the padded matrices. The text of the query serves all rational parameters; its
specification is `QuerySpec31`, proved in `query31_meets`.
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

/-! ## Parameters and map -/

/-- m = ⌈log₄ D⌉. -/
def logFour (D₀ : ℕ) : ℕ := Nat.clog 4 D₀
/-- The address of the padded X. -/
def paddedXAt (fr : ℕ) : ℕ := fr + 3
/-- The address of the padded Y. -/
def paddedYAt (N D₀ fr : ℕ) : ℕ := fr + 3 + N * D (logFour D₀)
/-- The base address of the block of Theorem 30. -/
def blockAt (N D₀ fr : ℕ) : ℕ := fr + 3 + N * D (logFour D₀) + N * D (logFour D₀)
/-! ## The query -/

namespace Query31

/-- The locals of query31 are its arguments I, J, N, D, aX, aY, fr; the answer replaces I. -/
abbrev Row : ℕ := 0
@[inherit_doc Row] abbrev Col : ℕ := 1
@[inherit_doc Row] abbrev Size : ℕ := 2
@[inherit_doc Row] abbrev Dim : ℕ := 3
@[inherit_doc Row] abbrev MatX : ℕ := 4
@[inherit_doc Row] abbrev MatY : ℕ := 5
@[inherit_doc Row] abbrev Free : ℕ := 6

end Query31

open Query31 in
/-- query31(I, J, N, D, aX, aY, fr): if the flag is 1, the query of Theorem 30, and otherwise the
inner product. -/
def query31Body : Stmt :=
  .ite (M (v Free) =' k 1) (.call Proc.queryAt [v Row, v Col, M (v Free +' k 1)] Row)
    (.call Proc.ipAt [v Row, v Col, v Size, v Dim, v MatX, v MatY] Row)

theorem abs_padInnerCols_le {N D₀ D' : ℕ} {X : Matrix (Fin N) (Fin D₀) ℤ} {U : ℤ}
    (h : ∀ i j, |X i j| ≤ U) (hU : 0 ≤ U) (i : Fin N) (j : Fin D') :
    |padInnerCols D' X i j| ≤ U := by
  unfold padInnerCols
  split_ifs
  · exact h _ _
  · simpa using hU

theorem abs_padInnerRows_le {N D₀ D' : ℕ} {Y : Matrix (Fin D₀) (Fin N) ℤ} {U : ℤ}
    (h : ∀ i j, |Y i j| ≤ U) (hU : 0 ≤ U) (i : Fin D') (j : Fin N) :
    |padInnerRows D' Y i j| ≤ U := by
  unfold padInnerRows
  split_ifs
  · exact h _ _
  · simpa using hU

theorem le_D_logFour (D₀ : ℕ) : D₀ ≤ D (logFour D₀) := Nat.le_pow_clog (by norm_num) D₀

/-- The ceiling ⌈log₄ D⌉ in natural numbers. -/
theorem ceil_logb_four (D₀ : ℕ) : ⌈Real.logb 4 (D₀ : ℝ)⌉₊ = logFour D₀ := by
  have := Real.natCeil_logb_natCast 4 D₀
  simpa [logFour] using this

/-- m ≤ 4 D, because m ≤ 4^m ≤ 4 D. -/
theorem logFour_le_four_mul {D₀ : ℕ} (hD : 1 ≤ D₀) : logFour D₀ ≤ 4 * D₀ :=
  le_trans (Nat.lt_pow_self (by norm_num)).le (Nat.pow_clog_le_mul (b := 4) (by norm_num) hD)

/-- m ≥ 1 means D ≥ 2. -/
theorem two_le_of_clog {D₀ : ℕ} (h : 1 ≤ logFour D₀) : 2 ≤ D₀ := by
  by_contra hc
  have : logFour D₀ = 0 := Nat.clog_of_right_le_one (by omega) 4
  omega

end Light.Sec4

end
end

section

/-!
# Theorem 30 in the light language: the tiles and a query against the expressions (8) and L ∑ α_d

Pure arithmetic. The routines of Section 4 have explicit time functions. This file and the next one
show that, under the hypotheses of Theorem 30 (`Hyp30`), time and space of the preprocessing are at
most a constant times the expression (8), and the time of a query is at most a constant times
L ∑_{d ≤ t} α_d.

`Within8 f` says that f is at most a constant times (8). Such bounds can be added, multiplied by a
number and passed to smaller functions. Four quantities are within (8) by the counts in the proof of
Theorem 30: the number 1, the number 10^L of leaves, the work 10^L + L 7^L for each band, and L for
each box of each tile (`within8_one` to `within8_boxes`); the next file adds a fifth, N (L + 1)
(`within8_N_mul`). Every other function is bounded by a multiple of a sum of these: here the time
for all tiles (`within8_tAllTiles`) and the space of their tries (`within8_trieSpace`). For a query
see `exists_tQueryCore_le`.
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec Finset

/-! ## The hypotheses of Theorem 30, and what lies within (8) -/

/-- The hypotheses of Theorem 30 on the parameters. -/
structure Hyp30 (p : Sec2.Par) (t : ℕ) : Prop where
  m_pos : 1 ≤ p.m
  L_ge : 10 * p.m ≤ p.L
  t_le : t ≤ p.m
  N_ge : sqrtKN0 p.L p.m ≤ (p.N : ℝ)

theorem Hyp30.m_le {p : Sec2.Par} {t : ℕ} (h : Hyp30 p t) : p.m ≤ p.L := by
  have := h.L_ge
  omega

theorem Hyp30.L_pos {p : Sec2.Par} {t : ℕ} (h : Hyp30 p t) : 1 ≤ p.L := by
  have := h.L_ge
  have := h.m_pos
  omega

/-- `10^L` is within (8): it is at most the last term. -/
theorem ten_pow_le_cost8 {p : Sec2.Par} {t : ℕ} (h : Hyp30 p t) :
    (10 : ℝ) ^ p.L ≤ cost8 p.L p.m t p.N := by
  have hfirst := cost8_first_term_nonneg t p.N h.L_ge
  have hlast := Theorem30.subsets_absorbed h.L_ge h.N_ge
  rw [cost8_eq]
  linarith

/-- The expression (8) is at least 1. -/
theorem one_le_cost8 (L m t N : ℕ) (hL : 10 * m ≤ L)
    (hN : sqrtKN0 L m ≤ (N : ℝ)) : 1 ≤ cost8 L m t N := by
  have hfirst := cost8_first_term_nonneg t N hL
  have hlast := Theorem30.subsets_absorbed hL hN
  have hone : (1 : ℝ) ≤ (10 : ℝ) ^ L := one_le_pow₀ (by norm_num)
  rw [cost8_eq]
  linarith

/-- `f = O((8))`: at most a constant times the expression (8), for all parameters that satisfy the
hypotheses of Theorem 30. -/
def Within8 (f : Sec2.Par → ℕ → ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ p t, Hyp30 p t → (f p t : ℝ) ≤ C * cost8 p.L p.m t p.N

namespace Within8

variable {f g : Sec2.Par → ℕ → ℕ}

/-- A smaller function. -/
theorem of_le (hg : Within8 g) (h : ∀ p t, Hyp30 p t → f p t ≤ g p t) : Within8 f :=
  let ⟨C, hC, hg⟩ := hg
  ⟨C, hC, fun p t hp => le_trans (by exact_mod_cast h p t hp) (hg p t hp)⟩

theorem add (hf : Within8 f) (hg : Within8 g) : Within8 fun p t => f p t + g p t := by
  obtain ⟨A, hA, hf⟩ := hf
  obtain ⟨B, hB, hg⟩ := hg
  refine ⟨A + B, add_nonneg hA hB, fun p t hp => ?_⟩
  rw [Nat.cast_add, add_mul]
  exact add_le_add (hf p t hp) (hg p t hp)

theorem const_mul (c : ℕ) (hf : Within8 f) : Within8 fun p t => c * f p t := by
  obtain ⟨A, hA, hf⟩ := hf
  refine ⟨c * A, by positivity, fun p t hp => ?_⟩
  rw [Nat.cast_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf p t hp) (Nat.cast_nonneg c)

end Within8

theorem within8_one : Within8 fun _ _ => 1 :=
  ⟨1, zero_le_one, fun p t h => by simpa using one_le_cost8 p.L p.m t p.N h.L_ge h.N_ge⟩

theorem within8_ten_pow : Within8 fun p _ => 10 ^ p.L :=
  ⟨1, zero_le_one, fun p t h => by simpa using ten_pow_le_cost8 h⟩

/-- The work for the bands: `10^L + L 7^L` for each band. -/
theorem within8_bands : Within8 fun p _ => p.nB * (10 ^ p.L + p.L * 7 ^ p.L) := by
  refine ⟨13 / 2, by norm_num, fun p t h => ?_⟩
  have hsum := Theorem30.cost8_assembly h.m_pos h.L_ge h.t_le h.N_ge
  have hboxes :
      0 ≤ (p.L : ℝ) * ((numBands p.L p.m p.N : ℝ) ^ 2 * ((boxes p.L p.m t).card : ℝ)) := by
    positivity
  have htable : 0 ≤ (K p.L p.m : ℝ) * (p.L : ℝ) := by positivity
  push_cast
  change (numBands p.L p.m p.N : ℝ) * _ ≤ _
  linarith

/-- The work for the boxes: `L` for each box of each tile. -/
theorem within8_boxes : Within8 fun p t => p.L * (p.nB ^ 2 * (boxes p.L p.m t).card) := by
  refine ⟨13, by norm_num, fun p t h => ?_⟩
  have hsum := Theorem30.cost8_assembly h.m_pos h.L_ge h.t_le h.N_ge
  have hbands :
      0 ≤ 2 * (numBands p.L p.m p.N : ℝ) * ((10 : ℝ) ^ p.L + (p.L : ℝ) * (7 : ℝ) ^ p.L) := by
    positivity
  have htable : 0 ≤ (K p.L p.m : ℝ) * (p.L : ℝ) := by positivity
  push_cast
  change (p.L : ℝ) * ((numBands p.L p.m p.N : ℝ) ^ 2 * _) ≤ _
  linarith

/-! ## The tiles -/

/-- For every e ≤ m - t with e ≤ L there is a box with e stars. -/
theorem one_le_length_starBoxes {L m t e : ℕ} (he : e ≤ m - t) (hL : e ≤ L) :
    1 ≤ (starBoxes L m t e).length := by
  have hhead := head?_nineStrs (n := L) (lo := e) (hi := m - t) hL he
  rw [starBoxes, List.length_map]
  cases hl : nineStrs L e (m - t) with
  | nil => rw [hl] at hhead; simp at hhead
  | cons a l => simp

/-- There are at least m - t + 1 boxes: one for each number of stars. -/
theorem succ_le_card_boxes {L m t : ℕ} (hL : m ≤ L) : m - t + 1 ≤ (boxes L m t).card := by
  have hsum := List.length_le_sum_of_one_le
    ((List.range (m - t + 1)).map fun e => (starBoxes L m t e).length) fun n hn => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hn
      have := List.mem_range.1 he
      exact one_le_length_starBoxes (by omega) (by omega)
  rwa [sum_length_starBoxes, List.length_map, List.length_range] at hsum

/-- The time for a tile, in closed form. -/
theorem tTile_eq (L m t : ℕ) : tTile L m t
    = tNewRoot + (m - t + 1) * (tNineFirst L + 120) + (boxes L m t).card * tFillStep L + 60 := by
  have hrounds : ∀ k, ((List.range k).map fun e => tFillList L (starBoxes L m t e).length + 60).sum
      = k * (tNineFirst L + 120)
        + ((List.range k).map fun e => (starBoxes L m t e).length).sum * tFillStep L := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, tFillList]
      ring
  rw [tTile, hrounds, sum_length_starBoxes]
  ring

/-- The time for a tile, and what the loop over the tiles adds to it, is O(L) for each box (Lemma
29). The enumeration of the boxes with e stars is started once for each e ≤ m - t, in O(L) steps
each time; these m - t + 1 starts are paid for by the boxes, of which there are at least m - t + 1
(succ_le_card_boxes). -/
private theorem exists_tTile_le : ∃ c : ℕ, ∀ L m t : ℕ, 1 ≤ L → m ≤ L →
    tTile L m t + 120 ≤ c * (L * (boxes L m t).card) := by
  refine ⟨2000, fun L m t hL1 hmL => ?_⟩
  have hcard := succ_le_card_boxes (t := t) hmL
  have hstarts : (m - t + 1) * (tNineFirst L + 120) ≤ (boxes L m t).card * (tNineFirst L + 120) :=
    Nat.mul_le_mul_right _ hcard
  rw [tTile_eq]
  simp only [tFillStep, tFillRound, tStarFirst, tHorner, tSumTen, tLookup, tInsert, tNineNext,
    tNewRoot, tNineFirst] at hstarts ⊢
  generalize (boxes L m t).card = b at *
  have hb : b ≤ L * b := Nat.le_mul_of_pos_left _ hL1
  rw [show b * (30 * L + 30 + 120) = 30 * (L * b) + 150 * b by ring] at hstarts
  rw [show b * (50 * L + 30 + (20 * L + 10) + (10 * (20 * L + 12 + 40) + 30) + (220 * L + 20)
    + (90 * L + 60) + 120) = 580 * (L * b) + 790 * b by ring]
  omega

/-- **The tries of all tiles** are built within (8). -/
theorem within8_tAllTiles : Within8 fun p t => tAllTiles p.L p.m t p.nB := by
  obtain ⟨c, hc⟩ := exists_tTile_le
  refine ((within8_boxes.const_mul c).add (within8_one.const_mul 30)).of_le fun p t h => ?_
  have htile := hc p.L p.m t h.L_pos h.m_le
  have hn : p.nB ≤ p.nB ^ 2 := Nat.le_self_pow (by norm_num) _
  calc tAllTiles p.L p.m t p.nB
      = p.nB ^ 2 * (tTile p.L p.m t + 80) + p.nB * 40 + 30 := by simp only [tAllTiles]; ring
    _ ≤ p.nB ^ 2 * (tTile p.L p.m t + 80) + p.nB ^ 2 * 40 + 30 := by gcongr
    _ = p.nB ^ 2 * (tTile p.L p.m t + 120) + 30 := by ring
    _ ≤ p.nB ^ 2 * (c * (p.L * (boxes p.L p.m t).card)) + 30 := by gcongr
    _ = c * (p.L * (p.nB ^ 2 * (boxes p.L p.m t).card)) + 30 * 1 := by ring

/-- **The space of the tries and of their roots** is within (8). -/
theorem within8_trieSpace : Within8 fun p t =>
    1 + p.nB * p.nB * (11 * (1 + p.L * (boxes p.L p.m t).card)) + p.nB * p.nB := by
  refine ((within8_boxes.const_mul 23).add within8_one).of_le fun p t h => ?_
  have hcard := succ_le_card_boxes (t := t) h.m_le
  generalize (boxes p.L p.m t).card = b at *
  have hb : b ≤ p.L * b := Nat.le_mul_of_pos_left _ h.L_pos
  have htries : p.nB * p.nB * (11 * (1 + p.L * b)) ≤ p.nB * p.nB * (22 * (p.L * b)) :=
    Nat.mul_le_mul_left _ (by omega)
  have hroots : p.nB * p.nB ≤ p.nB * p.nB * (p.L * b) := Nat.le_mul_of_pos_right _ (by omega)
  rw [show 23 * (p.L * (p.nB ^ 2 * b))
    = p.nB * p.nB * (22 * (p.L * b)) + p.nB * p.nB * (p.L * b) by ring]
  omega

/-! ## A query -/

/-- The query cost of Theorem 30 is at least L. -/
theorem cast_L_le_costQuery (L m t : ℕ) : (L : ℝ) ≤ costQuery L m t := by
  have hsum : (1 : ℝ) ≤ ∑ d ∈ range (t + 1), (alpha m d : ℝ) := by
    rw [show (1 : ℝ) = (alpha m 0 : ℝ) by simp [alpha]]
    exact single_le_sum (f := fun d => (alpha m d : ℝ)) (fun _ _ => by positivity) (by simp)
  exact le_mul_of_one_le_right (Nat.cast_nonneg L) hsum

/-- The query cost of Theorem 30 is at least 1. -/
theorem one_le_costQuery {L m t : ℕ} (hm : 1 ≤ m) (hL : 10 * m ≤ L) : 1 ≤ costQuery L m t := by
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
  exact hL1.trans (cast_L_le_costQuery L m t)

/-- **A query**, once the digits of its output string are known, takes O(L) steps for each number
that it reads. -/
theorem exists_tQueryCore_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ L m t : ℕ, 1 ≤ L → m ≤ L → t ≤ m →
    (tQueryCore L m t : ℝ) ≤ C * costQuery L m t := by
  refine ⟨900, by norm_num, fun L m t hL1 hmL ht => ?_⟩
  have hnat : tQueryCore L m t ≤ 900 * (L * ∑ d ∈ range (t + 1), alpha m d) := by
    have hpos : 1 ≤ alpha m t := Nat.mul_pos (Nat.choose_pos ht) (by positivity)
    rw [tQueryCore, length_lowList ht [], length_boxesOf ht [], sum_range_succ]
    simp only [tScatter, tHorner, tLookup, tNineNext, tNineFirst]
    generalize ∑ d ∈ range t, alpha m d = low
    generalize alpha m t = a at *
    have hlow : low * (60 * L + 30 + (20 * L + 10) + (90 * m + 60) + 90) ≤ low * (360 * L) :=
      Nat.mul_le_mul_left _ (by omega)
    have hboxes : a * (60 * L + 30 + (20 * L + 12) + (90 * m + 60) + 90) ≤ a * (362 * L) :=
      Nat.mul_le_mul_left _ (by omega)
    have hL : L ≤ a * L := Nat.le_mul_of_pos_left _ hpos
    rw [show 900 * (L * (low + a))
      = low * (360 * L) + a * (362 * L) + 540 * (low * L) + 538 * (a * L) by ring]
    omega
  unfold costQuery
  exact_mod_cast hnat

end Light.Sec4

end
end

section

/-!
# Corollaries 26 and 31 in the light language: rational parameters in the program text

Proof of Corollary 26: "Setting up. Let m := ⌈log₄ D⌉, and pad the inner dimension to 4^m < 4D";
proof of Corollary 31: "with L := ⌈cm⌉ and t := ⌈θm⌉". A program is a finite text, so it can hold c
and θ only if they are rational: c = a/b and θ = p/q (`RatParams`). For real c and θ the statements
follow by approximation (`exists_ratParams`). Corollary 26 is the case c = 21, θ = 1/9, with the
threshold 60 (`ratParams26`).

This file has the parameters, what a structure at the free pointer fr consists of (`structEnd`,
`Ready31`), what the routines ask of the limits (`Lim31`), the query with its specification and its
proof (`QuerySpec31`, `query31_meets`), and the text and the specification of the preprocessing
(`pre31Body`, `PreSpec31`).
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

/-! ## Parameters -/

/-- The parameters in the program text: c = a/b > 10, θ = p/q in (0, 0.9), and the threshold m₀ ≥ 1
below which queries compute inner products. -/
structure RatParams where
  a : ℕ
  b : ℕ
  p : ℕ
  q : ℕ
  m₀ : ℕ
  hb : 1 ≤ b
  hq : 1 ≤ q
  hc : 10 * b < a
  hp : 1 ≤ p
  hθ : 10 * p < 9 * q
  hm₀ : 1 ≤ m₀

variable {lim : Limits} {P : Program} {G : RatParams} {N D₀ : ℕ} {X : Matrix (Fin N) (Fin D₀) ℤ}
  {Y : Matrix (Fin D₀) (Fin N) ℤ} {aX aY fr : ℕ} {U : ℤ} {μ μ' : ℕ → ℤ}

/-- L = ⌈(a/b) m⌉. -/
def RatParams.L (G : RatParams) (m : ℕ) : ℕ := (G.a * m + G.b - 1) / G.b
/-- t = ⌈(p/q) m⌉. -/
def RatParams.t (G : RatParams) (m : ℕ) : ℕ := (G.p * m + G.q - 1) / G.q

/-- 10 m ≤ L. -/
theorem RatParams.ten_le_L (G : RatParams) (m : ℕ) : 10 * m ≤ G.L m := by
  unfold RatParams.L
  rw [Nat.le_div_iff_mul_le G.hb]
  have h1 : 10 * G.b * m ≤ G.a * m := Nat.mul_le_mul_right _ G.hc.le
  have h2 : 10 * m * G.b = 10 * G.b * m := by ring
  have := G.hb
  omega

/-- t ≤ m. -/
theorem RatParams.t_le (G : RatParams) (m : ℕ) : G.t m ≤ m := by
  unfold RatParams.t
  have hq := G.hq
  rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
  have h1 : 10 * G.p * m ≤ 9 * G.q * m := Nat.mul_le_mul_right _ G.hθ.le
  have h2 : G.p * m ≤ G.q * m := by
    have e1 : 10 * G.p * m = 10 * (G.p * m) := by ring
    have e2 : 9 * G.q * m = 9 * (G.q * m) := by ring
    omega
  omega

theorem RatParams.L_mono (G : RatParams) {m m' : ℕ} (h : m ≤ m') : G.L m ≤ G.L m' := by
  unfold RatParams.L
  have := Nat.mul_le_mul_left G.a h
  exact Nat.div_le_div_right (by omega)

/-- a m ≤ b L. -/
theorem RatParams.am_le (G : RatParams) (m : ℕ) : G.a * m ≤ G.b * G.L m := by
  unfold RatParams.L
  have hb := G.hb
  have hdiv := Nat.div_add_mod (G.a * m + G.b - 1) G.b
  have hmod := Nat.mod_lt (G.a * m + G.b - 1) (by omega : 0 < G.b)
  omega

/-- p m ≤ q m. -/
theorem RatParams.pm_le (G : RatParams) (m : ℕ) : G.p * m ≤ G.q * m :=
  Nat.mul_le_mul_right _ (by have := G.hθ; omega)

/-- The parameters of Theorem 30. -/
def parOf (G : RatParams) (N D₀ : ℕ) : Sec2.Par := ⟨G.L (logFour D₀), logFour D₀, N⟩
/-- The switching order. -/
def switchOf31 (G : RatParams) (D₀ : ℕ) : ℕ := G.t (logFour D₀)
/-- The hypotheses of Theorem 30 at these parameters. -/
abbrev RatParams.Hyp (G : RatParams) (N D₀ : ℕ) : Prop := Hyp30 (parOf G N D₀) (switchOf31 G D₀)
/-- The cost (8) of the preprocessing of Theorem 30 at these parameters. -/
noncomputable abbrev RatParams.preCost (G : RatParams) (N D₀ : ℕ) : ℝ :=
  cost8 (G.L (logFour D₀)) (logFour D₀) (switchOf31 G D₀) N
/-- The cost L ∑ α_d of a query of Theorem 30 at these parameters. -/
noncomputable abbrev RatParams.queryCost (G : RatParams) (D₀ : ℕ) : ℝ :=
  costQuery (G.L (logFour D₀)) (logFour D₀) (switchOf31 G D₀)
/-- The first address after the block of Theorem 30. -/
abbrev RatParams.blockEnd (G : RatParams) (N D₀ fr : ℕ) : ℕ :=
  top (parOf G N D₀) (switchOf31 G D₀) (blockAt N D₀ fr)
/-- The first address that is not used. -/
def structEnd (G : RatParams) (N D₀ fr : ℕ) : ℕ :=
  if logFour D₀ < G.m₀ then fr + 3 else top (parOf G N D₀) (switchOf31 G D₀) (blockAt N D₀ fr)

/-- Below the threshold a structure has three cells. -/
theorem structEnd_small (h : logFour D₀ < G.m₀) (N fr : ℕ) : structEnd G N D₀ fr = fr + 3 :=
  if_pos h

/-- For m ≥ m₀ a structure ends with the block of Theorem 30. -/
theorem structEnd_large (h : G.m₀ ≤ logFour D₀) (N fr : ℕ) :
    structEnd G N D₀ fr = G.blockEnd N D₀ fr :=
  if_neg (not_lt.2 h)

/-- The block of Theorem 30 begins after the first three cells. -/
theorem add_three_le_blockAt (N D₀ fr : ℕ) : fr + 3 ≤ blockAt N D₀ fr := by
  unfold blockAt
  omega

/-- The block of Theorem 30 is not empty. -/
theorem RatParams.blockAt_lt_blockEnd (G : RatParams) (N D₀ fr : ℕ) :
    blockAt N D₀ fr < G.blockEnd N D₀ fr :=
  base_lt_top _ _ _

/-- The cells that a query of Theorem 30 writes lie in the block. -/
theorem RatParams.scratch_in_block (G : RatParams) (N D₀ fr : ℕ) :
    blockAt N D₀ fr ≤ aWD (parOf G N D₀) (blockAt N D₀ fr) ∧
      aWD (parOf G N D₀) (blockAt N D₀ fr) + (3 * (parOf G N D₀).L + (parOf G N D₀).m)
        ≤ G.blockEnd N D₀ fr :=
  Sec4.scratch_in_block _ _ _

/-- A structure has at least three cells. -/
theorem add_three_le_structEnd (G : RatParams) (N D₀ fr : ℕ) : fr + 3 ≤ structEnd G N D₀ fr := by
  have hblock := add_three_le_blockAt N D₀ fr
  have hend := G.blockAt_lt_blockEnd N D₀ fr
  by_cases h : logFour D₀ < G.m₀
  · rw [structEnd_small h]
  · rw [structEnd_large (not_lt.1 h)]
    omega

/-- m ≤ L. -/
theorem logFour_le_levels (G : RatParams) (N D₀ : ℕ) : (parOf G N D₀).m ≤ (parOf G N D₀).L := by
  change logFour D₀ ≤ G.L (logFour D₀)
  have := G.ten_le_L (logFour D₀)
  omega

/-- The data structure of Theorem 30 for the padded matrices has been built in the cells after fr.
-/
abbrev Built31 (G : RatParams) {N D₀ : ℕ} (X : Matrix (Fin N) (Fin D₀) ℤ)
    (Y : Matrix (Fin D₀) (Fin N) ℤ) (fr : ℕ) (μ : ℕ → ℤ) : Prop :=
  DSReady (parOf G N D₀) (switchOf31 G D₀) (logFour_le_levels G N D₀) (paddedXAt fr)
    (paddedYAt N D₀ fr) (blockAt N D₀ fr) (padInnerCols (D (logFour D₀)) X)
    (padInnerRows (D (logFour D₀)) Y) μ

/-- **The cells from fr on hold what a query needs.** -/
structure Ready31 (G : RatParams) {N D₀ : ℕ} (X : Matrix (Fin N) (Fin D₀) ℤ)
    (Y : Matrix (Fin D₀) (Fin N) ℤ) (aX aY fr : ℕ) (μ : ℕ → ℤ) : Prop where
  matX : MatAt μ aX X
  matY : MatAt μ aY Y
  small : logFour D₀ < G.m₀ → μ fr = 0
  large : G.m₀ ≤ logFour D₀ → μ fr = 1 ∧ μ (fr + 1) = blockAt N D₀ fr ∧ Built31 G X Y fr μ

/-- The limits that the two routines need. -/
structure Lim31 (lim : Limits) (G : RatParams) (N D₀ fr : ℕ) (U : ℤ) : Prop where
  std : Std lim
  space : structEnd G N D₀ fr ≤ lim.space
  pow : ((4 ^ logFour D₀ : ℕ) : ℤ) ≤ lim.word
  /-- For the computation of L and t. -/
  mword : ((G.a * logFour D₀ + G.b + G.p * logFour D₀ + G.q : ℕ) : ℤ) ≤ lim.word
  m0word : (G.m₀ : ℤ) ≤ lim.word
  ip : (D₀ : ℤ) * (U * U) ≤ lim.word
  large : G.m₀ ≤ logFour D₀ → Lim30 lim (parOf G N D₀) (switchOf31 G D₀) (blockAt N D₀ fr) U

/-- The numbers formed on the way to L fit in a word. -/
theorem Lim31.wordL (h : Lim31 lim G N D₀ fr U) : ((G.a * logFour D₀ + G.b : ℕ) : ℤ) ≤ lim.word :=
  le_trans (by exact_mod_cast (by omega :
    G.a * logFour D₀ + G.b ≤ G.a * logFour D₀ + G.b + G.p * logFour D₀ + G.q)) h.mword

/-- The numbers formed on the way to t fit in a word. -/
theorem Lim31.wordT (h : Lim31 lim G N D₀ fr U) : ((G.p * logFour D₀ + G.q : ℕ) : ℤ) ≤ lim.word :=
  le_trans (by exact_mod_cast (by omega :
    G.p * logFour D₀ + G.q ≤ G.a * logFour D₀ + G.b + G.p * logFour D₀ + G.q)) h.mword

/-- **What both routines are given**: matrices X and Y with entries bounded by U, the addresses aX
and aY of their cells, which lie below the free pointer fr, and limits that suffice. -/
structure Input31 (lim : Limits) (G : RatParams) {N D₀ : ℕ} (X : Matrix (Fin N) (Fin D₀) ℤ)
    (Y : Matrix (Fin D₀) (Fin N) ℤ) (aX aY fr : ℕ) (U : ℤ) : Prop where
  one_le_D : 1 ≤ D₀
  one_le_N : 1 ≤ N
  lim : Lim31 lim G N D₀ fr U
  absX : ∀ i j, |X i j| ≤ U
  absY : ∀ i j, |Y i j| ≤ U
  belowX : aX + N * D₀ ≤ fr
  belowY : aY + D₀ * N ≤ fr

theorem Input31.zero_le_U (h : Input31 lim G X Y aX aY fr U) : 0 ≤ U :=
  le_trans (abs_nonneg _) (h.absX ⟨0, h.one_le_N⟩ ⟨0, h.one_le_D⟩)

/-! ## The query: the text is query31Body -/

/-- The time of a query. -/
def tQuery31 (G : RatParams) (D₀ : ℕ) : ℕ :=
  (if logFour D₀ < G.m₀ then tIpAt D₀ else tQueryAt (G.L (logFour D₀)) (logFour D₀)
      (switchOf31 G D₀)) + 20

/-- query31 returns the entry (XY)[I, J], keeps the structure ready, and changes only cells of the
structure behind its first three. -/
def QuerySpec31 (lim : Limits) (P : Program) (G : RatParams) : Prop :=
  ∀ (N D₀ aX aY fr : ℕ) (X : Matrix (Fin N) (Fin D₀) ℤ) (Y : Matrix (Fin D₀) (Fin N) ℤ) (U : ℤ)
      (μ : ℕ → ℤ) (I J : Fin N), Input31 lim G X Y aX aY fr U → Ready31 G X Y aX aY fr μ →
    ∀ d, d + 3 ≤ lim.depth → Meets lim P Proc.query31 d [(I : ℕ), (J : ℕ), N, D₀, aX, aY, fr] μ
        (tQuery31 G D₀) fun r μ' =>
      r = (X * Y) I J ∧ Ready31 G X Y aX aY fr μ' ∧
          SameOutside μ μ' (fr + 3) (structEnd G N D₀ fr - (fr + 3))

/-- A query to the data structure of Theorem 30 changes only cells of its block, so that the
structure stays ready. -/
theorem Ready31.of_query (h : Ready31 G X Y aX aY fr μ) (bX : aX + N * D₀ ≤ fr)
    (bY : aY + D₀ * N ≤ fr) (hm : G.m₀ ≤ logFour D₀) (hkept : ∀ a < blockAt N D₀ fr, μ' a = μ a)
    (hDS : Built31 G X Y fr μ') : Ready31 G X Y aX aY fr μ' := by
  have hb0 := add_three_le_blockAt N D₀ fr
  obtain ⟨hflag, hbase, -⟩ := h.large hm
  exact ⟨h.matX.congr_below hkept (by omega), h.matY.congr_below hkept (by omega),
    fun hm' => absurd hm (by omega),
    fun _ => ⟨(hkept _ (by omega)).trans hflag, (hkept _ (by omega)).trans hbase, hDS⟩⟩

/-- query31 reads the flag and calls the query of Theorem 30 if it is 1 and the inner product
otherwise; it returns the entry (XY)[I, J] and keeps the structure ready. -/
theorem query31_meets (G : RatParams) (hP : P[Proc.query31]? = some query31Body)
    (hq : QueryAtSpec lim P) (hip : IpAtSpec lim P) : QuerySpec31 lim P G := by
  intro N D₀ aX aY fr X Y U μ I J hin hR
  have hlim := hin.lim
  have bX := hin.belowX
  have bY := hin.belowY
  refine fun d hd => ⟨query31Body, hP, ?_⟩
  have hw := hlim.std.space_le
  have h100 := hlim.std.const_le
  have hU0 := hin.zero_le_U
  have hfr3 := add_three_le_structEnd G N D₀ fr
  have hsp := hlim.space
  unfold query31Body
  -- if mem[fr] = 1
  refine Ends.iteLast (fun hflag => ?_) (fun hflag => ?_) (hT := by simp [tQuery31])
  · -- the data structure has been built: return queryAt(I, J, mem[fr + 1])
    have hlarge : G.m₀ ≤ logFour D₀ := by
      by_contra hc
      have hzero := hR.small (by omega)
      have hone : μ fr = 1 := by simpa using hflag
      omega
    obtain ⟨-, hbase, hDS⟩ := hR.large hlarge
    have haddr : ((fr : ℤ) + 1).toNat = fr + 1 := by omega
    refine Ends.callTo
      (hq (parOf G N D₀) (switchOf31 G D₀) (logFour_le_levels G N D₀) (paddedXAt fr)
        (paddedYAt N D₀ fr) (blockAt N D₀ fr) _ _ U μ I J (G.t_le _) (hlim.large hlarge)
        (abs_padInnerCols_le hin.absX hU0) (abs_padInnerRows_le hin.absY hU0) hDS _ (by omega)) ?_
      (by light_side [haddr, hbase])
      (hT := by simp [tQuery31, if_neg (not_lt.mpr hlarge), parOf]; omega)
    rintro r μ' ⟨hr, hDS', hout⟩
    have hscratch := G.scratch_in_block N D₀ fr
    have hb0 := add_three_le_blockAt N D₀ fr
    have htop := structEnd_large hlarge N fr
    refine ⟨?_, hR.of_query bX bY hlarge (fun a ha => hout a (by omega)) hDS',
      fun a ha => hout a (by omega)⟩
    -- padding changes no entry of the product
    exact hr.trans (congrFun (congrFun
      (Corollary26.padding (D (logFour D₀)) (le_D_logFour D₀) X Y) I) J)
  · -- m is below the threshold: return the inner product ipAt(I, J, N, D, aX, aY)
    have hsmall : logFour D₀ < G.m₀ := by
      by_contra hc
      exact hflag (by simpa using (hR.large (by omega)).1)
    refine Ends.callTo (hip N D₀ aX aY X Y U μ I J hin.one_le_D hR.matX hR.matY hin.absX hin.absY
      (by omega) (by omega) hlim.ip _ (by omega)) ?_
      (hT := by simp [tQuery31, if_pos hsmall]; omega)
    rintro r μ' ⟨hr, rfl⟩
    exact ⟨hr, hR, .refl⟩

/-! ## The preprocessing: text and interface -/

/-- The time of ceilMul: it counts up to ⌈a m / b⌉. -/
def tCeilMul (a m : ℕ) : ℕ := 20 * (a * m) + 40

/-- Procedure number pn returns ⌈a m / b⌉ on the argument m, and changes no cell. -/
def CeilMulSpec (lim : Limits) (P : Program) (pn a b : ℕ) : Prop :=
  ∀ (m : ℕ) (μ : ℕ → ℤ), ((a * m + b : ℕ) : ℤ) ≤ lim.word → ∀ d, d ≤ lim.depth →
    Meets lim P pn d [m] μ (tCeilMul a m) fun r μ' => r = ((a * m + b - 1) / b : ℕ) ∧ μ' = μ

namespace Pre31

/-- The locals of pre31. The first five are its arguments N, D, aX, aY, fr. Then come m, 4^m, L, t,
the addresses of the padded matrices, the base address b0 of the block of Theorem 30, a result that
is not used, and the product N 4^m. -/
abbrev Size : ℕ := 0
@[inherit_doc Size] abbrev Dim : ℕ := 1
@[inherit_doc Size] abbrev MatX : ℕ := 2
@[inherit_doc Size] abbrev MatY : ℕ := 3
@[inherit_doc Size] abbrev Free : ℕ := 4
@[inherit_doc Size] abbrev Log : ℕ := 5
@[inherit_doc Size] abbrev Padded : ℕ := 6
@[inherit_doc Size] abbrev Levels : ℕ := 7
@[inherit_doc Size] abbrev Switch : ℕ := 8
@[inherit_doc Size] abbrev PadX : ℕ := 9
@[inherit_doc Size] abbrev PadY : ℕ := 10
@[inherit_doc Size] abbrev Block : ℕ := 11
@[inherit_doc Size] abbrev Res : ℕ := 12
@[inherit_doc Size] abbrev Area : ℕ := 13

end Pre31

open Pre31 in
/-- The first part of pre31 for m ≥ m₀: L, t, the addresses, and the padded matrices. -/
def prePad31 : Stmt :=
  .set Padded (M (v Free +' k 2)) ;;
  .call Proc.levels31 [v Log] Levels ;;
  .call Proc.switch31 [v Log] Switch ;;
  .set PadX (v Free +' k 3) ;;
  .set Area (v Size *' v Padded) ;;
  .set PadY (v PadX +' v Area) ;;
  .set Block (v PadY +' v Area) ;;
  .call Proc.padX [v Size, v Dim, v Padded, v MatX, v PadX] Res ;;
  .call Proc.copy [v MatY, v PadY, v Dim *' v Size] Res ;;
  .call Proc.fill [v PadY +' v Dim *' v Size, (v Padded -' v Dim) *' v Size, k 0] Res

open Pre31 in
/-- The second part: the preprocessing of Theorem 30, the base address and the flag 1. -/
def preBuild31 : Stmt :=
  .call Proc.preCore [v Levels, v Log, v Switch, v Size, v Padded, v PadX, v PadY, v Block] Res ;;
  .store (v Free +' k 1) (v Block) ;;
  .store (v Free) (k 1)

/-- The part of pre31 for m ≥ m₀. -/
def preLarge31 : Stmt := prePad31 ;; preBuild31

open Pre31 in
/-- pre31(N, D, aX, aY, fr): m and 4^m; for m < m₀ the flag 0, for m ≥ m₀ preLarge31. -/
def pre31Body (G : RatParams) : Stmt :=
  .call Proc.log4 [v Dim, v Free +' k 2] Log ;;
  .ite (v Log <' k G.m₀) (.store (v Free) (k 0)) preLarge31

/-- The time of the preprocessing; c is the constant of the shared stage. -/
def tPre31 (c : ℕ) (G : RatParams) (N D₀ : ℕ) : ℕ :=
  tLog4 (logFour D₀) + 30 +
    if logFour D₀ < G.m₀ then 0 else
      tCeilMul G.a (logFour D₀) + tCeilMul G.p (logFour D₀) + tPadX N (D (logFour D₀))
        + tCopy (D₀ * N) + tFill ((D (logFour D₀) - D₀) * N)
        + tPreCore c (parOf G N D₀) (switchOf31 G D₀) + 120

/-- pre31 prepares the cells from fr on, about which nothing is assumed, for queries to XY. -/
def PreSpec31 (lim : Limits) (P : Program) (c : ℕ) (G : RatParams) : Prop :=
  ∀ (N D₀ aX aY fr : ℕ) (X : Matrix (Fin N) (Fin D₀) ℤ) (Y : Matrix (Fin D₀) (Fin N) ℤ) (U : ℤ)
      (μ : ℕ → ℤ), Input31 lim G X Y aX aY fr U → MatAt μ aX X → MatAt μ aY Y →
    ∀ d, d + (G.L (logFour D₀) + 7) ≤ lim.depth → Meets lim P Proc.pre31 d [N, D₀, aX, aY, fr] μ
        (tPre31 c G N D₀) fun _ μ' =>
      Ready31 G X Y aX aY fr μ' ∧ SameOutside μ μ' fr (structEnd G N D₀ fr - fr)

end Light.Sec4

end
end

section

/-!
# Corollaries 26 and 31 in the light language: ⌈a m / b⌉ by counting

Proof of Corollary 26: "Let L := 21m and t := ⌈m/9⌉"; proof of Corollary 31: "with L := ⌈cm⌉ and t
:= ⌈θm⌉". For rational c = a/b the number ⌈a m / b⌉ is found without division: count in steps of b
up to a m. The numbers a and b are constants of the program text.
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp

namespace CeilMul

/-- The locals of ceilMul: the argument m, which the result replaces; the product a m; a counter
that goes up in steps of b; and the number of its steps. -/
abbrev Arg : ℕ := 0
@[inherit_doc Arg] abbrev Goal : ℕ := 1
@[inherit_doc Arg] abbrev Reached : ℕ := 2
@[inherit_doc Arg] abbrev Steps : ℕ := 3

end CeilMul

open CeilMul in
/-- ceilMul(m) counts up to a m in steps of b. For m = 0 the result is 0, and the constant a is not
touched (it need not fit in a word then). -/
def ceilMulBody (a b : ℕ) : Stmt :=
  .ite (v Arg =' k 0) .skip
    (.set Goal (k a *' v Arg) ;; .set Reached (k 0) ;; .set Steps (k 0) ;;
      .while (v Reached <' v Goal)
        (.set Reached (v Reached +' k b) ;; .set Steps (v Steps +' k 1)) ;;
      .set Arg (v Steps))

theorem ceilMul_meets {lim : Limits} {P : Program} {pn a b : ℕ} (hb : 1 ≤ b)
    (hP : P[pn]? = some (ceilMulBody a b)) : CeilMulSpec lim P pn a b := by
  intro m μ hw
  refine fun d _ => ⟨ceilMulBody a b, hP, ?_⟩
  unfold ceilMulBody tCeilMul
  -- if m = 0
  refine Ends.iteLast (fun h0 => ?_) (fun h0 => ?_)
  · -- return m
    obtain rfl : m = 0 := by simpa using h0
    exact Ends.skip ⟨by simp [Nat.div_eq_of_lt (by omega : b - 1 < b)], rfl⟩
  · have hm : m ≠ 0 := by simpa using h0
    have hax : a ≤ a * m := Nat.le_mul_of_pos_right a (by omega)
    have hxZ : (a : ℤ) * m = (a * m : ℕ) := by push_cast; rfl
    generalize a * m = x at hw hax hxZ ⊢
    have hlt : ∀ i, i < (x + b - 1) / b ↔ i * b < x := fun i => Nat.lt_ceilDiv_iff hb
    have hnx : (x + b - 1) / b ≤ x := by
      by_contra hc
      have := (hlt x).1 (by omega)
      have := Nat.le_mul_of_pos_right x hb
      omega
    generalize (x + b - 1) / b = n at hlt hnx ⊢
    -- am := a * m ; c := 0 ; steps := 0
    light_set x using hxZ
    light_set 0
    light_set 0
    -- while c < am: c := c + b ; steps := steps + 1.  Before round i, c = i b and steps = i.
    refine Ends.next _ (Ends.whileBlock (fun i σ => σ = ⟨frame [m, x, ((i * b : ℕ) : ℤ), i], μ⟩) n
      (by simp) ?round ?done (hT := le_rfl))
    case round =>
      rintro i _ hi rfl
      have hbi := (hlt i).1 hi
      rw [Nat.succ_mul]
      generalize i * b = c at hbi ⊢
      exact ⟨by light_side, by simp; omega, by light_side, by simp [update_frame_setLocal]⟩
    case done =>
      rintro _ rfl
      have hbn := mt (hlt n).2 (lt_irrefl n)
      generalize n * b = c at hbn ⊢
      -- return steps
      exact ⟨by light_side, by simp; omega, Ends.setTo (n : ℤ) ⟨rfl, rfl⟩⟩

end Light.Sec4

end
end

section

/-!
# Theorem 30 in the light language: the two routines against the expressions (8) and L ∑ α_d

Pure arithmetic, continued. Every summand of the time of the shared stage and of the length of the
shared block is at most a constant times `10^L`, or `N (L + 1)`, or the work for the bands
(`sharedShape_le`, `sharedEnd_sub_le`), and these three are within (8). The pruned shared stage of
Section 4 takes no longer (`sharedShapeP_le_sharedShape`); without `10^L`, its time is at most a
constant times `retW L m`, `N (L + 1)`, and the work for the bands (`sharedShapeP_le_ret`). With
the tiles of the previous file this gives the three bounds that leave these two files: the
preprocessing takes `O((8))` steps (`exists_tPreCore_le`), the block has `O((8))` cells (`exists_top_sub_le`), and a
query takes `O(L ∑_{d ≤ t} α_d)` steps (`exists_tQueryAt_le`).  The offline form uses them
elsewhere: its expression (9) is (8) plus |W| times the cost of a query (`Theorem30.cost9_eq`, with
the mathematics of Theorem 30), and `exists_tWantedCore_le`, beside the offline statement, puts the
two bounds together.
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec Finset

/-! ## The shared stage, in natural numbers -/

/-- `(L + 1)² ≤ 10^L`. -/
theorem succ_sq_le_ten_pow (L : ℕ) : (L + 1) ^ 2 ≤ 10 ^ L := by
  have hfour : (L + 1) ^ 2 ≤ 4 ^ L := by
    induction L with
    | zero => simp
    | succ L ih =>
      calc (L + 1 + 1) ^ 2 ≤ 4 * (L + 1) ^ 2 := by
            rw [show (L + 1 + 1) ^ 2 = L * L + 4 * L + 4 by ring,
              show 4 * (L + 1) ^ 2 = 4 * (L * L) + 8 * L + 4 by ring]
            omega
        _ ≤ 4 * 4 ^ L := Nat.mul_le_mul_left _ ih
        _ = 4 ^ (L + 1) := by ring
  exact hfour.trans (Nat.pow_le_pow_left (by norm_num) L)

/-- The facts about the sizes that the two estimates below use; T is `10^L` and S7 is `7^L`. -/
private structure SizeFacts (L m K KK N0 D S7 T : ℕ) : Prop where
  sq : (L + 1) ^ 2 ≤ T
  KL : K * L ≤ T
  KND : K * N0 * D ≤ S7
  LS : L * S7 ≤ 2 * T
  ST : S7 ≤ T
  KK_le : KK ≤ K
  K_pos : 1 ≤ K
  N0_pos : 1 ≤ N0
  D_pos : 1 ≤ D
  L_pos : 1 ≤ L
  mL : m ≤ L

private theorem sizeFacts (p : Sec2.Par) (hL1 : 1 ≤ p.L) (hmL : p.m ≤ p.L) :
    SizeFacts p.L p.m p.K p.KK p.N0 p.D p.S7 p.T :=
  ⟨succ_sq_le_ten_pow p.L, Theorem30.subsets p.L p.m, Theorem30.K_mul_N0_mul_D_le p.L p.m,
    Theorem30.form_array p.L, Nat.pow_le_pow_left (by norm_num) p.L, Nat.sqrt_le _,
    Nat.choose_pos hmL, Nat.one_le_pow _ _ (by norm_num), Nat.one_le_pow _ _ (by norm_num), hL1,
    hmL⟩

/-- The time of the shared stage: a part of order `10^L`, a part of order `N L`, and a part for each
band. -/
theorem sharedShape_le (p : Sec2.Par) (hL1 : 1 ≤ p.L) (hmL : p.m ≤ p.L) : Sec2.sharedShape p
    ≤ 11 * 10 ^ p.L + (p.N + 1) * (p.L + 1) + p.nB * (3 * (10 ^ p.L + p.L * 7 ^ p.L)) := by
  obtain ⟨sq, KL, KND, LS, ST, KKle, K1, N1, D1, L1, mL⟩ := sizeFacts p hL1 hmL
  have hsqrt : Nat.sqrt p.K ≤ p.K := Nat.sqrt_le_self _
  have hLo : p.Lo ≤ p.L := Nat.sub_le _ _
  unfold Sec2.sharedShape Sec2.bandArrayShape
  change _ ≤ 11 * p.T + (p.N + 1) * (p.L + 1) + p.nB * (3 * (p.T + p.L * p.S7))
  generalize p.T = T at *
  generalize p.S7 = S7 at *
  generalize p.K = K at *
  generalize p.KK = KK at *
  generalize p.N0 = N0 at *
  generalize p.D = D at *
  generalize p.nB = nB at *
  generalize p.Lo = Lo at *
  generalize p.N = N at *
  generalize p.L = L at *
  generalize p.m = m at *
  have hLT : L + 1 ≤ T := (Nat.le_self_pow (by norm_num) _).trans sq
  have hKT : K ≤ T := le_trans (Nat.le_mul_of_pos_right _ L1) KL
  have hDS : D ≤ S7 := le_trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos K1 N1)) KND
  have hentries : KK * N0 * D ≤ S7 :=
    le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ KKle)) KND
  have hSL : S7 ≤ L * S7 := Nat.le_mul_of_pos_left _ L1
  -- the summands, one after the other
  have htable : (KK + 1) * (L + 1) ≤ K * L + K + L + 1 :=
    (Nat.mul_le_mul_right _ (by omega) : _ ≤ (K + 1) * (L + 1)).trans (le_of_eq (by ring))
  have hdig4 : (D + 1) * (m + 1) ≤ L * S7 + S7 + L + 1 :=
    (Nat.mul_le_mul (by omega) (by omega) : _ ≤ (S7 + 1) * (L + 1)).trans (le_of_eq (by ring))
  have harray : (KK * N0 * D + 1) * (L + 1) ≤ L * S7 + S7 + L + 1 :=
    (Nat.mul_le_mul_right _ (by omega) : _ ≤ (S7 + 1) * (L + 1)).trans (le_of_eq (by ring))
  have hdig3 : (N + 1) * (Lo + 1) ≤ (N + 1) * (L + 1) := Nat.mul_le_mul_left _ (by omega)
  have hbands : nB * (T + (S7 + (KK * N0 * D + 1) * (L + 1))) ≤ nB * (3 * (T + L * S7)) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

/-- The pruned shared stage writes fewer cells than the full one. -/
theorem sharedShapeP_le_sharedShape (p : Sec2.Par) : Sec2.sharedShapeP p ≤ Sec2.sharedShape p := by
  have hret : Sec2.retW p.L p.m ≤ p.T := Sec2.retW_le p.L p.m
  unfold Sec2.sharedShapeP Sec2.sharedShape
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right hret _)) _

/-- `(L + 1) 4^L ≤ 9^L`. -/
theorem succ_mul_four_pow_le_nine_pow (L : ℕ) : (L + 1) * 4 ^ L ≤ 9 ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    calc (L + 1 + 1) * 4 ^ (L + 1) = 4 * ((L + 2) * 4 ^ L) := by ring
      _ ≤ 4 * ((2 * (L + 1)) * 4 ^ L) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ = 8 * ((L + 1) * 4 ^ L) := by ring
      _ ≤ 9 * 9 ^ L := Nat.mul_le_mul (by norm_num) ih
      _ = 9 ^ (L + 1) := by ring

/-- The time of the shared stage with pruned encodings, without `10^L`: a part of order
`retW L m` (the number of leaves with at most m nines, at least `9^L`), a part of order `N L`, and a
part for each band. -/
theorem sharedShapeP_le_ret (p : Sec2.Par) (hmL : p.m ≤ p.L) : Sec2.sharedShapeP p
    ≤ 7 * (Sec2.retW p.L p.m + (p.N + 1) * (p.L + 1)
      + p.nB * (Sec2.retW p.L p.m + p.L * 7 ^ p.L)) := by
  have hR := Sec2.nine_pow_le_retW p.L p.m
  have hQ := succ_mul_four_pow_le_nine_pow p.L
  have hK : p.K ≤ 4 ^ p.L :=
    (Nat.choose_le_two_pow p.L p.m).trans (Nat.pow_le_pow_left (by norm_num) _)
  have hD : p.D ≤ 4 ^ p.L := by
    change 4 ^ p.m ≤ 4 ^ p.L
    exact Nat.pow_le_pow_right (by norm_num) hmL
  have hL4 : p.L + 1 ≤ 4 ^ p.L :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by norm_num) _)
  have hKK : p.KK ≤ p.K := Nat.sqrt_le _
  have hKND : p.K * p.N0 * p.D ≤ p.S7 := Theorem30.K_mul_N0_mul_D_le p.L p.m
  have hS7 : p.S7 ≤ 9 ^ p.L := Nat.pow_le_pow_left (by norm_num) _
  have hsqrt : Nat.sqrt p.K ≤ p.K := Nat.sqrt_le_self _
  have hLo : p.Lo ≤ p.L := Nat.sub_le _ _
  have hentries : p.KK * p.N0 * p.D ≤ p.S7 :=
    le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hKK)) hKND
  unfold Sec2.sharedShapeP Sec2.bandArrayShape
  change _ ≤ 7 * (Sec2.retW p.L p.m + (p.N + 1) * (p.L + 1)
    + p.nB * (Sec2.retW p.L p.m + p.L * p.S7))
  generalize Sec2.retW p.L p.m = R at *
  generalize 4 ^ p.L = F at *
  generalize 9 ^ p.L = G at *
  generalize p.S7 = S7 at *
  generalize p.K = K at *
  generalize p.KK * p.N0 * p.D = E at *
  generalize p.KK = KK at *
  generalize p.D = D at *
  generalize p.nB = nB at *
  generalize p.Lo = Lo at *
  generalize p.N = N at *
  generalize p.L = L at *
  generalize p.m = m at *
  have hFQ : F ≤ (L + 1) * F := Nat.le_mul_of_pos_left _ (Nat.succ_pos L)
  -- the summands, one after the other
  have hsq : (L + 1) ^ 2 ≤ (L + 1) * F := by
    rw [sq]
    exact Nat.mul_le_mul_left _ hL4
  have htable : (KK + 1) * (L + 1) ≤ (L + 1) * F + L + 1 :=
    (Nat.mul_le_mul_right _ (by omega : KK + 1 ≤ F + 1)).trans (le_of_eq (by ring))
  have hdig4 : (D + 1) * (m + 1) ≤ (L + 1) * F + L + 1 :=
    (Nat.mul_le_mul (by omega : D + 1 ≤ F + 1) (by omega : m + 1 ≤ L + 1)).trans
      (le_of_eq (by ring))
  have harray : (E + 1) * (L + 1) ≤ L * S7 + S7 + L + 1 :=
    (Nat.mul_le_mul_right _ (by omega) : _ ≤ (S7 + 1) * (L + 1)).trans (le_of_eq (by ring))
  have hdig3 : (N + 1) * (Lo + 1) ≤ (N + 1) * (L + 1) := Nat.mul_le_mul_left _ (by omega)
  have hbands : nB * (R + (S7 + (E + 1) * (L + 1))) ≤ 4 * (nB * (R + L * S7)) :=
    (Nat.mul_le_mul_left _ (by omega : _ ≤ 4 * (R + L * S7))).trans (le_of_eq (by ring))
  omega

/-- The length of the shared block. -/
theorem sharedEnd_sub_le (p : Sec2.Par) (b0 : ℕ) (hL1 : 1 ≤ p.L) (hmL : p.m ≤ p.L) :
    p.sharedEnd b0 - b0 ≤ 190 * 10 ^ p.L + 2 * (p.N * (p.L + 1)) + 2 * (p.nB * 10 ^ p.L) := by
  obtain ⟨sq, KL, KND, LS, ST, KKle, K1, N1, D1, L1, mL⟩ := sizeFacts p hL1 hmL
  have hLo : p.Lo ≤ p.L := Nat.sub_le _ _
  simp only [Sec2.Par.sharedEnd, Sec2.Par.aZS, Sec2.Par.aARR, Sec2.Par.aENCB, Sec2.Par.aENCA,
    Sec2.Par.aDIG4, Sec2.Par.aDIG3, Sec2.Par.aBLOCK, Sec2.Par.aBAND, Sec2.Par.aMASK, Sec2.Par.aPSI,
    Sec2.Par.aPHI, Sec2.Par.aPAS, Sec2.Par.aP10, Sec2.Par.aP7, Sec2.Par.aP4, Sec2.Par.aP3]
  change _ ≤ 190 * p.T + 2 * (p.N * (p.L + 1)) + 2 * (p.nB * p.T)
  generalize p.T = T at *
  generalize p.S7 = S7 at *
  generalize p.K = K at *
  generalize p.KK = KK at *
  generalize p.N0 = N0 at *
  generalize p.D = D at *
  generalize p.nB = nB at *
  generalize p.Lo = Lo at *
  generalize p.N = N at *
  generalize p.L = L at *
  generalize p.m = m at *
  have hLT : L + 1 ≤ T := (Nat.le_self_pow (by norm_num) _).trans sq
  have hDS : D ≤ S7 := le_trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos K1 N1)) KND
  have hmask : KK * L ≤ K * L := Nat.mul_le_mul_right _ KKle
  have hdig3 : N * Lo ≤ N * L := Nat.mul_le_mul_left _ hLo
  have hdig4 : D * m ≤ L * S7 := (Nat.mul_le_mul hDS mL).trans (le_of_eq (Nat.mul_comm _ _))
  rw [Nat.mul_add_one N L]
  omega

/-! ## Within (8) -/

/-- `N (L + 1)` is within three times (8), because `√K N₀ ≤ 7^L` and `(L + 1) 7^L ≤ 3 · 10^L`. -/
theorem N_mul_le_cost8 {p : Sec2.Par} {t : ℕ} (h : Hyp30 p t) :
    (p.N : ℝ) * ((p.L : ℝ) + 1) ≤ 3 * cost8 p.L p.m t p.N := by
  have hpos := sqrtKN0_pos h.m_le
  have hfirst := cost8_first_term_nonneg t p.N h.L_ge
  have hKN : (K p.L p.m : ℝ) * (N0 p.L p.m : ℝ) ≤ (7 : ℝ) ^ p.L := by
    exact_mod_cast le_trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by norm_num)))
      (Theorem30.K_mul_N0_mul_D_le p.L p.m)
  have htile : sqrtKN0 p.L p.m ≤ (7 : ℝ) ^ p.L := (sqrtKN0_le h.m_le).trans hKN
  have hseven : ((p.L : ℝ) + 1) * (7 : ℝ) ^ p.L ≤ 3 * (10 : ℝ) ^ p.L := by
    have harray := Theorem30.form_array p.L
    have hpow : 7 ^ p.L ≤ 10 ^ p.L := Nat.pow_le_pow_left (by norm_num) p.L
    exact_mod_cast (by rw [Nat.add_one_mul]; omega : (p.L + 1) * 7 ^ p.L ≤ 3 * 10 ^ p.L)
  -- N (L + 1) √K N₀ ≤ N (L + 1) 7^L ≤ 3 N 10^L, which is 3 √K N₀ times the last term of (8)
  have hlast : (p.N : ℝ) * ((p.L : ℝ) + 1)
      ≤ 3 * ((p.N : ℝ) * (10 : ℝ) ^ p.L / sqrtKN0 p.L p.m) := by
    rw [← mul_div_assoc, le_div_iff₀ hpos]
    calc (p.N : ℝ) * ((p.L : ℝ) + 1) * sqrtKN0 p.L p.m
        ≤ (p.N : ℝ) * ((p.L : ℝ) + 1) * (7 : ℝ) ^ p.L :=
          mul_le_mul_of_nonneg_left htile (by positivity)
      _ = (p.N : ℝ) * (((p.L : ℝ) + 1) * (7 : ℝ) ^ p.L) := by ring
      _ ≤ (p.N : ℝ) * (3 * (10 : ℝ) ^ p.L) := mul_le_mul_of_nonneg_left hseven (Nat.cast_nonneg _)
      _ = 3 * ((p.N : ℝ) * (10 : ℝ) ^ p.L) := by ring
  rw [cost8_eq]
  linarith

/-- `N 4^m` is within (8): it is at most the last term, because `√K N₀ 4^m ≤ K N₀ 4^m ≤ 7^L ≤ 10^L`.
-/
theorem N_mul_pow_le_cost8 {p : Sec2.Par} {t : ℕ} (h : Hyp30 p t) :
    (p.N : ℝ) * (4 : ℝ) ^ p.m ≤ cost8 p.L p.m t p.N := by
  have hfirst := cost8_first_term_nonneg t p.N h.L_ge
  have hKND : K p.L p.m * N0 p.L p.m * 4 ^ p.m ≤ 10 ^ p.L :=
    (Theorem30.K_mul_N0_mul_D_le p.L p.m).trans (Nat.pow_le_pow_left (by norm_num) _)
  have hlast : (p.N : ℝ) * (4 : ℝ) ^ p.m ≤ (p.N : ℝ) * (10 : ℝ) ^ p.L / sqrtKN0 p.L p.m := by
    rw [le_div_iff₀ (sqrtKN0_pos h.m_le), mul_assoc]
    gcongr
    calc (4 : ℝ) ^ p.m * sqrtKN0 p.L p.m
        ≤ (4 : ℝ) ^ p.m * ((K p.L p.m : ℝ) * (N0 p.L p.m : ℝ)) := by
          gcongr
          exact sqrtKN0_le h.m_le
      _ = ((K p.L p.m * N0 p.L p.m * 4 ^ p.m : ℕ) : ℝ) := by
          push_cast
          ring
      _ ≤ (10 : ℝ) ^ p.L := by exact_mod_cast hKND
  rw [cost8_eq]
  linarith

theorem within8_N_mul : Within8 fun p _ => p.N * (p.L + 1) :=
  ⟨3, by norm_num, fun p t h => by
    push_cast
    exact N_mul_le_cost8 h⟩

/-- The three quantities that bound the shared stage, together. -/
private theorem within8_shared :
    Within8 fun p _ => 10 ^ p.L + p.N * (p.L + 1) + p.nB * (10 ^ p.L + p.L * 7 ^ p.L) :=
  (within8_ten_pow.add within8_N_mul).add within8_bands

/-- **The shared stage** runs within (8). -/
theorem within8_sharedShape : Within8 fun p _ => Sec2.sharedShape p := by
  refine (within8_shared.const_mul 12).of_le fun p t h => ?_
  have hshape := sharedShape_le p h.L_pos h.m_le
  have hLT : p.L + 1 ≤ 10 ^ p.L :=
    (Nat.le_self_pow (by norm_num) _).trans (succ_sq_le_ten_pow p.L)
  rw [Nat.add_one_mul p.N, ← Nat.mul_assoc, Nat.mul_comm p.nB 3, Nat.mul_assoc] at hshape
  omega

/-- **The shared stage with pruned encodings** runs within (8). -/
theorem within8_sharedShapeP : Within8 fun p _ => Sec2.sharedShapeP p :=
  within8_sharedShape.of_le fun p _ _ => sharedShapeP_le_sharedShape p

/-- **The preprocessing** takes `O((8))` steps.  c is the constant of the shared stage. -/
theorem exists_tPreCore_le (c : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Sec2.Par) (t : ℕ), Hyp30 p t →
    (tPreCore c p t : ℝ) ≤ C * cost8 p.L p.m t p.N :=
  (((within8_sharedShapeP.const_mul c).add within8_tAllTiles).add (within8_one.const_mul 300)).of_le
    fun _ _ _ => le_of_eq (by simp [tPreCore])

/-- The length of the block, split into the shared block, the scratch strings, and the tries with
their roots. -/
theorem top_sub_eq (p : Sec2.Par) (t b0 : ℕ) :
    top p t b0 - b0 = (p.sharedEnd b0 - b0) + (3 * p.L + p.m + 2)
      + (1 + p.nB * p.nB * (11 * (1 + p.L * (boxes p.L p.m t).card)) + p.nB * p.nB) := by
  have := base_le_sharedEnd p b0
  simp only [top, aTR, aROOTS, aFP, aSS, aBOX, aCUR, aWD, trieCap]
  omega

/-- **The block** has `O((8))` cells. -/
theorem exists_top_sub_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Sec2.Par) (t b0 : ℕ), Hyp30 p t →
    ((top p t b0 - b0 : ℕ) : ℝ) ≤ C * cost8 p.L p.m t p.N := by
  obtain ⟨C, hC, hbound⟩ := (within8_shared.const_mul 194).add within8_trieSpace
  refine ⟨C, hC, fun p t b0 h => le_trans ?_ (hbound p t h)⟩
  have hshared := sharedEnd_sub_le p b0 h.L_pos h.m_le
  have hLT : p.L + 1 ≤ 10 ^ p.L :=
    (Nat.le_self_pow (by norm_num) _).trans (succ_sq_le_ten_pow p.L)
  have hm := h.m_le
  rw [top_sub_eq]
  refine Nat.cast_le.2 (Nat.add_le_add_right ?_ _)
  rw [Nat.mul_add p.nB]
  omega

/-- **A query** takes `O(L ∑_{d ≤ t} α_d)` steps. -/
theorem exists_tQueryAt_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Sec2.Par) (t : ℕ), Hyp30 p t →
    (tQueryAt p.L p.m t : ℝ) ≤ C * costQuery p.L p.m t := by
  obtain ⟨C, hC, hcore⟩ := exists_tQueryCore_le
  refine ⟨C + 510, by positivity, fun p t h => ?_⟩
  have hcore := hcore p.L p.m t h.L_pos h.m_le h.t_le
  have hL := cast_L_le_costQuery p.L p.m t
  have hL1 : (1 : ℝ) ≤ p.L := by exact_mod_cast h.L_pos
  -- tQueryAt = 70 L + 440 + tQueryCore
  unfold tQueryAt tOutDigits
  push_cast
  linarith

end Light.Sec4

end
end

section

/-!
# The block of Theorem 30: the directory, sizes and limits

Facts about the memory map and the invariant DSReady that the preprocessing and the query (proof of
Theorem 30) share.

* `dir_cell` gives a cell of the directory.
* The roots fill their area and the tries fit into theirs (`length_dsTries_roots`,
  `length_dsTries_le`).
* The limits: 10^L fits in a word (`Lim30.pow_le`), and the encoded numbers are at most 7^L U
  (`abs_enc_le`).
-/

public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {p : Sec2.Par} {t : ℕ} {hmL : p.m ≤ p.L} {aX aY b0 : ℕ}
  {X : Matrix (Fin p.N) (Fin (D p.m)) ℤ} {Y : Matrix (Fin (D p.m)) (Fin p.N) ℤ} {U : ℤ}
  {μ μ' : ℕ → ℤ}

/-! ## The directory -/

/-- A cell of the directory. -/
theorem dir_cell (h : Sec2.SharedReadyP p hmL aX aY b0 X Y μ) {j : ℕ} (hj : j < 31) :
    μ (b0 + j) = (((Sec2.dirList p aX aY b0).getD j 0 : ℕ) : ℤ) :=
  h.dir.read (by simpa [Sec2.dirList] using hj)

/-! ## Sizes and limits -/

/-- The number of roots: one for each tile. -/
theorem length_dsTries_roots (p : Sec2.Par) (t : ℕ) (hmL : p.m ≤ p.L)
    (X : Matrix (Fin p.N) (Fin (D p.m)) ℤ) (Y : Matrix (Fin (D p.m)) (Fin p.N) ℤ) :
    (dsTries p t hmL X Y).roots.length = p.nB * p.nB := by
  unfold dsTries
  rw [length_roots_allTries, length_tileList]

/-- The trie array fits into the trie area. -/
theorem length_dsTries_le (p : Sec2.Par) (t : ℕ) (hmL : p.m ≤ p.L)
    (X : Matrix (Fin p.N) (Fin (D p.m)) ℤ) (Y : Matrix (Fin (D p.m)) (Fin p.N) ℤ) :
    (dsTries p t hmL X Y).cells.length ≤ trieCap p t := by
  unfold dsTries trieCap
  have hle := length_allTries_le p.L p.m t (tileList p.nB (encRow p hmL X) (encCol p hmL Y))
  rwa [length_tileList] at hle

/-- The number 10^L of leaves fits in a word. -/
theorem Lim30.pow_le (h : Lim30 lim p t b0 U) : (10 : ℤ) ^ p.L ≤ lim.word := by
  refine le_trans ?_ h.pow
  push_cast
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- Proof of Theorem 30, "Word size": the encoded numbers are at most 7^L U in absolute value. -/
theorem abs_enc_le (hmL : p.m ≤ p.L) (X : Matrix (Fin p.N) (Fin (D p.m)) ℤ)
    (Y : Matrix (Fin (D p.m)) (Fin p.N) ℤ) (U : ℤ) (hU : 0 ≤ U) (hX : ∀ i j, |X i j| ≤ U)
    (hY : ∀ i j, |Y i j| ≤ U) (β β' : ℕ) :
    (∀ τ, |encRow p hmL X β τ| ≤ 7 ^ p.L * U) ∧ ∀ τ, |encCol p hmL Y β' τ| ≤ 7 ^ p.L * U := by
  exact ⟨abs_encodingL_le (abs_bandArrayL_le (stdLayout hmL) hU hX β),
    abs_encodingR_le (abs_bandArrayR_le (stdLayout hmL) hU hY β')⟩

end Light.Sec4

end
end

section

/-!
# Theorem 30, the offline form (9): preprocess, then one query for each wanted position

Theorem 30: "In particular, for every set W of positions of an N × N matrix, the entries (XY)[I, J],
(I, J) ∈ W, can be computed deterministically in time
O(L |W| ∑_{d=0}^{t} α_d + L m ρ^t/(1 - ρ) N² + N · 10^L/(√K N₀))."

wantedCore is relocatable: it receives the addresses of the matrices, of the two lists of indices,
of the output and of the free block. It meets its specification `WantedCoreSpec` in every program
that meets those of preCore and queryAt (`wantedCore_spec`): one call of preCore, then a loop whose
round asks one query and stores the answer (`wantedAsk_ends`), with the invariant `Answered`.
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

/-! ## One query for each wanted position: the invariant -/

section
variable {Ready : (ℕ → ℤ) → Prop} {Kept Quiet : ℕ → Prop} {out i : ℕ} {ans : List ℤ}
  {μ μ' μ'' : ℕ → ℤ}

/-- The invariant of a loop that asks one query after the other and stores the answers ans from the
address out on, before query i.  The memory is Ready for a query, the first i answers are in place,
and the cells in Kept outside these i cells are as in the memory μ at the start. -/
structure Answered (Ready : (ℕ → ℤ) → Prop) (Kept : ℕ → Prop) (out : ℕ) (ans : List ℤ) (μ : ℕ → ℤ)
    (i : ℕ) (μ' : ℕ → ℤ) : Prop where
  ready : Ready μ'
  answers : Seg μ' out (ans.take i)
  same : SameOn (fun a => Outside out i a ∧ Kept a) μ μ'

/-- One round: a query that leaves the cells in Quiet alone, among them the output and the cells in
Kept, and the store of its answer behind the answers that are there. -/
theorem Answered.step (h : Answered Ready Kept out ans μ i μ') (hi : i < ans.length)
    (hquery : SameOn Quiet μ' μ'') (hout : ∀ j < i, Quiet (out + j)) (hkept : ∀ a, Kept a → Quiet a)
    (hready : Ready (Function.update μ'' (out + i) ans[i])) :
    Answered Ready Kept out ans μ (i + 1) (Function.update μ'' (out + i) ans[i]) := by
  have hlen : (ans.take i).length = i := by rw [List.length_take, Nat.min_eq_left hi.le]
  refine ⟨hready, ?_, ?_⟩
  · have hsnoc := (h.answers.of_sameOn hquery fun j hj => hout j (hlen ▸ hj)).snoc ans[i]
    rw [hlen] at hsnoc
    rwa [List.take_add_one, List.getElem?_eq_getElem hi]
  · exact ((h.same.mono fun a ha => ⟨by have := ha.1; omega, ha.2⟩).then hquery
      fun a ha => ⟨ha, hkept a ha.2⟩).write (by omega) _

/-- A cell of a list that stood in the memory at the start, away from the answers and in Kept, still
holds its entry. -/
theorem Answered.read (h : Answered Ready Kept out ans μ i μ') {a j : ℕ} {l : List ℤ}
    (hl : Seg μ a l) (hj : j < l.length) (hoff : Outside out i (a + j)) (hkept : Kept (a + j)) :
    μ' (a + j) = l[j] :=
  (h.same _ ⟨hoff, hkept⟩).trans (hl.get hj)

/-- After the last round all answers are in place. -/
theorem Answered.all (h : Answered Ready Kept out ans μ ans.length μ') : Seg μ' out ans := by
  simpa using h.answers

end

/-! ## The routine -/

abbrev Proc.wantedCore : ℕ := 56

namespace WantedCore

/-- The locals of wantedCore. The first twelve are its arguments: L, m, t, N, D, the addresses of X,
of Y, of the rows and of the columns of the wanted positions, the number of positions, and the
addresses of the output and of the free block. Then come the number of the current position and the
result of a call. -/
abbrev Levels : ℕ := 0
@[inherit_doc Levels] abbrev Inner : ℕ := 1
@[inherit_doc Levels] abbrev Switch : ℕ := 2
@[inherit_doc Levels] abbrev Size : ℕ := 3
@[inherit_doc Levels] abbrev Dim : ℕ := 4
@[inherit_doc Levels] abbrev MatX : ℕ := 5
@[inherit_doc Levels] abbrev MatY : ℕ := 6
@[inherit_doc Levels] abbrev Rows : ℕ := 7
@[inherit_doc Levels] abbrev Cols : ℕ := 8
@[inherit_doc Levels] abbrev Count : ℕ := 9
@[inherit_doc Levels] abbrev Out : ℕ := 10
@[inherit_doc Levels] abbrev Block : ℕ := 11
@[inherit_doc Levels] abbrev Pos : ℕ := 12
@[inherit_doc Levels] abbrev Res : ℕ := 13

end WantedCore

open WantedCore in
/-- One round of wantedCore: ask the query for the current position and store its answer. -/
def wantedAsk : Stmt :=
  .call Proc.queryAt [M (v Rows +' v Pos), M (v Cols +' v Pos), v Block] Res ;;
  .store (v Out +' v Pos) (v Res)

open WantedCore in
/-- wantedCore(L, m, t, N, D, aX, aY, aI, aJ, w, out, b0): preprocess, then ask one query for each
wanted position and store its answer. -/
def wantedCoreBody : Stmt :=
  .call Proc.preCore [v Levels, v Inner, v Switch, v Size, v Dim, v MatX, v MatY, v Block] Res ;;
  .for Pos (v Count) wantedAsk

/-- The time of wantedCore. -/
def tWantedCore (c : ℕ) (p : Sec2.Par) (t w : ℕ) : ℕ :=
  tPreCore c p t + w * (tQueryAt p.L p.m t + 24) + 16

section
variable {p : Sec2.Par} {t : ℕ} {hmL : p.m ≤ p.L} {aX aY aI aJ out b0 : ℕ}
  {X : Matrix (Fin p.N) (Fin (D p.m)) ℤ} {Y : Matrix (Fin (D p.m)) (Fin p.N) ℤ}
  {W : List (Fin p.N × Fin p.N)} {μ μ' μ'' : ℕ → ℤ}

/-- Where the input of wantedCore stands: the two matrices, the rows and the columns of the wanted
positions and the output all lie below the free block, and the output does not meet the two lists.
-/
structure WantedInput (p : Sec2.Par) (aX aY aI aJ out b0 : ℕ) (X : Matrix (Fin p.N) (Fin (D p.m)) ℤ)
    (Y : Matrix (Fin (D p.m)) (Fin p.N) ℤ) (W : List (Fin p.N × Fin p.N)) (μ : ℕ → ℤ) : Prop where
  matX : MatAt μ aX X
  matY : MatAt μ aY Y
  rows : Seg μ aI (W.map fun q => ((q.1 : ℕ) : ℤ))
  cols : Seg μ aJ (W.map fun q => ((q.2 : ℕ) : ℤ))
  matX_le : aX + p.N * p.D ≤ b0
  matY_le : aY + p.D * p.N ≤ b0
  rows_le : aI + W.length ≤ b0
  cols_le : aJ + W.length ≤ b0
  out_le : out + W.length ≤ b0
  out_rows : Apart out W.length aI W.length
  out_cols : Apart out W.length aJ W.length

end

/-- wantedCore writes the wanted entries of XY to out.  It changes only the output and the block
from b0 on, about whose content nothing is assumed. -/
def WantedCoreSpec (lim : Limits) (P : Program) (c : ℕ) : Prop :=
  ∀ (p : Sec2.Par) (t : ℕ) (_hmL : p.m ≤ p.L) (aX aY aI aJ out b0 : ℕ)
    (X : Matrix (Fin p.N) (Fin (D p.m)) ℤ) (Y : Matrix (Fin (D p.m)) (Fin p.N) ℤ) (U : ℤ)
    (μ : ℕ → ℤ) (W : List (Fin p.N × Fin p.N)), t ≤ p.m → Lim30 lim p t b0 U →
    (∀ i j, |X i j| ≤ U) → (∀ i j, |Y i j| ≤ U) → WantedInput p aX aY aI aJ out b0 X Y W μ →
    ∀ d, d + (p.L + 7) ≤ lim.depth → Meets lim P Proc.wantedCore d
      [p.L, p.m, t, p.N, p.D, aX, aY, aI, aJ, W.length, out, b0] μ (tWantedCore c p t W.length)
      fun _ μ' => Seg μ' out (W.map fun q => (X * Y) q.1 q.2) ∧
        SameOn (fun a => Outside out W.length a ∧ Outside b0 (top p t b0 - b0) a) μ μ'

/-- **One round**: the answer for position i joins the answers that are there. -/
theorem wantedAsk_ends {lim : Limits} {P : Program} (hq : QueryAtSpec lim P) {p : Sec2.Par}
    {t d : ℕ} {hmL : p.m ≤ p.L} {aX aY aI aJ out b0 : ℕ} {X : Matrix (Fin p.N) (Fin (D p.m)) ℤ}
    {Y : Matrix (Fin (D p.m)) (Fin p.N) ℤ} {U : ℤ} {μ μ' : ℕ → ℤ} {W : List (Fin p.N × Fin p.N)}
    (ht : t ≤ p.m) (hlim : Lim30 lim p t b0 U) (hX : ∀ i j, |X i j| ≤ U) (hY : ∀ i j, |Y i j| ≤ U)
    (hin : WantedInput p aX aY aI aJ out b0 X Y W μ) (hd : d + 3 ≤ lim.depth) {i : ℕ}
    (hi : i < W.length) (r : ℤ)
    (hinv : Answered (DSReady p t hmL aX aY b0 X Y) (Outside b0 (top p t b0 - b0)) out
      (W.map fun q => (X * Y) q.1 q.2) μ i μ') :
    Ends lim P d wantedAsk
      ⟨frame [p.L, p.m, t, p.N, p.D, aX, aY, aI, aJ, W.length, out, b0, i, r], μ'⟩
      (tQueryAt p.L p.m t + 16) fun σ' => ∃ (r' : ℤ) (μ'' : ℕ → ℤ),
        σ' = ⟨frame [p.L, p.m, t, p.N, p.D, aX, aY, aI, aJ, W.length, out, b0, i, r'], μ''⟩ ∧
        Answered (DSReady p t hmL aX aY b0 X Y) (Outside b0 (top p t b0 - b0)) out
          (W.map fun q => (X * Y) q.1 q.2) μ (i + 1) μ'' := by
  light_facts hlim hlim.std
  have htop := base_le_top p t b0
  have hscratch := scratch_in_block p t b0
  light_facts hin
  -- the two indices are still in place
  have hrow : μ' (aI + i) = ((W[i].1 : ℕ) : ℤ) :=
    (hinv.read hin.rows (j := i) (by simpa using hi)
      (by rcases hin.out_rows with h | h <;> omega) (by omega)).trans (List.getElem_map _)
  have hcol : μ' (aJ + i) = ((W[i].2 : ℕ) : ℤ) :=
    (hinv.read hin.cols (j := i) (by simpa using hi)
      (by rcases hin.out_cols with h | h <;> omega) (by omega)).trans (List.getElem_map _)
  -- Res := queryAt(mem[Rows + Pos], mem[Cols + Pos], b0)
  refine Ends.callToThen (hq p t hmL aX aY b0 X Y U μ' W[i].1 W[i].2 ht hlim hX hY
    hinv.ready _ (by omega)) ?_ (ha := by light_side [hrow, hcol])
  rintro _ μ₂ ⟨rfl, hready, hquery⟩
  -- mem[Out + Pos] := Res
  light_store (out + i) ((X * Y) W[i].1 W[i].2)
  have hstep := hinv.step (by simpa using hi) hquery (fun j hj => Or.inl (by omega))
    (fun a ha => by omega) (dsReady_congr hready fun a ha => Function.update_of_ne (by omega) _ _)
  rw [List.getElem_map] at hstep
  exact ⟨_, _, rfl, hstep⟩

/-- **wantedCore** meets its specification. -/
theorem wantedCore_spec {lim : Limits} {P : Program} {c : ℕ}
    (hP : P[Proc.wantedCore]? = some wantedCoreBody) (hpre : PreCoreSpec lim P c)
    (hq : QueryAtSpec lim P) : WantedCoreSpec lim P c := by
  intro p t hmL aX aY aI aJ out b0 X Y U μ W ht hlim hX hY hin
  refine fun d hd => ⟨wantedCoreBody, hP, ?_⟩
  light_facts hlim hlim.std
  have htop := base_le_top p t b0
  have hout := hin.out_le
  -- Res := preCore(L, m, t, N, D, aX, aY, b0)
  refine Ends.callToThen (hpre p t hmL aX aY b0 X Y U μ ht hlim hX hY hin.matX hin.matY
    hin.matX_le hin.matY_le _ (by omega)) ?_ (hT := by simp [tWantedCore]; omega)
  rintro r μ₁ ⟨hready, hblock⟩
  -- for Pos < Count: wantedAsk
  refine Ends.for (fun i σ => ∃ (r : ℤ) (μ' : ℕ → ℤ),
      σ = ⟨frame [p.L, p.m, t, p.N, p.D, aX, aY, aI, aJ, W.length, out, b0, i, r], μ'⟩ ∧
      Answered (DSReady p t hmL aX aY b0 X Y) (Outside b0 (top p t b0 - b0)) out
        (W.map fun q => (X * Y) q.1 q.2) μ i μ')
    W.length (tQueryAt p.L p.m t + 16) ?start ?round ?done ?bound
    (hT := by simp [tWantedCore]; ring_nf; omega)
  case start =>
    exact ⟨r, μ₁, by rw [update_frame_setLocal]; rfl, hready, Seg.nil,
      SameOn.mono hblock fun a ha => ha.2⟩
  case bound =>
    rintro i _ - - ⟨r, μ', rfl, -⟩
    simp
  case done =>
    rintro _ - ⟨r, μ', rfl, hinv⟩
    rw [← List.length_map (as := W) fun q => (X * Y) q.1 q.2] at hinv
    exact ⟨hinv.all, by simpa using hinv.same⟩
  case round =>
    rintro i _ hi - ⟨r, μ', rfl, hinv⟩
    refine (wantedAsk_ends hq ht hlim hX hY hin (by omega) hi r hinv).mono le_rfl ?_
    rintro _ ⟨r', μ'', rfl, hinv'⟩
    exact ⟨by simp, r', μ'', by rw [update_frame_setLocal]; rfl, hinv'⟩

end Light.Sec4

end
end

section

/-!
# Section 4.4, the offline form: preprocess, then one query for each wanted position

Corollary 26: "Hence, for every set W of positions of an N × N matrix, the entries (XY)[I, J], (I,
J) ∈ W, can be computed deterministically in O(|W| D^{0.437} + N²/D^{0.063}) time". Its proof: "The
bound for a set W follows by asking |W| queries." Proof of Theorem 25: "ask one query for each
position of W"; for Corollary 32 the paper uses "the same argument", "With Corollary 31 in place of
Theorem 24".

offline32(N, D, w, U, x, y, wi, wj, out, fr) preprocesses the matrices at x and y (pre31, which uses
the cells from the free pointer fr on) and then asks one query for each of the w positions, whose
rows are at wi and whose columns are at wj; the answers go to out. The arguments are those of the
task `thinTask`. The text `offline32Body`, with the round `offlineAsk32` of its loop, serves all
rational parameters c and θ: they are in the body of the procedure pre31 (`pre31Body`).

A round adds one answer (`offlineAsk32_ends`), with the invariant `Answered` that the offline form
of Theorem 30 uses too, and the routine meets its specification `OfflineSpec32` for all parameters G
(`offline32_meets`).
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {G : RatParams} {N D₀ : ℕ} {X : Matrix (Fin N) (Fin D₀) ℤ}
  {Y : Matrix (Fin D₀) (Fin N) ℤ} {aX aY fr : ℕ} {U : ℤ} {μ μ' : ℕ → ℤ}

/-! ## The text -/

/-- The entry (XY)[I, J] for natural numbers I, J (0 outside the matrix). -/
def entryN {N D₀ : ℕ} (X : Matrix (Fin N) (Fin D₀) ℤ) (Y : Matrix (Fin D₀) (Fin N) ℤ) (I J : ℕ) :
    ℤ :=
  if h : I < N ∧ J < N then (X * Y) ⟨I, h.1⟩ ⟨J, h.2⟩ else 0

namespace Offline32

/-- The locals of offline32. The first ten are its arguments: N, D, the number of positions, a bound
that is not used, the addresses of X, of Y, of the rows and of the columns of the wanted positions
and of the output, and the free pointer. Then come the number of the current position and the result
of a call. -/
abbrev Size : ℕ := 0
@[inherit_doc Size] abbrev Dim : ℕ := 1
@[inherit_doc Size] abbrev Count : ℕ := 2
@[inherit_doc Size] abbrev MatX : ℕ := 4
@[inherit_doc Size] abbrev MatY : ℕ := 5
@[inherit_doc Size] abbrev Rows : ℕ := 6
@[inherit_doc Size] abbrev Cols : ℕ := 7
@[inherit_doc Size] abbrev Out : ℕ := 8
@[inherit_doc Size] abbrev Free : ℕ := 9
@[inherit_doc Size] abbrev Pos : ℕ := 10
@[inherit_doc Size] abbrev Res : ℕ := 11

end Offline32

open Offline32 in
/-- One round of offline32: ask the query for the current position and store its answer. -/
def offlineAsk32 : Stmt :=
  .call Proc.query31 [M (v Rows +' v Pos), M (v Cols +' v Pos), v Size, v Dim, v MatX, v MatY,
    v Free] Res ;;
  .store (v Out +' v Pos) (v Res)

open Offline32 in
/-- offline32(N, D, w, U, x, y, wi, wj, out, fr): preprocess, then ask one query for each wanted
position and store its answer. -/
def offline32Body : Stmt :=
  .call Proc.pre31 [v Size, v Dim, v MatX, v MatY, v Free] Res ;;
  .for Pos (v Count) offlineAsk32

/-! ## What it does -/

/-- What a query needs depends only on the cells of X, of Y, and on the cells from fr on. -/
theorem ready31_congr (h : Ready31 G X Y aX aY fr μ)
    (hX : ∀ a, aX ≤ a → a < aX + N * D₀ → μ' a = μ a)
    (hY : ∀ a, aY ≤ a → a < aY + D₀ * N → μ' a = μ a) (hfr : ∀ a, fr ≤ a → μ' a = μ a) :
    Ready31 G X Y aX aY fr μ' := by
  refine ⟨fun i j => ?_, fun i j => ?_, fun hs => ?_, fun hl => ?_⟩
  · rw [hX _ (by omega) ?_]
    · exact h.matX i j
    · have := Nat.mul_add_le_mul i.isLt (le_refl D₀)
      have := j.isLt
      omega
  · rw [hY _ (by omega) ?_]
    · exact h.matY i j
    · have := Nat.mul_add_le_mul i.isLt (le_refl N)
      have := j.isLt
      omega
  · rw [hfr _ le_rfl]
    exact h.small hs
  · obtain ⟨h1, h2, h3⟩ := h.large hl
    refine ⟨by rw [hfr _ le_rfl]; exact h1, by rw [hfr _ (by omega)]; exact h2,
      dsReady_congr h3 fun a ha => hfr a ?_⟩
    unfold blockAt at ha
    omega

/-- The time of offline32: the preprocessing, and for each wanted position a query, the reading of
the position and the storing of the answer. -/
def tOffline32 (c : ℕ) (G : RatParams) (N D₀ w : ℕ) : ℕ :=
  tPre31 c G N D₀ + w * (tQuery31 G D₀ + 30) + 20

/-- **Where the input of offline32 stands**, beyond what `Input31` says: the matrices at aX and aY;
the two lists of indices, which are below N, and the output, all below the free pointer; and the
output meets neither the matrices nor the lists. -/
structure OfflineInput32 {N D₀ : ℕ} (X : Matrix (Fin N) (Fin D₀) ℤ) (Y : Matrix (Fin D₀) (Fin N) ℤ)
    (aX aY aI aJ out fr : ℕ) (WI WJ : List ℕ) (μ : ℕ → ℤ) : Prop where
  matX : MatAt μ aX X
  matY : MatAt μ aY Y
  rows : SegN μ aI WI
  cols : SegN μ aJ WJ
  length_eq : WJ.length = WI.length
  rows_lt : ∀ I ∈ WI, I < N
  cols_lt : ∀ J ∈ WJ, J < N
  rows_le : aI + WI.length ≤ fr
  cols_le : aJ + WI.length ≤ fr
  out_le : out + WI.length ≤ fr
  out_matX : Apart out WI.length aX (N * D₀)
  out_matY : Apart out WI.length aY (D₀ * N)
  out_rows : Apart out WI.length aI WI.length
  out_cols : Apart out WI.length aJ WI.length

/-- offline32 writes the wanted entries of XY to out. Below fr it changes only the output; nothing
is assumed about the cells from fr on. -/
def OfflineSpec32 (lim : Limits) (P : Program) (c : ℕ) (G : RatParams) : Prop :=
  ∀ (N D₀ aX aY aI aJ out fr : ℕ) (X : Matrix (Fin N) (Fin D₀) ℤ) (Y : Matrix (Fin D₀) (Fin N) ℤ)
    (U : ℤ) (u : ℤ) (μ : ℕ → ℤ) (WI WJ : List ℕ),
    Input31 lim G X Y aX aY fr U → OfflineInput32 X Y aX aY aI aJ out fr WI WJ μ →
    ∀ d, d + (G.L (logFour D₀) + 8) ≤ lim.depth → Meets lim P Proc.offline32 d
      [N, D₀, WI.length, u, aX, aY, aI, aJ, out, fr] μ (tOffline32 c G N D₀ WI.length)
      fun _ μ' => Seg μ' out ((WI.zip WJ).map fun q => entryN X Y q.1 q.2) ∧
        ∀ a < fr, (a < out ∨ out + WI.length ≤ a) → μ' a = μ a

/-- The specification holds for the program with more procedures appended. -/
theorem OfflineSpec32.append {c : ℕ} (h : OfflineSpec32 lim P c G) (R : Program) :
    OfflineSpec32 lim (P ++ R) c G :=
  fun N D₀ aX aY aI aJ out fr X Y U u μ WI WJ hg hin d hd =>
    (h N D₀ aX aY aI aJ out fr X Y U u μ WI WJ hg hin d hd).append R

/-- **One round**: the answer for position i joins the answers that are there. -/
theorem offlineAsk32_ends (hq : QuerySpec31 lim P G) {aI aJ out d : ℕ}
    {u : ℤ} {WI WJ : List ℕ} (hg : Input31 lim G X Y aX aY fr U)
    (hin : OfflineInput32 X Y aX aY aI aJ out fr WI WJ μ) (hd : d + 4 ≤ lim.depth) {i : ℕ}
    (hi : i < WI.length) (r : ℤ)
    (hinv : Answered (Ready31 G X Y aX aY fr) (· < fr) out
      ((WI.zip WJ).map fun q => entryN X Y q.1 q.2) μ i μ') :
    Ends lim P d offlineAsk32 ⟨frame [N, D₀, WI.length, u, aX, aY, aI, aJ, out, fr, i, r], μ'⟩
      (tQuery31 G D₀ + 20) fun σ' => ∃ (r' : ℤ) (μ'' : ℕ → ℤ),
        σ' = ⟨frame [N, D₀, WI.length, u, aX, aY, aI, aJ, out, fr, i, r'], μ''⟩ ∧
        Answered (Ready31 G X Y aX aY fr) (· < fr) out
          ((WI.zip WJ).map fun q => entryN X Y q.1 q.2) μ (i + 1) μ'' := by
  have hw := hg.lim.std.space_le
  have hspace := hg.lim.space
  have hfr3 := add_three_le_structEnd G N D₀ fr
  have hlen := hin.length_eq
  have hrows := hin.rows_le
  have hcols := hin.cols_le
  have hout := hin.out_le
  have hiJ : i < WJ.length := by omega
  have hIN : WI[i] < N := hin.rows_lt _ (List.getElem_mem hi)
  have hJN : WJ[i] < N := hin.cols_lt _ (List.getElem_mem hiJ)
  -- the two indices are still in place
  have hrow : μ' (aI + i) = ((WI[i] : ℕ) : ℤ) :=
    (hinv.read hin.rows (j := i) (by simpa using hi)
      (by rcases hin.out_rows with h | h <;> omega) (by omega)).trans (List.getElem_map _)
  have hcol : μ' (aJ + i) = ((WJ[i] : ℕ) : ℤ) :=
    (hinv.read hin.cols (j := i) (by simpa using hiJ)
      (by rcases hin.out_cols with h | h <;> omega) (by omega)).trans (List.getElem_map _)
  -- Res := query31(mem[Rows + Pos], mem[Cols + Pos], N, D, x, y, fr)
  refine Ends.callToThen (hq N D₀ aX aY fr X Y U μ' ⟨WI[i], hIN⟩ ⟨WJ[i], hJN⟩ hg hinv.ready _
    (by omega)) ?_
    (ha := by light_side [hrow, hcol])
  rintro _ μ₂ ⟨rfl, hready, hquery⟩
  -- mem[Out + Pos] := Res
  light_store (out + i) ((X * Y) ⟨WI[i], hIN⟩ ⟨WJ[i], hJN⟩)
  have hstep := hinv.step (by simpa [hlen] using hi) hquery (fun j hj => Or.inl (by omega))
    (fun a ha => Or.inl (by omega)) (ready31_congr hready
      (fun a h1 h2 => Function.update_of_ne (by rcases hin.out_matX with h | h <;> omega) _ _)
      (fun a h1 h2 => Function.update_of_ne (by rcases hin.out_matY with h | h <;> omega) _ _)
      fun a ha => Function.update_of_ne (by omega) _ _)
  rw [List.getElem_map, List.getElem_zip, entryN, dif_pos ⟨hIN, hJN⟩] at hstep
  exact ⟨_, _, rfl, hstep⟩

theorem offline32_meets {c : ℕ} (hP : P[Proc.offline32]? = some offline32Body)
    (hpre : PreSpec31 lim P c G) (hq : QuerySpec31 lim P G) : OfflineSpec32 lim P c G := by
  intro N D₀ aX aY aI aJ out fr X Y U u μ WI WJ hg hin
  refine fun d hd => ⟨offline32Body, hP, ?_⟩
  have hw := hg.lim.std.space_le
  have hspace := hg.lim.space
  have hfr3 := add_three_le_structEnd G N D₀ fr
  have hlen := hin.length_eq
  have hout := hin.out_le
  have hzip : (WI.zip WJ).length = WI.length := by simp [hlen]
  -- Res := pre31(N, D, x, y, fr)
  refine Ends.callToThen (hpre N D₀ aX aY fr X Y U μ hg hin.matX hin.matY _ (by omega)) ?_
    (hT := by simp [tOffline32]; omega)
  rintro r μ₁ ⟨hready, hblock⟩
  -- for Pos < Count: offlineAsk32
  refine Ends.for (fun i σ => ∃ (r : ℤ) (μ' : ℕ → ℤ),
      σ = ⟨frame [N, D₀, WI.length, u, aX, aY, aI, aJ, out, fr, i, r], μ'⟩ ∧
      Answered (Ready31 G X Y aX aY fr) (· < fr) out ((WI.zip WJ).map fun q => entryN X Y q.1 q.2) μ
        i μ')
    WI.length (tQuery31 G D₀ + 20) ?start ?round ?done ?bound
    (hT := by simp [tOffline32]; ring_nf; omega)
  case start =>
    exact ⟨r, μ₁, by rw [update_frame_setLocal]; rfl, hready, Seg.nil,
      SameOn.mono hblock fun a ha => Or.inl ha.2⟩
  case bound =>
    rintro i _ - - ⟨r, μ', rfl, -⟩
    simp
  case done =>
    rintro _ - ⟨r, μ', rfl, hinv⟩
    rw [← hzip, ← List.length_map (as := WI.zip WJ) fun q => entryN X Y q.1 q.2] at hinv
    refine ⟨hinv.all, fun a ha hoff => hinv.same a ⟨?_, ha⟩⟩
    simpa [hlen] using hoff
  case round =>
    rintro i _ hi - ⟨r, μ', rfl, hinv⟩
    refine (offlineAsk32_ends hq hg hin (by omega) hi r hinv).mono le_rfl ?_
    rintro _ ⟨r', μ'', rfl, hinv'⟩
    exact ⟨by simp, r', μ'', by rw [update_frame_setLocal]; rfl, hinv'⟩

end Light.Sec4

end
end

section

/-!
# Theorem 30, the offline form: the main procedure for the trusted layout

The input is N, D, |W|, m, L, t, X, Y, the rows of the wanted positions, their columns (the problem
thinProduct [m, L, t]); the output follows the input, and the block of the data structure follows
the output.  The main procedure wantedMain reads the sizes, computes the six addresses and calls
wantedCore (`wantedMain_meets`).
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec ThreeSumApsp.WordRam

abbrev Proc.wantedMain : ℕ := 57

namespace WantedMain

/-- The locals of wantedMain: the answer (the two arguments are not used), then N, D, |W|, the
product N D, the addresses of Y, of the rows, of the columns, of the output and of the block, and
the result of the call. -/
abbrev Ans : ℕ := 0
@[inherit_doc Ans] abbrev Size : ℕ := 2
@[inherit_doc Ans] abbrev Dim : ℕ := 3
@[inherit_doc Ans] abbrev Count : ℕ := 4
@[inherit_doc Ans] abbrev Area : ℕ := 5
@[inherit_doc Ans] abbrev MatY : ℕ := 6
@[inherit_doc Ans] abbrev Rows : ℕ := 7
@[inherit_doc Ans] abbrev Cols : ℕ := 8
@[inherit_doc Ans] abbrev Out : ℕ := 9
@[inherit_doc Ans] abbrev Block : ℕ := 10
@[inherit_doc Ans] abbrev Res : ℕ := 11

end WantedMain

open WantedMain in
/-- wantedMain: read the sizes, compute the addresses, call wantedCore, answer 1. -/
def wantedMainBody : Stmt :=
  .set Size (M (k 0)) ;; .set Dim (M (k 1)) ;; .set Count (M (k 2)) ;;
  .set Area (v Size *' v Dim) ;; .set MatY (k 6 +' v Area) ;; .set Rows (v MatY +' v Area) ;;
  .set Cols (v Rows +' v Count) ;; .set Out (v Cols +' v Count) ;; .set Block (v Out +' v Count) ;;
  .call Proc.wantedCore [M (k 4), M (k 3), M (k 5), v Size, v Dim, k 6, v MatY, v Rows, v Cols,
    v Count, v Out, v Block] Res ;;
  .set Ans (k 1)

/-- The memory holds the input of the offline form of Theorem 30, with D = 4^m, from cell 0 on. -/
structure WantedLayout {N : ℕ} (m L t : ℕ) (X : Matrix (Fin N) (Fin (D m)) ℤ)
    (Y : Matrix (Fin (D m)) (Fin N) ℤ) (W : List (Fin N × Fin N)) (μ : ℕ → ℤ) : Prop where
  cellN : μ 0 = N
  cellD : μ 1 = D m
  cellW : μ 2 = W.length
  cellm : μ 3 = m
  cellL : μ 4 = L
  cellt : μ 5 = t
  matX : MatAt μ 6 X
  matY : MatAt μ (6 + N * D m) Y
  rows : Seg μ (6 + N * D m + N * D m) (W.map fun q => ((q.1 : ℕ) : ℤ))
  cols : Seg μ (6 + N * D m + N * D m + W.length) (W.map fun q => ((q.2 : ℕ) : ℤ))

/-- The address of the output: the length of the input. -/
def wantedOut (N m w : ℕ) : ℕ := 6 + N * D m + N * D m + w + w

/-- The base address of the block of the data structure. -/
def wantedB0 (N m w : ℕ) : ℕ := wantedOut N m w + w

/-- **The main procedure** leaves the wanted entries behind the input and returns 1. -/
theorem wantedMain_meets {lim : Limits} {P : Program} {c : ℕ}
    (hP : P[Proc.wantedMain]? = some wantedMainBody) (hcore : WantedCoreSpec lim P c) {N m L t : ℕ}
    (hmL : m ≤ L) (ht : t ≤ m) {X : Matrix (Fin N) (Fin (D m)) ℤ} {Y : Matrix (Fin (D m)) (Fin N) ℤ}
    {W : List (Fin N × Fin N)} {U : ℤ} (hX : ∀ i j, |X i j| ≤ U) (hY : ∀ i j, |Y i j| ≤ U)
    (hlim : Lim30 lim ⟨L, m, N⟩ t (wantedB0 N m W.length) U) (hd : L + 9 ≤ lim.depth) {μ : ℕ → ℤ}
    (hμ : WantedLayout m L t X Y W μ) :
    Meets lim P Proc.wantedMain 1 [0, 0] μ (tWantedCore c ⟨L, m, N⟩ t W.length + 52) fun r μ' =>
      r = 1 ∧ Seg μ' (wantedOut N m W.length) (W.map fun q => (X * Y) q.1 q.2) := by
  refine Meets.of_body hP ?_
  light_facts hlim hlim.std
  have htop := base_le_top ⟨L, m, N⟩ t (wantedB0 N m W.length)
  -- a name for the product N D
  generalize harea : N * D m = area
  have hmul : (N : ℤ) * (D m : ℤ) = area := by rw [← harea]; push_cast; rfl
  have hb0 : wantedB0 N m W.length = 6 + area + area + W.length + W.length + W.length := by
    rw [← harea]; rfl
  -- Size := mem[0] ; Dim := mem[1] ; Count := mem[2]
  light_set N using hμ.cellN
  light_set (D m) using hμ.cellD
  light_set W.length using hμ.cellW
  -- Area := Size * Dim
  light_set area using hmul
  -- MatY := 6 + Area ; Rows := MatY + Area ; Cols := Rows + Count ; Out := Cols + Count
  light_set (6 + area : ℕ)
  light_set (6 + area + area : ℕ)
  light_set (6 + area + area + W.length : ℕ)
  light_set (6 + area + area + W.length + W.length : ℕ)
  -- Block := Out + Count
  light_set (wantedB0 N m W.length : ℕ) using hb0
  -- Res := wantedCore(mem[4], mem[3], mem[5], Size, Dim, 6, MatY, Rows, Cols, Count, Out, Block)
  have hin : WantedInput ⟨L, m, N⟩ 6 (6 + area) (6 + area + area) (6 + area + area + W.length)
      (6 + area + area + W.length + W.length) (wantedB0 N m W.length) X Y W μ := by
    subst harea
    exact ⟨hμ.matX, hμ.matY, hμ.rows, hμ.cols, by change 6 + N * D m ≤ _; omega,
      by change 6 + N * D m + D m * N ≤ _; rw [Nat.mul_comm (D m) N]; omega, by omega, by omega,
      by omega, Or.inr (by omega), Or.inr (by omega)⟩
  light_call (hcore ⟨L, m, N⟩ t hmL _ _ _ _ _ _ X Y U μ W ht hlim hX hY hin _
    (by change 2 + (L + 7) ≤ lim.depth; omega))
    using hμ.cellm, hμ.cellL, hμ.cellt, Sec2.Par.D with r μ' ⟨hanswers, -⟩
  -- Ans := 1
  light_set 1
  refine ⟨by simp, ?_⟩
  subst harea
  exact hanswers

end Light.Sec4

end
end

section

/-!
# Corollaries 26 and 31 in the light language: the preprocessing, with rational parameters

Proof of Corollary 26: "Setting up. Let m := ⌈log₄ D⌉, and pad the inner dimension to 4^m < 4D with
zero columns of X and zero rows of Y." Proof of Corollary 31: "We repeat the proof of Corollary 26
with L := ⌈cm⌉ and t := ⌈θm⌉". Then the preprocessing of Theorem 30 on the padded matrices; "for
smaller m the corollary again holds trivially".

The routine meets its specification (`pre31_meets`). It computes m and branches. Below the threshold
it writes the flag 0 (`PreInput31.ready_small`). From the threshold on it computes L, t and the
addresses, pads X, and pads Y by a copy and a fill with zeros (`prePad31_ends`,
`matAt_padInnerRows`); then it calls the preprocessing of Theorem 30 and writes the base address and
the flag 1 (`preBuild31_ends`, `PreInput31.ready_large`).
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {G : RatParams} {N D₀ : ℕ} {X : Matrix (Fin N) (Fin D₀) ℤ}
  {Y : Matrix (Fin D₀) (Fin N) ℤ} {aX aY fr : ℕ} {U : ℤ} {μ μ' : ℕ → ℤ}

/-! ## What the routine is given, and what it leaves -/

/-- The routines that the preprocessing calls meet their specifications. -/
structure PreCalls31 (lim : Limits) (P : Program) (c : ℕ) (G : RatParams) : Prop where
  log4 : Log4Spec lim P
  levels : CeilMulSpec lim P Proc.levels31 G.a G.b
  switch : CeilMulSpec lim P Proc.switch31 G.p G.q
  padX : PadXSpec lim P
  copy : CopySpec lim P
  fill : FillSpec lim P
  preCore : PreCoreSpec lim P c

/-- What the preprocessing is given: besides what both routines are given, the matrices X and Y
stand at aX and aY. -/
structure PreInput31 (lim : Limits) (G : RatParams) {N D₀ : ℕ} (X : Matrix (Fin N) (Fin D₀) ℤ)
    (Y : Matrix (Fin D₀) (Fin N) ℤ) (aX aY fr : ℕ) (U : ℤ) (μ : ℕ → ℤ) : Prop
    extends Input31 lim G X Y aX aY fr U where
  matX : MatAt μ aX X
  matY : MatAt μ aY Y

/-- Below the threshold the flag 0 is all that a query needs. -/
theorem PreInput31.ready_small (h : PreInput31 lim G X Y aX aY fr U μ) (hm : logFour D₀ < G.m₀)
    (hkept : SameOn (· < fr) μ μ') (hflag : μ' fr = 0) : Ready31 G X Y aX aY fr μ' :=
  ⟨h.matX.congr_below hkept h.belowX, h.matY.congr_below hkept h.belowY, fun _ => hflag,
    fun hm' => absurd hm' (by omega)⟩

/-- From the threshold on a query needs the flag 1, the base address, and the data structure of
Theorem 30 for the padded matrices. -/
theorem PreInput31.ready_large (h : PreInput31 lim G X Y aX aY fr U μ) (hm : G.m₀ ≤ logFour D₀)
    (hkept : SameOn (· < fr) μ μ') (hflag : μ' fr = 1) (hbase : μ' (fr + 1) = blockAt N D₀ fr)
    (hDS : Built31 G X Y fr μ') : Ready31 G X Y aX aY fr μ' :=
  ⟨h.matX.congr_below hkept h.belowX, h.matY.congr_below hkept h.belowY,
    fun hm' => absurd hm (by omega), fun _ => ⟨hflag, hbase, hDS⟩⟩

/-- **Y with zero rows**: a copy of Y followed by zeros is the padded matrix. -/
theorem matAt_padInnerRows {F a : ℕ} (mY : MatAt μ aY Y)
    (hcopy : ∀ i < D₀ * N, μ' (a + i) = μ (aY + i))
    (hzero : ∀ i < (F - D₀) * N, μ' (a + D₀ * N + i) = 0) : MatAt μ' a (padInnerRows F Y) := by
  intro i j
  unfold padInnerRows
  by_cases hi : (i : ℕ) < D₀
  · rw [dif_pos hi, Nat.add_assoc, hcopy _ (Nat.mul_add_lt_mul hi j.isLt), ← Nat.add_assoc]
    exact mY ⟨i, hi⟩ j
  · have hrow : (i : ℕ) * N = D₀ * N + ((i : ℕ) - D₀) * N := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' (not_lt.mp hi)]
    have hidx := Nat.mul_add_lt_mul (by have := i.isLt; omega : (i : ℕ) - D₀ < F - D₀) j.isLt
    rw [dif_neg hi, hrow, ← Nat.add_assoc, Nat.add_assoc (a + D₀ * N), hzero _ hidx]

/-! ## From the threshold on -/

/-- The areas from the free pointer on: fr, fr + 1, fr + 2 | X' | Y' | the block of Theorem 30 from
b0 on. F = 4^m is the padded inner dimension, and R the number of cells in the zero rows of Y'. -/
structure Areas31 (lim : Limits) (N D₀ fr F R : ℕ) : Prop where
  F_eq : F = D (logFour D₀)
  R_eq : R = (F - D₀) * N
  base : blockAt N D₀ fr = fr + 3 + N * F + N * F
  base_lt : blockAt N D₀ fr < lim.space
  D_le : D₀ ≤ F
  rows : D₀ * N + R = N * F
  F_le : F ≤ N * F

theorem PreInput31.areas (h : PreInput31 lim G X Y aX aY fr U μ) (hm : G.m₀ ≤ logFour D₀) :
    Areas31 lim N D₀ fr (D (logFour D₀)) ((D (logFour D₀) - D₀) * N) where
  F_eq := rfl
  R_eq := rfl
  base := rfl
  base_lt := (G.blockAt_lt_blockEnd N D₀ fr).trans_le (structEnd_large hm N fr ▸ h.lim.space)
  D_le := le_D_logFour D₀
  rows := by rw [← Nat.add_mul, Nat.add_sub_cancel' (le_D_logFour D₀), Nat.mul_comm]
  F_le := Nat.le_mul_of_pos_left _ h.one_le_N

/-- The time of prePad31. -/
def tPrePad31 (G : RatParams) (N D₀ : ℕ) : ℕ :=
  tCeilMul G.a (logFour D₀) + tCeilMul G.p (logFour D₀) + tPadX N (D (logFour D₀)) + tCopy (D₀ * N)
    + tFill ((D (logFour D₀) - D₀) * N) + 60

/-- The state after prePad31: the locals hold the parameters and the addresses, the padded matrices
stand at their places, and only cells between fr and b0 have changed. -/
def Padded31 (G : RatParams) {N D₀ : ℕ} (X : Matrix (Fin N) (Fin D₀) ℤ)
    (Y : Matrix (Fin D₀) (Fin N) ℤ)
    (aX aY fr : ℕ) (μ : ℕ → ℤ) (σ : State) : Prop :=
  ∃ (r : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame [N, D₀, aX, aY, fr, logFour D₀, (D (logFour D₀) : ℕ), (G.L (logFour D₀) : ℕ),
      (G.t (logFour D₀) : ℕ), (paddedXAt fr : ℕ), (paddedYAt N D₀ fr : ℕ), (blockAt N D₀ fr : ℕ), r,
      (N * D (logFour D₀) : ℕ)], μ'⟩ ∧
    MatAt μ' (paddedXAt fr) (padInnerCols (D (logFour D₀)) X) ∧
    MatAt μ' (paddedYAt N D₀ fr) (padInnerRows (D (logFour D₀)) Y) ∧
    SameOutside μ μ' fr (blockAt N D₀ fr - fr)

/-- **Setting up**: L, t, the addresses, and the padded matrices. The cell fr + 2 holds 4^m. -/
theorem prePad31_ends {c d : ℕ} (C : PreCalls31 lim P c G) (h : PreInput31 lim G X Y aX aY fr U μ)
    (hm : G.m₀ ≤ logFour D₀) (hd : d + (G.L (logFour D₀) + 7) ≤ lim.depth) :
    Ends lim P d prePad31
      ⟨frame [N, D₀, aX, aY, fr, logFour D₀], Function.update μ (fr + 2) ((D (logFour D₀) : ℕ) : ℤ)⟩
      (tPrePad31 G N D₀) (Padded31 G X Y aX aY fr μ) := by
  have A := h.areas hm
  unfold prePad31 tPrePad31 Padded31 paddedXAt paddedYAt
  rw [A.base]
  generalize D (logFour D₀) = F at A ⊢
  generalize (F - D₀) * N = R at A ⊢
  obtain ⟨μ₁, hμ₁⟩ : ∃ μ₁, μ₁ = Function.update μ (fr + 2) ((F : ℕ) : ℤ) := ⟨_, rfl⟩
  rw [← hμ₁]
  obtain ⟨-, hR, hb0, hb0lt, hDF, hrows, hFN⟩ := A
  have hw := h.lim.std.space_le
  have h100 := h.lim.std.const_le
  have hD := h.one_le_D
  have hbX := h.belowX
  have hbY := h.belowY
  have hRZ : ((F : ℤ) - D₀) * N = R := by rw [hR]; push_cast [Nat.cast_sub hDF]; rfl
  have hread : μ₁ (fr + 2) = F := by rw [hμ₁]; exact Function.update_self ..
  have hout₁ : SameOutside μ μ₁ (fr + 2) 1 := hμ₁ ▸ SameOn.refl.write (by omega) _
  have hkept₁ : ∀ b < fr, μ₁ b = μ b := fun b hb => hout₁ b (.inl (by omega))
  have haddr : ((fr : ℤ) + 2).toNat = fr + 2 := by omega
  -- F := mem[fr + 2]
  light_set F using haddr, hread
  -- L := ⌈a m / b⌉
  light_call (C.levels (logFour D₀) μ₁ h.lim.wordL _ (by omega)) with _ μ₁ ⟨rfl, rfl⟩
  -- t := ⌈p m / q⌉
  light_call (C.switch (logFour D₀) μ₁ h.lim.wordT _ (by omega)) with _ μ₁ ⟨rfl, rfl⟩
  -- aX' := fr + 3 ; NF := N * F ; aY' := aX' + NF ; b0 := aY' + NF
  light_set (fr + 3 : ℕ)
  light_set (N * F : ℕ)
  light_set (fr + 3 + N * F : ℕ)
  light_set (fr + 3 + N * F + N * F : ℕ)
  -- padX(N, D, F, aX, aX')
  light_call (C.padX N D₀ F aX (fr + 3) X μ₁ hDF (by omega)
    (h.matX.congr_below hkept₁ hbX) (by omega) (by omega) _ (by omega)) with - μ₂ ⟨hpadX, hout₂⟩
  -- copy(aY, aY', D N)
  light_call (C.copy aY (fr + 3 + N * F) (D₀ * N) μ₂ (by omega) (by omega) (by omega)
    (.inl (by omega)) _ (by omega)) with - μ₃ ⟨hcopy, hout₃⟩
  -- fill(aY' + D N, (F - D) N, 0)
  light_call (C.fill (fr + 3 + N * F + D₀ * N) R 0 μ₃ (by omega) (by omega) _
    (by omega)) using hRZ with r μ₄ ⟨hfill, hout₄⟩
  refine ⟨r, μ₄, rfl, ?_, ?_, fun b hb => ?_⟩
  · exact hpadX.congr fun b _ hb => by rw [hout₄ b (.inl (by omega)), hout₃ b (.inl (by omega))]
  · refine matAt_padInnerRows (h.matY.congr_below hkept₁ hbY) (fun i hi => ?_) (hR ▸ hfill)
    rw [hout₄ _ (.inl (by omega)), hcopy i hi, hout₂ _ (.inl (by omega))]
  · rw [hout₄ b (by omega), hout₃ b (by omega), hout₂ b (by omega), hout₁ b (by omega)]

/-- **The preprocessing of Theorem 30** on the padded matrices, the base address and the flag 1. -/
theorem preBuild31_ends {c d : ℕ} (C : PreCalls31 lim P c G) (h : PreInput31 lim G X Y aX aY fr U μ)
    (hm : G.m₀ ≤ logFour D₀) (hd : d + (G.L (logFour D₀) + 7) ≤ lim.depth) {σ : State}
    (hσ : Padded31 G X Y aX aY fr μ σ) :
    Ends lim P d preBuild31 σ (tPreCore c (parOf G N D₀) (switchOf31 G D₀) + 60) fun σ' =>
      Ready31 G X Y aX aY fr σ'.mem ∧ SameOutside μ σ'.mem fr (structEnd G N D₀ fr - fr) := by
  obtain ⟨r, μ₄, rfl, mX, mY, hout₄⟩ := hσ
  have hb0 := (h.areas hm).base
  have hb0lt := (h.areas hm).base_lt
  have hw := h.lim.std.space_le
  have h100 := h.lim.std.const_le
  have hb0top := G.blockAt_lt_blockEnd N D₀ fr
  have hfr3 := add_three_le_structEnd G N D₀ fr
  unfold preBuild31
  -- preCore(L, m, t, N, F, aX', aY', b0)
  light_call (C.preCore (parOf G N D₀) (switchOf31 G D₀) (logFour_le_levels G N D₀) (paddedXAt fr)
      (paddedYAt N D₀ fr)
    (blockAt N D₀ fr) _ _ U μ₄ (G.t_le _) (h.lim.large hm) (abs_padInnerCols_le h.absX h.zero_le_U)
    (abs_padInnerRows_le h.absY h.zero_le_U) mX mY
    (by change fr + 3 + N * D (logFour D₀) ≤ _; omega)
    (by change fr + 3 + N * D (logFour D₀) + D (logFour D₀) * N ≤ _
        rw [Nat.mul_comm (D (logFour D₀)) N]; omega) _
    (by change d + 1 + (G.L (logFour D₀) + 6) ≤ _; omega)) using parOf, switchOf31, Sec2.Par.D
    with - μ₅ ⟨hDS, hout₅⟩
  have hout₅ : SameOutside μ₄ μ₅ (blockAt N D₀ fr) (G.blockEnd N D₀ fr - blockAt N D₀ fr) := hout₅
  -- mem[fr + 1] := b0
  light_store (fr + 1) (blockAt N D₀ fr)
  -- mem[fr] := 1
  light_store fr 1
  -- outside the cells from fr to the end of the block nothing has changed
  have hsame : SameOutside μ μ₅ fr (structEnd G N D₀ fr - fr) := by
    rw [structEnd_large hm]
    exact fun b hb => (hout₅ b (by omega)).trans (hout₄ b (by omega))
  dsimp only
  refine ⟨h.ready_large hm (fun b (hb : b < fr) => ?_) (Function.update_self ..) ?_
    (dsReady_congr hDS fun a ha => ?_), (hsame.write (by omega) _).write (by omega) _⟩
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hsame b (.inl hb)]
  · rw [Function.update_of_ne (by omega), Function.update_self]
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]

/-! ## The routine -/

theorem pre31_meets {c : ℕ} (G : RatParams) (hP : P[Proc.pre31]? = some (pre31Body G))
    (C : PreCalls31 lim P c G) : PreSpec31 lim P c G :=
        by
  intro N D₀ aX aY fr X Y U μ hin mX mY
  have h : PreInput31 lim G X Y aX aY fr U μ := ⟨hin, mX, mY⟩
  have hlim := hin.lim
  refine fun d hd => ⟨pre31Body G, hP, ?_⟩
  have hw := hlim.std.space_le
  have h100 := hlim.std.const_le
  have hfr3 := add_three_le_structEnd G N D₀ fr
  have hsp := hlim.space
  have hm₀word := hlim.m0word
  have hmword : (logFour D₀ : ℤ) ≤ lim.word := by
    have : logFour D₀ ≤ G.a * logFour D₀ := Nat.le_mul_of_pos_left _ (by have := G.hc; omega)
    exact le_trans (by exact_mod_cast (by omega :
      logFour D₀ ≤ G.a * logFour D₀ + G.b + G.p * logFour D₀ + G.q)) hlim.mword
  unfold pre31Body
  -- m := log4(D, fr + 2), which writes 4^m to the cell fr + 2
  refine Ends.callToThen (C.log4 D₀ (fr + 2) μ (by omega) hlim.pow hmword _ (by omega)) ?_
    (hT := by simp [tPre31, logFour]; omega)
  rintro _ _ ⟨rfl, rfl⟩
  -- if m < m₀
  refine Ends.iteLast (fun hsmall => ?_) (fun hlarge => ?_) (hT := by simp [tPre31, logFour]; omega)
  · -- mem[fr] := 0
    have hm : logFour D₀ < G.m₀ := by simpa [logFour] using hsmall
    have htop : structEnd G N D₀ fr - fr = 3 := by rw [structEnd_small hm]; omega
    refine Ends.storeTo fr 0 ⟨h.ready_small hm (fun b (hb : b < fr) => ?_)
      (Function.update_self ..), ?_⟩ (hT := by simp [tPre31, logFour]; omega)
    · change Function.update (Function.update μ _ _) fr 0 b = μ b
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    · rw [htop]
      exact (SameOn.refl.write (by omega) _).write (by omega) _
  · have hm : G.m₀ ≤ logFour D₀ := by simpa [logFour] using hlarge
    -- the padded matrices, then the data structure of Theorem 30
    refine Ends.next (tPrePad31 G N D₀) ((prePad31_ends C h hm hd).mono le_rfl fun σ hσ =>
      (preBuild31_ends C h hm hd hσ).mono ?_ fun _ hQ => hQ) ?_
    all_goals
      simp only [tPre31, tPrePad31, if_neg (not_lt.mpr hm)]
      simp [logFour]
      omega

end Light.Sec4

end
end

section

/-!
# Section 4.4, the data structure: the two main procedures for the layout of the statements

The input is N, D, X, Y (`ThinPair.input []`), as in the statements of the corollaries; the free
pointer is the first cell after it. The texts `preMain31Body` and `queryMain31Body` serve all
rational parameters c and θ. Each reads N and D, computes the address of Y and the free pointer, and
calls the relocatable routine: `preMain31_meets` for the preprocessing, `queryMain31_meets` for a
query. Between them the memory satisfies `InputReady31`. The relocatable routines enter through
their specifications `PreSpec31` and `QuerySpec31`.
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {G : RatParams} {N D₀ : ℕ} {X : Matrix (Fin N) (Fin D₀) ℤ}
  {Y : Matrix (Fin D₀) (Fin N) ℤ} {aX aY fr : ℕ} {U : ℤ} {μ μ' : ℕ → ℤ}

/-! ## The texts -/

namespace Main31

/-- The locals of the two main procedures: the answer, which in a query is at first the row I, and
the column J; then N, D, the product N D, the address of Y, the free pointer, and in the
preprocessing the result of the call. -/
abbrev Ans : ℕ := 0
@[inherit_doc Ans] abbrev Col : ℕ := 1
@[inherit_doc Ans] abbrev Size : ℕ := 2
@[inherit_doc Ans] abbrev Dim : ℕ := 3
@[inherit_doc Ans] abbrev Area : ℕ := 4
@[inherit_doc Ans] abbrev MatY : ℕ := 5
@[inherit_doc Ans] abbrev Free : ℕ := 6
@[inherit_doc Ans] abbrev Res : ℕ := 7

end Main31

open Main31 in
/-- The main procedure of the preprocessing: read the sizes, compute the two addresses, call pre31,
answer 1. -/
def preMain31Body : Stmt :=
  .set Size (M (k 0)) ;; .set Dim (M (k 1)) ;; .set Area (v Size *' v Dim) ;;
  .set MatY (k 2 +' v Area) ;; .set Free (v MatY +' v Area) ;;
  .call Proc.pre31 [v Size, v Dim, k 2, v MatY, v Free] Res ;;
  .set Ans (k 1)

open Main31 in
/-- The main procedure of a query (I, J): the same five assignments, then call query31. -/
def queryMain31Body : Stmt :=
  .set Size (M (k 0)) ;; .set Dim (M (k 1)) ;; .set Area (v Size *' v Dim) ;;
  .set MatY (k 2 +' v Area) ;; .set Free (v MatY +' v Area) ;;
  .call Proc.query31 [v Ans, v Col, v Size, v Dim, k 2, v MatY, v Free] Ans

/-- The free pointer behind the input. -/
def inputEnd (N D₀ : ℕ) : ℕ := 2 + N * D₀ + N * D₀

/-! ## What they do -/

/-- **The memory holds the input and what a query needs.** -/
structure InputReady31 (G : RatParams) {N D₀ : ℕ} (X : Matrix (Fin N) (Fin D₀) ℤ)
    (Y : Matrix (Fin D₀) (Fin N) ℤ)
    (μ : ℕ → ℤ) : Prop where
  cellN : μ 0 = N
  cellD : μ 1 = D₀
  ready : Ready31 G X Y 2 (2 + N * D₀) (inputEnd N D₀) μ

/-- **The main procedure of the preprocessing** leaves a memory that is ready for queries. -/
theorem preMain31_meets {c : ℕ} (hP : P[Proc.preMain31]? = some preMain31Body)
    (hpre : PreSpec31 lim P c G) (hD : 1 ≤ D₀) (hN : 1 ≤ N) (X : Matrix (Fin N) (Fin D₀) ℤ)
    (Y : Matrix (Fin D₀) (Fin N) ℤ) (U : ℤ) (hX : ∀ i j, |X i j| ≤ U) (hY : ∀ i j, |Y i j| ≤ U)
    (hlim : Lim31 lim G N D₀ (inputEnd N D₀) U) (hd : G.L (logFour D₀) + 9 ≤ lim.depth) (μ : ℕ → ℤ)
    (h0 : μ 0 = N) (h1 : μ 1 = D₀) (hmX : MatAt μ 2 X) (hmY : MatAt μ (2 + N * D₀) Y) :
    Meets lim P Proc.preMain31 1 [0, 0] μ (tPre31 c G N D₀ + 30) fun _ μ' => InputReady31 G X Y
        μ' := by
  have hw := hlim.std.space_le
  have hconst := hlim.std.const_le
  have hspace := hlim.space
  have hfr3 := add_three_le_structEnd G N D₀ (inputEnd N D₀)
  refine Meets.of_body hP ?_
  -- a name for the product N D
  obtain ⟨area, harea⟩ : ∃ area, area = N * D₀ := ⟨_, rfl⟩
  have hmul : (N : ℤ) * (D₀ : ℤ) = area := by rw [harea]; push_cast; rfl
  have hfr : inputEnd N D₀ = 2 + area + area := by rw [harea]; rfl
  -- Size := mem[0] ; Dim := mem[1] ; Area := Size * Dim
  light_set N using h0
  light_set D₀ using h1
  light_set area using hmul
  -- MatY := 2 + Area ; Free := MatY + Area
  light_set (2 + area : ℕ)
  light_set (inputEnd N D₀ : ℕ) using hfr
  -- Res := pre31(Size, Dim, 2, MatY, Free)
  light_call (hpre N D₀ 2 (2 + area) (inputEnd N D₀) X Y U μ
    { one_le_D := hD, one_le_N := hN, lim := hlim, absX := hX, absY := hY, belowX := by omega
      belowY := by rw [Nat.mul_comm D₀ N]; omega } hmX (harea ▸ hmY) _
      (by omega)) with r μ' ⟨hready, hsame⟩
  -- Ans := 1
  light_set 1
  subst harea
  exact ⟨(hsame 0 (Or.inl (by omega))).trans h0, (hsame 1 (Or.inl (by omega))).trans h1, hready⟩

/-- **The main procedure of a query** returns the entry and keeps the memory ready. -/
theorem queryMain31_meets (hP : P[Proc.queryMain31]? = some queryMain31Body)
    (hq : QuerySpec31 lim P G) (hD : 1 ≤ D₀) (X : Matrix (Fin N) (Fin D₀) ℤ)
    (Y : Matrix (Fin D₀) (Fin N) ℤ) (U : ℤ) (hX : ∀ i j, |X i j| ≤ U) (hY : ∀ i j, |Y i j| ≤ U)
    (hlim : Lim31 lim G N D₀ (inputEnd N D₀) U) (hd : 5 ≤ lim.depth) (μ : ℕ → ℤ)
    (hM : InputReady31 G X Y μ) (I J : Fin N) :
    Meets lim P Proc.queryMain31 1 [((I : ℕ) : ℤ), ((J : ℕ) : ℤ)] μ (tQuery31 G D₀ + 30)
      fun r μ' => r = (X * Y) I J ∧ InputReady31 G X Y μ' := by
  have hw := hlim.std.space_le
  have hconst := hlim.std.const_le
  have hspace := hlim.space
  have hfr3 := add_three_le_structEnd G N D₀ (inputEnd N D₀)
  refine Meets.of_body hP ?_
  obtain ⟨area, harea⟩ : ∃ area, area = N * D₀ := ⟨_, rfl⟩
  have hmul : (N : ℤ) * (D₀ : ℤ) = area := by rw [harea]; push_cast; rfl
  have hfr : inputEnd N D₀ = 2 + area + area := by rw [harea]; rfl
  -- Size := mem[0] ; Dim := mem[1] ; Area := Size * Dim
  light_set N using hM.cellN
  light_set D₀ using hM.cellD
  light_set area using hmul
  -- MatY := 2 + Area ; Free := MatY + Area
  light_set (2 + area : ℕ)
  light_set (inputEnd N D₀ : ℕ) using hfr
  -- Ans := query31(I, J, Size, Dim, 2, MatY, Free)
  light_call (hq N D₀ 2 (2 + area) (inputEnd N D₀) X Y U μ I J
    { one_le_D := hD, one_le_N := I.pos, lim := hlim, absX := hX, absY := hY, belowX := by omega
      belowY := by rw [Nat.mul_comm D₀ N]; omega }
    (harea ▸ hM.ready) _ (by omega)) with r μ' ⟨hr, hready, hsame⟩
  subst harea
  exact ⟨by simpa using hr, (hsame 0 (Or.inl (by omega))).trans hM.cellN,
    (hsame 1 (Or.inl (by omega))).trans hM.cellD, hready⟩

end Light.Sec4

end
end

section

/-!
# The pruned recursion: the pure side

What the program for Pruned (Section 2.4.2) needs to know about its model Spec.prunedList, which
works on increasing lists of codes.  A code is an output string read as a number with the digits 0
to 9: the digits 0 to 8 stand for the variables z_ij and the digit 9 for z₀.  The slice at the digit
z is sliceList n z l, the codes of l with first digit z, without that digit.

* The value that belongs to a code does not depend on the list in which the code is passed
  (`prunedValue`, `prunedList_eq_map`).
* The lists passed to the children are increasing lists of codes again, and the lengths add up
  (`segStart_ten`).
* Step (4): the result is made of the slices of the children's results (`prunedList_succ`).
* Step (2): the list of a child is the merge of the slice at the output variable of its term
  (`firstList`, empty for the term P₀) and the slice at z₀ (`childList_eq_mergeUnion`).
* The running time `prunedTime` follows the recursion of the program; it is built from the times of
  a round (`roundTime`) and of steps (3) and (4) (`childTime`).  It is at most a constant times
  prunedWork, one unit for each call and for each code passed to a call (`prunedTime_le`).  One
  round is `roundTime_le`, and the ten rounds are added up by `sum_helper_lengths`.
-/

@[expose] public section

namespace Light.Sec2

open ThreeSumApsp ThreeSumApsp.Spec

/-- The value of Pruned at the output string with code c, at the vertex whose part of the encodings
begins at position base: the sum of the products at the leaves that contribute to the string. -/
def prunedValue (EA EB : List ℤ) (n base c : ℕ) : ℤ :=
  ∑ τ : Leaf n with Leaf.Contributes τ (decodeO n c),
    EA.getD (base + codeT τ) 0 * EB.getD (base + codeT τ) 0

/-- prunedList lists the values of the codes that are passed to it. -/
theorem prunedList_eq_map (EA EB : List ℤ) (n base : ℕ) {l : List ℕ} (hl : l.Pairwise (· < ·))
    (hlt : ∀ c ∈ l, c < 10 ^ n) :
    prunedList EA EB n base l = l.map (prunedValue EA EB n base) := by
  obtain ⟨S, rfl⟩ := exists_codesOf l hl hlt
  rw [prunedList_spec EA EB base (fun τ => EA.getD (base + codeT τ) 0)
    (fun τ => EB.getD (base + codeT τ) 0) (fun _ => rfl) (fun _ => rfl) S]
  refine List.map_congr_left fun c hc => ?_
  obtain ⟨w, hw, rfl⟩ := (mem_codesOf S _).mp hc
  rw [Pruned_eq_restrictTo_sum, restrictTo, decodeO_codeO, if_pos hw, prunedValue, decodeO_codeO]

/-- prunedList returns one value for each code. -/
theorem length_prunedList (EA EB : List ℤ) (n base : ℕ) {l : List ℕ} (hl : l.Pairwise (· < ·))
    (hlt : ∀ c ∈ l, c < 10 ^ n) :
    (prunedList EA EB n base l).length = l.length := by
  rw [prunedList_eq_map EA EB n base hl hlt, List.length_map]

/-- Section 2.4.4: "every value computed by Pruned is a sum of at most 10^L products of two encoded
numbers". -/
theorem abs_prunedValue_le {EA EB : List ℤ} {A B : ℤ} (hA : ∀ e ∈ EA, |e| ≤ A)
    (hB : ∀ e ∈ EB, |e| ≤ B) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (n base c : ℕ) :
    |prunedValue EA EB n base c| ≤ 10 ^ n * (A * B) := by
  have h := abs_Pruned_le (fun τ : Leaf n => EA.getD (base + codeT τ) 0)
    (fun τ => EB.getD (base + codeT τ) 0) A B (fun τ => AbsLe.abs_getD_le hA0 hA _)
    (fun τ => AbsLe.abs_getD_le hB0 hB _) {decodeO n c} (decodeO n c)
  rwa [Pruned_eq_restrictTo_sum, restrictTo, if_pos (Finset.mem_singleton_self _)] at h

section Children

variable {n : ℕ} {l : List ℕ} (hl : l.Pairwise (· < ·))
include hl

/-- A code without its first digit has n digits. -/
theorem lt_of_mem_sliceList {z c : ℕ} (hc : c ∈ sliceList n z l) : c < 10 ^ n :=
  ((mem_sliceList hl).mp hc).1

/-- The list of a child increases. -/
theorem pairwise_childList (t : ℕ) : (childList n t l).Pairwise (· < ·) := by
  rw [childList]
  split_ifs
  · exact pairwise_sliceList hl
  · exact pairwise_mergeUnion (pairwise_sliceList hl) (pairwise_sliceList hl)

/-- The codes of the list of a child have n digits. -/
theorem lt_of_mem_childList (t : ℕ) : ∀ c ∈ childList n t l, c < 10 ^ n := by
  intro c hc
  rw [childList] at hc
  split_ifs at hc
  · exact lt_of_mem_sliceList hl hc
  · rcases mem_mergeUnion.mp hc with h | h <;> exact lt_of_mem_sliceList hl h

omit hl in
/-- The slice at the output variable of the term t is part of the list of the child t. -/
theorem sliceList_subset_childList (t : ℕ) : ∀ c ∈ sliceList n t l, c ∈ childList n t l := by
  intro c hc
  rw [childList]
  split_ifs with h
  · rwa [h] at hc
  · exact mem_mergeUnion.mpr (Or.inl hc)

omit hl in
/-- The slice at z₀ is part of the list of every child. -/
theorem sliceList_nine_subset_childList (t : ℕ) : ∀ c ∈ sliceList n 9 l, c ∈ childList n t l := by
  intro c hc
  rw [childList]
  split_ifs
  · exact hc
  · exact mem_mergeUnion.mpr (Or.inr hc)

end Children

/-! ## Positions of the segments -/

/-- The slice at z + 1 begins where the slice at z ends. -/
theorem segStart_succ (n : ℕ) (l : List ℕ) (z : ℕ) :
    segStart n l (z + 1) = segStart n l z + (sliceList n z l).length := by
  simp [segStart, List.range_succ]

/-- The ten slices make up the list. -/
theorem segStart_ten {n : ℕ} {l : List ℕ} (hl : l.Pairwise (· < ·))
    (hlt : ∀ c ∈ l, c < 10 ^ (n + 1)) : segStart n l 10 = l.length := by
  obtain ⟨S, rfl⟩ := exists_codesOf l hl hlt
  exact sum_length_sliceList S

/-- The slices stand in the order of their first digits. -/
theorem segStart_mono (n : ℕ) (l : List ℕ) {y z : ℕ} (h : y ≤ z) :
    segStart n l y ≤ segStart n l z :=
  List.sum_map_range_mono _ h

/-! ## The model, one level unfolded -/

/-- The sum of the values of the code c at the first k children. -/
def pvSum (EA EB : List ℤ) (n base k c : ℕ) : ℤ :=
  ((List.range k).map fun t => prunedValue EA EB n (base + t * 10 ^ n) c).sum

/-- One more child. -/
theorem pvSum_succ (EA EB : List ℤ) (n base k c : ℕ) :
    pvSum EA EB n base (k + 1) c = pvSum EA EB n base k c + prunedValue EA EB n (base + k * 10 ^ n)
        c := by
  simp [pvSum, List.range_succ]

/-- What the child t returns, also if it is not called. -/
theorem childValues_eq_map (EA EB : List ℤ) (n base t : ℕ) {l : List ℕ} (hl : l.Pairwise (· < ·)) :
    (if childList n t l = [] then [] else prunedList EA EB n (base + t * 10 ^ n) (childList n t l))
      = (childList n t l).map (prunedValue EA EB n (base + t * 10 ^ n)) := by
  split_ifs with h
  · rw [h]
    rfl
  · exact prunedList_eq_map EA EB n _ (pairwise_childList hl t) (lt_of_mem_childList hl t)

/-- Step (4): the result is the nine slices at the variables z_ij, each with the values of its own
child, followed by the slice at z₀ with the sums over the ten children. -/
theorem prunedList_succ (EA EB : List ℤ) (n base : ℕ) {l : List ℕ} (hl : l.Pairwise (· < ·)) :
    prunedList EA EB (n + 1) base l
      = (List.range 9).flatMap
          (fun t => (sliceList n t l).map (prunedValue EA EB n (base + t * 10 ^ n)))
        ++ (sliceList n 9 l).map (pvSum EA EB n base 10) := by
  rw [prunedList, gather]
  simp only [childValues_eq_map EA EB n base _ hl]
  have hslice : ∀ t, restrictList (childList n t l)
        ((childList n t l).map (prunedValue EA EB n (base + t * 10 ^ n))) (sliceList n t l)
      = (sliceList n t l).map (prunedValue EA EB n (base + t * 10 ^ n)) := fun t =>
    restrictList_map _ (pairwise_childList hl t) (pairwise_sliceList hl)
      (sliceList_subset_childList t)
  have hlast : ∀ t, restrictList (childList n t l)
        ((childList n t l).map (prunedValue EA EB n (base + t * 10 ^ n))) (sliceList n 9 l)
      = (sliceList n 9 l).map (prunedValue EA EB n (base + t * 10 ^ n)) := fun t =>
    restrictList_map _ (pairwise_childList hl t) (pairwise_sliceList hl)
      (sliceList_nine_subset_childList t)
  simp only [hslice, hlast]
  rw [sumLists_map]
  rfl

/-- A concatenation lies in the memory if its pieces do, each at the sum of the lengths of the
earlier ones. -/
theorem Seg.flatMap_range {μ : ℕ → ℤ} {a : ℕ} (f : ℕ → List ℤ) (k : ℕ)
    (h : ∀ t < k, Seg μ (a + ((List.range t).map fun s => (f s).length).sum) (f t)) :
    Seg μ a ((List.range k).flatMap f) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, seg_append]
    refine ⟨ih fun t ht => h t (by omega), ?_⟩
    simpa [List.length_flatMap] using h k (by omega)

/-! ## The lists of a round -/

section

variable {n t : ℕ} {codes : List ℕ}

/-- The first of the two lists that are merged for the child t: the slice at the output variable of
the term t, and nothing for the term P₀, which is number 9. -/
def firstList (n t : ℕ) (codes : List ℕ) : List ℕ := if t < 9 then sliceList n t codes else []

/-- Step (2): "S_{P_ij} := S_{z_ij} ∪ S_{z₀} and S_{P₀} := S_{z₀}". -/
theorem childList_eq_mergeUnion (n : ℕ) (codes : List ℕ) (ht : t < 10) :
    childList n t codes = mergeUnion (firstList n t codes) (sliceList n 9 codes) := by
  by_cases h9 : t < 9
  · rw [childList, if_neg (by omega), firstList, if_pos h9]
  · obtain rfl : t = 9 := by omega
    rw [childList, if_pos rfl, firstList, if_neg h9, mergeUnion]

/-- The first list increases. -/
theorem pairwise_firstList (h : codes.Pairwise (· < ·)) :
    (firstList n t codes).Pairwise (· < ·) := by
  unfold firstList
  split_ifs
  · exact pairwise_sliceList h
  · exact List.Pairwise.nil

/-- The first list is part of the list of the child. -/
theorem firstList_subset_childList : ∀ x ∈ firstList n t codes, x ∈ childList n t codes := by
  unfold firstList
  split_ifs
  · exact sliceList_subset_childList t
  · simp

/-- The first list ends before the slice at z₀ begins. -/
theorem segStart_add_firstList_le (n : ℕ) (codes : List ℕ) (ht : t < 10) :
    segStart n codes t + (firstList n t codes).length ≤ segStart n codes 9 := by
  by_cases h9 : t < 9
  · rw [firstList, if_pos h9, ← segStart_succ]
    exact segStart_mono n codes (by omega)
  · obtain rfl : t = 9 := by omega
    simp [firstList]

/-- The list of a child is no longer than the two lists that are merged. -/
theorem length_childList_le (n : ℕ) (codes : List ℕ) (ht : t < 10) :
    (childList n t codes).length ≤ (firstList n t codes).length + (sliceList n 9 codes).length :=
  childList_eq_mergeUnion n codes ht ▸ length_mergeUnion_le _ _

end

/-! ## The running time -/

/-- The running time of steps (3) and (4) for the term t; T is the time of the recursive call as a
function of its list, and h is the constant of the helper procedures. -/
def childTime (h : ℕ) (T : List ℕ → ℕ) (n t : ℕ) (l : List ℕ) : ℕ :=
  46 + T (childList n t l) + h * ((firstList n t l).length + (childList n t l).length + 1)
    + h * ((sliceList n 9 l).length + (childList n t l).length + 1)

/-- The running time of round number t of the loop over the ten terms. -/
def roundTime (h : ℕ) (T : List ℕ → ℕ) (n t : ℕ) (l : List ℕ) : ℕ :=
  50 + h * ((firstList n t l).length + (sliceList n 9 l).length + 1)
    + (if childList n t l = [] then 0 else childTime h T n t l)

/-- The running time of the program, by the recursion of the program: before the loop segBounds and
fill are called, and each of the ten rounds begins with the test of the loop. -/
def prunedTime (h : ℕ) : ℕ → List ℕ → ℕ
  | 0, l => 20 + h * (l.length + 1)
  | n + 1, l =>
    70 + h * (l.length + 11) + h * ((sliceList n 9 l).length + 1)
      + ((List.range 10).map fun t => 4 + roundTime h (prunedTime h n) n t l).sum

/-- A sum of terms a + h f(t) + C w(t), taken apart. -/
theorem sum_map_add_mul_add_mul (ts : List ℕ) (a h C : ℕ) (f w : ℕ → ℕ) :
    (ts.map fun t => a + h * f t + C * w t).sum
      = ts.length * a + h * (ts.map f).sum + C * (ts.map w).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring

/-- The first lists of the ten rounds are the slices before the slice at z₀. -/
theorem sum_length_firstList (n : ℕ) (l : List ℕ) :
    ((List.range 10).map fun t => (firstList n t l).length).sum = segStart n l 9 := by
  have hfirst : (List.range 9).map (fun t => (firstList n t l).length)
      = (List.range 9).map fun t => (sliceList n t l).length :=
    List.map_congr_left fun t ht => by rw [firstList, if_pos (List.mem_range.mp ht)]
  rw [List.range_succ, List.map_append, List.sum_append, segStart, hfirst]
  simp [firstList]

/-- The time of round t with the test of the loop, if the recursive call stays within C times its
work: the helpers read and write lists whose lengths are at most the lengths of the two slices. -/
theorem roundTime_le (h C n t : ℕ) (l : List ℕ) (ht : t < 10)
    (hchild : prunedTime h n (childList n t l) ≤ C * prunedWork n (childList n t l)) :
    4 + roundTime h (prunedTime h n) n t l
      ≤ 100 + h * (4 * (firstList n t l).length + 4 * (sliceList n 9 l).length + 3)
        + C * (if childList n t l = [] then 0 else prunedWork n (childList n t l)) := by
  have hlen := length_childList_le n l ht
  unfold roundTime childTime
  split_ifs
  · have hhelpers : h * ((firstList n t l).length + (sliceList n 9 l).length + 1)
        ≤ h * (4 * (firstList n t l).length + 4 * (sliceList n 9 l).length + 3) :=
      Nat.mul_le_mul_left h (by omega)
    omega
  · have hhelpers : h * ((firstList n t l).length + (sliceList n 9 l).length + 1)
          + h * ((firstList n t l).length + (childList n t l).length + 1)
          + h * ((sliceList n 9 l).length + (childList n t l).length + 1)
        ≤ h * (4 * (firstList n t l).length + 4 * (sliceList n 9 l).length + 3) := by
      rw [← Nat.mul_add, ← Nat.mul_add]
      exact Nat.mul_le_mul_left h (by omega)
    omega

/-- The lengths that the helpers handle in the ten rounds, added up. -/
theorem sum_helper_lengths (n : ℕ) (l : List ℕ) :
    ((List.range 10).map fun t =>
        4 * (firstList n t l).length + 4 * (sliceList n 9 l).length + 3).sum
      = 4 * segStart n l 9 + 40 * (sliceList n 9 l).length + 30 := by
  have hsum := sum_map_add_mul_add_mul (List.range 10) (4 * (sliceList n 9 l).length + 3) 4 0
    (fun t => (firstList n t l).length) (fun _ => 0)
  simp only [Nat.zero_mul, Nat.add_zero, List.length_range, sum_length_firstList] at hsum
  have hterms : ((List.range 10).map fun t =>
        4 * (firstList n t l).length + 4 * (sliceList n 9 l).length + 3)
      = (List.range 10).map fun t =>
        4 * (sliceList n 9 l).length + 3 + 4 * (firstList n t l).length :=
    List.map_congr_left fun t _ => by ring
  rw [hterms, hsum]
  ring

/-- The program takes at most 50 h + 2000 steps for each call and for each code passed to a
call. -/
theorem prunedTime_le (h n : ℕ) : ∀ {l : List ℕ}, l.Pairwise (· < ·) → (∀ c ∈ l, c < 10 ^ n) →
    prunedTime h n l ≤ (50 * h + 2000) * prunedWork n l := by
  induction n with
  | zero =>
    intro l _ _
    have hexpand : (50 * h + 2000) * (l.length + 1)
        = 50 * (h * (l.length + 1)) + 2000 * (l.length + 1) := by ring
    simp only [prunedTime, prunedWork, callSizes, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.add_zero]
    omega
  | succ n ih =>
    intro l hl hlt
    -- The ten rounds, added up.
    have hrounds := List.sum_le_sum fun t (ht : t ∈ List.range 10) =>
      roundTime_le h (50 * h + 2000) n t l (List.mem_range.mp ht)
        (ih (pairwise_childList hl t) (lt_of_mem_childList hl t))
    rw [sum_map_add_mul_add_mul (List.range 10) 100 h (50 * h + 2000)
      (fun t => 4 * (firstList n t l).length + 4 * (sliceList n 9 l).length + 3),
      sum_helper_lengths, List.length_range] at hrounds
    have hnine : segStart n l 9 + (sliceList n 9 l).length = l.length := by
      rw [← segStart_succ]
      exact segStart_ten hl hlt
    rw [prunedTime, prunedWork_succ]
    generalize ((List.range 10).map fun t =>
      if childList n t l = [] then 0 else prunedWork n (childList n t l)).sum = W at hrounds ⊢
    -- All lengths are at most the length of the list.
    have hhelpers : h * (l.length + 11) + h * ((sliceList n 9 l).length + 1)
          + h * (4 * segStart n l 9 + 40 * (sliceList n 9 l).length + 30)
        ≤ h * (50 * (l.length + 1)) := by
      rw [← Nat.mul_add, ← Nat.mul_add]
      exact Nat.mul_le_mul_left h (by omega)
    have hexpand : (50 * h + 2000) * (l.length + 1 + W)
        = h * (50 * (l.length + 1)) + 2000 * (l.length + 1) + (50 * h + 2000) * W := by ring
    omega

end Light.Sec2

end
end

section

/-!
# Theorem 5 as a program: the pruned recursion on every tile

Section 2.4.4: "for each tile T with W_T ≠ ∅, we run Pruned(W_T)".

The wanted positions have been sorted by tile and, within a tile, by code.  The codes of the tile
number t = β nB + β' are the cells START[t], …, START[t+1] - 1 of SC.  runTiles walks over all
tiles; for each tile with START[t] < START[t+1] it calls the pruned recursion on the encodings of
the row band β and of the column band β', and the values land in the same cells of SV.

* The memory.  `TilesInv` says which tiles are done.  What the call for a tile assumes holds
  (`TilesPre.tile`), and the call finishes the tile (`TilesInv.of_call`); a tile without wanted
  positions is finished as it is (`TilesInv.of_empty`).
* The program.  `runTile_ends` treats one tile, `runTilesInner_ends` the tiles of a row band,
  `runBand_ends` a row band, and `runTiles_entry` all of them.
-/

@[expose] public section

namespace Light.Sec2

open ThreeSumApsp

/-! ## What the callers may assume

`RunTilesSpec` says what a call of procedure `pRunTiles` does, and in how many steps: a constant c
times a shape that depends on the sizes. -/

/-- The work of the pruned recursion on a tile: nothing if the tile has no wanted position. -/
def tileWork (L : ℕ) (codes : List ℕ) : ℕ := if codes = [] then 0 else Spec.prunedWork L codes

/-- The shape of the running time of runTiles. -/
def tilesShape (nB L : ℕ) (codes : ℕ → List ℕ) : ℕ :=
  nB * nB + nB + 1 + ∑ β ∈ Finset.range nB, ∑ β' ∈ Finset.range nB, tileWork L (codes (β * nB + β'))

/-- The arguments of runTiles, with the data behind them.  EA β and EB β' are the encodings of the
bands, which stand at enca and encb, one behind the other; s t = START[t]; codes t are the codes of
tile t; w is the number of wanted positions; A and B bound the numbers in the encodings. -/
structure TilesArgs : Type where
  (nB L enca encb start sc sv sp p10 : ℕ)
  (w : ℕ) (EA EB : ℕ → List ℤ) (s : ℕ → ℕ) (codes : ℕ → List ℕ) (A B : ℤ)

/-- The values of the arguments of runTiles. -/
abbrev TilesArgs.vals (x : TilesArgs) : List ℤ :=
  [x.nB, x.L, (10 ^ x.L : ℕ), x.enca, x.encb, x.start, x.sc, x.sv, x.sp, x.p10]

/-- What runTiles assumes.  Everything that is read lies below SV; then come the w cells of SV and,
from sp on, the stack of the pruned recursion. -/
structure TilesPre (lim : Limits) (μ : ℕ → ℤ) (x : TilesArgs) : Prop where
  hp10 : Seg μ x.p10 (powList 10 (x.L + 1))
  hea : ∀ β < x.nB, Seg μ (x.enca + β * 10 ^ x.L) (x.EA β)
  heb : ∀ β < x.nB, Seg μ (x.encb + β * 10 ^ x.L) (x.EB β)
  lea : ∀ β < x.nB, (x.EA β).length = 10 ^ x.L
  leb : ∀ β < x.nB, (x.EB β).length = 10 ^ x.L
  hstart : ∀ t ≤ x.nB * x.nB, μ (x.start + t) = x.s t
  mono : ∀ t < x.nB * x.nB, x.s t ≤ x.s (t + 1)
  s_le : x.s (x.nB * x.nB) ≤ x.w
  hcodes : ∀ t < x.nB * x.nB, SegN μ (x.sc + x.s t) (x.codes t)
  lcodes : ∀ t < x.nB * x.nB, (x.codes t).length = x.s (t + 1) - x.s t
  sorted : ∀ t < x.nB * x.nB, (x.codes t).Pairwise (· < ·)
  small : ∀ t < x.nB * x.nB, ∀ c ∈ x.codes t, c < 10 ^ x.L
  boundA : ∀ β < x.nB, AbsLe (x.EA β) x.A
  boundB : ∀ β < x.nB, AbsLe (x.EB β) x.B
  room : 10 ^ x.L * (x.A * x.B) ≤ lim.word
  ten : ((10 ^ (x.L + 1) : ℕ) : ℤ) ≤ lim.word
  p10_le : x.p10 + (x.L + 1) ≤ x.sc := by light_arith
  enca_le : x.enca + x.nB * 10 ^ x.L ≤ x.sc := by light_arith
  encb_le : x.encb + x.nB * 10 ^ x.L ≤ x.sc := by light_arith
  start_le : x.start + (x.nB * x.nB + 1) ≤ x.sc := by light_arith
  sc_le : x.sc + x.w ≤ x.sv := by light_arith
  sv_le : x.sv + x.w ≤ x.sp := by light_arith
  sp_le : x.sp + x.L * (3 * x.w + 11) ≤ lim.space := by light_arith

/-- runTiles(nB, L, T, enca, encb, start, sc, sv, sp, p10), with T = 10^L: for every tile (β, β')
the values of the pruned recursion at the codes of the tile, in the cells of SV that correspond to
the cells of SC with these codes.  Only the w cells of SV and the stack may have changed. -/
def RunTilesSpec (lim : Limits) (P : Program) (c : ℕ) : Prop :=
  ∀ (x : TilesArgs) (μ : ℕ → ℤ), TilesPre lim μ x →
    ∀ d, d + (x.L + 2) ≤ lim.depth →
    Meets lim P pRunTiles d x.vals μ (c * tilesShape x.nB x.L x.codes) fun _ μ' =>
      (∀ β < x.nB, ∀ β' < x.nB, Seg μ' (x.sv + x.s (β * x.nB + β'))
        (Spec.prunedList (x.EA β) (x.EB β') x.L 0 (x.codes (β * x.nB + β'))))
      ∧ SameOutside2 μ μ' x.sv x.w x.sp (x.L * (3 * x.w + 11))

/-! ## The program -/

namespace TilesLocal

/-- The number nB of bands. -/
abbrev NB : ℕ := 0
/-- The number L of levels. -/
abbrev LL : ℕ := 1
/-- T = 10^L, the length of an encoding. -/
abbrev TT : ℕ := 2
/-- The encoding of the row band β. -/
abbrev PEA : ℕ := 3
/-- The encodings of the column bands. -/
abbrev ENCB : ℕ := 4
/-- The address of START[t]. -/
abbrev PST : ℕ := 5
/-- The codes, sorted. -/
abbrev SC : ℕ := 6
/-- The values. -/
abbrev SV : ℕ := 7
/-- The stack of the pruned recursion. -/
abbrev SP : ℕ := 8
/-- The table of the powers of ten. -/
abbrev P10 : ℕ := 9
/-- The row band β. -/
abbrev CB : ℕ := 10
/-- The column band β'. -/
abbrev CC : ℕ := 11
/-- The encoding of the column band β'. -/
abbrev PEB : ℕ := 12
/-- START[t]. -/
abbrev S0 : ℕ := 13
/-- START[t + 1]. -/
abbrev S1 : ℕ := 14
/-- A result that is not used. -/
abbrev RES : ℕ := 15

end TilesLocal

open TilesLocal

/-- One tile: the pruned recursion is called if the tile has wanted positions; then the column band,
its encoding and the address of START[t] move on. -/
def runTile : Stmt :=
  .set S0 (M (v PST)) ;; .set S1 (M (v PST +' k 1)) ;;
  .ite (v S0 <' v S1)
    (.call pPruned [v LL, v PEA, v PEB, v SC +' v S0, v S1 -' v S0, v SV +' v S0, v SP, v P10] RES)
    .skip ;;
  .set CC (v CC +' k 1) ;; .set PEB (v PEB +' v TT) ;; .set PST (v PST +' k 1)

/-- The tiles of one row band. -/
def runTilesInner : Stmt :=
  .while (v CC <' v NB) runTile

/-- One row band. -/
def runBand : Stmt :=
  .set CC (k 0) ;; .set PEB (v ENCB) ;; runTilesInner ;; .set CB (v CB +' k 1) ;;
  .set PEA (v PEA +' v TT)

/-- runTiles(nB, L, T, enca, encb, start, sc, sv, sp, p10). -/
def runTilesBody : Stmt :=
  .set CB (k 0) ;;
  .while (v CB <' v NB) runBand

/-! ## The memory -/

variable {lim : Limits} {x : TilesArgs} {μ μ' : ℕ → ℤ} {β i : ℕ}

namespace TilesPre

/-- The table START increases. -/
theorem s_mono (pre : TilesPre lim μ x) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ x.nB * x.nB) :
    x.s a ≤ x.s b := by
  induction hab with
  | refl => exact le_rfl
  | step h ih => exact (ih (by omega)).trans (pre.mono _ (by omega))

/-- The entries of START are at most w. -/
theorem s_le_w (pre : TilesPre lim μ x) {a : ℕ} (ha : a ≤ x.nB * x.nB) : x.s a ≤ x.w :=
  (pre.s_mono ha le_rfl).trans pre.s_le

/-- What runTiles reads lies below SV. -/
theorem keep (pre : TilesPre lim μ x) (hs : Kept μ μ' x.sv := by light_keep) :
    TilesPre lim μ' x := by
  light_facts pre
  have band : ∀ β < x.nB, β * 10 ^ x.L + 10 ^ x.L ≤ x.nB * 10 ^ x.L := fun β hβ =>
    Nat.mul_add_le_mul hβ le_rfl
  exact
    { pre with
      hp10 := pre.hp10.keep
      hea := fun β hβ => by have := band β hβ; have := pre.lea β hβ; exact (pre.hea β hβ).keep
      heb := fun β hβ => by have := band β hβ; have := pre.leb β hβ; exact (pre.heb β hβ).keep
      hstart := fun t ht => (hs _ (by omega)).trans (pre.hstart t ht)
      hcodes := fun t ht => by
        have := pre.lcodes t ht
        have := pre.s_le_w (a := t + 1) (by omega)
        exact (pre.hcodes t ht).keep }

/-- The list of the values of a tile is as long as the list of its codes. -/
theorem lvals (pre : TilesPre lim μ x) {b b' : ℕ} (hb : b < x.nB) (hb' : b' < x.nB) :
    (Spec.prunedList (x.EA b) (x.EB b') x.L 0 (x.codes (b * x.nB + b'))).length
      = x.s (b * x.nB + b' + 1) - x.s (b * x.nB + b') := by
  rw [length_prunedList (x.EA b) (x.EB b') x.L 0 (pre.sorted _ (Nat.mul_add_lt_mul hb hb'))
    (pre.small _ (Nat.mul_add_lt_mul hb hb')), pre.lcodes _ (Nat.mul_add_lt_mul hb hb')]

/-- The window of a tile that comes before the tile (β, i) ends at or before the window of that
tile. -/
theorem window_le (pre : TilesPre lim μ x) (hβ : β < x.nB) (hi : i < x.nB) {b b' : ℕ}
    (hb' : b' < x.nB) (h : b < β ∨ (b = β ∧ b' < i)) :
    x.s (b * x.nB + b' + 1) ≤ x.s (β * x.nB + i) := by
  have ht := Nat.mul_add_lt_mul hβ hi
  refine pre.s_mono ?_ ht.le
  rcases h with h | ⟨rfl, h⟩
  · have := Nat.mul_add_lt_mul (n := x.nB) h hb'
    omega
  · omega

end TilesPre

/-- The memory when the tiles before (β, i) are done: only SV and the stack have changed, and the
windows of the tiles that are done hold their values. -/
structure TilesInv (x : TilesArgs) (μ : ℕ → ℤ) (β i : ℕ) (μ' : ℕ → ℤ) : Prop where
  frame : SameOutside2 μ μ' x.sv x.w x.sp (x.L * (3 * x.w + 11))
  done : ∀ b < x.nB, ∀ b' < x.nB, (b < β ∨ (b = β ∧ b' < i)) →
    Seg μ' (x.sv + x.s (b * x.nB + b'))
      (Spec.prunedList (x.EA b) (x.EB b') x.L 0 (x.codes (b * x.nB + b')))

/-- What is read has not changed. -/
theorem TilesPre.unchanged (pre : TilesPre lim μ x) (inv : TilesInv x μ β i μ') :
    TilesPre lim μ' x := by
  light_facts pre inv
  exact pre.keep

/-- The arguments of the call of pruned for the tile (β, i). -/
@[simp]
def TilesArgs.tile (x : TilesArgs) (β i : ℕ) : PrunedArgs where
  aEA := x.enca + β * 10 ^ x.L
  aEB := x.encb + i * 10 ^ x.L
  base := 0
  l := x.sc + x.s (β * x.nB + i)
  out := x.sv + x.s (β * x.nB + i)
  sp := x.sp
  p10 := x.p10
  Lmax := x.L
  EA := x.EA β
  EB := x.EB i
  codes := x.codes (β * x.nB + i)
  A := x.A
  B := x.B

/-- The arithmetic of the tile (β, i): its window lies within the w cells, its two encodings within
the encodings of all bands, and its stack within the stack for w codes. -/
structure TileSizes (x : TilesArgs) (β i : ℕ) : Prop where
  tile_lt : β * x.nB + i < x.nB * x.nB
  len : (x.codes (β * x.nB + i)).length = x.s (β * x.nB + i + 1) - x.s (β * x.nB + i)
  mono : x.s (β * x.nB + i) ≤ x.s (β * x.nB + i + 1)
  last : x.s (β * x.nB + i + 1) ≤ x.w
  lenA : (x.EA β).length = 10 ^ x.L
  lenB : (x.EB i).length = 10 ^ x.L
  bandA : β * 10 ^ x.L + 10 ^ x.L ≤ x.nB * 10 ^ x.L
  bandB : i * 10 ^ x.L + 10 ^ x.L ≤ x.nB * 10 ^ x.L
  stack : x.L * (3 * (x.codes (β * x.nB + i)).length + 11) ≤ x.L * (3 * x.w + 11)

/-- The inequalities of the tile (β, i) follow from what runTiles assumes. -/
theorem TilesPre.sizes (pre : TilesPre lim μ x) (hβ : β < x.nB) (hi : i < x.nB) :
    TileSizes x β i := by
  have ht := Nat.mul_add_lt_mul hβ hi
  have hlen := pre.lcodes _ ht
  have hlast := pre.s_le_w (a := β * x.nB + i + 1) (by omega)
  exact ⟨ht, hlen, pre.mono _ ht, hlast, pre.lea β hβ, pre.leb i hi, Nat.mul_add_le_mul hβ le_rfl,
    Nat.mul_add_le_mul hi le_rfl, Nat.mul_le_mul_left _ (by omega)⟩

section Tile

variable (pre : TilesPre lim μ x) (inv : TilesInv x μ β i μ') (hβ : β < x.nB) (hi : i < x.nB)
include pre inv hβ hi

/-- What the call for the tile (β, i) assumes holds. -/
theorem TilesPre.tile : PrunedPre lim μ' x.L (x.tile β i) := by
  have pre' := pre.unchanged inv
  light_facts pre (pre.sizes hβ hi)
  exact
    { powers := pre'.hp10
      encA := pre'.hea β hβ
      encB := pre'.heb i hi
      list := pre'.hcodes _ (Nat.mul_add_lt_mul hβ hi)
      sorted := pre.sorted _ (Nat.mul_add_lt_mul hβ hi)
      lt := pre.small _ (Nat.mul_add_lt_mul hβ hi)
      boundA := pre.boundA β hβ
      boundB := pre.boundB i hi
      word := pre.room
      pow := pre.ten }

/-- After the call the tile (β, i) is done. -/
theorem TilesInv.of_call {μ'' : ℕ → ℤ}
    (hvalues : Seg μ'' (x.sv + x.s (β * x.nB + i))
      (Spec.prunedList (x.EA β) (x.EB i) x.L 0 (x.codes (β * x.nB + i))))
    (hframe : SameOutside2 μ' μ'' (x.sv + x.s (β * x.nB + i)) (x.codes (β * x.nB + i)).length x.sp
      (x.L * (3 * (x.codes (β * x.nB + i)).length + 11))) :
    TilesInv x μ β (i + 1) μ'' := by
  light_facts pre (pre.sizes hβ hi) inv
  refine ⟨by light_keep, fun b hb b' hb' h => ?_⟩
  by_cases hnew : b = β ∧ b' = i
  · obtain ⟨rfl, rfl⟩ := hnew
    exact hvalues
  · have hold : b < β ∨ (b = β ∧ b' < i) := by omega
    have hwindow := pre.window_le hβ hi hb' hold
    have hlen := pre.lvals hb hb'
    exact (inv.done b hb b' hb' hold).keep

/-- A tile without wanted positions is done as it is. -/
theorem TilesInv.of_empty (hempty : x.s (β * x.nB + i + 1) = x.s (β * x.nB + i)) :
    TilesInv x μ β (i + 1) μ' := by
  refine ⟨inv.frame, fun b hb b' hb' h => ?_⟩
  by_cases hnew : b = β ∧ b' = i
  · obtain ⟨rfl, rfl⟩ := hnew
    intro j hj
    rw [pre.lvals hb hb'] at hj
    omega
  · exact inv.done b hb b' hb' (by omega)

end Tile

/-- When the tiles of the row band β are done, the next row band begins. -/
theorem TilesInv.next_band (inv : TilesInv x μ β x.nB μ') : TilesInv x μ (β + 1) 0 μ' :=
  ⟨inv.frame, fun b hb b' hb' _ => inv.done b hb b' hb' (by omega)⟩

/-! ## One tile -/

variable {P : Program} {c e : ℕ}

/-- The state of runTiles: pa, pt and pb are the addresses of the encoding of the row band, of
START[t] and of the encoding of the column band; s0, s1 and res are what the locals S0, S1 and RES
hold. -/
abbrev tilesState (x : TilesArgs) (pa pt β i pb : ℕ) (s0 s1 res : ℤ) (μ' : ℕ → ℤ) : State :=
  ⟨frame [x.nB, x.L, (10 ^ x.L : ℕ), pa, x.encb, pt, x.sc, x.sv, x.sp, x.p10, β, i, pb, s0, s1,
    res], μ'⟩

/-- The invariant of the loop over the tiles of the row band β, before the tile (β, i). -/
def TileLoop (x : TilesArgs) (μ : ℕ → ℤ) (β i : ℕ) (σ : State) : Prop :=
  ∃ (s0 s1 res : ℤ) (μ' : ℕ → ℤ),
    σ = tilesState x (x.enca + β * 10 ^ x.L) (x.start + (β * x.nB + i)) β i
      (x.encb + i * 10 ^ x.L) s0 s1 res μ' ∧
    TilesInv x μ β i μ'

/-- The end of a round: the column band, its encoding and the address of START[t] move on. -/
theorem runTileTail_ends (std : Std lim) (pre : TilesPre lim μ x) (hβ : β < x.nB) (hi : i < x.nB)
    (s0 s1 res : ℤ) (inv : TilesInv x μ β (i + 1) μ') :
    Ends lim P e (.set CC (v CC +' k 1) ;; .set PEB (v PEB +' v TT) ;; .set PST (v PST +' k 1))
      (tilesState x (x.enca + β * 10 ^ x.L) (x.start + (β * x.nB + i)) β i
        (x.encb + i * 10 ^ x.L) s0 s1 res μ') 12
      (TileLoop x μ β (i + 1)) := by
  light_facts std pre (pre.sizes hβ hi)
  have hnB : x.nB ≤ x.nB * x.nB := Nat.le_mul_self x.nB
  -- β' := β' + 1
  light_set (i + 1 : ℕ)
  -- peb := peb + T
  refine Ends.setToThen (x.encb + (i + 1) * 10 ^ x.L : ℕ) ?_
    (by rw [Nat.succ_mul]; generalize 10 ^ x.L = T at *; simp [abs_le]; omega)
  -- pst := pst + 1
  light_set (x.start + (β * x.nB + (i + 1)) : ℕ)
  exact ⟨s0, s1, res, μ', rfl, inv⟩

/-- **One tile.** -/
theorem runTile_ends (std : Std lim) (pruned : PrunedSpec lim P c) (he : e + x.L + 2 ≤ lim.depth)
    (pre : TilesPre lim μ x) (hβ : β < x.nB) (hi : i < x.nB) {σ : State}
    (hσ : TileLoop x μ β i σ) :
    Ends lim P e runTile σ (40 + c * tileWork x.L (x.codes (β * x.nB + i)))
      (TileLoop x μ β (i + 1)) := by
  obtain ⟨s0, s1, res, μ', rfl, inv⟩ := hσ
  light_facts std pre (pre.sizes hβ hi)
  have pre' := pre.unchanged inv
  have ht := Nat.mul_add_lt_mul hβ hi
  have hlen := pre.lcodes _ ht
  have hread₀ := pre'.hstart (β * x.nB + i) ht.le
  have hread₁ := pre'.hstart (β * x.nB + i + 1) ht
  have haddr₀ : ((x.start : ℤ) + (β * x.nB + i)).toNat = x.start + (β * x.nB + i) := by omega
  have haddr₁ : ((x.start : ℤ) + (β * x.nB + i) + 1).toNat = x.start + (β * x.nB + i + 1) := by
    omega
  unfold runTile
  -- s0 := mem[pst]; s1 := mem[pst + 1]
  light_set (x.s (β * x.nB + i) : ℕ) using haddr₀, hread₀
  light_set (x.s (β * x.nB + i + 1) : ℕ) using haddr₁, hread₁
  -- if s0 < s1
  refine Ends.iteThen (fun hlt => ?_) (fun hge => ?_)
  · replace hlt : x.s (β * x.nB + i) < x.s (β * x.nB + i + 1) := by simpa using hlt
    have hne : x.codes (β * x.nB + i) ≠ [] := fun h => by simp [h] at hlen; omega
    rw [tileWork, if_neg hne]
    -- res := pruned(L, pea, peb, sc + s0, s1 - s0, sv + s0, sp, p10)
    light_call (pruned x.L (x.tile β i) μ' (pre.tile inv hβ hi) _ (by omega)) using hlen
      with r μ'' ⟨hvalues, hframe⟩
    light_piece (runTileTail_ends std pre hβ hi _ _ r (inv.of_call pre hβ hi hvalues hframe))
  · replace hge : x.s (β * x.nB + i + 1) = x.s (β * x.nB + i) := by
      have : ¬ x.s (β * x.nB + i) < x.s (β * x.nB + i + 1) := by simpa using hge
      omega
    -- skip
    refine Ends.next 0 (Ends.skip ?_)
    light_piece (runTileTail_ends std pre hβ hi _ _ res (inv.of_empty pre hβ hi hge))

/-! ## The two loops -/

/-- The time of the tiles of one row band. -/
def innerTime (c nB L : ℕ) (codes : ℕ → List ℕ) (β : ℕ) : ℕ :=
  ∑ i ∈ Finset.range nB, (4 + (40 + c * tileWork L (codes (β * nB + i)))) + 4

/-- The tiles of one row band. -/
theorem runTilesInner_ends (std : Std lim) (pruned : PrunedSpec lim P c)
    (he : e + x.L + 2 ≤ lim.depth) (pre : TilesPre lim μ x) (hβ : β < x.nB) {σ : State}
    (hσ : TileLoop x μ β 0 σ) :
    Ends lim P e runTilesInner σ (innerTime c x.nB x.L x.codes β) (TileLoop x μ β x.nB) := by
  -- while β' < nB
  refine (Ends.while (TileLoop x μ β) x.nB
    (fun i => 40 + c * tileWork x.L (x.codes (β * x.nB + i))) hσ ?round ?done).mono
    (le_of_eq (by simp only [Cond.cost, Expr.cost, innerTime])) fun _ h => h
  case round =>
    intro i σ hi hσ
    obtain ⟨s0, s1, res, μ', rfl, -⟩ := id hσ
    exact ⟨⟨trivial, trivial⟩, by simpa using hi, runTile_ends std pruned he pre hβ hi hσ⟩
  case done =>
    intro σ hσ
    obtain ⟨s0, s1, res, μ', rfl, -⟩ := id hσ
    exact ⟨⟨trivial, trivial⟩, by simp, hσ⟩

/-- The invariant of the loop over the row bands, before the row band β. -/
def BandLoop (x : TilesArgs) (μ : ℕ → ℤ) (β : ℕ) (σ : State) : Prop :=
  ∃ (i pb : ℕ) (s0 s1 res : ℤ) (μ' : ℕ → ℤ),
    σ = tilesState x (x.enca + β * 10 ^ x.L) (x.start + β * x.nB) β i pb s0 s1 res μ' ∧
    TilesInv x μ β 0 μ'

/-- **One row band.** -/
theorem runBand_ends (std : Std lim) (pruned : PrunedSpec lim P c) (he : e + x.L + 2 ≤ lim.depth)
    (pre : TilesPre lim μ x) (hβ : β < x.nB) {σ : State} (hσ : BandLoop x μ β σ) :
    Ends lim P e runBand σ (12 + innerTime c x.nB x.L x.codes β) (BandLoop x μ (β + 1)) := by
  obtain ⟨i, pb, s0, s1, res, μ', rfl, inv⟩ := hσ
  light_facts std pre
  have hband : β * 10 ^ x.L + 10 ^ x.L ≤ x.nB * 10 ^ x.L := Nat.mul_add_le_mul hβ le_rfl
  have hnB : x.nB ≤ x.nB * x.nB := Nat.le_mul_self x.nB
  unfold runBand
  -- β' := 0; peb := encb
  light_set (0 : ℕ)
  light_set (x.encb + 0 * 10 ^ x.L : ℕ)
  -- the tiles of the row band
  light_piece (runTilesInner_ends std pruned he pre hβ
    ⟨s0, s1, res, μ', rfl, inv⟩) with _ ⟨s0', s1', res', μ'', rfl, inv'⟩
  -- β := β + 1
  light_set (β + 1 : ℕ)
  -- pea := pea + T
  refine Ends.setTo (x.enca + (β + 1) * 10 ^ x.L : ℕ) ?_
    (by rw [Nat.succ_mul]; generalize 10 ^ x.L = T at *; simp [abs_le]; omega)
  exact ⟨x.nB, x.encb + x.nB * 10 ^ x.L, s0', s1', res', μ'', by rw [Nat.succ_mul β x.nB]; rfl,
    inv'.next_band⟩

/-- The time of the loop over the row bands is within the shape. -/
theorem sum_innerTime_le (c nB L : ℕ) (codes : ℕ → List ℕ) :
    2 + (∑ β ∈ Finset.range nB, (4 + (12 + innerTime c nB L codes β)) + 4)
      ≤ (c + 60) * tilesShape nB L codes := by
  simp only [innerTime, tilesShape, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    smul_eq_mul, ← Finset.mul_sum]
  generalize ∑ β ∈ Finset.range nB, ∑ i ∈ Finset.range nB, tileWork L (codes (β * nB + i)) = S
  have hsplit : (c + 60) * (nB * nB + nB + 1 + S)
      = c * (nB * nB + nB + 1) + c * S + 60 * (nB * nB + nB + 1 + S) := by ring
  have hfour : nB * (nB * 4) = 4 * (nB * nB) := by ring
  have hforty : nB * (nB * 40) = 40 * (nB * nB) := by ring
  have hnonneg := Nat.zero_le (c * (nB * nB + nB + 1))
  omega

/-- **runTiles** does what `RunTilesSpec` says: for every tile the values of the pruned recursion
stand in SV, and only SV and the stack have changed.  The constant of the time is that of the pruned
recursion plus 60. -/
theorem runTiles_entry (std : Std lim) (hP : P[pRunTiles]? = some runTilesBody)
    (pruned : PrunedSpec lim P c) {c' : ℕ} (hc : c + 60 ≤ c') : RunTilesSpec lim P c' := by
  intro x μ pre d hd
  have h100 := std.const_le
  have hT := sum_innerTime_le c x.nB x.L x.codes
  refine .mono_const (.of_body hP ?_) hc
  unfold runTilesBody
  -- β := 0
  light_set (0 : ℕ)
  -- while β < nB
  refine (Ends.while (BandLoop x μ) x.nB (fun β => 12 + innerTime c x.nB x.L x.codes β) ?start
    ?round ?done).mono ?time fun _ h => h
  case start =>
    refine ⟨0, 0, 0, 0, 0, μ, ?_, .refl, fun _ _ _ _ h => by omega⟩
    rw [tilesState, Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.add_zero,
      ← frame_append_zeros _ 5]
    rfl
  case round =>
    intro β σ hβ hσ
    obtain ⟨i, pb, s0, s1, res, μ', rfl, -⟩ := id hσ
    exact ⟨⟨trivial, trivial⟩, by simpa using hβ,
      runBand_ends std pruned (e := d) (by omega) pre hβ hσ⟩
  case done =>
    rintro _ ⟨i, pb, s0, s1, res, μ', rfl, inv⟩
    exact ⟨⟨trivial, trivial⟩, by simp, fun b hb b' hb' => inv.done b hb b' hb' (Or.inl hb),
      inv.frame⟩
  case time =>
    simp only [Cond.cost, Expr.cost, Nat.reduceAdd]
    omega

end Light.Sec2

end
end

section

/-!
# Theorem 5 in the light language: the running time, added up

Pure mathematics: no program occurs here.  thm5Shape p w work is the shape of the running time of
the program for Theorem 5.  For the parameters of Section 2.4.4, L = 19 m, and under the hypotheses
of Theorem 5, N ≥ D^18 and at most N²/√D wanted positions, it is at most a numeral times L
N² / D^{1/18} (thm5Shape_le), which is below the bound O(N² log² D / D^{1/18}) of the theorem
(thm5Shape_le_of_wanted).

The proof follows "The cost" in Section 2.4.4.  The shape is a polynomial in the sizes
(thm5Shape_eq), each term of which is a basic quantity times at most L + 1 (shapeOf_le).  The basic
quantities are at most a numeral times X = N² / D^{1/18}: the subsets, tiles and wanted positions
(minutiae_le), the encodings (encodings_le), the entries of the input arrays (bandArrays_le), the
leaves that the pruned recursions visit (work5_le), and N itself (le_rate).
-/

@[expose] public section

namespace Light.Sec2

open ThreeSumApsp

/-- The work of the pruned recursions of all tiles, for a set W of wanted positions. -/
def work5 {m N : ℕ} (lay : Layout (19 * m) m) (W : Finset (Fin N × Fin N)) : ℕ :=
  ∑ β ∈ Finset.range (numBands (19 * m) m N), ∑ β' ∈ Finset.range (numBands (19 * m) m N),
    tileWork (19 * m) (Spec.codesOf (wantedStrings lay W β β'))

/-- D^{-1/18} N² is N² / D^{1/18}. -/
theorem rate_eq (m N : ℕ) (k : ℝ) :
    k * (D m : ℝ) ^ (-(1 / 18 : ℝ)) * (N : ℝ) ^ 2 = k * ((N : ℝ) ^ 2 / (D m : ℝ) ^ (1 / 18 : ℝ)) :=
      by
  rw [Real.rpow_neg (Nat.cast_nonneg _)]
  ring

/-- Section 2.4.4: the work of the pruned recursions is at most 66 (L + 1) N² / D^{1/18}: it is at
most 2 (L + 1) for each leaf that contributes to a wanted entry, and there are at most 33 N² /
D^{1/18} such leaves. -/
theorem work5_le {m N : ℕ} (lay : Layout (19 * m) m) (W : Finset (Fin N × Fin N))
    (hN : D m ^ 18 ≤ N)
    (hW : W.card * 2 ^ m ≤ N ^ 2) :
    (work5 lay W : ℝ) ≤ 66 * ((19 * (m : ℝ) + 1) * ((N : ℝ) ^ 2 / (D m : ℝ) ^ (1 / 18 : ℝ))) := by
  have hone : ∀ U : Finset (OutStr (19 * m)), tileWork (19 * m) (Spec.codesOf U) ≤ 2 *
    ((19 * m + 1) * (Leaves U).card) := by
    intro U
    unfold tileWork
    split_ifs with h
    · exact Nat.zero_le _
    · exact Spec.prunedWork_le U (Finset.nonempty_iff_ne_empty.2 fun he => h
        ((Spec.codesOf_eq_nil U).2 he))
  have hsum : work5 lay W
      ≤ 2 * ((19 * m + 1) * ∑ T ∈ tiles (19 * m) m N, (Leaves (wantedStrings lay W T.1 T.2)).card)
        := by
    unfold work5 tiles
    rw [Finset.sum_product, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun β _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun β' _ => hone _
  have hleaves := Theorem5.total_leaves lay W hN hW
  rw [rate_eq] at hleaves
  have hcast : (work5 lay W : ℝ)
      ≤ 2 * ((19 * (m : ℝ) + 1) * ((∑ T ∈ tiles (19 * m) m N,
        (Leaves (wantedStrings lay W T.1 T.2)).card : ℕ) : ℝ)) := by
    exact_mod_cast hsum
  have hm0 : (0 : ℝ) ≤ 19 * (m : ℝ) + 1 := by positivity
  have := mul_le_mul_of_nonneg_left hleaves hm0
  linarith

/-- The shape as a polynomial in the sizes: lo stands for L - m, d for D, n0 for N₀, k0 for
K₀ = ⌊√K⌋, and nB for the number of bands. -/
def shapeOf (L m lo N d n0 k0 nB w work : ℕ) : ℕ :=
  ((L + 1) ^ 2 + (k0 + 1) + (k0 * k0 + 1) * (L + 1) + (N + 1) * (lo + 1) + (d + 1) * (m + 1)
      + nB * (10 ^ L + (7 ^ L + (k0 * k0 * n0 * d + 1) * (L + 1))))
    + (w + 1) * (L + 1) + ((L + 1) * (w + 10) + nB * nB + 1) + (work + nB * nB + 1) + (w + 1)
    + (m + 1)

/-- The shape for the parameters of Theorem 5, as this polynomial. -/
theorem thm5Shape_eq (m N w work : ℕ) :
    thm5Shape (thm5Par m N) w work
      = shapeOf (19 * m) m (18 * m) N (D m) (N0 (19 * m) m) (K0 (19 * m) m) (numBands (19 * m) m N)
        w work := by
  have h : 19 * m - m = 18 * m := by omega
  simp only [thm5Shape, sharedShape, bandArrayShape, thm5Par, Par.Lo, Par.D, Par.N0, Par.K, Par.K0,
    Par.KK, Par.nB, Par.nT, Par.T,
    Par.S7, shapeOf, h]
  rfl

/-- Each basic quantity of the shape is at most a numeral times X, which stands for
N² / D^{1/18}; the work of the pruned recursions is at most a numeral times (L + 1) X. -/
structure ShapeBounds (m N d n0 k0 nB w work : ℕ) (X : ℝ) : Prop where
  one : 1 ≤ X
  levels : 19 * (m : ℝ) + 1 ≤ X
  subsets : (k0 : ℝ) * (k0 : ℝ) ≤ 18 * X
  root : (k0 : ℝ) ≤ 18 * X
  rows : (N : ℝ) ≤ X
  cols : (d : ℝ) ≤ X
  bands : (nB : ℝ) ≤ 18 * X
  tiles : (nB : ℝ) * (nB : ℝ) ≤ 18 * X
  arrays : (nB : ℝ) * (7 : ℝ) ^ (19 * m) ≤ 2 * X
  encodings : (nB : ℝ) * (10 : ℝ) ^ (19 * m) ≤ 2 * X
  entries : (nB : ℝ) * ((k0 : ℝ) * (k0 : ℝ) * (n0 : ℝ) * (d : ℝ)) ≤ 2 * X
  wanted : (w : ℝ) ≤ 18 * X
  recursions : (work : ℝ) ≤ 66 * ((19 * (m : ℝ) + 1) * X)

/-- The polynomial, bounded term by term: every term is one of the basic quantities, or one of them
times L + 1 = 19 m + 1, m + 1 or 18 m + 1. -/
theorem shapeOf_le {m N d n0 k0 nB w work : ℕ} {X : ℝ}
    (h : ShapeBounds m N d n0 k0 nB w work X) :
    (shapeOf (19 * m) m (18 * m) N d n0 k0 nB w work : ℝ) ≤ 300 * ((19 * (m : ℝ) + 1) * X) := by
  obtain ⟨hone, hlevels, hsubsets, hroot, hrows, hcols, hbands, htiles, harrays, hencodings,
    hentries, hwanted, hrecursions⟩ := h
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  -- the same bounds multiplied by m
  have mone := mul_le_mul_of_nonneg_left hone hm
  have mlevels := mul_le_mul_of_nonneg_left hlevels hm
  have msubsets := mul_le_mul_of_nonneg_left hsubsets hm
  have mrows := mul_le_mul_of_nonneg_left hrows hm
  have mcols := mul_le_mul_of_nonneg_left hcols hm
  have mbands := mul_le_mul_of_nonneg_left hbands hm
  have mentries := mul_le_mul_of_nonneg_left hentries hm
  have mwanted := mul_le_mul_of_nonneg_left hwanted hm
  have hmX : 0 ≤ (m : ℝ) * X := mul_nonneg hm (by linarith)
  unfold shapeOf
  push_cast
  generalize (7 : ℝ) ^ (19 * m) = s, (10 : ℝ) ^ (19 * m) = t, (m : ℝ) = M, (N : ℝ) = n,
    (d : ℝ) = d', (n0 : ℝ) = n0', (k0 : ℝ) = a, (nB : ℝ) = b, (w : ℝ) = ww, (work : ℝ) = wk at *
  linarith

/-- 19 m + 1 ≤ D^18. -/
theorem levels_le_pow (m : ℕ) : 19 * m + 1 ≤ D m ^ 18 := by
  have h1 : D m ^ 18 = 2 ^ (36 * m) := by
    unfold D
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]
    congr 1
    ring
  have h2 := Nat.lt_two_pow_self (n := 36 * m)
  rw [h1]
  omega

/-- 19 m + 1 ≤ 20 log D for m ≥ 1, since log D = m log 4 and log 4 ≥ 1. -/
theorem levels_le_log (m : ℕ) (hm : 1 ≤ m) : 19 * (m : ℝ) + 1 ≤ 20 * Real.log (D m) := by
  have h4 : 1 ≤ Real.log 4 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have hlog : Real.log (D m) = (m : ℝ) * Real.log 4 := by
    unfold D
    push_cast
    exact Real.log_pow 4 m
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [hlog]
  linarith [mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ m by linarith)]

/-! ## The clauses of Section 2.4.4, in terms of X = N² / D^{1/18} -/

section clauses

variable {m N : ℕ}

/-- D ≥ 1. -/
private theorem one_le_D : (1 : ℝ) ≤ D m := by exact_mod_cast Nat.one_le_pow m 4 (by norm_num)

/-- D^{1/18} ≤ D. -/
private theorem D_rpow_le : (D m : ℝ) ^ (1 / 18 : ℝ) ≤ D m := by
  simpa using Real.rpow_le_rpow_of_exponent_le one_le_D (show (1 / 18 : ℝ) ≤ 1 by norm_num)

/-- N ≤ N² / D^{1/18}, because D^{1/18} ≤ D ≤ N. -/
theorem le_rate (hN : D m ^ 18 ≤ N) : (N : ℝ) ≤ (N : ℝ) ^ 2 / (D m : ℝ) ^ (1 / 18 : ℝ) := by
  have hD1 : (1 : ℝ) ≤ D m := one_le_D
  have hDN : (D m : ℝ) ≤ N := by exact_mod_cast D_le_of_D_pow_le hN
  rw [le_div_iff₀ (by positivity), sq]
  exact mul_le_mul_of_nonneg_left (D_rpow_le.trans hDN) (Nat.cast_nonneg N)

/-- "O(L) operations per subset, per tile, and per position of W": there are at most
18 N² / D^{1/18} of these objects, for any number w ≤ N²/√D of wanted positions. -/
theorem minutiae_le {w : ℕ} (hN : D m ^ 18 ≤ N) (hw : w * 2 ^ m ≤ N ^ 2) :
    (K (19 * m) m : ℝ) + (numBands (19 * m) m N : ℝ) ^ 2 + w
      ≤ 18 * ((N : ℝ) ^ 2 / (D m : ℝ) ^ (1 / 18 : ℝ)) := by
  -- a set of w positions
  obtain ⟨W, -, hWc⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin N × Fin N))) (n := w) (by
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      calc w ≤ w * 2 ^ m := Nat.le_mul_of_pos_right _ (by positivity)
        _ ≤ N ^ 2 := hw
        _ = N * N := sq N)
  have htiles : (tiles (19 * m) m N).card = numBands (19 * m) m N ^ 2 := by simp [tiles, sq]
  have hmin := minutiae_total_le m N W hN (by rw [hWc]; exact hw)
  rw [htiles, hWc, rate_eq] at hmin
  exact_mod_cast hmin

/-- "the encodings cost […] O(2^{-m/9} N²) operations": the encodings of all row bands have at most
2 N² / D^{1/18} entries. -/
theorem encodings_le (hN : D m ^ 18 ≤ N) :
    (numBands (19 * m) m N : ℝ) * (10 : ℝ) ^ (19 * m)
      ≤ 2 * ((N : ℝ) ^ 2 / (D m : ℝ) ^ (1 / 18 : ℝ)) := by
  have henc := encodings_total_le m N hN
  rw [rate_eq] at henc
  push_cast at henc
  linarith

/-- The entries written into the input arrays of all the bands together:
n_B K₀² N₀ D = (padded N) · K₀ D ≤ 2N · N / D^{1/18}, because K₀ D² ≤ K N₀ ≤ N. -/
theorem bandArrays_le (hN : D m ^ 18 ≤ N) :
    (numBands (19 * m) m N : ℝ)
        * ((K0 (19 * m) m : ℝ) * (K0 (19 * m) m : ℝ) * (N0 (19 * m) m : ℝ) * (D m : ℝ))
      ≤ 2 * ((N : ℝ) ^ 2 / (D m : ℝ) ^ (1 / 18 : ℝ)) := by
  have hD1 : (1 : ℝ) ≤ D m := one_le_D
  have hr0 : 0 < (D m : ℝ) ^ (1 / 18 : ℝ) := by positivity
  have hrD : (D m : ℝ) ^ (1 / 18 : ℝ) ≤ D m := D_rpow_le
  have hDD : D m ^ 2 ≤ N0 (19 * m) m := by
    unfold D N0
    rw [show 19 * m - m = 18 * m by omega]
    calc (4 ^ m) ^ 2 = 16 ^ m := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ (3 ^ 18) ^ m := Nat.pow_le_pow_left (by norm_num) m
      _ = 3 ^ (18 * m) := (pow_mul 3 18 m).symm
  have hpad : (numBands (19 * m) m N : ℝ) * ((K0 (19 * m) m : ℝ) * (N0 (19 * m) m : ℝ))
      ≤ 2 * N := by exact_mod_cast padN_le_two_mul_of_D_pow_le m N hN
  have hKD : (K0 (19 * m) m : ℝ) * (D m : ℝ) ^ 2 ≤ N := by
    exact_mod_cast (Nat.mul_le_mul (Nat.sqrt_le_self _) hDD).trans
        (K_mul_N0_le m N hN)
  generalize (D m : ℝ) ^ (1 / 18 : ℝ) = r, (numBands (19 * m) m N : ℝ) = b,
    (N0 (19 * m) m : ℝ) = n0 at *
  have hK0 : (0 : ℝ) ≤ K0 (19 * m) m := Nat.cast_nonneg _
  generalize (K0 (19 * m) m : ℝ) = a, (D m : ℝ) = d at *
  have hKDr : a * d ≤ (N : ℝ) / r := by
    rw [le_div_iff₀ hr0]
    calc a * d * r ≤ a * d * d := mul_le_mul_of_nonneg_left hrD (mul_nonneg hK0 (by linarith))
      _ = a * d ^ 2 := by ring
      _ ≤ N := hKD
  calc b * (a * a * n0 * d) = b * (a * n0) * (a * d) := by ring
    _ ≤ 2 * N * ((N : ℝ) / r) := mul_le_mul hpad hKDr (mul_nonneg hK0 (by linarith)) (by positivity)
    _ = 2 * ((N : ℝ) ^ 2 / r) := by ring

end clauses

/-- **The shape of the running time is O(L N² / D^{1/18})**, in terms of numbers: w ≤ N²/√D wanted
positions, and work within the bound of work5_le. -/
theorem thm5Shape_le (m N w work : ℕ) (hN : D m ^ 18 ≤ N) (hw : w * 2 ^ m ≤ N ^ 2)
    (hwork : (work : ℝ)
      ≤ 66 * ((19 * (m : ℝ) + 1) * ((N : ℝ) ^ 2 / (D m : ℝ) ^ (1 / 18 : ℝ)))) :
    (thm5Shape (thm5Par m N) w work : ℝ)
      ≤ 300 * ((19 * (m : ℝ) + 1) * ((N : ℝ) ^ 2 / (D m : ℝ) ^ (1 / 18 : ℝ))) := by
  have hNX := le_rate hN
  have hmin := minutiae_le hN hw
  have henc := encodings_le hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast one_le_of_D_pow_le hN
  have hDN : (D m : ℝ) ≤ N := by exact_mod_cast D_le_of_D_pow_le hN
  have hLN : 19 * (m : ℝ) + 1 ≤ N := by exact_mod_cast (levels_le_pow m).trans hN
  have hKK : (K0 (19 * m) m : ℝ) * K0 (19 * m) m ≤ K (19 * m) m := by
    exact_mod_cast Nat.sqrt_le (K (19 * m) m)
  have hK0 : (K0 (19 * m) m : ℝ) ≤ K (19 * m) m := by
    exact_mod_cast Nat.sqrt_le_self (K (19 * m) m)
  have hB : (numBands (19 * m) m N : ℝ) ≤ (numBands (19 * m) m N : ℝ) ^ 2 := by
    exact_mod_cast Nat.le_self_pow (by norm_num) _
  have harr : (numBands (19 * m) m N : ℝ) * (7 : ℝ) ^ (19 * m)
      ≤ 2 * ((N : ℝ) ^ 2 / (D m : ℝ) ^ (1 / 18 : ℝ)) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
      (Nat.cast_nonneg _)).trans henc
  have hK : (0 : ℝ) ≤ K (19 * m) m := Nat.cast_nonneg _
  have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  have hBB : (0 : ℝ) ≤ (numBands (19 * m) m N : ℝ) ^ 2 := by positivity
  rw [thm5Shape_eq]
  exact shapeOf_le
    { one := by linarith
      levels := by linarith
      subsets := by linarith
      root := by linarith
      rows := hNX
      cols := by linarith
      bands := by linarith
      tiles := by linarith [sq (numBands (19 * m) m N : ℝ)]
      arrays := harr
      encodings := henc
      entries := bandArrays_le hN
      wanted := by linarith
      recursions := hwork }

/-- **The shape of the running time is O(N² log D / D^{1/18})**, for a set W of wanted positions. -/
theorem thm5Shape_le_log {m N : ℕ} (lay : Layout (19 * m) m) (W : Finset (Fin N × Fin N))
    (hm : 1 ≤ m) (hN : D m ^ 18 ≤ N) (hW : W.card * 2 ^ m ≤ N ^ 2) :
    (thm5Shape (thm5Par m N) W.card (work5 lay W) : ℝ)
      ≤ 6000 * ((N : ℝ) ^ 2 * Real.log (D m) / (D m : ℝ) ^ (1 / 18 : ℝ)) := by
  have h := thm5Shape_le m N W.card (work5 lay W) hN hW (work5_le lay W hN hW)
  have hlog := levels_le_log m hm
  have hX0 : 0 ≤ (N : ℝ) ^ 2 / (D m : ℝ) ^ (1 / 18 : ℝ) := by positivity
  have e1 : (N : ℝ) ^ 2 * Real.log (D m) / (D m : ℝ) ^ (1 / 18 : ℝ)
      = Real.log (D m) * ((N : ℝ) ^ 2 / (D m : ℝ) ^ (1 / 18 : ℝ)) := by ring
  rw [e1]
  generalize (N : ℝ) ^ 2 / (D m : ℝ) ^ (1 / 18 : ℝ) = X at h hX0 ⊢
  have h1 : (19 * (m : ℝ) + 1) * X ≤ 20 * Real.log (D m) * X :=
    mul_le_mul_of_nonneg_right hlog hX0
  linarith

/-- **The shape of the running time is within the bound of Theorem 5**, for a set W of wanted
positions. -/
theorem thm5Shape_le_of_wanted {m N : ℕ} (lay : Layout (19 * m) m) (W : Finset (Fin N × Fin N))
    (hm : 1 ≤ m) (hN : D m ^ 18 ≤ N) (hW : W.card * 2 ^ m ≤ N ^ 2) :
    (thm5Shape (thm5Par m N) W.card (work5 lay W) : ℝ)
      ≤ 6000 * ((N : ℝ) ^ 2 * Real.log (D m) ^ 2 / (D m : ℝ) ^ (1 / 18 : ℝ)) := by
  refine (thm5Shape_le_log lay W hm hN hW).trans ?_
  have hlog := levels_le_log m hm
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog1 : 1 ≤ Real.log (D m) := by linarith
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_self_pow₀ hlog1 (by norm_num)) (by positivity))
    (by positivity)) (by norm_num)

end Light.Sec2

end
end

section

/-!
# What encode computes, in the paper's terms

The result of encode is described by a recursion on positions in arrays (`encIdx`).  Here this is
linked with the definitions of the paper (Section 2.4.1) through arrays on strings as lists: if the
source holds an array on strings and the table holds the coefficients of the linear forms, then the
output holds the encoding of the array.

Both sides are treated at once, for an alphabet of seven variables with any coefficients:
`computeEncoding` is the procedure of Section 2.4.1 for such an alphabet,
`encIdx_eq_computeEncoding` says that the recursion on positions computes it, and `encode_str` is
the specification of encode in these terms. For the two alphabets of the paper the procedure gives
the two encodings (`computeEncoding_phi`, `computeEncoding_psi`).
-/

public section

open ThreeSumApsp

namespace Light.Sec2

open Finset ThreeSumApsp.Spec

/-! ## From positions to strings -/

section
variable {α : Type} [Fintype α] (e : α ≃ Fin 7) (coef : Term → α → ℤ)

/-- The recursion on positions computes the procedure of Section 2.4.1, if the array and the table
of coefficients are stored by digits. -/
private theorem encIdx_eq_computeEncoding {c : ℕ → ℤ}
    (hc : ∀ lam s, c (7 * (termIdx lam : ℕ) + (e s : ℕ)) = coef lam s) (L : ℕ)
    (A : (Fin L → α) → ℤ) {arr : ℕ → ℤ}
    (harr : ∀ j < 7 ^ L, arr j = A (decodeStr e L j)) {i : ℕ} (hi : i < 10 ^ L) :
    encIdx c L arr i = computeEncoding coef L A (decodeT L i) := by
  induction L generalizing arr i with
  | zero =>
    rw [encIdx, computeEncoding, harr 0 (by norm_num)]
    exact congrArg A (Subsingleton.elim _ _)
  | succ L ih =>
    -- The first digit of i is the digit of a term λ, and the rest of i is the code of a leaf below.
    have hpos : 0 < 10 ^ L := by positivity
    have hdigit : i / 10 ^ L < 10 := by rwa [Nat.div_lt_iff_lt_mul hpos, ← pow_succ']
    have hrest : i % 10 ^ L < 10 ^ L := Nat.mod_lt _ hpos
    obtain ⟨lam, hidx⟩ : ∃ lam : Term, ((termEquiv lam : Fin 10) : ℕ) = i / 10 ^ L :=
      ⟨termOfNat _, termIdx_termOfNat hdigit⟩
    have hleaf : decodeT (L + 1) i = Fin.cons lam (decodeT L (i % 10 ^ L)) := by
      have hcons := decodeStr_cons termEquiv lam hrest
      rwa [hidx, Nat.div_add_mod'] at hcons
    rw [encIdx, hleaf, computeEncoding, Fin.cons_zero, Fin.tail_cons]
    unfold encSlice
    -- Step (2) of the procedure of Section 2.4.1: the sum over the digits is the sum over the
    -- variables.
    refine ih _ (fun j hj => ?_) hrest
    rw [← Fin.sum_univ_eq_sum_range (fun s => c (7 * (i / 10 ^ L) + s) * arr (s * 7 ^ L + j)) 7,
      ← e.sum_comp fun s : Fin 7 => c (7 * (i / 10 ^ L) + (s : ℕ)) * arr ((s : ℕ) * 7 ^ L + j)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [sliceAt, ← hidx, show ((termEquiv lam : Fin 10) : ℕ) = termIdx lam from rfl, hc,
      harr _ (by rw [pow_succ']; exact Nat.mul_add_lt_mul (e s).isLt hj), decodeStr_cons e s hj]

end

/-! ## The specification of encode, on lists -/

variable {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ} {src out scr tab p7 p10 L : ℕ} {V : ℤ}

/-- The hypotheses of encode hold if the source, the table of coefficients and the two tables of
powers are in their places and the numbers obey the bounds. -/
private theorem EncodePre.of_seg {l T : List ℤ} (lay : EncodeLayout lim src out scr tab p7 p10 L)
    (hl : l.length = 7 ^ L) (hsrc : Seg μ src l) (hV : ∀ x ∈ l, -V ≤ x ∧ x ≤ V)
    (hT : T.length = 70) (htab : Seg μ tab T) (hc : ∀ x ∈ T, -1 ≤ x ∧ x ≤ 1)
    (h7 : ∀ i < L, μ (p7 + i) = ((7 ^ i : ℕ) : ℤ)) (h10 : ∀ i < L, μ (p10 + i) = ((10 ^ i : ℕ) : ℤ))
    (hVB : ((7 ^ L : ℕ) : ℤ) * V ≤ lim.word) :
    EncodePre lim μ src out scr tab p7 p10 V L (fun j => l.getD j 0) (fun i => T.getD i 0) :=
  { lay := lay
    srcV := fun j hj => hsrc.getD (by omega) 0
    src_bound := fun j hj => by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact hV _ (List.getElem_mem _)
    tabV := fun i hi => htab.getD (by omega) 0
    coef_bound := fun i hi => by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact hc _ (List.getElem_mem _)
    p7V := h7, p10V := h10, word_bound := hVB }

/-- **The encoding of an array on strings** (Section 2.4.1), for both alphabets at once.  If the
source holds the array A on the strings of length L, the table holds the coefficients, the tables of
powers are in their places and the numbers obey the bounds, then encode ends within `cEncode · 10^L`
steps, the output holds what the procedure of Section 2.4.1 computes, and only the output and the
scratch area have changed. -/
theorem encode_str {α : Type} [Fintype α] (e : α ≃ Fin 7) (coef : Term → α → ℤ) {T : List ℤ}
    (hT : T.length = 70) (hc : ∀ x ∈ T, -1 ≤ x ∧ x ≤ 1)
    (hcoef : ∀ lam s, T.getD (7 * (termIdx lam : ℕ) + (e s : ℕ)) 0 = coef lam s) {pS pE : ℕ}
    (hS : P[pS]? = some encStepBody) (hE : P[pE]? = some (encodeBody pS pE))
    (lay : EncodeLayout lim src out scr tab p7 p10 L) (A : (Fin L → α) → ℤ)
    (hsrc : Seg μ src (arrStr e A)) (hV : ∀ u, |A u| ≤ V) (htab : Seg μ tab T)
    (h7 : ∀ i < L, μ (p7 + i) = ((7 ^ i : ℕ) : ℤ)) (h10 : ∀ i < L, μ (p10 + i) = ((10 ^ i : ℕ) : ℤ))
    (hVB : ((7 ^ L : ℕ) : ℤ) * V ≤ lim.word) (hd : d + L ≤ lim.depth) :
    Ends lim P d (encodeBody pS pE) ⟨frame [L, src, out, scr, tab, p7, p10], μ⟩ (cEncode * 10 ^ L)
      fun σ' => Seg σ'.mem out (arrT (computeEncoding coef L A)) ∧
        SameOutside2 μ σ'.mem out (10 ^ L) scr (scrSize L) := by
  have hbound : ∀ x ∈ arrStr e A, -V ≤ x ∧ x ≤ V := fun x hx => by
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
    exact abs_le.1 (hV _)
  have pre := EncodePre.of_seg lay (length_arrStr e A) hsrc hbound hT htab hc h7 h10 hVB
  refine (encode_spec hS hE hd pre).mono (by have := encTime_le L; omega) fun σ' h => ⟨?_, h.2⟩
  intro i hi
  rw [length_arrT] at hi
  rw [h.1 i hi,
    encIdx_eq_computeEncoding e coef hcoef L A (fun j hj => getD_arrStr_of_lt e A hj) hi,
    ← List.getD_eq_getElem _ 0, arrT, getD_arrStr_of_lt termEquiv _ hi]
  rfl

end Light.Sec2

end
end

section

/-!
# What the callers of encode assume

The callers of encode (Section 2.4.1) assume a specification of the procedure that does not name its
body: `EncodeLSpec` for the array a and the forms φ_λ, `EncodeRSpec` for b and ψ_λ.  Both hold for
every program that has encStep and encode at their numbers.  The places that the callers provide are
a layout for encode (`EncodePlaces.layout`), so the specification of encode on lists applies
(`encode_entry`, for any alphabet of seven variables); the two specifications are its cases for the
left variables with the forms φ_λ and for the right variables with the forms ψ_λ.
-/

public section

namespace Light.Sec2

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {n Lmax src dst scr tab p7 p10 : ℕ} {μ : ℕ → ℤ}

/-- The scratch area of encode has fewer than 7^L cells. -/
private theorem scrSize_le (L : ℕ) : scrSize L + 1 ≤ 7 ^ L := by
  induction L with
  | zero => simp [scrSize]
  | succ L ih =>
    rw [scrSize, pow_succ]
    omega

/-- The places that the callers provide are a layout for encode. -/
theorem EncodePlaces.layout (std : Std lim)
    (h : EncodePlaces lim n Lmax src dst scr tab p7 p10 μ) :
    EncodeLayout lim src dst scr tab p7 p10 n := by
  light_facts h
  have hscr := scrSize_le n
  exact ⟨std, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- A cell of a table of powers. -/
private theorem pow_of_seg {p b : ℕ} (h : Seg μ p (powList b (Lmax + 1))) (hn : n ≤ Lmax) :
    ∀ i < n, μ (p + i) = ((b ^ i : ℕ) : ℤ) := fun i hi => by
  rw [h.get (i := i) (by simp; omega), getElem_powList]

/-- **The specification that the callers of encode assume**, for any alphabet of seven variables.
The callers allow `7^n` cells of scratch area, more than the `scrSize n` that `encode` uses. -/
theorem encode_entry {α : Type} [Fintype α] (e : α ≃ Fin 7) (coef : Term → α → ℤ)
    {T : List ℤ} (hT : T.length = 70) (hc : ∀ x ∈ T, -1 ≤ x ∧ x ≤ 1)
    (hcoef : ∀ lam s, T.getD (7 * (termIdx lam : ℕ) + (e s : ℕ)) 0 = coef lam s) (std : Std lim)
    (hS : P[pEncStep]? = some encStepBody) (hE : P[pEncode]? = some (encodeBody pEncStep pEncode))
    {d : ℕ} (hd : d + (n + 1) ≤ lim.depth) (hpl : EncodePlaces lim n Lmax src dst scr tab p7 p10 μ)
    (htab : Seg μ tab T) (A : (Fin n → α) → ℤ) (hsrc : Seg μ src (arrStr e A)) {V : ℤ}
    (hV : ∀ u, |A u| ≤ V) (hVB : 7 ^ (n + 1) * V ≤ lim.word) :
    Meets lim P pEncode d [n, src, dst, scr, tab, p7, p10] μ (cEncode * 10 ^ n) fun _ μ' =>
      Seg μ' dst (arrT (computeEncoding coef n A)) ∧
        SameOutside2 μ μ' dst (10 ^ n) scr (7 ^ n) := by
  have hV0 : 0 ≤ V := (abs_nonneg _).trans (hV fun _ => e.symm 0)
  have hVB' : ((7 ^ n : ℕ) : ℤ) * V ≤ lim.word := by
    refine le_trans ?_ hVB
    push_cast
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)) hV0
  have hscr := scrSize_le n
  refine .of_body hE ((encode_str e coef hT hc hcoef hS hE (hpl.layout std) A hsrc hV htab
    (pow_of_seg hpl.hp7 hpl.n_le) (pow_of_seg hpl.hp10 hpl.n_le) hVB' (by omega)).mono le_rfl
    fun σ' h => ⟨h.1, h.2.mono fun x hx => by omega⟩)

/-- **The specification that the callers of encode assume, for the array a.** -/
theorem encodeL_entry (std : Std lim) (hS : P[pEncStep]? = some encStepBody)
    (hE : P[pEncode]? = some (encodeBody pEncStep pEncode)) : EncodeLSpec lim P cEncode := by
  intro n Lmax src dst scr tab p7 p10 μ a V hpl htab hsrc hV hVB d hd
  exact computeEncoding_phi a ▸ encode_entry leftEquiv phi (by decide) (by decide) phiFlat_spec std
    hS hE hd hpl htab a hsrc hV hVB

/-- **The specification that the callers of encode assume, for the array b.** -/
theorem encodeR_entry (std : Std lim) (hS : P[pEncStep]? = some encStepBody)
    (hE : P[pEncode]? = some (encodeBody pEncStep pEncode)) : EncodeRSpec lim P cEncode := by
  intro n Lmax src dst scr tab p7 p10 μ b V hpl htab hsrc hV hVB d hd
  exact computeEncoding_psi b ▸ encode_entry rightEquiv psi (by decide) (by decide) psiFlat_spec std
    hS hE hd hpl htab b hsrc hV hVB

end Light.Sec2

end
end

section

/-!
# The pruned recursion: what one round does to the memory (Section 2.4.2, steps (2) to (4))

A call of pruned with n + 1 ≥ 1 levels left runs ten rounds, one for each term λ of Schönhage's
identity.  This file has no program in it.  It says what the memory looks like before round t
(`PrunedInv`) and shows that after the four calls of a round `PrunedInv` holds for t + 1.

* Step (3).  If the list of the child is empty, the round is over (`PrunedInv.next_of_nil`).  If
  not, what the recursive call assumes holds (`PrunedPre.child`); its arguments are `x.child n t`.
* Step (4).  What the two calls of pick assume holds (`Returned.pickFirst`, `Restricted.pickLast`),
  and afterwards `PrunedInv` holds for t + 1 (`Restricted.next`).

The memories after the calls are μ₁ (`Merged`), μ₂ (`Returned`), μ₃ (`Restricted`) and μ₄.  Each of
these records says which cells its call may have changed, and `RoundSizes` holds the inequalities
between the places of a round; that a list is still where it was follows from these two.
-/

@[expose] public section

namespace Light.Sec2

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {n t : ℕ} {x : PrunedArgs} {μ μ' : ℕ → ℤ}

/-- The memory before round number t of the loop: the bounds of the ten slices and the codes without
their first digits are in the frame; the slices of the result at the output variables of the terms
before t are written; the slice at z₀ holds the sum over the terms before t. -/
structure PrunedInv (n : ℕ) (x : PrunedArgs) (μ μ' : ℕ → ℤ) (t : ℕ) : Prop where
  bounds : ∀ z ≤ 10, μ' (x.sp + z) = segStart n x.codes z
  segs : ∀ z < 10, SegN μ' (x.sp + 11 + segStart n x.codes z) (sliceList n z x.codes)
  done : ∀ s < 9, s < t →
    Seg μ' (x.out + segStart n x.codes s)
      ((sliceList n s x.codes).map (prunedValue x.EA x.EB n (x.base + s * 10 ^ n)))
  acc : Seg μ' (x.out + segStart n x.codes 9)
    ((sliceList n 9 x.codes).map (pvSum x.EA x.EB n x.base t))
  frame : SameOutside2 μ μ' x.out x.codes.length x.sp ((n + 1) * (3 * x.codes.length + 11))

/-- The bound on the numbers of the first encoding is not negative, because there are such
numbers. -/
theorem PrunedPre.A_nonneg (pre : PrunedPre lim μ n x) : 0 ≤ x.A := by
  have hpos : 0 < 10 ^ n := by positivity
  have hbase : x.base < x.EA.length := by have := pre.partA; omega
  exact (abs_nonneg _).trans (pre.boundA _ (List.getElem_mem hbase))

/-- The bound on the numbers of the second encoding is not negative. -/
theorem PrunedPre.B_nonneg (pre : PrunedPre lim μ n x) : 0 ≤ x.B := by
  have hpos : 0 < 10 ^ n := by positivity
  have hbase : x.base < x.EB.length := by have := pre.partB; omega
  exact (abs_nonneg _).trans (pre.boundB _ (List.getElem_mem hbase))

/-- The product of two encoded numbers is at most A B. -/
theorem PrunedPre.abs_getD_mul_le (pre : PrunedPre lim μ n x) (i : ℕ) :
    |x.EA.getD i 0 * x.EB.getD i 0| ≤ x.A * x.B := by
  rw [abs_mul]
  exact mul_le_mul (AbsLe.abs_getD_le pre.A_nonneg pre.boundA i)
    (AbsLe.abs_getD_le pre.B_nonneg pre.boundB i)
    (abs_nonneg _) pre.A_nonneg

/-- If 10^(n+1) numbers of size X add up to at most W, then so do k 10^n of them for k ≤ 10. -/
theorem mul_ten_pow_mul_le (n : ℕ) {k : ℕ} (hk : k ≤ 10) {X W : ℤ} (hX : 0 ≤ X)
    (h : 10 ^ (n + 1) * X ≤ W) : k * (10 ^ n * X) ≤ W := by
  have hk' : (k : ℤ) * 10 ^ n ≤ 10 ^ (n + 1) := by
    rw [pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk) (by positivity)
  calc (k : ℤ) * (10 ^ n * X) = (k * 10 ^ n) * X := by ring
    _ ≤ 10 ^ (n + 1) * X := mul_le_mul_of_nonneg_right hk' hX
    _ ≤ W := h

/-- The first list lies in the frame. -/
theorem PrunedInv.first (inv : PrunedInv n x μ μ' t) (ht : t < 10) :
    SegN μ' (x.sp + 11 + segStart n x.codes t) (firstList n t x.codes) := by
  unfold firstList
  split_ifs
  · exact inv.segs t ht
  · simp [SegN]

/-! ## Sizes -/

/-- The arithmetic of a frame: where the slices begin and end. -/
structure PrunedSizes (n : ℕ) (codes : List ℕ) : Prop where
  start_le : ∀ z ≤ 10, segStart n codes z ≤ codes.length
  slice_le : ∀ z < 10, segStart n codes z + (sliceList n z codes).length ≤ codes.length

/-- The ten slices lie within the list, because together they make it up. -/
theorem PrunedPre.sizes (pre : PrunedPre lim μ (n + 1) x) : PrunedSizes n x.codes := by
  have hstart : ∀ z ≤ 10, segStart n x.codes z ≤ x.codes.length := fun z hz =>
    segStart_ten pre.sorted pre.lt ▸ segStart_mono n x.codes hz
  refine ⟨hstart, fun z hz => ?_⟩
  rw [← segStart_succ]
  exact hstart _ (by omega)

/-- The arithmetic of round t: the two lists that are merged lie one behind the other among the
codes, the list of the child is no longer than the two together, the stack of the child is no larger
than a stack for all codes, the frame and that stack fit in the memory, and the part of an encoding
below the child t lies within the part below the current vertex. -/
structure RoundSizes (lim : Limits) (n : ℕ) (x : PrunedArgs) (t : ℕ) : Prop where
  first : segStart n x.codes t + (firstList n t x.codes).length ≤ segStart n x.codes 9
  nine : segStart n x.codes 9 + (sliceList n 9 x.codes).length = x.codes.length
  child : (childList n t x.codes).length
    ≤ (firstList n t x.codes).length + (sliceList n 9 x.codes).length
  stack : n * (3 * (childList n t x.codes).length + 11) ≤ n * (3 * x.codes.length + 11)
  room : x.sp + (n * (3 * x.codes.length + 11) + (3 * x.codes.length + 11)) ≤ lim.space
  part : t * 10 ^ n + 10 ^ n ≤ 10 ^ (n + 1)

/-- The inequalities of round t follow from what the call assumes. -/
theorem PrunedPre.round (pre : PrunedPre lim μ (n + 1) x) (ht : t < 10) :
    RoundSizes lim n x t := by
  have first := segStart_add_firstList_le n x.codes ht
  have nine : segStart n x.codes 9 + (sliceList n 9 x.codes).length = x.codes.length := by
    rw [← segStart_succ, segStart_ten pre.sorted pre.lt]
  have child := length_childList_le n x.codes ht
  have room := pre.space
  rw [Nat.succ_mul] at room
  exact ⟨first, nine, child, Nat.mul_le_mul_left _ (by omega), room,
    pow_succ' 10 n ▸ Nat.mul_add_le_mul ht le_rfl⟩

/-! ## From one round to the next -/

/-- `PrunedInv` holds for t + 1 in a memory μ₄ if the frame, the earlier results and the cells that
do not belong to the call are as before round t, the slice at the output variable of the term t is
written, and the term t is added to the slice at z₀. -/
theorem PrunedInv.next (inv : PrunedInv n x μ μ' t) (sz : PrunedSizes n x.codes) {μ₄ : ℕ → ℤ}
    (hframe : SameOn (Inside x.sp (11 + x.codes.length)) μ' μ₄)
    (hdone : SameOn (Inside x.out (segStart n x.codes t)) μ' μ₄)
    (hrest : SameOutside2 μ' μ₄ x.out x.codes.length x.sp ((n + 1) * (3 * x.codes.length + 11)))
    (hnew : t < 9 →
      Seg μ₄ (x.out + segStart n x.codes t)
        ((sliceList n t x.codes).map (prunedValue x.EA x.EB n (x.base + t * 10 ^ n))))
    (hacc : Seg μ₄ (x.out + segStart n x.codes 9)
      ((sliceList n 9 x.codes).map (pvSum x.EA x.EB n x.base (t + 1)))) :
    PrunedInv n x μ μ₄ (t + 1) := by
  have hbefore := inv.frame
  refine ⟨fun z hz => (hframe _ ⟨by omega, by omega⟩).trans (inv.bounds z hz), fun z hz => ?_,
    fun s hs9 hst => ?_, hacc, by light_keep⟩
  · have := sz.slice_le z hz
    exact (inv.segs z hz).keep
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hst with hlt | rfl
    · have hmono := segStart_mono n x.codes (show s + 1 ≤ t by omega)
      rw [segStart_succ] at hmono
      exact (inv.done s hs9 hlt).keep
    · exact hnew hs9

/-- Before the first round: segBounds has filled the frame (memory μa), and the cells of the slice
at z₀ have been cleared (memory μb). -/
theorem PrunedInv.start (pre : PrunedPre lim μ (n + 1) x) {μa μb : ℕ → ℤ}
    (hbounds : ∀ z ≤ 10, μa (x.sp + z) = segStart n x.codes z)
    (hsegs : ∀ z < 10, SegN μa (x.sp + 11 + segStart n x.codes z) (sliceList n z x.codes))
    (hresta : SameOutside μ μa x.sp (11 + x.codes.length))
    (hzero : Seg μb (x.out + segStart n x.codes 9)
      (List.replicate (sliceList n 9 x.codes).length 0))
    (hrestb : SameOutside μa μb (x.out + segStart n x.codes 9) (sliceList n 9 x.codes).length) :
    PrunedInv n x μ μb 0 := by
  light_facts pre (pre.round (t := 0) (by omega))
  refine ⟨fun z hz => (hrestb _ (Or.inr (by omega))).trans (hbounds z hz),
    fun z hz => (hsegs z hz).keep, fun s _ hs => absurd hs (by omega), ?_, ?_⟩
  · have hsum : (sliceList n 9 x.codes).map (pvSum x.EA x.EB n x.base 0)
        = List.replicate (sliceList n 9 x.codes).length 0 := by
      simp [List.eq_replicate_iff, pvSum]
    rw [hsum]
    exact hzero
  · rw [Nat.succ_mul]
    light_keep

/-- After the last round the ten slices of the result stand one behind the other. -/
theorem PrunedInv.result (hsorted : x.codes.Pairwise (· < ·)) (inv : PrunedInv n x μ μ' 10) :
    Seg μ' x.out (prunedList x.EA x.EB (n + 1) x.base x.codes) := by
  rw [prunedList_succ x.EA x.EB n x.base hsorted, seg_append]
  refine ⟨Seg.flatMap_range _ 9 fun t ht => ?_, ?_⟩
  · have hpos : ((List.range t).map fun s =>
        ((sliceList n s x.codes).map (prunedValue x.EA x.EB n (x.base + s * 10 ^ n))).length).sum
          = segStart n x.codes t := by
      simp [segStart]
    rw [hpos]
    exact inv.done t ht (by omega)
  · have hpos : ((List.range 9).flatMap fun t =>
        (sliceList n t x.codes).map (prunedValue x.EA x.EB n (x.base + t * 10 ^ n))).length
          = segStart n x.codes 9 := by
      simp [segStart, List.length_flatMap]
    rw [hpos]
    exact inv.acc

/-! ## The four calls of a round -/

/-- The arguments of the recursive call for the term t.  Its list is the list of the child, which
stands behind the codes in the frame; its output are the cells behind that list; its stack is what
follows. -/
@[simp]
def PrunedArgs.child (x : PrunedArgs) (n t : ℕ) : PrunedArgs :=
  { x with
    base := x.base + t * 10 ^ n
    l := x.sp + 11 + x.codes.length
    out := x.sp + 11 + 2 * x.codes.length
    sp := x.sp + 11 + 3 * x.codes.length
    codes := childList n t x.codes }

/-- The values of the child t. -/
abbrev PrunedArgs.childValues (x : PrunedArgs) (n t : ℕ) : List ℤ :=
  (childList n t x.codes).map (prunedValue x.EA x.EB n (x.base + t * 10 ^ n))

/-- The arguments of a call of pick in round t: the values of the child t are restricted to the list
small, which stands at the position pos among the codes in the frame, and go to the same position of
the output. -/
@[simp]
def PrunedArgs.pick (x : PrunedArgs) (n t pos : ℕ) (small : List ℕ) : PickArgs where
  pSub := x.sp + 11 + pos
  pU := x.sp + 11 + x.codes.length
  pVal := x.sp + 11 + 2 * x.codes.length
  pDst := x.out + pos
  small := small
  big := childList n t x.codes
  values := x.childValues n t

/-- Step (2) is done: the list of the child t has been written behind the codes, and nothing else
has changed. -/
structure Merged (n : ℕ) (x : PrunedArgs) (t : ℕ) (μ' μ₁ : ℕ → ℤ) : Prop where
  child : SegN μ₁ (x.sp + 11 + x.codes.length) (childList n t x.codes)
  rest : SameOutside μ' μ₁ (x.sp + 11 + x.codes.length)
    ((firstList n t x.codes).length + (sliceList n 9 x.codes).length)

/-- Step (3) is done: the values of the child t have been written behind its list; only these cells
and the frames above have changed. -/
structure Returned (n : ℕ) (x : PrunedArgs) (t : ℕ) (μ₁ μ₂ : ℕ → ℤ) : Prop where
  values : Seg μ₂ (x.sp + 11 + 2 * x.codes.length) (x.childValues n t)
  rest : SameOutside μ₁ μ₂ (x.sp + 11 + 2 * x.codes.length)
    (x.codes.length + n * (3 * (childList n t x.codes).length + 11))

/-- The first half of step (4) is done: the slice of the result at the output variable of the term t
has been written. -/
structure Restricted (n : ℕ) (x : PrunedArgs) (t : ℕ) (μ₂ μ₃ : ℕ → ℤ) : Prop where
  values : Seg μ₃ (x.out + segStart n x.codes t)
    ((firstList n t x.codes).map (prunedValue x.EA x.EB n (x.base + t * 10 ^ n)))
  rest : SameOutside μ₂ μ₃ (x.out + segStart n x.codes t) (firstList n t x.codes).length

section Round

variable {μ₁ μ₂ μ₃ μ₄ : ℕ → ℤ} (pre : PrunedPre lim μ (n + 1) x) (inv : PrunedInv n x μ μ' t)
  (ht : t < 10) (m : Merged n x t μ' μ₁)
include pre inv ht m

/-- Step (3), for a term λ with S_λ = ∅: if the list of the child is empty, then so are the two
slices, and the round is over. -/
theorem PrunedInv.next_of_nil (hnil : childList n t x.codes = []) :
    PrunedInv n x μ μ₁ (t + 1) := by
  light_facts pre (pre.round ht) m
  have hfirst0 : firstList n t x.codes = [] := List.eq_nil_iff_forall_not_mem.mpr fun c hc => by
    simpa [hnil] using firstList_subset_childList c hc
  have hlast0 : sliceList n 9 x.codes = [] := List.eq_nil_iff_forall_not_mem.mpr fun c hc => by
    simpa [hnil] using sliceList_nine_subset_childList (n := n) (l := x.codes) t c hc
  refine inv.next pre.sizes (by light_keep) (by light_keep) (by rw [Nat.succ_mul]; light_keep)
    (fun h9 => ?_) (by rw [hlast0]; simp)
  rw [← if_pos h9 (t := sliceList n t x.codes) (e := []), ← firstList, hfirst0]
  simp

/-- Step (3): what the recursive call assumes holds. -/
theorem PrunedPre.child : PrunedPre lim μ₁ n (x.child n t) := by
  light_facts pre (pre.round ht) m inv
  have hAB : 0 ≤ x.A * x.B := mul_nonneg pre.A_nonneg pre.B_nonneg
  exact
    { powers := pre.powers.keep
      encA := pre.encA.keep
      encB := pre.encB.keep
      list := m.child
      sorted := pairwise_childList pre.sorted t
      lt := lt_of_mem_childList pre.sorted t
      boundA := pre.boundA
      boundB := pre.boundB
      word := by simpa using mul_ten_pow_mul_le n (k := 1) (by omega) hAB pre.word
      pow := le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)) pre.pow }

variable (r : Returned n x t μ₁ μ₂)
include r

/-- Step (4), first half (c_{z_ij} is C_{P_ij} restricted to S_{z_ij}): what the first call of pick
assumes holds. -/
theorem Returned.pickFirst :
    PickPre lim μ₂ (x.pick n t (segStart n x.codes t) (firstList n t x.codes)) := by
  light_facts pre (pre.round ht) m r
  exact
    { small := (inv.first ht).keep
      big := m.child.keep
      values := r.values
      len := by simp
      big_sorted := pairwise_childList pre.sorted t
      small_sorted := pairwise_firstList pre.sorted
      sub := firstList_subset_childList }

variable (s : Restricted n x t μ₂ μ₃)
include s

/-- Step (4), second half (c_{z₀} is the sum of the C_λ restricted to S_{z₀}): what the second call
of pick assumes holds. -/
theorem Restricted.pickLast :
    PickPre lim μ₃ (x.pick n t (segStart n x.codes 9) (sliceList n 9 x.codes)) := by
  light_facts pre (pre.round ht) m r s
  exact
    { small := (inv.segs 9 (by omega)).keep
      big := m.child.keep
      values := r.values.keep
      len := by simp
      big_sorted := pairwise_childList pre.sorted t
      small_sorted := pairwise_sliceList pre.sorted
      sub := sliceList_nine_subset_childList t }

/-- The sum over the terms before t still stands in the slice at z₀. -/
theorem Restricted.acc :
    Seg μ₃ (x.out + segStart n x.codes 9)
      ((sliceList n 9 x.codes).map (pvSum x.EA x.EB n x.base t)) := by
  light_facts pre (pre.round ht) m r s
  exact inv.acc.keep

/-- Step (4) is done: after the second call of pick `PrunedInv` holds for t + 1. -/
theorem Restricted.next
    (hsum : Seg μ₄ (x.out + segStart n x.codes 9)
      ((sliceList n 9 x.codes).map (pvSum x.EA x.EB n x.base (t + 1))))
    (hrest : SameOutside μ₃ μ₄ (x.out + segStart n x.codes 9) (sliceList n 9 x.codes).length) :
    PrunedInv n x μ μ₄ (t + 1) := by
  light_facts pre (pre.round ht) m r s
  refine inv.next pre.sizes (by light_keep) (by light_keep) (by rw [Nat.succ_mul]; light_keep)
    (fun h9 => ?_) hsum
  have hvalues : Seg μ₄ _ _ := s.values.keep
  rwa [firstList, if_pos h9] at hvalues

end Round

/-! ## The values -/

/-- Adding the values of the child t to the sum over the terms before t. -/
theorem zipWith_add_pvSum (x : PrunedArgs) (n t : ℕ) (h : x.codes.Pairwise (· < ·)) :
    List.zipWith (· + ·) ((sliceList n 9 x.codes).map (pvSum x.EA x.EB n x.base t))
        (restrictList (childList n t x.codes) (x.childValues n t) (sliceList n 9 x.codes))
      = (sliceList n 9 x.codes).map (pvSum x.EA x.EB n x.base (t + 1)) := by
  rw [restrictList_map _ (pairwise_childList h t) (pairwise_sliceList h)
    (sliceList_nine_subset_childList t), List.zipWith_map, List.zipWith_self]
  exact List.map_congr_left fun c _ => (pvSum_succ x.EA x.EB n x.base t c).symm

/-- The sum of the values of a code at the first k children is at most k 10^n A B. -/
theorem abs_pvSum_le {EA EB : List ℤ} {A B : ℤ} (hA : AbsLe EA A) (hB : AbsLe EB B)
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (n base k c : ℕ) :
    |pvSum EA EB n base k c| ≤ k * (10 ^ n * (A * B)) := by
  induction k with
  | zero => simp [pvSum]
  | succ k ih =>
    rw [pvSum_succ]
    have hterm := abs_prunedValue_le hA hB hA0 hB0 n (base + k * 10 ^ n) c
    have hadd := abs_add_le (pvSum EA EB n base k c) (prunedValue EA EB n (base + k * 10 ^ n) c)
    push_cast
    linarith

/-- The sums that are formed in the slice at z₀ fit in a word. -/
theorem PrunedPre.abs_pvSum_le (pre : PrunedPre lim μ (n + 1) x) {k : ℕ} (hk : k ≤ 10) :
    ∀ y ∈ (sliceList n 9 x.codes).map (pvSum x.EA x.EB n x.base k), |y| ≤ lim.word := by
  intro y hy
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hy
  exact (Sec2.abs_pvSum_le pre.boundA pre.boundB pre.A_nonneg pre.B_nonneg n x.base k c).trans
    (mul_ten_pow_mul_le n hk (mul_nonneg pre.A_nonneg pre.B_nonneg) pre.word)

end Light.Sec2

end
end

section

/-!
# The pruned recursion (Section 2.4.2), recursive as printed

pruned(n, ea, eb, l, len, out, sp, p10).  The set S passed to the call is the increasing list of len
codes at l; ea and eb are the addresses at which the parts of the two encodings below the current
vertex begin; the array that is returned is written to the len cells from out, in the order of the
list.  The frame of a call with n ≥ 1 starts at sp: 11 cells for the bounds of the ten slices, len
cells for the codes without their first digits, len cells for the list of a child, len cells for the
values of a child.

(1) If n = 0: the product of the two numbers looked up, for each code of the list
    (`prunedBody_ends_zero`).
(2) The slices S_z are segments of the list (segBounds); S_λ is the merge of the slice at z_ij and
    the slice at z₀ (`prunedSlice_ends`, then union).
(3) For each term λ with S_λ ≠ ∅: the recursive call.
(4) The slice of the result at z_ij is C_{P_ij} restricted to S_{z_ij} (pick, writing); the slice at
    z₀ is the sum of the ten C_λ restricted to S_{z₀} (pick, adding, after the cells have been
    cleared).  Steps (3) and (4) for one term are `prunedChild_ends`.

One round of the loop over the ten terms is `prunedRound_ends`; the case n ≥ 1 is
`prunedSetup_ends` followed by the loop (`prunedBody_ends_succ`); `PrunedCtx.entry` is the induction
on n.
-/

@[expose] public section

namespace Light.Sec2

open ThreeSumApsp ThreeSumApsp.Spec

/-! ## The program -/

namespace PrunedLocal

/-- The number n of levels that are left. -/
abbrev NN : ℕ := 0
/-- Where the part of the first encoding below the current vertex begins. -/
abbrev PA : ℕ := 1
/-- Where the part of the second encoding below the current vertex begins. -/
abbrev PB : ℕ := 2
/-- The list of the codes that are passed to the call. -/
abbrev PL : ℕ := 3
/-- The length of that list. -/
abbrev LEN : ℕ := 4
/-- Where the values are written. -/
abbrev OUT : ℕ := 5
/-- The frame of the call; it begins with the bounds of the ten slices. -/
abbrev SP : ℕ := 6
/-- The table of the powers of ten. -/
abbrev P10 : ℕ := 7
/-- 10^(n-1); for n = 0 the product of the two numbers looked up. -/
abbrev PW : ℕ := 8
/-- Results of calls that are not used. -/
abbrev RES : ℕ := 9
/-- The codes without their first digits. -/
abbrev COD : ℕ := 10
/-- The list of the child. -/
abbrev CH : ℕ := 11
/-- The values of the child. -/
abbrev VAL : ℕ := 12
/-- The frame of the child. -/
abbrev NXT : ℕ := 13
/-- The position of the slice at z₀. -/
abbrev Z0 : ℕ := 14
/-- The length of the slice at z₀. -/
abbrev NZ0 : ℕ := 15
/-- The term λ. -/
abbrev LAM : ℕ := 16
/-- The position of the slice at the output variable of λ. -/
abbrev POS : ℕ := 17
/-- The length of that slice (0 for λ = P₀). -/
abbrev NPOS : ℕ := 18
/-- The length of the list of the child. -/
abbrev NCH : ℕ := 19

end PrunedLocal

open PrunedLocal

/-- Step (2), first half: the position and the length of the slice at the output variable of λ. -/
def prunedSlice : Stmt :=
  .set POS (M (v SP +' v LAM)) ;;
  .ite (v LAM <' k 9) (.set NPOS (M (v SP +' v LAM +' k 1) -' v POS)) (.set NPOS (k 0))

/-- Steps (3) and (4) for a term λ with S_λ ≠ ∅. -/
def prunedChild : Stmt :=
  .call pPruned [v NN -' k 1, v PA +' v LAM *' v PW, v PB +' v LAM *' v PW, v CH, v NCH, v VAL,
    v NXT, v P10] RES ;;
  .call pPick [v COD +' v POS, v NPOS, v CH, v NCH, v VAL, v OUT +' v POS, k 0] RES ;;
  .call pPick [v COD +' v Z0, v NZ0, v CH, v NCH, v VAL, v OUT +' v Z0, k 1] RES

/-- One round of the loop over the ten terms. -/
def prunedRound : Stmt :=
  prunedSlice ;;
  .call pUnion [v COD +' v POS, v NPOS, v COD +' v Z0, v NZ0, v CH] NCH ;;
  .ite (k 0 <' v NCH) prunedChild .skip ;;
  .set LAM (v LAM +' k 1)

/-- What a call with n ≥ 1 does before the loop: the slices are found, the parts of the frame get
their addresses, and the cells of the slice at z₀ are cleared. -/
def prunedSetup : Stmt :=
  .set PW (M (v P10 +' (v NN -' k 1))) ;;
  .call pSegBounds [v PL, v LEN, v PW, v SP] RES ;;
  .set COD (v SP +' k 11) ;;
  .set CH (v COD +' v LEN) ;;
  .set VAL (v CH +' v LEN) ;;
  .set NXT (v VAL +' v LEN) ;;
  .set Z0 (M (v SP +' k 9)) ;;
  .set NZ0 (v LEN -' v Z0) ;;
  .call pFill [v OUT +' v Z0, v NZ0, k 0] RES ;;
  .set LAM (k 0)

/-- pruned(n, ea, eb, l, len, out, sp, p10). -/
def prunedBody : Stmt :=
  .ite (v NN =' k 0)
    (.set PW (M (v PA) *' M (v PB)) ;;
     .call pFill [v OUT, v LEN, v PW] RES)
    (prunedSetup ;;
     .while (v LAM <' k 10) prunedRound)

/-! ## What the proofs assume -/

/-- What the recursion assumes about its surroundings: the limits, its own place in the program, and
the entries of the four helpers, all with the constant h. -/
structure PrunedCtx (lim : Limits) (P : Program) (h : ℕ) : Prop where
  std : Std lim
  body : P[pPruned]? = some prunedBody
  fill : FillSpec lim P h
  segBounds : SegBoundsSpec lim P h
  union : UnionSpec lim P h
  pickSet : PickSetSpec lim P h
  pickAdd : PickAddSpec lim P h

/-- What a call of pruned achieves. -/
def PrunedPost (n : ℕ) (x : PrunedArgs) (μ : ℕ → ℤ) (_ : ℤ) (μ' : ℕ → ℤ) : Prop :=
  Seg μ' x.out (prunedList x.EA x.EB n x.base x.codes) ∧
    SameOutside2 μ μ' x.out x.codes.length x.sp (n * (3 * x.codes.length + 11))

/-- What the recursion may assume about the calls with n levels left: what `PrunedSpec` says, with
the running time of the program. -/
def PrunedIH (lim : Limits) (P : Program) (h n : ℕ) : Prop :=
  ∀ (x : PrunedArgs) (μ : ℕ → ℤ), PrunedPre lim μ n x →
    ∀ d, d + (n + 1) ≤ lim.depth →
    Meets lim P pPruned d (x.vals n) μ (prunedTime h n x.codes) (PrunedPost n x μ)

variable {lim : Limits} {P : Program} {h d n t : ℕ} {x : PrunedArgs} {μ μ' : ℕ → ℤ}

/-! ## Step (1) -/

/-- The case n = 0. -/
theorem prunedBody_ends_zero (C : PrunedCtx lim P h) (hd : d + 1 ≤ lim.depth)
    (pre : PrunedPre lim μ 0 x) :
    Ends lim P d prunedBody ⟨frame (x.vals 0), μ⟩ (prunedTime h 0 x.codes)
      fun σ' => PrunedPost 0 x μ (σ'.loc 0) σ'.mem := by
  have std := C.std
  light_facts std pre
  have hreadA : μ (x.aEA + x.base) = x.EA.getD x.base 0 := pre.encA.getD (by omega) 0
  have hreadB : μ (x.aEB + x.base) = x.EB.getD x.base 0 := pre.encB.getD (by omega) 0
  obtain ⟨hlow, hhigh⟩ := abs_le.mp ((pre.abs_getD_mul_le x.base).trans
    (by simpa using pre.word : x.A * x.B ≤ lim.word))
  simp only [List.getD_eq_getElem?_getD] at hlow hhigh
  unfold prunedBody prunedTime
  -- if n = 0
  refine Ends.iteLast (fun _ => ?_) (fun hne => absurd (by simp) hne)
  -- pw := mem[ea] * mem[eb]
  light_set (x.EA.getD x.base 0 * x.EB.getD x.base 0) using hreadA, hreadB
  -- fill(out, len, pw)
  light_call (C.fill x.out x.codes.length (x.EA.getD x.base 0 * x.EB.getD x.base 0) μ
    (by omega) (by omega) _ (by omega)) with r μ₁ ⟨hvalues, hrest⟩
  exact ⟨by simpa [prunedList] using hvalues, by light_keep⟩

/-! ## One round of the loop -/

/-- The state in the loop over the ten terms: t is the term; res, pos, npos and nch are what the
locals RES, POS, NPOS and NCH hold. -/
abbrev roundState (n : ℕ) (x : PrunedArgs) (t : ℕ) (res pos npos nch : ℤ) (μ' : ℕ → ℤ) : State :=
  ⟨frame (x.vals (n + 1) ++ [((10 ^ n : ℕ) : ℤ), res, (x.sp + 11 : ℕ),
    (x.sp + 11 + x.codes.length : ℕ), (x.sp + 11 + 2 * x.codes.length : ℕ),
    (x.sp + 11 + 3 * x.codes.length : ℕ), segStart n x.codes 9, (sliceList n 9 x.codes).length, t,
    pos, npos, nch]), μ'⟩

/-- The invariant of the loop, before round t. -/
def RoundInv (n : ℕ) (x : PrunedArgs) (μ : ℕ → ℤ) (t : ℕ) (σ : State) : Prop :=
  ∃ (res pos npos nch : ℤ) (μ' : ℕ → ℤ),
    σ = roundState n x t res pos npos nch μ' ∧ PrunedInv n x μ μ' t

/-- Step (2), first half: the slice at the output variable of the term t begins at
segStart n codes t and is the first list of the round. -/
theorem prunedSlice_ends (std : Std lim) (pre : PrunedPre lim μ (n + 1) x)
    (inv : PrunedInv n x μ μ' t) (ht : t < 10) (res pos npos nch : ℤ) :
    Ends lim P d prunedSlice (roundState n x t res pos npos nch μ') 18
      (· = roundState n x t res (segStart n x.codes t) (firstList n t x.codes).length nch
        μ') := by
  light_facts std (pre.round ht)
  have hstart := pre.sizes.start_le t (by omega)
  have hread := inv.bounds t (by omega)
  unfold prunedSlice
  -- pos := mem[sp + λ]
  light_set (segStart n x.codes t : ℕ) using hread
  -- if λ < 9
  refine Ends.iteLast (fun h9 => ?_) (fun h9 => ?_)
  · replace h9 : t < 9 := by simpa using h9
    have hnext := inv.bounds (t + 1) (by omega)
    have hlen := pre.sizes.slice_le t ht
    rw [segStart_succ] at hnext
    have haddr : ((x.sp : ℤ) + t + 1).toNat = x.sp + (t + 1) := by omega
    -- npos := mem[sp + λ + 1] - pos
    light_set ((firstList n t x.codes).length : ℕ) using haddr, hnext, firstList, h9
    rfl
  · replace h9 : ¬ t < 9 := by simpa using h9
    -- npos := 0
    light_set ((firstList n t x.codes).length : ℕ) using firstList, h9
    rfl

/-- Steps (3) and (4) for a term t whose list is not empty: the recursive call and the two calls of
pick lead to the invariant of the loop (`RoundInv`) before round t + 1. -/
theorem prunedChild_ends (C : PrunedCtx lim P h) (ih : PrunedIH lim P h n)
    (hd : d + (n + 1 + 1) ≤ lim.depth) (pre : PrunedPre lim μ (n + 1) x)
    (inv : PrunedInv n x μ μ' t) (ht : t < 10) {μ₁ : ℕ → ℤ} (m : Merged n x t μ' μ₁) (res : ℤ) :
    Ends lim P d prunedChild
      (roundState n x t res (segStart n x.codes t) (firstList n t x.codes).length
        (childList n t x.codes).length μ₁)
      (childTime h (prunedTime h n) n t x.codes)
      fun σ' => ∃ (res' : ℤ) (μ₄ : ℕ → ℤ),
        σ' = roundState n x t res' (segStart n x.codes t) (firstList n t x.codes).length
          (childList n t x.codes).length μ₄ ∧
        PrunedInv n x μ μ₄ (t + 1) := by
  have std := C.std
  light_facts std pre (pre.round ht)
  have hcast : (t : ℤ) * 10 ^ n = ((t * 10 ^ n : ℕ) : ℤ) := by push_cast; rfl
  have hsorted := pairwise_childList (n := n) pre.sorted t
  unfold prunedChild childTime
  -- res := pruned(n - 1, ea + λ * pw, eb + λ * pw, ch, nch, val, nxt, p10)
  light_call (ih (x.child n t) μ₁ (pre.child inv ht m) _ (by omega)) with r₂ μ₂ ⟨hvalues, hframe⟩
  rw [PrunedArgs.child, prunedList_eq_map x.EA x.EB n _ hsorted (lt_of_mem_childList pre.sorted t)]
    at hvalues
  dsimp only [PrunedArgs.child] at hframe
  have ret : Returned n x t μ₁ μ₂ := ⟨hvalues, by light_keep⟩
  -- res := pick(cod + pos, npos, ch, nch, val, out + pos, 0)
  light_call (C.pickSet _ μ₂ (ret.pickFirst pre inv ht m) _ (by omega))
    with r₃ μ₃ ⟨hvalues₃, hrest₃⟩
  dsimp only [PrunedArgs.pick] at hvalues₃ hrest₃
  rw [restrictList_map _ hsorted (pairwise_firstList pre.sorted) firstList_subset_childList]
    at hvalues₃
  have rst : Restricted n x t μ₂ μ₃ := ⟨hvalues₃, hrest₃⟩
  -- res := pick(cod + z0, nz0, ch, nch, val, out + z0, 1)
  refine Ends.callTo (C.pickAdd _ _ μ₃ (rst.pickLast pre inv ht m ret) (rst.acc pre inv ht m ret)
    (by simp) ?_ _ (by omega)) ?_
  · rw [PrunedArgs.pick, zipWith_add_pvSum x n t pre.sorted]
    exact pre.abs_pvSum_le (by omega)
  rintro r₄ μ₄ ⟨hvalues₄, hrest₄⟩
  rw [PrunedArgs.pick, zipWith_add_pvSum x n t pre.sorted] at hvalues₄
  exact ⟨r₄, μ₄, rfl, rst.next pre inv ht m ret hvalues₄ hrest₄⟩

/-- **One round of the loop**: steps (2), (3) and (4) for the term t. -/
theorem prunedRound_ends (C : PrunedCtx lim P h) (ih : PrunedIH lim P h n)
    (hd : d + (n + 1 + 1) ≤ lim.depth) (pre : PrunedPre lim μ (n + 1) x) (ht : t < 10)
    {σ : State} (hσ : RoundInv n x μ t σ) :
    Ends lim P d prunedRound σ (roundTime h (prunedTime h n) n t x.codes)
      (RoundInv n x μ (t + 1)) := by
  obtain ⟨res, pos, npos, nch, μ', rfl, inv⟩ := hσ
  have std := C.std
  light_facts std (pre.round ht)
  unfold prunedRound roundTime
  -- the slice at the output variable of λ
  light_piece (prunedSlice_ends C.std pre inv ht res pos npos nch) with _ rfl
  -- nch := union(cod + pos, npos, cod + z0, nz0, ch)
  light_call (C.union (x.sp + 11 + segStart n x.codes t)
    (x.sp + 11 + segStart n x.codes 9) (x.sp + 11 + x.codes.length) _ _ μ' (inv.first ht)
    (inv.segs 9 (by omega)) (by omega) (by omega) (by omega) _ (by omega))
    with _ μ₁ ⟨rfl, hchild, hrest⟩
  rw [← childList_eq_mergeUnion n x.codes ht] at hchild ⊢
  have m : Merged n x t μ' μ₁ := ⟨hchild, hrest⟩
  -- if 0 < nch
  refine Ends.iteThen (fun hpos => ?_) (fun hzero => ?_)
  · have hne : childList n t x.codes ≠ [] := by
      rintro hnil
      simp [hnil] at hpos
    rw [if_neg hne]
    -- steps (3) and (4)
    light_piece (prunedChild_ends C ih hd pre inv ht m res) with _ ⟨res', μ₄, rfl, inv'⟩
    -- λ := λ + 1
    light_set (t + 1 : ℕ)
    exact ⟨_, _, _, _, μ₄, rfl, inv'⟩
  · have hnil : childList n t x.codes = [] := by
      simpa using hzero
    -- skip; λ := λ + 1
    refine Ends.next 0 (Ends.skip ?_)
    light_set (t + 1 : ℕ)
    exact ⟨_, _, _, _, μ₁, rfl, inv.next_of_nil pre ht m hnil⟩

/-! ## The case n ≥ 1 -/

/-- The running time of the loop over the ten terms. -/
def loopTime (h n : ℕ) (codes : List ℕ) : ℕ :=
  ∑ t ∈ Finset.range 10, ((v LAM <' k 10).cost + 1 + roundTime h (prunedTime h n) n t codes)
    + ((v LAM <' k 10).cost + 1)

/-- The loop, segBounds, fill and 66 more steps are the time of the call. -/
theorem loopTime_add_le (h n : ℕ) (codes : List ℕ) :
    loopTime h n codes + 66 + h * (codes.length + 11) + h * ((sliceList n 9 codes).length + 1)
      ≤ prunedTime h (n + 1) codes := by
  rw [prunedTime, List.sum_map_range, loopTime]
  simp only [Cond.cost, Expr.cost, Nat.reduceAdd]
  omega

/-- Before the loop: afterwards the invariant of the loop (`RoundInv`) holds for t = 0. -/
theorem prunedSetup_ends (C : PrunedCtx lim P h) (hd : d + (n + 1 + 1) ≤ lim.depth)
    (pre : PrunedPre lim μ (n + 1) x) :
    Ends lim P d prunedSetup ⟨frame (x.vals (n + 1)), μ⟩
      (50 + h * (x.codes.length + 11) + h * ((sliceList n 9 x.codes).length + 1))
      (RoundInv n x μ 0) := by
  have std := C.std
  light_facts std pre (pre.round (t := 0) (by omega))
  have hread : μ (x.p10 + n) = (10 : ℤ) ^ n := by
    simpa [powList] using pre.powers n (by simp [powList]; omega)
  have hpw : (10 : ℤ) ^ n ≤ lim.word :=
    le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num : 0 < 10) (by omega : n ≤ n + 2))
      pre.pow
  have hpw0 : (0 : ℤ) ≤ 10 ^ n := by positivity
  have haddr : ((x.sp : ℤ) + 9).toNat = x.sp + 9 := by omega
  unfold prunedSetup
  -- pw := mem[p10 + (n - 1)]
  light_set (10 ^ n : ℕ) using hread
  -- res := segBounds(l, len, pw, sp)
  light_call (C.segBounds n x.l x.sp x.codes μ pre.list pre.sorted pre.lt (by omega)
    (by omega) pre.pow _ (by omega)) with r μa ⟨hbounds, hsegs, hresta⟩
  -- cod := sp + 11; ch := cod + len; val := ch + len; nxt := val + len
  light_set (x.sp + 11 : ℕ)
  light_set (x.sp + 11 + x.codes.length : ℕ)
  light_set (x.sp + 11 + 2 * x.codes.length : ℕ)
  light_set (x.sp + 11 + 3 * x.codes.length : ℕ)
  -- z0 := mem[sp + 9]; nz0 := len - z0
  light_set (segStart n x.codes 9 : ℕ) using haddr, hbounds 9 (by omega)
  light_set ((sliceList n 9 x.codes).length : ℕ)
  -- res := fill(out + z0, nz0, 0)
  light_call (C.fill (x.out + segStart n x.codes 9) (sliceList n 9 x.codes).length 0 μa
    (by omega) (by omega) _ (by omega)) with r' μb ⟨hzero, hrestb⟩
  -- λ := 0
  light_set (0 : ℕ)
  exact ⟨r', 0, 0, 0, μb, by rw [roundState, ← frame_append_zeros _ 3]; rfl,
    PrunedInv.start pre hbounds hsegs hresta hzero hrestb⟩

/-- **The case n + 1**: the frame is set up, and the loop runs through the ten terms. -/
theorem prunedBody_ends_succ (C : PrunedCtx lim P h) (ih : PrunedIH lim P h n)
    (hd : d + (n + 1 + 1) ≤ lim.depth) (pre : PrunedPre lim μ (n + 1) x) :
    Ends lim P d prunedBody ⟨frame (x.vals (n + 1)), μ⟩ (prunedTime h (n + 1) x.codes)
      fun σ' => PrunedPost (n + 1) x μ (σ'.loc 0) σ'.mem := by
  have h100 := C.std.const_le
  have hT := loopTime_add_le h n x.codes
  unfold prunedBody
  -- if n = 0
  refine Ends.iteLast (fun h0 => absurd h0 (by simp; omega)) (fun _ => ?_)
  -- the frame
  refine Ends.next _ ((prunedSetup_ends C hd pre).mono le_rfl fun σ hσ => ?_)
  -- while λ < 10
  refine (Ends.while (RoundInv n x μ) 10 (fun t => roundTime h (prunedTime h n) n t x.codes) hσ
    ?round ?done).mono ?time fun _ hq => hq
  case round =>
    intro t σ ht hσ
    obtain ⟨res, pos, npos, nch, μ', rfl, -⟩ := id hσ
    exact ⟨by light_side, by light_side, prunedRound_ends C ih hd pre ht hσ⟩
  case done =>
    rintro _ ⟨res, pos, npos, nch, μ', rfl, inv⟩
    exact ⟨by light_side, by light_side, inv.result pre.sorted, inv.frame⟩
  case time =>
    change loopTime h n x.codes ≤ _
    light_time

/-! ## The recursion -/

/-- **The pruned recursion meets its entry**, with the constant 50 h + 2000, where h is a common
constant of the four helpers. -/
theorem PrunedCtx.entry (C : PrunedCtx lim P h) : PrunedSpec lim P (50 * h + 2000) := by
  have key : ∀ n, PrunedIH lim P h n := by
    intro n
    induction n with
    | zero => exact fun x μ pre d hd => .of_body C.body (prunedBody_ends_zero C hd pre)
    | succ n ih => exact fun x μ pre d hd => .of_body C.body (prunedBody_ends_succ C ih hd pre)
  exact fun n x μ pre d hd => (key n x μ pre d hd).mono_time (prunedTime_le h n pre.sorted pre.lt)

end Light.Sec2

end
end

section

/-!
# The pruned recursion with its helpers

Let a program hold the bodies of fill, segBounds, union, pick and pruned as its procedures number
pFill, pSegBounds, pUnion, pPick and pPruned.  Then a call of pruned does what PrunedSpec says: it
writes the values of Pruned (Section 2.4.2) at the codes of its list to out, changes no cell but
these and its stack, and takes at most 5500 steps for each call of the recursion and for each code
passed to a call.  The proof puts the specifications of the four helpers into PrunedCtx.entry.
-/

public section

namespace Light.Sec2

open ThreeSumApsp

/-- **pruned** does what PrunedSpec says, in at most 5500 prunedWork steps.  Here
5500 = 50 · 70 + 2000, and 70 is the largest of the constants in the times of the four helpers. -/
theorem pruned_entry {lim : Limits} {P : Program} (std : Std lim)
    (hFill : P[pFill]? = some fillBody) (hSeg : P[pSegBounds]? = some segBoundsBody)
    (hUnion : P[pUnion]? = some unionBody) (hPick : P[pPick]? = some pickBody)
    (hPruned : P[pPruned]? = some prunedBody) : PrunedSpec lim P 5500 :=
  PrunedCtx.entry (h := 70)
    { std := std
      body := hPruned
      fill := fill_entry std hFill (by norm_num)
      segBounds := segBounds_entry std hSeg (by norm_num [cSegBounds])
      union := union_entry std hUnion le_rfl
      pickSet := pickSet_entry std hPick (by norm_num [cPick])
      pickAdd := pickAdd_entry std hPick (by norm_num [cPick]) }

end Light.Sec2

end
end

section

/-!
# The cells of the directory, by name

The routines of Section 4 find the sizes and the addresses of the tables in the directory, the
first cells of the block.  `DirCells p b0 μ` says what the cells that they read hold, one equation
for each cell, under the name that the cell has in the program texts (`Dir.bands`, `Dir.encA`, …).
A proof that treats `x := mem[b0 + Dir.bands]` names the equation `bands`.  The shared stage
establishes all of them (`SharedReadyP.dirCells`).
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp

/-- What the cells of the directory that the routines of Section 4 read hold. -/
structure DirCells (p : Sec2.Par) (b0 : ℕ) (μ : ℕ → ℤ) : Prop where
  levels : μ b0 = (p.L : ℕ)
  inner : μ (b0 + 1) = (p.m : ℕ)
  outer : μ ((b0 : ℤ) + 4).toNat = (p.Lo : ℕ)
  blocks : μ ((b0 : ℤ) + 7).toNat = (p.K0 : ℕ)
  bands : μ ((b0 : ℤ) + 9).toNat = (p.nB : ℕ)
  leaves : μ ((b0 : ℤ) + 10).toNat = (p.T : ℕ)
  mask : μ ((b0 : ℤ) + 21).toNat = (p.aMASK b0 : ℕ)
  band : μ ((b0 : ℤ) + 22).toNat = (p.aBAND b0 : ℕ)
  block : μ ((b0 : ℤ) + 23).toNat = (p.aBLOCK b0 : ℕ)
  digits : μ ((b0 : ℤ) + 24).toNat = (p.aDIG3 b0 : ℕ)
  encA : μ ((b0 : ℤ) + 26).toNat = (p.aENCA b0 : ℕ)
  encB : μ ((b0 : ℤ) + 27).toNat = (p.aENCB b0 : ℕ)
  sharedEnd : μ ((b0 : ℤ) + 30).toNat = (aWD p b0 : ℕ)

/-- After the shared stage the directory holds what `DirCells` says. -/
theorem _root_.Light.Sec2.SharedReadyP.dirCells {p : Sec2.Par} {hmL : p.m ≤ p.L} {aX aY b0 : ℕ}
    {X : Matrix (Fin p.N) (Fin (D p.m)) ℤ} {Y : Matrix (Fin (D p.m)) (Fin p.N) ℤ} {μ : ℕ → ℤ}
    (h : Sec2.SharedReadyP p hmL aX aY b0 X Y μ) : DirCells p b0 μ where
  levels := dir_cell h (j := Dir.levels) (by norm_num)
  inner := dir_cell h (j := Dir.inner) (by norm_num)
  outer := h.dir_read (j := Dir.outer) (by norm_num)
  blocks := h.dir_read (j := Dir.blocks) (by norm_num)
  bands := h.dir_read (j := Dir.bands) (by norm_num)
  leaves := h.dir_read (j := Dir.leaves) (by norm_num)
  mask := h.dir_read (j := Dir.mask) (by norm_num)
  band := h.dir_read (j := Dir.band) (by norm_num)
  block := h.dir_read (j := Dir.block) (by norm_num)
  digits := h.dir_read (j := Dir.digits) (by norm_num)
  encA := h.dir_read (j := Dir.encA) (by norm_num)
  encB := h.dir_read (j := Dir.encB) (by norm_num)
  sharedEnd := h.dir_read (j := Dir.sharedEnd) (by norm_num)

end Light.Sec4

end
end

section

/-!
# The preprocessing of Theorem 30, at a given place of the memory

Proof of Theorem 30, "Preprocessing". The routine first runs the stage that it shares with
Theorem 5: the list of the subsets, the tables for the rows and columns, and the encodings of all
row bands and column bands, at the leaves with at most m nines (the pruned shared stage). It notes t
in the directory, computes the addresses of the areas of Section 4 (preCoreAddr), starts the trie
area with the array [0], and computes the values of all the boxes of all tiles, by Lemma 29
(preCoreFinish). The routine allTiles is handed the encodings as the memory holds them; at the
leaves that it reads they are the true ones (`allTries_mem_eq`). There is one lemma for each of the
two named parts; preCore_spec puts them behind the shared stage.
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

/-! ## The program -/

namespace PreCore

/-- The local variables of preCore: the arguments L, m, t, N, D, aX, aY, b0; a local for results
that are not used; the address of WD, the number nB, the addresses of CUR, BOX, FP, ROOTS, the
number m - t, and the address of TR. -/
abbrev Levels : ℕ := 0
@[inherit_doc Levels] abbrev Inner : ℕ := 1
@[inherit_doc Levels] abbrev Switch : ℕ := 2
@[inherit_doc Levels] abbrev Size : ℕ := 3
@[inherit_doc Levels] abbrev Width : ℕ := 4
@[inherit_doc Levels] abbrev MatX : ℕ := 5
@[inherit_doc Levels] abbrev MatY : ℕ := 6
@[inherit_doc Levels] abbrev Base : ℕ := 7
@[inherit_doc Levels] abbrev Void : ℕ := 8
@[inherit_doc Levels] abbrev Digits : ℕ := 9
@[inherit_doc Levels] abbrev Bands : ℕ := 10
@[inherit_doc Levels] abbrev Cur : ℕ := 11
@[inherit_doc Levels] abbrev Box : ℕ := 12
@[inherit_doc Levels] abbrev Free : ℕ := 13
@[inherit_doc Levels] abbrev Roots : ℕ := 14
@[inherit_doc Levels] abbrev Last : ℕ := 15
@[inherit_doc Levels] abbrev Tries : ℕ := 16

end PreCore

open PreCore in
/-- The addresses of the areas of Section 4, which lie one behind the other from WD on. -/
def preCoreAddr : Stmt :=
  .set Digits (M (v Base +' k Dir.sharedEnd)) ;;
  .set Bands (M (v Base +' k Dir.bands)) ;;
  .set Cur (v Digits +' v Levels) ;;
  .set Box (v Cur +' v Levels) ;;
  .set Free (v Box +' v Levels +' v Inner) ;;
  .set Roots (v Free +' k 1) ;;
  .set Last (v Inner -' v Switch) ;;
  .set Tries (v Roots +' v Bands *' v Bands)

open PreCore in
/-- The trie array starts as [0], of length 1; then the tries of all tiles. -/
def preCoreFinish : Stmt :=
  .store (v Tries) (k 0) ;;
  .store (v Free) (k 1) ;;
  .call Proc.allTiles [M (v Base +' k Dir.encA), M (v Base +' k Dir.encB), v Bands,
    M (v Base +' k Dir.leaves), v Roots, v Tries, v Free, v Cur, v Box, v Levels, v Last] Void

open PreCore in
/-- preCore(L, m, t, N, D, aX, aY, b0) builds the data structure for the matrices at aX and aY in
the block from b0 on. -/
def preCoreBody : Stmt :=
  .call Sec2.pSharedP [v Levels, v Inner, v Size, v Width, v MatX, v MatY, v Base] Void ;;
  .store (v Base +' k Dir.switch) (v Switch) ;;
  preCoreAddr ;;
  preCoreFinish

/-- What the locals hold after the shared stage; r is its result. -/
def preShared (p : Sec2.Par) (t aX aY b0 : ℕ) (r : ℤ) : List ℤ :=
  [p.L, p.m, t, p.N, p.D, aX, aY, b0, r]

/-- What the locals hold after the addresses have been computed. -/
def preLocals (p : Sec2.Par) (t aX aY b0 : ℕ) (r : ℤ) : List ℤ :=
  preShared p t aX aY b0 r ++ [(aWD p b0 : ℤ), p.nB, aCUR p b0, aBOX p b0, aFP p b0, aROOTS p b0,
    (p.m - t : ℕ), aTR p b0]

variable {lim : Limits} {P : Program} {d : ℕ} {p : Sec2.Par} {t : ℕ} {hmL : p.m ≤ p.L}
  {aX aY b0 : ℕ} {X : Matrix (Fin p.N) (Fin (D p.m)) ℤ} {Y : Matrix (Fin (D p.m)) (Fin p.N) ℤ}
  {U : ℤ} {μ : ℕ → ℤ}

/-! ## The addresses -/

/-- The addresses of the areas of Section 4 are computed as the map says. -/
theorem preCoreAddr_spec (ht : t ≤ p.m) (hlim : Lim30 lim p t b0 U)
    (hSR : Sec2.SharedReadyP p hmL aX aY b0 X Y μ) (r : ℤ) :
    Ends lim P d preCoreAddr ⟨frame (preShared p t aX aY b0 r), μ⟩ 38
      (· = ⟨frame (preLocals p t aX aY b0 r), μ⟩) := by
  have dir := hSR.dirCells
  light_facts hlim hlim.std
  obtain ⟨⟩ := areas p t b0
  unfold preLocals preShared
  -- the product nB², in the integers
  have hsq : ((p.nB * p.nB : ℕ) : ℤ) ≤ lim.space := by
    exact_mod_cast (by omega : p.nB * p.nB ≤ lim.space)
  have htr : ((aROOTS p b0 + p.nB * p.nB : ℕ) : ℤ) = aTR p b0 := by
    exact_mod_cast (by omega : aROOTS p b0 + p.nB * p.nB = aTR p b0)
  have hsq0 : (0 : ℤ) ≤ (p.nB : ℤ) * p.nB := by positivity
  push_cast at hsq htr
  -- digits := dir[30]; bands := dir[9]
  light_set (aWD p b0 : ℕ) using dir.sharedEnd
  light_set (p.nB : ℕ) using dir.bands
  -- cur := digits + L; box := cur + L; free := box + L + m; roots := free + 1
  light_set (aCUR p b0 : ℕ)
  light_set (aBOX p b0 : ℕ)
  light_set (aFP p b0 : ℕ)
  light_set (aROOTS p b0 : ℕ)
  -- last := m - t; tries := roots + nB nB
  light_set (p.m - t : ℕ)
  light_set (aTR p b0 : ℕ)
  rfl

/-! ## The tries -/

/-- The arguments of the call of allTiles, and the data behind them: the encodings are what the
memory μ holds. -/
def allArgs (p : Sec2.Par) (t b0 : ℕ) (μ : ℕ → ℤ) : AllTilesArgs where
  L := p.L
  m := p.m
  t := t
  nB := p.nB
  encA := memRow p b0 μ
  encB := memCol p b0 μ
  aENCA := p.aENCA b0
  aENCB := p.aENCB b0
  aR := aROOTS p b0
  tr := aTR p b0
  cap := trieCap p t
  fp := aFP p b0
  cur := aCUR p b0
  box := aBOX p b0

/-- The block, after the shared stage and with the trie array [0], holds what allTiles assumes. -/
theorem allArgs_pre (h : Lim30 lim p t b0 U) (ht : t ≤ p.m) (hX : ∀ i j, |X i j| ≤ U)
    (hY : ∀ i j, |Y i j| ≤ U) (hSR : Sec2.SharedReadyP p hmL aX aY b0 X Y μ)
    (hTM : TrieMem μ (aTR p b0) (trieCap p t) (aFP p b0) [0]) :
    AllTilesPre lim μ (allArgs p t b0 μ) := by
  -- a negative bound U is possible only if there are no entries; then 0 is a bound as well
  obtain ⟨U', hU0, hX', hY', hvalue⟩ : ∃ U' : ℤ, 0 ≤ U' ∧ (∀ i j, |X i j| ≤ U') ∧
      (∀ i j, |Y i j| ≤ U') ∧ 10 ^ p.m * ((7 ^ p.L * U') * (7 ^ p.L * U')) ≤ lim.word := by
    rcases le_or_gt 0 U with h0 | h0
    · exact ⟨U, h0, hX, hY, h.value⟩
    · have hword : (0 : ℤ) ≤ lim.word := le_trans (by norm_num) h.std.const_le
      exact ⟨0, le_rfl, fun i j => absurd ((abs_nonneg _).trans (hX i j)) (not_le.mpr h0),
        fun i j => absurd ((abs_nonneg _).trans (hY i j)) (not_le.mpr h0), by simpa using hword⟩
  have hsp := h.space
  have hT : 10 ^ p.L = p.T := rfl
  obtain ⟨⟩ := areas p t b0
  exact
    { std := h.std
      t_le := ht
      m_le := hmL
      value_le := ⟨7 ^ p.L * U', 7 ^ p.L * U',
        fun β hβ τ hτ => by
          change |memRow p b0 μ β τ| ≤ _
          rw [memRow_eq hSR hβ τ hτ]
          exact (abs_enc_le hmL X Y U' hU0 hX' hY' β β).1 τ,
        fun β hβ τ hτ => by
          change |memCol p b0 μ β τ| ≤ _
          rw [memCol_eq hSR hβ τ hτ]
          exact (abs_enc_le hmL X Y U' hU0 hX' hY' β β).2 τ, hvalue⟩
      pow_le := h.pow_le
      cap_ge := le_rfl
      order := by simp only [allArgs]; rw [hT]; omega
      segA := fun β _ => seg_memEnc μ _ p.L
      segB := fun β _ => seg_memEnc μ _ p.L
      trie := hTM }

/-- The trie area with the array [0], after the two stores. -/
theorem trieMem_start (p : Sec2.Par) (t b0 : ℕ) (μ : ℕ → ℤ) :
    TrieMem (Function.update (Function.update μ (aTR p b0) 0) (aFP p b0) 1) (aTR p b0)
      (trieCap p t) (aFP p b0) [0] := by
  obtain ⟨⟩ := areas p t b0
  refine ⟨fun i hi => ?_, Function.update_self .., by simp [trieCap], Or.inl (by omega)⟩
  obtain rfl : i = 0 := by simpa using hi
  rw [Nat.add_zero, Function.update_of_ne (by omega), Function.update_self]
  rfl

/-- After the shared stage, the last part completes the data structure; it changes only cells from
CUR to the end of the block. -/
theorem preCoreFinish_spec (hAll : AllTilesSpec lim P) (hlim : Lim30 lim p t b0 U) (ht : t ≤ p.m)
    (hX : ∀ i j, |X i j| ≤ U) (hY : ∀ i j, |Y i j| ≤ U) (hd : d + 5 ≤ lim.depth) (r : ℤ)
    (hSR : Sec2.SharedReadyP p hmL aX aY b0 X Y μ) (hcellT : μ (b0 + 31) = t) :
    Ends lim P d preCoreFinish ⟨frame (preLocals p t aX aY b0 r), μ⟩
      (tAllTiles p.L p.m t p.nB + 28) fun σ' =>
      DSReady p t hmL aX aY b0 X Y σ'.mem ∧
        SameOutside μ σ'.mem (aCUR p b0) (top p t b0 - aCUR p b0) := by
  light_facts hlim hlim.std
  have hend : p.sharedEnd b0 = aWD p b0 := rfl
  obtain ⟨⟩ := areas p t b0
  unfold preLocals preShared
  -- TR[0] := 0; FP := 1
  light_store (aTR p b0) 0
  light_store (aFP p b0) 1
  have hTM := trieMem_start p t b0 μ
  have same : SameOutside μ (Function.update (Function.update μ (aTR p b0) 0) (aFP p b0) 1)
      (aCUR p b0) (top p t b0 - aCUR p b0) :=
    (SameOutside.refl.update (by omega) 0).update (by omega) 1
  generalize Function.update (Function.update μ (aTR p b0) 0) (aFP p b0) 1 = μ₁ at *
  have hSR₁ : Sec2.SharedReadyP p hmL aX aY b0 X Y μ₁ :=
    hSR.of_agree fun b hb _ => same b (Or.inl (by omega))
  have dir := hSR₁.dirCells
  -- the tries of all tiles
  light_call (hAll _ μ₁ (allArgs_pre hlim ht hX hY hSR₁ hTM))
    using allArgs, dir.encA, dir.encB, dir.leaves, Sec2.Par.T with r' μ₂ ⟨hTM₂, hroots, same₂⟩
  -- the tries of the encodings as the memory holds them are those of the true encodings
  have htries : (allArgs p t b0 μ₁).tries = dsTries p t hmL X Y := allTries_mem_eq hSR₁
  rw [htries] at hTM₂ hroots
  have same' : SameOutside μ μ₂ (aCUR p b0) (top p t b0 - aCUR p b0) :=
    same.then same₂ fun b hb =>
      ⟨hb, by change b < aCUR p b0 ∨ aTR p b0 + trieCap p t ≤ b; omega⟩
  exact ⟨⟨hSR.of_agree fun b hb _ => same' b (Or.inl (by omega)),
    (same' _ (Or.inl (by omega))).trans hcellT, hroots, hTM₂.seg⟩, same'⟩

/-! ## The routine -/

/-- **preCore** meets its specification. -/
theorem preCore_spec {c : ℕ} (hP : P[Proc.preCore]? = some preCoreBody)
    (hShared : Sec2.SharedSpecP lim P c) (hAll : AllTilesSpec lim P) : PreCoreSpec lim P c := by
  intro p t hmL aX aY b0 X Y U μ ht hlim hX hY hMX hMY haX haY
  refine fun d hd => ⟨preCoreBody, hP, ?_⟩
  light_facts hlim hlim.std
  have hend : p.sharedEnd b0 = aWD p b0 := rfl
  obtain ⟨⟩ := areas p t b0
  unfold tPreCore
  -- the shared stage
  light_call (hShared p hmL aX aY b0 μ X Y U
    { space := by omega, matX := hMX, matY := hMY, belowX := haX, belowY := haY, absX := hX
      absY := hY, seven := hlim.enc, ten := hlim.pow }) with r μ₁ ⟨hSR₁, same₁⟩
  -- dir[31] := t
  light_store (b0 + 31) t
  have hSR₂ : Sec2.SharedReadyP p hmL aX aY b0 X Y (Function.update μ₁ (b0 + 31) t) :=
    hSR₁.of_agree fun b _ hb => Function.update_of_ne hb ..
  -- the addresses
  light_piece (preCoreAddr_spec ht hlim hSR₂ r) with _ rfl
  -- the tries
  refine (preCoreFinish_spec hAll hlim ht hX hY (by omega) r hSR₂ (Function.update_self ..)).mono
    (by simp; omega) ?_
  rintro σ' ⟨hDS, same₂⟩
  refine ⟨hDS, fun b hb => ?_⟩
  rw [same₂ b (by omega), Function.update_of_ne (by omega), same₁ b (by omega)]

end Light.Sec4

end
end

section

/-!
# The boxes with e stars go into the trie of their tile (Lemma 29)

"Given the two encodings of a tile, we can compute the values of all these boxes, and store them in
the trie for that tile, in O(L) time and space per box."  "We compute the values of the boxes in
increasing order of their number of stars."  This routine handles the boxes with e stars.  It goes
through the leaves with between e and m - t symbols P₀ in lexicographic order.  For each of them it
turns the first e nines into stars, which gives the next box with e stars; computes the value of the
box, for e = 0 as the product of the two encoded numbers at its code and for e ≥ 1 as the sum of the
values of ten boxes with e - 1 stars, looked up in the trie of the tile; and inserts the box with
its value into the trie.

1. The first section is about lists only: `fillAt` is the trie array after the first i boxes, and
   `StarBox` collects what the routine needs to know about a box with stars (`exists_starBox`).
2. `FillListArgs` holds the data of one run, `FillListPre` what the routine assumes, and
   `FillList.Callees` the specifications of the routines that are called.  `FillList.Inv` is the
   invariant of the loop, and `FillList.RoundFacts` what is known in a round once the box has been
   written.  A round is the call of starFirst, the value (`value_zero_spec`, `value_succ_spec`,
   `fillValue_spec`) and the end of the round (`tail_spec`); together they are `round_spec`, and
   `body_spec` is the whole run.  `fillList_spec` is the specification.
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Sec4

open ThreeSumApsp.Spec

/-! ## The trie array after the first boxes -/

section pure

variable {L m t : ℕ} {encA encB : Leaf L → ℤ} {e tile lo : ℕ} {roots : ℕ → ℕ}
  {old : ℕ × List ℕ → Option ℤ} {T : List ℤ}

/-- The trie array after the first i boxes with e stars. -/
def fillAt (L m t : ℕ) (encA encB : Leaf L → ℤ) (root e : ℕ) (T : List ℤ) (i : ℕ) : List ℤ :=
  fillTrie (arrT encA) (arrT encB) root e ((starBoxes L m t e).take i) T

private theorem fillAt_zero (root : ℕ) : fillAt L m t encA encB root e T 0 = T := by
  simp [fillAt, fillTrie]

private theorem fillAt_length (root : ℕ) :
    fillAt L m t encA encB root e T (nineStrs L e (m - t)).length
      = fillTrie (arrT encA) (arrT encB) root e (starBoxes L m t e) T := by
  rw [fillAt, ← length_starBoxes_eq_length_nineStrs, List.take_length]

/-- One more box: it is inserted with the value computed from the array so far. -/
private theorem fillAt_succ (root : ℕ) {i : ℕ} (hi : i < (nineStrs L e (m - t)).length) :
    fillAt L m t encA encB root e T (i + 1)
      = trieInsert (fillAt L m t encA encB root e T i) root
          (starFirst e (nineStrs L e (m - t))[i])
          (boxValue (arrT encA) (arrT encB) (fillAt L m t encA encB root e T i) root e
            (starFirst e (nineStrs L e (m - t))[i])) := by
  have hi' : i < (starBoxes L m t e).length := by rwa [length_starBoxes_eq_length_nineStrs]
  have hbox : (starBoxes L m t e)[i] = starFirst e (nineStrs L e (m - t))[i] := by simp [starBoxes]
  unfold fillAt fillTrie
  rw [← List.take_append_getElem hi', List.foldl_append, hbox]
  rfl

/-- What the tries hold after the first i boxes. -/
private theorem fillAt_rep (hroot : roots tile ≠ 0)
    (hrep : TrieRep L lo T roots (storedUpTo old tile (arrT encA) (arrT encB) L m t e [])) (i : ℕ) :
    TrieRep L lo (fillAt L m t encA encB (roots tile) e T i) roots
      (storedUpTo old tile (arrT encA) (arrT encB) L m t e ((starBoxes L m t e).take i)) :=
  fillTrie_rep hroot ((starBoxes L m t e).take i) [] T (fun _ hl => List.mem_of_mem_take hl) hrep

/-- The array grows by at most 11 L cells for each box. -/
private theorem length_fillAt_le (root i : ℕ) :
    (fillAt L m t encA encB root e T i).length ≤ T.length + 11 * L * i :=
  (length_fillTrie_le (arrT encA) (arrT encB) root e L ((starBoxes L m t e).take i)
    (fun _ hl => (starBoxes_digits (List.mem_of_mem_take hl)).1) T).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (List.length_take_le _ _)) _)

/-- An entry of the array of an encoding is a value of the encoding. -/
private theorem abs_getD_arrT_le (enc : Leaf L → ℤ) {A : ℤ} (hA : ∀ τ, |enc τ| ≤ A) {c : ℕ}
    (hc : c < 10 ^ L) : |(arrT enc).getD c 0| ≤ A := by
  have hval : (arrT enc).getD c 0 = enc (decodeT L c) :=
    getD_arrStr_of_lt termEquiv enc hc
  rw [hval]
  exact hA _

/-- What the routine needs to know about a box with e + 1 stars. -/
structure StarBox (L : ℕ) (encA encB : Leaf L → ℤ) (Ti : List ℤ) (root e : ℕ) (bx : List ℕ)
    (bound : ℤ) (p : ℕ) : Prop where
  /-- p is the position of the last star. -/
  last : lastStar bx = some p
  lt : p < L
  /-- The ten strings are stored in the trie. -/
  walk : ∀ d < 10, WalkOK Ti root (bx.set p d)
  /-- The partial sums of their values are bounded. -/
  sums : ∀ j, |((tenValues (trieLookup Ti root) bx p).take j).sum| ≤ bound
  value : boxValue (arrT encA) (arrT encB) Ti root (e + 1) bx
    = (tenValues (trieLookup Ti root) bx p).sum

/-- A box with e' + 1 stars, in a trie that holds the boxes with at most e' stars, is as `StarBox`
says. -/
private theorem exists_starBox {e' : ℕ} {Ti : List ℤ} {pre : List (List ℕ)} {bx : List ℕ} {A B : ℤ}
    (hA : ∀ τ, (digitsT τ).count 9 ≤ m → |encA τ| ≤ A)
    (hB : ∀ τ, (digitsT τ).count 9 ≤ m → |encB τ| ≤ B)
    (hrep : TrieRep L lo Ti roots
      (storedUpTo old tile (arrT encA) (arrT encB) L m t (e' + 1) pre))
    (hbx : bx ∈ starBoxes L m t (e' + 1)) :
    ∃ p, StarBox L encA encB Ti (roots tile) e' bx (10 ^ (e' + 1) * (A * B)) p := by
  obtain ⟨p, hp, hset⟩ := exists_lastStar_of_mem_starBoxes hbx
  obtain ⟨π, rfl⟩ := exists_of_mem_starBoxes bx hbx
  have hpL : p < L := by
    have hstar := ((lastStar_eq_some_iff _ _).1 hp).1
    by_contra hc
    rw [List.getD_eq_default _ _ (by rw [length_digitsC]; omega)] at hstar
    omega
  have hstored : ∀ d < 10, storedUpTo old tile (arrT encA) (arrT encB) L m t (e' + 1) pre
      (tile, (digitsC π).set p d)
        = some (dpValueD (arrT encA) (arrT encB) e' ((digitsC π).set p d)) := fun d hd =>
    storedUpTo_of_lt pre (Nat.lt_succ_self e') (hset d hd)
  have hmap : tenValues (trieLookup Ti (roots tile)) (digitsC π) p
      = tenValues (dpValueD (arrT encA) (arrT encB) e') (digitsC π) p :=
    List.map_congr_left fun d hd => hrep.lookup tile _
      (starBoxes_digits (hset d (List.mem_range.1 hd))).2 _ (hstored d (List.mem_range.1 hd))
  refine ⟨p, hp, hpL, fun d hd => hrep.walkOK tile _ (starBoxes_digits (hset d hd)).2 _
    (hstored d hd), fun j => ?_, by rw [boxValue, sumAtLastStar, hp]⟩
  -- the ten boxes have e' stars: the dynamic program reads the encodings only at retained leaves,
  -- where they agree with the clipped encodings, which are bounded everywhere
  have hclip : tenValues (dpValueD (arrT encA) (arrT encB) e') (digitsC π) p
      = tenValues (dpValueD (arrT (clipT m encA)) (arrT (clipT m encB)) e') (digitsC π) p :=
    List.map_congr_left fun d hd => (dpValueD_congr (retAgree_clipT m encA)
      (retAgree_clipT m encB) e' (hset d (List.mem_range.1 hd))).symm
  rw [hmap, hclip]
  exact abs_dp_partial_sum_le (abs_clipT_le hA) (abs_clipT_le hB) e' π ⟨p, hpL⟩ j

end pure

/-! ## The program -/

namespace FillList

/-- The local variables of fillList: the arguments (the number e of stars, the root of the trie of
the tile, the addresses of the two encodings, the base of the trie area, the address of the free
pointer, the addresses of the leaf and of the box, their length, and m - t), whether there is
another leaf, the position of the last star, the value of the box, its code, and results that are
not used. -/
abbrev Stars : ℕ := 0
@[inherit_doc Stars] abbrev Root : ℕ := 1
@[inherit_doc Stars] abbrev EncA : ℕ := 2
@[inherit_doc Stars] abbrev EncB : ℕ := 3
@[inherit_doc Stars] abbrev Area : ℕ := 4
@[inherit_doc Stars] abbrev Free : ℕ := 5
@[inherit_doc Stars] abbrev LeafAt : ℕ := 6
@[inherit_doc Stars] abbrev BoxAt : ℕ := 7
@[inherit_doc Stars] abbrev Len : ℕ := 8
@[inherit_doc Stars] abbrev MaxNines : ℕ := 9
@[inherit_doc Stars] abbrev More : ℕ := 10
@[inherit_doc Stars] abbrev LastStar : ℕ := 11
@[inherit_doc Stars] abbrev Value : ℕ := 12
@[inherit_doc Stars] abbrev Code : ℕ := 13
@[inherit_doc Stars] abbrev Junk : ℕ := 14

end FillList

open FillList

/-- The value of a box without stars: the product of the two encoded numbers at its code. -/
def fillValueZero : Stmt :=
  .call Proc.horner [v BoxAt, v Len] Code ;;
  .set Value (M (v EncA +' v Code) *' M (v EncB +' v Code))

/-- The value of the box: for a box with stars, the sum of ten values looked up in the trie that is
being filled. -/
def fillValue : Stmt :=
  .ite (v Stars =' k 0) fillValueZero
    (.call Proc.sumTen [v Area, v Root, v BoxAt, v Len, v LastStar] Value)

/-- The end of a round: insert the box with its value, and form the next leaf. -/
def fillTailStmt : Stmt :=
  .call Proc.insert [v Area, v Root, v BoxAt, v Len, v Value, v Free] Junk ;;
  .call Proc.nineNext [v LeafAt, v Len, v Stars, v MaxNines] More

/-- One round: the box of the leaf, its value, the insertion, the next leaf. -/
def fillRound : Stmt :=
  .call Proc.starFirst [v LeafAt, v BoxAt, v Len, v Stars] LastStar ;;
  fillValue ;;
  fillTailStmt

/-- fillList(e, root, encA, encB, area, free, leaf, box, len, m - t): start with the least leaf, and
handle one leaf in each round as long as there is another. -/
def fillListBody : Stmt :=
  .call Proc.nineFirst [v LeafAt, v Len, v Stars] Junk ;;
  .set More (k 1) ;;
  .while (v More =' k 1) fillRound

namespace FillListArgs

variable (x : FillListArgs)

/-- The leaves that the run goes through. -/
abbrev leaves : List (List ℕ) := nineStrs x.L x.e (x.m - x.t)

/-- The trie array after the first i boxes. -/
abbrev trieAt (i : ℕ) : List ℤ := fillAt x.L x.m x.t x.encA x.encB x.root x.e x.T i

/-- The value that the routine computes for a box, from the trie array Ti. -/
abbrev value (Ti : List ℤ) (bx : List ℕ) : ℤ :=
  boxValue (arrT x.encA) (arrT x.encB) Ti x.root x.e bx

/-- The locals: the ten arguments, and then More, LastStar, Value, Code and Junk. -/
abbrev locals (more star value code junk : ℤ) : ℕ → ℤ :=
  frame [x.e, x.root, x.aA, x.aB, x.tr, x.fp, x.cur, x.box, x.L, (x.m - x.t : ℕ), more, star, value,
    code, junk]

end FillListArgs

namespace FillList

/-- The routines that fillList calls meet their specifications. -/
structure Callees (lim : Limits) (P : Program) : Prop where
  first : NineFirstSpec lim P
  next : NineNextSpec lim P
  star : StarFirstSpec lim P
  horner : HornerSpec lim P
  insert : InsertSpec lim P
  box : SumTenSpec lim P

/-- The memory ν before round number i: leaf number i, if there is one, is at cur; the first i boxes
have been inserted; the two encodings are in place. -/
structure MemInv (μ : ℕ → ℤ) (x : FillListArgs) (i : ℕ) (ν : ℕ → ℤ) : Prop where
  leaf : ∀ h : i < x.leaves.length, SegN ν x.cur x.leaves[i]
  trie : TrieMem ν x.tr x.cap x.fp (x.trieAt i)
  segA : Seg ν x.aA (arrT x.encA)
  segB : Seg ν x.aB (arrT x.encB)
  same : SameOutsideTile μ ν x.L x.tr x.cap x.fp x.cur x.box

/-- The invariant of the loop, before round number i: the arguments are in place, More says whether
there is a leaf number i, and the memory is as `MemInv` says. -/
def Inv (μ : ℕ → ℤ) (x : FillListArgs) (i : ℕ) (σ : State) : Prop :=
  ∃ (star value code junk : ℤ) (ν : ℕ → ℤ),
    σ = ⟨x.locals (if i < x.leaves.length then 1 else 0) star value code junk, ν⟩ ∧ MemInv μ x i ν

/-- What is known in round number i once the box has been written: l is the leaf, Ti the trie array
before the round, ν the memory. -/
structure RoundFacts (μ : ℕ → ℤ) (x : FillListArgs) (i : ℕ) (l : List ℕ) (Ti : List ℤ)
    (ν : ℕ → ℤ) : Prop where
  leaf_mem : l ∈ x.leaves
  box_mem : starFirst x.e l ∈ starBoxes x.L x.m x.t x.e
  /-- nineNext goes to leaf number i + 1. -/
  next : nineNext x.e (x.m - x.t) l = x.leaves[i + 1]?
  /-- The round inserts the box with its value. -/
  succ : x.trieAt (i + 1) = trieInsert Ti x.root (starFirst x.e l) (x.value Ti (starFirst x.e l))
  /-- The trie holds the boxes with fewer stars and the first i boxes with e stars. -/
  rep : TrieRep x.L x.lo Ti x.roots (x.stored ((starBoxes x.L x.m x.t x.e).take i))
  room : Ti.length + 11 * x.L ≤ x.cap
  trie : TrieMem ν x.tr x.cap x.fp Ti
  segA : Seg ν x.aA (arrT x.encA)
  segB : Seg ν x.aB (arrT x.encB)
  leaf : SegN ν x.cur l
  box : SegN ν x.box (starFirst x.e l)
  same : SameOutsideTile μ ν x.L x.tr x.cap x.fp x.cur x.box

section round

variable {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ} {x : FillListArgs} {i : ℕ} {l : List ℕ}
  {Ti : List ℤ} {ν : ℕ → ℤ} {more star value code junk : ℤ}

/-- The end of a round: the box is inserted with its value, and the next leaf is formed. -/
private theorem tail_spec (K : Callees lim P) (H : FillListPre lim μ x) (hd : d + 2 ≤ lim.depth)
    (R : RoundFacts μ x i l Ti ν) :
    Ends lim P d fillTailStmt
      ⟨x.locals more star (x.value Ti (starFirst x.e l)) code junk, ν⟩
      (tInsert x.L + tNineNext x.L + 14) (Inv μ x (i + 1)) := by
  have C := H.ctx
  have hlen := length_of_mem_nineStrs R.leaf_mem
  obtain ⟨hbox_len, hbox_digits⟩ := starBoxes_digits R.box_mem
  have hlenA := length_arrT x.encA
  have hlenB := length_arrT x.encB
  have hlayout := C.layout
  have hsame := R.same
  have hmore : (if (nineNext x.e (x.m - x.t) l).isSome then (1 : ℤ) else 0)
      = if i + 1 < x.leaves.length then 1 else 0 := by
    rw [R.next]
    simp
  -- junk := insert(area, root, box, len, value, free)
  light_call (K.insert
    { tr := x.tr, root := x.root, key := x.box, L := x.L, val := x.value Ti (starFirst x.e l),
      fp := x.fp, cap := x.cap, T := Ti, kl := starFirst x.e l } ν
    { trie := R.trie, seg := R.box, len := hbox_len, digits := hbox_digits
      walk := R.rep.insertOK x.tile H.root_ne _ hbox_len hbox_digits
      room := hbox_len ▸ R.room } _ (by omega)) with _ νins ⟨htrie, hins⟩
  dsimp only at htrie hins
  -- more := nineNext(leaf, len, stars, m - t)
  light_call (K.next x.cur x.L x.e (x.m - x.t) l νins R.leaf.keep R.leaf_mem (by omega) _
    (by omega)) with res νnext ⟨hnextLeaf, hres, hnext⟩
  rw [hmore] at hres
  rw [R.next] at hnextLeaf
  refine ⟨_, _, _, _, νnext, by rw [hres]; rfl, fun h => ?_, ?_, R.segA.keep, R.segB.keep,
    by light_keep⟩
  · rwa [List.getElem?_eq_getElem h] at hnextLeaf
  · rw [R.succ]
    exact htrie.keep

/-- The value of a box without stars. -/
private theorem value_zero_spec (K : Callees lim P) (H : FillListPre lim μ x)
    (hd : d + 2 ≤ lim.depth) (he : x.e = 0) (R : RoundFacts μ x i l Ti ν) :
    Ends lim P d fillValueZero ⟨x.locals more star value code junk, ν⟩ (tHorner x.L + 14)
      fun σ' => ∃ code' : ℤ,
        σ' = ⟨x.locals more star (x.value Ti (starFirst x.e l)) code' junk, ν⟩ := by
  have C := H.ctx
  have hw := C.std.space_le
  have hlayout := C.layout
  have hlen := length_of_mem_nineStrs R.leaf_mem
  have hdigits := ((mem_nineStrs l).1 R.leaf_mem).2.1
  obtain ⟨A, B, hA, hB, hword⟩ := C.value_le
  have hbox := R.box
  have hvalue : x.value Ti (starFirst x.e l)
      = (arrT x.encA).getD (ofDigitList 10 l) 0 * (arrT x.encB).getD (ofDigitList 10 l) 0 := by
    rw [FillListArgs.value, he, starFirst_zero, boxValue_zero _ _ Ti x.root hdigits, leafProduct]
  rw [he, starFirst_zero] at hbox
  rw [hvalue]
  have hcode : ofDigitList 10 l < 10 ^ x.L := hlen ▸ ofDigitList_lt l hdigits
  -- the leaf has at most m - t nines: the encodings agree there with the clipped ones
  have hc9 : l.count 9 ≤ x.m := ((mem_nineStrs l).1 R.leaf_mem).2.2.2.trans (Nat.sub_le _ _)
  have hAc : |(arrT x.encA).getD (ofDigitList 10 l) 0| ≤ A := by
    rw [← retAgree_clipT x.m x.encA l hlen hdigits hc9]
    exact abs_getD_arrT_le _ (abs_clipT_le hA) hcode
  have hBc : |(arrT x.encB).getD (ofDigitList 10 l) 0| ≤ B := by
    rw [← retAgree_clipT x.m x.encB l hlen hdigits hc9]
    exact abs_getD_arrT_le _ (abs_clipT_le hB) hcode
  -- code := horner(box, len)
  light_call (K.horner x.box x.L l ν hbox hlen hdigits (by omega) C.pow_le _
    (by omega)) with _ ν' ⟨rfl, hν'⟩
  obtain rfl : ν = ν' := hν'.symm
  generalize ofDigitList 10 l = c at hcode hAc hBc
  have hcellA : ν (x.aA + c) = (arrT x.encA).getD c 0 := R.segA.getD (by rwa [length_arrT]) 0
  have hcellB : ν (x.aB + c) = (arrT x.encB).getD c 0 := R.segB.getD (by rwa [length_arrT]) 0
  -- the product of two encoded numbers fits in a word
  have hprod : |(arrT x.encA).getD c 0 * (arrT x.encB).getD c 0| ≤ lim.word := by
    rw [abs_mul]
    calc |(arrT x.encA).getD c 0| * |(arrT x.encB).getD c 0|
        ≤ A * B := mul_le_mul hAc hBc (abs_nonneg _) ((abs_nonneg _).trans hAc)
      _ ≤ 10 ^ x.m * (A * B) := le_mul_of_one_le_left
          (mul_nonneg_of_abs_le (abs_clipT_le hA) (abs_clipT_le hB)) (one_le_pow₀ (by norm_num))
      _ ≤ lim.word := hword
  generalize (arrT x.encA).getD c 0 = y at hcellA hprod
  generalize (arrT x.encB).getD c 0 = z at hcellB hprod
  -- value := mem[encA + code] * mem[encB + code]
  light_set (y * z) using hcellA, hcellB, abs_le.mp hprod
  exact ⟨c, rfl⟩

/-- The value of a box with stars. -/
private theorem value_succ_spec (K : Callees lim P) (H : FillListPre lim μ x)
    (hd : d + 2 ≤ lim.depth) (he : x.e ≠ 0) (R : RoundFacts μ x i l Ti ν) :
    Ends lim P d (.call Proc.sumTen [v Area, v Root, v BoxAt, v Len, v LastStar] Value)
      ⟨x.locals more ((lastStar (starFirst x.e l)).getD 0 : ℕ) value code junk, ν⟩
      (tSumTen x.L + 7) fun σ' =>
        σ' = ⟨x.locals more ((lastStar (starFirst x.e l)).getD 0 : ℕ)
          (x.value Ti (starFirst x.e l)) code junk, ν⟩ := by
  have C := H.ctx
  obtain ⟨hbox_len, hbox_digits⟩ := starBoxes_digits R.box_mem
  obtain ⟨A, B, hA, hB, hword⟩ := C.value_le
  obtain ⟨e', he'⟩ : ∃ e', x.e = e' + 1 := ⟨x.e - 1, by omega⟩
  have hstars := H.stars_le
  have hrep := R.rep
  have hbox_mem := R.box_mem
  have hbox := R.box
  generalize starFirst x.e l = bx at hbox_mem hbox hbox_len hbox_digits ⊢
  dsimp only [FillListArgs.stored] at hrep
  rw [he'] at hrep hbox_mem
  obtain ⟨p, hstar⟩ := exists_starBox hA hB hrep hbox_mem
  have hle := R.trie.le_cap
  have hlayout := C.layout
  -- the partial sums are at most 10^{e'+1} A B ≤ 10^m A B
  have hbound : (10 : ℤ) ^ (e' + 1) * (A * B) ≤ lim.word :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
      (mul_nonneg_of_abs_le (abs_clipT_le hA) (abs_clipT_le hB))).trans hword
  have hvalue : x.value Ti bx
      = ((List.range 10).map fun d => trieLookup Ti x.root (bx.set p d)).sum := by
    rw [FillListArgs.value, he']
    exact hstar.value
  rw [hvalue, hstar.last]
  -- value := sumTen(area, root, box, len, lastStar)
  light_call (K.box
    { tr := x.tr, root := x.root, box := x.box, L := x.L, p := p, T := Ti, l := bx } ν
    { area := R.trie.seg, seg := hbox, len := hbox_len, star := hbox_len ▸ hstar.lt
      digits := hbox_digits, walk := hstar.walk
      sums := fun j _ => (hstar.sums j).trans hbound } _ (by omega)) with _ ν' ⟨rfl, hν'⟩
  rw [hν']
  rfl

/-- The value of the box. -/
private theorem fillValue_spec (K : Callees lim P) (H : FillListPre lim μ x)
    (hd : d + 2 ≤ lim.depth) (R : RoundFacts μ x i l Ti ν) :
    Ends lim P d fillValue
      ⟨x.locals more ((lastStar (starFirst x.e l)).getD 0 : ℕ) value code junk, ν⟩
      (tHorner x.L + tSumTen x.L + 18) fun σ' => ∃ code' : ℤ,
        σ' = ⟨x.locals more ((lastStar (starFirst x.e l)).getD 0 : ℕ)
          (x.value Ti (starFirst x.e l)) code' junk, ν⟩ := by
  have hword := H.ctx.std.const_le
  -- if stars = 0
  refine Ends.iteLast (fun hz => ?_) (fun hz => ?_)
  · light_piece (value_zero_spec K H hd (by simpa using hz) R)
  · exact (value_succ_spec K H hd (by simpa using hz) R).mono (by light_time) fun _ h => ⟨code, h⟩

/-- One round of the loop handles leaf number i. -/
private theorem round_spec (K : Callees lim P) (H : FillListPre lim μ x) (hd : d + 2 ≤ lim.depth)
    (hi : i < x.leaves.length) (I : MemInv μ x i ν) :
    Ends lim P d fillRound ⟨x.locals more star value code junk, ν⟩ (tFillRound x.L)
      (Inv μ x (i + 1)) := by
  have C := H.ctx
  have hroom : (x.trieAt i).length + 11 * x.L ≤ x.cap := by
    have hlen : (x.trieAt i).length ≤ x.T.length + 11 * x.L * i :=
      length_fillAt_le x.root i
    have hmul : 11 * x.L * (i + 1) ≤ 11 * x.L * x.leaves.length := Nat.mul_le_mul_left _ hi
    have hcap : x.T.length + 11 * x.L * x.leaves.length ≤ x.cap := by
      have hroom := H.room
      rwa [FillListArgs.boxes, length_starBoxes_eq_length_nineStrs] at hroom
    rw [Nat.mul_add_one] at hmul
    omega
  have hlenA := length_arrT x.encA
  have hlenB := length_arrT x.encB
  have hlayout := C.layout
  have hlen := length_of_mem_nineStrs (List.getElem_mem hi)
  have hsame₀ := I.same
  unfold tFillRound
  -- lastStar := starFirst(leaf, box, len, stars)
  light_call (K.star x.cur x.box x.L x.e _ ν (I.leaf hi) hlen (by omega) (by omega)
    (by omega) _ (by omega)) with _ νbox ⟨hbox, rfl, hsame⟩
  have R : RoundFacts μ x i x.leaves[i] (x.trieAt i) νbox :=
    { leaf_mem := List.getElem_mem hi, box_mem := starFirst_mem_starBoxes hi
      next := nineNext_getElem x.L x.e (x.m - x.t) i hi, succ := fillAt_succ x.root hi
      rep := fillAt_rep H.root_ne H.rep i, room := hroom
      trie := I.trie.keep, segA := I.segA.keep, segB := I.segB.keep, leaf := (I.leaf hi).keep
      box := hbox, same := by light_keep }
  -- fillValue
  light_piece (fillValue_spec K H hd R) with _ ⟨code', rfl⟩
  -- fillTailStmt
  light_piece (tail_spec K H hd R)

/-- The whole run. -/
private theorem body_spec (K : Callees lim P) (H : FillListPre lim μ x)
    (hd : d + 2 ≤ lim.depth) :
    Ends lim P d fillListBody ⟨frame x.vals, μ⟩ (tFillList x.L x.leaves.length) fun σ' =>
        TrieMem σ'.mem x.tr x.cap x.fp (x.trieAt x.leaves.length) ∧
          SameOutsideTile μ σ'.mem x.L x.tr x.cap x.fp x.cur x.box := by
  have C := H.ctx
  have hword := C.std.const_le
  have heL : x.e ≤ x.L := by have := C.ht; have := C.hmL; have := H.stars_le; omega
  have hpos := length_nineStrs_pos heL H.stars_le
  have hfirst : (nineStrs x.L x.e (x.m - x.t))[0] = nineFirst x.L x.e := getElem_nineStrs hpos
  have hlayout := C.layout
  have hlenA := length_arrT x.encA
  have hlenB := length_arrT x.encB
  unfold tFillList
  -- junk := nineFirst(leaf, len, stars)
  light_call (K.first x.cur x.L x.e μ heL (by omega) _ (by omega)) with res ν ⟨hleaf, hsame⟩
  -- more := 1
  light_set (1 : ℕ)
  -- while more = 1
  refine Ends.whileConst (Inv μ x) x.leaves.length (tFillRound x.L) ?start ?round ?done ?time
  case start =>
    refine ⟨0, 0, 0, res, ν, by rw [if_pos hpos]; rfl, fun _ => hfirst ▸ hleaf, ?_,
      H.segA.keep, H.segB.keep, by light_keep⟩
    rw [FillListArgs.trieAt, fillAt_zero]
    exact H.trie.keep
  case round =>
    rintro i _ hi ⟨star, value, code, junk, ν', rfl, I⟩
    exact ⟨by simp; omega, by simp [hi], round_spec K H hd hi I⟩
  case done =>
    rintro _ ⟨star, value, code, junk, ν', rfl, I⟩
    exact ⟨by simp; omega, by simp, I.trie, I.same⟩
  case time =>
    -- the test of the loop and a round are the time of one box
    have hstep : (v More =' k 1).cost + 1 + tFillRound x.L = tFillStep x.L := by
      simp [tFillStep]
      omega
    rw [hstep]
    light_time

end round

end FillList

/-- **fillList** inserts the boxes with e stars, with their values, into the trie of their tile. -/
theorem fillList_spec {lim : Limits} {P : Program} (hP : P[Proc.fillList]? = some fillListBody)
    (hFirst : NineFirstSpec lim P) (hNext : NineNextSpec lim P) (hStar : StarFirstSpec lim P)
    (hHorner : HornerSpec lim P) (hInsert : InsertSpec lim P) (hBox : SumTenSpec lim P) :
    FillListSpec lim P := by
  intro x μ pre d hd
  rw [FillListArgs.boxes, length_starBoxes_eq_length_nineStrs, ← fillAt_length]
  exact .of_body hP (body_spec ⟨hFirst, hNext, hStar, hHorner, hInsert, hBox⟩ pre hd)

end Light.Sec4

end
end

section

/-!
# Inserting a string into a trie (Lemma 29)

"inserting them into the trie also takes O(L) operations per box, and adds at most L vertices per
box."  New vertices are taken from the end of the part of the trie area that is in use, whose length
is kept in the cell fp.  No routine relies on what the free part of the area holds: the eleven cells
of a new vertex are cleared.  Addresses are relative to the base of the area, so the models are
`Spec.trieNew` and `Spec.trieInsert`.

1. `Ends.clearLoop` is the rule for the loop that clears cells.  `TrieMem.new` and `TrieMem.set`
   say what the trie area holds after a new vertex has been cleared and after a cell has been
   written.
2. `newRoot_spec`: a new vertex as a root.
3. `alloc_spec`: a new vertex as a child.  `Insertion.child` is the array after the test for the
   child, and `Insertion.Progress.step` says that the insertion goes on from the child in that
   array.
4. `insert_spec`: the loop goes down one level in each round (`Insertion.Inv`,
   `Insertion.round_spec`).
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {d : ℕ}

/-! ## Clearing cells -/

/-- Writes 0 into the cells from the address in local x up to, and not including, the address in
local y. -/
def clearLoop (x y : ℕ) : Stmt :=
  .while (v x <' v y) (
    .store (v x) (k 0) ;;
    .set x (v x +' k 1))

/-- **The rule for clearLoop.**  The loop clears the n cells from a and changes no local but x. -/
theorem Ends.clearLoop (hs : Std lim) {x y a n T : ℕ} {loc μ : ℕ → ℤ} {Q : State → Prop}
    (hxy : y ≠ x) (hx : loc x = a) (hy : loc y = (a + n : ℕ)) (ha : a + n < lim.space)
    (done : Q ⟨Function.update loc x ((a + n : ℕ) : ℤ), wrote μ a (fun _ => 0) n⟩)
    (hT : n * 11 + 4 ≤ T := by light_time) : Ends lim P d (clearLoop x y) ⟨loc, μ⟩ T Q := by
  light_facts hs
  refine Ends.whileBlock (fun j σ => σ = ⟨Function.update loc x ((a + j : ℕ) : ℤ),
    wrote μ a (fun _ => 0) j⟩) n ?start ?round ?done hT
  case start => rw [wrote_zero, Nat.add_zero, ← hx, Function.update_eq_self]
  case round =>
    rintro j _ hj rfl
    have haddr : ((a : ℤ) + j).toNat = a + j := by omega
    refine ⟨by simp, by simp [hxy, hy]; omega, by light_side, ?_⟩
    rw [← wrote_succ]
    simp [haddr, add_assoc]
  case done =>
    rintro _ rfl
    exact ⟨by simp, by simp [hxy, hy], done⟩

/-- The cells that have been cleared. -/
private theorem seg_wrote_zero (μ : ℕ → ℤ) (a n : ℕ) :
    Seg (wrote μ a (fun _ => 0) n) a (List.replicate n 0) := fun i hi => by
  rw [wrote_done (by simpa using hi), List.getElem_replicate]

/-! ## The trie area -/

section

variable {μ μ₁ : ℕ → ℤ} {tr cap fp : ℕ} {T : List ℤ}

/-- The trie area after a new vertex has been cleared behind the part in use and the free pointer
has been moved. -/
theorem TrieMem.new (h : TrieMem μ tr cap fp T) (hcap : T.length + 11 ≤ cap) :
    TrieMem (Function.update (wrote μ (tr + T.length) (fun _ => 0) 11) fp ((T.length + 11 : ℕ) : ℤ))
        tr cap fp (trieNew T) ∧
      SameOutsideTrie μ
        (Function.update (wrote μ (tr + T.length) (fun _ => 0) 11) fp ((T.length + 11 : ℕ) : ℤ))
        tr cap fp := by
  have hfp := h.fp_out
  have hsame : SameOutside μ (wrote μ (tr + T.length) (fun _ => 0) 11) (tr + T.length) 11 :=
    sameOutside_wrote le_rfl
  refine ⟨⟨?_, ?_, ?_, hfp⟩, fun b ⟨hb, hbfp⟩ => ?_⟩
  · refine Seg.update_out (seg_append.2
      ⟨h.seg.keep, seg_wrote_zero _ _ _⟩) ?_ _
    rw [List.length_append, List.length_replicate]
    omega
  · rw [Function.update_self, length_trieNew]
  · rw [length_trieNew]
    exact hcap
  · rw [Function.update_of_ne hbfp]
    exact hsame b (by omega)

/-- Writing into a cell of the part of the trie area that is in use. -/
theorem TrieMem.set (h : TrieMem μ tr cap fp T) {q : ℕ} (hq : q < T.length) (x : ℤ) :
    TrieMem (Function.update μ (tr + q) x) tr cap fp (T.set q x) ∧
      SameOutsideTrie μ (Function.update μ (tr + q) x) tr cap fp := by
  have hfp := h.fp_out
  have hcap := h.le_cap
  refine ⟨⟨h.seg.update_in hq x, ?_, by simpa using hcap, hfp⟩,
    fun b hb => Function.update_of_ne (by omega) _ _⟩
  rw [Function.update_of_ne (by omega), h.free, List.length_set]

end

/-! ## A new root -/

namespace NewRoot

/-- The local variables of newRoot: the arguments (the base of the trie area and the address of the
free pointer), the address of the new vertex, and the two ends of its cells in the memory.  Local 0
also takes the result. -/
abbrev Area : ℕ := 0
@[inherit_doc Area] abbrev Result : ℕ := 0
@[inherit_doc Area] abbrev Free : ℕ := 1
@[inherit_doc Area] abbrev New : ℕ := 2
@[inherit_doc Area] abbrev From : ℕ := 3
@[inherit_doc Area] abbrev Upto : ℕ := 4

end NewRoot

open NewRoot in
/-- newRoot(area, free): take a new vertex from the end of the part in use, clear its cells, move
the free pointer, and return the address of the vertex. -/
def newRootBody : Stmt :=
  .set New (M (v Free)) ;;
  .set From (v Area +' v New) ;;
  .set Upto (v From +' k 11) ;;
  clearLoop From Upto ;;
  .store (v Free) (v New +' k 11) ;;
  .set Result (v New)

/-- **newRoot** appends a new vertex to the array, and returns its address. -/
theorem newRoot_spec (hP : P[Proc.newRoot]? = some newRootBody) (hs : Std lim) :
    NewRootSpec lim P := by
  intro tr cap fp T μ hT hcap htr hfp
  refine fun d _ => ⟨newRootBody, hP, ?_⟩
  have hfree := hT.free
  light_facts hs
  unfold tNewRoot
  -- new := mem[free]; from := area + new; upto := from + 11
  light_set T.length using hfree
  light_set (tr + T.length : ℕ)
  light_set (tr + T.length + 11 : ℕ)
  -- clear the cells of the new vertex
  refine Ends.next _ (Ends.clearLoop hs (a := tr + T.length) (n := 11) (by decide) rfl rfl
    (by omega) ?_ (hT := le_rfl))
  rw [update_frame_setLocal]
  -- mem[free] := new + 11
  light_store fp (T.length + 11 : ℕ)
  -- return new
  light_set T.length
  exact ⟨rfl, hT.new hcap⟩

/-! ## A new child -/

namespace Insertion

/-- The local variables of insert: the arguments (the base of the trie area, the root, which becomes
the current vertex, the address of the string, its length, the value, the address of the free
pointer), the level, the address of the cell with the pointer to the child, and, for a new vertex,
its address and the two ends of its cells in the memory. -/
abbrev Area : ℕ := 0
@[inherit_doc Area] abbrev Vertex : ℕ := 1
@[inherit_doc Area] abbrev Key : ℕ := 2
@[inherit_doc Area] abbrev Len : ℕ := 3
@[inherit_doc Area] abbrev Value : ℕ := 4
@[inherit_doc Area] abbrev Free : ℕ := 5
@[inherit_doc Area] abbrev Level : ℕ := 6
@[inherit_doc Area] abbrev Cell : ℕ := 7
@[inherit_doc Area] abbrev New : ℕ := 8
@[inherit_doc Area] abbrev From : ℕ := 9
@[inherit_doc Area] abbrev Upto : ℕ := 10

end Insertion

open Insertion

/-- A new vertex as the child in the current cell. -/
def allocStmt : Stmt :=
  .set New (M (v Free)) ;;
  .store (v Cell) (v New) ;;
  .set From (v Area +' v New) ;;
  .set Upto (v From +' k 11) ;;
  clearLoop From Upto ;;
  .store (v Free) (v New +' k 11)

/-- The time of allocStmt. -/
def tAlloc : ℕ := 144

/-- The new vertex becomes the child in the cell q.  Only the last three locals change. -/
private theorem alloc_spec (hs : Std lim) {tr cap fp q p key L i : ℕ} {val x₈ x₉ x₁₀ : ℤ}
    {T : List ℤ} {μ : ℕ → ℤ} (hT : TrieMem μ tr cap fp T) (hq : q < T.length)
    (hcap : T.length + 11 ≤ cap)
    (htr : tr + cap < lim.space) (hfp : fp < lim.space) :
    Ends lim P d allocStmt ⟨frame [tr, p, key, L, val, fp, i, (tr + q : ℕ), x₈, x₉, x₁₀], μ⟩
      tAlloc
      fun σ' => ∃ (y₈ y₉ y₁₀ : ℤ) (μ' : ℕ → ℤ),
        σ' = ⟨frame [tr, p, key, L, val, fp, i, (tr + q : ℕ), y₈, y₉, y₁₀], μ'⟩ ∧
          TrieMem μ' tr cap fp (trieNew (T.set q T.length)) ∧ SameOutsideTrie μ μ' tr cap fp := by
  have hfree := hT.free
  light_facts hs
  obtain ⟨hset, hsame⟩ := hT.set hq (T.length : ℤ)
  have hnew := hset.new (by rw [List.length_set]; exact hcap)
  rw [List.length_set] at hnew
  unfold tAlloc
  -- new := mem[free]
  light_set T.length using hfree
  -- mem[cell] := new
  light_store (tr + q) T.length
  -- from := area + new; upto := from + 11
  light_set (tr + T.length : ℕ)
  light_set (tr + T.length + 11 : ℕ)
  -- clear the cells of the new vertex
  refine Ends.next _ (Ends.clearLoop hs (a := tr + T.length) (n := 11) (by decide) rfl rfl
    (by omega) ?_ (hT := le_rfl))
  rw [update_frame_setLocal]
  -- mem[free] := new + 11
  light_store fp (T.length + 11 : ℕ)
  exact ⟨_, _, _, _, rfl, hnew.1, hsame.trans hnew.2⟩

/-! ## Insertion -/

/-- One round: find the cell with the pointer to the child, make a new child if there is none, and
go down to the child. -/
def insertRound : Stmt :=
  .set Cell (v Area +' v Vertex +' M (v Key +' v Level)) ;;
  .ite (M (v Cell) =' k 0) allocStmt .skip ;;
  .set Vertex (M (v Cell))

/-- insert(area, root, key, len, value, free): go down the string, making new children where there
are none, and write the value into the vertex that is reached. -/
def insertBody : Stmt :=
  Stmt.for Level (v Len) insertRound ;;
  .store (v Area +' v Vertex) (v Value)

namespace Insertion

/-- The pointer to a new child, read back from the array. -/
private theorem getD_trieNew_set {T : List ℤ} {q : ℕ} (hq : q < T.length) (x : ℤ) :
    (trieNew (T.set q x)).getD q 0 = x := by
  rw [trieNew, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hq),
    List.getElem?_set_self hq]
  rfl

/-- The array after the test for the child in the cell q: a new vertex has been appended if there
was no child. -/
def child (T : List ℤ) (q : ℕ) : List ℤ :=
  if T.getD q 0 = 0 then trieNew (T.set q T.length) else T

/-- After i levels the array is Ti and the current vertex p: what is left is the insertion of the
rest of the string from p. -/
structure Progress (T : List ℤ) (root : ℕ) (kl : List ℕ) (val : ℤ) (i : ℕ) (Ti : List ℤ) (p : ℕ) :
    Prop where
  ok : InsertOK Ti p (kl.drop i)
  eq : trieInsert T root kl val = trieInsert Ti p (kl.drop i) val
  /-- Each level has added at most one vertex. -/
  len : Ti.length ≤ T.length + 11 * i

section

variable {T Ti : List ℤ} {root i p : ℕ} {kl : List ℕ} {val : ℤ}

/-- The current vertex lies inside the array. -/
theorem Progress.inside (h : Progress T root kl val i Ti p) : p + 11 ≤ Ti.length := by
  have hok := h.ok
  generalize kl.drop i = rest at hok
  cases rest with
  | nil => exact hok.2
  | cons x rest => exact hok.2.1

/-- One level down: in the array with the child, the pointer to the child is positive, and the
insertion goes on from the child. -/
theorem Progress.step (h : Progress T root kl val i Ti p) (hi : i < kl.length)
    (hsym : kl[i] < 11) :
    0 < (child Ti (p + kl[i])).getD (p + kl[i]) 0 ∧
      Progress T root kl val (i + 1) (child Ti (p + kl[i]))
        ((child Ti (p + kl[i])).getD (p + kl[i]) 0).toNat := by
  have hin := h.inside
  have hlen := h.len
  have hok := h.ok
  have heq := h.eq
  rw [List.drop_eq_getElem_cons hi] at hok heq
  rw [trieInsert] at heq
  obtain ⟨hpos, -, hbranch⟩ := hok
  unfold child
  by_cases hz : Ti.getD (p + kl[i]) 0 = 0
  · -- there is no child: a new vertex at the end of the array
    rw [if_pos hz] at hbranch heq ⊢
    rw [getD_trieNew_set (by omega), Int.toNat_natCast]
    exact ⟨by omega, hbranch, heq, by rw [length_trieNew, List.length_set]; omega⟩
  · -- the child exists
    rw [if_neg hz] at hbranch heq ⊢
    exact ⟨hbranch.1, hbranch.2, heq, by omega⟩

end

/-- Before round i: the area holds an array Ti, the current vertex is p, and what is left is as
`Progress` says; outside the trie area nothing has changed. -/
def Inv (x : InsertArgs) (μ : ℕ → ℤ) (i : ℕ) (σ : State) : Prop :=
  ∃ (Ti : List ℤ) (p : ℕ) (x₇ x₈ x₉ x₁₀ : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame [x.tr, p, x.key, x.kl.length, x.val, x.fp, i, x₇, x₈, x₉, x₁₀], μ'⟩ ∧
      Progress x.T x.root x.kl x.val i Ti p ∧ TrieMem μ' x.tr x.cap x.fp Ti ∧
        SameOutsideTrie μ μ' x.tr x.cap x.fp

section

variable {x : InsertArgs} {i p q : ℕ} {x₇ x₈ x₉ x₁₀ : ℤ} {Ti : List ℤ} {μ μ' : ℕ → ℤ}

/-- The time of a round: the cell, the test, a new vertex, and the step down. -/
def tRound : ℕ := tAlloc + 17

/-- The end of a round, once the area holds the array with the child: vertex := mem[cell].  The
conclusion has the form that the rule for counting loops asks for: the loop itself then raises the
level. -/
private theorem down_spec (C : InsertPre lim μ x) {t : ℕ} (ht : 3 ≤ t)
    (hq : q < Ti.length) (hchild : 0 < (child Ti q).getD q 0)
    (hnext : Progress x.T x.root x.kl x.val (i + 1) (child Ti q) ((child Ti q).getD q 0).toNat)
    (hmem : TrieMem μ' x.tr x.cap x.fp (child Ti q))
    (hsame : SameOutsideTrie μ μ' x.tr x.cap x.fp) :
    Ends lim P d (.set Vertex (M (v Cell)))
      ⟨frame [x.tr, p, x.key, x.kl.length, x.val, x.fp, i, (x.tr + q : ℕ), x₈, x₉, x₁₀], μ'⟩ t
      fun σ' => σ'.loc Level = i ∧ Inv x μ (i + 1)
        { σ' with loc := Function.update σ'.loc Level ((i : ℤ) + 1) } := by
  light_facts C hmem
  have hq' : q < (child Ti q).length := by
    unfold child
    split_ifs
    · rw [length_trieNew, List.length_set]
      omega
    · exact hq
  have hread := hmem.seg.getD hq' 0
  generalize (child Ti q).getD q 0 = c at hchild hnext hread
  light_set (c.toNat : ℕ) using hread
  exact ⟨rfl, _, _, _, _, _, _, _, by rw [update_frame_setLocal]; rfl, hnext, hmem, hsame⟩

/-- One round goes down one level, with a new child if there was none. -/
private theorem round_spec (hs : Std lim) (C : InsertPre lim μ x) (hi : i < x.kl.length)
    (hprog : Progress x.T x.root x.kl x.val i Ti p) (hmem : TrieMem μ' x.tr x.cap x.fp Ti)
    (hsame : SameOutsideTrie μ μ' x.tr x.cap x.fp) :
    Ends lim P d insertRound
      ⟨frame [x.tr, p, x.key, x.kl.length, x.val, x.fp, i, x₇, x₈, x₉, x₁₀], μ'⟩ tRound
      fun σ' => σ'.loc Level = i ∧ Inv x μ (i + 1)
        { σ' with loc := Function.update σ'.loc Level ((i : ℤ) + 1) } := by
  have hroom := C.room
  have harea := C.area_in
  have hin := hprog.inside
  light_facts C hmem hprog hs
  have hsym : x.kl[i] < 11 := C.digits _ (List.getElem_mem hi)
  obtain ⟨hchild, hnext⟩ := hprog.step hi hsym
  have hcell : μ' (x.key + i) = (x.kl[i] : ℕ) :=
    (hsame _ ⟨by omega, by omega⟩).trans (C.seg.getElem hi)
  have hq : p + x.kl[i] < Ti.length := by omega
  unfold tRound
  -- cell := area + vertex + mem[key + level]
  light_set (x.tr + (p + x.kl[i]) : ℕ) using hcell
  generalize p + x.kl[i] = q at hchild hnext hq ⊢
  have hptr : μ' (x.tr + q) = Ti.getD q 0 := hmem.seg.getD hq 0
  -- if mem[cell] = 0
  refine Ends.iteThen (fun hz => ?_) (fun hz => ?_) (by light_side)
  · -- there is no child: a new vertex
    have hz' : Ti.getD q 0 = 0 := by
      rw [← hptr]
      simpa using hz
    refine Ends.next _ ((alloc_spec hs hmem hq (by omega) harea C.free_in).mono le_rfl ?_)
    rintro _ ⟨y₈, y₉, y₁₀, μ₂, rfl, hmem₂, hsame₂⟩
    exact down_spec C (by light_time) hq hchild hnext (by rw [child, if_pos hz']; exact hmem₂)
      (hsame.trans hsame₂)
  · -- the child exists
    have hz' : Ti.getD q 0 ≠ 0 := by
      rw [← hptr]
      simpa using hz
    refine Ends.next 0 (Ends.skip ?_)
    exact down_spec C (by light_time) hq hchild hnext (by rw [child, if_neg hz']; exact hmem)
      hsame

end

end Insertion

/-- **insert** stores the value for the string: the area then holds `Spec.trieInsert`. -/
theorem insert_spec (hP : P[Proc.insert]? = some insertBody) (hs : Std lim) :
    InsertSpec lim P := by
  intro x μ pre d _
  refine .of_body hP ?_
  rw [InsertArgs.vals, ← pre.len]
  light_facts hs pre
  unfold tInsert
  -- for level < len
  refine Ends.next _ (Ends.for (Inv x μ) x.kl.length tRound ?start ?round
    ?done ?bound (hT := le_rfl)) (by simp [tRound, tAlloc]; omega)
  case start =>
    exact ⟨x.T, x.root, 0, 0, 0, 0, μ, by rw [update_frame_setLocal, ← frame_append_zeros _ 4]; rfl,
      ⟨pre.walk, rfl, by omega⟩, pre.trie, .refl⟩
  case bound =>
    rintro i _ - - ⟨Ti, p, x₇, x₈, x₉, x₁₀, μ', rfl, -⟩
    simp
  case round =>
    rintro i _ hi - ⟨Ti, p, x₇, x₈, x₉, x₁₀, μ', rfl, hprog, hmem, hsame⟩
    exact round_spec hs pre hi hprog hmem hsame
  case done =>
    rintro _ - ⟨Ti, p, x₇, x₈, x₉, x₁₀, μ', rfl, hprog, hmem, hsame⟩
    have hin := hprog.inside
    have hle := hmem.le_cap
    obtain ⟨hset, hsame'⟩ := hmem.set (q := p) (by omega) x.val
    have heq := hprog.eq
    rw [List.drop_length, trieInsert] at heq
    simp only [tRound, tAlloc]
    -- mem[area + vertex] := value
    light_store (x.tr + p) x.val
    exact ⟨heq ▸ hset, hsame.trans hsame'⟩

end Light.Sec4

end
end

section

/-!
# The next string of the enumeration

nineNext(a, n, lo, hi) replaces the string of n digits at a by the next string with between lo and
hi nines (`Spec.nineNext`), and returns 1; if the string is the last one, it leaves it and
returns 0.  This is the step of all three enumerations of Section 4 (proof of Lemma 29: "Generating
the boxes with e stars […] also takes O(L) operations per box"; proof of Theorem 30: "Enumerating
them also takes O(L) operations per number").

There are two passes, as in `Spec.nineNext_eq_scan`.
1. The first pass finds the last position that can be raised and the number of nines before it.  One
   round is `Spec.nineScanStep` (`scanRound_runs`), so after i rounds the locals hold
   `Spec.nineScan hi l i` (`ScanInv`).
2. The second pass computes how many nines are needed behind that position (`needStmt_runs`), raises
   the digit and writes the least admissible filling behind it (`fillTail_spec`).  What stands in
   the memory then is `Spec.raiseAt` (`segN_raiseAt`).
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {d : ℕ}

namespace Nine

/-- The further local variables of nineNext: the largest number of nines, the state of the scan
(whether a position that can be raised has been found, the last such position, the number of nines
before it, the number of nines seen so far), and a digit. -/
abbrev MaxNines : ℕ := 3
@[inherit_doc MaxNines] abbrev Found : ℕ := 5
@[inherit_doc MaxNines] abbrev Best : ℕ := 6
@[inherit_doc MaxNines] abbrev Before : ℕ := 7
@[inherit_doc MaxNines] abbrev Nines : ℕ := 8
@[inherit_doc MaxNines] abbrev Digit : ℕ := 9

end Nine

open Nine

/-! ## The first pass -/

/-- Remember the current position and the number of nines before it. -/
def markStmt : Stmt := .set Found (k 1) ;; .set Best (v Pos) ;; .set Before (v Nines)

/-- If the digit can be raised, remember its position. -/
def raiseTest : Stmt :=
  .ite (v Digit <' k 8) markStmt
    (.ite (v Digit =' k 8) (.ite (v Nines <' v MaxNines) markStmt .skip) .skip)

/-- One round of the scan: read the digit at the current position, remember the position if the
digit can be raised, count the digit if it is a nine, and go on. -/
def scanRound : Stmt :=
  .set Digit (M (v Str +' v Pos)) ;;
  raiseTest ;;
  .ite (v Digit =' k 9) (.set Nines (v Nines +' k 1)) .skip ;;
  .set Pos (v Pos +' k 1)

private theorem scanRound_cost : scanRound.blockCost = 35 := rfl

/-- The locals during the scan: the arguments, the position i, the state s of the scan, and the
digit read last. -/
def scanFrame (a n lo hi i : ℕ) (s : NineScan) (dg : ℕ) : ℕ → ℤ :=
  frame [a, n, lo, hi, i, s.found, s.pos, s.before, s.nines, dg]

/-- One round of the scan is `Spec.nineScanStep`. -/
private theorem scanRound_runs (hs : Std lim) {μ : ℕ → ℤ} {a n lo hi i dg dg' : ℕ} {s : NineScan}
    (ha : a + n < lim.space) (hi' : i < n) (hcell : μ (a + i) = dg) (hnines : s.nines ≤ i) :
    scanRound.Runs lim ⟨scanFrame a n lo hi i s dg', μ⟩
      (· = ⟨scanFrame a n lo hi (i + 1) (nineScanStep hi i dg s) dg, μ⟩) := by
  light_facts hs
  have hcast8 : ((dg : ℤ) = 8) = (dg = 8) := by norm_cast
  have hcast9 : ((dg : ℤ) = 9) = (dg = 9) := by norm_cast
  simp only [scanRound, raiseTest, markStmt, scanFrame, nineScanStep, canRaise]
  -- The tests of the program tell five cases apart: the digit is below 8; it is 8, and one more
  -- nine is allowed or not; it is 9; it is above 9.  In each case the block is run: the first goal
  -- says that every address is in range and every value fits in a word, the second that the last
  -- state is the one stated.
  have hcases : (dg < 8 ∧ dg ≠ 8 ∧ dg ≠ 9) ∨ (dg = 8 ∧ s.nines < hi) ∨ (dg = 8 ∧ ¬ s.nines < hi) ∨
      dg = 9 ∨ (¬ dg < 8 ∧ dg ≠ 8 ∧ dg ≠ 9) := by omega
  rcases hcases with ⟨h₁, h₂, h₃⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | rfl | ⟨h₁, h₂, h₃⟩ <;> constructor <;>
    simp [Limits.Addr, abs_le, update_frame_setLocal, *] <;>
    omega

/-- Before round i the locals hold the state of the scan after i cells.  The memory is not
changed. -/
def ScanInv (a lo hi : ℕ) (l : List ℕ) (μ : ℕ → ℤ) (i : ℕ) (σ : State) : Prop :=
  ∃ dg : ℕ, σ = ⟨scanFrame a l.length lo hi i (nineScan hi l i) dg, μ⟩

/-! ## The second pass -/

/-- The digit at the position found, and the number of nines that have to be written behind it:
lo - before, less one if the digit becomes a nine, and not below 0. -/
def needStmt : Stmt :=
  .set Digit (M (v Str +' v Best)) ;;
  .set Need (v MinNines -' v Before) ;;
  .ite (v Digit =' k 8) (.set Need (v Need -' k 1)) .skip ;;
  .ite (v Need <' k 0) (.set Need (k 0)) .skip

private theorem needStmt_cost : needStmt.blockCost = 23 := rfl

/-- needStmt computes the subtraction of natural numbers in `Spec.raiseAt`. -/
private theorem needStmt_runs (hs : Std lim) {μ : ℕ → ℤ} {a n lo hi i dg dg' : ℕ} {s : NineScan}
    (ha : a + n < lim.space) (hp : s.pos < n) (hcell : μ (a + s.pos) = dg) (hlo : lo ≤ n)
    (hbefore : s.before ≤ n) :
    needStmt.Runs lim ⟨scanFrame a n lo hi i s dg', μ⟩
      (· = ⟨frame [a, n, lo, hi, i, s.found, s.pos, s.before, s.nines, dg,
        ((lo - s.before - (if dg = 8 then 1 else 0) : ℕ) : ℤ)], μ⟩) := by
  light_facts hs
  have hcast8 : ((dg : ℤ) = 8) = (dg = 8) := by norm_cast
  have hzero₁ : (lo : ℤ) - s.before - 1 < 0 → lo - s.before - 1 = 0 := by omega
  have hcast₁ : ¬ (lo : ℤ) - s.before - 1 < 0 →
      ((lo - s.before - 1 : ℕ) : ℤ) = (lo : ℤ) - s.before - 1 := by omega
  have hzero₀ : (lo : ℤ) - s.before < 0 → lo - s.before = 0 := by omega
  have hcast₀ : ¬ (lo : ℤ) - s.before < 0 → ((lo - s.before : ℕ) : ℤ) = (lo : ℤ) - s.before := by
    omega
  simp only [needStmt, scanFrame]
  -- The tests of the program tell four cases apart: whether the digit is an 8, and whether the
  -- difference that is then formed is negative.  In each case the block is run (first goal:
  -- everything is in range; second goal: the last state is the one stated).
  have hcases : (dg = 8 ∧ (lo : ℤ) - s.before - 1 < 0) ∨ (dg = 8 ∧ ¬ (lo : ℤ) - s.before - 1 < 0) ∨
      (dg ≠ 8 ∧ (lo : ℤ) - s.before < 0) ∨ (dg ≠ 8 ∧ ¬ (lo : ℤ) - s.before < 0) := by omega
  rcases hcases with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨h₁, h⟩ | ⟨h₁, h⟩ <;> constructor <;>
    simp [Limits.Addr, abs_le, update_frame_setLocal, *] <;>
    omega

/-- The string with the digits before p kept, the digit at p raised and the least filling behind it
is `Spec.raiseAt`. -/
private theorem segN_raiseAt {μ μ' : ℕ → ℤ} {a lo p c : ℕ} {l : List ℕ} (hseg : SegN μ a l)
    (hp : p < l.length) (hkeep : ∀ b < a + p, μ' b = μ b)
    (hdigit : μ' (a + p) = (l.getD p 0 + 1 : ℕ))
    (htail : SegN μ' (a + (p + 1))
      (nineFirst (l.length - (p + 1)) (lo - c - if l.getD p 0 = 8 then 1 else 0))) :
    SegN μ' a (raiseAt lo p c l) := by
  have hlen : a + (List.map (fun x : ℕ => (x : ℤ)) (l.take p)).length = a + p := by
    rw [List.length_map, List.length_take, min_eq_left hp.le]
  rw [raiseAt, SegN, List.map_append, seg_append, List.map_cons, seg_cons, hlen, Nat.sub_sub,
    List.map_take]
  exact ⟨(hseg.take p).congr fun i hi => hkeep _ (by simp at hi; omega), hdigit, htail⟩

/-- The second pass: raise the digit at the position found, and write the least admissible filling
behind it. -/
def raiseStmt : Stmt :=
  needStmt ;;
  .store (v Str +' v Best) (v Digit +' k 1) ;;
  .set Pos (v Best +' k 1) ;;
  fillTail ;;
  .set Result (k 1)

/-- The second pass writes `Spec.raiseAt` for the position that the scan has found, and
returns 1. -/
private theorem raiseStmt_spec (hs : Std lim) {μ : ℕ → ℤ} {a lo hi dg' : ℕ} {l : List ℕ}
    (hseg : SegN μ a l) (ha : a + l.length < lim.space) (hlo : lo ≤ l.count 9)
    (hfound : (nineScan hi l l.length).found = 1) :
    Ends lim P d raiseStmt ⟨scanFrame a l.length lo hi l.length (nineScan hi l l.length) dg', μ⟩
      (15 * l.length + 46) fun σ' =>
        SegN σ'.mem a
          (raiseAt lo (nineScan hi l l.length).pos (nineScan hi l l.length).before l) ∧
        σ'.loc 0 = 1 ∧ SameOutside μ σ'.mem a l.length := by
  light_facts hs
  have hinv := nineScan_inv hi l le_rfl
  generalize nineScan hi l l.length = s at hinv hfound ⊢
  have hp := hinv.pos_lt hfound
  have hdigit_le := le_of_canRaise (hinv.canRaise hfound)
  have hfits := raise_fits hp hdigit_le hlo
  rw [← hinv.before hfound] at hfits
  have hbefore : s.before ≤ l.length := by
    rw [hinv.before hfound]
    exact List.count_le_length.trans (List.length_take_le' _ _)
  have hlon : lo ≤ l.length := hlo.trans List.count_le_length
  have hcost := needStmt_cost
  obtain ⟨dg, hdg⟩ : ∃ dg, l.getD s.pos 0 = dg := ⟨_, rfl⟩
  obtain ⟨need, hneed⟩ : ∃ need, lo - s.before - (if dg = 8 then 1 else 0) = need := ⟨_, rfl⟩
  have hneed_le : need ≤ lo - s.before := hneed ▸ Nat.sub_le _ _
  rw [hdg] at hdigit_le
  -- digit := mem[str + best]; need := max (lo - before - [digit = 8]) 0
  refine Ends.next _ (Ends.block
    ((needStmt_runs hs ha hp (hdg ▸ hseg.read hp) hlon hbefore).mono ?_) le_rfl)
  rintro _ rfl
  rw [hneed]
  -- mem[str + best] := digit + 1
  light_store (a + s.pos) (dg + 1 : ℕ)
  -- pos := best + 1
  light_set (s.pos + 1 : ℕ)
  -- fillTail
  light_piece (fillTail_spec hs (i₀ := s.pos + 1) (need := need) ha (by omega) _ rfl rfl rfl
    rfl) with ⟨_, μ'⟩ ⟨rfl, htail, hsame⟩
  -- return 1
  refine Ends.setLast ⟨segN_raiseAt hseg hp (fun b hb => ?_) ?_ (by rw [hdg, hneed]; exact htail),
    by simp, ?_⟩
  · rw [hsame b (Or.inl (by omega)), Function.update_of_ne (by omega)]
  · rw [hsame _ (Or.inl (by omega)), Function.update_self, hdg]
  · exact (SameOutside.refl.update ⟨by omega, by omega⟩ _).trans (hsame.mono (by omega) (by omega))

/-! ## The routine -/

/-- nineNext(str, len, minNines, maxNines): scan the string; if a position can be raised, write the
next string and return 1, and return 0 if not.  The locals of the scan start at 0. -/
def nineNextBody : Stmt :=
  .set Pos (k 0) ;;
  .while (v Pos <' v Len) scanRound ;;
  .ite (v Found =' k 1) raiseStmt (.set Result (k 0))

/-- **nineNext** replaces the string by the next one and returns 1, or leaves the last string and
returns 0. -/
theorem nineNext_spec (hP : P[Proc.nineNext]? = some nineNextBody) (hs : Std lim) :
    NineNextSpec lim P := by
  rintro a _ lo hi l μ hseg hmem ha
  obtain ⟨rfl, -, hlo, -⟩ := (mem_nineStrs l).1 hmem
  refine fun d _ => ⟨nineNextBody, hP, ?_⟩
  light_facts hs
  unfold tNineNext
  -- pos := 0
  light_set (0 : ℕ)
  -- while pos < len
  refine Ends.next _ (Ends.whileBlock (ScanInv a lo hi l μ) l.length ?start ?round ?done
    (hT := le_rfl)) (by simp [scanRound_cost]; omega)
  case start => exact ⟨0, congrArg (State.mk · μ) (frame_append_zeros _ 5).symm⟩
  case round =>
    rintro i _ hi' ⟨dg', rfl⟩
    have hnines : (nineScan hi l i).nines ≤ i := by
      rw [(nineScan_inv hi l hi'.le).nines]
      exact List.count_le_length.trans (List.length_take_le _ _)
    exact ⟨by simp, by simp [scanFrame]; omega,
      (scanRound_runs hs ha hi' (hseg.read hi') hnines).mono fun σ' hσ' =>
        ⟨l.getD i 0, by rw [hσ', nineScan_succ hi l hi']⟩⟩
  case done =>
    rintro _ ⟨dg', rfl⟩
    refine ⟨by simp, by simp [scanFrame], ?_⟩
    simp only [scanRound_cost]
    rw [nineNext_eq_scan]
    -- if found = 1
    refine Ends.iteLast (fun hfound => ?_) (fun hfound => ?_) (by simp; omega)
    · have hfound' : (nineScan hi l l.length).found = 1 := by
        simpa [scanFrame] using hfound
      simp only [if_pos hfound', Option.getD_some, Option.isSome_some, if_true]
      exact (raiseStmt_spec hs hseg ha hlo hfound').mono (by light_time) fun _ h => h
    · have hfound' : ¬ (nineScan hi l l.length).found = 1 := by
        simpa [scanFrame] using hfound
      simp only [if_neg hfound', Option.getD_none, Option.isSome_none]
      -- return 0
      exact Ends.setLast ⟨hseg, by simp, SameOutside.refl⟩

end Light.Sec4

end
end

section

/-!
# The digits of the output string of a position

Proof of Theorem 30, "Query": "Given (I, J), we find its tile from the bands of row I and column J,
the subset Q of its block product, and its output string w (whose variables at the levels outside Q
we read off the row and column of (I, J) within the block product), all in O(L) operations". The
routine walks the mask of the subset: it writes the digit 9 at a level of the subset (levelInner),
and otherwise 3 x + y for the next base-3 digits x and y of the offsets of I and J (levelOuter). The
invariant OutDigits.Inv says what has been written before level l; each of the two branches takes it
from l to l + 1 (OutDigits.inner, OutDigits.outer).
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

/-! ## The program -/

namespace OutDigits

/-- The local variables of outDigits: the arguments gI, gJ, dI, dJ, aMASK, K0, L, wd, then the
address of the mask of the subset, the level, and the number of levels outside the subset so far. -/
abbrev BlockI : ℕ := 0
@[inherit_doc BlockI] abbrev BlockJ : ℕ := 1
@[inherit_doc BlockI] abbrev DigitsI : ℕ := 2
@[inherit_doc BlockI] abbrev DigitsJ : ℕ := 3
@[inherit_doc BlockI] abbrev Masks : ℕ := 4
@[inherit_doc BlockI] abbrev Blocks : ℕ := 5
@[inherit_doc BlockI] abbrev Levels : ℕ := 6
@[inherit_doc BlockI] abbrev Dest : ℕ := 7
@[inherit_doc BlockI] abbrev Mask : ℕ := 8
@[inherit_doc BlockI] abbrev Level : ℕ := 9
@[inherit_doc BlockI] abbrev Outer : ℕ := 10

end OutDigits

open OutDigits in
/-- A level of the subset: wd[level] := 9; level := level + 1. -/
def levelInner : Stmt :=
  .store (v Dest +' v Level) (k 9) ;;
  .set Level (v Level +' k 1)

open OutDigits in
/-- A level outside the subset: wd[level] := 3 dI[outer] + dJ[outer]; outer := outer + 1;
level := level + 1. -/
def levelOuter : Stmt :=
  .store (v Dest +' v Level) (k 3 *' M (v DigitsI +' v Outer) +' M (v DigitsJ +' v Outer)) ;;
  .set Outer (v Outer +' k 1) ;;
  .set Level (v Level +' k 1)

open OutDigits in
/-- The walk along the mask: while level < L, treat the level according to mask[level]. -/
def outDigitsWalk : Stmt :=
  .while (v Level <' v Levels) (.ite (M (v Mask +' v Level) =' k 1) levelInner levelOuter)

open OutDigits in
/-- outDigits(gI, gJ, dI, dJ, aMASK, K0, L, wd) writes the L digits of the output string at wd. -/
def outDigitsBody : Stmt :=
  .set Mask (v Masks +' (v BlockI *' v Blocks +' v BlockJ) *' v Levels) ;;
  .set Level (k 0) ;;
  .set Outer (k 0) ;;
  outDigitsWalk

namespace OutDigits

/-! ## The pure side: the digit at one level -/

variable {lim : Limits} {μ : ℕ → ℤ} {x : OutDigitsArgs} {l : ℕ} {σ : State}

/-- The mask has one entry for each level. -/
theorem length_mask : x.mask.length = x.L := length_unrank ..

/-- The output string has one digit for each level. -/
theorem length_digits : x.digits.length = x.L := length_outDigits.trans length_mask

/-- The digit at a level of the subset. -/
theorem getD_digits_inner (C : OutDigitsPre lim μ x) (hl : l < x.L)
    (hb : x.mask.getD l false = true) : x.digits.getD l 0 = 9 :=
  getD_outDigits_of_true (count_unrank C.index_lt) (length_mask.symm ▸ hl) hb

/-- The digit at a level outside the subset, and the room behind the pointer. -/
theorem getD_digits_outer (C : OutDigitsPre lim μ x) (hl : l < x.L)
    (hb : x.mask.getD l false = false) :
    (x.mask.take l).count false < x.L - x.m ∧
      x.digits.getD l 0 = 3 * x.rI.getD ((x.mask.take l).count false) 0
        + x.rJ.getD ((x.mask.take l).count false) 0 := by
  have hl' : l < x.mask.length := length_mask.symm ▸ hl
  have hcount : x.mask.count false = x.L - x.m := count_false_unrank C.index_lt
  exact ⟨hcount ▸ List.count_take_lt hl' false hb,
    getD_outDigits_of_false (C.lenI.trans hcount.symm) (C.lenJ.trans hcount.symm) hl' hb⟩

/-- The mask of the subset lies inside the table of the K0² masks. -/
theorem base_add_le (C : OutDigitsPre lim μ x) : x.base + x.L < lim.space := by
  have := Nat.mul_add_le_mul (Nat.mul_add_lt_mul C.gI_lt C.gJ_lt) (le_refl x.L)
  have := C.spaceMasks
  unfold OutDigitsArgs.base
  omega

/-! ## The invariant and the two branches -/

/-- The state before level l: the first l digits have been written, and no cell outside wd has
changed. -/
def Inv (μ : ℕ → ℤ) (x : OutDigitsArgs) (l : ℕ) (σ : State) : Prop :=
  ∃ μ' : ℕ → ℤ,
    σ = ⟨frame [x.gI, x.gJ, x.dI, x.dJ, x.aMASK, x.k0, x.L, x.wd, x.base, l,
      ((x.mask.take l).count false : ℕ)], μ'⟩ ∧
    SegN μ' x.wd (x.digits.take l) ∧ SameOutside μ μ' x.wd x.L

/-- The cell of the mask that the test of level l reads. -/
theorem read_mask (C : OutDigitsPre lim μ x) {μ' : ℕ → ℤ} (same : SameOutside μ μ' x.wd x.L)
    (hl : l < x.L) : μ' (x.base + l) = if x.mask.getD l false then 1 else 0 := by
  have hlen := length_mask (x := x)
  have hap := C.apartMask
  rw [same (x.base + l) (by omega), C.segMask.read (by simp [hlen, hl]),
    List.getD_eq_getElem _ _ (by simp [hlen, hl]), List.getElem_map,
    List.getD_eq_getElem _ _ (by omega)]
  split_ifs <;> rfl

/-- wd[level] := 9; level := level + 1. -/
theorem inner (C : OutDigitsPre lim μ x) (h : Inv μ x l σ) (hl : l < x.L)
    (hb : x.mask.getD l false = true) : levelInner.Runs lim σ (Inv μ x (l + 1)) := by
  obtain ⟨μ', rfl, seg, same⟩ := h
  light_facts C C.std
  have hnext := seg.take_succ (length_digits.symm ▸ hl)
  have hcount : (x.mask.take (l + 1)).count false = (x.mask.take l).count false := by
    rw [List.count_take_succ_getD x.mask false (length_mask.symm ▸ hl) false, hb]
    rfl
  rw [getD_digits_inner C hl hb] at hnext
  refine ⟨by light_side [levelInner], _, ?_, hnext,
    same.update ⟨by omega, by omega⟩ _⟩
  simp [levelInner, update_frame_setLocal, hcount]

/-- wd[level] := 3 dI[outer] + dJ[outer]; outer := outer + 1; level := level + 1. -/
theorem outer (C : OutDigitsPre lim μ x) (h : Inv μ x l σ) (hl : l < x.L)
    (hb : x.mask.getD l false = false) : levelOuter.Runs lim σ (Inv μ x (l + 1)) := by
  obtain ⟨μ', rfl, seg, same⟩ := h
  light_facts C C.std
  obtain ⟨hlt, hdigit⟩ := getD_digits_outer C hl hb
  -- the two digits that the level reads
  have hreadI : μ' (x.dI + (x.mask.take l).count false)
      = ((x.rI.getD ((x.mask.take l).count false) 0 : ℕ) : ℤ) := by
    have hap := C.apartI
    rw [same _ (by omega)]
    exact C.segI.read (by have := C.lenI; omega)
  have hreadJ : μ' (x.dJ + (x.mask.take l).count false)
      = ((x.rJ.getD ((x.mask.take l).count false) 0 : ℕ) : ℤ) := by
    have hap := C.apartJ
    rw [same _ (by omega)]
    exact C.segJ.read (by have := C.lenJ; omega)
  have hI3 : x.rI.getD ((x.mask.take l).count false) 0 < 3 :=
    List.getD_of_forall_mem (by norm_num) C.ltI _
  have hJ3 : x.rJ.getD ((x.mask.take l).count false) 0 < 3 :=
    List.getD_of_forall_mem (by norm_num) C.ltJ _
  have hnext := seg.take_succ (length_digits.symm ▸ hl)
  have hcount : (x.mask.take (l + 1)).count false = (x.mask.take l).count false + 1 := by
    rw [List.count_take_succ_getD x.mask false (length_mask.symm ▸ hl) false, if_pos hb]
  rw [hdigit] at hnext
  generalize x.rI.getD ((x.mask.take l).count false) 0 = a at hreadI hI3 hnext
  generalize x.rJ.getD ((x.mask.take l).count false) 0 = b at hreadJ hJ3 hnext
  refine ⟨by light_side [levelOuter, hreadI, hreadJ], _, ?_, hnext,
    same.update ⟨by omega, by omega⟩ _⟩
  simp [levelOuter, update_frame_setLocal, hcount, hreadI, hreadJ]

/-- The walk along the mask writes the digits of the output string. -/
theorem walk {P : Program} {d : ℕ} (C : OutDigitsPre lim μ x) :
    Ends lim P d outDigitsWalk
      ⟨frame [x.gI, x.gJ, x.dI, x.dJ, x.aMASK, x.k0, x.L, x.wd, x.base, (0 : ℕ), (0 : ℕ)], μ⟩
      (40 * x.L + 4) fun σ' => SegN σ'.mem x.wd x.digits ∧ SameOutside μ σ'.mem x.wd x.L := by
  light_facts C.std
  have hspace := base_add_le C
  refine Ends.whileBlock (Inv μ x) x.L ?start ?round ?done
    (by simp [levelInner, levelOuter]; omega)
  case start => exact ⟨μ, rfl, by simp [SegN, Seg], .refl⟩
  case round =>
    rintro l σ hl hI
    have hinner := inner C hI hl
    have houter := outer C hI hl
    obtain ⟨μ', rfl, -, same⟩ := hI
    have hread := read_mask C same hl
    refine ⟨by simp, by simpa using hl, ?_⟩
    -- if mask[level] = 1
    by_cases hb : x.mask.getD l false = true
    · rw [if_pos hb] at hread
      exact .ite_pos (hinner hb) (by simp [hread]) (by light_side)
    · rw [if_neg hb] at hread
      exact .ite_neg (houter (by simpa using hb)) (by simp [hread])
        (by light_side)
  case done =>
    rintro _ ⟨μ', rfl, seg, same⟩
    rw [List.take_of_length_le length_digits.le] at seg
    exact ⟨by simp, by simp, seg, same⟩

/-- The numbers on the way to the address of the mask fit in a word. -/
theorem index_le (C : OutDigitsPre lim μ x) : x.gI * x.k0 + x.gJ ≤ lim.space := by
  have hidx := C.index_lt
  have hbase := base_add_le C
  unfold OutDigitsArgs.base at hbase
  rcases Nat.eq_zero_or_pos x.L with h0 | hL
  · have hm : x.m = 0 := by have := C.m_le; omega
    rw [h0, hm, Nat.choose_self] at hidx
    omega
  · exact (Nat.le_mul_of_pos_right _ hL).trans (by omega)

end OutDigits

open OutDigits in
/-- **outDigits** meets its specification. -/
theorem outDigits_spec {lim : Limits} {P : Program}
    (hP : P[Proc.outDigits]? = some outDigitsBody) : OutDigitsSpec lim P := by
  intro x μ C
  refine fun d _ => ⟨outDigitsBody, hP, ?_⟩
  have hw := C.std.space_le
  have hidx := index_le C
  have hbase := base_add_le C
  have hprod : ((x.gI * x.k0 : ℕ) : ℤ) ≤ lim.space := by
    exact_mod_cast (by omega : x.gI * x.k0 ≤ lim.space)
  have haddr : ((x.base : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (by omega : x.base ≤ lim.space)
  have hprod0 : (0 : ℤ) ≤ (x.gI : ℤ) * x.k0 := by positivity
  have hoff0 : (0 : ℤ) ≤ ((x.gI : ℤ) * x.k0 + x.gJ) * x.L := by positivity
  unfold OutDigitsArgs.base at haddr
  push_cast at hprod haddr
  unfold tOutDigits
  -- mask := aMASK + (gI K0 + gJ) L
  light_set x.base using OutDigitsArgs.base
  -- level := 0; outer := 0; the walk
  light_set (0 : ℕ)
  light_set (0 : ℕ)
  exact (walk C).mono (by simp; omega) fun _ h => h

end Light.Sec4

end
end

section

/-!
# A query, from the block that holds the data structure (proof of Theorem 30, "Query")

"Given (I, J), we find its tile from the bands of row I and column J, the subset Q of its block
product, and its output string w […], all in O(L) operations". Below, the output string is called η.
queryAt(I, J, b0) has four parts. It reads the sizes, the addresses of the tables and the bands of I
and J from the block at b0 (queryAtReads), computes the addresses of the areas of Section 4
(queryAtAreas), lets outDigits write the digits of η (queryAtOut), reads the root of the trie of the
tile from the table of roots, and lets queryCore compute the sum of Lemma 28 from the two encodings
and this trie (queryAtCore). queryCore is handed the encodings as the memory holds them; at the
leaves that it reads they are the true ones (`coreArgs_agree`). There is one lemma for each part;
for each of the two calls a record holds the arguments (outArgs, coreArgs) and a lemma says that the
block holds what the routine assumes (outArgs_pre, coreArgs_pre). queryAt_spec puts the four parts
together.
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Sec4

open ThreeSumApsp.Spec

/-! ## The program -/

namespace QueryAt

/-- The local variables of queryAt: the arguments I, J, b0; the sizes L, m, t, L - m, K₀, nB, 10^L;
the addresses of the tables BAND, BLOCK, DIG3 and of the area WD; the bands of I and J; the
addresses of the areas BOX, SS, ROOTS, TR; and a local for the result of outDigits, which is not
used. -/
abbrev Row : ℕ := 0
@[inherit_doc Row] abbrev Col : ℕ := 1
@[inherit_doc Row] abbrev Base : ℕ := 2
@[inherit_doc Row] abbrev Levels : ℕ := 3
@[inherit_doc Row] abbrev Inner : ℕ := 4
@[inherit_doc Row] abbrev Switch : ℕ := 5
@[inherit_doc Row] abbrev Outer : ℕ := 6
@[inherit_doc Row] abbrev Blocks : ℕ := 7
@[inherit_doc Row] abbrev Bands : ℕ := 8
@[inherit_doc Row] abbrev Leaves : ℕ := 9
@[inherit_doc Row] abbrev BandTab : ℕ := 10
@[inherit_doc Row] abbrev BlockTab : ℕ := 11
@[inherit_doc Row] abbrev DigitTab : ℕ := 12
@[inherit_doc Row] abbrev Digits : ℕ := 13
@[inherit_doc Row] abbrev BandI : ℕ := 14
@[inherit_doc Row] abbrev BandJ : ℕ := 15
@[inherit_doc Row] abbrev Box : ℕ := 16
@[inherit_doc Row] abbrev Str : ℕ := 17
@[inherit_doc Row] abbrev Roots : ℕ := 18
@[inherit_doc Row] abbrev Tries : ℕ := 19
@[inherit_doc Row] abbrev Void : ℕ := 20

end QueryAt

open QueryAt in
/-- The first part of queryAt(I, J, b0): what is read from the directory and from the table BAND. -/
def queryAtReads : Stmt :=
  .set Levels (M (v Base +' k Dir.levels)) ;;
  .set Inner (M (v Base +' k Dir.inner)) ;;
  .set Switch (M (v Base +' k Dir.switch)) ;;
  .set Outer (M (v Base +' k Dir.outer)) ;;
  .set Blocks (M (v Base +' k Dir.blocks)) ;;
  .set Bands (M (v Base +' k Dir.bands)) ;;
  .set Leaves (M (v Base +' k Dir.leaves)) ;;
  .set BandTab (M (v Base +' k Dir.band)) ;;
  .set BlockTab (M (v Base +' k Dir.block)) ;;
  .set DigitTab (M (v Base +' k Dir.digits)) ;;
  .set Digits (M (v Base +' k Dir.sharedEnd)) ;;
  .set BandI (M (v BandTab +' v Row)) ;;
  .set BandJ (M (v BandTab +' v Col))

open QueryAt in
/-- The second part: the areas of Section 4 lie one behind the other from WD on. -/
def queryAtAreas : Stmt :=
  .set Box (v Digits +' v Levels +' v Levels) ;;
  .set Str (v Box +' v Levels) ;;
  .set Roots (v Str +' v Inner +' k 1) ;;
  .set Tries (v Roots +' v Bands *' v Bands)

open QueryAt in
/-- The call of outDigits: the digits of the output string. -/
def queryAtOut : Stmt :=
  .call Proc.outDigits [M (v BlockTab +' v Row), M (v BlockTab +' v Col),
    v DigitTab +' v Row *' v Outer, v DigitTab +' v Col *' v Outer, M (v Base +' k Dir.mask),
    v Blocks, v Levels, v Digits] Void

open QueryAt in
/-- The call of queryCore: the sum of Lemma 28. The tile of (I, J) has the number bandI nB + bandJ,
and the root of its trie is read from the table of roots. -/
def queryAtCore : Stmt :=
  .call Proc.queryCore [M (v Base +' k Dir.encA) +' v BandI *' v Leaves,
    M (v Base +' k Dir.encB) +' v BandJ *' v Leaves, v Tries,
    M (v Roots +' (v BandI *' v Bands +' v BandJ)), v Digits, v Str, v Box, v Levels, v Inner,
    v Switch] Row

/-- queryAt(I, J, b0) returns (XY)[I, J]: the result of a procedure is its local 0, into which the
last call stores. -/
def queryAtBody : Stmt := queryAtReads ;; queryAtAreas ;; queryAtOut ;; queryAtCore

/-- What the locals hold after the first part. -/
def queryAtRead (p : Sec2.Par) (t b0 I J : ℕ) : List ℤ :=
  [I, J, b0, p.L, p.m, t, p.Lo, p.K0, p.nB, p.T, p.aBAND b0, p.aBLOCK b0, p.aDIG3 b0, aWD p b0,
    (I / (p.K0 * p.N0) : ℕ), (J / (p.K0 * p.N0) : ℕ)]

/-- What the locals hold after the second part. -/
def queryAtLocals (p : Sec2.Par) (t b0 I J : ℕ) : List ℤ :=
  queryAtRead p t b0 I J ++ [(aBOX p b0 : ℤ), aSS p b0, aROOTS p b0, aTR p b0]

section Proof

variable {lim : Limits} {P : Program} {d : ℕ} {p : Sec2.Par} {t : ℕ} {hmL : p.m ≤ p.L}
  {aX aY b0 : ℕ} {X : Matrix (Fin p.N) (Fin (D p.m)) ℤ} {Y : Matrix (Fin (D p.m)) (Fin p.N) ℤ}
  {U : ℤ} {μ : ℕ → ℤ}

/-! ## The first two parts -/

/-- The first part reads the sizes, the addresses of the tables, and the two bands. -/
theorem queryAtReads_spec (hlim : Lim30 lim p t b0 U) (hds : DSReady p t hmL aX aY b0 X Y μ)
    {I J : ℕ} (hI : I < p.N) (hJ : J < p.N) :
    Ends lim P d queryAtReads ⟨frame [(I : ℤ), (J : ℤ), (b0 : ℤ)], μ⟩ 90
      (· = ⟨frame (queryAtRead p t b0 I J), μ⟩) := by
  have hw := hlim.std.space_le
  have hdir : b0 + 31 < lim.space ∧ p.aBAND b0 + p.N ≤ lim.space := by
    have := hlim.space
    obtain ⟨⟩ := areas p t b0
    omega
  have dir := hds.shared.dirCells
  have cellT : μ ((b0 : ℤ) + 31).toNat = (t : ℕ) :=
    (congrArg μ (toNat_natCast_add_natCast b0 31)).trans hds.cellT
  have bandI := hds.shared.band I hI
  have bandJ := hds.shared.band J hJ
  -- levels := dir[0]; inner := dir[1]; switch := dir[31]; outer := dir[4]
  light_set (p.L : ℕ) using dir.levels
  light_set (p.m : ℕ) using dir.inner
  light_set (t : ℕ) using cellT
  light_set (p.Lo : ℕ) using dir.outer
  -- blocks := dir[7]; bands := dir[9]; leaves := dir[10]
  light_set (p.K0 : ℕ) using dir.blocks
  light_set (p.nB : ℕ) using dir.bands
  light_set (p.T : ℕ) using dir.leaves
  -- bandTab := dir[22]; blockTab := dir[23]; digitTab := dir[24]; digits := dir[30]
  light_set (p.aBAND b0 : ℕ) using dir.band
  light_set (p.aBLOCK b0 : ℕ) using dir.block
  light_set (p.aDIG3 b0 : ℕ) using dir.digits
  light_set (aWD p b0 : ℕ) using dir.sharedEnd
  -- bandI := bandTab[I]; bandJ := bandTab[J]
  light_set (I / (p.K0 * p.N0) : ℕ) using bandI
  light_set (J / (p.K0 * p.N0) : ℕ) using bandJ
  rfl

/-- The second part computes the addresses of the areas of Section 4. -/
theorem queryAtAreas_spec (hlim : Lim30 lim p t b0 U) (I J : ℕ) :
    Ends lim P d queryAtAreas ⟨frame (queryAtRead p t b0 I J), μ⟩ 50
      (· = ⟨frame (queryAtLocals p t b0 I J), μ⟩) := by
  light_facts hlim hlim.std
  obtain ⟨⟩ := areas p t b0
  unfold queryAtLocals queryAtRead
  -- the product nB², in the integers
  have htr : ((aROOTS p b0 + p.nB * p.nB : ℕ) : ℤ) = aTR p b0 := by
    exact_mod_cast (by omega : aROOTS p b0 + p.nB * p.nB = aTR p b0)
  have hsq0 : (0 : ℤ) ≤ (p.nB : ℤ) * p.nB := by positivity
  push_cast at htr
  -- box := digits + L + L; str := box + L; roots := str + m + 1
  light_set (aBOX p b0 : ℕ)
  light_set (aSS p b0 : ℕ)
  light_set (aROOTS p b0 : ℕ)
  -- tries := roots + nB nB
  light_set (aTR p b0 : ℕ)
  rfl

/-! ## The call of outDigits -/

/-- Bits as natural numbers. -/
theorem segN_of_segB {μ : ℕ → ℤ} {a : ℕ} {l : List Bool} (h : Sec2.SegB μ a l) :
    SegN μ a (l.map fun b => if b then 1 else 0) := by
  unfold Sec2.SegB at h
  unfold SegN
  rw [List.map_map]
  convert h using 2
  funext b
  cases b <;> simp

/-- The arguments of the call of outDigits, and the data behind them. -/
def outArgs (p : Sec2.Par) (b0 I J : ℕ) : OutDigitsArgs :=
  ⟨I / p.N0 % p.K0, J / p.N0 % p.K0, p.aDIG3 b0 + I * p.Lo, p.aDIG3 b0 + J * p.Lo, p.aMASK b0, p.K0,
    p.L, aWD p b0, p.m, digitList 3 p.Lo (I % p.N0), digitList 3 p.Lo (J % p.N0)⟩

/-- The block holds what outDigits assumes. -/
theorem outArgs_pre (hlim : Lim30 lim p t b0 U) (hds : DSReady p t hmL aX aY b0 X Y μ) {I J : ℕ}
    (hI : I < p.N) (hJ : J < p.N) : OutDigitsPre lim μ (outArgs p b0 I J) := by
  have hgI : I / p.N0 % p.K0 < p.K0 := Nat.mod_lt _ (K0_pos hmL)
  have hgJ : J / p.N0 % p.K0 < p.K0 := Nat.mod_lt _ (K0_pos hmL)
  have hidx : I / p.N0 % p.K0 * p.K0 + J / p.N0 % p.K0 < p.KK := Nat.mul_add_lt_mul hgI hgJ
  -- the three tables lie below WD, and WD inside the memory
  have hsp := hlim.space
  have hmaskI := Nat.mul_add_le_mul hidx (le_refl p.L)
  have hrowI := Nat.mul_add_le_mul hI (le_refl p.Lo)
  have hrowJ := Nat.mul_add_le_mul hJ (le_refl p.Lo)
  have hLo : p.L - p.m = p.Lo := rfl
  obtain ⟨⟩ := areas p t b0
  refine'
    { std := hlim.std
      m_le := hmL
      gI_lt := hgI
      gJ_lt := hgJ
      index_lt := tableIndex_lt p.L p.m (⟨_, hgI⟩, ⟨_, hgJ⟩)
      segMask := segN_of_segB (hds.shared.mask _ hidx)
      segI := hds.shared.dig3 I hI
      segJ := hds.shared.dig3 J hJ
      lenI := length_digitList ..
      lenJ := length_digitList ..
      ltI := fun _ => lt_of_mem_digitList (by norm_num)
      ltJ := fun _ => lt_of_mem_digitList (by norm_num)
      spaceMasks := by change p.aMASK b0 + p.KK * p.L < lim.space; omega
      .. }
  -- the six fields that are left: the tables lie apart from WD, and all within the memory
  all_goals
    simp only [outArgs, OutDigitsArgs.base]
    omega

/-- The third part writes the digits of the output string of (I, J) at WD. -/
theorem queryAtOut_spec (hOut : OutDigitsSpec lim P) (hlim : Lim30 lim p t b0 U)
    (hds : DSReady p t hmL aX aY b0 X Y μ) {I J : ℕ} (hI : I < p.N) (hJ : J < p.N)
    (hd : d + 1 ≤ lim.depth) :
    Ends lim P d queryAtOut ⟨frame (queryAtLocals p t b0 I J), μ⟩ (tOutDigits p.L + 40) fun σ' =>
      ∃ (r : ℤ) (μ' : ℕ → ℤ), σ' = ⟨frame (queryAtLocals p t b0 I J ++ [r]), μ'⟩ ∧
        SegN μ' (aWD p b0) (digitsO (outStrOfPos (stdLayout hmL) I J)) ∧
        SameOutside μ μ' (aWD p b0) p.L := by
  have hw := hlim.std.space_le
  have hpre := outArgs_pre hlim hds hI hJ
  have blockI := hds.shared.block I hI
  have blockJ := hds.shared.block J hJ
  have hsp := hlim.space
  have hrowI := Nat.mul_add_le_mul hI (le_refl p.Lo)
  have hrowJ := Nat.mul_add_le_mul hJ (le_refl p.Lo)
  have hbound : b0 + 31 < lim.space ∧ p.aBLOCK b0 + p.N ≤ lim.space ∧
      p.aDIG3 b0 + p.N * p.Lo ≤ lim.space := by
    obtain ⟨⟩ := areas p t b0
    omega
  have hprodI : ((p.aDIG3 b0 + I * p.Lo : ℕ) : ℤ) ≤ lim.space := by
    exact_mod_cast (by omega : p.aDIG3 b0 + I * p.Lo ≤ lim.space)
  have hprodJ : ((p.aDIG3 b0 + J * p.Lo : ℕ) : ℤ) ≤ lim.space := by
    exact_mod_cast (by omega : p.aDIG3 b0 + J * p.Lo ≤ lim.space)
  have hI0 : (0 : ℤ) ≤ (I : ℤ) * p.Lo := by positivity
  have hJ0 : (0 : ℤ) ≤ (J : ℤ) * p.Lo := by positivity
  push_cast at hprodI hprodJ
  -- outDigits(blockTab[I], blockTab[J], digitTab + I (L - m), digitTab + J (L - m), dir[21], …)
  light_call (hOut _ μ hpre) using queryAtLocals, queryAtRead, outArgs, blockI, blockJ,
    hds.shared.dirCells.mask with r μ' h
  refine ⟨r, μ', rfl, ?_, h.2⟩
  rw [digitsO_outStrOfPos]
  exact h.1

/-! ## The call of queryCore -/

/-- The number of the tile of the position (I, J). -/
def tileOf (p : Sec2.Par) (I J : ℕ) : ℕ := I / (p.K0 * p.N0) * p.nB + J / (p.K0 * p.N0)

/-- The arguments of the call of queryCore, and the data behind them: the encodings are what the
memory μ holds. -/
def coreArgs (p : Sec2.Par) (t : ℕ) (hmL : p.m ≤ p.L) (b0 : ℕ)
    (X : Matrix (Fin p.N) (Fin (D p.m)) ℤ) (Y : Matrix (Fin (D p.m)) (Fin p.N) ℤ) (μ : ℕ → ℤ)
    (I J : ℕ) : QueryCoreArgs where
  L := p.L
  m := p.m
  t := t
  encA := memRow p b0 μ (I / (p.K0 * p.N0))
  encB := memCol p b0 μ (J / (p.K0 * p.N0))
  η := outStrOfPos (stdLayout hmL) I J
  aA := p.aENCA b0 + I / (p.K0 * p.N0) * p.T
  aB := p.aENCB b0 + J / (p.K0 * p.N0) * p.T
  tr := aTR p b0
  root := (dsTries p t hmL X Y).root (tileOf p I J)
  wd := aWD p b0
  ss := aSS p b0
  box := aBOX p b0
  T := (dsTries p t hmL X Y).cells

/-- Every product of two encoded numbers fits in a word. -/
theorem abs_enc_mul_le (hlim : Lim30 lim p t b0 U) (hU : 0 ≤ U) (hX : ∀ i j, |X i j| ≤ U)
    (hY : ∀ i j, |Y i j| ≤ U) (β β' : ℕ) (τ : Leaf p.L) :
    |encRow p hmL X β τ * encCol p hmL Y β' τ| ≤ lim.word := by
  obtain ⟨hrow, hcol⟩ := abs_enc_le hmL X Y U hU hX hY β β'
  rw [abs_mul]
  calc |encRow p hmL X β τ| * |encCol p hmL Y β' τ| ≤ (7 ^ p.L * U) * (7 ^ p.L * U) :=
        mul_le_mul (hrow τ) (hcol τ) (abs_nonneg _) ((abs_nonneg _).trans (hrow τ))
    _ ≤ 10 ^ p.m * ((7 ^ p.L * U) * (7 ^ p.L * U)) :=
        le_mul_of_one_le_left (mul_self_nonneg _) (one_le_pow₀ (by norm_num))
    _ ≤ lim.word := hlim.value

section Tile

variable (I J : Fin p.N)

/-- The tile of the position (I, J) is one of the nB² tiles. -/
theorem tileOf_lt (hmL : p.m ≤ p.L) : tileOf p I J < p.nB * p.nB :=
  Nat.mul_add_lt_mul (bandOf_lt_numBands hmL p.N I I.isLt) (bandOf_lt_numBands hmL p.N J J.isLt)

/-- It is given by the encodings of the band of I and of the band of J. -/
theorem getElem?_tileOf :
    (tileList p.nB (encRow p hmL X) (encCol p hmL Y))[tileOf p I J]?
      = some ⟨arrT (encRow p hmL X ((I : ℕ) / (p.K0 * p.N0))),
        arrT (encCol p hmL Y ((J : ℕ) / (p.K0 * p.N0)))⟩ :=
  getElem?_tileList p.nB _ _ (bandOf_lt_numBands hmL p.N I I.isLt)
    (bandOf_lt_numBands hmL p.N J J.isLt)

/-- After the shared stage, the encodings as the memory holds them agree with the encodings of the
band of I and of the band of J at the leaves with at most m symbols P₀. -/
theorem coreArgs_agree (hSR : Sec2.SharedReadyP p hmL aX aY b0 X Y μ) :
    RetAgree p.L p.m (arrT (coreArgs p t hmL b0 X Y μ I J).encA)
        (arrT (encRow p hmL X ((I : ℕ) / (p.K0 * p.N0)))) ∧
      RetAgree p.L p.m (arrT (coreArgs p t hmL b0 X Y μ I J).encB)
        (arrT (encCol p hmL Y ((J : ℕ) / (p.K0 * p.N0)))) :=
  ⟨retAgree_arrT fun τ hτ => memRow_eq hSR (bandOf_lt_numBands hmL p.N I I.isLt) τ hτ,
    retAgree_arrT fun τ hτ => memCol_eq hSR (bandOf_lt_numBands hmL p.N J J.isLt) τ hτ⟩

variable (ht : t ≤ p.m)

include ht

/-- Every box of the query is found in the trie of the tile. -/
theorem coreArgs_walk (l : List ℕ)
    (hl : l ∈ boxesOf p.m t (digitsO (coreArgs p t hmL b0 X Y μ I J).η)) :
    WalkOK (coreArgs p t hmL b0 X Y μ I J).T (coreArgs p t hmL b0 X Y μ I J).root l :=
  walkOK_allTries ht (getElem?_tileOf (hmL := hmL) (X := X) (Y := Y) I J)
    (card_innerSetO_outStrOfPos (stdLayout hmL) I J) hl

/-- Every partial sum of the query fits in a word. -/
theorem coreArgs_sums (hSR : Sec2.SharedReadyP p hmL aX aY b0 X Y μ) (hlim : Lim30 lim p t b0 U)
    (hU : 0 ≤ U) (hX : ∀ i j, |X i j| ≤ U) (hY : ∀ i j, |Y i j| ≤ U) (j : ℕ) :
    |((coreArgs p t hmL b0 X Y μ I J).terms.take j).sum| ≤ lim.word := by
  obtain ⟨hrow, hcol⟩ := abs_enc_le hmL X Y U hU hX hY ((I : ℕ) / (p.K0 * p.N0))
    ((J : ℕ) / (p.K0 * p.N0))
  have hcard : (innerSetO (coreArgs p t hmL b0 X Y μ I J).η).card = p.m :=
    card_innerSetO_outStrOfPos (stdLayout hmL) I J
  have hterms := queryTerms_allTries ht (getElem?_tileOf (hmL := hmL) (X := X) (Y := Y) I J) hcard
  obtain ⟨hA, hB⟩ := coreArgs_agree (t := t) I J hSR
  have hcongr := queryTerms_congr hA hB t
    (trieLookup (coreArgs p t hmL b0 X Y μ I J).T (coreArgs p t hmL b0 X Y μ I J).root) hcard
  rw [QueryCoreArgs.terms]
  exact (congrArg (fun l => |(l.take j).sum|) (hcongr.trans hterms)).trans_le
    ((abs_query_partial_sum_le hrow hcol ht hcard j).trans hlim.value)

/-- What queryCore returns for the tile of (I, J) is (XY)[I, J], by Theorem 30. -/
theorem coreArgs_value (hSR : Sec2.SharedReadyP p hmL aX aY b0 X Y μ) :
    trieQuery p.m t (arrT (coreArgs p t hmL b0 X Y μ I J).encA)
      (arrT (coreArgs p t hmL b0 X Y μ I J).encB) (coreArgs p t hmL b0 X Y μ I J).T
      (coreArgs p t hmL b0 X Y μ I J).root (digitsO (coreArgs p t hmL b0 X Y μ I J).η)
      = (X * Y) I J := by
  have hcard : (innerSetO (coreArgs p t hmL b0 X Y μ I J).η).card = p.m :=
    card_innerSetO_outStrOfPos (stdLayout hmL) I J
  obtain ⟨hA, hB⟩ := coreArgs_agree (t := t) I J hSR
  refine (trieQuery_congr hA hB t _ _ hcard).trans ?_
  exact (trieQuery_allTries ht _ _ (getElem?_tileOf I J) hcard).trans
    (Theorem30.correct t ht (stdLayout hmL) X Y I J)

end Tile

/-- The block, with the digits of the output string at WD, holds what queryCore assumes. -/
theorem coreArgs_pre (ht : t ≤ p.m) (hlim : Lim30 lim p t b0 U) (hX : ∀ i j, |X i j| ≤ U)
    (hY : ∀ i j, |Y i j| ≤ U) (hds : DSReady p t hmL aX aY b0 X Y μ) (I J : Fin p.N)
    (hwd : SegN μ (aWD p b0) (digitsO (outStrOfPos (stdLayout hmL) I J))) :
    QueryCorePre lim μ (coreArgs p t hmL b0 X Y μ I J) := by
  have hU : 0 ≤ U := (abs_nonneg _).trans (hX I ⟨0, Nat.pow_pos (by norm_num)⟩)
  have hβ : (I : ℕ) / (p.K0 * p.N0) < p.nB := bandOf_lt_numBands hmL p.N I I.isLt
  have hβ' : (J : ℕ) / (p.K0 * p.N0) < p.nB := bandOf_lt_numBands hmL p.N J J.isLt
  -- the encodings lie below WD, the tries behind the scratch strings
  have hsp := hlim.space
  have hlen := length_dsTries_le p t hmL X Y
  have hrowA := Nat.mul_add_le_mul hβ (le_refl p.T)
  have hrowB := Nat.mul_add_le_mul hβ' (le_refl p.T)
  have hT : 10 ^ p.L = p.T := rfl
  obtain ⟨⟩ := areas p t b0
  refine'
    { std := hlim.std
      t_le := ht
      card := card_innerSetO_outStrOfPos (stdLayout hmL) I J
      segA := seg_memEnc μ _ p.L
      segB := seg_memEnc μ _ p.L
      segT := hds.trie
      segDigits := hwd
      walk := coreArgs_walk I J ht
      sums := coreArgs_sums I J ht hds.shared hlim hU hX hY
      prod := fun τ hτ => by
        change |memRow p b0 μ _ τ * memCol p b0 μ _ τ| ≤ _
        rw [memRow_eq hds.shared hβ τ hτ, memCol_eq hds.shared hβ' τ hτ]
        exact abs_enc_mul_le hlim hU hX hY _ _ τ
      pow := hlim.pow_le
      .. }
  -- the fifteen fields that are left: the areas lie apart from each other and within the memory
  all_goals
    simp only [coreArgs]
    omega

/-- The fourth part returns (XY)[I, J] and changes the scratch strings BOX and SS only. -/
theorem queryAtCore_spec (hCore : QueryCoreSpec lim P) (ht : t ≤ p.m) (hlim : Lim30 lim p t b0 U)
    (hX : ∀ i j, |X i j| ≤ U) (hY : ∀ i j, |Y i j| ≤ U) (hds : DSReady p t hmL aX aY b0 X Y μ)
    (I J : Fin p.N) (hd : d + 2 ≤ lim.depth) (r : ℤ)
    (hwd : SegN μ (aWD p b0) (digitsO (outStrOfPos (stdLayout hmL) I J))) :
    Ends lim P d queryAtCore ⟨frame (queryAtLocals p t b0 I J ++ [r]), μ⟩
      (tQueryCore p.L p.m t + 60) fun σ' =>
        σ'.loc 0 = (X * Y) I J ∧ SameOutside2 μ σ'.mem (aSS p b0) p.m (aBOX p b0) p.L := by
  have hw := hlim.std.space_le
  have hpre := coreArgs_pre ht hlim hX hY hds I J hwd
  have hvalue := coreArgs_value (hmL := hmL) (b0 := b0) (X := X) (Y := Y) I J ht hds.shared
  have dir := hds.shared.dirCells
  have htile := tileOf_lt I J hmL
  have cellRoot : μ (aROOTS p b0 + tileOf p I J)
      = ((dsTries p t hmL X Y).root (tileOf p I J) : ℕ) :=
    hds.roots.read (by rw [length_dsTries_roots]; exact htile)
  have hdir : b0 + 31 < lim.space ∧ aROOTS p b0 + p.nB * p.nB < lim.space := by
    have hsp := hlim.space
    obtain ⟨⟩ := areas p t b0
    omega
  have hmeets := (hCore _ μ hpre _ (by omega))
  have hencA := hpre.aA_lt
  have hencB := hpre.aB_lt
  simp only [coreArgs, tileOf] at hmeets hvalue hencA hencB htile cellRoot
  unfold queryAtLocals queryAtRead
  -- the bands, the root and 10^L become variables; the products in the arguments, in the integers
  generalize 10 ^ p.L = leaves at hencA hencB
  generalize (I : ℕ) / (p.K0 * p.N0) = β at *
  generalize (J : ℕ) / (p.K0 * p.N0) = β' at *
  generalize (dsTries p t hmL X Y).root (β * p.nB + β') = root at *
  have hencA' : ((p.aENCA b0 + β * p.T : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (by omega)
  have hencB' : ((p.aENCB b0 + β' * p.T : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (by omega)
  have hroot' : ((aROOTS p b0 + (β * p.nB + β') : ℕ) : ℤ) < lim.space := by
    exact_mod_cast (by omega)
  have hrow0 : (0 : ℤ) ≤ (β : ℤ) * p.T := by positivity
  have hcol0 : (0 : ℤ) ≤ (β' : ℤ) * p.T := by positivity
  have hband0 : (0 : ℤ) ≤ (β : ℤ) * p.nB := by positivity
  have haddr : ((aROOTS p b0 : ℤ) + ((β : ℤ) * p.nB + β')).toNat
      = aROOTS p b0 + (β * p.nB + β') := by exact_mod_cast Int.toNat_natCast _
  push_cast at hencA' hencB' hroot'
  -- queryCore(dir[26] + bandI 10^L, dir[27] + bandJ 10^L, tries, roots[bandI nB + bandJ], …)
  light_call hmeets using dir.encA, dir.encB, haddr, cellRoot with r' μ' h
  refine ⟨?_, h.2⟩
  simp only [setLocal, List.cons_append, frame, List.getD_cons_zero]
  rw [h.1, hvalue]

/-! ## The routine -/

/-- **queryAt** meets its specification. -/
theorem queryAt_spec (hP : P[Proc.queryAt]? = some queryAtBody) (hOut : OutDigitsSpec lim P)
    (hCore : QueryCoreSpec lim P) : QueryAtSpec lim P := by
  intro p t hmL aX aY b0 X Y U μ I J ht hlim hX hY hds
  refine fun d hd => ⟨queryAtBody, hP, ?_⟩
  unfold tQueryAt
  -- the sizes, the tables, the bands
  light_piece (queryAtReads_spec hlim hds I.isLt J.isLt) with _ rfl
  -- the areas
  light_piece (queryAtAreas_spec hlim I J) with _ rfl
  -- the digits of the output string, which change WD only
  light_piece (queryAtOut_spec hOut hlim hds I.isLt J.isLt (by omega))
    with _ ⟨r, μ₁, rfl, hwd, same₁⟩
  have same₁' : SameOutside μ μ₁ (aWD p b0) (3 * p.L + p.m) := same₁.mono le_rfl (by omega)
  -- the sum of Lemma 28, which changes BOX and SS only
  light_piece (queryAtCore_spec hCore ht hlim hX hY (hds.of_same same₁') I J (by omega) r hwd)
    with ⟨loc₂, μ₂⟩ ⟨hr, same₂⟩
  have same₂' : SameOutside μ μ₂ (aWD p b0) (3 * p.L + p.m) := by
    obtain ⟨⟩ := areas p t b0
    exact same₁'.then same₂ fun b hb => ⟨hb, by omega, by omega⟩
  exact ⟨hr, hds.of_same same₂', same₂'⟩

end Proof

end Light.Sec4

end
end

section

/-!
# A query, once the digits of its output string are known

Proof of Theorem 30, "Query"; these are steps (2) and (3) of the query in Section 4.3. The routine
adds up the sum of Lemma 28: for each leaf of order below t contributing to the output string the
product of its two numbers in the encodings of the tile (queryLowRound), and for each box of the
output string its value (queryBoxRound): "we look up its value in the trie of the tile". The root of
this trie is an argument of the routine.

Leaves and boxes are enumerated through the strings of m digits with a bounded number of nines. For
the boxes the proof of Theorem 30 says "for every V ⊆ Q with |V| = m - t and every box of 𝓑_V". The
routine has one loop (queryBoxes), over the strings with exactly m - t nines: such a string gives V
(the places of its nines) and the box of 𝓑_V (its other digits) at once. This is the other way in
which Section 4.2 describes the boxes of w, "in terms of the leaves of order exactly t contributing
to w. For such a leaf, consider the lowest level of Q at which it chooses a term other than P₀, and
replace its P₀ by a star at every lower level of Q (or at every level of Q, if t = 0). The result is
a box of w, and each box of w arises exactly once in this way" (for cubes:
`existsUnique_starBelow_eq`). The members of the list of the routine are exactly the strings of the
cubes so obtained (`mem_boxesOf_iff`), and a sum over the list is the sum over the sets 𝓑_V
(`sum_boxesOf`). The sets V come interleaved, in the lexicographic order of the strings.

Both loops have one invariant, Query.Inv: the sum of the first terms stands in a local, and the
current string of the enumeration in the scratch area ss. Query.low_term and Query.box_term say
which term a round adds; Query.lowRound and Query.boxRound are the two rounds, Query.loop is either
loop, and queryCore_spec puts the two loops together.
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Sec4

open ThreeSumApsp.Spec

/-! ## The program -/

namespace Query

/-- The local variables of queryCore: the arguments aA, aB, tr, root, wd, ss, box, L, m, t; the sum
so far, whether there is a further string, the code of the leaf (the result of scatter, which is not
used, goes there too), the value of the box, and m - t. -/
abbrev EncA : ℕ := 0
@[inherit_doc EncA] abbrev EncB : ℕ := 1
@[inherit_doc EncA] abbrev Tries : ℕ := 2
@[inherit_doc EncA] abbrev Root : ℕ := 3
@[inherit_doc EncA] abbrev Digits : ℕ := 4
@[inherit_doc EncA] abbrev Str : ℕ := 5
@[inherit_doc EncA] abbrev Box : ℕ := 6
@[inherit_doc EncA] abbrev Levels : ℕ := 7
@[inherit_doc EncA] abbrev Inner : ℕ := 8
@[inherit_doc EncA] abbrev Switch : ℕ := 9
@[inherit_doc EncA] abbrev Sum : ℕ := 10
@[inherit_doc EncA] abbrev More : ℕ := 11
@[inherit_doc EncA] abbrev Code : ℕ := 12
@[inherit_doc EncA] abbrev Value : ℕ := 13
@[inherit_doc EncA] abbrev Nines : ℕ := 14

end Query

open Query in
/-- One round of the first loop: a leaf of order below t. -/
def queryLowRound : Stmt :=
  .call Proc.scatter [v Digits, v Str, v Box, v Levels, k 0] Code ;;
  .call Proc.horner [v Box, v Levels] Code ;;
  .set Sum (v Sum +' M (v EncA +' v Code) *' M (v EncB +' v Code)) ;;
  .call Proc.nineNext [v Str, v Inner, v Nines +' k 1, v Inner] More

open Query in
/-- One round of the second loop: a box, looked up in the trie of the tile. -/
def queryBoxRound : Stmt :=
  .call Proc.scatter [v Digits, v Str, v Box, v Levels, k 1] Code ;;
  .call Proc.lookup [v Tries, v Root, v Box, v Levels] Value ;;
  .set Sum (v Sum +' v Value) ;;
  .call Proc.nineNext [v Str, v Inner, v Nines, v Nines] More

open Query in
/-- The leaves of order below t: the strings with more than m - t nines. -/
def queryLow : Stmt :=
  .call Proc.nineFirst [v Str, v Inner, v Nines +' k 1] More ;;
  .set More (k 1) ;;
  .while (v More =' k 1) queryLowRound

open Query in
/-- The boxes: the strings with exactly m - t nines. -/
def queryBoxes : Stmt :=
  .call Proc.nineFirst [v Str, v Inner, v Nines] More ;;
  .set More (k 1) ;;
  .while (v More =' k 1) queryBoxRound

open Query in
/-- queryCore(aA, aB, tr, root, wd, ss, box, L, m, t) returns the sum of Lemma 28. The sum starts
at 0, as all locals that are not arguments; the result of a procedure is its local 0, so the last
statement puts the sum there. -/
def queryCoreBody : Stmt :=
  .set Nines (v Inner -' v Switch) ;;
  .ite (v Switch =' k 0) .skip queryLow ;;
  queryBoxes ;;
  .set EncA (v Sum)

namespace Query

/-! ## The pure side: the terms of the sum -/

variable {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ} {x : QueryCoreArgs} {i : ℕ}

/-- The number of leaves of order below t. -/
abbrev lowCount (x : QueryCoreArgs) : ℕ := (nineStrs x.m (x.m - x.t + 1) x.m).length

/-- The number of boxes. -/
abbrev boxCount (x : QueryCoreArgs) : ℕ := (nineStrs x.m (x.m - x.t) (x.m - x.t)).length

/-- The output string has one digit for each level. -/
theorem length_digits (x : QueryCoreArgs) : (digitsO x.η).length = x.L := length_digitsO x.η

/-- The digit 9, which stands at the levels of the subset, occurs m times. -/
theorem count_digits (C : QueryCorePre lim μ x) : (digitsO x.η).count 9 = x.m := by
  rw [← card_innerSetO, C.card]

/-- The string that round i of the first loop writes at box: a leaf of order below t. -/
def leafAt (x : QueryCoreArgs) (i : ℕ) : List ℕ :=
  scatter (digitsO x.η) (nineStr x.m (x.m - x.t + 1) x.m i)

/-- The string that round i of the second loop writes at box: a box of the output string. -/
def boxAt (x : QueryCoreArgs) (i : ℕ) : List ℕ :=
  scatter (digitsO x.η) (starRunIf true (nineStr x.m (x.m - x.t) (x.m - x.t) i))

/-- Round i of the first loop treats a leaf τ, which has at most m symbols P₀, and adds the product
of its two numbers. -/
theorem low_term (C : QueryCorePre lim μ x) (hi : i < lowCount x) :
    ∃ τ : Leaf x.L, leafAt x i = digitsT τ ∧ (digitsT τ).count 9 ≤ x.m ∧
      (x.terms.take (i + 1)).sum = (x.terms.take i).sum + x.encA τ * x.encB τ := by
  have hleaf : leafAt x i ∈ lowList x.m x.t (digitsO x.η) :=
    List.mem_map.mpr ⟨_, nineStr_mem hi, rfl⟩
  obtain ⟨τ, -, hτ⟩ := exists_of_mem_lowList C.card _ hleaf
  refine ⟨τ, hτ.symm, hτ ▸ (retained_of_mem_lowList C.card hleaf).2.2, ?_⟩
  have hlen : i < (lowList x.m x.t (digitsO x.η)).length := by simpa [lowList] using hi
  have hmember : (lowList x.m x.t (digitsO x.η))[i] = digitsT τ := by
    rw [hτ]
    refine Option.some.inj ((List.getElem?_eq_getElem hlen).symm.trans ?_)
    rw [lowList, List.getElem?_map, List.getElem?_eq_getElem hi, getElem_nineStrs hi]
    rfl
  rw [List.sum_take_succ_getD, QueryCoreArgs.terms, queryTerms,
    List.getD_append _ _ _ _ (by rwa [List.length_map]),
    List.getD_eq_getElem _ _ (by rwa [List.length_map]), List.getElem_map, hmember,
    leafProduct_digitsT]

/-- Round i of the second loop treats a box and adds its value, looked up in the trie of the
tile. -/
theorem box_term (hi : i < boxCount x) :
    boxAt x i ∈ boxesOf x.m x.t (digitsO x.η) ∧
      (x.terms.take (lowCount x + (i + 1))).sum = (x.terms.take (lowCount x + i)).sum +
        trieLookup x.T x.root (boxAt x i) := by
  refine ⟨List.mem_map.mpr ⟨_, nineStr_mem hi, rfl⟩, ?_⟩
  have hlows : ((lowList x.m x.t (digitsO x.η)).map
      (leafProduct (arrT x.encA) (arrT x.encB))).length = lowCount x := by simp [lowList]
  have hlen : i < (boxesOf x.m x.t (digitsO x.η)).length := by simpa [boxesOf] using hi
  have hmember : (boxesOf x.m x.t (digitsO x.η))[i] = boxAt x i := by
    refine Option.some.inj ((List.getElem?_eq_getElem hlen).symm.trans ?_)
    rw [boxesOf, List.getElem?_map, List.getElem?_eq_getElem hi, getElem_nineStrs hi]
    rfl
  rw [← Nat.add_assoc, List.sum_take_succ_getD, QueryCoreArgs.terms, queryTerms, ← hlows,
    List.getD_append_add,
    List.getD_eq_getElem _ _ (by rwa [List.length_map]), List.getElem_map, hmember]

/-! ## The memory and the invariant -/

section Same

variable {μ₁ μ₂ : ℕ → ℤ} {ss m box L a : ℕ} {l : List ℤ}

/-- A write to the string at ss stays within the two scratch strings. -/
theorem same_of_ss (h : SameOutside2 μ μ₁ ss m box L) (h' : SameOutside μ₁ μ₂ ss m) :
    SameOutside2 μ μ₂ ss m box L := h.then h' fun _ hb => ⟨hb, hb.1⟩

/-- A write to the string at box stays within the two scratch strings. -/
theorem same_of_box (h : SameOutside2 μ μ₁ ss m box L) (h' : SameOutside μ₁ μ₂ box L) :
    SameOutside2 μ μ₂ ss m box L := h.then h' fun _ hb => ⟨hb, hb.2⟩

/-- A segment that meets neither scratch string is kept. -/
theorem seg_of_same (h : SameOutside2 μ μ₁ ss m box L) (hl : Seg μ a l)
    (h1 : Apart ss m a l.length) (h2 : Apart box L a l.length) : Seg μ₁ a l :=
  hl.of_sameOn h fun i hi => ⟨by omega, by omega⟩

end Same

/-- The specifications of the routines that queryCore calls. -/
structure Callees (lim : Limits) (P : Program) : Prop where
  nineFirst : NineFirstSpec lim P
  nineNext : NineNextSpec lim P
  scatter : ScatterSpec lim P
  horner : HornerSpec lim P
  lookup : LookupSpec lim P

/-- The state before round i of the loop over the strings with lo to hi nines, when base terms have
been added before the loop: the sum of the first base + i terms stands in the local Sum, the local
More says whether there is a string number i, and this string stands at ss. -/
def Inv (μ : ℕ → ℤ) (x : QueryCoreArgs) (lo hi base i : ℕ) (σ : State) : Prop :=
  ∃ (code value : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame [x.aA, x.aB, x.tr, x.root, x.wd, x.ss, x.box, x.L, x.m, x.t,
      (x.terms.take (base + i)).sum, if i < (nineStrs x.m lo hi).length then 1 else 0, code, value,
      (x.m - x.t : ℕ)], μ'⟩ ∧
    SegN μ' x.ss (nineStr x.m lo hi i) ∧ SameOutside2 μ μ' x.ss x.m x.box x.L

variable {σ : State}

/-- The digits of the output string are kept. -/
theorem segDigits (C : QueryCorePre lim μ x) {μ' : ℕ → ℤ}
    (same : SameOutside2 μ μ' x.ss x.m x.box x.L) :
    SegN μ' x.wd (digitsO x.η) :=
  seg_of_same same C.segDigits (by simpa [length_digits] using C.ss_wd)
    (by simpa [length_digits] using C.box_wd)

/-! ## The two calls that both rounds make -/

section Calls

variable {lo hi : ℕ} {μ₀ : ℕ → ℤ}

/-- scatter(wd, ss, box, L, star) writes the leaf or the box of string number i at box; the string
at ss is kept. -/
theorem scatter_meets (K : Callees lim P) (C : QueryCorePre lim μ x) (star : Bool)
    (hstr : i < (nineStrs x.m lo hi).length) (hss : SegN μ₀ x.ss (nineStr x.m lo hi i))
    (same : SameOutside2 μ μ₀ x.ss x.m x.box x.L) (hd : d ≤ lim.depth) :
    Meets lim P Proc.scatter d [x.wd, x.ss, x.box, x.L, if star then 1 else 0] μ₀ (tScatter x.L)
      fun _ μ₁ => SegN μ₁ x.box (scatter (digitsO x.η) (starRunIf star (nineStr x.m lo hi i))) ∧
        SegN μ₁ x.ss (nineStr x.m lo hi i) ∧ SameOutside2 μ μ₁ x.ss x.m x.box x.L := by
  obtain ⟨hlen, -⟩ := (mem_nineStrs _).mp (nineStr_mem hstr)
  have hapart := C.ss_box
  refine (K.scatter x.wd x.ss x.box x.L star (digitsO x.η) _ μ₀ (segDigits C same) hss
    (length_digits x) (by rw [hlen, count_digits C]) C.box_wd
    (by omega) C.wd_lt (by rw [hlen]; exact C.ss_lt) C.box_lt _
      (by omega)).mono le_rfl fun _ μ₁ ⟨hbox, same₁⟩ => ⟨hbox, ?_, same_of_box same same₁⟩
  exact hss.of_sameOutside same₁ (by omega)

/-- nineNext(ss, m, lo, hi) goes on to string number i + 1 and says whether there is one. -/
theorem next_meets (K : Callees lim P) (C : QueryCorePre lim μ x)
    (hstr : i < (nineStrs x.m lo hi).length) (hss : SegN μ₀ x.ss (nineStr x.m lo hi i))
    (same : SameOutside2 μ μ₀ x.ss x.m x.box x.L) (hd : d ≤ lim.depth) :
    Meets lim P Proc.nineNext d [x.ss, x.m, lo, hi] μ₀ (tNineNext x.m) fun r μ₁ =>
      r = (if i + 1 < (nineStrs x.m lo hi).length then 1 else 0) ∧
        SegN μ₁ x.ss (nineStr x.m lo hi (i + 1)) ∧ SameOutside2 μ μ₁ x.ss x.m x.box x.L := by
  refine (K.nineNext x.ss x.m lo hi _ μ₀ hss (nineStr_mem hstr) C.ss_lt _ (by omega)).mono le_rfl
    fun r μ₁ ⟨hss₁, hr, same₁⟩ => ⟨?_, nineStr_succ .. ▸ hss₁, same_of_ss same same₁⟩
  rw [hr, isSome_nineNext_nineStr hstr]
  simp

end Calls

/-! ## The two rounds -/

/-- One round of the first loop adds the term of the leaf number i. -/
theorem lowRound (K : Callees lim P) (C : QueryCorePre lim μ x) (hd : d + 1 ≤ lim.depth)
    (hi : i < lowCount x) (h : Inv μ x (x.m - x.t + 1) x.m 0 i σ) :
    Ends lim P d queryLowRound σ (tScatter x.L + tHorner x.L + tNineNext x.m + 31)
      (Inv μ x (x.m - x.t + 1) x.m 0 (i + 1)) := by
  obtain ⟨code, value, μ₀, rfl, hss, same⟩ := h
  light_facts C C.std
  obtain ⟨τ, hτ, h9, hsum⟩ := low_term C hi
  -- code := scatter(wd, ss, box, L, 0): the leaf
  light_call (scatter_meets K C false hi hss same (by omega)) with _ μ₁ ⟨hbox, hss₁, same₁⟩
  replace hbox : SegN μ₁ x.box (digitsT τ) := hτ ▸ hbox
  -- code := horner(box, L)
  light_call (K.horner x.box x.L (digitsT τ) μ₁ hbox (length_digitsT τ) (digitsT_lt τ)
    C.box_lt C.pow _ (by omega)) with _ μ' ⟨rfl, hμ'⟩
  obtain rfl : μ₁ = μ' := hμ'.symm
  rw [ofDigitList_digitsT]
  -- sum := sum + aA[code] * aB[code]
  have hcode : codeT τ < 10 ^ x.L := codeT_lt τ
  light_facts C
  have hreadA : μ₁ (x.aA + codeT τ) = x.encA τ := by
    rw [(seg_of_same same₁ C.segA (by simpa [length_arrT] using C.ss_aA)
      (by simpa [length_arrT] using C.box_aA)).getD (by rw [length_arrT]; exact hcode) 0, getD_arrT]
  have hreadB : μ₁ (x.aB + codeT τ) = x.encB τ := by
    rw [(seg_of_same same₁ C.segB (by simpa [length_arrT] using C.ss_aB)
      (by simpa [length_arrT] using C.box_aB)).getD (by rw [length_arrT]; exact hcode) 0, getD_arrT]
  have hprod := abs_le.1 (C.prod τ h9)
  have hfits := abs_le.1 (C.sums (i + 1))
  rw [hsum] at hfits
  light_set ((x.terms.take i).sum + x.encA τ * x.encB τ) using hreadA, hreadB
  -- more := nineNext(ss, m, m - t + 1, m)
  light_call (next_meets K C hi hss₁ same₁ (by omega)) with _ μ₂ ⟨rfl, hss₂, same₂⟩
  exact ⟨codeT τ, value, μ₂, by simp [hsum], hss₂, same₂⟩

/-- One round of the second loop adds the value of the box number i. -/
theorem boxRound (K : Callees lim P) (C : QueryCorePre lim μ x) (hd : d + 1 ≤ lim.depth)
    (hi : i < boxCount x) (h : Inv μ x (x.m - x.t) (x.m - x.t) (lowCount x) i σ) :
    Ends lim P d queryBoxRound σ (tScatter x.L + tLookup x.L + tNineNext x.m + 31)
      (Inv μ x (x.m - x.t) (x.m - x.t) (lowCount x) (i + 1)) := by
  obtain ⟨code, value, μ₀, rfl, hss, same⟩ := h
  light_facts C.std
  -- what is known about the box
  obtain ⟨hbox, hsum⟩ := box_term hi
  obtain ⟨π, -, hπ⟩ := exists_of_mem_boxesOf C.t_le C.card _ hbox
  have hlen : (boxAt x i).length = x.L := by rw [boxAt, length_scatter, length_digits]
  -- code := scatter(wd, ss, box, L, 1): the box
  light_call (scatter_meets K C true hi hss same (by omega)) with void μ₁ ⟨hbox₁, hss₁, same₁⟩
  -- value := lookup(tr, root, box, L)
  light_call (K.lookup x.tr x.root x.box x.L x.T (boxAt x i) μ₁
    (seg_of_same same₁ C.segT C.ss_tr C.box_tr) hbox₁ hlen (hπ ▸ digitsC_lt π) (C.walk _ hbox)
    C.tr_lt C.box_lt _ (by omega)) with _ μ' ⟨rfl, hμ'⟩
  obtain rfl : μ₁ = μ' := hμ'.symm
  -- sum := sum + value
  have hfits := abs_le.1 (C.sums (lowCount x + (i + 1)))
  rw [hsum] at hfits
  generalize trieLookup x.T x.root (boxAt x i) = val at *
  light_set ((x.terms.take (lowCount x + i)).sum + val)
  -- more := nineNext(ss, m, m - t, m - t)
  light_call (next_meets K C hi hss₁ same₁ (by omega)) with _ μ₂ ⟨rfl, hss₂, same₂⟩
  exact ⟨void, val, μ₂, by simp [hsum], hss₂, same₂⟩

/-! ## The two loops -/

/-- Either loop: as long as there is a further string, one round. -/
theorem loop (C : QueryCorePre lim μ x) {round : Stmt} {lo hi base b : ℕ}
    (hround : ∀ i σ, i < (nineStrs x.m lo hi).length → Inv μ x lo hi base i σ →
      Ends lim P d round σ (b + 31) (Inv μ x lo hi base (i + 1)))
    (h : Inv μ x lo hi base 0 σ) :
    Ends lim P d (.while (v More =' k 1) round) σ ((nineStrs x.m lo hi).length * (b + 90) + 4)
      (Inv μ x lo hi base (nineStrs x.m lo hi).length) := by
  have hc := C.std.const_le
  have htime := Nat.mul_le_mul_left (nineStrs x.m lo hi).length
    (show 1 + 1 + 1 + 1 + (b + 31) ≤ b + 90 by omega)
  refine Ends.whileConst (Inv μ x lo hi base) (nineStrs x.m lo hi).length (b + 31) h ?round ?done
    (by simp only [Cond.cost, Expr.cost]; omega)
  case round =>
    rintro i σ hi hI
    have hends := hround i σ hi hI
    obtain ⟨code, value, μ', rfl, -⟩ := hI
    exact ⟨by simp; omega, by simp [hi], hends⟩
  case done =>
    rintro σ hI
    have hI' := hI
    obtain ⟨code, value, μ', rfl, -⟩ := hI'
    exact ⟨by simp; omega, by simp, hI⟩

/-- The state between the loops: the sum of the first n terms stands in the local Sum. -/
def Mid (μ : ℕ → ℤ) (x : QueryCoreArgs) (n : ℕ) (σ : State) : Prop :=
  ∃ (more code value : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame [x.aA, x.aB, x.tr, x.root, x.wd, x.ss, x.box, x.L, x.m, x.t, (x.terms.take n).sum,
      more, code, value, (x.m - x.t : ℕ)], μ'⟩ ∧ SameOutside2 μ μ' x.ss x.m x.box x.L

/-- After a loop, only the sum and the memory matter. -/
theorem Inv.mid {lo hi base : ℕ} (h : Inv μ x lo hi base i σ) : Mid μ x (base + i) σ := by
  obtain ⟨code, value, μ', rfl, -, same⟩ := h
  exact ⟨_, code, value, μ', rfl, same⟩

/-- The leaves of order below t. -/
theorem low_spec (K : Callees lim P) (C : QueryCorePre lim μ x) (hd : d + 1 ≤ lim.depth)
    (ht : 1 ≤ x.t) (h : Mid μ x 0 σ) :
    Ends lim P d queryLow σ
      (tNineFirst x.m + lowCount x * (tScatter x.L + tHorner x.L + tNineNext x.m + 90) + 16)
      (Mid μ x (lowCount x)) := by
  obtain ⟨more, code, value, μ₀, rfl, same⟩ := h
  have htm := C.t_le
  light_facts C C.std
  have hpos : 0 < lowCount x := length_nineStrs_pos (by omega) (by omega)
  -- nineFirst(ss, m, m - t + 1); more := 1
  light_call (K.nineFirst x.ss x.m (x.m - x.t + 1) μ₀ (by omega) C.ss_lt _
    (by omega)) with _ μ₁ ⟨hss, same₁⟩
  light_set 1
  -- the loop
  refine (loop C (b := tScatter x.L + tHorner x.L + tNineNext x.m)
    (fun i σ hi hI => lowRound K C hd hi hI)
    ⟨code, value, μ₁, by simp [hpos], hss, same_of_ss same same₁⟩).mono (by simp [lowCount]; omega)
    fun σ' hI => ?_
  simpa using hI.mid

/-- The boxes. -/
theorem boxes_spec (K : Callees lim P) (C : QueryCorePre lim μ x) (hd : d + 1 ≤ lim.depth)
    (h : Mid μ x (lowCount x) σ) :
    Ends lim P d queryBoxes σ
      (tNineFirst x.m + boxCount x * (tScatter x.L + tLookup x.L + tNineNext x.m + 90) + 16)
      (Mid μ x (lowCount x + boxCount x)) := by
  obtain ⟨more, code, value, μ₀, rfl, same⟩ := h
  light_facts C.std
  have hpos : 0 < boxCount x := length_nineStrs_pos (by omega) le_rfl
  -- nineFirst(ss, m, m - t); more := 1
  light_call (K.nineFirst x.ss x.m (x.m - x.t) μ₀ (by omega) C.ss_lt _ (by omega))
    with _ μ₁ ⟨hss, same₁⟩
  light_set 1
  -- the loop
  exact (loop C (b := tScatter x.L + tLookup x.L + tNineNext x.m)
    (fun i σ hi hI => boxRound K C hd hi hI)
    ⟨code, value, μ₁, by simp [hpos], hss, same_of_ss same same₁⟩).mono (by simp [boxCount]; omega)
    fun σ' hI => hI.mid

/-- The boxes, and the result. -/
theorem tail_spec (K : Callees lim P) (C : QueryCorePre lim μ x) (hd : d + 1 ≤ lim.depth)
    (h : Mid μ x (lowCount x) σ) :
    Ends lim P d (queryBoxes ;; .set EncA (v Sum)) σ
      (tNineFirst x.m + boxCount x * (tScatter x.L + tLookup x.L + tNineNext x.m + 90) + 18)
      fun σ' =>
      σ'.loc 0 = trieQuery x.m x.t (arrT x.encA) (arrT x.encB) x.T x.root (digitsO x.η) ∧
        SameOutside2 μ σ'.mem x.ss x.m x.box x.L := by
  -- the boxes
  light_piece (boxes_spec K C hd h) with _ ⟨more, code, value, μ', rfl, same⟩
  have hlen : x.terms.length = lowCount x + boxCount x := by
    simp [QueryCoreArgs.terms, queryTerms, lowList, boxesOf]
  have hall : (x.terms.take (lowCount x + boxCount x)).sum
      = trieQuery x.m x.t (arrT x.encA) (arrT x.encB) x.T x.root (digitsO x.η) := by
    rw [← hlen, List.take_length, QueryCoreArgs.terms, trieQuery]
  rw [hall]
  generalize trieQuery x.m x.t (arrT x.encA) (arrT x.encB) x.T x.root (digitsO x.η) = result
  -- return sum
  light_set result
  exact ⟨rfl, same⟩

end Query

open Query in
/-- **queryCore** meets its specification. -/
theorem queryCore_spec {lim : Limits} {P : Program} (hP : P[Proc.queryCore]? = some queryCoreBody)
    (K : Callees lim P) : QueryCoreSpec lim P := by
  intro x μ C
  refine fun d hd => ⟨queryCoreBody, hP, ?_⟩
  have htm := C.t_le
  light_facts C C.std
  have hlows : (lowList x.m x.t ([] : List ℕ)).length = lowCount x := by simp [lowList]
  have hboxes : (boxesOf x.m x.t ([] : List ℕ)).length = boxCount x := by simp [boxesOf]
  unfold tQueryCore
  rw [hlows, hboxes]
  -- nines := m - t
  light_set (x.m - x.t : ℕ)
  have hstart : Mid μ x 0 ⟨frame (setLocal [(x.aA : ℤ), x.aB, x.tr, x.root, x.wd, x.ss, x.box, x.L,
      x.m, x.t] Nines (x.m - x.t : ℕ)), μ⟩ := ⟨0, 0, 0, μ, by simp, .refl⟩
  -- if t = 0 there are no leaves of order below t
  light_if ht0 ht1 : x.t = 0
  · have hnone : lowCount x = 0 := by
      rw [List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem]
      intro l hl
      obtain ⟨-, -, hmin, hmax⟩ := (mem_nineStrs l).mp hl
      omega
    light_piece (tail_spec K C hd (hnone ▸ hstart))
  · -- the leaves of order below t, then the boxes
    light_piece (low_spec K C hd (by omega) hstart) with σ' hmid
    light_piece (tail_spec K C hd hmid)

end Light.Sec4

end
end

section

/-!
# A string put at the levels of the inner set

Proof of Theorem 30: a query forms each leaf or box "from the private leaf".  The output string is
the list of its L digits, and the levels of its inner set are the positions of the digit 9.  The
routine copies this list and replaces its digits 9, from the left, by the digits of a second string
(`Spec.scatter`).  If star = 1, the leading digits 9 of the second string (the levels of F_V,
Section 4.2) are written as stars (`Spec.starRunIf`).

One pass, with a pointer into the second string and a flag that says whether the leading run of
nines is still going on.  `Scatter.scatter_step` says what the first digit of
`scatter w (starRunIf flag s)` is and how the rest looks, in terms of the digit, the flag and the
pointer that the program computes (`outDigit`, `nextRun`, `nextPtr`); `Scatter.round_runs` says
that a round of the program computes them.  The invariant (`Scatter.Inv`) is that the digits written
so far, followed by what is still to be written, are the whole string.
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

namespace Scatter

/-! ## One more digit -/

/-- The digit written at a position where the first string has x and the pointer is at a digit y of
the second string; run = 1 says that the leading run of nines is still going on. -/
def outDigit (x y run : ℕ) : ℕ :=
  if x = 9 then (if y = 9 then (if run = 1 then 10 else 9) else y) else x

/-- The flag after that position: a digit other than 9 of the second string ends the run. -/
def nextRun (x y run : ℕ) : ℕ := if x = 9 ∧ y ≠ 9 then 0 else run

/-- The pointer after that position. -/
def nextPtr (x o : ℕ) : ℕ := if x = 9 then o + 1 else o

/-- The first digit of what is still to be written, and the rest. -/
private theorem scatter_step {w s : List ℕ} {i o : ℕ} (run : ℕ) (hi : i < w.length)
    (ho : w.getD i 0 = 9 → o < s.length) :
    scatter (w.drop i) (starRunIf (decide (run = 1)) (s.drop o)) =
      outDigit (w.getD i 0) (s.getD o 0) run :: scatter (w.drop (i + 1))
        (starRunIf (decide (nextRun (w.getD i 0) (s.getD o 0) run = 1))
          (s.drop (nextPtr (w.getD i 0) o))) := by
  rw [List.drop_eq_getElem_cons hi, ← List.getD_eq_getElem w 0 hi]
  generalize w.getD i 0 = x at ho ⊢
  by_cases hx : x = 9
  · rw [List.drop_eq_getElem_cons (ho hx), ← List.getD_eq_getElem s 0 (ho hx), hx]
    generalize s.getD o 0 = y
    by_cases hy : y = 9
    · rw [hy, starRunIf_nine_cons, scatter_nine_cons]
      by_cases hrun : run = 1 <;> simp [outDigit, nextRun, nextPtr, hrun]
    · rw [starRunIf_cons_of_ne hy, scatter_nine_cons]
      simp [outDigit, nextRun, nextPtr, hy]
  · rw [scatter_cons_of_ne hx]
    simp [outDigit, nextRun, nextPtr, hx]

/-- After i positions: the digits written so far, the flag and the pointer. -/
structure Progress (star : Bool) (wl sl : List ℕ) (i run o : ℕ) (done : List ℕ) : Prop where
  length : done.length = i
  /-- The pointer has passed one digit for each nine of the first string. -/
  ptr : o = (wl.take i).count 9
  /-- The digits written, followed by what is still to be written, are the whole string. -/
  rest : done ++ scatter (wl.drop i) (starRunIf (decide (run = 1)) (sl.drop o))
    = scatter wl (starRunIf star sl)

theorem Progress.zero (star : Bool) (wl sl : List ℕ) :
    Progress star wl sl 0 (if star then 1 else 0) 0 [] :=
  ⟨rfl, rfl, by cases star <;> rfl⟩

section

variable {star : Bool} {wl sl done : List ℕ} {i run o : ℕ}

/-- At a nine of the first string the pointer is inside the second string. -/
theorem Progress.ptr_lt (h : Progress star wl sl i run o done) (hi : i < wl.length)
    (hsl : sl.length = wl.count 9) (h9 : wl.getD i 0 = 9) : o < sl.length := by
  have hle : (wl.take (i + 1)).count 9 ≤ wl.count 9 := (List.take_sublist _ _).count_le _
  rw [List.count_take_succ_getD wl 9 hi 0, if_pos h9, ← h.ptr] at hle
  omega

/-- One more position: the digit, the flag and the pointer are those that the three functions
give. -/
theorem Progress.succ (h : Progress star wl sl i run o done) (hi : i < wl.length)
    (hsl : sl.length = wl.count 9) :
    Progress star wl sl (i + 1) (nextRun (wl.getD i 0) (sl.getD o 0) run)
      (nextPtr (wl.getD i 0) o) (done ++ [outDigit (wl.getD i 0) (sl.getD o 0) run]) where
  length := by rw [List.length_append, h.length, List.length_singleton]
  ptr := by
    rw [List.count_take_succ_getD wl 9 hi 0, ← h.ptr, nextPtr]
    split_ifs <;> rfl
  rest := by
    rw [List.append_assoc, List.singleton_append, ← scatter_step run hi (h.ptr_lt hi hsl)]
    exact h.rest

end

/-! ## The program -/

/-- The local variables of scatter: the arguments (the addresses of the two strings and of the
copy, the length, and the flag, whose first value is the argument star), the position, the pointer
into the second string, and the digit to be written. -/
abbrev First : ℕ := 0
@[inherit_doc First] abbrev Second : ℕ := 1
@[inherit_doc First] abbrev Dst : ℕ := 2
@[inherit_doc First] abbrev Len : ℕ := 3
@[inherit_doc First] abbrev Run : ℕ := 4
@[inherit_doc First] abbrev Pos : ℕ := 5
@[inherit_doc First] abbrev Ptr : ℕ := 6
@[inherit_doc First] abbrev Digit : ℕ := 7

end Scatter

open Scatter

/-- One round: read a digit of the first string; if it is a nine, take the next digit of the second
string in its place, as a star if it is a nine of the leading run; write the digit, and go on. -/
def scatterRound : Stmt :=
  .set Digit (M (v First +' v Pos)) ;;
  .ite (v Digit =' k 9) (
    .set Digit (M (v Second +' v Ptr)) ;;
    .set Ptr (v Ptr +' k 1) ;;
    .ite (v Digit =' k 9)
      (.ite (v Run =' k 1) (.set Digit (k 10)) .skip)
      (.set Run (k 0)))
    .skip ;;
  .store (v Dst +' v Pos) (v Digit) ;;
  .set Pos (v Pos +' k 1)

/-- scatter(first, second, dst, len, star): copy the first string, with the digits of the second
string in place of its nines.  The locals that are not arguments start at 0. -/
def scatterBody : Stmt := .while (v Pos <' v Len) scatterRound

namespace Scatter

private theorem round_cost : scatterRound.blockCost = 37 := rfl

/-- What a round does, for the digit x of the first string and the digit y of the second string at
the pointer. -/
private theorem round_runs {lim : Limits} (hs : Std lim) {μ : ℕ → ℤ}
    {w s out L run i o dg x y : ℕ} (hw : w + L < lim.space) (hout : out + L < lim.space)
    (hi : i < L) (hx : μ (w + i) = x) (hy : x = 9 → μ (s + o) = y ∧ s + o + 1 < lim.space) :
    scatterRound.Runs lim ⟨frame [w, s, out, L, run, i, o, dg], μ⟩
      (· = ⟨frame [w, s, out, L, nextRun x y run, (i + 1 : ℕ), nextPtr x o, outDigit x y run],
        Function.update μ (out + i) (outDigit x y run)⟩) := by
  light_facts hs
  have hcastx : ((x : ℤ) = 9) = (x = 9) := by norm_cast
  have hcasty : ((y : ℤ) = 9) = (y = 9) := by norm_cast
  have hcastr : ((run : ℤ) = 1) = (run = 1) := by norm_cast
  have haddr : ((out : ℤ) + i).toNat = out + i := by omega
  simp only [scatterRound, outDigit, nextRun, nextPtr]
  -- The tests of the program: a nine of the first string, a nine of the second, the flag.  In each
  -- case the block is run: the first goal says that every address is in range and every value fits
  -- in a word, the second that the last state is the one stated.
  by_cases h9 : x = 9
  · obtain ⟨hcell, hptr⟩ := hy h9
    by_cases hy9 : y = 9 <;> by_cases hrun : run = 1 <;> constructor <;>
      simp [Limits.Addr, abs_le, update_frame_setLocal, *] <;>
      omega
  · constructor <;> simp [Limits.Addr, abs_le, update_frame_setLocal, *]
    omega

/-- Before round i the first i digits have been written at out. -/
def Inv (w s out : ℕ) (star : Bool) (wl sl : List ℕ) (μ : ℕ → ℤ) (i : ℕ) (σ : State) : Prop :=
  ∃ (μ' : ℕ → ℤ) (run o dg : ℕ) (done : List ℕ),
    σ = ⟨frame [w, s, out, wl.length, run, i, o, dg], μ'⟩ ∧ Progress star wl sl i run o done ∧
      SegN μ' out done ∧ SameOutside μ μ' out wl.length

end Scatter

/-- **scatter** writes `Spec.scatter wl (starRunIf star sl)`. -/
theorem scatter_spec {lim : Limits} {P : Program} (hP : P[Proc.scatter]? = some scatterBody)
    (hs : Std lim) : ScatterSpec lim P := by
  rintro w s out _ star wl sl μ hfirst hsecond rfl hsl hapartW hapartS hw_in hs_in hout_in
  refine fun d _ => ⟨scatterBody, hP, ?_⟩
  unfold tScatter
  -- while pos < len
  refine Ends.whileBlock (Inv w s out star wl sl μ) wl.length ?start ?round ?done
    (by simp [round_cost]; omega)
  case start =>
    refine ⟨μ, _, 0, 0, [], ?_, Progress.zero star wl sl, Seg.nil, .refl⟩
    refine congrArg (State.mk · μ) ((frame_append_zeros _ 3).symm.trans ?_)
    cases star <;> rfl
  case round =>
    rintro i _ hi ⟨μ', run, o, dg, done, rfl, hprog, hdone, hsame⟩
    have hx : μ' (w + i) = (wl.getD i 0 : ℕ) :=
      (hsame _ (by omega)).trans (hfirst.read hi)
    have hy : wl.getD i 0 = 9 → μ' (s + o) = (sl.getD o 0 : ℕ) ∧ s + o + 1 < lim.space :=
      fun h9 => by
        have hptr := hprog.ptr_lt hi hsl h9
        exact ⟨(hsame _ (by omega)).trans (hsecond.read hptr), by omega⟩
    refine ⟨by simp, by simp; omega, (round_runs hs hw_in hout_in hi hx hy).mono fun σ' hσ' =>
      ⟨_, _, _, _, _, hσ', hprog.succ hi hsl, ?_, hsame.update ⟨by omega, by omega⟩ _⟩⟩
    have hsnoc := hdone.snoc (outDigit (wl.getD i 0) (sl.getD o 0) run)
    rwa [hprog.length] at hsnoc
  case done =>
    rintro _ ⟨μ', run, o, dg, done, rfl, hprog, hdone, hsame⟩
    have hall : done = scatter wl (starRunIf star sl) := by
      have hrest := hprog.rest
      rwa [List.drop_length, scatter, List.append_nil] at hrest
    exact ⟨by simp, by simp, hall ▸ hdone, hsame⟩

end Light.Sec4

end
end

section

/-!
# The lowest symbols P₀ of a leaf turned into stars

Proof of Lemma 29: "A box in which f of the symbols are P₀ or stars is obtained from a leaf of order
m - f […] by turning the e lowest symbols P₀ of that leaf into stars, for some e ≤ f."  The routine
copies a string of L digits and writes 10 (the star) in place of its first e digits 9
(`Spec.starFirst`).  It returns the position of the last star of the copy, "the highest level at
which π has a star" (proof of Lemma 29), which the dynamic program of Lemma 29 expands
(`Spec.lastStar`).

One pass that keeps two numbers: how many nines have been turned into stars so far, and the
position of the last star so far.  The first section says how one more digit changes the copy and
the two numbers; `StarFirst.round_runs` says that a round of the program does just this;
`StarFirst.Inv` is the invariant of the loop.
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

/-! ## One more digit -/

/-- The last star of a list with one more digit. -/
private theorem lastStar_concat (l : List ℕ) (x : ℕ) :
    lastStar (l ++ [x]) = if x = 10 then some l.length else lastStar l := by
  induction l with
  | nil => simp [lastStar]
  | cons d l ih =>
    rw [List.cons_append, lastStar, ih, lastStar]
    by_cases hx : x = 10
    · simp [hx]
    · simp only [hx, if_false]

namespace StarFirst

variable {e i : ℕ} {l : List ℕ}

/-- The number of nines among the first i digits that are turned into stars. -/
def turned (e : ℕ) (l : List ℕ) (i : ℕ) : ℕ := min e ((l.take i).count 9)

/-- The position of the last star among the first i digits of the copy (0 if there is none). -/
def lastPos (e : ℕ) (l : List ℕ) (i : ℕ) : ℕ := (lastStar ((starFirst e l).take i)).getD 0

/-- The digit of the copy: a nine becomes a star as long as fewer than e nines have been turned. -/
private theorem getD_starFirst_eq (e : ℕ) (l : List ℕ) (i : ℕ) :
    (starFirst e l).getD i 0 = if l.getD i 0 = 9 ∧ turned e l i < e then 10 else l.getD i 0 := by
  rw [getD_starFirst, turned]
  simp

private theorem turned_zero : turned e l 0 = 0 := by simp [turned]

/-- One more digit: a nine is turned as long as fewer than e have been. -/
private theorem turned_succ (hi : i < l.length) :
    turned e l (i + 1) = if l.getD i 0 = 9 ∧ turned e l i < e then turned e l i + 1
      else turned e l i := by
  rw [turned, turned, List.count_take_succ_getD l 9 hi 0]
  split_ifs <;> omega

/-- One more digit: a star moves the position of the last star. -/
private theorem lastPos_succ (hi : i < l.length) :
    lastPos e l (i + 1) = if (starFirst e l).getD i 0 = 10 then i else lastPos e l i := by
  have hi' : i < (starFirst e l).length := by rwa [length_starFirst]
  rw [lastPos, lastPos, List.take_succ_getD _ hi' 0, lastStar_concat, List.length_take,
    Nat.min_eq_left hi'.le]
  split_ifs <;> rfl

/-! ## The program -/

/-- The local variables of starFirst: the arguments (the address of the string, the address of the
copy, the length, the number of stars), the position, the position of the last star so far, the
digit, and the number of nines turned into stars so far.  Local 0 also takes the result. -/
abbrev Src : ℕ := 0
@[inherit_doc Src] abbrev Result : ℕ := 0
@[inherit_doc Src] abbrev Dst : ℕ := 1
@[inherit_doc Src] abbrev Len : ℕ := 2
@[inherit_doc Src] abbrev Stars : ℕ := 3
@[inherit_doc Src] abbrev Pos : ℕ := 4
@[inherit_doc Src] abbrev Last : ℕ := 5
@[inherit_doc Src] abbrev Digit : ℕ := 6
@[inherit_doc Src] abbrev Turned : ℕ := 7

end StarFirst

open StarFirst

/-- One round: read a digit, turn it into a star if it is one of the first e nines, remember the
position if a star is written, write the digit, and go on. -/
def starFirstRound : Stmt :=
  .set Digit (M (v Src +' v Pos)) ;;
  .ite (v Digit =' k 9)
    (.ite (v Turned <' v Stars) (.set Digit (k 10) ;; .set Turned (v Turned +' k 1)) .skip) .skip ;;
  .ite (v Digit =' k 10) (.set Last (v Pos)) .skip ;;
  .store (v Dst +' v Pos) (v Digit) ;;
  .set Pos (v Pos +' k 1)

/-- starFirst(src, dst, len, stars): copy the string, with its first nines as stars, and return the
position of the last star.  The locals that are not arguments start at 0. -/
def starFirstBody : Stmt :=
  .while (v Pos <' v Len) starFirstRound ;;
  .set Result (v Last)

namespace StarFirst

private theorem round_cost : starFirstRound.blockCost = 34 := rfl

/-- What a round does, for the digit x that is read, with c nines turned and the last star at p. -/
private theorem round_runs {lim : Limits} (hs : Std lim) {μ : ℕ → ℤ} {cur box L e i p x dg c : ℕ}
    (hcur : cur + L < lim.space) (hbox : box + L < lim.space) (hi : i < L) (hc : c ≤ i)
    (hcell : μ (cur + i) = x) :
    starFirstRound.Runs lim ⟨frame [cur, box, L, e, i, p, dg, c], μ⟩
      (· = ⟨frame [cur, box, L, e, (i + 1 : ℕ),
          ((if (if x = 9 ∧ c < e then 10 else x) = 10 then i else p : ℕ) : ℤ),
          ((if x = 9 ∧ c < e then 10 else x : ℕ) : ℤ),
          ((if x = 9 ∧ c < e then c + 1 else c : ℕ) : ℤ)],
        Function.update μ (box + i) ((if x = 9 ∧ c < e then 10 else x : ℕ) : ℤ)⟩) := by
  light_facts hs
  have hcast9 : ((x : ℤ) = 9) = (x = 9) := by norm_cast
  have hcast10 : ((x : ℤ) = 10) = (x = 10) := by norm_cast
  have haddr : ((box : ℤ) + i).toNat = box + i := by omega
  simp only [starFirstRound]
  -- The tests of the program: a nine, fewer than e turned, a star.  In each case the block is run:
  -- the first goal says that every address is in range and every value fits in a word, the second
  -- that the last state is the one stated.
  by_cases h9 : x = 9 <;> by_cases hlt : c < e <;> by_cases h10 : x = 10 <;> constructor <;>
    simp [Limits.Addr, abs_le, update_frame_setLocal, *] <;>
    omega

/-- Before round i the first i digits of the copy have been written, and the two counters are up to
date. -/
def Inv (cur box e : ℕ) (l : List ℕ) (μ : ℕ → ℤ) (i : ℕ) (σ : State) : Prop :=
  ∃ (μ' : ℕ → ℤ) (dg : ℕ),
    σ = ⟨frame [cur, box, l.length, e, i, lastPos e l i, dg, turned e l i], μ'⟩ ∧
      SegN μ' box ((starFirst e l).take i) ∧ SameOutside μ μ' box l.length

end StarFirst

/-- **starFirst** writes the copy with the first e nines as stars, and returns the position of its
last star. -/
theorem starFirst_spec {lim : Limits} {P : Program} (hP : P[Proc.starFirst]? = some starFirstBody)
    (hs : Std lim) : StarFirstSpec lim P := by
  rintro cur box _ e l μ hseg rfl hapart hcur hbox
  refine fun d _ => ⟨starFirstBody, hP, ?_⟩
  have hlen : (starFirst e l).length = l.length := length_starFirst e l
  unfold tStarFirst
  -- while pos < len
  refine Ends.next _ (Ends.whileBlock (Inv cur box e l μ) l.length ?start ?round ?done
    (hT := le_rfl)) (by simp [round_cost]; omega)
  case start =>
    refine ⟨μ, 0, ?_, Seg.nil, .refl⟩
    rw [turned_zero]
    exact congrArg (State.mk · μ) (frame_append_zeros _ 4).symm
  case round =>
    rintro i _ hi ⟨μ', dg, rfl, hcopy, hsame⟩
    have hcell : μ' (cur + i) = (l.getD i 0 : ℕ) :=
      (hsame _ (by omega)).trans (hseg.read hi)
    have hturned : turned e l i ≤ i :=
      (min_le_right _ _).trans (List.count_le_length.trans (List.length_take_le _ _))
    refine ⟨by simp, by simp; omega,
      (round_runs hs hcur hbox hi hturned hcell).mono fun σ' hσ' => ?_⟩
    rw [← getD_starFirst_eq, ← turned_succ hi, ← lastPos_succ hi] at hσ'
    refine ⟨_, _, hσ', ?_, hsame.update ⟨by omega, by omega⟩ _⟩
    have hsnoc := hcopy.snoc ((starFirst e l).getD i 0)
    rwa [List.length_take, hlen, Nat.min_eq_left hi.le,
      ← List.take_succ_getD _ (hlen ▸ hi) 0] at hsnoc
  case done =>
    rintro _ ⟨μ', dg, rfl, hcopy, hsame⟩
    rw [← hlen, List.take_length] at hcopy
    refine ⟨by simp, by simp, ?_⟩
    simp only [round_cost]
    -- return last
    light_set (lastPos e l l.length)
    refine ⟨hcopy, ?_, hsame⟩
    rw [lastPos, ← hlen, List.take_length]
    rfl

end Light.Sec4

end
end

section

/-!
# The value of a box with stars (proof of Lemma 29, "The values")

"For a box π with e ≥ 1 stars, let ℓ be the highest level at which π has a star.  The leaves of π
are the leaves of the ten strings π[ℓ ← λ] obtained by replacing that star by a term λ, and each of
these strings is again a box, with e - 1 stars. […] Hence we compute val(π) = ∑_λ val(π[ℓ ← λ]) with
ten lookups in the trie, in O(L) operations."  The routine writes the ten digits one after the other
at the position of the star, looks each string up, adds, and puts the star back.  It looks in the
trie of the tile, which is being filled.

Before round j the sum of the first j values has been formed, and the memory differs from the
original one at the position of the star only (`SumTen.Inv`).  `SumTenPre` collects what the
routine assumes.  In a round the string with the digit j at the position of the star stands in the
memory (`segN_set`), so lookup returns its value (`SumTen.round_spec`); `sumTen_spec` is the
specification.
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

namespace SumTen

/-- The local variables of sumTen: the arguments (the base of the trie area, the root of the trie,
the address of the box, its length, the position of the star), the digit that stood at that
position, the digit written, the sum, and a value looked up.  Local 0 also takes the result. -/
abbrev Area : ℕ := 0
@[inherit_doc Area] abbrev Result : ℕ := 0
@[inherit_doc Area] abbrev Root : ℕ := 1
@[inherit_doc Area] abbrev Box : ℕ := 2
@[inherit_doc Area] abbrev Len : ℕ := 3
@[inherit_doc Area] abbrev Star : ℕ := 4
@[inherit_doc Area] abbrev Saved : ℕ := 5
@[inherit_doc Area] abbrev Digit : ℕ := 6
@[inherit_doc Area] abbrev Sum : ℕ := 7
@[inherit_doc Area] abbrev Val : ℕ := 8

end SumTen

open SumTen in
/-- One round: write the digit at the position of the star, look the string up, and add. -/
def sumTenRound : Stmt :=
  .store (v Box +' v Star) (v Digit) ;;
  .call Proc.lookup [v Area, v Root, v Box, v Len] Val ;;
  .set Sum (v Sum +' v Val)

open SumTen in
/-- sumTen(area, root, box, len, star): the sum of the values of the ten strings; the digit at the
position of the star is put back at the end. -/
def sumTenBody : Stmt :=
  .set Saved (M (v Box +' v Star)) ;;
  .set Sum (k 0) ;;
  Stmt.for Digit (k 10) sumTenRound ;;
  .store (v Box +' v Star) (v Saved) ;;
  .set Result (v Sum)

/-- A string with one digit replaced, in the memory. -/
private theorem segN_set {μ μ' : ℕ → ℤ} {a p : ℕ} {l : List ℕ} (h : SegN μ a l)
    (hp : p < l.length) (x : ℕ) (hx : μ' (a + p) = x) (ho : ∀ b, b ≠ a + p → μ' b = μ b) :
    SegN μ' a (l.set p x) := by
  intro i hi
  have hi' : i < l.length := by simpa using hi
  by_cases hip : i = p
  · subst hip
    simp [hx]
  · rw [ho _ (by omega), SegN.getElem h hi']
    simp [List.getElem_set_of_ne (Ne.symm hip)]

namespace SumTen

/-- Before round j: the sum of the first j of the ten values has been formed, and the memory differs
from μ at the position of the star only. -/
def Inv (x : SumTenArgs) (saved : ℕ) (μ : ℕ → ℤ) (j : ℕ) (σ : State) : Prop :=
  ∃ (val : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame [x.tr, x.root, x.box, x.l.length, x.p, saved, j, (x.values.take j).sum, val], μ'⟩ ∧
      SameOn (· ≠ x.box + x.p) μ μ'

/-- The time of a round. -/
def tRound (L : ℕ) : ℕ := tLookup L + 15

/-- One round adds the value of the string with the digit j.  The conclusion has the form that the
rule for counting loops asks for: the loop itself then raises the digit. -/
private theorem round_spec {lim : Limits} {P : Program} {d : ℕ} (hLookup : LookupSpec lim P)
    (hs : Std lim) {x : SumTenArgs} {saved j : ℕ} {val : ℤ} {μ μ' : ℕ → ℤ}
    (C : SumTenPre lim μ x) (hdep : d + 1 ≤ lim.depth) (hj : j < 10)
    (hsame : SameOn (· ≠ x.box + x.p) μ μ') :
    Ends lim P d sumTenRound
      ⟨frame [x.tr, x.root, x.box, x.l.length, x.p, saved, j, (x.values.take j).sum, val], μ'⟩
      (tRound x.l.length) fun σ' => σ'.loc Digit = j ∧
        Inv x saved μ (j + 1) { σ' with loc := Function.update σ'.loc Digit ((j : ℤ) + 1) } := by
  have hp := C.star
  have hboxB := C.box_in
  light_facts C hs
  have hsum := C.sums (j + 1) (by omega)
  unfold tRound
  -- mem[box + star] := digit
  light_store (x.box + x.p) j
  have hsame₁ : SameOn (· ≠ x.box + x.p) μ (Function.update μ' (x.box + x.p) j) :=
    hsame.write (by simp) _
  have hdigits : ∀ d ∈ x.l.set x.p j, d < 11 := fun d hd => by
    rcases List.mem_or_eq_of_mem_set hd with h | h
    · exact C.digits d h
    · omega
  -- val := lookup(area, root, box, len)
  light_call (hLookup x.tr x.root x.box x.l.length x.T (x.l.set x.p j) _
    C.area.keep
    (segN_set C.seg hp j (Function.update_self _ _ _) hsame₁) (by simp) hdigits (C.walk j hj)
    C.area_in hboxB _ (by omega)) with _ _ ⟨rfl, rfl⟩
  have hnext : (x.values.take (j + 1)).sum
      = (x.values.take j).sum + trieLookup x.T x.root (x.l.set x.p j) :=
    List.sum_take_map_range_succ (fun d => trieLookup x.T x.root (x.l.set x.p d)) hj
  rw [hnext] at hsum
  -- sum := sum + val
  exact Ends.setTo _ ⟨by simp, _, _, by rw [update_frame_setLocal, hnext]; rfl, hsame₁⟩
    ⟨by simpa using hsum, rfl⟩

end SumTen

open SumTen in
/-- **sumTen** returns the sum of the values of the ten strings, and leaves the memory as it
was. -/
theorem sumTen_spec {lim : Limits} {P : Program} (hP : P[Proc.sumTen]? = some sumTenBody)
    (hLookup : LookupSpec lim P) (hs : Std lim) : SumTenSpec lim P := by
  intro x μ pre d hdep
  refine .of_body hP ?_
  rw [SumTenArgs.vals, ← pre.len]
  have hp := pre.star
  light_facts hs pre
  have hsaved : μ (x.box + x.p) = (x.l[x.p] : ℕ) := pre.seg.getElem hp
  unfold tSumTen
  -- saved := mem[box + star]; sum := 0
  light_set (x.l[x.p] : ℕ) using hsaved
  light_set (0 : ℕ)
  -- for digit < 10
  refine Ends.next _ (Ends.for (Inv x x.l[x.p] μ) 10 (tRound x.l.length) ?start ?round ?done ?bound
    (hT := le_rfl)) (by simp [tRound]; omega)
  case start => exact ⟨0, μ, by rw [update_frame_setLocal, ← frame_append_zeros _ 1]; rfl, .refl⟩
  case bound =>
    rintro j _ - - ⟨val, μ', rfl, -⟩
    simp
    omega
  case round =>
    rintro j _ hj - ⟨val, μ', rfl, hsame⟩
    exact round_spec hLookup hs pre hdep hj hsame
  case done =>
    rintro _ - ⟨val, μ', rfl, hsame⟩
    simp only [tRound]
    -- mem[box + star] := saved
    light_store (x.box + x.p) (x.l[x.p] : ℕ)
    -- return sum
    refine Ends.setTo _ ⟨by rw [List.take_of_length_le (by simp [tenValues])]; rfl,
      funext fun b => ?_⟩ ⟨by simp, rfl⟩
    dsimp only
    by_cases hb : b = x.box + x.p
    · rw [hb, Function.update_self, hsaved]
    · rw [Function.update_of_ne hb, hsame b hb]

end Light.Sec4

end
end

section

/-!
# The trie of one tile

Lemma 29: "Given the two encodings of a tile, we can compute the values of all these boxes, and
store them in the trie for that tile". Its proof: "We compute the values of the boxes in increasing
order of their number of stars." The routine takes a root for the trie of the tile and writes it
into the table of roots (Tile.Mem.newRoot). Then, for e = 0, …, m - t, it puts the boxes with e
stars into the trie (tileRound); for e ≥ 1 their values are sums of values looked up in the trie.
The invariant Tile.Inv says what the memory holds before the boxes with e stars; Tile.round takes it
from e to e + 1, and tile_spec is the root and the loop.
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

/-! ## The program -/

namespace Tile

/-- The local variables of tile: the arguments aA, aB, ra, tr, fp, cur, box, L, mt; the number e of
stars, the root of the trie of the tile, and a local for a result that is not used. -/
abbrev EncA : ℕ := 0
@[inherit_doc EncA] abbrev EncB : ℕ := 1
@[inherit_doc EncA] abbrev RootCell : ℕ := 2
@[inherit_doc EncA] abbrev Tries : ℕ := 3
@[inherit_doc EncA] abbrev Free : ℕ := 4
@[inherit_doc EncA] abbrev Cur : ℕ := 5
@[inherit_doc EncA] abbrev Box : ℕ := 6
@[inherit_doc EncA] abbrev Levels : ℕ := 7
@[inherit_doc EncA] abbrev Last : ℕ := 8
@[inherit_doc EncA] abbrev Stars : ℕ := 9
@[inherit_doc EncA] abbrev Root : ℕ := 10
@[inherit_doc EncA] abbrev Void : ℕ := 11

end Tile

open Tile in
/-- The boxes with e stars go into the trie; on to the next number of stars. -/
def tileRound : Stmt :=
  .call Proc.fillList [v Stars, v Root, v EncA, v EncB, v Tries, v Free, v Cur, v Box, v Levels,
    v Last] Void ;;
  .set Stars (v Stars +' k 1)

open Tile in
/-- tile(aA, aB, ra, tr, fp, cur, box, L, mt): a root for the trie of the tile, noted in the cell
ra; then the boxes with 0, 1, …, mt stars. The number of stars starts at 0, as all locals that are
not arguments. -/
def tileBody : Stmt :=
  .call Proc.newRoot [v Tries, v Free] Root ;;
  .store (v RootCell) (v Root) ;;
  .while (v Stars ≤' v Last) tileRound

namespace Tile

/-! ## The pure side -/

/-- Behind the root and the boxes with fewer than e stars there is room for the boxes with e
stars. -/
theorem room (a b : List ℤ) (L m t root : ℕ) (T : List ℤ) {e : ℕ} (he : e ≤ m - t) :
    (fillUpTo a b L m t root e (trieNew T)).length + 11 * L * (starBoxes L m t e).length
      ≤ T.length + 11 * (1 + L * (boxes L m t).card) := by
  have hused := length_fillUpTo_le_sum a b L m t root e (trieNew T)
  rw [length_trieNew] at hused
  have hlists := List.sum_map_range_mono (fun e => (starBoxes L m t e).length)
    (show e + 1 ≤ m - t + 1 by omega)
  rw [sum_length_starBoxes, List.range_succ, List.map_append, List.sum_append] at hlists
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hlists
  have hmul := Nat.mul_le_mul_left (11 * L) hlists
  rw [Nat.mul_add] at hmul
  have hsplit : 11 * (1 + L * (boxes L m t).card) = 11 + 11 * L * (boxes L m t).card := by ring
  omega

/-- The time: the sum over the rounds, each with the test of the loop (6 steps). -/
theorem time_le (L m t n : ℕ) :
    ∑ i ∈ Finset.range n, (6 + (tFillList L (starBoxes L m t i).length + 30))
      ≤ ((List.range n).map fun e => tFillList L (starBoxes L m t e).length + 60).sum := by
  rw [List.sum_map_range]
  exact Finset.sum_le_sum fun _ _ => by omega

/-! ## The memory during the loop -/

variable {lim : Limits} {P : Program} {d : ℕ} {μ μ₁ μ₂ : ℕ → ℤ} {x : TileArgs} {e : ℕ} {σ : State}
  {T T' : List ℤ}

/-- What the memory μ' holds during the loop: the trie array T, the roots, with that of the tile
behind the older ones, and the two encodings; the cells that the routine does not own are as in
μ. -/
structure Mem (μ μ' : ℕ → ℤ) (x : TileArgs) (T : List ℤ) : Prop where
  trie : TrieMem μ' x.tr x.cap x.fp T
  roots : SegN μ' x.aR (x.s.roots ++ [x.s.cells.length])
  segA : Seg μ' x.aA (arrT x.encA)
  segB : Seg μ' x.aB (arrT x.encB)
  same : SameOn x.Kept μ μ'

/-- After the root of the tile has been taken and written behind the older roots. -/
theorem Mem.newRoot (C : TilePre lim μ x) (hs : SameOutsideTrie μ μ₁ x.tr x.cap x.fp)
    (ht : TrieMem μ₁ x.tr x.cap x.fp T) :
    Mem μ (Function.update μ₁ (x.aR + x.s.roots.length) (x.s.cells.length : ℤ)) x T := by
  have hcells : x.cells = x.s.roots.length + 1 := rfl
  have hlenA := length_arrT x.encA
  have hlenB := length_arrT x.encB
  have hlayout := C.ctx.layout
  have hroots := C.rootsPlace
  exact
    { trie := ht.keep
      roots := SegN.snoc C.roots.keep _
      segA := C.segA.keep
      segB := C.segB.keep
      same := by light_keep }

/-- After the boxes with some number of stars have been put into the trie. -/
theorem Mem.fill (C : TilePre lim μ x) (h : Mem μ μ₁ x T)
    (hs : SameOutsideTile μ₁ μ₂ x.L x.tr x.cap x.fp x.cur x.box)
    (ht : TrieMem μ₂ x.tr x.cap x.fp T') : Mem μ μ₂ x T' := by
  have hcells : x.cells = x.s.roots.length + 1 := rfl
  have hlenA := length_arrT x.encA
  have hlenB := length_arrT x.encB
  have hlayout := C.ctx.layout
  have hroots := C.rootsPlace
  have hsame := h.same
  exact { trie := ht, roots := h.roots.keep, segA := h.segA.keep, segB := h.segB.keep
          same := by light_keep }

/-! ## The invariant and one round -/

/-- The trie array once the root of the tile has been taken and the boxes with fewer than e stars
are in the trie. -/
def trieAt (x : TileArgs) (e : ℕ) : List ℤ :=
  fillUpTo (arrT x.encA) (arrT x.encB) x.L x.m x.t x.s.cells.length e (trieNew x.s.cells)

/-- The arguments of the call of fillList for the boxes with e stars. -/
def fillArgs (x : TileArgs) (e : ℕ) : FillListArgs :=
  { x with e := e, tile := x.s.roots.length, roots := x.s.new.root, T := trieAt x e }

/-- The state before the boxes with e stars: the root is in its local and in its cell, and the trie
holds the boxes with fewer stars. -/
def Inv (μ : ℕ → ℤ) (x : TileArgs) (e : ℕ) (σ : State) : Prop :=
  ∃ (void : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame [x.aA, x.aB, (x.aR + x.s.roots.length : ℕ), x.tr, x.fp, x.cur, x.box, x.L,
      (x.m - x.t : ℕ), e, x.s.cells.length, void], μ'⟩ ∧
    Mem μ μ' x (trieAt x e)

/-- One round puts the boxes with e stars into the trie. -/
theorem round (hFill : FillListSpec lim P) (C : TilePre lim μ x) (hd : d + 3 ≤ lim.depth)
    (he : e ≤ x.m - x.t) (h : Inv μ x e σ) :
    Ends lim P d tileRound σ (tFillList x.L (starBoxes x.L x.m x.t e).length + 30)
      (Inv μ x (e + 1)) := by
  obtain ⟨void, μ₁, rfl, hM⟩ := h
  have hlayout := C.ctx.layout
  light_facts C.ctx C.ctx.std
  -- the trie of the tile has the number s.roots.length, and its root is the last one
  have hroot := x.s.root_new
  have hfill := hFill (fillArgs x e) μ₁
    { ctx := C.ctx, stars_le := he, root_ne := hroot.trans_ne C.rep.length_pos.ne'
      rep := fillUpTo_rep (arrT x.encA) (arrT x.encB) x.m x.t x.s C.rep e
      trie := hM.trie, segA := hM.segA, segB := hM.segB
      room := (room (arrT x.encA) (arrT x.encB) x.L x.m x.t x.s.cells.length x.s.cells he).trans
        C.room }
  simp only [fillArgs, FillListArgs.vals, FillListArgs.root, FillListArgs.boxes, hroot] at hfill
  -- fillList(e, root, …)
  light_call (hfill _ (by omega)) with void' μ₂ ⟨htrie, same⟩
  -- e := e + 1
  light_set (e + 1 : ℕ)
  exact ⟨void', μ₂, rfl, hM.fill C same htrie⟩

end Tile

open Tile in
/-- **tile** meets its specification. -/
theorem tile_spec {lim : Limits} {P : Program} (hP : P[Proc.tile]? = some tileBody)
    (hNew : NewRootSpec lim P) (hFill : FillListSpec lim P) : TileSpec lim P := by
  intro x μ C
  refine fun d hd => ⟨tileBody, hP, ?_⟩
  have hlayout := C.ctx.layout
  light_facts C C.ctx C.ctx.std
  have hcells : x.cells = x.s.roots.length + 1 := rfl
  have hroom := C.room
  unfold tTile
  -- root := newRoot(tr, fp)
  light_call (hNew x.tr x.cap x.fp x.s.cells μ C.trie (by omega) (by omega) (by omega) _
    (by omega)) with _ μ₁ ⟨rfl, htrie, same⟩
  -- mem[ra] := root
  light_store (x.aR + x.s.roots.length) x.s.cells.length
  -- while e ≤ mt
  refine (Ends.while (Inv μ x) (x.m - x.t + 1)
    (fun e => tFillList x.L (starBoxes x.L x.m x.t e).length + 30)
    ?start ?round ?done).mono ?time fun _ h => h
  case start => exact ⟨0, _, congrArg (State.mk · _) (frame_append_zeros _ 1).symm,
    Mem.newRoot C same htrie⟩
  case round =>
    rintro e σ he hI
    have hround := round hFill C hd (by omega) hI
    obtain ⟨void, μ', rfl, -⟩ := hI
    exact ⟨by light_side, by simp; omega, hround⟩
  case done =>
    rintro _ ⟨void, μ', rfl, hM'⟩
    exact ⟨by light_side, by simp, hM'.trie, hM'.roots, hM'.same⟩
  case time =>
    have hsum := time_le x.L x.m x.t (x.m - x.t + 1)
    -- the test of the loop and the jump cost 6 steps
    have htest : ∀ y : ℕ, 1 + (1 + 1 + 1) + 1 + 1 + y = 6 + y := fun y => by omega
    simp only [Cond.cost, Expr.cost, htest]
    light_time

end Light.Sec4

end
end

section

@[expose] public section

/-!
# Base-relative tables (`ModLibRelList`, tag CONSOL)

A table of locals or cells written relative to a base `c` (`[c + 133, c + 134, …]`) is the translate
`L0.map (c + ·)` of a closed list `L0`. Membership of `c + k` then reduces to membership of `k` in `L0`,
which is a closed `decide +kernel`, with no `omega` and no case split over the table.

Use: `relList_mem_of_keys (L := fun c => …) (L0 := … 0 …) (fun _ => by simp only [defs, List.map_cons,
List.map_nil, List.cons_append, List.nil_append, Nat.zero_add]) (by decide +kernel) hk`.
Do not prove the translation equation by `rfl`: with `c` free the kernel unfolds `c + 133` in unary
(measured: 69 s per use). The `simp only` equation is linear in the table length.
To be folded into RAMKIT's `ModLibRamFrame` once that lands.
-/

namespace RamLib

/-- `c + k ∈ L c` from `k ∈ L0` and `L c = L0.map (c + ·)`. -/
theorem relList_mem {L : Nat → List Nat} {L0 : List Nat} (hL : ∀ c, L c = L0.map (fun x : Nat => c + x)) {c k : Nat}
    (hk : k ∈ L0) : c + k ∈ L c := by
  rw [hL c]; exact List.mem_map_of_mem hk

/-- Every key of `K` (closed check `hK`, by `decide +kernel`) gives a member `c + k` of `L c`. -/
theorem relList_mem_of_keys {L : Nat → List Nat} {L0 : List Nat} (hL : ∀ c, L c = L0.map (fun x : Nat => c + x))
    {K : List Nat} (hK : K.all (fun k => L0.contains k) = true) {c k : Nat} (hk : k ∈ K) : c + k ∈ L c :=
  relList_mem hL (by simpa using List.all_eq_true.1 hK k hk)

end RamLib

end
end

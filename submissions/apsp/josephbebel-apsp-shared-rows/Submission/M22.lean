module

public import Mathlib.Data.List.TakeWhile
public import Submission.M13
public import Submission.M17
public import Submission.M19
public import Submission.M20
public import Submission.M21
public import Submission.M5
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
# One computable layout of the tiling

The statements of Section 2.3.4 about the tiling hold for every `Layout`: every numbering of the
rows and columns of a block by strings, and every table of `K₀²` subsets of size `m`.  A
program needs one layout that it can compute.  In `stdLayout` the rows and columns of a block are
numbered by the base-3 codes of their strings, the columns of `X` by base-4 codes, and the block
product `(g, h)` of a tile gets the subset number `g K₀ + h` of the enumeration `unrank`.

The strings of Lemma 9 are glued from an inner part, at the levels of a set `Q`, and an outer part,
at the other levels.  Their codes are formed digit by digit:

1. the digits of a glued string are the digits of its two parts, interleaved along the mask of `Q`
   by `weaveList` (`ofFn_glue`), because the `k`-th level of `Q` has exactly `k` levels of `Q` below
   it (`Finset.card_filter_lt_orderEmbOfFin`, `count_take_maskOf`);
2. so `outDigitsOfPos` lists the digits, and `outCodeOfPos` is the code, of the output string of a
   position `(I, J)` (Section 2.4.4, `codeO_outStrOfPos`, `digitList_outCodeOfPos`);
3. and `gluedCode` is the code of the left or right string with given parts (`codeL_leftStrOf`,
   `codeR_rightStrOf`).  The input array of a band holds the entries of `X` or `Y` at these codes
   and 0 elsewhere (`bandArrayL_at`, `bandArrayL_eq_zero`, and the same for `R`).
-/

@[expose] public section

namespace ThreeSumApsp.Spec

/-! ## The layout -/

/-- `g K₀ + h` is below `binom(L, m)` for `g, h < K₀`. -/
theorem tableIndex_lt (L m : ℕ) (gh : Fin (K0 L m) × Fin (K0 L m)) :
    (gh.1 : ℕ) * K0 L m + gh.2 < L.choose m :=
  (Nat.mul_add_lt_mul gh.1.isLt gh.2.isLt).trans_le (Nat.sqrt_le _)

/-- The computable layout: the rows and columns of a block are numbered by the base-3 codes of their
strings, the columns of `X` by base-4 codes, and the block product `(g, h)` of a tile gets the
subset number `g K₀ + h` of the enumeration `unrank`. -/
def stdLayout {L m : ℕ} (hmL : m ≤ L) : Layout L m where
  hmL := hmL
  rowIdx := (codeEquiv 3 (L - m)).symm
  colIdx := (codeEquiv 3 (L - m)).symm
  innerIdx := (strEquiv pairEquiv m).symm
  table gh := maskSet L (unrank L m (gh.1 * K0 L m + gh.2))
  table_card gh := card_maskSet_unrank (tableIndex_lt L m gh)
  table_injective gh gh' h := by
    obtain ⟨hg, hh⟩ := Nat.mul_add_inj_of_lt gh.2.isLt gh'.2.isLt
      (eq_of_maskSet_unrank_eq (tableIndex_lt L m gh) (tableIndex_lt L m gh') h)
    exact Prod.ext (Fin.ext hg) (Fin.ext hh)

section
variable {L m : ℕ} (hmL : m ≤ L)

/-- The row with number `k` of a block is indexed by the string with code `k`. -/
private theorem codeOuter_rowIdx (k : Fin (N0 L m)) : codeOuter ((stdLayout hmL).rowIdx k) = k :=
  congrArg Fin.val ((codeEquiv 3 (L - m)).apply_symm_apply k)

/-- The column with number `k` of a block is indexed by the string with code `k`. -/
private theorem codeOuter_colIdx (k : Fin (N0 L m)) : codeOuter ((stdLayout hmL).colIdx k) = k :=
  codeOuter_rowIdx hmL k

/-- The string that indexes the row with number `k` of a block consists of the base-3 digits of
`k`. -/
private theorem ofFn_rowIdx (k : Fin (N0 L m)) :
    (List.ofFn fun ℓ => ((stdLayout hmL).rowIdx k ℓ : ℕ)) = digitList 3 (L - m) k :=
  (digitList_codeStr (Equiv.refl (Fin 3)) _).symm.trans
    (congrArg (digitList 3 (L - m)) (codeOuter_rowIdx hmL k))

/-- The string that indexes the column with number `k` of a block consists of the base-3 digits of
`k`. -/
private theorem ofFn_colIdx (k : Fin (N0 L m)) :
    (List.ofFn fun ℓ => ((stdLayout hmL).colIdx k ℓ : ℕ)) = digitList 3 (L - m) k :=
  ofFn_rowIdx hmL k

/-- The column with number `k` of `X` is indexed by the string with code `k`. -/
private theorem codeInner_innerIdx (k : Fin (D m)) : codeInner ((stdLayout hmL).innerIdx k) = k :=
  -- The number that `strEquiv` gives to a string is its code, by definition.
  congrArg Fin.val ((strEquiv pairEquiv m).apply_symm_apply k)

/-- The mask of the subset of a block product. -/
private theorem maskOf_table (gh : Fin (K0 L m) × Fin (K0 L m)) :
    maskOf ((stdLayout hmL).table gh) = unrank L m (gh.1 * K0 L m + gh.2) :=
  maskOf_maskSet _ (length_unrank _ _ _)

end

/-! ## Counting the levels of a set below a level -/

/-- The entries `true` (and `false`) among the first `n` entries of the mask of `Q` count the levels
of `Q` (and outside `Q`) below `n`. -/
private theorem count_take_maskOf {L : ℕ} (Q : Finset (Fin L)) (n : ℕ) :
    ((maskOf Q).take n).count true = (Q.filter fun x : Fin L => (x : ℕ) < n).card ∧
      ((maskOf Q).take n).count false = (Qᶜ.filter fun x : Fin L => (x : ℕ) < n).card := by
  constructor <;> rw [maskOf, List.count_take_ofFn] <;> congr 1 <;> ext x <;> simp [and_comm]

/-! ## The code of a glued string -/

/-- The digits of a string glued from `inner` at the levels of `Q` and `outer` at the other levels
are interleaved along the mask of `Q`. -/
theorem ofFn_glue {L m : ℕ} (Q : Finset (Fin L)) (hQ : Q.card = m) (inner : Fin m → ℕ)
    (outer : Fin (L - m) → ℕ) :
    List.ofFn (glue Q hQ inner outer)
      = weaveList (maskOf Q) (List.ofFn outer) (List.ofFn inner) := by
  refine List.ext_getElem (by simp [length_maskOf]) fun n hn hweave => ?_
  replace hn : n < L := by simpa using hn
  obtain ⟨htrue, hfalse⟩ := count_take_maskOf Q n
  rw [List.getElem_ofFn, ← List.getD_eq_getElem _ 0 hweave, getD_weaveList,
    if_pos (by rwa [length_maskOf]), htrue, hfalse, getD_maskOf Q hn]
  by_cases hmem : (⟨n, hn⟩ : Fin L) ∈ Q
  · -- Level `n` is the `k`-th level of `Q`, and `k` levels of `Q` lie below it.
    obtain ⟨k, hk⟩ := exists_innerLevel Q hQ hmem
    have hcount := Finset.card_filter_lt_orderEmbOfFin Q hQ k
    rw [show ((Q.orderEmbOfFin hQ k : Fin L) : ℕ) = n from congrArg Fin.val hk] at hcount
    rw [← hk, glue_innerLevel, hk, hcount]
    simp [hmem]
  · -- Level `n` is the `k`-th level outside `Q`, and `k` levels outside `Q` lie below it.
    obtain ⟨k, hk⟩ := exists_outerLevel Q hQ hmem
    have hcount := Finset.card_filter_lt_orderEmbOfFin Qᶜ (card_compl_of_card_eq Q hQ) k
    rw [show ((Qᶜ.orderEmbOfFin (card_compl_of_card_eq Q hQ) k : Fin L) : ℕ) = n from
      congrArg Fin.val hk] at hcount
    rw [← hk, glue_outerLevel, hk, hcount]
    simp [hmem]

/-- The code of a string of digits glued from `inner` at the levels of `Q` and `outer` at the other
levels, by Horner's rule on the interleaved digits. -/
theorem code_glue (b : ℕ) {L m : ℕ} (Q : Finset (Fin L)) (hQ : Q.card = m) (inner : Fin m → ℕ)
    (outer : Fin (L - m) → ℕ) :
    code b (glue Q hQ inner outer)
      = ofDigitList b (weaveList (maskOf Q) (List.ofFn outer) (List.ofFn inner)) := by
  rw [code_eq_ofDigitList, ofFn_glue]

/-! ## The digits and the code of the output string of a position -/

section outDigits
variable {m ℓ : ℕ} {mask : List Bool} {rI rJ : List ℕ}

/-- The digits of the output string whose inner set has the mask `mask`, with `m` levels, and whose
row and column have the digits `rI` and `rJ` in base 3: 9 at the levels of the set, and `3 x + y` at
the other levels, where `x` and `y` run through `rI` and `rJ`. -/
def outDigits (m : ℕ) (mask : List Bool) (rI rJ : List ℕ) : List ℕ :=
  weaveList mask (List.zipWith (fun x y => 3 * x + y) rI rJ) (List.replicate m 9)

/-- An output string has one digit for each level. -/
@[simp] theorem length_outDigits : (outDigits m mask rI rJ).length = mask.length :=
  length_weaveList ..

/-- The digit at a level of the inner set is 9. -/
theorem getD_outDigits_of_true (hm : mask.count true = m) (hℓ : ℓ < mask.length)
    (hb : mask.getD ℓ false = true) : (outDigits m mask rI rJ).getD ℓ 0 = 9 := by
  have hlt := List.count_take_lt hℓ false hb
  rw [outDigits, getD_weaveList, if_pos hℓ, if_pos hb,
    List.getD_eq_getElem _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate]

/-- The digit at a level outside the inner set is `3 x + y` for the next digits `x` of the row and
`y` of the column. -/
theorem getD_outDigits_of_false (hI : rI.length = mask.count false)
    (hJ : rJ.length = mask.count false) (hℓ : ℓ < mask.length) (hb : mask.getD ℓ false = false) :
    (outDigits m mask rI rJ).getD ℓ 0
      = 3 * rI.getD ((mask.take ℓ).count false) 0 + rJ.getD ((mask.take ℓ).count false) 0 := by
  have hlt := List.count_take_lt hℓ false hb
  rw [outDigits, getD_weaveList, if_pos hℓ, if_neg (by rw [hb]; exact Bool.false_ne_true),
    List.getD_eq_getElem _ _ (by rw [List.length_zipWith]; omega), List.getElem_zipWith,
    List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]

/-- The digits of an output string are below 10. -/
theorem lt_of_mem_outDigits (hI : ∀ x ∈ rI, x < 3) (hJ : ∀ y ∈ rJ, y < 3) :
    ∀ d ∈ outDigits m mask rI rJ, d < 10 := by
  refine lt_of_mem_weaveList (by norm_num) (fun d hd => ?_) fun d hd => ?_
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
    rw [List.length_zipWith, lt_min_iff] at hi
    have hx := hI _ (List.getElem_mem hi.1)
    have hy := hJ _ (List.getElem_mem hi.2)
    rw [List.getElem_zipWith]
    omega
  · rw [List.eq_of_mem_replicate hd]
    norm_num

end outDigits

/-- The code of the output string with inner set `Q`, row `r` and column `c`. -/
theorem codeO_outStrOf {L m : ℕ} (Q : Finset (Fin L)) (hQ : Q.card = m) (r c : OuterStr L m) :
    codeO (outStrOf Q hQ r c)
      = ofDigitList 10 (outDigits m (maskOf Q) (List.ofFn fun k => (r k : ℕ))
          (List.ofFn fun k => (c k : ℕ))) := by
  rw [outStrOf, codeO, codeStr,
    map_glue Q hQ (fun z => ((outEquiv z : Fin 10) : ℕ)), code_glue, outDigits,
    ← List.ofFn_const]
  simp only [outEquiv_apply, outIdx_z, outIdx_z0]
  congr 2
  exact List.ext_getElem (by simp) fun n _ _ => by simp

/-- The number, in the enumeration `unrank`, of the subset of the block product of the position
`(I, J)`. -/
def maskNo (L m I J : ℕ) : ℕ := I / N0 L m % K0 L m * K0 L m + J / N0 L m % K0 L m

/-- The subset of a position is one of the subsets of size `m`. -/
theorem maskNo_lt {L m : ℕ} (hmL : m ≤ L) (I J : ℕ) : maskNo L m I J < L.choose m :=
  tableIndex_lt L m (⟨_, Nat.mod_lt _ (K0_pos hmL)⟩, ⟨_, Nat.mod_lt _ (K0_pos hmL)⟩)

/-- The digits of the output string of the position `(I, J)`, from the block numbers and the base-3
digits of the offsets of `I` and `J`. -/
def outDigitsOfPos (L m I J : ℕ) : List ℕ :=
  outDigits m (unrank L m (maskNo L m I J)) (digitList 3 (L - m) (I % N0 L m))
    (digitList 3 (L - m) (J % N0 L m))

/-- The code of the output string of the position `(I, J)`: Horner's rule on its digits. -/
def outCodeOfPos (L m I J : ℕ) : ℕ := ofDigitList 10 (outDigitsOfPos L m I J)

/-- The output string of a position has `L` digits. -/
@[simp] theorem length_outDigitsOfPos (L m I J : ℕ) : (outDigitsOfPos L m I J).length = L := by
  rw [outDigitsOfPos, length_outDigits, length_unrank]

/-- The digits of the code of the output string of a position. -/
theorem digitList_outCodeOfPos (L m I J : ℕ) :
    digitList 10 L (outCodeOfPos L m I J) = outDigitsOfPos L m I J := by
  have hdigits := digitList_ofDigitList (outDigitsOfPos L m I J)
    (lt_of_mem_outDigits (fun _ => lt_of_mem_digitList (by norm_num))
      fun _ => lt_of_mem_digitList (by norm_num))
  rwa [length_outDigitsOfPos] at hdigits

/-- `outCodeOfPos` computes the code of the output string of a position, for the computable layout.
-/
theorem codeO_outStrOfPos {L m : ℕ} (hmL : m ≤ L) (I J : ℕ) :
    codeO (outStrOfPos (stdLayout hmL) I J) = outCodeOfPos L m I J := by
  rw [outStrOfPos, codeO_outStrOf, outCodeOfPos, outDigitsOfPos, maskOf_table, ofFn_rowIdx,
    ofFn_colIdx]
  -- By definition the block of `I` is `I / N₀ % K₀`, and its offset is `I % N₀`.
  rfl

/-! ## The codes of the left and right strings, and the input arrays of the bands -/

/-- The digits of the left string with inner set given by `mask`, outer part with the digits `o` and
inner part with the digits `i`: `o_j` at the `j`-th level outside the set, and `3 + i_j` at the
`j`-th level of the set.  The right string with the same parts has the same digits. -/
def gluedDigits (mask : List Bool) (o i : List ℕ) : List ℕ := weaveList mask o (i.map (3 + ·))

/-- A left or right string has one digit for each level. -/
@[simp] theorem length_gluedDigits (mask : List Bool) (o i : List ℕ) :
    (gluedDigits mask o i).length = mask.length :=
  length_weaveList ..

/-- The digits of a left or right string are below 7. -/
theorem lt_of_mem_gluedDigits {mask : List Bool} {o i : List ℕ} (ho : ∀ x ∈ o, x < 3)
    (hi : ∀ x ∈ i, x < 4) : ∀ d ∈ gluedDigits mask o i, d < 7 := by
  refine lt_of_mem_weaveList (by norm_num) (fun d hd => (ho d hd).trans (by norm_num))
    fun d hd => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
  have hlt := hi x hx
  omega

/-- The code of the left string, and of the right string, with inner set given by `mask`, outer part
with code `r` and inner part with code `k`. -/
def gluedCode (L m : ℕ) (mask : List Bool) (r k : ℕ) : ℕ :=
  ofDigitList 7 (gluedDigits mask (digitList 3 (L - m) r) (digitList 4 m k))

/-- The code of a left or right string of `L` levels is below `7^L`. -/
theorem gluedCode_lt {L : ℕ} (m : ℕ) {mask : List Bool} (hmask : mask.length = L) (r k : ℕ) :
    gluedCode L m mask r k < 7 ^ L := by
  have hlt := ofDigitList_lt (gluedDigits mask (digitList 3 (L - m) r) (digitList 4 m k))
    (lt_of_mem_gluedDigits (fun _ => lt_of_mem_digitList (by norm_num))
      fun _ => lt_of_mem_digitList (by norm_num))
  rwa [length_gluedDigits, hmask] at hlt

/-- Left and right strings at once: over an alphabet of seven letters in which the outer letter
number `i` has the digit `i` and the inner letter of the pair `p` the digit 3 plus the digit of `p`,
the string glued from the inner letters of `π` and the outer letters of `r` has the code
`gluedCode`. -/
private theorem codeStr_glue {α : Type} (e : α ≃ Fin 7) {inner : Fin 2 × Fin 2 → α}
    {outer : Fin 3 → α} (hinner : ∀ p, (e (inner p) : ℕ) = 3 + pairIdx p)
    (houter : ∀ i, (e (outer i) : ℕ) = i) {L m : ℕ} (Q : Finset (Fin L)) (hQ : Q.card = m)
    (r : OuterStr L m) (π : InnerStr m) :
    codeStr e (glue Q hQ (fun k => inner (π k)) fun k => outer (r k))
      = gluedCode L m (maskOf Q) (codeOuter r) (codeInner π) := by
  rw [gluedCode, gluedDigits, codeOuter, codeInner, digitList_codeStr, digitList_codeStr,
    List.map_ofFn, codeStr, map_glue Q hQ (fun s => ((e s : Fin 7) : ℕ)), code_glue]
  simp only [hinner, houter, pairEquiv_apply, Equiv.refl_apply, Function.comp_def]

/-- The code of the left string with inner set `Q`, outer part `r` and inner part `π`. -/
theorem codeL_leftStrOf {L m : ℕ} (Q : Finset (Fin L)) (hQ : Q.card = m) (r : OuterStr L m)
    (π : InnerStr m) :
    codeL (leftStrOf Q hQ r π) = gluedCode L m (maskOf Q) (codeOuter r) (codeInner π) :=
  codeStr_glue leftEquiv (inner := fun p => .p p.1 p.2) (fun p => leftIdx_p p.1 p.2)
    (fun _ => rfl) Q hQ r π

/-- The code of the right string with inner set `Q`, inner part `π` and outer part `c`. -/
theorem codeR_rightStrOf {L m : ℕ} (Q : Finset (Fin L)) (hQ : Q.card = m) (π : InnerStr m)
    (c : OuterStr L m) :
    codeR (rightStrOf Q hQ π c) = gluedCode L m (maskOf Q) (codeOuter c) (codeInner π) :=
  codeStr_glue rightEquiv (inner := fun p => .q p.1 p.2) (fun p => rightIdx_q p.1 p.2)
    (fun _ => rfl) Q hQ c π

section
variable {L m N : ℕ} (hmL : m ≤ L)

/-- `gluedCode` at the subset of the block product `(g, h)`, a row number and a column number is the
code of a left string. -/
private theorem gluedCode_table_left (gh : Fin (K0 L m) × Fin (K0 L m)) (r : Fin (N0 L m))
    (k : Fin (D m)) :
    gluedCode L m (unrank L m (gh.1 * K0 L m + gh.2)) r k
      = codeL (leftStrOf ((stdLayout hmL).table gh) ((stdLayout hmL).table_card gh)
          ((stdLayout hmL).rowIdx r) ((stdLayout hmL).innerIdx k)) := by
  rw [codeL_leftStrOf, codeOuter_rowIdx, codeInner_innerIdx, maskOf_table]

/-- `gluedCode` at the subset of the block product `(g, h)`, a column number of the block and a row
number of `Y` is the code of a right string. -/
private theorem gluedCode_table_right (gh : Fin (K0 L m) × Fin (K0 L m)) (c : Fin (N0 L m))
    (k : Fin (D m)) :
    gluedCode L m (unrank L m (gh.1 * K0 L m + gh.2)) c k
      = codeR (rightStrOf ((stdLayout hmL).table gh) ((stdLayout hmL).table_card gh)
          ((stdLayout hmL).innerIdx k) ((stdLayout hmL).colIdx c)) := by
  rw [codeR_rightStrOf, codeOuter_colIdx, codeInner_innerIdx, maskOf_table]

/-- The input array of a row band, entry by entry: at the code `gluedCode` of the subset of the
block product `(g, h)`, the row `r` of the block and the column `k`, it holds the entry of (the
padded) `X` in row `(β K₀ + g) N₀ + r` and column `k`. -/
theorem bandArrayL_at (X : Matrix (Fin N) (Fin (D m)) ℤ) (β : ℕ) (g h : Fin (K0 L m))
    (r : Fin (N0 L m)) (k : Fin (D m)) :
    (arrL (bandArrayL (stdLayout hmL) X β)).getD
        (gluedCode L m (unrank L m (g * K0 L m + h)) r k) 0
      = padRows X ((β * K0 L m + g) * N0 L m + r) k := by
  rw [gluedCode_table_left hmL (g, h) r k, getD_arrL, bandArrayL, arrayL_leftStrOf,
    bandFamilyL_table, rowBlock, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- The input array of a column band, entry by entry: at the code `gluedCode` of the subset of the
block product `(g, h)`, the column `c` of the block and the row `k`, it holds the entry of (the
padded) `Y` in row `k` and column `(β K₀ + h) N₀ + c`. -/
theorem bandArrayR_at (Y : Matrix (Fin (D m)) (Fin N) ℤ) (β : ℕ) (g h : Fin (K0 L m))
    (c : Fin (N0 L m)) (k : Fin (D m)) :
    (arrR (bandArrayR (stdLayout hmL) Y β)).getD
        (gluedCode L m (unrank L m (g * K0 L m + h)) c k) 0
      = padCols Y k ((β * K0 L m + h) * N0 L m + c) := by
  rw [gluedCode_table_right hmL (g, h) c k, getD_arrR, bandArrayR, arrayR_rightStrOf,
    bandFamilyR_table, colBlock, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

end

/-- The input array of a row band is 0 at every left string whose inner set is not in the table. -/
private theorem bandArrayL_apply_eq_zero {L m N : ℕ} (lay : Layout L m)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (β : ℕ) (u : LeftStr L)
    (hu : ∀ gh r π, u ≠ leftStrOf (lay.table gh) (lay.table_card gh) r π) :
    bandArrayL lay X β u = 0 := by
  rw [bandArrayL, arrayL]
  split_ifs with hcard
  · -- Section 2.3.4: "let X_Q = Y_Q = 0 for the other subsets Q".
    rw [bandFamilyL_eq_zero lay X β fun gh hgh =>
      hu gh _ _ (leftStr_eq_leftStrOf (lay.table_card gh) hgh.symm hcard)]
    rfl
  · rfl

/-- The input array of a column band is 0 at every right string whose inner set is not in the
table. -/
private theorem bandArrayR_apply_eq_zero {L m N : ℕ} (lay : Layout L m)
    (Y : Matrix (Fin (D m)) (Fin N) ℤ) (β : ℕ) (v : RightStr L)
    (hv : ∀ gh π c, v ≠ rightStrOf (lay.table gh) (lay.table_card gh) π c) :
    bandArrayR lay Y β v = 0 := by
  rw [bandArrayR, arrayR]
  split_ifs with hcard
  · -- Section 2.3.4: "let X_Q = Y_Q = 0 for the other subsets Q".
    rw [bandFamilyR_eq_zero lay Y β fun gh hgh =>
      hv gh _ _ (rightStr_eq_rightStrOf (lay.table_card gh) hgh.symm hcard)]
    rfl
  · rfl

/-- The input array of a row band is 0 at every place that is not a code `gluedCode` as in
`bandArrayL_at`. -/
theorem bandArrayL_eq_zero {L m N : ℕ} (hmL : m ≤ L) (X : Matrix (Fin N) (Fin (D m)) ℤ)
    (β pos : ℕ) (hpos : ∀ (g h : Fin (K0 L m)) (r : Fin (N0 L m)) (k : Fin (D m)),
      pos ≠ gluedCode L m (unrank L m (g * K0 L m + h)) r k) :
    (arrL (bandArrayL (stdLayout hmL) X β)).getD pos 0 = 0 := by
  refine getD_arrStr_eq_zero leftEquiv _ fun u hcode =>
    bandArrayL_apply_eq_zero _ X β u fun gh r π hu =>
      hpos gh.1 gh.2 ((stdLayout hmL).rowIdx.symm r) ((stdLayout hmL).innerIdx.symm π) ?_
  rw [gluedCode_table_left hmL gh, Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← hu]
  exact hcode.symm

/-- The input array of a column band is 0 at every place that is not a code `gluedCode` as in
`bandArrayR_at`. -/
theorem bandArrayR_eq_zero {L m N : ℕ} (hmL : m ≤ L) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (β pos : ℕ) (hpos : ∀ (g h : Fin (K0 L m)) (c : Fin (N0 L m)) (k : Fin (D m)),
      pos ≠ gluedCode L m (unrank L m (g * K0 L m + h)) c k) :
    (arrR (bandArrayR (stdLayout hmL) Y β)).getD pos 0 = 0 := by
  refine getD_arrStr_eq_zero rightEquiv _ fun v hcode =>
    bandArrayR_apply_eq_zero _ Y β v fun gh π c hv =>
      hpos gh.1 gh.2 ((stdLayout hmL).colIdx.symm c) ((stdLayout hmL).innerIdx.symm π) ?_
  rw [gluedCode_table_right hmL gh, Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← hv]
  exact hcode.symm

end ThreeSumApsp.Spec

end
end

section

/-!
# Sets of output strings as increasing lists of codes

Section 2.4.4: "we store the sets as sorted lists, so that a slice is a segment and a union of
slices is a merge".  A set `S` of output strings is stored as the strictly increasing list `codesOf
S` of its codes.  The operations of `Pruned` (Section 2.4.2) on sets become operations on lists.
None of them uses a division; a first digit is removed by a subtraction.

* The slice `S_z` is the segment `sliceList n z` of the list with first digit `z`
  (`codesOf_sliceSet`), and the list is the concatenation of its ten segments, with the first digits
  put back (`flatMap_sliceList`).
* A union is a merge, `mergeUnion` (`codesOf_union`).
* The set `S_λ` passed to the child `λ` in step (2) is `childList` (`codesOf_childSet`).
* The restriction of an array on a set to a subset is one pass, `restrictList`
  (`restrictList_spec`).

Two increasing lists are equal if they have the same elements (`List.Pairwise.eq_of_mem_iff`): the
facts on slices and on unions are proved by describing the elements of both sides.
-/

@[expose] public section

namespace ThreeSumApsp.Spec

/-! ## The list of a set -/

/-- A set of output strings as the strictly increasing list of its codes. -/
def codesOf {n : ℕ} (S : Finset (OutStr n)) : List ℕ := (S.image codeO).sort (· ≤ ·)

section
variable {n : ℕ} (S : Finset (OutStr n))

/-- The list of codes is strictly increasing. -/
theorem pairwise_codesOf : (codesOf S).Pairwise (· < ·) :=
  (Finset.sortedLT_sort _).pairwise

/-- The elements of the list are the codes of the strings of the set. -/
theorem mem_codesOf (c : ℕ) : c ∈ codesOf S ↔ ∃ w ∈ S, codeO w = c := by
  simp [codesOf]

/-- Cardinalities are lengths. -/
theorem length_codesOf : (codesOf S).length = S.card := by
  rw [codesOf, Finset.length_sort, Finset.card_image_of_injective _ (codeO_injective n)]

/-- The codes are below `10^n`. -/
private theorem codesOf_lt : ∀ c ∈ codesOf S, c < 10 ^ n := by
  intro c hc
  obtain ⟨w, -, rfl⟩ := (mem_codesOf S c).mp hc
  exact codeO_lt w

/-- The list is empty exactly if the set is. -/
theorem codesOf_eq_nil : codesOf S = [] ↔ S = ∅ := by
  rw [← List.length_eq_zero_iff, length_codesOf, Finset.card_eq_zero]

end

/-- An increasing list of numbers below `10^n` is the list of codes of a set. -/
theorem exists_codesOf {n : ℕ} (l : List ℕ) (hl : l.Pairwise (· < ·)) (hlt : ∀ c ∈ l, c < 10 ^ n) :
    ∃ S : Finset (OutStr n), codesOf S = l := by
  refine ⟨l.toFinset.image (decodeO n), (pairwise_codesOf _).eq_of_mem_iff hl fun c => ?_⟩
  simp only [mem_codesOf, Finset.mem_image, List.mem_toFinset]
  constructor
  · rintro ⟨w, ⟨c', hc', rfl⟩, rfl⟩
    rwa [codeO_decodeO (hlt c' hc')]
  · exact fun hc => ⟨decodeO n c, ⟨c, hc, rfl⟩, codeO_decodeO (hlt c hc)⟩

/-! ## Slices are segments -/

/-- The numbers `c` with `a ≤ c < b` of an increasing list: skip the numbers below `a`, then take
the numbers below `b`. -/
def between (a b : ℕ) (l : List ℕ) : List ℕ :=
  (l.dropWhile fun c => c < a).takeWhile fun c => c < b

/-- The segment of an increasing list of codes with first digit `z`: the codes from `z · 10^n` on
that are below `(z+1) · 10^n`, with the first digit removed by a subtraction. -/
def sliceList (n z : ℕ) (l : List ℕ) : List ℕ :=
  (between (z * 10 ^ n) ((z + 1) * 10 ^ n) l).map fun c => c - z * 10 ^ n

/-- For an increasing list `l`, the elements of `between a b l` are the numbers `c` of `l` with
`a ≤ c < b`. -/
private theorem mem_between {a b c : ℕ} {l : List ℕ} (h : l.Pairwise (· < ·)) :
    c ∈ between a b l ↔ c ∈ l ∧ a ≤ c ∧ c < b := by
  rw [between, List.mem_takeWhile_lt (h.sublist (List.dropWhile_sublist _)),
    List.mem_dropWhile_lt h,
    and_assoc]

/-- The numbers between two bounds of an increasing list form an increasing list. -/
private theorem pairwise_between {l : List ℕ} (h : l.Pairwise (· < ·)) (a b : ℕ) :
    (between a b l).Pairwise (· < ·) :=
  (h.sublist (List.dropWhile_sublist _)).sublist (List.takeWhile_sublist _)

/-- A number belongs to the segment with first digit `z` of an increasing list exactly if it is
below `10^n` and, with the digit `z` before it, belongs to the list. -/
theorem mem_sliceList {n z c : ℕ} {l : List ℕ} (h : l.Pairwise (· < ·)) :
    c ∈ sliceList n z l ↔ c < 10 ^ n ∧ z * 10 ^ n + c ∈ l := by
  simp only [sliceList, List.mem_map, mem_between h, Nat.succ_mul]
  constructor
  · rintro ⟨c', ⟨hc', hle, hlt⟩, rfl⟩
    exact ⟨by omega, by rwa [Nat.add_sub_cancel' hle]⟩
  · exact fun ⟨hlt, hmem⟩ => ⟨_, ⟨hmem, by omega, by omega⟩, by omega⟩

/-- A segment is strictly increasing. -/
theorem pairwise_sliceList {n z : ℕ} {l : List ℕ} (h : l.Pairwise (· < ·)) :
    (sliceList n z l).Pairwise (· < ·) := by
  rw [sliceList, List.pairwise_map]
  refine (pairwise_between h _ _).imp_of_mem fun {a b} ha _ hab => ?_
  have hle := ((mem_between h).mp ha).2.1
  omega

/-- A segment of an increasing list, with the first digit put back, is the part of the list from
`z 10^n` up to, but not including, `(z + 1) 10^n`. -/
private theorem map_sliceList {n z : ℕ} {l : List ℕ} (h : l.Pairwise (· < ·)) :
    ((sliceList n z l).map fun c => z * 10 ^ n + c)
      = between (z * 10 ^ n) ((z + 1) * 10 ^ n) l := by
  rw [sliceList, List.map_map]
  refine (List.map_congr_left fun c hc => ?_).trans (List.map_id _)
  exact Nat.add_sub_cancel' ((mem_between h).mp hc).2.1

/-- The first `k` segments, with the first digits put back, are the codes below `k · 10^n`. -/
theorem flatMap_sliceList_eq_takeWhile {n : ℕ} {l : List ℕ} (h : l.Pairwise (· < ·)) (k : ℕ) :
    (List.range k).flatMap (fun z => (sliceList n z l).map fun c => z * 10 ^ n + c)
      = l.takeWhile fun c => c < k * 10 ^ n := by
  induction k with
  | zero => cases l <;> simp
  | succ k ih =>
    -- Split `l` at `k · 10^n`.  The first part lies below `(k+1) · 10^n`, so it is taken whole;
    -- what is taken of the rest is segment number `k`.
    rw [List.range_succ, List.flatMap_append, ih, List.flatMap_singleton, map_sliceList h, between]
    conv_rhs => rw [← List.takeWhile_append_dropWhile (p := fun c => c < k * 10 ^ n) (l := l)]
    rw [List.takeWhile_append_of_pos]
    intro a ha
    have hlt := List.mem_takeWhile_imp ha
    simp only [decide_eq_true_eq, Nat.succ_mul] at hlt ⊢
    exact Nat.lt_add_right _ hlt

/-- A slice of a set is a segment of the list. -/
theorem codesOf_sliceSet {n : ℕ} (S : Finset (OutStr (n + 1))) (z : OutVar) :
    codesOf (sliceSet S z) = sliceList n (outIdx z) (codesOf S) := by
  refine (pairwise_codesOf _).eq_of_mem_iff (pairwise_sliceList (pairwise_codesOf _)) fun c => ?_
  rw [mem_sliceList (pairwise_codesOf _), mem_codesOf, mem_codesOf]
  constructor
  · rintro ⟨w', hw', rfl⟩
    exact ⟨codeO_lt w', _, (mem_sliceSet S z w').mp hw', codeO_cons z w'⟩
  · rintro ⟨hc, w, hw, hwc⟩
    have hcons : w = Fin.cons z (decodeO n c) := by
      apply codeO_injective
      rw [hwc, codeO_cons, codeO_decodeO hc]
    exact ⟨decodeO n c, (mem_sliceSet S z _).mpr (hcons ▸ hw), codeO_decodeO hc⟩

/-- The list is the concatenation of its ten segments (with the first digits put back). -/
theorem flatMap_sliceList {n : ℕ} (S : Finset (OutStr (n + 1))) :
    (List.range 10).flatMap (fun z => (sliceList n z (codesOf S)).map fun c => z * 10 ^ n + c)
      = codesOf S := by
  rw [flatMap_sliceList_eq_takeWhile (pairwise_codesOf S), List.takeWhile_eq_self_iff]
  intro c hc
  simpa only [decide_eq_true_eq, pow_succ'] using codesOf_lt S c hc

/-- The lengths of the ten segments add up to the length of the list. -/
theorem sum_length_sliceList {n : ℕ} (S : Finset (OutStr (n + 1))) :
    ((List.range 10).map fun z => (sliceList n z (codesOf S)).length).sum = (codesOf S).length := by
  conv_rhs => rw [← flatMap_sliceList S]
  simp [List.length_flatMap]

/-! ## Unions are merges -/

/-- The union of two strictly increasing lists, by merging; a number in both lists is kept once. -/
def mergeUnion : List ℕ → List ℕ → List ℕ
  | [], l => l
  | a :: as, [] => a :: as
  | a :: as, b :: bs =>
    if a < b then a :: mergeUnion as (b :: bs)
    else if b < a then b :: mergeUnion (a :: as) bs
    else a :: mergeUnion as bs

/-- A number belongs to a merge exactly if it belongs to one of the two lists. -/
theorem mem_mergeUnion {c : ℕ} {l l' : List ℕ} : c ∈ mergeUnion l l' ↔ c ∈ l ∨ c ∈ l' := by
  -- Along the recursion of `mergeUnion`.  If neither head is smaller, they are equal: nothing is
  -- lost.
  fun_induction mergeUnion l l' <;> grind

/-- A number below all elements of two lists is below all elements of their merge. -/
private theorem lt_of_mem_mergeUnion {x : ℕ} {l l' : List ℕ} (hl : ∀ c ∈ l, x < c)
    (hl' : ∀ c ∈ l', x < c) (c : ℕ) (hc : c ∈ mergeUnion l l') : x < c :=
  (mem_mergeUnion.mp hc).elim (hl c) (hl' c)

/-- The merge of two strictly increasing lists is strictly increasing. -/
theorem pairwise_mergeUnion : ∀ {l l' : List ℕ}, l.Pairwise (· < ·) → l'.Pairwise (· < ·) →
    (mergeUnion l l').Pairwise (· < ·)
  | [], l', _, h' => by simpa [mergeUnion] using h'
  | a :: as, [], h, _ => by simpa [mergeUnion] using h
  | a :: as, b :: bs, h, h' => by
    obtain ⟨ha, has⟩ := List.pairwise_cons.mp h
    obtain ⟨hb, hbs⟩ := List.pairwise_cons.mp h'
    rw [mergeUnion]
    split_ifs with hab hba
    · -- `a` comes first: it is below `as`, below `b`, and so below `bs`.
      exact List.pairwise_cons.mpr ⟨lt_of_mem_mergeUnion ha
        (List.forall_mem_cons.mpr ⟨hab, fun c hc => hab.trans (hb c hc)⟩),
        pairwise_mergeUnion has h'⟩
    · -- `b` comes first: it is below `a`, so below `as`, and below `bs`.
      exact List.pairwise_cons.mpr ⟨lt_of_mem_mergeUnion
        (List.forall_mem_cons.mpr ⟨hba, fun c hc => hba.trans (ha c hc)⟩) hb,
        pairwise_mergeUnion h hbs⟩
    · -- `a = b` is kept once.
      obtain rfl : a = b := by omega
      exact List.pairwise_cons.mpr ⟨lt_of_mem_mergeUnion ha hb, pairwise_mergeUnion has hbs⟩

/-- A union of sets is a merge of the lists. -/
theorem codesOf_union {n : ℕ} (S T : Finset (OutStr n)) :
    codesOf (S ∪ T) = mergeUnion (codesOf S) (codesOf T) := by
  refine (pairwise_codesOf _).eq_of_mem_iff
    (pairwise_mergeUnion (pairwise_codesOf _) (pairwise_codesOf _)) fun c => ?_
  simp only [mem_mergeUnion, mem_codesOf, Finset.mem_union, or_and_right, exists_or]

/-- A merge is not longer than the two lists together. -/
theorem length_mergeUnion_le (l l' : List ℕ) : (mergeUnion l l').length ≤ l.length + l'.length := by
  -- Each step of `mergeUnion` puts out one number and removes at least one.
  fun_induction mergeUnion l l' <;> grind

/-- Step (2) of `Pruned` on lists: the set passed to the child with digit `t`.  The digit 9 is that
of `P₀` and of `z₀`: the child `P₀` gets the slice at `z₀`, and the child `P_ij` the union of the
slices at `z_ij` and at `z₀`. -/
def childList (n t : ℕ) (l : List ℕ) : List ℕ :=
  if t = 9 then sliceList n 9 l else mergeUnion (sliceList n t l) (sliceList n 9 l)

/-- The list of the set `S_λ` of step (2) of `Pruned`. -/
theorem codesOf_childSet {n : ℕ} (S : Finset (OutStr (n + 1))) (lam : Term) :
    codesOf (childSet S lam) = childList n (termIdx lam) (codesOf S) := by
  rcases lam with ⟨i, j⟩ | _
  · have hne : ((termIdx (.P i j) : Fin 10) : ℕ) ≠ 9 := by rw [termIdx_P]; omega
    -- `P_ij` and `z_ij` have the same digit, and `z₀` has the digit 9.
    rw [childList, if_neg hne, childSet_P, codesOf_union, codesOf_sliceSet, codesOf_sliceSet,
      outIdx_z, outIdx_z0, termIdx_P]
  · rw [childList, if_pos termIdx_P0, childSet_P0, codesOf_sliceSet, outIdx_z0]

/-! ## Restriction to a subset is one pass -/

/-- Restriction of an array on a set to a subset, on lists: `big` is the increasing list of the set,
`vals` the list of the values in the same order, `small` the increasing list of the subset.  One
pass. -/
def restrictList : List ℕ → List ℤ → List ℕ → List ℤ
  | b :: bs, v :: vs, s :: ss =>
    if b = s then v :: restrictList bs vs ss else restrictList bs vs (s :: ss)
  | _, _, _ => []

/-- On strictly increasing lists, the second contained in the first: from the values of `f` along
`big`, `restrictList` returns the values of `f` along `small`. -/
theorem restrictList_map (f : ℕ → ℤ) : ∀ {big small : List ℕ}, big.Pairwise (· < ·) →
    small.Pairwise (· < ·) → (∀ c ∈ small, c ∈ big) →
    restrictList big (big.map f) small = small.map f
  | [], [], _, _, _ => by simp [restrictList]
  | [], s :: ss, _, _, h => by simpa using h s (List.mem_cons_self ..)
  | b :: bs, [], _, _, _ => by simp [restrictList]
  | b :: bs, s :: ss, hbig, hsmall, h => by
    obtain ⟨hb, hbs⟩ := List.pairwise_cons.mp hbig
    obtain ⟨hs, hss⟩ := List.pairwise_cons.mp hsmall
    rw [List.map_cons, restrictList]
    split_ifs with heq
    · -- `b = s` is picked; the rest of `small` is above `b`, so it lies in `bs`.
      subst heq
      rw [List.map_cons, restrictList_map f hbs hss fun c hc =>
        (List.mem_cons.mp (h c (List.mem_cons_of_mem _ hc))).resolve_left (hs c hc).ne']
    · -- `b` is skipped; `s` lies in `bs`, so all of `small` is above `b` and lies in `bs`.
      have hlt : b < s :=
        hb s ((List.mem_cons.mp (h s (List.mem_cons_self ..))).resolve_left (Ne.symm heq))
      refine restrictList_map f hbs hsmall fun c hc => (List.mem_cons.mp (h c hc)).resolve_left ?_
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hlt.ne'
      · exact (hlt.trans (hs c hc)).ne'

/-- `restrictList` picks the values at the subset. -/
theorem restrictList_spec {n : ℕ} (S T : Finset (OutStr n)) (hTS : T ⊆ S) (f : ℕ → ℤ) :
    restrictList (codesOf S) ((codesOf S).map f) (codesOf T) = (codesOf T).map f := by
  refine restrictList_map f (pairwise_codesOf S) (pairwise_codesOf T) fun c hc => ?_
  obtain ⟨w, hw, rfl⟩ := (mem_codesOf T c).mp hc
  exact (mem_codesOf S _).mpr ⟨w, hTS hw, rfl⟩

end ThreeSumApsp.Spec

end
end

section

/-!
# The pruned recursion on lists

`Pruned` (Section 2.4.2) restated on increasing lists of codes: `prunedList`.  The two encodings are
two lists of `10^L` numbers, and a vertex `τ₁ ⋯ τ_k` is given by the position `base` at which its
part of the encodings begins, that is, by the code of `τ₁ ⋯ τ_k` times `10^{L-k}`.  The result is
the list of the values in the order of the list passed.

* **Correctness** (`prunedList_spec`, `prunedList_root`): by induction on the length `n = L - k` of
  the strings passed, as in the proof of Lemma 10.  A child returns the array `C_λ` of step (3) by
  the induction hypothesis.  Step (4), which puts the output together from restrictions of the
  `C_λ`, is a function of its own, `gather`, with its own lemma (`gather_spec`): the slice at `z_ij`
  comes from `C_{P_ij}`, and the slice at `z₀` is the sum of all ten `C_λ`.
* **Work** (`prunedWork_le`): `callSizes` follows the recursion of `prunedList` and lists the
  lengths of the lists passed to its calls.  These are the sizes of the sets passed to the calls of
  `Pruned` (`callSizes_spec`), and Lemma 10 bounds their total.  The work of a call is its own plus
  that of the children that are called (`prunedWork_succ`).
-/

@[expose] public section

namespace ThreeSumApsp.Spec

/-! ## The function -/

/-- Step (4) of `Pruned` on lists.  `l` is the list passed to the call, its strings have length
`n + 1`, and `C t` is the list that the child with digit `t` has returned.  The segment of the
output with first digit `t < 9` (the slice at `z_ij`) is the restriction of `C t`, and the segment
with first digit 9 (the slice at `z₀`) is the sum of the restrictions of all ten `C t`. -/
def gather (n : ℕ) (l : List ℕ) (C : ℕ → List ℤ) : List ℤ :=
  (List.range 9).flatMap (fun t => restrictList (childList n t l) (C t) (sliceList n t l))
    ++ sumLists (sliceList n 9 l).length
      ((List.range 10).map fun t => restrictList (childList n t l) (C t) (sliceList n 9 l))

/-- `Pruned` on lists, steps (1) to (4) of Section 2.4.2: `prunedList EA EB n base l` is the call
that is passed the list `l` of codes of strings of length `n`, at the vertex whose part of the
encodings `EA` and `EB` begins at the position `base`.  A child whose list is empty is not called.
-/
def prunedList (EA EB : List ℤ) : ℕ → ℕ → List ℕ → List ℤ
  | 0, base, l => l.map fun _ => EA.getD base 0 * EB.getD base 0
  | n + 1, base, l => gather n l fun t =>
    if childList n t l = [] then [] else prunedList EA EB n (base + t * 10 ^ n) (childList n t l)

/-! ## The ten terms, in the order of their digits -/

/-- The numbers below 10 are the digits of the terms. -/
private theorem range_ten_eq_map :
    List.range 10
      = (List.finRange 10).map fun k => ((termIdx (termEquiv.symm k) : Fin 10) : ℕ) := by
  have hdigit : ∀ k : Fin 10, termIdx (termEquiv.symm k) = k := termEquiv.apply_symm_apply
  simp only [hdigit]
  exact (List.map_coe_finRange_eq_range (n := 10)).symm

/-- All the terms, as a multiset, in the order of their digits. -/
private theorem univ_term_val :
    (Finset.univ : Finset Term).val = ((List.finRange 10).map termEquiv.symm : List Term) := by
  rw [← Finset.map_univ_equiv termEquiv.symm, Finset.map_val]
  rfl

/-- A sum over the terms is a sum over the digits. -/
private theorem sum_term_eq (f : ℕ → ℤ) :
    ∑ lam : Term, f (termIdx lam) = ((List.range 10).map f).sum := by
  rw [List.sum_map_range, ← Fin.sum_univ_eq_sum_range]
  exact termEquiv.sum_comp fun k : Fin 10 => f k

/-- A concatenation over the digits, as a multiset, is a union over the terms. -/
private theorem flatMap_term_eq {α : Type} (F : ℕ → List α) :
    (((List.range 10).flatMap F : List α) : Multiset α)
      = (Finset.univ : Finset Term).val.bind fun lam => (F (termIdx lam) : Multiset α) := by
  rw [range_ten_eq_map, univ_term_val, Multiset.coe_bind, List.flatMap_map, List.flatMap_map]

/-- A digit below 9 is the digit of a term `P_ij` and of the output variable `z_ij`. -/
private theorem exists_P_of_lt_nine {t : ℕ} (h : t < 9) :
    ∃ i j, termOfNat t = .P i j ∧ ((outIdx (.z i j) : Fin 10) : ℕ) = t := by
  have hdigit := termIdx_termOfNat (t := t) (by omega)
  rcases hlam : termOfNat t with ⟨i, j⟩ | _ <;> rw [hlam] at hdigit
  · -- `P_ij` and `z_ij` have the same digit, by definition.
    exact ⟨i, j, rfl, hdigit⟩
  · rw [termIdx_P0] at hdigit
    omega

/-- `codesOf_childSet` read by digits: the list passed to the child with digit `t` is the list of
the set `S_λ` of the term `λ` with that digit. -/
private theorem childList_codesOf {n t : ℕ} (ht : t < 10) (S : Finset (OutStr (n + 1))) :
    childList n t (codesOf S) = codesOf (childSet S (termOfNat t)) := by
  rw [codesOf_childSet, termIdx_termOfNat ht]

/-! ## Step (4): the output from the arrays of the children -/

/-- A function applied along the list of a set, slice by slice: first the slices at the nine `z_ij`,
then the slice at `z₀`. -/
private theorem map_codesOf_succ {n : ℕ} (S : Finset (OutStr (n + 1))) (F : ℕ → ℤ) :
    (codesOf S).map F
      = (List.range 9).flatMap
          (fun z => (sliceList n z (codesOf S)).map fun c => F (z * 10 ^ n + c))
        ++ (sliceList n 9 (codesOf S)).map fun c => F (9 * 10 ^ n + c) := by
  conv_lhs => rw [← flatMap_sliceList S, List.map_flatMap, List.range_succ, List.flatMap_append,
    List.flatMap_singleton]
  simp only [List.map_map, Function.comp_def]

/-- The restriction of the array of the child with digit `t` to a slice contained in its set. -/
private theorem restrictList_child {n : ℕ} (S : Finset (OutStr (n + 1))) (g : Term → OutStr n → ℤ)
    {C : ℕ → List ℤ} (hC : ∀ t < 10, C t = (codesOf (childSet S (termOfNat t))).map fun c =>
      g (termOfNat t) (decodeO n c))
    {t : ℕ} (ht : t < 10) {z : OutVar} (hz : sliceSet S z ⊆ childSet S (termOfNat t)) :
    restrictList (childList n t (codesOf S)) (C t) (sliceList n (outIdx z) (codesOf S))
      = (sliceList n (outIdx z) (codesOf S)).map fun c => g (termOfNat t) (decodeO n c) := by
  rw [hC t ht, ← codesOf_sliceSet, childList_codesOf ht, restrictList_spec _ _ hz]

/-- What step (4) returns.  If the child with digit `t` has returned the list `C t` of the array
`g λ` on `S_λ`, then `gather` returns the list, on `S`, of any array `F` with
`F[z_ij w'] = g P_ij [w']` and `F[z₀ w'] = ∑_λ g λ [w']` for the strings of `S`. -/
theorem gather_spec {n : ℕ} (S : Finset (OutStr (n + 1))) (g : Term → OutStr n → ℤ)
    {C : ℕ → List ℤ} (hC : ∀ t < 10, C t = (codesOf (childSet S (termOfNat t))).map fun c =>
      g (termOfNat t) (decodeO n c))
    (F : OutStr (n + 1) → ℤ)
    (hF : ∀ i j, ∀ w' ∈ sliceSet S (.z i j), F (Fin.cons (.z i j) w') = g (.P i j) w')
    (hF₀ : ∀ w' ∈ sliceSet S .z0, F (Fin.cons .z0 w') = ∑ lam, g lam w') :
    gather n (codesOf S) C = (codesOf S).map fun c => F (decodeO (n + 1) c) := by
  rw [gather, map_codesOf_succ]
  refine congrArg₂ (· ++ ·) (List.flatMap_congr fun t ht => ?_) ?_
  · -- The slice at `z_ij` is the restriction of `C_{P_ij}`.
    obtain ⟨i, j, hlam, rfl⟩ := exists_P_of_lt_nine (List.mem_range.mp ht)
    have hsub : sliceSet S (.z i j) ⊆ childSet S (termOfNat (outIdx (.z i j) : Fin 10)) :=
      hlam ▸ sliceSet_subset_childSet S ((Term.contributes_z_iff _ i j).mpr rfl)
    rw [restrictList_child S g hC (Fin.isLt _) hsub, ← codesOf_sliceSet]
    refine List.map_congr_left fun c hc => ?_
    obtain ⟨w', hw', rfl⟩ := (mem_codesOf _ c).mp hc
    rw [decodeO_cons, hF i j w' hw', decodeO_codeO, hlam]
  · -- The slice at `z₀` is the sum of the restrictions of all the `C_λ`.
    have hpick : ∀ t ∈ List.range 10,
        restrictList (childList n t (codesOf S)) (C t) (sliceList n 9 (codesOf S))
          = (sliceList n 9 (codesOf S)).map fun c => g (termOfNat t) (decodeO n c) := fun t ht =>
      restrictList_child S g hC (List.mem_range.mp ht) (z := .z0)
        (sliceSet_subset_childSet S (Term.contributes_z0 _))
    rw [List.map_congr_left hpick, sumLists_map, ← outIdx_z0, ← codesOf_sliceSet]
    refine List.map_congr_left fun c hc => ?_
    obtain ⟨w', hw', rfl⟩ := (mem_codesOf _ c).mp hc
    rw [decodeO_cons, hF₀ w' hw', decodeO_codeO, ← sum_term_eq fun t => g (termOfNat t) w']
    simp only [termOfNat_termIdx]

/-! ## Correctness -/

/-- The part of an encoding below the child with digit `t` begins `t · 10^n` places further on. -/
private theorem getD_sliceAt {E : List ℤ} {n base t : ℕ} (ht : t < 10) {enc : Leaf (n + 1) → ℤ}
    (h : ∀ τ, E.getD (base + codeT τ) 0 = enc τ) (τ : Leaf n) :
    E.getD (base + t * 10 ^ n + codeT τ) 0 = sliceAt enc (termOfNat t) τ := by
  rw [sliceAt, ← h, codeT_cons, termIdx_termOfNat ht, Nat.add_assoc]

/-- `prunedList` computes `Pruned`, at any vertex: if the parts of `EA` and `EB` that begin at the
position `base` hold the encodings `encA` and `encB` below the vertex, then on the list of a set `S`
it returns the values of `Pruned(S)` in the order of the list. -/
theorem prunedList_spec (EA EB : List ℤ) {n : ℕ} (base : ℕ) (encA encB : Leaf n → ℤ)
    (hA : ∀ τ, EA.getD (base + codeT τ) 0 = encA τ) (hB : ∀ τ, EB.getD (base + codeT τ) 0 = encB τ)
    (S : Finset (OutStr n)) :
    prunedList EA EB n base (codesOf S)
      = (codesOf S).map fun c => Pruned n encA encB S (decodeO n c) := by
  induction n generalizing base with
  | zero =>
    -- Step (1): at a leaf, the product of the two encoded numbers.  The code of the empty string
    -- is 0, so they stand at the position `base`.
    refine List.map_congr_left fun c hc => ?_
    obtain ⟨w, hw, rfl⟩ := (mem_codesOf S c).mp hc
    have hA₀ : EA.getD base 0 = encA Fin.elim0 := hA Fin.elim0
    have hB₀ : EB.getD base 0 = encB Fin.elim0 := hB Fin.elim0
    rw [decodeO_codeO, hA₀, hB₀]
    exact (if_pos hw).symm
  | succ n ih =>
    -- Step (3): the child with digit `t` returns the array `C_λ`, or is not called.
    have hC : ∀ t < 10, (if childList n t (codesOf S) = [] then []
          else prunedList EA EB n (base + t * 10 ^ n) (childList n t (codesOf S)))
        = (codesOf (childSet S (termOfNat t))).map fun c =>
          Pruned.childResult encA encB S (termOfNat t) (decodeO n c) := by
      intro t ht
      rw [childList_codesOf ht]
      split_ifs with hnil
      · rw [hnil, List.map_nil]
      · have hne : (childSet S (termOfNat t)).Nonempty :=
          Finset.nonempty_iff_ne_empty.mpr fun he => hnil ((codesOf_eq_nil _).mpr he)
        rw [ih _ _ _ (getD_sliceAt ht hA) (getD_sliceAt ht hB), Pruned.childResult, if_pos hne]
    -- Step (4): the entry of `Pruned` at `z_ij w'` is `C_{P_ij}[w']`, and at `z₀ w'` it is
    -- `∑_λ C_λ[w']`.
    refine gather_spec S _ hC _ (fun i j w' hw' => ?_) fun w' hw' => ?_
    all_goals
      rw [Pruned_succ, restrictTo, if_pos ((mem_sliceSet _ _ _).mp hw')]
      rfl

/-- `prunedList` at the root: with the lists of the two full encodings and `base = 0`. -/
theorem prunedList_root {L : ℕ} (encA encB : Leaf L → ℤ) (U : Finset (OutStr L)) :
    prunedList (arrT encA) (arrT encB) L 0 (codesOf U)
      = (codesOf U).map fun c => Pruned L encA encB U (decodeO L c) :=
  prunedList_spec _ _ 0 encA encB (fun τ => by rw [Nat.zero_add, getD_arrT])
    (fun τ => by rw [Nat.zero_add, getD_arrT]) U

/-! ## The calls and their work -/

/-- The lengths of the lists passed to all the calls that `prunedList` makes, this one included: the
same recursion as `prunedList`, with the same test for an empty list. -/
def callSizes : ℕ → List ℕ → List ℕ
  | 0, l => [l.length]
  | n + 1, l =>
    l.length :: (List.range 10).flatMap fun t =>
      if childList n t l = [] then [] else callSizes n (childList n t l)

/-- The lengths that `callSizes` lists are the sizes of the sets passed to the calls of `Pruned`. -/
theorem callSizes_spec {n : ℕ} (encA encB : Leaf n → ℤ) (S : Finset (OutStr n)) :
    (callSizes n (codesOf S) : Multiset ℕ)
      = (Pruned.calls n encA encB S).map fun c => c.passed.2.card := by
  induction n with
  | zero =>
    simp only [callSizes, Pruned.calls, Pruned.run, length_codesOf]
    rfl
  | succ n ih =>
    rw [callSizes, Pruned.calls_succ, Multiset.map_cons, ← Multiset.cons_coe, length_codesOf,
      flatMap_term_eq, Multiset.map_bind]
    refine congrArg (Multiset.cons _) (Multiset.bind_congr fun lam _ => ?_)
    rw [← codesOf_childSet, Multiset.map_map, Pruned.childCalls]
    -- Seen from the parent, a call of the child `λ` has `λ` before its vertex, and the same set.
    by_cases hne : (childSet S lam).Nonempty
    · rw [if_neg (mt (codesOf_eq_nil _).mp hne.ne_empty), if_pos hne, ih]
      rfl
    · rw [if_pos ((codesOf_eq_nil _).mpr (Finset.not_nonempty_iff_eq_empty.mp hne)), if_neg hne]
      rfl

/-- The total length of the lists passed is the total size of Lemma 10. -/
private theorem sum_callSizes {L : ℕ} (encA encB : Leaf L → ℤ) (U : Finset (OutStr L)) :
    (callSizes L (codesOf U)).sum = Pruned.totalSize encA encB U := by
  rw [Pruned.totalSize, ← callSizes_spec encA encB U, Multiset.sum_coe]

/-- The work of all the calls of `prunedList`, if a call that receives a list of length `s` does
`s + 1` units of work (Section 2.4.4: "each of its steps handles each string of S a constant number
of times"; here a string is one number). -/
def prunedWork (n : ℕ) (l : List ℕ) : ℕ := ((callSizes n l).map fun s => s + 1).sum

/-- The work of a call and of its children. -/
theorem prunedWork_succ (n : ℕ) (l : List ℕ) :
    prunedWork (n + 1) l = (l.length + 1) + ((List.range 10).map fun t =>
      if childList n t l = [] then 0 else prunedWork n (childList n t l)).sum := by
  rw [prunedWork, callSizes, List.map_cons, List.sum_cons, List.map_flatMap, List.flatMap_def,
    List.sum_flatten, List.map_map]
  congr 2
  refine List.map_congr_left fun t _ => ?_
  rw [Function.comp_apply]
  split_ifs <;> rfl

/-- Every call receives a nonempty list, if the first one does. -/
private theorem callSizes_pos : ∀ (n : ℕ) (l : List ℕ), l ≠ [] → ∀ s ∈ callSizes n l, 1 ≤ s
  | 0, l, hl, s, hs => by
    obtain rfl : s = l.length := by simpa [callSizes] using hs
    exact List.length_pos_iff.mpr hl
  | n + 1, l, hl, s, hs => by
    rw [callSizes, List.mem_cons, List.mem_flatMap] at hs
    rcases hs with rfl | ⟨t, -, hs⟩
    · exact List.length_pos_iff.mpr hl
    · split_ifs at hs with hnil
      · exact absurd hs List.not_mem_nil
      · exact callSizes_pos n _ hnil s hs

/-- Section 2.4.4: "By Lemma 10, the total number of operations per leaf of Leaves(W_T) is thus
O(L²)"; with one number for each string it is `O(L)`: the work of `Pruned(U)` is at most
`2 (L + 1) |Leaves(U)|`. -/
theorem prunedWork_le {L : ℕ} (U : Finset (OutStr L)) (hU : U.Nonempty) :
    prunedWork L (codesOf U) ≤ 2 * ((L + 1) * (Leaves U).card) := by
  -- The work is the total length of the lists plus the number of calls, and no list is empty.
  have hwork : prunedWork L (codesOf U)
      = (callSizes L (codesOf U)).sum + (callSizes L (codesOf U)).length := by
    simp [prunedWork, List.sum_map_add]
  have hcalls := List.length_le_sum_of_one_le _
    (callSizes_pos L (codesOf U) (mt (codesOf_eq_nil U).mp hU.ne_empty))
  -- Lemma 10, with any two arrays on the leaves: the calls do not depend on the numbers.
  have hsize := Lemma10.total_size (fun _ => 0) (fun _ => 0) U
  rw [← sum_callSizes] at hsize
  omega

end ThreeSumApsp.Spec

end
end

section

/-!
# Cubes, leaves and output strings as lists of digits (Sections 4.2 and 4.3)

A term has the digit P_ij ↦ 3(i - 1) + (j - 1), P₀ ↦ 9, and an output variable the digit
z_ij ↦ 3(i - 1) + (j - 1), z₀ ↦ 9.  A symbol of a cube that is a term keeps the digit of the term,
and the star has the digit 10.  A cube, a leaf or an output string is handled as the list of its L
digits, level 1 first: `digitsC` for cubes, `digitsT` for strings of terms (leaves), `digitsO` for
output strings.  This file translates the notions of Sections 4.2 and 4.3 into operations on such
lists:

* the inner set of an output string η (the paper's w) is the positions of its digit 9, the stars of
  π are the positions of 10, the symbols P₀ of τ the positions of 9, and their numbers are counts
  (`card_innerSetO`, `card_starLevels`, `card_P0Levels`);
* "replacing its e lowest symbols P₀ […] by stars" is `starFirst` (`digitsC_starLowest`);
* "replacing its stars with P₀" is `starsToNines` (`digitsT_starsToP0`);
* "the highest level at which π has a star" is `lastStar` (`lastStar_digitsC`), and π[ℓ ← λ] is
  `List.set` (`digitsC_replace`);
* the dynamic program of Lemma 29 is `dpValueD` (`dpValueD_digitsC`): the product `leafProduct` for
  a list without stars, and the step `sumAtLastStar`; `storedD` is what it computes for a box, at
  the number of stars of the box.
-/

@[expose] public section

namespace ThreeSumApsp.Spec

/-! ## Cubes, leaves and output strings -/

/-- The digit of a symbol of a cube: a term keeps its digit, the star has 10. -/
def cubeIdx : CubeSymbol → Fin 11
  | .term lam => ⟨termIdx lam, by have := (termIdx lam).isLt; omega⟩
  | .star => 10

/-- The symbol with a given digit. -/
def cubeOfIdx (k : Fin 11) : CubeSymbol :=
  if h : (k : ℕ) < 10 then .term (termOfIdx ⟨k, h⟩) else .star

/-- The symbols of cubes and their digits. -/
def cubeEquiv : CubeSymbol ≃ Fin 11 where
  toFun := cubeIdx
  invFun := cubeOfIdx
  left_inv := by
    intro s
    cases s with
    | term lam =>
      cases lam with
      | P i j => fin_cases i <;> fin_cases j <;> rfl
      | P0 => rfl
    | star => rfl
  right_inv := by
    intro k
    fin_cases k <;> rfl

/-- The digits of a cube, level 1 first. -/
def digitsC {L : ℕ} (π : Cube L) : List ℕ := digitsStr cubeEquiv π
/-- The digits of a leaf, level 1 first. -/
def digitsT {L : ℕ} (τ : Leaf L) : List ℕ := digitsStr termEquiv τ
/-- The digits of an output string, level 1 first. -/
def digitsO {L : ℕ} (η : OutStr L) : List ℕ := digitsStr outEquiv η

section

variable {L : ℕ} (π : Cube L) (τ : Leaf L) (η : OutStr L)

theorem length_digitsC : (digitsC π).length = L := length_digitsStr _ π
theorem length_digitsT : (digitsT τ).length = L := length_digitsStr _ τ
theorem length_digitsO : (digitsO η).length = L := length_digitsStr _ η

theorem digitsC_lt : ∀ d ∈ digitsC π, d < 11 := digitsStr_lt _ π
theorem digitsT_lt : ∀ d ∈ digitsT τ, d < 10 := digitsStr_lt _ τ
theorem digitsO_lt : ∀ d ∈ digitsO η, d < 10 := digitsStr_lt _ η

private theorem getD_digitsC (ℓ : Fin L) : (digitsC π).getD ℓ 0 = cubeIdx (π ℓ) :=
  getD_digitsStr _ π ℓ
theorem getD_digitsT (ℓ : Fin L) : (digitsT τ).getD ℓ 0 = termIdx (τ ℓ) := getD_digitsStr _ τ ℓ
theorem getD_digitsO (ℓ : Fin L) : (digitsO η).getD ℓ 0 = outIdx (η ℓ) := getD_digitsStr _ η ℓ

/-- A list with L members and the right digit at every level is the list of digits of the cube. -/
theorem digitsC_eq_of_getD {l : List ℕ} (hl : l.length = L)
    (h : ∀ ℓ : Fin L, l.getD ℓ 0 = cubeIdx (π ℓ)) : digitsC π = l :=
  digitsStr_eq_of_getD cubeEquiv π hl h

theorem ofDigitList_digitsT : ofDigitList 10 (digitsT τ) = codeT τ := ofDigitList_digitsStr _ τ
theorem ofDigitList_digitsO : ofDigitList 10 (digitsO η) = codeO η := ofDigitList_digitsStr _ η

end

theorem digitsC_injective (L : ℕ) : Function.Injective (digitsC : Cube L → List ℕ) :=
  digitsStr_injective _
theorem digitsT_injective (L : ℕ) : Function.Injective (digitsT : Leaf L → List ℕ) :=
  digitsStr_injective _

/-- Every list of L digits below 10 is the list of digits of a leaf. -/
theorem exists_digitsT {L : ℕ} (l : List ℕ) (hl : l.length = L) (hd : ∀ d ∈ l, d < 10) :
    ∃ τ : Leaf L, digitsT τ = l := exists_digitsStr _ l hl hd

/-! ## The levels of a symbol are the positions of its digit -/

/-- The number of stars in a list of digits: the star has the digit 10. -/
abbrev starCount (l : List ℕ) : ℕ := l.count 10

private theorem cubeIdx_star : (cubeIdx .star : ℕ) = 10 := rfl

theorem cubeIdx_term (lam : Term) : (cubeIdx (.term lam) : ℕ) = termIdx lam := rfl

/-- The star is the only symbol with the digit 10. -/
private theorem cubeIdx_eq_ten (s : CubeSymbol) : (cubeIdx s : ℕ) = 10 ↔ s = .star := by
  cases s with
  | term lam =>
    have := (termIdx lam).isLt
    simp only [cubeIdx, reduceCtorEq, iff_false]
    omega
  | star => simp [cubeIdx]

/-- P₀ is the only term with the digit 9. -/
theorem termIdx_eq_nine (lam : Term) : (termIdx lam : ℕ) = 9 ↔ lam = .P0 := by
  cases lam with
  | P i j =>
    simp only [termIdx, reduceCtorEq, iff_false]
    omega
  | P0 => simp [termIdx]

section

variable {L : ℕ} (π : Cube L) (τ : Leaf L) (η : OutStr L)

/-- The levels of the inner set are the positions of the digit 9. -/
theorem getD_digitsO_eq_nine (ℓ : Fin L) : (digitsO η).getD ℓ 0 = 9 ↔ ℓ ∈ innerSetO η := by
  rw [getD_digitsO, innerSetO, Finset.mem_filter_univ, outVar_isInner_iff]

/-- A statement on all positions of the digit 9 is a statement on all levels of the inner set. -/
theorem forall_nine_digitsO (P : ℕ → Prop) :
    (∀ j, (digitsO η).getD j 0 = 9 → P j) ↔ ∀ ℓ ∈ innerSetO η, P ℓ :=
  (forall_getD_digitsStr outEquiv η (by norm_num) P).trans <| forall_congr' fun ℓ => by
    rw [← getD_digitsO_eq_nine, getD_digitsO]
    rfl

/-- A statement on all positions of the digit 10 is a statement on all levels with a star. -/
private theorem forall_ten_digitsC (P : ℕ → Prop) :
    (∀ j, (digitsC π).getD j 0 = 10 → P j) ↔ ∀ ℓ ∈ Cube.starLevels π, P ℓ :=
  (forall_getD_digitsStr cubeEquiv π (by norm_num) P).trans <| forall_congr' fun ℓ => by
    rw [Cube.starLevels, Finset.mem_filter_univ, ← cubeIdx_eq_ten]
    rfl

/-- The size of the inner set is the number of digits 9. -/
theorem card_innerSetO : (innerSetO η).card = (digitsO η).count 9 := by
  rw [digitsO, digitsStr, List.count_ofFn]
  exact congrArg Finset.card (Finset.filter_congr fun ℓ _ => outVar_isInner_iff (η ℓ))

/-- The number of stars is the number of digits 10. -/
theorem card_starLevels : (Cube.starLevels π).card = starCount (digitsC π) := by
  rw [starCount, digitsC, digitsStr, List.count_ofFn]
  exact congrArg Finset.card (Finset.filter_congr fun ℓ _ => (cubeIdx_eq_ten (π ℓ)).symm)

/-- The number of symbols P₀ is the number of digits 9. -/
theorem card_P0Levels : (P0Levels τ).card = (digitsT τ).count 9 := by
  rw [digitsT, digitsStr, List.count_ofFn]
  exact congrArg Finset.card (Finset.filter_congr fun ℓ _ => (termIdx_eq_nine (τ ℓ)).symm)

end

/-! ## The lowest symbols P₀ turned into stars -/

/-- The first e digits 9 turned into 10 (Section 4.2: "replacing its e lowest symbols P₀ […] by
stars"). -/
def starFirst : ℕ → List ℕ → List ℕ
  | 0, l => l
  | _ + 1, [] => []
  | e + 1, d :: l => if d = 9 then 10 :: starFirst e l else d :: starFirst (e + 1) l

theorem starFirst_zero (l : List ℕ) : starFirst 0 l = l := by
  cases l <;> rfl

theorem length_starFirst (e : ℕ) (l : List ℕ) : (starFirst e l).length = l.length := by
  fun_induction starFirst e l <;> simp_all

/-- The digits of `starFirst e l`: a digit 9 with fewer than e digits 9 before it becomes 10. -/
theorem getD_starFirst (e : ℕ) (l : List ℕ) (i : ℕ) :
    (starFirst e l).getD i 0
      = if l.getD i 0 = 9 ∧ (l.take i).count 9 < e then 10 else l.getD i 0 := by
  fun_induction starFirst e l generalizing i <;> cases i <;> simp_all

/-- Replacing the e lowest symbols P₀ of a leaf by stars is `starFirst e` on its digits. -/
theorem digitsC_starLowest {L : ℕ} (e : ℕ) (τ : Leaf L) :
    digitsC (starLowest e τ) = starFirst e (digitsT τ) := by
  refine digitsC_eq_of_getD _ (by rw [length_starFirst, length_digitsT]) fun ℓ => ?_
  have hcount : ((digitsT τ).take ℓ).count 9 = ((P0Levels τ).filter fun ℓ' => ℓ' < ℓ).card := by
    rw [digitsT, digitsStr, List.count_take_ofFn]
    refine congrArg Finset.card (Finset.ext fun ℓ' => ?_)
    rw [Finset.mem_filter_univ, Finset.mem_filter, P0Levels, Finset.mem_filter_univ, Fin.lt_def,
      and_comm]
    exact and_congr_left' (termIdx_eq_nine (τ ℓ'))
  have hmem : ℓ ∈ lowest e (P0Levels τ) ↔
      (digitsT τ).getD ℓ 0 = 9 ∧ ((digitsT τ).take ℓ).count 9 < e := by
    rw [hcount, getD_digitsT, termIdx_eq_nine, lowest, Finset.mem_filter, P0Levels,
      Finset.mem_filter_univ]
  rw [getD_starFirst, starLowest, Cube.starAt]
  by_cases hc : ℓ ∈ lowest e (P0Levels τ)
  · rw [if_pos hc, if_pos (hmem.mp hc), cubeIdx_star]
  · rw [if_neg hc, if_neg fun h => hc (hmem.mpr h), getD_digitsT, cubeIdx_term]

/-! ## Stars turned into P₀, and a symbol replaced by a term -/

/-- Stars turned into P₀ (proof of Lemma 29). -/
def starsToNines (l : List ℕ) : List ℕ := l.map fun d => if d = 10 then 9 else d

/-- A list without the digit 10 is not changed. -/
theorem starsToNines_of_notMem {s : List ℕ} (h : 10 ∉ s) : starsToNines s = s := by
  rw [starsToNines]
  conv_rhs => rw [← List.map_id s]
  exact List.map_congr_left fun d hd => if_neg fun h' : d = 10 => h (h' ▸ hd)

/-- Turning the stars back into nines undoes `starFirst`. -/
theorem starsToNines_starFirst (e : ℕ) {l : List ℕ} (h : 10 ∉ l) :
    starsToNines (starFirst e l) = l := by
  fun_induction starFirst e l with
  | case1 l => exact starsToNines_of_notMem h
  | case2 => rfl
  | case3 e l ih => simp_all [starsToNines]
  | case4 e d l hd ih =>
    rw [starsToNines, List.map_cons, if_neg fun h10 : d = 10 => h (h10 ▸ List.mem_cons_self)]
    exact congrArg (d :: ·) (ih fun h' => h (List.mem_cons_of_mem _ h'))

/-- Replacing the stars of a cube with P₀ is `starsToNines` on its digits. -/
private theorem digitsT_starsToP0 {L : ℕ} (π : Cube L) :
    digitsT (Cube.starsToP0 π) = starsToNines (digitsC π) := by
  rw [digitsT, starsToNines, digitsC, digitsStr, digitsStr, List.map_ofFn]
  refine congrArg List.ofFn (funext fun ℓ => ?_)
  simp only [Cube.starsToP0, Function.comp]
  cases π ℓ with
  | term lam => exact (if_neg (Nat.ne_of_lt (termIdx lam).isLt)).symm
  | star => rfl

/-- π[ℓ ← λ] (the proof of Lemma 29) on digits: the digit at position ℓ is set to the digit of λ. -/
theorem digitsC_replace {L : ℕ} (π : Cube L) (ℓ : Fin L) (lam : Term) :
    digitsC (Cube.replace π ℓ lam) = (digitsC π).set ℓ (termIdx lam) := by
  refine digitsC_eq_of_getD _ (by rw [List.length_set, length_digitsC]) fun i => ?_
  rw [Cube.replace, List.getD_eq_getElem?_getD]
  by_cases h : i = ℓ
  · rw [h, Function.update_self, List.getElem?_set_self (by rw [length_digitsC]; exact ℓ.isLt),
      cubeIdx_term, Option.getD_some]
  · rw [Function.update_of_ne h, List.getElem?_set_ne fun hℓi => h (Fin.ext hℓi.symm),
      ← List.getD_eq_getElem?_getD, getD_digitsC]

/-! ## The highest star -/

/-- The position of the last digit 10, if there is one (proof of Lemma 29: "the highest level at
which π has a star"). -/
def lastStar : List ℕ → Option ℕ
  | [] => none
  | d :: l =>
    match lastStar l with
    | some p => some (p + 1)
    | none => if d = 10 then some 0 else none

/-- `lastStar` finds nothing exactly if the digit 10 does not occur. -/
private theorem lastStar_eq_none_iff (l : List ℕ) : lastStar l = none ↔ ∀ j, l.getD j 0 ≠ 10 := by
  induction l with
  | nil => simp [lastStar]
  | cons d l ih =>
    rw [← Nat.and_forall_add_one, lastStar]
    simp only [List.getD_cons_zero, List.getD_cons_succ, ← ih]
    cases lastStar l <;> simp

/-- `lastStar` finds the last position of the digit 10. -/
theorem lastStar_eq_some_iff (l : List ℕ) (p : ℕ) :
    lastStar l = some p ↔ l.getD p 0 = 10 ∧ ∀ j, p < j → l.getD j 0 ≠ 10 := by
  induction l generalizing p with
  | nil => simp [lastStar]
  | cons d l ih =>
    rw [← Nat.and_forall_add_one, lastStar]
    cases p with
    | zero =>
      simp only [List.getD_cons_zero, List.getD_cons_succ, lt_irrefl, false_imp_iff, true_and,
        Nat.zero_lt_succ, forall_true_left, ← lastStar_eq_none_iff]
      cases lastStar l <;> simp
    | succ p =>
      simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.not_lt_zero, false_imp_iff,
        true_and, Nat.add_lt_add_iff_right, ← ih]
      cases lastStar l <;> simp

/-- On the digits of a cube with a star, `lastStar` finds the highest level at which it has a
star. -/
theorem lastStar_digitsC {L : ℕ} (π : Cube L) (h : (Cube.starLevels π).Nonempty) :
    lastStar (digitsC π) = some ((Cube.starLevels π).max' h : ℕ) := by
  have hmax := (forall_ten_digitsC π fun j => ¬ ((Cube.starLevels π).max' h : ℕ) < j).mpr
    fun ℓ hℓ => not_lt.mpr (Fin.le_def.mp (Finset.le_max' _ _ hℓ))
  refine (lastStar_eq_some_iff _ _).mpr ⟨?_, fun j hj h10 => hmax j h10 hj⟩
  rw [getD_digitsC, cubeIdx_eq_ten]
  simpa [Cube.starLevels] using Finset.max'_mem _ h

/-- `lastStar` finds nothing exactly if the cube has no star. -/
private theorem lastStar_digitsC_eq_none_iff {L : ℕ} (π : Cube L) :
    lastStar (digitsC π) = none ↔ Cube.starLevels π = ∅ := by
  rw [lastStar_eq_none_iff, Finset.eq_empty_iff_forall_notMem]
  exact forall_ten_digitsC π fun _ => False

/-! ## The dynamic program of Lemma 29 on digits -/

/-- The product of the two numbers that the encodings have for the leaf with the digits l; the
encodings are arrays indexed by the codes of the leaves. -/
def leafProduct (encA encB : List ℤ) (l : List ℕ) : ℤ :=
  encA.getD (ofDigitList 10 l) 0 * encB.getD (ofDigitList 10 l) 0

/-- The values val(π[ℓ ← λ]) for the ten terms λ, in the order of their digits; l is the list of
digits of π, and p is the position ℓ. -/
def tenValues (val : List ℕ → ℤ) (l : List ℕ) (p : ℕ) : List ℤ :=
  (List.range 10).map fun d => val (l.set p d)

/-- The step of the dynamic program of Lemma 29: the sum ∑_λ val(π[ℓ ← λ]), where ℓ is "the highest
level at which π has a star".  For a list without a star it is 0. -/
def sumAtLastStar (val : List ℕ → ℤ) (l : List ℕ) : ℤ :=
  match lastStar l with
  | some p => (tenValues val l p).sum
  | none => 0

/-- The step of the dynamic program uses only the ten values that it adds up. -/
theorem sumAtLastStar_congr {val val' : List ℕ → ℤ} {l : List ℕ} {p : ℕ} (hp : lastStar l = some p)
    (h : ∀ d < 10, val (l.set p d) = val' (l.set p d)) :
    sumAtLastStar val l = sumAtLastStar val' l := by
  rw [sumAtLastStar, sumAtLastStar, hp]
  exact congrArg List.sum (List.map_congr_left fun d hd => h d (List.mem_range.mp hd))

/-- The dynamic program of Lemma 29 on lists of digits; e is the number of stars. -/
def dpValueD (encA encB : List ℤ) : ℕ → List ℕ → ℤ
  | 0, l => leafProduct encA encB (starsToNines l)
  | e + 1, l => sumAtLastStar (dpValueD encA encB e) l

/-- The value that is stored for the box l: what the dynamic program of Lemma 29 computes for it, at
its number of stars. -/
def storedD (encA encB : List ℤ) (l : List ℕ) : ℤ := dpValueD encA encB (starCount l) l

/-- On the arrays of two encodings, the product at the digits of a leaf is the product of its two
numbers. -/
theorem leafProduct_digitsT {L : ℕ} (encA encB : Leaf L → ℤ) (τ : Leaf L) :
    leafProduct (arrT encA) (arrT encB) (digitsT τ) = encA τ * encB τ := by
  rw [leafProduct, ofDigitList_digitsT, getD_arrT, getD_arrT]

/-- The dynamic program on digits, run on the arrays of the two encodings, is the dynamic program
of Lemma 29. -/
theorem dpValueD_digitsC {L : ℕ} (encA encB : Leaf L → ℤ) (e : ℕ) (π : Cube L) :
    dpValueD (arrT encA) (arrT encB) e (digitsC π) = dpValue encA encB e π := by
  induction e generalizing π with
  | zero => rw [dpValueD, dpValue, ← digitsT_starsToP0, leafProduct_digitsT]
  | succ e ih =>
    rw [dpValueD, dpValue, sumAtLastStar]
    by_cases h : (Cube.starLevels π).Nonempty
    · rw [dif_pos h, lastStar_digitsC π h]
      -- a star is found: the sum of ten values
      simp only [tenValues]
      rw [List.sum_map_range, ← Fin.sum_univ_eq_sum_range, ← termEquiv.sum_comp]
      refine Finset.sum_congr rfl fun lam _ => ?_
      rw [← ih, digitsC_replace]
      rfl
    · rw [dif_neg h, (lastStar_digitsC_eq_none_iff π).mpr (Finset.not_nonempty_iff_eq_empty.mp h)]

end ThreeSumApsp.Spec

end
end

section

/-!
# What a query reads (proof of Theorem 30, "Query")

The output string, which the paper calls w, is η as a string of variables and w as the list of its
digits; the levels of its inner set Q are the positions of the digit 9.  w is also the list of
digits of the private leaf of η, and `scatter w s` replaces its m nines by a string s of m digits:
the paper's "forming its leaf or its box from the private leaf".  A query adds up the products at
the leaves of order below t contributing to η, and the stored values of the boxes of η (steps (2)
and (3) of the query in Section 4.3).

* `lowList`: the strings with at least m - t + 1 nines give the leaves of order below t ("Each of
  these leaves is obtained from the private leaf of w, which has P₀ at every level of Q, by picking
  fewer than t of those levels and replacing P₀ with one of the nine other terms at each of them");
* `boxesOf`: the strings with exactly m - t nines give the leaves of order exactly t, and `starRun`
  turns the leading nines into stars.  This is the second description of the boxes of w in
  Section 4.2: "For such a leaf, consider the lowest level of Q at which it chooses a term other
  than P₀, and replace its P₀ by a star at every lower level of Q (or at every level of Q, if
  t = 0).  The result is a box of w, and each box of w arises exactly once in this way".  On cubes
  the result is `starBelow`, and the members of the list are exactly the strings of the cubes
  `starBelow η τ` for these leaves τ (`mem_boxesOf_iff`; no other proof rests on this statement).
  In the first description the nines are the levels of V, and the leading nines those of F_V, which
  "is the longest initial segment of Q contained in V".  `starRunIf` is `starRun` as a pass over the
  string with one flag.

The results are `sum_lowList` and `sum_boxesOf` (a sum over one of the lists is the sum over the set
of the paper) and `sum_queryTerms_storedD` (the numbers that a query adds up have the sum of the
query of the paper). Each list is compared with its set by counting
(`List.sum_map_eq_sum_of_length_eq_card`):
1. The list has no repetitions: `scatter w` is injective on strings of m digits, and `starRun` can
   be undone (`lowList_nodup`, `boxesOf_nodup`).
2. Each member is the list of digits of a member of the set.  `scatter w s` is a leaf τ contributing
   to η with as many symbols P₀ as s has nines (`exists_leaf_scatter`).  With at least m - t + 1
   nines its order is below t (`exists_of_mem_lowList`).  With exactly m - t nines its order is t.
   The cube `starBelow η τ` has the digits of τ with stars at the levels of F_Z, where Z, the set
   of the levels of Q at which τ chooses P₀, is the nines of s.  `Unreached` is the formula for F_Z
   read on digits (`unreached_iff_mem_FV`); it holds exactly at the leading nines of s
   (`getD_scatter_starRun`), so the cube has the digits `scatter w (starRun s)`
   (`digitsC_starBelow`, `exists_leaf_of_mem_boxesOf`), and it is a box of η (`starBelow_mem`,
   `exists_of_mem_boxesOf`).
3. The lists have ∑_{d<t} α_d and α_t members (`length_lowList`, `length_boxesOf`), and so have the
   sets, by the last line of Lemma 28 (`lemma_28_counts`).
-/

@[expose] public section

namespace ThreeSumApsp.Spec

/-- The list w with its digits 9 replaced, from the left, by the digits of s. -/
def scatter : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | x :: w, [] => x :: w
  | x :: w, d :: s => if x = 9 then d :: scatter w s else x :: scatter w (d :: s)

/-- The leaves of order below t contributing to the output string with the digits w, in
lexicographic order: at the m levels of Q they have at least m - t + 1 digits 9. -/
def lowList (m t : ℕ) (w : List ℕ) : List (List ℕ) := (nineStrs m (m - t + 1) m).map (scatter w)

/-- The leading digits 9 turned into 10: F_V "is the longest initial segment of Q contained in V"
(Section 4.2). -/
def starRun : List ℕ → List ℕ
  | [] => []
  | d :: l => if d = 9 then 10 :: starRun l else d :: l

/-- The boxes of the output string with the digits w.  "There is another way to describe the boxes
of w, in terms of the leaves of order exactly t contributing to w.  For such a leaf, consider the
lowest level of Q at which it chooses a term other than P₀, and replace its P₀ by a star at every
lower level of Q (or at every level of Q, if t = 0)" (Section 4.2).  Such a leaf has at the m levels
of Q a string with exactly m - t digits 9, and the leading ones are turned into stars
(`mem_boxesOf_iff`). -/
def boxesOf (m t : ℕ) (w : List ℕ) : List (List ℕ) :=
  (nineStrs m (m - t) (m - t)).map fun s => scatter w (starRun s)

/-- The numbers that a query adds up, in the order in which it adds them: the products at the leaves
of `lowList`, read from the two encodings, then the stored values of the boxes of `boxesOf`;
`stored l` is the value stored for the box l. -/
def queryTerms (m t : ℕ) (encA encB : List ℤ) (stored : List ℕ → ℤ) (w : List ℕ) : List ℤ :=
  (lowList m t w).map (leafProduct encA encB) ++ (boxesOf m t w).map stored

/-! ## Putting a string at the positions of the nines -/

private theorem scatter_nil_right (w : List ℕ) : scatter w [] = w := by
  cases w <;> rfl

/-- A digit other than 9 is kept. -/
theorem scatter_cons_of_ne {x : ℕ} (hx : x ≠ 9) (w s : List ℕ) :
    scatter (x :: w) s = x :: scatter w s := by
  cases s with
  | nil => rw [scatter_nil_right, scatter_nil_right]
  | cons d s => simp [scatter, hx]

/-- A digit 9 is replaced by the next digit of the string. -/
theorem scatter_nine_cons (w : List ℕ) (d : ℕ) (s : List ℕ) :
    scatter (9 :: w) (d :: s) = d :: scatter w s := by
  simp [scatter]

/-- The string has the length of w. -/
theorem length_scatter (w s : List ℕ) : (scatter w s).length = w.length := by
  fun_induction scatter w s <;> simp_all

/-- Every digit of `scatter w s` is a digit of w or of s. -/
theorem mem_of_mem_scatter {w s : List ℕ} {d : ℕ} (h : d ∈ scatter w s) :
    d ∈ w ∨ d ∈ s := by
  fun_induction scatter w s <;> grind

/-- At a position where w has no 9, its digit is kept. -/
private theorem getD_scatter_of_ne (w s : List ℕ) (i : ℕ) (h : w.getD i 0 ≠ 9) :
    (scatter w s).getD i 0 = w.getD i 0 := by
  fun_induction scatter w s generalizing i <;> cases i <;> simp_all

/-- `scatter w s` has as many nines as s. -/
theorem count_nine_scatter (w s : List ℕ) (hs : s.length = w.count 9) :
    (scatter w s).count 9 = s.count 9 := by
  fun_induction scatter w s <;> grind

/-- Strings of the right length are determined by what `scatter w` makes of them. -/
private theorem scatter_inj (w s s' : List ℕ) (hs : s.length = w.count 9)
    (hs' : s'.length = w.count 9) (h : scatter w s = scatter w s') : s = s' := by
  fun_induction scatter w s generalizing s' <;> cases s' <;> grind [scatter]

/-! ## The leading nines turned into stars -/

private theorem length_starRun (s : List ℕ) : (starRun s).length = s.length := by
  fun_induction starRun s <;> simp_all

/-- Turning the stars back into nines undoes `starRun`. -/
private theorem starsToNines_starRun {s : List ℕ} (h : 10 ∉ s) : starsToNines (starRun s) = s := by
  fun_induction starRun s with
  | case1 => rfl
  | case2 l ih => simp_all [starsToNines]
  | case3 d l hd => exact starsToNines_of_notMem h

/-- `starRun` continued on the rest of a string that is read digit by digit: flag says that all the
digits read so far were nines, so the run of stars goes on; otherwise the rest is kept. -/
def starRunIf (flag : Bool) (s : List ℕ) : List ℕ := if flag then starRun s else s

/-- A digit other than 9 ends the run. -/
theorem starRunIf_cons_of_ne {d : ℕ} (hd : d ≠ 9) (flag : Bool) (s : List ℕ) :
    starRunIf flag (d :: s) = d :: starRunIf false s := by
  cases flag <;> simp [starRunIf, starRun, hd]

/-- A digit 9 becomes a star while the run goes on, and the run goes on. -/
theorem starRunIf_nine_cons (flag : Bool) (s : List ℕ) :
    starRunIf flag (9 :: s) = (if flag then 10 else 9) :: starRunIf flag s := by
  cases flag <;> simp [starRunIf, starRun]

/-- Position i is one of "the levels that we have not reached" (F_V, Section 4.2).  Here w is the
list of digits of the output string, so its nines are the levels of Q, and u is the list of digits
of a leaf, whose nines among them are the levels of V: i is a level of Q below every level of Q ∖ V.
-/
private def Unreached (w u : List ℕ) (i : ℕ) : Prop :=
  w.getD i 0 = 9 ∧ ∀ j, w.getD j 0 = 9 → u.getD j 0 ≠ 9 → i < j

/-- The first position is not reached if it is a level of V. -/
private theorem unreached_cons_zero (x y : ℕ) (w u : List ℕ) :
    Unreached (x :: w) (y :: u) 0 ↔ x = 9 ∧ y = 9 := by
  rw [Unreached, ← Nat.and_forall_add_one]
  simp only [List.getD_cons_zero, lt_irrefl, Nat.zero_lt_succ, implies_true, and_true]
  tauto

/-- A later position is not reached if the first position is no level of Q ∖ V and the position is
not reached in the rest. -/
private theorem unreached_cons_succ (x y : ℕ) (w u : List ℕ) (i : ℕ) :
    Unreached (x :: w) (y :: u) (i + 1) ↔ (x = 9 → y = 9) ∧ Unreached w u i := by
  rw [Unreached, Unreached, ← Nat.and_forall_add_one]
  simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.not_lt_zero, Nat.add_lt_add_iff_right]
  tauto

/-- Turning the leading nines of s into stars puts stars at the positions given by the formula for
F_V, and changes nothing else. -/
private theorem getD_scatter_starRun (w s : List ℕ) (hs : s.length = w.count 9) (i : ℕ) :
    (Unreached w (scatter w s) i → (scatter w (starRun s)).getD i 0 = 10) ∧
      (¬ Unreached w (scatter w s) i →
        (scatter w (starRun s)).getD i 0 = (scatter w s).getD i 0) := by
  induction w generalizing s i with
  | nil => simp [scatter, Unreached]
  | cons x w ih =>
    by_cases hx : x = 9
    · subst hx
      rw [List.count_cons_self] at hs
      obtain ⟨d, s, rfl⟩ := List.exists_cons_of_length_eq_add_one hs
      by_cases hd : d = 9
      · subst hd
        rw [starRun, if_pos rfl, scatter_nine_cons, scatter_nine_cons]
        cases i with
        | zero => simp [unreached_cons_zero]
        | succ i => simpa [unreached_cons_succ] using ih s (by simpa using hs) i
      · rw [starRun, if_neg hd, scatter_nine_cons]
        exact ⟨fun h => absurd (h.2 0 rfl hd) (Nat.not_lt_zero i), fun _ => rfl⟩
    · rw [List.count_cons_of_ne hx] at hs
      rw [scatter_cons_of_ne hx, scatter_cons_of_ne hx]
      cases i with
      | zero => simp [unreached_cons_zero, hx]
      | succ i => simpa [unreached_cons_succ, hx] using ih s hs i

/-! ## The leaves of order below t -/

section

variable {L m t : ℕ} {η : OutStr L}

/-- The output string has m nines. -/
private theorem count_nine_digitsO (hη : (innerSetO η).card = m) :
    (digitsO η).count 9 = m := by
  rw [← card_innerSetO, hη]

/-- A string of digits below 10, put at the levels of Q, gives a leaf contributing to η that
chooses P₀ as often as the string has a nine. -/
private theorem exists_leaf_scatter {s : List ℕ} (hlen : s.length = (digitsO η).count 9)
    (hdig : ∀ d ∈ s, d < 10) :
    ∃ τ : Leaf L, digitsT τ = scatter (digitsO η) s ∧ Leaf.Contributes τ η ∧
      (P0Levels τ).card = s.count 9 := by
  obtain ⟨τ, hτ⟩ := exists_digitsT (L := L) (scatter (digitsO η) s)
    (by rw [length_scatter, length_digitsO])
    fun d hd => (mem_of_mem_scatter hd).elim (digitsO_lt η d) (hdig d)
  refine ⟨τ, hτ, fun ℓ => ?_, ?_⟩
  · rw [contributes_iff, ← getD_digitsO, ← getD_digitsT, hτ]
    by_cases h9 : (digitsO η).getD ℓ 0 = 9
    · exact Or.inl h9
    · exact Or.inr (getD_scatter_of_ne _ _ _ h9)
  · rw [card_P0Levels, hτ, count_nine_scatter _ _ hlen]

/-- Every member of the list is the list of digits of a leaf of order below t contributing to η. -/
theorem exists_of_mem_lowList (hη : (innerSetO η).card = m) (l : List ℕ)
    (h : l ∈ lowList m t (digitsO η)) : ∃ τ ∈ lowLeaves m t η, digitsT τ = l := by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
  obtain ⟨hlen, hdig, hlo, -⟩ := (mem_nineStrs s).mp hs
  obtain ⟨τ, hτ, hcontr, hcard⟩ :=
    exists_leaf_scatter (hlen.trans (count_nine_digitsO hη).symm) hdig
  refine ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcontr, ?_⟩, hτ⟩
  -- the order is m minus the number of nines, of which there are at least m - t + 1 (hlo)
  rw [order, hcard]
  omega

private theorem lowList_nodup (hη : (innerSetO η).card = m) : (lowList m t (digitsO η)).Nodup := by
  have hcount := count_nine_digitsO hη
  exact (nineStrs_nodup _ _ _).map_on fun s hs s' hs' h => scatter_inj _ s s'
    (by rw [length_of_mem_nineStrs hs, hcount]) (by rw [length_of_mem_nineStrs hs', hcount]) h

/-- There are ∑_{d < t} α_d such leaves. -/
theorem length_lowList (ht : t ≤ m) (w : List ℕ) :
    (lowList m t w).length = ∑ d ∈ Finset.range t, alpha m d := by
  rw [lowList, List.length_map, length_nineStrs]
  -- a string with f nines gives a leaf of order d = m - f: reflect the sum
  refine Finset.sum_nbij' (fun f => m - f) (fun d => m - d) ?_ ?_ ?_ ?_
    fun f hf => by rw [alpha, Nat.choose_symm (Finset.mem_Icc.mp hf).2]
  all_goals
    simp only [Finset.mem_Icc, Finset.mem_range]
    intro a ha
    omega

/-- **The first sum of a query**: a sum over the list is the sum over the leaves of order below t
contributing to η. -/
theorem sum_lowList (ht : t ≤ m) (hη : (innerSetO η).card = m) (F : List ℕ → ℤ) :
    ((lowList m t (digitsO η)).map F).sum = ∑ τ ∈ lowLeaves m t η, F (digitsT τ) :=
  List.sum_map_eq_sum_of_length_eq_card _ (lowList_nodup hη) _ digitsT (digitsT_injective L)
    (exists_of_mem_lowList hη)
    ((length_lowList ht _).trans (lemma_28_counts m t ht η hη).1.symm) F

/-! ## The boxes -/

/-- The formula for F_V on digits is the formula of the paper, for V = Z. -/
private theorem unreached_iff_mem_FV (τ : Leaf L) (ℓ : Fin L) :
    Unreached (digitsO η) (digitsT τ) ℓ ↔ ℓ ∈ FV (innerSetO η) (Zof (innerSetO η) τ) := by
  rw [Unreached, getD_digitsO_eq_nine, FV, Finset.mem_filter,
    forall_nine_digitsO η fun j => (digitsT τ).getD j 0 ≠ 9 → (ℓ : ℕ) < j]
  refine and_congr_right fun _ => ⟨fun h ℓ' hℓ' => ?_, fun h ℓ' hℓ' h9 => ?_⟩
  · obtain ⟨hQ, hZ⟩ := Finset.mem_sdiff.mp hℓ'
    refine h ℓ' hQ fun h9 => hZ (Finset.mem_filter.mpr ⟨hQ, ?_⟩)
    rwa [getD_digitsT, termIdx_eq_nine] at h9
  · refine h ℓ' (Finset.mem_sdiff.mpr ⟨hℓ', fun hZ => h9 ?_⟩)
    rw [getD_digitsT, termIdx_eq_nine]
    exact (Finset.mem_filter.mp hZ).2

/-- The cube of the second description of the boxes (Section 4.2): its digits are those of the leaf,
with the leading nines of the string at the levels of Q turned into stars. -/
private theorem digitsC_starBelow {τ : Leaf L} {s : List ℕ} (hs : s.length = (digitsO η).count 9)
    (hτ : digitsT τ = scatter (digitsO η) s) :
    digitsC (starBelow η τ) = scatter (digitsO η) (starRun s) := by
  refine digitsC_eq_of_getD _ (by rw [length_scatter, length_digitsO]) fun ℓ => ?_
  obtain ⟨hstar, hterm⟩ := getD_scatter_starRun (digitsO η) s hs ℓ
  rw [← hτ, unreached_iff_mem_FV] at hstar hterm
  rw [starBelow, Cube.starAt]
  split_ifs with h
  · exact hstar h
  · rw [hterm h, getD_digitsT, cubeIdx_term]

/-- Every member of the list arises, as in the second description of the boxes, from a leaf of order
exactly t contributing to η. -/
private theorem exists_leaf_of_mem_boxesOf (ht : t ≤ m) (hη : (innerSetO η).card = m) (l : List ℕ)
    (h : l ∈ boxesOf m t (digitsO η)) :
    ∃ τ : Leaf L, (Leaf.Contributes τ η ∧ order m τ = t) ∧ digitsC (starBelow η τ) = l := by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
  obtain ⟨hlen, hdig, hlo, hhi⟩ := (mem_nineStrs s).mp hs
  have hlen' : s.length = (digitsO η).count 9 := hlen.trans (count_nine_digitsO hη).symm
  obtain ⟨τ, hτ, hcontr, hcard⟩ := exists_leaf_scatter hlen' hdig
  refine ⟨τ, ⟨hcontr, ?_⟩, digitsC_starBelow hlen' hτ⟩
  -- exactly m - t nines (hlo, hhi): the order is t
  rw [order, hcard]
  omega

/-- Every member of the list is the list of digits of a box of η: "The result is a box of w". -/
theorem exists_of_mem_boxesOf (ht : t ≤ m) (hη : (innerSetO η).card = m) (l : List ℕ)
    (h : l ∈ boxesOf m t (digitsO η)) : ∃ π ∈ (Vsets m t η).biUnion (BV η), digitsC π = l := by
  obtain ⟨τ, ⟨hcontr, hord⟩, hl⟩ := exists_leaf_of_mem_boxesOf ht hη l h
  exact ⟨starBelow η τ, starBelow_mem hcontr hord, hl⟩

private theorem boxesOf_nodup (hη : (innerSetO η).card = m) : (boxesOf m t (digitsO η)).Nodup := by
  have hcount := count_nine_digitsO hη
  refine (nineStrs_nodup _ _ _).map_on fun s hs s' hs' h => ?_
  have hrun := scatter_inj _ (starRun s) (starRun s')
    (by rw [length_starRun, length_of_mem_nineStrs hs, hcount])
    (by rw [length_starRun, length_of_mem_nineStrs hs', hcount]) h
  rw [← starsToNines_starRun (ten_notMem_of_mem_nineStrs hs), hrun,
    starsToNines_starRun (ten_notMem_of_mem_nineStrs hs')]

/-- "This means that w has exactly α_t boxes." -/
theorem length_boxesOf (ht : t ≤ m) (w : List ℕ) : (boxesOf m t w).length = alpha m t := by
  rw [boxesOf, List.length_map, length_nineStrs, Finset.Icc_self, Finset.sum_singleton, alpha,
    Nat.choose_symm ht, Nat.sub_sub_self ht]

/-- **The list is the second description of the boxes** (Section 4.2): its members are exactly the
strings of the cubes obtained from the leaves τ of order exactly t contributing to η by replacing P₀
"by a star at every lower level of Q". -/
theorem mem_boxesOf_iff (ht : t ≤ m) (hη : (innerSetO η).card = m) (l : List ℕ) :
    l ∈ boxesOf m t (digitsO η) ↔
      ∃ τ : Leaf L, (Leaf.Contributes τ η ∧ order m τ = t) ∧ digitsC (starBelow η τ) = l := by
  classical
  have hinj : Function.Injective fun τ : Leaf L => digitsC (starBelow η τ) := fun τ σ h => by
    rw [← starsToP0_starBelow η τ, digitsC_injective L h, starsToP0_starBelow]
  have himage := List.toFinset_eq_image_of_length_eq_card _ (boxesOf_nodup hη)
    (Finset.univ.filter fun τ : Leaf L => Leaf.Contributes τ η ∧ order m τ = t) _ hinj
    (fun l hl => by simpa using exists_leaf_of_mem_boxesOf ht hη l hl)
    ((length_boxesOf ht _).trans (sec2_card_contributing_of_order η hη t).symm)
  rw [← List.mem_toFinset, himage]
  simp

/-- **The second sum of a query**: a sum over the list is the sum over the boxes of η. -/
theorem sum_boxesOf (ht : t ≤ m) (hη : (innerSetO η).card = m) (F : List ℕ → ℤ) :
    ((boxesOf m t (digitsO η)).map F).sum = ∑ π ∈ (Vsets m t η).biUnion (BV η), F (digitsC π) :=
  List.sum_map_eq_sum_of_length_eq_card _ (boxesOf_nodup hη) _ digitsC (digitsC_injective L)
    (exists_of_mem_boxesOf ht hη)
    ((length_boxesOf ht _).trans (lemma_28_counts m t ht η hη).2.2.symm) F

end

/-! ## The query -/

/-- With the values of the dynamic program for the boxes, the numbers that a query adds up have the
sum of the query of the proof of Theorem 30. -/
theorem sum_queryTerms_storedD {L m t : ℕ} (ht : t ≤ m) (encA encB : Leaf L → ℤ) {η : OutStr L}
    (hη : (innerSetO η).card = m) :
    (queryTerms m t (arrT encA) (arrT encB) (storedD (arrT encA) (arrT encB)) (digitsO η)).sum
      = queryValue m t encA encB η := by
  rw [queryTerms, List.sum_append, queryValue, sum_lowList ht hη, sum_boxesOf ht hη,
    Finset.sum_biUnion (BV_pairwiseDisjoint η _)]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun τ _ => leafProduct_digitsT encA encB τ)
    (Finset.sum_congr rfl fun V hV => Finset.sum_congr rfl fun π hπ => ?_)
  rw [storedD, dpValueD_digitsC, card_starLevels]

end ThreeSumApsp.Spec

end
end

section

/-!
# The boxes with e stars, as a list (proof of Lemma 29)

"A box in which f of the symbols are P₀ or stars is obtained from a leaf of order m - f (namely the
leaf we get by replacing its stars with P₀) by turning the e lowest symbols P₀ of that leaf into
stars, for some e ≤ f."  So the boxes with exactly e stars are the leaves with between e and m - t
symbols P₀, with the first e digits 9 turned into 10: this is `starBoxes`.

The list contains exactly the boxes with e stars (`mem_starBoxes`, `exists_of_mem_starBoxes`), each
of them once (`starBoxes_nodup`), so it has as many members as there are such boxes
(`length_starBoxes`), and all lists together have as many members as there are boxes
(`sum_length_starBoxes`).

The lists are the order of work of Lemma 29: "We compute the values of the boxes in increasing order
of their number of stars", "Generating the boxes with e stars and inserting them into the trie".
All of them go into the trie of the tile.  The number of stars can be read off a box
(`starCount_of_mem_starBoxes`), so boxes from different lists are different strings, and a string
is a box exactly if it is in the list for its number of stars (`isBoxDigits_digitsC`).  There are
boxes with e stars only for e ≤ m - t (`le_of_mem_starBoxes`).  Replacing the highest star of a box
with e + 1 stars by a term gives a box with e stars (`exists_lastStar_of_mem_starBoxes`).
-/

@[expose] public section

namespace ThreeSumApsp.Spec

/-- The boxes with e stars, as lists of digits. -/
def starBoxes (L m t e : ℕ) : List (List ℕ) := (nineStrs L e (m - t)).map (starFirst e)

theorem length_starBoxes_eq_length_nineStrs (L m t e : ℕ) :
    (starBoxes L m t e).length = (nineStrs L e (m - t)).length :=
  List.length_map _

/-- Box number i comes from leaf number i. -/
theorem starFirst_mem_starBoxes {L m t e i : ℕ} (hi : i < (nineStrs L e (m - t)).length) :
    starFirst e (nineStrs L e (m - t))[i] ∈ starBoxes L m t e :=
  List.mem_map.2 ⟨_, List.getElem_mem hi, rfl⟩

/-- A member of the list comes from a leaf with between e and m - t symbols P₀. -/
private theorem exists_leaf_of_mem_starBoxes {L m t e : ℕ} {l : List ℕ}
    (h : l ∈ starBoxes L m t e) :
    ∃ τ : Leaf L, e ≤ (P0Levels τ).card ∧ (P0Levels τ).card ≤ m - t ∧
      digitsC (starLowest e τ) = l := by
  obtain ⟨l', hl', rfl⟩ := List.mem_map.1 h
  obtain ⟨hlen, hdig, hlo, hhi⟩ := (mem_nineStrs l').1 hl'
  obtain ⟨τ, rfl⟩ := exists_digitsT (L := L) l' hlen hdig
  exact ⟨τ, by rwa [card_P0Levels], by rwa [card_P0Levels], digitsC_starLowest e τ⟩

/-- The list contains exactly the boxes with e stars. -/
theorem mem_starBoxes {L : ℕ} (m t e : ℕ) (π : Cube L) :
    digitsC π ∈ starBoxes L m t e ↔ π ∈ boxesWithStars L m t e := by
  rw [mem_boxesWithStars]
  constructor
  · intro h
    obtain ⟨τ, hlo, hhi, hτ⟩ := exists_leaf_of_mem_starBoxes h
    obtain rfl : π = starLowest e τ := digitsC_injective L hτ.symm
    refine ⟨isBox_starLowest m t e τ hhi, ?_⟩
    rw [starLevels_starLowest, card_lowest]
    omega
  · rintro ⟨hbox, he⟩
    have hπ := eq_starLowest_starsToP0 π hbox.2
    have hcard := card_P0Levels_starsToP0 π
    rw [he] at hπ
    refine List.mem_map.2 ⟨digitsT (Cube.starsToP0 π),
      (mem_nineStrs _).2 ⟨length_digitsT _, digitsT_lt _, ?_, ?_⟩, ?_⟩
    · rw [← card_P0Levels]
      omega
    · rw [← card_P0Levels, hcard]
      exact hbox.1
    · rw [← digitsC_starLowest, ← hπ]

/-- Every member of the list is a cube. -/
theorem exists_of_mem_starBoxes {L m t e : ℕ} (l : List ℕ) (h : l ∈ starBoxes L m t e) :
    ∃ π : Cube L, digitsC π = l := by
  obtain ⟨τ, -, -, hτ⟩ := exists_leaf_of_mem_starBoxes h
  exact ⟨_, hτ⟩

/-- The number of stars can be read off a member of the list: the star is a symbol of its own, the
digit 10.  So boxes with different numbers of stars are different strings. -/
theorem starCount_of_mem_starBoxes {L m t e : ℕ} {l : List ℕ} (h : l ∈ starBoxes L m t e) :
    starCount l = e := by
  obtain ⟨π, rfl⟩ := exists_of_mem_starBoxes l h
  rw [← card_starLevels]
  exact (mem_boxesWithStars.1 ((mem_starBoxes m t e π).1 h)).2

/-- The string l is a box: it is in the list of the boxes with its number of stars. -/
abbrev IsBoxDigits (L m t : ℕ) (l : List ℕ) : Prop := l ∈ starBoxes L m t (starCount l)

theorem isBoxDigits_of_mem_starBoxes {L m t e : ℕ} {l : List ℕ} (h : l ∈ starBoxes L m t e) :
    IsBoxDigits L m t l := by
  rwa [IsBoxDigits, starCount_of_mem_starBoxes h]

/-- A string of symbols is in the list of the boxes with its number of stars exactly if it is a
box. -/
theorem isBoxDigits_digitsC {L : ℕ} (m t : ℕ) (π : Cube L) :
    IsBoxDigits L m t (digitsC π) ↔ π ∈ boxes L m t := by
  rw [IsBoxDigits, ← card_starLevels, mem_starBoxes, mem_boxesWithStars, mem_boxes]
  exact and_iff_left rfl

/-- There are boxes with e stars only for e ≤ m - t. -/
theorem le_of_mem_starBoxes {L m t e : ℕ} {l : List ℕ} (h : l ∈ starBoxes L m t e) : e ≤ m - t := by
  obtain ⟨τ, hlo, hhi, -⟩ := exists_leaf_of_mem_starBoxes h
  exact hlo.trans hhi

/-- The members of the lists are strings of L digits below 11. -/
theorem starBoxes_digits {L m t e : ℕ} {l : List ℕ} (h : l ∈ starBoxes L m t e) :
    l.length = L ∧ ∀ d ∈ l, d < 11 := by
  obtain ⟨π, rfl⟩ := exists_of_mem_starBoxes l h
  exact ⟨length_digitsC π, digitsC_lt π⟩

/-- Replacing the highest star of a box with e + 1 stars by a term gives a box with e stars (proof
of Lemma 29). -/
theorem exists_lastStar_of_mem_starBoxes {L m t e : ℕ} {l : List ℕ}
    (h : l ∈ starBoxes L m t (e + 1)) :
    ∃ p, lastStar l = some p ∧ ∀ d < 10, l.set p d ∈ starBoxes L m t e := by
  obtain ⟨π, rfl⟩ := exists_of_mem_starBoxes l h
  have hπ : π ∈ boxesWithStars L m t (e + 1) := (mem_starBoxes m t (e + 1) π).mp h
  have hcard : (Cube.starLevels π).card = e + 1 := (Finset.mem_filter.mp hπ).2
  have hne : (Cube.starLevels π).Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨_, lastStar_digitsC π hne, fun d hd => ?_⟩
  have hsplit := lemma_29_split hπ hne (termEquiv.symm ⟨d, hd⟩)
  rw [← mem_starBoxes, digitsC_replace] at hsplit
  have hidx : ((termIdx (termEquiv.symm ⟨d, hd⟩) : Fin 10) : ℕ) = d :=
    congrArg Fin.val (termEquiv.apply_symm_apply ⟨d, hd⟩)
  rwa [hidx] at hsplit

/-- No box occurs twice in the list: turning the stars back into nines gives the leaf. -/
theorem starBoxes_nodup (L m t e : ℕ) : (starBoxes L m t e).Nodup := by
  refine (nineStrs_nodup _ _ _).map_on fun x hx y hy h => ?_
  rw [← starsToNines_starFirst e (ten_notMem_of_mem_nineStrs hx), h,
    starsToNines_starFirst e (ten_notMem_of_mem_nineStrs hy)]

/-- The list has as many members as there are boxes with e stars. -/
theorem length_starBoxes (L m t e : ℕ) :
    (starBoxes L m t e).length = (boxesWithStars L m t e).card := by
  classical
  have himage : (boxesWithStars L m t e).image digitsC = (starBoxes L m t e).toFinset := by
    ext l
    rw [Finset.mem_image, List.mem_toFinset]
    constructor
    · rintro ⟨π, hπ, rfl⟩
      exact (mem_starBoxes m t e π).2 hπ
    · intro hl
      obtain ⟨π, rfl⟩ := exists_of_mem_starBoxes l hl
      exact ⟨π, (mem_starBoxes m t e π).1 hl, rfl⟩
  rw [← List.toFinset_card_of_nodup (starBoxes_nodup L m t e), ← himage,
    Finset.card_image_of_injective _ (digitsC_injective L)]

/-- All lists together have as many members as there are boxes (Lemma 29). -/
theorem sum_length_starBoxes (L m t : ℕ) :
    ((List.range (m - t + 1)).map fun e => (starBoxes L m t e).length).sum
      = (boxes L m t).card := by
  have hfibres : (boxes L m t).card = ∑ e ∈ Finset.range (m - t + 1),
      ((boxes L m t).filter fun π => (Cube.starLevels π).card = e).card := by
    refine Finset.card_eq_sum_card_fiberwise fun π hπ => ?_
    have := (mem_boxes.1 (Finset.mem_coe.1 hπ)).1
    simp only [Finset.coe_range, Set.mem_Iio]
    omega
  rw [List.sum_map_range, hfibres]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [length_starBoxes]
  refine congrArg Finset.card (Finset.ext fun π => ?_)
  rw [mem_boxesWithStars, Finset.mem_filter, mem_boxes]

end ThreeSumApsp.Spec

end
end

section

/-!
# The trie of a tile, and the tries of all tiles (Lemma 29)

"Given the two encodings of a tile, we can compute the values of all these boxes, and store them in
the trie for that tile, in O(L) time and space per box."  `tileTrie` builds this trie.

"We compute the values of the boxes in increasing order of their number of stars": `fillUpTo` goes
through the boxes with 0, 1, … stars (`starBoxes`), and `fillTrie` inserts the boxes with e stars
with their values (`boxValue`): the value of a box without stars is "the product of its two numbers
in the encodings", the value of a box with stars is computed "with ten lookups in the trie" of the
tile.  `allTries` does this for all tiles, in one array; the number of a trie is the number of its
tile.  The array and the list of the roots form a record `TrieStore`.

What the array holds at a moment is a function from pairs (the number of a trie, a box) to values:
`storedUpTo` in the middle of a tile, `storedAll` between two tiles.
1. One more box is one more entry, the state after all boxes with k stars is the state before the
   first box with k + 1 stars, and a complete tile adds its boxes to `storedAll`
   (`storedUpTo_snoc`, `storedUpTo_succ`, `storedAll_snoc`).
2. Replacing the highest star of a box with e + 1 stars by a term gives a box with e stars
   (`exists_lastStar_of_mem_starBoxes`); so, once the boxes with e stars are stored, the value
   computed for the box is that of the dynamic program (`boxValue_eq`).
3. So the array represents these functions, in the sense of `TrieRep`, after some boxes with e stars
   (`fillTrie_rep`), after all boxes with fewer than k stars (`fillUpTo_rep`) and after some tiles
   (`allTries_rep`).
4. Hence a lookup returns the value of the dynamic program of Lemma 29 (`lookup_allTries`), which is
   the value of the box: the array holds "for every tile, the values of all its boxes"
   (`lookup_allTries_eq_val`).  Every box that a query reads is there (`boxesOf_mem_starBoxes`).
5. Space: "O(L) […] space per box" (`length_tileTrie_le`, `length_allTries_le`).
6. The bottom line, for any list of tiles: the query that reads the values of its boxes from the
   trie of its tile (`trieQuery`) returns `queryValue` (`trieQuery_allTries`), and all its walks
   down the trie are safe (`walkOK_allTries`).  The tiles of the product are `tileList`, and
   `tilesBefore` is its part before a tile.

Two ladders lead from the arrays to the paper.
* A query: `trieQuery` adds up `queryTerms` with the values read from the trie; these are the values
  of the dynamic program (`queryTerms_allTries`), with which the sum is `queryValue` on cubes
  (`sum_queryTerms_storedD`), which is `querySum`, the sum of Lemma 28 (`lemma_29_values`, inside
  `Theorem30.correct`), which is the entry `(X * Y) I J` (`Theorem30.query`).
* The value of a box: `boxValue` reads from the trie; it is `dpValueD` on lists of digits
  (`boxValue_eq`), which is `dpValue` on cubes (`dpValueD_digitsC`), which is `Cube.val`
  (`lemma_29_values`).  `lookup_allTries_eq_val` is the whole ladder; no other proof rests on it.
-/

@[expose] public section

namespace ThreeSumApsp.Spec

/-! ## Building the tries -/

/-- A tile, given by the arrays of its two encodings. -/
structure TileEnc where
  encA : List ℤ
  encB : List ℤ

/-- The tries of some tiles in one array: the array, and the addresses of the roots.  The trie of
tile number i has the root number i. -/
structure TrieStore where
  cells : List ℤ
  roots : List ℕ

namespace TrieStore

/-- The address of the root of trie number i, or 0 if there is no such trie. -/
def root (s : TrieStore) (i : ℕ) : ℕ := s.roots.getD i 0

/-- The value stored for the string l in trie number i. -/
def lookup (s : TrieStore) (i : ℕ) (l : List ℕ) : ℤ := trieLookup s.cells (s.root i) l

/-- The tries hold the entries of f, in the sense of `TrieRep`. -/
def Holds (L lo : ℕ) (s : TrieStore) (f : ℕ × List ℕ → Option ℤ) : Prop :=
  TrieRep L lo s.cells s.root f

/-- A new, empty trie behind the others. -/
def new (s : TrieStore) : TrieStore := ⟨trieNew s.cells, s.roots ++ [s.cells.length]⟩

/-- The new trie has the next number, and its root is at the old end of the array. -/
theorem root_new (s : TrieStore) : s.new.root s.roots.length = s.cells.length := by
  simp [root, new]

/-- A new, empty trie changes no entry. -/
theorem Holds.new {L lo : ℕ} {s : TrieStore} {f : ℕ × List ℕ → Option ℤ} (h : s.Holds L lo f) :
    s.new.Holds L lo f := by
  have hroot : s.new.root = Function.update s.root s.roots.length s.cells.length :=
    List.getD_append_singleton _ _ _
  rw [Holds, hroot]
  exact TrieRep.new h _ (List.getD_eq_default _ _ le_rfl)

end TrieStore

/-- The value of a box l (the paper's π) with e stars, computed from the array T: for e = 0 "the
product of its two numbers in the encodings"; for e ≥ 1 the sum val(π) = ∑_λ val(π[ℓ ← λ]), where ℓ
is "the highest level at which π has a star", computed "with ten lookups in the trie" of the tile,
which has the given root.  The function looks only at whether e = 0. -/
def boxValue (encA encB T : List ℤ) (root : ℕ) : ℕ → List ℕ → ℤ
  | 0, l => leafProduct encA encB (starsToNines l)
  | _ + 1, l => sumAtLastStar (trieLookup T root) l

/-- The value of a box without stars is the product at the leaf with its digits. -/
theorem boxValue_zero (encA encB T : List ℤ) (root : ℕ) {l : List ℕ} (hl : ∀ d ∈ l, d < 10) :
    boxValue encA encB T root 0 l = leafProduct encA encB l := by
  rw [boxValue, starsToNines_of_notMem fun h => absurd (hl 10 h) (lt_irrefl 10)]

/-- "Generating the boxes with e stars and inserting them into the trie": the array after some boxes
with e stars have been inserted into the trie of the tile, which has the given root, each with its
value, computed from the array as it is before the box is inserted. -/
def fillTrie (encA encB : List ℤ) (root e : ℕ) (boxes : List (List ℕ)) (T : List ℤ) : List ℤ :=
  boxes.foldl (fun T l => trieInsert T root l (boxValue encA encB T root e l)) T

/-- "We compute the values of the boxes in increasing order of their number of stars": the array
after the boxes with 0, …, k - 1 stars have been inserted, in this order, into the trie with the
given root. -/
def fillUpTo (encA encB : List ℤ) (L m t root : ℕ) : ℕ → List ℤ → List ℤ
  | 0, T => T
  | k + 1, T => fillTrie encA encB root k (starBoxes L m t k) (fillUpTo encA encB L m t root k T)

/-- The tries s with a new trie that holds the boxes with fewer than k stars. -/
def tileTrieUpTo (encA encB : List ℤ) (L m t : ℕ) (s : TrieStore) (k : ℕ) : TrieStore :=
  { s.new with cells := fillUpTo encA encB L m t s.cells.length k s.new.cells }

/-- Lemma 29: "Given the two encodings of a tile, we can compute the values of all these boxes, and
store them in the trie for that tile".  The trie is added to an array that may hold the tries of
other tiles already: a new root, and then all the boxes, which have at most m - t stars. -/
def tileTrie (encA encB : List ℤ) (L m t : ℕ) (s : TrieStore) : TrieStore :=
  tileTrieUpTo encA encB L m t s (m - t + 1)

/-- The tries of all tiles in one array: the trie of tile number i has the number i.  Cell 0 is left
unused, since the address 0 means: no vertex. -/
def allTries (L m t : ℕ) (tiles : List TileEnc) : TrieStore :=
  tiles.foldl (fun s ab => tileTrie ab.encA ab.encB L m t s) ⟨[0], []⟩

/-- The query of Theorem 30.  For every box of the output string "we look up its value in the trie
of the tile", which has the given root. -/
def trieQuery (m t : ℕ) (encA encB T : List ℤ) (root : ℕ) (w : List ℕ) : ℤ :=
  (queryTerms m t encA encB (trieLookup T root) w).sum

private theorem fillTrie_cons (encA encB : List ℤ) (root e : ℕ) (l : List ℕ)
    (boxes : List (List ℕ)) (T : List ℤ) :
    fillTrie encA encB root e (l :: boxes) T
      = fillTrie encA encB root e boxes (trieInsert T root l (boxValue encA encB T root e l)) := rfl

/-- The trie of one more tile is built on top of the tries of the tiles before it. -/
theorem allTries_snoc (L m t : ℕ) (tiles : List TileEnc) (ab : TileEnc) :
    allTries L m t (tiles ++ [ab]) = tileTrie ab.encA ab.encB L m t (allTries L m t tiles) := by
  simp [allTries, List.foldl_append]

/-- Every box that a query reads is a box of the tile. -/
private theorem boxesOf_mem_starBoxes {L : ℕ} (m t : ℕ) (ht : t ≤ m) (η : OutStr L)
    (hη : (innerSetO η).card = m) (l : List ℕ) (hl : l ∈ boxesOf m t (digitsO η)) :
    IsBoxDigits L m t l := by
  obtain ⟨π, hπ, rfl⟩ := exists_of_mem_boxesOf ht hη l hl
  obtain ⟨V, hV, hπ⟩ := Finset.mem_biUnion.mp hπ
  exact (isBoxDigits_digitsC m t π).mpr (Theorem30.lookup hV hπ)

/-! ## What the tries hold -/

/-- What the tries hold in the middle of tile number i: on top of the entries old, trie number i
holds the boxes with fewer than k stars and the boxes in pre (some boxes with k stars).  The entry
for the key (i, l) is the value `storedD encA encB l` of the dynamic program. -/
def storedUpTo (old : ℕ × List ℕ → Option ℤ) (i : ℕ) (encA encB : List ℤ) (L m t k : ℕ)
    (pre : List (List ℕ)) : ℕ × List ℕ → Option ℤ
  | (n, l) =>
    if n = i ∧ ((starCount l < k ∧ IsBoxDigits L m t l) ∨ l ∈ pre) then
      some (storedD encA encB l)
    else old (n, l)

/-- What the tries of all tiles hold, the third component of the data structure: "for every tile,
the values of all its boxes (the boxes are the same strings in every tile, but their values depend
on the input arrays of the tile)".  Trie number i holds the values of all boxes for tile number i.
The array holds at least these entries (`allTries_rep`, in the sense of `TrieRep`). -/
def storedAll (L m t : ℕ) (tiles : List TileEnc) : ℕ × List ℕ → Option ℤ
  | (n, l) =>
    if IsBoxDigits L m t l then tiles[n]?.map fun ab => storedD ab.encA ab.encB l else none

section

variable {old : ℕ × List ℕ → Option ℤ} {i : ℕ} {encA encB : List ℤ} {L m t : ℕ}

/-- The boxes with fewer than k stars are stored with the values of the dynamic program. -/
theorem storedUpTo_of_lt {k e : ℕ} (pre : List (List ℕ)) {l : List ℕ} (he : e < k)
    (hl : l ∈ starBoxes L m t e) :
    storedUpTo old i encA encB L m t k pre (i, l) = some (dpValueD encA encB e l) := by
  obtain rfl := starCount_of_mem_starBoxes hl
  simp [storedUpTo, storedD, he, hl]

/-- Before the first box, there are the old entries only. -/
private theorem storedUpTo_zero (x : ℕ × List ℕ) (v : ℤ)
    (h : storedUpTo old i encA encB L m t 0 [] x = some v) : old x = some v := by
  simpa [storedUpTo] using h

/-- One more box is one more entry. -/
private theorem storedUpTo_snoc {e : ℕ} (pre : List (List ℕ)) {l : List ℕ}
    (hl : l ∈ starBoxes L m t e) :
    storedUpTo old i encA encB L m t e (pre ++ [l]) =
      Function.update (storedUpTo old i encA encB L m t e pre) (i, l)
        (some (dpValueD encA encB e l)) := by
  funext ⟨n, l'⟩
  by_cases hx : (n, l') = (i, l)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
    simp [storedUpTo, storedD, starCount_of_mem_starBoxes hl]
  · rw [Function.update_of_ne hx]
    have hne : ¬ (n = i ∧ l' = l) := fun ⟨hn, hl'⟩ => hx (by rw [hn, hl'])
    simp only [storedUpTo, List.mem_append, List.mem_singleton]
    -- the two conditions differ only at the key (i, l)
    exact if_congr (by tauto) rfl rfl

/-- The state after all boxes with k stars is the state before the first box with k + 1 stars. -/
private theorem storedUpTo_succ (k : ℕ) :
    storedUpTo old i encA encB L m t (k + 1) [] =
      storedUpTo old i encA encB L m t k (starBoxes L m t k) := by
  funext ⟨n, l⟩
  simp only [storedUpTo, List.not_mem_nil, or_false]
  refine if_congr (and_congr_right fun _ => ?_) rfl rfl
  rw [Nat.lt_succ_iff_lt_or_eq, or_and_right]
  exact or_congr_right
    ⟨fun h => h.1 ▸ h.2, fun h => ⟨starCount_of_mem_starBoxes h, isBoxDigits_of_mem_starBoxes h⟩⟩

end

/-- The boxes of tile number i are stored with the values of its dynamic program. -/
private theorem storedAll_of_mem {L m t : ℕ} {tiles : List TileEnc} {i : ℕ} {ab : TileEnc}
    {l : List ℕ} (hi : tiles[i]? = some ab) (hl : IsBoxDigits L m t l) :
    storedAll L m t tiles (i, l) = some (storedD ab.encA ab.encB l) := by
  simp [storedAll, hl, hi]

/-- One more tile: what is stored then was stored before or belongs to the new tile. -/
private theorem storedAll_snoc {L m t : ℕ} (tiles : List TileEnc) (ab : TileEnc)
    (x : ℕ × List ℕ) (v : ℤ) (h : storedAll L m t (tiles ++ [ab]) x = some v) :
    storedUpTo (storedAll L m t tiles) tiles.length ab.encA ab.encB L m t (m - t + 1) [] x
      = some v := by
  obtain ⟨n, l⟩ := x
  simp only [storedAll] at h
  split_ifs at h with hl
  simp only [storedUpTo]
  rcases Nat.lt_trichotomy n tiles.length with hn | hn | hn
  · -- an older tile
    rw [if_neg (by omega), ← h, List.getElem?_append_left hn]
    exact if_pos hl
  · -- the new tile
    rw [if_pos ⟨hn, Or.inl ⟨Nat.lt_succ_of_le (le_of_mem_starBoxes hl), hl⟩⟩, ← h, hn]
    simp
  · -- there is no such tile
    rw [List.getElem?_eq_none (by simp; omega)] at h
    simp at h

/-! ## The array represents what it should hold -/

section

variable {old : ℕ × List ℕ → Option ℤ} {i : ℕ} {encA encB : List ℤ} {L lo m t e : ℕ}
  {roots : ℕ → ℕ}

/-- With the boxes with fewer stars stored, the value computed for a box is the value of the dynamic
program. -/
private theorem boxValue_eq {T : List ℤ} {pre : List (List ℕ)} {l : List ℕ}
    (h : TrieRep L lo T roots (storedUpTo old i encA encB L m t e pre))
    (hl : l ∈ starBoxes L m t e) : boxValue encA encB T (roots i) e l = dpValueD encA encB e l := by
  cases e with
  | zero => rfl
  | succ e =>
    obtain ⟨p, hp, hset⟩ := exists_lastStar_of_mem_starBoxes hl
    exact sumAtLastStar_congr hp fun d hd => h.lookup i _ (starBoxes_digits (hset d hd)).2 _
      (storedUpTo_of_lt pre (Nat.lt_succ_self e) (hset d hd))

/-- Inserting boxes with e stars into the trie of the tile: if the array represents the state after
the boxes of pre, then after inserting the boxes of rest it represents the state after
pre ++ rest. -/
theorem fillTrie_rep (hi : roots i ≠ 0) (rest pre : List (List ℕ)) (T : List ℤ)
    (hmem : ∀ l ∈ rest, l ∈ starBoxes L m t e)
    (hrep : TrieRep L lo T roots (storedUpTo old i encA encB L m t e pre)) :
    TrieRep L lo (fillTrie encA encB (roots i) e rest T) roots
      (storedUpTo old i encA encB L m t e (pre ++ rest)) := by
  induction rest generalizing pre T with
  | nil => rwa [List.append_nil]
  | cons l rest ih =>
    have hl : l ∈ starBoxes L m t e := hmem l (by simp)
    have hins := hrep.insert i hi l (starBoxes_digits hl).1 (starBoxes_digits hl).2
      (boxValue encA encB T (roots i) e l)
    rw [boxValue_eq hrep hl, ← storedUpTo_snoc pre hl] at hins
    rw [fillTrie_cons, List.append_cons, boxValue_eq hrep hl]
    exact ih (pre ++ [l]) _ (fun x hx => hmem x (by simp [hx])) hins

end

/-- After k rounds the trie of the tile holds the values of the dynamic program for the boxes with
fewer than k stars, and the older entries are kept. -/
theorem fillUpTo_rep {old : ℕ × List ℕ → Option ℤ} (encA encB : List ℤ) {L lo : ℕ} (m t : ℕ)
    (s : TrieStore) (hs : s.Holds L lo old) (k : ℕ) :
    (tileTrieUpTo encA encB L m t s k).Holds L lo
      (storedUpTo old s.roots.length encA encB L m t k []) := by
  induction k with
  | zero => exact hs.new.mono storedUpTo_zero
  | succ k ih =>
    have hfill := fillTrie_rep (roots := s.new.root) (by rw [s.root_new]; exact hs.length_pos.ne')
      (starBoxes L m t k) [] _ (fun _ hl => hl) ih
    rw [storedUpTo_succ]
    rwa [s.root_new] at hfill

section

variable (L m t : ℕ)

/-- There is one root for each tile. -/
theorem length_roots_allTries (tiles : List TileEnc) :
    (allTries L m t tiles).roots.length = tiles.length := by
  induction tiles using List.reverseRecOn with
  | nil => rfl
  | append_singleton tiles ab ih =>
    rw [allTries_snoc, List.length_append, List.length_singleton, ← ih]
    exact List.length_append

/-- The tries of all tiles hold the values of the dynamic programs of the tiles. -/
theorem allTries_rep (tiles : List TileEnc) :
    (allTries L m t tiles).Holds L 1 (storedAll L m t tiles) := by
  induction tiles using List.reverseRecOn with
  | nil => exact (TrieRep.empty L [0] (by simp)).mono fun x v hx => by simp [storedAll] at hx
  | append_singleton tiles ab ih =>
    have h := fillUpTo_rep ab.encA ab.encB m t _ ih (m - t + 1)
    rw [length_roots_allTries] at h
    rw [allTries_snoc]
    exact h.mono (storedAll_snoc tiles ab)

variable {L m t} {tiles : List TileEnc} {i : ℕ}

/-- Looking up a box of tile number i. -/
theorem lookup_allTries {ab : TileEnc} (hi : tiles[i]? = some ab) {l : List ℕ}
    (hl : IsBoxDigits L m t l) : (allTries L m t tiles).lookup i l = storedD ab.encA ab.encB l :=
  (allTries_rep L m t tiles).lookup i l (starBoxes_digits hl).2 _ (storedAll_of_mem hi hl)

/-- **Lemma 29**, and the third component of the data structure: "for every tile, the values of all
its boxes".  The trie of tile number i, which is given by the encodings of its two input arrays a
and b, holds for every box its value. -/
theorem lookup_allTries_eq_val (a : LeftStr L → ℤ) (b : RightStr L → ℤ)
    (hi : tiles[i]? = some ⟨arrT (encodingL a), arrT (encodingR b)⟩) {π : Cube L}
    (hπ : π ∈ boxes L m t) : (allTries L m t tiles).lookup i (digitsC π) = Cube.val a b π := by
  rw [lookup_allTries hi ((isBoxDigits_digitsC m t π).mpr hπ), storedD, dpValueD_digitsC,
    ← card_starLevels, dpValue_card_starLevels a b hπ]

end

/-! ## Space -/

section

variable (encA encB : List ℤ)

/-- Inserting boxes "adds at most L vertices per box". -/
theorem length_fillTrie_le (root e L : ℕ) (boxes : List (List ℕ))
    (hb : ∀ l ∈ boxes, l.length = L) (T : List ℤ) :
    (fillTrie encA encB root e boxes T).length ≤ T.length + 11 * L * boxes.length := by
  induction boxes generalizing T with
  | nil => exact le_rfl
  | cons l boxes ih =>
    have hrest := ih (fun x hx => hb x (by simp [hx]))
      (trieInsert T root l (boxValue encA encB T root e l))
    have hins := length_trieInsert_le T root l (boxValue encA encB T root e l)
    rw [hb l (by simp)] at hins
    rw [fillTrie_cons, List.length_cons, Nat.mul_add_one]
    omega

variable (L m t : ℕ)

/-- The boxes with fewer than k stars take at most 11 L n cells, where n is their number. -/
theorem length_fillUpTo_le_sum (root k : ℕ) (T : List ℤ) :
    (fillUpTo encA encB L m t root k T).length
      ≤ T.length + 11 * L * ((List.range k).map fun e => (starBoxes L m t e).length).sum := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [fillUpTo, List.sum_range_succ, Nat.mul_add (11 * L)]
    have hfill := length_fillTrie_le encA encB root k L (starBoxes L m t k)
      (fun l hl => (starBoxes_digits hl).1) (fillUpTo encA encB L m t root k T)
    omega

/-- Lemma 29, space: "O(L) […] space per box"; eleven cells more for the root. -/
theorem length_tileTrie_le (s : TrieStore) :
    (tileTrie encA encB L m t s).cells.length
      ≤ s.cells.length + 11 * (1 + L * (boxes L m t).card) := by
  have h := length_fillUpTo_le_sum encA encB L m t s.cells.length (m - t + 1) (trieNew s.cells)
  rw [sum_length_starBoxes, Nat.mul_assoc, length_trieNew] at h
  exact h.trans (by omega)

/-- All tiles together: cell 0, and for each tile the space of Lemma 29. -/
theorem length_allTries_le (tiles : List TileEnc) :
    (allTries L m t tiles).cells.length
      ≤ 1 + tiles.length * (11 * (1 + L * (boxes L m t).card)) := by
  induction tiles using List.reverseRecOn with
  | nil => simp [allTries]
  | append_singleton tiles ab ih =>
    rw [allTries_snoc]
    refine (length_tileTrie_le _ _ L m t _).trans ?_
    rw [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]
    omega

end

/-! ## The list of all tiles -/

section

variable {L : ℕ} (nB : ℕ) (encA encB : ℕ → Leaf L → ℤ)

/-- The tiles in row-major order, each given by the arrays of its two encodings: tile (β, β') has
the number β nB + β'. -/
def tileList : List TileEnc :=
  (List.range nB).flatMap fun β => (List.range nB).map fun β' => ⟨arrT (encA β), arrT (encB β')⟩

/-- There are nB² tiles. -/
theorem length_tileList : (tileList nB encA encB).length = nB * nB :=
  List.length_flatMap_range nB _ fun _ _ => by simp

/-- Tile (β, β') has the number β nB + β'. -/
theorem getElem?_tileList {β β' : ℕ} (hβ : β < nB) (hβ' : β' < nB) :
    (tileList nB encA encB)[β * nB + β']? = some ⟨arrT (encA β), arrT (encB β')⟩ := by
  have hlt : β * nB + β' < (tileList nB encA encB).length :=
    (Nat.mul_add_lt_mul hβ hβ').trans_eq (length_tileList nB encA encB).symm
  rw [List.getElem?_eq_getElem hlt, ← List.getD_eq_getElem _ ⟨[], []⟩ hlt, tileList,
    List.getD_flatMap_range _ (fun _ _ => by simp) hβ hβ', List.getD_map_range _ hβ']

/-- The tiles before the tile (β, β'), in row-major order. -/
def tilesBefore (β β' : ℕ) : List TileEnc :=
  ((List.range β).flatMap fun b => (List.range nB).map fun b' => ⟨arrT (encA b), arrT (encB b')⟩) ++
    (List.range β').map fun b' => ⟨arrT (encA β), arrT (encB b')⟩

/-- No tile stands before the first one. -/
theorem tilesBefore_zero : tilesBefore nB encA encB 0 0 = [] := by
  simp [tilesBefore]

/-- The tiles before the next tile of the row are the tiles before the tile, and the tile. -/
theorem tilesBefore_succ (β β' : ℕ) :
    tilesBefore nB encA encB β (β' + 1)
      = tilesBefore nB encA encB β β' ++ [⟨arrT (encA β), arrT (encB β')⟩] := by
  simp [tilesBefore, List.range_succ]

/-- The end of a row is the beginning of the next one. -/
theorem tilesBefore_row (β : ℕ) :
    tilesBefore nB encA encB β nB = tilesBefore nB encA encB (β + 1) 0 := by
  simp [tilesBefore, List.range_succ, List.flatMap_append]

/-- After the last row all tiles have been taken. -/
theorem tilesBefore_all : tilesBefore nB encA encB nB 0 = tileList nB encA encB := by
  simp [tilesBefore, tileList]

/-- β nB + β' tiles stand before the tile (β, β'). -/
theorem length_tilesBefore (β β' : ℕ) :
    (tilesBefore nB encA encB β β').length = β * nB + β' := by
  simp [tilesBefore, List.length_flatMap]

end

/-! ## What the tries of all tiles give to a query

The query for tile number i gets the root of the trie of this tile. -/

section Query

variable {L m t : ℕ} (ht : t ≤ m) {tiles : List TileEnc} {i : ℕ} {ab : TileEnc}
  (hi : tiles[i]? = some ab) {η : OutStr L} (hη : (innerSetO η).card = m)

include ht hi hη

/-- Every box of the query is stored: the walk down the trie is safe. -/
theorem walkOK_allTries {l : List ℕ} (hl : l ∈ boxesOf m t (digitsO η)) :
    WalkOK (allTries L m t tiles).cells ((allTries L m t tiles).root i) l := by
  have hbox := boxesOf_mem_starBoxes m t ht η hη l hl
  exact (allTries_rep L m t tiles).walkOK i l (starBoxes_digits hbox).2 _ (storedAll_of_mem hi hbox)

/-- The numbers that the query adds up, read from the trie, are those of the dynamic program. -/
theorem queryTerms_allTries :
    queryTerms m t ab.encA ab.encB ((allTries L m t tiles).lookup i) (digitsO η)
      = queryTerms m t ab.encA ab.encB (storedD ab.encA ab.encB) (digitsO η) :=
  congrArg _ (List.map_congr_left fun l hl =>
    lookup_allTries hi (boxesOf_mem_starBoxes m t ht η hη l hl))

end Query

/-- **The query on the tries of all tiles** returns the value of the query of the proof of
Theorem 30, which is the entry of the product (`Theorem30.correct`). -/
theorem trieQuery_allTries {L m t : ℕ} (ht : t ≤ m) {tiles : List TileEnc} {i : ℕ}
    (encA encB : Leaf L → ℤ) (hi : tiles[i]? = some ⟨arrT encA, arrT encB⟩) {η : OutStr L}
    (hη : (innerSetO η).card = m) :
    trieQuery m t (arrT encA) (arrT encB) (allTries L m t tiles).cells
        ((allTries L m t tiles).root i) (digitsO η)
      = queryValue m t encA encB η :=
  (congrArg List.sum (queryTerms_allTries ht hi hη)).trans
    (sum_queryTerms_storedD ht encA encB hη)

end ThreeSumApsp.Spec

end
end

section

/-!
# The retained leaves: what the data structure reads of the encodings

The data structure reads the two encodings of a tile only through `leafProduct`, and only at leaves
with at most m digits 9 (the retained leaves):

* the value of a box without stars (`boxValue` at e = 0) is read at a member of
  `starBoxes L m t 0`, a string with at most m - t nines (`retained_of_mem_starBoxes_zero`); the
  values of the boxes with stars are looked up in the trie;
* a query reads the products at the members of `lowList`, strings with at most m nines
  (`retained_of_mem_lowList`).

So two pairs of arrays that agree at the retained leaves (`RetAgree`) give the same tries
(`fillTrie_congr`, `fillUpTo_congr`, `tileTrie_congr`, `allTries_congr`,
`allTries_tileList_congr`) and the same queries (`queryTerms_congr`, `trieQuery_congr`).  An encoding with the other leaves set
to 0 (`clipT`) agrees with it at the retained leaves; bounds at the retained leaves are bounds of the
clipped encoding everywhere (`abs_clipT_le`).
-/

@[expose] public section

namespace ThreeSumApsp.Spec

/-- Two arrays on the leaves (indexed by the codes) agree at the leaves with at most r nines. -/
def RetAgree (L r : ℕ) (a a' : List ℤ) : Prop :=
  ∀ l : List ℕ, l.length = L → (∀ d ∈ l, d < 10) → l.count 9 ≤ r →
    a.getD (ofDigitList 10 l) 0 = a'.getD (ofDigitList 10 l) 0

/-- Encodings that agree at the leaves with at most r symbols P₀ have arrays that agree there. -/
theorem retAgree_arrT {L r : ℕ} {f g : Leaf L → ℤ}
    (h : ∀ τ, (digitsT τ).count 9 ≤ r → f τ = g τ) : RetAgree L r (arrT f) (arrT g) := by
  intro l hl hd hc
  obtain ⟨τ, rfl⟩ := exists_digitsT (L := L) l hl hd
  rw [ofDigitList_digitsT, getD_arrT, getD_arrT]
  exact h τ hc

/-! ## The strings that are read are retained -/

/-- A box without stars is a string of L digits with at most m - t nines. -/
theorem retained_of_mem_starBoxes_zero {L m t : ℕ} {l : List ℕ} (h : l ∈ starBoxes L m t 0) :
    l.length = L ∧ (∀ d ∈ l, d < 10) ∧ l.count 9 ≤ m := by
  obtain ⟨l', hl', rfl⟩ := List.mem_map.1 h
  obtain ⟨hlen, hdig, -, hhi⟩ := (mem_nineStrs l').1 hl'
  rw [starFirst_zero]
  exact ⟨hlen, hdig, hhi.trans (Nat.sub_le _ _)⟩

/-- A leaf of order below t contributing to η has at most m nines. -/
theorem retained_of_mem_lowList {L m t : ℕ} {η : OutStr L} (hη : (innerSetO η).card = m)
    {l : List ℕ} (h : l ∈ lowList m t (digitsO η)) :
    l.length = L ∧ (∀ d ∈ l, d < 10) ∧ l.count 9 ≤ m := by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h
  obtain ⟨hlen, hdig, -, hhi⟩ := (mem_nineStrs s).1 hs
  have hcount : (digitsO η).count 9 = m := by rw [← card_innerSetO, hη]
  refine ⟨by rw [length_scatter, length_digitsO], fun d hd => ?_, ?_⟩
  · exact (mem_of_mem_scatter hd).elim (digitsO_lt η d) (hdig d)
  · rw [count_nine_scatter _ _ (hlen.trans hcount.symm)]
    exact hhi

/-! ## Congruence -/

section

variable {L m : ℕ} {a a' b b' : List ℤ} (hA : RetAgree L m a a') (hB : RetAgree L m b b')

include hA hB

/-- The product at a retained leaf. -/
theorem leafProduct_congr {l : List ℕ} (hl : l.length = L) (hd : ∀ d ∈ l, d < 10)
    (hc : l.count 9 ≤ m) : leafProduct a b l = leafProduct a' b' l := by
  rw [leafProduct, leafProduct, hA l hl hd hc, hB l hl hd hc]

/-- The value of a box. -/
theorem boxValue_congr {t e : ℕ} (T : List ℤ) (root : ℕ) {l : List ℕ}
    (hl : l ∈ starBoxes L m t e) : boxValue a b T root e l = boxValue a' b' T root e l := by
  cases e with
  | zero =>
    obtain ⟨hlen, hd, hc⟩ := retained_of_mem_starBoxes_zero hl
    rw [boxValue_zero _ _ _ _ hd, boxValue_zero _ _ _ _ hd]
    exact leafProduct_congr hA hB hlen hd hc
  | succ e => rfl

/-- The dynamic program of Lemma 29, at a box. -/
theorem dpValueD_congr {t : ℕ} (e : ℕ) {l : List ℕ} (hl : l ∈ starBoxes L m t e) :
    dpValueD a b e l = dpValueD a' b' e l := by
  induction e generalizing l with
  | zero => exact boxValue_congr hA hB [] 0 hl
  | succ e ih =>
    obtain ⟨p, hp, hset⟩ := exists_lastStar_of_mem_starBoxes hl
    exact sumAtLastStar_congr hp fun d hd => ih (hset d hd)

/-- Inserting boxes with e stars. -/
theorem fillTrie_congr {t : ℕ} (root e : ℕ) (boxes : List (List ℕ))
    (hmem : ∀ l ∈ boxes, l ∈ starBoxes L m t e) (T : List ℤ) :
    fillTrie a b root e boxes T = fillTrie a' b' root e boxes T := by
  induction boxes generalizing T with
  | nil => rfl
  | cons l boxes ih =>
    simp only [fillTrie, List.foldl_cons]
    rw [boxValue_congr hA hB T root (hmem l (by simp))]
    exact ih (fun x hx => hmem x (by simp [hx])) _

/-- The boxes with fewer than k stars. -/
theorem fillUpTo_congr (t root k : ℕ) (T : List ℤ) :
    fillUpTo a b L m t root k T = fillUpTo a' b' L m t root k T := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [fillUpTo, fillUpTo, ih]
    exact fillTrie_congr hA hB root k _ (fun _ h => h) _

/-- The trie of a tile. -/
theorem tileTrie_congr (t : ℕ) (s : TrieStore) : tileTrie a b L m t s = tileTrie a' b' L m t s := by
  unfold tileTrie tileTrieUpTo
  rw [fillUpTo_congr hA hB]

/-- The numbers that a query adds up. -/
theorem queryTerms_congr (t : ℕ) (stored : List ℕ → ℤ) {η : OutStr L}
    (hη : (innerSetO η).card = m) :
    queryTerms m t a b stored (digitsO η) = queryTerms m t a' b' stored (digitsO η) := by
  unfold queryTerms
  congr 1
  refine List.map_congr_left fun l hl => ?_
  obtain ⟨hlen, hd, hc⟩ := retained_of_mem_lowList hη hl
  exact leafProduct_congr hA hB hlen hd hc

/-- The query on the tries. -/
theorem trieQuery_congr (t : ℕ) (T : List ℤ) (root : ℕ) {η : OutStr L}
    (hη : (innerSetO η).card = m) :
    trieQuery m t a b T root (digitsO η) = trieQuery m t a' b' T root (digitsO η) := by
  unfold trieQuery
  rw [queryTerms_congr hA hB t _ hη]

end

/-- Two tiles whose arrays agree at the retained leaves. -/
def TileEnc.Agree (L m : ℕ) (x y : TileEnc) : Prop :=
  Spec.RetAgree L m x.encA y.encA ∧ Spec.RetAgree L m x.encB y.encB

/-- The tries of all tiles. -/
theorem allTries_congr {L m : ℕ} (t : ℕ) {tiles tiles' : List TileEnc}
    (h : List.Forall₂ (TileEnc.Agree L m) tiles tiles') :
    allTries L m t tiles = allTries L m t tiles' := by
  unfold allTries
  generalize (⟨[0], []⟩ : TrieStore) = s
  induction h generalizing s with
  | nil => rfl
  | cons hxy _ ih =>
    rw [List.foldl_cons, List.foldl_cons, tileTrie_congr hxy.1 hxy.2]
    exact ih _

/-- The tries of all tiles of the product, for encodings that agree at the retained leaves. -/
theorem allTries_tileList_congr {L m : ℕ} (t nB : ℕ) {encA encA' encB encB' : ℕ → Leaf L → ℤ}
    (hA : ∀ β < nB, ∀ τ, (digitsT τ).count 9 ≤ m → encA β τ = encA' β τ)
    (hB : ∀ β < nB, ∀ τ, (digitsT τ).count 9 ≤ m → encB β τ = encB' β τ) :
    allTries L m t (tileList nB encA encB) = allTries L m t (tileList nB encA' encB') := by
  refine allTries_congr t ?_
  unfold tileList
  have hrow : ∀ (is : List ℕ), (∀ β ∈ is, β < nB) →
      List.Forall₂ (TileEnc.Agree L m)
        (is.flatMap fun β => (List.range nB).map fun β' => ⟨arrT (encA β), arrT (encB β')⟩)
        (is.flatMap fun β => (List.range nB).map fun β' => ⟨arrT (encA' β), arrT (encB' β')⟩) := by
    intro is his
    induction is with
    | nil => exact List.Forall₂.nil
    | cons β is ih =>
      rw [List.flatMap_cons, List.flatMap_cons]
      refine List.rel_append ?_ (ih fun x hx => his x (by simp [hx]))
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      intro β' hβ'
      exact ⟨retAgree_arrT (hA β (his β (by simp))), retAgree_arrT (hB β' (List.mem_range.1 hβ'))⟩
  exact hrow _ fun β hβ => List.mem_range.1 hβ

/-! ## The clipped encoding -/

/-- The encoding with the leaves of more than r nines set to 0. -/
def clipT {L : ℕ} (r : ℕ) (f : Leaf L → ℤ) : Leaf L → ℤ :=
  fun τ => if (digitsT τ).count 9 ≤ r then f τ else 0

/-- The clipped encoding agrees with the encoding at the retained leaves. -/
theorem retAgree_clipT {L : ℕ} (r : ℕ) (f : Leaf L → ℤ) :
    RetAgree L r (arrT (clipT r f)) (arrT f) :=
  retAgree_arrT fun _ h => if_pos h

/-- A bound at the retained leaves bounds the clipped encoding everywhere. -/
theorem abs_clipT_le {L r : ℕ} {f : Leaf L → ℤ} {A : ℤ}
    (hA : ∀ τ, (digitsT τ).count 9 ≤ r → |f τ| ≤ A) (τ : Leaf L) : |clipT r f τ| ≤ A := by
  unfold clipT
  split_ifs with h
  · exact hA τ h
  · -- the leaf with all digits 0 is retained, so A ≥ 0
    obtain ⟨τ₀, h₀⟩ := exists_digitsT (L := L) (List.replicate L 0) (by simp) (by simp)
    rw [abs_zero]
    exact (abs_nonneg _).trans (hA τ₀ (by rw [h₀, List.count_replicate]; simp))

end ThreeSumApsp.Spec

end
end

section

/-!
# Corollary 31: the costs of Theorem 30 as powers of `D`

"We repeat the proof of Corollary 26 with L := ⌈cm⌉ and t := ⌈θm⌉". Here `L` is `levelsOf c m` and
`t` is `switchOf θ m`, for constants `c > 10` and `0 < θ < 0.9`; the inner dimension satisfies
`2 ≤ D ≤ N^ε` with `ε < R_c(γ)`, and `m = ⌈log_4 D⌉`. The main result is `Corollary31.costs`: for
all `m` from some `m₀` on, the preprocessing cost (8) of Theorem 30 (`cost8`, the sum of a first
term for the boxes and a last term for the encodings) is `O(N² log² D / D^γ)`, and its query cost
`L ∑_{d ≤ t} α_d` (`costQuery`) is `O(D^q log D)`. What the paper says of the finitely many smaller
`m` is `Corollary31.small_m`; nothing else rests on that lemma.

The steps are those of the proof of Corollary 26. What does not depend on `c` and `θ` is proved
before, for both corollaries; the rest is what the paper says of each step.

* Setting up. As for Corollary 26, the inner dimension is padded to `D = 4^m`
  (`Corollary26.setting_up`, `Corollary26.padding`); this changes the bounds by a constant factor
  (`padded_le`). The hypothesis reads `N ≥ 4^{(m-1)/ε}` (`Corollary31.hypothesis`).
* Boxes. `ρ < ρ_c` and `ρ^t ≤ D^{-γ}` (`Corollary31.rho_lt`, `Corollary31.rho_pow_le`), which bounds
  the first term of (8) (`Corollary31.first_term`).
* Queries. The calculation of Corollary 26, `∑_{d ≤ t} α_d ≤ (9x)^t (1 + 1/x)^m` (`sum_alpha_le`),
  with `x = (1-θ)/θ` in place of 8 gives `O(D^q)` (`Corollary31.sum_alpha`) and so
  `Corollary31.query_cost`.
* Encodings. As for Corollary 26, inequality (10) (`eq_10`) bounds the last term of (8)
  (`Equation10.last_term`) and gives the hypothesis `N ≥ √K N₀` of Theorem 30
  (`Equation10.tile_fits`). Its left-hand side is `O(√m · Λ^m)` (`Corollary31.lhs10_le`), and the
  base `Λ` is smaller than the base `4^{1/ε}` (`eq_11_iff`). This `Λ` is the general form of the `Λ`
  of Corollary 26 (`exp_lnΛ`, `baseLambda_eq_exp_lnΛ`).

The last sentence of the corollary, on `R_c(0)`, is `sec4_Rc_strictAntiOn` and
`sec4_Rc_zero_tendsto`. Bounds "up to a constant" are written with `Dominated`, in the one parameter
`m` or in the record `Sizes` of the given `D`, of `N` and of `m`.
-/

@[expose] public section

open Finset

namespace ThreeSumApsp

/-! ### Setting up -/

/-- The hypotheses of Corollary 31 on its parameters: "Let c > 10 and 0 < θ < 0.9", and "ε <
R_c(γ)". -/
structure Admissible (c θ ε : ℝ) : Prop where
  c_gt : 10 < c
  θ_pos : 0 < θ
  θ_lt : θ < 0.9
  thin : ε < Rc c (gammaOf c θ)

/-- The exponent `γ` of admissible parameters is positive. -/
theorem Admissible.gamma_pos {c θ ε : ℝ} (h : Admissible c θ ε) : 0 < gammaOf c θ :=
  corollary_31_gamma_pos c θ h.c_gt h.θ_pos

/-- With "L := ⌈cm⌉" (proof of Corollary 31) the hypothesis `L ≥ 10m` of Theorem 30 holds. -/
theorem ten_mul_le_levelsOf {c : ℝ} (hc : 10 < c) (m : ℕ) : 10 * m ≤ levelsOf c m := by
  have h : ((10 * m : ℕ) : ℝ) ≤ c * m := by
    push_cast
    exact mul_le_mul_of_nonneg_right hc.le (Nat.cast_nonneg m)
  exact_mod_cast h.trans (Nat.le_ceil _)

/-- `L = ⌈cm⌉ ≤ (c + 1) m` for `m ≥ 1`. -/
private lemma levelsOf_le {c : ℝ} (hc : 10 < c) {m : ℕ} (hm : 1 ≤ m) :
    (levelsOf c m : ℝ) ≤ (c + 1) * m := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hL : (levelsOf c m : ℝ) < c * m + 1 := Nat.ceil_lt_add_one (by positivity)
  linarith

/-- `m = O(log D)` for `D = 4^m`. -/
private lemma dominated_cast_log_D :
    Dominated (fun m : ℕ => 1 ≤ m) (fun m => (m : ℝ)) fun m => Real.log (D m) :=
  .of_le fun m _ => cast_le_log_cast_D m

/-- `L = ⌈cm⌉ = O(log D)` for `D = 4^m`. -/
private lemma dominated_levelsOf_log_D {c : ℝ} (hc : 10 < c) :
    Dominated (fun m : ℕ => 1 ≤ m) (fun m => (levelsOf c m : ℝ)) fun m => Real.log (D m) :=
  (Dominated.of_le_const_mul (C := c + 1) (by linarith) fun _ hm => levelsOf_le hc hm).trans
    dominated_cast_log_D

/-- Proof of Corollary 31: "After the padding, the assumption D ≤ N^ε now reads N ≥ 4^{(m-1)/ε}",
because `4^{m-1} < D ≤ N^ε` for the original `D`. -/
theorem Corollary31.hypothesis {m D₀ N : ℕ} {ε : ℝ} (hm : 1 ≤ m) (hε : 0 < ε)
    (hgt : 4 ^ (m - 1) < D₀) (hthin : (D₀ : ℝ) ≤ (N : ℝ) ^ ε) :
    (4 : ℝ) ^ (((m : ℝ) - 1) / ε) ≤ (N : ℝ) := by
  have hle : (4 : ℝ) ^ ((m : ℝ) - 1) ≤ (N : ℝ) ^ ε := by
    rw [← Nat.cast_one, ← Nat.cast_sub hm, Real.rpow_natCast]
    exact le_trans (by exact_mod_cast hgt.le) hthin
  calc (4 : ℝ) ^ (((m : ℝ) - 1) / ε) = ((4 : ℝ) ^ ((m : ℝ) - 1)) ^ (1 / ε) := by
        rw [← Real.rpow_mul (by norm_num), mul_one_div]
    _ ≤ ((N : ℝ) ^ ε) ^ (1 / ε) := Real.rpow_le_rpow (by positivity) hle (by positivity)
    _ = (N : ℝ) := by
        rw [← Real.rpow_mul N.cast_nonneg, mul_one_div_cancel hε.ne', Real.rpow_one]

/-! ### Boxes -/

/-- Proof of Corollary 31: "ρ < ρ_c", where `ρ = 9m/(L-m+1)` and `L = ⌈cm⌉ ≥ cm`. -/
theorem Corollary31.rho_lt {c : ℝ} (hc : 10 < c) (m : ℕ) : rho (levelsOf c m) m < rhoC c := by
  have hL : c * m ≤ levelsOf c m := Nat.le_ceil _
  have hm : (m : ℝ) ≤ c * m := le_mul_of_one_le_left (Nat.cast_nonneg m) (by linarith)
  unfold rho rhoC
  -- after clearing denominators: `9m (c - 1) < 9 (L - m + 1)`, from `cm ≤ L`
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  linarith

/-- Proof of Corollary 31: "ρ < ρ_c gives ρ^t ≤ ρ_c^{θm} = D^{-γ}". -/
theorem Corollary31.rho_pow_le {c : ℝ} (hc : 10 < c) (θ : ℝ) (m : ℕ) :
    rho (levelsOf c m) m ^ switchOf θ m ≤ (D m : ℝ) ^ (-gammaOf c θ) := by
  calc rho (levelsOf c m) m ^ switchOf θ m
      ≤ rhoC c ^ switchOf θ m :=
        pow_le_pow_left₀ (rho_nonneg (ten_mul_le_levelsOf hc m))
          (Corollary31.rho_lt hc m).le _
    _ = rhoC c ^ ((switchOf θ m : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ rhoC c ^ (θ * (m : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge (rhoC_pos hc) (rhoC_lt_one hc).le (Nat.le_ceil _)
    _ = (D m : ℝ) ^ (-gammaOf c θ) := rhoC_rpow_eq_D_rpow c θ hc m

/-- The step on the boxes for general `c` and `θ`: `1/(1-ρ) = O(1)` and `ρ^t ≤ D^{-γ}`, so the first
term of (8) is `O(L m D^{-γ} N²) = O(N² log² D / D^γ)`. (In the proof of Corollary 26: "Hence the
first term of (8) is O(m² N²/D^γ)".) The common factor `N²` is left out. -/
theorem Corollary31.first_term {c : ℝ} (hc : 10 < c) (θ : ℝ) :
    Dominated (fun m : ℕ => 1 ≤ m)
      (fun m => (levelsOf c m : ℝ) * m *
        (rho (levelsOf c m) m ^ switchOf θ m / (1 - rho (levelsOf c m) m)))
      fun m => (D m : ℝ) ^ (-gammaOf c θ) * Real.log (D m) ^ 2 := by
  have hgap : 0 < 1 - rhoC c := sub_pos.2 (rhoC_lt_one hc)
  have hgap_le : ∀ m, 1 - rhoC c ≤ 1 - rho (levelsOf c m) m := fun m => by
    linarith [Corollary31.rho_lt hc m]
  -- `ρ^t/(1-ρ) = O(D^{-γ})`
  have hboxes : Dominated (fun m : ℕ => 1 ≤ m)
      (fun m => rho (levelsOf c m) m ^ switchOf θ m / (1 - rho (levelsOf c m) m))
      fun m => (D m : ℝ) ^ (-gammaOf c θ) :=
    .of_le_const_mul (C := 1 / (1 - rhoC c)) (by positivity) fun m _ => by
      rw [one_div_mul_eq_div]
      exact div_le_div₀ (by positivity) (Corollary31.rho_pow_le hc θ m) hgap (hgap_le m)
  -- `L m = O(log² D)`
  have hLm := (dominated_levelsOf_log_D hc).mul dominated_cast_log_D
    (fun _ _ => by positivity) (fun _ _ => by positivity)
  exact (hLm.mul hboxes (fun _ _ => by positivity)
    fun m _ => rho_pow_div_nonneg _ (ten_mul_le_levelsOf hc m)).congr (fun _ _ => rfl)
      fun m _ => by ring

/-! ### Queries -/

/-- Proof of Corollary 31: "the same calculation with x := (1-θ)/θ in place of 8, where 9x > 1
because θ < 0.9, gives ∑_{d≤t} α_d ≤ (9x)^t (1+1/x)^m = O(D^q)". The constant is `9x`, because
`t = ⌈θm⌉ < θm + 1`. -/
theorem Corollary31.sum_alpha {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 0.9) :
    Dominated (fun m : ℕ => 1 ≤ m) (fun m => ∑ d ∈ range (switchOf θ m + 1), (alpha m d : ℝ))
      fun m => (D m : ℝ) ^ qOf θ := by
  have hx : 0 < (1 - θ) / θ := div_pos (by linarith) hθ0
  have h9x : 1 < 9 * ((1 - θ) / θ) := by
    rw [← mul_div_assoc, lt_div_iff₀ hθ0]
    linarith
  refine .of_le_const_mul (C := 9 * ((1 - θ) / θ)) (by positivity) fun m _ => ?_
  have ht : ((switchOf θ m : ℕ) : ℝ) ≤ θ * m + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  calc ∑ d ∈ range (switchOf θ m + 1), (alpha m d : ℝ)
      ≤ (9 * ((1 - θ) / θ)) ^ switchOf θ m * (1 + 1 / ((1 - θ) / θ)) ^ m :=
        sum_alpha_le hx h9x.le (switchOf_le (by linarith) m)
    _ ≤ (9 * ((1 - θ) / θ)) ^ (θ * (m : ℝ) + 1) * (1 + 1 / ((1 - θ) / θ)) ^ m := by
        gcongr
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le h9x.le ht
    _ = 9 * ((1 - θ) / θ) * (D m : ℝ) ^ qOf θ := by
        rw [← rpow_mul_pow_eq_D_rpow_qOf hθ0 (by linarith) m, Real.rpow_add (by positivity),
          Real.rpow_one]
        ring

/-- The query cost `L ∑_{d ≤ t} α_d` of Theorem 30 is `O(L D^q) = O(D^q log D)`, for `D = 4^m`. (In
the proof of Corollary 26: "Hence a query takes O(L D^q) = O(m D^q) time".) -/
theorem Corollary31.query_cost {c θ : ℝ} (hc : 10 < c) (hθ0 : 0 < θ) (hθ1 : θ < 0.9) :
    Dominated (fun m : ℕ => 1 ≤ m) (fun m => costQuery (levelsOf c m) m (switchOf θ m))
      fun m => (D m : ℝ) ^ qOf θ * Real.log (D m) :=
  ((dominated_levelsOf_log_D hc).mul (Corollary31.sum_alpha hθ0 hθ1) (fun _ _ => by positivity)
    fun _ _ => by positivity).congr (fun _ _ => rfl) fun m _ => by ring

/-! ### Encodings

As in the proof of Corollary 26, `m`-th powers are compared by comparing their bases. The paper's
sentences are one lemma each: the bound on the binomial coefficient (`Corollary31.le_K`, for which
`Corollary31.mul_entropy_monotoneOn` passes from `L` to `cm`), the bound `O(√m · Λ^m)` on the
left-hand side (`Corollary31.lhs10_le`), where `Λ` is `Real.exp (lnΛ c γ)` (`exp_lnΛ`), and
`Λ < 4^{1/ε}` (`eq_11_iff`); `eq_10` puts them together with `Corollary31.hypothesis`. Throughout,
`L = ⌈cm⌉`, and `D₀` is the inner dimension before padding. -/

/-- The function `x ↦ x H(m/x)` is increasing on `x ≥ m ≥ 1`. The entropy function is concave with
`H(0) = 0`, and `m/y` is the point `(x/y) (m/x) + (1 - x/y) 0`. -/
theorem Corollary31.mul_entropy_monotoneOn {m : ℕ} (hm : 1 ≤ m) :
    MonotoneOn (fun x : ℝ => x * entropy ((m : ℝ) / x)) (Set.Ici (m : ℝ)) := by
  intro x hx y _ hxy
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hx0 : 0 < x := hm0.trans_le hx
  have hy0 : 0 < y := hx0.trans_le hxy
  have hmem : (m : ℝ) / x ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, div_le_one_of_le₀ hx hx0.le⟩
  have hconc := entropy_concaveOn.2 hmem ⟨le_rfl, zero_le_one⟩ (by positivity : 0 ≤ x / y)
    (sub_nonneg.2 ((div_le_one hy0).2 hxy)) (by ring)
  simp only [smul_eq_mul, entropy_zero, mul_zero, add_zero] at hconc
  rw [show x / y * ((m : ℝ) / x) = (m : ℝ) / y by field_simp] at hconc
  calc x * entropy ((m : ℝ) / x) = y * (x / y * entropy ((m : ℝ) / x)) := by field_simp
    _ ≤ y * entropy ((m : ℝ) / y) := mul_le_mul_of_nonneg_left hconc hy0.le

/-- Proof of Corollary 31: the bound on the binomial coefficient (`exp_entropy_div_le_choose`), for
`K = binom(L, m)`. It gives `K ≥ e^{L H(m/L)}/(L+1) ≥ e^{cm H(1/c)}/(cm+2)`, as `cm ≤ L < cm + 1`
and `x ↦ x H(m/x)` is increasing. -/
theorem Corollary31.le_K {c : ℝ} (hc : 10 < c) {m : ℕ} (hm : 1 ≤ m) :
    Real.exp (c * m * entropy (1 / c)) / (c * m + 2) ≤ (K (levelsOf c m) m : ℝ) := by
  set L : ℕ := levelsOf c m
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hcm : (m : ℝ) ≤ c * m := le_mul_of_one_le_left (Nat.cast_nonneg m) (by linarith)
  have hcL : c * m ≤ L := Nat.le_ceil _
  have hLc : (L : ℝ) < c * m + 1 := Nat.ceil_lt_add_one (by positivity)
  have hmL : m ≤ L := by exact_mod_cast hcm.trans hcL
  calc Real.exp (c * m * entropy (1 / c)) / (c * m + 2)
      = Real.exp (c * m * entropy (m / (c * m))) / (c * m + 2) := by
        rw [show (m : ℝ) / (c * m) = 1 / c by field_simp]
    _ ≤ Real.exp (L * entropy (m / L)) / (L + 1) :=
        div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.2
          (mul_entropy_monotoneOn hm (Set.mem_Ici.2 hcm) (Set.mem_Ici.2 (hcm.trans hcL)) hcL))
          (by positivity) (by linarith)
    _ ≤ (K L m : ℝ) := exp_entropy_div_le_choose m L hmL

/-- The bound on `K`, under the square root: `√K ≥ (e^{(1/2) c H(1/c)})^m / (√(c+2) √m)`. -/
private lemma le_sqrt_K {c : ℝ} (hc : 10 < c) {m : ℕ} (hm : 1 ≤ m) :
    Real.exp (1 / 2 * c * entropy (1 / c)) ^ m / (Real.sqrt (c + 2) * Real.sqrt m)
      ≤ Real.sqrt (K (levelsOf c m) m) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine Real.le_sqrt_of_sq_le ?_
  calc (Real.exp (1 / 2 * c * entropy (1 / c)) ^ m / (Real.sqrt (c + 2) * Real.sqrt m)) ^ 2
      = Real.exp (c * m * entropy (1 / c)) / ((c + 2) * m) := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith), ← pow_mul,
          ← Real.exp_nat_mul]
        congr 2
        push_cast
        ring
    _ ≤ Real.exp (c * m * entropy (1 / c)) / (c * m + 2) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) (by linarith)
    _ ≤ (K (levelsOf c m) m : ℝ) := Corollary31.le_K hc hm

/-- `10^L / N₀ = (10/3)^L 3^m ≤ (10/3) (10^c 3^{-(c-1)})^m`, as `N₀ = 3^{L-m}` and `L < cm + 1`. -/
private lemma ten_pow_div_N0_le {c : ℝ} (hc : 10 < c) (m : ℕ) :
    (10 : ℝ) ^ levelsOf c m / (N0 (levelsOf c m) m : ℝ)
      ≤ 10 / 3 * ((10 : ℝ) ^ c * (3 : ℝ) ^ (-(c - 1))) ^ m := by
  set L : ℕ := levelsOf c m
  have hmL : m ≤ L := by have := ten_mul_le_levelsOf hc m; omega
  have hLc : (L : ℝ) ≤ c * m + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hbase : (10 : ℝ) ^ c * (3 : ℝ) ^ (-(c - 1)) = (10 / 3 : ℝ) ^ c * 3 := by
    rw [Real.div_rpow (by norm_num) (by norm_num), neg_sub, Real.rpow_sub (by norm_num),
      Real.rpow_one]
    ring
  calc (10 : ℝ) ^ L / (N0 L m : ℝ) = (10 / 3 : ℝ) ^ L * 3 ^ m := by
        rw [N0]
        push_cast
        rw [div_pow, pow_sub₀ _ (by norm_num) hmL]
        field_simp
    _ = (10 / 3 : ℝ) ^ (L : ℝ) * 3 ^ m := by rw [Real.rpow_natCast]
    _ ≤ (10 / 3 : ℝ) ^ (c * m + 1) * 3 ^ m := by
        gcongr
        norm_num
    _ = 10 / 3 * ((10 : ℝ) ^ c * (3 : ℝ) ^ (-(c - 1))) ^ m := by
        rw [hbase, mul_pow, Real.rpow_add (by norm_num), Real.rpow_one,
          Real.rpow_mul (by norm_num), Real.rpow_natCast]
        ring

/-- `Real.exp (lnΛ c γ)` is the `Λ` of Section 4.4: "Λ := 10^c e^{-(1/2) c H(1/c)} 3^{-(c-1)} 4^γ".
-/
theorem exp_lnΛ (c γ : ℝ) :
    Real.exp (lnΛ c γ)
      = (10 : ℝ) ^ c * Real.exp (-(1 / 2 * c * entropy (1 / c))) * (3 : ℝ) ^ (-(c - 1))
        * (4 : ℝ) ^ γ := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 10),
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), ← Real.exp_add, ← Real.exp_add,
    ← Real.exp_add, lnΛ]
  congr 1
  ring

/-- Proof of Corollary 31: "the left-hand side of (10) is O(√m · Λ^m)", for `m ≥ 1`, with
`L = ⌈cm⌉`, `Λ = Real.exp (lnΛ c γ)` and any real `γ`. -/
theorem Corollary31.lhs10_le {c : ℝ} (hc : 10 < c) (γ : ℝ) :
    Dominated (fun m : ℕ => 1 ≤ m) (fun m => lhs10 (levelsOf c m) m γ)
      fun m => Real.sqrt m * Real.exp (lnΛ c γ) ^ m := by
  refine .of_le_const_mul (C := 10 / 3 * Real.sqrt (c + 2)) (by positivity) fun m hm => ?_
  have hD : (D m : ℝ) ^ γ = ((4 : ℝ) ^ γ) ^ m := by
    rw [cast_D_eq, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num), mul_comm]
  have hc2 : 0 < Real.sqrt (c + 2) := Real.sqrt_pos.2 (by linarith)
  have hroot : 0 < Real.sqrt m := Real.sqrt_pos.2 (by exact_mod_cast hm)
  calc lhs10 (levelsOf c m) m γ
      = ((4 : ℝ) ^ γ) ^ m * ((10 : ℝ) ^ levelsOf c m / (N0 (levelsOf c m) m : ℝ))
        / Real.sqrt (K (levelsOf c m) m) := by
        rw [lhs10, sqrtKN0, hD]
        ring
    _ ≤ ((4 : ℝ) ^ γ) ^ m * (10 / 3 * ((10 : ℝ) ^ c * (3 : ℝ) ^ (-(c - 1))) ^ m)
        / (Real.exp (1 / 2 * c * entropy (1 / c)) ^ m / (Real.sqrt (c + 2) * Real.sqrt m)) := by
        gcongr
        · exact ten_pow_div_N0_le hc m
        · exact le_sqrt_K hc hm
    _ = 10 / 3 * Real.sqrt (c + 2) * (Real.sqrt m * Real.exp (lnΛ c γ) ^ m) := by
        rw [exp_lnΛ, Real.exp_neg, mul_pow, mul_pow, mul_pow, mul_pow, inv_pow]
        field_simp

/-- A power `r^m` with `r > 1` exceeds `A √m` "once m exceeds a constant". -/
private lemma exists_mul_sqrt_le_pow {A r : ℝ} (hA : 0 ≤ A) (hr : 1 < r) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → A * Real.sqrt m ≤ r ^ m := by
  -- `A m / r^m` tends to 0
  have hlim := (tendsto_pow_const_div_const_pow_of_one_lt 1 hr).const_mul A
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.1
    (hlim.eventually_le_const (by norm_num : A * 0 < 1))
  refine ⟨m₀, fun m hm => ?_⟩
  have hpow : 0 < r ^ m := by positivity
  have hsqrt : Real.sqrt m ≤ m := Real.sqrt_le_self_iff.2 <| by
    rcases m.eq_zero_or_pos with rfl | hpos
    · exact .inl Nat.cast_zero
    · exact .inr (by exact_mod_cast hpos)
  calc A * Real.sqrt m ≤ A * m := mul_le_mul_of_nonneg_left hsqrt hA
    _ = A * ((m : ℝ) ^ 1 / r ^ m) * r ^ m := by field_simp
    _ ≤ 1 * r ^ m := mul_le_mul_of_nonneg_right (hm₀ m hm) hpow.le
    _ = r ^ m := one_mul _

/-- `4^{m-1} < D₀ ≤ N^ε` is possible only for `ε > 0`, because `D₀ ≥ 2`. -/
private lemma pos_of_le_rpow {m D₀ N : ℕ} {ε : ℝ} (hgt : 4 ^ (m - 1) < D₀)
    (hthin : (D₀ : ℝ) ≤ (N : ℝ) ^ ε) : 0 < ε := by
  have hD : (2 : ℝ) ≤ D₀ := by
    have : 1 ≤ 4 ^ (m - 1) := Nat.one_le_pow _ _ (by norm_num)
    exact_mod_cast (by omega : 2 ≤ D₀)
  have hN : 0 < N := by
    by_contra h0
    obtain rfl : N = 0 := by omega
    rw [Nat.cast_zero] at hthin
    linarith [Real.zero_rpow_le_one ε]
  refine lt_of_not_ge fun hε => ?_
  linarith [Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.2 hN) hε]

/-- Equation (10), `D^γ · 10^L / (√K N₀) ≤ N`, with the parameters of Corollary 31, whose proof
says: "the inequality (10) thus holds once m exceeds a constant depending on c, θ, and ε". Here `D₀`
is the original inner dimension, `m = ⌈log_4 D₀⌉` (that is, `4^{m-1} < D₀ ≤ 4^m`), the `D` of (10)
is the padded `4^m`, `L = ⌈cm⌉`, `γ = θ ln(1/ρ_c)/ln 4`, and `D₀ ≤ N^ε` with `ε < R_c(γ)`. The
threshold `m₀` depends only on `c`, `θ`, `ε`. No hypothesis `ε > 0` is needed: for `ε ≤ 0` no
natural number `N` satisfies `2 ≤ D₀ ≤ N^ε`. -/
theorem eq_10 (c θ ε : ℝ) (hc : 10 < c) (hθ0 : 0 < θ) (hθ1 : θ < 0.9)
    (hε : ε < Rc c (gammaOf c θ)) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∀ D₀ N : ℕ, 4 ^ (m - 1) < D₀ → D₀ ≤ D m → (D₀ : ℝ) ≤ (N : ℝ) ^ ε →
        (D m : ℝ) ^ gammaOf c θ * (10 : ℝ) ^ levelsOf c m
            / (Real.sqrt (K (levelsOf c m) m) * (N0 (levelsOf c m) m : ℝ))
          ≤ (N : ℝ) := by
  have _ := hθ1 -- the corollary's hypothesis `θ < 0.9` is not needed for (10)
  rcases le_or_gt ε 0 with hε0 | hε0
  · exact ⟨0, fun m _ D₀ N hgt _ hthin => absurd (pos_of_le_rpow hgt hthin) hε0.not_gt⟩
  set γ : ℝ := gammaOf c θ
  obtain ⟨C, hC, hlhs⟩ := Corollary31.lhs10_le hc γ
  -- "As ε < R_c(γ) says that Λ < 4^{1/ε}"
  have hΛ0 : 0 < Real.exp (lnΛ c γ) := Real.exp_pos _
  have hΛ : Real.exp (lnΛ c γ) < (4 : ℝ) ^ (1 / ε) :=
    (eq_11_iff c γ ε hc.le (corollary_31_gamma_pos c θ hc hθ0).le hε0).2 hε
  -- "once m exceeds a constant": `(4^{1/ε}/Λ)^m ≥ C 4^{1/ε} √m`
  obtain ⟨m₀, hm₀⟩ := exists_mul_sqrt_le_pow (A := C * (4 : ℝ) ^ (1 / ε)) (by positivity)
    ((one_lt_div hΛ0).2 hΛ)
  refine ⟨m₀ + 1, fun m hm D₀ N hgt _ hthin => ?_⟩
  have hpow : (4 : ℝ) ^ (((m : ℝ) - 1) / ε) = ((4 : ℝ) ^ (1 / ε)) ^ m / (4 : ℝ) ^ (1 / ε) := by
    rw [sub_div, Real.rpow_sub (by norm_num), div_eq_mul_one_div (m : ℝ) ε, mul_comm,
      Real.rpow_mul (by norm_num), Real.rpow_natCast]
  calc lhs10 (levelsOf c m) m γ
      ≤ C * (Real.sqrt m * Real.exp (lnΛ c γ) ^ m) := hlhs m (by omega)
    _ = C * (4 : ℝ) ^ (1 / ε) * Real.sqrt m / ((4 : ℝ) ^ (1 / ε) / Real.exp (lnΛ c γ)) ^ m
          * (4 : ℝ) ^ (((m : ℝ) - 1) / ε) := by
        rw [hpow, div_pow]
        field_simp
    _ ≤ 1 * (4 : ℝ) ^ (((m : ℝ) - 1) / ε) := by
        gcongr
        exact (div_le_one (by positivity)).2 (hm₀ m (by omega))
    _ ≤ (N : ℝ) := by
        rw [one_mul]
        exact Corollary31.hypothesis (by omega) hε0 hgt hthin

/-! ### The corollary -/

/-- The expression (8) is `O(N² log² D / D^γ)`, in the given `D`, wherever (10) holds: by the step
on the boxes and by (10) this is so for `D = 4^m`, and the padding only affects the constant. -/
private lemma dominated_cost8 {c : ℝ} (hc : 10 < c) (θ : ℝ) {dom : Sizes → Prop}
    (hset : ∀ p, dom p → p.SetUp)
    (h10 : ∀ p, dom p → lhs10 (levelsOf c p.m) p.m (gammaOf c θ) ≤ p.N) :
    Dominated dom (fun p => cost8 (levelsOf c p.m) p.m (switchOf θ p.m) p.N)
      fun p => (p.N : ℝ) ^ 2 * Real.log p.D₀ ^ 2 / (p.D₀ : ℝ) ^ gammaOf c θ := by
  have hpadded : Dominated dom (fun p => cost8 (levelsOf c p.m) p.m (switchOf θ p.m) p.N)
      fun p => (D p.m : ℝ) ^ (-gammaOf c θ) * Real.log (D p.m) ^ 2 * (p.N : ℝ) ^ 2 :=
    dominated_cost8_of_eq_10 (Lof := levelsOf c) (tof := switchOf θ)
      (G := fun m => (D m : ℝ) ^ (-gammaOf c θ) * Real.log (D m) ^ 2)
      (Corollary31.first_term hc θ) (fun p hp => (hset p hp).m_pos)
      (fun p hp => le_mul_of_one_le_right (by positivity) (one_le_pow₀
        ((Nat.one_le_cast.2 (hset p hp).m_pos).trans (cast_le_log_cast_D p.m)))) h10
  refine (hpadded.trans (((padded_le (-gammaOf c θ) 2).mono_dom hset).mul_right
    fun _ _ => sq_nonneg _)).congr (fun _ _ => rfl) fun p _ => ?_
  rw [Real.rpow_neg (Nat.cast_nonneg _)]
  ring

/-- The cost of a query is `O(D^q log D)`, in the given `D`. -/
private lemma dominated_costQuery {c θ : ℝ} (hc : 10 < c) (hθ0 : 0 < θ) (hθ1 : θ < 0.9) :
    Dominated Sizes.SetUp (fun p => costQuery (levelsOf c p.m) p.m (switchOf θ p.m))
      fun p => (p.D₀ : ℝ) ^ qOf θ * Real.log p.D₀ :=
  ((Corollary31.query_cost hc hθ0 hθ1).comp Sizes.m fun _ hp => hp.m_pos).trans
    (by simpa only [pow_one] using padded_le (qOf θ) 1)

/-- The instances of Corollary 31 from a threshold `m₀` on: `2 ≤ D ≤ N^ε` and `m = ⌈log_4 D⌉ ≥ m₀`.
-/
structure Sizes.Corollary31 (ε : ℝ) (m₀ : ℕ) (p : Sizes) : Prop where
  setUp : p.SetUp
  thin : (p.D₀ : ℝ) ≤ (p.N : ℝ) ^ ε
  large : m₀ ≤ p.m

/-- Corollary 31, the cost bounds obtained from Theorem 30, for all large `m`. For `c > 10`,
`0 < θ < 0.9`, `ε < R_c(γ)` there are a constant `C` and a threshold `m₀`, depending only on `c`,
`θ`, `ε` ("The constants hidden in the O(·) depend on c, θ, and ε"), such that for all `2 ≤ D ≤ N^ε`
with `m = ⌈log_4 D⌉ ≥ m₀`, `L = ⌈cm⌉`, `t = ⌈θm⌉`: the hypothesis `N ≥ √K N₀` of Theorem 30 holds,
the expression (8) is at most `C N² log² D / D^γ`, and the query cost is at most `C D^q log D`, all
in terms of the original `D`. (The case `m < m₀` is `Corollary31.small_m`. No hypothesis `ε > 0` is
needed: for `ε ≤ 0` no natural number `N` satisfies `2 ≤ D₀ ≤ N^ε`.) -/
theorem Corollary31.costs {c θ ε : ℝ} (h : Admissible c θ ε) :
    ∃ (C : ℝ) (m₀ : ℕ), 0 ≤ C ∧ ∀ D₀ N m : ℕ, 2 ≤ D₀ → (D₀ : ℝ) ≤ (N : ℝ) ^ ε →
      m = ⌈Real.logb 4 (D₀ : ℝ)⌉₊ → m₀ ≤ m →
      sqrtKN0 (levelsOf c m) m ≤ N ∧
      cost8 (levelsOf c m) m (switchOf θ m) N
        ≤ C * ((N : ℝ) ^ 2 * Real.log (D₀ : ℝ) ^ 2 / (D₀ : ℝ) ^ gammaOf c θ) ∧
      costQuery (levelsOf c m) m (switchOf θ m) ≤ C * ((D₀ : ℝ) ^ qOf θ * Real.log (D₀ : ℝ)) := by
  obtain ⟨hc, hθ0, hθ1, hε⟩ := h
  obtain ⟨m₀, heq10⟩ := eq_10 c θ ε hc hθ0 hθ1 hε
  -- (10) holds for the instances of the corollary from the threshold on
  have h10 : ∀ p : Sizes, p.Corollary31 ε m₀ →
      lhs10 (levelsOf c p.m) p.m (gammaOf c θ) ≤ p.N :=
    fun p hp => heq10 p.m hp.large p.D₀ p.N hp.setUp.gt hp.setUp.le hp.thin
  have hpre := dominated_cost8 hc θ (fun p (hp : p.Corollary31 ε m₀) => hp.setUp) h10
  have hquery := (dominated_costQuery hc hθ0 hθ1).mono_dom
    fun p (hp : p.Corollary31 ε m₀) => hp.setUp
  obtain ⟨C, hC, hboth⟩ := hpre.exists_const_and hquery
    (fun p _ => div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    fun p hp => mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.log_nonneg (Nat.one_le_cast.2 (one_le_two.trans hp.setUp.two_le)))
  refine ⟨C, m₀, hC, fun D₀ N m hD hDN hm hm₀ => ?_⟩
  have hp : Sizes.Corollary31 ε m₀ ⟨D₀, N, m⟩ := ⟨⟨hD, hm⟩, hDN, hm₀⟩
  have hmL : m ≤ levelsOf c m := by have := ten_mul_le_levelsOf hc m; omega
  exact ⟨Equation10.tile_fits hmL (corollary_31_gamma_pos c θ hc hθ0).le (h10 ⟨D₀, N, m⟩ hp),
    hboth ⟨D₀, N, m⟩ hp⟩

/-- Proof of Corollary 31: "for smaller m the corollary again holds trivially": `D` is bounded, and
a query can compute an inner product. For `D₀ ≤ 4^{m₀}` the `D₀` operations of an inner product are
at most `C D₀^q log D₀`, with a constant `C` that depends only on `q` and `m₀`. -/
theorem Corollary31.small_m (q : ℝ) (hq : 0 ≤ q) (m₀ : ℕ) :
    ∃ C : ℝ, ∀ D₀ : ℕ, 2 ≤ D₀ → D₀ ≤ 4 ^ m₀ →
      (D₀ : ℝ) ≤ C * ((D₀ : ℝ) ^ q * Real.log (D₀ : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(4 : ℝ) ^ m₀ / Real.log 2, fun D₀ hD hD' => ?_⟩
  have hD2 : (2 : ℝ) ≤ D₀ := by exact_mod_cast hD
  have hpow : (1 : ℝ) ≤ (D₀ : ℝ) ^ q := Real.one_le_rpow (by linarith) hq
  have hlog : Real.log 2 ≤ Real.log (D₀ : ℝ) := Real.log_le_log (by norm_num) hD2
  have hle : (D₀ : ℝ) ≤ (4 : ℝ) ^ m₀ := by exact_mod_cast hD'
  calc (D₀ : ℝ) ≤ (4 : ℝ) ^ m₀ := hle
    _ = (4 : ℝ) ^ m₀ / Real.log 2 * (1 * Real.log 2) := by field_simp
    _ ≤ (4 : ℝ) ^ m₀ / Real.log 2 * ((D₀ : ℝ) ^ q * Real.log (D₀ : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hpow hlog hlog2.le (by linarith)) (by positivity)

end ThreeSumApsp

end
end

section

/-!
# Bounds on the partial sums (proof of Theorem 30, "Word size")

"every value we compute is a sum of at most 10^m products of two such numbers".  A routine that adds
up numbers one after the other holds, at every moment, the sum of an initial part of a list.  This
file bounds all these sums, for two encodings whose entries are at most A and B in absolute value.

* What the dynamic program of Lemma 29 computes for a cube with e stars is at most 10^e A B
  (`abs_dpValue_le`), and so is every sum of an initial part of the ten values that it adds up
  for the cube (`abs_dp_partial_sum_le`).
* The numbers that a query adds up stand for disjoint sets of leaves contributing to its output
  string η (the paper's w), of which there are 10^m (`Lemma28.card_leaves`); so every sum of an
  initial part of them is at most 10^m A B (`abs_query_partial_sum_le`).
-/

public section

namespace ThreeSumApsp.Spec

variable {L : ℕ} {encA encB : Leaf L → ℤ} {A B : ℤ} (hA : ∀ τ, |encA τ| ≤ A)
  (hB : ∀ τ, |encB τ| ≤ B)

include hA hB

/-! ## The dynamic program of Lemma 29 -/

/-- A B ≥ 0 for bounds A, B on the two arrays. -/
theorem mul_nonneg_of_abs_le : 0 ≤ A * B :=
  mul_nonneg ((abs_nonneg _).trans (hA fun _ => Term.P0))
    ((abs_nonneg _).trans (hB fun _ => Term.P0))

/-- The product at a leaf is at most A B in absolute value. -/
private theorem abs_mul_le (τ : Leaf L) : |encA τ * encB τ| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul (hA τ) (hB τ) (abs_nonneg _) ((abs_nonneg _).trans (hA τ))

/-- What the dynamic program computes at depth e is at most 10^e A B in absolute value. -/
theorem abs_dpValue_le (e : ℕ) (π : Cube L) : |dpValue encA encB e π| ≤ 10 ^ e * (A * B) := by
  have hAB := mul_nonneg_of_abs_le hA hB
  induction e generalizing π with
  | zero =>
    rw [dpValue, pow_zero, one_mul]
    exact abs_mul_le hA hB _
  | succ e ih =>
    rw [dpValue]
    split_ifs with h
    · calc |∑ lam : Term, dpValue encA encB e (Cube.replace π ((Cube.starLevels π).max' h) lam)|
          ≤ ∑ lam : Term, |dpValue encA encB e (Cube.replace π ((Cube.starLevels π).max' h) lam)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _lam : Term, 10 ^ e * (A * B) := Finset.sum_le_sum fun lam _ => ih _
        _ = 10 ^ (e + 1) * (A * B) := by
            rw [Finset.sum_const, Finset.card_univ, card_term, nsmul_eq_mul]
            push_cast
            ring
    · rw [abs_zero]
      positivity

/-- What the dynamic program on digits computes for a cube at depth e is at most 10^e A B in
absolute value. -/
private theorem abs_dpValueD_le (e : ℕ) (π : Cube L) :
    |dpValueD (arrT encA) (arrT encB) e (digitsC π)| ≤ 10 ^ e * (A * B) := by
  rw [dpValueD_digitsC]
  exact abs_dpValue_le hA hB e π

/-- The ten values that the dynamic program adds up for a box with e + 1 stars (the proof of Lemma
29), the star at position ℓ being replaced by the ten terms in the order of their digits: every sum
of an initial part of them is at most 10^{e+1} A B. -/
theorem abs_dp_partial_sum_le (e : ℕ) (π : Cube L) (ℓ : Fin L) (k : ℕ) :
    |((tenValues (dpValueD (arrT encA) (arrT encB) e) (digitsC π) ℓ).take k).sum|
      ≤ 10 ^ (e + 1) * (A * B) := by
  refine (List.abs_sum_take_map_le (List.range 10) _ (B := 10 ^ e * (A * B))
    (fun d hd => ?_) k).trans
    (le_of_eq ?_)
  · -- each of the ten strings is a cube
    have hd' : d < 10 := List.mem_range.mp hd
    have hcube : (digitsC π).set ℓ d = digitsC (Cube.replace π ℓ (termOfIdx ⟨d, hd'⟩)) := by
      rw [digitsC_replace]
      exact congrArg _ (congrArg Fin.val (termEquiv.apply_symm_apply ⟨d, hd'⟩).symm)
    rw [hcube]
    exact abs_dpValueD_le hA hB e _
  · rw [List.length_range]
    push_cast
    ring

/-! ## A query -/

/-- Every sum of an initial part of the numbers that a query adds up is at most 10^m A B in absolute
value: the numbers stand for disjoint sets of leaves contributing to η, of which there are 10^m. -/
theorem abs_query_partial_sum_le {m t : ℕ} (ht : t ≤ m) {η : OutStr L}
    (hη : (innerSetO η).card = m) (k : ℕ) :
    |((queryTerms m t (arrT encA) (arrT encB) (storedD (arrT encA) (arrT encB))
        (digitsO η)).take k).sum| ≤ 10 ^ m * (A * B) := by
  have hcount : ((lowLeaves m t η).card : ℤ)
      + ∑ π ∈ (Vsets m t η).biUnion (BV η), ((Cube.leaves π).card : ℤ) = 10 ^ m := by
    exact_mod_cast Lemma28.card_leaves m t ht η hη
  refine (List.abs_sum_take_le_sum_abs _ k).trans ?_
  rw [queryTerms, List.map_append, List.sum_append, List.map_map, List.map_map,
    sum_lowList ht hη, sum_boxesOf ht hη]
  calc _ ≤ ∑ _τ ∈ lowLeaves m t η, A * B
        + ∑ π ∈ (Vsets m t η).biUnion (BV η), ((Cube.leaves π).card : ℤ) * (A * B) := by
        refine add_le_add (Finset.sum_le_sum fun τ _ => ?_) (Finset.sum_le_sum fun π _ => ?_)
        · -- a leaf stands for itself
          simp only [Function.comp]
          rw [leafProduct_digitsT]
          exact abs_mul_le hA hB τ
        · -- a box with e stars stands for its 10^e leaves
          simp only [Function.comp, storedD]
          rw [Cube.card_leaves, card_starLevels]
          push_cast
          exact abs_dpValueD_le hA hB _ π
    _ = 10 ^ m * (A * B) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, ← add_mul, hcount]

end ThreeSumApsp.Spec

end
end

section

/-!
# Rational parameters for Corollary 31

Corollary 31 has real parameters `c > 10` and `0 < θ < 0.9`, and a real `ε < R_c(γ)` with
`γ = θ ln(1/ρ_c)/ln 4`. A program can only contain rational numbers. This file shows that the
parameters can be replaced by rational ones without loss (`exists_rat_params`): first a rational
`c' > c` so close to `c` that `ε` is still below `R_{c'}(γ)`, by continuity (`continuousAt_Rc`);
then a rational `θ' < θ` so close to `θ` that the exponent `γ` of `c'` and `θ'` is still at least
that of `c` and `θ`. A smaller `θ` makes `q` smaller and `R_{c'}(γ)` larger. The file also writes
the numbers `⌈c m⌉` and `⌈θ m⌉` for rational parameters in integer arithmetic (`levelsOf_div`,
`switchOf_div`).
-/

@[expose] public section

namespace ThreeSumApsp

/-- Between two real numbers, the smaller of which is not negative, lies a quotient of two natural
numbers. -/
private lemma exists_nat_div_btwn {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    ∃ a b : ℕ, 1 ≤ b ∧ x < (a : ℝ) / b ∧ (a : ℝ) / b < y := by
  obtain ⟨r, hxr, hry⟩ := exists_rat_btwn hxy
  have hr : 0 ≤ r := by exact_mod_cast hx.trans hxr.le
  have hcast : ((r.num.toNat : ℕ) : ℝ) / (r.den : ℝ) = r := by
    rw [Rat.cast_def, ← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.2 hr)]
  exact ⟨r.num.toNat, r.den, r.den_pos, hcast ▸ hxr, hcast ▸ hry⟩

/-- With `θ` fixed, `R_c(γ)` is continuous in `c`. -/
private lemma continuousAt_Rc {c θ : ℝ} (hc : 10 < c) (hθ : 0 < θ) :
    ContinuousAt (fun x : ℝ => Rc x (gammaOf x θ)) c := by
  have hc0 : c ≠ 0 := by linarith
  have hc9 : (c - 1) / 9 ≠ 0 := by linarith
  have hgamma : ContinuousAt (fun x : ℝ => gammaOf x θ) c := by
    simp only [gammaOf, one_div_rhoC]
    exact (continuousAt_const.mul
      (((continuousAt_id.sub continuousAt_const).div_const 9).log hc9)).div_const _
  have hentropy : ContinuousAt (fun x : ℝ => entropy (1 / x)) c :=
    entropy_continuous.continuousAt.comp (continuousAt_const.div continuousAt_id hc0)
  have hlnΛ : ContinuousAt (fun x : ℝ => lnΛ x (gammaOf x θ)) c := by
    unfold lnΛ
    fun_prop
  exact continuousAt_const.div hlnΛ (lnΛ_pos c _ hc.le (corollary_31_gamma_pos c θ hc hθ).le).ne'

/-- The rational numbers `a/b` and `p/q` can take the place of the parameters `c` and `θ` of
Corollary 31, for the same `ε`. -/
structure RatApprox (c θ ε : ℝ) (a b p q : ℕ) : Prop where
  b_pos : 1 ≤ b
  q_pos : 1 ≤ q
  /-- `a/b > 10`, in the natural numbers. -/
  ratio_gt : 10 * b < a
  /-- `p/q > 0`, in the natural numbers. -/
  p_pos : 1 ≤ p
  /-- `p/q < 0.9`, in the natural numbers. -/
  switch_lt : 10 * p < 9 * q
  /-- The hypotheses of Corollary 31 hold for `a/b`, `p/q` and `ε`. -/
  admissible : Admissible ((a : ℝ) / b) ((p : ℝ) / q) ε
  /-- The exponent `γ` does not get smaller. -/
  gamma_le : gammaOf c θ ≤ gammaOf ((a : ℝ) / b) ((p : ℝ) / q)
  /-- The exponent `q` does not get larger. -/
  qOf_le : qOf ((p : ℝ) / q) ≤ qOf θ

/-- A rational `c' = a/b` above `c` for which `ε` is still below `R_{c'}(γ)`, at the same `θ`. -/
private lemma exists_rat_ratio {c θ ε : ℝ} (h : Admissible c θ ε) :
    ∃ a b : ℕ, 1 ≤ b ∧ c < (a : ℝ) / b ∧ ε < Rc ((a : ℝ) / b) (gammaOf ((a : ℝ) / b) θ) := by
  have hc := h.c_gt
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    ((continuousAt_Rc hc h.θ_pos).tendsto.eventually_const_lt h.thin)
  obtain ⟨a, b, hb, hca, hac⟩ := exists_nat_div_btwn (x := c) (y := c + δ) (by linarith)
    (by linarith)
  exact ⟨a, b, hb, hca, hball (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)⟩

/-- **Rational parameters suffice.** For `c`, `θ`, `ε` as in Corollary 31 there are rational numbers
`c' = a/b > c` and `θ' = p/q < θ` that satisfy the hypotheses of the corollary with the same `ε`,
and whose exponents are no worse: `γ(c', θ') ≥ γ(c, θ)` and `q(θ') ≤ q(θ)`. -/
theorem exists_rat_params {c θ ε : ℝ} (h : Admissible c θ ε) :
    ∃ a b p q : ℕ, RatApprox c θ ε a b p q := by
  obtain ⟨a, b, hb, hca, hε'⟩ := exists_rat_ratio h
  obtain ⟨hc, hθ0, hθ1, -⟩ := h
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hc' : (10 : ℝ) < (a : ℝ) / b := hc.trans hca
  have hlog' := log_inv_rhoC_pos hc'
  -- a rational `θ'` between `θ ln(1/ρ_c)/ln(1/ρ_{c'})` and `θ`
  have hlow : θ * Real.log (1 / rhoC c) / Real.log (1 / rhoC ((a : ℝ) / b)) < θ :=
    (div_lt_iff₀ hlog').2 (mul_lt_mul_of_pos_left (log_inv_rhoC_lt hc hca) hθ0)
  obtain ⟨p, q, hq, hlp, hpθ⟩ := exists_nat_div_btwn
    (div_nonneg (mul_nonneg hθ0.le (log_inv_rhoC_pos hc).le) hlog'.le) hlow
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hθ'0 : (0 : ℝ) < (p : ℝ) / q :=
    (div_nonneg (mul_nonneg hθ0.le (log_inv_rhoC_pos hc).le) hlog'.le).trans_lt hlp
  have hθ'1 : (p : ℝ) / q < 0.9 := hpθ.trans hθ1
  -- `γ` gets smaller with `θ`, so `R_{c'}(γ)` gets larger
  have hγ' := corollary_31_gamma_pos _ _ hc' hθ'0
  have hγlt : gammaOf ((a : ℝ) / b) ((p : ℝ) / q) < gammaOf ((a : ℝ) / b) θ :=
    gammaOf_strictMono _ hc' hpθ
  have hthin := hε'.trans (Rc_strictAntiOn_right _ hc'.le (Set.mem_Ici.2 hγ'.le)
    (Set.mem_Ici.2 (hγ'.trans hγlt).le) hγlt)
  refine ⟨a, b, p, q, hb, hq, ?_, ?_, ?_, ⟨hc', hθ'0, hθ'1, hthin⟩, ?_,
    (qOf_strictMonoOn ⟨hθ'0.le, hθ'1.le⟩ ⟨hθ0.le, hθ1.le⟩ hpθ).le⟩
  · exact_mod_cast (lt_div_iff₀ hb').1 hc'
  · exact Nat.pos_of_ne_zero fun hp => by simp [hp] at hθ'0
  · have hpq : (10 : ℝ) * p < 9 * q := by linarith [(div_lt_iff₀ hq').1 hθ'1]
    exact_mod_cast hpq
  · exact div_le_div_of_nonneg_right ((div_lt_iff₀ hlog').1 hlp).le log_four_pos.le

/-- `L = ⌈c m⌉` for a rational `c = a/b`. -/
theorem levelsOf_div (a m : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    levelsOf ((a : ℝ) / b) m = (a * m + b - 1) / b := by
  unfold levelsOf
  rw [← Nat.ceilDiv_eq_add_pred_div, ← Nat.ceil_div_eq_ceilDiv (a * m) hb]
  congr 1
  push_cast
  ring

/-- `t = ⌈θ m⌉` for a rational `θ = p/q`. -/
theorem switchOf_div (p m : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    switchOf ((p : ℝ) / q) m = (p * m + q - 1) / q := by
  unfold switchOf
  rw [← Nat.ceilDiv_eq_add_pred_div, ← Nat.ceil_div_eq_ceilDiv (p * m) hq]
  congr 1
  push_cast
  ring

end ThreeSumApsp

end
end

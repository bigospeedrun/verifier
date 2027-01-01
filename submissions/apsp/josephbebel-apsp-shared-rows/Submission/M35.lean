module

public import Mathlib.Data.List.Sort
public import Mathlib.Data.Nat.Log
public import Submission.EndStatement
public import Submission.M10
public import Submission.M11
public import Submission.M12
public import Submission.M13
public import Submission.M15
public import Submission.M20
public meta import Submission.M3
public import Submission.M36
public meta import Submission.M4
public import Submission.M5
public meta import Submission.M8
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
# 3SUM from Convolution-3SUM: what the lists that the first routines produce stand for

Theorem 21(a), after [CH20, Theorem 5.1].  The routines that run before the
recursion trees produce lists: the table of binary digits (`bitTable`), the selections by digits
(`pickList`), the distinct values with their multiplicities, and the doubles of the repeated values
(`twiceList`). This file has no program.  It shows that these lists represent the sets from which
the reduction makes its three-set inputs.

* A selection by one digit is `ChanHe.splitA`, a selection by two digits is `ChanHe.splitB`
  (`pick_splitA`, `pick_splitB`).
* `Values n X D C` says that `D` lists the distinct values of the input `X` and `C` how often each
  occurs.  Then `twiceList D C` represents `ChanHe.twiceSet` (`Values.twice`), and the test of
  zeroThree decides whether 0 occurs at least three times (`Values.zeroThree`).
-/

@[expose] public section

namespace Light.Sec3.ChanHe

open ThreeSumApsp ThreeSumApsp.ChanHe ThreeSumApsp.Spec Finset

/-! ## The table of binary digits -/

/-- A binary digit of the label of a number, as an integer. -/
def bitOf (V β : ℕ) (x : ℤ) : ℤ := if (lab V x).testBit β then 1 else 0

/-- The `Λ` lowest binary digits of `z`. -/
def bitRow (Λ z : ℕ) : List ℤ := (List.range Λ).map fun β => if z.testBit β then 1 else 0

@[simp] theorem length_bitRow (Λ z : ℕ) : (bitRow Λ z).length = Λ := by simp [bitRow]

/-- The table begins with the digits of the first label. -/
theorem bitTable_cons (V Λ : ℕ) (x : ℤ) (L : List ℤ) :
    bitTable V Λ (x :: L) = bitRow Λ (lab V x) ++ bitTable V Λ L := by
  simp [bitTable, bitRow]

/-- The table ends with the digits of the last label. -/
theorem bitTable_append (V Λ : ℕ) (L : List ℤ) (x : ℤ) :
    bitTable V Λ (L ++ [x]) = bitTable V Λ L ++ bitRow Λ (lab V x) := by
  simp [bitTable, bitRow, List.flatMap_append]

/-- The table has `Λ` cells for each number. -/
theorem length_bitTable (V Λ : ℕ) (L : List ℤ) : (bitTable V Λ L).length = L.length * Λ := by
  induction L with
  | nil => simp [bitTable]
  | cons x L ih =>
    rw [bitTable_cons, List.length_append, ih, length_bitRow, List.length_cons, Nat.succ_mul,
      Nat.add_comm]

/-- Cell `i Λ + β` of the table holds digit `β` of the label of the `i`-th number. -/
theorem getD_bitTable (V Λ : ℕ) (L : List ℤ) {i β : ℕ} (hi : i < L.length) (hβ : β < Λ) :
    (bitTable V Λ L).getD (i * Λ + β) 0 = bitOf V β (L.getD i 0) := by
  induction L generalizing i with
  | nil => simp at hi
  | cons x L ih =>
    rw [bitTable_cons]
    cases i with
    | zero =>
      rw [List.getD_append _ _ _ _ (by simpa using hβ)]
      simp [bitRow, List.getD_eq_getElem?_getD, hβ, bitOf]
    | succ i =>
      rw [List.getD_append_right _ _ _ _ (by rw [length_bitRow, Nat.succ_mul]; omega),
        length_bitRow, show (i + 1) * Λ + β - Λ = i * Λ + β by rw [Nat.succ_mul]; omega,
        ih (by simpa using hi), List.getD_cons_succ]

/-! ## Selecting by binary digits -/

/-- A filter written with positions. -/
theorem filter_by_position (L : List ℤ) (q : ℤ → Bool) :
    ((List.range L.length).filter fun i => q (L.getD i 0)).map (fun i => L.getD i 0) =
      L.filter q := by
  have hL : L = (List.range L.length).map fun i => L.getD i 0 := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  conv_rhs => rw [hL, List.filter_map]
  rfl

/-- The selection by cells of the table of digits is a filter of the list. -/
theorem pickList_eq (V Λ : ℕ) {β β' : ℕ} (hβ : β < Λ) (hβ' : β' < Λ) (b b' two : ℤ) (L : List ℤ) :
    pickList Λ β β' b b' two L (bitTable V Λ L) =
      L.filter fun x => decide (bitOf V β x = b ∧ (two = 0 ∨ bitOf V β' x = b')) := by
  rw [← filter_by_position L]
  unfold pickList
  congr 1
  refine List.filter_congr fun i hi => ?_
  have hi' : i < L.length := List.mem_range.1 hi
  rw [getD_bitTable V Λ L hi' hβ, getD_bitTable V Λ L hi' hβ']

/-- The digit as an integer, against the digit as a Boolean. -/
theorem bitOf_eq_iff (V β : ℕ) (x : ℤ) (v : Bool) :
    bitOf V β x = (if v then 1 else 0) ↔ (lab V x).testBit β = v := by
  unfold bitOf
  cases v <;> cases (lab V x).testBit β <;> simp

/-- The selection by one digit gives the set `splitA`. -/
theorem pick_splitA (V Λ : ℕ) {β β' : ℕ} (hβ : β < Λ) (hβ' : β' < Λ) (v : Bool) (b' : ℤ)
    {L : List ℤ} (hL : L.Nodup) :
    (pickList Λ β β' (if v then 1 else 0) b' 0 L (bitTable V Λ L)).Nodup ∧
      (pickList Λ β β' (if v then 1 else 0) b' 0 L (bitTable V Λ L)).toFinset =
        splitA V β v L.toFinset := by
  rw [pickList_eq V Λ hβ hβ']
  refine ⟨hL.filter _, ?_⟩
  ext x
  simp [splitA, bitOf_eq_iff]

/-- The selection by two digits gives the set `splitB`. -/
theorem pick_splitB (V Λ : ℕ) {β β' : ℕ} (hβ : β < Λ) (hβ' : β' < Λ) (v w : Bool) {L : List ℤ}
    (hL : L.Nodup) :
    (pickList Λ β β' (if !v then 1 else 0) (if w then 1 else 0) 1 L (bitTable V Λ L)).Nodup ∧
      (pickList Λ β β' (if !v then 1 else 0) (if w then 1 else 0) 1 L (bitTable V Λ L)).toFinset =
        splitB V β β' v w L.toFinset := by
  rw [pickList_eq V Λ hβ hβ']
  refine ⟨hL.filter _, ?_⟩
  ext x
  simp only [List.toFinset_filter, Finset.mem_filter, List.mem_toFinset, decide_eq_true_eq,
    bitOf_eq_iff, splitB]
  simp

/-- A selection is not longer than the list. -/
theorem length_pickList_le (Λ β β' : ℕ) (b b' two : ℤ) (L BT : List ℤ) :
    (pickList Λ β β' b b' two L BT).length ≤ L.length := by
  unfold pickList
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

/-! ## The values of the input and how often they occur -/

/-- A list of `n` numbers is the list of the values of its vector. -/
theorem eq_ofFn_vecOf {n : ℕ} {X : List ℤ} (hX : X.length = n) : X = List.ofFn (vecOf n X) := by
  refine List.ext_getElem (by simp [hX]) fun i h1 h2 => ?_
  simp [vecOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]

/-- The set of the members of a list of `n` numbers is the image of its vector. -/
theorem toFinset_eq_image {n : ℕ} {X : List ℤ} (hX : X.length = n) :
    X.toFinset = univ.image (vecOf n X) := by
  conv_lhs => rw [eq_ofFn_vecOf hX]
  ext a
  simp [List.mem_ofFn]

/-- How often a value occurs in a list of `n` numbers, in terms of its vector. -/
theorem count_eq_card {n : ℕ} {X : List ℤ} (hX : X.length = n) (a : ℤ) :
    X.count a = #{i : Fin n | vecOf n X i = a} := by
  conv_lhs => rw [eq_ofFn_vecOf hX]
  exact List.count_ofFn _ a

/-- `D` lists the distinct values of the input `X`, and `C` how often each occurs. -/
structure Values (n : ℕ) (X D C : List ℤ) : Prop where
  /-- No value stands twice. -/
  nodup : D.Nodup
  /-- The members of `D` are the values of the input. -/
  values : D.toFinset = univ.image (vecOf n X)
  /-- `C` says at how many positions each value stands. -/
  counts : C = D.map fun a => ((#{i : Fin n | vecOf n X i = a} : ℕ) : ℤ)

/-- The distinct values of a rearrangement of the input, with how often each occurs there. -/
theorem Values.of_perm {n : ℕ} {X Ls D : List ℤ} (hX : X.length = n) (hp : Ls.Perm X)
    (hD : D.Nodup) (hv : D.toFinset = Ls.toFinset) :
    Values n X D (D.map fun a => (Ls.count a : ℤ)) :=
  ⟨hD, by rw [hv, List.toFinset_eq_of_perm _ _ hp, toFinset_eq_image hX],
    List.map_congr_left fun a _ => by rw [hp.count_eq, count_eq_card hX]⟩

/-- There are at most `n` distinct values. -/
theorem Values.length_le {n : ℕ} {X D C : List ℤ} (h : Values n X D C) : D.length ≤ n := by
  rw [← List.toFinset_card_of_nodup h.nodup, h.values]
  exact card_image_univ_le _

/-- The pairs of a value and the number of its occurrences. -/
theorem Values.zip {n : ℕ} {X D C : List ℤ} (h : Values n X D C) :
    D.zip C = D.map fun a => (a, ((#{i : Fin n | vecOf n X i = a} : ℕ) : ℤ)) := by
  rw [h.counts]
  exact List.map_prod_left_eq_zip.symm

/-- The doubles of the repeated values. -/
theorem Values.twice {n : ℕ} {X D C : List ℤ} (h : Values n X D C) :
    (twiceList D C).Nodup ∧ (twiceList D C).toFinset = twiceSet (vecOf n X) := by
  have hfilter : twiceList D C =
      (D.filter fun a => decide (a ≠ 0 ∧ 2 ≤ #{i : Fin n | vecOf n X i = a})).map
        fun a => 2 * a := by
    unfold twiceList
    rw [h.zip, List.filter_map, List.map_map]
    congr 1
    refine List.filter_congr fun a _ => ?_
    simp only [Function.comp, decide_eq_decide]
    exact and_congr_right fun _ => by norm_cast
  rw [hfilter]
  refine ⟨(h.nodup.filter _).map fun a b hab => by simpa using hab, ?_⟩
  have hmem : ∀ a : ℤ, a ∈ D ↔ a ∈ univ.image (vecOf n X) := fun a => by
    rw [← h.values, List.mem_toFinset]
  ext y
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq, twiceSet,
    Finset.mem_image, Finset.mem_filter, hmem]

/-- There are at most as many doubles as values. -/
theorem length_twiceList_le (D C : List ℤ) : (twiceList D C).length ≤ D.length := by
  unfold twiceList
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp [List.length_zip])

/-- Whether 0 occurs at least three times. -/
theorem Values.zeroThree {n : ℕ} {X D C : List ℤ} (h : Values n X D C) :
    (∃ q ∈ D.zip C, q.1 = 0 ∧ 3 ≤ q.2) ↔ 3 ≤ #{i : Fin n | vecOf n X i = 0} := by
  rw [h.zip]
  constructor
  · rintro ⟨q, hq, h0, h3⟩
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hq
    simp only at h0 h3
    subst h0
    exact_mod_cast h3
  · intro h3
    have hne : (#{i : Fin n | vecOf n X i = 0}) ≠ 0 := by omega
    obtain ⟨i, hi⟩ := Finset.card_ne_zero.1 hne
    have hi' : vecOf n X i = 0 := (Finset.mem_filter.1 hi).2
    have h0 : (0 : ℤ) ∈ D := by
      rw [← List.mem_toFinset, h.values]
      exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi'⟩
    exact ⟨_, List.mem_map.2 ⟨0, h0, rfl⟩, rfl, Int.ofNat_le.2 h3⟩

end Light.Sec3.ChanHe

end
end

section

/-!
# 3SUM from Convolution-3SUM: binary digits of the labels, and selection by digits

Theorem 21(a), after [CH20, Theorem 5.1].  The reduction for n numbers
splits the set of the values by one or two binary digits of the labels x + V (`ChanHe.splitA`,
`ChanHe.splitB`).  Two routines do this.

* pick copies the elements whose digits at one or two given positions have given values
  (`pick_spec`, with `pickRound_runs` for one round).  What it has written after the first i
  elements is `pickPart`, and `Pick.Ctx.step` says how one more element changes it, in terms of the
  cells that the program reads.
* bits writes the table of the binary digits of the labels, Λ cells for each element (`bits_spec`,
  with `bitsElem_ends` for one element).  It first computes 2^Λ by doubling (`bitsPow_ends`).  The
  digits of one label are found from the top down: the rest of the label is doubled, and the digit
  is 1 if the result reaches 2^Λ (`bitsRow_ends`).

Where the body of a loop is a block, the goal of a round is `s.Runs lim σ R`.  This is a pair, which
says that the block s, started in σ, stays within the limits, and that R holds of the state after
it.  A procedure returns what its local 0 holds at the end.
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Sec3.ChanHe

open ThreeSumApsp.Spec ThreeSumApsp.ChanHe

variable {lim : Limits} {P : Program} {d : ℕ}

/-! ## pick -/

/-- What pick has written after it has seen the first i elements. -/
def pickPart (Λ β β' : ℕ) (x x' two : ℤ) (L BT : List ℤ) (i : ℕ) : List ℤ :=
  passList
    (fun i => decide (BT.getD (i * Λ + β) 0 = x ∧ (two = 0 ∨ BT.getD (i * Λ + β') 0 = x')))
    (fun i => L.getD i 0) (List.range L.length) i

/-- One more element: it is written if its digit β is x and, in case two is not 0, its digit β' is
x'. -/
theorem pickPart_succ (Λ β β' : ℕ) (x x' two : ℤ) {L : List ℤ} (BT : List ℤ) {i : ℕ}
    (hi : i < L.length) :
    pickPart Λ β β' x x' two L BT (i + 1) =
      if BT.getD (i * Λ + β) 0 = x ∧ (two = 0 ∨ BT.getD (i * Λ + β') 0 = x') then
        pickPart Λ β β' x x' two L BT i ++ [L.getD i 0]
      else pickPart Λ β β' x x' two L BT i := by
  have hi' : i < (List.range L.length).length := by simpa using hi
  split_ifs with h
  · exact (passList_succ_of _ hi' (by simpa using h)).trans (by simp [pickPart])
  · exact passList_succ_of_not _ hi' (by simpa using h)

/-- At the end all the selected elements are written. -/
theorem pickPart_length (Λ β β' : ℕ) (x x' two : ℤ) (L BT : List ℤ) :
    pickPart Λ β β' x x' two L BT L.length = pickList Λ β β' x x' two L BT := by
  have h := passList_length
    (fun i => decide (BT.getD (i * Λ + β) 0 = x ∧ (two = 0 ∨ BT.getD (i * Λ + β') 0 = x')))
    (fun i => L.getD i 0) (List.range L.length)
  rwa [List.length_range] at h

namespace Pick

/-- The locals of pick.  The arguments: len, s, bt, Λ, the first position β and digit x, the second
position β' and digit x', the number two, which is 0 if only the first digit counts, and out.  Then
the counter, the number of cells written, and the address of the digits of the current element. -/
abbrev Len : ℕ := 0
@[inherit_doc Len] abbrev Src : ℕ := 1
@[inherit_doc Len] abbrev Table : ℕ := 2
@[inherit_doc Len] abbrev Width : ℕ := 3
@[inherit_doc Len] abbrev PosA : ℕ := 4
@[inherit_doc Len] abbrev DigitA : ℕ := 5
@[inherit_doc Len] abbrev PosB : ℕ := 6
@[inherit_doc Len] abbrev DigitB : ℕ := 7
@[inherit_doc Len] abbrev Two : ℕ := 8
@[inherit_doc Len] abbrev Out : ℕ := 9
@[inherit_doc Len] abbrev Idx : ℕ := 10
@[inherit_doc Len] abbrev Written : ℕ := 11
@[inherit_doc Len] abbrev Row : ℕ := 12

end Pick

open Pick in
/-- The current element is selected. -/
def pickTake : Stmt :=
  .store (v Out +' v Written) (M (v Src +' v Idx)) ;;
  .set Written (v Written +' k 1)

open Pick in
/-- The end of a round of pick. -/
def pickNext : Stmt :=
  .set Row (v Row +' v Width) ;;
  .set Idx (v Idx +' k 1)

open Pick in
/-- One round of pick. -/
def pickRound : Stmt :=
  .ite (M (v Row +' v PosA) =' v DigitA)
    (.ite (v Two =' k 0) pickTake (.ite (M (v Row +' v PosB) =' v DigitB) pickTake .skip))
    .skip ;;
  pickNext

open Pick in
/-- pick(len, s, bt, Λ, β, x, β', x', two, out): len numbers stand at s, and the table of their
digits at bt.  Copies to out the numbers whose digit β is x and, unless two is 0, whose digit β' is
x', and returns how many there are. -/
def pickBody : Stmt :=
  .set Idx (k 0) ;;
  .set Written (k 0) ;;
  .set Row (v Table) ;;
  .while (v Idx <' v Len) pickRound ;;
  .set Len (v Written)

/-- One more element, in terms of the cells that the program reads. -/
theorem Pick.Ctx.step {μ μ' : ℕ → ℤ} {s bt out Λ β β' i : ℕ} {L BT : List ℤ}
    (C : Pick.Ctx lim μ s bt out Λ β β' L BT) (hsame : SameOutside μ μ' out L.length)
    (hi : i < L.length) (x x' two : ℤ) :
    pickPart Λ β β' x x' two L BT (i + 1) =
      if μ' (bt + i * Λ + β) = x ∧ (two = 0 ∨ μ' (bt + i * Λ + β') = x') then
        pickPart Λ β β' x x' two L BT i ++ [μ' (s + i)]
      else pickPart Λ β β' x x' two L BT i := by
  light_facts C
  have hrows : i * Λ + Λ ≤ L.length * Λ := Nat.mul_add_le_mul hi le_rfl
  have hread : ∀ γ < Λ, μ' (bt + i * Λ + γ) = BT.getD (i * Λ + γ) 0 := fun γ hγ => by
    rw [hsame _ (by omega), Nat.add_assoc]
    exact C.segTable.getD (by have := C.lenTable; omega) 0
  rw [hread β C.posA, hread β' C.posB, hsame (s + i) (by omega), C.segSrc.getD hi 0]
  exact pickPart_succ Λ β β' x x' two BT hi

/-- The invariant of the loop of pick before round number i: the elements selected among the first i
stand at out, no cell outside the output has changed, and Row holds the address bt + iΛ of the
digits of element i, which is called row. -/
def PickInv (μ : ℕ → ℤ) (s bt out Λ β β' : ℕ) (x x' two : ℤ) (L BT : List ℤ) (i : ℕ)
    (σ : State) : Prop :=
  ∃ (μ' : ℕ → ℤ) (row : ℕ), row = bt + i * Λ ∧
    σ = ⟨frame [L.length, s, bt, Λ, β, x, β', x', two, out, i,
      (pickPart Λ β β' x x' two L BT i).length, row], μ'⟩ ∧
    Seg μ' out (pickPart Λ β β' x x' two L BT i) ∧ SameOutside μ μ' out L.length

/-- One round of pick keeps the invariant. -/
theorem pickRound_runs {μ : ℕ → ℤ} {s bt out Λ β β' i : ℕ} {x x' two : ℤ} {L BT : List ℤ}
    (C : Pick.Ctx lim μ s bt out Λ β β' L BT) (hi : i < L.length) {σ : State}
    (hI : PickInv μ s bt out Λ β β' x x' two L BT i σ) :
    pickRound.Runs lim σ (PickInv μ s bt out Λ β β' x x' two L BT (i + 1)) := by
  obtain ⟨μ', row, hrow, rfl, hseg, hsame⟩ := hI
  have hstep := C.step hsame hi x x' two
  rw [← hrow] at hstep
  have hnext : row + Λ = bt + (i + 1) * Λ := by rw [hrow, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  -- what the addresses are compared with
  light_facts C
  have hle : (pickPart Λ β β' x x' two L BT i).length ≤ i := length_passList_le _ _ _ _
  have hrows : i * Λ + Λ ≤ L.length * Λ := Nat.mul_add_le_mul hi le_rfl
  by_cases hA : μ' (row + β) ≠ x
  · -- the first digit differs: pickNext
    rw [if_neg (by simp [hA])] at hstep
    exact ⟨by light_side [pickRound, pickNext, hA], μ', row + Λ, hnext,
      by simp [pickRound, pickNext, update_frame_setLocal, hA, hstep], hstep ▸ hseg, hsame⟩
  rw [not_not] at hA
  by_cases hsel : two = 0 ∨ μ' (row + β') = x'
  · -- selected, by the test of Two or by the second digit: pickTake ; pickNext
    rw [if_pos ⟨hA, hsel⟩] at hstep
    refine ⟨?safe, Function.update μ' (out + (pickPart Λ β β' x x' two L BT i).length) (μ' (s + i)),
      row + Λ, hnext, ?state, hstep ▸ hseg.snoc _, hsame.write (by omega) _⟩
    -- the two cases of the test `two = 0`
    case safe =>
      by_cases h2 : two = 0
      · simp [pickRound, pickTake, pickNext, hA, eq_true h2, Limits.Addr, abs_le]; omega
      · simp [pickRound, pickTake, pickNext, hA, h2, hsel.resolve_left h2, Limits.Addr, abs_le]
        omega
    case state =>
      by_cases h2 : two = 0
      · simp [pickRound, pickTake, pickNext, update_frame_setLocal, hA, eq_true h2, hstep]
      · simp [pickRound, pickTake, pickNext, update_frame_setLocal, hA, h2,
          hsel.resolve_left h2, hstep]
  · -- the second digit differs: pickNext
    rw [if_neg (by simp [hsel])] at hstep
    rw [not_or] at hsel
    exact ⟨by light_side [pickRound, pickNext, hA, hsel.1, hsel.2], μ',
      row + Λ, hnext,
      by simp [pickRound, pickNext, update_frame_setLocal, hA, hsel.1, hsel.2, hstep],
      hstep ▸ hseg, hsame⟩

/-- **pick** meets its specification. -/
theorem pick_spec {p : ℕ} (hP : P[p]? = some pickBody) : PickSpec lim P p := by
  intro d s bt out Λ β β' x x' two L BT μ C
  light_facts C
  refine Meets.of_body hP ?_
  unfold tPick pickBody
  -- Idx := 0 ; Written := 0 ; Row := Table
  light_set (0 : ℕ)
  light_set (0 : ℕ)
  light_set bt
  -- while Idx < Len
  refine Ends.next _ (Ends.whileBlock (PickInv μ s bt out Λ β β' x x' two L BT) L.length
    ?start ?round ?done (hT := le_rfl)) (by simp [pickRound, pickTake, pickNext]; omega)
  case start => exact ⟨μ, bt, by simp, by simp [pickPart], by simp [pickPart], .refl⟩
  case round =>
    intro i σ hi hI
    obtain ⟨μ', row, -, rfl, -⟩ := id hI
    exact ⟨by light_side, by light_side, pickRound_runs C hi hI⟩
  case done =>
    -- Len := Written
    rintro _ ⟨μ', row, -, rfl, hseg, hsame⟩
    rw [pickPart_length] at hseg
    exact ⟨by light_side, by light_side, Ends.setTo ((pickList Λ β β' x x' two L BT).length : ℕ)
      ⟨rfl, hseg, hsame⟩ (by simp [pickPart_length])
      (by simp [pickRound, pickTake, pickNext]; omega)⟩

/-! ## bits -/

/-- The digits of z from position ℓ on stand in their cells of the row of Λ cells from row, and no
cell outside the row has changed. -/
structure DigitsFrom (μ μ' : ℕ → ℤ) (row Λ z ℓ : ℕ) : Prop where
  /-- The digits from position ℓ on are written. -/
  digits : ∀ β, ℓ ≤ β → β < Λ → μ' (row + β) = if z.testBit β then 1 else 0
  /-- No cell outside the row has changed. -/
  same : SameOutside μ μ' row Λ

/-- One more digit is written. -/
theorem DigitsFrom.write {μ μ' : ℕ → ℤ} {row Λ z ℓ : ℕ} (h : DigitsFrom μ μ' row Λ z (ℓ + 1))
    (hℓ : ℓ < Λ) {b : ℤ} (hb : b = if z.testBit ℓ then 1 else 0) :
    DigitsFrom μ (Function.update μ' (row + ℓ) b) row Λ z ℓ := by
  refine ⟨fun β h₁ h₂ => ?_, h.same.write (by omega) _⟩
  by_cases hβ : β = ℓ
  · rw [hβ, Function.update_self, hb]
  · rw [Function.update_of_ne (by omega)]
    exact h.digits β (by omega) h₂

/-- When all digits are written, the row holds them. -/
theorem DigitsFrom.seg {μ μ' : ℕ → ℤ} {row Λ z : ℕ} (h : DigitsFrom μ μ' row Λ z 0) :
    Seg μ' row (bitRow Λ z) := fun β hβ => by
  simp only [bitRow, List.getElem_map, List.getElem_range]
  exact h.digits β (Nat.zero_le β) (by simpa [bitRow] using hβ)

namespace Bits

/-- The locals of bits.  The arguments: len, s, V, Λ, bt and the free pointer, which is not used.
Then the counter, the power 2^Λ, the address of the digits of the current element, the address of
the current digit, the rest of the label, and the counter of the loop that computes the power. -/
abbrev Len : ℕ := 0
@[inherit_doc Len] abbrev Src : ℕ := 1
@[inherit_doc Len] abbrev Bound : ℕ := 2
@[inherit_doc Len] abbrev Width : ℕ := 3
@[inherit_doc Len] abbrev Table : ℕ := 4
@[inherit_doc Len] abbrev Free : ℕ := 5
@[inherit_doc Len] abbrev Idx : ℕ := 6
@[inherit_doc Len] abbrev Pow : ℕ := 7
@[inherit_doc Len] abbrev Row : ℕ := 8
@[inherit_doc Len] abbrev Cur : ℕ := 9
@[inherit_doc Len] abbrev Rest : ℕ := 10
@[inherit_doc Len] abbrev Cnt : ℕ := 11

end Bits

open Bits in
/-- The power 2^Λ, by doubling. -/
def bitsPow : Stmt :=
  .set Pow (k 1) ;;
  .set Cnt (k 0) ;;
  .while (v Cnt <' v Width) (
    .set Pow (k 2 *' v Pow) ;;
    .set Cnt (v Cnt +' k 1))

open Bits in
/-- The digits of one label, from the top down: the rest of the label is kept at the top of Λ bits;
it is doubled, and the digit is 1 if the result reaches 2^Λ. -/
def bitsRow : Stmt :=
  .while (v Row <' v Cur) (
    .set Cur (v Cur -' k 1) ;;
    .set Rest (k 2 *' v Rest) ;;
    .ite (v Rest <' v Pow) (.store (v Cur) (k 0))
      (.store (v Cur) (k 1) ;; .set Rest (v Rest -' v Pow)))

open Bits in
/-- The digits of the label of the current element. -/
def bitsElem : Stmt :=
  .set Rest (M (v Src +' v Idx) +' v Bound) ;;
  .set Cur (v Row +' v Width) ;;
  bitsRow ;;
  .set Row (v Row +' v Width)

open Bits in
/-- bits(len, s, V, Λ, bt, fr): len numbers of absolute value at most V stand at s.  Writes the Λ
lowest binary digits of each label x + V to the table at bt. -/
def bitsBody : Stmt :=
  bitsPow ;;
  .set Row (v Table) ;;
  .for Idx (v Len) bitsElem

/-- The invariant of the loop of bitsPow before round number j: Pow holds 2^j. -/
def BitsPowInv (μ : ℕ → ℤ) (len s V bt fr : ℤ) (Λ j : ℕ) (σ : State) : Prop :=
  σ = ⟨frame [len, s, V, Λ, bt, fr, 0, 2 ^ j, 0, 0, 0, j], μ⟩

/-- bitsPow puts 2^Λ into Pow. -/
theorem bitsPow_ends {μ : ℕ → ℤ} {len s V bt fr : ℤ} {Λ B : ℕ} (hB : 2 ^ Λ ≤ B)
    (hword : (B : ℤ) ≤ lim.word) :
    Ends lim P d bitsPow ⟨frame [len, s, V, Λ, bt, fr], μ⟩ (12 * Λ + 8)
      (· = ⟨frame [len, s, V, Λ, bt, fr, 0, 2 ^ Λ, 0, 0, 0, Λ], μ⟩) := by
  have hB1 : (1 : ℤ) ≤ B := by exact_mod_cast Nat.one_le_two_pow.trans hB
  unfold bitsPow
  -- Pow := 1 ; Cnt := 0
  light_set 1
  light_set (0 : ℕ)
  -- while Cnt < Width
  refine Ends.whileBlock (BitsPowInv μ len s V bt fr Λ) Λ ?start ?round ?done
  case start => simp [BitsPowInv]
  case round =>
    -- Pow := 2 * Pow ; Cnt := Cnt + 1
    rintro j _ hj rfl
    have hpow : 2 ^ (j + 1) ≤ B := (Nat.pow_le_pow_right (by norm_num) hj).trans hB
    have hpow' : (2 : ℤ) ^ j * 2 ≤ B := by exact_mod_cast hpow
    have hj' : ((j + 1 : ℕ) : ℤ) ≤ B := by exact_mod_cast Nat.lt_two_pow_self.le.trans hpow
    have : (0 : ℤ) < 2 ^ j := by positivity
    push_cast at hj'
    exact ⟨by light_side, by light_side, by light_side,
      by simp [BitsPowInv, update_frame_setLocal, pow_succ, mul_comm]⟩
  case done =>
    rintro _ rfl
    exact ⟨by light_side, by light_side, rfl⟩

/-- The invariant of the loop of bitsRow before round number t: the digits from position ℓ = Λ - t
on are written, Cur points to the cell of digit ℓ, and Rest holds the lower digits, moved up to the
top of Λ bits: the number (z mod 2^ℓ) 2^(Λ - ℓ), which is `prefR Λ ℓ z`. -/
def BitsRowInv (μ : ℕ → ℤ) (len s V bt fr idx : ℤ) (row Λ z : ℕ) (t : ℕ) (σ : State) : Prop :=
  ∃ (μ' : ℕ → ℤ) (ℓ cur : ℕ), ℓ + t = Λ ∧ cur = row + ℓ ∧
    σ = ⟨frame [len, s, V, Λ, bt, fr, idx, 2 ^ Λ, row, cur, prefR Λ ℓ z, Λ], μ'⟩ ∧
    DigitsFrom μ μ' row Λ z ℓ

/-- bitsRow writes the digits of z into the row. -/
theorem bitsRow_ends {μ : ℕ → ℤ} {len s V bt fr idx : ℤ} {row Λ z B : ℕ} (hz : z < 2 ^ Λ)
    (hB : 2 ^ Λ ≤ B) (hword : ((2 * B + 2 : ℕ) : ℤ) ≤ lim.word) (hw : (lim.space : ℤ) ≤ lim.word)
    (hrow : row + Λ ≤ lim.space) :
    Ends lim P d bitsRow
      ⟨frame [len, s, V, Λ, bt, fr, idx, 2 ^ Λ, row, ((row + Λ : ℕ) : ℤ), z, Λ], μ⟩ (23 * Λ + 4)
      fun σ' => ∃ μ',
        σ' = ⟨frame [len, s, V, Λ, bt, fr, idx, 2 ^ Λ, row, row, prefR Λ 0 z, Λ], μ'⟩ ∧
        Seg μ' row (bitRow Λ z) ∧ SameOutside μ μ' row Λ := by
  have hB' : (2 : ℤ) ^ Λ ≤ B := by exact_mod_cast hB
  push_cast at hword
  unfold bitsRow
  -- while Row < Cur
  refine Ends.whileBlock (BitsRowInv μ len s V bt fr idx row Λ z) Λ ?start ?round ?done
    (by simp; omega)
  case start =>
    exact ⟨μ, Λ, row + Λ, rfl, rfl, by rw [prefR_start (by positivity) (by exact_mod_cast hz)],
      fun β h₁ h₂ => absurd h₂ (by omega), .refl⟩
  case round =>
    -- Cur := Cur - 1 ; Rest := 2 * Rest
    rintro t _ ht ⟨μ', ℓ', cur, hℓ, hcur, rfl, hdig⟩
    obtain ⟨ℓ, rfl⟩ : ∃ ℓ, ℓ' = ℓ + 1 := ⟨ℓ' - 1, by omega⟩
    have hfits := prefR_nonneg Λ (ℓ + 1) (z : ℤ)
    have hfits' := prefR_lt (show ℓ + 1 ≤ Λ by omega) (z : ℤ)
    have hstep := (pref_step (show ℓ + 1 ≤ Λ by omega) (z : ℤ)).2
    have hbit := testBit_iff_shift (show ℓ + 1 ≤ Λ by omega) z
    generalize prefR Λ (ℓ + 1) (z : ℤ) = r at hfits hfits' hstep hbit
    have hpred : ((cur - 1 : ℕ) : ℤ) = (cur : ℤ) - 1 := by omega
    have haddr : ((cur : ℤ) - 1).toNat = row + ℓ := by omega
    refine ⟨by light_side, by light_side, ?_⟩
    by_cases hc : 2 * r < 2 ^ Λ
    · -- the digit is 0: mem[Cur] := 0
      exact ⟨by light_side [hc], _, ℓ, cur - 1, by omega, by omega,
        by simp [update_frame_setLocal, hc, hpred, haddr, hstep, shiftR],
        hdig.write (b := 0) (by omega) (by rw [if_neg fun h => hbit.1 h hc])⟩
    · -- the digit is 1: mem[Cur] := 1 ; Rest := Rest - Pow
      exact ⟨by light_side [hc], _, ℓ, cur - 1, by omega, by omega,
        by simp [update_frame_setLocal, hc, hpred, haddr, hstep, shiftR],
        hdig.write (b := 1) (by omega) (by rw [if_pos (hbit.2 hc)])⟩
  case done =>
    rintro _ ⟨μ', ℓ, cur, hℓ, hcur, rfl, hdig⟩
    obtain rfl : ℓ = 0 := by omega
    obtain rfl : cur = row := by omega
    exact ⟨by light_side, by light_side, μ', rfl, hdig.seg, hdig.same⟩

/-- The invariant of the main loop of bits before round number i: the digits of the first i labels
stand at bt, no cell outside the table has changed, and Row holds the address bt + iΛ of the next
row. -/
def BitsInv (μ : ℕ → ℤ) (s V Λ bt fr : ℕ) (L : List ℤ) (i : ℕ) (σ : State) : Prop :=
  ∃ (μ' : ℕ → ℤ) (row : ℕ) (cur rest : ℤ), row = bt + i * Λ ∧
    σ = ⟨frame [L.length, s, V, Λ, bt, fr, i, 2 ^ Λ, row, cur, rest, Λ], μ'⟩ ∧
    Seg μ' bt (bitTable V Λ (L.take i)) ∧ SameOutside μ μ' bt (L.length * Λ)

/-- One round of the main loop of bits keeps the invariant. -/
theorem bitsElem_ends {μ : ℕ → ℤ} {s V Λ bt fr i : ℕ} {L : List ℤ}
    (C : Bits.Ctx lim μ s V Λ bt L) (hi : i < L.length) {σ : State}
    (hI : BitsInv μ s V Λ bt fr L i σ) :
    Ends lim P d bitsElem σ (23 * Λ + 19) fun σ' => σ'.loc Bits.Idx = i ∧
      BitsInv μ s V Λ bt fr L (i + 1)
        { σ' with loc := Function.update σ'.loc Bits.Idx ((i : ℤ) + 1) } := by
  obtain ⟨μ', row, cur, rest, hrow, rfl, hseg, hsame⟩ := hI
  -- where the regions lie
  have hw := C.space_le
  light_facts C
  have hrows : i * Λ + Λ ≤ L.length * Λ := Nat.mul_add_le_mul hi le_rfl
  have hnext : row + Λ = bt + (i + 1) * Λ := by rw [hrow, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  have hread : μ' (s + i) = L.getD i 0 := (hsame _ (by omega)).trans (C.seg.getD hi 0)
  have hfits := abs_le.1 (C.bounded.getElem hi)
  rw [← List.getD_eq_getElem _ 0 hi, ← hread] at hfits
  obtain ⟨z, hz⟩ : ∃ z, z = lab V (L.getD i 0) := ⟨_, rfl⟩
  have hlab : (z : ℤ) = μ' (s + i) + V := by
    rw [hz, ← hread]
    exact Int.toNat_of_nonneg (by omega)
  unfold bitsElem
  -- Rest := mem[Src + Idx] + Bound
  light_set z
  -- Cur := Row + Width
  light_set (row + Λ : ℕ)
  -- the digits of the label
  light_piece (bitsRow_ends (lim := lim) (z := z) (B := 4 * V + 4) (by omega) C.pow_le
    (by push_cast; omega) hw (by omega)) with _ ⟨μ'', rfl, hrowSeg, hrowSame⟩
  -- Row := Row + Width
  light_set (row + Λ : ℕ)
  refine ⟨by simp, μ'', row + Λ, row, prefR Λ 0 z, hnext,
    by simp [update_frame_setLocal], ?_, hsame.trans (hrowSame.mono (by omega) (by omega))⟩
  have hlen : (bitTable V Λ (L.take i)).length = i * Λ := by
    rw [length_bitTable, List.length_take, min_eq_left hi.le]
  rw [List.take_succ_getD L hi 0, bitTable_append, seg_append, hlen, ← hrow, ← hz]
  exact ⟨hseg.keep, hrowSeg⟩

/-- **bits** meets its specification. -/
theorem bits_spec {p : ℕ} (hP : P[p]? = some bitsBody) : BitsSpec lim P p := by
  intro d fr s bt V Λ L μ C
  light_facts C
  refine Meets.of_body hP ?_
  unfold tBits bitsBody
  -- Pow := 2 ^ Width
  light_piece (bitsPow_ends (lim := lim) (B := 4 * V + 4) C.pow_le
    (by push_cast; omega)) with _ rfl
  -- Row := Table
  light_set bt
  -- for Idx < Len
  have htime := Nat.mul_le_mul_left L.length (show 1 + (23 * Λ + 19) + 7 ≤ 60 * Λ + 40 by omega)
  refine Ends.for (BitsInv μ s V Λ bt fr L) L.length (23 * Λ + 19) ?start ?round ?done ?bound
    (hT := by simp only [Expr.cost]; omega)
  case start =>
    exact ⟨μ, bt, 0, 0, by simp, by simp [update_frame_setLocal], by simp [bitTable], .refl⟩
  case round => exact fun i σ hi _ hI => bitsElem_ends C hi hI
  case bound =>
    rintro i _ - - ⟨μ', row, cur, rest, -, rfl, -⟩
    light_side
  case done =>
    rintro _ - ⟨μ', row, cur, rest, -, rfl, hseg, hsame⟩
    rw [List.take_length] at hseg
    exact ⟨hseg, hsame⟩

end Light.Sec3.ChanHe

end
end

section

/-!
# The reduction from 3SUM to Convolution-3SUM: one splitting

round(β, β', b, nd, val, bt, Λ, A, n, f, cx, fr) handles the splitting `(β, β', v)` of the set of
the distinct values, where `b` is 1 for `v = true` and 0 for `v = false` (for Theorem 21(a), after
[CH20, Theorem 5.1]).  The first set of the splitting holds the values whose label x + V has the
binary digit β equal to v; the second and the third hold those whose digit β differs from v and
whose digit β' is 0 and 1 (`splitA`, `splitB`).  The routine selects the three sets by their binary
digits, writes them to `A`, `A + n` and `A + 2n` (`roundSets_ends`), and calls the recursive
procedure on them (`round_spec`).

What the memory holds while the splittings are run through (`FrontMem`) does not depend on the 3n
cells from `A` (`FrontMem.keptBut`).  So each of the three calls of pick finds what it needs
(`FrontMem.pick_meets`), and afterwards the three sets and the rest form the memory of a node
(`FrontMem.nodeMem`).  The time is `le_tRound`, with `ChRound.treeCalls_le_pow` for the number of
calls of the recursive procedure.
-/

@[expose] public section

namespace Light.Sec3.ChanHe

open ThreeSumApsp ThreeSumApsp.ChanHe ThreeSumApsp.Spec Finset

variable {lim : Limits} {P : Program} {d : ℕ}

namespace RoundLocals

/-- The local variables of round: the arguments β, β', b, nd, val, bt, Λ, A, n, f, cx, fr; then
1 - b, A + n, A + 2n, and the sizes of the three sets. -/
abbrev BETA : ℕ := 0
@[inherit_doc BETA] abbrev BETA' : ℕ := 1
@[inherit_doc BETA] abbrev BIT : ℕ := 2
@[inherit_doc BETA] abbrev NVALUES : ℕ := 3
@[inherit_doc BETA] abbrev VAL : ℕ := 4
@[inherit_doc BETA] abbrev BITS : ℕ := 5
@[inherit_doc BETA] abbrev LAM : ℕ := 6
@[inherit_doc BETA] abbrev OUT0 : ℕ := 7
@[inherit_doc BETA] abbrev NMAX : ℕ := 8
@[inherit_doc BETA] abbrev LEVELS : ℕ := 9
@[inherit_doc BETA] abbrev CTX : ℕ := 10
@[inherit_doc BETA] abbrev FREE : ℕ := 11
@[inherit_doc BETA] abbrev NBIT : ℕ := 12
@[inherit_doc BETA] abbrev OUT1 : ℕ := 13
@[inherit_doc BETA] abbrev OUT2 : ℕ := 14
@[inherit_doc BETA] abbrev SIZE0 : ℕ := 15
@[inherit_doc BETA] abbrev SIZE1 : ℕ := 16
@[inherit_doc BETA] abbrev SIZE2 : ℕ := 17

end RoundLocals

open RoundLocals in
/-- The three sets of the splitting are written to A, A + n and A + 2n. -/
def roundSets (pPick : ℕ) : Stmt :=
  .set NBIT (k 1 -' v BIT) ;;
  .set OUT1 (v OUT0 +' v NMAX) ;;
  .set OUT2 (v OUT1 +' v NMAX) ;;
  .call pPick [v NVALUES, v VAL, v BITS, v LAM, v BETA, v BIT, v BETA', k 0, k 0, v OUT0] SIZE0 ;;
  .call pPick [v NVALUES, v VAL, v BITS, v LAM, v BETA, v NBIT, v BETA', k 0, k 1, v OUT1] SIZE1 ;;
  .call pPick [v NVALUES, v VAL, v BITS, v LAM, v BETA, v NBIT, v BETA', k 1, k 1, v OUT2] SIZE2

open RoundLocals in
/-- round(β, β', b, nd, val, bt, Λ, A, n, f, cx, fr), over the procedures number pPick and pNodes:
the three sets are written, and the recursive procedure is called on them. -/
def roundBody (pPick pNodes : ℕ) : Stmt :=
  roundSets pPick ;;
  .call pNodes [v LEVELS, v OUT0, v SIZE0, v OUT1, v SIZE1, v OUT2, v SIZE2, v CTX, v FREE] 0

/-- The recursive procedure makes at most `2 · 3^f` calls. -/
theorem ChRound.treeCalls_le_pow (Q : Finset ℕ) (Λ f : ℕ) (S₁ S₂ S₃ : Finset ℤ) :
    treeCalls Q Λ f S₁ S₂ S₃ ≤ 2 * 3 ^ f := by
  have hcalls := treeCalls_le Q Λ f S₁ S₂ S₃
  have hnodes := length_nodes_le Q Λ f S₁ S₂ S₃
  omega

section front

variable {μ μ' : ℕ → ℤ} {a : FrontArgs}

/-- What the memory holds while the splittings are run through is kept if, below the free pointer,
only the 3n cells from A change. -/
theorem FrontMem.keptBut (h : FrontMem μ a)
    (hk : KeptBut μ μ' a.fr a.A (3 * a.n)) : FrontMem μ' a := by
  have keep : ∀ s len : ℕ, s + len ≤ a.fr → Apart a.A (3 * a.n) s len →
      ∀ i < len, μ' (s + i) = μ (s + i) := fun s len hb hap i hi =>
    hk _ ⟨by omega, by omega⟩
  exact { h with
    segVal := h.segVal.congr fun i hi => keep a.val a.nd h.belowVal h.apartVal i (h.lenD ▸ hi)
    segBt := h.segBt.congr fun i hi => keep a.bt (a.nd * a.Λ) h.belowBt h.apartBt i
      (by rw [← h.lenD, ← length_bitTable a.V]; exact hi)
    ctx := Seg.congr h.ctx fun i hi => keep a.cx 6 h.belowCx h.apartCx i (by simpa using hi)
    primes := ⟨h.primes.1, h.primes.2.congr fun i hi =>
      keep a.pr a.np h.belowPr h.apartPr i (by rw [h.primes.1]; simpa using hi)⟩
    zero := fun i hi => (keep a.cnt (a.m * a.m) h.belowCnt h.apartCnt i hi).trans (h.zero i hi) }

/-- The same if only the 3n cells from A change at all. -/
theorem FrontMem.of_sameOutside (h : FrontMem μ a)
    (hs : SameOutside μ μ' a.A (3 * a.n)) : FrontMem μ' a :=
  h.keptBut (SameOn.mono hs fun _ hb => hb.2)

/-- pick, called for the distinct values, with the output in one of the three parts of the 3n
cells from A. -/
theorem FrontMem.pick_meets (h : FrontMem μ a) {pPick : ℕ}
    (hPick : PickSpec lim P pPick) {β β' o : ℕ} (hβ : β < a.Λ) (hβ' : β' < a.Λ) (x x' two : ℤ)
    (ho : o + a.n ≤ 3 * a.n) (hfr : a.fr ≤ lim.space) (hw : (lim.space : ℤ) ≤ lim.word)
    (hword : (8 : ℤ) ≤ lim.word) :
    Meets lim P pPick d [a.nd, a.val, a.bt, a.Λ, β, x, β', x', two, (a.A + o : ℕ)] μ (tPick a.nd)
      fun r μ' =>
      r = ((pickList a.Λ β β' x x' two a.D (bitTable a.V a.Λ a.D)).length : ℤ) ∧
        Seg μ' (a.A + o) (pickList a.Λ β β' x x' two a.D (bitTable a.V a.Λ a.D)) ∧
        SameOutside μ μ' (a.A + o) a.nd := by
  light_facts h
  have hrows : a.D.length * a.Λ = a.nd * a.Λ := by rw [h.lenD]
  rw [← h.lenD]
  exact hPick d a.val a.bt (a.A + o) a.Λ β β' x x' two a.D _ μ {
    lenTable := length_bitTable a.V a.Λ a.D
    posA := hβ
    posB := hβ'
    segSrc := h.segVal
    segTable := h.segBt
    apartSrc := by omega
    apartTable := by omega
    spaceSrc := by omega
    spaceTable := by omega
    spaceOut := by omega
    space_le := hw
    word := hword }

/-- Three subsets of the distinct values in the three parts of the 3n cells from A, with the rest of
the memory, are the memory of a node. -/
theorem FrontMem.nodeMem (h : FrontMem μ a)
    {k₁ k₂ k₃ : ℕ} {S₁ S₂ S₃ : Finset ℤ} (h₁ : SetAt μ a.A k₁ S₁) (h₂ : SetAt μ (a.A + a.n) k₂ S₂)
    (h₃ : SetAt μ (a.A + a.n + a.n) k₃ S₃) (hk₁ : k₁ ≤ a.n) (hk₂ : k₂ ≤ a.n) (hk₃ : k₃ ≤ a.n)
    (hS₁ : S₁ ⊆ a.D.toFinset) (hS₂ : S₂ ⊆ a.D.toFinset) (hS₃ : S₃ ⊆ a.D.toFinset) :
    NodeMem μ ⟨a.toEnv, ⟨a.A, k₁, S₁⟩, ⟨a.A + a.n, k₂, S₂⟩, ⟨a.A + a.n + a.n, k₃, S₃⟩⟩ := by
  light_facts h
  exact
    { envOk := ⟨h.primes, h.zero, h.belowPr, h.belowCnt, h.cntPr⟩
      set₁ := ⟨h₁, hk₁, h.bdd.mono hS₁, by dsimp only; omega, by dsimp only; omega⟩
      set₂ := ⟨h₂, hk₂, h.bdd.mono hS₂, by dsimp only; omega, by dsimp only; omega⟩
      set₃ := ⟨h₃, hk₃, h.bdd.mono hS₃, by dsimp only; omega, by dsimp only; omega⟩ }

/-- **The three sets of the splitting** are written, and with the rest of the memory they are the
memory of a node. -/
theorem roundSets_ends (hF : FrontMem μ a) {pPick : ℕ}
    (hPick : PickSpec lim P pPick) {β β' f : ℕ} (hβ : β < a.Λ) (hβ' : β' < a.Λ) (v : Bool)
    (hfr : a.fr ≤ lim.space) (hw : (lim.space : ℤ) ≤ lim.word) (hword : (8 : ℤ) ≤ lim.word)
    (hd : d < lim.depth) :
    Ends lim P d (roundSets pPick)
      ⟨frame [β, β', if v then 1 else 0, a.nd, a.val, a.bt, a.Λ, a.A, a.n, f, a.cx, a.fr], μ⟩
        (48 + 3 * tPick a.nd)
      fun σ' => ∃ (k₁ k₂ k₃ : ℕ) (μ' : ℕ → ℤ), SameOutside μ μ' a.A (3 * a.n) ∧
        NodeMem μ' ⟨a.toEnv, ⟨a.A, k₁, splitA a.V β v a.D.toFinset⟩,
          ⟨a.A + a.n, k₂, splitB a.V β β' v false a.D.toFinset⟩,
          ⟨a.A + a.n + a.n, k₃, splitB a.V β β' v true a.D.toFinset⟩⟩ ∧
        σ' = ⟨frame [β, β', if v then 1 else 0, a.nd, a.val, a.bt, a.Λ, a.A, a.n, f, a.cx, a.fr,
          if !v then 1 else 0, (a.A + a.n : ℕ), (a.A + a.n + a.n : ℕ), k₁, k₂, k₃], μ'⟩ := by
  have hA := hF.belowA
  have hndn := hF.nd_le
  have hlen : ∀ x x' two, (pickList a.Λ β β' x x' two a.D (bitTable a.V a.Λ a.D)).length ≤ a.n :=
    fun x x' two => (length_pickList_le a.Λ β β' x x' two a.D (bitTable a.V a.Λ a.D)).trans
      (hF.lenD ▸ hndn)
  -- b' := 1 - b; A₁ := A + n; A₂ := A₁ + n
  refine Ends.setToThen (if !v then 1 else 0) ?_ (by cases v <;> simp <;> omega)
  light_set (a.A + a.n : ℕ)
  light_set (a.A + a.n + a.n : ℕ)
  -- n₀ := pick(nd, val, bt, Λ, β, b, β', 0, 0, A)
  light_call (hF.pick_meets (o := 0) hPick hβ hβ' (if v then 1 else 0) 0 0
    (by omega) hfr hw hword) with _ μ₁ ⟨rfl, seg₁, same₁⟩
  have out₁ : SameOutside μ μ₁ a.A (3 * a.n) := same₁.mono (by omega) (by omega)
  have hF₁ := hF.of_sameOutside out₁
  -- n₁ := pick(nd, val, bt, Λ, β, b', β', 0, 1, A₁)
  light_call (hF₁.pick_meets (o := a.n) hPick hβ hβ' (if !v then 1 else 0) 0 1
    (by omega) hfr hw hword) with _ μ₂ ⟨rfl, seg₂, same₂⟩
  have out₂ : SameOutside μ₁ μ₂ a.A (3 * a.n) := same₂.mono (by omega) (by omega)
  have hF₂ := hF₁.of_sameOutside out₂
  -- n₂ := pick(nd, val, bt, Λ, β, b', β', 1, 1, A₂)
  light_call (hF₂.pick_meets (o := a.n + a.n) hPick hβ hβ' (if !v then 1 else 0) 1 1
    (by omega) hfr hw hword) with _ μ₃ ⟨rfl, seg₃, same₃⟩
  have out₃ : SameOutside μ₂ μ₃ a.A (3 * a.n) := same₃.mono (by omega) (by omega)
  -- The three lists are the three sets of the splitting.  (For the first set pick looks at one
  -- digit only, and the 0 stands for the value of the other digit, which it ignores.)
  obtain ⟨nodup₁, set₁⟩ := pick_splitA a.V a.Λ hβ hβ' v 0 hF.nodup
  obtain ⟨nodup₂, set₂⟩ := pick_splitB a.V a.Λ hβ hβ' v false hF.nodup
  obtain ⟨nodup₃, set₃⟩ := pick_splitB a.V a.Λ hβ hβ' v true hF.nodup
  have hlen₁ := hlen (if v then 1 else 0) 0 0
  have hlen₂ := hlen (if !v then 1 else 0) 0 1
  exact ⟨_, _, _, μ₃, out₁.trans (out₂.trans out₃),
    (hF₂.of_sameOutside out₃).nodeMem
      ⟨_, rfl, (seg₁.of_sameOutside same₂ (by omega)).of_sameOutside same₃ (by omega), nodup₁, set₁⟩
      ⟨_, rfl, seg₂.of_sameOutside same₃ (by omega), nodup₂, set₂⟩
      ⟨_, rfl, Nat.add_assoc a.A a.n a.n ▸ seg₃, nodup₃, set₃⟩ hlen₁ hlen₂ (hlen _ _ _)
      (Finset.filter_subset _ _) (Finset.filter_subset _ _) (Finset.filter_subset _ _), rfl⟩

end front

/-- The time of round covers three calls of pick and the recursion tree: 48 steps and the three
calls for roundSets, 11 steps and the tree for the last call. -/
theorem le_tRound (T : ℕ → ℕ → ℕ) {n nd : ℕ} (hnd : nd ≤ n) (V m np Λ f : ℕ)
    (S₁ S₂ S₃ : Finset ℤ) :
    59 + 3 * tPick nd + tNodes T n V m np (treeCalls (Nat.primesLE m) Λ f S₁ S₂ S₃)
      ≤ tRound T n V m np f := by
  have hpick : tPick nd ≤ tPick n := by simp only [tPick]; omega
  have htree := Nat.mul_le_mul_right (tNode T n V m np + 60)
    (ChRound.treeCalls_le_pow (Nat.primesLE m) Λ f S₁ S₂ S₃)
  simp only [tRound, tTree, tNodes] at htree ⊢
  omega

/-- **round meets its specification**, in every program that holds its body and meets the
specifications of the two routines that it calls. -/
theorem round_spec {p pPick pNodes : ℕ} {T : ℕ → ℕ → ℕ} {r : ℕ → ℕ → Need}
    (hP : P[p]? = some (roundBody pPick pNodes)) (hPick : PickSpec lim P pPick)
    (hN : NodesSpec lim P pNodes T r) : RoundSpec lim P p T r := by
  intro a f β β' v μ hF hβ hβ' d H
  refine .of_body hP ?_
  have hw := H.ok.space
  have hcells := H.ok.cells
  have hword := H.ok.word
  have hdepth := H.ok.depth
  simp only [gridNeed] at hcells hword hdepth
  push_cast at hword
  have htime := le_tRound T hF.nd_le a.V a.m a.np a.Λ f (splitA a.V β v a.D.toFinset)
    (splitB a.V β β' v false a.D.toFinset) (splitB a.V β β' v true a.D.toFinset)
  -- the three sets
  light_piece (roundSets_ends hF hPick hβ hβ' v (by omega) hw (by omega)
    (by omega)) with _ ⟨k₁, k₂, k₃, μ₁, out, hmem, rfl⟩
  -- return nodes(f, A, n₀, A₁, n₁, A₂, n₂, cx, fr)
  light_call (hN f _ a.Λ a.cx μ₁ (d + 1)
    { mem := hmem
      ctx := (hF.of_sameOutside out).ctx
      belowCtx := hF.belowCx
      apartCtx := hF.cntCx
      V_pos := H.V_pos
      m_pos := H.m_pos
      lam := H.lam
      primes := H.primes
      ok := { word := by dsimp only; omega, cells := hcells, space := hw,
              depth := by dsimp only; omega } })
    using NodeArgs.calls with _ μ₂ ⟨rfl, kept⟩
  exact ⟨by simp [SplitYes, TreeYes], out.then kept fun b hb => ⟨hb.2, hb.1⟩⟩

end Light.Sec3.ChanHe

end
end

section

/-!
# The reduction from 3SUM to Convolution-3SUM: the loop over the splittings.  row and grid

A step added to the reduction of [CH20, Theorem 5.1], one of the reductions behind Theorem 21(a):
the reduction from 3SUM on one set to the version with three sets, by the first binary digit in
which two labels differ (the label of a value x is x + V).  Below, "round" is the routine of that
name, which handles one splitting; a round of a loop is called so only in the names rowRound and
gridRound and in their lemmas.

* row runs through the splittings `(β, β', v)` for a fixed `β` and adds up the answers of round
  (`row_spec`; a round of its loop is `rowRound_ends`, and what it does to the sum is
  `RowSum.succ`).
* grid runs through `β` and returns 1 if some row has a positive sum (`grid_spec`,
  `gridRound_ends`).
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Sec3.ChanHe

open ThreeSumApsp.ChanHe ThreeSumApsp.Spec Finset

variable {lim : Limits} {P : Program}

/-! ## The procedures -/

namespace Row

/-- The local variables of row: the arguments β, nd, val, bt, Λ, A, n, f, cx, fr; the sum; β'; and
the last answer.  Local 0 also takes the result. -/
abbrev Beta : ℕ := 0
@[inherit_doc Beta] abbrev Result : ℕ := 0
@[inherit_doc Beta] abbrev NumValues : ℕ := 1
@[inherit_doc Beta] abbrev Val : ℕ := 2
@[inherit_doc Beta] abbrev Table : ℕ := 3
@[inherit_doc Beta] abbrev Digits : ℕ := 4
@[inherit_doc Beta] abbrev Out0 : ℕ := 5
@[inherit_doc Beta] abbrev MaxLen : ℕ := 6
@[inherit_doc Beta] abbrev Levels : ℕ := 7
@[inherit_doc Beta] abbrev Params : ℕ := 8
@[inherit_doc Beta] abbrev Free : ℕ := 9
@[inherit_doc Beta] abbrev Total : ℕ := 10
@[inherit_doc Beta] abbrev Beta' : ℕ := 11
@[inherit_doc Beta] abbrev Ans : ℕ := 12

end Row

open Row in
/-- A round of row: the answers for (β, β', false) and (β, β', true) are added to the sum. -/
def rowRound (pRound : ℕ) : Stmt :=
  .call pRound
    [v Beta, v Beta', k 0,
      v NumValues, v Val, v Table, v Digits, v Out0, v MaxLen, v Levels, v Params, v Free] Ans ;;
  .set Total (v Total +' v Ans) ;;
  .call pRound
    [v Beta, v Beta', k 1,
      v NumValues, v Val, v Table, v Digits, v Out0, v MaxLen, v Levels, v Params, v Free] Ans ;;
  .set Total (v Total +' v Ans)

open Row in
/-- row(β, nd, val, bt, Λ, A, n, f, cx, fr): sum := 0; a round for each β' < Λ; return the sum. -/
def rowBody (pRound : ℕ) : Stmt :=
  .set Total (k 0) ;;
  .for Beta' (v Digits) (rowRound pRound) ;;
  .set Result (v Total)

namespace Grid

/-- The local variables of grid: the arguments nd, val, bt, Λ, A, n, f, cx, fr; the answer so far;
β; and the sum of the last row.  Local 0 also takes the result. -/
abbrev NumValues : ℕ := 0
@[inherit_doc NumValues] abbrev Result : ℕ := 0
@[inherit_doc NumValues] abbrev Val : ℕ := 1
@[inherit_doc NumValues] abbrev Table : ℕ := 2
@[inherit_doc NumValues] abbrev Digits : ℕ := 3
@[inherit_doc NumValues] abbrev Out0 : ℕ := 4
@[inherit_doc NumValues] abbrev MaxLen : ℕ := 5
@[inherit_doc NumValues] abbrev Levels : ℕ := 6
@[inherit_doc NumValues] abbrev Params : ℕ := 7
@[inherit_doc NumValues] abbrev Free : ℕ := 8
@[inherit_doc NumValues] abbrev Ans : ℕ := 9
@[inherit_doc NumValues] abbrev Beta : ℕ := 10
@[inherit_doc NumValues] abbrev Total : ℕ := 11

end Grid

open Grid in
/-- A round of grid: if the sum of row β is positive, the answer is 1. -/
def gridRound (pRow : ℕ) : Stmt :=
  .call pRow
    [v Beta, v NumValues, v Val, v Table, v Digits, v Out0, v MaxLen, v Levels, v Params, v Free]
    Total ;;
  .ite (k 0 <' v Total) (.set Ans (k 1)) .skip

open Grid in
/-- grid(nd, val, bt, Λ, A, n, f, cx, fr): answer := 0; a round for each β < Λ; return the
answer. -/
def gridBody (pRow : ℕ) : Stmt :=
  .set Ans (k 0) ;;
  .for Beta (v Digits) (gridRound pRow) ;;
  .set Result (v Ans)

/-! ## What the two routines share -/

/-- What row and grid assume provides a word for 2Λ + 16, one more level of calls, and what the
routine one level below assumes. -/
theorem GridPre.down {r : ℕ → ℕ → Need} {a : FrontArgs} {d f e : ℕ}
    (H : GridPre lim r a f (e + 1) d) :
    2 * (a.Λ : ℤ) + 16 ≤ lim.word ∧ d < lim.depth ∧ GridPre lim r a f e (d + 1) := by
  have hV := H.V_pos
  have hword := H.ok.word
  have hdepth := H.ok.depth
  have hlog := Nat.log_lt_self 2 (x := 2 * a.V) (by omega)
  simp only [gridNeed] at hword hdepth
  push_cast at hword
  have hlam : a.Λ ≤ 2 * a.V := by rw [H.lam, Lam]; omega
  exact ⟨by omega, by omega, H.V_pos, H.m_pos, H.lam, H.primes,
    H.ok.mono (by simp [gridNeed]) (by simp [gridNeed]) (by simp only [gridNeed]; omega)⟩

/-! ## row -/

/-- What is known about the sum after the splittings (β, β', v) with β' < i: it lies between 0 and
2i, and it is positive exactly if one of the answers was yes. -/
structure RowSum (S : ℕ → Bool → Prop) (i : ℕ) (acc : ℤ) : Prop where
  nonneg : 0 ≤ acc
  le : acc ≤ 2 * (i : ℤ)
  pos_iff : 0 < acc ↔ ∃ β' < i, ∃ v, S β' v

/-- Adding the answers for (i, false) and (i, true) takes `RowSum S i` to `RowSum S (i + 1)`. -/
theorem RowSum.succ {S : ℕ → Bool → Prop} {i : ℕ} {acc : ℤ} (h : RowSum S i acc) :
    RowSum S (i + 1) (acc + flag (S i false) + flag (S i true)) := by
  have hlow := h.nonneg
  have hhigh := h.le
  have hfalse := flag_mem (S i false)
  have htrue := flag_mem (S i true)
  have hsplit : (∃ β' < i + 1, ∃ v, S β' v) ↔ (∃ β' < i, ∃ v, S β' v) ∨ S i false ∨ S i true := by
    rw [Nat.exists_lt_succ_right, Bool.exists_bool]
  refine ⟨by omega, by push_cast; omega, ?_⟩
  rw [hsplit, ← h.pos_iff]
  by_cases hf : S i false <;> by_cases ht : S i true <;>
    simp [flag_of, flag_of_not, hf, ht] <;> omega

section row

variable {T : ℕ → ℕ → ℕ} {r : ℕ → ℕ → Need} {a : FrontArgs} {d f β pRound : ℕ} {μ : ℕ → ℤ}

/-- The state before round i of the loop of row: the locals are the arguments, the sum, i, and the
last answer; the sum is as `RowSum` says; and below the free pointer only the 3n cells from A have
changed. -/
def RowInv (μ : ℕ → ℤ) (a : FrontArgs) (f β i : ℕ) (σ : State) : Prop :=
  ∃ (acc x : ℤ) (μ' : ℕ → ℤ), RowSum (a.Yes f β) i acc ∧ KeptBut μ μ' a.fr a.A (3 * a.n) ∧
    σ = ⟨frame ((β : ℤ) :: a.vals f ++ [acc, (i : ℤ), x]), μ'⟩

/-- **A round of row** adds the answers for (β, β', false) and (β, β', true) to the sum. -/
theorem rowRound_ends (hRound : RoundSpec lim P pRound T r) (hmem : FrontMem μ a) (hβ : β < a.Λ)
    (H : GridPre lim r a f 1 d) {i : ℕ} (hi : i < a.Λ) {σ : State} (hσ : RowInv μ a f β i σ) :
    Ends lim P d (rowRound pRound) σ (2 * tRound T a.n a.V a.m a.np f + 36) fun σ' =>
      σ'.loc Row.Beta' = i ∧ RowInv μ a f β (i + 1)
        { σ' with loc := Function.update σ'.loc Row.Beta' ((i : ℤ) + 1) } := by
  obtain ⟨acc, x, μ', hsum, kept, rfl⟩ := hσ
  obtain ⟨hword, hd, H'⟩ := H.down
  have hfalse := flag_mem (a.Yes f β i false)
  have htrue := flag_mem (a.Yes f β i true)
  have hlow := hsum.nonneg
  have hhigh := hsum.le
  -- x := round(β, β', 0, nd, val, bt, Λ, A, n, f, cx, fr)
  light_call (hRound a f β i false μ' (hmem.keptBut kept) hβ hi (d + 1) H')
    with _ μ₁ ⟨rfl, kept₁⟩
  -- sum := sum + x
  light_set (acc + flag (a.Yes f β i false))
  -- x := round(β, β', 1, nd, val, bt, Λ, A, n, f, cx, fr)
  light_call (hRound a f β i true μ₁ (hmem.keptBut (kept.trans kept₁)) hβ hi (d + 1) H')
    with _ μ₂ ⟨rfl, kept₂⟩
  -- sum := sum + x
  light_set (acc + flag (a.Yes f β i false) + flag (a.Yes f β i true))
  exact ⟨by simp, _, _, μ₂, hsum.succ, kept.trans (kept₁.trans kept₂),
      by rw [update_frame_setLocal]; rfl⟩

/-- **row** meets its specification. -/
theorem row_spec {p : ℕ} (hP : P[p]? = some (rowBody pRound))
    (hRound : RoundSpec lim P pRound T r) : RowSpec lim P p T r := by
  intro a f β μ hmem hβ d H
  refine .of_body hP ?_
  have hword := H.down.1
  -- sum := 0
  refine Ends.setToThen 0 ?_ (hT := by simp [tRow])
  -- for β' < Λ
  refine Ends.next _ (Ends.for (RowInv μ a f β) a.Λ (2 * tRound T a.n a.V a.m a.np f + 36)
    ?start ?round ?done ?bound (hT := le_rfl)) (by simp [tRow]; ring_nf; omega)
  case start =>
    -- The last local has not been written yet and is 0.
    exact ⟨0, 0, μ, ⟨le_rfl, by simp, by simp⟩, .refl,
      by rw [update_frame_setLocal, ← frame_append_zeros _ 1]; rfl⟩
  case round => exact fun i σ hi _ hσ => rowRound_ends hRound hmem hβ H hi hσ
  case done =>
    rintro _ - ⟨acc, x, μ', hsum, kept, rfl⟩
    -- return the sum
    exact Ends.setTo acc
      ⟨by simpa using hsum.nonneg, by simpa using hsum.le, by simpa using hsum.pos_iff, kept⟩
      (hT := by simp [tRow]; ring_nf; omega)
  case bound =>
    rintro i _ - - ⟨acc, x, μ', -, -, rfl⟩
    simp

end row

/-! ## grid -/

section grid

variable {T : ℕ → ℕ → ℕ} {r : ℕ → ℕ → Need} {a : FrontArgs} {d f pRow : ℕ} {μ : ℕ → ℤ}

/-- Some splitting (β, β', v) of row β gives a yes-instance. -/
abbrev FrontArgs.RowYes (a : FrontArgs) (f β : ℕ) : Prop := ∃ β' < a.Λ, ∃ v, a.Yes f β β' v

/-- The state before round i of the loop of grid: the locals are the arguments, the answer so far,
i, and the sum of the last row; the answer tells whether one of the rows below i had a positive sum;
and below the free pointer only the 3n cells from A have changed. -/
def GridInv (μ : ℕ → ℤ) (a : FrontArgs) (f i : ℕ) (σ : State) : Prop :=
  ∃ (x : ℤ) (μ' : ℕ → ℤ), KeptBut μ μ' a.fr a.A (3 * a.n) ∧
    σ = ⟨frame (a.vals f ++ [flag (∃ β < i, a.RowYes f β), (i : ℤ), x]), μ'⟩

/-- **A round of grid** asks for the sum of row i and sets the answer to 1 if it is positive. -/
theorem gridRound_ends (hRow : RowSpec lim P pRow T r) (hmem : FrontMem μ a)
    (H : GridPre lim r a f 2 d) {i : ℕ} (hi : i < a.Λ) {σ : State} (hσ : GridInv μ a f i σ) :
    Ends lim P d (gridRound pRow) σ (tRow T a.n a.V a.m a.np f a.Λ + 18) fun σ' =>
      σ'.loc Grid.Beta = i ∧ GridInv μ a f (i + 1)
        { σ' with loc := Function.update σ'.loc Grid.Beta ((i : ℤ) + 1) } := by
  obtain ⟨x, μ', kept, rfl⟩ := hσ
  obtain ⟨hword, hd, H'⟩ := H.down
  -- sum := row(β, nd, val, bt, Λ, A, n, f, cx, fr)
  light_call (hRow a f i μ' (hmem.keptBut kept) hi (d + 1) H') with sum μ₁ ⟨-, -, hpos, kept₁⟩
  -- if 0 < sum then answer := 1
  refine Ends.iteLast (fun hyes => ?_) (fun hno => ?_)
  · have hrow := hpos.1 (by simpa using hyes)
    exact Ends.setTo 1 ⟨by simp, sum, μ₁, kept.trans kept₁, by
      rw [update_frame_setLocal, flag_of (Nat.exists_lt_succ_right.2 (Or.inr hrow))]; rfl⟩
  · have hrow : ¬ a.RowYes f i := fun h => hno (by simpa using hpos.2 h)
    refine Ends.skip ⟨by simp, sum, μ₁, kept.trans kept₁, ?_⟩
    rw [update_frame_setLocal, flag_congr (Nat.exists_lt_succ_right.trans (or_iff_left hrow))]
    rfl

/-- **grid** meets its specification. -/
theorem grid_spec {p : ℕ} (hP : P[p]? = some (gridBody pRow)) (hRow : RowSpec lim P pRow T r) :
    GridSpec lim P p T r := by
  intro a f μ hmem d H
  refine .of_body hP ?_
  have hword := H.down.1
  -- answer := 0
  refine Ends.setToThen 0 ?_ (hT := by simp [tGrid])
  -- for β < Λ
  refine Ends.next _ (Ends.for (GridInv μ a f) a.Λ (tRow T a.n a.V a.m a.np f a.Λ + 18)
    ?start ?round ?done ?bound (hT := le_rfl)) (by simp [tGrid]; ring_nf; omega)
  case start =>
    exact ⟨0, μ, .refl, by
      rw [update_frame_setLocal, ← frame_append_zeros _ 1, flag_of_not (by simp)]; rfl⟩
  case round => exact fun i σ hi _ hσ => gridRound_ends hRow hmem H hi hσ
  case done =>
    rintro _ - ⟨x, μ', kept, rfl⟩
    -- return the answer
    exact Ends.setTo (flag (∃ β < a.Λ, a.RowYes f β)) ⟨rfl, kept⟩
      (hT := by simp [tGrid]; ring_nf; omega)
  case bound =>
    rintro i _ - - ⟨x, μ', -, rfl⟩
    simp

end grid

end Light.Sec3.ChanHe

end
end

section

/-!
# 3SUM from Convolution-3SUM: the memory map of core; specifications of params, prep, core

Theorem 21(a), after [CH20, Theorem 5.1].  core decides 3SUM with a solver
of Convolution-3SUM.  It first calls params, which computes the three parameters of the reduction,
and prep, which fills the arrays that the rest of core works on.  The arrays stand one after the
other from a base address `b`.  This file fixes their layout (`Map`) and the specifications of
params, prep and core.
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Sec3.ChanHe

open ThreeSumApsp.ChanHe ThreeSumApsp.Spec Finset

/-! ## The memory map -/

/-- The addresses of the arrays of core, for the base address `b`, `n` numbers, `Λ` binary digits
and primes up to `m`. -/
structure Map : Type where
  /-- The base address. -/
  b : ℕ
  /-- The number of integers of the input. -/
  n : ℕ
  /-- The number of binary digits of a label. -/
  Λ : ℕ
  /-- The bound on the primes. -/
  m : ℕ

namespace Map
variable (a : Map)
/-- The block of parameters of the recursive procedure, 6 cells. -/
def cx : ℕ := a.b
/-- The primes, `m` cells. -/
def pr : ℕ := a.b + 6
/-- The count table, `m²` cells. -/
def cnt : ℕ := a.pr + a.m
/-- The sorted copy of the input, `n` cells. -/
def srt : ℕ := a.cnt + a.m * a.m
/-- The distinct values, `n` cells. -/
def val : ℕ := a.srt + a.n
/-- How often they occur, `n` cells. -/
def mul : ℕ := a.val + a.n
/-- The binary digits of the labels, `n Λ` cells. -/
def bt : ℕ := a.mul + a.n
/-- The three sets of a splitting, `3n` cells. -/
def A : ℕ := a.bt + a.n * a.Λ
/-- The doubles of the repeated values, `n` cells. -/
def tw : ℕ := a.A + 3 * a.n
/-- One cell that holds 0: the set {0}. -/
def one : ℕ := a.tw + a.n
/-- The free pointer behind the arrays. -/
def top : ℕ := a.one + 1

/-- The arrays stand one after the other: each address is the one before plus the length of the
array that stands there.  A proof begins with `have hmap := a.layout`, which states the whole
map. -/
theorem layout : a.cx = a.b ∧ a.pr = a.cx + 6 ∧ a.cnt = a.pr + a.m ∧ a.srt = a.cnt + a.m * a.m ∧
    a.val = a.srt + a.n ∧ a.mul = a.val + a.n ∧ a.bt = a.mul + a.n ∧ a.A = a.bt + a.n * a.Λ ∧
    a.tw = a.A + 3 * a.n ∧ a.one = a.tw + a.n ∧ a.top = a.one + 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Map

/-! ## params -/

/-- params(n, V, out) writes `Lam V`, `mPar n V` and `fuel n` to the three cells from `out`. -/
def ParamsSpec (lim : Limits) (P : Program) (p : ℕ) : Prop :=
  ∀ (d n V out : ℕ) (μ : ℕ → ℤ), out + 3 ≤ lim.space → (lim.space : ℤ) ≤ lim.word →
    ((8 * (mPar n V + 1) ^ 2 + 8 * V + 4 * n + 64 : ℕ) : ℤ) ≤ lim.word → d + 1 ≤ lim.depth →
    Meets lim P p d [n, V, out] μ (tParams n V) fun _ μ' =>
      Seg μ' out [(Lam V : ℤ), mPar n V, fuel n] ∧ SameOutside μ μ' out 3

/-! ## prep -/

/-- What prep needs: the size of a word, the number of cells behind the arrays (the sieve's table
and the scratch space of sorting stand there), and the depth of calls. -/
def prepNeed (n V Λ m : ℕ) : Need :=
  ⟨8 * (m + 1) ^ 2 + 8 * V + 4 * n + 64, m + n + Λ + 4, Nat.log 2 n + 3⟩

/-- What prep assumes about its arguments: the input `X` has `n` numbers of absolute value at most
`V` and stands below the base; `Λ` is the number of binary digits for `V`; and the limits allow for
what prep needs behind the arrays. -/
structure Prep.Ctx (lim : Limits) (d : ℕ) (a : Map) (V x : ℕ) (X : List ℤ) : Prop where
  /-- The input has `n` numbers. -/
  len : X.length = a.n
  /-- They have absolute value at most `V`. -/
  bounded : AbsLe X V
  /-- The input stands below the base. -/
  below : x + a.n ≤ a.b
  /-- `V` is not 0. -/
  bound_pos : 1 ≤ V
  /-- `Λ` is the number of binary digits for `V`. -/
  digits : a.Λ = Lam V
  /-- The limits allow for what prep needs. -/
  ok : (prepNeed a.n V a.Λ a.m).Ok lim a.top d

/-- What the routines that run through the splittings are given, for the arrays of a map and the
distinct values `D`. -/
@[simp] def Map.front (a : Map) (V : ℕ) (D : List ℤ) : FrontArgs where
  fr := a.top
  n := a.n
  V := V
  m := a.m
  np := #(Nat.primesLE a.m)
  pr := a.pr
  cnt := a.cnt
  Λ := a.Λ
  nd := D.length
  val := a.val
  bt := a.bt
  A := a.A
  cx := a.cx
  D := D

/-- prep(n, V, Λ, m, x, b): the input `X` stands at `x`.  Fills the arrays of the map `a` with base
`b`: the primes, zeros in the count table, the distinct values `D` and how often they occur, the
binary digits of their labels, the block of parameters, and 0 in the cell `one`.  Returns the number
of distinct values. -/
def PrepSpec (lim : Limits) (P : Program) (p : ℕ) : Prop :=
  ∀ (d : ℕ) (a : Map) (V x : ℕ) (X : List ℤ) (μ : ℕ → ℤ), Prep.Ctx lim d a V x X → Seg μ x X →
    Meets lim P p d [a.n, V, a.Λ, a.m, x, a.b] μ (tPrep a.n a.Λ a.m) fun res μ' =>
      (∃ D C : List ℤ, res = (D.length : ℤ) ∧ Values a.n X D C ∧ Seg μ' a.mul C ∧ μ' a.one = 0 ∧
        FrontMem μ' (a.front V D)) ∧
      Kept μ μ' a.b

/-! ## core -/

/-- core(n, V, x, b), with `V = 2U`: the input `X`, `n` numbers of absolute value at most `U`,
stands at `x`, below the free pointer `b`.  Returns 1 if three of the numbers, at different
positions, sum to 0, and 0 if not.  `T` and `r` are the time and the need of the Convolution-3SUM
solver. -/
def CoreSpec (lim : Limits) (P : Program) (p : ℕ) (T : ℕ → ℕ → ℕ) (r : ℕ → ℕ → Need) : Prop :=
  ∀ (d n U x b : ℕ) (X : List ℤ) (μ : ℕ → ℤ), X.length = n → AbsLe X U → Seg μ x X → x + n ≤ b →
    1 ≤ n → 1 ≤ U → (coreNeed r n (2 * U)).Ok lim b d →
    Meets lim P p d [n, ((2 * U : ℕ) : ℤ), x, b] μ (coreTime T n (2 * U)) fun res μ' =>
      res = flag (ThreeSum (vecOf n X)) ∧ Kept μ μ' b

end Light.Sec3.ChanHe

end
end

section

/-!
# The host of the reduction from 3SUM to Convolution-3SUM

Theorem 21(a), after [CH20, Theorem 5.1]: 3SUM on n numbers reduces to
instances of Convolution-3SUM.  This file holds the outermost procedure of the reduction.

s3(n, U, x, fr), with a parameter κ that is fixed with the program: the host replaces the bound U by
U' = max U (n^κ) and calls core(n, 2U', x, fr) (`CoreSpec`).  So on all inputs with U ≤ n^κ the
solver of Convolution-3SUM is asked for instances of one and the same length and bound (`chTime`).
The power n^κ is computed by κ multiplications; the text of the program has one assignment for each
of them (`hostPow_ends`).  `hostCall_ends` is the call of core, and `host_spec` the whole.
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Sec3.ChanHe

open ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {d : ℕ}

namespace Host

/-- The number n of numbers, and at the end the answer. -/
abbrev Num : ℕ := 0
/-- The bound U. -/
abbrev Bound : ℕ := 1
/-- The address of the numbers. -/
abbrev Addr : ℕ := 2
/-- The free pointer. -/
abbrev Free : ℕ := 3
/-- n^κ, and then max U (n^κ). -/
abbrev Power : ℕ := 4

end Host

open Host

/-- κ multiplications of Power by n. -/
def hostPow : ℕ → Stmt
  | 0 => .skip
  | κ + 1 => .set Power (v Power *' v Num) ;; hostPow κ

/-- s3(n, U, x, fr): Power := max U (n^κ), and then the answer of the procedure number pCore (core)
on (n, 2 Power, x, fr). -/
def hostBody (κ pCore : ℕ) : Stmt :=
  .set Power (k 1) ;;
  hostPow κ ;;
  .ite (v Power <' v Bound) (.set Power (v Bound)) .skip ;;
  .call pCore [v Num, v Power +' v Power, v Addr, v Free] Num

/-- **The κ multiplications** take n^j to n^(j + κ), if all these powers fit in a word. -/
theorem hostPow_ends {n B : ℕ} {U a fr : ℤ} {μ : ℕ → ℤ} (hB : (B : ℤ) ≤ lim.word) (κ : ℕ) :
    ∀ j : ℕ, (∀ i ≤ j + κ, n ^ i ≤ B) →
      Ends lim P d (hostPow κ) ⟨frame [n, U, a, fr, (n ^ j : ℕ)], μ⟩ (4 * κ) fun σ' =>
        σ' = ⟨frame [n, U, a, fr, (n ^ (j + κ) : ℕ)], μ⟩ := by
  induction κ with
  | zero => exact fun j _ => Ends.skip rfl
  | succ κ ih =>
    intro j hb
    have hfits : (n : ℤ) ^ j * n ≤ lim.word :=
      le_trans (by exact_mod_cast hb (j + 1) (by omega)) hB
    have hpos : 0 ≤ (n : ℤ) ^ j * n := by positivity
    unfold hostPow
    -- Power := Power * Num
    light_set (n ^ (j + 1) : ℕ) using pow_succ
    rw [show j + (κ + 1) = j + 1 + κ by omega]
    exact (ih (j + 1) fun i hi => hb i (by omega)).mono (by simp; omega) fun _ h => h

/-- **The call of core**, with max U (n^κ) in Power. -/
theorem hostCall_ends {κ pCore : ℕ} {T : ℕ → ℕ → ℕ} {r : ℕ → ℕ → Need}
    (hC : CoreSpec lim P pCore T r) {x : VecInst} {μ : ℕ → ℤ} {fr : ℕ} (hpre : x.Pre μ fr)
    (hok : (chNeed κ r x.N x.U).Ok lim fr d) :
    Ends lim P d (.call pCore [v Num, v Power +' v Power, v Addr, v Free] Num)
      ⟨frame [(x.N : ℤ), x.U, x.a, fr, (max x.U (x.N ^ κ) : ℕ)], μ⟩
      (8 + coreTime T x.N (2 * max x.U (x.N ^ κ))) fun σ' =>
        σ'.loc 0 = flag (ThreeSum (vecOf x.N x.X)) ∧ Kept μ σ'.mem fr := by
  have hword := hok.word
  have hdepth := hok.depth
  simp only [chNeed] at hword hdepth
  have hU := hpre.U_pos
  have hUle : x.U ≤ max x.U (x.N ^ κ) := le_max_left _ _
  have hle : max x.U (x.N ^ κ) ≤ x.N ^ κ + x.U := max_le (by omega) (by omega)
  have hcells : fr + (coreNeed r x.N (2 * max x.U (x.N ^ κ))).cells ≤ lim.space := hok.cells
  generalize max x.U (x.N ^ κ) = U' at *
  have hentries : AbsLe x.X U' := fun y hy => (hpre.le y hy).trans (by exact_mod_cast hUle)
  have hneed : (coreNeed r x.N (2 * U')).Ok lim fr (d + 1) :=
    { word := le_trans (by exact_mod_cast (by omega)) hword
      cells := hcells
      space := hok.space
      depth := by omega }
  -- Num := pCore(Num, Power + Power, Addr, Free)
  exact Ends.callTo (hC (d + 1) x.N U' x.a fr x.X μ hpre.len hentries hpre.seg hpre.below
    hpre.N_pos (hU.trans hUle) hneed) (fun res μ' h => h)

/-- **The host**: from the specification of core to what the task 3SUM asks. -/
theorem host_spec {κ pCore : ℕ} {T : ℕ → ℕ → ℕ} {r : ℕ → ℕ → Need}
    (hC : CoreSpec lim P pCore T r) {x : VecInst} {μ : ℕ → ℤ} {fr : ℕ} (hpre : x.Pre μ fr)
    (hok : (chNeed κ r x.N x.U).Ok lim fr d) :
    Ends lim P d (hostBody κ pCore) ⟨frame [(x.N : ℤ), x.U, x.a, fr], μ⟩ (chTime κ T x.N x.U)
      fun σ' => σ'.loc 0 = flag (ThreeSum (vecOf x.N x.X)) ∧ Kept μ σ'.mem fr := by
  have hword := hok.word
  simp only [chNeed] at hword
  have hpow : 1 ≤ x.N ^ κ := Nat.one_le_pow _ _ hpre.N_pos
  have hB : ((x.N ^ κ : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega)) hword
  have hcall := hostCall_ends hC hpre hok
  unfold hostBody chTime
  -- Power := 1
  light_set (x.N ^ 0 : ℕ)
  -- the κ multiplications
  light_piece (hostPow_ends hB κ 0 fun i hi =>
    Nat.pow_le_pow_right hpre.N_pos (by omega)) with _ rfl
  rw [Nat.zero_add]
  -- if Power < Bound then Power := Bound
  refine Ends.iteThen (fun hc => ?_) (fun hc => ?_)
  · have hc' : x.N ^ κ < x.U := by exact_mod_cast (show ((x.N ^ κ : ℕ) : ℤ) < x.U from hc)
    rw [max_eq_left hc'.le] at hcall ⊢
    -- Power := Bound, and the call
    light_set x.U
    exact hcall.mono (by light_time) fun _ h => h
  · have hc' : ¬ x.N ^ κ < x.U := fun h => hc (show ((x.N ^ κ : ℕ) : ℤ) < x.U by exact_mod_cast h)
    rw [max_eq_right (not_lt.1 hc')] at hcall ⊢
    -- skip, and the call
    exact Ends.next _ (Ends.skip (T := 0) (hcall.mono (by light_time) fun _ h => h))

end Light.Sec3.ChanHe

end
end

section

/-!
# 3SUM from Convolution-3SUM: the routines of the general library

The programs of the reduction call five routines of the general library: the remainder, the two
logarithms, the sieve and sorting.  Each theorem here says that the routine meets the specification
under which the reduction calls it (`EmodSpec`, `Log2Spec`, `Clog2Spec`, `PrimesSpec`, `SortSpec`).
The library's theorem about the body gives the result.  What is left is to read the limits off the
need, and to compare the library's count of steps with the rounder time function of the
specification.
-/

public section

namespace Light.Sec3.ChanHe

variable {lim : Limits} {P : Program} {p : ℕ}

/-- `⌈log₂ x⌉ ≤ ⌊log₂ x⌋ + 1`. -/
private theorem clog_le_log_succ (x : ℕ) : Nat.clog 2 x ≤ Nat.log 2 x + 1 :=
  Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by norm_num) x).le

/-- The remainder. -/
theorem emodSpec_of (hP : P[p]? = some emodBody) : EmodSpec lim P p := by
  intro d fr V M x μ hM hx hok
  have hword := hok.word
  have hcells := hok.cells
  simp only [emodNeed] at hword hcells
  push_cast at hword
  have hrounds := emodRounds_le (M := M) (show x.natAbs ≤ V by have := abs_le.mp hx; omega)
  refine (emod_meets hP ⟨hM, hok.space, hword, hcells⟩ hx).mono_time ?_
  unfold tEmod emodTime
  omega

/-- The logarithm, rounded down. -/
theorem log2Spec_of (hP : P[p]? = some log2Body) : Log2Spec lim P p := by
  intro d x μ hword
  refine (log2_meets hP μ (by push_cast; omega)).mono_time ?_
  unfold tLog2 log2Time
  omega

/-- The logarithm, rounded up. -/
theorem clog2Spec_of (hP : P[p]? = some clog2Body) : Clog2Spec lim P p := by
  intro d x μ hword
  have := clog_le_log_succ x
  refine (clog2_meets hP μ (by push_cast; omega)).mono_time ?_
  unfold tLog2 clog2Time
  omega

/-- The sieve. -/
theorem primesSpec_of (hP : P[p]? = some sieveBody) : PrimesSpec lim P p := by
  intro d fr m out μ hout hok
  have hword := hok.word
  have hcells := hok.cells
  simp only [primesNeed] at hword hcells
  push_cast at hword
  refine (sieve_meets hP ⟨hok.space, by push_cast; omega, hout, hcells⟩).mono ?_
    fun _ _ ⟨hcount, hseg, hkept⟩ => ⟨hcount, hseg, hkept.mono fun _ ha => ⟨ha.2, Or.inl ha.1⟩⟩
  -- `15 m (⌊log₂ m⌋ + 5) + …` against `60 m (⌊log₂ m⌋ + 2) + 60`
  unfold tPrimes sieveTime
  rw [mul_assoc 15, mul_assoc 60, mul_add m, mul_add m]
  omega

/-- Sorting.  The program holds sort at the number p, and half, merge and copy, which sort
calls. -/
theorem sortSpec_of {pHalf pMerge pCopy : ℕ} (C : MergeSort.Procs P p pHalf pMerge pCopy) :
    SortSpec lim P p := by
  intro d fr a V L μ hseg _ hbelow hok
  have hword := hok.word
  have hcells := hok.cells
  have hdepth := hok.depth
  simp only [sortNeed] at hword hcells hdepth
  push_cast at hword
  have hclog := clog_le_log_succ L.length
  refine (sort_meets C hok.space (by omega) hseg hbelow hcells d (by omega)).mono ?_ fun _ _ h => h
  -- `n ⌈log₂ n⌉ ≤ n (⌊log₂ n⌋ + 1)`
  have hmul := Nat.mul_le_mul_left L.length hclog
  unfold tSort sortTime
  rw [mul_assoc 80, mul_add L.length] at *
  omega

end Light.Sec3.ChanHe

end
end

section

/-!
# The reduction from 3SUM to Convolution-3SUM: the modulus of a node

For Theorem 21(a).  The modulus of a node of the recursion tree of
[CH20, Theorem 5.1] is the product of two primes up to m: p₁ is the least prime q such that the
three sets have few colliding pairs modulo q (`firstP`), and p₂ the least prime q such that few of
these pairs still collide modulo p₁ q (`secondP`).

* search(mult, s₁, l₁, s₂, l₂, s₃, l₃, b₁, b₂, b₃, np, pr, cnt, fr) runs through the primes q in
  ascending order and returns the first one for which each of the three sets has at most bᵢ / np
  colliding pairs modulo mult · q (`Good`), and 1 if there is none (`search_spec`).  It always runs
  through all candidates.  A round (`searchRound_ends`) makes three tests (`check_ends`,
  `searchChecks_ends`) and records the candidate; that the first good element of the sorted list is
  the least good element of the set is `pick_filter`.
* modulus calls search twice, as in the definitions of the two primes, with three calls of coll in
  between, and returns the product; if there is no prime at all it returns 1 (`modulus_spec`).
-/

@[expose] public section

namespace Light.Sec3.ChanHe

open ThreeSumApsp ThreeSumApsp.ChanHe Finset

variable {lim : Limits} {P : Program}

namespace FirstGood

/-! ## The least good element of a set is the first good element of its sorted list -/

/-- The first good element of a list, and 0 if there is none. -/
def hit (good : ℕ → Prop) [DecidablePred good] (l : List ℕ) : ℕ :=
  (l.find? fun q => decide (good q)).getD 0

variable {good : ℕ → Prop} [DecidablePred good]

/-- One more candidate: it counts if it is good and no earlier one was. -/
theorem hit_snoc {l : List ℕ} (hl : ∀ x ∈ l, x ≠ 0) (q : ℕ) :
    hit good (l ++ [q]) = if hit good l = 0 then (if good q then q else 0) else hit good l := by
  unfold hit
  rw [List.find?_append]
  cases h : l.find? fun q => decide (good q) with
  | none =>
    by_cases hq : good q <;> simp [hq]
  | some x =>
    have hx : x ≠ 0 := hl x (List.mem_of_find?_eq_some h)
    simp [hx]

/-- The first good element among the first t + 1 elements of a list. -/
theorem hit_take_succ {l : List ℕ} (hl : ∀ x ∈ l, x ≠ 0) {t : ℕ} (ht : t < l.length) :
    hit good (l.take (t + 1)) = if hit good (l.take t) = 0 then (if good l[t] then l[t] else 0)
      else hit good (l.take t) := by
  rw [List.take_succ_eq_append_getElem ht, hit_snoc fun x hx => hl x (List.mem_of_mem_take hx)]

/-- The least good element of a set of positive numbers, from its sorted list. -/
theorem pick_filter (Q : Finset ℕ) (h0 : ∀ q ∈ Q, q ≠ 0) :
    pick {q ∈ Q | good q}
      = if hit good (Q.sort (· ≤ ·)) = 0 then 1 else hit good (Q.sort (· ≤ ·)) := by
  unfold hit
  cases h : (Q.sort (· ≤ ·)).find? (fun q => decide (good q)) with
  | none =>
    have hempty : ({q ∈ Q | good q} : Finset ℕ) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro q hq
      simpa using List.find?_eq_none.1 h q ((Finset.mem_sort _).2 hq)
    simp [pick, hempty]
  | some x =>
    obtain ⟨hx, as, bs, hl, has⟩ := List.find?_eq_some_iff_append.1 h
    have hxQ : x ∈ Q := (Finset.mem_sort (· ≤ ·)).1 (by rw [hl]; simp)
    have hgood : good x := by simpa using hx
    have hmem : x ∈ ({q ∈ Q | good q} : Finset ℕ) := by simp [hxQ, hgood]
    have hne : ({q ∈ Q | good q} : Finset ℕ).Nonempty := ⟨x, hmem⟩
    have hsorted := Finset.pairwise_sort Q (· ≤ ·)
    rw [hl, List.pairwise_append] at hsorted
    have hmin : ({q ∈ Q | good q} : Finset ℕ).min' hne = x := by
      apply le_antisymm (Finset.min'_le _ _ hmem)
      apply Finset.le_min'
      intro y hy
      obtain ⟨hyQ, hyg⟩ := Finset.mem_filter.1 hy
      have hyl : y ∈ as ++ x :: bs := by
        rw [← hl]
        exact (Finset.mem_sort _).2 hyQ
      rcases List.mem_append.1 hyl with hbefore | hfrom
      · exact absurd hyg (by simpa using has y hbefore)
      · rcases List.mem_cons.1 hfrom with rfl | hafter
        · exact le_rfl
        · exact (List.pairwise_cons.1 hsorted.2.1).1 y hafter
    simp [pick, hne, hmin, h0 x hxQ]

/-- The least element of a set of primes up to m, or 1, lies between 1 and m. -/
theorem pick_bounds {m : ℕ} (hm : 1 ≤ m) {T : Finset ℕ} (hT : T ⊆ Nat.primesLE m) :
    1 ≤ pick T ∧ pick T ≤ m := by
  unfold pick
  split_ifs with h
  · have := Nat.mem_primesLE.1 (hT (Finset.min'_mem T h))
    exact ⟨this.2.one_le, this.1⟩
  · exact ⟨le_rfl, hm⟩

end FirstGood

open FirstGood

/-! ## One test of a candidate -/

namespace Search

/-- The local variables of search: the arguments mult, s₁, l₁, s₂, l₂, s₃, l₃, b₁, b₂, b₃, np, pr,
cnt, fr; the number of the candidate; the first good candidate found so far (0 if none); the modulus
mult · q; a number of colliding pairs; and whether the candidate has passed all tests so far.  Local
0 also takes the result. -/
abbrev Mult : ℕ := 0
@[inherit_doc Mult] abbrev Result : ℕ := 0
@[inherit_doc Mult] abbrev Set1 : ℕ := 1
@[inherit_doc Mult] abbrev Len1 : ℕ := 2
@[inherit_doc Mult] abbrev Set2 : ℕ := 3
@[inherit_doc Mult] abbrev Len2 : ℕ := 4
@[inherit_doc Mult] abbrev Set3 : ℕ := 5
@[inherit_doc Mult] abbrev Len3 : ℕ := 6
@[inherit_doc Mult] abbrev Bound1 : ℕ := 7
@[inherit_doc Mult] abbrev Bound2 : ℕ := 8
@[inherit_doc Mult] abbrev Bound3 : ℕ := 9
@[inherit_doc Mult] abbrev NumPrimes : ℕ := 10
@[inherit_doc Mult] abbrev Primes : ℕ := 11
@[inherit_doc Mult] abbrev Count : ℕ := 12
@[inherit_doc Mult] abbrev Free : ℕ := 13
@[inherit_doc Mult] abbrev Idx : ℕ := 14
@[inherit_doc Mult] abbrev Found : ℕ := 15
@[inherit_doc Mult] abbrev Modulus : ℕ := 16
@[inherit_doc Mult] abbrev Pairs : ℕ := 17
@[inherit_doc Mult] abbrev Passed : ℕ := 18

end Search

open Search in
/-- One test: pairs := coll(len, s, modulus, cnt, fr); if b < pairs * np then passed := 0.  The set
has its length in local xl and its address in local xs, and the bound b is in local xb. -/
def checkStmt (pColl xl xs xb : ℕ) : Stmt :=
  .call pColl [v xl, v xs, v Modulus, v Count, v Free] Pairs ;;
  .ite (v xb <' v Pairs *' v NumPrimes) (.set Passed (k 0)) .skip

/-- **One test** leaves the number of colliding pairs in the local Pairs, and puts 0 in the local
Passed if it is too large.  The locals are arbitrary, since the test is made for each of
the three sets; hloc says what the test reads, and for a state that is written as a list it holds by
definition.  The bound must not stand in Pairs, which the call overwrites (hxb). -/
theorem check_ends {pColl : ℕ} (hColl : CollSpec lim P pColl)
    {d fr V Mo s len cnt cap np b xl xs xb : ℕ} {S : Finset ℤ} {loc μ : ℕ → ℤ}
    (hB : BucketMem μ fr V Mo s len cnt cap S) (hok : (collNeed len V Mo).Ok lim fr (d + 1))
    (hprod : (len : ℤ) ^ 2 * np ≤ lim.word) (hxb : xb ≠ Search.Pairs := by decide)
    (hloc : loc xl = len ∧ loc xs = s ∧ loc xb = b ∧ loc Search.Modulus = Mo ∧
      loc Search.Count = cnt ∧ loc Search.Free = fr ∧ loc Search.NumPrimes = np := by
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) :
    Ends lim P d (checkStmt pColl xl xs xb) ⟨loc, μ⟩ (15 + tColl len V) fun σ' =>
      ∃ μ', Kept μ μ' fr ∧ σ' = ⟨updateLocals loc [(Search.Pairs, (coll S Mo : ℤ)),
        (Search.Passed, if coll S Mo * np ≤ b then loc Search.Passed else 0)], μ'⟩ := by
  obtain ⟨el, es, eb, emod, ecnt, efr, enp⟩ := hloc
  have hdepth := hok.depth
  have hcoll : (coll S Mo : ℤ) * np ≤ lim.word := by
    have hsq : coll S Mo ≤ len ^ 2 := hB.set.card ▸ coll_le_sq S Mo
    exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hsq) (by positivity)) hprod
  have hnonneg : (0 : ℤ) ≤ (coll S Mo : ℤ) * np := by positivity
  simp only [checkStmt, Search.Modulus, Search.Count, Search.Free, Search.Pairs, Search.NumPrimes,
    Search.Passed]
  -- pairs := coll(len, s, modulus, cnt, fr)
  refine Ends.callThen (hColl (d + 1) fr V Mo s len cnt cap S μ hB hok) ?_
    (by simp [el, es, emod, ecnt, efr])
  rintro _ μ' ⟨rfl, kept⟩
  -- if b < pairs * np
  refine Ends.iteLast (fun hlarge => ?_) (fun hsmall => ?_) (by simp [enp]; omega)
  · -- passed := 0
    have hlarge' : ¬ coll S Mo * np ≤ b := fun h => by
      have hlt : (b : ℤ) < (coll S Mo : ℤ) * np := by simpa [hxb, eb, enp] using hlarge
      have hle : ((coll S Mo * np : ℕ) : ℤ) ≤ b := by exact_mod_cast h
      push_cast at hle
      omega
    exact Ends.setLast ⟨μ', kept, by simp [if_neg hlarge']⟩ (by simp; omega)
  · have hsmall' : coll S Mo * np ≤ b := by
      have hnlt : ¬ (b : ℤ) < (coll S Mo : ℤ) * np := by simpa [hxb, eb, enp] using hsmall
      exact_mod_cast not_lt.1 hnlt
    refine Ends.skip ⟨μ', kept, ?_⟩
    rw [if_pos hsmall', updateLocals, updateLocals, updateLocals,
      show loc Search.Passed = Function.update loc Search.Pairs
        (coll S Mo : ℤ) Search.Passed by simp,
      Function.update_eq_self]

/-! ## The search -/

open Search in
/-- The three tests of a candidate. -/
def searchChecks (pColl : ℕ) : Stmt :=
  checkStmt pColl Len1 Set1 Bound1 ;;
  checkStmt pColl Len2 Set2 Bound2 ;;
  checkStmt pColl Len3 Set3 Bound3

open Search in
/-- The candidate is recorded: if passed = 1 and found = 0 then found := mem[pr + t]. -/
def searchRecord : Stmt :=
  .ite (v Passed =' k 1) (.ite (v Found =' k 0) (.set Found (M (v Primes +' v Idx))) .skip) .skip

open Search in
/-- A round of search, for candidate number t: modulus := mult * mem[pr + t]; passed := 1; the three
tests; the candidate is recorded. -/
def searchRound (pColl : ℕ) : Stmt :=
  .set Modulus (v Mult *' M (v Primes +' v Idx)) ;;
  .set Passed (k 1) ;;
  searchChecks pColl ;;
  searchRecord

open Search in
/-- search(mult, s₁, l₁, s₂, l₂, s₃, l₃, b₁, b₂, b₃, np, pr, cnt, fr): found := 0; a round for each
t < np; return found, or 1 if found = 0. -/
def searchBody (pColl : ℕ) : Stmt :=
  .set Found (k 0) ;;
  .for Idx (v NumPrimes) (searchRound pColl) ;;
  .ite (v Found =' k 0) (.set Result (k 1)) (.set Result (v Found))

section search

variable {d pColl : ℕ} {x : SearchArgs} {μ : ℕ → ℤ}

/-- There are at most m² + 1 primes up to m.  (This is the shape y ≤ M + 1 that `mul_le_word` asks
for, with M = m².) -/
theorem Env.Ok.np_le {e : Env} (h : e.Ok μ) : e.np ≤ e.m * e.m + 1 := by
  have hcard := h.primes.1 ▸ Nat.card_primesLE_le e.m
  have hsq := Nat.le_mul_self e.m
  omega

/-- What is allowed for search covers what coll needs one level of calls further down. -/
theorem collNeed_ok_of_search {fr n V m l Mo : ℕ} (hok : (searchNeed n V m).Ok lim fr d)
    (hl : l ≤ n) (hMo : Mo ≤ m * m) : (collNeed l V Mo).Ok lim fr (d + 1) :=
  hok.mono (wordNeed_mono hl hMo) (by simp only [collNeed, searchNeed]; omega)
    (by simp only [collNeed, searchNeed]; omega)

/-- The time of the three tests of a candidate. -/
def tChecks (x : SearchArgs) : ℕ :=
  45 + (tColl x.X₁.len x.V + tColl x.X₂.len x.V + tColl x.X₃.len x.V)

/-- **The three tests** leave 1 in the local Passed if the candidate is good, and 0 if not. -/
theorem searchChecks_ends (hColl : CollSpec lim P pColl) (hN : NodeMem μ x.toNodeArgs)
    (hok : (searchNeed x.n x.V x.m).Ok lim x.fr d) {q t found : ℕ} {c : ℤ}
    (hM1 : 1 ≤ x.mult * q) (hM : x.mult * q ≤ x.m * x.m) :
    Ends lim P d (searchChecks pColl)
      ⟨frame (x.vals ++ [(t : ℤ), found, (x.mult * q : ℕ), c, 1]), μ⟩ (tChecks x) fun σ' =>
      ∃ (c' : ℤ) (μ' : ℕ → ℤ), Kept μ μ' x.fr ∧ σ' = ⟨frame (x.vals ++
        [(t : ℤ), found, (x.mult * q : ℕ), c', if x.Good q then 1 else 0]), μ'⟩ := by
  have hprod : ∀ l ≤ x.n, (l : ℤ) ^ 2 * x.np ≤ lim.word := fun l hl => by
    simpa using mul_le_word (x := l ^ 2) (z := 1) hok.word (Nat.pow_le_pow_left (by omega) 2)
      hN.envOk.np_le (by omega)
  unfold tChecks
  -- the first set
  light_piece (check_ends hColl (hN.set₁.bucket hN.envOk hM1 hM)
    (collNeed_ok_of_search hok hN.set₁.le hM) (hprod _ hN.set₁.le)) with _ ⟨μ₁, kept₁, rfl⟩
  have hN₁ := hN.kept kept₁
  -- the second set
  light_piece (check_ends hColl (hN₁.set₂.bucket hN₁.envOk hM1 hM)
    (collNeed_ok_of_search hok hN.set₂.le hM) (hprod _ hN.set₂.le)) with _ ⟨μ₂, kept₂, rfl⟩
  have hN₂ := hN₁.kept kept₂
  -- the third set
  light_piece (check_ends hColl (hN₂.set₃.bucket hN₂.envOk hM1 hM)
    (collNeed_ok_of_search hok hN.set₃.le hM) (hprod _ hN.set₃.le)) with _ ⟨μ₃, kept₃, rfl⟩
  refine ⟨coll x.X₃.set (x.mult * q), μ₃, kept₁.trans (kept₂.trans kept₃), ?_⟩
  by_cases h₁ : coll x.X₁.set (x.mult * q) * x.np ≤ x.b₁ <;>
    by_cases h₂ : coll x.X₂.set (x.mult * q) * x.np ≤ x.b₂ <;>
    by_cases h₃ : coll x.X₃.set (x.mult * q) * x.np ≤ x.b₃ <;>
    simp [update_frame_setLocal, SearchArgs.Good, h₁, h₂, h₃]

/-- The candidates of search: the primes up to m, in ascending order. -/
abbrev SearchArgs.candidates (x : SearchArgs) : List ℕ := (Nat.primesLE x.m).sort (· ≤ ·)

/-- The state before candidate number t is tested: the local Found holds the first good candidate
among the first t (0 if there is none), the locals Modulus, Pairs and Passed hold anything, and no
cell below the free pointer has changed. -/
def SearchInv (μ : ℕ → ℤ) (x : SearchArgs) (t : ℕ) (σ : State) : Prop :=
  ∃ (y z w : ℤ) (μ' : ℕ → ℤ), Kept μ μ' x.fr ∧
    σ = ⟨frame (x.vals ++ [(t : ℤ), (hit x.Good (x.candidates.take t) : ℕ), y, z, w]), μ'⟩

/-- **The candidate is recorded** if it is good and no earlier one was. -/
theorem searchRecord_ends {g : Prop} [Decidable g] {t found q : ℕ} {y c : ℤ}
    (hread : μ (x.pr + t) = (q : ℕ)) (hpr : x.pr + t < lim.space)
    (hw : (lim.space : ℤ) ≤ lim.word) (hone : (1 : ℤ) ≤ lim.word) :
    Ends lim P d searchRecord
      ⟨frame (x.vals ++ [(t : ℤ), found, y, c, if g then 1 else 0]), μ⟩ 13 fun σ' =>
      σ' = ⟨frame (x.vals ++ [(t : ℤ),
        ((if found = 0 then (if g then q else 0) else found : ℕ) : ℤ), y, c,
        if g then 1 else 0]), μ⟩ := by
  by_cases hg : g
  · simp only [if_pos hg]
    -- if passed = 1
    refine Ends.iteLast (fun _ => ?_) (fun h => absurd h (by simp))
    -- if found = 0 then found := mem[pr + t]
    refine Ends.iteLast (fun hfirst => ?_) (fun hlater => ?_)
    · have hzero : found = 0 := by simpa using hfirst
      exact Ends.setTo (q : ℤ) (by simp [hzero]) (by light_side [hread])
    · have hpos : ¬ found = 0 := by simpa using hlater
      exact Ends.skip (by simp [hpos])
  · simp only [if_neg hg]
    refine Ends.iteLast (fun h => absurd h (by simp)) (fun _ => Ends.skip ?_)
    by_cases hzero : found = 0 <;> simp [hzero]

/-- **A round of search** tests candidate number t and records it if it is the first good one.  The
conclusion has the form that `Ends.for` asks of a round: the counter is unchanged, and the invariant
holds once it is increased. -/
theorem searchRound_ends (hColl : CollSpec lim P pColl) (hN : NodeMem μ x.toNodeArgs)
    (hmult_pos : 1 ≤ x.mult) (hmult_le : x.mult ≤ x.m)
    (hok : (searchNeed x.n x.V x.m).Ok lim x.fr d) {t : ℕ} (ht : t < x.np) {σ : State}
    (hσ : SearchInv μ x t σ) :
    Ends lim P d (searchRound pColl) σ (tChecks x + 22) fun σ' =>
      σ'.loc Search.Idx = t ∧ SearchInv μ x (t + 1)
        { σ' with loc := Function.update σ'.loc Search.Idx ((t : ℤ) + 1) } := by
  obtain ⟨y, z, w, μ', kept, rfl⟩ := hσ
  have hN' := hN.kept kept
  unfold SearchInv
  generalize hps : x.candidates = ps at *
  have htl : t < ps.length := by rw [← hps, Finset.length_sort, ← hN.envOk.primes.1]; exact ht
  have hprime : ∀ q ∈ ps, q.Prime ∧ q ≤ x.m := fun q hq => by
    rw [← hps, Finset.mem_sort, Nat.mem_primesLE] at hq
    exact ⟨hq.2, hq.1⟩
  obtain ⟨hqp, hqm⟩ := hprime ps[t] (List.getElem_mem htl)
  have hread : μ' (x.pr + t) = (ps[t] : ℕ) := SegN.getElem (hps ▸ hN'.envOk.primes.2) htl
  have hsucc := hit_take_succ (good := x.Good) (fun q hq => (hprime q hq).1.ne_zero) htl
  have hMo : x.mult * ps[t] ≤ x.m * x.m := Nat.mul_le_mul hmult_le hqm
  have hMw : (x.mult : ℤ) * ps[t] ≤ lim.word := by
    exact_mod_cast le_word_of_le (y := x.mult * ps[t]) hok.word (by omega)
  have hMpos : (1 : ℤ) ≤ (x.mult : ℤ) * ps[t] := by
    exact_mod_cast Nat.mul_pos hmult_pos hqp.one_le
  have hw := hok.space
  have hcells := hok.cells
  have hpr := hN.envOk.belowPr
  -- modulus := mult * mem[pr + t]
  light_set (x.mult * ps[t] : ℕ) using hread
  -- passed := 1
  light_set 1
  -- the three tests
  light_piece (searchChecks_ends hColl hN' hok (Nat.mul_pos hmult_pos hqp.one_le) hMo)
    with _ ⟨c, μ'', kept', rfl⟩
  -- the candidate is recorded
  light_piece (searchRecord_ends ((kept' _ (by omega)).trans hread) (by omega) hw (by omega))
    with _ rfl
  exact ⟨by simp, _, c, _, μ'', kept.trans kept', by rw [update_frame_setLocal, hsucc]; rfl⟩

/-- **search** meets its specification. -/
theorem search_spec {p : ℕ} (hP : P[p]? = some (searchBody pColl)) (hColl : CollSpec lim P pColl) :
    SearchSpec lim P p := by
  intro x μ hN hmult_pos hmult_le d hok
  refine .of_body hP ?_
  have hone : ((1 : ℕ) : ℤ) ≤ lim.word := le_word_of_le hok.word (by omega)
  have hnp : (x.np : ℤ) ≤ lim.word := le_word_of_le hok.word hN.envOk.np_le
  -- found := 0
  refine Ends.setToThen 0 ?_ (hT := by simp [tSearch])
  -- for t < np
  refine Ends.next _ (Ends.for (SearchInv μ x) x.np (tChecks x + 22) ?start ?round ?done ?bound
    (hT := le_rfl)) (by simp [tSearch, tChecks]; ring_nf; omega)
  case start =>
    exact ⟨0, 0, 0, μ, .refl, by rw [update_frame_setLocal, ← frame_append_zeros _ 3]; rfl⟩
  case round => exact fun t σ ht _ hσ => searchRound_ends hColl hN hmult_pos hmult_le hok ht hσ
  case done =>
    rintro _ - ⟨y, z, w, μ', kept, rfl⟩
    have hpick := pick_filter (good := x.Good) (Nat.primesLE x.m)
      fun q hq => (Nat.prime_of_mem_primesLE hq).ne_zero
    rw [List.take_of_length_le (by rw [Finset.length_sort, hN.envOk.primes.1])]
    generalize hit x.Good x.candidates = found at *
    -- return found, or 1 if found = 0
    refine Ends.iteLast (fun hnone => ?_) (fun hsome => ?_)
      (hT := by simp [tSearch, tChecks]; ring_nf; omega)
    · have hzero : found = 0 := by simpa using hnone
      exact Ends.setTo 1 ⟨by simp [hpick, hzero], kept⟩
        (hT := by simp [tSearch, tChecks]; ring_nf; omega)
    · have hpos : ¬ found = 0 := by simpa using hsome
      exact Ends.setTo found ⟨by simp [hpick, hpos], kept⟩
        (hT := by simp [tSearch, tChecks]; ring_nf; omega)
  case bound =>
    rintro t _ - - ⟨y, z, w, μ', -, rfl⟩
    simp

end search

/-! ## The modulus -/

namespace Modulus

/-- The local variables of modulus: the arguments s₁, l₁, s₂, l₂, s₃, l₃, Λ, np, pr, cnt, fr; the
two primes; and the numbers of colliding pairs of the three sets modulo the first prime.  Local 0
also takes the result. -/
abbrev Set1 : ℕ := 0
@[inherit_doc Set1] abbrev Result : ℕ := 0
@[inherit_doc Set1] abbrev Len1 : ℕ := 1
@[inherit_doc Set1] abbrev Set2 : ℕ := 2
@[inherit_doc Set1] abbrev Len2 : ℕ := 3
@[inherit_doc Set1] abbrev Set3 : ℕ := 4
@[inherit_doc Set1] abbrev Len3 : ℕ := 5
@[inherit_doc Set1] abbrev Digits : ℕ := 6
@[inherit_doc Set1] abbrev NumPrimes : ℕ := 7
@[inherit_doc Set1] abbrev Primes : ℕ := 8
@[inherit_doc Set1] abbrev Count : ℕ := 9
@[inherit_doc Set1] abbrev Free : ℕ := 10
@[inherit_doc Set1] abbrev Prime1 : ℕ := 11
@[inherit_doc Set1] abbrev Prime2 : ℕ := 12
@[inherit_doc Set1] abbrev Pairs1 : ℕ := 13
@[inherit_doc Set1] abbrev Pairs2 : ℕ := 14
@[inherit_doc Set1] abbrev Pairs3 : ℕ := 15

end Modulus

open Modulus in
/-- The numbers of colliding pairs of the three sets modulo the first prime. -/
def modulusColls (pColl : ℕ) : Stmt :=
  .call pColl [v Len1, v Set1, v Prime1, v Count, v Free] Pairs1 ;;
  .call pColl [v Len2, v Set2, v Prime1, v Count, v Free] Pairs2 ;;
  .call pColl [v Len3, v Set3, v Prime1, v Count, v Free] Pairs3

open Modulus in
/-- The two searches of modulus, with the three calls of coll between them, and the product. -/
def modulusMain (pSearch pColl : ℕ) : Stmt :=
  .call pSearch
    [k 1, v Set1, v Len1, v Set2, v Len2, v Set3, v Len3,
      k 3 *' v Digits *' v Len1 *' v Len1,
      k 3 *' v Digits *' v Len2 *' v Len2,
      k 3 *' v Digits *' v Len3 *' v Len3,
      v NumPrimes, v Primes, v Count, v Free] Prime1 ;;
  modulusColls pColl ;;
  .call pSearch
    [v Prime1, v Set1, v Len1, v Set2, v Len2, v Set3, v Len3,
      k 3 *' v Digits *' v Pairs1,
      k 3 *' v Digits *' v Pairs2,
      k 3 *' v Digits *' v Pairs3,
      v NumPrimes, v Primes, v Count, v Free] Prime2 ;;
  .set Result (v Prime1 *' v Prime2)

open Modulus in
/-- modulus(s₁, l₁, s₂, l₂, s₃, l₃, Λ, np, pr, cnt, fr) returns 1 if there is no prime, and the
product of the two primes otherwise. -/
def modulusBody (pSearch pColl : ℕ) : Stmt :=
  .ite (v NumPrimes =' k 0) (.set Result (k 1)) (modulusMain pSearch pColl)

section modulus

variable {d Λ pSearch pColl : ℕ} {a : NodeArgs} {μ : ℕ → ℤ}

/-- The arguments of the first search: the moduli are the primes, and the bounds are 3 Λ lᵢ². -/
@[simp] def NodeArgs.firstSearch (a : NodeArgs) (Λ : ℕ) : SearchArgs :=
  { toNodeArgs := a, mult := 1, b₁ := 3 * Λ * a.X₁.len * a.X₁.len,
    b₂ := 3 * Λ * a.X₂.len * a.X₂.len, b₃ := 3 * Λ * a.X₃.len * a.X₃.len }

/-- The arguments of the second search: the moduli are the multiples of p₁ by the primes, and the
bounds are 3 Λ times the numbers of colliding pairs modulo p₁. -/
@[simp] def NodeArgs.secondSearch (a : NodeArgs) (Λ p₁ : ℕ) : SearchArgs :=
  { toNodeArgs := a, mult := p₁, b₁ := 3 * Λ * coll a.X₁.set p₁, b₂ := 3 * Λ * coll a.X₂.set p₁,
    b₃ := 3 * Λ * coll a.X₃.set p₁ }

/-- The first search returns the first prime of the node. -/
theorem search_meets_firstP (hSearch : SearchSpec lim P pSearch) (hN : NodeMem μ a) (hm : 1 ≤ a.m)
    (hok : (searchNeed a.n a.V a.m).Ok lim a.fr d) :
    Meets lim P pSearch d (a.firstSearch Λ).vals μ (tSearch a.np a.X₁.len a.X₂.len a.X₃.len a.V)
      fun r μ' => r = (firstP (Nat.primesLE a.m) Λ a.X₁.set a.X₂.set a.X₃.set : ℤ) ∧
        Kept μ μ' a.fr := by
  refine (hSearch (a.firstSearch Λ) μ hN le_rfl hm d hok).mono le_rfl ?_
  rintro _ μ' ⟨rfl, kept⟩
  refine ⟨?_, kept⟩
  unfold firstP SearchArgs.Good
  simp only [NodeArgs.firstSearch, one_mul, ← hN.envOk.primes.1, hN.set₁.set.card, hN.set₂.set.card,
    hN.set₃.set.card, sq, mul_assoc]

/-- The second search returns the second prime of the node. -/
theorem search_meets_secondP (hSearch : SearchSpec lim P pSearch) (hN : NodeMem μ a) {p₁ : ℕ}
    (hp₁_pos : 1 ≤ p₁) (hp₁_le : p₁ ≤ a.m) (hok : (searchNeed a.n a.V a.m).Ok lim a.fr d) :
    Meets lim P pSearch d (a.secondSearch Λ p₁).vals μ
      (tSearch a.np a.X₁.len a.X₂.len a.X₃.len a.V)
      fun r μ' => r = (secondP (Nat.primesLE a.m) Λ a.X₁.set a.X₂.set a.X₃.set p₁ : ℤ) ∧
        Kept μ μ' a.fr := by
  refine (hSearch (a.secondSearch Λ p₁) μ hN hp₁_pos hp₁_le d hok).mono le_rfl ?_
  rintro _ μ' ⟨rfl, kept⟩
  refine ⟨?_, kept⟩
  unfold secondP SearchArgs.Good
  simp only [NodeArgs.secondSearch, ← hN.envOk.primes.1]
  rfl

section words

variable {n V m : ℕ}

/-- The bounds that are handed to search fit in a word: 3 Λ x for x up to (n + 1)². -/
theorem three_lam_mul_le (hword : ((wordNeed n V (m * m) : ℕ) : ℤ) ≤ lim.word) (hΛ : Λ ≤ V + 2)
    {x : ℕ} (hx : x ≤ (n + 1) ^ 2) : 0 ≤ 3 * (Λ : ℤ) * x ∧ 3 * (Λ : ℤ) * x ≤ lim.word := by
  have h := mul_le_word (y := 1) (z := 3 * Λ) hword hx (by omega) (by omega)
  push_cast at h
  exact ⟨by positivity, by linarith⟩

/-- The same for a length and its square. -/
theorem three_lam_sq_le (hword : ((wordNeed n V (m * m) : ℕ) : ℤ) ≤ lim.word) (hΛ : Λ ≤ V + 2)
    {l : ℕ} (hl : l ≤ n) : (0 ≤ 3 * (Λ : ℤ) * l ∧ 3 * (Λ : ℤ) * l ≤ lim.word) ∧
      0 ≤ 3 * (Λ : ℤ) * l * l ∧ 3 * (Λ : ℤ) * l * l ≤ lim.word := by
  have hsq : l * l ≤ (n + 1) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  have h := three_lam_mul_le hword hΛ hsq
  push_cast at h
  rw [← mul_assoc] at h
  exact ⟨three_lam_mul_le hword hΛ ((Nat.le_mul_self l).trans hsq), h⟩

/-- The same for a number of colliding pairs. -/
theorem three_lam_coll_le (hword : ((wordNeed n V (m * m) : ℕ) : ℤ) ≤ lim.word) (hΛ : Λ ≤ V + 2)
    {s l M : ℕ} {S : Finset ℤ} (hS : SetAt μ s l S) (hl : l ≤ n) :
    0 ≤ 3 * (Λ : ℤ) * coll S M ∧ 3 * (Λ : ℤ) * coll S M ≤ lim.word :=
  three_lam_mul_le hword hΛ ((coll_le_sq S M).trans (hS.card ▸ Nat.pow_le_pow_left (by omega) 2))

end words

/-- coll, called for a set of a node. -/
theorem Slot.Ok.coll_meets {e : Env} {X : Slot} {M : ℕ} (h : X.Ok μ e) (he : e.Ok μ)
    (hColl : CollSpec lim P pColl) (hM : 1 ≤ M) (hMm : M ≤ e.m * e.m)
    (hok : (collNeed X.len e.V M).Ok lim e.fr d) :
    Meets lim P pColl d [X.len, X.addr, M, e.cnt, e.fr] μ (tColl X.len e.V) fun r μ' =>
      r = (coll X.set M : ℤ) ∧ Kept μ μ' e.fr :=
  hColl d _ _ _ _ _ _ _ _ μ (h.bucket he hM hMm) hok

/-- **The three calls of coll** between the two searches leave the numbers of colliding pairs modulo
p₁ in Pairs1, Pairs2, Pairs3 and change no cell below the free pointer. -/
theorem modulusColls_ends (hColl : CollSpec lim P pColl) (hN : NodeMem μ a)
    (hok : (modulusNeed a.n a.V a.m).Ok lim a.fr d) {p₁ : ℕ} (hp₁_pos : 1 ≤ p₁)
    (hp₁_le_sq : p₁ ≤ a.m * a.m) :
    Ends lim P d (modulusColls pColl) ⟨frame (a.modulusVals Λ ++ [(p₁ : ℤ)]), μ⟩
      (21 + (tColl a.X₁.len a.V + tColl a.X₂.len a.V + tColl a.X₃.len a.V)) fun σ' =>
      ∃ μ', Kept μ μ' a.fr ∧ σ' = ⟨frame (a.modulusVals Λ ++
        [(p₁ : ℤ), 0, coll a.X₁.set p₁, coll a.X₂.set p₁, coll a.X₃.set p₁]), μ'⟩ := by
  have hdepth := hok.depth
  simp only [modulusNeed] at hdepth
  have hokC : ∀ {l : ℕ}, l ≤ a.n → (collNeed l a.V p₁).Ok lim a.fr (d + 1) := fun hl =>
    hok.mono (wordNeed_mono hl hp₁_le_sq) (by simp only [collNeed, modulusNeed]; omega)
      (by simp only [collNeed, modulusNeed]; omega)
  -- c₁ := coll(l₁, s₁, p₁, cnt, fr)
  light_call (hN.set₁.coll_meets hN.envOk hColl hp₁_pos hp₁_le_sq (hokC hN.set₁.le))
    with _ μ₁ ⟨rfl, kept₁⟩
  have hN₁ := hN.kept kept₁
  -- c₂ := coll(l₂, s₂, p₁, cnt, fr)
  light_call (hN₁.set₂.coll_meets hN₁.envOk hColl hp₁_pos hp₁_le_sq (hokC hN.set₂.le))
    with _ μ₂ ⟨rfl, kept₂⟩
  have hN₂ := hN₁.kept kept₂
  -- c₃ := coll(l₃, s₃, p₁, cnt, fr)
  light_call (hN₂.set₃.coll_meets hN₂.envOk hColl hp₁_pos hp₁_le_sq (hokC hN.set₃.le))
    with _ μ₃ ⟨rfl, kept₃⟩
  exact ⟨μ₃, kept₁.trans (kept₂.trans kept₃), rfl⟩

/-- **The main part of modulus** returns the product of the two primes of the node. -/
theorem modulusMain_ends (hSearch : SearchSpec lim P pSearch) (hColl : CollSpec lim P pColl)
    (hN : NodeMem μ a) (hΛ : Λ ≤ a.V + 2) (hok : (modulusNeed a.n a.V a.m).Ok lim a.fr d)
    (hm : 1 ≤ a.m) :
    Ends lim P d (modulusMain pSearch pColl) ⟨frame (a.modulusVals Λ), μ⟩
      (tModulus a.np a.X₁.len a.X₂.len a.X₃.len a.V - 73) fun σ' =>
      σ'.loc Modulus.Result = (modulus (Nat.primesLE a.m) Λ a.X₁.set a.X₂.set a.X₃.set : ℤ) ∧
        Kept μ σ'.mem a.fr := by
  have hdepth := hok.depth
  simp only [modulusNeed] at hdepth
  have hokS : (searchNeed a.n a.V a.m).Ok lim a.fr (d + 1) :=
    hok.mono le_rfl le_rfl (by simp only [searchNeed, modulusNeed]; omega)
  obtain ⟨p₁, hfirst⟩ : ∃ p₁, p₁ = firstP (Nat.primesLE a.m) Λ a.X₁.set a.X₂.set a.X₃.set :=
    ⟨_, rfl⟩
  obtain ⟨p₂, hsecond⟩ :
      ∃ p₂, p₂ = secondP (Nat.primesLE a.m) Λ a.X₁.set a.X₂.set a.X₃.set p₁ := ⟨_, rfl⟩
  obtain ⟨hp₁_pos, hp₁_le⟩ : 1 ≤ p₁ ∧ p₁ ≤ a.m := by
    rw [hfirst, firstP]
    exact pick_bounds hm (Finset.filter_subset _ _)
  obtain ⟨-, hp₂_le⟩ : 1 ≤ p₂ ∧ p₂ ≤ a.m := by
    rw [hsecond, secondP]
    exact pick_bounds hm (Finset.filter_subset _ _)
  -- The words that are formed: 3, 3 Λ, 3 Λ lᵢ, 3 Λ lᵢ², 3 Λ cᵢ and p₁ p₂.
  have hthree := three_lam_mul_le (Λ := 1) hok.word (by omega) (x := 1)
    (Nat.one_le_pow _ _ (by omega))
  have hlam := three_lam_mul_le hok.word hΛ (x := 1) (Nat.one_le_pow _ _ (by omega))
  have hlen₁ := three_lam_sq_le hok.word hΛ hN.set₁.le
  have hlen₂ := three_lam_sq_le hok.word hΛ hN.set₂.le
  have hlen₃ := three_lam_sq_le hok.word hΛ hN.set₃.le
  have hcoll₁ := three_lam_coll_le (M := p₁) hok.word hΛ hN.set₁.set hN.set₁.le
  have hcoll₂ := three_lam_coll_le (M := p₁) hok.word hΛ hN.set₂.set hN.set₂.le
  have hcoll₃ := three_lam_coll_le (M := p₁) hok.word hΛ hN.set₃.set hN.set₃.le
  have hprod : 0 ≤ (p₁ : ℤ) * p₂ ∧ (p₁ : ℤ) * p₂ ≤ lim.word := ⟨by positivity, by
    exact_mod_cast le_word_of_le (y := p₁ * p₂) hok.word
      ((Nat.mul_le_mul hp₁_le hp₂_le).trans (by omega))⟩
  simp only [tModulus]
  -- p₁ := search(1, s₁, l₁, s₂, l₂, s₃, l₃, 3 Λ l₁², 3 Λ l₂², 3 Λ l₃², np, pr, cnt, fr)
  light_call (search_meets_firstP (Λ := Λ) hSearch hN hm hokS) with _ μ₁ ⟨rfl, kept₁⟩
  rw [← hfirst]
  -- the numbers cᵢ of colliding pairs modulo p₁
  light_piece (modulusColls_ends hColl (hN.kept kept₁) hok hp₁_pos
    (hp₁_le.trans (Nat.le_mul_self a.m))) with _ ⟨μ₂, kept₂, rfl⟩
  -- p₂ := search(p₁, s₁, l₁, s₂, l₂, s₃, l₃, 3 Λ c₁, 3 Λ c₂, 3 Λ c₃, np, pr, cnt, fr)
  light_call (search_meets_secondP (Λ := Λ) hSearch ((hN.kept kept₁).kept kept₂)
    hp₁_pos hp₁_le hokS) with _ μ₃ ⟨rfl, kept₃⟩
  rw [← hsecond]
  -- return p₁ * p₂
  light_set ((p₁ : ℤ) * p₂)
  refine ⟨?_, kept₁.trans (kept₂.trans kept₃)⟩
  simp [modulus, ← hfirst, ← hsecond]

/-- **modulus** meets its specification. -/
theorem modulus_spec {p : ℕ} (hP : P[p]? = some (modulusBody pSearch pColl))
    (hSearch : SearchSpec lim P pSearch) (hColl : CollSpec lim P pColl) : ModulusSpec lim P p := by
  intro a Λ μ hN hΛ d hok
  refine .of_body hP ?_
  have hone : ((1 : ℕ) : ℤ) ≤ lim.word := le_word_of_le hok.word (by omega)
  have hcard := hN.envOk.primes.1
  -- if np = 0
  refine Ends.iteLast (fun hnone => ?_) (fun hsome => ?_) (hT := by simp [tModulus])
  · -- return 1
    have hempty : Nat.primesLE a.m = ∅ := Finset.card_eq_zero.1 (by
      have hnp : a.np = 0 := by simpa using hnone
      omega)
    exact Ends.setTo 1 ⟨by simp [modulus, firstP, secondP, pick, hempty], .refl⟩
      (hT := by simp [tModulus])
  · have hm : 1 ≤ a.m := by
      have hpos : 0 < #(Nat.primesLE a.m) := by
        have hnp : ¬ a.np = 0 := by simpa using hsome
        omega
      obtain ⟨q, hq⟩ := Finset.card_pos.1 hpos
      exact (Nat.prime_of_mem_primesLE hq).one_le.trans (Nat.le_of_mem_primesLE hq)
    exact (modulusMain_ends hSearch hColl hN hΛ hok hm).mono (by simp [tModulus]) fun _ h => h

/-- The modulus, in a program that holds modulus and search, from the specification of coll. -/
theorem modulusSpec_of {p : ℕ} (hP : P[p]? = some (modulusBody pSearch pColl))
    (hPs : P[pSearch]? = some (searchBody pColl)) (hColl : CollSpec lim P pColl) :
    ModulusSpec lim P p :=
  modulus_spec hP (search_spec hPs hColl) hColl

end modulus

end Light.Sec3.ChanHe

end
end

section

/-!
# The parameters of the reduction from 3SUM to Convolution-3SUM

Theorem 21(a), after [CH20, Theorem 5.1].  params(n, V, out) computes the
three parameters of the reduction for n numbers of absolute value at most V: the number Λ =
⌊log₂(2V)⌋ + 1 of binary digits (`ChanHe.Lam`), the bound m on the primes (`ChanHe.mPar`), and the
number of levels of the recursion tree (`ChanHe.fuel`).  The program follows the definitions of the
three numbers line by line, so the proof (`params_spec`) only has to check that each intermediate
value fits in a word: each is at most a small multiple of V, of m or of n + 2 (first section).
-/

@[expose] public section

namespace Light.Sec3.ChanHe

open ThreeSumApsp ThreeSumApsp.ChanHe Finset

variable {lim : Limits} {P : Program}

/-! ## The sizes of the intermediate values -/

private theorem five_mul_Lam_le_wPar (n V : ℕ) : 5 * Lam V ≤ wPar n V :=
  Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

private theorem wPar_succ_le_mPar (n V : ℕ) : wPar n V + 1 ≤ mPar n V :=
  Nat.le_mul_of_pos_right _ (by omega)

private theorem log_wPar_le_mPar (n V : ℕ) : 2 * Nat.log 2 (wPar n V + 1) + 4 ≤ mPar n V :=
  Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

private theorem height_le (n : ℕ) : height n ≤ Nat.log 2 n + 2 :=
  Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le

/-! ## The program -/

namespace Params

/-- The locals of params.  The arguments: the number n of integers, the bound V on their absolute
values, and the address of the three cells for the results.  Then, in the order in which they are
computed: ⌊log₂(2V)⌋; Λ; ⌊√n⌋; w + 1 with w = 5Λ(⌊√n⌋ + 1); ⌊log₂(w + 1)⌋; m; ⌊log₂ n⌋;
⌈log₂(⌊log₂ n⌋ + 2)⌉; the number of levels. -/
abbrev Len : ℕ := 0
@[inherit_doc Len] abbrev Bound : ℕ := 1
@[inherit_doc Len] abbrev Out : ℕ := 2
@[inherit_doc Len] abbrev LogBound : ℕ := 3
@[inherit_doc Len] abbrev Digits : ℕ := 4
@[inherit_doc Len] abbrev Root : ℕ := 5
@[inherit_doc Len] abbrev Want : ℕ := 6
@[inherit_doc Len] abbrev LogWant : ℕ := 7
@[inherit_doc Len] abbrev PrimeBound : ℕ := 8
@[inherit_doc Len] abbrev LogLen : ℕ := 9
@[inherit_doc Len] abbrev Height : ℕ := 10
@[inherit_doc Len] abbrev Levels : ℕ := 11

end Params

open Params in
/-- params(n, V, out), over the procedures pLog2, pClog2 (logarithms, rounded down and up) and pSqrt
(the integer square root): writes Λ, m and the number of levels to the three cells from out. -/
def paramsBody (pLog2 pClog2 pSqrt : ℕ) : Stmt :=
  .call pLog2 [v Bound +' v Bound] LogBound ;;
  .set Digits (v LogBound +' k 1) ;;
  .call pSqrt [v Len] Root ;;
  .set Want (k 5 *' v Digits *' (v Root +' k 1) +' k 1) ;;
  .call pLog2 [v Want] LogWant ;;
  .set PrimeBound (v Want *' (k 2 *' v LogWant +' k 4)) ;;
  .call pLog2 [v Len] LogLen ;;
  .call pClog2 [v LogLen +' k 2] Height ;;
  .set Levels (k 3 *' v Height -' k 2) ;;
  .store (v Out) (v Digits) ;;
  .store (v Out +' k 1) (v PrimeBound) ;;
  .store (v Out +' k 2) (v Levels)

/-- **params** meets its specification. -/
theorem params_spec {p pLog2 pClog2 pSqrt : ℕ} (hP : P[p]? = some (paramsBody pLog2 pClog2 pSqrt))
    (hL : Log2Spec lim P pLog2) (hC : Clog2Spec lim P pClog2) (hS : P[pSqrt]? = some sqrtBody) :
    ParamsSpec lim P p := by
  intro d n V out μ hout hw hword hdep
  refine Meets.of_body hP ?_
  -- the definitions of the three parameters, in the integers
  have eΛ : (Lam V : ℤ) = Nat.log 2 (2 * V) + 1 := by simp [Lam]
  have ew : 5 * (Lam V : ℤ) * ((Nat.sqrt n : ℤ) + 1) = wPar n V := by simp [wPar]
  have em : ((wPar n V : ℤ) + 1) * (2 * (Nat.log 2 (wPar n V + 1) : ℤ) + 4) = mPar n V := by
    simp [mPar]
  have eh : height n = Nat.clog 2 (Nat.log 2 n + 2) := rfl
  have ef : 3 * (height n : ℤ) - 2 = fuel n := by have := height_pos n; simp only [fuel]; omega
  -- each intermediate value is at most a small multiple of `V`, of `m` or of `n + 2`
  have := five_mul_Lam_le_wPar n V
  have := wPar_succ_le_mPar n V
  have := log_wPar_le_mPar n V
  have := height_le n
  have := Nat.sqrt_le_self n
  have := Nat.log_le_self 2 n
  have : mPar n V + 1 ≤ (mPar n V + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hword' : ((8 * (mPar n V + 1) + 8 * V + 4 * n + 64 : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by omega)) hword
  push_cast at hword'
  unfold tParams paramsBody
  -- LogBound := log2(Bound + Bound)
  light_call (hL (d + 1) (2 * V) μ (by push_cast; omega)) with _ μ ⟨rfl, rfl⟩
  -- Digits := LogBound + 1
  light_set (Lam V)
  -- Root := sqrt(Len)
  light_call (sqrt_meets (K := n) hS μ (by push_cast; omega)) with _ μ ⟨rfl, rfl⟩
  -- Want := 5 * Digits * (Root + 1) + 1
  light_set (wPar n V + 1 : ℕ) using ew
  -- LogWant := log2(Want)
  light_call (hL (d + 1) (wPar n V + 1) μ (by push_cast; omega)) with _ μ ⟨rfl, rfl⟩
  -- PrimeBound := Want * (2 * LogWant + 4)
  light_set (mPar n V) using em
  -- LogLen := log2(Len)
  light_call (hL (d + 1) n μ (by omega)) with _ μ ⟨rfl, rfl⟩
  -- Height := clog2(LogLen + 2)
  light_call (hC (d + 1) (Nat.log 2 n + 2) μ (by push_cast; omega)) with _ μ ⟨rfl, rfl⟩
  -- Levels := 3 * Height - 2
  light_set (fuel n)
  -- mem[Out] := Digits ; mem[Out + 1] := PrimeBound ; mem[Out + 2] := Levels
  light_store out (Lam V)
  light_store (out + 1) (mPar n V)
  light_store (out + 2) (fuel n)
  refine ⟨?_, ?_⟩
  · simp [seg_cons]
  · intro c hc
    simp [show c ≠ out by omega, show c ≠ out + 1 by omega, show c ≠ out + 2 by omega]

end Light.Sec3.ChanHe

end
end

section

/-!
# 3SUM from Convolution-3SUM: filling the arrays of the host

Theorem 21(a), after [CH20, Theorem 5.1].  prep(n, V, Λ, m, x, b) fills
those arrays of the memory map `Map` with base b that do not depend on a splitting; the cells for
the three sets and for the doubles are left as they are.  It has five parts.

* prepAddr computes the addresses of the arrays (`prepAddr_runs`).
* prepTables writes the primes up to m and zeros into the count table (`prepTables_ends`).
* prepSorted writes a sorted copy of the input (`prepSorted_ends`).
* prepValues writes the distinct values, how often each occurs, and the binary digits of the labels
  of the values (`prepValues_ends`).
* prepTail writes the block of parameters of the recursive procedure and the cell that holds 0, and
  returns the number of distinct values (`prepTail_ends`).

The sieve and sorting use cells behind the arrays as scratch space.  The arrays are filled in the
order of their addresses, and a part changes no cell below the first array that it fills, except
that prepTail writes the block of parameters at the base.  So what an earlier part has written is
still there at the end (`PrepValues.frontMem`), and the arrays lie as the loop over the splittings
wants them (`FrontMem.of_map`).  `prepBody_ends` puts the five parts together, and `prep_spec` is
the specification.
-/

@[expose] public section

namespace Light.Sec3.ChanHe

open ThreeSumApsp ThreeSumApsp.ChanHe ThreeSumApsp.Spec Finset

variable {lim : Limits} {P : Program} {d : ℕ}

/-! ## The program -/

namespace Prep

/-- The locals of prep.  The arguments: n, V, Λ, m, x and the base b.  Then the address of the
primes, the number m², the addresses of the count table, the sorted copy, the values, their
multiplicities, the table of digits, the three sets, the doubles and the cell that holds 0, and the
free pointer behind the arrays.  Then the number of primes, a local for results that are not read,
and the number of distinct values. -/
abbrev Len : ℕ := 0
@[inherit_doc Len] abbrev Bound : ℕ := 1
@[inherit_doc Len] abbrev Digits : ℕ := 2
@[inherit_doc Len] abbrev PrimeBound : ℕ := 3
@[inherit_doc Len] abbrev Src : ℕ := 4
@[inherit_doc Len] abbrev Base : ℕ := 5
@[inherit_doc Len] abbrev Primes : ℕ := 6
@[inherit_doc Len] abbrev Square : ℕ := 7
@[inherit_doc Len] abbrev Count : ℕ := 8
@[inherit_doc Len] abbrev Sorted : ℕ := 9
@[inherit_doc Len] abbrev Val : ℕ := 10
@[inherit_doc Len] abbrev Mul : ℕ := 11
@[inherit_doc Len] abbrev Table : ℕ := 12
@[inherit_doc Len] abbrev Sets : ℕ := 13
@[inherit_doc Len] abbrev Doubles : ℕ := 14
@[inherit_doc Len] abbrev Zero : ℕ := 15
@[inherit_doc Len] abbrev Top : ℕ := 16
@[inherit_doc Len] abbrev NumPrimes : ℕ := 17
@[inherit_doc Len] abbrev Unread : ℕ := 18
@[inherit_doc Len] abbrev NumValues : ℕ := 19

end Prep

open Prep in
/-- The addresses of the arrays. -/
def prepAddr : Stmt :=
  .set Primes (v Base +' k 6) ;;
  .set Square (v PrimeBound *' v PrimeBound) ;;
  .set Count (v Primes +' v PrimeBound) ;;
  .set Sorted (v Count +' v Square) ;;
  .set Val (v Sorted +' v Len) ;;
  .set Mul (v Val +' v Len) ;;
  .set Table (v Mul +' v Len) ;;
  .set Sets (v Table +' v Len *' v Digits) ;;
  .set Doubles (v Sets +' k 3 *' v Len) ;;
  .set Zero (v Doubles +' v Len) ;;
  .set Top (v Zero +' k 1)

open Prep in
/-- The primes, and zeros in the count table. -/
def prepTables (pPrimes pFill : ℕ) : Stmt :=
  .call pPrimes [v PrimeBound, v Primes, v Top] NumPrimes ;;
  .call pFill [v Count, v Square, k 0] Unread

open Prep in
/-- The sorted copy of the input. -/
def prepSorted (pCopy pSort : ℕ) : Stmt :=
  .call pCopy [v Src, v Sorted, v Len] Unread ;;
  .call pSort [v Len, v Sorted, v Top] Unread

open Prep in
/-- The distinct values with their multiplicities, and the binary digits of their labels. -/
def prepValues (pDistinct pBits : ℕ) : Stmt :=
  .call pDistinct [v Len, v Sorted, v Val, v Mul] NumValues ;;
  .call pBits [v NumValues, v Val, v Bound, v Digits, v Table, v Top] Unread

open Prep in
/-- The block of parameters, the cell that holds 0, and the result. -/
def prepTail : Stmt :=
  .store (v Base) (v Bound) ;;
  .store (v Base +' k 1) (v PrimeBound) ;;
  .store (v Base +' k 2) (v Digits) ;;
  .store (v Base +' k 3) (v NumPrimes) ;;
  .store (v Base +' k 4) (v Primes) ;;
  .store (v Base +' k 5) (v Count) ;;
  .store (v Zero) (k 0) ;;
  .set Len (v NumValues)

/-- prep(n, V, Λ, m, x, b), over the procedures pPrimes, pFill, pCopy, pSort, pDistinct, pBits. -/
def prepBody (pPrimes pFill pCopy pSort pDistinct pBits : ℕ) : Stmt :=
  prepAddr ;;
  prepTables pPrimes pFill ;;
  prepSorted pCopy pSort ;;
  prepValues pDistinct pBits ;;
  prepTail

/-- The arguments of prep and the addresses that prepAddr computes, as the list of the locals. -/
abbrev prepFrame (a : Map) (V x : ℕ) : List ℤ :=
  [a.n, V, a.Λ, a.m, x, a.b, a.pr, ((a.m * a.m : ℕ) : ℤ), a.cnt, a.srt, a.val, a.mul, a.bt, a.A,
    a.tw, a.one, a.top]

/-! ## The five parts -/

/-- prepAddr computes the addresses. -/
theorem prepAddr_runs (a : Map) (V x : ℕ) (μ : ℕ → ℤ) (htop : (a.top : ℤ) ≤ lim.word)
    (hword : (6 : ℤ) ≤ lim.word) :
    prepAddr.Runs lim ⟨frame [a.n, V, a.Λ, a.m, x, a.b], μ⟩ (· = ⟨frame (prepFrame a V x), μ⟩) := by
  have hmap := a.layout
  have : (0 : ℤ) ≤ (a.m : ℤ) * a.m := by positivity
  have : (0 : ℤ) ≤ (a.n : ℤ) * a.Λ := by positivity
  exact ⟨by light_side [prepAddr],
    by simp [prepAddr, update_frame_setLocal, prepFrame, Map.top, Map.one, Map.tw, Map.A, Map.bt,
      Map.mul, Map.val, Map.srt, Map.cnt, Map.pr]⟩

/-- What prep may use covers what the sieve needs. -/
private theorem ok_primes {n V Λ m fr : ℕ} (h : (prepNeed n V Λ m).Ok lim fr d) :
    (primesNeed m).Ok lim fr (d + 1) := by
  have : m + 1 ≤ (m + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  refine h.mono ?_ ?_ ?_ <;> simp only [primesNeed, prepNeed] <;> omega

/-- What prep may use covers what sorting needs. -/
private theorem ok_sort {n V Λ m fr : ℕ} (h : (prepNeed n V Λ m).Ok lim fr d) :
    (sortNeed n V).Ok lim fr (d + 1) := by
  refine h.mono ?_ ?_ ?_ <;> simp only [sortNeed, prepNeed] <;> omega

/-- prepTables writes the primes and the zeros, and changes no other cell below the free pointer
behind the arrays. -/
theorem prepTables_ends {pPrimes pFill : ℕ} (hPr : PrimesSpec lim P pPrimes)
    (hFi : P[pFill]? = some fillBody) (a : Map) {V x : ℕ} {μ : ℕ → ℤ}
    (hok : (prepNeed a.n V a.Λ a.m).Ok lim a.top d) :
    Ends lim P d (prepTables pPrimes pFill) ⟨frame (prepFrame a V x), μ⟩
      (10 + tPrimes a.m + (13 * (a.m * a.m) + 6)) fun σ' => ∃ (μ' : ℕ → ℤ) (r : ℤ),
        σ' = ⟨frame (prepFrame a V x ++ [(#(Nat.primesLE a.m) : ℤ), r]), μ'⟩ ∧
        PrimesAt μ' a.pr #(Nat.primesLE a.m) a.m ∧ ZeroAt μ' a.cnt (a.m * a.m) ∧
        SameOn (fun c => c < a.top ∧ Outside a.pr (a.m + a.m * a.m) c) μ μ' := by
  have hmap := a.layout
  have hw := hok.space
  have hcells := hok.cells
  have hword := hok.word
  have hdepth := hok.depth
  simp only [prepNeed] at hcells hword hdepth
  push_cast at hword
  have hnp := Nat.card_primesLE_le a.m
  unfold prepTables
  -- NumPrimes := primes(PrimeBound, Primes, Top)
  light_call (hPr (d + 1) a.top a.m a.pr μ (by omega) (ok_primes hok))
    with _ μ₁ ⟨rfl, hprimes, hkept₁⟩
  -- Unread := fill(Count, Square, 0)
  refine Ends.callTo
    (fill_meets (μ := μ₁) (dst := a.cnt) (n := a.m * a.m) (x := 0) hFi hw (by omega)) ?_
  rintro r μ₂ ⟨hzero, hkept₂⟩
  refine ⟨μ₂, r, rfl,
    ⟨rfl, hprimes.of_sameOutside hkept₂ (.inl (by rw [List.length_map, length_sort]; omega))⟩,
    fun i hi => ?_, hkept₁.then hkept₂ fun c hc => ⟨⟨hc.1, by omega⟩, by omega⟩⟩
  rw [hzero i (by simpa using hi)]
  simp

/-- prepSorted writes a sorted copy of the input, and changes no cell below it. -/
theorem prepSorted_ends {pCopy pSort : ℕ} (hCo : P[pCopy]? = some copyBody)
    (hSo : SortSpec lim P pSort) {a : Map} {V x : ℕ} {X : List ℤ} (C : Prep.Ctx lim d a V x X)
    {μ : ℕ → ℤ} (hseg : Seg μ x X) (np r : ℤ) :
    Ends lim P d (prepSorted pCopy pSort) ⟨frame (prepFrame a V x ++ [np, r]), μ⟩
      (10 + (16 * a.n + 6) + tSort a.n) fun σ' => ∃ (μ' : ℕ → ℤ) (r' : ℤ) (Ls : List ℤ),
        σ' = ⟨frame (prepFrame a V x ++ [np, r']), μ'⟩ ∧ Seg μ' a.srt Ls ∧ Ls.Perm X ∧
        Ls.Pairwise (· ≤ ·) ∧ SameOn (· < a.srt) μ μ' := by
  have hmap := a.layout
  have hlen := C.len
  have hbelow := C.below
  have hw := C.ok.space
  have hcells := C.ok.cells
  have hdepth := C.ok.depth
  simp only [prepNeed] at hcells hdepth
  have htime : tSort X.length = tSort a.n := by rw [hlen]
  unfold prepSorted
  -- Unread := copy(Src, Sorted, Len)
  have hroom : a.srt + X.length ≤ lim.space := by omega
  light_call (copy_meets (μ := μ) (src := x) (dst := a.srt) (n := X.length) hCo hw
    (by omega) hroom (.inl (by omega))) with _ μ₁ ⟨hcells₁, hkept₁⟩
  have hcopy : Seg μ₁ a.srt X := fun i hi => (hcells₁ i hi).trans (hseg i hi)
  -- Unread := sort(Len, Sorted, Top)
  light_call (hSo (d + 1) a.top a.srt V X μ₁ hcopy C.bounded (by omega) (hlen ▸ ok_sort C.ok))
    with r' μ₂ ⟨⟨Ls, hLs, hperm, hsorted⟩, hkept₂⟩
  exact ⟨μ₂, r', Ls, rfl, hLs, hperm, hsorted,
    hkept₁.then hkept₂ fun c hc => ⟨by omega, by omega, by omega⟩⟩

/-- The labels for V have `Lam V` binary digits. -/
private theorem two_mul_lt_two_pow_Lam (V : ℕ) : 2 * V < 2 ^ Lam V :=
  Nat.lt_pow_succ_log_self (by norm_num) _

/-- `2 ^ Lam V` is at most twice as large as it has to be. -/
private theorem two_pow_Lam_le {V : ℕ} (hV : 1 ≤ V) : 2 ^ Lam V ≤ 4 * V + 4 := by
  have := Nat.pow_log_le_self 2 (x := 2 * V) (by omega)
  rw [Lam, pow_succ]
  omega

/-- The time of bits grows with the number of elements. -/
private theorem tBits_mono {len len' : ℕ} (h : len ≤ len') (Λ : ℕ) : tBits len Λ ≤ tBits len' Λ :=
  Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _) _

/-- What distinct assumes holds when the three regions stand one after the other. -/
private theorem Distinct.Ctx.of_consecutive {μ : ℕ → ℤ} {s val mul : ℕ} {L : List ℤ}
    (hsorted : L.Pairwise (· ≤ ·)) (hseg : Seg μ s L) (hval : s + L.length ≤ val)
    (hmul : val + L.length ≤ mul) (hspace : mul + L.length ≤ lim.space)
    (hw : (lim.space : ℤ) ≤ lim.word) (hword : (2 * L.length + 8 : ℤ) ≤ lim.word) :
    Distinct.Ctx lim μ s val mul L where
  sorted := hsorted
  seg := hseg
  apartVal := .inl hval
  apartMul := .inl (by omega)
  apart := .inl hmul
  spaceSrc := by omega
  spaceVal := by omega
  spaceMul := hspace
  space_le := hw
  word := hword

/-- What prepValues leaves in the memory: the distinct values D of the input X, how often each
occurs, and the binary digits of their labels. -/
structure PrepValues (μ : ℕ → ℤ) (a : Map) (V : ℕ) (X D C : List ℤ) : Prop where
  /-- D lists the distinct values, and C how often each occurs. -/
  values : Values a.n X D C
  /-- The values have absolute value at most V. -/
  bounded : AbsLe D V
  /-- The values stand at val. -/
  segVal : Seg μ a.val D
  /-- Their multiplicities stand at mul. -/
  segMul : Seg μ a.mul C
  /-- The binary digits of their labels stand at bt. -/
  segTable : Seg μ a.bt (bitTable V a.Λ D)

/-- prepValues writes the distinct values, their multiplicities and the binary digits, and changes
no cell below them. -/
theorem prepValues_ends {pDistinct pBits : ℕ} (hDi : DistinctSpec lim P pDistinct)
    (hBi : BitsSpec lim P pBits) {a : Map} {V x : ℕ} {X Ls : List ℤ} (C : Prep.Ctx lim d a V x X)
    {μ : ℕ → ℤ} (hLs : Seg μ a.srt Ls) (hperm : Ls.Perm X) (hsorted : Ls.Pairwise (· ≤ ·))
    (np r : ℤ) :
    Ends lim P d (prepValues pDistinct pBits) ⟨frame (prepFrame a V x ++ [np, r]), μ⟩
      (14 + tDistinct a.n + tBits a.n a.Λ) fun σ' => ∃ (μ' : ℕ → ℤ) (r' : ℤ) (D M : List ℤ),
        σ' = ⟨frame (prepFrame a V x ++ [np, r', D.length]), μ'⟩ ∧ PrepValues μ' a V X D M ∧
        SameOn (· < a.val) μ μ' := by
  have hmap := a.layout
  have hlen : Ls.length = a.n := hperm.length_eq.trans C.len
  have hLsV : AbsLe Ls V := fun e he => C.bounded e (hperm.mem_iff.1 he)
  have hw := C.ok.space
  have hcells := C.ok.cells
  have hword := C.ok.word
  have hdepth := C.ok.depth
  simp only [prepNeed] at hcells hword hdepth
  push_cast at hword
  have : (0 : ℤ) ≤ ((a.m : ℤ) + 1) ^ 2 := by positivity
  have htime : tDistinct Ls.length = tDistinct a.n := by rw [hlen]
  unfold prepValues
  -- NumValues := distinct(Len, Sorted, Val, Mul)
  have hctx : Distinct.Ctx lim μ a.srt a.val a.mul Ls :=
    .of_consecutive hsorted hLs (by omega) (by omega) (show a.mul + Ls.length ≤ _ by omega) hw
      (by omega)
  light_call (hDi (d + 1) a.srt a.val a.mul Ls μ hctx)
    with _ μ₁ ⟨⟨D, rfl, hDn, hDv, hsegD, hsegM⟩, hkept₁⟩
  have hvalues := Values.of_perm C.len hperm hDn hDv
  have hDle := hvalues.length_le
  have hrows := Nat.mul_le_mul_right a.Λ hDle
  have hDV : AbsLe D V := fun e he =>
    hLsV e (List.mem_toFinset.1 (hDv ▸ List.mem_toFinset.2 he))
  have htime' := tBits_mono hDle a.Λ
  -- Unread := bits(NumValues, Val, Bound, Digits, Table, Top)
  have hapart : Apart a.val D.length a.bt (D.length * a.Λ) := .inl (by omega)
  have hctx' : Bits.Ctx lim μ₁ a.val V a.Λ a.bt D :=
    ⟨hDV, C.digits ▸ two_mul_lt_two_pow_Lam V, C.digits ▸ two_pow_Lam_le C.bound_pos, hsegD,
      hapart, by omega, by omega, hw, by omega⟩
  light_call (hBi (d + 1) a.top a.val a.bt V a.Λ D μ₁ hctx') with r' μ₂ ⟨hsegB, hkept₂⟩
  exact ⟨μ₂, r', D, _, rfl, ⟨hvalues, hDV, hsegD.of_sameOutside hkept₂ (.inl (by omega)),
    hsegM.of_sameOutside hkept₂ (.inl (by simp; omega)), hsegB⟩,
    hkept₁.then hkept₂ fun c hc => ⟨⟨by omega, by omega⟩, by omega⟩⟩

/-- prepTail writes the block of parameters and the cell that holds 0, and returns the number of
distinct values. -/
theorem prepTail_ends (a : Map) {V x np nd : ℕ} {μ : ℕ → ℤ} (r : ℤ) (htop : a.top ≤ lim.space)
    (hw : (lim.space : ℤ) ≤ lim.word) (hword : (5 : ℤ) ≤ lim.word) :
    Ends lim P d prepTail ⟨frame (prepFrame a V x ++ [(np : ℤ), r, nd]), μ⟩ 33 fun σ' =>
      σ'.loc 0 = nd ∧ CtxAt σ'.mem a.cx V a.m a.Λ np a.pr a.cnt ∧ σ'.mem a.one = 0 ∧
      SameOn (fun c => Outside a.b 6 c ∧ c ≠ a.one) μ σ'.mem := by
  have hmap := a.layout
  unfold prepTail
  -- mem[Base], …, mem[Base + 5] := Bound, PrimeBound, Digits, NumPrimes, Primes, Count
  light_store a.b V
  light_store (a.b + 1) a.m
  light_store (a.b + 2) a.Λ
  light_store (a.b + 3) np
  light_store (a.b + 4) a.pr
  light_store (a.b + 5) a.cnt
  -- mem[Zero] := 0 ; Len := NumValues
  light_store a.one 0
  light_set nd
  refine ⟨rfl, ?_, by simp, ?_⟩
  · have hbase : a.b ≠ a.one := by omega
    have hone : ∀ i < 6, a.b + i ≠ a.one := fun i hi => by omega
    simp [CtxAt, seg_cons, Map.cx, Nat.add_assoc, hbase, hone]
  · rintro c ⟨hoff, hone⟩
    simp only [Function.update_apply]
    split_ifs <;> first | rfl | omega

/-! ## The whole routine -/

/-- The arrays of the map lie as the loop over the splittings wants them. -/
theorem FrontMem.of_map (a : Map) {μ : ℕ → ℤ} {V : ℕ} {D : List ℤ} (hle : D.length ≤ a.n)
    (hnodup : D.Nodup) (hbdd : AbsLe D V) (hval : Seg μ a.val D)
    (htable : Seg μ a.bt (bitTable V a.Λ D))
    (hctx : CtxAt μ a.cx V a.m a.Λ #(Nat.primesLE a.m) a.pr a.cnt)
    (hprimes : PrimesAt μ a.pr #(Nat.primesLE a.m) a.m) (hzero : ZeroAt μ a.cnt (a.m * a.m)) :
    FrontMem μ (a.front V D) := by
  have hmap := a.layout
  have hnp := Nat.card_primesLE_le a.m
  have hrows := Nat.mul_le_mul_right a.Λ hle
  exact {
    lenD := rfl
    nd_le := hle
    nodup := hnodup
    bdd := fun e he => hbdd e (List.mem_toFinset.1 he)
    segVal := hval
    segBt := htable
    ctx := hctx
    primes := hprimes
    zero := hzero
    belowVal := by dsimp only [Map.front]; omega
    belowBt := by dsimp only [Map.front]; omega
    belowCx := by dsimp only [Map.front]; omega
    belowPr := by dsimp only [Map.front]; omega
    belowCnt := by dsimp only [Map.front]; omega
    belowA := by dsimp only [Map.front]; omega
    apartVal := .inr (by dsimp only [Map.front]; omega)
    apartBt := .inr (by dsimp only [Map.front]; omega)
    apartCx := .inr (by dsimp only [Map.front]; omega)
    apartPr := .inr (by dsimp only [Map.front]; omega)
    apartCnt := .inr (by dsimp only [Map.front]; omega)
    cntVal := .inr (by dsimp only [Map.front]; omega)
    cntCx := .inl (by dsimp only [Map.front]; omega)
    cntPr := .inl (by dsimp only [Map.front]; omega) }

/-- What the earlier parts have written is still there after prepTail. -/
theorem PrepValues.frontMem {a : Map} {V : ℕ} {X D M : List ℤ} {μ₁ μ₃ μ₄ : ℕ → ℤ}
    (h : PrepValues μ₃ a V X D M) (hprimes : PrimesAt μ₁ a.pr #(Nat.primesLE a.m) a.m)
    (hzero : ZeroAt μ₁ a.cnt (a.m * a.m)) (hlate : SameOn (· < a.srt) μ₁ μ₃)
    (hctx : CtxAt μ₄ a.cx V a.m a.Λ #(Nat.primesLE a.m) a.pr a.cnt)
    (htail : SameOn (fun c => Outside a.b 6 c ∧ c ≠ a.one) μ₃ μ₄) :
    Seg μ₄ a.mul M ∧ FrontMem μ₄ (a.front V D) := by
  have hmap := a.layout
  have hle := h.values.length_le
  have hrows := Nat.mul_le_mul_right a.Λ hle
  have hlenM : M.length = D.length := by rw [h.values.counts, List.length_map]
  have hlenT := length_bitTable V a.Λ D
  have hnp := Nat.card_primesLE_le a.m
  have htables : SameOn (fun c => a.pr ≤ c ∧ c < a.srt) μ₁ μ₄ :=
    hlate.then htail fun c hc => ⟨hc.2, by omega, by omega⟩
  refine ⟨h.segMul.of_sameOn htail fun i hi => ⟨by omega, by omega⟩,
    .of_map a hle h.values.nodup h.bounded
      (h.segVal.of_sameOn htail fun i hi => ⟨by omega, by omega⟩)
      (h.segTable.of_sameOn htail fun i hi => ⟨by omega, by omega⟩) hctx
      ⟨rfl, hprimes.2.of_sameOn htables fun i hi => ?_⟩
      fun i hi => (htables _ ⟨by omega, by omega⟩).trans (hzero i hi)⟩
  rw [List.length_map, length_sort] at hi
  exact ⟨by omega, by omega⟩

/-- The five parts one after the other. -/
theorem prepBody_ends {pPrimes pFill pCopy pSort pDistinct pBits : ℕ}
    (hPr : PrimesSpec lim P pPrimes) (hFi : P[pFill]? = some fillBody)
    (hCo : P[pCopy]? = some copyBody) (hSo : SortSpec lim P pSort)
    (hDi : DistinctSpec lim P pDistinct) (hBi : BitsSpec lim P pBits) {a : Map} {V x : ℕ}
    {X : List ℤ} (C : Prep.Ctx lim d a V x X) {μ : ℕ → ℤ} (hseg : Seg μ x X) :
    Ends lim P d (prepBody pPrimes pFill pCopy pSort pDistinct pBits)
      ⟨frame [a.n, V, a.Λ, a.m, x, a.b], μ⟩ (tPrep a.n a.Λ a.m) fun σ' =>
      (∃ D M : List ℤ, σ'.loc 0 = (D.length : ℤ) ∧ Values a.n X D M ∧ Seg σ'.mem a.mul M ∧
        σ'.mem a.one = 0 ∧ FrontMem σ'.mem (a.front V D)) ∧ Kept μ σ'.mem a.b := by
  have hmap := a.layout
  have hw := C.ok.space
  have hcells := C.ok.cells
  have hword := C.ok.word
  light_facts C
  simp only [prepNeed] at hcells hword
  push_cast at hword
  have : (0 : ℤ) ≤ ((a.m : ℤ) + 1) ^ 2 := by positivity
  unfold tPrep prepBody
  -- prepAddr
  refine Ends.next _ (Ends.block ((prepAddr_runs a V x μ (by omega) (by omega)).mono ?_) le_rfl)
    (by simp [prepAddr])
  rintro _ rfl
  -- prepTables
  refine Ends.next _ ((prepTables_ends hPr hFi a C.ok).mono le_rfl ?_) (by simp [prepAddr]; omega)
  rintro _ ⟨μ₁, r₁, rfl, hprimes, hzero, hkept₁⟩
  -- prepSorted
  refine Ends.next _ ((prepSorted_ends hCo hSo C
    (hseg.of_sameOn hkept₁ fun i hi => ⟨by omega, by omega⟩) _ r₁).mono le_rfl ?_)
    (by simp [prepAddr]; omega)
  rintro _ ⟨μ₂, r₂, Ls, rfl, hLs, hperm, hsorted, hkept₂⟩
  -- prepValues
  refine Ends.next _ ((prepValues_ends hDi hBi C hLs hperm hsorted _ r₂).mono le_rfl ?_)
    (by simp [prepAddr]; omega)
  rintro _ ⟨μ₃, r₃, D, M, rfl, hvals, hkept₃⟩
  -- prepTail
  refine (prepTail_ends a r₃ (by omega) hw (by omega)).mono (by simp [prepAddr]; omega) ?_
  rintro ⟨_, μ₄⟩ ⟨hres, hctx, hone, hkept₄⟩
  have hlate : SameOn (· < a.srt) μ₁ μ₃ := hkept₂.then hkept₃ fun c hc => ⟨hc, by omega⟩
  obtain ⟨hmul, hfront⟩ := hvals.frontMem hprimes hzero hlate hctx hkept₄
  exact ⟨⟨D, M, hres, hvals.values, hmul, hone, hfront⟩,
    (hkept₁.then hlate fun c hc => ⟨⟨by omega, by omega⟩, by omega⟩).then hkept₄
      fun c hc => ⟨hc, by omega, by omega⟩⟩

/-- **prep** meets its specification. -/
theorem prep_spec {p pPrimes pFill pCopy pSort pDistinct pBits : ℕ}
    (hP : P[p]? = some (prepBody pPrimes pFill pCopy pSort pDistinct pBits))
    (hPr : PrimesSpec lim P pPrimes) (hFi : P[pFill]? = some fillBody)
    (hCo : P[pCopy]? = some copyBody) (hSo : SortSpec lim P pSort)
    (hDi : DistinctSpec lim P pDistinct) (hBi : BitsSpec lim P pBits) : PrepSpec lim P p :=
  fun _ _ _ _ _ _ C hseg => Meets.of_body hP (prepBody_ends hPr hFi hCo hSo hDi hBi C hseg)

end Light.Sec3.ChanHe

end
end

section

/-!
# 3SUM from Convolution-3SUM: the core of the host

Theorem 21(a), after [CH20, Theorem 5.1].  core(n, V, x, b), with V = 2U,
decides 3SUM for the n numbers of absolute value at most U at x.  It has six parts.

* coreSetup computes the parameters and fills the arrays of the memory map (`coreSetup_ends`).
* coreAddr computes the addresses of the arrays that the rest uses (`coreAddr_runs`).
* coreSplit runs through the splittings (`coreSplit_ends`).
* coreDoubles and coreZero form and decide the two three-set inputs for the solutions that repeat a
  value (`coreDoubles_ends`, `coreZero_ends`).
* coreAnswer adds up the three answers (`coreAnswer_runs`).

That the three answers decide 3SUM is `threeSum_iff_trees`.  The routines that the three middle
parts call write only to the cells for the three sets of a splitting, to the cells for the doubles,
and behind the arrays; so the arrays that they read are still there at each call (`Core.Arrays`,
`Core.Arrays.of_sameOn`), and each three-set input lies in the memory as the recursive procedure
wants it (`Core.Placed`, `Core.Arrays.nodesPre`).
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Sec3.ChanHe

open ThreeSumApsp.ChanHe ThreeSumApsp.Spec Finset

/-! ## The three answers, and the time -/

/-- 3SUM, through the three kinds of three-set inputs. -/
theorem threeSum_iff_trees {n U : ℕ} (hn : 1 ≤ n) (x : Fin n → ℤ) (hx : ∀ i, |x i| ≤ (U : ℤ)) :
    ThreeSum x ↔
      (∃ β < Lam (2 * U), ∃ β' < Lam (2 * U), ∃ v,
        SplitYes (mPar n (2 * U)) (Lam (2 * U)) (fuel n) (2 * U) (univ.image x) β β' v) ∨
      TreeYes (mPar n (2 * U)) (Lam (2 * U)) (fuel n) (2 * U) (twiceSet x) {0} (univ.image x) ∨
      TreeYes (mPar n (2 * U)) (Lam (2 * U)) (fuel n) (2 * U) (zeroSet x) {0} {0} := by
  rw [instances_correct n U hn x hx]
  unfold instances allNodes SplitYes TreeYes reduction
  simp only [List.mem_map, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro ⟨y, ⟨ν, (⟨β, hβ, β', hβ', v, -, hν⟩ | hν | hν), rfl⟩, hc⟩
    · exact Or.inl ⟨β, hβ, β', hβ', v, ν, hν, hc⟩
    · exact Or.inr (Or.inl ⟨ν, hν, hc⟩)
    · exact Or.inr (Or.inr ⟨ν, hν, hc⟩)
  · rintro (⟨β, hβ, β', hβ', v, ν, hν, hc⟩ | ⟨ν, hν, hc⟩ | ⟨ν, hν, hc⟩)
    · exact ⟨_, ⟨ν, Or.inl ⟨β, hβ, β', hβ', v, by cases v <;> simp, hν⟩, rfl⟩, hc⟩
    · exact ⟨_, ⟨ν, Or.inr (Or.inl hν), rfl⟩, hc⟩
    · exact ⟨_, ⟨ν, Or.inr (Or.inr hν), rfl⟩, hc⟩

/-- A sum of three answers is positive if and only if one of them is yes. -/
theorem ChCore.flag_sum_pos (a b c : Prop) : 0 < flag a + flag b + flag c ↔ a ∨ b ∨ c := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;>
    simp [flag_of, flag_of_not, ha, hb, hc]

/-- The steps of the routine are within the time of the host. -/
theorem ChCore.time_le (T : ℕ → ℕ → ℕ) (n V : ℕ) :
    tParams n V + tPrep n (Lam V) (mPar n V)
        + tGrid T n V (mPar n V) #(Nat.primesLE (mPar n V)) (fuel n) (Lam V) + tTwice n
        + tTree T n V (mPar n V) #(Nat.primesLE (mPar n V)) (fuel n) + tZeroThree n
        + tTree T n V (mPar n V) #(Nat.primesLE (mPar n V)) (fuel n) + 126 ≤ coreTime T n V := by
  set m := mPar n V
  set np := #(Nat.primesLE m)
  set Λ := Lam V
  set tt := tTree T n V m np (fuel n) with htt
  have htree : tt = callsB n * nodeOwn n V m np + callsB n * T (8 * m ^ 2) (60 * V + 40) := by
    rw [htt, tTree, tNodes_eq, callsB]
    ring
  have hgrid : tGrid T n V m np (fuel n) Λ
      = Λ ^ 2 * (6 * tPick n + 2 * tt + 320) + 80 * Λ + 40 := by
    simp only [tGrid, tRow, tRound, ← htt]
    ring
  have hcore : coreTime T n V = tParams n V + tPrep n Λ m
      + (Λ ^ 2 * (6 * tPick n + 2 * tt + 320) + 280 * Λ ^ 2 + 2 * tt + 6 * tPick n + 600)
      + tTwice n + tZeroThree n + 400 := by
    simp only [coreTime, coreOwn, coreCalls, inputsB, tSetup]
    rw [htree]
    ring
  have hsq : Λ ≤ Λ ^ 2 := Nat.le_self_pow two_ne_zero Λ
  rw [hgrid, hcore]
  omega

/-! ## The program -/

namespace Core

/-- The locals of core; each is assigned once.  The arguments: n, V, x and the free pointer b.  Then
a local for a result that is not read; the parameters Λ, m and f, which params has written to the
three cells from b; the base b + 3 of the arrays; the number of distinct values; the addresses of
the sorted copy, the values, their multiplicities, the table of digits, the three sets, the doubles
and the cell that holds 0, and the free pointer behind the arrays.  Then the answer for the
splittings, the number of doubles and the answer for them, and the length of the set for a triple
zero and the answer for it. -/
abbrev Len : ℕ := 0
@[inherit_doc Len] abbrev Bound : ℕ := 1
@[inherit_doc Len] abbrev Src : ℕ := 2
@[inherit_doc Len] abbrev Free : ℕ := 3
@[inherit_doc Len] abbrev Unread : ℕ := 4
@[inherit_doc Len] abbrev Digits : ℕ := 5
@[inherit_doc Len] abbrev PrimeBound : ℕ := 6
@[inherit_doc Len] abbrev Levels : ℕ := 7
@[inherit_doc Len] abbrev Base : ℕ := 8
@[inherit_doc Len] abbrev NumValues : ℕ := 9
@[inherit_doc Len] abbrev Sorted : ℕ := 10
@[inherit_doc Len] abbrev Val : ℕ := 11
@[inherit_doc Len] abbrev Mul : ℕ := 12
@[inherit_doc Len] abbrev Table : ℕ := 13
@[inherit_doc Len] abbrev Sets : ℕ := 14
@[inherit_doc Len] abbrev Doubles : ℕ := 15
@[inherit_doc Len] abbrev Zero : ℕ := 16
@[inherit_doc Len] abbrev Top : ℕ := 17
@[inherit_doc Len] abbrev AnsSplit : ℕ := 18
@[inherit_doc Len] abbrev NumDoubles : ℕ := 19
@[inherit_doc Len] abbrev AnsDoubles : ℕ := 20
@[inherit_doc Len] abbrev NumZero : ℕ := 21
@[inherit_doc Len] abbrev AnsZero : ℕ := 22

end Core

open Core in
/-- The parameters, and the arrays. -/
def coreSetup (pParams pPrep : ℕ) : Stmt :=
  .call pParams [v Len, v Bound, v Free] Unread ;;
  .set Digits (M (v Free)) ;;
  .set PrimeBound (M (v Free +' k 1)) ;;
  .set Levels (M (v Free +' k 2)) ;;
  .set Base (v Free +' k 3) ;;
  .call pPrep [v Len, v Bound, v Digits, v PrimeBound, v Src, v Base] NumValues

open Core in
/-- The addresses of the arrays from the sorted copy on. -/
def coreAddr : Stmt :=
  .set Sorted (v Base +' k 6 +' v PrimeBound +' v PrimeBound *' v PrimeBound) ;;
  .set Val (v Sorted +' v Len) ;;
  .set Mul (v Val +' v Len) ;;
  .set Table (v Mul +' v Len) ;;
  .set Sets (v Table +' v Len *' v Digits) ;;
  .set Doubles (v Sets +' k 3 *' v Len) ;;
  .set Zero (v Doubles +' v Len) ;;
  .set Top (v Zero +' k 1)

open Core in
/-- The loop over the splittings. -/
def coreSplit (pGrid : ℕ) : Stmt :=
  .call pGrid [v NumValues, v Val, v Table, v Digits, v Sets, v Len, v Levels, v Base, v Top]
    AnsSplit

open Core in
/-- The three-set input for the solutions a + a + c = 0 with a ≠ 0: the doubles of the repeated
values, {0}, and the values. -/
def coreDoubles (pTwice pNodes : ℕ) : Stmt :=
  .call pTwice [v NumValues, v Val, v Mul, v Doubles] NumDoubles ;;
  .call pNodes [v Levels, v Doubles, v NumDoubles, v Zero, k 1, v Val, v NumValues, v Base, v Top]
    AnsDoubles

open Core in
/-- The three-set input for the solution 0 + 0 + 0 = 0: {0} if 0 occurs three times and the empty
set if not, {0}, and {0}. -/
def coreZero (pZero pNodes : ℕ) : Stmt :=
  .call pZero [v NumValues, v Val, v Mul] NumZero ;;
  .call pNodes [v Levels, v Zero, v NumZero, v Zero, k 1, v Zero, k 1, v Base, v Top] AnsZero

open Core in
/-- The answer: 1 if one of the three answers is 1. -/
def coreAnswer : Stmt :=
  .ite (k 0 <' v AnsSplit +' v AnsDoubles +' v AnsZero) (.set Len (k 1)) (.set Len (k 0))

/-- core(n, V, x, b), over the procedures pParams, pPrep, pGrid, pTwice, pZero, pNodes. -/
def coreBody (pParams pPrep pGrid pTwice pZero pNodes : ℕ) : Stmt :=
  coreSetup pParams pPrep ;;
  coreAddr ;;
  coreSplit pGrid ;;
  coreDoubles pTwice pNodes ;;
  coreZero pZero pNodes ;;
  coreAnswer

variable {lim : Limits} {P : Program} {d : ℕ}

namespace Core

/-- The locals after coreSetup: a is the memory map, f the number of levels, nd the number of
distinct values. -/
abbrev setupFrame (a : Map) (V f nd : ℕ) (x b unread : ℤ) : List ℤ :=
  [a.n, V, x, b, unread, a.Λ, a.m, f, a.b, nd]

/-- The locals after coreAddr. -/
abbrev addrFrame (a : Map) (V f nd : ℕ) (x b unread : ℤ) : List ℤ :=
  setupFrame a V f nd x b unread ++ [(a.srt : ℤ), a.val, a.mul, a.bt, a.A, a.tw, a.one, a.top]

end Core

open Core

/-! ## The addresses -/

/-- `coreAddr` takes 42 steps. -/
theorem coreAddr_cost : coreAddr.blockCost = 42 := rfl

/-- coreAddr computes the addresses. -/
theorem coreAddr_runs (a : Map) (V f nd : ℕ) (x b unread : ℤ) (μ : ℕ → ℤ)
    (htop : (a.top : ℤ) ≤ lim.word) (hword : (6 : ℤ) ≤ lim.word) :
    coreAddr.Runs lim ⟨frame (setupFrame a V f nd x b unread), μ⟩
      (· = ⟨frame (addrFrame a V f nd x b unread), μ⟩) := by
  have hmap := a.layout
  have : (0 : ℤ) ≤ (a.m : ℤ) * a.m := by positivity
  have : (0 : ℤ) ≤ (a.n : ℤ) * a.Λ := by positivity
  exact ⟨by light_side [coreAddr],
    by simp [coreAddr, update_frame_setLocal, Map.top, Map.one, Map.tw, Map.A, Map.bt, Map.mul,
      Map.val, Map.srt, Map.cnt, Map.pr, add_assoc]⟩

/-! ## The arrays, and a three-set input in the memory -/

namespace Core

/-- The parameters are those of the reduction. -/
structure Par (a : Map) (V f : ℕ) : Prop where
  len_pos : 1 ≤ a.n
  bound_pos : 1 ≤ V
  primeBound : a.m = mPar a.n V
  digits : a.Λ = Lam V
  levels : f = fuel a.n

/-- There is a prime up to m. -/
theorem Par.primes_nonempty {a : Map} {V f : ℕ} (h : Par a V f) : (Nat.primesLE a.m).Nonempty := by
  have hcard := wPar_le_card_primesLE a.n V
  rw [← h.primeBound] at hcard
  have hpos : 1 ≤ wPar a.n V :=
    Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.succ_pos _)) (Nat.succ_pos _)
  exact Finset.card_pos.1 (by omega)

/-- The bound on the primes is positive. -/
theorem Par.primeBound_pos {a : Map} {V f : ℕ} (h : Par a V f) : 1 ≤ a.m :=
  (Finset.card_pos.2 h.primes_nonempty).trans_le (Nat.card_primesLE_le a.m)

/-- The cells that no routine called after coreAddr writes: those below the three sets of a
splitting, and the cell that holds 0. -/
abbrev Fixed (a : Map) (q : ℕ) : Prop := q < a.A ∨ q = a.one

/-- The arrays that the parts after coreAddr read: the distinct values D, how often they occur, the
block of parameters, the primes, the zeros of the count table, and the cell that holds 0. -/
structure Arrays (a : Map) (V : ℕ) (D C : List ℤ) (ν : ℕ → ℤ) : Prop where
  val : Seg ν a.val D
  mul : Seg ν a.mul C
  ctx : CtxAt ν a.cx V a.m a.Λ #(Nat.primesLE a.m) a.pr a.cnt
  primes : PrimesAt ν a.pr #(Nat.primesLE a.m) a.m
  zero : ZeroAt ν a.cnt (a.m * a.m)
  one : ν a.one = 0
  val_le : D.length ≤ a.n
  mul_le : C.length ≤ a.n

section

variable {a : Map} {V : ℕ} {D C : List ℤ} {μ ν : ℕ → ℤ}

/-- The arrays are still there if the fixed cells have not changed. -/
theorem Arrays.of_sameOn (h : Arrays a V D C μ) (hs : SameOn (Fixed a) μ ν) :
    Arrays a V D C ν := by
  have hmap := a.layout
  have hval := h.val_le
  have hmul := h.mul_le
  have hcard := Nat.card_primesLE_le a.m
  exact
    { val := h.val.of_sameOn hs fun i hi => Or.inl (by omega)
      mul := h.mul.of_sameOn hs fun i hi => Or.inl (by omega)
      ctx := Seg.of_sameOn h.ctx hs fun i hi => Or.inl (by simp at hi; omega)
      primes := ⟨rfl, h.primes.2.of_sameOn hs fun i hi => Or.inl (by
        rw [List.length_map, Finset.length_sort] at hi
        omega)⟩
      zero := fun q hq => (hs _ (Or.inl (by omega))).trans (h.zero q hq)
      one := (hs _ (Or.inr rfl)).trans h.one
      val_le := hval, mul_le := hmul }

/-- A set of at most n numbers of absolute value at most V, in the l cells from s, which lie among
the arrays from the values on. -/
structure Placed (a : Map) (V : ℕ) (ν : ℕ → ℤ) (s l : ℕ) (S : Finset ℤ) : Prop where
  set : SetAt ν s l S
  le : l ≤ a.n
  bdd : Bdd V S
  from_val : a.val ≤ s
  below : s + l ≤ a.top

/-- The set of the distinct values. -/
theorem Arrays.placed_val (h : Arrays a V D C ν) (hD : D.Nodup) (hb : Bdd V D.toFinset) :
    Placed a V ν a.val D.length D.toFinset := by
  have hmap := a.layout
  have hval := h.val_le
  exact ⟨⟨D, rfl, h.val, hD, rfl⟩, hval, hb, le_rfl, by omega⟩

/-- The set {0}. -/
theorem Arrays.placed_zero (h : Arrays a V D C ν) (hn : 1 ≤ a.n) : Placed a V ν a.one 1 {0} := by
  have hmap := a.layout
  exact ⟨⟨[0], rfl, by simpa [seg_cons] using h.one, by simp, by simp⟩, hn, bdd_zero V, by omega,
    by omega⟩

/-- Three sets among the arrays are a three-set input as the recursive procedure wants it. -/
theorem Arrays.nodesPre {r : ℕ → ℕ → Need} {f s₁ l₁ s₂ l₂ s₃ l₃ : ℕ} {S₁ S₂ S₃ : Finset ℤ}
    (h : Arrays a V D C ν) (hpar : Par a V f) (p₁ : Placed a V ν s₁ l₁ S₁)
    (p₂ : Placed a V ν s₂ l₂ S₂) (p₃ : Placed a V ν s₃ l₃ S₃)
    (hok : (nodesNeed r a.n V a.m f).Ok lim a.top d) :
    NodesPre lim r ν ⟨⟨a.top, a.n, V, a.m, #(Nat.primesLE a.m), a.pr, a.cnt⟩, ⟨s₁, l₁, S₁⟩,
      ⟨s₂, l₂, S₂⟩, ⟨s₃, l₃, S₃⟩⟩ a.Λ a.cx f d := by
  have hmap := a.layout
  have hcard := Nat.card_primesLE_le a.m
  light_facts p₁ p₂ p₃
  exact
    { mem :=
        { envOk := ⟨h.primes, h.zero, by dsimp only; omega, by dsimp only; omega,
            by dsimp only; omega⟩
          set₁ := ⟨p₁.set, p₁.le, p₁.bdd, p₁.below, by dsimp only; omega⟩
          set₂ := ⟨p₂.set, p₂.le, p₂.bdd, p₂.below, by dsimp only; omega⟩
          set₃ := ⟨p₃.set, p₃.le, p₃.bdd, p₃.below, by dsimp only; omega⟩ }
      ctx := h.ctx, belowCtx := by dsimp only; omega, apartCtx := by dsimp only; omega
      V_pos := hpar.bound_pos, m_pos := hpar.primeBound_pos, lam := hpar.digits
      primes := hpar.primes_nonempty, ok := hok }

/-- The recursive procedure, called for three sets among the arrays. -/
theorem Arrays.nodes_meets {T : ℕ → ℕ → ℕ} {r : ℕ → ℕ → Need} {pNodes f s₁ l₁ s₂ l₂ s₃ l₃ : ℕ}
    {S₁ S₂ S₃ : Finset ℤ} (hNodes : NodesSpec lim P pNodes T r) (h : Arrays a V D C ν)
    (hpar : Par a V f) (p₁ : Placed a V ν s₁ l₁ S₁) (p₂ : Placed a V ν s₂ l₂ S₂)
    (p₃ : Placed a V ν s₃ l₃ S₃) (hok : (nodesNeed r a.n V a.m f).Ok lim a.top d) :
    Meets lim P pNodes d [(f : ℤ), s₁, l₁, s₂, l₂, s₃, l₃, a.cx, a.top] ν
      (tNodes T a.n V a.m #(Nat.primesLE a.m) (treeCalls (Nat.primesLE a.m) a.Λ f S₁ S₂ S₃))
      fun res μ' => res = flag (TreeYes a.m a.Λ f V S₁ S₂ S₃) ∧ Kept ν μ' a.top :=
  hNodes f _ a.Λ a.cx ν d (h.nodesPre hpar p₁ p₂ p₃ hok)

end

end Core

/-! ## The three answers -/

namespace Core

/-- What the parts after coreAddr assume: the parameters, the values of the input X, the arrays in
the memory μ, and what the limits must allow. -/
structure Ctx (lim : Limits) (r : ℕ → ℕ → Need) (d : ℕ) (a : Map) (V f : ℕ) (X D C : List ℤ)
    (μ : ℕ → ℤ) : Prop where
  par : Par a V f
  values : Values a.n X D C
  arrays : Arrays a V D C μ
  bddVal : Bdd V D.toFinset
  bddDoubles : Bdd V (twiceSet (vecOf a.n X))
  space : (lim.space : ℤ) ≤ lim.word
  cells : a.top + (nodesNeed r a.n V a.m f).cells ≤ lim.space
  word : ((nodesNeed r a.n V a.m f).word : ℤ) + 8 * V + 4 * a.n + 64 ≤ lim.word
  depth : d + (nodesNeed r a.n V a.m f).depth + 4 ≤ lim.depth

section

variable {r : ℕ → ℕ → Need} {a : Map} {V f : ℕ} {X D C : List ℤ} {μ ν : ℕ → ℤ}

/-- The limits allow for a call of nodes. -/
theorem Ctx.okNodes (K : Ctx lim r d a V f X D C μ) :
    (nodesNeed r a.n V a.m f).Ok lim a.top (d + 1) :=
  ⟨by have := K.word; omega, K.cells, K.space, by have := K.depth; omega⟩

/-- The limits allow for a call of grid. -/
theorem Ctx.okGrid (K : Ctx lim r d a V f X D C μ) :
    (gridNeed r a.n V a.m f 2).Ok lim a.top (d + 1) :=
  ⟨by have := K.word; simp only [gridNeed]; push_cast; omega, K.cells, K.space,
    by have := K.depth; simp only [gridNeed]; omega⟩

/-- The recursive procedure stays within the time for a tree with f levels. -/
theorem tNodes_le_tTree (T : ℕ → ℕ → ℕ) (n V m np Λ f : ℕ) (S₁ S₂ S₃ : Finset ℤ) :
    tNodes T n V m np (treeCalls (Nat.primesLE m) Λ f S₁ S₂ S₃) ≤ tTree T n V m np f :=
  Nat.mul_le_mul_right _ (ChRound.treeCalls_le_pow _ _ _ _ _ _)

/-- The set for a triple zero lies in the cell that holds 0; its length is the answer of
zeroThree. -/
theorem Ctx.placed_zeroSet (K : Ctx lim r d a V f X D C μ) (h : Arrays a V D C ν) :
    ∃ l : ℕ, flag (∃ q ∈ D.zip C, q.1 = 0 ∧ 3 ≤ q.2) = (l : ℤ) ∧
      Placed a V ν a.one l (zeroSet (vecOf a.n X)) := by
  have hmap := a.layout
  have hzero := h.placed_zero K.par.len_pos
  by_cases h3 : 3 ≤ #{i | vecOf a.n X i = 0}
  · refine ⟨1, by rw [flag_of (K.values.zeroThree.2 h3)]; rfl, ?_⟩
    rwa [zeroSet, if_pos h3]
  · refine ⟨0, by rw [flag_of_not (mt K.values.zeroThree.1 h3)]; rfl, ?_⟩
    rw [zeroSet, if_neg h3]
    exact ⟨⟨[], rfl, Seg.nil, by simp, by simp⟩, Nat.zero_le _, fun _ hx => absurd hx (by simp),
      by omega, by omega⟩

end

end Core

section parts

variable {T : ℕ → ℕ → ℕ} {r : ℕ → ℕ → Need} {a : Map} {V f : ℕ} {X D C : List ℤ} {μ ν : ℕ → ℤ}
  {x b unread : ℤ}

/-- grid, called for the arrays of a map. -/
theorem grid_meets_of_map {pGrid : ℕ} (hGrid : GridSpec lim P pGrid T r)
    (hF : FrontMem μ (a.front V D)) (H : GridPre lim r (a.front V D) f 2 d) :
    Meets lim P pGrid d [(D.length : ℤ), a.val, a.bt, a.Λ, a.A, a.n, f, a.cx, a.top] μ
      (tGrid T a.n V a.m #(Nat.primesLE a.m) f a.Λ) fun res μ' =>
      res = flag (∃ β < a.Λ, ∃ β' < a.Λ, ∃ v, SplitYes a.m a.Λ f V D.toFinset β β' v) ∧
        KeptBut μ μ' a.top a.A (3 * a.n) :=
  hGrid (a.front V D) f μ hF d H

/-- coreSplit decides whether some splitting gives a yes-instance. -/
theorem coreSplit_ends {pGrid : ℕ} (hGrid : GridSpec lim P pGrid T r)
    (K : Ctx lim r d a V f X D C μ)
    (hF : FrontMem μ (a.front V D)) :
    Ends lim P d (coreSplit pGrid) ⟨frame (addrFrame a V f D.length x b unread), μ⟩
      (tGrid T a.n V a.m #(Nat.primesLE a.m) f a.Λ + 11) fun σ' => ∃ μ' : ℕ → ℤ,
        σ' = ⟨frame (addrFrame a V f D.length x b unread ++
          [flag (∃ β < a.Λ, ∃ β' < a.Λ, ∃ v, SplitYes a.m a.Λ f V D.toFinset β β' v)]), μ'⟩ ∧
          SameOn (Fixed a) μ μ' := by
  have hmap := a.layout
  have hdepth := K.depth
  -- ansSplit := grid(numValues, val, table, digits, sets, len, levels, base, top)
  light_call (grid_meets_of_map hGrid hF ⟨K.par.bound_pos, K.par.primeBound_pos, K.par.digits,
    K.par.primes_nonempty, K.okGrid⟩) with _ μ' ⟨rfl, hkept⟩
  exact ⟨μ', rfl, hkept.mono fun q hq => by omega⟩

/-- coreDoubles decides the three-set input for the solutions that use a value other than 0
twice. -/
theorem coreDoubles_ends {pTwice pNodes : ℕ} (hTwice : TwiceSpec lim P pTwice)
    (hNodes : NodesSpec lim P pNodes T r) (K : Ctx lim r d a V f X D C μ)
    (hν : SameOn (Fixed a) μ ν) (ans : ℤ) :
    Ends lim P d (coreDoubles pTwice pNodes)
      ⟨frame (addrFrame a V f D.length x b unread ++ [ans]), ν⟩
      (tTwice a.n + tTree T a.n V a.m #(Nat.primesLE a.m) f + 17) fun σ' =>
        ∃ (len : ℤ) (μ' : ℕ → ℤ), σ' = ⟨frame (addrFrame a V f D.length x b unread ++ [ans, len,
          flag (TreeYes a.m a.Λ f V (twiceSet (vecOf a.n X)) {0} D.toFinset)]), μ'⟩ ∧
          SameOn (Fixed a) μ μ' := by
  have hmap := a.layout
  have hspace := K.space
  have hcells := K.cells
  have hval := K.arrays.val_le
  light_facts K
  have hlenC : C.length = D.length := by rw [K.values.counts, List.length_map]
  have harr := K.arrays.of_sameOn hν
  have htime : tTwice D.length ≤ tTwice a.n := by simp only [tTwice]; omega
  have htree := tNodes_le_tTree T a.n V a.m #(Nat.primesLE a.m) a.Λ f
    (twiceSet (vecOf a.n X)) {0} D.toFinset
  -- numDoubles := twice(numValues, val, mul, doubles)
  light_call (hTwice (d + 1) a.val a.mul a.tw V D C ν
    { len := hlenC, bounded := fun y hy => K.bddVal y (List.mem_toFinset.2 hy)
      segVal := harr.val, segMul := harr.mul, apartVal := by omega, apartMul := by omega
      spaceVal := by omega, spaceMul := by omega, spaceOut := by omega, space_le := hspace
      word := by omega }) with _ ν₁ ⟨rfl, hdoubles, hsame⟩
  have hν₁ : SameOn (Fixed a) μ ν₁ := hν.trans (SameOn.mono hsame fun q hq => by omega)
  have harr₁ := K.arrays.of_sameOn hν₁
  have hplaced : Placed a V ν₁ a.tw (twiceList D C).length (twiceSet (vecOf a.n X)) :=
    ⟨⟨_, rfl, hdoubles, K.values.twice.1, K.values.twice.2⟩,
      (length_twiceList_le D C).trans hval, K.bddDoubles, by omega,
      by have := length_twiceList_le D C; omega⟩
  -- ansDoubles := nodes(levels, doubles, numDoubles, zero, 1, val, numValues, base, top)
  light_call (harr₁.nodes_meets hNodes K.par hplaced (harr₁.placed_zero K.par.len_pos)
    (harr₁.placed_val K.values.nodup K.bddVal) K.okNodes) with _ μ' ⟨rfl, hkept⟩
  exact ⟨_, μ', rfl, hν₁.trans (hkept.mono fun q hq => by omega)⟩

/-- coreZero decides the three-set input for the solution that uses 0 three times. -/
theorem coreZero_ends {pZero pNodes : ℕ} (hZero : ZeroThreeSpec lim P pZero)
    (hNodes : NodesSpec lim P pNodes T r) (K : Ctx lim r d a V f X D C μ)
    (hν : SameOn (Fixed a) μ ν) (ans₁ len ans₂ : ℤ) :
    Ends lim P d (coreZero pZero pNodes)
      ⟨frame (addrFrame a V f D.length x b unread ++ [ans₁, len, ans₂]), ν⟩
      (tZeroThree a.n + tTree T a.n V a.m #(Nat.primesLE a.m) f + 16) fun σ' =>
        ∃ (len' : ℤ) (μ' : ℕ → ℤ), σ' = ⟨frame (addrFrame a V f D.length x b unread ++ [ans₁, len,
          ans₂, len', flag (TreeYes a.m a.Λ f V (zeroSet (vecOf a.n X)) {0} {0})]), μ'⟩ ∧
          SameOn (Fixed a) μ μ' := by
  have hmap := a.layout
  have hspace := K.space
  have hcells := K.cells
  light_facts K K.arrays
  have hlenC : C.length = D.length := by rw [K.values.counts, List.length_map]
  have harr := K.arrays.of_sameOn hν
  have htime : tZeroThree D.length ≤ tZeroThree a.n := by simp only [tZeroThree]; omega
  have htree := tNodes_le_tTree T a.n V a.m #(Nat.primesLE a.m) a.Λ f
    (zeroSet (vecOf a.n X)) {0} {0}
  obtain ⟨l, hflag, hplaced⟩ := K.placed_zeroSet harr
  have hzero := harr.placed_zero (V := V) K.par.len_pos
  -- numZero := zeroThree(numValues, val, mul)
  light_call (hZero (d + 1) a.val a.mul D C ν hlenC harr.val harr.mul (by omega)
    (by omega) hspace (by omega)) with _ ν₁ ⟨rfl, hν₁⟩
  rw [hν₁, hflag]
  -- ansZero := nodes(levels, zero, numZero, zero, 1, zero, 1, base, top)
  light_call (harr.nodes_meets hNodes K.par hplaced hzero hzero K.okNodes)
    with _ μ' ⟨rfl, hkept⟩
  exact ⟨_, μ', rfl, hν.trans (hkept.mono fun q hq => by omega)⟩

/-- `coreAnswer` takes 10 steps. -/
theorem coreAnswer_cost : coreAnswer.blockCost = 10 := rfl

/-- coreAnswer returns 1 if one of the three answers is yes, and 0 if not. -/
theorem coreAnswer_runs (G₁ G₂ G₃ : Prop) (nd : ℕ) (len₂ len₃ : ℤ) (hword : (6 : ℤ) ≤ lim.word) :
    coreAnswer.Runs lim
      ⟨frame (addrFrame a V f nd x b unread ++ [flag G₁, len₂, flag G₂, len₃, flag G₃]), μ⟩
      fun σ' => σ'.loc 0 = flag (G₁ ∨ G₂ ∨ G₃) ∧ σ'.mem = μ := by
  have h₁ := flag_mem G₁
  have h₂ := flag_mem G₂
  have h₃ := flag_mem G₃
  have hpos := ChCore.flag_sum_pos G₁ G₂ G₃
  by_cases h : G₁ ∨ G₂ ∨ G₃
  · have hsum := hpos.2 h
    exact ⟨by light_side [coreAnswer], by simp [coreAnswer, hsum, flag_of h]⟩
  · have hsum := mt hpos.1 h
    exact ⟨by light_side [coreAnswer], by simp [coreAnswer, hsum, flag_of_not h]⟩

end parts

/-! ## The parameters and the arrays -/

namespace Core

/-- What coreSetup leaves in the memory μ': the arrays for the values D of the input X, with how
often they occur; nothing below the free pointer b has changed. -/
structure Setup (a : Map) (V b : ℕ) (X D C : List ℤ) (μ μ' : ℕ → ℤ) : Prop where
  values : Values a.n X D C
  mul : Seg μ' a.mul C
  one : μ' a.one = 0
  front : FrontMem μ' (a.front V D)
  kept : Kept μ μ' b

end Core

/-- coreSetup computes the parameters and fills the arrays. -/
theorem coreSetup_ends {pParams pPrep : ℕ} (hParams : ParamsSpec lim P pParams)
    (hPrep : PrepSpec lim P pPrep) {r : ℕ → ℕ → Need} {a : Map} {V f x b : ℕ} {X : List ℤ}
    {μ : ℕ → ℤ} (hpar : Par a V f) (hb : a.b = b + 3) (hlen : X.length = a.n) (hX : AbsLe X V)
    (hseg : Seg μ x X) (hxb : x + a.n ≤ b) (hok : (coreNeed r a.n V).Ok lim b d) :
    Ends lim P d (coreSetup pParams pPrep) ⟨frame [a.n, V, x, b], μ⟩
      (tParams a.n V + tPrep a.n a.Λ a.m + 30) fun σ' =>
        ∃ (unread : ℤ) (D C : List ℤ) (μ' : ℕ → ℤ),
          σ' = ⟨frame (setupFrame a V f D.length x b unread), μ'⟩ ∧ Setup a V b X D C μ μ' := by
  have hmap := a.layout
  have hspace := hok.space
  have hcells := hok.cells
  have hword := hok.word
  have hdepth := hok.depth
  simp only [coreNeed, coreCells, ← hpar.primeBound, ← hpar.digits, ← hpar.levels]
    at hcells hword hdepth
  push_cast at hword
  have hsq : (0 : ℤ) ≤ 8 * ((a.m : ℤ) + 1) ^ 2 := by positivity
  -- unread := params(len, bound, free)
  light_call (hParams (d + 1) a.n V b μ (by omega) hspace
    (by rw [← hpar.primeBound]; push_cast; omega) (by omega)) with unread μ₁ ⟨hcellsP, hsame₁⟩
  rw [← hpar.primeBound, ← hpar.digits, ← hpar.levels] at hcellsP
  have hdigits : μ₁ b = a.Λ := by simpa using hcellsP 0 (by simp)
  have hprime : μ₁ (b + 1) = a.m := by simpa using hcellsP 1 (by simp)
  have hlevels : μ₁ (b + 2) = f := by simpa using hcellsP 2 (by simp)
  have haddr₁ : ((b : ℤ) + 1).toNat = b + 1 := by omega
  have haddr₂ : ((b : ℤ) + 2).toNat = b + 2 := by omega
  -- digits := mem[free]; primeBound := mem[free + 1]; levels := mem[free + 2]; base := free + 3
  light_set a.Λ using hdigits
  light_set a.m using haddr₁, hprime
  light_set f using haddr₂, hlevels
  light_set a.b using hb
  -- numValues := prep(len, bound, digits, primeBound, src, base)
  light_call (hPrep (d + 1) a V x X μ₁
    { len := hlen, bounded := hX, below := by omega, bound_pos := hpar.bound_pos
      digits := hpar.digits
      ok := ⟨by simp only [prepNeed]; push_cast; omega, by simp only [prepNeed]; omega, hspace,
        by simp only [prepNeed]; omega⟩ } (hseg.of_sameOutside hsame₁ (by omega)))
    with _ μ₂ ⟨⟨D, C, rfl, hvalues, hmul, hone, hfront⟩, hkept₂⟩
  exact ⟨unread, D, C, μ₂, rfl, hvalues, hmul, hone, hfront,
    fun q hq => (hkept₂ q (by omega)).trans (hsame₁ q (Or.inl hq))⟩

/-- After coreSetup the other parts find what they assume. -/
theorem Core.Setup.ctx {r : ℕ → ℕ → Need} {a : Map} {U b : ℕ} {X D C : List ℤ} {μ μ' : ℕ → ℤ}
    (S : Setup a (2 * U) b X D C μ μ') (hpar : Par a (2 * U) (fuel a.n)) (hb : a.b = b + 3)
    (hx : ∀ i, |vecOf a.n X i| ≤ (U : ℤ)) (hok : (coreNeed r a.n (2 * U)).Ok lim b d) :
    Ctx lim r d a (2 * U) (fuel a.n) X D C μ' := by
  have hmap := a.layout
  have hcells := hok.cells
  have hword := hok.word
  have hdepth := hok.depth
  simp only [coreNeed, coreCells, ← hpar.primeBound, ← hpar.digits] at hcells hword hdepth
  push_cast at hword
  have hsq : (0 : ℤ) ≤ 8 * ((a.m : ℤ) + 1) ^ 2 := by positivity
  exact
    { par := hpar, values := S.values
      arrays :=
        { val := S.front.segVal, mul := S.mul, ctx := S.front.ctx, primes := S.front.primes
          zero := S.front.zero, one := S.one, val_le := S.values.length_le
          mul_le := by rw [S.values.counts, List.length_map]; exact S.values.length_le }
      bddVal := S.front.bdd, bddDoubles := bdd_twiceSet hx, space := hok.space
      cells := by omega, word := by push_cast; omega, depth := by omega }

/-! ## The routine -/

/-- The six parts one after the other, for the memory map a with the base b + 3. -/
theorem coreBody_ends {pParams pPrep pGrid pTwice pZero pNodes : ℕ} {T : ℕ → ℕ → ℕ}
    {r : ℕ → ℕ → Need} (hParams : ParamsSpec lim P pParams) (hPrep : PrepSpec lim P pPrep)
    (hGrid : GridSpec lim P pGrid T r) (hTwice : TwiceSpec lim P pTwice)
    (hZero : ZeroThreeSpec lim P pZero) (hNodes : NodesSpec lim P pNodes T r) {a : Map}
    {U x b : ℕ} {X : List ℤ} {μ : ℕ → ℤ} (hpar : Par a (2 * U) (fuel a.n)) (hb : a.b = b + 3)
    (hlen : X.length = a.n) (hx : ∀ i, |vecOf a.n X i| ≤ (U : ℤ)) (hX : AbsLe X (2 * U : ℕ))
    (hseg : Seg μ x X) (hxb : x + a.n ≤ b) (hok : (coreNeed r a.n (2 * U)).Ok lim b d) :
    Ends lim P d (coreBody pParams pPrep pGrid pTwice pZero pNodes)
      ⟨frame [a.n, ((2 * U : ℕ) : ℤ), x, b], μ⟩ (coreTime T a.n (2 * U)) fun σ' =>
        σ'.loc 0 = flag (ThreeSum (vecOf a.n X)) ∧ Kept μ σ'.mem b := by
  have hmap := a.layout
  have hfinal := threeSum_iff_trees hpar.len_pos (vecOf a.n X) hx
  have htime := ChCore.time_le T a.n (2 * U)
  rw [← hpar.primeBound, ← hpar.digits] at hfinal htime
  have hcostAddr := coreAddr_cost
  have hcostAnswer := coreAnswer_cost
  refine Ends.mono ?_ htime fun _ h => h
  -- coreSetup
  light_piece (coreSetup_ends hParams hPrep hpar hb hlen hX hseg hxb hok)
    with _ ⟨unread, D, C, μ₁, rfl, S⟩
  rw [← S.values.values] at hfinal
  have K := S.ctx hpar hb hx hok
  have hcells := K.cells
  light_facts K
  -- coreAddr
  refine Ends.next _ (Ends.block ((coreAddr_runs a (2 * U) (fuel a.n) D.length x b unread μ₁
    (by omega) (by omega)).mono ?_) le_rfl)
  rintro _ rfl
  -- coreSplit
  light_piece (coreSplit_ends hGrid K S.front) with _ ⟨μ₂, rfl, hμ₂⟩
  -- coreDoubles
  light_piece (coreDoubles_ends hTwice hNodes K hμ₂ _) with _ ⟨len₂, μ₃, rfl, hμ₃⟩
  -- coreZero
  light_piece (coreZero_ends hZero hNodes K hμ₃ _ _ _) with _ ⟨len₃, μ₄, rfl, hμ₄⟩
  -- coreAnswer
  refine Ends.block ((coreAnswer_runs _ _ _ _ _ _ (by omega)).mono ?_)
  rintro σ' ⟨hres, hmem⟩
  exact ⟨by rw [hres, propext hfinal], fun q hq => by
    rw [hmem, hμ₄ q (Or.inl (by omega)), S.kept q hq]⟩

/-- **core meets its specification**, in every program that holds its body and meets the
specifications of the routines that it calls. -/
theorem core_spec {p pParams pPrep pGrid pTwice pZero pNodes : ℕ} {T : ℕ → ℕ → ℕ}
    {r : ℕ → ℕ → Need} (hP : P[p]? = some (coreBody pParams pPrep pGrid pTwice pZero pNodes))
    (hParams : ParamsSpec lim P pParams) (hPrep : PrepSpec lim P pPrep)
    (hGrid : GridSpec lim P pGrid T r) (hTwice : TwiceSpec lim P pTwice)
    (hZero : ZeroThreeSpec lim P pZero) (hNodes : NodesSpec lim P pNodes T r) :
    CoreSpec lim P p T r := by
  intro d n U x b X μ hlen hXU hseg hxb hn hU hok
  have hx : ∀ i, |vecOf n X i| ≤ (U : ℤ) := fun i => by
    have hi : i.val < X.length := by rw [hlen]; exact i.isLt
    simp only [vecOf, List.getD_eq_getElem _ _ hi]
    exact hXU.getElem hi
  exact ⟨_, hP, coreBody_ends hParams hPrep hGrid hTwice hZero hNodes
    (a := ⟨b + 3, n, Lam (2 * U), mPar n (2 * U)⟩) ⟨hn, by omega, rfl, rfl, rfl⟩ rfl hlen hx
    (fun y hy => (hXU y hy).trans (by push_cast; omega)) hseg hxb hok⟩

end Light.Sec3.ChanHe

end
end

section

/-!
# The program of the reduction from 3SUM to Convolution-3SUM, assembled

The procedures of the reduction are appended to the program of an arbitrary solver of
Convolution-3SUM. Each of them meets its specification because the procedures that it calls meet
theirs; the last one, the host, solves 3SUM (`isHost_s3`).  That the answer is right comes from
`core_spec`, through `threeSum_iff_trees`.  With the arithmetic of `claim_CH20_Theorem_5_1_of_host`
this gives [CH20, Theorem 5.1] (Theorem 21(a)) for programs of the light language
(`claim_CH20_Theorem_5_1`).
-/

@[expose] public section

namespace Light.Sec3.ChanHe

open ThreeSumApsp

namespace Proc

/-- The places of the procedures in the list `chBodies`. -/
abbrev emod : ℕ := 0
@[inherit_doc emod] abbrev log2 : ℕ := 1
@[inherit_doc emod] abbrev clog2 : ℕ := 2
@[inherit_doc emod] abbrev sqrt : ℕ := 3
@[inherit_doc emod] abbrev sieve : ℕ := 4
@[inherit_doc emod] abbrev half : ℕ := 5
@[inherit_doc emod] abbrev merge : ℕ := 6
@[inherit_doc emod] abbrev copy : ℕ := 7
@[inherit_doc emod] abbrev fill : ℕ := 8
@[inherit_doc emod] abbrev sort : ℕ := 9
@[inherit_doc emod] abbrev resid : ℕ := 10
@[inherit_doc emod] abbrev tally : ℕ := 11
@[inherit_doc emod] abbrev coll : ℕ := 12
@[inherit_doc emod] abbrev heavy : ℕ := 13
@[inherit_doc emod] abbrev search : ℕ := 14
@[inherit_doc emod] abbrev modulus : ℕ := 15
@[inherit_doc emod] abbrev nodeArray : ℕ := 16
@[inherit_doc emod] abbrev nodes : ℕ := 17
@[inherit_doc emod] abbrev distinct : ℕ := 18
@[inherit_doc emod] abbrev twice : ℕ := 19
@[inherit_doc emod] abbrev zeroThree : ℕ := 20
@[inherit_doc emod] abbrev bits : ℕ := 21
@[inherit_doc emod] abbrev pick : ℕ := 22
@[inherit_doc emod] abbrev round : ℕ := 23
@[inherit_doc emod] abbrev row : ℕ := 24
@[inherit_doc emod] abbrev grid : ℕ := 25
@[inherit_doc emod] abbrev params : ℕ := 26
@[inherit_doc emod] abbrev prep : ℕ := 27
@[inherit_doc emod] abbrev core : ℕ := 28
@[inherit_doc emod] abbrev host : ℕ := 29

end Proc

/-- The procedures of the reduction, for a solver of Convolution-3SUM that is procedure number pC3
of a program with o procedures: the procedure at the place i of this list gets the number o + i.
The places have the names `Proc.emod`, …, `Proc.host`, in the order of the list. -/
def chBodies (κ pC3 o : ℕ) : Program :=
  [emodBody,
    log2Body,
    clog2Body,
    sqrtBody,
    sieveBody,
    halfBody,
    mergeBody,
    copyBody,
    fillBody,
    sortBody (o + Proc.sort) (o + Proc.half) (o + Proc.merge) (o + Proc.copy),
    residBody (o + Proc.emod),
    tallyBody,
    collBody (o + Proc.resid) (o + Proc.tally),
    heavyBody (o + Proc.resid) (o + Proc.tally),
    searchBody (o + Proc.coll),
    modulusBody (o + Proc.search) (o + Proc.coll),
    nodeArrayBody (o + Proc.resid) (o + Proc.tally),
    nodesBody (o + Proc.nodes) (o + Proc.modulus) (o + Proc.nodeArray) pC3 (o + Proc.heavy),
    distinctBody,
    twiceBody,
    zeroThreeBody,
    bitsBody,
    pickBody,
    roundBody (o + Proc.pick) (o + Proc.nodes),
    rowBody (o + Proc.round),
    gridBody (o + Proc.row),
    paramsBody (o + Proc.log2) (o + Proc.clog2) (o + Proc.sqrt),
    prepBody (o + Proc.sieve) (o + Proc.fill) (o + Proc.copy) (o + Proc.sort) (o + Proc.distinct)
      (o + Proc.bits),
    coreBody (o + Proc.params) (o + Proc.prep) (o + Proc.grid) (o + Proc.twice) (o + Proc.zeroThree)
      (o + Proc.nodes),
    hostBody κ (o + Proc.core)]

/-- **The host**: from every solver of Convolution-3SUM, the procedures of the reduction make a
solver of 3SUM. -/
theorem isHost_s3 (κ : ℕ) : IsHost c3Task s3Task (chTime κ) (chNeed κ) := by
  refine ⟨fun P₀ pC3 T r hsol => ⟨chBodies κ pC3 P₀.length, P₀.length + Proc.host,
    hostBody κ (P₀.length + Proc.core), ?_,
    fun R lim d x μ fr hpre hok => ?_⟩, fun r hr => polyNeed_chNeed κ r hr⟩
  · have := getElem?_append_append (P₀ := P₀) (B := chBodies κ pC3 P₀.length) [] (i := Proc.host)
      rfl
    rwa [List.append_nil] at this
  rw [List.append_assoc]
  have L : ∀ {i : ℕ} {body : Stmt}, (chBodies κ pC3 P₀.length)[i]? = some body →
      (P₀ ++ (chBodies κ pC3 P₀.length ++ R))[P₀.length + i]? = some body :=
    fun h => getElem?_append_append R h
  have hEmod : EmodSpec lim (P₀ ++ (chBodies κ pC3 P₀.length ++ R)) P₀.length :=
    emodSpec_of (L (i := Proc.emod) rfl)
  have hLog2 := log2Spec_of (lim := lim) (L (i := Proc.log2) rfl)
  have hClog2 := clog2Spec_of (lim := lim) (L (i := Proc.clog2) rfl)
  have hPrimes := primesSpec_of (lim := lim) (L (i := Proc.sieve) rfl)
  have hSort :=
    sortSpec_of (lim := lim) ⟨L (i := Proc.sort) rfl, L (i := Proc.half) rfl,
      L (i := Proc.merge) rfl, L (i := Proc.copy) rfl⟩
  have hResid := resid_spec (L (i := Proc.resid) rfl) hEmod
  have hTally := tally_spec (lim := lim) (L (i := Proc.tally) rfl)
  have hColl := coll_spec (L (i := Proc.coll) rfl) hResid hTally
  have hHeavy := heavy_spec (L (i := Proc.heavy) rfl) hResid hTally
  have hModulus := modulusSpec_of (L (i := Proc.modulus) rfl) (L (i := Proc.search) rfl) hColl
  have hArray := nodeArray_spec (L (i := Proc.nodeArray) rfl) hResid hTally
  have hNodes := nodes_spec ⟨hsol, L (i := Proc.nodes) rfl, hModulus, hArray, hHeavy⟩
  have hDistinct := distinct_spec (lim := lim) (L (i := Proc.distinct) rfl)
  have hTwice := twice_spec (lim := lim) (L (i := Proc.twice) rfl)
  have hZero := zeroThree_spec (lim := lim) (L (i := Proc.zeroThree) rfl)
  have hBits := bits_spec (lim := lim) (L (i := Proc.bits) rfl)
  have hPick := pick_spec (lim := lim) (L (i := Proc.pick) rfl)
  have hRound := round_spec (L (i := Proc.round) rfl) hPick hNodes
  have hRow := row_spec (L (i := Proc.row) rfl) hRound
  have hGrid := grid_spec (L (i := Proc.grid) rfl) hRow
  have hParams := params_spec (L (i := Proc.params) rfl) hLog2 hClog2 (L (i := Proc.sqrt) rfl)
  have hPrep :=
    prep_spec (L (i := Proc.prep) rfl) hPrimes (L (i := Proc.fill) rfl) (L (i := Proc.copy) rfl)
      hSort hDistinct hBits
  have hCore := core_spec (L (i := Proc.core) rfl) hParams hPrep hGrid hTwice hZero hNodes
  exact host_spec hCore hpre hok

/-- [CH20, Theorem 5.1] for programs of the light language: 3SUM from Convolution-3SUM. -/
theorem claim_CH20_Theorem_5_1 : Claim.CH20_Theorem_5_1 lightModel :=
  claim_CH20_Theorem_5_1_of_host isHost_s3

end Light.Sec3.ChanHe

end
end

section

/-!
# Convolution-3SUM reduces to Exact Triangle, on lists

Theorem 21(a), after [VW13, Theorem 4.3]: from `N < t²` numbers the reduction makes `2t` instances
of Exact Triangle, each on `t` vertices per part (`Theorem21.convTemplate`).  Here
the instances are lists of integers, row by row, in the form in which a routine fills them
(`convAB`, `convBC`, `convAC`): every weight is a cell of the input, or minus a cell of the input,
at an index that is computed from the two vertices, or a filler if this index is out of range
(`cellOr`).

The three lists are the instance of the template (`triOf_conv`).  So there are `i`, `j` with
`x_i + x_j = x_{i+j}` if and only if one of the `2t` instances has a zero triangle
(`convolution3SUM_vecOf_iff`), and the weights are bounded by a bound for the numbers and the filler
(`abs_convAB_le`, `abs_convBC_le`, `abs_convAC_le`).
-/

@[expose] public section

namespace ThreeSumApsp.Spec

/-- Cell number `z` of a list of `N` numbers, or the filler `F` if `z` is not one of
`0, …, N - 1`. -/
def cellOr (N : ℕ) (F : ℤ) (X : List ℤ) (z : ℤ) : ℤ := if 0 ≤ z ∧ z < N then X.getD z.toNat 0 else F

/-- The weights `w(a,b) = x_{a t + b}`. -/
def convAB (t N : ℕ) (F : ℤ) (X : List ℤ) : List ℤ :=
  (List.range (t * t)).map fun q : ℕ => cellOr N F X (q : ℤ)

/-- The weights `w(b,c) = x_{c t + s - b}` of instance number `s`. -/
def convBC (t N s : ℕ) (F : ℤ) (X : List ℤ) : List ℤ :=
  (List.range (t * t)).map fun q : ℕ => cellOr N F X (((q % t : ℕ) : ℤ) * t + s - ((q / t : ℕ) : ℤ))

/-- The weights `w(a,c) = -x_{(a + c) t + s}` of instance number `s`.  The filler `-F` inside the
minus sign gives the weight `F`. -/
def convAC (t N s : ℕ) (F : ℤ) (X : List ℤ) : List ℤ :=
  (List.range (t * t)).map fun q : ℕ =>
    -cellOr N (-F) X ((((q / t : ℕ) : ℤ) + ((q % t : ℕ) : ℤ)) * t + s)

/-- The first list has `t²` entries. -/
@[simp] theorem length_convAB (t N : ℕ) (F : ℤ) (X : List ℤ) : (convAB t N F X).length = t * t := by
  simp [convAB]

/-- The second list has `t²` entries. -/
@[simp] theorem length_convBC (t N s : ℕ) (F : ℤ) (X : List ℤ) :
    (convBC t N s F X).length = t * t := by
  simp [convBC]

/-- The third list has `t²` entries. -/
@[simp] theorem length_convAC (t N s : ℕ) (F : ℤ) (X : List ℤ) :
    (convAC t N s F X).length = t * t := by
  simp [convAC]

/-- At an index in range `cellOr` reads the cell. -/
theorem cellOr_of_lt {N : ℕ} {F : ℤ} {X : List ℤ} {z : ℤ} {i : ℕ} (hz : z = i) (hi : i < N) :
    cellOr N F X z = X.getD i 0 := by
  subst hz
  rw [cellOr, if_pos ⟨Int.natCast_nonneg i, Int.ofNat_lt.2 hi⟩, Int.toNat_natCast]

/-- At an index out of range `cellOr` returns the filler. -/
theorem cellOr_of_not {N : ℕ} {F : ℤ} {X : List ℤ} {z : ℤ} (hz : ¬ (0 ≤ z ∧ z < N)) :
    cellOr N F X z = F :=
  if_neg hz

/-- A bound for the list and the filler is a bound for `cellOr`. -/
theorem abs_cellOr_le {N : ℕ} {F V : ℤ} {X : List ℤ} (hX : AbsLe X V) (hF : |F| ≤ V) (z : ℤ) :
    |cellOr N F X z| ≤ V := by
  unfold cellOr
  split_ifs
  · exact AbsLe.abs_getD_le ((abs_nonneg F).trans hF) hX _
  · exact hF

/-- The three lists are the instance that the template of the reduction produces. -/
theorem triOf_conv (t N s : ℕ) (F : ℤ) (X : List ℤ) :
    triOf t (convAB t N F X) (convBC t N s F X) (convAC t N s F X) =
      (Theorem21.convTemplate t N s).instantiate (vecOf N X) F := by
  unfold triOf TriangleTemplate.instantiate
  congr 1
  · funext a b
    rw [convAB, List.getD_map_range _ (Nat.mul_add_lt_mul a.isLt b.isLt), Theorem21.convTemplate_AB]
    split_ifs with h
    · exact cellOr_of_lt rfl h
    · exact cellOr_of_not fun h' => h (by exact_mod_cast h'.2)
  · funext b c
    rw [convBC, List.getD_map_range _ (Nat.mul_add_lt_mul b.isLt c.isLt),
      Nat.mul_add_div_of_lt c.isLt,
      Nat.mul_add_mod_of_lt c.isLt, Theorem21.convTemplate_BC]
    split_ifs with h
    · exact cellOr_of_lt (by push_cast [h.1]; ring) h.2
    · exact cellOr_of_not fun h' => h (by omega)
  · funext a c
    rw [convAC, List.getD_map_range _ (Nat.mul_add_lt_mul a.isLt c.isLt),
      Nat.mul_add_div_of_lt c.isLt,
      Nat.mul_add_mod_of_lt c.isLt, Theorem21.convTemplate_AC]
    split_ifs with h
    · exact congrArg Neg.neg (cellOr_of_lt (by push_cast; ring) h)
    · rw [cellOr_of_not fun h' => h (by exact_mod_cast h'.2), neg_neg]

section Bounds

variable {t N s : ℕ} {F V : ℤ} {X : List ℤ}

/-- The weights `w(a,b)` are bounded by a bound for the numbers and the filler. -/
theorem abs_convAB_le (hX : AbsLe X V) (hF : |F| ≤ V) : AbsLe (convAB t N F X) V :=
  List.forall_mem_map.2 fun _ _ => abs_cellOr_le hX hF _

/-- The weights `w(b,c)` are bounded by a bound for the numbers and the filler. -/
theorem abs_convBC_le (hX : AbsLe X V) (hF : |F| ≤ V) : AbsLe (convBC t N s F X) V :=
  List.forall_mem_map.2 fun _ _ => abs_cellOr_le hX hF _

/-- The weights `w(a,c)` are bounded by a bound for the numbers and the filler. -/
theorem abs_convAC_le (hX : AbsLe X V) (hF : |F| ≤ V) : AbsLe (convAC t N s F X) V :=
  List.forall_mem_map.2 fun _ _ => (abs_neg _).trans_le (abs_cellOr_le hX (by rwa [abs_neg]) _)

end Bounds

/-- **The reduction on lists.**  For a list of `N < t²` numbers of absolute value at most `U`: there
are `i`, `j` with `x_i + x_j = x_{i+j}` if and only if one of the `2t` instances, filled with the
filler `2U + 1`, has a zero triangle. -/
theorem convolution3SUM_vecOf_iff {t N : ℕ} (hN : 1 ≤ N) (hNt : N < t * t) {X : List ℤ} {U : ℤ}
    (hU : 0 ≤ U) (hX : AbsLe X U) :
    Convolution3SUM (vecOf N X) ↔
      ∃ s < 2 * t, (triOf t (convAB t N (2 * U + 1) X) (convBC t N s (2 * U + 1) X)
        (convAC t N s (2 * U + 1) X)).HasZeroTriangle := by
  simp only [triOf_conv]
  exact Theorem21.convolution3SUM_iff hN hNt fun i => AbsLe.abs_getD_le hU hX _

end ThreeSumApsp.Spec

end
end

section

/-!
# Convolution-3SUM from Exact Triangle: writing one instance

Theorem 21(a), after [VW13, Theorem 4.3].  convFill(t, N, s, F, x, ab, bc,
ac) writes the three weight matrices of instance number s of the reduction, each of t² cells, row
by row, to ab, bc, ac: w(a,b) = x[a t + b], w(b,c) = x[c t + s - b], w(a,c) = -x[(a + c) t + s], and
the filler F where the index is out of range.  One loop runs through the t² cells; it keeps the
number of the cell, its row and its column in three counters.

The proof follows the text.  pickStmt reads a cell of x or the filler (`pick_runs`); putStmt
computes an index, picks, and stores (`put_runs`); fillCells does this for the three matrices
(`cells_runs`); then the counters move on.  After q rounds the memory is `A.filled μ q`: the first q
cells of each matrix have been written (`filled_succ` is one round).  The result is
`convFill_meets`.
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {d : ℕ}

/-! ## The program -/

namespace ConvFill

/-- The local variables of convFill: the arguments t (Side), N (Len), s (Inst), F (Filler), x
(Input), ab, bc, ac (MatAB, MatBC, MatAC); the row, the column and the number of the current cell
(Row, Col, Cell); an index into x and what is picked there (Index, Value); -F (NegFiller) and t²
(Area). -/
abbrev Side : ℕ := 0
@[inherit_doc Side] abbrev Len : ℕ := 1
@[inherit_doc Side] abbrev Inst : ℕ := 2
@[inherit_doc Side] abbrev Filler : ℕ := 3
@[inherit_doc Side] abbrev Input : ℕ := 4
@[inherit_doc Side] abbrev MatAB : ℕ := 5
@[inherit_doc Side] abbrev MatBC : ℕ := 6
@[inherit_doc Side] abbrev MatAC : ℕ := 7
@[inherit_doc Side] abbrev Row : ℕ := 8
@[inherit_doc Side] abbrev Col : ℕ := 9
@[inherit_doc Side] abbrev Cell : ℕ := 10
@[inherit_doc Side] abbrev Index : ℕ := 11
@[inherit_doc Side] abbrev Value : ℕ := 12
@[inherit_doc Side] abbrev NegFiller : ℕ := 13
@[inherit_doc Side] abbrev Area : ℕ := 14

end ConvFill

open ConvFill

/-- Value := x[Index] if 0 ≤ Index < N, and the content of local f, a filler, if not. -/
def pickStmt (f : ℕ) : Stmt :=
  .set Value (v f) ;;
  .ite (v Index <' k 0) .skip
    (.ite (v Index <' v Len) (.set Value (M (v Input +' v Index))) .skip)

/-- Computes the index ze, picks the cell there (or the filler in local f), and stores it, or minus
it if neg is set, into the current cell of the matrix whose address is in local dst. -/
def putStmt (ze : Expr) (f dst : ℕ) (neg : Bool) : Stmt :=
  .set Index ze ;; pickStmt f ;; .store (v dst +' v Cell) (if neg then k 0 -' v Value else v Value)

/-- The current cell of each of the three matrices. -/
def fillCells : Stmt :=
  putStmt (v Cell) Filler MatAB false ;;
  putStmt (v Col *' v Side +' v Inst -' v Row) Filler MatBC false ;;
  putStmt ((v Row +' v Col) *' v Side +' v Inst) NegFiller MatAC true

/-- One round: the current cell of each matrix, and on to the next cell. -/
def fillRound : Stmt :=
  fillCells ;; .set Cell (v Cell +' k 1) ;; nextPair Row Col Side

/-- convFill(t, N, s, F, x, ab, bc, ac). -/
def convFillBody : Stmt :=
  .set NegFiller (k 0 -' v Filler) ;;
  .set Area (v Side *' v Side) ;;
  .set Row (k 0) ;;
  .set Col (k 0) ;;
  .set Cell (k 0) ;;
  .while (v Cell <' v Area) fillRound

/-- The time of convFill. -/
def convFillTime (t : ℕ) : ℕ := 106 * (t * t) + 18

namespace ConvFill

/-! ## Picking and storing

The two lemmas of this section have the form of the rules for blocks: if R holds of the state in
which the part ends, then the part runs, within the limits, into R. -/

section parts

variable {μ : ℕ → ℤ} {R : State → Prop} {N x : ℕ} {F : ℤ} {X : List ℤ}

/-- The list X of N numbers stands at x, within the memory, and addresses fit in a word. -/
structure InputAt (lim : Limits) (μ : ℕ → ℤ) (x N : ℕ) (X : List ℤ) : Prop where
  seg : Seg μ x X
  len : X.length = N
  space : x + N ≤ lim.space
  addr : (lim.space : ℤ) ≤ lim.word

/-- pickStmt puts `cellOr N F X z` into Value and changes nothing else. -/
private theorem pick_runs {loc : ℕ → ℤ} {f : ℕ} (z : ℤ)
    (h : R ⟨Function.update loc Value (cellOr N F X z), μ⟩) (hX : InputAt lim μ x N X)
    (hz : loc Index = z) (hN : loc Len = N) (hx : loc Input = x) (hf : loc f = F) :
    (pickStmt f).Runs lim ⟨loc, μ⟩ R := by
  obtain ⟨hseg, hlen, hspace, haddr⟩ := hX
  unfold pickStmt
  -- Value := f
  refine .seq ⟨trivial, ?_⟩
  by_cases hneg : z < 0
  · -- if Index < 0
    rw [cellOr_of_not (by omega)] at h
    exact .ite_pos ⟨trivial, by simpa [hf] using h⟩ (by simpa [hz] using hneg) (by simp; omega)
  refine .ite_neg ?_ (by simpa [hz] using hneg) (by simp; omega)
  by_cases hlt : z < N
  · -- if Index < N: Value := x[Index]
    obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 hneg)
    rw [cellOr_of_lt rfl (by omega), ← hseg.getD (by omega)] at h
    refine .ite_pos ⟨?_, by simpa [hz, hx] using h⟩ (by simpa [hz, hN] using hlt) (by simp)
    simp [hz, hx, Limits.Addr, abs_le]
    omega
  · rw [cellOr_of_not (by omega)] at h
    exact .ite_neg ⟨trivial, by simpa [hf] using h⟩ (by simpa [hz, hN] using hlt) (by simp)

/-- putStmt stores `cellOr N F X z`, or minus it, into cell q of the matrix at D.  Of the locals it
changes only Index and Value. -/
private theorem put_runs {l : List ℤ} {ze : Expr} {f dst : ℕ} {neg : Bool} (z : ℤ) (D q : ℕ)
    (h : R ⟨frame (setLocal (setLocal l Index z) Value (cellOr N F X z)),
      Function.update μ (D + q) (if neg then -cellOr N F X z else cellOr N F X z)⟩)
    (hX : InputAt lim μ x N X) (hD : D + q < lim.space) (hV : |cellOr N F X z| ≤ lim.word)
    (hze : ze.Gives lim ⟨frame l, μ⟩ z := by light_side)
    (hN : frame l Len = N := by rfl) (hx : frame l Input = x := by rfl)
    (hq : frame l Cell = q := by rfl) (hf : frame l f = F := by rfl)
    (hdst : frame l dst = D := by rfl)
    (hne : f ≠ Index ∧ dst ≠ Index ∧ dst ≠ Value := by decide) :
    (putStmt ze f dst neg).Runs lim ⟨frame l, μ⟩ R := by
  rw [← update_frame_setLocal, ← update_frame_setLocal] at h
  generalize frame l = loc at *
  obtain ⟨hfI, hdI, hdV⟩ := hne
  obtain ⟨hsafe, hval⟩ := hze
  have haddr := hX.addr
  unfold putStmt
  -- Index := ze
  refine .seq ⟨hsafe, ?_⟩
  -- Value := x[Index] or the filler
  refine .seq (pick_runs z ?_ hX (by simp [hval]) (by simpa using hN) (by simpa using hx)
    (by simpa [hfI] using hf))
  -- dst[Cell] := Value or -Value
  cases neg
  · refine ⟨?_, by simpa [hval, hdI, hdV, hdst, hq] using h⟩
    simp [hdI, hdV, hdst, hq, Limits.Addr, abs_le]
    omega
  · refine ⟨?_, by simpa [hval, hdI, hdV, hdst, hq] using h⟩
    rw [abs_le] at hV
    simp [hdI, hdV, hdst, hq, Limits.Addr, abs_le]
    omega

end parts

/-! ## The data and the memory -/

/-- The arguments of convFill, with the list X that stands at x. -/
structure Args : Type where
  t : ℕ
  N : ℕ
  s : ℕ
  F : ℤ
  x : ℕ
  ab : ℕ
  bc : ℕ
  ac : ℕ
  X : List ℤ

/-- What convFill assumes: there is at least one row; the input lies below the three matrices, which
follow each other within the memory; V bounds the input and the filler; words hold addresses, V and
the indices. -/
structure Ctx (lim : Limits) (μ : ℕ → ℤ) (A : Args) (V : ℕ) : Prop where
  side : 1 ≤ A.t
  addr : (lim.space : ℤ) ≤ lim.word
  input : Seg μ A.x A.X
  len : A.X.length = A.N
  belowAB : A.x + A.N ≤ A.ab
  belowBC : A.ab + A.t * A.t ≤ A.bc
  belowAC : A.bc + A.t * A.t ≤ A.ac
  space : A.ac + A.t * A.t ≤ lim.space
  inputLe : AbsLe A.X V
  fillerLe : |A.F| ≤ V
  valueLe : (V : ℤ) ≤ lim.word
  indexLe : ((2 * (A.t * A.t) + A.s + 1 : ℕ) : ℤ) ≤ lim.word

/-- What convFill achieves: the three matrices stand in the memory, and no cell before the first or
after the last of them has changed. -/
structure Post (A : Args) (μ μ' : ℕ → ℤ) : Prop where
  segAB : Seg μ' A.ab (convAB A.t A.N A.F A.X)
  segBC : Seg μ' A.bc (convBC A.t A.N A.s A.F A.X)
  segAC : Seg μ' A.ac (convAC A.t A.N A.s A.F A.X)
  same : SameOutside μ μ' A.ab (A.ac + A.t * A.t - A.ab)

/-- The index into x for cell q of the second matrix: c t + s - b for row b and column c. -/
def Args.idxBC (A : Args) (q : ℕ) : ℤ := ((q % A.t : ℕ) : ℤ) * A.t + A.s - ((q / A.t : ℕ) : ℤ)

/-- The index into x for cell q of the third matrix: (a + c) t + s for row a and column c. -/
def Args.idxAC (A : Args) (q : ℕ) : ℤ := (((q / A.t : ℕ) : ℤ) + ((q % A.t : ℕ) : ℤ)) * A.t + A.s

/-- The memory after q rounds: the first q cells of each matrix have been written. -/
def Args.filled (A : Args) (μ : ℕ → ℤ) (q : ℕ) : ℕ → ℤ :=
  wrote (wrote (wrote μ A.ab (fun i => cellOr A.N A.F A.X i) q)
    A.bc (fun i => cellOr A.N A.F A.X (A.idxBC i)) q)
    A.ac (fun i => -cellOr A.N (-A.F) A.X (A.idxAC i)) q

/-- The local variables before round q; z and w are what the last round has left in Index and
Value. -/
abbrev Args.locals (A : Args) (q : ℕ) (z w : ℤ) : List ℤ :=
  [A.t, A.N, A.s, A.F, A.x, A.ab, A.bc, A.ac, (q / A.t : ℕ), (q % A.t : ℕ), q, z, w, -A.F,
    (A.t * A.t : ℕ)]

section memory

variable {μ : ℕ → ℤ} {A : Args} {V q : ℕ}

/-- One round writes cell q of each matrix. -/
private theorem filled_succ (C : Ctx lim μ A V) (hq : q < A.t * A.t) :
    Function.update (Function.update (Function.update (A.filled μ q)
      (A.ab + q) (cellOr A.N A.F A.X q)) (A.bc + q) (cellOr A.N A.F A.X (A.idxBC q)))
      (A.ac + q) (-cellOr A.N (-A.F) A.X (A.idxAC q)) = A.filled μ (q + 1) := by
  obtain ⟨hBC, hAC⟩ := And.intro C.belowBC C.belowAC
  have offBC : A.ab + q < A.bc ∨ A.bc + q ≤ A.ab + q := by omega
  have offAC (y : ℕ) (hy : y ≤ A.bc + q) : y < A.ac ∨ A.ac + q ≤ y := by omega
  unfold Args.filled
  rw [update_wrote (offAC _ (by omega)), update_wrote offBC, wrote_succ,
    update_wrote (offAC _ le_rfl), wrote_succ, wrote_succ]

/-- No cell before the first matrix or after the last one changes. -/
private theorem sameOutside_filled (C : Ctx lim μ A V) (hq : q ≤ A.t * A.t) :
    SameOutside μ (A.filled μ q) A.ab (A.ac + A.t * A.t - A.ab) := fun b hb => by
  obtain ⟨hBC, hAC⟩ := And.intro C.belowBC C.belowAC
  have off (dst : ℕ) (h₁ : A.ab ≤ dst) (h₂ : dst ≤ A.ac) : b < dst ∨ dst + q ≤ b := by
    unfold Outside at hb
    omega
  rw [Args.filled, wrote_rest (off _ (by omega) le_rfl), wrote_rest (off _ (by omega) (by omega)),
    wrote_rest (off _ le_rfl (by omega))]

/-- At the end the three matrices stand in the memory. -/
private theorem post_filled (C : Ctx lim μ A V) : Post A μ (A.filled μ (A.t * A.t)) where
  segAB i hi := by
    obtain ⟨hBC, hAC⟩ := And.intro C.belowBC C.belowAC
    rw [length_convAB] at hi
    rw [Args.filled, wrote_rest (by omega), wrote_rest (by omega), wrote_done hi]
    simp [convAB]
  segBC i hi := by
    have hAC := C.belowAC
    rw [length_convBC] at hi
    rw [Args.filled, wrote_rest (by omega), wrote_done hi]
    simp [convBC, Args.idxBC]
  segAC i hi := by
    rw [length_convAC] at hi
    rw [Args.filled, wrote_done hi]
    simp [convAC, Args.idxAC]
  same := sameOutside_filled C le_rfl

/-- The input is still there after q rounds. -/
private theorem inputAt_filled (C : Ctx lim μ A V) (hq : q ≤ A.t * A.t) :
    InputAt lim (A.filled μ q) A.x A.N A.X where
  seg := C.input.keep (by light_keep [sameOutside_filled C hq, C.len, C.belowAB])
  len := C.len
  space := by
    have hAB := C.belowAB
    have hBC := C.belowBC
    have hAC := C.belowAC
    have hspace := C.space
    omega
  addr := C.addr

/-- A write to a cell of the matrices leaves the input alone. -/
private theorem InputAt.write {μ' : ℕ → ℤ} (hX : InputAt lim μ' A.x A.N A.X) (C : Ctx lim μ A V)
    {b : ℕ} (hb : A.ab ≤ b) (w : ℤ) : InputAt lim (Function.update μ' b w) A.x A.N A.X :=
  { hX with seg := hX.seg.update_out (Or.inr (by have := C.len; have := C.belowAB; omega)) w }

/-- What is picked fits in a word. -/
private theorem abs_cellOr_le_word (C : Ctx lim μ A V) (z : ℤ) :
    |cellOr A.N A.F A.X z| ≤ lim.word ∧ |cellOr A.N (-A.F) A.X z| ≤ lim.word :=
  ⟨(abs_cellOr_le C.inputLe C.fillerLe z).trans C.valueLe,
    (abs_cellOr_le C.inputLe (by rw [abs_neg]; exact C.fillerLe) z).trans C.valueLe⟩

end memory

/-! ## The loop -/

section loop

variable {μ : ℕ → ℤ} {A : Args} {V q : ℕ}

/-- The row and the column of a cell q < t² are below t, so the products that the two index
expressions form lie between 0 and 2t². -/
private structure IndexBounds (t q : ℕ) : Prop where
  row : 0 ≤ (q : ℤ) / t ∧ (q : ℤ) / t < t
  col : 0 ≤ (q : ℤ) % t ∧ (q : ℤ) % t < t
  colSide : 0 ≤ (q : ℤ) % t * t ∧ (q : ℤ) % t * t ≤ t * t
  sumSide : 0 ≤ ((q : ℤ) / t + (q : ℤ) % t) * t ∧ ((q : ℤ) / t + (q : ℤ) % t) * t ≤ 2 * (t * t)
  side : (t : ℤ) ≤ t * t

private theorem indexBounds {t : ℕ} (hq : q < t * t) : IndexBounds t q := by
  have hrow : q / t < t := Nat.div_lt_of_lt_mul hq
  have hcol : q % t < t := Nat.mod_lt _ (Nat.pos_of_ne_zero fun h => by simp [h] at hq)
  exact ⟨by exact_mod_cast And.intro (Nat.zero_le _) hrow,
    by exact_mod_cast And.intro (Nat.zero_le _) hcol,
    by exact_mod_cast And.intro (Nat.zero_le _) (Nat.mul_le_mul_right t hcol.le),
    by exact_mod_cast And.intro (Nat.zero_le _) ((Nat.mul_le_mul_right t
      (show q / t + q % t ≤ 2 * t by omega)).trans_eq (Nat.mul_assoc ..)),
    by exact_mod_cast Nat.le_mul_self t⟩

/-- fillCells writes cell q of each matrix. -/
private theorem cells_runs {R : State → Prop} (C : Ctx lim μ A V) (hq : q < A.t * A.t) (z w : ℤ)
    (h : R ⟨frame (A.locals q (A.idxAC q) (cellOr A.N (-A.F) A.X (A.idxAC q))),
      A.filled μ (q + 1)⟩) :
    fillCells.Runs lim ⟨frame (A.locals q z w), A.filled μ q⟩ R := by
  obtain ⟨hrow, hcol, hcolSide, hsumSide, hside⟩ := indexBounds hq
  obtain ⟨hBC, hAC, hspace⟩ := And.intro C.belowBC (And.intro C.belowAC C.space)
  have hidx := C.indexLe
  have hX := inputAt_filled C hq.le
  rw [← filled_succ C hq] at h
  unfold fillCells
  -- ab[q] := x[q] or F
  refine .seq (put_runs (q : ℤ) A.ab q ?_ hX (by omega) (abs_cellOr_le_word C _).1)
  -- bc[q] := x[c t + s - b] or F, for row b and column c
  refine .seq (put_runs (A.idxBC q) A.bc q ?_ (hX.write C (by omega) _) (by omega)
    (abs_cellOr_le_word C _).1 (by light_side [Args.idxBC]))
  -- ac[q] := -(x[(a + c) t + s] or -F), for row a and column c
  exact put_runs (A.idxAC q) A.ac q h ((hX.write C (by omega) _).write C (by omega) _) (by omega)
    (abs_cellOr_le_word C _).2 (by light_side [Args.idxAC])

/-- The invariant of the loop: before round q the counters stand at cell q, and the first q cells of
each matrix have been written. -/
def LoopInv (A : Args) (μ : ℕ → ℤ) (q : ℕ) (σ : State) : Prop :=
  ∃ z w : ℤ, σ = ⟨frame (A.locals q z w), A.filled μ q⟩

/-- Round q: cell q of each matrix is written, and the counters move on to cell q + 1. -/
private theorem round_spec (C : Ctx lim μ A V) (hq : q < A.t * A.t) (z w : ℤ) :
    Ends lim P d fillRound ⟨frame (A.locals q z w), A.filled μ q⟩ fillRound.blockCost
      (LoopInv A μ (q + 1)) := by
  have hidx := C.indexLe
  have hside : A.t ≤ A.t * A.t := Nat.le_mul_self _
  unfold fillRound
  -- the three cells
  refine Ends.next _ (Ends.block (cells_runs C hq z w ?_) le_rfl)
  -- Cell := Cell + 1
  refine Ends.setToThen ((q + 1 : ℕ) : ℤ) ?_ (by light_side) (by simp [nextPair])
  -- on to the next row and column
  exact Ends.nextPair ⟨_, _, rfl⟩ C.side (by omega) (by omega) rfl rfl rfl
    (hT := by simp [nextPair])

end loop

end ConvFill

/-- **convFill** writes the three matrices of instance number s, changes no cell before the first or
after the last of them, and takes O(t²) steps. -/
theorem convFill_meets {p : ℕ} (hp : P[p]? = some convFillBody) {μ : ℕ → ℤ} {A : Args} {V : ℕ}
    (C : Ctx lim μ A V) :
    Meets lim P p d [A.t, A.N, A.s, A.F, A.x, A.ab, A.bc, A.ac] μ (convFillTime A.t)
      fun _ μ' => Post A μ μ' := by
  have hidx := C.indexLe
  have hF := abs_le.1 (C.fillerLe.trans C.valueLe)
  refine .of_body hp ?_
  unfold convFillBody convFillTime
  -- NegFiller := 0 - Filler; Area := Side * Side
  light_set (-A.F)
  light_set (A.t * A.t : ℕ)
  -- Row := 0; Col := 0; Cell := 0
  light_set 0
  light_set 0
  light_set 0
  -- while Cell < Area
  refine Ends.whileConst (LoopInv A μ) (A.t * A.t) fillRound.blockCost ?start ?round ?done
    (by simp [fillRound, fillCells, putStmt, pickStmt, nextPair]; omega)
  case start => exact ⟨0, 0, by simp [Args.filled, wrote_zero, Args.locals]⟩
  case round =>
    rintro q _ hq ⟨z, w, rfl⟩
    exact ⟨by light_side, by light_side, round_spec C hq z w⟩
  case done =>
    rintro _ ⟨z, w, rfl⟩
    exact ⟨by light_side, by light_side, post_filled C⟩

end Light.Sec3

end
end

section

/-!
# Convolution-3SUM from Exact Triangle: the host

Theorem 21(a), after [VW13, Theorem 4.3]: whether an array of N integers is a yes-instance of
Convolution-3SUM is decided by asking O(√N) times whether there is a zero triangle, each time in an
instance with O(√N) vertices in each part whose weights are entries of the array, up to sign, or a
filler. c3(N, U, x, fr) computes t = ⌊√N⌋ + 1 and runs an arbitrary solver of Exact Triangle once
for each of the 2t instances, which have t vertices in each part and weights of absolute value at
most 2U + 1.  The three matrices of the current instance are written at the free pointer.  There is
no early exit.

One round writes instance s and asks the solver (`round_spec`); after s rounds the local Found says
whether one of the first s instances has a zero triangle.  By `convolution3SUM_vecOf_iff` the answer
after 2t rounds is the answer to Convolution-3SUM (`c3_spec`).  The need of the host is polynomially
bounded if the solver's is (`polyNeed_c3Need`).  The host with its time and its need is `isHost_c3`.
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Sec3

open ThreeSumApsp.Spec

/-! ## The program -/

namespace ConvHost

/-- The local variables of c3: the arguments N (Len; as local 0 it also takes the result), U
(Bound), x (Input), fr (Free); then t (Side), the number s of the instance (Inst), the answer so far
(Found), the result of a call (Answer), t² (Area) and the filler 2U + 1 (Filler). -/
abbrev Len : ℕ := 0
@[inherit_doc Len] abbrev Bound : ℕ := 1
@[inherit_doc Len] abbrev Input : ℕ := 2
@[inherit_doc Len] abbrev Free : ℕ := 3
@[inherit_doc Len] abbrev Side : ℕ := 4
@[inherit_doc Len] abbrev Inst : ℕ := 5
@[inherit_doc Len] abbrev Found : ℕ := 6
@[inherit_doc Len] abbrev Answer : ℕ := 7
@[inherit_doc Len] abbrev Area : ℕ := 8
@[inherit_doc Len] abbrev Filler : ℕ := 9

end ConvHost

open ConvHost

/-- One round: writes instance number Inst at the free pointer and asks the solver. -/
def c3Round (pET pFill : ℕ) : Stmt :=
  .call pFill [v Side, v Len, v Inst, v Filler, v Input, v Free, v Free +' v Area,
    v Free +' k 2 *' v Area] Answer ;;
  .call pET [v Side, v Filler, v Free, v Free +' v Area, v Free +' k 2 *' v Area,
    v Free +' k 3 *' v Area] Answer ;;
  .ite (v Answer =' k 1) (.set Found (k 1)) .skip

/-- c3(N, U, x, fr), over the procedures pET (a solver of Exact Triangle), pSqrt (the integer square
root) and pFill (convFill).  The result is returned in local 0. -/
def c3Body (pET pSqrt pFill : ℕ) : Stmt :=
  .call pSqrt [v Len] Side ;;
  .set Side (v Side +' k 1) ;;
  .set Area (v Side *' v Side) ;;
  .set Filler (k 2 *' v Bound +' k 1) ;;
  .set Found (k 0) ;;
  .for Inst (k 2 *' v Side) (c3Round pET pFill) ;;
  .set Len (v Found)

/-- The time of one round: it writes 3t² cells and runs the solver on t vertices per part with the
bound 2U + 1. -/
def c3RoundTime (T : ℕ → ℕ → ℕ) (t U : ℕ) : ℕ := convFillTime t + 40 + T t (2 * U + 1)

/-- The time of the host: the square root, and 2t rounds with t = ⌊√N⌋ + 1. -/
def c3Time (T : ℕ → ℕ → ℕ) (N U : ℕ) : ℕ :=
  18 * Nat.sqrt N + 41 + 2 * (Nat.sqrt N + 1) * (c3RoundTime T (Nat.sqrt N + 1) U + 10)

/-- The need of the host: 3t² cells more than the solver, one level of calls more, and words for the
square root (3N + 4), the filler (2U + 1) and the indices (2t² + 2t). -/
def c3Need (r : ℕ → ℕ → Need) (N U : ℕ) : Need where
  word := (r (Nat.sqrt N + 1) (2 * U + 1)).word + 3 * N + 2 * U +
    2 * ((Nat.sqrt N + 1) * (Nat.sqrt N + 1)) + 2 * (Nat.sqrt N + 1) + 5
  cells := 3 * ((Nat.sqrt N + 1) * (Nat.sqrt N + 1)) + (r (Nat.sqrt N + 1) (2 * U + 1)).cells
  depth := (r (Nat.sqrt N + 1) (2 * U + 1)).depth + 1

namespace ConvHost

/-! ## One round -/

/-- What the host assumes about the program: it begins with the solver's program and holds the two
helpers. -/
structure Ctx (P R : Program) (pET pSqrt pFill : ℕ) (T : ℕ → ℕ → ℕ) (r : ℕ → ℕ → Need) : Prop where
  sol : Solves etTask P pET T r
  sqrt : (P ++ R)[pSqrt]? = some sqrtBody
  fill : (P ++ R)[pFill]? = some convFillBody

/-- What the rounds assume: the input lies below the free pointer, N < t², and the limits allow for
the need of the host, written with t. -/
structure Ready (lim : Limits) (r : ℕ → ℕ → Need) (d : ℕ) (x : VecInst) (μ : ℕ → ℤ) (fr t : ℕ) :
    Prop where
  pre : x.Pre μ fr
  lenLt : x.N < t * t
  word : ((r t (2 * x.U + 1)).word : ℤ) + 3 * x.N + 2 * x.U + 2 * (t * t) + 2 * t + 5 ≤ lim.word
  cells : fr + (3 * (t * t) + (r t (2 * x.U + 1)).cells) ≤ lim.space
  addr : (lim.space : ℤ) ≤ lim.word
  depth : d + ((r t (2 * x.U + 1)).depth + 1) ≤ lim.depth

/-- The arguments of convFill for instance number s: the three matrices follow each other at the
free pointer, and the filler is 2U + 1. -/
def fillArgs (x : VecInst) (fr t s : ℕ) : ConvFill.Args :=
  ⟨t, x.N, s, 2 * x.U + 1, x.a, fr, fr + t * t, fr + 2 * (t * t), x.X⟩

/-- Instance number s of the reduction, at the free pointer. -/
def inst (x : VecInst) (fr t s : ℕ) : TriInst :=
  ⟨t, 2 * x.U + 1, fr, fr + t * t, fr + 2 * (t * t), convAB t x.N (2 * x.U + 1) x.X,
    convBC t x.N s (2 * x.U + 1) x.X, convAC t x.N s (2 * x.U + 1) x.X⟩

/-- Instance number s has a zero triangle. -/
def Hit (x : VecInst) (t s : ℕ) : Prop :=
  (triOf t (inst x 0 t s).AB (inst x 0 t s).BC (inst x 0 t s).AC).HasZeroTriangle

/-- The local variables in round s. -/
abbrev locals (x : VecInst) (fr t s : ℕ) (found res : ℤ) : List ℤ :=
  [x.N, x.U, x.a, fr, t, s, found, res, (t * t : ℕ), 2 * x.U + 1]

variable {P R : Program} {pET pSqrt pFill : ℕ} {T : ℕ → ℕ → ℕ} {r : ℕ → ℕ → Need} {lim : Limits}
  {d : ℕ} {x : VecInst} {μ μ' : ℕ → ℤ} {fr t s : ℕ}

/-- There is at least one vertex per part. -/
private theorem Ready.one_le (H : Ready lim r d x μ fr t) : 1 ≤ t :=
  Nat.pos_of_ne_zero fun h => by simpa [h] using H.lenLt

/-- The numbers of the input are bounded by 2U + 1. -/
private theorem Ready.input_le (H : Ready lim r d x μ fr t) : AbsLe x.X ((2 * x.U + 1 : ℕ) : ℤ) :=
  fun e he => (H.pre.le e he).trans (by push_cast; omega)

/-- The filler is bounded by 2U + 1. -/
private theorem abs_filler_le (x : VecInst) : |2 * (x.U : ℤ) + 1| ≤ ((2 * x.U + 1 : ℕ) : ℤ) := by
  rw [abs_of_nonneg (by positivity)]
  push_cast
  exact le_rfl

/-- convFill can be called in every round. -/
private theorem fill_ctx (H : Ready lim r d x μ fr t) (hk : Kept μ μ' fr) (hs : s < 2 * t) :
    ConvFill.Ctx lim μ' (fillArgs x fr t s) (2 * x.U + 1) where
  side := H.one_le
  addr := H.addr
  input := H.pre.seg.of_sameOn hk fun i hi => by have := H.pre.below; have := H.pre.len; omega
  len := H.pre.len
  belowAB := H.pre.below
  belowBC := le_rfl
  belowAC := by simp only [fillArgs]; omega
  space := by have := H.cells; simp only [fillArgs]; omega
  inputLe := H.input_le
  fillerLe := abs_filler_le x
  valueLe := by have := H.word; have := mul_self_nonneg (t : ℤ); push_cast; omega
  indexLe := by have := H.word; simp only [fillArgs]; push_cast; omega

/-- After convFill the instance lies in the memory. -/
private theorem inst_pre {μ₁ : ℕ → ℤ} (H : Ready lim r d x μ fr t)
    (hpost : ConvFill.Post (fillArgs x fr t s) μ' μ₁) :
    (inst x fr t s).Pre μ₁ (fr + 3 * (t * t)) where
  n_pos := H.one_le
  U_pos := by simp [inst]
  lenAB := by simp [inst]
  lenBC := by simp [inst]
  lenAC := by simp [inst]
  segAB := hpost.segAB
  segBC := hpost.segBC
  segAC := hpost.segAC
  leAB := abs_convAB_le H.input_le (abs_filler_le x)
  leBC := abs_convBC_le H.input_le (abs_filler_le x)
  leAC := abs_convAC_le H.input_le (abs_filler_le x)
  belowAB := by simp only [inst]; omega
  belowBC := by simp only [inst]; omega
  belowAC := by simp only [inst]; omega

/-- The limits allow for the solver, after the three matrices and one level of calls down. -/
private theorem solver_ok (H : Ready lim r d x μ fr t) :
    (r t (2 * x.U + 1)).Ok lim (fr + 3 * (t * t)) (d + 1) where
  word := by have := H.word; have := mul_self_nonneg (t : ℤ); omega
  cells := by have := H.cells; omega
  space := H.addr
  depth := by have := H.depth; omega

/-- **One round**: if Found says whether one of the instances before s has a zero triangle, then
afterwards it says so of the instances up to s.  No cell below the free pointer changes. -/
private theorem round_spec (C : Ctx P R pET pSqrt pFill T r) (H : Ready lim r d x μ fr t)
    (hk : Kept μ μ' fr) (hs : s < 2 * t) (res : ℤ) :
    Ends lim (P ++ R) d (c3Round pET pFill)
      ⟨frame (locals x fr t s (flag (∃ s' < s, Hit x t s')) res), μ'⟩ (c3RoundTime T t x.U)
      fun σ' => ∃ (res' : ℤ) (μ'' : ℕ → ℤ),
        σ' = ⟨frame (locals x fr t s (flag (∃ s' < s + 1, Hit x t s')) res'), μ''⟩ ∧
          Kept μ μ'' fr := by
  obtain ⟨hword, hcells, haddr, hdepth⟩ := And.intro H.word (And.intro H.cells
    (And.intro H.addr H.depth))
  have harea := mul_self_nonneg (t : ℤ)
  unfold c3Round c3RoundTime
  -- Answer := convFill(t, N, s, 2U + 1, x, fr, fr + t², fr + 2t²)
  refine Ends.callToThen (T' := convFillTime t) (convFill_meets C.fill (fill_ctx H hk hs)) ?_
    (by light_side [fillArgs])
  rintro - μ₁ hpost
  -- Answer := et(t, 2U + 1, fr, fr + t², fr + 2t², fr + 3t²)
  refine Ends.callToThen (T' := T t (2 * x.U + 1)) (C.sol.meets R (inst x fr t s) (fr + 3 * (t * t))
    (inst_pre H hpost) (solver_ok H)) ?_ (by light_side [etTask, inst])
  rintro res' μ₂ ⟨hres, hk₂⟩
  replace hres : res' = flag (Hit x t s) := hres
  -- both calls write only from the free pointer on
  have hkept : Kept μ μ₂ fr := (hk.then hpost.same fun b hb => ⟨hb, Or.inl hb⟩).then hk₂
    fun b hb => ⟨hb, by omega⟩
  -- if Answer = 1
  refine Ends.iteLast (fun hyes => ?_) (fun hno => ?_)
  · -- Found := 1
    have hit : Hit x t s := flag_eq_one_iff.1 (by simpa [hres] using hyes)
    exact Ends.setTo 1
      ⟨res', μ₂, by rw [flag_of (Nat.exists_lt_succ_right.2 (Or.inr hit))]; rfl, hkept⟩
  · have miss : ¬ Hit x t s := fun hit => hno (by simp [hres, flag_of hit])
    exact Ends.skip
      ⟨res', μ₂, by rw [flag_congr (Nat.exists_lt_succ_right.trans (or_iff_left miss))]; rfl, hkept⟩

/-! ## The host -/

/-- The invariant of the loop: before round s, Found says whether one of the instances before s has
a zero triangle, and no cell below the free pointer has changed. -/
def LoopInv (x : VecInst) (μ : ℕ → ℤ) (fr t s : ℕ) (σ : State) : Prop :=
  ∃ (res : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame (locals x fr t s (flag (∃ s' < s, Hit x t s')) res), μ'⟩ ∧ Kept μ μ' fr

/-- The need of the host allows for the rounds. -/
private theorem ready (hpre : x.Pre μ fr) (hok : (c3Need r x.N x.U).Ok lim fr d) :
    Ready lim r d x μ fr (Nat.sqrt x.N + 1) where
  pre := hpre
  lenLt := Nat.lt_succ_sqrt x.N
  word := by have := hok.word; simp only [c3Need] at this; push_cast at this ⊢; omega
  cells := hok.cells
  addr := hok.space
  depth := hok.depth

end ConvHost

open ConvHost in
/-- **The host is correct**, in every program that begins with the solver's and contains the two
helpers. -/
private theorem c3_spec {P R : Program} {pET pSqrt pFill : ℕ} {T : ℕ → ℕ → ℕ} {r : ℕ → ℕ → Need}
    (C : Ctx P R pET pSqrt pFill T r) {lim : Limits} {d : ℕ} {x : VecInst} {μ : ℕ → ℤ} {fr : ℕ}
    (hpre : x.Pre μ fr) (hok : (c3Need r x.N x.U).Ok lim fr d) :
    Ends lim (P ++ R) d (c3Body pET pSqrt pFill) ⟨frame [(x.N : ℤ), x.U, x.a, fr], μ⟩
      (c3Time T x.N x.U) fun σ' =>
        σ'.loc 0 = flag (Convolution3SUM (vecOf x.N x.X)) ∧ Kept μ σ'.mem fr := by
  have H := ready hpre hok
  unfold c3Time
  have hroot : Nat.sqrt x.N ≤ x.N := Nat.sqrt_le_self _
  obtain ⟨t, ht⟩ : ∃ t, t = Nat.sqrt x.N + 1 := ⟨_, rfl⟩
  rw [← ht] at H ⊢
  obtain ⟨hword, hdepth⟩ := And.intro H.word H.depth
  have harea := mul_self_nonneg (t : ℤ)
  unfold c3Body
  -- Side := sqrt(N)
  light_call (sqrt_meets (K := x.N) C.sqrt μ (by push_cast; omega)) with _ μ₀ ⟨rfl, hμ⟩
  obtain rfl := hμ.symm
  -- Side := Side + 1; Area := Side * Side; Filler := 2 * Bound + 1; Found := 0
  light_set t
  light_set (t * t : ℕ)
  light_set (2 * (x.U : ℤ) + 1)
  light_set 0
  -- for Inst < 2 * Side
  refine Ends.next _ (Ends.for (LoopInv x μ fr t) (2 * t) (c3RoundTime T t x.U)
    ?start ?round ?done ?bound (hT := le_rfl))
  case start =>
    exact ⟨0, μ, by simp [update_frame_setLocal, locals, flag_of_not], SameOn.refl⟩
  case round =>
    rintro s _ hs - ⟨res, μ', rfl, hk⟩
    refine (round_spec C H hk hs res).mono le_rfl ?_
    rintro _ ⟨res', μ'', rfl, hk'⟩
    exact ⟨rfl, res', μ'', by simp [update_frame_setLocal, locals], hk'⟩
  case done =>
    rintro _ - ⟨res, μ', rfl, hk⟩
    -- Len := Found: the result
    exact Ends.setTo (flag (∃ s' < 2 * t, Hit x t s'))
      ⟨flag_congr (convolution3SUM_vecOf_iff hpre.N_pos H.lenLt (by positivity) hpre.le).symm, hk⟩
  case bound =>
    rintro s _ - - ⟨res, μ', rfl, -⟩
    exact ⟨by light_side, by simp⟩

/-! ## The need is polynomially bounded -/

/-- The need of the host is polynomially bounded if the need of the solver is. -/
private theorem polyNeed_c3Need {r : ℕ → ℕ → Need} (hr : PolyNeed r) : PolyNeed (c3Need r) := by
  unfold c3Need
  poly_need [hr.word, hr.cells, hr.depth]

/-- **Convolution-3SUM from Exact Triangle**: the host makes a solver of Convolution-3SUM from every
solver of Exact Triangle. -/
theorem isHost_c3 : IsHost etTask c3Task c3Time c3Need := by
  refine ⟨fun P p T r hsol => ?_, fun r hr => polyNeed_c3Need hr⟩
  refine ⟨[sqrtBody, convFillBody, c3Body p P.length (P.length + 1)], P.length + 2,
    c3Body p P.length (P.length + 1), by simp, ?_⟩
  intro R lim d x μ fr hpre hok
  rw [List.append_assoc]
  exact c3_spec ⟨hsol, by simp, by simp⟩ hpre hok

end Light.Sec3

end
end

section

/-!
# Convolution-3SUM from Exact Triangle: the claim

Theorem 21(a), after [VW13, Theorem 4.3].  The arithmetic that turns the
host `isHost_c3` into the transfer of running times: if Exact Triangle is solved in time T, then
Convolution-3SUM on N numbers of absolute value at most u is solved in time
O(N^{3/2}) (1 + log u) + 2 (⌊√N⌋ + 1) T(⌊√N⌋ + 1, 3u) (`c3_solvedIn_explicit`,
`claim_VW13_Theorem_4_3`).

The host's own work is a cubic polynomial in ⌊√N⌋ (`exists_c3Own_le`), and the instances have
⌊√N⌋ + 1 ≤ 2 √N vertices per part (`natSqrt_succ_le`).
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp

/-- `⌊√N⌋ + 1 ≤ 2 N^{1/2}` for `N ≥ 1`. -/
theorem natSqrt_succ_le {N : ℕ} (hN : 1 ≤ N) :
    ((Nat.sqrt N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow]
  have hfloor : ((Nat.sqrt N : ℕ) : ℝ) ≤ Real.sqrt N := Real.nat_sqrt_le_real_sqrt
  have hone : (1 : ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.2 (by exact_mod_cast hN)
  push_cast
  linarith

/-- `⌊√N⌋ + 1 = O(N^{1/2})`. -/
private theorem isBigOPow_natSqrt_succ :
    IsBigOPow (fun N : ℕ => ((Nat.sqrt N + 1 : ℕ) : ℝ)) (1 / 2) := by
  refine Asymptotics.IsBigO.of_bound 2 ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact natSqrt_succ_le hN

/-- The host's own work: its time over a solver that takes no time. -/
def c3Own (N : ℕ) : ℕ := c3Time (fun _ _ => 0) N 0

/-- The time of the host is its own work and 2 (⌊√N⌋ + 1) runs of the solver. -/
theorem c3Time_eq (T : ℕ → ℕ → ℕ) (N U : ℕ) :
    c3Time T N U = c3Own N + 2 * (Nat.sqrt N + 1) * T (Nat.sqrt N + 1) (2 * U + 1) := by
  unfold c3Own c3Time c3RoundTime
  ring

/-- The host's own work is a cubic polynomial in ⌊√N⌋, so it is O(N^{3/2}). -/
theorem exists_c3Own_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → (c3Own N : ℝ) ≤ C * (N : ℝ) ^ (3 / 2 : ℝ) := by
  -- powers of 2 √N
  let s : Scale ℕ (Fin 1) := .ofBases (1 ≤ ·) (fun _ N => 2 * (N : ℝ) ^ (1 / 2 : ℝ)) fun _ N hN =>
    le_trans (by exact_mod_cast Nat.le_add_left 1 (Nat.sqrt N)) (natSqrt_succ_le hN)
  have hside : s.SoftO (fun N => Nat.sqrt N + 1) _ := .of_le_base 0 fun _ hN => natSqrt_succ_le hN
  have hown : s.SoftO c3Own ![3] := by
    unfold c3Own c3Time c3RoundTime convFillTime
    growth [hside, hside.of_le fun N _ => Nat.le_succ (Nat.sqrt N)]
  obtain ⟨C, hC, hle⟩ := hown.dominated fun _ _ => rfl
  refine ⟨C * 8, by positivity, fun N hN => (hle N hN).trans_eq ?_⟩
  have hpow : ((N : ℝ) ^ (1 / 2 : ℝ)) ^ 3 = (N : ℝ) ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul N.cast_nonneg]
    norm_num
  simp only [Scale.mon, s, Scale.ofBases, Fin.prod_univ_one, Matrix.cons_val_zero, mul_pow, hpow]
  ring

/-- Convolution-3SUM from Exact Triangle, with the explicit bound, where C is the constant of the
host's own work.  The weights of the instances are bounded by 2U + 1 ≤ 3u, because 1 ≤ U ≤ u.  The
factor 1 + log u is not needed here; it is the form in which the claim is stated. -/
theorem c3_solvedIn_explicit {C : ℝ} (hC : 0 ≤ C)
    (hown : ∀ N : ℕ, 1 ≤ N → (c3Own N : ℝ) ≤ C * (N : ℝ) ^ (3 / 2 : ℝ)) {T : ℕ → ℝ → ℝ}
    (hT : SolvedIn etTask T) :
    SolvedIn c3Task fun N u => C * (N : ℝ) ^ (3 / 2 : ℝ) * (1 + logU u) +
      2 * ((Nat.sqrt N + 1 : ℕ) : ℝ) * T (Nat.sqrt N + 1) (3 * u) := by
  refine isHost_c3.solvedIn hT fun Tn hTn N U u hN hU hu => ?_
  have hU' : (1 : ℝ) ≤ U := by exact_mod_cast hU
  have hsolver : (Tn (Nat.sqrt N + 1) (2 * U + 1) : ℝ) ≤ T (Nat.sqrt N + 1) (3 * u) :=
    hTn _ _ _ (by omega) (by omega) (by push_cast; linarith)
  have hlog : 0 ≤ logU u := Real.log_nonneg (le_trans (by norm_num) (le_max_right u 2))
  rw [c3Time_eq]
  push_cast
  -- the host's own work, and 2 (⌊√N⌋ + 1) runs of the solver
  exact add_le_add ((hown N hN).trans (le_mul_of_one_le_right (by positivity) (by linarith)))
    (mul_le_mul_of_nonneg_left hsolver (by positivity))

/-- [VW13, Theorem 4.3] for programs of the light language: Convolution-3SUM from Exact Triangle. -/
theorem claim_VW13_Theorem_4_3 : Claim.VW13_Theorem_4_3 lightModel :=
  let ⟨C, hC, hown⟩ := exists_c3Own_le
  ⟨3, fun N => C * (N : ℝ) ^ (3 / 2 : ℝ), fun N => 2 * ((Nat.sqrt N + 1 : ℕ) : ℝ),
    fun N => Nat.sqrt N + 1, by norm_num,
    IsBigOPow.isPowLittleO (Asymptotics.isBigO_const_mul_self _ _ _),
    isBigOPow_natSqrt_succ.const_mul_left 2, isBigOPow_natSqrt_succ, fun N _ => Nat.le_add_left 1 _,
    fun _ hT => c3_solvedIn_explicit hC hown hT⟩

end Light.Sec3

end
end

section

-- proof-shrink (lincert + CSE)

@[expose] public section

set_option lincert true
set_option cse true

namespace APSPResearch



























/-- Process the doubled denominators from largest to smallest. With
`x < d * 2^k`, the quotient needs at most `k` binary digits. -/
def wordDivisionScan (d : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, x => (0, x)
  | k+1, x =>
    let (q,r) := wordDivisionScan (2*d) k x
    if d ≤ r then (2*q+1, r-d) else (2*q, r)

theorem wordDivisionScan_spec (d k x : ℕ) (hx : x < d * 2^k) :
    let (q,r) := wordDivisionScan d k x
    x = d*q+r ∧ r < d := by
  induction k generalizing d with
  | zero => simpa [wordDivisionScan] using hx
  | succ k ih =>
    have h : x < (2*d) * 2^k := by
      rw [pow_succ] at hx
      simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hx
    have hs := ih (2*d) h
    cases he : wordDivisionScan (2*d) k x with
    | mk q r =>
      rw [he] at hs
      obtain ⟨heq, hr⟩ := hs
      by_cases hrd : d ≤ r
      · have hh : d*(2*q+1) = (2*d)*q+d := by ring
        simp only [wordDivisionScan, he, hrd, ite_true]
        rw [hh]
        have hsum := Nat.sub_add_cancel hrd
        omega
      · have hh : d*(2*q) = (2*d)*q := by ring
        simp only [wordDivisionScan, he, hrd, ite_false, hh]
        exact ⟨heq, Nat.lt_of_not_ge hrd⟩

theorem wordDivisionScan_quotient (d k x : ℕ) (hx : x < d * 2^k) :
    (wordDivisionScan d k x).1 = x / d := by
  have hd : 0 < d := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hx
  have hs := wordDivisionScan_spec d k x hx
  cases he : wordDivisionScan d k x with
  | mk q r =>
    rw [he] at hs
    obtain ⟨heq, hr⟩ := hs
    change q = x / d
    apply Nat.le_antisymm
    · apply (Nat.le_div_iff_mul_le hd).mpr
      rw [Nat.mul_comm q d]
      omega
    · apply Nat.lt_succ_iff.mp
      apply (Nat.div_lt_iff_lt_mul hd).mpr
      rw [Nat.succ_mul, Nat.mul_comm q d]
      omega




/-- Decode an exactly divisible signed value by scanning its magnitude
and restoring the sign. -/
def wordExactDivision (d k : ℕ) (x : ℤ) : ℤ :=
  let q := ((wordDivisionScan d k x.natAbs).1 : ℤ)
  if x < 0 then -q else q

theorem wordExactDivision_mul (d k : ℕ) (y : ℤ) (hd : 0 < d) (hy : y.natAbs < 2^k) :
    wordExactDivision d k ((d : ℤ) * y) = y := by
  have hmag : ((d : ℤ) * y).natAbs = d * y.natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  have hq := wordDivisionScan_quotient d k ((d : ℤ) * y).natAbs
    (hmag ▸ Nat.mul_lt_mul_of_pos_left hy hd)
  have hquot : ((d : ℤ) * y).natAbs / d = y.natAbs := by
    rw [hmag, Nat.mul_comm, Nat.mul_div_cancel _ hd]
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  have hs : (d : ℤ) * y < 0 ↔ y < 0 := by
    simpa using (mul_lt_mul_iff_right₀ hd' : (d : ℤ) * y < (d : ℤ) * 0 ↔ y < 0)
  unfold wordExactDivision
  simp only [hq, hquot, hs, Int.natCast_natAbs]
  by_cases h : y < 0
  · simp [h, abs_of_neg h]
  · simp [h, abs_of_nonneg (le_of_not_gt h)]



def wordDivisionLoopNext {w : ℕ} (m : ℤ → BitVec w) : ℤ → BitVec w :=
  let d := m (m 7).toInt
  let r := m 1 - d
  let skip := r.toInt < 0
  fun x =>
    if x = 6 then m 6 + m 4 else if x = 7 then m 7 + m 4
    else if x = 1 ∧ ¬ skip then r + m 5
    else if x = 0 then if skip then m 0 + m 0 else (m 0 + m 0) + m 4
    else if x = 3 then r else if x = 2 then d else m x




theorem wordDivisionLoop_registers {w : ℕ} (m : ℤ → BitVec w)
    (table : ℤ) (n i : ℕ)
    (h₁ : m 4 = BitVec.ofInt w 1) (h₀ : m 5 = 0)
    (hc : m 6 = BitVec.ofInt w (-(n : ℤ))) (hp : m 7 = BitVec.ofInt w table) :
    let s := (wordDivisionLoopNext^[i]) m
    s 4 = m 4 ∧ s 5 = 0 ∧ s 6 = BitVec.ofInt w ((i : ℤ)-n) ∧
      s 7 = BitVec.ofInt w (table+i) ∧ (∀ address, (address < 0 ∨ 8 ≤ address) → s address = m address) := by
  induction i with
  | zero =>
    simp only [Function.iterate_zero_apply, Nat.cast_zero, zero_sub, add_zero]
    exact ⟨trivial, h₀, hc, hp, fun _ _ => trivial⟩
  | succ i ih =>
    obtain ⟨h₄,h₅,h₆,h₇,ht⟩ := ih
    simp only [Function.iterate_succ_apply']
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [wordDivisionLoopNext] using h₄
    · simpa [wordDivisionLoopNext] using h₅
    · simp only [wordDivisionLoopNext, Int.reduceEq, ite_true, h₆, h₄, h₁,
        ← BitVec.ofInt_add, Nat.cast_succ]
      congr 1
      ring
    · simp only [wordDivisionLoopNext, Int.reduceEq, ite_false, ite_true, h₇, h₄, h₁,
        ← BitVec.ofInt_add, Nat.cast_succ, add_assoc]
    · intro address ha
      simpa [wordDivisionLoopNext, show address ≠ 6 by omega, show address ≠ 7 by omega,
        show address ≠ 1 by omega, show address ≠ 0 by omega,
        show address ≠ 3 by omega, show address ≠ 2 by omega] using ht address ha

private theorem wordDivisionLoop_guards {w : ℕ} (m : ℤ → BitVec w)
    (table : ℤ) (n : ℕ) (hw : 0 < w)
    (h₁ : m 4 = BitVec.ofInt w 1) (h₀ : m 5 = 0)
    (hc : m 6 = BitVec.ofInt w (-(n : ℤ))) (hp : m 7 = BitVec.ofInt w table)
    (hj : (m 8).toInt < 0) (hn : (n : ℤ) ≤ (2 : ℤ)^(w-1)) :
    (∀ i < n, let s := (wordDivisionLoopNext^[i]) m
      (s 6).toInt < 0 ∧ (s 8).toInt < 0) ∧
    (0 ≤ ((wordDivisionLoopNext^[n]) m 6).toInt ∧
      ((wordDivisionLoopNext^[n]) m 8).toInt < 0) := by
  have hpos : (0 : ℤ) < 2^(w-1) := by positivity
  constructor
  · intro i hi
    obtain ⟨_,_,h₆,_,ht⟩ := wordDivisionLoop_registers m table n i h₁ h₀ hc hp
    have hi' : (i : ℤ) < n := by exact_mod_cast hi
    dsimp only
    rw [h₆, ht 8 (by decide), BitVec.toInt_ofInt_eq_self hw
      (by have := hn; omega : -(2 : ℤ)^(w-1) ≤ (i : ℤ)-n) (by omega)]
    exact ⟨by omega,hj⟩
  · obtain ⟨_,_,h₆,_,ht⟩ := wordDivisionLoop_registers m table n n h₁ h₀ hc hp
    rw [h₆, sub_self, BitVec.toInt_ofInt_eq_self hw (by omega) hpos, ht 8 (by decide)]
    exact ⟨le_rfl, hj⟩


/-- Order the denominators exactly as the RAM reads them. -/
def wordDivisionTable (d : ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 => wordDivisionTable (2*d) k ++ [d]

theorem wordDivisionTable_fold (d k x : ℕ) :
    (wordDivisionTable d k).foldl (fun (q,r) e =>
      if e ≤ r then (2*q+1,r-e) else (2*q,r)) (0,x) = wordDivisionScan d k x := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
    simp only [wordDivisionTable, List.foldl_append, ih, List.foldl_cons, List.foldl_nil,
      wordDivisionScan]

def divisionDigit (s : ℕ × ℕ) (d : ℕ) : ℕ × ℕ :=
  if d ≤ s.2 then (2*s.1+1,s.2-d) else (2*s.1,s.2)

private theorem divisionFold_remainder_le (ds : List ℕ) (s : ℕ × ℕ) :
    (ds.foldl divisionDigit s).2 ≤ s.2 := by
  induction ds generalizing s with
  | nil => exact le_rfl
  | cons d ds ih =>
    refine (ih (divisionDigit s d)).trans ?_
    unfold divisionDigit
    split <;> simp

private theorem wordDivisionLoopNext_digit {w : ℕ} (m : ℤ → BitVec w)
    (q r d : ℕ) (hw : 0 < w)
    (hq : m 0 = BitVec.ofInt w q) (hr : m 1 = BitVec.ofInt w r)
    (hd : m (m 7).toInt = BitVec.ofInt w d)
    (h₁ : m 4 = BitVec.ofInt w 1) (h₀ : m 5 = 0)
    (hrange : (r : ℤ) < (2 : ℤ)^(w-1)) (hdrange : (d : ℤ) < (2 : ℤ)^(w-1)) :
    wordDivisionLoopNext m 0 = BitVec.ofInt w (divisionDigit (q,r) d).1 ∧
      wordDivisionLoopNext m 1 = BitVec.ofInt w (divisionDigit (q,r) d).2 := by
  have hsub : m 1 - m (m 7).toInt = BitVec.ofInt w ((r : ℤ)-d) := by
    rw [hr, hd, BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add, sub_eq_add_neg]
  have htest : (m 1 - m (m 7).toInt).toInt = (r : ℤ)-d := by
    rw [hsub, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
  have hdouble : m 0 + m 0 = BitVec.ofInt w ((2*q : ℕ) : ℤ) := by
    rw [hq, ← BitVec.ofInt_add]
    congr 1
    push_cast
    ring
  by_cases h : d ≤ r
  · have ht : ¬ (m 1 - m (m 7).toInt).toInt < 0 := by rw [htest]; omega
    have hnew : m 1 - m (m 7).toInt = BitVec.ofInt w ((r-d : ℕ) : ℤ) := by
      rw [hsub, Nat.cast_sub h]
    constructor
    · simp only [wordDivisionLoopNext, divisionDigit, h, ht,
        Int.reduceEq, ite_false, ite_true, false_and, hdouble, h₁, ← BitVec.ofInt_add]
      norm_cast
    · simp only [wordDivisionLoopNext, divisionDigit, h, Int.reduceEq, ite_false,
        ite_true, true_and]
      simp only [ht, not_false_eq_true, ite_true]
      simpa [h₀] using hnew
  · have ht : (m 1 - m (m 7).toInt).toInt < 0 := by rw [htest]; omega
    simp only [wordDivisionLoopNext, divisionDigit, h, Int.reduceEq, ite_false,
      ite_true, true_and, false_and]
    simp only [ht, not_true_eq_false, ite_true, ite_false]
    exact ⟨hdouble, hr⟩

theorem wordDivisionLoop_prefix {w : ℕ} (m : ℤ → BitVec w)
    (table : ℤ) (ds : List ℕ) (x i : ℕ) (hw : 0 < w)
    (hq : m 0 = BitVec.ofInt w 0) (hr : m 1 = BitVec.ofInt w x)
    (h₁ : m 4 = BitVec.ofInt w 1) (h₀ : m 5 = 0)
    (hc : m 6 = BitVec.ofInt w (-(ds.length : ℤ))) (hp : m 7 = BitVec.ofInt w table)
    (ha : 8 ≤ table) (ha' : table+ds.length < (2 : ℤ)^(w-1))
    (hx : (x : ℤ) < (2 : ℤ)^(w-1))
    (ht : ∀ j (hj : j < ds.length), m (table+j) = BitVec.ofInt w ds[j])
    (hd : ∀ e ∈ ds, (e : ℤ) < (2 : ℤ)^(w-1)) (hi : i ≤ ds.length) :
    let s := (wordDivisionLoopNext^[i]) m
    let qr := (ds.take i).foldl divisionDigit (0,x)
    s 0 = BitVec.ofInt w qr.1 ∧ s 1 = BitVec.ofInt w qr.2 := by
  induction i with
  | zero => simpa using And.intro hq hr
  | succ i ih =>
    have hi' : i < ds.length := by omega
    let qr := (ds.take i).foldl divisionDigit (0,x)
    let s := (wordDivisionLoopNext^[i]) m
    obtain ⟨hq',hr'⟩ := ih hi'.le
    obtain ⟨h₄,h₅,_,h₇,hm⟩ := wordDivisionLoop_registers m table ds.length i h₁ h₀ hc hp
    have hiZ : (i : ℤ) < ds.length := by exact_mod_cast hi'
    have hload : s (s 7).toInt = BitVec.ofInt w ds[i] := by
      change s ((wordDivisionLoopNext^[i]) m 7).toInt = _
      rw [h₇, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
      exact (hm (table+i) (by omega)).trans (ht i hi')
    have hrange : (qr.2 : ℤ) < (2 : ℤ)^(w-1) :=
      (by exact_mod_cast divisionFold_remainder_le (ds.take i) (0,x) :
        (qr.2 : ℤ) ≤ x).trans_lt hx
    simp only [Function.iterate_succ_apply', List.take_succ_eq_append_getElem hi',
      List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact wordDivisionLoopNext_digit s qr.1 qr.2 ds[i] hw hq' hr' hload
      (h₄.trans h₁) h₅ hrange (hd _ (List.getElem_mem hi'))

theorem wordDivisionTable_length (d n : ℕ) : (wordDivisionTable d n).length = n := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih => simp [wordDivisionTable, ih]

private theorem wordDivisionLoop_scan_result {w : ℕ} (m : ℤ → BitVec w)
    (table : ℤ) (d n x : ℕ) (hw : 0 < w)
    (hq : m 0 = BitVec.ofInt w 0) (hr : m 1 = BitVec.ofInt w x)
    (h₁ : m 4 = BitVec.ofInt w 1) (h₀ : m 5 = 0)
    (hc : m 6 = BitVec.ofInt w (-(n : ℤ))) (hp : m 7 = BitVec.ofInt w table)
    (ha : 8 ≤ table) (ha' : table+n < (2 : ℤ)^(w-1))
    (hx : (x : ℤ) < (2 : ℤ)^(w-1))
    (ht : ∀ j (hj : j < (wordDivisionTable d n).length),
      m (table+j) = BitVec.ofInt w (wordDivisionTable d n)[j])
    (hd : ∀ e ∈ wordDivisionTable d n, (e : ℤ) < (2 : ℤ)^(w-1)) :
    let result := (wordDivisionLoopNext^[n]) m
    result 0 = BitVec.ofInt w (wordDivisionScan d n x).1 ∧
      result 1 = BitVec.ofInt w (wordDivisionScan d n x).2 := by
  let ds := wordDivisionTable d n
  have hlen : ds.length = n := wordDivisionTable_length d n
  have h := wordDivisionLoop_prefix m table ds x ds.length hw hq hr h₁ h₀
    (by simpa only [hlen] using hc) hp ha (by simpa only [hlen] using ha')
    hx ht hd le_rfl
  dsimp only at h
  rw [List.take_length] at h
  have hfold : ds.foldl divisionDigit (0,x) = wordDivisionScan d n x :=
    wordDivisionTable_fold d n x
  rw [hfold, hlen] at h
  exact h



def wordDivisionBuildNext {w : ℕ} (m : ℤ → BitVec w) : ℤ → BitVec w :=
  fun x => if x = 6 then m 6 + m 4 else if x = 7 then m 7 - m 4
    else if x = 2 then m 2 + m 2 else if x = (m 7).toInt then m 2 else m x



set_option backward.isDefEq.respectTransparency false in
theorem wordDivisionTable_get (d n i : ℕ) (hi : i < (wordDivisionTable d n).length) :
    (wordDivisionTable d n)[i] = d * 2^(n-1-i) := by
  induction n generalizing d i with
  | zero => simp [wordDivisionTable] at hi
  | succ n ih =>
    have hin : i < n+1 := by simpa only [wordDivisionTable_length] using hi
    by_cases h : i < n
    · change (wordDivisionTable (2*d) n ++ [d])[i] = _
      have hl : i < (wordDivisionTable (2*d) n).length := by simpa [wordDivisionTable_length] using h
      rw [List.getElem_append_left hl, ih]
      rw [show n+1-1-i = (n-1-i)+1 by omega, pow_succ]
      ring
    · have he : i = n := by omega
      subst i
      simp [wordDivisionTable, List.getElem_append_right, wordDivisionTable_length]

theorem wordDivisionBuild_prefix {w : ℕ} (m : ℤ → BitVec w)
    (last : ℤ) (d n i : ℕ) (hw : 0 < w)
    (hd : m 2 = BitVec.ofInt w d) (h₁ : m 4 = BitVec.ofInt w 1)
    (hc : m 6 = BitVec.ofInt w (-(n : ℤ))) (hp : m 7 = BitVec.ofInt w last)
    (hlo : 8 ≤ last-n) (hhi : last < (2 : ℤ)^(w-1)) (hi : i ≤ n) :
    let s := (wordDivisionBuildNext^[i]) m
    s 2 = BitVec.ofInt w ((d * 2^i : ℕ) : ℤ) ∧ s 4 = m 4 ∧
      s 6 = BitVec.ofInt w ((i : ℤ)-n) ∧ s 7 = BitVec.ofInt w (last-i) ∧
      s 8 = m 8 ∧ (∀ j < i, s (last-j) = BitVec.ofInt w ((d * 2^j : ℕ) : ℤ)) := by
  induction i with
  | zero =>
    simp [hd, hc, hp]
  | succ i ih =>
    obtain ⟨h₂,h₄,h₆,h₇,h₈,ht⟩ := ih (by omega)
    let s := (wordDivisionBuildNext^[i]) m
    change s 2 = _ at h₂
    change s 4 = _ at h₄
    change s 6 = _ at h₆
    change s 7 = _ at h₇
    change s 8 = _ at h₈
    change ∀ j < i, s (last-j) = _ at ht
    have hiZ : (i : ℤ) < n := by exact_mod_cast (show i < n by omega)
    have hh : (0 : ℤ) < 2^(w-1) := by positivity
    have hp' : (s 7).toInt = last-i := by
      rw [h₇, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
    have h₂' : s 2 + s 2 = BitVec.ofInt w ((d * 2^(i+1) : ℕ) : ℤ) := by
      rw [h₂, ← BitVec.ofInt_add]
      congr 1
      push_cast
      rw [pow_succ]
      ring
    have inc (a : ℤ) : BitVec.ofInt w a + BitVec.ofInt w 1 = BitVec.ofInt w (a+1) :=
      (BitVec.ofInt_add _ _).symm
    have dec (a : ℤ) : BitVec.ofInt w a - BitVec.ofInt w 1 = BitVec.ofInt w (a-1) := by
      rw [BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add, sub_eq_add_neg]
    rw [Function.iterate_succ_apply']
    change wordDivisionBuildNext s 2 = _ ∧ wordDivisionBuildNext s 4 = _ ∧
      wordDivisionBuildNext s 6 = _ ∧ wordDivisionBuildNext s 7 = _ ∧
      wordDivisionBuildNext s 8 = _ ∧ ∀ j < i+1, wordDivisionBuildNext s (last-j) = _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [wordDivisionBuildNext] using h₂'
    · simpa [wordDivisionBuildNext, hp', show (4 : ℤ) ≠ last-i by omega] using h₄
    · simp only [wordDivisionBuildNext, Int.reduceEq, ite_true, h₆, h₄, h₁, inc, Nat.cast_succ]
      congr 1
      ring
    · simp only [wordDivisionBuildNext, Int.reduceEq, ite_false, ite_true,
        h₇, h₄, h₁, dec, Nat.cast_succ]
      congr 1
      ring
    · simpa [wordDivisionBuildNext, hp', show (8 : ℤ) ≠ last-i by omega] using h₈
    · intro j hj
      have hjZ : (j : ℤ) ≤ i := by exact_mod_cast (show j ≤ i by omega)
      have ha : 9 ≤ last-(j : ℤ) := by omega
      by_cases he : j = i
      · subst j
        simpa [wordDivisionBuildNext, hp', show last-(i : ℤ) ≠ 6 by omega,
          show last-(i : ℤ) ≠ 7 by omega, show last-(i : ℤ) ≠ 2 by omega] using h₂
      · have hne : (j : ℤ) ≠ i := by exact_mod_cast he
        have hold : last-(j : ℤ) ≠ last-(i : ℤ) := by omega
        simpa [wordDivisionBuildNext, hp', hold, show last-(j : ℤ) ≠ 6 by omega,
          show last-(j : ℤ) ≠ 7 by omega, show last-(j : ℤ) ≠ 2 by omega] using ht j (by omega)

/-- Executing the builder produces the exact table expected by the
division scanner in the caller's contiguous memory region. -/
private theorem wordDivisionBuild_table_spec {w : ℕ} (m : ℤ → BitVec w)
    (table : ℤ) (d n : ℕ) (hw : 0 < w)
    (hd : m 2 = BitVec.ofInt w d) (h₁ : m 4 = BitVec.ofInt w 1)
    (hc : m 6 = BitVec.ofInt w (-(n : ℤ)))
    (hp : m 7 = BitVec.ofInt w (table+n-1)) (hj : (m 8).toInt < 0)
    (ha : 9 ≤ table) (ha' : table+n < (2 : ℤ)^(w-1))
    (hn : (n : ℤ) ≤ (2 : ℤ)^(w-1)) :
    (∀ i < n, let s := (wordDivisionBuildNext^[i]) m
      (s 6).toInt < 0 ∧ (s 8).toInt < 0 ∧ 9 ≤ (s 7).toInt) ∧
    (0 ≤ ((wordDivisionBuildNext^[n]) m 6).toInt ∧
      ((wordDivisionBuildNext^[n]) m 8).toInt < 0) ∧
    (∀ j (h : j < (wordDivisionTable d n).length),
      (wordDivisionBuildNext^[n]) m (table+j) = BitVec.ofInt w (wordDivisionTable d n)[j]) := by
  have hpos : (0 : ℤ) < 2^(w-1) := by positivity
  have hinv (i : ℕ) (hi : i ≤ n) :=
    wordDivisionBuild_prefix m (table+n-1) d n i hw hd h₁ hc hp (by omega) (by omega) hi
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨_,_,h₆,h₇,h₈,_⟩ := hinv i hi.le
    have hi' : (i : ℤ) < n := by exact_mod_cast hi
    dsimp only
    rw [h₆, h₇, h₈,
      BitVec.toInt_ofInt_eq_self hw (by have := hn; omega : -(2 : ℤ)^(w-1) ≤ (i : ℤ)-n) (by omega),
      BitVec.toInt_ofInt_eq_self hw (by omega : -(2 : ℤ)^(w-1) ≤ table+n-1-i) (by omega)]
    exact ⟨by omega, hj, by omega⟩
  · obtain ⟨_,_,h₆,_,h₈,_⟩ := hinv n le_rfl
    rw [h₆, sub_self, BitVec.toInt_ofInt_eq_self hw (by omega) hpos, h₈]
    exact ⟨le_rfl, hj⟩
  · intro j h
    obtain ⟨_,_,_,_,_,ht⟩ := hinv n le_rfl
    have hjn : j < n := by simpa only [wordDivisionTable_length] using h
    have hk : n-1-j < n := by omega
    have haddr : table+(n : ℤ)-1-((n-1-j : ℕ) : ℤ) = table+j := by
      rw [Nat.cast_sub (by omega : j ≤ n-1), Nat.cast_sub (by omega : 1 ≤ n)]
      push_cast
      ring
    rw [wordDivisionTable_get d n j h]
    simpa only [haddr] using ht (n-1-j) hk






/-- A relocated table builder returns to the instruction after its body. -/
def wordDivisionBuildBlock (entry : ℕ) : List EndStatement.Instr :=
  [.bltz 6 (entry+2), .bltz 8 (entry+7), .store 7 2, .add 2 2 2, .sub 7 7 4,
    .add 6 6 4, .bltz 8 entry]

theorem wordDivisionBuildBlock_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (n t : ℕ)
    (hstep : ∀ i < n, let s := (wordDivisionBuildNext^[i]) m
      (s 6).toInt < 0 ∧ (s 8).toInt < 0 ∧ 9 ≤ (s 7).toInt)
    (hstop : let s := (wordDivisionBuildNext^[n]) m
      0 ≤ (s 6).toInt ∧ (s 8).toInt < 0) :
    let P := before ++ wordDivisionBuildBlock before.length ++ after
    EndStatement.exec P (t+(6*n+2)) before.length m =
      EndStatement.exec P t (before.length+7) ((wordDivisionBuildNext^[n]) m) := by
  let e := before.length
  let P := before ++ wordDivisionBuildBlock e ++ after
  have lookup (i : ℕ) (hi : i < 7) :
      P.getD (e+i) .reject = (wordDivisionBuildBlock e).getD i .reject := by
    unfold P e
    simp only [List.getD, List.append_assoc, List.getElem?_append_right (by omega :
      before.length ≤ before.length + i), Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by simpa [wordDivisionBuildBlock] using hi)]
  change EndStatement.exec P _ e m = EndStatement.exec P t (e+7) _
  clear_value P
  have l0 : P.getD e .reject = .bltz 6 (e+2) := lookup 0 (by decide)
  have l1 : P.getD (e+1) .reject = .bltz 8 (e+7) := lookup 1 (by decide)
  have l2 : P.getD (e+2) .reject = .store 7 2 := lookup 2 (by decide)
  have l3 : P.getD (e+3) .reject = .add 2 2 2 := lookup 3 (by decide)
  have l4 : P.getD (e+4) .reject = .sub 7 7 4 := lookup 4 (by decide)
  have l5 : P.getD (e+5) .reject = .add 6 6 4 := lookup 5 (by decide)
  have l6 : P.getD (e+6) .reject = .bltz 8 e := lookup 6 (by decide)
  have step (s : ℤ → BitVec w) (fuel : ℕ)
      (hc : (s 6).toInt < 0) (hj : (s 8).toInt < 0) (hp : 9 ≤ (s 7).toInt) :
      EndStatement.exec P (fuel+6) e s =
        EndStatement.exec P fuel e (wordDivisionBuildNext s) := by
    have h₂ : (2 : ℤ) ≠ (s 7).toInt := by omega
    have h₄ : (4 : ℤ) ≠ (s 7).toInt := by omega
    have h₆ : (6 : ℤ) ≠ (s 7).toInt := by omega
    have h₇ : (7 : ℤ) ≠ (s 7).toInt := by omega
    have h₈ : (8 : ℤ) ≠ (s 7).toInt := by omega
    simp only [EndStatement.exec, l0, l2, l3, l4, l5, l6, Int.reduceEq, hc, hj,
      ite_true, ite_false, h₂, h₄, h₆, h₇, h₈]
    rfl
  induction n generalizing m with
  | zero =>
    obtain ⟨hc,hj⟩ := hstop
    simp only [Function.iterate_zero_apply] at hc hj
    simp only [Function.iterate_zero_apply, EndStatement.exec, l0, l1,
      not_lt.mpr hc, ite_false, hj, ite_true]
  | succ n ih =>
    obtain ⟨hc,hj,hp⟩ := hstep 0 (Nat.zero_lt_succ _)
    rw [show t+(6*(n+1)+2) = (t+(6*n+2))+6 by omega,
      step m _ hc hj hp, Function.iterate_succ_apply]
    apply ih
    · intro i hi
      simpa only [Function.iterate_succ_apply] using hstep (i+1) (by omega)
    · simpa only [Function.iterate_succ_apply] using hstop


/-- A relocated scan uses two extra jumps on the zero-digit branch, so
both paths consume ten instructions and the exit consumes two. -/
def wordDivisionLoopBlock (entry : ℕ) : List EndStatement.Instr :=
  [.bltz 6 (entry+2), .bltz 8 (entry+13), .load 2 7, .add 0 0 0, .sub 3 1 2,
    .bltz 3 (entry+11), .add 0 0 4, .add 1 3 5, .add 7 7 4, .add 6 6 4,
    .bltz 8 entry, .bltz 8 (entry+12), .bltz 8 (entry+8)]

theorem wordDivisionLoopBlock_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (n t : ℕ)
    (hstep : ∀ i < n, let s := (wordDivisionLoopNext^[i]) m
      (s 6).toInt < 0 ∧ (s 8).toInt < 0)
    (hstop : let s := (wordDivisionLoopNext^[n]) m
      0 ≤ (s 6).toInt ∧ (s 8).toInt < 0) :
    let P := before ++ wordDivisionLoopBlock before.length ++ after
    EndStatement.exec P (t+(10*n+2)) before.length m =
      EndStatement.exec P t (before.length+13) ((wordDivisionLoopNext^[n]) m) := by
  let e := before.length
  let P := before ++ wordDivisionLoopBlock e ++ after
  have lookup (i : ℕ) (hi : i < 13) :
      P.getD (e+i) .reject = (wordDivisionLoopBlock e).getD i .reject := by
    unfold P e
    simp only [List.getD, List.append_assoc, List.getElem?_append_right (by omega :
      before.length ≤ before.length + i), Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by simpa [wordDivisionLoopBlock] using hi)]
  change EndStatement.exec P _ e m = EndStatement.exec P t (e+13) _
  clear_value P
  have l0 : P.getD e .reject = .bltz 6 (e+2) := lookup 0 (by decide)
  have l1 : P.getD (e+1) .reject = .bltz 8 (e+13) := lookup 1 (by decide)
  have l2 : P.getD (e+2) .reject = .load 2 7 := lookup 2 (by decide)
  have l3 : P.getD (e+3) .reject = .add 0 0 0 := lookup 3 (by decide)
  have l4 : P.getD (e+4) .reject = .sub 3 1 2 := lookup 4 (by decide)
  have l5 : P.getD (e+5) .reject = .bltz 3 (e+11) := lookup 5 (by decide)
  have l6 : P.getD (e+6) .reject = .add 0 0 4 := lookup 6 (by decide)
  have l7 : P.getD (e+7) .reject = .add 1 3 5 := lookup 7 (by decide)
  have l8 : P.getD (e+8) .reject = .add 7 7 4 := lookup 8 (by decide)
  have l9 : P.getD (e+9) .reject = .add 6 6 4 := lookup 9 (by decide)
  have l10 : P.getD (e+10) .reject = .bltz 8 e := lookup 10 (by decide)
  have l11 : P.getD (e+11) .reject = .bltz 8 (e+12) := lookup 11 (by decide)
  have l12 : P.getD (e+12) .reject = .bltz 8 (e+8) := lookup 12 (by decide)
  have step (s : ℤ → BitVec w) (fuel : ℕ) (hc : (s 6).toInt < 0) (hj : (s 8).toInt < 0) :
      EndStatement.exec P (fuel+10) e s =
        EndStatement.exec P fuel e (wordDivisionLoopNext s) := by
    by_cases h : (s 1 - s (s 7).toInt).toInt < 0
    all_goals
      simp only [EndStatement.exec, l0, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12,
        Int.reduceEq, hc, hj, h, ite_true, ite_false, wordDivisionLoopNext,
        not_true_eq_false, not_false_eq_true, and_false, and_true]
      congr 1
      funext x
      by_cases hx : x = 0 <;> simp [hx]
  induction n generalizing m with
  | zero =>
    obtain ⟨hc,hj⟩ := hstop
    simp only [Function.iterate_zero_apply] at hc hj
    simp only [Function.iterate_zero_apply, EndStatement.exec, l0, l1,
      not_lt.mpr hc, ite_false, hj, ite_true]
  | succ n ih =>
    obtain ⟨hc,hj⟩ := hstep 0 (Nat.zero_lt_succ _)
    rw [show t+(10*(n+1)+2) = (t+(10*n+2))+10 by omega, step m _ hc hj,
      Function.iterate_succ_apply]
    apply ih
    · intro i hi
      simpa only [Function.iterate_succ_apply] using hstep (i+1) (by omega)
    · simpa only [Function.iterate_succ_apply] using hstop

theorem wordDivisionLoopBlock_continue_scan {w : ℕ} (before after : List EndStatement.Instr) (t : ℕ) (m : ℤ → BitVec w)
    (table : ℤ) (d n x : ℕ) (hw : 0 < w)
    (hq : m 0 = BitVec.ofInt w 0) (hr : m 1 = BitVec.ofInt w x)
    (h₁ : m 4 = BitVec.ofInt w 1) (h₀ : m 5 = 0)
    (hc : m 6 = BitVec.ofInt w (-(n : ℤ))) (hp : m 7 = BitVec.ofInt w table)
    (hj : (m 8).toInt < 0) (hn : (n : ℤ) ≤ (2 : ℤ)^(w-1))
    (ha : 8 ≤ table) (ha' : table+n < (2 : ℤ)^(w-1))
    (hx : (x : ℤ) < (2 : ℤ)^(w-1))
    (ht : ∀ j (hj : j < (wordDivisionTable d n).length),
      m (table+j) = BitVec.ofInt w (wordDivisionTable d n)[j])
    (hd : ∀ e ∈ wordDivisionTable d n, (e : ℤ) < (2 : ℤ)^(w-1)) :
    let P := before ++ wordDivisionLoopBlock before.length ++ after
    ∃ result, EndStatement.exec P (t+(10*n+2)) before.length m =
      EndStatement.exec P t (before.length+13) result ∧
      result 0 = BitVec.ofInt w (wordDivisionScan d n x).1 ∧
      result 1 = BitVec.ofInt w (wordDivisionScan d n x).2 ∧
      result 5 = 0 ∧ result 4 = m 4 ∧ (∀ z, (z < 0 ∨ 8 ≤ z) → result z = m z) := by
  obtain ⟨hstep,hstop⟩ := wordDivisionLoop_guards m table n hw h₁ h₀ hc hp hj hn
  obtain ⟨hq',hr'⟩ := wordDivisionLoop_scan_result m table d n x hw hq hr h₁ h₀ hc hp ha ha' hx ht hd
  obtain ⟨h₄,h₅,_,_,hm⟩ := wordDivisionLoop_registers m table n n h₁ h₀ hc hp
  exact ⟨_, wordDivisionLoopBlock_continue before after m n t hstep hstop, hq', hr', h₅, h₄, hm⟩

theorem wordDivisionBuild_preserve_register {w : ℕ} (m : ℤ → BitVec w)
    (last z : ℤ) (d n i : ℕ) (hw : 0 < w)
    (hd : m 2 = BitVec.ofInt w d) (h₁ : m 4 = BitVec.ofInt w 1)
    (hc : m 6 = BitVec.ofInt w (-(n : ℤ))) (hp : m 7 = BitVec.ofInt w last)
    (hlo : 8 ≤ last-n) (hhi : last < (2 : ℤ)^(w-1)) (hi : i ≤ n)
    (hz : z ≤ last-n ∨ last < z) (hz₂ : z ≠ 2) (hz₆ : z ≠ 6) (hz₇ : z ≠ 7) :
    (wordDivisionBuildNext^[i]) m z = m z := by
  induction i with
  | zero => rfl
  | succ i ih =>
    let s := (wordDivisionBuildNext^[i]) m
    obtain ⟨_,_,_,h₇,_,_⟩ := wordDivisionBuild_prefix m last d n i hw hd h₁ hc hp
      hlo hhi (by omega)
    have hiZ : (i : ℤ) < n := by exact_mod_cast (show i < n by omega)
    have ht : (s 7).toInt = last-i := by
      change (((wordDivisionBuildNext^[i]) m) 7).toInt = _
      rw [h₇, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
    rw [Function.iterate_succ_apply']
    change wordDivisionBuildNext s z = _
    simpa [wordDivisionBuildNext, hz₂, hz₆, hz₇, ht, show z ≠ last-i by omega] using ih (by omega)

/-- Reload the negative count from cell 3 and advance the builder's
pointer from just before the table to its first entry. -/
def wordDivisionRewind : List EndStatement.Instr := [.add 6 3 5, .add 7 7 4]

theorem wordDivisionRewind_continue {w : ℕ} (P : List EndStatement.Instr)
    (pc t : ℕ) (m : ℤ → BitVec w) (h₀ : m 5 = 0)
    (hl : P.getD pc .reject = .add 6 3 5) (hr : P.getD (pc+1) .reject = .add 7 7 4) :
    EndStatement.exec P (t+2) pc m =
      EndStatement.exec P t (pc+2)
        (fun a => if a = 7 then m 7 + m 4 else if a = 6 then m 3 else m a) := by
  simp only [EndStatement.exec, hl, hr, Int.reduceEq, ite_false]
  have hz (u : BitVec w) : u + 0 = u := by simp
  rw [h₀, hz]

/-- Build the table, reset its cursor, and scan it without leaving the
surrounding RAM program. -/
def wordDivisionUnsigned (entry : ℕ) : List EndStatement.Instr :=
  wordDivisionBuildBlock entry ++ wordDivisionRewind ++ wordDivisionLoopBlock (entry+9)

theorem wordDivisionUnsigned_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (table : ℤ) (d n x t : ℕ) (hw : 0 < w)
    (hq : m 0 = BitVec.ofInt w 0) (hr : m 1 = BitVec.ofInt w x)
    (hd : m 2 = BitVec.ofInt w d) (hs : m 3 = BitVec.ofInt w (-(n : ℤ)))
    (h₁ : m 4 = BitVec.ofInt w 1) (h₀ : m 5 = 0)
    (hc : m 6 = BitVec.ofInt w (-(n : ℤ))) (hp : m 7 = BitVec.ofInt w (table+n-1))
    (hj : (m 8).toInt < 0) (hn : (n : ℤ) ≤ (2 : ℤ)^(w-1))
    (ha : 10 ≤ table) (ha' : table+n < (2 : ℤ)^(w-1)) (hx : (x : ℤ) < (2 : ℤ)^(w-1))
    (hfit : ∀ e ∈ wordDivisionTable d n, (e : ℤ) < (2 : ℤ)^(w-1)) :
    let P := before ++ wordDivisionUnsigned before.length ++ after
    ∃ result, EndStatement.exec P (t+(16*n+6)) before.length m =
      EndStatement.exec P t (before.length+22) result ∧
      result 0 = BitVec.ofInt w (wordDivisionScan d n x).1 ∧
      result 1 = BitVec.ofInt w (wordDivisionScan d n x).2 ∧
      result 5 = 0 ∧ result 8 = m 8 ∧ result 9 = m 9 ∧ result 4 = m 4 ∧
      (∀ z, (z < 0 ∨ 8 ≤ z) → (z < table ∨ table+n ≤ z) → result z = m z) := by
  let pre := before ++ wordDivisionBuildBlock before.length
  let mid := pre ++ wordDivisionRewind
  let tail := wordDivisionLoopBlock mid.length ++ after
  let P := mid ++ tail
  have hpre : pre.length = before.length+7 := by simp [pre, wordDivisionBuildBlock]
  have hmid : mid.length = before.length+9 := by simp [mid, hpre, wordDivisionRewind]
  have hP : before ++ wordDivisionUnsigned before.length ++ after = P := by
    unfold P tail
    rw [hmid]
    simp [wordDivisionUnsigned, mid, pre, List.append_assoc]
  dsimp only
  rw [hP]
  let built := (wordDivisionBuildNext^[n]) m
  obtain ⟨hb_step,hb_stop,h_table⟩ :=
    wordDivisionBuild_table_spec m table d n hw hd h₁ hc hp hj (by omega) ha' hn
  have hb := wordDivisionBuildBlock_continue before (wordDivisionRewind ++ tail)
    m n (t+(10*n+2)+2) hb_step hb_stop
  have hbuild : EndStatement.exec P (t+(16*n+6)) before.length m =
      EndStatement.exec P (t+(10*n+2)+2) pre.length built := by
    rw [show t+(16*n+6) = (t+(10*n+2)+2)+(6*n+2) by omega]
    simpa only [P, mid, pre, built, hpre, List.append_assoc] using hb
  have hold (z : ℤ) (hz : z ≤ 9) (h₂ : z ≠ 2) (h₆ : z ≠ 6) (h₇ : z ≠ 7) :
      built z = m z :=
    wordDivisionBuild_preserve_register m (table+n-1) z d n n hw hd h₁ hc hp
      (by omega) (by omega) le_rfl (Or.inl (by omega)) h₂ h₆ h₇
  have bp : built 7 = BitVec.ofInt w (table-1) := by
    obtain ⟨_,_,_,hh,_,_⟩ := wordDivisionBuild_prefix m (table+n-1) d n n hw hd h₁ hc hp
      (by omega) (by omega) le_rfl
    rw [show table+(n : ℤ)-1-n = table-1 by ring] at hh
    exact hh
  let ready := fun a => if a = 7 then built 7 + built 4 else if a = 6 then built 3 else built a
  have br (z : ℤ) (hz : z ≤ 9) (h₂ : z ≠ 2) (h₆ : z ≠ 6) (h₇ : z ≠ 7) :
      ready z = m z := by simp [ready, h₆, h₇, hold z hz h₂ h₆ h₇]
  have p0 : P.getD pre.length .reject = .add 6 3 5 := by
    simp [P, mid, wordDivisionRewind, List.append_assoc, List.getD]
  have p1 : P.getD (pre.length+1) .reject = .add 7 7 4 := by
    simp [P, mid, wordDivisionRewind, List.append_assoc, List.getD]
  have hrewind := wordDivisionRewind_continue P pre.length (t+(10*n+2)) built
    ((hold 5 (by decide) (by decide) (by decide) (by decide)).trans h₀) p0 p1
  have hrw : EndStatement.exec P (t+(10*n+2)+2) pre.length built =
      EndStatement.exec P (t+(10*n+2)) mid.length ready := by
    simpa only [hmid, hpre, Nat.add_assoc, ready] using hrewind
  have hrp : ready 7 = BitVec.ofInt w table := by
    change built 7 + built 4 = _
    rw [bp, hold 4 (by decide) (by decide) (by decide) (by decide),
      h₁, ← BitVec.ofInt_add, sub_add_cancel]
  have hrc : ready 6 = BitVec.ofInt w (-(n : ℤ)) := by
    simpa [ready, Int.reduceEq, hold 3 (by decide) (by decide) (by decide) (by decide)] using hs
  have ht' (j) (h : j < (wordDivisionTable d n).length) :
      ready (table+j) = BitVec.ofInt w (wordDivisionTable d n)[j] := by
    simpa [ready, built, show table+(j : ℤ) ≠ 7 by omega, show table+(j : ℤ) ≠ 6 by omega]
      using h_table j h
  obtain ⟨r, he, hq', hr', hzero, hconst, hsurvive⟩ := wordDivisionLoopBlock_continue_scan mid after t ready table d n x hw
    ((br 0 (by decide) (by decide) (by decide) (by decide)).trans hq)
    ((br 1 (by decide) (by decide) (by decide) (by decide)).trans hr)
    ((br 4 (by decide) (by decide) (by decide) (by decide)).trans h₁)
    ((br 5 (by decide) (by decide) (by decide) (by decide)).trans h₀) hrc hrp
    (by rw [br 8 (by decide) (by decide) (by decide) (by decide)]; exact hj)
    hn (by omega) ha' hx ht' hfit
  refine ⟨r, hbuild.trans (hrw.trans ?_), hq', hr', hzero,
    (hsurvive 8 (by decide)).trans (br 8 (by decide) (by decide) (by decide) (by decide)),
    (hsurvive 9 (by decide)).trans (br 9 (by decide) (by decide) (by decide) (by decide)),
    hconst.trans (br 4 (by decide) (by decide) (by decide) (by decide)), ?_⟩
  swap
  · intro z hz hout
    have hm := wordDivisionBuild_preserve_register m (table+n-1) z d n n hw hd h₁ hc hp
      (by omega) (by omega) le_rfl (by omega) (by omega) (by omega) (by omega)
    exact (hsurvive z hz).trans (by simpa [ready, show z ≠ 7 by omega, show z ≠ 6 by omega] using hm)
  simpa only [P, tail, List.append_assoc, hmid, Nat.add_assoc] using he

/-- Save the original numerator in cell 9 and leave its magnitude in
cell 1. Cell 8 supplies the negative word used for unconditional jumps. -/
def wordDivisionMagnitudeBlock (entry : ℕ) : List EndStatement.Instr :=
  [.add 9 1 5, .bltz 9 (entry+4), .bltz 8 (entry+3), .bltz 8 (entry+6), .sub 1 5 1, .bltz 8 (entry+6)]

theorem wordDivisionMagnitudeBlock_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (x : ℤ) (t : ℕ) (hw : 0 < w)
    (h₀ : m 5 = 0) (hj : (m 8).toInt < 0) (hx : m 1 = BitVec.ofInt w x)
    (hlo : -(2 : ℤ)^(w-1) ≤ x) (hhi : x < (2 : ℤ)^(w-1)) :
    let P := before ++ wordDivisionMagnitudeBlock before.length ++ after
    EndStatement.exec P (t+4) before.length m =
      EndStatement.exec P t (before.length+6)
        (fun a => if a = 1 then BitVec.ofInt w x.natAbs else if a = 9 then m 1 else m a) := by
  let e := before.length
  let P := before ++ wordDivisionMagnitudeBlock e ++ after
  have lookup (i : ℕ) (hi : i < 6) :
      P.getD (e+i) .reject = (wordDivisionMagnitudeBlock e).getD i .reject := by
    unfold P e
    simp only [List.getD, List.append_assoc, List.getElem?_append_right (by omega :
      before.length ≤ before.length + i), Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by simpa [wordDivisionMagnitudeBlock] using hi)]
  change EndStatement.exec P _ e m = EndStatement.exec P t (e+6) _
  clear_value P
  have l0 : P.getD e .reject = .add 9 1 5 := lookup 0 (by decide)
  have l1 : P.getD (e+1) .reject = .bltz 9 (e+4) := lookup 1 (by decide)
  have l2 : P.getD (e+2) .reject = .bltz 8 (e+3) := lookup 2 (by decide)
  have l3 : P.getD (e+3) .reject = .bltz 8 (e+6) := lookup 3 (by decide)
  have l4 : P.getD (e+4) .reject = .sub 1 5 1 := lookup 4 (by decide)
  have l5 : P.getD (e+5) .reject = .bltz 8 (e+6) := lookup 5 (by decide)
  have hzero (u : BitVec w) : u + 0 = u := by simp
  have ht : (m 1).toInt = x := by rw [hx, BitVec.toInt_ofInt_eq_self hw hlo hhi]
  by_cases h : x < 0
  · have hmag : 0 - m 1 = BitVec.ofInt w x.natAbs := by
      rw [hx, Int.natCast_natAbs, abs_of_neg h, BitVec.ofInt_neg]
      simp
    simp only [EndStatement.exec, l0, l1, l4, l5, Int.reduceEq, ite_true, ite_false,
      h₀, hzero, ht, h, hj, hmag]
  · simp only [EndStatement.exec, l0, l1, l2, l3, Int.reduceEq, ite_true, ite_false,
      h₀, hzero, ht, h, hj]
    congr 1
    funext a
    by_cases ha : a = 1
    · subst a
      simpa [Int.natCast_natAbs, abs_of_nonneg (le_of_not_gt h)] using hx
    · simp [ha]

/-- Restore the sign from cell 9 to the quotient in cell zero. -/
def wordDivisionRestoreBlock (entry : ℕ) : List EndStatement.Instr :=
  [.bltz 9 (entry+3), .bltz 8 (entry+2), .bltz 8 (entry+5), .sub 0 5 0, .bltz 8 (entry+5)]

theorem wordDivisionRestoreBlock_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (x : ℤ) (q t : ℕ)
    (h₀ : m 5 = 0) (hj : (m 8).toInt < 0) (hx : (m 9).toInt = x)
    (hq : m 0 = BitVec.ofInt w q) :
    let P := before ++ wordDivisionRestoreBlock before.length ++ after
    EndStatement.exec P (t+3) before.length m =
      EndStatement.exec P t (before.length+5)
        (fun a => if a = 0 then BitVec.ofInt w (if x < 0 then -(q : ℤ) else q) else m a) := by
  let e := before.length
  let P := before ++ wordDivisionRestoreBlock e ++ after
  have lookup (i : ℕ) (hi : i < 5) :
      P.getD (e+i) .reject = (wordDivisionRestoreBlock e).getD i .reject := by
    unfold P e
    simp only [List.getD, List.append_assoc, List.getElem?_append_right (by omega :
      before.length ≤ before.length + i), Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by simpa [wordDivisionRestoreBlock] using hi)]
  change EndStatement.exec P _ e m = EndStatement.exec P t (e+5) _
  clear_value P
  have l0 : P.getD e .reject = .bltz 9 (e+3) := lookup 0 (by decide)
  have l1 : P.getD (e+1) .reject = .bltz 8 (e+2) := lookup 1 (by decide)
  have l2 : P.getD (e+2) .reject = .bltz 8 (e+5) := lookup 2 (by decide)
  have l3 : P.getD (e+3) .reject = .sub 0 5 0 := lookup 3 (by decide)
  have l4 : P.getD (e+4) .reject = .bltz 8 (e+5) := lookup 4 (by decide)
  by_cases h : x < 0
  · have hneg : m 5 - m 0 = BitVec.ofInt w (-(q : ℤ)) := by simp [h₀, hq, BitVec.ofInt_neg]
    simp only [EndStatement.exec, l0, l3, l4, hx, h, ite_true,
      Int.reduceEq, ite_false, hj, hneg]
  · simp only [EndStatement.exec, l0, l1, l2, hx, h, ite_false, hj, ite_true]
    congr 1
    funext a
    by_cases ha : a = 0 <;> simp [ha, hq]

/-- The complete callable exact divider, including sign handling and
scratch-table construction. -/
def wordDivisionSigned (entry : ℕ) : List EndStatement.Instr :=
  wordDivisionMagnitudeBlock entry ++ wordDivisionUnsigned (entry+6) ++
    wordDivisionRestoreBlock (entry+28)

theorem wordDivisionSigned_continue_exact_frame {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (table x y : ℤ) (d n t : ℕ) (hw : 0 < w)
    (hdiv : x = (d : ℤ)*y) (hdpos : 0 < d) (hy : y.natAbs < 2^n)
    (hq : m 0 = BitVec.ofInt w 0) (hr : m 1 = BitVec.ofInt w x)
    (hd : m 2 = BitVec.ofInt w d) (hs : m 3 = BitVec.ofInt w (-(n : ℤ)))
    (h₁ : m 4 = BitVec.ofInt w 1) (h₀ : m 5 = 0)
    (hc : m 6 = BitVec.ofInt w (-(n : ℤ))) (hp : m 7 = BitVec.ofInt w (table+n-1))
    (hj : (m 8).toInt < 0) (hn : (n : ℤ) ≤ (2 : ℤ)^(w-1))
    (ha : 10 ≤ table) (ha' : table+n < (2 : ℤ)^(w-1))
    (hx : (x.natAbs : ℤ) < (2 : ℤ)^(w-1))
    (hfit : ∀ e ∈ wordDivisionTable d n, (e : ℤ) < (2 : ℤ)^(w-1)) :
    let P := before ++ wordDivisionSigned before.length ++ after
    ∃ result, EndStatement.exec P (t+(16*n+13)) before.length m =
      EndStatement.exec P t (before.length+33) result ∧ result 0 = BitVec.ofInt w y ∧
      (∀ z, (z < 0 ∨ 10 ≤ z) → (z < table ∨ table+n ≤ z) → result z = m z) := by
  let pre := before ++ wordDivisionMagnitudeBlock before.length
  let mid := pre ++ wordDivisionUnsigned pre.length
  let tail := wordDivisionRestoreBlock mid.length ++ after
  let P := mid ++ tail
  have hpre : pre.length = before.length+6 := by simp [pre, wordDivisionMagnitudeBlock]
  have hmid : mid.length = before.length+28 := by
    simp [mid, hpre, wordDivisionUnsigned, wordDivisionBuildBlock, wordDivisionRewind,
      wordDivisionLoopBlock, Nat.add_assoc]
  have hP : before ++ wordDivisionSigned before.length ++ after = P := by
    unfold P tail
    rw [hmid]
    simp [wordDivisionSigned, mid, hpre, pre, List.append_assoc]
  have habs : |x| < (2 : ℤ)^(w-1) := by simpa only [Int.natCast_natAbs] using hx
  have ⟨hlo,hhi⟩ := abs_lt.mp habs
  let ready := fun a => if a = 1 then BitVec.ofInt w x.natAbs else if a = 9 then m 1 else m a
  have hmag := wordDivisionMagnitudeBlock_continue before
    (wordDivisionUnsigned pre.length ++ tail) m x (t+3+(16*n+6)) hw h₀ hj hr hlo.le hhi
  have hfirst : EndStatement.exec P (t+(16*n+13)) before.length m =
      EndStatement.exec P (t+3+(16*n+6)) pre.length ready := by
    rw [show t+(16*n+13) = t+3+(16*n+6)+4 by omega]
    simpa only [P, mid, pre, List.append_assoc, hpre, ready] using hmag
  obtain ⟨s, hscan, hsq, _, hsz, hsj, hsign, _, hframe⟩ :=
    wordDivisionUnsigned_continue pre tail ready table d n x.natAbs (t+3) hw
      (by simpa [ready] using hq) (by simp [ready])
      (by simpa [ready] using hd) (by simpa [ready] using hs)
      (by simpa [ready] using h₁) (by simpa [ready] using h₀)
      (by simpa [ready] using hc) (by simpa [ready] using hp)
      (by simpa [ready] using hj) hn ha ha' hx hfit
  have hsign' : (s 9).toInt = x := by
    rw [hsign]
    change (m 1).toInt = x
    rw [hr, BitVec.toInt_ofInt_eq_self hw hlo.le hhi]
  have hend := wordDivisionRestoreBlock_continue mid after s x
    (wordDivisionScan d n x.natAbs).1 t hsz (by simpa [hsj, ready] using hj) hsign' hsq
  have hmiddle : EndStatement.exec P (t+3+(16*n+6)) pre.length ready =
      EndStatement.exec P (t+3) mid.length s := by
    have hpos : mid.length = pre.length+22 := by omega
    simpa only [P, mid, List.append_assoc, ← hpos] using hscan
  have hquot : wordExactDivision d n x = y := by
    rw [hdiv]
    exact wordExactDivision_mul d n y hdpos hy
  dsimp only
  rw [hP]
  refine ⟨fun a => if a = 0 then BitVec.ofInt w (wordExactDivision d n x) else s a,
    hfirst.trans (hmiddle.trans ?_), ?_, ?_⟩
  · simpa only [P, tail, hmid, Nat.add_assoc, List.append_assoc, wordExactDivision] using hend
  · change BitVec.ofInt w (wordExactDivision d n x) = _
    rw [hquot]

  · intro z hz hsep
    have hz0 : z ≠ 0 := by omega
    have hz1 : z ≠ 1 := by omega
    have hz9 : z ≠ 9 := by omega
    simpa [hz0, ready, hz1, hz9] using hframe z (by omega) hsep





































/-- Registers that must survive every digit iteration. -/
structure RadixWordRegisters {w : ℕ} (m : ℤ → BitVec w)
    (table : ℤ) (d radix n : ℕ) : Prop where
  divisor : m 2 = BitVec.ofInt w d
  one : m 4 = BitVec.ofInt w 1
  zero : m 5 = 0
  jump : (m 8).toInt < 0
  base : m 10 = BitVec.ofInt w radix
  depth : m 14 = BitVec.ofInt w (-(n : ℤ))
  pointer : m 15 = BitVec.ofInt w (table+n-1)
  savedDivisor : m 16 = BitVec.ofInt w d





























end APSPResearch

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


/-!
# ModSrPhaseSub: CSR Layout & Inner Light-RAM Primitives for Linear Phase Selectors
-/

namespace APSPResearch.Modular.SharedRows

open Light
open scoped BigOperators

/-! ## Light-RAM Proof Helpers -/

abbrev SrGives (lim : Limits) (σ : State) (e : Expr) (w : ℤ) : Prop :=
  e.Safe lim σ ∧ e.val σ = w

lemma sr_set {lim : Limits} {P : Program} {d x T : ℕ} {e : Expr}
    {loc μ : ℕ → ℤ} {Q : State → Prop} (val : ℤ)
    (hQ : Q ⟨Function.update loc x val, μ⟩)
    (he : SrGives lim ⟨loc, μ⟩ e val) (hc : e.cost + 1 ≤ T) :
    Ends lim P d (.set x e) ⟨loc, μ⟩ T Q :=
  Ends.set he.1 hc (he.2 ▸ hQ)

lemma sr_setThen {lim : Limits} {P : Program} {d x T : ℕ} {e : Expr} {s : Stmt}
    {loc μ : ℕ → ℤ} {Q : State → Prop} (val : ℤ)
    (hs : Ends lim P d s ⟨Function.update loc x val, μ⟩ (T - (e.cost + 1)) Q)
    (he : SrGives lim ⟨loc, μ⟩ e val) (hc : e.cost + 1 ≤ T) :
    Ends lim P d (.set x e ;; s) ⟨loc, μ⟩ T Q :=
  Ends.next _ (sr_set val hs he le_rfl) hc

lemma sr_store {lim : Limits} {P : Program} {d T : ℕ} (a : ℕ) {ea ev : Expr}
    {loc μ : ℕ → ℤ} {Q : State → Prop} (val : ℤ)
    (hQ : Q ⟨loc, Function.update μ a val⟩)
    (h : SrGives lim ⟨loc, μ⟩ ea (a : ℤ) ∧ SrGives lim ⟨loc, μ⟩ ev val ∧ a < lim.space)
    (hc : ea.cost + ev.cost + 1 ≤ T) :
    Ends lim P d (.store ea ev) ⟨loc, μ⟩ T Q := by
  refine Ends.store h.1.1 h.2.1.1 ?_ hc ?_
  · rw [h.1.2]; exact ⟨by positivity, by exact_mod_cast h.2.2⟩
  · simp only [h.1.2, h.2.1.2, Int.toNat_natCast]; exact hQ

lemma sr_storeThen {lim : Limits} {P : Program} {d T : ℕ} (a : ℕ) {ea ev : Expr} {s : Stmt}
    {loc μ : ℕ → ℤ} {Q : State → Prop} (val : ℤ)
    (hs : Ends lim P d s ⟨loc, Function.update μ a val⟩ (T - (ea.cost + ev.cost + 1)) Q)
    (h : SrGives lim ⟨loc, μ⟩ ea (a : ℤ) ∧ SrGives lim ⟨loc, μ⟩ ev val ∧ a < lim.space)
    (hc : ea.cost + ev.cost + 1 ≤ T) :
    Ends lim P d (.store ea ev ;; s) ⟨loc, μ⟩ T Q :=
  Ends.next _ (sr_store a val hs h le_rfl) hc

lemma sr_next {lim : Limits} {P : Program} {d T : ℕ} {s1 s2 : Stmt} {σ : State}
    {Q1 Q2 : State → Prop} (T1 : ℕ) (h1 : Ends lim P d s1 σ T1 Q1) (hle : T1 ≤ T)
    (h2 : ∀ σ', Q1 σ' → Ends lim P d s2 σ' (T - T1) Q2) :
    Ends lim P d (s1 ;; s2) σ T Q2 :=
  Ends.next T1 (h1.mono le_rfl h2) hle

lemma sr_gv_var {lim : Limits} {loc μ : ℕ → ℤ} {i : ℕ} {w : ℤ} (h : loc i = w) :
    SrGives lim ⟨loc, μ⟩ (v i) w := ⟨trivial, h⟩

lemma sr_gv_const {lim : Limits} {σ : State} {c : ℕ} (h : (c : ℤ) ≤ lim.word) :
    SrGives lim σ (k c) (c : ℤ) :=
  ⟨by simpa [Expr.Safe] using h, rfl⟩

lemma sr_gv_addN {lim : Limits} {σ : State} {e1 e2 : Expr} {a b : ℕ}
    (h1 : SrGives lim σ e1 (a : ℤ)) (h2 : SrGives lim σ e2 (b : ℤ)) (hb : ((a + b : ℕ) : ℤ) ≤ lim.word) :
    SrGives lim σ (e1 +' e2) ((a + b : ℕ) : ℤ) :=
  ⟨⟨h1.1, h2.1, by simp only [Op.eval, h1.2, h2.2]; rw [← Nat.cast_add, abs_of_nonneg (Int.natCast_nonneg _)]; exact hb⟩,
   by simp [Expr.val, Op.eval, h1.2, h2.2]⟩

lemma sr_gv_subN {lim : Limits} {σ : State} {e1 e2 : Expr} {a b : ℕ}
    (h1 : SrGives lim σ e1 (a : ℤ)) (h2 : SrGives lim σ e2 (b : ℤ)) (hle : b ≤ a)
    (hb : ((a - b : ℕ) : ℤ) ≤ lim.word) :
    SrGives lim σ (e1 -' e2) ((a - b : ℕ) : ℤ) := by
  have heq : (a : ℤ) - (b : ℤ) = ((a - b : ℕ) : ℤ) := by omega
  refine ⟨⟨h1.1, h2.1, ?_⟩, ?_⟩
  · simp only [Op.eval, h1.2, h2.2, heq, abs_of_nonneg (Int.natCast_nonneg _)]; exact hb
  · simp [Expr.val, Op.eval, h1.2, h2.2, heq]

lemma sr_gv_mulN {lim : Limits} {σ : State} {e1 e2 : Expr} {a b : ℕ}
    (h1 : SrGives lim σ e1 (a : ℤ)) (h2 : SrGives lim σ e2 (b : ℤ)) (hb : ((a * b : ℕ) : ℤ) ≤ lim.word) :
    SrGives lim σ (e1 *' e2) ((a * b : ℕ) : ℤ) :=
  ⟨⟨h1.1, h2.1, by simp only [Op.eval, h1.2, h2.2]; rw [← Nat.cast_mul, abs_of_nonneg (Int.natCast_nonneg _)]; exact hb⟩,
   by simp [Expr.val, Op.eval, h1.2, h2.2]⟩

lemma sr_gv_load {lim : Limits} {σ : State} {ea : Expr} {a : ℕ} {w : ℤ}
    (ha : SrGives lim σ ea (a : ℤ)) (hsp : a < lim.space) (hm : σ.mem a = w) :
    SrGives lim σ (M ea) w :=
  ⟨⟨ha.1, by rw [ha.2]; exact Int.natCast_nonneg a, by rw [ha.2]; exact_mod_cast hsp⟩,
   by simp [Expr.val, ha.2, hm]⟩


lemma sr_argMinFin_zero {Q : ℕ} [NeZero Q] :
    argMinFin (fun _ : Fin Q => (0 : ℕ)) = ⟨0, NeZero.pos Q⟩ := by
  unfold argMinFin
  suffices ∀ (k : ℕ), Fin.foldl k (fun (best : Fin Q) (_ : Fin k) => best) ⟨0, NeZero.pos Q⟩ =
      ⟨0, NeZero.pos Q⟩ by
    simpa using this Q
  intro k; induction k with
  | zero => rfl
  | succ k ih => rw [Fin.foldl_succ_last]; exact ih

/-! ## Section 1: CSR Representation of `PhaseEdge` Multigraphs -/

/-- CSR layout specification of `edges : Fin E → PhaseEdge V Q` in memory `μ`. -/
structure SrPhaseCsr (μ : ℕ → ℤ) (V Q E OFF EDG COST : ℕ)
    (edges : Fin E → PhaseEdge V Q) where
  off : ℕ → ℕ
  perm : Fin E ≃ Fin E
  off_zero : off 0 = 0
  off_end : off V = E
  off_mono : ∀ v < V, off v ≤ off (v + 1)
  off_mem : ∀ v ≤ V, μ (OFF + v) = (off v : ℤ)
  max_eq : ∀ (v : Fin V) (p : Fin E), off v.val ≤ p.val → p.val < off (v.val + 1) →
    max (edges (perm p)).a (edges (perm p)).b = v
  edg_other : ∀ (v : Fin V) (p : Fin E), off v.val ≤ p.val → p.val < off (v.val + 1) →
    μ (EDG + 2 * p.val) =
      ((if (edges (perm p)).a = v then (edges (perm p)).b else (edges (perm p)).a).val : ℤ)
  edg_dir : ∀ (v : Fin V) (p : Fin E), off v.val ≤ p.val → p.val < off (v.val + 1) →
    μ (EDG + 2 * p.val + 1) = if (edges (perm p)).a = v then 1 else 0
  cost_mem : ∀ (p : Fin E) (d : Fin Q),
    μ (COST + p.val * Q + d.val) = ((edges (perm p)).cost d : ℤ)





/-! ## Section 2: Shared Inner Statements & Proofs (`BUF` Zero, Edge Loop, ArgMin) -/

def srZeroBufStmt : Stmt :=
  .set 12 (k 0) ;;
  .while (v 12 <' v 1) (.store (v 6 +' v 12) (k 0) ;; .set 12 (v 12 +' k 1))

def srArgMinBufStmt : Stmt :=
  .set 13 (k 0) ;; .set 14 (M (v 6)) ;; .set 12 (k 0) ;;
  .while (v 12 <' v 1)
    (.set 15 (M (v 6 +' v 12)) ;;
     .ite (v 15 <' v 14) (.set 13 (v 12) ;; .set 14 (v 15)) .skip ;;
     .set 12 (v 12 +' k 1))



lemma srZeroBuf_ends {lim : Limits} {P : Program} {d Q BUF : ℕ}
    {loc μ : ℕ → ℤ} (hQ : loc 1 = (Q : ℤ)) (hBUF : loc 6 = (BUF : ℤ))
    (hsp : BUF + Q ≤ lim.space) (hspw : (lim.space : ℤ) ≤ lim.word) :
    Ends lim P d srZeroBufStmt ⟨loc, μ⟩ (18 * Q + 10) fun σ =>
      (∀ r < 12, σ.loc r = loc r) ∧ (∀ r, 16 ≤ r → σ.loc r = loc r) ∧
      (∀ a, a < BUF ∨ BUF + Q ≤ a → σ.mem a = μ a) ∧ (∀ c < Q, σ.mem (BUF + c) = 0) := by
  unfold srZeroBufStmt
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (by omega)) (by light_time)
  let I (i : ℕ) (σ : State) : Prop :=
    i ≤ Q ∧ (∀ r < 12, σ.loc r = loc r) ∧ (∀ r, 16 ≤ r → σ.loc r = loc r) ∧ σ.loc 12 = (i : ℤ) ∧
    (∀ a, a < BUF ∨ BUF + i ≤ a → σ.mem a = μ a) ∧ (∀ c < i, σ.mem (BUF + c) = 0)
  refine (Ends.while (Q := I Q) I Q (fun _ => 14) ?_ ?_ ?_).mono ?_ ?_
  · refine ⟨Nat.zero_le _, fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 12)],
      fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 12)], by simp, fun _ _ => rfl, fun _ hc => by omega⟩
  · intro i ⟨loci, μi⟩ hi ⟨_, hloc, hge, h12, hpres, hzero⟩
    dsimp only at hloc hge h12 hpres hzero
    have h1i : loci 1 = (Q : ℤ) := by rw [hloc 1 (by omega), hQ]
    have h6i : loci 6 = (BUF : ℤ) := by rw [hloc 6 (by omega), hBUF]
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h12, h1i]; omega, ?_⟩
    have ha : SrGives lim ⟨loci, μi⟩ (v 6 +' v 12) ((BUF + i : ℕ) : ℤ) :=
      sr_gv_addN (sr_gv_var h6i) (sr_gv_var h12) (by omega)
    refine sr_storeThen (BUF + i) 0 ?_ ⟨ha, sr_gv_const (by omega), by omega⟩ (by light_time)
    have h12' : SrGives lim ⟨loci, Function.update μi (BUF + i) 0⟩ (v 12 +' k 1) ((i + 1 : ℕ) : ℤ) :=
      sr_gv_addN (sr_gv_var h12) (sr_gv_const (c := 1) (by omega)) (by omega)
    refine sr_set ((i + 1 : ℕ) : ℤ) ?_ h12' (by light_time)
    refine ⟨by omega, fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 12), hloc r hr],
      fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 12), hge r hr], by simp,
      fun a ha' => by dsimp only; rw [Function.update_of_ne (by omega)]; exact hpres a (by omega),
      fun c hc => by
        dsimp only; by_cases hci : c = i
        · subst hci; simp
        · rw [Function.update_of_ne (by omega)]; exact hzero c (by omega)⟩
  · intro ⟨locf, μf⟩ hI
    have ⟨_, hloc, _, h12, _, _⟩ := hI; dsimp only at hloc h12
    have h1f : locf 1 = (Q : ℤ) := by rw [hloc 1 (by omega), hQ]
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h12, h1f]; omega, hI⟩
  · have hcc : (v 12 <' v 1).cost = 3 := rfl
    simp only [hcc, Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]; omega
  · intro σ ⟨_, hloc, hge, _, hpres, hzero⟩; exact ⟨hloc, hge, hpres, hzero⟩

lemma srArgMinBuf_ends {lim : Limits} {P : Program} {d Q BUF : ℕ} [NeZero Q]
    {loc μ : ℕ → ℤ} {g : Fin Q → ℕ}
    (hQ : loc 1 = (Q : ℤ)) (hBUF : loc 6 = (BUF : ℤ))
    (hbuf : ∀ c : Fin Q, μ (BUF + c.val) = (g c : ℤ))
    (hsp : BUF + Q ≤ lim.space) (hspw : (lim.space : ℤ) ≤ lim.word) :
    Ends lim P d srArgMinBufStmt ⟨loc, μ⟩ (26 * Q + 20) fun σ =>
      (∀ r < 12, σ.loc r = loc r) ∧ (∀ r, 16 ≤ r → σ.loc r = loc r) ∧
      σ.mem = μ ∧ σ.loc 13 = ((argMinFin g).val : ℤ) := by
  have hQpos : 0 < Q := NeZero.pos Q
  unfold srArgMinBufStmt
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (by omega)) (by light_time)
  set loc1 := Function.update loc 13 (0 : ℤ)
  have hm0 : μ BUF = (g ⟨0, hQpos⟩ : ℤ) := by simpa using hbuf ⟨0, hQpos⟩
  refine sr_setThen (g ⟨0, hQpos⟩ : ℤ) ?_
    (sr_gv_load (sr_gv_var (show loc1 6 = (BUF : ℤ) by simp [loc1, hBUF])) (by omega) hm0) (by light_time)
  set loc2 := Function.update loc1 14 (g ⟨0, hQpos⟩ : ℤ)
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (by omega)) (by light_time)
  set loc3 := Function.update loc2 12 (0 : ℤ)
  let foldAt (k : ℕ) (hk : k ≤ Q) : Fin Q :=
    Fin.foldl k (fun best (i : Fin k) =>
      let c : Fin Q := ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
      if g c < g best then c else best) ⟨0, hQpos⟩
  let I (i : ℕ) (σ : State) : Prop :=
    ∃ hi : i ≤ Q,
      (∀ r < 12, σ.loc r = loc r) ∧ (∀ r, 16 ≤ r → σ.loc r = loc r) ∧ σ.mem = μ ∧
      σ.loc 12 = (i : ℤ) ∧ σ.loc 13 = ((foldAt i hi).val : ℤ) ∧ σ.loc 14 = (g (foldAt i hi) : ℤ)
  refine (Ends.while (Q := I Q) I Q (fun _ => 22) ?_ ?_ ?_).mono ?_ ?_
  · refine ⟨Nat.zero_le _, fun r hr => by simp [loc3, loc2, loc1, Function.update_of_ne (by omega : r ≠ 12),
      Function.update_of_ne (by omega : r ≠ 14), Function.update_of_ne (by omega : r ≠ 13)],
      fun r hr => by simp [loc3, loc2, loc1, Function.update_of_ne (by omega : r ≠ 12),
      Function.update_of_ne (by omega : r ≠ 14), Function.update_of_ne (by omega : r ≠ 13)],
      rfl, by simp [loc3], by simp [loc3, loc2, loc1, foldAt], by simp [loc3, loc2, foldAt]⟩
  · intro i ⟨loci, μi⟩ hi ⟨hiLe, hloc, hge, hmem, h12, h13, h14⟩
    dsimp only at hloc hge hmem h12 h13 h14
    have h1i : loci 1 = (Q : ℤ) := by rw [hloc 1 (by omega), hQ]
    have h6i : loci 6 = (BUF : ℤ) := by rw [hloc 6 (by omega), hBUF]
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h12, h1i]; omega, ?_⟩
    have ha : SrGives lim ⟨loci, μi⟩ (v 6 +' v 12) ((BUF + i : ℕ) : ℤ) :=
      sr_gv_addN (sr_gv_var h6i) (sr_gv_var h12) (by omega)
    have hmi : μi (BUF + i) = (g ⟨i, hi⟩ : ℤ) := by rw [hmem]; exact hbuf ⟨i, hi⟩
    refine sr_setThen (g ⟨i, hi⟩ : ℤ) ?_ (sr_gv_load ha (by omega) hmi) (by light_time)
    set loci1 := Function.update loci 15 (g ⟨i, hi⟩ : ℤ)
    have hfold_step : foldAt (i + 1) hi = if g ⟨i, hi⟩ < g (foldAt i hiLe) then ⟨i, hi⟩ else foldAt i hiLe := by
      dsimp only [foldAt]; rw [Fin.foldl_succ_last]; rfl
    let Q1 (σ' : State) : Prop :=
      (∀ r < 12, σ'.loc r = loc r) ∧ (∀ r, 16 ≤ r → σ'.loc r = loc r) ∧ σ'.mem = μ ∧
      σ'.loc 12 = (i : ℤ) ∧ σ'.loc 13 = ((foldAt (i + 1) hi).val : ℤ) ∧ σ'.loc 14 = (g (foldAt (i + 1) hi) : ℤ)
    refine sr_next (Q1 := Q1) 10 (Ends.ite 6 ⟨trivial, trivial⟩ (fun hlt => ?_) (fun hnlt => ?_) (by light_time))
      (by light_time) (fun σ' hQ' => ?_)
    · have hlt' : g ⟨i, hi⟩ < g (foldAt i hiLe) := by
        simp only [Cond.Holds, Expr.val, loci1, Function.update_self, Function.update_of_ne (by decide : (14 : ℕ) ≠ 15), h14] at hlt; omega
      refine sr_setThen (i : ℤ) ?_ (sr_gv_var (show loci1 12 = (i : ℤ) by simp [loci1, h12])) (by light_time)
      refine sr_set (g ⟨i, hi⟩ : ℤ) ?_ (sr_gv_var (show Function.update loci1 13 (i : ℤ) 15 = (g ⟨i, hi⟩ : ℤ) by simp [loci1])) (by light_time)
      exact ⟨fun r hr => by simp [loci1, Function.update_of_ne (by omega : r ≠ 14), Function.update_of_ne (by omega : r ≠ 13), Function.update_of_ne (by omega : r ≠ 15), hloc r hr],
        fun r hr => by simp [loci1, Function.update_of_ne (by omega : r ≠ 14), Function.update_of_ne (by omega : r ≠ 13), Function.update_of_ne (by omega : r ≠ 15), hge r hr],
        hmem, by simp [loci1, h12], by rw [hfold_step, if_pos hlt']; simp, by rw [hfold_step, if_pos hlt']; simp⟩
    · have hnlt' : ¬ g ⟨i, hi⟩ < g (foldAt i hiLe) := by
        simp only [Cond.Holds, Expr.val, loci1, Function.update_self, Function.update_of_ne (by decide : (14 : ℕ) ≠ 15), h14] at hnlt; omega
      refine Ends.skip ⟨fun r hr => by simp [loci1, Function.update_of_ne (by omega : r ≠ 15), hloc r hr],
        fun r hr => by simp [loci1, Function.update_of_ne (by omega : r ≠ 15), hge r hr],
        hmem, by simp [loci1, h12], by rw [hfold_step, if_neg hnlt']; simp [loci1, h13],
        by rw [hfold_step, if_neg hnlt']; simp [loci1, h14]⟩
    · rcases σ' with ⟨loc', μ'⟩; rcases hQ' with ⟨hloc', hge', hmem', h12', h13', h14'⟩
      dsimp only at hloc' hge' hmem' h12' h13' h14'
      have h12'' : SrGives lim ⟨loc', μ'⟩ (v 12 +' k 1) ((i + 1 : ℕ) : ℤ) :=
        sr_gv_addN (sr_gv_var h12') (sr_gv_const (lim := lim) (c := 1) (by omega)) (by omega)
      refine sr_set ((i + 1 : ℕ) : ℤ) ?_ h12'' (by light_time)
      exact ⟨hi, fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 12), hloc' r hr],
        fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 12), hge' r hr], hmem', by simp, by simp [h13'], by simp [h14']⟩
  · intro ⟨locf, μf⟩ hI
    have ⟨_, hloc, _, _, h12, _, _⟩ := hI; dsimp only at hloc h12
    have h1f : locf 1 = (Q : ℤ) := by rw [hloc 1 (by omega), hQ]
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h12, h1f]; omega, hI⟩
  · have hcc : (v 12 <' v 1).cost = 3 := rfl
    simp only [hcc, Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]; omega
  · intro σ ⟨_, hloc, hge, hmem, _, h13, _⟩
    exact ⟨hloc, hge, hmem, by simpa [foldAt, argMinFin] using h13⟩



end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# ModSrPhaseNative: Light-RAM Greedy & Multi-Test Linear Phase Selectors

1. **Single-Test Greedy Phase Selector (`srGreedyPhaseBody` / `srGreedyPhase_ends`)**:
   - Operates on a CSR adjacency table `(OFF, EDG, COST)` of `PhaseEdge V Q`s grouped by
     `max a b = v`, using a reusable `Q`-word buffer `BUF`.
   - Skips `BUF` zeroing/scanning on vertices with `deg(v) = 0` (`PHASE_OUT[v] := 0`), achieving
     exact step bound `100 * (V + Q * E + 1)` (`O(V + Q * |E|)`).
   - Computes the exact `greedyPhase edges` array into `PHASE_OUT[0..V)` and preserves all
     memory outside `[PHASE_OUT, PHASE_OUT + V)` and `[BUF, BUF + Q)`.
2. **Multi-Test Power-of-Two Weighted Phase Selector (`srMultiPhaseBody` / `srMultiPhase_ends`)**:
   - Operates on `m` CSR edge tables described at `TESTS_DESC[4*b .. 4*b+3]` (`OFF_b`, `EDG_b`,
     `COST_b`, `W_b = multiTestWeight tests b`), accumulating weighted edge costs lazily into `BUF`.
   - Runs in `130 * (m * V + V + Q * ∑_b E_b + 1)` steps (hence `O(m * (V + Q * |E|))`),
     computing the exact `multiTestGreedyPhase tests` array into `PHASE_OUT[0..V)` and preserving
     all memory outside `[PHASE_OUT, PHASE_OUT + V)` and `[BUF, BUF + Q)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light
open scoped BigOperators

/-! ## Section 1: Single-Test Greedy Linear Phase Selector (`srGreedyPhaseBody`) -/




/-! ## Section 2: Multi-Test Power-of-Two Weighted Phase Selector (`srMultiPhaseBody`) -/




/-- Descriptor bundle for `m` simultaneous CSR phase-edge tests in memory `μ`. -/
structure SrMultiPhaseInput (μ : ℕ → ℤ) (V Q m TESTS_DESC PHASE_OUT BUF : ℕ)
    {E_b : Fin m → ℕ} (tests : (b : Fin m) → Fin (E_b b) → PhaseEdge V Q) where
  OFF : Fin m → ℕ
  EDG : Fin m → ℕ
  COST : Fin m → ℕ
  csr : ∀ b : Fin m, SrPhaseCsr μ V Q (E_b b) (OFF b) (EDG b) (COST b) (tests b)
  desc_mem : ∀ b : Fin m,
    μ (TESTS_DESC + 4 * b.val) = (OFF b : ℤ) ∧
    μ (TESTS_DESC + 4 * b.val + 1) = (EDG b : ℤ) ∧
    μ (TESTS_DESC + 4 * b.val + 2) = (COST b : ℤ) ∧
    μ (TESTS_DESC + 4 * b.val + 3) = (multiTestWeight tests b : ℤ)
  disj_desc_ph : TESTS_DESC + 4 * m ≤ PHASE_OUT ∨ PHASE_OUT + V ≤ TESTS_DESC
  disj_desc_buf : TESTS_DESC + 4 * m ≤ BUF ∨ BUF + Q ≤ TESTS_DESC
  disj_off_ph : ∀ b : Fin m, OFF b + V + 1 ≤ PHASE_OUT ∨ PHASE_OUT + V ≤ OFF b
  disj_off_buf : ∀ b : Fin m, OFF b + V + 1 ≤ BUF ∨ BUF + Q ≤ OFF b
  disj_edg_ph : ∀ b : Fin m, EDG b + 2 * E_b b ≤ PHASE_OUT ∨ PHASE_OUT + V ≤ EDG b
  disj_edg_buf : ∀ b : Fin m, EDG b + 2 * E_b b ≤ BUF ∨ BUF + Q ≤ EDG b
  disj_cost_ph : ∀ b : Fin m, COST b + E_b b * Q ≤ PHASE_OUT ∨ PHASE_OUT + V ≤ COST b
  disj_cost_buf : ∀ b : Fin m, COST b + E_b b * Q ≤ BUF ∨ BUF + Q ≤ COST b



end APSPResearch.Modular.SharedRows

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


set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
open Light

/-- The heap reads of a native expression at the current state.
Locals are already initialized by the compiler's frame prologue. -/
def OracleNativeExpressionReads (σ : State) (ready : Set ℤ) : Expr → Prop
  | .const _ | .var _ => True
  | .op _ a b => OracleNativeExpressionReads σ ready a ∧ OracleNativeExpressionReads σ ready b
  | .load a => OracleNativeExpressionReads σ ready a ∧ a.val σ ∈ ready



def OracleNativeConditionReads (σ : State) (r : Set ℤ) : Cond → Prop
  | .lt a b | .eq a b => OracleNativeExpressionReads σ r a ∧ OracleNativeExpressionReads σ r b

def oracleLightDenseSpan (r : Set ℤ) (base len : ℤ) : Prop :=
  ∀ i : ℤ, 0 ≤ i → i < len → base+i ∈ r


/-- A native execution in which each heap read is covered by the incoming
initialized set or by a prior store, including stores inside callees.
The sets are proof data and add no instructions. -/
inductive OracleNativeInitializedExec (lim : Limits) (P : Program) :
    ℕ → Stmt → State → State → ℕ → Set ℤ → Set ℤ → Prop
  | skip {d σ r} : OracleNativeInitializedExec lim P d .skip σ σ 0 r r
  | set {d σ x e r} : e.Safe lim σ → OracleNativeExpressionReads σ r e →
      OracleNativeInitializedExec lim P d (.set x e) σ
        { σ with loc := Function.update σ.loc x (e.val σ) } (e.cost+1) r r
  | store {d σ a e r} : a.Safe lim σ → e.Safe lim σ → lim.Addr (a.val σ) →
      OracleNativeExpressionReads σ r a → OracleNativeExpressionReads σ r e →
      OracleNativeInitializedExec lim P d (.store a e) σ
        { σ with mem := Function.update σ.mem (a.val σ).toNat (e.val σ) }
        (a.cost+e.cost+1) r (insert (a.val σ) r)
  | seq {d σ σ' σ'' s₁ s₂ t₁ t₂ r r' r''} :
      OracleNativeInitializedExec lim P d s₁ σ σ' t₁ r r' →
      OracleNativeInitializedExec lim P d s₂ σ' σ'' t₂ r' r'' →
      OracleNativeInitializedExec lim P d (.seq s₁ s₂) σ σ'' (t₁+t₂) r r''
  | iteTrue {d σ σ' c s₁ s₂ t r r'} :
      c.Safe lim σ → c.Holds σ → OracleNativeConditionReads σ r c →
      OracleNativeInitializedExec lim P d s₁ σ σ' t r r' →
      OracleNativeInitializedExec lim P d (.ite c s₁ s₂) σ σ' (c.cost+1+t) r r'
  | iteFalse {d σ σ' c s₁ s₂ t r r'} :
      c.Safe lim σ → ¬ c.Holds σ → OracleNativeConditionReads σ r c →
      OracleNativeInitializedExec lim P d s₂ σ σ' t r r' →
      OracleNativeInitializedExec lim P d (.ite c s₁ s₂) σ σ' (c.cost+1+t) r r'
  | whileFalse {d σ c s r} :
      c.Safe lim σ → ¬ c.Holds σ → OracleNativeConditionReads σ r c →
      OracleNativeInitializedExec lim P d (.while c s) σ σ (c.cost+1) r r
  | whileTrue {d σ σ' σ'' c s t₁ t₂ r r' r''} :
      c.Safe lim σ → c.Holds σ → OracleNativeConditionReads σ r c →
      OracleNativeInitializedExec lim P d s σ σ' t₁ r r' →
      OracleNativeInitializedExec lim P d (.while c s) σ' σ'' t₂ r' r'' →
      OracleNativeInitializedExec lim P d (.while c s) σ σ'' (c.cost+1+t₁+t₂) r r''
  | call {d σ σ' p args x body t r r'} :
      (∀ e ∈ args, e.Safe lim σ) → (∀ e ∈ args, OracleNativeExpressionReads σ r e) →
      P[p]? = some body → d < lim.depth →
      OracleNativeInitializedExec lim P (d+1) body ⟨frame (args.map (·.val σ)),σ.mem⟩ σ' t r r' →
      OracleNativeInitializedExec lim P d (.call p args x) σ
        ⟨Function.update σ.loc x (σ'.loc 0),σ'.mem⟩ ((args.map Expr.cost).sum+2+t) r r'

theorem OracleNativeInitializedExec.exec
    {lim : Limits} {P : Program} {d t : ℕ} {s : Stmt} {σ σ' : State} {r r' : Set ℤ}
    (h : OracleNativeInitializedExec lim P d s σ σ' t r r') :
    Exec lim P d s σ σ' t := by
  induction h with
  | skip => exact .skip
  | set hs _ => exact .set hs
  | store ha he haddr _ _ => exact .store ha he haddr
  | seq _ _ h₁ h₂ => exact .seq h₁ h₂
  | iteTrue hs hc _ _ ih => exact .iteTrue hs hc ih
  | iteFalse hs hc _ _ ih => exact .iteFalse hs hc ih
  | whileFalse hs hc _ => exact .whileFalse hs hc
  | whileTrue hs hc _ _ _ h₁ h₂ => exact .whileTrue hs hc h₁ h₂
  | call hs _ hp hd _ ih => exact .call hs hp hd ih




namespace Frontier
/-- An initialized run of `s` from `σ` and live set `r`, within `T` steps, ending in a state and
live set that satisfy `Q`. -/
def IEnds (lim : Limits) (P : Program) (d : ℕ) (s : Stmt) (σ : State) (r : Set ℤ) (T : ℕ)
    (Q : State → Set ℤ → Prop) : Prop :=
  ∃ σ' c r', OracleNativeInitializedExec lim P d s σ σ' c r r' ∧ c ≤ T ∧ Q σ' r'


section Rules

variable {lim : Limits} {P : Program} {d : ℕ}

theorem IEnds.mono {s : Stmt} {σ : State} {r : Set ℤ} {T T' : ℕ} {Q Q' : State → Set ℤ → Prop}
    (h : IEnds lim P d s σ r T Q) (hT : T ≤ T') (hQ : ∀ σ' r', Q σ' r' → Q' σ' r') :
    IEnds lim P d s σ r T' Q' := by
  obtain ⟨σ', c, r', he, hc, hq⟩ := h
  exact ⟨σ', c, r', he, hc.trans hT, hQ _ _ hq⟩


theorem IEnds.skip {σ : State} {r : Set ℤ} {T : ℕ} {Q : State → Set ℤ → Prop} (h : Q σ r) :
    IEnds lim P d .skip σ r T Q :=
  ⟨σ, 0, r, .skip, Nat.zero_le _, h⟩

theorem IEnds.set {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr} {Q : State → Set ℤ → Prop}
    (hs : e.Safe lim σ) (hr : OracleNativeExpressionReads σ r e) (hT : e.cost+1 ≤ T)
    (h : Q { σ with loc := Function.update σ.loc x (e.val σ) } r) :
    IEnds lim P d (.set x e) σ r T Q :=
  ⟨_, _, r, .set hs hr, hT, h⟩

theorem IEnds.store {σ : State} {r : Set ℤ} {T : ℕ} {a e : Expr} {Q : State → Set ℤ → Prop}
    (ha : a.Safe lim σ) (he : e.Safe lim σ) (hA : lim.Addr (a.val σ))
    (hra : OracleNativeExpressionReads σ r a) (hre : OracleNativeExpressionReads σ r e)
    (hT : a.cost+e.cost+1 ≤ T)
    (h : Q { σ with mem := Function.update σ.mem (a.val σ).toNat (e.val σ) }
      (insert (a.val σ) r)) :
    IEnds lim P d (.store a e) σ r T Q :=
  ⟨_, _, _, .store ha he hA hra hre, hT, h⟩

/-- Sequencing: the rest gets the steps that are left. -/
theorem IEnds.seq {σ : State} {r : Set ℤ} {T : ℕ} {s₁ s₂ : Stmt} {Q : State → Set ℤ → Prop}
    (T₁ : ℕ) {Q₁ : State → Set ℤ → Prop} (h₁ : IEnds lim P d s₁ σ r T₁ Q₁)
    (h₂ : ∀ σ' r', Q₁ σ' r' → IEnds lim P d s₂ σ' r' (T-T₁) Q) (hT : T₁ ≤ T) :
    IEnds lim P d (s₁ ;; s₂) σ r T Q := by
  obtain ⟨σ₁, c₁, r₁, e₁, hc₁, hq₁⟩ := h₁
  obtain ⟨σ₂, c₂, r₂, e₂, hc₂, hq₂⟩ := h₂ σ₁ r₁ hq₁
  exact ⟨σ₂, c₁+c₂, r₂, .seq e₁ e₂, by omega, hq₂⟩

theorem IEnds.ite {σ : State} {r : Set ℤ} {T : ℕ} {c : Cond} {s₁ s₂ : Stmt}
    {Q : State → Set ℤ → Prop} (hs : c.Safe lim σ) (hr : OracleNativeConditionReads σ r c)
    (h₁ : c.Holds σ → IEnds lim P d s₁ σ r (T-(c.cost+1)) Q)
    (h₂ : ¬ c.Holds σ → IEnds lim P d s₂ σ r (T-(c.cost+1)) Q) (hT : c.cost+1 ≤ T) :
    IEnds lim P d (.ite c s₁ s₂) σ r T Q := by
  by_cases hc : c.Holds σ
  · obtain ⟨σ', t, r', he, ht, hq⟩ := h₁ hc
    exact ⟨σ', _, r', .iteTrue hs hc hr he, by omega, hq⟩
  · obtain ⟨σ', t, r', he, ht, hq⟩ := h₂ hc
    exact ⟨σ', _, r', .iteFalse hs hc hr he, by omega, hq⟩

/-- Loops with a counted invariant. -/
theorem IEnds.while {σ : State} {r : Set ℤ} {c : Cond} {s : Stmt} {Q : State → Set ℤ → Prop}
    (I : ℕ → State → Set ℤ → Prop) (n b : ℕ) (hI : I 0 σ r)
    (hs : ∀ i σ r, i < n → I i σ r → c.Safe lim σ ∧ c.Holds σ ∧
      OracleNativeConditionReads σ r c ∧ IEnds lim P d s σ r b (I (i+1)))
    (hn : ∀ σ r, I n σ r → c.Safe lim σ ∧ ¬ c.Holds σ ∧ OracleNativeConditionReads σ r c ∧
      Q σ r) :
    IEnds lim P d (.while c s) σ r (n*(c.cost+1+b)+(c.cost+1)) Q := by
  have aux : ∀ j i σ r, i+j = n → I i σ r →
      IEnds lim P d (.while c s) σ r (j*(c.cost+1+b)+(c.cost+1)) Q := by
    intro j
    induction j with
    | zero =>
      intro i σ r hij hi
      obtain rfl : i = n := by omega
      obtain ⟨h1, h2, h3, h4⟩ := hn σ r hi
      exact ⟨σ, _, r, .whileFalse h1 h2 h3, by simp, h4⟩
    | succ j ih =>
      intro i σ r hij hi
      obtain ⟨h1, h2, h3, σ', k₁, r', he₁, hk₁, hi'⟩ := hs i σ r (by omega) hi
      obtain ⟨σ'', k₂, r'', he₂, hk₂, hq⟩ := ih (i+1) σ' r' (by omega) hi'
      refine ⟨σ'', _, r'', .whileTrue h1 h2 h3 he₁ he₂, ?_, hq⟩
      rw [Nat.succ_mul]
      omega
  simpa using aux n 0 σ r (by omega) hI

/-- **Counting loops**, as `Ends.for`. -/
theorem IEnds.for {σ : State} {r : Set ℤ} {i : ℕ} {hi : Expr} {body : Stmt} {T : ℕ}
    {Q : State → Set ℤ → Prop}
    (I : ℕ → State → Set ℤ → Prop) (n b : ℕ)
    (start : I 0 { σ with loc := Function.update σ.loc i 0 } r)
    (round : ∀ (j : ℕ) (σ : State) (r : Set ℤ), j < n → σ.loc i = j → I j σ r →
      IEnds lim P d body σ r b fun σ' r' =>
        σ'.loc i = j ∧ I (j+1) { σ' with loc := Function.update σ'.loc i ((j : ℤ)+1) } r')
    (done : ∀ σ r, σ.loc i = (n : ℤ) → I n σ r → Q σ r)
    (bound : ∀ (j : ℕ) (σ : State) (r : Set ℤ), j ≤ n → σ.loc i = j → I j σ r →
      hi.Safe lim σ ∧ hi.val σ = n ∧ OracleNativeExpressionReads σ r hi)
    (hn : (n : ℤ) ≤ lim.word) (hT : n*(hi.cost+b+7)+hi.cost+5 ≤ T) :
    IEnds lim P d (Stmt.for i hi body) σ r T Q := by
  have h0 : (0 : ℤ) ≤ lim.word := le_trans (Int.natCast_nonneg n) hn
  refine IEnds.seq 2 (IEnds.set (e := k 0) (by simpa using h0) trivial (by simp) (Q := fun σ' r' =>
    σ' = { σ with loc := Function.update σ.loc i 0 } ∧ r' = r) ⟨by simp [Expr.val], rfl⟩) ?_ (by omega)
  rintro σ₀ r₀ ⟨rfl, rfl⟩
  have hW := IEnds.while (lim := lim) (P := P) (d := d) (c := v i <' hi)
    (s := body ;; .set i (v i +' k 1)) (Q := Q)
    (fun j σ r => σ.loc i = j ∧ I j σ r) n (b+4) ⟨by simp, start⟩ ?_ ?_
  · refine hW.mono ?_ (fun _ _ h => h)
    simp only [Cond.cost, Expr.cost]
    have : n*(1+hi.cost+1+1+(b+4))+(1+hi.cost+1+1) = n*(hi.cost+b+7)+hi.cost+3 := by ring
    omega
  · rintro j σ r hj ⟨hc, hI⟩
    obtain ⟨hs, hv, hrd⟩ := bound j σ r hj.le hc hI
    refine ⟨⟨trivial, hs⟩, ?_, ⟨trivial, hrd⟩, ?_⟩
    · change σ.loc i < hi.val σ
      rw [hc, hv]
      exact_mod_cast hj
    · refine IEnds.seq b ((round j σ r hj hc hI).mono le_rfl (fun _ _ h => h)) ?_ (by omega)
      rintro σ' r' ⟨hc', hI'⟩
      have hval : (v i +' k 1).val σ' = (j : ℤ)+1 := by simp [Expr.val, Op.eval, hc']
      have hj' : (j : ℤ)+1 ≤ n := by exact_mod_cast hj
      refine IEnds.set ⟨trivial, ?_, ?_⟩ ⟨trivial, trivial⟩ (by simp [Expr.cost]) ⟨?_, ?_⟩
      · change ((1 : ℕ) : ℤ) ≤ lim.word
        push_cast
        omega
      · change |(v i +' k 1).val σ'| ≤ lim.word
        rw [hval, abs_of_nonneg (by omega)]
        omega
      · simp [hc']
      · rw [hval]
        exact_mod_cast hI'
  · rintro σ r ⟨hc, hI⟩
    obtain ⟨hs, hv, hrd⟩ := bound n σ r le_rfl hc hI
    refine ⟨⟨trivial, hs⟩, ?_, ⟨trivial, hrd⟩, done σ r hc hI⟩
    change ¬ σ.loc i < hi.val σ
    rw [hc, hv]
    exact lt_irrefl _





/-! ### Frame forms -/









end Rules

section BankAllocRules
variable {lim : Limits} {P : Program} {d : ℕ}

theorem IEnds.whileVar {σ : State} {r : Set ℤ} {c : Cond} {s : Stmt} {Q : State → Set ℤ → Prop}
    (I : ℕ → State → Set ℤ → Prop) (n : ℕ) (b : ℕ → ℕ) (hI : I 0 σ r)
    (hs : ∀ i σ r, i < n → I i σ r → c.Safe lim σ ∧ c.Holds σ ∧
      OracleNativeConditionReads σ r c ∧ IEnds lim P d s σ r (b i) (I (i+1)))
    (hn : ∀ σ r, I n σ r → c.Safe lim σ ∧ ¬ c.Holds σ ∧ OracleNativeConditionReads σ r c ∧
      Q σ r) :
    IEnds lim P d (.while c s) σ r ((∑ i ∈ Finset.range n, (c.cost+1+b i))+(c.cost+1)) Q := by
  have aux : ∀ j i σ r, i+j = n → I i σ r →
      IEnds lim P d (.while c s) σ r ((∑ q ∈ Finset.range j, (c.cost+1+b (i+q)))+(c.cost+1)) Q := by
    intro j
    induction j with
    | zero =>
      intro i σ r hij hi
      obtain rfl : i = n := by omega
      obtain ⟨h1,h2,h3,h4⟩ := hn σ r hi
      exact ⟨σ,_,r,.whileFalse h1 h2 h3,by simp,h4⟩
    | succ j ih =>
      intro i σ r hij hi
      obtain ⟨h1,h2,h3,σ',k₁,r',he₁,hk₁,hi'⟩ := hs i σ r (by omega) hi
      obtain ⟨σ'',k₂,r'',he₂,hk₂,hq⟩ := ih (i+1) σ' r' (by omega) hi'
      refine ⟨σ'',_,r'',.whileTrue h1 h2 h3 he₁ he₂,?_,hq⟩
      rw [Finset.sum_range_succ']
      have e : ∑ q ∈ Finset.range j, (c.cost+1+b (i+1+q)) =
          ∑ q ∈ Finset.range j, (c.cost+1+b (i+(q+1))) :=
        Finset.sum_congr rfl fun q _ => by rw [show i+1+q = i+(q+1) by omega]
      rw [e] at hk₂
      simp only [Nat.add_zero]
      omega
  simpa using aux n 0 σ r (by omega) hI

/-- Counting loops whose round `j` takes at most `b j` steps. -/
theorem IEnds.forVar {σ : State} {r : Set ℤ} {i : ℕ} {hi : Expr} {body : Stmt} {T : ℕ}
    {Q : State → Set ℤ → Prop}
    (I : ℕ → State → Set ℤ → Prop) (n : ℕ) (b : ℕ → ℕ)
    (start : I 0 { σ with loc := Function.update σ.loc i 0 } r)
    (round : ∀ (j : ℕ) (σ : State) (r : Set ℤ), j < n → σ.loc i = j → I j σ r →
      IEnds lim P d body σ r (b j) fun σ' r' =>
        σ'.loc i = j ∧ I (j+1) { σ' with loc := Function.update σ'.loc i ((j : ℤ)+1) } r')
    (done : ∀ σ r, σ.loc i = (n : ℤ) → I n σ r → Q σ r)
    (bound : ∀ (j : ℕ) (σ : State) (r : Set ℤ), j ≤ n → σ.loc i = j → I j σ r →
      hi.Safe lim σ ∧ hi.val σ = n ∧ OracleNativeExpressionReads σ r hi)
    (hn : (n : ℤ) ≤ lim.word)
    (hT : (∑ j ∈ Finset.range n, (hi.cost+b j+7))+hi.cost+5 ≤ T) :
    IEnds lim P d (Stmt.for i hi body) σ r T Q := by
  have h0 : (0 : ℤ) ≤ lim.word := le_trans (Int.natCast_nonneg n) hn
  refine IEnds.seq 2 (IEnds.set (e := k 0) (by simpa using h0) trivial (by simp) (Q := fun σ' r' =>
    σ' = { σ with loc := Function.update σ.loc i 0 } ∧ r' = r) ⟨by simp [Expr.val], rfl⟩) ?_ (by omega)
  rintro σ₀ r₀ ⟨rfl, rfl⟩
  have hW := IEnds.whileVar (lim := lim) (P := P) (d := d) (c := v i <' hi)
    (s := body ;; .set i (v i +' k 1)) (Q := Q)
    (fun j σ r => σ.loc i = j ∧ I j σ r) n (fun j => b j+4) ⟨by simp, start⟩ ?_ ?_
  · refine hW.mono ?_ (fun _ _ h => h)
    simp only [Cond.cost, Expr.cost]
    have e : ∑ j ∈ Finset.range n, (1+hi.cost+1+1+(b j+4)) =
        ∑ j ∈ Finset.range n, (hi.cost+b j+7) :=
      Finset.sum_congr rfl fun j _ => by ring
    omega
  · rintro j σ r hj ⟨hc, hI⟩
    obtain ⟨hs, hv, hrd⟩ := bound j σ r hj.le hc hI
    refine ⟨⟨trivial, hs⟩, ?_, ⟨trivial, hrd⟩, ?_⟩
    · change σ.loc i < hi.val σ
      rw [hc, hv]
      exact_mod_cast hj
    · refine IEnds.seq (b j) ((round j σ r hj hc hI).mono le_rfl (fun _ _ h => h)) ?_ (by omega)
      rintro σ' r' ⟨hc', hI'⟩
      have hval : (v i +' k 1).val σ' = (j : ℤ)+1 := by simp [Expr.val, Op.eval, hc']
      have hj' : (j : ℤ)+1 ≤ n := by exact_mod_cast hj
      refine IEnds.set ⟨trivial, ?_, ?_⟩ ⟨trivial, trivial⟩ (by simp only [Expr.cost]; omega) ⟨?_, ?_⟩
      · change ((1 : ℕ) : ℤ) ≤ lim.word
        push_cast
        omega
      · change |(v i +' k 1).val σ'| ≤ lim.word
        rw [hval, abs_of_nonneg (by omega)]
        omega
      · simp [hc']
      · rw [hval]
        exact_mod_cast hI'
  · rintro σ r ⟨hc, hI⟩
    obtain ⟨hs, hv, hrd⟩ := bound n σ r le_rfl hc hI
    refine ⟨⟨trivial, hs⟩, ?_, ⟨trivial, hrd⟩, done σ r hc hI⟩
    change ¬ σ.loc i < hi.val σ
    rw [hc, hv]
    exact lt_irrefl _




end BankAllocRules

namespace H2q3s5

open Light

noncomputable section

set_option linter.unusedSectionVars false

section Then

variable {lim : Limits} {P : Program} {d : ℕ}

/-- `x := e ; s` on an arbitrary state. -/
theorem IEnds.setThenP5 {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} (z : ℤ) (hs : e.Safe lim σ) (hv : e.val σ = z)
    (hr : OracleNativeExpressionReads σ r e) (hT : e.cost+1 ≤ T)
    (h : IEnds lim P d s { σ with loc := Function.update σ.loc x z } r (T-(e.cost+1)) Q) :
    IEnds lim P d (.set x e ;; s) σ r T Q :=
  IEnds.seq _ (IEnds.set (Q := fun σ' r' => σ' = { σ with loc := Function.update σ.loc x z } ∧
    r' = r) hs hr le_rfl ⟨by rw [hv], rfl⟩) (by rintro _ _ ⟨rfl, rfl⟩; exact h) hT



end Then

/-- Safe, with value `z`, reading live cells. -/
def IPR (lim : Limits) (σ : State) (r : Set ℤ) (e : Expr) (z : ℤ) : Prop :=
  e.Safe lim σ ∧ e.val σ = z ∧ OracleNativeExpressionReads σ r e

/-- A test that is safe, holds iff `t`, and reads only live cells. -/
def ICR (lim : Limits) (σ : State) (r : Set ℤ) (c : Cond) (t : Prop) : Prop :=
  c.Safe lim σ ∧ (c.Holds σ ↔ t) ∧ OracleNativeConditionReads σ r c

section Rules

variable {lim : Limits} {σ : State} {r : Set ℤ}

theorem IPR.var {x : ℕ} {z : ℤ} (h : σ.loc x = z) : IPR lim σ r (v x) z :=
  ⟨trivial,h,trivial⟩

theorem IPR.const {n : ℕ} (h : (n : ℤ) ≤ lim.word) : IPR lim σ r (k n) n :=
  ⟨h,rfl,trivial⟩

theorem IPR.add {a b : Expr} {za zb : ℤ} (ha : IPR lim σ r a za) (hb : IPR lim σ r b zb)
    (h : |za+zb| ≤ lim.word) : IPR lim σ r (a +' b) (za+zb) := by
  obtain ⟨a1,a2,a3⟩ := ha
  obtain ⟨b1,b2,b3⟩ := hb
  exact ⟨⟨a1,b1,by simp only [Op.eval,a2,b2]; exact h⟩,by simp only [Expr.val,Op.eval,a2,b2],⟨a3,b3⟩⟩

theorem IPR.sub {a b : Expr} {za zb : ℤ} (ha : IPR lim σ r a za) (hb : IPR lim σ r b zb)
    (h : |za-zb| ≤ lim.word) : IPR lim σ r (a -' b) (za-zb) := by
  obtain ⟨a1,a2,a3⟩ := ha
  obtain ⟨b1,b2,b3⟩ := hb
  exact ⟨⟨a1,b1,by simp only [Op.eval,a2,b2]; exact h⟩,by simp only [Expr.val,Op.eval,a2,b2],⟨a3,b3⟩⟩

theorem IPR.mul {a b : Expr} {za zb : ℤ} (ha : IPR lim σ r a za) (hb : IPR lim σ r b zb)
    (h : |za*zb| ≤ lim.word) : IPR lim σ r (a *' b) (za*zb) := by
  obtain ⟨a1,a2,a3⟩ := ha
  obtain ⟨b1,b2,b3⟩ := hb
  exact ⟨⟨a1,b1,by simp only [Op.eval,a2,b2]; exact h⟩,by simp only [Expr.val,Op.eval,a2,b2],⟨a3,b3⟩⟩

theorem IPR.load {a : Expr} {z : ℕ} {w : ℤ} (ha : IPR lim σ r a z) (hz : z < lim.space)
    (hm : σ.mem z = w) (hl : (z : ℤ) ∈ r) : IPR lim σ r (M a) w := by
  obtain ⟨a1,a2,a3⟩ := ha
  refine ⟨⟨a1,?_⟩,?_,⟨a3,?_⟩⟩
  · rw [a2]; exact ⟨by positivity,by exact_mod_cast hz⟩
  · simp only [Expr.val,a2,Int.toNat_natCast,hm]
  · rw [a2]; exact hl



/-- Natural-number forms. -/
theorem IPR.addN {a b : Expr} {za zb : ℕ} (ha : IPR lim σ r a za) (hb : IPR lim σ r b zb)
    (h : ((za+zb : ℕ) : ℤ) ≤ lim.word) : IPR lim σ r (a +' b) ((za+zb : ℕ) : ℤ) := by
  have := IPR.add ha hb (by rw [abs_of_nonneg (by positivity)]; push_cast at h; exact h)
  push_cast; exact this

theorem IPR.mulN {a b : Expr} {za zb : ℕ} (ha : IPR lim σ r a za) (hb : IPR lim σ r b zb)
    (h : ((za*zb : ℕ) : ℤ) ≤ lim.word) : IPR lim σ r (a *' b) ((za*zb : ℕ) : ℤ) := by
  have := IPR.mul ha hb (by rw [abs_of_nonneg (by positivity)]; push_cast at h; exact h)
  push_cast; exact this

theorem IPR.subN {a b : Expr} {za zb : ℕ} (ha : IPR lim σ r a za) (hb : IPR lim σ r b zb)
    (hle : zb ≤ za) (h : (za : ℤ) ≤ lim.word) : IPR lim σ r (a -' b) ((za-zb : ℕ) : ℤ) := by
  have := IPR.sub ha hb (by rw [abs_of_nonneg (by omega)]; omega)
  rw [Nat.cast_sub hle]; exact this

theorem ICR.lt {a b : Expr} {za zb : ℤ} (ha : IPR lim σ r a za) (hb : IPR lim σ r b zb) :
    ICR lim σ r (a <' b) (za < zb) := by
  obtain ⟨a1,a2,a3⟩ := ha
  obtain ⟨b1,b2,b3⟩ := hb
  exact ⟨⟨a1,b1⟩,by simp only [Cond.Holds,a2,b2],⟨a3,b3⟩⟩

theorem ICR.eq {a b : Expr} {za zb : ℤ} (ha : IPR lim σ r a za) (hb : IPR lim σ r b zb) :
    ICR lim σ r (a =' b) (za = zb) := by
  obtain ⟨a1,a2,a3⟩ := ha
  obtain ⟨b1,b2,b3⟩ := hb
  exact ⟨⟨a1,b1⟩,by simp only [Cond.Holds,a2,b2],⟨a3,b3⟩⟩


end Rules

section Stmts

variable {lim : Limits} {P : Program} {d : ℕ}

/-- `x := e ; s`. -/
theorem IEnds.setI {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} {z : ℤ} (he : IPR lim σ r e z) (hT : e.cost+1 ≤ T)
    (h : ∀ σ' : State, σ'.loc x = z → (∀ y, y ≠ x → σ'.loc y = σ.loc y) → σ'.mem = σ.mem →
      IEnds lim P d s σ' r (T-(e.cost+1)) Q) :
    IEnds lim P d (.set x e ;; s) σ r T Q :=
  IEnds.setThenP5 z he.1 he.2.1 he.2.2 hT
    (h _ (by simp) (fun y hy => by simp [Function.update_apply,hy]) rfl)

/-- `x := e` (last statement). -/
theorem IEnds.setL {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr} {Q : State → Set ℤ → Prop}
    {z : ℤ} (he : IPR lim σ r e z) (hT : e.cost+1 ≤ T)
    (h : ∀ σ' : State, σ'.loc x = z → (∀ y, y ≠ x → σ'.loc y = σ.loc y) → σ'.mem = σ.mem →
      Q σ' r) :
    IEnds lim P d (.set x e) σ r T Q := by
  refine IEnds.set he.1 he.2.2 hT ?_
  rw [he.2.1]
  exact h _ (by simp) (fun y hy => by simp [Function.update_apply,hy]) rfl


/-- `mem[a] := e` (last statement). -/
theorem IEnds.storeL {σ : State} {r : Set ℤ} {T : ℕ} {a e : Expr}
    {Q : State → Set ℤ → Prop} {b : ℕ} {z : ℤ} (ha : IPR lim σ r a (b : ℤ)) (he : IPR lim σ r e z)
    (hb : b < lim.space) (hT : a.cost+e.cost+1 ≤ T)
    (h : ∀ σ' : State, σ'.loc = σ.loc → σ'.mem b = z → (∀ y, y ≠ b → σ'.mem y = σ.mem y) →
      Q σ' (insert (b : ℤ) r)) :
    IEnds lim P d (.store a e) σ r T Q := by
  refine IEnds.store ha.1 he.1 ?_ ha.2.2 he.2.2 hT ?_
  · rw [ha.2.1]; exact ⟨Int.natCast_nonneg b,by exact_mod_cast hb⟩
  · rw [ha.2.1,he.2.1,Int.toNat_natCast]
    exact h _ rfl (by simp) (fun y hy => by simp [Function.update_apply,hy])


/-- `if c then s₁ else s₂ ; s`, both branches with the same postcondition. -/
theorem IEnds.iteI {σ : State} {r : Set ℤ} {T : ℕ} {c : Cond} {s₁ s₂ s : Stmt} {t : Prop}
    {Q Q₁ : State → Set ℤ → Prop} (T₁ : ℕ) (hc : ICR lim σ r c t)
    (h₁ : t → IEnds lim P d s₁ σ r T₁ Q₁) (h₂ : ¬ t → IEnds lim P d s₂ σ r T₁ Q₁)
    (hT : c.cost+1+T₁ ≤ T)
    (h : ∀ σ' r', Q₁ σ' r' → IEnds lim P d s σ' r' (T-(c.cost+1+T₁)) Q) :
    IEnds lim P d (.ite c s₁ s₂ ;; s) σ r T Q := by
  refine IEnds.seq (c.cost+1+T₁) (IEnds.ite hc.1 hc.2.2 (fun h' => ?_) (fun h' => ?_) (by omega)) h hT
  · exact (h₁ (hc.2.1.mp h')).mono (by omega) (fun _ _ h => h)
  · exact (h₂ (fun ht => h' (hc.2.1.mpr ht))).mono (by omega) (fun _ _ h => h)

/-- `if c then s₁ else s₂` (last statement). -/
theorem IEnds.iteL {σ : State} {r : Set ℤ} {T : ℕ} {c : Cond} {s₁ s₂ : Stmt} {t : Prop}
    {Q : State → Set ℤ → Prop} (hc : ICR lim σ r c t)
    (h₁ : t → IEnds lim P d s₁ σ r (T-(c.cost+1)) Q) (h₂ : ¬ t → IEnds lim P d s₂ σ r (T-(c.cost+1)) Q)
    (hT : c.cost+1 ≤ T) :
    IEnds lim P d (.ite c s₁ s₂) σ r T Q :=
  IEnds.ite hc.1 hc.2.2 (fun h' => h₁ (hc.2.1.mp h')) (fun h' => h₂ (fun ht => h' (hc.2.1.mpr ht))) hT

/-- A statement followed by more. -/
theorem IEnds.thenI {σ : State} {r : Set ℤ} {T : ℕ} {s₁ s : Stmt} {Q Q₁ : State → Set ℤ → Prop}
    (T₁ : ℕ) (h₁ : IEnds lim P d s₁ σ r T₁ Q₁) (hT : T₁ ≤ T)
    (h : ∀ σ' r', Q₁ σ' r' → IEnds lim P d s σ' r' (T-T₁) Q) :
    IEnds lim P d (s₁ ;; s) σ r T Q :=
  IEnds.seq T₁ h₁ h hT

end Stmts

end

end H2q3s5

def h2Q3NSorted (rows : List (List ℤ)) : List (List ℤ) :=
  rows.insertionSort fun a b => a ≤ b


/-! ## Leaves on the samples record -/

/-- The read-only inputs of the owners procedures: the samples record of `o` at `o.r₀` (all
below `o.fr₀`). Procedures write only at or above `o.fr₀`, so the environment persists. -/

theorem h2q3ngk_sorted_length (R : List (List ℤ)) : (h2Q3NSorted R).length = R.length :=
  (List.perm_insertionSort _ _).length_eq

end Frontier
end APSPResearch

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink + linreal)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true

-- proof-shrink (lincert + CSE)

@[expose] public section


/-!
# H2 / Q3, the record sort: word copy
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam H2q3s5

noncomputable section

/-- `mem[D+j] := mem[S+j]`, `j < n` (`sr`, `dr`, `nr` hold `S`, `D`, `n`; counter `jr`). -/
def h2q3sCopy (sr dr nr jr : ℕ) : Stmt :=
  Stmt.for jr (v nr) (.store (v dr +' v jr) (M (v sr +' v jr)))

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3s_copy {σ : State} {r : Set ℤ} {sr dr nr jr S D n : ℕ} (hS : Std lim)
    (hs : σ.loc sr = S) (hd : σ.loc dr = D) (hn : σ.loc nr = n)
    (h1 : jr ≠ sr) (h2 : jr ≠ dr) (h3 : jr ≠ nr)
    (hsrc : ∀ j < n, S+j < lim.space ∧ ((S+j : ℕ) : ℤ) ∈ r)
    (hdis : S+n ≤ D ∨ D+n ≤ S) (hsp : D+n ≤ lim.space) :
    IEnds lim P d (h2q3sCopy sr dr nr jr) σ r (40*n+20) fun σ' r' =>
      (∀ x, x ≠ jr → σ'.loc x = σ.loc x) ∧
      (∀ j < n, σ'.mem (D+j) = σ.mem (S+j)) ∧
      (∀ z, (z < D ∨ D+n ≤ z) → σ'.mem z = σ.mem z) ∧
      r ⊆ r' ∧ ∀ j < n, ((D+j : ℕ) : ℤ) ∈ r' := by
  have hw := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have hnw : (n : ℤ) ≤ lim.word := cS n (by omega)
  unfold h2q3sCopy
  refine IEnds.for (fun j σ1 r1 => (∀ x, x ≠ jr → σ1.loc x = σ.loc x) ∧
      (∀ i < j, σ1.mem (D+i) = σ.mem (S+i)) ∧
      (∀ z, (z < D ∨ D+j ≤ z) → σ1.mem z = σ.mem z) ∧
      r ⊆ r1 ∧ ∀ i < j, ((D+i : ℕ) : ℤ) ∈ r1) n 30 ?_ ?_ ?_ ?_ hnw ?_
  · exact ⟨fun x hx => by simp [Function.update_apply, hx], fun i hi => by omega, fun z _ => rfl,
      subset_rfl, fun i hi => by omega⟩
  · rintro j σ1 r1 hj hl ⟨hloc, hm, hout, hr, hl1⟩
    have a_s : σ1.loc sr = S := by rw [hloc sr (Ne.symm h1)]; exact hs
    have a_d : σ1.loc dr = D := by rw [hloc dr (Ne.symm h2)]; exact hd
    obtain ⟨hs1, hs2⟩ := hsrc j hj
    have msh : σ1.mem (S+j) = σ.mem (S+j) := hout _ (by omega)
    have haddr : IPR lim σ1 r1 (v dr +' v jr) ((D+j : ℕ) : ℤ) :=
      IPR.addN (IPR.var a_d) (IPR.var hl) (cS _ (by omega))
    have hval : IPR lim σ1 r1 (M (v sr +' v jr)) (σ.mem (S+j)) :=
      IPR.load (IPR.addN (IPR.var a_s) (IPR.var hl) (cS _ (by omega))) hs1 msh (hr hs2)
    refine IEnds.storeL (b := D+j) haddr hval (by omega) (by simp [Expr.cost])
      fun σ2 sl sm sm' => ?_
    refine ⟨by rw [sl]; exact hl, fun x hx => ?_, fun i hi => ?_, fun z hz => ?_,
      hr.trans (Set.subset_insert _ _), fun i hi => ?_⟩
    · simp only [Function.update_apply, if_neg hx]; rw [sl]; exact hloc x hx
    · show σ2.mem (D+i) = _
      by_cases hij : i = j
      · subst hij; exact sm
      · rw [sm' _ (by omega)]; exact hm i (by omega)
    · show σ2.mem z = _
      rw [sm' z (by omega)]; exact hout z (by omega)
    · by_cases hij : i = j
      · subst hij; exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (hl1 i (by omega))
  · intro σ1 r1 hl ⟨hloc, hm, hout, hr, hl1⟩
    exact ⟨hloc, hm, fun z hz => hout z hz, hr, hl1⟩
  · intro j σ1 r1 hj hl ⟨hloc, hm, hout, hr, hl1⟩
    exact ⟨trivial, by simpa [Expr.val] using (hloc nr (Ne.symm h3)).trans hn, trivial⟩
  · simp [Expr.cost]; nlinarith

end

end

end Frontier
end APSPResearch

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink + linreal)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true

-- proof-shrink (lincert + CSE)

@[expose] public section


/-!
# H2 / Q3, the record sort: the word-by-word comparison of two records
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam H2q3s5

noncomputable section

theorem h2q3s_lex_lt : ∀ (j : ℕ) (x y : List ℤ) (hx : j < x.length) (hy : j < y.length),
    x.take j = y.take j → x[j] < y[j] → x < y
  | 0, a :: xs, b :: ys, hx, hy, _, h => by
    exact List.cons_lt_cons_iff.mpr (Or.inl (by simpa using h))
  | j+1, a :: xs, b :: ys, hx, hy, he, h => by
    simp only [List.take_succ_cons, List.cons.injEq] at he
    have := h2q3s_lex_lt j xs ys (by simpa using hx) (by simpa using hy) he.2 (by simpa using h)
    exact List.cons_lt_cons_iff.mpr (Or.inr ⟨he.1, this⟩)

/-- Compare the records at `lp = v 10`, `rp = v 11` (width `v 1`): `v 12 := 1` if left `≤` right,
else `0`. -/
def h2q3sCmp : Stmt :=
  .set 12 (k 2) ;;
  Stmt.for 16 (v 1) (.ite (v 12 =' k 2)
    (.set 17 (M (v 10 +' v 16)) ;; .set 18 (M (v 11 +' v 16)) ;;
      .ite (v 17 <' v 18) (.set 12 (k 1)) (.ite (v 18 <' v 17) (.set 12 (k 0)) .skip)) .skip) ;;
  .ite (v 12 =' k 2) (.set 12 (k 1)) .skip

/-- The loop invariant of the comparison after `j` words. -/
def h2q3sCmpI (x y : List ℤ) (σ0 : State) (r : Set ℤ) (j : ℕ) (σ2 : State) (r2 : Set ℤ) : Prop :=
  (∀ q, q ≠ 12 → q ≠ 16 → q ≠ 17 → q ≠ 18 → σ2.loc q = σ0.loc q) ∧
    σ2.mem = σ0.mem ∧ r ⊆ r2 ∧
    ((σ2.loc 12 = 2 ∧ x.take j = y.take j) ∨ (σ2.loc 12 = 1 ∧ x < y) ∨ (σ2.loc 12 = 0 ∧ y < x))

theorem h2q3sCmpI_next {x y : List ℤ} {σ0 σ5 : State} {r r2 : Set ℤ} {j : ℕ}
    (h16 : σ5.loc 16 = j)
    (hq : ∀ q, q ≠ 12 → q ≠ 16 → q ≠ 17 → q ≠ 18 → σ5.loc q = σ0.loc q) (hm : σ5.mem = σ0.mem)
    (hr : r ⊆ r2)
    (hc : (σ5.loc 12 = 2 ∧ x.take (j+1) = y.take (j+1)) ∨ (σ5.loc 12 = 1 ∧ x < y) ∨
      (σ5.loc 12 = 0 ∧ y < x)) :
    σ5.loc 16 = j ∧ h2q3sCmpI x y σ0 r (j+1) { σ5 with loc := Function.update σ5.loc 16 ((j : ℤ)+1) } r2 := by
  refine ⟨h16, fun q h12 h16' h17 h18 => ?_, hm, hr, ?_⟩
  · simp only [Function.update_apply, if_neg h16']; exact hq q h12 h16' h17 h18
  · simpa [Function.update_apply] using hc

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 1000000 in
theorem h2q3s_cmp {σ : State} {r : Set ℤ} {w P1 P2 : ℕ} {x y : List ℤ} (hS : Std lim)
    (l1 : σ.loc 1 = w) (l10 : σ.loc 10 = P1) (l11 : σ.loc 11 = P2) (hww : (w : ℤ) ≤ lim.word)
    (hx : x.length = w) (hy : y.length = w) (sx : Seg σ.mem P1 x) (sy : Seg σ.mem P2 y)
    (lx : ∀ j < w, P1+j < lim.space ∧ ((P1+j : ℕ) : ℤ) ∈ r)
    (ly : ∀ j < w, P2+j < lim.space ∧ ((P2+j : ℕ) : ℤ) ∈ r) :
    IEnds lim P d h2q3sCmp σ r (60*w+40) fun σ' r' =>
      (∀ q, q ≠ 12 → q ≠ 16 → q ≠ 17 → q ≠ 18 → σ'.loc q = σ.loc q) ∧
      σ'.loc 12 = (if x ≤ y then 1 else 0) ∧ σ'.mem = σ.mem ∧ r ⊆ r' := by
  have hw := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  unfold h2q3sCmp
  refine IEnds.setI (IPR.const (n := 2) (by omega)) (by simp [Expr.cost]) fun σ1 s1 sl1 sm1 => ?_
  have f1 : σ1.loc 1 = w := by rw [sl1 1 (by omega)]; exact l1
  have f10 : σ1.loc 10 = P1 := by rw [sl1 10 (by omega)]; exact l10
  have f11 : σ1.loc 11 = P2 := by rw [sl1 11 (by omega)]; exact l11
  have m1 : σ1.mem = σ.mem := sm1
  refine IEnds.thenI (Q₁ := h2q3sCmpI x y σ1 r w) (48*w+6) ?_ (by simp [Expr.cost]; omega) ?_
  · refine IEnds.for (h2q3sCmpI x y σ1 r) w 40 ?_ ?_ ?_ ?_ hww (by simp [Expr.cost]; omega)
    · exact ⟨fun q _ h16 _ _ => by simp [Function.update_apply, h16], rfl, subset_rfl,
        Or.inl ⟨s1, by simp⟩⟩
    · rintro j σ2 r2 hj hl ⟨hloc, hmem, hr, hcase⟩
      have g1 : σ2.loc 1 = w := by rw [hloc 1 (by omega) (by omega) (by omega) (by omega)]; exact f1
      have g10 : σ2.loc 10 = P1 := by rw [hloc 10 (by omega) (by omega) (by omega) (by omega)]; exact f10
      have g11 : σ2.loc 11 = P2 := by rw [hloc 11 (by omega) (by omega) (by omega) (by omega)]; exact f11
      have m2 : σ2.mem = σ.mem := hmem.trans m1
      have hc : ICR lim σ2 r2 (v 12 =' k 2) (σ2.loc 12 = ((2 : ℕ) : ℤ)) :=
        ICR.eq (IPR.var rfl) (IPR.const (n := 2) (by omega))
      refine IEnds.iteL hc (fun ht => ?_) (fun ht => ?_) (by simp [Cond.cost, Expr.cost])
      · have ht' : σ2.loc 12 = 2 := by simpa using ht
        have hxe : x.take j = y.take j := by
          rcases hcase with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
          · exact h
          · omega
          · omega
        have hjx : j < x.length := by omega
        have hjy : j < y.length := by omega
        obtain ⟨hx1, hx2⟩ := lx j hj
        obtain ⟨hy1, hy2⟩ := ly j hj
        have e1 : IPR lim σ2 r2 (M (v 10 +' v 16)) x[j] :=
          IPR.load (IPR.addN (IPR.var g10) (IPR.var hl) (cS _ (by omega))) hx1
            (by rw [m2]; exact sx j hjx) (hr hx2)
        refine IEnds.setI e1 (by simp [Expr.cost]) fun σ3 s3 sl3 sm3 => ?_
        have h3_11 : σ3.loc 11 = P2 := by rw [sl3 11 (by omega)]; exact g11
        have h3_16 : σ3.loc 16 = j := by rw [sl3 16 (by omega)]; exact hl
        have e2 : IPR lim σ3 r2 (M (v 11 +' v 16)) y[j] :=
          IPR.load (IPR.addN (IPR.var h3_11) (IPR.var h3_16) (cS _ (by omega))) hy1
            (by rw [sm3, m2]; exact sy j hjy) (hr hy2)
        refine IEnds.setI e2 (by simp [Expr.cost]) fun σ4 s4 sl4 sm4 => ?_
        have h4_17 : σ4.loc 17 = x[j] := by rw [sl4 17 (by omega)]; exact s3
        have hlt : ICR lim σ4 r2 (v 17 <' v 18) (x[j] < y[j]) :=
          ICR.lt (IPR.var h4_17) (IPR.var s4)
        have hlt2 : ICR lim σ4 r2 (v 18 <' v 17) (y[j] < x[j]) :=
          ICR.lt (IPR.var s4) (IPR.var h4_17)
        have hm4 : σ4.mem = σ1.mem := by rw [sm4, sm3, hmem]
        have h4_16 : σ4.loc 16 = j := by rw [sl4 16 (by omega)]; exact h3_16
        have h4q : ∀ q, q ≠ 12 → q ≠ 16 → q ≠ 17 → q ≠ 18 → σ4.loc q = σ1.loc q := fun q a b c e => by
          rw [sl4 q e, sl3 q c, hloc q a b c e]
        refine IEnds.iteL hlt (fun hl1 => ?_) (fun hl1 => ?_) (by simp [Cond.cost, Expr.cost])
        · refine IEnds.setL (IPR.const (n := 1) (by omega)) (by simp [Expr.cost]) fun σ5 s5 sl5 sm5 => ?_
          refine h2q3sCmpI_next (by rw [sl5 16 (by omega)]; exact h4_16) (fun q a b c e => ?_)
            (by rw [sm5, hm4]) hr (Or.inr (Or.inl ⟨by simpa using s5, ?_⟩))
          · rw [sl5 q a, h4q q a b c e]
          · exact h2q3s_lex_lt j x y hjx hjy hxe hl1
        · refine IEnds.iteL hlt2 (fun hl2 => ?_) (fun hl2 => ?_) (by simp [Cond.cost, Expr.cost])
          · refine IEnds.setL (IPR.const (n := 0) (by omega)) (by simp [Expr.cost]) fun σ5 s5 sl5 sm5 => ?_
            refine h2q3sCmpI_next (by rw [sl5 16 (by omega)]; exact h4_16) (fun q a b c e => ?_)
              (by rw [sm5, hm4]) hr (Or.inr (Or.inr ⟨by simpa using s5, ?_⟩))
            · rw [sl5 q a, h4q q a b c e]
            · exact h2q3s_lex_lt j y x hjy hjx hxe.symm hl2
          · have h412 : σ4.loc 12 = 2 := by rw [sl4 12 (by omega), sl3 12 (by omega)]; exact ht'
            have hxy : x[j] = y[j] := by
              rcases lt_trichotomy x[j] y[j] with h | h | h
              · exact absurd h hl1
              · exact h
              · exact absurd h hl2
            refine IEnds.skip (h2q3sCmpI_next h4_16 h4q hm4 hr (Or.inl ⟨h412, ?_⟩))
            rw [List.take_succ, List.take_succ, hxe, List.getElem?_eq_getElem hjx,
              List.getElem?_eq_getElem hjy, hxy]
      · have hc' : (σ2.loc 12 = 2 ∧ x.take (j+1) = y.take (j+1)) ∨ (σ2.loc 12 = 1 ∧ x < y) ∨
            (σ2.loc 12 = 0 ∧ y < x) := by
          rcases hcase with ⟨h, -⟩ | h | h
          · exact absurd (by simpa using h) ht
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        exact IEnds.skip (h2q3sCmpI_next hl hloc hmem hr hc')
    · intro σ2 r2 hl h
      exact h
    · rintro j σ2 r2 hj hl ⟨hloc, hmem, hr, hcase⟩
      exact ⟨trivial, by simpa [Expr.val] using (hloc 1 (by omega) (by omega) (by omega) (by omega)).trans f1,
        trivial⟩
  · rintro σ5 r5 ⟨hloc, hmem, hr, hcase⟩
    have hc : ICR lim σ5 r5 (v 12 =' k 2) (σ5.loc 12 = ((2 : ℕ) : ℤ)) :=
      ICR.eq (IPR.var rfl) (IPR.const (n := 2) (by omega))
    have hloc' : ∀ q, q ≠ 12 → q ≠ 16 → q ≠ 17 → q ≠ 18 → σ5.loc q = σ.loc q := fun q a b c e => by
      rw [hloc q a b c e, sl1 q a]
    refine IEnds.iteL hc (fun ht => ?_) (fun ht => ?_) (by simp [Cond.cost, Expr.cost] <;> omega)
    · have ht' : σ5.loc 12 = 2 := by simpa using ht
      have hxe : x = y := by
        rcases hcase with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
        · rwa [List.take_of_length_le hx.le, List.take_of_length_le hy.le] at h
        · omega
        · omega
      refine IEnds.setL (IPR.const (n := 1) (by omega)) (by simp [Expr.cost] <;> omega) fun σ6 s6 sl6 sm6 => ?_
      refine ⟨fun q a b c e => ?_, ?_, ?_, hr⟩
      · rw [sl6 q a, hloc' q a b c e]
      · rw [if_pos hxe.le]; simpa using s6
      · rw [sm6, hmem, m1]
    · refine IEnds.skip ⟨hloc', ?_, by rw [hmem, m1], hr⟩
      rcases hcase with ⟨h, -⟩ | ⟨h, hxy⟩ | ⟨h, hxy⟩
      · exact absurd (by simpa using h) ht
      · rw [if_pos hxy.le]; exact h
      · rw [if_neg (not_le.mpr hxy)]; exact h

end

end

end Frontier
end APSPResearch

end
end

section

-- proof-shrink (CSE: depth-sharing compression of theorem proofs)
set_option cse true
set_option cse.minSize 8

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink + linreal)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true

-- proof-shrink (lincert + CSE)

@[expose] public section


/-!
# H2 / Q3, the record sort: the list level

Bottom-up merge sort on lists of records: runs of width `s` (all but the last of length `s`),
merged pairwise, then doubling.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

/-- Merge two sorted runs of records. -/
def h2q3sMerge (c d : List (List ℤ)) : List (List ℤ) :=
  c.merge d (fun a b => decide (a ≤ b))

/-- Merge adjacent runs pairwise. -/
def h2q3sPM : List (List (List ℤ)) → List (List (List ℤ))
  | [] => []
  | [c] => [c]
  | c :: d :: t => h2q3sMerge c d :: h2q3sPM t

/-- Runs: sorted, nonempty, at most `s`, all but the last exactly `s`. -/
def h2q3sGood (s : ℕ) : List (List (List ℤ)) → Prop
  | [] => True
  | c :: t => c.Pairwise (fun a b => a ≤ b) ∧ 0 < c.length ∧ c.length ≤ s ∧
      (t ≠ [] → c.length = s) ∧ h2q3sGood s t


theorem h2q3sMerge_length (c d : List (List ℤ)) : (h2q3sMerge c d).length = c.length + d.length := by
  unfold h2q3sMerge; simp

theorem h2q3sMerge_sorted {c d : List (List ℤ)} (hc : c.Pairwise (fun a b => a ≤ b))
    (hd : d.Pairwise (fun a b => a ≤ b)) : (h2q3sMerge c d).Pairwise (fun a b => a ≤ b) := by
  unfold h2q3sMerge
  exact List.Pairwise.merge (r := fun a b : List ℤ => a ≤ b) hc hd

theorem h2q3sMerge_perm (c d : List (List ℤ)) : (h2q3sMerge c d).Perm (c ++ d) := by
  unfold h2q3sMerge; exact List.merge_perm_append _

theorem h2q3sGood_pm (s : ℕ) : ∀ cs : List (List (List ℤ)), h2q3sGood s cs →
    h2q3sGood (2*s) (h2q3sPM cs)
  | [], _ => trivial
  | [c], h => by
    obtain ⟨h1, h2, h3, -, -⟩ := h
    exact ⟨h1, h2, by omega, fun h => absurd rfl h, trivial⟩
  | c :: d :: t, h => by
    obtain ⟨hc1, hc2, hc3, hc4, hd1, hd2, hd3, hd4, ht⟩ := h
    have ih := h2q3sGood_pm s t ht
    have hcs : c.length = s := hc4 (by simp)
    refine ⟨h2q3sMerge_sorted hc1 hd1, ?_, ?_, fun hne => ?_, ih⟩
    · rw [h2q3sMerge_length]; omega
    · rw [h2q3sMerge_length]; omega
    · rw [h2q3sMerge_length]
      have htn : t ≠ [] := fun h => hne (by simp [h, h2q3sPM])
      have := hd4 htn
      omega

theorem h2q3sPM_perm : ∀ cs : List (List (List ℤ)), (h2q3sPM cs).flatten.Perm cs.flatten
  | [] => by simp [h2q3sPM]
  | [c] => by simp [h2q3sPM]
  | c :: d :: t => by
    have ih := h2q3sPM_perm t
    simp only [h2q3sPM, List.flatten_cons]
    have h1 := h2q3sMerge_perm c d
    have h2 : (c ++ d ++ (h2q3sPM t).flatten).Perm (c ++ d ++ t.flatten) := ih.append_left _
    have h3 := (h1.append_right (h2q3sPM t).flatten).trans h2
    simpa using h3

theorem h2q3sGood_init (rows : List (List ℤ)) : h2q3sGood 1 (rows.map fun r => [r]) := by
  induction rows with
  | nil => trivial
  | cons r t ih => exact ⟨by simp, by simp, by simp, fun _ => by simp, ih⟩

theorem h2q3sGood_final {s : ℕ} {cs : List (List (List ℤ))} (h : h2q3sGood s cs)
    (hm : cs.flatten.length ≤ s) : cs.flatten.Pairwise (fun a b => a ≤ b) := by
  match cs, h with
  | [], _ => simp
  | [c], h => simpa using h.1
  | c :: d :: t, h =>
    obtain ⟨hc1, hc2, hc3, hc4, hd1, hd2, -⟩ := h
    have := hc4 (by simp)
    simp at hm
    omega

theorem h2q3s_sorted_eq {rows l : List (List ℤ)} (hp : l.Perm rows)
    (hs : l.Pairwise (fun a b => a ≤ b)) : l = h2Q3NSorted rows := by
  unfold h2Q3NSorted
  exact List.Perm.eq_of_pairwise' (r := fun a b : List ℤ => a ≤ b) hs
    (List.pairwise_insertionSort _ _) (hp.trans (List.perm_insertionSort _ _).symm)


theorem h2q3sPM_len (cs : List (List (List ℤ))) :
    (h2q3sPM cs).flatten.length = cs.flatten.length := (h2q3sPM_perm cs).length_eq

theorem h2q3sGood_suffix {s : ℕ} : ∀ (pre rest : List (List (List ℤ))),
    h2q3sGood s (pre ++ rest) → h2q3sGood s rest
  | [], rest, h => h
  | c :: pre, rest, h => h2q3sGood_suffix pre rest h.2.2.2.2

theorem h2q3sGood_len {s : ℕ} {c : List (List ℤ)} {t : List (List (List ℤ))}
    (h : h2q3sGood s (c :: t)) : c.length = min s (c.length + t.flatten.length) := by
  obtain ⟨-, -, h3, h4, -⟩ := h
  by_cases ht : t = []
  · subst ht; simp; omega
  · have := h4 ht
    have hpos : 0 ≤ t.flatten.length := Nat.zero_le _
    omega

/-- The state of a pass between two output records. -/
def h2q3sAbs (cs : List (List (List ℤ))) (t : ℕ) (out ln rn : List (List ℤ))
    (rest : List (List (List ℤ))) (iL iR : ℕ) : Prop :=
  (∃ pre, cs = pre ++ rest) ∧
  (h2q3sPM cs).flatten = out ++ h2q3sMerge ln rn ++ (h2q3sPM rest).flatten ∧ out.length = t ∧
  ln = (cs.flatten.drop iL).take ln.length ∧ iL + ln.length ≤ cs.flatten.length ∧
  rn = (cs.flatten.drop iR).take rn.length ∧ iR + rn.length ≤ cs.flatten.length

theorem h2q3sAbs_len {cs t out ln rn rest iL iR} (h : h2q3sAbs cs t out ln rn rest iL iR) :
    t + ln.length + rn.length + rest.flatten.length = cs.flatten.length := by
  obtain ⟨-, hf, ho, -⟩ := h
  have h1 := congrArg List.length hf
  rw [h2q3sPM_len] at h1
  simp only [List.length_append, h2q3sMerge_length, h2q3sPM_len] at h1
  omega

theorem h2q3sAbs_final {cs out ln rn rest iL iR} (h : h2q3sAbs cs cs.flatten.length out ln rn rest iL iR) :
    out = (h2q3sPM cs).flatten := by
  have hl := h2q3sAbs_len h
  obtain ⟨-, hf, ho, -⟩ := h
  have e1 : ln = [] := List.length_eq_zero_iff.mp (by omega)
  have e2 : rn = [] := List.length_eq_zero_iff.mp (by omega)
  have e3 : (h2q3sPM rest).flatten = [] := List.length_eq_zero_iff.mp (by rw [h2q3sPM_len]; omega)
  rw [hf, e1, e2, e3]
  simp [h2q3sMerge]

theorem h2q3sAbs_left {cs t out x ln' rn rest iL iR}
    (h : h2q3sAbs cs t out (x :: ln') rn rest iL iR)
    (hle : rn = [] ∨ ∃ y rn', rn = y :: rn' ∧ x ≤ y) :
    h2q3sAbs cs (t+1) (out ++ [x]) ln' rn rest (iL+1) iR ∧ cs.flatten[iL]? = some x := by
  obtain ⟨hpre, hf, ho, hln, hl1, hrn, hr1⟩ := h
  simp only [List.length_cons] at hl1 hln
  have hiL : iL < cs.flatten.length := by omega
  have hd : cs.flatten.drop iL = cs.flatten[iL] :: cs.flatten.drop (iL+1) :=
    List.drop_eq_getElem_cons hiL
  rw [hd, List.take_succ_cons, List.cons.injEq] at hln
  obtain ⟨hx, hln'⟩ := hln
  have hm : h2q3sMerge (x :: ln') rn = x :: h2q3sMerge ln' rn := by
    rcases hle with rfl | ⟨y, rn', rfl, hxy⟩
    · simp [h2q3sMerge]
    · unfold h2q3sMerge
      rw [List.cons_merge_cons_pos _ _ _ (by simpa using hxy)]
  refine ⟨⟨hpre, ?_, by simp [ho], hln', by omega, hrn, hr1⟩, by rw [List.getElem?_eq_getElem hiL, hx]⟩
  rw [hf, hm]
  simp

theorem h2q3sAbs_right {cs t out ln y rn' rest iL iR}
    (h : h2q3sAbs cs t out ln (y :: rn') rest iL iR)
    (hle : ln = [] ∨ ∃ x ln', ln = x :: ln' ∧ ¬ x ≤ y) :
    h2q3sAbs cs (t+1) (out ++ [y]) ln rn' rest iL (iR+1) ∧ cs.flatten[iR]? = some y := by
  obtain ⟨hpre, hf, ho, hln, hl1, hrn, hr1⟩ := h
  simp only [List.length_cons] at hr1 hrn
  have hiR : iR < cs.flatten.length := by omega
  have hd : cs.flatten.drop iR = cs.flatten[iR] :: cs.flatten.drop (iR+1) :=
    List.drop_eq_getElem_cons hiR
  rw [hd, List.take_succ_cons, List.cons.injEq] at hrn
  obtain ⟨hy, hrn'⟩ := hrn
  have hm : h2q3sMerge ln (y :: rn') = y :: h2q3sMerge ln rn' := by
    rcases hle with rfl | ⟨x, ln', rfl, hxy⟩
    · simp [h2q3sMerge]
    · unfold h2q3sMerge
      rw [List.cons_merge_cons_neg _ _ _ (by simpa using hxy)]
  refine ⟨⟨hpre, ?_, by simp [ho], hln, hl1, hrn', by omega⟩, by rw [List.getElem?_eq_getElem hiR, hy]⟩
  rw [hf, hm]
  simp

theorem h2q3sAbs_init (cs : List (List (List ℤ))) :
    h2q3sAbs cs 0 [] [] [] cs 0 0 := by
  refine ⟨⟨[], by simp⟩, ?_, rfl, by simp, by simp, by simp, by simp⟩
  simp [h2q3sMerge]

theorem h2q3sAbs_start {s : ℕ} {cs : List (List (List ℤ))} {t : ℕ} {out : List (List ℤ)}
    {rest : List (List (List ℤ))} {iL iR : ℕ} (hg : h2q3sGood s cs)
    (h : h2q3sAbs cs t out [] [] rest iL iR) (ht : t < cs.flatten.length) :
    ∃ ln rn rest', h2q3sAbs cs t out ln rn rest' t (t+ln.length) ∧
      ln.length = min s (cs.flatten.length - t) ∧
      rn.length = min s (cs.flatten.length - t - ln.length) ∧ 0 < ln.length := by
  have hl := h2q3sAbs_len h
  obtain ⟨⟨pre, hpre⟩, hf, ho, -⟩ := h
  have hgr : h2q3sGood s rest := h2q3sGood_suffix pre rest (hpre ▸ hg)
  have hflat : cs.flatten = pre.flatten ++ rest.flatten := by rw [hpre, List.flatten_append]
  have hpl : pre.flatten.length = t := by
    have := congrArg List.length hflat
    rw [List.length_append] at this
    simp only [List.length_nil] at hl
    omega
  generalize hm : cs.flatten.length = m at *
  simp only [List.length_nil] at hl
  rcases rest with _ | ⟨c, _ | ⟨d, t'⟩⟩
  · simp only [List.flatten_nil, List.length_nil] at hl; omega
  · obtain ⟨hc1, hc2, hc3, -, -⟩ := hgr
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append] at hl hflat
    refine ⟨c, [], [], ⟨⟨pre ++ [c], by simpa using hpre⟩, ?_, ho, ?_, ?_, ?_, ?_⟩, ?_, ?_, hc2⟩
    · rw [hf]; simp [h2q3sMerge, h2q3sPM]
    · rw [hflat, ← hpl, List.drop_left, List.take_length]
    · omega
    · simp
    · simp only [List.length_nil]; omega
    · omega
    · simp; omega
  · have hc := h2q3sGood_len hgr
    have hd := h2q3sGood_len hgr.2.2.2.2
    obtain ⟨hc1, hc2, hc3, -, hgr2⟩ := hgr
    simp only [List.flatten_cons, List.length_append] at hl hflat hc hd
    refine ⟨c, d, t', ⟨⟨pre ++ [c, d], by simpa using hpre⟩, ?_, ho, ?_, ?_, ?_, ?_⟩, ?_, ?_, hc2⟩
    · rw [hf]; simp [h2q3sPM, h2q3sMerge]
    · rw [hflat, ← hpl, List.drop_left, List.take_left]
    · omega
    · rw [hflat, ← List.append_assoc, List.drop_left' (by simp [hpl]), List.take_left]
    · omega
    · omega
    · omega


theorem h2q3sAbs_headL {cs t out x ln' rn rest iL iR}
    (h : h2q3sAbs cs t out (x :: ln') rn rest iL iR) : cs.flatten[iL]? = some x := by
  obtain ⟨-, -, -, hln, hl1, -⟩ := h
  simp only [List.length_cons] at hl1 hln
  have hiL : iL < cs.flatten.length := by omega
  rw [List.drop_eq_getElem_cons hiL, List.take_succ_cons, List.cons.injEq] at hln
  rw [List.getElem?_eq_getElem hiL, hln.1]

theorem h2q3sAbs_headR {cs t out ln y rn' rest iL iR}
    (h : h2q3sAbs cs t out ln (y :: rn') rest iL iR) : cs.flatten[iR]? = some y := by
  obtain ⟨-, -, -, -, -, hrn, hr1⟩ := h
  simp only [List.length_cons] at hr1 hrn
  have hiR : iR < cs.flatten.length := by omega
  rw [List.drop_eq_getElem_cons hiR, List.take_succ_cons, List.cons.injEq] at hrn
  rw [List.getElem?_eq_getElem hiR, hrn.1]


theorem h2q3sAbs_out_mem {cs t out ln rn rest iL iR} (h : h2q3sAbs cs t out ln rn rest iL iR) :
    ∀ row ∈ out, row ∈ cs.flatten := by
  obtain ⟨-, hf, -⟩ := h
  intro row hrow
  have : row ∈ (h2q3sPM cs).flatten := by rw [hf]; simp [hrow]
  exact (h2q3sPM_perm cs).mem_iff.mp this

end

end Frontier
end APSPResearch

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink + linreal)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true

-- proof-shrink (lincert + CSE)

@[expose] public section


/-!
# H2 / Q3, the record sort: memory holding a list of records
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

theorem h2q3s_seg_append {μ : ℕ → ℤ} {a : ℕ} {A B : List ℤ} :
    Seg μ a (A ++ B) ↔ Seg μ a A ∧ Seg μ (a + A.length) B := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have := h i (by simp; omega)
      rw [this, List.getElem_append_left hi]
    · have := h (A.length + i) (by simp; omega)
      rw [show a + A.length + i = a + (A.length + i) by omega, this,
        List.getElem_append_right (by omega)]
      congr 1; omega
  · rintro ⟨h1, h2⟩ i hi
    by_cases hA : i < A.length
    · rw [List.getElem_append_left hA]; exact h1 i hA
    · have hB : i - A.length < B.length := by simp at hi; omega
      rw [List.getElem_append_right (by omega)]
      have := h2 (i - A.length) hB
      rw [show a + A.length + (i - A.length) = a + i by omega] at this
      exact this

theorem h2q3s_seg_congr {μ μ' : ℕ → ℤ} {a : ℕ} {A : List ℤ} (h : Seg μ a A)
    (hc : ∀ i < A.length, μ' (a + i) = μ (a + i)) : Seg μ' a A := fun i hi => by
  rw [hc i hi]; exact h i hi

/-- The records `L` at `a`, record `i` at `a+i·w`. -/
def h2q3sRows (μ : ℕ → ℤ) (a w : ℕ) (L : List (List ℤ)) : Prop :=
  ∀ (i : ℕ) (hi : i < L.length), Seg μ (a + i*w) L[i]

theorem h2q3sRows_nil (μ : ℕ → ℤ) (a w : ℕ) : h2q3sRows μ a w [] := fun i hi => by simp at hi

theorem h2q3sRows_cons {μ : ℕ → ℤ} {a w : ℕ} {r : List ℤ} {L : List (List ℤ)} :
    h2q3sRows μ a w (r :: L) ↔ Seg μ a r ∧ h2q3sRows μ (a + w) w L := by
  constructor
  · intro h
    refine ⟨by have := h 0 (by simp); simpa using this, fun i hi => ?_⟩
    have := h (i+1) (by simp; omega)
    simpa [Nat.succ_mul, show a + (i * w + w) = a + w + i * w by ring] using this
  · rintro ⟨h1, h2⟩ i hi
    cases i with
    | zero => simpa using h1
    | succ i =>
      have := h2 i (by simpa using hi)
      simpa [Nat.succ_mul, show a + (i * w + w) = a + w + i * w by ring] using this

theorem h2q3s_rows_iff {μ : ℕ → ℤ} {w : ℕ} : ∀ {L : List (List ℤ)} {a : ℕ},
    (∀ row ∈ L, row.length = w) → (Seg μ a L.flatten ↔ h2q3sRows μ a w L)
  | [], a, _ => by
    simp only [List.flatten_nil]
    exact ⟨fun _ => h2q3sRows_nil _ _ _, fun _ i hi => by simp at hi⟩
  | r :: L, a, h => by
    have hr : r.length = w := h r (by simp)
    have ih := h2q3s_rows_iff (μ := μ) (a := a + w) (L := L)
      (fun row hrow => h row (List.mem_cons_of_mem _ hrow))
    rw [h2q3sRows_cons, List.flatten_cons, h2q3s_seg_append, hr, ih]

theorem h2q3sRows_append_one {μ : ℕ → ℤ} {a w : ℕ} {L : List (List ℤ)} {x : List ℤ}
    (h : h2q3sRows μ a w L) (hx : Seg μ (a + L.length*w) x) : h2q3sRows μ a w (L ++ [x]) := by
  intro i hi
  by_cases hL : i < L.length
  · simp only [List.getElem_append_left hL]; exact h i hL
  · have : i = L.length := by simp at hi; omega
    subst this
    simpa using hx

theorem h2q3sRows_congr {μ μ' : ℕ → ℤ} {a w : ℕ} {L : List (List ℤ)} (h : h2q3sRows μ a w L)
    (hl : ∀ row ∈ L, row.length = w) (hc : ∀ z, a ≤ z → z < a + L.length*w → μ' z = μ z) :
    h2q3sRows μ' a w L := by
  intro i hi
  refine h2q3s_seg_congr (h i hi) fun j hj => hc _ (by omega) ?_
  have hjw : j < w := by have := hl L[i] (List.getElem_mem hi); omega
  have : (i+1)*w ≤ L.length*w := Nat.mul_le_mul_right _ hi
  nlinarith


/-- Reading record `i` of an unchanged region. -/
theorem h2q3sRows_read {μ μ' : ℕ → ℤ} {a w : ℕ} {L : List (List ℤ)} {i : ℕ} {x : List ℤ}
    (h : h2q3sRows μ a w L) (hl : ∀ row ∈ L, row.length = w) (hi : L[i]? = some x)
    (hc : ∀ z, a ≤ z → z < a + L.length*w → μ' z = μ z) : Seg μ' (a + i*w) x := by
  have hi' : i < L.length := by
    by_contra hh; rw [List.getElem?_eq_none (by omega)] at hi; simp at hi
  rw [List.getElem?_eq_getElem hi'] at hi
  obtain rfl := Option.some.inj hi
  refine h2q3s_seg_congr (h i hi') fun j hj => hc _ (by omega) ?_
  have hjw : j < w := by have := hl L[i] (List.getElem_mem hi'); omega
  have : (i+1)*w ≤ L.length*w := Nat.mul_le_mul_right _ hi'
  nlinarith

end

end Frontier
end APSPResearch

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink + linreal)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true

-- proof-shrink (lincert + CSE)

@[expose] public section


/-!
# H2 / Q3, the record sort: the start of a block, the decision, the take
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam H2q3s5

noncomputable section

/-- `x := min(u, b)`. -/
def h2q3sMin (x u b : ℕ) : Stmt :=
  .set x (v b) ;; .ite (v u <' v b) (.set x (v u)) .skip

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3s_min {σ : State} {r : Set ℤ} {x u b U B : ℕ} (hS : Std lim)
    (hu : σ.loc u = U) (hb : σ.loc b = B) (hxu : x ≠ u) (hxb : x ≠ b) :
    IEnds lim P d (h2q3sMin x u b) σ r 20 fun σ' r' =>
      σ'.loc x = ((min U B : ℕ) : ℤ) ∧ (∀ q, q ≠ x → σ'.loc q = σ.loc q) ∧ σ'.mem = σ.mem ∧ r' = r := by
  unfold h2q3sMin
  refine IEnds.setI (IPR.var hb) (by simp [Expr.cost]) fun σ1 s1 sl1 sm1 => ?_
  have g : σ1.loc u = U := by rw [sl1 u (Ne.symm hxu)]; exact hu
  have hc : ICR lim σ1 r (v u <' v b) ((U : ℤ) < (B : ℤ)) :=
    ICR.lt (IPR.var g) (IPR.var (by rw [sl1 b (Ne.symm hxb)]; exact hb))
  refine IEnds.iteL hc (fun ht => ?_) (fun ht => ?_) (by simp [Cond.cost])
  · refine IEnds.setL (IPR.var g) (by simp [Expr.cost]) fun σ2 s2 sl2 sm2 => ?_
    refine ⟨by rw [s2, min_eq_left (by exact_mod_cast ht.le)], fun q hq => ?_, ?_, rfl⟩
    · rw [sl2 q hq, sl1 q hq]
    · rw [sm2, sm1]
  · refine IEnds.skip ⟨?_, fun q hq => ?_, sm1, rfl⟩
    · rw [s1, min_eq_right (by exact_mod_cast (not_lt.mp ht))]
    · rw [sl1 q hq]


/-- Start a block at output record `t = v 6`: `v 7 := min (m-t) s`, `v 8 := min s (m-t-v 7)`,
`v 10` and `v 11` the addresses of the two runs. -/
def h2q3sStart : Stmt :=
  .set 9 (v 0 -' v 6) ;; (h2q3sMin 7 9 4 ;; (.set 9 (v 9 -' v 7) ;; (h2q3sMin 8 9 4 ;;
    (.set 10 (v 2 +' (v 6 *' v 1)) ;; .set 11 (v 10 +' (v 7 *' v 1))))))

theorem h2q3s_start {σ : State} {r : Set ℤ} {m w a s t : ℕ} (hS : Std lim)
    (l0 : σ.loc 0 = m) (l1 : σ.loc 1 = w) (l2 : σ.loc 2 = a) (l4 : σ.loc 4 = s)
    (l6 : σ.loc 6 = t) (ht : t ≤ m) (hw : 0 < w) (hbd : a + m*w ≤ lim.space) :
    IEnds lim P d h2q3sStart σ r 100 fun σ' r' =>
      σ'.loc 7 = ((min (m-t) s : ℕ) : ℤ) ∧ σ'.loc 8 = ((min (m-t-min (m-t) s) s : ℕ) : ℤ) ∧
      σ'.loc 10 = ((a + t*w : ℕ) : ℤ) ∧ σ'.loc 11 = ((a + (t + min (m-t) s)*w : ℕ) : ℤ) ∧
      (∀ q, q ≠ 7 → q ≠ 8 → q ≠ 9 → q ≠ 10 → q ≠ 11 → σ'.loc q = σ.loc q) ∧
      σ'.mem = σ.mem ∧ r' = r := by
  have hw100 := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have hmw : m ≤ m*w := Nat.le_mul_of_pos_right _ hw
  have htw : t*w ≤ m*w := Nat.mul_le_mul_right _ ht
  unfold h2q3sStart
  refine IEnds.setI (IPR.subN (IPR.var l0) (IPR.var l6) ht (cS m (by omega))) (by simp [Expr.cost])
    fun σ1 s1 sl1 sm1 => ?_
  have a4 : σ1.loc 4 = s := by rw [sl1 4 (by omega)]; exact l4
  refine IEnds.thenI 20 (h2q3s_min (P := P) (d := d) (r := r) hS s1 a4 (by omega) (by omega))
    (by simp [Expr.cost]) ?_
  rintro σ2 r2 ⟨s2, sl2, sm2, hr2⟩
  subst hr2
  have b9 : σ2.loc 9 = ((m-t : ℕ) : ℤ) := by rw [sl2 9 (by omega)]; exact s1
  have b7 := s2
  refine IEnds.setI (IPR.subN (IPR.var b9) (IPR.var b7) (min_le_left _ _) (cS (m-t) (by omega)))
    (by simp [Expr.cost]) fun σ3 s3 sl3 sm3 => ?_
  have c4 : σ3.loc 4 = s := by rw [sl3 4 (by omega), sl2 4 (by omega)]; exact a4
  refine IEnds.thenI 20 (h2q3s_min (P := P) (d := d) (r := r2) hS s3 c4 (by omega) (by omega))
    (by simp [Expr.cost]) ?_
  rintro σ4 r4 ⟨s4, sl4, sm4, hr4⟩
  subst hr4
  have d2 : σ4.loc 2 = a := by rw [sl4 2 (by omega), sl3 2 (by omega), sl2 2 (by omega), sl1 2 (by omega)]; exact l2
  have d1 : σ4.loc 1 = w := by rw [sl4 1 (by omega), sl3 1 (by omega), sl2 1 (by omega), sl1 1 (by omega)]; exact l1
  have d6 : σ4.loc 6 = t := by rw [sl4 6 (by omega), sl3 6 (by omega), sl2 6 (by omega), sl1 6 (by omega)]; exact l6
  have d7 : σ4.loc 7 = ((min (m-t) s : ℕ) : ℤ) := by rw [sl4 7 (by omega), sl3 7 (by omega)]; exact s2
  have hnl : min (m-t) s ≤ m - t := min_le_left _ _
  have e10 : IPR lim σ4 r4 (v 2 +' (v 6 *' v 1)) ((a + t*w : ℕ) : ℤ) :=
    IPR.addN (IPR.var d2) (IPR.mulN (IPR.var d6) (IPR.var d1) (cS _ (by omega))) (cS _ (by omega))
  refine IEnds.setI e10 (by simp [Expr.cost]) fun σ5 s5 sl5 sm5 => ?_
  have f10 : σ5.loc 10 = ((a + t*w : ℕ) : ℤ) := s5
  have f7 : σ5.loc 7 = ((min (m-t) s : ℕ) : ℤ) := by rw [sl5 7 (by omega)]; exact d7
  have f1 : σ5.loc 1 = w := by rw [sl5 1 (by omega)]; exact d1
  have hm2 : (min (m-t) s) * w ≤ (m - t) * w := Nat.mul_le_mul_right _ hnl
  have hm3 : t*w + (m-t)*w = m*w := by rw [← Nat.add_mul]; congr 1; omega
  have e11 : IPR lim σ5 r4 (v 10 +' (v 7 *' v 1)) ((a + t*w + min (m-t) s * w : ℕ) : ℤ) :=
    IPR.addN (IPR.var f10) (IPR.mulN (IPR.var f7) (IPR.var f1) (cS _ (by omega))) (cS _ (by omega))
  refine IEnds.setL e11 (by simp [Expr.cost]) fun σ6 s6 sl6 sm6 => ?_
  refine ⟨?_, ?_, ?_, ?_, fun q h7 h8 h9 h10 h11 => ?_, ?_, rfl⟩
  · rw [sl6 7 (by omega), sl5 7 (by omega)]; exact d7
  · rw [sl6 8 (by omega), sl5 8 (by omega)]; exact s4
  · rw [sl6 10 (by omega)]; exact s5
  · rw [s6]; congr 1; ring_nf
  · rw [sl6 q h11, sl5 q h10, sl4 q h8, sl3 q h9, sl2 q h7, sl1 q h9]
  · rw [sm6, sm5, sm4, sm3, sm2, sm1]

end

end

end Frontier
end APSPResearch

end
end

section

-- proof-shrink (CSE: depth-sharing compression of theorem proofs)
set_option cse true
set_option cse.minSize 8

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink + linreal)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true

-- proof-shrink (lincert + CSE)

@[expose] public section


/-!
# H2 / Q3, the record sort: the phases of one output record
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam H2q3s5

noncomputable section

/-- The fixed data of a pass. -/
structure H2q3sEnv (lim : Limits) (m w a ws s : ℕ) (cs : List (List (List ℤ))) (μ0 : ℕ → ℤ)
    (r0 : Set ℤ) : Prop where
  std : Std lim
  wpos : 0 < w
  good : h2q3sGood s cs
  rowlen : ∀ row ∈ cs.flatten, row.length = w
  len : cs.flatten.length = m
  rows : h2q3sRows μ0 a w cs.flatten
  live : ∀ j < m*w, ((a+j : ℕ) : ℤ) ∈ r0
  hab : a + m*w ≤ ws
  hsp : ws + m*w ≤ lim.space

/-- The registers between two output records. -/
def h2q3sReg (m w a ws s : ℕ) (k5 : ℤ) (ln rn : List (List ℤ)) (iL iR : ℕ) (σ : State) : Prop :=
  σ.loc 0 = m ∧ σ.loc 1 = w ∧ σ.loc 2 = a ∧ σ.loc 3 = ws ∧ σ.loc 4 = s ∧
  σ.loc 7 = ln.length ∧ σ.loc 8 = rn.length ∧ σ.loc 10 = ((a + iL*w : ℕ) : ℤ) ∧
  σ.loc 11 = ((a + iR*w : ℕ) : ℤ) ∧ σ.loc 5 = k5

/-- The memory and the live set after `t` output records `out`. -/
def h2q3sMemI (w a ws : ℕ) (μ0 : ℕ → ℤ) (r0 : Set ℤ) (t : ℕ) (out : List (List ℤ)) (σ : State)
    (r : Set ℤ) : Prop :=
  h2q3sRows σ.mem ws w out ∧ (∀ z, (z < ws ∨ ws + t*w ≤ z) → σ.mem z = μ0 z) ∧ r0 ⊆ r ∧
    ∀ j < t*w, ((ws+j : ℕ) : ℤ) ∈ r

/-- Start a block if the current one is finished. -/
def h2q3sPhaseA : Stmt :=
  .ite (v 7 =' k 0) (.ite (v 8 =' k 0) h2q3sStart .skip) .skip

section

variable {lim : Limits} {P : Program} {d : ℕ} {m w a ws s : ℕ} {k5 : ℤ} {cs : List (List (List ℤ))}
  {μ0 : ℕ → ℤ} {r0 : Set ℤ}

theorem h2q3s_phaseA (E : H2q3sEnv lim m w a ws s cs μ0 r0) {t : ℕ} {out ln rn : List (List ℤ)}
    {rest : List (List (List ℤ))} {iL iR : ℕ} {σ : State} {r : Set ℤ}
    (hAbs : h2q3sAbs cs t out ln rn rest iL iR) (hReg : h2q3sReg m w a ws s k5 ln rn iL iR σ)
    (hMem : h2q3sMemI w a ws μ0 r0 t out σ r) (l6 : σ.loc 6 = t) (ht : t < m) :
    IEnds lim P d h2q3sPhaseA σ r 110 fun σ' r' => σ'.loc 6 = t ∧
      ∃ ln' rn' rest' iL' iR', h2q3sAbs cs t out ln' rn' rest' iL' iR' ∧ (ln' ≠ [] ∨ rn' ≠ []) ∧
        h2q3sReg m w a ws s k5 ln' rn' iL' iR' σ' ∧ h2q3sMemI w a ws μ0 r0 t out σ' r' := by
  have hw100 := E.std.const_le
  obtain ⟨g0, g1, g2, g3, g4, g7, g8, g10, g11, g5⟩ := hReg
  unfold h2q3sPhaseA
  have hc7 : ICR lim σ r (v 7 =' k 0) (σ.loc 7 = ((0 : ℕ) : ℤ)) :=
    ICR.eq (IPR.var rfl) (IPR.const (n := 0) (by omega))
  refine IEnds.iteL hc7 (fun h7 => ?_) (fun h7 => ?_) (by simp [Cond.cost, Expr.cost])
  · have hln : ln = [] := List.length_eq_zero_iff.mp (by rw [g7] at h7; exact_mod_cast h7)
    subst hln
    have hc8 : ICR lim σ r (v 8 =' k 0) (σ.loc 8 = ((0 : ℕ) : ℤ)) :=
      ICR.eq (IPR.var rfl) (IPR.const (n := 0) (by omega))
    refine IEnds.iteL hc8 (fun h8 => ?_) (fun h8 => ?_) (by simp [Cond.cost, Expr.cost])
    · have hrn : rn = [] := List.length_eq_zero_iff.mp (by rw [g8] at h8; exact_mod_cast h8)
      subst hrn
      obtain ⟨ln', rn', rest', hAbs', hl1, hl2, hl3⟩ := h2q3sAbs_start E.good hAbs (by rw [E.len]; exact ht)
      rw [E.len] at hl1 hl2
      have e1 : ln'.length = min (m-t) s := by rw [hl1, min_comm]
      have e2 : rn'.length = min (m-t-min (m-t) s) s := by rw [hl2, e1, min_comm]
      have hst := h2q3s_start (P := P) (d := d) (r := r) E.std g0 g1 g2 g4 l6 ht.le E.wpos
        (by have := E.hab; have := E.hsp; omega)
      refine hst.mono (by simp [Cond.cost, Expr.cost] <;> omega) ?_
      rintro σ' r' ⟨s7, s8, s10, s11, sq, sm, hr⟩
      subst hr
      refine ⟨by rw [sq 6 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l6,
        ln', rn', rest', t, t + ln'.length, hAbs', Or.inl (List.ne_nil_of_length_pos hl3), ?_, ?_⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [sq 0 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact g0
        · rw [sq 1 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact g1
        · rw [sq 2 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact g2
        · rw [sq 3 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact g3
        · rw [sq 4 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact g4
        · rw [s7, e1]
        · rw [s8, e2]
        · exact s10
        · rw [s11, e1]
        · rw [sq 5 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact g5
      · obtain ⟨m1, m2, m3, m4⟩ := hMem
        exact ⟨by rw [sm]; exact m1, fun z hz => by rw [sm]; exact m2 z hz, m3, m4⟩
    · have hrn : rn ≠ [] := fun h => h8 (by rw [g8, h]; simp)
      refine IEnds.skip ⟨l6, [], rn, rest, iL, iR, hAbs, Or.inr hrn, ⟨g0, g1, g2, g3, g4, g7, g8, g10, g11, g5⟩, hMem⟩
  · have hln : ln ≠ [] := fun h => h7 (by rw [g7, h]; simp)
    exact IEnds.skip ⟨l6, ln, rn, rest, iL, iR, hAbs, Or.inl hln, ⟨g0, g1, g2, g3, g4, g7, g8, g10, g11, g5⟩, hMem⟩

/-- Decide the next record: `v 12 := 1` (left) or `0` (right). -/
def h2q3sPhaseB : Stmt :=
  .ite (v 7 =' k 0) (.set 12 (k 0)) (.ite (v 8 =' k 0) (.set 12 (k 1)) h2q3sCmp)

/-- The decision is the merge's. -/
def h2q3sTakeOk (ln rn : List (List ℤ)) (f : ℤ) : Prop :=
  (f = 1 ∧ ∃ x ln', ln = x :: ln' ∧ (rn = [] ∨ ∃ y rn', rn = y :: rn' ∧ x ≤ y)) ∨
  (f = 0 ∧ ∃ y rn', rn = y :: rn' ∧ (ln = [] ∨ ∃ x ln', ln = x :: ln' ∧ ¬ x ≤ y))

theorem h2q3s_memI_mono {w a ws t out σ σ' r r'} {μ0 : ℕ → ℤ} {r0 : Set ℤ}
    (h : h2q3sMemI w a ws μ0 r0 t out σ r) (hm : σ'.mem = σ.mem) (hr : r ⊆ r') :
    h2q3sMemI w a ws μ0 r0 t out σ' r' := by
  obtain ⟨m1, m2, m3, m4⟩ := h
  exact ⟨by rw [hm]; exact m1, fun z hz => by rw [hm]; exact m2 z hz, m3.trans hr,
    fun j hj => hr (m4 j hj)⟩

theorem h2q3s_phaseB (E : H2q3sEnv lim m w a ws s cs μ0 r0) {t : ℕ} {out ln rn : List (List ℤ)}
    {rest : List (List (List ℤ))} {iL iR : ℕ} {σ : State} {r : Set ℤ}
    (hAbs : h2q3sAbs cs t out ln rn rest iL iR) (hReg : h2q3sReg m w a ws s k5 ln rn iL iR σ)
    (hMem : h2q3sMemI w a ws μ0 r0 t out σ r) (l6 : σ.loc 6 = t) (ht : t < m)
    (hne : ln ≠ [] ∨ rn ≠ []) :
    IEnds lim P d h2q3sPhaseB σ r (60*w+100) fun σ' r' => σ'.loc 6 = t ∧
      h2q3sTakeOk ln rn (σ'.loc 12) ∧ h2q3sReg m w a ws s k5 ln rn iL iR σ' ∧
        h2q3sMemI w a ws μ0 r0 t out σ' r' := by
  have hw100 := E.std.const_le
  have hsw := E.std.space_le
  obtain ⟨g0, g1, g2, g3, g4, g7, g8, g10, g11, g5⟩ := hReg
  unfold h2q3sPhaseB
  have hc7 : ICR lim σ r (v 7 =' k 0) (σ.loc 7 = ((0 : ℕ) : ℤ)) :=
    ICR.eq (IPR.var rfl) (IPR.const (n := 0) (by omega))
  refine IEnds.iteL hc7 (fun h7 => ?_) (fun h7 => ?_) (by simp [Cond.cost, Expr.cost] <;> omega)
  · have hln : ln = [] := List.length_eq_zero_iff.mp (by rw [g7] at h7; exact_mod_cast h7)
    subst hln
    have hrn : rn ≠ [] := by simpa using hne
    obtain ⟨y, rn', rfl⟩ := List.exists_cons_of_ne_nil hrn
    refine IEnds.setL (IPR.const (n := 0) (by omega)) (by simp [Expr.cost] <;> omega)
      fun σ' s' sl sm => ?_
    refine ⟨by rw [sl 6 (by omega)]; exact l6, Or.inr ⟨by simpa using s', y, rn', rfl, Or.inl rfl⟩,
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, h2q3s_memI_mono hMem sm (subset_rfl)⟩
    all_goals first
      | (rw [sl _ (by omega)]; assumption)
      | skip
  · have hln : ln ≠ [] := fun h => h7 (by rw [g7, h]; simp)
    obtain ⟨x, ln', rfl⟩ := List.exists_cons_of_ne_nil hln
    have hc8 : ICR lim σ r (v 8 =' k 0) (σ.loc 8 = ((0 : ℕ) : ℤ)) :=
      ICR.eq (IPR.var rfl) (IPR.const (n := 0) (by omega))
    refine IEnds.iteL hc8 (fun h8 => ?_) (fun h8 => ?_) (by simp [Cond.cost, Expr.cost] <;> omega)
    · have hrn : rn = [] := List.length_eq_zero_iff.mp (by rw [g8] at h8; exact_mod_cast h8)
      subst hrn
      refine IEnds.setL (IPR.const (n := 1) (by omega)) (by simp [Expr.cost] <;> omega)
        fun σ' s' sl sm => ?_
      refine ⟨by rw [sl 6 (by omega)]; exact l6, Or.inl ⟨by simpa using s', x, ln', rfl, Or.inl rfl⟩,
        ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, h2q3s_memI_mono hMem sm (subset_rfl)⟩
      all_goals first
        | (rw [sl _ (by omega)]; assumption)
        | skip
    · have hrn : rn ≠ [] := fun h => h8 (by rw [g8, h]; simp)
      obtain ⟨y, rn', rfl⟩ := List.exists_cons_of_ne_nil hrn
      have hlen := E.len
      have hxL := h2q3sAbs_headL hAbs
      have hyR := h2q3sAbs_headR hAbs
      have hiL : iL < m := by
        by_contra hh; rw [List.getElem?_eq_none (by omega)] at hxL; simp at hxL
      have hiR : iR < m := by
        by_contra hh; rw [List.getElem?_eq_none (by omega)] at hyR; simp at hyR
      obtain ⟨m1, m2, m3, m4⟩ := hMem
      have hcm : ∀ z, a ≤ z → z < a + cs.flatten.length*w → σ.mem z = μ0 z := fun z _ hz =>
        m2 z (Or.inl (by have := E.len; have := E.hab; rw [E.len] at hz; omega))
      have sx : Seg σ.mem (a + iL*w) x := h2q3sRows_read E.rows E.rowlen hxL hcm
      have sy : Seg σ.mem (a + iR*w) y := h2q3sRows_read E.rows E.rowlen hyR hcm
      have hxl : x.length = w := E.rowlen x (List.mem_of_getElem? hxL)
      have hyl : y.length = w := E.rowlen y (List.mem_of_getElem? hyR)
      have hlive : ∀ i, i < m → ∀ j < w, a + i*w + j < lim.space ∧
          ((a + i*w + j : ℕ) : ℤ) ∈ r := fun i hi j hj => by
        have h1 : (i+1)*w ≤ m*w := Nat.mul_le_mul_right _ hi
        have := E.hab; have := E.hsp
        refine ⟨by nlinarith, m3 ?_⟩
        have := E.live (i*w + j) (by nlinarith)
        rwa [← Nat.add_assoc] at this
      have hww : (w : ℤ) ≤ lim.word := by
        have : w ≤ m*w := Nat.le_mul_of_pos_left _ (by omega)
        have := E.hab; have := E.hsp
        have : w ≤ lim.space := by omega
        exact le_trans (by exact_mod_cast this) hsw
      have hcmp := h2q3s_cmp (P := P) (d := d) (σ := σ) (r := r) (x := x) (y := y) E.std g1 g10 g11 hww
        hxl hyl sx sy (hlive iL hiL) (hlive iR hiR)
      refine hcmp.mono (by simp [Cond.cost, Expr.cost] <;> omega) ?_
      rintro σ' r' ⟨hloc, hf, hm, hr⟩
      refine ⟨by rw [hloc 6 (by omega) (by omega) (by omega) (by omega)]; exact l6, ?_,
        ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, h2q3s_memI_mono ⟨m1, m2, m3, m4⟩ hm hr⟩
      · by_cases hxy : x ≤ y
        · rw [hf, if_pos hxy]
          exact Or.inl ⟨rfl, x, ln', rfl, Or.inr ⟨y, rn', rfl, hxy⟩⟩
        · rw [hf, if_neg hxy]
          exact Or.inr ⟨rfl, y, rn', rfl, Or.inr ⟨x, ln', rfl, hxy⟩⟩
      all_goals first
        | (rw [hloc _ (by omega) (by omega) (by omega) (by omega)]; assumption)
        | skip

/-- Copy the chosen record to the output (`v 13` is its address). -/
def h2q3sOTail : Stmt :=
  .set 14 (v 3 +' (v 6 *' v 1)) ;; h2q3sCopy 13 14 1 15

theorem h2q3s_tail {σ : State} {r : Set ℤ} {w ws t src : ℕ} (hS : Std lim)
    (l1 : σ.loc 1 = w) (l3 : σ.loc 3 = ws) (l6 : σ.loc 6 = t) (l13 : σ.loc 13 = src)
    (hsrc : ∀ j < w, src + j < lim.space ∧ ((src + j : ℕ) : ℤ) ∈ r)
    (hdis : src + w ≤ ws + t*w ∨ ws + t*w + w ≤ src) (hsp : ws + (t+1)*w ≤ lim.space) :
    IEnds lim P d h2q3sOTail σ r (40*w+60) fun σ' r' =>
      (∀ q, q ≠ 14 → q ≠ 15 → σ'.loc q = σ.loc q) ∧
      (∀ j < w, σ'.mem (ws + t*w + j) = σ.mem (src + j)) ∧
      (∀ z, (z < ws + t*w ∨ ws + t*w + w ≤ z) → σ'.mem z = σ.mem z) ∧
      r ⊆ r' ∧ ∀ j < w, ((ws + t*w + j : ℕ) : ℤ) ∈ r' := by
  have hw100 := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have hsp' : ws + t*w + w ≤ lim.space := by nlinarith
  have htw : t*w ≤ lim.space := by nlinarith
  unfold h2q3sOTail
  have e14 : IPR lim σ r (v 3 +' (v 6 *' v 1)) ((ws + t*w : ℕ) : ℤ) :=
    IPR.addN (IPR.var l3) (IPR.mulN (IPR.var l6) (IPR.var l1) (cS _ htw)) (cS _ (by omega))
  refine IEnds.setI e14 (by simp [Expr.cost]) fun σ1 s1 sl1 sm1 => ?_
  have h13 : σ1.loc 13 = src := by rw [sl1 13 (by omega)]; exact l13
  have h1 : σ1.loc 1 = w := by rw [sl1 1 (by omega)]; exact l1
  have hcp := h2q3s_copy (P := P) (d := d) (σ := σ1) (r := r) (sr := 13) (dr := 14) (nr := 1) (jr := 15)
    (S := src) (D := ws + t*w) (n := w) hS h13 s1 h1 (by omega) (by omega) (by omega)
    (fun j hj => hsrc j hj) hdis hsp'
  refine hcp.mono (by simp [Expr.cost] <;> omega) ?_
  rintro σ' r' ⟨hloc, hm, hout, hr, hl⟩
  refine ⟨fun q h14 h15 => ?_, fun j hj => ?_, fun z hz => ?_, hr, hl⟩
  · rw [hloc q h15, sl1 q h14]
  · rw [hm j hj, sm1]
  · rw [hout z hz, sm1]

/-- A pass is between two output records. -/
def h2q3sPassI (m w a ws s : ℕ) (k5 : ℤ) (cs : List (List (List ℤ))) (μ0 : ℕ → ℤ) (r0 : Set ℤ) (t : ℕ)
    (σ : State) (r : Set ℤ) : Prop :=
  ∃ out ln rn rest iL iR, h2q3sAbs cs t out ln rn rest iL iR ∧
    h2q3sReg m w a ws s k5 ln rn iL iR σ ∧ h2q3sMemI w a ws μ0 r0 t out σ r

theorem h2q3s_memI_step (E : H2q3sEnv lim m w a ws s cs μ0 r0) {t : ℕ} {out : List (List ℤ)}
    {x : List ℤ} {ix : ℕ} {σ σ' : State} {r r' : Set ℤ}
    (hMem : h2q3sMemI w a ws μ0 r0 t out σ r) (hout : out.length = t)
    (hol : ∀ row ∈ out, row.length = w) (hx : cs.flatten[ix]? = some x)
    (hc1 : ∀ j < w, σ'.mem (ws + t*w + j) = σ.mem (a + ix*w + j))
    (hc2 : ∀ z, (z < ws + t*w ∨ ws + t*w + w ≤ z) → σ'.mem z = σ.mem z)
    (hr : r ⊆ r') (hl : ∀ j < w, ((ws + t*w + j : ℕ) : ℤ) ∈ r') :
    h2q3sMemI w a ws μ0 r0 (t+1) (out ++ [x]) σ' r' := by
  obtain ⟨m1, m2, m3, m4⟩ := hMem
  have hcm : ∀ z, a ≤ z → z < a + cs.flatten.length*w → σ.mem z = μ0 z := fun z _ hz =>
    m2 z (Or.inl (by have := E.hab; rw [E.len] at hz; omega))
  have sx : Seg σ.mem (a + ix*w) x := h2q3sRows_read E.rows E.rowlen hx hcm
  have hxl : x.length = w := E.rowlen x (List.mem_of_getElem? hx)
  have hsucc : (t+1)*w = t*w + w := Nat.succ_mul t w
  refine ⟨?_, fun z hz => ?_, m3.trans hr, fun j hj => ?_⟩
  · refine h2q3sRows_append_one (h2q3sRows_congr m1 hol fun z hz1 hz2 => ?_) ?_
    · rw [hout] at hz2
      exact hc2 z (Or.inl (by omega))
    · intro j hj
      rw [hout]
      have hjw : j < w := by omega
      rw [hc1 j hjw]
      have := sx j hj
      rw [show a + ix*w + j = a + ix*w + j from rfl] at this
      exact this
  · rw [hsucc] at hz
    rw [hc2 z (by omega)]
    exact m2 z (by omega)
  · rw [hsucc] at hj
    by_cases hjt : j < t*w
    · exact hr (m4 j hjt)
    · have := hl (j - t*w) (by omega)
      rwa [show ws + t*w + (j - t*w) = ws + j by omega] at this

/-- Take the record and copy it. -/
def h2q3sPhaseC : Stmt :=
  .ite (v 12 =' k 1)
    (.set 13 (v 10) ;; .set 10 (v 10 +' v 1) ;; .set 7 (v 7 -' k 1))
    (.set 13 (v 11) ;; .set 11 (v 11 +' v 1) ;; .set 8 (v 8 -' k 1)) ;;
  h2q3sOTail

set_option maxHeartbeats 1000000 in
theorem h2q3s_phaseC_left (E : H2q3sEnv lim m w a ws s cs μ0 r0) {t : ℕ} {out : List (List ℤ)}
    {x : List ℤ} {ln' rn : List (List ℤ)} {rest : List (List (List ℤ))} {iL iR : ℕ} {σ : State}
    {r : Set ℤ} (hAbs : h2q3sAbs cs t out (x :: ln') rn rest iL iR)
    (hReg : h2q3sReg m w a ws s k5 (x :: ln') rn iL iR σ) (hMem : h2q3sMemI w a ws μ0 r0 t out σ r)
    (l6 : σ.loc 6 = t) (ht : t < m) (hf : σ.loc 12 = 1)
    (hle : rn = [] ∨ ∃ y rn', rn = y :: rn' ∧ x ≤ y) :
    IEnds lim P d h2q3sPhaseC σ r (40*w+100) fun σ' r' => σ'.loc 6 = t ∧
      h2q3sPassI m w a ws s k5 cs μ0 r0 (t+1) σ' r' := by
  have hw100 := E.std.const_le
  have hsw := E.std.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have hlen := E.len
  have hxL := h2q3sAbs_headL hAbs
  have hiL : iL < m := by
    by_contra hh; rw [List.getElem?_eq_none (by omega)] at hxL; simp at hxL
  have hab := E.hab
  have hsp := E.hsp
  have hmw : (iL+1)*w ≤ m*w := Nat.mul_le_mul_right _ hiL
  have hmm : m ≤ m*w := Nat.le_mul_of_pos_right _ E.wpos
  have hlA := h2q3sAbs_len hAbs
  have htw : (t+1)*w ≤ m*w := Nat.mul_le_mul_right _ ht
  obtain ⟨g0, g1, g2, g3, g4, g7, g8, g10, g11, g5⟩ := hReg
  obtain ⟨hAbs', -⟩ := h2q3sAbs_left hAbs hle
  have hlive : ∀ j < w, a + iL*w + j < lim.space ∧ ((a + iL*w + j : ℕ) : ℤ) ∈ r := fun j hj => by
    refine ⟨by nlinarith, hMem.2.2.1 ?_⟩
    have := E.live (iL*w + j) (by nlinarith)
    rwa [← Nat.add_assoc] at this
  unfold h2q3sPhaseC
  have hc : ICR lim σ r (v 12 =' k 1) (σ.loc 12 = ((1 : ℕ) : ℤ)) :=
    ICR.eq (IPR.var rfl) (IPR.const (n := 1) (by omega))
  refine IEnds.iteI (Q₁ := fun σ' r' => σ'.loc 13 = ((a + iL*w : ℕ) : ℤ) ∧
      σ'.loc 10 = ((a + (iL+1)*w : ℕ) : ℤ) ∧ σ'.loc 7 = ((ln'.length : ℕ) : ℤ) ∧
      (∀ q, q ≠ 13 → q ≠ 10 → q ≠ 7 → σ'.loc q = σ.loc q) ∧ σ'.mem = σ.mem ∧ r' = r)
    30 hc (fun _ => ?_) (fun hn => absurd (by simpa using hf) hn)
    (by simp [Cond.cost, Expr.cost]) ?_
  · refine IEnds.setI (IPR.var g10) (by simp [Expr.cost]) fun σ1 s1 sl1 sm1 => ?_
    have h10 : σ1.loc 10 = ((a + iL*w : ℕ) : ℤ) := by rw [sl1 10 (by omega)]; exact g10
    have h1 : σ1.loc 1 = w := by rw [sl1 1 (by omega)]; exact g1
    have e2 : IPR lim σ1 r (v 10 +' v 1) ((a + iL*w + w : ℕ) : ℤ) :=
      IPR.addN (IPR.var h10) (IPR.var h1) (cS _ (by nlinarith))
    refine IEnds.setI e2 (by simp [Expr.cost]) fun σ2 s2 sl2 sm2 => ?_
    have h7 : σ2.loc 7 = ((x :: ln').length : ℕ) := by rw [sl2 7 (by omega), sl1 7 (by omega)]; exact g7
    have e3 : IPR lim σ2 r (v 7 -' k 1) (((x :: ln').length - 1 : ℕ) : ℤ) :=
      IPR.subN (IPR.var h7) (IPR.const (n := 1) (by omega)) (by simp) (cS _ (by simp only [List.length_cons] at hlA ⊢; omega))
    refine IEnds.setL e3 (by simp [Expr.cost]) fun σ3 s3 sl3 sm3 => ?_
    refine ⟨by rw [sl3 13 (by omega), sl2 13 (by omega)]; exact s1, ?_, by simpa using s3,
      fun q h13 h10' h7' => ?_, by rw [sm3, sm2, sm1], rfl⟩
    · rw [sl3 10 (by omega), s2]; congr 1; ring
    · rw [sl3 q h7', sl2 q h10', sl1 q h13]
  · rintro σ' r' ⟨c13, c10, c7, cq, cm, rfl⟩
    have tl := h2q3s_tail (P := P) (d := d) (σ := σ') (r := r') (src := a + iL*w) (w := w) (ws := ws)
      (t := t) E.std (by rw [cq 1 (by omega) (by omega) (by omega)]; exact g1)
      (by rw [cq 3 (by omega) (by omega) (by omega)]; exact g3)
      (by rw [cq 6 (by omega) (by omega) (by omega)]; exact l6) c13
      (fun j hj => by obtain ⟨h1, h2⟩ := hlive j hj; exact ⟨h1, h2⟩)
      (Or.inl (by nlinarith)) (by nlinarith)
    refine tl.mono (by simp [Cond.cost, Expr.cost] <;> omega) ?_
    rintro σ'' r'' ⟨hloc, hm, hout, hr, hl⟩
    have hmem' : ∀ j < w, σ''.mem (ws + t*w + j) = σ.mem (a + iL*w + j) := fun j hj => by
      rw [hm j hj, cm]
    refine ⟨by rw [hloc 6 (by omega) (by omega), cq 6 (by omega) (by omega) (by omega)]; exact l6,
      out ++ [x], ln', rn, rest, iL+1, iR, hAbs', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [hloc 0 (by omega) (by omega), cq 0 (by omega) (by omega) (by omega)]; exact g0
    · rw [hloc 1 (by omega) (by omega), cq 1 (by omega) (by omega) (by omega)]; exact g1
    · rw [hloc 2 (by omega) (by omega), cq 2 (by omega) (by omega) (by omega)]; exact g2
    · rw [hloc 3 (by omega) (by omega), cq 3 (by omega) (by omega) (by omega)]; exact g3
    · rw [hloc 4 (by omega) (by omega), cq 4 (by omega) (by omega) (by omega)]; exact g4
    · rw [hloc 7 (by omega) (by omega)]; exact c7
    · rw [hloc 8 (by omega) (by omega), cq 8 (by omega) (by omega) (by omega)]; exact g8
    · rw [hloc 10 (by omega) (by omega)]; exact c10
    · rw [hloc 11 (by omega) (by omega), cq 11 (by omega) (by omega) (by omega)]; exact g11
    · rw [hloc 5 (by omega) (by omega), cq 5 (by omega) (by omega) (by omega)]; exact g5
    · refine h2q3s_memI_step E (σ := σ) hMem (by obtain ⟨-, -, ho, -⟩ := hAbs; exact ho)
        (fun row hrow => E.rowlen row (h2q3sAbs_out_mem hAbs row hrow)) hxL hmem'
        (fun z hz => by rw [hout z hz, cm]) hr hl

set_option maxHeartbeats 1000000 in
theorem h2q3s_phaseC_right (E : H2q3sEnv lim m w a ws s cs μ0 r0) {t : ℕ} {out : List (List ℤ)}
    {y : List ℤ} {ln rn' : List (List ℤ)} {rest : List (List (List ℤ))} {iL iR : ℕ} {σ : State}
    {r : Set ℤ} (hAbs : h2q3sAbs cs t out ln (y :: rn') rest iL iR)
    (hReg : h2q3sReg m w a ws s k5 ln (y :: rn') iL iR σ) (hMem : h2q3sMemI w a ws μ0 r0 t out σ r)
    (l6 : σ.loc 6 = t) (ht : t < m) (hf : σ.loc 12 = 0)
    (hle : ln = [] ∨ ∃ x ln', ln = x :: ln' ∧ ¬ x ≤ y) :
    IEnds lim P d h2q3sPhaseC σ r (40*w+100) fun σ' r' => σ'.loc 6 = t ∧
      h2q3sPassI m w a ws s k5 cs μ0 r0 (t+1) σ' r' := by
  have hw100 := E.std.const_le
  have hsw := E.std.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have hlen := E.len
  have hyR := h2q3sAbs_headR hAbs
  have hiR : iR < m := by
    by_contra hh; rw [List.getElem?_eq_none (by omega)] at hyR; simp at hyR
  have hab := E.hab
  have hsp := E.hsp
  have hmw : (iR+1)*w ≤ m*w := Nat.mul_le_mul_right _ hiR
  have hmm : m ≤ m*w := Nat.le_mul_of_pos_right _ E.wpos
  have hlA := h2q3sAbs_len hAbs
  have htw : (t+1)*w ≤ m*w := Nat.mul_le_mul_right _ ht
  obtain ⟨g0, g1, g2, g3, g4, g7, g8, g10, g11, g5⟩ := hReg
  obtain ⟨hAbs', -⟩ := h2q3sAbs_right hAbs hle
  have hlive : ∀ j < w, a + iR*w + j < lim.space ∧ ((a + iR*w + j : ℕ) : ℤ) ∈ r := fun j hj => by
    refine ⟨by nlinarith, hMem.2.2.1 ?_⟩
    have := E.live (iR*w + j) (by nlinarith)
    rwa [← Nat.add_assoc] at this
  unfold h2q3sPhaseC
  have hc : ICR lim σ r (v 12 =' k 1) (σ.loc 12 = ((1 : ℕ) : ℤ)) :=
    ICR.eq (IPR.var rfl) (IPR.const (n := 1) (by omega))
  refine IEnds.iteI (Q₁ := fun σ' r' => σ'.loc 13 = ((a + iR*w : ℕ) : ℤ) ∧
      σ'.loc 11 = ((a + (iR+1)*w : ℕ) : ℤ) ∧ σ'.loc 8 = ((rn'.length : ℕ) : ℤ) ∧
      (∀ q, q ≠ 13 → q ≠ 11 → q ≠ 8 → σ'.loc q = σ.loc q) ∧ σ'.mem = σ.mem ∧ r' = r)
    30 hc (fun ht => absurd (by simpa using ht) (by rw [hf]; norm_num)) (fun _ => ?_)
    (by simp [Cond.cost, Expr.cost]) ?_
  · refine IEnds.setI (IPR.var g11) (by simp [Expr.cost]) fun σ1 s1 sl1 sm1 => ?_
    have h10 : σ1.loc 11 = ((a + iR*w : ℕ) : ℤ) := by rw [sl1 11 (by omega)]; exact g11
    have h1 : σ1.loc 1 = w := by rw [sl1 1 (by omega)]; exact g1
    have e2 : IPR lim σ1 r (v 11 +' v 1) ((a + iR*w + w : ℕ) : ℤ) :=
      IPR.addN (IPR.var h10) (IPR.var h1) (cS _ (by nlinarith))
    refine IEnds.setI e2 (by simp [Expr.cost]) fun σ2 s2 sl2 sm2 => ?_
    have h7 : σ2.loc 8 = ((y :: rn').length : ℕ) := by rw [sl2 8 (by omega), sl1 8 (by omega)]; exact g8
    have e3 : IPR lim σ2 r (v 8 -' k 1) (((y :: rn').length - 1 : ℕ) : ℤ) :=
      IPR.subN (IPR.var h7) (IPR.const (n := 1) (by omega)) (by simp) (cS _ (by simp only [List.length_cons] at hlA ⊢; omega))
    refine IEnds.setL e3 (by simp [Expr.cost]) fun σ3 s3 sl3 sm3 => ?_
    refine ⟨by rw [sl3 13 (by omega), sl2 13 (by omega)]; exact s1, ?_, by simpa using s3,
      fun q h13 h10' h7' => ?_, by rw [sm3, sm2, sm1], rfl⟩
    · rw [sl3 11 (by omega), s2]; congr 1; ring
    · rw [sl3 q h7', sl2 q h10', sl1 q h13]
  · rintro σ' r' ⟨c13, c10, c7, cq, cm, rfl⟩
    have tl := h2q3s_tail (P := P) (d := d) (σ := σ') (r := r') (src := a + iR*w) (w := w) (ws := ws)
      (t := t) E.std (by rw [cq 1 (by omega) (by omega) (by omega)]; exact g1)
      (by rw [cq 3 (by omega) (by omega) (by omega)]; exact g3)
      (by rw [cq 6 (by omega) (by omega) (by omega)]; exact l6) c13
      (fun j hj => by obtain ⟨h1, h2⟩ := hlive j hj; exact ⟨h1, h2⟩)
      (Or.inl (by nlinarith)) (by nlinarith)
    refine tl.mono (by simp [Cond.cost, Expr.cost] <;> omega) ?_
    rintro σ'' r'' ⟨hloc, hm, hout, hr, hl⟩
    have hmem' : ∀ j < w, σ''.mem (ws + t*w + j) = σ.mem (a + iR*w + j) := fun j hj => by
      rw [hm j hj, cm]
    refine ⟨by rw [hloc 6 (by omega) (by omega), cq 6 (by omega) (by omega) (by omega)]; exact l6,
      out ++ [y], ln, rn', rest, iL, iR+1, hAbs', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [hloc 0 (by omega) (by omega), cq 0 (by omega) (by omega) (by omega)]; exact g0
    · rw [hloc 1 (by omega) (by omega), cq 1 (by omega) (by omega) (by omega)]; exact g1
    · rw [hloc 2 (by omega) (by omega), cq 2 (by omega) (by omega) (by omega)]; exact g2
    · rw [hloc 3 (by omega) (by omega), cq 3 (by omega) (by omega) (by omega)]; exact g3
    · rw [hloc 4 (by omega) (by omega), cq 4 (by omega) (by omega) (by omega)]; exact g4
    · rw [hloc 7 (by omega) (by omega), cq 7 (by omega) (by omega) (by omega)]; exact g7
    · rw [hloc 8 (by omega) (by omega)]; exact c7
    · rw [hloc 10 (by omega) (by omega), cq 10 (by omega) (by omega) (by omega)]; exact g10
    · rw [hloc 11 (by omega) (by omega)]; exact c10
    · rw [hloc 5 (by omega) (by omega), cq 5 (by omega) (by omega) (by omega)]; exact g5
    · refine h2q3s_memI_step E (σ := σ) hMem (by obtain ⟨-, -, ho, -⟩ := hAbs; exact ho)
        (fun row hrow => E.rowlen row (h2q3sAbs_out_mem hAbs row hrow)) hyR hmem'
        (fun z hz => by rw [hout z hz, cm]) hr hl

end

end

end Frontier
end APSPResearch

end
end

section

-- proof-shrink (CSE: depth-sharing compression of theorem proofs)
set_option cse true
set_option cse.minSize 8

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink + linreal)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true

-- proof-shrink (lincert + CSE)

@[expose] public section


/-!
# H2 / Q3, the record sort: one merge pass
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam H2q3s5

noncomputable section

/-- One output record of a pass. -/
def h2q3sIter : Stmt := h2q3sPhaseA ;; (h2q3sPhaseB ;; h2q3sPhaseC)

section

variable {lim : Limits} {P : Program} {d : ℕ} {m w a ws s : ℕ} {k5 : ℤ} {cs : List (List (List ℤ))}
  {μ0 : ℕ → ℤ} {r0 : Set ℤ}

theorem h2q3s_iter (E : H2q3sEnv lim m w a ws s cs μ0 r0) {t : ℕ} {σ : State} {r : Set ℤ}
    (hI : h2q3sPassI m w a ws s k5 cs μ0 r0 t σ r) (l6 : σ.loc 6 = t) (ht : t < m) :
    IEnds lim P d h2q3sIter σ r (100*w+400) fun σ' r' => σ'.loc 6 = t ∧
      h2q3sPassI m w a ws s k5 cs μ0 r0 (t+1) σ' r' := by
  obtain ⟨out, ln, rn, rest, iL, iR, hAbs, hReg, hMem⟩ := hI
  unfold h2q3sIter
  refine IEnds.thenI 110 (h2q3s_phaseA (P := P) (d := d) E hAbs hReg hMem l6 ht) (by omega) ?_
  rintro σ1 r1 ⟨l6', ln', rn', rest', iL', iR', hAbs', hne, hReg', hMem'⟩
  refine IEnds.thenI (60*w+100) (h2q3s_phaseB (P := P) (d := d) E hAbs' hReg' hMem' l6' ht hne)
    (by omega) ?_
  rintro σ2 r2 ⟨l6'', hTake, hReg'', hMem''⟩
  rcases hTake with ⟨hf, x, ln'', rfl, hle⟩ | ⟨hf, y, rn'', rfl, hle⟩
  · exact (h2q3s_phaseC_left (P := P) (d := d) E hAbs' hReg'' hMem'' l6'' ht hf hle).mono
      (by omega) (fun _ _ h => h)
  · exact (h2q3s_phaseC_right (P := P) (d := d) E hAbs' hReg'' hMem'' l6'' ht hf hle).mono
      (by omega) (fun _ _ h => h)

theorem h2q3sPassI_update {t : ℕ} {σ : State} {r : Set ℤ} {v : ℤ}
    (h : h2q3sPassI m w a ws s k5 cs μ0 r0 t σ r) :
    h2q3sPassI m w a ws s k5 cs μ0 r0 t { σ with loc := Function.update σ.loc 6 v } r := by
  obtain ⟨out, ln, rn, rest, iL, iR, hAbs, ⟨g0, g1, g2, g3, g4, g7, g8, g10, g11, g5⟩, hMem⟩ := h
  refine ⟨out, ln, rn, rest, iL, iR, hAbs, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hMem⟩
  all_goals first
    | (simp only [Function.update_apply]; rw [if_neg (by omega)]; assumption)
    | skip

theorem h2q3s_loop (E : H2q3sEnv lim m w a ws s cs μ0 r0) {σ : State} {r : Set ℤ}
    (hI0 : h2q3sPassI m w a ws s k5 cs μ0 r0 0 { σ with loc := Function.update σ.loc 6 0 } r) :
    IEnds lim P d (Stmt.for 6 (v 0) h2q3sIter) σ r (m*(100*w+408)+6) fun σ' r' =>
      h2q3sPassI m w a ws s k5 cs μ0 r0 m σ' r' := by
  have hsw := E.std.space_le
  have hmm : m ≤ m*w := Nat.le_mul_of_pos_right _ E.wpos
  have hmw : (m : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by have := E.hab; have := E.hsp; omega : m ≤ lim.space)) hsw
  refine IEnds.for (h2q3sPassI m w a ws s k5 cs μ0 r0) m (100*w+400) hI0 ?_ ?_ ?_ hmw ?_
  · intro j σ1 r1 hj hl hI
    refine (h2q3s_iter (P := P) (d := d) E hI hl hj).mono (by omega) ?_
    rintro σ' r' ⟨h6, hI'⟩
    exact ⟨h6, h2q3sPassI_update hI'⟩
  · intro σ1 r1 hl hI
    exact hI
  · intro j σ1 r1 hj hl hI
    obtain ⟨out, ln, rn, rest, iL, iR, hAbs, ⟨g0, -⟩, hMem⟩ := hI
    exact ⟨trivial, by simpa [Expr.val] using g0, trivial⟩
  · simp [Expr.cost]; nlinarith


theorem h2q3s_flat_len {w : ℕ} : ∀ {L : List (List ℤ)}, (∀ row ∈ L, row.length = w) →
    L.flatten.length = L.length * w
  | [], _ => by simp
  | r :: L, h => by
    have := h2q3s_flat_len (w := w) (L := L) (fun row hr => h row (List.mem_cons_of_mem _ hr))
    rw [List.flatten_cons, List.length_append, this, h r (by simp), List.length_cons, Nat.succ_mul]
    ring

/-- One merge pass: runs of `s` into runs of `2s`, through the scratch. -/
def h2q3sPass : Stmt :=
  .set 7 (k 0) ;; (.set 8 (k 0) ;; (.set 10 (v 2) ;; (.set 11 (v 2) ;;
    (Stmt.for 6 (v 0) h2q3sIter ;; (.set 13 (v 3) ;; (.set 14 (v 2) ;;
      (.set 16 (v 0 *' v 1) ;; h2q3sCopy 13 14 16 15)))))))

set_option maxHeartbeats 1000000 in
theorem h2q3s_pass (E : H2q3sEnv lim m w a ws s cs μ0 r0) {σ : State} {r : Set ℤ}
    (l0 : σ.loc 0 = m) (l1 : σ.loc 1 = w) (l2 : σ.loc 2 = a) (l3 : σ.loc 3 = ws)
    (l4 : σ.loc 4 = s) (l5 : σ.loc 5 = k5) (hm : σ.mem = μ0) (hr : r0 ⊆ r) :
    IEnds lim P d h2q3sPass σ r (m*(140*w+408)+100) fun σ' r' =>
      σ'.loc 0 = m ∧ σ'.loc 1 = w ∧ σ'.loc 2 = a ∧ σ'.loc 3 = ws ∧ σ'.loc 4 = s ∧ σ'.loc 5 = k5 ∧
      Seg σ'.mem a (h2q3sPM cs).flatten.flatten ∧
      (∀ z, (z < a ∨ a + m*w ≤ z) → (z < ws ∨ ws + m*w ≤ z) → σ'.mem z = μ0 z) ∧ r0 ⊆ r' ∧
      ∀ j < m*w, ((a + j : ℕ) : ℤ) ∈ r' := by
  have hw100 := E.std.const_le
  have hsw := E.std.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have hab := E.hab
  have hsp := E.hsp
  have hlen := E.len
  have hmm : m ≤ m*w := Nat.le_mul_of_pos_right _ E.wpos
  unfold h2q3sPass
  refine IEnds.setI (IPR.const (n := 0) (by omega)) (by simp [Expr.cost]) fun σ1 s1 sl1 sm1 => ?_
  refine IEnds.setI (IPR.const (n := 0) (by omega)) (by simp [Expr.cost]) fun σ2 s2 sl2 sm2 => ?_
  refine IEnds.setI (IPR.var (x := 2) (z := (a : ℤ)) (by rw [sl2 2 (by omega), sl1 2 (by omega)]; exact l2))
    (by simp [Expr.cost]) fun σ3 s3 sl3 sm3 => ?_
  refine IEnds.setI (IPR.var (x := 2) (z := (a : ℤ)) (by rw [sl3 2 (by omega), sl2 2 (by omega), sl1 2 (by omega)]; exact l2))
    (by simp [Expr.cost]) fun σ4 s4 sl4 sm4 => ?_
  have g : ∀ q, q ≠ 7 → q ≠ 8 → q ≠ 10 → q ≠ 11 → σ4.loc q = σ.loc q := fun q a b c e => by
    rw [sl4 q e, sl3 q c, sl2 q b, sl1 q a]
  have m4 : σ4.mem = μ0 := by rw [sm4, sm3, sm2, sm1, hm]
  have hU : ∀ q, q ≠ 6 → ({ σ4 with loc := Function.update σ4.loc 6 0 } : State).loc q = σ4.loc q :=
    fun q h => by simp [Function.update_apply, h]
  have e140 : m*(140*w+408) = m*(100*w+408) + 40*(m*w) := by ring
  refine IEnds.thenI (Q₁ := h2q3sPassI m w a ws s k5 cs μ0 r0 m) (m*(100*w+408)+6) ?_
    (by simp [Expr.cost] <;> omega) ?_
  · refine h2q3s_loop (P := P) (d := d) E ?_
    refine ⟨[], [], [], cs, 0, 0, h2q3sAbs_init cs, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      h2q3sRows_nil _ _ _, fun z _ => ?_, hr, fun j hj => by simp at hj⟩
    · rw [hU 0 (by omega), g 0 (by omega) (by omega) (by omega) (by omega)]; exact l0
    · rw [hU 1 (by omega), g 1 (by omega) (by omega) (by omega) (by omega)]; exact l1
    · rw [hU 2 (by omega), g 2 (by omega) (by omega) (by omega) (by omega)]; exact l2
    · rw [hU 3 (by omega), g 3 (by omega) (by omega) (by omega) (by omega)]; exact l3
    · rw [hU 4 (by omega), g 4 (by omega) (by omega) (by omega) (by omega)]; exact l4
    · rw [hU 7 (by omega), sl4 7 (by omega), sl3 7 (by omega), sl2 7 (by omega)]; simpa using s1
    · rw [hU 8 (by omega), sl4 8 (by omega), sl3 8 (by omega)]; simpa using s2
    · rw [hU 10 (by omega), sl4 10 (by omega)]; simpa using s3
    · rw [hU 11 (by omega)]; simpa using s4
    · rw [hU 5 (by omega), g 5 (by omega) (by omega) (by omega) (by omega)]; exact l5
    · show σ4.mem z = μ0 z
      rw [m4]
  · rintro σ5 r5 ⟨out, ln, rn, rest, iL, iR, hAbs, ⟨g0, g1, g2, g3, g4, g7, g8, g10, g11, g5⟩, hMem⟩
    have hAbs' : h2q3sAbs cs cs.flatten.length out ln rn rest iL iR := by rw [hlen]; exact hAbs
    have hout := h2q3sAbs_final hAbs'
    have hol : ∀ row ∈ out, row.length = w := fun row hrow => E.rowlen row (h2q3sAbs_out_mem hAbs row hrow)
    obtain ⟨m1, m2, m3, m4⟩ := hMem
    have hol' : out.length = m := by obtain ⟨-, -, ho, -⟩ := hAbs; exact ho
    have hsegOut : Seg σ5.mem ws out.flatten := (h2q3s_rows_iff hol).mpr m1
    have hflen : out.flatten.length = m*w := by rw [h2q3s_flat_len hol, hol']
    refine IEnds.setI (IPR.var g3) (by simp [Expr.cost] <;> omega) fun σ6 s6 sl6 sm6 => ?_
    have g2' : σ6.loc 2 = a := by rw [sl6 2 (by omega)]; exact g2
    refine IEnds.setI (IPR.var g2') (by simp [Expr.cost] <;> omega) fun σ7 s7 sl7 sm7 => ?_
    have h7_0 : σ7.loc 0 = m := by rw [sl7 0 (by omega), sl6 0 (by omega)]; exact g0
    have h7_1 : σ7.loc 1 = w := by rw [sl7 1 (by omega), sl6 1 (by omega)]; exact g1
    have e16 : IPR lim σ7 r5 (v 0 *' v 1) ((m*w : ℕ) : ℤ) :=
      IPR.mulN (IPR.var h7_0) (IPR.var h7_1) (cS _ (by omega))
    refine IEnds.setI e16 (by simp [Expr.cost] <;> omega) fun σ8 s8 sl8 sm8 => ?_
    have h13 : σ8.loc 13 = ws := by rw [sl8 13 (by omega), sl7 13 (by omega)]; exact s6
    have h14 : σ8.loc 14 = a := by rw [sl8 14 (by omega)]; exact s7
    have hcp := h2q3s_copy (P := P) (d := d) (σ := σ8) (r := r5) (sr := 13) (dr := 14) (nr := 16)
      (jr := 15) (S := ws) (D := a) (n := m*w) E.std h13 h14 s8 (by omega) (by omega) (by omega)
      (fun j hj => ⟨by omega, m4 j hj⟩) (Or.inr hab) (by omega)
    refine hcp.mono (by simp [Expr.cost] <;> omega) ?_
    rintro σ' r' ⟨hloc, hm, hfr, hr', hl⟩
    have e8 : σ8.mem = σ5.mem := by rw [sm8, sm7, sm6]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hloc 0 (by omega), sl8 0 (by omega), sl7 0 (by omega), sl6 0 (by omega)]; exact g0
    · rw [hloc 1 (by omega), sl8 1 (by omega), sl7 1 (by omega), sl6 1 (by omega)]; exact g1
    · rw [hloc 2 (by omega), sl8 2 (by omega), sl7 2 (by omega), sl6 2 (by omega)]; exact g2
    · rw [hloc 3 (by omega), sl8 3 (by omega), sl7 3 (by omega), sl6 3 (by omega)]; exact g3
    · rw [hloc 4 (by omega), sl8 4 (by omega), sl7 4 (by omega), sl6 4 (by omega)]; exact g4
    · rw [hloc 5 (by omega), sl8 5 (by omega), sl7 5 (by omega), sl6 5 (by omega)]; exact g5
    · rw [← hout]
      intro i hi
      rw [hflen] at hi
      rw [hm i hi, e8]
      exact hsegOut i (by rw [hflen]; exact hi)
    · intro z hz1 hz2
      rw [hfr z (by omega), e8, m2 z (by omega)]
    · exact m3.trans hr'
    · exact hl

end

end

end Frontier
end APSPResearch

end
end

section

-- proof-shrink (CSE: depth-sharing compression of theorem proofs)
set_option cse true
set_option cse.minSize 8

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink + linreal)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true

-- proof-shrink (lincert + CSE)

@[expose] public section


/-!
# H2 / Q3, the record sort: the passes
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam H2q3s5

noncomputable section

theorem h2q3s_sumbound (m X : ℕ) :
    ∑ j ∈ Finset.range m, (38 + (if 2^j < m then X else 0)) ≤ 38*m + (Nat.log 2 m + 1)*X := by
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have h : ∑ j ∈ Finset.range m, (if 2^j < m then X else 0) =
      ((Finset.range m).filter (fun j => 2^j < m)).card * X := by
    rw [← Finset.sum_filter]; simp
  rw [h]
  have hc : ((Finset.range m).filter (fun j => 2^j < m)).card ≤ Nat.log 2 m + 1 := by
    have : (Finset.range m).filter (fun j => 2^j < m) ⊆ Finset.range (Nat.log 2 m + 1) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      have := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hj.2.le
      omega
    simpa using Finset.card_le_card this
  have := Nat.mul_le_mul_right X hc
  omega

theorem h2q3s_flat_singletons (rows : List (List ℤ)) : (rows.map fun r => [r]).flatten = rows := by
  induction rows with
  | nil => rfl
  | cons r t ih => simp [ih]

/-- The sort: doubling run width `v 4` until it reaches `m` (at most `m` rounds, idle ones are
cheap). -/
def h2q3sSortBody : Stmt :=
  .set 4 (k 1) ;; Stmt.for 5 (v 0)
    (.ite (v 4 <' v 0) (h2q3sPass ;; .set 4 (v 4 +' v 4)) .skip)

/-- The invariant of the passes loop after `j` rounds. -/
def h2q3sDrvI (m w a ws : ℕ) (rows : List (List ℤ)) (μ : ℕ → ℤ) (r0 : Set ℤ) (j : ℕ)
    (σ : State) (r : Set ℤ) : Prop :=
  ∃ (s : ℕ) (cs : List (List (List ℤ))), σ.loc 0 = m ∧ σ.loc 1 = w ∧ σ.loc 2 = a ∧ σ.loc 3 = ws ∧
    σ.loc 4 = s ∧ h2q3sGood s cs ∧ cs.flatten.Perm rows ∧ 1 ≤ s ∧ s ≤ 2*m+1 ∧ min (2^j) m ≤ s ∧
    Seg σ.mem a cs.flatten.flatten ∧
    (∀ z, (z < a ∨ a + m*w ≤ z) → (z < ws ∨ ws + m*w ≤ z) → σ.mem z = μ z) ∧ r0 ⊆ r ∧
    ∀ i < m*w, ((a + i : ℕ) : ℤ) ∈ r


section

variable {lim : Limits} {P : Program} {d : ℕ} {m w a ws : ℕ} {rows : List (List ℤ)} {μ : ℕ → ℤ}
  {r0 : Set ℤ}

theorem h2q3sDrvI_update {j : ℕ} {σ : State} {r : Set ℤ} {v : ℤ}
    (h : h2q3sDrvI m w a ws rows μ r0 j σ r) :
    h2q3sDrvI m w a ws rows μ r0 j { σ with loc := Function.update σ.loc 5 v } r := by
  obtain ⟨s, cs, g0, g1, g2, g3, g4, hg, hp, hs1, hs2, hmin, hseg, hfr, hr0, hl⟩ := h
  refine ⟨s, cs, ?_, ?_, ?_, ?_, ?_, hg, hp, hs1, hs2, hmin, hseg, hfr, hr0, hl⟩
  all_goals first
    | (simp only [Function.update_apply]; rw [if_neg (by omega)]; assumption)
    | skip

set_option maxHeartbeats 2000000 in
theorem h2q3s_drv_round (hS : Std lim) (hw : 0 < w) (hlen : rows.length = m)
    (hrl : ∀ row ∈ rows, row.length = w) (hab : a + m*w ≤ ws) (hsp : ws + m*w ≤ lim.space)
    {j : ℕ} {σ : State} {r : Set ℤ} (hI : h2q3sDrvI m w a ws rows μ r0 j σ r)
    (l5 : σ.loc 5 = j) :
    IEnds lim P d (.ite (v 4 <' v 0) (h2q3sPass ;; .set 4 (v 4 +' v 4)) .skip) σ r
      (30 + (if 2^j < m then m*(140*w+408)+120 else 0)) fun σ' r' =>
        σ'.loc 5 = j ∧ h2q3sDrvI m w a ws rows μ r0 (j+1) σ' r' := by
  have hw100 := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have hmm : m ≤ m*w := Nat.le_mul_of_pos_right _ hw
  obtain ⟨s, cs, g0, g1, g2, g3, g4, hg, hp, hs1, hs2, hmin, hseg, hfr, hr0, hl⟩ := hI
  have hc : ICR lim σ r (v 4 <' v 0) ((s : ℤ) < (m : ℤ)) := ICR.lt (IPR.var g4) (IPR.var g0)
  refine IEnds.iteL hc (fun ht => ?_) (fun ht => ?_) (by simp [Cond.cost, Expr.cost] <;> omega)
  · have hsm : s < m := by exact_mod_cast ht
    have h2j : 2^j < m := by
      have : min (2^j) m ≤ s := hmin
      omega
    rw [if_pos h2j]
    have hcl : ∀ row ∈ cs.flatten, row.length = w := fun row hrow => hrl row (hp.mem_iff.mp hrow)
    have hflen : cs.flatten.length = m := by rw [hp.length_eq, hlen]
    have E : H2q3sEnv lim m w a ws s cs σ.mem r := ⟨hS, hw, hg, hcl, hflen,
      (h2q3s_rows_iff hcl).mp hseg, fun i hi => hl i hi, hab, hsp⟩
    refine IEnds.thenI (m*(140*w+408)+100) (h2q3s_pass (P := P) (d := d) (k5 := (j : ℤ)) E g0 g1 g2 g3 g4
      l5 rfl subset_rfl) (by simp [Cond.cost, Expr.cost] <;> omega) ?_
    rintro σ1 r1 ⟨q0, q1, q2, q3, q4, q5, hseg1, hfr1, hr1, hl1⟩
    have e2s : s + s ≤ lim.space := by omega
    refine IEnds.setL (IPR.addN (IPR.var q4) (IPR.var q4) (cS _ e2s)) (by simp [Expr.cost] <;> omega)
      fun σ2 s2 sl2 sm2 => ?_
    refine ⟨by rw [sl2 5 (by omega)]; exact q5, s + s, h2q3sPM cs, ?_, ?_, ?_, ?_, s2,
      h2q3sGood_pm s cs hg |> fun h => by simpa [two_mul] using h, ?_, by omega, by omega, ?_, ?_,
      ?_, ?_, ?_⟩
    · rw [sl2 0 (by omega)]; exact q0
    · rw [sl2 1 (by omega)]; exact q1
    · rw [sl2 2 (by omega)]; exact q2
    · rw [sl2 3 (by omega)]; exact q3
    · exact (h2q3sPM_perm cs).trans hp
    · have : min (2^j) m ≤ s := hmin
      have h3 : 2^j ≤ s := by omega
      have : 2^(j+1) = 2*2^j := by ring
      omega
    · show Seg σ2.mem a (h2q3sPM cs).flatten.flatten
      rw [sm2]; exact hseg1
    · intro z hz1 hz2
      show σ2.mem z = μ z
      rw [sm2, hfr1 z hz1 hz2, hfr z hz1 hz2]
    · exact hr0.trans hr1
    · exact hl1
  · have hsm : m ≤ s := by
      have : ¬ (s : ℤ) < m := ht
      omega
    refine IEnds.skip ⟨l5, s, cs, g0, g1, g2, g3, g4, hg, hp, hs1, hs2, ?_, hseg, hfr, hr0, hl⟩
    exact le_trans (min_le_right _ _) hsm

end


theorem h2q3s_cost_arith (m w u : ℕ) (hu : 1 ≤ u) :
    38*m + u*(m*(140*w+408)+120) + 20 ≤ 500*((m+1)*u*(w+1)) := by
  obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
  nlinarith [Nat.zero_le (v*m*w), Nat.zero_le (v*m), Nat.zero_le (v*w), Nat.zero_le v,
    Nat.zero_le (m*w), Nat.zero_le (m), Nat.zero_le w]


section

variable {lim : Limits} {P : Program} {d : ℕ} {m w a ws : ℕ} {rows : List (List ℤ)} {μ : ℕ → ℤ}
  {r0 : Set ℤ}

set_option maxHeartbeats 4000000 in
theorem h2q3s_sort_body (hS : Std lim) (hw : 0 < w) (hlen : rows.length = m)
    (hrl : ∀ row ∈ rows, row.length = w) (hseg : Seg μ a rows.flatten)
    (hdense : oracleLightDenseSpan r0 a (m*w)) (hab : a + m*w ≤ ws) (hsp : ws + m*w ≤ lim.space)
    (hmw : ((m*w : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d h2q3sSortBody ⟨frame [(m : ℤ), (w : ℤ), (a : ℤ), (ws : ℤ)], μ⟩ r0
      (500*((m+1)*(Nat.log 2 m+1)*(w+1))) fun σ' r' =>
        SameOn (fun y => (y < a ∨ a + m*w ≤ y) ∧ (y < ws ∨ ws + m*w ≤ y)) μ σ'.mem ∧ r0 ⊆ r' ∧
          oracleLightDenseSpan r' a (m*w) ∧ Seg σ'.mem a (h2Q3NSorted rows).flatten := by
  have hw100 := hS.const_le
  have hsw := hS.space_le
  have hmm : m ≤ m*w := Nat.le_mul_of_pos_right _ hw
  have hmw' : (m : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hmm) hmw
  have f0 : (⟨frame [(m : ℤ), (w : ℤ), (a : ℤ), (ws : ℤ)], μ⟩ : State).loc 0 = m := by simp [frame]
  have f1 : (⟨frame [(m : ℤ), (w : ℤ), (a : ℤ), (ws : ℤ)], μ⟩ : State).loc 1 = w := by simp [frame]
  have f2 : (⟨frame [(m : ℤ), (w : ℤ), (a : ℤ), (ws : ℤ)], μ⟩ : State).loc 2 = a := by simp [frame]
  have f3 : (⟨frame [(m : ℤ), (w : ℤ), (a : ℤ), (ws : ℤ)], μ⟩ : State).loc 3 = ws := by simp [frame]
  have hlive : ∀ i < m*w, ((a + i : ℕ) : ℤ) ∈ r0 := fun i hi => by
    have := hdense i (by positivity) (by exact_mod_cast hi)
    simpa using this
  have hA : 1 ≤ (m+1)*(Nat.log 2 m+1)*(w+1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold h2q3sSortBody
  refine IEnds.setI (IPR.const (n := 1) (by omega)) (by simp [Expr.cost]; omega)
    fun σ1 s1 sl1 sm1 => ?_
  have m1 : σ1.mem = μ := sm1
  refine IEnds.forVar (lim := lim) (P := P) (d := d) (i := 5) (hi := v 0)
    (I := h2q3sDrvI m w a ws rows μ r0) m (fun j => 30 + (if 2^j < m then m*(140*w+408)+120 else 0))
    ?_ ?_ ?_ ?_ hmw' ?_
  · refine ⟨1, rows.map (fun r => [r]), ?_, ?_, ?_, ?_, ?_, h2q3sGood_init rows, ?_, le_rfl,
      by omega, ?_, ?_, ?_, subset_rfl, hlive⟩
    · simp only [Function.update_apply]; rw [if_neg (by omega), sl1 0 (by omega)]; exact f0
    · simp only [Function.update_apply]; rw [if_neg (by omega), sl1 1 (by omega)]; exact f1
    · simp only [Function.update_apply]; rw [if_neg (by omega), sl1 2 (by omega)]; exact f2
    · simp only [Function.update_apply]; rw [if_neg (by omega), sl1 3 (by omega)]; exact f3
    · simp only [Function.update_apply]; rw [if_neg (by omega)]; simpa using s1
    · rw [h2q3s_flat_singletons]
    · simp
    · show Seg σ1.mem a _
      rw [m1, h2q3s_flat_singletons]; exact hseg
    · intro z _ _
      show σ1.mem z = μ z
      rw [m1]
  · intro j σ r hj hl hI
    refine (h2q3s_drv_round (P := P) (d := d) hS hw hlen hrl hab hsp hI hl).mono le_rfl ?_
    rintro σ' r' ⟨h5, hI'⟩
    exact ⟨h5, h2q3sDrvI_update hI'⟩
  · intro σ r hl hI
    obtain ⟨s, cs, g0, g1, g2, g3, g4, hg, hp, hs1, hs2, hmin, hseg', hfr, hr0, hl'⟩ := hI
    have hflen : cs.flatten.length = m := by rw [hp.length_eq, hlen]
    have hms : m ≤ s := by
      have := Nat.lt_two_pow_self (n := m)
      have : min (2^m) m ≤ s := hmin
      omega
    have hsorted := h2q3sGood_final hg (by omega)
    have heq : cs.flatten = h2Q3NSorted rows := h2q3s_sorted_eq hp hsorted
    refine ⟨fun b hb => hfr b hb.1 hb.2, hr0, fun i hi0 hi1 => ?_, heq ▸ hseg'⟩
    have := hl' i.toNat (by omega)
    have e : ((a + i.toNat : ℕ) : ℤ) = (a : ℤ) + i := by omega
    rwa [e] at this
  · intro j σ r hj hl hI
    obtain ⟨s, cs, g0, -⟩ := hI
    exact ⟨trivial, by simpa [Expr.val] using g0, trivial⟩
  · have h1 := h2q3s_sumbound m (m*(140*w+408)+120)
    have h2 := h2q3s_cost_arith m w (Nat.log 2 m + 1) (by omega)
    have e : ∑ j ∈ Finset.range m, ((v 0).cost + (30 + (if 2^j < m then m*(140*w+408)+120 else 0)) + 7) =
        ∑ j ∈ Finset.range m, (38 + (if 2^j < m then m*(140*w+408)+120 else 0)) :=
      Finset.sum_congr rfl fun j _ => by simp [Expr.cost]; ring
    rw [e]
    simp only [Expr.cost]
    omega

end

end

end Frontier
end APSPResearch

end
end

section

@[expose] public section


/-!
# Two-sided space-monotonicity frames (`ModSr2SpaceFrame`)
-/

namespace APSPResearch
namespace Frontier

open Light

section SpaceMono

variable {P : Program}

theorem Expr.safe_of_space_le {lim : Limits} {S : ℕ} (hS : S ≤ lim.space) {σ : State} :
    ∀ e : Expr, e.Safe { lim with space := S } σ → e.Safe lim σ
  | .const _, h => h
  | .var _, h => h
  | .op _ a b, h => ⟨Expr.safe_of_space_le hS a h.1, Expr.safe_of_space_le hS b h.2.1, h.2.2⟩
  | .load a, h => ⟨Expr.safe_of_space_le hS a h.1, h.2.1, lt_of_lt_of_le h.2.2 (by exact_mod_cast hS)⟩

theorem Cond.safe_of_space_le {lim : Limits} {S : ℕ} (hS : S ≤ lim.space) {σ : State} :
    ∀ c : Cond, c.Safe { lim with space := S } σ → c.Safe lim σ
  | .lt a b, h => ⟨Expr.safe_of_space_le hS a h.1, Expr.safe_of_space_le hS b h.2⟩
  | .eq a b, h => ⟨Expr.safe_of_space_le hS a h.1, Expr.safe_of_space_le hS b h.2⟩

/-- A run in the first `S` cells is a run in the whole memory. -/
theorem Exec.of_space_le {lim : Limits} {S : ℕ} (hS : S ≤ lim.space) {d : ℕ} {s : Stmt}
    {σ σ' : State} {c : ℕ} (h : Exec { lim with space := S } P d s σ σ' c) :
    Exec lim P d s σ σ' c := by
  induction h with
  | skip => exact .skip
  | set hs => exact .set (Expr.safe_of_space_le hS _ hs)
  | store ha he hA =>
    exact .store (Expr.safe_of_space_le hS _ ha) (Expr.safe_of_space_le hS _ he)
      ⟨hA.1, lt_of_lt_of_le hA.2 (by exact_mod_cast hS)⟩
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | iteTrue hc hh _ ih => exact .iteTrue (Cond.safe_of_space_le hS _ hc) hh ih
  | iteFalse hc hh _ ih => exact .iteFalse (Cond.safe_of_space_le hS _ hc) hh ih
  | whileFalse hc hh => exact .whileFalse (Cond.safe_of_space_le hS _ hc) hh
  | whileTrue hc hh _ _ ih₁ ih₂ => exact .whileTrue (Cond.safe_of_space_le hS _ hc) hh ih₁ ih₂
  | call ha hb hd _ ih =>
    exact .call (fun e he => Expr.safe_of_space_le hS e (ha e he)) hb hd ih

/-- **Upper frame by a smaller memory.** A procedure that meets `R` in the first `S` cells meets
it in the whole memory and keeps every cell from `S` on. -/
theorem Meets.space_frame {lim : Limits} {S p d : ℕ} {vals : List ℤ} {μ : ℕ → ℤ} {T : ℕ}
    {R : ℤ → (ℕ → ℤ) → Prop} (hS : S ≤ lim.space)
    (h : Meets { lim with space := S } P p d vals μ T R) :
    ∃ body, P[p]? = some body ∧ ∃ σ' c, Exec lim P d body ⟨frame vals, μ⟩ σ' c ∧ c ≤ T ∧
      R (σ'.loc 0) σ'.mem ∧ SameOn (S ≤ ·) μ σ'.mem := by
  obtain ⟨body, hb, σ', c, he, hc, hR⟩ := h
  exact ⟨body, hb, σ', c, Exec.of_space_le hS he, hc, hR, fun a ha => he.mem_outside a ha⟩

end SpaceMono

end Frontier
end APSPResearch

end
end

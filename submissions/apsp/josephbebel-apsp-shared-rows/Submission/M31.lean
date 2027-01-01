module

public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith
public import Submission.M13
public import Submission.M14
public import Submission.M15
public import Submission.M16
public import Submission.M19
public import Submission.M23
public import Submission.M24
public import Submission.M32
set_option autoImplicit true
set_option maxHeartbeats 800000


/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/

section

/-!
# Theorem 5: an instance of the task, in the terms of Section 2

An instance of the thin matrix product is given by lists in the memory. This file reads them as the
matrices X and Y and the set W of Section 2, and has the facts that link the two descriptions.
-/

@[expose] public section

namespace Light.Sec2

open ThreeSumApsp

/-- The first matrix of an instance. -/
def ThinX (x : ThinInst) (m : ℕ) : Matrix (Fin x.N) (Fin (D m)) ℤ :=
  fun i j => x.X.getD (i * D m + j) 0

/-- The second matrix of an instance. -/
def ThinY (x : ThinInst) (m : ℕ) : Matrix (Fin (D m)) (Fin x.N) ℤ :=
  fun i j => x.Y.getD (i * x.N + j) 0

/-- The set of the wanted positions of an instance. -/
def ThinW (x : ThinInst) : Finset (Fin x.N × Fin x.N) :=
  Finset.univ.filter fun q => ((q.1 : ℕ), (q.2 : ℕ)) ∈ x.WI.zip x.WJ

/-- The regime of Theorem 5, in terms of the sizes: D = 4^m with m ≥ 1, N ≥ D^18, and at
most N²/√D wanted positions. -/
structure Regime (N D w m : ℕ) : Prop where
  hm : 1 ≤ m
  hD : D = 4 ^ m
  hN : D ^ 18 ≤ N
  hw : w * 2 ^ m ≤ N ^ 2

/-- N ≥ D^18, with D written as the paper's D = 4^m. -/
theorem Regime.pow_le {N D w m : ℕ} (h : Regime N D w m) : ThreeSumApsp.D m ^ 18 ≤ N := by
  have hN := h.hN
  rwa [h.hD] at hN

/-- The sizes are in the regime of Theorem 5, for some m. -/
def InRegime (N D w : ℕ) : Prop := ∃ m : ℕ, Regime N D w m

/-- The regime of Theorem 5, for an instance. -/
abbrev Regime5 (x : ThinInst) (m : ℕ) : Prop := Regime x.N x.D x.w m

/-- The row of the wanted position number i. -/
def thinI (x : ThinInst) (i : ℕ) : ℕ := x.WI.getD i 0

/-- The column of the wanted position number i. -/
def thinJ (x : ThinInst) (i : ℕ) : ℕ := x.WJ.getD i 0

variable {x : ThinInst} {m : ℕ} {μ : ℕ → ℤ} {fr : ℕ}

/-- A list of n k numbers in the memory is an n × k matrix, row by row. -/
theorem matAt_getD {n k a : ℕ} {l : List ℤ} (h : Seg μ a l) (hlen : l.length = n * k) :
    MatAt μ a (fun (i : Fin n) (j : Fin k) => l.getD (i * k + j) 0) := fun i j => by
  rw [Nat.add_assoc]
  exact h.getD (hlen ▸ Nat.mul_add_lt_mul i.isLt j.isLt) 0

/-- The first matrix lies in the memory, row by row. -/
theorem matAt_thinX (hD : x.D = 4 ^ m) (hpre : x.Pre μ fr) : MatAt μ x.x (ThinX x m) :=
  matAt_getD hpre.segX (hpre.lenX.trans (by rw [hD]; rfl))

/-- The second matrix lies in the memory, row by row. -/
theorem matAt_thinY (hD : x.D = 4 ^ m) (hpre : x.Pre μ fr) : MatAt μ x.y (ThinY x m) :=
  matAt_getD hpre.segY (hpre.lenY.trans (by rw [hD]; rfl))

/-- The entries of the first matrix are bounded by U. -/
theorem abs_thinX_le (hpre : x.Pre μ fr) (i : Fin x.N) (j : Fin (D m)) : |ThinX x m i j| ≤ x.U := by
  exact hpre.leX.abs_getD_le (by positivity) _

/-- The entries of the second matrix are bounded by U. -/
theorem abs_thinY_le (hpre : x.Pre μ fr) (i : Fin (D m)) (j : Fin x.N) : |ThinY x m i j| ≤ x.U := by
  exact hpre.leY.abs_getD_le (by positivity) _

/-- The entry asked for by the task is the entry of the product of the two matrices. -/
theorem thinEntry_eq_mul (hD : x.D = 4 ^ m) (I J : Fin x.N) :
    thinEntry x.N x.D x.X x.Y I J = (ThinX x m * ThinY x m) I J := by
  have hDm : x.D = D m := hD
  unfold thinEntry
  rw [hDm, List.sum_map_range, Finset.sum_range, Matrix.mul_apply]
  rfl

section positions

variable {i : ℕ}

/-- A number of a wanted position is an index of the list of the rows. -/
theorem _root_.Light.ThinInst.Pre.lt_lenWI (hpre : x.Pre μ fr) (hi : i < x.w) : i < x.WI.length :=
  hi.trans_eq hpre.lenWI.symm

/-- A number of a wanted position is an index of the list of the columns. -/
theorem _root_.Light.ThinInst.Pre.lt_lenWJ (hpre : x.Pre μ fr) (hi : i < x.w) : i < x.WJ.length :=
  hi.trans_eq hpre.lenWJ.symm

/-- A number of a wanted position is an index of the list of the positions. -/
theorem _root_.Light.ThinInst.Pre.lt_lenZip (hpre : x.Pre μ fr) (hi : i < x.w) :
    i < (x.WI.zip x.WJ).length := by
  simp [hpre.lenWI, hpre.lenWJ, hi]

theorem thinI_eq (h : i < x.WI.length) : thinI x i = x.WI[i] := List.getD_eq_getElem _ _ h

theorem thinJ_eq (h : i < x.WJ.length) : thinJ x i = x.WJ[i] := List.getD_eq_getElem _ _ h

/-- The rows of the wanted positions are rows of the matrix. -/
theorem thinI_lt (hpre : x.Pre μ fr) (hi : i < x.w) : thinI x i < x.N := by
  rw [thinI_eq (hpre.lt_lenWI hi)]
  exact hpre.ltWI _ (List.getElem_mem _)

/-- The columns of the wanted positions are columns of the matrix. -/
theorem thinJ_lt (hpre : x.Pre μ fr) (hi : i < x.w) : thinJ x i < x.N := by
  rw [thinJ_eq (hpre.lt_lenWJ hi)]
  exact hpre.ltWJ _ (List.getElem_mem _)

/-- The rows of the wanted positions, in the memory. -/
theorem mem_thinI (hpre : x.Pre μ fr) (hi : i < x.w) : μ (x.wi + i) = (thinI x i : ℕ) := by
  rw [thinI_eq (hpre.lt_lenWI hi), hpre.segWI i (by simpa using hpre.lt_lenWI hi),
    List.getElem_map]

/-- The columns of the wanted positions, in the memory. -/
theorem mem_thinJ (hpre : x.Pre μ fr) (hi : i < x.w) : μ (x.wj + i) = (thinJ x i : ℕ) := by
  rw [thinJ_eq (hpre.lt_lenWJ hi), hpre.segWJ i (by simpa using hpre.lt_lenWJ hi),
    List.getElem_map]

end positions

/-- The wanted positions are different. -/
theorem thin_inj (hpre : x.Pre μ fr) :
    ∀ i < x.w, ∀ j < x.w, thinI x i = thinI x j → thinJ x i = thinJ x j → i = j := by
  intro i hi j hj hrow hcol
  rw [thinI_eq (hpre.lt_lenWI hi), thinI_eq (hpre.lt_lenWI hj)] at hrow
  rw [thinJ_eq (hpre.lt_lenWJ hi), thinJ_eq (hpre.lt_lenWJ hj)] at hcol
  refine (hpre.nodup.getElem_inj_iff (hi := hpre.lt_lenZip hi) (hj := hpre.lt_lenZip hj)).1 ?_
  rw [List.getElem_zip, List.getElem_zip, hrow, hcol]

/-- The set of the wanted positions, from the two functions. -/
theorem thinW_eq_wantedSet (hpre : x.Pre μ fr) :
    ThinW x = wantedSet x.N x.w (thinI x) (thinJ x) := by
  ext q
  simp only [ThinW, wantedSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem h
    have hi' : i < x.WI.length ∧ i < x.WJ.length := by simpa using hi
    rw [List.getElem_zip] at he
    obtain ⟨e1, e2⟩ := Prod.mk.inj he
    exact ⟨i, by rw [← hpre.lenWI]; exact hi'.1, by rw [thinI_eq hi'.1, e1],
      by rw [thinJ_eq hi'.2, e2]⟩
  · rintro ⟨i, hi, e1, e2⟩
    rw [thinI_eq (hpre.lt_lenWI hi)] at e1
    rw [thinJ_eq (hpre.lt_lenWJ hi)] at e2
    have : ((q.1 : ℕ), (q.2 : ℕ)) = (x.WI.zip x.WJ)[i]'(hpre.lt_lenZip hi) := by
      rw [List.getElem_zip, e1, e2]
    rw [this]
    exact List.getElem_mem _

/-- There is one answer for each wanted position. -/
theorem length_thinOut (hpre : x.Pre μ fr) : (thinOut x.N x.D x.X x.Y x.WI x.WJ).length = x.w := by
  simp [thinOut, hpre.lenWI, hpre.lenWJ]

/-- The answer number i. -/
theorem getD_thinOut (hpre : x.Pre μ fr) {i : ℕ} (hi : i < x.w) :
    (thinOut x.N x.D x.X x.Y x.WI x.WJ).getD i 0
      = thinEntry x.N x.D x.X x.Y (thinI x i) (thinJ x i) := by
  rw [thinI_eq (hpre.lt_lenWI hi), thinJ_eq (hpre.lt_lenWJ hi)]
  unfold thinOut
  rw [List.getD_eq_getElem _ _ (by simpa using hpre.lt_lenZip hi), List.getElem_map,
    List.getElem_zip]

end Light.Sec2

end
end

section

/-!
# The wanted entries of a thin matrix product, as inner products

X is an N × D matrix at the address x and Y a D × N matrix at y, both row by row, with entries of
absolute value at most U; the cells from wi and from wj on hold the rows and the columns of w wanted
positions.  thinBrute(N, D, w, U, x, y, wi, wj, out, fr) computes every wanted entry (XY)[I, J] as
the inner product of row I of X and column J of Y, and writes it to the cells from out on.  It is
right on every instance for which D U² fits in a word, so that no partial sum overflows; it is what
the solver of Theorem 5 falls back to outside the regime of the theorem.  At most
40 (w + 1) (D + 1) steps.

bruteInner_spec treats the inner product: after t rounds the sum holds the first t terms
(brutePartial), which stay within a word (abs_brutePartial_le).  bruteRound_spec treats one wanted
position, and thinBrute_spec the loop over the positions.
-/

@[expose] public section

namespace Light.Sec2

open ThreeSumApsp

variable {lim : Limits} {P : Program} {d : ℕ}

namespace Brute

/-- Local 10 of thinBrute: the number of the position. -/
abbrev Pos : ℕ := 10
/-- Local 11 of thinBrute: the index t of the inner product. -/
abbrev Idx : ℕ := 11
/-- Local 12 of thinBrute: the address of X[I, t]. -/
abbrev CellX : ℕ := 12
/-- Local 13 of thinBrute: the address of Y[t, J]. -/
abbrev CellY : ℕ := 13
/-- Local 14 of thinBrute: the sum. -/
abbrev Sum : ℕ := 14

end Brute

open ThinArg Brute

/-- The inner product. -/
def bruteInner : Stmt :=
  .while (v Idx <' v Cols) (
    .set Sum (v Sum +' M (v CellX) *' M (v CellY)) ;;
    .set CellX (v CellX +' k 1) ;;
    .set CellY (v CellY +' v Rows) ;;
    .set Idx (v Idx +' k 1))

/-- One wanted position: the inner product, the store, and the step to the next position. -/
def bruteRound : Stmt :=
  .set Idx (k 0) ;;
  .set CellX (v AdrX +' M (v AdrWI +' v Pos) *' v Cols) ;;
  .set CellY (v AdrY +' M (v AdrWJ +' v Pos)) ;;
  .set Sum (k 0) ;;
  bruteInner ;;
  .store (v AdrOut +' v Pos) (v Sum) ;;
  .set Pos (v Pos +' k 1)

/-- thinBrute(N, D, w, U, x, y, wi, wj, out, fr). -/
def thinBruteBody : Stmt :=
  .while (v Pos <' v Wanted) bruteRound

/-- The locals of thinBrute: the arguments, the number i of the position, the index t, the two
addresses px and py, and the sum s.  In the place of U stands whatever number u has been passed: the
program never reads it. -/
def bruteLocs (x : ThinInst) (u : ℤ) (fr i t px py : ℕ) (s : ℤ) : List ℤ :=
  [(x.N : ℤ), (x.D : ℤ), (x.w : ℤ), u, (x.x : ℤ), (x.y : ℤ), (x.wi : ℤ), (x.wj : ℤ), (x.out : ℤ),
    (fr : ℤ), (i : ℤ), (t : ℤ), (px : ℤ), (py : ℤ), s]

/-! ## The partial sums -/

/-- The first n terms of the inner product. -/
def brutePartial (N D : ℕ) (X Y : List ℤ) (I J n : ℕ) : ℤ :=
  ((List.range n).map fun t => X.getD (I * D + t) 0 * Y.getD (t * N + J) 0).sum

/-- One more term. -/
theorem brutePartial_succ (N D : ℕ) (X Y : List ℤ) (I J n : ℕ) :
    brutePartial N D X Y I J (n + 1)
      = brutePartial N D X Y I J n + X.getD (I * D + n) 0 * Y.getD (n * N + J) 0 := by
  simp [brutePartial, List.range_succ]

/-- A term of the inner product is at most U². -/
theorem abs_bruteTerm_le {X Y : List ℤ} {U : ℕ} (hX : AbsLe X U) (hY : AbsLe Y U) (a b : ℕ) :
    |X.getD a 0 * Y.getD b 0| ≤ (U * U : ℕ) := by
  rw [abs_mul]
  push_cast
  exact mul_le_mul (hX.abs_getD_le (by positivity) a) (hY.abs_getD_le (by positivity) b)
    (abs_nonneg _) (by positivity)

/-- The first n terms add up to at most n U². -/
theorem abs_brutePartial_le {N D : ℕ} {X Y : List ℤ} {U : ℕ} (hX : AbsLe X U) (hY : AbsLe Y U)
    (I J n : ℕ) : |brutePartial N D X Y I J n| ≤ n * (U * U : ℕ) := by
  induction n with
  | zero => simp [brutePartial]
  | succ n ih =>
    rw [brutePartial_succ]
    calc |brutePartial N D X Y I J n + X.getD (I * D + n) 0 * Y.getD (n * N + J) 0|
        ≤ |brutePartial N D X Y I J n| + |X.getD (I * D + n) 0 * Y.getD (n * N + J) 0| :=
          abs_add_le _ _
      _ ≤ n * (U * U : ℕ) + (U * U : ℕ) := add_le_add ih (abs_bruteTerm_le hX hY _ _)
      _ = ((n + 1 : ℕ) : ℤ) * (U * U : ℕ) := by push_cast; ring

/-! ## The program -/

/-- **The inner product** of row I of X and column J of Y. -/
theorem bruteInner_spec (std : Std lim) (x : ThinInst) {μ : ℕ → ℤ} {fr i I J : ℕ} {u : ℤ}
    (segX : Seg μ x.x x.X) (segY : Seg μ x.y x.Y) (lX : x.X.length = x.N * x.D)
    (lY : x.Y.length = x.D * x.N) (bX : AbsLe x.X x.U) (bY : AbsLe x.Y x.U) (hI : I < x.N)
    (hJ : J < x.N) (roomX : x.x + x.N * x.D < lim.space) (roomY : x.y + x.D * x.N + x.N < lim.space)
    (hword : ((x.D * (x.U * x.U) : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d bruteInner ⟨frame (bruteLocs x u fr i 0 (x.x + I * x.D) (x.y + J) 0), μ⟩
      (24 * x.D + 4) fun σ' => σ' = ⟨frame (bruteLocs x u fr i x.D (x.x + I * x.D + x.D)
        (x.y + x.D * x.N + J) (brutePartial x.N x.D x.X x.Y I J x.D)), μ⟩ := by
  have hw := std.space_le
  have h100 := std.const_le
  have hID := Nat.mul_add_le_mul hI (le_refl x.D)
  unfold bruteInner
  refine Ends.whileBlock (fun t σ => σ = ⟨frame (bruteLocs x u fr i t (x.x + I * x.D + t)
    (x.y + t * x.N + J) (brutePartial x.N x.D x.X x.Y I J t)), μ⟩) x.D
    (by simp [brutePartial]) ?round ?done
  case round =>
    rintro t _ ht rfl
    have htN := Nat.mul_add_le_mul ht (le_refl x.N)
    have rX : μ (x.x + I * x.D + t) = x.X.getD (I * x.D + t) 0 := by
      rw [Nat.add_assoc]
      exact segX.getD (by omega) 0
    have rY : μ (x.y + t * x.N + J) = x.Y.getD (t * x.N + J) 0 := by
      rw [Nat.add_assoc]
      exact segY.getD (by omega) 0
    have hmono : ∀ n ≤ x.D, ((n : ℤ) * (x.U * x.U : ℕ)) ≤ lim.word := fun n hn =>
      le_trans (by exact_mod_cast Nat.mul_le_mul_right (x.U * x.U) hn) hword
    have hsum := abs_le.mp ((abs_brutePartial_le (N := x.N) (D := x.D) bX bY I J (t + 1)).trans
      (by exact_mod_cast hmono (t + 1) (by omega)))
    have hterm := abs_le.mp ((abs_bruteTerm_le bX bY (I * x.D + t) (t * x.N + J)).trans
      (by simpa using hmono 1 (by omega)))
    have hnext := brutePartial_succ x.N x.D x.X x.Y I J t
    rw [hnext] at hsum
    generalize x.X.getD (I * x.D + t) 0 = a, x.Y.getD (t * x.N + J) 0 = b at *
    generalize hpx : x.x + I * x.D + t = px at *
    generalize hpy : x.y + t * x.N + J = py at *
    have hpx' : (px : ℤ) + 1 = x.x + I * x.D + (t + 1) := by rw [← hpx]; push_cast; ring
    have hpy' : (py : ℤ) + x.N = x.y + (t + 1) * x.N + J := by rw [← hpy]; push_cast; ring
    exact ⟨by simp, by simp [bruteLocs]; omega,
      by light_side [bruteLocs, rX, rY],
      by simp [bruteLocs, update_frame_setLocal, rX, rY, hnext, hpx', hpy']⟩
  case done =>
    rintro _ rfl
    exact ⟨by simp, by simp [bruteLocs], rfl⟩

/-- Before position i: the locals are as in bruteLocs, with anything in the scratch locals, the
entries of the positions before i are in the output, and nothing else has changed. -/
def BruteInv (x : ThinInst) (μ : ℕ → ℤ) (u : ℤ) (fr i : ℕ) (σ : State) : Prop :=
  ∃ (t px py : ℕ) (s : ℤ) (μ' : ℕ → ℤ), σ = ⟨frame (bruteLocs x u fr i t px py s), μ'⟩
    ∧ (∀ j < i, μ' (x.out + j) = thinEntry x.N x.D x.X x.Y (thinI x j) (thinJ x j))
    ∧ SameOutside μ μ' x.out x.w

/-- **One wanted position.** -/
theorem bruteRound_spec (std : Std lim) {x : ThinInst} {μ : ℕ → ℤ} {fr : ℕ} {u : ℤ}
    (hpre : x.Pre μ fr) (hsp : fr + x.N + 1 ≤ lim.space)
    (hword : ((x.D * (x.U * x.U) : ℕ) : ℤ) ≤ lim.word) {i : ℕ} (hi : i < x.w) {σ : State}
    (h : BruteInv x μ u fr i σ) :
    Ends lim P d bruteRound σ (24 * x.D + 33) (BruteInv x μ u fr (i + 1)) := by
  obtain ⟨t, px, py, s, μ', rfl, hdone, hfr⟩ := h
  have hw := std.space_le
  have h100 := std.const_le
  have hbelow := And.intro hpre.belowX (And.intro hpre.belowY (And.intro hpre.belowWI
    (And.intro hpre.belowWJ hpre.belowOut)))
  have hI := thinI_lt hpre hi
  have hJ := thinJ_lt hpre hi
  have segX : Seg μ' x.x x.X :=
    hpre.segX.of_sameOutside hfr (by rw [hpre.lenX]; exact hpre.apartX.symm)
  have segY : Seg μ' x.y x.Y :=
    hpre.segY.of_sameOutside hfr (by rw [hpre.lenY]; exact hpre.apartY.symm)
  have rI : μ' (x.wi + i) = (thinI x i : ℕ) := by
    rw [hfr _ (by rcases hpre.apartWI with h | h <;> omega)]
    exact mem_thinI hpre hi
  have rJ : μ' (x.wj + i) = (thinJ x i : ℕ) := by
    rw [hfr _ (by rcases hpre.apartWJ with h | h <;> omega)]
    exact mem_thinJ hpre hi
  have hID := Nat.mul_add_le_mul hI (le_refl x.D)
  have hND : x.N ≤ x.D * x.N := Nat.le_mul_of_pos_left _ hpre.D_pos
  unfold bruteRound bruteLocs
  -- t := 0; px := x + mem[wi + i] * D; py := y + mem[wj + i]; s := 0
  light_set 0
  light_set (x.x + thinI x i * x.D : ℕ) using rI
  light_set (x.y + thinJ x i : ℕ) using rJ
  light_set 0
  -- the inner product
  refine Ends.next (24 * x.D + 4) ((bruteInner_spec std x (i := i) segX segY hpre.lenX hpre.lenY
    hpre.leX hpre.leY hI hJ (by omega) (by omega) hword).mono le_rfl ?_)
  rintro _ rfl
  unfold bruteLocs
  -- mem[out + i] := s; i := i + 1
  light_store (x.out + i) (brutePartial x.N x.D x.X x.Y (thinI x i) (thinJ x i) x.D)
  light_set (i + 1 : ℕ)
  refine ⟨_, _, _, _, _, rfl, fun j hj => ?_,
    hfr.update ⟨by omega, by omega⟩ _⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
  · rw [Function.update_of_ne (by omega)]
    exact hdone j hlt
  · rw [Function.update_self]
    rfl

/-- **The brute force is right on every instance** for which D U² fits in a word.  It needs N + 1
cells above the free pointer only as room for addresses that are formed and never used. -/
theorem thinBrute_spec (std : Std lim) (x : ThinInst) (μ : ℕ → ℤ) (fr : ℕ) (u : ℤ)
    (hpre : x.Pre μ fr) (hsp : fr + x.N + 1 ≤ lim.space)
    (hword : ((x.D * (x.U * x.U) : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d thinBruteBody
      ⟨frame [(x.N : ℤ), (x.D : ℤ), (x.w : ℤ), u, (x.x : ℤ), (x.y : ℤ), (x.wi : ℤ), (x.wj : ℤ),
        (x.out : ℤ), (fr : ℤ)], μ⟩
      (40 * ((x.w + 1) * (x.D + 1))) fun σ' => thinTask.Post x μ fr (σ'.loc 0) σ'.mem := by
  unfold thinBruteBody
  refine Ends.whileConst (BruteInv x μ u fr) x.w (24 * x.D + 33) ?start ?round ?done ?time
  case start =>
    exact ⟨0, 0, 0, 0, μ, by rw [← frame_append_zeros _ 5]; rfl, fun j hj => absurd hj (by omega),
      SameOutside.refl⟩
  case round =>
    intro i σ hi h
    refine ⟨?_, ?_, bruteRound_spec std hpre hsp hword hi h⟩ <;>
      obtain ⟨t, px, py, s, μ', rfl, -, -⟩ := h
    · simp
    · simpa [bruteLocs] using hi
  case done =>
    rintro _ ⟨t, px, py, s, μ', rfl, hdone, hfr⟩
    refine ⟨by simp, by simp [bruteLocs], fun i hi => ?_, fun a ha => hfr a ha.2⟩
    have hi' : i < x.w := by rwa [length_thinOut hpre] at hi
    change μ' (x.out + i) = _
    rw [hdone i hi', ← getD_thinOut hpre hi', List.getD_eq_getElem _ _ hi]
  case time =>
    have hleft : x.w * (4 + (24 * x.D + 33)) = 24 * (x.w * x.D) + 37 * x.w := by ring
    have hright : (x.w + 1) * (x.D + 1) = x.w * x.D + x.w + x.D + 1 := by ring
    simp
    omega

end Light.Sec2

end
end

section

/-!
# The regime of Theorem 5

"Let D ≥ 4 be a power of four and N ≥ D^18 … a set W of at most N²/√D positions".  The procedure
regime(N, D, w), where w is the number of positions in W, tests whether the sizes of an instance are
in this regime.  It returns the exponent m with D = 4^m if they are, and 0 if they are not.  With
√D = 2^m, the condition on W reads w 2^m ≤ N².

The program has these parts, each with its own lemma.  regimeExp multiplies by four until D is
reached, which gives the only candidate m = ⌈log₄ D⌉ together with 4^m and 2^m = √D.  regimePow
compares D^18 with N by at most eighteen multiplications, none of which exceeds N D (but for the
first product, which is D).  regimeTests combines the four tests, the last two of which are
regimeSizes.  That the candidate is the only one is RegimeAnswer.zero.
-/

@[expose] public section

namespace Light.Sec2

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The number r is the exponent m of the regime if the sizes are in the regime, and 0 if not. -/
def RegimeAnswer (N D w : ℕ) (r : ℤ) : Prop :=
  (∃ m : ℕ, Regime N D w m ∧ r = m) ∨ (r = 0 ∧ ¬ InRegime N D w)

/-- regime(N, D, w) changes no cell.  It returns m if 1 ≤ m, D = 4^m, D^18 ≤ N and w 2^m ≤ N², and
0 if there is no such m. -/
def RegimeSpec (lim : Limits) (P : Program) (c : ℕ) : Prop :=
  ∀ (N D w : ℕ) (μ : ℕ → ℤ), ((4 * D + N * D + w * D + N * N + 100 : ℕ) : ℤ) ≤ lim.word →
    ∀ d, d ≤ lim.depth →
    Meets lim P pRegime d [N, D, w] μ (c * (D + 1)) fun r μ' => μ' = μ ∧ RegimeAnswer N D w r

/-! ## The local variables -/

namespace RegimeLocal

/-- The argument N. -/
abbrev Rows : ℕ := 0
/-- The argument D. -/
abbrev Cols : ℕ := 1
/-- The argument w. -/
abbrev Wanted : ℕ := 2
/-- The power 4^m. -/
abbrev PowFour : ℕ := 3
/-- The power 2^m. -/
abbrev PowTwo : ℕ := 4
/-- The exponent m. -/
abbrev Expo : ℕ := 5
/-- The result. -/
abbrev Result : ℕ := 6
/-- A power of D. -/
abbrev Power : ℕ := 7
/-- The exponent of that power. -/
abbrev Count : ℕ := 8
/-- 1 as long as no power of D has exceeded N, then 0. -/
abbrev Fits : ℕ := 9

end RegimeLocal

open RegimeLocal

/-! ## The text -/

/-- The search for the exponent m, with 4^m and 2^m. -/
def regimeExp : Stmt :=
  .while (v PowFour <' v Cols) (
    .set PowFour (v PowFour *' k 4) ;;
    .set PowTwo (v PowTwo *' k 2) ;;
    .set Expo (v Expo +' k 1))

/-- One round of regimePow: if the next power of D exceeds N, give up; if not, go on to it. -/
def regimePowRound : Stmt :=
  .ite (v Rows <' v Power *' v Cols)
    (.set Fits (k 0) ;; .set Count (k 18))
    (.set Power (v Power *' v Cols) ;; .set Count (v Count +' k 1))

/-- The test D^18 ≤ N: the power of D is at most N unless it is D^0. -/
def regimePow : Stmt :=
  .set Power (k 1) ;;
  .set Count (k 0) ;;
  .set Fits (k 1) ;;
  .while (v Count <' k 18) regimePowRound

/-- The last two tests, after regimePow: D^18 ≤ N and w 2^m ≤ N².  If both hold, the result becomes
m. -/
def regimeSizes : Stmt :=
  .ite (v Fits =' k 1)
    (.ite (v Rows *' v Rows <' v Wanted *' v PowTwo) .skip (.set Result (v Expo)))
    .skip

/-- The four tests: 4^m = D, m ≥ 1, D^18 ≤ N and w 2^m ≤ N².  If all hold, the result becomes m. -/
def regimeTests : Stmt :=
  .ite (v PowFour =' v Cols)
    (.ite (k 0 <' v Expo) (regimePow ;; regimeSizes) .skip)
    .skip

/-- regime(N, D, w). -/
def regimeBody : Stmt :=
  .set PowFour (k 1) ;;
  .set PowTwo (k 1) ;;
  .set Expo (k 0) ;;
  regimeExp ;;
  .set Result (k 0) ;;
  regimeTests ;;
  .set Rows (v Result)

/-- The constant of the running time. -/
def cRegime : ℕ := 400

/-! ## What the procedure returns -/

/-- The only candidate for the exponent is ⌈log₄ D⌉: if it fails one of the tests, the sizes are not
in the regime. -/
theorem RegimeAnswer.zero {N D w : ℕ} (h : ¬ Regime N D w (Nat.clog 4 D)) :
    RegimeAnswer N D w 0 := by
  refine Or.inr ⟨rfl, ?_⟩
  rintro ⟨m, reg⟩
  obtain rfl : m = Nat.clog 4 D := by rw [reg.hD, Nat.clog_pow 4 m (by norm_num)]
  exact h reg

/-! ## The exponent -/

/-- regimeExp ends with 4^m, 2^m and m in the locals 3, 4 and 5, for m = ⌈log₄ D⌉. -/
theorem regimeExp_spec (N D w : ℕ) (hword : ((4 * D + 100 : ℕ) : ℤ) ≤ lim.word) (μ : ℕ → ℤ) :
    Ends lim P d regimeExp ⟨frame [(N : ℤ), D, w, 1, 1, 0], μ⟩ (16 * Nat.clog 4 D + 4) fun σ' =>
      σ' = ⟨frame [(N : ℤ), D, w, ((4 ^ Nat.clog 4 D : ℕ) : ℤ), ((2 ^ Nat.clog 4 D : ℕ) : ℤ),
        (Nat.clog 4 D : ℕ)], μ⟩ := by
  push_cast at hword
  -- while p < D: p := 4 p; r := 2 r; m := m + 1.  Before round i: p = 4^i, r = 2^i, m = i.
  refine Ends.whileBlock
    (fun i σ => σ = ⟨frame [(N : ℤ), D, w, ((4 ^ i : ℕ) : ℤ), ((2 ^ i : ℕ) : ℤ), (i : ℕ)], μ⟩)
    (Nat.clog 4 D) (by simp) ?round ?done
  case round =>
    rintro i _ hi rfl
    have hlt : 4 ^ i < D := (Nat.lt_clog_iff_pow_lt (by norm_num)).1 hi
    have hroot : 2 ^ i ≤ 4 ^ i := Nat.pow_le_pow_left (by omega) i
    have hexp : i < 4 ^ i := Nat.lt_pow_self (by norm_num)
    rw [pow_succ 4 i, pow_succ 2 i]
    generalize 4 ^ i = p at *
    generalize 2 ^ i = r at *
    exact ⟨by light_side, by light_side, by light_side, by simp [update_frame_setLocal]⟩
  case done =>
    rintro _ rfl
    have hle := Nat.le_pow_clog (b := 4) (by norm_num) D
    generalize 4 ^ Nat.clog 4 D = p at *
    exact ⟨by light_side, by light_side, rfl⟩

/-! ## The eighteenth power -/

/-- The states of the loop of regimePow.  The memory and the locals below 7 are as at the start.
Either the loop is still counting: local 8 is an exponent j ≤ 18, local 7 is D^j, which is at most N
unless j = 0, and local 9 is 1.  Or it has stopped because a power exceeded N: local 8 is 18 and
local 9 is 0. -/
def PowInv (N D : ℕ) (loc μ : ℕ → ℤ) (σ : State) : Prop :=
  σ.mem = μ ∧ (∀ x < 7, σ.loc x = loc x) ∧
    ((∃ j : ℕ, j ≤ 18 ∧ σ.loc 8 = j ∧ σ.loc 9 = 1 ∧ σ.loc 7 = ((D ^ j : ℕ) : ℤ) ∧
        (j = 0 ∨ D ^ j ≤ N)) ∨
      (σ.loc 8 = 18 ∧ σ.loc 9 = 0 ∧ N < D ^ 18))

/-- A round of regimePow keeps PowInv and brings local 8 closer to 18. -/
theorem regimePowRound_spec {N D : ℕ} (hD : 1 ≤ D)
    (hword : (4 * D + N * D + 100 : ℤ) ≤ lim.word) {μ loc : ℕ → ℤ} (e0 : loc 0 = N)
    (e1 : loc 1 = D) {σ : State} (hinv : PowInv N D loc μ σ) (htest : (v 8 <' k 18).Holds σ) :
    Ends lim P d regimePowRound σ 14 fun σ' =>
      PowInv N D loc μ σ' ∧ 18 - (σ'.loc 8).toNat < 18 - (σ.loc 8).toNat := by
  unfold regimePowRound Rows Cols Power Count Fits
  obtain ⟨loc', μ'⟩ := σ
  obtain ⟨hmem, hkept, hcase⟩ := hinv
  dsimp only at hmem hkept hcase
  subst hmem
  have hN := (hkept 0 (by omega)).trans e0
  have hDloc := (hkept 1 (by omega)).trans e1
  obtain ⟨j, -, hexp, hok, hpow, hle⟩ | ⟨hexp, -, -⟩ := hcase
  swap
  · simp [hexp] at htest
  have hj : j < 18 := by simpa [hexp] using htest
  have hnext : D ^ j * D ≤ 4 * D + N * D := by
    rcases hle with rfl | hle
    · simp
      omega
    · exact (Nat.mul_le_mul_right D hle).trans (Nat.le_add_left _ _)
  have hsucc : D ^ (j + 1) = D ^ j * D := pow_succ D j
  have hmono : D ^ (j + 1) ≤ D ^ 18 := Nat.pow_le_pow_right hD hj
  generalize D ^ j = q at *
  have hnextZ : (q : ℤ) * D ≤ 4 * D + N * D := by exact_mod_cast hnext
  have hq0 : (0 : ℤ) ≤ (q : ℤ) * D := by positivity
  have hsafe : (v 0 <' v 7 *' v 1).Safe lim ⟨loc', μ'⟩ := by
    simp [hpow, hDloc, abs_le, -abs_mul]
    omega
  by_cases hlt : N < q * D
  · -- ok := 0; j := 18
    have hltZ : (N : ℤ) < q * D := by exact_mod_cast hlt
    refine Ends.block (.ite_pos ⟨by simp; omega, ⟨rfl, fun x hx => ?_,
      Or.inr ⟨by simp, by simp, by omega⟩⟩, by simp [hexp]; omega⟩
      (by simp [hN, hpow, hDloc]; omega) hsafe)
    simp only [Stmt.after, Function.update_apply]
    split_ifs <;> first | omega | exact hkept x hx
  · -- q := q D; j := j + 1
    have hgeZ : (q : ℤ) * D ≤ N := by exact_mod_cast not_lt.1 hlt
    refine Ends.block (.ite_neg ⟨by light_side [hpow, hDloc, hexp],
      ⟨rfl, fun x hx => ?_, Or.inl ⟨j + 1, hj, by simp [hexp], by simp [hok],
        by simp [hpow, hDloc, hsucc], Or.inr (by omega)⟩⟩, by simp [hexp]; omega⟩
      (by simp [hN, hpow, hDloc]; omega) hsafe)
    simp only [Stmt.after, Function.update_apply]
    split_ifs <;> first | omega | exact hkept x hx

/-- regimePow leaves the memory and the locals below 7 as they are.  Afterwards local 9 is 1 if
D^18 ≤ N and 0 if not. -/
theorem regimePow_spec (N D : ℕ) (hD : 1 ≤ D)
    (hword : ((4 * D + N * D + 100 : ℕ) : ℤ) ≤ lim.word) (μ : ℕ → ℤ) (loc : ℕ → ℤ)
    (e0 : loc 0 = N) (e1 : loc 1 = D) :
    Ends lim P d regimePow ⟨loc, μ⟩ 334 fun σ' =>
      σ'.mem = μ ∧ (∀ x < 7, σ'.loc x = loc x) ∧
        ((σ'.loc 9 = 1 ∧ D ^ 18 ≤ N) ∨ (σ'.loc 9 = 0 ∧ N < D ^ 18)) := by
  push_cast at hword
  have hND : (0 : ℤ) ≤ (N : ℤ) * D := by positivity
  unfold regimePow Power Count Fits
  -- q := 1; j := 0; ok := 1
  refine Ends.setThen (Ends.setThen (Ends.setThen ?_))
  -- while j < 18: one round
  refine Ends.whileVariant (PowInv N D loc μ) (fun σ => 18 - (σ.loc 8).toNat) 14
    ?start ?safe (fun σ => regimePowRound_spec hD hword e0 e1) ?done (by simp)
  case start =>
    refine ⟨rfl, fun x hx => ?_, Or.inl ⟨0, by omega, by simp, by simp, by simp, Or.inl rfl⟩⟩
    simp only [Function.update_apply]
    split_ifs <;> omega
  case safe =>
    rintro σ -
    light_side
  case done =>
    rintro ⟨loc', μ'⟩ ⟨hmem, hkept, hcase⟩ htest
    dsimp only at hmem hkept hcase
    obtain ⟨j, hj, hexp, hok, -, hle⟩ | ⟨-, hok, hlt⟩ := hcase
    · obtain rfl : j = 18 := by
        have : ¬ j < 18 := by simpa [hexp] using htest
        omega
      exact ⟨hmem, hkept, Or.inl ⟨hok, by omega⟩⟩
    · exact ⟨hmem, hkept, Or.inr ⟨hok, hlt⟩⟩

/-! ## The four tests -/

/-- regimeSizes, started after the first two tests have succeeded and regimePow has run, puts the
answer into local 6. -/
theorem regimeSizes_spec {N D w : ℕ} (hword : (w * D + N * N + 100 : ℤ) ≤ lim.word)
    (hm : 0 < Nat.clog 4 D) (hD : D = 4 ^ Nat.clog 4 D) {loc μ : ℕ → ℤ} (hN : loc 0 = N)
    (hwanted : loc 2 = w) (hroot : loc 4 = ((2 ^ Nat.clog 4 D : ℕ) : ℤ))
    (hexp : loc 5 = (Nat.clog 4 D : ℕ)) (hres : loc 6 = 0)
    (hpow : (loc 9 = 1 ∧ D ^ 18 ≤ N) ∨ (loc 9 = 0 ∧ N < D ^ 18)) :
    Ends lim P d regimeSizes ⟨loc, μ⟩ 14 fun σ' =>
      σ'.mem = μ ∧ RegimeAnswer N D w (σ'.loc 6) := by
  have hwD : (0 : ℤ) ≤ (w : ℤ) * D := by positivity
  have hNN : (0 : ℤ) ≤ (N : ℤ) * N := by positivity
  have hno : ¬ Regime N D w (Nat.clog 4 D) → RegimeAnswer N D w (loc 6) :=
    fun h => hres.symm ▸ .zero h
  have hwr : w * 2 ^ Nat.clog 4 D ≤ w * D := by
    conv_rhs => rw [hD]
    exact Nat.mul_le_mul_left w (Nat.pow_le_pow_left (by omega) _)
  -- if ok = 1
  refine Ends.iteLast (fun hok => ?_) (fun hok => Ends.skip ⟨rfl, hno fun h => ?_⟩)
    (by simp; omega)
  swap
  · obtain ⟨hone, -⟩ | ⟨-, hlt⟩ := hpow
    · exact hok (by simpa using hone)
    · exact absurd h.hN (by omega)
  have hpow18 : D ^ 18 ≤ N := by
    obtain ⟨-, hle⟩ | ⟨hzero, -⟩ := hpow
    · exact hle
    · simp [hzero] at hok
  -- if N N < w r then skip else result := m
  obtain ⟨r, hr⟩ : ∃ r, 2 ^ Nat.clog 4 D = r := ⟨_, rfl⟩
  rw [hr] at hroot hwr
  have hwrZ : (w : ℤ) * r ≤ w * D := by exact_mod_cast hwr
  have hwr0 : (0 : ℤ) ≤ (w : ℤ) * r := by positivity
  refine Ends.iteLast (fun hmany => Ends.skip ⟨rfl, hno fun h => ?_⟩)
    (fun hmany => Ends.setLast ⟨rfl, Or.inl ⟨_, ⟨hm, hD, hpow18, ?_⟩, by simp [hexp]⟩⟩)
    (by light_side [hN, hwanted, hroot])
  · have hlt : (N : ℤ) * N < w * r := by simpa [hN, hwanted, hroot] using hmany
    have hle := h.hw
    rw [hr, pow_two] at hle
    exact absurd hle (not_le.2 (by exact_mod_cast hlt))
  · have hle : ¬ (N : ℤ) * N < w * r := by simpa [hN, hwanted, hroot] using hmany
    rw [hr, pow_two]
    exact_mod_cast not_lt.1 hle

/-- regimeTests, started with 4^m, 2^m and m for m = ⌈log₄ D⌉ in the locals 3 to 5 and with 0 in
local 6, puts the answer into local 6. -/
theorem regimeTests_spec (N D w : ℕ)
    (hword : ((4 * D + N * D + w * D + N * N + 100 : ℕ) : ℤ) ≤ lim.word) (μ : ℕ → ℤ) :
    Ends lim P d regimeTests
      ⟨frame [(N : ℤ), D, w, ((4 ^ Nat.clog 4 D : ℕ) : ℤ), ((2 ^ Nat.clog 4 D : ℕ) : ℤ),
        (Nat.clog 4 D : ℕ), 0], μ⟩ 356
      fun σ' => σ'.mem = μ ∧ RegimeAnswer N D w (σ'.loc 6) := by
  push_cast at hword
  have hND : (0 : ℤ) ≤ (N : ℤ) * D := by positivity
  have hwD : (0 : ℤ) ≤ (w : ℤ) * D := by positivity
  have hNN : (0 : ℤ) ≤ (N : ℤ) * N := by positivity
  -- if p = D
  refine Ends.iteLast (fun hfour => ?_) fun hfour =>
    Ends.skip ⟨rfl, .zero fun reg =>
      hfour (by simpa using congrArg (Nat.cast (R := ℤ)) reg.hD.symm)⟩
  have hD : D = 4 ^ Nat.clog 4 D := by
    have : ((4 ^ Nat.clog 4 D : ℕ) : ℤ) = D := by simpa using hfour
    exact_mod_cast this.symm
  -- if 0 < m
  refine Ends.iteLast (fun hpos => ?_) fun hpos =>
    Ends.skip ⟨rfl, .zero fun reg => hpos (by simpa using Nat.lt_of_succ_le reg.hm)⟩
  have hm : 0 < Nat.clog 4 D := by simpa using hpos
  -- the test D^18 ≤ N
  light_piece (regimePow_spec N D (hD ▸ Nat.pow_pos (by norm_num)) (by push_cast; omega) μ _
    (by simp) (by simp)) with ⟨loc', μ'⟩ ⟨hmem, hkept, hpow⟩
  dsimp only at hmem hkept hpow
  subst hmem
  -- the last two tests
  exact (regimeSizes_spec (by omega) hm hD (by simpa using hkept 0 (by omega))
    (by simpa using hkept 2 (by omega)) (by simpa using hkept 4 (by omega))
    (by simpa using hkept 5 (by omega)) (by simpa using hkept 6 (by omega)) hpow).mono
      (by simp) fun _ h => h

/-! ## The whole procedure -/

/-- **regime** meets its specification. -/
theorem regime_entry (hP : P[pRegime]? = some regimeBody) : RegimeSpec lim P cRegime := by
  unfold cRegime
  intro N D w μ hword d _
  refine .of_body hP ?_
  have hexp : Nat.clog 4 D ≤ D := Nat.clog_le_of_le_pow (Nat.lt_pow_self (by norm_num)).le
  have hword' := hword
  push_cast at hword'
  have hND : (0 : ℤ) ≤ (N : ℤ) * D := by positivity
  have hwD : (0 : ℤ) ≤ (w : ℤ) * D := by positivity
  have hNN : (0 : ℤ) ≤ (N : ℤ) * N := by positivity
  -- p := 1; r := 1; m := 0
  light_set 1
  light_set 1
  light_set 0
  -- the search for the exponent
  refine Ends.next _ ((regimeExp_spec N D w (by push_cast; omega) μ).mono le_rfl ?_)
    (by simp; omega)
  rintro _ rfl
  -- result := 0
  light_set 0
  -- the four tests
  refine Ends.next _ ((regimeTests_spec N D w hword μ).mono le_rfl ?_) (by simp; omega)
  rintro ⟨loc', μ'⟩ ⟨hmem, hanswer⟩
  -- return result
  exact Ends.setLast ⟨hmem, by simpa using hanswer⟩ (by simp) (by simp; omega)

end Light.Sec2

end
end

section

/-!
# Theorem 5: the solver, stage by stage

The text of the solver after the search for m ("The algorithm", Section 2.4.4), cut into six parts:
the shared stage; tiles, codes and digits of the wanted positions (the code of a position is its
output string, read as a number); the sort; the codes in sorted order; the pruned recursions; the
report. There is one lemma for each part together with everything that follows it (fromShared_ends
to reportCall_ends), so that each lemma ends with the lemma of the next part. The lemmas are stated
for arbitrary parameters p, matrices X, Y and positions (I i, J i) (WantedJob). The result is
fromShared_ends: from the state after the search for m the solver ends within timeFromShared steps,
with the entries of XY at the w wanted positions in the cells from out on, and nothing else below
the free pointer changed (Reported).

Every stage writes above everything that the stages before it have written, except the report, which
writes the output. So each lemma hands on what the earlier stages have left, in a memory that agrees
with the earlier one below the area just written.
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Sec2

open ThreeSumApsp.Spec

/-! ## The local variables and the cells of the directory -/

namespace Solver

/-- Local 10 of the solver: m. -/
abbrev Expo : ℕ := 10
/-- Local 11 of the solver: a power of four. -/
abbrev Pow4 : ℕ := 11
/-- Local 12 of the solver: L = 19 m. -/
abbrev Levels : ℕ := 12
/-- Local 13 of the solver: takes the results of the calls. -/
abbrev Void : ℕ := 13
/-- Local 14 of the solver: the address of TID. -/
abbrev AdrTid : ℕ := 14
/-- Local 16 of the solver: the number of bands. -/
abbrev Bands : ℕ := 16
/-- Local 22 of the solver: the address of PERM. -/
abbrev AdrPerm : ℕ := 22
/-- Local 23 of the solver: the number of tiles. -/
abbrev Tiles : ℕ := 23
/-- Local 26 of the solver: the address of SC. -/
abbrev AdrSc : ℕ := 26

/-- Cell 4 of the directory: L - m. -/
abbrev DirOuter : ℕ := 4
/-- Cell 7 of the directory: K₀. -/
abbrev DirRoot : ℕ := 7
/-- Cell 9 of the directory: the number of bands. -/
abbrev DirBands : ℕ := 9
/-- Cell 10 of the directory: 10^L. -/
abbrev DirLeaves : ℕ := 10
/-- Cell 17 of the directory: the address of the powers of ten. -/
abbrev DirP10 : ℕ := 17
/-- Cell 21 of the directory: the address of the table of subsets. -/
abbrev DirMask : ℕ := 21
/-- Cell 22 of the directory: the address of the bands of the rows. -/
abbrev DirBand : ℕ := 22
/-- Cell 24 of the directory: the address of the base-3 digits. -/
abbrev DirDig3 : ℕ := 24
/-- Cell 26 of the directory: the address of the encodings of the row bands. -/
abbrev DirEncA : ℕ := 26
/-- Cell 27 of the directory: the address of the encodings of the column bands. -/
abbrev DirEncB : ℕ := 27
/-- Cell 30 of the directory: the end of the shared block. -/
abbrev DirEnd : ℕ := 30

end Solver

open ThinArg Solver

/-! ## The text -/

/-- The report. -/
def reportCall : Stmt :=
  .call pReport [v Wanted, v AdrPerm, v AdrSc +' v Wanted, v AdrOut] Void

/-- The pruned recursions, and what follows. -/
def fromTiles : Stmt :=
  .call pRunTiles [v Bands, v Levels, M (v Free +' k DirLeaves), M (v Free +' k DirEncA),
    M (v Free +' k DirEncB), v AdrPerm +' v Wanted +' v Wanted +' v Tiles +' k 11, v AdrSc,
    v AdrSc +' v Wanted, v AdrSc +' v Wanted +' v Wanted, M (v Free +' k DirP10)] Void ;;
  reportCall

/-- The codes in sorted order, and what follows. -/
def fromGather : Stmt :=
  .set AdrSc (v AdrPerm +' v Wanted +' v Wanted +' v Tiles +' k 11 +' v Tiles +' k 1) ;;
  .call pGather [v Wanted, v AdrPerm, v AdrTid +' v Wanted, v AdrSc] Void ;;
  fromTiles

/-- The sort, and what follows. -/
def fromSort : Stmt :=
  .set AdrPerm (v AdrTid +' v Wanted +' v Wanted +' v Wanted *' v Levels) ;;
  .set Tiles (v Bands *' v Bands) ;;
  .call pSortWanted [v Wanted, v Levels, v Tiles, v AdrTid, v AdrTid +' v Wanted +' v Wanted,
    v AdrPerm] Void ;;
  fromGather

/-- Tiles, codes and digits of the wanted positions, and what follows. -/
def fromWanted : Stmt :=
  .set AdrTid (M (v Free +' k DirEnd)) ;;
  .set Bands (M (v Free +' k DirBands)) ;;
  .call pWanted [v Wanted, v Levels, M (v Free +' k DirOuter), v Rows, M (v Free +' k DirRoot),
    v Bands, v AdrWI, v AdrWJ, M (v Free +' k DirBand), M (v Free +' k DirDig3),
    M (v Free +' k DirMask), v AdrTid] Void ;;
  fromSort

/-- The shared stage, and what follows. -/
def fromShared : Stmt :=
  .set Levels (k 19 *' v Expo) ;;
  .call pShared [v Levels, v Expo, v Rows, v Cols, v AdrX, v AdrY, v Free] Void ;;
  fromWanted

/-- The local variables after the search for m.  Local 1 is D, which only the shared stage reads;
locals 3 (the bound on the entries) and 11 (a power of four) are never read.  The last seven
arguments are the values of Levels, Void, AdrTid, Bands, AdrPerm, Tiles and AdrSc. -/
def solverLocals (p : Par) (w : ℕ) (u e1 e11 : ℤ) (ax ay wi wj out fr : ℕ)
    (levels₀ void₀ tid₀ bands₀ perm₀ tiles₀ sc₀ : ℤ) : List ℤ :=
  [(p.N : ℤ), e1, (w : ℤ), u, (ax : ℤ), (ay : ℤ), (wi : ℤ), (wj : ℤ), (out : ℤ), (fr : ℤ),
    (p.m : ℤ),
    e11, levels₀, void₀, tid₀, 0, bands₀, 0, 0, 0, 0, 0, perm₀, tiles₀, 0, 0, sc₀]

/-- The entries of the procedures that the solver calls, all with one constant. -/
structure MainCallees (lim : Limits) (P : Program) (c : ℕ) : Prop where
  shared : SharedSpec lim P c
  wanted : WantedSpec lim P c
  sort : SortWantedSpec lim P c
  gather : GatherSpec lim P c
  tiles : RunTilesSpec lim P c
  report : ReportSpec lim P c

/-- What the stages ask of the limits; A bounds the encoded numbers. -/
structure StageLimits (lim : Limits) (p : Par) (hmL : p.m ≤ p.L)
    (X : Matrix (Fin p.N) (Fin (D p.m)) ℤ)
    (Y : Matrix (Fin (D p.m)) (Fin p.N) ℤ) (w fr d : ℕ) (A : ℤ) : Prop where
  depth : d + p.L + 5 ≤ lim.depth
  space : p.end5 fr w ≤ lim.space
  ten : ((10 ^ (p.L + 1) : ℕ) : ℤ) ≤ lim.word
  bands : (((p.nB + 1) * (p.nB + 1) : ℕ) : ℤ) ≤ lim.word
  encA : ∀ β, ∀ e ∈ arrT (encodingL (bandArrayL (stdLayout hmL) X β)), |e| ≤ A
  encB : ∀ β, ∀ e ∈ arrT (encodingR (bandArrayR (stdLayout hmL) Y β)), |e| ≤ A
  room : 10 ^ p.L * (A * A) ≤ lim.word

/-- What the proofs use of the limits. -/
theorem StageLimits.arith {lim : Limits} {p : Par} {hmL : p.m ≤ p.L}
    {X : Matrix (Fin p.N) (Fin (D p.m)) ℤ} {Y : Matrix (Fin (D p.m)) (Fin p.N) ℤ} {w fr d : ℕ}
    {A : ℤ} (lims : StageLimits lim p hmL X Y w fr d A) (std : Std lim) :
    (lim.space : ℤ) ≤ lim.word ∧ 100 ≤ lim.word ∧ p.end5 fr w ≤ lim.space
      ∧ d + p.L + 5 ≤ lim.depth :=
  ⟨std.space_le, std.const_le, lims.space, lims.depth⟩

/-- The task of the stages: the w wanted positions (I i, J i) are positions of the product, no two
are equal, V i is the entry of XY at the i-th of them, and the output lies below the free pointer.
-/
structure WantedJob (p : Par) (X : Matrix (Fin p.N) (Fin (D p.m)) ℤ)
    (Y : Matrix (Fin (D p.m)) (Fin p.N) ℤ) (w out fr : ℕ) (I J : ℕ → ℕ) (V : ℕ → ℤ) : Prop where
  hI : ∀ i < w, I i < p.N
  hJ : ∀ i < w, J i < p.N
  inj : ∀ i < w, ∀ j < w, I i = I j → J i = J j → i = j
  hV : ∀ i (hi : i < w), V i = (X * Y) ⟨I i, hI i hi⟩ ⟨J i, hJ i hi⟩
  hout : out + w ≤ fr

/-- What the solver has to reach: the values V are in the cells from out on, and nothing else below
the free pointer has changed since the memory μ of the call. -/
def Reported (μ : ℕ → ℤ) (fr out w : ℕ) (V : ℕ → ℤ) (σ' : State) : Prop :=
  (∀ j < w, σ'.mem (out + j) = V j) ∧ KeptBut μ σ'.mem fr out w

/-! ## The times: each stage with everything that follows it -/

/-- The report. -/
def timeReport (c w : ℕ) : ℕ := 8 + c * (w + 1)
/-- The pruned recursions, whose work is at most work, and what follows. -/
def timeFromTiles (c w work : ℕ) : ℕ := 38 + c * work + timeReport c w
/-- The codes in sorted order, and what follows. -/
def timeFromGather (c w work : ℕ) : ℕ := 22 + c * (w + 1) + timeFromTiles c w work
/-- The sort, and what follows. -/
def timeFromSort (c : ℕ) (p : Par) (w work : ℕ) : ℕ :=
  26 + c * ((p.L + 1) * (w + 10) + p.nB * p.nB + 1) + timeFromGather c w work
/-- Tiles, codes and digits of the wanted positions, and what follows. -/
def timeFromWanted (c : ℕ) (p : Par) (w work : ℕ) : ℕ :=
  39 + c * ((w + 1) * (p.L + 1)) + timeFromSort c p w work
/-- The shared stage, and what follows. -/
def timeFromShared (c : ℕ) (p : Par) (w work : ℕ) : ℕ :=
  13 + c * sharedShape p + timeFromWanted c p w work

variable {lim : Limits} {P : Program} {c d : ℕ} {p : Par} {hmL : p.m ≤ p.L}
  {X : Matrix (Fin p.N) (Fin (D p.m)) ℤ} {Y : Matrix (Fin (D p.m)) (Fin p.N) ℤ} {w : ℕ}
  {u e1 e11 : ℤ} {ax ay wi wj out fr : ℕ} {A : ℤ} {I J : ℕ → ℕ} {V : ℕ → ℤ} {μ : ℕ → ℤ}

/-! ## The report -/

/-- **The report**: the values stand in sorted order in the cells from SV on, and π is the sorting
permutation. -/
theorem reportCall_ends (std : Std lim) (C : MainCallees lim P c) (hd : d + 1 ≤ lim.depth)
    {levels₀ void₀ tid₀ bands₀ tiles₀ : ℤ} {μ5 : ℕ → ℤ} {π : List ℕ} (hsp : p.end5 fr w ≤ lim.space)
    (hπ : SegN μ5 (p.aPERM fr w) π) (hperm : π.Perm (List.range w))
    (hval : ∀ i < w, μ5 (p.aSV fr w + i) = V (π.getD i 0)) (kept : ∀ a < fr, μ5 a = μ a)
    (hout : out + w ≤ fr) :
    Ends lim P d reportCall
      ⟨frame (solverLocals p w u e1 e11 ax ay wi wj out fr levels₀ void₀ tid₀ bands₀ (p.aPERM fr w)
        tiles₀ (p.aSC fr w)), μ5⟩ (timeReport c w) (Reported μ fr out w V) := by
  have hw := std.space_le
  have hplaces := p.places fr
  have hplaces5 := p.places5 fr w
  have hlen : π.length = w := by rw [hperm.length_eq, List.length_range]
  have hmem : ∀ i, i ∈ π ↔ i < w := fun i => by rw [hperm.mem_iff, List.mem_range]
  unfold reportCall solverLocals timeReport
  -- report(w, PERM, SV, out)
  light_call (C.report w (p.aPERM fr w) (p.aSV fr w) out π (readSeg μ5 (p.aSV fr w) w) μ5 hπ
    seg_readSeg hlen (by simp) (hperm.symm.nodup List.nodup_range) (fun i hi => (hmem i).mp hi)
    (by omega) (by omega) (by omega) (by omega)) with r μ6 ⟨hwritten, hfr⟩
  refine ⟨fun j hj => ?_, fun a ⟨ha, ho⟩ => (hfr a ho).trans (kept a ha)⟩
  -- position j is the i-th in sorted order for some i
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((hmem j).mpr hj)
  have hcell := hwritten i (by omega)
  rw [List.getD_eq_getElem _ _ hi] at hcell
  change μ6 (out + π[i]) = _
  rw [hcell, ← List.getD_eq_getElem π 0 hi, ← hval i (by omega)]
  simp [readSeg, show i < w by omega]

/-! ## The pruned recursions -/

/-- What the pruned recursions ask for is there after the sort: the encodings and the powers of ten
from the shared stage, the first position of each tile, and the codes in sorted order. -/
theorem tilesPre (lims : StageLimits lim p hmL X Y w fr d A) {μ4 : ℕ → ℤ} {π : List ℕ}
    (h : SortedPre p w I J π) (shared : SharedReady p hmL ax ay fr X Y μ4)
    (hstart : ∀ t ≤ p.nB * p.nB, μ4 (p.aSTART fr w + t) = startNo p w I J t)
    (hsc : ∀ i (hi : i < π.length), μ4 (p.aSC fr w + i) = codeNo p I J π[i]) :
    TilesPre lim μ4
      { nB := p.nB, L := p.L, enca := p.aENCA fr, encb := p.aENCB fr, start := p.aSTART fr w
        sc := p.aSC fr w, sv := p.aSV fr w, sp := p.aSTK fr w, p10 := p.aP10 fr, w := w
        EA := fun β => arrT (encodingL (bandArrayL (stdLayout hmL) X β))
        EB := fun β => arrT (encodingR (bandArrayR (stdLayout hmL) Y β))
        s := startNo p w I J, codes := tileCodes p w I J π, A := A, B := A } := by
  have hsp := lims.space
  have hplaces := p.places fr
  have hplaces5 := p.places5 fr w
  simp only [Par.T] at hplaces
  exact
    { hp10 := shared.p10
      hea := shared.encA
      heb := shared.encB
      lea := fun β _ => length_arrT _
      leb := fun β _ => length_arrT _
      hstart := hstart
      mono := fun t _ => startNo_mono p w I J t
      s_le := h.startNo_last.le
      hcodes := fun t _ k hk => by
        obtain ⟨hlt, hcode, -⟩ := h.getElem_tileCodes t (show k < _ by simpa using hk)
        rw [Nat.add_assoc, hsc _ hlt, List.getElem_map, hcode]
      lcodes := fun t _ => h.length_tileCodes t
      sorted := fun t _ => h.tileCodes_sorted t
      small := fun t _ => h.tileCodes_lt t
      boundA := fun β _ => lims.encA β
      boundB := fun β _ => lims.encB β
      room := lims.room
      ten := lims.ten }

/-- After the pruned recursions the cells of SV hold the wanted entries in sorted order: the i-th
position in sorted order is the k-th of some tile, and there the pruned recursion returns the entry
of XY. -/
theorem sorted_values (job : WantedJob p X Y w out fr I J V) {μ5 : ℕ → ℤ} {π : List ℕ} {sv : ℕ}
    (h : SortedPre p w I J π)
    (hvals : ∀ β < p.nB, ∀ β' < p.nB, Seg μ5 (sv + startNo p w I J (β * p.nB + β'))
      (prunedList (arrT (encodingL (bandArrayL (stdLayout hmL) X β)))
        (arrT (encodingR (bandArrayR (stdLayout hmL) Y β'))) p.L 0
        (tileCodes p w I J π (β * p.nB + β')))) :
    ∀ i < w, μ5 (sv + i) = V (π.getD i 0) := by
  intro i hi
  have hlen := h.length_eq
  obtain ⟨β, hβ, β', hβ', k, hk, rfl⟩ := h.exists_place hi
  have hlt : startNo p w I J (β * p.nB + β') + k < π.length := by omega
  have hiw : π[startNo p w I J (β * p.nB + β') + k] < w := h.mem_iff.mp (List.getElem_mem hlt)
  have hkl : k < (prunedList (arrT (encodingL (bandArrayL (stdLayout hmL) X β)))
      (arrT (encodingR (bandArrayR (stdLayout hmL) Y β'))) p.L 0
      (tileCodes p w I J π (β * p.nB + β'))).length := by
    rw [h.length_prunedList _ _ hβ']
    exact hk
  have hval := h.tile_value X Y hβ' hk (List.getElem?_eq_getElem hlt) hiw
  rw [List.getD_eq_getElem _ _ hkl] at hval
  rw [List.getD_eq_getElem _ _ hlt, job.hV _ hiw, ← hval, ← hvals β hβ β' hβ' k hkl, Nat.add_assoc]

/-- **The pruned recursions**, and what follows. -/
theorem fromTiles_ends (std : Std lim) (C : MainCallees lim P c)
    (lims : StageLimits lim p hmL X Y w fr d A)
    (job : WantedJob p X Y w out fr I J V) {void₀ tid₀ : ℤ} {μ4 : ℕ → ℤ} {π : List ℕ}
    (h : SortedPre p w I J π) (shared : SharedReady p hmL ax ay fr X Y μ4)
    (kept : ∀ a < fr, μ4 a = μ a) (hπ : SegN μ4 (p.aPERM fr w) π)
    (hstart : ∀ t ≤ p.nB * p.nB, μ4 (p.aSTART fr w + t) = startNo p w I J t)
    (hsc : ∀ i (hi : i < π.length), μ4 (p.aSC fr w + i) = codeNo p I J π[i]) :
    Ends lim P d fromTiles
      ⟨frame (solverLocals p w u e1 e11 ax ay wi wj out fr p.L void₀ tid₀ p.nB (p.aPERM fr w)
        ((p.nB * p.nB : ℕ) : ℤ) (p.aSC fr w)), μ4⟩
      (timeFromTiles c w (tilesShape p.nB p.L (tileCodes p w I J π))) (Reported μ fr out w V) := by
  have hlim := lims.arith std
  have hplaces := p.places fr
  have hplaces5 := p.places5 fr w
  have hlen := h.length_eq
  unfold fromTiles solverLocals timeFromTiles
  -- runTiles(nB, L, 10^L, ENCA, ENCB, START, SC, SV, STK, P10)
  light_call (C.tiles _ μ4 (tilesPre lims h shared hstart hsc) _ (by light_arith))
    using shared.dirs, Par.T with r μ5 ⟨hvals, hfr⟩
  dsimp only at hvals hfr
  have low : ∀ a, a < p.aSV fr w → μ5 a = μ4 a := fun a ha => hfr a (by omega)
  exact (reportCall_ends std C (by omega) lims.space
    (hπ.congr fun i hi => low _ (by simp at hi; omega))
    h.perm (sorted_values job h hvals) (fun a ha => (low a (by omega)).trans (kept a ha))
    job.hout).mono (by light_time) fun _ hq => hq

/-! ## The codes in sorted order -/

/-- **The codes in sorted order**, and what follows. -/
theorem fromGather_ends (std : Std lim) (C : MainCallees lim P c)
    (lims : StageLimits lim p hmL X Y w fr d A)
    (job : WantedJob p X Y w out fr I J V) {void₀ sc₀ : ℤ} {μ3 : ℕ → ℤ} {π : List ℕ}
    (h : SortedPre p w I J π) (shared : SharedReady p hmL ax ay fr X Y μ3)
    (kept : ∀ a < fr, μ3 a = μ a) (hπ : SegN μ3 (p.aPERM fr w) π)
    (hstart : ∀ t ≤ p.nB * p.nB, μ3 (p.aSTART fr w + t) = startNo p w I J t)
    (hcode : ∀ i < w, μ3 (p.aCODE fr w + i) = codeNo p I J i) :
    Ends lim P d fromGather
      ⟨frame (solverLocals p w u e1 e11 ax ay wi wj out fr p.L void₀ (p.aTID fr w) p.nB
        (p.aPERM fr w) ((p.nB * p.nB : ℕ) : ℤ) sc₀), μ3⟩
      (timeFromGather c w (tilesShape p.nB p.L (tileCodes p w I J π))) (Reported μ fr out w V) := by
  have hlim := lims.arith std
  have hplaces := p.places fr
  have hplaces5 := p.places5 fr w
  have hlen := h.length_eq
  unfold fromGather solverLocals timeFromGather
  -- SC := PERM + w + w + nT + 11 + nT + 1
  light_set (p.aSC fr w : ℕ)
  -- gather(w, PERM, CODE, SC)
  light_call (C.gather w (p.aPERM fr w) (p.aCODE fr w) (p.aSC fr w) μ3 π (by omega) hlen
    hπ (fun i hi => h.mem_iff.mp hi) (by omega) (by omega)) with r μ4 ⟨hg, hfr⟩
  have low : ∀ a, a < p.aSC fr w → μ4 a = μ3 a := fun a ha => hfr a (Or.inl ha)
  light_piece (fromTiles_ends std C lims job h (shared.of_agree fun a ha _ => low a (by omega))
    (fun a ha => (low a (by omega)).trans (kept a ha))
    (hπ.congr fun i hi => low _ (by simp at hi; omega))
    (fun t ht => (low _ (by omega)).trans (hstart t ht))
    fun i hi => (hg i hi).trans (hcode _ (h.mem_iff.mp (List.getElem_mem hi))))

/-! ## The sort -/

/-- **The sort**, and what follows. -/
theorem fromSort_ends (std : Std lim) (C : MainCallees lim P c)
    (lims : StageLimits lim p hmL X Y w fr d A)
    (job : WantedJob p X Y w out fr I J V) {void₀ perm₀ tiles₀ sc₀ : ℤ} {μ2 : ℕ → ℤ} {work : ℕ}
    (hwork : ∀ π, SortedPre p w I J π → tilesShape p.nB p.L (tileCodes p w I J π) ≤ work)
    (shared : SharedReady p hmL ax ay fr X Y μ2) (kept : ∀ a < fr, μ2 a = μ a)
    (hrows : ∀ i < w, μ2 (p.aTID fr w + i) = tileNo p I J i
      ∧ μ2 (p.aTID fr w + w + i) = codeNo p I J i
      ∧ SegN μ2 (p.aTID fr w + 2 * w + i * p.L) (digitList 10 p.L (codeNo p I J i))) :
    Ends lim P d fromSort
      ⟨frame (solverLocals p w u e1 e11 ax ay wi wj out fr p.L void₀ (p.aTID fr w) p.nB perm₀ tiles₀
        sc₀), μ2⟩
      (timeFromSort c p w work) (Reported μ fr out w V) := by
  have hlim := lims.arith std
  have hplaces := p.places fr
  have hplaces5 := p.places5 fr w
  unfold fromSort solverLocals timeFromSort
  -- PERM := TID + w + w + w L, and the number nT = nB² of tiles
  light_set (p.aPERM fr w : ℕ)
  light_set (p.nB * p.nB : ℕ)
  -- sortWanted(w, L, nT, TID, DGT, PERM)
  light_call (C.sort
    { w := w, L := p.L, nT := p.nB * p.nB, tid := p.aTID fr w, dgt := p.aTID fr w + 2 * w
      perm := p.aPERM fr w } μ2 (tileNo p I J) (codeNo p I J)
    { space := by simp only [SortWanted.Args.room]; omega
      tidBefore := by light_arith
      dgtBefore := by light_arith
      tiles := fun i hi => (hrows i hi).1
      tileLt := fun i hi => tileNo_lt_nT hmL (job.hI i hi) (job.hJ i hi)
      codes := fun i hi => (hrows i hi).2.2
      codeLt := fun i _ => codeNo_lt_pow hmL i })
    with r μ3 ⟨⟨π, hperm, hπ, hsorted⟩, hst, hfr⟩
  dsimp only at hperm hπ hsorted hst
  have low : ∀ a, a < p.aPERM fr w → μ3 a = μ2 a := fun a ha => hfr a (Or.inl ha)
  have h : SortedPre p w I J π := ⟨hmL, job.hI, job.hJ, job.inj, hperm, hsorted⟩
  have hc := Nat.mul_le_mul_left c (hwork π h)
  refine (fromGather_ends std C lims job h (shared.of_agree fun a ha _ => low a (by omega))
    (fun a ha => (low a (by omega)).trans (kept a ha)) hπ (fun t ht => ?_)
    fun i hi => ?_).mono (by unfold timeFromGather timeFromTiles; light_time) fun _ hq => hq
  · rw [show p.aSTART fr w + t = p.aPERM fr w + 2 * w + (p.nB * p.nB + 11) + t by omega, hst t ht]
    rfl
  · exact (low _ (by omega)).trans (hrows i hi).2.1

/-! ## Tiles, codes and digits of the wanted positions -/

/-- **Tiles, codes and digits of the wanted positions**, and what follows. -/
theorem fromWanted_ends (std : Std lim) (C : MainCallees lim P c)
    (lims : StageLimits lim p hmL X Y w fr d A)
    (job : WantedJob p X Y w out fr I J V) {void₀ tid₀ bands₀ perm₀ tiles₀ sc₀ : ℤ} {μ1 : ℕ → ℤ}
    {work : ℕ}
    (hwork : ∀ π, SortedPre p w I J π → tilesShape p.nB p.L (tileCodes p w I J π) ≤ work)
    (shared : SharedReady p hmL ax ay fr X Y μ1) (kept : ∀ a < fr, μ1 a = μ a)
    (hWI : ∀ i < w, μ1 (wi + i) = I i) (hWJ : ∀ i < w, μ1 (wj + i) = J i) (hwi : wi + w ≤ fr)
    (hwj : wj + w ≤ fr) :
    Ends lim P d fromWanted
      ⟨frame (solverLocals p w u e1 e11 ax ay wi wj out fr p.L void₀ tid₀ bands₀ perm₀ tiles₀ sc₀),
        μ1⟩
      (timeFromWanted c p w work) (Reported μ fr out w V) := by
  have hlim := lims.arith std
  have hplaces := p.places fr
  have hplaces5 := p.places5 fr w
  have tab : WantedTables p μ1 (p.aBAND fr) (p.aDIG3 fr) (p.aMASK fr) (p.sharedEnd fr) :=
    { hband := shared.band
      hblock := shared.block
      hdig3 := shared.dig3
      hmask := shared.mask
      band_le := by omega
      dig3_le := by omega
      mask_le := by omega }
  unfold fromWanted solverLocals timeFromWanted
  -- TID and the number of bands, from the directory
  light_set (p.aTID fr w : ℕ) using shared.dirs
  light_set (p.nB : ℕ) using shared.dirs
  -- wanted(w, L, L - m, N, K₀, nB, WI, WJ, BAND, DIG3, MASK, TID)
  refine Ends.callToThen (C.wanted p w wi wj (p.aBAND fr) (p.aDIG3 fr) (p.aMASK fr) (p.sharedEnd fr)
    μ1 I J
    { hmL := hmL
      tab := tab
      hI := fun i hi => ⟨hWI i hi, job.hI i hi⟩
      hJ := fun i hi => ⟨hWJ i hi, job.hJ i hi⟩
      hpow := lims.ten
      hnB := lims.bands } _ (by omega)) ?_
    (by light_side [shared.dirs])
  rintro r μ2 ⟨hrows, hfr2⟩
  have low : ∀ a, a < p.sharedEnd fr → μ2 a = μ1 a := fun a ha => hfr2 a (Or.inl ha)
  light_piece (fromSort_ends std C lims job hwork (shared.of_agree fun a ha _ => low a ha)
    (fun a ha => (low a (by omega)).trans (kept a ha)) hrows)

/-! ## The shared stage -/

/-- **The shared stage**, and what follows: the whole solver after the search for m. -/
theorem fromShared_ends (std : Std lim) (C : MainCallees lim P c) (hL : p.L = 19 * p.m)
    (lims : StageLimits lim p hmL X Y w fr d A) (job : WantedJob p X Y w out fr I J V)
    {levels₀ void₀ tid₀ bands₀ perm₀ tiles₀ sc₀ U : ℤ} {work : ℕ}
    (hwork : ∀ π, SortedPre p w I J π → tilesShape p.nB p.L (tileCodes p w I J π) ≤ work)
    (pre : SharedPre lim p ax ay fr X Y U μ) (hWI : ∀ i < w, μ (wi + i) = I i)
    (hWJ : ∀ i < w, μ (wj + i) = J i) (hwi : wi + w ≤ fr) (hwj : wj + w ≤ fr) :
    Ends lim P d fromShared
      ⟨frame (solverLocals p w u p.D e11 ax ay wi wj out fr levels₀ void₀ tid₀ bands₀ perm₀ tiles₀
        sc₀), μ⟩
      (timeFromShared c p w work) (Reported μ fr out w V) := by
  have hlim := lims.arith std
  have hplaces := p.places fr
  have hplaces5 := p.places5 fr w
  unfold fromShared solverLocals timeFromShared
  -- L := 19 m
  light_set (p.L : ℕ)
  -- shared(L, m, N, D, x, y, fr)
  light_call (C.shared p hmL ax ay fr μ X Y U pre) with r μ1 ⟨shared, hfr⟩
  have low : ∀ a, a < fr → μ1 a = μ a := fun a ha => hfr a (Or.inl ha)
  exact (fromWanted_ends std C lims job hwork shared low
    (fun i hi => (low _ (by omega)).trans (hWI i hi))
    (fun i hi => (low _ (by omega)).trans (hWJ i hi)) hwi hwj).mono (by light_time) fun _ hq => hq

end Light.Sec2

end
end

section

/-!
# Theorem 5: the solver

thm5(N, D, w, U, x, y, wi, wj, out, fr) is the algorithm of Section 2.4.4: find m with D = 4^m; the
shared stage (tables, encodings of all row bands and column bands); the tile, the output string and
its digits for every wanted position; the sort by tile and string; the strings in sorted order; the
pruned recursion on every tile that has a wanted position; the report.  The work area begins at the
free pointer fr.

The result is thm5_spec: on an instance of the thin matrix product in the regime of Theorem 5, the
wanted entries of XY end up in the cells from out on, nothing else below fr changes, and the run
takes at most 2 c + 100 times thm5Shape steps, where c is the constant with which the called
procedures meet their entries.  findM_spec treats the search for m; everything after it is
fromShared_ends, which is stated for arbitrary parameters.  tilesShape_le gives the shape of the
time of the pruned recursions, whatever the sorting permutation, and thm5_time compares the sum of
the times with the shape.
-/

@[expose] public section

namespace Light.Sec2

open ThreeSumApsp

open ThinArg Solver

/-- The search for m with D = 4^m. -/
def findM : Stmt :=
  .while (v Pow4 <' v Cols) (
    .set Pow4 (v Pow4 *' k 4) ;;
    .set Expo (v Expo +' k 1))

/-- thm5(N, D, w, U, x, y, wi, wj, out, fr): the search for m, then the six stages.  Locals 0 to 9
are the arguments.  Everything that is not in a local is read from the directory, which the shared
stage leaves in the 32 cells from fr on. -/
def thm5Body : Stmt :=
  .set Pow4 (k 1) ;;
  findM ;;
  fromShared

/-- What the solver asks of the limits, when it is called at depth d with the free pointer fr: what
the stages ask, for the parameters and the matrices of the instance, and room for 7^{L+1} U. A
bounds the encoded numbers. -/
structure SolverLimits (lim : Limits) (x : ThinInst) (m fr d : ℕ) (A : ℤ) : Prop
  extends StageLimits lim (thm5Par m x.N) (show m ≤ 19 * m by omega) (ThinX x m) (ThinY x m) x.w fr
    d A where
  seven : 7 ^ (19 * m + 1) * (x.U : ℤ) ≤ lim.word

/-- The work of the pruned recursions on all the tiles, for the wanted positions of an instance. -/
def thinWork (x : ThinInst) (m : ℕ) : ℕ :=
  work5 (Spec.stdLayout (show m ≤ 19 * m by omega)) (ThinW x)

/-- The local variables after i rounds of the search for m. -/
def searchLocals (x : ThinInst) (fr : ℕ) (u : ℤ) (i : ℕ) : List ℤ :=
  [(x.N : ℤ), (x.D : ℤ), (x.w : ℤ), u, (x.x : ℤ), (x.y : ℤ), (x.wi : ℤ), (x.wj : ℤ), (x.out : ℤ),
    (fr : ℤ), (i : ℤ), ((4 ^ i : ℕ) : ℤ)]

variable {lim : Limits} {P : Program} {c d : ℕ}

/-- **The search for m**: after i rounds local 10 holds i and local 11 holds 4^i. -/
theorem findM_spec (std : Std lim) (x : ThinInst) (μ : ℕ → ℤ) (fr m : ℕ) (u : ℤ)
    (hD : x.D = 4 ^ m) (hsp : x.D ≤ lim.space) :
    Ends lim P d findM ⟨frame (searchLocals x fr u 0), μ⟩ (12 * m + 4) fun σ' =>
      σ' = ⟨frame (searchLocals x fr u m), μ⟩ := by
  have hw := std.space_le
  have h100 := std.const_le
  unfold findM
  refine Ends.whileBlock (fun i σ => σ = ⟨frame (searchLocals x fr u i), μ⟩) m rfl ?round ?done
  case round =>
    rintro i _ hi rfl
    have hpow : (4 : ℤ) ^ i * 4 ≤ x.D := by
      rw [hD, ← pow_succ]
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) hi
    have hil : (i : ℤ) < 4 ^ i := by exact_mod_cast Nat.lt_pow_self (n := i) (by norm_num : 1 < 4)
    refine ⟨by simp, by simp [searchLocals]; omega, by light_side [searchLocals], ?_⟩
    simp [searchLocals, update_frame_setLocal, pow_succ]
  case done =>
    rintro _ rfl
    exact ⟨by simp, by simp [searchLocals, hD], rfl⟩

/-- The sum of the times of the statements is within the bound. -/
theorem thm5_time (c w : ℕ) (p : Par) (W : ℕ) :
    2 + (12 * p.m + 4 + timeFromShared c p w (p.nB * p.nB + p.nB + 1 + W))
      ≤ (2 * c + 100) * thm5Shape p w W := by
  unfold timeFromShared timeFromWanted timeFromSort timeFromGather timeFromTiles timeReport
    thm5Shape Par.nT
  have hnB : p.nB ≤ p.nB * p.nB + 1 := by
    rcases Nat.eq_zero_or_pos p.nB with h | h
    · omega
    · exact (Nat.le_mul_of_pos_left p.nB h).trans (Nat.le_succ _)
  have hc := Nat.mul_le_mul_left c hnB
  generalize sharedShape p = S, (w + 1) * (p.L + 1) = a, (p.L + 1) * (w + 10) = b,
    p.nB * p.nB = t at *
  have hsort : c * (b + t + 1) = c * b + c * t + c := by ring
  have htiles : c * (t + p.nB + 1 + W) = c * t + c * p.nB + c + c * W := by ring
  have hlist : c * (w + 1) = c * w + c := by ring
  have hc' : c * (t + 1) = c * t + c := by ring
  have hright : (2 * c + 100) * (S + a + (b + t + 1) + (W + t + 1) + (w + 1) + (p.m + 1))
      = 2 * (c * S) + 2 * (c * a) + 2 * (c * b) + 4 * (c * t) + 2 * (c * W) + 2 * (c * w)
        + 2 * (c * p.m) + 8 * c + 100 * (S + a + b + 2 * t + W + w + p.m + 4) := by ring
  omega

/-- The shape of the time of the pruned recursions is nB² + nB + 1 plus thinWork, whatever the
sorting permutation. -/
theorem tilesShape_le {x : ThinInst} {m fr : ℕ} {μ : ℕ → ℤ} (hpre : x.Pre μ fr) (π : List ℕ)
    (h : SortedPre (thm5Par m x.N) x.w (thinI x) (thinJ x) π) :
    tilesShape (thm5Par m x.N).nB (thm5Par m x.N).L
      (tileCodes (thm5Par m x.N) x.w (thinI x) (thinJ x) π)
      ≤ (thm5Par m x.N).nB * (thm5Par m x.N).nB + (thm5Par m x.N).nB + 1 + thinWork x m := by
  refine Nat.add_le_add_left (le_of_eq ?_) _
  refine Finset.sum_congr rfl fun β hβ => Finset.sum_congr rfl fun β' hβ' => ?_
  rw [h.tileCodes_eq_codesOf (Finset.mem_range.mp hβ'),
    thinW_eq_wantedSet hpre]
  rfl

/-- What the shared stage assumes holds for an instance in the regime of Theorem 5. -/
theorem SolverLimits.sharedPre {x : ThinInst} {m fr d : ℕ} {A : ℤ} {μ : ℕ → ℤ}
    (hl : SolverLimits lim x m fr d A) (hpre : x.Pre μ fr) (reg : Regime5 x m) :
    SharedPre lim (thm5Par m x.N) x.x x.y fr (ThinX x m) (ThinY x m) x.U μ := by
  have hpD : (thm5Par m x.N).D = x.D := by rw [reg.hD]; rfl
  exact
    { space := by
        have hsp := hl.space
        have hplaces5 := (thm5Par m x.N).places5 fr x.w
        omega
      matX := matAt_thinX reg.hD hpre
      matY := matAt_thinY reg.hD hpre
      belowX := by rw [hpD]; exact hpre.belowX
      belowY := by rw [hpD]; exact hpre.belowY
      absX := abs_thinX_le hpre
      absY := abs_thinY_le hpre
      seven := hl.seven
      ten := hl.ten }

/-- What the solver of Theorem 5 does in the program P: in the regime of the theorem it leaves the
wanted entries of the product in the cells from out on, changes nothing else below the free pointer,
and takes at most K · thm5Shape steps.  It does not read its fourth argument u (the bound on the
entries). -/
def Solver5 (P : Program) (K : ℕ) : Prop :=
  ∀ (lim : Limits), Std lim → ∀ (d m : ℕ) (x : ThinInst) (μ : ℕ → ℤ) (fr : ℕ) (A u : ℤ),
    x.Pre μ fr → Regime5 x m → SolverLimits lim x m fr d A →
    Ends lim P d thm5Body
      ⟨frame [(x.N : ℤ), (x.D : ℤ), (x.w : ℤ), u, (x.x : ℤ), (x.y : ℤ), (x.wi : ℤ), (x.wj : ℤ),
        (x.out : ℤ), (fr : ℤ)], μ⟩
      (K * thm5Shape (thm5Par m x.N) x.w (thinWork x m)) fun σ' =>
        thinTask.Post x μ fr (σ'.loc 0) σ'.mem

/-- **Theorem 5, the solver**, with the constant 2 c + 100, where c is the constant with which the
called procedures meet their entries. -/
theorem thm5_spec (C : ∀ lim, Std lim → MainCallees lim P c) : Solver5 P (2 * c + 100) := by
  intro lim std d m x μ fr A u hpre reg hl
  have C := C lim std
  have h100 := std.const_le
  have hmL : (thm5Par m x.N).m ≤ (thm5Par m x.N).L := show m ≤ 19 * m by omega
  have hpD : (thm5Par m x.N).D = x.D := by rw [reg.hD]; rfl
  have hpm : (thm5Par m x.N).m = m := rfl
  have hDsp : x.D ≤ lim.space := by
    have hbelow := hpre.belowX
    have hDle : x.D ≤ x.N * x.D := Nat.le_mul_of_pos_left _ hpre.N_pos
    have hsp := hl.space
    have hplaces := (thm5Par m x.N).places fr
    have hplaces5 := (thm5Par m x.N).places5 fr x.w
    omega
  have lims : StageLimits lim (thm5Par m x.N) hmL (ThinX x m) (ThinY x m) x.w fr d A :=
    hl.toStageLimits
  have job : WantedJob (thm5Par m x.N) (ThinX x m) (ThinY x m) x.w x.out fr (thinI x) (thinJ x)
      fun i => thinEntry x.N x.D x.X x.Y (thinI x i) (thinJ x i) :=
    ⟨fun i hi => thinI_lt hpre hi, fun i hi => thinJ_lt hpre hi, thin_inj hpre,
      fun i hi => thinEntry_eq_mul reg.hD ⟨thinI x i, thinI_lt hpre hi⟩
        ⟨thinJ x i, thinJ_lt hpre hi⟩,
      hpre.belowOut⟩
  unfold thm5Body
  refine Ends.mono ?_ (thm5_time c x.w (thm5Par m x.N) (thinWork x m)) fun _ h => h
  -- pow := 1, and the search for m
  light_set 1
  refine Ends.next (12 * m + 4) ((findM_spec std x μ fr m u reg.hD hDsp).mono le_rfl ?_)
  rintro _ rfl
  -- the six stages; the further locals are 0
  have hlocs : frame (searchLocals x fr u m) =
      frame (solverLocals (thm5Par m x.N) x.w u ((thm5Par m x.N).D : ℕ) ((4 ^ m : ℕ) : ℤ) x.x x.y
        x.wi x.wj x.out fr 0 0 0 0 0 0 0) := by
    rw [hpD]
    exact (frame_append_zeros _ 15).symm
  rw [hlocs]
  light_piece (fromShared_ends std C rfl lims job (tilesShape_le hpre) (hl.sharedPre hpre reg)
    (fun i hi => mem_thinI hpre hi) (fun i hi => mem_thinJ hpre hi) hpre.belowWI hpre.belowWJ)
    with σ' ⟨hout, hkept⟩
  refine ⟨fun j hj => ?_, hkept⟩
  have hjw : j < x.w := by rwa [length_thinOut hpre] at hj
  rw [hout j hjw]
  beta_reduce
  rw [← getD_thinOut hpre hjw, List.getD_eq_getElem _ _ hj]

end Light.Sec2

end
end

section

/-!
# The thin matrix product, on all instances

The task thinTask: given an N × D matrix X and a D × N matrix Y with entries of absolute value at
most U, and w positions (rows at wi, columns at wj), write the entries of XY at these positions to
the cells from out on. Theorem 5 is about instances with D ≥ 4 a power of four, N ≥ D^18
and at most N²/√D wanted positions. A solver that other procedures call has to be right on every
instance. thin(N, D, w, U, x, y, wi, wj, out, fr) tests the regime, calls the solver of Theorem 5 in
the regime and the brute force outside it.

The file proves that thin solves the task thinTask (thin_solves), within a need that is polynomial
in the parameters (thinNeed_poly) and covers what the solver of Theorem 5 asks of the limits
(thin_limits5, "Word size" in Section 2.4.4), and within the time of Theorem 5 in the regime
(thin_shape_le, thinTimeBound_le). Together these are the running-time claim "Theorem 5" for the
light model (thin_claim).
-/

@[expose] public section

namespace Light.Sec2

open ThreeSumApsp

/-- Local 10 of thin: the result of the test of the regime. -/
abbrev Thin.Expo : ℕ := 10

open ThinArg Thin in
/-- thin(N, D, w, U, x, y, wi, wj, out, fr). -/
def thinBody : Stmt :=
  .call pRegime [v Rows, v Cols, v Wanted] Expo ;;
  .ite (k 0 <' v Expo)
    (.call pThm5
      [v Rows, v Cols, v Wanted, v Bound, v AdrX, v AdrY, v AdrWI, v AdrWJ, v AdrOut, v Free] 0)
    (.call pThinBrute
      [v Rows, v Cols, v Wanted, v Bound, v AdrX, v AdrY, v AdrWI, v AdrWJ, v AdrOut, v Free] 0)

/-- The largest number that thin forms. -/
def thinWord (N D w U : ℕ) : ℕ :=
  N ^ 6 * U ^ 2 + N ^ 3 * U + N ^ 4 + (4 * D + N * D + w * D + N * N + 100) + D * (U * U)

/-- What thin needs, for the parameters N, D, w, U: the largest number formed, the cells from the
free pointer on, the levels of calls. -/
def thinNeed : List ℕ → Need
  | [N, D, w, U] => ⟨thinWord N D w U, N ^ 4 + N + 1, 19 * D + 8⟩
  | _ => ⟨0, 0, 0⟩

/-- The bound of Theorem 5, without its constant. -/
noncomputable def bound5 (N D : ℕ) : ℝ := (N : ℝ) ^ 2 * Real.log D ^ 2 / (D : ℝ) ^ (1 / 18 : ℝ)

open Classical in
/-- The time of thin on sizes N, D, w, if the solver of Theorem 5 takes at most K · thm5Shape
steps. -/
noncomputable def thinSteps (K N D w : ℕ) : ℕ :=
  cRegime * (D + 1) + 30
    + (if InRegime N D w then ⌈(K : ℝ) * 6000 * bound5 N D⌉₊ else 40 * ((w + 1) * (D + 1)))

/-- The time of thin, for the parameters N, D, w, U. -/
noncomputable def thinTime (K : ℕ) : List ℕ → ℕ
  | [N, D, w, _] => thinSteps K N D w
  | _ => 0

open Classical in
/-- The time as a function of N, D and of upper bounds on w and U; it is monotone in the bound on
w. -/
noncomputable def thinTimeBound (K : ℕ) (N D w : ℕ) (_u : ℝ) : ℝ :=
  ((cRegime * (D + 1) + 30 : ℕ) : ℝ)
    + (if InRegime N D 0 then (K : ℝ) * 6000 * bound5 N D + 1 else 0)
    + (if InRegime N D w then 0 else ((40 * ((w + 1) * (D + 1)) : ℕ) : ℝ))

/-! ## The need -/

/-- Each factor of a product of four positive numbers is at most the product. -/
private theorem le_prod_four {a b c e : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (he : 0 < e) :
    a ≤ a * (b * (c * e)) ∧ b ≤ a * (b * (c * e)) ∧ c ≤ a * (b * (c * e))
      ∧ e ≤ a * (b * (c * e)) := by
  have hce : c * e ≤ b * (c * e) := Nat.le_mul_of_pos_left _ hb
  have hbce : b * (c * e) ≤ a * (b * (c * e)) := Nat.le_mul_of_pos_left _ ha
  exact ⟨Nat.le_mul_of_pos_right a (Nat.mul_pos hb (Nat.mul_pos hc he)),
    (Nat.le_mul_of_pos_right b (Nat.mul_pos hc he)).trans hbce,
    ((Nat.le_mul_of_pos_right c he).trans hce).trans hbce,
    ((Nat.le_mul_of_pos_left e hc).trans hce).trans hbce⟩

/-- The need is polynomial in the parameters: each of them is at most
Q = (N + 1) (D + 1) (w + 1) (U + 1), and the three numbers are polynomials of degree at most 8. -/
theorem thinNeed_poly : PolyNeedN thinNeed := by
  refine ⟨7, 8, fun ps => ?_⟩
  rcases ps with _ | ⟨N, _ | ⟨D, _ | ⟨w, _ | ⟨U, _ | ⟨z, t⟩⟩⟩⟩⟩
  case cons.cons.cons.cons.nil =>
    have hbound : polyBound 7 8 [N, D, w, U]
        = 128 * ((N + 1) * ((D + 1) * ((w + 1) * (U + 1)))) ^ 8 := by
      simp only [polyBound, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Nat.mul_one]
      norm_num
    rw [hbound]
    obtain ⟨kN, kD, kw, kU⟩ := le_prod_four (Nat.succ_pos N) (Nat.succ_pos D) (Nat.succ_pos w)
      (Nat.succ_pos U)
    generalize (N + 1) * ((D + 1) * ((w + 1) * (U + 1))) = Q at *
    have hN : N ≤ Q := by omega
    have hD : D ≤ Q := by omega
    have hw : w ≤ Q := by omega
    have hU : U ≤ Q := by omega
    have up : ∀ i, i ≤ 8 → Q ^ i ≤ Q ^ 8 := fun i hi => Nat.pow_le_pow_right (by omega) hi
    have hword : thinWord N D w U ≤ thinWord Q Q Q Q := by
      unfold thinWord
      gcongr
    have hQ : thinWord Q Q Q Q = Q ^ 8 + 2 * Q ^ 4 + Q ^ 3 + 3 * Q ^ 2 + 4 * Q + 100 := by
      unfold thinWord
      ring
    have hcells : N ^ 4 ≤ Q ^ 4 := Nat.pow_le_pow_left hN 4
    have h0 : 1 ≤ Q ^ 8 := Nat.one_le_pow _ _ (by omega)
    have h1 := up 1 (by norm_num)
    have h2 := up 2 (by norm_num)
    have h3 := up 3 (by norm_num)
    have h4 := up 4 (by norm_num)
    rw [pow_one] at h1
    refine ⟨?_, ?_, ?_⟩
    · change thinWord N D w U ≤ _
      omega
    · change N ^ 4 + N + 1 ≤ _
      omega
    · change 19 * D + 8 ≤ _
      omega
  all_goals exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

/-! ## The regime -/

/-- The regime is closed under taking fewer wanted positions. -/
theorem InRegime.mono {N D w w' : ℕ} (h : InRegime N D w') (hw : w ≤ w') : InRegime N D w := by
  obtain ⟨m, h⟩ := h
  exact ⟨m, { h with hw := (Nat.mul_le_mul_right _ hw).trans h.hw }⟩

/-- The bound of Theorem 5 is not negative. -/
theorem bound5_nonneg (N D : ℕ) : 0 ≤ bound5 N D := by
  unfold bound5
  positivity

/-- In the regime, D is at most the bound of Theorem 5: D ≤ N ≤ N² / D^{1/18}, and log D ≥ 1. -/
theorem le_bound5 {N m : ℕ} (hm : 1 ≤ m) (hN : (4 ^ m) ^ 18 ≤ N) :
    ((4 ^ m : ℕ) : ℝ) ≤ bound5 N (4 ^ m) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog : 1 ≤ Real.log (D m) := by linarith [levels_le_log m hm]
  have hDN : (D m : ℝ) ≤ N := by exact_mod_cast D_le_of_D_pow_le (m := m) hN
  calc ((4 ^ m : ℕ) : ℝ) ≤ 1 * ((N : ℝ) ^ 2 / (D m : ℝ) ^ (1 / 18 : ℝ)) := by
        rw [one_mul]
        exact hDN.trans (le_rate hN)
    _ ≤ Real.log (D m) ^ 2 * ((N : ℝ) ^ 2 / (D m : ℝ) ^ (1 / 18 : ℝ)) :=
        mul_le_mul_of_nonneg_right (one_le_pow₀ hlog) (by positivity)
    _ = bound5 N (4 ^ m) := by
        unfold bound5 D
        ring

/-! ## The time -/

open Classical in
/-- The time for w and U is at most the time for upper bounds on them. -/
theorem thinTime_le (K : ℕ) (N D w w' U : ℕ) (u : ℝ) (hw : w ≤ w') :
    (thinTime K [N, D, w, U] : ℝ) ≤ thinTimeBound K N D w' u := by
  have hB : 0 ≤ (K : ℝ) * 6000 * bound5 N D := by
    have := bound5_nonneg N D
    positivity
  change ((thinSteps K N D w : ℕ) : ℝ) ≤ _
  unfold thinSteps thinTimeBound
  by_cases h : InRegime N D w
  · have h0 : InRegime N D 0 := h.mono (Nat.zero_le _)
    rw [if_pos h, if_pos h0]
    have hc := (Nat.ceil_lt_add_one hB).le
    have h3 : (0 : ℝ) ≤ if InRegime N D w' then 0 else ((40 * ((w' + 1) * (D + 1)) : ℕ) : ℝ) := by
      split_ifs
      · exact le_rfl
      · positivity
    push_cast at hc h3 ⊢
    linarith
  · have h' : ¬ InRegime N D w' := fun hh => h (hh.mono hw)
    rw [if_neg h, if_neg h']
    have h2 : (0 : ℝ) ≤ if InRegime N D 0 then (K : ℝ) * 6000 * bound5 N D + 1 else 0 := by
      split_ifs
      · linarith
      · exact le_rfl
    have h3 : ((40 * ((w + 1) * (D + 1)) : ℕ) : ℝ) ≤ ((40 * ((w' + 1) * (D + 1)) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_left 40 (Nat.mul_le_mul_right _ (by omega))
    push_cast at h2 h3 ⊢
    linarith

/-- In the regime the time is within the bound of Theorem 5. -/
theorem thinTimeBound_le (K : ℕ) :
    ∃ C : ℝ, ∀ (N D w : ℕ) (u : ℝ), (∃ k : ℕ, D = 4 ^ k) → 4 ≤ D → D ^ 18 ≤ N →
      (w : ℝ) ≤ (N : ℝ) ^ 2 / Real.sqrt D → thinTimeBound K N D w u ≤ C * bound5 N D := by
  refine ⟨(K : ℝ) * 6000 + (2 * cRegime + 31 : ℕ), ?_⟩
  rintro N D w u ⟨m, rfl⟩ h4 hN hw
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · norm_num at h4
    · exact hm
  have hreg : InRegime N (4 ^ m) w := ⟨m, hm, rfl, hN, (le_sq_div_sqrt_D_iff m N w).1 hw⟩
  have h0 : InRegime N (4 ^ m) 0 := hreg.mono (Nat.zero_le _)
  have hD := le_bound5 hm hN
  have hD1 : (1 : ℝ) ≤ ((4 ^ m : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
  unfold thinTimeBound
  rw [if_pos h0, if_pos hreg]
  generalize bound5 N (4 ^ m) = B at *
  have hc : (0 : ℝ) ≤ (cRegime : ℝ) := Nat.cast_nonneg _
  push_cast at hD hD1 ⊢
  generalize (4 : ℝ) ^ m = Dr at *
  nlinarith [mul_le_mul_of_nonneg_left hD hc, mul_le_mul_of_nonneg_left (hD1.trans hD) hc]

/-! ## The solver of Theorem 5 may be called -/

/-- The set ThinW x of the wanted positions has x.w elements. -/
theorem card_thinW_of_pre {x : ThinInst} {μ : ℕ → ℤ} {fr : ℕ} (hpre : x.Pre μ fr) :
    (ThinW x).card = x.w := by
  have hinj : Function.Injective (fun q : Fin x.N × Fin x.N => ((q.1 : ℕ), (q.2 : ℕ))) :=
    fun a b h => by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  have himg : (ThinW x).image (fun q : Fin x.N × Fin x.N => ((q.1 : ℕ), (q.2 : ℕ))) =
    (x.WI.zip x.WJ).toFinset := by
    ext ⟨i, j⟩
    simp only [Finset.mem_image, ThinW, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_toFinset]
    constructor
    · rintro ⟨q, hq, h⟩
      rw [← h]
      exact hq
    · intro h
      have hi := hpre.ltWI i (List.of_mem_zip h).1
      have hj := hpre.ltWJ j (List.of_mem_zip h).2
      exact ⟨(⟨i, hi⟩, ⟨j, hj⟩), h, rfl⟩
  rw [← Finset.card_image_of_injective _ hinj, himg, List.toFinset_card_of_nodup hpre.nodup,
    List.length_zip, hpre.lenWI,
    hpre.lenWJ, min_self]

/-- **The limits that thin asks for are those that the solver of Theorem 5 asks for**, in the
regime; the encoded numbers are at most N² U. -/
theorem thin_limits5 {lim : Limits} {x : ThinInst} {m fr d : ℕ} {μ : ℕ → ℤ} (hpre : x.Pre μ fr)
    (reg : Regime5 x m)
    (hok : (thinNeed [x.N, x.D, x.w, x.U]).Ok lim fr d) : SolverLimits lim x m fr (d + 1)
      ((x.N ^ 2 * x.U : ℕ) : ℤ) := by
  have hm := reg.hm
  have hN := reg.pow_le
  have hW : ((thinWord x.N x.D x.w x.U : ℕ) : ℤ) ≤ lim.word := hok.word
  have hC : fr + (x.N ^ 4 + x.N + 1) ≤ lim.space := hok.cells
  have hDp : d + (19 * x.D + 8) ≤ lim.depth := hok.depth
  have le : ∀ n : ℕ, n ≤ thinWord x.N x.D x.w x.U → (n : ℤ) ≤ lim.word := fun n hn =>
    le_trans (by exact_mod_cast hn) hW
  have hmD : m < x.D := by
    rw [reg.hD]
    exact Nat.lt_pow_self (by norm_num)
  have h7 := seven_pow_levels_le_sq hN
  have hU0 : (0 : ℤ) ≤ (x.U : ℤ) := Nat.cast_nonneg _
  have henc : (7 : ℤ) ^ (19 * m) * (x.U : ℤ) ≤ ((x.N ^ 2 * x.U : ℕ) : ℤ) := by
    exact_mod_cast Nat.mul_le_mul_right x.U h7
  have hspace := cells_le_pow_four hm hN reg.hw
  have hseven := Nat.mul_le_mul_right x.U (pow_succ_le_cube hm hN (show 7 ≤ 10 by norm_num))
  have hten := ten_pow_succ_le_cube hm hN
  have hcube : x.N ^ 3 ≤ x.N ^ 4 := pow_le_pow_of_D_pow_le hN (by norm_num)
  have hbands : (numBands (19 * m) m x.N + 1) * (numBands (19 * m) m x.N + 1) ≤ x.N ^ 4 :=
    numBands_succ_sq_le hm hN
  have hroom : 10 ^ (19 * m) * (x.N ^ 2 * x.U * (x.N ^ 2 * x.U)) ≤ x.N ^ 6 * x.U ^ 2 :=
    (Nat.mul_le_mul_right _ (ten_pow_levels_le_sq hN)).trans_eq (by ring)
  exact
    { depth := show d + 1 + 19 * m + 5 ≤ lim.depth by omega
      space := by rw [end5_eq]; omega
      seven := by exact_mod_cast le _ (show 7 ^ (19 * m + 1) * x.U ≤ _ by unfold thinWord; omega)
      ten := le (10 ^ (19 * m + 1)) (by unfold thinWord; omega)
      bands := le _ (hbands.trans (by unfold thinWord; omega))
      encA := fun β e he => by
        obtain ⟨k, -, rfl⟩ := List.mem_map.1 he
        exact (abs_encodingL_le (abs_bandArrayL_le _ hU0 (abs_thinX_le hpre) β) _).trans henc
      encB := fun β e he => by
        obtain ⟨k, -, rfl⟩ := List.mem_map.1 he
        exact (abs_encodingR_le (abs_bandArrayR_le _ hU0 (abs_thinY_le hpre) β) _).trans henc
      room := show (10 : ℤ) ^ (19 * m) * _ ≤ lim.word by
        exact_mod_cast le _ (hroom.trans (by unfold thinWord; omega)) }

/-- In the regime the time of the solver of Theorem 5 is within the bound of the theorem. -/
theorem thin_shape_le {x : ThinInst} {m fr : ℕ} {μ : ℕ → ℤ} (K : ℕ) (hpre : x.Pre μ fr)
    (reg : Regime5 x m) :
    K * thm5Shape (thm5Par m x.N) x.w (thinWork x m) ≤ ⌈(K : ℝ) * 6000 * bound5 x.N x.D⌉₊ := by
  have hcard := card_thinW_of_pre hpre
  have hs := thm5Shape_le_of_wanted (Spec.stdLayout (show m ≤ 19 * m by omega)) (ThinW x) reg.hm
    reg.pow_le (by rw [hcard]; exact reg.hw)
  rw [hcard] at hs
  have hs' : (thm5Shape (thm5Par m x.N) x.w (thinWork x m) : ℝ) ≤ 6000 * bound5 x.N x.D := by
    have e : bound5 x.N x.D = (x.N : ℝ) ^ 2 * Real.log (D m) ^ 2 / (D m : ℝ) ^ (1 / 18 : ℝ) := by
      unfold bound5
      rw [reg.hD]
      rfl
    rw [e]
    exact hs
  have hK : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _
  have h : ((K * thm5Shape (thm5Par m x.N) x.w (thinWork x m) : ℕ) : ℝ)
      ≤ (K : ℝ) * 6000 * bound5 x.N x.D := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hs' hK]
  exact_mod_cast h.trans (Nat.le_ceil _)

open Classical in
/-- **thin solves the task on all instances**, in the program P5 ++ [regime, thinBrute, thin], where
P5 is a program of 26 procedures whose number pThm5 is the solver of Theorem 5, which does its task
within K · thm5Shape steps also after more procedures are appended. -/
theorem thin_solves {P5 : Program} {K : ℕ} (hlen : P5.length = 26)
    (hthm5At : P5[pThm5]? = some thm5Body) (hsolver : ∀ R : Program, Solver5 (P5 ++ R) K) :
    SolvesN thinTask (P5 ++ [regimeBody, thinBruteBody, thinBody]) pThin (thinTime K) thinNeed := by
  have at26 : ∀ (i : ℕ) (body : Stmt), [regimeBody, thinBruteBody, thinBody][i]? = some body →
      (P5 ++ [regimeBody, thinBruteBody, thinBody])[26 + i]? = some body := fun i body h => by
    rw [List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left]
    exact h
  refine ⟨thinBody, at26 2 _ rfl, fun R lim d (x : ThinInst) μ fr (hpre : x.Pre μ fr) hok => ?_⟩
  have hok' : (thinNeed [x.N, x.D, x.w, x.U]).Ok lim fr d := hok
  have hcells : fr + (x.N ^ 4 + x.N + 1) ≤ lim.space := hok'.cells
  have hdepth : d + (19 * x.D + 8) ≤ lim.depth := hok'.depth
  have le : ∀ n : ℕ, n ≤ thinWord x.N x.D x.w x.U → (n : ℤ) ≤ lim.word := fun n hn =>
    le_trans (by exact_mod_cast hn) hok'.word
  have std : Std lim := ⟨hok'.space, by exact_mod_cast le 100 (by unfold thinWord; omega)⟩
  have h100 := std.const_le
  have hregime : (P5 ++ [regimeBody, thinBruteBody, thinBody] ++ R)[pRegime]? = some regimeBody :=
    getElem?_append_of_eq_some (at26 0 _ rfl) R
  have hbrute : (P5 ++ [regimeBody, thinBruteBody, thinBody] ++ R)[pThinBrute]?
      = some thinBruteBody := getElem?_append_of_eq_some (at26 1 _ rfl) R
  have hthm5 : (P5 ++ [regimeBody, thinBruteBody, thinBody] ++ R)[pThm5]? = some thm5Body :=
    getElem?_append_of_eq_some (getElem?_append_of_eq_some hthm5At _) R
  have hsol : Solver5 (P5 ++ [regimeBody, thinBruteBody, thinBody] ++ R) K := by
    rw [List.append_assoc]
    exact hsolver _
  change Ends lim _ d thinBody ⟨frame [(x.N : ℤ), (x.D : ℤ), (x.w : ℤ), (x.U : ℤ), (x.x : ℤ),
    (x.y : ℤ), (x.wi : ℤ), (x.wj : ℤ), (x.out : ℤ), (fr : ℤ)], μ⟩ (thinSteps K x.N x.D x.w)
    fun σ' => thinTask.Post x μ fr (σ'.loc 0) σ'.mem
  generalize P5 ++ [regimeBody, thinBruteBody, thinBody] ++ R = P at *
  unfold thinBody thinSteps
  -- r := regime(N, D, w)
  light_call (regime_entry hregime x.N x.D x.w μ (le _ (by unfold thinWord; omega)))
    with r μ' ⟨rfl, hr⟩
  rcases hr with ⟨m, reg, rfl⟩ | ⟨rfl, hno⟩
  · -- in the regime: thm5(N, D, w, U, x, y, wi, wj, out, fr)
    have hm := reg.hm
    have htime := thin_shape_le K hpre reg
    rw [if_pos (show InRegime x.N x.D x.w from ⟨m, reg⟩)]
    refine Ends.iteLast (fun _ => ?_) (fun h => absurd (by simp; omega) h)
    exact Ends.callTo (Meets.of_body hthm5
      (hsol lim std (d + 1) m x μ' fr _ x.U hpre reg (thin_limits5 hpre reg hok')))
      fun r μ'' h => by simpa using h
  · -- outside the regime: thinBrute(N, D, w, U, x, y, wi, wj, out, fr)
    rw [if_neg hno]
    refine Ends.iteLast (fun h => absurd h (by simp)) (fun _ => ?_)
    exact Ends.callTo (Meets.of_body hbrute
      (thinBrute_spec std x μ' fr x.U hpre (by omega) (le _ (by unfold thinWord; omega))))
      fun r μ'' h => by simpa using h

/-- **The running-time claim "Theorem 5" for programs of the light language**, from a program as in
thin_solves. -/
theorem thin_claim {P5 : Program} {K : ℕ} (hlen : P5.length = 26)
    (hthm5At : P5[pThm5]? = some thm5Body) (hsolver : ∀ R : Program, Solver5 (P5 ++ R) K) :
    Claim.Theorem_5 lightModel := by
  intro _
  obtain ⟨C, hC⟩ := thinTimeBound_le K
  exact ⟨C, thinTimeBound K,
    ⟨_, pThin, thinTime K, thinNeed, thinNeed_poly, thin_solves hlen hthm5At hsolver,
      fun N D w w' U u _ _ _ hw _ => thinTime_le K N D w w' U u hw⟩,
    fun N D w u hpow h4 hN hw _ => hC N D w u hpow h4 hN hw⟩

end Light.Sec2

end
end

section

/-!
# Band and block of every row, by counting (Section 2.3.4)

Section 2.3.4 cuts the N rows of X into bands of K₀ blocks of N₀ rows.  counters(N, K0, N0, dst)
writes, for every row I < N, its band I / (K0 N0) to the cell dst + I and its block I / N0 % K0 to
the cell dst + N + I.  There is no division: three counters (band, block, offset) are stepped from
each row to the next, as `Spec.stepCtr` says, and `Spec.ctrAt_succ` says that they are the
quotients and remainders.

A round writes two cells (`Counted.step`) and steps the counters (`countersRound_spec`);
`counters_spec` runs through the rows, and `counters_entry` is the specification that the callers of
the procedure assume.
-/

@[expose] public section

namespace Light.Sec2

open ThreeSumApsp

variable {lim : Limits} {P : Program} {d : ℕ}

namespace Counters

/-- The local variables of counters: Total = N, Blocks = K0, Width = N0, Dest = dst (the arguments);
Row is the current row, and Band, Block, Offset are its band, its block and its offset. -/
abbrev Total : ℕ := 0
@[inherit_doc Total] abbrev Blocks : ℕ := 1
@[inherit_doc Total] abbrev Width : ℕ := 2
@[inherit_doc Total] abbrev Dest : ℕ := 3
@[inherit_doc Total] abbrev Row : ℕ := 4
@[inherit_doc Total] abbrev Band : ℕ := 5
@[inherit_doc Total] abbrev Block : ℕ := 6
@[inherit_doc Total] abbrev Offset : ℕ := 7

end Counters

open Counters in
/-- One round: the band and the block of the current row are written, and the counters move on to
the next row. -/
def countersRound : Stmt :=
  .store (v Dest +' v Row) (v Band) ;;
  .store (v Dest +' v Total +' v Row) (v Block) ;;
  .set Row (v Row +' k 1) ;;
  .set Offset (v Offset +' k 1) ;;
  .ite (v Offset <' v Width) .skip (
    .set Offset (k 0) ;;
    .set Block (v Block +' k 1) ;;
    .ite (v Block <' v Blocks) .skip (
      .set Block (k 0) ;;
      .set Band (v Band +' k 1)))

open Counters in
/-- counters(N, K0, N0, dst).  The row and the three counters are not set at the beginning: local
variables that are not arguments start at 0. -/
def countersBody : Stmt := .while (v Row <' v Total) countersRound

namespace Counters

variable {μ μ' : ℕ → ℤ} {N K0 N0 dst i : ℕ}

/-- The memory before round i: band and block of the rows below i are written, and no cell outside
the 2 N cells from dst has changed. -/
def Counted (μ : ℕ → ℤ) (N K0 N0 dst i : ℕ) (μ' : ℕ → ℤ) : Prop :=
  (∀ I < i, μ' (dst + I) = (I / (K0 * N0) : ℕ) ∧ μ' (dst + N + I) = (I / N0 % K0 : ℕ)) ∧
    SameOutside μ μ' dst (2 * N)

/-- The two cells that round i writes. -/
theorem Counted.step (h : Counted μ N K0 N0 dst i μ') (hi : i < N) :
    Counted μ N K0 N0 dst (i + 1) (Function.update (Function.update μ' (dst + i)
      ((Spec.ctrAt K0 N0 i).band : ℕ)) (dst + N + i) ((Spec.ctrAt K0 N0 i).block : ℕ)) := by
  refine ⟨fun I hI => ?_, (h.2.update ⟨by omega, by omega⟩ _).update ⟨by omega, by omega⟩ _⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hI with hI | rfl
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact h.1 I hI
  · rw [Function.update_of_ne (by omega), Function.update_self, Function.update_self]
    exact ⟨rfl, rfl⟩

/-- The state before round i: the counters are those of row i. -/
def Inv (μ : ℕ → ℤ) (N K0 N0 dst i : ℕ) (σ : State) : Prop :=
  ∃ μ' : ℕ → ℤ, σ = ⟨frame [N, K0, N0, dst, i, (Spec.ctrAt K0 N0 i).band,
    (Spec.ctrAt K0 N0 i).block, (Spec.ctrAt K0 N0 i).off], μ'⟩ ∧ Counted μ N K0 N0 dst i μ'

end Counters

open Counters

variable {μ : ℕ → ℤ} {N K0 N0 dst : ℕ}

/-- **One round** writes the band and the block of row `i` and steps the counters to those of row
`i + 1`. -/
theorem countersRound_spec (std : Std lim) (hsp : dst + 2 * N ≤ lim.space) (hK : 0 < K0)
    (hN0 : 0 < N0) (hw : ((K0 + N0 : ℕ) : ℤ) ≤ lim.word) {i : ℕ} (hi : i < N) {σ : State}
    (h : Inv μ N K0 N0 dst i σ) :
    Ends lim P d countersRound σ countersRound.blockCost (Inv μ N K0 N0 dst (i + 1)) := by
  obtain ⟨μ', rfl, hI⟩ := h
  light_facts std
  push_cast at hw
  have hnext := Spec.ctrAt_succ hK hN0 i
  have hstep := hI.step hi
  have hband : (Spec.ctrAt K0 N0 i).band ≤ i := Nat.div_le_self _ _
  have hblock : (Spec.ctrAt K0 N0 i).block < K0 := Nat.mod_lt _ hK
  have hoff : (Spec.ctrAt K0 N0 i).off < N0 := Nat.mod_lt _ hN0
  generalize Spec.ctrAt K0 N0 i = c at *
  unfold countersRound
  rw [Spec.stepCtr] at hnext
  -- mem[dst + Row] := Band; mem[dst + N + Row] := Block; Row := Row + 1; Offset := Offset + 1
  light_store (dst + i) c.band
  light_store (dst + N + i) c.block
  light_set (i + 1 : ℕ)
  light_set (c.off + 1 : ℕ)
  -- if Offset < N0
  refine Ends.iteLast (fun hc => Ends.skip ⟨_, ?_, hstep⟩) fun hc => ?_
  · -- The next row of the same block.
    rw [hnext, if_pos (by simp at hc; omega)]
    rfl
  -- Offset := 0; Block := Block + 1; if Block < K0
  light_set 0
  light_set (c.block + 1 : ℕ)
  refine Ends.iteLast (fun hc' => Ends.skip ⟨_, ?_, hstep⟩) fun hc' => ?_
  · -- The first row of the next block of the same band.
    rw [hnext, if_neg (by simp at hc; omega), if_pos (by simp at hc'; omega)]
    rfl
  · -- The first row of the first block of the next band: Block := 0; Band := Band + 1
    refine Ends.setToThen 0 (Ends.setTo ((c.band + 1 : ℕ) : ℤ) ⟨_, ?_, hstep⟩)
    rw [hnext, if_neg (by simp at hc; omega), if_neg (by simp at hc'; omega)]
    rfl

/-- **counters** writes the band and the block of every row and changes nothing else. -/
theorem counters_spec (std : Std lim) (hsp : dst + 2 * N ≤ lim.space) (hK : 0 < K0) (hN0 : 0 < N0)
    (hw : ((K0 + N0 : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d countersBody ⟨frame [N, K0, N0, dst], μ⟩ (44 * (N + 1)) fun σ' =>
      (∀ I < N, σ'.mem (dst + I) = (I / (K0 * N0) : ℕ) ∧
        σ'.mem (dst + N + I) = (I / N0 % K0 : ℕ)) ∧ SameOutside μ σ'.mem dst (2 * N) := by
  have hspace := std.space_le
  -- while Row < N; a round takes at most 40 steps
  refine Ends.whileConst (Inv μ N K0 N0 dst) N countersRound.blockCost ?start ?round ?done
    (by simp [countersRound]; omega)
  case start =>
    refine ⟨μ, ?_, fun I hI => absurd hI (by omega), .refl⟩
    -- The row and the three counters start at 0.
    rw [← frame_append_zeros _ 4]
    simp [Spec.ctrAt]
  case round =>
    intro i σ hi h
    have hround := countersRound_spec (P := P) (d := d) std hsp hK hN0 hw hi h
    obtain ⟨μ', rfl, -⟩ := h
    exact ⟨by light_side, by light_side, hround⟩
  case done =>
    rintro _ ⟨μ', rfl, hcells, same⟩
    exact ⟨by light_side, by light_side, hcells, same⟩

/-- **The specification that the callers of counters assume.** -/
theorem counters_entry (std : Std lim) (hP : P[pCounters]? = some countersBody) {c : ℕ}
    (hc : 44 ≤ c) : CountersSpec lim P c :=
  fun _ _ _ _ _ hsp hK hN0 hw _ _ => .mono_const (.of_body hP (counters_spec std hsp hK hN0 hw)) hc

end Light.Sec2

end
end

section

/-!
# Theorem 5 in the light language: sorting the wanted positions

sortWanted(w, L, nT, tid, dgt, perm): "sort the sets W_T" (Section 2.4.4), by a radix sort of the
indices 0, …, w - 1, in O((L + 1) (w + 10) + nT) steps.  The routine writes the list 0, …, w - 1 to
perm (swInit_ends).  Then, unless w = 0, it makes L stable passes on the stored digits of the codes,
the last digit first: after r of them the list is sorted by the last r digits (swDigit_ends for one
pass, swDigits_ends for all).  One more pass, on the numbers of the tiles, sorts the list by tile
and code and leaves the number of positions in the tiles below s, for every s (swTiles_ends).
sortWantedBody_ends puts the parts together, and sortWanted_entry is the specification
SortWantedSpec that the callers use.
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Sec2

variable {lim : Limits} {P : Program} {d : ℕ}

/-! ## The program -/

namespace SortWanted

/-- The local variables of sortWanted: the arguments w (Num), L (Levels), nT (Tiles), tid (TileOf),
dgt (Digits), perm (Perm); a counter (Idx); the unused results of the calls (Res).  A pass
(radixPass) reads w and perm from the locals 0 and 5 and writes to local 7, which are Num, Perm and
Res. -/
abbrev Num : ℕ := 0
@[inherit_doc Num] abbrev Levels : ℕ := 1
@[inherit_doc Num] abbrev Tiles : ℕ := 2
@[inherit_doc Num] abbrev TileOf : ℕ := 3
@[inherit_doc Num] abbrev Digits : ℕ := 4
@[inherit_doc Num] abbrev Perm : ℕ := 5
@[inherit_doc Num] abbrev Idx : ℕ := 6
@[inherit_doc Num] abbrev Res : ℕ := 7

end SortWanted

open SortWanted

/-- perm[i] := i for i < w. -/
def swInit : Stmt := .for Idx (v Num) (.store (v Perm +' v Idx) (v Idx))

/-- The pass on the digit whose index is in the counter. -/
def swDigit : Stmt :=
  radixPass pCountSort pCopy (v Digits) (v Levels) (v Idx) (k 10) (v Perm +' v Num +' v Num)

/-- The passes on the digits L - 1, …, 0. -/
def swDigits : Stmt :=
  .set Idx (v Levels) ;;
  .while (k 0 <' v Idx) (.set Idx (v Idx -' k 1) ;; swDigit)

/-- The pass on the numbers of the tiles. -/
def swTiles : Stmt :=
  radixPass pCountSort pCopy (v TileOf) (k 1) (k 0) (v Tiles)
    (v Perm +' v Num +' v Num +' v Tiles +' k 11)

/-- sortWanted(w, L, nT, tid, dgt, perm).  For w = 0 there are no passes on the digits: only for
w > 0 do the assumptions say that L fits in a word. -/
def sortWantedBody : Stmt := swInit ;; .ite (k 0 <' v Num) swDigits .skip ;; swTiles

/-! ## What is assumed, and the state between the passes -/

namespace SortWanted

/-- A state of sortWanted: the arguments, the counter i, the last result r, and the memory. -/
abbrev Args.state (A : Args) (i r : ℤ) (μ' : ℕ → ℤ) : State :=
  ⟨frame [A.w, A.L, A.nT, A.tid, A.dgt, A.perm, i, r], μ'⟩

end SortWanted

/-- The list π at perm is a rearrangement of 0, …, w - 1 that is sorted by g, and only the room
cells from perm on have changed. -/
structure SwSorted (μ : ℕ → ℤ) (A : Args) (g : ℕ → ℕ) (π : List ℕ) (μ' : ℕ → ℤ) : Prop where
  same : SameOutside μ μ' A.perm A.room
  perm : π.Perm (List.range A.w)
  seg : SegN μ' A.perm π
  sorted : (π.map g).Pairwise (· ≤ ·)

/-- The state between two passes: the counter is i, and the list at perm is sorted by g. -/
def SwState (μ : ℕ → ℤ) (A : Args) (g : ℕ → ℕ) (i : ℤ) (σ : State) : Prop :=
  ∃ (r : ℤ) (μ' : ℕ → ℤ) (π : List ℕ), σ = A.state i r μ' ∧ SwSorted μ A g π μ'

variable {μ μ' : ℕ → ℤ} {A : Args} {t x g : ℕ → ℕ} {π : List ℕ} {σ : State}

/-- The list has w entries. -/
theorem SwSorted.length (h : SwSorted μ A g π μ') : π.length = A.w := by
  simpa using h.perm.length_eq

/-- The entries of the list are below w. -/
theorem SwSorted.lt (h : SwSorted μ A g π μ') : ∀ i ∈ π, i < A.w :=
  fun i hi => by simpa using h.perm.mem_iff.1 hi

/-! ## The list 0, …, w - 1 -/

/-- The first j cells of perm hold 0, …, j - 1, and nothing outside the w cells from perm has
changed. -/
def SwInitInv (μ : ℕ → ℤ) (A : Args) (j : ℕ) (μ' : ℕ → ℤ) : Prop :=
  (∀ i < j, μ' (A.perm + i) = i) ∧ SameOutside μ μ' A.perm A.w

/-- swInit: the list 0, …, w - 1 stands at perm; it is sorted by the last 0 digits. -/
theorem swInit_ends (std : Std lim) (pre : SwPre lim μ A t x) (idx r : ℤ) :
    Ends lim P d swInit (A.state idx r μ) (13 * A.w + 6)
      (SwState μ A (fun i => x i % 10 ^ 0) A.w) := by
  have hw := std.space_le
  have hspace := pre.space
  have hroom := A.room_eq
  -- for i < w
  refine Ends.forFrame (SwInitInv μ A) A.w ⟨fun i hi => absurd hi (by omega), .refl⟩
    ?round ?done
  case round =>
    rintro i μ' hi ⟨filled, rest⟩
    -- perm[i] := i
    light_store (A.perm + i) i
    refine ⟨rfl, fun j hj => ?_, rest.update ⟨by omega, by omega⟩ _⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact (Function.update_of_ne (by omega) _ _).trans (filled j hj)
    · exact Function.update_self ..
  case done =>
    rintro μ' ⟨filled, rest⟩
    exact ⟨r, μ', List.range A.w, rfl,
      { same := rest.mono le_rfl (by omega)
        perm := .refl _
        seg := fun i hi => by simpa using filled i (by simpa using hi)
        sorted := by simp [Nat.mod_one, List.pairwise_replicate] }⟩

/-! ## The passes on the digits -/

/-- The digit with index L - 1 - r is the digit number r from the least significant. -/
theorem digit_from_end {L r : ℕ} (hr : r < L) (x : ℕ) :
    digit 10 L x (L - (r + 1)) = x / 10 ^ r % 10 := by
  unfold digit
  rw [show L - 1 - (L - (r + 1)) = r by omega]

/-- The layout of the pass on digit number r from the least significant. -/
abbrev SortWanted.Args.digitPass (A : Args) (r : ℕ) : RadixPass.Args :=
  ⟨A.w, A.perm, A.dgt, A.L, A.L - (r + 1), 10, A.perm + A.w + A.w, A.room⟩

/-- What the pass on digit number r assumes: the digits still stand where they stood. -/
theorem SwSorted.digitPre (std : Std lim) (pre : SwPre lim μ A t x) (h : SwSorted μ A g π μ')
    {r : ℕ} (hr : r < A.L) : RadixPass.Pre lim μ' (A.digitPass r) π fun i => x i / 10 ^ r % 10 := by
  have hbefore := pre.dgtBefore
  have hroom := A.room_eq
  have hidx : ∀ i < A.w, i * A.L + (A.L - (r + 1)) < A.w * A.L := fun i hi =>
    Nat.mul_add_lt_mul hi (by omega)
  exact
    { hw := std.space_le
      len := h.length
      lt := h.lt
      seg := h.seg
      keyBefore := fun i hi => by
        have := hidx i hi
        dsimp only
        omega
      keys := fun i hi => by
        have hlt := hidx i hi
        dsimp only
        rw [Nat.add_assoc, h.same _ (Or.inl (by omega)), ← Nat.add_assoc,
          (pre.codes i hi).getElem (by simp [digitList]; omega)]
        simp only [digitList, List.getElem_map, List.getElem_range]
        rw [digit_from_end hr]
      keyLt := fun i _ => Nat.mod_lt _ (by omega)
      cntAfter := by dsimp only; omega
      cntIn := by dsimp only; omega
      space := pre.space }

/-- After the pass on digit number r, a list that was sorted by the last r digits is sorted by the
last r + 1 digits. -/
theorem SwSorted.digit_succ {μ'' : ℕ → ℤ} {r : ℕ} (h : SwSorted μ A (fun i => x i % 10 ^ r) π μ')
    (passed : RadixPass.Post μ' (A.digitPass r) π (fun i => x i / 10 ^ r % 10) μ'') :
    ∃ π', SwSorted μ A (fun i => x i % 10 ^ (r + 1)) π' μ'' := by
  obtain ⟨same, -, π', stable, seg⟩ := passed
  exact ⟨π',
    { same := h.same.trans same
      perm := stable.perm.trans h.perm
      seg := seg
      sorted := by
        simpa only [Nat.mod_pow_succ, Nat.add_comm, Nat.mul_comm] using
          stable.sorted (B := 10 ^ r) (fun i _ => Nat.mod_lt _ (by positivity)) h.sorted }⟩

/-- One pass: the counter holds the index L - 1 - r of digit number r. -/
theorem swDigit_ends (hpc : P[pCountSort]? = some countSortBody) (hpp : P[pCopy]? = some copyBody)
    (hd : d < lim.depth) (std : Std lim) (pre : SwPre lim μ A t x) {r : ℕ} (hr : r < A.L)
    (h : SwState μ A (fun i => x i % 10 ^ r) (A.L - (r + 1) : ℕ) σ) :
    Ends lim P d swDigit σ (84 * A.w + 58 * 10 + 81)
      (SwState μ A (fun i => x i % 10 ^ (r + 1)) (A.L - (r + 1) : ℕ)) := by
  obtain ⟨res, μ', π, rfl, sorted⟩ := h
  have hw := std.space_le
  have h100 := std.const_le
  have hspace := pre.space
  have hroom := A.room_eq
  -- the pass on the digit with index i
  refine (radixPass_ends hpc hpp (sorted.digitPre std pre hr) (hT := by light_time)).mono le_rfl ?_
  rintro ⟨_, μ''⟩ ⟨⟨res', rfl⟩, passed⟩
  obtain ⟨π', sorted'⟩ := sorted.digit_succ passed
  exact ⟨res', μ'', π', by rw [update_frame_setLocal]; rfl, sorted'⟩

/-- swDigits: after the L passes the list is sorted by the codes. -/
theorem swDigits_ends (hpc : P[pCountSort]? = some countSortBody) (hpp : P[pCopy]? = some copyBody)
    (hd : d < lim.depth) (std : Std lim) (pre : SwPre lim μ A t x) (hpos : 0 < A.w) {idx : ℤ}
    (h : SwState μ A (fun i => x i % 10 ^ 0) idx σ) :
    Ends lim P d swDigits σ (A.L * (84 * A.w + 58 * 10 + 89) + 6)
      (SwState μ A (fun i => x i % 10 ^ A.L) (0 : ℕ)) := by
  obtain ⟨res, μ', π, rfl, sorted⟩ := h
  have hw := std.space_le
  have h100 := std.const_le
  have hspace := pre.space
  have hbefore := pre.dgtBefore
  have hlevels : A.L ≤ A.w * A.L := Nat.le_mul_of_pos_left _ hpos
  -- i := L
  light_set A.L
  -- while 0 < i; before round r the counter is L - r; a round is 4 steps for i := i - 1 and a pass
  refine Ends.whileConst (fun r => SwState μ A (fun i => x i % 10 ^ r) (A.L - r : ℕ)) A.L
    (4 + (84 * A.w + 58 * 10 + 81)) ⟨res, μ', π, rfl, sorted⟩ ?round ?done
    (by simp; ring_nf; omega)
  case round =>
    rintro r _ hr ⟨res, μ', π, rfl, sorted⟩
    refine ⟨by light_side, by light_side, ?_⟩
    -- i := i - 1
    light_set (A.L - (r + 1) : ℕ)
    -- the pass on the digit with index i
    exact (swDigit_ends hpc hpp hd std pre hr ⟨res, μ', π, rfl, sorted⟩).mono (by simp) fun _ h => h
  case done =>
    rintro _ ⟨res, μ', π, rfl, sorted⟩
    rw [Nat.sub_self]
    exact ⟨by light_side, by light_side, res, μ', π, rfl, sorted⟩

/-! ## The pass on the tiles -/

/-- The layout of the pass on the numbers of the tiles. -/
abbrev SortWanted.Args.tilePass (A : Args) : RadixPass.Args :=
  ⟨A.w, A.perm, A.tid, 1, 0, A.nT, A.perm + A.w + A.w + A.nT + 11, A.room⟩

/-- What the pass on the tiles assumes: the numbers of the tiles still stand where they stood. -/
theorem SwSorted.tilePre (std : Std lim) (pre : SwPre lim μ A t x) (h : SwSorted μ A g π μ') :
    RadixPass.Pre lim μ' A.tilePass π t := by
  have hbefore := pre.tidBefore
  have hroom := A.room_eq
  exact
    { hw := std.space_le
      len := h.length
      lt := h.lt
      seg := h.seg
      keyBefore := fun i hi => by dsimp only at hi ⊢; omega
      keys := fun i hi => by
        dsimp only at hi ⊢
        rw [Nat.mul_one, Nat.add_zero, h.same _ (Or.inl (by omega))]
        exact pre.tiles i hi
      keyLt := pre.tileLt
      cntAfter := by dsimp only; omega
      cntIn := by dsimp only; omega
      space := pre.space }

/-- What sortWanted achieves: the list at perm sorts the positions by tile and code, the cell s
after the scratch space holds the number of positions in the tiles below s, and only the room cells
from perm on have changed. -/
def SwDone (μ : ℕ → ℤ) (A : Args) (t x : ℕ → ℕ) (μ' : ℕ → ℤ) : Prop :=
  (∃ π : List ℕ, π.Perm (List.range A.w) ∧ SegN μ' A.perm π ∧
      (π.map fun i => t i * 10 ^ A.L + x i).Pairwise (· ≤ ·)) ∧
    (∀ s ≤ A.nT, μ' (A.perm + 2 * A.w + (A.nT + 11) + s)
      = (((List.range A.w).filter fun i => t i < s).length : ℕ)) ∧
    SameOutside μ μ' A.perm A.room

/-- After the pass on the tiles, a list that was sorted by the codes is sorted by tile and code, and
the counters of the pass count the positions in the tiles below s. -/
theorem SwSorted.tile_succ {μ'' : ℕ → ℤ} (pre : SwPre lim μ A t x)
    (h : SwSorted μ A (fun i => x i % 10 ^ A.L) π μ')
    (passed : RadixPass.Post μ' A.tilePass π t μ'') :
    SwDone μ A t x μ'' := by
  obtain ⟨same, starts, π', stable, seg⟩ := passed
  dsimp only at starts
  have hperm := stable.perm.trans h.perm
  refine ⟨⟨π', hperm, seg, ?_⟩, fun s hs => ?_, h.same.trans same⟩
  · rw [List.map_congr_left (g := fun i => t i * 10 ^ A.L + x i % 10 ^ A.L)]
    · exact stable.sorted (B := 10 ^ A.L) (fun i _ => Nat.mod_lt _ (by positivity)) h.sorted
    · intro i hi
      rw [Nat.mod_eq_of_lt (pre.codeLt i (by simpa using hperm.mem_iff.1 hi))]
  · rw [show A.perm + 2 * A.w + (A.nT + 11) + s = A.perm + A.w + A.w + A.nT + 11 + s by omega,
      starts s hs, show cntLt (keyAt t π) s A.w = cntLt (keyAt t π) s π.length by rw [h.length],
      cntLt_keyAt, h.perm.countP_eq, List.countP_eq_length_filter]

/-- swTiles: the last pass. -/
theorem swTiles_ends (hpc : P[pCountSort]? = some countSortBody) (hpp : P[pCopy]? = some copyBody)
    (hd : d < lim.depth) (std : Std lim) (pre : SwPre lim μ A t x) {idx : ℤ}
    (h : SwState μ A (fun i => x i % 10 ^ A.L) idx σ) :
    Ends lim P d swTiles σ (84 * A.w + 58 * A.nT + 85) fun σ' => SwDone μ A t x σ'.mem := by
  obtain ⟨res, μ', π, rfl, sorted⟩ := h
  have hw := std.space_le
  have h100 := std.const_le
  have hspace := pre.space
  have hroom := A.room_eq
  -- the pass on the numbers of the tiles
  exact (radixPass_ends hpc hpp (sorted.tilePre std pre) (hT := by light_time)).mono le_rfl
    fun _ ⟨_, passed⟩ => sorted.tile_succ pre passed

/-! ## The routine -/

/-- The body of sortWanted achieves SwDone; the time is the sum of the times of the three parts and
of the test. -/
theorem sortWantedBody_ends (hpc : P[pCountSort]? = some countSortBody)
    (hpp : P[pCopy]? = some copyBody) (hd : d < lim.depth) (std : Std lim)
    (pre : SwPre lim μ A t x) :
    Ends lim P d sortWantedBody ⟨frame [A.w, A.L, A.nT, A.tid, A.dgt, A.perm], μ⟩
      (13 * A.w + 6 + 4 + (A.L * (84 * A.w + 58 * 10 + 89) + 6) + (84 * A.w + 58 * A.nT + 85))
      fun σ' => SwDone μ A t x σ'.mem := by
  have hw := std.space_le
  have h100 := std.const_le
  -- The two further locals, the counter and the result, are 0 at the start.
  rw [← frame_append_zeros _ 2]
  -- perm[i] := i for i < w
  light_piece (swInit_ends std pre 0 0) with _ ⟨res, μ', π, rfl, sorted⟩
  -- if 0 < w
  refine Ends.iteThen (fun hpos => ?_) (fun hzero => ?_)
  · -- the passes on the digits, then the pass on the tiles
    refine Ends.next _ ((swDigits_ends hpc hpp hd std pre (by simpa using hpos)
      ⟨res, μ', π, rfl, sorted⟩).mono le_rfl fun _ h => ?_)
    exact (swTiles_ends hpc hpp hd std pre h).mono (by simp; omega) fun _ h => h
  · -- skip, then the pass on the tiles; the empty list is sorted
    obtain rfl : π = [] := List.length_eq_zero_iff.1 (by
      have := sorted.length
      simp at hzero
      omega)
    refine Ends.next 0 (Ends.skip ?_)
    exact (swTiles_ends hpc hpp hd std pre
      ⟨res, μ', [], rfl, { sorted with sorted := by simp }⟩).mono (by simp; omega) fun _ h => h

/-- **sortWanted** meets its entry of the map, with the constant 97. -/
theorem sortWanted_entry (std : Std lim) (hpc : P[pCountSort]? = some countSortBody)
    (hpp : P[pCopy]? = some copyBody) (hps : P[pSortWanted]? = some sortWantedBody) {c : ℕ}
    (hc : 97 ≤ c) : SortWantedSpec lim P c := by
  intro A μ t x pre d hd
  refine .mono_const (.of_body hps
    ((sortWantedBody_ends hpc hpp (by omega) std pre).mono ?_ fun _ h => h)) hc
  -- 97 ((L + 1) (w + 10) + nT + 1) = L (97 w + 970) + 97 w + 97 nT + 1067
  have hmul : A.L * (84 * A.w + 58 * 10 + 89) ≤ A.L * (97 * A.w + 970) :=
    Nat.mul_le_mul_left A.L (by omega)
  have hexp : 97 * ((A.L + 1) * (A.w + 10) + A.nT + 1)
      = A.L * (97 * A.w + 970) + 97 * A.w + 97 * A.nT + 1067 := by ring
  rw [hexp]
  linarith [hmul]

end Light.Sec2

end
end

section

/-!
# Theorem 5: the program

The list of the procedures of Theorem 5's program, in the order of their numbers.  An entry is the
specification of a procedure together with a bound on its time, a constant times a shape.  In every
program that begins with this list, the procedures that the shared stage calls meet their entries
with the constant cShared5 (sharedCallees_of_prefix), and those that the solver calls with the
constant cMain5 (mainCallees_of_prefix).
-/

@[expose] public section

namespace Light.Sec2

open ThreeSumApsp ThreeSumApsp.WordRam

/-- The program of Theorem 5.  The numbers of the procedures begin with 1; number 0 is empty. -/
def program5 : Program :=
  [.skip, sharedBody, powBody, binomBody, sqrtBody, Subsets.subsetTableBody, countersBody,
   digitsBody, coefBody, bandArrayBody, encStepBody, encodeBody pEncStep pEncode, encodeBandsBody,
   Wanted.wantedBody, countSortBody, sortWantedBody, segBoundsBody, unionBody, pickBody, prunedBody,
   runTilesBody, reportBody, fillBody, copyBody, gatherBody, thm5Body]

/-- The program has 26 procedures. -/
theorem length_program5 : program5.length = 26 := rfl

/-- A procedure of program5 is a procedure, with the same number, of every program that begins with
program5. -/
theorem at_prefix {p : ℕ} {body : Stmt} (h : program5[p]? = some body) (R : Program) :
    (program5 ++ R)[p]? = some body :=
  getElem?_append_of_eq_some h R

/-! ## All entries -/

/-- The constant of the procedures that the shared stage calls. -/
def cShared5 : ℕ := 2000

/-- The constant of the procedures that the solver calls. -/
def cMain5 : ℕ := 12 * cShared5 + 600 + 5560

/-- The procedures that the shared stage calls meet their entries. -/
theorem sharedCallees_of_prefix (R : Program) (lim : Limits) (std : Std lim) :
    SharedCallees lim (program5 ++ R) cShared5 where
  pow := pow_entry std (at_prefix rfl R) (by decide)
  binom := binom_entry std (at_prefix rfl R) (by decide)
  sqrt := sqrt_entry (at_prefix rfl R) (by decide)
  coef := coef_entry std (at_prefix rfl R) (by decide)
  subsets := subsets_entry std (at_prefix rfl R) (by decide)
  counters := counters_entry std (at_prefix rfl R) (by decide)
  digits := digits_entry std (at_prefix rfl R) (by decide)
  bandsL := encodeBandsL_entry std (at_prefix rfl R) (bandArrayL_entry std (at_prefix rfl R))
    (encodeL_entry std (at_prefix rfl R) (at_prefix rfl R)) (by decide)
  bandsR := encodeBandsR_entry std (at_prefix rfl R) (bandArrayR_entry std (at_prefix rfl R))
    (encodeR_entry std (at_prefix rfl R) (at_prefix rfl R)) (by decide)

/-- **The procedures that the solver calls meet their entries**, in every program that begins with
program5. -/
theorem mainCallees_of_prefix (R : Program) (lim : Limits) (std : Std lim) :
    MainCallees lim (program5 ++ R) cMain5 where
  shared := shared_entry std (at_prefix rfl R) (sharedCallees_of_prefix R lim std) (by decide)
  wanted := wanted_entry std (at_prefix rfl R) (by decide)
  sort := sortWanted_entry std (at_prefix rfl R) (at_prefix rfl R) (at_prefix rfl R) (by decide)
  gather := gather_entry std (at_prefix rfl R) (by decide)
  tiles := runTiles_entry std (at_prefix rfl R)
    (pruned_entry std (at_prefix rfl R) (at_prefix rfl R) (at_prefix rfl R) (at_prefix rfl R)
      (at_prefix rfl R)) (by decide)
  report := report_entry std (at_prefix rfl R) (by decide)

end Light.Sec2

end
end

section

/-!
# The running-time claim "Theorem 5" for the light model, for the program of Theorem 5

programThin is program5 followed by regimeBody (the test whether an instance is in the regime of
Theorem 5), thinBruteBody (the brute force, for the instances outside it) and thinBody (the solver
for all instances). claim_theorem_5: it solves the thin matrix product on all instances, and for D ≥
4 a power of four, N ≥ D^18, w ≤ N²/√D and entries of at most N^c its time is at most a constant
times N² log² D / D^{1/18}. This is thin_claim for the program and the solver of Theorem 5.
-/

@[expose] public section

namespace Light.Sec2

open ThreeSumApsp

/-- The program of the thin matrix product on all instances. -/
def programThin : Program := program5 ++ [regimeBody, thinBruteBody, thinBody]

/-- **Theorem 5**, for programs of the light language. -/
theorem claim_theorem_5 : Claim.Theorem_5 lightModel :=
  thin_claim length_program5 rfl fun R => thm5_spec (mainCallees_of_prefix R)

end Light.Sec2

end
end

section

/-!
# The routines of Section 4, assembled

The fourteen routines with the numbers 40 to 53, as a list (procs40), and the theorem that every
program that holds them at these numbers (Has40) meets all their specifications (specs40). Each
routine is proved under the specifications of the routines that it calls; here these assumptions are
discharged, in the order in which the routines call each other. For the programs of Theorem 30, its
offline form and Corollary 26, which hold the fourteen routines behind forty others
(has40_of_append), this gives the specifications of the two routines that know the memory map:
preCoreSpec_of and preCoreSpec_all for the preprocessing, queryAtSpec_all for a query.
-/

@[expose] public section

namespace Light.Sec4

/-- The bodies of the procedures number 40, 41, …, 53. -/
def procs40 : List Stmt :=
  [nineFirstBody, nineNextBody, scatterBody, starFirstBody, hornerBody, lookupBody, insertBody,
    newRootBody, sumTenBody,
    fillListBody, tileBody, allTilesBody, outDigitsBody, queryCoreBody]

/-- The program P holds the routines of Section 4 at their numbers. -/
def Has40 (P : Program) : Prop := ∀ i < 14, P[40 + i]? = procs40[i]?

/-- The specifications of all the routines of Section 4. -/
structure Specs40 (lim : Limits) (P : Program) : Prop where
  nineFirst : NineFirstSpec lim P
  nineNext : NineNextSpec lim P
  scatter : ScatterSpec lim P
  starFirst : StarFirstSpec lim P
  horner : HornerSpec lim P
  lookup : LookupSpec lim P
  insert : InsertSpec lim P
  newRoot : NewRootSpec lim P
  sumTen : SumTenSpec lim P
  fillList : FillListSpec lim P
  tile : TileSpec lim P
  allTiles : AllTilesSpec lim P
  outDigits : OutDigitsSpec lim P
  queryCore : QueryCoreSpec lim P

/-- **Every program that holds the routines of Section 4 at their numbers meets all their
specifications.** -/
theorem specs40 {lim : Limits} {P : Program} (h : Has40 P) (hs : Std lim) : Specs40 lim P := by
  have nineFirst : NineFirstSpec lim P := nineFirst_spec (h 0 (by omega)) hs
  have nineNext : NineNextSpec lim P := nineNext_spec (h 1 (by omega)) hs
  have scatter : ScatterSpec lim P := scatter_spec (h 2 (by omega)) hs
  have starFirst : StarFirstSpec lim P := starFirst_spec (h 3 (by omega)) hs
  have horner : HornerSpec lim P := horner_spec (h 4 (by omega)) hs
  have lookup : LookupSpec lim P := lookup_spec (h 5 (by omega)) hs
  have insert : InsertSpec lim P := insert_spec (h 6 (by omega)) hs
  have newRoot : NewRootSpec lim P := newRoot_spec (h 7 (by omega)) hs
  have sumTen : SumTenSpec lim P := sumTen_spec (h 8 (by omega)) lookup hs
  have fillList : FillListSpec lim P := fillList_spec
    (h 9 (by omega)) nineFirst nineNext starFirst horner insert sumTen
  have tile : TileSpec lim P := tile_spec (h 10 (by omega)) newRoot fillList
  have allTiles : AllTilesSpec lim P := allTiles_spec (h 11 (by omega)) tile
  have outDigits : OutDigitsSpec lim P := outDigits_spec (h 12 (by omega))
  have queryCore : QueryCoreSpec lim P :=
    queryCore_spec (h 13 (by omega)) ⟨nineFirst, nineNext, scatter, horner, lookup⟩
  exact ⟨nineFirst, nineNext, scatter, starFirst, horner, lookup, insert, newRoot, sumTen,
    fillList, tile, allTiles,
    outDigits, queryCore⟩

/-- The preprocessing at a given place of the memory, for a program that also holds its body and
meets the specification of the shared stage. -/
theorem preCoreSpec_of {lim : Limits} {P : Program} {c : ℕ} (h : Has40 P)
    (h54 : P[Proc.preCore]? = some preCoreBody) (hs : Std lim)
    (hShared : Sec2.SharedSpecP lim P c) : PreCoreSpec lim P c :=
  preCore_spec h54 hShared (specs40 h hs).allTiles

/-- The same for all limits: the specification assumes Lim30, which contains the standing
assumptions. -/
theorem preCoreSpec_all {P : Program} {c : ℕ} (h : Has40 P)
    (h54 : P[Proc.preCore]? = some preCoreBody)
    (hShared : ∀ lim, Std lim → Sec2.SharedSpecP lim P c) : ∀ lim, PreCoreSpec lim P c :=
  fun lim p t hmL aX aY b0 X Y U μ ht hlim =>
    preCoreSpec_of h h54 hlim.std (hShared lim hlim.std) p t hmL aX aY b0 X Y U μ ht hlim

/-- A query at a given place of the memory, for all limits. -/
theorem queryAtSpec_all {P : Program} (h : Has40 P)
    (h55 : P[Proc.queryAt]? = some queryAtBody) : ∀ lim, QueryAtSpec lim P :=
  fun _ p t hmL aX aY b0 X Y U μ I J ht hlim =>
    queryAt_spec h55 (specs40 h hlim.std).outDigits
      (specs40 h hlim.std).queryCore p t hmL aX aY b0 X Y U μ I J ht hlim

/-- A list that has forty procedures, then the routines of Section 4, then anything, holds them at
their numbers. -/
theorem has40_of_append {A B : List Stmt} (hA : A.length = 40) : Has40 (A ++ procs40 ++ B) := by
  intro i hi
  have hlen : procs40.length = 14 := rfl
  rw [List.append_assoc, List.getElem?_append_right (by omega), hA, Nat.add_sub_cancel_left,
    List.getElem?_append_left (by omega)]

end Light.Sec4

end
end

section

/-!
# From running-time claims to programs: Theorem 5, Corollaries 15 and 16, Theorem 19

Let `M` be a reading of "is solved by a deterministic algorithm in time T".  If the running times of
`M` for a problem are realized on the word RAM (`RealizedWithin`), a claim about `M` with the bound
of an item of the paper gives that item as a statement about programs.  Each theorem asks only for
the problems that its item mentions.  The work is done by `exists_solves`, `exists_solves_pair` and
`solvedAt_of_realized`; what is left here is that the paper's bound is at least 1 on its domain
(`one_le_thinBound`, `add_one_le_splitBound`, `one_le_wantedBound`).
-/

@[expose] public section

open ThreeSumApsp.WordRam
open EndStatement (Instr)

namespace ThreeSumApsp.FromClaims

variable (M : DetTimeModel)

/-- **Theorem 5**, about programs, from the claim about `M`. -/
theorem Theorem5.of_claim
    (hR : ∀ T, M.thinProduct T → RealizedWithin (thinProduct []) (fun x => x.N) (fun x => x.U)
      (fun x => 1 ≤ x.D) fun x => T x.N x.D x.W.length x.U)
    (h : Claim.Theorem_5 M) : Items.Theorem_5 := by
  intro c
  obtain ⟨C, T, hT, hb⟩ := h (c : ℝ)
  refine exists_solves (hR T hT) c (C := C) ?_ ?_ ?_
  · rintro x ⟨-, h4, h18, -, hU⟩
    exact ⟨by omega, le_trans (Nat.one_le_pow _ _ (by omega)) h18, hU⟩
  · rintro x ⟨hk, h4, h18, hw, hU⟩
    exact hb x.N x.D x.W.length x.U hk h4 h18 hw (by rw [hU]; exact (cast_pow_eq _ _).le)
  · rintro x ⟨-, h4, h18, -, -⟩
    exact one_le_thinBound h4 h18

/-- The running times of `M` for the two lopsided triangle problems are realized on the word RAM, on
the instances with entries 0 and 1 and `D ≥ 1`. -/
structure LopRealized : Prop where
  /-- #Lop-AE-SparseTri. -/
  count : ∀ T, M.lopCount T → RealizedWithin lopCount (fun x => x.N) (fun x => x.U)
    (fun x => x.ZeroOne ∧ 1 ≤ x.D) fun x => T x.N x.D x.W.length
  /-- Lop-AE-SparseTri. -/
  detect : ∀ T, M.lopDetect T → RealizedWithin lopDetect (fun x => x.N) (fun x => x.U)
    (fun x => x.ZeroOne ∧ 1 ≤ x.D) fun x => T x.N x.D x.W.length

/-- The two lopsided triangle problems at once.  The entries are 0 and 1, so the magnitude is
`U = 1 = n^0`.  If the running times `Tc` and `Td` are both at most `C X`, where `X ≥ 1`, on the
instances in `dom`, then two programs solve these instances in `O(X)` steps. -/
private theorem exists_solves_lop (hR : LopRealized M) {Tc Td : ℕ → ℕ → ℕ → ℝ}
    (hTc : M.lopCount Tc) (hTd : M.lopDetect Td) {dom : ThinInstance → Prop}
    {X : ThinInstance → ℝ} {C : ℝ}
    (hdom : ∀ x, dom x → x.ZeroOne ∧ x.U = 1 ∧ 1 ≤ x.D ∧ x.D ^ 18 ≤ x.N)
    (hT : ∀ x, dom x → Tc x.N x.D x.W.length ≤ C * X x ∧ Td x.N x.D x.W.length ≤ C * X x)
    (hX : ∀ x, dom x → 1 ≤ X x) :
    ∃ (Pc Pd : List Instr) (b : ℕ) (K : ℝ),
      Solves lopCount Pc b dom (fun x => K * X x) ∧ Solves lopDetect Pd b dom fun x => K * X x := by
  have hdom' : ∀ x : ThinInstance, dom x → (x.ZeroOne ∧ 1 ≤ x.D) ∧ 1 ≤ x.N ∧ x.U = x.N ^ 0 := by
    intro x hx
    obtain ⟨hzero, hU, h1, h18⟩ := hdom x hx
    exact ⟨⟨hzero, h1⟩, le_trans (Nat.one_le_pow _ _ h1) h18, hU.trans (pow_zero _).symm⟩
  exact exists_solves_pair
    (exists_solves_nonneg (hR.count Tc hTc) 0 (C := C) hdom' (fun x hx => (hT x hx).1) hX)
    (exists_solves_nonneg (hR.detect Td hTd) 0 (C := C) hdom' (fun x hx => (hT x hx).2) hX) hX hX

/-- **Corollary 15**, about programs, from the claim about `M`. -/
theorem Corollary15.of_claim (hR : LopRealized M) (h : Claim.Corollary_15_general M) :
    Items.Corollary_15 := by
  obtain ⟨C, Tc, Td, -, hTc, hTd, hb⟩ := h
  refine exists_solves_lop M hR hTc hTd (C := C) ?_ ?_ ?_
  · rintro x ⟨hzero, hU, -, h4, h18⟩
    exact ⟨hzero, hU, by omega, h18⟩
  · rintro x ⟨-, -, hpow, h4, h18⟩
    exact hb x.N x.D x.W.length hpow h4 h18
  · rintro x ⟨-, -, -, h4, h18⟩
    exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (add_one_le_splitBound _ h4 h18)

/-- **Corollary 16**, about programs, from the claim about `M`. -/
theorem Corollary16.of_claim (hR : LopRealized M) (h : Claim.Corollary_16 M) :
    Items.Corollary_16 := by
  obtain ⟨C, Tc, Td, -, hTc, hTd, hb⟩ := h
  refine exists_solves_lop M hR hTc hTd (C := C) (fun _ hx => hx) ?_ ?_
  · rintro x ⟨-, -, h1, h18⟩
    exact hb x.N x.D x.W.length h1 h18
  · rintro x ⟨-, -, h1, h18⟩
    exact one_le_wantedBound h1 h18 _

/-- **Theorem 19**, about programs, from the two claims about `M`. -/
theorem Theorem19.of_claim
    (hR : ∀ T, M.exactTriangle T → Realized EndStatement.ExactTriangle T)
    (hfirst : Claim.Theorem_19_first M) (hsecond : Claim.Theorem_19_second M) :
    Items.Theorem_19 := by
  have hempty : ∀ x : EndStatement.ExactTriangle.Instance 0,
    EndStatement.ExactTriangle.input x = [] :=
    fun _ => rfl
  refine ⟨solvedInTime_of_one_le hempty fun κ hκ => ?_,
    solvedInTime_of_one_le hempty fun κ hκ => ?_,
    solvedInTime_of_one_le hempty fun κ hκ => ?_⟩
  · obtain ⟨C, T, hT, hb⟩ := hfirst κ (by exact_mod_cast hκ)
    exact solvedAt_of_realized T κ (hR T hT) hb
  · obtain ⟨C, T, hT, hb, -⟩ := hsecond κ (by exact_mod_cast hκ)
    exact solvedAt_of_realized T κ (hR T hT) (C := C) (by simpa only [pow_one] using hb)
  · obtain ⟨-, T, hT, -, C, hb⟩ := hsecond κ (by exact_mod_cast hκ)
    exact solvedAt_of_realized T κ (hR T hT) (C := C)
      (by simpa only [pow_zero, mul_one] using hb)

end ThreeSumApsp.FromClaims

end
end

section

/-!
# `logU`, the paper's `log U`

`logU u` is `log u`, read as `log 2` for `u < 2`.

* It is positive and nondecreasing, and `log (cu) ≤ log c + log u` for `c ≥ 1`.
* `log (cU) = O(log U)` (`dominated_logU_mul`) and `log (c n^κ) = O(log n)`
  (`dominated_logU_mul_rpow`).
* Along bounds `u(n) ≤ c n^κ` it is `Õ(1)` (`isPowPolylog_logU_of_le`).
-/

public section

namespace ThreeSumApsp

/-- `logU u ≥ log 2`. -/
theorem log_two_le_logU (u : ℝ) : Real.log 2 ≤ logU u :=
  Real.log_le_log two_pos (le_max_right _ _)

/-- `logU u > 0`. -/
theorem logU_pos (u : ℝ) : 0 < logU u :=
  (Real.log_pos one_lt_two).trans_le (log_two_le_logU u)

/-- `1 + logU u ≥ 1`. -/
theorem one_le_one_add_logU (u : ℝ) : 1 ≤ 1 + logU u :=
  le_add_of_nonneg_right (logU_pos u).le

/-- `log u ≤ logU u` for `u > 0`. -/
theorem log_le_logU {u : ℝ} (hu : 0 < u) : Real.log u ≤ logU u :=
  Real.log_le_log hu (le_max_left _ _)

/-- `logU` is nondecreasing. -/
theorem logU_mono {u v : ℝ} (h : u ≤ v) : logU u ≤ logU v :=
  Real.log_le_log (lt_max_of_lt_right two_pos) (max_le_max_right _ h)

/-- `logU (c u) ≤ log c + logU u` for `c ≥ 1`. -/
theorem logU_mul_le {c : ℝ} (hc : 1 ≤ c) (u : ℝ) : logU (c * u) ≤ Real.log c + logU u := by
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  have hmax : (0 : ℝ) < max u 2 := lt_max_of_lt_right two_pos
  rw [logU, logU, ← Real.log_mul hc0.ne' hmax.ne']
  exact Real.log_le_log (lt_max_of_lt_right two_pos) (max_le
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hc0.le)
    ((le_max_right u 2).trans (le_mul_of_one_le_left hmax.le hc)))

/-- `logU u ≤ logU (c u)` for `c ≥ 1`, also for negative `u`. -/
theorem logU_le_logU_mul {c : ℝ} (hc : 1 ≤ c) (u : ℝ) : logU u ≤ logU (c * u) := by
  rcases le_or_gt 0 u with hu | hu
  · exact logU_mono (le_mul_of_one_le_left hu hc)
  · have hcu : c * u < 0 := mul_neg_of_pos_of_neg (zero_lt_one.trans_le hc) hu
    rw [logU, logU, max_eq_right (by linarith), max_eq_right (by linarith)]

/-- `logU (n^κ) ≤ log 2 + κ log n` for `n ≥ 1` and `κ ≥ 0`. -/
theorem logU_rpow_le {n : ℕ} (hn : 1 ≤ n) {κ : ℝ} (hκ : 0 ≤ κ) :
    logU ((n : ℝ) ^ κ) ≤ Real.log 2 + κ * Real.log n := by
  have hpow : 1 ≤ (n : ℝ) ^ κ := Real.one_le_rpow (Nat.one_le_cast.2 hn) hκ
  rw [← Real.log_rpow (Nat.cast_pos.2 hn), ← Real.log_mul two_ne_zero (by positivity)]
  exact Real.log_le_log (lt_max_of_lt_right two_pos) (max_le (by linarith) (by linarith))

/-! ## `logU` of a multiple -/

/-- `log (cU) = O(log U)` for a constant `c ≥ 1`. -/
theorem dominated_logU_mul {c : ℝ} (hc : 1 ≤ c) :
    Dominated (fun _ : ℝ => True) (fun U => logU (c * U)) logU := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogc : 0 ≤ Real.log c := Real.log_nonneg hc
  refine .of_le_const_mul (C := 1 + Real.log c / Real.log 2) (by positivity) fun U _ => ?_
  have hscale : Real.log c ≤ Real.log c / Real.log 2 * logU U := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    exact mul_le_mul_of_nonneg_left (log_two_le_logU U) hlogc
  linarith [logU_mul_le hc U, hscale]

/-- `log (c n^κ) = O(log n)` on `n ≥ 2`. -/
theorem dominated_logU_mul_rpow {c κ : ℝ} (hc : 1 ≤ c) (hκ : 0 ≤ κ) :
    Dominated (fun n : ℕ => 2 ≤ n) (fun n => logU (c * (n : ℝ) ^ κ)) fun n => Real.log n := by
  have hlogc : 0 ≤ Real.log c := Real.log_nonneg hc
  have hlog : Dominated (fun n : ℕ => 2 ≤ n) (fun n => Real.log n + 1) fun n => Real.log n :=
    dominated_log_add_one_log.comp (fun n : ℕ => (n : ℝ)) fun _ h => by exact_mod_cast h
  refine (hlog.const_mul (c := Real.log c + 1 + κ) (by positivity)).mono_left fun n hn => ?_
  have hlogn : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  -- `log (c n^κ) ≤ log c + log 2 + κ log n ≤ (log c + 1 + κ) (log n + 1)`
  nlinarith [logU_mul_le hc ((n : ℝ) ^ κ), logU_rpow_le (one_le_two.trans hn) hκ,
    Real.log_two_lt_one, mul_nonneg hlogc hlogn]

/-! ## `logU` along bounds that are polynomial in `n` -/

/-- `log u(n) = Õ(1)` for bounds `1 ≤ u(n) ≤ c n^κ` on the numbers. -/
theorem isPowPolylog_logU_of_le {mag : ℕ → ℝ} {c κ : ℝ}
    (h : ∀ n : ℕ, 1 ≤ n → 1 ≤ mag n ∧ mag n ≤ c * (n : ℝ) ^ κ) :
    IsPowPolylog (fun n => logU (mag n)) 0 := by
  refine (isPowPolylog_log_mul_rpow (2 * c) κ).mono_left_of_nonneg
    (.of_forall fun n => (logU_pos _).le) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  obtain ⟨hone, hle⟩ := h n hn
  refine Real.log_le_log (lt_max_of_lt_right two_pos) (max_le ?_ ?_) <;> rw [mul_assoc] <;> linarith

/-- `log (c n^κ) = Õ(1)`. -/
theorem isPowPolylog_logU_mul_rpow {c κ : ℝ} (hc : 1 ≤ c) (hκ : 0 ≤ κ) :
    IsPowPolylog (fun n : ℕ => logU (c * (n : ℝ) ^ κ)) 0 :=
  isPowPolylog_logU_of_le fun _ hn =>
    ⟨one_le_mul_of_one_le_of_one_le hc (Real.one_le_rpow (Nat.one_le_cast.2 hn) hκ), le_rfl⟩

end ThreeSumApsp

end
end

section

/-!
# Theorem 19 from Theorem 17 and Corollaries 15 and 16

Theorem 17 reduces Exact Triangle to `4 n g` calls of Lop-AE-SparseTri plus some extra time.  The
proof of Theorem 19 puts in the cost of one call (Corollary 15 or Corollary 16) and the parameters
`D` and `g`, and adds up.  Both routes have the same three steps:

1. the parameters satisfy the hypotheses of Theorem 17 and of the corollary (`Theorem19.choice_*`);
2. one call, with the reading of its answers, costs `O(I)` (`call_cost_corollary_15` and
   `call_cost_corollary_16`);
3. the sum of all terms is `O(κ P)` (`Theorem19.total_*`, the calculation of the proof of
   Theorem 19).

`time_le_of_calls` puts the three steps together.  The result keeps the dependence on `κ`
(`Claim.Theorem_19_explicit`).  From it follow the two bounds as printed, for every constant `κ`
(`Claim.Theorem_19_explicit.eventually_le`), and a bound for all sizes and all bounds on the
weights, which is what Theorem 21 is applied to (`exactTriangleUniform_of_explicit`): small sizes by
brute force (`dominated_bruteForce`), large sizes by the explicit bound with
`κ = max 1 (log u / log s)` (`dominated_explicit`).
-/

@[expose] public section

namespace ThreeSumApsp

/-- **How both routes of Theorem 19 end.**  Theorem 17 bounds the time by
`calls · call + C · extra`.  If one call costs at most `c I`, and if the calculation of the proof of
Theorem 19 bounds `calls · c I + C · extra` by `B`, then the time is at most `B`. -/
theorem time_le_of_calls {T calls call I extra B C c : ℝ}
    (h17 : T ≤ calls * call + C * extra) (hcall : call ≤ c * I)
    (hsum : calls * (c * I) + C * extra ≤ B) (hcalls : 0 ≤ calls) : T ≤ B :=
  (h17.trans (add_le_add (mul_le_mul_of_nonneg_left hcall hcalls) le_rfl)).trans hsum

/-- One call on the route through Corollary 16, with the reading of its answers, costs
`O(n²/D^{0.063})`: an instance has `|W| ≤ n²/√D` query pairs, so `|W| D^{0.437} ≤ n²/D^{0.063}`. -/
theorem call_cost_corollary_16 {n D : ℕ} {t C C₁₆ : ℝ} (hD : 1 ≤ D) (hC : 0 ≤ C) (hC₁₆ : 0 ≤ C₁₆)
    (ht : t ≤ C₁₆ * wantedBound n D (queryCap n D)) :
    t + C * ((n : ℝ) ^ 2 / Real.sqrt D)
      ≤ (2 * C₁₆ + C) * ((n : ℝ) ^ 2 / (D : ℝ) ^ (0.063 : ℝ)) := by
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hpos₁ : 0 < (D : ℝ) ^ (0.437 : ℝ) := Real.rpow_pos_of_pos hD0 _
  have hpos₂ : 0 < (D : ℝ) ^ (0.063 : ℝ) := Real.rpow_pos_of_pos hD0 _
  have hsqrt : Real.sqrt D = (D : ℝ) ^ (0.437 : ℝ) * (D : ℝ) ^ (0.063 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hD0]
    norm_num
  have hquery : (queryCap n D : ℝ) * (D : ℝ) ^ (0.437 : ℝ)
      ≤ (n : ℝ) ^ 2 / (D : ℝ) ^ (0.063 : ℝ) :=
    calc (queryCap n D : ℝ) * (D : ℝ) ^ (0.437 : ℝ)
        ≤ (n : ℝ) ^ 2 / Real.sqrt D * (D : ℝ) ^ (0.437 : ℝ) :=
          mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hpos₁.le
      _ = (n : ℝ) ^ 2 / (D : ℝ) ^ (0.063 : ℝ) := by
          rw [hsqrt]
          field_simp
  have hread := sq_div_sqrt_le_sq_div_rpow n hD (a := 0.063) (by norm_num)
  calc t + C * ((n : ℝ) ^ 2 / Real.sqrt D)
      ≤ C₁₆ * ((n : ℝ) ^ 2 / (D : ℝ) ^ (0.063 : ℝ) + (n : ℝ) ^ 2 / (D : ℝ) ^ (0.063 : ℝ))
          + C * ((n : ℝ) ^ 2 / (D : ℝ) ^ (0.063 : ℝ)) :=
        add_le_add (ht.trans (mul_le_mul_of_nonneg_left (add_le_add hquery le_rfl) hC₁₆))
          (mul_le_mul_of_nonneg_left hread hC)
    _ = (2 * C₁₆ + C) * ((n : ℝ) ^ 2 / (D : ℝ) ^ (0.063 : ℝ)) := by ring

/-- One call on the route through Corollary 15, with the reading of its answers, costs
`O(n² log² D / D^{1/18})`. -/
theorem call_cost_corollary_15 {n D : ℕ} {t C C₁₅ : ℝ} (hD : 4 ≤ D) (hC : 0 ≤ C)
    (ht : t ≤ C₁₅ * thinBound n D) :
    t + C * ((n : ℝ) ^ 2 / Real.sqrt D) ≤ (C₁₅ + C) * thinBound n D :=
  calc t + C * ((n : ℝ) ^ 2 / Real.sqrt D) ≤ C₁₅ * thinBound n D + C * thinBound n D :=
        add_le_add ht (mul_le_mul_of_nonneg_left (sq_div_sqrt_le_thinBound n hD) hC)
    _ = _ := by ring

/-- The deduction "By Theorem 5" in the proof of Theorem 19: from Theorem 17 (with
Strassen's algorithm) and the first case of Corollary 15, with `D` the largest power of four at most
`n^{1/18}` and `g = ⌈D^{1/36}⌉`. -/
theorem Theorem19.explicit_of_theorem_17_corollary_15 (M : DetTimeModel)
    (h17 : Claim.Theorem_17 M strassen paramD₅ paramG₅)
    (h15 : Claim.Corollary_15_first M) : Claim.Theorem_19_explicit M (1 / 648) 2 := by
  obtain ⟨C, hC, h17⟩ := h17
  obtain ⟨C₁₅, _, Td, hC₁₅, -, hTd, h15⟩ := h15
  obtain ⟨T, hT, h17⟩ := h17 Td hTd
  obtain ⟨C₀, -, htotal⟩ := Theorem19.total_theorem_5
  refine ⟨C₀ * (C₁₅ + C + C), T, hT, fun n κ u hn hκ hu => ?_⟩
  -- Step 1: the parameters.
  have P := Theorem19.choice_theorem_5 hn
  have hD16 := P.sixteen_le
  have h17 := h17 n κ u hD16 P.le_n P.one_le_ceil P.ceil_le_sqrt hκ hu
  -- Step 2: one call.
  have hcall := call_cost_corollary_15 (by omega) hC
    (h15 n (paramD₅ n) (queryCap n (paramD₅ n)) ⟨_, rfl⟩ (by omega) P.pow_eighteen_le
      (Nat.floor_le (by positivity))).2
  -- Step 3: the sum of the proof of Theorem 19.
  have hsum := htotal hn (a := C₁₅ + C) (b := C) (by positivity) hC hκ
  exact (time_le_of_calls h17 hcall hsum (by positivity)).trans_eq (by ring)

/-- The deduction "By Corollary 26" in the proof of Theorem 19: from Theorem 17 (with
Strassen's algorithm) and Corollary 16, with `D = ⌊n^{1/18}⌋` and `g = ⌈D^{0.0315}⌉`. -/
theorem Theorem19.explicit_of_theorem_17_corollary_16 (M : DetTimeModel)
    (h17 : Claim.Theorem_17 M strassen paramD₂₆ paramG₂₆)
    (h16 : Claim.Corollary_16 M) : Claim.Theorem_19_explicit M 0.00175 1 := by
  obtain ⟨C, hC, h17⟩ := h17
  obtain ⟨C₁₆, _, Td, hC₁₆, -, hTd, h16⟩ := h16
  obtain ⟨T, hT, h17⟩ := h17 Td hTd
  obtain ⟨C₀, -, htotal⟩ := Theorem19.total_corollary_26
  refine ⟨C₀ * (2 * C₁₆ + C + C), T, hT, fun n κ u hn hκ hu => ?_⟩
  -- Step 1: the parameters.
  have P := Theorem19.choice_corollary_26 hn
  have hD16 := P.sixteen_le
  have h17 := h17 n κ u hD16 P.le_n P.one_le_ceil P.ceil_le_sqrt hκ hu
  -- Step 2: one call.
  have hcall := call_cost_corollary_16 (by omega) hC hC₁₆
    (h16 n _ (queryCap n (paramD₂₆ n)) (by omega) P.pow_eighteen_le).2
  -- Step 3: the sum of the proof of Theorem 19.
  have hsum := htotal hn (a := 2 * C₁₆ + C) (b := C) (by positivity) hC hκ
  rw [pow_one]
  exact (time_le_of_calls h17 hcall hsum (by positivity)).trans_eq (by ring)

/-! ## The bounds as printed -/

/-- The explicit form along `u = n^κ`: for every `κ` and all large `n` the time is at most
`K max(κ, 1) n^{3-δ} (log n)^e`. -/
theorem Claim.Theorem_19_explicit.eventually_le {M : DetTimeModel} {δ : ℝ} {e : ℕ}
    (h : Claim.Theorem_19_explicit M δ e) :
    ∃ (K : ℝ) (T : ℕ → ℝ → ℝ), M.exactTriangle T ∧ ∀ κ : ℝ, ∀ᶠ n : ℕ in Filter.atTop,
      T n ((n : ℝ) ^ κ) ≤ K * max κ 1 * ((n : ℝ) ^ (3 - δ) * Real.log n ^ e) := by
  obtain ⟨K, T, hT, hb⟩ := h
  refine ⟨K, T, hT, fun κ => ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (16 ^ 18)] with n hn
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (le_trans (by norm_num) hn)
  exact (hb n (max κ 1) _ hn (le_max_right _ _)
    (Real.rpow_le_rpow_of_exponent_le hn1 (le_max_left _ _))).trans_eq (mul_assoc _ _ _).symm

/-- The first bound of Theorem 19 in the printed form, for every constant `κ ≥ 1`, from
the explicit form. -/
theorem Theorem19.first_of_explicit (M : DetTimeModel)
    (h : Claim.Theorem_19_explicit M (1 / 648) 2) : Claim.Theorem_19_first M := by
  obtain ⟨K, T, hT, hb⟩ := h.eventually_le
  exact fun κ _ => ⟨_, T, hT, hb κ⟩

/-- The second bound of Theorem 19 in the printed form, with
"O(n^{3-ε'} log n) ≤ O(n^{3-ε_T})", from the explicit form. -/
theorem Theorem19.second_of_explicit (M : DetTimeModel)
    (h : Claim.Theorem_19_explicit M 0.00175 1) : Claim.Theorem_19_second M := by
  obtain ⟨K, T, hT, hb⟩ := h.eventually_le
  exact fun κ _ => ⟨_, T, hT, by simpa only [pow_one] using hb κ,
    UpperPowPolylog.upperBigOPow ⟨_, _, hb κ⟩ (by norm_num)⟩

/-- The first deterministic line of Theorem 2, "Exact Triangle on n-vertex graphs in
O(n^{2.9983}) time", for the tripartite form of the problem, from the explicit form of Theorem 19
(`3 - ε_T = 2.9983`). -/
theorem exactTriangleIn_of_explicit (M : DetTimeModel)
    (h : Claim.Theorem_19_explicit M 0.00175 1) : Claim.ExactTriangleIn M 2.9983 := by
  obtain ⟨K, T, hT, hb⟩ := h.eventually_le
  exact fun κ _ => ⟨T, hT, UpperPowPolylog.upperBigOPow ⟨_, _, hb κ⟩ (by norm_num)⟩

/-! ## A bound for all sizes and all bounds on the weights -/

/-- The number `s` of vertices per part and the bound `u` on the weights. -/
structure SizeBound where
  /-- The number of vertices per part. -/
  s : ℕ
  /-- The bound on the absolute values of the weights. -/
  u : ℝ

/-- The time `uniformTime` without its constant: `s^{3-δ} (log s + 1)^e (1 + log u)²`. -/
private noncomputable abbrev uniformShape (δ : ℝ) (e : ℕ) (p : SizeBound) : ℝ :=
  (p.s : ℝ) ^ (3 - δ) * (Real.log p.s + 1) ^ e * (1 + logU p.u) ^ 2

/-- Each of the three factors of `uniformShape` is at least 1. -/
private theorem one_le_uniformShape {δ : ℝ} (e : ℕ) (hδ1 : δ ≤ 1) {p : SizeBound} (hs : 1 ≤ p.s) :
    1 ≤ uniformShape δ e p :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow (Nat.one_le_cast.2 hs) (by linarith)) (one_le_log_add_one_pow p.s e))
    (one_le_pow₀ (one_le_one_add_logU p.u))

/-- "Smaller instances are solved by brute force": below a fixed size `n₀`, the time
`s³ (1 + log u)` is `O(s^{3-δ} (log s + 1)^e (1 + log u)²)`, because `s^δ ≤ n₀^δ`. -/
private theorem dominated_bruteForce {δ : ℝ} (e n₀ : ℕ) (hδ0 : 0 ≤ δ) :
    Dominated (fun p : SizeBound => (1 ≤ p.s ∧ 1 ≤ p.u) ∧ p.s < n₀)
      (fun p => (p.s : ℝ) ^ 3 * (1 + logU p.u)) (uniformShape δ e) := by
  refine .of_le_const_mul (C := (n₀ : ℝ) ^ δ) (by positivity) fun p hp => ?_
  have hlog := one_le_log_add_one_pow p.s e
  have hwords := one_le_one_add_logU p.u
  have hs0 : (0 : ℝ) < p.s := Nat.cast_pos.2 hp.1.1
  have hsplit : (p.s : ℝ) ^ 3 = (p.s : ℝ) ^ δ * (p.s : ℝ) ^ (3 - δ) := by
    rw [← Real.rpow_add hs0, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  have hsmall : (p.s : ℝ) ^ δ ≤ (n₀ : ℝ) ^ δ :=
    Real.rpow_le_rpow hs0.le (Nat.cast_le.2 hp.2.le) hδ0
  calc (p.s : ℝ) ^ 3 * (1 + logU p.u)
      = (p.s : ℝ) ^ δ * ((p.s : ℝ) ^ (3 - δ) * 1 * (1 + logU p.u) ^ 1) := by rw [hsplit]; ring
    _ ≤ (n₀ : ℝ) ^ δ * ((p.s : ℝ) ^ (3 - δ) * (Real.log p.s + 1) ^ e * (1 + logU p.u) ^ 2) := by
        gcongr
        norm_num

/-- Weights up to `u` are weights up to `s^κ` for `κ = max 1 (log u / log s)`. -/
private theorem le_rpow_max_log_div {s : ℕ} {u : ℝ} (hs : 3 ≤ s) (hu : 1 ≤ u) :
    u ≤ (s : ℝ) ^ max 1 (Real.log u / Real.log s) := by
  have hs0 : (0 : ℝ) < s := Nat.cast_pos.2 (by omega)
  have hlogs : 1 ≤ Real.log s := Real.one_le_log_natCast_of_three_le hs
  calc u = (s : ℝ) ^ (Real.log u / Real.log s) := by
        rw [Real.rpow_def_of_pos hs0, mul_div_cancel₀ _ (by linarith),
          Real.exp_log (zero_lt_one.trans_le hu)]
    _ ≤ (s : ℝ) ^ max 1 (Real.log u / Real.log s) :=
        Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 (by omega)) (le_max_right _ _)

/-- The exponent `max 1 (log u / log s)` is at most `1 + log u`. -/
private theorem max_log_div_le {s : ℕ} {u : ℝ} (hs : 3 ≤ s) (hu : 1 ≤ u) :
    max 1 (Real.log u / Real.log s) ≤ 1 + logU u := by
  refine max_le (one_le_one_add_logU u) ?_
  linarith [div_le_self (Real.log_nonneg hu) (Real.one_le_log_natCast_of_three_le hs),
    log_le_logU (zero_lt_one.trans_le hu)]

/-- From the size `16^18` on: the explicit bound of Theorem 19 with `κ = max 1 (log u / log s)`. -/
private theorem dominated_explicit {T : ℕ → ℝ → ℝ} {K δ : ℝ} {e : ℕ}
    (hb : ∀ (n : ℕ) (κ u : ℝ), 16 ^ 18 ≤ n → 1 ≤ κ → u ≤ (n : ℝ) ^ κ →
      T n u ≤ K * (κ * ((n : ℝ) ^ (3 - δ) * Real.log n ^ e))) :
    Dominated (fun p : SizeBound => (1 ≤ p.s ∧ 1 ≤ p.u) ∧ ¬ p.s < 16 ^ 18) (fun p => T p.s p.u)
      (uniformShape δ e) := by
  have h3 : ∀ p : SizeBound, ¬ p.s < 16 ^ 18 → 3 ≤ p.s := fun p hp =>
    (by norm_num : 3 ≤ 16 ^ 18).trans (not_lt.1 hp)
  refine (Dominated.of_exists_const (g := fun p => max 1 (Real.log p.u / Real.log p.s) *
    ((p.s : ℝ) ^ (3 - δ) * Real.log p.s ^ e)) ⟨K, fun p hp => ?_⟩ fun p _ => ?_).trans
    (.of_le fun p hp => ?_)
  · exact hb p.s _ p.u (not_lt.1 hp.2) (le_max_left _ _) (le_rpow_max_log_div (h3 p hp.2) hp.1.2)
  · positivity
  · have hκ := max_log_div_le (h3 p hp.2) hp.1.2
    have hlog := Real.log_natCast_nonneg p.s
    have hwords := le_self_pow₀ (one_le_one_add_logU p.u) two_ne_zero
    calc max 1 (Real.log p.u / Real.log p.s) * ((p.s : ℝ) ^ (3 - δ) * Real.log p.s ^ e)
        ≤ (1 + logU p.u) ^ 2 * ((p.s : ℝ) ^ (3 - δ) * (Real.log p.s + 1) ^ e) := by
          gcongr
          · exact hκ.trans hwords
          · linarith
      _ = uniformShape δ e p := by ring

/-- From the explicit form of Theorem 19, brute force for small instances
("smaller instances are solved by brute force") and two closure properties: Exact Triangle in time
`K s^{3-δ} (log s + 1)^e (1 + log u)²` for all `s` and `u`.

NOTE.  This step is not in the paper; see `Claim.ExactTriangleUniform` for why our rendering of
"Plug Theorem 19 into Theorem 21" needs it. -/
theorem exactTriangleUniform_of_explicit (M : DetTimeModel) {δ : ℝ} (e : ℕ) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (hex : Claim.Theorem_19_explicit M δ e) (hbf : Claim.BruteForce M)
    (hch : Closure.ChooseBySize M) (hmono : Closure.MonoExactTriangle M) :
    Claim.ExactTriangleUniform M δ e := by
  obtain ⟨K, T, hT, hb⟩ := hex
  obtain ⟨C, hbf⟩ := hbf
  obtain ⟨C₀, hch⟩ := hch (16 ^ 18)
  have hshape : ∀ p : SizeBound, 1 ≤ p.s ∧ 1 ≤ p.u → 1 ≤ uniformShape δ e p := fun p hp =>
    one_le_uniformShape e hδ1 hp.1
  have hsmall := (dominated_bruteForce e (16 ^ 18) hδ0).const_mul_of_nonneg C fun p _ =>
    mul_nonneg (by positivity) (zero_le_one.trans (one_le_one_add_logU p.u))
  obtain ⟨K', hK'0, hK'⟩ := (Dominated.ite hsmall (dominated_explicit hb) fun p hp =>
    zero_le_one.trans (hshape p hp)).add (.const C₀ hshape)
  refine ⟨1 + K', le_add_of_nonneg_right hK'0,
    hmono _ _ (fun s u hs hu => ?_) (hch _ T hbf hT)⟩
  exact (hK' ⟨s, u⟩ ⟨hs, hu⟩).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
    (zero_le_one.trans (hshape ⟨s, u⟩ ⟨hs, hu⟩)))

end ThreeSumApsp

end
end

section

/-!
# The (min,+)-product from Negative Triangle: the claim

[VW18, Theorem 4.2] in the form needed for Theorem 21(b).  The three hosts
(finding from deciding, all pairs from finding, the product from all pairs) are composed, and their
time functions are bounded with the two properties of a good running time: T(s)/s is nondecreasing,
and T(s) ≥ s² (1 + log u).

Each host has one bound, up to a constant factor: finding costs O(T(n)) (findTime_dominated: the
side lengths of the search add up to at most 2n, and T(h) ≤ (h/n) T(n)); all pairs cost
O(n² T(⌈n^{1/3}⌉)) (pairsTime_dominated: there are O(n²) rounds, rounds_le); the product costs
O(log u) calls (mpTime_dominated, mpRounds_le).  claim_VW18_Theorem_4_2 puts the three together.
-/

@[expose] public section

/-! ## Good running times -/

namespace ThreeSumApsp.GoodTime

variable {T : ℕ → ℝ → ℝ}

/-- A good running time is at least s². -/
theorem sq_le (hT : GoodTime T) {s : ℕ} (hs : 1 ≤ s) (u : ℝ) : (s : ℝ) ^ 2 ≤ T s u :=
  (le_mul_of_one_le_right (by positivity) (by linarith [logU_pos u])).trans (hT.1 s u hs)

/-- A good running time is at least 1. -/
theorem one_le (hT : GoodTime T) {s : ℕ} (hs : 1 ≤ s) (u : ℝ) : 1 ≤ T s u :=
  (one_le_pow₀ (Nat.one_le_cast.2 hs)).trans (hT.sq_le hs u)

/-- T(h) ≤ h T(s)/s for h ≤ s. -/
theorem le_mul_div (hT : GoodTime T) {h s : ℕ} (hh : 1 ≤ h) (hs : h ≤ s) (u : ℝ) :
    T h u ≤ (h : ℝ) * (T s u / s) := by
  have hdiv := hT.2 u h s hh hs
  rwa [div_le_iff₀ (by exact_mod_cast hh), mul_comm] at hdiv

/-- C T is a good running time for C ≥ 1. -/
theorem const_mul (hT : GoodTime T) {C : ℝ} (hC : 1 ≤ C) : GoodTime fun s u => C * T s u := by
  refine ⟨fun s u hs => (hT.1 s u hs).trans (le_mul_of_one_le_left ?_ hC), fun u s₁ s₂ h₁ h₂ => ?_⟩
  · linarith [hT.one_le hs u]
  · simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left (hT.2 u s₁ s₂ h₁ h₂) (by linarith)

end ThreeSumApsp.GoodTime

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

/-- The least s with s³ ≥ n is ⌈n^{1/3}⌉. -/
theorem cbrtLeast_eq_cbrtCeil (n : ℕ) : cbrtLeast n = ThreeSumApsp.cbrtCeil n := by
  have key : ∀ s : ℕ, (n : ℝ) ^ (1 / 3 : ℝ) ≤ s ↔ n ≤ s ^ 3 := by
    intro s
    have h3 : ((s : ℝ) ^ 3) ^ (1 / 3 : ℝ) = s := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    constructor
    · intro h
      have : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 ≤ (s : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) h 3
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at this
      norm_num at this
      exact_mod_cast this
    · intro h
      rw [← h3]
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (by norm_num)
  apply le_antisymm
  · exact cbrtLeast_le ((key _).1 (Nat.le_ceil _))
  · exact Nat.ceil_le.2 ((key _).2 (le_cbrtLeast_pow n))

namespace MinPlusFromNeg

/-! ## The parameters of a bound -/

/-- What a bound on the time of a host speaks about: a bound T on the time Tn of the solver, and an
instance of size n with a bound U ≤ u on its numbers. -/
structure Run where
  T : ℕ → ℝ → ℝ
  Tn : ℕ → ℕ → ℕ
  n : ℕ
  U : ℕ
  u : ℝ

/-- The solver keeps to its bound, and the instance is valid. -/
structure Run.Valid (p : Run) : Prop where
  solver : ∀ (n U : ℕ) (u : ℝ), 1 ≤ n → 1 ≤ U → (U : ℝ) ≤ u → (p.Tn n U : ℝ) ≤ p.T n u
  n_pos : 1 ≤ p.n
  U_pos : 1 ≤ p.U
  U_le : (p.U : ℝ) ≤ p.u

/-- The run is valid, and the bound on the time of the solver is a good running time. -/
structure Run.Good (p : Run) : Prop extends p.Valid where
  good : GoodTime p.T

/-- The run is valid, and the bound on the time of the solver is at least n². -/
structure Run.Quadratic (p : Run) : Prop extends p.Valid where
  sq_le : ∀ u, (p.n : ℝ) ^ 2 ≤ p.T p.n u

/-- The solver on the instance of the run keeps to its bound. -/
theorem Run.Valid.solver_le {p : Run} (hp : p.Valid) : (p.Tn p.n p.U : ℝ) ≤ p.T p.n p.u :=
  hp.solver _ _ _ hp.n_pos hp.U_pos hp.U_le

/-! ## Finding from deciding -/

/-- The round of the search that goes to the side length n costs O(T(n)):
8 (Tn + 150 n² + 130) ≤ 8 (T + 150 T + 130 T). -/
theorem roundBound_dominated :
    Dominated Run.Good (fun p => (roundBound p.Tn p.n p.U : ℝ)) fun p => p.T p.n p.u :=
  ((((Dominated.of_le fun p hp => hp.solver_le).add
    ((Dominated.of_le fun p hp => hp.good.sq_le hp.n_pos _).const_mul (c := 150) (by norm_num))).add
    (.const 130 fun p hp => hp.good.one_le hp.n_pos _)).const_mul (c := 8) (by norm_num)).congr
    (fun p _ => by simp [roundBound]) fun _ _ => rfl

/-- The rounds of the search cost O(T(n)): T(h) ≤ h (T(n)/n), and the side lengths add up to at most
2n. -/
theorem search_dominated :
    Dominated Run.Good (fun p => (((halvingChain p.n).map fun h => roundBound p.Tn h p.U).sum : ℕ))
      fun p => p.T p.n p.u := by
  obtain ⟨C, hC, hround⟩ := roundBound_dominated
  refine ⟨C * 2, by positivity, fun p hp => ?_⟩
  have hn : (0 : ℝ) < p.n := by exact_mod_cast hp.n_pos
  have hτ : 0 ≤ p.T p.n p.u := by linarith [hp.good.one_le hp.n_pos p.u]
  calc ((((halvingChain p.n).map fun h => roundBound p.Tn h p.U).sum : ℕ) : ℝ)
      = ((halvingChain p.n).map fun h => (roundBound p.Tn h p.U : ℝ)).sum := by
        rw [Nat.cast_list_sum, List.map_map]
        rfl
    _ ≤ ((halvingChain p.n).map fun h : ℕ => (h : ℝ) * (C * (p.T p.n p.u / p.n))).sum := by
        refine List.sum_le_sum fun h hh => ?_
        obtain ⟨hpos, hlt⟩ := bounds_of_mem_halvingChain hh
        calc (roundBound p.Tn h p.U : ℝ) ≤ C * p.T h p.u :=
              hround { p with n := h } { hp with n_pos := hpos }
          _ ≤ C * ((h : ℝ) * (p.T p.n p.u / p.n)) :=
              mul_le_mul_of_nonneg_left (hp.good.le_mul_div hpos hlt.le p.u) hC
          _ = (h : ℝ) * (C * (p.T p.n p.u / p.n)) := by ring
    _ = ((halvingChain p.n).sum : ℕ) * (C * (p.T p.n p.u / p.n)) := by
        rw [List.sum_map_mul_right, Nat.cast_list_sum]
    _ ≤ (2 * p.n : ℕ) * (C * (p.T p.n p.u / p.n)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast sum_halvingChain_le p.n) (by positivity)
    _ = C * 2 * p.T p.n p.u := by
        push_cast
        field_simp

/-- **Finding from deciding**: the time grows by a constant factor only. -/
theorem findTime_dominated :
    Dominated Run.Good (fun p => (findTime p.Tn p.n p.U : ℝ)) fun p => p.T p.n p.u := by
  refine (((Dominated.const 40 fun p hp => hp.good.one_le hp.n_pos _).add
    (.of_le fun p hp => hp.solver_le)).add search_dominated).congr (fun p _ => ?_) fun _ _ => rfl
  simp only [findTime]
  push_cast
  rfl

/-! ## All pairs from finding -/

/-- The number of rounds of "all pairs" is at most 9n². -/
theorem rounds_le {n : ℕ} (hn : 1 ≤ n) : blockCount n (cbrtLeast n) ^ 3 + n ^ 2 ≤ 9 * n ^ 2 := by
  have hcube : n ≤ cbrtLeast n ^ 3 := le_cbrtLeast_pow n
  have hblocks : blockCount n (cbrtLeast n) * cbrtLeast n ≤ 2 * n := by
    have := blockCount_mul_lt (n := n) (one_le_cbrtLeast hn)
    have := cbrtLeast_le_self n
    omega
  generalize cbrtLeast n = s at *
  generalize blockCount n s = p at *
  -- p³ n ≤ p³ s³ = (p s)³ ≤ (2n)³
  have hmul : p ^ 3 * n ≤ 8 * n ^ 2 * n :=
    calc p ^ 3 * n ≤ p ^ 3 * s ^ 3 := Nat.mul_le_mul_left _ hcube
      _ = (p * s) ^ 3 := by ring
      _ ≤ (2 * n) ^ 3 := Nat.pow_le_pow_left hblocks 3
      _ = 8 * n ^ 2 * n := by ring
  have := Nat.le_of_mul_le_mul_right hmul hn
  omega

/-- **All pairs from finding**: O(n²) questions at the size ⌈n^{1/3}⌉. -/
theorem pairsTime_dominated :
    Dominated Run.Good (fun p => (pairsTime p.Tn p.n p.U : ℝ))
      fun p => (p.n : ℝ) ^ 2 * p.T (cbrtCeil p.n) (3 * p.u) := by
  have hs : ∀ p : Run, p.Good → 1 ≤ cbrtLeast p.n := fun p hp => one_le_cbrtLeast hp.n_pos
  -- powers of n and of T(s), where s = ⌈n^{1/3}⌉
  let s : Scale Run (Fin 2) := .ofBases Run.Good
    ![fun p => p.n, fun p => p.T (cbrtLeast p.n) (3 * p.u)] fun i p hp => by
      fin_cases i
      exacts [Nat.one_le_cast.2 hp.n_pos, hp.good.one_le (hs p hp) _]
  have hn : s.SoftO (fun p => p.n) _ := .of_le_base 0 fun _ _ => le_rfl
  -- One round costs O(T(s)).
  have hsq : s.SoftO (fun p => cbrtLeast p.n ^ 2) _ :=
    .of_le_base 1 fun p hp => by exact_mod_cast hp.good.sq_le (hs p hp) (3 * p.u)
  have hsolver : s.SoftO (fun p => p.Tn (cbrtLeast p.n) (2 * p.U + 1)) _ :=
    .of_le_base 1 fun p hp => hp.solver _ _ _ (hs p hp) (by omega) (by
      have hU : (1 : ℝ) ≤ p.U := by exact_mod_cast hp.U_pos
      push_cast
      linarith [hp.U_le])
  -- There are O(n²) rounds.
  have hrounds : s.SoftO (fun p => blockCount p.n (cbrtLeast p.n) ^ 3 + p.n ^ 2) ![2, 0] :=
    (by growth [hn] : s.SoftO (fun p => 9 * p.n ^ 2) ![2, 0]).of_le fun p hp => rounds_le hp.n_pos
  have htime : s.SoftO (fun p => pairsTime p.Tn p.n p.U) ![2, 1] := by
    unfold pairsTime
    growth [hrounds, hn, hsq, hsolver]
  refine (htime.dominated fun _ _ => rfl).congr (fun _ _ => rfl) fun p _ => ?_
  rw [← cbrtLeast_eq_cbrtCeil]
  simp [Scale.mon, s, Scale.ofBases, Fin.prod_univ_two]

/-! ## The product from all pairs -/

/-- The number of rounds of the search is O(log u). -/
theorem mpRounds_le {U : ℕ} (hU : 1 ≤ U) {u : ℝ} (hu : (U : ℝ) ≤ u) :
    (mpRounds U : ℝ) ≤ 8 * logU u := by
  have hU' : (1 : ℝ) ≤ U := by exact_mod_cast hU
  have hhalf := Real.one_half_lt_log_two
  have hpow : 2 ^ Nat.log 2 (4 * U) ≤ 4 * U := Nat.pow_log_le_self 2 (by omega)
  -- ⌊log₂ 4U⌋ log 2 ≤ log 4U = 2 log 2 + log U
  have hlog : (Nat.log 2 (4 * U) : ℝ) * Real.log 2 ≤ Real.log (4 * U) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hpow)
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_four] at hlog
  have hUu : Real.log U ≤ logU u := (Real.log_le_log (by positivity) hu).trans
    (log_le_logU (by linarith))
  have h2u := log_two_le_logU u
  have hleft : (Nat.log 2 (4 * U) : ℝ) * (1 / 2) ≤ (Nat.log 2 (4 * U) : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hhalf.le (Nat.cast_nonneg _)
  simp only [mpRounds]
  push_cast
  -- ⌊log₂ 4U⌋ / 2 ≤ 3 logU u, and 1 ≤ 2 logU u
  linarith

/-- **The product from all pairs**: O(log u) calls, if a call takes at least n² steps. -/
theorem mpTime_dominated :
    Dominated Run.Quadratic (fun p => (mpTime p.Tn p.n p.U : ℝ))
      fun p => p.T p.n (6 * p.u) * logU p.u := by
  -- powers of T(n) and of 2 log u, which is at least 1
  let s : Scale Run (Fin 2) := .ofBases Run.Quadratic
    ![fun p => p.T p.n (6 * p.u), fun p => 2 * logU p.u] fun i p hp => by
      fin_cases i
      · exact (one_le_pow₀ (Nat.one_le_cast.2 hp.n_pos)).trans (hp.sq_le _)
      · change 1 ≤ 2 * logU p.u
        linarith [log_two_le_logU p.u, Real.one_half_lt_log_two]
  -- A round, and the steps before the rounds, cost O(T(n)).
  have hsq : s.SoftO (fun p => p.n * p.n) _ :=
    .of_le_base 0 fun p hp => by exact_mod_cast (sq (p.n : ℝ)).ge.trans (hp.sq_le (6 * p.u))
  have hsolver : s.SoftO (fun p => p.Tn p.n (6 * p.U)) _ :=
    .of_le_base 0 fun p hp => hp.solver p.n (6 * p.U) (6 * p.u) hp.n_pos
      (by have := hp.U_pos; omega) (by push_cast; linarith [hp.U_le])
  have hrounds : s.SoftO (fun p => mpRounds p.U) _ :=
    .of_dominated_base 1 <| .of_le_const_mul (C := 4) (by norm_num) fun p hp => by
      change _ ≤ 4 * (2 * logU p.u)
      linarith [mpRounds_le hp.U_pos hp.U_le]
  have htime : s.SoftO (fun p => mpTime p.Tn p.n p.U) ![1, 1] := by
    unfold mpTime
    growth [hsq, hsolver, hrounds]
  refine (htime.dominated fun _ _ => rfl).trans (.of_le_const_mul (C := 2) (by norm_num)
    fun p _ => le_of_eq ?_)
  simp [Scale.mon, s, Scale.ofBases, Fin.prod_univ_two]
  ring

end MinPlusFromNeg

open MinPlusFromNeg in
/-- **[VW18, Theorem 4.2]: the (min,+)-product from Negative Triangle.** -/
theorem claim_VW18_Theorem_4_2 : Claim.VW18_Theorem_4_2 lightModel := by
  obtain ⟨C₁, hC₁, hfind⟩ := findTime_dominated
  obtain ⟨C₂, hC₂, hpairs⟩ := pairsTime_dominated
  obtain ⟨C₃, hC₃, hmp⟩ := mpTime_dominated
  refine ⟨18, C₃ * ((C₂ + 1) * (C₁ + 1)), by norm_num, by positivity, fun T hT hneg => ?_⟩
  -- Finding, in time (C₁ + 1) T(n), which is a good running time again.
  have hgood := hT.const_mul (le_add_of_nonneg_left hC₁ : 1 ≤ C₁ + 1)
  have hone : ∀ (n : ℕ) (u : ℝ), 1 ≤ n → 1 ≤ (C₁ + 1) * T (cbrtCeil n) u := fun n u hn =>
    hgood.one_le (one_le_cbrtCeil hn) u
  have hfindSolved : SolvedIn findTask fun n u => (C₁ + 1) * T n u :=
    isHost_find.solvedIn hneg fun Tn hTn n U u hn hU hu =>
      (hfind ⟨T, Tn, n, U, u⟩ ⟨⟨hTn, hn, hU, hu⟩, hT⟩).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by linarith [hT.one_le hn u]))
  -- All pairs.
  have hpairsSolved : SolvedIn pairsTask fun n u =>
      (C₂ + 1) * ((n : ℝ) ^ 2 * ((C₁ + 1) * T (cbrtCeil n) (3 * u))) :=
    isHost_pairs.solvedIn hfindSolved fun Tn hTn n U u hn hU hu =>
      (hpairs ⟨_, Tn, n, U, u⟩ ⟨⟨hTn, hn, hU, hu⟩, hgood⟩).trans (mul_le_mul_of_nonneg_right
        (by linarith) (mul_nonneg (by positivity) (by linarith [hone n (3 * u) hn])))
  -- The product: a call for all pairs takes at least n² steps.
  have hmpSolved : SolvedIn mpTask fun n u =>
      C₃ * ((C₂ + 1) * ((n : ℝ) ^ 2 * ((C₁ + 1) * T (cbrtCeil n) (3 * (6 * u)))) * logU u) := by
    refine isHost_mp.solvedIn hpairsSolved fun Tn hTn n U u hn hU hu =>
      hmp ⟨_, Tn, n, U, u⟩ ⟨⟨hTn, hn, hU, hu⟩, fun u' => ?_⟩
    calc (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * ((C₁ + 1) * T (cbrtCeil n) (3 * u')) :=
          le_mul_of_one_le_right (by positivity) (hone n _ hn)
      _ ≤ _ := le_mul_of_one_le_left
          (mul_nonneg (by positivity) (by linarith [hone n (3 * u') hn])) (by linarith)
  refine ⟨_, hmpSolved, fun n U _ _ => le_of_eq ?_⟩
  rw [show 3 * (6 * U) = 18 * U by ring]
  ring

end Light.Sec3

end
end

section

/-!
# The claim [VW13, Theorem 3.3] in the light language

The arithmetic that turns the time function of the host (`ntTime`, `isHost_nt`) into the bound
C · T(s, 6U) · log U of the claim. The host's own work, O(n² log U), is at most the time of the
solver, because a good time is at least n².
-/

public section

namespace Light.Sec3

open ThreeSumApsp

/-- The number of levels is O(log U). -/
theorem ntLevels_le {U : ℕ} (hU : 1 ≤ U) {u : ℝ} (hu : (U : ℝ) ≤ u) :
    (ntLevels U : ℝ) ≤ 10 * logU u := by
  have hshift : Nat.log 2 (6 * U) ≤ Nat.log 2 U + 3 := by
    calc Nat.log 2 (6 * U) ≤ Nat.log 2 (U * 2 * 2 * 2) := Nat.log_mono_right (by omega)
      _ = Nat.log 2 U + 3 := by
        rw [Nat.log_mul_base (by norm_num) (by omega), Nat.log_mul_base (by norm_num) (by omega),
          Nat.log_mul_base (by norm_num) (by omega)]
  have hfloor : (Nat.log 2 U : ℝ) ≤ Real.logb (2 : ℕ) U := Real.natLog_le_logb U 2
  have hU' : (1 : ℝ) ≤ U := by exact_mod_cast hU
  have hmono : Real.log U ≤ logU u :=
    (Real.log_le_log (by linarith) hu).trans (log_le_logU (by linarith))
  have hhalf := Real.one_half_lt_log_two
  have hbase : Real.logb (2 : ℕ) U ≤ 2 * Real.log U := by
    have hlog0 : 0 ≤ Real.log U := Real.log_nonneg hU'
    rw [Real.logb, Nat.cast_ofNat, div_le_iff₀ (by linarith)]
    nlinarith
  have htwo := log_two_le_logU u
  have hlevels : (ntLevels U : ℝ) ≤ (Nat.log 2 U : ℝ) + 4 := by
    unfold ntLevels
    exact_mod_cast (by omega : Nat.log 2 (6 * U) + 1 ≤ Nat.log 2 U + 4)
  -- `log₂ U + 4 ≤ 2 log U + 8 log 2 ≤ 10 log u`
  linarith

/-- [VW13, Theorem 3.3] for programs of the light language: Negative Triangle from Exact Triangle,
with c = 6. -/
theorem claim_VW13_Theorem_3_3 : Claim.VW13_Theorem_3_3 lightModel := by
  refine ⟨6, 4880, by norm_num, by norm_num, fun T hT hs =>
    isHost_nt.solvedIn hs fun Tn hTn n U u hn hU hu => ?_⟩
  have hτ : (Tn n (6 * U) : ℝ) ≤ T n (6 * u) :=
    hTn n (6 * U) (6 * u) hn (by omega) (by push_cast; linarith)
  have hg := hT.1 n (6 * u) hn
  have hl := logU_pos (6 * u)
  have hlu := logU_pos u
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hN1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hN : (n : ℝ) ^ 2 ≤ T n (6 * u) := by nlinarith
  have hL := ntLevels_le hU hu
  have hL1 : (1 : ℝ) ≤ ntLevels U := by
    unfold ntLevels
    exact_mod_cast Nat.le_add_left 1 _
  generalize T n (6 * u) = τ at *
  unfold ntTime
  push_cast
  generalize (ntLevels U : ℝ) = L at *
  generalize (Tn n (6 * U) : ℝ) = t at *
  have hτ0 : 0 ≤ τ := by linarith
  have hround : 154 * ((n : ℝ) * n) + 92 + 2 * t ≤ 248 * τ := by nlinarith
  calc 120 * ((n : ℝ) * n) + 120 + L * (154 * ((n : ℝ) * n) + 92 + 2 * t)
      ≤ 240 * τ + L * (248 * τ) := by
        have := mul_le_mul_of_nonneg_left hround (by linarith : (0 : ℝ) ≤ L)
        nlinarith
    _ ≤ 488 * (L * τ) := by nlinarith
    _ ≤ 488 * (10 * logU u * τ) := by
        have := mul_le_mul_of_nonneg_right hL hτ0
        linarith
    _ = 4880 * (τ * logU u) := by ring

end Light.Sec3

end
end

section

/-!
# Running-time claims of Section 3.4: Theorems 21 and 22

All lemmas are about an arbitrary interpretation `M : DetTimeModel` of "is solved in time T".  They
are deductions between running-time sentences: those of the paper for Theorem 22, and for
Theorem 21, which the paper cites, those of the route taken here.

* Theorem 21(a) from two reductions, [CH20, Theorem 5.1] followed by [VW13, Theorem 4.3]:
  `Theorem21a.of_CH20_VW13`.  The sizes, numbers of instances and extra times compose
  by the rules for `n^{a+o(1)}`.
* Theorem 21(b) for the (min,+)-product from [VW13, Theorem 3.3] and [VW18, Theorem 4.2]:
  `Theorem21b.minPlus_of_VW13_VW18`.  The time of the first reduction is again a good
  time (`GoodTime.mul_logU`), and `log (cU) = O(log U)` (`dominated_logU_mul`).
* Theorem 21(b) for APSP by repeated squaring: `Theorem21b.apsp_of_minPlus`, whose
  arithmetic is `dominated_repeatedSquaring`.
* "Plug Theorem 19 into Theorem 21": `threeSum_of_uniform_theorem_21a`,
  `minPlus_of_uniform_theorem_21b`, `apsp_of_uniform_theorem_21b`.
* Theorem 22: the roundings such as `n^{2-1/1296+o(1)} ≤ O(n^{1.99923})`
  (`Claim.SolvedAlongPow.mono`).
-/

@[expose] public section

namespace ThreeSumApsp

/-! ## Theorem 21(a) -/

/-- Theorem 21(a) from two reductions: [CH20, Theorem 5.1] followed by [VW13, Theorem 4.3]. -/
theorem Theorem21a.of_CH20_VW13 (M : DetTimeModel) (hCH : Claim.CH20_Theorem_5_1 M)
    (hVW : Claim.VW13_Theorem_4_3 M) : Claim.Theorem_21a M := by
  obtain ⟨c, E₂, Num₂, size₂, hc, hE₂, hNum₂, hsize₂, hsize₂_pos, hVW⟩ := hVW
  intro κ hκ
  obtain ⟨E₁, Num₁, mag₁, N, c', κ', hE₁, hNum₁, hN, hpos, hCH⟩ := hCH κ hκ
  have hN' := hN.isPowLittleO
  have hwords : IsPowLittleO (fun n : ℕ => 1 + logU (mag₁ n)) 0 :=
    ((isPowPolylog_const 1).add (isPowPolylog_logU_of_le fun n hn => (hpos n hn).2)).isPowLittleO
  refine ⟨fun n => E₁ n + Num₁ n * (E₂ (N n) * (1 + logU (mag₁ n))), fun n => Num₁ n * Num₂ (N n),
    fun n => c * mag₁ n, fun n => size₂ (N n), c * c', κ', ?_, ?_, ?_, fun n hn => ?_,
    fun T hT => ?_⟩
  · -- the extra time: `Õ(n^{3/2}) + Õ(1) · N^{3/2+o(1)} · Õ(1)`
    exact hE₁.isPowLittleO.add ((hNum₁.isPowLittleO.mul
      ((hE₂.comp hN' (by norm_num) (by norm_num)).mul hwords)).mono (by norm_num))
  · -- the number of instances: `Õ(1) · O(N^{1/2})`
    exact (hNum₁.isPowLittleO.mul
      (hNum₂.isPowLittleO.comp hN' (by norm_num) (by norm_num))).mono (by norm_num)
  · -- their size: `O(N^{1/2})`
    exact (hsize₂.isPowLittleO.comp hN' (by norm_num) (by norm_num)).mono (by norm_num)
  · obtain ⟨hN1, hmag1, hmag⟩ := hpos n hn
    refine ⟨hsize₂_pos _ hN1, one_le_mul_of_one_le_of_one_le hc hmag1, ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hmag (zero_le_one.trans hc)
  · obtain ⟨T', hT', hb⟩ := hCH _ (hVW T hT)
    exact ⟨T', hT', fun n hn => (hb n hn).trans (le_of_eq (by ring))⟩

/-! ## Theorem 21(b): the (min,+)-product -/

/-- A good time is at least `1 + log u`. -/
theorem GoodTime.one_add_logU_le {T : ℕ → ℝ → ℝ} (hT : GoodTime T) {s : ℕ} (hs : 1 ≤ s) (u : ℝ) :
    1 + logU u ≤ T s u :=
  (le_mul_of_one_le_left (zero_le_one.trans (one_le_one_add_logU u))
    (one_le_pow₀ (Nat.one_le_cast.2 hs))).trans (hT.1 s u hs)

/-- A good time is nonnegative. -/
theorem GoodTime.nonneg {T : ℕ → ℝ → ℝ} (hT : GoodTime T) {s : ℕ} (hs : 1 ≤ s) (u : ℝ) :
    0 ≤ T s u :=
  (zero_le_one.trans (one_le_one_add_logU u)).trans (hT.one_add_logU_le hs u)

/-- The time `C T(s) log U` that [VW13, Theorem 3.3] gives for Negative Triangle is again a good
time. -/
theorem GoodTime.mul_logU {T : ℕ → ℝ → ℝ} (hT : GoodTime T) {c C : ℝ} (hc : 1 ≤ c) (hC : 2 ≤ C) :
    GoodTime fun s U => C * (T s (c * U) * logU U) := by
  refine ⟨fun s u hs => ?_, fun u s₁ s₂ hs₁ hs => ?_⟩
  · have hT0 := hT.nonneg hs (c * u)
    have hhalf : 1 / 2 ≤ logU u := Real.one_half_lt_log_two.le.trans (log_two_le_logU u)
    calc (s : ℝ) ^ 2 * (1 + logU u) ≤ (s : ℝ) ^ 2 * (1 + logU (c * u)) := by
          gcongr
          exact logU_le_logU_mul hc u
      _ ≤ T s (c * u) := hT.1 s _ hs
      _ = 2 * (T s (c * u) * (1 / 2)) := by ring
      _ ≤ C * (T s (c * u) * logU u) := by gcongr
  · calc C * (T s₁ (c * u) * logU u) / s₁ = C * logU u * (T s₁ (c * u) / s₁) := by ring
      _ ≤ C * logU u * (T s₂ (c * u) / s₂) :=
          mul_le_mul_of_nonneg_left (hT.2 (c * u) s₁ s₂ hs₁ hs)
            (mul_nonneg (zero_le_two.trans hC) (logU_pos u).le)
      _ = C * (T s₂ (c * u) * logU u) / s₂ := by ring

/-- Theorem 21(b), (min,+)-product, from two reductions: [VW13, Theorem 3.3] followed by
[VW18, Theorem 4.2]. -/
theorem Theorem21b.minPlus_of_VW13_VW18 (M : DetTimeModel)
    (h33 : Claim.VW13_Theorem_3_3 M) (h42 : Claim.VW18_Theorem_4_2 M) :
    Claim.Theorem_21b_minPlus M := by
  obtain ⟨c₁, C₁, hc₁, hC₁, h33⟩ := h33
  obtain ⟨c₂, C₂, hc₂, hC₂, h42⟩ := h42
  obtain ⟨B, hB0, hB⟩ := dominated_logU_mul hc₂
  refine ⟨c₁ * c₂, C₂ * (C₁ * B), one_le_mul_of_one_le_of_one_le hc₁ hc₂, fun T hT hex => ?_⟩
  obtain ⟨T'', hT'', hb⟩ := h42 _ (hT.mul_logU hc₁ hC₁) (h33 T hT hex)
  refine ⟨T'', hT'', fun n U hn hU => ?_⟩
  have hT0 := hT.nonneg (one_le_cbrtCeil hn) (c₁ * (c₂ * U))
  have hC₁0 : 0 ≤ C₁ := zero_le_two.trans hC₁
  have hlogU := (logU_pos U).le
  have hlogcU := (logU_pos (c₂ * U)).le
  calc T'' n U
      ≤ C₂ * ((n : ℝ) ^ 2 * (C₁ * (T (cbrtCeil n) (c₁ * (c₂ * U)) * logU (c₂ * U))) * logU U) :=
        hb n U hn hU
    _ ≤ C₂ * ((n : ℝ) ^ 2 * (C₁ * (T (cbrtCeil n) (c₁ * (c₂ * U)) * (B * logU U))) * logU U) := by
        gcongr
        exact hB U trivial
    _ = C₂ * (C₁ * B) * ((n : ℝ) ^ 2 * T (cbrtCeil n) (c₁ * c₂ * U) * logU U ^ 2) := by
        rw [mul_assoc c₁ c₂ U]
        ring

/-! ## Theorem 21(b): APSP -/

/-- The quantities in the arithmetic of repeated squaring. -/
private structure Squaring where
  /-- The number of vertices. -/
  n : ℕ
  /-- Stands for the time `T(⌈n^{1/3}⌉)`. -/
  V : ℝ
  /-- Stands for `log U`, where `U` bounds the entries. -/
  W : ℝ

/-- The arithmetic of repeated squaring:
`(⌈log₂ n⌉ + 1) (C n² V W² + C₀ n² (1 + W)) = O(n² V log³ n)`, if `0 ≤ W ≤ B log n` and
`V ≥ 1 + W`. -/
private theorem dominated_repeatedSquaring (C C₀ : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    Dominated (fun p : Squaring => 2 ≤ p.n ∧ 0 ≤ p.W ∧ p.W ≤ B * Real.log p.n ∧ 1 + p.W ≤ p.V)
      (fun p => ((Nat.clog 2 p.n : ℝ) + 1) *
        (C * ((p.n : ℝ) ^ 2 * p.V * p.W ^ 2) + C₀ * ((p.n : ℝ) ^ 2 * (1 + p.W))))
      fun p => (p.n : ℝ) ^ 2 * p.V * Real.log p.n ^ 3 := by
  set dom : Squaring → Prop := fun p =>
    2 ≤ p.n ∧ 0 ≤ p.W ∧ p.W ≤ B * Real.log p.n ∧ 1 + p.W ≤ p.V
  have hV0 : ∀ p, dom p → 0 ≤ (p.n : ℝ) ^ 2 * p.V := fun p ⟨_, hW0, _, hV⟩ =>
    mul_nonneg (by positivity) ((add_nonneg zero_le_one hW0).trans hV)
  have hrounds : Dominated dom (fun p => (Nat.clog 2 p.n : ℝ) + 1) fun p => Real.log p.n :=
    (dominated_clog_add_one_log 2).comp Squaring.n fun _ hp => hp.1
  have hW : Dominated dom Squaring.W fun p => Real.log p.n :=
    .of_le_const_mul hB fun _ hp => hp.2.2.1
  have hone : Dominated dom (fun _ => (1 : ℝ)) fun p => Real.log p.n ^ 2 :=
    .of_le_const_mul (C := 4) (by norm_num) fun p hp => by
      nlinarith [Real.one_half_le_log_of_two_le (Nat.ofNat_le_cast.2 hp.1 : (2 : ℝ) ≤ p.n)]
  -- one product: `C n² V W² = O(n² V log² n)`
  have hproduct : Dominated dom (fun p => C * ((p.n : ℝ) ^ 2 * p.V * p.W ^ 2))
      fun p => (p.n : ℝ) ^ 2 * p.V * Real.log p.n ^ 2 :=
    ((hW.pow (fun _ hp => hp.2.1) 2).mul_left hV0).const_mul_of_nonneg C fun p hp =>
      mul_nonneg (hV0 p hp) (by positivity)
  -- writing a matrix: `C₀ n² (1 + W) ≤ C₀ n² V = O(n² V log² n)`
  have hwrite : Dominated dom (fun p => C₀ * ((p.n : ℝ) ^ 2 * (1 + p.W)))
      fun p => (p.n : ℝ) ^ 2 * p.V * Real.log p.n ^ 2 :=
    (((hone.mul_left hV0).congr (fun _ _ => mul_one _) fun _ _ => rfl).mono_left fun p hp =>
      mul_le_mul_of_nonneg_left hp.2.2.2 (by positivity)).const_mul_of_nonneg C₀ fun p hp =>
        mul_nonneg (by positivity) (add_nonneg zero_le_one hp.2.1)
  -- `⌈log₂ n⌉ + 1 = O(log n)` rounds
  exact (((hproduct.add hwrite).mul_left fun p _ => by positivity).trans
    (hrounds.mul_right fun p hp => mul_nonneg (hV0 p hp) (by positivity))).congr
      (fun _ _ => rfl) fun _ _ => by ring

/-- Theorem 21(b), APSP: repeated squaring on top of the
(min,+)-product. -/
theorem Theorem21b.apsp_of_minPlus (M : DetTimeModel) (h21 : Claim.Theorem_21b_minPlus M)
    (hsq : Claim.ApspFromMinPlus M) : Claim.Theorem_21b_apsp M := by
  obtain ⟨c, C, hc, h21⟩ := h21
  obtain ⟨ca, C₀, hca, hsq⟩ := hsq
  intro κ hκ
  obtain ⟨B, hB0, hB⟩ := dominated_logU_mul_rpow hca (by linarith : 0 ≤ κ + 1)
  obtain ⟨K, -, hK⟩ := dominated_repeatedSquaring C C₀ hB0
  refine ⟨c * ca, K, one_le_mul_of_one_le_of_one_le hc hca, fun T hT hex => ?_⟩
  obtain ⟨T', hT', hb⟩ := h21 T hT hex
  refine ⟨_, hsq T' hT', fun n hn => ?_⟩
  have hn1 : 1 ≤ n := one_le_two.trans hn
  have hpow : (n : ℝ) * (n : ℝ) ^ κ = (n : ℝ) ^ (κ + 1) := by
    rw [Real.rpow_add_one (Nat.cast_pos.2 hn1).ne', mul_comm]
  -- the finite entries are at most n^{κ+1} in absolute value
  have hproduct := hb n (ca * (n : ℝ) ^ (κ + 1)) hn1 (one_le_mul_of_one_le_of_one_le hca
    (Real.one_le_rpow (Nat.one_le_cast.2 hn1) (by linarith)))
  have hV : 1 + logU (ca * (n : ℝ) ^ (κ + 1)) ≤ T (cbrtCeil n) (c * (ca * (n : ℝ) ^ (κ + 1))) :=
    (add_le_add_right (logU_le_logU_mul hc _) 1).trans
      (hT.one_add_logU_le (one_le_cbrtCeil hn1) _)
  have htotal := hK ⟨n, T (cbrtCeil n) (c * (ca * (n : ℝ) ^ (κ + 1))), _⟩
    ⟨hn, (logU_pos _).le, hB n hn, hV⟩
  rw [hpow, mul_assoc c ca]
  exact (mul_le_mul_of_nonneg_left (add_le_add_left hproduct _) (by positivity)).trans htotal

/-! ## "Plug Theorem 19 into Theorem 21"

The time of Theorem 19 is `uniformTime K δ e s u = K s^{3-δ} (log s + 1)^e (1 + log u)²`.
Theorem 21 evaluates it at sizes `s(n)` and bounds `u(n) ≤ c n^κ` on the numbers, and multiplies it
by powers of `n` and logarithms.  So each bound is a product of functions of known classes. -/

/-- The running time `K s^{3-δ} (log s + 1)^e (1 + log u)²` satisfies the requirements of
Theorem 21(b) as rendered by `GoodTime`: it is at least `s² (1 + log u)`, and divided by `s` it is
nondecreasing in `s` ("for which T(s)/s is nondecreasing"). -/
theorem goodTime_uniformTime {K δ : ℝ} (e : ℕ) (hK : 1 ≤ K) (hδ1 : δ ≤ 1) :
    GoodTime (uniformTime K δ e) := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  refine ⟨fun s u hs => ?_, fun u s₁ s₂ hs₁ hs => ?_⟩
  · have hs1 : (1 : ℝ) ≤ s := Nat.one_le_cast.2 hs
    have hwords := one_le_one_add_logU u
    have hpow : (s : ℝ) ^ 2 ≤ (s : ℝ) ^ (3 - δ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hs1 (by push_cast; linarith)
    have hlog := one_le_log_add_one_pow s e
    calc (s : ℝ) ^ 2 * (1 + logU u) = 1 * ((s : ℝ) ^ 2 * 1 * (1 + logU u) ^ 1) := by ring
      _ ≤ K * ((s : ℝ) ^ (3 - δ) * (Real.log s + 1) ^ e * (1 + logU u) ^ 2) := by
          gcongr
          norm_num
  · -- `T(s)/s = K s^{2-δ} (log s + 1)^e (1 + log u)²`, and every factor is nondecreasing
    have hdiv : ∀ s : ℕ, 1 ≤ s → uniformTime K δ e s u / s
        = K * ((s : ℝ) ^ (2 - δ) * (Real.log s + 1) ^ e * (1 + logU u) ^ 2) := fun s hs => by
      have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 hs)
      rw [uniformTime, show 3 - δ = 2 - δ + 1 by ring, Real.rpow_add_one hs0]
      field_simp
    have hs₁' : (0 : ℝ) < s₁ := Nat.cast_pos.2 hs₁
    have hlog : 0 ≤ Real.log s₁ + 1 := add_nonneg (Real.log_natCast_nonneg s₁) zero_le_one
    rw [hdiv _ hs₁, hdiv _ (hs₁.trans hs)]
    gcongr
    linarith

/-- The time of Theorem 19 on `⌈n^{1/3}⌉` vertices per part, with weights up to `c n^κ`, is
`Õ(n^{1-δ/3})`. -/
theorem isPowPolylog_uniformTime_cbrtCeil (K : ℝ) {δ : ℝ} (e : ℕ) (hδ : δ ≤ 3) {c κ : ℝ}
    (hc : 1 ≤ c) (hκ : 0 ≤ κ) :
    IsPowPolylog (fun n : ℕ => uniformTime K δ e (cbrtCeil n) (c * (n : ℝ) ^ κ)) (1 - δ / 3) := by
  have hsize := (isPowPolylog_rpow_mul_log_add_one_pow (3 - δ) e).comp
    (isBigOPow_ceil_rpow (μ := 1 / 3) (by norm_num)) (by linarith) (by norm_num)
  have hwords := ((isPowPolylog_const 1).add (isPowPolylog_logU_mul_rpow hc hκ)).pow 2
  exact ((hsize.mul hwords).const_mul K).mono (le_of_eq (by push_cast; ring))

/-- "Plug Theorem 19 into Theorem 21", 3SUM, in general form: with exponent `3 - δ` for Exact
Triangle the time for 3SUM is `n^{2-δ/2+o(1)}`. -/
theorem threeSum_of_uniform_theorem_21a (M : DetTimeModel) {δ : ℝ} (e : ℕ) (hδ1 : δ ≤ 1)
    (hu : Claim.ExactTriangleUniform M δ e) (h21 : Claim.Theorem_21a M) :
    Claim.ThreeSumInLittleO M (2 - δ / 2) := by
  obtain ⟨K, -, hex⟩ := hu
  intro κ hκ
  obtain ⟨E, Num, mag, size, c', κ', hE, hNum, hsize, hpos, h⟩ := h21 κ hκ
  obtain ⟨T', hT', hb⟩ := h _ hex
  have hsizes := (isPowPolylog_rpow_mul_log_add_one_pow (3 - δ) e).isPowLittleO.comp hsize
    (by linarith) (by norm_num)
  have hwords := (((isPowPolylog_const 1).add
    (isPowPolylog_logU_of_le fun n hn => (hpos n hn).2)).pow 2).isPowLittleO
  have htotal : IsPowLittleO (fun n => E n + Num n * uniformTime K δ e (size n) (mag n))
      (2 - δ / 2) :=
    (hE.mono (by linarith)).add
      ((hNum.mul ((hsizes.mul hwords).const_mul K)).mono (le_of_eq (by push_cast; ring)))
  exact ⟨T', hT', htotal.upperPowLittleO.mono_left (Filter.eventually_atTop.2 ⟨1, hb⟩)⟩

/-- "Plug Theorem 19 into Theorem 21", (min,+)-product, in general form: with exponent `3 - δ` for
Exact Triangle the time is `O(n^{3-δ/3} (log n)^{O(1)})`. -/
theorem minPlus_of_uniform_theorem_21b (M : DetTimeModel) {δ : ℝ} (e : ℕ) (hδ1 : δ ≤ 1)
    (hu : Claim.ExactTriangleUniform M δ e) (h21 : Claim.Theorem_21b_minPlus M) :
    Claim.MinPlusInPolylog M (3 - δ / 3) := by
  obtain ⟨K, hK, hex⟩ := hu
  obtain ⟨c, C, hc, h21⟩ := h21
  intro κ hκ
  obtain ⟨T', hT', hb⟩ := h21 _ (goodTime_uniformTime e hK hδ1) hex
  have hone : ∀ n : ℕ, 1 ≤ n → 1 ≤ (n : ℝ) ^ κ := fun n hn =>
    Real.one_le_rpow (Nat.one_le_cast.2 hn) hκ
  have htotal := ((((isBigOPow_natCast_pow 2).isPowPolylog.mul
    (isPowPolylog_uniformTime_cbrtCeil K (δ := δ) e (by linarith) hc hκ)).mul
    ((isPowPolylog_logU_of_le (c := 1) fun n hn => ⟨hone n hn, (one_mul _).ge⟩).pow 2)).const_mul
    C).mono (b := 3 - δ / 3) (le_of_eq (by push_cast; ring))
  exact ⟨T', hT', htotal.upperPowPolylog.mono_left
    (Filter.eventually_atTop.2 ⟨1, fun n hn => hb n _ hn (hone n hn)⟩)⟩

/-- "Plug Theorem 19 into Theorem 21", APSP, in general form. -/
theorem apsp_of_uniform_theorem_21b (M : DetTimeModel) {δ : ℝ} (e : ℕ) (hδ1 : δ ≤ 1)
    (hu : Claim.ExactTriangleUniform M δ e) (h21 : Claim.Theorem_21b_apsp M) :
    Claim.ApspInPolylog M (3 - δ / 3) := by
  obtain ⟨K, hK, hex⟩ := hu
  intro κ hκ
  obtain ⟨c, C, hc, h21⟩ := h21 κ hκ
  obtain ⟨T', hT', hb⟩ := h21 _ (goodTime_uniformTime e hK hδ1) hex
  have htotal := ((((isBigOPow_natCast_pow 2).isPowPolylog.mul
    (isPowPolylog_uniformTime_cbrtCeil K (δ := δ) e (by linarith) hc (by linarith : 0 ≤ κ + 1))).mul
    (isPowPolylog_log_pow 3)).const_mul C).mono (b := 3 - δ / 3) (le_of_eq (by push_cast; ring))
  exact ⟨T', hT', htotal.upperPowPolylog.mono_left (Filter.eventually_atTop.2 ⟨2, hb⟩)⟩

/-! ## Theorem 22 -/

/-- The roundings of Theorem 22, such as "n^{2-1/1296+o(1)} ≤ O(n^{1.99923})", at the level of
claims: an inclusion between two classes of running times carries over to the claims. -/
theorem Claim.SolvedAlongPow.mono {S : (ℕ → ℝ → ℝ) → Prop} {Cls Cls' : (ℕ → ℝ) → ℝ → Prop}
    {a b : ℝ} (h : Claim.SolvedAlongPow S Cls a) (hCls : ∀ f, Cls f a → Cls' f b) :
    Claim.SolvedAlongPow S Cls' b := fun κ hκ =>
  let ⟨T, hT, hb⟩ := h κ hκ
  ⟨T, hT, hCls _ hb⟩

end ThreeSumApsp

end
end

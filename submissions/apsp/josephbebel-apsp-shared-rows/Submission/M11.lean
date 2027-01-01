module

public import Mathlib.Data.Nat.Size
public import Mathlib.Tactic
public import Submission.M10
public meta import Submission.M3
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/

-- Base copy of `ModA1pNIArith` (ModA* cut): only the declarations the ModSr2Assembly closure uses; `ModA1pNIArith` itself is unchanged.

-- Base copy of `ModA1sPAArith` (ModA* cut): only the declarations the ModSr2Assembly closure uses; `ModA1sPAArith` itself is unchanged.

-- Base copy of `ModA1sKQ` (ModA* cut): only the declarations the ModSr2Assembly closure uses; `ModA1sKQ` itself is unchanged.

-- Base copy of `ModA1sKDot` (ModA* cut): only the declarations the ModSr2Assembly closure uses; `ModA1sKDot` itself is unchanged.

section

/-!
# A pass over an array

`pass c len dst e` is the loop "for c < len: dst[c] := e".  The rule `Ends.pass` says what it does:
if round j computes f j, then the loop writes f 0, …, f (n - 1) to the n cells from dst, changes
nothing else, and takes n (cost of e + 12) + 6 steps.  A routine whose only loop writes cell dst + c
in round c, with the length and dst in local variables, is an instance: its proof only says what
round j reads.
-/

@[expose] public section

namespace Light

variable {lim : Limits} {P : Program} {d : ℕ}

/-- for c < len: dst[c] := e.  The local c is the counter. -/
abbrev pass (c : ℕ) (len dst e : Expr) : Stmt := Stmt.for c len (.store (dst +' v c) e)

variable {μ : ℕ → ℤ} {dst j : ℕ} {f : ℕ → ℤ}

/-- After the pass the n cells hold the list of the values f 0, …, f (n - 1). -/
theorem seg_wrote {n : ℕ} {l : List ℤ} (hl : l.length = n)
    (h : ∀ i (hi : i < l.length), l[i] = f i) : Seg (wrote μ dst f n) dst l := fun i hi => by
  rw [wrote_done (hl ▸ hi), h i hi]

/-- A pass that writes g of the entries of a list leaves the list mapped by g. -/
theorem seg_wrote_map (g : ℤ → ℤ) (L : List ℤ) :
    Seg (wrote μ dst (fun i => g (L.getD i 0)) L.length) dst (L.map g) :=
  seg_wrote (List.length_map g) fun i hi => by
    rw [List.getElem_map, List.getD_eq_getElem _ _ (by simpa using hi)]

/-- **The rule for a pass.**  The locals x and y hold the length n and the address dst.  In round j
the locals are the given ones with j in the counter, and the memory is `wrote μ dst f j`; there the
expression e has to be safe and have the value f j. -/
theorem Ends.pass {c x y n T : ℕ} {e : Expr} {loc : ℕ → ℤ} {Q : State → Prop} (f : ℕ → ℤ)
    (round : ∀ j < n, e.Safe lim ⟨Function.update loc c j, wrote μ dst f j⟩ ∧
      e.val ⟨Function.update loc c j, wrote μ dst f j⟩ = f j)
    (done : Q ⟨Function.update loc c n, wrote μ dst f n⟩)
    (hw : (lim.space : ℤ) ≤ lim.word) (hdst : dst + n ≤ lim.space) (hlen : loc x = n)
    (haddr : loc y = dst) (hx : x ≠ c := by decide) (hy : y ≠ c := by decide)
    (hT : n * (e.cost + 12) + 6 ≤ T := by light_time) :
    Ends lim P d (pass c (v x) (v y) e) ⟨loc, μ⟩ T Q := by
  refine Ends.forMem (fun j μ' => μ' = wrote μ dst f j) n _ wrote_zero.symm
    (fun j μ' hj hμ' => Ends.block ?round le_rfl)
    (fun μ' h => by rw [h]; exact done)
    (fun j μ' _ _ => ⟨trivial, (Function.update_of_ne hx _ _).trans hlen⟩) (by omega)
    (le_trans (le_of_eq (by simp only [Stmt.blockCost, Expr.cost]; ring)) hT)
  -- Round j: dst[j] := e.
  subst hμ'
  obtain ⟨hs, hv⟩ := round j hj
  have qc : Function.update loc c (j : ℤ) c = j := Function.update_self ..
  have qy : Function.update loc c (j : ℤ) y = dst := by rw [Function.update_of_ne hy, haddr]
  refine ⟨⟨?_, hs, ?_⟩, rfl, ?_⟩
  · simp only [Expr.Safe, Expr.val, Op.eval, qc, qy, true_and, abs_le]
    omega
  · simp only [Expr.val, Op.eval, qc, qy, Limits.Addr]
    omega
  · simp only [Stmt.after, Expr.val, Op.eval, qc, qy, hv, toNat_natCast_add_natCast, wrote_succ]

end Light

end
end

section

/-!
# Copying and filling a segment

copy(src, dst, n) copies n cells from src to dst (the two segments do not overlap), within
`copyTime n` steps.  fill(dst, n, x) writes x into n cells from dst, within `fillTime n` steps.
Both change no other cell (`copy_meets`, `fill_meets`).  Each of the two is one pass over the cells
from dst, so `Ends.pass` says what it does, and the proof only says what round i reads.
-/

@[expose] public section

namespace Light

variable {lim : Limits} {P : Program} {d : ℕ}

/-! ## copy -/

namespace Copy

/-- The local variables of copy: the arguments src, dst and n, and the counter. -/
abbrev Src : ℕ := 0
@[inherit_doc Src] abbrev Dst : ℕ := 1
@[inherit_doc Src] abbrev Len : ℕ := 2
@[inherit_doc Src] abbrev Idx : ℕ := 3

end Copy

open Copy in
/-- copy(src, dst, n): for i < n, dst[i] := src[i]. -/
def copyBody : Stmt := pass Idx (v Len) (v Dst) (M (v Src +' v Idx))

/-- The time of copy. -/
@[simp] def copyTime (n : ℕ) : ℕ := 16 * n + 6

/-- **copy(src, dst, n)** copies the n cells from src to dst and changes nothing else. -/
theorem copy_meets {p : ℕ} (hp : P[p]? = some copyBody) {μ : ℕ → ℤ} {src dst n : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hsrc : src + n ≤ lim.space) (hdst : dst + n ≤ lim.space)
    (hsep : Apart src n dst n) :
    Meets lim P p d [(src : ℤ), dst, n] μ (copyTime n) fun _ μ' =>
      (∀ i < n, μ' (dst + i) = μ (src + i)) ∧ SameOutside μ μ' dst n := by
  refine .of_body hp (Ends.pass (fun i => μ (src + i)) (fun i hi => ?_)
    ⟨fun i hi => wrote_done (f := fun i => μ (src + i)) hi, by light_keep⟩ hw hdst rfl rfl
    (hT := by light_time [copyTime]))
  -- Round i reads src[i], which no earlier round has written.
  have hread : wrote μ dst (fun i => μ (src + i)) i (src + i) = μ (src + i) :=
    wrote_rest (by omega)
  light_side [hread]

/-! ## fill -/

namespace Fill

/-- The local variables of fill: the arguments dst, n and x, and the counter. -/
abbrev Dst : ℕ := 0
@[inherit_doc Dst] abbrev Len : ℕ := 1
@[inherit_doc Dst] abbrev Val : ℕ := 2
@[inherit_doc Dst] abbrev Idx : ℕ := 3

end Fill

open Fill in
/-- fill(dst, n, x): for i < n, dst[i] := x. -/
def fillBody : Stmt := pass Idx (v Len) (v Dst) (v Val)

/-- The time of fill. -/
@[simp] def fillTime (n : ℕ) : ℕ := 13 * n + 6

/-- **fill(dst, n, x)** writes x into the n cells from dst and changes nothing else. -/
theorem fill_meets {p : ℕ} (hp : P[p]? = some fillBody) {μ : ℕ → ℤ} {dst n : ℕ} {x : ℤ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hdst : dst + n ≤ lim.space) :
    Meets lim P p d [(dst : ℤ), n, x] μ (fillTime n) fun _ μ' =>
      Seg μ' dst (List.replicate n x) ∧ SameOutside μ μ' dst n :=
  .of_body hp (Ends.pass (fun _ => x) (fun i hi => by light_side)
    ⟨seg_wrote List.length_replicate fun i hi => List.getElem_replicate .., by light_keep⟩
    hw hdst rfl rfl (hT := by light_time [fillTime]))

end Light

end
end

section

/-!
# One encoding step (step (2) of Full, Section 2.3.1)

"For each term λ of Schönhage's identity, form A_λ := ∑_s φ_λ(s) a_s and B_λ := ∑_t ψ_λ(t) b_t."
The array a is in 7 n consecutive cells at src, slice after slice; the coefficients of all the forms
are in a table at tab, seven for each term; the array A_λ is written to n cells at dst.  B_λ is
formed by the same procedure, from the array b and the table of the coefficients of the ψ_λ.

`encStepVal` is the sum that belongs in a cell, summand by summand.  Its partial sums are small
(`EncStepPre.val_bounds`), and it does not change while the cells of `dst` are written
(`EncStepPre.val_congr`).  `encStepSum_spec` forms one sum, and `encStep_meets` runs through the
cells.
-/

@[expose] public section

namespace Light.Sec2

open Finset ThreeSumApsp

namespace EncStep

/-- The local variables of encStep: the arguments src, dst, n, lam, tab; the cell j of dst; the sum;
the number s of the summand. -/
abbrev Src : ℕ := 0
@[inherit_doc Src] abbrev Dest : ℕ := 1
@[inherit_doc Src] abbrev Len : ℕ := 2
@[inherit_doc Src] abbrev TermNo : ℕ := 3
@[inherit_doc Src] abbrev Table : ℕ := 4
@[inherit_doc Src] abbrev Cell : ℕ := 5
@[inherit_doc Src] abbrev Acc : ℕ := 6
@[inherit_doc Src] abbrev Var : ℕ := 7

end EncStep

open EncStep

/-- One summand: Acc := Acc + tab[7 lam + s] · src[s n + j]. -/
def encStepAdd : Stmt :=
  .set Acc
    (v Acc +' M (v Table +' k 7 *' v TermNo +' v Var) *' M (v Src +' v Var *' v Len +' v Cell))

/-- The sum over s < 7 of tab[7 lam + s] · src[s n + j]. -/
def encStepSum : Stmt := .for Var (k 7) encStepAdd

/-- One cell of dst. -/
def encStepCell : Stmt := .set Acc (k 0) ;; encStepSum ;; .store (v Dest +' v Cell) (v Acc)

/-- encStep(src, dst, n, lam, tab): for j < n, dst[j] := ∑_{s < 7} tab[7 lam + s] · src[s n + j]. -/
def encStepBody : Stmt := .for Cell (v Len) encStepCell

/-! ## The sums -/

/-- The first s summands of what encStep writes at dst + j. -/
def encStepVal (μ : ℕ → ℤ) (src lam tab n j s : ℕ) : ℤ :=
  ∑ i ∈ range s, μ (tab + 7 * lam + i) * μ (src + i * n + j)

/-- What encStep writes at dst + c. -/
abbrev encStepOut (μ : ℕ → ℤ) (src lam tab n : ℕ) : ℕ → ℤ := fun c => encStepVal μ src lam tab n c 7

/-- One more summand. -/
private theorem encStepVal_succ (μ : ℕ → ℤ) (src lam tab n j s : ℕ) :
    encStepVal μ src lam tab n j (s + 1)
      = encStepVal μ src lam tab n j s + μ (tab + 7 * lam + s) * μ (src + s * n + j) :=
  Finset.sum_range_succ ..

/-- The hypotheses of `encStep`: the seven coefficients and the array at `src` lie below the `n`
cells at `dst`, which lie in the memory; the coefficients are -1, 0 or 1, the numbers are at most
`V` in absolute value, and `7 V` fits in a word. -/
structure EncStepPre (lim : Limits) (μ : ℕ → ℤ) (src dst n lam tab : ℕ) (V : ℤ) : Prop where
  std : Std lim
  tab_le : tab + 7 * lam + 7 ≤ dst
  src_le : src + 7 * n ≤ dst
  dst_le : dst + n ≤ lim.space
  coef : ∀ i < 7, -1 ≤ μ (tab + 7 * lam + i) ∧ μ (tab + 7 * lam + i) ≤ 1
  vals : ∀ i < 7 * n, -V ≤ μ (src + i) ∧ μ (src + i) ≤ V
  word_bound : 7 * V ≤ lim.word

variable {lim : Limits} {P : Program} {d : ℕ} {μ μ' : ℕ → ℤ} {src dst n lam tab j : ℕ} {V : ℤ}

/-- The product of a coefficient in {-1, 0, 1} and a number of absolute value at most `V`. -/
theorem enc_coef_mul_bound {x y V : ℤ} (hx : -1 ≤ x ∧ x ≤ 1) (hy : -V ≤ y ∧ y ≤ V) :
    -V ≤ x * y ∧ x * y ≤ V := by
  have h : x = -1 ∨ x = 0 ∨ x = 1 := by omega
  rcases h with rfl | rfl | rfl <;> constructor <;> omega

/-- A sum of `s` numbers of absolute value at most `V` is at most `s V` in absolute value. -/
theorem enc_sum_bound {f : ℕ → ℤ} {V : ℤ} (s : ℕ) (h : ∀ i < s, -V ≤ f i ∧ f i ≤ V) :
    -(s * V) ≤ ∑ i ∈ range s, f i ∧ ∑ i ∈ range s, f i ≤ s * V := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hsum := ih fun i hi => h i (by omega)
    have hnew := h s (by omega)
    rw [Finset.sum_range_succ, Nat.cast_succ, add_mul, one_mul]
    omega

namespace EncStepPre

/-- One summand is at most `V` in absolute value. -/
private theorem summand_bounds (pre : EncStepPre lim μ src dst n lam tab V) (hj : j < n) {s : ℕ}
    (hs : s < 7) : -V ≤ μ (tab + 7 * lam + s) * μ (src + s * n + j) ∧
      μ (tab + 7 * lam + s) * μ (src + s * n + j) ≤ V := by
  have hval := pre.vals (s * n + j) (Nat.mul_add_lt_mul hs hj)
  rw [← Nat.add_assoc] at hval
  exact enc_coef_mul_bound (pre.coef s hs) hval

/-- The sum of `s` summands is at most `s V` in absolute value. -/
private theorem val_bounds (pre : EncStepPre lim μ src dst n lam tab V) (hj : j < n) {s : ℕ}
    (hs : s ≤ 7) :
    -(s * V) ≤ encStepVal μ src lam tab n j s ∧ encStepVal μ src lam tab n j s ≤ s * V :=
  enc_sum_bound s fun _ hi => pre.summand_bounds hj (by omega)

/-- The hypotheses still hold when cells of `dst` have been written. -/
theorem keep (pre : EncStepPre lim μ src dst n lam tab V) (same : SameOutside μ μ' dst n) :
    EncStepPre lim μ' src dst n lam tab V := by
  light_facts pre
  exact { pre with
    coef := fun i hi => by rw [same _ (by omega)]; exact pre.coef i hi
    vals := fun i hi => by rw [same _ (by omega)]; exact pre.vals i hi }

/-- The sums do not change when cells of `dst` are written. -/
private theorem val_congr (pre : EncStepPre lim μ src dst n lam tab V)
    (same : SameOutside μ μ' dst n) (hj : j < n) :
    encStepVal μ' src lam tab n j 7 = encStepVal μ src lam tab n j 7 := by
  light_facts pre
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi7 : i < 7 := Finset.mem_range.mp hi
  have hlt : i * n + j < 7 * n := Nat.mul_add_lt_mul hi7 hj
  rw [same _ (by omega), same _ (by omega)]

end EncStepPre

/-! ## The program -/

variable {T : ℕ} {Q : State → Prop}

/-- **One sum**: the loop over the seven summands leaves the sum for cell j in the local Acc. -/
theorem encStepSum_spec (pre : EncStepPre lim μ src dst n lam tab V) (hj : j < n) {s₀ : ℤ}
    (done : Q ⟨frame [src, dst, n, lam, tab, j, encStepVal μ src lam tab n j 7, (7 : ℕ)], μ⟩)
    (hT : 202 ≤ T) :
    Ends lim P d encStepSum ⟨frame [src, dst, n, lam, tab, j, 0, s₀], μ⟩ T Q := by
  light_facts pre pre.std
  -- for Var < 7
  refine Ends.for (fun s σ => σ =
      ⟨frame [src, dst, n, lam, tab, j, encStepVal μ src lam tab n j s, s], μ⟩) 7
    encStepAdd.blockCost ?start ?round ?done ?bound (by omega) (by simp [encStepAdd]; omega)
  case start => simp [update_frame_setLocal, encStepVal]
  case done => exact fun _ _ h => h ▸ done
  case bound => exact fun s _ _ _ h => h ▸ by light_side
  case round =>
    rintro s _ hs - rfl
    -- The two cells that are read, and the sizes of the numbers.
    have hlt : s * n + j < 7 * n := Nat.mul_add_lt_mul hs hj
    have hsum := pre.val_bounds hj (show s ≤ 7 by omega)
    have hnew := pre.summand_bounds hj hs
    have hnext := pre.val_bounds hj (show s + 1 ≤ 7 by omega)
    have hsV : ((s + 1 : ℕ) : ℤ) * V ≤ 7 * V := by
      have hV : 0 ≤ V := by have := pre.vals 0 (by omega); omega
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hV
    have hcoef : ((tab : ℤ) + 7 * lam + s).toNat = tab + 7 * lam + s := by omega
    have hcell : ((src : ℤ) + s * n + j).toNat = src + s * n + j := by
      rw [← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_add, Int.toNat_natCast]
    have hprod : ((s * n : ℕ) : ℤ) = s * n := Nat.cast_mul s n
    -- Acc := Acc + tab[7 lam + Var] * src[Var n + Cell]
    unfold encStepAdd
    refine Ends.setTo (encStepVal μ src lam tab n j (s + 1)) ⟨by simp, ?_⟩ ?_
    · simp [update_frame_setLocal]
    · rw [encStepVal_succ] at hnext ⊢
      simp [Limits.Addr, abs_le, hcoef, hcell, -abs_mul]
      omega

/-- A bound on the number of steps of `encStep` on `n` cells. -/
def tEncStep (n : ℕ) : ℕ := 217 * n + 6

/-- **encStep** writes `∑_{s < 7} tab[7 lam + s] · src[s n + j]` to `dst[j]` for all `j < n` and
changes nothing else. -/
theorem encStep_meets {p : ℕ} (hp : P[p]? = some encStepBody)
    (pre : EncStepPre lim μ src dst n lam tab V) :
    Meets lim P p d [src, dst, n, lam, tab] μ (tEncStep n) fun _ μ' =>
      (∀ j < n, μ' (dst + j) = encStepVal μ src lam tab n j 7) ∧ SameOutside μ μ' dst n := by
  refine .of_body hp ?_
  light_facts pre pre.std
  -- for Cell < n: the first Cell cells of dst have been written
  refine Ends.forShape
    (fun j (s : ℤ × ℤ) μ' => ⟨frame [src, dst, n, lam, tab, j, s.1, s.2], μ'⟩)
    (fun j μ' => μ' = wrote μ dst (encStepOut μ src lam tab n) j) n 209 (0, 0) wrote_zero.symm
    ?round ?done (by rw [update_frame_setLocal, ← frame_append_zeros _ 2]; rfl)
    (hT := by simp [tEncStep]; omega)
  case done =>
    rintro s _ rfl
    exact ⟨fun j hj => wrote_done (f := encStepOut μ src lam tab n) hj,
      sameOutside_wrote (f := encStepOut μ src lam tab n) le_rfl⟩
  case round =>
    rintro j s _ hj rfl
    have same : SameOutside μ (wrote μ dst (encStepOut μ src lam tab n) j) dst n :=
      sameOutside_wrote hj.le
    unfold encStepCell
    -- Acc := 0; the sum; mem[dst + Cell] := Acc
    light_set 0
    refine Ends.next _ (encStepSum_spec (pre.keep same) hj ?_ le_rfl)
    rw [pre.val_congr same hj]
    light_store (dst + j) (encStepVal μ src lam tab n j 7)
    exact ⟨(encStepVal μ src lam tab n j 7, (7 : ℕ)), _, rfl, wrote_succ⟩

end Light.Sec2

end
end

section

/-!
# The encoding of an array by the recursion of Section 2.4.1

"To compute it, we run Full with b left out and without step (4)" (Section 2.4.1).  If L = 0 the
leaf stores its number.  Otherwise, for each term λ, step (2) writes A_λ to a scratch area and the
recursive call of step (3) encodes it into the part of the output that belongs to the leaves below
λ.  The language has no division, so the lengths 7^{L-1} and 10^{L-1} of the parts are read from two
tables of powers.

`encIdx` is what `encode` computes, in terms of positions in arrays.  `encode` writes it to the
output within `encTime L = O(10^L)` steps (`encTime_le`), using `scrSize L` scratch cells.  The
proof is by induction on `L`:

* the hypotheses of `encode` at level `L + 1` give those of `encStep` (`EncodePre.toStep`) and,
  after it, those of the recursive call (`EncodePre.toRec`);
* the two calls for the term `λ` fill the part of the output below `λ` (`TermsDone.step`,
  `encodeTerm_spec`);
* `encode_leaf` is the case `L = 0`, `encode_node` the loop over the ten terms, and `encode_spec`
  the induction.
-/

@[expose] public section

namespace Light.Sec2

open Finset ThreeSumApsp

namespace Encode

/-- The local variables of encode: the arguments L, src, out, scr, tab, p7, p10; the lengths 7^{L-1}
and 10^{L-1}; the number of the term; the result of a call, which is not used. -/
abbrev Level : ℕ := 0
@[inherit_doc Level] abbrev Src : ℕ := 1
@[inherit_doc Level] abbrev Out : ℕ := 2
@[inherit_doc Level] abbrev Scr : ℕ := 3
@[inherit_doc Level] abbrev Table : ℕ := 4
@[inherit_doc Level] abbrev Pow7 : ℕ := 5
@[inherit_doc Level] abbrev Pow10 : ℕ := 6
@[inherit_doc Level] abbrev Len7 : ℕ := 7
@[inherit_doc Level] abbrev Len10 : ℕ := 8
@[inherit_doc Level] abbrev TermNo : ℕ := 9
@[inherit_doc Level] abbrev Res : ℕ := 10

end Encode

open Encode

/-- The two calls for one term: step (2) into the scratch area, and step (3) from there into the
part of the output that belongs to the term. -/
def encodeTerm (pS pE : ℕ) : Stmt :=
  .call pS [v Src, v Scr, v Len7, v TermNo, v Table] Res ;;
  .call pE [v Level -' k 1, v Scr, v Out +' v TermNo *' v Len10, v Scr +' v Len7, v Table, v Pow7,
    v Pow10] Res

/-- encode(L, src, out, scr, tab, p7, p10).  pS and pE are the numbers that the procedures encStep
and encode have in the program. -/
def encodeBody (pS pE : ℕ) : Stmt :=
  .ite (v Level =' k 0)
    (.store (v Out) (M (v Src)))
    (.set Len7 (M (v Pow7 +' v Level -' k 1)) ;;
     .set Len10 (M (v Pow10 +' v Level -' k 1)) ;;
     .for TermNo (k 10) (encodeTerm pS pE))

/-! ## What encode computes, how much room and how much time it needs -/

/-- The array A_lam of step (2), in terms of positions in arrays: a is the input array (7^{L+1}
numbers, seven slices of 7^L) and c the table of the coefficients (c (7 lam + s) is the coefficient
of slice number s in the term number lam). -/
def encSlice (c a : ℕ → ℤ) (L lam : ℕ) : ℕ → ℤ :=
  fun j => ∑ s ∈ range 7, c (7 * lam + s) * a (s * 7 ^ L + j)

/-- What encode computes, in terms of positions in arrays: a is the input array (7^L numbers), c the
table of the coefficients, and i < 10^L the position of a leaf. -/
def encIdx (c : ℕ → ℤ) : (L : ℕ) → (ℕ → ℤ) → ℕ → ℤ
  | 0, a, _ => a 0
  | L + 1, a, i => encIdx c L (encSlice c a L (i / 10 ^ L)) (i % 10 ^ L)

/-- The part of the encoding below the term number lam is the encoding of A_lam. -/
private theorem encIdx_succ (c a : ℕ → ℤ) (L lam : ℕ) {i : ℕ} (hi : i < 10 ^ L) :
    encIdx c (L + 1) a (lam * 10 ^ L + i) = encIdx c L (encSlice c a L lam) i := by
  rw [encIdx, Nat.mul_add_div_of_lt hi, Nat.mul_add_mod_of_lt hi]

/-- The number of scratch cells that encode uses: 7^{L-1} + ⋯ + 7 + 1. -/
def scrSize : ℕ → ℕ
  | 0 => 0
  | L + 1 => 7 ^ L + scrSize L

/-- A bound on the number of steps of `encode`: at level `L + 1`, ten times the two calls for a
term, and 104 steps. -/
def encTime : ℕ → ℕ
  | 0 => 8
  | L + 1 => 104 + 10 * (24 + tEncStep (7 ^ L) + encTime L)

/-- The time of the two calls for one term. -/
def tTerm (L : ℕ) : ℕ := 24 + tEncStep (7 ^ L) + encTime L

/-- The constant of the running time of `encode`. -/
def cEncode : ℕ := 777

/-- The number of steps is `O(10^L)`.  The two further terms on the left make the induction go
through. -/
theorem encTime_le (L : ℕ) : encTime L + 724 * 7 ^ L + 45 ≤ cEncode * 10 ^ L := by
  unfold cEncode
  induction L with
  | zero => simp [encTime]
  | succ L ih =>
    simp only [encTime, tEncStep, pow_succ]
    omega

/-! ## The hypotheses -/

/-- Where the arrays of `encode` lie: the three tables, then the output, the input and the scratch
area, one behind the other. -/
structure EncodeLayout (lim : Limits) (src out scr tab p7 p10 L : ℕ) : Prop where
  std : Std lim
  tab_le : tab + 70 ≤ out
  p7_le : p7 + L ≤ out
  p10_le : p10 + L ≤ out
  out_le : out + 10 ^ L ≤ src
  src_le : src + 7 ^ L ≤ scr
  scr_le : scr + scrSize L ≤ lim.space

/-- The hypotheses of `encode`: the layout, what the cells hold, and how large the numbers are. -/
structure EncodePre (lim : Limits) (μ : ℕ → ℤ) (src out scr tab p7 p10 : ℕ) (V : ℤ) (L : ℕ)
    (a c : ℕ → ℤ) : Prop where
  lay : EncodeLayout lim src out scr tab p7 p10 L
  srcV : ∀ j < 7 ^ L, μ (src + j) = a j
  src_bound : ∀ j < 7 ^ L, -V ≤ a j ∧ a j ≤ V
  tabV : ∀ i < 70, μ (tab + i) = c i
  coef_bound : ∀ i < 70, -1 ≤ c i ∧ c i ≤ 1
  p7V : ∀ i < L, μ (p7 + i) = ((7 ^ i : ℕ) : ℤ)
  p10V : ∀ i < L, μ (p10 + i) = ((10 ^ i : ℕ) : ℤ)
  word_bound : ((7 ^ L : ℕ) : ℤ) * V ≤ lim.word

/-- What `encode` guarantees: the encoding is in `out`, and only the `10^L` cells of `out` and the
`scrSize L` cells of the scratch area have changed. -/
def EncodePost (μ : ℕ → ℤ) (out scr L : ℕ) (a c : ℕ → ℤ) (μ' : ℕ → ℤ) : Prop :=
  (∀ i < 10 ^ L, μ' (out + i) = encIdx c L a i) ∧ SameOutside2 μ μ' out (10 ^ L) scr (scrSize L)

variable {lim : Limits} {P : Program} {d : ℕ} {μ μ' μ₁ μ₂ : ℕ → ℤ}
  {src out scr tab p7 p10 L lam : ℕ} {V : ℤ} {a c : ℕ → ℤ}

/-- The layout at level `L + 1`, with the sizes in terms of `10^L`, `7^L` and `scrSize L`. -/
theorem EncodeLayout.places_succ (lay : EncodeLayout lim src out scr tab p7 p10 (L + 1)) :
    tab + 70 ≤ out ∧ p7 + (L + 1) ≤ out ∧ p10 + (L + 1) ≤ out ∧ out + 10 * 10 ^ L ≤ src ∧
      src + 7 * 7 ^ L ≤ scr ∧ scr + (7 ^ L + scrSize L) ≤ lim.space ∧
      (lim.space : ℤ) ≤ lim.word ∧ (100 : ℤ) ≤ lim.word := by
  simpa only [pow_succ', scrSize] using And.intro lay.tab_le <| And.intro lay.p7_le <|
    And.intro lay.p10_le <| And.intro lay.out_le <| And.intro lay.src_le <|
    And.intro lay.scr_le <| And.intro lay.std.space_le lay.std.const_le

/-- What has not changed at level `L + 1`, with the sizes in terms of `10^L`, `7^L` and
`scrSize L`. -/
private theorem sameOutside2_succ (h : SameOutside2 μ μ' out (10 ^ (L + 1)) scr (scrSize (L + 1))) :
    SameOutside2 μ μ' out (10 * 10 ^ L) scr (7 ^ L + scrSize L) := by
  simpa only [pow_succ', scrSize] using h

/-- The layout of the recursive call for the term number `lam`: it reads the first `7^L` cells of
the scratch area, writes the part of the output below the term, and has the rest of the scratch
area. -/
private theorem EncodeLayout.toRec (lay : EncodeLayout lim src out scr tab p7 p10 (L + 1))
    (hlam : lam < 10) :
    EncodeLayout lim scr (out + lam * 10 ^ L) (scr + 7 ^ L) tab p7 p10 L := by
  have hplaces := lay.places_succ
  have hpart : lam * 10 ^ L + 10 ^ L ≤ 10 * 10 ^ L := Nat.mul_add_le_mul hlam le_rfl
  exact ⟨lay.std, by omega, by omega, by omega, by omega, by omega, by omega⟩

namespace EncodePre

/-- The bound `V` is not negative. -/
private theorem V_nonneg (pre : EncodePre lim μ src out scr tab p7 p10 V L a c) : 0 ≤ V := by
  have := pre.src_bound 0 (by positivity)
  omega

/-- In the course of `encode` at level `L + 1`, the hypotheses of `encStep` hold for every term. -/
private theorem toStep (pre : EncodePre lim μ src out scr tab p7 p10 V (L + 1) a c)
    (hlam : lam < 10) (same : SameOutside2 μ μ' out (10 ^ (L + 1)) scr (scrSize (L + 1))) :
    EncStepPre lim μ' src scr (7 ^ L) lam tab V := by
  have hplaces := pre.lay.places_succ
  have hkept := sameOutside2_succ same
  have hV := pre.V_nonneg
  have hword := pre.word_bound
  have hone : (1 : ℤ) ≤ 7 ^ L := one_le_pow₀ (by norm_num)
  rw [pow_succ'] at hword
  push_cast at hword
  exact
    { std := pre.lay.std, tab_le := by omega, src_le := by omega, dst_le := by omega
      coef := fun i hi => by
        rw [Nat.add_assoc, hkept _ (by omega), pre.tabV _ (by omega)]
        exact pre.coef_bound _ (by omega)
      vals := fun i hi => by
        rw [hkept _ (by omega), pre.srcV i (by rw [pow_succ']; omega)]
        exact pre.src_bound i (by rw [pow_succ']; omega)
      word_bound := (mul_le_mul_of_nonneg_right (by omega) hV).trans hword }

/-- After `encStep` has written `A_lam` to the scratch area, the hypotheses of `encode` hold at
level `L` for the recursive call. -/
private theorem toRec (pre : EncodePre lim μ src out scr tab p7 p10 V (L + 1) a c) (hlam : lam < 10)
    (same : SameOutside2 μ μ' out (10 ^ (L + 1)) scr (scrSize (L + 1)))
    (hstep : ∀ j < 7 ^ L, μ₁ (scr + j) = encStepVal μ' src lam tab (7 ^ L) j 7)
    (same₁ : SameOutside μ' μ₁ scr (7 ^ L)) :
    EncodePre lim μ₁ scr (out + lam * 10 ^ L) (scr + 7 ^ L) tab p7 p10 (7 * V) L
      (encSlice c a L lam) c := by
  have hplaces := pre.lay.places_succ
  have hkept := sameOutside2_succ same
  have hword := pre.word_bound
  have hsrc : ∀ j < 7 * 7 ^ L, μ' (src + j) = a j := fun j hj => by
    rw [hkept _ (by omega)]
    exact pre.srcV j (by rw [pow_succ']; omega)
  have htab : ∀ i < 70, μ' (tab + i) = c i := fun i hi => by
    rw [hkept _ (by omega)]
    exact pre.tabV i hi
  exact
    { lay := pre.lay.toRec hlam
      srcV := fun j hj => by
        rw [hstep j hj]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hs7 : s < 7 := Finset.mem_range.mp hs
        rw [Nat.add_assoc tab, htab (7 * lam + s) (by omega), Nat.add_assoc src,
          hsrc _ (Nat.mul_add_lt_mul hs7 hj)]
      src_bound := fun j hj => by
        simpa [encSlice] using enc_sum_bound 7 fun s hs =>
          enc_coef_mul_bound (pre.coef_bound (7 * lam + s) (by omega))
            (pre.src_bound (s * 7 ^ L + j) (by rw [pow_succ']; exact Nat.mul_add_lt_mul hs hj))
      tabV := fun i hi => by rw [same₁ _ (by omega), htab i hi]
      coef_bound := pre.coef_bound
      p7V := fun i hi => by rw [same₁ _ (by omega), hkept _ (by omega), pre.p7V i (by omega)]
      p10V := fun i hi => by rw [same₁ _ (by omega), hkept _ (by omega), pre.p10V i (by omega)]
      word_bound := by
        rw [pow_succ'] at hword
        push_cast at hword ⊢
        rwa [show (7 : ℤ) ^ L * (7 * V) = 7 * 7 ^ L * V by ring] }

end EncodePre

/-! ## One term -/

/-- The memory before the round of the term number `lam`: the parts of the output below the earlier
terms are filled, and only the output and the scratch area have changed. -/
def TermsDone (μ : ℕ → ℤ) (out scr L : ℕ) (a c : ℕ → ℤ) (lam : ℕ) (μ' : ℕ → ℤ) : Prop :=
  (∀ i < lam * 10 ^ L, μ' (out + i) = encIdx c (L + 1) a i) ∧
    SameOutside2 μ μ' out (10 ^ (L + 1)) scr (scrSize (L + 1))

/-- The two calls for the term number `lam` fill the part of the output below it. -/
theorem TermsDone.step (lay : EncodeLayout lim src out scr tab p7 p10 (L + 1)) (hlam : lam < 10)
    (h : TermsDone μ out scr L a c lam μ') (same₁ : SameOutside μ' μ₁ scr (7 ^ L))
    (hpost : EncodePost μ₁ (out + lam * 10 ^ L) (scr + 7 ^ L) L (encSlice c a L lam) c μ₂) :
    TermsDone μ out scr L a c (lam + 1) μ₂ := by
  have hplaces := lay.places_succ
  have hpart : lam * 10 ^ L + 10 ^ L ≤ 10 * 10 ^ L := Nat.mul_add_le_mul hlam le_rfl
  obtain ⟨hdone, same⟩ := h
  obtain ⟨hnew, same₂⟩ := hpost
  have hkept := sameOutside2_succ same
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [Nat.succ_mul] at hi
    by_cases hold : i < lam * 10 ^ L
    · -- The parts below the earlier terms are not touched.
      rw [same₂ _ (by omega), same₁ _ (by omega), hdone i hold]
    · -- The part below this term.
      obtain ⟨i, rfl⟩ : ∃ i', i = lam * 10 ^ L + i' := ⟨i - lam * 10 ^ L, by omega⟩
      rw [← Nat.add_assoc, hnew i (by omega), encIdx_succ c a L lam (by omega)]
  · simp only [pow_succ', scrSize]
    clear same
    light_keep

/-- The list of the local variables at level L + 1. -/
abbrev Encode.locals (L src out scr tab p7 p10 lam : ℕ) (r : ℤ) : List ℤ :=
  [(L + 1 : ℕ), src, out, scr, tab, p7, p10, (7 ^ L : ℕ), (10 ^ L : ℕ), lam, r]

/-- The specification of encode at level L, for a caller at depth d. -/
def EncodeMeets (lim : Limits) (P : Program) (pE d tab p7 p10 L : ℕ) (c : ℕ → ℤ) : Prop :=
  ∀ (μ : ℕ → ℤ) (src out scr : ℕ) (V : ℤ) (a : ℕ → ℤ),
    EncodePre lim μ src out scr tab p7 p10 V L a c →
    Meets lim P pE (d + 1) [L, src, out, scr, tab, p7, p10] μ (encTime L) fun _ μ' =>
      EncodePost μ out scr L a c μ'

variable {pS pE : ℕ}

/-- **One term**: step (2) and step (3) fill the part of the output below the term number `lam`. -/
theorem encodeTerm_spec (hS : P[pS]? = some encStepBody)
    (hrec : EncodeMeets lim P pE d tab p7 p10 L c)
    (pre : EncodePre lim μ src out scr tab p7 p10 V (L + 1) a c) (hd : d < lim.depth)
    (hlam : lam < 10) (h : TermsDone μ out scr L a c lam μ') (r : ℤ) :
    Ends lim P d (encodeTerm pS pE) ⟨frame (locals L src out scr tab p7 p10 lam r), μ'⟩ (tTerm L)
      fun σ' => ∃ (r' : ℤ) (μ'' : ℕ → ℤ),
        σ' = ⟨frame (locals L src out scr tab p7 p10 lam r'), μ''⟩ ∧
          TermsDone μ out scr L a c (lam + 1) μ'' := by
  have hplaces := pre.lay.places_succ
  -- The arguments of the two calls fit in a word, by the layout and the next three facts.
  have hpart : lam * 10 ^ L + 10 ^ L ≤ 10 * 10 ^ L := Nat.mul_add_le_mul hlam le_rfl
  have hprod : ((lam * 10 ^ L : ℕ) : ℤ) = lam * 10 ^ L := by push_cast; rfl
  have hpow : ((7 ^ L : ℕ) : ℤ) = 7 ^ L := by push_cast; rfl
  unfold encodeTerm tTerm
  -- Res := encStep(src, scr, 7^L, lam, tab)
  light_call (encStep_meets hS (pre.toStep hlam h.2)) with r₁ μ₁ ⟨hstep, same₁⟩
  -- Res := encode(L, scr, out + lam 10^L, scr + 7^L, tab, p7, p10)
  refine Ends.callTo (hrec _ _ _ _ _ _ (pre.toRec hlam h.2 hstep same₁)) ?_
  exact fun r₂ μ₂ hpost => ⟨r₂, μ₂, rfl, h.step pre.lay hlam same₁ hpost⟩

/-! ## The recursion -/

/-- **A leaf**: the number is copied. -/
theorem encode_leaf (pre : EncodePre lim μ src out scr tab p7 p10 V 0 a c) :
    Ends lim P d (encodeBody pS pE) ⟨frame [(0 : ℕ), src, out, scr, tab, p7, p10], μ⟩ (encTime 0)
      fun σ' => EncodePost μ out scr 0 a c σ'.mem := by
  light_facts pre.lay pre.lay.std
  have hread : μ src = a 0 := pre.srcV 0 (by norm_num)
  -- if Level = 0 then mem[Out] := mem[Src]
  refine Ends.iteLast (fun _ => ?_) (fun h => absurd (by simp) h) (hT := by simp [encTime])
  refine Ends.storeTo out (a 0) ⟨fun i hi => ?_, by light_keep⟩
    (by light_side [hread]) (by simp [encTime])
  obtain rfl : i = 0 := by simpa using hi
  exact Function.update_self ..

/-- **An inner vertex**: the two lengths are read from the tables, and the loop runs through the ten
terms. -/
theorem encode_node (hS : P[pS]? = some encStepBody)
    (hrec : EncodeMeets lim P pE d tab p7 p10 L c)
    (pre : EncodePre lim μ src out scr tab p7 p10 V (L + 1) a c) (hd : d < lim.depth) :
    Ends lim P d (encodeBody pS pE) ⟨frame [(L + 1 : ℕ), src, out, scr, tab, p7, p10], μ⟩
      (encTime (L + 1)) fun σ' => EncodePost μ out scr (L + 1) a c σ'.mem := by
  have hplaces := pre.lay.places_succ
  have haddr7 : ((p7 : ℤ) + ((L : ℤ) + 1) - 1).toNat = p7 + L := by omega
  have haddr10 : ((p10 : ℤ) + ((L : ℤ) + 1) - 1).toNat = p10 + L := by omega
  have hread7 := pre.p7V L (by omega)
  have hread10 := pre.p10V L (by omega)
  rw [encTime]
  -- if Level = 0
  refine Ends.iteLast (fun h => absurd h (by simp; omega)) (fun _ => ?_)
  -- Len7 := mem[Pow7 + Level - 1]; Len10 := mem[Pow10 + Level - 1]
  light_set (7 ^ L : ℕ) using haddr7, hread7
  light_set (10 ^ L : ℕ) using haddr10, hread10
  -- for TermNo < 10: the parts of the output below the earlier terms are filled
  refine Ends.forShape (fun lam r μ' => ⟨frame (locals L src out scr tab p7 p10 lam r), μ'⟩)
    (TermsDone μ out scr L a c) 10 (tTerm L) 0 ⟨fun i hi => absurd hi (by omega), .refl⟩
    (fun lam r μ' hlam h => encodeTerm_spec hS hrec pre hd hlam h r)
    (fun _ μ' h => ⟨fun i hi => h.1 i (by rwa [pow_succ'] at hi), h.2⟩)
    (by rw [update_frame_setLocal, ← frame_append_zeros _ 1]; rfl)
    (hT := by simp [tTerm]; omega)

/-- **encode** is correct and takes at most `encTime L` steps, in every program whose procedures
number pS and pE are encStep and encode.  It nests calls at most L deep. -/
theorem encode_spec (hS : P[pS]? = some encStepBody) (hE : P[pE]? = some (encodeBody pS pE))
    (hd : d + L ≤ lim.depth) (pre : EncodePre lim μ src out scr tab p7 p10 V L a c) :
    Ends lim P d (encodeBody pS pE) ⟨frame [L, src, out, scr, tab, p7, p10], μ⟩ (encTime L)
      fun σ' => EncodePost μ out scr L a c σ'.mem := by
  induction L generalizing d μ src out scr V a with
  | zero => exact encode_leaf pre
  | succ L ih =>
    exact encode_node hS (fun _ _ _ _ _ _ pre' => Meets.of_body hE (ih (by omega) pre')) pre
      (by omega)

end Light.Sec2

end
end

section

/-!
# Two passes over an array, for the (min,+)-product found bit by bit

Two routines of the host for [VW18, Theorem 4.2], one of the reductions behind Theorem 21(b).

addc(len, x, src, dst): dst[i] := src[i] + x, in at most 19 len + 6 steps (addc_meets).
bump(len, x, fl, lo): lo[i] := lo[i] + x (1 − fl[i]), in at most 30 len + 6 steps: where the flag
is 0 the entry grows by x (bump_meets).
Both change no other cell.  Each is one pass, so each proof only says what round j reads.
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp

variable {lim : Limits} {P : Program} {d : ℕ}

namespace Pass

/-- The local variables of addc and bump: the arguments len, x (Summand), the array that is only
read (src or fl) and the array that is written (dst or lo), and the counter. -/
abbrev Len : ℕ := 0
@[inherit_doc Len] abbrev Summand : ℕ := 1
@[inherit_doc Len] abbrev Source : ℕ := 2
@[inherit_doc Len] abbrev Dest : ℕ := 3
@[inherit_doc Len] abbrev Index : ℕ := 4

end Pass

open Pass in
/-- addc(len, x, src, dst): for i < len, dst[i] := src[i] + x. -/
def addcBody : Stmt := pass Index (v Len) (v Dest) (M (v Source +' v Index) +' v Summand)

open Pass in
/-- bump(len, x, fl, lo): for i < len, lo[i] := lo[i] + x (1 − fl[i]). -/
def bumpBody : Stmt :=
  pass Index (v Len) (v Dest)
    (M (v Dest +' v Index) +' v Summand *' (k 1 -' M (v Source +' v Index)))

/-- **addc** writes the list with x added to every entry to dst and changes nothing else. -/
theorem addc_meets {p : ℕ} (hp : P[p]? = some addcBody) {μ : ℕ → ℤ} {src len : ℕ} {L : List ℤ}
    (x : ℤ) (dst : ℕ) (hL : Seg μ src L) (hlen : L.length = len)
    (hsep : Apart src len dst len)
    (hlim : (lim.space : ℤ) ≤ lim.word ∧ src + len ≤ lim.space ∧ dst + len ≤ lim.space)
    (hfits : ∀ y ∈ L, |y + x| ≤ lim.word) :
    Meets lim P p d [(len : ℤ), x, src, dst] μ (19 * len + 6) fun _ μ' =>
      Seg μ' dst (L.map (· + x)) ∧ SameOutside μ μ' dst len := by
  subst hlen
  obtain ⟨hw, hsrc, hdst⟩ := hlim
  set f : ℕ → ℤ := fun i => L.getD i 0 + x with hf
  have hfi : ∀ i (hi : i < L.length), f i = L[i] + x := fun i hi => by
    rw [hf]
    simp only [List.getD_eq_getElem _ _ hi]
  refine .of_body hp (Ends.pass f (fun j hj => ?_) ?_ hw hdst rfl rfl)
  · -- round j reads src[j], which lies outside the cells that are written
    have hread : wrote μ dst f j (src + j) = L[j] := (wrote_rest (by omega)).trans (hL j hj)
    have hfitsj := abs_le.1 (hfits _ (List.getElem_mem hj))
    rw [update_frame_setLocal]
    simp [Limits.Addr, abs_le, hread, hfi j hj]; omega
  · dsimp only
    refine ⟨fun i hi => ?_, sameOutside_wrote le_rfl⟩
    have hi' : i < L.length := by simpa using hi
    rw [wrote_done hi', List.getElem_map, hfi i hi']

/-- **bump** adds x (1 − flag) to every entry of the list at lo and changes nothing else.  The flags
are 0 or 1, and V bounds the entries. -/
theorem bump_meets {p : ℕ} (hp : P[p]? = some bumpBody) {μ : ℕ → ℤ} {fl lo len : ℕ} {F L : List ℤ}
    {V : ℤ} (x : ℤ) (hF : Seg μ fl F) (hL : Seg μ lo L) (hlen : F.length = len ∧ L.length = len)
    (hsep : Apart fl len lo len)
    (hlim : (lim.space : ℤ) ≤ lim.word ∧ fl + len ≤ lim.space ∧ lo + len ≤ lim.space)
    (hflag : ∀ f ∈ F, f = 0 ∨ f = 1) (hle : AbsLe L V) (hfits : |x| + V ≤ lim.word ∧ 1 ≤ lim.word) :
    Meets lim P p d [(len : ℤ), x, fl, lo] μ (30 * len + 6) fun _ μ' =>
      Seg μ' lo (List.zipWith (fun l f => l + x * (1 - f)) L F) ∧ SameOutside μ μ' lo len := by
  obtain ⟨lF, lL⟩ := hlen
  obtain ⟨hw, hfl, hlo⟩ := hlim
  set f : ℕ → ℤ := fun i => L.getD i 0 + x * (1 - F.getD i 0) with hf
  have hfi : ∀ i (hF : i < F.length) (hL : i < L.length), f i = L[i] + x * (1 - F[i]) :=
    fun i hF hL => by
      rw [hf]
      simp only [List.getD_eq_getElem _ _ hF, List.getD_eq_getElem _ _ hL]
  refine .of_body hp (Ends.pass f (fun j hj => ?_) ?_ hw hlo rfl rfl)
  · -- round j reads the flag fl[j], which is never written, and lo[j], which it then overwrites
    have hreadF : wrote μ lo f j (fl + j) = F[j] := (wrote_rest (by omega)).trans (hF j (by omega))
    have hreadL : wrote μ lo f j (lo + j) = L[j] := (wrote_rest (by omega)).trans (hL j (by omega))
    have hentry := abs_le.1 (hle.getElem (i := j) (by omega))
    have hx := abs_le.1 (le_refl |x|)
    rw [update_frame_setLocal]
    rcases hflag _ (List.getElem_mem (show j < F.length by omega)) with h | h
    all_goals
      simp [Limits.Addr, abs_le, -abs_mul, hreadF, hreadL, hfi j (by omega) (by omega), h]; omega
  · dsimp only
    exact ⟨seg_wrote (by simp [lF, lL]) fun i hi => by
      rw [List.getElem_zipWith, hfi], sameOutside_wrote le_rfl⟩

end Light.Sec3

end
end

section

/-!
# Merge sort

sort(n, a, fr) sorts the n cells from a in place, in ascending order (`sort_meets`).  It is the
recursive merge sort: sort the first ⌈n/2⌉ cells, sort the rest, merge the two halves into the n
cells from the free pointer fr, and copy them back.  It calls half, merge and copy.

The proof is an induction on n.  `body_ends` treats the body of the procedure, given that the
procedure sorts the lists of half the length, and `join_ends` its last two calls; `sorted_merge`
says that what the four calls leave is a sorted permutation of the list.  The number of steps,
`sortTime n`, is of the order n log n (`clog_split`, `time_split`), and the calls are nested
⌈log₂ n⌉ + 1 deep.  Numbers are only compared and copied, so their size does not matter.
-/

@[expose] public section

namespace Light

variable {lim : Limits} {P : Program}

namespace MergeSort

/-- The local variables of sort: the arguments n, a and fr; h = ⌈n/2⌉; and a local that takes the
results of the calls, which are not used. -/
abbrev Len : ℕ := 0
@[inherit_doc Len] abbrev Start : ℕ := 1
@[inherit_doc Len] abbrev Free : ℕ := 2
@[inherit_doc Len] abbrev Half : ℕ := 3
@[inherit_doc Len] abbrev Unused : ℕ := 4

end MergeSort

open MergeSort in
/-- The two sorted halves are merged into the cells from fr and copied back. -/
def sortJoin (pMerge pCopy : ℕ) : Stmt :=
  .call pMerge [v Start, v Half, v Start +' v Half, v Len -' v Half, v Free] Unused ;;
  .call pCopy [v Free, v Start, v Len] Unused

open MergeSort in
/-- sort(n, a, fr).  The parameters are the procedure numbers of sort itself, half, merge and
copy. -/
def sortBody (pSort pHalf pMerge pCopy : ℕ) : Stmt :=
  .ite (k 1 <' v Len) (
    .call pHalf [v Len] Half ;;
    .call pSort [v Half, v Start, v Free] Unused ;;
    .call pSort [v Len -' v Half, v Start +' v Half, v Free] Unused ;;
    sortJoin pMerge pCopy) .skip

/-- The time of sort. -/
def sortTime (n : ℕ) : ℕ := 61 * (n * Nat.clog 2 n) + 74 * (n - 1) + 4

namespace MergeSort

/-- The recursion for n ⌈log₂ n⌉. -/
theorem clog_split {n : ℕ} (hn : 2 ≤ n) :
    (n + 1) / 2 * Nat.clog 2 ((n + 1) / 2) + (n - (n + 1) / 2) * Nat.clog 2 (n - (n + 1) / 2) + n
      ≤ n * Nat.clog 2 n := by
  have h1 : Nat.clog 2 n = Nat.clog 2 ((n + 1) / 2) + 1 := by
    simpa using Nat.clog_of_two_le (b := 2) (by norm_num) hn
  have h2 : Nat.clog 2 (n - (n + 1) / 2) ≤ Nat.clog 2 ((n + 1) / 2) :=
    Nat.clog_mono_right 2 (by omega)
  have hh : (n + 1) / 2 ≤ n := by omega
  rw [h1]
  generalize (n + 1) / 2 = h at *
  generalize Nat.clog 2 h = c at *
  have a1 : (n - h) * Nat.clog 2 (n - h) ≤ (n - h) * c := Nat.mul_le_mul_left _ h2
  have a2 : h * c + (n - h) * c = n * c := by
    rw [← Nat.add_mul]
    congr 1
    omega
  have a3 : n * (c + 1) = n * c + n := by ring
  omega

/-- The program holds the four procedures. -/
structure Procs (P : Program) (pSort pHalf pMerge pCopy : ℕ) : Prop where
  sort : P[pSort]? = some (sortBody pSort pHalf pMerge pCopy)
  half : P[pHalf]? = some halfBody
  merge : P[pMerge]? = some mergeBody
  copy : P[pCopy]? = some copyBody

/-- The recursion for the number of steps. -/
theorem time_split {n : ℕ} (hn : 2 ≤ n) :
    61 * n + 70 + sortTime ((n + 1) / 2) + sortTime (n - (n + 1) / 2) ≤ sortTime n := by
  have := clog_split hn
  unfold sortTime
  omega

/-- What sort leaves: a sorted permutation of the list L at a; of the cells below fr only those of
the list may have changed. -/
def Sorted (μ : ℕ → ℤ) (a fr : ℕ) (L : List ℤ) (μ' : ℕ → ℤ) : Prop :=
  (∃ L' : List ℤ, Seg μ' a L' ∧ L'.Perm L ∧ L'.Pairwise (· ≤ ·)) ∧
    KeptBut μ μ' fr a L.length

/-- A list of at most one number is sorted. -/
theorem sorted_refl {μ : ℕ → ℤ} {a fr : ℕ} {L : List ℤ} (hseg : Seg μ a L) (hL : L.length ≤ 1) :
    Sorted μ a fr L μ := by
  refine ⟨⟨L, hseg, .refl _, ?_⟩, .refl⟩
  match L, hL with
  | [], _ => exact .nil
  | [x], _ => exact List.pairwise_singleton _ _

/-- The two halves are sorted one after the other, merged into the cells from fr, and copied
back. -/
theorem sorted_merge {μ μ₁ μ₂ μ₃ μ₄ : ℕ → ℤ} {a fr h m : ℕ} {L S₁ S₂ : List ℤ} (hh : h ≤ L.length)
    (hP₁ : S₁.Perm (L.take h)) (hO₁ : S₁.Pairwise (· ≤ ·))
    (hk₁ : KeptBut μ μ₁ fr a (L.take h).length) (hP₂ : S₂.Perm (L.drop h))
    (hO₂ : S₂.Pairwise (· ≤ ·)) (hk₂ : KeptBut μ₁ μ₂ fr (a + h) (L.drop h).length)
    (hk₃ : SameOutside μ₂ μ₃ fr m) (hS₄ : Seg μ₄ a (S₁.merge S₂))
    (hk₄ : SameOutside μ₃ μ₄ a L.length) : Sorted μ a fr L μ₄ := by
  refine ⟨⟨S₁.merge S₂, hS₄, ?_, hO₁.merge hO₂⟩, fun c hc => ?_⟩
  · calc (S₁.merge S₂).Perm (S₁ ++ S₂) := List.merge_perm_append _
      _ |>.Perm (L.take h ++ L.drop h) := hP₁.append hP₂
      _ = L := List.take_append_drop h L
  · have hl₁ : (L.take h).length = h := by simp; omega
    have hl₂ : (L.drop h).length = L.length - h := by simp
    have := hc.2
    rw [hk₄ c hc.2, hk₃ c (Or.inl hc.1), hk₂ c ⟨hc.1, by omega⟩, hk₁ c ⟨hc.1, by omega⟩]

variable {pSort pHalf pMerge pCopy : ℕ}

/-- Two lists, one after the other in the memory, are merged into the cells from fr and copied
back. -/
theorem join_ends (C : Procs P pSort pHalf pMerge pCopy)
    (hw : (lim.space : ℤ) ≤ lim.word) {d a fr h n : ℕ} {r : ℤ} {S₁ S₂ : List ℤ} {μ : ℕ → ℤ}
    (hl₁ : S₁.length = h) (hl₂ : S₂.length = n - h) (hh : h ≤ n) (hn : 1 ≤ n) (hS₁ : Seg μ a S₁)
    (hS₂ : Seg μ (a + h) S₂) (haf : a + n ≤ fr) (hfr : fr + n ≤ lim.space) (hd : d < lim.depth) :
    Ends lim P d (sortJoin pMerge pCopy) ⟨frame [n, a, fr, h, r], μ⟩ (56 * n + 34) fun σ' =>
      ∃ μ' : ℕ → ℤ, SameOutside μ μ' fr n ∧ Seg σ'.mem a (S₁.merge S₂) ∧
        SameOutside μ' σ'.mem a n := by
  have hlm : (S₁.merge S₂).length = n := by rw [List.length_merge]; omega
  -- merge(a, h, a + h, n - h, fr)
  have hmerge := merge_meets (d := d + 1) C.merge (a := a) (b := a + h) (dst := fr) (l := S₁)
    (r := S₂) ⟨hw, hS₁, hS₂, by omega, by omega, by omega, Or.inl (by omega), Or.inl (by omega)⟩
  rw [hl₁, hl₂, show h + (n - h) = n by omega] at hmerge
  light_call hmerge with _ μ₁ ⟨hseg, hk₁⟩
  -- copy(fr, a, n)
  light_call (copy_meets C.copy (src := fr) (dst := a) (n := n) hw (by omega) (by omega)
    (by omega)) with _ μ₂ ⟨hcopy, hk₂⟩
  exact ⟨μ₁, hk₁, fun i hi => (hcopy i (by omega)).trans (hseg i hi), hk₂⟩

/-- The body of sort, given that the procedure sorts the lists of at most half the length, rounded
up. -/
theorem body_ends (C : Procs P pSort pHalf pMerge pCopy)
    (hw : (lim.space : ℤ) ≤ lim.word) (h1 : (1 : ℤ) ≤ lim.word) {d a fr : ℕ} {L : List ℤ}
    {μ : ℕ → ℤ} (hseg : Seg μ a L) (haf : a + L.length ≤ fr) (hfr : fr + L.length ≤ lim.space)
    (hd : d < lim.depth)
    (ih : ∀ (a' : ℕ) (L' : List ℤ) (μ' : ℕ → ℤ), 1 < L.length → 2 * L'.length ≤ L.length + 1 →
      Seg μ' a' L' → a' + L'.length ≤ fr →
      Meets lim P pSort (d + 1) [L'.length, a', fr] μ' (sortTime L'.length) fun _ =>
        Sorted μ' a' fr L') :
    Ends lim P d (sortBody pSort pHalf pMerge pCopy) ⟨frame [L.length, a, fr], μ⟩
      (sortTime L.length) fun σ' => Sorted μ a fr L σ'.mem := by
  -- if 1 < n
  refine Ends.iteLast (fun hc => ?_) (fun hc => Ends.skip (sorted_refl hseg (by simpa using hc)))
    (hT := by simp [sortTime])
  have hn : 1 < L.length := by simpa using hc
  have htime := time_split hn
  have hhalf := half_meets (d := d + 1) C.half μ (h := L.length)
    (le_trans (by exact_mod_cast (by omega : L.length + 1 ≤ lim.space)) hw)
  have hlt : (L.length + 1) / 2 < L.length := by omega
  have hpos : 1 ≤ (L.length + 1) / 2 := by omega
  have htwice : 2 * ((L.length + 1) / 2) ≤ L.length + 1 := by omega
  have htwice' : L.length ≤ 2 * ((L.length + 1) / 2) := by omega
  generalize (L.length + 1) / 2 = h at *
  have hl₁ : (L.take h).length = h := by simp; omega
  have hl₂ : (L.drop h).length = L.length - h := by simp
  -- h := half(n)
  light_call hhalf with _ μ₀ ⟨rfl, hμ₀⟩
  obtain rfl : μ = μ₀ := hμ₀.symm
  -- sort(h, a, fr)
  have hsort₁ := ih a (L.take h) μ hn (by omega) (hseg.take h) (by omega)
  rw [hl₁] at hsort₁
  light_call hsort₁ with _ μ₁ ⟨⟨S₁, hS₁, hP₁, hO₁⟩, hk₁⟩
  have hseg₂ : Seg μ₁ (a + h) (L.drop h) :=
    (hseg.drop h).congr fun i hi => hk₁ _ ⟨by omega, Or.inr (by omega)⟩
  -- sort(n - h, a + h, fr)
  have hsort₂ := ih (a + h) (L.drop h) μ₁ hn (by omega) hseg₂ (by omega)
  rw [hl₂] at hsort₂
  light_call hsort₂ with _ μ₂ ⟨⟨S₂, hS₂, hP₂, hO₂⟩, hk₂⟩
  have hlS₁ := hP₁.length_eq
  have hS₁' : Seg μ₂ a S₁ := hS₁.congr fun i hi => hk₂ _ ⟨by omega, Or.inl (by omega)⟩
  -- merge and copy
  refine (join_ends C hw (hP₁.length_eq.trans hl₁) (hP₂.length_eq.trans hl₂) hlt.le hn.le hS₁' hS₂
    haf hfr hd).mono (by light_time) ?_
  rintro _ ⟨μ₃, hk₃, hS₄, hk₄⟩
  exact sorted_merge hlt.le hP₁ hO₁ hk₁ hP₂ hO₂ hk₂ hk₃ hS₄ hk₄

/-- **sort(n, a, fr)** leaves a sorted permutation of the list at a.  Of the cells below fr only the
n cells from a may change; the n cells from fr are used. -/
theorem _root_.Light.sort_meets (C : Procs P pSort pHalf pMerge pCopy)
    (hw : (lim.space : ℤ) ≤ lim.word) (h1 : (1 : ℤ) ≤ lim.word) {a fr : ℕ} {L : List ℤ} {μ : ℕ → ℤ}
    (hseg : Seg μ a L) (haf : a + L.length ≤ fr) (hfr : fr + L.length ≤ lim.space) :
    ∀ d, d + Nat.clog 2 L.length + 1 ≤ lim.depth →
      Meets lim P pSort d [L.length, a, fr] μ (sortTime L.length) fun _ => Sorted μ a fr L := by
  induction hn : L.length using Nat.strong_induction_on generalizing a L μ with
  | _ n ih =>
    subst hn
    intro d hd
    refine Meets.of_body C.sort (body_ends C hw h1 hseg haf hfr (by omega)
      fun a' L' μ' hn hhalf hseg' haf' =>
        ih L'.length (by omega) hseg' haf' (by omega) rfl (d + 1) ?_)
    -- one level of calls fewer for half the length
    have hclog : Nat.clog 2 L.length = Nat.clog 2 ((L.length + 1) / 2) + 1 := by
      simpa using Nat.clog_of_two_le (b := 2) (by norm_num) hn
    have := Nat.clog_mono_right 2 (by omega : L'.length ≤ (L.length + 1) / 2)
    omega

end MergeSort

end Light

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
# ModA1pNI: small arithmetic procedures (powers of two, floor division by a search)
-/

namespace APSPResearch
namespace Modular

open Light

/-- `pow2(k)`: locals `0 k`, `1` the power, `2` the counter; returns `2^k`. -/
def niPow2Body : Stmt :=
  .set 1 (k 1) ;;
  Stmt.for 2 (v 0) (.set 1 (v 1 +' v 1)) ;;
  .set 0 (v 1)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem niPow2_meets {p : ℕ} (hp : P[p]? = some niPow2Body) {μ : ℕ → ℤ} {k : ℕ}
    (hk : (2 ^ k : ℤ) ≤ lim.word) :
    Meets lim P p d [(k : ℤ)] μ (15 * k + 30) fun r μ' => r = (2 ^ k : ℕ) ∧ μ' = μ := by
  refine .of_body hp ?_
  unfold niPow2Body
  have hk1 : (1 : ℤ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hkk : (k : ℤ) ≤ 2 ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  light_set 1
  refine Ends.next (k * (1 + 4 + 7) + 1 + 5) (Ends.for (I := fun j σ => σ.loc = frame [k, ((2 ^ j : ℕ) : ℤ), j] ∧ σ.mem = μ)
    k 4 ?_ ?_ ?_ ?_ (by omega) (by simp [Expr.cost])) ?_
  · refine ⟨?_, rfl⟩
    simp only [update_frame_setLocal, setLocal]; simp
  · rintro j ⟨loc, mem⟩ hj hc ⟨hl, hm⟩
    simp only at hl hm hc
    subst hl hm
    have h2 : (2 ^ (j + 1) : ℤ) ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hj
    have e : ((2 ^ (j + 1) : ℕ) : ℤ) = ((2 ^ j : ℕ) : ℤ) + ((2 ^ j : ℕ) : ℤ) := by push_cast; ring
    have hb : ((2 ^ (j + 1) : ℕ) : ℤ) ≤ lim.word := by push_cast; omega
    have hb0 : (0 : ℤ) ≤ ((2 ^ j : ℕ) : ℤ) := by positivity
    have hb1 : (0 : ℤ) ≤ ((2 : ℕ) : ℤ) ^ j := by positivity
    have hb2 : (0 : ℤ) ≤ (2 : ℤ) ^ j := by positivity
    light_set ((2 ^ (j + 1) : ℕ) : ℤ) using e, hb, hb0
    refine ⟨by simp [frame], ?_, rfl⟩
    simp only [update_frame_setLocal, setLocal]
    simp
  · rintro ⟨loc, mem⟩ hc ⟨hl, hm⟩
    simp only at hl hm hc
    subst hl hm
    light_set ((2 ^ k : ℕ) : ℤ)
    refine ⟨by simp [frame, setLocal], rfl⟩
  · rintro j ⟨loc, mem⟩ hj hl2 ⟨hl, hm⟩
    simp only at hl hm hl2
    subst hl
    light_side
  · simp only [Expr.cost]; omega

end Modular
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
# ModA1sPA: arithmetic routines (native)

`paQdiv` (floor division by counting up), `paPow2` (`2^e`), `paLog17` (`Nat.log 17 (2^e)`).
Each leaves the memory as it is.
-/

namespace APSPResearch
namespace Modular

open Light

/-- `paPow2(e)`: `2^e`; locals `1` power, `2` counter. -/
def paPow2Body : Stmt :=
  .set 1 (k 1) ;;
  .set 2 (k 0) ;;
  .while (v 2 <' v 0) (
    .set 1 (v 1 +' v 1) ;;
    .set 2 (v 2 +' k 1)) ;;
  .set 0 (v 1)

theorem paPow2_meets {lim : Limits} {P : Program} {d p : ℕ} (hp : P[p]? = some paPow2Body)
    (μ : ℕ → ℤ) {e : ℕ} (hword : ((2 ^ e + e + 1 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(e : ℤ)] μ (30 * e + 30)
      fun r μ' => r = ((2 ^ e : ℕ) : ℤ) ∧ μ' = μ := by
  refine .of_body hp ?_
  unfold paPow2Body
  have he : e < 2 ^ e := Nat.lt_two_pow_self
  light_set 1
  light_set 0
  refine Ends.next (30 * e + 20)
    (Ends.whileBlock (fun i σ => σ = ⟨frame [(e : ℤ), ((2 ^ i : ℕ) : ℤ), i], μ⟩)
      e (by simp) ?round ?done (by simp only [Cond.cost, Expr.cost, Stmt.blockCost]; omega)) ?tm
  case round =>
    rintro i _ hi rfl
    have h2 : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by ring
    have h1 : 2 ^ i + 2 ^ i ≤ 2 ^ e := by
      rw [← h2]; exact Nat.pow_le_pow_right (by norm_num) hi
    rw [h2]
    generalize 2 ^ i = a at h1 ⊢
    have : (i : ℤ) < e := by exact_mod_cast hi
    exact ⟨by light_side, by light_side, by light_side, by simp [update_frame_setLocal]⟩
  case done =>
    rintro _ rfl
    generalize 2 ^ e = Pw at *
    refine ⟨by light_side, by light_side, ?_⟩
    light_set (Pw : ℤ)
    exact ⟨rfl, rfl⟩
  case tm => simp only [Expr.cost]; omega

end Modular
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

@[expose] public section


/-!
# ModA1sK: memory-free floor division (`a1sKQBody`)

`kq(a, b) = a / b` (`b ≥ 1`) by shift-and-subtract without a table: each round doubles `b` up to
the largest `b·2^i ≤ r` and subtracts it.
Time `30 (size(a/b) + 1)^2`.
-/

namespace APSPResearch
namespace Modular

open Light

/-- `kq(a, b)`; locals `0 a`, `1 b`, `2 q`, `3 r`, `4 t = b 2^i`, `5 s = 2^i`. -/
def a1sKQBody : Stmt :=
  .set 2 (k 0) ;; .set 3 (v 0) ;;
  .while (v 1 ≤' v 3) (
    .set 4 (v 1) ;; .set 5 (k 1) ;;
    .while (v 4 +' v 4 ≤' v 3) (.set 4 (v 4 +' v 4) ;; .set 5 (v 5 +' v 5)) ;;
    .set 3 (v 3 -' v 4) ;; .set 2 (v 2 +' v 5)) ;;
  .set 0 (v 2)

/-- Time of `kq` for a quotient of `S` bits. -/
def a1sKQT (S : ℕ) : ℕ := 30 * (S + 1) ^ 2

theorem a1sKQ_log_facts {r b : ℕ} (hb : 1 ≤ b) (hbr : b ≤ r) :
    b * 2 ^ Nat.log 2 (r / b) ≤ r ∧ r < b * 2 ^ (Nat.log 2 (r / b) + 1) := by
  have h1 : 1 ≤ r / b := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have h2 : 2 ^ Nat.log 2 (r / b) ≤ r / b := Nat.pow_log_le_self 2 (by omega)
  have h3 : r / b < 2 ^ (Nat.log 2 (r / b) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  constructor
  · calc b * 2 ^ Nat.log 2 (r / b) ≤ b * (r / b) := Nat.mul_le_mul_left _ h2
      _ ≤ r := Nat.mul_div_le r b
  · have := Nat.lt_mul_div_succ r (show 0 < b by omega)
    calc r < b * (r / b + 1) := this
      _ ≤ b * 2 ^ (Nat.log 2 (r / b) + 1) := Nat.mul_le_mul_left _ (by omega)

/-- The inner doubling loop. -/
theorem a1sKQ_inner {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ} {a b q r : ℕ}
    (hb : 1 ≤ b) (hbr : b ≤ r) (hra : r ≤ a) (hw : (2 * a + 2 : ℤ) ≤ lim.word) :
    Ends lim P d (.while (v 4 +' v 4 ≤' v 3) (.set 4 (v 4 +' v 4) ;; .set 5 (v 5 +' v 5)))
      ⟨frame [(a : ℤ), b, q, r, b, 1], μ⟩ (16 * Nat.log 2 (r / b) + 8) fun σ =>
        σ = ⟨frame [(a : ℤ), b, q, r, ((b * 2 ^ Nat.log 2 (r / b) : ℕ) : ℤ),
          ((2 ^ Nat.log 2 (r / b) : ℕ) : ℤ)], μ⟩ := by
  obtain ⟨hl1, hl2⟩ := a1sKQ_log_facts hb hbr
  set n := Nat.log 2 (r / b) with hn
  clear_value n
  refine Ends.whileBlock (fun j σ => σ = ⟨frame [(a : ℤ), b, q, r, ((b * 2 ^ j : ℕ) : ℤ),
      ((2 ^ j : ℕ) : ℤ)], μ⟩) n (by simp) ?round ?done
      (by simp only [Cond.cost, Expr.cost, Stmt.blockCost]; omega)
  case round =>
    rintro j _ hj rfl
    have h2 : b * 2 ^ (j + 1) = b * 2 ^ j + b * 2 ^ j := by ring
    have h2' : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by ring
    have h1 : b * 2 ^ j + b * 2 ^ j ≤ r := by
      rw [← h2]
      exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hj)) hl1
    have h3 : 2 ^ j ≤ b * 2 ^ j := Nat.le_mul_of_pos_left _ (by omega)
    rw [h2, h2']
    generalize b * 2 ^ j = t at h1 h3 ⊢
    generalize 2 ^ j = s at h1 h3 ⊢
    exact ⟨by light_side, by light_side, by light_side, by simp [update_frame_setLocal]⟩
  case done =>
    rintro _ rfl
    have h2 : b * 2 ^ (n + 1) = b * 2 ^ n + b * 2 ^ n := by ring
    rw [h2] at hl2
    have h3 : 2 ^ n ≤ b * 2 ^ n := Nat.le_mul_of_pos_left _ (by omega)
    generalize b * 2 ^ n = t at hl1 hl2 h3 ⊢
    refine ⟨by light_side, ?_, rfl⟩
    rw [Cond.holds_le]
    simp only [Expr.val, Op.eval, frame, List.getD_cons_succ, List.getD_cons_zero]
    omega

theorem a1sKQ_meets {lim : Limits} {P : Program} {d p : ℕ} (hp : P[p]? = some a1sKQBody)
    (μ : ℕ → ℤ) {a b : ℕ} (hb : 1 ≤ b) (hw : (2 * a + 2 : ℤ) ≤ lim.word) :
    Meets lim P p d [(a : ℤ), b] μ (a1sKQT (Nat.size (a / b)))
      fun r μ' => r = ((a / b : ℕ) : ℤ) ∧ μ' = μ := by
  refine .of_body hp ?_
  unfold a1sKQBody a1sKQT
  set S := Nat.size (a / b) with hS
  have hlog : ∀ r, r ≤ a → b ≤ r → Nat.log 2 (r / b) < S := by
    intro r hr hbr
    have h1 : 1 ≤ r / b := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    have h2 : 2 ^ Nat.log 2 (r / b) ≤ r / b := Nat.pow_log_le_self 2 (by omega)
    have h3 : r / b ≤ a / b := Nat.div_le_div_right hr
    have h4 : a / b < 2 ^ S := Nat.lt_size_self _
    by_contra hc
    have : 2 ^ S ≤ 2 ^ Nat.log 2 (r / b) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  light_set 0
  light_set (a : ℤ)
  refine Ends.next (16 * S * S + 26 * S + 6)
    (Ends.whileVariant (fun σ => ∃ q r t s : ℕ, σ = ⟨frame [(a : ℤ), b, q, r, t, s], μ⟩ ∧
        q * b + r = a)
      (fun σ => Nat.size ((σ.loc 3).toNat / b)) (16 * S + 20)
      ⟨0, a, 0, 0, by simpa using (frame_append_zeros [(a : ℤ), b, 0, a] 2).symm, by ring⟩
      ?safe ?round ?done ?tm) ?rest
  case safe =>
    rintro _ ⟨q, r, t, s, rfl, hqr⟩
    light_side
  case round =>
    rintro _ ⟨q, r, t, s, rfl, hqr⟩ hc
    rw [Cond.holds_le] at hc
    simp only [Expr.val, frame, List.getD_cons_succ, List.getD_cons_zero] at hc
    have hbr : b ≤ r := by exact_mod_cast hc
    have hra : r ≤ a := by nlinarith
    have hn := hlog r hra hbr
    obtain ⟨hl1, hl2⟩ := a1sKQ_log_facts hb hbr
    light_set (b : ℤ)
    light_set 1
    have hfr : frame (setLocal (setLocal [(a : ℤ), b, q, r, t, s] 4 b) 5 1) =
        frame [(a : ℤ), b, q, r, b, 1] := by simp [setLocal]
    rw [hfr]
    refine Ends.pieceThen (a1sKQ_inner hb hbr hra hw) ?_
    rintro _ rfl
    set n := Nat.log 2 (r / b) with hn'
    have hl2' : r < 2 * (b * 2 ^ n) := by
      have : b * 2 ^ (n + 1) = 2 * (b * 2 ^ n) := by ring
      omega
    have hqe : (q + 2 ^ n) * b = q * b + b * 2 ^ n := by ring
    have hq : (q + 2 ^ n) * b ≤ a := by omega
    have hqa : q + 2 ^ n ≤ a := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hq
    have hT' : (2 ^ n) * b = b * 2 ^ n := by ring
    have hsT : 2 ^ n ≤ b * 2 ^ n := Nat.le_mul_of_pos_left _ (by omega)
    generalize hT : b * 2 ^ n = T at hl1 hl2' hq hT' hqe hsT
    have hTr : T ≤ r := hl1
    have hrT : r - T < T := by omega
    have hsz : Nat.size ((r - T) / b) < Nat.size (r / b) := by
      have h1 : (r - T) / b < 2 ^ n := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [hT']; omega
      have h2 : 2 ^ n ≤ r / b := by
        rw [Nat.le_div_iff_mul_le (by omega)]; omega
      have h3 : Nat.size ((r - T) / b) ≤ n := Nat.size_le.2 h1
      have h4 : n < Nat.size (r / b) := Nat.lt_size.2 h2
      omega
    generalize 2 ^ n = s at hqe hq hqa hT' hsT
    light_set ((r - T : ℕ) : ℤ)
    light_set ((q + s : ℕ) : ℤ)
    refine ⟨⟨q + s, r - T, T, s, by simp [setLocal], ?_⟩, ?_⟩
    · omega
    · simpa only [frame, setLocal, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]
        using hsz
  case done =>
    rintro _ ⟨q, r, t, s, rfl, hqr⟩ hc
    rw [Cond.holds_le] at hc
    simp only [Expr.val, frame, List.getD_cons_succ, List.getD_cons_zero] at hc
    have hbr : r < b := by exact_mod_cast (not_le.1 hc)
    have hq : a / b = q := by
      rw [← hqr, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hbr]; ring
    have hqa : q ≤ a := by rw [← hq]; exact Nat.div_le_self _ _
    light_set (q : ℤ)
    exact ⟨by simp [hq], rfl⟩
  case tm =>
    simp only [frame, setLocal, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast,
      Cond.cost, Expr.cost]
    rw [← hS]; nlinarith
  case rest =>
    simp only [Expr.cost]
    have : (S + 1) ^ 2 = S * S + 2 * S + 1 := by ring
    have h2 : 16 * S * S = 16 * (S * S) := by ring
    rw [this, h2]; generalize S * S = Q; omega

end Modular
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
# ModA1sK: base-17 digit dot products and powers of 17 (for `gam`)

* `dot(base, y, n) = Σ_{c<n} μ[base + c] · (y / 17^c % 17)` (memory-free, `kq` per digit).
* `pow17(e) = 17^e`.
-/

namespace APSPResearch
namespace Modular

open Light

theorem a1sKQT_size_mono {a b : ℕ} (h : a ≤ b) : a1sKQT (Nat.size a) ≤ a1sKQT (Nat.size b) := by
  unfold a1sKQT; gcongr; exact Nat.size_le_size h

/-- `pow17(e)`: `17^e`; locals `1` power, `2` counter. -/
def a1sKPow17Body : Stmt :=
  .set 1 (k 1) ;;
  .set 2 (k 0) ;;
  .while (v 2 <' v 0) (
    .set 1 (v 1 *' k 17) ;;
    .set 2 (v 2 +' k 1)) ;;
  .set 0 (v 1)

theorem a1sKPow17_meets {lim : Limits} {P : Program} {d p : ℕ} (hp : P[p]? = some a1sKPow17Body)
    (μ : ℕ → ℤ) {e : ℕ} (hword : ((17 ^ e + e + 20 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(e : ℤ)] μ (30 * e + 30)
      fun r μ' => r = ((17 ^ e : ℕ) : ℤ) ∧ μ' = μ := by
  refine .of_body hp ?_
  unfold a1sKPow17Body
  have he : e < 17 ^ e := Nat.lt_pow_self (by norm_num)
  light_set 1
  light_set 0
  refine Ends.next (30 * e + 20)
    (Ends.whileBlock (fun i σ => σ = ⟨frame [(e : ℤ), ((17 ^ i : ℕ) : ℤ), i], μ⟩)
      e (by simp) ?round ?done (by simp only [Cond.cost, Expr.cost, Stmt.blockCost]; omega)) ?tm
  case round =>
    rintro i _ hi rfl
    have h2 : 17 ^ (i + 1) = 17 ^ i * 17 := by ring
    have h1 : 17 ^ i * 17 ≤ 17 ^ e := by
      rw [← h2]; exact Nat.pow_le_pow_right (by norm_num) hi
    rw [h2]
    generalize 17 ^ i = a at h1 ⊢
    have : (i : ℤ) < e := by exact_mod_cast hi
    exact ⟨by light_side, by light_side, by light_side, by simp [update_frame_setLocal]⟩
  case done =>
    rintro _ rfl
    generalize 17 ^ e = Pw at *
    refine ⟨by light_side, by light_side, ?_⟩
    light_set (Pw : ℤ)
    exact ⟨rfl, rfl⟩
  case tm => simp only [Expr.cost]; omega

end Modular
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
# W16(a) affine kind RAM, layout writer: the header of the layout record (`ModSr2LayAffineKindRamFrLh`)

Prefix `sr2lakrfl`. `sr2lakrflHBody iP2 iP17`, args `[LAY, TOT, nB, rad]`, reads the 19 column
totals `TOT[c] = t c` (`c < 17`: the per-type fields `nF, nO, rho, nJ, ap, sp, rl, tp, rt, uS, uT,
fS, oS, fT, oT, FW, OW·2^(ap+tp)`; `17`: `dX`; `18`: `dZ`) and writes the 28-word header
`sr2lakrflHdrOf t nB rad` at `LAY` (`sr2lakrflH_meets`), i.e.
`[nB, dX, dZ, AP, SP, RL, TP, RT, mF, mO, RHO, dIn, OffP, OffT, OffFF, OffOF, ND, rad, labS, labT,
FFW, US, OS, FS, UT, OT, FT, JT]`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Hdr

variable (t : ℕ → ℕ)

def sr2lakrflDIn : ℕ := t 17 + t 18 + (t 4 + t 5 + t 6) + (t 7 + t 8)
def sr2lakrflOffP : ℕ := t 0 * t 17
def sr2lakrflOffT : ℕ := sr2lakrflOffP t + t 2 * sr2lakrflDIn t
def sr2lakrflOffFF : ℕ := sr2lakrflOffT t + t 5 * t 17
def sr2lakrflLabS : ℕ := 2 ^ t 4 * 17 ^ t 5 * 2 ^ t 6
def sr2lakrflLabT : ℕ := 2 ^ t 7 * 2 ^ t 8
def sr2lakrflOffOF : ℕ := sr2lakrflOffFF t + sr2lakrflLabS t * t 15
def sr2lakrflND : ℕ := sr2lakrflOffOF t + t 16

/-- The header from the column totals. -/
def sr2lakrflHdrOf (nB rad : ℕ) : List ℕ :=
  [nB, t 17, t 18, t 4, t 5, t 6, t 7, t 8, t 0, t 1, t 2, sr2lakrflDIn t, sr2lakrflOffP t,
    sr2lakrflOffT t, sr2lakrflOffFF t, sr2lakrflOffOF t, sr2lakrflND t, rad, sr2lakrflLabS t,
    sr2lakrflLabT t, t 15, t 9, t 12, t 11, t 10, t 14, t 13, t 3]

end Hdr

/-- The header procedure. Locals: `0 LAY, 1 TOT, 2 nB, 3 rad, 4 dX, 5 dZ, 6 AP, 7 SP, 8 RL,
9 TP, 10 RT, 11 mF, 12 mO, 13 RHO, 14 dIn, 15 OffP, 16 OffT, 17 OffFF, 18 2^AP, 19 17^SP,
20 2^RL, 21 labS, 22 2^TP, 23 2^RT, 24 labT, 25 FFW, 26 OffOF, 27 ND, 28..34 US, OS, FS, UT, OT, FT, JT`. -/
def sr2lakrflHBody (iP2 iP17 : ℕ) : Stmt :=
  .set 4 (M (v 1 +' k 17)) ;; .set 5 (M (v 1 +' k 18)) ;; .set 6 (M (v 1 +' k 4)) ;;
  .set 7 (M (v 1 +' k 5)) ;; .set 8 (M (v 1 +' k 6)) ;; .set 9 (M (v 1 +' k 7)) ;;
  .set 10 (M (v 1 +' k 8)) ;; .set 11 (M (v 1)) ;; .set 12 (M (v 1 +' k 1)) ;;
  .set 13 (M (v 1 +' k 2)) ;;
  .set 14 (v 4 +' v 5 +' (v 6 +' v 7 +' v 8) +' (v 9 +' v 10)) ;;
  .set 15 (v 11 *' v 4) ;; .set 16 (v 15 +' v 13 *' v 14) ;; .set 17 (v 16 +' v 7 *' v 4) ;;
  .call iP2 [v 6] 18 ;; .call iP17 [v 7] 19 ;; .call iP2 [v 8] 20 ;;
  .set 21 (v 18 *' v 19 *' v 20) ;;
  .call iP2 [v 9] 22 ;; .call iP2 [v 10] 23 ;; .set 24 (v 22 *' v 23) ;;
  .set 25 (M (v 1 +' k 15)) ;; .set 26 (v 17 +' v 21 *' v 25) ;;
  .set 27 (v 26 +' M (v 1 +' k 16)) ;;
  .set 28 (M (v 1 +' k 9)) ;; .set 29 (M (v 1 +' k 12)) ;; .set 30 (M (v 1 +' k 11)) ;;
  .set 31 (M (v 1 +' k 10)) ;; .set 32 (M (v 1 +' k 14)) ;; .set 33 (M (v 1 +' k 13)) ;;
  .set 34 (M (v 1 +' k 3)) ;;
  .store (v 0) (v 2) ;; .store (v 0 +' k 1) (v 4) ;; .store (v 0 +' k 2) (v 5) ;;
  .store (v 0 +' k 3) (v 6) ;; .store (v 0 +' k 4) (v 7) ;; .store (v 0 +' k 5) (v 8) ;;
  .store (v 0 +' k 6) (v 9) ;; .store (v 0 +' k 7) (v 10) ;; .store (v 0 +' k 8) (v 11) ;;
  .store (v 0 +' k 9) (v 12) ;; .store (v 0 +' k 10) (v 13) ;; .store (v 0 +' k 11) (v 14) ;;
  .store (v 0 +' k 12) (v 15) ;; .store (v 0 +' k 13) (v 16) ;; .store (v 0 +' k 14) (v 17) ;;
  .store (v 0 +' k 15) (v 26) ;; .store (v 0 +' k 16) (v 27) ;; .store (v 0 +' k 17) (v 3) ;;
  .store (v 0 +' k 18) (v 21) ;; .store (v 0 +' k 19) (v 24) ;; .store (v 0 +' k 20) (v 25) ;;
  .store (v 0 +' k 21) (v 28) ;; .store (v 0 +' k 22) (v 29) ;; .store (v 0 +' k 23) (v 30) ;;
  .store (v 0 +' k 24) (v 31) ;; .store (v 0 +' k 25) (v 32) ;; .store (v 0 +' k 26) (v 33) ;;
  .store (v 0 +' k 27) (v 34) ;;
  .set 0 (k 0)

/-- Time of the header procedure. -/
def sr2lakrflHT (t : ℕ → ℕ) : ℕ := 30 * (t 4 + t 5 + t 6 + t 7 + t 8) + 600

set_option maxHeartbeats 16000000 in
/-- **The header procedure meets** its contract. -/
theorem sr2lakrflH_meets {lim : Limits} {P : Program} {p d iP2 iP17 : ℕ}
    (hp : P[p]? = some (sr2lakrflHBody iP2 iP17)) (h2 : P[iP2]? = some paPow2Body)
    (h17 : P[iP17]? = some a1sKPow17Body)
    {μ : ℕ → ℤ} {LAY TOT nB rad Wb : ℕ} {t : ℕ → ℕ}
    (ht : ∀ c < 19, μ (TOT + c) = (t c : ℤ))
    (hWb : ∀ x ∈ sr2lakrflHdrOf t nB rad, x ≤ Wb) (hw : ((2 * Wb + 21 : ℕ) : ℤ) ≤ lim.word)
    (hsp1 : TOT + 19 ≤ lim.space) (hsp2 : LAY + 28 ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth) :
    Meets lim P p d [(LAY : ℤ), (TOT : ℤ), (nB : ℤ), (rad : ℤ)] μ (sr2lakrflHT t)
      (fun _ μ' => Seg μ' LAY ((sr2lakrflHdrOf t nB rad).map fun x : ℕ => (x : ℤ)) ∧
        ∀ a, (a < LAY ∨ LAY + 28 ≤ a) → μ' a = μ a) := by
  refine Meets.of_body hp ?_
  unfold sr2lakrflHBody sr2lakrflHT
  have hB := hWb
  simp only [sr2lakrflHdrOf, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hB
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, b24, b25, b26, b27⟩ := hB
  have l0 : μ (((TOT : ℤ)).toNat) = (t 0 : ℤ) := by rw [Int.toNat_natCast]; exact ht 0 (by norm_num)
  have lc : ∀ c : ℕ, c < 19 → μ (((TOT : ℤ) + (c : ℤ)).toNat) = (t c : ℤ) := fun c hc => by
    rw [show ((TOT : ℤ) + (c : ℤ)).toNat = TOT + c by omega]; exact ht c hc
  have l1 := lc 1 (by norm_num); have l2 := lc 2 (by norm_num); have l3 := lc 3 (by norm_num)
  have l4 := lc 4 (by norm_num); have l5 := lc 5 (by norm_num); have l6 := lc 6 (by norm_num)
  have l7 := lc 7 (by norm_num); have l8 := lc 8 (by norm_num); have l9 := lc 9 (by norm_num)
  have l10 := lc 10 (by norm_num); have l11 := lc 11 (by norm_num)
  have l12 := lc 12 (by norm_num); have l13 := lc 13 (by norm_num)
  have l14 := lc 14 (by norm_num); have l15 := lc 15 (by norm_num)
  have l16 := lc 16 (by norm_num); have l17 := lc 17 (by norm_num)
  have l18 := lc 18 (by norm_num)
  have m1 : μ (TOT + 1) = (t 1 : ℤ) := ht 1 (by norm_num)
  have m2 : μ (TOT + 2) = (t 2 : ℤ) := ht 2 (by norm_num)
  have m3 : μ (TOT + 3) = (t 3 : ℤ) := ht 3 (by norm_num)
  have m4 : μ (TOT + 4) = (t 4 : ℤ) := ht 4 (by norm_num)
  have m5 : μ (TOT + 5) = (t 5 : ℤ) := ht 5 (by norm_num)
  have m6 : μ (TOT + 6) = (t 6 : ℤ) := ht 6 (by norm_num)
  have m7 : μ (TOT + 7) = (t 7 : ℤ) := ht 7 (by norm_num)
  have m8 : μ (TOT + 8) = (t 8 : ℤ) := ht 8 (by norm_num)
  have m9 : μ (TOT + 9) = (t 9 : ℤ) := ht 9 (by norm_num)
  have m10 : μ (TOT + 10) = (t 10 : ℤ) := ht 10 (by norm_num)
  have m11 : μ (TOT + 11) = (t 11 : ℤ) := ht 11 (by norm_num)
  have m12 : μ (TOT + 12) = (t 12 : ℤ) := ht 12 (by norm_num)
  have m13 : μ (TOT + 13) = (t 13 : ℤ) := ht 13 (by norm_num)
  have m14 : μ (TOT + 14) = (t 14 : ℤ) := ht 14 (by norm_num)
  have m15 : μ (TOT + 15) = (t 15 : ℤ) := ht 15 (by norm_num)
  have m16 : μ (TOT + 16) = (t 16 : ℤ) := ht 16 (by norm_num)
  have m17 : μ (TOT + 17) = (t 17 : ℤ) := ht 17 (by norm_num)
  have m18 : μ (TOT + 18) = (t 18 : ℤ) := ht 18 (by norm_num)
  push_cast at l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18
  -- the arithmetic facts
  have eDIn : ((sr2lakrflDIn t : ℕ) : ℤ) = (t 17 : ℤ) + t 18 + (t 4 + t 5 + t 6) + (t 7 + t 8) := by
    unfold sr2lakrflDIn; push_cast; ring
  have eOffP : ((sr2lakrflOffP t : ℕ) : ℤ) = (t 0 : ℤ) * (t 17 : ℤ) := by
    unfold sr2lakrflOffP; push_cast; ring
  have eOffT : ((sr2lakrflOffT t : ℕ) : ℤ) =
      ((sr2lakrflOffP t : ℕ) : ℤ) + (t 2 : ℤ) * ((sr2lakrflDIn t : ℕ) : ℤ) := by
    unfold sr2lakrflOffT; push_cast; ring
  have eOffFF : ((sr2lakrflOffFF t : ℕ) : ℤ) =
      ((sr2lakrflOffT t : ℕ) : ℤ) + (t 5 : ℤ) * (t 17 : ℤ) := by
    unfold sr2lakrflOffFF; push_cast; ring
  have eLabS : ((sr2lakrflLabS t : ℕ) : ℤ) =
      ((2 ^ t 4 : ℕ) : ℤ) * ((17 ^ t 5 : ℕ) : ℤ) * ((2 ^ t 6 : ℕ) : ℤ) := by
    unfold sr2lakrflLabS; push_cast; ring
  have eLabT : ((sr2lakrflLabT t : ℕ) : ℤ) = ((2 ^ t 7 : ℕ) : ℤ) * ((2 ^ t 8 : ℕ) : ℤ) := by
    unfold sr2lakrflLabT; push_cast; ring
  have eOffOF : ((sr2lakrflOffOF t : ℕ) : ℤ) =
      ((sr2lakrflOffFF t : ℕ) : ℤ) + ((sr2lakrflLabS t : ℕ) : ℤ) * (t 15 : ℤ) := by
    unfold sr2lakrflOffOF; push_cast; ring
  have eND : ((sr2lakrflND t : ℕ) : ℤ) = ((sr2lakrflOffOF t : ℕ) : ℤ) + (t 16 : ℤ) := by
    unfold sr2lakrflND; push_cast; ring
  have n1 : (0 : ℤ) ≤ (t 2 : ℤ) * ((sr2lakrflDIn t : ℕ) : ℤ) := by positivity
  have n2 : (0 : ℤ) ≤ (t 5 : ℤ) * (t 17 : ℤ) := by positivity
  have n3 : (0 : ℤ) ≤ ((sr2lakrflLabS t : ℕ) : ℤ) * (t 15 : ℤ) := by positivity
  have n4 : (0 : ℤ) ≤ (t 0 : ℤ) * (t 17 : ℤ) := by positivity
  -- powers
  have p4 : 2 ^ t 4 * 17 ^ t 5 ≤ sr2lakrflLabS t :=
    Nat.le_mul_of_pos_right _ (by positivity)
  have p4a : 2 ^ t 4 ≤ 2 ^ t 4 * 17 ^ t 5 := Nat.le_mul_of_pos_right _ (by positivity)
  have p5 : 17 ^ t 5 ≤ 2 ^ t 4 * 17 ^ t 5 := Nat.le_mul_of_pos_left _ (by positivity)
  have p6 : 2 ^ t 6 ≤ sr2lakrflLabS t := Nat.le_mul_of_pos_left _ (Nat.mul_pos
    (by positivity) (by positivity))
  have p7 : 2 ^ t 7 ≤ sr2lakrflLabT t := Nat.le_mul_of_pos_right _ (by positivity)
  have p8 : 2 ^ t 8 ≤ sr2lakrflLabT t := Nat.le_mul_of_pos_left _ (by positivity)
  have q4 : t 4 < 2 ^ t 4 := Nat.lt_two_pow_self
  have q5 : t 5 < 17 ^ t 5 := Nat.lt_pow_self (by norm_num)
  have q6 : t 6 < 2 ^ t 6 := Nat.lt_two_pow_self
  have q7 : t 7 < 2 ^ t 7 := Nat.lt_two_pow_self
  have q8 : t 8 < 2 ^ t 8 := Nat.lt_two_pow_self
  have e45 : ((2 ^ t 4 : ℕ) : ℤ) * ((17 ^ t 5 : ℕ) : ℤ) = ((2 ^ t 4 * 17 ^ t 5 : ℕ) : ℤ) := by
    push_cast; ring
  have hwn : ∀ x : ℕ, x ≤ 2 * Wb + 21 → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hw
  ram_light_begin
  ram_light_set (t 17 : ℤ) using l17, m17
  ram_light_set (t 18 : ℤ) using l18, m18
  ram_light_set (t 4 : ℤ) using l4, m4
  ram_light_set (t 5 : ℤ) using l5, m5
  ram_light_set (t 6 : ℤ) using l6, m6
  ram_light_set (t 7 : ℤ) using l7, m7
  ram_light_set (t 8 : ℤ) using l8, m8
  have l0' : μ TOT = (t 0 : ℤ) := ht 0 (by norm_num)
  ram_light_set (t 0 : ℤ) using l0, l0'
  ram_light_set (t 1 : ℤ) using l1, m1
  ram_light_set (t 2 : ℤ) using l2, m2
  ram_light_set ((sr2lakrflDIn t : ℕ) : ℤ) using eDIn
  ram_light_set ((sr2lakrflOffP t : ℕ) : ℤ) using eOffP
  ram_light_set ((sr2lakrflOffT t : ℕ) : ℤ) using eOffT
  ram_light_set ((sr2lakrflOffFF t : ℕ) : ℤ) using eOffFF
  ram_light_call (paPow2_meets (d := d + 1) h2 μ (e := t 4) (hwn _ (by omega))) with r1 μ1 ⟨rfl, hm1⟩
  subst hm1
  ram_light_call (a1sKPow17_meets (d := d + 1) h17 μ1 (e := t 5) (hwn _ (by omega))) with r2 μ2 ⟨rfl, hm2⟩
  subst hm2
  ram_light_call (paPow2_meets (d := d + 1) h2 μ2 (e := t 6) (hwn _ (by omega))) with r3 μ3 ⟨rfl, hm3⟩
  subst hm3
  have z45 : (2 : ℤ) ^ t 4 * (17 : ℤ) ^ t 5 ≤ (Wb : ℤ) := by
    have := le_trans p4 b18; exact_mod_cast this
  have z45' : (0 : ℤ) ≤ (2 : ℤ) ^ t 4 * (17 : ℤ) ^ t 5 := by positivity
  have eLabS' : ((sr2lakrflLabS t : ℕ) : ℤ) = (2 : ℤ) ^ t 4 * (17 : ℤ) ^ t 5 * (2 : ℤ) ^ t 6 := by
    unfold sr2lakrflLabS; push_cast; ring
  have eLabT' : ((sr2lakrflLabT t : ℕ) : ℤ) = (2 : ℤ) ^ t 7 * (2 : ℤ) ^ t 8 := by
    unfold sr2lakrflLabT; push_cast; ring
  ram_light_set ((sr2lakrflLabS t : ℕ) : ℤ) using eLabS'
  ram_light_call (paPow2_meets (d := d + 1) h2 μ3 (e := t 7) (hwn _ (by omega))) with r4 μ4 ⟨rfl, hm4⟩
  subst hm4
  ram_light_call (paPow2_meets (d := d + 1) h2 μ4 (e := t 8) (hwn _ (by omega))) with r5 μ5 ⟨rfl, hm5⟩
  subst hm5
  ram_light_set ((sr2lakrflLabT t : ℕ) : ℤ) using eLabT'
  ram_light_set (t 15 : ℤ) using l15, m15
  ram_light_set ((sr2lakrflOffOF t : ℕ) : ℤ) using eOffOF
  ram_light_set ((sr2lakrflND t : ℕ) : ℤ) using eND, l16, m16
  ram_light_set (t 9 : ℤ) using l9, m9
  ram_light_set (t 12 : ℤ) using l12, m12
  ram_light_set (t 11 : ℤ) using l11, m11
  ram_light_set (t 10 : ℤ) using l10, m10
  ram_light_set (t 14 : ℤ) using l14, m14
  ram_light_set (t 13 : ℤ) using l13, m13
  ram_light_set (t 3 : ℤ) using l3, m3
  ram_light_store LAY (nB : ℤ)
  ram_light_store (LAY + 1) (t 17 : ℤ)
  ram_light_store (LAY + 2) (t 18 : ℤ)
  ram_light_store (LAY + 3) (t 4 : ℤ)
  ram_light_store (LAY + 4) (t 5 : ℤ)
  ram_light_store (LAY + 5) (t 6 : ℤ)
  ram_light_store (LAY + 6) (t 7 : ℤ)
  ram_light_store (LAY + 7) (t 8 : ℤ)
  ram_light_store (LAY + 8) (t 0 : ℤ)
  ram_light_store (LAY + 9) (t 1 : ℤ)
  ram_light_store (LAY + 10) (t 2 : ℤ)
  ram_light_store (LAY + 11) ((sr2lakrflDIn t : ℕ) : ℤ)
  ram_light_store (LAY + 12) ((sr2lakrflOffP t : ℕ) : ℤ)
  ram_light_store (LAY + 13) ((sr2lakrflOffT t : ℕ) : ℤ)
  ram_light_store (LAY + 14) ((sr2lakrflOffFF t : ℕ) : ℤ)
  ram_light_store (LAY + 15) ((sr2lakrflOffOF t : ℕ) : ℤ)
  ram_light_store (LAY + 16) ((sr2lakrflND t : ℕ) : ℤ)
  ram_light_store (LAY + 17) (rad : ℤ)
  ram_light_store (LAY + 18) ((sr2lakrflLabS t : ℕ) : ℤ)
  ram_light_store (LAY + 19) ((sr2lakrflLabT t : ℕ) : ℤ)
  ram_light_store (LAY + 20) (t 15 : ℤ)
  ram_light_store (LAY + 21) (t 9 : ℤ)
  ram_light_store (LAY + 22) (t 12 : ℤ)
  ram_light_store (LAY + 23) (t 11 : ℤ)
  ram_light_store (LAY + 24) (t 10 : ℤ)
  ram_light_store (LAY + 25) (t 14 : ℤ)
  ram_light_store (LAY + 26) (t 13 : ℤ)
  ram_light_store (LAY + 27) (t 3 : ℤ)
  ram_light_set (0 : ℤ)
  refine ⟨fun i hi => ?_, fun a ha => ?_⟩
  · simp only [List.length_map, sr2lakrflHdrOf, List.length_cons, List.length_nil] at hi
    simp only [List.getElem_map]
    interval_cases i <;>
      simp (disch := ram_ne) only [Function.update_of_ne, Function.update_self, sr2lakrflHdrOf,
        List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero]
  · simp (disch := ram_ne) only [Function.update_of_ne]
  ram_time? []

end APSPResearch.Modular.SharedRows

end
end

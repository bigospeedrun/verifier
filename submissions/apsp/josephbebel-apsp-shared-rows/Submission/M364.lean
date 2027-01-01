module

public import Submission.M11
public import Submission.M119
public import Submission.M164
public import Submission.M173
public import Submission.M187
public import Submission.M194
public import Submission.M35
public import Submission.M356
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink + linreal)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true


@[expose] public section


/-!
# Hub planner core, stage F RAM, part R: pure lemmas for the compaction loop
(`ModSr2Hub2PlanQCoreFRamRDdMath`)

Prefix `sr2h2qcfrr`. Rows of width 6 in memory (`getD` form), the fold of `sr2h2qcfrrStep` over a
prefix, and the head of the accumulator.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Rows of width 6 in `getD` form. -/
def sr2h2qcfrrRows (μ : ℕ → ℤ) (a : ℕ) (L : List (List ℤ)) : Prop :=
  ∀ k < L.length, ∀ f < 6, μ (a + 6 * k + f) = (L.getD k []).getD f 0

theorem sr2h2qcfrr_seg_of_rows {L : List (List ℤ)} (h6 : ∀ r ∈ L, r.length = 6) :
    ∀ {μ : ℕ → ℤ} {a : ℕ}, sr2h2qcfrrRows μ a L → Seg μ a L.flatten := by
  induction L with
  | nil => intro μ a _ i hi; simp at hi
  | cons r L ih =>
    intro μ a h
    rw [List.flatten_cons]
    have hr : r.length = 6 := h6 r (by simp)
    refine sr2lkrt_seg_append ?_ ?_
    · intro i hi
      have := h 0 (by simp) i (by omega)
      simp only [List.getD_cons_zero, mul_zero, add_zero] at this
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at this
      simpa using this
    · rw [hr]
      refine ih (fun r' hr' => h6 r' (by simp [hr'])) ?_
      intro k hk f hf
      have := h (k + 1) (by simp; omega) f hf
      simp only [List.getD_cons_succ] at this
      rw [← this]; congr 1; ring

theorem sr2h2qcfrr_rows_of_seg {L : List (List ℤ)} (h6 : ∀ r ∈ L, r.length = 6) :
    ∀ {μ : ℕ → ℤ} {a : ℕ}, Seg μ a L.flatten → sr2h2qcfrrRows μ a L := by
  induction L with
  | nil => intro μ a _ k hk; simp at hk
  | cons r L ih =>
    intro μ a h
    have hr : r.length = 6 := h6 r (by simp)
    rw [List.flatten_cons] at h
    intro k hk f hf
    cases k with
    | zero =>
      have := h f (by simp [hr]; omega)
      simp only [List.getD_cons_zero, mul_zero, add_zero]
      rw [this, List.getElem_append_left (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega)]
      simp
    | succ k =>
      have ih' := ih (fun r' hr' => h6 r' (by simp [hr'])) (μ := μ) (a := a + 6) (by
        intro i hi
        have := h (6 + i) (by simp [hr]; simp at hi; omega)
        rw [List.getElem_append_right (by omega)] at this
        rw [show a + 6 + i = a + (6 + i) by ring, this]
        simp [hr])
      have := ih' k (by simp at hk; omega) f hf
      simp only [List.getD_cons_succ]
      rw [← this]; congr 1; ring

/-- The accumulator after `i` rounds. -/
def sr2h2qcfrrAcc (S : List (List ℤ)) (i : ℕ) : List (List ℤ) :=
  (S.take i).foldl sr2h2qcfrrStep []

theorem sr2h2qcfrr_head_fold (S : List (List ℤ)) : ∀ (acc : List (List ℤ)), S ≠ [] →
    (S.foldl sr2h2qcfrrStep acc).head? = S.getLast? := by
  induction S with
  | nil => intro acc h; exact absurd rfl h
  | cons x t ih =>
    intro acc _
    rw [List.foldl_cons]
    cases t with
    | nil =>
      unfold sr2h2qcfrrStep
      split_ifs with h <;> simp_all
    | cons y t' =>
      rw [ih _ (by simp)]
      simp [List.getLast?_cons_cons]

theorem sr2h2qcfrr_acc_head (S : List (List ℤ)) {i : ℕ} (hi : 1 ≤ i) (hS : i ≤ S.length) :
    (sr2h2qcfrrAcc S i).head? = some (S.getD (i - 1) []) := by
  unfold sr2h2qcfrrAcc
  rw [sr2h2qcfrr_head_fold _ _ (by
    intro h
    have h1 : (S.take i).length = i := by simp; omega
    rw [h] at h1; simp at h1; omega)]
  rw [List.getLast?_eq_getElem?]
  simp only [List.length_take, min_eq_left hS]
  rw [List.getElem?_take_of_lt (by omega), List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by omega)]
  simp

theorem sr2h2qcfrr_acc_succ (S : List (List ℤ)) {i : ℕ} (hi : i < S.length) :
    sr2h2qcfrrAcc S (i + 1) = sr2h2qcfrrStep (sr2h2qcfrrAcc S i) (S.getD i []) := by
  unfold sr2h2qcfrrAcc
  rw [List.take_add_one, List.foldl_append]
  rw [List.getElem?_eq_getElem hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  simp

theorem sr2h2qcfrr_acc_all (S : List (List ℤ)) :
    sr2h2qcfrrDd S = (sr2h2qcfrrAcc S S.length).reverse := by
  unfold sr2h2qcfrrDd sr2h2qcfrrAcc
  simp

theorem sr2h2qcfrr_getD_eq {x y : List ℤ} (hx : x.length = 6) (hy : y.length = 6) :
    x = y ↔ (x.getD 0 0 = y.getD 0 0 ∧ x.getD 1 0 = y.getD 1 0 ∧ x.getD 2 0 = y.getD 2 0 ∧
      x.getD 3 0 = y.getD 3 0 ∧ x.getD 4 0 = y.getD 4 0 ∧ x.getD 5 0 = y.getD 5 0) := by
  match x, y, hx, hy with
  | [a0, a1, a2, a3, a4, a5], [b0, b1, b2, b3, b4, b5], _, _ => simp

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# Hub planner core, stage F RAM, part R: counting math for `ROFF`
(`ModSr2Hub2PlanQCoreFRamRRoffMath`)

Prefix `sr2h2qcfrr`. For the list `tags` of the tuple tags of the records: `lt τ` is the number
of records with tag `< τ` (the offset `ROFF[τ]`), `cn τ` the number with `tag + 1 = τ`.
-/

namespace APSPResearch.Modular.SharedRows

/-- Number of tags below `τ`. -/
def sr2h2qcfrrLt (tags : List ℤ) (τ : ℤ) : ℕ := tags.countP fun t => decide (t < τ)

/-- Number of tags with `t + 1 = τ`. -/
def sr2h2qcfrrCn (tags : List ℤ) (τ : ℤ) : ℕ := tags.countP fun t => decide (t + 1 = τ)

theorem sr2h2qcfrrLt_succ (tags : List ℤ) (τ : ℤ) :
    sr2h2qcfrrLt tags (τ + 1) = sr2h2qcfrrLt tags τ + sr2h2qcfrrCn tags (τ + 1) := by
  unfold sr2h2qcfrrLt sr2h2qcfrrCn
  induction tags with
  | nil => simp
  | cons t l ih =>
    simp only [List.countP_cons, ih]
    by_cases h1 : t < τ
    · have h2 : ¬ t + 1 = τ + 1 := by omega
      simp [h1, h2, show t < τ + 1 by omega]; omega
    · by_cases h3 : t = τ
      · subst h3; simp
        omega
      · have h4 : ¬ t < τ + 1 := by omega
        have h2 : ¬ t + 1 = τ + 1 := by omega
        simp [h1, h2, h4]

theorem sr2h2qcfrrLt_zero (tags : List ℤ) (h : ∀ t ∈ tags, 0 ≤ t) : sr2h2qcfrrLt tags 0 = 0 := by
  unfold sr2h2qcfrrLt
  rw [List.countP_eq_zero]
  intro t ht; have := h t ht; simp; omega

theorem sr2h2qcfrrCn_zero (tags : List ℤ) (h : ∀ t ∈ tags, 0 ≤ t) : sr2h2qcfrrCn tags 0 = 0 := by
  unfold sr2h2qcfrrCn
  rw [List.countP_eq_zero]
  intro t ht; have := h t ht; simp; omega

theorem sr2h2qcfrrCn_take_succ (tags : List ℤ) {j : ℕ} (hj : j < tags.length) (τ : ℤ) :
    sr2h2qcfrrCn (tags.take (j + 1)) τ =
      sr2h2qcfrrCn (tags.take j) τ + (if tags.getD j 0 + 1 = τ then 1 else 0) := by
  unfold sr2h2qcfrrCn
  rw [List.take_add_one, List.countP_append, List.getElem?_eq_getElem hj,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  simp

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# Hub planner core, stage F RAM, part R: adjacent-duplicate removal, code and comparison
(`ModSr2Hub2PlanQCoreFRamRDd`)

Prefix `sr2h2qcfrr`. `sr2h2qcfrrDdBody` (args `[m, A, OUT]`, returns the count) copies the records of
the sorted list at `A` that differ from their predecessor to `OUT`. This file: the program and
the comparison piece.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Compare local `g` (word `f` of record `i`) with word `f` of record `i - 1`; sets local `5` to
`1` if different. -/
def sr2h2qcfrrNe (f g : ℕ) : Stmt :=
  .ite (v g =' M (v 1 +' k 6 *' v 3 +' k f -' k 6)) .skip (.set 5 (k 1))

/-- The comparison of record `i` (words in locals `6..11`) with record `i - 1`. -/
def sr2h2qcfrrCmp : Stmt :=
  .set 5 (k 0) ;; sr2h2qcfrrNe 0 6 ;; sr2h2qcfrrNe 1 7 ;; sr2h2qcfrrNe 2 8 ;; sr2h2qcfrrNe 3 9 ;;
    sr2h2qcfrrNe 4 10 ;; sr2h2qcfrrNe 5 11

/-- Load of record `i` into locals `6..11`. -/
def sr2h2qcfrrLd : Stmt :=
  .set 6 (M (v 1 +' k 6 *' v 3)) ;; .set 7 (M (v 1 +' k 6 *' v 3 +' k 1)) ;;
  .set 8 (M (v 1 +' k 6 *' v 3 +' k 2)) ;; .set 9 (M (v 1 +' k 6 *' v 3 +' k 3)) ;;
  .set 10 (M (v 1 +' k 6 *' v 3 +' k 4)) ;; .set 11 (M (v 1 +' k 6 *' v 3 +' k 5))

/-- Copy of local `g` to word `f` of the slot `cnt`. -/
def sr2h2qcfrrCp (f g : ℕ) : Stmt :=
  .store (v 2 +' k 6 *' v 4 +' k f) (v g)

/-- One round. -/
def sr2h2qcfrrDdRound : Stmt :=
  sr2h2qcfrrLd ;;
  .set 5 (k 1) ;;
  .ite (v 3 =' k 0) .skip sr2h2qcfrrCmp ;;
  .ite (v 5 =' k 1)
    (sr2h2qcfrrCp 0 6 ;; sr2h2qcfrrCp 1 7 ;; sr2h2qcfrrCp 2 8 ;; sr2h2qcfrrCp 3 9 ;;
      sr2h2qcfrrCp 4 10 ;; sr2h2qcfrrCp 5 11 ;; .set 4 (v 4 +' k 1))
    .skip

/-- Args `[m, A, OUT]`; locals `3 i`, `4 cnt`, `5 flag`, `6..11` the record. -/
def sr2h2qcfrrDdBody : Stmt :=
  .set 4 (k 0) ;;
  Stmt.for 3 (v 0) sr2h2qcfrrDdRound ;;
  .set 0 (v 4)

/-- The locals of the compaction loop. -/
def sr2h2qcfrrFr (m A OUT i c : ℕ) (fl : ℤ) (r : ℕ → ℤ) : List ℤ :=
  [(m : ℤ), A, OUT, i, c, fl, r 0, r 1, r 2, r 3, r 4, r 5]

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 2000000 in
/-- One comparison step. -/
theorem sr2h2qcfrrNe_ends {μ : ℕ → ℤ} {m A OUT i c : ℕ} {fl : ℤ} {r : ℕ → ℤ} {Y : ℤ} {f g : ℕ}
    (hi : 1 ≤ i) (hg : g < 12) (hrg : (sr2h2qcfrrFr m A OUT i c fl r).getD g 0 = r f)
    (hY : μ (A + 6 * i + f - 6) = Y)
    (hsp : A + 6 * i + f < lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) :
    Ends lim P d (sr2h2qcfrrNe f g) ⟨frame (sr2h2qcfrrFr m A OUT i c fl r), μ⟩ 60
      fun σ => σ = ⟨frame (sr2h2qcfrrFr m A OUT i c (if r f = Y then fl else 1) r), μ⟩ := by
  unfold sr2h2qcfrrNe
  have e2 : μ (((A : ℤ) + 6 * i + f - 6).toNat) = Y := sr2h2qcfrr_ld (by omega) hY
  have hgr : ([(m : ℤ), A, OUT, i, c, fl, r 0, r 1, r 2, r 3, r 4, r 5][g]?).getD 0 = r f := by
    rw [← List.getD_eq_getElem?_getD]; exact hrg
  light_if h1 h2 : r f = Y using e2, hgr, sr2h2qcfrrFr
  · light_skip
    simp [h1]
  · light_set (1 : ℤ)
    simp [h2, setLocal, sr2h2qcfrrFr]

theorem sr2h2qcfrrFr_set5 (m A OUT i c : ℕ) (fl z : ℤ) (r : ℕ → ℤ) :
    setLocal (sr2h2qcfrrFr m A OUT i c fl r) 5 z = sr2h2qcfrrFr m A OUT i c z r := by
  simp [sr2h2qcfrrFr, setLocal]

set_option maxHeartbeats 4000000 in
/-- The comparison of record `i` with record `i - 1`. -/
theorem sr2h2qcfrrCmp_ends {μ : ℕ → ℤ} {m A OUT i c : ℕ} {fl : ℤ} {r Y : ℕ → ℤ} (hi : 1 ≤ i)
    (hY : ∀ f < 6, μ (A + 6 * i + f - 6) = Y f)
    (hsp : A + 6 * i + 6 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) :
    Ends lim P d sr2h2qcfrrCmp ⟨frame (sr2h2qcfrrFr m A OUT i c fl r), μ⟩ 500
      fun σ => σ = ⟨frame (sr2h2qcfrrFr m A OUT i c
        (if (r 0 = Y 0 ∧ r 1 = Y 1 ∧ r 2 = Y 2 ∧ r 3 = Y 3 ∧ r 4 = Y 4 ∧ r 5 = Y 5) then 0
          else 1) r), μ⟩ := by
  unfold sr2h2qcfrrCmp
  light_set (0 : ℤ)
  rw [sr2h2qcfrrFr_set5]
  light_piece (sr2h2qcfrrNe_ends (f := 0) (g := 6) (Y := Y 0) hi (by norm_num) rfl
    (hY 0 (by norm_num)) (by omega) hsw) with σ hσ
  subst hσ
  light_piece (sr2h2qcfrrNe_ends (f := 1) (g := 7) (Y := Y 1) hi (by norm_num) rfl
    (hY 1 (by norm_num)) (by omega) hsw) with σ hσ
  subst hσ
  light_piece (sr2h2qcfrrNe_ends (f := 2) (g := 8) (Y := Y 2) hi (by norm_num) rfl
    (hY 2 (by norm_num)) (by omega) hsw) with σ hσ
  subst hσ
  light_piece (sr2h2qcfrrNe_ends (f := 3) (g := 9) (Y := Y 3) hi (by norm_num) rfl
    (hY 3 (by norm_num)) (by omega) hsw) with σ hσ
  subst hσ
  light_piece (sr2h2qcfrrNe_ends (f := 4) (g := 10) (Y := Y 4) hi (by norm_num) rfl
    (hY 4 (by norm_num)) (by omega) hsw) with σ hσ
  subst hσ
  light_piece (sr2h2qcfrrNe_ends (f := 5) (g := 11) (Y := Y 5) hi (by norm_num) rfl
    (hY 5 (by norm_num)) (by omega) hsw) with σ hσ
  subst hσ
  congr 2
  by_cases h0 : r 0 = Y 0 <;> by_cases h1 : r 1 = Y 1 <;> by_cases h2 : r 2 = Y 2 <;>
    by_cases h3 : r 3 = Y 3 <;> by_cases h4 : r 4 = Y 4 <;> by_cases h5 : r 5 = Y 5 <;>
    simp [h0, h1, h2, h3, h4, h5]

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# Hub planner core, stage F RAM, part R: the compaction loop (`ModSr2Hub2PlanQCoreFRamRDdLoop`)

Prefix `sr2h2qcfrr`. Load, flag and one round of `sr2h2qcfrrDdBody`, then the loop:
`sr2h2qcfrrDd_meets`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
/-- The load of record `i` into locals `6..11`. -/
theorem sr2h2qcfrrLd_ends {μ : ℕ → ℤ} {m A OUT i c : ℕ} {fl : ℤ} {r X : ℕ → ℤ}
    (hX : ∀ f < 6, μ (A + 6 * i + f) = X f) (hsp : A + 6 * i + 6 ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) :
    Ends lim P d sr2h2qcfrrLd ⟨frame (sr2h2qcfrrFr m A OUT i c fl r), μ⟩ 300
      fun σ => σ = ⟨frame (sr2h2qcfrrFr m A OUT i c fl X), μ⟩ := by
  unfold sr2h2qcfrrLd
  have e0 : μ (((A : ℤ) + 6 * i).toNat) = X 0 := sr2h2qcfrr_ld (N := A + 6 * i) (by omega) (by simpa using hX 0 (by norm_num))
  have e1 : μ (((A : ℤ) + 6 * i + 1).toNat) = X 1 := sr2h2qcfrr_ld (by omega) (hX 1 (by norm_num))
  have e2 : μ (((A : ℤ) + 6 * i + 2).toNat) = X 2 := sr2h2qcfrr_ld (by omega) (hX 2 (by norm_num))
  have e3 : μ (((A : ℤ) + 6 * i + 3).toNat) = X 3 := sr2h2qcfrr_ld (by omega) (hX 3 (by norm_num))
  have e4 : μ (((A : ℤ) + 6 * i + 4).toNat) = X 4 := sr2h2qcfrr_ld (by omega) (hX 4 (by norm_num))
  have e5 : μ (((A : ℤ) + 6 * i + 5).toNat) = X 5 := sr2h2qcfrr_ld (by omega) (hX 5 (by norm_num))
  light_set (X 0) using e0, sr2h2qcfrrFr
  light_set (X 1) using e1, sr2h2qcfrrFr
  light_set (X 2) using e2, sr2h2qcfrrFr
  light_set (X 3) using e3, sr2h2qcfrrFr
  light_set (X 4) using e4, sr2h2qcfrrFr
  light_set (X 5) using e5, sr2h2qcfrrFr
  simp [sr2h2qcfrrFr, setLocal]

set_option maxHeartbeats 4000000 in
/-- The flag: `0` iff the record equals the last written one. -/
theorem sr2h2qcfrrFlag_ends {μ : ℕ → ℤ} {m A OUT i c : ℕ} {x : List ℤ} {acc : List (List ℤ)}
    (hxl : x.length = 6)
    (hacc : (i = 0 ∧ acc = []) ∨ (1 ≤ i ∧ ∃ prev : List ℤ, acc.head? = some prev ∧
      prev.length = 6 ∧ ∀ f < 6, μ (A + 6 * i + f - 6) = prev.getD f 0))
    (hsp : A + 6 * i + 6 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) :
    Ends lim P d (Stmt.ite (v 3 =' k 0) Stmt.skip sr2h2qcfrrCmp)
      ⟨frame (sr2h2qcfrrFr m A OUT i c 1 (fun f => x.getD f 0)), μ⟩ 600
      fun σ => σ = ⟨frame (sr2h2qcfrrFr m A OUT i c (if acc.head? = some x then 0 else 1)
        (fun f => x.getD f 0)), μ⟩ := by
  light_if h1 h2 : (i : ℤ) = ((0 : ℕ) : ℤ) using sr2h2qcfrrFr
  · light_skip
    have hi0 : i = 0 := by exact_mod_cast h1
    rcases hacc with ⟨-, rfl⟩ | ⟨h1', -⟩
    · simp
    · omega
  · have hi1 : 1 ≤ i := by
      have : i ≠ 0 := by intro h; apply h2; simp [h]
      omega
    obtain ⟨prev, hh, hpl, hY⟩ : ∃ prev : List ℤ, acc.head? = some prev ∧
        prev.length = 6 ∧ ∀ f < 6, μ (A + 6 * i + f - 6) = prev.getD f 0 := by
      rcases hacc with ⟨h0, -⟩ | ⟨-, h⟩
      · omega
      · exact h
    light_piece (sr2h2qcfrrCmp_ends (Y := fun f => prev.getD f 0) hi1 hY hsp hsw) with σ hσ
    subst hσ
    light_skip
    congr 2
    rw [hh]
    have := sr2h2qcfrr_getD_eq hxl hpl
    by_cases hxp : x = prev
    · subst hxp
      simp
    · have hn : ¬ (x.getD 0 0 = prev.getD 0 0 ∧ x.getD 1 0 = prev.getD 1 0 ∧
          x.getD 2 0 = prev.getD 2 0 ∧ x.getD 3 0 = prev.getD 3 0 ∧
          x.getD 4 0 = prev.getD 4 0 ∧ x.getD 5 0 = prev.getD 5 0) := fun h => hxp (this.2 h)
      rw [if_neg hn, if_neg]
      intro h
      exact hxp (Option.some.inj h).symm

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


/-!
# Hub planner core, stage F RAM, part R: one round of the compaction loop
(`ModSr2Hub2PlanQCoreFRamRDdRound`)
-/

namespace APSPResearch.Modular.SharedRows

open Light

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The six words of a record as a memory update at `PB`. -/
def sr2h2qcfrrW6 (x : List ℤ) : List ℤ :=
  [x.getD 0 0, x.getD 1 0, x.getD 2 0, x.getD 3 0, x.getD 4 0, x.getD 5 0]

theorem sr2h2qcfrrW6_getD (x : List ℤ) {j : ℕ} (hj : j < 6) : (sr2h2qcfrrW6 x).getD j 0 = x.getD j 0 := by
  unfold sr2h2qcfrrW6
  interval_cases j <;> rfl

theorem sr2h2qcfrrRows_snoc {μ : ℕ → ℤ} {a : ℕ} {L : List (List ℤ)} (x : List ℤ)
    (h : sr2h2qcfrrRows μ a L) :
    sr2h2qcfrrRows (sr2h2qcfrrWr μ (a + 6 * L.length) (sr2h2qcfrrW6 x)) a (L ++ [x]) := by
  intro k hk f hf
  simp only [List.length_append, List.length_singleton] at hk
  by_cases hkl : k < L.length
  · rw [List.getD_append _ _ _ _ hkl]
    have := h k hkl f hf
    rw [← this]
    simp only [sr2h2qcfrrWr]
    rw [if_neg (by omega)]
  · have hk' : k = L.length := by omega
    subst hk'
    rw [List.getD_append_right _ _ _ _ (le_refl _)]
    simp only [sr2h2qcfrrWr, show a + 6 * L.length ≤ a + 6 * L.length + f ∧
      a + 6 * L.length + f < a + 6 * L.length + 6 by omega, and_self, ite_true,
      Nat.add_sub_cancel_left, Nat.sub_self, List.getD_cons_zero]
    exact sr2h2qcfrrW6_getD x hf

theorem sr2h2qcfrr_acc_len (S : List (List ℤ)) (i : ℕ) : (sr2h2qcfrrAcc S i).length ≤ i := by
  have key : ∀ (T acc : List (List ℤ)), (T.foldl sr2h2qcfrrStep acc).length ≤ acc.length + T.length := by
    intro T
    induction T with
    | nil => intro acc; simp
    | cons x t ih =>
      intro acc
      rw [List.foldl_cons]
      refine le_trans (ih _) ?_
      unfold sr2h2qcfrrStep
      split_ifs <;> simp <;> omega
  unfold sr2h2qcfrrAcc
  refine le_trans (key _ []) ?_
  simp

/-- Invariant of the compaction loop: `i` records are done. -/
def sr2h2qcfrrDdInv (μ : ℕ → ℤ) (S : List (List ℤ)) (A OUT : ℕ) (i : ℕ) (σ : State) : Prop :=
  ∃ (μc : ℕ → ℤ) (fl : ℤ) (r : ℕ → ℤ), σ = ⟨frame (sr2h2qcfrrFr S.length A OUT i
      (sr2h2qcfrrAcc S i).length fl r), μc⟩ ∧
    sr2h2qcfrrRows μc OUT (sr2h2qcfrrAcc S i).reverse ∧
    ∀ x, (x < OUT ∨ OUT + 6 * (sr2h2qcfrrAcc S i).length ≤ x) → μc x = μ x

set_option maxHeartbeats 8000000 in
theorem sr2h2qcfrrDdRound_ends {μ : ℕ → ℤ} {S : List (List ℤ)} {A OUT i : ℕ} {σ : State}
    (hS6 : ∀ r ∈ S, r.length = 6) (hμ : sr2h2qcfrrRows μ A S) (hAO : A + 6 * S.length ≤ OUT)
    (hsp : OUT + 6 * S.length ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hi : i < S.length) (h : sr2h2qcfrrDdInv μ S A OUT i σ) :
    Ends lim P d sr2h2qcfrrDdRound σ 2000 fun σ' =>
      σ'.loc 3 = ↑i ∧ sr2h2qcfrrDdInv μ S A OUT (i + 1)
        { loc := Function.update σ'.loc 3 (↑i + 1), mem := σ'.mem } := by
  obtain ⟨μc, fl, r, rfl, hrows, hfr⟩ := h
  set acc := sr2h2qcfrrAcc S i with hacc
  set x := S.getD i [] with hx
  have hxl : x.length = 6 := hS6 x (by
    rw [hx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; simp)
  have hcnt : acc.length ≤ i := sr2h2qcfrr_acc_len S i
  have hread : ∀ f < 6, μc (A + 6 * i + f) = x.getD f 0 := by
    intro f hf
    rw [hfr _ (Or.inl (by nlinarith))]
    exact hμ i hi f hf
  have hsp1 : A + 6 * i + 6 ≤ lim.space := by omega
  unfold sr2h2qcfrrDdRound
  light_piece (sr2h2qcfrrLd_ends (m := S.length) (c := acc.length) (fl := fl) (r := r)
    (X := fun f => x.getD f 0) hread hsp1 hsw) with σ hσ
  subst hσ
  light_set (1 : ℤ) using sr2h2qcfrrFr
  rw [sr2h2qcfrrFr_set5]
  have hacc' : (i = 0 ∧ acc = []) ∨ (1 ≤ i ∧ ∃ prev : List ℤ, acc.head? = some prev ∧
      prev.length = 6 ∧ ∀ f < 6, μc (A + 6 * i + f - 6) = prev.getD f 0) := by
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · left; exact ⟨h0, by rw [hacc, h0]; rfl⟩
    · right
      refine ⟨h0, S.getD (i - 1) [], sr2h2qcfrr_acc_head S h0 hi.le, hS6 _ (by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; simp), ?_⟩
      intro f hf
      rw [hfr _ (Or.inl (by omega))]
      have := hμ (i - 1) (by omega) f hf
      rw [← this]; congr 1; omega
  light_piece (sr2h2qcfrrFlag_ends (m := S.length) (c := acc.length) (x := x) (acc := acc)
    hxl hacc' hsp1 hsw) with σ hσ
  subst hσ
  have hstep : sr2h2qcfrrAcc S (i + 1) = sr2h2qcfrrStep acc x := sr2h2qcfrr_acc_succ S hi
  by_cases hD : acc.head? = some x
  · rw [if_pos hD]
    have hs : sr2h2qcfrrStep acc x = acc := by unfold sr2h2qcfrrStep; rw [if_pos hD]
    light_if h1 h2 : (0 : ℤ) = 1 using sr2h2qcfrrFr
    · exact absurd h1 (by norm_num)
    · light_skip
      refine ⟨by simp [sr2h2qcfrrFr], μc, 0, fun f => x.getD f 0, ?_, ?_, ?_⟩
      · rw [update_frame_setLocal]
        simp only [hstep, hs, sr2h2qcfrrFr, setLocal]
        push_cast; rfl
      · rw [hstep, hs]; exact hrows
      · rw [hstep, hs]; exact hfr
  · rw [if_neg hD]
    have hs : sr2h2qcfrrStep acc x = x :: acc := by unfold sr2h2qcfrrStep; rw [if_neg hD]
    light_if h1 h2 : (1 : ℤ) = 1 using sr2h2qcfrrFr
    · have hc6 : OUT + 6 * acc.length + 6 ≤ lim.space := by omega
      unfold sr2h2qcfrrCp
      light_store (OUT + 6 * acc.length) (x.getD 0 0) using sr2h2qcfrrFr
      light_store (OUT + 6 * acc.length + 1) (x.getD 1 0) using sr2h2qcfrrFr
      light_store (OUT + 6 * acc.length + 2) (x.getD 2 0) using sr2h2qcfrrFr
      light_store (OUT + 6 * acc.length + 3) (x.getD 3 0) using sr2h2qcfrrFr
      light_store (OUT + 6 * acc.length + 4) (x.getD 4 0) using sr2h2qcfrrFr
      light_store (OUT + 6 * acc.length + 5) (x.getD 5 0) using sr2h2qcfrrFr
      light_set ((acc.length + 1 : ℕ) : ℤ) using sr2h2qcfrrFr
      rw [sr2h2qcfrrWr_chain]
      have hW : [x.getD 0 0, x.getD 1 0, x.getD 2 0, x.getD 3 0, x.getD 4 0, x.getD 5 0] =
          sr2h2qcfrrW6 x := rfl
      rw [hW]
      refine ⟨by simp [setLocal, sr2h2qcfrrFr],
        sr2h2qcfrrWr μc (OUT + 6 * acc.length) (sr2h2qcfrrW6 x), 1, fun f => x.getD f 0,
        ?_, ?_, ?_⟩
      · rw [update_frame_setLocal]
        simp only [hstep, hs, sr2h2qcfrrFr, setLocal, List.length_cons]
        push_cast; rfl
      · rw [hstep, hs, List.reverse_cons]
        have := sr2h2qcfrrRows_snoc x hrows
        rwa [List.length_reverse] at this
      · intro y hy
        rw [hstep, hs, List.length_cons] at hy
        simp only [sr2h2qcfrrWr]
        rw [if_neg (by omega)]
        exact hfr y (by omega)
    · exact absurd rfl h2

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


/-!
# Hub planner core, stage F RAM, part R: the compaction loop (`ModSr2Hub2PlanQCoreFRamRDdTop`)

Prefix `sr2h2qcfrr`. `sr2h2qcfrrDd_meets`: the procedure `sr2h2qcfrrDdBody` (args `[m, A, OUT]`)
writes the records `sr2h2qcfrrDd S` at `OUT` and returns their number.
-/

namespace APSPResearch.Modular.SharedRows

open Light

variable {lim : Limits} {P : Program} {d : ℕ}

/-- Time of the compaction loop. -/
def sr2h2qcfrrDdT (m : ℕ) : ℕ := m * 2010 + 40

set_option maxHeartbeats 8000000 in
theorem sr2h2qcfrrDd_meets {p : ℕ} (hp : P[p]? = some sr2h2qcfrrDdBody)
    {μ : ℕ → ℤ} {S : List (List ℤ)} {A OUT : ℕ}
    (hS6 : ∀ r ∈ S, r.length = 6) (hμ : sr2h2qcfrrRows μ A S) (hAO : A + 6 * S.length ≤ OUT)
    (hsp : OUT + 6 * S.length ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) :
    Meets lim P p d [(S.length : ℤ), A, OUT] μ (sr2h2qcfrrDdT S.length) fun r μ' =>
      r = ((sr2h2qcfrrDd S).length : ℤ) ∧ sr2h2qcfrrRows μ' OUT (sr2h2qcfrrDd S) ∧
      ∀ x, (x < OUT ∨ OUT + 6 * (sr2h2qcfrrDd S).length ≤ x) → μ' x = μ x := by
  refine Meets.of_body hp ?_
  unfold sr2h2qcfrrDdBody sr2h2qcfrrDdT
  rw [show frame [(S.length : ℤ), A, OUT] = frame [(S.length : ℤ), A, OUT, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    from (frame_append_zeros [(S.length : ℤ), A, OUT] 9).symm]
  have hm : (S.length : ℤ) ≤ lim.word := by
    have : S.length ≤ lim.space := by omega
    have : (S.length : ℤ) ≤ lim.space := by exact_mod_cast this
    omega
  light_set (0 : ℤ)
  refine Ends.pieceThen (Ends.forVar (lim := lim) (P := P) (d := d) (i := 3) (hi := v 0)
    (T := S.length * 2008 + 10)
    (Q := fun σ => sr2h2qcfrrDdInv μ S A OUT S.length σ)
    (sr2h2qcfrrDdInv μ S A OUT) S.length (fun _ => 2000) ?start ?round ?done ?bound hm ?hT) ?_ ?_
  case start =>
    refine ⟨μ, 0, fun _ => 0, ?_, ?_, fun x _ => rfl⟩
    · simp [sr2h2qcfrrAcc, sr2h2qcfrrFr, setLocal]
    · intro k hk; simp [sr2h2qcfrrAcc] at hk
  case round =>
    intro j σ hj hl hI
    exact sr2h2qcfrrDdRound_ends hS6 hμ hAO hsp hsw hj hI
  case done =>
    intro σ hσ hI
    exact hI
  case bound =>
    rintro j σ hj hl ⟨μc, fl, r, rfl, -⟩
    exact ⟨trivial, by simp [Expr.val, frame, sr2h2qcfrrFr]⟩
  case hT =>
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]
    nlinarith
  · rintro σ' ⟨μc, fl, r, rfl, hrows, hfr⟩
    have hd : sr2h2qcfrrDd S = (sr2h2qcfrrAcc S S.length).reverse := sr2h2qcfrr_acc_all S
    light_set ((sr2h2qcfrrAcc S S.length).length : ℤ) using sr2h2qcfrrFr
    refine ⟨by simp [setLocal, sr2h2qcfrrFr, hd], ?_, ?_⟩
    · rw [hd]; exact hrows
    · rw [hd, List.length_reverse]; exact hfr
  · simp only [Expr.cost]; omega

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


/-!
# Hub planner core, stage F RAM, part R: the offsets `ROFF` (`ModSr2Hub2PlanQCoreFRamRRoff`)

Prefix `sr2h2qcfrr`. `sr2h2qcfrrRoffBody` (args `[nT, m, OUT, RO]`): for the `m` records of width 6
at `OUT` with tags `tags` (word 0), writes `RO[τ] = #(tags < τ)` for `τ ≤ nT`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Locals `4` counter, `5` tag. -/
def sr2h2qcfrrRoffBody : Stmt :=
  Stmt.for 4 (v 0 +' k 1) (.store (v 3 +' v 4) (k 0)) ;;
  Stmt.for 4 (v 1) (.set 5 (M (v 2 +' k 6 *' v 4)) ;;
    .store (v 3 +' v 5 +' k 1) (M (v 3 +' v 5 +' k 1) +' k 1)) ;;
  Stmt.for 4 (v 0) (.store (v 3 +' v 4 +' k 1) (M (v 3 +' v 4 +' k 1) +' M (v 3 +' v 4))) ;;
  .set 0 (k 0)

variable {lim : Limits} {P : Program} {d : ℕ}

/-! ### Loop 1: zero -/

def sr2h2qcfrrRoffInv1 (μ : ℕ → ℤ) (nT m OUT RO : ℕ) (j : ℕ) (σ : State) : Prop :=
  ∃ (μc : ℕ → ℤ) (t : ℤ), σ = ⟨frame [(nT : ℤ), m, OUT, RO, j, t], μc⟩ ∧
    (∀ τ < j, μc (RO + τ) = 0) ∧ ∀ x, (x < RO ∨ RO + j ≤ x) → μc x = μ x

theorem sr2h2qcfrrRoff1_round {μ : ℕ → ℤ} {nT m OUT RO j : ℕ} {σ : State} (hj : j < nT + 1)
    (hsp : RO + nT + 1 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (h : sr2h2qcfrrRoffInv1 μ nT m OUT RO j σ) :
    Ends lim P d (.store (v 3 +' v 4) (k 0)) σ 60 fun σ' =>
      σ'.loc 4 = ↑j ∧ sr2h2qcfrrRoffInv1 μ nT m OUT RO (j + 1)
        { loc := Function.update σ'.loc 4 (↑j + 1), mem := σ'.mem } := by
  obtain ⟨μc, t, rfl, h1, h2⟩ := h
  light_store (RO + j) (0 : ℤ)
  refine ⟨by simp, Function.update μc (RO + j) 0, t, ?_, ?_, ?_⟩
  · rw [update_frame_setLocal]; simp [setLocal]
  · intro τ hτ
    by_cases e : τ = j
    · subst e; simp
    · rw [Function.update_of_ne (by omega)]; exact h1 τ (by omega)
  · intro x hx
    rw [Function.update_of_ne (by omega)]; exact h2 x (by omega)

/-! ### Loop 2: count -/

def sr2h2qcfrrRoffInv2 (μ : ℕ → ℤ) (tags : List ℤ) (nT OUT RO : ℕ) (j : ℕ) (σ : State) : Prop :=
  ∃ (μc : ℕ → ℤ) (t : ℤ), σ = ⟨frame [(nT : ℤ), tags.length, OUT, RO, j, t], μc⟩ ∧
    (∀ τ ≤ nT, μc (RO + τ) = (sr2h2qcfrrCn (tags.take j) τ : ℕ)) ∧
    ∀ x, (x < RO ∨ RO + nT + 1 ≤ x) → μc x = μ x

set_option maxHeartbeats 4000000 in
theorem sr2h2qcfrrRoff2_round {μ : ℕ → ℤ} {tags : List ℤ} {nT OUT RO j : ℕ} {σ : State}
    (hj : j < tags.length) (htg : ∀ t ∈ tags, 0 ≤ t ∧ t < nT)
    (hrow : ∀ q < tags.length, μ (OUT + 6 * q) = tags.getD q 0)
    (hdis : OUT + 6 * tags.length ≤ RO ∨ RO + nT + 1 ≤ OUT)
    (hsp : RO + nT + 1 ≤ lim.space) (hsp2 : OUT + 6 * tags.length ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (h : sr2h2qcfrrRoffInv2 μ tags nT OUT RO j σ) :
    Ends lim P d (.set 5 (M (v 2 +' k 6 *' v 4)) ;;
      .store (v 3 +' v 5 +' k 1) (M (v 3 +' v 5 +' k 1) +' k 1)) σ 200 fun σ' =>
      σ'.loc 4 = ↑j ∧ sr2h2qcfrrRoffInv2 μ tags nT OUT RO (j + 1)
        { loc := Function.update σ'.loc 4 (↑j + 1), mem := σ'.mem } := by
  obtain ⟨μc, t0, rfl, h1, h2⟩ := h
  have hmem : tags.getD j 0 ∈ tags := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; simp
  obtain ⟨ht0, ht1⟩ := htg _ hmem
  obtain ⟨tn, htn⟩ : ∃ tn : ℕ, (tn : ℤ) = tags.getD j 0 := ⟨(tags.getD j 0).toNat, by omega⟩
  rw [← htn] at ht1
  have htn' : tn < nT := by exact_mod_cast ht1
  have hrd : μc ((OUT : ℤ) + 6 * j).toNat = tn := by
    have : ((OUT : ℤ) + 6 * j).toNat = OUT + 6 * j := by omega
    rw [this, h2 _ (by omega), hrow j hj, htn]
  have hcell : μc (((RO : ℤ) + tn + 1).toNat) = (sr2h2qcfrrCn (tags.take j) (tn + 1) : ℕ) := by
    have : ((RO : ℤ) + tn + 1).toNat = RO + (tn + 1) := by omega
    rw [this, h1 (tn + 1) (by omega)]
    simp
  have hcn : ((sr2h2qcfrrCn (tags.take j) (tn + 1) : ℕ) : ℤ) + 1 ≤ lim.word := by
    have h3 : sr2h2qcfrrCn (tags.take j) (tn + 1) ≤ (tags.take j).length := List.countP_le_length
    have h4 : (tags.take j).length ≤ j := by simp
    have : ((sr2h2qcfrrCn (tags.take j) (tn + 1) : ℕ) : ℤ) + 1 ≤ tags.length := by
      have : sr2h2qcfrrCn (tags.take j) (tn + 1) + 1 ≤ tags.length := by omega
      exact_mod_cast this
    omega
  light_set (tn : ℤ) using hrd
  -- the cell also in the `ℕ`-address form (Lean v4.33.1's simp set leaves `μc (RO + tn + 1)` in the side goal)
  have hcell' : μc (RO + tn + 1) = (sr2h2qcfrrCn (tags.take j) (tn + 1) : ℕ) := by
    have e : ((RO : ℤ) + tn + 1).toNat = RO + tn + 1 := by omega
    have hc := hcell
    rw [e] at hc
    exact hc
  light_store (RO + tn + 1) (((sr2h2qcfrrCn (tags.take j) (tn + 1) : ℕ) : ℤ) + 1)
    using hcell, hcell'
  refine ⟨by simp [setLocal], Function.update μc (RO + tn + 1) (((sr2h2qcfrrCn (tags.take j) (tn + 1) : ℕ) : ℤ) + 1), tn, ?_, ?_, ?_⟩
  · rw [update_frame_setLocal]; simp [setLocal]
  · intro τ hτ
    rw [sr2h2qcfrrCn_take_succ tags hj]
    by_cases e : τ = tn + 1
    · subst e
      rw [show RO + (tn + 1) = RO + tn + 1 by ring, Function.update_self]
      have : tags.getD j 0 + 1 = ((tn + 1 : ℕ) : ℤ) := by push_cast; omega
      rw [if_pos (by rw [← this])]
      push_cast; ring_nf
    · rw [Function.update_of_ne (by omega), h1 τ hτ]
      rw [if_neg (by intro hh; apply e; have : (τ : ℤ) = tn + 1 := by omega
                     omega)]
      simp
  · intro x hx
    rw [Function.update_of_ne (by omega)]; exact h2 x hx

/-! ### Loop 3: prefix sums -/

def sr2h2qcfrrRoffInv3 (μ : ℕ → ℤ) (tags : List ℤ) (nT OUT RO : ℕ) (q : ℕ) (σ : State) : Prop :=
  ∃ (μc : ℕ → ℤ) (t : ℤ), σ = ⟨frame [(nT : ℤ), tags.length, OUT, RO, q, t], μc⟩ ∧
    (∀ τ ≤ nT, μc (RO + τ) =
      if τ ≤ q then (sr2h2qcfrrLt tags τ : ℕ) else (sr2h2qcfrrCn tags τ : ℕ)) ∧
    ∀ x, (x < RO ∨ RO + nT + 1 ≤ x) → μc x = μ x

set_option maxHeartbeats 4000000 in
theorem sr2h2qcfrrRoff3_round {μ : ℕ → ℤ} {tags : List ℤ} {nT OUT RO q : ℕ} {σ : State}
    (hq : q < nT) (hsp : RO + nT + 1 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hlen : tags.length ≤ lim.space)
    (h : sr2h2qcfrrRoffInv3 μ tags nT OUT RO q σ) :
    Ends lim P d (.store (v 3 +' v 4 +' k 1) (M (v 3 +' v 4 +' k 1) +' M (v 3 +' v 4))) σ 100
      fun σ' => σ'.loc 4 = ↑q ∧ sr2h2qcfrrRoffInv3 μ tags nT OUT RO (q + 1)
        { loc := Function.update σ'.loc 4 (↑q + 1), mem := σ'.mem } := by
  obtain ⟨μc, t0, rfl, h1, h2⟩ := h
  have ea : μc (((RO : ℤ) + q + 1).toNat) = (sr2h2qcfrrCn tags (q + 1) : ℕ) := by
    have : ((RO : ℤ) + q + 1).toNat = RO + (q + 1) := by omega
    rw [this, h1 (q + 1) (by omega), if_neg (by omega)]
    simp
  have eb : μc (((RO : ℤ) + q).toNat) = (sr2h2qcfrrLt tags q : ℕ) := by
    have : ((RO : ℤ) + q).toNat = RO + q := by omega
    rw [this, h1 q (by omega), if_pos le_rfl]
  have ea2 : μc (RO + q + 1) = (sr2h2qcfrrCn tags (q + 1) : ℕ) := by
    rw [show RO + q + 1 = RO + (q + 1) by ring, h1 (q + 1) (by omega), if_neg (by omega)]
    simp
  have eb2 : μc (RO + q) = (sr2h2qcfrrLt tags q : ℕ) := by
    rw [h1 q (by omega), if_pos le_rfl]
  have hsum : sr2h2qcfrrLt tags ((q : ℤ) + 1) = sr2h2qcfrrLt tags q + sr2h2qcfrrCn tags (q + 1) :=
    sr2h2qcfrrLt_succ tags q
  have hb1 : sr2h2qcfrrCn tags (q + 1) ≤ tags.length := List.countP_le_length
  have hb2 : sr2h2qcfrrLt tags q ≤ tags.length := List.countP_le_length
  have hw : ((sr2h2qcfrrCn tags (q + 1) : ℕ) : ℤ) + (sr2h2qcfrrLt tags q : ℕ) ≤ lim.word := by
    have : sr2h2qcfrrLt tags ((q : ℤ) + 1) ≤ tags.length := List.countP_le_length
    have : ((sr2h2qcfrrCn tags (q + 1) : ℕ) : ℤ) + (sr2h2qcfrrLt tags q : ℕ) ≤ tags.length := by
      exact_mod_cast (by omega : sr2h2qcfrrCn tags (q + 1) + sr2h2qcfrrLt tags q ≤ tags.length)
    have : (tags.length : ℤ) ≤ lim.space := by exact_mod_cast hlen
    omega
  light_store (RO + q + 1) (((sr2h2qcfrrCn tags (q + 1) : ℕ) : ℤ) + (sr2h2qcfrrLt tags q : ℕ))
    using ea, eb, ea2, eb2
  refine ⟨by simp [setLocal], Function.update μc (RO + q + 1)
    (((sr2h2qcfrrCn tags (q + 1) : ℕ) : ℤ) + (sr2h2qcfrrLt tags q : ℕ)), t0, ?_, ?_, ?_⟩
  · rw [update_frame_setLocal]; simp [setLocal]
  · intro τ hτ
    by_cases e : τ = q + 1
    · subst e
      rw [show RO + (q + 1) = RO + q + 1 by ring, Function.update_self, if_pos le_rfl]
      have := hsum
      push_cast at this ⊢
      omega
    · rw [Function.update_of_ne (by omega), h1 τ hτ]
      by_cases hle : τ ≤ q
      · rw [if_pos hle, if_pos (by omega)]
      · rw [if_neg hle, if_neg (by omega)]
  · intro x hx
    rw [Function.update_of_ne (by omega)]; exact h2 x hx

/-- Time of `sr2h2qcfrrRoffBody`. -/
def sr2h2qcfrrRoffT (nT m : ℕ) : ℕ := (nT + 1) * 72 + m * 212 + nT * 112 + 100

set_option maxHeartbeats 8000000 in
/-- **The offsets.** -/
theorem sr2h2qcfrrRoff_meets {p : ℕ} (hp : P[p]? = some sr2h2qcfrrRoffBody)
    {μ : ℕ → ℤ} {tags : List ℤ} {nT OUT RO : ℕ} (htg : ∀ t ∈ tags, 0 ≤ t ∧ t < nT)
    (hrow : ∀ q < tags.length, μ (OUT + 6 * q) = tags.getD q 0)
    (hdis : OUT + 6 * tags.length ≤ RO ∨ RO + nT + 1 ≤ OUT)
    (hsp : RO + nT + 1 ≤ lim.space) (hsp2 : OUT + 6 * tags.length ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) :
    Meets lim P p d [(nT : ℤ), tags.length, OUT, RO] μ (sr2h2qcfrrRoffT nT tags.length)
      fun r μ' => r = 0 ∧ (∀ τ ≤ nT, μ' (RO + τ) = (sr2h2qcfrrLt tags τ : ℕ)) ∧
        ∀ x, (x < RO ∨ RO + nT + 1 ≤ x) → μ' x = μ x := by
  refine Meets.of_body hp ?_
  unfold sr2h2qcfrrRoffBody sr2h2qcfrrRoffT
  rw [show frame [(nT : ℤ), tags.length, OUT, RO] = frame [(nT : ℤ), tags.length, OUT, RO, 0, 0]
    from (frame_append_zeros _ 2).symm]
  have hnT : (nT : ℤ) + 1 ≤ lim.word := by
    have : (nT : ℤ) + 1 ≤ lim.space := by exact_mod_cast (by omega : nT + 1 ≤ lim.space)
    omega
  have hm : (tags.length : ℤ) ≤ lim.word := by
    have : (tags.length : ℤ) ≤ lim.space := by exact_mod_cast (by omega : tags.length ≤ lim.space)
    omega
  have hnT' : (nT : ℤ) ≤ lim.word := by omega
  refine Ends.pieceThen (Ends.forVar (lim := lim) (P := P) (d := d) (i := 4) (hi := v 0 +' k 1)
    (T := (nT + 1) * 72 + 10)
    (Q := fun σ => sr2h2qcfrrRoffInv1 μ nT tags.length OUT RO (nT + 1) σ)
    (sr2h2qcfrrRoffInv1 μ nT tags.length OUT RO) (nT + 1) (fun _ => 60) ?s1 ?r1 ?d1 ?b1
    hnT ?t1) ?_ ?_
  case s1 =>
    refine ⟨μ, 0, ?_, fun τ hτ => absurd hτ (by omega), fun x _ => rfl⟩
    simp [setLocal]
  case r1 =>
    intro j σ hj hl hI
    exact sr2h2qcfrrRoff1_round hj hsp hsw hI
  case d1 =>
    intro σ hσ hI
    exact hI
  case b1 =>
    rintro j σ hj hl ⟨μc, t, rfl, -⟩
    refine ⟨?_, by simp [Expr.val, frame]⟩
    simp [Expr.Safe, Expr.val, frame, abs_le]
    omega
  case t1 =>
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]
    nlinarith
  · rintro σ' ⟨μc, t, rfl, hz, hfr⟩
    refine Ends.pieceThen (Ends.forVar (lim := lim) (P := P) (d := d) (i := 4) (hi := v 1)
      (T := tags.length * 212 + 10)
      (Q := fun σ => sr2h2qcfrrRoffInv2 μ tags nT OUT RO tags.length σ)
      (sr2h2qcfrrRoffInv2 μ tags nT OUT RO) tags.length (fun _ => 200) ?s2 ?r2 ?d2 ?b2
      hm ?t2) ?_ ?_
    case s2 =>
      refine ⟨μc, t, ?_, fun τ hτ => ?_, fun x hx => ?_⟩
      · rw [update_frame_setLocal]; simp [setLocal]
      · rw [hz τ (by omega)]; simp [sr2h2qcfrrCn]
      · exact hfr x (by omega)
    case r2 =>
      intro j σ hj hl hI
      exact sr2h2qcfrrRoff2_round hj htg hrow hdis hsp hsp2 hsw hI
    case d2 =>
      intro σ hσ hI
      exact hI
    case b2 =>
      rintro j σ hj hl ⟨μc, t, rfl, -⟩
      exact ⟨trivial, by simp [Expr.val, frame]⟩
    case t2 =>
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]
      nlinarith
    · rintro σ'' ⟨μc2, t2, rfl, hc, hfr2⟩
      refine Ends.pieceThen (Ends.forVar (lim := lim) (P := P) (d := d) (i := 4) (hi := v 0)
        (T := nT * 112 + 10)
        (Q := fun σ => sr2h2qcfrrRoffInv3 μ tags nT OUT RO nT σ)
        (sr2h2qcfrrRoffInv3 μ tags nT OUT RO) nT (fun _ => 100) ?s3 ?r3 ?d3 ?b3
        hnT' ?t3) ?_ ?_
      case s3 =>
        refine ⟨μc2, t2, ?_, fun τ hτ => ?_, fun x hx => hfr2 x hx⟩
        · rw [update_frame_setLocal]; simp [setLocal]
        · rw [hc τ hτ, List.take_length]
          by_cases h0 : τ = 0
          · subst h0
            have hnn : ∀ t ∈ tags, 0 ≤ t := fun t ht => (htg t ht).1
            rw [if_pos le_rfl]
            simp only [Nat.cast_zero, sr2h2qcfrrCn_zero tags hnn, sr2h2qcfrrLt_zero tags hnn]
          · rw [if_neg (by omega)]
      case r3 =>
        intro j σ hj hl hI
        exact sr2h2qcfrrRoff3_round hj hsp hsw (by omega) hI
      case d3 =>
        intro σ hσ hI
        exact hI
      case b3 =>
        rintro j σ hj hl ⟨μc, t, rfl, -⟩
        exact ⟨trivial, by simp [Expr.val, frame]⟩
      case t3 =>
        simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]
        nlinarith
      · rintro σ3 ⟨μc3, t3, rfl, hl3, hfr3⟩
        light_set (0 : ℤ)
        refine ⟨by simp [setLocal], fun τ hτ => ?_, fun x hx => hfr3 x hx⟩
        show μc3 (RO + τ) = _
        rw [hl3 τ hτ, if_pos hτ]
      · omega
    · omega
  · omega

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


/-!
# Hub planner core, stage F RAM, part R: block projection (`ModSr2Hub2PlanQCoreFRamRPrj`)

Prefix `sr2h2qcfrr`. `sr2h2qcfrrPrjBody` (args `[m, OUT, PR]`) writes, for each of the `m` records of
width 6 at `OUT`, the projection `(τ, R.1, 0, 0, 0, 0)` at `PR`. The adjacent-duplicate removal of
the projections is the list of the blocks `(τ, R.1)` (`BLK`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The projection of a record onto `(τ, R.1)`, padded to width 6. -/
def sr2h2qcfrrPrj (r : List ℤ) : List ℤ := [r.getD 0 0, r.getD 1 0, 0, 0, 0, 0]

/-- Locals `3` counter, `4`, `5` the two words. -/
def sr2h2qcfrrPrjBody : Stmt :=
  Stmt.for 3 (v 0) (
    .set 4 (M (v 1 +' k 6 *' v 3)) ;; .set 5 (M (v 1 +' k 6 *' v 3 +' k 1)) ;;
    .store (v 2 +' k 6 *' v 3) (v 4) ;; .store (v 2 +' k 6 *' v 3 +' k 1) (v 5) ;;
    .store (v 2 +' k 6 *' v 3 +' k 2) (k 0) ;; .store (v 2 +' k 6 *' v 3 +' k 3) (k 0) ;;
    .store (v 2 +' k 6 *' v 3 +' k 4) (k 0) ;; .store (v 2 +' k 6 *' v 3 +' k 5) (k 0)) ;;
  .set 0 (k 0)

/-- Time of the projection loop. -/
def sr2h2qcfrrPrjT (m : ℕ) : ℕ := m * 510 + 40

variable {lim : Limits} {P : Program} {d : ℕ}

def sr2h2qcfrrPrjInv (μ : ℕ → ℤ) (L : List (List ℤ)) (OUT PR : ℕ) (q : ℕ) (σ : State) : Prop :=
  ∃ (μc : ℕ → ℤ) (a b : ℤ), σ = ⟨frame [(L.length : ℤ), OUT, PR, q, a, b], μc⟩ ∧
    (∀ i < q, ∀ f < 6, μc (PR + 6 * i + f) = (sr2h2qcfrrPrj (L.getD i [])).getD f 0) ∧
    ∀ x, (x < PR ∨ PR + 6 * q ≤ x) → μc x = μ x

set_option maxHeartbeats 4000000 in
theorem sr2h2qcfrrPrj_round {μ : ℕ → ℤ} {L : List (List ℤ)} {OUT PR q : ℕ} {σ : State}
    (hμ : sr2h2qcfrrRows μ OUT L) (hdis : OUT + 6 * L.length ≤ PR)
    (hw : ∀ r ∈ L, |r.getD 0 0| ≤ lim.word ∧ |r.getD 1 0| ≤ lim.word)
    (hsp : PR + 6 * L.length ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hq : q < L.length)
    (h : sr2h2qcfrrPrjInv μ L OUT PR q σ) :
    Ends lim P d (.set 4 (M (v 1 +' k 6 *' v 3)) ;; .set 5 (M (v 1 +' k 6 *' v 3 +' k 1)) ;;
    .store (v 2 +' k 6 *' v 3) (v 4) ;; .store (v 2 +' k 6 *' v 3 +' k 1) (v 5) ;;
    .store (v 2 +' k 6 *' v 3 +' k 2) (k 0) ;; .store (v 2 +' k 6 *' v 3 +' k 3) (k 0) ;;
    .store (v 2 +' k 6 *' v 3 +' k 4) (k 0) ;; .store (v 2 +' k 6 *' v 3 +' k 5) (k 0)) σ 500
      fun σ' => σ'.loc 3 = ↑q ∧ sr2h2qcfrrPrjInv μ L OUT PR (q + 1)
        { loc := Function.update σ'.loc 3 (↑q + 1), mem := σ'.mem } := by
  obtain ⟨μc, a0, b0, rfl, h1, h2⟩ := h
  have hmem : L.getD q [] ∈ L := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq]; simp
  obtain ⟨hwa, hwb⟩ := hw _ hmem
  have rd : ∀ f < 6, μc (OUT + 6 * q + f) = (L.getD q []).getD f 0 := fun f hf => by
    rw [h2 _ (Or.inl (by omega))]; exact hμ q hq f hf
  have e0 : μc (((OUT : ℤ) + 6 * q).toNat) = (L.getD q []).getD 0 0 := by
    have := rd 0 (by norm_num)
    rw [show ((OUT : ℤ) + 6 * q).toNat = OUT + 6 * q + 0 by omega]; exact this
  have e1 : μc (((OUT : ℤ) + 6 * q + 1).toNat) = (L.getD q []).getD 1 0 := by
    have := rd 1 (by norm_num)
    rw [show ((OUT : ℤ) + 6 * q + 1).toNat = OUT + 6 * q + 1 by omega]; exact this
  light_set ((L.getD q []).getD 0 0) using e0
  light_set ((L.getD q []).getD 1 0) using e1
  light_store (PR + 6 * q) ((L.getD q []).getD 0 0) using sr2h2qcfrrPrj
  light_store (PR + 6 * q + 1) ((L.getD q []).getD 1 0)
  light_store (PR + 6 * q + 2) (0 : ℤ)
  light_store (PR + 6 * q + 3) (0 : ℤ)
  light_store (PR + 6 * q + 4) (0 : ℤ)
  light_store (PR + 6 * q + 5) (0 : ℤ)
  rw [sr2h2qcfrrWr_chain]
  have hW : [(L.getD q []).getD 0 0, (L.getD q []).getD 1 0, 0, 0, 0, 0] =
      sr2h2qcfrrPrj (L.getD q []) := rfl
  rw [hW]
  refine ⟨by simp [setLocal], sr2h2qcfrrWr μc (PR + 6 * q) (sr2h2qcfrrPrj (L.getD q [])), (L.getD q []).getD 0 0, (L.getD q []).getD 1 0, ?_, ?_, ?_⟩
  · rw [update_frame_setLocal]; simp [setLocal]
  · intro i hi f hf
    rcases Nat.lt_or_ge i q with h3 | h3
    · simp only [sr2h2qcfrrWr]
      rw [if_neg (by omega)]; exact h1 i h3 f hf
    · obtain rfl : i = q := by omega
      simp only [sr2h2qcfrrWr, show PR + 6 * i ≤ PR + 6 * i + f ∧ PR + 6 * i + f < PR + 6 * i + 6
        by omega, and_self, ite_true, Nat.add_sub_cancel_left]
  · intro x hx
    simp only [sr2h2qcfrrWr]
    rw [if_neg (by omega)]; exact h2 x (by omega)

set_option maxHeartbeats 4000000 in
/-- **The projections.** -/
theorem sr2h2qcfrrPrj_meets {p : ℕ} (hp : P[p]? = some sr2h2qcfrrPrjBody)
    {μ : ℕ → ℤ} {L : List (List ℤ)} {OUT PR : ℕ}
    (hμ : sr2h2qcfrrRows μ OUT L) (hdis : OUT + 6 * L.length ≤ PR)
    (hw : ∀ r ∈ L, |r.getD 0 0| ≤ lim.word ∧ |r.getD 1 0| ≤ lim.word)
    (hsp : PR + 6 * L.length ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) :
    Meets lim P p d [(L.length : ℤ), OUT, PR] μ (sr2h2qcfrrPrjT L.length) fun r μ' =>
      r = 0 ∧ sr2h2qcfrrRows μ' PR (L.map sr2h2qcfrrPrj) ∧
      ∀ x, (x < PR ∨ PR + 6 * L.length ≤ x) → μ' x = μ x := by
  refine Meets.of_body hp ?_
  unfold sr2h2qcfrrPrjBody sr2h2qcfrrPrjT
  rw [show frame [(L.length : ℤ), OUT, PR] = frame [(L.length : ℤ), OUT, PR, 0, 0, 0]
    from (frame_append_zeros _ 3).symm]
  have hm : (L.length : ℤ) ≤ lim.word := by
    have : (L.length : ℤ) ≤ lim.space := by exact_mod_cast (by omega : L.length ≤ lim.space)
    omega
  refine Ends.pieceThen (Ends.forVar (lim := lim) (P := P) (d := d) (i := 3) (hi := v 0)
    (T := L.length * 508 + 10)
    (Q := fun σ => sr2h2qcfrrPrjInv μ L OUT PR L.length σ)
    (sr2h2qcfrrPrjInv μ L OUT PR) L.length (fun _ => 500) ?s ?r ?dn ?b hm ?t) ?_ ?_
  case s =>
    refine ⟨μ, 0, 0, ?_, fun i hi => absurd hi (by omega), fun x _ => rfl⟩
    simp [setLocal]
  case r =>
    intro j σ hj hl hI
    exact sr2h2qcfrrPrj_round hμ hdis hw hsp hsw hj hI
  case dn =>
    intro σ hσ hI
    exact hI
  case b =>
    rintro j σ hj hl ⟨μc, a, b, rfl, -⟩
    exact ⟨trivial, by simp [Expr.val, frame]⟩
  case t =>
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]
    nlinarith
  · rintro σ' ⟨μc, a, b, rfl, hrows, hfr⟩
    light_set (0 : ℤ)
    refine ⟨by simp [setLocal], ?_, fun x hx => hfr x hx⟩
    intro k hk f hf
    simp only [List.length_map] at hk
    have e : (L.map sr2h2qcfrrPrj).getD k [] = sr2h2qcfrrPrj (L.getD k []) := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hk]
      simp
    show μc _ = _
    rw [e]; exact hrows k hk f hf
  · omega

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# Hub planner core, stage F RAM, part R: pure helpers for the body (`ModSr2Hub2PlanQCoreFRamRBodyMath`)

Prefix `sr2h2qcfrr`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qcfrrRows_tags {μ : ℕ → ℤ} {a : ℕ} {L : List (List ℤ)} (h : sr2h2qcfrrRows μ a L)
    {q : ℕ} (hq : q < L.length) :
    μ (a + 6 * q) = (L.map fun r => r.getD 0 0).getD q 0 := by
  have := h q hq 0 (by norm_num)
  rw [add_zero] at this
  rw [this]
  have e : (L.map fun r => r.getD 0 0).getD q 0 = (L.getD q []).getD 0 0 := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hq]
    simp [List.getElem?_eq_getElem hq]
  rw [e]

theorem sr2h2qcfrrRows_mono {μ μ' : ℕ → ℤ} {a : ℕ} {L : List (List ℤ)}
    (h : sr2h2qcfrrRows μ a L) (hm : ∀ x, a ≤ x → x < a + 6 * L.length → μ' x = μ x) :
    sr2h2qcfrrRows μ' a L := by
  intro k hk f hf
  rw [hm _ (by omega) (by omega)]
  exact h k hk f hf

theorem sr2h2qcfrr_mem_dd (S : List (List ℤ)) (y : List ℤ) : y ∈ sr2h2qcfrrDd S ↔ y ∈ S :=
  sr2h2qcfrr_dd_mem S y

theorem sr2h2qcfrr_mem_sorted (S : List (List ℤ)) (y : List ℤ) :
    y ∈ APSPResearch.Frontier.h2Q3NSorted S ↔ y ∈ S := by
  unfold APSPResearch.Frontier.h2Q3NSorted
  exact (List.perm_insertionSort _ S).mem_iff

theorem sr2h2qcfrr_dd_length_le (S : List (List ℤ)) : (sr2h2qcfrrDd S).length ≤ S.length := by
  rw [sr2h2qcfrr_acc_all]
  simp only [List.length_reverse]
  exact sr2h2qcfrr_acc_len S S.length

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# Hub planner core, stage F RAM, part R: the body (`ModSr2Hub2PlanQCoreFRamRBody`)

Prefix `sr2h2qcfrr`. `sr2h2qcfrrBody` (args `[nE, EDG, SB, n, nSub, nT, RW, WS, RD, RO, PRJ, BLK, BO,
CNT]`): records of the edges at `RW`, sorted in place (scratch `WS`), deduplicated into `RD`
(`nR` records), offsets `RO[0..nT]`, projections at `PRJ`, block heads `BLK` (`nB` records),
block offsets `BO[0..nT]`; the counts `nR`, `nB` at `CNT`, `CNT + 1`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The body of part R. -/
def sr2h2qcfrrBody (pRecs pSort pDd pRoff pPrj : ℕ) : Stmt :=
  .call pRecs [v 0, v 1, v 2, v 6, v 3, v 4] 14 ;;
  .call pSort [v 0, k 6, v 6, v 7] 14 ;;
  .call pDd [v 0, v 6, v 8] 15 ;;
  .call pRoff [v 5, v 15, v 8, v 9] 14 ;;
  .call pPrj [v 15, v 8, v 10] 14 ;;
  .call pDd [v 15, v 10, v 11] 16 ;;
  .call pRoff [v 5, v 16, v 11, v 12] 14 ;;
  .store (v 13) (v 15) ;;
  .store (v 13 +' k 1) (v 16) ;;
  .set 0 (k 0)

/-- Time of the body, for `nE` edges and `nT` tuples. -/
def sr2h2qcfrrBodyT (nT nE : ℕ) : ℕ :=
  sr2h2qcfrrRecsT nE + 500 * ((nE + 1) * (Nat.log 2 nE + 1) * (6 + 1)) +
    2 * sr2h2qcfrrDdT nE + 2 * sr2h2qcfrrRoffT nT nE + sr2h2qcfrrPrjT nE + 400

/-- The sorted, deduplicated records. -/
def sr2h2qcfrrDl (n nSub nE : ℕ) (ed : ℕ → ℕ → ℕ) (sb : ℕ → ℕ) : List (List ℤ) :=
  sr2h2qcfrrDd (APSPResearch.Frontier.h2Q3NSorted (sr2h2qcfrrRecList n nSub nE ed sb))

/-- The block heads. -/
def sr2h2qcfrrBl (n nSub nE : ℕ) (ed : ℕ → ℕ → ℕ) (sb : ℕ → ℕ) : List (List ℤ) :=
  sr2h2qcfrrDd ((sr2h2qcfrrDl n nSub nE ed sb).map sr2h2qcfrrPrj)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem sr2h2qcfrr_rec_mem {n nSub nE : ℕ} {ed : ℕ → ℕ → ℕ} {sb : ℕ → ℕ} {y : List ℤ}
    (h : y ∈ sr2h2qcfrrRecList n nSub nE ed sb) :
    ∃ q < nE, y = sr2h2qcfrrRecQ n nSub ed sb q := by
  simp only [sr2h2qcfrrRecList, List.mem_map, List.mem_range] at h
  obtain ⟨q, hq, rfl⟩ := h
  exact ⟨q, hq, rfl⟩

theorem sr2h2qcfrr_dl_mem {n nSub nE : ℕ} {ed : ℕ → ℕ → ℕ} {sb : ℕ → ℕ} {y : List ℤ} :
    y ∈ sr2h2qcfrrDl n nSub nE ed sb ↔ y ∈ sr2h2qcfrrRecList n nSub nE ed sb := by
  unfold sr2h2qcfrrDl
  rw [sr2h2qcfrr_mem_dd, sr2h2qcfrr_mem_sorted]

theorem sr2h2qcfrr_dl_len {n nSub nE : ℕ} {ed : ℕ → ℕ → ℕ} {sb : ℕ → ℕ} :
    (sr2h2qcfrrDl n nSub nE ed sb).length ≤ nE := by
  unfold sr2h2qcfrrDl
  refine le_trans (sr2h2qcfrr_dd_length_le _) ?_
  rw [APSPResearch.Frontier.h2q3ngk_sorted_length]
  simp [sr2h2qcfrrRecList]

theorem sr2h2qcfrr_bl_len {n nSub nE : ℕ} {ed : ℕ → ℕ → ℕ} {sb : ℕ → ℕ} :
    (sr2h2qcfrrBl n nSub nE ed sb).length ≤ nE := by
  unfold sr2h2qcfrrBl
  refine le_trans (sr2h2qcfrr_dd_length_le _) ?_
  simpa using sr2h2qcfrr_dl_len (n := n) (nSub := nSub) (nE := nE) (ed := ed) (sb := sb)

set_option maxHeartbeats 16000000 in
/-- **Part R.** -/
theorem sr2h2qcfrrBody_meets {p pRecs pE pSort pDd pRoff pPrj : ℕ}
    (hp : P[p]? = some (sr2h2qcfrrBody pRecs pSort pDd pRoff pPrj))
    (hRecs : P[pRecs]? = some (sr2h2qcfrrRecs pE)) (hE : P[pE]? = some sr2h2qcfrrEdge)
    (hSort : P[pSort]? = some APSPResearch.Frontier.h2q3sSortBody)
    (hDd : P[pDd]? = some sr2h2qcfrrDdBody) (hRoff : P[pRoff]? = some sr2h2qcfrrRoffBody)
    (hPrj : P[pPrj]? = some sr2h2qcfrrPrjBody)
    (hStd : Std lim) (hd : d + 4 ≤ lim.depth)
    {μ : ℕ → ℤ} {nE EDG SB n nSub nT RW WS RD RO PRJ BLK BO CNT : ℕ}
    (ed : ℕ → ℕ → ℕ) (sb : ℕ → ℕ)
    (hed : ∀ q < nE, ∀ f < 5, μ (EDG + 5 * q + f) = (ed q f : ℤ))
    (hsb : ∀ q < nE, μ (SB + ed q 1) = (sb q : ℤ))
    (hbd : ∀ q < nE, ed q 2 < n ∧ ed q 3 < nSub ∧ ed q 0 < n ∧ sb q < nSub ∧
      (ed q 4 : ℤ) ≤ lim.word)
    (hτ : ∀ q < nE, ed q 4 < nT) (hn : (n : ℤ) ≤ lim.word)
    (hK : ((n * nSub) * (n * nSub) : ℕ) ≤ lim.word)
    (hEDG : EDG + 5 * nE ≤ RW) (hSBd : ∀ q < nE, SB + ed q 1 < RW ∨ CNT + 2 ≤ SB + ed q 1)
    (hSBs : ∀ q < nE, SB + ed q 1 < lim.space)
    (l1 : RW + 6 * nE ≤ WS) (l2 : WS + 6 * nE ≤ RD) (l3 : RD + 6 * nE ≤ RO)
    (l4 : RO + nT + 1 ≤ PRJ) (l5 : PRJ + 6 * nE ≤ BLK) (l6 : BLK + 6 * nE ≤ BO)
    (l7 : BO + nT + 1 ≤ CNT) (l8 : CNT + 2 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) :
    Meets lim P p d [(nE : ℤ), EDG, SB, n, nSub, nT, RW, WS, RD, RO, PRJ, BLK, BO, CNT] μ
      (sr2h2qcfrrBodyT nT nE) fun r μ' => r = 0 ∧
        sr2h2qcfrrRows μ' RD (sr2h2qcfrrDl n nSub nE ed sb) ∧
        (∀ τ ≤ nT, μ' (RO + τ) =
          (sr2h2qcfrrLt ((sr2h2qcfrrDl n nSub nE ed sb).map fun r => r.getD 0 0) τ : ℕ)) ∧
        sr2h2qcfrrRows μ' BLK (sr2h2qcfrrBl n nSub nE ed sb) ∧
        (∀ τ ≤ nT, μ' (BO + τ) =
          (sr2h2qcfrrLt ((sr2h2qcfrrBl n nSub nE ed sb).map fun r => r.getD 0 0) τ : ℕ)) ∧
        μ' CNT = (sr2h2qcfrrDl n nSub nE ed sb).length ∧
        μ' (CNT + 1) = (sr2h2qcfrrBl n nSub nE ed sb).length ∧
        ∀ x, (x < RW ∨ CNT + 2 ≤ x) → μ' x = μ x := by
  refine Meets.of_body hp ?_
  unfold sr2h2qcfrrBody
  rw [show frame [(nE : ℤ), EDG, SB, n, nSub, nT, RW, WS, RD, RO, PRJ, BLK, BO, CNT] =
    frame [(nE : ℤ), EDG, SB, n, nSub, nT, RW, WS, RD, RO, PRJ, BLK, BO, CNT, 0, 0, 0]
    from (frame_append_zeros _ 3).symm]
  have hsp0 : lim.space ≤ lim.space := le_rfl
  have hsp1 : RW + 6 * nE ≤ lim.space := by omega
  -- Step 1: the records
  light_call (sr2h2qcfrrRecs_meets (d := d + 1) hRecs hE ed sb (by omega) hed hsb hbd hK hEDG
    (fun q hq => by rcases hSBd q hq with h | h <;> [left; right] <;> omega) hSBs hsp1 hsw)
    using sr2h2qcfrrBodyT, sr2h2qcfrrRecsT with r μ1 ⟨-, hr1, hf1⟩
  set Lrec := sr2h2qcfrrRecList n nSub nE ed sb with hLrec
  set Ssort := APSPResearch.Frontier.h2Q3NSorted Lrec with hSsort
  set Dl := sr2h2qcfrrDl n nSub nE ed sb with hDl
  have hDl' : Dl = sr2h2qcfrrDd Ssort := rfl
  have hLlen : Lrec.length = nE := sr2h2qcfrrRecList_len n nSub nE ed sb
  have hSlen : Ssort.length = nE := by rw [hSsort, APSPResearch.Frontier.h2q3ngk_sorted_length, hLlen]
  have hDlen : (sr2h2qcfrrDd Ssort).length = Dl.length := rfl
  have hL6 : ∀ r ∈ Lrec, r.length = 6 := by
    intro r hr
    obtain ⟨q, -, rfl⟩ := sr2h2qcfrr_rec_mem hr
    rfl
  have hS6 : ∀ r ∈ Ssort, r.length = 6 := fun r hr => hL6 r ((sr2h2qcfrr_mem_sorted _ _).1 hr)
  have hD6 : ∀ r ∈ Dl, r.length = 6 := fun r hr => hL6 r (sr2h2qcfrr_dl_mem.1 hr)
  have hnR : Dl.length ≤ nE := sr2h2qcfrr_dl_len
  have hmw : ((nE * 6 : ℕ) : ℤ) ≤ lim.word := by
    have : nE * 6 ≤ lim.space := by omega
    have : ((nE * 6 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast this
    omega
  -- Step 2: the sort
  light_call (sr2h2qcfrrSort_meets (d := d + 1) hSort hStd (m := nE) (a := RW) (ws := WS)
    (rows := Lrec) (μ := μ1) hLlen hL6 (sr2h2qcfrr_recs_seg hr1) (by omega) (by omega) hmw)
    using sr2h2qcfrrBodyT, sr2h2qcfrrRecsT with r μ2 ⟨hf2, hs2⟩
  have hrows2 : sr2h2qcfrrRows μ2 RW Ssort := sr2h2qcfrr_rows_of_seg hS6 hs2
  -- Step 3: the compaction
  have hDdm := sr2h2qcfrrDd_meets (d := d + 1) hDd (μ := μ2) (S := Ssort) (A := RW) (OUT := RD)
    hS6 hrows2 (by omega) (by omega) hsw
  rw [hSlen] at hDdm
  light_call hDdm using sr2h2qcfrrBodyT, sr2h2qcfrrRecsT, sr2h2qcfrrDdT with r μ3 ⟨hr3, hrows3, hf3⟩
  subst hr3
  rw [← hDl'] at hrows3 hf3
  -- Step 4: the offsets
  have htg : ∀ t ∈ Dl.map (fun r : List ℤ => r.getD 0 0), 0 ≤ t ∧ t < (nT : ℤ) := by
    intro t ht
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ht
    obtain ⟨q, hq, rfl⟩ := sr2h2qcfrr_rec_mem (sr2h2qcfrr_dl_mem.1 hr)
    have := hτ q hq
    simp only [sr2h2qcfrrRecQ, sr2h2qcfrrRaw, List.getD_cons_zero]
    exact ⟨by positivity, by exact_mod_cast this⟩
  have hRoffm := sr2h2qcfrrRoff_meets (d := d + 1) hRoff (μ := μ3) (tags := Dl.map (fun r => r.getD 0 0))
    (nT := nT) (OUT := RD) (RO := RO) htg
    (fun q hq => sr2h2qcfrrRows_tags hrows3 (by simpa using hq))
    (Or.inl (by simp only [List.length_map]; omega)) (by omega)
    (by simp only [List.length_map]; omega) hsw
  rw [List.length_map] at hRoffm
  light_call hRoffm using sr2h2qcfrrBodyT, sr2h2qcfrrRecsT, sr2h2qcfrrDdT, sr2h2qcfrrRoffT with r μ4 ⟨hr4, hro4, hf4⟩
  subst hr4
  have hrows4 : sr2h2qcfrrRows μ4 RD Dl :=
    sr2h2qcfrrRows_mono hrows3 (fun x h1 h2 => hf4 x (by omega))
  -- Step 5: the projections
  have hw : ∀ r ∈ Dl, |r.getD 0 0| ≤ lim.word ∧ |r.getD 1 0| ≤ lim.word := by
    intro r hr
    obtain ⟨q, hq, rfl⟩ := sr2h2qcfrr_rec_mem (sr2h2qcfrr_dl_mem.1 hr)
    obtain ⟨b1, b2, b3, b4, b5⟩ := hbd q hq
    simp only [sr2h2qcfrrRecQ, sr2h2qcfrrRaw, List.getD_cons_zero, List.getD_cons_succ]
    constructor
    · rw [abs_of_nonneg (by positivity)]; exact b5
    · rw [abs_of_nonneg (by positivity)]
      exact le_trans (by exact_mod_cast b1.le) hn
  have hPrjm := sr2h2qcfrrPrj_meets (d := d + 1) hPrj (μ := μ4) (L := Dl) (OUT := RD) (PR := PRJ)
    hrows4 (by omega) hw (by omega) hsw
  light_call hPrjm using sr2h2qcfrrBodyT, sr2h2qcfrrRecsT, sr2h2qcfrrDdT, sr2h2qcfrrRoffT,
    sr2h2qcfrrPrjT with r μ5 ⟨hr5, hprj5, hf5⟩
  -- Step 6: the blocks
  set Bl := sr2h2qcfrrBl n nSub nE ed sb with hBl
  have hBl' : Bl = sr2h2qcfrrDd (Dl.map sr2h2qcfrrPrj) := rfl
  have hBlen : Bl.length ≤ nE := sr2h2qcfrr_bl_len
  have hBlen' : (sr2h2qcfrrDd (Dl.map sr2h2qcfrrPrj)).length = Bl.length := rfl
  have hP6 : ∀ r ∈ Dl.map sr2h2qcfrrPrj, r.length = 6 := by
    intro r hr
    obtain ⟨r', -, rfl⟩ := List.mem_map.1 hr
    rfl
  have hDdm2 := sr2h2qcfrrDd_meets (d := d + 1) hDd (μ := μ5) (S := Dl.map sr2h2qcfrrPrj)
    (A := PRJ) (OUT := BLK) hP6 hprj5 (by simp only [List.length_map]; omega)
    (by simp only [List.length_map]; omega) hsw
  rw [List.length_map] at hDdm2
  light_call hDdm2 using sr2h2qcfrrBodyT, sr2h2qcfrrRecsT, sr2h2qcfrrDdT, sr2h2qcfrrRoffT,
    sr2h2qcfrrPrjT with r μ6 ⟨hr6, hrows6, hf6⟩
  subst hr6
  rw [← hBl'] at hrows6 hf6
  -- Step 7: the block offsets
  have htg2 : ∀ t ∈ Bl.map (fun r : List ℤ => r.getD 0 0), 0 ≤ t ∧ t < (nT : ℤ) := by
    intro t ht
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ht
    rw [hBl', sr2h2qcfrr_mem_dd] at hr
    obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hr
    exact htg _ (List.mem_map.2 ⟨r', hr', rfl⟩)
  have hRoffm2 := sr2h2qcfrrRoff_meets (d := d + 1) hRoff (μ := μ6)
    (tags := Bl.map (fun r => r.getD 0 0)) (nT := nT) (OUT := BLK) (RO := BO) htg2
    (fun q hq => sr2h2qcfrrRows_tags hrows6 (by simpa using hq))
    (Or.inl (by simp only [List.length_map]; omega)) (by omega)
    (by simp only [List.length_map]; omega) hsw
  rw [List.length_map] at hRoffm2
  light_call hRoffm2 using sr2h2qcfrrBodyT, sr2h2qcfrrRecsT, sr2h2qcfrrDdT, sr2h2qcfrrRoffT,
    sr2h2qcfrrPrjT with r μ7 ⟨hr7, hro7, hf7⟩
  subst hr7
  -- Step 8: the counts
  light_store CNT (Dl.length : ℤ) using sr2h2qcfrrBodyT, sr2h2qcfrrRecsT, sr2h2qcfrrDdT,
    sr2h2qcfrrRoffT, sr2h2qcfrrPrjT
  light_store (CNT + 1) (Bl.length : ℤ) using sr2h2qcfrrBodyT, sr2h2qcfrrRecsT, sr2h2qcfrrDdT,
    sr2h2qcfrrRoffT, sr2h2qcfrrPrjT
  light_set (0 : ℤ) using sr2h2qcfrrBodyT, sr2h2qcfrrRecsT, sr2h2qcfrrDdT,
    sr2h2qcfrrRoffT, sr2h2qcfrrPrjT
  have hμF : ∀ x, x ≠ CNT → x ≠ CNT + 1 →
      Function.update (Function.update μ7 CNT (Dl.length : ℤ)) (CNT + 1) (Bl.length : ℤ) x = μ7 x := by
    intro x h1 h2
    rw [Function.update_of_ne h2, Function.update_of_ne h1]
  dsimp only
  refine ⟨by simp [setLocal], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine sr2h2qcfrrRows_mono hrows4 fun x h1 h2 => ?_
    rw [hμF x (by omega) (by omega), hf7 x (by omega), hf6 x (by omega), hf5 x (by omega)]
  · intro τ hτ
    rw [hμF _ (by omega) (by omega), hf7 _ (by omega), hf6 _ (by omega), hf5 _ (by omega)]
    exact hro4 τ hτ
  · refine sr2h2qcfrrRows_mono hrows6 fun x h1 h2 => ?_
    rw [hμF x (by omega) (by omega), hf7 x (by omega)]
  · intro τ hτ
    rw [hμF _ (by omega) (by omega)]
    exact hro7 τ hτ
  · rw [Function.update_of_ne (by omega), Function.update_self]
  · rw [Function.update_self]
  · intro x hx
    rw [hμF x (by omega) (by omega), hf7 x (by omega), hf6 x (by omega), hf5 x (by omega),
      hf4 x (by omega), hf3 x (by omega), hf2 x (by omega) (by omega), hf1 x (by omega)]

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# Hub planner core, stage F RAM, part C: sort, dedup, offsets (`ModSr2Hub2PlanQCoreFRamCSdo`)

Prefix `sr2h2qcfc`. `sr2h2qcfcSdo` (args `[m, A, WS, OUT, nT, OFF, CNT]`): the `m` width-6 records at `A`
(tags `< nT` in word 0) are sorted in place (scratch `WS`), deduplicated into `OUT`, offsets `OFF[0..nT]`,
and the length of the result is stored at `CNT`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The body. -/
def sr2h2qcfcSdo (pSort pDd pRoff : ℕ) : Stmt :=
  .call pSort [v 0, k 6, v 1, v 2] 7 ;;
  .call pDd [v 0, v 1, v 3] 8 ;;
  .call pRoff [v 4, v 8, v 3, v 5] 9 ;;
  .store (v 6) (v 8) ;;
  .set 0 (k 0)

/-- Time. -/
def sr2h2qcfcSdoT (nT m : ℕ) : ℕ :=
  500 * ((m + 1) * (Nat.log 2 m + 1) * (6 + 1)) + sr2h2qcfrrDdT m + sr2h2qcfrrRoffT nT m + 200

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
theorem sr2h2qcfcSdo_meets {p pSort pDd pRoff : ℕ}
    (hp : P[p]? = some (sr2h2qcfcSdo pSort pDd pRoff))
    (hSort : P[pSort]? = some APSPResearch.Frontier.h2q3sSortBody)
    (hDd : P[pDd]? = some sr2h2qcfrrDdBody) (hRoff : P[pRoff]? = some sr2h2qcfrrRoffBody)
    (hStd : Std lim) (hd : d + 3 ≤ lim.depth)
    {μ : ℕ → ℤ} {S : List (List ℤ)} {A WS OUT nT OFF CNT : ℕ}
    (hS6 : ∀ r ∈ S, r.length = 6) (hseg : Seg μ A S.flatten)
    (htg : ∀ r ∈ S, 0 ≤ r.getD 0 0 ∧ r.getD 0 0 < nT)
    (l1 : A + 6 * S.length ≤ WS) (l2 : WS + 6 * S.length ≤ OUT) (l3 : OUT + 6 * S.length ≤ OFF)
    (l4 : OFF + nT + 1 ≤ CNT) (l5 : CNT + 1 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) :
    Meets lim P p d [(S.length : ℤ), A, WS, OUT, nT, OFF, CNT] μ (sr2h2qcfcSdoT nT S.length)
      fun r μ' => r = 0 ∧
        sr2h2qcfrrRows μ' OUT (sr2h2qcfrrDd (APSPResearch.Frontier.h2Q3NSorted S)) ∧
        (∀ τ ≤ nT, μ' (OFF + τ) = (sr2h2qcfrrLt ((sr2h2qcfrrDd
          (APSPResearch.Frontier.h2Q3NSorted S)).map fun r => r.getD 0 0) τ : ℕ)) ∧
        μ' CNT = (sr2h2qcfrrDd (APSPResearch.Frontier.h2Q3NSorted S)).length ∧
        ∀ x, (x < A ∨ CNT + 1 ≤ x) → μ' x = μ x := by
  refine Meets.of_body hp ?_
  unfold sr2h2qcfcSdo
  rw [show frame [(S.length : ℤ), A, WS, OUT, nT, OFF, CNT] =
    frame [(S.length : ℤ), A, WS, OUT, nT, OFF, CNT, 0, 0, 0] from (frame_append_zeros _ 3).symm]
  set m := S.length with hm
  set Ssort := APSPResearch.Frontier.h2Q3NSorted S with hSsort
  set Dl := sr2h2qcfrrDd Ssort with hDl
  have hSlen : Ssort.length = m := by rw [hSsort, APSPResearch.Frontier.h2q3ngk_sorted_length]
  have hS6' : ∀ r ∈ Ssort, r.length = 6 := fun r hr => hS6 r ((sr2h2qcfrr_mem_sorted _ _).1 hr)
  have hD6 : ∀ r ∈ Dl, r.length = 6 := fun r hr =>
    hS6' r ((sr2h2qcfrr_dd_mem _ _).1 hr)
  have hnR : Dl.length ≤ m := by
    have h1 : (sr2h2qcfrrDd Ssort).length ≤ Ssort.length := sr2h2qcfrr_dd_length_le Ssort
    rw [hSlen] at h1
    exact h1
  have hmw : ((m * 6 : ℕ) : ℤ) ≤ lim.word := by
    have : m * 6 ≤ lim.space := by omega
    have : ((m * 6 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast this
    omega
  have hsL : S.flatten.length = 6 * m := by
    rw [List.length_flatten]
    have : S.map List.length = List.replicate m 6 := by
      apply List.eq_replicate_iff.2
      refine ⟨by simp [hm], fun x hx => ?_⟩
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
      exact hS6 r hr
    rw [this]; simp; omega
  light_call (sr2h2qcfrrSort_meets (d := d + 1) hSort hStd (m := m) (a := A) (ws := WS)
    (rows := S) (μ := μ) rfl hS6 hseg (by omega) (by omega) hmw)
    using sr2h2qcfcSdoT with r μ2 ⟨hf2, hs2⟩
  have hrows2 : sr2h2qcfrrRows μ2 A Ssort := sr2h2qcfrr_rows_of_seg hS6' hs2
  have hDlen : (sr2h2qcfrrDd Ssort).length = Dl.length := rfl
  have hDdm := sr2h2qcfrrDd_meets (d := d + 1) hDd (μ := μ2) (S := Ssort) (A := A) (OUT := OUT)
    hS6' hrows2 (by omega) (by omega) hsw
  rw [hSlen] at hDdm
  light_call hDdm using sr2h2qcfcSdoT, sr2h2qcfrrDdT with r μ3 ⟨hr3, hrows3, hf3⟩
  subst hr3
  have htg' : ∀ t ∈ Dl.map (fun r : List ℤ => r.getD 0 0), 0 ≤ t ∧ t < (nT : ℤ) := by
    intro t ht
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ht
    exact htg r ((sr2h2qcfrr_mem_sorted _ _).1 ((sr2h2qcfrr_dd_mem _ _).1 hr))
  have hRoffm := sr2h2qcfrrRoff_meets (d := d + 1) hRoff (μ := μ3)
    (tags := Dl.map (fun r => r.getD 0 0)) (nT := nT) (OUT := OUT) (RO := OFF) htg'
    (fun q hq => sr2h2qcfrrRows_tags hrows3 (by simpa using hq))
    (Or.inl (by simp only [List.length_map]; omega)) (by omega)
    (by simp only [List.length_map]; omega) hsw
  rw [List.length_map] at hRoffm
  light_call hRoffm using sr2h2qcfcSdoT, sr2h2qcfrrDdT, sr2h2qcfrrRoffT with r μ4 ⟨hr4, hro4, hf4⟩
  subst hr4
  light_store CNT (Dl.length : ℤ) using sr2h2qcfcSdoT, sr2h2qcfrrDdT, sr2h2qcfrrRoffT
  light_set (0 : ℤ) using sr2h2qcfcSdoT, sr2h2qcfrrDdT, sr2h2qcfrrRoffT
  dsimp only
  refine ⟨by simp [setLocal], ?_, ?_, ?_, ?_⟩
  · refine sr2h2qcfrrRows_mono hrows3 fun x h1 h2 => ?_
    rw [Function.update_of_ne (by omega), hf4 x (by omega)]
  · intro τ hτ
    rw [Function.update_of_ne (by omega)]
    exact hro4 τ hτ
  · rw [Function.update_self]
  · intro x hx
    rw [Function.update_of_ne (by omega), hf4 x (by omega), hf3 x (by omega), hf2 x (by omega) (by omega)]

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# Hub planner core, stage F RAM, part C: the generic emit loop (`ModSr2Hub2PlanQCoreFRamCLoop`)

Prefix `sr2h2qcfc`. `sr2h2qcfcLoop pStep` (args `[nR, cnt0, buf, RD, CO, CJ, nSub, RB, RS, EY, n]`, locals
`11` = row counter) calls the step procedure `pStep` (args `[q, cnt, buf, RD, CO, CJ, nSub, RB, RS, EY, n]`)
for `q < nR`, threading the record count `cnt` (the step returns the new count) and returns the final count.
The step appends the records `app q` (6-word rows) at `buf + 6 * cnt`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qcfc_getD_app_left (L M : List (List ℤ)) {k : ℕ} (h : k < L.length) :
    (L ++ M).getD k [] = L.getD k [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem sr2h2qcfc_getD_app_right (L M : List (List ℤ)) {k : ℕ} (h : L.length ≤ k) :
    (L ++ M).getD k [] = M.getD (k - L.length) [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem sr2h2qcfc_fm_succ (app : ℕ → List (List ℤ)) (q : ℕ) :
    (List.range (q + 1)).flatMap app = (List.range q).flatMap app ++ app q := by
  simp [List.range_succ]

theorem sr2h2qcfc_fm_mono (app : ℕ → List (List ℤ)) {a b : ℕ} (h : a ≤ b) :
    ((List.range a).flatMap app).length ≤ ((List.range b).flatMap app).length := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b hb ih => rw [sr2h2qcfc_fm_succ, List.length_append]; omega

/-- The loop. -/
def sr2h2qcfcLoop (pStep : ℕ) : Stmt :=
  Stmt.for 11 (v 0) (.call pStep [v 11, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10] 1) ;;
  .set 0 (v 1)

/-- Time of the loop given the step times. -/
def sr2h2qcfcLoopT (nR : ℕ) (Tq : ℕ → ℕ) : ℕ := ∑ q ∈ Finset.range nR, (Tq q + 60) + 60

/-- The invariant: the first `q` rows are emitted. -/
def sr2h2qcfcLoopInv (μ : ℕ → ℤ) (nR cnt0 buf RD CO CJ nSub RB RS EY n : ℕ)
    (app : ℕ → List (List ℤ)) (q : ℕ) (σ : State) : Prop :=
  ∃ μc : ℕ → ℤ, σ = ⟨frame [(nR : ℤ), ((cnt0 + ((List.range q).flatMap app).length : ℕ) : ℤ), buf,
      RD, CO, CJ, nSub, RB, RS, EY, n, q], μc⟩ ∧
    (∀ k < ((List.range q).flatMap app).length, ∀ f < 6,
      μc (buf + 6 * (cnt0 + k) + f) = (((List.range q).flatMap app).getD k []).getD f 0) ∧
    ∀ x, (x < buf + 6 * cnt0 ∨ buf + 6 * (cnt0 + ((List.range q).flatMap app).length) ≤ x) →
      μc x = μ x

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
theorem sr2h2qcfcLoop_round {pStep : ℕ} {μ : ℕ → ℤ} {nR cnt0 buf RD CO CJ nSub RB RS EY n : ℕ}
    (app : ℕ → List (List ℤ)) (Tq : ℕ → ℕ) (cap : ℕ)
    (hcap : cnt0 + ((List.range nR).flatMap app).length ≤ cap)
    (hstep : ∀ q < nR, ∀ (μ' : ℕ → ℤ) (c : ℕ),
      (∀ x, (x < buf ∨ buf + 6 * cap ≤ x) → μ' x = μ x) → c + (app q).length ≤ cap →
      Meets lim P pStep (d + 1) [(q : ℤ), c, buf, RD, CO, CJ, nSub, RB, RS, EY, n] μ' (Tq q)
        fun r μ'' => r = ((c + (app q).length : ℕ) : ℤ) ∧
          (∀ k < (app q).length, ∀ f < 6,
            μ'' (buf + 6 * (c + k) + f) = ((app q).getD k []).getD f 0) ∧
          ∀ x, (x < buf + 6 * c ∨ buf + 6 * (c + (app q).length) ≤ x) → μ'' x = μ' x)
    (hd : d + 1 ≤ lim.depth) {q : ℕ} {σ : State} (hq : q < nR)
    (h : sr2h2qcfcLoopInv μ nR cnt0 buf RD CO CJ nSub RB RS EY n app q σ) :
    Ends lim P d
      (Stmt.call pStep [v 11, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10] 1)
      σ (Tq q + 50) fun σ' =>
      σ'.loc 11 = ↑q ∧ sr2h2qcfcLoopInv μ nR cnt0 buf RD CO CJ nSub RB RS EY n app (q + 1)
        { loc := Function.update σ'.loc 11 (↑q + 1), mem := σ'.mem } := by
  obtain ⟨μc, rfl, h1, h2⟩ := h
  have hrng := sr2h2qcfc_fm_succ app q
  have hmono := sr2h2qcfc_fm_mono app (a := q + 1) (b := nR) hq
  rw [hrng, List.length_append] at hmono
  set L := (List.range q).flatMap app with hL
  have hc : cnt0 + L.length + (app q).length ≤ cap := by omega
  have hout : ∀ x, (x < buf ∨ buf + 6 * cap ≤ x) → μc x = μ x := fun x hx =>
    h2 x (by omega)
  light_call (hstep q hq μc (cnt0 + L.length) hout hc) with r μ' ⟨hr, hws, hfr⟩
  subst hr
  refine ⟨by simp [setLocal], μ', ?_, ?_, ?_⟩
  · show _ = _
    simp only [update_frame_setLocal]
    rw [hrng, List.length_append]
    simp [setLocal, add_assoc]
  · rw [hrng, List.length_append]
    intro k hk f hf
    by_cases hkL : k < L.length
    · rw [sr2h2qcfc_getD_app_left _ _ hkL, hfr _ (Or.inl (by omega))]
      exact h1 k hkL f hf
    · rw [sr2h2qcfc_getD_app_right _ _ (by omega)]
      have := hws (k - L.length) (by omega) f hf
      rwa [show cnt0 + L.length + (k - L.length) = cnt0 + k by omega] at this
  · intro x hx
    rw [hrng, List.length_append] at hx
    rw [hfr x (by omega)]
    exact h2 x (by omega)

set_option maxHeartbeats 4000000 in
/-- **The emit loop.** -/
theorem sr2h2qcfcLoop_meets {p pStep : ℕ} (hp : P[p]? = some (sr2h2qcfcLoop pStep))
    {μ : ℕ → ℤ} {nR cnt0 buf RD CO CJ nSub RB RS EY n : ℕ}
    (app : ℕ → List (List ℤ)) (Tq : ℕ → ℕ) (cap : ℕ)
    (hcap : cnt0 + ((List.range nR).flatMap app).length ≤ cap)
    (hstep : ∀ q < nR, ∀ (μ' : ℕ → ℤ) (c : ℕ),
      (∀ x, (x < buf ∨ buf + 6 * cap ≤ x) → μ' x = μ x) → c + (app q).length ≤ cap →
      Meets lim P pStep (d + 1) [(q : ℤ), c, buf, RD, CO, CJ, nSub, RB, RS, EY, n] μ' (Tq q)
        fun r μ'' => r = ((c + (app q).length : ℕ) : ℤ) ∧
          (∀ k < (app q).length, ∀ f < 6,
            μ'' (buf + 6 * (c + k) + f) = ((app q).getD k []).getD f 0) ∧
          ∀ x, (x < buf + 6 * c ∨ buf + 6 * (c + (app q).length) ≤ x) → μ'' x = μ' x)
    (hd : d + 2 ≤ lim.depth) (hnR : (nR : ℤ) ≤ lim.word) :
    Meets lim P p d [(nR : ℤ), cnt0, buf, RD, CO, CJ, nSub, RB, RS, EY, n] μ (sr2h2qcfcLoopT nR Tq)
      fun r μ' => r = ((cnt0 + ((List.range nR).flatMap app).length : ℕ) : ℤ) ∧
        (∀ k < ((List.range nR).flatMap app).length, ∀ f < 6,
          μ' (buf + 6 * (cnt0 + k) + f) = (((List.range nR).flatMap app).getD k []).getD f 0) ∧
        ∀ x, (x < buf + 6 * cnt0 ∨ buf + 6 * (cnt0 + ((List.range nR).flatMap app).length) ≤ x) →
          μ' x = μ x := by
  refine Meets.of_body hp ?_
  unfold sr2h2qcfcLoop sr2h2qcfcLoopT
  rw [show frame [(nR : ℤ), cnt0, buf, RD, CO, CJ, nSub, RB, RS, EY, n] =
    frame [(nR : ℤ), cnt0, buf, RD, CO, CJ, nSub, RB, RS, EY, n, 0] from
    (frame_append_zeros _ 1).symm]
  refine Ends.pieceThen (Ends.forVar (lim := lim) (P := P) (d := d) (i := 11) (hi := v 0)
    (T := ∑ q ∈ Finset.range nR, (Tq q + 60) + 10)
    (Q := fun σ => sr2h2qcfcLoopInv μ nR cnt0 buf RD CO CJ nSub RB RS EY n app nR σ)
    (sr2h2qcfcLoopInv μ nR cnt0 buf RD CO CJ nSub RB RS EY n app) nR (fun q => Tq q + 50)
    ?start ?round ?done ?bound hnR ?hT) ?_ ?_
  case start =>
    refine ⟨μ, ?_, fun k hk => absurd hk (by simp), fun x _ => rfl⟩
    simp only [update_frame_setLocal]
    simp [setLocal]
  case round =>
    intro j σ hj hl hI
    exact sr2h2qcfcLoop_round app Tq cap hcap hstep (by omega) hj hI
  case done =>
    intro σ hσ hI
    exact hI
  case bound =>
    rintro j σ hj hl ⟨μc, rfl, -⟩
    exact ⟨trivial, by simp [Expr.val, frame]⟩
  case hT =>
    simp only [Expr.cost]
    have : ∑ j ∈ Finset.range nR, (1 + (Tq j + 50) + 7) ≤ ∑ q ∈ Finset.range nR, (Tq q + 60) :=
      Finset.sum_le_sum fun j _ => by omega
    omega
  · rintro σ' ⟨μc, rfl, hm1, hm2⟩
    light_set (((cnt0 + ((List.range nR).flatMap app).length : ℕ) : ℤ))
    refine ⟨by simp [setLocal, frame], hm1, hm2⟩
  · have : ∑ q ∈ Finset.range nR, (Tq q + 60) + 10 + 3 ≤ ∑ q ∈ Finset.range nR, (Tq q + 60) + 60 := by
      omega
    omega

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


/-!
# Hub planner core, stage F RAM, part C: the column step (`ModSr2Hub2PlanQCoreFRamCCol`)

Prefix `sr2h2qcfc`. `sr2h2qcfcColRow` is the step procedure (args `[q, cnt, buf, RD, CO, CJ, nSub, RB, RS,
EY, n]`, locals `11` tag, `12` key, `13` lo, `14` len, `15` counter, `16` name): for row `q` of `RD`
(`(τ, R.1, R.2, D.1, D.2, key)`), appends the records `(τ, j, 0, 0, 0, 0)` for the names `j` of the run
`CJ[CO[key] ..CO[key+1])`, `key = D.1 * nSub + D.2`, at `buf + 6 * cnt`, and returns the new count.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The record of tag `t` and name `j`. -/
def sr2h2qcfcRecZ (t : ℤ) (j : ℕ) : List ℤ := [t, (j : ℤ), 0, 0, 0, 0]

/-- The records of a run. -/
def sr2h2qcfcCApp (t : ℤ) (run : List ℕ) : List (List ℤ) := run.map (sr2h2qcfcRecZ t)

theorem sr2h2qcfc_capp_getD (t : ℤ) (run : List ℕ) {k : ℕ} (h : k < run.length) :
    (sr2h2qcfcCApp t run).getD k [] = sr2h2qcfcRecZ t (run.getD k 0) := by
  simp [sr2h2qcfcCApp, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem sr2h2qcfc_capp_len (t : ℤ) (run : List ℕ) : (sr2h2qcfcCApp t run).length = run.length := by
  simp [sr2h2qcfcCApp]

/-- The column step. -/
def sr2h2qcfcColRow : Stmt :=
  .set 11 (M (v 3 +' k 6 *' v 0)) ;;
  .set 12 (M (v 3 +' k 6 *' v 0 +' k 3) *' v 6 +' M (v 3 +' k 6 *' v 0 +' k 4)) ;;
  .set 13 (M (v 4 +' v 12)) ;;
  .set 14 (M (v 4 +' v 12 +' k 1) -' v 13) ;;
  Stmt.for 15 (v 14) (
    .set 16 (M (v 5 +' v 13 +' v 15)) ;;
    .store (v 2 +' k 6 *' (v 1 +' v 15)) (v 11) ;;
    .store (v 2 +' k 6 *' (v 1 +' v 15) +' k 1) (v 16) ;;
    .store (v 2 +' k 6 *' (v 1 +' v 15) +' k 2) (k 0) ;;
    .store (v 2 +' k 6 *' (v 1 +' v 15) +' k 3) (k 0) ;;
    .store (v 2 +' k 6 *' (v 1 +' v 15) +' k 4) (k 0) ;;
    .store (v 2 +' k 6 *' (v 1 +' v 15) +' k 5) (k 0)) ;;
  .set 0 (v 1 +' v 14)

/-- Time of the round. -/
def sr2h2qcfcColRoundT : ℕ := 400

/-- Time of the step for a run of length `g`. -/
def sr2h2qcfcColT (g : ℕ) : ℕ := g * (sr2h2qcfcColRoundT + 10) + 200

/-- The invariant of the inner loop. -/
def sr2h2qcfcColInv (μ : ℕ → ℤ) (q c buf RD CO CJ nSub RB RS EY n : ℕ) (t : ℤ) (key lo : ℕ)
    (run : List ℕ) (u : ℕ) (σ : State) : Prop :=
  ∃ (μc : ℕ → ℤ) (j : ℤ), σ = ⟨frame [(q : ℤ), c, buf, RD, CO, CJ, nSub, RB, RS, EY, n, t, key, lo,
      run.length, u, j], μc⟩ ∧
    (∀ k < u, ∀ f < 6, μc (buf + 6 * (c + k) + f) = (sr2h2qcfcRecZ t (run.getD k 0)).getD f 0) ∧
    ∀ x, (x < buf + 6 * c ∨ buf + 6 * (c + u) ≤ x) → μc x = μ x

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
theorem sr2h2qcfcCol_round {μ : ℕ → ℤ} {q c buf RD CO CJ nSub RB RS EY n : ℕ} {t : ℤ} {key lo : ℕ}
    {run : List ℕ} {u : ℕ} {σ : State}
    (hrun : ∀ k < run.length, μ (CJ + lo + k) = (run.getD k 0 : ℕ))
    (hdisJ : CJ + lo + run.length ≤ buf + 6 * c ∨ buf + 6 * (c + run.length) ≤ CJ + lo)
    (hCJs : CJ + lo + run.length ≤ lim.space)
    (hsp : buf + 6 * (c + run.length) ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hjw : ∀ k < run.length, (run.getD k 0 : ℤ) ≤ lim.word) (htw : |t| ≤ lim.word)
    (hu : u < run.length)
    (h : sr2h2qcfcColInv μ q c buf RD CO CJ nSub RB RS EY n t key lo run u σ) :
    Ends lim P d (.set 16 (M (v 5 +' v 13 +' v 15)) ;;
    .store (v 2 +' k 6 *' (v 1 +' v 15)) (v 11) ;;
    .store (v 2 +' k 6 *' (v 1 +' v 15) +' k 1) (v 16) ;;
    .store (v 2 +' k 6 *' (v 1 +' v 15) +' k 2) (k 0) ;;
    .store (v 2 +' k 6 *' (v 1 +' v 15) +' k 3) (k 0) ;;
    .store (v 2 +' k 6 *' (v 1 +' v 15) +' k 4) (k 0) ;;
    .store (v 2 +' k 6 *' (v 1 +' v 15) +' k 5) (k 0)) σ sr2h2qcfcColRoundT fun σ' =>
      σ'.loc 15 = ↑u ∧ sr2h2qcfcColInv μ q c buf RD CO CJ nSub RB RS EY n t key lo run (u + 1)
        { loc := Function.update σ'.loc 15 (↑u + 1), mem := σ'.mem } := by
  obtain ⟨μc, j0, rfl, h1, h2⟩ := h
  have hld : μc (CJ + lo + u) = (run.getD u 0 : ℕ) := by
    rw [h2 _ (by omega)]; exact hrun u hu
  have hjw' := hjw u hu
  have hld' : μc (((CJ : ℤ) + lo + u).toNat) = (run.getD u 0 : ℕ) := by
    have : ((CJ : ℤ) + lo + u).toNat = CJ + lo + u := by omega
    rw [this]; exact hld
  light_set ((run.getD u 0 : ℕ) : ℤ) using hld', sr2h2qcfcColRoundT
  light_store (buf + 6 * (c + u)) t using sr2h2qcfcColRoundT
  light_store (buf + 6 * (c + u) + 1) ((run.getD u 0 : ℕ) : ℤ) using sr2h2qcfcColRoundT
  light_store (buf + 6 * (c + u) + 2) (0 : ℤ) using sr2h2qcfcColRoundT
  light_store (buf + 6 * (c + u) + 3) (0 : ℤ) using sr2h2qcfcColRoundT
  light_store (buf + 6 * (c + u) + 4) (0 : ℤ) using sr2h2qcfcColRoundT
  light_store (buf + 6 * (c + u) + 5) (0 : ℤ) using sr2h2qcfcColRoundT
  rw [sr2h2qcfrrWr_chain]
  refine ⟨by simp [setLocal, frame], sr2h2qcfrrWr μc (buf + 6 * (c + u)) (sr2h2qcfcRecZ t (run.getD u 0)),
    (run.getD u 0 : ℕ), ?_, ?_, ?_⟩
  · show _ = _
    simp only [update_frame_setLocal]
    simp [setLocal, sr2h2qcfcRecZ]
  · intro k hk f hf
    by_cases hku : k = u
    · subst hku
      simp only [sr2h2qcfrrWr, show buf + 6 * (c + k) ≤ buf + 6 * (c + k) + f ∧
        buf + 6 * (c + k) + f < buf + 6 * (c + k) + 6 by omega, and_self, ite_true,
        Nat.add_sub_cancel_left]
    · simp only [sr2h2qcfrrWr, show ¬ (buf + 6 * (c + u) ≤ buf + 6 * (c + k) + f ∧
        buf + 6 * (c + k) + f < buf + 6 * (c + u) + 6) by omega, ite_false]
      exact h1 k (by omega) f hf
  · intro x hx
    simp only [sr2h2qcfrrWr, show ¬ (buf + 6 * (c + u) ≤ x ∧ x < buf + 6 * (c + u) + 6) by omega,
      ite_false]
    exact h2 x (by omega)

set_option maxHeartbeats 8000000 in
/-- **The column step.** -/
theorem sr2h2qcfcColRow_meets {p : ℕ} (hp : P[p]? = some sr2h2qcfcColRow)
    {μ : ℕ → ℤ} {q c buf RD CO CJ nSub RB RS EY n : ℕ} {t : ℤ} {D1 D2 lo : ℕ} {run : List ℕ}
    (hτ : μ (RD + 6 * q) = t) (hD1 : μ (RD + 6 * q + 3) = D1) (hD2 : μ (RD + 6 * q + 4) = D2)
    (hlo : μ (CO + (D1 * nSub + D2)) = lo)
    (hhi : μ (CO + (D1 * nSub + D2) + 1) = ((lo + run.length : ℕ) : ℤ))
    (hrun : ∀ k < run.length, μ (CJ + lo + k) = (run.getD k 0 : ℕ))
    (hdisJ : CJ + lo + run.length ≤ buf + 6 * c ∨ buf + 6 * (c + run.length) ≤ CJ + lo)
    (hCJs : CJ + lo + run.length ≤ lim.space)
    (hsp : buf + 6 * (c + run.length) ≤ lim.space) (hRDs : RD + 6 * q + 5 < lim.space)
    (hCOs : CO + (D1 * nSub + D2) + 1 < lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hjw : ∀ k < run.length, (run.getD k 0 : ℤ) ≤ lim.word) (htw : |t| ≤ lim.word)
    (hKw : (D1 * nSub + D2 : ℕ) ≤ lim.word)
    (hcw : ((c + run.length : ℕ) : ℤ) ≤ lim.word)
    (hD2w : (D2 : ℤ) ≤ lim.word) :
    Meets lim P p d [(q : ℤ), c, buf, RD, CO, CJ, nSub, RB, RS, EY, n] μ
      (sr2h2qcfcColT run.length) fun r μ' => r = ((c + run.length : ℕ) : ℤ) ∧
        (∀ k < (sr2h2qcfcCApp t run).length, ∀ f < 6,
          μ' (buf + 6 * (c + k) + f) = ((sr2h2qcfcCApp t run).getD k []).getD f 0) ∧
        ∀ x, (x < buf + 6 * c ∨ buf + 6 * (c + (sr2h2qcfcCApp t run).length) ≤ x) → μ' x = μ x := by
  refine Meets.of_body hp ?_
  unfold sr2h2qcfcColRow
  rw [show frame [(q : ℤ), c, buf, RD, CO, CJ, nSub, RB, RS, EY, n] =
    frame [(q : ℤ), c, buf, RD, CO, CJ, nSub, RB, RS, EY, n, 0, 0, 0, 0, 0, 0] from
    (frame_append_zeros _ 6).symm]
  have e1 : μ (((RD : ℤ) + 6 * q).toNat) = t := sr2h2qcfrr_ld (by push_cast; ring) hτ
  have e2 : μ (((RD : ℤ) + 6 * q + 3).toNat) = D1 := sr2h2qcfrr_ld (by push_cast; ring) hD1
  have e3 : μ (((RD : ℤ) + 6 * q + 4).toNat) = D2 := sr2h2qcfrr_ld (by push_cast; ring) hD2
  have e4 : μ (((CO : ℤ) + ((D1 : ℤ) * nSub + D2)).toNat) = lo :=
    sr2h2qcfrr_ld (by push_cast; ring) hlo
  have e5 : μ (((CO : ℤ) + ((D1 : ℤ) * nSub + D2) + 1).toNat) = ((lo + run.length : ℕ) : ℤ) :=
    sr2h2qcfrr_ld (by push_cast; ring) hhi
  light_set t using e1, sr2h2qcfcColT
  light_set ((D1 * nSub + D2 : ℕ) : ℤ) using e2, e3, sr2h2qcfcColT
  light_set (lo : ℤ) using e4, sr2h2qcfcColT
  light_set (run.length : ℤ) using e5, sr2h2qcfcColT
  have hlen : (run.length : ℤ) ≤ lim.word := by
    have : (run.length : ℤ) ≤ ((lo + run.length : ℕ) : ℤ) := by push_cast; omega
    omega
  refine Ends.pieceThen (Ends.forVar (lim := lim) (P := P) (d := d) (i := 15) (hi := v 14)
    (T := run.length * (sr2h2qcfcColRoundT + 10) + 10)
    (Q := fun σ => sr2h2qcfcColInv μ q c buf RD CO CJ nSub RB RS EY n t (D1 * nSub + D2) lo run
      run.length σ)
    (sr2h2qcfcColInv μ q c buf RD CO CJ nSub RB RS EY n t (D1 * nSub + D2) lo run) run.length
    (fun _ => sr2h2qcfcColRoundT) ?s ?r ?dn ?b hlen ?tt) ?_ ?_
  case s =>
    refine ⟨μ, 0, ?_, fun k hk => absurd hk (by omega), fun x hx => rfl⟩
    simp only [update_frame_setLocal]
    simp [setLocal]
  case r =>
    intro j σ hj hl hI
    exact sr2h2qcfcCol_round hrun hdisJ hCJs hsp hsw hjw htw hj hI
  case dn =>
    intro σ hσ hI
    exact hI
  case b =>
    rintro j σ hj hl ⟨μc, j0, rfl, -⟩
    exact ⟨trivial, by simp [Expr.val, frame]⟩
  case tt =>
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]
    nlinarith
  · rintro σ' ⟨μc, j0, rfl, hm1, hm2⟩
    light_set ((c + run.length : ℕ) : ℤ) using sr2h2qcfcColT
    refine ⟨by simp [setLocal, frame], ?_, ?_⟩
    · intro k hk f hf
      rw [sr2h2qcfc_capp_len] at hk
      rw [sr2h2qcfc_capp_getD _ _ hk]
      exact hm1 k hk f hf
    · intro x hx
      rw [sr2h2qcfc_capp_len] at hx
      exact hm2 x hx
  · simp only [sr2h2qcfcColT]
    simp only [Expr.cost]
    omega

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# Hub planner core, stage F RAM, part C: the column pass (`ModSr2Hub2PlanQCoreFRamCColPass`)

Prefix `sr2h2qcfc`. `sr2h2qcfcColPass_meets`: the generic loop `sr2h2qcfcLoop` over the rows of `RD` with the
column step. For row `q`: tag `tq q`, `(D.1, D.2) = (d1 q, d2 q)`, cell run `run q = CJ[lo q ..]` of length
`(run q).length` (`CO[key] = lo`, `CO[key+1] = lo + len`). Everything read lies below `buf`.
Post: the records of all runs (tag, name) at `buf + 6 cnt0`, in row order.
-/

namespace APSPResearch.Modular.SharedRows

open Light

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The emitted record list of the column pass. -/
def sr2h2qcfcColApp (tq : ℕ → ℤ) (run : ℕ → List ℕ) (q : ℕ) : List (List ℤ) :=
  sr2h2qcfcCApp (tq q) (run q)

set_option maxHeartbeats 8000000 in
/-- **The column pass.** -/
theorem sr2h2qcfcColPass_meets {p pStep : ℕ} (hp : P[p]? = some (sr2h2qcfcLoop pStep))
    (hstepP : P[pStep]? = some sr2h2qcfcColRow)
    {μ : ℕ → ℤ} {nR cnt0 buf RD CO CJ nSub RB RS EY n : ℕ}
    (tq : ℕ → ℤ) (d1 d2 lo : ℕ → ℕ) (run : ℕ → List ℕ) (cap nCO nCJ : ℕ)
    (hτ : ∀ q < nR, μ (RD + 6 * q) = tq q) (hD1 : ∀ q < nR, μ (RD + 6 * q + 3) = d1 q)
    (hD2 : ∀ q < nR, μ (RD + 6 * q + 4) = d2 q)
    (hlo : ∀ q < nR, μ (CO + (d1 q * nSub + d2 q)) = lo q)
    (hhi : ∀ q < nR, μ (CO + (d1 q * nSub + d2 q) + 1) = ((lo q + (run q).length : ℕ) : ℤ))
    (hrun : ∀ q < nR, ∀ k < (run q).length, μ (CJ + lo q + k) = ((run q).getD k 0 : ℕ))
    (hRDb : RD + 6 * nR ≤ buf) (hCOb : CO + nCO ≤ buf) (hCJb : CJ + nCJ ≤ buf)
    (hkey : ∀ q < nR, d1 q * nSub + d2 q + 1 < nCO) (hlob : ∀ q < nR, lo q + (run q).length ≤ nCJ)
    (hcap : cnt0 + ((List.range nR).flatMap (sr2h2qcfcColApp tq run)).length ≤ cap)
    (hsp : buf + 6 * cap ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hjw : ∀ q < nR, ∀ k < (run q).length, ((run q).getD k 0 : ℤ) ≤ lim.word)
    (htw : ∀ q < nR, |tq q| ≤ lim.word) (hKw : ∀ q < nR, (d1 q * nSub + d2 q : ℕ) ≤ lim.word)
    (hD2w : ∀ q < nR, (d2 q : ℤ) ≤ lim.word)
    (hd : d + 2 ≤ lim.depth) (hnR : (nR : ℤ) ≤ lim.word) :
    Meets lim P p d [(nR : ℤ), cnt0, buf, RD, CO, CJ, nSub, RB, RS, EY, n] μ
      (sr2h2qcfcLoopT nR fun q => sr2h2qcfcColT (run q).length)
      fun r μ' => r = ((cnt0 + ((List.range nR).flatMap (sr2h2qcfcColApp tq run)).length : ℕ) : ℤ) ∧
        (∀ k < ((List.range nR).flatMap (sr2h2qcfcColApp tq run)).length, ∀ f < 6,
          μ' (buf + 6 * (cnt0 + k) + f) =
            (((List.range nR).flatMap (sr2h2qcfcColApp tq run)).getD k []).getD f 0) ∧
        ∀ x, (x < buf + 6 * cnt0 ∨
            buf + 6 * (cnt0 + ((List.range nR).flatMap (sr2h2qcfcColApp tq run)).length) ≤ x) →
          μ' x = μ x := by
  refine sr2h2qcfcLoop_meets hp (sr2h2qcfcColApp tq run) _ cap hcap ?_ hd hnR
  intro q hq μ' c hout hc
  have hin : ∀ x, x < buf → μ' x = μ x := fun x hx => hout x (Or.inl hx)
  have hl1 := hlob q hq
  have hk1 := hkey q hq
  have hlen : (sr2h2qcfcColApp tq run q).length = (run q).length := sr2h2qcfc_capp_len _ _
  rw [hlen] at hc ⊢
  have := sr2h2qcfcColRow_meets (d := d + 1) hstepP (μ := μ') (q := q) (c := c) (buf := buf) (RD := RD)
    (CO := CO) (CJ := CJ) (nSub := nSub) (RB := RB) (RS := RS) (EY := EY) (n := n) (t := tq q)
    (D1 := d1 q) (D2 := d2 q) (lo := lo q) (run := run q)
    (by rw [hin _ (by omega)]; exact hτ q hq) (by rw [hin _ (by omega)]; exact hD1 q hq)
    (by rw [hin _ (by omega)]; exact hD2 q hq)
    (by rw [hin _ (by omega)]; exact hlo q hq) (by rw [hin _ (by omega)]; exact hhi q hq)
    (fun k hk => by rw [hin _ (by omega)]; exact hrun q hq k hk)
    (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega) hsw (hjw q hq) (htw q hq)
    (hKw q hq) (by
      have : c + (run q).length ≤ lim.space := by omega
      have : ((c + (run q).length : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast this
      omega) (hD2w q hq)
  unfold sr2h2qcfcColApp
  rw [sr2h2qcfc_capp_len] at this
  exact this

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


/-!
# Hub planner core, stage F RAM, part C: the slab step (`ModSr2Hub2PlanQCoreFRamCSlab`)

Prefix `sr2h2qcfc`. `sr2h2qcfcSlRow` is the step procedure (same arguments as the column step): for row `q`
of `RD` it appends the records `(τ, i, 0, 0, 0, 0)` for the reads `i = RS[6 p + 1]`, `p` in the block run
`RB[blk] .. RB[blk + 1]` of the row's block `blk = R.1` (word 1 of the row), and returns the new count.
No mask test (the slab is the set of all reads of the blocks of the rows).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The slab step: a row whose predecessor in `RD` has the same tag and block emits nothing (the
reads of that block were emitted for the predecessor's run). -/
def sr2h2qcfcSlRow : Stmt :=
  .set 11 (M (v 3 +' k 6 *' v 0)) ;;
  .set 12 (M (v 3 +' k 6 *' v 0 +' k 1)) ;;
  .set 13 (M (v 7 +' v 12)) ;;
  .set 14 (M (v 7 +' v 12 +' k 1) -' v 13) ;;
  .ite (.lt (k 0) (v 0))
    (.ite (.eq (M (v 3 +' k 6 *' v 0 -' k 6)) (v 11))
      (.ite (.eq (M (v 3 +' k 6 *' v 0 -' k 5)) (v 12)) (.set 14 (k 0)) .skip) .skip) .skip ;;
  Stmt.for 15 (v 14) (
    .set 16 (M (v 8 +' k 6 *' (v 13 +' v 15) +' k 1)) ;;
    .store (v 2 +' k 6 *' (v 1 +' v 15)) (v 11) ;;
    .store (v 2 +' k 6 *' (v 1 +' v 15) +' k 1) (v 16) ;;
    .store (v 2 +' k 6 *' (v 1 +' v 15) +' k 2) (k 0) ;;
    .store (v 2 +' k 6 *' (v 1 +' v 15) +' k 3) (k 0) ;;
    .store (v 2 +' k 6 *' (v 1 +' v 15) +' k 4) (k 0) ;;
    .store (v 2 +' k 6 *' (v 1 +' v 15) +' k 5) (k 0)) ;;
  .set 0 (v 1 +' v 14)

/-- The tail of the step: the copy loop and the result. -/
def sr2h2qcfcSlTail : Stmt :=
  Stmt.for 15 (v 14) (
    .set 16 (M (v 8 +' k 6 *' (v 13 +' v 15) +' k 1)) ;;
    .store (v 2 +' k 6 *' (v 1 +' v 15)) (v 11) ;;
    .store (v 2 +' k 6 *' (v 1 +' v 15) +' k 1) (v 16) ;;
    .store (v 2 +' k 6 *' (v 1 +' v 15) +' k 2) (k 0) ;;
    .store (v 2 +' k 6 *' (v 1 +' v 15) +' k 3) (k 0) ;;
    .store (v 2 +' k 6 *' (v 1 +' v 15) +' k 4) (k 0) ;;
    .store (v 2 +' k 6 *' (v 1 +' v 15) +' k 5) (k 0)) ;;
  .set 0 (v 1 +' v 14)

/-- The row is a repeat of its predecessor. -/
def sr2h2qcfcSlSkip (μ : ℕ → ℤ) (RD q : ℕ) (t : ℤ) (blk : ℕ) : Prop :=
  0 < q ∧ μ (RD + 6 * (q - 1)) = t ∧ μ (RD + 6 * (q - 1) + 1) = blk

/-- The run actually emitted. -/
def sr2h2qcfcSlRun (sk : Bool) (run : List ℕ) : List ℕ := if sk then [] else run

/-- Time of the round. -/
def sr2h2qcfcSlRoundT : ℕ := 400

/-- Time of the step for a run of length `g`. -/
def sr2h2qcfcSlT (g : ℕ) : ℕ := g * (sr2h2qcfcSlRoundT + 10) + 400

/-- The invariant of the inner loop. -/
def sr2h2qcfcSlInv (μ : ℕ → ℤ) (q c buf RD CO CJ nSub RB RS EY n : ℕ) (t : ℤ) (blk lo : ℕ)
    (run : List ℕ) (u : ℕ) (σ : State) : Prop :=
  ∃ (μc : ℕ → ℤ) (j : ℤ), σ = ⟨frame [(q : ℤ), c, buf, RD, CO, CJ, nSub, RB, RS, EY, n, t, blk, lo,
      run.length, u, j], μc⟩ ∧
    (∀ k < u, ∀ f < 6, μc (buf + 6 * (c + k) + f) = (sr2h2qcfcRecZ t (run.getD k 0)).getD f 0) ∧
    ∀ x, (x < buf + 6 * c ∨ buf + 6 * (c + u) ≤ x) → μc x = μ x

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
theorem sr2h2qcfcSl_round {μ : ℕ → ℤ} {q c buf RD CO CJ nSub RB RS EY n : ℕ} {t : ℤ} {blk lo : ℕ}
    {run : List ℕ} {u : ℕ} {σ : State}
    (hrun : ∀ k < run.length, μ (RS + 6 * (lo + k) + 1) = (run.getD k 0 : ℕ))
    (hdisJ : ∀ k < run.length, RS + 6 * (lo + k) + 1 < buf + 6 * c ∨
      buf + 6 * (c + run.length) ≤ RS + 6 * (lo + k) + 1)
    (hCJs : ∀ k < run.length, RS + 6 * (lo + k) + 1 < lim.space)
    (hsp : buf + 6 * (c + run.length) ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hjw : ∀ k < run.length, (run.getD k 0 : ℤ) ≤ lim.word) (htw : |t| ≤ lim.word)
    (hu : u < run.length)
    (h : sr2h2qcfcSlInv μ q c buf RD CO CJ nSub RB RS EY n t blk lo run u σ) :
    Ends lim P d (.set 16 (M (v 8 +' k 6 *' (v 13 +' v 15) +' k 1)) ;;
    .store (v 2 +' k 6 *' (v 1 +' v 15)) (v 11) ;;
    .store (v 2 +' k 6 *' (v 1 +' v 15) +' k 1) (v 16) ;;
    .store (v 2 +' k 6 *' (v 1 +' v 15) +' k 2) (k 0) ;;
    .store (v 2 +' k 6 *' (v 1 +' v 15) +' k 3) (k 0) ;;
    .store (v 2 +' k 6 *' (v 1 +' v 15) +' k 4) (k 0) ;;
    .store (v 2 +' k 6 *' (v 1 +' v 15) +' k 5) (k 0)) σ sr2h2qcfcSlRoundT fun σ' =>
      σ'.loc 15 = ↑u ∧ sr2h2qcfcSlInv μ q c buf RD CO CJ nSub RB RS EY n t blk lo run (u + 1)
        { loc := Function.update σ'.loc 15 (↑u + 1), mem := σ'.mem } := by
  obtain ⟨μc, j0, rfl, h1, h2⟩ := h
  have hld : μc (RS + 6 * (lo + u) + 1) = (run.getD u 0 : ℕ) := by
    have := hdisJ u hu
    have := hCJs u hu
    rw [h2 _ (by omega)]; exact hrun u hu
  have hjw' := hjw u hu
  have hRSs := hCJs u hu
  have hld' : μc (((RS : ℤ) + 6 * (lo + u) + 1).toNat) = (run.getD u 0 : ℕ) := by
    have : ((RS : ℤ) + 6 * (lo + u) + 1).toNat = RS + 6 * (lo + u) + 1 := by omega
    rw [this]; exact hld
  light_set ((run.getD u 0 : ℕ) : ℤ) using hld', sr2h2qcfcSlRoundT
  light_store (buf + 6 * (c + u)) t using sr2h2qcfcSlRoundT
  light_store (buf + 6 * (c + u) + 1) ((run.getD u 0 : ℕ) : ℤ) using sr2h2qcfcSlRoundT
  light_store (buf + 6 * (c + u) + 2) (0 : ℤ) using sr2h2qcfcSlRoundT
  light_store (buf + 6 * (c + u) + 3) (0 : ℤ) using sr2h2qcfcSlRoundT
  light_store (buf + 6 * (c + u) + 4) (0 : ℤ) using sr2h2qcfcSlRoundT
  light_store (buf + 6 * (c + u) + 5) (0 : ℤ) using sr2h2qcfcSlRoundT
  rw [sr2h2qcfrrWr_chain]
  refine ⟨by simp [setLocal, frame], sr2h2qcfrrWr μc (buf + 6 * (c + u)) (sr2h2qcfcRecZ t (run.getD u 0)),
    (run.getD u 0 : ℕ), ?_, ?_, ?_⟩
  · show _ = _
    simp only [update_frame_setLocal]
    simp [setLocal, sr2h2qcfcRecZ]
  · intro k hk f hf
    by_cases hku : k = u
    · subst hku
      simp only [sr2h2qcfrrWr, show buf + 6 * (c + k) ≤ buf + 6 * (c + k) + f ∧
        buf + 6 * (c + k) + f < buf + 6 * (c + k) + 6 by omega, and_self, ite_true,
        Nat.add_sub_cancel_left]
    · simp only [sr2h2qcfrrWr, show ¬ (buf + 6 * (c + u) ≤ buf + 6 * (c + k) + f ∧
        buf + 6 * (c + k) + f < buf + 6 * (c + u) + 6) by omega, ite_false]
      exact h1 k (by omega) f hf
  · intro x hx
    simp only [sr2h2qcfrrWr, show ¬ (buf + 6 * (c + u) ≤ x ∧ x < buf + 6 * (c + u) + 6) by omega,
      ite_false]
    exact h2 x (by omega)

set_option maxHeartbeats 8000000 in
/-- The tail of the step. -/
theorem sr2h2qcfcSlTail_ends {σ : State} {T : ℕ} {μ : ℕ → ℤ} {q c buf RD CO CJ nSub RB RS EY n : ℕ} {t : ℤ}
    {blk lo : ℕ} {run : List ℕ}
    (hrun : ∀ k < run.length, μ (RS + 6 * (lo + k) + 1) = (run.getD k 0 : ℕ))
    (hdisJ : ∀ k < run.length, RS + 6 * (lo + k) + 1 < buf + 6 * c ∨
      buf + 6 * (c + run.length) ≤ RS + 6 * (lo + k) + 1)
    (hCJs : ∀ k < run.length, RS + 6 * (lo + k) + 1 < lim.space)
    (hsp : buf + 6 * (c + run.length) ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hjw : ∀ k < run.length, (run.getD k 0 : ℤ) ≤ lim.word) (htw : |t| ≤ lim.word)
    (hcw : ((c + run.length : ℕ) : ℤ) ≤ lim.word)
    (hσ : σ = ⟨frame [(q : ℤ), c, buf, RD, CO, CJ, nSub, RB, RS, EY, n, t, blk, lo, run.length, 0, 0],
      μ⟩) (hT : run.length * (sr2h2qcfcSlRoundT + 10) + 100 ≤ T) :
    Ends lim P d sr2h2qcfcSlTail σ T fun σ' =>
      σ'.loc 0 = ((c + run.length : ℕ) : ℤ) ∧
        (∀ k < (sr2h2qcfcCApp t run).length, ∀ f < 6,
          σ'.mem (buf + 6 * (c + k) + f) = ((sr2h2qcfcCApp t run).getD k []).getD f 0) ∧
        ∀ x, (x < buf + 6 * c ∨ buf + 6 * (c + (sr2h2qcfcCApp t run).length) ≤ x) →
          σ'.mem x = μ x := by
  have hlen : (run.length : ℤ) ≤ lim.word := by
    have : (run.length : ℤ) ≤ ((c + run.length : ℕ) : ℤ) := by push_cast; omega
    omega
  subst hσ
  refine Ends.mono ?_ hT (fun _ h => h)
  unfold sr2h2qcfcSlTail
  refine Ends.pieceThen (Ends.forVar (lim := lim) (P := P) (d := d) (i := 15) (hi := v 14)
    (T := run.length * (sr2h2qcfcSlRoundT + 10) + 10)
    (Q := fun σ => sr2h2qcfcSlInv μ q c buf RD CO CJ nSub RB RS EY n t blk lo run
      run.length σ)
    (sr2h2qcfcSlInv μ q c buf RD CO CJ nSub RB RS EY n t blk lo run) run.length
    (fun _ => sr2h2qcfcSlRoundT) ?s ?r ?dn ?b hlen ?tt) ?_ ?_
  case s =>
    refine ⟨μ, 0, ?_, fun k hk => absurd hk (by omega), fun x hx => rfl⟩
    simp only [update_frame_setLocal]
    simp [setLocal]
  case r =>
    intro j σ hj hl hI
    exact sr2h2qcfcSl_round hrun hdisJ hCJs hsp hsw hjw htw hj hI
  case dn =>
    intro σ hσ hI
    exact hI
  case b =>
    rintro j σ hj hl ⟨μc, j0, rfl, -⟩
    exact ⟨trivial, by simp [Expr.val, frame]⟩
  case tt =>
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]
    nlinarith
  · rintro σ' ⟨μc, j0, rfl, hm1, hm2⟩
    light_set ((c + run.length : ℕ) : ℤ) using sr2h2qcfcSlT
    refine ⟨by simp [setLocal, frame], ?_, ?_⟩
    · intro k hk f hf
      rw [sr2h2qcfc_capp_len] at hk
      rw [sr2h2qcfc_capp_getD _ _ hk]
      exact hm1 k hk f hf
    · intro x hx
      rw [sr2h2qcfc_capp_len] at hx
      exact hm2 x hx
  · omega

set_option maxHeartbeats 8000000 in
/-- **The slab step.** -/
theorem sr2h2qcfcSlRow_meets {p : ℕ} (hp : P[p]? = some sr2h2qcfcSlRow)
    {μ : ℕ → ℤ} {q c buf RD CO CJ nSub RB RS EY n : ℕ} {t : ℤ} {blk lo : ℕ} {run : List ℕ}
    {sk : Bool} (hsk : sk = true ↔ sr2h2qcfcSlSkip μ RD q t blk)
    (hτ : μ (RD + 6 * q) = t) (hblk : μ (RD + 6 * q + 1) = blk)
    (hlo : μ (RB + blk) = lo)
    (hhi : μ (RB + blk + 1) = ((lo + run.length : ℕ) : ℤ))
    (hrun : ∀ k < run.length, μ (RS + 6 * (lo + k) + 1) = (run.getD k 0 : ℕ))
    (hdisJ : ∀ k < (sr2h2qcfcSlRun sk run).length, RS + 6 * (lo + k) + 1 < buf + 6 * c ∨
      buf + 6 * (c + (sr2h2qcfcSlRun sk run).length) ≤ RS + 6 * (lo + k) + 1)
    (hCJs : ∀ k < run.length, RS + 6 * (lo + k) + 1 < lim.space)
    (hsp : buf + 6 * (c + (sr2h2qcfcSlRun sk run).length) ≤ lim.space) (hRDs : RD + 6 * q + 5 < lim.space)
    (hCOs : RB + blk + 1 < lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hjw : ∀ k < run.length, (run.getD k 0 : ℤ) ≤ lim.word) (htw : |t| ≤ lim.word)
    (hbw : (blk : ℤ) ≤ lim.word) (hlw : (run.length : ℤ) ≤ lim.word)
    (hcw : ((c + (sr2h2qcfcSlRun sk run).length : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(q : ℤ), c, buf, RD, CO, CJ, nSub, RB, RS, EY, n] μ
      (sr2h2qcfcSlT (sr2h2qcfcSlRun sk run).length) fun r μ' =>
        r = ((c + (sr2h2qcfcSlRun sk run).length : ℕ) : ℤ) ∧
        (∀ k < (sr2h2qcfcCApp t (sr2h2qcfcSlRun sk run)).length, ∀ f < 6,
          μ' (buf + 6 * (c + k) + f) =
            ((sr2h2qcfcCApp t (sr2h2qcfcSlRun sk run)).getD k []).getD f 0) ∧
        ∀ x, (x < buf + 6 * c ∨
            buf + 6 * (c + (sr2h2qcfcCApp t (sr2h2qcfcSlRun sk run)).length) ≤ x) → μ' x = μ x := by
  refine Meets.of_body hp ?_
  unfold sr2h2qcfcSlRow
  rw [show frame [(q : ℤ), c, buf, RD, CO, CJ, nSub, RB, RS, EY, n] =
    frame [(q : ℤ), c, buf, RD, CO, CJ, nSub, RB, RS, EY, n, 0, 0, 0, 0, 0, 0] from
    (frame_append_zeros _ 6).symm]
  have e1 : μ (((RD : ℤ) + 6 * q).toNat) = t := sr2h2qcfrr_ld (by push_cast; ring) hτ
  have e2 : μ (((RD : ℤ) + 6 * q + 1).toNat) = blk := sr2h2qcfrr_ld (by push_cast; ring) hblk
  have e4 : μ (((RB : ℤ) + blk).toNat) = lo := sr2h2qcfrr_ld (by push_cast; ring) hlo
  have e5 : μ (((RB : ℤ) + blk + 1).toNat) = ((lo + run.length : ℕ) : ℤ) :=
    sr2h2qcfrr_ld (by push_cast; ring) hhi
  light_set t using e1, sr2h2qcfcSlT
  light_set (blk : ℤ) using e2, sr2h2qcfcSlT
  light_set (lo : ℤ) using e4, sr2h2qcfcSlT
  light_set (run.length : ℤ) using e5, sr2h2qcfcSlT
  have fin : ∀ (σ : State) (T : ℕ), σ = ⟨frame [(q : ℤ), c, buf, RD, CO, CJ, nSub, RB, RS, EY, n, t,
      blk, lo, (sr2h2qcfcSlRun sk run).length, 0, 0], μ⟩ →
      (sr2h2qcfcSlRun sk run).length * (sr2h2qcfcSlRoundT + 10) + 100 ≤ T →
      Ends lim P d sr2h2qcfcSlTail σ T fun σ' =>
        σ'.loc 0 = ((c + (sr2h2qcfcSlRun sk run).length : ℕ) : ℤ) ∧
        (∀ k < (sr2h2qcfcCApp t (sr2h2qcfcSlRun sk run)).length, ∀ f < 6,
          σ'.mem (buf + 6 * (c + k) + f) =
            ((sr2h2qcfcCApp t (sr2h2qcfcSlRun sk run)).getD k []).getD f 0) ∧
        ∀ x, (x < buf + 6 * c ∨
            buf + 6 * (c + (sr2h2qcfcCApp t (sr2h2qcfcSlRun sk run)).length) ≤ x) →
          σ'.mem x = μ x := by
    intro σ T hσ hT
    cases hs : sk
    · simp only [sr2h2qcfcSlRun, hs, Bool.false_eq_true, ite_false] at hσ hT hdisJ hsp hcw ⊢
      exact sr2h2qcfcSlTail_ends hrun hdisJ hCJs hsp hsw hjw htw hcw hσ hT
    · simp only [sr2h2qcfcSlRun, hs, ite_true] at hσ hT hsp hcw ⊢
      refine sr2h2qcfcSlTail_ends (run := []) (q := q) (RD := RD) (CO := CO) (CJ := CJ)
        (nSub := nSub) (RB := RB) (RS := RS) (EY := EY) (n := n) (blk := blk) (lo := lo) (by simp)
        (by simp) (by simp) (by simpa using hsp) hsw (by simp) htw (by simpa using hcw) hσ hT
  by_cases h0 : 0 < q
  · have pA : μ (((RD : ℤ) + 6 * q - 6).toNat) = μ (RD + 6 * (q - 1)) := by
      congr 1; omega
    have pB : μ (((RD : ℤ) + 6 * q - 5).toNat) = μ (RD + 6 * (q - 1) + 1) := by
      congr 1; omega
    by_cases hA : μ (RD + 6 * (q - 1)) = t
    · by_cases hB : μ (RD + 6 * (q - 1) + 1) = blk
      · have hsk1 : sk = true := hsk.2 ⟨h0, hA, hB⟩
        light_if f1 f2 : 0 < q using sr2h2qcfcSlT
        swap; · exact absurd h0 f2
        light_if g1 g2 : μ (RD + 6 * (q - 1)) = t using pA, sr2h2qcfcSlT
        swap; · exact absurd hA g2
        light_if k1 k2 : μ (RD + 6 * (q - 1) + 1) = blk using pB, sr2h2qcfcSlT
        swap; · exact absurd hB k2
        light_set (0 : ℤ) using sr2h2qcfcSlT
        refine fin _ _ ?_ ?_
        · simp [sr2h2qcfcSlRun, hsk1, setLocal]
        · simp [sr2h2qcfcSlRun, hsk1, sr2h2qcfcSlT, Expr.cost]
      · have hsk0 : sk = false := by
          cases hs : sk
          · rfl
          · exact absurd (hsk.1 hs).2.2 hB
        light_if f1 f2 : 0 < q using sr2h2qcfcSlT
        swap; · exact absurd h0 f2
        light_if g1 g2 : μ (RD + 6 * (q - 1)) = t using pA, sr2h2qcfcSlT
        swap; · exact absurd hA g2
        light_if k1 k2 : μ (RD + 6 * (q - 1) + 1) = blk using pB, sr2h2qcfcSlT
        · exact absurd k1 hB
        refine fin _ _ ?_ ?_
        · simp [sr2h2qcfcSlRun, hsk0, setLocal]
        · simp [sr2h2qcfcSlRun, hsk0, sr2h2qcfcSlT, Expr.cost]
    · have hsk0 : sk = false := by
        cases hs : sk
        · rfl
        · exact absurd (hsk.1 hs).2.1 hA
      light_if f1 f2 : 0 < q using sr2h2qcfcSlT
      swap; · exact absurd h0 f2
      light_if g1 g2 : μ (RD + 6 * (q - 1)) = t using pA, sr2h2qcfcSlT
      · exact absurd g1 hA
      refine fin _ _ ?_ ?_
      · simp [sr2h2qcfcSlRun, hsk0, setLocal]
      · simp [sr2h2qcfcSlRun, hsk0, sr2h2qcfcSlT, Expr.cost]
  · have hsk0 : sk = false := by
      cases hs : sk
      · rfl
      · exact absurd (hsk.1 hs).1 h0
    light_if f1 f2 : 0 < q using sr2h2qcfcSlT
    · exact absurd f1 h0
    refine fin _ _ ?_ ?_
    · simp [sr2h2qcfcSlRun, hsk0, setLocal]
    · simp [sr2h2qcfcSlRun, hsk0, sr2h2qcfcSlT, Expr.cost]

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# Hub planner core, stage F RAM, part C: the slab pass (`ModSr2Hub2PlanQCoreFRamCSlPass`)

Prefix `sr2h2qcfc`. `sr2h2qcfcSlPass_meets`: the generic loop over the rows of `RD` with the slab step. Row `q`
has tag `tq q`, block `blk q` (word 1), and the reads `rd q = [RS[6 (lo q + k) + 1]]` of the block
(`RB[blk] = lo`, `RB[blk + 1] = lo + len`). Everything read lies below `buf`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

variable {lim : Limits} {P : Program} {d : ℕ}

/-- Row `q` repeats the tag and block of row `q - 1`. -/
def sr2h2qcfcSkB (tq : ℕ → ℤ) (blk : ℕ → ℕ) (q : ℕ) : Bool :=
  decide (0 < q ∧ tq (q - 1) = tq q ∧ blk (q - 1) = blk q)

/-- The reads emitted for row `q`. -/
def sr2h2qcfcSlRd (tq : ℕ → ℤ) (blk : ℕ → ℕ) (rd : ℕ → List ℕ) (q : ℕ) : List ℕ :=
  sr2h2qcfcSlRun (sr2h2qcfcSkB tq blk q) (rd q)

/-- The emitted record list of the slab pass. -/
def sr2h2qcfcSlApp (tq : ℕ → ℤ) (blk : ℕ → ℕ) (rd : ℕ → List ℕ) (q : ℕ) : List (List ℤ) :=
  sr2h2qcfcCApp (tq q) (sr2h2qcfcSlRd tq blk rd q)

set_option maxHeartbeats 8000000 in
/-- **The slab pass.** -/
theorem sr2h2qcfcSlPass_meets {p pStep : ℕ} (hp : P[p]? = some (sr2h2qcfcLoop pStep))
    (hstepP : P[pStep]? = some sr2h2qcfcSlRow)
    {μ : ℕ → ℤ} {nR cnt0 buf RD CO CJ nSub RB RS EY n : ℕ}
    (tq : ℕ → ℤ) (blk lo : ℕ → ℕ) (rd : ℕ → List ℕ) (cap nRd : ℕ)
    (hτ : ∀ q < nR, μ (RD + 6 * q) = tq q) (hblk : ∀ q < nR, μ (RD + 6 * q + 1) = blk q)
    (hlo : ∀ q < nR, μ (RB + blk q) = lo q)
    (hhi : ∀ q < nR, μ (RB + blk q + 1) = ((lo q + (rd q).length : ℕ) : ℤ))
    (hrun : ∀ q < nR, ∀ k < (rd q).length, μ (RS + 6 * (lo q + k) + 1) = ((rd q).getD k 0 : ℕ))
    (hRDb : RD + 6 * nR ≤ buf) (hRBb : RB + n + 1 ≤ buf) (hRSb : RS + 6 * nRd ≤ buf)
    (hbn : ∀ q < nR, blk q < n) (hlob : ∀ q < nR, lo q + (rd q).length ≤ nRd)
    (hcap : cnt0 + ((List.range nR).flatMap (sr2h2qcfcSlApp tq blk rd)).length ≤ cap)
    (hsp : buf + 6 * cap ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hjw : ∀ q < nR, ∀ k < (rd q).length, ((rd q).getD k 0 : ℤ) ≤ lim.word)
    (htw : ∀ q < nR, |tq q| ≤ lim.word) (hbw : ∀ q < nR, (blk q : ℤ) ≤ lim.word)
    (hd : d + 2 ≤ lim.depth) (hnR : (nR : ℤ) ≤ lim.word) :
    Meets lim P p d [(nR : ℤ), cnt0, buf, RD, CO, CJ, nSub, RB, RS, EY, n] μ
      (sr2h2qcfcLoopT nR fun q => sr2h2qcfcSlT (sr2h2qcfcSlRd tq blk rd q).length)
      fun r μ' => r = ((cnt0 + ((List.range nR).flatMap (sr2h2qcfcSlApp tq blk rd)).length : ℕ) : ℤ) ∧
        (∀ k < ((List.range nR).flatMap (sr2h2qcfcSlApp tq blk rd)).length, ∀ f < 6,
          μ' (buf + 6 * (cnt0 + k) + f) =
            (((List.range nR).flatMap (sr2h2qcfcSlApp tq blk rd)).getD k []).getD f 0) ∧
        ∀ x, (x < buf + 6 * cnt0 ∨
            buf + 6 * (cnt0 + ((List.range nR).flatMap (sr2h2qcfcSlApp tq blk rd)).length) ≤ x) →
          μ' x = μ x := by
  refine sr2h2qcfcLoop_meets hp (sr2h2qcfcSlApp tq blk rd) _ cap hcap ?_ hd hnR
  intro q hq μ' c hout hc
  have hin : ∀ x, x < buf → μ' x = μ x := fun x hx => hout x (Or.inl hx)
  have hl1 := hlob q hq
  have hk1 := hbn q hq
  have hlen : (sr2h2qcfcSlApp tq blk rd q).length = (sr2h2qcfcSlRd tq blk rd q).length :=
    sr2h2qcfc_capp_len _ _
  rw [hlen] at hc ⊢
  have hle : (sr2h2qcfcSlRd tq blk rd q).length ≤ (rd q).length := by
    unfold sr2h2qcfcSlRd sr2h2qcfcSlRun
    split_ifs <;> simp
  unfold sr2h2qcfcSlRd at hle hc
  have hsk : sr2h2qcfcSkB tq blk q = true ↔ sr2h2qcfcSlSkip μ' RD q (tq q) (blk q) := by
    unfold sr2h2qcfcSkB sr2h2qcfcSlSkip
    rw [decide_eq_true_iff]
    constructor
    · rintro ⟨h0, h1, h2⟩
      refine ⟨h0, ?_, ?_⟩
      · rw [hin _ (by omega), hτ (q - 1) (by omega), h1]
      · rw [hin _ (by omega), hblk (q - 1) (by omega), h2]
    · rintro ⟨h0, h1, h2⟩
      refine ⟨h0, ?_, ?_⟩
      · rw [hin _ (by omega), hτ (q - 1) (by omega)] at h1; exact h1
      · rw [hin _ (by omega), hblk (q - 1) (by omega)] at h2; exact_mod_cast h2
  have := sr2h2qcfcSlRow_meets (d := d + 1) hstepP (μ := μ') (q := q) (c := c) (buf := buf) (RD := RD)
    (CO := CO) (CJ := CJ) (nSub := nSub) (RB := RB) (RS := RS) (EY := EY) (n := n) (t := tq q)
    (blk := blk q) (lo := lo q) (run := rd q) (sk := sr2h2qcfcSkB tq blk q) hsk
    (by rw [hin _ (by omega)]; exact hτ q hq) (by rw [hin _ (by omega)]; exact hblk q hq)
    (by rw [hin _ (by omega)]; exact hlo q hq) (by rw [hin _ (by omega)]; exact hhi q hq)
    (fun k hk => by rw [hin _ (by omega)]; exact hrun q hq k hk)
    (fun k hk => Or.inl (by omega))
    (fun k hk => by omega) (by omega)
    (by omega) (by omega) hsw
    (hjw q hq) (htw q hq) (hbw q hq) (by
      have : lo q + (rd q).length ≤ lim.space := by omega
      have : (rd q).length ≤ lim.space := by omega
      have : ((rd q).length : ℤ) ≤ lim.space := by exact_mod_cast this
      omega) (by
      have : c + (sr2h2qcfcSlRun (sr2h2qcfcSkB tq blk q) (rd q)).length ≤ lim.space := by omega
      have : ((c + (sr2h2qcfcSlRun (sr2h2qcfcSkB tq blk q) (rd q)).length : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast this
      omega)
  unfold sr2h2qcfcSlApp
  rw [sr2h2qcfc_capp_len] at this
  exact this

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


/-!
# Hub planner core, stage F RAM, part C: the read index (`ModSr2Hub2PlanQCoreFRamCRb`)

Prefix `sr2h2qcfc`. `sr2h2qcfcRdRecs` (args `[nRd, RBLK, RI, A]`, local `4` counter) writes the record
`(RBLK[r], RI[r], 0, 0, 0, 0)` at `A + 6 r` for `r < nRd`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The read records. -/
def sr2h2qcfcRdRecs : Stmt :=
  Stmt.for 4 (v 0) (
    .set 5 (M (v 1 +' v 4)) ;; .set 6 (M (v 2 +' v 4)) ;;
    .store (v 3 +' k 6 *' v 4) (v 5) ;;
    .store (v 3 +' k 6 *' v 4 +' k 1) (v 6) ;;
    .store (v 3 +' k 6 *' v 4 +' k 2) (k 0) ;;
    .store (v 3 +' k 6 *' v 4 +' k 3) (k 0) ;;
    .store (v 3 +' k 6 *' v 4 +' k 4) (k 0) ;;
    .store (v 3 +' k 6 *' v 4 +' k 5) (k 0)) ;;
  .set 0 (k 0)

/-- Round time. -/
def sr2h2qcfcRdRoundT : ℕ := 300

/-- Total time. -/
def sr2h2qcfcRdRecsT (nRd : ℕ) : ℕ := nRd * (sr2h2qcfcRdRoundT + 10) + 100

/-- The list of read records. -/
def sr2h2qcfcRdList (nRd : ℕ) (bl ri : ℕ → ℕ) : List (List ℤ) :=
  (List.range nRd).map fun r => [(bl r : ℤ), (ri r : ℤ), 0, 0, 0, 0]

/-- The invariant. -/
def sr2h2qcfcRdInv (μ : ℕ → ℤ) (nRd RBLK RI A : ℕ) (bl ri : ℕ → ℕ) (u : ℕ) (σ : State) : Prop :=
  ∃ (μc : ℕ → ℤ) (a b : ℤ), σ = ⟨frame [(nRd : ℤ), RBLK, RI, A, u, a, b], μc⟩ ∧
    (∀ k < u, ∀ f < 6, μc (A + 6 * k + f) = ([(bl k : ℤ), (ri k : ℤ), 0, 0, 0, 0] : List ℤ).getD f 0) ∧
    ∀ x, (x < A ∨ A + 6 * u ≤ x) → μc x = μ x

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
theorem sr2h2qcfcRd_round {μ : ℕ → ℤ} {nRd RBLK RI A : ℕ} {bl ri : ℕ → ℕ} {u : ℕ} {σ : State}
    (hbl : ∀ k < nRd, μ (RBLK + k) = bl k) (hri : ∀ k < nRd, μ (RI + k) = ri k)
    (hd1 : RBLK + nRd ≤ A) (hd2 : RI + nRd ≤ A) (hsp : A + 6 * nRd ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hbw : ∀ k < nRd, (bl k : ℤ) ≤ lim.word)
    (hrw : ∀ k < nRd, (ri k : ℤ) ≤ lim.word) (hu : u < nRd)
    (h : sr2h2qcfcRdInv μ nRd RBLK RI A bl ri u σ) :
    Ends lim P d (.set 5 (M (v 1 +' v 4)) ;; .set 6 (M (v 2 +' v 4)) ;;
    .store (v 3 +' k 6 *' v 4) (v 5) ;;
    .store (v 3 +' k 6 *' v 4 +' k 1) (v 6) ;;
    .store (v 3 +' k 6 *' v 4 +' k 2) (k 0) ;;
    .store (v 3 +' k 6 *' v 4 +' k 3) (k 0) ;;
    .store (v 3 +' k 6 *' v 4 +' k 4) (k 0) ;;
    .store (v 3 +' k 6 *' v 4 +' k 5) (k 0)) σ sr2h2qcfcRdRoundT fun σ' =>
      σ'.loc 4 = ↑u ∧ sr2h2qcfcRdInv μ nRd RBLK RI A bl ri (u + 1)
        { loc := Function.update σ'.loc 4 (↑u + 1), mem := σ'.mem } := by
  obtain ⟨μc, a0, b0, rfl, h1, h2⟩ := h
  have g1 : μc (((RBLK : ℤ) + u).toNat) = bl u := by
    have : ((RBLK : ℤ) + u).toNat = RBLK + u := by omega
    rw [this, h2 _ (by omega)]; exact hbl u hu
  have g2 : μc (((RI : ℤ) + u).toNat) = ri u := by
    have : ((RI : ℤ) + u).toNat = RI + u := by omega
    rw [this, h2 _ (by omega)]; exact hri u hu
  have g1' : μc (RBLK + u) = bl u := by rw [h2 _ (by omega)]; exact hbl u hu
  have g2' : μc (RI + u) = ri u := by rw [h2 _ (by omega)]; exact hri u hu
  have b1 := hbw u hu
  have b2 := hrw u hu
  light_set (bl u : ℤ) using g1, g1', sr2h2qcfcRdRoundT
  light_set (ri u : ℤ) using g2, g2', sr2h2qcfcRdRoundT
  light_store (A + 6 * u) (bl u : ℤ) using sr2h2qcfcRdRoundT
  light_store (A + 6 * u + 1) (ri u : ℤ) using sr2h2qcfcRdRoundT
  light_store (A + 6 * u + 2) (0 : ℤ) using sr2h2qcfcRdRoundT
  light_store (A + 6 * u + 3) (0 : ℤ) using sr2h2qcfcRdRoundT
  light_store (A + 6 * u + 4) (0 : ℤ) using sr2h2qcfcRdRoundT
  light_store (A + 6 * u + 5) (0 : ℤ) using sr2h2qcfcRdRoundT
  rw [sr2h2qcfrrWr_chain]
  refine ⟨by simp [setLocal, frame], sr2h2qcfrrWr μc (A + 6 * u) [(bl u : ℤ), (ri u : ℤ), 0, 0, 0, 0],
    (bl u : ℤ), (ri u : ℤ), ?_, ?_, ?_⟩
  · show _ = _
    simp only [update_frame_setLocal]
    simp [setLocal]
  · intro k hk f hf
    by_cases hku : k = u
    · subst hku
      simp only [sr2h2qcfrrWr, show A + 6 * k ≤ A + 6 * k + f ∧ A + 6 * k + f < A + 6 * k + 6 by omega,
        and_self, ite_true, Nat.add_sub_cancel_left]
    · simp only [sr2h2qcfrrWr, show ¬ (A + 6 * u ≤ A + 6 * k + f ∧ A + 6 * k + f < A + 6 * u + 6) by omega,
        ite_false]
      exact h1 k (by omega) f hf
  · intro x hx
    simp only [sr2h2qcfrrWr, show ¬ (A + 6 * u ≤ x ∧ x < A + 6 * u + 6) by omega, ite_false]
    exact h2 x (by omega)

set_option maxHeartbeats 8000000 in
/-- **The read records.** -/
theorem sr2h2qcfcRdRecs_meets {p : ℕ} (hp : P[p]? = some sr2h2qcfcRdRecs)
    {μ : ℕ → ℤ} {nRd RBLK RI A : ℕ} {bl ri : ℕ → ℕ}
    (hbl : ∀ k < nRd, μ (RBLK + k) = bl k) (hri : ∀ k < nRd, μ (RI + k) = ri k)
    (hd1 : RBLK + nRd ≤ A) (hd2 : RI + nRd ≤ A) (hsp : A + 6 * nRd ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hbw : ∀ k < nRd, (bl k : ℤ) ≤ lim.word)
    (hrw : ∀ k < nRd, (ri k : ℤ) ≤ lim.word) :
    Meets lim P p d [(nRd : ℤ), RBLK, RI, A] μ (sr2h2qcfcRdRecsT nRd) fun r μ' => r = 0 ∧
      sr2h2qcfrrRows μ' A (sr2h2qcfcRdList nRd bl ri) ∧
      ∀ x, (x < A ∨ A + 6 * nRd ≤ x) → μ' x = μ x := by
  refine Meets.of_body hp ?_
  unfold sr2h2qcfcRdRecs sr2h2qcfcRdRecsT
  rw [show frame [(nRd : ℤ), RBLK, RI, A] = frame [(nRd : ℤ), RBLK, RI, A, 0, 0, 0] from
    (frame_append_zeros _ 3).symm]
  have hnw : (nRd : ℤ) ≤ lim.word := by
    have : (nRd : ℤ) ≤ lim.space := by exact_mod_cast (by omega : nRd ≤ lim.space)
    omega
  refine Ends.pieceThen (Ends.forVar (lim := lim) (P := P) (d := d) (i := 4) (hi := v 0)
    (T := nRd * (sr2h2qcfcRdRoundT + 10) + 10)
    (Q := fun σ => sr2h2qcfcRdInv μ nRd RBLK RI A bl ri nRd σ)
    (sr2h2qcfcRdInv μ nRd RBLK RI A bl ri) nRd (fun _ => sr2h2qcfcRdRoundT) ?s ?r ?dn ?b hnw ?tt) ?_ ?_
  case s =>
    refine ⟨μ, 0, 0, ?_, fun k hk => absurd hk (by omega), fun x hx => rfl⟩
    simp only [update_frame_setLocal]
    simp [setLocal]
  case r =>
    intro j σ hj hl hI
    exact sr2h2qcfcRd_round hbl hri hd1 hd2 hsp hsw hbw hrw hj hI
  case dn =>
    intro σ hσ hI
    exact hI
  case b =>
    rintro j σ hj hl ⟨μc, a0, b0, rfl, -⟩
    exact ⟨trivial, by simp [Expr.val, frame]⟩
  case tt =>
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]
    nlinarith
  · rintro σ' ⟨μc, a0, b0, rfl, hm1, hm2⟩
    light_set (0 : ℤ)
    refine ⟨by simp [setLocal, frame], fun k hk f hf => ?_, fun x hx => hm2 x hx⟩
    have hk' : k < nRd := by simpa [sr2h2qcfcRdList] using hk
    have : (sr2h2qcfcRdList nRd bl ri).getD k [] = [(bl k : ℤ), (ri k : ℤ), 0, 0, 0, 0] := by
      simp [sr2h2qcfcRdList, hk']
    rw [this]
    exact hm1 k hk' f hf
  · omega

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# Hub planner core, stage F RAM, part C: the read index top (`ModSr2Hub2PlanQCoreFRamCRbTop`)

Prefix `sr2h2qcfc`. `sr2h2qcfcRb` (args `[nRd, RBLK, RI, A, WS, RB, n]`): builds the read records, sorts them
(by block, then read index) in place at `A` (scratch `WS`) and writes the block offsets `RB[0..n]`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The body. -/
def sr2h2qcfcRb (pRd pSort pRoff : ℕ) : Stmt :=
  .call pRd [v 0, v 1, v 2, v 3] 7 ;;
  .call pSort [v 0, k 6, v 3, v 4] 7 ;;
  .call pRoff [v 6, v 0, v 3, v 5] 7 ;;
  .set 0 (k 0)

/-- Time. -/
def sr2h2qcfcRbT (n nRd : ℕ) : ℕ :=
  sr2h2qcfcRdRecsT nRd + 500 * ((nRd + 1) * (Nat.log 2 nRd + 1) * (6 + 1)) +
    sr2h2qcfrrRoffT n nRd + 200

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
theorem sr2h2qcfcRb_meets {p pRd pSort pRoff : ℕ}
    (hp : P[p]? = some (sr2h2qcfcRb pRd pSort pRoff))
    (hRd : P[pRd]? = some sr2h2qcfcRdRecs)
    (hSort : P[pSort]? = some APSPResearch.Frontier.h2q3sSortBody)
    (hRoff : P[pRoff]? = some sr2h2qcfrrRoffBody)
    (hStd : Std lim) (hd : d + 3 ≤ lim.depth)
    {μ : ℕ → ℤ} {nRd RBLK RI A WS RB n : ℕ} {bl ri : ℕ → ℕ}
    (hbl : ∀ k < nRd, μ (RBLK + k) = bl k) (hri : ∀ k < nRd, μ (RI + k) = ri k)
    (hbn : ∀ k < nRd, bl k < n)
    (hd1 : RBLK + nRd ≤ A) (hd2 : RI + nRd ≤ A) (l1 : A + 6 * nRd ≤ WS) (l2 : WS + 6 * nRd ≤ RB)
    (l3 : RB + n + 1 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hrw : ∀ k < nRd, (ri k : ℤ) ≤ lim.word) :
    Meets lim P p d [(nRd : ℤ), RBLK, RI, A, WS, RB, n] μ (sr2h2qcfcRbT n nRd)
      fun r μ' => r = 0 ∧
        sr2h2qcfrrRows μ' A (APSPResearch.Frontier.h2Q3NSorted (sr2h2qcfcRdList nRd bl ri)) ∧
        (∀ v ≤ n, μ' (RB + v) = (sr2h2qcfrrLt ((APSPResearch.Frontier.h2Q3NSorted
          (sr2h2qcfcRdList nRd bl ri)).map fun r => r.getD 0 0) v : ℕ)) ∧
        ∀ x, (x < A ∨ RB + n + 1 ≤ x) → μ' x = μ x := by
  refine Meets.of_body hp ?_
  unfold sr2h2qcfcRb
  rw [show frame [(nRd : ℤ), RBLK, RI, A, WS, RB, n] = frame [(nRd : ℤ), RBLK, RI, A, WS, RB, n, 0]
    from (frame_append_zeros _ 1).symm]
  set S := sr2h2qcfcRdList nRd bl ri with hS
  have hSlen : S.length = nRd := by simp [hS, sr2h2qcfcRdList]
  have hS6 : ∀ r ∈ S, r.length = 6 := by
    intro r hr
    simp only [hS, sr2h2qcfcRdList, List.mem_map] at hr
    obtain ⟨k, -, rfl⟩ := hr
    rfl
  set Ssort := APSPResearch.Frontier.h2Q3NSorted S with hSsort
  have hSlen' : Ssort.length = nRd := by rw [hSsort, APSPResearch.Frontier.h2q3ngk_sorted_length, hSlen]
  have hS6' : ∀ r ∈ Ssort, r.length = 6 := fun r hr => hS6 r ((sr2h2qcfrr_mem_sorted _ _).1 hr)
  have hmw : ((nRd * 6 : ℕ) : ℤ) ≤ lim.word := by
    have : nRd * 6 ≤ lim.space := by omega
    have : ((nRd * 6 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast this
    omega
  have hbw : ∀ k < nRd, (bl k : ℤ) ≤ lim.word := by
    intro k hk
    have := hbn k hk
    have : (bl k : ℤ) ≤ lim.space := by exact_mod_cast (by omega : bl k ≤ lim.space)
    omega
  have hsL : S.flatten.length = 6 * nRd := by
    rw [List.length_flatten]
    have : S.map List.length = List.replicate nRd 6 := by
      apply List.eq_replicate_iff.2
      refine ⟨by simp [hSlen], fun x hx => ?_⟩
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
      exact hS6 r hr
    rw [this]; simp; omega
  light_call (sr2h2qcfcRdRecs_meets (d := d + 1) hRd hbl hri hd1 hd2 (by omega) hsw hbw hrw)
    using sr2h2qcfcRbT with r μ1 ⟨hr1, hrows1, hf1⟩
  subst hr1
  light_call (sr2h2qcfrrSort_meets (d := d + 1) hSort hStd (m := nRd) (a := A) (ws := WS)
    (rows := S) (μ := μ1) hSlen hS6 (sr2h2qcfrr_seg_of_rows hS6 hrows1) (by omega) (by omega) hmw)
    using sr2h2qcfcRbT, sr2h2qcfcRdRecsT with r μ2 ⟨hf2, hs2⟩
  have hrows2 : sr2h2qcfrrRows μ2 A Ssort := sr2h2qcfrr_rows_of_seg hS6' hs2
  have htg' : ∀ t ∈ Ssort.map (fun r : List ℤ => r.getD 0 0), 0 ≤ t ∧ t < (n : ℤ) := by
    intro t ht
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ht
    have hr' := (sr2h2qcfrr_mem_sorted _ _).1 hr
    simp only [hS, sr2h2qcfcRdList, List.mem_map] at hr'
    obtain ⟨k, hk, rfl⟩ := hr'
    have := hbn k (List.mem_range.1 hk)
    exact ⟨by simp, by simpa using this⟩
  have hRoffm := sr2h2qcfrrRoff_meets (d := d + 1) hRoff (μ := μ2)
    (tags := Ssort.map (fun r => r.getD 0 0)) (nT := n) (OUT := A) (RO := RB) htg'
    (fun q hq => sr2h2qcfrrRows_tags hrows2 (by simpa using hq))
    (Or.inl (by simp only [List.length_map]; omega)) (by omega)
    (by simp only [List.length_map]; omega) hsw
  rw [List.length_map, hSlen'] at hRoffm
  light_call hRoffm using sr2h2qcfcRbT, sr2h2qcfcRdRecsT with r μ3 ⟨hr3, hro3, hf3⟩
  subst hr3
  light_set (0 : ℤ) using sr2h2qcfcRbT, sr2h2qcfcRdRecsT
  refine ⟨by simp [setLocal], ?_, hro3, ?_⟩
  · refine sr2h2qcfrrRows_mono hrows2 fun x h1 h2 => ?_
    show μ3 x = _
    rw [hf3 x (by omega)]
  · intro x hx
    show μ3 x = _
    rw [hf3 x (by omega), hf2 x (by omega) (by omega), hf1 x (by omega)]

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# Hub planner core, stage F RAM, part C: block runs of the sorted reads (`ModSr2Hub2PlanQCoreFRamCRbMath`)

Prefix `sr2h2qcfc`. For a lexicographically sorted list of 6-word records, the positions
`Lt b .. Lt (b+1)` hold exactly the records with tag `b`.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2h2qcfc_head_le {a b : List ℤ} (ha : a.length = 6) (hb : b.length = 6) (h : a ≤ b) :
    a.getD 0 0 ≤ b.getD 0 0 := by
  match a, b, ha, hb with
  | a0 :: a', b0 :: b', _, _ =>
    simp only [List.getD_cons_zero]
    by_contra hlt
    exact (not_lt.2 h) (by change List.Lex (· < ·) _ _; exact List.Lex.rel (by omega))

theorem sr2h2qcfc_cntlt_idx (tags : List ℤ) (hs : tags.Pairwise (· ≤ ·)) (b : ℤ) (k : ℕ) :
    k < tags.countP (fun t => decide (t < b)) ↔ ∃ h : k < tags.length, tags[k] < b := by
  induction tags generalizing k with
  | nil => simp
  | cons t tl ih =>
    rw [List.pairwise_cons] at hs
    by_cases ht : t < b
    · rw [List.countP_cons_of_pos (by simpa using ht)]
      cases k with
      | zero => simp [ht]
      | succ k =>
        rw [Nat.add_lt_add_iff_right, ih hs.2]
        simp
    · have h0 : tl.countP (fun t => decide (t < b)) = 0 := by
        rw [List.countP_eq_zero]
        intro y hy
        have := hs.1 y hy
        simp; omega
      rw [List.countP_cons_of_neg (by simpa using ht), h0]
      constructor
      · intro h; omega
      · rintro ⟨h, hk⟩
        cases k with
        | zero => simp at hk; omega
        | succ k =>
          simp only [List.getElem_cons_succ] at hk
          have := hs.1 _ (List.getElem_mem (by simpa using h))
          omega

/-- The reads of block `b` in a sorted record list: the second words at the positions `Lt b ..< Lt (b+1)`. -/
def sr2h2qcfcRdB (Ls : List (List ℤ)) (b : ℕ) : List ℕ :=
  (List.range (sr2h2qcfrrLt (Ls.map fun r => r.getD 0 0) ((b : ℤ) + 1) -
      sr2h2qcfrrLt (Ls.map fun r => r.getD 0 0) b)).map fun k =>
    ((Ls.getD (sr2h2qcfrrLt (Ls.map fun r => r.getD 0 0) b + k) []).getD 1 0).toNat

theorem sr2h2qcfc_tags_mono {Ls : List (List ℤ)} (hs : Ls.Pairwise (· ≤ ·))
    (h6 : ∀ r ∈ Ls, r.length = 6) : (Ls.map fun r => r.getD 0 0).Pairwise (· ≤ ·) := by
  rw [List.pairwise_map]
  exact hs.imp_of_mem fun {a b} ha hb h => sr2h2qcfc_head_le (h6 a ha) (h6 b hb) h

theorem sr2h2qcfc_lt_idx {Ls : List (List ℤ)} (hs : Ls.Pairwise (· ≤ ·))
    (h6 : ∀ r ∈ Ls, r.length = 6) (b : ℤ) {j : ℕ} (hj : j < Ls.length) :
    j < sr2h2qcfrrLt (Ls.map fun r => r.getD 0 0) b ↔ (Ls[j]).getD 0 0 < b := by
  unfold sr2h2qcfrrLt
  rw [sr2h2qcfc_cntlt_idx _ (sr2h2qcfc_tags_mono hs h6)]
  simp [hj]

theorem sr2h2qcfc_rdB_mem {Ls : List (List ℤ)} (hs : Ls.Pairwise (· ≤ ·))
    (h6 : ∀ r ∈ Ls, r.length = 6) (b i : ℕ) :
    i ∈ sr2h2qcfcRdB Ls b ↔ ∃ y ∈ Ls, y.getD 0 0 = b ∧ (y.getD 1 0).toNat = i := by
  set lo := sr2h2qcfrrLt (Ls.map fun r => r.getD 0 0) b with hlo
  set hi := sr2h2qcfrrLt (Ls.map fun r => r.getD 0 0) ((b : ℤ) + 1) with hhi
  have hhiL : hi ≤ Ls.length := by
    have : hi ≤ (Ls.map fun r => r.getD 0 0).length := List.countP_le_length
    simpa using this
  unfold sr2h2qcfcRdB
  rw [← hlo, ← hhi]
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    have hj : lo + k < Ls.length := by omega
    refine ⟨Ls[lo + k], List.getElem_mem hj, ?_, ?_⟩
    · have h1 := (sr2h2qcfc_lt_idx hs h6 ((b : ℤ) + 1) hj).1 (by omega)
      have h2 : ¬ lo + k < lo := by omega
      rw [hlo, sr2h2qcfc_lt_idx hs h6 b hj] at h2
      omega
    · simp [List.getD_eq_getElem?_getD, hj]
  · rintro ⟨y, hy, hy0, hy1⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hy
    have h1 : j < hi := by rw [hhi, sr2h2qcfc_lt_idx hs h6 _ hj]; omega
    have h2 : ¬ j < lo := by rw [hlo, sr2h2qcfc_lt_idx hs h6 _ hj]; omega
    refine ⟨j - lo, by omega, ?_⟩
    rw [show lo + (j - lo) = j by omega]
    rw [← hy1]
    simp [List.getD_eq_getElem?_getD, hj]

theorem sr2h2qcfc_rd_mem {nRd : ℕ} {bl ri : ℕ → ℕ} {y : List ℤ} :
    y ∈ sr2h2qcfcRdList nRd bl ri ↔ ∃ r < nRd, y = [(bl r : ℤ), (ri r : ℤ), 0, 0, 0, 0] := by
  simp only [sr2h2qcfcRdList, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨r, hr, rfl⟩; exact ⟨r, hr, rfl⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨r, hr, rfl⟩

theorem sr2h2qcfc_rsort_mem {nRd : ℕ} {bl ri : ℕ → ℕ} {y : List ℤ} :
    y ∈ APSPResearch.Frontier.h2Q3NSorted (sr2h2qcfcRdList nRd bl ri) ↔
      ∃ r < nRd, y = [(bl r : ℤ), (ri r : ℤ), 0, 0, 0, 0] := by
  rw [sr2h2qcfrr_mem_sorted, sr2h2qcfc_rd_mem]

theorem sr2h2qcfc_rsort_sorted (nRd : ℕ) (bl ri : ℕ → ℕ) :
    (APSPResearch.Frontier.h2Q3NSorted (sr2h2qcfcRdList nRd bl ri)).Pairwise (· ≤ ·) :=
  List.pairwise_insertionSort _ _

theorem sr2h2qcfc_rsort_len6 (nRd : ℕ) (bl ri : ℕ → ℕ) :
    ∀ r ∈ APSPResearch.Frontier.h2Q3NSorted (sr2h2qcfcRdList nRd bl ri), r.length = 6 := by
  intro y hy
  obtain ⟨r, -, rfl⟩ := sr2h2qcfc_rsort_mem.1 hy
  rfl

/-- The reads of a block, as a predicate. -/
theorem sr2h2qcfc_rdb_iff (nRd : ℕ) (bl ri : ℕ → ℕ) (b i : ℕ) :
    i ∈ sr2h2qcfcRdB (APSPResearch.Frontier.h2Q3NSorted (sr2h2qcfcRdList nRd bl ri)) b ↔
      ∃ r < nRd, bl r = b ∧ ri r = i := by
  rw [sr2h2qcfc_rdB_mem (sr2h2qcfc_rsort_sorted nRd bl ri) (sr2h2qcfc_rsort_len6 nRd bl ri)]
  constructor
  · rintro ⟨y, hy, h0, h1⟩
    obtain ⟨r, hr, rfl⟩ := sr2h2qcfc_rsort_mem.1 hy
    simp only [List.getD_cons_zero, List.getD_cons_succ] at h0 h1
    exact ⟨r, hr, by exact_mod_cast h0, by simpa using h1⟩
  · rintro ⟨r, hr, h0, h1⟩
    exact ⟨_, sr2h2qcfc_rsort_mem.2 ⟨r, hr, rfl⟩, by simpa using h0, by simpa using h1⟩

theorem sr2h2qcfc_rsort_w1 (nRd : ℕ) (bl ri : ℕ → ℕ) {j : ℕ}
    (hj : j < (APSPResearch.Frontier.h2Q3NSorted (sr2h2qcfcRdList nRd bl ri)).length) :
    ∃ r < nRd, ((APSPResearch.Frontier.h2Q3NSorted (sr2h2qcfcRdList nRd bl ri)).getD j []).getD 1 0
      = (ri r : ℤ) := by
  have hm : (APSPResearch.Frontier.h2Q3NSorted (sr2h2qcfcRdList nRd bl ri)).getD j [] ∈
      APSPResearch.Frontier.h2Q3NSorted (sr2h2qcfcRdList nRd bl ri) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    exact List.getElem_mem hj
  obtain ⟨r, hr, h⟩ := sr2h2qcfc_rsort_mem.1 hm
  exact ⟨r, hr, by rw [h]; rfl⟩

theorem sr2h2qcfc_rdb_getD (Ls : List (List ℤ)) (b k : ℕ) (hk : k < (sr2h2qcfcRdB Ls b).length) :
    (sr2h2qcfcRdB Ls b).getD k 0 =
      ((Ls.getD (sr2h2qcfrrLt (Ls.map fun r => r.getD 0 0) b + k) []).getD 1 0).toNat := by
  unfold sr2h2qcfcRdB at hk ⊢
  simp only [List.length_map, List.length_range] at hk
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  simp [List.getD_eq_getElem?_getD]

theorem sr2h2qcfc_rdb_len (Ls : List (List ℤ)) (b : ℕ) :
    (sr2h2qcfcRdB Ls b).length = sr2h2qcfrrLt (Ls.map fun r => r.getD 0 0) ((b : ℤ) + 1) -
      sr2h2qcfrrLt (Ls.map fun r => r.getD 0 0) b := by
  simp [sr2h2qcfcRdB]

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true

@[expose] public section


/-!
# Hub planner core, stage F RAM, part C: the chunk counts (`ModSr2Hub2PlanQCoreFRamCNch`)

Prefix `sr2h2qcfc`. `sr2h2qcfcNch pQ` (args `[nT, COFF, PAR, bC]`, locals `4` counter, `5` numerator, `6` quotient)
writes `PAR[10 τ + 9] = (COFF[τ+1] - COFF[τ] + bC - 1) / bC` for `τ < nT`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The body. -/
def sr2h2qcfcNch (pQ : ℕ) : Stmt :=
  Stmt.for 4 (v 0) (
    .set 5 (M (v 1 +' v 4 +' k 1) -' M (v 1 +' v 4) +' v 3 -' k 1) ;;
    .call pQ [v 5, v 3] 6 ;;
    .store (v 2 +' k 10 *' v 4 +' k 9) (v 6)) ;;
  .set 0 (k 0)

/-- Round time. -/
def sr2h2qcfcNchRoundT (Lm : ℕ) : ℕ := a1sKQT (Nat.size Lm) + 200

/-- Total time. -/
def sr2h2qcfcNchT (nT Lm : ℕ) : ℕ := nT * (sr2h2qcfcNchRoundT Lm + 10) + 100



variable {lim : Limits} {P : Program} {d : ℕ}



end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# Hub planner core, stage F RAM, part C: the body (`ModSr2Hub2PlanQCoreFRamCBody`)

Prefix `sr2h2qcfc`. Args `[nR, RD, nT, CO, CJ, nSub, nRd, RBLK, RI, n, CB, WSC, CW, COFF, SB, WSS, SW, SOFF,
RS, WSR, RBO, PAR, CNTC, CNTS]`, locals `24` count, `25` chunk size, `26` call result.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The body of part C. -/
def sr2h2qcfcBody (pRb pLoopC pLoopS pSdo pNch : ℕ) : Stmt :=
  .call pRb [v 6, v 7, v 8, v 18, v 19, v 20, v 9] 26 ;;
  .call pLoopC [v 0, k 0, v 10, v 1, v 3, v 4, v 5, v 20, v 18, k 0, v 9] 24 ;;
  .call pSdo [v 24, v 10, v 11, v 12, v 2, v 13, v 22] 26 ;;
  .call pLoopS [v 0, k 0, v 14, v 1, v 3, v 4, v 5, v 20, v 18, k 0, v 9] 24 ;;
  .call pSdo [v 24, v 14, v 15, v 16, v 2, v 17, v 23] 26 ;;
  .set 25 (M (v 21 +' k 7)) ;;
  .call pNch [v 2, v 13, v 21, v 25] 26 ;;
  .set 0 (k 0)

/-- The sorted read records. -/
def sr2h2qcfcRsort (nRd : ℕ) (bl ri : ℕ → ℕ) : List (List ℤ) :=
  APSPResearch.Frontier.h2Q3NSorted (sr2h2qcfcRdList nRd bl ri)

/-- The reads of the block of row `q`. -/
def sr2h2qcfcRdq (nRd : ℕ) (bl ri blk : ℕ → ℕ) (q : ℕ) : List ℕ :=
  sr2h2qcfcRdB (sr2h2qcfcRsort nRd bl ri) (blk q)

/-- The column emit list. -/
def sr2h2qcfcColL (nR : ℕ) (tq : ℕ → ℤ) (run : ℕ → List ℕ) : List (List ℤ) :=
  (List.range nR).flatMap (sr2h2qcfcColApp tq run)

/-- The slab emit list. -/
def sr2h2qcfcSlL (nR : ℕ) (tq : ℕ → ℤ) (blk : ℕ → ℕ) (rd : ℕ → List ℕ) : List (List ℤ) :=
  (List.range nR).flatMap (sr2h2qcfcSlApp tq blk rd)

/-- The tags of a deduplicated sorted list. -/
def sr2h2qcfcTags (S : List (List ℤ)) : List ℤ :=
  (sr2h2qcfrrDd (APSPResearch.Frontier.h2Q3NSorted S)).map fun r => r.getD 0 0

/-- The time of the body. -/
def sr2h2qcfcBodyT (nT n nRd nR capC : ℕ) (Lc Ls : ℕ) (cl sl : ℕ → ℕ) : ℕ :=
  sr2h2qcfcRbT n nRd + sr2h2qcfcLoopT nR (fun q => sr2h2qcfcColT (cl q)) + sr2h2qcfcSdoT nT Lc +
    sr2h2qcfcLoopT nR (fun q => sr2h2qcfcSlT (sl q)) + sr2h2qcfcSdoT nT Ls +
    sr2h2qcfcNchT nT capC + 400

theorem sr2h2qcfc_fm_mem {α : Type*} (app : ℕ → List α) (nR : ℕ) (y : α) :
    y ∈ (List.range nR).flatMap app ↔ ∃ q < nR, y ∈ app q := by
  simp [List.mem_flatMap]

theorem sr2h2qcfc_capp_mem (t : ℤ) (run : List ℕ) (y : List ℤ) :
    y ∈ sr2h2qcfcCApp t run ↔ ∃ j ∈ run, y = sr2h2qcfcRecZ t j := by
  simp only [sr2h2qcfcCApp, List.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩

/-- Members of an emit list: records of a row's run. -/
theorem sr2h2qcfc_emit_mem (nR : ℕ) (tq : ℕ → ℤ) (run : ℕ → List ℕ) (y : List ℤ) :
    y ∈ (List.range nR).flatMap (fun q => sr2h2qcfcCApp (tq q) (run q)) ↔
      ∃ q < nR, ∃ j ∈ run q, y = sr2h2qcfcRecZ (tq q) j := by
  rw [sr2h2qcfc_fm_mem]
  simp only [sr2h2qcfc_capp_mem]

theorem sr2h2qcfc_emit_props (nR nT : ℕ) (tq : ℕ → ℤ) (run : ℕ → List ℕ)
    (htg : ∀ q < nR, 0 ≤ tq q ∧ tq q < nT) :
    (∀ r ∈ (List.range nR).flatMap (fun q => sr2h2qcfcCApp (tq q) (run q)), r.length = 6) ∧
    (∀ r ∈ (List.range nR).flatMap (fun q => sr2h2qcfcCApp (tq q) (run q)),
      0 ≤ r.getD 0 0 ∧ r.getD 0 0 < nT) := by
  constructor
  · intro r hr
    obtain ⟨q, hq, j, hj, rfl⟩ := (sr2h2qcfc_emit_mem _ _ _ _).1 hr
    rfl
  · intro r hr
    obtain ⟨q, hq, j, hj, rfl⟩ := (sr2h2qcfc_emit_mem _ _ _ _).1 hr
    exact htg q hq

variable {lim : Limits} {P : Program} {d : ℕ}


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


/-!
# Part C time obligations, arithmetic (`ModSr2Hub2PlanQCoreFRamZCArith`)

Prefix `sr2h2qcfzc`. `sr2h2qcfzc_bodyT_le`: the time of part C is at most `K0 * (X + 1) * L1^2` when
every count is at most `X` and `Nat.size X ≤ L1`.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2h2qcfzc_sum_aff (nR a b : ℕ) (f : ℕ → ℕ) :
    ∑ q ∈ Finset.range nR, (f q * a + b) = a * ∑ q ∈ Finset.range nR, f q + b * nR := by
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range]
  simp only [smul_eq_mul]; ring

theorem sr2h2qcfzc_loop_le (nR : ℕ) (cl : ℕ → ℕ) :
    sr2h2qcfcLoopT nR (fun q => sr2h2qcfcColT (cl q)) ≤
      410 * ∑ q ∈ Finset.range nR, cl q + 270 * nR + 60 := by
  unfold sr2h2qcfcLoopT sr2h2qcfcColT sr2h2qcfcColRoundT
  have : ∑ q ∈ Finset.range nR, (cl q * (400 + 10) + 200 + 60) =
      410 * ∑ q ∈ Finset.range nR, cl q + 260 * nR := by
    rw [← sr2h2qcfzc_sum_aff]
  rw [this]; omega

theorem sr2h2qcfzc_loopS_le (nR : ℕ) (sl : ℕ → ℕ) :
    sr2h2qcfcLoopT nR (fun q => sr2h2qcfcSlT (sl q)) ≤
      410 * ∑ q ∈ Finset.range nR, sl q + 470 * nR + 60 := by
  unfold sr2h2qcfcLoopT sr2h2qcfcSlT sr2h2qcfcSlRoundT
  have : ∑ q ∈ Finset.range nR, (sl q * (400 + 10) + 400 + 60) =
      410 * ∑ q ∈ Finset.range nR, sl q + 460 * nR := by
    rw [← sr2h2qcfzc_sum_aff]
  rw [this]; omega

theorem sr2h2qcfzc_sdo_le {nT m X L1 : ℕ} (hm : m ≤ X) (hL : Nat.log 2 X + 1 ≤ L1) :
    sr2h2qcfcSdoT nT m ≤ 3500 * ((X + 1) * L1) + 2300 * X + 184 * nT + 500 := by
  unfold sr2h2qcfcSdoT sr2h2qcfrrDdT sr2h2qcfrrRoffT
  have h1 : Nat.log 2 m + 1 ≤ L1 := le_trans (Nat.add_le_add_right (Nat.log_mono_right hm) 1) hL
  have h2 : (m + 1) * (Nat.log 2 m + 1) ≤ (X + 1) * L1 := Nat.mul_le_mul (by omega) h1
  have e : 500 * ((m + 1) * (Nat.log 2 m + 1) * (6 + 1)) =
      3500 * ((m + 1) * (Nat.log 2 m + 1)) := by ring
  rw [e]
  omega


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Stage F RAM, part Z: the tuple count (`ModSr2Hub2PlanQCoreFRamZNT`)

Prefix `sr2h2qcfznt`. **Verdict.** `lab.nT = Toff φ NTb ≤ NTb · 2^(FT+OT) = sr2lake6TB lay` (the same bound that
sizes the class table of stage D), and `sr2lake6TB (sr2hrdLay M n)` has rate `246` (`n^2.46`, up to polylog),
NOT `0.38+2`: so `nT ≤ n²·2^{⌊0.38 L⌋}` is not derivable (dead tuples exist; `nT` is not bounded by the edge
count), but `nT ≤ K (L+1)^k 2^{⌊246 L/100⌋}` holds and fits the budget.

* `sr2h2qcfznt_TB`: `Sr2h2qdxB 246 (n ↦ sr2lake6TB (sr2hrdLay M n))`.
* `sr2h2qcfznt_nT_le`: `S.dat.lab.nT ≤ sr2lake6TB (sr2hrdLay M E.x.n)`.
* `sr2h2qcfznt_exists`: `∃ K k, ∀ E S, S.dat.lab.nT ≤ K (L+1)^k 2^{⌊246 L/100⌋}`.
* `sr2h2qcfznt_time_of`: the replacement of `sr2h2qcfz_time_of` with budget `sr2plBudget (2A + A K) (j + k)`.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2h2qcfznt_TB {M : ℕ} (hM : 0 < M) :
    Sr2h2qdxB 246 fun n => sr2lake6TB (sr2hrdLay M n) := by
  have h := sr2h2qdx_mul (sr2h2qdc_NTb145 hM) (sr2h2qdz_pow2WT hM)
  exact sr2h2qdx_le h fun n _ => le_rfl

theorem sr2h2qcfznt_nT_le {M : ℕ} {E : Sr2PlanEnv} (S : Sr2hpySel E sr2hrdD.rg M) :
    S.dat.lab.nT ≤ sr2lake6TB (sr2hrdLay M E.x.n) := by
  have h1 := sr2lake3_tups_len (lay := sr2hrdLay M E.x.n) S.φ
  have h2 := sr2lake3_toff_le (lay := sr2hrdLay M E.x.n) S.φ (sr2lagNTb (sr2hrdLay M E.x.n))
  show (sr2lagTups _).length ≤ sr2lagNTb (sr2hrdLay M E.x.n) * 2 ^ sr2lake4WT (sr2hrdLay M E.x.n)
  exact h1.le.trans h2

theorem sr2h2qcfznt_exists {M : ℕ} (hM : 0 < M) :
    ∃ K k : ℕ, ∀ (E : Sr2PlanEnv) (S : Sr2hpySel E sr2hrdD.rg M),
      S.dat.lab.nT ≤ K * (Nat.log2 E.x.n + 1) ^ k * 2 ^ (246 * Nat.log2 E.x.n / 100) := by
  obtain ⟨K, k, h⟩ := sr2h2qcfznt_TB hM
  exact ⟨K, k, fun E S => (sr2h2qcfznt_nT_le S).trans (h E.x.n S.hn)⟩

theorem sr2h2qcfznt_time_of {A j k K n nE nT T : ℕ} (hL : 100 ≤ Nat.log2 n)
    (hE : nE ≤ n ^ 2 * 2 ^ (Nat.log2 n * 38 / 100))
    (hT : nT ≤ K * (Nat.log2 n + 1) ^ k * 2 ^ (246 * Nat.log2 n / 100))
    (hn : 1 ≤ n) (hX : T ≤ A * (nE + nT + 1) * (Nat.log2 n + 1) ^ j) :
    T ≤ sr2plBudget (2 * A + A * K) (j + k) srCeilExp2Q n := by
  have hB : 1 ≤ n ^ 2 * 2 ^ (Nat.log2 n * 38 / 100) :=
    Nat.mul_pos (Nat.pow_pos hn) (Nat.two_pow_pos _)
  have hb := sr2h2qcfz_edge_bud n hL
  have hs : n ^ 2 * 2 ^ (Nat.log2 n * 38 / 100) ≤ srExpSizeExact n srCeilExp2Q := by
    refine le_trans ?_ hb
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hs2 : 2 ^ (246 * Nat.log2 n / 100) ≤ srExpSizeExact n srCeilExp2Q := by
    unfold srExpSizeExact
    exact Nat.pow_le_pow_right (by norm_num) (sr2h2qcfz_expo_bounds _).1
  set s := srExpSizeExact n srCeilExp2Q
  set P := (Nat.log2 n + 1) ^ j
  set Q := (Nat.log2 n + 1) ^ k
  have hP : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
  have hQ : 1 ≤ Q := Nat.one_le_pow _ _ (by omega)
  have h1 : nE + 1 ≤ 2 * s := by omega
  have h2 : nT ≤ K * Q * s := hT.trans (Nat.mul_le_mul_left _ hs2)
  have h3 : nE + nT + 1 ≤ 2 * s + K * Q * s := by omega
  unfold sr2plBudget
  have hPQ : (Nat.log2 n + 1) ^ (j + k) = P * Q := pow_add _ _ _
  rw [hPQ]
  refine hX.trans ?_
  calc A * (nE + nT + 1) * P ≤ A * (2 * s + K * Q * s) * P :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3)
    _ = (2 * A * s + A * K * (Q * s)) * P := by ring
    _ ≤ (2 * A * (Q * s) + A * K * (Q * s)) * P := by
        apply Nat.mul_le_mul_right
        have : s ≤ Q * s := Nat.le_mul_of_pos_left _ hQ
        have := Nat.mul_le_mul_left (2 * A) this
        omega
    _ = (2 * A + A * K) * (P * Q) * s := by ring

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# Hub planner core, stage F, part K (`ModSr2Hub2PlanQCoreFRamK`): list semantics of the packed rows

Prefix `sr2h2qcfk`. Pure-list core of part K: the streaming walk over the layer masses that emits
the number of layers of each mass chunk (`sr2h2qcfkRun`), and its equality with the counts of
`sr2hp2cTagM` (`sr2h2qcfk_run_eq`). Generic in the element type, so no geometry term appears.

Design decision (agreed with main): `sr2hp2cLays` now requires a nonempty donor cell in the chunk,
so every active layer has mass `≥ 1` and K may walk the nonempty CSR cells of the donor.
-/

namespace APSPResearch.Modular.SharedRows

/-- Number of elements of `l` tagged `cl` by `sr2hp2cTagM` from prefix mass `acc`. -/
def sr2h2qcfkCnt {α : Type*} (m : α → ℕ) (cap : ℕ) (l : List α) (acc cl : ℕ) : ℕ :=
  ((sr2hp2cTagM m cap l acc).filter fun y => decide (y.2 = cl)).length

/-- The streaming walk: `c` is the number of layers already in the current chunk. A layer joins the
chunk of its prefix mass; when its own mass moves the prefix into a later chunk, the count is emitted
followed by zeros for the skipped chunks. -/
def sr2h2qcfkRun {α : Type*} (m : α → ℕ) (cap : ℕ) : ℕ → ℕ → List α → List ℕ
  | _, c, [] => [c]
  | acc, c, x :: t =>
    if (acc + m x) / cap = acc / cap then sr2h2qcfkRun m cap (acc + m x) (c + 1) t
    else (c + 1) :: (List.replicate ((acc + m x) / cap - acc / cap - 1) 0 ++
      sr2h2qcfkRun m cap (acc + m x) 0 t)

theorem sr2h2qcfk_tag_ge {α : Type*} (m : α → ℕ) (cap : ℕ) (l : List α) (acc : ℕ) :
    ∀ y ∈ sr2hp2cTagM m cap l acc, acc / cap ≤ y.2 := by
  induction l generalizing acc with
  | nil => simp [sr2hp2cTagM]
  | cons x t ih =>
    intro y hy
    simp only [sr2hp2cTagM, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact le_rfl
    · exact (Nat.div_le_div_right (Nat.le_add_right _ _)).trans (ih _ y hy)

theorem sr2h2qcfk_cnt_below {α : Type*} (m : α → ℕ) (cap : ℕ) (l : List α) (acc cl : ℕ)
    (h : cl < acc / cap) : sr2h2qcfkCnt m cap l acc cl = 0 := by
  unfold sr2h2qcfkCnt
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro y hy
  have := sr2h2qcfk_tag_ge m cap l acc y hy
  simp; omega

theorem sr2h2qcfk_cnt_cons {α : Type*} (m : α → ℕ) (cap : ℕ) (x : α) (t : List α) (acc cl : ℕ) :
    sr2h2qcfkCnt m cap (x :: t) acc cl =
      (if acc / cap = cl then 1 else 0) + sr2h2qcfkCnt m cap t (acc + m x) cl := by
  unfold sr2h2qcfkCnt
  simp only [sr2hp2cTagM]
  by_cases h : acc / cap = cl
  · simp [List.filter_cons, h]; omega
  · simp [List.filter_cons, h]

/-- The walk equals the chunk counts. -/
theorem sr2h2qcfk_run_eq {α : Type*} (m : α → ℕ) (cap : ℕ) (l : List α) :
    ∀ acc c, sr2h2qcfkRun m cap acc c l =
      (List.range ((acc + (l.map m).sum) / cap - acc / cap + 1)).map fun k =>
        (if k = 0 then c else 0) + sr2h2qcfkCnt m cap l acc (acc / cap + k) := by
  induction l with
  | nil =>
    intro acc c
    simp [sr2h2qcfkRun, sr2h2qcfkCnt, sr2hp2cTagM]
  | cons x t ih =>
    intro acc c
    have hmono : acc / cap ≤ (acc + m x) / cap := Nat.div_le_div_right (Nat.le_add_right _ _)
    have hS : acc + ((x :: t).map m).sum = (acc + m x) + (t.map m).sum := by
      simp only [List.map_cons, List.sum_cons]; omega
    have hmono2 : (acc + m x) / cap ≤ ((acc + m x) + (t.map m).sum) / cap :=
      Nat.div_le_div_right (Nat.le_add_right _ _)
    simp only [sr2h2qcfkRun]
    rw [hS]
    split_ifs with hd
    · rw [ih, hd]
      refine List.map_congr_left fun k hk => ?_
      rw [sr2h2qcfk_cnt_cons]
      by_cases hk0 : k = 0
      · subst hk0; simp; omega
      · simp [hk0]
    · obtain ⟨d', hd'⟩ : ∃ d', (acc + m x) / cap = acc / cap + d' + 1 :=
        ⟨(acc + m x) / cap - acc / cap - 1, by omega⟩
      obtain ⟨L', hL'⟩ : ∃ L', ((acc + m x) + (t.map m).sum) / cap = (acc + m x) / cap + L' :=
        ⟨_, (Nat.add_sub_of_le hmono2).symm⟩
      have e1 : (acc + m x + (t.map m).sum) / cap - (acc + m x) / cap + 1 = L' + 1 := by omega
      have e2 : (acc + m x + (t.map m).sum) / cap - acc / cap + 1 = (d' + (L' + 1)) + 1 := by omega
      have hdd : (acc + m x) / cap - acc / cap - 1 = d' := by omega
      rw [ih, e1, hdd]
      conv_rhs => rw [e2, List.range_succ_eq_map, List.map_cons, List.range_add, List.map_map,
        List.map_append, List.map_map]
      have hz : sr2h2qcfkCnt m cap t (acc + m x) (acc / cap) = 0 :=
        sr2h2qcfk_cnt_below m cap t _ _ (by omega)
      congr 1
      · rw [sr2h2qcfk_cnt_cons]; simp [hz]
      · congr 1
        · refine List.ext_getElem (by simp) fun i h1 h2 => ?_
          have hi : i < d' := by simpa using h1
          simp only [List.getElem_replicate, List.getElem_map, List.getElem_range, Function.comp]
          rw [sr2h2qcfk_cnt_cons]
          have : ¬ (acc / cap = acc / cap + (i + 1)) := by omega
          rw [if_neg this, sr2h2qcfk_cnt_below _ _ _ _ _ (by omega)]
          simp
        · refine List.map_congr_left fun i hi => ?_
          simp only [Function.comp]
          rw [sr2h2qcfk_cnt_cons]
          simp only [Nat.succ_eq_add_one, Function.comp]
          have : ¬ (acc / cap = acc / cap + (d' + i + 1)) := by omega
          rw [if_neg this]
          simp only [if_neg (by omega : ¬ (d' + i + 1 = 0)), if_pos (rfl : i = i)]
          rw [show acc / cap + (d' + i + 1) = (acc + m x) / cap + i by omega]
          simp


section Geo

variable (E : Sr2PlanEnv) {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub)
  (lab : Sr2lvtLab E.x.n E.x.n nSub)

/-- Layer counts of the packed rows of block `v` on column chunk `c` (the walk of part K). -/
noncomputable def sr2h2qcfkCounts (τ c : ℕ) (v : Fin E.x.n) : List ℕ :=
  if sr2hp2cLays E sub Fr lab τ c v = [] then []
  else sr2h2qcfkRun (sr2hp2cMass E sub Fr lab τ c) (sr2hp2cCap E (sr2hpcParT E lab τ)) 0 0
    (sr2hp2cLays E sub Fr lab τ c v)

/-- The packed rows of a block, as layer counts, are the walk's output. -/
theorem sr2h2qcfk_counts_eq (τ c : ℕ) (v : Fin E.x.n) :
    ((List.range (sr2hp2cNRP E sub Fr lab τ c v)).map fun cl =>
        (sr2hp2cLayCh E sub Fr lab τ c v cl).length) = sr2h2qcfkCounts E sub Fr lab τ c v := by
  unfold sr2h2qcfkCounts sr2hp2cNRP
  by_cases h : sr2hp2cLays E sub Fr lab τ c v = []
  · simp [h]
  · simp only [h, if_false]
    rw [sr2h2qcfk_run_eq]
    simp only [Nat.zero_div, Nat.zero_add, Nat.sub_zero, zero_add]
    refine List.map_congr_left fun k _ => ?_
    simp [sr2h2qcfkCnt, sr2hp2cLayCh, sr2hp2cMCh]

/-- **The packed rows of a column chunk as `(block, #layers)` records.** -/
theorem sr2h2qcfk_rowPcs_counts (τ c : ℕ) :
    (sr2hp2cRowPcs E sub Fr lab τ c).map (fun r => (r.1, r.2.length)) =
      (sr2hp2cBlocks E sub Fr lab τ).flatMap fun v =>
        (sr2h2qcfkCounts E sub Fr lab τ c v).map fun n => (v, n) := by
  unfold sr2hp2cRowPcs
  rw [List.map_flatMap]
  refine List.flatMap_congr fun v _ => ?_
  rw [← sr2h2qcfk_counts_eq, List.map_map, List.map_map]
  rfl

end Geo

/-! ## Tags of keys: the first layer of a chunk of packed rows -/

theorem sr2h2qcfk_flat_drop {β : Type*} (R : List (List β)) (a : ℕ) :
    (R.drop a).flatten = R.flatten.drop ((R.map List.length).take a).sum := by
  induction R generalizing a with
  | nil => simp
  | cons r t ih =>
    cases a with
    | zero => simp
    | succ a =>
      simp only [List.drop_succ_cons, List.map_cons, List.take_succ_cons, List.sum_cons,
        List.flatten_cons]
      rw [ih, List.drop_append]
      simp

theorem sr2h2qcfk_head_take {β : Type*} (R : List (List β)) (b : ℕ) :
    ((R.take b).flatten).head? =
      if ((R.take b).map List.length).sum = 0 then none else R.flatten.head? := by
  have hR : R.flatten = (R.take b).flatten ++ (R.drop b).flatten := by
    rw [← List.flatten_append, List.take_append_drop]
  split_ifs with h
  · have : (R.take b).flatten = [] := by
      rw [← List.length_eq_zero_iff, List.length_flatten]; exact h
    simp [this]
  · have hne : (R.take b).flatten ≠ [] := by
      intro h0; apply h
      rw [← List.length_flatten, h0]; rfl
    rw [hR, List.head?_append]
    obtain ⟨y, l', hy⟩ := List.exists_cons_of_ne_nil hne
    rw [hy]; simp

/-- The first layer of chunk `cr` (size `b`) of the packed rows. -/
theorem sr2h2qcfk_tag_head {β : Type*} (R : List (List β)) (b cr : ℕ) :
    (((sr2hpcCh R b cr)).flatMap id).head? =
      if (((R.map List.length).drop (cr * b)).take b).sum = 0 then none
      else (R.flatten.drop ((R.map List.length).take (cr * b)).sum).head? := by
  unfold sr2hpcCh
  rw [List.flatMap_id, sr2h2qcfk_head_take, sr2h2qcfk_flat_drop, ← List.map_drop, ← List.map_take]
  simp [List.map_take, List.map_drop]

section Keys

variable (E : Sr2PlanEnv) {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub)
  (lab : Sr2lvtLab E.x.n E.x.n nSub)

/-- The flat layer counts of all packed rows of `(τ, c)`, in order. -/
noncomputable def sr2h2qcfkCs (τ c : ℕ) : List ℕ :=
  (sr2hp2cBlocks E sub Fr lab τ).flatMap (sr2h2qcfkCounts E sub Fr lab τ c)

/-- The active layers of all packed rows of `(τ, c)`, in order. -/
noncomputable def sr2h2qcfkLays (τ c : ℕ) :
    List ((Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub)) :=
  (sr2hp2cRowPcs E sub Fr lab τ c).flatMap fun r => r.2

theorem sr2h2qcfk_cs_eq (τ c : ℕ) :
    (sr2hp2cRowPcs E sub Fr lab τ c).map (fun r => r.2.length) = sr2h2qcfkCs E sub Fr lab τ c := by
  have := congrArg (List.map Prod.snd) (sr2h2qcfk_rowPcs_counts E sub Fr lab τ c)
  rw [List.map_map] at this
  unfold sr2h2qcfkCs
  rw [List.map_flatMap] at this
  simpa [List.map_map, Function.comp_def] using this

/-- **The tag bin of a key from the walk's output**: the first layer of chunk `cr`. -/
theorem sr2h2qcfk_tag_eq (τ cr cc : ℕ) :
    sr2hp2cTag E sub Fr lab τ cr cc =
      (if (((sr2h2qcfkCs E sub Fr lab τ (cc / 2)).drop
            (cr * sr2hpcBR (sr2hpcParT E lab τ))).take (sr2hpcBR (sr2hpcParT E lab τ))).sum = 0
        then none else
        ((sr2h2qcfkLays E sub Fr lab τ (cc / 2)).drop
          ((sr2h2qcfkCs E sub Fr lab τ (cc / 2)).take
            (cr * sr2hpcBR (sr2hpcParT E lab τ))).sum).head?).map fun x => Fr.outer x.1 := by
  unfold sr2hp2cTag sr2hp2cRowsK
  have h := sr2h2qcfk_tag_head ((sr2hp2cRowPcs E sub Fr lab τ (cc / 2)).map fun r => r.2)
    (sr2hpcBR (sr2hpcParT E lab τ)) cr
  unfold sr2h2qcfkLays
  rw [← sr2h2qcfk_cs_eq]
  have hc : (sr2hpcCh (sr2hp2cRowPcs E sub Fr lab τ (cc / 2))
      (sr2hpcBR (sr2hpcParT E lab τ)) cr).flatMap (fun r => r.2) =
      (sr2hpcCh ((sr2hp2cRowPcs E sub Fr lab τ (cc / 2)).map fun r => r.2)
        (sr2hpcBR (sr2hpcParT E lab τ)) cr).flatMap id := by
    unfold sr2hpcCh
    rw [← List.map_drop, ← List.map_take, List.flatMap_id, List.flatMap_def]
  rw [hc, h]
  simp only [List.map_map, Function.comp_def, List.flatMap_def]

/-- Number of chunks of packed rows, from the walk's output length. -/
theorem sr2h2qcfk_nch_eq (τ c : ℕ) :
    sr2hpcNCh (sr2hp2cRowPcs E sub Fr lab τ c) (sr2hpcBR (sr2hpcParT E lab τ)) =
      sr2hpcNCh (sr2h2qcfkCs E sub Fr lab τ c) (sr2hpcBR (sr2hpcParT E lab τ)) := by
  unfold sr2hpcNCh
  rw [← sr2h2qcfk_cs_eq, List.length_map]

/-- **The key list from the walk's output** (`sr2hp2cKeys`, with the packed rows replaced by their
layer counts `sr2h2qcfkCs` and the layer list `sr2h2qcfkLays`). -/
theorem sr2h2qcfk_keys_eq :
    sr2hp2cKeys E sub Fr lab =
      (List.finRange lab.nT).flatMap fun τ : Fin lab.nT =>
        (List.range (2 * sr2hpcNCh (sr2hpcCols E sub Fr lab τ.val)
            (sr2hpcBC (sr2hpcParT E lab τ.val)))).flatMap fun cc =>
          (List.range (sr2hpcNCh (sr2h2qcfkCs E sub Fr lab τ.val (cc / 2))
              (sr2hpcBR (sr2hpcParT E lab τ.val)))).filterMap fun cr =>
            ((if (((sr2h2qcfkCs E sub Fr lab τ.val (cc / 2)).drop
                (cr * sr2hpcBR (sr2hpcParT E lab τ.val))).take
                  (sr2hpcBR (sr2hpcParT E lab τ.val))).sum = 0 then none else
              ((sr2h2qcfkLays E sub Fr lab τ.val (cc / 2)).drop
                ((sr2h2qcfkCs E sub Fr lab τ.val (cc / 2)).take
                  (cr * sr2hpcBR (sr2hpcParT E lab τ.val))).sum).head?).map
              fun x => Fr.outer x.1).map fun b => (τ, b, cr, cc) := by
  unfold sr2hp2cKeys
  refine List.flatMap_congr fun τ _ => List.flatMap_congr fun cc _ => ?_
  rw [sr2h2qcfk_nch_eq]
  refine List.filterMap_congr fun cr _ => ?_
  rw [sr2h2qcfk_tag_eq]

end Keys

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# Hub planner core, stage F, part K: the pure fold of the walk (`ModSr2Hub2PlanQCoreFRamKFold`)

Prefix `sr2h2qcfkf`. The Light walk (file `...FRamKWalk`) keeps `(acc, c, cur)` and appends to the
output of layer counts. Here its list-level meaning: over items `(block, mass)` (layers of a tuple,
in row order, blocks contiguous), `sr2h2qcfkfFold` equals the concatenation, over the blocks that
have an active layer, of `sr2h2qcfkRun` of the block (`sr2h2qcfkfGrp`).
-/

namespace APSPResearch.Modular.SharedRows

/-- State: output so far, prefix mass, layers in the open chunk, open block + 1 (`0` = none). -/
structure Sr2h2qcfkfS where
  out : List ℕ
  acc : ℕ
  c : ℕ
  cur : ℕ

/-- Open block `b` (closing the previous one, if any). -/
def sr2h2qcfkfNew (st : Sr2h2qcfkfS) (b : ℕ) : Sr2h2qcfkfS :=
  if st.cur = b + 1 then st
  else ⟨st.out ++ (if st.cur = 0 then [] else [st.c]), 0, 0, b + 1⟩

/-- Add a layer of mass `m > 0` to the open block. -/
def sr2h2qcfkfAdd (cap : ℕ) (st : Sr2h2qcfkfS) (m : ℕ) : Sr2h2qcfkfS :=
  if (st.acc + m) / cap = st.acc / cap then ⟨st.out, st.acc + m, st.c + 1, st.cur⟩
  else ⟨st.out ++ ((st.c + 1) :: List.replicate ((st.acc + m) / cap - st.acc / cap - 1) 0),
    st.acc + m, 0, st.cur⟩

/-- One item. -/
def sr2h2qcfkfStep (cap : ℕ) (st : Sr2h2qcfkfS) (x : ℕ × ℕ) : Sr2h2qcfkfS :=
  if x.2 = 0 then st else sr2h2qcfkfAdd cap (sr2h2qcfkfNew st x.1) x.2

/-- The fold, including the final closing of the open block. -/
def sr2h2qcfkfFold (cap : ℕ) (ls : List (ℕ × ℕ)) : List ℕ :=
  let st := ls.foldl (sr2h2qcfkfStep cap) ⟨[], 0, 0, 0⟩
  st.out ++ (if st.cur = 0 then [] else [st.c])

/-- Groups of equal block in a list of active items, run through the walk. -/
def sr2h2qcfkfGrp (cap : ℕ) : List (ℕ × ℕ) → List ℕ
  | [] => []
  | x :: t => sr2h2qcfkRun Prod.snd cap 0 0 (x :: t.takeWhile (fun y => y.1 = x.1)) ++
      sr2h2qcfkfGrp cap (t.dropWhile (fun y => y.1 = x.1))
termination_by l => l.length
decreasing_by
  have := List.length_dropWhile_le (fun y : ℕ × ℕ => decide (y.1 = x.1)) t
  simp only [List.length_cons]; omega


/-- The closing emission of a state. -/
def sr2h2qcfkfClose (st : Sr2h2qcfkfS) : List ℕ := st.out ++ (if st.cur = 0 then [] else [st.c])

theorem sr2h2qcfkf_add_run (cap : ℕ) (st : Sr2h2qcfkfS) (x : ℕ × ℕ) (l : List (ℕ × ℕ)) :
    (sr2h2qcfkfAdd cap st x.2).out ++
      sr2h2qcfkRun Prod.snd cap (sr2h2qcfkfAdd cap st x.2).acc (sr2h2qcfkfAdd cap st x.2).c l =
    st.out ++ sr2h2qcfkRun Prod.snd cap st.acc st.c (x :: l) := by
  unfold sr2h2qcfkfAdd
  conv_rhs => rw [sr2h2qcfkRun]
  split_ifs with h <;> simp

theorem sr2h2qcfkf_cur_add (cap : ℕ) (st : Sr2h2qcfkfS) (m : ℕ) :
    (sr2h2qcfkfAdd cap st m).cur = st.cur := by
  unfold sr2h2qcfkfAdd; split_ifs <;> rfl

theorem sr2h2qcfkf_cur_new (st : Sr2h2qcfkfS) (b : ℕ) : (sr2h2qcfkfNew st b).cur = b + 1 := by
  unfold sr2h2qcfkfNew; split_ifs with h <;> first | exact h | rfl


theorem sr2h2qcfkf_main (cap : ℕ) : ∀ (act : List (ℕ × ℕ)) (st : Sr2h2qcfkfS),
    (∀ y ∈ act, 0 < y.2) → act.Pairwise (fun a b => a.1 ≤ b.1) →
    (st.cur = 0 ∨ ∃ b0, st.cur = b0 + 1 ∧ ∀ y ∈ act, b0 ≤ y.1) →
    sr2h2qcfkfClose (act.foldl (sr2h2qcfkfStep cap) st) =
      st.out ++ (if st.cur = 0 then sr2h2qcfkfGrp cap act else
        sr2h2qcfkRun Prod.snd cap st.acc st.c (act.takeWhile (fun y => y.1 = st.cur - 1)) ++
          sr2h2qcfkfGrp cap (act.dropWhile (fun y => y.1 = st.cur - 1))) := by
  intro act
  induction act with
  | nil =>
    intro st _ _ hst
    simp only [List.foldl_nil, sr2h2qcfkfClose, sr2h2qcfkfGrp, List.takeWhile_nil,
      List.dropWhile_nil, sr2h2qcfkRun]
    by_cases h : st.cur = 0 <;> simp [h]
  | cons x t ih =>
    intro st hpos hsort hst
    have hx : 0 < x.2 := hpos x List.mem_cons_self
    have hpos' : ∀ y ∈ t, 0 < y.2 := fun y hy => hpos y (List.mem_cons_of_mem _ hy)
    have hsort' := hsort.of_cons
    have hxt : ∀ y ∈ t, x.1 ≤ y.1 := fun y hy => List.rel_of_pairwise_cons hsort hy
    have hstep : sr2h2qcfkfStep cap st x = sr2h2qcfkfAdd cap (sr2h2qcfkfNew st x.1) x.2 := by
      unfold sr2h2qcfkfStep; rw [if_neg (by omega)]
    rw [List.foldl_cons, hstep]
    set s1 := sr2h2qcfkfNew st x.1 with hs1
    set s2 := sr2h2qcfkfAdd cap s1 x.2 with hs2
    have hc2 : s2.cur = x.1 + 1 := by rw [hs2, sr2h2qcfkf_cur_add, hs1, sr2h2qcfkf_cur_new]
    have IH := ih s2 hpos' hsort' (Or.inr ⟨x.1, hc2, hxt⟩)
    rw [IH, hc2, if_neg (by omega), Nat.add_sub_cancel]
    have hrun := sr2h2qcfkf_add_run cap s1 x (t.takeWhile (fun y => y.1 = x.1))
    rw [← List.append_assoc, hrun]
    have hs1' : s1 = if st.cur = x.1 + 1 then st
        else ⟨st.out ++ (if st.cur = 0 then [] else [st.c]), 0, 0, x.1 + 1⟩ := rfl
    by_cases hz : st.cur = 0
    · have : s1 = ⟨st.out, 0, 0, x.1 + 1⟩ := by
        rw [hs1', if_neg (by omega), if_pos hz]; simp
      rw [this, if_pos hz, sr2h2qcfkfGrp]
      simp [List.append_assoc]
    · by_cases hm : st.cur = x.1 + 1
      · have : s1 = st := by rw [hs1', if_pos hm]
        rw [this, if_neg hz, hm]
        simp [List.takeWhile_cons, List.dropWhile_cons, List.append_assoc]
      · have : s1 = ⟨st.out ++ [st.c], 0, 0, x.1 + 1⟩ := by
          rw [hs1', if_neg hm, if_neg hz]
        have hne : ¬ (x.1 = st.cur - 1) := by omega
        rw [this, if_neg hz]
        simp [List.takeWhile_cons, List.dropWhile_cons, hne, sr2h2qcfkRun, sr2h2qcfkfGrp,
          List.append_assoc]


theorem sr2h2qcfkf_dedup_lt (K : List ℕ) (h : K.Pairwise (· ≤ ·)) : K.dedup.Pairwise (· < ·) := by
  have h1 := h.sublist (List.dedup_sublist K)
  have h2 : K.dedup.Pairwise (· ≠ ·) := List.nodup_dedup K
  exact (h1.and h2).imp fun {a b} hab => lt_of_le_of_ne hab.1 hab.2

/-- Splitting the tail of a sorted list at the first change of block. -/
theorem sr2h2qcfkf_split (b : ℕ) : ∀ t : List (ℕ × ℕ), t.Pairwise (fun a c => a.1 ≤ c.1) →
    (∀ y ∈ t, b ≤ y.1) →
    (∀ y ∈ t.takeWhile (fun y => y.1 = b), y.1 = b) ∧
    (∀ y ∈ t.dropWhile (fun y => y.1 = b), b < y.1) ∧
    (∀ y ∈ t.dropWhile (fun y => y.1 = b), True) := by
  intro t
  induction t with
  | nil => intros; simp
  | cons y t' ih =>
    intro hs hb
    have hs' := hs.of_cons
    have hb' : ∀ z ∈ t', b ≤ z.1 := fun z hz => hb z (List.mem_cons_of_mem _ hz)
    by_cases hy : y.1 = b
    · obtain ⟨h1, h2, -⟩ := ih hs' hb'
      simp only [List.takeWhile_cons, List.dropWhile_cons, hy, decide_true, if_true]
      refine ⟨?_, h2, fun _ _ => trivial⟩
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hy
      · exact h1 z hz
    · have hy' : b < y.1 := lt_of_le_of_ne (hb y List.mem_cons_self) (Ne.symm hy)
      simp only [List.takeWhile_cons, List.dropWhile_cons, hy, decide_false]
      simp only [Bool.false_eq_true, if_false, List.not_mem_nil]
      refine ⟨by simp, ?_, fun _ _ => trivial⟩
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hy'
      · exact lt_of_lt_of_le hy' (List.rel_of_pairwise_cons hs hz)


/-- `grp` is the concatenation of the runs of the blocks. -/
theorem sr2h2qcfkf_grp_eq (cap : ℕ) : ∀ (n : ℕ) (act : List (ℕ × ℕ)), act.length ≤ n →
    act.Pairwise (fun a c => a.1 ≤ c.1) →
    sr2h2qcfkfGrp cap act = (act.map Prod.fst).dedup.flatMap fun v =>
      sr2h2qcfkRun Prod.snd cap 0 0 (act.filter fun y => y.1 = v) := by
  intro n
  induction n with
  | zero => intro act h; have : act = [] := List.length_eq_zero_iff.1 (by omega); subst this; simp [sr2h2qcfkfGrp]
  | succ n ih =>
    intro act hlen hs
    cases act with
    | nil => simp [sr2h2qcfkfGrp]
    | cons x t =>
      have hxt : ∀ y ∈ t, x.1 ≤ y.1 := fun y hy => List.rel_of_pairwise_cons hs hy
      obtain ⟨h1, h2, -⟩ := sr2h2qcfkf_split x.1 t hs.of_cons hxt
      set tw := t.takeWhile (fun y => y.1 = x.1) with htw
      set dw := t.dropWhile (fun y => y.1 = x.1) with hdw
      have hsplit : t = tw ++ dw := (List.takeWhile_append_dropWhile).symm
      have hdwlen : dw.length ≤ n := by
        have : dw.length ≤ t.length := List.length_dropWhile_le (fun y : ℕ × ℕ => decide (y.1 = x.1)) t
        simp only [List.length_cons] at hlen; omega
      have hdws : dw.Pairwise (fun a c => a.1 ≤ c.1) := by
        have : t.Pairwise (fun a c => a.1 ≤ c.1) := hs.of_cons
        rw [hsplit] at this
        exact (List.pairwise_append.1 this).2.1
      rw [sr2h2qcfkfGrp, ih dw hdwlen hdws]
      -- blocks of x :: t
      have hD : ((x :: t).map Prod.fst).dedup = x.1 :: (dw.map Prod.fst).dedup := by
        refine List.Pairwise.eq_of_mem_iff (r := (· < ·))
          (sr2h2qcfkf_dedup_lt _ (List.pairwise_map.2 hs)) ?_ ?_
        · refine List.pairwise_cons.2 ⟨?_, sr2h2qcfkf_dedup_lt _ (List.pairwise_map.2 hdws)⟩
          intro a ha
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 ha)
          exact h2 y hy
        · intro a
          rw [List.mem_dedup, List.mem_cons, List.mem_dedup]
          simp only [List.map_cons, List.mem_cons, List.mem_map]
          constructor
          · rintro (rfl | ⟨y, hy, rfl⟩)
            · exact Or.inl rfl
            · rw [hsplit] at hy
              rcases List.mem_append.1 hy with hy | hy
              · exact Or.inl (h1 y hy)
              · exact Or.inr ⟨y, hy, rfl⟩
          · rintro (rfl | ⟨y, hy, rfl⟩)
            · exact Or.inl rfl
            · exact Or.inr ⟨y, by
              have := List.mem_append_right tw hy; rwa [← hsplit] at this, rfl⟩
      have hftw : t.filter (fun y => y.1 = x.1) = tw := by
        conv_lhs => rw [hsplit]
        rw [List.filter_append, List.filter_eq_self.2 (fun y hy => by simp [h1 y hy]),
          List.filter_eq_nil_iff.2 (fun y hy => by have := h2 y hy; simp; omega)]
        simp
      rw [hD, List.flatMap_cons]
      congr 1
      · congr 1
        rw [List.filter_cons_of_pos (by simp), hftw]
      · refine List.flatMap_congr fun v hv => ?_
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 hv)
        have hy2 := h2 y hy
        have hne : ¬ (x.1 = y.1) := by omega
        rw [List.filter_cons_of_neg (by simpa using hne)]
        have hz : tw.filter (fun z => z.1 = y.1) = [] :=
          List.filter_eq_nil_iff.2 (fun z hz => by have := h1 z hz; simp; omega)
        conv_rhs => rw [hsplit]
        rw [List.filter_append, hz, List.nil_append]


theorem sr2h2qcfkf_foldl_filter (cap : ℕ) (st : Sr2h2qcfkfS) : ∀ ls : List (ℕ × ℕ),
    ls.foldl (sr2h2qcfkfStep cap) st = (ls.filter fun y => 0 < y.2).foldl (sr2h2qcfkfStep cap) st
  | [] => rfl
  | y :: t => by
    by_cases h : y.2 = 0
    · rw [List.foldl_cons, List.filter_cons_of_neg (by simp [h])]
      have : sr2h2qcfkfStep cap st y = st := by unfold sr2h2qcfkfStep; rw [if_pos h]
      rw [this]; exact sr2h2qcfkf_foldl_filter cap st t
    · rw [List.foldl_cons, List.filter_cons_of_pos (by simp; omega), List.foldl_cons]
      exact sr2h2qcfkf_foldl_filter cap _ t

theorem sr2h2qcfkf_run_map {α : Type*} (m : α → ℕ) (f : α → ℕ × ℕ) (hf : ∀ x, (f x).2 = m x)
    (cap : ℕ) : ∀ (l : List α) (acc c : ℕ),
    sr2h2qcfkRun m cap acc c l = sr2h2qcfkRun Prod.snd cap acc c (l.map f)
  | [], _, _ => rfl
  | x :: t, acc, c => by
    simp only [sr2h2qcfkRun, List.map_cons, hf]
    split_ifs
    · exact sr2h2qcfkf_run_map m f hf cap t _ _
    · rw [sr2h2qcfkf_run_map m f hf cap t]

theorem sr2h2qcfkf_flatMap_filter (B : List ℕ) (F : ℕ → List ℕ) : ∀ K : List ℕ,
    K.flatMap (fun v => if v ∈ B then F v else []) = (K.filter fun v => decide (v ∈ B)).flatMap F
  | [] => rfl
  | v :: K => by
    by_cases h : v ∈ B
    · simp [List.flatMap_cons, h, sr2h2qcfkf_flatMap_filter B F K]
    · simp [List.flatMap_cons, h, sr2h2qcfkf_flatMap_filter B F K]

/-- **The walk's output is the per-block counts** (`sr2h2qcfkCounts` flattened over the blocks).
`ls` are the layers in row order, `bk` the block, `m` the mass (`0` for inactive layers). -/
theorem sr2h2qcfkf_cs {α : Type*} (ls : List α) (bk m : α → ℕ) (cap : ℕ)
    (hs : (ls.map bk).Pairwise (· ≤ ·)) :
    sr2h2qcfkfFold cap (ls.map fun x => (bk x, m x)) =
      (ls.map bk).dedup.flatMap fun v =>
        if ls.filter (fun x => decide (bk x = v ∧ 0 < m x)) = [] then []
        else sr2h2qcfkRun m cap 0 0 (ls.filter fun x => decide (bk x = v ∧ 0 < m x)) := by
  set f : α → ℕ × ℕ := fun x => (bk x, m x) with hf
  set ls1 := ls.filter (fun x => 0 < m x) with hls1
  have hact : (ls.map f).filter (fun y => 0 < y.2) = ls1.map f := by
    rw [List.filter_map]; rfl
  have hB : ((ls1.map f).map Prod.fst) = ls1.map bk := by
    simp [List.map_map, Function.comp_def, hf]
  have hs1 : (ls1.map bk).Pairwise (· ≤ ·) :=
    hs.sublist ((List.filter_sublist).map bk)
  have hsa : (ls1.map f).Pairwise (fun a c => a.1 ≤ c.1) := by
    have : (ls1.map f).map Prod.fst = ls1.map bk := hB
    exact List.pairwise_map.2 (by
      have h2 := hs1; rw [List.pairwise_map] at h2
      exact List.pairwise_map.1 (by rw [List.pairwise_map]; exact h2))
  have hpos : ∀ y ∈ ls1.map f, 0 < y.2 := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    simpa [hls1] using (List.mem_filter.1 hx).2
  have hmain := sr2h2qcfkf_main cap (ls1.map f) ⟨[], 0, 0, 0⟩ hpos hsa (Or.inl rfl)
  unfold sr2h2qcfkfFold
  rw [sr2h2qcfkf_foldl_filter, hact]
  have hcl : (let st := (ls1.map f).foldl (sr2h2qcfkfStep cap) ⟨[], 0, 0, 0⟩;
      st.out ++ if st.cur = 0 then [] else [st.c]) = sr2h2qcfkfGrp cap (ls1.map f) := by
    simpa [sr2h2qcfkfClose] using hmain
  rw [hcl, sr2h2qcfkf_grp_eq cap _ (ls1.map f) le_rfl hsa, hB]
  have hg : ∀ v, (if ls.filter (fun x => decide (bk x = v ∧ 0 < m x)) = [] then []
        else sr2h2qcfkRun m cap 0 0 (ls.filter fun x => decide (bk x = v ∧ 0 < m x))) =
      if v ∈ ls1.map bk then
        sr2h2qcfkRun Prod.snd cap 0 0 ((ls1.map f).filter fun y => y.1 = v) else [] := by
    intro v
    have e1 : ls.filter (fun x => decide (bk x = v ∧ 0 < m x)) = ls1.filter (fun x => bk x = v) := by
      rw [hls1, List.filter_filter]
      refine List.filter_congr fun x _ => ?_
      by_cases h1 : bk x = v <;> by_cases h2 : 0 < m x <;> simp [h1, h2]
    have e2 : (ls1.map f).filter (fun y => y.1 = v) = (ls1.filter (fun x => bk x = v)).map f := by
      rw [List.filter_map]; rfl
    rw [e1, e2, sr2h2qcfkf_run_map m f (fun x => rfl) cap]
    by_cases hv : v ∈ ls1.map bk
    · rw [if_pos hv, if_neg]
      intro h0
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
      have : x ∈ ls1.filter (fun y => bk y = bk x) := List.mem_filter.2 ⟨hx, by simp⟩
      rw [h0] at this; exact absurd this (by simp)
    · rw [if_neg hv, if_pos]
      rw [List.filter_eq_nil_iff]
      intro x hx hb
      exact hv (List.mem_map.2 ⟨x, hx, by simpa using hb⟩)
  rw [List.flatMap_congr (fun v _ => hg v)]
  have hflt : ((ls.map bk).dedup.filter fun v => decide (v ∈ ls1.map bk)) = (ls1.map bk).dedup := by
    refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) ?_ (sr2h2qcfkf_dedup_lt _ hs1) ?_
    · exact (sr2h2qcfkf_dedup_lt _ hs).filter _
    · intro a
      rw [List.mem_filter, List.mem_dedup, List.mem_dedup]
      constructor
      · rintro ⟨-, h⟩; simpa using h
      · intro h
        refine ⟨?_, by simpa using h⟩
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
        exact List.mem_map.2 ⟨x, (List.mem_filter.1 hx).1, rfl⟩
  rw [sr2h2qcfkf_flatMap_filter, hflt]


theorem sr2h2qcfkf_sum_pos {α : Type*} (l : List α) (g : α → ℕ) :
    0 < (l.map g).sum ↔ ∃ x ∈ l, 0 < g x := by
  induction l with
  | nil => simp
  | cons x t ih => simp only [List.map_cons, List.sum_cons, List.mem_cons, exists_eq_or_imp, ← ih]; omega

section Geo

variable (E : Sr2PlanEnv) {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub)
  (lab : Sr2lvtLab E.x.n E.x.n nSub)

/-- **Active = positive mass.** -/
theorem sr2h2qcfkf_active_iff (τ c : ℕ)
    (x : (Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub)) :
    ((sr2hp2cColCh E sub Fr lab τ c).any fun j => sr2hpcEn E sub x.2 j) = true ↔
      0 < sr2hp2cMass E sub Fr lab τ c x := by
  unfold sr2hp2cMass
  rw [sr2h2qcfkf_sum_pos, List.any_eq_true]
  constructor
  · rintro ⟨j, hj, hen⟩
    unfold sr2hpcEn at hen
    rw [decide_eq_true_iff] at hen
    exact ⟨j, List.mem_filter.2 ⟨hj, by simp [hen.1]⟩, Finset.card_pos.2 hen.2⟩
  · rintro ⟨j, hj, hpos⟩
    obtain ⟨hj1, hj2⟩ := List.mem_filter.1 hj
    refine ⟨j, hj1, ?_⟩
    unfold sr2hpcEn
    rw [decide_eq_true_iff]
    exact ⟨by simpa using hj2, Finset.card_pos.1 hpos⟩

/-- The layers of a block, with the activity test as positive mass. -/
theorem sr2h2qcfkf_lays_eq (τ c : ℕ) (v : Fin E.x.n) :
    sr2hp2cLays E sub Fr lab τ c v = (sr2hpcRows E sub Fr lab τ).filter fun x =>
      decide (x.1.1.val = v.val ∧ 0 < sr2hp2cMass E sub Fr lab τ c x) := by
  unfold sr2hp2cLays
  refine List.filter_congr fun x _ => ?_
  have := sr2h2qcfkf_active_iff E sub Fr lab τ c x
  by_cases h1 : x.1.1 = v
  · have h1' : x.1.1.val = v.val := by rw [h1]
    by_cases h2 : 0 < sr2hp2cMass E sub Fr lab τ c x
    · simp [h1, h2, this.2 h2]
    · have : ¬ ((sr2hp2cColCh E sub Fr lab τ c).any fun j => sr2hpcEn E sub x.2 j) = true :=
        fun h => h2 (this.1 h)
      simp [h1, h2, this]
  · have : ¬ x.1.1.val = v.val := fun h => h1 (Fin.ext h)
    simp [h1, this]

/-- **`sr2h2qcfkCs` is the fold of the walk** over the layers of the tuple in row order. -/
theorem sr2h2qcfkf_cs_geo (τ c : ℕ)
    (hs : ((sr2hpcRows E sub Fr lab τ).map fun x => x.1.1.val).Pairwise (· ≤ ·)) :
    sr2h2qcfkCs E sub Fr lab τ c =
      sr2h2qcfkfFold (sr2hp2cCap E (sr2hpcParT E lab τ))
        ((sr2hpcRows E sub Fr lab τ).map fun x =>
          (x.1.1.val, sr2hp2cMass E sub Fr lab τ c x)) := by
  rw [sr2h2qcfkf_cs _ (fun x => x.1.1.val) (sr2hp2cMass E sub Fr lab τ c) _ hs]
  unfold sr2h2qcfkCs sr2hp2cBlocks
  have hd : ((sr2hpcRows E sub Fr lab τ).map fun x => x.1.1.val).dedup =
      (((sr2hpcRows E sub Fr lab τ).map fun x => x.1.1).dedup).map Fin.val := by
    rw [← List.dedup_map_of_injective Fin.val_injective, List.map_map]
    rfl
  rw [hd, List.flatMap_map]
  refine List.flatMap_congr fun v _ => ?_
  unfold sr2h2qcfkCounts
  rw [sr2h2qcfkf_lays_eq]

end Geo

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# Hub planner core, stage F, part K: the layer list (`ModSr2Hub2PlanQCoreFRamKLays`)

Prefix `sr2h2qcfkl2`. `sr2h2qcfkLays τ c` (the layers of all packed rows of `(τ, c)`, in order) is the
list of the rows of `τ` of positive mass on `c` (`sr2h2qcfkl2_lays_eq`), needs the block ids of the
rows sorted. The mass chunks of a block concatenate to the block's layers (tags are nondecreasing).
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2h2qcfkl2_tags_sorted {α : Type*} (m : α → ℕ) (cap : ℕ) :
    ∀ (l : List α) (acc : ℕ), ((sr2hp2cTagM m cap l acc).map Prod.snd).Pairwise (· ≤ ·)
  | [], _ => by simp [sr2hp2cTagM]
  | x :: t, acc => by
    simp only [sr2hp2cTagM, List.map_cons, List.pairwise_cons]
    refine ⟨fun b hb => ?_, sr2h2qcfkl2_tags_sorted m cap t (acc + m x)⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hb
    have := sr2h2qcfk_tag_ge m cap t (acc + m x) y hy
    exact le_trans (Nat.div_le_div_right (Nat.le_add_right _ _)) this

theorem sr2h2qcfkl2_tags_le {α : Type*} (m : α → ℕ) (cap : ℕ) :
    ∀ (l : List α) (acc : ℕ), ∀ y ∈ sr2hp2cTagM m cap l acc, y.2 ≤ (acc + (l.map m).sum) / cap
  | [], _ => by simp [sr2hp2cTagM]
  | x :: t, acc => by
    intro y hy
    simp only [sr2hp2cTagM, List.mem_cons] at hy
    simp only [List.map_cons, List.sum_cons]
    rcases hy with rfl | hy
    · exact Nat.div_le_div_right (by omega)
    · have := sr2h2qcfkl2_tags_le m cap t (acc + m x) y hy
      rwa [show acc + (m x + (t.map m).sum) = acc + m x + (t.map m).sum by omega]

/-- Sorted tags: the elements below `K` then those equal to `K` are those below `K + 1`. -/
theorem sr2h2qcfkl2_split {α : Type*} : ∀ (T : List (α × ℕ)) (K : ℕ),
    (T.map Prod.snd).Pairwise (· ≤ ·) →
    (T.filter fun y => decide (y.2 < K)).map Prod.fst ++ (T.filter fun y => decide (y.2 = K)).map Prod.fst =
      (T.filter fun y => decide (y.2 < K + 1)).map Prod.fst
  | [], _, _ => by simp
  | y :: t, K, hs => by
    have hs' : (t.map Prod.snd).Pairwise (· ≤ ·) := (List.pairwise_cons.1 hs).2
    have hge : ∀ z ∈ t, y.2 ≤ z.2 := fun z hz =>
      (List.pairwise_cons.1 hs).1 _ (List.mem_map.2 ⟨z, hz, rfl⟩)
    have ih := sr2h2qcfkl2_split t K hs'
    by_cases h1 : y.2 < K
    · have h1a : ¬ y.2 = K := by omega
      have h1b : y.2 < K + 1 := by omega
      have h1c : y.2 ≤ K := by omega
      simp [List.filter_cons, h1, h1a, h1b, h1c, ih]
    · by_cases h2 : y.2 = K
      · have e1 : t.filter (fun z => decide (z.2 < K)) = [] := by
          rw [List.filter_eq_nil_iff]; intro z hz; have := hge z hz; simp; omega
        have e2 : t.filter (fun z => decide (z.2 = K)) = t.filter (fun z => decide (z.2 < K + 1)) :=
          List.filter_congr fun z hz => by have := hge z hz; simp; omega
        have h2b : y.2 < K + 1 := by omega
        simp [List.filter_cons, h1, h2, h2b, e1, e2]
      · have e1 : t.filter (fun z => decide (z.2 < K)) = [] := by
          rw [List.filter_eq_nil_iff]; intro z hz; have := hge z hz; simp; omega
        have e2 : t.filter (fun z => decide (z.2 = K)) = [] := by
          rw [List.filter_eq_nil_iff]; intro z hz; have := hge z hz; simp; omega
        have e3 : t.filter (fun z => decide (z.2 < K + 1)) = [] := by
          rw [List.filter_eq_nil_iff]; intro z hz; have := hge z hz; simp; omega
        have h3 : ¬ y.2 < K + 1 := by omega
        have h3' : ¬ y.2 ≤ K := by omega
        simp [List.filter_cons, h1, h2, h3, h3', e1, e2, e3]
        intro a b hab
        have := hge (a, b) hab
        simp only at this
        omega

theorem sr2h2qcfkl2_chunks {α : Type*} (T : List (α × ℕ)) (hs : (T.map Prod.snd).Pairwise (· ≤ ·)) :
    ∀ K : ℕ, (List.range K).flatMap (fun cl => (T.filter fun y => decide (y.2 = cl)).map Prod.fst) =
      (T.filter fun y => decide (y.2 < K)).map Prod.fst
  | 0 => by simp
  | K + 1 => by
    rw [List.range_succ, List.flatMap_append, sr2h2qcfkl2_chunks T hs K, List.flatMap_singleton,
      sr2h2qcfkl2_split T K hs]

/-- Splitting the tail of a sorted list at the first change of key. -/
theorem sr2h2qcfkl2_split_key {α : Type*} (bk : α → ℕ) (b : ℕ) : ∀ t : List α,
    t.Pairwise (fun a c => bk a ≤ bk c) → (∀ y ∈ t, b ≤ bk y) →
    (∀ y ∈ t.takeWhile (fun y => bk y = b), bk y = b) ∧
    (∀ y ∈ t.dropWhile (fun y => bk y = b), b < bk y) := by
  intro t
  induction t with
  | nil => intros; simp
  | cons y t' ih =>
    intro hs hb
    have hs' := hs.of_cons
    have hb' : ∀ z ∈ t', b ≤ bk z := fun z hz => hb z (List.mem_cons_of_mem _ hz)
    by_cases hy : bk y = b
    · obtain ⟨h1, h2⟩ := ih hs' hb'
      simp only [List.takeWhile_cons, List.dropWhile_cons, hy, decide_true, if_true]
      refine ⟨?_, h2⟩
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hy
      · exact h1 z hz
    · have hy' : b < bk y := lt_of_le_of_ne (hb y List.mem_cons_self) (Ne.symm hy)
      simp only [List.takeWhile_cons, List.dropWhile_cons, hy, decide_false]
      simp only [Bool.false_eq_true, if_false, List.not_mem_nil]
      refine ⟨by simp, ?_⟩
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hy'
      · exact lt_of_lt_of_le hy' (List.rel_of_pairwise_cons hs hz)

/-- **Blocks of a sorted list**: running over the distinct keys and filtering gives the filter. -/
theorem sr2h2qcfkl2_flat_dedup {α : Type*} (bk : α → ℕ) (q : α → Bool) : ∀ (n : ℕ) (ls : List α),
    ls.length ≤ n → ls.Pairwise (fun a c => bk a ≤ bk c) →
    (ls.map bk).dedup.flatMap (fun v => ls.filter fun x => decide (bk x = v) && q x) = ls.filter q := by
  intro n
  induction n with
  | zero => intro ls h; have : ls = [] := List.length_eq_zero_iff.1 (by omega); subst this; simp
  | succ n ih =>
    intro ls hlen hs
    cases ls with
    | nil => simp
    | cons x t =>
      have hxt : ∀ y ∈ t, bk x ≤ bk y := fun y hy => List.rel_of_pairwise_cons hs hy
      obtain ⟨h1, h2⟩ := sr2h2qcfkl2_split_key bk (bk x) t hs.of_cons hxt
      set tw := t.takeWhile (fun y => bk y = bk x) with htw
      set dw := t.dropWhile (fun y => bk y = bk x) with hdw
      have hsplit : t = tw ++ dw := (List.takeWhile_append_dropWhile).symm
      have hdwlen : dw.length ≤ n := by
        have : dw.length ≤ t.length := List.length_dropWhile_le (fun y : α => decide (bk y = bk x)) t
        simp only [List.length_cons] at hlen; omega
      have hdws : dw.Pairwise (fun a c => bk a ≤ bk c) := by
        have : t.Pairwise (fun a c => bk a ≤ bk c) := hs.of_cons
        rw [hsplit] at this
        exact (List.pairwise_append.1 this).2.1
      have hsm : ((x :: t).map bk).Pairwise (· ≤ ·) := List.pairwise_map.2 hs
      have hD : ((x :: t).map bk).dedup = bk x :: (dw.map bk).dedup := by
        refine List.Pairwise.eq_of_mem_iff (r := (· < ·))
          (sr2h2qcfkf_dedup_lt _ hsm) ?_ ?_
        · refine List.pairwise_cons.2 ⟨?_, sr2h2qcfkf_dedup_lt _ (List.pairwise_map.2 hdws)⟩
          intro a ha
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 ha)
          exact h2 y hy
        · intro a
          rw [List.mem_dedup, List.mem_cons, List.mem_dedup]
          simp only [List.map_cons, List.mem_cons, List.mem_map]
          constructor
          · rintro (rfl | ⟨y, hy, rfl⟩)
            · exact Or.inl rfl
            · rw [hsplit] at hy
              rcases List.mem_append.1 hy with hy | hy
              · exact Or.inl (h1 y hy)
              · exact Or.inr ⟨y, hy, rfl⟩
          · rintro (rfl | ⟨y, hy, rfl⟩)
            · exact Or.inl rfl
            · exact Or.inr ⟨y, by
              have := List.mem_append_right tw hy; rwa [← hsplit] at this, rfl⟩
      have hftw : t.filter (fun y => decide (bk y = bk x) && q y) = tw.filter q := by
        conv_lhs => rw [hsplit]
        rw [List.filter_append]
        have e1 : tw.filter (fun y => decide (bk y = bk x) && q y) = tw.filter q :=
          List.filter_congr fun y hy => by simp [h1 y hy]
        have e2 : dw.filter (fun y => decide (bk y = bk x) && q y) = [] :=
          List.filter_eq_nil_iff.2 (fun y hy => by have := h2 y hy; simp; omega)
        rw [e1, e2, List.append_nil]
      have hih := ih dw hdwlen hdws
      rw [hD, List.flatMap_cons]
      have hrest : (dw.map bk).dedup.flatMap (fun v => (x :: t).filter fun y => decide (bk y = v) && q y) =
          dw.filter q := by
        rw [← hih]
        refine List.flatMap_congr fun v hv => ?_
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 hv)
        have hy2 := h2 y hy
        have hne : ¬ (bk x = bk y) := by omega
        rw [List.filter_cons_of_neg (by simp [hne])]
        have hz : tw.filter (fun z => decide (bk z = bk y) && q z) = [] :=
          List.filter_eq_nil_iff.2 (fun z hz => by have := h1 z hz; simp; omega)
        conv_lhs => rw [hsplit]
        rw [List.filter_append, hz, List.nil_append]
      rw [hrest]
      by_cases hq : q x = true
      · rw [List.filter_cons_of_pos (by simp [hq]), List.filter_cons_of_pos hq, hftw]
        conv_rhs => rw [hsplit, List.filter_append]
        simp
      · rw [List.filter_cons_of_neg (by simp [hq]), List.filter_cons_of_neg hq, hftw]
        conv_rhs => rw [hsplit, List.filter_append]

theorem sr2h2qcfkl2_tag_fst {α : Type*} (m : α → ℕ) (cap : ℕ) :
    ∀ (l : List α) (acc : ℕ), (sr2hp2cTagM m cap l acc).map Prod.fst = l
  | [], _ => rfl
  | x :: t, acc => by simp [sr2hp2cTagM, sr2h2qcfkl2_tag_fst m cap t (acc + m x)]

/-- The mass chunks of a list concatenate to the list. -/
theorem sr2h2qcfkl2_mch_concat {α : Type*} (m : α → ℕ) (cap : ℕ) (l : List α) (hl : l ≠ []) :
    (List.range ((l.map m).sum / cap + 1)).flatMap (sr2hp2cMCh m cap l) = l := by
  unfold sr2hp2cMCh
  rw [sr2h2qcfkl2_chunks _ (sr2h2qcfkl2_tags_sorted m cap l 0)]
  conv_rhs => rw [← sr2h2qcfkl2_tag_fst m cap l 0]
  congr 1
  rw [List.filter_eq_self]
  intro y hy
  have := sr2h2qcfkl2_tags_le m cap l 0 y hy
  simp only [zero_add] at this
  simp only [decide_eq_true_eq]; omega

section Geo

variable (E : Sr2PlanEnv) {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub)
  (lab : Sr2lvtLab E.x.n E.x.n nSub)

theorem sr2h2qcfkl2_block_concat (τ c : ℕ) (v : Fin E.x.n) :
    ((List.range (sr2hp2cNRP E sub Fr lab τ c v)).map fun cl =>
        (v, sr2hp2cLayCh E sub Fr lab τ c v cl)).flatMap (fun r => r.2) =
      sr2hp2cLays E sub Fr lab τ c v := by
  rw [List.flatMap_map]
  unfold sr2hp2cNRP sr2hp2cLayCh
  by_cases h : sr2hp2cLays E sub Fr lab τ c v = []
  · simp [h]
  · rw [if_neg h]
    have := sr2h2qcfkl2_mch_concat (sr2hp2cMass E sub Fr lab τ c)
      (sr2hp2cCap E (sr2hpcParT E lab τ)) _ h
    unfold sr2hp2cMassV
    exact this

/-- The layers of all packed rows are the layers of the blocks, in block order. -/
theorem sr2h2qcfkl2_lays_blocks (τ c : ℕ) :
    sr2h2qcfkLays E sub Fr lab τ c =
      (sr2hp2cBlocks E sub Fr lab τ).flatMap (sr2hp2cLays E sub Fr lab τ c) := by
  unfold sr2h2qcfkLays sr2hp2cRowPcs
  rw [List.flatMap_assoc]
  exact List.flatMap_congr fun v _ => sr2h2qcfkl2_block_concat E sub Fr lab τ c v

/-- **The layers of the packed rows are the rows of positive mass**, in row order. -/
theorem sr2h2qcfkl2_lays_eq (τ c : ℕ)
    (hs : ((sr2hpcRows E sub Fr lab τ).map fun x => x.1.1.val).Pairwise (· ≤ ·)) :
    sr2h2qcfkLays E sub Fr lab τ c =
      (sr2hpcRows E sub Fr lab τ).filter fun x => decide (0 < sr2hp2cMass E sub Fr lab τ c x) := by
  rw [sr2h2qcfkl2_lays_blocks]
  have hs' : (sr2hpcRows E sub Fr lab τ).Pairwise (fun a c => a.1.1.val ≤ c.1.1.val) :=
    List.pairwise_map.1 hs
  have hd : ((sr2hpcRows E sub Fr lab τ).map fun x => x.1.1.val).dedup =
      (((sr2hpcRows E sub Fr lab τ).map fun x => x.1.1).dedup).map Fin.val := by
    rw [← List.dedup_map_of_injective Fin.val_injective, List.map_map]
    rfl
  have key := sr2h2qcfkl2_flat_dedup (fun x : (Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub) =>
    x.1.1.val) (fun x => decide (0 < sr2hp2cMass E sub Fr lab τ c x)) _ _ le_rfl hs'
  rw [hd, List.flatMap_map] at key
  unfold sr2hp2cBlocks
  rw [← key]
  refine List.flatMap_congr fun v _ => ?_
  rw [sr2h2qcfkf_lays_eq]
  refine List.filter_congr fun x _ => ?_
  simp [Fin.val_inj]

end Geo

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


/-!
# Part C time obligations, column cover (`ModSr2Hub2PlanQCoreFRamZCGeo`)

Prefix `sr2h2qcfzc`. The column emit cost `Σ_x g_x` (`g_x` = number of enabled names of row `x`) is covered by
the piece masses: `sr2h2qcfzc_cols_cover` : `Σ_{x ∈ rows τ} g_x ≤ Σ_{c < K} Σ_{cr} PM(τ, cr, 2c)`
(`PM = sr2h2lkPM`, which equals `pcNPre` of the piece, `sr2h2lp_nPre_PM`).
NOTE: the covering is by *mass* (`pcNPre`, installed donor records), not by `R·J`: pieces have packed rows
(mass chunks of layers), so `Σ_pc R·J` does not count layers.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Cov

variable (E : Sr2PlanEnv) {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub)
  (lab : Sr2lvtLab E.x.n E.x.n nSub)

/-- The enabled-name count of a layer. -/
noncomputable def sr2h2qcfzcG (x : (Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub)) : ℕ :=
  (Finset.univ.filter fun j : Fin E.x.n => sr2hpcEn E sub x.2 j = true).card

/-- Piece masses of one column-chunk half: the layer masses of the tuple's rows on the chunk. -/
theorem sr2h2qcfzc_pm_chunk (τ cc : ℕ) :
    ∑ cr ∈ range (sr2hpcNCh (sr2hp2cRowPcs E sub Fr lab τ (cc / 2)) (sr2hpcBR (sr2hpcParT E lab τ))),
        sr2h2lkPM E sub Fr lab τ cr cc =
      ((sr2hpcRows E sub Fr lab τ).map (sr2hp2cMass E sub Fr lab τ (cc / 2))).sum := by
  have h1 : ∑ cr ∈ range (sr2hpcNCh (sr2hp2cRowPcs E sub Fr lab τ (cc / 2))
      (sr2hpcBR (sr2hpcParT E lab τ))), sr2h2lkPM E sub Fr lab τ cr cc =
      ((sr2hp2cRowPcs E sub Fr lab τ (cc / 2)).map fun r =>
        (r.2.map (sr2hp2cMass E sub Fr lab τ (cc / 2))).sum).sum := by
    unfold sr2h2lkPM sr2hp2cRowsK
    rw [sr2h2mn_chunk_sum _ _ (sr2hpc_BR_pos _)]
  rw [h1, ← sr2h2mn_massV_sum]
  have h2 : ((sr2hp2cRowPcs E sub Fr lab τ (cc / 2)).map fun r =>
        (r.2.map (sr2hp2cMass E sub Fr lab τ (cc / 2))).sum).sum =
      (((sr2hp2cRowPcs E sub Fr lab τ (cc / 2)).flatMap fun r => r.2).map
        (sr2hp2cMass E sub Fr lab τ (cc / 2))).sum := by
    rw [sr2h2lk_flatMap_sum]
  rw [h2]
  have h3 := sr2h2qcfkl2_lays_blocks E sub Fr lab τ (cc / 2)
  unfold sr2h2qcfkLays at h3
  rw [h3, sr2h2lk_flatMap_sum]
  rfl

/-- The mass of a layer over all column chunks is at least its enabled-name count. -/
theorem sr2h2qcfzc_mass_chunks (τ : ℕ) {x : (Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub)}
    (hx : x ∈ sr2hpcRows E sub Fr lab τ) :
    sr2h2qcfzcG E sub x ≤
      ∑ c ∈ range (sr2hpcNCh (sr2hpcCols E sub Fr lab τ) (sr2hpcBC (sr2hpcParT E lab τ))),
        sr2hp2cMass E sub Fr lab τ c x := by
  simp_rw [sr2h2mn_mass_eq]
  unfold sr2hp2cColCh
  rw [sr2h2mn_chunk_sum _ _ (sr2hpc_BC_pos _), ← List.sum_toFinset _ (sr2hpc_cols_nodup E sub Fr lab τ)]
  unfold sr2h2qcfzcG
  calc (Finset.univ.filter fun j : Fin E.x.n => sr2hpcEn E sub x.2 j = true).card
      = ∑ j ∈ Finset.univ.filter (fun j : Fin E.x.n => sr2hpcEn E sub x.2 j = true), 1 := by simp
    _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin E.x.n => sr2hpcEn E sub x.2 j = true),
          (if sub j = x.2.2 then ((rootInstOfListInst E.x E.w).L x.2.1 j).card else 0) := by
        apply Finset.sum_le_sum
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, sr2hpcEn, decide_eq_true_eq] at hj
        rw [if_pos hj.1]
        exact Finset.card_pos.2 hj.2
    _ ≤ ∑ j ∈ (sr2hpcCols E sub Fr lab τ).toFinset,
          (if sub j = x.2.2 then ((rootInstOfListInst E.x E.w).L x.2.1 j).card else 0) := by
        have hsub : (Finset.univ.filter fun j : Fin E.x.n => sr2hpcEn E sub x.2 j = true) ⊆
            (sr2hpcCols E sub Fr lab τ).toFinset := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          simp only [List.mem_toFinset, sr2hpcCols, List.mem_filter, List.mem_finRange, true_and,
            List.any_eq_true, decide_eq_true_eq]
          exact ⟨x, hx, hj⟩
        exact Finset.sum_le_sum_of_subset hsub

theorem sr2h2qcfzc_sum_two (K : ℕ) (F : ℕ → ℕ) :
    ∑ c ∈ range K, F (2 * c) ≤ ∑ cc ∈ range (2 * K), F cc := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, show 2 * (K + 1) = 2 * K + 1 + 1 by ring, sum_range_succ, sum_range_succ]
    have : 2 * K = 2 * K := rfl
    omega

/-- **Column cover**: the enabled names of the rows of `τ`, summed, are at most the piece masses of
`τ` (over all `2K` column-chunk halves and row chunks). -/
theorem sr2h2qcfzc_cols_cover (τ : ℕ) :
    ((sr2hpcRows E sub Fr lab τ).map (sr2h2qcfzcG E sub)).sum ≤
      ∑ cc ∈ range (2 * sr2hpcNCh (sr2hpcCols E sub Fr lab τ) (sr2hpcBC (sr2hpcParT E lab τ))),
        ∑ cr ∈ range (sr2hpcNCh (sr2hp2cRowPcs E sub Fr lab τ (cc / 2))
          (sr2hpcBR (sr2hpcParT E lab τ))), sr2h2lkPM E sub Fr lab τ cr cc := by
  set K := sr2hpcNCh (sr2hpcCols E sub Fr lab τ) (sr2hpcBC (sr2hpcParT E lab τ))
  have h1 : ((sr2hpcRows E sub Fr lab τ).map (sr2h2qcfzcG E sub)).sum ≤
      ((sr2hpcRows E sub Fr lab τ).map fun x =>
        ∑ c ∈ range K, sr2hp2cMass E sub Fr lab τ c x).sum :=
    List.sum_le_sum fun x hx => sr2h2qcfzc_mass_chunks E sub Fr lab τ hx
  rw [← sr2h2mn_sum_comm] at h1
  refine h1.trans ?_
  refine le_trans (le_of_eq (sum_congr rfl fun c _ => ?_)) (sr2h2qcfzc_sum_two K fun cc =>
    ∑ cr ∈ range (sr2hpcNCh (sr2hp2cRowPcs E sub Fr lab τ (cc / 2))
      (sr2hpcBR (sr2hpcParT E lab τ))), sr2h2lkPM E sub Fr lab τ cr cc)
  rw [sr2h2qcfzc_pm_chunk]
  simp

theorem sr2h2qcfzc_filterMap_ge {α β : Type*} (l : List α) (F : α → Option β) (g : β → ℕ) (H : α → ℕ)
    (h1 : ∀ a b, F a = some b → H a ≤ g b) (h0 : ∀ a, F a = none → H a = 0) :
    (l.map H).sum ≤ ((l.filterMap F).map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases hF : F a with
    | none => simp [List.filterMap_cons, hF, h0 a hF, ih]
    | some b => simp only [List.filterMap_cons, hF, List.map_cons, List.sum_cons]; have := h1 a b hF; omega

/-- A key without a tag bin has no layers, hence no mass. -/
theorem sr2h2qcfzc_pm_none (τ cr cc : ℕ) (h : sr2hp2cTag E sub Fr lab τ cr cc = none) :
    sr2h2lkPM E sub Fr lab τ cr cc = 0 := by
  unfold sr2hp2cTag at h
  have h2 : (sr2hp2cRowsK E sub Fr lab τ cr cc).flatMap (fun r => r.2) = [] := by
    simpa [List.head?_eq_none_iff] using h
  have h3 := sr2h2lk_flatMap_sum (sr2hp2cRowsK E sub Fr lab τ cr cc) (fun r => r.2)
    (sr2hp2cMass E sub Fr lab τ (cc / 2))
  rw [h2] at h3
  unfold sr2h2lkPM
  simpa using h3.symm

/-- **Keys, lower bound**: the sum over the actual keys covers the sum over all `(τ, cc, cr)`. -/
theorem sr2h2qcfzc_keys_ge :
    ∑ τ : Fin lab.nT, ∑ cc ∈ range (2 * sr2hpcNCh (sr2hpcCols E sub Fr lab τ.val)
        (sr2hpcBC (sr2hpcParT E lab τ.val))),
      ∑ cr ∈ range (sr2hpcNCh (sr2hp2cRowPcs E sub Fr lab τ.val (cc / 2))
        (sr2hpcBR (sr2hpcParT E lab τ.val))), sr2h2lkPM E sub Fr lab τ.val cr cc ≤
    ((sr2hp2cKeys E sub Fr lab).map fun k => sr2h2lkPM E sub Fr lab k.1.val k.2.2.1 k.2.2.2).sum := by
  unfold sr2hp2cKeys
  rw [sr2h2lk_flatMap_sum, ← Fin.sum_univ_def]
  refine sum_le_sum fun τ _ => ?_
  rw [sr2h2lk_flatMap_sum, sr2h2lk_range_sum]
  refine sum_le_sum fun cc _ => ?_
  rw [← sr2h2lk_range_sum]
  exact sr2h2qcfzc_filterMap_ge _ _ _ (fun cr => sr2h2lkPM E sub Fr lab τ.val cr cc)
    (fun cr b hb => by
      obtain ⟨b', -, rfl⟩ := Option.map_eq_some_iff.1 hb
      exact le_rfl)
    (fun cr hn => sr2h2qcfzc_pm_none E sub Fr lab _ _ _ (by
      by_contra hne
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hne
      simp [hb] at hn))

/-- **Total column cover**: over all tuples, the enabled-name counts of the rows are at most the sum
of the piece masses over the keys (`= Σ_pc pcNPre`, `sr2h2lp_nPre_PM`). -/
theorem sr2h2qcfzc_cols_total :
    ∑ τ : Fin lab.nT, ((sr2hpcRows E sub Fr lab τ.val).map (sr2h2qcfzcG E sub)).sum ≤
    ((sr2hp2cKeys E sub Fr lab).map fun k => sr2h2lkPM E sub Fr lab k.1.val k.2.2.1 k.2.2.2).sum :=
  le_trans (sum_le_sum fun τ _ => sr2h2qcfzc_cols_cover E sub Fr lab τ.val)
    (sr2h2qcfzc_keys_ge E sub Fr lab)

/-! ### Blocks: distinct `(τ, block)` pairs are at most the packed rows with layers -/

/-- A packed row carries layers. -/
def sr2h2qcfzcInd {α β : Type*} (r : α × List β) : ℕ := if r.2.isEmpty then 0 else 1

theorem sr2h2qcfzc_mch_zero {α : Type*} (m : α → ℕ) (cap : ℕ) (x : α) (t : List α) :
    x ∈ sr2hp2cMCh m cap (x :: t) 0 := by
  simp [sr2hp2cMCh, sr2hp2cTagM]

theorem sr2h2qcfzc_blk_one (τ c : ℕ) (v : Fin E.x.n) :
    (if (sr2hp2cLays E sub Fr lab τ c v).isEmpty then 0 else 1) ≤
      ((List.range (sr2hp2cNRP E sub Fr lab τ c v)).map fun cl =>
        sr2h2qcfzcInd (v, sr2hp2cLayCh E sub Fr lab τ c v cl)).sum := by
  by_cases h : sr2hp2cLays E sub Fr lab τ c v = []
  · simp [h]
  · obtain ⟨x, t, ht⟩ := List.exists_cons_of_ne_nil h
    have hN : sr2hp2cNRP E sub Fr lab τ c v =
        sr2hp2cMassV E sub Fr lab τ c v / sr2hp2cCap E (sr2hpcParT E lab τ) + 1 := by
      unfold sr2hp2cNRP; rw [if_neg h]
    rw [hN, List.range_succ_eq_map, List.map_cons, List.sum_cons]
    have : ¬ (sr2hp2cLayCh E sub Fr lab τ c v 0).isEmpty := by
      have hm : x ∈ sr2hp2cLayCh E sub Fr lab τ c v 0 := by
        unfold sr2hp2cLayCh; rw [ht]; exact sr2h2qcfzc_mch_zero _ _ _ _
      intro hh
      rw [List.isEmpty_iff] at hh
      rw [hh] at hm; simp at hm
    simp [sr2h2qcfzcInd, this, h]

theorem sr2h2qcfzc_blk_chunk (τ c : ℕ) :
    ((sr2hp2cBlocks E sub Fr lab τ).map fun v =>
        if (sr2hp2cLays E sub Fr lab τ c v).isEmpty then 0 else 1).sum ≤
      ((sr2hp2cRowPcs E sub Fr lab τ c).map sr2h2qcfzcInd).sum := by
  have : ((sr2hp2cRowPcs E sub Fr lab τ c).map sr2h2qcfzcInd).sum =
      ((sr2hp2cBlocks E sub Fr lab τ).map fun v =>
        ((List.range (sr2hp2cNRP E sub Fr lab τ c v)).map fun cl =>
          sr2h2qcfzcInd (v, sr2hp2cLayCh E sub Fr lab τ c v cl)).sum).sum := by
    unfold sr2hp2cRowPcs
    rw [sr2h2lk_flatMap_sum]
    simp only [List.map_map]
    rfl
  rw [this]
  exact sr2h2lk_list_le _ _ _ fun v _ => sr2h2qcfzc_blk_one E sub Fr lab τ c v

/-- Every block of a tuple has a layer active on some column chunk. -/
theorem sr2h2qcfzc_blk_active (τ : ℕ) {v : Fin E.x.n} (hv : v ∈ sr2hp2cBlocks E sub Fr lab τ) :
    ∃ c < sr2hpcNCh (sr2hpcCols E sub Fr lab τ) (sr2hpcBC (sr2hpcParT E lab τ)),
      sr2hp2cLays E sub Fr lab τ c v ≠ [] := by
  unfold sr2hp2cBlocks at hv
  rw [List.mem_dedup, List.mem_map] at hv
  obtain ⟨x, hx, rfl⟩ := hv
  obtain ⟨-, -, -, j, hj, -⟩ := (sr2hpc_mem_rows E sub Fr lab).1 hx
  have hjc : j ∈ sr2hpcCols E sub Fr lab τ := by
    simp only [sr2hpcCols, List.mem_filter, List.mem_finRange, true_and, List.any_eq_true,
      decide_eq_true_eq]
    exact ⟨x, hx, hj⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hjc
  obtain ⟨hm, hlt⟩ := sr2hpc_mem_ch (sr2hpc_BC_pos (sr2hpcParT E lab τ)) i hi
  refine ⟨i / sr2hpcBC (sr2hpcParT E lab τ), hlt, ?_⟩
  intro hemp
  have : x ∈ sr2hp2cLays E sub Fr lab τ (i / sr2hpcBC (sr2hpcParT E lab τ)) x.1.1 := by
    rw [sr2h2y_mem_lays]
    refine ⟨hx, rfl, (sr2hpcCols E sub Fr lab τ)[i], hm, ?_, ?_⟩
    · exact (by simpa [sr2hpcEn] using hj : _ ∧ _).1
    · exact (by simpa [sr2hpcEn] using hj : _ ∧ _).2
  rw [hemp] at this; simp at this

/-- **Blocks of a tuple**: at most the packed rows with layers, over all column chunks. -/
theorem sr2h2qcfzc_blocks_le (τ : ℕ) :
    (sr2hp2cBlocks E sub Fr lab τ).length ≤
      ∑ c ∈ range (sr2hpcNCh (sr2hpcCols E sub Fr lab τ) (sr2hpcBC (sr2hpcParT E lab τ))),
        ((sr2hp2cRowPcs E sub Fr lab τ c).map sr2h2qcfzcInd).sum := by
  have h1 : (sr2hp2cBlocks E sub Fr lab τ).length ≤
      ((sr2hp2cBlocks E sub Fr lab τ).map fun v =>
        ∑ c ∈ range (sr2hpcNCh (sr2hpcCols E sub Fr lab τ) (sr2hpcBC (sr2hpcParT E lab τ))),
          (if (sr2hp2cLays E sub Fr lab τ c v).isEmpty then 0 else 1)).sum := by
    have : (sr2hp2cBlocks E sub Fr lab τ).length = ((sr2hp2cBlocks E sub Fr lab τ).map fun _ => 1).sum := by
      simp
    rw [this]
    refine List.sum_le_sum fun v hv => ?_
    obtain ⟨c, hc, hne⟩ := sr2h2qcfzc_blk_active E sub Fr lab τ hv
    calc 1 ≤ (if (sr2hp2cLays E sub Fr lab τ c v).isEmpty then 0 else 1) := by simp [hne]
      _ ≤ _ := Finset.single_le_sum (f := fun c =>
        (if (sr2hp2cLays E sub Fr lab τ c v).isEmpty then 0 else 1)) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.2 hc)
  refine h1.trans ?_
  rw [← sr2h2mn_sum_comm]
  exact sum_le_sum fun c _ => sr2h2qcfzc_blk_chunk E sub Fr lab τ c

/-- Packed rows with layers in key `(τ, cr, cc)`. -/
noncomputable def sr2h2qcfzcInK (τ cr cc : ℕ) : ℕ :=
  ((sr2hp2cRowsK E sub Fr lab τ cr cc).map sr2h2qcfzcInd).sum

theorem sr2h2qcfzc_inK_le (τ cr cc : ℕ) :
    sr2h2qcfzcInK E sub Fr lab τ cr cc ≤ sr2hpcBR (sr2hpcParT E lab τ) := by
  unfold sr2h2qcfzcInK
  have h1 := List.sum_le_card_nsmul ((sr2hp2cRowsK E sub Fr lab τ cr cc).map sr2h2qcfzcInd) 1
    (by
      intro y hy
      obtain ⟨r, -, rfl⟩ := List.mem_map.1 hy
      unfold sr2h2qcfzcInd; split_ifs <;> omega)
  have h2 : (sr2hp2cRowsK E sub Fr lab τ cr cc).length ≤ sr2hpcBR (sr2hpcParT E lab τ) :=
    sr2hpc_ch_len _ _ _
  simp only [List.length_map, smul_eq_mul, mul_one] at h1
  omega

theorem sr2h2qcfzc_inK_none (τ cr cc : ℕ) (h : sr2hp2cTag E sub Fr lab τ cr cc = none) :
    sr2h2qcfzcInK E sub Fr lab τ cr cc = 0 := by
  unfold sr2hp2cTag at h
  have h2 : (sr2hp2cRowsK E sub Fr lab τ cr cc).flatMap (fun r => r.2) = [] := by
    simpa [List.head?_eq_none_iff] using h
  rw [List.flatMap_eq_nil_iff] at h2
  unfold sr2h2qcfzcInK
  apply List.sum_eq_zero
  intro y hy
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hy
  simp [sr2h2qcfzcInd, h2 r hr]

/-- **Blocks, total**: the distinct `(τ, block)` pairs are at most `Σ_pc bR` over the keys. -/
theorem sr2h2qcfzc_blocks_total :
    ∑ τ : Fin lab.nT, (sr2hp2cBlocks E sub Fr lab τ.val).length ≤
    ((sr2hp2cKeys E sub Fr lab).map fun k => sr2hpcBR (sr2hpcParT E lab k.1.val)).sum := by
  refine le_trans (b := ∑ τ : Fin lab.nT, ∑ cc ∈ range (2 * sr2hpcNCh (sr2hpcCols E sub Fr lab τ.val)
        (sr2hpcBC (sr2hpcParT E lab τ.val))),
      ∑ cr ∈ range (sr2hpcNCh (sr2hp2cRowPcs E sub Fr lab τ.val (cc / 2))
        (sr2hpcBR (sr2hpcParT E lab τ.val))), sr2h2qcfzcInK E sub Fr lab τ.val cr cc)
    (sum_le_sum fun τ _ => ?_) ?_
  · refine (sr2h2qcfzc_blocks_le E sub Fr lab τ.val).trans ?_
    refine le_trans (le_of_eq (sum_congr rfl fun c _ => ?_))
      (sr2h2qcfzc_sum_two _ fun cc => ∑ cr ∈ range (sr2hpcNCh (sr2hp2cRowPcs E sub Fr lab τ.val (cc / 2))
        (sr2hpcBR (sr2hpcParT E lab τ.val))), sr2h2qcfzcInK E sub Fr lab τ.val cr cc)
    unfold sr2h2qcfzcInK sr2hp2cRowsK
    rw [sr2h2mn_chunk_sum _ _ (sr2hpc_BR_pos _)]
    simp
  · unfold sr2hp2cKeys
    rw [sr2h2lk_flatMap_sum, ← Fin.sum_univ_def]
    refine sum_le_sum fun τ _ => ?_
    rw [sr2h2lk_flatMap_sum, sr2h2lk_range_sum]
    refine sum_le_sum fun cc _ => ?_
    rw [← sr2h2lk_range_sum]
    refine le_trans (le_of_eq (by rw [sr2h2lk_range_sum])) ?_
    exact sr2h2qcfzc_filterMap_ge _ _ _ (fun cr => sr2h2qcfzcInK E sub Fr lab τ.val cr cc)
      (fun cr b hb => by
        obtain ⟨b', -, rfl⟩ := Option.map_eq_some_iff.1 hb
        exact sr2h2qcfzc_inK_le E sub Fr lab _ _ _)
      (fun cr hn => sr2h2qcfzc_inK_none E sub Fr lab _ _ _ (by
        by_contra hne
        obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hne
        simp [hb] at hn))

end Cov

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Part C time obligations: the `bR` bill (`ModSr2Hub2PlanQCoreFRamZCLoc`)

Prefix `sr2h2qcfzc`. `sr2h2qcfzc_bR_free`: the same context as `sr2h2qcf_loc_free`, with the conclusion
`(n + q + 1) * Σ_pc bR(pc) ≤ (log₂ n + 1)^k * n^(bill + δ)` (the proof is that of `sr2h2qcf_loc_free`, with the
last real combination `sr2h2zc_fin` that drops the local-steps part). Used for the slab emit cost
`n · #{(τ, block)} ≤ n · Σ_pc bR`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

theorem sr2h2zc_fin {SbR Q Cl0 Cl1 An At0 At1 STD2 mDta ST K Nb Bq0 Bq1 : ℝ}
    (hbR : SbR ≤ An * STD2 + (At0 * Cl0 + At1 * Cl1) + mDta)
    (hbR0 : True)
    (hCl0 : Cl0 ≤ 28 * ST * Bq0) (hCl1 : Cl1 ≤ 28 * ST * Bq1)
    (ha : Q * (An * STD2) ≤ 158384 * K ^ 3 * Nb)
    (hb0 : Q * At0 * (28 * ST * Bq0) ≤ 3319680 * K ^ 3 * Nb)
    (hb1 : Q * At1 * (28 * ST * Bq1) ≤ 3319680 * K ^ 3 * Nb)
    (hc : Q * mDta ≤ 1216 * K * Nb)
    (hQ : 0 ≤ Q) (hAt0 : 0 ≤ At0) (hAt1 : 0 ≤ At1) (hK : 1 ≤ K) (hNb : 0 ≤ Nb) :
    Q * SbR ≤ 2 ^ 55 * K ^ 3 * Nb := by
  have hK3 : K ≤ K ^ 3 := by
    simpa using pow_le_pow_right₀ hK (show 1 ≤ 3 by norm_num)
  have hKN : K * Nb ≤ K ^ 3 * Nb := mul_le_mul_of_nonneg_right hK3 hNb
  have e1 : Q * SbR ≤ Q * (An * STD2) + (Q * At0 * Cl0 + Q * At1 * Cl1) + Q * mDta := by
    have := mul_le_mul_of_nonneg_left hbR hQ; linarith
  have e2 : Q * At0 * Cl0 ≤ Q * At0 * (28 * ST * Bq0) :=
    mul_le_mul_of_nonneg_left hCl0 (mul_nonneg hQ hAt0)
  have e3 : Q * At1 * Cl1 ≤ Q * At1 * (28 * ST * Bq1) :=
    mul_le_mul_of_nonneg_left hCl1 (mul_nonneg hQ hAt1)
  have hK3N : 0 ≤ K ^ 3 * Nb := by positivity
  have : (2 : ℝ) ^ 55 = 36028797018963968 := by norm_num
  nlinarith

/-- The bill clause for `Σ bR`. -/
def Sr2h2qcfzcBRFree : Prop :=
  ∀ M : ℕ, 10 ^ 98 ≤ M → ∃ k₀ N1 : ℕ, ∀ k, k₀ ≤ k → ∀ (N0 kThreshNum : ℕ)
    (planNeed : List ℕ → Need) (E : Sr2PlanEnv), N1 ≤ N0 → 16 ≤ N0 →
    Sr2PlanEnv.Ok N0 kThreshNum planNeed E →
    ∀ (nPools : ℕ) (p : ℕ → Fin nPools) (S : Sr2hpySel E sr2hrdD.rg M)
      (orig : Fin S.nSub → Fin nPools),
      Sr2hrb2Ctx M E p S orig →
      (((E.x.n : ℝ) + E.x.q + 1) *
          ∑ pc : Fin S.nPc2, (sr2hpcBR (sr2hpcParT E S.dat.lab (S.keys2.get pc).1.val) : ℝ)) ≤
        ((Nat.log2 E.x.n + 1 : ℕ) : ℝ) ^ k *
          (E.x.n : ℝ) ^ ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ)

set_option maxHeartbeats 3200000 in
theorem sr2h2qcfzc_bR_free : Sr2h2qcfzcBRFree := by
  intro M hM
  refine ⟨1, 2 ^ (2 ^ (55 + 3 * M)), ?_⟩
  intro k hk N0 kThreshNum planNeed E hN1 hN0 hOk nPools p S orig hC
  have hnN : 2 ^ (2 ^ (55 + 3 * M)) ≤ E.x.n := le_trans hN1 hOk.hN0
  have hn0 : E.x.n ≠ 0 := by
    have : 0 < 2 ^ (2 ^ (55 + 3 * M)) := by positivity
    omega
  have hn1 : 1 ≤ E.x.n := Nat.one_le_iff_ne_zero.2 hn0
  have hlgB : 2 ^ (55 + 3 * M) ≤ Nat.log2 E.x.n := (Nat.le_log2 hn0).2 hnN
  have h31 : 55 ≤ 2 ^ (55 + 3 * M) :=
    le_trans (by norm_num) (Nat.lt_two_pow_self (n := 55 + 3 * M)).le
  have hL1 : 1 ≤ sr2h2msL E.x.n := by
    show 1 ≤ Nat.log2 E.x.n * 199401 / 200000
    exact (Nat.le_div_iff_mul_le (by norm_num)).2 (by omega)
  have hS : S.OK orig := hC.1
  have hph : Sr2h2sPhase S orig := hC.2.1
  have hT : Sr2hrdTB M E S.sub S.srk S.φ := hC.2.2.2
  have h_bR := S.sr2h2ls_bR hS hT hM hL1
  have hc0 := S.sr2h2ld_cnt hC hM hL1 0 hn1
  have hc1 := S.sr2h2ld_cnt hC hM hL1 1 hn1
  obtain ⟨Bq0, hsec0, hBq0⟩ := sr2h2mf_Bq hM E.x.n 0 (by norm_num)
  obtain ⟨Bq1, hsec1, hBq1⟩ := sr2h2mf_Bq hM E.x.n 1 (by norm_num)
  have hBq00 : (0 : ℝ) ≤ (Bq0 : ℝ) := by
    refine le_trans (Finset.sum_nonneg fun c _ => ?_) (hsec0 0 0)
    split_ifs
    · exact sr2lateSec_nonneg _ c
    · exact le_rfl
  have hBq10 : (0 : ℝ) ≤ (Bq1 : ℝ) := by
    refine le_trans (Finset.sum_nonneg fun c _ => ?_) (hsec1 0 0)
    split_ifs
    · exact sr2lateSec_nonneg _ c
    · exact le_rfl
  have hCl0 : ((sr2hrdCls M E S.sub 0 S.φ : ℚ) : ℝ) ≤
      28 * (((sr2hrdLay M E.x.n).labS * (sr2hrdLay M E.x.n).labT : ℕ) : ℝ) * (Bq0 : ℝ) := by
    have h := S.sr2h2ld_T7 hT 0 Bq0 hsec0
    exact le_of_le_of_eq h (by ring)
  have hCl1 : ((sr2hrdCls M E S.sub 1 S.φ : ℚ) : ℝ) ≤
      28 * (((sr2hrdLay M E.x.n).labS * (sr2hrdLay M E.x.n).labT : ℕ) : ℝ) * (Bq1 : ℝ) := by
    have h := S.sr2h2ld_T7 hT 1 Bq1 hsec1
    exact le_of_le_of_eq h (by ring)
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := S.sr2h2ld_root hS hM hOk.hwinLo hOk.hwinHi
  set lg := Nat.log2 E.x.n
  set K := (2 : ℝ) ^ (M : ℝ)
  set b := ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ)
  set Nb := (E.x.n : ℝ) ^ b
  have hb0 : 0 ≤ b := by simp only [b]; norm_num [srPrimaryBill2, sr2hb2Delta]
  have h2n : (2 : ℝ) ^ (lg : ℝ) ≤ (E.x.n : ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast Nat.log2_self_le hn0
  have hPb : ∀ r : ℝ, r ≤ b → sr2h2lnP lg r ≤ Nb := fun r hr =>
    (sr2h2ln_P_mono lg hr).trans (sr2h2ln_P_le lg h2n hb0)
  have hgl := (Rat.cast_le (K := ℝ)).2 sr2h2ld_gain_lo
  push_cast at hgl
  have hg1 := Sr2hpySel.sr2h2ld_g 1
  obtain ⟨x1, x2, x3, x4⟩ := sr2h2ld_exps (g0 := ((sr2h2mfG 0 : ℚ) : ℝ))
    (g1 := ((sr2h2mfG 1 : ℚ) : ℝ)) hgl hg1.1
  have hK1 : (1 : ℝ) ≤ K := sr2h2mu_one_le (Nat.cast_nonneg _)
  have hK0 : (0 : ℝ) ≤ K := by linarith
  have hlS0 : (0 : ℝ) ≤ ((sr2hrdLay M E.x.n).labS : ℝ) := Nat.cast_nonneg _
  have hlT0 : (0 : ℝ) ≤ ((sr2hrdLay M E.x.n).labT : ℝ) := Nat.cast_nonneg _
  have hJ0 : (0 : ℝ) ≤ (sr2h2mtCJ0 (sr2hrdLay M E.x.n) (sr2hpySL E.x.n * S.nSub) S.nSub : ℝ) :=
    Nat.cast_nonneg _
  have hR0 : (0 : ℝ) ≤ (sr2latuCR0 (sr2hrdLay M E.x.n) E.x.n : ℝ) := Nat.cast_nonneg _
  have hD0 : (0 : ℝ) ≤ (sr2h2lmD (sr2hrdLay M E.x.n) : ℝ) := Nat.cast_nonneg _
  have hμ0 : (0 : ℝ) ≤ ((max 1 (sr2lattMuTot (rootInstOfListInst E.x E.w)) : ℕ) : ℝ) :=
    Nat.cast_nonneg _
  have hQ0 : (0 : ℝ) ≤ (E.x.n : ℝ) + E.x.q + 1 := by positivity
  have hnq0 : (0 : ℝ) ≤ (E.x.n : ℝ) / E.x.q := by positivity
  have hNb0 : 0 ≤ Nb := by simp only [Nb]; positivity
  have hK3 : (0 : ℝ) ≤ K ^ 3 := by positivity
  have hnu := sr2h2md2_nu
  have ha := sr2h2ln_an r1 r2 r3 r4 r5 r6 hlS0 hlT0 hJ0 hR0 hD0 hQ0
  have ha' : ((E.x.n : ℝ) + E.x.q + 1) *
      (sr2h2lcAn E.x.n (sr2h2mtCJ0 (sr2hrdLay M E.x.n) (sr2hpySL E.x.n * S.nSub) S.nSub)
          (sr2latuCR0 (sr2hrdLay M E.x.n) E.x.n) *
        (2 * (((sr2hrdLay M E.x.n).labS * (sr2hrdLay M E.x.n).labT : ℕ) : ℝ) *
          (sr2h2lmD (sr2hrdLay M E.x.n) : ℝ))) ≤ 158384 * K ^ 3 * Nb := by
    refine le_trans (le_of_eq ?_) (ha.trans (mul_le_mul_of_nonneg_left (hPb _ x1)
      (mul_nonneg (by norm_num) hK3)))
    unfold sr2h2lcAn; rw [hnu]; push_cast; ring
  have hbt : ∀ (mm : Fin 2) (Bq : ℚ), (Bq : ℝ) ≤ 3 * (2 : ℝ) ^ ((7 / 10 ^ 93 : ℝ) * ((lg : ℝ) + M)) *
        (2 : ℝ) ^ (-((1 - 1 / 10 ^ 92 : ℝ) * ((sr2h2mfG mm.val : ℚ) : ℝ) * (lg : ℝ))) →
      0 ≤ (Bq : ℝ) →
      (2 + (799647887 / 2500000000 + 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98) -
        199401 / 200000 * (1 - ((sr2h2msU mm.val : ℚ) : ℝ)) * (79 / 250) +
        (7 / 10 ^ 93 - (1 - 1 / 10 ^ 92) * ((sr2h2mfG mm.val : ℚ) : ℝ)) + 1 / 10 ^ 7 : ℝ) ≤ b →
      ((E.x.n : ℝ) + E.x.q + 1) *
          sr2h2lcAt E.x.n (sr2h2msU mm.val)
            (sr2h2mtCJ0 (sr2hrdLay M E.x.n) (sr2hpySL E.x.n * S.nSub) S.nSub)
            (sr2latuCR0 (sr2hrdLay M E.x.n) E.x.n) *
        (28 * (((sr2hrdLay M E.x.n).labS * (sr2hrdLay M E.x.n).labT : ℕ) : ℝ) * (Bq : ℝ)) ≤
        3319680 * K ^ 3 * Nb := by
    intro mm Bq hBq hBq0 hx
    have hu0 : (0 : ℝ) ≤ ((sr2h2msU mm.val : ℚ) : ℝ) := by exact_mod_cast sr2h2ms_U_nonneg _
    have hu1 : ((sr2h2msU mm.val : ℚ) : ℝ) ≤ 1 := by exact_mod_cast Sr2hpySel.sr2h2lc_U_le _
    have hLm : ((sr2h2msL E.x.n : ℕ) : ℝ) ≤ (lg : ℝ) := by
      have : sr2h2msL E.x.n ≤ lg := by
        show Nat.log2 E.x.n * 199401 / 200000 ≤ lg
        exact Nat.div_le_of_le_mul (by omega)
      exact_mod_cast this
    have h := sr2h2ln_at (g := ((sr2h2mfG mm.val : ℚ) : ℝ)) hu0 hu1 (Nat.cast_nonneg _) hLm r9 r1 r2 r5 hBq hlS0 hlT0 hJ0
      hR0 hQ0 hBq0
    refine le_trans (le_of_eq ?_) (h.trans (mul_le_mul_of_nonneg_left (hPb _ hx)
      (mul_nonneg (by norm_num) hK3)))
    unfold sr2h2lcAt; push_cast; ring
  have hb0' := hbt 0 Bq0 hBq0 hBq00 x3
  have hb1' := hbt 1 Bq1 hBq1 hBq10 x4
  have hc := sr2h2ln_mu r4 r5 r6 r7 hμ0 hD0 hQ0
  have hc' : ((E.x.n : ℝ) + E.x.q + 1) *
      (8 * ((max 1 (sr2lattMuTot (rootInstOfListInst E.x E.w)) : ℕ) : ℝ) *
        (sr2h2lmD (sr2hrdLay M E.x.n) : ℝ) /
          (2 : ℝ) ^ ((sr2h2msL E.x.n : ℝ) * ((1 - srNu2 : ℚ) : ℝ))) ≤ 1216 * K * Nb := by
    rw [hnu]
    exact hc.trans (mul_le_mul_of_nonneg_left (hPb _ x1) (mul_nonneg (by norm_num) hK0))
  have hd := sr2h2ln_iw r4 r7 r8 hμ0 hD0 hnq0
  have hd' := hd.trans (mul_le_mul_of_nonneg_left (hPb _ x2) (mul_nonneg (by norm_num) hK0))
  have hfin := sr2h2zc_fin h_bR trivial hCl0 hCl1 ha' hb0' hb1' hc' hQ0
    (sr2h2lc_At_nonneg _ _ _ _) (sr2h2lc_At_nonneg _ _ _ _) hK1 hNb0
  refine hfin.trans (mul_le_mul_of_nonneg_right ?_ hNb0)
  have h1 : (2 : ℝ) ^ 55 * K ^ 3 = ((2 ^ (55 + 3 * M) : ℕ) : ℝ) := by
    simp only [K]; rw [Real.rpow_natCast]; push_cast; ring
  have h2 : ((2 ^ (55 + 3 * M) : ℕ) : ℝ) ≤ ((lg + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 2 ^ (55 + 3 * M) ≤ lg + 1)
  have h3 : ((lg + 1 : ℕ) : ℝ) ≤ ((lg + 1 : ℕ) : ℝ) ^ k := by
    have : (1 : ℝ) ≤ ((lg + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ lg + 1)
    calc ((lg + 1 : ℕ) : ℝ) = ((lg + 1 : ℕ) : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ this hk
  rw [h1]; exact h2.trans h3

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Part C time obligations: covers against the bill (`ModSr2Hub2PlanQCoreFRamZCNat`)

Prefix `sr2h2qcfzc`. `sr2h2qcfzc_W_real`: in the context of `sr2h2qcf_loc_free`, the column emit total
`Σ_τ Σ_{x ∈ rows τ} g_x` plus `n · Σ_τ |blocks τ|` (an upper bound for the slab emit total by
`sr2h2qcfzc_sl_len_le`) is at most `2 (log₂ n + 1)^k n^(bill + δ)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

theorem sr2h2qcfzc_list_sum_fin {α : Type} (l : List α) (f : α → ℕ) :
    (l.map f).sum = ∑ i : Fin l.length, f (l.get i) := by
  simp [List.get_eq_getElem]

theorem sr2h2qcfzc_pre_le_loc {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hp2Geo E nPools) (pc : Fin G.nPc) :
    G.pcNPre pc ≤ sr2h2qcfLocG G pc := by
  unfold sr2h2qcfLocG
  generalize G.pcNPre pc = P
  generalize (G.pcs pc).rows.length * (G.pcs pc).cols.length = a
  generalize (G.pcs pc).rows.length * (G.pcs pc).slab.length = b
  generalize (G.pcs pc).cols.length * (G.pcs pc).slab.length = c
  generalize 2 ^ ((G.pcs pc).wRed + (G.pcs pc).s) = W
  omega

set_option maxHeartbeats 3200000 in
theorem sr2h2qcfzc_W_real : ∀ M : ℕ, 10 ^ 98 ≤ M → ∃ k₀ N1 : ℕ, ∀ k, k₀ ≤ k → ∀ (N0 kThreshNum : ℕ)
    (planNeed : List ℕ → Need) (E : Sr2PlanEnv), N1 ≤ N0 → 16 ≤ N0 →
    Sr2PlanEnv.Ok N0 kThreshNum planNeed E →
    ∀ (nPools : ℕ) (p : ℕ → Fin nPools) (S : Sr2hpySel E sr2hrdD.rg M)
      (orig : Fin S.nSub → Fin nPools),
      Sr2hrb2Ctx M E p S orig →
      (((∑ τ : Fin S.dat.lab.nT,
          ((sr2hpcRows E S.sub S.Fr S.dat.lab τ.val).map (sr2h2qcfzcG E S.sub)).sum : ℕ) : ℝ) +
        (E.x.n : ℝ) * ((∑ τ : Fin S.dat.lab.nT,
          (sr2hp2cBlocks E S.sub S.Fr S.dat.lab τ.val).length : ℕ) : ℝ)) ≤
        2 * (((Nat.log2 E.x.n + 1 : ℕ) : ℝ) ^ k *
          (E.x.n : ℝ) ^ ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ)) := by
  intro M hM
  obtain ⟨k1, N1, h1⟩ := sr2h2qcf_loc_free M hM
  obtain ⟨k2, N2, h2⟩ := sr2h2qcfzc_bR_free M hM
  refine ⟨max k1 k2, max N1 N2, fun k hk N0 kT planNeed E hN hN0 hOk nPools p S orig hC => ?_⟩
  have hk1 : k1 ≤ k := le_trans (le_max_left _ _) hk
  have hk2 : k2 ≤ k := le_trans (le_max_right _ _) hk
  have hN1 : N1 ≤ N0 := le_trans (le_max_left _ _) hN
  have hN2 : N2 ≤ N0 := le_trans (le_max_right _ _) hN
  have hA := h1 k hk1 N0 kT planNeed E hN1 hN0 hOk nPools p S orig hC
  have hB := h2 k hk2 N0 kT planNeed E hN2 hN0 hOk nPools p S orig hC
  set Bd := ((Nat.log2 E.x.n + 1 : ℕ) : ℝ) ^ k *
    (E.x.n : ℝ) ^ ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ) with hBd
  have hLoc := sr2h2qcf_sum_of_total (S.geo2 orig S.Fr.ξ) hA
  -- columns
  have hcol : (∑ τ : Fin S.dat.lab.nT,
      ((sr2hpcRows E S.sub S.Fr S.dat.lab τ.val).map (sr2h2qcfzcG E S.sub)).sum) ≤
      ∑ pc : Fin S.nPc2, sr2h2qcfLocG (S.geo2 orig S.Fr.ξ) pc := by
    have e := sr2h2qcfzc_list_sum_fin S.keys2 (fun k => sr2h2lkPM E S.sub S.Fr S.dat.lab k.1.val k.2.2.1 k.2.2.2)
    refine ((sr2h2qcfzc_cols_total E S.sub S.Fr S.dat.lab).trans (le_of_eq e)).trans ?_
    refine sum_le_sum fun pc _ => ?_
    have hPM := S.sr2h2lp_nPre_PM orig S.Fr.ξ pc
    refine le_trans (le_of_eq hPM.symm) ?_
    exact sr2h2qcfzc_pre_le_loc (S.geo2 orig S.Fr.ξ) pc
  -- slab
  have hbl : (∑ τ : Fin S.dat.lab.nT, (sr2hp2cBlocks E S.sub S.Fr S.dat.lab τ.val).length) ≤
      ∑ pc : Fin S.nPc2, sr2hpcBR (sr2hpcParT E S.dat.lab (S.keys2.get pc).1.val) := by
    have e := sr2h2qcfzc_list_sum_fin S.keys2 (fun k => sr2hpcBR (sr2hpcParT E S.dat.lab k.1.val))
    exact (sr2h2qcfzc_blocks_total E S.sub S.Fr S.dat.lab).trans (le_of_eq e)
  have hq : (0 : ℝ) ≤ E.x.q := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ E.x.n := Nat.cast_nonneg _
  have hbl' : ((∑ τ : Fin S.dat.lab.nT, (sr2hp2cBlocks E S.sub S.Fr S.dat.lab τ.val).length : ℕ) : ℝ) ≤
      ∑ pc : Fin S.nPc2, (sr2hpcBR (sr2hpcParT E S.dat.lab (S.keys2.get pc).1.val) : ℝ) := by
    exact_mod_cast hbl
  have hcol' : (((∑ τ : Fin S.dat.lab.nT,
      ((sr2hpcRows E S.sub S.Fr S.dat.lab τ.val).map (sr2h2qcfzcG E S.sub)).sum : ℕ) : ℝ)) ≤
      (((∑ pc, sr2h2qcfLocG (S.geo2 orig S.Fr.ξ) pc : ℕ)) : ℝ) := by exact_mod_cast hcol
  have hsl : (E.x.n : ℝ) * ((∑ τ : Fin S.dat.lab.nT,
      (sr2hp2cBlocks E S.sub S.Fr S.dat.lab τ.val).length : ℕ) : ℝ) ≤
      ((E.x.n : ℝ) + E.x.q + 1) *
        ∑ pc : Fin S.nPc2, (sr2hpcBR (sr2hpcParT E S.dat.lab (S.keys2.get pc).1.val) : ℝ) := by
    have h0 : (0 : ℝ) ≤ ∑ pc : Fin S.nPc2,
        (sr2hpcBR (sr2hpcParT E S.dat.lab (S.keys2.get pc).1.val) : ℝ) :=
      sum_nonneg fun _ _ => Nat.cast_nonneg _
    calc _ ≤ (E.x.n : ℝ) * ∑ pc : Fin S.nPc2,
          (sr2hpcBR (sr2hpcParT E S.dat.lab (S.keys2.get pc).1.val) : ℝ) :=
          mul_le_mul_of_nonneg_left hbl' hn0
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) h0
  linarith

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


/-!
# Part C time obligations, slab (`ModSr2Hub2PlanQCoreFRamZCSl`)

Prefix `sr2h2qcfzc`. The slab step now emits the reads of a block once per run of rows with equal
`(tag, block)` (`sr2h2qcfcSkB`). Here: (1) the set of emitted records is unchanged
(`sr2h2qcfzc_sll_mem`); (2) the emit length is at most `n` times the number of distinct `(tag, block)`
pairs of the rows (`sr2h2qcfzc_sl_len_le`), provided the rows are sorted by `(tag, block)` (the order
of `RD`: `RD` is the sorted deduplicated list of `(τ, R.1, ...)`).
-/

namespace APSPResearch.Modular.SharedRows

/-- Lexicographic order on `(tag, block)` along the rows. -/
def sr2h2qcfzcSorted (nR : ℕ) (tq : ℕ → ℤ) (blk : ℕ → ℕ) : Prop :=
  ∀ q q', q ≤ q' → q' < nR → tq q < tq q' ∨ (tq q = tq q' ∧ blk q ≤ blk q')



/-- Non-skipped rows have distinct `(tag, block)` when the rows are sorted. -/
theorem sr2h2qcfzc_inj {nR : ℕ} {tq : ℕ → ℤ} {blk : ℕ → ℕ} (hs : sr2h2qcfzcSorted nR tq blk)
    {q q' : ℕ} (hq : q < nR) (hq' : q' < nR) (h1 : sr2h2qcfcSkB tq blk q = false)
    (h1' : sr2h2qcfcSkB tq blk q' = false) (ht : tq q = tq q') (hb : blk q = blk q') : q = q' := by
  by_contra hne
  wlog hlt : q < q' generalizing q q'
  · exact this hq' hq h1' h1 ht.symm hb.symm (by omega) (by omega)
  have a := hs q (q' - 1) (by omega) (by omega)
  have b := hs (q' - 1) q' (by omega) hq'
  simp only [sr2h2qcfcSkB, Bool.eq_false_iff, ne_eq, decide_eq_true_eq, not_and] at h1'
  have : tq (q' - 1) = tq q' ∧ blk (q' - 1) = blk q' := by
    rcases a with a | ⟨a1, a2⟩ <;> rcases b with b | ⟨b1, b2⟩ <;> first | omega | (constructor <;> omega)
  exact h1' (by omega) this.1 this.2

/-- The emit length of the slab pass. -/
theorem sr2h2qcfzc_sl_len_le {nR n : ℕ} {tq : ℕ → ℤ} {blk : ℕ → ℕ} {rd : ℕ → List ℕ}
    (hs : sr2h2qcfzcSorted nR tq blk) (hrdn : ∀ q < nR, (rd q).length ≤ n)
    (Pairs : Finset (ℤ × ℕ)) (hP : ∀ q < nR, (tq q, blk q) ∈ Pairs) :
    ∑ q ∈ Finset.range nR, (sr2h2qcfcSlRd tq blk rd q).length ≤ n * Pairs.card := by
  set N := (Finset.range nR).filter fun q => sr2h2qcfcSkB tq blk q = false with hN
  have h1 : ∑ q ∈ Finset.range nR, (sr2h2qcfcSlRd tq blk rd q).length ≤ ∑ q ∈ N, n := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range nR)
      (fun q => sr2h2qcfcSkB tq blk q = false)]
    have e0 : ∑ q ∈ (Finset.range nR).filter (fun q => ¬ sr2h2qcfcSkB tq blk q = false),
        (sr2h2qcfcSlRd tq blk rd q).length = 0 := by
      apply Finset.sum_eq_zero
      intro q hq
      simp only [Finset.mem_filter] at hq
      have : sr2h2qcfcSkB tq blk q = true := by simpa using hq.2
      simp [sr2h2qcfcSlRd, sr2h2qcfcSlRun, this]
    rw [e0, add_zero]
    apply Finset.sum_le_sum
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_range] at hq
    simp only [sr2h2qcfcSlRd, sr2h2qcfcSlRun, hq.2]
    simpa using hrdn q hq.1
  have h2 : N.card ≤ Pairs.card := by
    apply Finset.card_le_card_of_injOn (fun q => (tq q, blk q))
    · intro q hq
      simp only [hN, Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hq
      exact hP q hq.1
    · intro q hq q' hq' he
      simp only [hN, Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hq hq'
      simp only [Prod.mk.injEq] at he
      exact sr2h2qcfzc_inj hs hq.1 hq'.1 hq.2 hq'.2 he.1 he.2
  calc _ ≤ ∑ q ∈ N, n := h1
    _ = N.card * n := by simp
    _ ≤ Pairs.card * n := Nat.mul_le_mul_right _ h2
    _ = _ := by ring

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


namespace APSPResearch.Modular.SharedRows

theorem sr2h2qcfzd_key_blk {n nSub : ℕ} {x y : (Fin n × Fin nSub) × (Fin n × Fin nSub)}
    (h : sr2h2qcfKey x ≤ sr2h2qcfKey y) : x.1.1.val ≤ y.1.1.val := by
  by_contra hlt
  rw [not_le] at hlt
  unfold sr2h2qcfKey sr2h2qcfPKey at h
  have h1 : y.1.1.val * nSub + y.1.2.val < (x.1.1.val) * nSub := by
    have := y.1.2.isLt
    have : (y.1.1.val + 1) * nSub ≤ x.1.1.val * nSub := Nat.mul_le_mul_right _ hlt
    nlinarith
  have h2 : x.2.1.val * nSub + x.2.2.val < n * nSub := by
    have := sr2h2qcf_pKey_lt x.2
    exact this
  have h3 : (y.1.1.val * nSub + y.1.2.val + 1) * (n * nSub) ≤ (x.1.1.val * nSub + x.1.2.val) * (n * nSub) :=
    Nat.mul_le_mul_right _ (by omega)
  have h4 : y.2.1.val * nSub + y.2.2.val < n * nSub := sr2h2qcf_pKey_lt y.2
  nlinarith

theorem sr2h2qcfzd_rec_of_mem {n nSub nT : ℕ} {R : ℕ → List ((Fin n × Fin nSub) × (Fin n × Fin nSub))}
    {y : List ℤ} (hy : y ∈ sr2h2qcfrrAll nT R) :
    ∃ τ < nT, ∃ x ∈ R τ, y = sr2h2qcfrrRec τ x := by
  unfold sr2h2qcfrrAll at hy
  simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hy
  obtain ⟨τ, hτ, x, hx, rfl⟩ := hy
  exact ⟨τ, hτ, x, hx, rfl⟩

theorem sr2h2qcfzd_sorted {n nSub nT : ℕ} (R : ℕ → List ((Fin n × Fin nSub) × (Fin n × Fin nSub)))
    (hR : ∀ τ, (R τ).Pairwise fun x y => sr2h2qcfKey x < sr2h2qcfKey y) :
    sr2h2qcfzcSorted (sr2h2qcfrrAll nT R).length
      (fun q => ((sr2h2qcfrrAll nT R).getD q []).getD 0 0)
      (fun q => (((sr2h2qcfrrAll nT R).getD q []).getD 1 0).toNat) := by
  intro q q' hqq hq'
  rcases Nat.eq_or_lt_of_le hqq with rfl | hlt
  · exact Or.inr ⟨rfl, le_rfl⟩
  have hq : q < (sr2h2qcfrrAll nT R).length := lt_of_le_of_lt hqq hq'
  have hall := sr2h2qcfrr_all_sorted nT R hR
  have mem : ∀ i (hi : i < (sr2h2qcfrrAll nT R).length), ∀ (τ : ℕ) (x : (Fin n × Fin nSub) × (Fin n × Fin nSub)),
      (sr2h2qcfrrAll nT R)[i] = sr2h2qcfrrRec τ x →
      ((sr2h2qcfrrAll nT R).getD i []).getD 0 0 = (τ : ℤ) ∧
      (((sr2h2qcfrrAll nT R).getD i []).getD 1 0).toNat = x.1.1.val := by
    intro i hi τ x h
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, h,
      sr2h2qcfrrRec]
    simp
  obtain ⟨τ, -, x, -, hx⟩ := sr2h2qcfzd_rec_of_mem (List.getElem_mem hq)
  obtain ⟨τ', -, y, -, hy⟩ := sr2h2qcfzd_rec_of_mem (List.getElem_mem hq')
  obtain ⟨a1, a2⟩ := mem q hq τ x hx
  obtain ⟨b1, b2⟩ := mem q' hq' τ' y hy
  beta_reduce
  rw [a1, a2, b1, b2]
  have hlt' := (List.pairwise_iff_getElem.1 hall) q q' hq hq' hlt
  rw [hx, hy] at hlt'
  rcases sr2h2qcfrr_rec_le hlt'.le with h | ⟨h1, h2⟩
  · left; exact_mod_cast h
  · right; subst h1; exact ⟨rfl, sr2h2qcfzd_key_blk h2⟩

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# Part C time, task 3: the reads of a block have distinct `i` (`ModSr2Hub2PlanQCoreFRamZDRd`)

Prefix `sr2h2qcfzd`. `sr2h2qcfzd_rdq_len_le`: if the reads `(bl r, ri r)`, `r < nRd`, are pairwise distinct
pairs and `ri r < n`, then every `sr2h2qcfcRdq nRd bl ri blk q` has at most `n` elements.
-/

namespace APSPResearch.Modular.SharedRows

open APSPResearch.Frontier

theorem sr2h2qcfzd_rdlist_nodup {nRd : ℕ} {bl ri : ℕ → ℕ}
    (hinj : ∀ r < nRd, ∀ r' < nRd, bl r = bl r' → ri r = ri r' → r = r') :
    (sr2h2qcfcRdList nRd bl ri).Nodup := by
  unfold sr2h2qcfcRdList
  refine List.Nodup.map_on ?_ (List.nodup_range)
  intro r hr r' hr' h
  simp only [List.mem_range] at hr hr'
  simp only [List.cons.injEq] at h
  exact hinj r hr r' hr' (by exact_mod_cast h.1) (by exact_mod_cast h.2.1)

theorem sr2h2qcfzd_rsort_nodup {nRd : ℕ} {bl ri : ℕ → ℕ}
    (hinj : ∀ r < nRd, ∀ r' < nRd, bl r = bl r' → ri r = ri r' → r = r') :
    (h2Q3NSorted (sr2h2qcfcRdList nRd bl ri)).Nodup :=
  (List.perm_insertionSort _ _).nodup_iff.2 (sr2h2qcfzd_rdlist_nodup hinj)

/-- The records at the positions of block `b` are reads of `b`. -/
theorem sr2h2qcfzd_pos {nRd : ℕ} {bl ri : ℕ → ℕ} (b k : ℕ)
    (hk : k < (sr2h2qcfcRdB (h2Q3NSorted (sr2h2qcfcRdList nRd bl ri)) b).length) :
    ∃ r < nRd, bl r = b ∧
      (h2Q3NSorted (sr2h2qcfcRdList nRd bl ri)).getD
        (sr2h2qcfrrLt ((h2Q3NSorted (sr2h2qcfcRdList nRd bl ri)).map fun r => r.getD 0 0) b + k) [] =
        [(bl r : ℤ), (ri r : ℤ), 0, 0, 0, 0] := by
  set Ls := h2Q3NSorted (sr2h2qcfcRdList nRd bl ri) with hLs
  set lo := sr2h2qcfrrLt (Ls.map fun r => r.getD 0 0) b with hlo
  set hi := sr2h2qcfrrLt (Ls.map fun r => r.getD 0 0) ((b : ℤ) + 1) with hhi
  have hlen := sr2h2qcfc_rdb_len Ls b
  have hk' : k < hi - lo := by rw [← hlen]; exact hk
  have hhiL : hi ≤ Ls.length := by
    have : hi ≤ (Ls.map fun r => r.getD 0 0).length := List.countP_le_length
    simpa using this
  have hj : lo + k < Ls.length := by omega
  have hs := sr2h2qcfc_rsort_sorted nRd bl ri
  have h6 := sr2h2qcfc_rsort_len6 nRd bl ri
  have h1 := (sr2h2qcfc_lt_idx hs h6 ((b : ℤ) + 1) hj).1 (by show lo + k < hi; omega)
  have h2 : ¬ lo + k < lo := by omega
  rw [hlo, sr2h2qcfc_lt_idx hs h6 b hj] at h2
  have hm : Ls.getD (lo + k) [] ∈ Ls := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    exact List.getElem_mem hj
  obtain ⟨r, hr, hrr⟩ := sr2h2qcfc_rsort_mem.1 hm
  refine ⟨r, hr, ?_, hrr⟩
  have e : (Ls[lo + k]).getD 0 0 = (bl r : ℤ) := by
    have : Ls.getD (lo + k) [] = Ls[lo + k] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
    rw [← this, hrr]; rfl
  rw [e] at h1 h2
  omega

theorem sr2h2qcfzd_rdB_len_le {nRd n : ℕ} {bl ri : ℕ → ℕ}
    (hinj : ∀ r < nRd, ∀ r' < nRd, bl r = bl r' → ri r = ri r' → r = r')
    (hri : ∀ r < nRd, ri r < n) (b : ℕ) :
    (sr2h2qcfcRdB (h2Q3NSorted (sr2h2qcfcRdList nRd bl ri)) b).length ≤ n := by
  set Ls := h2Q3NSorted (sr2h2qcfcRdList nRd bl ri) with hLs
  set lo := sr2h2qcfrrLt (Ls.map fun r => r.getD 0 0) b with hlo
  have hnd := sr2h2qcfzd_rsort_nodup hinj
  have hlen := sr2h2qcfc_rdb_len Ls b
  have hk : ∀ k < (sr2h2qcfcRdB Ls b).length, ∃ r < nRd, bl r = b ∧ Ls.getD (lo + k) [] =
      [(bl r : ℤ), (ri r : ℤ), 0, 0, 0, 0] := fun k hk => sr2h2qcfzd_pos b k hk
  have hget : ∀ k < (sr2h2qcfcRdB Ls b).length,
      (sr2h2qcfcRdB Ls b).getD k 0 = ((Ls.getD (lo + k) []).getD 1 0).toNat :=
    fun k hk => sr2h2qcfc_rdb_getD Ls b k hk
  -- the list is a nodup list of numbers below n
  have hnodup : (sr2h2qcfcRdB Ls b).Nodup := by
    rw [List.nodup_iff_injective_get]
    intro ⟨k1, h1⟩ ⟨k2, h2⟩ he
    simp only [List.get_eq_getElem] at he
    have e1 : (sr2h2qcfcRdB Ls b).getD k1 0 = (sr2h2qcfcRdB Ls b)[k1] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]; rfl
    have e2 : (sr2h2qcfcRdB Ls b).getD k2 0 = (sr2h2qcfcRdB Ls b)[k2] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]; rfl
    obtain ⟨r1, hr1, hb1, hq1⟩ := hk k1 h1
    obtain ⟨r2, hr2, hb2, hq2⟩ := hk k2 h2
    have g1 := hget k1 h1
    have g2 := hget k2 h2
    have hrr : ri r1 = ri r2 := by
      have : (ri r1 : ℤ).toNat = (ri r2 : ℤ).toNat := by
        have h3 : ((Ls.getD (lo + k1) []).getD 1 0).toNat = ((Ls.getD (lo + k2) []).getD 1 0).toNat := by
          rw [← g1, ← g2, e1, e2]; exact he
        rw [hq1, hq2] at h3; simpa using h3
      simpa using this
    have hr : r1 = r2 := hinj r1 hr1 r2 hr2 (by omega) hrr
    subst hr
    have hlen2 : (sr2h2qcfcRdB Ls b).length = _ := hlen
    have hbd : ∀ k < (sr2h2qcfcRdB Ls b).length, lo + k < Ls.length := by
      intro k hk0
      have hhiL : sr2h2qcfrrLt (Ls.map fun r => r.getD 0 0) ((b : ℤ) + 1) ≤ Ls.length := by
        have : sr2h2qcfrrLt (Ls.map fun r => r.getD 0 0) ((b : ℤ) + 1) ≤ (Ls.map fun r => r.getD 0 0).length :=
          List.countP_le_length
        simpa using this
      omega
    have hg : ∀ k (hk0 : k < (sr2h2qcfcRdB Ls b).length), Ls.getD (lo + k) [] = Ls[lo + k]'(hbd k hk0) := by
      intro k hk0
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hbd k hk0)]; rfl
    have hpos : Ls[lo + k1]'(hbd k1 h1) = Ls[lo + k2]'(hbd k2 h2) := by
      rw [← hg k1 h1, ← hg k2 h2, hq1, hq2]
    have := (List.Nodup.getElem_inj_iff hnd).1 hpos
    apply Fin.ext
    simp only
    omega
  have hsub : (sr2h2qcfcRdB Ls b).toFinset ⊆ Finset.range n := by
    intro i hi
    rw [List.mem_toFinset] at hi
    rw [Finset.mem_range]
    obtain ⟨k, hk0, rfl⟩ := List.mem_iff_getElem.1 hi
    have e1 : (sr2h2qcfcRdB Ls b).getD k 0 = (sr2h2qcfcRdB Ls b)[k] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk0]; rfl
    obtain ⟨r1, hr1, hb1, hq1⟩ := hk k hk0
    have g1 := hget k hk0
    rw [hq1] at g1
    rw [← e1, g1]
    simpa using hri r1 hr1
  have := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnodup] at this
  simpa using this

theorem sr2h2qcfzd_rdq_len_le {nRd n : ℕ} {bl ri blk : ℕ → ℕ}
    (hinj : ∀ r < nRd, ∀ r' < nRd, bl r = bl r' → ri r = ri r' → r = r')
    (hri : ∀ r < nRd, ri r < n) (q : ℕ) :
    (sr2h2qcfcRdq nRd bl ri blk q).length ≤ n :=
  sr2h2qcfzd_rdB_len_le hinj hri _

/-- The block of read `r` (as a natural-number function; `0` beyond `E.R`). -/
def sr2h2qcfzdBl (E : Sr2PlanEnv) (r : ℕ) : ℕ := if h : r < E.R then (E.readBlk ⟨r, h⟩).val else 0

/-- The index of read `r` (as a natural-number function; `0` beyond `E.R`). -/
def sr2h2qcfzdRi (E : Sr2PlanEnv) (r : ℕ) : ℕ := if h : r < E.R then (E.readI ⟨r, h⟩).val else 0

/-- **Reads are distinct pairs** (from the read index `hridx`). -/
theorem sr2h2qcfzd_reads_inj {N0 kT : ℕ} {planNeed : List ℕ → Light.Need} {E : Sr2PlanEnv}
    (hOk : Sr2PlanEnv.Ok N0 kT planNeed E) :
    ∀ r < E.R, ∀ r' < E.R, sr2h2qcfzdBl E r = sr2h2qcfzdBl E r' →
      sr2h2qcfzdRi E r = sr2h2qcfzdRi E r' → r = r' := by
  intro r hr r' hr' hb hi
  simp only [sr2h2qcfzdBl, sr2h2qcfzdRi, dif_pos hr, dif_pos hr'] at hb hi
  have hb' : E.readBlk ⟨r, hr⟩ = E.readBlk ⟨r', hr'⟩ := Fin.ext hb
  have hi' : E.readI ⟨r, hr⟩ = E.readI ⟨r', hr'⟩ := Fin.ext hi
  have h1 := hOk.hridx ⟨r, hr⟩
  have h2 := hOk.hridx ⟨r', hr'⟩
  rw [hb', hi', h2] at h1
  exact_mod_cast h1.symm

theorem sr2h2qcfzd_reads_lt {E : Sr2PlanEnv} : ∀ r < E.R, sr2h2qcfzdRi E r < E.x.n := by
  intro r hr
  simp only [sr2h2qcfzdRi, dif_pos hr]
  exact (E.readI ⟨r, hr⟩).isLt

/-- **`|rd q| ≤ n`**: the reads of a block have distinct indices. -/
theorem sr2h2qcfzd_rdq_le {N0 kT : ℕ} {planNeed : List ℕ → Light.Need} {E : Sr2PlanEnv}
    (hOk : Sr2PlanEnv.Ok N0 kT planNeed E) (blk : ℕ → ℕ) (q : ℕ) :
    (sr2h2qcfcRdq E.R (sr2h2qcfzdBl E) (sr2h2qcfzdRi E) blk q).length ≤ E.x.n :=
  sr2h2qcfzd_rdq_len_le (sr2h2qcfzd_reads_inj hOk) sr2h2qcfzd_reads_lt q

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# Part C time, task 2: run lengths and the column total (`ModSr2Hub2PlanQCoreFRamZDRun`)

Prefix `sr2h2qcfzd`. The run of row `q` (the names enabled at the donor point of the row, a nodup list)
has length `sr2h2qcfzcG` of that row; the sum of the run lengths over `RD` is the sum over the tuples of
`Σ_{x ∈ rows τ} g_x`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Run

variable (E : Sr2PlanEnv) {nSub : ℕ} (sub : Fin E.x.n → Fin nSub)

/-- Enabled-name count of the donor point named by the words `3, 4` of a record. -/
noncomputable def sr2h2qcfzdGw (r : List ℤ) : ℕ :=
  if h : (r.getD 3 0).toNat < E.x.n ∧ (r.getD 4 0).toNat < nSub then
    (Finset.univ.filter fun j : Fin E.x.n =>
      sr2hpcEn E sub (⟨(r.getD 3 0).toNat, h.1⟩, ⟨(r.getD 4 0).toNat, h.2⟩) j = true).card
  else 0

/-- `j` is enabled at the donor point `(d1, d2)` (natural-number form). -/
def sr2h2qcfzdEnN (d1 d2 j : ℕ) : Prop :=
  ∃ (h : j < E.x.n) (h1 : d1 < E.x.n) (h2 : d2 < nSub),
    sr2hpcEn E sub (⟨d1, h1⟩, ⟨d2, h2⟩) ⟨j, h⟩ = true

theorem sr2h2qcfzd_gw_rec (τ : ℕ) (x : (Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub)) :
    sr2h2qcfzdGw E sub (sr2h2qcfrrRec τ x) = sr2h2qcfzcG E sub x := by
  unfold sr2h2qcfzdGw sr2h2qcfzcG
  have h : ((sr2h2qcfrrRec τ x).getD 3 0).toNat < E.x.n ∧ ((sr2h2qcfrrRec τ x).getD 4 0).toNat < nSub := by
    simp only [sr2h2qcfrrRec, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]
    exact ⟨x.2.1.isLt, x.2.2.isLt⟩
  rw [dif_pos h]
  congr 1

theorem sr2h2qcfzd_run_len {run : List ℕ} {r : List ℤ} (hnd : run.Nodup)
    (hmem : ∀ j, j ∈ run ↔ sr2h2qcfzdEnN E sub (r.getD 3 0).toNat (r.getD 4 0).toNat j) :
    run.length = sr2h2qcfzdGw E sub r := by
  unfold sr2h2qcfzdGw
  by_cases h : (r.getD 3 0).toNat < E.x.n ∧ (r.getD 4 0).toNat < nSub
  · rw [dif_pos h, ← List.toFinset_card_of_nodup hnd]
    have : run.toFinset = (Finset.univ.filter fun j : Fin E.x.n =>
        sr2hpcEn E sub (⟨(r.getD 3 0).toNat, h.1⟩, ⟨(r.getD 4 0).toNat, h.2⟩) j = true).map
          Fin.valEmbedding := by
      ext j
      simp only [List.mem_toFinset, hmem, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
        true_and, Fin.valEmbedding_apply, sr2h2qcfzdEnN]
      constructor
      · rintro ⟨hj, h1, h2, he⟩
        exact ⟨⟨j, hj⟩, he, rfl⟩
      · rintro ⟨jj, he, rfl⟩
        exact ⟨jj.isLt, h.1, h.2, he⟩
    rw [this, Finset.card_map]
  · rw [dif_neg h]
    have : run = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro j hj
      obtain ⟨-, h1, h2, -⟩ := (hmem j).1 hj
      exact h ⟨h1, h2⟩
    rw [this]; rfl

end Run

theorem sr2h2qcfzd_sum_getD {α : Type*} (L : List α) (d : α) (f : α → ℕ) :
    ∑ q ∈ Finset.range L.length, f (L.getD q d) = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, List.map_cons, List.sum_cons]
    rw [ih]; omega

theorem sr2h2qcfzd_all_sum {n nSub : ℕ} (R : ℕ → List ((Fin n × Fin nSub) × (Fin n × Fin nSub)))
    (f : List ℤ → ℕ) (nT : ℕ) :
    ((sr2h2qcfrrAll nT R).map f).sum =
      ∑ τ ∈ Finset.range nT, ((R τ).map fun x => f (sr2h2qcfrrRec τ x)).sum := by
  induction nT with
  | zero => simp [sr2h2qcfrrAll]
  | succ m ih =>
    unfold sr2h2qcfrrAll at ih ⊢
    rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]
    simp [List.map_map, Function.comp_def]

variable (E : Sr2PlanEnv) {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub)
  (lab : Sr2lvtLab E.x.n E.x.n nSub)

/-- **The column total.** If the run of every row `q` of `RD` is the nodup list of names enabled at
the donor point of the row, the run lengths sum to `Σ_τ Σ_{x ∈ rows τ} g_x`. -/
theorem sr2h2qcfzd_cl_sum {run : ℕ → List ℕ}
    (hrun : ∀ q < (sr2h2qcfrrAll lab.nT (sr2hpcRows E sub Fr lab)).length,
      (run q).Nodup ∧ ∀ j, j ∈ run q ↔ sr2h2qcfzdEnN E sub
        ((((sr2h2qcfrrAll lab.nT (sr2hpcRows E sub Fr lab)).getD q []).getD 3 0).toNat)
        ((((sr2h2qcfrrAll lab.nT (sr2hpcRows E sub Fr lab)).getD q []).getD 4 0).toNat) j) :
    ∑ q ∈ Finset.range (sr2h2qcfrrAll lab.nT (sr2hpcRows E sub Fr lab)).length, (run q).length =
      ∑ τ : Fin lab.nT, ((sr2hpcRows E sub Fr lab τ.val).map (sr2h2qcfzcG E sub)).sum := by
  set RD := sr2h2qcfrrAll lab.nT (sr2hpcRows E sub Fr lab) with hRD
  have h1 : ∑ q ∈ Finset.range RD.length, (run q).length =
      ∑ q ∈ Finset.range RD.length, sr2h2qcfzdGw E sub (RD.getD q []) := by
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [Finset.mem_range] at hq
    exact sr2h2qcfzd_run_len E sub (hrun q hq).1 (hrun q hq).2
  rw [h1, sr2h2qcfzd_sum_getD, hRD, sr2h2qcfzd_all_sum, ← Fin.sum_univ_eq_sum_range
    (fun τ => ((sr2hpcRows E sub Fr lab τ).map fun x => sr2h2qcfzdGw E sub (sr2h2qcfrrRec τ x)).sum)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  congr 1
  refine List.map_congr_left fun x _ => ?_
  exact sr2h2qcfzd_gw_rec E sub τ.val x

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Part C time, slab total (`ModSr2Hub2PlanQCoreFRamZDSl`)

Prefix `sr2h2qcfzd`. `sr2h2qcfzd_sl_sum`: the slab emit lengths sum to at most `n · Σ_τ |blocks τ|`
(distinct `(τ, block)` pairs of the rows of `RD`), given `|rd q| ≤ n`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

variable (E : Sr2PlanEnv) {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub)
  (lab : Sr2lvtLab E.x.n E.x.n nSub)

/-- The `(tag, block)` pairs of the rows. -/
noncomputable def sr2h2qcfzdPairs : Finset (ℤ × ℕ) :=
  Finset.univ.biUnion fun τ : Fin lab.nT =>
    ((sr2hp2cBlocks E sub Fr lab τ.val).map fun v => ((τ.val : ℤ), v.val)).toFinset

theorem sr2h2qcfzd_pairs_card :
    (sr2h2qcfzdPairs E sub Fr lab).card ≤ ∑ τ : Fin lab.nT, (sr2hp2cBlocks E sub Fr lab τ.val).length := by
  unfold sr2h2qcfzdPairs
  refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun τ _ => ?_)
  refine (List.toFinset_card_le _).trans ?_
  simp

theorem sr2h2qcfzd_pairs_mem (q : ℕ)
    (hq : q < (sr2h2qcfrrAll lab.nT (sr2hpcRows E sub Fr lab)).length) :
    ((((sr2h2qcfrrAll lab.nT (sr2hpcRows E sub Fr lab)).getD q []).getD 0 0),
      ((((sr2h2qcfrrAll lab.nT (sr2hpcRows E sub Fr lab)).getD q []).getD 1 0).toNat)) ∈
      sr2h2qcfzdPairs E sub Fr lab := by
  have hm : (sr2h2qcfrrAll lab.nT (sr2hpcRows E sub Fr lab)).getD q [] ∈
      sr2h2qcfrrAll lab.nT (sr2hpcRows E sub Fr lab) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq]
    exact List.getElem_mem hq
  obtain ⟨τ, hτ, x, hx, he⟩ := sr2h2qcfzd_rec_of_mem hm
  rw [he]
  simp only [sr2h2qcfrrRec, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]
  unfold sr2h2qcfzdPairs
  rw [Finset.mem_biUnion]
  refine ⟨⟨τ, hτ⟩, Finset.mem_univ _, ?_⟩
  rw [List.mem_toFinset, List.mem_map]
  refine ⟨x.1.1, ?_, rfl⟩
  unfold sr2hp2cBlocks
  rw [List.mem_dedup, List.mem_map]
  exact ⟨x, hx, rfl⟩

/-- **The slab total.** -/
theorem sr2h2qcfzd_sl_sum {rd : ℕ → List ℕ} {n : ℕ}
    (hrd : ∀ q < (sr2h2qcfrrAll lab.nT (sr2hpcRows E sub Fr lab)).length, (rd q).length ≤ n) :
    ∑ q ∈ Finset.range (sr2h2qcfrrAll lab.nT (sr2hpcRows E sub Fr lab)).length,
      (sr2h2qcfcSlRd (fun q => ((sr2h2qcfrrAll lab.nT (sr2hpcRows E sub Fr lab)).getD q []).getD 0 0)
        (fun q => (((sr2h2qcfrrAll lab.nT (sr2hpcRows E sub Fr lab)).getD q []).getD 1 0).toNat) rd q).length ≤
      n * ∑ τ : Fin lab.nT, (sr2hp2cBlocks E sub Fr lab τ.val).length := by
  have hs := sr2h2qcfzd_sorted (sr2hpcRows E sub Fr lab) (nT := lab.nT)
    (fun τ => sr2h2qcf_rows_sorted E sub Fr lab τ)
  have := sr2h2qcfzc_sl_len_le hs hrd (sr2h2qcfzdPairs E sub Fr lab)
    (fun q hq => sr2h2qcfzd_pairs_mem E sub Fr lab q hq)
  exact this.trans (Nat.mul_le_mul_left _ (sr2h2qcfzd_pairs_card E sub Fr lab))

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Part C time: the real-to-nat step and `X ≤ n^5` (`ModSr2Hub2PlanQCoreFRamZDNum`)

Prefix `sr2h2qcfzd`.
* `sr2h2qcfzd_polylog`: `c · (lg+1)^k ≤ 2^lg` for `lg` large.
* `sr2h2qcfzd_real`: `Λ ≤ 2 (lg+1)^k n^(bill+δ)` (real) gives `Λ ≤ (lg+1)^(k+1) · srExpSizeExact n srCeilExp2Q`.
* `sr2h2qcfzd_X_le`: `nT + nE + n² + Λ ≤ n^5` from the size bounds, for `K·(lg+1)^k` and `(lg+1)^kW` at most `2^lg`.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2h2qcfzd_polylog (c k : ℕ) : ∃ L0 : ℕ, ∀ lg : ℕ, L0 ≤ lg → c * (lg + 1) ^ k ≤ 2 ^ lg := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt k (r := (2 : ℝ)) (by norm_num)
  have hev := (h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (2 * c + 2) by positivity)))
  obtain ⟨L0, hL0⟩ := Filter.eventually_atTop.1 hev
  refine ⟨L0, fun lg hlg => ?_⟩
  have := hL0 (lg + 1) (by omega)
  have h2 : (0 : ℝ) < 2 ^ (lg + 1) := by positivity
  rw [div_lt_iff₀ h2] at this
  have hc : (0 : ℝ) < 2 * c + 2 := by positivity
  have h3 : (((lg + 1 : ℕ) : ℝ)) ^ k * (2 * c + 2) < 2 ^ (lg + 1) := by
    calc (((lg + 1 : ℕ) : ℝ)) ^ k * (2 * c + 2) < (1 / (2 * c + 2) * 2 ^ (lg + 1)) * (2 * c + 2) :=
          mul_lt_mul_of_pos_right this hc
      _ = 2 ^ (lg + 1) := by field_simp
  have h4 : ((c * (lg + 1) ^ k : ℕ) : ℝ) ≤ ((2 ^ lg : ℕ) : ℝ) := by
    push_cast at h3 ⊢
    rw [pow_succ] at h3
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ (lg : ℝ) + 1 by positivity) k]
  exact_mod_cast h4

theorem sr2h2qcfzd_nb32 {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ) ≤ 32 * (srExpSizeExact n srCeilExp2Q : ℝ) := by
  have hbr : (srPrimaryBill2 + sr2hb2Delta : ℚ) ≤ srCeilExp2Q :=
    (srCeil_gt_bill_add (by norm_num [sr2hb2Delta])).le
  have hr4 : (srCeilExp2Q : ℚ) ≤ 4 := by linarith [srCeil_le_143_50]
  have hr0 : (0 : ℚ) ≤ srCeilExp2Q := srCeil_nonneg
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hb : ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ) ≤ ((srCeilExp2Q : ℚ) : ℝ) := by
    exact_mod_cast hbr
  have hnb : (n : ℝ) ^ ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ) ≤
      (n : ℝ) ^ ((srCeilExp2Q : ℚ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 hb
  have hge := srExpSizeExact_ge_rpow hn hr0
  have h2 : (2 : ℝ) ^ (((srCeilExp2Q : ℚ) : ℝ) + 1) ≤ 32 := by
    have h4 : ((srCeilExp2Q : ℚ) : ℝ) ≤ 4 := by exact_mod_cast hr4
    calc (2 : ℝ) ^ (((srCeilExp2Q : ℚ) : ℝ) + 1) ≤ (2 : ℝ) ^ ((5 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
      _ = 32 := by rw [Real.rpow_natCast]; norm_num
  have h2p : (0 : ℝ) < (2 : ℝ) ^ (((srCeilExp2Q : ℚ) : ℝ) + 1) := by positivity
  have hnr : (n : ℝ) ^ ((srCeilExp2Q : ℚ) : ℝ) ≤ 32 * (srExpSizeExact n srCeilExp2Q : ℝ) := by
    have : (n : ℝ) ^ ((srCeilExp2Q : ℚ) : ℝ) ≤
        (2 : ℝ) ^ (((srCeilExp2Q : ℚ) : ℝ) + 1) * (srExpSizeExact n srCeilExp2Q : ℝ) := by
      have := mul_le_mul_of_nonneg_left hge h2p.le
      rwa [← mul_assoc, mul_one_div_cancel h2p.ne', one_mul] at this
    exact this.trans (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _))
  exact hnb.trans hnr

/-- **Real to nat.** -/
theorem sr2h2qcfzd_real {n k Λ : ℕ} (hn : 1 ≤ n) (hL : 64 ≤ Nat.log2 n + 1)
    (hΛ : (Λ : ℝ) ≤ 2 * (((Nat.log2 n + 1 : ℕ) : ℝ) ^ k *
      (n : ℝ) ^ ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ))) :
    Λ ≤ (Nat.log2 n + 1) ^ (k + 1) * srExpSizeExact n srCeilExp2Q := by
  have hnb := sr2h2qcfzd_nb32 hn
  have hL0 : (0 : ℝ) ≤ ((Nat.log2 n + 1 : ℕ) : ℝ) ^ k := by positivity
  have h1 : (Λ : ℝ) ≤ 64 * (((Nat.log2 n + 1 : ℕ) : ℝ) ^ k * (srExpSizeExact n srCeilExp2Q : ℝ)) := by
    calc (Λ : ℝ) ≤ 2 * (((Nat.log2 n + 1 : ℕ) : ℝ) ^ k * (n : ℝ) ^ ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ)) := hΛ
      _ ≤ 2 * (((Nat.log2 n + 1 : ℕ) : ℝ) ^ k * (32 * (srExpSizeExact n srCeilExp2Q : ℝ))) := by
          gcongr
      _ = _ := by ring
  have h64 : (64 : ℝ) ≤ ((Nat.log2 n + 1 : ℕ) : ℝ) := by exact_mod_cast hL
  have hs0 : (0 : ℝ) ≤ ((Nat.log2 n + 1 : ℕ) : ℝ) ^ k * (srExpSizeExact n srCeilExp2Q : ℝ) := by positivity
  have : (Λ : ℝ) ≤ (((Nat.log2 n + 1) ^ (k + 1) * srExpSizeExact n srCeilExp2Q : ℕ) : ℝ) := by
    push_cast
    rw [pow_succ]
    calc (Λ : ℝ) ≤ _ := h1
      _ ≤ ((Nat.log2 n + 1 : ℕ) : ℝ) * (((Nat.log2 n + 1 : ℕ) : ℝ) ^ k * (srExpSizeExact n srCeilExp2Q : ℝ)) :=
          mul_le_mul_of_nonneg_right h64 hs0
      _ = _ := by push_cast; ring
  exact_mod_cast this

/-- `srExpSizeExact` is at most `2^(3 lg)`. -/
theorem sr2h2qcfzd_s_le (n : ℕ) : srExpSizeExact n srCeilExp2Q ≤ 2 ^ (3 * Nat.log2 n) := by
  unfold srExpSizeExact
  exact Nat.pow_le_pow_right (by norm_num) (sr2h2qcfz_expo_bounds _).2.1

/-- **`X ≤ n^5`.** -/
theorem sr2h2qcfzd_X_le {n nT nE Λ K Q P : ℕ} (hL : 4 ≤ Nat.log2 n)
    (hE : nE ≤ n ^ 2 * 2 ^ (Nat.log2 n * 38 / 100))
    (hT : nT ≤ K * Q * 2 ^ (246 * Nat.log2 n / 100)) (hKQ : K * Q ≤ 2 ^ Nat.log2 n)
    (hΛ : Λ ≤ P * srExpSizeExact n srCeilExp2Q) (hP : P ≤ 2 ^ Nat.log2 n) :
    nT + nE + n * n + Λ ≤ n ^ 5 := by
  have hn0 : n ≠ 0 := by
    intro h; subst h; simp at hL
  have hm : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le hn0
  have hn4 : 4 ≤ n := by
    have : 2 ^ 4 ≤ 2 ^ Nat.log2 n := Nat.pow_le_pow_right (by norm_num) hL
    omega
  set m := 2 ^ Nat.log2 n with hmdef
  have hm3 : ∀ e, e ≤ 3 * Nat.log2 n → 2 ^ e ≤ m ^ 3 := by
    intro e he
    calc 2 ^ e ≤ 2 ^ (3 * Nat.log2 n) := Nat.pow_le_pow_right (by norm_num) he
      _ = m ^ 3 := by rw [hmdef, ← pow_mul, mul_comm]
  have h1 : nT ≤ n ^ 4 := by
    have h2 : 2 ^ (246 * Nat.log2 n / 100) ≤ m ^ 3 := hm3 _ (by omega)
    calc nT ≤ K * Q * 2 ^ (246 * Nat.log2 n / 100) := hT
      _ ≤ m * m ^ 3 := Nat.mul_le_mul hKQ h2
      _ = m ^ 4 := by ring
      _ ≤ n ^ 4 := Nat.pow_le_pow_left hm 4
  have h2 : nE ≤ n ^ 3 := by
    have h3 : 2 ^ (Nat.log2 n * 38 / 100) ≤ m := by
      rw [hmdef]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    calc nE ≤ n ^ 2 * 2 ^ (Nat.log2 n * 38 / 100) := hE
      _ ≤ n ^ 2 * n := Nat.mul_le_mul_left _ (h3.trans hm)
      _ = n ^ 3 := by ring
  have h3 : Λ ≤ n ^ 4 := by
    have := sr2h2qcfzd_s_le n
    have h5 : srExpSizeExact n srCeilExp2Q ≤ m ^ 3 := by
      refine this.trans ?_
      rw [hmdef, ← pow_mul, mul_comm]
    calc Λ ≤ P * srExpSizeExact n srCeilExp2Q := hΛ
      _ ≤ m * m ^ 3 := Nat.mul_le_mul hP h5
      _ = m ^ 4 := by ring
      _ ≤ n ^ 4 := Nat.pow_le_pow_left hm 4
  have h4 : n * n ≤ n ^ 4 := by
    calc n * n = n ^ 2 := by ring
      _ ≤ n ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h5 : n ^ 3 ≤ n ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h6 : 4 * n ^ 4 ≤ n ^ 5 := by
    calc 4 * n ^ 4 ≤ n * n ^ 4 := Nat.mul_le_mul_right _ hn4
      _ = n ^ 5 := by ring
  omega

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# Hub planner core, stage F RAM, part R: the rows (`ModSr2Hub2PlanQCoreFRamRFinal`)

Prefix `sr2h2qcfrr`. The list written by part R (`sr2h2qcfrrDl`) is the list of all rows of the
tuples `τ < nT` (`sr2h2qcfrrAll`), given that the edge table enumerates the rows.
-/

namespace APSPResearch.Modular.SharedRows

/-- The edge table (`ed q 0..4 = v', j, v, a, τ`, `sb q = sub j`) enumerates the rows of the tuples:
the rows of tuple `τ` are the images `((v, a), (v', sub j))` of the edges labelled `τ`. -/
def sr2h2qcfrrEnum {n nSub : ℕ} (nE nT : ℕ) (ed : ℕ → ℕ → ℕ) (sb : ℕ → ℕ)
    (R : ℕ → List ((Fin n × Fin nSub) × (Fin n × Fin nSub))) : Prop :=
  (∀ q < nE, ed q 4 < nT ∧ ed q 2 < n ∧ ed q 3 < nSub ∧ ed q 0 < n ∧ sb q < nSub) ∧
  ∀ τ < nT, ∀ x, x ∈ R τ ↔ ∃ q < nE, ed q 4 = τ ∧ x.1.1.val = ed q 2 ∧ x.1.2.val = ed q 3 ∧
    x.2.1.val = ed q 0 ∧ x.2.2.val = sb q

theorem sr2h2qcfrr_rec_mem_all {n nSub nE nT : ℕ} {ed : ℕ → ℕ → ℕ} {sb : ℕ → ℕ}
    {R : ℕ → List ((Fin n × Fin nSub) × (Fin n × Fin nSub))}
    (hE : sr2h2qcfrrEnum nE nT ed sb R) (y : List ℤ) :
    y ∈ sr2h2qcfrrRecList n nSub nE ed sb ↔ y ∈ sr2h2qcfrrAll nT R := by
  obtain ⟨hb, hR⟩ := hE
  constructor
  · intro hy
    obtain ⟨q, hq, rfl⟩ := sr2h2qcfrr_rec_mem hy
    obtain ⟨b0, b1, b2, b3, b4⟩ := hb q hq
    unfold sr2h2qcfrrAll
    simp only [List.mem_flatMap, List.mem_range, List.mem_map]
    refine ⟨ed q 4, b0, ((⟨ed q 2, b1⟩, ⟨ed q 3, b2⟩), (⟨ed q 0, b3⟩, ⟨sb q, b4⟩)), ?_, ?_⟩
    · exact (hR _ b0 _).2 ⟨q, hq, rfl, rfl, rfl, rfl, rfl⟩
    · rw [sr2h2qcfrrRaw_eq]; rfl
  · intro hy
    unfold sr2h2qcfrrAll at hy
    simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hy
    obtain ⟨τ, hτ, x, hx, rfl⟩ := hy
    obtain ⟨q, hq, h1, h2, h3, h4, h5⟩ := (hR τ hτ x).1 hx
    simp only [sr2h2qcfrrRecList, List.mem_map, List.mem_range]
    refine ⟨q, hq, ?_⟩
    rw [sr2h2qcfrrRaw_eq]
    simp only [sr2h2qcfrrRecQ, h1, h2, h3, h4, h5]

/-- **The rows written by part R.** -/
theorem sr2h2qcfrr_dl_eq {n nSub nE nT : ℕ} {ed : ℕ → ℕ → ℕ} {sb : ℕ → ℕ}
    {R : ℕ → List ((Fin n × Fin nSub) × (Fin n × Fin nSub))}
    (hE : sr2h2qcfrrEnum nE nT ed sb R)
    (hR : ∀ τ, (R τ).Pairwise fun x y => sr2h2qcfKey x < sr2h2qcfKey y) :
    sr2h2qcfrrDl n nSub nE ed sb = sr2h2qcfrrAll nT R :=
  sr2h2qcfrr_sort_dd nT R hR _ (sr2h2qcfrr_rec_mem_all hE)

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Part C time: the combined bound (`ModSr2Hub2PlanQCoreFRamZDMain`)

Prefix `sr2h2qcfzd`.
-/

namespace APSPResearch.Modular.SharedRows

/-- The tag of row `q` of `RD`. -/
def sr2h2qcfzdTq (RD : List (List ℤ)) (q : ℕ) : ℤ := (RD.getD q []).getD 0 0

/-- The block of row `q` of `RD`. -/
def sr2h2qcfzdBk (RD : List (List ℤ)) (q : ℕ) : ℕ := ((RD.getD q []).getD 1 0).toNat

theorem sr2h2qcfzd_flat_len {α : Type} (f : ℕ → List α) (nR : ℕ) :
    ((List.range nR).flatMap f).length = ∑ q ∈ Finset.range nR, (f q).length := by
  induction nR with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih, Finset.sum_range_succ]; simp

theorem sr2h2qcfzd_capp_len (t : ℤ) (run : List ℕ) : (sr2h2qcfcCApp t run).length = run.length := by
  simp [sr2h2qcfcCApp]

theorem sr2h2qcfzd_colL_len (nR : ℕ) (tq : ℕ → ℤ) (run : ℕ → List ℕ) :
    (sr2h2qcfcColL nR tq run).length = ∑ q ∈ Finset.range nR, (run q).length := by
  unfold sr2h2qcfcColL
  rw [sr2h2qcfzd_flat_len]
  simp [sr2h2qcfcColApp, sr2h2qcfzd_capp_len]

theorem sr2h2qcfzd_slL_len (nR : ℕ) (tq : ℕ → ℤ) (blk : ℕ → ℕ) (rd : ℕ → List ℕ) :
    (sr2h2qcfcSlL nR tq blk rd).length = ∑ q ∈ Finset.range nR, (sr2h2qcfcSlRd tq blk rd q).length := by
  unfold sr2h2qcfcSlL
  rw [sr2h2qcfzd_flat_len]
  simp [sr2h2qcfcSlApp, sr2h2qcfzd_capp_len]



end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# Stage F RAM, part Z: the edge table enumerates the rows (`ModSr2Hub2PlanQCoreFRamZEnum`)

Prefix `sr2h2qcfz`. `sr2h2qcfz_enum`: the edge words `ed q 0..4 = (v', j, v, a, tau)` of an edge list
`lst` with `lst.toFinset = sr2lcEdges ..` and `sb q = sub j` satisfy `sr2h2qcfrrEnum` for the rows
`sr2hpcRows`.
-/

namespace APSPResearch.Modular.SharedRows

/-- The five words of edge `q`. -/
def sr2h2qczEd {n nSub : ℕ} (etup : Sr2lcEdge n n nSub → ℕ) (lst : List (Sr2lcEdge n n nSub))
    (q f : ℕ) : ℕ :=
  match lst[q]? with
  | none => 0
  | some e => if f = 0 then e.1.val else if f = 1 then e.2.1.val else if f = 2 then e.2.2.1.val
      else if f = 3 then e.2.2.2.val else etup e

/-- The sub-pool of the donor name of edge `q`. -/
def sr2h2qczSb {n nSub : ℕ} (sub : Fin n → Fin nSub) (lst : List (Sr2lcEdge n n nSub))
    (q : ℕ) : ℕ :=
  match lst[q]? with
  | none => 0
  | some e => (sub e.2.1).val

theorem sr2h2qcfz_enum (E : Sr2PlanEnv) {nSub : ℕ} (sub : Fin E.x.n → Fin nSub)
    (Fr : Sr2hpxFr E nSub) (lab : Sr2lvtLab E.x.n E.x.n nSub)
    (lst : List (Sr2lcEdge E.x.n E.x.n nSub))
    (hl : lst.toFinset = sr2lcEdges (rootInstOfListInst E.x E.w) sub Fr.F)
    (hτ : ∀ x ∈ sr2lcEdges (rootInstOfListInst E.x E.w) sub Fr.F, lab.etup x < lab.nT) :
    sr2h2qcfrrEnum (n := E.x.n) (nSub := nSub) lst.length lab.nT (sr2h2qczEd lab.etup lst)
      (sr2h2qczSb sub lst) (sr2hpcRows E sub Fr lab) := by
  have hmem : ∀ e, e ∈ lst ↔ e ∈ sr2lcEdges (rootInstOfListInst E.x E.w) sub Fr.F := by
    intro e; rw [← hl, List.mem_toFinset]
  refine ⟨fun q hq => ?_, fun τ _ x => ?_⟩
  · have hg : lst[q]? = some lst[q] := List.getElem?_eq_getElem hq
    have := hτ _ ((hmem _).1 (List.getElem_mem hq))
    simp only [sr2h2qczEd, sr2h2qczSb, hg]
    exact ⟨by simpa using this, by simpa using (lst[q]).2.2.1.isLt,
      by simpa using (lst[q]).2.2.2.isLt, by simpa using (lst[q]).1.isLt,
      (sub (lst[q]).2.1).isLt⟩
  · rw [sr2h2qcf_mem_rows_iff]
    constructor
    · rintro ⟨e, he, ht, rfl⟩
      obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem ((hmem e).2 he)
      have hg : lst[q]? = some lst[q] := List.getElem?_eq_getElem hq
      refine ⟨q, hq, ?_⟩
      simp only [sr2h2qczEd, sr2h2qczSb, hg]
      simpa using ht
    · rintro ⟨q, hq, h4, h2, h3, h0, h1⟩
      have hg : lst[q]? = some lst[q] := List.getElem?_eq_getElem hq
      simp only [sr2h2qczEd, sr2h2qczSb, hg] at h4 h2 h3 h0 h1
      refine ⟨lst[q], (hmem _).1 (List.getElem_mem hq), by simpa using h4, ?_⟩
      obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x
      simp only at h2 h3 h0 h1 ⊢
      simp only [Prod.mk.injEq]
      refine ⟨⟨Fin.ext (by simpa using h2), Fin.ext (by simpa using h3)⟩,
        Fin.ext (by simpa using h0), Fin.ext (by simpa using h1)⟩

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


/-!
# Hub planner core, stage F RAM, part R: the blocks (`ModSr2Hub2PlanQCoreFRamRBlk`)

Prefix `sr2h2qcfrr`. The block heads written by part R (`sr2h2qcfrrBl`) are the records
`(τ, v, 0, 0, 0, 0)` for the blocks `v` of `sr2hp2cBlocks`-shape (`dedup` of `R.1` of the rows of `τ`),
tuple by tuple.
-/

namespace APSPResearch.Modular.SharedRows

/-- The block records: for each tuple, its blocks (distinct `R.1`). -/
def sr2h2qcfrrBlk {n nSub : ℕ} (nT : ℕ)
    (R : ℕ → List ((Fin n × Fin nSub) × (Fin n × Fin nSub))) : List (List ℤ) :=
  (List.range nT).flatMap fun τ =>
    (((R τ).map fun x => x.1.1).dedup).map fun v => [(τ : ℤ), (v.val : ℤ), 0, 0, 0, 0]

theorem sr2h2qcfrr_key_fst {n nSub : ℕ} {x y : (Fin n × Fin nSub) × (Fin n × Fin nSub)}
    (h : sr2h2qcfKey x ≤ sr2h2qcfKey y) : x.1.1.val ≤ y.1.1.val := by
  by_contra hc
  rw [not_le] at hc
  have hs : 0 < nSub := by have := x.1.2.isLt; omega
  have hD := sr2h2qcf_pKey_lt x.2
  have hD' := sr2h2qcf_pKey_lt y.2
  have ha := x.1.2.isLt
  have ha' := y.1.2.isLt
  unfold sr2h2qcfKey sr2h2qcfPKey at h hD hD'
  -- pk x.1 > pk y.1
  have h1 : y.1.1.val * nSub + y.1.2.val < x.1.1.val * nSub + x.1.2.val := by
    have : (y.1.1.val + 1) * nSub ≤ x.1.1.val * nSub := Nat.mul_le_mul_right _ hc
    nlinarith
  have h2 : (y.1.1.val * nSub + y.1.2.val + 1) * (n * nSub) ≤
      (x.1.1.val * nSub + x.1.2.val) * (n * nSub) := Nat.mul_le_mul_right _ h1
  nlinarith

theorem sr2h2qcfrr_prj_rec_le {n nSub : ℕ} {τ τ' : ℕ} {x y : (Fin n × Fin nSub) × (Fin n × Fin nSub)}
    (h : sr2h2qcfrrRec τ x < sr2h2qcfrrRec τ' y) :
    sr2h2qcfrrPrj (sr2h2qcfrrRec τ x) ≤ sr2h2qcfrrPrj (sr2h2qcfrrRec τ' y) := by
  have hle := sr2h2qcfrr_rec_le (le_of_lt h)
  simp only [sr2h2qcfrrPrj, sr2h2qcfrrRec, List.getD_cons_zero, List.getD_cons_succ]
  rcases hle with h1 | ⟨rfl, h2⟩
  · refine le_of_lt ?_
    change List.Lex (· < ·) _ _
    exact List.Lex.rel (by exact_mod_cast h1)
  · have h3 := sr2h2qcfrr_key_fst h2
    rcases h3.lt_or_eq with h4 | h4
    · refine le_of_lt ?_
      change List.Lex (· < ·) _ _
      exact List.Lex.cons (List.Lex.rel (by exact_mod_cast h4))
    · have : (x.1.1.val : ℤ) = y.1.1.val := by exact_mod_cast h4
      rw [this]

theorem sr2h2qcfrr_all_mem {n nSub nT : ℕ} {R : ℕ → List ((Fin n × Fin nSub) × (Fin n × Fin nSub))}
    {y : List ℤ} (h : y ∈ sr2h2qcfrrAll nT R) :
    ∃ τ < nT, ∃ x ∈ R τ, y = sr2h2qcfrrRec τ x := by
  unfold sr2h2qcfrrAll at h
  simp only [List.mem_flatMap, List.mem_range, List.mem_map] at h
  obtain ⟨τ, hτ, x, hx, rfl⟩ := h
  exact ⟨τ, hτ, x, hx, rfl⟩

theorem sr2h2qcfrr_prj_sorted {n nSub : ℕ} (nT : ℕ)
    (R : ℕ → List ((Fin n × Fin nSub) × (Fin n × Fin nSub)))
    (hR : ∀ τ, (R τ).Pairwise fun x y => sr2h2qcfKey x < sr2h2qcfKey y) :
    ((sr2h2qcfrrAll nT R).map sr2h2qcfrrPrj).Pairwise (· ≤ ·) := by
  rw [List.pairwise_map]
  refine (sr2h2qcfrr_all_sorted nT R hR).imp_of_mem fun {a b} ha hb hab => ?_
  obtain ⟨τ, -, x, -, rfl⟩ := sr2h2qcfrr_all_mem ha
  obtain ⟨τ', -, y, -, rfl⟩ := sr2h2qcfrr_all_mem hb
  exact sr2h2qcfrr_prj_rec_le hab

theorem sr2h2qcfrr_blk_sorted {n nSub : ℕ} (nT : ℕ)
    (R : ℕ → List ((Fin n × Fin nSub) × (Fin n × Fin nSub)))
    (hR : ∀ τ, (R τ).Pairwise fun x y => sr2h2qcfKey x < sr2h2qcfKey y) :
    (sr2h2qcfrrBlk nT R).Pairwise (· < ·) := by
  unfold sr2h2qcfrrBlk
  rw [List.pairwise_flatMap]
  refine ⟨fun τ _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    have h1 : ((R τ).map fun x => x.1.1).Pairwise (fun a b => a.val ≤ b.val) := by
      rw [List.pairwise_map]
      exact (hR τ).imp fun h => sr2h2qcfrr_key_fst h.le
    have h2 := (h1.sublist (List.dedup_sublist _))
    have h3 := List.nodup_dedup ((R τ).map fun x => x.1.1)
    rw [List.Nodup] at h3
    refine (h2.and h3).imp fun {a b} hab => ?_
    obtain ⟨hle, hne⟩ := hab
    have : a.val < b.val := lt_of_le_of_ne hle (fun h => hne (Fin.ext h))
    change List.Lex (· < ·) _ _
    exact List.Lex.cons (List.Lex.rel (by exact_mod_cast this))
  · refine List.pairwise_lt_range.imp_of_mem fun {a b} ha hb hab => ?_
    intro z hz w hw
    simp only [List.mem_map] at hz hw
    obtain ⟨v, -, rfl⟩ := hz
    obtain ⟨v', -, rfl⟩ := hw
    change List.Lex (· < ·) _ _
    exact List.Lex.rel (by exact_mod_cast hab)

/-- **The blocks written by part R.** -/
theorem sr2h2qcfrr_bl_eq {n nSub nE nT : ℕ} {ed : ℕ → ℕ → ℕ} {sb : ℕ → ℕ}
    {R : ℕ → List ((Fin n × Fin nSub) × (Fin n × Fin nSub))}
    (hE : sr2h2qcfrrEnum nE nT ed sb R)
    (hR : ∀ τ, (R τ).Pairwise fun x y => sr2h2qcfKey x < sr2h2qcfKey y) :
    sr2h2qcfrrBl n nSub nE ed sb = sr2h2qcfrrBlk nT R := by
  unfold sr2h2qcfrrBl
  rw [sr2h2qcfrr_dl_eq hE hR]
  refine sr2h2qcfrr_dd_eq _ _ (sr2h2qcfrr_prj_sorted nT R hR) (sr2h2qcfrr_blk_sorted nT R hR)
    fun y => ?_
  simp only [List.mem_map, sr2h2qcfrrBlk, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨τ, hτ, x, hx, rfl⟩ := sr2h2qcfrr_all_mem hr
    refine ⟨τ, hτ, x.1.1, ?_, ?_⟩
    · rw [List.mem_dedup]; exact List.mem_map.2 ⟨x, hx, rfl⟩
    · simp [sr2h2qcfrrPrj, sr2h2qcfrrRec]
  · rintro ⟨τ, hτ, v, hv, rfl⟩
    rw [List.mem_dedup] at hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
    refine ⟨sr2h2qcfrrRec τ x, ?_, ?_⟩
    · unfold sr2h2qcfrrAll
      simp only [List.mem_flatMap, List.mem_range, List.mem_map]
      exact ⟨τ, hτ, x, hx, rfl⟩
    · simp [sr2h2qcfrrPrj, sr2h2qcfrrRec]

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, stage F, part K: a counting loop with per-round time (`ModSr2Hub2PlanQCoreFRamKLoop`)

Prefix `sr2h2qcfkl`. `sr2h2qcfkl_forVar` is `Ends.for` with a round bound `b j` that depends on the
round (the sum of the bounds is what the time pays).
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qcfkl_forVar {lim : Limits} {P : Program} {d : ℕ} {σ : State} {i : ℕ} {hi : Expr}
    {body : Stmt} {T : ℕ} {Q : State → Prop}
    (I : ℕ → State → Prop) (n : ℕ) (b : ℕ → ℕ)
    (start : I 0 { σ with loc := Function.update σ.loc i 0 })
    (round : ∀ (j : ℕ) (σ : State), j < n → σ.loc i = j → I j σ → Ends lim P d body σ (b j) fun σ' =>
      σ'.loc i = j ∧ I (j + 1) { σ' with loc := Function.update σ'.loc i ((j : ℤ) + 1) })
    (done : ∀ σ : State, σ.loc i = n → I n σ → Q σ)
    (bound : ∀ (j : ℕ) (σ : State), j ≤ n → σ.loc i = j → I j σ → hi.Safe lim σ ∧ hi.val σ = n)
    (hn : (n : ℤ) ≤ lim.word)
    (hT : ∑ j ∈ Finset.range n, (hi.cost + b j + 7) + hi.cost + 5 ≤ T) :
    Ends lim P d (Stmt.for i hi body) σ T Q := by
  have h0 : (0 : ℤ) ≤ lim.word := le_trans (Int.natCast_nonneg n) hn
  refine Ends.seq 2 (∑ j ∈ Finset.range n, (hi.cost + b j + 7) + hi.cost + 3)
    (Ends.set (by simpa using h0) (by simp) ?_) (by omega)
  refine (Ends.while (fun j σ => σ.loc i = j ∧ I j σ) n (fun j => b j + 4)
    ⟨by simp, by simpa using start⟩ ?_ ?_).mono ?_ (fun _ h => h)
  · rintro j σ hj ⟨hc, hI⟩
    obtain ⟨hs, hv⟩ := bound j σ hj.le hc hI
    refine ⟨⟨trivial, hs⟩, ?_, Ends.seq (b j) 4 ((round j σ hj hc hI).mono le_rfl ?_) le_rfl⟩
    · change σ.loc i < hi.val σ
      rw [hc, hv]
      exact_mod_cast hj
    · rintro σ' ⟨hc', hI'⟩
      have hval : (v i +' k 1).val σ' = (j : ℤ) + 1 := by simp [hc']
      have hj' : (j : ℤ) + 1 ≤ n := by exact_mod_cast hj
      refine Ends.set ⟨trivial, ?_, ?_⟩ (by simp) ⟨?_, ?_⟩
      · change ((1 : ℕ) : ℤ) ≤ lim.word
        push_cast
        omega
      · change |(v i +' k 1).val σ'| ≤ lim.word
        rw [hval, abs_of_nonneg (by omega)]
        omega
      · simp [hc']
      · rw [hval]
        exact hI'
  · rintro σ ⟨hc, hI⟩
    obtain ⟨hs, hv⟩ := bound n σ le_rfl hc hI
    refine ⟨⟨trivial, hs⟩, ?_, done σ hc hI⟩
    change ¬ σ.loc i < hi.val σ
    rw [hc, hv]
    exact lt_irrefl _
  · have : ∑ j ∈ Finset.range n, ((v i <' hi).cost + 1 + (b j + 4)) =
        ∑ j ∈ Finset.range n, (hi.cost + b j + 7) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Cond.cost, Expr.cost]; omega
    rw [this]
    simp only [Cond.cost, Expr.cost]
    omega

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


/-!
# Hub planner core, stage F, part K, stage G: the pair loop (`ModSr2Hub2PlanQCoreFRamKGLoop`)

Prefix `sr2h2qcfgl`. A double loop `for v < n, for j < n` (locals 8, 9; bound `v 1`), with the
round `body` run for the pairs in row-major order `t = v n + j`. The locals are the eight
arguments `[a0, n, a2, …, a7]`, then `v, j` and three scratch locals (10 to 12), then `R`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The locals of the pair loop. -/
def sr2h2qcfglL (a0 n a2 a3 a4 a5 a6 a7 v j x10 x11 x12 : ℤ) (R : List ℤ) : List ℤ :=
  [a0, n, a2, a3, a4, a5, a6, a7, v, j, x10, x11, x12] ++ R

/-- The time of the pair loop. -/
def sr2h2qcfglT (n b : ℕ) : ℕ := n * (n * (b + 8) + 14) + 6

section Run
variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
/-- **The pair loop.** -/
theorem sr2h2qcfgl_pair {a0 a2 a3 a4 a5 a6 a7 : ℤ} {n : ℕ} (R : List ℤ) {body : Stmt} {b : ℕ}
    (Q : ℕ → (ℕ → ℤ) → Prop) (hn : (n : ℤ) ≤ lim.word)
    (round : ∀ (vr jc : ℕ) (x10 x11 x12 : ℤ) (μ : ℕ → ℤ), vr < n → jc < n → Q (vr * n + jc) μ →
      Ends lim P d body ⟨frame (sr2h2qcfglL a0 n a2 a3 a4 a5 a6 a7 vr jc x10 x11 x12 R), μ⟩ b
        fun σ' => ∃ y10 y11 y12 : ℤ,
          σ'.loc = frame (sr2h2qcfglL a0 n a2 a3 a4 a5 a6 a7 vr jc y10 y11 y12 R) ∧
            Q (vr * n + jc + 1) σ'.mem)
    (x8 x9 x10 x11 x12 : ℤ) (μ : ℕ → ℤ) (h0 : Q 0 μ) :
    Ends lim P d (Stmt.for 8 (v 1) (Stmt.for 9 (v 1) body))
      ⟨frame (sr2h2qcfglL a0 n a2 a3 a4 a5 a6 a7 x8 x9 x10 x11 x12 R), μ⟩ (sr2h2qcfglT n b)
      fun σ' => ∃ y9 y10 y11 y12 : ℤ,
        σ'.loc = frame (sr2h2qcfglL a0 n a2 a3 a4 a5 a6 a7 n y9 y10 y11 y12 R) ∧ Q (n * n) σ'.mem := by
  have h1 : ∀ (σ : State) (vr jc : ℤ) (y10 y11 y12 : ℤ),
      σ.loc = frame (sr2h2qcfglL a0 n a2 a3 a4 a5 a6 a7 vr jc y10 y11 y12 R) →
        (v 1).Safe lim σ ∧ (v 1).val σ = n := by
    intro σ vr jc y10 y11 y12 hl
    simp [Expr.Safe, Expr.val, hl, sr2h2qcfglL, frame]
  refine sr2h2qcfkl_forVar (fun vr σ => ∃ x9 y10 y11 y12 : ℤ,
      σ.loc = frame (sr2h2qcfglL a0 n a2 a3 a4 a5 a6 a7 vr x9 y10 y11 y12 R) ∧ Q (vr * n) σ.mem)
    n (fun _ => n * (b + 8) + 6) ?_ ?_ ?_ ?_ hn ?_
  rotate_left 4
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost, sr2h2qcfglT]
    nlinarith
  · refine ⟨x9, x10, x11, x12, ?_, by simpa using h0⟩
    rw [update_frame_setLocal]
    simp [sr2h2qcfglL, setLocal]
  · rintro vr σ hv h8 ⟨x9', y10, y11, y12, hl, hQ⟩
    obtain ⟨σl, σm⟩ := σ
    dsimp only at hl hQ h8
    subst hl
    have hin : Ends lim P d (Stmt.for 9 (v 1) body)
        ⟨frame (sr2h2qcfglL a0 n a2 a3 a4 a5 a6 a7 vr x9' y10 y11 y12 R), σm⟩ (n * (b + 8) + 6)
        (fun σ => ∃ y10 y11 y12 : ℤ,
          σ.loc = frame (sr2h2qcfglL a0 n a2 a3 a4 a5 a6 a7 vr n y10 y11 y12 R) ∧
            Q (vr * n + n) σ.mem) := by
      refine sr2h2qcfkl_forVar (fun jc σ => ∃ y10 y11 y12 : ℤ,
        σ.loc = frame (sr2h2qcfglL a0 n a2 a3 a4 a5 a6 a7 vr jc y10 y11 y12 R) ∧
          Q (vr * n + jc) σ.mem)
        n (fun _ => b) ?_ ?_ ?_ ?_ hn ?_
      rotate_left 4
      · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]
        nlinarith
      · refine ⟨y10, y11, y12, ?_, by simpa using hQ⟩
        rw [update_frame_setLocal]
        simp [sr2h2qcfglL, setLocal]
      · rintro jc σ hj h9 ⟨z10, z11, z12, hl2, hQ2⟩
        obtain ⟨σl2, σm2⟩ := σ
        dsimp only at hl2 hQ2 h9
        subst hl2
        refine (round vr jc z10 z11 z12 σm2 hv hj hQ2).mono le_rfl ?_
        rintro σ' ⟨w10, w11, w12, hl3, hQ3⟩
        refine ⟨by rw [hl3]; simp [sr2h2qcfglL, frame], w10, w11, w12, ?_, hQ3⟩
        rw [hl3, update_frame_setLocal]
        simp [sr2h2qcfglL, setLocal]
      · rintro σ h9 ⟨z10, z11, z12, hl2, hQ2⟩
        exact ⟨z10, z11, z12, hl2, hQ2⟩
      · rintro jc σ hj h9 ⟨z10, z11, z12, hl2, hQ2⟩
        exact h1 σ vr jc z10 z11 z12 hl2
    refine hin.mono le_rfl ?_
    rintro σ' ⟨w10, w11, w12, hl3, hQ3⟩
    refine ⟨by rw [hl3]; simp [sr2h2qcfglL, frame], n, w10, w11, w12, ?_, ?_⟩
    · rw [hl3, update_frame_setLocal]
      simp [sr2h2qcfglL, setLocal]
    · rw [show (vr + 1) * n = vr * n + n by ring]; exact hQ3
  · rintro σ h8 ⟨x9', y10, y11, y12, hl, hQ⟩
    exact ⟨x9', y10, y11, y12, by rw [hl], hQ⟩
  · rintro vr σ hv h8 ⟨x9', y10, y11, y12, hl, hQ⟩
    exact h1 σ vr x9' y10 y11 y12 hl

end Run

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


/-!
# Hub planner core, stage F, part K, stage G: pure counting sort (`ModSr2Hub2PlanQCoreFRamKGMath`)

Prefix `sr2h2qcfg`. Pairs `q = v n + j < n²` (row-major), `D q = lo (q+1) - lo q` (the size of the
cell `(v, j)`), `Key q = v nSub + sb j`. `Cl t key` = the pairs `q < t` with `D q > 0` and key `key`,
`cnt t key` its length, `pre k = Σ_{key < k} cnt (n n) key`.
-/

namespace APSPResearch.Modular.SharedRows

/-- The cell size of pair `q`. -/
def sr2h2qcfgD (lo : ℕ → ℕ) (q : ℕ) : ℕ := lo (q + 1) - lo q

/-- The key of pair `q`. -/
def sr2h2qcfgKey (n nSub : ℕ) (sb : ℕ → ℕ) (q : ℕ) : ℕ := (q / n) * nSub + sb (q % n)

/-- The pairs below `t` of nonempty cells with key `key`. -/
def sr2h2qcfgCl (lo : ℕ → ℕ) (n nSub : ℕ) (sb : ℕ → ℕ) (t key : ℕ) : List ℕ :=
  (List.range t).filter fun q => decide (0 < sr2h2qcfgD lo q ∧ sr2h2qcfgKey n nSub sb q = key)

/-- The count of those. -/
def sr2h2qcfgCnt (lo : ℕ → ℕ) (n nSub : ℕ) (sb : ℕ → ℕ) (t key : ℕ) : ℕ :=
  (sr2h2qcfgCl lo n nSub sb t key).length

/-- The offsets: the number of cells of the keys below `k`. -/
def sr2h2qcfgPre (lo : ℕ → ℕ) (n nSub : ℕ) (sb : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, sr2h2qcfgCnt lo n nSub sb (n * n) i

variable (lo : ℕ → ℕ) (n nSub : ℕ) (sb : ℕ → ℕ)

theorem sr2h2qcfg_cl_succ (t key : ℕ) :
    sr2h2qcfgCl lo n nSub sb (t + 1) key = sr2h2qcfgCl lo n nSub sb t key ++
      (if 0 < sr2h2qcfgD lo t ∧ sr2h2qcfgKey n nSub sb t = key then [t] else []) := by
  unfold sr2h2qcfgCl
  rw [List.range_succ, List.filter_append]
  congr 1
  by_cases h : 0 < sr2h2qcfgD lo t ∧ sr2h2qcfgKey n nSub sb t = key <;> simp [h]

theorem sr2h2qcfg_cnt_succ (t key : ℕ) :
    sr2h2qcfgCnt lo n nSub sb (t + 1) key = sr2h2qcfgCnt lo n nSub sb t key +
      (if 0 < sr2h2qcfgD lo t ∧ sr2h2qcfgKey n nSub sb t = key then 1 else 0) := by
  unfold sr2h2qcfgCnt
  rw [sr2h2qcfg_cl_succ, List.length_append]
  split_ifs <;> simp

theorem sr2h2qcfg_cnt_zero (key : ℕ) : sr2h2qcfgCnt lo n nSub sb 0 key = 0 := by
  simp [sr2h2qcfgCnt, sr2h2qcfgCl]

theorem sr2h2qcfg_cnt_mono {t N : ℕ} (h : t ≤ N) (key : ℕ) :
    sr2h2qcfgCnt lo n nSub sb t key ≤ sr2h2qcfgCnt lo n nSub sb N key := by
  induction N, h using Nat.le_induction with
  | base => exact le_rfl
  | succ N _ ih => rw [sr2h2qcfg_cnt_succ]; omega

/-- A pair of key `key` not yet counted leaves room. -/
theorem sr2h2qcfg_cnt_lt {t N : ℕ} (h : t < N) (key : ℕ)
    (hs : 0 < sr2h2qcfgD lo t ∧ sr2h2qcfgKey n nSub sb t = key) :
    sr2h2qcfgCnt lo n nSub sb t key < sr2h2qcfgCnt lo n nSub sb N key := by
  have h1 := sr2h2qcfg_cnt_mono lo n nSub sb (Nat.succ_le_of_lt h) key
  rw [sr2h2qcfg_cnt_succ, if_pos hs] at h1
  omega

theorem sr2h2qcfg_pre_succ (k : ℕ) :
    sr2h2qcfgPre lo n nSub sb (k + 1) =
      sr2h2qcfgPre lo n nSub sb k + sr2h2qcfgCnt lo n nSub sb (n * n) k := by
  simp [sr2h2qcfgPre, Finset.sum_range_succ]

theorem sr2h2qcfg_pre_zero : sr2h2qcfgPre lo n nSub sb 0 = 0 := by simp [sr2h2qcfgPre]

theorem sr2h2qcfg_pre_mono {k k' : ℕ} (h : k ≤ k') :
    sr2h2qcfgPre lo n nSub sb k ≤ sr2h2qcfgPre lo n nSub sb k' :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

/-- The keys are below `n * nSub`. -/
theorem sr2h2qcfg_key_lt {q : ℕ} (hq : q < n * n) (hs : ∀ j, sb j < nSub) :
    sr2h2qcfgKey n nSub sb q < n * nSub := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hq
    · exact h
  have h1 : q / n < n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hq)
  have h2 := hs (q % n)
  unfold sr2h2qcfgKey
  calc q / n * nSub + sb (q % n) < q / n * nSub + nSub := by omega
    _ = (q / n + 1) * nSub := by ring
    _ ≤ n * nSub := Nat.mul_le_mul_right _ h1

theorem sr2h2qcfg_sum_le (hs : ∀ j, sb j < nSub) (K : ℕ) (hK : n * nSub ≤ K) (t : ℕ)
    (ht : t ≤ n * n) :
    ∑ i ∈ Finset.range K, sr2h2qcfgCnt lo n nSub sb t i ≤ t := by
  induction t with
  | zero => simp [sr2h2qcfg_cnt_zero]
  | succ t ih =>
    have ih := ih (by omega)
    have e : ∀ i, sr2h2qcfgCnt lo n nSub sb (t + 1) i = sr2h2qcfgCnt lo n nSub sb t i +
        (if 0 < sr2h2qcfgD lo t ∧ sr2h2qcfgKey n nSub sb t = i then 1 else 0) :=
      fun i => sr2h2qcfg_cnt_succ lo n nSub sb t i
    simp only [e, Finset.sum_add_distrib]
    have h2 : ∑ i ∈ Finset.range K,
        (if 0 < sr2h2qcfgD lo t ∧ sr2h2qcfgKey n nSub sb t = i then 1 else 0) ≤ 1 := by
      by_cases hp : 0 < sr2h2qcfgD lo t
      · simp only [hp, true_and]
        rw [Finset.sum_ite_eq]
        split_ifs <;> omega
      · simp [hp]
    omega

theorem sr2h2qcfg_pre_le (hs : ∀ j, sb j < nSub) :
    sr2h2qcfgPre lo n nSub sb (n * nSub) ≤ n * n :=
  sr2h2qcfg_sum_le lo n nSub sb hs (n * nSub) le_rfl (n * n) le_rfl

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, stage F, part K, stage G: code and layout (`ModSr2Hub2PlanQCoreFRamKGDef`)

Prefix `sr2h2qcfg`. The cell index by counting sort. Args `[0 LO, 1 n, 2 nSub, 3 SB, 4 CO, 5 CJ,
6 CM, 7 POS]`. `LO` holds `lo q` (`q ≤ n n`; the CSR offsets of the donor cells, `lo (v n + j)`),
`SB[j] = sub j`. Output: `CO[k]` for `k ≤ nK = n nSub` (`CO[key]` = start of key `key`), `CJ[p]` the
name `j` and `CM[p]` the size of the cell number `p` (cells ordered by key, then `j`). Scratch:
`POS` (`nK` words). Locals: `8, 9` pair, `10 d`, `11 key`, `12 p`, `13` loop, `14 nK`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The size of the cell of the pair `(v 8, v 9)`. -/
def sr2h2qcfgDe : Expr :=
  M (v 0 +' v 8 *' v 1 +' v 9 +' k 1) -' M (v 0 +' v 8 *' v 1 +' v 9)

/-- The key of the pair. -/
def sr2h2qcfgKe : Expr := v 8 *' v 2 +' M (v 3 +' v 9)

def sr2h2qcfgZero : Stmt :=
  Stmt.for 13 (v 14 +' k 1) (.store (v 4 +' v 13) (k 0))

def sr2h2qcfgCntR : Stmt :=
  .set 10 sr2h2qcfgDe ;;
  .ite (k 0 <' v 10)
    (.set 11 sr2h2qcfgKe ;;
      .store (v 4 +' v 11 +' k 1) (M (v 4 +' v 11 +' k 1) +' k 1))
    .skip

def sr2h2qcfgCount : Stmt := Stmt.for 8 (v 1) (Stmt.for 9 (v 1) sr2h2qcfgCntR)

def sr2h2qcfgPref : Stmt :=
  Stmt.for 13 (v 14)
    (.store (v 4 +' v 13 +' k 1) (M (v 4 +' v 13 +' k 1) +' M (v 4 +' v 13)))

def sr2h2qcfgCopy : Stmt :=
  Stmt.for 13 (v 14) (.store (v 7 +' v 13) (M (v 4 +' v 13)))

def sr2h2qcfgFillR : Stmt :=
  .set 10 sr2h2qcfgDe ;;
  .ite (k 0 <' v 10)
    (.set 11 sr2h2qcfgKe ;;
      .set 12 (M (v 7 +' v 11)) ;;
      .store (v 7 +' v 11) (v 12 +' k 1) ;;
      .store (v 5 +' v 12) (v 9) ;;
      .store (v 6 +' v 12) (v 10))
    .skip

def sr2h2qcfgFill : Stmt := Stmt.for 8 (v 1) (Stmt.for 9 (v 1) sr2h2qcfgFillR)

/-- The body. -/
def sr2h2qcfgBody : Stmt :=
  .set 14 (v 1 *' v 2) ;; sr2h2qcfgZero ;; sr2h2qcfgCount ;; sr2h2qcfgPref ;;
  sr2h2qcfgCopy ;; sr2h2qcfgFill ;; .set 0 (k 0)

/-- Layout and data. -/
structure Sr2h2qcfgP (lim : Limits) where
  LO : ℕ
  n : ℕ
  nSub : ℕ
  SB : ℕ
  CO : ℕ
  CJ : ℕ
  CM : ℕ
  POS : ℕ
  lo : ℕ → ℕ
  sb : ℕ → ℕ
  μ0 : ℕ → ℤ

namespace Sr2h2qcfgP
variable {lim : Limits} (q : Sr2h2qcfgP lim)

def nK : ℕ := q.n * q.nSub
def N : ℕ := q.n * q.n

/-- The output regions. -/
def Out (a : ℕ) : Prop :=
  (q.CO ≤ a ∧ a < q.CO + q.nK + 1) ∨ (q.POS ≤ a ∧ a < q.POS + q.nK) ∨
    (q.CJ ≤ a ∧ a < q.CJ + q.N) ∨ (q.CM ≤ a ∧ a < q.CM + q.N)

structure Ok : Prop where
  sw : (lim.space : ℤ) ≤ lim.word
  c100 : (100 : ℤ) ≤ lim.word
  mLo : ∀ t ≤ q.N, q.μ0 (q.LO + t) = (q.lo t : ℤ)
  mono : ∀ t < q.N, q.lo t ≤ q.lo (t + 1)
  loW : ∀ t ≤ q.N, (q.lo t : ℤ) ≤ lim.word
  mSb : ∀ j < q.n, q.μ0 (q.SB + j) = (q.sb j : ℤ)
  sbl : ∀ j, q.sb j < q.nSub
  spLO : q.LO + q.N + 1 ≤ lim.space
  spSB : q.SB + q.n ≤ lim.space
  spCO : q.CO + q.nK + 1 ≤ lim.space
  spPOS : q.POS + q.nK ≤ lim.space
  spCJ : q.CJ + q.N ≤ lim.space
  spCM : q.CM + q.N ≤ lim.space
  dLO : ∀ a, q.LO ≤ a → a < q.LO + q.N + 1 → ¬ q.Out a
  dSB : ∀ a, q.SB ≤ a → a < q.SB + q.n → ¬ q.Out a
  dCP : q.CO + q.nK + 1 ≤ q.POS ∨ q.POS + q.nK ≤ q.CO
  dCJ : q.CO + q.nK + 1 ≤ q.CJ ∨ q.CJ + q.N ≤ q.CO
  dCM : q.CO + q.nK + 1 ≤ q.CM ∨ q.CM + q.N ≤ q.CO
  dPJ : q.POS + q.nK ≤ q.CJ ∨ q.CJ + q.N ≤ q.POS
  dPM : q.POS + q.nK ≤ q.CM ∨ q.CM + q.N ≤ q.POS
  dJM : q.CJ + q.N ≤ q.CM ∨ q.CM + q.N ≤ q.CJ
  hW : (q.n : ℤ) + q.nSub + q.N + q.nK + 100 ≤ lim.word

end Sr2h2qcfgP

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


/-!
# Hub planner core, stage F, part K, stage G: zero and count passes (`ModSr2Hub2PlanQCoreFRamKGP1`)
-/

namespace APSPResearch.Modular.SharedRows

open Light

namespace Sr2h2qcfgP
variable {lim : Limits} (q : Sr2h2qcfgP lim)

/-- The locals. -/
def Lc (x8 x9 x10 x11 x12 kk nk : ℤ) : List ℤ :=
  sr2h2qcfglL q.LO q.n q.nSub q.SB q.CO q.CJ q.CM q.POS x8 x9 x10 x11 x12 [kk, nk]

/-- Memory outside the output regions is the initial one. -/
def Fr (μ : ℕ → ℤ) : Prop := ∀ a, ¬ q.Out a → μ a = q.μ0 a

theorem Fr.upd {q : Sr2h2qcfgP lim} {μ : ℕ → ℤ} (h : q.Fr μ) {a : ℕ} (ha : q.Out a) (x : ℤ) :
    q.Fr (Function.update μ a x) := by
  intro b hb
  rw [Function.update_of_ne (by rintro rfl; exact hb ha)]
  exact h b hb

end Sr2h2qcfgP

section Zero
variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
/-- **The zero pass**: `CO[0 .. nK]` is cleared. -/
theorem sr2h2qcfg_zero_ends (q : Sr2h2qcfgP lim) (hok : q.Ok) (x8 x9 x10 x11 x12 kk : ℤ)
    (μ : ℕ → ℤ) (hF : q.Fr μ) :
    Ends lim P d sr2h2qcfgZero ⟨frame (q.Lc x8 x9 x10 x11 x12 kk (q.nK : ℤ)), μ⟩
      (22 * (q.nK + 1) + 8)
      fun σ' => ∃ kk' : ℤ, σ'.loc = frame (q.Lc x8 x9 x10 x11 x12 kk' (q.nK : ℤ)) ∧
        q.Fr σ'.mem ∧ ∀ i ≤ q.nK, σ'.mem (q.CO + i) = 0 := by
  obtain ⟨hsw, h100, mLo, mono, loW, mSb, sbl, spLO, spSB, spCO, spPOS, spCJ, spCM, dLO, dSB, dCP,
    dCJ, dCM, dPJ, dPM, dJM, hW⟩ := hok
  unfold sr2h2qcfgZero
  refine sr2h2qcfkl_forVar (fun j σ => σ.loc = frame (q.Lc x8 x9 x10 x11 x12 j (q.nK : ℤ)) ∧
      q.Fr σ.mem ∧ ∀ i < j, σ.mem (q.CO + i) = 0) (q.nK + 1) (fun _ => 12) ?_ ?_ ?_ ?_ (by omega) ?_
  rotate_left 4
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]
    omega
  · refine ⟨?_, hF, fun i hi => absurd hi (by omega)⟩
    rw [update_frame_setLocal]
    simp [Sr2h2qcfgP.Lc, sr2h2qcfglL, setLocal]
  · rintro j σ hj h13 ⟨hl, hFr, hz⟩
    obtain ⟨σl, σm⟩ := σ
    dsimp only at hl hFr hz h13
    subst hl
    have hb : ((q.CO : ℤ) + (j : ℤ)).toNat = q.CO + j := by omega
    light_store (q.CO + j) ((0 : ℕ) : ℤ) using hb, Sr2h2qcfgP.Lc, sr2h2qcfglL
    refine ⟨by simp [Sr2h2qcfgP.Lc, sr2h2qcfglL, frame], ?_, ?_, ?_⟩
    · rw [update_frame_setLocal]
      simp [Sr2h2qcfgP.Lc, sr2h2qcfglL, setLocal]
    · exact hFr.upd (Or.inl ⟨by omega, by omega⟩) _
    · intro i hi
      show Function.update σm (q.CO + j) ((0 : ℕ) : ℤ) (q.CO + i) = 0
      by_cases hij : i = j
      · subst hij; simp
      · rw [Function.update_of_ne (by omega)]
        exact hz i (by omega)
  · rintro σ h13 ⟨hl, hFr, hz⟩
    exact ⟨_, hl, hFr, fun i hi => hz i (by omega)⟩
  · rintro j σ hj h13 ⟨hl, hFr, hz⟩
    have h14 : σ.loc 14 = (q.nK : ℤ) := by rw [hl]; simp [Sr2h2qcfgP.Lc, sr2h2qcfglL, frame]
    simp [Expr.Safe, Expr.val, h14]
    exact ⟨by omega, abs_le.2 ⟨by omega, by omega⟩⟩

end Zero


theorem sr2h2qcfg_div_mod (vr jc n : ℕ) (hj : jc < n) : (vr * n + jc) / n = vr ∧ (vr * n + jc) % n = jc :=
  (Nat.div_mod_unique (by omega)).2 ⟨by ring, hj⟩

theorem sr2h2qcfg_pair_lt {vr jc n : ℕ} (hv : vr < n) (hj : jc < n) : vr * n + jc + 1 ≤ n * n := by
  have : (vr + 1) * n ≤ n * n := Nat.mul_le_mul_right _ hv
  nlinarith

namespace Sr2h2qcfgP
variable {lim : Limits} (q : Sr2h2qcfgP lim)

/-- The count-pass invariant after `t` pairs. -/
def CntI (t : ℕ) (μ : ℕ → ℤ) : Prop :=
  q.Fr μ ∧ μ q.CO = 0 ∧ ∀ k < q.nK, μ (q.CO + k + 1) = (sr2h2qcfgCnt q.lo q.n q.nSub q.sb t k : ℕ)

theorem key_eq (vr jc : ℕ) (hj : jc < q.n) :
    sr2h2qcfgKey q.n q.nSub q.sb (vr * q.n + jc) = vr * q.nSub + q.sb jc := by
  have := sr2h2qcfg_div_mod vr jc q.n hj
  unfold sr2h2qcfgKey; rw [this.1, this.2]

end Sr2h2qcfgP

section Count
variable {lim : Limits} {P : Program} {d : ℕ}

/-- The two reads of the offsets. -/
theorem sr2h2qcfg_read_lo (q : Sr2h2qcfgP lim) (hok : q.Ok) {vr jc : ℕ} (hv : vr < q.n)
    (hj : jc < q.n) {μ : ℕ → ℤ} (hF : q.Fr μ) :
    μ (q.LO + (vr * q.n + jc)) = (q.lo (vr * q.n + jc) : ℤ) ∧
      μ (q.LO + (vr * q.n + jc + 1)) = (q.lo (vr * q.n + jc + 1) : ℤ) := by
  have h1 := sr2h2qcfg_pair_lt hv hj
  have hN : q.N = q.n * q.n := rfl
  refine ⟨?_, ?_⟩
  · rw [hF _ (hok.dLO _ (by omega) (by omega))]; exact hok.mLo _ (by omega)
  · rw [hF _ (hok.dLO _ (by omega) (by omega))]; exact hok.mLo _ (by omega)

set_option maxHeartbeats 8000000 in
/-- **One round of the count pass.** -/
theorem sr2h2qcfg_cnt_round (q : Sr2h2qcfgP lim) (hok : q.Ok) (vr jc : ℕ) (x10 x11 x12 kk : ℤ)
    (μ : ℕ → ℤ) (hv : vr < q.n) (hj : jc < q.n) (hQ : q.CntI (vr * q.n + jc) μ) :
    Ends lim P d sr2h2qcfgCntR ⟨frame (q.Lc vr jc x10 x11 x12 kk (q.nK : ℤ)), μ⟩ 60
      fun σ' => ∃ y10 y11 y12 : ℤ,
        σ'.loc = frame (q.Lc vr jc y10 y11 y12 kk (q.nK : ℤ)) ∧ q.CntI (vr * q.n + jc + 1) σ'.mem := by
  obtain ⟨hF, hC0, hC⟩ := hQ
  obtain ⟨r0, r1⟩ := sr2h2qcfg_read_lo q hok hv hj hF
  have hpl := sr2h2qcfg_pair_lt hv hj
  have hmono := hok.mono (vr * q.n + jc) (by have : q.N = q.n * q.n := rfl; omega)
  have hlo1 := hok.loW (vr * q.n + jc + 1) (by have : q.N = q.n * q.n := rfl; omega)
  have hdd : ((sr2h2qcfgD q.lo (vr * q.n + jc) : ℕ) : ℤ) =
      (q.lo (vr * q.n + jc + 1) : ℤ) - q.lo (vr * q.n + jc) := by
    unfold sr2h2qcfgD; omega
  obtain ⟨hsw, h100, mLo, mono, loW, mSb, sbl, spLO, spSB, spCO, spPOS, spCJ, spCM, dLO, dSB, dCP,
    dCJ, dCM, dPJ, dPM, dJM, hW⟩ := hok
  have ea : (((q.LO : ℤ) + (vr : ℤ) * (q.n : ℤ) + (jc : ℤ)).toNat) = q.LO + (vr * q.n + jc) := by
    have : ((q.LO : ℤ) + (vr : ℤ) * (q.n : ℤ) + (jc : ℤ)) = ((q.LO + (vr * q.n + jc) : ℕ) : ℤ) := by
      push_cast; ring
    rw [this, Int.toNat_natCast]
  have eb : (((q.LO : ℤ) + (vr : ℤ) * (q.n : ℤ) + (jc : ℤ) + 1).toNat) =
      q.LO + (vr * q.n + jc + 1) := by
    have : ((q.LO : ℤ) + (vr : ℤ) * (q.n : ℤ) + (jc : ℤ) + 1) =
        ((q.LO + (vr * q.n + jc + 1) : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
  have hr0 : μ (((q.LO : ℤ) + (vr : ℤ) * (q.n : ℤ) + (jc : ℤ)).toNat) =
      (q.lo (vr * q.n + jc) : ℤ) := by rw [ea]; exact r0
  have hr1 : μ (((q.LO : ℤ) + (vr : ℤ) * (q.n : ℤ) + (jc : ℤ) + 1).toNat) =
      (q.lo (vr * q.n + jc + 1) : ℤ) := by rw [eb]; exact r1
  have hvn : vr * q.n ≤ q.N := by
    have : (vr + 1) * q.n ≤ q.n * q.n := Nat.mul_le_mul_right _ hv
    have h2 : q.N = q.n * q.n := rfl
    nlinarith
  have hvk : vr * q.nSub + q.sb jc < q.nK := by
    have := sr2h2qcfg_key_lt q.n q.nSub q.sb (q := vr * q.n + jc) (by nlinarith) sbl
    rwa [q.key_eq vr jc hj] at this
  have hvn' : (vr : ℤ) * (q.n : ℤ) ≤ (q.N : ℤ) := by exact_mod_cast hvn
  have hvk' : (vr : ℤ) * (q.nSub : ℤ) + (q.sb jc : ℤ) < (q.nK : ℤ) := by exact_mod_cast hvk
  have hpl' : (vr : ℤ) * (q.n : ℤ) + (jc : ℤ) + 1 ≤ (q.N : ℤ) := by
    have h2 : q.N = q.n * q.n := rfl
    exact_mod_cast (h2 ▸ hpl)
  have hvl : (vr : ℤ) * (q.nSub : ℤ) ≤ (q.nK : ℤ) := by omega
  have hlo0 := loW (vr * q.n + jc) (by have : q.N = q.n * q.n := rfl; omega)
  unfold sr2h2qcfgCntR
  light_set ((q.lo (vr * q.n + jc + 1) : ℤ) - q.lo (vr * q.n + jc)) using hr0, hr1, Sr2h2qcfgP.Lc,
    sr2h2qcfglL, sr2h2qcfgDe
  light_if h1 h2 : (0 : ℤ) < (q.lo (vr * q.n + jc + 1) : ℤ) - q.lo (vr * q.n + jc) using
    Sr2h2qcfgP.Lc, sr2h2qcfglL, sr2h2qcfgDe
  · have hSB : μ (((q.SB : ℤ) + (jc : ℤ)).toNat) = (q.sb jc : ℤ) := by
      have e : ((q.SB : ℤ) + (jc : ℤ)).toNat = q.SB + jc := by omega
      rw [e, hF _ (dSB _ (by omega) (by omega))]
      exact mSb jc hj
    have hSB' : μ (q.SB + jc) = (q.sb jc : ℤ) := by
      rw [hF _ (dSB _ (by omega) (by omega))]; exact mSb jc hj
    light_set ((vr * q.nSub + q.sb jc : ℕ) : ℤ) using hSB', Sr2h2qcfgP.Lc, sr2h2qcfglL, sr2h2qcfgDe,
      sr2h2qcfgKe
    have hrk : μ (((q.CO : ℤ) + ((vr * q.nSub + q.sb jc : ℕ) : ℤ) + 1).toNat) =
        (sr2h2qcfgCnt q.lo q.n q.nSub q.sb (vr * q.n + jc) (vr * q.nSub + q.sb jc) : ℕ) := by
      have e : ((q.CO : ℤ) + ((vr * q.nSub + q.sb jc : ℕ) : ℤ) + 1).toNat =
          q.CO + (vr * q.nSub + q.sb jc) + 1 := by omega
      rw [e]; exact hC _ hvk
    have hrk' : μ (q.CO + (vr * q.nSub + q.sb jc) + 1) =
        (sr2h2qcfgCnt q.lo q.n q.nSub q.sb (vr * q.n + jc) (vr * q.nSub + q.sb jc) : ℕ) :=
      hC _ hvk
    have hrk3 : μ (((q.CO : ℤ) + ((vr : ℤ) * (q.nSub : ℤ) + (q.sb jc : ℤ)) + 1).toNat) =
        (sr2h2qcfgCnt q.lo q.n q.nSub q.sb (vr * q.n + jc) (vr * q.nSub + q.sb jc) : ℕ) := by
      have e : ((q.CO : ℤ) + ((vr : ℤ) * (q.nSub : ℤ) + (q.sb jc : ℤ)) + 1).toNat =
          q.CO + (vr * q.nSub + q.sb jc) + 1 := by omega
      rw [e]; exact hC _ hvk
    have hcnt : sr2h2qcfgCnt q.lo q.n q.nSub q.sb (vr * q.n + jc) (vr * q.nSub + q.sb jc) ≤
        vr * q.n + jc := by
      unfold sr2h2qcfgCnt sr2h2qcfgCl
      exact (List.length_filter_le _ _).trans (by simp)
    have hb : ((q.CO : ℤ) + ((vr * q.nSub + q.sb jc : ℕ) : ℤ) + 1).toNat =
        q.CO + (vr * q.nSub + q.sb jc) + 1 := by omega
    light_store (q.CO + (vr * q.nSub + q.sb jc) + 1)
      ((sr2h2qcfgCnt q.lo q.n q.nSub q.sb (vr * q.n + jc) (vr * q.nSub + q.sb jc) + 1 : ℕ) : ℤ)
      using hrk, hrk', hrk3, hb, Sr2h2qcfgP.Lc, sr2h2qcfglL, sr2h2qcfgDe, sr2h2qcfgKe
    have hDt : 0 < sr2h2qcfgD q.lo (vr * q.n + jc) := by omega
    refine ⟨(q.lo (vr * q.n + jc + 1) : ℤ) - q.lo (vr * q.n + jc), ((vr * q.nSub + q.sb jc : ℕ) : ℤ), x12, ?_, ?_, ?_, ?_⟩
    · simp [Sr2h2qcfgP.Lc, sr2h2qcfglL, setLocal]
    · exact hF.upd (Or.inl ⟨by omega, by omega⟩) _
    · show Function.update μ (q.CO + (vr * q.nSub + q.sb jc) + 1) _ q.CO = 0
      rw [Function.update_of_ne (by omega)]
      exact hC0
    · intro k hk
      show Function.update μ (q.CO + (vr * q.nSub + q.sb jc) + 1) _ (q.CO + k + 1) = _
      rw [sr2h2qcfg_cnt_succ]
      by_cases hkk : k = vr * q.nSub + q.sb jc
      · subst hkk
        rw [show q.CO + (vr * q.nSub + q.sb jc) + 1 = q.CO + (vr * q.nSub + q.sb jc) + 1 from rfl,
          Function.update_self, if_pos ⟨hDt, q.key_eq vr jc hj⟩]
      · rw [Function.update_of_ne (by omega), hC k hk,
          if_neg (by rintro ⟨_, h⟩; rw [q.key_eq vr jc hj] at h; omega)]
        simp
  · light_skip
    have hD0 : ¬ 0 < sr2h2qcfgD q.lo (vr * q.n + jc) := by omega
    refine ⟨(q.lo (vr * q.n + jc + 1) : ℤ) - (q.lo (vr * q.n + jc) : ℤ), x11, x12, ?_, hF, hC0, ?_⟩
    · simp [Sr2h2qcfgP.Lc, sr2h2qcfglL, setLocal]
    · intro k hk
      rw [sr2h2qcfg_cnt_succ, if_neg (by rintro ⟨h, _⟩; exact hD0 h)]
      show μ (q.CO + k + 1) = _
      rw [hC k hk]
      simp

/-- **The count pass.** -/
theorem sr2h2qcfg_count_ends (q : Sr2h2qcfgP lim) (hok : q.Ok) (x8 x9 x10 x11 x12 kk : ℤ)
    (μ : ℕ → ℤ) (hF : q.Fr μ) (hz : ∀ i ≤ q.nK, μ (q.CO + i) = 0) :
    Ends lim P d sr2h2qcfgCount ⟨frame (q.Lc x8 x9 x10 x11 x12 kk (q.nK : ℤ)), μ⟩
      (sr2h2qcfglT q.n 60)
      fun σ' => ∃ y9 y10 y11 y12 : ℤ,
        σ'.loc = frame (q.Lc q.n y9 y10 y11 y12 kk (q.nK : ℤ)) ∧ q.CntI (q.n * q.n) σ'.mem := by
  have hn : (q.n : ℤ) ≤ lim.word := by have := hok.hW; omega
  unfold sr2h2qcfgCount
  refine sr2h2qcfgl_pair (a0 := (q.LO : ℤ)) (a2 := q.nSub) (a3 := q.SB) (a4 := q.CO) (a5 := q.CJ)
    (a6 := q.CM) (a7 := q.POS) [kk, (q.nK : ℤ)] (b := 60) (fun t μ => q.CntI t μ) hn ?_ x8 x9 x10 x11
    x12 μ ?_
  · intro vr jc y10 y11 y12 μ' hv hj hQ
    exact sr2h2qcfg_cnt_round q hok vr jc y10 y11 y12 kk μ' hv hj hQ
  · refine ⟨hF, ?_, fun k hk => ?_⟩
    · have := hz 0 (by omega); simpa using this
    · have := hz (k + 1) (by omega)
      rw [← Nat.add_assoc] at this
      rw [this, sr2h2qcfg_cnt_zero]; rfl

end Count

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# Hub planner core, stage F, part K, stage G: prefix and copy passes (`ModSr2Hub2PlanQCoreFRamKGP2`)
-/

namespace APSPResearch.Modular.SharedRows

open Light

namespace Sr2h2qcfgP
variable {lim : Limits} (q : Sr2h2qcfgP lim)

/-- The offsets. -/
def pre (k : ℕ) : ℕ := sr2h2qcfgPre q.lo q.n q.nSub q.sb k

/-- The prefix-pass invariant after `k` rounds. -/
def PrefI (k : ℕ) (μ : ℕ → ℤ) : Prop :=
  q.Fr μ ∧ ∀ i ≤ q.nK, μ (q.CO + i) =
    if i ≤ k then (q.pre i : ℕ) else (sr2h2qcfgCnt q.lo q.n q.nSub q.sb (q.n * q.n) (i - 1) : ℕ)

/-- The copy-pass invariant after `k` rounds. -/
def CopyI (k : ℕ) (μ : ℕ → ℤ) : Prop :=
  q.Fr μ ∧ (∀ i ≤ q.nK, μ (q.CO + i) = (q.pre i : ℕ)) ∧ ∀ i < k, μ (q.POS + i) = (q.pre i : ℕ)

theorem pre_succ (k : ℕ) : q.pre (k + 1) = q.pre k + sr2h2qcfgCnt q.lo q.n q.nSub q.sb (q.n * q.n) k :=
  sr2h2qcfg_pre_succ q.lo q.n q.nSub q.sb k

end Sr2h2qcfgP

section Pref
variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
/-- **The prefix pass.** -/
theorem sr2h2qcfg_pref_ends (q : Sr2h2qcfgP lim) (hok : q.Ok) (x8 x9 x10 x11 x12 kk : ℤ)
    (μ : ℕ → ℤ) (hI : q.CntI (q.n * q.n) μ) :
    Ends lim P d sr2h2qcfgPref ⟨frame (q.Lc x8 x9 x10 x11 x12 kk (q.nK : ℤ)), μ⟩ (28 * q.nK + 6)
      fun σ' => ∃ kk' : ℤ, σ'.loc = frame (q.Lc x8 x9 x10 x11 x12 kk' (q.nK : ℤ)) ∧
        q.PrefI q.nK σ'.mem := by
  obtain ⟨hF, hC0, hC⟩ := hI
  obtain ⟨hsw, h100, mLo, mono, loW, mSb, sbl, spLO, spSB, spCO, spPOS, spCJ, spCM, dLO, dSB, dCP,
    dCJ, dCM, dPJ, dPM, dJM, hW⟩ := hok
  have hpre := sr2h2qcfg_pre_le q.lo q.n q.nSub q.sb sbl
  have hN : q.N = q.n * q.n := rfl
  have hcn : ∀ k, sr2h2qcfgCnt q.lo q.n q.nSub q.sb (q.n * q.n) k ≤ q.n * q.n := fun k =>
    (List.length_filter_le _ _).trans (by simp)
  have hpm : ∀ k ≤ q.nK, q.pre k ≤ q.n * q.n := fun k hk =>
    (sr2h2qcfg_pre_mono q.lo q.n q.nSub q.sb hk).trans hpre
  unfold sr2h2qcfgPref
  refine sr2h2qcfkl_forVar (fun j σ => σ.loc = frame (q.Lc x8 x9 x10 x11 x12 j (q.nK : ℤ)) ∧
      q.PrefI j σ.mem) q.nK (fun _ => 20) ?_ ?_ ?_ ?_ (by omega) ?_
  rotate_left 4
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]
    omega
  · refine ⟨?_, hF, fun i hi => ?_⟩
    · rw [update_frame_setLocal]
      simp [Sr2h2qcfgP.Lc, sr2h2qcfglL, setLocal]
    · by_cases h0 : i = 0
      · subst h0
        simp [Sr2h2qcfgP.pre, sr2h2qcfgPre, hC0]
      · rw [if_neg (by omega)]
        have := hC (i - 1) (by omega)
        rw [show q.CO + (i - 1) + 1 = q.CO + i by omega] at this
        exact this
  · rintro j σ hj h13 ⟨hl, hFr, hP⟩
    obtain ⟨σl, σm⟩ := σ
    dsimp only at hl hFr hP h13
    subst hl
    have r0 : σm (q.CO + j) = (q.pre j : ℕ) := by
      have := hP j (by omega); rwa [if_pos le_rfl] at this
    have r1 : σm (q.CO + j + 1) = (sr2h2qcfgCnt q.lo q.n q.nSub q.sb (q.n * q.n) j : ℕ) := by
      have := hP (j + 1) (by omega); rwa [if_neg (by omega), Nat.add_sub_cancel] at this
    have r0' : σm (((q.CO : ℤ) + (j : ℤ)).toNat) = (q.pre j : ℕ) := by
      rw [show ((q.CO : ℤ) + (j : ℤ)).toNat = q.CO + j by omega]; exact r0
    have r1' : σm (((q.CO : ℤ) + (j : ℤ) + 1).toNat) =
        (sr2h2qcfgCnt q.lo q.n q.nSub q.sb (q.n * q.n) j : ℕ) := by
      rw [show ((q.CO : ℤ) + (j : ℤ) + 1).toNat = q.CO + j + 1 by omega]; exact r1
    have hps := q.pre_succ j
    have hc := hcn j
    have hp1 := hpm (j + 1) (by omega)
    light_store (q.CO + j + 1) ((q.pre (j + 1) : ℕ) : ℤ) using r0, r1, r0', r1', hps,
      Sr2h2qcfgP.Lc, sr2h2qcfglL
    refine ⟨by simp [Sr2h2qcfgP.Lc, sr2h2qcfglL, frame], ?_, ?_⟩
    · rw [update_frame_setLocal]
      simp [Sr2h2qcfgP.Lc, sr2h2qcfglL, setLocal]
    · refine ⟨hFr.upd (Or.inl ⟨by omega, by omega⟩) _, fun i hi => ?_⟩
      show Function.update σm (q.CO + j + 1) _ (q.CO + i) = _
      by_cases hij : i = j + 1
      · subst hij
        rw [show q.CO + (j + 1) = q.CO + j + 1 by omega, Function.update_self, if_pos le_rfl]
      · rw [Function.update_of_ne (by omega)]
        have := hP i hi
        by_cases hle : i ≤ j
        · rw [if_pos hle] at this; rw [this, if_pos (by omega)]
        · rw [if_neg hle] at this; rw [this, if_neg (by omega)]
  · rintro σ h13 ⟨hl, hP⟩
    exact ⟨_, hl, hP⟩
  · rintro j σ hj h13 ⟨hl, hP⟩
    have h14 : σ.loc 14 = (q.nK : ℤ) := by rw [hl]; simp [Sr2h2qcfgP.Lc, sr2h2qcfglL, frame]
    simp [Expr.Safe, Expr.val, h14]

end Pref

section Copy
variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
/-- **The copy pass**: `POS[k] = CO[k]`. -/
theorem sr2h2qcfg_copy_ends (q : Sr2h2qcfgP lim) (hok : q.Ok) (x8 x9 x10 x11 x12 kk : ℤ)
    (μ : ℕ → ℤ) (hI : q.PrefI q.nK μ) :
    Ends lim P d sr2h2qcfgCopy ⟨frame (q.Lc x8 x9 x10 x11 x12 kk (q.nK : ℤ)), μ⟩ (20 * q.nK + 6)
      fun σ' => ∃ kk' : ℤ, σ'.loc = frame (q.Lc x8 x9 x10 x11 x12 kk' (q.nK : ℤ)) ∧
        q.CopyI q.nK σ'.mem := by
  obtain ⟨hF, hP⟩ := hI
  obtain ⟨hsw, h100, mLo, mono, loW, mSb, sbl, spLO, spSB, spCO, spPOS, spCJ, spCM, dLO, dSB, dCP,
    dCJ, dCM, dPJ, dPM, dJM, hW⟩ := hok
  have hpre := sr2h2qcfg_pre_le q.lo q.n q.nSub q.sb sbl
  have hN : q.N = q.n * q.n := rfl
  have hpm : ∀ k ≤ q.nK, q.pre k ≤ q.n * q.n := fun k hk =>
    (sr2h2qcfg_pre_mono q.lo q.n q.nSub q.sb hk).trans hpre
  have hCO : ∀ i ≤ q.nK, μ (q.CO + i) = (q.pre i : ℕ) := fun i hi => by
    have := hP i hi; rwa [if_pos hi] at this
  unfold sr2h2qcfgCopy
  refine sr2h2qcfkl_forVar (fun j σ => σ.loc = frame (q.Lc x8 x9 x10 x11 x12 j (q.nK : ℤ)) ∧
      q.Fr σ.mem ∧ (∀ i ≤ q.nK, σ.mem (q.CO + i) = (q.pre i : ℕ)) ∧
      ∀ i < j, σ.mem (q.POS + i) = (q.pre i : ℕ)) q.nK (fun _ => 12) ?_ ?_ ?_ ?_ (by omega) ?_
  rotate_left 4
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]
    omega
  · refine ⟨?_, hF, hCO, fun i hi => absurd hi (by omega)⟩
    rw [update_frame_setLocal]
    simp [Sr2h2qcfgP.Lc, sr2h2qcfglL, setLocal]
  · rintro j σ hj h13 ⟨hl, hFr, hc, hq⟩
    obtain ⟨σl, σm⟩ := σ
    dsimp only at hl hFr hc hq h13
    subst hl
    have r0 : σm (((q.CO : ℤ) + (j : ℤ)).toNat) = (q.pre j : ℕ) := by
      rw [show ((q.CO : ℤ) + (j : ℤ)).toNat = q.CO + j by omega]; exact hc j (by omega)
    have r0' : σm (q.CO + j) = (q.pre j : ℕ) := hc j (by omega)
    have hp1 := hpm j (by omega)
    light_store (q.POS + j) ((q.pre j : ℕ) : ℤ) using r0, r0', Sr2h2qcfgP.Lc, sr2h2qcfglL
    refine ⟨by simp [Sr2h2qcfgP.Lc, sr2h2qcfglL, frame], ?_, ?_, ?_, ?_⟩
    · rw [update_frame_setLocal]
      simp [Sr2h2qcfgP.Lc, sr2h2qcfglL, setLocal]
    · exact hFr.upd (Or.inr (Or.inl ⟨by omega, by omega⟩)) _
    · intro i hi
      show Function.update σm (q.POS + j) _ (q.CO + i) = _
      rw [Function.update_of_ne (by omega)]
      exact hc i hi
    · intro i hi
      show Function.update σm (q.POS + j) _ (q.POS + i) = _
      by_cases hij : i = j
      · subst hij; rw [Function.update_self]
      · rw [Function.update_of_ne (by omega)]
        exact hq i (by omega)
  · rintro σ h13 ⟨hl, hFr, hc, hq⟩
    exact ⟨_, hl, hFr, hc, hq⟩
  · rintro j σ hj h13 ⟨hl, hP⟩
    have h14 : σ.loc 14 = (q.nK : ℤ) := by rw [hl]; simp [Sr2h2qcfgP.Lc, sr2h2qcfglL, frame]
    simp [Expr.Safe, Expr.val, h14]

end Copy

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# Hub planner core, stage F, part K, stage G: the fill invariant (`ModSr2Hub2PlanQCoreFRamKGP3`)

The step lemma of the fill pass (pure memory reasoning).
-/

namespace APSPResearch.Modular.SharedRows

open Light

namespace Sr2h2qcfgP
variable {lim : Limits} (q : Sr2h2qcfgP lim)

/-- The fill-pass invariant after `t` pairs. -/
def FillI (t : ℕ) (μ : ℕ → ℤ) : Prop :=
  q.Fr μ ∧ (∀ i ≤ q.nK, μ (q.CO + i) = (q.pre i : ℕ)) ∧
    (∀ k < q.nK, μ (q.POS + k) = ((q.pre k + sr2h2qcfgCnt q.lo q.n q.nSub q.sb t k : ℕ) : ℤ)) ∧
    (∀ k < q.nK, SegN μ (q.CJ + q.pre k) ((sr2h2qcfgCl q.lo q.n q.nSub q.sb t k).map (· % q.n))) ∧
    (∀ k < q.nK, SegN μ (q.CM + q.pre k)
      ((sr2h2qcfgCl q.lo q.n q.nSub q.sb t k).map (sr2h2qcfgD q.lo)))

end Sr2h2qcfgP

theorem sr2h2qcfg_segN_upd {μ : ℕ → ℤ} {a w : ℕ} {l : List ℕ} (h : SegN μ a l) (x : ℤ)
    (hw : ∀ i < l.length, a + i ≠ w) : SegN (Function.update μ w x) a l := by
  intro i hi
  have hi' : i < l.length := by simpa using hi
  rw [Function.update_of_ne (hw i hi')]
  exact h i hi

section Step
variable {lim : Limits}

/-- The offsets are monotone and the cells of the keys below `key` end before `p`, those above start
after. -/
theorem sr2h2qcfg_pre_room (q : Sr2h2qcfgP lim) (hok : q.Ok) {t key : ℕ} (hlt : t < q.n * q.n)
    (hs : 0 < sr2h2qcfgD q.lo t ∧ sr2h2qcfgKey q.n q.nSub q.sb t = key) (hkn : key < q.nK) :
    (∀ k < key, q.pre k + sr2h2qcfgCnt q.lo q.n q.nSub q.sb t k ≤
        q.pre key + sr2h2qcfgCnt q.lo q.n q.nSub q.sb t key) ∧
    (∀ k, key < k → k < q.nK → q.pre key + sr2h2qcfgCnt q.lo q.n q.nSub q.sb t key < q.pre k) ∧
    q.pre key + sr2h2qcfgCnt q.lo q.n q.nSub q.sb t key < q.N := by
  have hcl := sr2h2qcfg_cnt_lt q.lo q.n q.nSub q.sb hlt key hs
  have hpre := sr2h2qcfg_pre_le q.lo q.n q.nSub q.sb hok.sbl
  have hsucc := q.pre_succ key
  have hN : q.N = q.n * q.n := rfl
  refine ⟨fun k hk => ?_, fun k hk1 hk2 => ?_, ?_⟩
  · have h1 := sr2h2qcfg_cnt_mono q.lo q.n q.nSub q.sb (Nat.le_of_lt hlt) k
    have h2 := q.pre_succ k
    have h3 := sr2h2qcfg_pre_mono q.lo q.n q.nSub q.sb (show k + 1 ≤ key by omega)
    change q.pre (k + 1) ≤ q.pre key at h3
    omega
  · have h3 := sr2h2qcfg_pre_mono q.lo q.n q.nSub q.sb (show key + 1 ≤ k by omega)
    change q.pre (key + 1) ≤ q.pre k at h3
    omega
  · have h3 := sr2h2qcfg_pre_mono q.lo q.n q.nSub q.sb (show key + 1 ≤ q.nK by omega)
    change q.pre (key + 1) ≤ q.pre q.nK at h3
    have h4 : q.pre q.nK ≤ q.n * q.n := hpre
    omega

set_option maxHeartbeats 8000000 in
/-- **The step of the fill pass** (a nonempty cell of key `key`, pair `t`). -/
theorem sr2h2qcfg_fill_step (q : Sr2h2qcfgP lim) (hok : q.Ok) {t key : ℕ}
    (hlt : t < q.n * q.n)
    (hs : 0 < sr2h2qcfgD q.lo t ∧ sr2h2qcfgKey q.n q.nSub q.sb t = key) (hkn : key < q.nK)
    {μ : ℕ → ℤ} (hI : q.FillI t μ) :
    q.FillI (t + 1) (Function.update (Function.update (Function.update μ (q.POS + key)
      ((q.pre key + sr2h2qcfgCnt q.lo q.n q.nSub q.sb t key + 1 : ℕ) : ℤ))
      (q.CJ + (q.pre key + sr2h2qcfgCnt q.lo q.n q.nSub q.sb t key)) ((t % q.n : ℕ) : ℤ))
      (q.CM + (q.pre key + sr2h2qcfgCnt q.lo q.n q.nSub q.sb t key))
      ((sr2h2qcfgD q.lo t : ℕ) : ℤ)) := by
  obtain ⟨hF, hCO, hPOS, hCJ, hCM⟩ := hI
  obtain ⟨hlo, hhi, hpN⟩ := sr2h2qcfg_pre_room q hok hlt hs hkn
  have hN : q.N = q.n * q.n := rfl
  obtain ⟨hsw, h100, mLo, mono, loW, mSb, sbl, spLO, spSB, spCO, spPOS, spCJ, spCM, dLO, dSB, dCP,
    dCJ, dCM, dPJ, dPM, dJM, hW⟩ := hok
  generalize hp : q.pre key + sr2h2qcfgCnt q.lo q.n q.nSub q.sb t key = p at *
  have hlen : ∀ k, ((sr2h2qcfgCl q.lo q.n q.nSub q.sb t k).map (· % q.n)).length =
      sr2h2qcfgCnt q.lo q.n q.nSub q.sb t k := fun k => by simp [sr2h2qcfgCnt]
  have hlen' : ∀ k, ((sr2h2qcfgCl q.lo q.n q.nSub q.sb t k).map (sr2h2qcfgD q.lo)).length =
      sr2h2qcfgCnt q.lo q.n q.nSub q.sb t k := fun k => by simp [sr2h2qcfgCnt]
  have hcl : ∀ k, sr2h2qcfgCl q.lo q.n q.nSub q.sb (t + 1) k =
      sr2h2qcfgCl q.lo q.n q.nSub q.sb t k ++ (if k = key then [t] else []) := by
    intro k
    rw [sr2h2qcfg_cl_succ]
    by_cases hk : k = key
    · rw [if_pos hk, if_pos ⟨hs.1, by rw [hs.2, hk]⟩]
    · rw [if_neg hk, if_neg (by rintro ⟨_, h⟩; exact hk (by rw [← h, hs.2]))]
  have hcn : ∀ k, sr2h2qcfgCnt q.lo q.n q.nSub q.sb (t + 1) k =
      sr2h2qcfgCnt q.lo q.n q.nSub q.sb t k + (if k = key then 1 else 0) := by
    intro k
    unfold sr2h2qcfgCnt
    rw [hcl]; split_ifs <;> simp
  have hprek : ∀ k < q.nK, q.pre k + sr2h2qcfgCnt q.lo q.n q.nSub q.sb t k ≤ q.N := by
    intro k hk
    have h1 := sr2h2qcfg_cnt_mono q.lo q.n q.nSub q.sb (Nat.le_of_lt hlt) k
    have h2 := q.pre_succ k
    have h3 := sr2h2qcfg_pre_mono q.lo q.n q.nSub q.sb (show k + 1 ≤ q.nK by omega)
    change q.pre (k + 1) ≤ q.pre q.nK at h3
    have h4 := sr2h2qcfg_pre_le q.lo q.n q.nSub q.sb sbl
    change q.pre q.nK ≤ q.n * q.n at h4
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ((hF.upd (Or.inr (Or.inl ⟨by omega, by omega⟩)) _).upd
      (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))) _).upd
      (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))) _
  · intro i hi
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
    exact hCO i hi
  · intro k hk
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    by_cases hkk : k = key
    · subst hkk
      rw [Function.update_self, hcn, if_pos rfl]
      push_cast; omega
    · rw [Function.update_of_ne (by omega), hPOS k hk, hcn, if_neg hkk]
      simp
  · intro k hk
    rw [hcl k, List.map_append]
    have s0 := hCJ k hk
    have hk1 := hprek k hk
    by_cases hkk : k = key
    · subst hkk
      rw [if_pos rfl, List.map_singleton]
      have s1 := sr2h2qcfg_segN_upd s0 (((p + 1 : ℕ) : ℤ))
        (w := q.POS + k) (fun i hi => by rw [hlen] at hi; omega)
      have s2 := s1.snoc (t % q.n)
      rw [hlen, show q.CJ + q.pre k + sr2h2qcfgCnt q.lo q.n q.nSub q.sb t k = q.CJ + p by omega] at s2
      exact sr2h2qcfg_segN_upd s2 _ (w := q.CM + p) (fun i hi => by
        simp only [List.length_append, hlen, List.length_singleton] at hi; omega)
    · rw [if_neg hkk, List.map_nil, List.append_nil]
      have h1 : q.pre k + sr2h2qcfgCnt q.lo q.n q.nSub q.sb t k ≤ p ∨ p < q.pre k := by
        rcases Nat.lt_or_gt_of_ne hkk with h | h
        · left; have := hlo k h; omega
        · right; exact hhi k h hk
      refine sr2h2qcfg_segN_upd (sr2h2qcfg_segN_upd (sr2h2qcfg_segN_upd s0 _
        (w := q.POS + key) (fun i hi => by rw [hlen] at hi; omega)) _ (w := q.CJ + p)
        (fun i hi => by rw [hlen] at hi; omega)) _ (w := q.CM + p)
        (fun i hi => by rw [hlen] at hi; omega)
  · intro k hk
    rw [hcl k, List.map_append]
    have s0 := hCM k hk
    have hk1 := hprek k hk
    by_cases hkk : k = key
    · subst hkk
      rw [if_pos rfl, List.map_singleton]
      have s1 := sr2h2qcfg_segN_upd s0 (((p + 1 : ℕ) : ℤ))
        (w := q.POS + k) (fun i hi => by rw [hlen'] at hi; omega)
      have s2 := sr2h2qcfg_segN_upd s1 ((t % q.n : ℕ) : ℤ) (w := q.CJ + p)
        (fun i hi => by rw [hlen'] at hi; omega)
      have s3 := s2.snoc (sr2h2qcfgD q.lo t)
      rw [hlen', show q.CM + q.pre k + sr2h2qcfgCnt q.lo q.n q.nSub q.sb t k = q.CM + p by omega] at s3
      exact s3
    · rw [if_neg hkk, List.map_nil, List.append_nil]
      have h1 : q.pre k + sr2h2qcfgCnt q.lo q.n q.nSub q.sb t k ≤ p ∨ p < q.pre k := by
        rcases Nat.lt_or_gt_of_ne hkk with h | h
        · left; have := hlo k h; omega
        · right; exact hhi k h hk
      refine sr2h2qcfg_segN_upd (sr2h2qcfg_segN_upd (sr2h2qcfg_segN_upd s0 _
        (w := q.POS + key) (fun i hi => by rw [hlen'] at hi; omega)) _ (w := q.CJ + p)
        (fun i hi => by rw [hlen'] at hi; omega)) _ (w := q.CM + p)
        (fun i hi => by rw [hlen'] at hi; omega)

end Step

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


/-!
# Hub planner core, stage F, part K, stage G: the fill pass (`ModSr2Hub2PlanQCoreFRamKGP4`)
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Fill
variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 16000000 in
/-- **One round of the fill pass.** -/
theorem sr2h2qcfg_fill_round (q : Sr2h2qcfgP lim) (hok : q.Ok) (vr jc : ℕ) (x10 x11 x12 kk : ℤ)
    (μ : ℕ → ℤ) (hv : vr < q.n) (hj : jc < q.n) (hQ : q.FillI (vr * q.n + jc) μ) :
    Ends lim P d sr2h2qcfgFillR ⟨frame (q.Lc vr jc x10 x11 x12 kk (q.nK : ℤ)), μ⟩ 70
      fun σ' => ∃ y10 y11 y12 : ℤ,
        σ'.loc = frame (q.Lc vr jc y10 y11 y12 kk (q.nK : ℤ)) ∧
          q.FillI (vr * q.n + jc + 1) σ'.mem := by
  have hQ' := hQ
  obtain ⟨hF, hCO, hPOS, hCJ, hCM⟩ := hQ
  obtain ⟨r0, r1⟩ := sr2h2qcfg_read_lo q hok hv hj hF
  have hpl := sr2h2qcfg_pair_lt hv hj
  have hmono := hok.mono (vr * q.n + jc) (by have : q.N = q.n * q.n := rfl; omega)
  have hlo1 := hok.loW (vr * q.n + jc + 1) (by have : q.N = q.n * q.n := rfl; omega)
  have hdd : ((sr2h2qcfgD q.lo (vr * q.n + jc) : ℕ) : ℤ) =
      (q.lo (vr * q.n + jc + 1) : ℤ) - q.lo (vr * q.n + jc) := by
    unfold sr2h2qcfgD; omega
  have hlt : vr * q.n + jc < q.n * q.n := by omega
  have hok' := hok
  obtain ⟨hsw, h100, mLo, mono, loW, mSb, sbl, spLO, spSB, spCO, spPOS, spCJ, spCM, dLO, dSB, dCP,
    dCJ, dCM, dPJ, dPM, dJM, hW⟩ := hok
  have ea : (((q.LO : ℤ) + (vr : ℤ) * (q.n : ℤ) + (jc : ℤ)).toNat) = q.LO + (vr * q.n + jc) := by
    have : ((q.LO : ℤ) + (vr : ℤ) * (q.n : ℤ) + (jc : ℤ)) = ((q.LO + (vr * q.n + jc) : ℕ) : ℤ) := by
      push_cast; ring
    rw [this, Int.toNat_natCast]
  have eb : (((q.LO : ℤ) + (vr : ℤ) * (q.n : ℤ) + (jc : ℤ) + 1).toNat) =
      q.LO + (vr * q.n + jc + 1) := by
    have : ((q.LO : ℤ) + (vr : ℤ) * (q.n : ℤ) + (jc : ℤ) + 1) =
        ((q.LO + (vr * q.n + jc + 1) : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
  have hr0 : μ (((q.LO : ℤ) + (vr : ℤ) * (q.n : ℤ) + (jc : ℤ)).toNat) =
      (q.lo (vr * q.n + jc) : ℤ) := by rw [ea]; exact r0
  have hr1 : μ (((q.LO : ℤ) + (vr : ℤ) * (q.n : ℤ) + (jc : ℤ) + 1).toNat) =
      (q.lo (vr * q.n + jc + 1) : ℤ) := by rw [eb]; exact r1
  have hvn : vr * q.n ≤ q.N := by
    have : (vr + 1) * q.n ≤ q.n * q.n := Nat.mul_le_mul_right _ hv
    have h2 : q.N = q.n * q.n := rfl
    nlinarith
  have hvk : vr * q.nSub + q.sb jc < q.nK := by
    have := sr2h2qcfg_key_lt q.n q.nSub q.sb (q := vr * q.n + jc) (by nlinarith) sbl
    rwa [q.key_eq vr jc hj] at this
  have hvn' : (vr : ℤ) * (q.n : ℤ) ≤ (q.N : ℤ) := by exact_mod_cast hvn
  have hvk' : (vr : ℤ) * (q.nSub : ℤ) + (q.sb jc : ℤ) < (q.nK : ℤ) := by exact_mod_cast hvk
  have hpl' : (vr : ℤ) * (q.n : ℤ) + (jc : ℤ) + 1 ≤ (q.N : ℤ) := by
    have h2 : q.N = q.n * q.n := rfl
    exact_mod_cast (h2 ▸ hpl)
  have hvl : (vr : ℤ) * (q.nSub : ℤ) ≤ (q.nK : ℤ) := by omega
  have hlo0 := loW (vr * q.n + jc) (by have : q.N = q.n * q.n := rfl; omega)
  unfold sr2h2qcfgFillR
  light_set ((q.lo (vr * q.n + jc + 1) : ℤ) - q.lo (vr * q.n + jc)) using hr0, hr1, Sr2h2qcfgP.Lc,
    sr2h2qcfglL, sr2h2qcfgDe
  light_if h1 h2 : (0 : ℤ) < (q.lo (vr * q.n + jc + 1) : ℤ) - q.lo (vr * q.n + jc) using
    Sr2h2qcfgP.Lc, sr2h2qcfglL, sr2h2qcfgDe
  · have hSB' : μ (q.SB + jc) = (q.sb jc : ℤ) := by
      rw [hF _ (dSB _ (by omega) (by omega))]; exact mSb jc hj
    light_set ((vr * q.nSub + q.sb jc : ℕ) : ℤ) using hSB', Sr2h2qcfgP.Lc, sr2h2qcfglL, sr2h2qcfgDe,
      sr2h2qcfgKe
    have hs : 0 < sr2h2qcfgD q.lo (vr * q.n + jc) ∧
        sr2h2qcfgKey q.n q.nSub q.sb (vr * q.n + jc) = vr * q.nSub + q.sb jc :=
      ⟨by omega, q.key_eq vr jc hj⟩
    obtain ⟨hlo', hhi', hpN⟩ := sr2h2qcfg_pre_room q hok' hlt hs hvk
    obtain ⟨pp, hp⟩ : ∃ pp, pp = q.pre (vr * q.nSub + q.sb jc) +
        sr2h2qcfgCnt q.lo q.n q.nSub q.sb (vr * q.n + jc) (vr * q.nSub + q.sb jc) := ⟨_, rfl⟩
    rw [← hp] at hpN
    have hrp : μ (q.POS + (vr * q.nSub + q.sb jc)) = (pp : ℤ) := by
      rw [hPOS _ hvk, hp]
    have hrp1 : μ (((q.POS : ℤ) + (vr : ℤ) * (q.nSub : ℤ) + (q.sb jc : ℤ)).toNat) = (pp : ℤ) := by
      rw [show ((q.POS : ℤ) + (vr : ℤ) * (q.nSub : ℤ) + (q.sb jc : ℤ)).toNat =
        q.POS + (vr * q.nSub + q.sb jc) by omega]; exact hrp
    have hrp2 : μ (((q.POS : ℤ) + ((vr : ℤ) * (q.nSub : ℤ) + (q.sb jc : ℤ))).toNat) = (pp : ℤ) := by
      rw [show ((q.POS : ℤ) + ((vr : ℤ) * (q.nSub : ℤ) + (q.sb jc : ℤ))).toNat =
        q.POS + (vr * q.nSub + q.sb jc) by omega]; exact hrp
    light_set (pp : ℤ) using hrp, hrp1, hrp2, Sr2h2qcfgP.Lc, sr2h2qcfglL, sr2h2qcfgDe, sr2h2qcfgKe
    have b1 : ((q.POS : ℤ) + ((vr : ℤ) * (q.nSub : ℤ) + (q.sb jc : ℤ))).toNat =
        q.POS + (vr * q.nSub + q.sb jc) := by omega
    have b1' : ((q.POS : ℤ) + ((vr * q.nSub + q.sb jc : ℕ) : ℤ)).toNat =
        q.POS + (vr * q.nSub + q.sb jc) := by omega
    light_store (q.POS + (vr * q.nSub + q.sb jc)) ((pp + 1 : ℕ) : ℤ) using b1, b1',
      Sr2h2qcfgP.Lc, sr2h2qcfglL, sr2h2qcfgDe, sr2h2qcfgKe
    have b2 : ((q.CJ : ℤ) + (pp : ℤ)).toNat = q.CJ + pp := by omega
    light_store (q.CJ + pp) (jc : ℤ) using b2, Sr2h2qcfgP.Lc, sr2h2qcfglL, sr2h2qcfgDe, sr2h2qcfgKe
    have b3 : ((q.CM : ℤ) + (pp : ℤ)).toNat = q.CM + pp := by omega
    light_store (q.CM + pp) ((q.lo (vr * q.n + jc + 1) : ℤ) - q.lo (vr * q.n + jc)) using b3,
      Sr2h2qcfgP.Lc, sr2h2qcfglL, sr2h2qcfgDe, sr2h2qcfgKe
    refine ⟨(q.lo (vr * q.n + jc + 1) : ℤ) - (q.lo (vr * q.n + jc) : ℤ),
      ((vr * q.nSub + q.sb jc : ℕ) : ℤ), (pp : ℤ), ?_, ?_⟩
    · simp [Sr2h2qcfgP.Lc, sr2h2qcfglL, setLocal]
    · have := sr2h2qcfg_fill_step q hok' hlt hs hvk hQ'
      rw [← hp, (sr2h2qcfg_div_mod vr jc q.n hj).2, hdd] at this
      exact this
  · light_skip
    have hD0 : ¬ 0 < sr2h2qcfgD q.lo (vr * q.n + jc) := by omega
    refine ⟨(q.lo (vr * q.n + jc + 1) : ℤ) - (q.lo (vr * q.n + jc) : ℤ), x11, x12, ?_, ?_⟩
    · simp [Sr2h2qcfgP.Lc, sr2h2qcfglL, setLocal]
    · refine ⟨hF, hCO, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
      · show μ (q.POS + k) = _
        rw [hPOS k hk, sr2h2qcfg_cnt_succ, if_neg (by rintro ⟨h, _⟩; exact hD0 h)]
        simp
      · rw [sr2h2qcfg_cl_succ, if_neg (by rintro ⟨h, _⟩; exact hD0 h), List.append_nil]
        exact hCJ k hk
      · rw [sr2h2qcfg_cl_succ, if_neg (by rintro ⟨h, _⟩; exact hD0 h), List.append_nil]
        exact hCM k hk

/-- **The fill pass.** -/
theorem sr2h2qcfg_fill_ends (q : Sr2h2qcfgP lim) (hok : q.Ok) (x8 x9 x10 x11 x12 kk : ℤ)
    (μ : ℕ → ℤ) (hI : q.CopyI q.nK μ) :
    Ends lim P d sr2h2qcfgFill ⟨frame (q.Lc x8 x9 x10 x11 x12 kk (q.nK : ℤ)), μ⟩
      (sr2h2qcfglT q.n 70)
      fun σ' => ∃ y9 y10 y11 y12 : ℤ,
        σ'.loc = frame (q.Lc q.n y9 y10 y11 y12 kk (q.nK : ℤ)) ∧ q.FillI (q.n * q.n) σ'.mem := by
  have hn : (q.n : ℤ) ≤ lim.word := by have := hok.hW; omega
  obtain ⟨hF, hCO, hq⟩ := hI
  unfold sr2h2qcfgFill
  refine sr2h2qcfgl_pair (a0 := (q.LO : ℤ)) (a2 := q.nSub) (a3 := q.SB) (a4 := q.CO) (a5 := q.CJ)
    (a6 := q.CM) (a7 := q.POS) [kk, (q.nK : ℤ)] (b := 70) (fun t μ => q.FillI t μ) hn ?_ x8 x9 x10
    x11 x12 μ ?_
  · intro vr jc y10 y11 y12 μ' hv hj hQ
    exact sr2h2qcfg_fill_round q hok vr jc y10 y11 y12 kk μ' hv hj hQ
  · refine ⟨hF, hCO, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
    · rw [hq k hk, sr2h2qcfg_cnt_zero]; rfl
    · intro i hi; simp [sr2h2qcfgCl] at hi
    · intro i hi; simp [sr2h2qcfgCl] at hi

end Fill

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# Hub planner core, stage F, part K, stage G: the cell index (`ModSr2Hub2PlanQCoreFRamKGTop`)

`sr2h2qcfg_meets`: args `[LO, n, nSub, SB, CO, CJ, CM, POS]`; post: `CO[k] = pre k` for `k ≤ nK`, and
for each key `k < nK` the names `CJ[pre k ..]` and sizes `CM[pre k ..]` of its cells (pairs `q` of
`sr2h2qcfgCl lo n nSub sb (n n) k`, ascending, names `q % n`, sizes `D q`); memory outside the four
output regions is unchanged. Time `sr2h2qcfgT`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The time of stage G. -/
def sr2h2qcfgT (n nSub : ℕ) : ℕ :=
  22 * (n * nSub + 1) + 8 + sr2h2qcfglT n 60 + 48 * (n * nSub) + 12 + sr2h2qcfglT n 70 + 40

section Top
variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 16000000 in
/-- **Stage G: the cell index.** -/
theorem sr2h2qcfg_meets (q : Sr2h2qcfgP lim) (hok : q.Ok) {pi : ℕ}
    (hp : P[pi]? = some sr2h2qcfgBody) :
    Meets lim P pi d [(q.LO : ℤ), q.n, q.nSub, q.SB, q.CO, q.CJ, q.CM, q.POS] q.μ0
      (sr2h2qcfgT q.n q.nSub)
      fun r μ' => r = 0 ∧ (∀ i ≤ q.nK, μ' (q.CO + i) = (q.pre i : ℕ)) ∧
        q.pre q.nK ≤ q.n * q.n ∧
        (∀ k < q.nK, SegN μ' (q.CJ + q.pre k)
          ((sr2h2qcfgCl q.lo q.n q.nSub q.sb (q.n * q.n) k).map (· % q.n)) ∧
          SegN μ' (q.CM + q.pre k)
            ((sr2h2qcfgCl q.lo q.n q.nSub q.sb (q.n * q.n) k).map (sr2h2qcfgD q.lo))) ∧
        ∀ a, ¬ q.Out a → μ' a = q.μ0 a := by
  refine Meets.of_body hp ?_
  have hok' := hok
  have hnK : (q.nK : ℤ) ≤ lim.word := by have := hok.hW; omega
  have hF0 : q.Fr q.μ0 := fun a _ => rfl
  have hfr : frame [(q.LO : ℤ), q.n, q.nSub, q.SB, q.CO, q.CJ, q.CM, q.POS] =
      frame (q.Lc 0 0 0 0 0 0 0) := by
    rw [← frame_append_zeros [(q.LO : ℤ), q.n, q.nSub, q.SB, q.CO, q.CJ, q.CM, q.POS] 7]
    simp [Sr2h2qcfgP.Lc, sr2h2qcfglL]
  unfold sr2h2qcfgBody
  rw [hfr]
  have hs : (q.n : ℤ) * q.nSub ≤ lim.word := by exact_mod_cast hnK
  have hc0 : (0 : ℤ) ≤ (q.n : ℤ) * q.nSub := by positivity
  have h100 := hok.c100
  have hnk : (q.nK : ℤ) = (q.n : ℤ) * q.nSub := by simp [Sr2h2qcfgP.nK]
  have hbw : |(q.n : ℤ) * q.nSub| ≤ lim.word := by
    rw [abs_of_nonneg (by positivity)]; exact_mod_cast hnK
  light_set ((q.nK : ℕ) : ℤ) using Sr2h2qcfgP.Lc, sr2h2qcfglL, Sr2h2qcfgP.nK,
    sr2h2qcfgT, sr2h2qcfglT
  light_piece (sr2h2qcfg_zero_ends (P := P) (d := d) q hok 0 0 0 0 0 0 q.μ0 hF0) using sr2h2qcfgT, sr2h2qcfglT, Sr2h2qcfgP.nK with σ
    ⟨kk1, hl1, hF1, hz1⟩
  obtain ⟨σl, σm⟩ := σ
  dsimp only at hl1 hF1 hz1
  subst hl1
  light_piece (sr2h2qcfg_count_ends (P := P) (d := d) q hok 0 0 0 0 0 kk1 σm hF1 hz1) using
    sr2h2qcfgT, sr2h2qcfglT, Sr2h2qcfgP.nK with σ ⟨y9, y10, y11, y12, hl2, hC2⟩
  obtain ⟨σl, σm⟩ := σ
  dsimp only at hl2 hC2
  subst hl2
  light_piece (sr2h2qcfg_pref_ends (P := P) (d := d) q hok q.n y9 y10 y11 y12 kk1 σm hC2) using
    sr2h2qcfgT, sr2h2qcfglT, Sr2h2qcfgP.nK with σ ⟨kk3, hl3, hP3⟩
  obtain ⟨σl, σm⟩ := σ
  dsimp only at hl3 hP3
  subst hl3
  light_piece (sr2h2qcfg_copy_ends (P := P) (d := d) q hok q.n y9 y10 y11 y12 kk3 σm hP3) using
    sr2h2qcfgT, sr2h2qcfglT, Sr2h2qcfgP.nK with σ ⟨kk4, hl4, hC4⟩
  obtain ⟨σl, σm⟩ := σ
  dsimp only at hl4 hC4
  subst hl4
  light_piece (sr2h2qcfg_fill_ends (P := P) (d := d) q hok q.n y9 y10 y11 y12 kk4 σm hC4) using
    sr2h2qcfgT, sr2h2qcfglT, Sr2h2qcfgP.nK with σ ⟨z9, z10, z11, z12, hl5, hI5⟩
  obtain ⟨σl, σm⟩ := σ
  dsimp only at hl5 hI5
  subst hl5
  light_set ((0 : ℕ) : ℤ) using sr2h2qcfgT, sr2h2qcfglT, Sr2h2qcfgP.nK
  obtain ⟨hF, hCO, hPOS, hCJ, hCM⟩ := hI5
  refine ⟨by simp [Sr2h2qcfgP.Lc, sr2h2qcfglL, setLocal], hCO, ?_, fun k hk => ⟨hCJ k hk, hCM k hk⟩, hF⟩
  exact sr2h2qcfg_pre_le q.lo q.n q.nSub q.sb hok.sbl

end Top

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


namespace APSPResearch.Modular.SharedRows

open Light

/-! ## Part R -/

section R

variable {lim : Limits}

/-- **Bridge R.** The edge words of an edge list `lst` enumerating `sr2lcEdges` (with `lab.etup < lab.nT`), stored at
`EDG + 5 q + f` and the sub-pool table `μ (SB + j) = sub j`, give the data hypotheses of `sr2h2qcfrrBody_meets`
for `nE := lst.length`, `ed := sr2h2qczEd lab.etup lst`, `sb := sr2h2qczSb sub lst`, `n := E.x.n`, `nT := lab.nT`,
and rewrite the part's output lists: `sr2h2qcfrrDl = sr2h2qcfrrAll lab.nT (sr2hpcRows ..)`, `sr2h2qcfrrBl = sr2h2qcfrrBlk ..`;
`|Dl| ≤ nE`. -/
theorem sr2h2qcfza_brR (E : Sr2PlanEnv) {nSub : ℕ} (sub : Fin E.x.n → Fin nSub)
    (Fr : Sr2hpxFr E nSub) (lab : Sr2lvtLab E.x.n E.x.n nSub)
    (lst : List (Sr2lcEdge E.x.n E.x.n nSub))
    (hl : lst.toFinset = sr2lcEdges (rootInstOfListInst E.x E.w) sub Fr.F)
    (hτ : ∀ x ∈ sr2lcEdges (rootInstOfListInst E.x E.w) sub Fr.F, lab.etup x < lab.nT)
    {μ : ℕ → ℤ} {EDG SB : ℕ}
    (hedm : ∀ q < lst.length, ∀ f < 5, μ (EDG + 5 * q + f) = (sr2h2qczEd lab.etup lst q f : ℤ))
    (hsbm : ∀ j : Fin E.x.n, μ (SB + j.val) = ((sub j).val : ℤ))
    (hnT : (lab.nT : ℤ) ≤ lim.word) :
    (∀ q < lst.length, ∀ f < 5, μ (EDG + 5 * q + f) = (sr2h2qczEd lab.etup lst q f : ℤ)) ∧
    (∀ q < lst.length, μ (SB + sr2h2qczEd lab.etup lst q 1) = (sr2h2qczSb sub lst q : ℤ)) ∧
    (∀ q < lst.length, sr2h2qczEd lab.etup lst q 2 < E.x.n ∧ sr2h2qczEd lab.etup lst q 3 < nSub ∧
      sr2h2qczEd lab.etup lst q 0 < E.x.n ∧ sr2h2qczSb sub lst q < nSub ∧
      (sr2h2qczEd lab.etup lst q 4 : ℤ) ≤ lim.word) ∧
    (∀ q < lst.length, sr2h2qczEd lab.etup lst q 4 < lab.nT) ∧
    (∀ q < lst.length, sr2h2qczEd lab.etup lst q 1 < E.x.n) ∧
    sr2h2qcfrrDl E.x.n nSub lst.length (sr2h2qczEd lab.etup lst) (sr2h2qczSb sub lst) =
      sr2h2qcfrrAll lab.nT (sr2hpcRows E sub Fr lab) ∧
    sr2h2qcfrrBl E.x.n nSub lst.length (sr2h2qczEd lab.etup lst) (sr2h2qczSb sub lst) =
      sr2h2qcfrrBlk lab.nT (sr2hpcRows E sub Fr lab) ∧
    (sr2h2qcfrrAll lab.nT (sr2hpcRows E sub Fr lab)).length ≤ lst.length := by
  have hE := sr2h2qcfz_enum E sub Fr lab lst hl hτ
  have hR := sr2h2qcf_rows_sorted E sub Fr lab
  have hDl := sr2h2qcfrr_dl_eq hE hR
  have hj : ∀ q < lst.length, sr2h2qczEd lab.etup lst q 1 < E.x.n := by
    intro q hq
    have hg : lst[q]? = some lst[q] := List.getElem?_eq_getElem hq
    simp only [sr2h2qczEd, hg]
    simpa using (lst[q]).2.1.isLt
  refine ⟨hedm, ?_, ?_, ?_, hj, hDl, sr2h2qcfrr_bl_eq hE hR, ?_⟩
  · intro q hq
    have hg : lst[q]? = some lst[q] := List.getElem?_eq_getElem hq
    have h1 : sr2h2qczEd lab.etup lst q 1 = (lst[q]).2.1.val := by simp [sr2h2qczEd, hg]
    have h2 : sr2h2qczSb sub lst q = (sub (lst[q]).2.1).val := by simp [sr2h2qczSb, hg]
    rw [h1, h2]
    exact hsbm (lst[q]).2.1
  · intro q hq
    obtain ⟨b0, b1, b2, b3, b4⟩ := hE.1 q hq
    have : (sr2h2qczEd lab.etup lst q 4 : ℤ) ≤ lab.nT := by exact_mod_cast b0.le
    exact ⟨b1, b2, b3, b4, by omega⟩
  · intro q hq; exact (hE.1 q hq).1
  · rw [← hDl]; exact sr2h2qcfrr_dl_len

end R

/-! ## Part C -/

section C

/-- The words `3, 4` of row `q` (donor block `d1`, sub-pool `d2`) and the cell key. -/
def sr2h2qcfzbD1 (RD : List (List ℤ)) (q : ℕ) : ℕ := ((RD.getD q []).getD 3 0).toNat
def sr2h2qcfzbD2 (RD : List (List ℤ)) (q : ℕ) : ℕ := ((RD.getD q []).getD 4 0).toNat
def sr2h2qcfzbKey (nSub : ℕ) (RD : List (List ℤ)) (q : ℕ) : ℕ :=
  sr2h2qcfzbD1 RD q * nSub + sr2h2qcfzbD2 RD q

/-- `lo q`: the start of the run of row `q` in `CJ` (`CO[key]`). -/
def sr2h2qcfzbLo (clo : ℕ → ℕ) (n nSub : ℕ) (sb : ℕ → ℕ) (RD : List (List ℤ)) (q : ℕ) : ℕ :=
  sr2h2qcfgPre clo n nSub sb (sr2h2qcfzbKey nSub RD q)

/-- `run q`: the names of the cells of the key of row `q` (`% n`). -/
def sr2h2qcfzbRun (clo : ℕ → ℕ) (n nSub : ℕ) (sb : ℕ → ℕ) (RD : List (List ℤ)) (q : ℕ) : List ℕ :=
  (sr2h2qcfgCl clo n nSub sb (n * n) (sr2h2qcfzbKey nSub RD q)).map (· % n)

theorem sr2h2qcfzb_row {n nSub nT : ℕ} (R : ℕ → List ((Fin n × Fin nSub) × (Fin n × Fin nSub)))
    {q : ℕ} (hq : q < (sr2h2qcfrrAll nT R).length) :
    ∃ τ < nT, ∃ x ∈ R τ, (sr2h2qcfrrAll nT R).getD q [] = sr2h2qcfrrRec τ x := by
  obtain ⟨τ, hτ, x, hx, h⟩ := sr2h2qcfzd_rec_of_mem (List.getElem_mem hq)
  refine ⟨τ, hτ, x, hx, ?_⟩
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq, h]

/-- Division and remainder by `nSub` of a key. -/
theorem sr2h2qcfzb_key_inj {a b c d s : ℕ} (hb : b < s) (hd : d < s) (h : a * s + b = c * s + d) :
    a = c ∧ b = d := by
  have h1 : (a * s + b) / s = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hb]; simp
  have h2 : (c * s + d) / s = c := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hd]; simp
  have hac : a = c := by rw [← h1, ← h2, h]
  subst hac
  exact ⟨rfl, by omega⟩

/-- The cell list of a key `d1 nSub + d2`: nodup names, membership = enabled names. -/
theorem sr2h2qcfzb_run_spec (E : Sr2PlanEnv) {nSub : ℕ} (sub : Fin E.x.n → Fin nSub)
    (clo sb : ℕ → ℕ) (hsbl : ∀ j, sb j < nSub)
    (hsb : ∀ (j : ℕ) (h : j < E.x.n), sb j = (sub ⟨j, h⟩).val)
    (hpos : ∀ (d1 j : ℕ) (h1 : d1 < E.x.n) (hj : j < E.x.n),
      0 < sr2h2qcfgD clo (d1 * E.x.n + j) ↔
        ((rootInstOfListInst E.x E.w).L ⟨d1, h1⟩ ⟨j, hj⟩).Nonempty)
    (d1 d2 : ℕ) (h1 : d1 < E.x.n) (h2 : d2 < nSub) :
    ((sr2h2qcfgCl clo E.x.n nSub sb (E.x.n * E.x.n) (d1 * nSub + d2)).map (· % E.x.n)).Nodup ∧
    ∀ j, j ∈ (sr2h2qcfgCl clo E.x.n nSub sb (E.x.n * E.x.n) (d1 * nSub + d2)).map (· % E.x.n) ↔
      sr2h2qcfzdEnN E sub d1 d2 j := by
  have hn : 0 < E.x.n := by omega
  have hmemCl : ∀ q, q ∈ sr2h2qcfgCl clo E.x.n nSub sb (E.x.n * E.x.n) (d1 * nSub + d2) ↔
      q < E.x.n * E.x.n ∧ 0 < sr2h2qcfgD clo q ∧ q / E.x.n * nSub + sb (q % E.x.n) = d1 * nSub + d2 := by
    intro q
    unfold sr2h2qcfgCl
    simp only [List.mem_filter, List.mem_range, sr2h2qcfgKey]
    exact and_congr_right fun _ => decide_eq_true_iff
  have hdiv : ∀ j, j < E.x.n → (d1 * E.x.n + j) / E.x.n = d1 := by
    intro j hj
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hj, Nat.add_zero]
  have hmod : ∀ j, j < E.x.n → (d1 * E.x.n + j) % E.x.n = j := by
    intro j hj
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  have hq1 : ∀ q ∈ sr2h2qcfgCl clo E.x.n nSub sb (E.x.n * E.x.n) (d1 * nSub + d2),
      q = d1 * E.x.n + q % E.x.n ∧ sb (q % E.x.n) = d2 := by
    intro q hq
    obtain ⟨-, -, hk⟩ := (hmemCl q).1 hq
    obtain ⟨e1, e2⟩ := sr2h2qcfzb_key_inj (hsbl _) h2 hk
    refine ⟨?_, e2⟩
    have := Nat.div_add_mod q E.x.n
    rw [e1] at this
    linarith [Nat.mul_comm E.x.n d1]
  constructor
  · refine List.Nodup.map_on ?_ ((List.nodup_range).filter _)
    intro x hx y hy hxy
    rw [(hq1 x hx).1, (hq1 y hy).1]
    have hxy' : x % E.x.n = y % E.x.n := hxy
    rw [hxy']
  · intro j
    rw [List.mem_map]
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨e1, e2⟩ := hq1 q hq
      obtain ⟨hlt, hD, -⟩ := (hmemCl q).1 hq
      have hj : q % E.x.n < E.x.n := Nat.mod_lt _ hn
      refine ⟨hj, h1, h2, ?_⟩
      unfold sr2hpcEn
      rw [decide_eq_true_iff]
      refine ⟨Fin.ext (by simp only; rw [← hsb _ hj]; exact e2), ?_⟩
      rw [← hpos d1 _ h1 hj, ← e1]
      exact hD
    · rintro ⟨hj, h1x, h2x, he⟩
      unfold sr2hpcEn at he
      rw [decide_eq_true_iff] at he
      obtain ⟨hs, hL⟩ := he
      refine ⟨d1 * E.x.n + j, ?_, hmod j hj⟩
      rw [hmemCl, hdiv j hj, hmod j hj]
      refine ⟨?_, (hpos d1 j h1 hj).2 hL, ?_⟩
      · calc d1 * E.x.n + j < d1 * E.x.n + E.x.n := by omega
          _ = (d1 + 1) * E.x.n := by ring
          _ ≤ E.x.n * E.x.n := Nat.mul_le_mul_right _ h1
      · rw [hsb j hj]
        have := congrArg Fin.val hs
        simp only at this
        rw [this]

/-- The rows list of stage C: all rows of all tuples. -/
abbrev sr2h2qcfzbAll (E : Sr2PlanEnv) {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub)
    (lab : Sr2lvtLab E.x.n E.x.n nSub) : List (List ℤ) :=
  sr2h2qcfrrAll lab.nT (sr2hpcRows E sub Fr lab)

/-- The words of row `q`. -/
theorem sr2h2qcfzb_words (E : Sr2PlanEnv) {nSub : ℕ} (sub : Fin E.x.n → Fin nSub)
    (Fr : Sr2hpxFr E nSub) (lab : Sr2lvtLab E.x.n E.x.n nSub) {q : ℕ}
    (hq : q < (sr2h2qcfzbAll E sub Fr lab).length) :
    ∃ τ < lab.nT, ∃ x ∈ sr2hpcRows E sub Fr lab τ,
      sr2h2qcfzdTq (sr2h2qcfzbAll E sub Fr lab) q = τ ∧
      sr2h2qcfzdBk (sr2h2qcfzbAll E sub Fr lab) q = x.1.1.val ∧
      sr2h2qcfzbD1 (sr2h2qcfzbAll E sub Fr lab) q = x.2.1.val ∧
      sr2h2qcfzbD2 (sr2h2qcfzbAll E sub Fr lab) q = x.2.2.val ∧
      (∀ f < 6, (((sr2h2qcfzbAll E sub Fr lab).getD q []).getD f 0) =
        (sr2h2qcfrrRec τ x).getD f 0) := by
  obtain ⟨τ, hτ, x, hx, hrow⟩ := sr2h2qcfzb_row (sr2hpcRows E sub Fr lab) hq
  refine ⟨τ, hτ, x, hx, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [sr2h2qcfzdTq, sr2h2qcfzbAll]; rw [hrow]; simp [sr2h2qcfrrRec]
  · simp only [sr2h2qcfzdBk, sr2h2qcfzbAll]; rw [hrow]; simp [sr2h2qcfrrRec]
  · simp only [sr2h2qcfzbD1, sr2h2qcfzbAll]; rw [hrow]; simp [sr2h2qcfrrRec]
  · simp only [sr2h2qcfzbD2, sr2h2qcfzbAll]; rw [hrow]; simp [sr2h2qcfrrRec]
  · intro f _
    simp only [sr2h2qcfzbAll, hrow]

set_option maxHeartbeats 3200000 in
/-- **Bridge C.** From part R's output (`sr2h2qcfrrRows μ RD0 (sr2h2qcfzbAll ..)`, which is `Dl` rewritten by `sr2h2qcfza_brR`)
and stage G's post (`CO[i] = pre i`, `pre (n nSub) ≤ n n`, `SegN` of the `% n` names of the cells of key `k` at
`CJ + pre k`), the data hypotheses of `sr2h2qcfcBody_meets` for
`tq := sr2h2qcfzdTq RD`, `blk := sr2h2qcfzdBk RD`, `d1 := sr2h2qcfzbD1 RD`, `d2 := sr2h2qcfzbD2 RD`,
`lo := sr2h2qcfzbLo clo n nSub sb RD`, `run := sr2h2qcfzbRun clo n nSub sb RD`, `bl := sr2h2qcfzdBl E`,
`ri := sr2h2qcfzdRi E`, `nCO := n * nSub + 1`, `nCJ := n * n`, `nR := RD.length`, in the order of the meets lemma
(hτ hD1 hD2 hblk hlo hhi hrun hkey hlob htg hbq, hbn, hjw htw hKw hD2w hbw, hrw), and the nodup/membership data of
`sr2h2qcfzd_c_time`. -/
theorem sr2h2qcfza_brC (E : Sr2PlanEnv) {nSub : ℕ} (sub : Fin E.x.n → Fin nSub)
    (Fr : Sr2hpxFr E nSub) (lab : Sr2lvtLab E.x.n E.x.n nSub) (clo sb : ℕ → ℕ)
    (hsbl : ∀ j, sb j < nSub)
    (hsb : ∀ (j : ℕ) (h : j < E.x.n), sb j = (sub ⟨j, h⟩).val)
    (hpos : ∀ (d1 j : ℕ) (h1 : d1 < E.x.n) (hj : j < E.x.n),
      0 < sr2h2qcfgD clo (d1 * E.x.n + j) ↔
        ((rootInstOfListInst E.x E.w).L ⟨d1, h1⟩ ⟨j, hj⟩).Nonempty)
    {lim : Limits} {μ : ℕ → ℤ} {RD0 CO CJ : ℕ}
    (hRows : sr2h2qcfrrRows μ RD0 (sr2h2qcfzbAll E sub Fr lab))
    (hCO : ∀ i ≤ E.x.n * nSub, μ (CO + i) = (sr2h2qcfgPre clo E.x.n nSub sb i : ℕ))
    (hPre : sr2h2qcfgPre clo E.x.n nSub sb (E.x.n * nSub) ≤ E.x.n * E.x.n)
    (hSeg : ∀ k < E.x.n * nSub, SegN μ (CJ + sr2h2qcfgPre clo E.x.n nSub sb k)
      ((sr2h2qcfgCl clo E.x.n nSub sb (E.x.n * E.x.n) k).map (· % E.x.n)))
    (hn : (E.x.n : ℤ) ≤ lim.word) (hnT : (lab.nT : ℤ) ≤ lim.word)
    (hKn : ((E.x.n * nSub : ℕ) : ℤ) ≤ lim.word) :
    let RD := sr2h2qcfzbAll E sub Fr lab
    let lo := sr2h2qcfzbLo clo E.x.n nSub sb RD
    let run := sr2h2qcfzbRun clo E.x.n nSub sb RD
    (∀ q < RD.length, μ (RD0 + 6 * q) = sr2h2qcfzdTq RD q) ∧
    (∀ q < RD.length, μ (RD0 + 6 * q + 3) = (sr2h2qcfzbD1 RD q : ℕ)) ∧
    (∀ q < RD.length, μ (RD0 + 6 * q + 4) = (sr2h2qcfzbD2 RD q : ℕ)) ∧
    (∀ q < RD.length, μ (RD0 + 6 * q + 1) = (sr2h2qcfzdBk RD q : ℕ)) ∧
    (∀ q < RD.length, μ (CO + (sr2h2qcfzbD1 RD q * nSub + sr2h2qcfzbD2 RD q)) = (lo q : ℕ)) ∧
    (∀ q < RD.length, μ (CO + (sr2h2qcfzbD1 RD q * nSub + sr2h2qcfzbD2 RD q) + 1) =
      ((lo q + (run q).length : ℕ) : ℤ)) ∧
    (∀ q < RD.length, ∀ k < (run q).length, μ (CJ + lo q + k) = ((run q).getD k 0 : ℕ)) ∧
    (∀ q < RD.length, sr2h2qcfzbD1 RD q * nSub + sr2h2qcfzbD2 RD q + 1 < E.x.n * nSub + 1) ∧
    (∀ q < RD.length, lo q + (run q).length ≤ E.x.n * E.x.n) ∧
    (∀ q < RD.length, 0 ≤ sr2h2qcfzdTq RD q ∧ sr2h2qcfzdTq RD q < lab.nT) ∧
    (∀ q < RD.length, sr2h2qcfzdBk RD q < E.x.n) ∧
    (∀ k < E.R, sr2h2qcfzdBl E k < E.x.n) ∧
    (∀ q < RD.length, ∀ k < (run q).length, ((run q).getD k 0 : ℤ) ≤ lim.word) ∧
    (∀ q < RD.length, |sr2h2qcfzdTq RD q| ≤ lim.word) ∧
    (∀ q < RD.length, ((sr2h2qcfzbD1 RD q * nSub + sr2h2qcfzbD2 RD q : ℕ) : ℤ) ≤ lim.word) ∧
    (∀ q < RD.length, (sr2h2qcfzbD2 RD q : ℤ) ≤ lim.word) ∧
    (∀ q < RD.length, (sr2h2qcfzdBk RD q : ℤ) ≤ lim.word) ∧
    (∀ k < E.R, (sr2h2qcfzdRi E k : ℤ) ≤ lim.word) ∧
    (∀ q < RD.length, (run q).Nodup ∧ ∀ j, j ∈ run q ↔ sr2h2qcfzdEnN E sub
      (((RD.getD q []).getD 3 0).toNat) (((RD.getD q []).getD 4 0).toNat) j) := by
  intro RD lo run
  -- per-row facts
  have hrowf : ∀ q < RD.length, sr2h2qcfzbD1 RD q < E.x.n ∧ sr2h2qcfzbD2 RD q < nSub ∧
      sr2h2qcfzbKey nSub RD q < E.x.n * nSub ∧ sr2h2qcfzdBk RD q < E.x.n ∧
      sr2h2qcfzdTq RD q = ((sr2h2qcfzdTq RD q).toNat : ℤ) ∧ (sr2h2qcfzdTq RD q).toNat < lab.nT := by
    intro q hq
    obtain ⟨τ, hτ, x, hx, e0, e1, e3, e4, -⟩ := sr2h2qcfzb_words E sub Fr lab hq
    have d1l : sr2h2qcfzbD1 RD q < E.x.n := by rw [e3]; exact x.2.1.isLt
    have d2l : sr2h2qcfzbD2 RD q < nSub := by rw [e4]; exact x.2.2.isLt
    refine ⟨d1l, d2l, ?_, by rw [e1]; exact x.1.1.isLt, by rw [e0]; simp, by rw [e0]; simpa using hτ⟩
    unfold sr2h2qcfzbKey
    calc _ < (sr2h2qcfzbD1 RD q + 1) * nSub := by rw [Nat.add_mul]; omega
      _ ≤ E.x.n * nSub := Nat.mul_le_mul_right _ d1l
  have hkeyid : ∀ q, sr2h2qcfzbKey nSub RD q = sr2h2qcfzbD1 RD q * nSub + sr2h2qcfzbD2 RD q := fun _ => rfl
  have hlen : ∀ q, (run q).length = sr2h2qcfgCnt clo E.x.n nSub sb (E.x.n * E.x.n) (sr2h2qcfzbKey nSub RD q) := by
    intro q; simp [run, sr2h2qcfzbRun, sr2h2qcfgCnt]
  have hsucc : ∀ q, lo q + (run q).length = sr2h2qcfgPre clo E.x.n nSub sb (sr2h2qcfzbKey nSub RD q + 1) := by
    intro q
    rw [sr2h2qcfg_pre_succ, hlen]; rfl
  have hnat : ∀ q < RD.length, sr2h2qcfzdBk RD q ≤ E.x.n := fun q hq => (hrowf q hq).2.2.2.1.le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    have := hRows q hq 0 (by norm_num)
    simpa [sr2h2qcfzdTq] using this
  · intro q hq
    obtain ⟨τ, hτ, x, hx, e0, e1, e3, e4, ew⟩ := sr2h2qcfzb_words E sub Fr lab hq
    have := hRows q hq 3 (by norm_num)
    rw [ew 3 (by norm_num)] at this
    rw [e3]
    simpa [sr2h2qcfrrRec] using this
  · intro q hq
    obtain ⟨τ, hτ, x, hx, e0, e1, e3, e4, ew⟩ := sr2h2qcfzb_words E sub Fr lab hq
    have := hRows q hq 4 (by norm_num)
    rw [ew 4 (by norm_num)] at this
    rw [e4]
    simpa [sr2h2qcfrrRec] using this
  · intro q hq
    obtain ⟨τ, hτ, x, hx, e0, e1, e3, e4, ew⟩ := sr2h2qcfzb_words E sub Fr lab hq
    have := hRows q hq 1 (by norm_num)
    rw [ew 1 (by norm_num)] at this
    rw [e1]
    simpa [sr2h2qcfrrRec] using this
  · intro q hq
    have hk := (hrowf q hq).2.2.1
    have := hCO _ hk.le
    exact this
  · intro q hq
    have hk := (hrowf q hq).2.2.1
    have := hCO _ (by omega : sr2h2qcfzbKey nSub RD q + 1 ≤ E.x.n * nSub)
    rw [← hsucc] at this
    simpa [hkeyid, add_assoc] using this
  · intro q hq k hk
    have hk0 := (hrowf q hq).2.2.1
    have hseg := hSeg _ hk0
    have hk' : k < ((sr2h2qcfgCl clo E.x.n nSub sb (E.x.n * E.x.n) (sr2h2qcfzbKey nSub RD q)).map
        (· % E.x.n)).length := by simpa [run, sr2h2qcfzbRun] using hk
    have := hseg k (by simpa using hk')
    simp only [lo, sr2h2qcfzbLo, add_assoc] at this ⊢
    have e : (run q).getD k 0 = ((sr2h2qcfgCl clo E.x.n nSub sb (E.x.n * E.x.n)
        (sr2h2qcfzbKey nSub RD q)).map (· % E.x.n))[k]'hk' := List.getD_eq_getElem _ _ hk'
    rw [this, e]
    simp
  · intro q hq
    exact Nat.succ_lt_succ (hrowf q hq).2.2.1
  · intro q hq
    rw [hsucc]
    refine le_trans (sr2h2qcfg_pre_mono _ _ _ _ (by have := (hrowf q hq).2.2.1; omega)) hPre
  · intro q hq
    obtain ⟨-, -, -, -, h5, h6⟩ := hrowf q hq
    rw [h5]; constructor
    · positivity
    · exact_mod_cast h6
  · intro q hq; exact (hrowf q hq).2.2.2.1
  · intro k hk
    unfold sr2h2qcfzdBl
    rw [dif_pos hk]; exact (E.readBlk ⟨k, hk⟩).isLt
  · intro q hq k hk
    have hmem : (run q).getD k 0 ∈ run q := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; simp
    have hmem' := hmem
    simp only [run, sr2h2qcfzbRun, List.mem_map] at hmem'
    obtain ⟨y, -, hy⟩ := hmem'
    have : (run q).getD k 0 < E.x.n := by rw [show (run q).getD k 0 = y % E.x.n from hy.symm]; exact Nat.mod_lt _ (by have := (hrowf q hq).1; omega)
    have : ((run q).getD k 0 : ℤ) ≤ E.x.n := by exact_mod_cast this.le
    omega
  · intro q hq
    obtain ⟨-, -, -, -, h5, h6⟩ := hrowf q hq
    rw [h5, abs_of_nonneg (by positivity)]
    have : ((sr2h2qcfzdTq RD q).toNat : ℤ) ≤ lab.nT := by exact_mod_cast h6.le
    omega
  · intro q hq
    have := (hrowf q hq).2.2.1
    have : ((sr2h2qcfzbD1 RD q * nSub + sr2h2qcfzbD2 RD q : ℕ) : ℤ) ≤ ((E.x.n * nSub : ℕ) : ℤ) := by
      exact_mod_cast this.le
    omega
  · intro q hq
    obtain ⟨h1, h2, h3, -⟩ := hrowf q hq
    have : sr2h2qcfzbD2 RD q ≤ E.x.n * nSub := by
      calc _ ≤ nSub := h2.le
        _ = 1 * nSub := (one_mul _).symm
        _ ≤ E.x.n * nSub := Nat.mul_le_mul_right _ (by omega)
    have : (sr2h2qcfzbD2 RD q : ℤ) ≤ ((E.x.n * nSub : ℕ) : ℤ) := by exact_mod_cast this
    omega
  · intro q hq
    have := hnat q hq
    have : (sr2h2qcfzdBk RD q : ℤ) ≤ E.x.n := by exact_mod_cast this
    omega
  · intro k hk
    unfold sr2h2qcfzdRi
    rw [dif_pos hk]
    have : ((E.readI ⟨k, hk⟩).val : ℤ) ≤ E.x.n := by exact_mod_cast (E.readI ⟨k, hk⟩).isLt.le
    omega
  · intro q hq
    obtain ⟨τ, hτ, x, hx, e0, e1, e3, e4, ew⟩ := sr2h2qcfzb_words E sub Fr lab hq
    have := sr2h2qcfzb_run_spec E sub clo sb hsbl hsb hpos (sr2h2qcfzbD1 RD q) (sr2h2qcfzbD2 RD q)
      (hrowf q hq).1 (hrowf q hq).2.1
    exact this

theorem sr2h2qcfzb_nE (E : Sr2PlanEnv) {nSub : ℕ} (sub : Fin E.x.n → Fin nSub)
    (Fr : Sr2hpxFr E nSub) (lst : List (Sr2lcEdge E.x.n E.x.n nSub)) (hnd : lst.Nodup)
    (hl : lst.toFinset = sr2lcEdges (rootInstOfListInst E.x E.w) sub Fr.F) {B : ℕ}
    (hB : (sr2lcEdges (rootInstOfListInst E.x E.w) sub Fr.F).card ≤ B) : lst.length ≤ B := by
  rw [← hl, List.toFinset_card_of_nodup hnd] at hB
  exact hB

end C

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


/-!
# Hub planner core, stage F RAM, part W (binary-search variant): lower bound (`ModSr2Hub2PlanQCoreFRamWBsSrch`)

`sr2h2qcfwbsLB` (args `[0, a, L, x]`): for the array `A[u] = M[a + u]`, `u < L`, with `A < x` exactly on the prefix `u < ans`, returns `ans`
(the lower bound). No division: the bit length `j` of `L` is found by doubling, then for `t < j` the step `2^(j-1-t)` is recomputed by
doubling (time `O(j^2)`, `j = Nat.size L`). Memory untouched.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Locals `4` pos, `5` s, `6` j, `7` t, `8` step, `9` q, `10` cand, `11` w. -/
def sr2h2qcfwbsLB : Stmt :=
  .set 5 (k 1) ;;
  .while (v 5 ≤' v 2) (.set 5 (v 5 +' v 5) ;; .set 6 (v 6 +' k 1)) ;;
  Stmt.for 7 (v 6) (
    .set 8 (k 1) ;;
    Stmt.for 9 ((v 6 -' v 7) -' k 1) (.set 8 (v 8 +' v 8)) ;;
    .set 10 (v 4 +' v 8) ;;
    .ite (v 10 ≤' v 2)
      (.set 11 (M ((v 1 +' v 10) -' k 1)) ;; .ite (v 11 <' v 3) (.set 4 (v 10)) .skip)
      .skip) ;;
  .set 0 (v 4)

/-- The time of the search for an array of length `L`. -/
def sr2h2qcfwbsLBT (L : ℕ) : ℕ := 40 * Nat.size L * Nat.size L + 450 * Nat.size L + 100

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
/-- Phase 1: the bit length. -/
theorem sr2h2qcfwbsLB_ph1 {μ : ℕ → ℤ} {a L x : ℕ} (hw : (2 : ℤ) * L + x + 4 ≤ lim.word) :
    Ends lim P d (.while (v 5 ≤' v 2) (.set 5 (v 5 +' v 5) ;; .set 6 (v 6 +' k 1)))
      ⟨frame [0, (a : ℤ), L, x, 0, 1, 0, 0, 0, 0, 0, 0], μ⟩ (Nat.size L * 30 + 20)
      fun σ => σ = ⟨frame [0, (a : ℤ), L, x, 0, ((2 ^ Nat.size L : ℕ) : ℤ), (Nat.size L : ℕ), 0, 0, 0, 0, 0], μ⟩ := by
  have hlt : L < 2 ^ Nat.size L := Nat.lt_size_self L
  refine Ends.whileBlock (fun m σ => σ = ⟨frame [0, (a : ℤ), L, x, 0, ((2 ^ m : ℕ) : ℤ), (m : ℕ), 0, 0, 0, 0, 0], μ⟩)
    (Nat.size L) (by simp) ?round ?done (by simp only [Cond.cost, Expr.cost, Stmt.blockCost]; omega)
  case round =>
    rintro m σ hm rfl
    have h1 : 2 ^ m ≤ L := Nat.lt_size.1 hm
    have h2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    have h3 : m < 2 ^ m := Nat.lt_two_pow_self
    rw [h2]
    generalize 2 ^ m = s at h1 h3 ⊢
    exact ⟨by light_side, by light_side, by light_side, by simp [update_frame_setLocal]⟩
  case done =>
    rintro σ rfl
    refine ⟨by light_side, ?_, rfl⟩
    rw [Cond.holds_le]
    simp only [Expr.val, Op.eval, frame, List.getD_cons_succ, List.getD_cons_zero]
    omega

set_option maxHeartbeats 4000000 in
/-- The doubling loop: `step = 2^e`. -/
theorem sr2h2qcfwbsLB_pow {μ : ℕ → ℤ} {a L x pos s n t e : ℕ} {q cd w : ℤ} (hnt : n = t + 1 + e)
    (hn2 : (n : ℤ) + 2 ≤ lim.word) (hp2 : ((2 ^ e : ℕ) : ℤ) + 1 ≤ lim.word) :
    Ends lim P d (Stmt.for 9 ((v 6 -' v 7) -' k 1) (.set 8 (v 8 +' v 8)))
      ⟨frame [0, (a : ℤ), L, x, pos, s, n, t, 1, q, cd, w], μ⟩ (e * 40 + 40)
      fun σ => σ = ⟨frame [0, (a : ℤ), L, x, pos, s, n, t, ((2 ^ e : ℕ) : ℤ), e, cd, w], μ⟩ := by
  have hm : (e : ℤ) ≤ lim.word := by omega
  refine Ends.forVar (lim := lim) (P := P) (d := d) (i := 9) (hi := (v 6 -' v 7) -' k 1)
    (T := e * 40 + 40)
    (Q := fun σ => σ = ⟨frame [0, (a : ℤ), L, x, pos, s, n, t, ((2 ^ e : ℕ) : ℤ), e, cd, w], μ⟩)
    (fun m σ => σ = ⟨frame [0, (a : ℤ), L, x, pos, s, n, t, ((2 ^ m : ℕ) : ℤ), m, cd, w], μ⟩) e
    (fun _ => 20) ?s ?r ?d ?b hm ?t
  case s => rw [update_frame_setLocal]; simp [setLocal]
  case r =>
    rintro m σ hm' hl rfl
    have h2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    have h3 : 2 ^ (m + 1) ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) hm'
    rw [h2] at h3
    have h4 : m < 2 ^ m := Nat.lt_two_pow_self
    rw [h2]
    generalize 2 ^ m = s' at h3 h4 ⊢
    light_set ((s' : ℤ) + s')
    refine ⟨by simp [setLocal, frame], ?_⟩
    rw [update_frame_setLocal]
    simp [setLocal]
  case d =>
    rintro σ hσ rfl
    exact rfl
  case b =>
    rintro m σ hm' hl rfl
    refine ⟨by light_side, ?_⟩
    simp [Expr.val, frame]
    omega
  case t =>
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]
    nlinarith

set_option maxHeartbeats 8000000 in
/-- One round of the descent: the bit `e = n - t - 1`. -/
theorem sr2h2qcfwbsLB_round {μ : ℕ → ℤ} {a L x pos s n t e : ℕ} {st q cd w : ℤ} {A : ℕ → ℕ} {ans : ℕ}
    (hnt : n = t + 1 + e) (hLe : 2 ^ e ≤ L) (hpos : pos ≤ ans) (hposL : ans ≤ L)
    (hlt : ans < pos + 2 * 2 ^ e)
    (hmem : ∀ u < L, μ (a + u) = A u) (hsp : a + L ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hAlt : ∀ u < ans, A u < x) (hAge : ∀ u, ans ≤ u → u < L → x ≤ A u)
    (hw : (2 : ℤ) * L + x + 4 ≤ lim.word) (hn2 : (n : ℤ) + 2 ≤ lim.word) :
    Ends lim P d (.set 8 (k 1) ;;
      Stmt.for 9 ((v 6 -' v 7) -' k 1) (.set 8 (v 8 +' v 8)) ;;
      .set 10 (v 4 +' v 8) ;;
      .ite (v 10 ≤' v 2)
        (.set 11 (M ((v 1 +' v 10) -' k 1)) ;; .ite (v 11 <' v 3) (.set 4 (v 10)) .skip)
        .skip)
      ⟨frame [0, (a : ℤ), L, x, pos, s, n, t, st, q, cd, w], μ⟩ (e * 40 + 400)
      fun σ => ∃ (pos' : ℕ) (st' q' cd' w' : ℤ), pos' ≤ ans ∧ ans < pos' + 2 ^ e ∧
        σ = ⟨frame [0, (a : ℤ), L, x, pos', s, n, t, st', q', cd', w'], μ⟩ := by
  have h2e : 2 ^ e ≤ L := hLe
  have hp2 : ((2 ^ e : ℕ) : ℤ) + 1 ≤ lim.word := by
    have : ((2 ^ e : ℕ) : ℤ) ≤ L := by exact_mod_cast hLe
    omega
  light_set (1 : ℤ)
  refine Ends.pieceThen (T₁ := e * 40 + 40) (sr2h2qcfwbsLB_pow (P := P) (d := d) (a := a) (L := L) (x := x)
    (pos := pos) (s := s) (n := n) (t := t) (q := q) (cd := cd) (w := w) (e := e) hnt hn2 hp2) ?_
    (by simp [Expr.cost] <;> omega)
  rintro σ rfl
  generalize hpe : 2 ^ e = pe at *
  have hpe1 : 1 ≤ pe := by rw [← hpe]; exact Nat.one_le_two_pow
  have hposL' : pos ≤ L := by omega
  light_set ((pos + pe : ℕ) : ℤ)
  light_if hle hnle : ((pos + pe : ℕ) : ℤ) ≤ (L : ℤ)
  · have hle' : pos + pe ≤ L := by exact_mod_cast hle
    have hld : μ (((a : ℤ) + ((pos + pe : ℕ) : ℤ) - 1).toNat) = A (pos + pe - 1) := by
      have : ((a : ℤ) + ((pos + pe : ℕ) : ℤ) - 1).toNat = a + (pos + pe - 1) := by omega
      rw [this]; exact hmem _ (by omega)
    have hld2 : μ (((a : ℤ) + ((pos : ℤ) + pe)).toNat - 1) = A (pos + pe - 1) := by
      have : ((a : ℤ) + ((pos : ℤ) + pe)).toNat - 1 = a + (pos + pe - 1) := by omega
      rw [this]; exact hmem _ (by omega)
    light_set ((A (pos + pe - 1) : ℕ) : ℤ) using hld, hld2
    light_if hlt hnlt : ((A (pos + pe - 1) : ℕ) : ℤ) < (x : ℤ)
    · have hlt' : A (pos + pe - 1) < x := by exact_mod_cast hlt
      have hca : pos + pe ≤ ans := by
        by_contra h
        have := hAge (pos + pe - 1) (by omega) (by omega)
        omega
      light_set ((pos + pe : ℕ) : ℤ)
      exact ⟨pos + pe, _, _, _, _, hca, by omega, rfl⟩
    · have hnlt' : x ≤ A (pos + pe - 1) := by
        have : ¬ A (pos + pe - 1) < x := fun h => hnlt (by exact_mod_cast h)
        omega
      have hca : ans < pos + pe := by
        by_contra h
        have := hAlt (pos + pe - 1) (by omega)
        omega
      light_skip
      exact ⟨pos, _, _, _, _, hpos, by omega, rfl⟩
  · have hca : ans < pos + pe := by
      have : ¬ pos + pe ≤ L := fun h => hnle (by exact_mod_cast h)
      omega
    light_skip
    exact ⟨pos, _, _, _, _, hpos, by omega, rfl⟩


theorem sr2h2qcfwbsLB_tarith (S : ℕ) :
    S * 30 + 20 + (S * (S * 40 + 408) + 6) + 8 ≤ 40 * S * S + 450 * S + 100 := by
  have e1 : 40 * S * S = 40 * (S * S) := by ring
  have e2 : S * (S * 40 + 408) = 40 * (S * S) + 408 * S := by ring
  omega

set_option maxHeartbeats 8000000 in
/-- **The lower bound.** -/
theorem sr2h2qcfwbsLB_meets {p : ℕ} (hp : P[p]? = some sr2h2qcfwbsLB) {μ : ℕ → ℤ} {a L x : ℕ}
    {A : ℕ → ℕ} {ans : ℕ} (hans : ans ≤ L)
    (hmem : ∀ u < L, μ (a + u) = A u) (hsp : a + L ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hAlt : ∀ u < ans, A u < x) (hAge : ∀ u, ans ≤ u → u < L → x ≤ A u)
    (hw : (2 : ℤ) * L + x + 4 ≤ lim.word) :
    Meets lim P p d [0, (a : ℤ), L, x] μ (sr2h2qcfwbsLBT L) fun r μ' => r = (ans : ℤ) ∧ μ' = μ := by
  refine Meets.of_body hp ?_
  unfold sr2h2qcfwbsLB sr2h2qcfwbsLBT
  rw [show frame [0, (a : ℤ), L, x] = frame [0, (a : ℤ), L, x, 0, 0, 0, 0, 0, 0, 0, 0] from
    (frame_append_zeros _ 8).symm]
  have h1 := sr2h2qcfwbsLB_ph1 (P := P) (d := d) (μ := μ) (a := a) (L := L) (x := x) hw
  generalize hS : Nat.size L = S at h1 ⊢
  have hSL : S ≤ L := by
    rw [← hS]; exact Nat.size_le.2 (by simpa using (Nat.lt_two_pow_self (n := L)))
  have hSw : (S : ℤ) + 2 ≤ lim.word := by
    have : (S : ℤ) ≤ L := by exact_mod_cast hSL
    omega
  have hlt : L < 2 ^ S := by rw [← hS]; exact Nat.lt_size_self L
  light_set (1 : ℤ)
  refine Ends.pieceThen (T₁ := S * 30 + 20) h1 ?_ (by simp [Expr.cost]; have := sr2h2qcfwbsLB_tarith S; omega)
  rintro σ rfl
  refine Ends.pieceThen (T₁ := S * (S * 40 + 408) + 6) (R := fun σ => ∃ (pos : ℕ) (st q cd w : ℤ), pos = ans ∧
        σ = ⟨frame [0, (a : ℤ), L, x, pos, ((2 ^ S : ℕ) : ℤ), S, S, st, q, cd, w], μ⟩) ?_ ?_
    (by simp [Expr.cost]; have := sr2h2qcfwbsLB_tarith S; omega)
  · refine Ends.forVar (lim := lim) (P := P) (d := d) (i := 7) (hi := v 6)
      (T := S * (S * 40 + 408) + 6)
      (Q := fun σ => ∃ (pos : ℕ) (st q cd w : ℤ), pos = ans ∧
        σ = ⟨frame [0, (a : ℤ), L, x, pos, ((2 ^ S : ℕ) : ℤ), S, S, st, q, cd, w], μ⟩)
      (fun t σ => ∃ (pos : ℕ) (st q cd w : ℤ), pos ≤ ans ∧ ans < pos + 2 ^ (S - t) ∧
        σ = ⟨frame [0, (a : ℤ), L, x, pos, ((2 ^ S : ℕ) : ℤ), S, t, st, q, cd, w], μ⟩) S
      (fun _ => S * 40 + 400) ?s ?r ?d ?b (by omega) ?t
    case s =>
      refine ⟨0, 0, 0, 0, 0, Nat.zero_le _, by simpa using hlt.trans_le' hans, ?_⟩
      rw [update_frame_setLocal]; simp [setLocal]
    case r =>
      rintro t σ ht hl ⟨pos, st, q, cd, w, hpos, hlt', rfl⟩
      have hl' : (t : ℤ) = t := rfl
      obtain ⟨e, he⟩ : ∃ e, S = t + 1 + e := ⟨S - t - 1, by omega⟩
      have hLe : 2 ^ e ≤ L := Nat.lt_size.1 (by rw [hS]; omega)
      have h2 : 2 ^ (S - t) = 2 * 2 ^ e := by
        rw [show S - t = e + 1 by omega]; ring
      rw [h2] at hlt'
      have hr := sr2h2qcfwbsLB_round (P := P) (d := d) (μ := μ) (a := a) (L := L) (x := x) (pos := pos)
        (s := 2 ^ S) (n := S) (t := t) (e := e) (st := st) (q := q) (cd := cd) (w := w) (A := A)
        (ans := ans) he hLe hpos hans hlt' hmem hsp hsw hAlt hAge hw (by omega)
      refine (hr.mono (by omega) ?_)
      rintro σ' ⟨pos', st', q', cd', w', h1, h2', rfl⟩
      refine ⟨by simp [frame], pos', st', q', cd', w', h1, ?_, ?_⟩
      · rw [show S - (t + 1) = e by omega]; exact h2'
      · rw [update_frame_setLocal]; simp [setLocal]
    case d =>
      rintro σ hσ ⟨pos, st, q, cd, w, hpos, hlt', rfl⟩
      rw [Nat.sub_self, pow_zero] at hlt'
      exact ⟨pos, st, q, cd, w, by omega, rfl⟩
    case b =>
      rintro t σ ht hl ⟨pos, st, q, cd, w, hpos, hlt', rfl⟩
      refine ⟨by light_side, ?_⟩
      simp [Expr.val, frame]
    case t =>
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      have e : (v 6).cost = 1 := rfl
      rw [e]
      nlinarith
  · rintro σ ⟨pos, st, q, cd, w, hp', rfl⟩
    light_set (pos : ℤ)
    exact ⟨by simp [setLocal, frame, hp'], rfl⟩

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# Hub planner core, stage F RAM, part W: one layer (`ModSr2Hub2PlanQCoreFRamWInc`)

Prefix `sr2h2qcfw2`. `sr2h2qcfw2Lay` (args `[_, idx, RD, nSub, PCL, PH, ORIG, MW, CO, CJ, JINV, cnt, TJ, cap]`):
the layer is the row `idx` of `RD` (`(τ, R.1, R.2, D.1, D.2, key)`). With `q = D.1 nSub + D.2`, `sh = (PH[PCL[R]] - PH[PCL[q]]) mod MW`
and `pool = ORIG[R.2]`, every `j` of the cell run `CJ[CO q .. CO (q+1))` with `JINV[j] = j' + 1 > 0` appends the record
`(j', D.1, sh, pool)` to the four temporary arrays `TJ + a cap` (`a = 0..3`), at position `cnt, cnt+1, ...`; returns the new `cnt`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Prologue. Locals `14 D1`, `15 q`, `16 sh`, `17 pool`, `18 lo`, `19 len`, `20` loop, `21` temp. -/
def sr2h2qcfw2LayHead : Stmt :=
  .set 14 (M (v 2 +' k 6 *' v 1 +' k 3)) ;;
  .set 15 (v 14 *' v 3 +' M (v 2 +' k 6 *' v 1 +' k 4)) ;;
  .set 21 (M (v 5 +' M (v 4 +' M (v 2 +' k 6 *' v 1 +' k 1) *' v 3 +' M (v 2 +' k 6 *' v 1 +' k 2)))) ;;
  .set 16 (M (v 5 +' M (v 4 +' v 15))) ;;
  .ite (v 21 <' v 16) (.set 16 (v 21 +' v 7 -' v 16)) (.set 16 (v 21 -' v 16)) ;;
  .set 17 (M (v 6 +' M (v 2 +' k 6 *' v 1 +' k 2))) ;;
  .set 18 (M (v 8 +' v 15)) ;;
  .set 19 (M (v 8 +' v 15 +' k 1) -' v 18)

/-- One cell of the run. -/
def sr2h2qcfw2LayBody : Stmt :=
  .set 21 (M (v 10 +' M (v 9 +' v 18 +' v 20))) ;;
  .ite (k 0 <' v 21)
    (.store (v 12 +' v 11) (v 21 -' k 1) ;;
      .store (v 12 +' v 13 +' v 11) (v 14) ;;
      .store (v 12 +' v 13 *' k 2 +' v 11) (v 16) ;;
      .store (v 12 +' v 13 *' k 3 +' v 11) (v 17) ;;
      .set 11 (v 11 +' k 1))
    .skip



/-- The shift. -/
def sr2h2qcfw2Sh (MW pa pb : ℕ) : ℕ := if pa < pb then pa + MW - pb else pa - pb

/-- The records appended by a run. -/
def sr2h2qcfw2Recs (jinv : ℕ → ℕ) (D1 sh pool : ℕ) (run : List ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  run.filterMap fun j => if 0 < jinv j then some (jinv j - 1, D1, sh, pool) else none

variable {lim : Limits} {P : Program} {d : ℕ}



/-! ### The loop over the run -/

/-- Constants of the layer loop (after the head). -/
structure Sr2h2qcfw2LC where
  idx : ℕ
  RD : ℕ
  nSub : ℕ
  PCL : ℕ
  PH : ℕ
  ORIG : ℕ
  MW : ℕ
  CO : ℕ
  CJ : ℕ
  JINV : ℕ
  TJ : ℕ
  cap : ℕ
  c0 : ℕ
  D1 : ℕ
  q : ℕ
  sh : ℕ
  pool : ℕ
  lo : ℕ
  len : ℕ

namespace Sr2h2qcfw2LC


/-- The written region of the four arrays for `ℓ` records. -/
def Wr (c : Sr2h2qcfw2LC) (ℓ x : ℕ) : Prop :=
  (c.TJ + c.c0 ≤ x ∧ x < c.TJ + c.c0 + ℓ) ∨
  (c.TJ + c.cap + c.c0 ≤ x ∧ x < c.TJ + c.cap + c.c0 + ℓ) ∨
  (c.TJ + 2 * c.cap + c.c0 ≤ x ∧ x < c.TJ + 2 * c.cap + c.c0 + ℓ) ∨
  (c.TJ + 3 * c.cap + c.c0 ≤ x ∧ x < c.TJ + 3 * c.cap + c.c0 + ℓ)

end Sr2h2qcfw2LC






/-- Time of the layer procedure. -/
def sr2h2qcfw2LayT (len : ℕ) : ℕ := len * 810 + 2200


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


/-!
# Hub planner core, stage F RAM, part W: the layer environment (`ModSr2Hub2PlanQCoreFRamWEnv`)

Prefix `sr2h2qcfw2`. `Sr2h2qcfw2Env lim μ` bundles the memory facts the layer procedure reads: `RD` (6-word rows), the class map `PCL`,
phases `PH`, pools `ORIG`, the cell index `CO/CJ` and the inverse column map `JINV`, all disjoint from the temporary region
`W = [TJ, TJ + 5 cap)`. It transfers along writes outside `W` (`Sr2h2qcfw2Env.transfer`).
`sr2h2qcfw2Lay_env` is `sr2h2qcfw2Lay_meets` for a layer `idx < nRD` read off the environment.
-/

namespace APSPResearch.Modular.SharedRows

open Light

structure Sr2h2qcfw2Env (lim : Limits) where
  nRD : ℕ
  n : ℕ
  nSub : ℕ
  nCls : ℕ
  ncj : ℕ
  RD : ℕ
  PCL : ℕ
  PH : ℕ
  ORIG : ℕ
  MW : ℕ
  CO : ℕ
  CJ : ℕ
  JINV : ℕ
  TJ : ℕ
  cap : ℕ
  rd : ℕ → ℕ → ℕ
  pcl : ℕ → ℕ
  ph : ℕ → ℕ
  orig : ℕ → ℕ
  co : ℕ → ℕ
  cj : ℕ → ℕ
  jinv : ℕ → ℕ
  hrdB : ∀ i < nRD, rd i 1 < n ∧ rd i 2 < nSub ∧ rd i 3 < n ∧ rd i 4 < nSub
  hpclB : ∀ w < n * nSub, pcl w < nCls
  hphB : ∀ c < nCls, ph c < MW
  horigB : ∀ a < nSub, orig a ≤ lim.space
  hcoM : ∀ q q', q ≤ q' → q' ≤ n * nSub → co q ≤ co q'
  hcoB : co (n * nSub) ≤ ncj
  hcjB : ∀ p < ncj, cj p < n
  hjinvB : ∀ j < n, jinv j ≤ n
  spRD : RD + 6 * nRD ≤ lim.space
  spPCL : PCL + n * nSub ≤ lim.space
  spPH : PH + nCls ≤ lim.space
  spORIG : ORIG + nSub ≤ lim.space
  spCO : CO + n * nSub + 1 ≤ lim.space
  spCJ : CJ + ncj ≤ lim.space
  spJ : JINV + n ≤ lim.space
  spW : TJ + 5 * cap ≤ lim.space
  dRD : RD + 6 * nRD ≤ TJ ∨ TJ + 5 * cap ≤ RD
  dPCL : PCL + n * nSub ≤ TJ ∨ TJ + 5 * cap ≤ PCL
  dPH : PH + nCls ≤ TJ ∨ TJ + 5 * cap ≤ PH
  dORIG : ORIG + nSub ≤ TJ ∨ TJ + 5 * cap ≤ ORIG
  dCO : CO + n * nSub + 1 ≤ TJ ∨ TJ + 5 * cap ≤ CO
  dCJ : CJ + ncj ≤ TJ ∨ TJ + 5 * cap ≤ CJ
  dJ : JINV + n ≤ TJ ∨ TJ + 5 * cap ≤ JINV
  hsw : (lim.space : ℤ) ≤ lim.word
  hword : 64 * (MW + n * nSub + n + nSub + nCls + ncj + nRD + cap + 1) ≤ lim.word

/-- The memory facts. -/
def Sr2h2qcfw2Env.Mem {lim : Limits} (e : Sr2h2qcfw2Env lim) (μ : ℕ → ℤ) : Prop :=
  (∀ i < e.nRD, ∀ f < 6, μ (e.RD + 6 * i + f) = e.rd i f) ∧
    (∀ w < e.n * e.nSub, μ (e.PCL + w) = e.pcl w) ∧
    (∀ c < e.nCls, μ (e.PH + c) = e.ph c) ∧
    (∀ a < e.nSub, μ (e.ORIG + a) = e.orig a) ∧
    (∀ q ≤ e.n * e.nSub, μ (e.CO + q) = e.co q) ∧
    (∀ p < e.ncj, μ (e.CJ + p) = e.cj p) ∧
    (∀ j < e.n, μ (e.JINV + j) = e.jinv j)

/-- Transfer along a memory change that avoids `W`. -/
theorem Sr2h2qcfw2Env.Mem.transfer {lim : Limits} {e : Sr2h2qcfw2Env lim} {μ μ' : ℕ → ℤ}
    (hm : e.Mem μ) (hag : ∀ x, (x < e.TJ ∨ e.TJ + 5 * e.cap ≤ x) → μ' x = μ x) : e.Mem μ' := by
  obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := hm
  refine ⟨fun i hi f hf => ?_, fun w hw => ?_, fun c hc => ?_, fun a ha => ?_, fun q hq => ?_,
    fun p hp => ?_, fun j hj => ?_⟩
  · have := e.dRD; rw [hag _ (by omega)]; exact m1 i hi f hf
  · have := e.dPCL; rw [hag _ (by omega)]; exact m2 w hw
  · have := e.dPH; rw [hag _ (by omega)]; exact m3 c hc
  · have := e.dORIG; rw [hag _ (by omega)]; exact m4 a ha
  · have := e.dCO; rw [hag _ (by omega)]; exact m5 q hq
  · have := e.dCJ; rw [hag _ (by omega)]; exact m6 p hp
  · have := e.dJ; rw [hag _ (by omega)]; exact m7 j hj

namespace Sr2h2qcfw2Env

variable {lim : Limits} (e : Sr2h2qcfw2Env lim)

/-- The layer `idx`: its key `q = D.1 nSub + D.2`. -/
def key (idx : ℕ) : ℕ := e.rd idx 3 * e.nSub + e.rd idx 4

/-- The cell run of layer `idx`. -/
def run (idx : ℕ) : List ℕ :=
  (List.range (e.co (e.key idx + 1) - e.co (e.key idx))).map fun u => e.cj (e.co (e.key idx) + u)

/-- The shift of layer `idx`. -/
def sh (idx : ℕ) : ℕ :=
  sr2h2qcfw2Sh e.MW (e.ph (e.pcl (e.rd idx 1 * e.nSub + e.rd idx 2)))
    (e.ph (e.pcl (e.key idx)))

/-- The records of layer `idx`. -/
def recs (idx : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  sr2h2qcfw2Recs e.jinv (e.rd idx 3) (e.sh idx) (e.orig (e.rd idx 2)) (e.run idx)

theorem key_lt {idx : ℕ} (hidx : idx < e.nRD) : e.key idx < e.n * e.nSub := by
  obtain ⟨-, -, b3, b4⟩ := e.hrdB idx hidx
  unfold key
  nlinarith

theorem run_length {idx : ℕ} : (e.run idx).length = e.co (e.key idx + 1) - e.co (e.key idx) := by
  simp [run]

/-- The region written by the layers up to count `c0 + ℓ`. -/
def Wr (c0 ℓ x : ℕ) : Prop :=
  (e.TJ + c0 ≤ x ∧ x < e.TJ + c0 + ℓ) ∨
  (e.TJ + e.cap + c0 ≤ x ∧ x < e.TJ + e.cap + c0 + ℓ) ∨
  (e.TJ + 2 * e.cap + c0 ≤ x ∧ x < e.TJ + 2 * e.cap + c0 + ℓ) ∨
  (e.TJ + 3 * e.cap + c0 ≤ x ∧ x < e.TJ + 3 * e.cap + c0 + ℓ)

end Sr2h2qcfw2Env

section LayEnv

variable {lim : Limits} {P : Program} {d : ℕ}


end LayEnv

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


/-!
# Hub planner core, stage F RAM, part W: the inverse column map (`ModSr2Hub2PlanQCoreFRamWJ`)

Prefix `sr2h2qcfw2`. `sr2h2qcfw2JSet` (args `[cnt, SRC, st, JINV, fl]`): for `u < cnt`,
`JINV[SRC[st*u]] := fl * (u + 1)`. With `fl = 1` it installs the inverse column map (`0` = absent), with `fl = 0` it clears it.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Locals `5` counter. -/
def sr2h2qcfw2JSet : Stmt :=
  Stmt.for 5 (v 0) (.store (v 3 +' M (v 1 +' v 2 *' v 5)) (v 4 *' (v 5 +' k 1))) ;; .set 0 (k 0)

def sr2h2qcfw2JSetInv (μ : ℕ → ℤ) (col : ℕ → ℕ) (cnt SRC st JINV fl : ℕ) (j : ℕ) (σ : State) :
    Prop :=
  ∃ (μc : ℕ → ℤ) (t : ℤ), σ = ⟨frame [(cnt : ℤ), SRC, st, JINV, fl, j, t], μc⟩ ∧
    (∀ u < j, μc (JINV + col u) = ((fl * (u + 1) : ℕ) : ℤ)) ∧
    ∀ x, (∀ u < j, x ≠ JINV + col u) → μc x = μ x

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
theorem sr2h2qcfw2JSet_round {μ : ℕ → ℤ} {col : ℕ → ℕ} {cnt SRC st JINV fl j : ℕ} {σ : State}
    (hj : j < cnt) (hcol : ∀ u < cnt, μ (SRC + st * u) = col u)
    (hinj : ∀ u < cnt, ∀ u' < cnt, col u = col u' → u = u')
    (hdis : ∀ u < cnt, ∀ u' < cnt, SRC + st * u' ≠ JINV + col u)
    (hsp : ∀ u < cnt, SRC + st * u < lim.space ∧ JINV + col u < lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hfl : fl ≤ 1) (hcw : cnt + 1 ≤ lim.word)
    (h : sr2h2qcfw2JSetInv μ col cnt SRC st JINV fl j σ) :
    Ends lim P d (.store (v 3 +' M (v 1 +' v 2 *' v 5)) (v 4 *' (v 5 +' k 1))) σ 200 fun σ' =>
      σ'.loc 5 = ↑j ∧ sr2h2qcfw2JSetInv μ col cnt SRC st JINV fl (j + 1)
        { loc := Function.update σ'.loc 5 (↑j + 1), mem := σ'.mem } := by
  obtain ⟨μc, t, rfl, h1, h2⟩ := h
  obtain ⟨hs1, hs2⟩ := hsp j hj
  have hr : μc (SRC + st * j) = col j := by
    rw [h2 _ (fun u hu => hdis u (by omega) j hj)]; exact hcol j hj
  have hq : ((st * j : ℕ) : ℤ) = (st : ℤ) * j := by push_cast; ring
  have hr' : μc (((SRC : ℤ) + st * j).toNat) = col j := by
    have : ((SRC : ℤ) + st * j).toNat = SRC + st * j := by omega
    rw [this]; exact hr
  have hfw : ((fl * (j + 1) : ℕ) : ℤ) ≤ lim.word := by
    have : fl * (j + 1) ≤ cnt := by nlinarith
    have : ((fl * (j + 1) : ℕ) : ℤ) ≤ cnt := by exact_mod_cast this
    omega
  have hfe : (fl : ℤ) * ((j : ℤ) + 1) = ((fl * (j + 1) : ℕ) : ℤ) := by push_cast; ring
  light_store (JINV + col j) ((fl : ℤ) * ((j : ℤ) + 1)) using hr'
  refine ⟨by simp [frame], Function.update μc (JINV + col j) ((fl : ℤ) * ((j : ℤ) + 1)), t, ?_, ?_, ?_⟩
  · rw [update_frame_setLocal]; simp [setLocal]
  · intro u hu
    by_cases e : u = j
    · subst e; rw [Function.update_self]; push_cast; ring
    · rw [Function.update_of_ne]
      · exact h1 u (by omega)
      · intro hc
        exact e (hinj u (by omega) j hj (by omega))
  · intro x hx
    rw [Function.update_of_ne (hx j (by omega))]
    exact h2 x (fun u hu => hx u (by omega))

/-- Time of `sr2h2qcfw2JSet`. -/
def sr2h2qcfw2JSetT (cnt : ℕ) : ℕ := cnt * 212 + 100

set_option maxHeartbeats 8000000 in
/-- **The inverse column map.** -/
theorem sr2h2qcfw2JSet_meets {p : ℕ} (hp : P[p]? = some sr2h2qcfw2JSet)
    {μ : ℕ → ℤ} {col : ℕ → ℕ} {cnt SRC st JINV fl : ℕ}
    (hcol : ∀ u < cnt, μ (SRC + st * u) = col u)
    (hinj : ∀ u < cnt, ∀ u' < cnt, col u = col u' → u = u')
    (hdis : ∀ u < cnt, ∀ u' < cnt, SRC + st * u' ≠ JINV + col u)
    (hsp : ∀ u < cnt, SRC + st * u < lim.space ∧ JINV + col u < lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hfl : fl ≤ 1) (hcw : cnt + 1 ≤ lim.word) :
    Meets lim P p d [(cnt : ℤ), SRC, st, JINV, fl] μ (sr2h2qcfw2JSetT cnt)
      fun r μ' => r = 0 ∧ (∀ u < cnt, μ' (JINV + col u) = ((fl * (u + 1) : ℕ) : ℤ)) ∧
        ∀ x, (∀ u < cnt, x ≠ JINV + col u) → μ' x = μ x := by
  refine Meets.of_body hp ?_
  unfold sr2h2qcfw2JSet sr2h2qcfw2JSetT
  rw [show frame [(cnt : ℤ), SRC, st, JINV, fl] = frame [(cnt : ℤ), SRC, st, JINV, fl, 0, 0]
    from (frame_append_zeros _ 2).symm]
  have hm : (cnt : ℤ) ≤ lim.word := by omega
  refine Ends.pieceThen (Ends.forVar (lim := lim) (P := P) (d := d) (i := 5) (hi := v 0)
    (T := cnt * 212 + 10)
    (Q := fun σ => sr2h2qcfw2JSetInv μ col cnt SRC st JINV fl cnt σ)
    (sr2h2qcfw2JSetInv μ col cnt SRC st JINV fl) cnt (fun _ => 200) ?s ?r ?d ?b hm ?t) ?_ ?_
  case s =>
    refine ⟨μ, 0, ?_, fun u hu => absurd hu (by omega), fun x _ => rfl⟩
    simp [setLocal]
  case r =>
    intro j σ hj hl hI
    exact sr2h2qcfw2JSet_round hj hcol hinj hdis hsp hsw hfl hcw hI
  case d =>
    intro σ hσ hI
    exact hI
  case b =>
    rintro j σ hj hl ⟨μc, t, rfl, -⟩
    exact ⟨trivial, by simp [Expr.val, frame]⟩
  case t =>
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]
    nlinarith
  · rintro σ3 ⟨μc3, t3, rfl, hl3, hfr3⟩
    light_set (0 : ℤ)
    exact ⟨by simp [setLocal], hl3, fun x hx => hfr3 x hx⟩
  · omega

end APSPResearch.Modular.SharedRows

end
end

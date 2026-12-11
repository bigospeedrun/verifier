import Submission.M100
import Submission.M137
import Submission.M4
import Submission.M6
import Submission.M75
import Submission.M76
import Submission.M88
import Submission.M90
import Submission.M92
import Submission.M93
import Submission.M94
import Submission.M99

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `FrontierL2_Build_BKDirCode` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, bank keys, dir: the code

`l2bkDirBody pR` from `[r, e]` (plan record `[fr, tab, nj, lay, B]` at `r`):

* `T = Σ_j #cols_j`; layout `d₁ = e | rk = e+4 | rnk = rk+nj | kt = rnk+T | perm = kt+15T |
  cnt = perm+2T | dk = cnt+nb+1`;
* build: `rk[j] = rnk+S_j`; record `g = S_j+v` at `kt+15g` is `key(j,v) ++ [j, v]`
  (13 key words: 10 group words and the column triple); `max` of the key words;
* `nb = max+1`; the word radix sort (13 counting passes, `l2bkRadixBody`) of the records;
* scan of the sorted list: a record whose key differs from its predecessor is copied to
  `dk+15m` and `m := m+1`; the rank `m-1` goes to `rnk+g`;
* the record `[dk+15m, m, dk, rk]` at `e`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## Code -/

/-- `L19 := src; mem[dst] := L19; L11 := max L11 L19`. -/
def l2bkPut (src dst : Expr) : Stmt :=
  .set 19 src ;; .store dst (v 19) ;; .ite (v 11 <' v 19) (.set 11 (v 19)) .skip

/-- Record `S_j+v` (job `v 6`, column `v 14`, `S_j = v 13`, group `v 16`, columns `v 17`). -/
def l2bkCol : Stmt :=
  .set 18 (v 9 +' k 15 *' (v 13 +' v 14)) ;;
  Stmt.for 12 (k 10) (l2bkPut (M (v 16 +' v 12)) (v 18 +' v 12)) ;;
  Stmt.for 12 (k 3) (l2bkPut (M (v 17 +' k 3 *' v 14 +' v 12)) (v 18 +' k 10 +' v 12)) ;;
  .store (v 18 +' k 13) (v 6) ;;
  .store (v 18 +' k 14) (v 14)

/-- Job `v 6`. -/
def l2bkJob : Stmt :=
  .set 15 (v 3 +' k 8 *' v 6) ;;
  .store (v 1 +' k 4 +' v 6) (v 8 +' v 13) ;;
  .set 16 (M (v 15 +' k 5)) ;;
  .set 17 (M (v 15 +' k 2)) ;;
  Stmt.for 14 (M (v 15 +' k 3)) l2bkCol ;;
  .set 13 (v 13 +' M (v 15 +' k 3))

/-- Compare key word `v 19` of the records at `v 15` and `v 17`. -/
def l2bkCmp : Stmt := .ite (M (v 15 +' v 19) =' M (v 17 +' v 19)) .skip (.set 16 (k 1))

/-- Scan step `v 14` of the sorted list at `v 5`. -/
def l2bkScan : Stmt :=
  .set 15 (v 9 +' k 15 *' M (v 5 +' v 14)) ;;
  .set 16 (k 0) ;;
  .ite (v 14 =' k 0) (.set 16 (k 1))
    (.set 17 (v 9 +' k 15 *' M (v 5 +' (v 14 -' k 1))) ;; Stmt.for 19 (k 13) l2bkCmp) ;;
  .ite (v 16 =' k 1)
    (.set 18 (v 12 +' k 15 *' v 13) ;;
      Stmt.for 19 (k 15) (.store (v 18 +' v 19) (M (v 15 +' v 19))) ;;
      .set 13 (v 13 +' k 1)) .skip ;;
  .store (v 8 +' M (v 5 +' v 14)) (v 13 -' k 1)

/-- The sum loop. -/
def l2bkSum : Stmt := Stmt.for 6 (v 4) (.set 0 (v 0 +' M (v 3 +' k 8 *' v 6 +' k 3)))

/-- The layout. -/
def l2bkLay : Stmt :=
  .set 8 (v 1 +' k 4 +' v 4) ;;
  .set 9 (v 8 +' v 0) ;;
  .set 5 (v 9 +' k 15 *' v 0) ;;
  .set 10 (v 5 +' k 2 *' v 0) ;;
  .set 11 (k 0) ;;
  .set 13 (k 0)

/-- The tail: the radix sort, the scan and the record. -/
def l2bkTail (pR : ℕ) : Stmt :=
  .set 11 (v 11 +' k 1) ;;
  .call pR [v 0, v 9, k 15, v 10, v 11, v 5] 7 ;;
  .set 12 (v 10 +' v 11 +' k 1) ;;
  .set 13 (k 0) ;;
  Stmt.for 14 (v 0) l2bkScan ;;
  .store (v 1) (v 12 +' k 15 *' v 13) ;;
  .store (v 1 +' k 1) (v 13) ;;
  .store (v 1 +' k 2) (v 12) ;;
  .store (v 1 +' k 3) (v 1 +' k 4) ;;
  .set 0 (v 1)

def l2bkDirBody (pR : ℕ) : Stmt :=
  .set 2 (v 0) ;;
  .set 3 (M (v 2 +' k 1)) ;;
  .set 4 (M (v 2 +' k 2)) ;;
  .set 0 (k 0) ;;
  l2bkSum ;;
  l2bkLay ;;
  Stmt.for 6 (v 4) l2bkJob ;;
  l2bkTail pR

def l2bkDirLib (base : ℕ) : Program :=
  [l2bkDirBody (base+1),l2bkRadixBody 13 (base+2) (base+3),countSortBody,copyBody]

theorem l2bkDirLib_get {P : Program} {base : ℕ} (h : Installed P base (l2bkDirLib base)) :
    P[base]? = some (l2bkDirBody (base+1)) ∧ P[base+1]? = some (l2bkRadixBody 13 (base+2) (base+3)) ∧
      P[base+2]? = some countSortBody ∧ P[base+3]? = some copyBody := by
  refine ⟨?_,?_,?_,?_⟩
  · have := h 0 (by simp [l2bkDirLib]); simpa [l2bkDirLib] using this
  · have := h 1 (by simp [l2bkDirLib]); simpa [l2bkDirLib] using this
  · have := h 2 (by simp [l2bkDirLib]); simpa [l2bkDirLib] using this
  · have := h 3 (by simp [l2bkDirLib]); simpa [l2bkDirLib] using this

/-! ## Registers and conditions -/

/-- Fixed registers. -/
def RegsL (l : List (ℕ × ℤ)) (σ : State) : Prop := ∀ p ∈ l, σ.loc p.1 = p.2

theorem RegsL.get {l : List (ℕ × ℤ)} {σ : State} (h : RegsL l σ) {x : ℕ} {z : ℤ} (hp : (x,z) ∈ l) :
    σ.loc x = z := h _ hp

theorem RegsL.of {l : List (ℕ × ℤ)} {σ σ' : State} (h : RegsL l σ)
    (hl : ∀ p ∈ l, σ'.loc p.1 = σ.loc p.1) : RegsL l σ' :=
  fun p hp => (hl p hp).trans (h p hp)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem IEnds.iteLt {σ : State} {r : Set ℤ} {T : ℕ} {a b : Expr} {s₁ s₂ : Stmt}
    {Q : State → Set ℤ → Prop} {za zb : ℤ} (ha : ESR lim σ r a za) (hb : ESR lim σ r b zb)
    (h₁ : za < zb → IEnds lim P d s₁ σ r (T-(a.cost+b.cost+2)) Q)
    (h₂ : ¬ za < zb → IEnds lim P d s₂ σ r (T-(a.cost+b.cost+2)) Q) (hT : a.cost+b.cost+2 ≤ T) :
    IEnds lim P d (.ite (a <' b) s₁ s₂) σ r T Q := by
  refine IEnds.ite ⟨ha.1,hb.1⟩ ⟨ha.2.2,hb.2.2⟩ (fun hc => ?_) (fun hc => ?_) (by simp only [Cond.cost]; omega)
  · have : za < zb := by have := hc; simp only [Cond.Holds] at this; rw [ha.2.1,hb.2.1] at this; exact this
    simpa only [Cond.cost] using h₁ this
  · have : ¬ za < zb := by
      intro h; apply hc; simp only [Cond.Holds]; rw [ha.2.1,hb.2.1]; exact h
    simpa only [Cond.cost] using h₂ this

theorem IEnds.iteEq {σ : State} {r : Set ℤ} {T : ℕ} {a b : Expr} {s₁ s₂ : Stmt}
    {Q : State → Set ℤ → Prop} {za zb : ℤ} (ha : ESR lim σ r a za) (hb : ESR lim σ r b zb)
    (h₁ : za = zb → IEnds lim P d s₁ σ r (T-(a.cost+b.cost+2)) Q)
    (h₂ : ¬ za = zb → IEnds lim P d s₂ σ r (T-(a.cost+b.cost+2)) Q) (hT : a.cost+b.cost+2 ≤ T) :
    IEnds lim P d (.ite (a =' b) s₁ s₂) σ r T Q := by
  refine IEnds.ite ⟨ha.1,hb.1⟩ ⟨ha.2.2,hb.2.2⟩ (fun hc => ?_) (fun hc => ?_) (by simp only [Cond.cost]; omega)
  · have : za = zb := by have := hc; simp only [Cond.Holds] at this; rw [ha.2.1,hb.2.1] at this; exact this
    simpa only [Cond.cost] using h₁ this
  · have : ¬ za = zb := by
      intro h; apply hc; simp only [Cond.Holds]; rw [ha.2.1,hb.2.1]; exact h
    simpa only [Cond.cost] using h₂ this

/-- A last `x := e`. -/
theorem IEnds.setL {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr} {Q : State → Set ℤ → Prop} {z : ℤ}
    (he : ESR lim σ r e z) (hT : e.cost+1 ≤ T)
    (h : ∀ σ' : State, σ'.loc x = z → (∀ y, y ≠ x → σ'.loc y = σ.loc y) → σ'.mem = σ.mem → Q σ' r) :
    IEnds lim P d (.set x e) σ r T Q :=
  IEnds.set he.1 he.2.2 hT (h _ (by simp [he.2.1]) (fun y hy => by simp [Function.update_apply,hy]) rfl)

/-- A last `mem[a] := e`. -/
theorem IEnds.storeL {σ : State} {r : Set ℤ} {T : ℕ} {a e : Expr} {Q : State → Set ℤ → Prop}
    {b : ℕ} {z : ℤ} (ha : ESR lim σ r a (b : ℤ)) (he : ESR lim σ r e z) (hb : b < lim.space)
    (hT : a.cost+e.cost+1 ≤ T)
    (h : ∀ σ' : State, σ'.loc = σ.loc → σ'.mem b = z → (∀ y, y ≠ b → σ'.mem y = σ.mem y) →
      Q σ' (insert (b : ℤ) r)) :
    IEnds lim P d (.store a e) σ r T Q := by
  refine IEnds.store ha.1 he.1 ?_ ha.2.2 he.2.2 hT ?_
  · rw [ha.2.1]; exact ⟨Int.natCast_nonneg b,by exact_mod_cast hb⟩
  · rw [ha.2.1,he.2.1,Int.toNat_natCast]
    exact h _ rfl (by simp) (fun y hy => by simp [Function.update_apply,hy])

/-- `L19 := src; mem[dst] := L19; L11 := max L11 L19`. -/
theorem l2bkPut_iends {σ : State} {r : Set ℤ} {src dst : Expr} {w : ℤ} {b : ℕ}
    (hs : ESR lim σ r src w)
    (hd : ∀ σ' : State, (∀ y, y ≠ 19 → σ'.loc y = σ.loc y) → σ'.mem = σ.mem → ESR lim σ' r dst b)
    (hb : b < lim.space) :
    IEnds lim P d (l2bkPut src dst) σ r (src.cost+dst.cost+10) fun σ' r' =>
      σ'.mem = Function.update σ.mem b w ∧ r' = insert (b : ℤ) r ∧ σ'.loc 11 = max (σ.loc 11) w ∧
        ∀ y, y ≠ 11 → y ≠ 19 → σ'.loc y = σ.loc y := by
  unfold l2bkPut
  refine IEnds.setG hs (by omega) fun σ1 h19 hl1 hm1 => ?_
  have hd1 := hd σ1 hl1 hm1
  refine IEnds.storeG hd1 (ESR.var h19) hb (by simp only [Expr.cost]; omega) fun σ2 hl2 hm2 ho2 => ?_
  have h11 : σ2.loc 11 = σ.loc 11 := by rw [hl2]; exact hl1 11 (by omega)
  have h19' : σ2.loc 19 = w := by rw [hl2]; exact h19
  have hmem : σ2.mem = Function.update σ.mem b w := by
    funext y; by_cases hy : y = b
    · subst hy; simp [hm2]
    · simp [Function.update_apply,hy,ho2 y hy,hm1]
  refine IEnds.iteLt (ESR.var h11) (ESR.var h19') (fun hlt => ?_) (fun hlt => ?_)
    (by simp only [Expr.cost]; omega)
  · refine IEnds.setL (ESR.var h19') (by simp only [Expr.cost]; omega) fun σ3 h3 hl3 hm3 => ?_
    refine ⟨hm3.trans hmem,rfl,?_,fun y hy1 hy2 => ?_⟩
    · rw [h3,max_eq_right hlt.le]
    · rw [hl3 y hy1,hl2]; exact hl1 y hy2
  · refine IEnds.skip ⟨hmem,rfl,?_,fun y hy1 hy2 => ?_⟩
    · rw [h11,max_eq_left (not_lt.mp hlt)]
    · rw [hl2]; exact hl1 y hy2

/-- The put loop `for 12 < n: put src dst`, writing `w t` to `b0+t`. -/
theorem l2bkPuts_iends {σ : State} {r : Set ℤ} {n b0 A : ℕ} {src dst : Expr} (w : ℕ → ℤ)
    (hn : (n : ℤ) ≤ lim.word) (hb : b0+n ≤ lim.space) (hA : A ≤ b0)
    (hs : ∀ (t : ℕ) (σ' : State) (r' : Set ℤ), t < n → σ'.loc 12 = t →
      (∀ y, y ≠ 11 → y ≠ 12 → y ≠ 19 → σ'.loc y = σ.loc y) → (∀ z < A, σ'.mem z = σ.mem z) →
      r ⊆ r' → ESR lim σ' r' src (w t) ∧ ESR lim σ' r' dst ((b0+t : ℕ) : ℤ))
    (hsc : src.cost ≤ 8) (hdc : dst.cost ≤ 8) :
    IEnds lim P d (Stmt.for 12 (k n) (l2bkPut src dst)) σ r (34*n+6) fun σ' r' =>
      (∀ y, y ≠ 11 → y ≠ 12 → y ≠ 19 → σ'.loc y = σ.loc y) ∧
      (∀ t < n, σ'.mem (b0+t) = w t) ∧ (∀ z, (z < b0 ∨ b0+n ≤ z) → σ'.mem z = σ.mem z) ∧
      r ⊆ r' ∧ (∀ t < n, ((b0+t : ℕ) : ℤ) ∈ r') ∧ σ.loc 11 ≤ σ'.loc 11 ∧
      (∀ t < n, w t ≤ σ'.loc 11) ∧ (∀ K : ℤ, σ.loc 11 ≤ K → (∀ t < n, w t ≤ K) → σ'.loc 11 ≤ K) := by
  refine IEnds.for (fun t σ' r' =>
      (∀ y, y ≠ 11 → y ≠ 12 → y ≠ 19 → σ'.loc y = σ.loc y) ∧
      (∀ t' < t, σ'.mem (b0+t') = w t') ∧ (∀ z, (z < b0 ∨ b0+t ≤ z) → σ'.mem z = σ.mem z) ∧
      r ⊆ r' ∧ (∀ t' < t, ((b0+t' : ℕ) : ℤ) ∈ r') ∧ σ.loc 11 ≤ σ'.loc 11 ∧
      (∀ t' < t, w t' ≤ σ'.loc 11) ∧ (∀ K : ℤ, σ.loc 11 ≤ K → (∀ t' < t, w t' ≤ K) → σ'.loc 11 ≤ K))
    n (src.cost+dst.cost+10) ?_ ?_ ?_ ?_ hn ?_
  · refine ⟨fun y h1 h2 h3 => by simp [Function.update_apply,h2],fun t ht => absurd ht (by omega),
      fun z _ => rfl,subset_rfl,fun t ht => absurd ht (by omega),by simp [Function.update_apply],
      fun t ht => absurd ht (by omega),fun K hK _ => by simpa [Function.update_apply] using hK⟩
  · rintro t σ1 r1 ht h12 ⟨i1,i2,i3,i4,i5,i6,i7,i8⟩
    have hmA : ∀ z < A, σ1.mem z = σ.mem z := fun z hz => i3 z (Or.inl (by omega))
    obtain ⟨hS,-⟩ := hs t σ1 r1 ht h12 i1 hmA i4
    refine (l2bkPut_iends (b := b0+t) hS (fun σ' hl hm => (hs t σ' r1 ht (by rw [hl 12 (by omega)]; exact h12)
      (fun y a1 a2 a3 => by rw [hl y a3]; exact i1 y a1 a2 a3) (fun z hz => by rw [hm]; exact hmA z hz) i4).2)
      (by omega)).mono le_rfl ?_
    rintro σ2 r2 ⟨m2,rfl,l11,lo⟩
    have h12' : σ2.loc 12 = t := by rw [lo 12 (by omega) (by omega)]; exact h12
    refine ⟨h12',fun y a1 a2 a3 => ?_,fun t' ht' => ?_,fun z hz => ?_,?_,fun t' ht' => ?_,?_,fun t' ht' => ?_,
      fun K hK hw => ?_⟩
    · simp only [Function.update_apply,if_neg a2]; rw [lo y a1 a3]; exact i1 y a1 a2 a3
    · simp only; rw [m2]
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with h|rfl
      · rw [Function.update_of_ne (by omega)]; exact i2 t' h
      · simp
    · simp only; rw [m2,Function.update_of_ne (by omega)]; exact i3 z (by omega)
    · exact i4.trans (Set.subset_insert _ _)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with h|rfl
      · exact Set.mem_insert_of_mem _ (i5 t' h)
      · exact Set.mem_insert _ _
    · simp only [Function.update_apply,if_neg (show (11 : ℕ) ≠ 12 by omega)]; rw [l11]
      exact i6.trans (le_max_left _ _)
    · simp only [Function.update_apply,if_neg (show (11 : ℕ) ≠ 12 by omega)]; rw [l11]
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with h|rfl
      · exact (i7 t' h).trans (le_max_left _ _)
      · exact le_max_right _ _
    · simp only [Function.update_apply,if_neg (show (11 : ℕ) ≠ 12 by omega)]; rw [l11]
      exact max_le (i8 K hK fun t' h => hw t' (by omega)) (hw t (by omega))
  · rintro σ' r' - ⟨i1,i2,i3,i4,i5,i6,i7,i8⟩
    exact ⟨i1,i2,i3,i4,i5,i6,i7,i8⟩
  · intro t σ' r' _ _ _
    exact ⟨hn,rfl,trivial⟩
  · simp only [Expr.cost]; nlinarith

/-! ## The configuration of a run -/

/-- The scalars of a run: plan record `r`, scratch `e`, table `tab`, `nj` jobs with `cols j`
columns at `cp j` and group words at `gp j`, key words `≤ K`. -/
structure L2bkCfg where
  r : ℕ
  e : ℕ
  tab : ℕ
  nj : ℕ
  cols : ℕ → ℕ
  cp : ℕ → ℕ
  gp : ℕ → ℕ
  K : ℕ

namespace L2bkCfg

variable (c : L2bkCfg)

def S (j : ℕ) : ℕ := ∑ i ∈ Finset.range j, c.cols i
def T : ℕ := c.S c.nj
def rnk : ℕ := c.e+4+c.nj
def kt : ℕ := c.rnk+c.T
def perm : ℕ := c.kt+15*c.T
def cnt : ℕ := c.perm+2*c.T
def top : ℕ := c.cnt+c.K+2+15*c.T

/-- Key word `t < 13` of column `v` of job `j`. -/
def kw (μ : ℕ → ℤ) (j v t : ℕ) : ℤ := if t < 10 then μ (c.gp j+t) else μ (c.cp j+3*v+(t-10))

/-- Record word `t < 15`. -/
def rw (μ : ℕ → ℤ) (j v t : ℕ) : ℤ := if t < 13 then c.kw μ j v t else if t = 13 then (j : ℤ) else (v : ℤ)

theorem S_succ (j : ℕ) : c.S (j+1) = c.S j+c.cols j := Finset.sum_range_succ _ _

theorem S_mono {i j : ℕ} (h : i ≤ j) : c.S i ≤ c.S j :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr h)

theorem S_col_lt {j v : ℕ} (hj : j < c.nj) (hv : v < c.cols j) : c.S j+v < c.T := by
  have := c.S_mono (show j+1 ≤ c.nj by omega)
  rw [S_succ] at this; unfold T; omega

/-- Every record index is `S j + v`. -/
theorem S_dec' {g : ℕ} : ∀ n, g < c.S n → ∃ j < n, ∃ v < c.cols j, g = c.S j+v := by
  intro n hg
  induction n with
  | zero => simp [S] at hg
  | succ n ih =>
    by_cases h : g < c.S n
    · obtain ⟨j,hj,v,hv,e⟩ := ih h
      exact ⟨j,by omega,v,hv,e⟩
    · rw [S_succ] at hg
      exact ⟨n,by omega,g-c.S n,by omega,by omega⟩

theorem S_dec {g : ℕ} (hg : g < c.T) : ∃ j < c.nj, ∃ v < c.cols j, g = c.S j+v := c.S_dec' c.nj hg

theorem S_inj {j v j' v' : ℕ} (hj : j < c.nj) (hv : v < c.cols j) (hj' : j' < c.nj)
    (hv' : v' < c.cols j') (h : c.S j+v = c.S j'+v') : j = j' ∧ v = v' := by
  rcases lt_trichotomy j j' with hl|rfl|hl
  · have := c.S_mono (show j+1 ≤ j' by omega); rw [S_succ] at this; omega
  · omega
  · have := c.S_mono (show j'+1 ≤ j by omega); rw [S_succ] at this; omega

/-- Size facts and the plan table in memory. -/
structure Ok (lim : Limits) (μ : ℕ → ℤ) (live : Set ℤ) : Prop where
  space : (lim.space : ℤ) ≤ lim.word
  room : c.top ≤ lim.space
  big : (100 : ℤ) ≤ lim.word
  r1 : μ (c.r+1) = c.tab
  r2 : μ (c.r+2) = c.nj
  rl1 : ((c.r+1 : ℕ) : ℤ) ∈ live
  rl2 : ((c.r+2 : ℕ) : ℤ) ∈ live
  re : c.r+3 ≤ c.e
  tab : ∀ j < c.nj, μ (c.tab+8*j+2) = c.cp j ∧ μ (c.tab+8*j+3) = c.cols j ∧
    μ (c.tab+8*j+5) = c.gp j ∧ ((c.tab+8*j+2 : ℕ) : ℤ) ∈ live ∧ ((c.tab+8*j+3 : ℕ) : ℤ) ∈ live ∧
    ((c.tab+8*j+5 : ℕ) : ℤ) ∈ live ∧ c.tab+8*j+8 ≤ c.e
  grp : ∀ j < c.nj, ∀ t < 10, ((c.gp j+t : ℕ) : ℤ) ∈ live ∧ c.gp j+t < c.e
  col : ∀ j < c.nj, ∀ v < c.cols j, ∀ u < 3, ((c.cp j+3*v+u : ℕ) : ℤ) ∈ live ∧ c.cp j+3*v+u < c.e
  word : ∀ j < c.nj, ∀ v < c.cols j, ∀ t < 13, 0 ≤ c.kw μ j v t ∧ c.kw μ j v t ≤ c.K

theorem kw_congr {μ μ' : ℕ → ℤ} (h : ∀ z < c.e, μ' z = μ z) {j v t : ℕ} (hj : j < c.nj)
    (hv : v < c.cols j) (ht : t < 13) (ok : ∀ j < c.nj, ∀ t < 10, c.gp j+t < c.e)
    (ok' : ∀ j < c.nj, ∀ v < c.cols j, ∀ u < 3, c.cp j+3*v+u < c.e) : c.kw μ' j v t = c.kw μ j v t := by
  unfold kw
  split_ifs with h10
  · exact h _ (ok j hj t h10)
  · exact h _ (ok' j hj v hv (t-10) (by omega))

/-- The record of column `v` of job `j`. -/
def recA (j v : ℕ) : ℕ := c.kt+15*(c.S j+v)

theorem recA_le {j v : ℕ} (hj : j < c.nj) (hv : v < c.cols j) : c.recA j v+15 ≤ c.perm := by
  have := c.S_col_lt hj hv
  unfold recA perm; omega

theorem perm_le_top : c.perm+2*c.T+c.K+2 ≤ c.top := by unfold top cnt; omega

theorem lay_le : c.rnk+c.T ≤ c.kt ∧ c.kt+15*c.T ≤ c.perm ∧ c.perm+2*c.T ≤ c.cnt ∧
    c.e+4+c.nj = c.rnk := by
  unfold kt perm cnt; exact ⟨le_rfl,le_rfl,le_rfl,rfl⟩

end L2bkCfg

/-! ## One column -/

theorem l2bkCol_iends (c : L2bkCfg) {μ0 : ℕ → ℤ} {r0 : Set ℤ} (ok : c.Ok lim μ0 r0) {σ : State}
    {r : Set ℤ} {j v : ℕ} (hj : j < c.nj) (hv : v < c.cols j)
    (h6 : σ.loc 6 = j) (h9 : σ.loc 9 = c.kt) (h13 : σ.loc 13 = c.S j) (h14 : σ.loc 14 = v)
    (h16 : σ.loc 16 = c.gp j) (h17 : σ.loc 17 = c.cp j)
    (hm : ∀ z < c.e, σ.mem z = μ0 z) (hr : r0 ⊆ r) :
    IEnds lim P d l2bkCol σ r 500 fun σ' r' =>
      (∀ y, y ≠ 11 → y ≠ 12 → y ≠ 18 → y ≠ 19 → σ'.loc y = σ.loc y) ∧
      (∀ t < 15, σ'.mem (c.recA j v+t) = c.rw μ0 j v t) ∧
      (∀ z, (z < c.recA j v ∨ c.recA j v+15 ≤ z) → σ'.mem z = σ.mem z) ∧
      r ⊆ r' ∧ (∀ t < 15, ((c.recA j v+t : ℕ) : ℤ) ∈ r') ∧
      σ.loc 11 ≤ σ'.loc 11 ∧ (∀ t < 13, c.kw μ0 j v t ≤ σ'.loc 11) ∧
      (σ.loc 11 ≤ c.K → σ'.loc 11 ≤ c.K) := by
  have hrec := c.recA_le hj hv
  have hsp : c.perm ≤ lim.space := le_trans (by have := c.perm_le_top; omega) ok.room
  have hW := ok.space
  have hbig := ok.big
  have hcol := c.S_col_lt hj hv
  have hTp : c.T ≤ c.perm := by unfold L2bkCfg.perm L2bkCfg.kt; omega
  have hek : c.e+4 ≤ c.recA j v := by unfold L2bkCfg.recA L2bkCfg.kt L2bkCfg.rnk; omega
  have hrec' : c.kt+15*(c.S j+v)+15 ≤ c.perm := hrec
  unfold l2bkCol
  have e18 : ESR lim σ r (Expr.var 9 +' k 15 *' (Expr.var 13 +' Expr.var 14)) ((c.recA j v : ℕ) : ℤ) := by
    unfold L2bkCfg.recA
    refine ESR.addN (ESR.var h9) (ESR.mulN (ESR.const (by omega)) (ESR.addN (ESR.var h13) (ESR.var h14) ?_) ?_) ?_
      <;> (push_cast; omega)
  refine IEnds.setG e18 (by simp only [Expr.cost]; omega) fun σ1 h18 hl1 hm1 => ?_
  have ok_grp := ok.grp j hj
  have ok_col := ok.col j hj v hv
  have hw := ok.word j hj v hv
  refine IEnds.seq (34*10+6) (l2bkPuts_iends (n := 10) (b0 := c.recA j v) (A := c.e)
    (fun t => c.kw μ0 j v t) (by omega) (by omega) (by omega) ?_
    (by simp [Expr.cost]) (by simp [Expr.cost])) ?_ (by simp only [Expr.cost]; omega)
  · intro t σ' r' ht h12 hl hm' hr'
    have h16' : σ'.loc 16 = c.gp j := by rw [hl 16 (by omega) (by omega) (by omega),hl1 16 (by omega)]; exact h16
    have h18' : σ'.loc 18 = c.recA j v := by rw [hl 18 (by omega) (by omega) (by omega)]; exact h18
    obtain ⟨hgl,hge⟩ := ok_grp t ht
    refine ⟨ESR.load (ESR.addN (ESR.var h16') (ESR.var h12) (by push_cast; omega)) (by omega) ?_
      (hr' (hr hgl)),
      ESR.addN (ESR.var h18') (ESR.var h12) (by push_cast; omega)⟩
    rw [hm' _ hge,hm1,hm _ hge]; unfold L2bkCfg.kw; rw [if_pos ht]
  rintro σ2 r2 ⟨p1,p2,p3,p4,p5,p6,p7,p8⟩
  refine IEnds.seq (34*3+6) (l2bkPuts_iends (n := 3) (b0 := c.recA j v+10) (A := c.e)
    (fun u => c.kw μ0 j v (u+10)) (by omega) (by omega) (by omega) ?_
    (by simp [Expr.cost]) (by simp [Expr.cost])) ?_ (by simp only [Expr.cost]; omega)
  · intro u σ' r' hu h12 hl hm' hr'
    have h17' : σ'.loc 17 = c.cp j := by
      rw [hl 17 (by omega) (by omega) (by omega),p1 17 (by omega) (by omega) (by omega),hl1 17 (by omega)]
      exact h17
    have h14' : σ'.loc 14 = v := by
      rw [hl 14 (by omega) (by omega) (by omega),p1 14 (by omega) (by omega) (by omega),hl1 14 (by omega)]
      exact h14
    have h18' : σ'.loc 18 = c.recA j v := by
      rw [hl 18 (by omega) (by omega) (by omega),p1 18 (by omega) (by omega) (by omega)]; exact h18
    obtain ⟨hcl,hce⟩ := ok_col u hu
    refine ⟨ESR.load (ESR.addN (ESR.addN (ESR.var h17') (ESR.mulN (ESR.const (by omega)) (ESR.var h14')
      (by push_cast; omega)) (by push_cast; omega)) (ESR.var h12) (by push_cast; omega)) (by omega) ?_
      (hr' (p4 (hr hcl))),
      ESR.addN (ESR.addN (ESR.var h18') (ESR.const (by omega)) (by push_cast; omega)) (ESR.var h12)
        (by push_cast; omega)⟩
    rw [hm' _ hce,p3 _ (Or.inl (by omega)),hm1,hm _ hce]
    unfold L2bkCfg.kw; rw [if_neg (by omega),show u+10-10 = u by omega]
  rintro σ3 r3 ⟨q1,q2,q3,q4,q5,q6,q7,q8⟩
  have g18 : σ3.loc 18 = c.recA j v := by
    rw [q1 18 (by omega) (by omega) (by omega),p1 18 (by omega) (by omega) (by omega)]; exact h18
  have g6 : σ3.loc 6 = j := by
    rw [q1 6 (by omega) (by omega) (by omega),p1 6 (by omega) (by omega) (by omega),hl1 6 (by omega)]; exact h6
  have g14 : σ3.loc 14 = v := by
    rw [q1 14 (by omega) (by omega) (by omega),p1 14 (by omega) (by omega) (by omega),hl1 14 (by omega)]
    exact h14
  refine IEnds.storeG (b := c.recA j v+13) (ESR.addN (ESR.var g18) (ESR.const (by omega)) (by push_cast; omega))
    (ESR.var g6) (by omega) (by simp only [Expr.cost]; omega) fun σ4 hl4 hm4 ho4 => ?_
  have f18 : σ4.loc 18 = c.recA j v := by rw [hl4]; exact g18
  have f14 : σ4.loc 14 = v := by rw [hl4]; exact g14
  refine IEnds.storeL (b := c.recA j v+14) (ESR.addN (ESR.var f18) (ESR.const (by omega)) (by push_cast; omega))
    (ESR.var f14) (by omega) (by simp only [Expr.cost]; omega) fun σ5 hl5 hm5 ho5 => ?_
  have hloc : ∀ y, y ≠ 11 → y ≠ 12 → y ≠ 18 → y ≠ 19 → σ5.loc y = σ.loc y := by
    intro y a1 a2 a3 a4
    rw [hl5,hl4,q1 y a1 a2 a4,p1 y a1 a2 a4,hl1 y a3]
  have h11 : σ5.loc 11 = σ3.loc 11 := by rw [hl5,hl4]
  have h11' : σ1.loc 11 = σ.loc 11 := hl1 11 (by omega)
  refine ⟨hloc,fun t ht => ?_,fun z hz => ?_,?_,fun t ht => ?_,?_,fun t ht => ?_,fun hK => ?_⟩
  · unfold L2bkCfg.rw
    rcases (show t < 10 ∨ (10 ≤ t ∧ t < 13) ∨ t = 13 ∨ t = 14 by omega) with h|h|rfl|rfl
    · rw [if_pos (by omega),ho5 _ (by omega),ho4 _ (by omega),q3 _ (Or.inl (by omega))]
      exact p2 t h
    · rw [if_pos (by omega),ho5 _ (by omega),ho4 _ (by omega)]
      have := q2 (t-10) (by omega)
      rw [show c.recA j v+10+(t-10) = c.recA j v+t by omega,show t-10+10 = t by omega] at this
      exact this
    · rw [if_neg (by omega),if_pos rfl,ho5 _ (by omega)]; exact hm4
    · rw [if_neg (by omega),if_neg (by omega)]; exact hm5
  · rw [ho5 _ (by omega),ho4 _ (by omega),q3 _ (by omega),p3 _ (by omega),hm1]
  · exact fun x hx => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (q4 (p4 hx)))
  · rcases (show t < 10 ∨ (10 ≤ t ∧ t < 13) ∨ t = 13 ∨ t = 14 by omega) with h|h|rfl|rfl
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (q4 (p5 t h)))
    · have := q5 (t-10) (by omega)
      rw [show c.recA j v+10+(t-10) = c.recA j v+t by omega] at this
      exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ this)
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · exact Set.mem_insert _ _
  · rw [h11,← h11']; exact p6.trans q6
  · rw [h11]
    rcases (show t < 10 ∨ 10 ≤ t by omega) with h|h
    · exact (p7 t h).trans q6
    · have := q7 (t-10) (by omega); rw [show t-10+10 = t by omega] at this; exact this
  · rw [h11]
    exact q8 c.K (p8 c.K (by rw [h11']; exact hK) fun t ht => (hw t (by omega)).2)
      fun u hu => (hw (u+10) (by omega)).2

/-! ## One job -/

/-- The column loop of job `j` after `v` columns. -/
abbrev L2bkColInv (c : L2bkCfg) (μ0 : ℕ → ℤ) (σs : State) (rs : Set ℤ) (j v : ℕ) (σ' : State) (r' : Set ℤ) :
    Prop :=
      (∀ y, y ≠ 11 → y ≠ 12 → y ≠ 14 → y ≠ 18 → y ≠ 19 → σ'.loc y = σs.loc y) ∧
      (∀ v' < v, ∀ t < 15, σ'.mem (c.recA j v'+t) = c.rw μ0 j v' t) ∧
      (∀ z, (z < c.recA j 0 ∨ c.recA j v ≤ z) → σ'.mem z = σs.mem z) ∧
      rs ⊆ r' ∧ (∀ v' < v, ∀ t < 15, ((c.recA j v'+t : ℕ) : ℤ) ∈ r') ∧
      σs.loc 11 ≤ σ'.loc 11 ∧ (∀ v' < v, ∀ t < 13, c.kw μ0 j v' t ≤ σ'.loc 11) ∧
      (σs.loc 11 ≤ c.K → σ'.loc 11 ≤ c.K)

theorem L2bkCfg.recA_succ (c : L2bkCfg) (j v : ℕ) : c.recA j v+15 = c.recA j (v+1) := by
  unfold L2bkCfg.recA; ring

theorem L2bkCfg.recA_end (c : L2bkCfg) (j : ℕ) : c.recA j (c.cols j) = c.kt+15*c.S (j+1) := by
  unfold L2bkCfg.recA; rw [L2bkCfg.S_succ]

theorem L2bkCfg.S_succ_le (c : L2bkCfg) {j : ℕ} (hj : j < c.nj) : c.S (j+1) ≤ c.T := c.S_mono hj

theorem l2bkJob_iends (c : L2bkCfg) {μ0 : ℕ → ℤ} {r0 : Set ℤ} (ok : c.Ok lim μ0 r0) {σ : State}
    {r : Set ℤ} {j : ℕ} (hj : j < c.nj)
    (h1 : σ.loc 1 = c.e) (h3 : σ.loc 3 = c.tab) (h6 : σ.loc 6 = j) (h8 : σ.loc 8 = c.rnk)
    (h9 : σ.loc 9 = c.kt) (h13 : σ.loc 13 = c.S j)
    (hm : ∀ z < c.e, σ.mem z = μ0 z) (hr : r0 ⊆ r) :
    IEnds lim P d l2bkJob σ r (520*c.cols j+50) fun σ' r' =>
      (∀ y, y ≠ 11 → y ≠ 12 → y ≠ 13 → y ≠ 14 → y ≠ 15 → y ≠ 16 → y ≠ 17 → y ≠ 18 → y ≠ 19 →
        σ'.loc y = σ.loc y) ∧ σ'.loc 13 = c.S (j+1) ∧
      σ'.mem (c.e+4+j) = ((c.rnk+c.S j : ℕ) : ℤ) ∧
      (∀ v < c.cols j, ∀ t < 15, σ'.mem (c.recA j v+t) = c.rw μ0 j v t) ∧
      (∀ z, z ≠ c.e+4+j → (z < c.recA j 0 ∨ c.recA j (c.cols j) ≤ z) → σ'.mem z = σ.mem z) ∧
      r ⊆ r' ∧ ((c.e+4+j : ℕ) : ℤ) ∈ r' ∧ (∀ v < c.cols j, ∀ t < 15, ((c.recA j v+t : ℕ) : ℤ) ∈ r') ∧
      σ.loc 11 ≤ σ'.loc 11 ∧ (∀ v < c.cols j, ∀ t < 13, c.kw μ0 j v t ≤ σ'.loc 11) ∧
      (σ.loc 11 ≤ c.K → σ'.loc 11 ≤ c.K) := by
  have hsp : c.perm ≤ lim.space := le_trans (by have := c.perm_le_top; omega) ok.room
  have hW := ok.space
  have hbig := ok.big
  obtain ⟨t2,t3,t5,l2,l3,l5,t8⟩ := ok.tab j hj
  have hSj := c.S_succ_le hj
  have hSj' := c.S_succ j
  have hend := c.recA_end j
  have hT : c.T ≤ c.perm := by unfold L2bkCfg.perm L2bkCfg.kt; omega
  have hek : c.e+4+c.nj ≤ c.kt := by unfold L2bkCfg.kt L2bkCfg.rnk; omega
  have hrec0 : c.recA j 0 = c.kt+15*c.S j := by unfold L2bkCfg.recA; rfl
  have hktp : c.kt+15*c.T ≤ c.perm := (c.lay_le).2.1
  have hrnk : c.rnk = c.e+4+c.nj := rfl
  unfold l2bkJob
  refine IEnds.setG (z := ((c.tab+8*j : ℕ) : ℤ)) (ESR.addN (ESR.var h3) (ESR.mulN (ESR.const (by omega))
    (ESR.var h6) (by push_cast; omega)) (by push_cast; omega)) (by simp only [Expr.cost]; omega)
    fun σ1 h15 hl1 hm1 => ?_
  have g1 : σ1.loc 1 = c.e := by rw [hl1 1 (by omega)]; exact h1
  have g6 : σ1.loc 6 = j := by rw [hl1 6 (by omega)]; exact h6
  have g8 : σ1.loc 8 = c.rnk := by rw [hl1 8 (by omega)]; exact h8
  have g13 : σ1.loc 13 = c.S j := by rw [hl1 13 (by omega)]; exact h13
  refine IEnds.storeG (b := c.e+4+j) (z := ((c.rnk+c.S j : ℕ) : ℤ))
    (ESR.addN (ESR.addN (ESR.var g1) (ESR.const (by omega)) (by push_cast; omega)) (ESR.var g6)
      (by push_cast; omega))
    (ESR.addN (ESR.var g8) (ESR.var g13) (by push_cast; omega)) (by omega)
    (by simp only [Expr.cost]; omega) fun σ2 hl2 hm2 ho2 => ?_
  have hm2' : ∀ z < c.e, σ2.mem z = μ0 z := fun z hz => by
    rw [ho2 z (by omega),hm1]; exact hm z hz
  have g15 : σ2.loc 15 = ((c.tab+8*j : ℕ) : ℤ) := by rw [hl2]; exact h15
  have ld : ∀ (σ' : State) (r' : Set ℤ) (u : ℕ) (w : ℤ), σ'.loc 15 = ((c.tab+8*j : ℕ) : ℤ) →
      (∀ z < c.e, σ'.mem z = μ0 z) → r0 ⊆ r' → c.tab+8*j+u < c.e → μ0 (c.tab+8*j+u) = w →
      ((c.tab+8*j+u : ℕ) : ℤ) ∈ r0 → ESR lim σ' r' (M (v 15 +' k u)) w := by
    intro σ' r' u w a15 am ar au aw al
    have hu : (u : ℤ) ≤ lim.word := by omega
    exact ESR.load (ESR.addN (ESR.var a15) (ESR.const hu) (by push_cast; omega)) (by omega)
      (by rw [am _ au]; exact aw) (ar al)
  refine IEnds.setG (ld σ2 _ 5 _ g15 hm2' (hr.trans (Set.subset_insert _ _)) (by omega) t5 l5)
    (by simp only [Expr.cost]; omega) fun σ3 h16 hl3 hm3 => ?_
  have g15' : σ3.loc 15 = ((c.tab+8*j : ℕ) : ℤ) := by rw [hl3 15 (by omega)]; exact g15
  have hm3' : ∀ z < c.e, σ3.mem z = μ0 z := fun z hz => by rw [hm3]; exact hm2' z hz
  refine IEnds.setG (ld σ3 _ 2 _ g15' hm3' (hr.trans (Set.subset_insert _ _)) (by omega) t2 l2)
    (by simp only [Expr.cost]; omega) fun σs h17 hls hms => ?_
  have s15 : σs.loc 15 = ((c.tab+8*j : ℕ) : ℤ) := by rw [hls 15 (by omega)]; exact g15'
  have s16 : σs.loc 16 = c.gp j := by rw [hls 16 (by omega)]; exact h16
  have hms' : ∀ z < c.e, σs.mem z = μ0 z := fun z hz => by rw [hms]; exact hm3' z hz
  have sloc : ∀ y, y ≠ 15 → y ≠ 16 → y ≠ 17 → σs.loc y = σ.loc y := fun y a b c' => by
    rw [hls y c',hl3 y b,hl2,hl1 y a]
  have hrs : r0 ⊆ insert ((c.e+4+j : ℕ) : ℤ) r := hr.trans (Set.subset_insert _ _)
  -- the column loop
  refine IEnds.seq ((c.cols j)*(4+500+7)+4+5) (Q₁ := fun σ' r' => σ'.loc 14 = (c.cols j : ℤ) ∧
      L2bkColInv c μ0 σs (insert ((c.e+4+j : ℕ) : ℤ) r) j (c.cols j) σ' r')
    (IEnds.for (i := 14) (L2bkColInv c μ0 σs (insert ((c.e+4+j : ℕ) : ℤ) r) j)
    (c.cols j) 500 ?_ ?_ ?_ ?_ (by omega) le_rfl) ?_
    (by simp only [Expr.cost]; omega)
  · refine ⟨fun y a1 a2 a3 a4 a5 => by simp [Function.update_apply,a3],fun v hv => absurd hv (by omega),
      fun z _ => rfl,subset_rfl,fun v hv => absurd hv (by omega),le_rfl,fun v hv => absurd hv (by omega),
      id⟩
  · rintro v σ' r' hv h14 ⟨i1,i2,i3,i4,i5,i6,i7,i8⟩
    have hrv := c.recA_le hj hv
    have hrv' := c.recA_succ j v
    have lo : ∀ y, y ≠ 11 → y ≠ 12 → y ≠ 14 → y ≠ 18 → y ≠ 19 → y ≠ 15 → y ≠ 16 → y ≠ 17 →
        σ'.loc y = σ.loc y := fun y a1 a2 a3 a4 a5 a6 a7 a8 => by rw [i1 y a1 a2 a3 a4 a5,sloc y a6 a7 a8]
    refine (l2bkCol_iends (P := P) (d := d) c ok hj hv
      (by rw [lo 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h6)
      (by rw [lo 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h9)
      (by rw [lo 13 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h13)
      h14 (by rw [i1 16 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact s16)
      (by rw [i1 17 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h17)
      (fun z hz => by rw [i3 z (Or.inl (by omega))]; exact hms' z hz) (hrs.trans i4)).mono le_rfl ?_
    rintro σ'' r'' ⟨c1,c2,c3,c4,c5,c6,c7,c8⟩
    refine ⟨by rw [c1 14 (by omega) (by omega) (by omega) (by omega)]; exact h14,fun y a1 a2 a3 a4 a5 => ?_,
      fun v' hv' t ht => ?_,fun z hz => ?_,i4.trans c4,fun v' hv' t ht => ?_,?_,fun v' hv' t ht => ?_,
      fun hK => ?_⟩
    · simp only [Function.update_apply,if_neg a3]; rw [c1 y a1 a2 a4 a5]; exact i1 y a1 a2 a3 a4 a5
    · simp only
      rcases Nat.lt_succ_iff_lt_or_eq.mp hv' with h|rfl
      · have := c.recA_le hj (show v' < c.cols j by omega)
        have hle : c.recA j v'+15 ≤ c.recA j v := by
          unfold L2bkCfg.recA; omega
        rw [c3 _ (Or.inl (by omega))]; exact i2 v' h t ht
      · exact c2 t ht
    · simp only
      have h0v : c.recA j 0 ≤ c.recA j v := by unfold L2bkCfg.recA; omega
      rw [c3 z (by omega)]; exact i3 z (by omega)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hv' with h|rfl
      · exact c4 (i5 v' h t ht)
      · exact c5 t ht
    · simp only [Function.update_apply,if_neg (show (11 : ℕ) ≠ 14 by omega)]; exact i6.trans c6
    · simp only [Function.update_apply,if_neg (show (11 : ℕ) ≠ 14 by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hv' with h|rfl
      · exact (i7 v' h t ht).trans c6
      · exact c7 t ht
    · simp only [Function.update_apply,if_neg (show (11 : ℕ) ≠ 14 by omega)]; exact c8 (i8 hK)
  · intro σ' r' h14 h; exact ⟨h14,h⟩
  · rintro v σ' r' hv h14 ⟨i1,i2,i3,i4,i5,i6,i7,i8⟩
    have := ld σ' r' 3 _ (by rw [i1 15 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact s15)
      (fun z hz => by rw [i3 z (Or.inl (by unfold L2bkCfg.recA L2bkCfg.kt L2bkCfg.rnk at *; omega))]; exact hms' z hz)
      (hrs.trans i4) (by omega) t3 l3
    exact ⟨this.1,this.2.1,this.2.2⟩
  · rintro σ' r' ⟨hc14,i1,i2,i3,i4,i5,i6,i7,i8⟩
    have f15 : σ'.loc 15 = ((c.tab+8*j : ℕ) : ℤ) := by
      rw [i1 15 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact s15
    have f13 : σ'.loc 13 = c.S j := by
      rw [i1 13 (by omega) (by omega) (by omega) (by omega) (by omega),sloc 13 (by omega) (by omega) (by omega)]
      exact h13
    have fm : ∀ z < c.e, σ'.mem z = μ0 z := fun z hz => by
      rw [i3 z (Or.inl (by unfold L2bkCfg.recA L2bkCfg.kt L2bkCfg.rnk at *; omega))]; exact hms' z hz
    refine IEnds.setL (z := ((c.S j+c.cols j : ℕ) : ℤ)) (ESR.addN (ESR.var f13)
      (ld σ' r' 3 _ f15 fm (hrs.trans i4) (by omega) t3 l3) (by push_cast; omega))
      (by simp only [Expr.cost]; omega) fun σf hf13 hlf hmf => ?_
    refine ⟨fun y a1 a2 a3 a4 a5 a6 a7 a8 a9 => ?_,by rw [hf13,hSj'],?_,fun v hv t ht => ?_,fun z hz1 hz2 => ?_,
      (Set.subset_insert _ _).trans i4,i4 (Set.mem_insert _ _),fun v hv t ht => i5 v hv t ht,?_,
      fun v hv t ht => ?_,fun hK => ?_⟩
    · rw [hlf y a3,i1 y a1 a2 a4 a8 a9,sloc y a5 a6 a7]
    · rw [hmf,i3 _ (Or.inl (by unfold L2bkCfg.recA L2bkCfg.kt L2bkCfg.rnk at *; omega)),hms,hm3,hm2]
    · rw [hmf]; exact i2 v hv t ht
    · rw [hmf,i3 z (by omega),hms,hm3,ho2 z hz1,hm1]
    · rw [hlf 11 (by omega)]
      have : σs.loc 11 = σ.loc 11 := sloc 11 (by omega) (by omega) (by omega)
      rw [← this]; exact i6
    · rw [hlf 11 (by omega)]; exact i7 v hv t ht
    · rw [hlf 11 (by omega)]
      have : σs.loc 11 = σ.loc 11 := sloc 11 (by omega) (by omega) (by omega)
      exact i8 (by rw [this]; exact hK)

/-! ## The build loop -/

theorem L2bkCfg.S_zero (c : L2bkCfg) : c.S 0 = 0 := by simp [L2bkCfg.S]

theorem L2bkCfg.recA_lt_of (c : L2bkCfg) {j' j v : ℕ} (hj : j' < j) (hv : v < c.cols j') :
    c.recA j' v+15 ≤ c.recA j 0 := by
  have h1 := c.S_mono (show j'+1 ≤ j by omega)
  rw [L2bkCfg.S_succ] at h1
  unfold L2bkCfg.recA; omega

theorem l2bk_sum_time (c : L2bkCfg) :
    ∑ j ∈ Finset.range c.nj, (1+(520*c.cols j+50)+7) = 520*c.T+58*c.nj := by
  have e : ∀ j, 1+(520*c.cols j+50)+7 = 520*c.cols j+58 := fun j => by ring
  simp only [e,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_range,smul_eq_mul]
  unfold L2bkCfg.T L2bkCfg.S; ring

theorem l2bkBuild_iends (c : L2bkCfg) {μ0 : ℕ → ℤ} {r0 : Set ℤ} (ok : c.Ok lim μ0 r0) {σ : State}
    {r : Set ℤ} (h1 : σ.loc 1 = c.e) (h3 : σ.loc 3 = c.tab) (h4 : σ.loc 4 = c.nj)
    (h8 : σ.loc 8 = c.rnk) (h9 : σ.loc 9 = c.kt) (h11 : σ.loc 11 = 0) (h13 : σ.loc 13 = 0)
    (hm : ∀ z < c.e, σ.mem z = μ0 z) (hr : r0 ⊆ r) :
    IEnds lim P d (Stmt.for 6 (v 4) l2bkJob) σ r (520*c.T+60*c.nj+10) fun σ' r' =>
      (∀ y, y ≠ 6 → y ≠ 11 → y ≠ 12 → y ≠ 13 → y ≠ 14 → y ≠ 15 → y ≠ 16 → y ≠ 17 → y ≠ 18 → y ≠ 19 →
        σ'.loc y = σ.loc y) ∧
      (∀ j < c.nj, σ'.mem (c.e+4+j) = ((c.rnk+c.S j : ℕ) : ℤ)) ∧
      (∀ j < c.nj, ∀ v < c.cols j, ∀ t < 15, σ'.mem (c.recA j v+t) = c.rw μ0 j v t) ∧
      (∀ z, (z < c.e+4 ∨ (c.rnk ≤ z ∧ z < c.kt) ∨ c.kt+15*c.T ≤ z) → σ'.mem z = σ.mem z) ∧
      r ⊆ r' ∧ (∀ j < c.nj, ((c.e+4+j : ℕ) : ℤ) ∈ r') ∧
      (∀ j < c.nj, ∀ v < c.cols j, ∀ t < 15, ((c.recA j v+t : ℕ) : ℤ) ∈ r') ∧
      0 ≤ σ'.loc 11 ∧ σ'.loc 11 ≤ c.K ∧
      (∀ j < c.nj, ∀ v < c.cols j, ∀ t < 13, c.kw μ0 j v t ≤ σ'.loc 11) := by
  have hsp : c.perm ≤ lim.space := le_trans (by have := c.perm_le_top; omega) ok.room
  have hW := ok.space
  have hT : c.T ≤ c.perm := by unfold L2bkCfg.perm L2bkCfg.kt; omega
  have hek : c.e+4+c.nj ≤ c.kt := by unfold L2bkCfg.kt L2bkCfg.rnk; omega
  have hrnk : c.rnk = c.e+4+c.nj := rfl
  have hrec0 : ∀ j, c.recA j 0 = c.kt+15*c.S j := fun j => rfl
  have lk2 := c.lay_le.2.1
  refine IEnds.forVar (fun j σ' r' =>
      (∀ y, y ≠ 6 → y ≠ 11 → y ≠ 12 → y ≠ 13 → y ≠ 14 → y ≠ 15 → y ≠ 16 → y ≠ 17 → y ≠ 18 → y ≠ 19 →
        σ'.loc y = σ.loc y) ∧ σ'.loc 13 = c.S j ∧
      (∀ j' < j, σ'.mem (c.e+4+j') = ((c.rnk+c.S j' : ℕ) : ℤ)) ∧
      (∀ j' < j, ∀ v < c.cols j', ∀ t < 15, σ'.mem (c.recA j' v+t) = c.rw μ0 j' v t) ∧
      (∀ z, (z < c.e+4 ∨ (c.e+4+j ≤ z ∧ z < c.kt) ∨ c.kt+15*c.S j ≤ z) → σ'.mem z = σ.mem z) ∧
      r ⊆ r' ∧ (∀ j' < j, ((c.e+4+j' : ℕ) : ℤ) ∈ r') ∧
      (∀ j' < j, ∀ v < c.cols j', ∀ t < 15, ((c.recA j' v+t : ℕ) : ℤ) ∈ r') ∧
      0 ≤ σ'.loc 11 ∧ σ'.loc 11 ≤ c.K ∧
      (∀ j' < j, ∀ v < c.cols j', ∀ t < 13, c.kw μ0 j' v t ≤ σ'.loc 11))
    c.nj (fun j => 520*c.cols j+50) ?_ ?_ ?_ ?_ (by omega) ?_
  · refine ⟨fun y a1 _ _ _ _ _ _ _ _ _ => by simp [Function.update_apply,a1],?_,
      fun j h => absurd h (by omega),fun j h => absurd h (by omega),fun z _ => rfl,subset_rfl,
      fun j h => absurd h (by omega),fun j h => absurd h (by omega),?_,?_,fun j h => absurd h (by omega)⟩
    · simp [Function.update_apply,h13,c.S_zero]
    · simp [Function.update_apply,h11]
    · simp [Function.update_apply,h11]
  · rintro j σ' r' hj h6 ⟨i1,i2,i3,i4,i5,i6,i7,i8,i9,i10,i11⟩
    have lo : ∀ y, y ≠ 6 → y ≠ 11 → y ≠ 12 → y ≠ 13 → y ≠ 14 → y ≠ 15 → y ≠ 16 → y ≠ 17 → y ≠ 18 →
      y ≠ 19 → σ'.loc y = σ.loc y := i1
    refine (l2bkJob_iends (P := P) (d := d) c ok hj
      (by rw [lo 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h1)
      (by rw [lo 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h3)
      h6
      (by rw [lo 8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h8)
      (by rw [lo 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h9)
      i2 (fun z hz => by rw [i5 z (Or.inl (by omega))]; exact hm z hz) (hr.trans i6)).mono le_rfl ?_
    rintro σ'' r'' ⟨c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11⟩
    have hSj := c.S_succ_le hj
    have hend := c.recA_end j
    have hSmono := c.S_mono (show j ≤ j+1 by omega)
    refine ⟨by rw [c1 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h6,
      fun y a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 => ?_,?_,fun j' hj' => ?_,fun j' hj' v hv t ht => ?_,
      fun z hz => ?_,i6.trans c6,fun j' hj' => ?_,fun j' hj' v hv t ht => ?_,?_,?_,fun j' hj' v hv t ht => ?_⟩
    · simp only [Function.update_apply,if_neg a1]; rw [c1 y a2 a3 a4 a5 a6 a7 a8 a9 a10]; exact i1 y a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    · simp only [Function.update_apply,if_neg (show (13 : ℕ) ≠ 6 by omega)]; exact c2
    · simp only
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with h|rfl
      · rw [c5 _ (by omega) (Or.inl (by rw [hrec0]; omega))]; exact i3 j' h
      · exact c3
    · simp only
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with h|rfl
      · have := c.recA_lt_of h hv
        rw [c5 _ (by unfold L2bkCfg.recA at *; omega) (Or.inl (by omega))]; exact i4 j' h v hv t ht
      · exact c4 v hv t ht
    · simp only
      rw [c5 z (by omega) (by rw [hrec0,hend]; omega)]
      exact i5 z (by omega)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with h|rfl
      · exact c6 (i7 j' h)
      · exact c7
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with h|rfl
      · exact c6 (i8 j' h v hv t ht)
      · exact c8 v hv t ht
    · simp only [Function.update_apply,if_neg (show (11 : ℕ) ≠ 6 by omega)]; exact i9.trans c9
    · simp only [Function.update_apply,if_neg (show (11 : ℕ) ≠ 6 by omega)]; exact c11 i10
    · simp only [Function.update_apply,if_neg (show (11 : ℕ) ≠ 6 by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with h|rfl
      · exact (i11 j' h v hv t ht).trans c9
      · exact c10 v hv t ht
  · rintro σ' r' h6 ⟨i1,i2,i3,i4,i5,i6,i7,i8,i9,i10,i11⟩
    refine ⟨i1,i3,i4,fun z hz => i5 z ?_,i6,i7,i8,i9,i10,i11⟩
    unfold L2bkCfg.T at hz; omega
  · rintro j σ' r' hj h6 ⟨i1,-⟩
    refine ⟨trivial,?_,trivial⟩
    rw [Expr.val,i1 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),h4]
  · simp only [Expr.cost]; rw [l2bk_sum_time]; omega

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1bTail` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1b `dict`, top: the copy tail
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option maxHeartbeats 1600000

noncomputable section

/-- The tail of the top body: read `S`, `count`, then copy the last arena layer to `dst`. -/
def h2q3k1blTail : Stmt :=
  .set 5 (M (v 0 +' k 1)) ;; .set 5 (M (v 5 +' k 2)) ;; .set 5 (M (v 5 +' k 0)) ;;
  .set 6 (M (v 0 +' k 6)) ;;
  .set 7 ((v 4 +' (k 16 *' ((v 5 +' k 8) *' (v 5 +' k 8)))) +' (v 6 *' v 5)) ;;
  .for 8 (v 6) (.store (v 3 +' v 8) (M (v 7 +' v 8))) ;;
  .set 0 (k 0)

theorem h2q3k1bBody_eq (p q : ℕ) :
    h2q3k1bBody p q = (.call p [v 0, v 1, v 2, v 4] 5 ;; .call q [v 0, v 2, v 4] 5 ;;
      h2q3k1blTail) := rfl

/-- The copy tail. -/
theorem h2q3k1bl_tail {lim : Limits} {P : Program} {d : ℕ} {σ : State} {r : Set ℤ}
    {r0 rw dsc S cnt dst w : ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw100 : (100 : ℤ) ≤ lim.word)
    (l0 : σ.loc 0 = r0) (l3 : σ.loc 3 = dst) (l4 : σ.loc 4 = w)
    (m1 : σ.mem (r0+1) = rw) (m2 : σ.mem (rw+2) = dsc) (m3 : σ.mem dsc = S)
    (m6 : σ.mem (r0+6) = cnt)
    (a1 : ((r0+1 : ℕ) : ℤ) ∈ r) (a2 : ((rw+2 : ℕ) : ℤ) ∈ r) (a3 : ((dsc : ℕ) : ℤ) ∈ r)
    (a4 : ((r0+6 : ℕ) : ℤ) ∈ r)
    (lt1 : r0+1 < lim.space) (lt2 : rw+2 < lim.space) (lt3 : dsc < lim.space)
    (lt4 : r0+6 < lim.space)
    (hcs : w+16*((S+8)*(S+8))+cnt*S+cnt ≤ lim.space) (hdst : dst+cnt ≤ w)
    (hsrc : ∀ j < cnt, ((w+16*((S+8)*(S+8))+cnt*S+j : ℕ) : ℤ) ∈ r) :
    IEnds lim P d h2q3k1blTail σ r (100+40*cnt) fun σ' r' =>
      (∀ y, (y < dst ∨ dst+cnt ≤ y) → σ'.mem y = σ.mem y) ∧
      (∀ j < cnt, σ'.mem (dst+j) = σ.mem (w+16*((S+8)*(S+8))+cnt*S+j)) ∧ r ⊆ r' ∧
      ∀ j < cnt, ((dst+j : ℕ) : ℤ) ∈ r' := by
  unfold h2q3k1blTail
  have hS1 : (lim.space : ℤ) ≤ lim.word := hsw
  refine IEnds.loadAddK (r0+1) (by rw [l0]; push_cast; ring) lt1 hsw a1 (by omega) (by omega) ?_
  rw [m1]
  refine IEnds.loadAddK (rw+2) (by simp) lt2 hsw a2 (by omega) (by omega) ?_
  simp only [Function.update_self, m2]
  refine IEnds.loadAddK dsc (by simp) lt3 hsw a3 (by omega) (by omega) ?_
  simp only [Function.update_self, m3]
  refine IEnds.loadAddK (r0+6) (by simp [l0]) lt4 hsw a4 (by omega) (by omega) ?_
  simp only [Function.update_self, m6]
  have hWd : ∀ n : ℕ, n ≤ lim.space → (n : ℤ) ≤ lim.word := fun n h =>
    (by exact_mod_cast h : (n : ℤ) ≤ lim.space).trans hsw
  set σ4 : State := ⟨Function.update (Function.update (Function.update (Function.update σ.loc 5 ↑rw)
    5 ↑dsc) 5 ↑S) 6 ↑cnt, σ.mem⟩ with hσ4
  have k0 : σ4.loc 0 = r0 := by simp [hσ4, l0]
  have k3 : σ4.loc 3 = dst := by simp [hσ4, l3]
  have k4 : σ4.loc 4 = w := by simp [hσ4, l4]
  have k5 : σ4.loc 5 = S := by simp [hσ4]
  have k6 : σ4.loc 6 = cnt := by simp [hσ4]
  set src : ℕ := w+16*((S+8)*(S+8))+cnt*S with hsrcdef
  have e1 : ESR lim σ4 r (v 4) ((w : ℕ) : ℤ) := ESR.var k4
  have e2 : ESR lim σ4 r (v 5) ((S : ℕ) : ℤ) := ESR.var k5
  have e3 : ESR lim σ4 r (v 6) ((cnt : ℕ) : ℤ) := ESR.var k6
  have e8 : ESR lim σ4 r (v 5 +' k 8) ((S+8 : ℕ) : ℤ) :=
    ESR.addN e2 (ESR.const (by omega)) (hWd _ (by nlinarith))
  have e9 : ESR lim σ4 r ((v 5 +' k 8) *' (v 5 +' k 8)) (((S+8)*(S+8) : ℕ) : ℤ) :=
    ESR.mulN e8 e8 (hWd _ (by nlinarith))
  have e10 : ESR lim σ4 r (k 16 *' ((v 5 +' k 8) *' (v 5 +' k 8))) ((16*((S+8)*(S+8)) : ℕ) : ℤ) :=
    ESR.mulN (ESR.const (by omega)) e9 (hWd _ (by nlinarith))
  have e11 : ESR lim σ4 r (v 4 +' (k 16 *' ((v 5 +' k 8) *' (v 5 +' k 8))))
      ((w+16*((S+8)*(S+8)) : ℕ) : ℤ) := ESR.addN e1 e10 (hWd _ (by nlinarith))
  have e12 : ESR lim σ4 r (v 6 *' v 5) ((cnt*S : ℕ) : ℤ) := ESR.mulN e3 e2 (hWd _ (by nlinarith))
  have e13 : ESR lim σ4 r ((v 4 +' (k 16 *' ((v 5 +' k 8) *' (v 5 +' k 8)))) +' (v 6 *' v 5))
      ((src : ℕ) : ℤ) := ESR.addN e11 e12 (hWd _ (by nlinarith))
  refine IEnds.setAtThen' (src : ℤ) e13.1 e13.2.1 e13.2.2 (by simp [Expr.cost]; omega) ?_
  set σ5 : State := ⟨Function.update σ4.loc 7 (src : ℤ), σ4.mem⟩ with hσ5
  have hsrcw : w ≤ src := by omega
  have hsrcsp : src+cnt ≤ lim.space := by omega
  have hsrc' : ∀ j < cnt, ((src+j : ℕ) : ℤ) ∈ r := hsrc
  let I : ℕ → State → Set ℤ → Prop := fun j τ r' =>
    τ.loc 3 = dst ∧ τ.loc 7 = src ∧ τ.loc 6 = cnt ∧
    (∀ y, (y < dst ∨ dst+j ≤ y) → τ.mem y = σ.mem y) ∧
    (∀ i < j, τ.mem (dst+i) = σ.mem (src+i)) ∧ r ⊆ r' ∧ (∀ i < j, ((dst+i : ℕ) : ℤ) ∈ r')
  refine IEnds.seq (28*cnt+6) (Q₁ := fun τ r' => I cnt τ r') (IEnds.for (i := 8) (hi := v 6)
    (body := .store (v 3 +' v 8) (M (v 7 +' v 8))) (I := I) cnt 20 ?_ ?_ ?_ ?_ (hWd _ (by omega))
    (by simp [Expr.cost]; omega)) ?_ (by simp [Expr.cost]; omega)
  · refine ⟨by simp [hσ5, hσ4, l3], by simp [hσ5], by simp [hσ5, hσ4], fun y _ => rfl,
      fun i hi => absurd hi (Nat.not_lt_zero _), Set.Subset.refl _, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  · rintro j τ r' hj hl8 ⟨i3, i7, i6, fr, cp, hr, lv⟩
    have a3 : ESR lim τ r' (v 3 +' v 8) ((dst+j : ℕ) : ℤ) :=
      ESR.addN (ESR.var i3) (ESR.var hl8) (hWd _ (by omega))
    have a7 : ESR lim τ r' (v 7 +' v 8) ((src+j : ℕ) : ℤ) :=
      ESR.addN (ESR.var i7) (ESR.var hl8) (hWd _ (by omega))
    have hmj : τ.mem (src+j) = σ.mem (src+j) := fr _ (Or.inr (by omega))
    have ev : ESR lim τ r' (M (v 7 +' v 8)) (σ.mem (src+j)) :=
      ESR.load a7 (by omega) hmj (hr (hsrc' j hj))
    refine IEnds.storeL a3 ev (by omega) (by simp [Expr.cost]) ?_
    intro τ' hloc hm hfr
    refine ⟨by rw [hloc]; exact hl8, ?_⟩
    have l3' : τ'.loc 3 = dst := by rw [hloc]; exact i3
    have l7' : τ'.loc 7 = src := by rw [hloc]; exact i7
    have l6' : τ'.loc 6 = cnt := by rw [hloc]; exact i6
    refine ⟨by simpa [Function.update_apply] using l3', by simpa [Function.update_apply] using l7',
      by simpa [Function.update_apply] using l6', ?_, ?_, ?_, ?_⟩
    · intro y hy
      show τ'.mem y = σ.mem y
      rw [hfr y (by omega)]
      exact fr y (by omega)
    · intro i hi
      show τ'.mem (dst+i) = σ.mem (src+i)
      by_cases hij : i = j
      · subst hij; rw [hm]
      · rw [hfr _ (by omega)]
        exact cp i (by omega)
    · exact hr.trans (Set.subset_insert _ _)
    · intro i hi
      by_cases hij : i = j
      · subst hij; exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (lv i (by omega))
  · rintro τ r' hl8 hI
    exact hI
  · rintro j τ r' hj hl8 ⟨i3, i7, i6, fr, cp, hr, lv⟩
    exact ⟨trivial, by simpa using i6, trivial⟩
  · rintro τ r' ⟨i3, i7, i6, fr, cp, hr, lv⟩
    refine IEnds.setL (ESR.const (by omega)) (by simp [Expr.cost]; omega) ?_
    intro τ' _ hl hm
    exact ⟨fun y hy => by rw [hm]; exact fr y (by omega), fun j hj => by rw [hm]; exact cp j hj,
      hr, fun j hj => lv j hj⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKDirScan` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, bank keys, dir: the dedup scan

The sorted records are scanned once: a record whose 13 key words differ from its predecessor's
starts a new distinct key (copied to `dk+15m`, `m := m+1`); every record gets the rank `m-1`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {lim : Limits} {P : Program} {d : ℕ}

/-! ## The scan: comparison and copy loops -/

theorem l2bkCmps_iends {σ : State} {r : Set ℤ} {a b : ℕ} (h15 : σ.loc 15 = a) (h17 : σ.loc 17 = b)
    (h16 : σ.loc 16 = 0) (hla : ∀ t < 13, ((a+t : ℕ) : ℤ) ∈ r ∧ a+t < lim.space)
    (hlb : ∀ t < 13, ((b+t : ℕ) : ℤ) ∈ r ∧ b+t < lim.space) (hW : (lim.space : ℤ) ≤ lim.word)
    (hbig : (100 : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 19 (k 13) l2bkCmp) σ r 300 fun σ' r' =>
      r' = r ∧ σ'.mem = σ.mem ∧ (∀ y, y ≠ 16 → y ≠ 19 → σ'.loc y = σ.loc y) ∧
      (σ'.loc 16 = 0 ∨ σ'.loc 16 = 1) ∧ (σ'.loc 16 = 1 ↔ ∃ t < 13, σ.mem (a+t) ≠ σ.mem (b+t)) := by
  refine IEnds.for (fun t σ' r' => r' = r ∧ σ'.mem = σ.mem ∧ (∀ y, y ≠ 16 → y ≠ 19 → σ'.loc y = σ.loc y) ∧
      (σ'.loc 16 = 0 ∨ σ'.loc 16 = 1) ∧ (σ'.loc 16 = 1 ↔ ∃ t' < t, σ.mem (a+t') ≠ σ.mem (b+t')))
    13 12 ?_ ?_ ?_ ?_ (by omega) (by simp only [Expr.cost]; omega)
  · refine ⟨rfl,rfl,fun y _ hy => by simp [Function.update_apply,hy],by simp [Function.update_apply,h16],?_⟩
    simp [Function.update_apply,h16]
  · rintro t σ' r' ht h19 ⟨rfl,hm,hl,h01,hiff⟩
    have a15 : σ'.loc 15 = a := by rw [hl 15 (by omega) (by omega)]; exact h15
    have a17 : σ'.loc 17 = b := by rw [hl 17 (by omega) (by omega)]; exact h17
    obtain ⟨la,sa⟩ := hla t ht
    obtain ⟨lb,sb⟩ := hlb t ht
    have ea := ESR.load (lim := lim) (r := r') (w := σ.mem (a+t))
      (ESR.addN (ESR.var a15) (ESR.var h19) (by push_cast; omega)) sa (by rw [hm]) la
    have eb := ESR.load (lim := lim) (r := r') (w := σ.mem (b+t))
      (ESR.addN (ESR.var a17) (ESR.var h19) (by push_cast; omega)) sb (by rw [hm]) lb
    refine IEnds.iteEq ea eb (fun heq => IEnds.skip ⟨h19,rfl,by simpa using hm,fun y a1 a2 => ?_,?_,?_⟩)
      (fun hne => IEnds.setL (ESR.const (by omega)) (by simp only [Expr.cost]; omega)
        fun σ2 h16' hl2 hm2 => ⟨by rw [hl2 19 (by omega)]; exact h19,rfl,by simpa [hm2] using hm,
          fun y a1 a2 => ?_,?_,?_⟩) (by simp only [Expr.cost]; omega)
    · simp only [Function.update_apply,if_neg a2]; exact hl y a1 a2
    · simp only [Function.update_apply,if_neg (show (16 : ℕ) ≠ 19 by omega)]; exact h01
    · simp only [Function.update_apply,if_neg (show (16 : ℕ) ≠ 19 by omega)]
      rw [hiff]
      constructor
      · rintro ⟨t',h1,h2⟩; exact ⟨t',by omega,h2⟩
      · rintro ⟨t',h1,h2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h|rfl
        · exact ⟨t',h,h2⟩
        · exact absurd heq h2
    · simp only [Function.update_apply,if_neg a2]; rw [hl2 y a1]; exact hl y a1 a2
    · simp only [Function.update_apply,if_neg (show (16 : ℕ) ≠ 19 by omega)]; right; rw [h16']; rfl
    · simp only [Function.update_apply,if_neg (show (16 : ℕ) ≠ 19 by omega)]
      rw [h16']
      exact ⟨fun _ => ⟨t,by omega,hne⟩,fun _ => rfl⟩
  · rintro σ' r' _ h; exact h
  · intro t σ' r' _ _ _; exact ⟨(by omega : ((13 : ℕ) : ℤ) ≤ lim.word),rfl,trivial⟩

theorem l2bkCopy_iends {σ : State} {r : Set ℤ} {a b : ℕ} (h15 : σ.loc 15 = a) (h18 : σ.loc 18 = b)
    (hla : ∀ t < 15, ((a+t : ℕ) : ℤ) ∈ r ∧ a+t < lim.space) (hb : b+15 ≤ lim.space)
    (hdisj : a+15 ≤ b ∨ b+15 ≤ a) (hW : (lim.space : ℤ) ≤ lim.word) (hbig : (100 : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 19 (k 15) (.store (v 18 +' v 19) (M (v 15 +' v 19)))) σ r 300 fun σ' r' =>
      (∀ y, y ≠ 19 → σ'.loc y = σ.loc y) ∧ (∀ t < 15, σ'.mem (b+t) = σ.mem (a+t)) ∧
      (∀ z, (z < b ∨ b+15 ≤ z) → σ'.mem z = σ.mem z) ∧ r ⊆ r' ∧ ∀ t < 15, ((b+t : ℕ) : ℤ) ∈ r' := by
  refine IEnds.for (fun t σ' r' => (∀ y, y ≠ 19 → σ'.loc y = σ.loc y) ∧
      (∀ t' < t, σ'.mem (b+t') = σ.mem (a+t')) ∧ (∀ z, (z < b ∨ b+t ≤ z) → σ'.mem z = σ.mem z) ∧
      r ⊆ r' ∧ ∀ t' < t, ((b+t' : ℕ) : ℤ) ∈ r')
    15 9 ?_ ?_ ?_ ?_ (by omega) (by simp only [Expr.cost]; omega)
  · exact ⟨fun y hy => by simp [Function.update_apply,hy],fun t h => absurd h (by omega),fun z _ => rfl,
      subset_rfl,fun t h => absurd h (by omega)⟩
  · rintro t σ' r' ht h19 ⟨i1,i2,i3,i4,i5⟩
    have a15 : σ'.loc 15 = a := by rw [i1 15 (by omega)]; exact h15
    have a18 : σ'.loc 18 = b := by rw [i1 18 (by omega)]; exact h18
    obtain ⟨la,sa⟩ := hla t ht
    have ea := ESR.load (lim := lim) (r := r') (w := σ.mem (a+t))
      (ESR.addN (ESR.var a15) (ESR.var h19) (by push_cast; omega)) sa
      (by rw [i3 _ (by omega)]) (i4 la)
    refine IEnds.storeL (b := b+t) (ESR.addN (ESR.var a18) (ESR.var h19) (by push_cast; omega)) ea (by omega)
      (by simp only [Expr.cost]; omega) fun σ2 hl2 hm2 ho2 => ?_
    refine ⟨by rw [hl2]; exact h19,fun y hy => ?_,fun t' ht' => ?_,fun z hz => ?_,
      i4.trans (Set.subset_insert _ _),fun t' ht' => ?_⟩
    · simp only [Function.update_apply,if_neg hy]; rw [hl2]; exact i1 y hy
    · simp only
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with h|rfl
      · rw [ho2 _ (by omega)]; exact i2 t' h
      · exact hm2
    · simp only; rw [ho2 _ (by omega)]; exact i3 z (by omega)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with h|rfl
      · exact Set.mem_insert_of_mem _ (i5 t' h)
      · exact Set.mem_insert _ _
  · rintro σ' r' _ h; exact h
  · intro t σ' r' _ _ _; exact ⟨(by omega : ((15 : ℕ) : ℤ) ≤ lim.word),rfl,trivial⟩

/-! ## The scan configuration -/

/-- The scan: `T` sorted records at `kt` (15 words), the sorted list `π` at `perm`, ranks to
`rnk`, distinct keys to `dk`, and `f i` the code of `π i`. -/
structure L2bkScan where
  T : ℕ
  rnk : ℕ
  kt : ℕ
  perm : ℕ
  dk : ℕ
  π : List ℕ
  f : ℕ → ℕ

namespace L2bkScan

variable (s : L2bkScan)

def New (i : ℕ) : ℕ := l2bkNew s.f i
def pi (i : ℕ) : ℕ := s.π.getD i 0

structure Ok (lim : Limits) (μ : ℕ → ℤ) (live : Set ℤ) : Prop where
  space : (lim.space : ℤ) ≤ lim.word
  big : (100 : ℤ) ≤ lim.word
  perm' : s.π.Perm (List.range s.T)
  seg : ∀ i < s.T, μ (s.perm+i) = (s.pi i : ℤ)
  l1 : s.rnk+s.T ≤ s.kt
  l2 : s.kt+15*s.T ≤ s.perm
  l3 : s.perm+s.T ≤ s.dk
  l4 : s.dk+15*s.T ≤ lim.space
  lp : ∀ i < s.T, ((s.perm+i : ℕ) : ℤ) ∈ live
  lk : ∀ g < s.T, ∀ t < 15, ((s.kt+15*g+t : ℕ) : ℤ) ∈ live
  keq : ∀ i < s.T, ∀ i' < s.T,
    (∀ t < 13, μ (s.kt+15*s.pi i+t) = μ (s.kt+15*s.pi i'+t)) ↔ s.f i = s.f i'

variable {s}

theorem Ok.len {lim : Limits} {μ : ℕ → ℤ} {live : Set ℤ} (ok : s.Ok lim μ live) : s.π.length = s.T := by
  simpa using ok.perm'.length_eq

theorem Ok.pi_lt {lim : Limits} {μ : ℕ → ℤ} {live : Set ℤ} (ok : s.Ok lim μ live) {i : ℕ}
    (hi : i < s.T) : s.pi i < s.T := by
  have hl := ok.len
  have : s.π[i]'(by omega) ∈ s.π := List.getElem_mem _
  rw [ok.perm'.mem_iff,List.mem_range] at this
  unfold pi; rw [List.getD_eq_getElem _ _ (by omega)]; exact this

theorem Ok.pi_inj {lim : Limits} {μ : ℕ → ℤ} {live : Set ℤ} (ok : s.Ok lim μ live) {i i' : ℕ}
    (hi : i < s.T) (hi' : i' < s.T) (h : s.pi i = s.pi i') : i = i' := by
  have hl := ok.len
  have hnd : s.π.Nodup := ok.perm'.nodup_iff.mpr (List.nodup_range)
  unfold pi at h
  rw [List.getD_eq_getElem _ _ (by omega),List.getD_eq_getElem _ _ (by omega)] at h
  exact (hnd.getElem_inj_iff).mp h

theorem Ok.pi_surj {lim : Limits} {μ : ℕ → ℤ} {live : Set ℤ} (ok : s.Ok lim μ live) {g : ℕ}
    (hg : g < s.T) : ∃ i < s.T, s.pi i = g := by
  have hl := ok.len
  have : g ∈ s.π := by rw [ok.perm'.mem_iff,List.mem_range]; exact hg
  obtain ⟨i,hi,e⟩ := List.getElem_of_mem this
  exact ⟨i,by omega,by unfold pi; rw [List.getD_eq_getElem _ _ hi]; exact e⟩

theorem New_succ (i : ℕ) : s.New (i+1) = s.New i+(if i = 0 ∨ s.f i ≠ s.f (i-1) then 1 else 0) :=
  l2bkNew_succ _ _

theorem New_le (i : ℕ) : s.New i ≤ i := by
  unfold New l2bkNew; exact Nat.count_le _

end L2bkScan

/-! ## One scan step -/

theorem l2bkScan_iends {s : L2bkScan} {μR : ℕ → ℤ} {rR : Set ℤ} (ok : s.Ok lim μR rR) {σ : State}
    {r : Set ℤ} {i : ℕ} (hi : i < s.T)
    (h5 : σ.loc 5 = s.perm) (h8 : σ.loc 8 = s.rnk) (h9 : σ.loc 9 = s.kt) (h12 : σ.loc 12 = s.dk)
    (h13 : σ.loc 13 = s.New i) (h14 : σ.loc 14 = i)
    (hm : ∀ z, (z < s.rnk ∨ (s.rnk+s.T ≤ z ∧ z < s.dk) ∨ s.dk+15*s.New i ≤ z) → σ.mem z = μR z)
    (hr : rR ⊆ r) :
    IEnds lim P d l2bkScan σ r 700 fun σ' r' =>
      (∀ y, y ≠ 13 → y ≠ 15 → y ≠ 16 → y ≠ 17 → y ≠ 18 → y ≠ 19 → σ'.loc y = σ.loc y) ∧
      σ'.loc 13 = s.New (i+1) ∧ σ'.mem (s.rnk+s.pi i) = ((s.New (i+1)-1 : ℕ) : ℤ) ∧
      (s.New (i+1) = s.New i+1 → ∀ t < 15, σ'.mem (s.dk+15*s.New i+t) = μR (s.kt+15*s.pi i+t)) ∧
      (∀ z, z ≠ s.rnk+s.pi i → (z < s.dk+15*s.New i ∨ s.dk+15*s.New (i+1) ≤ z) → σ'.mem z = σ.mem z) ∧
      r ⊆ r' ∧ ((s.rnk+s.pi i : ℕ) : ℤ) ∈ r' ∧
      (∀ q, s.dk+15*s.New i ≤ q → q < s.dk+15*s.New (i+1) → (q : ℤ) ∈ r') := by
  have hW := ok.space
  have hbig := ok.big
  have l1 := ok.l1
  have l2 := ok.l2
  have l3 := ok.l3
  have l4 := ok.l4
  have hpi := ok.pi_lt hi
  have hNi := s.New_le i
  have hN1 := s.New_le (i+1)
  have hNs := L2bkScan.New_succ (s := s) i
  have hNi' : s.New i ≤ s.New (i+1) := by rw [hNs]; omega
  have hpos : 1 ≤ s.New (i+1) := l2bkNew_pos _ (by omega)
  -- the record of `π i` and the list
  have hli : ESR lim σ r (M (v 5 +' v 14)) ((s.pi i : ℕ) : ℤ) :=
    ESR.load (ESR.addN (ESR.var h5) (ESR.var h14) (by push_cast; omega)) (by omega)
      (by rw [hm _ (Or.inr (Or.inl ⟨by omega,by omega⟩))]; exact ok.seg i hi) (hr (ok.lp i hi))
  unfold l2bkScan
  refine IEnds.setG (z := ((s.kt+15*s.pi i : ℕ) : ℤ)) (ESR.addN (ESR.var h9)
    (ESR.mulN (ESR.const (by omega)) hli (by push_cast; omega)) (by push_cast; omega))
    (by simp only [Expr.cost]; omega) fun σ1 h15 hl1 hm1 => ?_
  refine IEnds.setG (z := ((0 : ℕ) : ℤ)) (ESR.const (by omega)) (by simp only [Expr.cost]; omega)
    fun σ2 h16 hl2 hm2 => ?_
  have g14 : σ2.loc 14 = i := by rw [hl2 14 (by omega),hl1 14 (by omega)]; exact h14
  have g15 : σ2.loc 15 = s.kt+15*s.pi i := by rw [hl2 15 (by omega)]; exact h15
  have g5 : σ2.loc 5 = s.perm := by rw [hl2 5 (by omega),hl1 5 (by omega)]; exact h5
  have g9 : σ2.loc 9 = s.kt := by rw [hl2 9 (by omega),hl1 9 (by omega)]; exact h9
  have gm : σ2.mem = σ.mem := by rw [hm2,hm1]
  have hkt : ∀ g < s.T, ∀ t < 15, σ.mem (s.kt+15*g+t) = μR (s.kt+15*g+t) := fun g hg t ht =>
    hm _ (Or.inr (Or.inl ⟨by omega,by omega⟩))
  -- the flag
  refine IEnds.seq 330 (Q₁ := fun σ3 r3 => r3 = r ∧ σ3.mem = σ.mem ∧
      (∀ y, y ≠ 16 → y ≠ 17 → y ≠ 19 → σ3.loc y = σ2.loc y) ∧ (σ3.loc 16 = 0 ∨ σ3.loc 16 = 1) ∧
      (σ3.loc 16 = 1 ↔ (i = 0 ∨ s.f i ≠ s.f (i-1)))) ?_ ?_ (by simp only [Expr.cost]; omega)
  · refine IEnds.iteEq (ESR.var g14) (ESR.const (n := 0) (by omega)) (fun h0 => ?_) (fun h0 => ?_)
      (by simp only [Expr.cost]; omega)
    · refine IEnds.setL (z := ((1 : ℕ) : ℤ)) (ESR.const (by omega)) (by simp only [Expr.cost]; omega)
        fun σ3 h16' hl3 hm3 => ⟨rfl,by rw [hm3,gm],fun y a1 a2 a3 => hl3 y a1,Or.inr (by rw [h16']; rfl),?_⟩
      constructor
      · intro _; left; exact_mod_cast h0
      · intro _; rw [h16']; rfl
    · have hi0 : i ≠ 0 := fun h => h0 (by rw [h])
      have hli' : ESR lim σ2 r (M (v 5 +' (v 14 -' k 1))) ((s.pi (i-1) : ℕ) : ℤ) :=
        ESR.load (ESR.addN (ESR.var g5) (ESR.subN (ESR.var g14) (ESR.const (by omega)) (by omega)
          (by push_cast; omega)) (by push_cast; omega)) (by omega)
          (by rw [gm,hm _ (Or.inr (Or.inl ⟨by omega,by omega⟩))]; exact ok.seg (i-1) (by omega))
          (hr (ok.lp (i-1) (by omega)))
      have hpi' := ok.pi_lt (show i-1 < s.T by omega)
      refine IEnds.setG (z := ((s.kt+15*s.pi (i-1) : ℕ) : ℤ)) (ESR.addN (ESR.var g9)
        (ESR.mulN (ESR.const (by omega)) hli' (by push_cast; omega)) (by push_cast; omega))
        (by simp only [Expr.cost]; omega) fun σ3 h17 hl3 hm3 => ?_
      refine (l2bkCmps_iends (P := P) (d := d) (a := s.kt+15*s.pi i) (b := s.kt+15*s.pi (i-1))
        (by rw [hl3 15 (by omega)]; exact g15) h17 (by rw [hl3 16 (by omega)]; exact h16)
        (fun t ht => ⟨hr (ok.lk _ hpi t (by omega)),by omega⟩)
        (fun t ht => ⟨hr (ok.lk _ hpi' t (by omega)),by omega⟩) hW hbig).mono (by simp only [Expr.cost]; omega) ?_
      rintro σ4 r4 ⟨rfl,hm4,hl4,h01,hiff⟩
      refine ⟨rfl,by rw [hm4,hm3,gm],fun y a1 a2 a3 => by rw [hl4 y a1 a3,hl3 y a2],h01,?_⟩
      rw [hiff]
      have hk := ok.keq i hi (i-1) (by omega)
      simp only [hm3,gm]
      constructor
      · rintro ⟨t,ht,hne⟩; right; intro hf
        exact hne (by rw [hkt _ hpi t (by omega),hkt _ hpi' t (by omega)]; exact hk.mpr hf t ht)
      · rintro (h|hf)
        · exact absurd h hi0
        · by_contra hc
          push_neg at hc
          exact hf (hk.mp fun t ht => by
            rw [← hkt _ hpi t (by omega),← hkt _ hpi' t (by omega)]; exact hc t ht)
  rintro σ3 r3 ⟨rfl,hm3,hl3,h01,hiff⟩
  have f13 : σ3.loc 13 = s.New i := by
    rw [hl3 13 (by omega) (by omega) (by omega),hl2 13 (by omega),hl1 13 (by omega)]; exact h13
  have f12 : σ3.loc 12 = s.dk := by
    rw [hl3 12 (by omega) (by omega) (by omega),hl2 12 (by omega),hl1 12 (by omega)]; exact h12
  have f15 : σ3.loc 15 = s.kt+15*s.pi i := by rw [hl3 15 (by omega) (by omega) (by omega)]; exact g15
  -- the copy
  refine IEnds.seq 330 (Q₁ := fun σ4 r4 => σ4.loc 13 = s.New (i+1) ∧
      (∀ y, y ≠ 13 → y ≠ 18 → y ≠ 19 → σ4.loc y = σ3.loc y) ∧
      (s.New (i+1) = s.New i+1 → ∀ t < 15, σ4.mem (s.dk+15*s.New i+t) = μR (s.kt+15*s.pi i+t)) ∧
      (∀ z, (z < s.dk+15*s.New i ∨ s.dk+15*s.New (i+1) ≤ z) → σ4.mem z = σ3.mem z) ∧
      r3 ⊆ r4 ∧ (∀ q, s.dk+15*s.New i ≤ q → q < s.dk+15*s.New (i+1) → (q : ℤ) ∈ r4)) ?_ ?_
    (by simp only [Expr.cost]; omega)
  · refine IEnds.iteEq (ESR.var rfl) (ESR.const (n := 1) (by omega)) (fun h1 => ?_) (fun h1 => ?_)
      (by simp only [Expr.cost]; omega)
    · have hnew : s.New (i+1) = s.New i+1 := by
        rw [hNs,if_pos (hiff.mp (by rw [h1]; rfl))]
      have hroom : s.dk+15*s.New i+15 ≤ lim.space := by omega
      refine IEnds.setG (z := ((s.dk+15*s.New i : ℕ) : ℤ)) (ESR.addN (ESR.var f12)
        (ESR.mulN (ESR.const (by omega)) (ESR.var f13) (by push_cast; omega)) (by push_cast; omega))
        (by simp only [Expr.cost]; omega) fun σ4 h18 hl4 hm4 => ?_
      refine IEnds.seq 300 (l2bkCopy_iends (P := P) (d := d) (a := s.kt+15*s.pi i) (b := s.dk+15*s.New i)
        (by rw [hl4 15 (by omega)]; exact f15) h18
        (fun t ht => ⟨hr (ok.lk _ hpi t ht),by omega⟩) hroom (Or.inl (by omega)) hW hbig) ?_
        (by simp only [Expr.cost]; omega)
      rintro σ5 r5 ⟨c1,c2,c3,c4,c5⟩
      have e13 : σ5.loc 13 = s.New i := by rw [c1 13 (by omega),hl4 13 (by omega)]; exact f13
      refine IEnds.setL (z := ((s.New i+1 : ℕ) : ℤ)) (ESR.addN (ESR.var e13) (ESR.const (by omega))
        (by push_cast; omega)) (by simp only [Expr.cost]; omega) fun σ6 h13' hl6 hm6 => ?_
      refine ⟨by rw [h13',hnew],fun y a1 a2 a3 => by rw [hl6 y a1,c1 y a3,hl4 y a2],fun _ t ht => ?_,
        fun z hz => ?_,c4,fun q hq1 hq2 => ?_⟩
      · rw [hm6,c2 t ht,hm4,hm3,hkt _ hpi t ht]
      · rw [hm6,c3 z (by rw [hnew] at hz; omega),hm4]
      · have := c5 (q-(s.dk+15*s.New i)) (by rw [hnew] at hq2; omega)
        rwa [show s.dk+15*s.New i+(q-(s.dk+15*s.New i)) = q by omega] at this
    · have hold : s.New (i+1) = s.New i := by
        rw [hNs,if_neg]; · rfl
        intro h; apply h1; rcases h01 with h'|h'
        · exact absurd (hiff.mpr h) (by rw [h']; decide)
        · rw [h']; rfl
      refine IEnds.skip ⟨by rw [hold]; exact f13,fun y _ _ _ => rfl,fun h => by omega,fun z _ => rfl,
        subset_rfl,fun q h1 h2 => by omega⟩
  rintro σ4 r4 ⟨e13,hl4,hnew,hfr,hr4,hq⟩
  have e8 : σ4.loc 8 = s.rnk := by
    rw [hl4 8 (by omega) (by omega) (by omega),hl3 8 (by omega) (by omega) (by omega),hl2 8 (by omega),
      hl1 8 (by omega)]; exact h8
  have e5 : σ4.loc 5 = s.perm := by
    rw [hl4 5 (by omega) (by omega) (by omega),hl3 5 (by omega) (by omega) (by omega)]; exact g5
  have e14 : σ4.loc 14 = i := by
    rw [hl4 14 (by omega) (by omega) (by omega),hl3 14 (by omega) (by omega) (by omega)]; exact g14
  have hli4 : ESR lim σ4 r4 (M (v 5 +' v 14)) ((s.pi i : ℕ) : ℤ) :=
    ESR.load (ESR.addN (ESR.var e5) (ESR.var e14) (by push_cast; omega)) (by omega)
      (by rw [hfr _ (Or.inl (by omega)),hm3,hm _ (Or.inr (Or.inl ⟨by omega,by omega⟩))]; exact ok.seg i hi)
      (hr4 (hr (ok.lp i hi)))
  refine IEnds.storeL (b := s.rnk+s.pi i) (ESR.addN (ESR.var e8) hli4 (by push_cast; omega))
    (ESR.subN (ESR.var e13) (ESR.const (by omega)) hpos (by omega)) (by omega)
    (by simp only [Expr.cost]; omega) fun σ5 hl5 hm5 ho5 => ?_
  refine ⟨fun y a1 a2 a3 a4 a5 a6 => ?_,by rw [hl5]; exact e13,hm5,fun hn t ht => ?_,fun z hz1 hz2 => ?_,
    fun x hx => Set.mem_insert_of_mem _ (hr4 hx),Set.mem_insert _ _,fun q h1 h2 => Set.mem_insert_of_mem _ (hq q h1 h2)⟩
  · rw [hl5,hl4 y a1 a5 a6,hl3 y a3 a4 a6,hl2 y a3,hl1 y a2]
  · rw [ho5 _ (by omega)]; exact hnew hn t ht
  · rw [ho5 z hz1,hfr z hz2,hm3]

/-! ## The scan loop -/

/-- The state of the scan after `i` steps. -/
def L2bkScanInv (s : L2bkScan) (μR : ℕ → ℤ) (rR : Set ℤ) (σ0 : State) (i : ℕ) (σ : State) (r : Set ℤ) :
    Prop :=
  (∀ y, y ≠ 13 → y ≠ 14 → y ≠ 15 → y ≠ 16 → y ≠ 17 → y ≠ 18 → y ≠ 19 → σ.loc y = σ0.loc y) ∧
  σ.loc 13 = s.New i ∧
  (∀ z, (z < s.rnk ∨ (s.rnk+s.T ≤ z ∧ z < s.dk) ∨ s.dk+15*s.New i ≤ z) → σ.mem z = μR z) ∧
  (∀ i' < i, σ.mem (s.rnk+s.pi i') = ((s.New (i'+1)-1 : ℕ) : ℤ)) ∧
  (∀ e < s.New i, ∃ i' < i, s.New (i'+1) = e+1 ∧
    ∀ t < 15, σ.mem (s.dk+15*e+t) = μR (s.kt+15*s.pi i'+t)) ∧
  rR ⊆ r ∧ (∀ i' < i, ((s.rnk+s.pi i' : ℕ) : ℤ) ∈ r) ∧ (∀ q < 15*s.New i, ((s.dk+q : ℕ) : ℤ) ∈ r)

theorem l2bkScans_iends {s : L2bkScan} {μR : ℕ → ℤ} {rR : Set ℤ} (ok : s.Ok lim μR rR) {σ : State}
    (h0 : σ.loc 0 = s.T) (h5 : σ.loc 5 = s.perm) (h8 : σ.loc 8 = s.rnk) (h9 : σ.loc 9 = s.kt)
    (h12 : σ.loc 12 = s.dk) (h13 : σ.loc 13 = 0) (hm : σ.mem = μR) :
    IEnds lim P d (Stmt.for 14 (v 0) l2bkScan) σ rR (710*s.T+10) fun σ' r' =>
      L2bkScanInv s μR rR σ s.T σ' r' := by
  have hW := ok.space
  have l1 := ok.l1
  have l2 := ok.l2
  have l3 := ok.l3
  have l4 := ok.l4
  have hNz : s.New 0 = 0 := by simp [L2bkScan.New,l2bkNew]
  refine IEnds.for (fun i σ' r' => L2bkScanInv s μR rR σ i σ' r') s.T 700 ?_ ?_ ?_ ?_ (by omega)
    (by simp only [Expr.cost]; omega)
  · refine ⟨fun y _ a2 _ _ _ _ _ => by simp [Function.update_apply,a2],by simp [Function.update_apply,h13,hNz],
      fun z _ => by simp [hm],fun i h => absurd h (by omega),fun e h => absurd h (by omega),subset_rfl,
      fun i h => absurd h (by omega),fun q h => absurd h (by omega)⟩
  · rintro i σ' r' hi h14 ⟨i1,i2,i3,i4,i5,i6,i7,i8⟩
    have lo : ∀ y, y ≠ 13 → y ≠ 14 → y ≠ 15 → y ≠ 16 → y ≠ 17 → y ≠ 18 → y ≠ 19 → σ'.loc y = σ.loc y := i1
    have hpi := ok.pi_lt hi
    have hNi := L2bkScan.New_le (s := s) i
    have hNs := L2bkScan.New_succ (s := s) i
    refine (l2bkScan_iends (P := P) (d := d) ok hi
      (by rw [lo 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h5)
      (by rw [lo 8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h8)
      (by rw [lo 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h9)
      (by rw [lo 12 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h12)
      i2 h14 i3 i6).mono le_rfl ?_
    rintro σ'' r'' ⟨c1,c2,c3,c4,c5,c6,c7,c8⟩
    have hN1 : s.New (i+1) ≤ s.New i+1 := by rw [hNs]; split_ifs <;> omega
    have hN0 : s.New i ≤ s.New (i+1) := by rw [hNs]; omega
    refine ⟨(c1 14 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans h14,
      fun y a1 a2 a3 a4 a5 a6 a7 => ?_,?_,fun z hz => ?_,fun i' hi' => ?_,fun e he => ?_,i6.trans c6,
      fun i' hi' => ?_,fun q hq => ?_⟩
    · simp only [Function.update_apply,if_neg a2]; rw [c1 y a1 a3 a4 a5 a6 a7]; exact i1 y a1 a2 a3 a4 a5 a6 a7
    · simp only [Function.update_apply,if_neg (show (13 : ℕ) ≠ 14 by omega)]; exact c2
    · simp only; rw [c5 z (by omega) (by omega)]; exact i3 z (by omega)
    · simp only
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with h|rfl
      · have hpi' := ok.pi_lt (show i' < s.T by omega)
        have hne : s.pi i' ≠ s.pi i := fun h' => by have := ok.pi_inj (by omega) hi h'; omega
        rw [c5 _ (by omega) (Or.inl (by omega))]; exact i4 i' h
      · exact c3
    · simp only
      rcases (show e < s.New i ∨ e = s.New i by omega) with h|rfl
      · obtain ⟨i',hi',a,b⟩ := i5 e h
        refine ⟨i',by omega,a,fun t ht => ?_⟩
        rw [c5 _ (by omega) (Or.inl (by omega))]; exact b t ht
      · have hn : s.New (i+1) = s.New i+1 := by omega
        exact ⟨i,by omega,hn,c4 hn⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with h|rfl
      · exact c6 (i7 i' h)
      · exact c7
    · rcases (show q < 15*s.New i ∨ 15*s.New i ≤ q by omega) with h|h
      · exact c6 (i8 q h)
      · exact c8 _ (by omega) (by omega)
  · intro σ' r' _ h; exact h
  · rintro i σ' r' hi h14 ⟨i1,-⟩
    refine ⟨trivial,?_,trivial⟩
    rw [Expr.val,i1 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),h0]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKDirBody` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, bank keys, dir: the procedure on a configuration

`l2bkDir_imeets`: from `[r, e]`, with the plan table of a configuration `c` in memory, the
procedure writes the record `[f₁, m, dk, rk]` at `e`, the row pointers `rk[j] = rnk+S_j`, the
`m` distinct records at `dk` and the ranks at `rnk`, within `3000·(T+nj+K+2)` steps.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The result of the procedure on a configuration. -/
def L2bkPost (c : L2bkCfg) (μ0 : ℕ → ℤ) (r0 : Set ℤ) (μ : ℕ → ℤ) (r : Set ℤ) : Prop :=
  ∃ nb m : ℕ, nb ≤ c.K+1 ∧ m ≤ c.T ∧
    Seg μ c.e [((c.cnt+nb+1+15*m : ℕ) : ℤ),(m : ℤ),((c.cnt+nb+1 : ℕ) : ℤ),((c.e+4 : ℕ) : ℤ)] ∧
    (∀ t < 4, ((c.e+t : ℕ) : ℤ) ∈ r) ∧ r0 ⊆ r ∧
    (∀ z, (z < c.e ∨ c.cnt+nb+1+15*m ≤ z) → μ z = μ0 z) ∧
    (∀ j < c.nj, μ (c.e+4+j) = ((c.rnk+c.S j : ℕ) : ℤ) ∧ ((c.e+4+j : ℕ) : ℤ) ∈ r) ∧
    (∀ q < 15*m, ((c.cnt+nb+1+q : ℕ) : ℤ) ∈ r) ∧
    (∀ i < m, ∃ j < c.nj, ∃ v < c.cols j, ∀ t < 15, μ (c.cnt+nb+1+15*i+t) = c.rw μ0 j v t) ∧
    (∀ i < m, ∀ i' < m, (∀ t < 13, μ (c.cnt+nb+1+15*i+t) = μ (c.cnt+nb+1+15*i'+t)) → i = i') ∧
    (∀ j < c.nj, ∀ v < c.cols j, ∃ i < m, μ (c.rnk+c.S j+v) = (i : ℤ) ∧
      ((c.rnk+c.S j+v : ℕ) : ℤ) ∈ r ∧ ∀ t < 13, μ (c.cnt+nb+1+15*i+t) = c.kw μ0 j v t)

/-- The sum loop: `L0 = Σ_j cols j`. -/
theorem l2bkSum_iends (c : L2bkCfg) {μ0 : ℕ → ℤ} {r0 : Set ℤ} (ok : c.Ok lim μ0 r0) {σ : State}
    {r : Set ℤ} (h0 : σ.loc 0 = 0) (h3 : σ.loc 3 = c.tab) (h4 : σ.loc 4 = c.nj) (hm : σ.mem = μ0)
    (hr : r0 ⊆ r) :
    IEnds lim P d l2bkSum σ r (20*c.nj+10) fun σ' r' =>
      r' = r ∧ σ'.mem = σ.mem ∧ σ'.loc 0 = c.T ∧ ∀ y, y ≠ 0 → y ≠ 6 → σ'.loc y = σ.loc y := by
  have hW := ok.space
  have hbig := ok.big
  have hroom := ok.room
  have hT : c.T ≤ c.perm := by unfold L2bkCfg.perm L2bkCfg.kt; omega
  have hnj : c.e+4+c.nj ≤ c.kt := by unfold L2bkCfg.kt L2bkCfg.rnk; omega
  have hpt := c.perm_le_top
  obtain ⟨lk1,lk2,lk3,lk4⟩ := c.lay_le
  have hre := ok.re
  refine IEnds.for (fun j σ' r' => r' = r ∧ σ'.mem = σ.mem ∧ σ'.loc 0 = c.S j ∧
      ∀ y, y ≠ 0 → y ≠ 6 → σ'.loc y = σ.loc y) c.nj 12 ?_ ?_ ?_ ?_ (by first | omega_lite | omega)
    (by simp only [Expr.cost]; omega)
  · exact ⟨rfl,rfl,by simp [Function.update_apply,h0,c.S_zero],fun y _ hy => by simp [Function.update_apply,hy]⟩
  · rintro j σ' r' hj h6 ⟨rfl,hm',h0',hl⟩
    obtain ⟨t2,t3,t5,l2,l3,l5,t8⟩ := ok.tab j hj
    have hS := c.S_succ_le hj
    have hS' := c.S_succ j
    have a3 : σ'.loc 3 = c.tab := by rw [hl 3 (by first | omega_lite | omega) (by first | omega_lite | omega)]; exact h3
    refine IEnds.setL (z := ((c.S j+c.cols j : ℕ) : ℤ)) (ESR.addN (ESR.var h0')
      (ESR.load (ESR.addN (ESR.addN (ESR.var a3) (ESR.mulN (ESR.const (by first | omega_lite | omega)) (ESR.var h6)
        (by push_cast; omega)) (by push_cast; omega)) (ESR.const (by first | omega_lite | omega)) (by push_cast; omega))
        (by first | omega_lite | omega) (by rw [hm',hm]; exact t3) (hr l3)) (by push_cast; omega))
      (by simp only [Expr.cost]; omega) fun σ2 h0'' hl2 hm2 => ?_
    refine ⟨by rw [hl2 6 (by first | omega_lite | omega)]; exact h6,rfl,by rw [hm2]; exact hm',?_,fun y a1 a2 => ?_⟩
    · simp only [Function.update_apply,if_neg (show (0 : ℕ) ≠ 6 by omega)]; rw [h0'',hS']
    · simp only [Function.update_apply,if_neg a2]; rw [hl2 y a1]; exact hl y a1 a2
  · rintro σ' r' _ ⟨a,b,c',e⟩; exact ⟨a,b,c',e⟩
  · rintro j σ' r' _ _ ⟨-,-,-,hl⟩
    exact ⟨trivial,by rw [Expr.val,hl 4 (by first | omega_lite | omega) (by first | omega_lite | omega),h4],trivial⟩

/-! ## The tail: radix sort, scan, record -/

theorem l2bk_code_congr {dig : ℕ → ℕ → ℕ} {nb g g' : ℕ} (h : ∀ t < 13, dig g t = dig g' t) :
    l2bkCode (fun i t => if t < 13 then dig i t else 0) nb 13 g =
      l2bkCode (fun i t => if t < 13 then dig i t else 0) nb 13 g' := by
  unfold l2bkCode
  exact Finset.sum_congr rfl fun t ht => by
    rw [Finset.mem_range] at ht; simp only [if_pos ht,h t ht]

/-- The record `[dk+15m, m, dk, e+4]` at `e`, and the return value `e`. -/
theorem l2bkRecord_iends {σ : State} {r : Set ℤ} {e dk m : ℕ} (h1 : σ.loc 1 = e) (h12 : σ.loc 12 = dk)
    (h13 : σ.loc 13 = m) (hroom : dk+15*m ≤ lim.space) (he : e+4 ≤ dk) (hW : (lim.space : ℤ) ≤ lim.word)
    (hbig : (100 : ℤ) ≤ lim.word) :
    IEnds lim P d (.store (v 1) (v 12 +' k 15 *' v 13) ;; .store (v 1 +' k 1) (v 13) ;;
      .store (v 1 +' k 2) (v 12) ;; .store (v 1 +' k 3) (v 1 +' k 4) ;; .set 0 (v 1)) σ r 60 fun σ' r' =>
      σ'.loc 0 = e ∧ (∀ z, (z < e ∨ e+4 ≤ z) → σ'.mem z = σ.mem z) ∧
      Seg σ'.mem e [((dk+15*m : ℕ) : ℤ),(m : ℤ),((dk : ℕ) : ℤ),((e+4 : ℕ) : ℤ)] ∧ r ⊆ r' ∧
      ∀ t < 4, ((e+t : ℕ) : ℤ) ∈ r' := by
  refine IEnds.storeG (b := e) (z := ((dk+15*m : ℕ) : ℤ)) (ESR.var h1) (ESR.addN (ESR.var h12)
    (ESR.mulN (ESR.const (by first | omega_lite | omega)) (ESR.var h13) (by push_cast; omega)) (by push_cast; omega))
    (by first | omega_lite | omega) (by simp only [Expr.cost]; omega) fun σ6 hl6 hm6 ho6 => ?_
  have w1 : σ6.loc 1 = e := by rw [hl6]; exact h1
  refine IEnds.storeG (b := e+1) (z := ((m : ℕ) : ℤ)) (ESR.addN (ESR.var w1) (ESR.const (by first | omega_lite | omega))
    (by push_cast; omega)) (ESR.var (by rw [hl6]; exact h13)) (by first | omega_lite | omega) (by simp only [Expr.cost]; omega)
    fun σ7 hl7 hm7 ho7 => ?_
  have w2 : σ7.loc 1 = e := by rw [hl7]; exact w1
  refine IEnds.storeG (b := e+2) (z := ((dk : ℕ) : ℤ)) (ESR.addN (ESR.var w2) (ESR.const (by first | omega_lite | omega))
    (by push_cast; omega)) (ESR.var (by rw [hl7,hl6]; exact h12)) (by first | omega_lite | omega) (by simp only [Expr.cost]; omega)
    fun σ8 hl8 hm8 ho8 => ?_
  have w3 : σ8.loc 1 = e := by rw [hl8]; exact w2
  refine IEnds.storeG (b := e+3) (z := ((e+4 : ℕ) : ℤ)) (ESR.addN (ESR.var w3) (ESR.const (by first | omega_lite | omega))
    (by push_cast; omega)) (ESR.addN (ESR.var w3) (ESR.const (by first | omega_lite | omega)) (by push_cast; omega)) (by first | omega_lite | omega)
    (by simp only [Expr.cost]; omega) fun σ9 hl9 hm9 ho9 => ?_
  have w4 : σ9.loc 1 = e := by rw [hl9]; exact w3
  refine IEnds.setL (z := ((e : ℕ) : ℤ)) (ESR.var w4) (by simp only [Expr.cost]; omega)
    fun σF hF0 hlF hmF => ⟨hF0,fun z hz => ?_,fun t ht => ?_,fun x hx => ?_,fun t ht => ?_⟩
  · rw [hmF,ho9 z (by first | omega_lite | omega),ho8 z (by first | omega_lite | omega),ho7 z (by first | omega_lite | omega),ho6 z (by first | omega_lite | omega)]
  · simp only [List.length_cons,List.length_nil] at ht
    rw [hmF]
    interval_cases t
    · simp only [Nat.add_zero,List.getElem_cons_zero]
      rw [ho9 _ (by first | omega_lite | omega),ho8 _ (by first | omega_lite | omega),ho7 _ (by first | omega_lite | omega),hm6]
    · simp only [List.getElem_cons_succ,List.getElem_cons_zero]
      rw [ho9 _ (by first | omega_lite | omega),ho8 _ (by first | omega_lite | omega),hm7]
    · simp only [List.getElem_cons_succ,List.getElem_cons_zero]
      rw [ho9 _ (by first | omega_lite | omega),hm8]
    · simp only [List.getElem_cons_succ,List.getElem_cons_zero]
      rw [hm9]
  · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hx)))
  · interval_cases t
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · exact Set.mem_insert _ _

set_option maxHeartbeats 4000000 in
theorem l2bkTail_iends (c : L2bkCfg) {μ0 : ℕ → ℤ} {r0 : Set ℤ} (ok : c.Ok lim μ0 r0) {base : ℕ}
    (g1 : P[base+1]? = some (l2bkRadixBody 13 (base+2) (base+3)))
    (g2 : P[base+2]? = some countSortBody) (g3 : P[base+3]? = some copyBody) (hd : d+2 ≤ lim.depth)
    {σ : State} {r : Set ℤ} {mx : ℕ}
    (h0 : σ.loc 0 = c.T) (h1 : σ.loc 1 = c.e) (h5 : σ.loc 5 = c.perm) (h8 : σ.loc 8 = c.rnk)
    (h9 : σ.loc 9 = c.kt) (h10 : σ.loc 10 = c.cnt) (h11 : σ.loc 11 = mx) (hmx : mx ≤ c.K)
    (hwd : ∀ j < c.nj, ∀ v < c.cols j, ∀ t < 13, c.kw μ0 j v t ≤ mx)
    (b1 : ∀ j < c.nj, σ.mem (c.e+4+j) = ((c.rnk+c.S j : ℕ) : ℤ))
    (b2 : ∀ j < c.nj, ∀ v < c.cols j, ∀ t < 15, σ.mem (c.recA j v+t) = c.rw μ0 j v t)
    (b3 : ∀ z, (z < c.e+4 ∨ (c.rnk ≤ z ∧ z < c.kt) ∨ c.kt+15*c.T ≤ z) → σ.mem z = μ0 z)
    (b4 : r0 ⊆ r) (b5 : ∀ j < c.nj, ((c.e+4+j : ℕ) : ℤ) ∈ r)
    (b6 : ∀ j < c.nj, ∀ v < c.cols j, ∀ t < 15, ((c.recA j v+t : ℕ) : ℤ) ∈ r) :
    IEnds lim P d (l2bkTail (base+1)) σ r (1900*c.T+760*c.K+4000) fun σ' r' =>
      σ'.loc 0 = c.e ∧ L2bkPost c μ0 r0 σ'.mem r' := by
  have hW := ok.space
  have hbig := ok.big
  have hroom := ok.room
  have hpt := c.perm_le_top
  obtain ⟨lk1,lk2,lk3,lk4⟩ := c.lay_le
  have htop : c.top = c.cnt+c.K+2+15*c.T := rfl
  -- the record words
  have hrec : ∀ g < c.T, ∃ j < c.nj, ∃ v < c.cols j, c.kt+15*g = c.recA j v := fun g hg => by
    obtain ⟨j,hj,v,hv,rfl⟩ := c.S_dec hg; exact ⟨j,hj,v,hv,rfl⟩
  have hword : ∀ g < c.T, ∀ t < 13, 0 ≤ σ.mem (c.kt+15*g+t) ∧ σ.mem (c.kt+15*g+t) ≤ mx := by
    intro g hg t ht
    obtain ⟨j,hj,v,hv,e⟩ := hrec g hg
    rw [e,b2 j hj v hv t (by first | omega_lite | omega)]
    unfold L2bkCfg.rw; rw [if_pos ht]
    exact ⟨(ok.word j hj v hv t ht).1,hwd j hj v hv t ht⟩
  unfold l2bkTail
  refine IEnds.setG (z := ((mx+1 : ℕ) : ℤ)) (ESR.addN (ESR.var h11) (ESR.const (by first | omega_lite | omega))
    (by push_cast; omega)) (by simp only [Expr.cost,l2bkRadixTime,List.map,List.sum_cons,List.sum_nil]; omega) fun σ1 g11 hl1 hm1 => ?_
  set nb := mx+1 with hnb
  set dig : ℕ → ℕ → ℕ := fun g t => (σ.mem (c.kt+15*g+t)).toNat with hdig
  have hdigv : ∀ g < c.T, ∀ t < 13, σ.mem (c.kt+15*g+t) = (dig g t : ℤ) := fun g hg t ht => by
    simp only [hdig]; rw [Int.toNat_of_nonneg (hword g hg t ht).1]
  have hR := l2bkRadix_imeets (lim := lim) (P := P) (d := d+1) (p := base+1) (pCount := base+2)
    (pCopy := base+3) (np := 13) (n := c.T) (key := c.kt) (stride := 15) (cnt := c.cnt) (nb := nb)
    (perm := c.perm) (μ := σ1.mem) (r := r) dig g1 g2 g3 (by first | omega_lite | omega) hW (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega)
    (by unfold L2bkCfg.perm at *; omega) lk3 (by first | omega_lite | omega)
    (fun i hi t ht => by rw [hm1,show c.kt+i*15+t = c.kt+15*i+t by ring]; exact hdigv i hi t ht)
    (fun i hi t ht => by
      have := hword i hi t ht; have := hdigv i hi t ht; simp only [hnb]; omega)
    (fun i hi t ht => by
      obtain ⟨j,hj,v,hv,e⟩ := hrec i hi
      rw [show c.kt+i*15+t = c.kt+15*i+t by ring,e]; exact b6 j hj v hv t (by first | omega_lite | omega))
  have a0 : σ1.loc 0 = c.T := by rw [hl1 0 (by first | omega_lite | omega)]; exact h0
  have a9 : σ1.loc 9 = c.kt := by rw [hl1 9 (by first | omega_lite | omega)]; exact h9
  have a10 : σ1.loc 10 = c.cnt := by rw [hl1 10 (by first | omega_lite | omega)]; exact h10
  have a5 : σ1.loc 5 = c.perm := by rw [hl1 5 (by first | omega_lite | omega)]; exact h5
  refine IEnds.callG hR (.cons (ESR.var a0) (.cons (ESR.var a9) (.cons (ESR.const (by first | omega_lite | omega))
    (.cons (ESR.var a10) (.cons (ESR.var g11) (.cons (ESR.var a5) .nil)))))) (by first | omega_lite | omega)
    (by simp only [List.map,Expr.cost,List.sum_cons,List.sum_nil,l2bkRadixTime]; omega) ?_
  rintro ret μR rR ⟨-,⟨π,hπ,hseg,hpw⟩,fR1,fR2,rR1,rR2⟩ σ2 h7 hl2 hm2
  have e10 : σ2.loc 10 = c.cnt := by rw [hl2 10 (by first | omega_lite | omega)]; exact a10
  have e11 : σ2.loc 11 = nb := by rw [hl2 11 (by first | omega_lite | omega)]; exact g11
  refine IEnds.setG (z := ((c.cnt+nb+1 : ℕ) : ℤ)) (ESR.addN (ESR.addN (ESR.var e10) (ESR.var e11)
    (by push_cast; omega)) (ESR.const (by first | omega_lite | omega)) (by push_cast; omega)) (by simp only [Expr.cost,l2bkRadixTime,List.map,List.sum_cons,List.sum_nil]; omega)
    fun σ3 h12 hl3 hm3 => ?_
  refine IEnds.setG (z := ((0 : ℕ) : ℤ)) (ESR.const (by first | omega_lite | omega)) (by simp only [Expr.cost,l2bkRadixTime,List.map,List.sum_cons,List.sum_nil]; omega)
    fun σ4 h13 hl4 hm4 => ?_
  -- the scan
  set f : ℕ → ℕ := fun i => l2bkCode (fun i t => if t < 13 then dig i t else 0) nb 13 (π.getD i 0) with hf
  set s : L2bkScan := ⟨c.T,c.rnk,c.kt,c.perm,c.cnt+nb+1,π,f⟩ with hs
  have sT : s.T = c.T := rfl
  have skt : s.kt = c.kt := rfl
  have srnk : s.rnk = c.rnk := rfl
  have sdk : s.dk = c.cnt+nb+1 := rfl
  have spi : ∀ a, s.pi a = π.getD a 0 := fun a => rfl
  have hlen : π.length = c.T := by simpa using hπ.length_eq
  have hpi_lt : ∀ i < c.T, π.getD i 0 < c.T := fun i hi => by
    have : π[i]'(by first | omega_lite | omega) ∈ π := List.getElem_mem _
    rw [hπ.mem_iff,List.mem_range] at this
    rw [List.getD_eq_getElem _ _ (by first | omega_lite | omega)]; exact this
  have hμR : ∀ g < c.T, ∀ t < 15, μR (c.kt+15*g+t) = σ.mem (c.kt+15*g+t) := fun g hg t ht => by
    rw [fR1 _ (by unfold L2bkCfg.perm; omega),hm1]
  have sok : s.Ok lim σ4.mem rR := by
    refine ⟨hW,hbig,hπ,fun i hi => ?_,by simp [hs]; unfold L2bkCfg.kt; omega,lk2,by simp [hs]; omega,
      by simp [hs]; omega,fun i hi => ?_,fun g hg t ht => ?_,fun i hi i' hi' => ?_⟩
    · simp only [hs,L2bkScan.pi]; rw [hm4,hm3,hm2]; exact hseg.read (by rw [hlen]; exact hi)
    · have := rR2 i (by first | omega_lite | omega) (by simpa using hi); simpa using this
    · obtain ⟨j,hj,v,hv,e⟩ := hrec g hg
      have := rR1 (b6 j hj v hv t ht); rwa [← e] at this
    · simp only [hs,L2bkScan.pi]
      rw [hm4,hm3,hm2]
      have a := hpi_lt i hi
      have b := hpi_lt i' hi'
      constructor
      · intro hw
        apply l2bk_code_congr
        intro t ht
        have := hw t ht
        rw [hμR _ a t (by first | omega_lite | omega),hμR _ b t (by first | omega_lite | omega),hdigv _ a t ht,hdigv _ b t ht] at this
        exact_mod_cast this
      · intro hc t ht
        have := l2bkCode_inj (dig := dig) (nb := nb) (p := 13)
          (fun t ht => by have := hword _ a t ht; have := hdigv _ a t ht; simp only [hnb]; omega)
          (fun t ht => by have := hword _ b t ht; have := hdigv _ b t ht; simp only [hnb]; omega) hc t ht
        rw [hμR _ a t (by first | omega_lite | omega),hμR _ b t (by first | omega_lite | omega),hdigv _ a t ht,hdigv _ b t ht,this]
  have hmono : ∀ a b, a ≤ b → b < c.T → f a ≤ f b := fun a b hab hb =>
    l2bk_pairwise_mono hpw hab (by first | omega_lite | omega)
  have q0 : σ4.loc 0 = c.T := by rw [hl4 0 (by first | omega_lite | omega),hl3 0 (by first | omega_lite | omega),hl2 0 (by first | omega_lite | omega)]; exact a0
  have q5 : σ4.loc 5 = c.perm := by rw [hl4 5 (by first | omega_lite | omega),hl3 5 (by first | omega_lite | omega),hl2 5 (by first | omega_lite | omega)]; exact a5
  have q8 : σ4.loc 8 = c.rnk := by
    rw [hl4 8 (by first | omega_lite | omega),hl3 8 (by first | omega_lite | omega),hl2 8 (by first | omega_lite | omega),hl1 8 (by first | omega_lite | omega)]; exact h8
  have q9 : σ4.loc 9 = c.kt := by rw [hl4 9 (by first | omega_lite | omega),hl3 9 (by first | omega_lite | omega),hl2 9 (by first | omega_lite | omega)]; exact a9
  have q12 : σ4.loc 12 = c.cnt+nb+1 := by rw [hl4 12 (by first | omega_lite | omega)]; exact h12
  refine IEnds.seq (710*c.T+10) (l2bkScans_iends (P := P) (d := d) (s := s) sok q0 q5 q8 q9 q12 h13 rfl) ?_
    (by simp only [Expr.cost,l2bkRadixTime,List.map,List.sum_cons,List.sum_nil]; omega)
  rintro σ5 r5 ⟨i1,i2,i3,i4,i5,i6,i7,i8⟩
  set m := s.New c.T with hmdef
  set dk := c.cnt+nb+1 with hdk
  have hmT : m ≤ c.T := L2bkScan.New_le c.T
  have heq : ∀ a < c.T, ∀ a' < c.T, (s.New (a+1) = s.New (a'+1) ↔ f a = f a') := by
    intro a ha a' ha'
    rcases le_total a a' with h|h
    · have := l2bkNew_eq_iff f h (fun b b' h1 h2 h3 => hmono b b' h2 (by first | omega_lite | omega))
      change l2bkNew f (a+1) = l2bkNew f (a'+1) ↔ _
      rw [eq_comm,this,eq_comm]
    · have := l2bkNew_eq_iff f h (fun b b' h1 h2 h3 => hmono b b' h2 (by first | omega_lite | omega))
      change l2bkNew f (a+1) = l2bkNew f (a'+1) ↔ _
      exact this
  have hNmono : ∀ a b, a ≤ b → s.New a ≤ s.New b := fun a b h => l2bkNew_mono f h
  have hkeq := sok.keq
  have hσ4 : σ4.mem = μR := by rw [hm4,hm3,hm2]
  have v1 : σ5.loc 1 = c.e := by
    rw [i1 1 (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega),hl4 1 (by first | omega_lite | omega),
      hl3 1 (by first | omega_lite | omega),hl2 1 (by first | omega_lite | omega),hl1 1 (by first | omega_lite | omega)]; exact h1
  have v12 : σ5.loc 12 = dk := by
    rw [i1 12 (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega)]; exact q12
  have hdkm : dk+15*m ≤ lim.space := by
    have : dk+15*m ≤ c.top := by rw [htop,hdk]; omega
    omega
  have hek : c.e+4+c.nj = c.rnk := rfl
  have hrk : c.rnk+c.T ≤ c.kt := by unfold L2bkCfg.kt; omega
  have hktp : c.kt+15*c.T ≤ c.perm := lk2
  have hdke : c.e+4 ≤ dk := by
    have : c.e+4 ≤ c.cnt := by unfold L2bkCfg.cnt L2bkCfg.perm L2bkCfg.kt L2bkCfg.rnk; omega
    omega
  refine (l2bkRecord_iends (P := P) (d := d) v1 v12 i2 hdkm hdke hW hbig).mono
    (by simp only [Expr.cost,l2bkRadixTime,List.map,List.sum_cons,List.sum_nil]; omega) ?_
  rintro σF rF ⟨hF0,hfr,hS,hsub,hl4⟩
  refine ⟨hF0,?_⟩
  -- the final memory
  have hfin : ∀ z, c.e+4 ≤ z → σF.mem z = σ5.mem z := fun z hz => hfr z (Or.inr hz)
  have hfinR : ∀ z, (c.e+4 ≤ z ∧ z < c.rnk) ∨ (c.rnk+c.T ≤ z ∧ z < dk) ∨ dk+15*m ≤ z → σF.mem z = μR z :=
    fun z hz => by
      rw [hfin z (by first | omega_lite | omega),i3 z (by simp only [hs]; omega),hσ4]
  have hRσ : ∀ z, z < c.perm ∨ dk ≤ z → μR z = σ.mem z := fun z hz => by
    rcases hz with h|h
    · rw [fR1 z h,hm1]
    · rw [fR2 z (by first | omega_lite | omega),hm1]
  have hwit : ∀ a < c.T, ∀ t < 15, μR (s.kt+15*s.pi a+t) = σ.mem (c.kt+15*s.pi a+t) := fun a ha t ht =>
    hμR _ (hpi_lt a ha) t ht
  refine ⟨nb,m,by omega,hmT,fun t ht => ?_,fun t ht => ?_,?_,fun z hz => ?_,fun j hj => ⟨?_,?_⟩,
    fun q hq => ?_,fun i hi => ?_,fun i hi i' hi' hw => ?_,fun j hj v hv => ?_⟩
  · exact hS t ht
  · exact hl4 t ht
  · intro x hx
    exact hsub (i6 (rR1 (b4 hx)))
  · rcases hz with h|h
    · rw [hfr z (Or.inl h),
        i3 z (Or.inl (by simp only [hs]; omega)),hσ4,hRσ z (Or.inl (by first | omega_lite | omega)),b3 z (Or.inl (by first | omega_lite | omega))]
    · rw [hfinR z (Or.inr (Or.inr h)),hRσ z (Or.inr (by first | omega_lite | omega)),b3 z (Or.inr (Or.inr (by first | omega_lite | omega)))]
  · rw [hfin _ (by first | omega_lite | omega),i3 _ (Or.inl (by simp only [hs]; omega)),hσ4,hRσ _ (Or.inl (by first | omega_lite | omega))]
    exact b1 j hj
  · exact hsub (i6 (rR1 (b5 j hj)))
  · exact hsub (i8 q hq)
  · obtain ⟨a,ha,-,hwa⟩ := i5 i hi
    obtain ⟨j,hj,v,hv,e⟩ := hrec (s.pi a) (hpi_lt a ha)
    refine ⟨j,hj,v,hv,fun t ht => ?_⟩
    rw [hfin _ (by first | omega_lite | omega),hwa t ht,hσ4,hwit a ha t ht]
    change σ.mem (c.kt+15*s.pi a+t) = _
    rw [e]; exact b2 j hj v hv t ht
  · obtain ⟨a,ha,na,hwa⟩ := i5 i hi
    obtain ⟨a',ha',na',hwa'⟩ := i5 i' hi'
    have hfa : f a = f a' := by
      apply (hkeq a ha a' ha').mp
      intro t ht
      have := hw t ht
      rw [hfin _ (by first | omega_lite | omega),hfin _ (by first | omega_lite | omega),hwa t (by first | omega_lite | omega),hwa' t (by first | omega_lite | omega)] at this
      exact this
    have := (heq a ha a' ha').mpr hfa
    omega
  · have hg := c.S_col_lt hj hv
    obtain ⟨a,ha,hpa⟩ := sok.pi_surj (show c.S j+v < s.T from hg)
    have hpos := l2bkNew_pos f (show 0 < a+1 by omega)
    have hle := hNmono (a+1) c.T (by rw [sT] at ha; omega)
    have ha' : a < c.T := by rw [sT] at ha; exact ha
    have e' : s.rnk+s.pi a = c.rnk+c.S j+v := by rw [hpa,srnk]; ring
    obtain ⟨a₁,ha₁,n₁,hw₁⟩ := i5 (s.New (a+1)-1) (by change _ < s.New c.T; change 1 ≤ s.New (a+1) at hpos; omega)
    have hf₁ : f a₁ = f a := (heq a₁ ha₁ a ha).mp (by change 1 ≤ s.New (a+1) at hpos; omega)
    have hk := (hkeq a₁ ha₁ a ha).mpr hf₁
    refine ⟨s.New (a+1)-1,by change _ < s.New c.T; change 1 ≤ s.New (a+1) at hpos; omega,?_,?_,fun t ht => ?_⟩
    · rw [hfin _ (by first | omega_lite | omega),← e']
      exact i4 a ha
    · have := i7 a ha
      rw [e'] at this
      exact hsub this
    · rw [hfin _ (by first | omega_lite | omega),hw₁ t (by first | omega_lite | omega)]
      rw [hk t ht,hσ4,hpa,skt,hμR _ hg t (by first | omega_lite | omega)]
      change σ.mem (c.recA j v+t) = _
      rw [b2 j hj v hv t (by first | omega_lite | omega)]
      unfold L2bkCfg.rw; rw [if_pos ht]

/-! ## The procedure -/

/-- The clock of the procedure on a configuration. -/
def l2bkTime (c : L2bkCfg) : ℕ := 3000*(c.T+c.nj+c.K+2)

theorem l2bkDir_imeets (c : L2bkCfg) {μ0 : ℕ → ℤ} {r0 : Set ℤ} (ok : c.Ok lim μ0 r0) {base : ℕ}
    (hlib : Installed P base (l2bkDirLib base)) (hd : d+2 ≤ lim.depth) :
    IMeets lim P base d [(c.r : ℤ),(c.e : ℤ)] μ0 r0 (l2bkTime c) fun ret μ' r' =>
      ret = c.e ∧ L2bkPost c μ0 r0 μ' r' := by
  obtain ⟨g0,g1,g2,g3⟩ := l2bkDirLib_get hlib
  have hW := ok.space
  have hbig := ok.big
  have hroom := ok.room
  have hpt := c.perm_le_top
  obtain ⟨lk1,lk2,lk3,lk4⟩ := c.lay_le
  have hre := ok.re
  have hT : c.T ≤ c.perm := by unfold L2bkCfg.perm L2bkCfg.kt; omega
  have hnj : c.e+4+c.nj ≤ c.kt := by unfold L2bkCfg.kt L2bkCfg.rnk; omega
  have hrnk : c.rnk = c.e+4+c.nj := rfl
  have hkt : c.kt = c.rnk+c.T := rfl
  have hperm : c.perm = c.kt+15*c.T := rfl
  have hcnt : c.cnt = c.perm+2*c.T := rfl
  refine IMeets.of_body g0 ?_
  unfold l2bkDirBody
  have f0 : (State.mk (frame [(c.r : ℤ),(c.e : ℤ)]) μ0).loc 0 = c.r := rfl
  have f1 : (State.mk (frame [(c.r : ℤ),(c.e : ℤ)]) μ0).loc 1 = c.e := rfl
  refine IEnds.setG (ESR.var f0) (by simp only [Expr.cost,l2bkTime]; omega) fun σ1 h2 hl1 hm1 => ?_
  have ld : ∀ (σ' : State) (u : ℕ) (w : ℤ), σ'.loc 2 = c.r → σ'.mem = μ0 → u ≤ 2 → μ0 (c.r+u) = w →
      ((c.r+u : ℕ) : ℤ) ∈ r0 → ESR lim σ' r0 (M (v 2 +' k u)) w := fun σ' u w a2 am au aw al =>
    ESR.load (ESR.addN (ESR.var a2) (ESR.const (by first | omega_lite | omega)) (by push_cast; omega)) (by first | omega_lite | omega)
      (by rw [am]; exact aw) al
  refine IEnds.setG (ld σ1 1 _ h2 hm1 (by first | omega_lite | omega) ok.r1 ok.rl1) (by simp only [Expr.cost,l2bkTime]; omega)
    fun σ2 h3 hl2 hm2 => ?_
  refine IEnds.setG (ld σ2 2 _ (by rw [hl2 2 (by first | omega_lite | omega)]; exact h2) (by rw [hm2]; exact hm1) (by first | omega_lite | omega)
    ok.r2 ok.rl2) (by simp only [Expr.cost,l2bkTime]; omega) fun σ3 h4 hl3 hm3 => ?_
  refine IEnds.setG (z := ((0 : ℕ) : ℤ)) (ESR.const (by first | omega_lite | omega)) (by simp only [Expr.cost,l2bkTime]; omega)
    fun σ4 h0 hl4 hm4 => ?_
  have m4 : σ4.mem = μ0 := by rw [hm4,hm3,hm2,hm1]
  have a3 : σ4.loc 3 = c.tab := by rw [hl4 3 (by first | omega_lite | omega),hl3 3 (by first | omega_lite | omega)]; exact h3
  have a4 : σ4.loc 4 = c.nj := by rw [hl4 4 (by first | omega_lite | omega)]; exact h4
  have a1 : σ4.loc 1 = c.e := by
    rw [hl4 1 (by first | omega_lite | omega),hl3 1 (by first | omega_lite | omega),hl2 1 (by first | omega_lite | omega),hl1 1 (by first | omega_lite | omega)]; exact f1
  refine IEnds.seq (20*c.nj+10) (l2bkSum_iends (P := P) (d := d) c ok h0 a3 a4 m4 subset_rfl) ?_
    (by unfold l2bkTime; simp only [Expr.cost]; omega)
  rintro σ5 r5 ⟨hr5,m5,h0',hl5⟩
  rw [hr5]
  have b1 : σ5.loc 1 = c.e := by rw [hl5 1 (by first | omega_lite | omega) (by first | omega_lite | omega)]; exact a1
  have b4 : σ5.loc 4 = c.nj := by rw [hl5 4 (by first | omega_lite | omega) (by first | omega_lite | omega)]; exact a4
  -- the layout
  refine IEnds.seq 40 (Q₁ := fun σ6 r6 => r6 = r0 ∧ σ6.mem = μ0 ∧ σ6.loc 0 = c.T ∧ σ6.loc 1 = c.e ∧
      σ6.loc 3 = c.tab ∧ σ6.loc 4 = c.nj ∧ σ6.loc 5 = c.perm ∧ σ6.loc 8 = c.rnk ∧ σ6.loc 9 = c.kt ∧
      σ6.loc 10 = c.cnt ∧ σ6.loc 11 = 0 ∧ σ6.loc 13 = 0) ?_ ?_ (by unfold l2bkTime; simp only [Expr.cost]; omega)
  · unfold l2bkLay
    refine IEnds.setG (z := ((c.rnk : ℕ) : ℤ)) (ESR.addN (ESR.addN (ESR.var b1) (ESR.const (by first | omega_lite | omega))
      (by push_cast; omega)) (ESR.var b4) (by push_cast; omega))
      (by simp only [Expr.cost,l2bkTime]; omega) fun s1 e8 sl1 sm1 => ?_
    refine IEnds.setG (z := ((c.kt : ℕ) : ℤ)) (ESR.addN (ESR.var e8) (ESR.var (by rw [sl1 0 (by first | omega_lite | omega)]; exact h0'))
      (by push_cast; omega)) (by simp only [Expr.cost,l2bkTime]; omega) fun s2 e9 sl2 sm2 => ?_
    have s0 : s2.loc 0 = c.T := by rw [sl2 0 (by first | omega_lite | omega),sl1 0 (by first | omega_lite | omega)]; exact h0'
    refine IEnds.setG (z := ((c.perm : ℕ) : ℤ)) (ESR.addN (ESR.var e9) (ESR.mulN (ESR.const (by first | omega_lite | omega))
      (ESR.var s0) (by push_cast; omega)) (by push_cast; omega))
      (by simp only [Expr.cost,l2bkTime]; omega) fun s3 e5 sl3 sm3 => ?_
    refine IEnds.setG (z := ((c.cnt : ℕ) : ℤ)) (ESR.addN (ESR.var e5) (ESR.mulN (ESR.const (by first | omega_lite | omega))
      (ESR.var (by rw [sl3 0 (by first | omega_lite | omega)]; exact s0)) (by push_cast; omega)) (by push_cast; omega))
      (by simp only [Expr.cost,l2bkTime]; omega) fun s4 e10 sl4 sm4 => ?_
    refine IEnds.setG (z := ((0 : ℕ) : ℤ)) (ESR.const (by first | omega_lite | omega)) (by simp only [Expr.cost,l2bkTime]; omega)
      fun s5 e11 sl5 sm5 => ?_
    refine IEnds.setL (z := ((0 : ℕ) : ℤ)) (ESR.const (by first | omega_lite | omega)) (by simp only [Expr.cost,l2bkTime]; omega)
      fun s6 e13 sl6 sm6 => ⟨rfl,by rw [sm6,sm5,sm4,sm3,sm2,sm1,m5,m4],?_,?_,?_,?_,?_,?_,?_,?_,?_,e13⟩
    · rw [sl6 0 (by first | omega_lite | omega),sl5 0 (by first | omega_lite | omega),sl4 0 (by first | omega_lite | omega),sl3 0 (by first | omega_lite | omega)]; exact s0
    · rw [sl6 1 (by first | omega_lite | omega),sl5 1 (by first | omega_lite | omega),sl4 1 (by first | omega_lite | omega),sl3 1 (by first | omega_lite | omega),sl2 1 (by first | omega_lite | omega),
        sl1 1 (by first | omega_lite | omega)]; exact b1
    · rw [sl6 3 (by first | omega_lite | omega),sl5 3 (by first | omega_lite | omega),sl4 3 (by first | omega_lite | omega),sl3 3 (by first | omega_lite | omega),sl2 3 (by first | omega_lite | omega),
        sl1 3 (by first | omega_lite | omega),hl5 3 (by first | omega_lite | omega) (by first | omega_lite | omega)]; exact a3
    · rw [sl6 4 (by first | omega_lite | omega),sl5 4 (by first | omega_lite | omega),sl4 4 (by first | omega_lite | omega),sl3 4 (by first | omega_lite | omega),sl2 4 (by first | omega_lite | omega),
        sl1 4 (by first | omega_lite | omega)]; exact b4
    · rw [sl6 5 (by first | omega_lite | omega),sl5 5 (by first | omega_lite | omega),sl4 5 (by first | omega_lite | omega)]; exact e5
    · rw [sl6 8 (by first | omega_lite | omega),sl5 8 (by first | omega_lite | omega),sl4 8 (by first | omega_lite | omega),sl3 8 (by first | omega_lite | omega),sl2 8 (by first | omega_lite | omega)]; exact e8
    · rw [sl6 9 (by first | omega_lite | omega),sl5 9 (by first | omega_lite | omega),sl4 9 (by first | omega_lite | omega),sl3 9 (by first | omega_lite | omega)]; exact e9
    · rw [sl6 10 (by first | omega_lite | omega),sl5 10 (by first | omega_lite | omega)]; exact e10
    · rw [sl6 11 (by first | omega_lite | omega)]; exact e11
  rintro σ6 r6 ⟨hr6,m6,c0,c1,c3,c4,c5,c8,c9,c10,c11,c13⟩
  rw [hr6]
  -- the build
  refine IEnds.seq (520*c.T+60*c.nj+10) (l2bkBuild_iends (P := P) (d := d) c ok c1 c3 c4 c8 c9 c11 c13
    (fun z _ => by rw [m6]) subset_rfl) ?_ (by unfold l2bkTime; simp only [Expr.cost]; omega)
  rintro σ7 r7 ⟨i1,i2,i3,i4,i5,i6,i7,i8,i9,i10⟩
  obtain ⟨mx,hmx⟩ : ∃ mx : ℕ, σ7.loc 11 = mx := ⟨(σ7.loc 11).toNat,(Int.toNat_of_nonneg i8).symm⟩
  have lo : ∀ y, y ≠ 6 → y ≠ 11 → y ≠ 12 → y ≠ 13 → y ≠ 14 → y ≠ 15 → y ≠ 16 → y ≠ 17 → y ≠ 18 →
      y ≠ 19 → σ7.loc y = σ6.loc y := i1
  refine (l2bkTail_iends (P := P) (d := d) c ok (base := base) g1 g2 g3 hd (mx := mx)
    (by rw [lo 0 (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega)]; exact c0)
    (by rw [lo 1 (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega)]; exact c1)
    (by rw [lo 5 (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega)]; exact c5)
    (by rw [lo 8 (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega)]; exact c8)
    (by rw [lo 9 (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega)]; exact c9)
    (by rw [lo 10 (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega)]; exact c10)
    hmx (by rw [hmx] at i9; exact_mod_cast i9) (fun j hj v hv t ht => by rw [← hmx]; exact i10 j hj v hv t ht)
    i2 i3 (fun z hz => by rw [i4 z hz,m6]) i5 i6 i7).mono (by unfold l2bkTime; simp only [Expr.cost]; omega) ?_
  rintro σ8 r8 ⟨h0'',hpost⟩
  exact ⟨h0'',hpost⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKDir` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, bank keys, dir: `frontierL2WBK_dir`

The procedure `l2bkDirBody` on the configuration read from the plan record: `cols j = |D[j].cols|`,
the column and group pointers from the table, and the key bound `K = l2bkKmax` (`0` for an empty
plan). The clock is `3000·(T+nj+K+2) ≤ 120000·(bankWork+ΣpW+1)` (`T+nj ≤ 2ΣpW`,
`K ≤ 40·bankWork`), the scratch `33T+nj+K+6 ≤ 64·poly`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- The column counts of a plan. -/
def l2bkCols {M k : ℕ} (D : List (L2WJob M k)) (j : ℕ) : ℕ :=
  if h : j < D.length then D[j].cols.length else 0

theorem l2bk_sum_cols {M k : ℕ} (D : List (L2WJob M k)) :
    ∑ j ∈ Finset.range D.length, l2bkCols D j = (D.map fun J => J.cols.length).sum := by
  induction D with
  | nil => simp
  | cons J D ih =>
    rw [List.length_cons,Finset.sum_range_succ']
    simp only [List.map_cons,List.sum_cons]
    have : ∀ j ∈ Finset.range D.length, l2bkCols (J :: D) (j+1) = l2bkCols D j := by
      intro j hj; rw [Finset.mem_range] at hj; unfold l2bkCols; simp [hj]
    rw [Finset.sum_congr rfl this,ih]
    unfold l2bkCols; simp; ring

/-- The configuration of a plan in memory. -/
def l2bkCfgOf {M k : ℕ} (D : List (L2WJob M k)) (mem : ℕ → ℤ) (r e tab K : ℕ) : L2bkCfg :=
  ⟨r,e,tab,D.length,l2bkCols D,fun j => (mem (tab+8*j+2)).toNat,fun j => (mem (tab+8*j+5)).toNat,K⟩

theorem l2bk_kw_key {M k : ℕ} {J : L2WJob M k} {μ : ℕ → ℤ} {cp gp v : ℕ} (hv : v < J.cols.length)
    (hg : Seg μ gp (l2wGroupWords J.grp))
    (hc : Seg μ (cp+3*v) [(J.cols[v].1 : ℤ),(J.cols[v].2.1 : ℤ),(J.cols[v].2.2 : ℤ)]) {t : ℕ} (ht : t < 13) :
    (if t < 10 then μ (gp+t) else μ (cp+3*v+(t-10))) = (l2wbColKey J v)[t]'(by
      unfold l2wbColKey; simp [l2wGroupWords]; omega) := by
  have hl : (l2wGroupWords J.grp).length = 10 := by simp [l2wGroupWords]
  have hk : l2wbColKey J v = l2wGroupWords J.grp ++
      [(J.cols[v].1 : ℤ),(J.cols[v].2.1 : ℤ),(J.cols[v].2.2 : ℤ)] := by
    unfold l2wbColKey; rw [List.getD_eq_getElem _ _ hv]
  simp only [hk]
  rcases (show t < 10 ∨ 10 ≤ t by omega) with h|h
  · rw [if_pos h,hg t (by omega),List.getElem_append_left]
  · rw [if_neg (by omega),hc (t-10) (by simp; omega),List.getElem_append_right (by omega)]
    simp [hl]

theorem l2bk_key_len {M k : ℕ} (J : L2WJob M k) (v : ℕ) : (l2wbColKey J v).length = 13 := by
  unfold l2wbColKey; simp [l2wGroupWords]

theorem l2bk_cols_le_size (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (D : List (L2WJob (mid x hp) (outer x hp)))
    (hOut : L2WPlanOut x hp hn source plan D) :
    (D.map fun J => J.cols.length).sum ≤ (D.map l2wbSize).sum := by
  rcases hOut with ⟨-,rfl⟩|⟨_,hW,hG⟩
  · simp
  apply List.sum_le_sum
  intro J hJ
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hJ
  have h := (hG.2.2.1 ⟨j,hj⟩).2.2.2.2
  obtain ⟨t,-,-,hi,-⟩ := l2wAction_spec
  have hi1 : 1 ≤ l2wAction.inner := by rw [hi]; exact Nat.one_le_pow _ _ (by positivity)
  unfold l2wbSize
  exact h.trans (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ hi1) _)

theorem l2bk_span_of {r : Set ℤ} {a n : ℕ} (h : ∀ t < n, ((a+t : ℕ) : ℤ) ∈ r) :
    oracleLightDenseSpan r a n := by
  intro i h0 hn
  obtain ⟨t,rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have := h t (by omega)
  push_cast at this; exact this

theorem l2bk_span_at {r : Set ℤ} {a n : ℕ} (h : oracleLightDenseSpan r a n) {t : ℕ} (ht : t < n) :
    ((a+t : ℕ) : ℤ) ∈ r := by
  have := h t (by omega) (by omega); push_cast; exact this

/-- The job facts of a plan in memory. -/
theorem l2bk_kw_of {M k : ℕ} {D : List (L2WJob M k)} {mem : ℕ → ℤ} {r e tab K : ℕ} {j : ℕ}
    (hj : j < D.length) {rp cp gp : ℕ}
    (hs8 : Seg mem (tab+8*j) [(rp : ℤ),(D[j].rows.length : ℤ),(cp : ℤ),(D[j].cols.length : ℤ),
      (D[j].depth : ℤ),(gp : ℤ),0,0])
    (hcols : ∀ b : Fin D[j].cols.length, Seg mem (cp+3*b.val)
      [(D[j].cols[b].1 : ℤ),(D[j].cols[b].2.1 : ℤ),(D[j].cols[b].2.2 : ℤ)])
    (hgrp : Seg mem gp (l2wGroupWords D[j].grp)) {v t : ℕ} (hv : v < D[j].cols.length) (ht : t < 13) :
    (l2bkCfgOf D mem r e tab K).kw mem j v t = (l2wbColKey D[j] v)[t]'(by rw [l2bk_key_len]; exact ht) := by
  have h2 : (l2bkCfgOf D mem r e tab K).cp j = cp := by
    show (mem (tab+8*j+2)).toNat = cp; rw [hs8 2 (by simp)]; simp
  have h5 : (l2bkCfgOf D mem r e tab K).gp j = gp := by
    show (mem (tab+8*j+5)).toNat = gp; rw [hs8 5 (by simp)]; simp
  unfold L2bkCfg.kw; rw [h2,h5]
  exact l2bk_kw_key hv hgrp (hcols ⟨v,hv⟩) ht

theorem l2bk_rw_of {M k : ℕ} {D : List (L2WJob M k)} {mem : ℕ → ℤ} {r e tab K : ℕ} {j : ℕ}
    (hj : j < D.length) {rp cp gp : ℕ}
    (hs8 : Seg mem (tab+8*j) [(rp : ℤ),(D[j].rows.length : ℤ),(cp : ℤ),(D[j].cols.length : ℤ),
      (D[j].depth : ℤ),(gp : ℤ),0,0])
    (hcols : ∀ b : Fin D[j].cols.length, Seg mem (cp+3*b.val)
      [(D[j].cols[b].1 : ℤ),(D[j].cols[b].2.1 : ℤ),(D[j].cols[b].2.2 : ℤ)])
    (hgrp : Seg mem gp (l2wGroupWords D[j].grp)) {v t : ℕ} (hv : v < D[j].cols.length) (ht : t < 15) :
    (l2bkCfgOf D mem r e tab K).rw mem j v t =
      (l2wbColKey D[j] v ++ [(j : ℤ),(v : ℤ)])[t]'(by simp [l2bk_key_len]; exact ht) := by
  unfold L2bkCfg.rw
  rcases (show t < 13 ∨ t = 13 ∨ t = 14 by omega) with h|rfl|rfl
  · rw [if_pos h,l2bk_kw_of hj hs8 hcols hgrp hv h,List.getElem_append_left]
  · rw [if_neg (by omega),if_pos rfl,List.getElem_append_right (by rw [l2bk_key_len])]
    simp [l2bk_key_len]
  · rw [if_neg (by omega),if_neg (by omega),List.getElem_append_right (by rw [l2bk_key_len]; omega)]
    simp [l2bk_key_len]

theorem l2bk_polyBound_six (s k : ℕ) (pars : List ℕ) : polyBound (s+6) k pars = 64*polyBound s k pars := by
  unfold polyBound; rw [pow_add]; ring

theorem frontierL2WBK_dir_done : type_of% @frontierL2WBK_dir := by
  intro ps
  obtain ⟨s1,k1,hcells⟩ := frontierL2WB_cells_done ps.pairC
  obtain ⟨s2,k2,hKp⟩ := l2bk_kmax_poly ps.pairC
  refine ⟨{
      lib := l2bkDirLib, entry := 0, C := 120000, depth := 2,
      scratch := fun pars => polyBound (s1+s2+6) (k1+k2) pars,
      scratch_poly := ⟨s1+s2+6,k1+k2,fun _ => le_rfl⟩,
      word := fun _ => 100, word_poly := ⟨7,0,fun pars => by unfold polyBound; simp⟩, spec := ?_ }⟩
  intro base P hlib lim d x _ hp hn source plan mem live lay B r fr e D hG hOut hAt hfe hd hsp hW hw
  try simp only at hd hsp hw ⊢
  set pars := foldedScratchOracleTask.pars x with hpars
  set PB := polyBound (s1+s2) (k1+k2) pars with hPB
  have hsc : polyBound (s1+s2+6) (k1+k2) pars = 64*PB := l2bk_polyBound_six _ _ _
  rw [hsc] at hsp ⊢
  have hP1 : polyBound s1 k1 pars ≤ PB := polyBound_mono (by omega) (by omega) _
  have hP2 : polyBound s2 k2 pars ≤ PB := polyBound_mono (by omega) (by omega) _
  have hPB1 : 1 ≤ PB := one_le_polyBound _ _ _
  have hc := hcells x hp hn source plan D hG hOut
  rw [← hpars] at hc
  have hcs := l2bk_cols_le_size x hp hn source plan D hOut
  have hsum := l2bk_sum_cols D
  obtain ⟨tab,hseg,hspan,hrt,htf,htspan,hjobs⟩ := hAt
  set K := if D = [] then 0 else l2bkKmax x hp plan with hKdef
  have hKP : K ≤ PB := by
    rw [hKdef]; split_ifs
    · exact Nat.zero_le _
    · exact (hKp x hp plan hG).trans hP2
  set c := l2bkCfgOf D mem r e tab K with hcdef
  have ce : c.e = e := rfl
  have cT : c.T = (D.map fun J => J.cols.length).sum := hsum
  have cnj : c.nj = D.length := rfl
  have ctop : c.top = e+33*c.T+c.nj+K+6 := by
    unfold L2bkCfg.top L2bkCfg.cnt L2bkCfg.perm L2bkCfg.kt L2bkCfg.rnk; rw [hcdef]; unfold l2bkCfgOf; simp only; ring
  have hroom : c.top ≤ lim.space := by rw [ctop,cT,cnj]; omega
  have hsegr : ∀ i (h : i < 5), mem (r+i) = [(fr : ℤ),(tab : ℤ),(D.length : ℤ),(lay : ℤ),(B : ℤ)][i] :=
    fun i h => hseg i (by simpa using h)
  have hlen0 : D ≠ [] → 0 < D.length := fun h => List.length_pos_iff.mpr h
  -- the key words
  have hword : ∀ j < c.nj, ∀ v < c.cols j, ∀ t < 13, 0 ≤ c.kw mem j v t ∧ c.kw mem j v t ≤ c.K := by
    intro j hj v hv t ht
    change j < D.length at hj
    have hD : D ≠ [] := fun h => by subst h; simp at hj
    have hv' : v < D[j].cols.length := by
      have : c.cols j = D[j].cols.length := by show l2bkCols D j = _; exact dif_pos hj
      omega
    obtain ⟨rp,cp,gp,hs8,-,hcols,hgrp,-⟩ := hjobs ⟨j,hj⟩
    rw [l2bk_kw_of hj hs8 hcols hgrp hv' ht]
    rcases hOut with ⟨-,h⟩|⟨_,hW',hG'⟩
    · exact absurd h hD
    obtain ⟨h0,h1⟩ := l2bk_key_lt hW' D hG' ⟨j,hj⟩ v hv' _ (List.getElem_mem _)
    refine ⟨h0,?_⟩
    have : c.K = l2bkKmax x hp plan := by show K = _; rw [hKdef,if_neg hD]
    rw [this]; exact h1.le
  have ok : c.Ok lim mem live := by
    refine ⟨hW,hroom,by simpa using hw,?_,?_,?_,?_,?_,fun j hj => ?_,fun j hj t ht => ?_,
      fun j hj v hv u hu => ?_,hword⟩
    · show mem (r+1) = (tab : ℤ); have := hsegr 1 (by omega); simpa using this
    · show mem (r+2) = ((D.length : ℕ) : ℤ); have := hsegr 2 (by omega); simpa using this
    · show ((r+1 : ℕ) : ℤ) ∈ live; exact l2bk_span_at (n := 5) hspan (by norm_num)
    · show ((r+2 : ℕ) : ℤ) ∈ live; exact l2bk_span_at (n := 5) hspan (by norm_num)
    · show r+3 ≤ e; omega
    · change j < D.length at hj
      change mem (tab+8*j+2) = ((mem (tab+8*j+2)).toNat : ℤ) ∧ mem (tab+8*j+3) = (l2bkCols D j : ℤ) ∧
        mem (tab+8*j+5) = ((mem (tab+8*j+5)).toNat : ℤ) ∧ ((tab+8*j+2 : ℕ) : ℤ) ∈ live ∧
        ((tab+8*j+3 : ℕ) : ℤ) ∈ live ∧ ((tab+8*j+5 : ℕ) : ℤ) ∈ live ∧ tab+8*j+8 ≤ e
      obtain ⟨rp,cp,gp,hs8,-,hcols,hgrp,-,hcpf,hgpf,-,hcps,hgps⟩ := hjobs ⟨j,hj⟩
      have hj : j < D.length := hj
      have hc : c.cols j = D[j].cols.length := by show l2bkCols D j = _; exact dif_pos hj
      have e2 := hs8 2 (by simp)
      have e3 := hs8 3 (by simp)
      have e5 := hs8 5 (by simp)
      simp only [List.getElem_cons_succ,List.getElem_cons_zero] at e2 e3 e5
      have hj8 : 8*j+8 ≤ 8*D.length := by omega
      refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
      · rw [e2]; simp
      · rw [show l2bkCols D j = D[j].cols.length from hc]; exact e3
      · rw [e5]; simp
      · have := l2bk_span_at htspan (show 8*j+2 < 8*D.length by omega); rwa [← Nat.add_assoc] at this
      · have := l2bk_span_at htspan (show 8*j+3 < 8*D.length by omega); rwa [← Nat.add_assoc] at this
      · have := l2bk_span_at htspan (show 8*j+5 < 8*D.length by omega); rwa [← Nat.add_assoc] at this
      · show tab+8*j+8 ≤ e; omega
    · change j < D.length at hj
      obtain ⟨rp,cp,gp,hs8,-,hcols,hgrp,-,hcpf,hgpf,-,hcps,hgps⟩ := hjobs ⟨j,hj⟩
      have e5 := hs8 5 (by simp)
      simp only [List.getElem_cons_succ,List.getElem_cons_zero] at e5
      have h5 : c.gp j = gp := by show (mem (tab+8*j+5)).toNat = gp; rw [e5]; simp
      rw [h5]
      exact ⟨l2bk_span_at hgps ht,by rw [ce]; omega⟩
    · obtain ⟨rp,cp,gp,hs8,-,hcols,hgrp,-,hcpf,hgpf,-,hcps,hgps⟩ := hjobs ⟨j,hj⟩
      have hj : j < D.length := hj
      have hc : c.cols j = D[j].cols.length := by show l2bkCols D j = _; exact dif_pos hj
      have e2 := hs8 2 (by simp)
      simp only [List.getElem_cons_succ,List.getElem_cons_zero] at e2
      have h2 : c.cp j = cp := by show (mem (tab+8*j+2)).toNat = cp; rw [e2]; simp
      rw [h2]
      have := l2bk_span_at hcps (show 3*v+u < 3*D[j].cols.length by rw [← hc]; omega)
      refine ⟨by rwa [← Nat.add_assoc] at this,?_⟩
      have : 3*v+u < 3*D[j].cols.length := by rw [← hc]; omega
      have hcpf' : cp+3*D[j].cols.length ≤ fr := hcpf
      rw [ce]; omega
  have hI := l2bkDir_imeets (P := P) (d := d) c ok hlib (by omega)
  -- the work
  have hTn : c.T+c.nj ≤ 2*(D.map l2wPanelWork).sum := by rw [cT,cnj]; have := l2bk_sum_le D; omega
  have hKw : K ≤ 40*l2wBankWork x hp plan := by
    rw [hKdef]; split_ifs with hD
    · exact Nat.zero_le _
    · rcases hOut with ⟨-,h⟩|⟨_,hW',hG'⟩
      · exact absurd h hD
      have hl := hlen0 hD
      have hr0 := (hG'.2.2.1 ⟨0,hl⟩).2.1
      have hc0 := (hG'.2.2.1 ⟨0,hl⟩).2.2.2.1
      obtain ⟨ρ,-⟩ := hG'.2.1 ⟨⟨0,hl⟩,(⟨0,hr0⟩,⟨0,hc0⟩)⟩
      exact l2bk_kmax_le_work ρ
  have hscr : c.T+9*c.nj ≤ PB := by
    rw [cT,cnj]; omega
  rw [Nat.add_zero]
  refine hI.mono (by unfold l2bkTime; have : c.K = K := rfl; rw [this]; omega) ?_
  rintro ret μ' r' ⟨hret,nb,m,hnb,hmT,hS,hl4,hr0,hfr,hrk,hdkl,hent,hded,hrank⟩
  have hcK : c.K = K := rfl
  have hce : c.e = e := rfl
  have hkt : c.e+4+c.nj+c.T = c.kt := rfl
  have hcnt : c.cnt = c.kt+15*c.T+2*c.T := by unfold L2bkCfg.cnt L2bkCfg.perm; ring
  refine ⟨e,c.cnt+nb+1+15*m,hret,?_,hr0,hfr,⟨m,c.cnt+nb+1,e+4,hS,l2bk_span_of hl4,le_rfl,by omega,by omega,
    le_rfl,l2bk_span_of hdkl,by omega,by omega,l2bk_span_of fun t ht => (hrk t ht).2,?_,?_,?_⟩,?_⟩
  · rw [ctop] at hroom; omega
  · intro i hi
    obtain ⟨j,hj,v,hv,hw⟩ := hent i hi
    have hj : j < D.length := hj
    have hc : c.cols j = D[j].cols.length := by show l2bkCols D j = _; exact dif_pos hj
    obtain ⟨rp,cp,gp,hs8,-,hcols,hgrp,-⟩ := hjobs ⟨j,hj⟩
    refine ⟨⟨j,hj⟩,v,(by rw [hc] at hv; exact hv),fun t ht => ?_⟩
    simp only [List.length_append,l2bk_key_len,List.length_cons,List.length_nil] at ht
    rw [hw t ht,l2bk_rw_of hj hs8 hcols hgrp (by rw [← hc]; exact hv) ht]
    rfl
  · intro i hi i' hi' jw jw' vw vw' h1 h2 hk
    apply hded i hi i' hi'
    intro t ht
    have a1 := h1 t (by simp [l2bk_key_len]; omega)
    have a2 := h2 t (by simp [l2bk_key_len]; omega)
    rw [a1,a2,List.getElem_append_left (by rw [l2bk_key_len]; exact ht),
      List.getElem_append_left (by rw [l2bk_key_len]; exact ht)]
    simp only [hk]
  · rintro ⟨j,hj⟩
    simp only [Fin.getElem_fin]
    have hj' : j < c.nj := hj
    have hc : c.cols j = D[j].cols.length := by show l2bkCols D j = _; exact dif_pos hj
    obtain ⟨rp,cp,gp,hs8,-,hcols,hgrp,-⟩ := hjobs ⟨j,hj⟩
    have hS1 : c.S (j+1) ≤ c.T := c.S_mono (by omega)
    have hS2 := c.S_succ j
    have hrkt : c.rnk+c.T = c.kt := rfl
    have hrn : c.rnk = c.e+4+c.nj := rfl
    refine ⟨c.rnk+c.S j,(hrk j hj').1,by omega,by omega,
      l2bk_span_of fun v hv => ?_,fun v hv => ?_⟩
    · obtain ⟨i,hi,-,hl,-⟩ := hrank j hj' v (by rw [hc]; exact hv); exact hl
    · obtain ⟨i,hi,hv',-,hw⟩ := hrank j hj' v (by rw [hc]; exact hv)
      refine ⟨i,hi,hv',fun jw vw hseg' => ?_⟩
      apply List.ext_getElem (by rw [l2bk_key_len,l2bk_key_len])
      intro t h1 h2
      rw [l2bk_key_len] at h1
      have := hseg' t (by simp [l2bk_key_len]; omega)
      rw [List.getElem_append_left (by rw [l2bk_key_len]; exact h1)] at this
      rw [← this,hw t h1,l2bk_kw_of hj hs8 hcols hgrp hv h1]
  · rw [cT,cnj] at hscr; omega

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierL2WBK_dir_done

end

/-! ### merged from `FrontierL2_Build_IJobsGrid` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 index stage, jobs: the items read from the bucket and class tables satisfy `L2WIGrid`

The jobs body walks `rem ≤ M/2`, rounds `τ = start+k·(opp+2·side) < 4k`, bucket `b < nb`, `run < runs`
and emits an item when the class list of `(side, opp, rem)` is nonempty. The rows
of the item are the slice `π[off b, off (b+1))` of the bucket permutation. `l2wjItems` is this
list as a function of the memory; `l2wjItems_grid` proves `L2WIGrid` from `L2WBucketsAt` and
`L2WColsAt`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! ## The items as a function of the memory -/

/-- A memory word as a natural number. -/
def l2wjW (mem : ℕ → ℤ) (z : ℕ) : ℕ := (mem z).toNat

/-- The side of round `τ = start+k·u` (`u = opp+2·side`). -/
def l2wjSideOf (k τ : ℕ) : Bool := decide (2 ≤ τ/k)

/-- The opposite axis of round `τ`. -/
def l2wjOppOf (k τ : ℕ) : Bool := decide (τ/k%2 = 1)

/-- The rows of bucket `b` of round `τ`: `π[off b, off (b+1))` (header `[πp, nb, op]` at `bt+3τ`). -/
def l2wjRows (mem : ℕ → ℤ) (bt τ b : ℕ) : List ℕ :=
  (List.range (l2wjW mem (l2wjW mem (bt+3*τ+2)+(b+1)) - l2wjW mem (l2wjW mem (bt+3*τ+2)+b))).map
    fun i => l2wjW mem (l2wjW mem (bt+3*τ)+(l2wjW mem (l2wjW mem (bt+3*τ+2)+b)+i))

/-- The length of the class list `(u, rem)`: the word `ct+2κ+1`, `κ = rem+(Mh+1)·u`. -/
def l2wjClen (mem : ℕ → ℤ) (ct Mh rem u : ℕ) : ℕ :=
  l2wjW mem (ct+2*(rem+(Mh+1)*u)+1)

/-- The items of `(rem, τ)`: none if the class list is empty, else bucket by bucket, run by run. -/
def l2wjItemsAt (mem : ℕ → ℤ) (bt ct k runs Mh rem τ : ℕ) : List L2WIItem :=
  if l2wjClen mem ct Mh rem (τ/k) = 0 then [] else
    (List.range (l2wjW mem (bt+3*τ+1))).flatMap fun b =>
      (List.range runs).map fun run =>
        ⟨l2wjSideOf k τ,l2wjOppOf k τ,τ%k,run,rem,l2wjRows mem bt τ b⟩

/-- All items: `rem ≤ Mh`, then `τ < 4k`. -/
def l2wjItems (mem : ℕ → ℤ) (bt ct k runs Mh : ℕ) : List L2WIItem :=
  (List.range (Mh+1)).flatMap fun rem => (List.range (4*k)).flatMap fun τ =>
    l2wjItemsAt mem bt ct k runs Mh rem τ

/-! ## Decoding the rounds -/

theorem l2wj_tau_enc {k τ : ℕ} (hτ : τ < 4*k) :
    l2wTau k (l2wjSideOf k τ) (l2wjOppOf k τ) (τ%k) = τ ∧
      (if l2wjOppOf k τ then 1 else 0)+2*(if l2wjSideOf k τ then 1 else 0) = τ/k := by
  have hk : 0 < k := by omega
  have hu : τ/k < 4 := (Nat.div_lt_iff_lt_mul hk).mpr (by omega)
  have e : (if l2wjOppOf k τ then 1 else 0)+2*(if l2wjSideOf k τ then 1 else 0) = τ/k := by
    unfold l2wjOppOf l2wjSideOf
    interval_cases (τ/k) <;> simp
  refine ⟨?_,e⟩
  unfold l2wTau
  rw [e]
  exact Nat.mod_add_div τ k

theorem l2wj_tau_dec {k : ℕ} (side opp : Bool) {start : ℕ} (hs : start < k) :
    l2wTau k side opp start < 4*k ∧
      l2wTau k side opp start/k = (if opp then 1 else 0)+2*(if side then 1 else 0) ∧
      l2wTau k side opp start%k = start ∧ l2wjSideOf k (l2wTau k side opp start) = side ∧
      l2wjOppOf k (l2wTau k side opp start) = opp := by
  have hk : 0 < k := by omega
  have hd : l2wTau k side opp start/k = (if opp then 1 else 0)+2*(if side then 1 else 0) := by
    unfold l2wTau
    rw [Nat.add_mul_div_left _ _ hk,Nat.div_eq_of_lt hs,zero_add]
  refine ⟨?_,hd,?_,?_,?_⟩
  · unfold l2wTau
    have : (if opp then 1 else 0)+2*(if side then 1 else 0) ≤ 3 := by
      cases side <;> cases opp <;> simp
    nlinarith
  · unfold l2wTau
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hs]
  · unfold l2wjSideOf; rw [hd]; cases side <;> cases opp <;> simp
  · unfold l2wjOppOf; rw [hd]; cases side <;> cases opp <;> simp

/-! ## Pure facts of the buckets -/

section Pure

variable {N nb : ℕ} {π off : ℕ → ℕ}

theorem l2wj_off_mono (oinc : ∀ b < nb, off b < off (b+1)) {b b' : ℕ} (h : b ≤ b')
    (h' : b' ≤ nb) : off b ≤ off b' := by
  induction b' with
  | zero => obtain rfl : b = 0 := by omega
            exact le_rfl
  | succ b' ih =>
    rcases Nat.lt_or_ge b (b'+1) with hb|hb
    · exact (ih (by omega) (by omega)).trans (oinc b' (by omega)).le
    · obtain rfl : b = b'+1 := by omega
      exact le_rfl

theorem l2wj_bucket_of (o0 : off 0 = 0) (oN : off nb = N)
    (oinc : ∀ b < nb, off b < off (b+1)) {i : ℕ} (hi : i < N) :
    ∃ b < nb, off b ≤ i ∧ i < off (b+1) := by
  have hex : ∃ b, b < nb ∧ i < off (b+1) := by
    have hnb : 0 < nb := by
      rcases Nat.eq_zero_or_pos nb with h|h
      · subst h; omega
      · exact h
    exact ⟨nb-1,by omega,by rw [show nb-1+1 = nb by omega,oN]; exact hi⟩
  classical
  set b := Nat.find hex with hb
  obtain ⟨h1,h2⟩ := Nat.find_spec hex
  refine ⟨b,h1,?_,h2⟩
  rcases Nat.eq_zero_or_pos b with h0|h0
  · rw [h0,o0]; exact Nat.zero_le _
  · have := Nat.find_min hex (show b-1 < b by omega)
    simp only [not_and,not_lt] at this
    have e := this (by omega)
    rwa [show b-1+1 = b by omega] at e

theorem l2wj_surj (hπ : ∀ i < N, π i < N) (hinj : ∀ i < N, ∀ j < N, π i = π j → i = j)
    {q : ℕ} (hq : q < N) : ∃ i < N, π i = q := by
  classical
  have hsub : (Finset.range N).image π ⊆ Finset.range N := by
    intro y hy
    simp only [Finset.mem_image,Finset.mem_range] at hy
    obtain ⟨i,hi,rfl⟩ := hy
    exact Finset.mem_range.mpr (hπ i hi)
  have hcard : (Finset.range N).card ≤ ((Finset.range N).image π).card := by
    rw [Finset.card_image_of_injOn]
    intro i hi j hj h
    exact hinj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) h
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have : q ∈ (Finset.range N).image π := by rw [heq]; exact Finset.mem_range.mpr hq
  simp only [Finset.mem_image,Finset.mem_range] at this
  exact this

/-- The slice of bucket `b`. -/
def l2wjSlice (π off : ℕ → ℕ) (b : ℕ) : List ℕ :=
  (List.range (off (b+1)-off b)).map fun i => π (off b+i)

theorem l2wjSlice_ne_nil (oinc : ∀ b < nb, off b < off (b+1)) {b : ℕ} (hb : b < nb) :
    l2wjSlice π off b ≠ [] := by
  have := oinc b hb
  simp only [l2wjSlice,ne_eq,List.map_eq_nil_iff,List.range_eq_nil]; omega

theorem l2wjSlice_head (oinc : ∀ b < nb, off b < off (b+1)) {b : ℕ} (hb : b < nb) :
    (l2wjSlice π off b).headD 0 = π (off b) := by
  have := oinc b hb
  obtain ⟨m,hm⟩ : ∃ m, off (b+1)-off b = m+1 := ⟨off (b+1)-off b-1,by omega⟩
  simp [l2wjSlice,hm,List.range_succ_eq_map]

theorem l2wjSlice_nodup (oN : off nb = N) (oinc : ∀ b < nb, off b < off (b+1))
    (hinj : ∀ i < N, ∀ j < N, π i = π j → i = j) {b : ℕ} (hb : b < nb) :
    (l2wjSlice π off b).Nodup := by
  have hle := l2wj_off_mono oinc (show b+1 ≤ nb by omega) le_rfl
  rw [oN] at hle
  refine List.Nodup.map_on ?_ List.nodup_range
  intro i hi j hj h
  simp only [List.mem_range] at hi hj
  have := hinj _ (by omega) _ (by omega) h
  omega

variable {S : Type*}

theorem l2wjSlice_mem (sig : ℕ → S) (hπ : ∀ i < N, π i < N)
    (hinj : ∀ i < N, ∀ j < N, π i = π j → i = j) (o0 : off 0 = 0) (oN : off nb = N)
    (oinc : ∀ b < nb, off b < off (b+1))
    (oc : ∀ b < nb, ∀ i, off b ≤ i → i < off (b+1) → sig (π i) = sig (π (off b)))
    (od : ∀ b < nb, ∀ b' < nb, b ≠ b' → sig (π (off b)) ≠ sig (π (off b')))
    {b : ℕ} (hb : b < nb) (q : ℕ) :
    q ∈ l2wjSlice π off b ↔ q < N ∧ sig q = sig (π (off b)) := by
  have hle := l2wj_off_mono oinc (show b+1 ≤ nb by omega) le_rfl
  rw [oN] at hle
  constructor
  · intro h
    simp only [l2wjSlice,List.mem_map,List.mem_range] at h
    obtain ⟨i,hi,rfl⟩ := h
    exact ⟨hπ _ (by omega),oc b hb _ (by omega) (by omega)⟩
  · rintro ⟨hq,hs⟩
    obtain ⟨i,hi,rfl⟩ := l2wj_surj hπ hinj hq
    obtain ⟨b',hb',h1,h2⟩ := l2wj_bucket_of o0 oN oinc hi
    have e := oc b' hb' i h1 h2
    have hbb : b' = b := by
      by_contra hne
      exact od b' hb' b hb hne (e.symm.trans hs)
    subst hbb
    simp only [l2wjSlice,List.mem_map,List.mem_range]
    exact ⟨i-off b',by omega,by rw [show off b'+(i-off b') = i by omega]⟩

end Pure

/-! ## A tagged `flatMap` is duplicate-free -/

theorem l2wj_nodup_flatMap {α β γ : Type*} {l : List α} {f : α → List β} (tag : β → γ) (t : α → γ)
    (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup) (ht : ∀ a ∈ l, ∀ y ∈ f a, tag y = t a)
    (hinj : ∀ a ∈ l, ∀ a' ∈ l, t a = t a' → a = a') : (l.flatMap f).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨hf,?_⟩
  refine (List.Pairwise.imp_of_mem ?_ (List.nodup_iff_pairwise_ne.mp hl))
  intro a a' ha ha' hne y hy hy'
  exact hne (hinj a ha a' ha' ((ht a ha y hy).symm.trans (ht a' ha' y hy')))

/-! ## The grid -/

section Grid

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp}

theorem l2wColsOf_rem_le {side opp : Bool} {rem : ℕ} (h : l2wColsOf x hp plan side opp rem ≠ []) :
    rem ≤ mid x hp/2 := by
  obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ h
  simp only [l2wColsOf,List.mem_flatMap,List.mem_filter,List.mem_range,Bool.and_eq_true,
    beq_iff_eq] at hy
  obtain ⟨-,-,c,⟨-,-,hc⟩,-⟩ := hy
  rw [← hc]
  unfold l2wRemOf
  split_ifs <;> omega

/-- The bucket data of round `τ` read through the memory. -/
theorem l2wj_bucket {mem : ℕ → ℤ} {live : Set ℤ} {bt top : ℕ}
    (hB : L2WBucketsAt x hp hn source mem live bt top) {τ : ℕ} (hτ : τ < 4*outer x hp) :
    ∃ (nb : ℕ) (π off : ℕ → ℕ),
      l2wjW mem (bt+3*τ+1) = nb ∧
      (∀ b < nb, l2wjRows mem bt τ b = l2wjSlice π off b) ∧
      (∀ i < x.n*x.n, π i < x.n*x.n) ∧
      (∀ i < x.n*x.n, ∀ j < x.n*x.n, π i = π j → i = j) ∧
      off 0 = 0 ∧ off nb = x.n*x.n ∧ (∀ b < nb, off b < off (b+1)) ∧
      (∀ b < nb, ∀ i, off b ≤ i → i < off (b+1) →
        l2wPairSig x hp hn source (π i) (l2wjSideOf (outer x hp) τ) (l2wjOppOf (outer x hp) τ)
            (τ%outer x hp) =
          l2wPairSig x hp hn source (π (off b)) (l2wjSideOf (outer x hp) τ)
            (l2wjOppOf (outer x hp) τ) (τ%outer x hp)) ∧
      (∀ b < nb, ∀ b' < nb, b ≠ b' →
        l2wPairSig x hp hn source (π (off b)) (l2wjSideOf (outer x hp) τ) (l2wjOppOf (outer x hp) τ)
            (τ%outer x hp) ≠
          l2wPairSig x hp hn source (π (off b')) (l2wjSideOf (outer x hp) τ)
            (l2wjOppOf (outer x hp) τ) (τ%outer x hp)) := by
  obtain ⟨-,-,hB⟩ := hB
  have hk : 0 < outer x hp := by omega
  obtain ⟨πp,nb,op,π,off,hseg,hπ,hinj,hoff,o0,oN,oinc,oc,od,-⟩ :=
    hB (l2wjSideOf (outer x hp) τ) (l2wjOppOf (outer x hp) τ) (τ%outer x hp) (Nat.mod_lt _ hk)
  rw [(l2wj_tau_enc hτ).1] at hseg
  have s0 : mem (bt+3*τ) = πp := by simpa using hseg 0 (by simp)
  have s1 : mem (bt+3*τ+1) = nb := by simpa using hseg 1 (by simp)
  have s2 : mem (bt+3*τ+2) = op := by simpa using hseg 2 (by simp)
  have hle : ∀ b ≤ nb, off b ≤ x.n*x.n := fun b hb => by
    rw [← oN]; exact l2wj_off_mono oinc hb le_rfl
  refine ⟨nb,π,off,by simp [l2wjW,s1],fun b hb => ?_,fun i hi => (hπ i hi).2,hinj,o0,oN,oinc,
    oc,od⟩
  have hb1 := hle (b+1) (by omega)
  have ob : l2wjW mem (op+b) = off b := by simp [l2wjW,hoff b (by omega)]
  have ob1 : l2wjW mem (op+(b+1)) = off (b+1) := by simp [l2wjW,hoff (b+1) (by omega)]
  have e2 : l2wjW mem (bt+3*τ+2) = op := by simp [l2wjW,s2]
  have e0 : l2wjW mem (bt+3*τ) = πp := by simp [l2wjW,s0]
  unfold l2wjRows l2wjSlice
  rw [e2,e0,ob,ob1]
  refine List.map_congr_left fun i hi => ?_
  simp only [List.mem_range] at hi
  have := oinc b hb
  simp [l2wjW,(hπ (off b+i) (by omega)).1]

/-- The class lengths read through the memory. -/
theorem l2wj_clen {mem : ℕ → ℤ} {live : Set ℤ} {ct top : ℕ}
    (hC : L2WColsAt x hp plan mem live ct top) {τ : ℕ} (hτ : τ < 4*outer x hp) {rem : ℕ}
    (hr : rem ≤ mid x hp/2) :
    l2wjClen mem ct (mid x hp/2) rem (τ/outer x hp) =
      (l2wColsOf x hp plan (l2wjSideOf (outer x hp) τ) (l2wjOppOf (outer x hp) τ) rem).length := by
  obtain ⟨-,-,hC⟩ := hC
  obtain ⟨cp,hseg,-⟩ := hC (l2wjSideOf (outer x hp) τ) (l2wjOppOf (outer x hp) τ) rem hr
  have := hseg 1 (by simp)
  simp only [l2wjClen,l2wjW]
  simp only [l2wKappa,(l2wj_tau_enc hτ).2] at this
  rw [this]; simp

theorem l2wjItems_mem {mem : ℕ → ℤ} {bt ct k runs Mh : ℕ} {it : L2WIItem} :
    it ∈ l2wjItems mem bt ct k runs Mh ↔
      ∃ (rem τ b run : ℕ), rem ≤ Mh ∧ τ < 4*k ∧ l2wjClen mem ct Mh rem (τ/k) ≠ 0 ∧
        b < l2wjW mem (bt+3*τ+1) ∧ run < runs ∧
        it = ⟨l2wjSideOf k τ,l2wjOppOf k τ,τ%k,run,rem,l2wjRows mem bt τ b⟩ := by
  simp only [l2wjItems,l2wjItemsAt,List.mem_flatMap,List.mem_range]
  constructor
  · rintro ⟨rem,hrem,τ,hτ,h⟩
    split_ifs at h with hc
    · simp at h
    · simp only [List.mem_flatMap,List.mem_map,List.mem_range] at h
      obtain ⟨b,hb,run,hrun,rfl⟩ := h
      exact ⟨rem,τ,b,run,by omega,hτ,hc,hb,hrun,rfl⟩
  · rintro ⟨rem,τ,b,run,hrem,hτ,hc,hb,hrun,rfl⟩
    refine ⟨rem,by omega,τ,hτ,?_⟩
    rw [if_neg hc]
    simp only [List.mem_flatMap,List.mem_map,List.mem_range]
    exact ⟨b,hb,run,hrun,rfl⟩

set_option maxHeartbeats 4000000 in
/-- The items of the jobs body form a grid. -/
theorem l2wjItems_grid {mem : ℕ → ℤ} {live : Set ℤ} {bt ct top : ℕ}
    (hB : L2WBucketsAt x hp hn source mem live bt top) (hC : L2WColsAt x hp plan mem live ct top) :
    L2WIGrid x hp hn source plan
      (l2wjItems mem bt ct (outer x hp) (runs x hp) (mid x hp/2)) := by
  set k := outer x hp
  refine ⟨fun it hit => ?_,?_,?_⟩
  · -- one item
    obtain ⟨rem,τ,b,run,hrem,hτ,hc,hb,hrun,rfl⟩ := l2wjItems_mem.mp hit
    obtain ⟨nb,π,off,hnb,hrows,hπ,hinj,o0,oN,oinc,oc,od⟩ :=
      l2wj_bucket (hn := hn) (source := source) hB hτ
    rw [hnb] at hb
    rw [l2wj_clen hC hτ hrem] at hc
    rw [hrows b hb]
    refine ⟨Nat.mod_lt _ (by omega),hrun,l2wjSlice_ne_nil oinc hb,
      l2wjSlice_nodup oN oinc hinj hb,fun h => hc (by rw [h]; rfl),fun q => ?_⟩
    rw [l2wjSlice_head oinc hb]
    exact l2wjSlice_mem (fun q => l2wPairSig x hp hn source q (l2wjSideOf k τ) (l2wjOppOf k τ)
      (τ%k)) hπ hinj o0 oN oinc oc od hb q
  · -- distinct identities
    unfold l2wjItems
    rw [List.map_flatMap]
    refine l2wj_nodup_flatMap (fun y => y.2.2.2.2.1) id List.nodup_range ?_ ?_
      (fun a _ a' _ h => h)
    rotate_left
    · intro rem _ y hy
      obtain ⟨it,hit,rfl⟩ := List.mem_map.mp hy
      simp only [List.mem_flatMap,List.mem_range] at hit
      obtain ⟨τ,-,hit⟩ := hit
      unfold l2wjItemsAt at hit
      split_ifs at hit
      · simp at hit
      · simp only [List.mem_flatMap,List.mem_map,List.mem_range] at hit
        obtain ⟨_,_,_,_,rfl⟩ := hit
        rfl
    intro rem hrem
    rw [List.map_flatMap]
    refine l2wj_nodup_flatMap (fun y => (y.1,y.2.1,y.2.2.1))
      (fun τ => (l2wjSideOf k τ,l2wjOppOf k τ,τ%k)) List.nodup_range ?_ ?_ ?_
    rotate_left
    · intro τ _ y hy
      obtain ⟨it,hit,rfl⟩ := List.mem_map.mp hy
      unfold l2wjItemsAt at hit
      split_ifs at hit
      · simp at hit
      · simp only [List.mem_flatMap,List.mem_map,List.mem_range] at hit
        obtain ⟨_,_,_,_,rfl⟩ := hit
        rfl
    · intro τ hτ τ' hτ' h
      have h1 := (l2wj_tau_enc (List.mem_range.mp hτ)).1
      have h2 := (l2wj_tau_enc (List.mem_range.mp hτ')).1
      simp only [Prod.mk.injEq] at h
      rw [← h1,← h2,h.1,h.2.1,h.2.2]
    intro τ hτ
    have hτ' : τ < 4*k := List.mem_range.mp hτ
    unfold l2wjItemsAt
    split_ifs with hc
    · simp
    obtain ⟨nb,π,off,hnb,hrows,hπ,hinj,o0,oN,oinc,oc,od⟩ :=
      l2wj_bucket (hn := hn) (source := source) hB hτ'
    rw [hnb,List.map_flatMap]
    refine l2wj_nodup_flatMap (fun y => y.2.2.2.2.2)
      (fun b => l2wPairSig x hp hn source (π (off b)) (l2wjSideOf k τ) (l2wjOppOf k τ) (τ%k))
      List.nodup_range ?_ ?_ ?_
    rotate_left
    · intro b hb y hy
      have hb' := List.mem_range.mp hb
      obtain ⟨it,hit,rfl⟩ := List.mem_map.mp hy
      simp only [List.mem_map,List.mem_range] at hit
      obtain ⟨_,_,rfl⟩ := hit
      simp only [l2wIKey]
      rw [hrows b hb',l2wjSlice_head oinc hb']
    · intro b hb b' hb' h
      by_contra hne
      exact od b (List.mem_range.mp hb) b' (List.mem_range.mp hb') hne h
    intro b _
    rw [List.map_map]
    refine List.Nodup.map_on ?_ List.nodup_range
    intro a _ a' _ h
    simp only [Function.comp,l2wIKey,Prod.mk.injEq] at h
    exact h.2.2.2.1
  · -- coverage
    intro side opp start run rem q hs hrun hq hcols
    have hrem := l2wColsOf_rem_le hcols
    obtain ⟨hτ,hu,hst,hsd,hop⟩ := l2wj_tau_dec (k := k) side opp hs
    set τ := l2wTau k side opp start
    obtain ⟨nb,π,off,hnb,hrows,hπ,hinj,o0,oN,oinc,oc,od⟩ :=
      l2wj_bucket (hn := hn) (source := source) hB hτ
    obtain ⟨i,hi,rfl⟩ := l2wj_surj hπ hinj hq
    obtain ⟨b,hb,h1,h2⟩ := l2wj_bucket_of o0 oN oinc hi
    refine ⟨⟨l2wjSideOf k τ,l2wjOppOf k τ,τ%k,run,rem,l2wjRows mem bt τ b⟩,
      l2wjItems_mem.mpr ⟨rem,τ,b,run,hrem,hτ,?_,by rw [hnb]; exact hb,hrun,rfl⟩,
      hsd,hop,hst,rfl,rfl,?_⟩
    · rw [l2wj_clen hC hτ hrem,hsd,hop]
      intro h; exact hcols (List.eq_nil_of_length_eq_zero h)
    · show π i ∈ l2wjRows mem bt τ b
      rw [hrows b hb]
      simp only [l2wjSlice,List.mem_map,List.mem_range]
      exact ⟨i-off b,by omega,by rw [show off b+(i-off b) = i by omega]⟩

end Grid

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_IJobsCode` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 index stage, jobs: code

The body `l2wjBody b` runs from `[0,r,fr]` (record `[fr,srt,xi,lay,B,pt,ct,bt]` at `r`).

* prelude: `lay`, `stop = M(lay+10)`, `n = M(stop)`, `N = n²`, `pt`, `ct`, `bt`,
  `M = clog₄(s·p)`, `k = ⌈10.107M⌉-M`, `S = 4+4k`, `W = (36M+24)/25` and `Mh = M/2` (division by
  counting), `runs = 2(M+k)+1`, the record `rec = fr+W+2` (the Pascal scratch of `binomBody` is
  `[fr, fr+W+2)`), the group words at `gbase = rec+5` (one 10-word slot per
  `(rem, τ, b, run)`, `Imax = (Mh+1)·4k·N·runs` slots) and the table at `tab = gbase+10·Imax`;
* if `k ≠ 0`, for each `rem ≤ Mh`: `cap = rem·W/k`, `inner = Σ_{j ≤ cap} C(W,j)`, the depth
  `d` (least `d ≥ 1` with `inner ≤ a.inner^d`) with `RP = a.rows^d`, `CP = a.cols^d`; then for each
  round `τ = start+k·u < 4k` with a nonempty class list `(rem, u)`, each bucket `b`, each run: the
  ten group words of the first pair of the bucket, and one 8-word row per (row chunk, column chunk);
* the record `[tab+8J, tab, J, lay, B]` at `rec`.

The action sizes `a.rows, a.inner, a.cols` are fixed constants (literals).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp Light.Sec2

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- `q := a/m` by counting (`m ≥ 1`); `acc` is scratch. -/
def l2wjDiv (q acc : ℕ) (a m : Expr) : Stmt :=
  .set q (k 0) ;; .set acc (k 0) ;;
  .while (v acc +' m <' a +' k 1) (.set acc (v acc +' m) ;; .set q (v q +' k 1))

/-- The prelude. -/
def l2wjPre (b : ℕ) : Stmt :=
  .set 3 (M (v 1 +' k 3)) ;;
  .set 4 (M (v 3 +' k 10)) ;;
  .set 5 (M (v 4)) ;;
  .set 6 (v 5 *' v 5) ;;
  .set 7 (M (v 1 +' k 5)) ;;
  .set 11 (M (v 1 +' k 6)) ;;
  .set 12 (M (v 1 +' k 7)) ;;
  .call (b+1) [M (v 4 +' k 5),M (v 4 +' k 6)] 8 ;;
  .call (b+2) [v 8] 9 ;;
  .set 9 (v 9 -' v 8) ;;
  .set 10 (k 4 +' k 4 *' v 9) ;;
  .set 15 (k 2 *' (v 8 +' v 9) +' k 1) ;;
  (l2wjDiv 13 20 (k 36 *' v 8 +' k 24) (k 25) ;;
  (l2wjDiv 14 20 (v 8) (k 2) ;;
  (.set 19 (v 2 +' v 13 +' k 2) ;;
  .set 17 (v 19 +' k 5) ;;
  .set 16 (v 17 +' k 10 *' ((v 14 +' k 1) *' (k 4 *' v 9) *' v 6 *' v 15)) ;;
  .set 50 (k 0))))

/-- Stores `es[j]` at `base+i+j`. -/
def l2wjStores (base : Expr) : ℕ → List Expr → Stmt
  | _, [] => .skip
  | i, e :: es => .store (base +' k i) e ;; l2wjStores base (i+1) es

/-- One row of the table: `[rpp, nr, cpp, nc, d, gp, 0, 0]` at `tab+8J`, then `J+1`. -/
def l2wjEmit : Stmt :=
  l2wjStores (v 16 +' k 8 *' v 50) 0 [v 51,v 47,v 52,v 49,v 24,v 45,k 0,k 0] ;;
  .set 50 (v 50 +' k 1)

/-- One column chunk: `nc = min(cr, CP)`. -/
def l2wjCol : Stmt :=
  .ite (v 48 <' v 27) (.set 49 (v 48)) (.set 49 (v 27)) ;;
  (l2wjEmit ;;
  (.set 48 (v 48 -' v 49) ;;
  .set 52 (v 52 +' k 3 *' v 49)))

/-- One row chunk: `nr = min(rr, RP)`, then all column chunks. -/
def l2wjRow : Stmt :=
  .ite (v 46 <' v 26) (.set 47 (v 46)) (.set 47 (v 26)) ;;
  (.set 48 (v 39) ;;
  .set 52 (v 38) ;;
  (.while (k 0 <' v 48) l2wjCol ;;
  (.set 46 (v 46 -' v 47) ;;
  .set 51 (v 51 +' v 47))))

/-- The row base of pair `q = v 43` in the pair table: `pt+q·S`. -/
def l2wjPairE : Expr := v 7 +' v 43 *' v 10

/-- The ten group words of the item at slot `gp`. -/
def l2wjGroup : Stmt :=
  l2wjStores (v 45) 0 [M (l2wjPairE +' k 0),M (l2wjPairE +' k 1),M (l2wjPairE +' k 2),
    M (l2wjPairE +' k 3),v 44,v 31,v 32,v 21,v 33,M (l2wjPairE +' k 4 +' v 34)]

/-- The slot expression `gbase+10·(((rem·4k+τ)·N+b)·runs+run)`. -/
def l2wjSlotE : Expr :=
  v 17 +' k 10 *' ((((v 21 *' (k 4 *' v 9) +' v 34) *' v 6 +' v 40) *' v 15) +' v 44)

/-- One item (run `v 44`). -/
def l2wjItem : Stmt :=
  .set 45 l2wjSlotE ;;
  (l2wjGroup ;;
  (.set 46 (v 42) ;;
  .set 51 (v 35 +' v 41) ;;
  .while (k 0 <' v 46) l2wjRow))

/-- One bucket (`v 40`). -/
def l2wjBkt : Stmt :=
  .set 41 (M (v 37 +' v 40)) ;;
  .set 42 (M (v 37 +' v 40 +' k 1) -' v 41) ;;
  .set 43 (M (v 35 +' v 41)) ;;
  Stmt.for 44 (v 15) l2wjItem

/-- The class pointer `ct+2·(rem+(Mh+1)·u)`. -/
def l2wjKapE : Expr := v 11 +' k 2 *' (v 21 +' (v 14 +' k 1) *' v 30)

/-- One round `τ = v 34 = start+k·u` (`start = v 33`, `u = v 30`). -/
def l2wjTau : Stmt :=
  .set 35 (M (v 12 +' k 3 *' v 34)) ;;
  .set 36 (M (v 12 +' k 3 *' v 34 +' k 1)) ;;
  .set 37 (M (v 12 +' k 3 *' v 34 +' k 2)) ;;
  .set 38 (M l2wjKapE) ;;
  .set 39 (M (l2wjKapE +' k 1)) ;;
  (.ite (v 30 <' k 2) (.set 31 (k 0)) (.set 31 (k 1)) ;;
  (.set 32 (v 30 -' k 2 *' v 31) ;;
  (.ite (v 39 =' k 0) .skip (Stmt.for 40 (v 36) l2wjBkt) ;;
  (.set 33 (v 33 +' k 1) ;;
  .ite (v 33 =' v 9) (.set 33 (k 0) ;; .set 30 (v 30 +' k 1)) .skip))))

/-- `inner = Σ_{j ≤ cap} C(W,j)`. -/
def l2wjInner (b : ℕ) : Stmt :=
  .set 23 (k 0) ;;
  Stmt.for 28 (v 22 +' k 1) (.call (b+3) [v 13,v 28,v 2] 29 ;; .set 23 (v 23 +' v 29))

/-- The depth `d = v 24` with `a.inner^d = v 25`, `RP = v 26`, `CP = v 27`. -/
def l2wjDepth : Stmt :=
  .set 24 (k 1) ;; .set 25 (k l2wAction.inner) ;; .set 26 (k l2wAction.rows) ;;
  .set 27 (k l2wAction.cols) ;;
  .while (v 25 <' v 23) (.set 25 (v 25 *' k l2wAction.inner) ;; .set 26 (v 26 *' k l2wAction.rows) ;;
    .set 27 (v 27 *' k l2wAction.cols) ;; .set 24 (v 24 +' k 1))

/-- One class budget `rem = v 21`. -/
def l2wjRem (b : ℕ) : Stmt :=
  l2wjDiv 22 20 (v 21 *' v 13) (v 9) ;;
  (l2wjInner b ;;
  (l2wjDepth ;;
  (.set 33 (k 0) ;; .set 30 (k 0) ;;
  Stmt.for 34 (k 4 *' v 9) l2wjTau)))

/-- The record. -/
def l2wjPost : Stmt :=
  l2wjStores (v 19) 0 [v 16 +' k 8 *' v 50,v 16,v 50,v 3,M (v 1 +' k 4)] ;;
  .set 0 (v 19)

def l2wjBody (b : ℕ) : Stmt :=
  l2wjPre b ;;
  (.ite (v 9 =' k 0) .skip (Stmt.for 21 (v 14 +' k 1) (l2wjRem b)) ;;
  l2wjPost)

def l2wjLib (b : ℕ) : Program := [l2wjBody b,pcClog4Body,pcCeilBody,binomBody]

theorem l2wjLib_get {P : Program} {b : ℕ} (h : Installed P b (l2wjLib b)) :
    P[b+0]? = some (l2wjBody b) ∧ P[b+1]? = some pcClog4Body ∧ P[b+2]? = some pcCeilBody ∧
    P[b+3]? = some binomBody := by
  refine ⟨?_,?_,?_,?_⟩ <;>
  · rw [h _ (by simp [l2wjLib])]; rfl

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_IJobsInv` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 index stage, jobs: configuration, the table invariant and the store sequences

`L2wjCfg` holds the scalars of a run; `L2wjTab` says that the rows `P` (raw jobs: rows, columns,
depth, group words) are written at `tab`; `L2wjSt` adds the registers, the frame below `fr` and
the job counter `J = v 50`. `l2wjStores_iends` runs a list of stores at consecutive cells.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- The scalars of a run of the jobs body. -/
structure L2wjCfg where
  r : ℕ
  fr : ℕ
  lay : ℕ
  stop : ℕ
  n : ℕ
  pt : ℕ
  ct : ℕ
  bt : ℕ
  M : ℕ
  k : ℕ
  W : ℕ
  Mh : ℕ

namespace L2wjCfg

variable (c : L2wjCfg)

def N : ℕ := c.n*c.n
def S : ℕ := 4+4*c.k
def runs : ℕ := 2*(c.M+c.k)+1
def rc : ℕ := c.fr+c.W+2
def gbase : ℕ := c.rc+5
def Imax : ℕ := (c.Mh+1)*(4*c.k)*c.N*c.runs
def tab : ℕ := c.gbase+10*c.Imax

/-- The group slot of `(rem, τ, b, run)`. -/
def slot (rem τ b run : ℕ) : ℕ := c.gbase+10*((((rem*(4*c.k)+τ)*c.N+b)*c.runs)+run)

/-- The registers that hold the scalars. -/
def Regs (σ : State) : Prop :=
  σ.loc 1 = c.r ∧ σ.loc 2 = c.fr ∧ σ.loc 3 = c.lay ∧ σ.loc 4 = c.stop ∧ σ.loc 5 = c.n ∧
  σ.loc 6 = c.N ∧ σ.loc 7 = c.pt ∧ σ.loc 8 = c.M ∧ σ.loc 9 = c.k ∧ σ.loc 10 = c.S ∧
  σ.loc 11 = c.ct ∧ σ.loc 12 = c.bt ∧ σ.loc 13 = c.W ∧ σ.loc 14 = c.Mh ∧ σ.loc 15 = c.runs ∧
  σ.loc 16 = c.tab ∧ σ.loc 17 = c.gbase ∧ σ.loc 19 = c.rc

/-- The scalar registers. -/
def regSet : List ℕ := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,19]

theorem Regs.of_loc {c : L2wjCfg} {σ σ' : State} (h : c.Regs σ)
    (hl : ∀ y ∈ regSet, σ'.loc y = σ.loc y) : c.Regs σ' := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h19⟩ := h
  simp only [regSet,List.mem_cons,List.not_mem_nil,or_false] at hl
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    (rw [hl _ (by simp)]; assumption)

theorem Regs.update {c : L2wjCfg} {σ : State} (h : c.Regs σ) {x : ℕ} (hx : 20 ≤ x) (z : ℤ) :
    c.Regs { σ with loc := Function.update σ.loc x z } :=
  h.of_loc fun y hy => by
    simp only [regSet,List.mem_cons,List.not_mem_nil,or_false] at hy
    simp only [Function.update_apply]
    rw [if_neg (by omega)]

theorem Regs.mem {c : L2wjCfg} {σ : State} (h : c.Regs σ) (μ : ℕ → ℤ) :
    c.Regs { σ with mem := μ } := h

/-- The registers, unchanged outside `≥ 20`. -/
theorem Regs.keep {c : L2wjCfg} {σ σ' : State} (h : c.Regs σ)
    (hl : ∀ y, y < 20 → σ'.loc y = σ.loc y) : c.Regs σ' :=
  h.of_loc fun y hy => by
    simp only [regSet,List.mem_cons,List.not_mem_nil,or_false] at hy
    exact hl y (by omega)

end L2wjCfg

/-! ## Raw jobs and the table -/

/-- A job as the table stores it. -/
structure L2wjRaw where
  rows : List ℕ
  cols : List (ℕ × ℕ × ℕ)
  depth : ℕ
  gw : List ℤ

/-- Row `j` of the table holds `J`; its groups words lie in `[gbase, G)`. -/
def L2wjRowAt (c : L2wjCfg) (μ : ℕ → ℤ) (live : Set ℤ) (G j : ℕ) (J : L2wjRaw) : Prop :=
  ∃ rp cp gp : ℕ, Seg μ (c.tab+8*j) [(rp : ℤ),(J.rows.length : ℤ),(cp : ℤ),(J.cols.length : ℤ),
      (J.depth : ℤ),(gp : ℤ),0,0] ∧
    (∀ a : Fin J.rows.length, μ (rp+a.val) = J.rows[a]) ∧
    (∀ b : Fin J.cols.length, Seg μ (cp+3*b.val)
      [(J.cols[b].1 : ℤ),(J.cols[b].2.1 : ℤ),(J.cols[b].2.2 : ℤ)]) ∧
    Seg μ gp J.gw ∧ J.gw.length = 10 ∧
    rp+J.rows.length ≤ c.fr ∧ cp+3*J.cols.length ≤ c.fr ∧ c.gbase ≤ gp ∧ gp+10 ≤ G ∧
    oracleLightDenseSpan live rp J.rows.length ∧ oracleLightDenseSpan live cp (3*J.cols.length) ∧
    oracleLightDenseSpan live gp 10 ∧ oracleLightDenseSpan live (c.tab+8*j) 8

/-- The rows `P` are written at `tab`. -/
def L2wjTab (c : L2wjCfg) (μ : ℕ → ℤ) (live : Set ℤ) (G : ℕ) (P : List L2wjRaw) : Prop :=
  ∀ j (hj : j < P.length), L2wjRowAt c μ live G j P[j]

theorem l2wj_seg_congr {μ μ' : ℕ → ℤ} {a : ℕ} {l : List ℤ} (h : Seg μ a l)
    (hm : ∀ i < l.length, μ' (a+i) = μ (a+i)) : Seg μ' a l :=
  fun i hi => by rw [hm i hi]; exact h i hi

theorem l2wj_span_mono {live live' : Set ℤ} {a n : ℤ} (h : oracleLightDenseSpan live a n)
    (hl : live ⊆ live') : oracleLightDenseSpan live' a n :=
  fun i h1 h2 => hl (h i h1 h2)

theorem L2wjRowAt.mono {c : L2wjCfg} {μ μ' : ℕ → ℤ} {live live' : Set ℤ} {G G' j : ℕ}
    {J : L2wjRaw} (h : L2wjRowAt c μ live G j J)
    (hm : ∀ z, (z < c.fr ∨ (c.gbase ≤ z ∧ z < G) ∨ (c.tab+8*j ≤ z ∧ z < c.tab+8*j+8)) →
      μ' z = μ z) (hl : live ⊆ live') (hG : G ≤ G') : L2wjRowAt c μ' live' G' j J := by
  obtain ⟨rp,cp,gp,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩ := h
  refine ⟨rp,cp,gp,l2wj_seg_congr h1 fun i hi => hm _ (Or.inr (Or.inr ⟨by omega,by
      simp at hi; omega⟩)),
    fun a => by rw [hm _ (Or.inl (by have := a.isLt; omega))]; exact h2 a,
    fun b => l2wj_seg_congr (h3 b) fun i hi => hm _ (Or.inl (by
      have := b.isLt; simp at hi; omega)),
    l2wj_seg_congr h4 fun i hi => hm _ (Or.inr (Or.inl ⟨by omega,by rw [h5] at hi; omega⟩)),
    h5,h6,h7,h8,by omega,l2wj_span_mono h10 hl,l2wj_span_mono h11 hl,l2wj_span_mono h12 hl,
    l2wj_span_mono h13 hl⟩

theorem L2wjTab.mono {c : L2wjCfg} {μ μ' : ℕ → ℤ} {live live' : Set ℤ} {G G' : ℕ}
    {P : List L2wjRaw} (h : L2wjTab c μ live G P)
    (hm : ∀ z, (z < c.fr ∨ (c.gbase ≤ z ∧ z < G) ∨ (c.tab ≤ z ∧ z < c.tab+8*P.length)) →
      μ' z = μ z) (hl : live ⊆ live') (hG : G ≤ G') : L2wjTab c μ' live' G' P :=
  fun j hj => (h j hj).mono (fun z hz => hm z (by
    rcases hz with hz|hz|hz
    · exact Or.inl hz
    · exact Or.inr (Or.inl hz)
    · exact Or.inr (Or.inr ⟨by omega,by omega⟩))) hl hG

theorem L2wjTab.snoc {c : L2wjCfg} {μ : ℕ → ℤ} {live : Set ℤ} {G : ℕ} {P : List L2wjRaw}
    {J : L2wjRaw} (h : L2wjTab c μ live G P) (hJ : L2wjRowAt c μ live G P.length J) :
    L2wjTab c μ live G (P ++ [J]) := by
  intro j hj
  simp only [List.length_append,List.length_singleton] at hj
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj|rfl
  · rw [List.getElem_append_left hj]; exact h j hj
  · simpa using hJ

/-- The state of the emission: registers, the counter `J = v 50 = |P|`, the frame below `fr`,
the rows `P` at `tab`, group words of written rows below `G`. -/
def L2wjSt (c : L2wjCfg) (μ0 : ℕ → ℤ) (live0 : Set ℤ) (σ : State) (r : Set ℤ)
    (P : List L2wjRaw) (G : ℕ) : Prop :=
  c.Regs σ ∧ σ.loc 50 = P.length ∧ (∀ z < c.fr, σ.mem z = μ0 z) ∧ live0 ⊆ r ∧
    L2wjTab c σ.mem r G P ∧ c.gbase ≤ G

/-! ## Store sequences -/

section Stores

variable {lim : Limits} {P : Program} {d : ℕ}

theorem l2wjStores_cost (base : Expr) (i : ℕ) (e : Expr) :
    (base +' k i).cost+e.cost+1 = base.cost+e.cost+3 := by
  simp only [Expr.cost]; omega

/-- The time of a store sequence. -/
def l2wjStoresTime (base : Expr) (es : List Expr) : ℕ :=
  es.length*(base.cost+3)+(es.map Expr.cost).sum+1

set_option maxHeartbeats 4000000 in
theorem l2wjStores_iends {base : Expr} {B : ℕ} {es : List Expr} :
    ∀ {σ : State} {r : Set ℤ} {zs : List ℤ} {i : ℕ},
    B+i+es.length ≤ lim.space → ((B+i+es.length : ℕ) : ℤ) ≤ lim.word →
    (∀ σ' : State, ∀ r' : Set ℤ, σ'.loc = σ.loc →
      (∀ z, (z < B+i ∨ B+i+es.length ≤ z) → σ'.mem z = σ.mem z) → r ⊆ r' →
      ESR lim σ' r' base B ∧ List.Forall₂ (ESR lim σ' r') es zs) →
    IEnds lim P d (l2wjStores base i es) σ r (l2wjStoresTime base es)
      (fun σ' r' => σ'.loc = σ.loc ∧ (∀ j (h : j < zs.length), σ'.mem (B+i+j) = zs[j]) ∧
        (∀ z, (z < B+i ∨ B+i+es.length ≤ z) → σ'.mem z = σ.mem z) ∧ r ⊆ r' ∧
        ∀ j < es.length, ((B+i+j : ℕ) : ℤ) ∈ r') := by
  induction es with
  | nil =>
    intro σ r zs i _ _ hv
    obtain ⟨-,hz⟩ := hv σ r rfl (fun _ _ => rfl) le_rfl
    cases hz
    exact IEnds.skip ⟨rfl,fun j h => absurd h (by simp),fun _ _ => rfl,le_rfl,
      fun j h => absurd h (by simp)⟩
  | cons e es ih =>
    intro σ r zs i hS hW hv
    obtain ⟨hb,hz⟩ := hv σ r rfl (fun _ _ => rfl) le_rfl
    obtain ⟨z,zs',he,hes,rfl⟩ : ∃ z zs', ESR lim σ r e z ∧ List.Forall₂ (ESR lim σ r) es zs' ∧
        zs = z :: zs' := by
      cases hz with
      | cons h1 h2 => exact ⟨_,_,h1,h2,rfl⟩
    simp only [List.length_cons] at hS hW
    have hWi : ((B+i : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : B+i ≤ B+i+(es.length+1))) hW
    have hi : ((i : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : i ≤ B+i)) hWi
    have ha : ESR lim σ r (base +' k i) ((B+i : ℕ) : ℤ) := ESR.addN hb (ESR.const hi) hWi
    have hT : (base +' k i).cost+e.cost+1 ≤ l2wjStoresTime base (e :: es) := by
      rw [l2wjStores_cost]; simp only [l2wjStoresTime,List.length_cons,List.map_cons,List.sum_cons]
      rw [Nat.succ_mul]; omega
    refine IEnds.storeG ha he (by omega) hT fun σ1 l1 m1 o1 => ?_
    have ht : l2wjStoresTime base (e :: es)-((base +' k i).cost+e.cost+1) =
        l2wjStoresTime base es := by
      rw [l2wjStores_cost]; simp only [l2wjStoresTime,List.length_cons,List.map_cons,List.sum_cons]
      rw [Nat.succ_mul]; omega
    rw [ht]
    have hih := ih (σ := σ1) (r := insert ((B+i : ℕ) : ℤ) r) (zs := zs') (i := i+1)
      (by omega) (by push_cast at hW ⊢; omega) (fun σ' r' hl hm hr => by
        have hm' : ∀ z, (z < B+i ∨ B+i+(es.length+1) ≤ z) → σ'.mem z = σ.mem z := fun z hz => by
          rw [hm z (by omega),o1 z (by omega)]
        obtain ⟨h1,h2⟩ := hv σ' r' (by rw [hl,l1]) hm' ((Set.subset_insert _ _).trans hr)
        cases h2 with
        | cons _ h4 => exact ⟨h1,h4⟩)
    refine IEnds.mono hih le_rfl fun σ' r' ⟨p1,p2,p3,p4,p5⟩ => ⟨by rw [p1,l1],?_,?_,
      (Set.subset_insert _ _).trans p4,?_⟩
    · intro j hj
      rcases j with _|j
      · simp only [List.getElem_cons_zero,Nat.add_zero]
        rw [p3 _ (Or.inl (by omega)),m1]
      · simp only [List.getElem_cons_succ]
        rw [show B+i+(j+1) = B+(i+1)+j by omega]
        exact p2 j (by simp at hj; omega)
    · intro z hz
      simp only [List.length_cons] at hz
      rw [p3 z (by omega),o1 z (by omega)]
    · intro j hj
      rcases j with _|j
      · exact p4 (by simp)
      · rw [show B+i+(j+1) = B+(i+1)+j by omega]
        exact p5 j (by simp at hj; omega)

end Stores

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_IJobsLeaf` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 index stage, jobs: one table row, the group words, the column-chunk loop
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace L2wjCfg

variable {c : L2wjCfg} {σ : State}

theorem Regs.l1 (h : c.Regs σ) : σ.loc 1 = c.r := h.1
theorem Regs.l2 (h : c.Regs σ) : σ.loc 2 = c.fr := h.2.1
theorem Regs.l3 (h : c.Regs σ) : σ.loc 3 = c.lay := h.2.2.1
theorem Regs.l4 (h : c.Regs σ) : σ.loc 4 = c.stop := h.2.2.2.1
theorem Regs.l5 (h : c.Regs σ) : σ.loc 5 = c.n := h.2.2.2.2.1
theorem Regs.l6 (h : c.Regs σ) : σ.loc 6 = c.N := h.2.2.2.2.2.1
theorem Regs.l7 (h : c.Regs σ) : σ.loc 7 = c.pt := h.2.2.2.2.2.2.1
theorem Regs.l8 (h : c.Regs σ) : σ.loc 8 = c.M := h.2.2.2.2.2.2.2.1
theorem Regs.l9 (h : c.Regs σ) : σ.loc 9 = c.k := h.2.2.2.2.2.2.2.2.1
theorem Regs.l10 (h : c.Regs σ) : σ.loc 10 = c.S := h.2.2.2.2.2.2.2.2.2.1
theorem Regs.l11 (h : c.Regs σ) : σ.loc 11 = c.ct := h.2.2.2.2.2.2.2.2.2.2.1
theorem Regs.l12 (h : c.Regs σ) : σ.loc 12 = c.bt := h.2.2.2.2.2.2.2.2.2.2.2.1
theorem Regs.l13 (h : c.Regs σ) : σ.loc 13 = c.W := h.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Regs.l14 (h : c.Regs σ) : σ.loc 14 = c.Mh := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Regs.l15 (h : c.Regs σ) : σ.loc 15 = c.runs := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Regs.l16 (h : c.Regs σ) : σ.loc 16 = c.tab := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Regs.l17 (h : c.Regs σ) : σ.loc 17 = c.gbase := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Regs.l19 (h : c.Regs σ) : σ.loc 19 = c.rc := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem fr_le_tab (c : L2wjCfg) : c.fr+c.W+7 ≤ c.tab := by
  unfold tab gbase rc; omega

end L2wjCfg

/-! ## Small rules -/

section Rules

variable {lim : Limits} {P : Program} {d : ℕ}

theorem ESR.lt_cond {σ : State} {r : Set ℤ} {a b : Expr} {za zb : ℤ} (ha : ESR lim σ r a za)
    (hb : ESR lim σ r b zb) :
    Cond.Safe lim σ (a <' b) ∧ (Cond.Holds σ (a <' b) ↔ za < zb) ∧
      OracleNativeConditionReads σ r (a <' b) :=
  ⟨⟨ha.1,hb.1⟩,by simp only [Cond.Holds,ha.2.1,hb.2.1],⟨ha.2.2,hb.2.2⟩⟩

theorem ESR.eq_cond {σ : State} {r : Set ℤ} {a b : Expr} {za zb : ℤ} (ha : ESR lim σ r a za)
    (hb : ESR lim σ r b zb) :
    Cond.Safe lim σ (a =' b) ∧ (Cond.Holds σ (a =' b) ↔ za = zb) ∧
      OracleNativeConditionReads σ r (a =' b) :=
  ⟨⟨ha.1,hb.1⟩,by simp only [Cond.Holds,ha.2.1,hb.2.1],⟨ha.2.2,hb.2.2⟩⟩

/-- `x := min(A, B)` by one comparison. -/
theorem l2wj_min_iends {σ : State} {r : Set ℤ} {x a b A B : ℕ} (ha : σ.loc a = A) (hb : σ.loc b = B) :
    IEnds lim P d (.ite (v a <' v b) (.set x (v a)) (.set x (v b))) σ r 6
      (fun σ' r' => σ'.loc x = (min A B : ℕ) ∧ (∀ y, y ≠ x → σ'.loc y = σ.loc y) ∧
        σ'.mem = σ.mem ∧ r' = r) := by
  obtain ⟨c1,c2,c3⟩ := ESR.lt_cond (lim := lim) (r := r) (ESR.var ha) (ESR.var hb)
  refine IEnds.ite c1 c3 (fun h => ?_) (fun h => ?_) (by simp [Cond.cost,Expr.cost])
  · have hAB : A < B := by exact_mod_cast c2.mp h
    refine IEnds.set trivial trivial (by simp [Cond.cost,Expr.cost]) ⟨?_,?_,rfl,rfl⟩
    · simp [Expr.val,ha,Nat.min_eq_left hAB.le]
    · intro y hy; simp [Function.update_apply,hy]
  · have hAB : B ≤ A := by
      have : ¬ ((A : ℤ) < B) := fun h' => h (c2.mpr h')
      omega
    refine IEnds.set trivial trivial (by simp [Cond.cost,Expr.cost]) ⟨?_,?_,rfl,rfl⟩
    · simp [Expr.val,hb,Nat.min_eq_right hAB]
    · intro y hy; simp [Function.update_apply,hy]

end Rules

/-! ## Chunk arithmetic -/

theorem l2wj_nchunk {L C j : ℕ} (hC : 0 < C) : j < (L+C-1)/C ↔ j*C < L := by
  rw [← Nat.succ_le_iff,Nat.le_div_iff_mul_le hC,Nat.succ_mul]
  omega

theorem l2wj_nchunk_le {L C : ℕ} (hC : 0 < C) : (L+C-1)/C ≤ L := by
  rcases Nat.eq_zero_or_pos L with h|h
  · subst h; rw [Nat.div_eq_of_lt (by omega)]
  · apply Nat.div_le_of_le_mul
    obtain ⟨C',rfl⟩ : ∃ C', C = C'+1 := ⟨C-1,by omega⟩
    obtain ⟨L',rfl⟩ : ∃ L', L = L'+1 := ⟨L-1,by omega⟩
    rw [show L'+1+(C'+1)-1 = L'+C'+1 by omega]
    have : 0 ≤ C'*L' := Nat.zero_le _
    nlinarith

theorem l2wj_nchunk_mul {L C : ℕ} (hC : 0 < C) : L ≤ (L+C-1)/C*C := by
  have := Nat.div_add_mod (L+C-1) C
  have := Nat.mod_lt (L+C-1) hC
  have e : (L+C-1)/C*C = C*((L+C-1)/C) := Nat.mul_comm _ _
  omega

theorem l2wj_chunk_len {α : Type*} (l : List α) (m C : ℕ) :
    ((l.drop m).take C).length = min C (l.length-m) := by
  simp [List.length_take,List.length_drop]

theorem l2wj_flatMap_len {α β : Type*} {n m : ℕ} (f : ℕ → List β) (hf : ∀ i, (f i).length = m) :
    ((List.range n).flatMap f).length = n*m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.length_append,ih]
    simp [hf,Nat.succ_mul]

/-! ## One row of the table -/

section Emit

variable {lim : Limits} {P : Program} {d : ℕ} {c : L2wjCfg} {μ0 : ℕ → ℤ} {live0 : Set ℤ}

set_option maxHeartbeats 8000000 in
theorem l2wjEmit_iends {σ : State} {r : Set ℤ} {Ps : List L2wjRaw} {G : ℕ} {J : L2wjRaw}
    {rpp cpp gp : ℕ} (st : L2wjSt c μ0 live0 σ r Ps G) (hsp : (lim.space : ℤ) ≤ lim.word)
    (hroom : c.tab+8*(Ps.length+1) ≤ lim.space)
    (h51 : σ.loc 51 = rpp) (h47 : σ.loc 47 = J.rows.length) (h52 : σ.loc 52 = cpp)
    (h49 : σ.loc 49 = J.cols.length) (h24 : σ.loc 24 = J.depth) (h45 : σ.loc 45 = gp)
    (hrows : ∀ a : Fin J.rows.length, μ0 (rpp+a.val) = J.rows[a])
    (hcols : ∀ b : Fin J.cols.length, Seg μ0 (cpp+3*b.val)
      [(J.cols[b].1 : ℤ),(J.cols[b].2.1 : ℤ),(J.cols[b].2.2 : ℤ)])
    (hgw : Seg σ.mem gp J.gw) (hgl : J.gw.length = 10)
    (hrb : rpp+J.rows.length ≤ c.fr) (hcb : cpp+3*J.cols.length ≤ c.fr) (hg1 : c.gbase ≤ gp)
    (hg2 : gp+10 ≤ G) (hGt : G ≤ c.tab)
    (lr : oracleLightDenseSpan live0 rpp J.rows.length)
    (lc : oracleLightDenseSpan live0 cpp (3*J.cols.length)) (lg : oracleLightDenseSpan r gp 10) :
    IEnds lim P d l2wjEmit σ r 80 (fun σ' r' => L2wjSt c μ0 live0 σ' r' (Ps ++ [J]) G ∧
      (∀ y, y ≠ 50 → σ'.loc y = σ.loc y) ∧ (∀ z < c.tab, σ'.mem z = σ.mem z) ∧ r ⊆ r') := by
  obtain ⟨hR,h50,hmem,hlive,htab,hG0⟩ := st
  have hft := c.fr_le_tab
  have hW : ∀ z ≤ lim.space, (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hsp
  set B := c.tab+8*Ps.length with hB
  unfold l2wjEmit
  refine IEnds.seq (l2wjStoresTime (v 16 +' k 8 *' v 50) [v 51,v 47,v 52,v 49,v 24,v 45,k 0,k 0])
    (l2wjStores_iends (B := B) (zs := [(rpp : ℤ),(J.rows.length : ℤ),(cpp : ℤ),(J.cols.length : ℤ),
      (J.depth : ℤ),(gp : ℤ),((0 : ℕ) : ℤ),((0 : ℕ) : ℤ)]) (by simp; omega) (hW _ (by simp; omega))
      fun σ' r' hl hm hr => ⟨?_,?_⟩) ?_ (by simp [l2wjStoresTime,Expr.cost])
  · rw [hB]
    exact ESR.addN (ESR.var (by rw [hl]; exact hR.l16)) (ESR.mulN (ESR.const (hW 8 (by omega)))
      (ESR.var (by rw [hl,h50])) (hW _ (by omega))) (hW _ (by omega))
  · refine .cons (ESR.var (by rw [hl,h51])) (.cons (ESR.var (by rw [hl,h47]))
      (.cons (ESR.var (by rw [hl,h52])) (.cons (ESR.var (by rw [hl,h49]))
      (.cons (ESR.var (by rw [hl,h24])) (.cons (ESR.var (by rw [hl,h45]))
      (.cons (ESR.const (hW 0 (by omega))) (.cons (ESR.const (hW 0 (by omega))) .nil)))))))
  rintro σ1 r1 ⟨p1,p2,p3,p4,p5⟩
  have hL : ESR lim σ1 r1 (v 50 +' k 1) (((Ps.length+1 : ℕ) : ℤ)) :=
    ESR.addN (ESR.var (by rw [p1,h50])) (ESR.const (hW 1 (by omega))) (hW _ (by omega))
  refine IEnds.set hL.1 hL.2.2 (by simp [Expr.cost,l2wjStoresTime]) ?_
  rw [hL.2.1]
  have hm1 : ∀ z, (z < B ∨ B+8 ≤ z) → σ1.mem z = σ.mem z := fun z hz => p3 z (by simpa using hz)
  refine ⟨⟨hR.keep fun y hy => by simp only [Function.update_apply]; rw [if_neg (by omega),p1],
    by simp,fun z hz => by simp only; rw [hm1 z (Or.inl (by omega))]; exact hmem z hz,
    hlive.trans p4,?_,hG0⟩,fun y hy => by simp only [Function.update_apply]; rw [if_neg hy,p1],
    fun z hz => by simp only; exact hm1 z (Or.inl (by omega)),p4⟩
  simp only
  refine (htab.mono (fun z hz => hm1 z (Or.inl (by omega))) p4 le_rfl).snoc ?_
  have hm1' : ∀ z < c.fr, σ1.mem z = μ0 z := fun z hz => by
    rw [hm1 z (Or.inl (by omega))]; exact hmem z hz
  refine ⟨rpp,cpp,gp,fun i hi => ?_,fun a => by rw [hm1' _ (by have := a.isLt; omega)]; exact hrows a,
    fun b => l2wj_seg_congr (hcols b) fun i hi => hm1' _ (by have := b.isLt; simp at hi; omega),
    l2wj_seg_congr hgw fun i hi => hm1 _ (Or.inl (by rw [hgl] at hi; omega)),hgl,hrb,hcb,hg1,hg2,
    l2wj_span_mono lr (hlive.trans p4),l2wj_span_mono lc (hlive.trans p4),l2wj_span_mono lg p4,
    fun i h1 h2 => ?_⟩
  · have := p2 i (by simpa using hi)
    rw [← hB]; simpa using this
  · obtain ⟨i,rfl⟩ := Int.eq_ofNat_of_zero_le h1
    have h5 := p5 i (by simp; omega)
    convert h5 using 1
    rw [hB]; push_cast; ring

end Emit

/-! ## The group words -/

section Group

variable {lim : Limits} {P : Program} {d : ℕ} {c : L2wjCfg} {μ0 : ℕ → ℤ} {live0 : Set ℤ}

/-- The ten group words of item `(rem, τ, run)` with first pair `q`. -/
def L2wjCfg.gwOf (c : L2wjCfg) (μ0 : ℕ → ℤ) (q run : ℕ) (sw ow : ℤ) (rem st τ : ℕ) : List ℤ :=
  [μ0 (c.pt+q*c.S+0),μ0 (c.pt+q*c.S+1),μ0 (c.pt+q*c.S+2),μ0 (c.pt+q*c.S+3),(run : ℤ),sw,ow,
    (rem : ℤ),(st : ℤ),μ0 (c.pt+q*c.S+(4+τ))]

set_option maxHeartbeats 8000000 in
theorem l2wjGroup_iends {σ : State} {r : Set ℤ} {Ps : List L2wjRaw} {G gp q run rem st τ : ℕ}
    {sw ow : ℤ} (sT : L2wjSt c μ0 live0 σ r Ps G) (hsp : (lim.space : ℤ) ≤ lim.word)
    (hroom : c.tab ≤ lim.space)
    (h45 : σ.loc 45 = gp) (h43 : σ.loc 43 = q) (h44 : σ.loc 44 = run) (h31 : σ.loc 31 = sw)
    (h32 : σ.loc 32 = ow) (h21 : σ.loc 21 = rem) (h33 : σ.loc 33 = st) (h34 : σ.loc 34 = τ)
    (hq : q < c.N) (hτ : τ < 4*c.k)
    (htl : ∀ j < c.S, ((c.pt+q*c.S+j : ℕ) : ℤ) ∈ live0) (htb : c.pt+c.N*c.S ≤ c.fr)
    (hG : G ≤ gp) (hgp : gp+10 ≤ c.tab) :
    IEnds lim P d l2wjGroup σ r 90 (fun σ' r' => L2wjSt c μ0 live0 σ' r' Ps (gp+10) ∧
      Seg σ'.mem gp (c.gwOf μ0 q run sw ow rem st τ) ∧ oracleLightDenseSpan r' gp 10 ∧
      σ'.loc = σ.loc ∧ (∀ z, (z < gp ∨ gp+10 ≤ z) → σ'.mem z = σ.mem z) ∧ r ⊆ r') := by
  obtain ⟨hR,h50,hmem,hlive,htab,hG0⟩ := sT
  have hft := c.fr_le_tab
  have hgb : c.fr+c.W+7 ≤ c.gbase := by unfold L2wjCfg.gbase L2wjCfg.rc; omega
  have hW : ∀ z ≤ lim.space, (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hsp
  have hS : c.S = 4+4*c.k := rfl
  have hqS : (q+1)*c.S ≤ c.N*c.S := Nat.mul_le_mul_right _ (by omega)
  rw [add_mul,one_mul] at hqS
  -- the pair-table loads
  have hpair : ∀ σ' : State, ∀ r' : Set ℤ, σ'.loc = σ.loc → (∀ z < c.fr, σ'.mem z = μ0 z) →
      live0 ⊆ r' → ∀ j < c.S, ∀ e : Expr, ESR lim σ' r' e ((c.pt+q*c.S+j : ℕ) : ℤ) →
      ESR lim σ' r' (M e) (μ0 (c.pt+q*c.S+j)) := fun σ' r' hl hm hr j hj e he =>
    ESR.load he (by omega) (hm _ (by omega)) (hr (htl j hj))
  have hbase : ∀ σ' : State, ∀ r' : Set ℤ, σ'.loc = σ.loc →
      ESR lim σ' r' l2wjPairE ((c.pt+q*c.S : ℕ) : ℤ) := fun σ' r' hl =>
    ESR.addN (ESR.var (by rw [hl]; exact hR.l7)) (ESR.mulN (ESR.var (by rw [hl,h43]))
      (ESR.var (by rw [hl]; exact hR.l10)) (hW _ (by nlinarith))) (hW _ (by omega))
  unfold l2wjGroup
  refine IEnds.mono (l2wjStores_iends (B := gp) (i := 0) (zs := c.gwOf μ0 q run sw ow rem st τ)
    (by simp; omega) (hW _ (by simp; omega)) fun σ' r' hl hm hr => ⟨ESR.var (by rw [hl,h45]),?_⟩)
    (by simp [l2wjStoresTime,Expr.cost,l2wjPairE]) ?_
  · have hm' : ∀ z < c.fr, σ'.mem z = μ0 z := fun z hz => by
      rw [hm z (Or.inl (by omega))]; exact hmem z hz
    have hr' := hlive.trans hr
    have hj : ∀ j < 4, ESR lim σ' r' (M (l2wjPairE +' k j)) (μ0 (c.pt+q*c.S+j)) := fun j hj =>
      hpair σ' r' hl hm' hr' j (by omega) _ (ESR.addN (hbase σ' r' hl) (ESR.const (hW j (by omega)))
        (hW _ (by omega)))
    refine .cons (hj 0 (by omega)) (.cons (hj 1 (by omega)) (.cons (hj 2 (by omega))
      (.cons (hj 3 (by omega)) (.cons (ESR.var (by rw [hl,h44])) (.cons (ESR.var (by rw [hl,h31]))
      (.cons (ESR.var (by rw [hl,h32])) (.cons (ESR.var (by rw [hl,h21]))
      (.cons (ESR.var (by rw [hl,h33])) (.cons ?_ .nil)))))))))
    have ha := ESR.addN (ESR.addN (hbase σ' r' hl) (ESR.const (hW 4 (by omega))) (hW _ (by omega)))
      (ESR.var (lim := lim) (r := r') (σ := σ') (x := 34) (z := ((τ : ℕ) : ℤ)) (by rw [hl,h34]))
      (hW _ (by omega))
    rw [show c.pt+q*c.S+4+τ = c.pt+q*c.S+(4+τ) by omega] at ha
    exact hpair σ' r' hl hm' hr' (4+τ) (by omega) _ ha
  · rintro σ' r' ⟨p1,p2,p3,p4,p5⟩
    simp only [List.length_cons,List.length_nil,Nat.add_zero] at p3 p5
    refine ⟨⟨hR.keep fun y _ => by rw [p1],by rw [p1,h50],fun z hz => by
      rw [p3 z (Or.inl (by omega))]; exact hmem z hz,hlive.trans p4,
      htab.mono (fun z hz => p3 z (by omega)) p4 (by omega),hG0.trans (by omega)⟩,
      fun i hi => by simpa using p2 i hi,fun i h1 h2 => ?_,p1,fun z hz => p3 z (by omega),p4⟩
    obtain ⟨i,rfl⟩ := Int.eq_ofNat_of_zero_le h1
    have := p5 i (by omega)
    push_cast at this ⊢; simpa using this

end Group

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_IJobsChunks` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 index stage, jobs: the chunk loops and one item

The column-chunk loop writes `l2wjColJobs`, the row-chunk loop `l2wjRowJobs` (all
(row chunk, column chunk) pairs, row-major), and `l2wjItem` writes the group words of the item at
its slot and then its jobs.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- The jobs of one row chunk `Rc`: one per column chunk. -/
def l2wjColJobs (Rc : List ℕ) (Cs : List (ℕ × ℕ × ℕ)) (CP d : ℕ) (gw : List ℤ) : List L2wjRaw :=
  (List.range ((Cs.length+CP-1)/CP)).map fun j => ⟨Rc,(Cs.drop (j*CP)).take CP,d,gw⟩

/-- The jobs of one item: row chunk by row chunk, column chunk by column chunk. -/
def l2wjRowJobs (Rs : List ℕ) (Cs : List (ℕ × ℕ × ℕ)) (RP CP d : ℕ) (gw : List ℤ) :
    List L2wjRaw :=
  (List.range ((Rs.length+RP-1)/RP)).flatMap fun i =>
    l2wjColJobs ((Rs.drop (i*RP)).take RP) Cs CP d gw

def l2wjColTime (nJ : ℕ) : ℕ := nJ*104+4
def l2wjRowTime (nI nJ : ℕ) : ℕ := nI*(l2wjColTime nJ+34)+4
def l2wjItemTime (nI nJ : ℕ) : ℕ := l2wjRowTime nI nJ+120

theorem l2wjColJobs_len (Rc : List ℕ) (Cs : List (ℕ × ℕ × ℕ)) (CP d : ℕ) (gw : List ℤ) :
    (l2wjColJobs Rc Cs CP d gw).length = (Cs.length+CP-1)/CP := by
  simp [l2wjColJobs]

theorem l2wjRowJobs_len (Rs : List ℕ) (Cs : List (ℕ × ℕ × ℕ)) (RP CP d : ℕ) (gw : List ℤ) :
    (l2wjRowJobs Rs Cs RP CP d gw).length = (Rs.length+RP-1)/RP*((Cs.length+CP-1)/CP) :=
  l2wj_flatMap_len (α := ℕ) _ fun i => l2wjColJobs_len _ _ _ _ _

theorem l2wj_sum_const (n b : ℕ) : ∑ _i ∈ Finset.range n, b = n*b := by simp

section Loops

variable {lim : Limits} {P : Program} {d : ℕ} {c : L2wjCfg} {μ0 : ℕ → ℤ} {live0 : Set ℤ}

/-- The invariant of the column-chunk loop after `j` chunks. -/
def L2wjColInv (c : L2wjCfg) (μ0 : ℕ → ℤ) (live0 : Set ℤ) (σ0 : State) (r0 : Set ℤ)
    (Ps : List L2wjRaw) (G : ℕ) (Rc : List ℕ) (Cs : List (ℕ × ℕ × ℕ)) (cp CP dd : ℕ) (gw : List ℤ)
    (j : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  L2wjSt c μ0 live0 σ r (Ps ++ (List.range j).map fun j => ⟨Rc,(Cs.drop (j*CP)).take CP,dd,gw⟩) G ∧
  (∀ y, y ≠ 48 → y ≠ 49 → y ≠ 50 → y ≠ 52 → σ.loc y = σ0.loc y) ∧
  σ.loc 48 = ((Cs.length-min Cs.length (j*CP) : ℕ) : ℤ) ∧
  σ.loc 52 = ((cp+3*min Cs.length (j*CP) : ℕ) : ℤ) ∧
  (∀ z < c.tab, σ.mem z = σ0.mem z) ∧ r0 ⊆ r

set_option maxHeartbeats 16000000 in
theorem l2wjCols_iends {σ : State} {r : Set ℤ} {Ps : List L2wjRaw} {G : ℕ} {Rc : List ℕ}
    {Cs : List (ℕ × ℕ × ℕ)} {CP dd : ℕ} {gw : List ℤ} {rpp cp gp : ℕ}
    (st : L2wjSt c μ0 live0 σ r Ps G) (hsp : (lim.space : ℤ) ≤ lim.word)
    (hroom : c.tab+8*(Ps.length+(Cs.length+CP-1)/CP) ≤ lim.space)
    (h48 : σ.loc 48 = Cs.length) (h52 : σ.loc 52 = cp) (h47 : σ.loc 47 = Rc.length)
    (h51 : σ.loc 51 = rpp) (h24 : σ.loc 24 = dd) (h45 : σ.loc 45 = gp) (h27 : σ.loc 27 = CP)
    (hCP : 0 < CP)
    (hrows : ∀ a (h : a < Rc.length), μ0 (rpp+a) = Rc[a]) (hrb : rpp+Rc.length ≤ c.fr)
    (lr : oracleLightDenseSpan live0 rpp Rc.length)
    (hcols : ∀ b (h : b < Cs.length), Seg μ0 (cp+3*b)
      [(Cs[b].1 : ℤ),(Cs[b].2.1 : ℤ),(Cs[b].2.2 : ℤ)]) (hcb : cp+3*Cs.length ≤ c.fr)
    (lc : oracleLightDenseSpan live0 cp (3*Cs.length))
    (hgw : Seg σ.mem gp gw) (hgl : gw.length = 10) (hg1 : c.gbase ≤ gp) (hg2 : gp+10 ≤ G)
    (hGt : G ≤ c.tab) (lg : oracleLightDenseSpan r gp 10) :
    IEnds lim P d (.while (k 0 <' v 48) l2wjCol) σ r (l2wjColTime ((Cs.length+CP-1)/CP))
      (fun σ' r' => L2wjSt c μ0 live0 σ' r' (Ps ++ l2wjColJobs Rc Cs CP dd gw) G ∧
        (∀ y, y ≠ 48 → y ≠ 49 → y ≠ 50 → y ≠ 52 → σ'.loc y = σ.loc y) ∧
        (∀ z < c.tab, σ'.mem z = σ.mem z) ∧ r ⊆ r') := by
  have hft := c.fr_le_tab
  have hW : ∀ z ≤ lim.space, (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hsp
  set nJ := (Cs.length+CP-1)/CP with hnJ
  have hmulJ := l2wj_nchunk_mul (L := Cs.length) hCP
  have hzero : (0 : ℤ) ≤ lim.word := hW 0 (Nat.zero_le _)
  have ht : l2wjColTime nJ = ∑ i ∈ Finset.range nJ, ((k 0 <' v 48).cost+1+(fun _ => 100) i) +
      ((k 0 <' v 48).cost+1) := by
    rw [l2wj_sum_const]; simp [l2wjColTime,Cond.cost,Expr.cost]
  rw [ht]
  refine IEnds.whileVar (L2wjColInv c μ0 live0 σ r Ps G Rc Cs cp CP dd gw) nJ (fun _ => 100)
    ⟨by simpa using st,fun _ _ _ _ _ => rfl,by simp [h48],by simp [h52],fun _ _ => rfl,le_rfl⟩
    ?_ ?_
  · intro i σ1 r1 hi ⟨i1,i2,i3,i4,i5,i6⟩
    have hiC : i*CP < Cs.length := (l2wj_nchunk hCP).mp hi
    have hmin : min Cs.length (i*CP) = i*CP := Nat.min_eq_right hiC.le
    rw [hmin] at i3 i4
    obtain ⟨cs1,cs2,cs3⟩ := ESR.lt_cond (lim := lim) (r := r1) (σ := σ1)
      (ESR.const (n := 0) hzero) (ESR.var i3)
    refine ⟨cs1,cs2.mpr (by push_cast; omega),cs3,?_⟩
    have hlen := List.length_append (as := Ps)
      (bs := (List.range i).map fun j => (⟨Rc,(Cs.drop (j*CP)).take CP,dd,gw⟩ : L2wjRaw))
    simp only [List.length_map,List.length_range] at hlen
    unfold l2wjCol
    refine IEnds.seq 6 (l2wj_min_iends (x := 49) i3 (by rw [i2 27 (by omega) (by omega) (by omega)
      (by omega),h27])) ?_ (by omega)
    rintro σ2 r2 ⟨a1,a2,a3,rfl⟩
    set J : L2wjRaw := ⟨Rc,(Cs.drop (i*CP)).take CP,dd,gw⟩ with hJ
    have hJc : J.cols.length = min CP (Cs.length-i*CP) := l2wj_chunk_len _ _ _
    have hst2 : L2wjSt c μ0 live0 σ2 r2
        (Ps ++ (List.range i).map fun j => ⟨Rc,(Cs.drop (j*CP)).take CP,dd,gw⟩) G := by
      obtain ⟨s1,s2,s3,s4,s5,s6⟩ := i1
      exact ⟨s1.keep fun y hy => by rw [a2 y (by omega)],by rw [a2 50 (by omega),s2],
        fun z hz => by rw [a3]; exact s3 z hz,s4,by rw [a3]; exact s5,s6⟩
    have l2 : ∀ y, y ≠ 48 → y ≠ 49 → y ≠ 50 → y ≠ 52 → σ2.loc y = σ.loc y := fun y h1 h2 h3 h4 => by
      rw [a2 y h2]; exact i2 y h1 h2 h3 h4
    refine IEnds.seq 80 (l2wjEmit_iends (J := J) (rpp := rpp) (cpp := cp+3*(i*CP)) (gp := gp) hst2 hsp
      (by rw [hlen]; nlinarith) (by rw [l2 51 (by omega) (by omega) (by omega) (by omega),h51])
      (by rw [l2 47 (by omega) (by omega) (by omega) (by omega),h47])
      (by rw [a2 52 (by omega),i4]) (by rw [a1,hJc,Nat.min_comm])
      (by rw [l2 24 (by omega) (by omega) (by omega) (by omega),h24])
      (by rw [l2 45 (by omega) (by omega) (by omega) (by omega),h45])
      (fun a => hrows a.val a.isLt) (fun b => ?_)
      (l2wj_seg_congr hgw fun j hj => by rw [a3,i5 _ (by rw [hgl] at hj; omega)]) hgl hrb ?_
      hg1 hg2 hGt lr ?_ (l2wj_span_mono lg i6)) ?_ (by omega)
    · have hb : b.val < min CP (Cs.length-i*CP) := lt_of_lt_of_eq b.isLt hJc
      have e : J.cols[b] = Cs[i*CP+b.val]'(by omega) := by
        simp only [hJ,Fin.getElem_fin,List.getElem_take,List.getElem_drop]
      rw [e]
      have := hcols (i*CP+b.val) (by omega)
      rwa [show cp+3*(i*CP+b.val) = cp+3*(i*CP)+3*b.val by ring] at this
    · rw [hJc]; have := Nat.min_le_right CP (Cs.length-i*CP); omega
    · rw [hJc]
      intro j h1 h2
      have := Nat.min_le_right CP (Cs.length-i*CP)
      have e := lc (3*(i*CP : ℕ)+j) (by omega) (by push_cast at h2 ⊢; omega)
      push_cast at e ⊢; rwa [add_assoc]
    rintro σ3 r3 ⟨b1,b2,b3,b4⟩
    have hnc : σ3.loc 49 = ((min (Cs.length-i*CP) CP : ℕ) : ℤ) := by rw [b2 49 (by omega),a1]
    have e48 : σ3.loc 48 = ((Cs.length-i*CP : ℕ) : ℤ) := by rw [b2 48 (by omega),a2 48 (by omega),i3]
    have e52 : σ3.loc 52 = ((cp+3*(i*CP) : ℕ) : ℤ) := by rw [b2 52 (by omega),a2 52 (by omega),i4]
    have hm1 := Nat.min_le_left (Cs.length-i*CP) CP
    have hm2 := Nat.min_le_right (Cs.length-i*CP) CP
    refine IEnds.setG (ESR.subN (ESR.var e48) (ESR.var hnc) hm1 (hW _ (by omega)))
      (by simp [Expr.cost]) fun σ4 d1 d2 d3 => ?_
    refine IEnds.set (e := v 52 +' k 3 *' v 49) ?_ ?_ (by simp [Expr.cost]) ?_
    · exact (ESR.addN (ESR.var (by rw [d2 52 (by omega)]; exact e52))
        (ESR.mulN (ESR.const (hW 3 (by omega))) (ESR.var (by rw [d2 49 (by omega)]; exact hnc))
        (hW _ (by omega))) (hW _ (by omega)) : ESR lim σ4 r3 _ _).1
    · exact (ESR.addN (ESR.var (by rw [d2 52 (by omega)]; exact e52))
        (ESR.mulN (ESR.const (hW 3 (by omega))) (ESR.var (by rw [d2 49 (by omega)]; exact hnc))
        (hW _ (by omega))) (hW _ (by omega)) : ESR lim σ4 r3 _ _).2.2
    have hv : Expr.val σ4 (v 52 +' k 3 *' v 49) = ((cp+3*(i*CP)+3*min (Cs.length-i*CP) CP : ℕ) : ℤ) := by
      simp only [Expr.val,Op.eval,d2 52 (by omega),d2 49 (by omega),e52,hnc]; push_cast; ring
    rw [hv]
    have hmin' : min Cs.length ((i+1)*CP) = i*CP+min (Cs.length-i*CP) CP := by
      rw [add_mul,one_mul]; omega
    refine ⟨⟨b1.1.keep fun y hy => by simp only [Function.update_apply]; rw [if_neg (by omega),d2 y (by omega)],
      by simp only [Function.update_apply]; rw [if_neg (by omega),d2 50 (by omega),b1.2.1]; simp,
      fun z hz => by simp only; rw [d3]; exact b1.2.2.1 z hz,b1.2.2.2.1,?_,b1.2.2.2.2.2⟩,
      fun y h1 h2 h3 h4 => ?_,?_,?_,fun z hz => ?_,i6.trans b4⟩
    · simp only
      rw [d3,List.range_succ,List.map_append,List.map_singleton,← List.append_assoc]
      exact b1.2.2.2.2.1
    · simp only [Function.update_apply]
      rw [if_neg h4,d2 y h1,b2 y h3,a2 y h2]; exact i2 y h1 h2 h3 h4
    · simp only [Function.update_apply]; rw [if_neg (by omega),d1,hmin']; push_cast; omega
    · simp only [Function.update_apply,if_pos rfl]; rw [hmin']; push_cast; ring
    · simp only; rw [d3,b3 z hz,a3]; exact i5 z hz
  · intro σ1 r1 ⟨i1,i2,i3,i4,i5,i6⟩
    have hmin : min Cs.length (nJ*CP) = Cs.length := Nat.min_eq_left hmulJ
    rw [hmin] at i3
    obtain ⟨cs1,cs2,cs3⟩ := ESR.lt_cond (lim := lim) (r := r1) (σ := σ1)
      (ESR.const (n := 0) hzero) (ESR.var i3)
    refine ⟨cs1,fun h => by have := cs2.mp h; push_cast at this; omega,cs3,?_,i2,i5,i6⟩
    simpa [l2wjColJobs] using i1

end Loops

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_IJobsItem` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 index stage, jobs: the row-chunk loop and one item
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem L2wjCfg.slot_le_tab (c : L2wjCfg) {rem τ b run : ℕ} (hrem : rem ≤ c.Mh) (hτ : τ < 4*c.k)
    (hb : b < c.N) (hrun : run < c.runs) : c.slot rem τ b run+10 ≤ c.tab := by
  unfold L2wjCfg.slot L2wjCfg.tab L2wjCfg.Imax
  set A := rem*(4*c.k)+τ
  have h1 : A+1 ≤ (c.Mh+1)*(4*c.k) := by
    have : (rem+1)*(4*c.k) ≤ (c.Mh+1)*(4*c.k) := Nat.mul_le_mul_right _ (by omega)
    have e : (rem+1)*(4*c.k) = rem*(4*c.k)+4*c.k := by ring
    omega
  have h2 : A*c.N+b+1 ≤ (c.Mh+1)*(4*c.k)*c.N := by
    have := Nat.mul_le_mul_right c.N h1
    have e : (A+1)*c.N = A*c.N+c.N := by ring
    omega
  have h3 : (A*c.N+b)*c.runs+run+1 ≤ (c.Mh+1)*(4*c.k)*c.N*c.runs := by
    have := Nat.mul_le_mul_right c.runs h2
    have e : (A*c.N+b+1)*c.runs = (A*c.N+b)*c.runs+c.runs := by ring
    omega
  omega

section Loops

variable {lim : Limits} {P : Program} {d : ℕ} {c : L2wjCfg} {μ0 : ℕ → ℤ} {live0 : Set ℤ}

/-- The invariant of the row-chunk loop after `i` chunks. -/
def L2wjRowInv (c : L2wjCfg) (μ0 : ℕ → ℤ) (live0 : Set ℤ) (σ0 : State) (r0 : Set ℤ)
    (Ps : List L2wjRaw) (G : ℕ) (Rs : List ℕ) (Cs : List (ℕ × ℕ × ℕ)) (rbase RP CP dd : ℕ)
    (gw : List ℤ) (i : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  L2wjSt c μ0 live0 σ r (Ps ++ (List.range i).flatMap fun i =>
    l2wjColJobs ((Rs.drop (i*RP)).take RP) Cs CP dd gw) G ∧
  (∀ y, (y < 46 ∨ 52 < y) → σ.loc y = σ0.loc y) ∧
  σ.loc 46 = ((Rs.length-min Rs.length (i*RP) : ℕ) : ℤ) ∧
  σ.loc 51 = ((rbase+min Rs.length (i*RP) : ℕ) : ℤ) ∧
  (∀ z < c.tab, σ.mem z = σ0.mem z) ∧ r0 ⊆ r

set_option maxHeartbeats 16000000 in
theorem l2wjRows_iends {σ : State} {r : Set ℤ} {Ps : List L2wjRaw} {G : ℕ} {Rs : List ℕ}
    {Cs : List (ℕ × ℕ × ℕ)} {RP CP dd : ℕ} {gw : List ℤ} {rbase cp gp : ℕ}
    (st : L2wjSt c μ0 live0 σ r Ps G) (hsp : (lim.space : ℤ) ≤ lim.word)
    (hroom : c.tab+8*(Ps.length+(Rs.length+RP-1)/RP*((Cs.length+CP-1)/CP)) ≤ lim.space)
    (h46 : σ.loc 46 = Rs.length) (h51 : σ.loc 51 = rbase) (h26 : σ.loc 26 = RP)
    (h39 : σ.loc 39 = Cs.length) (h38 : σ.loc 38 = cp) (h24 : σ.loc 24 = dd) (h45 : σ.loc 45 = gp)
    (h27 : σ.loc 27 = CP) (hRP : 0 < RP) (hCP : 0 < CP)
    (hrows : ∀ a (h : a < Rs.length), μ0 (rbase+a) = Rs[a]) (hrb : rbase+Rs.length ≤ c.fr)
    (lr : oracleLightDenseSpan live0 rbase Rs.length)
    (hcols : ∀ b (h : b < Cs.length), Seg μ0 (cp+3*b)
      [(Cs[b].1 : ℤ),(Cs[b].2.1 : ℤ),(Cs[b].2.2 : ℤ)]) (hcb : cp+3*Cs.length ≤ c.fr)
    (lc : oracleLightDenseSpan live0 cp (3*Cs.length))
    (hgw : Seg σ.mem gp gw) (hgl : gw.length = 10) (hg1 : c.gbase ≤ gp) (hg2 : gp+10 ≤ G)
    (hGt : G ≤ c.tab) (lg : oracleLightDenseSpan r gp 10) :
    IEnds lim P d (.while (k 0 <' v 46) l2wjRow) σ r
      (l2wjRowTime ((Rs.length+RP-1)/RP) ((Cs.length+CP-1)/CP))
      (fun σ' r' => L2wjSt c μ0 live0 σ' r' (Ps ++ l2wjRowJobs Rs Cs RP CP dd gw) G ∧
        (∀ y, (y < 46 ∨ 52 < y) → σ'.loc y = σ.loc y) ∧
        (∀ z < c.tab, σ'.mem z = σ.mem z) ∧ r ⊆ r') := by
  have hft := c.fr_le_tab
  have hW : ∀ z ≤ lim.space, (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hsp
  set nI := (Rs.length+RP-1)/RP with hnI
  set nJ := (Cs.length+CP-1)/CP with hnJ
  have hmulI := l2wj_nchunk_mul (L := Rs.length) hRP
  have hzero : (0 : ℤ) ≤ lim.word := hW 0 (Nat.zero_le _)
  have ht : l2wjRowTime nI nJ = ∑ i ∈ Finset.range nI, ((k 0 <' v 46).cost+1+(fun _ => l2wjColTime nJ+30) i) +
      ((k 0 <' v 46).cost+1) := by
    rw [l2wj_sum_const]; simp only [l2wjRowTime,Cond.cost,Expr.cost]; ring
  rw [ht]
  refine IEnds.whileVar (L2wjRowInv c μ0 live0 σ r Ps G Rs Cs rbase RP CP dd gw) nI
    (fun _ => l2wjColTime nJ+30)
    ⟨by simpa using st,fun _ _ => rfl,by simp [h46],by simp [h51],fun _ _ => rfl,le_rfl⟩ ?_ ?_
  · intro i σ1 r1 hi ⟨i1,i2,i3,i4,i5,i6⟩
    have hiR : i*RP < Rs.length := (l2wj_nchunk hRP).mp hi
    have hmin : min Rs.length (i*RP) = i*RP := Nat.min_eq_right hiR.le
    rw [hmin] at i3 i4
    obtain ⟨cs1,cs2,cs3⟩ := ESR.lt_cond (lim := lim) (r := r1) (σ := σ1)
      (ESR.const (n := 0) hzero) (ESR.var i3)
    refine ⟨cs1,cs2.mpr (by push_cast; omega),cs3,?_⟩
    have hlen : (Ps ++ (List.range i).flatMap fun i =>
        l2wjColJobs ((Rs.drop (i*RP)).take RP) Cs CP dd gw).length = Ps.length+i*nJ := by
      rw [List.length_append,l2wj_flatMap_len (α := ℕ) _ fun i => l2wjColJobs_len _ _ _ _ _]
    have hinJ : (i+1)*nJ ≤ nI*nJ := Nat.mul_le_mul_right _ hi
    rw [add_mul,one_mul] at hinJ
    unfold l2wjRow
    have l26 : σ1.loc 26 = RP := by rw [i2 26 (by omega),h26]
    refine IEnds.seq 6 (l2wj_min_iends (x := 47) i3 l26) ?_ (by omega)
    rintro σ2 r2 ⟨a1,a2,a3,a4⟩
    rw [a4]
    have l2 : ∀ y, (y < 46 ∨ 52 < y) → σ2.loc y = σ.loc y := fun y hy => by
      rw [a2 y (by omega)]; exact i2 y hy
    have hst2 := i1
    obtain ⟨s1,s2,s3,s4,s5,s6⟩ := i1
    refine IEnds.setG (ESR.var (l2 39 (by omega) ▸ h39 : σ2.loc 39 = Cs.length))
      (by simp [Expr.cost]) fun σ3 b1 b2 b3 => ?_
    refine IEnds.setG (ESR.var (by rw [b2 38 (by omega),l2 38 (by omega)]; exact h38 :
      σ3.loc 38 = ((cp : ℕ) : ℤ))) (by simp [Expr.cost]) fun σ4 c1 c2 c3 => ?_
    set Rc := (Rs.drop (i*RP)).take RP with hRc
    have hRcl : Rc.length = min RP (Rs.length-i*RP) := l2wj_chunk_len _ _ _
    have hst4 : L2wjSt c μ0 live0 σ4 r1 (Ps ++ (List.range i).flatMap fun i =>
        l2wjColJobs ((Rs.drop (i*RP)).take RP) Cs CP dd gw) G :=
      ⟨s1.keep fun y hy => by rw [c2 y (by omega),b2 y (by omega),a2 y (by omega)],
        by rw [c2 50 (by omega),b2 50 (by omega),a2 50 (by omega),s2],
        fun z hz => by rw [c3,b3,a3]; exact s3 z hz,s4,by rw [c3,b3,a3]; exact s5,s6⟩
    have l4 : ∀ y, (y < 46 ∨ 52 < y) → σ4.loc y = σ.loc y := fun y hy => by
      rw [c2 y (by omega),b2 y (by omega)]; exact l2 y hy
    have m4 : ∀ z < c.tab, σ4.mem z = σ.mem z := fun z hz => by rw [c3,b3,a3]; exact i5 z hz
    refine IEnds.seq (l2wjColTime nJ) (l2wjCols_iends (Rc := Rc) (Cs := Cs) (CP := CP) (dd := dd)
      (gw := gw) (rpp := rbase+i*RP) (cp := cp) (gp := gp) hst4 hsp (by rw [hlen]; nlinarith)
      (by rw [c2 48 (by omega),b1]) c1
      (by rw [c2 47 (by omega),b2 47 (by omega),a1,hRcl,Nat.min_comm])
      (by rw [c2 51 (by omega),b2 51 (by omega),a2 51 (by omega),i4])
      (by rw [l4 24 (by omega),h24]) (by rw [l4 45 (by omega),h45]) (by rw [l4 27 (by omega),h27])
      hCP (fun a ha => ?_) ?_ ?_ hcols hcb lc
      (l2wj_seg_congr hgw fun j hj => by rw [m4 _ (by rw [hgl] at hj; omega)]) hgl hg1 hg2 hGt
      (l2wj_span_mono lg i6)) ?_ (by simp only [Expr.cost]; omega)
    · have ha' : a < min RP (Rs.length-i*RP) := lt_of_lt_of_eq ha hRcl
      have e : Rc[a] = Rs[i*RP+a]'(by omega) := by
        simp only [hRc,List.getElem_take,List.getElem_drop]
      rw [e,show rbase+i*RP+a = rbase+(i*RP+a) by ring]
      exact hrows _ _
    · rw [hRcl]; have := Nat.min_le_right RP (Rs.length-i*RP); omega
    · rw [hRcl]
      intro j h1 h2
      have := Nat.min_le_right RP (Rs.length-i*RP)
      have e := lr ((i*RP : ℕ)+j) (by omega) (by push_cast at h2 ⊢; omega)
      push_cast at e ⊢; rwa [add_assoc]
    rintro σ5 r5 ⟨e1,e2,e3,e4⟩
    have hnr : σ5.loc 47 = ((min (Rs.length-i*RP) RP : ℕ) : ℤ) := by
      rw [e2 47 (by omega) (by omega) (by omega) (by omega),c2 47 (by omega),b2 47 (by omega),a1]
    have e46 : σ5.loc 46 = ((Rs.length-i*RP : ℕ) : ℤ) := by
      rw [e2 46 (by omega) (by omega) (by omega) (by omega),c2 46 (by omega),b2 46 (by omega),
        a2 46 (by omega),i3]
    have e51 : σ5.loc 51 = ((rbase+i*RP : ℕ) : ℤ) := by
      rw [e2 51 (by omega) (by omega) (by omega) (by omega),c2 51 (by omega),b2 51 (by omega),
        a2 51 (by omega),i4]
    have hm1 := Nat.min_le_left (Rs.length-i*RP) RP
    have hm2 := Nat.min_le_right (Rs.length-i*RP) RP
    refine IEnds.setG (ESR.subN (ESR.var e46) (ESR.var hnr) hm1 (hW _ (by omega)))
      (by simp [Expr.cost]) fun σ6 d1 d2 d3 => ?_
    have hE : ESR lim σ6 r5 (v 51 +' v 47) ((rbase+i*RP+min (Rs.length-i*RP) RP : ℕ) : ℤ) :=
      ESR.addN (ESR.var (by rw [d2 51 (by omega)]; exact e51))
        (ESR.var (by rw [d2 47 (by omega)]; exact hnr)) (hW _ (by omega))
    refine IEnds.set hE.1 hE.2.2 (by simp [Expr.cost]) ?_
    rw [hE.2.1]
    have hmin' : min Rs.length ((i+1)*RP) = i*RP+min (Rs.length-i*RP) RP := by
      rw [add_mul,one_mul]; omega
    refine ⟨⟨e1.1.keep fun y hy => by simp only [Function.update_apply]; rw [if_neg (by omega),d2 y (by omega)],
      by simp only [Function.update_apply]; rw [if_neg (by omega),d2 50 (by omega),e1.2.1,
        List.range_succ,List.flatMap_append,List.flatMap_singleton,← List.append_assoc],
      fun z hz => by simp only; rw [d3]; exact e1.2.2.1 z hz,e1.2.2.2.1,?_,e1.2.2.2.2.2⟩,
      fun y hy => ?_,?_,?_,fun z hz => ?_,i6.trans e4⟩
    · simp only
      rw [d3,List.range_succ,List.flatMap_append,List.flatMap_singleton,← List.append_assoc]
      exact e1.2.2.2.2.1
    · simp only [Function.update_apply]
      rw [if_neg (by omega),d2 y (by omega),e2 y (by omega) (by omega) (by omega) (by omega)]
      exact l4 y hy
    · simp only [Function.update_apply]; rw [if_neg (by omega),d1,hmin']; push_cast; omega
    · simp only [Function.update_apply,if_pos rfl]; rw [hmin']; push_cast; ring
    · simp only; rw [d3,e3 z hz]; exact m4 z hz
  · intro σ1 r1 ⟨i1,i2,i3,i4,i5,i6⟩
    have hmin : min Rs.length (nI*RP) = Rs.length := Nat.min_eq_left hmulI
    rw [hmin] at i3
    obtain ⟨cs1,cs2,cs3⟩ := ESR.lt_cond (lim := lim) (r := r1) (σ := σ1)
      (ESR.const (n := 0) hzero) (ESR.var i3)
    refine ⟨cs1,fun h => by have := cs2.mp h; push_cast at this; omega,cs3,?_,i2,i5,i6⟩
    simpa [l2wjRowJobs] using i1

/-- The slot expression has the slot as value. -/
theorem l2wjSlotE_esr {σ : State} {r : Set ℤ} {rem τ b run : ℕ} (hR : c.Regs σ)
    (hsp : (lim.space : ℤ) ≤ lim.word) (hroom : c.tab ≤ lim.space)
    (h21 : σ.loc 21 = rem) (h34 : σ.loc 34 = τ) (h40 : σ.loc 40 = b) (h44 : σ.loc 44 = run)
    (hrem : rem ≤ c.Mh) (hτ : τ < 4*c.k) (hb : b < c.N) (hrun : run < c.runs) :
    ESR lim σ r l2wjSlotE ((c.slot rem τ b run : ℕ) : ℤ) := by
  have hW : ∀ z ≤ lim.space, (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hsp
  have hst := c.slot_le_tab hrem hτ hb hrun
  have hN : 1 ≤ c.N := by omega
  have hr1 : 1 ≤ c.runs := by unfold L2wjCfg.runs; omega
  set A := rem*(4*c.k)+τ
  have hA : A ≤ A*c.N := Nat.le_mul_of_pos_right _ hN
  set B := A*c.N+b
  have hB : B ≤ B*c.runs := Nat.le_mul_of_pos_right _ hr1
  set C := B*c.runs+run
  have hslot : c.slot rem τ b run = c.gbase+10*C := rfl
  have h4k : 4*c.k ≤ c.tab := by
    have h1 : 4*c.k ≤ (c.Mh+1)*(4*c.k) := Nat.le_mul_of_pos_left _ (by omega)
    have h2 : (c.Mh+1)*(4*c.k) ≤ (c.Mh+1)*(4*c.k)*c.N := Nat.le_mul_of_pos_right _ hN
    have h3 : (c.Mh+1)*(4*c.k)*c.N ≤ (c.Mh+1)*(4*c.k)*c.N*c.runs := Nat.le_mul_of_pos_right _ hr1
    have : c.tab = c.gbase+10*((c.Mh+1)*(4*c.k)*c.N*c.runs) := rfl
    omega
  have hRk : rem*(4*c.k) ≤ A := Nat.le_add_right _ _
  rw [hslot]
  exact ESR.addN (ESR.var hR.l17) (ESR.mulN (ESR.const (hW 10 (by omega)))
    (ESR.addN (ESR.mulN (ESR.addN (ESR.mulN (ESR.addN (ESR.mulN (ESR.var h21)
      (ESR.mulN (ESR.const (hW 4 (by omega))) (ESR.var hR.l9) (hW _ (by omega))) (hW _ (by omega)))
      (ESR.var h34) (hW _ (by omega))) (ESR.var hR.l6) (hW _ (by omega))) (ESR.var h40)
      (hW _ (by omega))) (ESR.var hR.l15) (hW _ (by omega))) (ESR.var h44) (hW _ (by omega)))
    (hW _ (by omega))) (hW _ (by omega))

set_option maxHeartbeats 16000000 in
theorem l2wjItem_iends {σ : State} {r : Set ℤ} {Ps : List L2wjRaw} {G : ℕ} {Rs : List ℕ}
    {Cs : List (ℕ × ℕ × ℕ)} {RP CP dd rem τ b run q πp o0 cp st : ℕ} {sw ow : ℤ}
    (sT : L2wjSt c μ0 live0 σ r Ps G) (hsp : (lim.space : ℤ) ≤ lim.word)
    (hroom : c.tab+8*(Ps.length+(Rs.length+RP-1)/RP*((Cs.length+CP-1)/CP)) ≤ lim.space)
    (h21 : σ.loc 21 = rem) (h34 : σ.loc 34 = τ) (h40 : σ.loc 40 = b) (h44 : σ.loc 44 = run)
    (h42 : σ.loc 42 = Rs.length) (h35 : σ.loc 35 = πp) (h41 : σ.loc 41 = o0) (h43 : σ.loc 43 = q)
    (h31 : σ.loc 31 = sw) (h32 : σ.loc 32 = ow) (h33 : σ.loc 33 = st)
    (h39 : σ.loc 39 = Cs.length) (h38 : σ.loc 38 = cp) (h24 : σ.loc 24 = dd) (h26 : σ.loc 26 = RP)
    (h27 : σ.loc 27 = CP)
    (hrem : rem ≤ c.Mh) (hτ : τ < 4*c.k) (hb : b < c.N) (hrun : run < c.runs)
    (hG : G ≤ c.slot rem τ b run) (hq : q < c.N)
    (htl : ∀ j < c.S, ((c.pt+q*c.S+j : ℕ) : ℤ) ∈ live0) (htb : c.pt+c.N*c.S ≤ c.fr)
    (hRP : 0 < RP) (hCP : 0 < CP)
    (hrows : ∀ a (h : a < Rs.length), μ0 (πp+o0+a) = Rs[a]) (hrb : πp+o0+Rs.length ≤ c.fr)
    (lr : oracleLightDenseSpan live0 (πp+o0) Rs.length)
    (hcols : ∀ b (h : b < Cs.length), Seg μ0 (cp+3*b)
      [(Cs[b].1 : ℤ),(Cs[b].2.1 : ℤ),(Cs[b].2.2 : ℤ)]) (hcb : cp+3*Cs.length ≤ c.fr)
    (lc : oracleLightDenseSpan live0 cp (3*Cs.length)) :
    IEnds lim P d l2wjItem σ r (l2wjItemTime ((Rs.length+RP-1)/RP) ((Cs.length+CP-1)/CP))
      (fun σ' r' => L2wjSt c μ0 live0 σ' r'
        (Ps ++ l2wjRowJobs Rs Cs RP CP dd (c.gwOf μ0 q run sw ow rem st τ)) (c.slot rem τ b run+10) ∧
        (∀ y, (y < 45 ∨ 52 < y) → σ'.loc y = σ.loc y) ∧ r ⊆ r') := by
  have hft := c.fr_le_tab
  have hW : ∀ z ≤ lim.space, (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hsp
  have hst := c.slot_le_tab hrem hτ hb hrun
  have hR := sT.1
  unfold l2wjItem
  refine IEnds.setG (l2wjSlotE_esr hR hsp (by omega) h21 h34 h40 h44 hrem hτ hb hrun)
    (by simp [Expr.cost,l2wjSlotE,l2wjItemTime]) fun σ1 a1 a2 a3 => ?_
  have st1 : L2wjSt c μ0 live0 σ1 r Ps G := by
    obtain ⟨s1,s2,s3,s4,s5,s6⟩ := sT
    exact ⟨s1.keep fun y hy => a2 y (by omega),by rw [a2 50 (by omega),s2],
      fun z hz => by rw [a3]; exact s3 z hz,s4,by rw [a3]; exact s5,s6⟩
  have l1 : ∀ y, y ≠ 45 → σ1.loc y = σ.loc y := a2
  refine IEnds.seq 90 (l2wjGroup_iends (gp := c.slot rem τ b run) (q := q) (run := run) (rem := rem)
    (st := st) (τ := τ) (sw := sw) (ow := ow) st1 hsp (by omega) a1 (by rw [l1 43 (by omega),h43])
    (by rw [l1 44 (by omega),h44]) (by rw [l1 31 (by omega),h31]) (by rw [l1 32 (by omega),h32])
    (by rw [l1 21 (by omega),h21]) (by rw [l1 33 (by omega),h33]) (by rw [l1 34 (by omega),h34])
    hq hτ htl htb hG hst) ?_ (by simp [Expr.cost,l2wjSlotE,l2wjItemTime])
  rintro σ2 r2 ⟨g1,g2,g3,g4,g5,g6⟩
  have l2 : ∀ y, y ≠ 45 → σ2.loc y = σ.loc y := fun y hy => by rw [g4]; exact l1 y hy
  refine IEnds.setG (ESR.var (by rw [l2 42 (by omega),h42] : σ2.loc 42 = ((Rs.length : ℕ) : ℤ)))
    (by simp [Expr.cost,l2wjSlotE,l2wjItemTime]) fun σ3 b1 b2 b3 => ?_
  have hE : ESR lim σ3 r2 (v 35 +' v 41) ((πp+o0 : ℕ) : ℤ) :=
    ESR.addN (ESR.var (by rw [b2 35 (by omega),l2 35 (by omega),h35]))
      (ESR.var (by rw [b2 41 (by omega),l2 41 (by omega),h41])) (hW _ (by omega))
  refine IEnds.setG hE (by simp [Expr.cost,l2wjSlotE,l2wjItemTime]) fun σ4 c1 c2 c3 => ?_
  have l4 : ∀ y, y ≠ 45 → y ≠ 46 → y ≠ 51 → σ4.loc y = σ.loc y := fun y h1 h2 h3 => by
    rw [c2 y h3,b2 y h2]; exact l2 y h1
  have st4 : L2wjSt c μ0 live0 σ4 r2 Ps (c.slot rem τ b run+10) := by
    obtain ⟨s1,s2,s3,s4,s5,s6⟩ := g1
    exact ⟨s1.keep fun y hy => by rw [c2 y (by omega),b2 y (by omega)],
      by rw [c2 50 (by omega),b2 50 (by omega),s2],
      fun z hz => by rw [c3,b3]; exact s3 z hz,s4,by rw [c3,b3]; exact s5,s6⟩
  refine IEnds.mono (l2wjRows_iends (Rs := Rs) (Cs := Cs) (RP := RP) (CP := CP) (dd := dd)
    (gw := c.gwOf μ0 q run sw ow rem st τ) (rbase := πp+o0) (cp := cp) (gp := c.slot rem τ b run)
    st4 hsp hroom (by rw [c2 46 (by omega),b1]) c1 (by rw [l4 26 (by omega) (by omega) (by omega),h26])
    (by rw [l4 39 (by omega) (by omega) (by omega),h39]) (by rw [l4 38 (by omega) (by omega) (by omega),h38])
    (by rw [l4 24 (by omega) (by omega) (by omega),h24])
    (by rw [c2 45 (by omega),b2 45 (by omega),g4,a1])
    (by rw [l4 27 (by omega) (by omega) (by omega),h27]) hRP hCP hrows hrb lr hcols hcb lc
    (by rw [c3,b3]; exact g2) (by simp [L2wjCfg.gwOf]) (by unfold L2wjCfg.slot; omega) le_rfl hst g3)
    (by simp [Expr.cost,l2wjSlotE,l2wjItemTime]) ?_
  rintro σ5 r5 ⟨e1,e2,e3,e4⟩
  refine ⟨e1,fun y hy => ?_,g6.trans e4⟩
  rw [e2 y (by omega)]
  exact l4 y (by omega) (by omega) (by omega)

end Loops

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_IJobsBkt` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 index stage, jobs: the input tables read through the memory, the run loop and one bucket
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace L2wjCfg

variable (c : L2wjCfg)

/-! ## The input tables -/

/-- Bucket header `[πp, nb, op]` of round `τ` at `bt+3τ`. -/
def πp (μ : ℕ → ℤ) (τ : ℕ) : ℕ := l2wjW μ (c.bt+3*τ)
def nb (μ : ℕ → ℤ) (τ : ℕ) : ℕ := l2wjW μ (c.bt+3*τ+1)
def op (μ : ℕ → ℤ) (τ : ℕ) : ℕ := l2wjW μ (c.bt+3*τ+2)
/-- Offset `b` of round `τ`. -/
def off (μ : ℕ → ℤ) (τ b : ℕ) : ℕ := l2wjW μ (c.op μ τ+b)
/-- First pair of bucket `b`. -/
def q0 (μ : ℕ → ℤ) (τ b : ℕ) : ℕ := l2wjW μ (c.πp μ τ+c.off μ τ b)
/-- Class header address of `(rem, u)`. -/
def kap (rem u : ℕ) : ℕ := c.ct+2*(rem+(c.Mh+1)*u)
def cpo (μ : ℕ → ℤ) (rem u : ℕ) : ℕ := l2wjW μ (c.kap rem u)
def clen (μ : ℕ → ℤ) (rem u : ℕ) : ℕ := l2wjW μ (c.kap rem u+1)
/-- The class list of `(rem, u)` read from the memory. -/
def colsM (μ : ℕ → ℤ) (rem u : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (c.clen μ rem u)).map fun b =>
    (l2wjW μ (c.cpo μ rem u+3*b),l2wjW μ (c.cpo μ rem u+3*b+1),l2wjW μ (c.cpo μ rem u+3*b+2))
/-- The side and opposite-axis words of round `τ`. -/
def sideW (τ : ℕ) : ℤ := if τ/c.k < 2 then 0 else 1
def oppW (τ : ℕ) : ℤ := ((τ/c.k : ℕ) : ℤ)-2*c.sideW τ

/-- The jobs of item `(rem, τ, b, run)` (depth data `dd, RP, CP` of `rem`). -/
def itemJobs (μ : ℕ → ℤ) (dd RP CP rem τ b run : ℕ) : List L2wjRaw :=
  l2wjRowJobs (l2wjRows μ c.bt τ b) (c.colsM μ rem (τ/c.k)) RP CP dd
    (c.gwOf μ (c.q0 μ τ b) run (c.sideW τ) (c.oppW τ) rem (τ%c.k) τ)

/-- The jobs of bucket `b`. -/
def bJobs (μ : ℕ → ℤ) (dd RP CP rem τ b : ℕ) : List L2wjRaw :=
  (List.range c.runs).flatMap (c.itemJobs μ dd RP CP rem τ b)

/-- What the jobs body needs from the input tables (below `fr`, live, nonnegative). -/
structure InOk (μ : ℕ → ℤ) (live : Set ℤ) : Prop where
  hdr : ∀ τ < 4*c.k, ∀ i < 3, 0 ≤ μ (c.bt+3*τ+i) ∧ ((c.bt+3*τ+i : ℕ) : ℤ) ∈ live
  hdrb : c.bt+12*c.k ≤ c.fr
  offs : ∀ τ < 4*c.k, ∀ b ≤ c.nb μ τ, 0 ≤ μ (c.op μ τ+b) ∧ ((c.op μ τ+b : ℕ) : ℤ) ∈ live
  offb : ∀ τ < 4*c.k, c.op μ τ+c.nb μ τ+1 ≤ c.fr
  off0 : ∀ τ < 4*c.k, c.off μ τ 0 = 0
  offN : ∀ τ < 4*c.k, c.off μ τ (c.nb μ τ) = c.N
  offinc : ∀ τ < 4*c.k, ∀ b < c.nb μ τ, c.off μ τ b < c.off μ τ (b+1)
  perm : ∀ τ < 4*c.k, ∀ i < c.N, 0 ≤ μ (c.πp μ τ+i) ∧ ((c.πp μ τ+i : ℕ) : ℤ) ∈ live ∧
    l2wjW μ (c.πp μ τ+i) < c.N
  permb : ∀ τ < 4*c.k, c.πp μ τ+c.N ≤ c.fr
  cls : ∀ rem ≤ c.Mh, ∀ u < 4, 0 ≤ μ (c.kap rem u) ∧ 0 ≤ μ (c.kap rem u+1) ∧
    ((c.kap rem u : ℕ) : ℤ) ∈ live ∧ ((c.kap rem u+1 : ℕ) : ℤ) ∈ live
  clsb : c.ct+2*(4*(c.Mh+1)) ≤ c.fr
  clsd : ∀ rem ≤ c.Mh, ∀ u < 4, c.cpo μ rem u+3*c.clen μ rem u ≤ c.fr ∧
    ∀ j < 3*c.clen μ rem u, 0 ≤ μ (c.cpo μ rem u+j) ∧ ((c.cpo μ rem u+j : ℕ) : ℤ) ∈ live
  tab : ∀ q < c.N, ∀ j < c.S, ((c.pt+q*c.S+j : ℕ) : ℤ) ∈ live
  tabb : c.pt+c.N*c.S ≤ c.fr

variable {c}

theorem l2wjW_eq {μ : ℕ → ℤ} {z : ℕ} (h : 0 ≤ μ z) : μ z = (l2wjW μ z : ℤ) := by
  simp [l2wjW,Int.toNat_of_nonneg h]

theorem InOk.off_mono {μ : ℕ → ℤ} {live : Set ℤ} (h : c.InOk μ live) {τ : ℕ} (hτ : τ < 4*c.k)
    {b b' : ℕ} (hb : b ≤ b') (hb' : b' ≤ c.nb μ τ) : c.off μ τ b ≤ c.off μ τ b' :=
  l2wj_off_mono (h.offinc τ hτ) hb hb'

theorem InOk.off_le {μ : ℕ → ℤ} {live : Set ℤ} (h : c.InOk μ live) {τ : ℕ} (hτ : τ < 4*c.k)
    {b : ℕ} (hb : b ≤ c.nb μ τ) : c.off μ τ b ≤ c.N := by
  rw [← h.offN τ hτ]; exact h.off_mono hτ hb le_rfl

theorem InOk.nb_le {μ : ℕ → ℤ} {live : Set ℤ} (h : c.InOk μ live) {τ : ℕ} (hτ : τ < 4*c.k) :
    c.nb μ τ ≤ c.N := by
  have : ∀ b ≤ c.nb μ τ, b ≤ c.off μ τ b := by
    intro b hb
    induction b with
    | zero => exact Nat.zero_le _
    | succ b ih => have := h.offinc τ hτ b (by omega); have := ih (by omega); omega
  have := this _ le_rfl
  rw [h.offN τ hτ] at this; exact this

/-- The rows of bucket `b` sit at `πp+off b`. -/
theorem InOk.rows {μ : ℕ → ℤ} {live : Set ℤ} (h : c.InOk μ live) {τ b : ℕ} (hτ : τ < 4*c.k)
    (hb : b < c.nb μ τ) :
    (l2wjRows μ c.bt τ b).length = c.off μ τ (b+1)-c.off μ τ b ∧
    (∀ a (ha : a < (l2wjRows μ c.bt τ b).length),
      μ (c.πp μ τ+c.off μ τ b+a) = ((l2wjRows μ c.bt τ b)[a] : ℤ)) ∧
    c.πp μ τ+c.off μ τ b+(l2wjRows μ c.bt τ b).length ≤ c.fr ∧
    oracleLightDenseSpan live (c.πp μ τ+c.off μ τ b) (l2wjRows μ c.bt τ b).length := by
  have hl : (l2wjRows μ c.bt τ b).length = c.off μ τ (b+1)-c.off μ τ b := by simp [l2wjRows,off,op]
  have h1 := h.off_le hτ (b := b+1) (by omega)
  have h2 := h.offinc τ hτ b hb
  have hpb := h.permb τ hτ
  refine ⟨hl,fun a ha => ?_,by rw [hl]; omega,fun i h1' h2' => ?_⟩
  · rw [hl] at ha
    have hp := h.perm τ hτ (c.off μ τ b+a) (by omega)
    rw [show c.πp μ τ+c.off μ τ b+a = c.πp μ τ+(c.off μ τ b+a) by ring,l2wjW_eq hp.1]
    simp [l2wjRows,πp,off,op]
  · obtain ⟨i,rfl⟩ := Int.eq_ofNat_of_zero_le h1'
    rw [hl] at h2'
    have hp := h.perm τ hτ (c.off μ τ b+i) (by push_cast at h2'; omega)
    push_cast at hp ⊢
    rw [add_assoc]; exact hp.2.1

/-- The class list of `(rem, u)` sits at `cpo`. -/
theorem InOk.cols {μ : ℕ → ℤ} {live : Set ℤ} (h : c.InOk μ live) {rem u : ℕ} (hrem : rem ≤ c.Mh)
    (hu : u < 4) :
    (c.colsM μ rem u).length = c.clen μ rem u ∧
    (∀ b (hb : b < (c.colsM μ rem u).length), Seg μ (c.cpo μ rem u+3*b)
      [((c.colsM μ rem u)[b].1 : ℤ),((c.colsM μ rem u)[b].2.1 : ℤ),((c.colsM μ rem u)[b].2.2 : ℤ)]) ∧
    c.cpo μ rem u+3*(c.colsM μ rem u).length ≤ c.fr ∧
    oracleLightDenseSpan live (c.cpo μ rem u) (3*(c.colsM μ rem u).length) := by
  have hl : (c.colsM μ rem u).length = c.clen μ rem u := by simp [colsM]
  obtain ⟨hb,hd⟩ := h.clsd rem hrem u hu
  refine ⟨hl,fun b hb' => ?_,by rw [hl]; exact hb,fun i h1 h2 => ?_⟩
  · rw [hl] at hb'
    intro i hi
    simp only [List.length_cons,List.length_nil] at hi
    have e : ∀ j < 3, μ (c.cpo μ rem u+3*b+j) = (l2wjW μ (c.cpo μ rem u+3*b+j) : ℤ) := fun j hj => by
      have := (hd (3*b+j) (by omega)).1
      rw [← add_assoc] at this
      exact l2wjW_eq this
    interval_cases i
    · simpa [colsM] using e 0 (by omega)
    · simpa [colsM] using e 1 (by omega)
    · simpa [colsM] using e 2 (by omega)
  · obtain ⟨i,rfl⟩ := Int.eq_ofNat_of_zero_le h1
    rw [hl] at h2
    have := (hd i (by push_cast at h2; omega)).2
    push_cast at this ⊢; exact this

end L2wjCfg

section Loops

variable {lim : Limits} {P : Program} {d : ℕ} {c : L2wjCfg} {μ0 : ℕ → ℤ} {live0 : Set ℤ}

/-- The time of one bucket. -/
def l2wjBktTime (runs nI nJ : ℕ) : ℕ := runs*(l2wjItemTime nI nJ+8)+30

set_option maxHeartbeats 16000000 in
theorem l2wjBkt_iends {σ : State} {r : Set ℤ} {Ps : List L2wjRaw} {G dd RP CP rem τ b : ℕ}
    (sT : L2wjSt c μ0 live0 σ r Ps G) (inp : c.InOk μ0 live0) (hsp : (lim.space : ℤ) ≤ lim.word)
    (hroom : c.tab+8*(Ps.length+(c.bJobs μ0 dd RP CP rem τ b).length) ≤ lim.space)
    (h21 : σ.loc 21 = rem) (h34 : σ.loc 34 = τ) (h40 : σ.loc 40 = b)
    (h35 : σ.loc 35 = c.πp μ0 τ) (h37 : σ.loc 37 = c.op μ0 τ)
    (h31 : σ.loc 31 = c.sideW τ) (h32 : σ.loc 32 = c.oppW τ) (h33 : σ.loc 33 = ((τ%c.k : ℕ) : ℤ))
    (h39 : σ.loc 39 = c.clen μ0 rem (τ/c.k)) (h38 : σ.loc 38 = c.cpo μ0 rem (τ/c.k))
    (h24 : σ.loc 24 = dd) (h26 : σ.loc 26 = RP) (h27 : σ.loc 27 = CP)
    (hrem : rem ≤ c.Mh) (hτ : τ < 4*c.k) (hb : b < c.nb μ0 τ) (hG : G ≤ c.slot rem τ b 0)
    (hRP : 0 < RP) (hCP : 0 < CP) :
    IEnds lim P d l2wjBkt σ r
      (l2wjBktTime c.runs ((c.off μ0 τ (b+1)-c.off μ0 τ b+RP-1)/RP)
        ((c.clen μ0 rem (τ/c.k)+CP-1)/CP))
      (fun σ' r' => L2wjSt c μ0 live0 σ' r' (Ps ++ c.bJobs μ0 dd RP CP rem τ b)
        (c.slot rem τ (b+1) 0) ∧ (∀ y, (y < 41 ∨ 52 < y) → σ'.loc y = σ.loc y) ∧ r ⊆ r') := by
  have hft := c.fr_le_tab
  have hW : ∀ z ≤ lim.space, (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hsp
  have hR := sT.1
  have hk : 0 < c.k := by omega
  have hu : τ/c.k < 4 := (Nat.div_lt_iff_lt_mul hk).mpr (by omega)
  have hnbN := inp.nb_le hτ
  have hbN : b < c.N := by omega
  obtain ⟨rl,rv,rb,rlive⟩ := inp.rows hτ hb
  obtain ⟨cl,cv,cb,clive⟩ := inp.cols hrem hu
  have hof := inp.offs τ hτ b (by omega)
  have hof1 := inp.offs τ hτ (b+1) (by omega)
  have hob := inp.offb τ hτ
  have hoN := inp.off_le hτ (b := b+1) (by omega)
  have hinc := inp.offinc τ hτ b hb
  have hpb := inp.permb τ hτ
  have hq := inp.perm τ hτ (c.off μ0 τ b) (by omega)
  set nI := (c.off μ0 τ (b+1)-c.off μ0 τ b+RP-1)/RP
  set nJ := (c.clen μ0 rem (τ/c.k)+CP-1)/CP
  have hmem := sT.2.2.1
  have hlive := sT.2.2.2.1
  unfold l2wjBkt
  -- o0 = off b
  have e41 : ESR lim σ r (M (v 37 +' v 40)) ((c.off μ0 τ b : ℕ) : ℤ) :=
    ESR.load (ESR.addN (ESR.var h37) (ESR.var h40) (hW _ (by omega))) (by omega)
      (by rw [hmem _ (by omega)]; exact L2wjCfg.l2wjW_eq hof.1) (hlive hof.2)
  refine IEnds.setG e41 (by simp [Expr.cost,l2wjBktTime]) fun σ1 a1 a2 a3 => ?_
  have e42 : ESR lim σ1 r (M (v 37 +' v 40 +' k 1) -' v 41)
      (((c.off μ0 τ (b+1)-c.off μ0 τ b : ℕ) : ℤ)) :=
    ESR.subN (ESR.load (ESR.addN (ESR.addN (ESR.var (by rw [a2 37 (by omega),h37]))
      (ESR.var (by rw [a2 40 (by omega),h40])) (hW _ (by omega))) (ESR.const (hW 1 (by omega)))
      (hW _ (by omega))) (by omega) (by rw [a3,hmem _ (by omega),add_assoc]; exact L2wjCfg.l2wjW_eq hof1.1)
      (by rw [add_assoc]; exact hlive hof1.2)) (ESR.var a1) hinc.le (hW _ (by omega))
  refine IEnds.setG e42 (by simp [Expr.cost,l2wjBktTime]) fun σ2 b1 b2 b3 => ?_
  have e43 : ESR lim σ2 r (M (v 35 +' v 41)) ((c.q0 μ0 τ b : ℕ) : ℤ) :=
    ESR.load (ESR.addN (ESR.var (by rw [b2 35 (by omega),a2 35 (by omega),h35]))
      (ESR.var (by rw [b2 41 (by omega),a1])) (hW _ (by omega))) (by omega)
      (by rw [b3,a3,hmem _ (by omega)]; exact L2wjCfg.l2wjW_eq hq.1) (hlive hq.2.1)
  refine IEnds.setG e43 (by simp [Expr.cost,l2wjBktTime]) fun σ3 c1 c2 c3 => ?_
  have l3 : ∀ y, y ≠ 41 → y ≠ 42 → y ≠ 43 → σ3.loc y = σ.loc y := fun y h1 h2 h3 => by
    rw [c2 y h3,b2 y h2,a2 y h1]
  have st3 : L2wjSt c μ0 live0 σ3 r Ps G := by
    obtain ⟨s1,s2,s3,s4,s5,s6⟩ := sT
    exact ⟨s1.keep fun y hy => l3 y (by omega) (by omega) (by omega),
      by rw [l3 50 (by omega) (by omega) (by omega),s2],
      fun z hz => by rw [c3,b3,a3]; exact s3 z hz,s4,by rw [c3,b3,a3]; exact s5,s6⟩
  have hqN : c.q0 μ0 τ b < c.N := hq.2.2
  have hlenJ : ∀ run, (c.itemJobs μ0 dd RP CP rem τ b run).length = nI*nJ := fun run => by
    simp only [L2wjCfg.itemJobs]; rw [l2wjRowJobs_len,rl,cl]
  have hbl : (c.bJobs μ0 dd RP CP rem τ b).length = c.runs*(nI*nJ) :=
    l2wj_flatMap_len (α := ℕ) _ hlenJ
  rw [hbl] at hroom
  have hrt : l2wjBktTime c.runs nI nJ-((M (v 37 +' v 40)).cost+1)-((M (v 37 +' v 40 +' k 1) -' v 41).cost+1)-
      ((M (v 35 +' v 41)).cost+1) = ∑ j ∈ Finset.range c.runs, ((v 15).cost+(fun _ => l2wjItemTime nI nJ) j+7)+
      (v 15).cost+5+(l2wjBktTime c.runs nI nJ-c.runs*(l2wjItemTime nI nJ+8)-25) := by
    rw [l2wj_sum_const]
    have e : c.runs*((v 15).cost+l2wjItemTime nI nJ+7) = c.runs*(l2wjItemTime nI nJ+8) := by
      simp only [Expr.cost]; ring
    rw [e]; simp only [Expr.cost,l2wjBktTime]; omega
  rw [hrt]
  refine IEnds.mono (IEnds.forVar (i := 44) (hi := v 15) (body := l2wjItem)
    (fun j σ' r' => L2wjSt c μ0 live0 σ' r' (Ps ++ (List.range j).flatMap
      (c.itemJobs μ0 dd RP CP rem τ b)) (c.slot rem τ b j) ∧
      (∀ y, (y < 44 ∨ 52 < y) → σ'.loc y = σ3.loc y) ∧ r ⊆ r')
    c.runs (fun _ => l2wjItemTime nI nJ) ?_ ?_ (fun σ' r' _ h => h) ?_ (hW _ ?_) le_rfl)
    (Nat.le_add_right _ _) ?_
  · obtain ⟨s1,s2,s3,s4,s5,s6⟩ := st3
    refine ⟨⟨s1.keep fun y hy => by dsimp only; exact Function.update_of_ne (by omega) _ _,
      by dsimp only; rw [Function.update_of_ne (by omega),s2]; simp,s3,s4,
      by simpa using s5.mono (fun z _ => rfl) le_rfl hG,s6.trans hG⟩,
      fun y hy => by dsimp only; exact Function.update_of_ne (by omega) _ _,le_rfl⟩
  · intro j σ' r' hj hloc ⟨i1,i2,i3⟩
    have l' : ∀ y, (y < 44 ∨ 52 < y) → y ≠ 41 → y ≠ 42 → y ≠ 43 → σ'.loc y = σ.loc y :=
      fun y hy h1 h2 h3 => by rw [i2 y hy]; exact l3 y h1 h2 h3
    have hlen : (Ps ++ (List.range j).flatMap (c.itemJobs μ0 dd RP CP rem τ b)).length =
        Ps.length+j*(nI*nJ) := by
      rw [List.length_append,l2wj_flatMap_len (α := ℕ) _ hlenJ]
    have hjr : (j+1)*(nI*nJ) ≤ c.runs*(nI*nJ) := Nat.mul_le_mul_right _ hj
    rw [add_mul,one_mul] at hjr
    have hrun : j < c.runs := hj
    refine IEnds.mono (l2wjItem_iends (Rs := l2wjRows μ0 c.bt τ b) (Cs := c.colsM μ0 rem (τ/c.k))
      (RP := RP) (CP := CP) (dd := dd) (rem := rem) (τ := τ) (b := b) (run := j)
      (q := c.q0 μ0 τ b) (πp := c.πp μ0 τ) (o0 := c.off μ0 τ b) (cp := c.cpo μ0 rem (τ/c.k))
      (st := τ%c.k) (sw := c.sideW τ) (ow := c.oppW τ) i1 hsp
      (by rw [hlen,rl,cl]; change c.tab+8*(Ps.length+j*(nI*nJ)+nI*nJ) ≤ lim.space; omega)
      (by rw [l' 21 (by omega) (by omega) (by omega) (by omega),h21])
      (by rw [l' 34 (by omega) (by omega) (by omega) (by omega),h34])
      (by rw [l' 40 (by omega) (by omega) (by omega) (by omega),h40]) hloc
      (by rw [i2 42 (by omega),c2 42 (by omega),b1,rl])
      (by rw [l' 35 (by omega) (by omega) (by omega) (by omega),h35])
      (by rw [i2 41 (by omega),c2 41 (by omega),b2 41 (by omega),a1])
      (by rw [i2 43 (by omega),c1])
      (by rw [l' 31 (by omega) (by omega) (by omega) (by omega),h31])
      (by rw [l' 32 (by omega) (by omega) (by omega) (by omega),h32])
      (by rw [l' 33 (by omega) (by omega) (by omega) (by omega),h33])
      (by rw [l' 39 (by omega) (by omega) (by omega) (by omega),h39,cl])
      (by rw [l' 38 (by omega) (by omega) (by omega) (by omega),h38])
      (by rw [l' 24 (by omega) (by omega) (by omega) (by omega),h24])
      (by rw [l' 26 (by omega) (by omega) (by omega) (by omega),h26])
      (by rw [l' 27 (by omega) (by omega) (by omega) (by omega),h27])
      hrem hτ hbN hrun le_rfl hqN (inp.tab _ hqN) inp.tabb hRP hCP rv rb rlive cv cb clive)
      (by rw [rl,cl]) ?_
    rintro σ'' r'' ⟨e1,e2,e3⟩
    refine ⟨by rw [e2 44 (by omega),hloc],?_,?_,i3.trans e3⟩
    · obtain ⟨s1,s2,s3,s4,s5,s6⟩ := e1
      refine ⟨s1.keep fun y hy => by dsimp only; exact Function.update_of_ne (by omega) _ _,
        by dsimp only; rw [Function.update_of_ne (by omega),s2,List.range_succ,List.flatMap_append,
          List.flatMap_singleton,← List.append_assoc]; rfl,s3,s4,?_,s6⟩
      simp only
      rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,← List.append_assoc]
      have e : c.slot rem τ b j+10 = c.slot rem τ b (j+1) := by unfold L2wjCfg.slot; ring
      rw [← e]
      exact s5
    · intro y hy
      simp only [Function.update_apply]
      rw [if_neg (by omega),e2 y (by omega)]
      exact i2 y hy
  · intro j σ' r' hj hloc ⟨i1,i2,i3⟩
    exact ⟨trivial,by simp [Expr.val,i2 15 (by omega),c2 15 (by omega),b2 15 (by omega),
      a2 15 (by omega),hR.l15],trivial⟩
  · have h1 : 0 < (c.Mh+1)*(4*c.k)*c.N := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    have h2 : c.runs ≤ (c.Mh+1)*(4*c.k)*c.N*c.runs := Nat.le_mul_of_pos_left _ h1
    have : c.tab = c.gbase+10*((c.Mh+1)*(4*c.k)*c.N*c.runs) := rfl
    omega
  · rintro σ' r' ⟨i1,i2,i3⟩
    refine ⟨?_,fun y hy => by rw [i2 y (by omega)]; exact l3 y (by omega) (by omega) (by omega),i3⟩
    have e : c.slot rem τ b c.runs = c.slot rem τ (b+1) 0 := by unfold L2wjCfg.slot; ring
    rw [← e]
    exact i1

end Loops

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_IJobsTau` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 index stage, jobs: one round `τ` (header, class, side/opp words, the bucket loop, the next
`start`/`u`)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem l2wj_succ_divmod {k τ : ℕ} (hk : 0 < k) :
    (τ%k+1 = k → (τ+1)%k = 0 ∧ (τ+1)/k = τ/k+1) ∧
      (τ%k+1 ≠ k → (τ+1)%k = τ%k+1 ∧ (τ+1)/k = τ/k) := by
  have h := Nat.div_add_mod τ k
  have hm := Nat.mod_lt τ hk
  constructor
  · intro he
    have e : τ+1 = k*(τ/k+1) := by rw [mul_add,mul_one]; omega
    rw [e,Nat.mul_mod_right,Nat.mul_div_cancel_left _ hk]; exact ⟨rfl,rfl⟩
  · intro hne
    have e : τ+1 = (τ%k+1)+k*(τ/k) := by omega
    rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega),Nat.add_mul_div_left _ _ hk,
      Nat.div_eq_of_lt (by omega)]
    exact ⟨rfl,by omega⟩

theorem l2wj_flatMap_len_le {β : Type*} (f : ℕ → List β) {j n : ℕ} (h : j < n) :
    ((List.range j).flatMap f).length+(f j).length ≤ ((List.range n).flatMap f).length := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.length_append]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h|rfl
    · have := ih h; omega
    · simp

namespace L2wjCfg

variable (c : L2wjCfg)

/-- The jobs of round `τ` (class `rem`). -/
def τJobs (μ : ℕ → ℤ) (dd RP CP rem τ : ℕ) : List L2wjRaw :=
  if c.clen μ rem (τ/c.k) = 0 then [] else
    (List.range (c.nb μ τ)).flatMap (c.bJobs μ dd RP CP rem τ)

/-- The time of the bucket loop of round `τ`. -/
def bLoopTime (μ : ℕ → ℤ) (RP CP rem τ : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (c.nb μ τ), ((v 36).cost+l2wjBktTime c.runs
    ((c.off μ τ (j+1)-c.off μ τ j+RP-1)/RP) ((c.clen μ rem (τ/c.k)+CP-1)/CP)+7)+(v 36).cost+5

/-- The time of round `τ`. -/
def tauTime (μ : ℕ → ℤ) (RP CP rem τ : ℕ) : ℕ :=
  100+(if c.clen μ rem (τ/c.k) = 0 then 0 else c.bLoopTime μ RP CP rem τ)

end L2wjCfg

section Loops

variable {lim : Limits} {P : Program} {d : ℕ} {c : L2wjCfg} {μ0 : ℕ → ℤ} {live0 : Set ℤ}

theorem L2wjCfg.slot_mono_b (c : L2wjCfg) {rem τ b : ℕ} (hb : b ≤ c.N) :
    c.slot rem τ b 0 ≤ c.slot rem (τ+1) 0 0 := by
  unfold L2wjCfg.slot
  have := Nat.mul_le_mul_right c.runs (show (rem*(4*c.k)+τ)*c.N+b ≤ (rem*(4*c.k)+(τ+1))*c.N+0 by
    rw [show (rem*(4*c.k)+(τ+1))*c.N = (rem*(4*c.k)+τ)*c.N+c.N by ring]; omega)
  omega

set_option maxHeartbeats 32000000 in
theorem l2wjTau_iends {σ : State} {r : Set ℤ} {Ps : List L2wjRaw} {G dd RP CP rem τ : ℕ}
    (sT : L2wjSt c μ0 live0 σ r Ps G) (inp : c.InOk μ0 live0) (hsp : (lim.space : ℤ) ≤ lim.word)
    (hroom : c.tab+8*(Ps.length+(c.τJobs μ0 dd RP CP rem τ).length) ≤ lim.space)
    (h21 : σ.loc 21 = rem) (h34 : σ.loc 34 = τ) (h30 : σ.loc 30 = ((τ/c.k : ℕ) : ℤ))
    (h33 : σ.loc 33 = ((τ%c.k : ℕ) : ℤ)) (h24 : σ.loc 24 = dd) (h26 : σ.loc 26 = RP)
    (h27 : σ.loc 27 = CP) (hrem : rem ≤ c.Mh) (hτ : τ < 4*c.k) (hG : G ≤ c.slot rem τ 0 0)
    (hRP : 0 < RP) (hCP : 0 < CP) :
    IEnds lim P d l2wjTau σ r (c.tauTime μ0 RP CP rem τ)
      (fun σ' r' => L2wjSt c μ0 live0 σ' r' (Ps ++ c.τJobs μ0 dd RP CP rem τ) (c.slot rem (τ+1) 0 0) ∧
        σ'.loc 30 = (((τ+1)/c.k : ℕ) : ℤ) ∧ σ'.loc 33 = (((τ+1)%c.k : ℕ) : ℤ) ∧
        (∀ y, (y < 30 ∨ y = 34 ∨ 52 < y) → σ'.loc y = σ.loc y) ∧ r ⊆ r') := by
  have hft := c.fr_le_tab
  have hW : ∀ z ≤ lim.space, (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hsp
  have hR := sT.1
  unfold L2wjCfg.tauTime
  set B := (if c.clen μ0 rem (τ/c.k) = 0 then 0 else c.bLoopTime μ0 RP CP rem τ) with hB
  have hk : 0 < c.k := by omega
  have hu : τ/c.k < 4 := (Nat.div_lt_iff_lt_mul hk).mpr (by omega)
  have hmem := sT.2.2.1
  have hlive := sT.2.2.2.1
  have hdb := inp.hdrb
  have hcb := inp.clsb
  have hkap : c.kap rem (τ/c.k)+2 ≤ c.ct+2*(4*(c.Mh+1)) := by
    unfold L2wjCfg.kap
    have : (c.Mh+1)*(τ/c.k) ≤ (c.Mh+1)*3 := Nat.mul_le_mul_left _ (by omega)
    omega
  obtain ⟨cl0,cl1,cl2,cl3⟩ := inp.cls rem hrem (τ/c.k) hu
  have hh : ∀ i < 3, ESR lim σ r (M (v 12 +' k 3 *' v 34 +' k i)) (μ0 (c.bt+3*τ+i)) := fun i hi =>
    ESR.load (ESR.addN (ESR.addN (ESR.var hR.l12) (ESR.mulN (ESR.const (hW 3 (by omega)))
      (ESR.var h34) (hW _ (by omega))) (hW _ (by omega))) (ESR.const (hW i (by omega)))
      (hW _ (by omega))) (by omega) (hmem _ (by omega)) (hlive (inp.hdr τ hτ i hi).2)
  unfold l2wjTau
  -- the header
  have e35 : ESR lim σ r (M (v 12 +' k 3 *' v 34)) ((c.πp μ0 τ : ℕ) : ℤ) := by
    have := ESR.load (lim := lim) (σ := σ) (r := r) (w := μ0 (c.bt+3*τ)) (ESR.addN (ESR.var hR.l12)
      (ESR.mulN (ESR.const (hW 3 (by omega))) (ESR.var h34) (hW _ (by omega))) (hW _ (by omega)))
      (by omega) (hmem _ (by omega)) (by simpa using hlive (inp.hdr τ hτ 0 (by omega)).2)
    rwa [show μ0 (c.bt+3*τ) = ((c.πp μ0 τ : ℕ) : ℤ) by
      have := (inp.hdr τ hτ 0 (by omega)).1; simp at this; exact L2wjCfg.l2wjW_eq this] at this
  refine IEnds.setG e35 (by simp only [Expr.cost,Cond.cost]; omega) fun σ1 a1 a2 a3 => ?_
  have hh1 : ∀ i < 3, ESR lim σ1 r (M (v 12 +' k 3 *' v 34 +' k i)) (μ0 (c.bt+3*τ+i)) := fun i hi =>
    ESR.load (ESR.addN (ESR.addN (ESR.var (by rw [a2 12 (by omega)]; exact hR.l12))
      (ESR.mulN (ESR.const (hW 3 (by omega))) (ESR.var (by rw [a2 34 (by omega)]; exact h34))
      (hW _ (by omega))) (hW _ (by omega))) (ESR.const (hW i (by omega))) (hW _ (by omega)))
      (by omega) (by rw [a3]; exact hmem _ (by omega)) (hlive (inp.hdr τ hτ i hi).2)
  have e36 := hh1 1 (by omega)
  rw [show μ0 (c.bt+3*τ+1) = ((c.nb μ0 τ : ℕ) : ℤ) from L2wjCfg.l2wjW_eq (inp.hdr τ hτ 1 (by omega)).1] at e36
  refine IEnds.setG e36 (by simp only [Expr.cost,Cond.cost]; omega) fun σ2 b1 b2 b3 => ?_
  have hh2 : ∀ i < 3, ESR lim σ2 r (M (v 12 +' k 3 *' v 34 +' k i)) (μ0 (c.bt+3*τ+i)) := fun i hi =>
    ESR.load (ESR.addN (ESR.addN (ESR.var (by rw [b2 12 (by omega),a2 12 (by omega)]; exact hR.l12))
      (ESR.mulN (ESR.const (hW 3 (by omega))) (ESR.var (by rw [b2 34 (by omega),a2 34 (by omega)]; exact h34))
      (hW _ (by omega))) (hW _ (by omega))) (ESR.const (hW i (by omega))) (hW _ (by omega)))
      (by omega) (by rw [b3,a3]; exact hmem _ (by omega)) (hlive (inp.hdr τ hτ i hi).2)
  have e37 := hh2 2 (by omega)
  rw [show μ0 (c.bt+3*τ+2) = ((c.op μ0 τ : ℕ) : ℤ) from L2wjCfg.l2wjW_eq (inp.hdr τ hτ 2 (by omega)).1] at e37
  refine IEnds.setG e37 (by simp only [Expr.cost,Cond.cost]; omega) fun σ3 c1 c2 c3 => ?_
  have l3 : ∀ y, y ≠ 35 → y ≠ 36 → y ≠ 37 → σ3.loc y = σ.loc y := fun y h1 h2 h3 => by
    rw [c2 y h3,b2 y h2,a2 y h1]
  -- the class header
  have hK : ∀ σ' : State, (∀ y, y < 35 → σ'.loc y = σ.loc y) → σ'.mem = σ.mem →
      ESR lim σ' r l2wjKapE ((c.kap rem (τ/c.k) : ℕ) : ℤ) := fun σ' hl hm => by
    unfold l2wjKapE L2wjCfg.kap
    have hMu : (c.Mh+1)*(τ/c.k) ≤ (c.Mh+1)*3 := Nat.mul_le_mul_left _ (by omega)
    exact ESR.addN (ESR.var (by rw [hl 11 (by omega)]; exact hR.l11)) (ESR.mulN
      (ESR.const (hW 2 (by omega))) (ESR.addN (ESR.var (by rw [hl 21 (by omega)]; exact h21))
      (ESR.mulN (ESR.addN (ESR.var (by rw [hl 14 (by omega)]; exact hR.l14))
        (ESR.const (hW 1 (by omega))) (hW _ (by omega))) (ESR.var (by rw [hl 30 (by omega)]; exact h30))
        (hW _ (by omega))) (hW _ (by omega))) (hW _ (by omega))) (hW _ (by omega))
  have e38 : ESR lim σ3 r (M l2wjKapE) ((c.cpo μ0 rem (τ/c.k) : ℕ) : ℤ) :=
    ESR.load (hK σ3 (fun y hy => l3 y (by omega) (by omega) (by omega)) (by rw [c3,b3,a3]))
      (by omega) (by rw [c3,b3,a3,hmem _ (by omega)]; exact L2wjCfg.l2wjW_eq cl0) (hlive cl2)
  refine IEnds.setG e38 (by simp only [Expr.cost,Cond.cost,l2wjKapE]; omega) fun σ4 d1 d2 d3 => ?_
  have e39 : ESR lim σ4 r (M (l2wjKapE +' k 1)) ((c.clen μ0 rem (τ/c.k) : ℕ) : ℤ) :=
    ESR.load (ESR.addN (hK σ4
      (fun y hy => by rw [d2 y (by omega)]; exact l3 y (by omega) (by omega) (by omega))
      (by rw [d3,c3,b3,a3])) (ESR.const (hW 1 (by omega))) (hW _ (by omega)))
      (by omega) (by rw [d3,c3,b3,a3,hmem _ (by omega)]; exact L2wjCfg.l2wjW_eq cl1) (hlive cl3)
  refine IEnds.setG e39 (by simp only [Expr.cost,Cond.cost,l2wjKapE]; omega) fun σ5 e1 e2 e3 => ?_
  have l5 : ∀ y, (y < 35 ∨ 39 < y) → σ5.loc y = σ.loc y := fun y hy => by
    rw [e2 y (by omega),d2 y (by omega)]; exact l3 y (by omega) (by omega) (by omega)
  have m5 : σ5.mem = σ.mem := by rw [e3,d3,c3,b3,a3]
  have f35 : σ5.loc 35 = ((c.πp μ0 τ : ℕ) : ℤ) := by
    rw [e2 35 (by omega),d2 35 (by omega),c2 35 (by omega),b2 35 (by omega),a1]
  have f36 : σ5.loc 36 = ((c.nb μ0 τ : ℕ) : ℤ) := by
    rw [e2 36 (by omega),d2 36 (by omega),c2 36 (by omega),b1]
  have f37 : σ5.loc 37 = ((c.op μ0 τ : ℕ) : ℤ) := by rw [e2 37 (by omega),d2 37 (by omega),c1]
  have f38 : σ5.loc 38 = ((c.cpo μ0 rem (τ/c.k) : ℕ) : ℤ) := by rw [e2 38 (by omega),d1]
  have st5 : L2wjSt c μ0 live0 σ5 r Ps G := by
    obtain ⟨s1,s2,s3,s4,s5,s6⟩ := sT
    exact ⟨s1.keep fun y hy => l5 y (by omega),by rw [l5 50 (by omega),s2],
      fun z hz => by rw [m5]; exact s3 z hz,s4,by rw [m5]; exact s5,s6⟩
  have hsw : c.sideW τ = 0 ∨ c.sideW τ = 1 := by unfold L2wjCfg.sideW; split_ifs <;> simp
  have hz0 : (0 : ℤ) ≤ lim.word := hW 0 (by omega)
  have hz1 : (1 : ℤ) ≤ lim.word := by have := hW 1 (by omega); simpa using this
  -- the side word
  refine IEnds.seq 6 (Q₁ := fun σ' r' => σ'.loc 31 = c.sideW τ ∧ (∀ y, y ≠ 31 → σ'.loc y = σ5.loc y) ∧
    σ'.mem = σ5.mem ∧ r' = r) ?_ ?_ (by simp only [Expr.cost,Cond.cost,l2wjKapE]; omega)
  · obtain ⟨q1,q2,q3⟩ := ESR.lt_cond (lim := lim) (r := r) (σ := σ5)
      (ESR.var (x := 30) ((l5 30 (by omega)).trans h30)) (ESR.const (n := 2) (hW 2 (by omega)))
    refine IEnds.ite q1 q3 (fun h => ?_) (fun h => ?_) (by simp [Cond.cost,Expr.cost])
    · have hu2 : (τ/c.k) < 2 := by have := q2.mp h; push_cast at this; omega
      refine IEnds.set (ESR.const (n := 0) (r := r) hz0).1 (ESR.const (n := 0) (r := r) hz0).2.2
        (by simp [Cond.cost,Expr.cost]) ⟨?_,fun y hy => by simp [Function.update_apply,hy],rfl,rfl⟩
      simp [Expr.val,L2wjCfg.sideW,hu2]
    · have hu2 : ¬ (τ/c.k) < 2 := by intro h'; exact h (q2.mpr (by push_cast; omega))
      refine IEnds.set (ESR.const (n := 1) (r := r) (by simpa using hz1)).1
        (ESR.const (n := 1) (r := r) (by simpa using hz1)).2.2
        (by simp [Cond.cost,Expr.cost]) ⟨?_,fun y hy => by simp [Function.update_apply,hy],rfl,rfl⟩
      simp [Expr.val,L2wjCfg.sideW,hu2]
  rintro σ6 r6 ⟨g1,g2,g3,g4⟩
  subst r6
  -- the opposite word
  have hopp : ESR lim σ6 r (v 30 -' k 2 *' v 31) (c.oppW τ) := by
    have h2s := ESR.mul (lim := lim) (r := r) (σ := σ6) (ESR.const (n := 2) (hW 2 (by omega)))
      (ESR.var g1) (by rcases hsw with h|h <;> rw [h] <;> simp <;> linarith [hW 2 (by omega)])
    have := ESR.sub (ESR.var (((g2 30 (by omega)).trans (l5 30 (by omega))).trans h30)) h2s
      (by
        have hw4 : (4 : ℤ) ≤ lim.word := by exact_mod_cast hW 4 (by omega)
        have hu4 : ((τ/c.k : ℕ) : ℤ) < 4 := by exact_mod_cast hu
        have ht0 : (0 : ℤ) ≤ ((τ/c.k : ℕ) : ℤ) := by positivity
        generalize ((τ/c.k : ℕ) : ℤ) = t at hu4 ht0 ⊢
        rcases hsw with h|h <;> rw [h] <;> rw [abs_le] <;> constructor <;> push_cast <;> omega)
    unfold L2wjCfg.oppW; push_cast at this ⊢; exact this
  refine IEnds.setG hopp (by simp only [Expr.cost,Cond.cost,l2wjKapE]; omega) fun σ7 h1 h2 h3 => ?_
  have l7 : ∀ y, (y < 31 ∨ (32 < y ∧ y < 35) ∨ 39 < y) → σ7.loc y = σ.loc y := fun y hy => by
    rw [h2 y (by omega),g2 y (by omega)]; exact l5 y (by omega)
  have m7 : σ7.mem = σ.mem := by rw [h3,g3,m5]
  have st7 : L2wjSt c μ0 live0 σ7 r Ps G := by
    obtain ⟨s1,s2,s3,s4,s5,s6⟩ := st5
    exact ⟨s1.keep fun y hy => by rw [h2 y (by omega),g2 y (by omega)],
      by rw [h2 50 (by omega),g2 50 (by omega),s2],
      fun z hz => by rw [h3,g3]; exact s3 z hz,s4,by rw [h3,g3]; exact s5,s6⟩
  have k31 : σ7.loc 31 = c.sideW τ := by rw [h2 31 (by omega),g1]
  have k32 : σ7.loc 32 = c.oppW τ := h1
  have k35 : σ7.loc 35 = ((c.πp μ0 τ : ℕ) : ℤ) := by rw [h2 35 (by omega),g2 35 (by omega),f35]
  have k36 : σ7.loc 36 = ((c.nb μ0 τ : ℕ) : ℤ) := by rw [h2 36 (by omega),g2 36 (by omega),f36]
  have k37 : σ7.loc 37 = ((c.op μ0 τ : ℕ) : ℤ) := by rw [h2 37 (by omega),g2 37 (by omega),f37]
  have k38 : σ7.loc 38 = ((c.cpo μ0 rem (τ/c.k) : ℕ) : ℤ) := by rw [h2 38 (by omega),g2 38 (by omega),f38]
  have k39 : σ7.loc 39 = ((c.clen μ0 rem (τ/c.k) : ℕ) : ℤ) := by rw [h2 39 (by omega),g2 39 (by omega),e1]
  have hslot0 : c.slot rem τ 0 0 ≤ c.slot rem (τ+1) 0 0 := c.slot_mono_b (by omega)
  have hnbN := inp.nb_le hτ
  have hslotN : c.slot rem τ (c.nb μ0 τ) 0 ≤ c.slot rem (τ+1) 0 0 := c.slot_mono_b hnbN
  -- the bucket loop
  refine IEnds.seq ((Cond.cost (v 39 =' k 0))+1+B) (Q₁ := fun σ' r' => L2wjSt c μ0 live0 σ' r'
      (Ps ++ c.τJobs μ0 dd RP CP rem τ) (c.slot rem (τ+1) 0 0) ∧
      (∀ y, (y < 40 ∨ 52 < y) → σ'.loc y = σ7.loc y) ∧ r ⊆ r') ?_ ?_
    (by simp only [Expr.cost,Cond.cost,l2wjKapE]; omega)
  · obtain ⟨q1,q2,q3⟩ := ESR.eq_cond (lim := lim) (r := r) (σ := σ7) (ESR.var k39)
      (ESR.const (n := 0) hz0)
    refine IEnds.ite q1 q3 (fun h => ?_) (fun h => ?_) (by omega)
    · have hc : c.clen μ0 rem (τ/c.k) = 0 := by have := q2.mp h; push_cast at this; omega
      refine IEnds.skip ⟨?_,fun y _ => rfl,le_rfl⟩
      simp only [L2wjCfg.τJobs,hc,if_pos,List.append_nil]
      obtain ⟨s1,s2,s3,s4,s5,s6⟩ := st7
      exact ⟨s1,s2,s3,s4,s5.mono (fun z _ => rfl) le_rfl (hG.trans hslot0),s6.trans (hG.trans hslot0)⟩
    · have hc : c.clen μ0 rem (τ/c.k) ≠ 0 := by
        intro h'; exact h (q2.mpr (by simp [h']))
      rw [hB,if_neg hc,show Cond.cost (v 39 =' k 0)+1+c.bLoopTime μ0 RP CP rem τ-(Cond.cost (v 39 =' k 0)+1) =
        c.bLoopTime μ0 RP CP rem τ by omega]
      have hτJ : c.τJobs μ0 dd RP CP rem τ = (List.range (c.nb μ0 τ)).flatMap
          (c.bJobs μ0 dd RP CP rem τ) := by simp only [L2wjCfg.τJobs,if_neg hc]
      rw [hτJ] at hroom ⊢
      refine IEnds.forVar (i := 40) (hi := v 36) (body := l2wjBkt)
        (fun j σ' r' => L2wjSt c μ0 live0 σ' r' (Ps ++ (List.range j).flatMap
          (c.bJobs μ0 dd RP CP rem τ)) (c.slot rem τ j 0) ∧
          (∀ y, (y < 40 ∨ 52 < y) → σ'.loc y = σ7.loc y) ∧ r ⊆ r')
        (c.nb μ0 τ) (fun j => l2wjBktTime c.runs ((c.off μ0 τ (j+1)-c.off μ0 τ j+RP-1)/RP)
          ((c.clen μ0 rem (τ/c.k)+CP-1)/CP)) ?_ ?_ ?_ ?_ ?_ ?_
      · obtain ⟨s1,s2,s3,s4,s5,s6⟩ := st7
        refine ⟨⟨s1.keep fun y hy => by dsimp only; exact Function.update_of_ne (by omega) _ _,
          by dsimp only; rw [Function.update_of_ne (by omega),s2]; simp,s3,s4,
          by simpa using s5.mono (fun z _ => rfl) le_rfl hG,s6.trans hG⟩,
          fun y hy => by dsimp only; exact Function.update_of_ne (by omega) _ _,le_rfl⟩
      · intro j σ' r' hj hloc ⟨i1,i2,i3⟩
        have hle := l2wj_flatMap_len_le (c.bJobs μ0 dd RP CP rem τ) hj
        refine IEnds.mono (l2wjBkt_iends (dd := dd) (RP := RP) (CP := CP) (rem := rem) (τ := τ)
          (b := j) i1 inp hsp (by rw [List.length_append]; omega)
          (by rw [i2 21 (by omega),l7 21 (by omega),h21]) (by rw [i2 34 (by omega),l7 34 (by omega),h34])
          hloc (by rw [i2 35 (by omega),k35]) (by rw [i2 37 (by omega),k37])
          (by rw [i2 31 (by omega),k31]) (by rw [i2 32 (by omega),k32])
          (by rw [i2 33 (by omega),l7 33 (by omega),h33])
          (by rw [i2 39 (by omega),k39]) (by rw [i2 38 (by omega),k38])
          (by rw [i2 24 (by omega),l7 24 (by omega),h24]) (by rw [i2 26 (by omega),l7 26 (by omega),h26])
          (by rw [i2 27 (by omega),l7 27 (by omega),h27]) hrem hτ hj le_rfl hRP hCP) le_rfl ?_
        rintro σ'' r'' ⟨e1,e2,e3⟩
        refine ⟨by rw [e2 40 (by omega),hloc],?_,?_,i3.trans e3⟩
        · obtain ⟨s1,s2,s3,s4,s5,s6⟩ := e1
          refine ⟨s1.keep fun y hy => by dsimp only; exact Function.update_of_ne (by omega) _ _,
            by dsimp only; rw [Function.update_of_ne (by omega),s2,List.range_succ,List.flatMap_append,
              List.flatMap_singleton,← List.append_assoc],s3,s4,?_,s6⟩
          simp only
          rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,← List.append_assoc]
          exact s5
        · intro y hy
          dsimp only
          rw [Function.update_of_ne (by omega),e2 y (by omega)]
          exact i2 y hy
      · intro σ' r' hloc ⟨i1,i2,i3⟩
        refine ⟨?_,i2,i3⟩
        obtain ⟨s1,s2,s3,s4,s5,s6⟩ := i1
        exact ⟨s1,s2,s3,s4,s5.mono (fun z _ => rfl) le_rfl hslotN,s6.trans hslotN⟩
      · intro j σ' r' hj hloc ⟨i1,i2,i3⟩
        exact ⟨trivial,by simp [Expr.val,i2 36 (by omega),k36],trivial⟩
      · have := inp.offb τ hτ; exact hW _ (by omega)
      · simp only [L2wjCfg.bLoopTime]; exact le_rfl
  rintro σ8 r8 ⟨j1,j2,j3⟩
  have st8 := j1
  -- start+1
  have k33 : σ8.loc 33 = ((τ%c.k : ℕ) : ℤ) := by rw [j2 33 (by omega),l7 33 (by omega),h33]
  have hmk := Nat.mod_lt τ hk
  refine IEnds.setG (ESR.addN (ESR.var k33) (ESR.const (n := 1) (by simpa using hz1))
    (hW _ (by omega))) (by simp only [Expr.cost,Cond.cost,l2wjKapE]; omega) fun σ9 p1 p2 p3 => ?_
  obtain ⟨q1,q2,q3⟩ := ESR.eq_cond (lim := lim) (r := r8) (σ := σ9) (ESR.var p1)
    (ESR.var (((p2 9 (by omega)).trans ((j2 9 (by omega)).trans (l7 9 (by omega)))).trans hR.l9))
  have k30 : σ9.loc 30 = (((τ/c.k) : ℕ) : ℤ) := by
    rw [p2 30 (by omega),j2 30 (by omega),l7 30 (by omega)]; exact h30
  obtain ⟨dm1,dm2⟩ := l2wj_succ_divmod (τ := τ) hk
  have hst9 : ∀ σ' : State, (∀ y, y < 30 → σ'.loc y = σ9.loc y) → σ'.loc 50 = σ9.loc 50 →
      σ'.mem = σ9.mem → L2wjSt c μ0 live0 σ' r8 (Ps ++ c.τJobs μ0 dd RP CP rem τ)
        (c.slot rem (τ+1) 0 0) := fun σ' hl h50 hm => by
    obtain ⟨s1,s2,s3,s4,s5,s6⟩ := st8
    exact ⟨s1.keep fun y hy => by rw [hl y (by omega),p2 y (by omega)],
      by rw [h50,p2 50 (by omega),s2],fun z hz => by rw [hm,p3]; exact s3 z hz,s4,
      by rw [hm,p3]; exact s5,s6⟩
  refine IEnds.ite q1 q3 (fun h => ?_) (fun h => ?_) (by simp only [Expr.cost,Cond.cost,l2wjKapE]; omega)
  · have he : τ%c.k+1 = c.k := by have := q2.mp h; push_cast at this; omega
    obtain ⟨dmm,dmd⟩ := dm1 he
    refine IEnds.setG (ESR.const (n := 0) (r := r8) hz0) (by simp only [Expr.cost,Cond.cost,l2wjKapE]; omega)
      fun σ10 t1 t2 t3 => ?_
    have hE : ESR lim σ10 r8 (v 30 +' k 1) (((τ/c.k)+1 : ℕ) : ℤ) :=
      ESR.addN (ESR.var (by rw [t2 30 (by omega),k30])) (ESR.const (n := 1) (by simpa using hz1))
        (hW _ (by omega))
    refine IEnds.set hE.1 hE.2.2 (by simp only [Expr.cost,Cond.cost,l2wjKapE]; omega) ⟨?_,?_,?_,?_,j3⟩
    · exact hst9 _ (fun y hy => by dsimp only; rw [Function.update_of_ne (by omega),t2 y (by omega)])
        (by dsimp only; rw [Function.update_of_ne (by omega),t2 50 (by omega)]) (by dsimp only; rw [t3])
    · dsimp only; rw [Function.update_self,hE.2.1,dmd]
    · simp [Function.update_apply,t1,dmm]
    · intro y hy
      simp only [Function.update_apply]
      rw [if_neg (by omega),t2 y (by omega),p2 y (by omega),j2 y (by omega)]
      exact l7 y (by omega)
  · have he : τ%c.k+1 ≠ c.k := fun he => h (q2.mpr (by rw [he]))
    obtain ⟨dmm,dmd⟩ := dm2 he
    refine IEnds.skip ⟨hst9 σ9 (fun _ _ => rfl) rfl rfl,by rw [k30,dmd],by rw [p1,dmm],
      fun y hy => ?_,j3⟩
    rw [p2 y (by omega),j2 y (by omega)]
    exact l7 y (by omega)

end Loops

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_IJobsRem` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 index stage, jobs: the division loop, the inner count (binomial calls), the depth, one class
budget `rem`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Light.Sec2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem l2wj_sum_le {n B : ℕ} {f : ℕ → ℕ} (h : ∀ j < n, f j ≤ B) :
    ∑ j ∈ Finset.range n, f j ≤ n*B := by
  calc ∑ j ∈ Finset.range n, f j ≤ ∑ _j ∈ Finset.range n, B :=
        Finset.sum_le_sum fun j hj => h j (Finset.mem_range.mp hj)
    _ = n*B := by simp

theorem l2wj_choose_sum_le {W j : ℕ} (hj : j ≤ W+1) : ∑ i ∈ Finset.range j, W.choose i ≤ 2^W :=
  calc _ ≤ ∑ i ∈ Finset.range (W+1), W.choose i :=
        Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hj)
    _ = 2^W := Nat.sum_range_choose W

theorem l2wj_action : ∃ t : ℕ, 0 < t ∧ l2wAction.rows = (2^11)^t ∧ l2wAction.inner = (2^10)^t ∧
    l2wAction.cols = (2^110)^t := by
  obtain ⟨t,ht,h1,h2,h3,-⟩ := l2wAction_spec
  exact ⟨t,ht,h1,h2,h3⟩

theorem l2wj_inner_ge : 2 ≤ l2wAction.inner := by
  obtain ⟨t,ht,-,h2,-⟩ := l2wj_action
  rw [h2]
  calc 2 ≤ 2^10 := by norm_num
    _ ≤ (2^10)^t := Nat.le_self_pow (by omega) _

theorem l2wj_cols_eq : l2wAction.cols = l2wAction.inner^11 := by
  obtain ⟨t,ht,-,h2,h3⟩ := l2wj_action
  rw [h2,h3,← pow_mul,← pow_mul,← pow_mul]; ring_nf

theorem l2wj_rows_le : l2wAction.rows ≤ l2wAction.cols := by
  obtain ⟨t,ht,h1,-,h3⟩ := l2wj_action
  rw [h1,h3]; exact Nat.pow_le_pow_left (Nat.pow_le_pow_right (by norm_num) (by norm_num)) _

/-- The depth of an inner count. -/
def l2wjDep (inner : ℕ) : ℕ := max 1 (Nat.clog l2wAction.inner inner)

section Div

variable {lim : Limits} {P : Program} {d : ℕ}

/-- A last `x := e`. -/
theorem IEnds.setJ {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr} {Q : State → Set ℤ → Prop} {z : ℤ}
    (he : ESR lim σ r e z) (hT : e.cost+1 ≤ T)
    (h : ∀ σ' : State, σ'.loc x = z → (∀ y, y ≠ x → σ'.loc y = σ.loc y) → σ'.mem = σ.mem → Q σ' r) :
    IEnds lim P d (.set x e) σ r T Q :=
  IEnds.set he.1 he.2.2 hT (h _ (by simp [he.2.1]) (fun y hy => by simp [Function.update_apply,hy]) rfl)

/-- The time of the division loop. -/
def l2wjDivTime (a m : Expr) (n : ℕ) : ℕ := n*(a.cost+2*m.cost+13)+(a.cost+m.cost+10)

theorem l2wjDiv_iends {σ : State} {r : Set ℤ} {q acc : ℕ} {a m : Expr} {A Mv : ℕ} (hqa : q ≠ acc)
    (ha : ∀ σ' : State, (∀ y, y ≠ q → y ≠ acc → σ'.loc y = σ.loc y) → σ'.mem = σ.mem →
      ESR lim σ' r a A)
    (hm : ∀ σ' : State, (∀ y, y ≠ q → y ≠ acc → σ'.loc y = σ.loc y) → σ'.mem = σ.mem →
      ESR lim σ' r m Mv)
    (hM : 0 < Mv) (hW : ((A+Mv+1 : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (l2wjDiv q acc a m) σ r (l2wjDivTime a m (A/Mv))
      (fun σ' r' => σ'.loc q = ((A/Mv : ℕ) : ℤ) ∧ (∀ y, y ≠ q → y ≠ acc → σ'.loc y = σ.loc y) ∧
        σ'.mem = σ.mem ∧ r' = r) := by
  have hW' : ∀ z ≤ A+Mv+1, (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hW
  have hdm : A/Mv*Mv ≤ A := Nat.div_mul_le_self A Mv
  have hds : A/Mv ≤ A := Nat.div_le_self A Mv
  have hlt : A < A/Mv*Mv+Mv := Nat.lt_div_mul_add hM
  unfold l2wjDiv
  refine IEnds.setG (ESR.const (n := 0) (hW' 0 (by omega))) (by simp only [Expr.cost,l2wjDivTime]; omega)
    fun σ1 a1 a2 a3 => ?_
  refine IEnds.setG (ESR.const (n := 0) (hW' 0 (by omega))) (by simp only [Expr.cost,l2wjDivTime]; omega)
    fun σ2 b1 b2 b3 => ?_
  refine IEnds.mono (IEnds.whileVar (fun i σ' r' => σ'.loc q = (i : ℤ) ∧ σ'.loc acc = ((i*Mv : ℕ) : ℤ) ∧
      (∀ y, y ≠ q → y ≠ acc → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r)
    (A/Mv) (fun _ => m.cost+7) ?_ ?_ ?_) ?_ (fun _ _ h => h)
  · refine ⟨(b2 q hqa).trans a1,by rw [b1]; simp,fun y h1 h2 => by rw [b2 y h2,a2 y h1],
      by rw [b3,a3],rfl⟩
  · rintro i σ' r' hi ⟨i1,i2,i3,i4,rfl⟩
    have ea := ha σ' i3 i4
    have em := hm σ' i3 i4
    have hiA : (i+1)*Mv ≤ A := (Nat.le_div_iff_mul_le hM).mp hi
    rw [add_mul,one_mul] at hiA
    obtain ⟨c1,c2,c3⟩ := ESR.lt_cond (ESR.addN (ESR.var i2) em (hW' _ (by omega)))
      (ESR.addN ea (ESR.const (n := 1) (hW' 1 (by omega))) (hW' _ (by omega)))
    have hlt' : i*Mv+Mv < A+1 := by omega
    refine ⟨c1,c2.mpr (by exact_mod_cast hlt'),c3,?_⟩
    refine IEnds.seq (m.cost+3) (IEnds.setJ (ESR.addN (ESR.var i2) em (hW' _ (by omega)))
      (by simp only [Expr.cost]; omega) (Q := fun σ'' r'' => σ''.loc acc = ((i*Mv+Mv : ℕ) : ℤ) ∧
        (∀ y, y ≠ acc → σ''.loc y = σ'.loc y) ∧ σ''.mem = σ'.mem ∧ r'' = r')
      fun σ'' h1 h2 h3 => ⟨h1,h2,h3,rfl⟩) ?_ (by omega)
    rintro σ'' r'' ⟨e1,e2,e3,rfl⟩
    refine IEnds.setJ (ESR.addN (ESR.var ((e2 q hqa).trans i1)) (ESR.const (n := 1) (hW' 1 (by omega)))
      (hW' _ (by omega))) (by simp only [Expr.cost]; omega) fun σ3 f1 f2 f3 => ⟨f1,?_,?_,?_,rfl⟩
    · rw [f2 acc hqa.symm,e1,add_mul,one_mul]
    · intro y h1 h2; rw [f2 y h1,e2 y h2,i3 y h1 h2]
    · rw [f3,e3,i4]
  · rintro σ' r' ⟨i1,i2,i3,i4,rfl⟩
    have ea := ha σ' i3 i4
    have em := hm σ' i3 i4
    obtain ⟨c1,c2,c3⟩ := ESR.lt_cond (ESR.addN (ESR.var i2) em (hW' _ (by omega)))
      (ESR.addN ea (ESR.const (n := 1) (hW' 1 (by omega))) (hW' _ (by omega)))
    refine ⟨c1,fun h => ?_,c3,i1,i3,i4,rfl⟩
    have : A/Mv*Mv+Mv < A+1 := by exact_mod_cast c2.mp h
    omega
  · refine le_trans (Nat.add_le_add_right (l2wj_sum_le (B := a.cost+2*m.cost+13) fun j _ => ?_) _) ?_
    · simp only [Cond.cost,Expr.cost]; omega
    · simp only [Cond.cost,Expr.cost,l2wjDivTime]; omega

end Div

section Inner

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The time of the inner count. -/
def l2wjInnerTime (W cap : ℕ) : ℕ := (cap+1)*(30*(W+1)^2+19)+10

theorem l2wjInner_iends {b : ℕ} {σ : State} {r : Set ℤ} {W cap fr : ℕ}
    (hb3 : P[b+3]? = some binomBody) (std : Std lim) (hd : d < lim.depth)
    (h13 : σ.loc 13 = W) (h22 : σ.loc 22 = cap) (h2 : σ.loc 2 = fr) (hcap : cap ≤ W)
    (hroom : fr+(W+2) ≤ lim.space) (hW : ((2^W : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (l2wjInner b) σ r (l2wjInnerTime W cap)
      (fun σ' r' => σ'.loc 23 = ((∑ j ∈ Finset.range (cap+1), W.choose j : ℕ) : ℤ) ∧
        (∀ y, y ≠ 23 → y ≠ 28 → y ≠ 29 → σ'.loc y = σ.loc y) ∧
        SameOutside σ.mem σ'.mem fr (W+2) ∧ r ⊆ r') := by
  have hW' : ∀ z : ℕ, z ≤ 2^W → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hW
  have hWp : W < 2^W := Nat.lt_pow_self (by norm_num)
  unfold l2wjInner
  refine IEnds.setG (ESR.const (n := 0) (hW' 0 (by omega))) (by simp only [Expr.cost,l2wjInnerTime]; omega)
    fun σ0 a1 a2 a3 => ?_
  refine IEnds.forVar (i := 28) (hi := v 22 +' k 1)
    (fun j σ' r' => σ'.loc 23 = ((∑ i ∈ Finset.range j, W.choose i : ℕ) : ℤ) ∧
      (∀ y, y ≠ 23 → y ≠ 28 → y ≠ 29 → σ'.loc y = σ.loc y) ∧ SameOutside σ.mem σ'.mem fr (W+2) ∧
        r ⊆ r')
    (cap+1) (fun _ => 30*(W+1)^2+9) ?_ ?_ (fun _ _ _ h => h) ?_ (hW' _ (by omega)) ?_
  · refine ⟨by dsimp only; rw [Function.update_of_ne (by omega),a1]; simp,
      fun y h1 h2 h3 => by dsimp only; rw [Function.update_of_ne h2,a2 y h1],
      by dsimp only; rw [a3]; exact fun _ _ => rfl,le_rfl⟩
  · rintro j σ' r' hj hloc ⟨i1,i2,i3,i4⟩
    refine IEnds.callG (l2_binom_imeets (d := d+1) (L := W) (m := j) (pas := fr) (μ := σ'.mem) (r := r')
      hb3 std hroom (by omega) hW)
      (List.Forall₂.cons (ESR.var ((i2 13 (by omega) (by omega) (by omega)).trans h13))
        (List.Forall₂.cons (ESR.var hloc)
          (List.Forall₂.cons (ESR.var ((i2 2 (by omega) (by omega) (by omega)).trans h2))
            List.Forall₂.nil))) hd
      (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega)
      fun ret μ' r'' ⟨e1,e2,e3⟩ σ'' f1 f2 f3 => ?_
    have hs := l2wj_choose_sum_le (W := W) (j := j+1) (by omega)
    rw [Finset.sum_range_succ] at hs
    refine IEnds.setJ (ESR.addN (ESR.var ((f2 23 (by omega)).trans i1)) (ESR.var (f1.trans e1))
      (hW' _ hs)) (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega)
      fun σ3 g1 g2 g3 => ⟨?_,?_,?_,?_,?_⟩
    · rw [g2 28 (by omega),f2 28 (by omega),hloc]
    · dsimp only; rw [Function.update_of_ne (by omega),g1,Finset.sum_range_succ]
    · intro y h1 h2 h3
      dsimp only; rw [Function.update_of_ne h2,g2 y h1,f2 y h3,i2 y h1 h2 h3]
    · dsimp only; rw [g3,f3]; exact fun z hz => (e2 z hz).trans (i3 z hz)
    · exact i4.trans e3
  · rintro j σ' r' hj hloc ⟨i1,i2,i3,i4⟩
    have h := ESR.addN (lim := lim) (r := r') (ESR.var ((i2 22 (by omega) (by omega) (by omega)).trans h22))
      (ESR.const (n := 1) (hW' 1 (Nat.one_le_two_pow))) (hW' _ (by omega))
    exact ⟨h.1,h.2.1,h.2.2⟩
  · refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
      (l2wj_sum_le (B := 30*(W+1)^2+19) fun j _ => ?_) _) _) ?_
    · simp only [Expr.cost]; omega
    · simp only [Expr.cost,l2wjInnerTime]; omega

end Inner

section Depth

variable {lim : Limits} {P : Program} {d : ℕ}

theorem l2wj_dep_spec {inner e : ℕ} (hin : 1 ≤ inner) (he : 1 ≤ e) :
    (l2wAction.inner^e < inner ↔ e < l2wjDep inner) := by
  have hb := l2wj_inner_ge
  rw [← Nat.lt_clog_iff_pow_lt (by omega)]
  unfold l2wjDep; omega

theorem l2wj_dep_le {inner e : ℕ} (hin : 1 ≤ inner) (he : 1 ≤ e) (hd : e ≤ l2wjDep inner) :
    l2wAction.inner^e ≤ l2wAction.inner*inner := by
  have hb := l2wj_inner_ge
  obtain ⟨e,rfl⟩ : ∃ e', e = e'+1 := ⟨e-1,by omega⟩
  rw [pow_succ,mul_comm]
  apply Nat.mul_le_mul_left
  rcases Nat.eq_zero_or_pos e with h|h
  · subst h; simpa using hin
  · exact ((l2wj_dep_spec hin h).mpr (by omega)).le

theorem l2wj_dep_vals {inner e : ℕ} (hin : 1 ≤ inner) (he : 1 ≤ e) (hd : e ≤ l2wjDep inner) :
    l2wAction.inner^e ≤ (l2wAction.inner*inner)^11 ∧ l2wAction.rows^e ≤ (l2wAction.inner*inner)^11 ∧
      l2wAction.cols^e ≤ (l2wAction.inner*inner)^11 := by
  have h1 := l2wj_dep_le hin he hd
  have hc : l2wAction.cols^e ≤ (l2wAction.inner*inner)^11 := by
    rw [l2wj_cols_eq,← pow_mul,mul_comm 11 e,pow_mul]
    exact Nat.pow_le_pow_left h1 _
  have hpos : 1 ≤ l2wAction.inner*inner := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by have := l2wj_inner_ge; omega) (by omega))
  refine ⟨h1.trans (Nat.le_self_pow (by norm_num) _),
    (Nat.pow_le_pow_left l2wj_rows_le _).trans hc,hc⟩

/-- The time of the depth loop. -/
def l2wjDepthTime (dep : ℕ) : ℕ := (dep-1)*20+12

theorem l2wjDepth_iends {σ : State} {r : Set ℤ} {inner : ℕ} (h23 : σ.loc 23 = inner)
    (hin : 1 ≤ inner) (hW : (((l2wAction.inner*inner)^11 : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d l2wjDepth σ r (l2wjDepthTime (l2wjDep inner))
      (fun σ' r' => σ'.loc 24 = ((l2wjDep inner : ℕ) : ℤ) ∧
        σ'.loc 26 = ((l2wAction.rows^l2wjDep inner : ℕ) : ℤ) ∧
        σ'.loc 27 = ((l2wAction.cols^l2wjDep inner : ℕ) : ℤ) ∧
        (∀ y, y ≠ 24 → y ≠ 25 → y ≠ 26 → y ≠ 27 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r) := by
  set B := (l2wAction.inner*inner)^11 with hB
  have hW' : ∀ z ≤ B, (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hW
  set dep := l2wjDep inner with hdep
  have hd1 : 1 ≤ dep := le_max_left _ _
  have hv := fun e (h1 : 1 ≤ e) (h2 : e ≤ dep) => l2wj_dep_vals hin h1 h2
  obtain ⟨v1,v2,v3⟩ := hv 1 le_rfl hd1
  simp only [pow_one] at v1 v2 v3
  have hBpos : 1 ≤ B := le_trans (by have := l2wj_inner_ge; omega) v1
  unfold l2wjDepth
  refine IEnds.setG (ESR.const (n := 1) (hW' 1 hBpos)) (by simp only [Expr.cost,l2wjDepthTime]; omega)
    fun σ1 a1 a2 a3 => ?_
  refine IEnds.setG (ESR.const (n := l2wAction.inner) (hW' _ v1))
    (by simp only [Expr.cost,l2wjDepthTime]; omega) fun σ2 b1 b2 b3 => ?_
  refine IEnds.setG (ESR.const (n := l2wAction.rows) (hW' _ v2))
    (by simp only [Expr.cost,l2wjDepthTime]; omega) fun σ3 c1 c2 c3 => ?_
  refine IEnds.setG (ESR.const (n := l2wAction.cols) (hW' _ v3))
    (by simp only [Expr.cost,l2wjDepthTime]; omega) fun σ4 d1 d2 d3 => ?_
  refine IEnds.mono (IEnds.whileVar (fun i σ' r' => σ'.loc 24 = ((i+1 : ℕ) : ℤ) ∧
      σ'.loc 25 = ((l2wAction.inner^(i+1) : ℕ) : ℤ) ∧ σ'.loc 26 = ((l2wAction.rows^(i+1) : ℕ) : ℤ) ∧
      σ'.loc 27 = ((l2wAction.cols^(i+1) : ℕ) : ℤ) ∧
      (∀ y, y ≠ 24 → y ≠ 25 → y ≠ 26 → y ≠ 27 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r)
    (dep-1) (fun _ => 16) ?_ ?_ ?_) ?_ (fun _ _ h => h)
  · refine ⟨(((d2 24 (by omega)).trans (c2 24 (by omega))).trans (b2 24 (by omega))).trans a1,
      by rw [d2 25 (by omega),c2 25 (by omega),b1]; simp,by rw [d2 26 (by omega),c1]; simp,
      by rw [d1]; simp,fun y h1 h2 h3 h4 => by rw [d2 y h4,c2 y h3,b2 y h2,a2 y h1],
      by rw [d3,c3,b3,a3],rfl⟩
  · rintro i σ' r' hi ⟨i1,i2,i3,i4,i5,i6,rfl⟩
    obtain ⟨w1,w2,w3⟩ := hv (i+2) (by omega) (by omega)
    have h23' : σ'.loc 23 = inner := (i5 23 (by omega) (by omega) (by omega) (by omega)).trans h23
    obtain ⟨q1,q2,q3⟩ := ESR.lt_cond (lim := lim) (r := r') (ESR.var i2) (ESR.var h23')
    refine ⟨q1,q2.mpr (by exact_mod_cast (l2wj_dep_spec hin (by omega)).mpr (by omega)),q3,?_⟩
    rw [pow_succ] at w1 w2 w3
    refine IEnds.setG (ESR.mulN (ESR.var i2) (ESR.const (hW' _ v1)) (hW' _ w1))
      (by simp only [Expr.cost]; omega) fun σ1 e1 e2 e3 => ?_
    refine IEnds.setG (ESR.mulN (ESR.var ((e2 26 (by omega)).trans i3)) (ESR.const (hW' _ v2)) (hW' _ w2))
      (by simp only [Expr.cost]; omega) fun σ2 f1 f2 f3 => ?_
    refine IEnds.setG (ESR.mulN (ESR.var (((f2 27 (by omega)).trans (e2 27 (by omega))).trans i4))
      (ESR.const (hW' _ v3)) (hW' _ w3)) (by simp only [Expr.cost]; omega) fun σ3 g1 g2 g3 => ?_
    have hi1 : ((i+1+1 : ℕ) : ℤ) ≤ lim.word := hW' _ (by
      have := Nat.lt_pow_self (n := i+2) (show 1 < l2wAction.inner by have := l2wj_inner_ge; omega)
      rw [pow_succ] at this; omega)
    refine IEnds.setJ (ESR.addN (ESR.var ((((g2 24 (by omega)).trans (f2 24 (by omega))).trans
      (e2 24 (by omega))).trans i1)) (ESR.const (n := 1) (hW' 1 hBpos)) hi1)
      (by simp only [Expr.cost]; omega) fun σ4 h1 h2 h3 => ⟨h1,?_,?_,?_,?_,?_,rfl⟩
    · rw [h2 25 (by omega),g2 25 (by omega),f2 25 (by omega),e1,pow_succ _ (i+1)]
    · rw [h2 26 (by omega),g2 26 (by omega),f1,pow_succ _ (i+1)]
    · rw [h2 27 (by omega),g1,pow_succ _ (i+1)]
    · intro y y1 y2 y3 y4
      rw [h2 y y1,g2 y y4,f2 y y3,e2 y y2,i5 y y1 y2 y3 y4]
    · rw [h3,g3,f3,e3,i6]
  · rintro σ' r' ⟨i1,i2,i3,i4,i5,i6,rfl⟩
    have h23' : σ'.loc 23 = inner := (i5 23 (by omega) (by omega) (by omega) (by omega)).trans h23
    have e : dep-1+1 = dep := by omega
    rw [e] at i1 i2 i3 i4
    obtain ⟨q1,q2,q3⟩ := ESR.lt_cond (lim := lim) (r := r') (ESR.var i2) (ESR.var h23')
    refine ⟨q1,fun h => ?_,q3,i1,i3,i4,i5,i6,rfl⟩
    have := (l2wj_dep_spec hin hd1).mp (by exact_mod_cast q2.mp h)
    omega
  · refine le_trans (Nat.add_le_add_right (l2wj_sum_le (B := 20) fun j _ => ?_) _) ?_
    · simp only [Cond.cost,Expr.cost]; try omega
    · simp only [Cond.cost,Expr.cost,l2wjDepthTime]; omega

end Depth

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_IJobsRemBody` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 index stage, jobs: one class budget `rem` (cap, inner count, depth, the `4k` rounds)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Light.Sec2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem l2wj_rows_pos : 0 < l2wAction.rows := by
  obtain ⟨t,-,h1,-,-⟩ := l2wj_action; rw [h1]; positivity

theorem l2wj_cols_pos : 0 < l2wAction.cols := by
  obtain ⟨t,-,-,-,h3⟩ := l2wj_action; rw [h3]; positivity

namespace L2wjCfg

variable (c : L2wjCfg)

/-- The window cap of `rem`. -/
def capOf (rem : ℕ) : ℕ := rem*c.W/c.k
/-- The inner count of `rem`. -/
def innerOf (rem : ℕ) : ℕ := ∑ j ∈ Finset.range (c.capOf rem+1), c.W.choose j
/-- The depth and the chunk sizes of `rem`. -/
def depOf (rem : ℕ) : ℕ := l2wjDep (c.innerOf rem)
def RPOf (rem : ℕ) : ℕ := l2wAction.rows^c.depOf rem
def CPOf (rem : ℕ) : ℕ := l2wAction.cols^c.depOf rem

/-- The jobs of class budget `rem`. -/
def remJobs (μ : ℕ → ℤ) (rem : ℕ) : List L2wjRaw :=
  (List.range (4*c.k)).flatMap (c.τJobs μ (c.depOf rem) (c.RPOf rem) (c.CPOf rem) rem)

/-- The time of class budget `rem`. -/
def remTime (μ : ℕ → ℤ) (rem : ℕ) : ℕ :=
  l2wjDivTime (v 21 *' v 13) (v 9) (c.capOf rem)+l2wjInnerTime c.W (c.capOf rem)+
    l2wjDepthTime (c.depOf rem)+4+
    ((∑ τ ∈ Finset.range (4*c.k), (c.tauTime μ (c.RPOf rem) (c.CPOf rem) rem τ+10))+8)

/-- The word bound of the depth loop. -/
def Bw : ℕ := (l2wAction.inner*2^c.W)^11

end L2wjCfg

section Loops

variable {lim : Limits} {P : Program} {d : ℕ} {c : L2wjCfg} {μ0 : ℕ → ℤ} {live0 : Set ℤ}

theorem L2wjCfg.two_pow_le_Bw (c : L2wjCfg) : 2^c.W ≤ c.Bw := by
  unfold L2wjCfg.Bw
  calc 2^c.W ≤ l2wAction.inner*2^c.W := Nat.le_mul_of_pos_left _ (by have := l2wj_inner_ge; omega)
    _ ≤ _ := Nat.le_self_pow (by norm_num) _

set_option maxHeartbeats 32000000 in
theorem l2wjRem_iends {b : ℕ} {σ : State} {r : Set ℤ} {Ps : List L2wjRaw} {G rem : ℕ}
    (sT : L2wjSt c μ0 live0 σ r Ps G) (inp : c.InOk μ0 live0) (std : Std lim) (hd : d < lim.depth)
    (hb3 : P[b+3]? = some binomBody)
    (hroom : c.tab+8*(Ps.length+(c.remJobs μ0 rem).length) ≤ lim.space)
    (h21 : σ.loc 21 = rem) (hrem : rem ≤ c.Mh) (hk : 0 < c.k) (hWk : c.W ≤ c.k) (hMW : c.Mh ≤ c.W)
    (hG : G ≤ c.slot rem 0 0 0) (hBw : ((c.Bw : ℕ) : ℤ) ≤ lim.word)
    (hsm : c.Mh*c.W+c.k+1 ≤ c.Bw) :
    IEnds lim P d (l2wjRem b) σ r (c.remTime μ0 rem)
      (fun σ' r' => L2wjSt c μ0 live0 σ' r' (Ps ++ c.remJobs μ0 rem) (c.slot (rem+1) 0 0 0) ∧
        (∀ y, (y < 20 ∨ y = 21 ∨ 52 < y) → σ'.loc y = σ.loc y) ∧ r ⊆ r') := by
  have hR := sT.1
  have hft := c.fr_le_tab
  have hsp : (lim.space : ℤ) ≤ lim.word := std.space_le
  have hW : ∀ z ≤ lim.space, (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hsp
  have hB : ∀ z ≤ c.Bw, (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hBw
  have hgb : c.fr+c.W+7 ≤ c.gbase := by unfold L2wjCfg.gbase L2wjCfg.rc; omega
  have hgG := sT.2.2.2.2.2
  have hdb := inp.hdrb
  have hcap : c.capOf rem ≤ c.W := by
    unfold L2wjCfg.capOf
    have : rem*c.W/c.k ≤ rem :=
      Nat.div_le_of_le_mul (by rw [mul_comm c.k]; exact Nat.mul_le_mul_left rem hWk)
    omega
  have h2W := c.two_pow_le_Bw
  have hrW : rem*c.W ≤ c.Mh*c.W := Nat.mul_le_mul_right _ hrem
  unfold l2wjRem
  -- the cap
  refine IEnds.seq (l2wjDivTime (v 21 *' v 13) (v 9) (c.capOf rem))
    (l2wjDiv_iends (q := 22) (acc := 20) (A := rem*c.W) (Mv := c.k) (by omega)
      (fun σ' hl hm => ESR.mulN (ESR.var ((hl 21 (by omega) (by omega)).trans h21))
        (ESR.var ((hl 13 (by omega) (by omega)).trans hR.l13)) (hB _ (by omega)))
      (fun σ' hl hm => ESR.var ((hl 9 (by omega) (by omega)).trans hR.l9)) hk (hB _ (by omega)))
    ?_ (by unfold L2wjCfg.remTime; omega)
  rintro σ1 r1 ⟨a1,a2,a3,rfl⟩
  -- the inner count
  refine IEnds.seq (l2wjInnerTime c.W (c.capOf rem))
    (l2wjInner_iends (W := c.W) (cap := c.capOf rem) (fr := c.fr) hb3 std hd
      ((a2 13 (by omega) (by omega)).trans hR.l13) a1 ((a2 2 (by omega) (by omega)).trans hR.l2) hcap
      (by omega) (hB _ h2W)) ?_ (by unfold L2wjCfg.remTime; omega)
  rintro σ2 r2 ⟨b1,b2,b3,b4⟩
  have hin1 : 1 ≤ c.innerOf rem := by
    unfold L2wjCfg.innerOf; rw [Finset.sum_range_succ']; simp only [Nat.choose_zero_right]; omega
  have hinW : c.innerOf rem ≤ 2^c.W := l2wj_choose_sum_le (by omega)
  have hBd : (l2wAction.inner*c.innerOf rem)^11 ≤ c.Bw :=
    Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hinW) _
  -- the depth
  refine IEnds.seq (l2wjDepthTime (c.depOf rem))
    (l2wjDepth_iends (inner := c.innerOf rem) b1 hin1 (hB _ hBd)) ?_
    (by unfold L2wjCfg.remTime; omega)
  rintro σ3 r3 ⟨c1,c2,c3,c4,c5,hr3⟩
  subst r3
  refine IEnds.setG (ESR.const (n := 0) (hW 0 (by omega)))
    (by simp only [Expr.cost,L2wjCfg.remTime]; omega) fun σ4 d1 d2 d3 => ?_
  refine IEnds.setG (ESR.const (n := 0) (hW 0 (by omega)))
    (by simp only [Expr.cost,L2wjCfg.remTime]; omega) fun σ5 e1 e2 e3 => ?_
  have l5 : ∀ y, (y < 20 ∨ y = 21 ∨ y = 31 ∨ y = 32 ∨ 33 < y) → σ5.loc y = σ.loc y := fun y hy => by
    rw [e2 y (by omega),d2 y (by omega),c4 y (by omega) (by omega) (by omega) (by omega),
      b2 y (by omega) (by omega) (by omega),a2 y (by omega) (by omega)]
  have m5 : ∀ z, (z < c.fr ∨ c.fr+(c.W+2) ≤ z) → σ5.mem z = σ.mem z := fun z hz => by
    rw [e3,d3,c5,b3 z hz,a3]
  have st5 : L2wjSt c μ0 live0 σ5 r2 Ps (c.slot rem 0 0 0) := by
    obtain ⟨s1,s2,s3,s4,s5,s6⟩ := sT
    refine ⟨s1.keep fun y hy => l5 y (by omega),by rw [l5 50 (by omega),s2],
      fun z hz => by rw [m5 z (Or.inl hz)]; exact s3 z hz,s4.trans b4,?_,hgG.trans hG⟩
    exact s5.mono (fun z hz => m5 z (by omega)) b4 hG
  have hRP : 0 < c.RPOf rem := pow_pos l2wj_rows_pos _
  have hCP : 0 < c.CPOf rem := pow_pos l2wj_cols_pos _
  have k24 : σ5.loc 24 = ((c.depOf rem : ℕ) : ℤ) := by rw [e2 24 (by omega),d2 24 (by omega)]; exact c1
  have k26 : σ5.loc 26 = ((c.RPOf rem : ℕ) : ℤ) := by rw [e2 26 (by omega),d2 26 (by omega)]; exact c2
  have k27 : σ5.loc 27 = ((c.CPOf rem : ℕ) : ℤ) := by rw [e2 27 (by omega),d2 27 (by omega)]; exact c3
  have k30 : σ5.loc 30 = ((0/c.k : ℕ) : ℤ) := by rw [e1]; simp
  have k33 : σ5.loc 33 = ((0%c.k : ℕ) : ℤ) := by rw [e2 33 (by omega),d1]; simp
  -- the rounds
  refine IEnds.forVar (i := 34) (hi := k 4 *' v 9)
    (fun τ σ' r' => L2wjSt c μ0 live0 σ' r'
      (Ps ++ (List.range τ).flatMap (c.τJobs μ0 (c.depOf rem) (c.RPOf rem) (c.CPOf rem) rem))
      (c.slot rem τ 0 0) ∧ σ'.loc 30 = ((τ/c.k : ℕ) : ℤ) ∧ σ'.loc 33 = ((τ%c.k : ℕ) : ℤ) ∧
      (∀ y, (y < 30 ∨ 52 < y) → σ'.loc y = σ5.loc y) ∧ r2 ⊆ r')
    (4*c.k) (fun τ => c.tauTime μ0 (c.RPOf rem) (c.CPOf rem) rem τ) ?_ ?_ ?_ ?_ ?_ ?_
  · obtain ⟨s1,s2,s3,s4,s5,s6⟩ := st5
    refine ⟨⟨s1.keep fun y hy => by dsimp only; exact Function.update_of_ne (by omega) _ _,
      by dsimp only; rw [Function.update_of_ne (by omega),s2]; simp,s3,s4,by simpa using s5,s6⟩,
      by dsimp only; rw [Function.update_of_ne (by omega)]; exact k30,
      by dsimp only; rw [Function.update_of_ne (by omega)]; exact k33,
      fun y hy => by dsimp only; exact Function.update_of_ne (by omega) _ _,le_rfl⟩
  · rintro τ σ' r' hτ hloc ⟨i1,i2,i3,i4,i5⟩
    have hle := l2wj_flatMap_len_le (c.τJobs μ0 (c.depOf rem) (c.RPOf rem) (c.CPOf rem) rem) hτ
    have hrj : (c.remJobs μ0 rem).length =
        ((List.range (4*c.k)).flatMap (c.τJobs μ0 (c.depOf rem) (c.RPOf rem) (c.CPOf rem) rem)).length :=
      rfl
    refine IEnds.mono (l2wjTau_iends (dd := c.depOf rem) (RP := c.RPOf rem) (CP := c.CPOf rem)
      (rem := rem) (τ := τ) i1 inp hsp (by rw [List.length_append]; omega)
      (((i4 21 (by omega)).trans (l5 21 (by omega))).trans h21) hloc i2 i3
      ((i4 24 (by omega)).trans k24) ((i4 26 (by omega)).trans k26) ((i4 27 (by omega)).trans k27)
      hrem hτ le_rfl hRP hCP) le_rfl ?_
    rintro σ'' r'' ⟨e1,e2,e3,e4,e5⟩
    refine ⟨by rw [e4 34 (by omega),hloc],?_,?_,?_,?_,i5.trans e5⟩
    · obtain ⟨s1,s2,s3,s4,s5,s6⟩ := e1
      refine ⟨s1.keep fun y hy => by dsimp only; exact Function.update_of_ne (by omega) _ _,
        by dsimp only; rw [Function.update_of_ne (by omega),s2,List.range_succ,List.flatMap_append,
          List.flatMap_singleton,← List.append_assoc],s3,s4,?_,s6⟩
      simp only
      rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,← List.append_assoc]
      exact s5
    · dsimp only; rw [Function.update_of_ne (by omega)]; exact e2
    · dsimp only; rw [Function.update_of_ne (by omega)]; exact e3
    · intro y hy
      dsimp only; rw [Function.update_of_ne (by omega),e4 y (by omega)]; exact i4 y hy
  · rintro σ' r' hloc ⟨i1,i2,i3,i4,i5⟩
    refine ⟨?_,fun y hy => (i4 y (by omega)).trans (l5 y (by omega)),b4.trans i5⟩
    have e : c.slot rem (4*c.k) 0 0 = c.slot (rem+1) 0 0 0 := by unfold L2wjCfg.slot; ring
    rw [← e]; exact i1
  · rintro τ σ' r' hτ hloc ⟨i1,i2,i3,i4,i5⟩
    have h := ESR.mulN (lim := lim) (r := r') (ESR.const (n := 4) (hW 4 (by omega)))
      (ESR.var (((i4 9 (by omega)).trans (l5 9 (by omega))).trans hR.l9)) (hW _ (by omega))
    exact ⟨h.1,h.2.1,h.2.2⟩
  · exact hW _ (by omega)
  · refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.sum_le_sum
      (g := fun τ => c.tauTime μ0 (c.RPOf rem) (c.CPOf rem) rem τ+10)
      fun j _ => by simp only [Expr.cost]; omega) _) _) ?_
    simp only [Expr.cost,L2wjCfg.remTime]; omega

end Loops

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_IJobsBody` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 index stage, jobs: the prelude, the loop over class budgets, the record, the whole body
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Light.Sec2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace L2wjCfg

variable (c : L2wjCfg)

/-- All jobs (for `k > 0`). -/
def allJobs (μ : ℕ → ℤ) : List L2wjRaw := (List.range (c.Mh+1)).flatMap (c.remJobs μ)
/-- The jobs of the body. -/
def jobsOut (μ : ℕ → ℤ) : List L2wjRaw := if c.k = 0 then [] else c.allJobs μ
/-- The time of the loop over class budgets. -/
def loopTime (μ : ℕ → ℤ) : ℕ := (∑ rem ∈ Finset.range (c.Mh+1), (c.remTime μ rem+10))+8

end L2wjCfg

section Body

variable {lim : Limits} {P : Program} {d : ℕ} {c : L2wjCfg} {μ0 : ℕ → ℤ} {live0 : Set ℤ}

/-- The prelude time. -/
def l2wjPreTime (c : L2wjCfg) (K : ℕ) : ℕ := 12*c.M+10*K+20*c.W+16*c.Mh+800

set_option maxHeartbeats 32000000 in
theorem l2wjPre_iends {b : ℕ} {σ : State} {r : Set ℤ} (c : L2wjCfg) {s p K : ℕ}
    (hb1 : P[b+1]? = some pcClog4Body) (hb2 : P[b+2]? = some pcCeilBody)
    (hd : d < lim.depth) (hA : ∀ z, z ≤ lim.space → (z : ℤ) ≤ lim.word)
    (h1 : σ.loc 1 = c.r) (h2 : σ.loc 2 = c.fr)
    (m3 : σ.mem (c.r+3) = c.lay) (m10 : σ.mem (c.lay+10) = c.stop) (m0 : σ.mem c.stop = c.n)
    (m5 : σ.mem (c.stop+5) = s) (m6 : σ.mem (c.stop+6) = p) (mpt : σ.mem (c.r+5) = c.pt)
    (mct : σ.mem (c.r+6) = c.ct) (mbt : σ.mem (c.r+7) = c.bt)
    (lr : ∀ i < 8, ((c.r+i : ℕ) : ℤ) ∈ r) (l10 : ((c.lay+10 : ℕ) : ℤ) ∈ r) (l0 : (c.stop : ℤ) ∈ r)
    (l5 : ((c.stop+5 : ℕ) : ℤ) ∈ r) (l6 : ((c.stop+6 : ℕ) : ℤ) ∈ r)
    (hrf : c.r+8 ≤ c.fr) (hlay : c.lay+11 ≤ c.fr) (hstop : c.stop+7 ≤ c.fr) (hn1 : 1 ≤ c.n)
    (hM : c.M = Nat.clog 4 (s*p)) (hM4 : 4^c.M ≤ 2*c.n) (hK : ∀ j, j < K ↔ 1000*j < 10107*c.M)
    (hKle : K ≤ 11*c.M+1) (hMK : c.M ≤ K) (hk : c.k = K-c.M) (hWd : c.W = (36*c.M+24)/25)
    (hMh : c.Mh = c.M/2) (hroom : c.tab+2^20*(c.n+1)^2 ≤ lim.space) :
    IEnds lim P d (l2wjPre b) σ r (l2wjPreTime c K) (fun σ' r' =>
      c.Regs σ' ∧ σ'.loc 50 = 0 ∧ σ'.mem = σ.mem ∧ r ⊆ r') := by
  have hMn : c.M ≤ 2*c.n := (Nat.lt_pow_self (by norm_num : 1 < 4)).le.trans hM4
  have hft := c.fr_le_tab
  have hrcE : c.rc = c.fr+c.W+2 := rfl
  have hgE : c.gbase = c.rc+5 := rfl
  have hP : 2^20*(c.n+1)^2 = 2^20*(c.n*c.n)+2^21*c.n+2^20 := by ring
  have hnn : c.n ≤ c.n*c.n := Nat.le_mul_of_pos_right _ (by omega)
  have hNs : c.n*c.n ≤ lim.space := by omega
  have hsm : ∀ z, z ≤ 2^20*(c.n*c.n)+2^21*c.n+2^20 → (z : ℤ) ≤ lim.word := fun z hz =>
    hA z (by omega)
  have hIm : c.Imax ≤ c.tab := by unfold L2wjCfg.tab; omega
  have hN1 : 1 ≤ c.N := by unfold L2wjCfg.N; nlinarith
  have hr1 : 1 ≤ c.runs := by unfold L2wjCfg.runs; omega
  have hp1 : (c.Mh+1)*(4*c.k) ≤ (c.Mh+1)*(4*c.k)*c.N := Nat.le_mul_of_pos_right _ hN1
  have hp2 : (c.Mh+1)*(4*c.k)*c.N ≤ c.Imax := Nat.le_mul_of_pos_right _ hr1
  unfold l2wjPre l2wjPreTime
  -- lay
  refine IEnds.setG (ESR.load (w := ((c.lay : ℕ) : ℤ)) (ESR.addN (ESR.var h1)
    (ESR.const (hsm 3 (by omega))) (hA _ (by omega))) (by omega) m3 (lr 3 (by omega)))
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ1 a1 o1 n1 => ?_
  -- stop
  refine IEnds.setG (ESR.load (w := ((c.stop : ℕ) : ℤ)) (ESR.addN (ESR.var a1)
    (ESR.const (hsm 10 (by omega))) (hA _ (by omega))) (by omega) (by rw [n1]; exact m10) l10)
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ2 a2 o2 n2 => ?_
  -- n
  refine IEnds.setG (ESR.load (w := ((c.n : ℕ) : ℤ)) (ESR.var a2) (by omega) (by rw [n2,n1]; exact m0) l0)
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ3 a3 o3 n3 => ?_
  -- N
  refine IEnds.setG (ESR.mulN (ESR.var a3) (ESR.var a3) (hA _ hNs) : ESR lim σ3 r (v 5 *' v 5) ((c.N : ℕ) : ℤ))
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ4 a4 o4 n4 => ?_
  -- pt
  refine IEnds.setG (ESR.load (w := ((c.pt : ℕ) : ℤ)) (ESR.addN (ESR.var (((((o4 1 (by omega)).trans (o3 1 (by omega))).trans (o2 1 (by omega))).trans (o1 1 (by omega))).trans h1))
    (ESR.const (hsm 5 (by omega))) (hA _ (by omega))) (by omega) (by rw [n4,n3,n2,n1]; exact mpt) (lr 5 (by omega)))
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ5 a5 o5 n5 => ?_
  -- ct
  refine IEnds.setG (ESR.load (w := ((c.ct : ℕ) : ℤ)) (ESR.addN (ESR.var ((((((o5 1 (by omega)).trans (o4 1 (by omega))).trans (o3 1 (by omega))).trans (o2 1 (by omega))).trans (o1 1 (by omega))).trans h1))
    (ESR.const (hsm 6 (by omega))) (hA _ (by omega))) (by omega) (by rw [n5,n4,n3,n2,n1]; exact mct) (lr 6 (by omega)))
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ6 a6 o6 n6 => ?_
  -- bt
  refine IEnds.setG (ESR.load (w := ((c.bt : ℕ) : ℤ)) (ESR.addN (ESR.var (((((((o6 1 (by omega)).trans (o5 1 (by omega))).trans (o4 1 (by omega))).trans (o3 1 (by omega))).trans (o2 1 (by omega))).trans (o1 1 (by omega))).trans h1))
    (ESR.const (hsm 7 (by omega))) (hA _ (by omega))) (by omega) (by rw [n6,n5,n4,n3,n2,n1]; exact mbt) (lr 7 (by omega)))
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ7 a7 o7 n7 => ?_
  -- M
  have hσ7m : σ7.mem = σ.mem := by rw [n7,n6,n5,n4,n3,n2,n1]
  have hs7 : ESR lim σ7 r (M (v 4 +' k 5)) (s : ℤ) :=
    ESR.load (ESR.addN (ESR.var ((((((o7 4 (by omega)).trans (o6 4 (by omega))).trans (o5 4 (by omega))).trans (o4 4 (by omega))).trans (o3 4 (by omega))).trans a2)) (ESR.const (hsm 5 (by omega))) (hA _ (by omega))) (by omega)
      (by rw [hσ7m]; exact m5) l5
  have hp7 : ESR lim σ7 r (M (v 4 +' k 6)) (p : ℤ) :=
    ESR.load (ESR.addN (ESR.var ((((((o7 4 (by omega)).trans (o6 4 (by omega))).trans (o5 4 (by omega))).trans (o4 4 (by omega))).trans (o3 4 (by omega))).trans a2)) (ESR.const (hsm 6 (by omega))) (hA _ (by omega))) (by omega)
      (by rw [hσ7m]; exact m6) l6
  have hclog := l2_clog_imeets (P := P) (d := d+1) (μ := σ7.mem) (r := r) (s := s) (q := p)
    (B := 2*c.n+4) hb1 (hsm _ (by omega)) (by rw [← hM]; omega) (by omega)
  rw [← hM] at hclog
  refine IEnds.callG (x := 8) hclog (.cons hs7 (.cons hp7 .nil)) hd
    (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega)
    fun ret μ' r8 ⟨e1,e2,e3⟩ σ8 a8 o8 n8 => ?_
  rw [e1] at a8
  rw [e2] at n8
  -- K
  refine IEnds.callG (x := 9) (l2wbk_ceil_imeets (M := c.M) (T := K) (B := 10107*c.M+1000*K+20000)
    hb2 (hsm _ (by omega)) hK (by omega) (by omega) (by omega)) (.cons (ESR.var a8) .nil) hd
    (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega)
    fun ret' μ'' r9 ⟨f1,f2,f3⟩ σ9 a9 o9 n9 => ?_
  rw [f1] at a9
  rw [f2] at n9
  -- k
  have e10 : ESR lim σ9 r9 (v 9 -' v 8) ((c.k : ℕ) : ℤ) := by
    rw [hk]; exact ESR.subN (ESR.var a9) (ESR.var ((o9 8 (by omega)).trans a8)) hMK (hsm _ (by omega))
  refine IEnds.setG e10 (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ10 a10 o10 n10 => ?_
  -- S
  refine IEnds.setG (ESR.addN (ESR.const (hsm 4 (by omega))) (ESR.mulN (ESR.const (hsm 4 (by omega)))
    (ESR.var a10) (hsm _ (by omega))) (hsm _ (by omega)) : ESR lim σ10 r9 (k 4 +' k 4 *' v 9) ((c.S : ℕ) : ℤ))
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ11 a11 o11 n11 => ?_
  -- runs
  refine IEnds.setG (ESR.addN (ESR.mulN (ESR.const (hsm 2 (by omega))) (ESR.addN (ESR.var ((((o11 8 (by omega)).trans (o10 8 (by omega))).trans (o9 8 (by omega))).trans a8))
    (ESR.var ((o11 9 (by omega)).trans a10)) (hsm _ (by omega))) (hsm _ (by omega))) (ESR.const (hsm 1 (by omega)))
    (hsm _ (by omega)) : ESR lim σ11 r9 (k 2 *' (v 8 +' v 9) +' k 1) ((c.runs : ℕ) : ℤ))
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ12 a12 o12 n12 => ?_
  -- W
  refine IEnds.seq (l2wjDivTime (k 36 *' v 8 +' k 24) (k 25) c.W)
    (by
      have := l2wjDiv_iends (lim := lim) (P := P) (d := d) (σ := σ12) (r := r9) (q := 13) (acc := 20)
        (a := k 36 *' v 8 +' k 24) (m := k 25) (A := 36*c.M+24) (Mv := 25) (by omega)
        (fun σ' hl hm => ESR.addN (ESR.mulN (ESR.const (hsm 36 (by omega)))
          (ESR.var ((hl 8 (by omega) (by omega)).trans (((((o12 8 (by omega)).trans (o11 8 (by omega))).trans (o10 8 (by omega))).trans (o9 8 (by omega))).trans a8))) (hsm _ (by omega)))
          (ESR.const (hsm 24 (by omega))) (hsm _ (by omega)))
        (fun σ' hl hm => ESR.const (hsm 25 (by omega))) (by omega) (hsm _ (by omega))
      rw [← hWd] at this; exact this) ?_ (by simp only [Expr.cost,l2wjDivTime,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
  rintro σ13 r13 ⟨a13,o13,n13,hr13⟩
  subst r13
  -- Mh
  refine IEnds.seq (l2wjDivTime (v 8) (k 2) c.Mh)
    (by
      have := l2wjDiv_iends (lim := lim) (P := P) (d := d) (σ := σ13) (r := r9) (q := 14) (acc := 20)
        (a := v 8) (m := k 2) (A := c.M) (Mv := 2) (by omega)
        (fun σ' hl hm => ESR.var ((hl 8 (by omega) (by omega)).trans ((((((o13 8 (by omega) (by omega)).trans (o12 8 (by omega))).trans (o11 8 (by omega))).trans (o10 8 (by omega))).trans (o9 8 (by omega))).trans a8)))
        (fun σ' hl hm => ESR.const (hsm 2 (by omega))) (by omega) (hsm _ (by omega))
      rw [← hMh] at this; exact this) ?_ (by simp only [Expr.cost,l2wjDivTime,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
  rintro σ14 r14 ⟨a14,o14,n14,hr14⟩
  subst r14
  -- rc
  refine IEnds.setG (ESR.addN (ESR.addN (ESR.var (((((((((((((((o14 2 (by omega) (by omega)).trans (o13 2 (by omega) (by omega))).trans (o12 2 (by omega))).trans (o11 2 (by omega))).trans (o10 2 (by omega))).trans (o9 2 (by omega))).trans (o8 2 (by omega))).trans (o7 2 (by omega))).trans (o6 2 (by omega))).trans (o5 2 (by omega))).trans (o4 2 (by omega))).trans (o3 2 (by omega))).trans (o2 2 (by omega))).trans (o1 2 (by omega))).trans h2)) (ESR.var ((o14 13 (by omega) (by omega)).trans a13)) (hA _ (by omega)))
    (ESR.const (hsm 2 (by omega))) (hA _ (by omega)) : ESR lim σ14 r9 (v 2 +' v 13 +' k 2) ((c.rc : ℕ) : ℤ))
    (by simp only [Expr.cost,l2wjDivTime,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ15 a15 o15 n15 => ?_
  -- gbase
  refine IEnds.setG (ESR.addN (ESR.var a15) (ESR.const (hsm 5 (by omega))) (hA _ (by omega)) :
    ESR lim σ15 r9 (v 19 +' k 5) ((c.gbase : ℕ) : ℤ))
    (by simp only [Expr.cost,l2wjDivTime,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ16 a16 o16 n16 => ?_
  -- tab
  have hImE : c.Imax = (c.Mh+1)*(4*c.k)*c.N*c.runs := rfl
  have hTE : c.tab = c.gbase+10*c.Imax := rfl
  have eTab : ESR lim σ16 r9 (v 17 +' k 10 *' ((v 14 +' k 1) *' (k 4 *' v 9) *' v 6 *' v 15))
      ((c.tab : ℕ) : ℤ) :=
    ESR.addN (ESR.var a16) (ESR.mulN (ESR.const (hsm 10 (by omega)))
      (ESR.mulN (ESR.mulN (ESR.mulN (ESR.addN (ESR.var (((o16 14 (by omega)).trans (o15 14 (by omega))).trans a14)) (ESR.const (hsm 1 (by omega)))
        (hsm _ (by omega))) (ESR.mulN (ESR.const (hsm 4 (by omega))) (ESR.var (((((((o16 9 (by omega)).trans (o15 9 (by omega))).trans (o14 9 (by omega) (by omega))).trans (o13 9 (by omega) (by omega))).trans (o12 9 (by omega))).trans (o11 9 (by omega))).trans a10)) (hsm _ (by omega)))
        (hA _ (by omega))) (ESR.var (((((((((((((o16 6 (by omega)).trans (o15 6 (by omega))).trans (o14 6 (by omega) (by omega))).trans (o13 6 (by omega) (by omega))).trans (o12 6 (by omega))).trans (o11 6 (by omega))).trans (o10 6 (by omega))).trans (o9 6 (by omega))).trans (o8 6 (by omega))).trans (o7 6 (by omega))).trans (o6 6 (by omega))).trans (o5 6 (by omega))).trans a4)) (hA _ (by omega))) (ESR.var (((((o16 15 (by omega)).trans (o15 15 (by omega))).trans (o14 15 (by omega) (by omega))).trans (o13 15 (by omega) (by omega))).trans a12)) (hA _ (by omega)))
      (hA _ (by omega))) (hA _ (by omega))
  refine IEnds.setG eTab (by simp only [Expr.cost,l2wjDivTime,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ17 a17 o17 n17 => ?_
  -- #jobs
  refine IEnds.setJ (ESR.const (n := 0) (hsm 0 (by omega))) (by simp only [Expr.cost,l2wjDivTime,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ18 a18 o18 n18 => ⟨?_,by simpa using a18,by rw [n18,n17,n16,n15,n14,n13,n12,n11,n10,n9,n8,n7,n6,n5,n4,n3,n2,n1],e3.trans f3⟩
  exact ⟨(((((((((((((((((((o18 1 (by omega)).trans (o17 1 (by omega))).trans (o16 1 (by omega))).trans (o15 1 (by omega))).trans (o14 1 (by omega) (by omega))).trans (o13 1 (by omega) (by omega))).trans (o12 1 (by omega))).trans (o11 1 (by omega))).trans (o10 1 (by omega))).trans (o9 1 (by omega))).trans (o8 1 (by omega))).trans (o7 1 (by omega))).trans (o6 1 (by omega))).trans (o5 1 (by omega))).trans (o4 1 (by omega))).trans (o3 1 (by omega))).trans (o2 1 (by omega))).trans (o1 1 (by omega))).trans h1),(((((((((((((((((((o18 2 (by omega)).trans (o17 2 (by omega))).trans (o16 2 (by omega))).trans (o15 2 (by omega))).trans (o14 2 (by omega) (by omega))).trans (o13 2 (by omega) (by omega))).trans (o12 2 (by omega))).trans (o11 2 (by omega))).trans (o10 2 (by omega))).trans (o9 2 (by omega))).trans (o8 2 (by omega))).trans (o7 2 (by omega))).trans (o6 2 (by omega))).trans (o5 2 (by omega))).trans (o4 2 (by omega))).trans (o3 2 (by omega))).trans (o2 2 (by omega))).trans (o1 2 (by omega))).trans h2),((((((((((((((((((o18 3 (by omega)).trans (o17 3 (by omega))).trans (o16 3 (by omega))).trans (o15 3 (by omega))).trans (o14 3 (by omega) (by omega))).trans (o13 3 (by omega) (by omega))).trans (o12 3 (by omega))).trans (o11 3 (by omega))).trans (o10 3 (by omega))).trans (o9 3 (by omega))).trans (o8 3 (by omega))).trans (o7 3 (by omega))).trans (o6 3 (by omega))).trans (o5 3 (by omega))).trans (o4 3 (by omega))).trans (o3 3 (by omega))).trans (o2 3 (by omega))).trans a1),(((((((((((((((((o18 4 (by omega)).trans (o17 4 (by omega))).trans (o16 4 (by omega))).trans (o15 4 (by omega))).trans (o14 4 (by omega) (by omega))).trans (o13 4 (by omega) (by omega))).trans (o12 4 (by omega))).trans (o11 4 (by omega))).trans (o10 4 (by omega))).trans (o9 4 (by omega))).trans (o8 4 (by omega))).trans (o7 4 (by omega))).trans (o6 4 (by omega))).trans (o5 4 (by omega))).trans (o4 4 (by omega))).trans (o3 4 (by omega))).trans a2),((((((((((((((((o18 5 (by omega)).trans (o17 5 (by omega))).trans (o16 5 (by omega))).trans (o15 5 (by omega))).trans (o14 5 (by omega) (by omega))).trans (o13 5 (by omega) (by omega))).trans (o12 5 (by omega))).trans (o11 5 (by omega))).trans (o10 5 (by omega))).trans (o9 5 (by omega))).trans (o8 5 (by omega))).trans (o7 5 (by omega))).trans (o6 5 (by omega))).trans (o5 5 (by omega))).trans (o4 5 (by omega))).trans a3),(((((((((((((((o18 6 (by omega)).trans (o17 6 (by omega))).trans (o16 6 (by omega))).trans (o15 6 (by omega))).trans (o14 6 (by omega) (by omega))).trans (o13 6 (by omega) (by omega))).trans (o12 6 (by omega))).trans (o11 6 (by omega))).trans (o10 6 (by omega))).trans (o9 6 (by omega))).trans (o8 6 (by omega))).trans (o7 6 (by omega))).trans (o6 6 (by omega))).trans (o5 6 (by omega))).trans a4),((((((((((((((o18 7 (by omega)).trans (o17 7 (by omega))).trans (o16 7 (by omega))).trans (o15 7 (by omega))).trans (o14 7 (by omega) (by omega))).trans (o13 7 (by omega) (by omega))).trans (o12 7 (by omega))).trans (o11 7 (by omega))).trans (o10 7 (by omega))).trans (o9 7 (by omega))).trans (o8 7 (by omega))).trans (o7 7 (by omega))).trans (o6 7 (by omega))).trans a5),(((((((((((o18 8 (by omega)).trans (o17 8 (by omega))).trans (o16 8 (by omega))).trans (o15 8 (by omega))).trans (o14 8 (by omega) (by omega))).trans (o13 8 (by omega) (by omega))).trans (o12 8 (by omega))).trans (o11 8 (by omega))).trans (o10 8 (by omega))).trans (o9 8 (by omega))).trans a8),(((((((((o18 9 (by omega)).trans (o17 9 (by omega))).trans (o16 9 (by omega))).trans (o15 9 (by omega))).trans (o14 9 (by omega) (by omega))).trans (o13 9 (by omega) (by omega))).trans (o12 9 (by omega))).trans (o11 9 (by omega))).trans a10),((((((((o18 10 (by omega)).trans (o17 10 (by omega))).trans (o16 10 (by omega))).trans (o15 10 (by omega))).trans (o14 10 (by omega) (by omega))).trans (o13 10 (by omega) (by omega))).trans (o12 10 (by omega))).trans a11),
    (((((((((((((o18 11 (by omega)).trans (o17 11 (by omega))).trans (o16 11 (by omega))).trans (o15 11 (by omega))).trans (o14 11 (by omega) (by omega))).trans (o13 11 (by omega) (by omega))).trans (o12 11 (by omega))).trans (o11 11 (by omega))).trans (o10 11 (by omega))).trans (o9 11 (by omega))).trans (o8 11 (by omega))).trans (o7 11 (by omega))).trans a6),((((((((((((o18 12 (by omega)).trans (o17 12 (by omega))).trans (o16 12 (by omega))).trans (o15 12 (by omega))).trans (o14 12 (by omega) (by omega))).trans (o13 12 (by omega) (by omega))).trans (o12 12 (by omega))).trans (o11 12 (by omega))).trans (o10 12 (by omega))).trans (o9 12 (by omega))).trans (o8 12 (by omega))).trans a7),((((((o18 13 (by omega)).trans (o17 13 (by omega))).trans (o16 13 (by omega))).trans (o15 13 (by omega))).trans (o14 13 (by omega) (by omega))).trans a13),(((((o18 14 (by omega)).trans (o17 14 (by omega))).trans (o16 14 (by omega))).trans (o15 14 (by omega))).trans a14),(((((((o18 15 (by omega)).trans (o17 15 (by omega))).trans (o16 15 (by omega))).trans (o15 15 (by omega))).trans (o14 15 (by omega) (by omega))).trans (o13 15 (by omega) (by omega))).trans a12),((o18 16 (by omega)).trans a17),(((o18 17 (by omega)).trans (o17 17 (by omega))).trans a16),((((o18 19 (by omega)).trans (o17 19 (by omega))).trans (o16 19 (by omega))).trans a15)⟩

set_option maxHeartbeats 16000000 in
theorem l2wjLoop_iends {b : ℕ} {σ : State} {r : Set ℤ}
    (sT : L2wjSt c μ0 live0 σ r [] c.gbase) (inp : c.InOk μ0 live0) (std : Std lim)
    (hd : d < lim.depth) (hb3 : P[b+3]? = some binomBody)
    (hroom : c.tab+8*(c.allJobs μ0).length ≤ lim.space) (hk : 0 < c.k) (hWk : c.W ≤ c.k)
    (hMW : c.Mh ≤ c.W) (hBw : ((c.Bw : ℕ) : ℤ) ≤ lim.word) (hsm : c.Mh*c.W+c.k+1 ≤ c.Bw) :
    IEnds lim P d (Stmt.for 21 (v 14 +' k 1) (l2wjRem b)) σ r (c.loopTime μ0)
      (fun σ' r' => L2wjSt c μ0 live0 σ' r' (c.allJobs μ0) (c.slot (c.Mh+1) 0 0 0) ∧
        (∀ y, y < 20 → σ'.loc y = σ.loc y) ∧ r ⊆ r') := by
  have hR := sT.1
  have hft := c.fr_le_tab
  have hsp : (lim.space : ℤ) ≤ lim.word := std.space_le
  have hW : ∀ z ≤ lim.space, (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hsp
  have hMs : c.Mh+1 ≤ lim.space := by
    have := inp.clsb; omega
  refine IEnds.forVar (i := 21) (hi := v 14 +' k 1)
    (fun rem σ' r' => L2wjSt c μ0 live0 σ' r' ((List.range rem).flatMap (c.remJobs μ0))
      (c.slot rem 0 0 0) ∧ (∀ y, (y < 20 ∨ 52 < y) → σ'.loc y = σ.loc y) ∧ r ⊆ r')
    (c.Mh+1) (fun rem => c.remTime μ0 rem) ?_ ?_ ?_ ?_ (hW _ hMs) ?_
  · obtain ⟨s1,s2,s3,s4,s5,s6⟩ := sT
    have e : c.slot 0 0 0 0 = c.gbase := by unfold L2wjCfg.slot; simp
    refine ⟨⟨s1.keep fun y hy => by dsimp only; exact Function.update_of_ne (by omega) _ _,
      by dsimp only; rw [Function.update_of_ne (by omega),s2]; simp,s3,s4,by simpa [e] using s5,
      by rw [e]⟩,fun y hy => by dsimp only; exact Function.update_of_ne (by omega) _ _,le_rfl⟩
  · rintro rem σ' r' hrem hloc ⟨i1,i2,i3⟩
    have hle := l2wj_flatMap_len_le (c.remJobs μ0) hrem
    refine IEnds.mono (l2wjRem_iends (b := b) (rem := rem) i1 inp std hd hb3
      (by unfold L2wjCfg.allJobs at hroom; omega) hloc (by omega) hk hWk hMW le_rfl hBw hsm)
      le_rfl ?_
    rintro σ'' r'' ⟨e1,e2,e3⟩
    refine ⟨by rw [e2 21 (by omega),hloc],?_,?_,i3.trans e3⟩
    · obtain ⟨s1,s2,s3,s4,s5,s6⟩ := e1
      refine ⟨s1.keep fun y hy => by dsimp only; exact Function.update_of_ne (by omega) _ _,
        by dsimp only; rw [Function.update_of_ne (by omega),s2,List.range_succ,List.flatMap_append,
          List.flatMap_singleton],s3,s4,?_,s6⟩
      simp only
      rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
      exact s5
    · intro y hy
      dsimp only; rw [Function.update_of_ne (by omega),e2 y (by omega)]; exact i2 y hy
  · rintro σ' r' hloc ⟨i1,i2,i3⟩
    exact ⟨i1,fun y hy => i2 y (by omega),i3⟩
  · rintro rem σ' r' hrem hloc ⟨i1,i2,i3⟩
    have h := ESR.addN (lim := lim) (r := r') (ESR.var ((i2 14 (by omega)).trans hR.l14))
      (ESR.const (n := 1) (hW 1 (by omega))) (hW _ hMs)
    exact ⟨h.1,h.2.1,h.2.2⟩
  · refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.sum_le_sum
      (g := fun rem => c.remTime μ0 rem+10) fun j _ => by simp only [Expr.cost]; omega) _) _) ?_
    simp only [Expr.cost,L2wjCfg.loopTime]; omega

/-- The time of the record. -/
def l2wjPostTime : ℕ :=
  l2wjStoresTime (v 19) [v 16 +' k 8 *' v 50,v 16,v 50,v 3,M (v 1 +' k 4)]+2

set_option maxHeartbeats 8000000 in
theorem l2wjPost_iends {σ : State} {r : Set ℤ} {D : List L2wjRaw} {Bz : ℤ} (hR : c.Regs σ)
    (h50 : σ.loc 50 = D.length) (mB : σ.mem (c.r+4) = Bz) (lB : ((c.r+4 : ℕ) : ℤ) ∈ r)
    (hrf : c.r+5 ≤ c.fr) (hroom : c.tab+8*D.length ≤ lim.space)
    (hA : ∀ z, z ≤ lim.space → (z : ℤ) ≤ lim.word) :
    IEnds lim P d l2wjPost σ r l2wjPostTime (fun σ' r' => σ'.loc 0 = c.rc ∧
      Seg σ'.mem c.rc [((c.tab+8*D.length : ℕ) : ℤ),(c.tab : ℤ),(D.length : ℤ),(c.lay : ℤ),Bz] ∧
      (∀ z, (z < c.rc ∨ c.rc+5 ≤ z) → σ'.mem z = σ.mem z) ∧ r ⊆ r' ∧
      ∀ j < 5, ((c.rc+j : ℕ) : ℤ) ∈ r') := by
  have hft := c.fr_le_tab
  have hrc : c.rc+5 ≤ c.tab := by unfold L2wjCfg.tab L2wjCfg.gbase; omega
  have hrc' : c.fr < c.rc := by unfold L2wjCfg.rc; omega
  unfold l2wjPost
  refine IEnds.seq (l2wjStoresTime (v 19) [v 16 +' k 8 *' v 50,v 16,v 50,v 3,M (v 1 +' k 4)])
    (l2wjStores_iends (B := c.rc) (i := 0)
      (zs := [((c.tab+8*D.length : ℕ) : ℤ),(c.tab : ℤ),(D.length : ℤ),(c.lay : ℤ),Bz])
      (by simp; omega) (hA _ (by simp; omega)) ?_) ?_ (by unfold l2wjPostTime; omega)
  · intro σ' r' hl hm hr
    have l : ∀ y, σ'.loc y = σ.loc y := fun y => by rw [hl]
    refine ⟨ESR.var ((l 19).trans hR.l19),.cons (ESR.addN (ESR.var ((l 16).trans hR.l16))
      (ESR.mulN (ESR.const (hA 8 (by omega))) (ESR.var ((l 50).trans h50)) (hA _ (by omega)))
      (hA _ (by omega))) (.cons (ESR.var ((l 16).trans hR.l16)) (.cons (ESR.var ((l 50).trans h50))
      (.cons (ESR.var ((l 3).trans hR.l3)) (.cons (ESR.load (ESR.addN (ESR.var ((l 1).trans hR.l1))
        (ESR.const (hA 4 (by omega))) (hA _ (by omega))) (by omega)
        (by rw [hm _ (Or.inl (by omega))]; exact mB) (hr lB)) .nil))))⟩
  · rintro σ1 r1 ⟨a1,a2,a3,a4,a5⟩
    refine IEnds.setJ (ESR.var (((congrFun a1 19).trans hR.l19)))
      (by unfold l2wjPostTime; simp only [Expr.cost]; omega) fun σ2 b1 b2 b3 => ⟨b1,?_,?_,a4,?_⟩
    · intro i hi
      rw [b3]
      have := a2 i (by simpa using hi)
      simpa using this
    · intro z hz; rw [b3]; exact a3 z (by simpa using hz)
    · intro j hj; have := a5 j (by simpa using hj); simpa using this

end Body

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_IJobsRun` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 index stage, jobs: the whole body (prelude, `k = 0` test, loop, record)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Light.Sec2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- The time of the body. -/
def l2wjBodyTime (c : L2wjCfg) (K : ℕ) (μ : ℕ → ℤ) : ℕ :=
  l2wjPreTime c K+(4+(if c.k = 0 then 0 else c.loopTime μ))+l2wjPostTime

theorem L2wjCfg.slot_top (c : L2wjCfg) : c.slot (c.Mh+1) 0 0 0 = c.tab := by
  unfold L2wjCfg.slot L2wjCfg.tab L2wjCfg.Imax; ring

section Body

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 16000000 in
theorem l2wjBody_iends {b : ℕ} {σ : State} {r : Set ℤ} (c : L2wjCfg) {s p K : ℕ} {Bz : ℤ}
    (hb1 : P[b+1]? = some pcClog4Body) (hb2 : P[b+2]? = some pcCeilBody)
    (hb3 : P[b+3]? = some binomBody) (std : Std lim) (hd : d < lim.depth)
    (h1 : σ.loc 1 = c.r) (h2 : σ.loc 2 = c.fr)
    (m3 : σ.mem (c.r+3) = c.lay) (m4 : σ.mem (c.r+4) = Bz) (m10 : σ.mem (c.lay+10) = c.stop)
    (m0 : σ.mem c.stop = c.n) (m5 : σ.mem (c.stop+5) = s) (m6 : σ.mem (c.stop+6) = p)
    (mpt : σ.mem (c.r+5) = c.pt) (mct : σ.mem (c.r+6) = c.ct) (mbt : σ.mem (c.r+7) = c.bt)
    (lr : ∀ i < 8, ((c.r+i : ℕ) : ℤ) ∈ r) (l10 : ((c.lay+10 : ℕ) : ℤ) ∈ r) (l0 : (c.stop : ℤ) ∈ r)
    (l5 : ((c.stop+5 : ℕ) : ℤ) ∈ r) (l6 : ((c.stop+6 : ℕ) : ℤ) ∈ r)
    (hrf : c.r+8 ≤ c.fr) (hlay : c.lay+11 ≤ c.fr) (hstop : c.stop+7 ≤ c.fr) (hn1 : 1 ≤ c.n)
    (hM : c.M = Nat.clog 4 (s*p)) (hM4 : 4^c.M ≤ 2*c.n) (hK : ∀ j, j < K ↔ 1000*j < 10107*c.M)
    (hKle : K ≤ 11*c.M+1) (hMK : c.M ≤ K) (hk : c.k = K-c.M) (hWd : c.W = (36*c.M+24)/25)
    (hMh : c.Mh = c.M/2) (hWk : 0 < c.k → c.W ≤ c.k) (hMW : c.Mh ≤ c.W)
    (inp : 0 < c.k → c.InOk σ.mem r)
    (hroom : c.tab+8*(c.jobsOut σ.mem).length+2^20*(c.n+1)^2 ≤ lim.space)
    (hBw : ((c.Bw : ℕ) : ℤ) ≤ lim.word) (hsm : c.Mh*c.W+c.k+1 ≤ c.Bw) :
    IEnds lim P d (l2wjBody b) σ r (l2wjBodyTime c K σ.mem) (fun σ' r' =>
      σ'.loc 0 = c.rc ∧
      Seg σ'.mem c.rc [((c.tab+8*(c.jobsOut σ.mem).length : ℕ) : ℤ),(c.tab : ℤ),
        ((c.jobsOut σ.mem).length : ℤ),(c.lay : ℤ),Bz] ∧
      (∀ j < 5, ((c.rc+j : ℕ) : ℤ) ∈ r') ∧ L2wjTab c σ'.mem r' c.tab (c.jobsOut σ.mem) ∧
      (∀ z < c.fr, σ'.mem z = σ.mem z) ∧ r ⊆ r') := by
  have hA : ∀ z, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) std.space_le
  have hft := c.fr_le_tab
  have hrcE : c.rc = c.fr+c.W+2 := rfl
  have hgE : c.gbase = c.rc+5 := rfl
  have hgt : c.gbase ≤ c.tab := by unfold L2wjCfg.tab; omega
  unfold l2wjBody l2wjBodyTime
  obtain ⟨B,hB⟩ : ∃ B, B = (if c.k = 0 then 0 else c.loopTime σ.mem) := ⟨_,rfl⟩
  rw [← hB]
  refine IEnds.seq (l2wjPreTime c K) (l2wjPre_iends c hb1 hb2 hd hA h1 h2 m3 m10 m0 m5 m6 mpt mct mbt
    lr l10 l0 l5 l6 hrf hlay hstop hn1 hM hM4 hK hKle hMK hk hWd hMh (by omega)) ?_ (by omega)
  rintro σ1 r1 ⟨R1,z1,mm1,rr1⟩
  have st1 : L2wjSt c σ.mem r σ1 r1 [] c.gbase :=
    ⟨R1,by rw [z1]; simp,fun z _ => by rw [mm1],rr1,fun j hj => absurd hj (by simp),le_rfl⟩
  refine IEnds.seq (4+B) (Q₁ := fun σ' r' => L2wjSt c σ.mem r σ' r' (c.jobsOut σ.mem) c.tab ∧
    (∀ y, y < 20 → σ'.loc y = σ1.loc y) ∧ r1 ⊆ r') ?_ ?_ (by omega)
  · obtain ⟨q1,q2,q3⟩ := ESR.eq_cond (lim := lim) (r := r1) (σ := σ1) (ESR.var R1.l9)
      (ESR.const (n := 0) (hA 0 (by omega)))
    refine IEnds.ite q1 q3 (fun h => ?_) (fun h => ?_) (by simp only [Cond.cost,Expr.cost]; omega)
    · have hk0 : c.k = 0 := by have := q2.mp h; exact_mod_cast this
      have hj : c.jobsOut σ.mem = [] := by simp [L2wjCfg.jobsOut,hk0]
      rw [hj]
      obtain ⟨s1,s2,s3,s4,s5,s6⟩ := st1
      exact IEnds.skip ⟨⟨s1,s2,s3,s4,fun j hj => absurd hj (by simp),hgt⟩,fun _ _ => rfl,le_rfl⟩
    · have hk0 : c.k ≠ 0 := fun h' => h (q2.mpr (by simp [h']))
      have hj : c.jobsOut σ.mem = c.allJobs σ.mem := by simp [L2wjCfg.jobsOut,hk0]
      rw [hj] at hroom ⊢
      rw [hB,if_neg hk0]
      refine IEnds.mono (l2wjLoop_iends (b := b) st1 (inp (by omega)) std hd hb3 (by omega) (by omega)
        (hWk (by omega)) hMW hBw hsm) (by simp only [Cond.cost,Expr.cost]; omega) ?_
      rintro σ' r' ⟨e1,e2,e3⟩
      rw [c.slot_top] at e1
      exact ⟨e1,e2,e3⟩
  · rintro σ2 r2 ⟨st2,f2,rr2⟩
    obtain ⟨s1,s2,s3,s4,s5,s6⟩ := st2
    refine IEnds.mono (l2wjPost_iends (D := c.jobsOut σ.mem) (Bz := Bz) s1 s2
      (by rw [s3 _ (by omega)]; exact m4) (s4 (lr 4 (by omega))) (by omega) (by omega) hA)
      (by omega) ?_
    rintro σ3 r3 ⟨g1,g2,g3,g4,g5⟩
    refine ⟨g1,g2,g5,s5.mono (fun z hz => g3 z (by omega)) g4 le_rfl,
      fun z hz => by rw [g3 z (by omega)]; exact s3 z hz,rr1.trans (rr2.trans g4)⟩

end Body

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_IJobsLink` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 index stage, jobs: the jobs the body writes are the plan of the grid items

`l2wjCfgOf` fixes the scalars of a run from the instance. The input tables give `InOk`
(`l2wj_inOk`); the table rows are `(l2wIxPlan items).map l2wjToRaw` (`l2wj_allJobs_eq`); the
table and the record give `L2WPlanAt` (`l2wj_planAt`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Light.Sec2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- A job as the table stores it. -/
def l2wjToRaw {M k : ℕ} (J : L2WJob M k) : L2wjRaw := ⟨J.rows,J.cols,J.depth,l2wGroupWords J.grp⟩

theorem l2wj_flatMap_congr {α β : Type*} {l : List α} {f g : α → List β} (h : ∀ a ∈ l, f a = g a) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons]
    rw [h a (by simp),ih (fun b hb => h b (by simp [hb]))]

theorem l2wj_span_get {live : Set ℤ} {a : ℕ} {n : ℤ} (h : oracleLightDenseSpan live (a : ℤ) n)
    {i : ℕ} (hi : (i : ℤ) < n) : ((a+i : ℕ) : ℤ) ∈ live := by
  have := h i (by positivity) hi; push_cast; exact this

theorem l2wj_headD_map {f : ℕ → ℕ} {L : ℕ} (hL : 0 < L) : ((List.range L).map f).headD 0 = f 0 := by
  obtain ⟨m,rfl⟩ : ∃ m, L = m+1 := ⟨L-1,by omega⟩
  rw [List.range_succ_eq_map]; simp

theorem l2wj_toNat {z : ℕ} : ((z : ℤ)).toNat = z := Int.toNat_natCast z

section Link

variable (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)

/-- The scalars of a run, from the instance. -/
def l2wjCfgOf (r fr lay stop pt ct bt : ℕ) : L2wjCfg :=
  ⟨r,fr,lay,stop,x.n,pt,ct,bt,mid x hp,outer x hp,l2Win x hp,mid x hp/2⟩

variable {x hp} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp}

/-- The grid chunking as the table stores it. -/
theorem l2wj_grid_map [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp)
    (g : L2WGroup (mid x hp) (outer x hp)) (rows : List ℕ) (cols : List (ℕ × ℕ × ℕ)) :
    (l2wGridJobs x hp hW g rows cols).map l2wjToRaw =
      l2wjRowJobs rows cols (l2wAction.rows^l2wDepth x hp hW g) (l2wAction.cols^l2wDepth x hp hW g)
        (l2wDepth x hp hW g) (l2wGroupWords g) := by
  simp only [l2wGridJobs,l2wChunks,l2wjRowJobs,l2wjColJobs,List.map_flatMap,List.flatMap_map,
    List.map_map]
  rfl

variable {r fr lay stop pt ct bt : ℕ}

theorem l2wj_bk (c : L2wjCfg) {mem : ℕ → ℤ} {live : Set ℤ} {top : ℕ} (ck : c.k = outer x hp) (cbt : c.bt = bt)
    (hB : L2WBucketsAt x hp hn source mem live bt top) :
    ∀ τ < 4*c.k, ∃ (πp nb op : ℕ) (π off : ℕ → ℕ),
      c.πp mem τ = πp ∧ c.nb mem τ = nb ∧ c.op mem τ = op ∧
      (∀ i < 3, ∃ w : ℕ, mem (c.bt+3*τ+i) = w) ∧
      (∀ i < x.n*x.n, mem (πp+i) = (π i : ℤ) ∧ π i < x.n*x.n) ∧
      (∀ b ≤ nb, mem (op+b) = (off b : ℤ)) ∧
      off 0 = 0 ∧ off nb = x.n*x.n ∧ (∀ b < nb, off b < off (b+1)) ∧
      πp+x.n*x.n ≤ top ∧ op+nb+1 ≤ top ∧
      oracleLightDenseSpan live πp (x.n*x.n) ∧ oracleLightDenseSpan live op (nb+1) := by
  obtain ⟨hB1,hB2,hB3⟩ := hB
  intro τ hτ
  rw [ck] at hτ
  have hk : 0 < outer x hp := by omega
  obtain ⟨πp,nb,op,π,off,hseg,hπ,-,hoff,o0,oN,oinc,-,-,h1,h2,s1,s2⟩ :=
    hB3 (l2wjSideOf (outer x hp) τ) (l2wjOppOf (outer x hp) τ) (τ%outer x hp) (Nat.mod_lt _ hk)
  rw [(l2wj_tau_enc hτ).1] at hseg
  have e0 : mem (bt+3*τ) = πp := by simpa using hseg 0 (by simp)
  have e1 : mem (bt+3*τ+1) = nb := by simpa using hseg 1 (by simp)
  have e2 : mem (bt+3*τ+2) = op := by simpa using hseg 2 (by simp)
  refine ⟨πp,nb,op,π,off,?_,?_,?_,?_,fun i hi => hπ i hi,hoff,o0,oN,oinc,h1,h2,s1,s2⟩
  · simp only [L2wjCfg.πp,l2wjW,cbt,e0,l2wj_toNat]
  · simp only [L2wjCfg.nb,l2wjW,cbt,e1,l2wj_toNat]
  · simp only [L2wjCfg.op,l2wjW,cbt,e2,l2wj_toNat]
  · intro i hi
    interval_cases i
    · exact ⟨πp,by rw [cbt]; simpa using e0⟩
    · exact ⟨nb,by rw [cbt]; exact e1⟩
    · exact ⟨op,by rw [cbt]; exact e2⟩

theorem l2wj_cl (c : L2wjCfg) {mem : ℕ → ℤ} {live : Set ℤ} {top : ℕ} (cMh : c.Mh = mid x hp/2) (cct : c.ct = ct)
    (hC : L2WColsAt x hp plan mem live ct top) :
    ∀ rem ≤ mid x hp/2, ∀ u < 4, ∃ cp : ℕ,
      mem (c.kap rem u) = cp ∧
      mem (c.kap rem u+1) = ((c.colsM mem rem u).length : ℤ) ∧
      c.colsM mem rem u = l2wColsOf x hp plan (decide (2 ≤ u)) (decide (u%2 = 1)) rem ∧
      c.cpo mem rem u = cp ∧
      cp+3*(c.colsM mem rem u).length ≤ top ∧
      oracleLightDenseSpan live cp (3*(c.colsM mem rem u).length) ∧
      c.kap rem u+1 < ct+2*(4*(mid x hp/2+1)) ∧
      (∀ j < 3*(c.colsM mem rem u).length, ∃ w : ℕ, mem (cp+j) = w) := by
  obtain ⟨hC1,hC2,hC3⟩ := hC
  intro rem hrem u hu
  obtain ⟨cp,hseg,htr,hcb,hcs⟩ := hC3 (decide (2 ≤ u)) (decide (u%2 = 1)) rem hrem
  have hκ : l2wKappa x hp (decide (2 ≤ u)) (decide (u%2 = 1)) rem = rem+(c.Mh+1)*u := by
    unfold l2wKappa; rw [cMh]; interval_cases u <;> simp
  rw [hκ] at hseg
  have e0 : mem (c.kap rem u) = cp := by simpa [L2wjCfg.kap,cct] using hseg 0 (by simp)
  have e1 : mem (c.kap rem u+1) =
      ((l2wColsOf x hp plan (decide (2 ≤ u)) (decide (u%2 = 1)) rem).length : ℤ) := by
    simpa [L2wjCfg.kap,cct] using hseg 1 (by simp)
  have hcpo : c.cpo mem rem u = cp := by simp only [L2wjCfg.cpo,l2wjW,e0,l2wj_toNat]
  have hlen : c.clen mem rem u = (l2wColsOf x hp plan (decide (2 ≤ u)) (decide (u%2 = 1)) rem).length := by
    simp only [L2wjCfg.clen,l2wjW,e1,l2wj_toNat]
  have heq : c.colsM mem rem u = l2wColsOf x hp plan (decide (2 ≤ u)) (decide (u%2 = 1)) rem := by
    apply List.ext_getElem
    · simp [L2wjCfg.colsM,hlen]
    · intro b h1 h2
      have t := htr ⟨b,h2⟩
      have t0 := t 0 (by simp)
      have t1 := t 1 (by simp)
      have t2 := t 2 (by simp)
      simp only [List.getElem_cons_zero,List.getElem_cons_succ,Fin.getElem_fin] at t0 t1 t2
      simp only [L2wjCfg.colsM,List.getElem_map,List.getElem_range,hcpo,l2wjW]
      rw [show cp+3*b+0 = cp+3*b by rfl] at t0
      rw [t0,t1,t2]
      simp
  have hk2 : c.kap rem u+1 < ct+2*(4*(mid x hp/2+1)) := by
    unfold L2wjCfg.kap
    have : (c.Mh+1)*u ≤ (c.Mh+1)*3 := Nat.mul_le_mul_left _ (by omega)
    rw [cMh] at this ⊢; rw [cct]; omega
  refine ⟨cp,e0,by rw [heq]; exact e1,heq,hcpo,by rw [heq]; exact hcb,by rw [heq]; exact hcs,hk2,?_⟩
  intro j hj
  rw [heq] at hj
  have t := htr ⟨j/3,by omega⟩
  have e : cp+j = cp+3*(j/3)+j%3 := by omega
  rw [e]
  rcases (by omega : j%3 = 0 ∨ j%3 = 1 ∨ j%3 = 2) with h|h|h <;> rw [h]
  · exact ⟨_,by simpa using t 0 (by simp)⟩
  · exact ⟨_,by simpa using t 1 (by simp)⟩
  · exact ⟨_,by simpa using t 2 (by simp)⟩

theorem l2wj_inOk {mem : ℕ → ℤ} {live : Set ℤ} {top : ℕ}
    (hB : L2WBucketsAt x hp hn source mem live bt top) (hC : L2WColsAt x hp plan mem live ct top)
    (hT : L2WPairTabAt x hp hn source mem live pt top) (htop : top ≤ fr) :
    (l2wjCfgOf x hp r fr lay stop pt ct bt).InOk mem live := by
  set c := l2wjCfgOf x hp r fr lay stop pt ct bt with hc
  have ck : c.k = outer x hp := rfl
  have cbt : c.bt = bt := rfl
  have cct : c.ct = ct := rfl
  have cpt : c.pt = pt := rfl
  have cMh : c.Mh = mid x hp/2 := rfl
  have cN : c.N = x.n*x.n := rfl
  have cS : c.S = l2wPairStride x hp := rfl
  have cfr : c.fr = fr := rfl
  obtain ⟨hB1,hB2,hB3⟩ := hB
  obtain ⟨hC1,hC2,hC3⟩ := hC
  obtain ⟨hT1,hT2,hT3⟩ := hT
  have bk := l2wj_bk (hn := hn) (source := source) c ck cbt ⟨hB1,hB2,hB3⟩
  have cl := l2wj_cl (plan := plan) c cMh cct ⟨hC1,hC2,hC3⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro τ hτ i hi
    obtain ⟨πp,nb,op,π,off,-,-,-,hw,-⟩ := bk τ hτ
    obtain ⟨w,hw⟩ := hw i hi
    refine ⟨by rw [hw]; positivity,?_⟩
    have := l2wj_span_get (i := 3*τ+i) hB2 (by push_cast; rw [ck] at hτ; omega)
    rw [show bt+(3*τ+i) = c.bt+3*τ+i by rw [cbt]; ring] at this
    exact this
  · rw [cbt,cfr,ck]; omega
  · intro τ hτ b hb
    obtain ⟨πp,nb,op,π,off,-,hnb,hop,-,-,hoff,-,-,-,-,h2,-,s2⟩ := bk τ hτ
    rw [hnb] at hb; rw [hop]
    exact ⟨by rw [hoff b hb]; positivity,l2wj_span_get s2 (by push_cast; omega)⟩
  · intro τ hτ
    obtain ⟨πp,nb,op,π,off,-,hnb,hop,-,-,-,-,-,-,-,h2,-,-⟩ := bk τ hτ
    rw [hnb,hop,cfr]; omega
  · intro τ hτ
    obtain ⟨πp,nb,op,π,off,-,hnb,hop,-,-,hoff,o0,-⟩ := bk τ hτ
    simp only [L2wjCfg.off,hop,l2wjW,hoff 0 (Nat.zero_le _),o0,l2wj_toNat]
  · intro τ hτ
    obtain ⟨πp,nb,op,π,off,-,hnb,hop,-,-,hoff,-,oN,-⟩ := bk τ hτ
    simp only [L2wjCfg.off,hop,hnb,l2wjW,hoff nb le_rfl,oN,l2wj_toNat,cN]
  · intro τ hτ b hb
    obtain ⟨πp,nb,op,π,off,-,hnb,hop,-,-,hoff,-,-,oinc,-⟩ := bk τ hτ
    rw [hnb] at hb
    simp only [L2wjCfg.off,hop,l2wjW,hoff b hb.le,hoff (b+1) hb,l2wj_toNat]
    exact oinc b hb
  · intro τ hτ i hi
    obtain ⟨πp,nb,op,π,off,hπp,-,-,-,hπ,-,-,-,-,-,-,s1,-⟩ := bk τ hτ
    rw [cN] at hi
    rw [hπp]
    obtain ⟨h1,h2⟩ := hπ i hi
    refine ⟨by rw [h1]; positivity,l2wj_span_get s1 (by push_cast; nlinarith),?_⟩
    simp only [l2wjW,h1,l2wj_toNat,cN]; exact h2
  · intro τ hτ
    obtain ⟨πp,nb,op,π,off,hπp,-,-,-,-,-,-,-,-,h1,-⟩ := bk τ hτ
    rw [hπp,cN,cfr]; omega
  · intro rem hrem u hu
    obtain ⟨cp,e0,e1,-,-,-,-,hk2,-⟩ := cl rem hrem u hu
    refine ⟨by rw [e0]; positivity,by rw [e1]; positivity,?_,?_⟩
    · have := l2wj_span_get (i := c.kap rem u-ct) hC2 (by push_cast; unfold L2wjCfg.kap at hk2 ⊢; omega)
      rwa [show ct+(c.kap rem u-ct) = c.kap rem u by unfold L2wjCfg.kap; rw [cct]; omega] at this
    · have := l2wj_span_get (i := c.kap rem u+1-ct) hC2 (by push_cast; unfold L2wjCfg.kap at hk2 ⊢; omega)
      rwa [show ct+(c.kap rem u+1-ct) = c.kap rem u+1 by unfold L2wjCfg.kap; rw [cct]; omega] at this
  · rw [cct,cMh,cfr]; omega
  · intro rem hrem u hu
    obtain ⟨cp,e0,e1,heq,hcpo,hcb,hcs,-,hw⟩ := cl rem hrem u hu
    have hlen : c.clen mem rem u = (c.colsM mem rem u).length := by simp [L2wjCfg.colsM]
    rw [hcpo,hlen]
    refine ⟨by rw [cfr]; omega,fun j hj => ⟨?_,l2wj_span_get hcs (by push_cast; omega)⟩⟩
    obtain ⟨w,hw⟩ := hw j hj
    rw [hw]; positivity
  · intro q hq j hj
    rw [cN] at hq; rw [cS] at hj
    have hlt : q*l2wPairStride x hp+j < x.n*x.n*l2wPairStride x hp := by
      have : (q+1)*l2wPairStride x hp ≤ x.n*x.n*l2wPairStride x hp := Nat.mul_le_mul_right _ hq
      rw [add_mul,one_mul] at this; omega
    have := l2wj_span_get (i := q*l2wPairStride x hp+j) hT3 (by exact_mod_cast hlt)
    rwa [show pt+(q*l2wPairStride x hp+j) = c.pt+q*c.S+j by rw [cpt,cS]; ring] at this
  · rw [cpt,cN,cS,cfr]; omega

/-- The ten group words the body copies are the words of the pair group of the first row. -/
theorem l2wj_gw_eq {mem : ℕ → ℤ} {live : Set ℤ} {top : ℕ}
    (hT : L2WPairTabAt x hp hn source mem live pt top) {q τ run rem : ℕ} (hq : q < x.n*x.n)
    (hτ : τ < 4*outer x hp) :
    (l2wjCfgOf x hp r fr lay stop pt ct bt).gwOf mem q run
        ((l2wjCfgOf x hp r fr lay stop pt ct bt).sideW τ) ((l2wjCfgOf x hp r fr lay stop pt ct bt).oppW τ)
        rem (τ%outer x hp) τ =
      l2wGroupWords (l2wPairGroup x hp hn source q run (l2wjSideOf (outer x hp) τ)
        (l2wjOppOf (outer x hp) τ) rem (τ%outer x hp)) := by
  have hk : 0 < outer x hp := by omega
  have hu : τ/outer x hp < 4 := (Nat.div_lt_iff_lt_mul hk).mpr (by omega)
  obtain ⟨hseg,hkey⟩ := hT.1 q hq
  have hk9 := hkey (l2wjSideOf (outer x hp) τ) (l2wjOppOf (outer x hp) τ) (τ%outer x hp) (Nat.mod_lt _ hk)
  rw [(l2wj_tau_enc hτ).1] at hk9
  have g0 : mem (pt+q*l2wPairStride x hp+0) = ((l2wGeomAt x hp hn source q).1 : ℤ) := hseg 0 (by simp)
  have g1 : mem (pt+q*l2wPairStride x hp+1) = ((l2wGeomAt x hp hn source q).2.1 : ℤ) := hseg 1 (by simp)
  have g2 : mem (pt+q*l2wPairStride x hp+2) = (siteMask (l2wGeomAt x hp hn source q).2.2.1 : ℤ) :=
    hseg 2 (by simp)
  have g3 : mem (pt+q*l2wPairStride x hp+3) = (siteMask (l2wGeomAt x hp hn source q).2.2.2 : ℤ) :=
    hseg 3 (by simp)
  have g9 : mem (pt+q*l2wPairStride x hp+(4+τ)) = (l2wKeyAt x hp hn source q (l2wjSideOf (outer x hp) τ)
      (l2wjOppOf (outer x hp) τ) (τ%outer x hp) : ℤ) := by rw [← add_assoc]; exact hk9
  have hsw : (l2wjCfgOf x hp r fr lay stop pt ct bt).sideW τ =
      if l2wjSideOf (outer x hp) τ then 1 else 0 := by
    by_cases h : τ/outer x hp < 2
    · have hs : l2wjSideOf (outer x hp) τ = false := by simp [l2wjSideOf]; omega
      rw [hs]
      show (if τ/outer x hp < 2 then (0 : ℤ) else 1) = _
      simp [h]
    · have hs : l2wjSideOf (outer x hp) τ = true := by simp [l2wjSideOf]; omega
      rw [hs]
      show (if τ/outer x hp < 2 then (0 : ℤ) else 1) = _
      simp [h]
  have how : (l2wjCfgOf x hp r fr lay stop pt ct bt).oppW τ =
      if l2wjOppOf (outer x hp) τ then 1 else 0 := by
    obtain ⟨u,hu'⟩ : ∃ u, τ/outer x hp = u := ⟨_,rfl⟩
    have ho : l2wjOppOf (outer x hp) τ = decide (u%2 = 1) := by simp only [l2wjOppOf,hu']
    rw [ho]
    show ((τ/outer x hp : ℕ) : ℤ)-2*(if τ/outer x hp < 2 then (0 : ℤ) else 1) = _
    rw [hu']
    rw [hu'] at hu
    interval_cases u <;> simp
  simp only [L2wjCfg.gwOf,l2wGroupWords,l2wPairGroup,hsw,how]
  show [mem (pt+q*l2wPairStride x hp+0),mem (pt+q*l2wPairStride x hp+1),mem (pt+q*l2wPairStride x hp+2),
    mem (pt+q*l2wPairStride x hp+3),_,_,_,_,_,mem (pt+q*l2wPairStride x hp+(4+τ))] = _
  rw [g0,g1,g2,g3,g9]
  rfl

/-- The jobs the body writes are the plan of the grid items. -/
theorem l2wj_allJobs_eq [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp) {mem : ℕ → ℤ}
    {live : Set ℤ} {top : ℕ}
    (hB : L2WBucketsAt x hp hn source mem live bt top) (hC : L2WColsAt x hp plan mem live ct top)
    (hT : L2WPairTabAt x hp hn source mem live pt top) :
    (l2wjCfgOf x hp r fr lay stop pt ct bt).allJobs mem =
      (l2wIxPlan x hp hn source plan hW
        (l2wjItems mem bt ct (outer x hp) (runs x hp) (mid x hp/2))).map l2wjToRaw := by
  set c := l2wjCfgOf x hp r fr lay stop pt ct bt with hc
  have ck : c.k = outer x hp := rfl
  have cbt : c.bt = bt := rfl
  have cct : c.ct = ct := rfl
  have cMh : c.Mh = mid x hp/2 := rfl
  have bk := l2wj_bk (hn := hn) (source := source) c ck cbt hB
  have cl := l2wj_cl (plan := plan) c cMh cct hC
  unfold L2wjCfg.allJobs l2wIxPlan l2wjItems
  rw [List.map_flatMap,List.flatMap_assoc]
  refine l2wj_flatMap_congr fun rem hrem => ?_
  rw [List.mem_range] at hrem
  unfold L2wjCfg.remJobs
  rw [List.flatMap_assoc]
  refine l2wj_flatMap_congr fun τ hτ => ?_
  rw [List.mem_range] at hτ
  have hk : 0 < outer x hp := by omega
  have hu : τ/outer x hp < 4 := (Nat.div_lt_iff_lt_mul hk).mpr (by omega)
  unfold L2wjCfg.τJobs l2wjItemsAt
  have hclen : c.clen mem rem (τ/c.k) = l2wjClen mem ct (mid x hp/2) rem (τ/outer x hp) := rfl
  rw [hclen]
  split_ifs with h0
  · rfl
  rw [List.flatMap_assoc]
  obtain ⟨πp,nb,op,π,off,hπp,hnb,hop,-,hπ,hoff,o0,oN,oinc,-⟩ := bk τ hτ
  have hnb' : l2wjW mem (bt+3*τ+1) = nb := hnb
  rw [hnb,hnb']
  refine l2wj_flatMap_congr fun b hb => ?_
  rw [List.mem_range] at hb
  unfold L2wjCfg.bJobs
  rw [List.flatMap_map]
  refine l2wj_flatMap_congr fun run hrun => ?_
  dsimp only
  rw [l2wj_grid_map]
  -- the columns
  have hcols : c.colsM mem rem (τ/c.k) =
      l2wColsOf x hp plan (l2wjSideOf (outer x hp) τ) (l2wjOppOf (outer x hp) τ) rem := by
    obtain ⟨-,-,-,h,-⟩ := cl rem (by have : c.Mh = mid x hp/2 := cMh; omega) (τ/outer x hp) hu
    exact h
  -- the first row
  have hoffc : ∀ b' ≤ nb, c.off mem τ b' = off b' := fun b' h' => by
    simp only [L2wjCfg.off,hop,l2wjW,hoff b' h',l2wj_toNat]
  have hrows : l2wjRows mem bt τ b = (List.range (c.off mem τ (b+1)-c.off mem τ b)).map
      fun i => l2wjW mem (c.πp mem τ+(c.off mem τ b+i)) := rfl
  have hhead : (l2wjRows mem bt τ b).headD 0 = c.q0 mem τ b := by
    rw [hrows,l2wj_headD_map (by rw [hoffc b hb.le,hoffc (b+1) hb]; have := oinc b hb; omega)]
    rfl
  have hbN : off b < x.n*x.n := by
    have h1 := l2wj_off_mono oinc (show b+1 ≤ nb by omega) le_rfl
    have h2 := oinc b hb
    rw [oN] at h1; omega
  have hq : c.q0 mem τ b < x.n*x.n := by
    have e : c.q0 mem τ b = π (off b) := by
      simp only [L2wjCfg.q0,hπp,hoffc b hb.le,l2wjW]
      rw [(hπ (off b) hbN).1,l2wj_toNat]
    rw [e]
    exact (hπ (off b) hbN).2
  have hgw : c.gwOf mem (c.q0 mem τ b) run (c.sideW τ) (c.oppW τ) rem (τ%c.k) τ = _ :=
    l2wj_gw_eq (r := r) (fr := fr) (lay := lay) (stop := stop) (ct := ct) (bt := bt) (run := run)
    (rem := rem) hT hq hτ
  -- the depth
  have hdep : c.depOf rem = l2wDepth x hp hW (l2wPairGroup x hp hn source (c.q0 mem τ b) run
      (l2wjSideOf (outer x hp) τ) (l2wjOppOf (outer x hp) τ) rem (τ%outer x hp)) := by
    unfold L2wjCfg.depOf l2wjDep L2wjCfg.innerOf L2wjCfg.capOf l2wDepth l2wInner l2wCapOf
    rw [Fin.sum_univ_eq_sum_range (fun j => (l2Win x hp).choose j)]
    rfl
  rw [hhead]
  unfold L2wjCfg.itemJobs L2wjCfg.RPOf L2wjCfg.CPOf
  rw [hcols,← hdep,hgw]
  rfl

/-- The table rows and the record give the plan. -/
theorem l2wj_planAt {M k : ℕ} (c : L2wjCfg) {μ : ℕ → ℤ} {live : Set ℤ} (D : List (L2WJob M k))
    {B : ℕ}
    (hrec : Seg μ c.rc [((c.tab+8*(D.map l2wjToRaw).length : ℕ) : ℤ),(c.tab : ℤ),
        ((D.map l2wjToRaw).length : ℤ),(c.lay : ℤ),(B : ℤ)])
    (hl : ∀ j < 5, ((c.rc+j : ℕ) : ℤ) ∈ live) (htab : L2wjTab c μ live c.tab (D.map l2wjToRaw)) :
    L2WPlanAt D c.lay B μ live c.rc (c.tab+8*(D.map l2wjToRaw).length) := by
  rw [List.length_map]
  have hgt : c.gbase ≤ c.tab := by unfold L2wjCfg.tab; omega
  have hgE : c.gbase = c.rc+5 := rfl
  have hft := c.fr_le_tab
  simp only [List.length_map] at hrec htab
  refine ⟨c.tab,hrec,fun i h0 h1 => ?_,by omega,le_rfl,fun i h0 h1 => ?_,fun j => ?_⟩
  · obtain ⟨i,rfl⟩ : ∃ i' : ℕ, i = i' := ⟨i.toNat,by omega⟩
    have := hl i (by omega); push_cast at this; exact this
  · obtain ⟨i,rfl⟩ : ∃ i' : ℕ, i = i' := ⟨i.toNat,by omega⟩
    have hj : i/8 < D.length := by omega
    obtain ⟨rp,cp,gp,-,-,-,-,-,-,-,-,-,-,-,-,hsp⟩ := htab (i/8) (by simpa using hj)
    have := hsp ((i%8 : ℕ) : ℤ) (by omega) (by omega)
    convert this using 1
    push_cast; omega
  · have hr : L2wjRowAt c μ live c.tab j.val (l2wjToRaw D[j]) := by
      have := htab j.val (by simp); rwa [List.getElem_map] at this
    obtain ⟨rp,cp,gp,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩ := hr
    have h6' : rp+D[j].rows.length ≤ c.fr := h6
    have h7' : cp+3*D[j].cols.length ≤ c.fr := h7
    exact ⟨rp,cp,gp,h1,h2,h3,h4,by omega,by omega,by omega,h10,h11,h12⟩

end Link

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_IJobsCount` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 index stage, jobs: counts and times

The number of jobs is at most `(M/2+1)·4k·runs·n²·C` and the loop time is
`O((M/2+1)·(W³+k·runs·n²·C))`, where `C` bounds the class list lengths
(`≤ slabs·copies·cut`, `l2wjColsOf_len_le`). The rows of a round add up to `n²` (`l2wj_tele`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Light.Sec2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## Pure facts -/

theorem l2wj_ceil_le (a R : ℕ) : (a+R-1)/R ≤ a := by
  rcases Nat.eq_zero_or_pos R with rfl|hR
  · simp
  rcases Nat.eq_zero_or_pos a with rfl|ha
  · simp only [zero_add]; exact (Nat.div_eq_of_lt (by omega)).le
  · apply Nat.div_le_of_le_mul
    have : R*a = (R-1)*a+a := by
      obtain ⟨r,rfl⟩ : ∃ r, R = r+1 := ⟨R-1,by omega⟩
      simp only [Nat.add_sub_cancel]; ring
    have : R-1 ≤ (R-1)*a := Nat.le_mul_of_pos_right _ ha
    omega

theorem l2wj_rflat_len {β : Type*} (f : ℕ → List β) (n : ℕ) :
    ((List.range n).flatMap f).length = ∑ i ∈ Finset.range n, (f i).length := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.flatMap_append,List.length_append,ih,Finset.sum_range_succ]; simp

theorem l2wj_tele {f : ℕ → ℕ} {n : ℕ} (h : ∀ b < n, f b ≤ f (b+1)) :
    ∀ m ≤ n, (∑ j ∈ Finset.range m, (f (j+1)-f j))+f 0 = f m := by
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have := ih (by omega); have := h m (by omega); omega

theorem l2wj_channelCount_le (M : ℕ) : lowChannelCount M ≤ 4^M := by
  unfold lowChannelCount
  have hsub : Finset.range (selectorLowFullFoldCutoff M) ⊆ Finset.range (2*M+1) :=
    Finset.range_subset_range.mpr (l2wc_cutoff_le M)
  calc ∑ k ∈ Finset.range (selectorLowFullFoldCutoff M), (2*M).choose k
      ≤ ∑ k ∈ Finset.range (2*M+1), (2*M).choose k := Finset.sum_le_sum_of_subset hsub
    _ = 2^(2*M) := Nat.sum_range_choose (2*M)
    _ = 4^M := by rw [pow_mul]; norm_num

/-- A class list has at most `slabs·copies·cut` columns. -/
theorem l2wjColsOf_len_le {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {plan : Plan x hp}
    (side opp : Bool) (rem : ℕ) :
    (l2wColsOf x hp plan side opp rem).length ≤
      l2wSlabs x*(l2Copies x hp plan*selectorLowFullFoldCutoff (mid x hp)) := by
  unfold l2wColsOf
  rw [List.length_flatMap]
  refine (List.sum_le_card_nsmul _ (l2Copies x hp plan*selectorLowFullFoldCutoff (mid x hp)) ?_).trans
    (by simp)
  intro a ha
  obtain ⟨slab,-,rfl⟩ := List.mem_map.mp ha
  rw [List.length_flatMap]
  refine (List.sum_le_card_nsmul _ (selectorLowFullFoldCutoff (mid x hp)) ?_).trans ?_
  · intro a ha
    obtain ⟨c,-,rfl⟩ := List.mem_map.mp ha
    simp only [List.length_map,List.length_range]
    exact Nat.sub_le _ _
  · simp only [List.length_map,smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((List.length_filter_le _ _).trans (by simp))

theorem l2wj_bkt_le {R a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') :
    l2wjBktTime R a b ≤ R*(b'*104+38)*a'+R*132+30 := by
  unfold l2wjBktTime l2wjItemTime l2wjRowTime l2wjColTime
  have h1 : a*(b*104+4+34) ≤ a'*(b'*104+38) := Nat.mul_le_mul ha (by omega)
  have h2 := Nat.mul_le_mul_left R (show a*(b*104+4+34)+4+120+8 ≤ a'*(b'*104+38)+132 by omega)
  nlinarith [h2]

namespace L2wjCfg

variable (c : L2wjCfg)

theorem cap_le {rem : ℕ} (h : rem ≤ c.k) : c.capOf rem ≤ c.W := by
  unfold capOf
  rcases Nat.eq_zero_or_pos c.k with hk|hk
  · rw [hk]; simp
  · exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ h)

theorem depOf_le {rem : ℕ} (hcap : c.capOf rem ≤ c.W) : c.depOf rem ≤ c.W+1 := by
  have hin1 : 1 ≤ c.innerOf rem := by
    unfold innerOf; rw [Finset.sum_range_succ']; simp
  have hin2 : c.innerOf rem ≤ 2^c.W := l2wj_choose_sum_le (by omega)
  by_contra h
  push_neg at h
  have h1 := (l2wj_dep_spec hin1 (e := c.W+1) (by omega)).mpr h
  have h2 : 2^(c.W+1) ≤ l2wAction.inner^(c.W+1) := Nat.pow_le_pow_left l2wj_inner_ge _
  have h3 : 2^c.W < 2^(c.W+1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

variable {c}

theorem tauTime_le {μ : ℕ → ℤ} {live : Set ℤ} (inp : c.InOk μ live) {τ RP CP rem Cm : ℕ}
    (hτ : τ < 4*c.k) (hC : c.clen μ rem (τ/c.k) ≤ Cm) (hr : 1 ≤ c.runs) :
    c.tauTime μ RP CP rem τ ≤ 106+c.runs*(c.N*(104*Cm+208)) := by
  unfold tauTime
  split_ifs with h
  · omega
  unfold bLoopTime
  have hnJ : (c.clen μ rem (τ/c.k)+CP-1)/CP ≤ Cm := (l2wj_ceil_le _ _).trans hC
  have hs : ∑ j ∈ Finset.range (c.nb μ τ), ((v 36).cost+l2wjBktTime c.runs
      ((c.off μ τ (j+1)-c.off μ τ j+RP-1)/RP) ((c.clen μ rem (τ/c.k)+CP-1)/CP)+7) ≤
      c.runs*(Cm*104+38)*(∑ j ∈ Finset.range (c.nb μ τ), (c.off μ τ (j+1)-c.off μ τ j))+
        c.nb μ τ*(c.runs*132+38) := by
    calc _ ≤ ∑ j ∈ Finset.range (c.nb μ τ), (c.runs*(Cm*104+38)*(c.off μ τ (j+1)-c.off μ τ j)+
          (c.runs*132+38)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have := l2wj_bkt_le (R := c.runs) (l2wj_ceil_le (c.off μ τ (j+1)-c.off μ τ j) RP) hnJ
          simp only [Expr.cost]
          omega
      _ = _ := by rw [Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_const,Finset.card_range,smul_eq_mul]
  have ht := l2wj_tele (fun b hb => (inp.offinc τ hτ b hb).le) (c.nb μ τ) le_rfl
  rw [inp.off0 τ hτ,inp.offN τ hτ] at ht
  have hsum : ∑ j ∈ Finset.range (c.nb μ τ), (c.off μ τ (j+1)-c.off μ τ j) = c.N := by omega
  rw [hsum] at hs
  have hnb := inp.nb_le hτ
  have a1 : c.nb μ τ*(c.runs*132+38) ≤ c.N*(c.runs*170) := Nat.mul_le_mul hnb (by omega)
  simp only [Expr.cost] at hs ⊢
  nlinarith [a1,hs]

theorem remTime_le {μ : ℕ → ℤ} {live : Set ℤ} (inp : c.InOk μ live) {rem Cm : ℕ}
    (hrem : rem ≤ c.k) (hC : ∀ u < 4, c.clen μ rem u ≤ Cm) (hr : 1 ≤ c.runs) :
    c.remTime μ rem ≤ 100*(c.W+1)^3+4*c.k*(116+c.runs*(c.N*(104*Cm+208)))+60 := by
  have hcap := c.cap_le hrem
  have hdep := c.depOf_le hcap
  unfold remTime
  have hτ : ∑ τ ∈ Finset.range (4*c.k), (c.tauTime μ (c.RPOf rem) (c.CPOf rem) rem τ+10) ≤
      4*c.k*(116+c.runs*(c.N*(104*Cm+208))) := by
    refine l2wj_sum_le fun τ hτ => ?_
    have hk : 0 < c.k := by omega
    have := tauTime_le inp hτ (hC _ ((Nat.div_lt_iff_lt_mul hk).mpr (by omega))) hr
      (RP := c.RPOf rem) (CP := c.CPOf rem)
    omega
  simp only [l2wjDivTime,l2wjInnerTime,l2wjDepthTime,Expr.cost,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil]
  have h1 : (c.capOf rem+1)*(30*(c.W+1)^2+19) ≤ (c.W+1)*(30*(c.W+1)^2+19) :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : (c.W+1) ≤ (c.W+1)^3 := Nat.le_self_pow (by norm_num) _
  have e : (c.W+1)*(30*(c.W+1)^2+19) = 30*(c.W+1)^3+19*(c.W+1) := by ring
  have h3 : (c.depOf rem-1)*20 ≤ c.W*20 := Nat.mul_le_mul_right _ (by omega)
  omega

theorem loopTime_le {μ : ℕ → ℤ} {live : Set ℤ} (inp : c.InOk μ live) {Cm : ℕ}
    (hMk : c.Mh ≤ c.k) (hC : ∀ rem ≤ c.Mh, ∀ u < 4, c.clen μ rem u ≤ Cm) (hr : 1 ≤ c.runs) :
    c.loopTime μ ≤ (c.Mh+1)*(100*(c.W+1)^3+4*c.k*(116+c.runs*(c.N*(104*Cm+208)))+70)+8 := by
  unfold loopTime
  have := l2wj_sum_le (n := c.Mh+1) (f := fun rem => c.remTime μ rem+10)
    (B := 100*(c.W+1)^3+4*c.k*(116+c.runs*(c.N*(104*Cm+208)))+70) fun rem hrem => by
      have := remTime_le inp (rem := rem) (by omega) (hC rem (by omega)) hr
      omega
  omega

theorem allJobs_len_le {μ : ℕ → ℤ} {live : Set ℤ} (inp : c.InOk μ live) {Cm : ℕ}
    (hC : ∀ rem ≤ c.Mh, ∀ u < 4, c.clen μ rem u ≤ Cm) :
    (c.allJobs μ).length ≤ (c.Mh+1)*(4*c.k*(c.runs*(c.N*Cm))) := by
  unfold allJobs
  rw [l2wj_rflat_len]
  refine l2wj_sum_le fun rem hrem => ?_
  unfold remJobs
  rw [l2wj_rflat_len]
  refine l2wj_sum_le fun τ hτ => ?_
  have hk : 0 < c.k := by omega
  have hu : τ/c.k < 4 := (Nat.div_lt_iff_lt_mul hk).mpr (by omega)
  unfold τJobs
  split_ifs with h0
  · simp
  rw [l2wj_rflat_len]
  have hs : ∑ b ∈ Finset.range (c.nb μ τ),
      (c.bJobs μ (c.depOf rem) (c.RPOf rem) (c.CPOf rem) rem τ b).length ≤
      ∑ b ∈ Finset.range (c.nb μ τ), c.runs*(Cm*(c.off μ τ (b+1)-c.off μ τ b)) := by
    refine Finset.sum_le_sum fun b hb => ?_
    rw [Finset.mem_range] at hb
    unfold bJobs
    rw [l2wj_rflat_len]
    refine l2wj_sum_le fun run hrun => ?_
    unfold itemJobs
    have hcl : (c.colsM μ rem (τ/c.k)).length = c.clen μ rem (τ/c.k) := by simp [L2wjCfg.colsM]
    rw [l2wjRowJobs_len,(inp.rows hτ hb).1,hcl]
    calc _ ≤ (c.off μ τ (b+1)-c.off μ τ b)*Cm :=
          Nat.mul_le_mul (l2wj_ceil_le _ _) ((l2wj_ceil_le _ _).trans (hC rem (by omega) _ hu))
      _ = Cm*(c.off μ τ (b+1)-c.off μ τ b) := by ring
  rw [← Finset.mul_sum,← Finset.mul_sum] at hs
  have ht := l2wj_tele (fun b hb => (inp.offinc τ hτ b hb).le) (c.nb μ τ) le_rfl
  rw [inp.off0 τ hτ,inp.offN τ hτ] at ht
  have hsum : ∑ j ∈ Finset.range (c.nb μ τ), (c.off μ τ (j+1)-c.off μ τ j) = c.N := by omega
  rw [hsum] at hs
  calc _ ≤ c.runs*(Cm*c.N) := hs
    _ = _ := by ring

end L2wjCfg

/-! ## The class list bound from the class tables -/

section Clen

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {plan : Plan x hp}

theorem l2wj_clen_le {r fr lay stop pt ct bt : ℕ} {mem : ℕ → ℤ} {live : Set ℤ} {top : ℕ}
    (hC : L2WColsAt x hp plan mem live ct top) :
    ∀ rem ≤ (l2wjCfgOf x hp r fr lay stop pt ct bt).Mh, ∀ u < 4,
      (l2wjCfgOf x hp r fr lay stop pt ct bt).clen mem rem u ≤
        l2wSlabs x*(l2Copies x hp plan*selectorLowFullFoldCutoff (mid x hp)) := by
  intro rem hrem u hu
  obtain ⟨cp,-,e1,heq,-⟩ := l2wj_cl (plan := plan) (l2wjCfgOf x hp r fr lay stop pt ct bt) rfl rfl hC rem hrem u hu
  have : (l2wjCfgOf x hp r fr lay stop pt ct bt).clen mem rem u =
      ((l2wjCfgOf x hp r fr lay stop pt ct bt).colsM mem rem u).length := by
    simp only [L2wjCfg.clen,l2wjW,e1,l2wj_toNat]
  rw [this,heq]
  exact l2wjColsOf_len_le _ _ _

end Clen

/-! ## The clock and the cells as polynomials -/

theorem l2wj_clock_arith {G E S N pc M K W Mh k runs Cm Post : ℕ} (hG : 1 ≤ G) (hE : 1 ≤ E)
    (hS : 1 ≤ S) (hM : M ≤ G) (hK : K ≤ 12*G) (hW : W ≤ 3*G) (hMh : Mh ≤ G) (hk : k ≤ 11*G)
    (hr : runs ≤ 25*G) (hCm : Cm ≤ S*(E*(pc*G^2))*G) (hPost : Post ≤ 1000) :
    12*M+10*K+20*W+16*Mh+800+(4+((Mh+1)*(100*(W+1)^3+4*k*(116+runs*(N*(104*Cm+208)))+70)+8))+
      Post ≤ 10^7*(pc+1)*((S*N+1)*(G^6*E)) := by
  set U := S*E*G^3 with hU
  have hG3 : 1 ≤ G^3 := Nat.one_le_pow _ _ hG
  have hU1 : 1 ≤ U := by
    rw [hU]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have f1 : Cm ≤ pc*U := by
    calc Cm ≤ S*(E*(pc*G^2))*G := hCm
      _ = pc*U := by rw [hU]; ring
  have f2 : 104*Cm+208 ≤ 208*(pc+1)*U := by nlinarith
  have f3 : runs*(N*(104*Cm+208)) ≤ (25*G)*(N*(208*(pc+1)*U)) :=
    Nat.mul_le_mul hr (Nat.mul_le_mul_left _ f2)
  set A := (pc+1)*(G^4*(S*N+1)*E) with hA
  have hA1 : 1 ≤ A := by rw [hA]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have f4 : (25*G)*(N*(208*(pc+1)*U)) ≤ 5200*A := by
    have e : (25*G)*(N*(208*(pc+1)*U)) = 5200*((pc+1)*(G^4*(S*N)*E)) := by rw [hU]; ring
    rw [e]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (by omega))))
  have f5 : 4*k*(116+runs*(N*(104*Cm+208))) ≤ (44*G)*(5316*A) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hW3 : (W+1)^3 ≤ (4*G)^3 := Nat.pow_le_pow_left (by omega) 3
  set B := (pc+1)*(G^5*(S*N+1)*E) with hB
  have hGA : G*A = B := by rw [hA,hB]; ring
  have hG3B : G^3 ≤ B := by
    rw [hB]
    calc G^3 ≤ G^5 := Nat.pow_le_pow_right hG (by norm_num)
      _ = 1*(G^5*1*1) := by ring
      _ ≤ (pc+1)*(G^5*(S*N+1)*E) := by gcongr <;> omega
  have hB1 : 1 ≤ B := le_trans hG3 hG3B
  have f6 : 100*(W+1)^3+4*k*(116+runs*(N*(104*Cm+208)))+70 ≤ 250000*B := by
    have e1 : (44*G)*(5316*A) = 233904*(G*A) := by ring
    have e2 : (4*G)^3 = 64*G^3 := by ring
    rw [e1,hGA] at f5
    rw [e2] at hW3
    omega
  have f7 : (Mh+1)*(100*(W+1)^3+4*k*(116+runs*(N*(104*Cm+208)))+70) ≤ (2*G)*(250000*B) :=
    Nat.mul_le_mul (by omega) f6
  set V := (pc+1)*((S*N+1)*(G^6*E)) with hV
  have hGB : G*B = V := by rw [hB,hV]; ring
  have hV1 : G ≤ V := by
    rw [← hGB]; exact Nat.le_mul_of_pos_right _ (by omega)
  have e3 : (2*G)*(250000*B) = 500000*(G*B) := by ring
  rw [e3,hGB] at f7
  have e4 : 10^7*(pc+1)*((S*N+1)*(G^6*E)) = 10^7*V := by rw [hV]; ring
  rw [e4]
  omega

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_IBuckets` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 index stage, buckets: the stage `frontierL2WI_buckets`

For each `(side, opp, start)` (round `τ = l2wTau k side opp start < 4k`) the body codes every
pair `q < n²` by `l2wSigCode R (l2wPairSig q side opp start)` (`R = 2^{16b}`, `b = ⌈log₂ 2n⌉`),
writes the `T = 80b` bits of the codes, sorts `[0,n²)` by them with the binary radix sort, and
scans the sorted codes for the bucket breaks. The need is `2¹²·(n+1)³` cells and depth 2; the
clock is `10⁷·l2LayEnv 2`, inside the envelope by `l2LayEnv_le 2`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- Need of the buckets stage: `2¹²·(n+1)³` cells, depth 2. -/
def l2wbkNeed (pars : List ℕ) : Need := ⟨0,2^12*(parN pars+1)^3,2⟩

theorem l2wbkNeed_poly : PolyNeedN l2wbkNeed := by
  refine ⟨12,3,fun pars => ⟨Nat.zero_le _,?_,?_⟩⟩
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (oracleParam_le_prod pars 0) 3)
  · have : 1 ≤ (pars.map (·+1)).prod := le_trans (by omega) (oracleParam_le_prod pars 0)
    have h1 : 1 ≤ (pars.map (·+1)).prod^3 := Nat.one_le_pow _ _ this
    show 2 ≤ 2^12*_
    have : 2 ≤ 2^12 := by norm_num
    exact le_trans this (Nat.le_mul_of_pos_right _ h1)

/-- Clock of the buckets stage off the regular set. -/
def l2wbkG (pars : List ℕ) : ℕ := 10^7*l2LayEnv 2 pars

theorem l2wbk_time_arith {N G b T M K k : ℕ} (hG : 1 ≤ G) (hb : b ≤ 2*G) (hT : T = 80*b)
    (hM : M ≤ G) (hK : K ≤ 11*G) (hk : k ≤ 10*G) :
    12*M+10*K+14*b+18*T+400+(4*k*((N*(160*T+400)+220*T+400)+10)+8)+200 ≤
      1500000*((N+1)*G^2) := by
  subst hT
  have hNG : N ≤ N*G := Nat.le_mul_of_pos_right _ hG
  have hR : N*(160*(80*b)+400)+220*(80*b)+400+10 ≤ (N+1)*(36010*G) := by
    have e1 : N*(160*(80*b)+400) = 12800*(N*b)+400*N := by ring
    have e2 : (N+1)*(36010*G) = 36010*(N*G)+36010*G := by ring
    have : N*b ≤ N*(2*G) := Nat.mul_le_mul_left _ hb
    have e3 : N*(2*G) = 2*(N*G) := by ring
    omega
  have h4 : 4*k*((N*(160*(80*b)+400)+220*(80*b)+400)+10) ≤ (40*G)*((N+1)*(36010*G)) :=
    Nat.mul_le_mul (by omega) hR
  have e4 : (40*G)*((N+1)*(36010*G)) = 1440400*((N+1)*G^2) := by ring
  have hG2 : G ≤ (N+1)*G^2 := by
    calc G ≤ G^2 := Nat.le_self_pow (by norm_num) G
      _ ≤ (N+1)*G^2 := Nat.le_mul_of_pos_left _ (by omega)
  have h1 : 1 ≤ (N+1)*G^2 := le_trans hG hG2
  omega

set_option maxHeartbeats 16000000 in
theorem l2wbk_main (ps : PlanStage) : Nonempty (L2Stage (L2WICols ps) (L2WIBuckets ps)) := by
  obtain ⟨Cenv,Nenv,hEnv⟩ := l2LayEnv_le 2
  refine ⟨{
    lib := l2wbkLib
    entry := 0
    K := 10^7*Cenv
    N := Nenv
    g := l2wbkG
    need := l2wbkNeed
    need_poly := l2wbkNeed_poly
    spec := ?_ }⟩
  intro base P hInst lim d x _ hp hn source plan gh mem live r fr hPre hOk
  obtain ⟨hb0,-⟩ := l2wbkLib_get hInst
  obtain ⟨hLaid,hlr,srt,xi,pt,ct,hseg,hspan,hrfr,hsrt,hxi,hpt,hct,hSorted,hGamma,hTab,hCols⟩ := hPre
  have hLaid' := hLaid
  obtain ⟨hIn,hCtx,hCtxL,hStopLay,hLayL,hdr,ragged,lengths,-,-,-,h10,-⟩ := hLaid'
  obtain ⟨hI,-,-,-⟩ := hIn
  obtain ⟨-,hs1,hsn,hp1⟩ := hI.pre
  have hFit := hI.guard.2
  have hn1 : 1 ≤ x.n := hn
  obtain ⟨-,hW11,hMW,h4Mx,h2W,-,-,-⟩ := pcLayout_size x hp hn hs1 hFit
  have hWord : ((2*x.n : ℕ) : ℤ)^132 ≤ lim.word := by push_cast; exact hI.word
  have hSW : (lim.space : ℤ) ≤ lim.word := hI.space
  have hcellsOk : fr+2^12*(x.n+1)^3 ≤ lim.space := hOk.cells
  have hdepthOk : d+2 ≤ lim.depth := hOk.depth
  -- word bounds
  have h2n : 2 ≤ 2*x.n := by omega
  have hPow : ∀ j, (2*x.n)^j ≤ (2*x.n)^132 → (((2*x.n)^j : ℕ) : ℤ) ≤ lim.word := fun j hj => by
    have : (((2*x.n)^j : ℕ) : ℤ) ≤ (((2*x.n)^132 : ℕ) : ℤ) := by exact_mod_cast hj
    push_cast at this hWord ⊢; linarith
  have hW20 : ∀ z, z ≤ 2^20*(x.n+1)^2 → (z : ℤ) ≤ lim.word := by
    intro z hz
    have h1 : 2^20*(x.n+1)^2 ≤ (2*x.n)^22 := by
      calc 2^20*(x.n+1)^2 ≤ (2*x.n)^20*(2*x.n)^2 :=
            Nat.mul_le_mul (Nat.pow_le_pow_left h2n 20) (Nat.pow_le_pow_left (by omega) 2)
        _ = (2*x.n)^22 := by rw [← pow_add]
    have h2 : (2*x.n)^22 ≤ (2*x.n)^132 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have := hPow 22 h2
    have : (z : ℤ) ≤ (((2*x.n)^22 : ℕ) : ℤ) := by exact_mod_cast hz.trans h1
    linarith
  -- the scalars
  set M := mid x hp with hMdef
  set k := outer x hp with hkdef
  set b := Nat.clog 2 (2*x.n) with hbdef
  have hpcW : pcW x hp = M+k := rfl
  obtain ⟨hKiff,hK11,hMK⟩ := pcCeil_facts M (pcW x hp) (pcW_eq x hp)
  have hb1 : 1 ≤ b := by
    rw [hbdef]; exact (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr (by simp; omega)
  have h2b : 2*x.n ≤ 2^b := Nat.le_pow_clog (by norm_num) _
  have h2b' : 2^b ≤ 2*(2*x.n) := by
    rcases Nat.lt_or_ge 1 b with hb|hb
    · have := (Nat.lt_clog_iff_pow_lt (b := 2) (x := 2*x.n) (y := b-1) (by norm_num)).mp (by omega)
      have e : 2^b = 2*2^(b-1) := by rw [← pow_succ']; congr 1; omega
      omega
    · have : b = 1 := by omega
      rw [this]; omega
  have hbn : b ≤ 2*x.n := by
    rw [hbdef]; exact Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
  have hblog : b ≤ Nat.log 2 x.n+2 := by
    rw [hbdef]; apply Nat.clog_le_of_le_pow
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) x.n
    rw [pow_succ] at this ⊢; rw [pow_succ]; omega
  have hMn : M ≤ 2*x.n := (Nat.lt_pow_self (by norm_num : 1 < 4)).le.trans h4Mx
  -- 2^T ≤ word
  have hTw : ((2^(80*b) : ℕ) : ℤ) ≤ lim.word := by
    rcases Nat.lt_or_ge x.n 2 with hn2|hn2
    · have hx1 : x.n = 1 := by omega
      have hb_1 : b = 1 := by
        rw [hbdef,hx1,show 2*1 = 2^1 by norm_num,Nat.clog_pow _ _ (by norm_num)]
      rw [hb_1]
      have h1 := hPow 132 le_rfl
      have h80 : ((2^(80*1) : ℕ) : ℤ) ≤ (((2*x.n)^132 : ℕ) : ℤ) := by rw [hx1]; norm_num
      linarith
    · have hle : 2^(80*b) ≤ (2*x.n)^132 := by
        rw [pow_mul']
        calc (2^b)^80 ≤ (2*(2*x.n))^80 := Nat.pow_le_pow_left h2b' 80
          _ = 2^80*(2*x.n)^80 := by rw [mul_pow]
          _ ≤ (2*x.n)^52*(2*x.n)^80 := by
              refine Nat.mul_le_mul_right _ ?_
              calc 2^80 ≤ 4^52 := by norm_num
                _ ≤ (2*x.n)^52 := Nat.pow_le_pow_left (by omega) 52
          _ = (2*x.n)^132 := by rw [← pow_add]
      have := hPow 132 le_rfl
      have : (((2^(80*b) : ℕ)) : ℤ) ≤ (((2*x.n)^132 : ℕ) : ℤ) := by exact_mod_cast hle
      linarith
  -- the configuration
  obtain ⟨c,hc⟩ : ∃ c : L2wbkCfg, c = ⟨r,fr,gh.lay,gh.stop,x.n,pt,M,k,b⟩ := ⟨_,rfl⟩
  have cr : c.r = r := by rw [hc]
  have cfr : c.fr = fr := by rw [hc]
  have clay : c.lay = gh.lay := by rw [hc]
  have cst : c.stop = gh.stop := by rw [hc]
  have cn : c.n = x.n := by rw [hc]
  have cpt : c.pt = pt := by rw [hc]
  have cM : c.M = M := by rw [hc]
  have ck : c.k = k := by rw [hc]
  have cb : c.b = b := by rw [hc]
  have cN : c.N = x.n*x.n := by simp only [L2wbkCfg.N,cn]
  have cT : c.T = 80*b := by simp only [L2wbkCfg.T,cb]
  have cS : c.S = l2wPairStride x hp := by
    show 4+4*c.k = 4+4*outer x hp; rw [ck]
  have cR : c.R = 2^(16*b) := by simp only [L2wbkCfg.R,cb]
  -- the cells
  have hk10 : k ≤ 10*M := by omega
  have htopE : c.top+8 ≤ fr+2^12*(x.n+1)^3 := by
    have e : c.top+8 = fr+80*b+12*k+(x.n*x.n)*(80*b)+4*k*(3*(x.n*x.n)+4)+8 := by
      simp only [L2wbkCfg.top,L2wbkCfg.P0,L2wbkCfg.dig,L2wbkCfg.bt,L2wbkCfg.Z,cN,cT,cfr,ck] <;> ring
    rw [e]
    set m := x.n+1
    have hm1 : x.n+1 = m := rfl
    have hbm : b ≤ 2*m := by omega
    have hkm : k ≤ 20*m := by omega
    have hnm : x.n ≤ m := by omega
    have a1 : (x.n*x.n)*(80*b) ≤ 160*m^3 := by
      calc (x.n*x.n)*(80*b) ≤ (m*m)*(80*(2*m)) := Nat.mul_le_mul (Nat.mul_le_mul hnm hnm) (by omega)
        _ = 160*m^3 := by ring
    have a2 : 4*k*(3*(x.n*x.n)+4) ≤ 560*m^3 := by
      calc 4*k*(3*(x.n*x.n)+4) ≤ (80*m)*(7*(m*m)) := Nat.mul_le_mul (by omega) (by
        have hmm : x.n*x.n ≤ m*m := Nat.mul_le_mul hnm hnm
        have hm0 : 1 ≤ m*m := Nat.mul_pos (by omega) (by omega)
        omega)
        _ = 560*m^3 := by ring
    have a3 : m ≤ m^3 := by
      calc m = m^1 := (pow_one m).symm
        _ ≤ m^3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have hroom : c.top+8 ≤ lim.space := htopE.trans hcellsOk
  have hTab' := hTab
  obtain ⟨-,hTabTop,-⟩ := hTab'
  have ok : c.Ok lim := by
    refine ⟨hSW,hroom,by rw [cT]; exact hTw,by rw [cn]; exact hn1,by rw [cb]; exact hb1,?_,?_⟩
    · rw [cpt,cN,cS,cfr]; omega
    · exact hW20 10000 (by
        calc 10000 ≤ 2^20*1 := by norm_num
          _ ≤ 2^20*(x.n+1)^2 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega)))
  -- the table facts
  have hR16 : (2*x.n)^16 ≤ c.R := by rw [cR,pow_mul']; exact Nat.pow_le_pow_left h2b 16
  have h2n16 : 2*x.n ≤ (2*x.n)^16 := Nat.le_self_pow (by norm_num) _
  obtain ⟨tab,hcode,-⟩ := l2wbk_tab_of (hn := hn) (source := source) c (by rw [ck]) cN
    (by
      have : x.n*x.p ≤ (2*x.n)*(2*x.n) := Nat.mul_le_mul (by omega) (by have := hI.guard.1.1.1; omega)
      have h2 : (2*x.n)*(2*x.n) ≤ (2*x.n)^16 := by
        rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      omega)
    (by rw [← hpcW]; exact h2W.trans ((Nat.pow_le_pow_right (by omega) (by norm_num)).trans hR16))
    (by
      have : 4^(k+k) ≤ (2^pcW x hp)^4 := by
        rw [← pow_mul,show (4 : ℕ) = 2^2 by norm_num,← pow_mul,hpcW]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      calc 4^(k+k) ≤ (2^pcW x hp)^4 := this
        _ ≤ ((2*x.n)^4)^4 := Nat.pow_le_pow_left h2W 4
        _ = (2*x.n)^16 := by rw [← pow_mul]
        _ ≤ c.R := hR16)
    (by rw [cpt]; exact hTab)
  have hlt : ∀ q side opp start, L2wSigLt c.R (l2wPairSig x hp hn source q side opp start) := by
    intro q side opp start
    refine l2wPairSig_lt ?_ ?_ ?_ q side opp start
    · have : x.n*x.p ≤ (2*x.n)*(2*x.n) := Nat.mul_le_mul (by omega) (by have := hI.guard.1.1.1; omega)
      have h2 : (2*x.n)*(2*x.n) ≤ (2*x.n)^16 := by
        rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
    · rw [← hpcW]; exact h2W.trans ((Nat.pow_le_pow_right (by omega) (by norm_num)).trans hR16)
    · have : 4^(k+k) ≤ (2^pcW x hp)^4 := by
        rw [← pow_mul,show (4 : ℕ) = 2^2 by norm_num,← pow_mul,hpcW]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      calc 4^(k+k) ≤ (2^pcW x hp)^4 := this
        _ ≤ ((2*x.n)^4)^4 := Nat.pow_le_pow_left h2W 4
        _ = (2*x.n)^16 := by rw [← pow_mul]
        _ ≤ c.R := hR16
  -- the context words
  have ctxv : ∀ i (hi : i < 14), mem (gh.stop+i) = (passContext x hp gh.fr₀ gh.stop)[i]'(by
      simpa [passContext,slabArgVals,foldedScratchOracleTask] using hi) := fun i hi => hCtx i _
  have e0 : mem gh.stop = x.n := by
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using ctxv 0 (by norm_num)
  have e5 : mem (gh.stop+5) = x.s := by
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using ctxv 5 (by norm_num)
  have e6 : mem (gh.stop+6) = x.p := by
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using ctxv 6 (by norm_num)
  have lv (i : ℕ) (hi : i < 14) : ((gh.stop+i : ℕ) : ℤ) ∈ live := by
    have := hCtxL i (by omega) (by exact_mod_cast hi)
    push_cast; exact this
  have lr : ∀ i < 7, ((r+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := hspan i (by omega) (by exact_mod_cast hi); push_cast; exact this
  have hrec : ∀ i (hi : i < 7), mem (r+i) =
      [(fr : ℤ),(srt : ℤ),(xi : ℤ),(gh.lay : ℤ),(pcB x hp : ℤ),(pt : ℤ),(ct : ℤ)][i]'(by simpa using hi) :=
    fun i hi => hseg i _
  -- run
  have hRun := l2wbkBody_iends (P := P) (d := d)
    (σ := ⟨frame [0,(r : ℤ),(fr : ℤ)],mem⟩) (r := live) c (s := x.s) (p := x.p) (K := pcW x hp)
    hInst (by omega) ok tab (by rw [cr]; simp [frame]) (by rw [cfr]; simp [frame])
    (by rw [cr,clay]; simpa using hrec 3 (by norm_num))
    (by rw [clay,cst]; exact h10) (by rw [cst,cn]; exact e0) (by rw [cst]; exact e5)
    (by rw [cst]; exact e6) (by rw [cr,cpt]; simpa using hrec 5 (by norm_num))
    (by rw [cr]; exact lr) (by
      rw [clay]
      have := hLayL 10 (by omega) (by norm_num)
      push_cast; exact this)
    (by rw [cst]; simpa using lv 0 (by norm_num)) (by rw [cst]; exact lv 5 (by norm_num))
    (by rw [cst]; exact lv 6 (by norm_num)) (by rw [cr,cfr]; omega) (by rw [clay,cfr]; omega)
    (by rw [cst,cfr]; omega) (by rw [cM]; rfl) (by rw [cM,cn]; exact h4Mx)
    (by rw [cM]; exact hKiff) (by rw [cM]; omega) (by rw [ck,cM,hpcW]; omega)
    (by rw [cb,cn]) (by rw [cn]; exact hW20)
  obtain ⟨out,t,live',hExec,ht,f0,f1,f2,f3,f4,f5⟩ := hRun
  -- the clock
  have hLg : l2Lg (foldedScratchOracleTask.pars x) = Nat.log 2 x.n+M+1 := rfl
  have hG1 : 1 ≤ l2Lg (foldedScratchOracleTask.pars x) := by rw [hLg]; omega
  have hTime : t ≤ 1500000*((x.n*x.n+1)*l2Lg (foldedScratchOracleTask.pars x)^2) := by
    refine ht.trans (le_trans (le_of_eq ?_) (l2wbk_time_arith (N := x.n*x.n) (b := b) (T := 80*b)
      (M := M) (K := pcW x hp) (k := k) hG1 (by rw [hLg]; omega) rfl (by rw [hLg]; omega)
      (by rw [hLg]; omega) (by rw [hLg]; omega)))
    simp only [l2wbkTime,l2wbkPreTime,l2wbkRoundTime,cM,cb,cT,ck,cN]
  have hu1 : 1 ≤ (x.n+x.s-1)/x.s := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hEnvB : (x.n*x.n+1)*l2Lg (foldedScratchOracleTask.pars x)^2 ≤
      l2LayEnv 2 (foldedScratchOracleTask.pars x) := by
    unfold l2LayEnv
    have hreq : l2Req (foldedScratchOracleTask.pars x) = (x.n+x.s-1)/x.s*(x.n*x.n) := rfl
    have hch := lowChannelCount_pos (h2Mid (foldedScratchOracleTask.pars x))
    rw [hreq]
    have : x.n*x.n ≤ (x.n+x.s-1)/x.s*(x.n*x.n) := Nat.le_mul_of_pos_left _ hu1
    calc (x.n*x.n+1)*l2Lg (foldedScratchOracleTask.pars x)^2
        ≤ ((x.n+x.s-1)/x.s*(x.n*x.n)+1)*l2Lg (foldedScratchOracleTask.pars x)^2 :=
          Nat.mul_le_mul_right _ (by omega)
      _ ≤ ((x.n+x.s-1)/x.s*(x.n*x.n)+1)*(l2Lg (foldedScratchOracleTask.pars x)^2*
            lowChannelCount (h2Mid (foldedScratchOracleTask.pars x))) :=
          Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hch)
  have htime : t ≤ l2wbkG (foldedScratchOracleTask.pars x) := by
    unfold l2wbkG; omega
  have hrec' : Seg out.mem c.top (l2wbkRec c mem) := f2
  have hrv : ∀ i (hi : i < 8), out.mem (c.top+i) = (l2wbkRec c mem)[i]'(by simpa [l2wbkRec] using hi) :=
    fun i hi => hrec' i _
  refine ⟨_,hb0,out,t,live',c.top,c.top+8,?_,hExec,f0,?_,by omega,?_,?_,?_,?_,?_⟩
  · unfold h2Clock
    by_cases hreg : h2Regular Nenv (foldedScratchOracleTask.pars x)
    · rw [if_pos hreg]
      have hb := hEnv _ hreg
      have : l2wbkG (foldedScratchOracleTask.pars x) ≤ 10^7*Cenv*(h2Env (foldedScratchOracleTask.pars x)+1) := by
        unfold l2wbkG; rw [mul_assoc]; exact Nat.mul_le_mul_left _ hb
      omega
    · rw [if_neg hreg]; omega
  · simp only [L2wbkCfg.top,L2wbkCfg.P0,L2wbkCfg.dig,L2wbkCfg.bt,cfr]; omega
  · exact htopE
  · simpa [l2wbkRec] using hrv 0 (by norm_num)
  · simpa using f3 0 (by norm_num)
  · intro z hz; rw [f1 z (by rw [cfr]; exact hz)]
  -- the post
  have hkeep : ∀ z < fr, out.mem z = mem z := fun z hz => by
    rw [f1 z (by rw [cfr]; exact hz)]
  have hfrtop : fr ≤ c.top := by simp only [L2wbkCfg.top,L2wbkCfg.P0,L2wbkCfg.dig,L2wbkCfg.bt,cfr]; omega
  have hkr : ∀ z < r, out.mem z = mem z := fun z hz => hkeep z (by omega)
  refine ⟨l2LaidAt_transport' hLaid (fun z hz _ => hkeep z (by omega)) f5,by omega,srt,xi,pt,ct,c.bt,
    ?_,?_,le_rfl,by omega,by omega,by omega,by omega,
    by simp only [L2wbkCfg.bt,cfr]; omega,
    hSorted.transport (fun z hz => hkr z hz) f5 (by omega),
    hGamma.transport (fun z hz => hkr z hz) f5 (by omega),
    hTab.transport (fun z hz => hkr z hz) f5 (by omega),
    hCols.transport (fun z hz => hkr z hz) f5 (by omega),?_⟩
  · intro i hi
    simp only [List.length_cons,List.length_nil] at hi
    have h := hrv i hi
    interval_cases i
    · simpa [l2wbkRec] using h
    · rw [h]; simp only [l2wbkRec,cr,List.getElem_cons_succ,List.getElem_cons_zero]
      simpa using hrec 1 (by norm_num)
    · rw [h]; simp only [l2wbkRec,cr,List.getElem_cons_succ,List.getElem_cons_zero]
      simpa using hrec 2 (by norm_num)
    · simpa [l2wbkRec,clay] using h
    · rw [h]; simp only [l2wbkRec,cr,List.getElem_cons_succ,List.getElem_cons_zero]
      simpa using hrec 4 (by norm_num)
    · simpa [l2wbkRec,cpt] using h
    · rw [h]; simp only [l2wbkRec,cr,List.getElem_cons_succ,List.getElem_cons_zero]
      simpa using hrec 6 (by norm_num)
    · simpa [l2wbkRec] using h
  · intro i h0 h1
    obtain ⟨j,rfl⟩ : ∃ j : ℕ, i = j := ⟨i.toNat,by omega⟩
    have := f3 j (by omega); push_cast at this; exact this
  · have hN1 : 1 ≤ c.N := by rw [cN]; exact Nat.mul_pos (by omega) (by omega)
    exact l2wbk_bucketsAt (hn := hn) (source := source) c mem (by rw [ck]) cN hN1
      (by rw [ck] at hcode ⊢; exact hcode) hlt f4 le_rfl

/-- The buckets stage. -/
theorem frontierL2WI_buckets_done : type_of% @APSPResearch.Frontier.frontierL2WI_buckets := l2wbk_main

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_IJobs` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 index stage, jobs: the stage `frontierL2WI_jobs`

The body walks the classes `rem ≤ M/2`, the rounds `τ < 4k`, the buckets of the round and the
runs, and writes per item the grid chunks of `(rows, cols)` as table rows `[rp, #rows, cp, #cols,
depth, gp, 0, 0]`. The row and column pointers point into the bucket permutation and the class
lists (nothing is copied); only the ten group words of an item are written, at a slot of
`[gbase, tab)`. The record is `[tab+8·#jobs, tab, #jobs, lay, B]`.

The table rows are the plan `l2wIxPlan` of the items `l2wjItems` (`l2wj_allJobs_eq`), which form a
grid (`l2wjItems_grid`). The need is `polyBound (30+pairC) 10` cells, the word
`inner¹¹·2¹¹·(2n)⁴⁴` (the depth search compares `(inner·2^W)^11`) and depth 2; the clock is
`10⁷·(pairC+1)·l2LayEnv 6`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Light.Sec2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- Need of the jobs stage. -/
def l2wjNeed (pc : ℕ) (pars : List ℕ) : Need :=
  ⟨l2wAction.inner^11*2^11*(2*parN pars)^44,polyBound (30+pc) 10 pars,2⟩

theorem l2wjNeed_poly (pc : ℕ) : PolyNeedN (l2wjNeed pc) := by
  obtain ⟨S0,hS0⟩ : ∃ S0, S0 = l2wAction.inner^11*2^11 := ⟨_,rfl⟩
  refine ⟨S0+44+30+pc,44,fun pars => ⟨?_,?_,?_⟩⟩
  · show l2wAction.inner^11*2^11*(2*parN pars)^44 ≤ _
    rw [← hS0]
    have hP := oracleParam_le_prod pars 0
    have hN : parN pars = pars[0]?.getD 0 := rfl
    set P := (pars.map (·+1)).prod
    have h1 : S0 ≤ 2^S0 := (Nat.lt_two_pow_self).le
    have h2 : (2*parN pars)^44 ≤ 2^44*P^44 := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) 44
    calc S0*(2*parN pars)^44 ≤ 2^S0*(2^44*P^44) := Nat.mul_le_mul h1 h2
      _ = 2^(S0+44)*P^44 := by rw [pow_add]; ring
      _ ≤ polyBound (S0+44+30+pc) 44 pars := by
          unfold polyBound
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
  · exact polyBound_mono (by omega) (by norm_num) pars
  · show 2 ≤ polyBound _ _ pars
    unfold polyBound
    have : 1 ≤ (pars.map (·+1)).prod := le_trans (by omega) (oracleParam_le_prod pars 0)
    have h1 : 1 ≤ (pars.map (·+1)).prod^44 := Nat.one_le_pow _ _ this
    have h2 : 2 ≤ 2^(S0+44+30+pc) := by
      calc 2 = 2^1 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact le_trans h2 (Nat.le_mul_of_pos_right _ h1)

theorem l2wj_cells_arith {P pc W Mh k runs N Cm n J : ℕ} (hP : 1 ≤ P) (hW : W ≤ 5*P)
    (hMh : Mh+1 ≤ 3*P) (hk : k ≤ 21*P) (hr : runs ≤ 47*P) (hN : N ≤ P^2) (hn : n+1 ≤ P)
    (hCm : Cm ≤ 6*pc*P^5) (hJ : J ≤ (Mh+1)*(4*k*(runs*(N*Cm)))) :
    W+7+10*((Mh+1)*(4*k)*N*runs)+8*J+2^20*(n+1)^2 ≤ 2^(30+pc)*P^10 := by
  have p1 : (Mh+1)*(4*k)*N*runs ≤ (3*P)*(4*(21*P))*(P^2)*(47*P) := by gcongr
  have p2 : J ≤ (3*P)*(4*(21*P)*((47*P)*(P^2*(6*pc*P^5)))) := hJ.trans (by gcongr)
  have e1 : (3*P)*(4*(21*P))*(P^2)*(47*P) = 11844*P^5 := by ring
  have e2 : (3*P)*(4*(21*P)*((47*P)*(P^2*(6*pc*P^5)))) = 71064*(pc*P^10) := by ring
  rw [e1] at p1; rw [e2] at p2
  have q1 : P^5 ≤ P^10 := Nat.pow_le_pow_right hP (by norm_num)
  have q2 : P ≤ P^10 := Nat.le_self_pow (by norm_num) _
  have q3 : P^2 ≤ P^10 := Nat.pow_le_pow_right hP (by norm_num)
  have q4 : (n+1)^2 ≤ P^2 := Nat.pow_le_pow_left hn 2
  have h2pc : pc+1 ≤ 2^pc := Nat.lt_two_pow_self
  have q5 : (pc+1)*P^10 ≤ 2^pc*P^10 := Nat.mul_le_mul_right _ h2pc
  have e3 : (pc+1)*P^10 = pc*P^10+P^10 := by ring
  have e4 : 2^(30+pc)*P^10 = 2^30*(2^pc*P^10) := by rw [pow_add]; ring
  rw [e4]
  omega

theorem l2wj_sm_arith (W : ℕ) : W*W+10*W+2 ≤ (W+2)^4 := by
  have e1 : (W+2)^4 = W^4+8*W^3+24*W^2+32*W+16 := by ring
  have e2 : W*W = W^2 := (sq W).symm
  omega

set_option maxHeartbeats 32000000 in
theorem l2wj_main (ps : PlanStage) : Nonempty (L2Stage (L2WIBuckets ps) (L2WIOut ps)) := by
  obtain ⟨Cenv,Nenv,hEnv⟩ := l2LayEnv_le 6
  refine ⟨{
    lib := l2wjLib
    entry := 0
    K := 10^7*(ps.pairC+1)*Cenv
    N := Nenv
    g := fun pars => 10^7*(ps.pairC+1)*l2LayEnv 6 pars
    need := l2wjNeed ps.pairC
    need_poly := l2wjNeed_poly ps.pairC
    spec := ?_ }⟩
  intro base P hInst lim d x _ hp hn source plan gh mem live r fr hPre hOk
  obtain ⟨hb0,hb1,hb2,hb3⟩ := l2wjLib_get hInst
  obtain ⟨hLaid,hlr,srt,xi,pt,ct,bt,hseg,hspan,hrfr,hsrt,hxi,hpt,hct,hbt,hSorted,hGamma,hTab,hCols,
    hBk⟩ := hPre
  have hLaid' := hLaid
  obtain ⟨hSI,hCtx,hCtxL,hStopLay,hLayL,hdr,ragged,lengths,-,-,-,h10,-⟩ := hLaid'
  obtain ⟨hI,-,hGood,-⟩ := hSI
  obtain ⟨-,hs1,hsn,hp1⟩ := hI.pre
  have hFit := hI.guard.2
  have hn1 : 1 ≤ x.n := hn
  obtain ⟨h3M,hW11,hMW,h4Mx,h2W,-,-,-⟩ := pcLayout_size x hp hn hs1 hFit
  have hSW : (lim.space : ℤ) ≤ lim.word := hOk.space
  have hcellsOk : fr+polyBound (30+ps.pairC) 10 (foldedScratchOracleTask.pars x) ≤ lim.space :=
    hOk.cells
  have hdepthOk : d+2 ≤ lim.depth := hOk.depth
  have hwordOk : ((l2wAction.inner^11*2^11*(2*x.n)^44 : ℕ) : ℤ) ≤ lim.word := hOk.word
  have hWord : ((2*x.n : ℕ) : ℤ)^132 ≤ lim.word := by push_cast; exact hI.word
  have h100 : (100 : ℤ) ≤ lim.word := by
    have h1' : ((2 : ℕ) : ℤ)^132 ≤ ((2*x.n : ℕ) : ℤ)^132 :=
      pow_le_pow_left₀ (by norm_num) (by push_cast; omega) 132
    have h2' : (100 : ℤ) ≤ ((2 : ℕ) : ℤ)^132 := by norm_num
    linarith
  have std : Std lim := ⟨hSW,h100⟩
  -- the scalars
  set M := mid x hp with hMdef
  set k := outer x hp with hkdef
  have hpcW : pcW x hp = M+k := rfl
  obtain ⟨hKiff,hK11,hMK⟩ := pcCeil_facts M (pcW x hp) (pcW_eq x hp)
  set c := l2wjCfgOf x hp r fr gh.lay gh.stop pt ct bt with hc
  have cr : c.r = r := rfl
  have cfr : c.fr = fr := rfl
  have clay : c.lay = gh.lay := rfl
  have cst : c.stop = gh.stop := rfl
  have cn : c.n = x.n := rfl
  have cpt : c.pt = pt := rfl
  have cct : c.ct = ct := rfl
  have cbt : c.bt = bt := rfl
  have cM : c.M = M := rfl
  have ck : c.k = k := rfl
  have cW : c.W = (36*M+24)/25 := rfl
  have cMh : c.Mh = M/2 := rfl
  have cN : c.N = x.n*x.n := rfl
  have cruns : c.runs = 2*(M+k)+1 := rfl
  have hk10 : k ≤ 10*M := by omega
  have hWM : c.W ≤ 2*M+1 := by rw [cW]; omega
  have hMhW : c.Mh ≤ c.W := by rw [cMh,cW]; omega
  have hWk : 0 < c.k → c.W ≤ c.k := fun h => l2wWin_le_proof h
  -- the class lists
  set S := l2wSlabs x with hSdef
  set E := lowChannelCount M with hEdef
  set T := plan.shiftsL.length*plan.shiftsR.length with hTdef
  set cut := selectorLowFullFoldCutoff M with hcutdef
  set Cm := S*(l2Copies x hp plan*cut) with hCmdef
  have hcps : l2Copies x hp plan = E*T := l2wc_copies_eq
  have hcut : cut ≤ M+1 := selectorLowFullFoldCutoff_le M
  have hT : T ≤ ps.pairC*(Nat.log 2 x.n+1)^2 := hGood.2.2.1
  have hclen : ∀ rem ≤ c.Mh, ∀ u < 4, c.clen mem rem u ≤ Cm := l2wj_clen_le hCols
  have inp : 0 < c.k → c.InOk mem live := fun _ => l2wj_inOk hBk hCols hTab (by omega)
  -- the number of jobs
  have hJ : (c.jobsOut mem).length ≤ (c.Mh+1)*(4*c.k*(c.runs*(c.N*Cm))) := by
    unfold L2wjCfg.jobsOut
    split_ifs with h
    · simp
    · exact L2wjCfg.allJobs_len_le (inp (by omega)) hclen
  -- the cells
  obtain ⟨Pp,hPp⟩ : ∃ Pp, Pp = (x.n+1)*((x.U+1)*((x.s+1)*((x.p+1)*1))) := ⟨_,rfl⟩
  have hpb : polyBound (30+ps.pairC) 10 (foldedScratchOracleTask.pars x) = 2^(30+ps.pairC)*Pp^10 := by
    rw [hPp]; unfold polyBound; rfl
  have hns : (x.n+1)*(x.s+1) ≤ Pp := by
    rw [hPp,mul_one]; apply Nat.mul_le_mul_left
    calc x.s+1 ≤ (x.s+1)*(x.p+1) := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ (x.U+1)*((x.s+1)*(x.p+1)) := Nat.le_mul_of_pos_left _ (by omega)
  have hns' : (x.n+1)*(x.s+1) = x.n*x.s+x.n+x.s+1 := by ring
  have hP1 : 1 ≤ Pp := by omega
  have hPn : x.n+1 ≤ Pp := by omega
  have hMP : M ≤ 2*Pp := by
    have := (Nat.lt_pow_self (by norm_num : 1 < 4) : M < 4^M); omega
  have hSP : S ≤ Pp := by
    have := Nat.div_le_self (x.n+x.s-1) x.s
    rw [hSdef]; unfold l2wSlabs; omega
  have hE2 : E ≤ 2*Pp := by have := l2wj_channelCount_le M; omega
  have hlog : Nat.log 2 x.n+1 ≤ x.n := Nat.log_lt_self 2 (by omega)
  have hTP : T ≤ ps.pairC*Pp^2 :=
    hT.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
  have hcut3 : cut ≤ 3*Pp := by omega
  have hCmP : Cm ≤ 6*ps.pairC*Pp^5 := by
    calc Cm = S*((E*T)*cut) := by rw [hCmdef,hcps]
      _ ≤ Pp*(((2*Pp)*(ps.pairC*Pp^2))*(3*Pp)) :=
          Nat.mul_le_mul hSP (Nat.mul_le_mul (Nat.mul_le_mul hE2 hTP) hcut3)
      _ = 6*ps.pairC*Pp^5 := by ring
  have hWP : c.W ≤ 5*Pp := by omega
  have hMhP : c.Mh+1 ≤ 3*Pp := by rw [cMh]; omega
  have hkP : c.k ≤ 21*Pp := by rw [ck]; omega
  have hrP : c.runs ≤ 47*Pp := by rw [cruns]; omega
  have hNP : c.N ≤ Pp^2 := by
    rw [cN,pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
  have hcells := l2wj_cells_arith hP1 hWP hMhP hkP hrP hNP hPn hCmP hJ
  have hcells' := hcells.trans (le_of_eq hpb.symm)
  have htabE : c.tab = fr+c.W+7+10*((c.Mh+1)*(4*c.k)*c.N*c.runs) := by
    show c.rc+5+10*c.Imax = _
    show fr+c.W+2+5+10*((c.Mh+1)*(4*c.k)*c.N*c.runs) = _
    omega
  have hroom : c.tab+8*(c.jobsOut mem).length+2^20*(c.n+1)^2 ≤ lim.space := by
    rw [cn,htabE]; omega
  -- the word
  have h4n : 4^M ≤ 2*x.n := h4Mx
  have h2Wn : 2^c.W ≤ (2*x.n)^2 := by
    calc 2^c.W ≤ 2^(2*M+1) := Nat.pow_le_pow_right (by norm_num) hWM
      _ = 2*4^M := by rw [pow_succ,pow_mul]; norm_num; ring
      _ ≤ 2*(2*x.n) := by omega
      _ = 4*x.n := by ring
      _ ≤ 4*(x.n*x.n) := Nat.mul_le_mul_left _ (Nat.le_mul_self _)
      _ = (2*x.n)^2 := by ring
  have hBw : ((c.Bw : ℕ) : ℤ) ≤ lim.word := by
    have hle : c.Bw ≤ l2wAction.inner^11*2^11*(2*x.n)^44 := by
      unfold L2wjCfg.Bw
      calc (l2wAction.inner*2^c.W)^11 ≤ (l2wAction.inner*(2*x.n)^2)^11 :=
            Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h2Wn) 11
        _ = l2wAction.inner^11*(2*x.n)^22 := by ring
        _ ≤ l2wAction.inner^11*2^11*(2*x.n)^44 := by
            have : (2*x.n)^22 ≤ (2*x.n)^44 := Nat.pow_le_pow_right (by omega) (by norm_num)
            have h2 : 1 ≤ 2^11 := Nat.one_le_two_pow
            calc l2wAction.inner^11*(2*x.n)^22 ≤ l2wAction.inner^11*(2*x.n)^44 :=
                  Nat.mul_le_mul_left _ this
              _ = l2wAction.inner^11*1*(2*x.n)^44 := by ring
              _ ≤ _ := by gcongr
    exact le_trans (by exact_mod_cast hle) hwordOk
  have hsm : c.Mh*c.W+c.k+1 ≤ c.Bw := by
    have q : c.W+2 ≤ 2^(c.W+1) := Nat.lt_two_pow_self
    have q2 : 2^(c.W+1) ≤ l2wAction.inner*2^c.W := by
      rw [pow_succ,mul_comm]; exact Nat.mul_le_mul_right _ l2wj_inner_ge
    have q3 : (c.W+2)^4 ≤ c.Bw := by
      unfold L2wjCfg.Bw
      calc (c.W+2)^4 ≤ (l2wAction.inner*2^c.W)^4 := Nat.pow_le_pow_left (q.trans q2) 4
        _ ≤ (l2wAction.inner*2^c.W)^11 :=
            Nat.pow_le_pow_right (Nat.mul_pos (by have := l2wj_inner_ge; omega) (Nat.two_pow_pos _)) (by norm_num)
    have q4 : c.Mh*c.W ≤ c.W*c.W := Nat.mul_le_mul_right _ hMhW
    have q5 : c.k ≤ 10*c.W+1 := by rw [ck,cW]; omega
    have q6 := l2wj_sm_arith c.W
    omega
  -- the context words
  have ctxv : ∀ i (hi : i < 14), mem (gh.stop+i) = (passContext x hp gh.fr₀ gh.stop)[i]'(by
      simpa [passContext,slabArgVals,foldedScratchOracleTask] using hi) := fun i hi => hCtx i _
  have e0 : mem gh.stop = x.n := by
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using ctxv 0 (by norm_num)
  have e5 : mem (gh.stop+5) = x.s := by
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using ctxv 5 (by norm_num)
  have e6 : mem (gh.stop+6) = x.p := by
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using ctxv 6 (by norm_num)
  have lv (i : ℕ) (hi : i < 14) : ((gh.stop+i : ℕ) : ℤ) ∈ live := by
    have := hCtxL i (by omega) (by exact_mod_cast hi)
    push_cast; exact this
  have lr : ∀ i < 8, ((r+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := hspan i (by omega) (by exact_mod_cast hi); push_cast; exact this
  have hrec : ∀ i (hi : i < 8), mem (r+i) =
      [(fr : ℤ),(srt : ℤ),(xi : ℤ),(gh.lay : ℤ),(pcB x hp : ℤ),(pt : ℤ),(ct : ℤ),(bt : ℤ)][i]'(by
        simpa using hi) :=
    fun i hi => hseg i _
  -- run
  have hRun := l2wjBody_iends (P := P) (d := d) (b := base)
    (σ := ⟨frame [0,(r : ℤ),(fr : ℤ)],mem⟩) (r := live) c (s := x.s) (p := x.p) (K := pcW x hp)
    (Bz := ((pcB x hp : ℕ) : ℤ)) hb1 hb2 hb3 std (by omega)
    (by show frame [0,(r : ℤ),(fr : ℤ)] 1 = (r : ℤ); simp [frame])
    (by show frame [0,(r : ℤ),(fr : ℤ)] 2 = (fr : ℤ); simp [frame])
    (by show mem (r+3) = ((gh.lay : ℕ) : ℤ); simpa using hrec 3 (by norm_num))
    (by show mem (r+4) = ((pcB x hp : ℕ) : ℤ); simpa using hrec 4 (by norm_num))
    (by exact h10) (by exact e0) (by exact e5) (by exact e6)
    (by show mem (r+5) = ((pt : ℕ) : ℤ); simpa using hrec 5 (by norm_num))
    (by show mem (r+6) = ((ct : ℕ) : ℤ); simpa using hrec 6 (by norm_num))
    (by show mem (r+7) = ((bt : ℕ) : ℤ); simpa using hrec 7 (by norm_num)) lr
    (by
      have := hLayL 10 (by omega) (by norm_num)
      push_cast; exact this)
    (by show ((gh.stop : ℕ) : ℤ) ∈ live; simpa using lv 0 (by norm_num)) (lv 5 (by norm_num)) (lv 6 (by norm_num))
    (by rw [cr,cfr]; omega) (by rw [clay,cfr]; omega) (by rw [cst,cfr]; omega) (by rw [cn]; exact hn1)
    rfl (by rw [cM,cn]; exact h4Mx) (by rw [cM]; exact hKiff) (by rw [cM]; omega) (by rw [cM]; omega)
    (by rw [ck,cM,hpcW]; omega) cW cMh hWk hMhW inp hroom hBw hsm
  obtain ⟨out,t,live',hExec,ht,g0,gseg,glive,gtab,gmem,gsub⟩ := hRun
  -- the clock
  have hLg : l2Lg (foldedScratchOracleTask.pars x) = Nat.log 2 x.n+M+1 := rfl
  set G := l2Lg (foldedScratchOracleTask.pars x) with hGdef
  have hG1 : 1 ≤ G := by rw [hLg]; omega
  have hE1 : 1 ≤ E := lowChannelCount_pos M
  have hS1 : 1 ≤ S := by
    rw [hSdef]; unfold l2wSlabs
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hCmG : Cm ≤ S*(E*(ps.pairC*G^2))*G := by
    calc Cm = S*((E*T)*cut) := by rw [hCmdef,hcps]
      _ ≤ S*((E*(ps.pairC*G^2))*G) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _
            (hT.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)))) (by omega))
      _ = _ := by ring
  have hPost : l2wjPostTime ≤ 1000 := by
    simp [l2wjPostTime,l2wjStoresTime,Expr.cost]
  have hloop : (if c.k = 0 then 0 else c.loopTime mem) ≤
      (c.Mh+1)*(100*(c.W+1)^3+4*c.k*(116+c.runs*(c.N*(104*Cm+208)))+70)+8 := by
    split_ifs with h
    · omega
    · exact L2wjCfg.loopTime_le (inp (by omega)) (by rw [cMh,ck]; omega) hclen (by rw [cruns]; omega)
  have hTime : t ≤ 10^7*(ps.pairC+1)*((S*(x.n*x.n)+1)*(G^6*E)) := by
    refine ht.trans (le_trans ?_ (l2wj_clock_arith (N := x.n*x.n) (M := M) (K := pcW x hp) (W := c.W)
      (Mh := c.Mh) (k := c.k) (runs := c.runs) (Cm := Cm) (Post := l2wjPostTime) hG1 hE1 hS1
      (by rw [hLg]; omega) (by rw [hLg]; omega) (by rw [hLg]; omega) (by rw [hLg,cMh]; omega)
      (by rw [hLg,ck]; omega) (by rw [hLg,cruns]; omega) hCmG hPost))
    unfold l2wjBodyTime l2wjPreTime
    dsimp only
    rw [cN] at hloop
    rw [cM]
    omega
  have hEnvB : (S*(x.n*x.n)+1)*(G^6*E) = l2LayEnv 6 (foldedScratchOracleTask.pars x) := rfl
  have htime : t ≤ 10^7*(ps.pairC+1)*l2LayEnv 6 (foldedScratchOracleTask.pars x) := by
    rw [← hEnvB]; exact hTime
  -- the output
  have hgt : c.gbase ≤ c.tab := by unfold L2wjCfg.tab; omega
  have hgE : c.gbase = c.rc+5 := rfl
  have hrcE : c.rc = fr+c.W+2 := rfl
  have hkeep : ∀ z < fr, out.mem z = mem z := gmem
  refine ⟨_,hb0,out,t,live',c.rc,c.tab+8*(c.jobsOut mem).length,?_,hExec,g0,by omega,by omega,
    ?_,?_,?_,hkeep,?_⟩
  · unfold h2Clock
    by_cases hreg : h2Regular Nenv (foldedScratchOracleTask.pars x)
    · rw [if_pos hreg]
      have hb := hEnv _ hreg
      have : 10^7*(ps.pairC+1)*l2LayEnv 6 (foldedScratchOracleTask.pars x) ≤
          10^7*(ps.pairC+1)*Cenv*(h2Env (foldedScratchOracleTask.pars x)+1) := by
        rw [mul_assoc _ Cenv]; exact Nat.mul_le_mul_left _ hb
      omega
    · rw [if_neg hreg]; beta_reduce; omega
  · show c.tab+8*(c.jobsOut mem).length ≤ fr+polyBound (30+ps.pairC) 10 (foldedScratchOracleTask.pars x)
    rw [htabE]; omega
  · simpa using gseg 0 (by simp)
  · simpa using glive 0 (by norm_num)
  -- the post
  refine ⟨l2LaidAt_transport' hLaid (fun z hz _ => hkeep z (by omega)) gsub,by omega,?_⟩
  by_cases hk0 : outer x hp = 0
  · left
    refine ⟨hk0,?_⟩
    have hj : c.jobsOut mem = ([] : List (L2WJob (mid x hp) (outer x hp))).map l2wjToRaw := by
      have hk0' : c.k = 0 := hk0
      unfold L2wjCfg.jobsOut; rw [if_pos hk0']; rfl
    rw [hj] at gseg gtab ⊢
    exact l2wj_planAt c _ gseg glive gtab
  · right
    have hNZ : NeZero (outer x hp) := ⟨hk0⟩
    have hW : l2Win x hp ≤ outer x hp := l2wWin_le_proof (by omega)
    refine ⟨hNZ,hW,l2wjItems mem bt ct (outer x hp) (runs x hp) (mid x hp/2),
      l2wjItems_grid hBk hCols,?_⟩
    have hj : c.jobsOut mem = (l2wIxPlan x hp hn source plan hW
        (l2wjItems mem bt ct (outer x hp) (runs x hp) (mid x hp/2))).map l2wjToRaw := by
      have : c.jobsOut mem = c.allJobs mem := by
        have hk0' : c.k ≠ 0 := hk0
        unfold L2wjCfg.jobsOut; rw [if_neg hk0']
      rw [this]
      exact l2wj_allJobs_eq hW hBk hCols hTab
    rw [hj] at gseg gtab ⊢
    exact l2wj_planAt c _ gseg glive gtab

/-- The jobs stage. -/
theorem frontierL2WI_jobs_done : type_of% @APSPResearch.Frontier.frontierL2WI_jobs := l2wj_main

end
end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierL2WI_jobs_done

end

/-! ### merged from `FrontierL2_Build_WPanelWide` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, panel fit (3/4): wide groups (`l2w_cols_wide`)

`a.cols^d = (a.inner^d)^{11} ≤ (a.inner·2^W)^{11}`, and `(2^W)^{25} ≤ 2^{24}·(4^M)^{18} ≤
2^{24}·(4sp)^{18}`. So `(a.inner·2^W)^{275} ≤ c·(sp)^{198} ≤ c'·n^{198(2b+10⁻¹⁴)}`, while
`⌈n/s⌉^{25} ≥ n^{25(1-b)}/2^{25}`; the exponent gap is `25(1-b)-198(2b+10⁻¹⁴) > 6`. Every group
has all `⌈n/s⌉` slabs among its columns (`l2wp_slabs_le_cols`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open Classical

noncomputable section

/-- `(a.inner·2^W)^{11} ≤ ⌈n/s⌉` on the regular set. -/
theorem l2wp_T_le : ∃ N : ℕ, ∀ (x : OracleInst) (hp : 0 < x.p),
    h2Regular N (foldedScratchOracleTask.pars x) →
    (l2wAction.inner*2^(l2Win x hp))^11 ≤ (x.n+x.s-1)/x.s := by
  let b := fullFoldWitnessBlockExponent
  let e1 : ℝ := 2*b+1/10^14
  let δ : ℝ := 25*(1-b)-198*e1
  let Kc : ℝ := (l2wAction.inner : ℝ)^275*(2^24)^11*8^198*2^25
  have hδ : 0 < δ := by simp only [δ,e1,b]; unfold fullFoldWitnessBlockExponent; norm_num
  have hb0 : 0 < b := by simp only [b]; unfold fullFoldWitnessBlockExponent; norm_num
  have hEv : ∀ᶠ n : ℕ in atTop, Kc ≤ (n : ℝ)^δ :=
    ((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (hEv.and (eventually_ge_atTop 2))
  refine ⟨N₀,fun x hp hReg => ?_⟩
  obtain ⟨hN,hs,hp2,hpb⟩ := hReg
  change N₀ ≤ x.n at hN
  change x.s = fullFoldWitnessBlock x.n at hs
  change 2 ≤ x.p at hp2
  change (x.p : ℝ) ≤ (x.n : ℝ)^(fullFoldWitnessBlockExponent+1/10^14) at hpb
  obtain ⟨hK,hn2⟩ := hN₀ x.n hN
  set n := x.n with hndef
  set sv := x.s with hsdef
  set pv := x.p with hpdef
  set A := l2wAction.inner with hAdef
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨-,hsHi,hs1,-⟩ := fullFoldWitnessBlock_bounds hn1
  rw [← hs] at hsHi hs1
  -- the integer side
  set M := mid x hp with hMdef
  set W := l2Win x hp with hWdef
  have hMc : M = Nat.clog 4 (sv*pv) := rfl
  have hWc : W = (36*M+24)/25 := rfl
  have hsp : 1 ≤ sv*pv := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hM4 : 4^M ≤ 4*(sv*pv) := hMc ▸ four_pow_clog_le _ hsp
  have hW25 : (2^W)^25 ≤ 2^24*(4^M)^18 := by
    have h1 : W*25 ≤ 36*M+24 := by rw [hWc]; exact Nat.div_mul_le_self _ _
    calc (2^W)^25 = 2^(W*25) := by rw [← pow_mul]
      _ ≤ 2^(36*M+24) := Nat.pow_le_pow_right (by norm_num) h1
      _ = 2^24*(4^M)^18 := by
          rw [show (4 : ℕ) = 2^2 by norm_num,← pow_mul,← pow_mul,← pow_add]; ring_nf
  have hNat : ((A*2^W)^11)^25 ≤ A^275*(2^24)^11*(4*(sv*pv))^198 := by
    calc ((A*2^W)^11)^25 = A^275*((2^W)^25)^11 := by ring
      _ ≤ A^275*(2^24*(4^M)^18)^11 := by gcongr
      _ = A^275*(2^24)^11*(4^M)^198 := by ring
      _ ≤ _ := by gcongr
  have hslab : n ≤ (n+sv-1)/sv*sv := by
    have h1 := Nat.div_add_mod (n+sv-1) sv
    have h2 := Nat.mod_lt (n+sv-1) (show 0 < sv by omega)
    generalize (n+sv-1)/sv = q at *
    generalize (n+sv-1)%sv = r at *
    rw [mul_comm]; omega
  -- the real side
  set slabs := (n+sv-1)/sv with hslabs
  have hspR : (4*(sv*pv) : ℝ) ≤ 8*(n : ℝ)^e1 := by
    have hsv : (sv : ℝ) ≤ 2*(n : ℝ)^b := hsHi
    have hpv : (pv : ℝ) ≤ (n : ℝ)^(b+1/10^14) := hpb
    have e : (n : ℝ)^e1 = (n : ℝ)^b*(n : ℝ)^(b+1/10^14) := by
      rw [← Real.rpow_add hn0]; congr 1; simp only [e1]; ring
    rw [e]
    have h0 : (0 : ℝ) ≤ sv := Nat.cast_nonneg _
    have h0' : (0 : ℝ) ≤ pv := Nat.cast_nonneg _
    calc (4*(sv*pv) : ℝ) ≤ 4*((2*(n : ℝ)^b)*(n : ℝ)^(b+1/10^14)) := by gcongr
      _ = _ := by ring
  have hX : ((((A*2^W)^11)^25 : ℕ) : ℝ) ≤ (A : ℝ)^275*(2^24)^11*8^198*(n : ℝ)^(198*e1) := by
    have h1 : ((((A*2^W)^11)^25 : ℕ) : ℝ) ≤ ((A^275*(2^24)^11*(4*(sv*pv))^198 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hNat
    have e : ((A^275*(2^24)^11*(4*(sv*pv))^198 : ℕ) : ℝ) =
        (A : ℝ)^275*(2^24)^11*((4 : ℝ)*(sv*pv))^198 := by push_cast; ring
    rw [e] at h1
    have h2 : ((4 : ℝ)*(sv*pv))^198 ≤ (8*(n : ℝ)^e1)^198 :=
      pow_le_pow_left₀ (by positivity) hspR _
    have h3' : ((n : ℝ)^e1)^(198 : ℕ) = (n : ℝ)^(198*e1) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hn0.le]; congr 1; push_cast; ring
    have h3 : (8*(n : ℝ)^e1)^198 = 8^198*(n : ℝ)^(198*e1) := by rw [mul_pow,h3']
    calc _ ≤ (A : ℝ)^275*(2^24)^11*((4 : ℝ)*(sv*pv))^198 := h1
      _ ≤ (A : ℝ)^275*(2^24)^11*(8*(n : ℝ)^e1)^198 := mul_le_mul_of_nonneg_left h2
          (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (pow_nonneg zero_le_two _) _))
      _ = _ := by rw [h3]; ring
  have hsl : (n : ℝ)^(1-b) ≤ 2*(slabs : ℝ) := by
    have h1 : (n : ℝ) ≤ (slabs : ℝ)*sv := by exact_mod_cast hslab
    have h2 : (n : ℝ) ≤ 2*(slabs : ℝ)*(n : ℝ)^b := by
      calc (n : ℝ) ≤ (slabs : ℝ)*sv := h1
        _ ≤ (slabs : ℝ)*(2*(n : ℝ)^b) := by gcongr
        _ = _ := by ring
    rw [Real.rpow_sub hn0,Real.rpow_one,div_le_iff₀ (by positivity)]
    exact h2
  have hsplit : ((n : ℝ)^(1-b))^25 = (n : ℝ)^(198*e1)*(n : ℝ)^δ := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hn0.le,← Real.rpow_add hn0]
    congr 1; simp only [δ]; push_cast; ring
  have hfin : ((((A*2^W)^11)^25 : ℕ) : ℝ)*2^25 ≤ (2^25 : ℝ)*(slabs : ℝ)^25 := by
    calc ((((A*2^W)^11)^25 : ℕ) : ℝ)*2^25 ≤
          ((A : ℝ)^275*(2^24)^11*8^198*(n : ℝ)^(198*e1))*2^25 := by gcongr
      _ = Kc*(n : ℝ)^(198*e1) := by simp only [Kc]; ring
      _ ≤ (n : ℝ)^δ*(n : ℝ)^(198*e1) := by gcongr
      _ = ((n : ℝ)^(1-b))^25 := by rw [hsplit]; ring
      _ ≤ (2*(slabs : ℝ))^25 := pow_le_pow_left₀ (by positivity) hsl _
      _ = _ := by ring
  have hfin' : ((((A*2^W)^11)^25 : ℕ) : ℝ) ≤ ((slabs^25 : ℕ) : ℝ) := by
    push_cast
    push_cast at hfin
    nlinarith
  have hfinN : ((A*2^W)^11)^25 ≤ slabs^25 := by exact_mod_cast hfin'
  exact (Nat.pow_le_pow_iff_left (by norm_num)).mp hfinN

theorem l2w_cols_wide_done : type_of% @l2w_cols_wide := by
  obtain ⟨N,hT⟩ := l2wp_T_le
  refine ⟨N,fun x _ hp hn source plan _ hW D hReg h g hg => ?_⟩
  have h1 : l2wAction.cols^(l2wDepth x hp hW g) ≤ (l2wAction.inner*2^(l2Win x hp))^11 := by
    obtain ⟨t,-,-,h2,h3⟩ := l2wp_shape
    have hc : l2wAction.cols^(l2wDepth x hp hW g) = (l2wAction.inner^(l2wDepth x hp hW g))^11 := by
      rw [h3,h2,← pow_mul,← pow_mul,← pow_mul]; congr 1; ring
    rw [hc]
    apply Nat.pow_le_pow_left
    exact (l2wp_innerPow_le g).trans (Nat.mul_le_mul_left _ (l2wp_inner_le g))
  exact h1.trans ((hT x hp hReg).trans (l2wp_slabs_le_cols h hg))

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.l2w_cols_wide_done

end

/-! ### merged from `FrontierL2_Build_WMathCover` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-! # L2 writer, math part `cover` (2/2): `L2WOut ⇒ L2Cover` (`frontierL2W_cover_done`)

See `FrontierL2_Build_WMathCoverInv.lean` for the slab invariance and entry lemmas. -/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped Matrix Polynomial

noncomputable section

section Value

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp}

theorem l2wm_inner_pos : 1 < l2wAction.inner := by
  obtain ⟨t,ht0,-,hin,-⟩ := l2wAction_spec
  rw [hin]
  exact Nat.one_lt_pow ht0.ne' (by norm_num)

theorem l2wm_lab [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp)
    {D : List (L2WJob (mid x hp) (outer x hp))} (hPG : L2WPlanGood x hp hn source plan hW D)
    (jj : Fin D.length) (a1 : Fin D[jj].rows.length) (ρ : L2Req x hp plan)
    (s : Fin (outer x hp)) (hg : D[jj].grp = l2wGroupOf x hp hn source plan hW ρ s)
    (hrow : D[jj].rows[a1] = ρ.pair) :
    l2wLabelsOf x hp hn source plan D[jj].grp D[jj].rows[a1] (D[jj].cols.headD (0,0,0)) =
      l2Labels x hp hn source plan ρ := by
  obtain ⟨-,hNJ,hShape,-⟩ := hPG
  have hc0 := (hShape jj).2.2.2.1
  obtain ⟨ρ0,s0,h01,h02,h03,-⟩ := hNJ ⟨jj,a1,⟨0,hc0⟩⟩
  have hd : l2wDec x hp plan D[jj].grp D[jj].rows[a1] (D[jj].cols.headD (0,0,0)) = some ρ0 :=
    l2wm_dec_eq _ _ _ ρ0 (by rw [l2wm_headD _ _ hc0]; exact h01)
  unfold l2wLabelsOf
  rw [hd, Option.elim_some]
  exact l2wm_labels_eq ρ0 ρ (h03.symm.trans hrow) (congrArg L2WGroup.side (h02.symm.trans hg))

theorem l2wm_raw [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp)
    {D : List (L2WJob (mid x hp) (outer x hp))} (hPG : L2WPlanGood x hp hn source plan hW D)
    (jj : Fin D.length) (b1 : Fin D[jj].cols.length) (ρ : L2Req x hp plan)
    (s : Fin (outer x hp)) (hg : D[jj].grp = l2wGroupOf x hp hn source plan hW ρ s)
    (hcol : D[jj].cols[b1] = ρ.col) :
    l2wCompOf x hp hn source plan hW D[jj].grp (D[jj].rows.headD 0) D[jj].cols[b1] =
      l2Comp x hp hn source plan hW ρ (l2wStart x hp D[jj].grp) := by
  obtain ⟨-,hNJ,hShape,-⟩ := hPG
  have hr0 := (hShape jj).2.1
  obtain ⟨ρ1,s1,h11,h12,-,h14⟩ := hNJ ⟨jj,⟨0,hr0⟩,b1⟩
  have hd : l2wDec x hp plan D[jj].grp (D[jj].rows.headD 0) D[jj].cols[b1] = some ρ1 :=
    l2wm_dec_eq _ _ _ ρ1 (by rw [l2wm_headD _ _ hr0]; exact h11)
  have e1 := h12.symm.trans hg
  have hgeom : l2wGeom x hp hn source plan ρ1 = l2wGeom x hp hn source plan ρ := by
    show ((l2wGroupOf x hp hn source plan hW ρ1 s1).bandL,(l2wGroupOf x hp hn source plan hW ρ1 s1).bandR,
        (l2wGroupOf x hp hn source plan hW ρ1 s1).blockL,(l2wGroupOf x hp hn source plan hW ρ1 s1).blockR) =
      ((l2wGroupOf x hp hn source plan hW ρ s).bandL,(l2wGroupOf x hp hn source plan hW ρ s).bandR,
        (l2wGroupOf x hp hn source plan hW ρ s).blockL,(l2wGroupOf x hp hn source plan hW ρ s).blockR)
    rw [e1]
  unfold l2wCompOf
  rw [hd, Option.elim_some]
  exact l2wm_comp_eq hW ρ1 ρ _ (h14.symm.trans hcol) hgeom (Fin.ext (congrArg L2WGroup.run e1))
    (congrArg L2WGroup.side e1)

set_option maxHeartbeats 1600000 in
/-- A realized entry `(a, b)` of job `jj` serving `(ρ, s)` has value `l2Piece ρ s`. -/
theorem l2wm_value [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp)
    {D : List (L2WJob (mid x hp) (outer x hp))} (hPG : L2WPlanGood x hp hn source plan hW D)
    {T : H2QTiles} (hR : L2WRealizes x hp hn source plan hW D T) (jj : Fin D.length)
    (a1 : Fin D[jj].rows.length) (b1 : Fin D[jj].cols.length) (ρ : L2Req x hp plan)
    (s : Fin (outer x hp)) (hg : D[jj].grp = l2wGroupOf x hp hn source plan hW ρ s)
    (hrow : D[jj].rows[a1] = ρ.pair) (hcol : D[jj].cols[b1] = ρ.col)
    (ht : a1.val*D[jj].cols.length+b1.val < (T.jobs jj).b.count) :
    ((T.jobs jj).A*(T.jobs jj).B) ((T.jobs jj).rows (a1.val*D[jj].cols.length+b1.val))
      ((T.jobs jj).cols (a1.val*D[jj].cols.length+b1.val)) = l2Piece x hp hn source plan hW ρ s := by
  have hPG' := hPG
  obtain ⟨-,hNJ,hShape,-⟩ := hPG'
  obtain ⟨-,hJ⟩ := hR
  obtain ⟨-,hpr,hpi,hpc,-,hdep,-,hRC,hA,hB⟩ := hJ jj
  obtain ⟨hdepth,hr0,hrle,hc0,hcle⟩ := hShape jj
  have hRows : D[jj].rows.length ≤ (T.jobs jj).p.rows^(T.jobs jj).p.depth := by
    rw [hpr,hdep]; exact hrle
  have hCols : D[jj].cols.length ≤ (T.jobs jj).p.cols^(T.jobs jj).p.depth := by
    rw [hpc,hdep]; exact hcle
  have hInner : l2wInner x hp hW D[jj].grp ≤ (T.jobs jj).p.inner^(T.jobs jj).p.depth := by
    rw [hpi,hdep,hdepth]
    exact (Nat.le_pow_clog l2wm_inner_pos _).trans
      (Nat.pow_le_pow_right (by have := l2wm_inner_pos; omega) (le_max_right _ _))
  obtain ⟨hra,hcb,-⟩ := hRC a1 b1 a1.2 b1.2
  have hr : (T.jobs jj).rows (a1.val*D[jj].cols.length+b1.val) =
      finFunctionFinEquiv.symm (Fin.castLE hRows a1) := by
    apply finFunctionFinEquiv.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext hra
  have hc : (T.jobs jj).cols (a1.val*D[jj].cols.length+b1.val) =
      finFunctionFinEquiv.symm (Fin.castLE hCols b1) := by
    apply finFunctionFinEquiv.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext hcb
  have hLab := l2wm_lab hW hPG jj a1 ρ s hg hrow
  have hRaw := l2wm_raw hW hPG jj b1 ρ s hg hcol
  have hRd := l2wm_read_eq hW D[jj].grp ρ s hg _ _ hLab hRaw
  rw [← (T.jobs jj).value _ ht]
  rw [selectorLowGroupedPaddedTile_coeff (T.jobs jj) (l2wInside x hp hW D[jj].grp)
    (l2wCapOf x hp D[jj].grp.rem) (lowWindowMixedGroupKey (l2wInside x hp hW D[jj].grp) D[jj].grp.key)
    (l2wCoord x hp hW D[jj].grp)
    (fun a : Fin D[jj].rows.length => l2wLabelsOf x hp hn source plan D[jj].grp D[jj].rows[a]
      (D[jj].cols.headD (0,0,0)))
    (fun b : Fin D[jj].cols.length => l2wCompOf x hp hn source plan hW D[jj].grp (D[jj].rows.headD 0) D[jj].cols[b])
    (fun b : Fin D[jj].cols.length => D[jj].cols[b].2.2) hRows hInner hCols
    (l2wm_A_eq hW _ D[jj] hA) (l2wm_B_eq hW _ D[jj] hB) a1 b1 hRd.2 _ ht hr hc]
  have hdeg : D[jj].cols[b1].2.2 = ρ.1.2.2 := congrArg (fun c => c.2.2) hcol
  rw [hdeg]
  exact hRd.1

end Value

set_option maxHeartbeats 1600000 in
theorem frontierL2W_cover_done : type_of% @APSPResearch.Frontier.frontierL2W_cover := by
  intro x _ hp hn source plan pairC hP hGood T h
  classical
  rcases h with ⟨h0,hT0⟩ | ⟨hk,hW,D,hPG,hR⟩
  · -- `outer = 0`: no requests
    have hM : mid x hp = 0 := by
      by_contra hne
      have hpos : 0 < mid x hp := Nat.pos_of_ne_zero hne
      have hlt : mid x hp < ⌈(10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ)⌉₊ := by
        apply Nat.lt_ceil.mpr
        have : (0 : ℝ) < (mid x hp : ℝ) := by exact_mod_cast hpos
        linarith
      have h0' : ⌈(10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ)⌉₊-mid x hp = 0 := h0
      omega
    have hsp : x.s*x.p ≤ 1 := by
      by_contra hlt
      have := Nat.clog_pos (by norm_num : 1 < 4) (not_le.mp hlt)
      have h' : Nat.clog 4 (x.s*x.p) = 0 := hM
      omega
    have hs0 : x.s = 0 := by
      rcases Nat.eq_zero_or_pos x.s with h|h
      · exact h
      · exfalso
        have := Nat.mul_le_mul (show 1 ≤ x.s by omega) (show 2 ≤ x.p by omega)
        omega
    have hJ : l2Jobs x hp plan = 0 := by
      simp [l2Jobs,slabWidth,Light.Filter2.OracleInst.len,hs0]
    have hE : IsEmpty (L2Entry T.jobs T.total) := ⟨fun e => by have := e.1.2; omega⟩
    have hρ : IsEmpty (L2Req x hp plan) := ⟨fun ρ => by have := ρ.2.1; omega⟩
    exact ⟨fun e => (hE.false e).elim,fun e => (hE.false e).elim,fun ρ => (hρ.false ρ).elim⟩
  · have hPG' := hPG
    obtain ⟨hCover,hNJ,hShape,-⟩ := hPG'
    have hTot : T.total = D.length := hR.1
    have hcols : ∀ jj : Fin D.length, 0 < D[jj].cols.length := fun jj => (hShape jj).2.2.2.1
    let jf : Fin T.total → Fin D.length := fun t => ⟨t.val,by have := t.2; omega⟩
    have hcnt : ∀ t : Fin T.total, (T.jobs t).b.count = D[jf t].rows.length*D[jf t].cols.length :=
      fun t => ((hR.2 (jf t)).2.2.2.2.2.2.1)
    let slotOf : L2Entry T.jobs T.total → L2WSlot x hp D := fun e =>
      ⟨jf e.1,⟨e.2.val/D[jf e.1].cols.length,
        (Nat.div_lt_iff_lt_mul (hcols _)).2 (lt_of_lt_of_eq e.2.2 (hcnt e.1))⟩,
        ⟨e.2.val%D[jf e.1].cols.length,Nat.mod_lt _ (hcols _)⟩⟩
    have hbound : ∀ sl : L2WSlot x hp D,
        sl.2.1.val*D[sl.1].cols.length+sl.2.2.val < D[sl.1].rows.length*D[sl.1].cols.length := by
      intro sl
      have h1 := Nat.mul_le_mul_right D[sl.1].cols.length (Nat.succ_le_of_lt sl.2.1.2)
      rw [Nat.succ_mul] at h1
      have := sl.2.2.2
      omega
    let entOf : L2WSlot x hp D → L2Entry T.jobs T.total := fun sl =>
      ⟨⟨sl.1.val,by have := sl.1.2; omega⟩,⟨sl.2.1.val*D[sl.1].cols.length+sl.2.2.val,by
        rw [hcnt]; exact hbound sl⟩⟩
    have hslot_ent : ∀ sl, slotOf (entOf sl) = sl := by
      intro sl
      have hc := hcols sl.1
      have hb := sl.2.2.2
      refine Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext ?_) (Fin.ext ?_)))
      · show (sl.2.1.val*D[sl.1].cols.length+sl.2.2.val)/D[sl.1].cols.length = sl.2.1.val
        rw [add_comm,Nat.add_mul_div_right _ _ hc,Nat.div_eq_of_lt hb,zero_add]
      · show (sl.2.1.val*D[sl.1].cols.length+sl.2.2.val)%D[sl.1].cols.length = sl.2.2.val
        rw [add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hb]
    have hent_slot : ∀ e, entOf (slotOf e) = e := by
      intro e
      refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
      show e.2.val/D[jf e.1].cols.length*D[jf e.1].cols.length+e.2.val%D[jf e.1].cols.length = e.2.val
      exact Nat.div_add_mod' _ _
    let req : L2Entry T.jobs T.total → L2Req x hp plan := fun e => (hNJ (slotOf e)).choose
    let sOf : L2Entry T.jobs T.total → Fin (outer x hp) := fun e => (hNJ (slotOf e)).choose_spec.choose
    have hspec : ∀ e sl, slotOf e = sl → ((req e).1 = l2wReqOf x hp plan D[sl.1].grp
          D[sl.1].rows[sl.2.1] D[sl.1].cols[sl.2.2] ∧
        D[sl.1].grp = l2wGroupOf x hp hn source plan hW (req e) (sOf e) ∧
        D[sl.1].rows[sl.2.1] = (req e).pair ∧ D[sl.1].cols[sl.2.2] = (req e).col) := by
      intro e sl h
      subst h
      exact (hNJ (slotOf e)).choose_spec.choose_spec
    refine ⟨req,?_,?_⟩
    · intro e
      have h1 := (hspec e _ rfl).1
      have ha : e.2.val/D[jf e.1].cols.length < D[jf e.1].rows.length := (slotOf e).2.1.2
      have hb : e.2.val%D[jf e.1].cols.length < D[jf e.1].cols.length := (slotOf e).2.2.2
      have h3 := ((hR.2 (jf e.1)).2.2.2.2.2.2.2.1 _ _ ha hb).2.2
      rw [Nat.div_add_mod'] at h3
      rw [h1]
      exact h3
    · intro ρ
      rw [frontierL2D_split_done hn source hGood hW ρ]
      let eOf : Fin (outer x hp) → L2WSlot x hp D := fun s => (hCover ρ s).exists.choose
      have heOf : ∀ s, D[(eOf s).1].grp = l2wGroupOf x hp hn source plan hW ρ s ∧
          D[(eOf s).1].rows[(eOf s).2.1] = ρ.pair ∧ D[(eOf s).1].cols[(eOf s).2.2] = ρ.col :=
        fun s => (hCover ρ s).exists.choose_spec
      have hreqE : ∀ s, req (entOf (eOf s)) = ρ := by
        intro s
        obtain ⟨h1,-⟩ := hspec (entOf (eOf s)) (eOf s) (hslot_ent _)
        apply Subtype.ext
        rw [h1,(heOf s).1,(heOf s).2.1,(heOf s).2.2]
        exact l2wm_reqOf_self hW ρ s
      have huniq : ∀ e, req e = ρ → eOf (sOf e) = slotOf e := by
        intro e he
        obtain ⟨-,h2,h3,h4⟩ := hspec e _ rfl
        rw [he] at h2 h3 h4
        exact (hCover ρ (sOf e)).unique (heOf (sOf e)) ⟨h2,h3,h4⟩
      refine Finset.sum_nbij' sOf (fun s => entOf (eOf s)) ?_ ?_ ?_ ?_ ?_
      · intro e _; exact Finset.mem_univ _
      · intro s _; exact Finset.mem_filter.2 ⟨Finset.mem_univ _,hreqE s⟩
      · intro e he
        have he' := (Finset.mem_filter.1 he).2
        show entOf (eOf (sOf e)) = e
        rw [huniq e he',hent_slot]
      · intro s _
        show sOf (entOf (eOf s)) = s
        have h := (hspec (entOf (eOf s)) (eOf s) (hslot_ent _)).2.1
        rw [(heOf s).1,hreqE s] at h
        exact Fin.ext (congrArg L2WGroup.start h).symm
      · intro e he
        have he' := (Finset.mem_filter.1 he).2
        obtain ⟨-,hg,hrow,hcol⟩ := hspec e _ rfl
        rw [he'] at hg hrow hcol
        have hidx : (slotOf e).2.1.val*D[(slotOf e).1].cols.length+(slotOf e).2.2.val = e.2.val :=
          Nat.div_add_mod' _ _
        have hv := l2wm_value hW hPG hR (slotOf e).1 (slotOf e).2.1 (slotOf e).2.2 ρ (sOf e) hg hrow hcol
          (by rw [hidx]; exact e.2.2)
        rw [hidx] at hv
        exact hv

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierL2W_cover_done

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aFillScan` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill`: the scan `scan(M, k, st, pw, out)` (code and loop invariants)

One loop over `t < L = M+k`, position `pos = L-1-t` (descending). Registers `0 M, 1 k, 2 st, 3 pw,
4 out, 5 t, 6 L, 7 card, 8 mask, 9 rN, 10 rO, 11 nb, 12 j, 13 pos, 14 dN, 15 dO, 16 pw[pos],
17 pw[j]`. The post step zeroes `nb` unless `card = M`, and stores the five words.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def h2q3k1fScanPre : List Sm :=
  [.set 6 (v 0 +' v 1), .set 7 (k 0), .set 8 (k 0), .set 9 (k 0), .set 10 (k 0), .set 11 (k 0),
   .set 12 (k 0)]

def h2q3k1fScanBody : List Sm :=
  [.set 13 ((v 6 -' v 5) -' k 1), .ld 14 (v 2 +' v 13), .ld 15 ((v 2 +' v 6) +' v 13),
   .ld 16 (v 3 +' v 13), .cset (.lt (k 1) (v 14)) 7 (v 7 +' k 1),
   .cset (.lt (k 1) (v 14)) 8 (v 8 +' v 16), .cset (.eq (v 14) (k 3)) 9 (v 9 +' k 1),
   .cset (.eq (v 15) (k 2)) 10 (v 10 +' k 1), .ld 17 (v 3 +' v 12),
   .cset (.eq (v 14) (k 1)) 11 (v 11 +' v 17), .cset (.lt (v 14) (k 2)) 12 (v 12 +' k 1)]

def h2q3k1fScanPost : List Sm :=
  [.cset (.lt (v 7) (v 0)) 11 (k 0), .cset (.lt (v 0) (v 7)) 11 (k 0), .st (v 4) (v 7),
   .st (v 4 +' k 1) (v 8), .st (v 4 +' k 2) (v 9), .st (v 4 +' k 3) (v 10), .st (v 4 +' k 4) (v 11)]

def h2q3k1fScan : Stmt :=
  smStmt h2q3k1fScanPre ;; (Stmt.for 5 (v 6) (smStmt h2q3k1fScanBody) ;; smStmt h2q3k1fScanPost)

/-- The `(j, nb)` pair of the scan after `t` steps (`dN p` is the normal digit at `p`). -/
def h2q3k1fJNb (L : ℕ) (dN : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | t+1 => if dN (L-t-1) < 2 then ((h2q3k1fJNb L dN t).1+1,
      if dN (L-t-1) = 1 then (h2q3k1fJNb L dN t).2 + 2^(h2q3k1fJNb L dN t).1 else (h2q3k1fJNb L dN t).2)
    else h2q3k1fJNb L dN t

/-- The counters `(card, mask, rare N, rare O)` of the scan after `t` steps. -/
def h2q3k1fCnts (L : ℕ) (dN dO pwv : ℕ → ℕ) : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (0, 0, 0, 0)
  | t+1 =>
    ((h2q3k1fCnts L dN dO pwv t).1 + (if 1 < dN (L-t-1) then 1 else 0),
     (h2q3k1fCnts L dN dO pwv t).2.1 + (if 1 < dN (L-t-1) then pwv (L-t-1) else 0),
     (h2q3k1fCnts L dN dO pwv t).2.2.1 + (if dN (L-t-1) = 3 then 1 else 0),
     (h2q3k1fCnts L dN dO pwv t).2.2.2 + (if dO (L-t-1) = 2 then 1 else 0))

def h2q3k1fDig (μ : ℕ → ℤ) (a p : ℕ) : ℕ := (μ (a+p)).toNat

section

variable (E : SmEnv)

theorem h2q3k1fJNb_le (L : ℕ) (dN : ℕ → ℕ) (t : ℕ) : (h2q3k1fJNb L dN t).1 ≤ t := by
  induction t with
  | zero => simp [h2q3k1fJNb]
  | succ t ih =>
    simp only [h2q3k1fJNb]
    split_ifs <;> first | omega | (simp; omega) | simp | skip

theorem h2q3k1fScan_iter (M k st pw out : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hpw : ∀ p < M+k+1, (μ (pw+p)).toNat = 2^p) (hdN : ∀ p < M+k, (μ (st+p)).toNat < 4) :
    ∀ j ≤ M+k, (smIter E h2q3k1fScanBody 5 (smRun E h2q3k1fScanPre (m3init [M, k, st, pw, out] μ r0)) j).ρ 0 = M ∧
      (smIter E h2q3k1fScanBody 5 (smRun E h2q3k1fScanPre (m3init [M, k, st, pw, out] μ r0)) j).ρ 1 = k ∧
      (smIter E h2q3k1fScanBody 5 (smRun E h2q3k1fScanPre (m3init [M, k, st, pw, out] μ r0)) j).ρ 2 = st ∧
      (smIter E h2q3k1fScanBody 5 (smRun E h2q3k1fScanPre (m3init [M, k, st, pw, out] μ r0)) j).ρ 3 = pw ∧
      (smIter E h2q3k1fScanBody 5 (smRun E h2q3k1fScanPre (m3init [M, k, st, pw, out] μ r0)) j).ρ 4 = out ∧
      (smIter E h2q3k1fScanBody 5 (smRun E h2q3k1fScanPre (m3init [M, k, st, pw, out] μ r0)) j).ρ 5 = j ∧
      (smIter E h2q3k1fScanBody 5 (smRun E h2q3k1fScanPre (m3init [M, k, st, pw, out] μ r0)) j).ρ 6 = M+k ∧
      (smIter E h2q3k1fScanBody 5 (smRun E h2q3k1fScanPre (m3init [M, k, st, pw, out] μ r0)) j).ρ 7 =
        (h2q3k1fCnts (M+k) (h2q3k1fDig μ st) (h2q3k1fDig μ (st+(M+k))) (h2q3k1fDig μ pw) j).1 ∧
      (smIter E h2q3k1fScanBody 5 (smRun E h2q3k1fScanPre (m3init [M, k, st, pw, out] μ r0)) j).ρ 8 =
        (h2q3k1fCnts (M+k) (h2q3k1fDig μ st) (h2q3k1fDig μ (st+(M+k))) (h2q3k1fDig μ pw) j).2.1 ∧
      (smIter E h2q3k1fScanBody 5 (smRun E h2q3k1fScanPre (m3init [M, k, st, pw, out] μ r0)) j).ρ 9 =
        (h2q3k1fCnts (M+k) (h2q3k1fDig μ st) (h2q3k1fDig μ (st+(M+k))) (h2q3k1fDig μ pw) j).2.2.1 ∧
      (smIter E h2q3k1fScanBody 5 (smRun E h2q3k1fScanPre (m3init [M, k, st, pw, out] μ r0)) j).ρ 10 =
        (h2q3k1fCnts (M+k) (h2q3k1fDig μ st) (h2q3k1fDig μ (st+(M+k))) (h2q3k1fDig μ pw) j).2.2.2 ∧
      (smIter E h2q3k1fScanBody 5 (smRun E h2q3k1fScanPre (m3init [M, k, st, pw, out] μ r0)) j).ρ 11 =
        (h2q3k1fJNb (M+k) (h2q3k1fDig μ st) j).2 ∧
      (smIter E h2q3k1fScanBody 5 (smRun E h2q3k1fScanPre (m3init [M, k, st, pw, out] μ r0)) j).ρ 12 =
        (h2q3k1fJNb (M+k) (h2q3k1fDig μ st) j).1 ∧
      (smIter E h2q3k1fScanBody 5 (smRun E h2q3k1fScanPre (m3init [M, k, st, pw, out] μ r0)) j).μ = μ ∧
      (smIter E h2q3k1fScanBody 5 (smRun E h2q3k1fScanPre (m3init [M, k, st, pw, out] μ r0)) j).r = r0 := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [smIter, smRun, m3init, Sm.step, slEv, Function.update_apply, h2q3k1fScanPre, h2q3k1fCnts,
      h2q3k1fJNb]
  | succ j ih =>
    intro hj
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hm, hr'⟩ := ih (by omega)
    simp only [smIter]
    generalize smIter E h2q3k1fScanBody 5 (smRun E h2q3k1fScanPre (m3init [M, k, st, pw, out] μ r0)) j = s at *
    have hpos : M + k - j - 1 < M + k := by omega
    have hjn := h2q3k1fJNb_le (M+k) (h2q3k1fDig μ st) j
    have hpj := hpw (h2q3k1fJNb (M+k) (h2q3k1fDig μ st) j).1 (by omega)
    have hcases : ∀ x : ℕ, x < 4 → x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := fun x hx => by omega
    rcases hcases (μ (st+(M+k-j-1))).toNat (hdN _ hpos) with hx | hx | hx | hx
    all_goals by_cases hy : (μ (st+(M+k)+(M+k-j-1))).toNat = 2
    all_goals simp only [smRun, h2q3k1fScanBody, Sm.step, slEv, Function.update_apply, h0, h1, h2, h3, h4,
      h5, h6, h7, h8, h9, h10, h11, h12, hm, hr', Cn.b, hx, hy, h2q3k1fCnts, h2q3k1fJNb,
      h2q3k1fDig, Nat.reduceEqDiff, ↓reduceIte, Nat.reduceLT, decide_true, decide_false, Int.toNat_natCast,
      Nat.not_lt_zero, Nat.lt_irrefl, hpj, ite_true, ite_false, Bool.false_eq_true, Nat.one_lt_ofNat]
    all_goals (try simp)

theorem h2q3k1fJNb_lt (L : ℕ) (dN : ℕ → ℕ) (t : ℕ) :
    (h2q3k1fJNb L dN t).2 < 2^(h2q3k1fJNb L dN t).1 := by
  induction t with
  | zero => simp [h2q3k1fJNb]
  | succ t ih =>
    simp only [h2q3k1fJNb]
    split_ifs <;> first | omega | (rw [pow_succ]; omega)

theorem h2q3k1fCnts_mask (L : ℕ) (dN dO pwv : ℕ → ℕ) (hp : ∀ p < L, pwv p = 2^p) (t : ℕ) (ht : t ≤ L) :
    (h2q3k1fCnts L dN dO pwv t).2.1 + 2^(L-t) ≤ 2^L := by
  induction t with
  | zero => simp [h2q3k1fCnts]
  | succ t ih =>
    have ih := ih (by omega)
    have e : 2^(L-t) = 2*2^(L-t-1) := by rw [← pow_succ']; congr 1; omega
    simp only [h2q3k1fCnts]
    rw [hp _ (by omega), show L-(t+1) = L-t-1 by omega]
    split_ifs <;> omega

theorem h2q3k1fCnts_le (L : ℕ) (dN dO pwv : ℕ → ℕ) (t : ℕ) :
    (h2q3k1fCnts L dN dO pwv t).1 ≤ t ∧ (h2q3k1fCnts L dN dO pwv t).2.2.1 ≤ t ∧
      (h2q3k1fCnts L dN dO pwv t).2.2.2 ≤ t := by
  induction t with
  | zero => simp [h2q3k1fCnts]
  | succ t ih =>
    simp only [h2q3k1fCnts]
    split_ifs <;> omega

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aFillScanRun` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill`: the scan, side conditions, cost and `IMeets`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable (E : SmEnv) {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 1600000 in
theorem h2q3k1fScan_ok {B : ℕ} (M k st pw out : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hpw : ∀ p < M+k+1, (μ (pw+p)).toNat = 2^p) (hdN : ∀ p < M+k, (μ (st+p)).toNat < 4)
    (hz : ∀ i < 2*(M+k), 0 ≤ μ (st+i)) (hpz : ∀ p < M+k+1, 0 ≤ μ (pw+p))
    (hst : st+2*(M+k) ≤ lim.space) (hps : pw+(M+k+1) ≤ lim.space) (hsB : lim.space ≤ B)
    (hpowB : 2^(M+k+1) ≤ B) (h100 : 100 ≤ B)
    (hrs : ∀ i < 2*(M+k), ((st+i : ℕ) : ℤ) ∈ r0) (hrp : ∀ i < M+k+1, ((pw+i : ℕ) : ℤ) ∈ r0) :
    ∀ j < M+k, smOk E lim P d B h2q3k1fScanBody
      (smIter E h2q3k1fScanBody 5 (smRun E h2q3k1fScanPre (m3init [M, k, st, pw, out] μ r0)) j) := by
  intro j hj
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hm, hr'⟩ :=
    h2q3k1fScan_iter E M k st pw out μ r0 hpw hdN j hj.le
  generalize smIter E h2q3k1fScanBody 5 (smRun E h2q3k1fScanPre (m3init [M, k, st, pw, out] μ r0)) j = s at *
  have hmask := h2q3k1fCnts_mask (M+k) (h2q3k1fDig μ st) (h2q3k1fDig μ (st+(M+k))) (h2q3k1fDig μ pw)
    (fun p hp => hpw p (by omega)) j hj.le
  have hle := h2q3k1fCnts_le (M+k) (h2q3k1fDig μ st) (h2q3k1fDig μ (st+(M+k))) (h2q3k1fDig μ pw) j
  have hjn := h2q3k1fJNb_le (M+k) (h2q3k1fDig μ st) j
  have hjl := h2q3k1fJNb_lt (M+k) (h2q3k1fDig μ st) j
  have hpj := hpw (h2q3k1fJNb (M+k) (h2q3k1fDig μ st) j).1 (by omega)
  have hpp := hpw (M+k-j-1) (by omega)
  have hpos : M + k - j - 1 < M + k := by omega
  have hpow1 : 2^(M+k) ≤ B := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hpowB
  have hpow2 : 2^(h2q3k1fJNb (M+k) (h2q3k1fDig μ st) j).1 * 2 ≤ 2^(M+k) := by
    rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpw2 : 2^(M+k-j-1) ≤ 2^(M+k-j) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hrN := hrs (M+k-j-1) (by omega)
  have hrO : ((st+(M+k)+(M+k-j-1) : ℕ) : ℤ) ∈ r0 := by
    have := hrs (M+k+(M+k-j-1)) (by omega); rwa [← Nat.add_assoc] at this
  have hzO : 0 ≤ μ (st+(M+k)+(M+k-j-1)) := by
    have := hz (M+k+(M+k-j-1)) (by omega); rwa [← Nat.add_assoc] at this
  have hzN : 0 ≤ μ (st+(M+k-j-1)) := by have := hz (M+k-j-1) (by omega); exact this
  have hcases : ∀ x : ℕ, x < 4 → x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := fun x hx => by omega
  rcases hcases (μ (st+(M+k-j-1))).toNat (hdN _ hpos) with hx | hx | hx | hx
  all_goals by_cases hy : (μ (st+(M+k)+(M+k-j-1))).toNat = 2
  all_goals simp only [smOk, h2q3k1fScanBody, Sm.ok, Sm.step, slRok, slEv, Function.update_apply, h0, h1, h2, h3,
    h4, h5, h6, h7, h8, h9, h10, h11, h12, hm, hr', Cn.b, Cn.ok, hx, hy, Nat.reduceEqDiff, ↓reduceIte,
    Nat.reduceLT, decide_true, decide_false, Int.toNat_natCast, Nat.not_lt_zero, Nat.lt_irrefl,
    ite_true, ite_false, Bool.false_eq_true, Nat.one_lt_ofNat, Nat.lt_irrefl, hpj, true_implies]
  all_goals and_intros
  all_goals try first | trivial | omega | (intro h; exact h.elim) | exact hrp _ (by omega) |
    exact hpz _ (by omega)
  all_goals try (intro _; and_intros <;> first | trivial | omega)

/-- The five scan values. -/
def h2q3k1fScanVals (μ : ℕ → ℤ) (M k st pw : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  let c := h2q3k1fCnts (M+k) (h2q3k1fDig μ st) (h2q3k1fDig μ (st+(M+k))) (h2q3k1fDig μ pw) (M+k)
  (c.1, c.2.1, c.2.2.1, c.2.2.2, if c.1 = M then (h2q3k1fJNb (M+k) (h2q3k1fDig μ st) (M+k)).2 else 0)

/-- The memory after the five stores. -/
def h2q3k1fScanMem (μ : ℕ → ℤ) (out : ℕ) (v : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ → ℤ :=
  Function.update (Function.update (Function.update (Function.update (Function.update μ out (v.1 : ℤ))
    (out+1) (v.2.1 : ℤ)) (out+2) (v.2.2.1 : ℤ)) (out+3) (v.2.2.2.1 : ℤ)) (out+4) (v.2.2.2.2 : ℤ)

theorem h2q3k1fScan_cost (M k st pw out : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) :
    m3cost E h2q3k1fScanPre h2q3k1fScanBody h2q3k1fScanPost 5 (v 6) (M+k)
      (m3init [M, k, st, pw, out] μ r0) = 84*(M+k)+57 := by
  unfold m3cost
  simp [smCost, Sm.cost, Expr.cost, h2q3k1fScanBody, h2q3k1fScanPre, h2q3k1fScanPost, Finset.sum_const,
    Cn.cost, Sm.step, slEv]
  omega

theorem h2q3k1fScan_imeets (E : SmEnv) {B p : ℕ} (hB : (B : ℤ) ≤ lim.word)
    (hp : P[p]? = some h2q3k1fScan) (M k st pw out : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hpw : ∀ p < M+k+1, (μ (pw+p)).toNat = 2^p) (hdN : ∀ p < M+k, (μ (st+p)).toNat < 4)
    (hz : ∀ i < 2*(M+k), 0 ≤ μ (st+i)) (hpz : ∀ p < M+k+1, 0 ≤ μ (pw+p))
    (hst : st+2*(M+k) ≤ lim.space) (hps : pw+(M+k+1) ≤ lim.space) (hos : out+5 ≤ lim.space)
    (hsB : lim.space ≤ B) (hpowB : 2^(M+k+1) ≤ B) (h100 : 100 ≤ B)
    (hrs : ∀ i < 2*(M+k), ((st+i : ℕ) : ℤ) ∈ r0) (hrp : ∀ i < M+k+1, ((pw+i : ℕ) : ℤ) ∈ r0) :
    IMeets lim P p d [(M : ℤ),(k : ℤ),(st : ℤ),(pw : ℤ),(out : ℤ)] μ r0 (84*(M+k)+57)
      fun ret μ' r' => μ' = h2q3k1fScanMem μ out (h2q3k1fScanVals μ M k st pw) ∧ r0 ⊆ r' ∧
        ∀ i < 5, ((out+i : ℕ) : ℤ) ∈ r' := by
  have hit := h2q3k1fScan_iter E M k st pw out μ r0 hpw hdN
  have hok := h2q3k1fScan_ok E (lim := lim) (P := P) (d := d) (B := B) M k st pw out μ r0 hpw hdN hz hpz hst hps
    hsB hpowB h100 hrs hrp
  have hLB : M+k ≤ B := le_trans (Nat.le_of_lt Nat.lt_two_pow_self |>.trans (Nat.pow_le_pow_right (by norm_num) (by omega))) hpowB
  refine (m3proc3_imeets (d := d) E hB h2q3k1fScanPre h2q3k1fScanPost h2q3k1fScanBody 5 (v 6)
    (M+k) [M, k, st, pw, out] μ r0 hp ?_ ?_ ?_ hok ?_ ?_).mono (by rw [h2q3k1fScan_cost]) ?_
  · simp [smOk, h2q3k1fScanPre, Sm.ok, slRok, Sm.step, slEv, m3init]
    omega
  · simp [h2q3k1fScanBody, Sm.dest]
  · intro j hj
    obtain ⟨-, -, -, -, -, -, h6, -⟩ := hit j hj
    simp only [slRok, slEv, h6]; exact ⟨trivial, trivial⟩
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hm, hr'⟩ := hit (M+k) le_rfl
    generalize smIter E h2q3k1fScanBody 5 (smRun E h2q3k1fScanPre (m3init [M, k, st, pw, out] μ r0)) (M+k) = s at *
    have hle := h2q3k1fCnts_le (M+k) (h2q3k1fDig μ st) (h2q3k1fDig μ (st+(M+k))) (h2q3k1fDig μ pw) (M+k)
    have hmask := h2q3k1fCnts_mask (M+k) (h2q3k1fDig μ st) (h2q3k1fDig μ (st+(M+k))) (h2q3k1fDig μ pw)
      (fun p hp => hpw p (by omega)) (M+k) le_rfl
    have hpow1 : 2^(M+k) ≤ B := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hpowB
    generalize (h2q3k1fCnts (M + k) (h2q3k1fDig μ st) (h2q3k1fDig μ (st + (M + k))) (h2q3k1fDig μ pw) (M + k)).1 = c at *
    rcases lt_trichotomy c M with hc | hc | hc
    · have hc2 : ¬ M < c := by omega
      simp [smOk, h2q3k1fScanPost, Sm.ok, Sm.step, slRok, slEv, Function.update_apply, h7, h8, h9, h10,
        h11, h4, h0, Cn.ok, Cn.b, hc, hc2]
      omega
    · subst hc
      simp [smOk, h2q3k1fScanPost, Sm.ok, Sm.step, slRok, slEv, Function.update_apply, h7, h8, h9, h10,
        h11, h4, h0, Cn.ok, Cn.b]
      omega
    · have hc2 : ¬ c < M := by omega
      simp [smOk, h2q3k1fScanPost, Sm.ok, Sm.step, slRok, slEv, Function.update_apply, h7, h8, h9, h10,
        h11, h4, h0, Cn.ok, Cn.b, hc, hc2]
      omega
  · exact le_trans (by exact_mod_cast hLB) hB
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨h0, h1', h2', h3', h4, h5, h6, h7, h8, h9, h10, h11, h12, hm, hr'⟩ := hit (M+k) le_rfl
    simp only [m3fin] at h2 h3 ⊢
    generalize smIter E h2q3k1fScanBody 5 (smRun E h2q3k1fScanPre (m3init [M, k, st, pw, out] μ r0)) (M+k) = s at *
    simp only [h2q3k1fScanVals, h2q3k1fScanMem]
    generalize (h2q3k1fCnts (M + k) (h2q3k1fDig μ st) (h2q3k1fDig μ (st + (M + k))) (h2q3k1fDig μ pw) (M + k)).1 = c at *
    refine ⟨?_, ?_, ?_⟩
    · rcases lt_trichotomy c M with hc | hc | hc
      · have hc2 : ¬ M < c := by omega
        rw [h2]; simp [smRun, h2q3k1fScanPost, Sm.step, slEv, Function.update_apply, h7, h8, h9, h10, h11, h4,
          h0, hm, Cn.b, hc, hc2, hc.ne]
      · subst hc
        rw [h2]; simp [smRun, h2q3k1fScanPost, Sm.step, slEv, Function.update_apply, h7, h8, h9, h10, h11, h4,
          h0, hm, Cn.b]
      · have hc2 : ¬ c < M := by omega
        rw [h2]; simp [smRun, h2q3k1fScanPost, Sm.step, slEv, Function.update_apply, h7, h8, h9, h10, h11, h4,
          h0, hm, Cn.b, hc, hc2, hc.ne']
    all_goals
      have hr3 : (smRun E h2q3k1fScanPost s).r = insert ((out+4 : ℕ) : ℤ) (insert ((out+3 : ℕ) : ℤ)
          (insert ((out+2 : ℕ) : ℤ) (insert ((out+1 : ℕ) : ℤ) (insert (out : ℤ) r0)))) := by
        by_cases hh : s.ρ 7 < s.ρ 0 <;>
        simp [hh, smRun, h2q3k1fScanPost, Sm.step, slEv, Function.update_apply, h4, hr', Cn.b, apply_ite (fun f : ℕ → ℕ => f 4), apply_ite (fun f : ℕ → ℕ => f 0), apply_ite (fun f : ℕ → ℕ => f 7)]
      rw [hr3] at h3
    · intro z hz
      exact h3 (by simp [hz])
    · intro i hi
      apply h3
      interval_cases i <;> simp

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aFillScanMath` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill`: the scan counters and the outer-site bits (math only)

`h2q3k1fJNb` is the fold of the descending scan; `h2q3k1f_jnb_eq` identifies its second component
with the sum over the list of outer positions (`retainedIndices` of the complement).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- One scan step. -/
def h2q3k1fStep {α : Type} (o : α → Prop) [DecidablePred o] (bit : α → ℕ) (s : ℕ × ℕ) (p : α) : ℕ × ℕ :=
  if o p then (s.1+1, s.2 + bit p * 2^s.1) else s

theorem h2q3k1f_foldl {α : Type} (o : α → Prop) [DecidablePred o] (bit : α → ℕ) (l : List α) :
    ∀ c n0 : ℕ, l.foldl (h2q3k1fStep o bit) (c, n0) =
      (c + (l.filter (fun p => decide (o p))).length,
       n0 + ∑ i ∈ Finset.range (l.filter (fun p => decide (o p))).length,
         ((l.filter (fun p => decide (o p))).map bit).getD i 0 * 2^(c+i)) := by
  induction l with
  | nil => intro c n0; simp
  | cons p l ih =>
    intro c n0
    by_cases h : o p
    · simp only [List.foldl_cons, h2q3k1fStep, h, ite_true, List.filter_cons, decide_true, List.length_cons,
        List.map_cons]
      rw [ih, Finset.sum_range_succ']
      simp only [Prod.mk.injEq, List.getD_cons_succ, List.getD_cons_zero]
      constructor
      · omega
      · rw [show c + 1 = c + 1 from rfl]
        have : ∀ i, 2^(c+(i+1)) = 2^(c+1+i) := fun i => by congr 1; omega
        simp only [this, Nat.add_zero, pow_zero, mul_one]
        ring_nf
    · simp [List.foldl_cons, h2q3k1fStep, h, List.filter_cons, ih]

/-- The scan order: positions `L-1, …, 0`. -/
def h2q3k1fRev (L : ℕ) : List (Fin L) := (List.finRange L).reverse

theorem h2q3k1fRev_get (L t : ℕ) (ht : t < L) :
    (h2q3k1fRev L)[t]? = some ⟨L-t-1, by omega⟩ := by
  unfold h2q3k1fRev
  rw [List.getElem?_reverse (by simpa using ht)]
  simp
  rw [List.getElem?_eq_getElem (by simp; omega)]
  simp only [List.getElem_finRange, Option.some.injEq]
  exact Fin.ext (by simp; omega)

theorem h2q3k1f_jnb_eq (L : ℕ) (d : ℕ → ℕ) :
    ∀ t ≤ L, h2q3k1fJNb L d t = ((h2q3k1fRev L).take t).foldl
      (h2q3k1fStep (fun p : Fin L => d p.val < 2) (fun p => if d p.val = 1 then 1 else 0)) (0, 0) := by
  intro t
  induction t with
  | zero => intro _; simp [h2q3k1fJNb]
  | succ t ih =>
    intro ht
    have ih' := ih (by omega)
    rw [List.take_add_one, h2q3k1fRev_get L t (by omega)]
    simp only [Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih']
    simp only [h2q3k1fJNb, h2q3k1fStep]
    rw [ih']
    split_ifs <;> simp_all

theorem h2q3k1f_nbits (M k : ℕ) (N : Fin (M+k) → Fin 4) (d : ℕ → ℕ)
    (hd : ∀ p : Fin (M+k), d p.val = (N p).val)
    (hc : (alignedNormalPrivate N).card = M) :
    (h2q3k1fJNb (M+k) d (M+k)).2 = h2q3k1aBits (fun j : Fin k =>
      decide (N (binaryLocatorIndex M k ⟨alignedNormalPrivate N, hc⟩ (.inr j)) = 1)) := by
  classical
  have hlen : (retainedIndices (alignedNormalPrivate N)ᶜ).length = k := by
    rw [retainedIndices_length, Finset.card_compl]; simp [hc]
  have hret : retainedIndices (alignedNormalPrivate N)ᶜ =
      (h2q3k1fRev (M+k)).filter (fun p => decide (d p.val < 2)) := by
    unfold retainedIndices h2q3k1fRev
    rw [List.filter_reverse]
    congr 1
    refine List.filter_congr fun p _ => ?_
    simp only [Finset.mem_compl, alignedNormalPrivate, Finset.mem_filter, Finset.mem_univ, true_and, hd]
    have := (N p).isLt
    have h2 : (N p) = 2 ↔ (N p).val = 2 := by simp [Fin.ext_iff]
    have h3 : (N p) = 3 ↔ (N p).val = 3 := by simp [Fin.ext_iff]
    by_cases h : (N p).val < 2
    · simp [h, h2, h3]; omega
    · simp [h, h2, h3]; omega
  rw [h2q3k1f_jnb_eq (M+k) d (M+k) le_rfl, List.take_of_length_le (by simp [h2q3k1fRev]),
    h2q3k1f_foldl]
  simp only [zero_add]
  rw [← hret]
  simp only [hlen, h2q3k1aBits]
  rw [← Fin.sum_univ_eq_sum_range (fun i => ((((retainedIndices (alignedNormalPrivate N)ᶜ)).map
    (fun p : Fin (M+k) => if d p.val = 1 then 1 else 0)).getD i 0) * 2^i) k]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : j.val < (retainedIndices (alignedNormalPrivate N)ᶜ).length := by omega
  have e1 : binaryLocatorIndex M k ⟨alignedNormalPrivate N, hc⟩ (.inr j) =
      (retainedIndices (alignedNormalPrivate N)ᶜ).get ⟨j.val, hj⟩ := rfl
  simp only [e1]
  rw [List.getD_eq_getElem?_getD]
  simp only [List.getElem?_map, List.get_eq_getElem, List.getElem?_eq_getElem hj, Option.map_some,
    Option.getD_some, hd]
  by_cases h : (N (retainedIndices (alignedNormalPrivate N)ᶜ)[j.val]).val = 1
  · have h' : N (retainedIndices (alignedNormalPrivate N)ᶜ)[j.val] = 1 := Fin.ext h
    simp [h, h']
  · have h' : ¬ N (retainedIndices (alignedNormalPrivate N)ᶜ)[j.val] = 1 := fun hh => h (by simp [hh])
    simp [h, h']

theorem h2q3k1f_cnts_eq (L : ℕ) (dN dO pwv : ℕ → ℕ) (t : ℕ) :
    h2q3k1fCnts L dN dO pwv t =
      (∑ q ∈ Finset.range t, if 1 < dN (L-q-1) then 1 else 0,
       ∑ q ∈ Finset.range t, if 1 < dN (L-q-1) then pwv (L-q-1) else 0,
       ∑ q ∈ Finset.range t, if dN (L-q-1) = 3 then 1 else 0,
       ∑ q ∈ Finset.range t, if dO (L-q-1) = 2 then 1 else 0) := by
  induction t with
  | zero => simp [h2q3k1fCnts]
  | succ t ih => simp only [h2q3k1fCnts, ih, Finset.sum_range_succ]

theorem h2q3k1f_sum_rev (L : ℕ) (g : ℕ → ℕ) :
    ∑ q ∈ Finset.range L, g (L-q-1) = ∑ i : Fin L, g i.val := by
  rw [Fin.sum_univ_eq_sum_range g L, ← Finset.sum_range_reflect g L]
  exact Finset.sum_congr rfl fun q _ => by congr 1; omega

theorem h2q3k1f_cnts_final (L : ℕ) (N : Fin L → Fin 4) (O : Fin L → Fin 3) (dN dO pwv : ℕ → ℕ)
    (hN : ∀ p : Fin L, dN p.val = (N p).val) (hO : ∀ p : Fin L, dO p.val = (O p).val)
    (hp : ∀ p : Fin L, pwv p.val = 2^p.val) :
    (h2q3k1fCnts L dN dO pwv L).1 = (alignedNormalPrivate N).card ∧
    (h2q3k1fCnts L dN dO pwv L).2.1 = h2q3k1aMask (alignedNormalPrivate N) ∧
    (h2q3k1fCnts L dN dO pwv L).2.2.1 = (alignedNormalRare N).card ∧
    (h2q3k1fCnts L dN dO pwv L).2.2.2 = (alignedOppositeRare O).card := by
  rw [h2q3k1f_cnts_eq]
  simp only
  rw [h2q3k1f_sum_rev L (fun p => if 1 < dN p then 1 else 0),
    h2q3k1f_sum_rev L (fun p => if 1 < dN p then pwv p else 0),
    h2q3k1f_sum_rev L (fun p => if dN p = 3 then 1 else 0),
    h2q3k1f_sum_rev L (fun p => if dO p = 2 then 1 else 0)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [alignedNormalPrivate, Finset.card_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    have := (N p).isLt
    simp only [hN]
    have h2 : (N p) = 2 ↔ (N p).val = 2 := by simp [Fin.ext_iff]
    have h3 : (N p) = 3 ↔ (N p).val = 3 := by simp [Fin.ext_iff]
    by_cases h : 1 < (N p).val
    · rw [if_pos h, if_pos]; omega
    · rw [if_neg h, if_neg]; omega
  · rw [h2q3k1aMask, alignedNormalPrivate, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    have := (N p).isLt
    simp only [hN, hp]
    have h2 : (N p) = 2 ↔ (N p).val = 2 := by simp [Fin.ext_iff]
    have h3 : (N p) = 3 ↔ (N p).val = 3 := by simp [Fin.ext_iff]
    by_cases h : 1 < (N p).val
    · rw [if_pos h, if_pos]; omega
    · rw [if_neg h, if_neg]; omega
  · rw [alignedNormalRare, Finset.card_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [hN, Fin.ext_iff]; rfl
  · rw [alignedOppositeRare, Finset.card_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [hO, Fin.ext_iff]; rfl

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aFillScanDone` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill`: the scan helper `h2Q3K1a2_fScan_done`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

/-- A call-free environment. -/
def h2q3k1fE0 : SmEnv where
  O _ _ _ := 0
  Mf _ _ μ := μ
  Rf _ _ r := r
  Tc _ _ := 0

theorem h2q3k1fScan_spec (A : H2Q3K1a2Addr) (P : Program) (hp : P[A.a1]? = some h2q3k1fScan) :
    H2Q3K1a2ScanSpec 150 A P := by
  intro lim d M k st pw out u mem live hS hd hw hWord hSeg hdPw hst hps hos hout1 hout2
  have hsw := hS.space_le
  have h100 := hS.const_le
  obtain ⟨hW1, hW2⟩ := hWord
  set B := lim.word.toNat with hBdef
  have hBw : (B : ℤ) = lim.word := Int.toNat_of_nonneg (by omega)
  have hsB : lim.space ≤ B := by omega
  have hpowB : 2^(M+k+1) ≤ B := by omega
  have hB100 : 100 ≤ B := by omega
  have hpwv : ∀ p < M+k+1, (mem (pw+p)).toNat = 2^p := fun p hp => by
    have := hSeg p (by simp [powList]; omega)
    rw [this]; simp [powList]; rfl
  have hdN : ∀ p < M+k, (mem (st+p)).toNat < 4 := fun p hp => by
    have := (hW1 ⟨p, hp⟩).1
    rw [this, Int.toNat_natCast]; exact (u.1 _).isLt
  have hz : ∀ i < 2*(M+k), 0 ≤ mem (st+i) := fun i hi => by
    by_cases h : i < M+k
    · have := (hW1 ⟨i, h⟩).1; rw [this]; positivity
    · have := (hW1 ⟨i-(M+k), by omega⟩).2
      rw [show st+i = st+(M+k)+(i-(M+k)) by omega, this]; positivity
  have hpz : ∀ p < M+k+1, 0 ≤ mem (pw+p) := fun p hp => by
    have := hpwv p hp
    by_contra h
    have h' : mem (pw+p) < 0 := not_le.mp h
    have : (mem (pw+p)).toNat = 0 := by omega
    have := Nat.two_pow_pos p; omega
  have hm := h2q3k1fScan_imeets (lim := lim) (P := P) (d := d) h2q3k1fE0 (B := B) hBw.le hp M k st pw out mem live
    hpwv hdN hz hpz hst hps hos hsB hpowB hB100
    (fun i hi => by have := hW2 i (by positivity) (by exact_mod_cast hi); simpa using this)
    (fun i hi => by have := hdPw i (by positivity) (by exact_mod_cast hi); simpa using this)
  refine hm.mono (by nlinarith) ?_
  rintro ret μ' r' ⟨h1, h2, h3⟩
  have hv : h2q3k1fScanVals mem M k st pw = (((alignedNormalPrivate u.1).card, h2q3k1aMask (alignedNormalPrivate u.1),
      (alignedNormalRare u.1).card, (alignedOppositeRare u.2).card, h2q3k1a2NBits u.1)) := by
    have hN : ∀ p : Fin (M+k), h2q3k1fDig mem st p.val = (u.1 p).val := fun p => by
      have := (hW1 p).1; unfold h2q3k1fDig; rw [this, Int.toNat_natCast]
    have hO : ∀ p : Fin (M+k), h2q3k1fDig mem (st+(M+k)) p.val = (u.2 p).val := fun p => by
      have := (hW1 p).2; unfold h2q3k1fDig; rw [this, Int.toNat_natCast]
    have hP : ∀ p : Fin (M+k), h2q3k1fDig mem pw p.val = 2^p.val := fun p => by
      unfold h2q3k1fDig; exact hpwv p.val (by omega)
    obtain ⟨c1, c2, c3, c4⟩ := h2q3k1f_cnts_final (M+k) u.1 u.2 _ _ _ hN hO hP
    unfold h2q3k1fScanVals h2q3k1a2NBits
    simp only [c1, c2, c3, c4]
    by_cases hc : (alignedNormalPrivate u.1).card = M
    · rw [dif_pos hc, if_pos hc, h2q3k1f_nbits M k u.1 (h2q3k1fDig mem st) hN hc]
    · rw [dif_neg hc, if_neg hc]
  rw [hv] at h1
  refine ⟨?_, h2, ?_, ?_⟩
  · intro y hy
    rw [h1]
    simp only [h2q3k1fScanMem, Function.update_apply]
    rcases hy with hy | hy
    · simp [show y ≠ out by omega, show y ≠ out+1 by omega, show y ≠ out+2 by omega,
        show y ≠ out+3 by omega, show y ≠ out+4 by omega]
    · simp [show y ≠ out by omega, show y ≠ out+1 by omega, show y ≠ out+2 by omega,
        show y ≠ out+3 by omega, show y ≠ out+4 by omega]
  · intro i hi
    rw [h1]
    simp only [h2q3k1a2Scan, List.length_cons, List.length_nil] at hi
    simp only [h2q3k1fScanMem, h2q3k1a2Scan, Function.update_apply]
    interval_cases i <;> simp
  · intro i hi0 hi1
    have := h3 i.toNat (by omega)
    have e : ((out + i.toNat : ℕ) : ℤ) = (out : ℤ) + i := by push_cast; omega
    rwa [e] at this

/-- (F-1, proved) -/
theorem h2Q3K1a2_fScan_done : type_of% @h2Q3K1a2_fScan :=
  ⟨150, ⟨{ lib := fun _ => [h2q3k1fScan]
           len := 1
           hlen := fun _ => rfl
           ent := ![0]
           spec := fun A P base hown hinst _ => by
             have h0 : A.a1 = base := by simpa using hown 0
             have e0 := hinst 0 (by simp)
             subst h0
             exact h2q3k1fScan_spec A P (by simpa using e0) }⟩⟩


end
end Frontier
end APSPResearch

end

/-! ### merged from `SelectorHighDictionarySeedPhysicalPipeline` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

set_option maxHeartbeats 3000000 in
theorem selectorHighDictionarySeedPhysicalPipeline_meets
    {lim : Limits} {P : Program}
    {d entry pPowers pPrepared pPow pDesc pSeedRaw pRecord pRows pSeed pMap pPack pScatter pFill
      pRead pOperand M k placesA placesB fr powers bits digits dst records map rowsFuel ctx binLen
      operandFuel : ℕ}
    {μ : ℕ → ℤ} {G : Type*} (sites : G → Finset (Fin ((M+k)+(M+k)))) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin ((M+k)+(M+k))) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (right : Bool) (run : ℤ) (operand : WalshOperandWords (M+k) → ℤ)
    (backing : List (ℕ × ℕ))
    (hEntry : P[entry]? = some (selectorHighDictionarySeedPoweredBody pPowers pPrepared))
    (hPowEntry : P[pPowers]? = some (selectorHighDictionaryRawPowersBody pPow))
    (hPow : P[pPow]? = some powTableBody)
    (hPrepared : P[pPrepared]? = some (selectorHighDictionarySeedPreparedRecordsBody pDesc pSeedRaw))
    (hDesc : P[pDesc]? = some (selectorHighDictionaryRawDescriptorsBody pRecord))
    (hRecord : P[pRecord]? = some selectorHighOperandRecordBody)
    (hRaw : P[pSeedRaw]? = some (selectorHighDictionarySeedRawBody pRows pSeed))
    (hSeed : P[pSeed]? = some (selectorHighDictionarySeedMappedBody pMap pScatter))
    (hMapCode : P[pMap]? = some (selectorHighDictionarySeedMapBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    (hScatter : P[pScatter]? = some (selectorHighDictionarySeedScatterBody pFill pRead))
    (hFill : P[pFill]? = some fillBody)
    (hRead : P[pRead]? = some (walshWeightedReadJobBody pOperand))
    (hDepth : d+5 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : 7 ≤ lim.word) (hRun : |run| ≤ lim.word)
    (hFr : fr ≤ lim.space) (hCtx : ctx ≤ lim.space)
    (hA : placesA+(M+k) ≤ placesB) (hB : placesB+(M+k) ≤ powers)
    (hP : powers+binLen ≤ records)
    (hBinFit : ((2^binLen : ℕ) : ℤ) ≤ lim.word)
    (hWidth : ((((M+k)+(M+k)) : ℕ) : ℤ) ≤ lim.word)
    (hCap : ((4^((M+k)+(M+k)) : ℕ) : ℤ) ≤ lim.word) :
    let L := M+k
    let ra := selectorHighDictionaryRawRadix (!right)
    let rb := selectorHighDictionaryRawRadix (!(!right))
    let count := 12^L
    let order := selectorHighDictionaryRawOrder L (!right)
    let normal := selectorHighDictionaryHalfNormal L (!right)
    let capLen := ∑ code, alignedMaskBlockSize sites cap code
    let rank := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let raw := operand ∘ selectorHighDictionaryPhysicalRawWord right
    let layout : SelectorHighDictionarySeedWrites :=
      ⟨placesA,placesB,L,powers,binLen,records,count,digits,map,dst,capLen,fr⟩
    records+7*count ≤ fr → map+count ≤ fr → digits+(L+L)*count ≤ fr → dst+capLen ≤ fr →
    Apart map count digits ((L+L)*count) →
    Apart dst capLen map count → Apart dst capLen digits ((L+L)*count) →
    Apart dst capLen records (7*count) → Apart map count records (7*count) →
    Apart digits ((L+L)*count) records (7*count) →
    (∀ x ∈ [bits,ra^L,rb^L], (x : ℤ) ≤ lim.word) →
    (∀ p n, (p,n) ∈ backing → p+n ≤ fr ∧
      ∀ q w, (q,w) ∈ layout.spans → Apart q w p n) →
    (∀ p n, (p,n) ∈ [(records,7*count),(digits,(L+L)*count),(map,count),(dst,capLen)] →
      Apart p n powers binLen) →
    (∀ mem, Seg mem placesA (powList ra L) → Seg mem placesB (powList rb L) →
      Seg mem powers (powList 2 binLen) →
      Meets lim P pRows (d+3) [L,ra^L,rb^L,placesA,placesB,ra,rb,fr,powers,bits,digits] mem rowsFuel
        (fun _ out =>
          (∀ j : Fin count, ∀ i : Fin (L+L), out (digits+(L+L)*j.val+i.val) =
            ((order j i).val : ℤ)) ∧
          ∀ z < fr, Outside digits ((L+L)*count) z → out z = mem z)) →
    (∀ i : Fin count, |raw (order i)| ≤ lim.word) →
    (∀ (i : Fin count) mem,
      (∀ j : Fin count, ∀ a : Fin (L+L), mem (digits+(L+L)*j.val+a.val) =
        ((order j a).val : ℤ)) →
      Seg mem powers (powList 2 binLen) →
      (∀ p n, (p,n) ∈ backing → ∀ off < n, mem (p+off) = μ (p+off)) →
      Meets lim P pOperand (d+6)
        (walshWeightedReadWords (selectorHighDictionaryRawNormalPtr right digits L i.val)
          (selectorHighDictionaryRawOppositePtr right digits L i.val) L right run powers ctx)
        mem operandFuel
        (fun ret out => ret = raw (order i) ∧ Kept mem out fr)) →
    Meets lim P entry d [L,ra^L,rb^L,placesA,placesB,ra,rb,fr,powers,bits,digits,dst,capLen,
      count,records,map,((L+L : ℕ) : ℤ),walshLocatorBitWord right,run,ctx,binLen] μ
      (selectorHighDictionaryRawPowersTime L binLen+
        (selectorHighDictionaryRawDescriptorsTime count+
          (rowsFuel+selectorHighDictionarySeedMappedTime (L+L) capLen count
            operandFuel+115)+125)+160)
      (fun ret out => ret = 0 ∧
        (∀ j : Fin capLen, out (dst+j.val) =
          selectorHighDictionaryStageValue sites cap normal raw 0 (rank.symm j)) ∧
        (∀ p n, (p,n) ∈ backing → ∀ off < n, out (p+off) = μ (p+off)) ∧
        Seg out powers (powList 2 binLen)) := by
  intro L ra rb count order normal capLen rank raw layout hRecords hM hDigits hDst hMD hDM hDD hDR hMR hDRaw
    hFit hBacking hBinSep hRows hValues hOperand
  have hAfit := hFit (ra^L) (by simp)
  have hBfit := hFit (rb^L) (by simp)
  have hBits := hFit bits (by simp)
  refine selectorHighDictionarySeedPoweredRecords_meets right run hEntry hPowEntry hPow
    hPrepared hDesc hRecord (by omega) hSpace hSmall hRun
    (selectorHighDictionaryRawRadix_pos _) (selectorHighDictionaryRawRadix_pos _)
    (selectorHighDictionaryRawRadix_le _) (selectorHighDictionaryRawRadix_le _)
    hA hB hP hCtx (hRecords.trans hFr) (hDigits.trans hFr) hAfit hBfit hBinFit ?_ ?_
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · intro powered described hPA hPB hPP hDescRows hPowerFrame hDescFrame
    refine (selectorHighDictionarySeedRaw_meets (d := d+2) sites cap (!right) raw hRaw
      hSeed hMapCode hPack hScatter hFill hRead hDepth hSpace hSmall hWidth hCap hFr
      hRecords hM hDigits hMD hDst hDR hDM hDD ?_ (hRows described hPA hPB hPP) hValues ?_).mono
      le_rfl ?_
    · simp only [List.mem_cons,List.not_mem_nil,or_false]
      intro x hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · intro i mem hRow hMem
      have hFrame : SelectorHighDictionarySeedFrame layout μ powered described mem :=
        ⟨hPowerFrame,hDescFrame,hMem⟩
      have hPP' : Seg mem powers (powList 2 binLen) := by
        refine hPP.congr ?_
        intro off ho
        rw [length_powList] at ho
        have hs (p n : ℕ) (ha : Apart p n powers binLen) : Outside p n (powers+off) := by
          rcases ha with hl | hr
          · exact Or.inr (by omega)
          · exact Or.inl (by omega)
        exact hMem _ (by omega)
          (hs dst capLen (hBinSep dst capLen (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact Or.inr (Or.inr (Or.inr True.intro)))))
          (hs map count (hBinSep map count (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact Or.inr (Or.inr (Or.inl True.intro)))))
          (hs digits ((L+L)*count) (hBinSep digits ((L+L)*count)
            (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact Or.inr (Or.inl True.intro))))
      have hArgs := selectorHighDictionarySeedReaderArgs_eq right run i hRecords hDR hMR
        (fun z hz hlo hhi hd hm => by
          apply hMem z hz hd hm
          change Outside digits ((L+L)*count) z
          change z < records+7*count at hhi
          rcases hDRaw with h | h
          · exact Or.inr (h.trans hlo)
          · exact Or.inl (hhi.trans_le h)) (hDescRows i.val i.isLt)
      rw [hArgs]
      exact hOperand i mem hRow hPP' (hFrame.preserveRegions backing hBacking)
    · rintro ret out ⟨hRet,hValue,hFrame⟩
      refine ⟨hRet,hValue,(SelectorHighDictionarySeedFrame.mk hPowerFrame hDescFrame
        hFrame : SelectorHighDictionarySeedFrame layout μ powered described out).preserveRegions backing hBacking,?_⟩
      refine hPP.congr ?_
      intro off ho
      rw [length_powList] at ho
      have hs (p n : ℕ) (ha : Apart p n powers binLen) : Outside p n (powers+off) := by
        rcases ha with hl | hr
        · exact Or.inr (by omega)
        · exact Or.inl (by omega)
      exact hFrame _ (by omega)
        (hs dst capLen (hBinSep dst capLen (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact Or.inr (Or.inr (Or.inr True.intro)))))
        (hs map count (hBinSep map count (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact Or.inr (Or.inr (Or.inl True.intro)))))
        (hs digits ((L+L)*count) (hBinSep digits ((L+L)*count)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact Or.inr (Or.inl True.intro))))

/- The powered entry supplies all radix-column loads used by the actual raw row decoder. -/
theorem selectorHighDictionaryRawRows_fromPowered_meets
    {lim : Limits} {P : Program}
    {d entry pInner pRow pDecode pDigit pDiv pMod pQuot L placesA placesB fr powers bits dst V binLen : ℕ}
    {μ : ℕ → ℤ} (firstNormal : Bool)
    (he : P[entry]? = some (selectorHighDictionaryRawRowsBody pInner))
    (hInner : P[pInner]? = some (selectorHighDictionaryRawRowsInnerBody pRow))
    (hRow : P[pRow]? = some (selectorHighDictionaryRawRowBody pDecode))
    (hDecode : P[pDecode]? = some (selectorHighOwnerCatalogDecodeBody pDigit))
    (hDigit : P[pDigit]? = some (selectorHighOwnerCatalogDigitBody pDiv))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+5 < lim.depth) :
    let ra := selectorHighDictionaryRawRadix firstNormal
    let rb := selectorHighDictionaryRawRadix (!firstNormal)
    let A := ra^L
    let B := rb^L
    (∀ i < L, Emod.Pre lim (ra^i) V fr) →
    (∀ i < L, Emod.Pre lim (rb^i) V fr) →
    Emod.Pre lim ra V fr → Emod.Pre lim rb V fr →
    12^L ≤ V+1 → 12^L ≤ 2^bits →
    (∀ i < L, ((ra^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word) →
    (∀ i < L, ((rb^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word) →
    (ra : ℤ)*(2 : ℤ)^bits ≤ lim.word → (rb : ℤ)*(2 : ℤ)^bits ≤ lim.word →
    Seg μ powers (powList 2 binLen) → bits ≤ binLen → powers+bits ≤ fr →
    placesA+L ≤ fr → placesB+L ≤ fr → dst+(L+L)*12^L ≤ fr →
    Apart dst ((L+L)*12^L) powers bits →
    Apart dst ((L+L)*12^L) placesA L → Apart dst ((L+L)*12^L) placesB L →
    Seg μ placesA (powList ra L) → Seg μ placesB (powList rb L) →
    Meets lim P entry d [L,A,B,placesA,placesB,ra,rb,fr,powers,bits,dst] μ
      (selectorHighDictionaryRawRowsTime A B (selectorHighDictionaryRawRowTime L V bits))
      (fun ret out => ret = 0 ∧
        (∀ j : Fin (12^L), ∀ i : Fin (L+L), out (dst+(L+L)*j.val+i.val) =
          ((selectorHighDictionaryRawOrder L firstNormal j i).val : ℤ)) ∧
        ∀ z < fr, Outside dst ((L+L)*12^L) z → out z = μ z) := by
  intro ra rb a b hPlacesA hPlacesB hRA hRB hCount hBits hWordA hWordB hFitRA hFitRB
    hPow hBin hPowFr hPA hPB hDst hSepPow hSepA hSepB hPowA hPowB
  exact selectorHighDictionaryRawRowsConcrete_meets firstNormal he hInner hRow hDecode hDigit
    hDiv hMod hQuot hDepth hPlacesA hPlacesB hRA hRB hCount hBits hWordA hWordB hFitRA hFitRB
    (selectorHighDictionaryRawPowers_prefix hPow hBin) hPowFr hPA hPB hDst hSepPow hSepA hSepB
    (selectorHighDictionaryRawPowers_read hPowA) (selectorHighDictionaryRawPowers_read hPowB)

end APSPResearch

end

/-! ### merged from `SelectorHighDictionarySeedMapInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

private def seedMapArgs : List Expr := [v 2,k 4,v 0 +' v 2 *' v 4]
private def seedMapStep (pPack : ℕ) : Stmt :=
  .call pPack seedMapArgs 5 ;; .store (v 1 +' v 4) (v 5)
private def seedMapLoop (pPack : ℕ) : Stmt :=
  .while (v 4 <' v 3) (.seq (seedMapStep pPack) (.set 4 (v 4 +' k 1)))

private theorem seedMapLoop_initialized
    {lim : Limits} {P : Program} {d t pPack : ℕ} {s : Stmt} {a b : State}
    {initial live : Set ℤ} {digitBase rankBase n count : ℤ}
    (he : P[pPack]? = some selectorHighZetaPackDigitsBody)
    (h : Exec lim P d s a b t) (hCode : s = seedMapLoop pPack)
    (hLoc : a.loc 0 = digitBase ∧ a.loc 1 = rankBase ∧ a.loc 2 = n ∧ a.loc 3 = count)
    (hStart : 0 ≤ a.loc 4) (hLive : initial ⊆ live)
    (hRows : ∀ i : ℤ, 0 ≤ i → i < count → oracleLightDenseSpan initial (digitBase+n*i) n) :
    ∃ out, OracleNativeInitializedExec lim P d s a b t live out ∧
      ∀ i : ℤ, a.loc 4 ≤ i → i < count → rankBase+i ∈ out := by
  unfold seedMapLoop at hCode
  induction h generalizing live with
  | whileFalse hs hStop =>
    cases hCode
    refine ⟨live,.whileFalse hs hStop ⟨trivial,trivial⟩,?_⟩
    change ¬ _ < _ at hStop
    intro i hi he
    exact (hStop (lt_of_le_of_lt hi (by simpa [Expr.val,hLoc.2.2.2] using he))).elim
  | @whileTrue dep a mid _ _ _ _ _ hs hOn hStep hTail _ ihTail =>
    cases hCode
    have hEnd : a.loc 4 < count := by
      change a.loc 4 < a.loc 3 at hOn
      rwa [hLoc.2.2.2] at hOn
    cases hStep with | seq hStoreCall hInc =>
    unfold seedMapStep at hStoreCall
    cases hStoreCall with | seq hCall hStore =>
    cases hCall with | @call _ _ called _ _ _ _ _ hArgs hLookup hDepth hRun =>
    rw [he,Option.some.injEq] at hLookup
    subst_vars
    have hPackReady : oracleLightDenseSpan live (digitBase+n*a.loc 4) n :=
      fun j hj hN => hLive (hRows (a.loc 4) hStart hEnd j hj hN)
    have hTrack := oracleLightHighZetaPackDigits_initialized hRun (ready := live) (by
      simpa [seedMapArgs,Expr.val,Op.eval,frame,hLoc.1,hLoc.2.2.1] using hPackReady)
    have hCall' := OracleNativeInitializedExec.call (x := 5) (r := live) hArgs
      (by simp [seedMapArgs,OracleNativeExpressionReads]) he hDepth hTrack
    cases hStore with | store ha hv haAddr =>
    cases hInc with | set hIncSafe =>
    let afterStore := insert (rankBase+a.loc 4) live
    have hStore' := OracleNativeInitializedExec.store (r := live) (d := dep) (P := P)
      ha hv haAddr ⟨trivial,trivial⟩ trivial
    have hInserted : insert ((v 1 +' v 4).val ⟨Function.update a.loc 5 (called.loc 0),called.mem⟩)
        live = afterStore := by simp [afterStore,Expr.val,Op.eval,Function.update_of_ne,hLoc.2.1]
    rw [hInserted] at hStore'
    have hOther : initial ⊆ afterStore := hLive.trans (Set.subset_insert ..)
    obtain ⟨final,hTail',hResult⟩ := ihTail (live := afterStore) rfl
      (by simpa [Expr.val,Op.eval,Function.update_of_ne] using hLoc)
      (by simp [Expr.val,Op.eval,Function.update_of_ne]; omega) hOther
    refine ⟨final,.whileTrue hs hOn ⟨trivial,trivial⟩
      (.seq (.seq hCall' hStore') (.set hIncSafe ⟨trivial,trivial⟩)) hTail',?_⟩
    intro i hi hLast
    by_cases hEq : i = a.loc 4
    · subst i
      exact hTail'.keeps (Set.mem_insert _ _)
    · exact hResult i (by simp [Expr.val,Op.eval,Function.update_of_ne]; omega) hLast
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

theorem selectorHighDictionarySeedMap_initialized
    {lim : Limits} {P : Program} {d t pPack : ℕ}
    {a b : State} {ready : Set ℤ}
    (he : P[pPack]? = some selectorHighZetaPackDigitsBody)
    (h : Exec lim P d (selectorHighDictionarySeedMapBody pPack) a b t)
    (hRows : ∀ i : ℤ, 0 ≤ i → i < a.loc 3 →
      oracleLightDenseSpan ready (a.loc 0+a.loc 2*i) (a.loc 2)) :
    ∃ out, OracleNativeInitializedExec lim P d (selectorHighDictionarySeedMapBody pPack) a b t ready out ∧
      oracleLightDenseSpan out (a.loc 1) (a.loc 3) := by
  change Exec lim P d (.seq (.seq (.set 4 (k 0)) (seedMapLoop pPack)) (.set 0 (k 0))) a b t at h
  cases h with | seq hFor hOut =>
  cases hFor with | seq hInit hLoop =>
  cases hInit with | set hInitSafe =>
  cases hOut with | set hOutSafe =>
  obtain ⟨out,hLoop',hSpan⟩ := seedMapLoop_initialized (digitBase := a.loc 0) (rankBase := a.loc 1)
    (n := a.loc 2) (count := a.loc 3) he hLoop rfl
    (by simp [Function.update_of_ne]) (by simp [Expr.val]) Set.Subset.rfl hRows
  refine ⟨out,.seq (.seq (.set hInitSafe trivial) hLoop') (.set hOutSafe trivial),?_⟩
  simpa [oracleLightDenseSpan,Expr.val] using hSpan

end APSPResearch

end

/-! ### merged from `SelectorHighDictionarySeedDecoderSetup` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- Use the generated power tables after descriptor materialization,
without an independent prepared-input assertion for the raw decoder. -/
theorem selectorHighDictionarySeedDecoder_meets
    {lim : Limits} {P : Program}
    {d entry pInner pRow pDecode pDigit pDiv pMod pQuot bits V : ℕ}
    (s : SelectorHighDictionarySeedWrites) (right : Bool)
    {powered described : ℕ → ℤ}
    (he : P[entry]? = some (selectorHighDictionaryRawRowsBody pInner))
    (hInner : P[pInner]? = some (selectorHighDictionaryRawRowsInnerBody pRow))
    (hRow : P[pRow]? = some (selectorHighDictionaryRawRowBody pDecode))
    (hDecode : P[pDecode]? = some (selectorHighOwnerCatalogDecodeBody pDigit))
    (hDigit : P[pDigit]? = some (selectorHighOwnerCatalogDigitBody pDiv))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+5 < lim.depth)
    (hCount : s.count = 12^s.L)
    (hA : s.placesA+s.L ≤ s.placesB) (hB : s.placesB+s.L ≤ s.powers)
    (hP : s.powers+s.binLen ≤ min s.records s.fr)
    (hBit : bits ≤ s.binLen)
    (hDigits : s.digits+(s.L+s.L)*s.count ≤ s.fr)
    (hSep : ∀ p n, (p,n) ∈ [(s.placesA,s.L),(s.placesB,s.L),(s.powers,s.binLen)] →
      Apart s.digits ((s.L+s.L)*s.count) p n) :
    let ra := selectorHighDictionaryRawRadix (!right)
    let rb := selectorHighDictionaryRawRadix (!(!right))
    (∀ i < s.L, Emod.Pre lim (ra^i) V s.fr) →
    (∀ i < s.L, Emod.Pre lim (rb^i) V s.fr) →
    Emod.Pre lim ra V s.fr → Emod.Pre lim rb V s.fr →
    s.count ≤ V+1 → s.count ≤ 2^bits →
    (((ra^s.L : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word) →
    (((rb^s.L : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word) →
    (ra : ℤ)*(2 : ℤ)^bits ≤ lim.word → (rb : ℤ)*(2 : ℤ)^bits ≤ lim.word →
    Seg powered s.placesA (powList ra s.L) →
    Seg powered s.placesB (powList rb s.L) →
    Seg powered s.powers (powList 2 s.binLen) →
    SameOutside powered described s.records (7*s.count) →
    Meets lim P entry d [s.L,((ra^s.L : ℕ) : ℤ),((rb^s.L : ℕ) : ℤ),s.placesA,s.placesB,
      ra,rb,s.fr,s.powers,bits,s.digits] described
      (selectorHighDictionaryRawRowsTime (ra^s.L) (rb^s.L) (selectorHighDictionaryRawRowTime s.L V bits))
      (fun _ out =>
        (∀ (j : Fin (12^s.L)) (i : Fin (s.L+s.L)),
          out (s.digits+(s.L+s.L)*j.val+i.val) =
            ((selectorHighDictionaryRawOrder s.L (!right) j i).val : ℤ)) ∧
        ∀ z < s.fr, Outside s.digits ((s.L+s.L)*s.count) z → out z = described z) := by
  intro ra rb hPlacesA hPlacesB hRA hRB hV hBits hMaxA hMaxB hFitA hFitB hSegA hSegB hBinary hFrame
  have hRec := (le_min_iff.mp hP).1
  have hFr := (le_min_iff.mp hP).2
  have liftSeg {base radix len : ℕ} (hEnd : base+len ≤ s.records)
      (hSeg : Seg powered base (powList radix len)) :
      Seg described base (powList radix len) := by
    refine hSeg.congr ?_
    intro i hi
    rw [length_powList] at hi
    exact hFrame _ (Or.inl (by omega))
  have hMax {radix : ℕ} (hr : 0 < radix) (h : (((radix^s.L : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word))
      (i : ℕ) (hi : i < s.L) : (((radix^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word) := by
    have hpow : (((radix^i : ℕ) : ℤ)) ≤ ((radix^s.L : ℕ) : ℤ) :=
      Nat.cast_le.mpr (Nat.pow_le_pow_right hr hi.le)
    exact (mul_le_mul_of_nonneg_right hpow (by positivity)).trans h
  refine (selectorHighDictionaryRawRows_fromPowered_meets (!right) he hInner hRow hDecode hDigit
    hDiv hMod hQuot hDepth hPlacesA hPlacesB hRA hRB ?_ ?_
    (hMax (selectorHighDictionaryRawRadix_pos _) hMaxA)
    (hMax (selectorHighDictionaryRawRadix_pos _) hMaxB) hFitA hFitB
    (liftSeg hRec hBinary) hBit (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_
    (liftSeg (by omega) hSegA) (liftSeg (by omega) hSegB)).mono le_rfl ?_
  · simpa only [← hCount] using hV
  · simpa only [← hCount] using hBits
  · simpa only [← hCount] using hDigits
  · rw [← hCount]
    rcases hSep s.powers s.binLen (by simp) with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)
  · simpa only [← hCount] using hSep s.placesA s.L (by simp)
  · simpa only [← hCount] using hSep s.placesB s.L (by simp)
  · intro _ out hOut
    simpa only [← hCount] using hOut.2

end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1bSdDescW` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1b `dict`, seed: the descriptors with a word-sized context

The legacy `selectorHighDictionaryRawDescriptors_meets` with `ctx ≤ lim.space` weakened to
`ctx ≤ lim.word` (it is only used to bound the record words).
-/


namespace APSPResearch
open Light

set_option maxHeartbeats 1600000 in
theorem selectorHighDictionaryRawDescriptors_meets_w
    {lim : Limits} {P : Program} {d entry pRecord rows digits L count powers ctx : ℕ}
    {μ : ℕ → ℤ} (right : Bool) (run : ℤ)
    (he : P[entry]? = some (selectorHighDictionaryRawDescriptorsBody pRecord))
    (hRecord : P[pRecord]? = some selectorHighOperandRecordBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 7 ≤ lim.word)
    (hRows : rows+7*count ≤ lim.space) (hDigits : digits+(L+L)*count ≤ lim.space)
    (hL : ((L+L : ℕ) : ℤ) ≤ lim.word) (hRun : |run| ≤ lim.word)
    (hPowers : powers ≤ lim.space) (hCtx : (ctx : ℤ) ≤ lim.word) :
    Meets lim P entry d [rows,digits,L,count,walshLocatorBitWord right,run,powers,ctx] μ
      (selectorHighDictionaryRawDescriptorsTime count)
      (fun ret out => ret = 0 ∧
        (∀ i < count, Seg out (rows+7*i)
          (walshWeightedReadWords (selectorHighDictionaryRawNormalPtr right digits L i)
            (selectorHighDictionaryRawOppositePtr right digits L i) L right run powers ctx)) ∧
        SameOutside μ out rows (7*count)) := by
  let val (i : ℕ) := walshWeightedReadWords (selectorHighDictionaryRawNormalPtr right digits L i)
    (selectorHighDictionaryRawOppositePtr right digits L i) L right run powers ctx
  let inv (seen : ℕ) (mem : ℕ → ℤ) :=
    (∀ i < seen, Seg mem (rows+7*i) (val i)) ∧ SameOutside μ mem rows (7*count)
  have hCountW : (count : ℤ) ≤ lim.word := by omega
  have hRunW := abs_le.mp hRun
  have hBit : |walshLocatorBitWord right| ≤ lim.word := by
    cases right <;> simp [walshLocatorBitWord] <;> omega
  have hBitW := abs_le.mp hBit
  apply Meets.of_body he
  unfold selectorHighDictionaryRawDescriptorsBody selectorHighDictionaryRawDescriptorsTime
  refine Ends.next (count*(selectorHighOperandRecordTime+95)+12)
    (Ends.forScratch [9,10] inv count (selectorHighOperandRecordTime+85)
      ⟨by simp,fun _ _ => rfl⟩ ?_ ?_ ?_ (by simp) (by simp) hCountW ?_) ?_
  · intro j loc mem hj invJ
    let base := digits+(L+L)*j
    have hDigitEnd := Nat.mul_le_mul_left (L+L) (Nat.succ_le_of_lt hj)
    rw [Nat.mul_succ] at hDigitEnd
    have hProductW : (((L+L)*j : ℕ) : ℤ) ≤ lim.word := by omega
    have hProductZ : ((L : ℤ)+L)*j ≤ lim.word := by exact_mod_cast hProductW
    have hProductNonneg : 0 ≤ ((L : ℤ)+L)*j := by positivity
    have hBaseW : (base : ℤ) ≤ lim.word := by unfold base; omega
    have hBaseZ : (digits : ℤ)+((L : ℤ)+L)*j ≤ lim.word := by exact_mod_cast hBaseW
    have hEndW : (base : ℤ)+L ≤ lim.word := by unfold base; omega
    have hEndZ : (digits : ℤ)+((L : ℤ)+L)*j+L ≤ lim.word := by
      exact_mod_cast (show ((digits+(L+L)*j+L : ℕ) : ℤ) ≤ lim.word by omega)
    light_set (base : ℤ) using base,Nat.cast_add,Nat.cast_mul
    have hWord : ∀ x ∈ val j, |x| ≤ lim.word := by
      unfold val walshWeightedReadWords selectorHighDictionaryRawNormalPtr selectorHighDictionaryRawOppositePtr
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [abs_of_nonneg (Int.natCast_nonneg _)]
        cases right
        · exact hBaseW
        · change ((base+L : ℕ) : ℤ) ≤ lim.word
          exact_mod_cast hEndW
      · rw [abs_of_nonneg (Int.natCast_nonneg _)]
        cases right
        · change ((base+L : ℕ) : ℤ) ≤ lim.word
          exact_mod_cast hEndW
        · exact hBaseW
      · simp; omega
      · exact hBit
      · exact hRun
      · simp; omega
      · simp; omega
    refine Ends.callTo (selectorHighOperandRecord_meets (d := d+1) right run hRecord
      (show rows+7*j+7 ≤ lim.space by omega) hSpace hWord) ?_ ?_ hDepth (by light_time)
    · rintro ret out ⟨hSeg,hFrame⟩
      refine ⟨?_,fun z hz => (hFrame z (by unfold Outside at *; omega)).trans (invJ.2 z hz)⟩
      intro i hi
      by_cases h : i = j
      · subst i
        exact hSeg
      · have hEarlier : i < j := by omega
        apply (invJ.1 i hEarlier).congr
        intro k hk
        have hLen : (val i).length = 7 := rfl
        rw [hLen] at hk
        exact hFrame _ (Or.inl (by omega))
    · cases right <;>
        light_side [val,base,walshWeightedReadWords,walshLocatorBitWord,
          selectorHighDictionaryRawNormalPtr,selectorHighDictionaryRawOppositePtr,
          Nat.cast_add,Nat.cast_mul]
  · intro _ _ h
    exact Ends.setTo 0 ⟨rfl,h.1,h.2⟩ (by light_side) (by light_time)
  · intros
    light_side
  · light_time
  · light_time

end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aBandTopEq` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2q3k1at_band_eq`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false

noncomputable section

theorem h2q3k1at_band_eq_done : type_of% @h2q3k1at_band_eq := by
  intro x _ hp hn source plan b hb z right
  have hs : (finProdFinEquiv.symm z).1.val/(x.n*x.n) =
      (h2q3k1aSlab z*(x.n*x.n))/(x.n*x.n) := by
    have hnn : 0 < x.n*x.n := Nat.mul_pos hn hn
    rw [Nat.mul_div_cancel _ hnn]; rfl
  unfold h2q3k1aBand h2q3k1atGated h2q3k1a2Phys h2q3k1aBandNo
  cases right
  · refine congrArg (fun B => walshRegionalSourceGatedBand false B _ _ _ _ _ _ _ _) ?_
    exact l2bk_physicalWalshBand_congr hp hs _ _ _ _ _
  · refine congrArg (fun B => walshRegionalSourceGatedBand true B _ _ _ _ _ _ _ _) ?_
    exact l2bk_physicalWalshBand_congr hp hs _ _ _ _ _

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2q3k1at_band_eq_done

end

-- ported by pkg/scripts/port.py

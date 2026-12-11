import Submission.M137
import Submission.M142
import Submission.M144
import Submission.M145
import Submission.M149
import Submission.M150
import Submission.M4
import Submission.M90
import Submission.M92
import Submission.M93
import Submission.M99

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `FrontierL2_Build_BKVecOuterTabYatesH` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, D2: the upper size `H = Π_{m<p<n} r p` (`v10 < n`)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam Finset

noncomputable section

theorem wbYh_prod (r : ℕ → ℕ) (m n : ℕ) :
    ∏ p ∈ range n, (if m < p then r p else 1) = ∏ p ∈ Ico (m+1) n, r p := by
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  congr 1
  ext p; simp; omega

theorem wbYh_prod_le {r : ℕ → ℕ} {m n j : ℕ} (hr : ∀ p < n, 1 ≤ r p) (hj : j ≤ n) :
    ∏ p ∈ range j, (if m < p then r p else 1) ≤ ∏ p ∈ range n, (if m < p then r p else 1) := by
  refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.range_subset_range.mpr hj) ?_
  intro p hp _
  rw [Finset.mem_range] at hp
  split
  · exact hr p hp
  · exact le_rfl

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The registers the `H` loop writes. -/
def wbYhW (y : ℕ) : Prop := y = 9 ∨ y = 10 ∨ y = 18 ∨ y = 29

set_option maxHeartbeats 4000000 in
theorem wbYh_iends {σ : State} {r : Set ℤ} {n m st : ℕ} {rr : ℕ → ℕ}
    (l1 : σ.loc 1 = n) (l5 : σ.loc 5 = m) (l9 : σ.loc 9 = 1) (l29 : σ.loc 29 = st)
    (hR : ∀ p < n, σ.mem (st+16*p) = rr p ∧ ((st+16*p : ℕ) : ℤ) ∈ r ∧ 1 ≤ rr p)
    (hst : st+16*n ≤ lim.space) (hH : ((∏ p ∈ Ico (m+1) n, rr p : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) :
    IEnds lim P d wbYhLoop σ r (23*n+6) fun σ' r' => σ'.mem = σ.mem ∧ r' = r ∧
      σ'.loc 9 = ((∏ p ∈ Ico (m+1) n, rr p : ℕ) : ℤ) ∧ ∀ y, ¬ wbYhW y → σ'.loc y = σ.loc y := by
  have hnw : (n : ℤ) ≤ lim.word := by
    have : (n : ℤ) ≤ lim.space := by exact_mod_cast (show n ≤ lim.space by omega)
    omega
  have hle := fun j (hj : j ≤ n) => wbYh_prod_le (m := m) (fun p hp => (hR p hp).2.2) hj
  rw [← wbYh_prod] at hH ⊢
  refine IEnds.for (fun j σ' r' => σ'.mem = σ.mem ∧ r' = r ∧
      σ'.loc 9 = ((∏ p ∈ range j, (if m < p then rr p else 1) : ℕ) : ℤ) ∧
      σ'.loc 29 = ((st+16*j : ℕ) : ℤ) ∧ ∀ y, ¬ wbYhW y → y ≠ 10 → σ'.loc y = σ.loc y) n 15
    ⟨rfl, rfl, by simp [Function.update_apply, l9], by simp [Function.update_apply, l29],
      fun y hy h10 => by simp [Function.update_apply, h10]⟩ ?_ ?_ ?_ hnw (by simp [Expr.cost]; omega)
  · rintro j σ' r' hj hc ⟨hm, rfl, h9, h29, hk⟩
    obtain ⟨hR1, hR2, hR3⟩ := hR j hj
    have k5 : σ'.loc 5 = m := by rw [hk 5 (by simp [wbYhW]) (by norm_num), l5]
    have hpj := hle (j+1) (by omega)
    rw [Finset.prod_range_succ] at hpj
    have hw29 : ((st+16*(j+1) : ℕ) : ℤ) ≤ lim.word := by
      have : ((st+16*(j+1) : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show st+16*(j+1) ≤ lim.space by omega)
      omega
    unfold wbYhBody
    refine IEnds.seq 11 (Q₁ := fun σ'' r'' => σ''.mem = σ.mem ∧ r'' = r' ∧
        σ''.loc 9 = ((∏ p ∈ range (j+1), (if m < p then rr p else 1) : ℕ) : ℤ) ∧
        ∀ y, y ≠ 9 → y ≠ 18 → σ''.loc y = σ'.loc y) ?_ ?_ (by omega)
    · refine IEnds.ite ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ ?_ ?_ (by simp [Cond.cost])
      · intro hlt
        have hmj : m < j := by
          simp only [Cond.Holds, Expr.val, k5, hc] at hlt; exact_mod_cast hlt
        refine IEnds.loadRegThen (st+16*j) (by rw [h29]) (by omega) hR2 (by simp [Cond.cost]) ?_
        refine IEnds.setLast (((∏ p ∈ range (j+1), (if m < p then rr p else 1) : ℕ) : ℤ))
          ⟨trivial, trivial, ?_⟩ ?_ ⟨trivial, trivial⟩ (by simp [Expr.cost, Cond.cost]) ?_
        · simp only [Expr.val, Op.eval, Function.update_apply, h9, hm, hR1]
          simp only [show (9 : ℕ) = 18 ↔ False by decide, ite_false, ite_true]
          rw [if_pos hmj] at hpj
          rw [abs_of_nonneg (by positivity)]
          have : (((∏ p ∈ range j, (if m < p then rr p else 1))*rr j : ℕ) : ℤ) ≤
              ((∏ p ∈ range n, (if m < p then rr p else 1) : ℕ) : ℤ) := by exact_mod_cast hpj
          push_cast at this hH ⊢
          linarith
        · simp only [Expr.val, Op.eval, Function.update_apply, h9, hm, hR1]
          simp only [show (9 : ℕ) = 18 ↔ False by decide, ite_false, ite_true]
          rw [Finset.prod_range_succ, if_pos hmj]; push_cast; ring
        · refine ⟨hm, rfl, by simp [Function.update_apply], fun y h9 h18 => ?_⟩
          simp [Function.update_apply, h9, h18]
      · intro hlt
        have hmj : ¬ m < j := by
          simp only [Cond.Holds, Expr.val, k5, hc] at hlt; exact_mod_cast hlt
        refine IEnds.skip ⟨hm, rfl, ?_, fun y _ _ => rfl⟩
        rw [Finset.prod_range_succ, if_neg hmj, mul_one, h9]
    · rintro σ'' r'' ⟨hm', rfl, h9', hk'⟩
      have k29 : σ''.loc 29 = ((st+16*j : ℕ) : ℤ) := by rw [hk' 29 (by norm_num) (by norm_num), h29]
      refine IEnds.setLast ((st+16*(j+1) : ℕ) : ℤ) ⟨trivial, by simp; omega, ?_⟩ ?_ ⟨trivial, trivial⟩
        (by simp [Expr.cost]) ?_
      · simp only [Expr.val, Op.eval, k29]
        rw [abs_le]; push_cast at hw29 ⊢; constructor <;> omega
      · simp only [Expr.val, Op.eval, k29]; push_cast; ring
      refine ⟨?_, hm', rfl, ?_, ?_, ?_⟩
      · simp [Function.update_apply, hk' 10 (by norm_num) (by norm_num), hc]
      · simp [Function.update_apply, h9']
      · simp [Function.update_apply]
      · intro y hy h10
        simp only [wbYhW, not_or] at hy
        simp [Function.update_apply, hy.2.2.2, h10, hk' y hy.1 hy.2.2.1, hk y (by simp [wbYhW]; omega) h10]
  · rintro σ' r' hc ⟨hm, rfl, h9, -, hk⟩
    refine ⟨hm, rfl, h9, fun y hy => ?_⟩
    exact hk y hy (fun h => hy (Or.inr (Or.inl h)))
  · rintro j σ' r' hj hc ⟨-, -, -, -, hk⟩
    exact ⟨trivial, by simp [Expr.val, hk 1 (by simp [wbYhW]) (by norm_num), l1], trivial⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabYatesStage` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, D2: one Yates stage (`v5 = m`)

`wbYm_iends`: from the array of stage `m` at `inB+off m` the stage body writes the array of stage
`m+1` at `inB+off (m+1)`, `off m = Σ_{m'<m} wbYSz m'`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam Finset

noncomputable section

/-- Where the array of stage `m` starts. -/
def wbYOff (n : ℕ) (r s : ℕ → ℕ) (m : ℕ) : ℕ := ∑ m' ∈ range m, wbYSz n r s m'

theorem wbYOff_succ (n : ℕ) (r s : ℕ → ℕ) (m : ℕ) :
    wbYOff n r s (m+1) = wbYOff n r s m+wbYSz n r s m := Finset.sum_range_succ _ _

theorem wbYOff_mono (n : ℕ) (r s : ℕ → ℕ) {m m' : ℕ} (h : m ≤ m') : wbYOff n r s m ≤ wbYOff n r s m' :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr h)

theorem wbYOff_add_le {n : ℕ} (r s : ℕ → ℕ) {m : ℕ} (hm : m ≤ n) :
    wbYOff n r s m+wbYSz n r s m ≤ wbYSpan n r s := by
  unfold wbYSpan
  rcases Nat.lt_or_ge m n with h|h
  · rw [← wbYOff_succ]
    have := wbYOff_mono n r s (show m+1 ≤ n by omega)
    have : wbYOff n r s n = wbYOut n r s := rfl
    omega
  · obtain rfl : m = n := by omega
    rw [wbYSz_last]; rfl

theorem wbYH_pos {n : ℕ} {r : ℕ → ℕ} (hr : ∀ p < n, 1 ≤ r p) (m : ℕ) : 1 ≤ ∏ p ∈ Ico m n, r p := by
  refine Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp => ?_)
  rw [Finset.mem_Ico] at hp
  have := hr p hp.2; omega

/-- The hypotheses of D2. -/
structure WBYEnv (lim : Limits) (mem0 : ℕ → ℤ) (r0 : Set ℤ) (st n inB B : ℕ) (r s mp : ℕ → ℕ)
    (A : ℕ → ℕ → ℕ → ℤ) (X : ℕ → ℤ) : Prop where
  hst : ∀ p < n, mem0 (st+16*p) = r p ∧ mem0 (st+16*p+1) = s p ∧ mem0 (st+16*p+8) = mp p ∧
    ((st+16*p : ℕ) : ℤ) ∈ r0 ∧ ((st+16*p+1 : ℕ) : ℤ) ∈ r0 ∧ ((st+16*p+8 : ℕ) : ℤ) ∈ r0 ∧
    1 ≤ r p ∧ r p ≤ 4 ∧ 1 ≤ s p ∧ s p ≤ 4
  hA : ∀ p < n, mp p+16 ≤ inB ∧ ∀ o < s p, ∀ c < r p, mem0 (mp p+4*o+c) = A p o c ∧
    ((mp p+4*o+c : ℕ) : ℤ) ∈ r0 ∧ |A p o c| ≤ 1
  hX : ∀ j < wbPre r n, mem0 (inB+j) = X j ∧ |X j| ≤ B
  hXl : oracleLightDenseSpan r0 inB (wbPre r n)
  hsti : st+16*n ≤ inB
  hsp : inB+wbYSpan n r s ≤ lim.space
  hsw : (lim.space : ℤ) ≤ lim.word
  hw : ((4^n*B+64 : ℕ) : ℤ) ≤ lim.word

/-- The clock of stage `m`. -/
def wbYTm (n : ℕ) (r s : ℕ → ℕ) (m : ℕ) : ℕ :=
  23*n+50+((∏ p ∈ Ico (m+1) n, r p)*(s m*(wbPre s m*(28*r m+30)+20)+20)+6)

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 16000000 in
theorem wbYm_iends {σ : State} {rl : Set ℤ} {mem0 : ℕ → ℤ} {r0 : Set ℤ} {st n inB B m : ℕ}
    {r s mp : ℕ → ℕ} {A : ℕ → ℕ → ℕ → ℤ} {X : ℕ → ℤ}
    (E : WBYEnv lim mem0 r0 st n inB B r s mp A X) (hm : m < n)
    (l0 : σ.loc 0 = st) (l1 : σ.loc 1 = n) (l4 : σ.loc 4 = wbPre s m) (l5 : σ.loc 5 = m)
    (l11 : σ.loc 11 = ((inB+wbYOff n r s m : ℕ) : ℤ)) (l28 : σ.loc 28 = ((st+16*m : ℕ) : ℤ))
    (hr0 : r0 ⊆ rl) (hfr : ∀ z < inB, σ.mem z = mem0 z)
    (hY : ∀ i < wbYSz n r s m, σ.mem (inB+wbYOff n r s m+i) = wbYst r s A X m i ∧
      ((inB+wbYOff n r s m+i : ℕ) : ℤ) ∈ rl) :
    IEnds lim P d wbYmBody σ rl (wbYTm n r s m) fun σ' rl' => rl ⊆ rl' ∧
      σ'.loc 0 = σ.loc 0 ∧ σ'.loc 1 = σ.loc 1 ∧ σ'.loc 2 = σ.loc 2 ∧ σ'.loc 5 = σ.loc 5 ∧
      σ'.loc 4 = wbPre s (m+1) ∧ σ'.loc 11 = ((inB+wbYOff n r s (m+1) : ℕ) : ℤ) ∧
      σ'.loc 28 = ((st+16*(m+1) : ℕ) : ℤ) ∧
      (∀ z, (z < inB+wbYOff n r s (m+1) ∨ inB+wbYOff n r s (m+1)+wbYSz n r s (m+1) ≤ z) →
        σ'.mem z = σ.mem z) ∧
      ∀ i < wbYSz n r s (m+1), σ'.mem (inB+wbYOff n r s (m+1)+i) = wbYst r s A X (m+1) i ∧
        ((inB+wbYOff n r s (m+1)+i : ℕ) : ℤ) ∈ rl' := by
  obtain ⟨s1, s2, s3, s4, s5, s6, hr1, hr4, hs1, hs4⟩ := E.hst m hm
  obtain ⟨hmp, hAm⟩ := E.hA m hm
  have hsti := E.hsti
  have hsp := E.hsp
  have hsw := E.hsw
  have hrall : ∀ p < n, 1 ≤ r p := fun p hp => (E.hst p hp).2.2.2.2.2.2.1
  have hsall : ∀ p < n, 1 ≤ s p := fun p hp => (E.hst p hp).2.2.2.2.2.2.2.2.1
  -- the sizes
  obtain ⟨L, hLd⟩ : ∃ L, L = wbPre s m := ⟨_, rfl⟩
  obtain ⟨H, hHd⟩ : ∃ H, H = ∏ p ∈ Ico (m+1) n, r p := ⟨_, rfl⟩
  obtain ⟨O, hOd⟩ : ∃ O, O = wbYOff n r s m := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by rw [hLd]; exact wbPre_pos hsall m hm.le
  have hH1 : 1 ≤ H := by rw [hHd]; exact wbYH_pos hrall (m+1)
  obtain ⟨hsz0, hsz1⟩ := wbYSz_split (n := n) r s hm
  rw [← hLd, ← hHd] at hsz0 hsz1
  have hoff1 : wbYOff n r s (m+1) = O+L*r m*H := by rw [wbYOff_succ, ← hOd, hsz0]
  have hspan1 := wbYOff_add_le (n := n) r s (show m+1 ≤ n by omega)
  rw [hoff1, hsz1] at hspan1
  have hLr1 : L ≤ L*r m := Nat.le_mul_of_pos_right _ (by omega)
  have hLr2 : L*r m ≤ L*r m*H := Nat.le_mul_of_pos_right _ (by omega)
  have hLs1 : L*s m ≤ L*s m*H := Nat.le_mul_of_pos_right _ (by omega)
  have hHle : H ≤ L*r m*H := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
  have hspw : ∀ z, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => by
    have : (z : ℤ) ≤ lim.space := by exact_mod_cast hz
    omega
  have hrmL : wbPre r m ≤ 4^m := wbPre_le_four (fun p hp => (E.hst p hp).2.2.2.2.2.2.2.1) m hm.le
  -- the bound of the stage-`m` values
  have hYB := wbYst_bound (A := A) (X := X) (B := B) hsall
    (fun p hp o ho c hc => ((E.hA p hp).2 o ho c hc).2.2) (fun j hj => (E.hX j hj).2) m hm.le
  have hwYB : ((r m*(wbPre r m*B) : ℕ) : ℤ) ≤ lim.word := by
    have h1 : r m*(wbPre r m*B) ≤ 4^n*B := by
      have : r m*wbPre r m ≤ 4^n := by
        calc r m*wbPre r m ≤ 4*4^m := Nat.mul_le_mul hr4 hrmL
          _ = 4^(m+1) := by ring
          _ ≤ 4^n := Nat.pow_le_pow_right (by norm_num) hm
      calc r m*(wbPre r m*B) = (r m*wbPre r m)*B := by ring
        _ ≤ 4^n*B := Nat.mul_le_mul_right _ this
    have := E.hw
    have : ((r m*(wbPre r m*B) : ℕ) : ℤ) ≤ ((4^n*B+64 : ℕ) : ℤ) := by exact_mod_cast (by omega)
    omega
  unfold wbYmBody
  -- the site words
  refine IEnds.loadRegThen (st+16*m) l28 (by omega) (hr0 s4) (by unfold wbYTm; omega) ?_
  refine IEnds.loadRegKThen (st+16*m+1) (by simp [Function.update_apply, l28]) (by omega) hsw
    (by norm_num; omega) (hr0 s5) (by unfold wbYTm; omega) ?_
  refine IEnds.loadRegKThen (st+16*m+8) (by simp [Function.update_apply, l28]) (by omega) hsw
    (by norm_num; omega) (hr0 s6) (by unfold wbYTm; omega) ?_
  have e6 : σ.mem (st+16*m) = r m := by rw [hfr _ (by omega), s1]
  have e7 : σ.mem (st+16*m+1) = s m := by rw [hfr _ (by omega), s2]
  have e8 : σ.mem (st+16*m+8) = mp m := by rw [hfr _ (by omega), s3]
  rw [e6, e7, e8]
  refine IEnds.constThen (c := 1) (by omega) (by unfold wbYTm; omega) ?_
  refine IEnds.movThen (by unfold wbYTm; omega) ?_
  -- the upper size
  have hHw : ((∏ p ∈ Ico (m+1) n, r p : ℕ) : ℤ) ≤ lim.word := by rw [← hHd]; exact hspw _ (by omega)
  have hHl := wbYh_iends (lim := lim) (P := P) (d := d) (r := rl) (n := n) (m := m) (st := st) (rr := r)
    (σ := ⟨Function.update (Function.update (Function.update (Function.update (Function.update σ.loc 6
        (r m : ℤ)) 7 (s m : ℤ)) 8 (mp m : ℤ)) 9 ((1 : ℕ) : ℤ)) 29
        (Function.update (Function.update (Function.update (Function.update σ.loc 6
        (r m : ℤ)) 7 (s m : ℤ)) 8 (mp m : ℤ)) 9 ((1 : ℕ) : ℤ) 0), σ.mem⟩)
    (by simp [Function.update_apply, l1]) (by simp [Function.update_apply, l5])
    (by simp [Function.update_apply]) (by simp [Function.update_apply, l0])
    (fun p hp => by
      obtain ⟨a1, -, -, a4, -, -, a7, -⟩ := E.hst p hp
      exact ⟨by rw [hfr _ (by omega)]; exact a1, hr0 a4, a7⟩)
    (by omega) hHw hsw
  refine IEnds.seq (23*n+6) hHl ?_ (by unfold wbYTm; omega)
  rintro σh rh ⟨hhm, rfl, hh9, hhk⟩
  rw [← hHd] at hh9
  have g : ∀ y, ¬ wbYhW y → σh.loc y = _ := hhk
  have h0 : σh.loc 0 = st := by rw [g 0 (by simp [wbYhW])]; simp [Function.update_apply, l0]
  have h4 : σh.loc 4 = L := by rw [g 4 (by simp [wbYhW])]; simp [Function.update_apply, l4, hLd]
  have h6 : σh.loc 6 = r m := by rw [g 6 (by simp [wbYhW])]; simp [Function.update_apply]
  have h7 : σh.loc 7 = s m := by rw [g 7 (by simp [wbYhW])]; simp [Function.update_apply]
  have h8 : σh.loc 8 = mp m := by rw [g 8 (by simp [wbYhW])]; simp [Function.update_apply]
  have h11 : σh.loc 11 = ((inB+O : ℕ) : ℤ) := by
    rw [g 11 (by simp [wbYhW])]; simp [Function.update_apply, l11, hOd]
  have h28 : σh.loc 28 = ((st+16*m : ℕ) : ℤ) := by
    rw [g 28 (by simp [wbYhW])]; simp [Function.update_apply, l28]
  have hl012 : ∀ y, y = 1 ∨ y = 2 ∨ y = 5 → σh.loc y = σ.loc y := by
    rintro y (rfl|rfl|rfl) <;> (rw [g _ (by simp [wbYhW])]; simp [Function.update_apply])
  -- the sizes into registers
  refine IEnds.mulRegThen ((L*r m : ℕ) : ℤ) (by rw [h4, h6]; push_cast; ring)
    (by rw [abs_of_nonneg (by positivity)]; exact hspw _ (by omega)) (by unfold wbYTm; omega) ?_
  refine IEnds.mulRegThen ((L*r m*H : ℕ) : ℤ)
    (by simp [Function.update_apply, hh9]) (by rw [abs_of_nonneg (by positivity)]; exact hspw _ (by omega))
    (by unfold wbYTm; omega) ?_
  refine IEnds.movThen (by unfold wbYTm; omega) ?_
  refine IEnds.addRegThen ((inB+O+L*r m*H : ℕ) : ℤ) (by simp [Function.update_apply, h11] <;> ring)
    (by rw [abs_of_nonneg (by positivity)]; exact hspw _ (by omega)) (by unfold wbYTm; omega) ?_
  -- the writes
  have hFm : ∀ b < H, ∀ o < s m, ∀ a < L, wbYst r s A X (m+1) (b*(s m*L)+o*L+a) =
      ∑ c ∈ range (r m), σh.mem (mp m+4*o+c)*σh.mem (inB+O+L*r m*b+a+L*c) := by
    intro b hb o ho a ha
    rw [show b*(s m*L)+o*L+a = a+wbPre s m*o+wbPre s m*s m*b by rw [← hLd]; ring,
      wbYst_succ (by omega) ho]
    unfold wbYStep
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [Finset.mem_range] at hc
    obtain ⟨a1, -, -⟩ := hAm o ho c hc
    have hi := wbYst_idx_lt (L := L) (rm := r m) (H := H) (a := a) (b := b) (c := c) ha hc hb
    obtain ⟨y1, -⟩ := hY (a+L*c+L*r m*b) (by rw [hsz0]; exact hi)
    rw [hhm, hfr _ (by omega), a1, ← hLd,
      show inB+O+L*r m*b+a+L*c = inB+wbYOff n r s m+(a+L*c+L*r m*b) by rw [← hOd]; ring, y1]
  have hBl := wbYb_iends (lim := lim) (P := P) (d := d) (r := rh) (F := wbYst r s A X (m+1))
    (L := L) (rm := r m) (sm := s m) (H := H) (mp := mp m) (ib := inB+O) (outB := inB+O+L*r m*H)
    (YB := wbPre r m*B)
    (σ := ⟨Function.update (Function.update (Function.update (Function.update σh.loc 19
        ((L*r m : ℕ) : ℤ)) 30 ((L*r m*H : ℕ) : ℤ)) 26
        (Function.update (Function.update σh.loc 19 ((L*r m : ℕ) : ℤ)) 30 ((L*r m*H : ℕ) : ℤ) 11)) 25
        ((inB+O+L*r m*H : ℕ) : ℤ), σh.mem⟩)
    (by simp [Function.update_apply, h4]) (by simp [Function.update_apply, h6])
    (by simp [Function.update_apply, h7]) (by simp [Function.update_apply, h8])
    (by simp [Function.update_apply, hh9]) (by simp [Function.update_apply])
    (by simp [Function.update_apply]) (by simp [Function.update_apply, h11])
    (fun o ho c hc => by
      obtain ⟨a1, a2, a3⟩ := hAm o ho c hc
      refine ⟨hr0 a2, ?_⟩
      show |σh.mem (mp m+4*o+c)| ≤ 1
      rw [hhm, hfr _ (by omega), a1]; exact a3)
    (fun i hi => by
      obtain ⟨y1, y2⟩ := hY i (by rw [hsz0]; exact hi)
      refine ⟨by rw [← hOd] at y2; exact y2, ?_⟩
      show |σh.mem (inB+O+i)| ≤ _
      rw [hhm, hOd, y1]
      exact hYB i (by rw [hsz0]; exact hi))
    hFm (by omega) (by omega) (by rw [show H*(s m*L) = L*s m*H by ring]; omega) hL1 hr4 hwYB hsw
    (hspw _ (by omega))
  refine IEnds.seq _ hBl ?_ (by unfold wbYTm; rw [← hHd, ← hLd]; omega)
  rintro σb rb ⟨hWb, hb25, hbk⟩
  have gb : ∀ y, ¬ wbYbW y → σb.loc y = _ := hbk
  have b11 : σb.loc 11 = ((inB+O : ℕ) : ℤ) := by
    rw [gb 11 (by simp [wbYbW, wbYoW, wbYaW, wbYcW])]; simp [Function.update_apply, h11]
  have b30 : σb.loc 30 = ((L*r m*H : ℕ) : ℤ) := by
    rw [gb 30 (by simp [wbYbW, wbYoW, wbYaW, wbYcW])]; simp [Function.update_apply]
  have b4 : σb.loc 4 = L := by
    rw [gb 4 (by simp [wbYbW, wbYoW, wbYaW, wbYcW])]; simp [Function.update_apply, h4]
  have b7 : σb.loc 7 = s m := by
    rw [gb 7 (by simp [wbYbW, wbYoW, wbYaW, wbYcW])]; simp [Function.update_apply, h7]
  have b28 : σb.loc 28 = ((st+16*m : ℕ) : ℤ) := by
    rw [gb 28 (by simp [wbYbW, wbYoW, wbYaW, wbYcW])]; simp [Function.update_apply, h28]
  have bk : ∀ y, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 5 → σb.loc y = σ.loc y := by
    rintro y hy
    rw [gb y (by rcases hy with rfl|rfl|rfl|rfl <;> simp [wbYbW, wbYoW, wbYaW, wbYcW])]
    rcases hy with rfl|rfl|rfl|rfl
    · simp [Function.update_apply, h0, l0]
    all_goals simp [Function.update_apply, hl012]
  refine IEnds.addRegThen ((inB+O+L*r m*H : ℕ) : ℤ) (by rw [b11, b30]; push_cast; ring)
    (by rw [abs_of_nonneg (by positivity)]; exact hspw _ (by omega)) (by unfold wbYTm; rw [← hHd, ← hLd]; omega) ?_
  refine IEnds.mulRegThen ((wbPre s (m+1) : ℕ) : ℤ)
    (by simp [Function.update_apply, b4, b7, wbPre_succ, hLd])
    (by rw [abs_of_nonneg (by positivity), wbPre_succ, ← hLd]; exact hspw _ (by omega)) (by unfold wbYTm; rw [← hHd, ← hLd]; omega) ?_
  have hw28 : ((st+16*(m+1) : ℕ) : ℤ) ≤ lim.word := hspw _ (by omega)
  refine IEnds.setLast ((st+16*(m+1) : ℕ) : ℤ) ⟨trivial, by simp; omega, ?_⟩ ?_ ⟨trivial, trivial⟩
    (by simp only [Expr.cost]; unfold wbYTm; rw [← hHd, ← hLd]; omega) ?_
  · simp only [Expr.val, Op.eval, Function.update_apply]
    simp only [show (28 : ℕ) = 4 ↔ False by decide, show (28 : ℕ) = 11 ↔ False by decide, ite_false, b28]
    rw [abs_le]; push_cast at hw28 ⊢; constructor <;> omega
  · simp only [Expr.val, Op.eval, Function.update_apply]
    simp only [show (28 : ℕ) = 4 ↔ False by decide, show (28 : ℕ) = 11 ↔ False by decide, ite_false, b28]
    push_cast; ring
  obtain ⟨w1, w2, w3, w4⟩ := hWb
  refine ⟨w3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Function.update_apply, bk 0 (by simp)]
  · simp [Function.update_apply, bk 1 (by simp)]
  · simp [Function.update_apply, bk 2 (by simp)]
  · simp [Function.update_apply, bk 5 (by simp)]
  · simp [Function.update_apply]
  · simp [Function.update_apply, hoff1] <;> ring
  · simp [Function.update_apply]
  · intro z hz
    show σb.mem z = σ.mem z
    rw [hoff1, hsz1] at hz
    have e : H*(s m*L) = L*s m*H := by ring
    rw [w1 z (by rw [e]; omega), hhm]
  · intro i hi
    show σb.mem _ = _ ∧ _
    rw [hoff1, show inB+(O+L*r m*H)+i = inB+O+L*r m*H+0+i by ring]
    rw [hsz1] at hi
    have hi' : i < H*(s m*L) := by rw [show H*(s m*L) = L*s m*H by ring]; exact hi
    have := w2 i hi'
    rw [Nat.add_zero, Nat.zero_add] at this
    refine ⟨this, ?_⟩
    have := w4 i hi'
    rwa [Nat.add_zero] at this

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabYatesTop` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, D2: the procedure

`frontierL2WBVO_yates_done : type_of% @frontierL2WBVO_yates` (the stub of
`FrontierL2_Build_BKVecOuterTabParts`): `wbYBody` runs the `n` stages (`wbYm_iends`), the last
array is `wbYates` (`wbYst_eq_yates`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam Finset

noncomputable section

theorem wbYTm_le {n : ℕ} {r s : ℕ → ℕ} (hr : ∀ p < n, 1 ≤ r p) (hs : ∀ p < n, 1 ≤ s p) {m : ℕ}
    (hm : m < n) : wbYTm n r s m ≤ 23*n+56+98*(wbPre s (m+1)*∏ p ∈ Ico m n, r p) := by
  unfold wbYTm
  rw [wbPre_succ, Finset.prod_eq_prod_Ico_succ_bot hm]
  have hL : 1 ≤ wbPre s m := wbPre_pos hs m hm.le
  have hH : 1 ≤ ∏ p ∈ Ico (m+1) n, r p := wbYH_pos hr (m+1)
  have h1 := hr m hm
  have h2 := hs m hm
  generalize wbPre s m = L at *
  generalize ∏ p ∈ Ico (m+1) n, r p = H at *
  generalize r m = a at *
  generalize s m = b at *
  have e1 : 1 ≤ H*b := Nat.mul_le_mul h2 hH |>.trans' (by norm_num) |>.trans (by rw [Nat.mul_comm])
  have e2 : 1 ≤ H*b*L := by nlinarith
  have e3 : 1 ≤ H*b*L*a := by nlinarith
  nlinarith

theorem wbY_clock {n : ℕ} {r s : ℕ → ℕ} (hr : ∀ p < n, 1 ≤ r p) (hs : ∀ p < n, 1 ≤ s p) :
    (∑ j ∈ range n, (1+wbYTm n r s j+7))+1+5+2+2+2+2 ≤ 100*(wbYCost n r s+(n+1)^2) := by
  have h : ∑ j ∈ range n, (1+wbYTm n r s j+7) ≤
      ∑ j ∈ range n, (23*n+64+98*(wbPre s (j+1)*∏ p ∈ Ico j n, r p)) :=
    Finset.sum_le_sum fun j hj => by
      have := wbYTm_le hr hs (Finset.mem_range.mp hj); omega
  have h2 : ∑ j ∈ range n, (23*n+64+98*(wbPre s (j+1)*∏ p ∈ Ico j n, r p)) =
      n*(23*n+64)+98*wbYCost n r s := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.mul_sum]; rfl
  nlinarith

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
theorem frontierL2WBVO_yates_done : type_of% @frontierL2WBVO_yates := by
  refine ⟨{ lib := wbYLib, entry := 0, C := 100, depth := 0, spec := ?_ }⟩
  intro base P hInst lim d mem live st n inB B r s mp A X hst hA hX hXl hsti hsp hdep hsw hw
  have E : WBYEnv lim mem live st n inB B r s mp A X := ⟨hst, hA, hX, hXl, hsti, hsp, hsw, hw⟩
  have hb0 : P[base+0]? = some wbYBody := by
    rw [hInst 0 (by simp [wbYLib])]; simp [wbYLib]
  have hrall : ∀ p < n, 1 ≤ r p := fun p hp => (hst p hp).2.2.2.2.2.2.1
  have hsall : ∀ p < n, 1 ≤ s p := fun p hp => (hst p hp).2.2.2.2.2.2.2.2.1
  have hspw : ∀ z, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => by
    have : (z : ℤ) ≤ lim.space := by exact_mod_cast hz
    omega
  have hSz0 : wbYSz n r s 0 = wbPre r n := wbYSz_zero n r s
  have hOut : wbYOff n r s n = wbYOut n r s := rfl
  have hspan : wbYOut n r s+wbPre s n = wbYSpan n r s := rfl
  have hoff0 : ∀ j, 1 ≤ j → wbYSz n r s 0 ≤ wbYOff n r s j := fun j hj => by
    have := wbYOff_mono n r s hj
    have e : wbYOff n r s 1 = wbYSz n r s 0 := by simp [wbYOff]
    omega
  refine IMeets.of_body hb0 ?_
  unfold wbYBody
  have hcl := wbY_clock hrall hsall
  refine IEnds.constThen (c := 1) (by omega) (by omega) ?_
  refine IEnds.movThen (by omega) ?_
  refine IEnds.movThen (by omega) ?_
  refine IEnds.seq ((∑ j ∈ range n, (1+wbYTm n r s j+7))+1+5) (Q₁ := fun σ' r' =>
      live ⊆ r' ∧ σ'.loc 11 = ((inB+wbYOff n r s n : ℕ) : ℤ) ∧
      (∀ z, (z < inB+wbYSz n r s 0 ∨ inB+wbYOff n r s n+wbYSz n r s n ≤ z) → σ'.mem z = mem z) ∧
      ∀ i < wbYSz n r s n, σ'.mem (inB+wbYOff n r s n+i) = wbYst r s A X n i ∧
        ((inB+wbYOff n r s n+i : ℕ) : ℤ) ∈ r') ?_ ?_ (by omega)
  · refine IEnds.forVar (fun j σ' r' => live ⊆ r' ∧ σ'.loc 0 = st ∧ σ'.loc 1 = n ∧ σ'.loc 2 = inB ∧
        σ'.loc 4 = wbPre s j ∧ σ'.loc 11 = ((inB+wbYOff n r s j : ℕ) : ℤ) ∧
        σ'.loc 28 = ((st+16*j : ℕ) : ℤ) ∧
        (∀ z, (z < inB+wbYSz n r s 0 ∨ inB+wbYOff n r s j+wbYSz n r s j ≤ z) → σ'.mem z = mem z) ∧
        ∀ i < wbYSz n r s j, σ'.mem (inB+wbYOff n r s j+i) = wbYst r s A X j i ∧
          ((inB+wbYOff n r s j+i : ℕ) : ℤ) ∈ r') n (fun j => wbYTm n r s j) ?_ ?_ ?_ ?_
      (hspw n (by have h1 := E.hsp; have h2 := E.hsti; omega))
      (by simp [Expr.cost])
    · refine ⟨subset_rfl, by simp [Function.update_apply, frame], by simp [Function.update_apply, frame],
        by simp [Function.update_apply, frame], by simp [Function.update_apply, wbPre],
        by simp [Function.update_apply, frame, wbYOff], by simp [Function.update_apply, frame],
        fun z _ => rfl, fun i hi => ?_⟩
      rw [hSz0] at hi
      obtain ⟨x1, -⟩ := hX i hi
      refine ⟨by simp [wbYOff, wbYst, x1], ?_⟩
      have := hXl i (by omega) (by exact_mod_cast hi)
      simpa [wbYOff] using this
    · rintro j σ' r' hj hc ⟨hl, h0, h1, h2, h4, h11, h28, hfr, hY⟩
      have hS := wbYm_iends (P := P) (d := d) (σ := σ') (rl := r') E hj h0 h1 h4 hc h11 h28 hl
        (fun z hz => hfr z (Or.inl (by omega))) hY
      refine hS.mono le_rfl ?_
      rintro σ'' r'' ⟨hl', k0, k1, k2, k5, k4, k11, k28, hfr', hY'⟩
      refine ⟨by rw [k5, hc], ?_⟩
      refine ⟨hl.trans hl', by simp [Function.update_apply, k0, h0], by simp [Function.update_apply, k1, h1],
        by simp [Function.update_apply, k2, h2], by simp [Function.update_apply, k4],
        by simp [Function.update_apply, k11], by simp [Function.update_apply, k28], fun z hz => ?_, hY'⟩
      have e1 := wbYOff_succ n r s j
      have e2 := hoff0 (j+1) (by omega)
      show σ''.mem z = mem z
      rcases hz with hz|hz
      · rw [hfr' z (Or.inl (by omega))]; exact hfr z (Or.inl hz)
      · rw [hfr' z (Or.inr hz)]
        have := wbYOff_add_le (n := n) r s (show j+1 ≤ n by omega)
        exact hfr z (Or.inr (by omega))
    · rintro σ' r' hc ⟨hl, -, -, -, -, h11, -, hfr, hY⟩
      exact ⟨hl, h11, hfr, hY⟩
    · rintro j σ' r' hj hc ⟨-, -, h1, -⟩
      exact ⟨trivial, by simp [Expr.val, h1], trivial⟩
  · rintro σ' r' ⟨hl, h11, hfr, hY⟩
    refine IEnds.setLast ((inB+wbYOut n r s : ℕ) : ℤ) trivial (by simp [Expr.val, h11, hOut]) trivial
      (by simp only [Expr.cost]; omega) ?_
    refine ⟨by simp [Function.update_apply], hl, fun z hz => ?_, fun i h0 hi => ?_, fun i hi => ?_⟩
    · show σ'.mem z = mem z
      rw [← hspan] at hz
      exact hfr z (by rw [hSz0, hOut, wbYSz_last]; omega)
    · rw [wbYSz_last, hOut] at hY
      have := (hY i.toNat (by omega)).2
      convert this using 1
      push_cast; omega
    · rw [wbYSz_last, hOut] at hY
      show σ'.mem _ = _
      rw [(hY i hi).1]
      exact wbYst_eq_yates A X hrall hsall i hi

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabBFacts` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables: one channel (B), the loop facts
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The memory is as at the start outside the table block of the rank and the scratch arena. -/
def wbbFrm (mem0 : ℕ → ℤ) (tbl rank blk a ar : ℕ) (μ : ℕ → ℤ) : Prop :=
  ∀ z, (z < tbl+rank*blk ∨ (tbl+(rank+1)*blk ≤ z ∧ z < a) ∨ a+ar ≤ z) → μ z = mem0 z

/-- The cells of `(t, deg)` hold the values of the channel. -/
def wbbFact (mem0 μ : ℕ → ℤ) (r : Set ℤ) (M k W cut rb tbl rank mask : ℕ) (opp : Bool) (rem : ℕ)
    (t deg : ℕ) : Prop :=
  ∀ j ≤ rem*W/k, ∀ q < W.choose j, ∀ u < wbE k W opp t,
    ((wbCell tbl k cut W rank t (wbCode k W opp t u) deg (l2wcPre W j+q) : ℕ) : ℤ) ∈ r ∧
    μ (wbCell tbl k cut W rank t (wbCode k W opp t u) deg (l2wcPre W j+q)) =
      wbVal k W opp t rem (wbJof W j q) (fun L => mem0 (rb+1+((L*4^M+mask)*(2*M+1)+deg))) u

/-- All the pairs below `n` (in the order `t·cut+deg`) are done. -/
def wbbDone (mem0 μ : ℕ → ℤ) (r : Set ℤ) (M k W cut rb tbl rank mask : ℕ) (opp : Bool) (rem n : ℕ) :
    Prop :=
  ∀ t < k, ∀ deg < cut, t*cut+deg < n → wbbFact mem0 μ r M k W cut rb tbl rank mask opp rem t deg

theorem wbb_pre_lt {W j q : ℕ} (hj : j ≤ W) (hq : q < W.choose j) : l2wcPre W j+q < 2^W := by
  have h1 : l2wcPre W j+q < l2wcPre W (j+1) := by
    unfold l2wcPre; rw [Finset.sum_range_succ]; omega
  have h2 : l2wcPre W (j+1) ≤ l2wcPre W (W+1) := by
    unfold l2wcPre
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have h3 : l2wcPre W (W+1) = 2^W := by
    unfold l2wcPre; exact Nat.sum_range_choose W
  omega

theorem wbb_ratio_le {rem k W : ℕ} (hk : 1 ≤ k) (h : rem ≤ k) : rem*W/k ≤ W := by
  rw [Nat.div_le_iff_le_mul_add_pred hk]
  have : rem*W ≤ k*W := Nat.mul_le_mul_right _ h
  have : W*k ≤ W*k+(k-1) := Nat.le_add_right _ _
  nlinarith

/-- A done pair stays done when a later `(t, deg)` writes other cells. -/
theorem wbb_fact_keep {mem0 μ μ' : ℕ → ℤ} {r r' : Set ℤ} {M k W cut rb tbl rank mask : ℕ} {opp : Bool}
    {rem t deg t' deg' a ar : ℕ} (hk : 1 ≤ k) (hW : W ≤ k) (hrem : rem ≤ k) (ht' : t' < k) (hd' : deg' < cut)
    (hne : t' ≠ t ∨ deg' ≠ deg) (ht : t < k) (hd : deg < cut)
    (hcodeT : ∀ u < wbE k W opp t', wbCode k W opp t' u < 4^(2*k))
    (hblk : tbl+(rank+1)*wbBlk k cut W ≤ a)
    (hf : wbbFact mem0 μ r M k W cut rb tbl rank mask opp rem t' deg')
    (hrr : r ⊆ r')
    (hμ : ∀ z, (z < a ∧ ∀ code < 4^(2*k), ∀ c < 2^W,
      z ≠ (tbl+(rank*k+t)*4^(2*k)*(cut*2^W)+deg*2^W)+c+(cut*2^W)*code) → μ' z = μ z) :
    wbbFact mem0 μ' r' M k W cut rb tbl rank mask opp rem t' deg' := by
  intro j hj q hq u hu
  obtain ⟨hl, hv⟩ := hf j hj q hq u hu
  have hjW : j ≤ W := hj.trans (wbb_ratio_le hk hrem)
  have hc := wbb_pre_lt hjW hq
  have hcl := wbb_cell_lt (tbl := tbl) (k := k) (cut := cut) (W := W) (rank := rank) (t := t')
    (code := wbCode k W opp t' u) (deg := deg') (c := l2wcPre W j+q) ht' hc hd' (hcodeT u hu)
  have hbl : wbBlk k cut W = k*4^(2*k)*cut*2^W := rfl
  rw [hbl] at hblk
  refine ⟨hrr hl, ?_⟩
  rw [hμ _ ⟨by omega, fun code hcode c hc2 heq => ?_⟩]
  · exact hv
  · rw [← wbb_cell_eq] at heq
    obtain ⟨e1, e2, -, -⟩ := wbb_cell_inj hc hc2 hd' hd (hcodeT u hu) hcode heq
    rcases hne with h | h <;> exact h (by omega)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabBRound` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables: one channel (B), one `(t, deg)` call
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The emitted value depends on the data only at the roots. -/
theorem wbb_val_congr {k W : ℕ} (opp : Bool) {t rem : ℕ} (J : ℕ → Bool) (R₁ R₂ : ℕ → ℤ) (u : ℕ)
    (hk : 1 ≤ k) (hW : W ≤ k) (ht : t < k) (h : ∀ L < 12^k, R₁ L = R₂ L) :
    wbVal k W opp t rem J R₁ u = wbVal k W opp t rem J R₂ u := by
  obtain ⟨-, hF2, -⟩ := wbm_siteFacts_done (W := W) opp t J hk hW ht
  unfold wbVal
  dsimp only
  congr 1
  refine wbj_yates_congr _ _ _ _ _ _ _ fun j hj => ?_
  exact wbj_fill_congr _ _ _ _ _ _ _ _ _ _ _ _ _ (h _ (hF2 j hj))

theorem wbb_round (Ct : WBTD) {base : ℕ} {P : Program} (hIC : Installed P (base+1) (Ct.lib (base+1)))
    {lim : Limits} {d : ℕ} (hdd : d < lim.depth) (hdepC : d+1+Ct.depth ≤ lim.depth)
    {mem0 μ : ℕ → ℤ} {live0 r : Set ℤ} {M k W cut rb tbl rank mask cx a Bd : ℕ} {opp : Bool}
    {rem t deg : ℕ} {l : List ℤ}
    (hk : 1 ≤ k) (hW5 : 5*W ≤ k) (ht : t < k) (hrem : rem ≤ k) (hd : deg < cut) (hcut1 : 1 ≤ cut)
    (hcut2 : cut ≤ 2*M+1) (hmask : mask < 4^M)
    (hMat : WBMatAt mem0 live0 (cx+32))
    (hroots : ∀ i < 12^k*4^M*(2*M+1), ((rb+1+i : ℕ) : ℤ) ∈ live0 ∧ |mem0 (rb+1+i)| ≤ Bd)
    (hrb : rb+1+12^k*4^M*(2*M+1) ≤ cx) (hcx : cx+128 ≤ tbl)
    (hblk : tbl+(rank+1)*wbBlk k cut W ≤ a) (hsp : a+wbArC k W ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hwd : ((wbWord k Bd : ℕ) : ℤ) ≤ lim.word)
    (hFrm : wbbFrm mem0 tbl rank (wbBlk k cut W) a (wbArC k W) μ) (hlr : live0 ⊆ r)
    (hcodeT : ∀ t' < k, ∀ u < wbE k W opp t', wbCode k W opp t' u < 4^(2*k))
    (f4 : frame l 4 = a) (f6 : frame l 6 = k) (f7 : frame l 7 = W) (f10 : frame l 10 = tbl)
    (f12 : frame l 12 = ((2^W : ℕ) : ℤ)) (f24 : frame l 24 = if opp then 1 else 0)
    (f26 : frame l 26 = rem) (f27 : frame l 27 = ((cx+32 : ℕ) : ℤ))
    (f28 : frame l 28 = ((4^M*(2*M+1) : ℕ) : ℤ)) (f29 : frame l 29 = ((cut*2^W : ℕ) : ℤ))
    (f30 : frame l 30 = ((rb+1+mask*(2*M+1) : ℕ) : ℤ)) (f31 : frame l 31 = t)
    (f32 : frame l 32 = (((rank*k+t)*4^(2*k)*(cut*2^W) : ℕ) : ℤ)) (f33 : frame l 33 = deg) :
    IEnds lim P d
      (.set 34 (v 10 +' v 32 +' v 33 *' v 12) ;; .set 35 (v 30 +' v 33) ;;
        .call (base+1+Ct.entry) [v 6, v 7, v 24, v 31, v 26, v 27, v 35, v 28, v 34, v 29, v 4] 36)
      ⟨frame l, μ⟩ r (Ct.C*(wbBall W (rem*W/k)*(wbQ k W+1)*(2*k+1))+60)
      fun σ' r' => ∃ l' μ', σ' = ⟨frame l', μ'⟩ ∧ (∀ y, y ≤ 33 → frame l' y = frame l y) ∧ r ⊆ r' ∧
        wbbFrm mem0 tbl rank (wbBlk k cut W) a (wbArC k W) μ' ∧
        wbbFact mem0 μ' r' M k W cut rb tbl rank mask opp rem t deg ∧
        ∀ t' < k, ∀ deg' < cut, (t' ≠ t ∨ deg' ≠ deg) →
          wbbFact mem0 μ r M k W cut rb tbl rank mask opp rem t' deg' →
          wbbFact mem0 μ' r' M k W cut rb tbl rank mask opp rem t' deg' := by
  have hW : W ≤ k := by omega
  have hblk' : wbBlk k cut W = k*4^(2*k)*cut*2^W := rfl
  have hspw : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have hp2 : 0 < 2^W := by positivity
  have h4p : 0 < 4^(2*k) := by positivity
  obtain ⟨b00, hb00⟩ : ∃ b00, b00 = tbl+(rank*k+t)*4^(2*k)*(cut*2^W)+deg*2^W := ⟨_, rfl⟩
  have hce : ∀ code c, wbCell tbl k cut W rank t code deg c = b00+c+(cut*2^W)*code := fun code c => by
    rw [wbb_cell_eq, hb00]
  have hcr : ∀ code < 4^(2*k), ∀ c < 2^W, tbl+rank*wbBlk k cut W ≤ b00+c+(cut*2^W)*code ∧
      b00+c+(cut*2^W)*code < tbl+(rank+1)*wbBlk k cut W := fun code hc c hc2 => by
    have := wbb_cell_lt (tbl := tbl) (k := k) (cut := cut) (W := W) (rank := rank) (t := t)
      (deg := deg) (c := c) ht hc2 hd hc
    rw [hce] at this
    rw [hblk']; exact this
  have hb00a : b00 < a := by
    have := (hcr 0 h4p 0 hp2).2
    omega
  have hb00t : tbl ≤ b00 := by
    have := (hcr 0 h4p 0 hp2).1
    omega
  have hmul1 : 1 ≤ 4^M*(2*M+1) := Nat.mul_pos (by positivity) (by omega)
  have hl0 : ∀ z, z < tbl → μ z = mem0 z := fun z hz =>
    hFrm z (Or.inl (by omega))
  -- the matrices
  have hMatμ : WBMatAt μ r (cx+32) := fun i hi => by
    obtain ⟨m1, m2⟩ := hMat i hi
    refine ⟨?_, hlr m2⟩
    rw [hl0 _ (by omega)]; exact m1
  -- the roots
  have hrbase : ∀ L < 12^k, rb+1+mask*(2*M+1)+deg+L*(4^M*(2*M+1)) = rb+1+((L*4^M+mask)*(2*M+1)+deg) :=
    fun L _ => wbb_data_eq rb M mask deg L _ rfl
  have hdat : ∀ L < 12^k, ((rb+1+mask*(2*M+1)+deg+L*(4^M*(2*M+1)) : ℕ) : ℤ) ∈ r ∧
      |μ (rb+1+mask*(2*M+1)+deg+L*(4^M*(2*M+1)))| ≤ Bd ∧
      rb+1+mask*(2*M+1)+deg+L*(4^M*(2*M+1)) < a := fun L hL => by
    have hlt := wbb_data_lt (k := k) (M := M) (cut := cut) (mask := mask) (deg := deg) hL hmask hd hcut2
    have hI := hroots _ hlt
    rw [hrbase L hL]
    refine ⟨hlr hI.1, ?_, by omega⟩
    rw [hl0 _ (by omega)]; exact hI.2
  have hcodeA : ∀ code < 4^(2*k), ∀ c < 2^W, b00+c+(cut*2^W)*code < a := fun code hc c hc2 => by
    have := (hcr code hc c hc2).2; omega
  have h2W : 2^W ≤ cut*2^W := Nat.le_mul_of_pos_left _ (by omega)
  have hCall := Ct.spec (base+1) P hIC lim (d+1) μ r k W t rem (cx+32)
    (rb+1+mask*(2*M+1)+deg) (4^M*(2*M+1)) b00 (cut*2^W) a Bd opp hk hW5 ht hrem hMatμ hmul1 hdat h2W
    hcodeA (by omega)
    (fun code hc c hc2 i hi heq => by have := (hcr code hc c hc2).1; omega)
    (fun L hL code hc c hc2 heq => by
      have h1 := (hcr code hc c hc2).1
      have hlt := wbb_data_lt (k := k) (M := M) (cut := cut) (mask := mask) (deg := deg) hL hmask hd hcut2
      have := hrbase L hL
      omega)
    hsp (by omega) hsw hwd
  have hCall' := hCall.mono (T' := Ct.C*(wbBall W (rem*W/k)*(wbQ k W+1)*(2*k+1))) le_rfl
    (fun _ _ _ h => h)
  have hd0a : rb+1+mask*(2*M+1)+deg < a := by
    have := (hdat 0 (by positivity)).2.2
    simpa using this
  have hbw : (b00 : ℤ) ≤ lim.word := hspw _ (by omega)
  have hrw : ((rb+1+mask*(2*M+1)+deg : ℕ) : ℤ) ≤ lim.word := by
    exact hspw _ (by omega)
  have hw0 : (0:ℤ) ≤ lim.word := le_trans (Int.natCast_nonneg _) hsw
  have hrba : tbl+rank*wbBlk k cut W ≤ a := by
    have : rank*wbBlk k cut W ≤ (rank+1)*wbBlk k cut W := Nat.mul_le_mul_right _ (by omega)
    omega
  have hd0 : (0:ℤ) ≤ (deg:ℤ)*((2^W : ℕ) : ℤ) := by positivity
  have hv34 : (tbl : ℤ) + (((rank*k+t)*4^(2*k)*(cut*2^W) : ℕ) : ℤ) + (deg:ℤ)*((2^W : ℕ) : ℤ) = b00 := by
    rw [hb00]; push_cast; ring
  have hs32 : (((rank*k+t)*4^(2*k)*(cut*2^W) : ℕ) : ℤ) ≤ b00 := by
    rw [hb00]; push_cast; have : (0:ℤ) ≤ deg*2^W := by positivity
    have : (0:ℤ) ≤ tbl := by positivity
    linarith
  have hs33 : (deg:ℤ)*((2^W : ℕ) : ℤ) ≤ b00 := by
    rw [hb00]; push_cast; have : (0:ℤ) ≤ tbl := by positivity
    have : (0:ℤ) ≤ (((rank*k+t)*4^(2*k)*(cut*2^W) : ℕ) : ℤ) := by positivity
    push_cast at this; linarith
  refine IEnds.setToThen (l := l) (b00 : ℤ) ⟨?_, ?_⟩ ?_ (by simp [Expr.cost] <;> omega) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, f10, f32, f33, f12, true_and]
    refine ⟨?_, ?_, ?_⟩ <;> rw [abs_of_nonneg (by positivity)] <;> linarith
  · simp only [Expr.val, Op.eval, f10, f32, f33, f12]; exact hv34
  · trivial
  refine IEnds.setToThen (l := setLocal l 34 (b00:ℤ)) ((rb+1+mask*(2*M+1)+deg : ℕ) : ℤ) ⟨?_, ?_⟩ ?_
    (by simp [Expr.cost] <;> omega) ?_
  · have hr30 : ((rb+1+mask*(2*M+1) : ℕ) : ℤ) ≤ lim.word := by
      apply hspw; omega
    have hd33 : (deg : ℤ) ≤ lim.word := by apply hspw; omega
    simp only [Expr.Safe, Expr.val, Op.eval, frame_setLocal, f33, f30, true_and]
    simp [-frame]
    rw [abs_of_nonneg (by positivity)]
    have := hrw; push_cast at this; exact this
  · simp only [Expr.val, Op.eval, frame_setLocal, f33, f30]
    simp
  · trivial
  have hBlk1 : k ≤ wbBlk k cut W := by
    rw [hblk']
    have h1 : 1 ≤ 4^(2*k) := Nat.one_le_pow _ _ (by norm_num)
    have h2 : 1 ≤ cut*2^W := Nat.mul_pos (by omega) hp2
    calc k = k*1*1 := by ring
      _ ≤ k*4^(2*k)*(cut*2^W) := Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
      _ = _ := by ring
  have hBlk2 : cut*2^W ≤ wbBlk k cut W := by
    rw [hblk']
    have h1 : 1 ≤ k*4^(2*k) := Nat.mul_pos (by omega) h4p
    calc cut*2^W = 1*(cut*2^W) := by ring
      _ ≤ k*4^(2*k)*(cut*2^W) := Nat.mul_le_mul_right _ h1
      _ = _ := by ring
  have hmulc : 4^M*(2*M+1) ≤ cx := by
    have : 1 ≤ 12^k := Nat.one_le_pow _ _ (by norm_num)
    have : 4^M*(2*M+1) ≤ 12^k*4^M*(2*M+1) := by
      rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hblka : tbl+(rank+1)*wbBlk k cut W ≤ a := hblk
  have hblkb : wbBlk k cut W ≤ a := by
    have : wbBlk k cut W ≤ (rank+1)*wbBlk k cut W := Nat.le_mul_of_pos_left _ (by omega)
    omega
  refine IEnds.callTo (Q := ?_) hCall' ⟨?_, ?_⟩ ?_ hdd ?_ ?_
  · intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    have hab : ∀ x : ℕ, x ≤ a → (x : ℤ) ≤ lim.word := fun x hx => hspw x (by omega)
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [-frame, Expr.Safe, Expr.val, frame_setLocal, f4, f6, f7, f10, f24, f26, f27, f28, f29, f31, hw0] <;>
      first
      | exact hab _ (by omega)
      | (split_ifs <;> simp [hw0] <;> omega)
      | exact le_trans (by exact_mod_cast (show rb+1+mask*(2*M+1)+deg ≤ a from by
          omega)) hsw
  · simp only [Expr.val, List.map_cons, List.map_nil, frame_setLocal] <;> simp [-frame, f4, f6, f7, f10, f24, f26, f27, f28, f29, f31]
  · intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact reads_reg rfl
  · simp [Expr.cost] <;> omega
  · rintro ret μ' r' ⟨hL, hF, hFa⟩
    refine ⟨setLocal (setLocal (setLocal l 34 (b00:ℤ)) 35 ((rb+1+mask*(2*M+1)+deg : ℕ) : ℤ)) 36 ret, μ', rfl,
      fun y hy => ?_, hL, ?_, ?_, ?_⟩
    · have n34 : y ≠ 34 := by omega
      have n35 : y ≠ 35 := by omega
      have n36 : y ≠ 36 := by omega
      simp only [frame_setLocal] <;> simp [-frame, n34, n35, n36]
    · intro z hz
      have hz' : (z < a ∧ ∀ code < 4^(2*k), ∀ c < 2^W, z ≠ b00+c+(cut*2^W)*code) ∨ a+wbArC k W ≤ z := by
        rcases hz with hz|hz|hz
        · exact Or.inl ⟨by omega, fun code hc c hc2 heq => by have := (hcr code hc c hc2).1; omega⟩
        · exact Or.inl ⟨hz.2, fun code hc c hc2 heq => by have := (hcr code hc c hc2).2; omega⟩
        · exact Or.inr hz
      rw [hF z hz']
      exact hFrm z hz
    · intro j hj q hq u hu
      obtain ⟨hl, hv⟩ := hFa j hj q hq u hu
      rw [hce]
      refine ⟨hl, hv.trans (wbb_val_congr opp _ _ _ u hk hW ht fun L hL => ?_)⟩
      rw [hrbase L hL]
      exact hl0 _ (by
        have := wbb_data_lt (k := k) (M := M) (cut := cut) (mask := mask) (deg := deg) hL hmask hd hcut2
        omega)
    · intro t' ht' deg' hd' hne hf
      refine wbb_fact_keep (a := a) (ar := wbArC k W) hk hW hrem ht' hd' hne ht hd (hcodeT t' ht') hblk hf hL ?_
      intro z ⟨hza, hzn⟩
      refine hF z (Or.inl ⟨hza, fun code hc c hc2 heq => hzn code hc c hc2 ?_⟩)
      rw [heq, hb00]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabBTD` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables: one channel (B), the `(t, deg)` loops
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The global facts of one channel. -/
structure WbbEnv (Ct : WBTD) (base : ℕ) (P : Program) (lim : Limits) (d : ℕ) (mem0 : ℕ → ℤ)
    (live0 : Set ℤ) (M k W cut rb tbl rank mask cx a Bd : ℕ) (opp : Bool) (rem : ℕ) : Prop where
  hIC : Installed P (base+1) (Ct.lib (base+1))
  hdd : d < lim.depth
  hdepC : d+1+Ct.depth ≤ lim.depth
  hk : 1 ≤ k
  hW5 : 5*W ≤ k
  hrem : rem ≤ k
  hcut1 : 1 ≤ cut
  hcut2 : cut ≤ 2*M+1
  hmask : mask < 4^M
  hMat : WBMatAt mem0 live0 (cx+32)
  hroots : ∀ i < 12^k*4^M*(2*M+1), ((rb+1+i : ℕ) : ℤ) ∈ live0 ∧ |mem0 (rb+1+i)| ≤ Bd
  hrb : rb+1+12^k*4^M*(2*M+1) ≤ cx
  hcx : cx+128 ≤ tbl
  hblk : tbl+(rank+1)*wbBlk k cut W ≤ a
  hsp : a+wbArC k W ≤ lim.space
  hsw : (lim.space : ℤ) ≤ lim.word
  hwd : ((wbWord k Bd : ℕ) : ℤ) ≤ lim.word
  hcodeT : ∀ t' < k, ∀ u < wbE k W opp t', wbCode k W opp t' u < 4^(2*k)

/-- The registers of the loops. -/
def wbbRegs (l : List ℤ) (M k W cut rb tbl rank mask cx a : ℕ) (opp : Bool) (rem : ℕ) : Prop :=
  frame l 3 = rank ∧ frame l 4 = a ∧ frame l 6 = k ∧ frame l 7 = W ∧ frame l 8 = cut ∧
  frame l 10 = tbl ∧ frame l 11 = ((4^(2*k) : ℕ) : ℤ) ∧ frame l 12 = ((2^W : ℕ) : ℤ) ∧
  frame l 24 = (if opp then 1 else 0) ∧ frame l 26 = rem ∧ frame l 27 = ((cx+32 : ℕ) : ℤ) ∧
  frame l 28 = ((4^M*(2*M+1) : ℕ) : ℤ) ∧ frame l 29 = ((cut*2^W : ℕ) : ℤ) ∧
  frame l 30 = ((rb+1+mask*(2*M+1) : ℕ) : ℤ)

theorem wbbRegs_congr {l l' : List ℤ} {M k W cut rb tbl rank mask cx a : ℕ} {opp : Bool} {rem : ℕ}
    (h : ∀ y, y ≤ 30 → frame l' y = frame l y) (hR : wbbRegs l M k W cut rb tbl rank mask cx a opp rem) :
    wbbRegs l' M k W cut rb tbl rank mask cx a opp rem := by
  obtain ⟨r3,r4,r6,r7,r8,r10,r11,r12,r24,r26,r27,r28,r29,r30⟩ := hR
  exact ⟨by rw [h 3 (by omega)]; exact r3, by rw [h 4 (by omega)]; exact r4,
    by rw [h 6 (by omega)]; exact r6, by rw [h 7 (by omega)]; exact r7,
    by rw [h 8 (by omega)]; exact r8, by rw [h 10 (by omega)]; exact r10,
    by rw [h 11 (by omega)]; exact r11, by rw [h 12 (by omega)]; exact r12,
    by rw [h 24 (by omega)]; exact r24, by rw [h 26 (by omega)]; exact r26,
    by rw [h 27 (by omega)]; exact r27, by rw [h 28 (by omega)]; exact r28,
    by rw [h 29 (by omega)]; exact r29, by rw [h 30 (by omega)]; exact r30⟩

theorem wbb_idx {cut t t' deg deg' : ℕ} (hc : 0 < cut) (hd : deg < cut) (hd' : deg' < cut)
    (h : t'*cut+deg' < t*cut+deg+1) : t'*cut+deg' < t*cut+deg ∨ (t' = t ∧ deg' = deg) := by
  by_cases heq : t'*cut+deg' = t*cut+deg
  · right
    have e1 : (t'*cut+deg')/cut = t' := by
      rw [mul_comm t' cut, Nat.mul_add_div hc, Nat.div_eq_of_lt hd', add_zero]
    have e2 : (t*cut+deg)/cut = t := by
      rw [mul_comm t cut, Nat.mul_add_div hc, Nat.div_eq_of_lt hd, add_zero]
    have ht : t' = t := by rw [← e1, ← e2, heq]
    subst ht
    exact ⟨rfl, by omega⟩
  · left; omega

/-- The inner loop over `deg`. -/
theorem wbb_tdIn (Ct : WBTD) {base : ℕ} {P : Program} {lim : Limits} {d : ℕ} {mem0 : ℕ → ℤ}
    {live0 : Set ℤ} {M k W cut rb tbl rank mask cx a Bd : ℕ} {opp : Bool} {rem : ℕ}
    (E : WbbEnv Ct base P lim d mem0 live0 M k W cut rb tbl rank mask cx a Bd opp rem)
    {t : ℕ} (ht : t < k) {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {b : ℕ}
    (hb : Ct.C*(wbBall W (rem*W/k)*(wbQ k W+1)*(2*k+1))+60 ≤ b)
    (hR : wbbRegs l M k W cut rb tbl rank mask cx a opp rem) (f31 : frame l 31 = t)
    (f32 : frame l 32 = (((rank*k+t)*4^(2*k)*(cut*2^W) : ℕ) : ℤ)) (hlr : live0 ⊆ r)
    (hFrm : wbbFrm mem0 tbl rank (wbBlk k cut W) a (wbArC k W) μ)
    (hDone : wbbDone mem0 μ r M k W cut rb tbl rank mask opp rem (t*cut)) :
    IEnds lim P d
      (.for 33 (v 8) (
        .set 34 (v 10 +' v 32 +' v 33 *' v 12) ;;
        .set 35 (v 30 +' v 33) ;;
        .call (base+1+Ct.entry) [v 6, v 7, v 24, v 31, v 26, v 27, v 35, v 28, v 34, v 29, v 4] 36))
      ⟨frame l, μ⟩ r (cut*((v 8).cost+b+7)+(v 8).cost+5)
      fun σ' r' => ∃ l' μ', σ' = ⟨frame l', μ'⟩ ∧ (∀ y, y ≤ 32 → frame l' y = frame l y) ∧ r ⊆ r' ∧
        wbbFrm mem0 tbl rank (wbBlk k cut W) a (wbArC k W) μ' ∧
        wbbDone mem0 μ' r' M k W cut rb tbl rank mask opp rem (t*cut+cut) := by
  have hblk' : wbBlk k cut W = k*4^(2*k)*cut*2^W := rfl
  have hcb : cut ≤ a := by
    have h1 : cut ≤ wbBlk k cut W := by
      rw [hblk']
      have : 1 ≤ k*4^(2*k) := Nat.mul_pos (by have := E.hk; omega) (by positivity)
      calc cut = 1*cut*1 := by ring
        _ ≤ k*4^(2*k)*cut*2^W := Nat.mul_le_mul (Nat.mul_le_mul_right _ this) (Nat.one_le_two_pow)
    have h2 : wbBlk k cut W ≤ (rank+1)*wbBlk k cut W := Nat.le_mul_of_pos_left _ (by omega)
    have := E.hblk
    omega
  obtain ⟨r3,r4,r6,r7,r8,r10,r11,r12,r24,r26,r27,r28,r29,r30⟩ := hR
  refine wbb_forFrame (l0 := l) (i := 33) (hi := v 8) (b := b)
    (fun j l' μ' r' => frame l' 33 = j ∧ (∀ y, y ≤ 32 → frame l' y = frame l y) ∧ r ⊆ r' ∧
      wbbFrm mem0 tbl rank (wbBlk k cut W) a (wbArC k W) μ' ∧
      wbbDone mem0 μ' r' M k W cut rb tbl rank mask opp rem (t*cut+j)) cut ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨by fsimp [], fun y hy => ?_, subset_rfl, hFrm, by simpa using hDone⟩
    have : y ≠ 33 := by omega
    fsimp [this]
  · rintro j l' μ' r' hj hf33 ⟨-, hag, hr, hFrm', hDone'⟩
    have hlr' : live0 ⊆ r' := hlr.trans hr
    have hR4 : frame l' 4 = a := by rw [hag 4 (by omega)]; exact r4
    have := wbb_round Ct E.hIC E.hdd E.hdepC (mem0 := mem0) (μ := μ') (live0 := live0) (r := r')
      (M := M) (k := k) (W := W) (cut := cut) (rb := rb) (tbl := tbl) (rank := rank) (mask := mask)
      (cx := cx) (a := a) (Bd := Bd) (opp := opp) (rem := rem) (t := t) (deg := j) (l := l')
      E.hk E.hW5 ht E.hrem hj E.hcut1 E.hcut2 E.hmask E.hMat E.hroots E.hrb E.hcx E.hblk E.hsp E.hsw E.hwd
      hFrm' hlr' E.hcodeT hR4
      (by rw [hag 6 (by omega)]; exact r6) (by rw [hag 7 (by omega)]; exact r7)
      (by rw [hag 10 (by omega)]; exact r10) (by rw [hag 12 (by omega)]; exact r12)
      (by rw [hag 24 (by omega)]; exact r24) (by rw [hag 26 (by omega)]; exact r26)
      (by rw [hag 27 (by omega)]; exact r27) (by rw [hag 28 (by omega)]; exact r28)
      (by rw [hag 29 (by omega)]; exact r29) (by rw [hag 30 (by omega)]; exact r30)
      (by rw [hag 31 (by omega)]; exact f31) (by rw [hag 32 (by omega)]; exact f32) hf33
    refine this.mono hb ?_
    rintro σ' r'' ⟨l'', μ'', rfl, hy, hrr, hFrm'', hFact, hKeep⟩
    refine ⟨l'', μ'', rfl, by rw [hy 33 le_rfl]; exact hf33, ?_, ?_, ?_, ?_, ?_⟩
    · fsimp []
    · intro y hy'
      have : y ≠ 33 := by omega
      rw [frame_setLocal, if_neg (by omega), hy y (by omega), hag y hy']
    · exact hr.trans hrr
    · exact hFrm''
    · intro t' ht' deg' hd' hlt
      have hlt' : t'*cut+deg' < t*cut+j+1 := by omega
      rcases wbb_idx (by have := E.hcut1; omega) hj hd' hlt' with h | ⟨h1, h2⟩
      · refine hKeep t' ht' deg' hd' ?_ (hDone' t' ht' deg' hd' h)
        by_contra hcon
        push_neg at hcon
        rw [hcon.1, hcon.2] at h
        omega
      · subst h1; subst h2; exact hFact
  · rintro l' μ' r' ⟨-, hag, hr, hFrm', hDone'⟩
    exact ⟨l', μ', rfl, hag, hr, hFrm', by simpa using hDone'⟩
  · rintro j l' μ' r' hj ⟨-, hag, hr, -, -⟩
    refine ⟨?_, ?_, reads_reg rfl⟩
    · simp [Expr.Safe]
    · simp only [Expr.val]
      rw [hag 8 (by omega), r8]
  · exact le_trans (by exact_mod_cast (show cut ≤ lim.space by have := E.hsp; omega)) E.hsw
  · exact le_rfl

theorem wbb_blk_ge {k cut W : ℕ} (hk : 1 ≤ k) (hc : 1 ≤ cut) :
    k ≤ wbBlk k cut W ∧ 4^(2*k) ≤ wbBlk k cut W ∧ cut*2^W ≤ wbBlk k cut W := by
  have hblk' : wbBlk k cut W = k*4^(2*k)*cut*2^W := rfl
  have h4 : 1 ≤ 4^(2*k) := Nat.one_le_pow _ _ (by norm_num)
  have h2 : 1 ≤ 2^W := Nat.one_le_two_pow
  rw [hblk']
  refine ⟨?_, ?_, ?_⟩
  · calc k = k*1*1*1 := by ring
      _ ≤ k*4^(2*k)*cut*2^W := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h4) hc) h2
  · calc 4^(2*k) = 1*4^(2*k)*1*1 := by ring
      _ ≤ k*4^(2*k)*cut*2^W := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ hk) hc) h2
  · have h5 : 1 ≤ k*4^(2*k) := Nat.mul_pos (by omega) (by omega)
    calc cut*2^W = 1*cut*2^W := by ring
      _ ≤ k*4^(2*k)*cut*2^W := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h5)

/-- The two loops. -/
theorem wbb_tdOut (Ct : WBTD) {base : ℕ} {P : Program} {lim : Limits} {d : ℕ} {mem0 : ℕ → ℤ}
    {live0 : Set ℤ} {M k W cut rb tbl rank mask cx a Bd : ℕ} {opp : Bool} {rem : ℕ}
    (E : WbbEnv Ct base P lim d mem0 live0 M k W cut rb tbl rank mask cx a Bd opp rem)
    {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {b : ℕ}
    (hb : Ct.C*(wbBall W (rem*W/k)*(wbQ k W+1)*(2*k+1))+60 ≤ b)
    (hR : wbbRegs l M k W cut rb tbl rank mask cx a opp rem) (hlr : live0 ⊆ r)
    (hFrm : wbbFrm mem0 tbl rank (wbBlk k cut W) a (wbArC k W) μ) :
    IEnds lim P d (wbChTD (base+1+Ct.entry)) ⟨frame l, μ⟩ r
      (k*((v 6).cost+(((v 3 *' v 6 +' v 31) *' v 11 *' v 29).cost+1+
        (cut*((v 8).cost+b+7)+(v 8).cost+5))+7)+(v 6).cost+5)
      fun σ' r' => ∃ l' μ', σ' = ⟨frame l', μ'⟩ ∧ r ⊆ r' ∧
        wbbFrm mem0 tbl rank (wbBlk k cut W) a (wbArC k W) μ' ∧
        wbbDone mem0 μ' r' M k W cut rb tbl rank mask opp rem (k*cut) := by
  obtain ⟨hB1, hB2, hB3⟩ := wbb_blk_ge (W := W) E.hk E.hcut1
  have hblk2 : wbBlk k cut W ≤ (rank+1)*wbBlk k cut W := Nat.le_mul_of_pos_left _ (by omega)
  have hBa : wbBlk k cut W ≤ a := by have := E.hblk; omega
  have hspw : ∀ x : ℕ, x ≤ a → (x : ℤ) ≤ lim.word := by
    intro x hx
    have h1 : x ≤ lim.space := by have := E.hsp; omega
    have h2 : (x : ℤ) ≤ lim.space := by exact_mod_cast h1
    exact h2.trans E.hsw
  have hk0 : 0 < k := E.hk
  have hcw : 0 < cut*2^W := Nat.mul_pos (by have := E.hcut1; omega) (by positivity)
  have hdone0 : wbbDone mem0 μ r M k W cut rb tbl rank mask opp rem (0*cut) :=
    fun t ht deg hd h => by omega
  obtain ⟨r3,r4,r6,r7,r8,r10,r11,r12,r24,r26,r27,r28,r29,r30⟩ := id hR
  unfold wbChTD
  refine wbb_forFrame (l0 := l) (i := 31) (hi := v 6)
    (b := ((v 3 *' v 6 +' v 31) *' v 11 *' v 29).cost+1+(cut*((v 8).cost+b+7)+(v 8).cost+5))
    (fun j l' μ' r' => frame l' 31 = j ∧ (∀ y, y ≤ 30 → frame l' y = frame l y) ∧ r ⊆ r' ∧
      wbbFrm mem0 tbl rank (wbBlk k cut W) a (wbArC k W) μ' ∧
      wbbDone mem0 μ' r' M k W cut rb tbl rank mask opp rem (j*cut)) k ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨by fsimp [], fun y hy => ?_, subset_rfl, hFrm, hdone0⟩
    have : y ≠ 31 := by omega
    fsimp [this]
  · rintro j l' μ' r' hj hf31 ⟨-, hag, hr, hFrm', hDone'⟩
    have hR' := wbbRegs_congr (l := l) (l' := l') hag hR
    obtain ⟨q3,q4,q6,q7,q8,q10,q11,q12,q24,q26,q27,q28,q29,q30⟩ := hR'
    have hZa : (rank*k+j)*4^(2*k)*(cut*2^W) < a := by
      have := wbb_cell_lt (tbl := tbl) (k := k) (cut := cut) (W := W) (rank := rank) (t := j)
        (code := 0) (deg := 0) (c := 0) hj (by positivity) E.hcut1 (by positivity)
      rw [wbb_cell_eq] at this
      have h := this.2
      simp only [zero_mul, add_zero, mul_zero] at h
      have hbl := E.hblk
      rw [show wbBlk k cut W = k*4^(2*k)*cut*2^W from rfl] at hbl
      omega
    have h1 : rank*k+j ≤ (rank*k+j)*4^(2*k) := Nat.le_mul_of_pos_right _ (by positivity)
    have h2 : (rank*k+j)*4^(2*k) ≤ (rank*k+j)*4^(2*k)*(cut*2^W) := Nat.le_mul_of_pos_right _ hcw
    have h3 : rank ≤ rank*k := Nat.le_mul_of_pos_right _ hk0
    have h4 : rank*k ≤ rank*k+j := Nat.le_add_right _ _
    refine IEnds.setToThen (l := l') ((((rank*k+j)*4^(2*k)*(cut*2^W) : ℕ)) : ℤ) ⟨?_, ?_⟩ (by trivial)
      (by omega) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, q3, q6, q11, q29, hf31]
      simp only [true_and]
      have c1 := hspw (rank*k) (by omega)
      have c2 := hspw (rank*k+j) (by omega)
      have c3 := hspw ((rank*k+j)*4^(2*k)) (by omega)
      have c4 := hspw ((rank*k+j)*4^(2*k)*(cut*2^W)) (by omega)
      push_cast at c1 c2 c3 c4
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> rw [abs_of_nonneg (by positivity)] <;> assumption
    · simp only [Expr.val, Op.eval, q3, q6, q11, q29, hf31]
      push_cast; ring
    · refine (wbb_tdIn Ct E hj (l := setLocal l' 32 _) (μ := μ') (r := r') (b := b) hb ?_ ?_ ?_ ?_ hFrm' ?_).mono
        (by omega) ?_
      · refine wbbRegs_congr (l := l') (fun y hy => ?_) ⟨q3,q4,q6,q7,q8,q10,q11,q12,q24,q26,q27,q28,q29,q30⟩
        have : y ≠ 32 := by omega
        fsimp [this]
      · fsimp [hf31]
      · fsimp []
      · exact hlr.trans hr
      · exact hDone'
      · rintro σ' r'' ⟨l'', μ'', rfl, hag2, hr2, hFrm2, hDone2⟩
        refine ⟨l'', μ'', rfl, ?_, ?_, ?_, hr.trans hr2, hFrm2, ?_⟩
        · rw [hag2 31 (by omega)]; fsimp [hf31]
        · fsimp []
        · intro y hy
          have : y ≠ 31 := by omega
          rw [frame_setLocal, if_neg (by omega), hag2 y (by omega), frame_setLocal, if_neg (by omega),
            hag y hy]
        · have : (j+1)*cut = j*cut+cut := by ring
          rw [this]; exact hDone2
  · rintro l' μ' r' ⟨-, hag, hr, hFrm', hDone'⟩
    exact ⟨l', μ', rfl, hr, hFrm', hDone'⟩
  · rintro j l' μ' r' hj ⟨-, hag, hr, -, -⟩
    refine ⟨by simp [Expr.Safe], ?_, reads_reg rfl⟩
    simp only [Expr.val]
    rw [hag 6 (by omega), r6]
  · exact hspw k (by omega)
  · exact le_rfl

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabBMain` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables: one channel (B)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

macro "gsimp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| ((first | simp only [frame_setLocal] | skip) <;> simp [-frame, $ts,*]))

theorem wbb_ld {lim : Limits} {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {cx i : ℕ} {z : ℤ}
    (hc : frame l 0 = cx) (hi : cx+i < lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hz : μ (cx+i) = z) (hzw : |z| ≤ lim.word) (hr : ((cx+i : ℕ) : ℤ) ∈ r) :
    (M (v 0 +' k i)).Gives lim ⟨frame l, μ⟩ z ∧
      OracleNativeExpressionReads ⟨frame l, μ⟩ r (M (v 0 +' k i)) := by
  have hw : ((cx+i : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hi.le) hsw
  have hsp : ((cx+i : ℕ) : ℤ) < lim.space := by exact_mod_cast hi
  refine ⟨⟨?_, ?_⟩, ⟨⟨trivial, trivial⟩, ?_⟩⟩
  · simp only [Expr.Safe, Limits.Addr, Expr.val, Op.eval, hc, abs_le, true_and]
    push_cast at hw hsp
    have h1 : (0:ℤ) ≤ cx := Int.natCast_nonneg _
    have h2 : (0:ℤ) ≤ i := Int.natCast_nonneg _
    have h3 : (0:ℤ) ≤ lim.word := by linarith
    refine ⟨⟨by linarith, by linarith, hw⟩, by linarith, hsp⟩
  · simp only [Expr.val, Op.eval, hc]
    rw [toNat_natCast_add_natCast]; exact hz
  · simp only [Expr.val, Op.eval, hc]
    exact_mod_cast hr

theorem wbb_ld0 {lim : Limits} {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {cx : ℕ} {z : ℤ}
    (hc : frame l 0 = cx) (hi : cx < lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hz : μ cx = z) (hr : (cx : ℤ) ∈ r) :
    (M (v 0)).Gives lim ⟨frame l, μ⟩ z ∧
      OracleNativeExpressionReads ⟨frame l, μ⟩ r (M (v 0)) := by
  have hsp : (cx : ℤ) < lim.space := by exact_mod_cast hi
  refine ⟨⟨?_, ?_⟩, ⟨trivial, ?_⟩⟩
  · simp only [Expr.Safe, Limits.Addr, Expr.val, hc, abs_le, true_and]
    have h1 : (0:ℤ) ≤ cx := Int.natCast_nonneg _
    have h3 : (0:ℤ) ≤ lim.word := by linarith
    exact ⟨h1, hsp⟩
  · simp only [Expr.val, hc]
    rw [Int.toNat_natCast]; exact hz
  · simp only [Expr.val, hc]
    exact hr

def wbbR0 (l : List ℤ) (cx co nA rank a M k W cut rb tbl : ℕ) (side : Bool) : Prop :=
  frame l 0 = cx ∧ frame l 1 = co ∧ frame l 2 = nA ∧ frame l 3 = rank ∧ frame l 4 = a ∧
  frame l 5 = M ∧ frame l 6 = k ∧ frame l 7 = W ∧ frame l 8 = cut ∧ frame l 9 = rb ∧
  frame l 10 = tbl ∧ frame l 11 = ((4^(2*k) : ℕ) : ℤ) ∧ frame l 12 = ((2^W : ℕ) : ℤ) ∧
  frame l 13 = ((4^M : ℕ) : ℤ) ∧ frame l 14 = ((M/2 : ℕ) : ℤ) ∧ frame l 15 = ((2*M : ℕ) : ℤ) ∧
  frame l 23 = (if side then 1 else 0)

section Steps
variable {lim : Limits} {P : Program} {d : ℕ}

theorem wbb_oppStep {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} (side : Bool) (cnt nO : ℕ)
    (hw1 : (1:ℤ) ≤ lim.word) (h17 : frame l 17 = cnt) (h22 : frame l 22 = nO)
    (h23 : frame l 23 = if side then 1 else 0) :
    IEnds lim P d (.ite (v 23 =' k 1) (.ite (v 22 <' v 17) (.set 24 (k 1)) (.set 24 (k 0)))
      (.ite (v 17 <' v 22) (.set 24 (k 1)) (.set 24 (k 0)))) ⟨frame l, μ⟩ r 40
      (fun σ' r' => ∃ l', σ' = ⟨frame l', μ⟩ ∧ r' = r ∧
        frame l' 24 = (if wbOpp side cnt nO then 1 else 0) ∧ ∀ y, y ≠ 24 → frame l' y = frame l y) := by
  have hw0 : (0:ℤ) ≤ lim.word := by linarith
  have leaf : ∀ (n : ℕ), (n = 0 ∨ n = 1) → ∀ T : ℕ, 2 ≤ T →
      IEnds lim P d (.set 24 (k n)) ⟨frame l, μ⟩ r T
        (fun σ' r' => ∃ l', σ' = ⟨frame l', μ⟩ ∧ r' = r ∧ frame l' 24 = (n : ℤ) ∧
          ∀ y, y ≠ 24 → frame l' y = frame l y) := by
    intro n hn T hT
    refine IEnds.setTo (n : ℤ) ⟨?_, ?_⟩ (by trivial) (by simp [Expr.cost]; omega) ?_
    · rcases hn with rfl | rfl <;> simp [Expr.Safe, hw0, hw1]
    · simp [Expr.val]
    · refine ⟨_, rfl, rfl, by fsimp [], fun y hy => ?_⟩
      fsimp [hy]
  have c1 : ∀ T, 2 ≤ T → ∀ n : ℕ, (n = 0 ∨ n = 1) → IEnds lim P d (.set 24 (k n)) ⟨frame l, μ⟩ r T
        (fun σ' r' => ∃ l', σ' = ⟨frame l', μ⟩ ∧ r' = r ∧ frame l' 24 = (n : ℤ) ∧
          ∀ y, y ≠ 24 → frame l' y = frame l y) := fun T hT n hn => leaf n hn T hT
  cases side
  · have h23' : frame l 23 = 0 := by simpa using h23
    refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, hw1]) ⟨trivial, trivial⟩ (fun hc => ?_) (fun hc => ?_) (by simp [Cond.cost])
    · exfalso
      simp [-frame, Cond.Holds, Expr.val, h23'] at hc
    · refine IEnds.ite ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ (fun hc2 => ?_) (fun hc2 => ?_) (by simp [Cond.cost])
      · simp only [Cond.Holds, Expr.val, h17, h22] at hc2
        have hc2' : cnt < nO := by exact_mod_cast hc2
        refine (c1 _ (by simp [Cond.cost]) 1 (Or.inr rfl)).mono le_rfl ?_
        rintro σ' r' ⟨l', rfl, rfl, h24, hy⟩
        exact ⟨l', rfl, rfl, by simpa [wbOpp, hc2'] using h24, hy⟩
      · simp only [Cond.Holds, Expr.val, h17, h22] at hc2
        have hc2' : ¬ cnt < nO := by exact_mod_cast hc2
        refine (c1 _ (by simp [Cond.cost]) 0 (Or.inl rfl)).mono le_rfl ?_
        rintro σ' r' ⟨l', rfl, rfl, h24, hy⟩
        exact ⟨l', rfl, rfl, by simpa [wbOpp, hc2'] using h24, hy⟩
  · have h23' : frame l 23 = 1 := by simpa using h23
    refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, hw1]) ⟨trivial, trivial⟩ (fun hc => ?_) (fun hc => ?_) (by simp [Cond.cost])
    · refine IEnds.ite ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ (fun hc2 => ?_) (fun hc2 => ?_) (by simp [Cond.cost])
      · simp only [Cond.Holds, Expr.val, h17, h22] at hc2
        have hc2' : nO < cnt := by exact_mod_cast hc2
        refine (c1 _ (by simp [Cond.cost]) 1 (Or.inr rfl)).mono le_rfl ?_
        rintro σ' r' ⟨l', rfl, rfl, h24, hy⟩
        exact ⟨l', rfl, rfl, by simpa [wbOpp, hc2'] using h24, hy⟩
      · simp only [Cond.Holds, Expr.val, h17, h22] at hc2
        have hc2' : ¬ nO < cnt := by exact_mod_cast hc2
        refine (c1 _ (by simp [Cond.cost]) 0 (Or.inl rfl)).mono le_rfl ?_
        rintro σ' r' ⟨l', rfl, rfl, h24, hy⟩
        exact ⟨l', rfl, rfl, by simpa [wbOpp, hc2'] using h24, hy⟩
    · exfalso
      apply hc
      simp [-frame, Cond.Holds, Expr.val, h23']

theorem wbb_maxStep {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} (cnt nO : ℕ)
    (h17 : frame l 17 = cnt) (h22 : frame l 22 = nO) :
    IEnds lim P d (.ite (v 17 <' v 22) (.set 25 (v 22)) (.set 25 (v 17))) ⟨frame l, μ⟩ r 40
      (fun σ' r' => ∃ l', σ' = ⟨frame l', μ⟩ ∧ r' = r ∧ frame l' 25 = ((max cnt nO : ℕ) : ℤ) ∧
        ∀ y, y ≠ 25 → frame l' y = frame l y) := by
  refine IEnds.ite ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ (fun hc => ?_) (fun hc => ?_) (by simp [Cond.cost])
  · simp only [Cond.Holds, Expr.val, h17, h22] at hc
    have hc' : cnt < nO := by exact_mod_cast hc
    refine IEnds.setTo (nO : ℤ) ⟨by simp [Expr.Safe], by simp only [Expr.val]; exact h22⟩ (by trivial)
      (by simp [Expr.cost, Cond.cost]) ⟨_, rfl, rfl, ?_, fun y hy => ?_⟩
    · simp [-frame, max_eq_right hc'.le, frame_setLocal]
    · fsimp [hy]
  · simp only [Cond.Holds, Expr.val, h17, h22] at hc
    have hc' : ¬ cnt < nO := by exact_mod_cast hc
    refine IEnds.setTo (cnt : ℤ) ⟨by simp [Expr.Safe], by simp only [Expr.val]; exact h17⟩ (by trivial)
      (by simp [Expr.cost, Cond.cost]) ⟨_, rfl, rfl, ?_, fun y hy => ?_⟩
    · simp [-frame, max_eq_left (not_lt.mp hc'), frame_setLocal]
    · fsimp [hy]

theorem wbb_remStep {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} (h mx : ℕ)
    (hw1 : (1:ℤ) ≤ lim.word) (hh : (h : ℤ)+1 ≤ lim.word)
    (h14 : frame l 14 = h) (h25 : frame l 25 = mx) :
    IEnds lim P d (.ite (v 25 <' v 14 +' k 1) (.set 26 (v 14 -' v 25)) (.set 26 (k 0)))
      ⟨frame l, μ⟩ r 40
      (fun σ' r' => ∃ l', σ' = ⟨frame l', μ⟩ ∧ r' = r ∧ frame l' 26 = ((h - mx : ℕ) : ℤ) ∧
        ∀ y, y ≠ 26 → frame l' y = frame l y) := by
  have hw0 : (0:ℤ) ≤ lim.word := by linarith
  refine IEnds.ite ⟨by simp [Expr.Safe], by simp only [Expr.Safe, Expr.val, Op.eval, h14, true_and]; exact ⟨hw1, by rw [abs_of_nonneg (by positivity)]; exact hh⟩⟩ ⟨trivial, trivial, trivial⟩
    (fun hc => ?_) (fun hc => ?_) (by simp [Cond.cost])
  · simp only [Cond.Holds, Expr.val, Op.eval, h14, h25] at hc
    have hc' : mx < h+1 := by exact_mod_cast hc
    refine IEnds.setTo ((h - mx : ℕ) : ℤ) ⟨?_, ?_⟩ (by trivial)
      (by simp [Expr.cost, Cond.cost]) ⟨_, rfl, rfl, ?_, fun y hy => ?_⟩
    · simp only [Expr.Safe, Expr.val, Op.eval, h14, h25, true_and]
      rw [abs_le]; constructor <;> push_cast [Nat.cast_sub (by omega : mx ≤ h)] <;> linarith [(Int.natCast_nonneg mx), (Int.natCast_nonneg h), (show (mx:ℤ) ≤ h by exact_mod_cast (by omega : mx ≤ h))]
    · simp only [Expr.val, Op.eval, h14, h25]
      push_cast [Nat.cast_sub (by omega : mx ≤ h)]; ring
    · simp [-frame, frame_setLocal]
    · fsimp [hy]
  · simp only [Cond.Holds, Expr.val, Op.eval, h14, h25] at hc
    have hc' : ¬ mx < h+1 := by exact_mod_cast hc
    refine IEnds.setTo (0 : ℤ) ⟨by simp [Expr.Safe, hw0], by simp [Expr.val]⟩ (by trivial)
      (by simp [Expr.cost, Cond.cost]) ⟨_, rfl, rfl, ?_, fun y hy => ?_⟩
    · simp [-frame, frame_setLocal, show h - mx = 0 by omega]
    · fsimp [hy]

end Steps

set_option maxHeartbeats 16000000 in
theorem frontierL2WBVO_ch_of_done : type_of% @frontierL2WBVO_ch_of := by
  intro Ct
  refine ⟨{ lib := wbChLib Ct, entry := 0, C := Ct.C+4000, depth := Ct.depth+1, spec := ?_ }⟩
  intro base P hInst lim d mem live cx co nA rank a M k W cut sh u0 rb tbl aA Bd side cof hSeg hDense hMat
    hM hMk hW5 hcut1 hcut2 hroots hrb hcx hblk hnA hmask hcoA hco hsp hdep hsw hwd
  obtain ⟨hb0, hIC⟩ := wbChLib_installed Ct hInst
  have hk : 1 ≤ k := by omega
  have hW : W ≤ k := by omega
  obtain ⟨hB1, hB2, hB3⟩ := wbb_blk_ge (W := W) hk hcut1
  have hblk2 : wbBlk k cut W ≤ (rank+1)*wbBlk k cut W := Nat.le_mul_of_pos_left _ (by omega)
  have hBa : wbBlk k cut W ≤ a := by omega
  have hta : tbl ≤ a := by omega
  have hspw : ∀ x : ℕ, x ≤ a → (x : ℤ) ≤ lim.word := by
    intro x hx
    have h1 : x ≤ lim.space := by omega
    have h2 : (x : ℤ) ≤ lim.space := by exact_mod_cast h1
    exact h2.trans hsw
  have hv : ∀ x : ℕ, x ≤ a → |(x : ℤ)| ≤ lim.word := fun x hx => by
    rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact hspw x hx
  have hw0 : (0:ℤ) ≤ lim.word := le_trans (Int.natCast_nonneg _) (hspw 0 (by omega))
  have hw1 : (1:ℤ) ≤ lim.word := by have := hspw 128 (by omega); push_cast at this; linarith
  have h4M : 4^M ≤ cx := by
    have : 1 ≤ 12^k := Nat.one_le_pow _ _ (by norm_num)
    have h : 4^M*(2*M+1) ≤ 12^k*4^M*(2*M+1) := by
      rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
    have : 4^M ≤ 4^M*(2*M+1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have h2M : 2*M ≤ 4^M := by
    clear * -
    induction M with
    | zero => simp
    | succ n ih => rw [pow_succ]; have := Nat.one_le_pow n 4 (by norm_num); omega
  have hMa : M ≤ a := by omega
  have hka : k ≤ a := by omega
  have hWa : W ≤ a := by omega
  have hcuta : cut ≤ a := by omega
  have hrba : rb ≤ a := by omega
  have htbla : tbl ≤ a := hta
  have h4ka : 4^(2*k) ≤ a := by omega
  have h2Wa : 2^W ≤ a := by
    have : 2^W ≤ cut*2^W := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have h4Ma : 4^M ≤ a := by omega
  have hM2a : M/2 ≤ a := by omega
  have h2Ma : 2*M ≤ a := by omega
  have h00 : frame [(cx:ℤ),(co:ℤ),(nA:ℤ),(rank:ℤ),(a:ℤ)] 0 = cx := rfl
  have h01 : frame [(cx:ℤ),(co:ℤ),(nA:ℤ),(rank:ℤ),(a:ℤ)] 1 = co := rfl
  have h02 : frame [(cx:ℤ),(co:ℤ),(nA:ℤ),(rank:ℤ),(a:ℤ)] 2 = nA := rfl
  have h03 : frame [(cx:ℤ),(co:ℤ),(nA:ℤ),(rank:ℤ),(a:ℤ)] 3 = rank := rfl
  have h04 : frame [(cx:ℤ),(co:ℤ),(nA:ℤ),(rank:ℤ),(a:ℤ)] 4 = a := rfl
  refine IMeets.of_body hb0 ?_
  unfold wbChBody
  obtain ⟨Y, hY⟩ : ∃ Y, Y = wbBall W (wbChRem M nA cof*W/k)*(wbQ k W+1)*(2*k+1) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = Ct.C*Y+60 := ⟨_, rfl⟩
  obtain ⟨Tp, hTp⟩ : ∃ Tp, Tp = nA*(24*M+33)+16 := ⟨_, rfl⟩
  obtain ⟨Ttd, hTtd⟩ : ∃ Ttd, Ttd = k*(cut*(b+8)+30)+10 := ⟨_, rfl⟩
  refine IEnds.mono (T := Tp+Ttd+1000) ?_ ?_ (fun _ _ h => h)
  swap
  · have hball : 1 ≤ wbBall W (wbChRem M nA cof*W/k) := by
      unfold wbBall l2wcPre
      calc 1 = (W.choose 0) := by simp
        _ ≤ _ := Finset.single_le_sum (f := fun i => W.choose i) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (Nat.succ_pos _))
    have hY1 : 1 ≤ Y := by
      rw [hY]
      have h2 : 1 ≤ wbQ k W+1 := Nat.succ_pos _
      have h3 : 1 ≤ 2*k+1 := Nat.succ_pos _
      calc 1 = 1*1*1 := rfl
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul hball h2) h3
    have hkc : 2 ≤ k*cut := (show 2 ≤ k by omega).trans (Nat.le_mul_of_pos_right _ hcut1)
    have hXk : k*cut ≤ k*cut*Y := Nat.le_mul_of_pos_right _ hY1
    have hTpb : Tp ≤ 4000*(M+1)^2 := by
      rw [hTp]; have := Nat.mul_le_mul_right (24*M+33) hnA; clear * - this hM; nlinarith
    have e1 : k*cut*wbBall W (wbChRem M nA cof*W/k)*(wbQ k W+1)*(2*k+1) = k*cut*Y := by rw [hY]; ring
    have e2 : Ttd = Ct.C*(k*cut*Y)+68*(k*cut)+30*k+10 := by rw [hTtd, hb]; ring
    show _ ≤ (Ct.C+4000)*(k*cut*wbBall W (wbChRem M nA cof*W/k)*(wbQ k W+1)*(2*k+1)+(M+1)^2)
    rw [e1, e2]
    have hk2 : k ≤ k*cut := Nat.le_mul_of_pos_right _ hcut1
    clear * - hTpb hXk hk2 hkc
    nlinarith [Nat.zero_le (Ct.C*(M+1)^2)]
  refine IEnds.setToThen (M:ℤ) ?_ ?_ (by simp [Expr.cost] <;> omega) ?_
  · exact (wbb_ld0 (cx := cx) (by gsimp [h00]) (by omega) hsw (by simpa [wbCxList] using hSeg 0 (by simp [wbCxList])) (by have := hDense 0 (by norm_num) (by norm_num); simpa using this)).1
  · exact (wbb_ld0 (cx := cx) (by gsimp [h00]) (by omega) hsw (by simpa [wbCxList] using hSeg 0 (by simp [wbCxList])) (by have := hDense 0 (by norm_num) (by norm_num); simpa using this)).2
  refine IEnds.setToThen (k:ℤ) ?_ ?_ (by simp [Expr.cost] <;> omega) ?_
  · exact (wbb_ld (cx := cx) (i := 1) (by gsimp [h00]) (by omega) hsw (by simpa [wbCxList] using hSeg 1 (by simp [wbCxList])) (hv _ hka) (by have := hDense 1 (by norm_num) (by norm_num); push_cast; exact_mod_cast this)).1
  · exact (wbb_ld (cx := cx) (i := 1) (by gsimp [h00]) (by omega) hsw (by simpa [wbCxList] using hSeg 1 (by simp [wbCxList])) (hv _ hka) (by have := hDense 1 (by norm_num) (by norm_num); push_cast; exact_mod_cast this)).2
  refine IEnds.setToThen (W:ℤ) ?_ ?_ (by simp [Expr.cost] <;> omega) ?_
  · exact (wbb_ld (cx := cx) (i := 2) (by gsimp [h00]) (by omega) hsw (by simpa [wbCxList] using hSeg 2 (by simp [wbCxList])) (hv _ hWa) (by have := hDense 2 (by norm_num) (by norm_num); push_cast; exact_mod_cast this)).1
  · exact (wbb_ld (cx := cx) (i := 2) (by gsimp [h00]) (by omega) hsw (by simpa [wbCxList] using hSeg 2 (by simp [wbCxList])) (hv _ hWa) (by have := hDense 2 (by norm_num) (by norm_num); push_cast; exact_mod_cast this)).2
  refine IEnds.setToThen (cut:ℤ) ?_ ?_ (by simp [Expr.cost] <;> omega) ?_
  · exact (wbb_ld (cx := cx) (i := 3) (by gsimp [h00]) (by omega) hsw (by simpa [wbCxList] using hSeg 3 (by simp [wbCxList])) (hv _ hcuta) (by have := hDense 3 (by norm_num) (by norm_num); push_cast; exact_mod_cast this)).1
  · exact (wbb_ld (cx := cx) (i := 3) (by gsimp [h00]) (by omega) hsw (by simpa [wbCxList] using hSeg 3 (by simp [wbCxList])) (hv _ hcuta) (by have := hDense 3 (by norm_num) (by norm_num); push_cast; exact_mod_cast this)).2
  refine IEnds.setToThen (rb:ℤ) ?_ ?_ (by simp [Expr.cost] <;> omega) ?_
  · exact (wbb_ld (cx := cx) (i := 7) (by gsimp [h00]) (by omega) hsw (by simpa [wbCxList] using hSeg 7 (by simp [wbCxList])) (hv _ hrba) (by have := hDense 7 (by norm_num) (by norm_num); push_cast; exact_mod_cast this)).1
  · exact (wbb_ld (cx := cx) (i := 7) (by gsimp [h00]) (by omega) hsw (by simpa [wbCxList] using hSeg 7 (by simp [wbCxList])) (hv _ hrba) (by have := hDense 7 (by norm_num) (by norm_num); push_cast; exact_mod_cast this)).2
  refine IEnds.setToThen (tbl:ℤ) ?_ ?_ (by simp [Expr.cost] <;> omega) ?_
  · exact (wbb_ld (cx := cx) (i := 8) (by gsimp [h00]) (by omega) hsw (by simpa [wbCxList] using hSeg 8 (by simp [wbCxList])) (hv _ htbla) (by have := hDense 8 (by norm_num) (by norm_num); push_cast; exact_mod_cast this)).1
  · exact (wbb_ld (cx := cx) (i := 8) (by gsimp [h00]) (by omega) hsw (by simpa [wbCxList] using hSeg 8 (by simp [wbCxList])) (hv _ htbla) (by have := hDense 8 (by norm_num) (by norm_num); push_cast; exact_mod_cast this)).2
  refine IEnds.setToThen ((4^(2*k):ℕ):ℤ) ?_ ?_ (by simp [Expr.cost] <;> omega) ?_
  · exact (wbb_ld (cx := cx) (i := 10) (by gsimp [h00]) (by omega) hsw (by simpa [wbCxList] using hSeg 10 (by simp [wbCxList])) (hv _ h4ka) (by have := hDense 10 (by norm_num) (by norm_num); push_cast; exact_mod_cast this)).1
  · exact (wbb_ld (cx := cx) (i := 10) (by gsimp [h00]) (by omega) hsw (by simpa [wbCxList] using hSeg 10 (by simp [wbCxList])) (hv _ h4ka) (by have := hDense 10 (by norm_num) (by norm_num); push_cast; exact_mod_cast this)).2
  refine IEnds.setToThen ((2^W:ℕ):ℤ) ?_ ?_ (by simp [Expr.cost] <;> omega) ?_
  · exact (wbb_ld (cx := cx) (i := 11) (by gsimp [h00]) (by omega) hsw (by simpa [wbCxList] using hSeg 11 (by simp [wbCxList])) (hv _ h2Wa) (by have := hDense 11 (by norm_num) (by norm_num); push_cast; exact_mod_cast this)).1
  · exact (wbb_ld (cx := cx) (i := 11) (by gsimp [h00]) (by omega) hsw (by simpa [wbCxList] using hSeg 11 (by simp [wbCxList])) (hv _ h2Wa) (by have := hDense 11 (by norm_num) (by norm_num); push_cast; exact_mod_cast this)).2
  refine IEnds.setToThen ((4^M:ℕ):ℤ) ?_ ?_ (by simp [Expr.cost] <;> omega) ?_
  · exact (wbb_ld (cx := cx) (i := 12) (by gsimp [h00]) (by omega) hsw (by simpa [wbCxList] using hSeg 12 (by simp [wbCxList])) (hv _ h4Ma) (by have := hDense 12 (by norm_num) (by norm_num); push_cast; exact_mod_cast this)).1
  · exact (wbb_ld (cx := cx) (i := 12) (by gsimp [h00]) (by omega) hsw (by simpa [wbCxList] using hSeg 12 (by simp [wbCxList])) (hv _ h4Ma) (by have := hDense 12 (by norm_num) (by norm_num); push_cast; exact_mod_cast this)).2
  refine IEnds.setToThen ((M/2:ℕ):ℤ) ?_ ?_ (by simp [Expr.cost] <;> omega) ?_
  · exact (wbb_ld (cx := cx) (i := 13) (by gsimp [h00]) (by omega) hsw (by simpa [wbCxList] using hSeg 13 (by simp [wbCxList])) (hv _ hM2a) (by have := hDense 13 (by norm_num) (by norm_num); push_cast; exact_mod_cast this)).1
  · exact (wbb_ld (cx := cx) (i := 13) (by gsimp [h00]) (by omega) hsw (by simpa [wbCxList] using hSeg 13 (by simp [wbCxList])) (hv _ hM2a) (by have := hDense 13 (by norm_num) (by norm_num); push_cast; exact_mod_cast this)).2
  refine IEnds.setToThen ((2*M:ℕ):ℤ) ?_ ?_ (by simp [Expr.cost] <;> omega) ?_
  · exact (wbb_ld (cx := cx) (i := 14) (by gsimp [h00]) (by omega) hsw (by simpa [wbCxList] using hSeg 14 (by simp [wbCxList])) (hv _ h2Ma) (by have := hDense 14 (by norm_num) (by norm_num); push_cast; exact_mod_cast this)).1
  · exact (wbb_ld (cx := cx) (i := 14) (by gsimp [h00]) (by omega) hsw (by simpa [wbCxList] using hSeg 14 (by simp [wbCxList])) (hv _ h2Ma) (by have := hDense 14 (by norm_num) (by norm_num); push_cast; exact_mod_cast this)).2
  refine IEnds.setToThen (if side then 1 else 0 : ℤ) ?_ ?_ (by simp [Expr.cost] <;> omega) ?_
  · exact (wbb_ld (cx := cx) (i := 6) (by gsimp [h00]) (by omega) hsw (by simpa [wbCxList] using hSeg 6 (by simp [wbCxList])) (by split_ifs <;> simp [hw1, hw0]) (by have := hDense 6 (by norm_num) (by norm_num); push_cast; exact_mod_cast this)).1
  · exact (wbb_ld (cx := cx) (i := 6) (by gsimp [h00]) (by omega) hsw (by simpa [wbCxList] using hSeg 6 (by simp [wbCxList])) (by split_ifs <;> simp [hw1, hw0]) (by have := hDense 6 (by norm_num) (by norm_num); push_cast; exact_mod_cast this)).2
  refine IEnds.seq Tp (Q₁ := fun σ' r' => ∃ l', σ' = ⟨frame l', mem⟩ ∧ r' = live ∧
      frame l' 16 = wbChMask nA cof ∧ frame l' 17 = wbCntN M nA cof ∧
      wbbR0 l' cx co nA rank a M k W cut rb tbl side) ?_ ?_ (by simp only [Expr.cost, Nat.add_zero] <;> omega)
  · refine (wbb_maskLoop co nA M cof ?_ ?_ ?_ hco (by omega) hsw hmask (by exact_mod_cast hspw _ h4Ma) hnA).mono
      (le_of_eq hTp.symm) ?_
    · gsimp [h00,h01,h02,h03,h04]
    · gsimp [h00,h01,h02,h03,h04]
    · gsimp [h00,h01,h02,h03,h04]
    · rintro σ' r' ⟨l', rfl, rfl, f16, f17, hy⟩
      refine ⟨l', rfl, rfl, f16, f17, ?_⟩
      unfold wbbR0
      refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> rw [hy _ (by omega)] <;>
        gsimp [h00,h01,h02,h03,h04]
  rintro σ' live ⟨l2, rfl, rfl, f16, f17, hR0⟩
  obtain ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g14,g15,g23⟩ := hR0
  have hcnt : wbCntN M nA cof ≤ nA := wbb_cnt_le M cof nA
  have hnAa : nA ≤ a := by omega
  refine IEnds.setToThen (((nA - wbCntN M nA cof : ℕ)) : ℤ) ⟨?_, ?_⟩ (by trivial)
    (by simp [Expr.cost] <;> omega) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, g2, f17, true_and]
    have h1 : (wbCntN M nA cof : ℤ) ≤ nA := by exact_mod_cast hcnt
    have h2 : (0:ℤ) ≤ wbCntN M nA cof := Int.natCast_nonneg _
    have h3 : (nA : ℤ) ≤ lim.word := hspw _ hnAa
    rw [abs_le]; constructor <;> linarith
  · simp only [Expr.val, Op.eval, g2, f17]
    push_cast [Nat.cast_sub hcnt]; ring
  set L1 := setLocal l2 22 (((nA - wbCntN M nA cof : ℕ)) : ℤ) with hL1
  have a17 : frame L1 17 = wbCntN M nA cof := by rw [hL1]; gsimp [f17]
  have a22 : frame L1 22 = ((nA - wbCntN M nA cof : ℕ) : ℤ) := by rw [hL1]; gsimp []
  have a23 : frame L1 23 = if side then 1 else 0 := by rw [hL1]; gsimp [g23]
  have a14 : frame L1 14 = ((M/2 : ℕ) : ℤ) := by rw [hL1]; gsimp [g14]
  refine IEnds.seq 40 (Q₁ := fun σ' r' => ∃ l', σ' = ⟨frame l', mem⟩ ∧ r' = live ∧
      frame l' 24 = (if wbChOpp M side nA cof then 1 else 0) ∧ ∀ y, y ≠ 24 → frame l' y = frame L1 y) ?_ ?_
    (by simp only [Expr.cost] <;> omega)
  · exact (wbb_oppStep (l := L1) side _ _ hw1 a17 a22 a23).mono le_rfl
      (fun σ' r' ⟨l', h1, h2, h3, h4⟩ => ⟨l', h1, h2, h3, h4⟩)
  rintro σ' live ⟨l3, rfl, rfl, f24, h3⟩
  have b17 : frame l3 17 = wbCntN M nA cof := by rw [h3 17 (by omega), a17]
  have b22 : frame l3 22 = ((nA - wbCntN M nA cof : ℕ) : ℤ) := by rw [h3 22 (by omega), a22]
  refine IEnds.seq 40 (Q₁ := fun σ' r' => ∃ l', σ' = ⟨frame l', mem⟩ ∧ r' = live ∧
      frame l' 25 = ((max (wbCntN M nA cof) (nA - wbCntN M nA cof) : ℕ) : ℤ) ∧
      ∀ y, y ≠ 25 → frame l' y = frame l3 y) ?_ ?_ (by simp only [Expr.cost] <;> omega)
  · exact (wbb_maxStep (l := l3) _ _ b17 b22).mono le_rfl
      (fun σ' r' ⟨l', h1, h2, h3, h4⟩ => ⟨l', h1, h2, h3, h4⟩)
  rintro σ' live ⟨l4, rfl, rfl, f25, h4⟩
  have c14 : frame l4 14 = ((M/2 : ℕ) : ℤ) := by rw [h4 14 (by omega), h3 14 (by omega), a14]
  have hM2w : ((M/2 : ℕ) : ℤ) + 1 ≤ lim.word := by
    have := hspw (M/2+1) (by omega); push_cast at this; exact this
  refine IEnds.seq 40 (Q₁ := fun σ' r' => ∃ l', σ' = ⟨frame l', mem⟩ ∧ r' = live ∧
      frame l' 26 = ((wbChRem M nA cof : ℕ) : ℤ) ∧ ∀ y, y ≠ 26 → frame l' y = frame l4 y) ?_ ?_
    (by simp only [Expr.cost] <;> omega)
  · exact (wbb_remStep (l := l4) (M/2) _ hw1 hM2w c14 f25).mono le_rfl
      (fun σ' r' ⟨l', h1, h2, h3, h4⟩ => ⟨l', h1, h2, h3, h4⟩)
  rintro σ' live ⟨l5, rfl, rfl, f26, h5⟩
  have key : ∀ y, y ≠ 22 → y ≠ 24 → y ≠ 25 → y ≠ 26 → frame l5 y = frame l2 y := fun y n22 n24 n25 n26 => by
    rw [h5 y n26, h4 y n25, h3 y n24, hL1]; gsimp [n22]
  have e0 : frame l5 0 = cx := by rw [key 0 (by omega) (by omega) (by omega) (by omega)]; exact g0
  have e3 : frame l5 3 = rank := by rw [key 3 (by omega) (by omega) (by omega) (by omega)]; exact g3
  have e4 : frame l5 4 = a := by rw [key 4 (by omega) (by omega) (by omega) (by omega)]; exact g4
  have e6 : frame l5 6 = k := by rw [key 6 (by omega) (by omega) (by omega) (by omega)]; exact g6
  have e7 : frame l5 7 = W := by rw [key 7 (by omega) (by omega) (by omega) (by omega)]; exact g7
  have e8 : frame l5 8 = cut := by rw [key 8 (by omega) (by omega) (by omega) (by omega)]; exact g8
  have e9 : frame l5 9 = rb := by rw [key 9 (by omega) (by omega) (by omega) (by omega)]; exact g9
  have e10 : frame l5 10 = tbl := by rw [key 10 (by omega) (by omega) (by omega) (by omega)]; exact g10
  have e11 : frame l5 11 = ((4^(2*k) : ℕ) : ℤ) := by rw [key 11 (by omega) (by omega) (by omega) (by omega)]; exact g11
  have e12 : frame l5 12 = ((2^W : ℕ) : ℤ) := by rw [key 12 (by omega) (by omega) (by omega) (by omega)]; exact g12
  have e13 : frame l5 13 = ((4^M : ℕ) : ℤ) := by rw [key 13 (by omega) (by omega) (by omega) (by omega)]; exact g13
  have e15 : frame l5 15 = ((2*M : ℕ) : ℤ) := by rw [key 15 (by omega) (by omega) (by omega) (by omega)]; exact g15
  have e16 : frame l5 16 = wbChMask nA cof := by rw [key 16 (by omega) (by omega) (by omega) (by omega)]; exact f16
  have e24 : frame l5 24 = (if wbChOpp M side nA cof then 1 else 0) := by
    rw [h5 24 (by omega), h4 24 (by omega), f24]
  have hm12 : 4^M*(2*M+1) ≤ 12^k*4^M*(2*M+1) := by
    have : 1 ≤ 12^k := Nat.one_le_pow _ _ (by norm_num)
    rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hmulc : 4^M*(2*M+1) ≤ cx := by omega
  have hmk2 : wbChMask nA cof*(2*M+1) ≤ 4^M*(2*M+1) := Nat.mul_le_mul_right _ hmask.le
  have hcw : cut*2^W ≤ a := by omega
  have hrb30 : rb+1+wbChMask nA cof*(2*M+1) ≤ a := by omega
  have hcx32 : cx+32 ≤ a := by omega
  have p32 : (32:ℤ) ≤ lim.word := by have := hspw 32 (by omega); push_cast at this; exact this
  have pcx : (cx:ℤ)+32 ≤ lim.word := by have := hspw (cx+32) (by omega); push_cast at this; exact this
  have p2M1 : 2*(M:ℤ)+1 ≤ lim.word := by have := hspw (2*M+1) (by omega); push_cast at this; exact this
  have pprod : (4:ℤ)^M*(2*M+1) ≤ lim.word := by
    have := hspw (4^M*(2*M+1)) (by omega); push_cast at this; exact this
  have pcw : (cut:ℤ)*2^W ≤ lim.word := by have := hspw (cut*2^W) (by omega); push_cast at this; exact this
  have prb1 : (rb:ℤ)+1 ≤ lim.word := by have := hspw (rb+1) (by omega); push_cast at this; exact this
  have pmk : (wbChMask nA cof:ℤ)*(2*M+1) ≤ lim.word := by
    have := hspw (wbChMask nA cof*(2*M+1)) (by omega); push_cast at this; exact this
  have ptot : (rb:ℤ)+1+(wbChMask nA cof:ℤ)*(2*M+1) ≤ lim.word := by
    have := hspw (rb+1+wbChMask nA cof*(2*M+1)) (by omega); push_cast at this; exact this
  -- set 27
  refine IEnds.setToThen (((cx+32 : ℕ)) : ℤ) ⟨?_, ?_⟩ (by trivial) (by simp [Expr.cost] <;> omega) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, e0, true_and]
    repeat' apply And.intro
    all_goals first | trivial | (push_cast; first | assumption | linarith) | (rw [abs_of_nonneg (by positivity)]; push_cast; first | assumption | linarith)
  · simp only [Expr.val, Op.eval, e0]; push_cast; ring
  refine IEnds.setToThen (((4^M*(2*M+1) : ℕ)) : ℤ) ⟨?_, ?_⟩ (by trivial) (by simp [Expr.cost] <;> omega) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, frame_setLocal]
    simp [-frame, e13, e15]
    repeat' apply And.intro
    all_goals first | trivial | (push_cast; first | assumption | linarith) | (rw [abs_of_nonneg (by positivity)]; push_cast; first | assumption | linarith)
  · simp only [Expr.val, Op.eval, frame_setLocal]
    simp [-frame, e13, e15]
  refine IEnds.setToThen (((cut*2^W : ℕ)) : ℤ) ⟨?_, ?_⟩ (by trivial) (by simp [Expr.cost] <;> omega) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, frame_setLocal]
    simp [-frame, e8, e12]
    repeat' apply And.intro
    all_goals first | trivial | (push_cast; first | assumption | linarith) | (rw [abs_of_nonneg (by positivity)]; push_cast; first | assumption | linarith)
  · simp only [Expr.val, Op.eval, frame_setLocal]
    simp [-frame, e8, e12]
  refine IEnds.setToThen (((rb+1+wbChMask nA cof*(2*M+1) : ℕ)) : ℤ) ⟨?_, ?_⟩ (by trivial)
    (by simp [Expr.cost] <;> omega) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, frame_setLocal]
    simp [-frame, e9, e15, e16]
    repeat' apply And.intro
    all_goals first | trivial | (push_cast; first | assumption | linarith) | (rw [abs_of_nonneg (by positivity)]; push_cast; first | assumption | linarith)
  · simp only [Expr.val, Op.eval, frame_setLocal]
    simp [-frame, e9, e15, e16]
  have E : WbbEnv Ct base P lim d mem live M k W cut rb tbl rank (wbChMask nA cof) cx a Bd
      (wbChOpp M side nA cof) (wbChRem M nA cof) :=
    { hIC := hIC, hdd := by omega, hdepC := by omega, hk := hk, hW5 := hW5
      hrem := (wbm_rem_le M nA cof).trans (by omega), hcut1 := hcut1, hcut2 := hcut2, hmask := hmask
      hMat := hMat, hroots := hroots, hrb := hrb, hcx := hcx, hblk := by omega, hsp := hsp
      hsw := hsw, hwd := hwd
      hcodeT := fun t ht u hu => (wbm_siteFacts_done (wbChOpp M side nA cof) t (fun _ => false) hk hW ht).2.2.1 u hu }
  have hRg : ∀ L : List ℤ, frame L 3 = rank → frame L 4 = a → frame L 6 = k → frame L 7 = W → frame L 8 = cut →
      frame L 10 = tbl → frame L 11 = ((4^(2*k) : ℕ) : ℤ) → frame L 12 = ((2^W : ℕ) : ℤ) →
      frame L 24 = (if wbChOpp M side nA cof then 1 else 0) → frame L 26 = (wbChRem M nA cof : ℕ) →
      frame L 27 = ((cx+32 : ℕ) : ℤ) → frame L 28 = ((4^M*(2*M+1) : ℕ) : ℤ) →
      frame L 29 = ((cut*2^W : ℕ) : ℤ) → frame L 30 = ((rb+1+wbChMask nA cof*(2*M+1) : ℕ) : ℤ) →
      wbbRegs L M k W cut rb tbl rank (wbChMask nA cof) cx a (wbChOpp M side nA cof) (wbChRem M nA cof) :=
    fun L h3 h4 h6 h7 h8 h10 h11 h12 h24 h26 h27 h28 h29 h30 =>
      ⟨h3, h4, h6, h7, h8, h10, h11, h12, h24, h26, h27, h28, h29, h30⟩
  refine IEnds.seq Ttd (Q₁ := fun σ' r' => ∃ l' μ', σ' = ⟨frame l', μ'⟩ ∧ live ⊆ r' ∧
      wbbFrm mem tbl rank (wbBlk k cut W) a (wbArC k W) μ' ∧
      wbbDone mem μ' r' M k W cut rb tbl rank (wbChMask nA cof) (wbChOpp M side nA cof)
        (wbChRem M nA cof) (k*cut)) ?_ ?_ (by simp only [Expr.cost] <;> omega)
  · refine (wbb_tdOut Ct E (b := b) (le_of_eq (by rw [hb, hY])) (hRg _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      subset_rfl (fun z _ => rfl)).mono ?_ (fun σ' r' h => h)
    · gsimp [e3]
    · gsimp [e4]
    · gsimp [e6]
    · gsimp [e7]
    · gsimp [e8]
    · gsimp [e10]
    · gsimp [e11]
    · gsimp [e12]
    · gsimp [e24]
    · gsimp [f26]
    · gsimp []
    · gsimp []
    · gsimp []
    · gsimp []
    · rw [hTtd]
      simp only [Expr.cost]
      ring_nf
      omega
  · rintro σ' live ⟨l8, μ8, rfl, hlr8, hFrm8, hDone8⟩
    refine IEnds.setTo (0:ℤ) ⟨by simp [Expr.Safe, hw0], by simp [Expr.val]⟩ (by trivial)
      (by simp [Expr.cost] <;> omega) ?_
    refine ⟨hlr8, hFrm8, fun t ht deg hd j hj q hq u hu => ?_⟩
    have hidx : t*cut+deg < k*cut := by
      have := Nat.mul_le_mul_right cut (Nat.succ_le_of_lt ht); rw [Nat.succ_mul] at this; omega
    exact hDone8 t ht deg hd hidx j hj q hq u hu

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierL2WBVO_ch_of_done

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabA2Math` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, A2: the math of the channel visitor
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam Finset

noncomputable section

/-- The mask of strictly increasing coordinates below `S` is below `2^S`. -/
theorem wbA2_mask_lt (S nA : ℕ) (a : ℕ → ℕ) (hv : ∀ i < nA, a i < S)
    (hm : ∀ i i', i < i' → i' < nA → a i < a i') : wbChMask nA a < 2^S := by
  have key : ∀ n, n ≤ nA → 0 < n → wbChMask n a < 2^(a (n-1)+1) := by
    intro n
    induction n with
    | zero => intro _ h; omega
    | succ n ih =>
      intro hn _
      rw [wbb_mask_succ, Nat.add_sub_cancel]
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · simp [wbChMask, pow_succ]
      · have h1 := ih (by omega) hn0
        have h2 : a (n-1) < a n := hm (n-1) n (by omega) (by omega)
        have h3 : 2^(a (n-1)+1) ≤ 2^(a n) := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ]; omega
  rcases Nat.eq_zero_or_pos nA with rfl | h0
  · simp [wbChMask]
  · have h1 := key nA le_rfl h0
    have h2 : 2^(a (nA-1)+1) ≤ 2^S := Nat.pow_le_pow_right (by norm_num) (hv (nA-1) (by omega))
    omega

theorem wbA2_pre_lt {S cut j g : ℕ} (hj : j < cut) (hg : g < S.choose j) :
    l2wcPre S j+g < l2wcPre S cut := by
  have h1 : l2wcPre S (j+1) ≤ l2wcPre S cut := by
    unfold l2wcPre
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have h2 : l2wcPre S (j+1) = l2wcPre S j+S.choose j := by
    unfold l2wcPre; rw [Finset.sum_range_succ]
  omega

/-- The rank of the `c`-th channel is below the copies. -/
theorem wbA2_rank_lt {c P sh u0 : ℕ} (hc : c < P) (hu : u0 < sh) : (c*sh+u0+1) ≤ P*sh := by
  have : (c+1)*sh ≤ P*sh := Nat.mul_le_mul_right _ hc
  nlinarith

/-- A finished channel `(a', g)`. -/
def wbA2Done (mem0 μ : ℕ → ℤ) (r : Set ℤ) (M k W cut sh u0 rb tbl : ℕ) (side : Bool) (a' g : ℕ) : Prop :=
  ∀ t < k, ∀ deg < cut, ∀ j ≤ wbChRem M a' (wbChCo (2*M) a' g)*W/k, ∀ q < W.choose j,
    ∀ u < wbE k W (wbChOpp M side a' (wbChCo (2*M) a' g)) t,
      ((wbCell tbl k cut W ((l2wcPre (2*M) a'+g)*sh+u0) t
          (wbCode k W (wbChOpp M side a' (wbChCo (2*M) a' g)) t u) deg (l2wcPre W j+q) : ℕ) : ℤ) ∈ r ∧
      μ (wbCell tbl k cut W ((l2wcPre (2*M) a'+g)*sh+u0) t
          (wbCode k W (wbChOpp M side a' (wbChCo (2*M) a' g)) t u) deg (l2wcPre W j+q)) =
        wbVal k W (wbChOpp M side a' (wbChCo (2*M) a' g)) t (wbChRem M a' (wbChCo (2*M) a' g))
          (wbJof W j q)
          (fun L => mem0 (rb+1+((L*4^M+wbChMask a' (wbChCo (2*M) a' g))*(2*M+1)+deg))) u

/-- The cells of a finished channel lie in its block. -/
theorem wbA2_cell_lt {M k W cut sh u0 tbl : ℕ} (side : Bool) {a' g : ℕ} (hk : 1 ≤ k) (hW : W ≤ k)
    (hMk : M+1 ≤ k) {t deg j q u : ℕ} (ht : t < k) (hd : deg < cut)
    (hj : j ≤ wbChRem M a' (wbChCo (2*M) a' g)*W/k) (hq : q < W.choose j)
    (hu : u < wbE k W (wbChOpp M side a' (wbChCo (2*M) a' g)) t) :
    ((l2wcPre (2*M) a'+g)*sh+u0)*wbBlk k cut W+tbl ≤
      wbCell tbl k cut W ((l2wcPre (2*M) a'+g)*sh+u0) t
        (wbCode k W (wbChOpp M side a' (wbChCo (2*M) a' g)) t u) deg (l2wcPre W j+q) ∧
    wbCell tbl k cut W ((l2wcPre (2*M) a'+g)*sh+u0) t
        (wbCode k W (wbChOpp M side a' (wbChCo (2*M) a' g)) t u) deg (l2wcPre W j+q) <
      tbl+(((l2wcPre (2*M) a'+g)*sh+u0)+1)*wbBlk k cut W := by
  have hrem : wbChRem M a' (wbChCo (2*M) a' g) ≤ k := by
    have := wbm_rem_le M a' (wbChCo (2*M) a' g); omega
  have hjW : j ≤ W := hj.trans (wbb_ratio_le hk hrem)
  have hc := wbb_pre_lt hjW hq
  have hcode := (wbm_siteFacts_done (W := W) (wbChOpp M side a' (wbChCo (2*M) a' g)) t
    (fun _ => false) hk hW ht).2.2.1 u hu
  have := wbb_cell_lt (tbl := tbl) (k := k) (cut := cut) (W := W) (rank := (l2wcPre (2*M) a'+g)*sh+u0)
    (t := t) (code := wbCode k W (wbChOpp M side a' (wbChCo (2*M) a' g)) t u) (deg := deg)
    (c := l2wcPre W j+q) ht hc hd hcode
  unfold wbBlk
  constructor <;> omega

/-- A finished channel survives a write that keeps the cells below its block end. -/
theorem wbA2_done_keep {mem0 μ μ' : ℕ → ℤ} {r r' : Set ℤ} {M k W cut sh u0 rb tbl : ℕ} {side : Bool}
    {a' g : ℕ} (hk : 1 ≤ k) (hW : W ≤ k) (hMk : M+1 ≤ k) (hr : r ⊆ r')
    (hD : wbA2Done mem0 μ r M k W cut sh u0 rb tbl side a' g)
    (hz : ∀ z, z < tbl+(((l2wcPre (2*M) a'+g)*sh+u0)+1)*wbBlk k cut W → μ' z = μ z) :
    wbA2Done mem0 μ' r' M k W cut sh u0 rb tbl side a' g := by
  intro t ht deg hd j hj q hq u hu
  obtain ⟨h1, h2⟩ := hD t ht deg hd j hj q hq u hu
  have := wbA2_cell_lt (sh := sh) (u0 := u0) (tbl := tbl) side hk hW hMk ht hd hj hq hu
  exact ⟨hr h1, by rw [hz _ this.2]; exact h2⟩

/-- The value of a channel does not depend on the memory beyond the roots. -/
theorem wbA2_done_congr {mem0 mem1 : ℕ → ℤ} {M k W rb : ℕ} {opp : Bool} {t rem : ℕ}
    (hk : 1 ≤ k) (hW : W ≤ k) (ht : t < k) (J : ℕ → Bool) (mask deg u : ℕ)
    (h : ∀ L < 12^k, mem0 (rb+1+((L*4^M+mask)*(2*M+1)+deg)) = mem1 (rb+1+((L*4^M+mask)*(2*M+1)+deg))) :
    wbVal k W opp t rem J (fun L => mem0 (rb+1+((L*4^M+mask)*(2*M+1)+deg))) u =
      wbVal k W opp t rem J (fun L => mem1 (rb+1+((L*4^M+mask)*(2*M+1)+deg))) u := by
  obtain ⟨-, hF2, -⟩ := wbm_siteFacts_done (W := W) opp t J hk hW ht
  unfold wbVal
  dsimp only
  congr 1
  refine wbj_yates_congr _ _ _ _ _ _ _ fun j hj => ?_
  exact wbj_fill_congr _ _ _ _ _ _ _ _ _ _ _ _ _ (h _ (hF2 j hj))

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabA2Visit` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, A2: one channel of the visitor
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam Finset

noncomputable section

/-- The hypotheses of the `WBAll` spec, bundled. -/
structure WBA2Ctx (lim : Limits) (mem0 : ℕ → ℤ) (live0 : Set ℤ)
    (cx M k W cut sh u0 rb tbl aA Bd : ℕ) (side : Bool) : Prop where
  hSeg : Seg mem0 cx (wbCxList M k W cut sh u0 side rb tbl aA)
  hDense : oracleLightDenseSpan live0 cx 15
  hMat : WBMatAt mem0 live0 (cx+32)
  hM : 1 ≤ M
  hMk : M+1 ≤ k
  hW5 : 5*W ≤ k
  hcut1 : 1 ≤ cut
  hcut2 : cut ≤ 2*M+1
  hu0 : u0 < sh
  hroots : ∀ i < 12^k*4^M*(2*M+1), ((rb+1+i : ℕ) : ℤ) ∈ live0 ∧ |mem0 (rb+1+i)| ≤ Bd
  hrb : rb+1+12^k*4^M*(2*M+1) ≤ cx
  hcx : cx+128 ≤ tbl
  hblk : tbl+l2wcPre (2*M) cut*sh*wbBlk k cut W ≤ aA
  hsp : aA+wbArA M k W ≤ lim.space
  hsw : (lim.space : ℤ) ≤ lim.word
  hwd : ((wbWord k Bd : ℕ) : ℤ) ≤ lim.word

/-- The cost bound of the sizes (`wbLine` is twice the sum). -/
def wbA2Y (M k W cut j : ℕ) : ℕ :=
  k*cut*wbBall W ((M-j)/2*W/k)*(wbQ k W+1)*(2*k+1)

theorem wbA2_co_eq {S j : ℕ} (hj : j ≤ S) (g : ℕ) : wbChCo S j g = (selectorSubsetSequence hj g).coords := by
  unfold wbChCo; rw [dif_pos hj]

/-- The invariant of the inner loop, before channel `g` of size `j`. -/
def wbA2Inv (cx M k W cut sh u0 rb tbl aA : ℕ) (side : Bool) (mem0 : ℕ → ℤ) (live0 : Set ℤ)
    (j : ℕ) (hj : j ≤ 2*M) (g : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  (∃ y10 : ℤ, σ.loc = frame (wbA2Fr cx cut sh u0 aA ((2*M : ℕ) : ℤ) ((aA+(2*M+4) : ℕ) : ℤ) j
      ((l2wcPre (2*M) j+g : ℕ) : ℤ) (if g < (2*M).choose j then 1 else 0) y10)) ∧
  (∀ i < j, σ.mem (aA+i) = (((selectorSubsetSequence hj g).coords i : ℕ) : ℤ)) ∧
  (∀ z, (z < tbl ∨ aA+wbArA M k W ≤ z) → σ.mem z = mem0 z) ∧ live0 ⊆ r ∧
  oracleLightDenseSpan r aA j ∧
  (∀ a'' < j, ∀ g'' < (2*M).choose a'', wbA2Done mem0 σ.mem r M k W cut sh u0 rb tbl side a'' g'') ∧
  (∀ g'' < g, wbA2Done mem0 σ.mem r M k W cut sh u0 rb tbl side j g'')

theorem wbA2_pre_mono {S a b : ℕ} (h : a ≤ b) : l2wcPre S a ≤ l2wcPre S b := by
  unfold l2wcPre
  exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

theorem wbA2_ball_mono (W : ℕ) {a b : ℕ} (h : a ≤ b) : wbBall W a ≤ wbBall W b :=
  wbA2_pre_mono (by omega)

/-- The chain of the budgets. -/
theorem wbA2_Y_ge {M k W cut j rem : ℕ} (hk : 1 ≤ k) (hrem : rem ≤ (M-j)/2) :
    k*cut*wbBall W (rem*W/k)*(wbQ k W+1)*(2*k+1) ≤ wbA2Y M k W cut j := by
  unfold wbA2Y
  have h1 : rem*W/k ≤ (M-j)/2*W/k := Nat.div_le_div_right (Nat.mul_le_mul_right _ hrem)
  have h2 := wbA2_ball_mono W h1
  have h3 : k*cut*wbBall W (rem*W/k) ≤ k*cut*wbBall W ((M-j)/2*W/k) := Nat.mul_le_mul_left _ h2
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ h3) le_rfl

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
theorem wbA2_visit_iends (B : WBCh) {base : ℕ} (hB : Installed P (base+4) (B.lib (base+4)))
    (hSuffix : P[base+1]? = some selectorSubsetSuffixBody)
    (hPivot : P[base+2]? = some selectorSubsetPivotBody)
    (hStep : P[base+3]? = some (selectorSubsetStepBody (base+2) (base+1)))
    {mem0 : ℕ → ℤ} {live0 : Set ℤ} {cx M k W cut sh u0 rb tbl aA Bd : ℕ} {side : Bool}
    (hc : WBA2Ctx lim mem0 live0 cx M k W cut sh u0 rb tbl aA Bd side)
    (hdep : d + B.depth + 2 ≤ lim.depth) {j : ℕ} (hjc : j < cut) (hj : j ≤ 2*M)
    {g : ℕ} (hg : g < (2*M).choose j)
    {σ : State} {r : Set ℤ} (hI : wbA2Inv cx M k W cut sh u0 rb tbl aA side mem0 live0 j hj g σ r) :
    IEnds lim P d (wbA2Inner (base+3) (base+4+B.entry)) σ r
      (B.C*(wbA2Y M k W cut j+(M+1)^2)+60*(2*M)+200)
      (wbA2Inv cx M k W cut sh u0 rb tbl aA side mem0 live0 j hj (g+1)) := by
  obtain ⟨⟨y10, hloc⟩, hco, hmem, hlive, hdense, hdone1, hdone2⟩ := hI
  obtain ⟨loc, mem⟩ := σ
  simp only at hloc hco hmem hdone1 hdone2
  subst hloc
  have hsw := hc.hsw
  have hM := hc.hM
  have hMk := hc.hMk
  have hk : 1 ≤ k := by omega
  have hW : W ≤ k := by have := hc.hW5; omega
  have hspw : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    (by exact_mod_cast hx : (x : ℤ) ≤ lim.space).trans hsw
  have hArA : aA+(2*M+4)+wbArC k W ≤ lim.space := by
    have := hc.hsp; unfold wbArA at this; omega
  have hPre := wbA2_pre_lt (S := 2*M) hjc hg
  have hcut_pre : l2wcPre (2*M) cut*sh*wbBlk k cut W ≤ aA-tbl := by have := hc.hblk; omega
  set c := l2wcPre (2*M) j+g with hcdef
  set rk := c*sh+u0 with hrk
  have hrk1 : rk+1 ≤ l2wcPre (2*M) cut*sh := wbA2_rank_lt hPre hc.hu0
  have hblk1 : tbl+(rk+1)*wbBlk k cut W ≤ aA := by
    have := Nat.mul_le_mul_right (wbBlk k cut W) hrk1
    have := hc.hblk
    nlinarith
  have hblkpos : 1 ≤ wbBlk k cut W := by
    unfold wbBlk
    have : 1 ≤ 4^(2*k) := Nat.one_le_pow _ _ (by norm_num)
    have : 1 ≤ 2^W := Nat.one_le_pow _ _ (by norm_num)
    have h1 : 1 ≤ k*4^(2*k) := Nat.mul_pos (by omega) (by omega)
    have h2 : 1 ≤ k*4^(2*k)*cut := Nat.mul_pos h1 (by have := hc.hcut1; omega)
    exact Nat.mul_pos h2 (by omega)
  have hrk_aA : rk+1 ≤ aA := by
    have : rk+1 ≤ (rk+1)*wbBlk k cut W := Nat.le_mul_of_pos_right _ hblkpos
    omega
  have hrkw : (rk : ℤ) ≤ lim.word := hspw rk (by omega)
  have hcrk : c ≤ rk := by
    have := hc.hu0
    have : c ≤ c*sh := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hc1w : ((l2wcPre (2*M) j+(g+1) : ℕ) : ℤ) ≤ lim.word := hspw _ (by omega)
  have hAw : ((aA+(2*M+4) : ℕ) : ℤ) ≤ lim.word := hspw _ (by omega)
  have haw : (aA : ℤ) ≤ lim.word := hspw _ (by omega)
  have hone : (1 : ℤ) ≤ lim.word := by
    have := hspw 128 (by have := hc.hcx; omega); push_cast at this; linarith
  have hw0 : (0 : ℤ) ≤ lim.word := by linarith
  -- the coordinates
  have hcoE : wbChCo (2*M) j g = (selectorSubsetSequence hj g).coords := wbA2_co_eq hj g
  have hav : ∀ i < j, (selectorSubsetSequence hj g).coords i < 2*M := fun i hi =>
    (selectorSubsetSequence hj g).coords_valid.1 i hi
  have hmono : ∀ i i', i < i' → i' < j → (selectorSubsetSequence hj g).coords i <
      (selectorSubsetSequence hj g).coords i' := fun i i' h1 h2 =>
    (selectorSubsetSequence hj g).coords_valid.2 i i' h1 h2
  have hmask : wbChMask j (wbChCo (2*M) j g) < 4^M := by
    rw [hcoE, show 4^M = 2^(2*M) by rw [pow_mul]; norm_num]
    exact wbA2_mask_lt (2*M) j _ hav hmono
  have hcoA : ∀ i < j, mem (aA+i) = ((wbChCo (2*M) j g i : ℕ) : ℤ) := by
    intro i hi; rw [hcoE]; exact hco i hi
  have hmem0 : ∀ z, z < tbl → mem z = mem0 z := fun z hz => hmem z (Or.inl hz)
  unfold wbA2Inner wbA2Fr
  -- the rank
  have hv8 : (((c : ℕ) : ℤ)*(sh : ℤ)+(u0 : ℤ)) = ((rk : ℕ) : ℤ) := by rw [hrk]; push_cast; ring
  d0set ((rk : ℕ) : ℤ)
  have hSeg' : Seg mem cx (wbCxList M k W cut sh u0 side rb tbl aA) := fun i hi => by
    rw [hmem0 (cx+i) (by have := hc.hcx; have : i < 15 := by simpa [wbCxList] using hi
                         omega)]
    exact hc.hSeg i hi
  have hDense' : oracleLightDenseSpan r cx 15 := fun i h0 h1 => hlive (hc.hDense i h0 h1)
  have hMat' : WBMatAt mem r (cx+32) := fun i hi => by
    refine ⟨?_, hlive (hc.hMat i hi).2⟩
    rw [hmem0 (cx+32+i) (by have := hc.hcx; omega)]
    exact (hc.hMat i hi).1
  have hroots' : ∀ i < 12^k*4^M*(2*M+1), ((rb+1+i : ℕ) : ℤ) ∈ r ∧ |mem (rb+1+i)| ≤ Bd := fun i hi => by
    obtain ⟨h1, h2⟩ := hc.hroots i hi
    refine ⟨hlive h1, ?_⟩
    rw [hmem0 (rb+1+i) (by have := hc.hrb; have := hc.hcx; omega)]
    exact h2
  have hco' : ∀ i < j, mem (aA+i) = ((wbChCo (2*M) j g i : ℕ) : ℤ) ∧ wbChCo (2*M) j g i < 2*M ∧
      ((aA+i : ℕ) : ℤ) ∈ r := fun i hi =>
    ⟨hcoA i hi, by rw [hcoE]; exact hav i hi, by simpa using hdense i (by omega) (by exact_mod_cast hi)⟩
  have hspB := B.spec (base+4) P hB lim (d+1) mem r cx aA j rk (aA+(2*M+4)) M k W cut sh u0 rb tbl aA Bd
    side (wbChCo (2*M) j g) hSeg' hDense' hMat' hc.hM hc.hMk hc.hW5 hc.hcut1 hc.hcut2 hroots' hc.hrb hc.hcx
    hblk1 hj hmask (by omega) hco' hArA (by omega) hsw hc.hwd
  have hTB : B.C*(k*cut*wbBall W (wbChRem M j (wbChCo (2*M) j g)*W/k)*(wbQ k W+1)*(2*k+1)+(M+1)^2) ≤
      B.C*(wbA2Y M k W cut j+(M+1)^2) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (wbA2_Y_ge hk (wbm_rem_le M j _)) _)
  refine IEnds.callToThen (hspB.mono hTB (fun _ _ _ h => h)) ⟨?_, ?_⟩ ?_ (by omega) ?_ ?_
  · intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl <;> trivial
  · simp [Expr.val, frame, setLocal]
  · intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl <;> simp [OracleNativeExpressionReads]
  · simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  rintro ret μ2 r2 ⟨hr12, hF2, hE2⟩
  have hprev : ∀ c'' < c, ∀ z, z < tbl+(c''*sh+u0+1)*wbBlk k cut W → μ2 z = mem z := by
    intro c'' hc'' z hz
    refine hF2 z (Or.inl ?_)
    have h1 : c''*sh+u0+1 ≤ rk := by
      have : (c''+1)*sh ≤ c*sh := Nat.mul_le_mul_right _ hc''
      have := hc.hu0
      rw [hrk]; nlinarith
    have := Nat.mul_le_mul_right (wbBlk k cut W) h1
    omega
  have hA2 : ∀ i < j, μ2 (aA+i) = (((selectorSubsetSequence hj g).coords i : ℕ) : ℤ) := by
    intro i hi
    rw [hF2 _ (Or.inr (Or.inl ⟨by omega, by omega⟩))]
    exact hco i hi
  have hspan2 : oracleLightDenseSpan r2 (aA : ℤ) (j : ℤ) := fun i h0 h1 =>
    hr12 (hdense i h0 h1)
  d0set (((l2wcPre (2*M) j+(g+1) : ℕ)) : ℤ)
  have hS2 : aA+j ≤ lim.space := by have := hc.hsp; unfold wbArA at this; omega
  refine IEnds.callToThen (l2wc_step_imeets (d := d+1) (k := j) (n := 2*M) (ptr := aA) (μ := μ2) (r := r2)
    (fun i => (selectorSubsetSequence hj g).coords i) hStep hPivot hSuffix hA2 hav hj hS2
    (hspw _ (by omega)) hsw hone (by omega) hspan2) ⟨?_, ?_⟩ ?_ (by omega) ?_ ?_
  · intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl|rfl|rfl <;> trivial
  · simp [Expr.val, frame, setLocal]
  · intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl|rfl|rfl <;> simp [OracleNativeExpressionReads]
  · simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  rintro ret3 μ3 r3 ⟨hst, hr23, hd3⟩
  dsimp only at hst
  have hK3 : ∀ z, (z < aA ∨ aA+j ≤ z) → μ3 z = μ2 z := by
    intro z hz
    by_cases hq : selectorSubsetPivot (selectorSubsetSequence hj g).coords (2*M) j j = 0
    · rw [if_pos hq] at hst; rw [hst.2]
    · rw [if_neg hq] at hst; exact hst.2.2 z (by simp only [Outside]; omega)
  have haS : ∀ i < j, (selectorSubsetSequence hj (g+1)).coords i =
      if selectorSubsetPivot (selectorSubsetSequence hj g).coords (2*M) j j = 0 ∨
          i < selectorSubsetPivot (selectorSubsetSequence hj g).coords (2*M) j j-1
        then (selectorSubsetSequence hj g).coords i
      else (selectorSubsetSequence hj g).coords (selectorSubsetPivot (selectorSubsetSequence hj g).coords (2*M) j j-1)+1+
        (i-(selectorSubsetPivot (selectorSubsetSequence hj g).coords (2*M) j j-1)) :=
    fun i hi => selectorSubsetSequence_step hj hg hi
  have haE : selectorSubsetPivot (selectorSubsetSequence hj g).coords (2*M) j j = 0 ↔ ¬ g+1 < (2*M).choose j :=
    selectorSubsetSequence_stop hj hg
  have hret : ret3 = (if g+1 < (2*M).choose j then 1 else 0) := by
    by_cases hq : selectorSubsetPivot (selectorSubsetSequence hj g).coords (2*M) j j = 0
    · rw [if_pos hq] at hst; rw [hst.1, if_neg (haE.1 hq)]
    · rw [if_neg hq] at hst; rw [hst.1, if_pos (by by_contra h; exact hq (haE.2 h))]
  have hcoord3 : ∀ i < j, μ3 (aA+i) = (((selectorSubsetSequence hj (g+1)).coords i : ℕ) : ℤ) := by
    intro i hi
    rw [haS i hi]
    by_cases hq : selectorSubsetPivot (selectorSubsetSequence hj g).coords (2*M) j j = 0
    · rw [if_pos hq] at hst
      rw [hst.2, if_pos (Or.inl hq)]; exact hA2 i hi
    · rw [if_neg hq] at hst
      rw [hst.2.1 i hi]
      by_cases hi' : i < selectorSubsetPivot (selectorSubsetSequence hj g).coords (2*M) j j-1
      · simp [hq, hi']
      · simp [hq, hi']
  have hr3' : r ⊆ r3 := hr12.trans hr23
  have hr3 : live0 ⊆ r3 := hlive.trans hr3'
  have hlt_aA : ∀ c'', c'' < c → tbl+(c''*sh+u0+1)*wbBlk k cut W ≤ aA := by
    intro c'' hc''
    have h1 : c''*sh+u0+1 ≤ rk+1 := by
      have : (c''+1)*sh ≤ c*sh := Nat.mul_le_mul_right _ hc''
      have := hc.hu0
      rw [hrk]; nlinarith
    have := Nat.mul_le_mul_right (wbBlk k cut W) h1
    omega
  have hz3 : ∀ c'' < c, ∀ z, z < tbl+(c''*sh+u0+1)*wbBlk k cut W → μ3 z = mem z := by
    intro c'' hc'' z hz
    rw [hK3 z (Or.inl (by have := hlt_aA c'' hc''; omega)), hprev c'' hc'' z hz]
  refine IEnds.skip ⟨⟨ret, ?_⟩, hcoord3, ?_, hr3, hd3, ?_, ?_⟩
  · rw [hret]; simp [wbA2Fr, frame, setLocal]
  · intro z hz
    show μ3 z = mem0 z
    rcases hz with hz | hz
    · rw [hK3 z (Or.inl (by omega)), hF2 z (Or.inl (by omega)), hmem z (Or.inl hz)]
    · have h2 : aA+j ≤ z := by unfold wbArA wbArC at hz; omega
      rw [hK3 z (Or.inr h2), hF2 z (Or.inr (Or.inr (by unfold wbArA at hz; omega))), hmem z (Or.inr hz)]
  · intro a'' ha'' g'' hg''
    have hlt : l2wcPre (2*M) a''+g'' < c :=
      (wbA2_pre_lt (S := 2*M) (cut := j) ha'' hg'').trans_le (by
        rw [hcdef]; exact Nat.le_add_right _ _)
    exact wbA2_done_keep hk hW hMk hr3' (hdone1 a'' ha'' g'' hg'') (hz3 _ hlt)
  · intro g'' hg''
    by_cases hgg : g'' = g
    · rw [hgg]
      intro t ht deg hd j' hj' q hq u hu
      obtain ⟨hl2, hv2⟩ := hE2 t ht deg hd j' hj' q hq u hu
      have hcl := wbA2_cell_lt (sh := sh) (u0 := u0) (tbl := tbl) side hk hW hMk ht hd hj' hq hu
      refine ⟨hr23 hl2, ?_⟩
      dsimp only
      have hb2 : tbl+(((l2wcPre (2*M) j+g)*sh+u0)+1)*wbBlk k cut W ≤ aA := hblk1
      rw [hK3 _ (Or.inl (by have := hcl.2; omega)), hv2]
      refine wbA2_done_congr hk hW ht _ _ _ _ fun L hL => ?_
      have := wbb_data_lt (k := k) (M := M) (cut := cut) (mask := wbChMask j (wbChCo (2*M) j g))
        (deg := deg) hL hmask hd hc.hcut2
      rw [hmem0 _ (by have := hc.hrb; have := hc.hcx; omega)]
    · refine wbA2_done_keep hk hW hMk hr3' (hdone2 g'' (by omega)) (hz3 _ ?_)
      rw [hcdef]; omega

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabA2Outer` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, A2: one size of the visitor
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam Finset

noncomputable section

/-- The budget of one size. -/
def wbA2Tj (CB M k W cut j : ℕ) : ℕ :=
  (2*M).choose j*(CB*(wbA2Y M k W cut j+(M+1)^2)+60*(2*M)+210)+16*(2*M)+100

/-- The invariant of the outer loop, before size `j`. -/
def wbA2Out (cx M k W cut sh u0 rb tbl aA : ℕ) (side : Bool) (mem0 : ℕ → ℤ) (live0 : Set ℤ)
    (j : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  (∃ y9 y10 : ℤ, σ.loc = frame (wbA2Fr cx cut sh u0 aA ((2*M : ℕ) : ℤ) ((aA+(2*M+4) : ℕ) : ℤ) j
      ((l2wcPre (2*M) j : ℕ) : ℤ) y9 y10)) ∧
  (∀ z, (z < tbl ∨ aA+wbArA M k W ≤ z) → σ.mem z = mem0 z) ∧ live0 ⊆ r ∧
  (∀ a'' < j, ∀ g'' < (2*M).choose a'', wbA2Done mem0 σ.mem r M k W cut sh u0 rb tbl side a'' g'')

theorem wbA2_pre_succ (S j : ℕ) : l2wcPre S (j+1) = l2wcPre S j + S.choose j := by
  unfold l2wcPre; rw [Finset.sum_range_succ]

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem wbA2_inner_iends (B : WBCh) {base : ℕ} (hB : Installed P (base+4) (B.lib (base+4)))
    (hSuffix : P[base+1]? = some selectorSubsetSuffixBody)
    (hPivot : P[base+2]? = some selectorSubsetPivotBody)
    (hStep : P[base+3]? = some (selectorSubsetStepBody (base+2) (base+1)))
    {mem0 : ℕ → ℤ} {live0 : Set ℤ} {cx M k W cut sh u0 rb tbl aA Bd : ℕ} {side : Bool}
    (hc : WBA2Ctx lim mem0 live0 cx M k W cut sh u0 rb tbl aA Bd side)
    (hdep : d + B.depth + 2 ≤ lim.depth) {j : ℕ} (hjc : j < cut) (hj : j ≤ 2*M)
    {σ : State} {r : Set ℤ} (hI : wbA2Inv cx M k W cut sh u0 rb tbl aA side mem0 live0 j hj 0 σ r) :
    IEnds lim P d (.while (Light.k 0 <' v 9) (wbA2Inner (base+3) (base+4+B.entry))) σ r
      ((2*M).choose j*(B.C*(wbA2Y M k W cut j+(M+1)^2)+60*(2*M)+210)+4)
      (wbA2Inv cx M k W cut sh u0 rb tbl aA side mem0 live0 j hj ((2*M).choose j)) := by
  have hCpos : 0 < (2*M).choose j := Nat.choose_pos hj
  have hone : (1 : ℤ) ≤ lim.word := by
    have h := hc.hwd; unfold wbWord at h
    have : (1:ℤ) ≤ 16^(k+1)*((Bd:ℤ)+1) := by
      have h1 : (1:ℤ) ≤ 16^(k+1) := one_le_pow₀ (by norm_num)
      have h2 : (1:ℤ) ≤ (Bd:ℤ)+1 := by have : (0:ℤ) ≤ Bd := Nat.cast_nonneg _; omega
      nlinarith
    push_cast at h; nlinarith [(Nat.cast_nonneg (α := ℤ) k)]
  refine IEnds.mono (IEnds.while (c := Light.k 0 <' v 9)
    (wbA2Inv cx M k W cut sh u0 rb tbl aA side mem0 live0 j hj) ((2*M).choose j)
    (B.C*(wbA2Y M k W cut j+(M+1)^2)+60*(2*M)+200) hI ?_ ?_) ?_ (fun _ _ h => h)
  · intro i σ' r' hi hIi
    have hv9 : σ'.loc 9 = 1 := by
      obtain ⟨⟨y10, hl⟩, -⟩ := hIi
      rw [hl]; simp [wbA2Fr, frame, hi]
    refine ⟨⟨by simp [Expr.Safe]; omega, trivial⟩, ?_, ⟨trivial, trivial⟩, ?_⟩
    · simp [Cond.Holds, Expr.val, hv9]
    · exact wbA2_visit_iends B hB hSuffix hPivot hStep hc hdep hjc hj hi hIi
  · intro σ' r' hIn
    have hv9 : σ'.loc 9 = 0 := by
      obtain ⟨⟨y10, hl⟩, -⟩ := hIn
      rw [hl]; simp [wbA2Fr, frame]
    refine ⟨⟨by simp [Expr.Safe]; omega, trivial⟩, ?_, ⟨trivial, trivial⟩, hIn⟩
    simp [Cond.Holds, Expr.val, hv9]
  · have hc3 : (Light.k 0 <' v 9).cost = 3 := by decide
    rw [hc3]
    obtain ⟨Y, hY⟩ : ∃ Y, Y = B.C*(wbA2Y M k W cut j+(M+1)^2)+60*(2*M)+200 := ⟨_, rfl⟩
    have e1 : B.C*(wbA2Y M k W cut j+(M+1)^2)+60*(2*M)+210 = Y+10 := by omega
    rw [← hY, e1]
    have h1 : (2*M).choose j*(3+1+Y) ≤ (2*M).choose j*(Y+10) := Nat.mul_le_mul_left _ (by omega)
    omega

set_option maxHeartbeats 8000000 in
theorem wbA2_outer_iends (B : WBCh) {base : ℕ} (hB : Installed P (base+4) (B.lib (base+4)))
    (hSuffix : P[base+1]? = some selectorSubsetSuffixBody)
    (hPivot : P[base+2]? = some selectorSubsetPivotBody)
    (hStep : P[base+3]? = some (selectorSubsetStepBody (base+2) (base+1)))
    {mem0 : ℕ → ℤ} {live0 : Set ℤ} {cx M k W cut sh u0 rb tbl aA Bd : ℕ} {side : Bool}
    (hc : WBA2Ctx lim mem0 live0 cx M k W cut sh u0 rb tbl aA Bd side)
    (hdep : d + B.depth + 2 ≤ lim.depth) {j : ℕ} (hjc : j < cut)
    {σ : State} {r : Set ℤ} (hI : wbA2Out cx M k W cut sh u0 rb tbl aA side mem0 live0 j σ r) :
    IEnds lim P d (wbA2Outer (base+1) (base+3) (base+4+B.entry)) σ r
      (wbA2Tj B.C M k W cut j)
      (wbA2Out cx M k W cut sh u0 rb tbl aA side mem0 live0 (j+1)) := by
  obtain ⟨⟨y9, y10, hloc⟩, hmem, hlive, hdone⟩ := hI
  obtain ⟨loc, mem⟩ := σ
  simp only at hloc hmem hdone
  subst hloc
  have hj : j ≤ 2*M := by have := hc.hcut2; omega
  have hsw := hc.hsw
  have hArA := hc.hsp
  have hb0 := hc.hblk
  have hcx0 := hc.hcx
  unfold wbArA at hArA
  have hspw : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    (by exact_mod_cast hx : (x : ℤ) ≤ lim.space).trans hsw
  have hone : (1 : ℤ) ≤ lim.word := by
    have := hspw 128 (by omega); push_cast at this; linarith
  have hw0 : (0 : ℤ) ≤ lim.word := by linarith
  have hjw : (j : ℤ) ≤ lim.word := by have := hspw j (by omega); exact_mod_cast this
  have hCpos : 0 < (2*M).choose j := Nat.choose_pos hj
  unfold wbA2Outer wbA2Fr wbA2Tj
  refine IEnds.callToThen (l2wc_suffix_imeets (d := d+1) (len := j) (ptr := aA) (first := 0)
    (μ := mem) (r := r) hSuffix (by omega) (by simpa using hjw) hsw hone) ⟨?_, ?_⟩ ?_ (by omega) ?_ ?_
  · intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl|rfl|rfl
    · trivial
    · trivial
    · simpa [Expr.Safe] using hw0
  · simp [Expr.val, frame, setLocal]
  · intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl|rfl|rfl <;> simp [OracleNativeExpressionReads]
  · simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  rintro ret μ1 r1 ⟨hv1, hso1, hr1, hd1⟩
  d0set (1 : ℤ)
  have hI0 : wbA2Inv cx M k W cut sh u0 rb tbl aA side mem0 live0 j hj 0
      ⟨frame [(cx : ℤ), cut, sh, u0, aA, ((2*M : ℕ) : ℤ), ((aA+(2*M+4) : ℕ) : ℤ), j,
        ((l2wcPre (2*M) j : ℕ) : ℤ), 1, ret], μ1⟩ r1 := by
    refine ⟨⟨ret, ?_⟩, ?_, ?_, hlive.trans hr1, hd1, ?_, fun g hg => absurd hg (by omega)⟩
    · simp [wbA2Fr, hCpos]
    · intro i hi
      show μ1 (aA+i) = _
      rw [hv1 i hi, selectorSubsetSequence_first hj i hi]; simp
    · intro z hz
      show μ1 z = mem0 z
      rw [hso1 z (by simp only [Outside]; rcases hz with h | h
                     · omega
                     · unfold wbArA at h; omega)]
      exact hmem z hz
    · intro a'' ha'' g'' hg''
      have hP : l2wcPre (2*M) a''+g'' < l2wcPre (2*M) cut := wbA2_pre_lt (by omega) hg''
      have h1 := wbA2_rank_lt hP hc.hu0
      have h2 := Nat.mul_le_mul_right (wbBlk k cut W) h1
      refine wbA2_done_keep (by have := hc.hMk; omega) (by have := hc.hW5; have := hc.hMk; omega)
        hc.hMk hr1 (hdone a'' ha'' g'' hg'') (fun z hz => hso1 z (Or.inl ?_))
      have h3 : l2wcPre (2*M) cut*sh*wbBlk k cut W = (l2wcPre (2*M) cut*sh)*wbBlk k cut W := rfl
      omega
  refine IEnds.seq ((2*M).choose j*(B.C*(wbA2Y M k W cut j+(M+1)^2)+60*(2*M)+210)+4)
    (wbA2_inner_iends B hB hSuffix hPivot hStep hc hdep hjc hj hI0) ?_
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
  rintro ⟨loc', mem'⟩ r' ⟨⟨y10', hl'⟩, hco', hmem', hlive', hdense', hdone1', hdone2'⟩
  simp only at hl' hmem' hdone1' hdone2'
  subst hl'
  unfold wbA2Fr
  d0set ((j+1 : ℕ) : ℤ)
  refine IEnds.skip ⟨⟨0, y10', ?_⟩, hmem', hlive', ?_⟩
  · rw [wbA2_pre_succ]; simp [wbA2Fr]
  · intro a'' ha'' g'' hg''
    by_cases hjj : a'' = j
    · subst hjj; exact hdone2' g'' hg''
    · exact hdone1' a'' (by omega) g'' hg''

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabA2Time` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, A2: the clock
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam Finset

noncomputable section

theorem wbA2_line_eq (M k W cut : ℕ) :
    wbLine M k W cut = ∑ i ∈ range cut, 2*((2*M).choose i*wbA2Y M k W cut i) := by
  unfold wbLine
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  unfold wbA2Y
  ring

theorem wbA2_ball_pos (W cap : ℕ) : 1 ≤ wbBall W cap := by
  unfold wbBall l2wcPre
  calc 1 = W.choose 0 := by simp
    _ ≤ _ := Finset.single_le_sum (f := fun i => W.choose i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.succ_pos _))

theorem wbA2_Y_facts {M k W cut j : ℕ} (hMk : M+1 ≤ k) (hcut1 : 1 ≤ cut) :
    k*(2*k+1) ≤ wbA2Y M k W cut j ∧ (M+1)^2 ≤ wbA2Y M k W cut j := by
  have hk : 1 ≤ k := by omega
  have hb := wbA2_ball_pos W ((M-j)/2*W/k)
  have hq : 1 ≤ wbQ k W+1 := Nat.succ_pos _
  have h1 : k*(2*k+1) ≤ wbA2Y M k W cut j := by
    unfold wbA2Y
    calc k*(2*k+1) = k*1*1*1*(2*k+1) := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl hcut1) hb) hq) le_rfl
  refine ⟨h1, ?_⟩
  have : (M+1)^2 ≤ k*(2*k+1) := by nlinarith
  omega

theorem wbA2_term {CB M k W cut j : ℕ} (hMk : M+1 ≤ k) (hcut1 : 1 ≤ cut) (hj : j ≤ 2*M) :
    3+1+wbA2Tj CB M k W cut j ≤ (CB+78)*(2*((2*M).choose j*wbA2Y M k W cut j)) := by
  obtain ⟨hY1, hY2⟩ := wbA2_Y_facts (W := W) (j := j) hMk hcut1
  have hk : 1 ≤ k := by omega
  have hch : 1 ≤ (2*M).choose j := Nat.choose_pos hj
  obtain ⟨Y, hY⟩ : ∃ Y, Y = wbA2Y M k W cut j := ⟨_, rfl⟩
  obtain ⟨ch, hch'⟩ : ∃ ch, ch = (2*M).choose j := ⟨_, rfl⟩
  rw [← hY] at hY1 hY2 ⊢
  rw [← hch'] at hch ⊢
  unfold wbA2Tj
  rw [← hY, ← hch']
  have h3k : 3*k ≤ k*(2*k+1) := by nlinarith
  have h1 : 120*M+210 ≤ 110*Y := by nlinarith
  have h2 : 32*M+104 ≤ 46*Y := by nlinarith
  have h4 : ch*(CB*(Y+(M+1)^2)+60*(2*M)+210) ≤ ch*(CB*(2*Y)+110*Y) := by
    apply Nat.mul_le_mul_left
    have : CB*(Y+(M+1)^2) ≤ CB*(2*Y) := Nat.mul_le_mul_left _ (by omega)
    omega
  have h5 : 46*Y ≤ ch*(46*Y) := Nat.le_mul_of_pos_left _ (by omega)
  have e : (CB+78)*(2*(ch*Y)) = ch*(CB*(2*Y)+110*Y)+ch*(46*Y) := by ring
  rw [e]
  omega

theorem wbA2_time (CB M k W cut : ℕ) (hMk : M+1 ≤ k) (hcut1 : 1 ≤ cut) (hcut2 : cut ≤ 2*M+1) :
    ∑ i ∈ range cut, (3+1+wbA2Tj CB M k W cut i)+(3+1)+100 ≤ (CB+200)*(wbLine M k W cut+1) := by
  have hsum : ∑ i ∈ range cut, (3+1+wbA2Tj CB M k W cut i) ≤ (CB+78)*wbLine M k W cut := by
    rw [wbA2_line_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => wbA2_term hMk hcut1 (by have := Finset.mem_range.mp hi; omega)
  have hL : 1 ≤ wbLine M k W cut := by
    rw [wbA2_line_eq]
    have h0 : 0 ∈ range cut := Finset.mem_range.mpr (by omega)
    have := Finset.single_le_sum (f := fun i => 2*((2*M).choose i*wbA2Y M k W cut i))
      (fun _ _ => Nat.zero_le _) h0
    have hY := (wbA2_Y_facts (W := W) (j := 0) hMk hcut1).1
    simp only [Nat.choose_zero_right, one_mul] at this
    have : 1 ≤ k*(2*k+1) := Nat.mul_pos (by omega) (by omega)
    omega
  have e : (CB+200)*(wbLine M k W cut+1) = (CB+200)*wbLine M k W cut+(CB+200) := by ring
  have : (CB+78)*wbLine M k W cut ≤ (CB+200)*wbLine M k W cut := Nat.mul_le_mul_right _ (by omega)
  omega

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabA2Main` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, A2: the whole visitor
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam Finset

noncomputable section

set_option hygiene false in
/-- One load of a context word. -/
macro "a2ld " i:term:max z:term:max hb:term:max : tactic =>
  `(tactic| (refine IEnds.setToThen $z (wbA2_ldi hc (l := _) (by gsimp [h00]) hmu0 subset_rfl (i := $i) (by omega) (by omega) $z (fun h => by simp [wbCxList]) $hb).1 (wbA2_ldi hc (l := _) (by gsimp [h00]) hmu0 subset_rfl (i := $i) (by omega) (by omega) $z (fun h => by simp [wbCxList]) $hb).2 (by simp [Expr.cost] <;> omega) ?_))

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem wbA2_whileSum {σ : State} {r : Set ℤ} {c : Cond} {s : Stmt} {Q : State → Set ℤ → Prop}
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
      obtain ⟨h1, h2, h3, h4⟩ := hn σ r hi
      exact ⟨σ, _, r, .whileFalse h1 h2 h3, by rw [Finset.sum_range_zero]; omega, h4⟩
    | succ j ih =>
      intro i σ r hij hi
      obtain ⟨h1, h2, h3, σ', k₁, r', he₁, hk₁, hi'⟩ := hs i σ r (by omega) hi
      obtain ⟨σ'', k₂, r'', he₂, hk₂, hq⟩ := ih (i+1) σ' r' (by omega) hi'
      refine ⟨σ'', _, r'', .whileTrue h1 h2 h3 he₁ he₂, ?_, hq⟩
      rw [Finset.sum_range_succ', Finset.sum_congr rfl (fun q _ => by rw [show i+(q+1) = i+1+q by omega] :
        ∀ q ∈ Finset.range j, (c.cost+1+b (i+(q+1))) = (c.cost+1+b (i+1+q)))]
      simp only [Nat.add_zero]
      omega
  have := aux n 0 σ r (by omega) hI
  simpa only [Nat.zero_add] using this

/-- A load of a context word. -/
theorem wbA2_ldi {mem0 : ℕ → ℤ} {live0 : Set ℤ} {cx M k W cut sh u0 rb tbl aA Bd : ℕ} {side : Bool}
    (hc : WBA2Ctx lim mem0 live0 cx M k W cut sh u0 rb tbl aA Bd side) {l : List ℤ} {μ : ℕ → ℤ}
    {r : Set ℤ} (hl : frame l 0 = cx) (hmu : ∀ z < tbl, μ z = mem0 z) (hr : live0 ⊆ r) {i : ℕ}
    (hi : 1 ≤ i) (hi15 : i < 15) (zv : ℤ)
    (hzv : ∀ h : i < (wbCxList M k W cut sh u0 side rb tbl aA).length,
      (wbCxList M k W cut sh u0 side rb tbl aA)[i] = zv) (hw : |zv| ≤ lim.word) :
    (Light.M (v 0 +' Light.k i)).Gives lim ⟨frame l, μ⟩ zv ∧
      OracleNativeExpressionReads ⟨frame l, μ⟩ r (Light.M (v 0 +' Light.k i)) := by
  have hcx := hc.hcx
  have hb := hc.hblk
  have hsp := hc.hsp
  have hlen : i < (wbCxList M k W cut sh u0 side rb tbl aA).length := by simp [wbCxList]; omega
  refine wbb_ld (cx := cx) (i := i) hl (by unfold wbArA at hsp; omega) hc.hsw ?_ hw ?_
  · rw [hmu _ (by omega), hc.hSeg i hlen]; exact hzv hlen
  · have := hc.hDense i (by omega) (by omega)
    exact hr (by push_cast; exact_mod_cast this)

set_option maxHeartbeats 8000000 in
theorem wbA2_main_iends (B : WBCh) {base : ℕ} (hB : Installed P (base+4) (B.lib (base+4)))
    (hSuffix : P[base+1]? = some selectorSubsetSuffixBody)
    (hPivot : P[base+2]? = some selectorSubsetPivotBody)
    (hStep : P[base+3]? = some (selectorSubsetStepBody (base+2) (base+1)))
    {mem0 : ℕ → ℤ} {live0 : Set ℤ} {cx M k W cut sh u0 rb tbl aA Bd : ℕ} {side : Bool}
    (hc : WBA2Ctx lim mem0 live0 cx M k W cut sh u0 rb tbl aA Bd side)
    (hdep : d + B.depth + 2 ≤ lim.depth) :
    IEnds lim P d (wbA2Body (base+1) (base+3) (base+4+B.entry)) ⟨frame [(cx : ℤ)], mem0⟩ live0
      (∑ i ∈ range cut, (3+1+wbA2Tj B.C M k W cut i)+(3+1)+100)
      (fun σ' r' => live0 ⊆ r' ∧ (∀ z, (z < tbl ∨ aA+wbArA M k W ≤ z) → σ'.mem z = mem0 z) ∧
        ∀ a' < cut, ∀ g < (2*M).choose a', wbA2Done mem0 σ'.mem r' M k W cut sh u0 rb tbl side a' g) := by
  have hsw := hc.hsw
  have hcx := hc.hcx
  have hb0 := hc.hblk
  have hsp := hc.hsp
  have hcut1 := hc.hcut1
  have hcut2 := hc.hcut2
  have hu0 := hc.hu0
  have hArA : aA+(2*M+4) ≤ lim.space := by unfold wbArA at hsp; omega
  have hspw : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    (by exact_mod_cast hx : (x : ℤ) ≤ lim.space).trans hsw
  have hv : ∀ x : ℕ, x ≤ lim.space → |(x : ℤ)| ≤ lim.word := fun x hx => by
    rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact hspw x hx
  have hone : (1 : ℤ) ≤ lim.word := by
    have := hspw 128 (by omega); push_cast at this; linarith
  have hw0 : (0 : ℤ) ≤ lim.word := by linarith
  have hPpos : 1 ≤ l2wcPre (2*M) cut := by
    unfold l2wcPre
    calc 1 = (2*M).choose 0 := by simp
      _ ≤ _ := Finset.single_le_sum (f := fun i => (2*M).choose i) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))
  have hblkpos : 1 ≤ wbBlk k cut W := by
    unfold wbBlk
    have : 1 ≤ 4^(2*k) := Nat.one_le_pow _ _ (by norm_num)
    have : 1 ≤ 2^W := Nat.one_le_pow _ _ (by norm_num)
    have h1 : 1 ≤ k*4^(2*k) := Nat.mul_pos (by have := hc.hMk; omega) (by omega)
    have h2 : 1 ≤ k*4^(2*k)*cut := Nat.mul_pos h1 (by omega)
    exact Nat.mul_pos h2 (by omega)
  have hsh : sh ≤ aA := by
    have h1 : 1 ≤ wbBlk k cut W := hblkpos
    have h2 : sh ≤ l2wcPre (2*M) cut*sh := Nat.le_mul_of_pos_left _ hPpos
    have h3 : l2wcPre (2*M) cut*sh ≤ l2wcPre (2*M) cut*sh*wbBlk k cut W := Nat.le_mul_of_pos_right _ h1
    omega
  have h00 : frame [(cx : ℤ)] 0 = cx := rfl
  have hmu0 : ∀ z < tbl, mem0 z = mem0 z := fun _ _ => rfl
  unfold wbA2Body
  a2ld 3 (cut : ℤ) (hv _ (by omega))
  a2ld 4 (sh : ℤ) (hv _ (by omega))
  a2ld 5 (u0 : ℤ) (hv _ (by omega))
  a2ld 9 (aA : ℤ) (hv _ (by omega))
  a2ld 14 ((2*M : ℕ) : ℤ) (hv _ (by omega))
  have hAw : ((aA+(2*M+4) : ℕ) : ℤ) ≤ lim.word := hspw _ hArA
  d0set ((aA+(2*M+4) : ℕ) : ℤ)
  d0set (0 : ℤ)
  d0set (0 : ℤ)
  have hO0 : wbA2Out cx M k W cut sh u0 rb tbl aA side mem0 live0 0
      ⟨frame [(cx : ℤ), cut, sh, u0, aA, ((2*M : ℕ) : ℤ), ((aA+(2*M+4) : ℕ) : ℤ), 0, 0], mem0⟩ live0 :=
    ⟨⟨0, 0, by
      simp [wbA2Fr, l2wcPre]
      first | exact frame_append_zeros _ 2 | exact (frame_append_zeros _ 2).symm⟩, fun z _ => rfl, subset_rfl, fun a ha => absurd ha (by omega)⟩
  have hc3 : (v 7 <' v 1).cost = 3 := by decide
  refine IEnds.seq (∑ i ∈ range cut, (3+1+wbA2Tj B.C M k W cut i)+(3+1))
    (IEnds.mono (wbA2_whileSum (c := v 7 <' v 1)
      (Q := wbA2Out cx M k W cut sh u0 rb tbl aA side mem0 live0 cut)
      (wbA2Out cx M k W cut sh u0 rb tbl aA side mem0 live0) cut (fun i => wbA2Tj B.C M k W cut i)
      hO0 ?_ ?_) ?_ (fun _ _ h => h)) ?_ ?_
  · intro i σ' r' hi hO
    have hv : σ'.loc 7 = i ∧ σ'.loc 1 = cut := by
      obtain ⟨⟨y9, y10, hl⟩, -⟩ := hO
      rw [hl]; simp [wbA2Fr, frame]
    refine ⟨⟨trivial, trivial⟩, ?_, by simp [OracleNativeConditionReads, OracleNativeExpressionReads], ?_⟩
    · simp only [Cond.Holds, Expr.val, hv.1, hv.2]
      exact_mod_cast hi
    · exact wbA2_outer_iends B hB hSuffix hPivot hStep hc hdep hi hO
  · intro σ' r' hO
    have hv : σ'.loc 7 = cut ∧ σ'.loc 1 = cut := by
      obtain ⟨⟨y9, y10, hl⟩, -⟩ := hO
      rw [hl]; simp [wbA2Fr, frame]
    refine ⟨⟨trivial, trivial⟩, ?_, by simp [OracleNativeConditionReads, OracleNativeExpressionReads], hO⟩
    simp only [Cond.Holds, Expr.val, hv.1, hv.2]
    exact lt_irrefl _
  · rw [hc3]
  · rintro ⟨loc', mem'⟩ r' ⟨⟨y9, y10, hl'⟩, hmem', hlive', hdone'⟩
    simp only at hl' hmem' hdone'
    subst hl'
    unfold wbA2Fr
    refine IEnds.set (by simp [Expr.Safe]; omega) trivial (by simp [Expr.cost]) ?_
    exact ⟨hlive', hmem', fun a' ha' g hg => hdone' a' ha' g hg⟩
  · simp only [Expr.cost]
    omega

/-- (A2) The graded channel visitor. -/
theorem frontierL2WBVO_all_of_done : type_of% @frontierL2WBVO_all_of := by
  intro B
  refine ⟨{ lib := wbA2Lib B, entry := 0, C := B.C+200, depth := B.depth+2, spec := ?_ }⟩
  intro base P hInst lim d mem live cx M k W cut sh u0 rb tbl aA Bd side hSeg hDense hMat hM hMk hW5
    hcut1 hcut2 hu0 hroots hrb hcx hblk hsp hdep hsw hwd
  obtain ⟨hb0, hS1, hS2, hS3, hB⟩ := wbA2Lib_installed B hInst
  refine IMeets.of_body hb0 ?_
  have hc : WBA2Ctx lim mem live cx M k W cut sh u0 rb tbl aA Bd side :=
    ⟨hSeg, hDense, hMat, hM, hMk, hW5, hcut1, hcut2, hu0, hroots, hrb, hcx, hblk, hsp, hsw, hwd⟩
  refine IEnds.mono (wbA2_main_iends B hB hS1 hS2 hS3 hc (by omega)) ?_ (fun σ' r' h => h)
  have := wbA2_time B.C M k W cut hMk hcut1 hcut2
  have e : 3 + 1 + 100 = 104 := rfl
  omega

end

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierL2WBVO_all_of_done

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabA1Ball` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, A1: the Pascal ball table (math and code)

`wbA1Ball i j = Σ_{l ≤ j} C(i,l)`; the table `j ↦ wbA1Ball W j` is built in place by `W` rounds of
`new[j] = old[j]+old[j-1]` from the all-ones row.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam Finset

noncomputable section

/-- The ball `Σ_{l ≤ j} C(i,l)`. -/
def wbA1Ball (i j : ℕ) : ℕ := ∑ l ∈ range (j+1), i.choose l

theorem wbA1Ball_zero_right (i : ℕ) : wbA1Ball i 0 = 1 := by simp [wbA1Ball]

theorem wbA1Ball_zero_left (j : ℕ) : wbA1Ball 0 j = 1 := by
  unfold wbA1Ball
  rw [Finset.sum_range_succ']
  simp [Nat.choose_zero_succ]

theorem wbA1Ball_succ (i j : ℕ) : wbA1Ball (i+1) (j+1) = wbA1Ball i (j+1)+wbA1Ball i j := by
  unfold wbA1Ball
  rw [Finset.sum_range_succ' (fun l => (i+1).choose l),
    Finset.sum_range_succ' (fun l => i.choose l) (j+1)]
  simp only [Nat.choose_succ_succ, Nat.succ_eq_add_one, Finset.sum_add_distrib, Nat.choose_zero_right]
  omega

theorem wbA1Ball_le (i j : ℕ) : wbA1Ball i j ≤ 2^i := by
  induction i generalizing j with
  | zero => rw [wbA1Ball_zero_left]; simp
  | succ i ih =>
    cases j with
    | zero => rw [wbA1Ball_zero_right]; exact Nat.one_le_two_pow
    | succ j =>
      rw [wbA1Ball_succ, pow_succ]
      have := ih (j+1); have := ih j
      omega

theorem wbA1Ball_eq_inner (W cap : ℕ) : wbA1Ball W cap = ∑ j ∈ range (cap+1), W.choose j := rfl

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabA1Pascal` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, A1: the Pascal rounds
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam Finset

noncomputable section

/-- Memory of the table after `t` cells of round `i` (registers `0 base, 1 W, 2 i, 3 j, 4 cur, 5 prev`). -/
def wbA1Row (base W i t : ℕ) (μ : ℕ → ℤ) : ℕ → ℤ := fun z =>
  if base ≤ z ∧ z < base+W+1 then
    (if z-base < t then (wbA1Ball (i+1) (z-base) : ℤ) else (wbA1Ball i (z-base) : ℤ))
  else μ z

/-- One cell of a round. -/
def wbA1PIn : Stmt :=
  .set 4 (M (v 0 +' v 3)) ;; .store (v 0 +' v 3) (v 4 +' v 5) ;; .set 5 (v 4)

/-- One round: the row `i ↦ i+1`. -/
def wbA1PRow : Stmt := Stmt.for 3 (v 1 +' k 1) wbA1PIn

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem wbA1_pin_iends {σ : State} {r : Set ℤ} {base W i j : ℕ} {μ0 : ℕ → ℤ}
    (hj : j < W+1) (hi : i < W) (l0 : σ.loc 0 = base) (l3 : σ.loc 3 = j)
    (l5 : σ.loc 5 = if j = 0 then 0 else (wbA1Ball i (j-1) : ℤ))
    (hm : σ.mem = wbA1Row base W i j μ0) (hL : ∀ q ≤ W, ((base+q : ℕ) : ℤ) ∈ r)
    (hsp : base+W+1 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (h2 : ((2^W : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d wbA1PIn σ r 14 fun σ' r' =>
      σ'.loc 3 = σ.loc 3 ∧ (∀ x, x ≠ 4 → x ≠ 5 → σ'.loc x = σ.loc x) ∧
      σ'.loc 5 = (wbA1Ball i j : ℤ) ∧ σ'.mem = wbA1Row base W i (j+1) μ0 ∧ r' = r := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hAj : wbA1Ball i j ≤ 2^W := (wbA1Ball_le i j).trans (Nat.pow_le_pow_right (by norm_num) hi.le)
  have hAj' : wbA1Ball i (j-1) ≤ 2^W :=
    (wbA1Ball_le i _).trans (Nat.pow_le_pow_right (by norm_num) hi.le)
  have hAs : wbA1Ball (i+1) j ≤ 2^W :=
    (wbA1Ball_le (i+1) j).trans (Nat.pow_le_pow_right (by norm_num) hi)
  have hcell : σ.mem (base+j) = (wbA1Ball i j : ℤ) := by
    rw [hm]; simp [wbA1Row, show base ≤ base+j by omega, show base+j < base+W+1 by omega]
  have hAjW : (wbA1Ball i j : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hAj) h2
  have hAjW' : (wbA1Ball i (j-1) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hAj') h2
  have hAsW : (wbA1Ball (i+1) j : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hAs) h2
  have hbj : ((base+j : ℕ) : ℤ) ≤ lim.word := hW _ (by omega)
  have hprev : σ.loc 5 ≤ lim.word ∧ 0 ≤ σ.loc 5 := by
    rw [l5]; split_ifs
    · exact ⟨by simpa using le_trans (Int.natCast_nonneg _) hAjW, le_rfl⟩
    · exact ⟨hAjW', by positivity⟩
  have hb0 : (0:ℤ) ≤ base+j := by positivity
  have hbjZ : (base:ℤ)+j ≤ lim.word := by exact_mod_cast hbj
  have hbs : ((base:ℤ)+j) < lim.space := by exact_mod_cast (by omega : base+j < lim.space)
  have hmemj : ((base:ℤ)+j) ∈ r := by exact_mod_cast hL j (by omega)
  have hpv : (σ.loc 5) = (if j = 0 then 0 else (wbA1Ball i (j-1) : ℤ)) := l5
  have hnew : (if j = 0 then (0:ℤ) else (wbA1Ball i (j-1) : ℤ)) + (wbA1Ball i j : ℤ) =
      (wbA1Ball (i+1) j : ℤ) := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0; simp [wbA1Ball_zero_right]
    · obtain ⟨j', rfl⟩ : ∃ j', j = j'+1 := ⟨j-1, by omega⟩
      simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
      rw [wbA1Ball_succ]; push_cast; ring
  unfold wbA1PIn
  refine IEnds.setAtThen' (wbA1Ball i j : ℤ) ?_ ?_ ?_ (by simp [Expr.cost]) ?_
  · lp_side [l0, l3, hcell]
  · simp [Expr.val, l0, l3]; exact hcell
  · simp [OracleNativeExpressionReads, Expr.val, l0, l3]; exact hmemj
  obtain ⟨σ1, h1⟩ : ∃ σ1 : State, σ1 = ⟨Function.update σ.loc 4 (wbA1Ball i j : ℤ), σ.mem⟩ := ⟨_, rfl⟩
  rw [← h1]
  have m0 : σ1.loc 0 = base := by simp [h1, l0]
  have m3 : σ1.loc 3 = j := by simp [h1, l3]
  have m4 : σ1.loc 4 = (wbA1Ball i j : ℤ) := by simp [h1]
  have m5 : σ1.loc 5 = σ.loc 5 := by simp [h1]
  have mm : σ1.mem = σ.mem := by simp [h1]
  have hsum : (σ1.loc 4 + σ1.loc 5) = (wbA1Ball (i+1) j : ℤ) := by rw [m4, m5, hpv]; rw [add_comm]; exact hnew
  refine IEnds.storeThen (base+j) (wbA1Ball (i+1) j : ℤ) ?_ ?_ ?_ ?_ (by omega) ?_ ?_ (by simp [Expr.cost]) ?_
  · lp_side [m0, m3]
  · simp [Expr.val, Op.eval, m0, m3]
  · simp [Expr.Safe, Expr.val, Op.eval, m4, m5]
    have hs2 : (wbA1Ball i j : ℤ) + σ.loc 5 = (wbA1Ball (i+1) j : ℤ) := by simpa [m4, m5] using hsum
    rw [hs2, abs_of_nonneg (by positivity)]; exact hAsW
  · simp [Expr.val, Op.eval]; exact hsum
  · simp [OracleNativeExpressionReads]
  · simp [OracleNativeExpressionReads]
  refine IEnds.set (by simp [Expr.Safe]) (by simp [OracleNativeExpressionReads])
    (by simp [Expr.cost]) ?_
  have hins : insert (((base+j : ℕ)) : ℤ) r = r := Set.insert_eq_of_mem (hL j (by omega))
  rw [hins]
  refine ⟨?_, fun x hx4 hx5 => ?_, ?_, ?_, rfl⟩
  · simp [m3, l3]
  · simp [Function.update_apply, hx5, hx4, h1]
  · simp [m4]
  · funext z
    simp only [mm, hm, Function.update_apply, wbA1Row]
    by_cases hz : z = base+j
    · subst hz; simp; intro h; omega
    · rw [if_neg hz]
      by_cases hz2 : base ≤ z ∧ z < base+W+1
      · rw [if_pos hz2, if_pos hz2]
        have : (z-base < j) ↔ (z-base < j+1) := by omega
        by_cases hlt : z-base < j
        · rw [if_pos hlt, if_pos (by omega)]
        · rw [if_neg hlt, if_neg (by omega)]
      · rw [if_neg hz2, if_neg hz2]

theorem wbA1_row_iends {σ : State} {r : Set ℤ} {base W i : ℕ} {μ0 : ℕ → ℤ}
    (hi : i < W) (l0 : σ.loc 0 = base) (l1 : σ.loc 1 = W) (l5 : σ.loc 5 = 0)
    (hm : σ.mem = wbA1Row base W i 0 μ0) (hL : ∀ q ≤ W, ((base+q : ℕ) : ℤ) ∈ r)
    (hsp : base+W+1 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (h2 : ((2^W : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d wbA1PRow σ r (24*(W+1)+8) fun σ' r' =>
      (∀ x, x ≠ 3 → x ≠ 4 → x ≠ 5 → σ'.loc x = σ.loc x) ∧
      σ'.mem = wbA1Row base W i (W+1) μ0 ∧ r' = r := by
  have hW1 : ((W+1 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : W+1 ≤ lim.space)) hsw
  unfold wbA1PRow
  refine IEnds.for (σ := σ) (r := r) (i := 3) (hi := v 1 +' k 1) (body := wbA1PIn)
    (fun j σ1 r1 => σ1.loc 0 = base ∧ σ1.loc 1 = W ∧
      σ1.loc 5 = (if j = 0 then 0 else (wbA1Ball i (j-1) : ℤ)) ∧
      σ1.mem = wbA1Row base W i j μ0 ∧ r1 = r ∧ ∀ x, x ≠ 3 → x ≠ 4 → x ≠ 5 → σ1.loc x = σ.loc x)
    (W+1) 14 ?_ ?_ ?_ ?_ hW1 (by simp [Expr.cost]; omega)
  · refine ⟨by simp [l0], by simp [l1], by simp [l5], by simpa using hm, rfl, fun x hx _ _ => ?_⟩
    simp [Function.update_apply, hx]
  · rintro j σ1 r1 hj hl3 ⟨h0, h1, h5, hm1, rfl, hfr⟩
    refine (wbA1_pin_iends (σ := σ1) (r := r1) (base := base) (W := W) (i := i) (j := j) hj hi h0 hl3
      h5 hm1 hL hsp hsw h2).mono le_rfl ?_
    rintro σ' r' ⟨e3, hx, e5, em, rfl⟩
    refine ⟨by rw [e3, hl3], ?_, ?_, ?_, ?_, rfl, ?_⟩
    · simp [hx 0 (by norm_num) (by norm_num), h0]
    · simp [hx 1 (by norm_num) (by norm_num), h1]
    · simp [e5]
    · exact em
    · intro x hx3 hx4 hx5
      simp [Function.update_apply, hx3, hx x hx4 hx5, hfr x hx3 hx4 hx5]
  · rintro σ1 r1 hl3 ⟨h0, h1, h5, hm1, rfl, hfr⟩
    exact ⟨hfr, hm1, rfl⟩
  · rintro j σ1 r1 hj hl3 ⟨h0, h1, h5, hm1, rfl, hfr⟩
    refine ⟨?_, ?_, ⟨trivial, trivial⟩⟩
    · have hW1' : (W : ℤ)+1 ≤ lim.word := by exact_mod_cast hW1
      have h1w : (1 : ℤ) ≤ lim.word := by omega
      simp only [Expr.Safe, Expr.val, Op.eval, h1]
      refine ⟨trivial, ?_, ?_⟩
      · exact_mod_cast h1w
      · rw [abs_of_nonneg (by positivity)]; exact hW1'
    · simp [Expr.val, Op.eval, h1]

theorem wbA1Row_wrap (base W i : ℕ) (μ0 : ℕ → ℤ) :
    wbA1Row base W i (W+1) μ0 = wbA1Row base W (i+1) 0 μ0 := by
  funext z
  unfold wbA1Row
  by_cases hz : base ≤ z ∧ z < base+W+1
  · rw [if_pos hz, if_pos hz, if_pos (by omega), if_neg (by omega)]
  · rw [if_neg hz, if_neg hz]

end

/-- The Pascal procedure `[base, W]`: the table `j ↦ wbA1Ball W j` at `base`. -/
def wbA1PBody (pF : ℕ) : Stmt :=
  .call pF [v 0, v 1 +' k 1, k 1] 6 ;; Stmt.for 2 (v 1) (.set 5 (k 0) ;; wbA1PRow)

def wbA1PascalTime (W : ℕ) : ℕ := 24*W*W+55*W+32

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem wbA1_pascal_imeets {p pF base W : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    (hP : P[p]? = some (wbA1PBody pF)) (hF : P[pF]? = some fillBody) (hd : d < lim.depth)
    (hsp : base+W+1 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (h2 : ((2^W : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P p d [(base : ℤ), (W : ℤ)] μ r (wbA1PascalTime W) fun _ μ' r' =>
      (∀ q ≤ W, μ' (base+q) = (wbA1Ball W q : ℤ)) ∧
      (∀ z, (z < base ∨ base+W+1 ≤ z) → μ' z = μ z) ∧ r ⊆ r' ∧
      ∀ q ≤ W, ((base+q : ℕ) : ℤ) ∈ r' := by
  refine IMeets.of_body hP ?_
  unfold wbA1PBody
  have hW1 : ((W+1 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : W+1 ≤ lim.space)) hsw
  have hbW : (base : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : base ≤ lim.space)) hsw
  have h1w : (1 : ℤ) ≤ lim.word := by omega
  refine IEnds.callThen (vals := [(base : ℤ), ((W+1 : ℕ) : ℤ), 1]) (T' := fillTime (W+1))
    (R := fun _ μ' r' => (∀ i < W+1, μ' (base+i) = 1) ∧ SameOutside μ μ' base (W+1) ∧ r ⊆ r' ∧
        oracleLightDenseSpan r' base (W+1)) ?_ ?_ ?_ ?_ hd ?_ ?_
  · exact fill_imeets hF hsw (by omega)
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · trivial
    · simp only [Expr.Safe, Expr.val, Op.eval, frame]
      refine ⟨trivial, ?_, ?_⟩
      · exact_mod_cast h1w
      · simp; rw [abs_of_nonneg (by positivity)]; exact_mod_cast hW1
    · simpa [Expr.Safe] using h1w
  · simp [Expr.val, frame]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> simp [OracleNativeExpressionReads]
  · simp [Expr.cost, wbA1PascalTime, fillTime]; nlinarith
  · rintro ret μ1 r1 ⟨hfill, hso, hr1, hspan⟩
    have hL : ∀ q ≤ W, ((base+q : ℕ) : ℤ) ∈ r1 := fun q hq => by
      have := hspan q (by positivity) (by push_cast; exact_mod_cast Nat.lt_succ_of_le hq)
      simpa using this
    have hm0 : μ1 = wbA1Row base W 0 0 μ1 := by
      funext z
      unfold wbA1Row
      by_cases hz : base ≤ z ∧ z < base+W+1
      · rw [if_pos hz, if_neg (by omega)]
        have := hfill (z-base) (by omega)
        rw [show base+(z-base) = z by omega] at this
        rw [this, wbA1Ball_zero_left]; simp
      · rw [if_neg hz]
    have hmid : ∀ (σ1 : State), σ1.loc 0 = base → σ1.loc 1 = W → σ1.mem = μ1 →
      IEnds lim P d (Stmt.for 2 (v 1) (.set 5 (k 0) ;; wbA1PRow)) σ1 r1
        (24*W*W+42*W+6) fun σ' r' =>
        (∀ q ≤ W, σ'.mem (base+q) = (wbA1Ball W q : ℤ)) ∧
        (∀ z, (z < base ∨ base+W+1 ≤ z) → σ'.mem z = μ1 z) ∧ r1 ⊆ r' ∧
        ∀ q ≤ W, ((base+q : ℕ) : ℤ) ∈ r' := by
      intro σ1 l0 l1 hmem
      have hWl : (W : ℤ) ≤ lim.word := by push_cast at hW1; omega
      refine IEnds.for (σ := σ1) (r := r1) (i := 2) (hi := v 1) (body := .set 5 (k 0) ;; wbA1PRow)
        (fun i σ r' => σ.loc 0 = base ∧ σ.loc 1 = W ∧ σ.mem = wbA1Row base W i 0 μ1 ∧ r' = r1)
        W (24*(W+1)+10) ?_ ?_ ?_ ?_ ?_ ?_
      · refine ⟨by simp [l0], by simp [l1], ?_, rfl⟩
        simp [hmem]; exact hm0
      · rintro i σ r' hi hl2 ⟨h0, h1, hm, hr⟩
        have hL' : ∀ q ≤ W, ((base+q : ℕ) : ℤ) ∈ r' := hr ▸ hL
        refine IEnds.setAtThen' 0 (by simp [Expr.Safe]; omega) (by simp [Expr.val])
          (by simp [OracleNativeExpressionReads]) (by simp [Expr.cost]) ?_
        refine (wbA1_row_iends (σ := ⟨Function.update σ.loc 5 0, σ.mem⟩) (r := r') (base := base) (W := W)
          (i := i) (μ0 := μ1) hi (by simpa using h0) (by simpa using h1) (by simp) (by simpa using hm)
          hL' hsp hsw h2).mono (by simp [Expr.cost]) ?_
        rintro σ' r'' ⟨hx, hmm, hr''⟩
        refine ⟨?_, ?_, ?_, ?_, hr''.trans hr⟩
        · have := hx 2 (by norm_num) (by norm_num) (by norm_num)
          simpa [hl2] using this
        · have := hx 0 (by norm_num) (by norm_num) (by norm_num)
          simpa [h0] using this
        · have := hx 1 (by norm_num) (by norm_num) (by norm_num)
          simpa [h1] using this
        · rw [hmm, wbA1Row_wrap]
      · rintro σ r' hl2 ⟨h0, h1, hm, hr⟩
        subst hr
        refine ⟨fun q hq => ?_, fun z hz => ?_, subset_rfl, hL⟩
        · rw [hm]; simp [wbA1Row, show base ≤ base+q by omega, show base+q < base+W+1 by omega]
        · have hz' : ¬ (base ≤ z ∧ z < base+W+1) := by omega
          rw [hm]; simp only [wbA1Row, if_neg hz']
      · rintro j σ r' hj hl2 ⟨h0, h1, hm, hr⟩
        refine ⟨by simp [Expr.Safe], by simp [Expr.val, h1], by simp [OracleNativeExpressionReads]⟩
      · exact hWl
      · simp [Expr.cost]; try nlinarith

    refine ((hmid ⟨Function.update (frame [(base : ℤ), (W : ℤ)]) 6 ret, μ1⟩ (by simp [frame])
      (by simp [frame]) rfl).mono ?_ ?_)
    · simp only [wbA1PascalTime, fillTime, List.map, List.sum_cons, List.sum_nil, Expr.cost]; omega
    · rintro σ' r' ⟨a, b, c, e⟩
      refine ⟨a, fun z hz => ?_, hr1.trans c, e⟩
      rw [b z hz]
      exact (hso z (by unfold Outside; omega))

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabA1Itab` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, A1: the inner-size table `itab`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam Finset

noncomputable section

/-- Frame `[itab, base, M2, W, k]`; round: `cap := rem*W/k ; itab[rem] := table[cap]`. -/
def wbA1IBody (pDiv : ℕ) : Stmt :=
  Stmt.for 5 (v 2 +' k 1)
    (.call pDiv [v 5 *' v 3, v 4] 6 ;; .store (v 0 +' v 5) (M (v 1 +' v 6)))

/-- Memory of the itab after `j` entries. -/
def wbA1ITab (itab W k j : ℕ) (μ : ℕ → ℤ) : ℕ → ℤ := fun z =>
  if itab ≤ z ∧ z < itab+j then (wbA1Ball W ((z-itab)*W/k) : ℤ) else μ z

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem wbA1_iround {σ : State} {r : Set ℤ} {pDiv itab base M2 W k j : ℕ} {μ0 : ℕ → ℤ}
    (hD : P[pDiv]? = some l2wbvDivBody) (hd : d < lim.depth)
    (hj : j ≤ M2) (hM2 : M2 ≤ k) (hk : 0 < k) (hdis : itab+M2+1 ≤ base) (hsp : base+W+1 ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw : ((M2*W+k+1 : ℕ) : ℤ) ≤ lim.word)
    (l0 : σ.loc 0 = itab) (l1 : σ.loc 1 = base) (l3 : σ.loc 3 = W) (l4 : σ.loc 4 = k)
    (l5 : σ.loc 5 = j) (hm : σ.mem = wbA1ITab itab W k j μ0)
    (hB : ∀ q ≤ W, μ0 (base+q) = (wbA1Ball W q : ℤ))
    (hL : ∀ q ≤ W, ((base+q : ℕ) : ℤ) ∈ r) :
    IEnds lim P d (.call pDiv [v 5 *' v 3, v 4] 6 ;; .store (v 0 +' v 5) (M (v 1 +' v 6))) σ r
      (14*W+34) fun σ' r' =>
      (∀ x, x ≠ 6 → σ'.loc x = σ.loc x) ∧ σ'.mem = wbA1ITab itab W k (j+1) μ0 ∧
      r ⊆ r' ∧ ((itab+j : ℕ) : ℤ) ∈ r' ∧ r' = insert ((itab+j : ℕ) : ℤ) r := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hjW : j*W ≤ M2*W := Nat.mul_le_mul_right _ hj
  have hcap : j*W/k ≤ W := Nat.div_le_of_le_mul (by nlinarith)
  have hcw : (j*W+k+1 : ℕ) ≤ M2*W+k+1 := by omega
  have hw' : ((j*W+k+1 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hcw) hw
  have hdiv := l2wbv_div_imeets (lim := lim) (P := P) (d := d+1) hD (μ := σ.mem) (r := r)
    (a := j*W) (dv := k) hw'
  refine IEnds.callThen (vals := [((j*W : ℕ) : ℤ), (k : ℤ)]) (T' := l2wbvDivTime (j*W/k))
    (R := fun ret μ' r' => ret = ((j*W/k : ℕ) : ℤ) ∧ μ' = σ.mem ∧ r' = r) hdiv ?_ ?_ ?_ hd ?_ ?_
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    have hjw : ((j*W : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : j*W ≤ M2*W+k+1)) hw
    have hkw : (k : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : k ≤ M2*W+k+1)) hw
    rcases he with rfl | rfl
    · simp only [Expr.Safe, Expr.val, Op.eval, l3, l5]
      refine ⟨trivial, trivial, ?_⟩
      rw [abs_of_nonneg (by positivity)]; push_cast at hjw; exact hjw
    · trivial
  · simp [Expr.val, l3, l4, l5]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> simp [OracleNativeExpressionReads]
  · simp [Expr.cost, l2wbvDivTime]; nlinarith
  · rintro ret μ1 r1 ⟨hret, hμ, hr⟩
    subst hret hμ
    rw [hr]
    set cp := j*W/k with hcp
    clear_value cp
    obtain ⟨σ1, h1⟩ : ∃ σ1 : State, σ1 = ⟨Function.update σ.loc 6 ((cp : ℕ) : ℤ), σ.mem⟩ := ⟨_, rfl⟩
    rw [← h1]
    have m0 : σ1.loc 0 = itab := by simp [h1, l0]
    have m1 : σ1.loc 1 = base := by simp [h1, l1]
    have m5 : σ1.loc 5 = j := by simp [h1, l5]
    have m6 : σ1.loc 6 = ((cp : ℕ) : ℤ) := by simp [h1]
    have mm : σ1.mem = σ.mem := by simp [h1]
    have hcell : σ.mem (base+cp) = (wbA1Ball W (cp) : ℤ) := by
      rw [hm]; unfold wbA1ITab; rw [if_neg (show ¬ (itab ≤ base+cp ∧ base+cp < itab+j) by omega)]; exact hB _ hcap
    have hit : ((itab+j : ℕ) : ℤ) ≤ lim.word := hW _ (by omega)
    have hbq : ((base+cp : ℕ) : ℤ) ≤ lim.word := hW _ (by omega)
    refine IEnds.mono (T := 8) (IEnds.store (a := v 0 +' v 5) (e := M (v 1 +' v 6))
      (Q := fun σ' r' => σ' = ⟨σ1.loc, Function.update σ1.mem (itab+j) (wbA1Ball W (cp) : ℤ)⟩ ∧
        r' = insert ((itab+j : ℕ) : ℤ) r) ?_ ?_ ?_ ?_ ?_ (by simp [Expr.cost]) ?_) ?_ ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, m0, m5]
      refine ⟨trivial, trivial, ?_⟩
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast hit
    · simp only [Expr.Safe, Expr.val, Op.eval, m1, m6, Limits.Addr]
      refine ⟨⟨trivial, trivial, ?_⟩, ?_⟩
      · rw [abs_of_nonneg (by positivity)]; exact_mod_cast hbq
      · constructor
        · positivity
        · exact_mod_cast (by omega : base+cp < lim.space)
    · simp only [Expr.val, Op.eval, m0, m5, Limits.Addr]
      exact ⟨by positivity, by exact_mod_cast (by omega : itab+j < lim.space)⟩
    · simp [OracleNativeExpressionReads]
    · simp only [OracleNativeExpressionReads, Expr.val, Op.eval, m1, m6]
      refine ⟨⟨trivial, trivial⟩, ?_⟩
      have := hL (cp) hcap
      exact_mod_cast this
    · have e1 : ((itab : ℤ)+j).toNat = itab+j := by omega
      have e2 : ((base : ℤ)+(cp : ℤ)).toNat = base+cp := by omega
      simp only [Expr.val, Op.eval, m0, m1, m5, m6, mm, e1, e2, hcell]
      refine ⟨trivial, ?_⟩
      push_cast; rfl
    · simp [Expr.cost, l2wbvDivTime]; omega
    · rintro σ' r' ⟨rfl, rfl⟩
      have hins : insert ((itab+j : ℕ) : ℤ) r = r ∪ {((itab+j : ℕ) : ℤ)} := by
        ext; simp [or_comm]
      refine ⟨fun x hx => ?_, ?_, Set.subset_insert _ _, Set.mem_insert _ _, rfl⟩
      · simp [h1, Function.update_apply, hx]
      · funext z
        simp only [mm, hm, Function.update_apply, wbA1ITab]
        by_cases hz : z = itab+j
        · subst hz; simp [hcp]
        · rw [if_neg hz]
          by_cases hz2 : itab ≤ z ∧ z < itab+j
          · rw [if_pos hz2, if_pos (by omega)]
          · rw [if_neg hz2, if_neg (by omega)]

def wbA1ItabTime (M2 W : ℕ) : ℕ := (M2+1)*(14*W+44)+8

theorem wbA1_itab_imeets {p pDiv itab base M2 W k : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    (hP : P[p]? = some (wbA1IBody pDiv)) (hD : P[pDiv]? = some l2wbvDivBody) (hd : d < lim.depth)
    (hM2 : M2 ≤ k) (hk : 0 < k) (hdis : itab+M2+1 ≤ base) (hsp : base+W+1 ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw : ((M2*W+k+1 : ℕ) : ℤ) ≤ lim.word)
    (hB : ∀ q ≤ W, μ (base+q) = (wbA1Ball W q : ℤ)) (hL : ∀ q ≤ W, ((base+q : ℕ) : ℤ) ∈ r) :
    IMeets lim P p d [(itab : ℤ), (base : ℤ), (M2 : ℤ), (W : ℤ), (k : ℤ)] μ r (wbA1ItabTime M2 W)
      fun _ μ' r' => (∀ q ≤ M2, μ' (itab+q) = (wbA1Ball W (q*W/k) : ℤ)) ∧
        (∀ z, (z < itab ∨ itab+M2+1 ≤ z) → μ' z = μ z) ∧ r ⊆ r' ∧
        ∀ q ≤ M2, ((itab+q : ℕ) : ℤ) ∈ r' := by
  refine IMeets.of_body hP ?_
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hM2w : ((M2+1 : ℕ) : ℤ) ≤ lim.word := hW _ (by omega)
  unfold wbA1IBody
  refine IEnds.for (σ := ⟨frame [(itab : ℤ), (base : ℤ), (M2 : ℤ), (W : ℤ), (k : ℤ)], μ⟩) (r := r)
    (i := 5) (hi := v 2 +' Light.k 1)
    (fun j σ r' => σ.loc 0 = itab ∧ σ.loc 1 = base ∧ σ.loc 2 = M2 ∧ σ.loc 3 = W ∧ σ.loc 4 = k ∧
      σ.mem = wbA1ITab itab W k j μ ∧ r ⊆ r' ∧ ∀ q < j, ((itab+q : ℕ) : ℤ) ∈ r')
    (M2+1) (14*W+34) ?_ ?_ ?_ ?_ hM2w (by simp only [Expr.cost, wbA1ItabTime]; nlinarith)
  · refine ⟨by simp [frame], by simp [frame], by simp [frame], by simp [frame], by simp [frame], ?_,
      subset_rfl, fun q hq => by omega⟩
    funext z; simp [wbA1ITab]
  · rintro j σ r' hj hl5 ⟨h0, h1, h2, h3, h4, hm, hr, hq⟩
    have hL' : ∀ q ≤ W, ((base+q : ℕ) : ℤ) ∈ r' := fun q hq => hr (hL q hq)
    have hB' : ∀ q ≤ W, μ (base+q) = (wbA1Ball W q : ℤ) := hB
    refine (wbA1_iround (σ := σ) (r := r') (pDiv := pDiv) (itab := itab) (base := base) (M2 := M2) (W := W)
      (k := k) (j := j) (μ0 := μ) hD hd (by omega) hM2 hk hdis hsp hsw hw h0 h1 h3 h4 hl5 hm hB hL').mono
      le_rfl ?_
    rintro σ' r'' ⟨hx, hmm, hsub, hmem, hins⟩
    refine ⟨by simpa [hl5] using hx 5 (by norm_num) , ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [h0] using hx 0 (by norm_num)
    · simpa [h1] using hx 1 (by norm_num)
    · simpa [h2] using hx 2 (by norm_num)
    · simpa [h3] using hx 3 (by norm_num)
    · simpa [h4] using hx 4 (by norm_num)
    · simpa using hmm
    · exact hr.trans hsub
    · intro q hqq
      by_cases hqj : q < j
      · exact hsub (hq q hqj)
      · obtain rfl : q = j := by omega
        exact hmem
  · rintro σ r' hl5 ⟨h0, h1, h2, h3, h4, hm, hr, hq⟩
    refine ⟨fun q hq' => ?_, fun z hz => ?_, hr, fun q hq' => hq q (by omega)⟩
    · rw [hm]; simp [wbA1ITab, hq', show q < M2+1 by omega]
    · rw [hm]; simp only [wbA1ITab]; rw [if_neg (by omega)]
  · rintro j σ r' hj hl5 ⟨h0, h1, h2, h3, h4, hm, hr, hq⟩
    refine ⟨?_, ?_, ⟨trivial, trivial⟩⟩
    · simp only [Expr.Safe, Expr.val, Op.eval, h2]
      refine ⟨trivial, ?_, ?_⟩
      · exact_mod_cast (by omega : (1:ℤ) ≤ lim.word)
      · rw [abs_of_nonneg (by positivity)]; exact_mod_cast hM2w
    · simp [Expr.val, Op.eval, h2]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabA1St` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, A1: stores of a list of atoms
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam Finset

noncomputable section

/-- Stores `es[j]` at `v c + (i+j)`. -/
def wbA1St (c : ℕ) : List Expr → ℕ → Stmt
  | [], _ => .skip
  | e :: es, i => .store (v c +' Light.k i) e ;; wbA1St c es (i+1)

/-- Registers and constants. -/
def wbA1Atom : Expr → Prop
  | .const _ => True
  | .var _ => True
  | _ => False

theorem wbA1Atom_cost {e : Expr} (h : wbA1Atom e) : e.cost = 1 := by
  cases e <;> simp_all [wbA1Atom, Expr.cost]

theorem wbA1Atom_val {e : Expr} (h : wbA1Atom e) {σ σ' : State} (hl : σ'.loc = σ.loc) :
    e.val σ' = e.val σ ∧ (e.Safe lim σ' ↔ e.Safe lim σ) := by
  cases e <;> simp_all [wbA1Atom, Expr.val, Expr.Safe]

theorem wbA1Atom_reads {e : Expr} (h : wbA1Atom e) {σ : State} {r : Set ℤ} :
    OracleNativeExpressionReads σ r e := by
  cases e <;> simp_all [wbA1Atom, OracleNativeExpressionReads]

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem wbA1_st_iends {c b : ℕ} (es : List Expr) :
    ∀ (i : ℕ) (σ : State) (r : Set ℤ), σ.loc c = b → (∀ e ∈ es, wbA1Atom e) →
    (∀ e ∈ es, e.Safe lim σ) → b+i+es.length ≤ lim.space → (lim.space : ℤ) ≤ lim.word →
    ((i+es.length : ℕ) : ℤ) ≤ lim.word →
    IEnds lim P d (wbA1St c es i) σ r (5*es.length) fun σ' r' =>
      σ'.loc = σ.loc ∧
      (∀ z, σ'.mem z = if b+i ≤ z ∧ z < b+i+es.length then
        ((es.map (·.val σ)).getD (z-(b+i)) 0) else σ.mem z) ∧
      r ⊆ r' ∧ ∀ j < es.length, ((b+i+j : ℕ) : ℤ) ∈ r' := by
  induction es with
  | nil =>
    intro i σ r _ _ _ _ _ _
    exact IEnds.skip ⟨rfl, fun z => by simp, subset_rfl, fun j hj => by simp at hj⟩
  | cons e es ih =>
    intro i σ r hc hat hsf hsp hsw hiw
    have hae : wbA1Atom e := hat e (by simp)
    have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
      le_trans (by exact_mod_cast hq) hsw
    have hav : (v c +' Light.k i).val σ = ((b+i : ℕ) : ℤ) := by simp [Expr.val, Op.eval, hc]
    simp only [List.length_cons] at hsp hiw ⊢
    refine IEnds.seq (T₁ := 5) (Q₁ := fun σ' r' => σ' = ⟨σ.loc, Function.update σ.mem (b+i) (e.val σ)⟩ ∧
      r' = insert ((b+i : ℕ) : ℤ) r) (IEnds.store (a := v c +' Light.k i) (e := e) ?_ ?_ ?_
      (by simp [OracleNativeExpressionReads]) (wbA1Atom_reads hae)
      (by simp [Expr.cost, wbA1Atom_cost hae]) ?_) ?_ (by omega)
    · simp only [Expr.Safe, Expr.val, Op.eval, hc]
      refine ⟨trivial, ?_, ?_⟩
      · have := hiw; push_cast at this; omega
      · rw [abs_of_nonneg (by positivity)]
        have := hW (b+i) (by omega); push_cast at this; exact this
    · exact hsf e (by simp)
    · rw [hav]; exact ⟨by positivity, by exact_mod_cast (by omega : b+i < lim.space)⟩
    · rw [hav, Int.toNat_natCast]; exact ⟨rfl, rfl⟩
    · rintro σ1 r1 ⟨rfl, rfl⟩
      have h1 := ih (i+1) ⟨σ.loc, Function.update σ.mem (b+i) (e.val σ)⟩ (insert ((b+i : ℕ) : ℤ) r)
        hc (fun e' he' => hat e' (by simp [he'])) (fun e' he' => by
          have := (wbA1Atom_val (lim := lim) (hat e' (by simp [he'])) (σ := σ)
            (σ' := ⟨σ.loc, Function.update σ.mem (b+i) (e.val σ)⟩) rfl).2
          exact this.mpr (hsf e' (by simp [he'])))
        (by omega) hsw (by push_cast at hiw ⊢; omega)
      refine (h1.mono (by omega) ?_)
      rintro σ' r' ⟨hl, hm, hr, hj⟩
      refine ⟨hl, fun z => ?_, (Set.subset_insert _ _).trans hr, fun j hj' => ?_⟩
      · rw [hm z]
        have hvals : (es.map (·.val ⟨σ.loc, Function.update σ.mem (b+i) (e.val σ)⟩)) = es.map (·.val σ) :=
          List.map_congr_left fun e' he' => (wbA1Atom_val (lim := lim) (σ := σ) (σ' := ⟨σ.loc, Function.update σ.mem (b+i) (e.val σ)⟩) (hat e' (by simp [he'])) rfl).1
        simp only [hvals]
        by_cases hz : z = b+i
        · subst hz; simp
        · simp only [Function.update_apply, if_neg hz]
          by_cases hz1 : b+(i+1) ≤ z ∧ z < b+(i+1)+es.length
          · rw [if_pos hz1, if_pos (by omega)]
            have : z-(b+i) = (z-(b+(i+1)))+1 := by omega
            rw [this]; simp
          · rw [if_neg hz1, if_neg (by omega)]
      · rcases Nat.eq_zero_or_pos j with rfl | hj0
        · exact hr (Set.mem_insert _ _)
        · have := hj (j-1) (by omega)
          rw [show b+(i+1)+(j-1) = b+i+j by omega] at this
          exact this

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabA1Code` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, A1: the prelude body and library

Frame `[lay, rb, w, rank₀, e]`; registers: `5 hdr, 6 copies, 7 cut, 8 sites, 9 sh, 10 M, 11 kk,
12 k, 13/14 temps, 15 W, 16 q, 17 qs, 18 u0, 19 side, 20 2^W, 21 4k, 22 16^k, 23 4^M, 24 M/2,
25 itab, 26 t, 27 cx, 28 tbl, 29 k·16^k, 30 ·cut, 31 blk, 32 copies·blk, 33 aA, 34 2k+1,
35 (2k+1)16^k, 36 arena, 37 f, 38 -1, 39 mt, 40 scratch`.
-/

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

/-- Matrix words as atoms (`38` holds `-1`). -/
def wbA1MatEs : List Expr :=
  (List.range 96).map fun i => if wbMatList.getD i 0 = 0 then Light.k 0
    else if wbMatList.getD i 0 = 1 then Light.k 1 else v 38

/-- Entry, part 1: header read, sizes, powers, addresses. -/
def wbA1E1 (pDiv pCeil pPow : ℕ) : Stmt :=
  .set 5 (M (v 0 +' Light.k 1)) ;; .set 6 (M (v 5 +' Light.k 1)) ;; .set 7 (M (v 5 +' Light.k 2)) ;;
  .set 8 (M (v 5 +' Light.k 3)) ;; .set 9 (M (v 5 +' Light.k 4)) ;;
  .call pDiv [v 8, Light.k 2] 10 ;; .call pCeil [v 10] 11 ;; .set 12 (v 11 -' v 10) ;;
  .set 13 (Light.k 36 *' v 10) ;; .set 14 (v 13 +' Light.k 24) ;;
  .call pDiv [v 14, Light.k 25] 15 ;; .call pDiv [v 3, v 9] 16 ;;
  .set 17 (v 16 *' v 9) ;; .set 18 (v 3 -' v 17) ;;
  .ite (v 2 =' Light.k 1) (.set 19 (Light.k 1)) (.set 19 (Light.k 0)) ;;
  .call pPow [v 15] 20 ;; .set 21 (Light.k 4 *' v 12) ;; .call pPow [v 21] 22 ;;
  .call pPow [v 8] 23 ;; .call pDiv [v 10, Light.k 2] 24 ;;
  .set 25 (v 4 +' Light.k 7) ;; .set 26 (v 25 +' v 24) ;; .set 27 (v 26 +' Light.k 1) ;;
  .set 28 (v 27 +' Light.k 128) ;; .set 29 (v 12 *' v 22) ;; .set 30 (v 29 *' v 7) ;;
  .set 31 (v 30 *' v 20) ;; .set 32 (v 6 *' v 31) ;; .set 33 (v 28 +' v 32) ;;
  .set 34 (Light.k 2 *' v 12 +' Light.k 1) ;; .set 35 (v 34 *' v 22) ;;
  .set 36 (Light.k 2 *' v 10 +' Light.k 4 +' Light.k 2 *' v 15 +' Light.k 4 +' Light.k 70 *' v 12 +'
    Light.k 8 +' v 35) ;;
  .set 37 (v 33 +' v 36) ;; .set 38 (Light.k 0 -' Light.k 1) ;; .set 39 (v 27 +' Light.k 32)

/-- Entry, part 2: the Pascal table and the inner sizes. -/
def wbA1E2 (pPas pItab : ℕ) : Stmt :=
  .call pPas [v 33, v 15] 40 ;; .call pItab [v 25, v 33, v 24, v 15, v 12] 40

/-- Entry, part 3: the constant writes. -/
def wbA1E3 : Stmt :=
  wbA1St 4 [v 37, v 28, v 25, v 12, v 22, v 7, v 20] 0 ;;
  wbA1St 27 [v 10, v 12, v 15, v 7, v 9, v 18, v 19, v 1, v 28, v 33, v 22, v 20, v 23, v 24, v 8] 0 ;;
  wbA1St 39 wbA1MatEs 0 ;;
  .set 0 (v 27)

/-- The entry: `pDiv pCeil pPow pPas pItab` are procedure numbers. -/
def wbA1Entry (pDiv pCeil pPow pPas pItab : ℕ) : Stmt :=
  wbA1E1 pDiv pCeil pPow ;; wbA1E2 pPas pItab ;; wbA1E3

/-- The library: entry, ceil, pow2, div, fill, pascal, itab. -/
def wbA1Lib (b : ℕ) : Program :=
  [wbA1Entry (b+3) (b+1) (b+2) (b+5) (b+6), pcCeilBody, pcPow2Body, l2wbvDivBody, fillBody,
    wbA1PBody (b+4), wbA1IBody (b+3)]

theorem wbA1Lib_get {P : Program} {b : ℕ} (h : Installed P b (wbA1Lib b)) :
    P[b+0]? = some (wbA1Entry (b+3) (b+1) (b+2) (b+5) (b+6)) ∧ P[b+1]? = some pcCeilBody ∧
    P[b+2]? = some pcPow2Body ∧ P[b+3]? = some l2wbvDivBody ∧ P[b+4]? = some fillBody ∧
    P[b+5]? = some (wbA1PBody (b+4)) ∧ P[b+6]? = some (wbA1IBody (b+3)) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> (rw [h _ (by simp [wbA1Lib])]; rfl)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabA1E1` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace APSPResearch
namespace Frontier
open Light ThreeSumApsp.WordRam
noncomputable section
section
variable {lim : Limits} {P : Program} {d : ℕ}

theorem wbA1_ld {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {c i b : ℕ} {z : ℤ} (hc : l.getD c 0 = (b : ℤ))
    (hb : b+i < lim.space) (hbw : ((b+i : ℕ) : ℤ) ≤ lim.word) (hz : μ (b+i) = z)
    (hr : ((b+i : ℕ) : ℤ) ∈ r) :
    (M (v c +' Light.k i)).Gives lim ⟨frame l, μ⟩ z ∧
      OracleNativeExpressionReads ⟨frame l, μ⟩ r (M (v c +' Light.k i)) := by
  have hc' : l[c]?.getD 0 = (b : ℤ) := by simpa [List.getD_eq_getElem?_getD] using hc
  have hv : (v c +' Light.k i).val ⟨frame l, μ⟩ = ((b+i : ℕ) : ℤ) := by
    simp [Expr.val, Op.eval, frame, hc', List.getD_eq_getElem?_getD]
  have hv' : (v c +' Light.k i).val ⟨frame l, μ⟩ = (b : ℤ) + i := by rw [hv]; push_cast; rfl
  refine ⟨⟨⟨⟨trivial, ?_, ?_⟩, ?_⟩, ?_⟩, ⟨trivial, trivial⟩, ?_⟩
  · simp only [Expr.Safe]; simp only [Expr.val] at hv'; push_cast at hbw; omega
  · simp only [Expr.Safe, Expr.val, Op.eval, frame, List.getD_eq_getElem?_getD, hc']
    rw [abs_of_nonneg (by positivity)]; push_cast at hbw; exact hbw
  · rw [hv]; exact ⟨by positivity, by exact_mod_cast hb⟩
  · show μ ((v c +' Light.k i).val ⟨frame l, μ⟩).toNat = z
    rw [hv, Int.toNat_natCast]; exact hz
  · rw [hv]; exact hr

theorem wbA1_ldThen {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {c i b x T : ℕ} {z : ℤ} {s : Stmt}
    {Q : State → Set ℤ → Prop}
    (h : IEnds lim P d s ⟨frame (setLocal l x z), μ⟩ r (T-5) Q) (hc : l.getD c 0 = (b : ℤ))
    (hb : b+i < lim.space) (hbw : ((b+i : ℕ) : ℤ) ≤ lim.word) (hz : μ (b+i) = z)
    (hr : ((b+i : ℕ) : ℤ) ∈ r) (hT : 5 ≤ T) :
    IEnds lim P d (.set x (M (v c +' Light.k i)) ;; s) ⟨frame l, μ⟩ r T Q := by
  have := wbA1_ld (lim := lim) (r := r) hc hb hbw hz hr
  exact IEnds.setToThen z this.1 this.2 (by simp [Expr.cost]; omega) (by simpa [Expr.cost] using h)

macro "wset " z:term : tactic =>
  `(tactic| (refine IEnds.setToThen $z ⟨(by d0safe), (by d0val)⟩ (by d0reads) (by simp [Expr.cost, l2wbvDivTime] <;> omega) ?_
    <;> simp only [setLocal]))

set_option hygiene false in
macro "wldset " z:term:max b:term:max i:term:max : tactic =>
  `(tactic| (refine wbA1_ldThen (z := $z) (b := $b) (i := $i) ?_ ?_ ?_ ?_ ‹_› ‹_› ?_ <;>
    first | exact hsp _ (by omega) | exact hs _ (by omega) | omega | (simp only [setLocal]) | simp))

theorem wbA1_iteThen {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T : ℕ} {s : Stmt} {Q : State → Set ℤ → Prop}
    (hw1 : (1 : ℤ) ≤ lim.word) (hT : 6 ≤ T)
    (h : ∀ sv : ℤ, sv = (if l.getD 2 0 = 1 then 1 else 0) →
      IEnds lim P d s ⟨frame (setLocal l 19 sv), μ⟩ r (T-6) Q) :
    IEnds lim P d (.ite (v 2 =' Light.k 1) (.set 19 (Light.k 1)) (.set 19 (Light.k 0)) ;; s)
      ⟨frame l, μ⟩ r T Q := by
  have h0 : (0 : ℤ) ≤ lim.word := by omega
  have hv2 : (v 2).val ⟨frame l, μ⟩ = l.getD 2 0 := rfl
  refine IEnds.seq (T₁ := 6) (Q₁ := fun σ' r' => σ' = ⟨frame (setLocal l 19 (if l.getD 2 0 = 1 then 1 else 0)), μ⟩ ∧ r' = r)
    ?_ ?_ hT
  · refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]; omega) (by simp [OracleNativeConditionReads, OracleNativeExpressionReads]) ?_ ?_ (by simp [Cond.cost, Expr.cost])
    · intro hc
      have : l.getD 2 0 = 1 := by simpa [Cond.Holds, Expr.val, hv2, frame] using hc
      refine IEnds.set (by simp [Expr.Safe]; omega) (by simp [OracleNativeExpressionReads]) (by simp [Cond.cost, Expr.cost]) ?_
      have this' := this; simp only [List.getD_eq_getElem?_getD] at this'
      rw [← update_frame_setLocal]; simp [Expr.val, this']
    · intro hc
      have : ¬ l.getD 2 0 = 1 := by simpa [Cond.Holds, Expr.val, hv2, frame] using hc
      refine IEnds.set (by simp [Expr.Safe]; omega) (by simp [OracleNativeExpressionReads]) (by simp [Cond.cost, Expr.cost]) ?_
      have this' := this; simp only [List.getD_eq_getElem?_getD] at this'
      rw [← update_frame_setLocal]; simp [Expr.val, this']
  · rintro σ' r' ⟨rfl, rfl⟩
    exact (h _ rfl).mono (by omega) (fun _ _ h => h)

set_option maxHeartbeats 8000000 in
theorem wbA1_e1_iends {pDiv pCeil pPow lay rb rank0 e hdr copies cut Mm Kk Ko Wn qq u0 Xp Pw Aw Hh itab cx tbl
    b1 b2 blk cb aA pk arN f sh Bd : ℕ} {w : ℤ} {μ : ℕ → ℤ} {r r0 : Set ℤ} {T : ℕ}
    (hm1 : μ (lay+1) = hdr) (hm2 : μ (hdr+1) = copies) (hm3 : μ (hdr+2) = cut)
    (hm4 : μ (hdr+3) = 2*Mm) (hm5 : μ (hdr+4) = sh)
    (hl1 : ((lay+1 : ℕ) : ℤ) ∈ r) (hl2 : ((hdr+1 : ℕ) : ℤ) ∈ r) (hl3 : ((hdr+2 : ℕ) : ℤ) ∈ r)
    (hl4 : ((hdr+3 : ℕ) : ℤ) ∈ r) (hl5 : ((hdr+4 : ℕ) : ℤ) ∈ r) (hr0 : r0 ⊆ r)
    (hD : P[pDiv]? = some l2wbvDivBody) (hC : P[pCeil]? = some pcCeilBody)
    (hPo : P[pPow]? = some pcPow2Body) (hdp : d < lim.depth) (hBd : (Bd : ℤ) ≤ lim.word)
    (hsp : ∀ q, (q ≤ hdr+4 ∨ q ≤ lay+1) → q < lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hKk : ∀ j, j < Kk ↔ 1000*j < 10107*Mm) (hKo : Ko+Mm = Kk) (hWn : (36*Mm+24)/25 = Wn)
    (hqq : rank0/sh = qq) (hu0 : u0+qq*sh = rank0) (hXp : 2^Wn = Xp) (hPw : 2^(4*Ko) = Pw)
    (hAw : 2^(2*Mm) = Aw) (hHh : Mm/2 = Hh) (hitab : itab = e+7) (hcx : cx = itab+Hh+1)
    (htbl : tbl = cx+128) (hb1 : b1 = Ko*Pw) (hb2 : b2 = b1*cut) (hblk : blk = b2*Xp)
    (hcb : cb = copies*blk) (haA : aA = tbl+cb) (hpk : pk = (2*Ko+1)*Pw)
    (harN : arN = 2*Mm+4+(2*Wn+4+(70*Ko+8+pk))) (hf : f = aA+arN)
    (hB1 : 10107*Mm+10107 ≤ Bd) (hB2 : 1000*Kk+1000 ≤ Bd) (hB3 : rank0+sh+1 ≤ Bd) (hB4 : f ≤ Bd)
    (hB5 : Xp ≤ Bd) (hB6 : Pw ≤ Bd) (hB7 : Aw ≤ Bd) (hB8 : b1 ≤ Bd) (hB9 : b2 ≤ Bd) (hB10 : blk ≤ Bd)
    (hB11 : 2 ≤ Bd) (hB12 : Mm ≤ Kk)
    (hT : 14*Mm+10*Kk+14*Wn+14*qq+12*Wn+48*Ko+24*Mm+14*Hh+3000 ≤ T) :
    IEnds lim P d (wbA1E1 pDiv pCeil pPow)
      ⟨frame [(lay : ℤ), (rb : ℤ), w, (rank0 : ℤ), (e : ℤ)], μ⟩ r T (fun σ' r' => r0 ⊆ r' ∧
        σ' = ⟨frame [(lay : ℤ), (rb : ℤ), w, (rank0 : ℤ), (e : ℤ), (hdr : ℤ), (copies : ℤ), (cut : ℤ),
          ((2*Mm : ℕ) : ℤ), (sh : ℤ), (Mm : ℤ), (Kk : ℤ), (Ko : ℤ), ((36*Mm : ℕ) : ℤ), ((36*Mm+24 : ℕ) : ℤ),
          (Wn : ℤ), (qq : ℤ), ((qq*sh : ℕ) : ℤ), (u0 : ℤ), (if w = 1 then 1 else 0), (Xp : ℤ), ((4*Ko : ℕ) : ℤ),
          (Pw : ℤ), (Aw : ℤ), (Hh : ℤ), (itab : ℤ), ((itab+Hh : ℕ) : ℤ), (cx : ℤ), (tbl : ℤ), (b1 : ℤ), (b2 : ℤ),
          (blk : ℤ), (cb : ℤ), (aA : ℤ), ((2*Ko+1 : ℕ) : ℤ), (pk : ℤ), (arN : ℤ), (f : ℤ), (0-1 : ℤ),
          ((cx+32 : ℕ) : ℤ)], μ⟩) := by
  unfold wbA1E1
  have hs : ∀ q, (q ≤ hdr+4 ∨ q ≤ lay+1) → ((q : ℕ) : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast (hsp q hq).le) hsw
  have hb1Z : (b1 : ℤ) = Ko*Pw := by exact_mod_cast hb1
  have hb2Z : (b2 : ℤ) = b1*cut := by exact_mod_cast hb2
  have hblkZ : (blk : ℤ) = b2*Xp := by exact_mod_cast hblk
  have hcbZ : (cb : ℤ) = copies*blk := by exact_mod_cast hcb
  have hpkZ : (pk : ℤ) = (2*Ko+1)*Pw := by exact_mod_cast hpk
  have hu0Z : (u0 : ℤ) = rank0 - qq*sh := by
    have : ((u0+qq*sh : ℕ) : ℤ) = rank0 := by exact_mod_cast hu0
    push_cast at this; omega
  wldset (hdr : ℤ) lay 1
  wldset (copies : ℤ) hdr 1
  wldset (cut : ℤ) hdr 2
  wldset ((2*Mm : ℕ) : ℤ) hdr 3
  wldset (sh : ℤ) hdr 4
  refine IEnds.callToThen (vals := [((2*Mm : ℕ) : ℤ), ((2 : ℕ) : ℤ)])
    (l2wbv_div_imeets (lim := lim) (P := P) (d := d+1) hD (a := 2*Mm) (dv := 2)
      (by push_cast; omega) |>.mono le_rfl (fun _ _ _ h => h))
    ⟨by d0safe, by d0val⟩ (by d0reads) hdp (by simp [Expr.cost, l2wbvDivTime]; omega) ?_
  rintro ret μ' r' ⟨rfl, rfl, rfl⟩
  rw [show 2*Mm/2 = Mm by omega]
  refine IEnds.callToThen (vals := [(Mm : ℤ)])
    (l2wbk_ceil_imeets (lim := lim) (P := P) (d := d+1) hC (M := Mm) (T := Kk)
      (B := Bd) hBd hKk hB2 (by omega) (by omega))
    ⟨by d0safe, by d0val⟩ (by d0reads) hdp (by simp [Expr.cost, l2wbvDivTime]; omega) ?_
  rintro ret μ' r' ⟨rfl, rfl, hsub⟩
  replace hr0 := hr0.trans hsub
  wset (Ko : ℤ)
  wset ((36*Mm : ℕ) : ℤ)
  wset ((36*Mm+24 : ℕ) : ℤ)
  refine IEnds.callToThen (vals := [((36*Mm+24 : ℕ) : ℤ), ((25 : ℕ) : ℤ)])
    (l2wbv_div_imeets (lim := lim) (P := P) (d := d+1) hD (a := 36*Mm+24) (dv := 25)
      (by push_cast; omega) |>.mono le_rfl (fun _ _ _ h => h))
    ⟨by d0safe, by d0val⟩ (by d0reads) hdp (by simp [Expr.cost, l2wbvDivTime]; omega) ?_
  rintro ret μ' r' ⟨rfl, rfl, rfl⟩
  rw [hWn]
  refine IEnds.callToThen (vals := [(rank0 : ℤ), (sh : ℤ)])
    (l2wbv_div_imeets (lim := lim) (P := P) (d := d+1) hD (a := rank0) (dv := sh)
      (by push_cast; omega) |>.mono le_rfl (fun _ _ _ h => h))
    ⟨by d0safe, by d0val⟩ (by d0reads) hdp (by simp [Expr.cost, l2wbvDivTime]; omega) ?_
  rintro ret μ' r' ⟨rfl, rfl, rfl⟩
  rw [hqq]
  wset ((qq*sh : ℕ) : ℤ)
  wset (u0 : ℤ)
  refine wbA1_iteThen (by omega) (by simp [l2wbvDivTime]; omega) ?_
  rintro sv hsv
  simp only [List.getD_cons_succ, List.getD_cons_zero, setLocal] at hsv
  rw [show sv = (if w = 1 then 1 else 0) by simpa using hsv]
  refine IEnds.callToThen (vals := [(Wn : ℤ)])
    (l2wp_pow2_imeets (lim := lim) (P := P) (d := d+1) hPo (e := Wn) (B := Bd) hBd
      (by omega) hB11)
    ⟨by d0safe, by d0val⟩ (by d0reads) hdp (by simp [Expr.cost, l2wbvDivTime]; omega) ?_
  rintro ret μ' r' ⟨rfl, rfl, hsub⟩
  replace hr0 := hr0.trans hsub
  rw [hXp]
  wset ((4*Ko : ℕ) : ℤ)
  refine IEnds.callToThen (vals := [((4*Ko : ℕ) : ℤ)])
    (l2wp_pow2_imeets (lim := lim) (P := P) (d := d+1) hPo (e := 4*Ko) (B := Bd) hBd
      (by omega) hB11)
    ⟨by d0safe, by d0val⟩ (by d0reads) hdp (by simp [Expr.cost, l2wbvDivTime]; omega) ?_
  rintro ret μ' r' ⟨rfl, rfl, hsub⟩
  replace hr0 := hr0.trans hsub
  rw [hPw]
  refine IEnds.callToThen (vals := [((2*Mm : ℕ) : ℤ)])
    (l2wp_pow2_imeets (lim := lim) (P := P) (d := d+1) hPo (e := 2*Mm) (B := Bd) hBd
      (by omega) hB11)
    ⟨by d0safe, by d0val⟩ (by d0reads) hdp (by simp [Expr.cost, l2wbvDivTime]; omega) ?_
  rintro ret μ' r' ⟨rfl, rfl, hsub⟩
  replace hr0 := hr0.trans hsub
  rw [hAw]
  refine IEnds.callToThen (vals := [(Mm : ℤ), ((2 : ℕ) : ℤ)])
    (l2wbv_div_imeets (lim := lim) (P := P) (d := d+1) hD (a := Mm) (dv := 2)
      (by push_cast; omega) |>.mono le_rfl (fun _ _ _ h => h))
    ⟨by d0safe, by d0val⟩ (by d0reads) hdp (by simp [Expr.cost, l2wbvDivTime]; omega) ?_
  rintro ret μ' r' ⟨rfl, rfl, rfl⟩
  rw [hHh]
  wset (itab : ℤ)
  wset ((itab+Hh : ℕ) : ℤ)
  wset (cx : ℤ)
  wset (tbl : ℤ)
  wset (b1 : ℤ)
  wset (b2 : ℤ)
  wset (blk : ℤ)
  wset (cb : ℤ)
  wset (aA : ℤ)
  wset ((2*Ko+1 : ℕ) : ℤ)
  wset (pk : ℤ)
  wset (arN : ℤ)
  wset (f : ℤ)
  wset (0-1 : ℤ)
  refine IEnds.setTo ((cx+32 : ℕ) : ℤ) ⟨(by d0safe), (by d0val)⟩ (by d0reads) (by simp [Expr.cost, l2wbvDivTime]; omega) ?_
  simp only [setLocal]
  exact ⟨hr0, trivial⟩

end
end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabA1E2` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace APSPResearch
namespace Frontier
open Light ThreeSumApsp.WordRam
noncomputable section
section
variable {lim : Limits} {P : Program} {d : ℕ}

/-- The registers after part 1. -/
def wbA1Fr (lay rb rank0 e hdr copies cut Mm Kk Ko Wn qq u0 Xp Pw Aw Hh itab cx tbl b1 b2 blk cb aA pk arN f sh : ℕ)
    (w : ℤ) : List ℤ :=
  [(lay : ℤ), (rb : ℤ), w, (rank0 : ℤ), (e : ℤ), (hdr : ℤ), (copies : ℤ), (cut : ℤ),
    ((2*Mm : ℕ) : ℤ), (sh : ℤ), (Mm : ℤ), (Kk : ℤ), (Ko : ℤ), ((36*Mm : ℕ) : ℤ), ((36*Mm+24 : ℕ) : ℤ),
    (Wn : ℤ), (qq : ℤ), ((qq*sh : ℕ) : ℤ), (u0 : ℤ), (if w = 1 then 1 else 0), (Xp : ℤ), ((4*Ko : ℕ) : ℤ),
    (Pw : ℤ), (Aw : ℤ), (Hh : ℤ), (itab : ℤ), ((itab+Hh : ℕ) : ℤ), (cx : ℤ), (tbl : ℤ), (b1 : ℤ), (b2 : ℤ),
    (blk : ℤ), (cb : ℤ), (aA : ℤ), ((2*Ko+1 : ℕ) : ℤ), (pk : ℤ), (arN : ℤ), (f : ℤ), (0-1 : ℤ),
    ((cx+32 : ℕ) : ℤ)]

set_option maxHeartbeats 4000000 in
theorem wbA1_e2_iends {pPas pItab pF pDiv lay rb rank0 e hdr copies cut Mm Kk Ko Wn qq u0 Xp Pw Aw Hh itab cx tbl
    b1 b2 blk cb aA pk arN f sh : ℕ} {w : ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T : ℕ}
    (hPas : P[pPas]? = some (wbA1PBody pF)) (hF : P[pF]? = some fillBody)
    (hIt : P[pItab]? = some (wbA1IBody pDiv)) (hD : P[pDiv]? = some l2wbvDivBody)
    (hdp : d+1 < lim.depth) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hsp : aA+Wn+1 ≤ lim.space) (h2W : ((2^Wn : ℕ) : ℤ) ≤ lim.word)
    (hdis : itab+Hh+1 ≤ aA) (hHK : Hh ≤ Ko) (hK : 0 < Ko) (hw : ((Hh*Wn+Ko+1 : ℕ) : ℤ) ≤ lim.word)
    (hT : wbA1PascalTime Wn+wbA1ItabTime Hh Wn+200 ≤ T) :
    IEnds lim P d (wbA1E2 pPas pItab) ⟨frame (wbA1Fr lay rb rank0 e hdr copies cut Mm Kk Ko Wn qq u0 Xp Pw Aw Hh
      itab cx tbl b1 b2 blk cb aA pk arN f sh w), μ⟩ r T (fun σ' r' =>
      (∀ y, y ≠ 40 → σ'.loc y = frame (wbA1Fr lay rb rank0 e hdr copies cut Mm Kk Ko Wn qq u0 Xp Pw Aw Hh
      itab cx tbl b1 b2 blk cb aA pk arN f sh w) y) ∧ r ⊆ r' ∧
      (∀ q ≤ Wn, σ'.mem (aA+q) = (wbA1Ball Wn q : ℤ)) ∧
      (∀ q ≤ Hh, σ'.mem (itab+q) = (wbA1Ball Wn (q*Wn/Ko) : ℤ)) ∧
      (∀ z, (z < itab ∨ (itab+Hh+1 ≤ z ∧ z < aA) ∨ aA+Wn+1 ≤ z) → σ'.mem z = μ z) ∧
      (∀ q ≤ Wn, ((aA+q : ℕ) : ℤ) ∈ r') ∧ ∀ q ≤ Hh, ((itab+q : ℕ) : ℤ) ∈ r') := by
  unfold wbA1E2 wbA1Fr
  refine IEnds.callToThen (vals := [(aA : ℤ), (Wn : ℤ)])
    (wbA1_pascal_imeets (lim := lim) (P := P) (d := d+1) hPas hF hdp hsp hsw h2W)
    ⟨by d0safe, by d0val⟩ (by d0reads) (by omega) (by simp [Expr.cost]; omega) ?_
  rintro ret μ1 r1 ⟨hp1, hp2, hp3, hp4⟩
  refine IEnds.callTo (vals := [(itab : ℤ), (aA : ℤ), (Hh : ℤ), (Wn : ℤ), (Ko : ℤ)])
    (wbA1_itab_imeets (lim := lim) (P := P) (d := d+1) hIt hD hdp hHK hK hdis hsp hsw hw hp1 hp4)
    ⟨by d0safe, by d0val⟩ (by d0reads) (by omega) (by simp [Expr.cost]; omega) ?_
  rintro ret2 μ2 r2 ⟨i1, i2, i3, i4⟩
  dsimp only
  refine ⟨?_, hp3.trans i3, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    rw [← update_frame_setLocal, ← update_frame_setLocal]
    simp [Function.update_apply, hy]
  · intro q hq
    rw [i2 _ (by omega)]; exact hp1 q hq
  · exact i1
  · intro z hz
    rw [i2 z (by omega), hp2 z (by omega)]
  · intro q hq; exact i3 (hp4 q hq)
  · exact i4

end
end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabA1E3` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace APSPResearch
namespace Frontier
open Light ThreeSumApsp.WordRam
noncomputable section
section
variable {lim : Limits} {P : Program} {d : ℕ}

theorem wbA1_matEs_atom : ∀ e ∈ wbA1MatEs, wbA1Atom e := by
  intro e he
  simp only [wbA1MatEs, List.mem_map, List.mem_range] at he
  obtain ⟨i, -, rfl⟩ := he
  split_ifs <;> simp [wbA1Atom]

theorem wbA1_matEs_len : wbA1MatEs.length = 96 := by simp [wbA1MatEs]

theorem wbA1_matEs_vals (σ : State) (h : σ.loc 38 = -1) :
    wbA1MatEs.map (·.val σ) = wbMatList := by
  have hc : ∀ i < 96, wbMatList.getD i 0 = 0 ∨ wbMatList.getD i 0 = 1 ∨ wbMatList.getD i 0 = -1 := by decide
  apply List.ext_getElem
  · simp [wbMatList, wbA1MatEs]
  · intro i h1 h2
    have hi : i < 96 := by simpa [wbA1MatEs] using h1
    have := hc i hi
    have hg : wbMatList.getD i 0 = wbMatList[i]'(by simpa [wbMatList] using hi) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
    simp only [List.getElem_map, wbA1MatEs, List.getElem_range]
    rw [← hg]
    rcases this with h0 | h0 | h0 <;> (simp only [List.getD_eq_getElem?_getD] at h0; simp [h0, Expr.val, h])

set_option maxHeartbeats 4000000 in
theorem wbA1_e3_iends {σ : State} {r : Set ℤ} {T e f tbl itab Ko Pw cut Xp cx Mm Wn sh u0 rb aA Aw Hh : ℕ}
    {sv : ℤ}
    (l4 : σ.loc 4 = e) (l37 : σ.loc 37 = f) (l28 : σ.loc 28 = tbl) (l25 : σ.loc 25 = itab)
    (l12 : σ.loc 12 = Ko) (l22 : σ.loc 22 = Pw) (l7 : σ.loc 7 = cut) (l20 : σ.loc 20 = Xp)
    (l27 : σ.loc 27 = cx) (l10 : σ.loc 10 = Mm) (l15 : σ.loc 15 = Wn) (l9 : σ.loc 9 = sh)
    (l18 : σ.loc 18 = u0) (l19 : σ.loc 19 = sv) (l1 : σ.loc 1 = rb) (l33 : σ.loc 33 = aA)
    (l23 : σ.loc 23 = Aw) (l24 : σ.loc 24 = Hh) (l8 : σ.loc 8 = ((2*Mm : ℕ) : ℤ))
    (l38 : σ.loc 38 = -1) (l39 : σ.loc 39 = ((cx+32 : ℕ) : ℤ))
    (hd1 : e+7 ≤ cx) (hsp : cx+128 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hT : 700 ≤ T) :
    IEnds lim P d wbA1E3 σ r T (fun σ' r' => σ'.loc 0 = cx ∧ r ⊆ r' ∧
      (∀ i < 7, σ'.mem (e+i) = [(f : ℤ), tbl, itab, Ko, Pw, cut, Xp].getD i 0) ∧
      (∀ i < 15, σ'.mem (cx+i) = [(Mm : ℤ), Ko, Wn, cut, sh, u0, sv, rb, tbl, aA, Pw, Xp, Aw, Hh,
        ((2*Mm : ℕ) : ℤ)].getD i 0) ∧
      (∀ i < 96, σ'.mem (cx+32+i) = wbMatList.getD i 0) ∧
      (∀ z, (z < e ∨ (e+7 ≤ z ∧ z < cx) ∨ (cx+15 ≤ z ∧ z < cx+32) ∨ cx+128 ≤ z) → σ'.mem z = σ.mem z) ∧
      (∀ i < 7, ((e+i : ℕ) : ℤ) ∈ r') ∧ (∀ i < 15, ((cx+i : ℕ) : ℤ) ∈ r') ∧
      ∀ i < 96, ((cx+32+i : ℕ) : ℤ) ∈ r') := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hw1 : (1 : ℤ) ≤ lim.word := by
    have := hW (cx+128) (by omega); push_cast at this; omega
  have hw0 : (0 : ℤ) ≤ lim.word := by omega
  have hsafeM : ∀ σ' : State, ∀ e' ∈ wbA1MatEs, e'.Safe lim σ' := by
    intro σ' e' he'
    simp only [wbA1MatEs, List.mem_map, List.mem_range] at he'
    obtain ⟨i, -, rfl⟩ := he'
    split_ifs <;> simp [Expr.Safe] <;> omega
  have h7 : ((0+7 : ℕ) : ℤ) ≤ lim.word := by simpa using hW 7 (by omega)
  have h15 : ((0+15 : ℕ) : ℤ) ≤ lim.word := by simpa using hW 15 (by omega)
  have h96 : ((0+96 : ℕ) : ℤ) ≤ lim.word := by simpa using hW 96 (by omega)
  unfold wbA1E3
  refine IEnds.seq (35 : ℕ) ((wbA1_st_iends (lim := lim) (P := P) (d := d) (c := 4) (b := e)
    [v 37, v 28, v 25, v 12, v 22, v 7, v 20] 0 σ r l4 (by simp [wbA1Atom]) (by simp [Expr.Safe])
    (by simp; omega) hsw (by simpa using h7)).mono (by simp) (fun _ _ h => h)) ?_ (by omega)
  rintro σ1 r1 ⟨hl1, hm1, hr1, hlv1⟩
  have k27 : σ1.loc 27 = cx := by rw [hl1]; exact l27
  refine IEnds.seq (75 : ℕ) ((wbA1_st_iends (lim := lim) (P := P) (d := d) (c := 27) (b := cx)
    [v 10, v 12, v 15, v 7, v 9, v 18, v 19, v 1, v 28, v 33, v 22, v 20, v 23, v 24, v 8] 0 σ1 r1 k27
    (by simp [wbA1Atom]) (by simp [Expr.Safe]) (by simp; omega) hsw (by simpa using h15)).mono
    (by simp) (fun _ _ h => h)) ?_ (by omega)
  rintro σ2 r2 ⟨hl2, hm2, hr2, hlv2⟩
  have k39 : σ2.loc 39 = ((cx+32 : ℕ) : ℤ) := by rw [hl2, hl1]; exact l39
  have k38 : σ2.loc 38 = -1 := by rw [hl2, hl1]; exact l38
  refine IEnds.seq (480 : ℕ) ((wbA1_st_iends (lim := lim) (P := P) (d := d) (c := 39) (b := cx+32)
    wbA1MatEs 0 σ2 r2 (by rw [k39]) wbA1_matEs_atom (hsafeM σ2) (by rw [wbA1_matEs_len]; omega)
    hsw (by rw [wbA1_matEs_len]; exact h96)).mono (by simp [wbA1_matEs_len]) (fun _ _ h => h)) ?_ (by omega)
  rintro σ3 r3 ⟨hl3, hm3, hr3, hlv3⟩
  have k27' : σ3.loc 27 = cx := by rw [hl3, hl2, hl1]; exact l27
  refine IEnds.set (by simp [Expr.Safe]) (by simp [OracleNativeExpressionReads]) (by simp [Expr.cost]; omega) ?_
  rw [wbA1_matEs_len] at hm3 hlv3
  have eq1 : σ1.loc = σ.loc := hl1
  have eq2 : σ2.loc = σ.loc := hl2.trans hl1
  have v1 : ([v 37, v 28, v 25, v 12, v 22, v 7, v 20] : List Expr).map (·.val σ) =
      [(f : ℤ), tbl, itab, Ko, Pw, cut, Xp] := by
    simp [Expr.val, l37, l28, l25, l12, l22, l7, l20]
  have v2 : ([v 10, v 12, v 15, v 7, v 9, v 18, v 19, v 1, v 28, v 33, v 22, v 20, v 23, v 24, v 8] :
      List Expr).map (·.val σ1) = [(Mm : ℤ), Ko, Wn, cut, sh, u0, sv, rb, tbl, aA, Pw, Xp, Aw, Hh,
        ((2*Mm : ℕ) : ℤ)] := by
    simp [Expr.val, eq1, l10, l12, l15, l7, l9, l18, l19, l1, l28, l33, l22, l20, l23, l24, l8]
  have v3 := wbA1_matEs_vals σ2 k38
  simp only [v1, List.length_cons, List.length_nil, Nat.add_zero] at hm1
  simp only [v2, List.length_cons, List.length_nil, Nat.add_zero] at hm2
  simp only [v3, Nat.add_zero] at hm3
  have hm3' : ∀ z, σ3.mem z = if cx+32 ≤ z ∧ z < cx+32+96 then wbMatList.getD (z-(cx+32)) 0 else σ2.mem z := by
    intro z; rw [hm3 z]; try simp [wbMatList]
  have hm2' : ∀ z, σ2.mem z = if cx ≤ z ∧ z < cx+15 then [(Mm : ℤ), Ko, Wn, cut, sh, u0, sv, rb, tbl, aA, Pw, Xp, Aw, Hh,
        ((2*Mm : ℕ) : ℤ)].getD (z-cx) 0 else σ1.mem z := by
    intro z; rw [hm2 z]; try simp
  have hm1' : ∀ z, σ1.mem z = if e ≤ z ∧ z < e+7 then [(f : ℤ), tbl, itab, Ko, Pw, cut, Xp].getD (z-e) 0 else σ.mem z := by
    intro z; rw [hm1 z]; try simp
  dsimp only
  refine ⟨by simp [k27', Function.update_apply], hr1.trans (hr2.trans hr3), fun i hi => ?_, fun i hi => ?_,
    fun i hi => ?_, fun z hz => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [hm3', hm2', hm1', if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  · rw [hm3', hm2', hm1', if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  · rw [hm3', hm2', hm1', if_pos (by omega), Nat.add_sub_cancel_left]
  · rw [hm3', hm2', hm1', if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · simpa using hr3 (hr2 (hlv1 i (by simpa using hi)))
  · simpa using hr3 (hlv2 i (by simpa using hi))
  · exact hlv3 i (by simpa using hi)

end
end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabA1Run` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace APSPResearch
namespace Frontier
open Light ThreeSumApsp.WordRam
noncomputable section
section
variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
theorem wbA1_run {pDiv pCeil pPow pPas pItab pF lay rb rank0 e hdr copies cut Mm Kk Ko Wn qq u0 Xp Pw Aw Hh itab cx
    tbl b1 b2 blk cb aA pk arN f sh Bd : ℕ} {w : ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T : ℕ}
    (hm1 : μ (lay+1) = hdr) (hm2 : μ (hdr+1) = copies) (hm3 : μ (hdr+2) = cut)
    (hm4 : μ (hdr+3) = 2*Mm) (hm5 : μ (hdr+4) = sh)
    (hl1 : ((lay+1 : ℕ) : ℤ) ∈ r) (hl2 : ((hdr+1 : ℕ) : ℤ) ∈ r) (hl3 : ((hdr+2 : ℕ) : ℤ) ∈ r)
    (hl4 : ((hdr+3 : ℕ) : ℤ) ∈ r) (hl5 : ((hdr+4 : ℕ) : ℤ) ∈ r)
    (hD : P[pDiv]? = some l2wbvDivBody) (hC : P[pCeil]? = some pcCeilBody)
    (hPo : P[pPow]? = some pcPow2Body) (hPas : P[pPas]? = some (wbA1PBody pF)) (hF : P[pF]? = some fillBody)
    (hIt : P[pItab]? = some (wbA1IBody pDiv))
    (hdp : d+1 < lim.depth) (hBd : (Bd : ℤ) ≤ lim.word)
    (hsp : ∀ q, (q ≤ hdr+4 ∨ q ≤ lay+1) → q < lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hKk : ∀ j, j < Kk ↔ 1000*j < 10107*Mm) (hKo : Ko+Mm = Kk) (hWn : (36*Mm+24)/25 = Wn)
    (hqq : rank0/sh = qq) (hu0 : u0+qq*sh = rank0) (hXp : 2^Wn = Xp) (hPw : 2^(4*Ko) = Pw)
    (hAw : 2^(2*Mm) = Aw) (hHh : Mm/2 = Hh) (hitab : itab = e+7) (hcx : cx = itab+Hh+1)
    (htbl : tbl = cx+128) (hb1 : b1 = Ko*Pw) (hb2 : b2 = b1*cut) (hblk : blk = b2*Xp)
    (hcb : cb = copies*blk) (haA : aA = tbl+cb) (hpk : pk = (2*Ko+1)*Pw)
    (harN : arN = 2*Mm+4+(2*Wn+4+(70*Ko+8+pk))) (hf : f = aA+arN)
    (hB1 : 10107*Mm+10107 ≤ Bd) (hB2 : 1000*Kk+1000 ≤ Bd) (hB3 : rank0+sh+1 ≤ Bd) (hB4 : f ≤ Bd)
    (hB5 : Xp ≤ Bd) (hB6 : Pw ≤ Bd) (hB7 : Aw ≤ Bd) (hB8 : b1 ≤ Bd) (hB9 : b2 ≤ Bd) (hB10 : blk ≤ Bd)
    (hB11 : 2 ≤ Bd) (hB12 : Mm ≤ Kk) (hB13 : Hh*Wn+Ko+1 ≤ Bd) (hfsp : f ≤ lim.space)
    (hHK : Hh ≤ Ko) (hK : 0 < Ko)
    (hT : (14*Mm+10*Kk+14*Wn+14*qq+12*Wn+48*Ko+24*Mm+14*Hh+3000) +
      (wbA1PascalTime Wn+wbA1ItabTime Hh Wn+200) + 700 ≤ T) :
    IEnds lim P d (wbA1Entry pDiv pCeil pPow pPas pItab)
      ⟨frame [(lay : ℤ), (rb : ℤ), w, (rank0 : ℤ), (e : ℤ)], μ⟩ r T (fun σ' r' =>
      σ'.loc 0 = cx ∧ r ⊆ r' ∧
      (∀ i < 7, σ'.mem (e+i) = [(f : ℤ), tbl, itab, Ko, Pw, cut, Xp].getD i 0) ∧
      (∀ i < 15, σ'.mem (cx+i) = [(Mm : ℤ), Ko, Wn, cut, sh, u0, (if w = 1 then 1 else 0), rb, tbl, aA, Pw, Xp,
        Aw, Hh, ((2*Mm : ℕ) : ℤ)].getD i 0) ∧
      (∀ i < 96, σ'.mem (cx+32+i) = wbMatList.getD i 0) ∧
      (∀ q ≤ Hh, σ'.mem (itab+q) = (wbA1Ball Wn (q*Wn/Ko) : ℤ)) ∧
      (∀ z, (z < e ∨ f ≤ z) → σ'.mem z = μ z) ∧
      (∀ i < 7, ((e+i : ℕ) : ℤ) ∈ r') ∧ (∀ q ≤ Hh, ((itab+q : ℕ) : ℤ) ∈ r') ∧
      (∀ i < 15, ((cx+i : ℕ) : ℤ) ∈ r') ∧ ∀ i < 96, ((cx+32+i : ℕ) : ℤ) ∈ r') := by
  have hdp0 : d < lim.depth := by omega
  have hqq' : 0 ≤ qq := Nat.zero_le _
  unfold wbA1Entry
  refine IEnds.seq (T₁ := 14*Mm+10*Kk+14*Wn+14*qq+12*Wn+48*Ko+24*Mm+14*Hh+3000)
    (wbA1_e1_iends (lim := lim) (P := P) (d := d) (r0 := r) (pPow := pPow) (Bd := Bd) (T := _)
      hm1 hm2 hm3 hm4 hm5 hl1 hl2 hl3 hl4 hl5 subset_rfl hD hC hPo hdp0 hBd hsp hsw hKk hKo hWn hqq hu0 hXp hPw
      hAw hHh hitab hcx htbl hb1 hb2 hblk hcb haA hpk harN hf hB1 hB2 hB3 hB4 hB5 hB6 hB7 hB8 hB9 hB10 hB11 hB12
      le_rfl) ?_ (by omega)
  rintro σ1 r1 ⟨hr1, rfl⟩
  have hW1 : ((2^Wn : ℕ) : ℤ) ≤ lim.word := by rw [hXp]; exact le_trans (by exact_mod_cast hB5) hBd
  have hw2 : ((Hh*Wn+Ko+1 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hB13) hBd
  have hargN : 2*Wn+4 ≤ arN := by rw [harN]; omega
  have hcxA : cx+128 ≤ aA := by rw [haA, htbl]; omega
  refine IEnds.seq (T₁ := wbA1PascalTime Wn+wbA1ItabTime Hh Wn+200)
    (wbA1_e2_iends (lim := lim) (P := P) (d := d) (pPas := pPas) (pItab := pItab) (pF := pF) (pDiv := pDiv)
      (Aw := Aw) (Xp := Xp) hPas hF hIt hD hdp hsw (by omega) hW1 (by omega) hHK hK hw2 le_rfl) ?_ (by omega)
  rintro σ2 r2 ⟨hl, hr2, hp1, hi1, hout, hlp, hli⟩
  have gl : ∀ y, y ≠ 40 → σ2.loc y = (wbA1Fr lay rb rank0 e hdr copies cut Mm Kk Ko Wn qq u0 Xp Pw Aw Hh itab cx
      tbl b1 b2 blk cb aA pk arN f sh w).getD y 0 := by
    intro y hy; rw [hl y hy]; rfl
  have hE3 := wbA1_e3_iends (lim := lim) (P := P) (d := d) (σ := σ2) (r := r2) (T := 700) (e := e) (f := f)
    (tbl := tbl) (itab := itab) (Ko := Ko) (Pw := Pw) (cut := cut) (Xp := Xp) (cx := cx) (Mm := Mm) (Wn := Wn)
    (sh := sh) (u0 := u0) (rb := rb) (aA := aA) (Aw := Aw) (Hh := Hh) (sv := if w = 1 then 1 else 0)
    (by rw [gl 4 (by norm_num)]; rfl) (by rw [gl 37 (by norm_num)]; rfl) (by rw [gl 28 (by norm_num)]; rfl)
    (by rw [gl 25 (by norm_num)]; rfl) (by rw [gl 12 (by norm_num)]; rfl) (by rw [gl 22 (by norm_num)]; rfl)
    (by rw [gl 7 (by norm_num)]; rfl) (by rw [gl 20 (by norm_num)]; rfl) (by rw [gl 27 (by norm_num)]; rfl)
    (by rw [gl 10 (by norm_num)]; rfl) (by rw [gl 15 (by norm_num)]; rfl) (by rw [gl 9 (by norm_num)]; rfl)
    (by rw [gl 18 (by norm_num)]; rfl) (by rw [gl 19 (by norm_num)]; rfl) (by rw [gl 1 (by norm_num)]; rfl)
    (by rw [gl 33 (by norm_num)]; rfl) (by rw [gl 23 (by norm_num)]; rfl) (by rw [gl 24 (by norm_num)]; rfl)
    (by rw [gl 8 (by norm_num)]; rfl) (by rw [gl 38 (by norm_num)]; rfl) (by rw [gl 39 (by norm_num)]; rfl)
    (by omega) (by omega) hsw le_rfl
  refine hE3.mono (by omega) ?_
  rintro σ3 r3 ⟨h0, hr3, a1, a2, a3, a4, a5, a6, a7⟩
  refine ⟨h0, hr1.trans (hr2.trans hr3), a1, a2, a3, fun q hq => ?_, fun z hz => ?_, a5, fun q hq => ?_, a6, a7⟩
  · rw [a4 _ (Or.inr (Or.inl ⟨by omega, by omega⟩))]; exact hi1 q hq
  · rw [a4 z (by omega), hout z (by omega)]
  · exact hr3 (hli q hq)
end
end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabA1Spec` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
noncomputable section

theorem wbA1_time_le (M k W qq pre : ℕ) (hMk : M ≤ k) (hWk : W ≤ k) (hq : qq ≤ pre) :
    (14*M+10*(k+M)+14*W+14*qq+12*W+48*k+24*M+14*(M/2)+3000) +
      (wbA1PascalTime W+wbA1ItabTime (M/2) W+200) + 700 ≤ 5000*((k+1)^3+pre) := by
  unfold wbA1PascalTime wbA1ItabTime
  have h1 : M/2 ≤ k := by omega
  have h2 : W*W ≤ k*k := Nat.mul_le_mul hWk hWk
  have h3 : (M/2+1)*(14*W+44) ≤ (k+1)*(14*k+44) := Nat.mul_le_mul (by omega) (by omega)
  have h4 : (k+1)^3 = k*k*k+3*(k*k)+3*k+1 := by ring
  nlinarith [Nat.zero_le (k*k*k), Nat.zero_le (k*k)]

theorem wbA1_seg_of_getD {μ : ℕ → ℤ} {a : ℕ} {l : List ℤ} (h : ∀ i < l.length, μ (a+i) = l.getD i 0) :
    Seg μ a l := by
  intro i hi
  rw [h i hi, List.getD_eq_getElem _ _ hi]

theorem wbA1_span {r : Set ℤ} {b n : ℕ} (h : ∀ i < n, ((b+i : ℕ) : ℤ) ∈ r) :
    oracleLightDenseSpan r b n := by
  intro i hi0 hin
  have := h i.toNat (by omega)
  rwa [show (((b + i.toNat : ℕ)) : ℤ) = (b : ℤ) + i by push_cast; omega] at this

theorem wbA1_pre_spec (ps : PlanStage) (base : ℕ) (P : Program) (hI : Installed P base (wbA1Lib base))
    (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
    (source : ℕ → ℤ) (plan : Plan x hp) (gh : L2Ghost) (mem : ℕ → ℤ) (live : Set ℤ)
    (rb e rank₀ : ℕ) (w : ℤ)
    (hLaid : L2LaidAt ps lim x hp source plan gh mem live gh.lay) (hlay : gh.lay+11 ≤ e)
    (hrank : rank₀ < l2Copies x hp plan) (hout : 0 < outer x hp) (hd : d+4 ≤ lim.depth)
    (hscr : e+wbA1Scratch (foldedScratchOracleTask.pars x) ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) :
    IMeets lim P (base+0) d [(gh.lay : ℤ),(rb : ℤ),w,(rank₀ : ℤ),(e : ℤ)] mem live
      (5000*((outer x hp+1)^3+l2wcPre (2*mid x hp) (selectorLowFullFoldCutoff (mid x hp))))
      fun ret μ' live' => ∃ cx tbl aA : ℕ, ret = (cx : ℤ) ∧ live ⊆ live' ∧
        (∀ z, (z < e ∨ aA+wbArA (mid x hp) (outer x hp) (l2Win x hp) ≤ z) → μ' z = mem z) ∧
        Seg μ' e [((aA+wbArA (mid x hp) (outer x hp) (l2Win x hp) : ℕ) : ℤ),(tbl : ℤ),((e+7 : ℕ) : ℤ),
          (outer x hp : ℤ),((4^(2*outer x hp) : ℕ) : ℤ),(selectorLowFullFoldCutoff (mid x hp) : ℤ),
          ((2^l2Win x hp : ℕ) : ℤ)] ∧
        oracleLightDenseSpan live' e 7 ∧ oracleLightDenseSpan live' (e+7) (mid x hp/2+1) ∧
        (∀ rem ≤ mid x hp/2, μ' (e+7+rem) = (l2wbvInner x hp rem : ℤ)) ∧
        cx = e+7+(mid x hp/2+1) ∧
        Seg μ' cx (wbCxList (mid x hp) (outer x hp) (l2Win x hp) (selectorLowFullFoldCutoff (mid x hp))
          (plan.shiftsL.length*plan.shiftsR.length) (rank₀%(plan.shiftsL.length*plan.shiftsR.length))
          (decide (w = 1)) rb tbl aA) ∧
        oracleLightDenseSpan live' cx 15 ∧ WBMatAt μ' live' (cx+32) ∧ tbl = cx+128 ∧
        aA = tbl+l2Copies x hp plan*wbBlk (outer x hp) (selectorLowFullFoldCutoff (mid x hp)) (l2Win x hp) ∧
        aA+wbArA (mid x hp) (outer x hp) (l2Win x hp) ≤ e+wbA1Scratch (foldedScratchOracleTask.pars x) := by
  obtain ⟨⟨hIn,-,hGood,-⟩,hCtx,hCtxL,hStopLay,hLayL,hdr,ragged,lengths,h1,h2,h9,h10,-,-,-,-,-,hL⟩ := hLaid
  dsimp only [L2BLayout] at hL
  obtain ⟨-,-,-,-,-,a6,a7,-,-,-,a11,-,-,-⟩ := hL
  obtain ⟨hP0, hPc, hPp, hPd, hPf, hPpas, hPit⟩ := wbA1Lib_get hI
  set Mm := mid x hp with hMm
  set cut := selectorLowFullFoldCutoff Mm with hcut
  set sh := plan.shiftsL.length*plan.shiftsR.length with hsh
  have hcpsEq : l2Copies x hp plan = l2wcPre (2*Mm) cut*sh := l2wc_copies_eq
  have hh1 : mem (hdr+1) = ((l2Copies x hp plan : ℕ) : ℤ) := by
    simpa [oracleLightLowWorkspaceHeader] using a6 1 (by simp [oracleLightLowWorkspaceHeader])
  have hh2 : mem (hdr+2) = (cut : ℤ) := by
    simpa [oracleLightLowWorkspaceHeader] using a6 2 (by simp [oracleLightLowWorkspaceHeader])
  have hh3 : mem (hdr+3) = ((2*Mm : ℕ) : ℤ) := by
    rw [← l2wc_sites Mm]
    simpa [oracleLightLowWorkspaceHeader] using a6 3 (by simp [oracleLightLowWorkspaceHeader])
  have hh4 : mem (hdr+4) = (sh : ℤ) := by
    simpa [oracleLightLowWorkspaceHeader] using a6 4 (by simp [oracleLightLowWorkspaceHeader])
  have hhL (i : ℕ) (hi : i < 7) : ((hdr+i : ℕ) : ℤ) ∈ live := by
    have := a7 i (by omega) (by exact_mod_cast hi); push_cast; exact this
  have hlayL (i : ℕ) (hi : i < 11) : ((gh.lay+i : ℕ) : ℤ) ∈ live := by
    have := hLayL i (by omega) (by exact_mod_cast hi); push_cast; exact this
  have hsh0 : 0 < sh := by
    rcases Nat.eq_zero_or_pos sh with h0 | h0
    · rw [hcpsEq, h0] at hrank; simp at hrank
    · exact h0
  have hMk : Mm+1 ≤ outer x hp := by
    have := wbA1_ceil_ge Mm
    have h1 : 1 ≤ Mm := by
      by_contra h0
      have : Mm = 0 := by omega
      have hM0 : mid x hp = 0 := this
      simp only [outer] at hout
      rw [hM0] at hout; simp at hout
    show Mm+1 ≤ ⌈(10107/1000 : ℝ)*(Mm : ℝ)⌉₊ - Mm
    omega
  have hout' : Mm ≤ outer x hp := by omega
  have hKo10 : outer x hp ≤ 10*Mm := by
    have := l2wbrOut_le (foldedScratchOracleTask.pars x)
    rwa [l2wbrOut_eq, l2wbrMid_eq] at this
  have hceil := wbA1_ceil_ge Mm
  have hKoMm : outer x hp + Mm = ⌈(10107/1000 : ℝ)*(Mm : ℝ)⌉₊ := by
    show ⌈(10107/1000 : ℝ)*(Mm : ℝ)⌉₊ - Mm + Mm = _
    omega
  have hKk : ∀ j, j < outer x hp + Mm ↔ 1000*j < 10107*Mm := fun j => by
    rw [hKoMm]; exact wbA1_ceil_iff Mm j
  set Ko := outer x hp with hKo
  set Wn := l2Win x hp with hWn
  have hWle : Wn ≤ 2*Mm := wbA1_win_le Mm
  have hcutle : cut ≤ 2*Mm+1 := l2wc_cutoff_le Mm
  have hcut1 : 1 ≤ cut := by simp [hcut, selectorLowFullFoldCutoff]
  have hpre : l2wcPre (2*Mm) cut ≤ 4^Mm := wbA1_pre_le Mm cut hcutle
  have hpre1 : 1 ≤ l2wcPre (2*Mm) cut := by
    unfold l2wcPre
    obtain ⟨c, hc⟩ : ∃ c, cut = c+1 := ⟨cut-1, by omega⟩
    rw [hc, Finset.sum_range_succ']
    simp
  have hshle : sh ≤ 4^Mm := by
    have a1 := hGood.1
    have a2 := hGood.2.1
    calc sh ≤ 2^Mm*2^Mm := Nat.mul_le_mul a1 a2
      _ = 4^Mm := by rw [← mul_pow]; norm_num
  have hcp : l2Copies x hp plan ≤ 4^Mm*4^Mm := by
    rw [hcpsEq]; exact Nat.mul_le_mul hpre hshle
  have hshcp : sh ≤ l2Copies x hp plan := by
    rw [hcpsEq]; exact Nat.le_mul_of_pos_left _ hpre1
  have hWk : Wn ≤ Ko := by omega
  have hSc := wbA1_scratch_ok (foldedScratchOracleTask.pars x) Wn cut (l2Copies x hp plan)
    (by rw [l2wbrMid_eq, l2wbrOut_eq]; exact hMk) (by rw [l2wbrMid_eq]; exact hWle)
    (by rw [l2wbrMid_eq]; exact hcutle) (by rw [l2wbrMid_eq]; exact hcp)
  have hSc' : 7+(Mm/2+1)+128+l2Copies x hp plan*(Ko*16^Ko*cut*2^Wn)+wbArA Mm Ko Wn ≤
      wbA1Scratch (foldedScratchOracleTask.pars x) := hSc
  clear hSc
  obtain ⟨S, hSS⟩ : ∃ S, S = wbA1Scratch (foldedScratchOracleTask.pars x) := ⟨_, rfl⟩
  rw [← hSS] at hSc' hscr
  have hS17 : 2^17*(Ko+1) ≤ S := by
    rw [hSS]; exact Nat.le_add_left _ _
  have hBo := wbA1_bounds Mm Ko Wn cut (l2Copies x hp plan) sh e rank₀ S (by omega) hMk hWk hcut1 hrank hsh0 hshcp
    (by simpa using hSc') hS17
  obtain ⟨hb1', hb2', hb3', hb4', hb5', hb6', hb7', hb8', hb9', hb10', hb11', hb12', -⟩ := hBo
  have h416 : 4^(2*Ko) = 16^Ko := by rw [pow_mul]; norm_num
  have h416' : 2^(4*Ko) = 16^Ko := by rw [pow_mul]; norm_num
  have h44 : 2^(2*Mm) = 4^Mm := by rw [pow_mul]; norm_num
  have hqle : rank₀/sh < l2wcPre (2*Mm) cut := by
    rw [Nat.div_lt_iff_lt_mul hsh0]; rw [hcpsEq] at hrank; exact hrank
  have hTle := wbA1_time_le Mm Ko Wn (rank₀/sh) (l2wcPre (2*Mm) cut) (by omega) hWk hqle.le
  have hdep : d+1 < lim.depth := by omega
  have hBdw : ((e+S : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hscr) hsw
  have hspace : ∀ q, (q ≤ hdr+4 ∨ q ≤ gh.lay+1) → q < lim.space := by
    intro q hq; omega
  have hrun := wbA1_run (lim := lim) (P := P) (d := d) (pDiv := base+3) (pCeil := base+1) (pPow := base+2)
    (pPas := base+5) (pItab := base+6) (pF := base+4) (lay := gh.lay) (rb := rb) (rank0 := rank₀) (e := e)
    (hdr := hdr) (copies := l2Copies x hp plan) (cut := cut) (Mm := Mm) (Kk := Ko+Mm) (Ko := Ko) (Wn := Wn)
    (qq := rank₀/sh) (u0 := rank₀%sh) (Xp := 2^Wn) (Pw := 16^Ko) (Aw := 4^Mm) (Hh := Mm/2) (itab := e+7)
    (cx := e+7+Mm/2+1) (tbl := e+7+Mm/2+1+128) (b1 := Ko*16^Ko) (b2 := Ko*16^Ko*cut)
    (blk := Ko*16^Ko*cut*2^Wn) (cb := l2Copies x hp plan*(Ko*16^Ko*cut*2^Wn))
    (aA := e+7+Mm/2+1+128+l2Copies x hp plan*(Ko*16^Ko*cut*2^Wn))
    (pk := (2*Ko+1)*16^Ko) (arN := wbArA Mm Ko Wn) (sh := sh)
    (f := e+7+Mm/2+1+128+l2Copies x hp plan*(Ko*16^Ko*cut*2^Wn)+wbArA Mm Ko Wn) (Bd := e+S) (w := w)
    (μ := mem) (r := live) (T := 5000*((Ko+1)^3+l2wcPre (2*Mm) cut))
    h1 hh1 hh2 hh3 hh4 (by exact_mod_cast hlayL 1 (by omega)) (by exact_mod_cast hhL 1 (by omega))
    (by exact_mod_cast hhL 2 (by omega)) (by exact_mod_cast hhL 3 (by omega)) (by exact_mod_cast hhL 4 (by omega))
    hPd hPc hPp hPpas hPf hPit hdep hBdw hspace hsw hKk rfl rfl rfl (by simp [Nat.mod_add_div']) rfl h416' h44 rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl (by unfold wbArA wbArC wbArD; ring) rfl
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hTle
  rw [← hSS]
  refine ⟨wbA1Entry (base+3) (base+1) (base+2) (base+5) (base+6), hP0, ?_⟩
  refine hrun.mono le_rfl ?_
  rintro σ' r' ⟨h0, hr, g1, g2, g3, g4, g5, l1, l2, l3, l4⟩
  refine ⟨e+7+Mm/2+1, e+7+Mm/2+1+128, e+7+Mm/2+1+128+l2Copies x hp plan*(Ko*16^Ko*cut*2^Wn), h0, hr,
    fun z hz => g5 z (by rcases hz with hz | hz; exacts [Or.inl hz, Or.inr hz]), ?_, wbA1_span l1, wbA1_span (fun i hi => ?_), fun rem hrem => ?_, rfl, ?_,
    wbA1_span l3, fun i hi => ⟨?_, ?_⟩, rfl, ?_, by omega⟩
  · rw [h416]
    refine wbA1_seg_of_getD fun i hi => ?_
    simpa using g1 i (by simpa using hi)
  · change i < Mm/2+1 at hi; exact l2 i (by omega)
  · rw [g4 rem hrem]
    simp [l2wbvInner, l2wCapOf, wbA1Ball_eq_inner]
    rfl
  · refine wbA1_seg_of_getD fun i hi => ?_
    have := g2 i (by simpa [wbCxList] using hi)
    simp only [wbCxList]
    rw [h416]; simpa using this
  · exact g3 i hi
  · exact l4 i hi
  · unfold wbBlk; rw [h416]

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabA1Top` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
noncomputable section

/-- (A1) The prelude. -/
theorem frontierL2WBVO_pre_done : type_of% @frontierL2WBVO_pre := fun ps =>
  ⟨{ lib := wbA1Lib, entry := 0, C := 5000, depth := 4, scratch := wbA1Scratch,
     scratch_poly := wbA1_scratch_poly, word := fun _ => 0,
     word_poly := ⟨0, 0, fun _ => Nat.zero_le _⟩,
     spec := fun base P hI lim d x _ hp source plan gh mem live rb e rank₀ w hLaid hlay hrank hout hd hscr hsw _ =>
       wbA1_pre_spec ps base P hI lim d x hp source plan gh mem live rb e rank₀ w hLaid hlay hrank hout hd hscr hsw }⟩

#print axioms frontierL2WBVO_pre_done

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabFinal` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables: the sorry-free stage

The copies of `wbTab_vals` and `frontierL2WBVO_tables_of_parts` with the `_done` math and parts.
Only the prelude `frontierL2WBVO_pre` (A1) is a hypothesis.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option maxHeartbeats 4000000 in
/-- (glue, math) The native values of the channel visitor are the stored entries `l2wbvoVal`. -/
theorem wbTabF_vals (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (plan : Plan x hp) (side : Bool)
    (raw : AlignedRawHalf (mid x hp) (outer x hp) → ℤ) (rank₀ : ℕ) (mem μ₁ μ₂ : ℕ → ℤ)
    (live live₂ : Set ℤ) (rb e tbl : ℕ)
    (hRoots : L2WBVRootsAt x hp side raw mem live rb e) (hμ₁ : ∀ z < e, μ₁ z = mem z)
    (hrank₀ : rank₀ < l2Copies x hp plan)
    (hA2 : ∀ a' < selectorLowFullFoldCutoff (mid x hp), ∀ g < (2*mid x hp).choose a',
      ∀ t < outer x hp, ∀ deg < selectorLowFullFoldCutoff (mid x hp),
      ∀ j ≤ wbChRem (mid x hp) a' (wbChCo (2*mid x hp) a' g)*l2Win x hp/outer x hp,
      ∀ q < (l2Win x hp).choose j,
      ∀ u < wbE (outer x hp) (l2Win x hp) (wbChOpp (mid x hp) side a' (wbChCo (2*mid x hp) a' g)) t,
        ((wbCell tbl (outer x hp) (selectorLowFullFoldCutoff (mid x hp)) (l2Win x hp)
            ((l2wcPre (2*mid x hp) a'+g)*(plan.shiftsL.length*plan.shiftsR.length)+
              rank₀%(plan.shiftsL.length*plan.shiftsR.length)) t
            (wbCode (outer x hp) (l2Win x hp) (wbChOpp (mid x hp) side a' (wbChCo (2*mid x hp) a' g)) t u)
            deg (l2wcPre (l2Win x hp) j+q) : ℕ) : ℤ) ∈ live₂ ∧
        μ₂ (wbCell tbl (outer x hp) (selectorLowFullFoldCutoff (mid x hp)) (l2Win x hp)
            ((l2wcPre (2*mid x hp) a'+g)*(plan.shiftsL.length*plan.shiftsR.length)+
              rank₀%(plan.shiftsL.length*plan.shiftsR.length)) t
            (wbCode (outer x hp) (l2Win x hp) (wbChOpp (mid x hp) side a' (wbChCo (2*mid x hp) a' g)) t u)
            deg (l2wcPre (l2Win x hp) j+q)) =
          wbVal (outer x hp) (l2Win x hp) (wbChOpp (mid x hp) side a' (wbChCo (2*mid x hp) a' g)) t
            (wbChRem (mid x hp) a' (wbChCo (2*mid x hp) a' g)) (wbJof (l2Win x hp) j q)
            (fun L => μ₁ (rb+1+((L*4^(mid x hp)+wbChMask a' (wbChCo (2*mid x hp) a' g))*(2*mid x hp+1)+deg))) u) :
    ∀ (_ : NeZero (outer x hp)) (hW : l2Win x hp ≤ outer x hp) (rank : ℕ), rank < l2Copies x hp plan →
      rank%(plan.shiftsL.length*plan.shiftsR.length) = rank₀%(plan.shiftsL.length*plan.shiftsR.length) →
      ∀ G : L2WGroup (mid x hp) (outer x hp), G.start < outer x hp →
        G.opp = l2wbvoOpp x hp plan side rank → G.rem = l2wbvoRem x hp plan side rank →
        G.key = lowWindowMixedGroupAnchor (l2wInside x hp hW G)
          (lowWindowMixedGroupKey (l2wInside x hp hW G) G.key) →
        ∀ deg < selectorLowFullFoldCutoff (mid x hp), ∀ c < l2wInner x hp hW G,
          ((tbl+l2wbvoIdx (outer x hp) (4^(2*outer x hp)) (selectorLowFullFoldCutoff (mid x hp))
              (2^l2Win x hp) rank G.start (l2wKeyCode G.key) deg+c : ℕ) : ℤ) ∈ live₂ ∧
          μ₂ (tbl+l2wbvoIdx (outer x hp) (4^(2*outer x hp)) (selectorLowFullFoldCutoff (mid x hp))
              (2^l2Win x hp) rank G.start (l2wKeyCode G.key) deg+c) =
            l2wbvoVal x hp plan hW side raw rank G deg c := by
  intro inst hW rank hrank hrk G hst hopp hrem hanc deg hdeg c hc
  have hcut := l2wc_cutoff_le (mid x hp)
  -- the rank
  obtain ⟨a',ha',g,hg,u,hu,hrkE⟩ := l2wc_decomp (S := 2*mid x hp) (cut := selectorLowFullFoldCutoff (mid x hp))
    (T := plan.shiftsL.length*plan.shiftsR.length) (c := rank) (by rw [← l2wc_copies_eq]; exact hrank)
  have hu0 : u = rank₀%(plan.shiftsL.length*plan.shiftsR.length) := by
    rw [← hrk,hrkE,wbTab_mod hu]
  obtain ⟨hmask,hoppE,hremE⟩ := wbm_channel_done x hp plan side ha' hg hu
  rw [← hrkE] at hmask hoppE hremE
  -- the rare set
  have hcB : c < wbBall (l2Win x hp) (G.rem*l2Win x hp/outer x hp) := by
    rw [l2wInner_eq_bv] at hc; exact hc
  obtain ⟨j,hj,q,hq,rfl⟩ := wbm_decompC hcB
  -- the anchor
  have hκ : ∀ q' : Fin (outer x hp),
      (Sum.inl q' ∈ selectorLowMixedCyclicSites hW G.opp (l2wStart x hp G) → (G.key (.inl q')).2 = false) ∧
      (Sum.inr q' ∈ selectorLowMixedCyclicSites hW G.opp (l2wStart x hp G) → (G.key (.inr q')).1 = false) :=
    fun q' => wbm_anchorBits_done (l2wInside x hp hW G) G.key hanc q'
  obtain ⟨huE,hcode⟩ := wbm_anchor_done hW G.opp (l2wStart x hp G) G.key hκ
  have hstart : (l2wStart x hp G).val = G.start := Nat.mod_eq_of_lt hst
  rw [hstart] at huE hcode
  have hrem' : G.rem = wbChRem (mid x hp) a' (wbChCo (2*mid x hp) a' g) := hrem.trans hremE
  have hopp' : G.opp = wbChOpp (mid x hp) side a' (wbChCo (2*mid x hp) a' g) := hopp.trans hoppE
  have hj' : j ≤ wbChRem (mid x hp) a' (wbChCo (2*mid x hp) a' g)*l2Win x hp/outer x hp := by
    rw [← hrem']; exact hj
  have huE' : wbEmitIdx (outer x hp) (l2Win x hp) G.opp G.start G.key <
      wbE (outer x hp) (l2Win x hp) (wbChOpp (mid x hp) side a' (wbChCo (2*mid x hp) a' g)) G.start := by
    rw [← hopp']; exact huE
  obtain ⟨hlive,hval⟩ := hA2 a' ha' g hg G.start hst deg hdeg j hj' q hq _ huE'
  rw [← hopp',← hu0,← hrkE,hcode] at hlive hval
  rw [← hrem'] at hval
  unfold wbCell at hlive hval
  refine ⟨hlive,?_⟩
  rw [hval,frontierL2WBVO_value_done x hp plan hW side raw rank G deg _ hc]
  -- the contraction
  have hJ : ∀ i, i ∈ (l2wCoord x hp hW G ⟨_,hc⟩).val.map (Function.Embedding.subtype _) ↔
      i ∈ selectorLowMixedCyclicSites hW G.opp (l2wStart x hp G) ∧
        wbJof (l2Win x hp) j q (wbJx (outer x hp) (l2wStart x hp G).val (wbSiteP i)) = true := by
    intro i; rw [hstart]; exact wbm_coord_done x hp hW G hst hj hq hc i
  have hR : ∀ o : LowRunOuterLetters (outer x hp),
      (fun L => μ₁ (rb+1+((L*4^(mid x hp)+wbChMask a' (wbChCo (2*mid x hp) a' g))*(2*mid x hp+1)+deg)))
        (l2wbvOuterIdx o) = (lowRunChannelRoot side raw (l2wbvoChan x hp plan rank) o).coeff deg := by
    intro o
    obtain ⟨hR1,-,-,hR4⟩ := hRoots
    have hlt := wbTab_idx_lt (l2wbr_outerIdx_lt o) (l2wbr_chMask_lt (l2wbvoChan x hp plan rank))
      (show deg < 2*mid x hp+1 by omega)
    have hsz : l2wbvRootsSize x hp = 12^(outer x hp)*4^(mid x hp)*(2*mid x hp+1) := rfl
    simp only
    rw [← hmask,hμ₁ _ (by omega)]
    exact hR4 _ o deg (by omega)
  have := wbm_contr_done hW G.opp (l2wStart x hp G) G.rem _ (wbJof (l2Win x hp) j q) hJ G.key hκ
    (lowRunChannelRoot side raw (l2wbvoChan x hp plan rank)) deg
    (fun L => μ₁ (rb+1+((L*4^(mid x hp)+wbChMask a' (wbChCo (2*mid x hp) a' g))*(2*mid x hp+1)+deg))) hR
  rw [hstart] at this
  exact this


set_option maxHeartbeats 8000000 in
/-- (composition) The tables procedure from its parts. -/
theorem wbTabF_of_pre (pre : ∀ ps : PlanStage, Nonempty (WBPre ps)) (ps : PlanStage) (sR kR : ℕ) : Nonempty (L2WBVOTables ps sR kR) := by
  obtain ⟨A1⟩ := pre ps
  obtain ⟨D0⟩ := frontierL2WBVO_sites_done
  obtain ⟨D1⟩ := frontierL2WBVO_fill_done
  obtain ⟨D2⟩ := frontierL2WBVO_yates_done
  obtain ⟨D3⟩ := frontierL2WBVO_emit_done
  obtain ⟨Dj⟩ := frontierL2WBVO_J_of_done D0 D1 D2 D3
  obtain ⟨Ct⟩ := frontierL2WBVO_TD_of_done Dj
  obtain ⟨B⟩ := frontierL2WBVO_ch_of_done Ct
  obtain ⟨A2⟩ := frontierL2WBVO_all_of_done B
  refine ⟨{
    lib := wbTabLib A1 A2
    entry := 0
    C := 2*A1.C+A2.C+20
    depth := A1.depth+A2.depth+1
    scratch := A1.scratch
    scratch_poly := A1.scratch_poly
    word := fun pars => A1.word pars+wbWord (l2wbrOut pars) (polyBound sR kR pars)
    word_poly := wbTab_poly_add A1.word_poly (wbm_wordPoly_done sR kR)
    spec := ?_ }⟩
  intro base P hInst lim d x _ hp source plan gh mem live rb e rank₀ w raw hLaid hlayrb hRoots hbound
    hrank₀ hk hDep hSp hsw hWd
  obtain ⟨hb0,hI1,hI2⟩ := wbTabLib_installed A1 A2 hInst
  obtain ⟨hp1,hp2,hp3,hp4,hp5⟩ := wbm_params_done x hp hk
  have hDep' : d+(A1.depth+A2.depth+1) ≤ lim.depth := hDep
  have hd : d < lim.depth := by omega
  have hWd' : ((A1.word (foldedScratchOracleTask.pars x)+
      wbWord (outer x hp) (polyBound sR kR (foldedScratchOracleTask.pars x)) : ℕ) : ℤ) ≤ lim.word := by
    have : l2wbrOut (foldedScratchOracleTask.pars x) = outer x hp := l2wbrOut_eq x hp
    rw [← this]; exact_mod_cast hWd
  have hW1 : ((A1.word (foldedScratchOracleTask.pars x) : ℕ) : ℤ) ≤ lim.word := by
    have : ((A1.word (foldedScratchOracleTask.pars x) : ℕ) : ℤ) ≤
        ((A1.word (foldedScratchOracleTask.pars x)+
          wbWord (outer x hp) (polyBound sR kR (foldedScratchOracleTask.pars x)) : ℕ) : ℤ) := by
      exact_mod_cast Nat.le_add_right _ _
    omega
  have hW2 : ((wbWord (outer x hp) (polyBound sR kR (foldedScratchOracleTask.pars x)) : ℕ) : ℤ) ≤
      lim.word := by
    have : ((wbWord (outer x hp) (polyBound sR kR (foldedScratchOracleTask.pars x)) : ℕ) : ℤ) ≤
        ((A1.word (foldedScratchOracleTask.pars x)+
          wbWord (outer x hp) (polyBound sR kR (foldedScratchOracleTask.pars x)) : ℕ) : ℤ) := by
      exact_mod_cast Nat.le_add_left _ _
    omega
  -- the roots
  have hR1 := hRoots.1
  have hsz : l2wbvRootsSize x hp = 12^(outer x hp)*4^(mid x hp)*(2*mid x hp+1) := rfl
  rw [hsz] at hR1
  have hle : gh.lay+11 ≤ e := by omega
  have hRB := wbm_rootsBound_done hRoots hbound
  -- the copies
  have hcop : l2Copies x hp plan = l2wcPre (2*mid x hp) (selectorLowFullFoldCutoff (mid x hp))*
      (plan.shiftsL.length*plan.shiftsR.length) := l2wc_copies_eq
  have hsh : 0 < plan.shiftsL.length*plan.shiftsR.length := by
    rcases Nat.eq_zero_or_pos (plan.shiftsL.length*plan.shiftsR.length) with h|h
    · rw [hcop,h,Nat.mul_zero] at hrank₀; omega
    · exact h
  -- the clock
  have hge := wbm_line_ge_done (M := mid x hp) (k := outer x hp) (W := l2Win x hp)
    (cut := selectorLowFullFoldCutoff (mid x hp)) (by omega) (by omega) hp4
  rw [wbm_line x hp] at hge
  obtain ⟨hc1,hc2,hc3⟩ := wbTab_clock (C1 := A1.C) (C2 := A2.C) hge (wbm_line x hp)
  refine IMeets.of_body hb0 ?_
  unfold wbEntryBody
  -- the prelude
  have hA1 := A1.spec (base+1) P hI1 lim (d+1) x hp source plan gh mem live rb e rank₀ w hLaid hle
    hrank₀ hk (by omega) hSp hsw hW1
  refine IEnds.callToThen hA1 ⟨?_,?_⟩ ?_ hd
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; exact hc1) ?_
  · intro y hy
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl <;> simp [Expr.Safe]
  · simp [Expr.val,frame]
  · intro y hy
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl <;> simp [OracleNativeExpressionReads]
  rintro ret₁ μ₁ live₁ ⟨cx,tbl,aA,rfl,hL1,hF1,hHdr,hHdrL,hItL,hIt,hcx,hCx,hCxL,hMat,htbl,haA,hfS⟩
  have hμ₁ : ∀ z < e, μ₁ z = mem z := fun z hz => hF1 z (Or.inl hz)
  -- the channels
  have hRB₁ : ∀ i < 12^(outer x hp)*4^(mid x hp)*(2*mid x hp+1), ((rb+1+i : ℕ) : ℤ) ∈ live₁ ∧
      |μ₁ (rb+1+i)| ≤ (polyBound sR kR (foldedScratchOracleTask.pars x) : ℤ) := by
    intro i hi
    obtain ⟨a1,a2⟩ := hRB i hi
    exact ⟨hL1 a1,by rw [hμ₁ _ (by omega)]; exact a2⟩
  have hA2 := A2.spec (base+1+(A1.lib (base+1)).length) P hI2 lim (d+1) μ₁ live₁ cx (mid x hp) (outer x hp)
    (l2Win x hp) (selectorLowFullFoldCutoff (mid x hp)) (plan.shiftsL.length*plan.shiftsR.length)
    (rank₀%(plan.shiftsL.length*plan.shiftsR.length)) rb tbl aA
    (polyBound sR kR (foldedScratchOracleTask.pars x)) (decide (w = 1)) hCx hCxL hMat hp1 hp2 hp3 hp4 hp5
    (Nat.mod_lt _ hsh) hRB₁ (by omega) (by omega) (by rw [haA,hcop]) (by omega) (by omega) hsw hW2
  refine IEnds.callToThen hA2 ⟨?_,?_⟩ ?_ hd
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; exact hc2) ?_
  · intro y hy
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl; simp [Expr.Safe]
  · simp [Expr.val,frame,setLocal]
  · intro y hy
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl; simp [OracleNativeExpressionReads]
  rintro ret₂ μ₂ live₂ ⟨hL2,hF2,hV2⟩
  -- return `e`
  refine IEnds.setTo (e : ℤ) ⟨by simp [Expr.Safe],by simp [Expr.val,frame,setLocal]⟩
    (by simp [OracleNativeExpressionReads]) (by simp only [Expr.cost]; exact hc3) ?_
  dsimp only
  have hF : ∀ z, (z < e ∨ aA+wbArA (mid x hp) (outer x hp) (l2Win x hp) ≤ z) → μ₂ z = mem z := by
    intro z hz
    rcases hz with hz|hz
    · rw [hF2 z (Or.inl (by omega))]; exact hF1 z (Or.inl hz)
    · rw [hF2 z (Or.inr hz)]; exact hF1 z (Or.inr hz)
  have hF2' : ∀ z < tbl, μ₂ z = μ₁ z := fun z hz => hF2 z (Or.inl hz)
  refine ⟨e,aA+wbArA (mid x hp) (outer x hp) (l2Win x hp),by simp [frame,setLocal],le_rfl,by omega,hfS,
    hL1.trans hL2,fun z hz => hF z hz,?_⟩
  refine ⟨tbl,e+7,fun i hi => ?_,fun i a b => hL2 (hHdrL i a b),by omega,by omega,
    fun i a b => hL2 (hItL i a b),fun rem hrem => ?_,?_,?_⟩
  · have : i < 7 := by simpa using hi
    rw [hF2' _ (by omega)]; exact hHdr i hi
  · rw [hF2' _ (by omega)]; exact hIt rem hrem
  · rw [haA]; unfold wbBlk; simp only [Nat.mul_assoc]; omega
  · exact wbTabF_vals x hp plan (decide (w = 1)) raw rank₀ mem μ₁ μ₂ live live₂ rb e tbl hRoots hμ₁ hrank₀ hV2


/-- The outer tables stage. -/
theorem frontierL2WBVO_tables_done : type_of% @frontierL2WBVO_tables :=
  fun ps sR kR => wbTabF_of_pre frontierL2WBVO_pre_done ps sR kR

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.wbTabF_of_pre
#print axioms APSPResearch.Frontier.frontierL2WBVO_tables_done

end

/-! ### merged from `FrontierL2_Build_BKVecRawFillMain` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-! # F5 of the raw fill: the glue `frontierL2WBV_rawFill_of`

Body (frame `[lay, g1, g2, sc, B, bt, gt, w, run, i, j, mL, mR, g]`):
```
v14 := M(lay+1) (hdr) ; v14 := M(v14+3) (2M) ; v15 := div [v14, 2] (M) ;
v16 := div [10107·M+999, 1000] (W) ; v17 := v16−v15 (k) ;
v18 := prep [lay, M, k, w, i, j, mL, mR, g] (pr) ; v19 := M(pr+4)+M(pr+5)·(W+2) (st) ;
v20 := 4W+M ; fill [st, v20, 0] ; v21 := st+v20 (tb) ; v22 := pow12 [W] (N) ;
M(tb) := tb+1+N ; loop [lay, M, k, g1, g2, sc, B, bt, gt, w, run, i, j, pr, st, tb, N] ; return tb
```
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## Helpers -/

theorem l2wbvFill_ceil (M : ℕ) :
    ⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊ = (10107*M+999)/1000 := by
  apply le_antisymm
  · apply Nat.ceil_le.mpr
    have h : 10107*M ≤ 1000*((10107*M+999)/1000) := by omega
    have h' : ((10107*M : ℕ) : ℝ) ≤ ((1000*((10107*M+999)/1000) : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    linarith
  · rcases Nat.eq_zero_or_pos ((10107*M+999)/1000) with h0|h0
    · rw [h0]; exact Nat.zero_le _
    · have h1 : (10107*M+999)/1000-1 < ⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊ := by
        apply Nat.lt_ceil.mpr
        have h : 1000*((10107*M+999)/1000-1) < 10107*M := by omega
        have h' : ((1000*((10107*M+999)/1000-1) : ℕ) : ℝ) < ((10107*M : ℕ) : ℝ) := by exact_mod_cast h
        push_cast at h'
        linarith
      omega

theorem l2wbvFill_W (x : OracleInst) (hp : 0 < x.p) :
    (10107*mid x hp+999)/1000 = mid x hp+outer x hp := by
  have h := rawPoly_ceil_ge (mid x hp)
  have e := l2wbvFill_ceil (mid x hp)
  simp only [outer]
  rw [e] at h ⊢
  omega

theorem l2wbvFill_hdr {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {source : ℕ → ℤ} {plan : Plan x hp} {gh : L2Ghost} {mem : ℕ → ℤ} {live : Set ℤ}
    (h : L2LaidAt ps lim x hp source plan gh mem live gh.lay) :
    ∃ hdr : ℕ, mem (gh.lay+1) = (hdr : ℤ) ∧ ((gh.lay+1 : ℕ) : ℤ) ∈ live ∧
      mem (hdr+3) = ((2*mid x hp : ℕ) : ℤ) ∧ ((hdr+3 : ℕ) : ℤ) ∈ live ∧ hdr+7 ≤ gh.lay+1 := by
  obtain ⟨-,-,-,-,hLayL,hdr,ragged,lengths,h1,-,-,-,-,-,-,-,-,hL⟩ := h
  dsimp only [L2BLayout] at hL
  obtain ⟨-,-,-,-,-,a6,a7,-,-,-,a11,-⟩ := hL
  refine ⟨hdr,h1,?_,?_,?_,a11⟩
  · have := hLayL 1 (by norm_num) (by norm_num); push_cast; exact this
  · have := a6 3 (by simp [oracleLightLowWorkspaceHeader])
    simpa [oracleLightLowWorkspaceHeader,lowRunSite_card,two_mul] using this
  · have := a7 3 (by norm_num) (by norm_num); push_cast; exact this

/-! ## Powers of twelve -/

/-- `[e] ↦ 12^e`. -/
def l2wbvPow12Body : Stmt :=
  .set 1 (k 1) ;; .set 2 (k 0) ;;
  .while (.lt (v 2) (v 0)) (.set 1 (v 1 *' k 12) ;; .set 2 (v 2 +' k 1)) ;;
  .set 0 (v 1)

theorem l2wbv_pow12_imeets {lim : Limits} {P : Program} {d p : ℕ} (hP : P[p]? = some l2wbvPow12Body)
    {μ : ℕ → ℤ} {r : Set ℤ} {e : ℕ} (hw : ((12^e : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P p d [(e : ℤ)] μ r (20*e+20) fun ret μ' r' =>
      ret = ((12^e : ℕ) : ℤ) ∧ μ' = μ ∧ r' = r := by
  have he : e < 12^e := Nat.lt_pow_self (by norm_num)
  have h1 : 1 ≤ 12^e := Nat.one_le_pow _ _ (by norm_num)
  have hW : ∀ z : ℕ, z ≤ 12^e → |(z : ℤ)| ≤ lim.word := fun z hz => by
    rw [abs_of_nonneg (by positivity)]; exact le_trans (by exact_mod_cast hz) hw
  refine IMeets.of_body hP ?_
  unfold l2wbvPow12Body
  refine IEnds.setToThen 1 ⟨by simpa [Expr.Safe] using hW 1 h1,by simp [Expr.val]⟩ trivial
    (by simp [Expr.cost]) ?_
  refine IEnds.setToThen 0 ⟨by simpa [Expr.Safe] using hW 0 (Nat.zero_le _),by simp [Expr.val]⟩ trivial
    (by simp [Expr.cost]) ?_
  let I : ℕ → State → Set ℤ → Prop := fun t σ r' =>
    σ = ⟨frame [(e : ℤ),((12^t : ℕ) : ℤ),(t : ℤ)],μ⟩ ∧ r' = r
  refine IEnds.seq _ (IEnds.while (Q := I e) I e 8 ⟨by simp [setLocal],rfl⟩ ?_ ?_) ?_
    (by simp [Expr.cost,Cond.cost]; ring_nf; omega)
  · rintro t σ r' ht ⟨rfl,rfl⟩
    have ht12 : 12^(t+1) ≤ 12^e := Nat.pow_le_pow_right (by norm_num) ht
    have hz : (12 : ℤ)^t*12 = ((12^(t+1) : ℕ) : ℤ) := by push_cast; ring
    refine ⟨⟨trivial,trivial⟩,by simp [Cond.Holds,Expr.val,frame]; exact_mod_cast ht,
      by simp [OracleNativeConditionReads,OracleNativeExpressionReads],?_⟩
    refine IEnds.setToThen ((12^(t+1) : ℕ) : ℤ) ⟨⟨trivial,by simpa [Expr.Safe] using hW 12 (by
        have : 12 ≤ 12^(t+1) := by
          calc 12 = 12^1 := by norm_num
            _ ≤ 12^(t+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega),by simp [Expr.val,Op.eval,frame]; rw [hz]; exact le_trans (le_abs_self _) (hW _ ht12)⟩,
        by simp [Expr.val,Op.eval,frame]; ring⟩ (by simp [OracleNativeExpressionReads])
      (by simp [Expr.cost]) ?_
    refine IEnds.setTo ((t : ℤ)+1) ⟨⟨trivial,by simpa [Expr.Safe] using hW 1 h1,by
        simp [Expr.val,Op.eval,frame,setLocal]; have := hW (t+1) (by omega); push_cast at this; exact this⟩,
        by simp [Expr.val,Op.eval,frame,setLocal]⟩ (by simp [OracleNativeExpressionReads])
      (by simp [Expr.cost]) ⟨?_,rfl⟩
    simp [setLocal]
  · rintro σ r' ⟨rfl,rfl⟩
    exact ⟨⟨trivial,trivial⟩,by simp [Cond.Holds,Expr.val,frame],
      by simp [OracleNativeConditionReads,OracleNativeExpressionReads],rfl,rfl⟩
  · rintro σ r' ⟨rfl,rfl⟩
    exact IEnds.set trivial trivial (by simp [Expr.cost]; omega) ⟨by simp [Expr.val,frame],rfl,rfl⟩

/-! ## The zero state -/

theorem l2wbvState_zero {x : OracleInst} {hp : 0 < x.p} {side : Bool} {mL mR : ℕ}
    {mem : ℕ → ℤ} {live : Set ℤ} {st : ℕ}
    (hz : ∀ i < l2wbvStateSize x hp, mem (st+i) = 0)
    (hs : oracleLightDenseSpan live st (l2wbvStateSize x hp)) :
    L2WBVFillStateAt x hp side mL mR 0 mem live st := by
  unfold l2wbvStateSize at hz
  have hN : ∀ b : WalshBandBlock (mid x hp) (outer x hp), l2wbvLetN 0 b = fun _ => 0 := fun b => by
    funext t; simp [l2wbvLetN,l2wbvRawOf,l2wbvDig]
  have hO : ∀ b : WalshBandBlock (mid x hp) (outer x hp), l2wbvLetO 0 b = fun _ => 0 := fun b => by
    funext t; simp [l2wbvLetO,l2wbvRawOf,l2wbvDig]
  have hA : ∀ {d l : ℕ} (map : Matrix (Fin d) (Fin (mid x hp+outer x hp)) (ZMod 2)) (letter : Fin l)
      [NeZero l], letter ≠ 0 → ∀ q, walshRawAddress map (fun _ => (0 : Fin l)) letter q = false := by
    intro d l map letter _ hl q
    have h0 : (fun i : Fin (mid x hp+outer x hp) => walshBitEquiv (decide ((0 : Fin l) = letter))) = 0 := by
      funext i; simp [walshBitEquiv,Ne.symm hl]
    simp only [walshRawAddress,h0,Matrix.mulVec_zero]
    simp [walshVectorEquiv,walshBitEquiv]
  refine ⟨hs,fun p hp' => ?_,fun t ht => ⟨0,by norm_num,?_⟩,fun t ht => ⟨0,by norm_num,?_⟩,
    fun q hq => Or.inl ?_,fun bL bR _ _ => ?_⟩
  · rw [hz _ (by omega)]; simp [l2wbvDig]
  · rw [show st+(mid x hp+outer x hp)+t = st+((mid x hp+outer x hp)+t) by ring,hz _ (by omega)]
  · rw [show st+2*(mid x hp+outer x hp)+t = st+(2*(mid x hp+outer x hp)+t) by ring,hz _ (by omega)]
  · rw [show st+3*(mid x hp+outer x hp)+q = st+(3*(mid x hp+outer x hp)+q) by ring,hz _ (by omega)]
  · simp only [hN,hO]
    refine ⟨fun t => ⟨?_,?_⟩,fun q => ⟨?_,?_⟩,fun q => ?_⟩
    · have := t.isLt
      rw [show st+(mid x hp+outer x hp)+t.val = st+((mid x hp+outer x hp)+t.val) by ring,hz _ (by omega)]; rfl
    · have := t.isLt
      rw [show st+2*(mid x hp+outer x hp)+t.val = st+(2*(mid x hp+outer x hp)+t.val) by ring,
        hz _ (by omega)]; rfl
    · have := q.isLt
      rw [show st+3*(mid x hp+outer x hp)+q.val = st+(3*(mid x hp+outer x hp)+q.val) by ring,
        hz _ (by omega),hA _ (3 : Fin 4) (by decide)]; rfl
    · have := q.isLt
      rw [show st+3*(mid x hp+outer x hp)+mid x hp+q.val = st+(3*(mid x hp+outer x hp)+mid x hp+q.val) by
        ring,hz _ (by omega),hA _ (2 : Fin 3) (by decide)]; rfl
    · have := q.isLt
      rw [show st+3*(mid x hp+outer x hp)+2*mid x hp+q.val =
        st+(3*(mid x hp+outer x hp)+2*mid x hp+q.val) by ring,hz _ (by omega),
        hA _ (1 : Fin 3) (by decide)]; rfl

/-! ## The procedure -/

/-- The fill, frame `[lay, g1, g2, sc, B, bt, gt, w, run, i, j, mL, mR, g]`. -/
def l2wbvFillMainBody (pDiv pFill pPow pLoop pPrep : ℕ) : Stmt :=
  .set 14 (M (v 0 +' k 1)) ;; .set 14 (M (v 14 +' k 3)) ;;
  .call pDiv [v 14, k 2] 15 ;;
  .call pDiv [k 10107 *' v 15 +' k 999, k 1000] 16 ;;
  .set 17 (v 16 -' v 15) ;;
  .call pPrep [v 0, v 15, v 17, v 7, v 9, v 10, v 11, v 12, v 13] 18 ;;
  .set 19 (M (v 18 +' k 4) +' M (v 18 +' k 5) *' (v 16 +' k 2)) ;;
  .set 20 (k 4 *' v 16 +' v 15) ;;
  .call pFill [v 19, v 20, k 0] 21 ;;
  .set 21 (v 19 +' v 20) ;;
  .call pPow [v 16] 22 ;;
  .store (v 21) (v 21 +' k 1 +' v 22) ;;
  .call pLoop [v 0, v 15, v 17, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 18, v 19, v 21,
    v 22] 23 ;;
  .set 0 (v 21)

def l2wbvFillLib {ps : PlanStage} (Pr : L2WBVFillPrep ps) (Lf : L2WBVFillLeaf ps)
    (St : L2WBVFillStep ps) (base : ℕ) : Program :=
  [l2wbvFillMainBody (base+1) (base+2) (base+3) (base+4) (base+5+Pr.entry),l2wbvDivBody,fillBody,
    l2wbvPow12Body,
    l2wbvFillLoopBody (base+5+(Pr.lib (base+5)).length+Lf.entry)
      (base+5+(Pr.lib (base+5)).length+(Lf.lib (base+5+(Pr.lib (base+5)).length)).length+St.entry)] ++
    Pr.lib (base+5) ++ Lf.lib (base+5+(Pr.lib (base+5)).length) ++
    St.lib (base+5+(Pr.lib (base+5)).length+(Lf.lib (base+5+(Pr.lib (base+5)).length)).length)

theorem l2wbvFillLib_installed {ps : PlanStage} (Pr : L2WBVFillPrep ps) (Lf : L2WBVFillLeaf ps)
    (St : L2WBVFillStep ps) {P : Program} {base : ℕ} (h : Installed P base (l2wbvFillLib Pr Lf St base)) :
    P[base+0]? = some (l2wbvFillMainBody (base+1) (base+2) (base+3) (base+4) (base+5+Pr.entry)) ∧
    P[base+1]? = some l2wbvDivBody ∧ P[base+2]? = some fillBody ∧ P[base+3]? = some l2wbvPow12Body ∧
    P[base+4]? = some (l2wbvFillLoopBody (base+5+(Pr.lib (base+5)).length+Lf.entry)
      (base+5+(Pr.lib (base+5)).length+(Lf.lib (base+5+(Pr.lib (base+5)).length)).length+St.entry)) ∧
    Installed P (base+5) (Pr.lib (base+5)) ∧
    Installed P (base+5+(Pr.lib (base+5)).length) (Lf.lib (base+5+(Pr.lib (base+5)).length)) ∧
    Installed P (base+5+(Pr.lib (base+5)).length+(Lf.lib (base+5+(Pr.lib (base+5)).length)).length)
      (St.lib (base+5+(Pr.lib (base+5)).length+(Lf.lib (base+5+(Pr.lib (base+5)).length)).length)) := by
  set a := (Pr.lib (base+5)).length
  set b := (Lf.lib (base+5+a)).length
  refine ⟨by rw [h 0 (by simp [l2wbvFillLib])]; simp [l2wbvFillLib,a],
    by rw [h 1 (by simp [l2wbvFillLib])]; simp [l2wbvFillLib],
    by rw [h 2 (by simp [l2wbvFillLib])]; simp [l2wbvFillLib],
    by rw [h 3 (by simp [l2wbvFillLib])]; simp [l2wbvFillLib],
    by rw [h 4 (by simp [l2wbvFillLib])]; simp [l2wbvFillLib,a,b],?_,?_,?_⟩
  · intro i hi
    have := h (5+i) (by simp [l2wbvFillLib,a,b] at hi ⊢; omega)
    rw [show base+(5+i) = base+5+i by omega] at this
    rw [this,l2wbvFillLib,List.append_assoc,List.append_assoc,List.getElem?_append_right (by simp)]
    simp only [List.length_cons,List.length_nil]
    rw [show 5+i-(0+1+1+1+1+1) = i by omega,List.getElem?_append_left hi]
  · intro i hi
    have := h (5+a+i) (by simp [l2wbvFillLib,a,b] at hi ⊢; omega)
    rw [show base+(5+a+i) = base+5+a+i by omega] at this
    rw [this,l2wbvFillLib,List.append_assoc,List.append_assoc,List.getElem?_append_right (by simp; omega)]
    simp only [List.length_cons,List.length_nil]
    rw [List.getElem?_append_right (by simp [a]; omega)]
    rw [show 5+a+i-(0+1+1+1+1+1)-(Pr.lib (base+5)).length = i by simp only [a]; omega,
      List.getElem?_append_left hi]
  · intro i hi
    have := h (5+a+b+i) (by simp [l2wbvFillLib,a,b] at hi ⊢; omega)
    rw [show base+(5+a+b+i) = base+5+a+b+i by omega] at this
    rw [this,l2wbvFillLib,List.getElem?_append_right (by simp [a,b]; omega)]
    simp only [List.length_append,List.length_cons,List.length_nil]
    congr 1
    simp [a,b] <;> omega

theorem l2wbv_bern16 (W : ℕ) : 1+15*W ≤ 16^W := by
  induction W with
  | zero => simp
  | succ n ih => rw [pow_succ]; nlinarith [Nat.one_le_pow n 16 (by norm_num)]

set_option maxHeartbeats 16000000 in
/-- (glue F5) The raw fill from prep, leaf and step. -/
theorem frontierL2WBV_rawFill_of (ps : PlanStage) (hPr : Nonempty (L2WBVFillPrep ps))
    (hLf : Nonempty (L2WBVFillLeaf ps)) (hSt : Nonempty (L2WBVFillStep ps)) :
    Nonempty (L2WBVRawFill ps) := by
  obtain ⟨Pr⟩ := hPr
  obtain ⟨Lf⟩ := hLf
  obtain ⟨St⟩ := hSt
  obtain ⟨s1,k1,h1⟩ := Pr.scratch_poly
  obtain ⟨w1,l1,g1⟩ := Pr.word_poly
  obtain ⟨w2,l2,g2⟩ := Lf.word_poly
  obtain ⟨w3,l3,g3⟩ := St.word_poly
  obtain ⟨w0,l0,g0⟩ := frontierL2WBV_rawPoly_done
  refine ⟨{
    lib := l2wbvFillLib Pr Lf St
    entry := 0
    C := Pr.C+Lf.C+3*St.C+400
    depth := Pr.depth+Lf.depth+St.depth+2
    scratch := fun pars => Pr.scratch pars+2*polyBound w0 l0 pars
    scratch_poly := ?_
    word := fun pars => Pr.word pars+Lf.word pars+St.word pars+20000*polyBound w0 l0 pars+2
    word_poly := ?_
    spec := ?_ }⟩
  · refine ⟨s1+w0+1+1,k1+l0,fun pars => ?_⟩
    show Pr.scratch pars+2*polyBound w0 l0 pars ≤ _
    have a1 := polyBound_mono (show s1 ≤ s1+w0 by omega) (show k1 ≤ k1+l0 by omega) pars
    have a0 := polyBound_mono (show w0 ≤ s1+w0 by omega) (show l0 ≤ k1+l0 by omega) pars
    have e1 : polyBound (s1+w0+1) (k1+l0) pars = 2*polyBound (s1+w0) (k1+l0) pars := h2Q_polyBound_succ _ _ _
    have e2 : polyBound (s1+w0+1+1) (k1+l0) pars = 2*polyBound (s1+w0+1) (k1+l0) pars :=
      h2Q_polyBound_succ _ _ _
    have := h1 pars
    omega
  · refine ⟨w0+w1+w2+w3+16,l0+l1+l2+l3,fun pars => ?_⟩
    show Pr.word pars+Lf.word pars+St.word pars+20000*polyBound w0 l0 pars+2 ≤ _
    have a0 := polyBound_mono (show w0 ≤ w0+w1+w2+w3 by omega) (show l0 ≤ l0+l1+l2+l3 by omega) pars
    have a1 := polyBound_mono (show w1 ≤ w0+w1+w2+w3 by omega) (show l1 ≤ l0+l1+l2+l3 by omega) pars
    have a2 := polyBound_mono (show w2 ≤ w0+w1+w2+w3 by omega) (show l2 ≤ l0+l1+l2+l3 by omega) pars
    have a3 := polyBound_mono (show w3 ≤ w0+w1+w2+w3 by omega) (show l3 ≤ l0+l1+l2+l3 by omega) pars
    have e : polyBound (w0+w1+w2+w3+16) (l0+l1+l2+l3) pars = 2^16*polyBound (w0+w1+w2+w3) (l0+l1+l2+l3) pars := by
      unfold polyBound; rw [pow_add]; ring
    have := g1 pars; have := g2 pars; have := g3 pars
    have := h2Q_polyBound_pos (w0+w1+w2+w3) (l0+l1+l2+l3) pars
    rw [e]; omega
  intro base P hInst lim d x _ hp source plan gh mem live band G1 G2 SC top bt fb gt fg g w run i j mL mR
    hi hj hLaid hlay hG1 hG2 hSC htop hBT hfb hGT hfg hDep hSp hsw hWd
  beta_reduce at hSp hWd ⊢
  obtain ⟨hb0,hb1,hb2,hb3,hb4,hIPr,hILf,hISt⟩ := l2wbvFillLib_installed Pr Lf St hInst
  have hd : d < lim.depth := by omega
  have hW0 : 16^(mid x hp+outer x hp) ≤ polyBound w0 l0 (foldedScratchOracleTask.pars x) := g0 x hp
  have hWall : ((Pr.word (foldedScratchOracleTask.pars x)+Lf.word (foldedScratchOracleTask.pars x)+
      St.word (foldedScratchOracleTask.pars x)+20000*polyBound w0 l0 (foldedScratchOracleTask.pars x)+2 : ℕ) : ℤ)
      ≤ lim.word := hWd
  have hWPr : (Pr.word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word := le_trans (by push_cast; omega) hWall
  have hWLf : (Lf.word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word := le_trans (by push_cast; omega) hWall
  have hWSt : (St.word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word := le_trans (by push_cast; omega) hWall
  have hW16 : ((20000*16^(mid x hp+outer x hp) : ℕ) : ℤ) ≤ lim.word := le_trans (by
    exact_mod_cast (show 20000*16^(mid x hp+outer x hp) ≤ Pr.word (foldedScratchOracleTask.pars x)+
      Lf.word (foldedScratchOracleTask.pars x)+St.word (foldedScratchOracleTask.pars x)+
      20000*polyBound w0 l0 (foldedScratchOracleTask.pars x)+2 by omega)) hWall
  have hMW : mid x hp+outer x hp < 16^(mid x hp+outer x hp) := Nat.lt_pow_self (by norm_num)
  have h1216 : 12^(mid x hp+outer x hp) ≤ 16^(mid x hp+outer x hp) := Nat.pow_le_pow_left (by norm_num) _
  have hbern := l2wbv_bern16 (mid x hp+outer x hp)
  have hNpos : 0 < 12^(mid x hp+outer x hp) := by positivity
  have hRL1 : 2*(mid x hp+outer x hp)+1 ≤ l2wbvRootLine x hp := by
    unfold l2wbvRootLine; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hNRL : 12^(mid x hp+outer x hp)*(mid x hp+outer x hp+1) ≤ l2wbvRootLine x hp := by
    unfold l2wbvRootLine; exact Nat.mul_le_mul_left _ (by omega)
  have hloopT : l2wbvFillLoopTime (Lf.C*(mid x hp+outer x hp+1)) (St.C*(mid x hp+outer x hp+1))
      (12^(mid x hp+outer x hp)) ≤ (Lf.C+3*St.C+100)*l2wbvRootLine x hp+20 := by
    unfold l2wbvFillLoopTime
    have hX : 12^(mid x hp+outer x hp) ≤ 12^(mid x hp+outer x hp)*(mid x hp+outer x hp+1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    have e1 : 12^(mid x hp+outer x hp)*(Lf.C*(mid x hp+outer x hp+1)+3*(St.C*(mid x hp+outer x hp+1))+100) =
        Lf.C*(12^(mid x hp+outer x hp)*(mid x hp+outer x hp+1))+
          3*(St.C*(12^(mid x hp+outer x hp)*(mid x hp+outer x hp+1)))+100*12^(mid x hp+outer x hp) := by ring
    have e2 : (Lf.C+3*St.C+100)*(12^(mid x hp+outer x hp)*(mid x hp+outer x hp+1)) =
        Lf.C*(12^(mid x hp+outer x hp)*(mid x hp+outer x hp+1))+
          3*(St.C*(12^(mid x hp+outer x hp)*(mid x hp+outer x hp+1)))+
          100*(12^(mid x hp+outer x hp)*(mid x hp+outer x hp+1)) := by ring
    have := Nat.mul_le_mul_left (Lf.C+3*St.C+100) hNRL
    omega
  have hTX : (Pr.C+Lf.C+3*St.C+400)*l2wbvRootLine x hp =
      Pr.C*l2wbvRootLine x hp+(Lf.C+3*St.C+100)*l2wbvRootLine x hp+300*l2wbvRootLine x hp := by ring
  -- the header
  obtain ⟨hdr,v_hdr,l_hdr,v_sites,l_sites,hhdr⟩ := l2wbvFill_hdr hLaid
  refine IMeets.of_body hb0 ?_
  rw [hTX]
  generalize hA : Pr.C * l2wbvRootLine x hp = A
  generalize hB : (Lf.C+3*St.C+100) * l2wbvRootLine x hp = B at hloopT ⊢
  have hSdef : l2wbvStateSize x hp = 4*(mid x hp+outer x hp)+mid x hp := rfl
  unfold l2wbvFillMainBody
  refine IEnds.setToThen (hdr : ℤ) ⟨by lp_side [],by simp [Expr.val,Op.eval,frame,v_hdr]⟩
    (by simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame]; exact_mod_cast l_hdr)
    (by simp [Expr.cost,l2wbvDivTime]; omega) ?_
  refine IEnds.setToThen ((2*mid x hp : ℕ) : ℤ) ⟨by lp_side [setLocal],
      by simp [Expr.val,Op.eval,frame,setLocal]; rw [show ((hdr:ℤ)+3).toNat = hdr+3 by omega]; simpa using v_sites⟩
    (by simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,setLocal]; exact_mod_cast l_sites)
    (by simp [Expr.cost,l2wbvDivTime]; omega) ?_
  have hD1 := l2wbv_div_imeets (lim := lim) (P := P) (d := d+1) (μ := mem) (r := live) (a := 2*mid x hp)
    (dv := 2) hb1 (le_trans (by exact_mod_cast (show 2*mid x hp+2+1 ≤ 20000*16^(mid x hp+outer x hp) by omega)) hW16)
  rw [show 2*mid x hp/2 = mid x hp by omega] at hD1
  refine IEnds.callToThen hD1 ⟨?_,?_⟩ ?_ hd
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,l2wbvDivTime]; omega) ?_
  · intro y hy; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl <;> lp_side [setLocal]
  · simp [Expr.val,frame,setLocal]
  · intro y hy; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl <;> simp [OracleNativeExpressionReads]
  rintro _ μ' r' ⟨rfl,hμ,hr⟩
  rw [hμ,hr]
  have hD2 := l2wbv_div_imeets (lim := lim) (P := P) (d := d+1) (μ := mem) (r := live)
    (a := 10107*mid x hp+999) (dv := 1000) hb1
    (le_trans (by exact_mod_cast (show 10107*mid x hp+999+1000+1 ≤ 20000*16^(mid x hp+outer x hp) by omega)) hW16)
  rw [l2wbvFill_W] at hD2
  refine IEnds.callToThen hD2 ⟨?_,?_⟩ ?_ hd
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,l2wbvDivTime]; omega) ?_
  · intro y hy; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl
    · lp_side [setLocal]
    · lp_side [setLocal]
  · simp [Expr.val,Op.eval,frame,setLocal]
  · intro y hy; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl <;> simp [OracleNativeExpressionReads]
  rintro _ μ' r' ⟨rfl,hμ,hr⟩
  rw [hμ,hr]
  refine IEnds.setToThen (outer x hp : ℤ) ⟨by lp_side [setLocal],by simp [Expr.val,Op.eval,frame,setLocal]⟩
    (by simp [OracleNativeExpressionReads]) (by simp [Expr.cost,l2wbvDivTime]; omega) ?_
  -- the prep
  have hPrS := Pr.spec (base+5) P hIPr lim (d+1) x hp source plan gh mem live g w i j mL mR hLaid hlay hi hj
    (by omega) (by omega) hsw hWPr
  refine IEnds.callToThen hPrS ⟨?_,?_⟩ ?_ hd
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,l2wbvDivTime]; omega) ?_
  · intro y hy; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
  · simp [Expr.val,frame,setLocal]
  · intro y hy; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [OracleNativeExpressionReads]
  rintro _ μ1 live1 ⟨pr,fP,rfl,hgpr,hprf,hfPs,hL1,hK1,hPA⟩
  have hPA' := hPA
  obtain ⟨p2,pn,po,sv,rg,nR,hPS,hPSp,o1,o2,o3,o4,o5,o6,-⟩ := hPA'
  have v_rg : μ1 (pr+4) = (rg : ℤ) := by simpa using hPS 4 (by simp)
  have v_nR : μ1 (pr+5) = (nR : ℤ) := by simpa using hPS 5 (by simp)
  have l_rg : (pr : ℤ)+4 ∈ live1 := hPSp 4 (by norm_num) (by norm_num)
  have l_nR : (pr : ℤ)+5 ∈ live1 := hPSp 5 (by norm_num) (by norm_num)
  have hnr : (nR : ℤ)*((mid x hp : ℤ)+(outer x hp : ℤ)+2) = (fP : ℤ)-rg := by
    have : ((rg+nR*(mid x hp+outer x hp+2) : ℕ) : ℤ) = fP := by rw [o6]
    push_cast at this; linarith
  have hfPw : (fP : ℤ) ≤ lim.space := by exact_mod_cast (show fP ≤ lim.space by omega)
  have t4 : ((pr:ℤ)+4).toNat = pr+4 := by omega
  have t5 : ((pr:ℤ)+5).toNat = pr+5 := by omega
  refine IEnds.setToThen (fP : ℤ) ⟨by lp_side [setLocal,t4,t5,v_rg,v_nR],
      by simp [Expr.val,Op.eval,frame,setLocal,t4,t5,v_rg,v_nR]; linarith⟩
    (by simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,setLocal,l_rg,l_nR]) (by simp [Expr.cost,l2wbvDivTime]; omega) ?_
  -- the state
  have hSz : l2wbvStateSize x hp+1+12^(mid x hp+outer x hp) ≤ 2*polyBound w0 l0 (foldedScratchOracleTask.pars x) := by
    unfold l2wbvStateSize; omega
  have hSzW : l2wbvStateSize x hp < 16^(mid x hp+outer x hp) := by unfold l2wbvStateSize; omega
  refine IEnds.setToThen ((l2wbvStateSize x hp : ℕ) : ℤ) ⟨by lp_side [setLocal,l2wbvStateSize],
      by simp [Expr.val,Op.eval,frame,setLocal,l2wbvStateSize]⟩
    (by simp [OracleNativeExpressionReads]) (by simp [Expr.cost,l2wbvDivTime,fillTime]; omega) ?_
  have hF := fill_imeets (lim := lim) (P := P) (d := d+1) (μ := μ1) (r := live1) (x := 0) (dst := fP)
    (n := l2wbvStateSize x hp) hb2 hsw (by omega)
  refine IEnds.callToThen hF ⟨?_,?_⟩ ?_ hd
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,fillTime,l2wbvStateSize,l2wbvDivTime]
        omega) ?_
  · intro y hy; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl <;> lp_side [setLocal]
  · simp [Expr.val,frame,setLocal]
  · intro y hy; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl <;> simp [OracleNativeExpressionReads]
  rintro _ μ2 live2 ⟨hz2,hso2,hl2,hsp2⟩
  refine IEnds.setToThen ((fP+l2wbvStateSize x hp : ℕ) : ℤ) ⟨by lp_side [setLocal],
      by simp [Expr.val,Op.eval,frame,setLocal]⟩
    (by simp [OracleNativeExpressionReads]) (by simp [Expr.cost,l2wbvDivTime,fillTime]; omega) ?_
  obtain ⟨N,hNdef⟩ : ∃ N, N = 12^(mid x hp+outer x hp) := ⟨_,rfl⟩
  rw [← hNdef] at hSz h1216 hNpos hloopT
  have hPw := l2wbv_pow12_imeets (lim := lim) (P := P) (d := d+1) (μ := μ2) (r := live2)
    (e := mid x hp+outer x hp) hb3
    (le_trans (by exact_mod_cast (show 12^(mid x hp+outer x hp) ≤ 20000*16^(mid x hp+outer x hp) by omega)) hW16)
  rw [← hNdef] at hPw
  refine IEnds.callToThen hPw ⟨?_,?_⟩ ?_ hd
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,l2wbvDivTime,fillTime]
        omega) ?_
  · intro y hy; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl <;> trivial
  · simp [Expr.val,frame,setLocal]
  · intro y hy; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl <;> simp [OracleNativeExpressionReads]
  rintro _ μ' r' ⟨rfl,hm,hr⟩
  rw [hm,hr]
  refine IEnds.storeToThen (fP+l2wbvStateSize x hp)
      ((fP+l2wbvStateSize x hp+1+N : ℕ) : ℤ)
      ⟨⟨by lp_side [setLocal],by simp [Expr.val,frame,setLocal]⟩,
       ⟨by lp_side [setLocal],by simp [Expr.val,Op.eval,frame,setLocal]⟩,by omega⟩
    (by simp [OracleNativeExpressionReads]) (by simp [OracleNativeExpressionReads])
    (by simp [Expr.cost,l2wbvDivTime,fillTime]; omega) ?_
  -- the loop
  set S := l2wbvStateSize x hp with hS
  set μ3 := Function.update μ2 (fP+S) ((fP+S+1+N : ℕ) : ℤ) with hμ3
  have hK13 : ∀ z < fP, μ3 z = μ1 z := fun z hz => by
    rw [hμ3,Function.update_of_ne (by omega)]; exact hso2 z (Or.inl hz)
  have hK3 : ∀ z < g, μ3 z = mem z := fun z hz => by rw [hK13 z (by omega)]; exact hK1 z (Or.inl hz)
  have hl23 : live1 ⊆ insert ((fP+S : ℕ) : ℤ) live2 := hl2.trans (Set.subset_insert _ _)
  have hlive3 : live ⊆ insert ((fP+S : ℕ) : ℤ) live2 := hL1.trans hl23
  have hLaid3 := frontierL2Bd_laidTransport hLaid (fun z hz => hK3 z (by omega)) hlive3
  have hSC3 := l2wbvSorted_mono hSC (fun z hz => hK3 z (by omega)) hlive3
  have hG13 := l2wbvG1_mono hG1 (fun z hz => hK3 z (by omega)) hlive3
  have hG23 := l2wbvG2_mono hG2 (fun z hz => hK3 z (by omega)) hlive3
  have hBT3 := l2wbvBandTab_mono hBT (fun z hz => hK3 z (by omega)) hlive3
  have hGT3 := l2wbvGateTab_mono hGT (fun z hz => hK3 z (by omega)) hlive3
  have hPr3 := l2wbvPrep_mono hPA (fun z hz => hK13 z hz) hl23
  have hSt3 : L2WBVFillStateAt x hp (decide (w = 1)) mL mR 0 μ3 (insert ((fP+S : ℕ) : ℤ) live2) fP :=
    l2wbvState_zero (fun t ht => by rw [hμ3,Function.update_of_ne (by omega)]; exact hz2 t ht)
      (fun t h1 h2 => Set.mem_insert_of_mem _ (hsp2 t h1 h2))
  have hLp := l2wbvFillLoop_imeets Lf St (d := d+1) hb4 hILf hISt (band := band) (mL := mL) (mR := mR)
    (fb := fb) (fg := fg) (top := top) (g1 := G1) (g2 := G2) (sc := SC) (bt := bt) (gt := gt) (run := run)
    (tb := fP+S) (N := N)
    hLaid3 (by omega) hSC3 hG13 hG23 hBT3 hGT3 hPr3 hSt3 hi hj (by omega) (by omega) (by omega) le_rfl
    le_rfl (by omega) hNdef (by omega) (by omega) hsw hWLf hWSt
  refine IEnds.callToThen hLp ⟨?_,?_⟩ ?_ hd
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,l2wbvDivTime,fillTime]
        omega) ?_
  · intro y hy; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
  · simp [Expr.val,frame,setLocal]
  · intro y hy; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [OracleNativeExpressionReads]
  rintro _ μ4 live4 ⟨hl4,hfr4,hval4⟩
  refine IEnds.set trivial trivial (by simp [Expr.cost,l2wbvDivTime,fillTime]; omega) ?_
  dsimp only
  refine ⟨fP+S,fP+S+1+N,by simp [Expr.val,frame,setLocal],by omega,by omega,
    by omega,hlive3.trans hl4,fun z hz => ?_,by omega,?_,?_,fun c hc => (hval4 c (by omega)).2.1,?_⟩
  · have e1 : μ4 z = μ3 z := hfr4 z (by omega)
    rw [e1]
    rcases hz with hz|hz
    · exact hK3 z hz
    · rw [hμ3,Function.update_of_ne (by omega),hso2 z (Or.inr (by omega))]; exact hK1 z (Or.inr (by omega))
  · rw [hfr4 _ (Or.inr (Or.inl ⟨le_rfl,le_rfl⟩)),hμ3,Function.update_self]
  · intro t h0 h1
    obtain ⟨c,rfl⟩ := Int.eq_ofNat_of_zero_le h0
    rcases c with _|c
    · exact hl4 (by simp)
    · have hN' : (N:ℤ) = (12:ℤ)^(mid x hp+outer x hp) := by rw [hNdef]; push_cast; rfl
      have := (hval4 c (by push_cast at h1; omega)).1
      push_cast at this ⊢
      rw [show ((fP : ℤ)+(S : ℤ)+((c : ℤ)+1)) = (fP : ℤ)+(S : ℤ)+1+(c : ℤ) by ring]; exact this
  · intro bL bR hmL hmR a
    obtain ⟨hlt,he⟩ := l2wbvRawOf_rawIdx_done a
    rw [← hNdef] at hlt
    have hE := l2wbvFillRaw_eq_leafF_done x hp plan band (decide (w = 1)) run ⟨i,hi⟩ ⟨j,hj⟩ bL bR
      (l2wbvRawIdx a)
    rw [he] at hE
    rw [hE,(hval4 _ hlt).2.2 bL bR hmL hmR]
    by_cases hw : w = 1 <;> simp [hw]

end


theorem frontierL2WBV_rawFill_done : type_of% @frontierL2WBV_rawFill := fun ps =>
  frontierL2WBV_rawFill_of ps (frontierL2WBV_fillPrep ps) (frontierL2WBV_fillLeaf ps) (frontierL2WBV_fillStep ps)

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierL2WBV_rawFill_of
#print axioms APSPResearch.Frontier.frontierL2WBV_rawFill_done

end

/-! ### merged from `FrontierL2_Build_BKVecRawFillLeafB` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Raw fill leaf, block B: the regional crop test
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

/-- Inner loop body, `t = v35`: the site bit of the row decides whether the letter counts. -/
def lfBBody : Stmt :=
  .set 36 (M (v 32 +' v 35)) ;;
  .ite (v 36 =' k 1)
    (.set 37 (M (v 20 +' v 35)) ;; .set 38 (M (v 21 +' v 35)) ;;
     .ite (v 37 =' k 3) (.set 33 (v 33 +' k 1)) .skip ;;
     .ite (v 38 =' k 2) (.set 34 (v 34 +' k 1)) .skip)
    .skip

/-- One region row (`v31 = r`): the counts in `v33`, `v34`, then the cap tests clear `v30`. -/
def lfBRow : Stmt :=
  .set 32 (v 18 +' v 31 *' (v 13 +' k 2)) ;; .set 33 (k 0) ;; .set 34 (k 0) ;;
  Stmt.for 35 (v 13) lfBBody ;;
  .set 39 (M (v 32 +' v 13)) ;; .ite (v 39 <' v 33) (.set 30 (k 0)) .skip ;;
  .set 39 (M (v 32 +' v 13 +' k 1)) ;; .ite (v 39 <' v 34) (.set 30 (k 0)) .skip

def lfBBlock : Stmt := .set 30 (k 1) ;; Stmt.for 31 (v 19) lfBRow

def lfBCN (μ : ℕ → ℤ) (row sN j : ℕ) : ℤ :=
  ∑ t ∈ Finset.range j, if μ (row+t) = 1 ∧ μ (sN+t) = 3 then 1 else 0
def lfBCO (μ : ℕ → ℤ) (row sO j : ℕ) : ℤ :=
  ∑ t ∈ Finset.range j, if μ (row+t) = 1 ∧ μ (sO+t) = 2 then 1 else 0

theorem lfBCN_nonneg (μ : ℕ → ℤ) (row sN j : ℕ) : 0 ≤ lfBCN μ row sN j :=
  Finset.sum_nonneg fun t _ => by split <;> norm_num
theorem lfBCN_le (μ : ℕ → ℤ) (row sN j : ℕ) : lfBCN μ row sN j ≤ j := by
  unfold lfBCN
  calc _ ≤ ∑ t ∈ Finset.range j, (1 : ℤ) := Finset.sum_le_sum fun t _ => by split <;> norm_num
    _ = j := by simp
theorem lfBCO_nonneg (μ : ℕ → ℤ) (row sO j : ℕ) : 0 ≤ lfBCO μ row sO j :=
  Finset.sum_nonneg fun t _ => by split <;> norm_num
theorem lfBCO_le (μ : ℕ → ℤ) (row sO j : ℕ) : lfBCO μ row sO j ≤ j := by
  unfold lfBCO
  calc _ ≤ ∑ t ∈ Finset.range j, (1 : ℤ) := Finset.sum_le_sum fun t _ => by split <;> norm_num
    _ = j := by simp

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem lfBBody_iends {σ : State} {r : Set ℤ} {W row sN sO j : ℕ}
    (l32 : σ.loc 32 = row) (l20 : σ.loc 20 = sN) (l21 : σ.loc 21 = sO)
    (l35 : σ.loc 35 = j) (hj : j < W)
    (hlR : (row+j : ℤ) ∈ r) (hlN : (sN+j : ℤ) ∈ r) (hlO : (sO+j : ℤ) ∈ r)
    (hsR : row+j < lim.space) (hsN : sN+j < lim.space) (hsO : sO+j < lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hjW : (W : ℤ) ≤ lim.word) (hw64 : 64 ≤ lim.word)
    {cn co : ℤ} (hcn : cn = lfBCN σ.mem row sN j) (hco : co = lfBCO σ.mem row sO j)
    (l33 : σ.loc 33 = cn) (l34 : σ.loc 34 = co) :
    IEnds lim P d lfBBody σ r 80 fun σ' r' =>
      σ'.mem = σ.mem ∧ r' = r ∧ σ'.loc 35 = j ∧ σ'.loc 33 = lfBCN σ.mem row sN (j+1) ∧
      σ'.loc 34 = lfBCO σ.mem row sO (j+1) ∧ ∀ y, (y < 33 ∨ 39 ≤ y) → σ'.loc y = σ.loc y := by
  obtain ⟨hn0, hn1⟩ : 0 ≤ cn ∧ cn ≤ j := ⟨hcn ▸ lfBCN_nonneg _ _ _ _, hcn ▸ lfBCN_le _ _ _ _⟩
  obtain ⟨ho0, ho1⟩ : 0 ≤ co ∧ co ≤ j := ⟨hco ▸ lfBCO_nonneg _ _ _ _, hco ▸ lfBCO_le _ _ _ _⟩
  have hj1 : (j : ℤ)+1 ≤ lim.word := by
    have : (j : ℤ) + 1 ≤ W := by exact_mod_cast hj
    linarith
  have hj0 : (0 : ℤ) ≤ j := by positivity
  refine IEnds.loadSum (x := 36) (a := 32) (b := 35) (row+j) (by rw [l32,l35]; push_cast; ring)
    hsR hsw hlR (by norm_num) ?_
  generalize hs : σ.mem (row+j) = s
  have sN' : lfBCN σ.mem row sN (j+1) =
      cn + (if s = 1 then (if σ.mem (sN+j) = 3 then 1 else 0) else 0) := by
    rw [hcn]; unfold lfBCN; rw [Finset.sum_range_succ, hs]
    by_cases h1 : s = 1 <;> by_cases h2 : σ.mem (sN+j) = 3 <;> simp [h1, h2]
  have sO' : lfBCO σ.mem row sO (j+1) =
      co + (if s = 1 then (if σ.mem (sO+j) = 2 then 1 else 0) else 0) := by
    rw [hco]; unfold lfBCO; rw [Finset.sum_range_succ, hs]
    by_cases h1 : s = 1 <;> by_cases h2 : σ.mem (sO+j) = 2 <;> simp [h1, h2]
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]; omega) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
    (by simp [Cond.cost])
  · intro hc
    have hs1 : s = 1 := by simpa [Cond.Holds, Expr.val] using hc
    subst hs1
    refine IEnds.loadSum (x := 37) (a := 20) (b := 35) (sN+j) (by simp [Function.update_apply, l20, l35] <;> (push_cast; ring))
      hsN hsw hlN (by norm_num) ?_
    refine IEnds.loadSum (x := 38) (a := 21) (b := 35) (sO+j) (by simp [Function.update_apply, l21, l35] <;> (push_cast; ring))
      hsO hsw hlO (by norm_num) ?_
    generalize ha : σ.mem (sN+j) = a at sN' ⊢
    generalize hb : σ.mem (sO+j) = b at sO' ⊢
    refine IEnds.seq 20 (IEnds.condIncr (c := 37) (x := 33) (K := 3) (a := a) (n := cn)
      (by simp) (by simp [Function.update_apply, l33]) (by linarith) hn0 (by push_cast; linarith) (by linarith) (by linarith)
      (T := 20)) ?_ (by norm_num)
    rintro σ3 r3 ⟨hm3, hr3, h33, hfr⟩
    subst hr3
    have h34 : σ3.loc 34 = co := by rw [hfr 34 (by omega)]; simp [l34]
    have h38 : σ3.loc 38 = b := by rw [hfr 38 (by omega)]; simp
    have hc3 : σ3.loc 33 = cn + (if a = 3 then 1 else 0) := h33
    refine (IEnds.condIncr (c := 38) (x := 34) (K := 2) (a := b) (n := co) (T := 20)
      h38 h34 (by linarith) ho0 (by push_cast; linarith) (by linarith) (by norm_num)).mono (by simp) ?_
    rintro σ4 r4 ⟨hm4, hr4, h34', hfr4⟩
    refine ⟨by rw [hm4, hm3], hr4, ?_, ?_, ?_, ?_⟩
    · rw [hfr4 35 (by omega), hfr 35 (by omega)]; simp [l35]
    · rw [hfr4 33 (by omega), h33, sN']; simp
    · rw [h34', sO']; simp
    · intro y hy
      rw [hfr4 y (by omega), hfr y (by omega)]
      simp [Function.update_apply]; omega
  · intro hc
    have hs1 : s ≠ 1 := fun h => hc (by simp [Cond.Holds, Expr.val, h])
    refine IEnds.skip ⟨rfl, rfl, by simp [l35], ?_, ?_, fun y hy => by simp [Function.update_apply]; omega⟩
    · simp [sN', hs1, l33]
    · simp [sO', hs1, l34]

theorem lfBRow_iends {σ : State} {r : Set ℤ} {W rg sN sO r0 nR : ℕ}
    (l13 : σ.loc 13 = W) (l18 : σ.loc 18 = rg) (l20 : σ.loc 20 = sN) (l21 : σ.loc 21 = sO)
    (l31 : σ.loc 31 = r0) (hr0 : r0 < nR)
    (hlR : ∀ t < W+2, ((rg+r0*(W+2)+t : ℕ) : ℤ) ∈ r)
    (hsR : rg+r0*(W+2)+(W+2) ≤ lim.space)
    (hlN : ∀ t < W, (sN+t : ℤ) ∈ r) (hlO : ∀ t < W, (sO+t : ℤ) ∈ r)
    (hsN : ∀ t < W, sN+t < lim.space) (hsO : ∀ t < W, sO+t < lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw64 : 64 ≤ lim.word) :
    IEnds lim P d lfBRow σ r (100*W+200) fun σ' r' =>
      σ'.mem = σ.mem ∧ r' = r ∧
      σ'.loc 30 = (if lfBCN σ.mem (rg+r0*(W+2)) sN W ≤ σ.mem (rg+r0*(W+2)+W) ∧
          lfBCO σ.mem (rg+r0*(W+2)) sO W ≤ σ.mem (rg+r0*(W+2)+W+1) then σ.loc 30 else 0) ∧
      σ'.loc 31 = r0 ∧ ∀ y, (y < 30 ∨ 40 ≤ y) → σ'.loc y = σ.loc y := by
  have hW2 : ((W : ℤ)+2) ≤ lim.word := by
    have : W+2 ≤ lim.space := by omega
    have : ((W+2 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast this
    push_cast at this; linarith
  have hWw : (W : ℤ) ≤ lim.word := by linarith
  obtain ⟨row, hrow⟩ : ∃ row, row = rg+r0*(W+2) := ⟨_, rfl⟩
  have hrowle : row+(W+2) ≤ lim.space := by rw [hrow]; exact hsR
  have hrowZ : (row : ℤ) = σ.loc 18 + σ.loc 31 * (σ.loc 13 + 2) := by
    rw [l18, l31, l13, hrow]; push_cast; ring
  have hmul : (r0 : ℤ) * ((W : ℤ)+2) ≤ row := by
    rw [hrow]; push_cast; have : (0:ℤ) ≤ rg := by positivity
    linarith
  have hrowW : (row : ℤ) ≤ lim.word := by
    have : (row : ℤ) ≤ lim.space := by exact_mod_cast (by omega : row ≤ lim.space)
    linarith
  have hr0w : (0:ℤ) ≤ r0 * (W+2) := by positivity
  unfold lfBRow
  rw [← hrow] at hlR ⊢
  refine IEnds.setAtThen' (row : ℤ) ?_ (by simp [Expr.val, Op.eval, l18, l31, l13] <;> (rw [hrow]; push_cast; ring))
    (reads_reg rfl) (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, l18, l31, l13, abs_le, true_and]
    and_intros <;> push_cast <;> nlinarith
  refine IEnds.setAtThen' 0 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  refine IEnds.setAtThen' 0 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  obtain ⟨S0, hS0⟩ : ∃ S0, S0 = Function.update (Function.update (Function.update σ.loc 32 (row : ℤ)) 33 0) 34 0 :=
    ⟨_, rfl⟩
  rw [← hS0]
  have s32 : S0 32 = row := by rw [hS0]; simp
  have s33 : S0 33 = 0 := by rw [hS0]; simp
  have s34 : S0 34 = 0 := by rw [hS0]; simp
  have sfr : ∀ y, (y < 32 ∨ 35 ≤ y) → S0 y = σ.loc y := by
    intro y hy; rw [hS0]; simp only [Function.update_apply]; split_ifs <;> first | omega | rfl
  refine IEnds.seq (W*(1+80+7)+6) (IEnds.readLoop (lim := lim) (P := P) (d := d)
    (σ := ⟨S0, σ.mem⟩) (r := r) (i := 35) (kr := 13) (body := lfBBody) (n := W) (Tb := 80)
    (T := W*(1+80+7)+6)
    (fun j L => L 33 = lfBCN σ.mem row sN j ∧ L 34 = lfBCO σ.mem row sO j ∧
      ∀ y, (y < 33 ∨ 39 ≤ y) → L y = S0 y)
    (by norm_num) ?_ ?_ ?_ (by omega) ?_ le_rfl) ?_ (by simp [Expr.cost]; omega)
  · rintro j L v ⟨h1, h2, h4⟩
    refine ⟨by simpa using h1, by simpa using h2, fun y hy => ?_⟩
    simp only [Function.update_apply]
    split_ifs with h
    · omega
    · exact h4 y hy
  · rintro j L ⟨-, -, h4⟩
    rw [h4 13 (by omega), sfr 13 (by omega), l13]
  · refine ⟨by simp [lfBCN, s33], by simp [lfBCO, s34], fun y hy => rfl⟩
  · intro j hj σ' hm hj35 ⟨h1, h2, h4⟩
    have e32 : σ'.loc 32 = row := by rw [h4 32 (by omega), s32]
    have e20 : σ'.loc 20 = sN := by rw [h4 20 (by omega), sfr 20 (by omega), l20]
    have e21 : σ'.loc 21 = sO := by rw [h4 21 (by omega), sfr 21 (by omega), l21]
    have hm' : σ'.mem = σ.mem := hm
    have := lfBBody_iends (P := P) (d := d) (σ := σ') (r := r) (W := W) (row := row) (sN := sN) (sO := sO)
      (j := j) e32 e20 e21 hj35 hj
      (by have := hlR j (by omega); simpa using this) (hlN j hj) (hlO j hj)
      (by omega) (hsN j hj) (hsO j hj) hsw hWw hw64
      (cn := σ'.loc 33) (co := σ'.loc 34) (by rw [h1, hm']) (by rw [h2, hm']) rfl rfl
    refine this.mono (by omega) ?_
    rintro σ'' r'' ⟨hm'', hr'', hj'', h1', h2', hfr'⟩
    refine ⟨by rw [hm'', hm'], hr'', hj'', by rw [h1', hm'], by rw [h2', hm'], fun y hy => ?_⟩
    rw [hfr' y hy, h4 y hy]
  rintro σ2 r2 ⟨hm2, hr2, hi2, h33, h34, hfr2⟩
  subst hr2
  have hm2' : σ2.mem = σ.mem := hm2
  have f13 : σ2.loc 13 = W := by rw [hfr2 13 (by omega), sfr 13 (by omega), l13]
  have f32 : σ2.loc 32 = row := by rw [hfr2 32 (by omega), s32]
  have hsW : row+W < lim.space := by omega
  have hsW1 : row+W+1 < lim.space := by omega
  refine IEnds.loadSum (x := 39) (a := 32) (b := 13) (row+W) (by rw [f32, f13]; push_cast; ring) hsW hsw
    (by simpa using hlR W (by omega)) (by simp [Expr.cost]; omega) ?_
  refine IEnds.seq 20 (IEnds.condLtZero (c := 39) (e := 33) (x := 30) (a := σ.mem (row+W))
    (b := lfBCN σ.mem row sN W) (n := σ.loc 30) (by simp [hm2']) (by simp [Function.update_apply, h33])
    (by simp [Function.update_apply, hfr2 30 (by omega), sfr 30 (by omega)]) (T := 20) (by norm_num)
    (by omega)) ?_ (by simp [Expr.cost]; omega)
  rintro σ3 r3 ⟨hm3, hr3, h30, hfr3⟩
  subst hr3
  have g32 : σ3.loc 32 = row := by
    rw [hfr3 32 (by omega)]; simp [Function.update_apply, f32]
  have g13 : σ3.loc 13 = W := by
    rw [hfr3 13 (by omega)]; simp [Function.update_apply, f13]
  have g34 : σ3.loc 34 = lfBCO σ.mem row sO W := by
    rw [hfr3 34 (by omega)]; simp [Function.update_apply, h34]
  have hm3' : σ3.mem = σ.mem := by rw [hm3]; simpa using hm2'
  have g31 : σ3.loc 31 = r0 := by
    rw [hfr3 31 (by omega)]; simp [Function.update_apply, hfr2 31 (by omega), sfr 31 (by omega), l31]
  refine IEnds.loadSum1 (x := 39) (a := 32) (b := 13) (row+W+1) (by rw [g32, g13]; push_cast; ring) hsW1 hsw
    (by have := hlR (W+1) (by omega)
        rw [show ((row+(W+1) : ℕ) : ℤ) = (row : ℤ)+W+1 by push_cast; ring] at this
        exact this) (by omega) (by simp [Expr.cost]; omega) ?_
  refine (IEnds.condLtZero (c := 39) (e := 34) (x := 30) (a := σ.mem (row+W+1))
    (b := lfBCO σ.mem row sO W) (n := σ3.loc 30) (by simp [hm3']) (by simp [Function.update_apply, g34])
    (by simp [Function.update_apply]) (T := 20) (by norm_num) (by omega)).mono (by simp [Expr.cost]; omega) ?_
  rintro σ4 r4 ⟨hm4, hr4, h30', hfr4⟩
  refine ⟨by rw [hm4]; simpa [hm3'] using rfl, hr4, ?_, ?_, ?_⟩
  · rw [h30', h30]
    by_cases h1 : lfBCN σ.mem row sN W ≤ σ.mem (row+W) <;>
      by_cases h2 : lfBCO σ.mem row sO W ≤ σ.mem (row+W+1) <;> simp [h1, h2, not_lt.mpr] <;> omega
  · rw [hfr4 31 (by omega)]
    simp [Function.update_apply, g31]
  · intro y hy
    rw [hfr4 y (by omega)]
    show Function.update σ3.loc 39 _ y = _
    rw [Function.update_of_ne (by omega), hfr3 y (by omega)]
    show Function.update σ2.loc 39 _ y = _
    rw [Function.update_of_ne (by omega), hfr2 y (by omega), sfr y (by omega)]


/-- Every region row below `j` passes both caps. -/
def lfBOk (μ : ℕ → ℤ) (rg W sN sO j : ℕ) : Prop :=
  ∀ r' < j, lfBCN μ (rg+r'*(W+2)) sN W ≤ μ (rg+r'*(W+2)+W) ∧
    lfBCO μ (rg+r'*(W+2)) sO W ≤ μ (rg+r'*(W+2)+W+1)

instance (μ : ℕ → ℤ) (rg W sN sO j : ℕ) : Decidable (lfBOk μ rg W sN sO j) := by
  unfold lfBOk; infer_instance

theorem lfBBlock_iends {σ : State} {r : Set ℤ} {W rg sN sO nR : ℕ}
    (l13 : σ.loc 13 = W) (l18 : σ.loc 18 = rg) (l19 : σ.loc 19 = nR)
    (l20 : σ.loc 20 = sN) (l21 : σ.loc 21 = sO)
    (hlR : ∀ z, rg ≤ z → z < rg+nR*(W+2) → (z : ℤ) ∈ r)
    (hsR : rg+nR*(W+2) ≤ lim.space)
    (hlN : ∀ t < W, (sN+t : ℤ) ∈ r) (hlO : ∀ t < W, (sO+t : ℤ) ∈ r)
    (hsN : ∀ t < W, sN+t < lim.space) (hsO : ∀ t < W, sO+t < lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw64 : 64 ≤ lim.word) :
    IEnds lim P d lfBBlock σ r (nR*(100*W+208)+20) fun σ' r' =>
      σ'.mem = σ.mem ∧ r' = r ∧
      σ'.loc 30 = (if lfBOk σ.mem rg W sN sO nR then 1 else 0) ∧
      ∀ y, (y < 30 ∨ 40 ≤ y) → σ'.loc y = σ.loc y := by
  have hnR : (nR : ℤ) ≤ lim.word := by
    have : (nR : ℤ) ≤ lim.space := by
      have : nR ≤ rg+nR*(W+2) := by nlinarith
      exact_mod_cast (by omega : nR ≤ lim.space)
    linarith
  unfold lfBBlock
  refine IEnds.setAtThen' 1 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  have key := IEnds.readLoop (lim := lim) (P := P) (d := d)
    (σ := ⟨Function.update σ.loc 30 1, σ.mem⟩) (r := r) (i := 31) (kr := 19) (body := lfBRow)
    (n := nR) (Tb := 100*W+200) (T := nR*(1+(100*W+200)+7)+6)
    (fun j L => L 30 = (if lfBOk σ.mem rg W sN sO j then 1 else 0) ∧
      ∀ y, (y < 30 ∨ 40 ≤ y) → L y = σ.loc y)
    (by norm_num) ?_ ?_ ?_ hnR ?_ le_rfl
  · refine key.mono (by simp [Expr.cost]; nlinarith) ?_
    rintro σ' r' ⟨hm, hr, hi, h30, hfr⟩
    exact ⟨hm, hr, h30, hfr⟩
  · rintro j L v ⟨h1, h4⟩
    refine ⟨by simpa using h1, fun y hy => ?_⟩
    simp only [Function.update_apply]
    split_ifs with h
    · omega
    · exact h4 y hy
  · rintro j L ⟨-, h4⟩
    rw [h4 19 (by omega), l19]
  · refine ⟨by simp [lfBOk], fun y hy => ?_⟩
    simp only [Function.update_apply]
    split_ifs <;> first | omega | rfl
  · intro j hj σ' hm hj31 ⟨h1, h4⟩
    have hm' : σ'.mem = σ.mem := hm
    have e13 : σ'.loc 13 = W := by rw [h4 13 (by omega), l13]
    have e18 : σ'.loc 18 = rg := by rw [h4 18 (by omega), l18]
    have e20 : σ'.loc 20 = sN := by rw [h4 20 (by omega), l20]
    have e21 : σ'.loc 21 = sO := by rw [h4 21 (by omega), l21]
    have hrow : ∀ t < W+2, rg+j*(W+2)+t < rg+nR*(W+2) := by
      intro t ht
      have : (j+1)*(W+2) ≤ nR*(W+2) := Nat.mul_le_mul_right _ hj
      have : (j+1)*(W+2) = j*(W+2)+(W+2) := by ring
      omega
    have := lfBRow_iends (P := P) (d := d) (σ := σ') (r := r) (W := W) (rg := rg) (sN := sN) (sO := sO)
      (r0 := j) (nR := nR) e13 e18 e20 e21 hj31 hj
      (fun t ht => by
        have := hlR (rg+j*(W+2)+t) (by omega) (hrow t ht)
        simpa using this)
      (by have := hrow (W+1) (by omega); omega) hlN hlO hsN hsO hsw hw64
    refine this.mono (by omega) ?_
    rintro σ'' r'' ⟨hm'', hr'', h30, h31, hfr'⟩
    refine ⟨by rw [hm'', hm'], hr'', h31, ?_, fun y hy => ?_⟩
    · rw [h30, hm', h1]
      have : lfBOk σ.mem rg W sN sO (j+1) ↔ lfBOk σ.mem rg W sN sO j ∧
          (lfBCN σ.mem (rg+j*(W+2)) sN W ≤ σ.mem (rg+j*(W+2)+W) ∧
           lfBCO σ.mem (rg+j*(W+2)) sO W ≤ σ.mem (rg+j*(W+2)+W+1)) := by
        unfold lfBOk
        constructor
        · intro h; exact ⟨fun r' hr' => h r' (by omega), h j (by omega)⟩
        · rintro ⟨h1, h2⟩ r' hr'
          rcases Nat.lt_succ_iff_lt_or_eq.mp hr' with h | rfl
          · exact h1 r' h
          · exact h2
      by_cases hA : lfBOk σ.mem rg W sN sO j <;> by_cases hB : lfBCN σ.mem (rg+j*(W+2)) sN W ≤ σ.mem (rg+j*(W+2)+W) ∧
           lfBCO σ.mem (rg+j*(W+2)) sO W ≤ σ.mem (rg+j*(W+2)+W+1) <;>
        simp [hA, hB, this]
    · rw [hfr' y hy, h4 y hy]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawFillLeafC` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Raw fill leaf, block C: the run test
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

/-- `v41 := (side ? nr-orr : orr-nr)`, `v40 := v41+W`, clear `v30` unless `v40 = run`. -/
def lfCBlock : Stmt :=
  .ite (v 7 =' k 1) (.set 41 (v 23 -' v 24)) (.set 41 (v 24 -' v 23)) ;;
  .set 40 (v 41 +' v 13) ;;
  .ite (v 40 =' v 8) .skip (.set 30 (k 0))

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem lfCBlock_iends {σ : State} {r : Set ℤ} {W : ℕ} {nr orr : ℤ} {w run : ℤ}
    (l7 : σ.loc 7 = w) (l8 : σ.loc 8 = run) (l13 : σ.loc 13 = W)
    (l23 : σ.loc 23 = nr) (l24 : σ.loc 24 = orr)
    (hn0 : 0 ≤ nr) (hn1 : nr ≤ W) (ho0 : 0 ≤ orr) (ho1 : orr ≤ W)
    (hWw : (W : ℤ) ≤ lim.word) (h2W : 2*(W : ℤ) ≤ lim.word) (hw64 : 64 ≤ lim.word) :
    IEnds lim P d lfCBlock σ r 60 fun σ' r' =>
      σ'.mem = σ.mem ∧ r' = r ∧
      σ'.loc 30 = (if (if w = 1 then nr-orr else orr-nr)+W = run then σ.loc 30 else 0) ∧
      ∀ y, (y < 30 ∨ 42 ≤ y) → σ'.loc y = σ.loc y := by
  unfold lfCBlock
  have hd : ∀ z : ℤ, z = nr-orr ∨ z = orr-nr → -(W:ℤ) ≤ z ∧ z ≤ W := by
    rintro z (rfl | rfl) <;> constructor <;> linarith
  refine IEnds.seq 30 (Q₁ := fun σ' r' => σ'.mem = σ.mem ∧ r' = r ∧
      σ'.loc 41 = (if w = 1 then nr-orr else orr-nr) ∧ ∀ y, y ≠ 41 → σ'.loc y = σ.loc y) ?_ ?_ (by norm_num)
  · refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]; omega) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
      (by simp [Cond.cost])
    · intro hh
      have : w = 1 := by simpa [Cond.Holds, Expr.val, l7] using hh
      refine IEnds.set (by
        simp only [Expr.Safe, Expr.val, Op.eval, l23, l24, abs_le, true_and]
        and_intros <;> linarith) (reads_reg rfl) (by simp [Expr.cost]) ?_
      refine ⟨rfl, rfl, by simp [Expr.val, Op.eval, l23, l24, this], fun y hy => by simp [Function.update_apply, hy]⟩
    · intro hh
      have : w ≠ 1 := fun h => hh (by simp [Cond.Holds, Expr.val, l7, h])
      refine IEnds.set (by
        simp only [Expr.Safe, Expr.val, Op.eval, l23, l24, abs_le, true_and]
        and_intros <;> linarith) (reads_reg rfl) (by simp [Expr.cost]) ?_
      refine ⟨rfl, rfl, by simp [Expr.val, Op.eval, l23, l24, this], fun y hy => by simp [Function.update_apply, hy]⟩
  · rintro σ1 r1 ⟨hm1, hr1, h41, hfr1⟩
    subst r1
    have h13 : σ1.loc 13 = W := by rw [hfr1 13 (by omega), l13]
    have h8 : σ1.loc 8 = run := by rw [hfr1 8 (by omega), l8]
    have h30 : σ1.loc 30 = σ.loc 30 := hfr1 30 (by omega)
    obtain ⟨hz1, hz2⟩ := hd (if w = 1 then nr-orr else orr-nr) (by split <;> simp)
    refine IEnds.setAtThen' ((if w = 1 then nr-orr else orr-nr)+W) ?_ (by simp [Expr.val, Op.eval, h41, h13])
      (reads_reg rfl) (by simp [Expr.cost]) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, h41, h13, abs_le, true_and]
      and_intros <;> linarith
    refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
      (by simp [Cond.cost])
    · intro hh
      have : (if w = 1 then nr-orr else orr-nr)+W = run := by
        simpa [Cond.Holds, Expr.val, h8, Function.update_apply] using hh
      refine IEnds.skip ⟨by simpa using hm1, rfl, by simp [this, h30], fun y hy => ?_⟩
      show Function.update σ1.loc 40 _ y = _
      rw [Function.update_of_ne (by omega), hfr1 y (by omega)]
    · intro hh
      have : ¬ ((if w = 1 then nr-orr else orr-nr)+W = run) := fun h =>
        hh (by simpa [Cond.Holds, Expr.val, h8, Function.update_apply] using h)
      refine IEnds.set (by simp [Expr.Safe]; omega) (reads_reg rfl) (by simp [Expr.cost]) ?_
      refine ⟨by simpa using hm1, rfl, by simp [this], fun y hy => ?_⟩
      show Function.update (Function.update σ1.loc 40 _) 30 _ y = _
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hfr1 y (by omega)]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawFillLeafDMath` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Raw fill leaf, block D (math): the partition point of a sorted table
-/

namespace APSPResearch
namespace Frontier

/-- The partition point of a strictly increasing table. -/
theorem lfD_partition (s : ℕ → ℤ) (B : ℕ) (hmono : ∀ i j, i < j → j < B → s i < s j) (mask : ℤ) :
    ∃ cnt ≤ B, (∀ j < cnt, s j ≤ mask) ∧ ∀ j, cnt ≤ j → j < B → mask < s j := by
  classical
  by_cases h : ∃ j < B, mask < s j
  · refine ⟨Nat.find h, (Nat.find_spec h).1.le, fun j hj => ?_, fun j hj hjB => ?_⟩
    · have := Nat.find_min h hj
      push_neg at this
      exact this (by have := (Nat.find_spec h).1; omega)
    · rcases hj.eq_or_lt with e | lt
      · rw [← e]; exact (Nat.find_spec h).2
      · exact lt_trans (Nat.find_spec h).2 (hmono _ _ lt hjB)
  · push_neg at h
    exact ⟨B, le_rfl, fun j hj => h j hj, fun j hj hjB => by omega⟩

/-- One step of the descent. -/
theorem lfD_step (s : ℕ → ℤ) (B cnt pos t : ℕ) (mask : ℤ) (hcnt : cnt ≤ B)
    (hlow : ∀ j < cnt, s j ≤ mask) (hhigh : ∀ j, cnt ≤ j → j < B → mask < s j)
    (hpos : pos ≤ cnt) (hcl : cnt < pos+2^(t+1)) :
    (if pos+2^t < B+1 ∧ s (pos+2^t-1) < mask+1 then pos+2^t else pos) ≤ cnt ∧
    cnt < (if pos+2^t < B+1 ∧ s (pos+2^t-1) < mask+1 then pos+2^t else pos)+2^t := by
  have h2 : 2^(t+1) = 2^t+2^t := by ring
  have hp : 0 < 2^t := by positivity
  split_ifs with h
  · obtain ⟨h1, h2'⟩ := h
    refine ⟨?_, by omega⟩
    by_contra hc
    have := hhigh (pos+2^t-1) (by omega) (by omega)
    linarith
  · refine ⟨hpos, ?_⟩
    rw [not_and_or] at h
    rcases h with h | h
    · omega
    · by_cases hc : cnt ≤ pos+2^t-1
      · omega
      · have := hlow (pos+2^t-1) (by omega)
        exact absurd (by linarith : s (pos+2^t-1) < mask+1) h

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawFillLeafD` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Raw fill leaf, block D: binary descent for the rank of the private mask
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

/-- Descent over `t = W-u`, registers `3 = sc`, `4 = B`, `13 = W`, `14 = p2`, `25 = mask`,
`42 = pos`. -/
def lfDBody : Stmt :=
  .set 44 (v 13 -' v 43) ;; .set 46 (M (v 14 +' v 44)) ;; .set 45 (v 42 +' v 46) ;;
  .ite (v 45 <' (v 4 +' k 1))
    (.set 46 (M (v 3 +' v 45 -' k 1)) ;;
     .ite (v 46 <' (v 25 +' k 1)) (.set 42 (v 45)) .skip)
    .skip

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem lfDBody_iends {σ : State} {r : Set ℤ} {W sc B p2 pos u : ℕ} {mask : ℤ}
    (l3 : σ.loc 3 = sc) (l4 : σ.loc 4 = B) (l13 : σ.loc 13 = W) (l14 : σ.loc 14 = p2)
    (l25 : σ.loc 25 = mask) (l42 : σ.loc 42 = pos) (l43 : σ.loc 43 = u) (hu : u < W+1)
    (hP2 : σ.mem (p2+(W-u)) = ((2^(W-u) : ℕ) : ℤ))
    (hlP : ((p2+(W-u) : ℕ) : ℤ) ∈ r) (hsP : p2+(W-u) < lim.space)
    (hlS : ∀ j < B, ((sc+j : ℕ) : ℤ) ∈ r) (hsS : sc+B ≤ lim.space)
    (hpos : pos + 2^(W-u) ≤ 2^(W+2))
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw64 : 64 ≤ lim.word)
    (hbig : ((2^(W+2) : ℕ) : ℤ) ≤ lim.word) (hmask : mask + 1 ≤ lim.word) (hmask0 : 0 ≤ mask)
    (hBw : (B : ℤ) + 1 ≤ lim.word) :
    IEnds lim P d lfDBody σ r 100 fun σ' r' =>
      σ'.mem = σ.mem ∧ r' = r ∧
      σ'.loc 42 = ((if pos+2^(W-u) < B+1 ∧ σ.mem (sc+(pos+2^(W-u)-1)) < mask+1
        then pos+2^(W-u) else pos : ℕ) : ℤ) ∧ σ'.loc 43 = u ∧
      ∀ y, (y < 42 ∨ 47 ≤ y) → σ'.loc y = σ.loc y := by
  have hWu : (((W-u : ℕ)) : ℤ) = (W : ℤ) - u := by push_cast [Nat.cast_sub (by omega : u ≤ W)]; ring
  have hp2pos : (0:ℤ) < ((2^(W-u) : ℕ) : ℤ) := by positivity
  have hp2pos' : (0:ℤ) < 2^(W-u) := by positivity
  have hpos0 : (0:ℤ) ≤ pos := by positivity
  have hbig' : ((pos+2^(W-u) : ℕ) : ℤ) ≤ lim.word := by
    have : ((pos+2^(W-u) : ℕ) : ℤ) ≤ ((2^(W+2) : ℕ) : ℤ) := by exact_mod_cast hpos
    linarith
  have hbigc : ((pos : ℤ) + 2^(W-u)) ≤ lim.word := by push_cast at hbig'; exact hbig'
  have hWw : (W : ℤ) ≤ lim.word := by
    have : (W : ℤ) ≤ ((2^(W+2) : ℕ) : ℤ) := by
      have : W < 2^(W+2) := lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact_mod_cast this.le
    linarith
  refine IEnds.setAtThen' ((W-u : ℕ) : ℤ) ?_ (by simp [Expr.val, Op.eval, l13, l43, hWu])
    (reads_reg rfl) (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, l13, l43, abs_le, true_and]
    and_intros <;> push_cast [Nat.cast_sub (by omega : u ≤ W)] <;> omega
  refine IEnds.loadSum (x := 46) (a := 14) (b := 44) (p2+(W-u))
    (by simp [Function.update_apply, l14] <;> (push_cast; ring)) hsP hsw hlP (by simp [Expr.cost]) ?_
  rw [hP2]
  refine IEnds.setAtThen' ((pos+2^(W-u) : ℕ) : ℤ) ?_
    (by simp [Expr.val, Op.eval, Function.update_apply, l42] <;> (push_cast; ring))
    (reads_reg rfl) (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, abs_le, true_and]
    simp [Function.update_apply, l42]
    and_intros <;> push_cast <;> linarith [hp2pos', hpos0]
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, Function.update_apply, l4, abs_le]; and_intros <;> omega)
    ⟨reads_reg rfl, ⟨reads_reg rfl, reads_reg rfl⟩⟩ ?_ ?_ (by simp [Cond.cost, Expr.cost])
  · intro hc
    have hcB : pos+2^(W-u) < B+1 := by
      have : ((pos+2^(W-u) : ℕ) : ℤ) < (B : ℤ)+1 := by
        simpa [Cond.Holds, Expr.val, Op.eval, Function.update_apply, l4] using hc
      exact_mod_cast this
    have hA : pos+2^(W-u)-1 < B := by omega
    refine IEnds.loadSumSub1 (x := 46) (a := 3) (b := 45) (sc+(pos+2^(W-u)-1))
      (by simp [Function.update_apply, l3]; omega) (by omega) hsw (hlS _ hA) (by omega) (by simp [Expr.cost]) ?_
    refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, Function.update_apply, l25, abs_le]; and_intros <;> omega)
      ⟨reads_reg rfl, ⟨reads_reg rfl, reads_reg rfl⟩⟩ ?_ ?_ (by simp [Cond.cost, Expr.cost])
    · intro hc2
      have h2 : σ.mem (sc+(pos+2^(W-u)-1)) < mask+1 := by
        simpa [Cond.Holds, Expr.val, Op.eval, Function.update_apply, l25] using hc2
      refine IEnds.set (by simp [Expr.Safe]) (reads_reg rfl) (by simp [Expr.cost]) ?_
      refine ⟨rfl, rfl, ?_, ?_, fun y hy => ?_⟩
      · simp [Expr.val, hcB, h2]
      · simp [Function.update_apply, l43]
      · simp only [Function.update_apply]; split_ifs <;> first | omega | rfl
    · intro hc2
      have h2 : ¬ σ.mem (sc+(pos+2^(W-u)-1)) < mask+1 := fun h => hc2 (by
        simpa [Cond.Holds, Expr.val, Op.eval, Function.update_apply, l25] using h)
      refine IEnds.skip ⟨rfl, rfl, ?_, ?_, fun y hy => ?_⟩
      · simp [h2, l42, Function.update_apply]
      · simp [Function.update_apply, l43]
      · simp only [Function.update_apply]; split_ifs <;> first | omega | rfl
  · intro hc
    have hcB : ¬ pos+2^(W-u) < B+1 := fun h => hc (by
      simpa [Cond.Holds, Expr.val, Op.eval, Function.update_apply, l4] using (by exact_mod_cast h : ((pos+2^(W-u) : ℕ) : ℤ) < (B : ℤ)+1))
    refine IEnds.skip ⟨rfl, rfl, ?_, ?_, fun y hy => ?_⟩
    · simp [hcB, l42, Function.update_apply]
    · simp [Function.update_apply, l43]
    · simp only [Function.update_apply]; split_ifs <;> first | omega | rfl

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawFillLeafDBlock` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Raw fill leaf, block D: the descent loop and the membership test
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

def lfDBlock : Stmt :=
  .set 49 (v 13 +' k 1) ;; .set 42 (k 0) ;; Stmt.for 43 (v 49) lfDBody ;;
  (.ite (v 42 <' k 1) (.set 30 (k 0))
    (.set 46 (M (v 3 +' v 42 -' k 1)) ;; .ite (v 46 =' v 25) .skip (.set 30 (k 0))) ;;
   .set 48 (v 42 -' k 1))

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem lfDBlock_iends {σ : State} {r : Set ℤ} {W sc B p2 : ℕ} {mask : ℤ}
    (l3 : σ.loc 3 = sc) (l4 : σ.loc 4 = B) (l13 : σ.loc 13 = W) (l14 : σ.loc 14 = p2)
    (l25 : σ.loc 25 = mask) (hmask0 : 0 ≤ mask)
    (hP2 : ∀ t ≤ W, σ.mem (p2+t) = ((2^t : ℕ) : ℤ))
    (hlP : ∀ t ≤ W, ((p2+t : ℕ) : ℤ) ∈ r) (hsP : p2+W < lim.space)
    (hlS : ∀ j < B, ((sc+j : ℕ) : ℤ) ∈ r) (hsS : sc+B ≤ lim.space)
    (hB : B < 2^(W+1))
    (hmono : ∀ i j, i < j → j < B → σ.mem (sc+i) < σ.mem (sc+j))
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw64 : 64 ≤ lim.word)
    (hbig : ((2^(W+2) : ℕ) : ℤ) ≤ lim.word) (hmaskw : mask + 1 ≤ lim.word) :
    IEnds lim P d lfDBlock σ r (200*W+400) fun σ' r' =>
      σ'.mem = σ.mem ∧ r' = r ∧ ∃ cnt ≤ B,
        (∀ j < cnt, σ.mem (sc+j) ≤ mask) ∧ (∀ j, cnt ≤ j → j < B → mask < σ.mem (sc+j)) ∧
        σ'.loc 30 = (if 1 ≤ cnt ∧ σ.mem (sc+(cnt-1)) = mask then σ.loc 30 else 0) ∧
        σ'.loc 48 = (cnt : ℤ) - 1 ∧ ∀ y, (y < 30 ∨ 50 ≤ y) → σ'.loc y = σ.loc y := by
  obtain ⟨cnt, hcB, hlow, hhigh⟩ := lfD_partition (fun j => σ.mem (sc+j)) B hmono mask
  have hb2 : (2:ℤ)^(W+2) ≤ lim.word := by exact_mod_cast hbig
  have hW0 : (0:ℤ) ≤ W := by positivity
  have hW1 : (W : ℤ) + 1 ≤ lim.word := by
    have : W+1 < 2^(W+2) := lt_of_lt_of_le (by have := @Nat.lt_two_pow_self (W+1); omega)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
    have : ((W+1 : ℕ) : ℤ) ≤ ((2^(W+2) : ℕ) : ℤ) := by exact_mod_cast this.le
    push_cast at this; linarith [hb2]
  have hBw : (B : ℤ) + 1 ≤ lim.word := by
    have : B+1 ≤ 2^(W+2) := by
      have : 2^(W+1) ≤ 2^(W+2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have : ((B+1 : ℕ) : ℤ) ≤ ((2^(W+2) : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at this; linarith [hb2]
  unfold lfDBlock
  refine IEnds.setAtThen' ((W : ℤ)+1) ?_ (by simp [Expr.val, Op.eval, l13]) (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, l13, abs_le, true_and]
    and_intros <;> push_cast <;> linarith [hW0]
  refine IEnds.setAtThen' 0 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  obtain ⟨S0, hS0⟩ : ∃ S0, S0 = Function.update (Function.update σ.loc 49 ((W : ℤ)+1)) 42 0 := ⟨_, rfl⟩
  rw [← hS0]
  have s49 : S0 49 = (W : ℤ)+1 := by rw [hS0]; simp
  have s42 : S0 42 = 0 := by rw [hS0]; simp
  have sfr : ∀ y, y ≠ 42 → y ≠ 49 → S0 y = σ.loc y := by
    intro y h1 h2; rw [hS0]; simp [Function.update_apply, h1, h2]
  refine IEnds.seq ((W+1)*(1+100+7)+6) (IEnds.readLoop (lim := lim) (P := P) (d := d)
    (σ := ⟨S0, σ.mem⟩) (r := r) (i := 43) (kr := 49) (body := lfDBody) (n := W+1) (Tb := 100)
    (T := (W+1)*(1+100+7)+6)
    (fun u L => (∃ pos : ℕ, L 42 = pos ∧ pos ≤ cnt ∧ cnt < pos+2^(W+1-u)) ∧
      ∀ y, (y < 42 ∨ 47 ≤ y) → L y = S0 y)
    (by norm_num) ?_ ?_ ?_ (by push_cast; linarith) ?_ le_rfl) ?_ (by simp [Expr.cost]; omega)
  · rintro u L v ⟨⟨pos, h1, h2, h3⟩, h4⟩
    refine ⟨⟨pos, by simpa using h1, h2, h3⟩, fun y hy => ?_⟩
    simp only [Function.update_apply]
    split_ifs with h
    · omega
    · exact h4 y hy
  · rintro u L ⟨-, h4⟩
    rw [h4 49 (by omega), s49]; push_cast; ring
  · refine ⟨⟨0, by simp [s42], by omega, by simpa using lt_of_le_of_lt hcB hB⟩, fun y hy => rfl⟩
  · intro u hu σ' hm hu43 ⟨⟨pos, h1, h2, h3⟩, h4⟩
    have e3 : σ'.loc 3 = sc := by rw [h4 3 (by omega), sfr 3 (by omega) (by omega), l3]
    have e4 : σ'.loc 4 = B := by rw [h4 4 (by omega), sfr 4 (by omega) (by omega), l4]
    have e13 : σ'.loc 13 = W := by rw [h4 13 (by omega), sfr 13 (by omega) (by omega), l13]
    have e14 : σ'.loc 14 = p2 := by rw [h4 14 (by omega), sfr 14 (by omega) (by omega), l14]
    have e25 : σ'.loc 25 = mask := by rw [h4 25 (by omega), sfr 25 (by omega) (by omega), l25]
    have hm' : σ'.mem = σ.mem := hm
    have hWu : W+1-u = (W-u)+1 := by omega
    have hpow : 2^(W-u) ≤ 2^W := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpos : pos + 2^(W-u) ≤ 2^(W+2) := by
      have : cnt < 2^(W+1) := lt_of_le_of_lt hcB hB
      have : 2^(W+2) = 2^(W+1)+2^(W+1) := by ring
      have : 2^(W+1) = 2^W+2^W := by ring
      omega
    have := lfDBody_iends (P := P) (d := d) (σ := σ') (r := r) (W := W) (sc := sc) (B := B) (p2 := p2)
      (pos := pos) (u := u) (mask := mask) e3 e4 e13 e14 e25 h1 hu43 (by omega)
      (by rw [hm']; exact hP2 _ (by omega)) (hlP _ (by omega)) (by omega) hlS hsS hpos hsw hw64 hbig
      hmaskw hmask0 hBw
    refine this.mono (by omega) ?_
    rintro σ'' r'' ⟨hm'', hr'', h42, h43, hfr'⟩
    have hst := lfD_step (fun j => σ.mem (sc+j)) B cnt pos (W-u) mask hcB hlow hhigh h2
      (by rw [← hWu]; exact h3)
    rw [hm'] at h42
    refine ⟨by rw [hm'', hm'], hr'', h43, ⟨_, h42, hst.1, ?_⟩, fun y hy => ?_⟩
    · have : W+1-(u+1) = W-u := by omega
      rw [this]; exact hst.2
    · rw [hfr' y (by omega), h4 y hy]
  · rintro σ2 r2 ⟨hm2, hr2, hi2, ⟨pos, h1, h2, h3⟩, h4⟩
    subst r2
    have hcn : pos = cnt := by simp at h3; omega
    subst hcn
    have hm2' : σ2.mem = σ.mem := hm2
    have g3 : σ2.loc 3 = sc := by rw [h4 3 (by omega), sfr 3 (by omega) (by omega), l3]
    have g25 : σ2.loc 25 = mask := by rw [h4 25 (by omega), sfr 25 (by omega) (by omega), l25]
    have g30 : σ2.loc 30 = σ.loc 30 := by rw [h4 30 (by omega), sfr 30 (by omega) (by omega)]
    have hfrm : ∀ y, (y < 30 ∨ 50 ≤ y) → σ2.loc y = σ.loc y := fun y hy => by
      rw [h4 y (by omega), sfr y (by omega) (by omega)]
    refine IEnds.seq 40 (Q₁ := fun σ' r' => σ'.mem = σ.mem ∧ r' = r ∧
      σ'.loc 30 = (if 1 ≤ pos ∧ σ.mem (sc+(pos-1)) = mask then σ.loc 30 else 0) ∧
      σ'.loc 42 = pos ∧ σ'.loc 3 = sc ∧ ∀ y, (y < 30 ∨ 50 ≤ y) → σ'.loc y = σ.loc y) ?_ ?_
      (by simp [Expr.cost]; omega)
    · refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]; omega) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
        (by simp [Cond.cost])
      · intro hc
        have hp0 : pos < 1 := by
          have : (pos : ℤ) < 1 := by simpa [Cond.Holds, Expr.val, h1] using hc
          exact_mod_cast this
        refine IEnds.set (by simp [Expr.Safe]; omega) (reads_reg rfl) (by simp [Expr.cost]) ?_
        refine ⟨by simpa using hm2', rfl, by simp [hp0], by simp [Function.update_apply, h1], by simp [Function.update_apply, g3], fun y hy => ?_⟩
        simp only [Function.update_apply]
        split_ifs <;> first | omega | exact hfrm y hy
      · intro hc
        have hp1 : 1 ≤ pos := by
          by_contra hh
          exact hc (by simp [Cond.Holds, Expr.val, h1]; omega)
        have hpB : pos - 1 < B := by omega
        refine IEnds.loadSumSub1 (x := 46) (a := 3) (b := 42) (sc+(pos-1))
          (by simp [g3, h1]; omega) (by omega) hsw (hlS _ hpB) (by omega) (by simp [Expr.cost]) ?_
        refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
          (by simp [Cond.cost])
        · intro hc2
          have hq : σ.mem (sc+(pos-1)) = mask := by
            simpa [Cond.Holds, Expr.val, Function.update_apply, hm2', g25] using hc2
          refine IEnds.skip ⟨by simpa using hm2', rfl, by simp [hp1, hq, g30], by simp [Function.update_apply, h1],
            by simp [Function.update_apply, g3], fun y hy => ?_⟩
          simp only [Function.update_apply]
          split_ifs <;> first | omega | exact hfrm y hy
        · intro hc2
          have hq : σ.mem (sc+(pos-1)) ≠ mask := fun h => hc2 (by
            simpa [Cond.Holds, Expr.val, Function.update_apply, hm2', g25] using h)
          refine IEnds.set (by simp [Expr.Safe]; omega) (reads_reg rfl) (by simp [Expr.cost]) ?_
          refine ⟨by simpa using hm2', rfl, by simp [hq], by simp [Function.update_apply, h1],
            by simp [Function.update_apply, g3], fun y hy => ?_⟩
          simp only [Function.update_apply]
          split_ifs <;> first | omega | exact hfrm y hy
    · rintro σ3 r3 ⟨hm3, hr3, h30, h42, h3, hfr3⟩
      subst r3
      refine IEnds.set (by
          have : (pos : ℤ) ≤ B := by exact_mod_cast hcB
          simp only [Expr.Safe, Expr.val, Op.eval, h42, abs_le, true_and]
          push_cast; and_intros <;> linarith)
        (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
      refine ⟨hm3, rfl, pos, hcB, hlow, hhigh, ?_, ?_, fun y hy => ?_⟩
      · simpa [Function.update_apply] using h30
      · simp [Expr.val, Op.eval, h42]
      · simp only [Function.update_apply]
        split_ifs <;> first | omega | exact hfr3 y hy

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawFillLeafE` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Raw fill leaf, block E: the normal bits of the outer sites
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

/-- Registers `1 = M`, `2 = k`, `14 = p2`, `15 = pn`, `20 = sN`; writes `50`, temporaries
`51..54` (`51` is the loop variable). -/
def lfEBody : Stmt :=
  .set 54 (v 1 +' v 51) ;; .set 52 (M (v 15 +' v 54)) ;; .set 53 (M (v 20 +' v 52)) ;;
  .ite (v 53 =' k 1) (.set 54 (M (v 14 +' v 51)) ;; .set 50 (v 50 +' v 54)) .skip

def lfEBlock : Stmt := .set 50 (k 0) ;; Stmt.for 51 (v 2) lfEBody

/-- The binary index of the normal bits of the first `j` outer sites. -/
def lfESum (μ : ℕ → ℤ) (sN pn M j : ℕ) : ℤ :=
  ∑ jj ∈ Finset.range j, if μ (sN+(μ (pn+M+jj)).toNat) = 1 then ((2^jj : ℕ) : ℤ) else 0

theorem lfESum_nonneg (μ : ℕ → ℤ) (sN pn M j : ℕ) : 0 ≤ lfESum μ sN pn M j :=
  Finset.sum_nonneg fun t _ => by split <;> positivity

theorem lfESum_le (μ : ℕ → ℤ) (sN pn M j : ℕ) : lfESum μ sN pn M j ≤ ((2^j : ℕ) : ℤ) - 1 := by
  induction j with
  | zero => simp [lfESum]
  | succ j ih =>
    unfold lfESum at ih ⊢
    rw [Finset.sum_range_succ, pow_succ]
    push_cast at ih ⊢
    split <;> linarith [pow_pos (show (0:ℤ) < 2 by norm_num) j]

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem lfEBody_iends {σ : State} {r : Set ℤ} {W M k p2 pn sN j t : ℕ}
    (l1 : σ.loc 1 = M) (l14 : σ.loc 14 = p2) (l15 : σ.loc 15 = pn) (l20 : σ.loc 20 = sN)
    (l51 : σ.loc 51 = j) (hj : j < k) (hkW : k ≤ W)
    (ht : σ.mem (pn+M+j) = t) (htW : t < W)
    (hlT : ((pn+M+j : ℕ) : ℤ) ∈ r) (hsT : pn+M+j < lim.space)
    (hlN : ((sN+t : ℕ) : ℤ) ∈ r) (hsN : sN+t < lim.space)
    (hlP : ((p2+j : ℕ) : ℤ) ∈ r) (hsP : p2+j < lim.space)
    (hP2 : σ.mem (p2+j) = ((2^j : ℕ) : ℤ))
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw64 : 64 ≤ lim.word)
    (hbig : ((2^W : ℕ) : ℤ) ≤ lim.word)
    {n : ℤ} (hn : n = lfESum σ.mem sN pn M j) (l50 : σ.loc 50 = n) :
    IEnds lim P d lfEBody σ r 80 fun σ' r' =>
      σ'.mem = σ.mem ∧ r' = r ∧ σ'.loc 51 = j ∧ σ'.loc 50 = lfESum σ.mem sN pn M (j+1) ∧
      ∀ y, (y < 50 ∨ 55 ≤ y) → σ'.loc y = σ.loc y := by
  have hn0 := lfESum_nonneg σ.mem sN pn M j
  have hn1 := lfESum_le σ.mem sN pn M j
  rw [← hn] at hn0 hn1
  push_cast at hn0 hn1
  have h2j : (2:ℤ)^j + 2^j ≤ 2^W := by
    have : 2^(j+1) ≤ 2^W := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : ((2^(j+1) : ℕ) : ℤ) ≤ ((2^W : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at this; linarith [pow_succ (2:ℤ) j]
  have hb2 : (2:ℤ)^W ≤ lim.word := by exact_mod_cast hbig
  have hW : (W : ℤ) ≤ lim.word := by
    have : W < 2^W := Nat.lt_two_pow_self
    have : (W : ℤ) ≤ 2^W := by exact_mod_cast this.le
    linarith
  have hMj : ((M+j : ℕ) : ℤ) ≤ lim.word := by
    have : M+j ≤ pn+M+j := by omega
    have : ((M+j : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (by omega : M+j ≤ lim.space)
    linarith
  refine IEnds.setAtThen' ((M+j : ℕ) : ℤ) ?_ (by simp [Expr.val, Op.eval, l1, l51])
    (reads_reg rfl) (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, l1, l51, abs_le, true_and]
    push_cast at hMj ⊢
    and_intros <;> linarith [(by positivity : (0:ℤ) ≤ M), (by positivity : (0:ℤ) ≤ j)]
  refine IEnds.loadSum (x := 52) (a := 15) (b := 54) (pn+M+j)
    (by simp [Function.update_apply, l15] <;> (push_cast; ring)) hsT hsw hlT (by simp [Expr.cost]) ?_
  rw [ht]
  refine IEnds.loadSum (x := 53) (a := 20) (b := 52) (sN+t)
    (by simp [Function.update_apply, l20]) hsN hsw hlN (by simp [Expr.cost]) ?_
  generalize hv : σ.mem (sN+t) = v1
  have hsum : lfESum σ.mem sN pn M (j+1) = n + (if v1 = 1 then ((2^j : ℕ) : ℤ) else 0) := by
    rw [hn]; unfold lfESum; rw [Finset.sum_range_succ, ht]
    simp [Int.toNat_natCast, hv]
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]; omega) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
    (by simp [Cond.cost])
  · intro hc
    have h1 : v1 = 1 := by simpa [Cond.Holds, Expr.val, Function.update_apply] using hc
    refine IEnds.loadSum (x := 54) (a := 14) (b := 51) (p2+j)
      (by simp [Function.update_apply, l14, l51] <;> (push_cast; ring)) hsP hsw hlP (by simp [Expr.cost]) ?_
    refine IEnds.set (by
      simp only [Expr.Safe, Expr.val, Op.eval, abs_le, true_and]
      simp [Function.update_apply, l50, hP2]
      push_cast
      and_intros <;> linarith) (reads_reg rfl) (by simp [Expr.cost]) ?_
    refine ⟨rfl, rfl, by simp [Function.update_apply, l51], ?_, fun y hy => ?_⟩
    · simp [Function.update_apply, l50, hP2, hsum, h1]
    · simp only [Function.update_apply]; split_ifs <;> first | omega | rfl
  · intro hc
    have h1 : v1 ≠ 1 := fun h => hc (by simp [Cond.Holds, Expr.val, Function.update_apply, h])
    refine IEnds.skip ⟨rfl, rfl, by simp [Function.update_apply, l51], ?_, fun y hy => ?_⟩
    · simp [Function.update_apply, l50, hsum, h1]
    · simp only [Function.update_apply]; split_ifs <;> first | omega | rfl

theorem lfEBlock_iends {σ : State} {r : Set ℤ} {W M k p2 pn sN : ℕ}
    (l1 : σ.loc 1 = M) (l2 : σ.loc 2 = k) (l14 : σ.loc 14 = p2) (l15 : σ.loc 15 = pn)
    (l20 : σ.loc 20 = sN) (hkW : k ≤ W)
    (hT : ∀ jj < k, ∃ t < W, σ.mem (pn+M+jj) = t)
    (hlT : ∀ jj < k, ((pn+M+jj : ℕ) : ℤ) ∈ r) (hsT : ∀ jj < k, pn+M+jj < lim.space)
    (hlN : ∀ t < W, ((sN+t : ℕ) : ℤ) ∈ r) (hsN : ∀ t < W, sN+t < lim.space)
    (hlP : ∀ jj < k, ((p2+jj : ℕ) : ℤ) ∈ r) (hsP : ∀ jj < k, p2+jj < lim.space)
    (hP2 : ∀ jj < k, σ.mem (p2+jj) = ((2^jj : ℕ) : ℤ))
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw64 : 64 ≤ lim.word)
    (hbig : ((2^W : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d lfEBlock σ r (90*k+40) fun σ' r' =>
      σ'.mem = σ.mem ∧ r' = r ∧ σ'.loc 50 = lfESum σ.mem sN pn M k ∧
      ∀ y, (y < 50 ∨ 55 ≤ y) → σ'.loc y = σ.loc y := by
  have hkw : (k : ℤ) ≤ lim.word := by
    have : k < 2^W := lt_of_le_of_lt hkW Nat.lt_two_pow_self
    have : (k : ℤ) ≤ ((2^W : ℕ) : ℤ) := by exact_mod_cast this.le
    linarith
  unfold lfEBlock
  refine IEnds.setAtThen' 0 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  have key := IEnds.readLoop (lim := lim) (P := P) (d := d)
    (σ := ⟨Function.update σ.loc 50 0, σ.mem⟩) (r := r) (i := 51) (kr := 2) (body := lfEBody)
    (n := k) (Tb := 80) (T := k*(1+80+7)+6)
    (fun j L => L 50 = lfESum σ.mem sN pn M j ∧ ∀ y, (y < 50 ∨ 55 ≤ y) → L y = σ.loc y)
    (by norm_num) ?_ ?_ ?_ hkw ?_ le_rfl
  · refine key.mono (by simp [Expr.cost]; omega) ?_
    rintro σ' r' ⟨hm, hr, hi, h50, hfr⟩
    exact ⟨hm, hr, h50, hfr⟩
  · rintro j L v ⟨h1, h4⟩
    refine ⟨by simpa using h1, fun y hy => ?_⟩
    simp only [Function.update_apply]
    split_ifs with h
    · omega
    · exact h4 y hy
  · rintro j L ⟨-, h4⟩
    rw [h4 2 (by omega), l2]
  · refine ⟨by simp [lfESum], fun y hy => ?_⟩
    simp only [Function.update_apply]
    split_ifs <;> first | omega | rfl
  · intro j hj σ' hm hj51 ⟨h1, h4⟩
    have hm' : σ'.mem = σ.mem := hm
    have e1 : σ'.loc 1 = M := by rw [h4 1 (by omega), l1]
    have e14 : σ'.loc 14 = p2 := by rw [h4 14 (by omega), l14]
    have e15 : σ'.loc 15 = pn := by rw [h4 15 (by omega), l15]
    have e20 : σ'.loc 20 = sN := by rw [h4 20 (by omega), l20]
    obtain ⟨t, htW, ht⟩ := hT j hj
    have := lfEBody_iends (P := P) (d := d) (σ := σ') (r := r) (W := W) (M := M) (k := k) (p2 := p2)
      (pn := pn) (sN := sN) (j := j) (t := t) e1 e14 e15 e20 hj51 hj hkW (by rw [hm']; exact ht) htW
      (hlT j hj) (hsT j hj) (hlN t htW) (hsN t htW) (hlP j hj) (hsP j hj) (by rw [hm']; exact hP2 j hj)
      hsw hw64 hbig (n := σ'.loc 50) (by rw [h1, hm']) rfl
    refine this.mono (by omega) ?_
    rintro σ'' r'' ⟨hm'', hr'', hj'', h50, hfr'⟩
    refine ⟨by rw [hm'', hm'], hr'', hj'', by rw [h50, hm'], fun y hy => ?_⟩
    rw [hfr' y hy, h4 y hy]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawFillLeafF` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Raw fill leaf, block F: the middle addresses (shifted and unshifted)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

/-- Registers `1 = M`, `7 = w`, `14 = p2`, `17 = sv`, `22 = sB`, `67 = sB+M`, `68 = sv+M`;
writes `55 = wi1`, `56 = wi2`, `57 = wg` and the temporaries `58..66` (`58` is the loop variable). -/
def lfFBody : Stmt :=
  .set 59 (M (v 22 +' v 58)) ;; .set 60 (M (v 67 +' v 58)) ;;
  .ite (v 7 =' k 1) (.set 61 (v 60) ;; .set 62 (v 59)) (.set 61 (v 59) ;; .set 62 (v 60)) ;;
  .set 63 (M (v 17 +' v 58)) ;; .set 64 (M (v 68 +' v 58)) ;; .set 65 (M (v 14 +' v 58)) ;;
  .set 55 (v 55 +' (v 61 +' v 63 -' k 2 *' v 61 *' v 63) *' v 65) ;;
  .set 56 (v 56 +' (v 62 +' v 64 -' k 2 *' v 62 *' v 64) *' v 65) ;;
  .set 57 (v 57 +' v 59 *' v 65)

def lfFBlock : Stmt :=
  .set 55 (k 0) ;; .set 56 (k 0) ;; .set 57 (k 0) ;;
  .set 67 (v 22 +' v 1) ;; .set 68 (v 17 +' v 1) ;; Stmt.for 58 (v 1) lfFBody

/-- The xor of two `0/1` words. -/
def lfXor (a b : ℤ) : ℤ := a+b-2*a*b

theorem lfXor_bit {a b : ℤ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    lfXor a b = 0 ∨ lfXor a b = 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [lfXor]

/-- The first half index: shifted `h.1`. -/
def lfFSum1 (μ : ℕ → ℤ) (side : Bool) (sB sv M j : ℕ) : ℤ :=
  ∑ q ∈ Finset.range j, lfXor (if side then μ (sB+M+q) else μ (sB+q)) (μ (sv+q)) * ((2^q : ℕ) : ℤ)
def lfFSum2 (μ : ℕ → ℤ) (side : Bool) (sB sv M j : ℕ) : ℤ :=
  ∑ q ∈ Finset.range j, lfXor (if side then μ (sB+q) else μ (sB+M+q)) (μ (sv+M+q)) * ((2^q : ℕ) : ℤ)
def lfFSumG (μ : ℕ → ℤ) (sB j : ℕ) : ℤ :=
  ∑ q ∈ Finset.range j, μ (sB+q) * ((2^q : ℕ) : ℤ)

theorem lfF_bounds {f : ℕ → ℤ} (j : ℕ) (hf : ∀ q < j, f q = 0 ∨ f q = 1) :
    0 ≤ ∑ q ∈ Finset.range j, f q * ((2^q : ℕ) : ℤ) ∧
    ∑ q ∈ Finset.range j, f q * ((2^q : ℕ) : ℤ) ≤ ((2^j : ℕ) : ℤ) - 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have ih := ih (fun q hq => hf q (by omega))
    rw [Finset.sum_range_succ, pow_succ]
    push_cast at ih ⊢
    have hp := pow_pos (show (0:ℤ) < 2 by norm_num) j
    rcases hf j (by omega) with h | h <;> rw [h] <;> constructor <;> linarith [ih.1, ih.2]

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem lfFBody_iends {σ : State} {r : Set ℤ} {M p2 sv sB q : ℕ} {w : ℤ}
    (l1 : σ.loc 1 = M) (l7 : σ.loc 7 = w) (l14 : σ.loc 14 = p2) (l17 : σ.loc 17 = sv)
    (l22 : σ.loc 22 = sB) (l58 : σ.loc 58 = q) (l67 : σ.loc 67 = ((sB+M : ℕ) : ℤ))
    (l68 : σ.loc 68 = ((sv+M : ℕ) : ℤ)) (hq : q < M)
    (hbits : ∀ q' < M, (σ.mem (sB+q') = 0 ∨ σ.mem (sB+q') = 1) ∧
      (σ.mem (sB+M+q') = 0 ∨ σ.mem (sB+M+q') = 1) ∧ (σ.mem (sv+q') = 0 ∨ σ.mem (sv+q') = 1) ∧
      (σ.mem (sv+M+q') = 0 ∨ σ.mem (sv+M+q') = 1))
    (hP2 : σ.mem (p2+q) = ((2^q : ℕ) : ℤ))
    (hlA : ((sB+q : ℕ) : ℤ) ∈ r) (hlB : ((sB+M+q : ℕ) : ℤ) ∈ r) (hlS1 : ((sv+q : ℕ) : ℤ) ∈ r)
    (hlS2 : ((sv+M+q : ℕ) : ℤ) ∈ r) (hlP : ((p2+q : ℕ) : ℤ) ∈ r)
    (hsA : sB+q < lim.space) (hsB : sB+M+q < lim.space) (hsS1 : sv+q < lim.space)
    (hsS2 : sv+M+q < lim.space) (hsP : p2+q < lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw64 : 64 ≤ lim.word)
    (hbig : ((2^M : ℕ) : ℤ) ≤ lim.word)
    {n1 n2 n3 : ℤ} (hn1 : n1 = lfFSum1 σ.mem (decide (w = 1)) sB sv M q)
    (hn2 : n2 = lfFSum2 σ.mem (decide (w = 1)) sB sv M q) (hn3 : n3 = lfFSumG σ.mem sB q)
    (l55 : σ.loc 55 = n1) (l56 : σ.loc 56 = n2) (l57 : σ.loc 57 = n3) :
    IEnds lim P d lfFBody σ r 200 fun σ' r' =>
      σ'.mem = σ.mem ∧ r' = r ∧ σ'.loc 58 = q ∧
      σ'.loc 55 = lfFSum1 σ.mem (decide (w = 1)) sB sv M (q+1) ∧
      σ'.loc 56 = lfFSum2 σ.mem (decide (w = 1)) sB sv M (q+1) ∧
      σ'.loc 57 = lfFSumG σ.mem sB (q+1) ∧
      ∀ y, (y < 55 ∨ 67 ≤ y) → σ'.loc y = σ.loc y := by
  obtain ⟨hA, hB, hS1, hS2⟩ := hbits q hq
  have hb2 : (2:ℤ)^M ≤ lim.word := by exact_mod_cast hbig
  have hpq : (2:ℤ)^q + 2^q ≤ 2^M := by
    have : 2^(q+1) ≤ 2^M := Nat.pow_le_pow_right (by norm_num) hq
    have : ((2^(q+1) : ℕ) : ℤ) ≤ ((2^M : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at this; linarith [pow_succ (2:ℤ) q]
  have hpos : (0:ℤ) < 2^q := by positivity
  -- bounds on the accumulators
  have bnd1 := lfF_bounds (f := fun q' => lfXor (if decide (w = 1) = true then σ.mem (sB+M+q') else σ.mem (sB+q')) (σ.mem (sv+q'))) q
    (fun q' hq' => by
      obtain ⟨a1, a2, a3, a4⟩ := hbits q' (by omega)
      exact lfXor_bit (by split <;> assumption) a3)
  have bnd2 := lfF_bounds (f := fun q' => lfXor (if decide (w = 1) = true then σ.mem (sB+q') else σ.mem (sB+M+q')) (σ.mem (sv+M+q'))) q
    (fun q' hq' => by
      obtain ⟨a1, a2, a3, a4⟩ := hbits q' (by omega)
      exact lfXor_bit (by split <;> assumption) a4)
  have bnd3 := lfF_bounds (f := fun q' => σ.mem (sB+q')) q (fun q' hq' => (hbits q' (by omega)).1)
  have e1 : lfFSum1 σ.mem (decide (w = 1)) sB sv M q = ∑ q' ∈ Finset.range q,
      lfXor (if decide (w = 1) = true then σ.mem (sB+M+q') else σ.mem (sB+q')) (σ.mem (sv+q')) * ((2^q' : ℕ) : ℤ) := rfl
  have e2 : lfFSum2 σ.mem (decide (w = 1)) sB sv M q = ∑ q' ∈ Finset.range q,
      lfXor (if decide (w = 1) = true then σ.mem (sB+q') else σ.mem (sB+M+q')) (σ.mem (sv+M+q')) * ((2^q' : ℕ) : ℤ) := rfl
  have e3 : lfFSumG σ.mem sB q = ∑ q' ∈ Finset.range q, σ.mem (sB+q') * ((2^q' : ℕ) : ℤ) := rfl
  rw [e1] at hn1; rw [e2] at hn2; rw [e3] at hn3
  rw [← hn1] at bnd1; rw [← hn2] at bnd2; rw [← hn3] at bnd3
  push_cast at bnd1 bnd2 bnd3
  have hq0 : (0:ℤ) ≤ q := by positivity
  have hM : (M : ℤ) ≤ lim.word := by
    have : M < 2^M := Nat.lt_two_pow_self
    have : (M : ℤ) ≤ 2^M := by exact_mod_cast this.le
    linarith
  unfold lfFBody
  refine IEnds.loadSum (x := 59) (a := 22) (b := 58) (sB+q) (by rw [l22,l58]; push_cast; ring) hsA hsw hlA
    (by simp [Expr.cost]) ?_
  refine IEnds.loadSum (x := 60) (a := 67) (b := 58) (sB+M+q)
    (by simp [Function.update_apply, l67, l58] <;> (push_cast; ring)) hsB hsw hlB (by simp [Expr.cost]) ?_
  refine IEnds.seq 20 (Q₁ := fun σ' r' => σ'.mem = σ.mem ∧ r' = r ∧
      σ'.loc 59 = σ.mem (sB+q) ∧ σ'.loc 60 = σ.mem (sB+M+q) ∧
      σ'.loc 61 = (if decide (w = 1) = true then σ.mem (sB+M+q) else σ.mem (sB+q)) ∧
      σ'.loc 62 = (if decide (w = 1) = true then σ.mem (sB+q) else σ.mem (sB+M+q)) ∧
      ∀ y, (y < 59 ∨ 63 ≤ y) → σ'.loc y = σ.loc y) ?_ ?_ (by simp [Expr.cost])
  · refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]; omega) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
      (by simp [Cond.cost])
    · intro hc
      have hw1 : w = 1 := by simpa [Cond.Holds, Expr.val, Function.update_apply, l7] using hc
      refine IEnds.setAtThen' (σ.mem (sB+M+q)) (by simp [Expr.Safe]) (by simp [Expr.val, Function.update_apply])
        (reads_reg rfl) (by simp [Expr.cost]) ?_
      refine IEnds.set (by simp [Expr.Safe]) (reads_reg rfl) (by simp [Expr.cost]) ?_
      refine ⟨rfl, rfl, by simp [Function.update_apply], by simp [Function.update_apply],
        by simp [Function.update_apply, hw1], by simp [Expr.val, Function.update_apply, hw1], fun y hy => ?_⟩
      simp only [Function.update_apply]; split_ifs <;> first | omega | rfl
    · intro hc
      have hw1 : ¬ w = 1 := fun h => hc (by simp [Cond.Holds, Expr.val, Function.update_apply, l7, h])
      refine IEnds.setAtThen' (σ.mem (sB+q)) (by simp [Expr.Safe]) (by simp [Expr.val, Function.update_apply])
        (reads_reg rfl) (by simp [Expr.cost]) ?_
      refine IEnds.set (by simp [Expr.Safe]) (reads_reg rfl) (by simp [Expr.cost]) ?_
      refine ⟨rfl, rfl, by simp [Function.update_apply], by simp [Function.update_apply],
        by simp [Function.update_apply, hw1], by simp [Expr.val, Function.update_apply, hw1], fun y hy => ?_⟩
      simp only [Function.update_apply]; split_ifs <;> first | omega | rfl
  rintro σ3 r3 ⟨hm3, hr3, h59, h60, h61, h62, hfr3⟩
  subst r3
  have hm3' : σ3.mem = σ.mem := hm3
  refine IEnds.loadSum (x := 63) (a := 17) (b := 58) (sv+q)
    (by rw [hfr3 17 (by omega), hfr3 58 (by omega), l17, l58]; push_cast; ring) hsS1 hsw hlS1
    (by simp [Expr.cost]) ?_
  refine IEnds.loadSum (x := 64) (a := 68) (b := 58) (sv+M+q)
    (by simp [Function.update_apply, hfr3 68 (by omega), hfr3 58 (by omega), l68, l58] <;> (push_cast; ring))
    hsS2 hsw hlS2 (by simp [Expr.cost]) ?_
  refine IEnds.loadSum (x := 65) (a := 14) (b := 58) (p2+q)
    (by simp [Function.update_apply, hfr3 14 (by omega), hfr3 58 (by omega), l14, l58] <;> (push_cast; ring))
    hsP hsw hlP (by simp [Expr.cost]) ?_
  have hh1 : (if decide (w = 1) = true then σ.mem (sB+M+q) else σ.mem (sB+q)) = 0 ∨
      (if decide (w = 1) = true then σ.mem (sB+M+q) else σ.mem (sB+q)) = 1 := by
    split <;> assumption
  have hh2 : (if decide (w = 1) = true then σ.mem (sB+q) else σ.mem (sB+M+q)) = 0 ∨
      (if decide (w = 1) = true then σ.mem (sB+q) else σ.mem (sB+M+q)) = 1 := by
    split <;> assumption
  obtain ⟨b1, b1'⟩ := bnd1
  obtain ⟨b2, b2'⟩ := bnd2
  obtain ⟨b3, b3'⟩ := bnd3
  have gsub : ∀ c1 c2 : ℤ, (c1 = 0 ∨ c1 = 1) → (c2 = 0 ∨ c2 = 1) → lfXor c1 c2 = c1 + c2 - 2*c1*c2 := fun _ _ _ _ => rfl
  generalize hH1 : (if decide (w = 1) = true then σ.mem (sB+M+q) else σ.mem (sB+q)) = H1 at *
  generalize hH2 : (if decide (w = 1) = true then σ.mem (sB+q) else σ.mem (sB+M+q)) = H2 at *
  have f55 : σ3.loc 55 = n1 := by rw [hfr3 55 (by omega), l55]
  have f56 : σ3.loc 56 = n2 := by rw [hfr3 56 (by omega), l56]
  have f57 : σ3.loc 57 = n3 := by rw [hfr3 57 (by omega), l57]
  have hS1' : σ3.mem (sv+q) = 0 ∨ σ3.mem (sv+q) = 1 := by rw [hm3']; exact hS1
  have hS2' : σ3.mem (sv+M+q) = 0 ∨ σ3.mem (sv+M+q) = 1 := by rw [hm3']; exact hS2
  have hP2' : σ3.mem (p2+q) = 2^q := by rw [hm3']; exact_mod_cast hP2
  have hA' : σ3.mem (sB+q) = 0 ∨ σ3.mem (sB+q) = 1 := by rw [hm3']; exact hA
  have hn3' : σ3.loc 59 = σ.mem (sB+q) := h59
  refine IEnds.setAtThen' (n1 + (H1 + σ.mem (sv+q) - 2*H1*σ.mem (sv+q)) * 2^q) ?_ ?_ (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, abs_le, true_and]
    simp [Function.update_apply, f55, h61, hm3', hP2']
    rcases hh1 with h | h <;> rcases hS1 with h' | h' <;> rw [h, h'] <;> norm_num <;>
      and_intros <;> linarith [hpos, b1, b1', hb2, hpq, hw64]
  · simp [Expr.val, Op.eval, Function.update_apply, f55, h61, hm3', hP2']
  have f64 : σ3.loc 64 = σ3.loc 64 := rfl
  refine IEnds.setAtThen' (n2 + (H2 + σ.mem (sv+M+q) - 2*H2*σ.mem (sv+M+q)) * 2^q) ?_ ?_ (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, abs_le, true_and]
    simp [Function.update_apply, f56, h62, hm3', hP2']
    rcases hh2 with h | h <;> rcases hS2 with h' | h' <;> rw [h, h'] <;> norm_num <;>
      and_intros <;> linarith [hpos, b2, b2', hb2, hpq, hw64]
  · simp [Expr.val, Op.eval, Function.update_apply, f56, h62, hm3', hP2']
  refine IEnds.set (e := v 57 +' v 59 *' v 65) (x := 57) ?_ (reads_reg rfl) (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, abs_le, true_and]
    simp [Function.update_apply, f57, h59, hm3', hP2']
    rcases hA with h | h <;> rw [h] <;> norm_num <;>
      and_intros <;> linarith [hpos, b3, b3', hb2, hpq, hw64]
  have s1 : lfFSum1 σ.mem (decide (w = 1)) sB sv M (q+1) =
      n1 + (H1 + σ.mem (sv+q) - 2*H1*σ.mem (sv+q)) * 2^q := by
    unfold lfFSum1; rw [Finset.sum_range_succ, ← hn1, hH1]; simp [lfXor]
  have s2 : lfFSum2 σ.mem (decide (w = 1)) sB sv M (q+1) =
      n2 + (H2 + σ.mem (sv+M+q) - 2*H2*σ.mem (sv+M+q)) * 2^q := by
    unfold lfFSum2; rw [Finset.sum_range_succ, ← hn2, hH2]; simp [lfXor]
  have s3 : lfFSumG σ.mem sB (q+1) = n3 + σ.mem (sB+q) * 2^q := by
    unfold lfFSumG; rw [Finset.sum_range_succ, ← hn3]; simp
  refine ⟨by simp [hm3'], rfl, by simp [Function.update_apply, hfr3 58 (by omega), l58], ?_, ?_, ?_, fun y hy => ?_⟩
  · simp [Function.update_apply, s1]
  · simp [Function.update_apply, s2]
  · simp [Function.update_apply, s3, f57, h59, hm3', hP2']
  · simp only [Function.update_apply]; split_ifs <;> first | omega | (rw [hfr3 y (by omega)])

end

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem lfFBlock_iends {σ : State} {r : Set ℤ} {M p2 sv sB : ℕ} {w : ℤ}
    (l1 : σ.loc 1 = M) (l7 : σ.loc 7 = w) (l14 : σ.loc 14 = p2) (l17 : σ.loc 17 = sv)
    (l22 : σ.loc 22 = sB)
    (hbits : ∀ q' < M, (σ.mem (sB+q') = 0 ∨ σ.mem (sB+q') = 1) ∧
      (σ.mem (sB+M+q') = 0 ∨ σ.mem (sB+M+q') = 1) ∧ (σ.mem (sv+q') = 0 ∨ σ.mem (sv+q') = 1) ∧
      (σ.mem (sv+M+q') = 0 ∨ σ.mem (sv+M+q') = 1))
    (hP2 : ∀ q < M, σ.mem (p2+q) = ((2^q : ℕ) : ℤ))
    (hlA : ∀ q < M, ((sB+q : ℕ) : ℤ) ∈ r) (hlB : ∀ q < M, ((sB+M+q : ℕ) : ℤ) ∈ r)
    (hlS1 : ∀ q < M, ((sv+q : ℕ) : ℤ) ∈ r) (hlS2 : ∀ q < M, ((sv+M+q : ℕ) : ℤ) ∈ r)
    (hlP : ∀ q < M, ((p2+q : ℕ) : ℤ) ∈ r)
    (hsA : ∀ q < M, sB+q < lim.space) (hsB : ∀ q < M, sB+M+q < lim.space)
    (hsS1 : ∀ q < M, sv+q < lim.space) (hsS2 : ∀ q < M, sv+M+q < lim.space)
    (hsP : ∀ q < M, p2+q < lim.space) (hsM : sB+M ≤ lim.space) (hsvM : sv+M ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw64 : 64 ≤ lim.word)
    (hbig : ((2^M : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d lfFBlock σ r (250*M+60) fun σ' r' =>
      σ'.mem = σ.mem ∧ r' = r ∧
      σ'.loc 55 = lfFSum1 σ.mem (decide (w = 1)) sB sv M M ∧
      σ'.loc 56 = lfFSum2 σ.mem (decide (w = 1)) sB sv M M ∧
      σ'.loc 57 = lfFSumG σ.mem sB M ∧ ∀ y, (y < 55 ∨ 69 ≤ y) → σ'.loc y = σ.loc y := by
  have hMw : (M : ℤ) ≤ lim.word := by
    have : M < 2^M := Nat.lt_two_pow_self
    have : (M : ℤ) ≤ ((2^M : ℕ) : ℤ) := by exact_mod_cast this.le
    linarith
  have hMs : ((sB+M : ℕ) : ℤ) ≤ lim.word := by
    have : ((sB+M : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsM
    linarith
  have hvM : ((sv+M : ℕ) : ℤ) ≤ lim.word := by
    have : ((sv+M : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsvM
    linarith
  unfold lfFBlock
  refine IEnds.setAtThen' 0 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  refine IEnds.setAtThen' 0 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  refine IEnds.setAtThen' 0 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  refine IEnds.setAtThen' ((sB+M : ℕ) : ℤ) (by simp [Expr.Safe, Expr.val, Op.eval, Function.update_apply, l22, l1, abs_le] <;> (push_cast at hMs ⊢; and_intros <;> linarith [(by positivity : (0:ℤ) ≤ sB), (by positivity : (0:ℤ) ≤ M)]))
    (by simp [Expr.val, Op.eval, Function.update_apply, l22, l1]) (reads_reg rfl) (by simp [Expr.cost]) ?_
  refine IEnds.setAtThen' ((sv+M : ℕ) : ℤ) (by simp [Expr.Safe, Expr.val, Op.eval, Function.update_apply, l17, l1, abs_le] <;> (push_cast at hvM ⊢; and_intros <;> linarith [(by positivity : (0:ℤ) ≤ sv), (by positivity : (0:ℤ) ≤ M)]))
    (by simp [Expr.val, Op.eval, Function.update_apply, l17, l1]) (reads_reg rfl) (by simp [Expr.cost]) ?_
  obtain ⟨S0, hS0⟩ : ∃ S0, S0 = Function.update (Function.update (Function.update (Function.update
    (Function.update σ.loc 55 0) 56 0) 57 0) 67 ((sB+M : ℕ) : ℤ)) 68 ((sv+M : ℕ) : ℤ) := ⟨_, rfl⟩
  rw [← hS0]
  have sfr : ∀ y, (y < 55 ∨ 69 ≤ y) → S0 y = σ.loc y := by
    intro y hy; rw [hS0]; simp only [Function.update_apply]; split_ifs <;> first | omega | rfl
  have s55 : S0 55 = 0 := by rw [hS0]; simp
  have s56 : S0 56 = 0 := by rw [hS0]; simp
  have s57 : S0 57 = 0 := by rw [hS0]; simp
  have s67 : S0 67 = ((sB+M : ℕ) : ℤ) := by rw [hS0]; simp
  have s68 : S0 68 = ((sv+M : ℕ) : ℤ) := by rw [hS0]; simp
  have key := IEnds.readLoop (lim := lim) (P := P) (d := d)
    (σ := ⟨S0, σ.mem⟩) (r := r) (i := 58) (kr := 1) (body := lfFBody) (n := M) (Tb := 200)
    (T := M*(1+200+7)+6)
    (fun j L => L 55 = lfFSum1 σ.mem (decide (w = 1)) sB sv M j ∧
      L 56 = lfFSum2 σ.mem (decide (w = 1)) sB sv M j ∧ L 57 = lfFSumG σ.mem sB j ∧
      ∀ y, (y < 55 ∨ 67 ≤ y) → L y = S0 y)
    (by norm_num) ?_ ?_ ?_ hMw ?_ le_rfl
  · refine key.mono (by simp [Expr.cost]; omega) ?_
    rintro σ' r' ⟨hm, hr, hi, h55, h56, h57, hfr⟩
    refine ⟨hm, hr, h55, h56, h57, fun y hy => ?_⟩
    rw [hfr y (by omega), sfr y hy]
  · rintro j L v ⟨h1, h2, h3, h4⟩
    refine ⟨by simpa using h1, by simpa using h2, by simpa using h3, fun y hy => ?_⟩
    simp only [Function.update_apply]
    split_ifs with h
    · omega
    · exact h4 y hy
  · rintro j L ⟨-, -, -, h4⟩
    rw [h4 1 (by omega), sfr 1 (by omega), l1]
  · refine ⟨by simp [lfFSum1, s55], by simp [lfFSum2, s56], by simp [lfFSumG, s57], fun y hy => rfl⟩
  · intro j hj σ' hm hj58 ⟨h1, h2, h3, h4⟩
    have hm' : σ'.mem = σ.mem := hm
    have e1 : σ'.loc 1 = M := by rw [h4 1 (by omega), sfr 1 (by omega), l1]
    have e7 : σ'.loc 7 = w := by rw [h4 7 (by omega), sfr 7 (by omega), l7]
    have e14 : σ'.loc 14 = p2 := by rw [h4 14 (by omega), sfr 14 (by omega), l14]
    have e17 : σ'.loc 17 = sv := by rw [h4 17 (by omega), sfr 17 (by omega), l17]
    have e22 : σ'.loc 22 = sB := by rw [h4 22 (by omega), sfr 22 (by omega), l22]
    have e67 : σ'.loc 67 = ((sB+M : ℕ) : ℤ) := by rw [h4 67 (by omega), s67]
    have e68 : σ'.loc 68 = ((sv+M : ℕ) : ℤ) := by rw [h4 68 (by omega), s68]
    have := lfFBody_iends (P := P) (d := d) (σ := σ') (r := r) (M := M) (p2 := p2) (sv := sv) (sB := sB)
      (q := j) (w := w) e1 e7 e14 e17 e22 hj58 e67 e68 hj (by rw [hm']; exact hbits) (by rw [hm']; exact hP2 j hj)
      (hlA j hj) (hlB j hj) (hlS1 j hj) (hlS2 j hj) (hlP j hj) (hsA j hj) (hsB j hj) (hsS1 j hj)
      (hsS2 j hj) (hsP j hj) hsw hw64 hbig (n1 := σ'.loc 55) (n2 := σ'.loc 56) (n3 := σ'.loc 57)
      (by rw [h1, hm']) (by rw [h2, hm']) (by rw [h3, hm']) rfl rfl rfl
    refine this.mono (by omega) ?_
    rintro σ'' r'' ⟨hm'', hr'', hj'', h55, h56, h57, hfr'⟩
    refine ⟨by rw [hm'', hm'], hr'', hj'', by rw [h55, hm'], by rw [h56, hm'], by rw [h57, hm'], fun y hy => ?_⟩
    rw [hfr' y (by omega), h4 y hy]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawFillLeafQ` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Raw fill leaf, block Q: the frequency index of the opposite bits
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

/-- Registers `1 = M`, `2 = k`, `14 = p2`, `22 = sB`; `69 = sB+2M`; writes `72`; `70` loop. -/
def lfQBody : Stmt :=
  .set 73 (M (v 69 +' v 70)) ;; .set 71 (M (v 14 +' v 70)) ;; .set 72 (v 72 +' v 73 *' v 71)

def lfQBlock : Stmt :=
  .set 72 (k 0) ;; .set 69 (v 22 +' v 1 +' v 1) ;; Stmt.for 70 (v 2) lfQBody

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem lfQBody_iends {σ : State} {r : Set ℤ} {W k p2 base q : ℕ}
    (l14 : σ.loc 14 = p2) (l69 : σ.loc 69 = base) (l70 : σ.loc 70 = q) (hq : q < k) (hkW : k ≤ W)
    (hbits : ∀ q' < k, σ.mem (base+q') = 0 ∨ σ.mem (base+q') = 1) (hP2 : σ.mem (p2+q) = ((2^q : ℕ) : ℤ))
    (hlA : ((base+q : ℕ) : ℤ) ∈ r) (hlP : ((p2+q : ℕ) : ℤ) ∈ r)
    (hsA : base+q < lim.space) (hsP : p2+q < lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw64 : 64 ≤ lim.word)
    (hbig : ((2^W : ℕ) : ℤ) ≤ lim.word)
    {n : ℤ} (hn : n = lfFSumG σ.mem base q) (l72 : σ.loc 72 = n) :
    IEnds lim P d lfQBody σ r 60 fun σ' r' =>
      σ'.mem = σ.mem ∧ r' = r ∧ σ'.loc 70 = q ∧ σ'.loc 72 = lfFSumG σ.mem base (q+1) ∧
      ∀ y, (y < 71 ∨ 74 ≤ y) → σ'.loc y = σ.loc y := by
  have hA := hbits q hq
  have hb := lfF_bounds (f := fun q' => σ.mem (base+q')) q (fun q' hq' => hbits q' (by omega))
  have e3 : lfFSumG σ.mem base q = ∑ q' ∈ Finset.range q, σ.mem (base+q') * ((2^q' : ℕ) : ℤ) := rfl
  rw [e3] at hn
  rw [← hn] at hb
  obtain ⟨hb0, hb1⟩ := hb
  push_cast at hb1
  have hb2 : (2:ℤ)^W ≤ lim.word := by exact_mod_cast hbig
  have hpq : (2:ℤ)^q + 2^q ≤ 2^W := by
    have : 2^(q+1) ≤ 2^W := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : ((2^(q+1) : ℕ) : ℤ) ≤ ((2^W : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at this; linarith [pow_succ (2:ℤ) q]
  have hpos : (0:ℤ) < 2^q := by positivity
  refine IEnds.loadSum (x := 73) (a := 69) (b := 70) (base+q) (by rw [l69, l70]; push_cast; ring) hsA hsw hlA
    (by simp [Expr.cost]) ?_
  refine IEnds.loadSum (x := 71) (a := 14) (b := 70) (p2+q)
    (by simp [Function.update_apply, l14, l70] <;> (push_cast; ring)) hsP hsw hlP (by simp [Expr.cost]) ?_
  refine IEnds.set (e := v 72 +' v 73 *' v 71) (x := 72) ?_ (reads_reg rfl) (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, abs_le, true_and]
    simp [Function.update_apply, l72, hP2]
    rcases hA with h | h <;> rw [h] <;> norm_num <;> and_intros <;> linarith [hpos, hb0, hb1, hb2, hpq, hw64]
  · have s3 : lfFSumG σ.mem base (q+1) = n + σ.mem (base+q) * 2^q := by
      unfold lfFSumG; rw [Finset.sum_range_succ, ← hn]; simp
    refine ⟨rfl, rfl, by simp [Function.update_apply, l70], ?_, fun y hy => ?_⟩
    · simp [Function.update_apply, l72, hP2, s3]
    · simp only [Function.update_apply]; split_ifs <;> first | omega | rfl


theorem lfQBlock_iends {σ : State} {r : Set ℤ} {W M k p2 sB : ℕ}
    (l1 : σ.loc 1 = M) (l2 : σ.loc 2 = k) (l14 : σ.loc 14 = p2) (l22 : σ.loc 22 = sB)
    (hkW : k ≤ W) (hbase : sB+M+M ≤ lim.space)
    (hbits : ∀ q' < k, σ.mem (sB+M+M+q') = 0 ∨ σ.mem (sB+M+M+q') = 1)
    (hP2 : ∀ q < W, σ.mem (p2+q) = ((2^q : ℕ) : ℤ))
    (hlA : ∀ q < k, ((sB+M+M+q : ℕ) : ℤ) ∈ r) (hlP : ∀ q < k, ((p2+q : ℕ) : ℤ) ∈ r)
    (hsA : ∀ q < k, sB+M+M+q < lim.space) (hsP : ∀ q < k, p2+q < lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw64 : 64 ≤ lim.word)
    (hbig : ((2^W : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d lfQBlock σ r (70*k+40) fun σ' r' =>
      σ'.mem = σ.mem ∧ r' = r ∧ σ'.loc 72 = lfFSumG σ.mem (sB+M+M) k ∧
      ∀ y, (y < 69 ∨ 74 ≤ y) → σ'.loc y = σ.loc y := by
  have hkw : (k : ℤ) ≤ lim.word := by
    have : k < 2^W := lt_of_le_of_lt hkW Nat.lt_two_pow_self
    have : (k : ℤ) ≤ ((2^W : ℕ) : ℤ) := by exact_mod_cast this.le
    linarith
  have hbw : ((sB+M+M : ℕ) : ℤ) ≤ lim.word := by
    have : ((sB+M+M : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hbase
    linarith
  unfold lfQBlock
  refine IEnds.setAtThen' 0 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  refine IEnds.setAtThen' ((sB+M+M : ℕ) : ℤ) (by
      simp [Expr.Safe, Expr.val, Op.eval, Function.update_apply, l22, l1, abs_le]
      push_cast at hbw ⊢
      and_intros <;> linarith [(by positivity : (0:ℤ) ≤ sB), (by positivity : (0:ℤ) ≤ M)])
    (by simp [Expr.val, Op.eval, Function.update_apply, l22, l1] <;> (push_cast; ring))
    (reads_reg rfl) (by simp [Expr.cost]) ?_
  obtain ⟨S0, hS0⟩ : ∃ S0, S0 = Function.update (Function.update σ.loc 72 0) 69 ((sB+M+M : ℕ) : ℤ) :=
    ⟨_, rfl⟩
  rw [← hS0]
  have sfr : ∀ y, y ≠ 72 → y ≠ 69 → S0 y = σ.loc y := by
    intro y h1 h2; rw [hS0]; simp [Function.update_apply, h1, h2]
  have s72 : S0 72 = 0 := by rw [hS0]; simp
  have s69 : S0 69 = ((sB+M+M : ℕ) : ℤ) := by rw [hS0]; simp
  have key := IEnds.readLoop (lim := lim) (P := P) (d := d)
    (σ := ⟨S0, σ.mem⟩) (r := r) (i := 70) (kr := 2) (body := lfQBody) (n := k) (Tb := 60)
    (T := k*(1+60+7)+6)
    (fun j L => L 72 = lfFSumG σ.mem (sB+M+M) j ∧ ∀ y, (y < 70 ∨ 74 ≤ y) → L y = S0 y)
    (by norm_num) ?_ ?_ ?_ hkw ?_ le_rfl
  · refine key.mono (by simp [Expr.cost]; omega) ?_
    rintro σ' r' ⟨hm, hr, hi, h72, hfr⟩
    refine ⟨hm, hr, h72, fun y hy => ?_⟩
    rw [hfr y (by omega), sfr y (by omega) (by omega)]
  · rintro j L v ⟨h1, h4⟩
    refine ⟨by simpa using h1, fun y hy => ?_⟩
    simp only [Function.update_apply]
    split_ifs with h
    · omega
    · exact h4 y hy
  · rintro j L ⟨-, h4⟩
    rw [h4 2 (by omega), sfr 2 (by omega) (by omega), l2]
  · refine ⟨by simp [lfFSumG, s72], fun y hy => rfl⟩
  · intro j hj σ' hm hj70 ⟨h1, h4⟩
    have hm' : σ'.mem = σ.mem := hm
    have e14 : σ'.loc 14 = p2 := by rw [h4 14 (by omega), sfr 14 (by omega) (by omega), l14]
    have e69 : σ'.loc 69 = ((sB+M+M : ℕ) : ℤ) := by rw [h4 69 (by omega), s69]
    have := lfQBody_iends (P := P) (d := d) (σ := σ') (r := r) (W := W) (p2 := p2) (base := sB+M+M)
      (q := j) e14 e69 hj70 hj hkW (by rw [hm']; exact hbits)
      (by rw [hm']; exact hP2 j (lt_of_lt_of_le hj hkW)) (hlA j hj) (hlP j hj) (hsA j hj) (hsP j hj)
      hsw hw64 hbig (n := σ'.loc 72) (by rw [h1, hm']) rfl
    refine this.mono (by omega) ?_
    rintro σ'' r'' ⟨hm'', hr'', hj'', h72, hfr'⟩
    refine ⟨by rw [hm'', hm'], hr'', hj'', by rw [h72, hm'], fun y hy => ?_⟩
    rw [hfr' y (by omega), h4 y hy]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawFillLeafGMath` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Raw fill leaf, block G (math): the band and gate indices are in range
-/

namespace APSPResearch
namespace Frontier

theorem lfG_idx_lt (B ρ a m nb fq wa wb : ℕ) (hρ : ρ < B) (hnb : nb < a) (hfq : fq < a)
    (ha : wa < m) (hb : wb < m) :
    ((ρ*a+nb)*a+fq)*(m*m)+(wa+m*wb) < B*(a*a*(m*m)) := by
  have h1 : ρ*a+nb < B*a := by
    have : (ρ+1)*a ≤ B*a := Nat.mul_le_mul_right _ hρ
    nlinarith
  have h2 : (ρ*a+nb)*a+fq < B*a*a := by
    have : (ρ*a+nb+1)*a ≤ B*a*a := Nat.mul_le_mul_right _ h1
    nlinarith
  have h3 : wa+m*wb < m*m := by
    have : m*(wb+1) ≤ m*m := Nat.mul_le_mul_left _ hb
    nlinarith
  have h4 : ((ρ*a+nb)*a+fq+1)*(m*m) ≤ B*a*a*(m*m) := Nat.mul_le_mul_right _ h2
  nlinarith

theorem lfG_gate_lt (B ρ m wg : ℕ) (hρ : ρ < B) (hg : wg < m) : ρ*m+wg < B*m := by
  have : (ρ+1)*m ≤ B*m := Nat.mul_le_mul_right _ hρ
  nlinarith

/-- Every intermediate product of the band index is below the band size. -/
theorem lfG_chain (B ρ a m nb fq wa wb wg : ℕ) (hρ : ρ < B) (hnb : nb < a) (hfq : fq < a)
    (ha : wa < m) (hb : wb < m) (hg : wg < m) :
    let Bnd := B*(a*a*(m*m))
    ρ*m ≤ Bnd ∧ ρ*m+wg ≤ Bnd ∧ ρ*a ≤ Bnd ∧ ρ*a+nb ≤ Bnd ∧ (ρ*a+nb)*a ≤ Bnd ∧
    (ρ*a+nb)*a+fq ≤ Bnd ∧ ((ρ*a+nb)*a+fq)*m ≤ Bnd ∧ ((ρ*a+nb)*a+fq)*m*m ≤ Bnd ∧
    ((ρ*a+nb)*a+fq)*m*m+wa ≤ Bnd ∧ m*wb ≤ Bnd ∧ m ≤ Bnd ∧ a ≤ Bnd ∧
    ((ρ*a+nb)*a+fq)*(m*m)+(wa+m*wb) < Bnd := by
  intro Bnd
  have hm : 1 ≤ m := by omega
  have ha1 : 1 ≤ a := by omega
  have hB : 1 ≤ B := by omega
  have hidx := lfG_idx_lt B ρ a m nb fq wa wb hρ hnb hfq ha hb
  have hid : ((ρ*a+nb)*a+fq)*(m*m)+(wa+m*wb) = ((ρ*a+nb)*a+fq)*m*m+wa+m*wb := by ring
  have hX : ((ρ*a+nb)*a+fq)*m ≤ ((ρ*a+nb)*a+fq)*m*m := Nat.le_mul_of_pos_right _ (by omega)
  have hXX : ((ρ*a+nb)*a+fq) ≤ ((ρ*a+nb)*a+fq)*m := Nat.le_mul_of_pos_right _ (by omega)
  have hw : wa ≤ wa+m*wb := Nat.le_add_right _ _
  have hwb : m*wb ≤ wa+m*wb := Nat.le_add_left _ _
  have h1 : ρ*a+nb ≤ (ρ*a+nb)*a := Nat.le_mul_of_pos_right _ (by omega)
  have h2 : (ρ*a+nb)*a ≤ (ρ*a+nb)*a+fq := Nat.le_add_right _ _
  have h3 : ρ*a ≤ ρ*a+nb := Nat.le_add_right _ _
  have h4 : ρ*m ≤ ρ*m+wg := Nat.le_add_right _ _
  have hgt := lfG_gate_lt B ρ m wg hρ hg
  have hBm : B*m ≤ Bnd := by
    show B*m ≤ B*(a*a*(m*m))
    apply Nat.mul_le_mul_left
    nlinarith [Nat.mul_le_mul ha1 ha1, Nat.mul_le_mul hm hm]
  have hmm : m ≤ Bnd := by nlinarith
  have haa : a ≤ Bnd := by
    show a ≤ B*(a*a*(m*m))
    nlinarith [Nat.mul_le_mul ha1 ha1, Nat.mul_le_mul hm hm, Nat.mul_le_mul (Nat.mul_le_mul ha1 ha1) (Nat.mul_le_mul hm hm)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hmm, haa, hidx⟩ <;> omega

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawFillLeafG` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Raw fill leaf, block G: the table reads and the result
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

/-- Registers `1 = M`, `2 = k`, `5 = bt`, `6 = gt`, `14 = p2`, `23 = nr`, `30 = ok`, `48 = ρ`,
`50 = nb`, `55`, `56`, `57`, `72 = fq`. Result in register `0`. -/
def lfGBlock : Stmt :=
  .ite (v 30 =' k 1)
    (.set 74 (M (v 14 +' v 1)) ;; .set 75 (M (v 14 +' v 2)) ;;
     .set 76 (v 48 *' v 74 +' v 57) ;; .set 77 (M (v 6 +' v 76 +' k 1)) ;;
     .set 78 ((v 48 *' v 75 +' v 50) *' v 75 +' v 72) ;;
     .set 79 (v 78 *' v 74 *' v 74 +' v 55 +' v 74 *' v 56) ;;
     .set 80 (M (v 5 +' v 79 +' k 1)) ;; .set 81 (M (v 14 +' v 23)) ;;
     .set 0 (v 77 *' v 81 *' v 80))
    (.set 0 (k 0))

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem lfGBlock_iends {σ : State} {r : Set ℤ} {W M k bt gt p2 nr B nb fq wa wb wg : ℕ}
    (l1 : σ.loc 1 = M) (l2 : σ.loc 2 = k) (l5 : σ.loc 5 = bt) (l6 : σ.loc 6 = gt)
    (l14 : σ.loc 14 = p2) (l23 : σ.loc 23 = nr) (l50 : σ.loc 50 = nb) (l72 : σ.loc 72 = fq)
    (l55 : σ.loc 55 = wa) (l56 : σ.loc 56 = wb) (l57 : σ.loc 57 = wg)
    (hMW : M ≤ W) (hkW : k ≤ W) (hnrW : nr ≤ W)
    (hnb : σ.loc 30 = 1 → nb < 2^k) (hfq : fq < 2^k) (hwa : wa < 2^M) (hwb : wb < 2^M) (hwg : wg < 2^M)
    (hρ : σ.loc 30 = 1 → ∃ ρ : ℕ, σ.loc 48 = ρ ∧ ρ < B)
    (hP2 : ∀ t ≤ W, σ.mem (p2+t) = ((2^t : ℕ) : ℤ))
    (hlP : ∀ t ≤ W, ((p2+t : ℕ) : ℤ) ∈ r) (hsP : p2+W < lim.space)
    (hGl : ∀ c < B*2^M, ((gt+1+c : ℕ) : ℤ) ∈ r) (hGs : gt+1+B*2^M ≤ lim.space)
    (hGb : ∀ c < B*2^M, σ.mem (gt+1+c) = 0 ∨ σ.mem (gt+1+c) = 1)
    (hBl : ∀ c < B*(2^k*2^k*(2^M*2^M)), ((bt+1+c : ℕ) : ℤ) ∈ r)
    (hBs : bt+1+B*(2^k*2^k*(2^M*2^M)) ≤ lim.space)
    (hBb : ∀ c < B*(2^k*2^k*(2^M*2^M)), |σ.mem (bt+1+c)| ≤ ((2^k : ℕ) : ℤ))
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw64 : 64 ≤ lim.word)
    (hbig : ((4^W : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d lfGBlock σ r 300 fun σ' r' =>
      σ'.mem = σ.mem ∧ r' = r ∧
      (σ.loc 30 = 1 → ∃ ρ : ℕ, ρ < B ∧ σ.loc 48 = ρ ∧
        σ'.loc 0 = σ.mem (gt+1+(ρ*2^M+wg)) * ((2^nr : ℕ) : ℤ) *
          σ.mem (bt+1+(((ρ*2^k+nb)*2^k+fq)*(2^M*2^M)+(wa+2^M*wb)))) ∧
      (σ.loc 30 ≠ 1 → σ'.loc 0 = 0) ∧ |σ'.loc 0| ≤ ((4^W : ℕ) : ℤ) := by
  have hb4 : ((2^nr : ℕ) : ℤ) * ((2^k : ℕ) : ℤ) ≤ ((4^W : ℕ) : ℤ) := by
    have : 2^nr*2^k ≤ 4^W := by
      calc 2^nr*2^k ≤ 2^W*2^W := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hnrW)
            (Nat.pow_le_pow_right (by norm_num) hkW)
        _ = 4^W := by rw [← mul_pow]; norm_num
    exact_mod_cast this
  unfold lfGBlock
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]; omega) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
    (by simp [Cond.cost])
  · intro hc
    have h30 : σ.loc 30 = 1 := by simpa [Cond.Holds, Expr.val] using hc
    obtain ⟨ρ, hρ48, hρB⟩ := hρ h30
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩ :=
      lfG_chain B ρ (2^k) (2^M) nb fq wa wb wg hρB (hnb h30) hfq hwa hwb hwg
    have hBw : ((B*(2^k*2^k*(2^M*2^M)) : ℕ) : ℤ) ≤ lim.word := by
      have : ((B*(2^k*2^k*(2^M*2^M)) : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (by omega : B*(2^k*2^k*(2^M*2^M)) ≤ lim.space)
      linarith
    have hGt := lfG_gate_lt B ρ (2^M) wg hρB hwg
    have hMs : p2+M < lim.space := by omega
    have hks : p2+k < lim.space := by omega
    have hGA : gt+1+(ρ*2^M+wg) < lim.space := by omega
    have hBA : bt+1+(((ρ*2^k+nb)*2^k+fq)*(2^M*2^M)+(wa+2^M*wb)) < lim.space := by omega
    have hP2M := hP2 M hMW
    have hP2k := hP2 k hkW
    have hP2n := hP2 nr hnrW
    -- casts of the chain
    have z : ∀ n : ℕ, n ≤ B*(2^k*2^k*(2^M*2^M)) → (n : ℤ) ≤ lim.word := fun n hn => by
      have : (n : ℤ) ≤ ((B*(2^k*2^k*(2^M*2^M)) : ℕ) : ℤ) := by exact_mod_cast hn
      linarith
    have zc1 := z _ c1
    have zc2 := z _ c2
    have zc3 := z _ c3
    have zc4 := z _ c4
    have zc5 := z _ c5
    have zc6 := z _ c6
    have zc7 := z _ c7
    have zc8 := z _ c8
    have zc9 := z _ c9
    have zc10 := z _ c10
    have zc11 := z _ c11
    have zc12 := z _ c12
    have zc13 := z _ c13.le
    push_cast at zc1 zc2 zc3 zc4 zc5 zc6 zc7 zc8 zc9 zc10 zc11 zc12 zc13
    have n1 : (0:ℤ) ≤ ρ*2^M := by positivity
    have n2 : (0:ℤ) ≤ ρ*2^k := by positivity
    have n3 : (0:ℤ) ≤ (ρ*2^k+nb)*2^k := by positivity
    have n4 : (0:ℤ) ≤ ((ρ*2^k+nb)*2^k+fq)*2^M := by positivity
    have n5 : (0:ℤ) ≤ ((ρ*2^k+nb)*2^k+fq)*2^M*2^M := by positivity
    have n6 : (0:ℤ) ≤ 2^M*wb := by positivity
    have n7 : (0:ℤ) ≤ wg := by positivity
    have n8 : (0:ℤ) ≤ nb := by positivity
    have n9 : (0:ℤ) ≤ fq := by positivity
    have n10 : (0:ℤ) ≤ wa := by positivity
    have n11 : (0:ℤ) ≤ ρ*2^M+wg := by positivity
    have n12 : (0:ℤ) ≤ (ρ*2^k+nb) := by positivity
    have n13 : (0:ℤ) ≤ ((ρ*2^k+nb)*2^k+fq) := by positivity
    have n14 : (0:ℤ) ≤ ((ρ*2^k+nb)*2^k+fq)*2^M*2^M+wa := by positivity
    have n15 : (0:ℤ) ≤ ((ρ*2^k+nb)*2^k+fq)*2^M*2^M+wa+2^M*wb := by positivity
    refine IEnds.loadSum (x := 74) (a := 14) (b := 1) (p2+M) (by rw [l14, l1]; push_cast; ring) hMs hsw
      (hlP M hMW) (by simp [Expr.cost]) ?_
    rw [hP2M]
    refine IEnds.loadSum (x := 75) (a := 14) (b := 2) (p2+k)
      (by simp [Function.update_apply, l14, l2] <;> (push_cast; ring)) hks hsw (hlP k hkW)
      (by simp [Expr.cost]) ?_
    rw [hP2k]
    refine IEnds.setAtThen' ((ρ*2^M+wg : ℕ) : ℤ) ?_
      (by simp [Expr.val, Op.eval, Function.update_apply, hρ48, l57]) (reads_reg rfl) (by simp [Expr.cost]) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, abs_le, true_and]
      simp [Function.update_apply, hρ48, l57]
      and_intros <;> linarith
    refine IEnds.loadSum1 (x := 77) (a := 6) (b := 76) (gt+1+(ρ*2^M+wg))
      (by simp [Function.update_apply, l6] <;> (push_cast; ring)) hGA hsw (hGl _ hGt) (by omega)
      (by simp [Expr.cost]) ?_
    generalize hGv : σ.mem (gt+1+(ρ*2^M+wg)) = gate
    refine IEnds.setAtThen' ((((ρ*2^k+nb)*2^k+fq : ℕ)) : ℤ) ?_
      (by simp [Expr.val, Op.eval, Function.update_apply, hρ48, l50, l72] <;> (push_cast; ring))
      (reads_reg rfl) (by simp [Expr.cost]) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, abs_le, true_and]
      simp [Function.update_apply, hρ48, l50, l72]
      and_intros <;> linarith
    refine IEnds.setAtThen' ((((((ρ*2^k+nb)*2^k+fq)*(2^M*2^M)+(wa+2^M*wb) : ℕ))) : ℤ) ?_
      (by simp [Expr.val, Op.eval, Function.update_apply, l55, l56] <;> (push_cast; ring))
      (reads_reg rfl) (by simp [Expr.cost]) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, abs_le, true_and]
      simp [Function.update_apply, l55, l56]
      and_intros <;> linarith
    refine IEnds.loadSum1 (x := 80) (a := 5) (b := 79)
      (bt+1+(((ρ*2^k+nb)*2^k+fq)*(2^M*2^M)+(wa+2^M*wb)))
      (by simp [Function.update_apply, l5] <;> (push_cast; ring)) hBA hsw (hBl _ c13) (by omega)
      (by simp [Expr.cost]) ?_
    generalize hBv : σ.mem (bt+1+(((ρ*2^k+nb)*2^k+fq)*(2^M*2^M)+(wa+2^M*wb))) = band
    have hband := hBb _ c13
    rw [hBv] at hband
    have hn1 : nr < lim.space := by omega
    refine IEnds.loadSum (x := 81) (a := 14) (b := 23) (p2+nr)
      (by simp [Function.update_apply, l14, l23] <;> (push_cast; ring)) (by omega) hsw (hlP nr hnrW)
      (by simp [Expr.cost]) ?_
    rw [hP2n]
    have hgate := hGb _ hGt
    rw [hGv] at hgate
    have hb2 : ((2^nr : ℕ) : ℤ) * |band| ≤ ((4^W : ℕ) : ℤ) := by
      calc ((2^nr : ℕ) : ℤ) * |band| ≤ ((2^nr : ℕ) : ℤ) * ((2^k : ℕ) : ℤ) :=
            mul_le_mul_of_nonneg_left hband (by positivity)
        _ ≤ _ := hb4
    refine IEnds.set (e := v 77 *' v 81 *' v 80) (x := 0) ?_ (reads_reg rfl) (by simp [Expr.cost]) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, abs_le, true_and]
      simp [Function.update_apply]
      have hab : |((2^nr : ℕ) : ℤ) * band| ≤ ((4^W : ℕ) : ℤ) := by
        rw [abs_mul, abs_of_nonneg (by positivity)]; exact hb2
      have hp1 : ((2^nr : ℕ) : ℤ) ≤ ((4^W : ℕ) : ℤ) := by
        have : (1:ℤ) ≤ ((2^k : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
        exact le_trans (le_mul_of_one_le_right (by positivity) this) hb4
      obtain ⟨hab1, hab2⟩ := abs_le.mp hab
      push_cast at hab1 hab2 hp1 hbig
      have p0 : (0:ℤ) < 2^nr := by positivity
      rcases hgate with h | h <;> rw [h] <;> simp <;> and_intros <;> linarith
    · have hab : |((2^nr : ℕ) : ℤ) * band| ≤ ((4^W : ℕ) : ℤ) := by
        rw [abs_mul, abs_of_nonneg (by positivity)]; exact hb2
      have hp1 : ((2^nr : ℕ) : ℤ) ≤ ((4^W : ℕ) : ℤ) := by
        have : (1:ℤ) ≤ ((2^k : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
        exact le_trans (le_mul_of_one_le_right (by positivity) this) hb4
      have hfin : |gate * ((2^nr : ℕ) : ℤ) * band| ≤ ((4^W : ℕ) : ℤ) := by
        rcases hgate with h | h <;> rw [h]
        · simp
        · simpa [abs_mul, mul_comm] using hab
      refine ⟨rfl, rfl, fun _ => ⟨ρ, hρB, hρ48, by simp [Function.update_apply, hGv, hBv]⟩,
        fun h => absurd h30 h, ?_⟩
      simpa [Function.update_apply] using hfin

  · intro hc
    have h30 : σ.loc 30 ≠ 1 := fun h => hc (by simp [Cond.Holds, Expr.val, h])
    refine IEnds.set (by simp [Expr.Safe]; omega) (reads_reg rfl) (by simp [Expr.cost]) ?_
    refine ⟨rfl, rfl, fun h => absurd h h30, fun _ => by simp [Expr.val], ?_⟩
    simp [Expr.val]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawFillLeafP` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Raw fill leaf, block P: the prefetch of the prep header and the state addresses
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

/-- `13 = W`, `14..19 = M(pr..pr+5)` (`16` unused), `20, 21, 22 = st+W, st+2W, st+3W`. -/
def lfPBlock : Stmt :=
  .set 13 (v 1 +' v 2) ;;
  .set 14 (M (v 11)) ;; .set 15 (M (v 11 +' k 1)) ;; .set 17 (M (v 11 +' k 3)) ;;
  .set 18 (M (v 11 +' k 4)) ;; .set 19 (M (v 11 +' k 5)) ;;
  .set 20 (v 12 +' v 13) ;; .set 21 (v 12 +' v 13 +' v 13) ;; .set 22 (v 12 +' v 13 +' v 13 +' v 13)

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem lfPBlock_iends {σ : State} {r : Set ℤ} {M k pr st p2 pn sv rg nR : ℕ}
    (l1 : σ.loc 1 = M) (l2 : σ.loc 2 = k) (l11 : σ.loc 11 = pr) (l12 : σ.loc 12 = st)
    (hp0 : σ.mem pr = p2) (hp1 : σ.mem (pr+1) = pn) (hp3 : σ.mem (pr+3) = sv)
    (hp4 : σ.mem (pr+4) = rg) (hp5 : σ.mem (pr+5) = nR)
    (hlp : ∀ i < 6, ((pr+i : ℕ) : ℤ) ∈ r) (hsp : pr+6 ≤ lim.space)
    (hst : st+3*(M+k) ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw64 : 64 ≤ lim.word)
    (hp2w : (p2 : ℤ) ≤ lim.word) (hpnw : (pn : ℤ) ≤ lim.word) (hsvw : (sv : ℤ) ≤ lim.word)
    (hrgw : (rg : ℤ) ≤ lim.word) (hnRw : (nR : ℤ) ≤ lim.word) (hMk : ((M+k : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d lfPBlock σ r 100 fun σ' r' =>
      σ'.mem = σ.mem ∧ r' = r ∧ σ'.loc 13 = ((M+k : ℕ) : ℤ) ∧ σ'.loc 14 = p2 ∧ σ'.loc 15 = pn ∧
      σ'.loc 17 = sv ∧ σ'.loc 18 = rg ∧ σ'.loc 19 = nR ∧ σ'.loc 20 = ((st+(M+k) : ℕ) : ℤ) ∧
      σ'.loc 21 = ((st+2*(M+k) : ℕ) : ℤ) ∧ σ'.loc 22 = ((st+3*(M+k) : ℕ) : ℤ) ∧
      ∀ y, (y < 13 ∨ 23 ≤ y ∨ y = 16) → σ'.loc y = σ.loc y := by
  have hMk0 : (0:ℤ) ≤ ((M+k : ℕ) : ℤ) := by positivity
  have hst0 : (0:ℤ) ≤ st := by positivity
  have hstw : ((st+3*(M+k) : ℕ) : ℤ) ≤ lim.word := by
    have : ((st+3*(M+k) : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hst
    linarith
  unfold lfPBlock
  refine IEnds.setAtThen' ((M+k : ℕ) : ℤ) ?_ (by simp [Expr.val, Op.eval, l1, l2])
    (reads_reg rfl) (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, l1, l2, abs_le, true_and]
    push_cast at hMk ⊢
    and_intros <;> linarith
  refine IEnds.loadReg (x := 14) (a := 11) pr (by simp [Function.update_apply, l11]) (by omega)
    (by simpa using hlp 0 (by norm_num)) (by simp [Expr.cost]) ?_
  refine IEnds.loadAddK (x := 15) (a := 11) (c := 1) (pr+1) (by simp [Function.update_apply, l11])
    (by omega) hsw (by simpa using hlp 1 (by norm_num)) (by norm_num; omega) (by simp [Expr.cost]) ?_
  refine IEnds.loadAddK (x := 17) (a := 11) (c := 3) (pr+3) (by simp [Function.update_apply, l11])
    (by omega) hsw (by simpa using hlp 3 (by norm_num)) (by norm_num; omega) (by simp [Expr.cost]) ?_
  refine IEnds.loadAddK (x := 18) (a := 11) (c := 4) (pr+4) (by simp [Function.update_apply, l11])
    (by omega) hsw (by simpa using hlp 4 (by norm_num)) (by norm_num; omega) (by simp [Expr.cost]) ?_
  refine IEnds.loadAddK (x := 19) (a := 11) (c := 5) (pr+5) (by simp [Function.update_apply, l11])
    (by omega) hsw (by simpa using hlp 5 (by norm_num)) (by norm_num; omega) (by simp [Expr.cost]) ?_
  rw [hp0, hp1, hp3, hp4, hp5]
  refine IEnds.setAtThen' ((st+(M+k) : ℕ) : ℤ) ?_
    (by simp [Expr.val, Op.eval, Function.update_apply, l12] <;> (push_cast; ring))
    (reads_reg rfl) (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, abs_le, true_and]
    simp [Function.update_apply, l12]
    push_cast at hstw ⊢
    and_intros <;> linarith
  refine IEnds.setAtThen' ((st+2*(M+k) : ℕ) : ℤ) ?_
    (by simp [Expr.val, Op.eval, Function.update_apply, l12] <;> (push_cast; ring))
    (reads_reg rfl) (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, abs_le, true_and]
    simp [Function.update_apply, l12]
    push_cast at hstw ⊢
    and_intros <;> linarith
  refine IEnds.set (e := v 12 +' v 13 +' v 13 +' v 13) (x := 22) ?_ (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, abs_le, true_and]
    simp [Function.update_apply, l12]
    push_cast at hstw ⊢
    and_intros <;> linarith
  refine ⟨by simp, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun y hy => ?_⟩
  all_goals try (simp [Function.update_apply, l12]; done)
  all_goals try (simp [Function.update_apply, l12]; push_cast; ring; done)
  all_goals try (simp only [Function.update_apply]; split_ifs <;> first | omega | rfl)

end
end
end Frontier
end APSPResearch
end

/-! ### merged from `FrontierL2_Build_BKVecRawFillLeafEScan` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Raw fill leaf, block E (scan): the normal bits of the private block's outer sites

The outer sites of the private block `Q` are its complement, listed in descending site order
(`retainedIndices`). The scan walks the sites `t = W-1-u` downwards and counts the letters `< 2`
(the non-private ones); a letter `1` adds `2^count`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

/-- Registers `13 = W`, `14 = p2`, `20 = sN`; `50 = nb`, `52 = count`; `51` loop; `53`, `54` temps. -/
def lfEBody2 : Stmt :=
  .set 53 (v 13 -' v 51 -' k 1) ;; .set 54 (M (v 20 +' v 53)) ;; .set 53 (M (v 14 +' v 52)) ;;
  .ite (v 54 =' k 1) (.set 50 (v 50 +' v 53)) .skip ;;
  .ite (v 54 <' k 2) (.set 52 (v 52 +' k 1)) .skip

def lfEBlock2 : Stmt :=
  .set 50 (k 0) ;; .set 52 (k 0) ;; Stmt.for 51 (v 13) lfEBody2 ;;
  .ite (v 52 =' v 2) .skip (.set 30 (k 0))

/-- The scan state after `u` sites: `(count, nb)`. -/
def lfNbRec (μ : ℕ → ℤ) (sN W : ℕ) : ℕ → ℕ × ℤ
  | 0 => (0, 0)
  | u+1 =>
    ((lfNbRec μ sN W u).1 + (if μ (sN+(W-1-u)) < 2 then 1 else 0),
      (lfNbRec μ sN W u).2 + (if μ (sN+(W-1-u)) = 1 then ((2^(lfNbRec μ sN W u).1 : ℕ) : ℤ) else 0))

theorem lfNbRec_bounds (μ : ℕ → ℤ) (sN W : ℕ) (u : ℕ) :
    (lfNbRec μ sN W u).1 ≤ u ∧ 0 ≤ (lfNbRec μ sN W u).2 ∧
      (lfNbRec μ sN W u).2 ≤ ((2^(lfNbRec μ sN W u).1 : ℕ) : ℤ) - 1 := by
  induction u with
  | zero => simp [lfNbRec]
  | succ u ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hp : (0:ℤ) < ((2^(lfNbRec μ sN W u).1 : ℕ) : ℤ) := by positivity
    simp only [lfNbRec]
    by_cases hv : μ (sN+(W-1-u)) = 1
    · have hl : μ (sN+(W-1-u)) < 2 := by omega
      rw [if_pos hl, if_pos hv]
      refine ⟨by omega, by positivity, ?_⟩
      rw [pow_succ]; push_cast at h3 hp ⊢; linarith
    · by_cases hl : μ (sN+(W-1-u)) < 2
      · rw [if_pos hl, if_neg hv]
        refine ⟨by omega, by simpa using h2, ?_⟩
        rw [pow_succ]; push_cast at h3 hp ⊢; linarith
      · rw [if_neg hl, if_neg hv]
        exact ⟨by omega, by simpa using h2, by simpa using h3⟩

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem lfEBody2_iends {σ : State} {r : Set ℤ} {W p2 sN j : ℕ}
    (l13 : σ.loc 13 = W) (l14 : σ.loc 14 = p2) (l20 : σ.loc 20 = sN) (l51 : σ.loc 51 = j)
    (hj : j < W) (hmem : ∀ t < W, ∃ a : ℤ, a < 4 ∧ σ.mem (sN+t) = a)
    (hlN : ((sN+(W-1-j) : ℕ) : ℤ) ∈ r) (hsN : sN+(W-1-j) < lim.space)
    (hP2 : ∀ t ≤ W, σ.mem (p2+t) = ((2^t : ℕ) : ℤ))
    (hlP : ∀ t ≤ W, ((p2+t : ℕ) : ℤ) ∈ r) (hsP : ∀ t ≤ W, p2+t < lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw64 : 64 ≤ lim.word)
    (hbig : ((2^W : ℕ) : ℤ) ≤ lim.word)
    {c : ℕ} {n : ℤ} (l52 : σ.loc 52 = c) (l50 : σ.loc 50 = n)
    (hc : c = (lfNbRec σ.mem sN W j).1) (hn : n = (lfNbRec σ.mem sN W j).2) :
    IEnds lim P d lfEBody2 σ r 120 fun σ' r' =>
      σ'.mem = σ.mem ∧ r' = r ∧ σ'.loc 51 = j ∧
      σ'.loc 52 = ((lfNbRec σ.mem sN W (j+1)).1 : ℕ) ∧ σ'.loc 50 = (lfNbRec σ.mem sN W (j+1)).2 ∧
      ∀ y, (y < 50 ∨ 55 ≤ y) → σ'.loc y = σ.loc y := by
  obtain ⟨hb1, hb2, hb3⟩ := lfNbRec_bounds σ.mem sN W j
  rw [← hc] at hb1 hb3
  rw [← hn] at hb2 hb3
  have hb2W : (2:ℤ)^W ≤ lim.word := by exact_mod_cast hbig
  have hcW : c < W := by omega
  have h2c : ((2^c : ℕ) : ℤ) + ((2^c : ℕ) : ℤ) ≤ 2^W := by
    have : 2^(c+1) ≤ 2^W := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : ((2^(c+1) : ℕ) : ℤ) ≤ ((2^W : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at this ⊢; linarith [pow_succ (2:ℤ) c]
  push_cast at hb3
  have hpc : (0:ℤ) < 2^c := by positivity
  have hWw : (W : ℤ) ≤ lim.word := by
    have : W < 2^W := Nat.lt_two_pow_self
    have : (W : ℤ) ≤ 2^W := by exact_mod_cast this.le
    linarith
  obtain ⟨a, ha4, ha⟩ := hmem (W-1-j) (by omega)
  refine IEnds.setAtThen' (((W-1-j : ℕ) : ℤ)) ?_ (by simp [Expr.val, Op.eval, l13, l51]; omega)
    (reads_reg rfl) (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, l13, l51, abs_le, true_and]
    and_intros <;> omega
  refine IEnds.loadSum (x := 54) (a := 20) (b := 53) (sN+(W-1-j))
    (by simp [Function.update_apply, l20] <;> (push_cast; ring)) hsN hsw hlN (by simp [Expr.cost]) ?_
  rw [ha]
  refine IEnds.loadSum (x := 53) (a := 14) (b := 52) (p2+c)
    (by simp [Function.update_apply, l14, l52]) (hsP c hcW.le) hsw (hlP c hcW.le) (by simp [Expr.cost]) ?_
  rw [hP2 c hcW.le]
  have hstep1 : (lfNbRec σ.mem sN W (j+1)).1 = c + (if a < 2 then 1 else 0) := by
    simp only [lfNbRec, ha, hc]
  have hstep2 : (lfNbRec σ.mem sN W (j+1)).2 =
      n + (if a = 1 then ((2^c : ℕ) : ℤ) else 0) := by
    simp only [lfNbRec, ha, hc, hn]
  rw [hstep1, hstep2]
  refine IEnds.seq 40 (Q₁ := fun σ' r' => σ'.mem = σ.mem ∧ r' = r ∧
      σ'.loc 50 = n + (if a = 1 then ((2^c : ℕ) : ℤ) else 0) ∧ σ'.loc 52 = c ∧ σ'.loc 51 = j ∧
      σ'.loc 54 = a ∧ ∀ y, (y < 50 ∨ 55 ≤ y) → σ'.loc y = σ.loc y) ?_ ?_ (by simp [Expr.cost])
  · refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]; omega) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
      (by simp [Cond.cost])
    · intro hh
      have h1 : a = 1 := by simpa [Cond.Holds, Expr.val, Function.update_apply] using hh
      refine IEnds.set (by
        simp only [Expr.Safe, Expr.val, Op.eval, abs_le, true_and]
        simp [Function.update_apply, l50, l52]
        push_cast at h2c ⊢
        and_intros <;> linarith) (reads_reg rfl)
        (by simp [Expr.cost]) ?_
      refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, fun y hy => ?_⟩
      · simp [Function.update_apply, l50, h1]
      · simp [Function.update_apply, l52]
      · simp [Function.update_apply, l51]
      · simp [Function.update_apply]
      · simp only [Function.update_apply]; split_ifs <;> first | omega | rfl
    · intro hh
      have h1 : a ≠ 1 := fun h => hh (by simp [Cond.Holds, Expr.val, Function.update_apply, h])
      refine IEnds.skip ⟨rfl, rfl, ?_, ?_, ?_, ?_, fun y hy => ?_⟩
      · simp [Function.update_apply, l50, h1]
      · simp [Function.update_apply, l52]
      · simp [Function.update_apply, l51]
      · simp [Function.update_apply]
      · simp only [Function.update_apply]; split_ifs <;> first | omega | rfl
  · rintro σ1 r1 ⟨hm1, hr1, h50, h52, h51, h54, hfr⟩
    subst hr1
    refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]; omega) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
      (by simp [Cond.cost])
    · intro hh
      have h1 : a < 2 := by simpa [Cond.Holds, Expr.val, h54] using hh
      refine IEnds.set (by
        simp only [Expr.Safe, Expr.val, Op.eval, abs_le, true_and, h52]
        push_cast; and_intros <;> linarith) (reads_reg rfl) (by simp [Expr.cost]) ?_
      refine ⟨hm1, rfl, by simp [h51], ?_, ?_, fun y hy => ?_⟩
      · simp [h52, h1]
      · simp [Function.update_apply, h50, h1]
      · simp only [Function.update_apply]; split_ifs with hy2
        · omega
        · exact hfr y hy
    · intro hh
      have h1 : ¬ a < 2 := fun h => hh (by simp [Cond.Holds, Expr.val, h54, h])
      refine IEnds.skip ⟨hm1, rfl, h51, ?_, ?_, hfr⟩
      · simp [h52, h1]
      · simp [h50, h1]

theorem lfEBlock2_iends {σ : State} {r : Set ℤ} {W k p2 sN : ℕ}
    (l2 : σ.loc 2 = k) (l13 : σ.loc 13 = W) (l14 : σ.loc 14 = p2) (l20 : σ.loc 20 = sN)
    (hmem : ∀ t < W, ∃ a : ℤ, a < 4 ∧ σ.mem (sN+t) = a)
    (hlN : ∀ t < W, ((sN+t : ℕ) : ℤ) ∈ r) (hsN : ∀ t < W, sN+t < lim.space)
    (hP2 : ∀ t ≤ W, σ.mem (p2+t) = ((2^t : ℕ) : ℤ))
    (hlP : ∀ t ≤ W, ((p2+t : ℕ) : ℤ) ∈ r) (hsP : ∀ t ≤ W, p2+t < lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw64 : 64 ≤ lim.word)
    (hbig : ((2^W : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d lfEBlock2 σ r (140*W+80) fun σ' r' =>
      σ'.mem = σ.mem ∧ r' = r ∧ σ'.loc 50 = (lfNbRec σ.mem sN W W).2 ∧
      σ'.loc 52 = ((lfNbRec σ.mem sN W W).1 : ℕ) ∧
      σ'.loc 30 = (if ((lfNbRec σ.mem sN W W).1 : ℤ) = (k : ℤ) then σ.loc 30 else 0) ∧
      ∀ y, ((y < 50 ∨ 55 ≤ y) ∧ y ≠ 30) → σ'.loc y = σ.loc y := by
  have hWw : (W : ℤ) ≤ lim.word := by
    have : W < 2^W := Nat.lt_two_pow_self
    have : (W : ℤ) ≤ ((2^W : ℕ) : ℤ) := by exact_mod_cast this.le
    linarith
  unfold lfEBlock2
  refine IEnds.setAtThen' 0 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  refine IEnds.setAtThen' 0 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  refine IEnds.seq (W*(1+120+7)+6) (Q₁ := fun σ' r' => σ'.mem = σ.mem ∧ r' = r ∧
    σ'.loc 50 = (lfNbRec σ.mem sN W W).2 ∧ σ'.loc 52 = ((lfNbRec σ.mem sN W W).1 : ℕ) ∧
    ∀ y, (y < 50 ∨ 55 ≤ y) → σ'.loc y = σ.loc y) ?_ ?_ (by simp [Expr.cost]; omega)
  · have key := IEnds.readLoop (lim := lim) (P := P) (d := d)
      (σ := ⟨Function.update (Function.update σ.loc 50 0) 52 0, σ.mem⟩)
      (r := r) (i := 51) (kr := 13) (body := lfEBody2) (n := W) (Tb := 120) (T := W*(1+120+7)+6)
      (fun j L => L 50 = (lfNbRec σ.mem sN W j).2 ∧ L 52 = ((lfNbRec σ.mem sN W j).1 : ℕ) ∧
        ∀ y, (y < 50 ∨ 55 ≤ y) → L y = σ.loc y)
      (by norm_num) ?_ ?_ ?_ hWw ?_ (le_refl _)
    · refine key.mono (le_refl _) ?_
      rintro σ' r' ⟨hm, hr, hi, h50, h52, hfr⟩
      exact ⟨hm, hr, h50, h52, hfr⟩
    · rintro j L v ⟨h1, h2, h4⟩
      refine ⟨by simpa using h1, by simpa using h2, fun y hy => ?_⟩
      simp only [Function.update_apply]
      split_ifs with h
      · omega
      · exact h4 y hy
    · rintro j L ⟨-, -, h4⟩
      rw [h4 13 (by omega), l13]
    · simp [lfNbRec]
      intro y hy
      simp only [Function.update_apply]
      split_ifs <;> first | omega | rfl
    · intro j hj σ' hm hj51 ⟨h1, h2, h4⟩
      have e13 : σ'.loc 13 = W := by rw [h4 13 (by omega), l13]
      have e14 : σ'.loc 14 = p2 := by rw [h4 14 (by omega), l14]
      have e20 : σ'.loc 20 = sN := by rw [h4 20 (by omega), l20]
      have hm' : σ'.mem = σ.mem := hm
      have := lfEBody2_iends (P := P) (d := d) (σ := σ') (r := r) (W := W) (p2 := p2) (sN := sN)
        (j := j) e13 e14 e20 hj51 hj (by rw [hm']; exact hmem)
        (by have := hlN (W-1-j) (by omega); rwa [show sN+(W-1-j) = sN+(W-1-j) from rfl] at this)
        (hsN _ (by omega)) (by rw [hm']; exact hP2) hlP hsP hsw hw64 hbig
        (c := (lfNbRec σ.mem sN W j).1) (n := (lfNbRec σ.mem sN W j).2) (by rw [h2]) (by rw [h1])
        (by rw [hm']) (by rw [hm'])
      refine this.mono (by omega) ?_
      rintro σ'' r'' ⟨hm'', hr'', hj'', h52', h50', hfr'⟩
      refine ⟨by rw [hm'', hm'], hr'', hj'', by rw [h50', hm'], by rw [h52', hm'], fun y hy => ?_⟩
      rw [hfr' y hy, h4 y hy]
  · rintro σ1 r1 ⟨hm1, hr1, h50, h52, hfr⟩
    subst hr1
    have h2' : σ1.loc 2 = k := by rw [hfr 2 (by omega), l2]
    have h30 : σ1.loc 30 = σ.loc 30 := hfr 30 (by omega)
    refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
      (by simp [Cond.cost] <;> omega)
    · intro hh
      have h1 : ((lfNbRec σ.mem sN W W).1 : ℤ) = k := by
        simpa [Cond.Holds, Expr.val, h52, h2'] using hh
      refine IEnds.skip ⟨hm1, rfl, h50, h52, ?_, fun y hy => hfr y hy.1⟩
      rw [if_pos h1, h30]
    · intro hh
      have h1 : ¬ ((lfNbRec σ.mem sN W W).1 : ℤ) = k := fun h => hh (by simp [Cond.Holds, Expr.val, h52, h2', h])
      refine IEnds.set (by simp [Expr.Safe]; omega) (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
      refine ⟨hm1, rfl, by simp [Function.update_apply, h50], by simp [Function.update_apply, h52],
        by simp [Function.update_apply, h1], fun y hy => ?_⟩
      simp only [Function.update_apply]
      split_ifs with h
      · omega
      · exact hfr y hy.1

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawFillLeafRunDefs` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Raw fill leaf run: the memory facts and the sequencing helper
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- Sequencing with times that add. -/
theorem IEnds.seqM {σ : State} {r : Set ℤ} {s₁ s₂ : Stmt} {Q : State → Set ℤ → Prop}
    (T₁ T₂ : ℕ) {Q₁ : State → Set ℤ → Prop} (h₁ : IEnds lim P d s₁ σ r T₁ Q₁)
    (h₂ : ∀ σ' r', Q₁ σ' r' → IEnds lim P d s₂ σ' r' T₂ Q) :
    IEnds lim P d (s₁ ;; s₂) σ r (T₁+T₂) Q :=
  IEnds.seq T₁ h₁ (fun σ' r' h => (h₂ σ' r' h).mono (by omega) (fun _ _ h => h)) (by omega)

end

/-- The memory facts the leaf program reads, with `W = M+k`, state at `st`, prep tables `p2`, `sv`,
`rg`, sorted masks at `sc`, gates at `gt`, bands at `bt`. -/
structure LfFacts (lim : Limits) (mem : ℕ → ℤ) (r : Set ℤ)
    (M k W sc B bt gt pr st p2 sv rg nR : ℕ) : Prop where
  hW : M+k = W
  hsw : (lim.space : ℤ) ≤ lim.word
  hw64 : 64 ≤ lim.word
  hbig : ((4^(W+1) : ℕ) : ℤ) ≤ lim.word
  hdr0 : ∃ pn : ℕ, (pn : ℤ) ≤ lim.word ∧ mem pr = p2 ∧ mem (pr+1) = pn ∧ mem (pr+3) = sv ∧ mem (pr+4) = rg ∧ mem (pr+5) = nR
  hlpr : ∀ z, pr ≤ z → z < pr+6 → (z : ℤ) ∈ r
  hspr : pr+6 ≤ lim.space
  hP2 : ∀ t ≤ W, mem (p2+t) = ((2^t : ℕ) : ℤ)
  hlP2 : ∀ z, p2 ≤ z → z < p2+W+1 → (z : ℤ) ∈ r
  hsP2 : p2+W < lim.space
  hlSt : ∀ z, st ≤ z → z < st+4*W+M → (z : ℤ) ∈ r
  hsSt : st+4*W+M ≤ lim.space
  hNa : ∀ t < W, ∃ a : ℤ, a < 4 ∧ mem (st+W+t) = a
  hbits : ∀ q < W+M, mem (st+3*W+q) = 0 ∨ mem (st+3*W+q) = 1
  hsvb : ∀ q < M, (mem (sv+q) = 0 ∨ mem (sv+q) = 1) ∧ (mem (sv+M+q) = 0 ∨ mem (sv+M+q) = 1)
  hlSv : ∀ z, sv ≤ z → z < sv+2*M → (z : ℤ) ∈ r
  hsSv : sv+2*M ≤ lim.space
  hlR : ∀ z, rg ≤ z → z < rg+nR*(W+2) → (z : ℤ) ∈ r
  hsR : rg+nR*(W+2) ≤ lim.space
  hlS : ∀ j < B, ((sc+j : ℕ) : ℤ) ∈ r
  hsS : sc+B ≤ lim.space
  hBlt : B < 2^(W+1)
  hmono : ∀ i j, i < j → j < B → mem (sc+i) < mem (sc+j)
  hGl : ∀ c < B*2^M, ((gt+1+c : ℕ) : ℤ) ∈ r
  hGs : gt+1+B*2^M ≤ lim.space
  hGb : ∀ c < B*2^M, mem (gt+1+c) = 0 ∨ mem (gt+1+c) = 1
  hBl : ∀ c < B*(2^k*2^k*(2^M*2^M)), ((bt+1+c : ℕ) : ℤ) ∈ r
  hBs : bt+1+B*(2^k*2^k*(2^M*2^M)) ≤ lim.space
  hBb : ∀ c < B*(2^k*2^k*(2^M*2^M)), |mem (bt+1+c)| ≤ ((2^k : ℕ) : ℤ)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawFillLeafRun1` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Raw fill leaf run, stage 1: prefetch, rare counts, crop test, run test, catalog search
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 8000000

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

/-- The state after stage 1. -/
def LfS1 (σ0 σ' : State) (r r' : Set ℤ) (sc B st p2 sv rg nR W : ℕ) (w run : ℤ) : Prop :=
  σ'.mem = σ0.mem ∧ r' = r ∧ (∀ y, y < 13 → σ'.loc y = σ0.loc y) ∧
  σ'.loc 13 = W ∧ σ'.loc 14 = p2 ∧ σ'.loc 17 = sv ∧ σ'.loc 20 = ((st+W : ℕ) : ℤ) ∧
  σ'.loc 22 = ((st+3*W : ℕ) : ℤ) ∧
  σ'.loc 23 = lfASumN σ0.mem (st+W) W ∧ σ'.loc 24 = lfASumO σ0.mem (st+2*W) W ∧
  σ'.loc 25 = lfASumM σ0.mem (st+W) W ∧
  ∃ cnt ≤ B, (∀ j < cnt, σ0.mem (sc+j) ≤ lfASumM σ0.mem (st+W) W) ∧
    (∀ j, cnt ≤ j → j < B → lfASumM σ0.mem (st+W) W < σ0.mem (sc+j)) ∧
    σ'.loc 48 = (cnt : ℤ) - 1 ∧
    σ'.loc 30 = (if lfBOk σ0.mem rg W (st+W) (st+2*W) nR ∧
      (if w = 1 then lfASumN σ0.mem (st+W) W - lfASumO σ0.mem (st+2*W) W
        else lfASumO σ0.mem (st+2*W) W - lfASumN σ0.mem (st+W) W) + W = run ∧
      (1 ≤ cnt ∧ σ0.mem (sc+(cnt-1)) = lfASumM σ0.mem (st+W) W) then 1 else 0)

/-- The time of stage 1. -/
def lfT1 (W nR : ℕ) : ℕ := 100+((70*W+60)+((nR*(100*W+208)+20)+(60+(200*W+400))))

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem lfRun1 {σ : State} {r : Set ℤ} {M k W sc B bt gt pr st p2 sv rg nR : ℕ} {w run : ℤ}
    (F : LfFacts lim σ.mem r M k W sc B bt gt pr st p2 sv rg nR)
    (l1 : σ.loc 1 = M) (l2 : σ.loc 2 = k) (l3 : σ.loc 3 = sc) (l4 : σ.loc 4 = B)
    (l7 : σ.loc 7 = w) (l8 : σ.loc 8 = run) (l11 : σ.loc 11 = pr) (l12 : σ.loc 12 = st) :
    IEnds lim P d (lfPBlock ;; lfABlock ;; lfBBlock ;; lfCBlock ;; lfDBlock) σ r (lfT1 W nR)
      fun σ' r' => LfS1 σ σ' r r' sc B st p2 sv rg nR W w run := by
  obtain ⟨pn, hpnw, h0, h1, h3, h4, h5⟩ := F.hdr0
  have hW := F.hW
  have hW0 : (W : ℤ) ≤ lim.word := by
    have : W < 4^(W+1) := lt_of_lt_of_le Nat.lt_two_pow_self
      (by rw [show 4 = 2^2 by rfl, ← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by omega))
    have : (W : ℤ) ≤ ((4^(W+1) : ℕ) : ℤ) := by exact_mod_cast this.le
    linarith [F.hbig]
  have h2W : 2*(W : ℤ) ≤ lim.word := by
    have : 2*W < 4^(W+1) := by
      have : 2*W < 2^(W+1) := by
        have := @Nat.lt_two_pow_self W; rw [pow_succ]; omega
      exact lt_of_lt_of_le this (Nat.pow_le_pow_left (by norm_num) _)
    have : (2*W : ℤ) ≤ ((4^(W+1) : ℕ) : ℤ) := by exact_mod_cast this.le
    linarith [F.hbig]
  have hMk : ((M+k : ℕ) : ℤ) ≤ lim.word := by rw [hW]; exact hW0
  have hp2w : (p2 : ℤ) ≤ lim.word := by
    have : (p2 : ℤ) ≤ lim.space := by exact_mod_cast (by have := F.hsP2; omega : p2 ≤ lim.space)
    linarith [F.hsw]
  have hrgw : (rg : ℤ) ≤ lim.word := by
    have : (rg : ℤ) ≤ lim.space := by exact_mod_cast (by have := F.hsR; omega : rg ≤ lim.space)
    linarith [F.hsw]
  have hnRw : (nR : ℤ) ≤ lim.word := by
    have : nR ≤ rg+nR*(W+2) := by nlinarith
    have : (nR : ℤ) ≤ lim.space := by exact_mod_cast (by have := F.hsR; omega : nR ≤ lim.space)
    linarith [F.hsw]
  have hsvw : (sv : ℤ) ≤ lim.word := by
    have : (sv : ℤ) ≤ lim.space := by exact_mod_cast (by have := F.hsSv; omega : sv ≤ lim.space)
    linarith [F.hsw]
  have hSN : ∀ t < W, st+W+t < lim.space := fun t ht => by have := F.hsSt; omega
  have hSO : ∀ t < W, st+2*W+t < lim.space := fun t ht => by have := F.hsSt; omega
  have hLN : ∀ t < W, ((st+W : ℕ) : ℤ) + (t : ℤ) ∈ r := fun t ht => by
    have := F.hlSt (st+W+t) (by omega) (by omega); push_cast at this ⊢; exact this
  have hLO : ∀ t < W, ((st+2*W : ℕ) : ℤ) + (t : ℤ) ∈ r := fun t ht => by
    have := F.hlSt (st+2*W+t) (by omega) (by omega); push_cast at this ⊢; exact this
  have hLP : ∀ t < W, ((p2 : ℤ) + (t : ℤ)) ∈ r := fun t ht => by
    have := F.hlP2 (p2+t) (by omega) (by omega); push_cast at this ⊢; exact this
  have hmaskw : ((2^W : ℕ) : ℤ) ≤ lim.word := by
    have : 2^W ≤ 4^(W+1) := le_trans (Nat.pow_le_pow_left (by norm_num) W)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
    have : ((2^W : ℕ) : ℤ) ≤ ((4^(W+1) : ℕ) : ℤ) := by exact_mod_cast this
    linarith [F.hbig]
  have hP := lfPBlock_iends (P := P) (d := d) (σ := σ) (r := r) (M := M) (k := k) (pr := pr)
    (st := st) (p2 := p2) (pn := pn) (sv := sv) (rg := rg) (nR := nR) l1 l2 l11 l12 h0 h1 h3 h4 h5
    (fun i hi => by have := F.hlpr (pr+i) (by omega) (by omega); simpa using this) F.hspr
    (by rw [hW]; have := F.hsSt; omega) F.hsw F.hw64 (by simpa using hp2w) hpnw hsvw hrgw hnRw hMk
  unfold lfT1
  refine IEnds.seqM 100 _ hP ?_
  rintro σ1 r1 ⟨hm1, hr1, e13, e14, e15, e17, e18, e19, e20, e21, e22, hfr1⟩
  subst r1
  rw [hW] at e13 e20 e21 e22
  have hP2' : ∀ t < W, σ1.mem (p2+t) = ((2^t : ℕ) : ℤ) := fun t ht => by
    rw [hm1]; exact F.hP2 t ht.le
  have hSP : ∀ t < W, p2+t < lim.space := fun t ht => by have := F.hsP2; omega
  refine IEnds.seqM _ _ (lfABlock_iends (P := P) (d := d) (σ := σ1) (r := r) (W := W)
    (sN := st+W) (sO := st+2*W) (p2 := p2) e13 e14 e20 e21 hP2' hLN hLO hLP hSN hSO hSP F.hsw
    hW0 F.hw64 hmaskw) ?_
  rintro σ2 r2 ⟨hm2, hr2, a23, a24, a25, hfr2⟩
  subst r2
  rw [hm1] at a23 a24 a25
  have g13 : σ2.loc 13 = W := by rw [hfr2 13 (by omega), e13]
  have g14 : σ2.loc 14 = p2 := by rw [hfr2 14 (by omega), e14]
  have g17 : σ2.loc 17 = sv := by rw [hfr2 17 (by omega), e17]
  have g18 : σ2.loc 18 = rg := by rw [hfr2 18 (by omega), e18]
  have g19 : σ2.loc 19 = nR := by rw [hfr2 19 (by omega), e19]
  have g20 : σ2.loc 20 = ((st+W : ℕ) : ℤ) := by rw [hfr2 20 (by omega), e20]
  have g21 : σ2.loc 21 = ((st+2*W : ℕ) : ℤ) := by rw [hfr2 21 (by omega), e21]
  have g22 : σ2.loc 22 = ((st+3*W : ℕ) : ℤ) := by rw [hfr2 22 (by omega), e22]
  have hHdr : ∀ y, y < 13 → σ2.loc y = σ.loc y := fun y hy => by
    rw [hfr2 y (by omega), hfr1 y (Or.inl hy)]
  refine IEnds.seqM _ _ (lfBBlock_iends (P := P) (d := d) (σ := σ2) (r := r) (W := W) (rg := rg)
    (sN := st+W) (sO := st+2*W) (nR := nR) g13 g18 g19 g20 g21 F.hlR F.hsR hLN hLO hSN hSO F.hsw
    F.hw64) ?_
  rintro σ3 r3 ⟨hm3, hr3, b30, hfr3⟩
  subst r3
  rw [hm2, hm1] at b30
  have c13 : σ3.loc 13 = W := by rw [hfr3 13 (by omega), g13]
  have c14 : σ3.loc 14 = p2 := by rw [hfr3 14 (by omega), g14]
  have c17 : σ3.loc 17 = sv := by rw [hfr3 17 (by omega), g17]
  have c20 : σ3.loc 20 = ((st+W : ℕ) : ℤ) := by rw [hfr3 20 (by omega), g20]
  have c22 : σ3.loc 22 = ((st+3*W : ℕ) : ℤ) := by rw [hfr3 22 (by omega), g22]
  have c23 : σ3.loc 23 = lfASumN σ.mem (st+W) W := by rw [hfr3 23 (by omega), a23]
  have c24 : σ3.loc 24 = lfASumO σ.mem (st+2*W) W := by rw [hfr3 24 (by omega), a24]
  have c25 : σ3.loc 25 = lfASumM σ.mem (st+W) W := by rw [hfr3 25 (by omega), a25]
  have c3 : σ3.loc 3 = sc := by rw [hfr3 3 (by omega), hHdr 3 (by omega), l3]
  have c4 : σ3.loc 4 = B := by rw [hfr3 4 (by omega), hHdr 4 (by omega), l4]
  have c7 : σ3.loc 7 = w := by rw [hfr3 7 (by omega), hHdr 7 (by omega), l7]
  have c8 : σ3.loc 8 = run := by rw [hfr3 8 (by omega), hHdr 8 (by omega), l8]
  have hHdr3 : ∀ y, y < 13 → σ3.loc y = σ.loc y := fun y hy => by
    rw [hfr3 y (by omega), hHdr y hy]
  refine IEnds.seqM _ _ (lfCBlock_iends (P := P) (d := d) (σ := σ3) (r := r) (W := W)
    (nr := lfASumN σ.mem (st+W) W) (orr := lfASumO σ.mem (st+2*W) W) (w := w) (run := run)
    c7 c8 c13 c23 c24 (lfASumN_nonneg _ _ _) (lfASumN_le _ _ _) (lfASumO_nonneg _ _ _)
    (lfASumO_le _ _ _) hW0 h2W F.hw64) ?_
  rintro σ4 r4 ⟨hm4, hr4, d30, hfr4⟩
  subst r4
  have h13 : σ4.loc 13 = W := by rw [hfr4 13 (by omega), c13]
  have h14 : σ4.loc 14 = p2 := by rw [hfr4 14 (by omega), c14]
  have h17 : σ4.loc 17 = sv := by rw [hfr4 17 (by omega), c17]
  have h20 : σ4.loc 20 = ((st+W : ℕ) : ℤ) := by rw [hfr4 20 (by omega), c20]
  have h22 : σ4.loc 22 = ((st+3*W : ℕ) : ℤ) := by rw [hfr4 22 (by omega), c22]
  have h23 : σ4.loc 23 = lfASumN σ.mem (st+W) W := by rw [hfr4 23 (by omega), c23]
  have h24 : σ4.loc 24 = lfASumO σ.mem (st+2*W) W := by rw [hfr4 24 (by omega), c24]
  have h25 : σ4.loc 25 = lfASumM σ.mem (st+W) W := by rw [hfr4 25 (by omega), c25]
  have h3 : σ4.loc 3 = sc := by rw [hfr4 3 (by omega), c3]
  have h4 : σ4.loc 4 = B := by rw [hfr4 4 (by omega), c4]
  have hHdr4 : ∀ y, y < 13 → σ4.loc y = σ.loc y := fun y hy => by
    rw [hfr4 y (by omega), hHdr3 y hy]
  have hS : ∀ j < B, ((sc+j : ℕ) : ℤ) ∈ r := F.hlS
  have hP2'' : ∀ t ≤ W, σ4.mem (p2+t) = ((2^t : ℕ) : ℤ) := fun t ht => by
    rw [hm4, hm3, hm2, hm1]; exact F.hP2 t ht
  have hbig2 : ((2^(W+2) : ℕ) : ℤ) ≤ lim.word := by
    have : 2^(W+2) ≤ 4^(W+1) := by
      rw [show 4 = 2^2 by rfl, ← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have : ((2^(W+2) : ℕ) : ℤ) ≤ ((4^(W+1) : ℕ) : ℤ) := by exact_mod_cast this
    linarith [F.hbig]
  have hmask1 : lfASumM σ.mem (st+W) W + 1 ≤ lim.word := by
    have := lfASumM_le σ.mem (st+W) W
    have h : ((2^W : ℕ) : ℤ) ≤ lim.word := hmaskw
    linarith
  refine (lfDBlock_iends (P := P) (d := d) (σ := σ4) (r := r) (W := W) (sc := sc) (B := B)
    (p2 := p2) (mask := lfASumM σ.mem (st+W) W) h3 h4 h13 h14 h25 (lfASumM_nonneg _ _ _) hP2''
    (fun t ht => by have := F.hlP2 (p2+t) (by omega) (by omega); simpa using this)
    (by have := F.hsP2; omega) F.hlS F.hsS F.hBlt (fun i j hij hj => by
      rw [hm4, hm3, hm2, hm1]; exact F.hmono i j hij hj) F.hsw F.hw64 hbig2 hmask1).mono
    (by omega) ?_
  rintro σ5 r5 ⟨hm5, hr5, cnt, hcB, hlow, hhigh, e30, e48, hfr5⟩
  refine ⟨?_, hr5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, cnt, hcB, ?_, ?_, e48, ?_⟩
  · exact hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
  · intro y hy; rw [hfr5 y (by omega), hHdr4 y hy]
  · rw [hfr5 13 (by omega), h13]
  · rw [hfr5 14 (by omega), h14]
  · rw [hfr5 17 (by omega), h17]
  · rw [hfr5 20 (by omega), h20]
  · rw [hfr5 22 (by omega), h22]
  · rw [hfr5 23 (by omega), h23]
  · rw [hfr5 24 (by omega), h24]
  · rw [hfr5 25 (by omega), h25]
  · intro j hj; have := hlow j hj; rwa [hm4, hm3, hm2, hm1] at this
  · intro j hj hjB; have := hhigh j hj hjB; rwa [hm4, hm3, hm2, hm1] at this
  · have hmem : σ4.mem = σ.mem := hm4.trans (hm3.trans (hm2.trans hm1))
    rw [hmem] at e30
    rw [e30, d30, b30]
    by_cases ha : lfBOk σ.mem rg W (st+W) (st+2*W) nR <;>
    by_cases hb : (if w = 1 then lfASumN σ.mem (st+W) W - lfASumO σ.mem (st+2*W) W
        else lfASumO σ.mem (st+2*W) W - lfASumN σ.mem (st+W) W) + W = run <;>
    by_cases hc : 1 ≤ cnt ∧ σ.mem (sc+(cnt-1)) = lfASumM σ.mem (st+W) W <;>
    simp [ha, hb, hc]


end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawFillLeafRun2` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Raw fill leaf run, stage 2: the outer bits, the middle indices, the frequency, the table reads
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 8000000

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

/-- The catalog rank test is a partition point: the last entry `≤ mask` equals `mask` iff `mask`
is in the table. -/
theorem lf_exists_iff {B cnt : ℕ} {s : ℕ → ℤ} {mask : ℤ} (hlow : ∀ j < cnt, s j ≤ mask)
    (hhigh : ∀ j, cnt ≤ j → j < B → mask < s j) (hcB : cnt ≤ B)
    (hmono : ∀ i j, i < j → j < B → s i < s j) :
    (1 ≤ cnt ∧ s (cnt-1) = mask) ↔ ∃ ρ < B, s ρ = mask := by
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨cnt-1, by omega, h2⟩
  · rintro ⟨ρ, hρ, hs⟩
    by_cases h : ρ < cnt
    · have h1 : 1 ≤ cnt := by omega
      refine ⟨h1, ?_⟩
      by_cases h2 : ρ = cnt-1
      · rw [← h2]; exact hs
      · have := hmono ρ (cnt-1) (by omega) (by omega)
        have := hlow (cnt-1) (by omega)
        omega
    · have := hhigh ρ (by omega) hρ
      omega

theorem lfFSum1_bounds (μ : ℕ → ℤ) (side : Bool) (sB sv M : ℕ)
    (hbits : ∀ q' < M, (μ (sB+q') = 0 ∨ μ (sB+q') = 1) ∧ (μ (sB+M+q') = 0 ∨ μ (sB+M+q') = 1) ∧
      (μ (sv+q') = 0 ∨ μ (sv+q') = 1) ∧ (μ (sv+M+q') = 0 ∨ μ (sv+M+q') = 1)) :
    (0 ≤ lfFSum1 μ side sB sv M M ∧ lfFSum1 μ side sB sv M M ≤ ((2^M : ℕ) : ℤ) - 1) ∧
    (0 ≤ lfFSum2 μ side sB sv M M ∧ lfFSum2 μ side sB sv M M ≤ ((2^M : ℕ) : ℤ) - 1) ∧
    (0 ≤ lfFSumG μ sB M ∧ lfFSumG μ sB M ≤ ((2^M : ℕ) : ℤ) - 1) := by
  refine ⟨?_, ?_, ?_⟩
  · exact lfF_bounds (f := fun q' => lfXor (if side then μ (sB+M+q') else μ (sB+q')) (μ (sv+q'))) M
      (fun q' hq' => by
        obtain ⟨a1, a2, a3, a4⟩ := hbits q' hq'
        exact lfXor_bit (by split <;> assumption) a3)
  · exact lfF_bounds (f := fun q' => lfXor (if side then μ (sB+q') else μ (sB+M+q')) (μ (sv+M+q'))) M
      (fun q' hq' => by
        obtain ⟨a1, a2, a3, a4⟩ := hbits q' hq'
        exact lfXor_bit (by split <;> assumption) a4)
  · exact lfF_bounds (f := fun q' => μ (sB+q')) M (fun q' hq' => (hbits q' hq').1)

theorem lf_Q_bounds (μ : ℕ → ℤ) (base k : ℕ) (hbits : ∀ q' < k, μ (base+q') = 0 ∨ μ (base+q') = 1) :
    0 ≤ lfFSumG μ base k ∧ lfFSumG μ base k ≤ ((2^k : ℕ) : ℤ) - 1 :=
  lfF_bounds (f := fun q' => μ (base+q')) k hbits

/-- The natural-number parts of the register values. -/
def lfNr (μ : ℕ → ℤ) (st W : ℕ) : ℕ := (lfASumN μ (st+W) W).toNat
def lfNb (μ : ℕ → ℤ) (st W : ℕ) : ℕ := (lfNbRec μ (st+W) W W).2.toNat
def lfWa (μ : ℕ → ℤ) (side : Bool) (st W sv M : ℕ) : ℕ := (lfFSum1 μ side (st+3*W) sv M M).toNat
def lfWb (μ : ℕ → ℤ) (side : Bool) (st W sv M : ℕ) : ℕ := (lfFSum2 μ side (st+3*W) sv M M).toNat
def lfWg (μ : ℕ → ℤ) (st W M : ℕ) : ℕ := (lfFSumG μ (st+3*W) M).toNat
def lfFq (μ : ℕ → ℤ) (st W M k : ℕ) : ℕ := (lfFSumG μ (st+3*W+M+M) k).toNat

/-- The leaf value at rank `ρ`. -/
def lfLeafVal (μ : ℕ → ℤ) (gt bt M k ρ nr nb fq wa wb wg : ℕ) : ℤ :=
  μ (gt+1+(ρ*2^M+wg)) * ((2^nr : ℕ) : ℤ) *
    μ (bt+1+(((ρ*2^k+nb)*2^k+fq)*(2^M*2^M)+(wa+2^M*wb)))

/-- The accepted case of the leaf. -/
def LfAcc (μ : ℕ → ℤ) (rg W st sc B nR k : ℕ) (w run : ℤ) : Prop :=
  lfBOk μ rg W (st+W) (st+2*W) nR ∧
  (if w = 1 then lfASumN μ (st+W) W - lfASumO μ (st+2*W) W
    else lfASumO μ (st+2*W) W - lfASumN μ (st+W) W) + W = run ∧
  (∃ ρ < B, μ (sc+ρ) = lfASumM μ (st+W) W) ∧ ((lfNbRec μ (st+W) W W).1 : ℤ) = k

/-- The time of stage 2. -/
def lfT2 (W M k : ℕ) : ℕ := (140*W+80)+((250*M+60)+((70*k+40)+300))

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem lfRun2 {σ0 σ1 : State} {r : Set ℤ} {M k W sc B bt gt pr st p2 sv rg nR : ℕ} {w run : ℤ}
    (F : LfFacts lim σ0.mem r M k W sc B bt gt pr st p2 sv rg nR)
    (hS : LfS1 σ0 σ1 r r sc B st p2 sv rg nR W w run)
    (l1 : σ0.loc 1 = M) (l2 : σ0.loc 2 = k) (l5 : σ0.loc 5 = bt) (l6 : σ0.loc 6 = gt)
    (l7 : σ0.loc 7 = w) :
    IEnds lim P d (lfEBlock2 ;; lfFBlock ;; lfQBlock ;; lfGBlock) σ1 r (lfT2 W M k)
      fun σ' r' => σ'.mem = σ0.mem ∧ r' = r ∧ |σ'.loc 0| ≤ ((4^W : ℕ) : ℤ) ∧
        (LfAcc σ0.mem rg W st sc B nR k w run →
          ∃ ρ < B, σ0.mem (sc+ρ) = lfASumM σ0.mem (st+W) W ∧
            σ'.loc 0 = lfLeafVal σ0.mem gt bt M k ρ (lfNr σ0.mem st W) (lfNb σ0.mem st W)
              (lfFq σ0.mem st W M k) (lfWa σ0.mem (decide (w = 1)) st W sv M)
              (lfWb σ0.mem (decide (w = 1)) st W sv M) (lfWg σ0.mem st W M)) ∧
        (¬ LfAcc σ0.mem rg W st sc B nR k w run → σ'.loc 0 = 0) := by
  obtain ⟨hm1, hr1, hf1, s13, s14, s17, s20, s22, s23, s24, s25, cnt, hcB, hlow, hhigh, s48, s30⟩ := hS
  have hW := F.hW
  have hWw : (W : ℤ) ≤ lim.word := by
    have : W < 4^(W+1) := lt_of_lt_of_le Nat.lt_two_pow_self
      (by rw [show 4 = 2^2 by rfl, ← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by omega))
    have : (W : ℤ) ≤ ((4^(W+1) : ℕ) : ℤ) := by exact_mod_cast this.le
    linarith [F.hbig]
  have hp2W : ∀ n, n ≤ W + 1 → ((2^n : ℕ) : ℤ) ≤ lim.word := fun n hn => by
    have : 2^n ≤ 4^(W+1) := le_trans (Nat.pow_le_pow_left (by norm_num) n)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
    have : ((2^n : ℕ) : ℤ) ≤ ((4^(W+1) : ℕ) : ℤ) := by exact_mod_cast this
    linarith [F.hbig]
  have h4W : ((4^W : ℕ) : ℤ) ≤ lim.word := by
    have : 4^W ≤ 4^(W+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : ((4^W : ℕ) : ℤ) ≤ ((4^(W+1) : ℕ) : ℤ) := by exact_mod_cast this
    linarith [F.hbig]
  have hSN : ∀ t < W, st+W+t < lim.space := fun t ht => by have := F.hsSt; omega
  have hLN : ∀ t < W, ((st+W+t : ℕ) : ℤ) ∈ r := fun t ht => F.hlSt (st+W+t) (by omega) (by omega)
  have hLP : ∀ t ≤ W, ((p2+t : ℕ) : ℤ) ∈ r := fun t ht => F.hlP2 (p2+t) (by omega) (by omega)
  have hSP : ∀ t ≤ W, p2+t < lim.space := fun t ht => by have := F.hsP2; omega
  have hmem0 : ∀ t < W, ∃ a : ℤ, a < 4 ∧ σ1.mem (st+W+t) = a := fun t ht => by
    rw [hm1]; exact F.hNa t ht
  have e2 : σ1.loc 2 = k := by rw [hf1 2 (by omega), l2]
  have e1 : σ1.loc 1 = M := by rw [hf1 1 (by omega), l1]
  have e5 : σ1.loc 5 = bt := by rw [hf1 5 (by omega), l5]
  have e6 : σ1.loc 6 = gt := by rw [hf1 6 (by omega), l6]
  have e7 : σ1.loc 7 = w := by rw [hf1 7 (by omega), l7]
  unfold lfT2
  refine IEnds.seqM _ _ (lfEBlock2_iends (P := P) (d := d) (σ := σ1) (r := r) (W := W) (k := k)
    (p2 := p2) (sN := st+W) e2 s13 s14 s20 hmem0 hLN hSN (fun t ht => by rw [hm1]; exact F.hP2 t ht)
    hLP hSP F.hsw F.hw64 (hp2W W (by omega))) ?_
  rintro σ2 r2 ⟨hm2, hr2, n50, n52, n30, hfr2⟩
  subst r2
  have g1 : σ2.loc 1 = M := by rw [hfr2 1 ⟨by omega, by omega⟩, e1]
  have g7 : σ2.loc 7 = w := by rw [hfr2 7 ⟨by omega, by omega⟩, e7]
  have g14 : σ2.loc 14 = p2 := by rw [hfr2 14 ⟨by omega, by omega⟩, s14]
  have g17 : σ2.loc 17 = sv := by rw [hfr2 17 ⟨by omega, by omega⟩, s17]
  have g22 : σ2.loc 22 = ((st+3*W : ℕ) : ℤ) := by rw [hfr2 22 ⟨by omega, by omega⟩, s22]
  have g2 : σ2.loc 2 = k := by rw [hfr2 2 ⟨by omega, by omega⟩, e2]
  have g5 : σ2.loc 5 = bt := by rw [hfr2 5 ⟨by omega, by omega⟩, e5]
  have g6 : σ2.loc 6 = gt := by rw [hfr2 6 ⟨by omega, by omega⟩, e6]
  have g23 : σ2.loc 23 = lfASumN σ0.mem (st+W) W := by rw [hfr2 23 ⟨by omega, by omega⟩, s23]
  have g48 : σ2.loc 48 = (cnt : ℤ) - 1 := by rw [hfr2 48 ⟨by omega, by omega⟩, s48]
  have hmem2 : σ2.mem = σ0.mem := hm2.trans hm1
  rw [hm1] at n50 n52 n30
  have hbitsF : ∀ q' < M, (σ2.mem (st+3*W+q') = 0 ∨ σ2.mem (st+3*W+q') = 1) ∧
      (σ2.mem (st+3*W+M+q') = 0 ∨ σ2.mem (st+3*W+M+q') = 1) ∧
      (σ2.mem (sv+q') = 0 ∨ σ2.mem (sv+q') = 1) ∧
      (σ2.mem (sv+M+q') = 0 ∨ σ2.mem (sv+M+q') = 1) := fun q' hq' => by
    rw [hmem2]
    refine ⟨F.hbits q' (by omega), ?_, (F.hsvb q' hq').1, (F.hsvb q' hq').2⟩
    have := F.hbits (M+q') (by omega)
    rwa [← add_assoc] at this
  have hlSt' : ∀ q, q < 4*W+M → ((st+q : ℕ) : ℤ) ∈ r := fun q hq => F.hlSt (st+q) (by omega) (by omega)
  have hF := lfFBlock_iends (P := P) (d := d) (σ := σ2) (r := r) (M := M) (p2 := p2) (sv := sv)
    (sB := st+3*W) (w := w) g1 g7 g14 g17 g22 hbitsF (fun q hq => by rw [hmem2]; exact F.hP2 q (by omega))
    (fun q hq => by have := hlSt' (3*W+q) (by omega); rwa [← add_assoc] at this)
    (fun q hq => by have := hlSt' (3*W+M+q) (by omega); simpa [add_assoc] using this)
    (fun q hq => F.hlSv (sv+q) (by omega) (by omega))
    (fun q hq => F.hlSv (sv+M+q) (by omega) (by omega))
    (fun q hq => F.hlP2 (p2+q) (by omega) (by omega))
    (fun q hq => by have := F.hsSt; omega) (fun q hq => by have := F.hsSt; omega)
    (fun q hq => by have := F.hsSv; omega) (fun q hq => by have := F.hsSv; omega)
    (fun q hq => by have := F.hsP2; omega) (by have := F.hsSt; omega)
    (by have := F.hsSv; omega) F.hsw F.hw64 (hp2W M (by omega))
  refine IEnds.seqM _ _ hF ?_
  rintro σ3 r3 ⟨hm3, hr3, f55, f56, f57, hfr3⟩
  subst r3
  have h1 : σ3.loc 1 = M := by rw [hfr3 1 (by omega), g1]
  have h2 : σ3.loc 2 = k := by rw [hfr3 2 (by omega), g2]
  have h5 : σ3.loc 5 = bt := by rw [hfr3 5 (by omega), g5]
  have h6 : σ3.loc 6 = gt := by rw [hfr3 6 (by omega), g6]
  have h14 : σ3.loc 14 = p2 := by rw [hfr3 14 (by omega), g14]
  have h22 : σ3.loc 22 = ((st+3*W : ℕ) : ℤ) := by rw [hfr3 22 (by omega), g22]
  have h23 : σ3.loc 23 = lfASumN σ0.mem (st+W) W := by rw [hfr3 23 (by omega), g23]
  have h30 : σ3.loc 30 = σ2.loc 30 := hfr3 30 (by omega)
  have h48 : σ3.loc 48 = (cnt : ℤ) - 1 := by rw [hfr3 48 (by omega), g48]
  have h50 : σ3.loc 50 = (lfNbRec σ0.mem (st+W) W W).2 := by rw [hfr3 50 (by omega), n50]
  have hmem3 : σ3.mem = σ0.mem := hm3.trans hmem2
  rw [hmem2] at f55 f56 f57
  have hbitsQ : ∀ q' < k, σ3.mem (st+3*W+M+M+q') = 0 ∨ σ3.mem (st+3*W+M+M+q') = 1 := fun q' hq' => by
    rw [hmem3]
    have := F.hbits (M+M+q') (by omega)
    simpa [add_assoc] using this
  refine IEnds.seqM _ _ (lfQBlock_iends (P := P) (d := d) (σ := σ3) (r := r) (W := W) (M := M)
    (k := k) (p2 := p2) (sB := st+3*W) h1 h2 h14 h22 (by omega) (by have := F.hsSt; omega) hbitsQ
    (fun q hq => by rw [hmem3]; exact F.hP2 q hq.le)
    (fun q hq => by have := hlSt' (3*W+M+M+q) (by omega); simpa [add_assoc] using this)
    (fun q hq => F.hlP2 (p2+q) (by omega) (by omega))
    (fun q hq => by have := F.hsSt; omega) (fun q hq => by have := F.hsP2; omega)
    F.hsw F.hw64 (hp2W W (by omega))) ?_
  rintro σ4 r4 ⟨hm4, hr4, q72, hfr4⟩
  subst r4
  have hmem4 : σ4.mem = σ0.mem := hm4.trans hmem3
  have i1 : σ4.loc 1 = M := by rw [hfr4 1 (by omega), h1]
  have i2 : σ4.loc 2 = k := by rw [hfr4 2 (by omega), h2]
  have i5 : σ4.loc 5 = bt := by rw [hfr4 5 (by omega), h5]
  have i6 : σ4.loc 6 = gt := by rw [hfr4 6 (by omega), h6]
  have i14 : σ4.loc 14 = p2 := by rw [hfr4 14 (by omega), h14]
  have i23 : σ4.loc 23 = lfASumN σ0.mem (st+W) W := by rw [hfr4 23 (by omega), h23]
  have i30 : σ4.loc 30 = σ2.loc 30 := by rw [hfr4 30 (by omega), h30]
  have i48 : σ4.loc 48 = (cnt : ℤ) - 1 := by rw [hfr4 48 (by omega), h48]
  have i50 : σ4.loc 50 = (lfNbRec σ0.mem (st+W) W W).2 := by rw [hfr4 50 (by omega), h50]
  have i55 : σ4.loc 55 = lfFSum1 σ0.mem (decide (w = 1)) (st+3*W) sv M M := by
    rw [hfr4 55 (by omega), f55]
  have i56 : σ4.loc 56 = lfFSum2 σ0.mem (decide (w = 1)) (st+3*W) sv M M := by
    rw [hfr4 56 (by omega), f56]
  have i57 : σ4.loc 57 = lfFSumG σ0.mem (st+3*W) M := by rw [hfr4 57 (by omega), f57]
  have q72' : σ4.loc 72 = lfFSumG σ0.mem (st+3*W+M+M) k := by rw [q72, hmem3]
  have hFb := lfFSum1_bounds σ0.mem (decide (w = 1)) (st+3*W) sv M (fun q' hq' => by
    have := hbitsF q' hq'; rwa [hmem2] at this)
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨g0, g1'⟩⟩ := hFb
  have hQb := lf_Q_bounds σ0.mem (st+3*W+M+M) k (fun q' hq' => by
    have := hbitsQ q' hq'; rwa [hmem3] at this)
  have hNb := lfNbRec_bounds σ0.mem (st+W) W W
  obtain ⟨hN1, hN2, hN3⟩ := hNb
  have hnr := lfASumN_nonneg σ0.mem (st+W) W
  have hnr' := lfASumN_le σ0.mem (st+W) W
  have hex := lf_exists_iff (B := B) (cnt := cnt) (s := fun j => σ0.mem (sc+j))
    (mask := lfASumM σ0.mem (st+W) W) hlow hhigh hcB (fun i j hij hj => F.hmono i j hij hj)
  beta_reduce at hex
  have hk : σ4.loc 30 = 1 ↔ LfAcc σ0.mem rg W st sc B nR k w run := by
    rw [i30, n30, s30]
    unfold LfAcc
    rw [← hex]
    by_cases a : lfBOk σ0.mem rg W (st+W) (st+2*W) nR <;>
    by_cases b : (if w = 1 then lfASumN σ0.mem (st+W) W - lfASumO σ0.mem (st+2*W) W
        else lfASumO σ0.mem (st+2*W) W - lfASumN σ0.mem (st+W) W) + W = run <;>
    by_cases c : 1 ≤ cnt ∧ σ0.mem (sc+(cnt-1)) = lfASumM σ0.mem (st+W) W <;>
    by_cases e : ((lfNbRec σ0.mem (st+W) W W).1 : ℤ) = k <;>
    simp [a, b, c, e]
  have eNr : ((lfNr σ0.mem st W : ℕ) : ℤ) = lfASumN σ0.mem (st+W) W := Int.toNat_of_nonneg hnr
  have eNb : ((lfNb σ0.mem st W : ℕ) : ℤ) = (lfNbRec σ0.mem (st+W) W W).2 := Int.toNat_of_nonneg hN2
  have eWa : ((lfWa σ0.mem (decide (w = 1)) st W sv M : ℕ) : ℤ) =
      lfFSum1 σ0.mem (decide (w = 1)) (st+3*W) sv M M := Int.toNat_of_nonneg a0
  have eWb : ((lfWb σ0.mem (decide (w = 1)) st W sv M : ℕ) : ℤ) =
      lfFSum2 σ0.mem (decide (w = 1)) (st+3*W) sv M M := Int.toNat_of_nonneg b0
  have eWg : ((lfWg σ0.mem st W M : ℕ) : ℤ) = lfFSumG σ0.mem (st+3*W) M := Int.toNat_of_nonneg g0
  have eFq : ((lfFq σ0.mem st W M k : ℕ) : ℤ) = lfFSumG σ0.mem (st+3*W+M+M) k :=
    Int.toNat_of_nonneg hQb.1
  have lWa : lfWa σ0.mem (decide (w = 1)) st W sv M < 2^M := by
    have : ((lfWa σ0.mem (decide (w = 1)) st W sv M : ℕ) : ℤ) < ((2^M : ℕ) : ℤ) := by
      rw [eWa]; linarith
    exact_mod_cast this
  have lWb : lfWb σ0.mem (decide (w = 1)) st W sv M < 2^M := by
    have : ((lfWb σ0.mem (decide (w = 1)) st W sv M : ℕ) : ℤ) < ((2^M : ℕ) : ℤ) := by
      rw [eWb]; linarith
    exact_mod_cast this
  have lWg : lfWg σ0.mem st W M < 2^M := by
    have : ((lfWg σ0.mem st W M : ℕ) : ℤ) < ((2^M : ℕ) : ℤ) := by rw [eWg]; linarith
    exact_mod_cast this
  have lFq : lfFq σ0.mem st W M k < 2^k := by
    have : ((lfFq σ0.mem st W M k : ℕ) : ℤ) < ((2^k : ℕ) : ℤ) := by rw [eFq]; linarith [hQb.2]
    exact_mod_cast this
  have lNr : lfNr σ0.mem st W ≤ W := by
    have : ((lfNr σ0.mem st W : ℕ) : ℤ) ≤ (W : ℤ) := by rw [eNr]; exact hnr'
    exact_mod_cast this
  have lNb : σ4.loc 30 = 1 → lfNb σ0.mem st W < 2^k := fun h30' => by
    have hacc := (hk.1 h30').2.2.2
    have : ((lfNb σ0.mem st W : ℕ) : ℤ) < ((2^k : ℕ) : ℤ) := by
      rw [eNb]
      have := hN3
      have hc1 : (lfNbRec σ0.mem (st+W) W W).1 = k := by exact_mod_cast hacc
      rw [hc1] at this
      push_cast at this ⊢
      linarith
    exact_mod_cast this
  have hρ : σ4.loc 30 = 1 → ∃ ρ : ℕ, σ4.loc 48 = ρ ∧ ρ < B := fun h30' => by
    have hc := hex.2 (hk.1 h30').2.2.1
    refine ⟨cnt-1, ?_, by omega⟩
    rw [i48]; have := hc.1; push_cast [Nat.cast_sub this]; ring
  refine (lfGBlock_iends (P := P) (d := d) (σ := σ4) (r := r) (W := W) (M := M) (k := k) (bt := bt)
    (gt := gt) (p2 := p2) (nr := lfNr σ0.mem st W) (B := B) (nb := lfNb σ0.mem st W)
    (fq := lfFq σ0.mem st W M k) (wa := lfWa σ0.mem (decide (w = 1)) st W sv M)
    (wb := lfWb σ0.mem (decide (w = 1)) st W sv M) (wg := lfWg σ0.mem st W M)
    i1 i2 i5 i6 i14 (by rw [i23, eNr]) (by rw [i50, eNb]) (by rw [q72', eFq]) (by rw [i55, eWa])
    (by rw [i56, eWb]) (by rw [i57, eWg]) (by omega) (by omega) lNr lNb lFq lWa lWb lWg hρ
    (fun t ht => by rw [hmem4]; exact F.hP2 t ht)
    (fun t ht => hLP t ht) (by have := F.hsP2; omega)
    (fun c hc => F.hGl c hc) F.hGs (fun c hc => by rw [hmem4]; exact F.hGb c hc)
    (fun c hc => F.hBl c hc) F.hBs (fun c hc => by rw [hmem4]; exact F.hBb c hc) F.hsw F.hw64
    h4W).mono (by omega) ?_
  rintro σ5 r5 ⟨hm5, hr5, hA, hB', hbd⟩
  refine ⟨hm5.trans hmem4, hr5, hbd, fun hacc => ?_, fun hn => hB' (fun h => hn (hk.1 h))⟩
  obtain ⟨ρ, hρB, h48, hval⟩ := hA (hk.2 hacc)
  have hc := hex.2 hacc.2.2.1
  have hρe : ρ = cnt-1 := by
    rw [i48] at h48
    have := hc.1
    have : ((ρ : ℕ) : ℤ) = ((cnt-1 : ℕ) : ℤ) := by
      rw [← h48]; push_cast [Nat.cast_sub this]; ring
    exact_mod_cast this
  subst hρe
  refine ⟨cnt-1, hρB, hc.2, ?_⟩
  rw [hval, hmem4]
  rfl

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawFillLeafRun3` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Raw fill leaf run: the whole leaf program
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 8000000

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

/-- The leaf program body. -/
def lfLeafBody : Stmt :=
  (lfPBlock ;; lfABlock ;; lfBBlock ;; lfCBlock ;; lfDBlock) ;;
  (lfEBlock2 ;; lfFBlock ;; lfQBlock ;; lfGBlock)

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem lfRun {σ : State} {r : Set ℤ} {M k W sc B bt gt pr st p2 sv rg nR : ℕ} {w run : ℤ}
    (F : LfFacts lim σ.mem r M k W sc B bt gt pr st p2 sv rg nR)
    (l1 : σ.loc 1 = M) (l2 : σ.loc 2 = k) (l3 : σ.loc 3 = sc) (l4 : σ.loc 4 = B)
    (l5 : σ.loc 5 = bt) (l6 : σ.loc 6 = gt)
    (l7 : σ.loc 7 = w) (l8 : σ.loc 8 = run) (l11 : σ.loc 11 = pr) (l12 : σ.loc 12 = st) :
    IEnds lim P d lfLeafBody σ r (lfT1 W nR+lfT2 W M k)
      fun σ' r' => σ'.mem = σ.mem ∧ r' = r ∧ |σ'.loc 0| ≤ ((4^W : ℕ) : ℤ) ∧
        (LfAcc σ.mem rg W st sc B nR k w run →
          ∃ ρ < B, σ.mem (sc+ρ) = lfASumM σ.mem (st+W) W ∧
            σ'.loc 0 = lfLeafVal σ.mem gt bt M k ρ (lfNr σ.mem st W) (lfNb σ.mem st W)
              (lfFq σ.mem st W M k) (lfWa σ.mem (decide (w = 1)) st W sv M)
              (lfWb σ.mem (decide (w = 1)) st W sv M) (lfWg σ.mem st W M)) ∧
        (¬ LfAcc σ.mem rg W st sc B nR k w run → σ'.loc 0 = 0) := by
  unfold lfLeafBody
  refine IEnds.seqM _ _ (lfRun1 (P := P) (d := d) F l1 l2 l3 l4 l7 l8 l11 l12) ?_
  intro σ1 r1 hS
  have hr : r1 = r := hS.2.1
  subst r1
  refine (lfRun2 (P := P) (d := d) F hS l1 l2 l5 l6 l7).mono le_rfl ?_
  rintro σ' r' ⟨hm, hr', hb, h1, h2⟩
  exact ⟨hm, hr', hb, h1, h2⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawFillLeafLinkA` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Raw fill leaf link A: counts, masks and the crop test as `Finset` quantities
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- A count of the sites whose stored letter is `a`. -/
theorem lf_count {n : ℕ} (μ : ℕ → ℤ) (s : ℕ) (f : Fin n → ℕ) (a : ℤ)
    (hf : ∀ t : Fin n, μ (s+t.val) = (f t : ℤ)) :
    ∑ t ∈ Finset.range n, (if μ (s+t) = a then (1 : ℤ) else 0) =
      ((Finset.univ.filter fun t : Fin n => (f t : ℤ) = a).card : ℤ) := by
  rw [Finset.card_filter, Finset.sum_range (fun t => if μ (s+t) = a then (1 : ℤ) else 0)]
  push_cast
  exact Finset.sum_congr rfl fun t _ => by rw [hf t]

theorem lfASumN_eq {n : ℕ} (μ : ℕ → ℤ) (sN : ℕ) (N : Fin n → Fin 4)
    (hN : ∀ t : Fin n, μ (sN+t.val) = ((N t).val : ℤ)) :
    lfASumN μ sN n = ((alignedNormalRare N).card : ℤ) := by
  unfold lfASumN alignedNormalRare
  rw [lf_count μ sN (fun t => (N t).val) 3 hN]
  congr 2
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h; exact Fin.ext (by exact_mod_cast h)
  · intro h; rw [h]; rfl

theorem lfASumO_eq {n : ℕ} (μ : ℕ → ℤ) (sO : ℕ) (O : Fin n → Fin 3)
    (hO : ∀ t : Fin n, μ (sO+t.val) = ((O t).val : ℤ)) :
    lfASumO μ sO n = ((alignedOppositeRare O).card : ℤ) := by
  unfold lfASumO alignedOppositeRare
  rw [lf_count μ sO (fun t => (O t).val) 2 hO]
  congr 2
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h; exact Fin.ext (by exact_mod_cast h)
  · intro h; rw [h]; rfl

theorem lfASumM_eq {n : ℕ} (μ : ℕ → ℤ) (sN : ℕ) (N : Fin n → Fin 4)
    (hN : ∀ t : Fin n, μ (sN+t.val) = ((N t).val : ℤ)) :
    lfASumM μ sN n = ((siteMask (alignedNormalPrivate N) : ℕ) : ℤ) := by
  unfold lfASumM siteMask alignedNormalPrivate
  rw [Finset.sum_range (fun t => if μ (sN+t) = 3 ∨ μ (sN+t) = 2 then ((2^t : ℕ) : ℤ) else 0)]
  push_cast
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hN t]
  have : ((N t).val : ℤ) = 3 ∨ ((N t).val : ℤ) = 2 ↔ N t = 2 ∨ N t = 3 := by
    constructor
    · rintro (h | h)
      · right; exact Fin.ext (by exact_mod_cast h)
      · left; exact Fin.ext (by exact_mod_cast h)
    · rintro (h | h) <;> rw [h] <;> simp
  simp only [this]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawFillLeafLinkB` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Raw fill leaf link B: the crop test and the catalog membership
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem lfBCN_eq {n : ℕ} (μ : ℕ → ℤ) (row sN : ℕ) (N : Fin n → Fin 4) (S : Finset (Fin n))
    (hrow : ∀ t : Fin n, μ (row+t.val) = if t ∈ S then 1 else 0)
    (hN : ∀ t : Fin n, μ (sN+t.val) = ((N t).val : ℤ)) :
    lfBCN μ row sN n = ((alignedNormalRare N ∩ S).card : ℤ) := by
  unfold lfBCN alignedNormalRare
  rw [Finset.sum_range (fun t => if μ (row+t) = 1 ∧ μ (sN+t) = 3 then (1 : ℤ) else 0)]
  have : (Finset.univ.filter fun i => N i = 3) ∩ S =
      Finset.univ.filter fun t : Fin n => μ (row+t.val) = 1 ∧ μ (sN+t.val) = 3 := by
    ext t
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, hrow t, hN t]
    by_cases ht : t ∈ S
    · simp only [ht, if_true, and_true]
      constructor
      · intro h; simp [h]
      · rintro ⟨-, h⟩; exact Fin.ext (by exact_mod_cast h)
    · simp [ht]
  rw [this, Finset.card_filter]
  push_cast
  rfl

theorem lfBCO_eq {n : ℕ} (μ : ℕ → ℤ) (row sO : ℕ) (O : Fin n → Fin 3) (S : Finset (Fin n))
    (hrow : ∀ t : Fin n, μ (row+t.val) = if t ∈ S then 1 else 0)
    (hO : ∀ t : Fin n, μ (sO+t.val) = ((O t).val : ℤ)) :
    lfBCO μ row sO n = ((alignedOppositeRare O ∩ S).card : ℤ) := by
  unfold lfBCO alignedOppositeRare
  rw [Finset.sum_range (fun t => if μ (row+t) = 1 ∧ μ (sO+t) = 2 then (1 : ℤ) else 0)]
  have : (Finset.univ.filter fun i => O i = 2) ∩ S =
      Finset.univ.filter fun t : Fin n => μ (row+t.val) = 1 ∧ μ (sO+t.val) = 2 := by
    ext t
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, hrow t, hO t]
    by_cases ht : t ∈ S
    · simp only [ht, if_true, and_true]
      constructor
      · intro h; simp [h]
      · rintro ⟨-, h⟩; exact Fin.ext (by exact_mod_cast h)
    · simp [ht]
  rw [this, Finset.card_filter]
  push_cast
  rfl

theorem lfBOk_iff {n : ℕ} (μ : ℕ → ℤ) (rg sN sO nR : ℕ) (N : Fin n → Fin 4) (O : Fin n → Fin 3)
    (S : ℕ → Finset (Fin n)) (capN capO : ℕ → ℕ)
    (hN : ∀ t : Fin n, μ (sN+t.val) = ((N t).val : ℤ))
    (hO : ∀ t : Fin n, μ (sO+t.val) = ((O t).val : ℤ))
    (hrow : ∀ r < nR, ∀ t : Fin n, μ (rg+r*(n+2)+t.val) = if t ∈ S r then 1 else 0)
    (hcN : ∀ r < nR, μ (rg+r*(n+2)+n) = (capN r : ℤ))
    (hcO : ∀ r < nR, μ (rg+r*(n+2)+n+1) = (capO r : ℤ)) :
    lfBOk μ rg n sN sO nR ↔ ∀ r < nR, (alignedNormalRare N ∩ S r).card ≤ capN r ∧
      (alignedOppositeRare O ∩ S r).card ≤ capO r := by
  unfold lfBOk
  refine forall_congr' fun r => forall_congr' fun hr => ?_
  rw [lfBCN_eq μ _ sN N (S r) (hrow r hr) hN, lfBCO_eq μ _ sO O (S r) (hrow r hr) hO,
    hcN r hr, hcO r hr]
  exact and_congr (by exact_mod_cast Iff.rfl) (by exact_mod_cast Iff.rfl)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawFillLeafLinkC` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Raw fill leaf link C: the sorted table, word indices
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem walshWordIndex_val (n : ℕ) (b : Fin n → Bool) :
    ((walshWordIndex n b).val : ℕ) = ∑ i : Fin n, (if b i then 1 else 0) * 2^i.val := by
  unfold walshWordIndex
  simp only [Equiv.trans_apply, Equiv.arrowCongr_apply, finFunctionFinEquiv_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : b i <;> simp [finTwoEquiv, h]

/-- A mask of the table is a mask of a good block. -/
theorem lf_mask_mem (x : OracleInst) (hp : 0 < x.p) (μ : ℕ → ℤ) (sc : ℕ)
    (hlen : (l2wSorted x hp).length = pcB x hp)
    (hval : ∀ j < pcB x hp, μ (sc+j) = (((l2wSorted x hp)[j]?.getD 0 : ℕ) : ℤ))
    (P : Finset (Fin (mid x hp+outer x hp))) :
    (∃ ρ < pcB x hp, μ (sc+ρ) = ((siteMask P : ℕ) : ℤ)) ↔
      ∃ hc : P.card = mid x hp,
        (⟨P, hc⟩ : WalshBandBlock (mid x hp) (outer x hp)) ∈
          selectorPhysicalGoodCatalog (mid x hp) (outer x hp) := by
  constructor
  · rintro ⟨ρ, hρ, hμ⟩
    have hl : ρ < (l2wSorted x hp).length := by omega
    rw [hval ρ hρ, List.getElem?_eq_getElem hl] at hμ
    simp only [Option.getD_some] at hμ
    have hmem := List.getElem_mem hl
    unfold l2wSorted at hmem
    rw [Finset.mem_sort] at hmem
    obtain ⟨Q, hQ, hQe⟩ := Finset.mem_map.mp hmem
    have h1 : siteMask Q.val = siteMask P := by
      rw [← l2wpm_goodMask]
      have : selectorPhysicalGoodMask Q = (l2wSorted x hp)[ρ] := hQe
      rw [this]; exact_mod_cast hμ
    have h2 : Q.val = P := siteMask_inj h1
    refine ⟨h2 ▸ Q.property, ?_⟩
    have : (⟨P, h2 ▸ Q.property⟩ : WalshBandBlock (mid x hp) (outer x hp)) = Q :=
      Subtype.ext h2.symm
    rw [this]; exact hQ
  · rintro ⟨hc, hQ⟩
    have hmem : selectorPhysicalGoodMask (⟨P, hc⟩ : WalshBandBlock (mid x hp) (outer x hp)) ∈
        l2wSorted x hp := by
      unfold l2wSorted
      rw [Finset.mem_sort]
      exact Finset.mem_map_of_mem _ hQ
    obtain ⟨ρ, hρ⟩ := List.mem_iff_getElem?.mp hmem
    have hl : ρ < (l2wSorted x hp).length := (List.getElem?_eq_some_iff.mp hρ).1
    refine ⟨ρ, by omega, ?_⟩
    rw [hval ρ (by omega), hρ, l2wpm_goodMask]
    rfl

/-- The rank found in the table points at the block's mask. -/
theorem lf_mask_rank (x : OracleInst) (hp : 0 < x.p) (μ : ℕ → ℤ) (sc : ℕ)
    (hlen : (l2wSorted x hp).length = pcB x hp)
    (hval : ∀ j < pcB x hp, μ (sc+j) = (((l2wSorted x hp)[j]?.getD 0 : ℕ) : ℤ))
    (P : Finset (Fin (mid x hp+outer x hp))) (hc : P.card = mid x hp) (ρ : ℕ) (hρ : ρ < pcB x hp)
    (hμ : μ (sc+ρ) = ((siteMask P : ℕ) : ℤ)) :
    (l2wSorted x hp)[ρ]? = some (selectorPhysicalGoodMask
      (⟨P, hc⟩ : WalshBandBlock (mid x hp) (outer x hp))) := by
  have hl : ρ < (l2wSorted x hp).length := by omega
  rw [hval ρ hρ, List.getElem?_eq_getElem hl] at hμ
  simp only [Option.getD_some] at hμ
  rw [List.getElem?_eq_getElem hl, l2wpm_goodMask]
  congr 1
  exact_mod_cast hμ

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawFillLeafLinkD` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Raw fill leaf link D: the outer-site scan is the normal bit word of the private block
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem lf_loc_inr (M k : ℕ) (Q : WalshBandBlock M k) (j : Fin k) :
    ((binaryLocatorIndex M k Q (.inr j)) : Fin (M+k)) =
      (retainedIndices Q.valᶜ).get ⟨j.val, by
        rw [retainedIndices_length]; simp [Finset.card_compl, Q.property]⟩ := by
  rfl

theorem lf_range_rev (n : ℕ) : (List.range n).map (fun i => n-1-i) = (List.range n).reverse := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp at h1
    simp [List.getElem_reverse]

/-- The descending list of the sites below `u` steps whose letter is `< 2`. -/
def lfLdown (μ : ℕ → ℤ) (sN W u : ℕ) : List ℕ :=
  ((List.range u).map (fun i => W-1-i)).filter (fun t => decide (μ (sN+t) < 2))

theorem lfLdown_succ (μ : ℕ → ℤ) (sN W u : ℕ) :
    lfLdown μ sN W (u+1) =
      lfLdown μ sN W u ++ (if μ (sN+(W-1-u)) < 2 then [W-1-u] else []) := by
  unfold lfLdown
  rw [List.range_succ, List.map_append, List.filter_append]
  congr 1
  by_cases h : μ (sN+(W-1-u)) < 2 <;> simp [h] <;> omega

theorem lfNbRec_eq (μ : ℕ → ℤ) (sN W : ℕ) : ∀ u,
    (lfNbRec μ sN W u).1 = (lfLdown μ sN W u).length ∧
    (lfNbRec μ sN W u).2 = ∑ jj ∈ Finset.range (lfLdown μ sN W u).length,
      (if μ (sN+(lfLdown μ sN W u).getD jj 0) = 1 then ((2^jj : ℕ) : ℤ) else 0)
  | 0 => by simp [lfNbRec, lfLdown]
  | u+1 => by
    obtain ⟨h1, h2⟩ := lfNbRec_eq μ sN W u
    rw [lfLdown_succ]
    simp only [lfNbRec]
    by_cases h : μ (sN+(W-1-u)) < 2
    · simp only [h, if_true, List.length_append, List.length_singleton]
      refine ⟨by rw [h1], ?_⟩
      rw [Finset.sum_range_succ, h2, h1]
      congr 1
      · refine Finset.sum_congr rfl fun jj hjj => ?_
        rw [List.getD_append _ _ _ _ (by simpa using hjj)]
      · rw [List.getD_append_right _ _ _ _ (le_refl _)]
        simp
    · simp only [h, if_false, List.append_nil, add_zero]
      have : ¬ μ (sN+(W-1-u)) = 1 := fun e => h (by omega)
      simp [this, h1, h2]

theorem lfLdown_eq (M k : ℕ) (μ : ℕ → ℤ) (sN : ℕ) (N : Fin (M+k) → Fin 4)
    (hN : ∀ t : Fin (M+k), μ (sN+t.val) = ((N t).val : ℤ)) (Q : WalshBandBlock M k)
    (hQ : Q.val = alignedNormalPrivate N) :
    lfLdown μ sN (M+k) (M+k) = (retainedIndices Q.valᶜ).map Fin.val := by
  unfold lfLdown retainedIndices
  rw [lf_range_rev, List.filter_reverse, List.map_reverse]
  congr 1
  rw [← List.map_coe_finRange_eq_range, List.filter_map]
  congr 1
  refine List.filter_congr fun j _ => ?_
  simp only [Function.comp, hN j, hQ, alignedNormalPrivate, Finset.mem_compl, Finset.mem_filter,
    Finset.mem_univ, true_and, decide_eq_decide]
  constructor
  · intro h
    rintro (h2 | h2) <;> rw [h2] at h <;> simp at h
  · intro h
    have : (N j).val < 2 := by
      by_contra hc
      apply h
      have h4 : (N j).val < 4 := (N j).isLt
      have : (N j).val = 2 ∨ (N j).val = 3 := by omega
      rcases this with e | e
      · left; exact Fin.ext e
      · right; exact Fin.ext e
    exact_mod_cast this

theorem lfNb_link (M k : ℕ) (μ : ℕ → ℤ) (sN : ℕ) (N : Fin (M+k) → Fin 4)
    (hN : ∀ t : Fin (M+k), μ (sN+t.val) = ((N t).val : ℤ)) (Q : WalshBandBlock M k)
    (hQ : Q.val = alignedNormalPrivate N) :
    (lfNbRec μ sN (M+k) (M+k)).1 = k ∧
    (lfNbRec μ sN (M+k) (M+k)).2 = ((walshWordIndex k
      (fun jj : Fin k => decide (N (binaryLocatorIndex M k Q (.inr jj)) = 1))).val : ℤ) := by
  obtain ⟨h1, h2⟩ := lfNbRec_eq μ sN (M+k) (M+k)
  rw [lfLdown_eq M k μ sN N hN Q hQ] at h1 h2
  have hlen : (retainedIndices Q.valᶜ).length = k := by
    rw [retainedIndices_length]; simp [Finset.card_compl, Q.property]
  simp only [List.length_map, hlen] at h1 h2
  refine ⟨h1, ?_⟩
  rw [h2, walshWordIndex_val]
  push_cast
  rw [← Fin.sum_univ_eq_sum_range (fun jj => (if μ (sN+((retainedIndices Q.valᶜ).map Fin.val).getD jj 0) = 1
    then (2:ℤ)^jj else 0)) k]
  refine Finset.sum_congr rfl fun jj _ => ?_
  rw [lf_loc_inr M k Q jj]
  have hjj : jj.val < (retainedIndices Q.valᶜ).length := by rw [hlen]; exact jj.isLt
  have : ((retainedIndices Q.valᶜ).map Fin.val).getD jj.val 0 =
      ((retainedIndices Q.valᶜ).get ⟨jj.val, hjj⟩).val := by
    rw [List.getD_eq_getElem _ _ (by simpa using hjj)]
    simp
  rw [this, hN]
  generalize (retainedIndices Q.valᶜ).get ⟨jj.val, hjj⟩ = g
  by_cases h : N g = 1
  · simp [h]
  · have : ¬ (((N g).val : ℤ) = 1) := fun e => h (Fin.ext (by exact_mod_cast e))
    simp [h, this]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawFillLeafLinkE` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Raw fill leaf link E: the register words are word indices; the leaf value is the leaf formula
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem lf_shift_apply {M : ℕ} (s : Fin M → ZMod 2) (h : Fin M → Bool) (q : Fin M) :
    (walshMiddleShift s).symm h q = decide ((if h q then (1 : ZMod 2) else 0) + -s q = 1) := by
  rfl

theorem lf_xor_bit {M : ℕ} (s : Fin M → ZMod 2) (h : Fin M → Bool) (q : Fin M) :
    l2wbvBit ((walshMiddleShift s).symm h q) = lfXor (l2wbvBit (h q)) ((s q).val : ℤ) := by
  rw [lf_shift_apply]
  generalize s q = a
  generalize h q = b
  cases b <;> fin_cases a <;> decide

/-- A sum of weighted bits is the word index. -/
theorem lf_wi_eq {M : ℕ} (f : ℕ → ℤ) (b : Fin M → Bool) (hb : ∀ q : Fin M, f q.val = l2wbvBit (b q)) :
    ∑ q ∈ Finset.range M, f q * ((2^q : ℕ) : ℤ) = ((walshWordIndex M b).val : ℤ) := by
  rw [walshWordIndex_val, Finset.sum_range (fun q => f q * ((2^q : ℕ) : ℤ))]
  push_cast
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hb q]

/-- The shifted middle word of the first half. -/
theorem lfFSum1_eq {M : ℕ} (μ : ℕ → ℤ) (side : Bool) (sB sv : ℕ) (m1 m2 : Fin M → Bool)
    (s : Fin M → ZMod 2)
    (hm1 : ∀ q : Fin M, μ (sB+q.val) = l2wbvBit (m1 q))
    (hm2 : ∀ q : Fin M, μ (sB+M+q.val) = l2wbvBit (m2 q))
    (hs : ∀ q : Fin M, μ (sv+q.val) = ((s q).val : ℤ)) :
    lfFSum1 μ side sB sv M M =
      ((walshWordIndex M ((walshMiddleShift s).symm (if side then m2 else m1))).val : ℤ) := by
  unfold lfFSum1
  refine lf_wi_eq (fun q => lfXor (if side then μ (sB+M+q) else μ (sB+q)) (μ (sv+q))) _ ?_
  intro q
  rw [lf_xor_bit, hs q]
  cases side <;> simp [hm1 q, hm2 q]

theorem lfFSum2_eq {M : ℕ} (μ : ℕ → ℤ) (side : Bool) (sB sv : ℕ) (m1 m2 : Fin M → Bool)
    (s : Fin M → ZMod 2)
    (hm1 : ∀ q : Fin M, μ (sB+q.val) = l2wbvBit (m1 q))
    (hm2 : ∀ q : Fin M, μ (sB+M+q.val) = l2wbvBit (m2 q))
    (hs : ∀ q : Fin M, μ (sv+M+q.val) = ((s q).val : ℤ)) :
    lfFSum2 μ side sB sv M M =
      ((walshWordIndex M ((walshMiddleShift s).symm (if side then m1 else m2))).val : ℤ) := by
  unfold lfFSum2
  refine lf_wi_eq (fun q => lfXor (if side then μ (sB+q) else μ (sB+M+q)) (μ (sv+M+q))) _ ?_
  intro q
  rw [lf_xor_bit, hs q]
  cases side <;> simp [hm1 q, hm2 q]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawFillLeafLinkF` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Raw fill leaf link F: the leaf value is `l2wbvLeafF`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 8000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem lf_pow4 (M : ℕ) : 4^M = 2^M*2^M := by rw [← mul_pow]; norm_num

theorem lf_leaf_math (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (plan : Plan x hp)
    (band : WalshBandTransform ℤ (mid x hp) (outer x hp)) (w : ℤ) (side : Bool)
    (hside : side = decide (w = 1)) (run i j : ℕ)
    (N : Fin (mid x hp+outer x hp) → Fin 4) (O : Fin (mid x hp+outer x hp) → Fin 3)
    (μ : ℕ → ℤ) (st sc gt bt rg nR sv : ℕ)
    (hN : ∀ t : Fin (mid x hp+outer x hp), μ (st+(mid x hp+outer x hp)+t.val) = ((N t).val : ℤ))
    (hO : ∀ t : Fin (mid x hp+outer x hp), μ (st+2*(mid x hp+outer x hp)+t.val) = ((O t).val : ℤ))
    (hm1 : ∀ q : Fin (mid x hp), μ (st+3*(mid x hp+outer x hp)+q.val) =
      l2wbvBit (walshRawAddress (pcΓ x hp).1 N 3 q))
    (hm2 : ∀ q : Fin (mid x hp), μ (st+3*(mid x hp+outer x hp)+mid x hp+q.val) =
      l2wbvBit (walshRawAddress (pcΓ x hp).1 O 2 q))
    (hf : ∀ q : Fin (outer x hp), μ (st+3*(mid x hp+outer x hp)+mid x hp+mid x hp+q.val) =
      l2wbvBit (walshRawAddress (pcΓ x hp).2 O 1 q))
    (hsL : ∀ q : Fin (mid x hp), μ (sv+q.val) = ((plan.shiftsL.getD i 0 q).val : ℤ))
    (hsR : ∀ q : Fin (mid x hp), μ (sv+mid x hp+q.val) = ((plan.shiftsR.getD j 0 q).val : ℤ))
    (hreg : plan.regions = Finset.range nR)
    (hrow : ∀ r < nR, ∀ t : Fin (mid x hp+outer x hp),
      μ (rg+r*(mid x hp+outer x hp+2)+t.val) = if t ∈ plan.sites r then 1 else 0)
    (hcN : ∀ r < nR, μ (rg+r*(mid x hp+outer x hp+2)+(mid x hp+outer x hp)) =
      ((if side then plan.capR r else plan.capL r : ℕ) : ℤ))
    (hcO : ∀ r < nR, μ (rg+r*(mid x hp+outer x hp+2)+(mid x hp+outer x hp)+1) =
      ((if side then plan.capL r else plan.capR r : ℕ) : ℤ))
    (hlen : (l2wSorted x hp).length = pcB x hp)
    (hval : ∀ j < pcB x hp, μ (sc+j) = (((l2wSorted x hp)[j]?.getD 0 : ℕ) : ℤ))
    (hgate : ∀ Q ∈ selectorPhysicalGoodCatalog (mid x hp) (outer x hp), ∀ ρ < pcB x hp,
      (l2wSorted x hp)[ρ]? = some (selectorPhysicalGoodMask Q) →
      ∀ h : Fin (mid x hp) → Bool, μ (gt+1+(ρ*2^mid x hp+l2wbvWI h)) =
        if l2wbvGate x hp plan side (if side then j else i) Q h then 1 else 0)
    (hband : ∀ Q ∈ selectorPhysicalGoodCatalog (mid x hp) (outer x hp), ∀ ρ < pcB x hp,
      (l2wSorted x hp)[ρ]? = some (selectorPhysicalGoodMask Q) →
      ∀ (nb fq : Fin (outer x hp) → Bool) (h : FoldMiddle (mid x hp)),
        μ (bt+1+l2wbvBandIdx ρ nb fq h) = walshTransformBand band Q nb fq h)
    (ret : ℤ)
    (hacc : LfAcc μ rg (mid x hp+outer x hp) st sc (pcB x hp) nR (outer x hp) w (run : ℤ) →
      ∃ ρ < pcB x hp, μ (sc+ρ) = lfASumM μ (st+(mid x hp+outer x hp)) (mid x hp+outer x hp) ∧
        ret = lfLeafVal μ gt bt (mid x hp) (outer x hp) ρ (lfNr μ st (mid x hp+outer x hp))
          (lfNb μ st (mid x hp+outer x hp)) (lfFq μ st (mid x hp+outer x hp) (mid x hp) (outer x hp))
          (lfWa μ side st (mid x hp+outer x hp) sv (mid x hp))
          (lfWb μ side st (mid x hp+outer x hp) sv (mid x hp))
          (lfWg μ st (mid x hp+outer x hp) (mid x hp)))
    (hrej : ¬ LfAcc μ rg (mid x hp+outer x hp) st sc (pcB x hp) nR (outer x hp) w (run : ℤ) →
      ret = 0) :
    ret = l2wbvLeafF x hp plan band side run i j N O := by
  have eNr : lfASumN μ (st+(mid x hp+outer x hp)) (mid x hp+outer x hp) = ((alignedNormalRare N).card : ℤ) := lfASumN_eq μ _ N hN
  have eOr : lfASumO μ (st+2*(mid x hp+outer x hp)) (mid x hp+outer x hp) = ((alignedOppositeRare O).card : ℤ) := lfASumO_eq μ _ O hO
  have eMs : lfASumM μ (st+(mid x hp+outer x hp)) (mid x hp+outer x hp) = ((siteMask (alignedNormalPrivate N) : ℕ) : ℤ) :=
    lfASumM_eq μ _ N hN
  have eCrop : lfBOk μ rg (mid x hp+outer x hp) (st+(mid x hp+outer x hp)) (st+2*(mid x hp+outer x hp)) nR ↔
      ∀ r ∈ plan.regions, (alignedNormalRare N ∩ plan.sites r).card ≤
          (if side then plan.capR r else plan.capL r) ∧
        (alignedOppositeRare O ∩ plan.sites r).card ≤
          (if side then plan.capL r else plan.capR r) := by
    rw [lfBOk_iff μ rg _ _ nR N O plan.sites _ _ hN hO hrow hcN hcO, hreg]
    simp only [Finset.mem_range]
  have eRun : ((if w = 1 then lfASumN μ (st+(mid x hp+outer x hp)) (mid x hp+outer x hp) -
        lfASumO μ (st+2*(mid x hp+outer x hp)) (mid x hp+outer x hp)
      else lfASumO μ (st+2*(mid x hp+outer x hp)) (mid x hp+outer x hp) -
        lfASumN μ (st+(mid x hp+outer x hp)) (mid x hp+outer x hp)) +
        ((mid x hp+outer x hp : ℕ) : ℤ) = (run : ℤ)) ↔
      ((if side then ((alignedNormalRare N).card : ℤ) - (alignedOppositeRare O).card
        else ((alignedOppositeRare O).card : ℤ) - (alignedNormalRare N).card) =
        (run : ℤ) - ((mid x hp+outer x hp : ℕ) : ℤ)) := by
    rw [eNr, eOr]
    subst hside
    by_cases h : w = 1 <;> simp [h] <;> constructor <;> intro h' <;> linarith
  have eMem := lf_mask_mem x hp μ sc hlen hval (alignedNormalPrivate N)
  rw [← eMs] at eMem
  unfold l2wbvLeafF
  dsimp only
  have eCap : ∀ r, (if side then plan.capR else plan.capL) r = if side then plan.capR r else plan.capL r :=
    fun r => by cases side <;> rfl
  have eCap' : ∀ r, (if side then plan.capL else plan.capR) r = if side then plan.capL r else plan.capR r :=
    fun r => by cases side <;> rfl
  by_cases hcr : (∀ r ∈ plan.regions, (alignedNormalRare N ∩ plan.sites r).card ≤
        (if side then plan.capR else plan.capL) r ∧
        (alignedOppositeRare O ∩ plan.sites r).card ≤ (if side then plan.capL else plan.capR) r) ∧
      (if side then ((alignedNormalRare N).card : ℤ) - (alignedOppositeRare O).card
        else ((alignedOppositeRare O).card : ℤ) - (alignedNormalRare N).card) =
        (run : ℤ) - ((mid x hp+outer x hp : ℕ) : ℤ)
  · rw [if_pos hcr]
    by_cases hc : (alignedNormalPrivate N).card = mid x hp
    · rw [dif_pos hc]
      by_cases hQ : (⟨alignedNormalPrivate N, hc⟩ : WalshBandBlock (mid x hp) (outer x hp)) ∈
          selectorPhysicalGoodCatalog (mid x hp) (outer x hp)
      · rw [if_pos hQ]
        have hnb := lfNb_link (mid x hp) (outer x hp) μ (st+(mid x hp+outer x hp)) N hN
          ⟨alignedNormalPrivate N, hc⟩ rfl
        have hA : LfAcc μ rg (mid x hp+outer x hp) st sc (pcB x hp) nR (outer x hp) w (run : ℤ) := by
          refine ⟨eCrop.mpr (by simpa only [eCap, eCap'] using hcr.1), eRun.mpr hcr.2,
            eMem.mpr ⟨hc, hQ⟩, by exact_mod_cast hnb.1⟩
        obtain ⟨ρ, hρ, hμρ, hret⟩ := hacc hA
        rw [hret]
        have hrank := lf_mask_rank x hp μ sc hlen hval (alignedNormalPrivate N) hc ρ hρ
          (by rw [← eMs]; exact hμρ)
        have eNr' : lfNr μ st (mid x hp+outer x hp) = (alignedNormalRare N).card := by
          unfold lfNr; rw [eNr]; simp
        have eWg : lfWg μ st (mid x hp+outer x hp) (mid x hp) =
            l2wbvWI (walshRawAddress (pcΓ x hp).1 N 3) := by
          unfold lfWg
          have := lf_wi_eq (fun q => μ (st+3*(mid x hp+outer x hp)+q)) _ hm1
          unfold lfFSumG
          rw [this]; simp [l2wbvWI]
        have eFq : lfFq μ st (mid x hp+outer x hp) (mid x hp) (outer x hp) =
            l2wbvWI (walshRawAddress (pcΓ x hp).2 O 1) := by
          unfold lfFq
          have := lf_wi_eq (fun q => μ (st+3*(mid x hp+outer x hp)+mid x hp+mid x hp+q)) _ hf
          unfold lfFSumG
          rw [show st+3*(mid x hp+outer x hp)+mid x hp+mid x hp = st+3*(mid x hp+outer x hp)+mid x hp+mid x hp from rfl]
          rw [show (∑ q ∈ Finset.range (outer x hp), μ (st+3*(mid x hp+outer x hp)+mid x hp+mid x hp+q) *
            ((2^q : ℕ) : ℤ)) = _ from this]
          simp [l2wbvWI]
        have eNb : lfNb μ st (mid x hp+outer x hp) =
            l2wbvWI (fun jj : Fin (outer x hp) =>
              decide (N (binaryLocatorIndex (mid x hp) (outer x hp) ⟨alignedNormalPrivate N, hc⟩
                (.inr jj)) = 1)) := by
          unfold lfNb; rw [hnb.2]; simp [l2wbvWI]
        have eWa : lfWa μ side st (mid x hp+outer x hp) sv (mid x hp) =
            l2wbvWI ((walshMiddleShift (plan.shiftsL.getD i 0)).symm
              (if side then walshRawAddress (pcΓ x hp).1 O 2 else walshRawAddress (pcΓ x hp).1 N 3)) := by
          unfold lfWa
          rw [lfFSum1_eq μ side (st+3*(mid x hp+outer x hp)) sv _ _ _ hm1 hm2 hsL]
          simp [l2wbvWI]
        have eWb : lfWb μ side st (mid x hp+outer x hp) sv (mid x hp) =
            l2wbvWI ((walshMiddleShift (plan.shiftsR.getD j 0)).symm
              (if side then walshRawAddress (pcΓ x hp).1 N 3 else walshRawAddress (pcΓ x hp).1 O 2)) := by
          unfold lfWb
          rw [lfFSum2_eq μ side (st+3*(mid x hp+outer x hp)) sv _ _ _ hm1 hm2 hsR]
          simp [l2wbvWI]
        have g := hgate _ hQ ρ hρ hrank (walshRawAddress (pcΓ x hp).1 N 3)
        have hh : (if side then (walshRawAddress (pcΓ x hp).1 O 2, walshRawAddress (pcΓ x hp).1 N 3)
            else (walshRawAddress (pcΓ x hp).1 N 3, walshRawAddress (pcΓ x hp).1 O 2)) =
            ((if side then walshRawAddress (pcΓ x hp).1 O 2 else walshRawAddress (pcΓ x hp).1 N 3),
             (if side then walshRawAddress (pcΓ x hp).1 N 3 else walshRawAddress (pcΓ x hp).1 O 2)) := by
          cases side <;> rfl
        have b := hband _ hQ ρ hρ hrank (fun jj : Fin (outer x hp) =>
              decide (N (binaryLocatorIndex (mid x hp) (outer x hp) ⟨alignedNormalPrivate N, hc⟩
                (.inr jj)) = 1)) (walshRawAddress (pcΓ x hp).2 O 1)
          (((walshMiddleShift (plan.shiftsL.getD i 0)).symm
              (if side then walshRawAddress (pcΓ x hp).1 O 2 else walshRawAddress (pcΓ x hp).1 N 3)),
            ((walshMiddleShift (plan.shiftsR.getD j 0)).symm
              (if side then walshRawAddress (pcΓ x hp).1 N 3 else walshRawAddress (pcΓ x hp).1 O 2)))
        unfold l2wbvBandIdx at b
        rw [lf_pow4] at b
        unfold lfLeafVal
        rw [eNr', eWg, eFq, eNb, eWa, eWb, g, hh]
        simp only [] at b ⊢
        rw [b]
        by_cases hg : l2wbvGate x hp plan side (if side then j else i) ⟨alignedNormalPrivate N, hc⟩
            (walshRawAddress (pcΓ x hp).1 N 3) = true <;> simp [hg, l2wbvBit]
      · rw [if_neg hQ]
        refine hrej fun hA => hQ ?_
        exact (eMem.mp hA.2.2.1).2
    · rw [dif_neg hc]
      refine hrej fun hA => hc ?_
      exact (eMem.mp hA.2.2.1).1
  · rw [if_neg hcr]
    refine hrej fun hA => hcr ?_
    exact ⟨by simpa only [eCap, eCap'] using eCrop.mp hA.1, eRun.mp hA.2.1⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawFillLeafLinkG` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Raw fill leaf link G: size and monotonicity of the sorted table
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem lf_pcB_le (x : OracleInst) (hp : 0 < x.p) : pcB x hp ≤ 2^(mid x hp+outer x hp) := by
  unfold pcB
  have : ((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).map selectorPhysicalGoodMask).card ≤
      (Finset.range (2^(mid x hp+outer x hp))).card := by
    refine Finset.card_le_card fun m hm => ?_
    obtain ⟨Q, _, rfl⟩ := Finset.mem_map.mp hm
    rw [Finset.mem_range]
    exact (walshWordIndex (mid x hp+outer x hp) (fun i => decide (i ∈ Q.val))).isLt
  simpa using this

theorem lf_sorted_mono (x : OracleInst) (hp : 0 < x.p) (μ : ℕ → ℤ) (sc : ℕ)
    (hlen : (l2wSorted x hp).length = pcB x hp)
    (hval : ∀ j < pcB x hp, μ (sc+j) = (((l2wSorted x hp)[j]?.getD 0 : ℕ) : ℤ)) :
    ∀ i j, i < j → j < pcB x hp → μ (sc+i) < μ (sc+j) := by
  intro i j hij hj
  have hs : (l2wSorted x hp).SortedLT := Finset.sortedLT_sort _
  have hi' : i < (l2wSorted x hp).length := by omega
  have hj' : j < (l2wSorted x hp).length := by omega
  rw [hval i (by omega), hval j hj, List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj']
  simp only [Option.getD_some]
  exact_mod_cast hs.strictMono_get (show (⟨i, hi'⟩ : Fin _) < ⟨j, hj'⟩ from hij)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRootsStageFlag` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, B2 roots, stage: the digit split

`l2wbrFlag vi fl lo`: `fl := (vi ≥ P)`, `lo := vi mod P`, for `vi < 2P`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

def l2wbrFlag (vi fl lo : ℕ) : Stmt :=
  .ite (v vi <' v 3) (.set fl (k 0) ;; .set lo (v vi)) (.set fl (k 1) ;; .set lo (v vi -' v 3))

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem l2wbrFlag_iends {σ : State} {r : Set ℤ} {vi fl lo a Pn : ℕ} (h3 : σ.loc 3 = Pn)
    (hv : σ.loc vi = a) (ha : a < 2*Pn) (hP : (Pn : ℤ) ≤ lim.word) (hw1 : 1 ≤ lim.word)
    (hfl3 : fl ≠ 3) (hflv : fl ≠ vi) (hlof : lo ≠ fl) (hlo3 : lo ≠ 3) :
    IEnds lim P d (l2wbrFlag vi fl lo) σ r 20 fun σ' r' =>
      σ'.loc fl = (if Pn ≤ a then 1 else 0) ∧ σ'.loc lo = ((a % Pn : ℕ) : ℤ) ∧ σ'.mem = σ.mem ∧
      r' = r ∧ ∀ y, y ≠ fl → y ≠ lo → σ'.loc y = σ.loc y := by
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
    (by simp [Cond.cost])
  · intro hc
    have haP : a < Pn := by simpa [Cond.Holds, Expr.val, h3, hv] using hc
    refine IEnds.setAtThen' 0 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
      (by simp [Expr.cost]) (IEnds.set (by simp [Expr.Safe]) (reads_reg rfl) (by simp [Expr.cost]) ?_)
    refine ⟨?_, ?_, rfl, rfl, fun y h1 h2 => ?_⟩
    · show Function.update (Function.update σ.loc fl 0) lo _ fl = _
      rw [Function.update_of_ne hlof.symm, Function.update_self, if_neg (Nat.not_le.mpr haP)]
    · show Function.update (Function.update σ.loc fl 0) lo _ lo = _
      rw [Function.update_self]
      simp only [Expr.val]
      rw [Function.update_of_ne hflv.symm, hv, Nat.mod_eq_of_lt haP]
    · simp [Function.update_apply, h1, h2]
  · intro hc
    have haP : Pn ≤ a := by
      by_contra hn
      exact hc (by simp [Cond.Holds, Expr.val, h3, hv]; omega)
    have hm : a % Pn = a - Pn := by
      have : a - Pn < Pn := by omega
      rw [Nat.mod_eq_sub_mod haP, Nat.mod_eq_of_lt this]
    refine IEnds.setAtThen' 1 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
      (by simp [Expr.cost]) (IEnds.set ?_ (reads_reg rfl) (by simp [Expr.cost]) ?_)
    · simp only [Expr.Safe, Expr.val, Op.eval]
      rw [Function.update_of_ne hflv.symm, Function.update_of_ne hfl3.symm, h3, hv]
      simp only [abs_le, and_true, true_and]; omega
    · refine ⟨?_, ?_, rfl, rfl, fun y h1 h2 => ?_⟩
      · show Function.update (Function.update σ.loc fl 1) lo _ fl = _
        rw [Function.update_of_ne hlof.symm, Function.update_self, if_pos haP]
      · show Function.update (Function.update σ.loc fl 1) lo _ lo = _
        rw [Function.update_self]
        simp only [Expr.val, Op.eval]
        rw [Function.update_of_ne hflv.symm, Function.update_of_ne hfl3.symm, h3, hv, hm]
        push_cast [Nat.cast_sub haP]; ring
      · simp [Function.update_apply, h1, h2]

end

end

end Frontier
end APSPResearch

end

-- ported by pkg/scripts/port.py

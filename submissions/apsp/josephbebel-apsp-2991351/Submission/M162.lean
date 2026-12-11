import Submission.M100
import Submission.M131
import Submission.M144
import Submission.M145
import Submission.M146
import Submission.M158
import Submission.M159
import Submission.M160
import Submission.M161
import Submission.M164
import Submission.M4
import Submission.M87
import Submission.M92
import Submission.M96
import Submission.M97
import Submission.M98
import Submission.M99

set_option autoImplicit true
set_option maxHeartbeats 800000

-- STATUS: frontierH2Q3KT_off_done is proved (axioms: propext, Classical.choice, Quot.sound); see FrontierH2_Q3_DictBankTabsOffStage.lean for the module chain.

/-! ### merged from `FrontierH2_Q3_DictBankTabsOffCode` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `off`: the code

Registers: `1 r, 2 fr, 3 rw, 4 dsc, 5 S, 6 nG, 7 siteTab, 8 capTab, 9 powT, 10 mid, 11 cut,
12 repT, 13 K (= 2^S), 20 offT (= fr+S), 21 acc`; counters `14` (init), `15` (mask), `16`
(increment), `17` (group), `18` (site); temporaries `22 p, 23 bad, 24 cnt, 25 carry, 26 v, 27 cv,
28 nb, 29 cap, 30 sbit, 31 row, 32 bj, 33 viol, 34 flag, 35 rec`.
Memory: the bit array at `fr..fr+S`, `offT` at `fr+S..fr+S+K+1`, the record after it.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def bt (μ : ℕ → ℤ) (a : ℕ) : ℕ := (μ a).toNat

def offPre : List Sm :=
  [.ld 3 (v 1 +' k 1), .ld 4 (v 3 +' k 2), .ld 5 (v 4), .ld 6 (v 4 +' k 1), .ld 7 (v 4 +' k 2),
   .ld 8 (v 4 +' k 3), .ld 9 (v 1 +' k 2), .ld 10 (v 1 +' k 3), .ld 11 (v 1 +' k 4),
   .ld 12 (v 1 +' k 5), .set 13 (k 1), .set 20 (v 2 +' v 5)]

def offZBody : List Sm := [.st (v 2 +' v 14) (k 0), .set 13 (v 13 +' v 13)]

def offZPost : List Sm := [.set 21 (k 0)]

def offMPre : List Sm :=
  [.st (v 20 +' v 15) (v 21), .set 25 (k 0), .cset (.lt (k 0) (v 15)) 25 (k 1), .set 22 (k 1)]

def offIncBody : List Sm :=
  [.ld 26 (v 2 +' v 16), .set 27 (v 25 *' v 26), .set 28 ((v 26 +' v 25) -' (k 2 *' v 27)),
   .set 25 (v 27), .st (v 2 +' v 16) (v 28), .set 22 (v 22 *' (k 4 -' (k 3 *' v 28)))]

def offMMid : List Sm := [.set 23 (k 0)]

def offGPre : List Sm :=
  [.ld 29 (v 8 +' v 17), .set 24 (k 0), .set 31 (v 7 +' (v 17 *' v 5))]

def offJBody : List Sm :=
  [.ld 30 (v 31 +' v 18), .ld 32 (v 2 +' v 18), .set 24 (v 24 +' (v 30 *' v 32))]

def offGPost : List Sm := [.set 33 (k 0), .cset (.lt (v 29) (v 24)) 33 (k 1), .set 23 (v 23 +' v 33)]

def offMPost : List Sm :=
  [.set 34 (k 0), .cset (.eq (v 23) (k 0)) 34 (k 1), .set 21 (v 21 +' (v 34 *' v 22))]

def offFin : List Sm :=
  [.st (v 20 +' v 13) (v 21), .set 35 (v 20 +' (v 13 +' k 1)), .st (v 35) (v 35 +' k 8),
   .st (v 35 +' k 1) (v 3), .st (v 35 +' k 2) (v 9), .st (v 35 +' k 3) (v 10),
   .st (v 35 +' k 4) (v 11), .st (v 35 +' k 5) (v 12), .st (v 35 +' k 6) (v 20),
   .st (v 35 +' k 7) (v 21), .set 0 (v 35)]

def offGroup : Stmt :=
  smStmt offGPre ;; (Stmt.for 18 (v 5) (smStmt offJBody) ;; smStmt offGPost)

def offMask : Stmt :=
  (smStmt offMPre ;; (Stmt.for 16 (v 5) (smStmt offIncBody) ;; smStmt offMMid)) ;;
  (smStmt [] ;; (Stmt.for 17 (v 6) offGroup ;; smStmt offMPost))

def h2q3ktOffBody : Stmt :=
  (smStmt offPre ;; (Stmt.for 14 (v 5) (smStmt offZBody) ;; smStmt offZPost)) ;;
  (smStmt [] ;; (Stmt.for 15 (v 13) offMask ;; smStmt offFin))

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankTabsOffInc` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `off`: the increment loop (binary increment of the bit array, and the
product `∏ (4 - 3·bit)`)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem off_prod_le (n : ℕ) (b : ℕ → ℕ) : ∏ k ∈ Finset.range n, (4-3*b k) ≤ 4^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, pow_succ]
    exact Nat.mul_le_mul ih (by omega)

/-- The invariant of the increment loop started in `s0`. -/
def OffIncInv (fr S : ℕ) (s0 : SlSt) (j : ℕ) (s : SlSt) : Prop :=
  s.ρ 16 = j ∧ (∀ x, x ≠ 16 → x ≠ 22 → x ≠ 25 → x ≠ 26 → x ≠ 27 → x ≠ 28 → s.ρ x = s0.ρ x) ∧
  (∀ z, (z < fr ∨ fr+S ≤ z) → s.μ z = s0.μ z) ∧ (∀ k, j ≤ k → s.μ (fr+k) = s0.μ (fr+k)) ∧
  (∀ k < j, 0 ≤ s.μ (fr+k) ∧ s.μ (fr+k) ≤ 1) ∧
  s.ρ 22 = ∏ k ∈ Finset.range j, (4-3*bt s.μ (fr+k)) ∧ s.ρ 25 ≤ 1 ∧
  ∑ k ∈ Finset.range j, bt s.μ (fr+k) * 2^k + s.ρ 25 * 2^j =
    ∑ k ∈ Finset.range j, bt s0.μ (fr+k) * 2^k + s0.ρ 25 ∧
  s0.r ⊆ s.r

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem off_inc_step {fr S : ℕ} {s0 : SlSt} (h20 : s0.ρ 2 = fr) (h25 : s0.ρ 25 ≤ 1)
    (h22 : s0.ρ 22 = 1) (hb0 : ∀ k < S, 0 ≤ s0.μ (fr+k) ∧ s0.μ (fr+k) ≤ 1)
    (hl : ∀ k < S, ((fr+k : ℕ) : ℤ) ∈ s0.r) (hfr : fr+S ≤ lim.space) (hsp : lim.space ≤ B)
    (h4 : 4^S ≤ B) (h8 : 8 ≤ B) {j : ℕ} (hj : j < S) {s : SlSt} (h : OffIncInv fr S s0 j s) :
    smOk ktE lim P d B offIncBody s ∧ smCost ktE offIncBody s ≤ 100 ∧
      OffIncInv fr S s0 (j+1) { smRun ktE offIncBody s with
        ρ := Function.update (smRun ktE offIncBody s).ρ 16 (j+1) } := by
  obtain ⟨i16, iρ, iμo, iμ, iμb, ip, ic, isum, ir⟩ := h
  have e2 : s.ρ 2 = fr := by rw [iρ 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num), h20]
  have hv := hb0 j hj
  have hvj : s.μ (fr+j) = s0.μ (fr+j) := iμ j le_rfl
  have hlj : ((fr+j : ℕ) : ℤ) ∈ s.r := ir (hl j hj)
  have hp4 : s.ρ 22 ≤ 4^j := by rw [ip]; exact off_prod_le _ _
  have h4j : 4^j * 4 ≤ 4^S := by rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) hj
  obtain ⟨c, hc⟩ : ∃ c, s.ρ 25 = c := ⟨_, rfl⟩
  rw [hc] at ic isum
  obtain ⟨c1, c2, c3, c4⟩ := off_carry (bt s0.μ (fr+j)) c (by unfold bt; omega) ic
  have hbj : ((bt s0.μ (fr+j) : ℕ) : ℤ) = s0.μ (fr+j) := by unfold bt; omega
  have hbt : (s.μ (fr+j)).toNat = bt s0.μ (fr+j) := by rw [hvj]; rfl
  generalize bt s0.μ (fr+j) = v at *
  obtain ⟨p, hp⟩ : ∃ p, s.ρ 22 = p := ⟨_, rfl⟩
  rw [hp] at hp4 ip
  refine ⟨?_, ?_, ?_⟩
  · simp +decide only [smOk, smRun, offIncBody, Sm.ok, Sm.step, slEv, slRok, Function.update_apply, e2, i16, hbt, hc, hp, ite_true, ite_false]
    have hpf : p * (4 - 3*(v + c - 2*(c*v))) ≤ B :=
      le_trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (by omega)
    have hcv : c * v ≤ B := by omega
    generalize c * v = w at *
    and_intros <;> first | trivial | assumption | omega | exact Int.natCast_nonneg _
  · simp [smCost, offIncBody, Sm.cost, Expr.cost]
  · simp +decide only [OffIncInv, smRun, offIncBody, Sm.step, slEv, Function.update_apply, e2, i16, hbt, hc, hp, ite_true, ite_false]
    have hbtj : ∀ nb : ℕ, bt (Function.update s.μ (fr+j) (nb : ℤ)) (fr+j) = nb := by
      intro nb; simp [bt]
    have hbtk : ∀ (nb : ℕ) k, k < j → bt (Function.update s.μ (fr+j) (nb : ℤ)) (fr+k) = bt s.μ (fr+k) := by
      intro nb k hk
      simp only [bt]; rw [Function.update_of_ne (by omega)]
    generalize v + c - 2 * (c * v) = nb at *
    generalize c * v = w at *
    refine ⟨trivial, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x h16 h22 h25 h26 h27 h28
      rw [if_neg h16, if_neg h22, if_neg h25, if_neg h28, if_neg h27, if_neg h26]
      exact iρ x h16 h22 h25 h26 h27 h28
    · intro z hz
      rw [if_neg (by omega)]; exact iμo z hz
    · intro k hk
      rw [if_neg (by omega)]; exact iμ k (by omega)
    · intro k hk
      by_cases hkj : k = j
      · subst hkj; simp only [if_true]; constructor <;> omega
      · rw [if_neg (by omega)]; exact iμb k (by omega)
    · have hP : ∏ k ∈ Finset.range j, (4 - 3 * bt (Function.update s.μ (fr+j) (nb : ℤ)) (fr+k)) =
          ∏ k ∈ Finset.range j, (4 - 3 * bt s.μ (fr+k)) :=
        Finset.prod_congr rfl (fun k hk => by rw [hbtk nb k (Finset.mem_range.mp hk)])
      rw [Finset.prod_range_succ, hP, hbtj, ← ip]
    · omega
    · have hS : ∑ k ∈ Finset.range j, bt (Function.update s.μ (fr+j) (nb : ℤ)) (fr+k) * 2^k =
          ∑ k ∈ Finset.range j, bt s.μ (fr+k) * 2^k :=
        Finset.sum_congr rfl (fun k hk => by rw [hbtk nb k (Finset.mem_range.mp hk)])
      have hbs0 : bt s0.μ (fr+j) = v := by unfold bt; omega
      rw [Finset.sum_range_succ, hS, hbtj, Finset.sum_range_succ, hbs0]
      have key : (nb + 2*w) * 2^j = (v + c) * 2^j := by rw [c2]
      rw [pow_succ]
      nlinarith [key, isum]
    · exact fun z hz => Set.mem_insert_of_mem _ (ir hz)

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankTabsOffGrp` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `off`: the site loop (count of the mask in one group) and the group loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The invariant of the site loop started in `s0`. -/
def OffJInv (fr : ℕ) (s0 : SlSt) (j : ℕ) (s : SlSt) : Prop :=
  s.ρ 18 = j ∧ (∀ x, x ≠ 18 → x ≠ 24 → x ≠ 30 → x ≠ 32 → s.ρ x = s0.ρ x) ∧
  s.μ = s0.μ ∧ s.r = s0.r ∧
  s.ρ 24 = ∑ k ∈ Finset.range j, bt s0.μ (s0.ρ 31+k) * bt s0.μ (fr+k)

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem off_j_step {fr S : ℕ} {s0 : SlSt} (h20 : s0.ρ 2 = fr) (h24 : s0.ρ 24 = 0)
    (hs : ∀ k < S, s0.ρ 31+k < lim.space ∧ ((s0.ρ 31+k : ℕ) : ℤ) ∈ s0.r ∧
      (s0.μ (s0.ρ 31+k) = 0 ∨ s0.μ (s0.ρ 31+k) = 1))
    (hb : ∀ k < S, fr+k < lim.space ∧ ((fr+k : ℕ) : ℤ) ∈ s0.r ∧ (s0.μ (fr+k) = 0 ∨ s0.μ (fr+k) = 1))
    (hsp : lim.space ≤ B) (hS : S ≤ B) {j : ℕ} (hj : j < S) {s : SlSt} (h : OffJInv fr s0 j s) :
    smOk ktE lim P d B offJBody s ∧ smCost ktE offJBody s ≤ 100 ∧
      OffJInv fr s0 (j+1) { smRun ktE offJBody s with
        ρ := Function.update (smRun ktE offJBody s).ρ 18 (j+1) } := by
  obtain ⟨i18, iρ, iμ, ir, ic⟩ := h
  have e2 : s.ρ 2 = fr := by rw [iρ 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num), h20]
  have e31 : s.ρ 31 = s0.ρ 31 := iρ 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨a1, a2, a3⟩ := hs j hj
  obtain ⟨b1, b2, b3⟩ := hb j hj
  have hbs : bt s0.μ (s0.ρ 31+j) ≤ 1 := by unfold bt; rcases a3 with h | h <;> rw [h] <;> simp
  have hbb : bt s0.μ (fr+j) ≤ 1 := by unfold bt; rcases b3 with h | h <;> rw [h] <;> simp
  have hsum : ∑ k ∈ Finset.range j, bt s0.μ (s0.ρ 31+k) * bt s0.μ (fr+k) ≤ j := by
    calc _ ≤ ∑ k ∈ Finset.range j, 1 := Finset.sum_le_sum fun k hk => by
          have h1 := hs k (by have := Finset.mem_range.mp hk; omega)
          have h2 := hb k (by have := Finset.mem_range.mp hk; omega)
          have u1 : bt s0.μ (s0.ρ 31+k) ≤ 1 := by
            unfold bt; rcases h1.2.2 with h | h <;> rw [h] <;> simp
          have u2 : bt s0.μ (fr+k) ≤ 1 := by
            unfold bt; rcases h2.2.2 with h | h <;> rw [h] <;> simp
          calc _ ≤ 1*1 := Nat.mul_le_mul u1 u2
            _ = 1 := rfl
      _ = j := by simp
  obtain ⟨u, hu⟩ : ∃ u, s.ρ 24 = u := ⟨_, rfl⟩
  rw [hu] at ic
  generalize hx1 : bt s0.μ (s0.ρ 31+j) = x1 at *
  generalize hx2 : bt s0.μ (fr+j) = x2 at *
  have h30 : (s0.μ (s0.ρ 31+j)).toNat = x1 := hx1
  have h32 : (s0.μ (fr+j)).toNat = x2 := hx2
  have hx : x1 * x2 ≤ 1 := by
    calc _ ≤ 1*1 := Nat.mul_le_mul hbs hbb
      _ = 1 := rfl
  refine ⟨?_, ?_, ?_⟩
  · simp +decide only [smOk, smRun, offJBody, Sm.ok, Sm.step, slEv, slRok, Function.update_apply,
      e2, e31, i18, hu, h30, h32, iμ, ir, ite_true, ite_false]
    have hu' : u + x1*x2 ≤ B := by omega
    generalize x1 * x2 = w at *
    and_intros <;> first | trivial | assumption | omega | exact Int.natCast_nonneg _
  · simp [smCost, offJBody, Sm.cost, Expr.cost]
  · simp +decide only [OffJInv, smRun, offJBody, Sm.step, slEv, Function.update_apply,
      e2, e31, i18, hu, h30, h32, iμ, ir, ite_true, ite_false]
    refine ⟨trivial, ?_, trivial, trivial, ?_⟩
    · intro x h18 h24' h30' h32'
      rw [if_neg h18, if_neg h24', if_neg h32', if_neg h30']
      exact iρ x h18 h24' h30' h32'
    · rw [Finset.sum_range_succ, ← ic, hx1, hx2]


/-- The count of the mask (the bit array at `fr`) in the group `g`. -/
def offCnt (μ : ℕ → ℤ) (fr S siteTab g : ℕ) : ℕ :=
  ∑ k ∈ Finset.range S, bt μ (siteTab+g*S+k) * bt μ (fr+k)

/-- The number of violated groups among the first `g`. -/
def offBad (μ : ℕ → ℤ) (fr S siteTab capTab g : ℕ) : ℕ :=
  ∑ g' ∈ Finset.range g, if bt μ (capTab+g') < offCnt μ fr S siteTab g' then 1 else 0

/-- The state after one group (the count of the group `s.ρ 17` is added to the violations). -/
def offGrpSt (S : ℕ) (s : SlSt) : SlSt :=
  smRun ktE offGPost (loopIt (smRun ktE offJBody) 18 (smRun ktE offGPre s) S)

/-- The invariant of the group loop started in `s0`. -/
def OffGInv (fr S : ℕ) (s0 : SlSt) (g : ℕ) (s : SlSt) : Prop :=
  s.ρ 17 = g ∧ (∀ x, x ≠ 17 → x ≠ 18 → x ≠ 23 → x ≠ 24 → x ≠ 29 → x ≠ 30 → x ≠ 31 → x ≠ 32 →
    x ≠ 33 → s.ρ x = s0.ρ x) ∧ s.μ = s0.μ ∧ s.r = s0.r ∧
  s.ρ 23 = offBad s0.μ fr S (s0.ρ 7) (s0.ρ 8) g

theorem off_g_step {fr S nG : ℕ} {s0 : SlSt} (h2 : s0.ρ 2 = fr) (h5 : s0.ρ 5 = S) (h23 : s0.ρ 23 = 0)
    (hsite : ∀ g < nG, ∀ k < S, s0.ρ 7+g*S+k < lim.space ∧ ((s0.ρ 7+g*S+k : ℕ) : ℤ) ∈ s0.r ∧
      (s0.μ (s0.ρ 7+g*S+k) = 0 ∨ s0.μ (s0.ρ 7+g*S+k) = 1))
    (hcap : ∀ g < nG, s0.ρ 8+g < lim.space ∧ ((s0.ρ 8+g : ℕ) : ℤ) ∈ s0.r ∧ 0 ≤ s0.μ (s0.ρ 8+g))
    (hb : ∀ k < S, fr+k < lim.space ∧ ((fr+k : ℕ) : ℤ) ∈ s0.r ∧ (s0.μ (fr+k) = 0 ∨ s0.μ (fr+k) = 1))
    (hsp : lim.space ≤ B) (hS : S ≤ B) (hnG : nG ≤ B) (hw : (B : ℤ) ≤ lim.word)
    (hgS : nG*S ≤ B) (hsB : s0.ρ 7+nG*S ≤ B) {g : ℕ} (hg : g < nG) {s : SlSt}
    (h : OffGInv fr S s0 g s) :
    Blk lim P d offGroup (offGrpSt S) (108*S+300) s ∧ (offGrpSt S s).ρ 17 = g ∧
      OffGInv fr S s0 (g+1) { offGrpSt S s with ρ := Function.update (offGrpSt S s).ρ 17 (g+1) } := by
  obtain ⟨i17, iρ, iμ, ir, ic⟩ := h
  have e2 : s.ρ 2 = fr := by rw [iρ 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h2]
  have e5 : s.ρ 5 = S := by rw [iρ 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h5]
  have e7 : s.ρ 7 = s0.ρ 7 := iρ 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e8 : s.ρ 8 = s0.ρ 8 := iρ 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨c1, c2, c3⟩ := hcap g hg
  have hgS' : g*S ≤ nG*S := Nat.mul_le_mul_right _ hg.le
  have hpre : smOk ktE lim P d B offGPre s := by
    simp +decide only [smOk, offGPre, Sm.ok, Sm.step, slEv, slRok, Function.update_apply, e5, e7, e8,
      i17, iμ, ir, ite_true, ite_false]
    and_intros <;> first | trivial | assumption | omega
  set s1 := smRun ktE offGPre s with hs1
  have f31 : s1.ρ 31 = s0.ρ 7+g*S := by
    rw [hs1]; simp +decide only [smRun, offGPre, Sm.step, slEv, Function.update_apply, e5, e7, i17,
      ite_true, ite_false]
  have f24 : s1.ρ 24 = 0 := by
    rw [hs1]; simp +decide only [smRun, offGPre, Sm.step, slEv, Function.update_apply, ite_true,
      ite_false]
  have f29 : s1.ρ 29 = bt s0.μ (s0.ρ 8+g) := by
    rw [hs1]; simp +decide only [smRun, offGPre, Sm.step, slEv, Function.update_apply, e8, i17, iμ,
      ite_true, ite_false]; rfl
  have fx : ∀ x, x ≠ 24 → x ≠ 29 → x ≠ 31 → s1.ρ x = s.ρ x := by
    intro x h24 h29 h31
    rw [hs1]; simp +decide only [smRun, offGPre, Sm.step, slEv, Function.update_apply]
    rw [if_neg h31, if_neg h24, if_neg h29]
  have fμ : s1.μ = s0.μ := by rw [hs1]; simp only [smRun, offGPre, Sm.step]; exact iμ
  have fr1 : s1.r = s0.r := by rw [hs1]; simp only [smRun, offGPre, Sm.step]; exact ir
  have f2 : s1.ρ 2 = fr := by rw [fx 2 (by norm_num) (by norm_num) (by norm_num), e2]
  have f5 : s1.ρ 5 = S := by rw [fx 5 (by norm_num) (by norm_num) (by norm_num), e5]
  have f23 : s1.ρ 23 = s.ρ 23 := fx 23 (by norm_num) (by norm_num) (by norm_num)
  have hbody : ∀ a ∈ offJBody, a.dest ≠ some 18 := by simp [offJBody, Sm.dest]
  have hrow : ∀ k < S, s1.ρ 31+k < lim.space ∧ ((s1.ρ 31+k : ℕ) : ℤ) ∈ s1.r ∧
      (s1.μ (s1.ρ 31+k) = 0 ∨ s1.μ (s1.ρ 31+k) = 1) := fun k hk => by
    rw [f31, fμ, fr1]; exact hsite g hg k hk
  have hbit : ∀ k < S, fr+k < lim.space ∧ ((fr+k : ℕ) : ℤ) ∈ s1.r ∧
      (s1.μ (fr+k) = 0 ∨ s1.μ (fr+k) = 1) := fun k hk => by
    rw [fμ, fr1]; exact hb k hk
  have hnS : (S : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hS) hw
  obtain ⟨hjb, hjI⟩ := blk_loop_sm (lim := lim) (P := P) (d := d) ktE hw 18 (v 5) S offJBody 100 s1
    (OffJInv fr s1) hbody (fun j s h => h.1)
    (by
      refine ⟨by simp, fun x h18 _ _ _ => by simp [Function.update_apply, h18], rfl, rfl, ?_⟩
      simp [f24])
    (fun j hj s h => off_j_step (by rw [f2]) f24 hrow hbit hsp hS hj h)
    (fun j hj s h => by
      have := h.2.1 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      refine ⟨trivial, ?_⟩
      simp only [slEv]; rw [this, f5])
    hnS
  set sJ := loopIt (smRun ktE offJBody) 18 s1 S with hsJ
  obtain ⟨j18, jρ, jμ, jr, jc⟩ := hjI
  have g29 : sJ.ρ 29 = bt s0.μ (s0.ρ 8+g) := by
    rw [jρ 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num), f29]
  have g23 : sJ.ρ 23 = offBad s0.μ fr S (s0.ρ 7) (s0.ρ 8) g := by
    rw [jρ 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num), f23, ic]
  have g24 : sJ.ρ 24 = offCnt s0.μ fr S (s0.ρ 7) g := by
    rw [jc, f31, fμ]; unfold offCnt; simp only [add_assoc]
  have gμ : sJ.μ = s0.μ := by rw [jμ, fμ]
  have gr : sJ.r = s0.r := by rw [jr, fr1]
  have hbadle : offBad s0.μ fr S (s0.ρ 7) (s0.ρ 8) g ≤ g := by
    unfold offBad
    calc _ ≤ ∑ g' ∈ Finset.range g, 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
      _ = g := by simp
  obtain ⟨cv, hcv⟩ : ∃ cv, offCnt s0.μ fr S (s0.ρ 7) g = cv := ⟨_, rfl⟩
  obtain ⟨bd, hbd⟩ : ∃ bd, offBad s0.μ fr S (s0.ρ 7) (s0.ρ 8) g = bd := ⟨_, rfl⟩
  obtain ⟨cp, hcp⟩ : ∃ cp, bt s0.μ (s0.ρ 8+g) = cp := ⟨_, rfl⟩
  rw [hcv] at g24; rw [hbd] at g23 hbadle; rw [hcp] at g29
  have hpost : smOk ktE lim P d B offGPost sJ := by
    simp +decide only [smOk, offGPost, Sm.ok, Sm.step, Cn.ok, Cn.b, slEv, slRok, Function.update_apply, g29, g24, g23,
      ite_true, ite_false]
    split_ifs <;> simp +decide only [slEv, slRok, Function.update_apply, ite_true, ite_false] <;>
      and_intros <;> first | trivial | assumption | omega
  have hblk := blk_seq (blk_sm ktE hw offGPre s hpre) (blk_seq hjb (blk_sm ktE hw offGPost sJ hpost))
  have hcP : smCost ktE offGPre s ≤ 100 := by simp [smCost, offGPre, Sm.cost, Expr.cost]
  have hcQ : smCost ktE offGPost sJ ≤ 100 := by simp [smCost, offGPost, Sm.cost, Expr.cost, Cn.cost]
  refine ⟨hblk.mono (by simp only [Expr.cost]; omega), ?_, ?_⟩
  · show (smRun ktE offGPost sJ).ρ 17 = g
    rw [smRun_ρ_ne ktE offGPost sJ (x := 17) (by simp [offGPost, Sm.dest]),
      jρ 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      fx 17 (by norm_num) (by norm_num) (by norm_num), i17]
  · show OffGInv fr S s0 (g+1) { smRun ktE offGPost sJ with
      ρ := Function.update (smRun ktE offGPost sJ).ρ 17 (g+1) }
    have h17 : sJ.ρ 17 = g := by
      rw [jρ 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        fx 17 (by norm_num) (by norm_num) (by norm_num), i17]
    have hreg : ∀ x, x ≠ 17 → x ≠ 18 → x ≠ 23 → x ≠ 24 → x ≠ 29 → x ≠ 30 → x ≠ 31 → x ≠ 32 →
        x ≠ 33 → sJ.ρ x = s0.ρ x := fun x h17 h18 h23 h24 h29 h30 h31 h32 h33 => by
      rw [jρ x h18 h24 h30 h32, fx x h24 h29 h31, iρ x h17 h18 h23 h24 h29 h30 h31 h32 h33]
    simp +decide only [OffGInv, smRun, offGPost, Sm.step, Cn.b, slEv, Function.update_apply, g29, g24,
      g23, gμ, gr, ite_true, ite_false]
    have hbad : offBad s0.μ fr S (s0.ρ 7) (s0.ρ 8) (g+1) =
        offBad s0.μ fr S (s0.ρ 7) (s0.ρ 8) g +
          (if bt s0.μ (s0.ρ 8+g) < offCnt s0.μ fr S (s0.ρ 7) g then 1 else 0) := by
      unfold offBad; exact Finset.sum_range_succ _ _
    rw [hbad, hbd, hcp, hcv]
    refine ⟨trivial, fun x h17 h18 h23 h24 h29 h30 h31 h32 h33 => ?_, trivial, trivial, ?_⟩
    · rw [if_neg h17, if_neg h23]
      by_cases hlt : cp < cv
      · simp only [hlt, decide_true, ite_true, Function.update_apply, if_neg h33]
        exact hreg x h17 h18 h23 h24 h29 h30 h31 h32 h33
      · simp only [hlt, decide_false, Bool.false_eq_true, ite_false, Function.update_apply, if_neg h33]
        exact hreg x h17 h18 h23 h24 h29 h30 h31 h32 h33
    · by_cases hlt : cp < cv
      · simp [hlt, Function.update_apply, g23]
      · simp [hlt, Function.update_apply, g23]

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankTabsOffMaskA` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `off`: one mask, part A (store the offset, increment the bit array)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The context of the mask loop (started in `s00`): registers, space, tables, and the sizes. -/
structure OffCtx (lim : Limits) (B fr S nG : ℕ) (s00 : SlSt) (szD : ℕ → ℕ) : Prop where
  r2 : s00.ρ 2 = fr
  r5 : s00.ρ 5 = S
  r6 : s00.ρ 6 = nG
  r13 : s00.ρ 13 = 2^S
  r20 : s00.ρ 20 = fr+S
  sp : fr+S+2^S+1+8 ≤ lim.space
  hsp : lim.space ≤ B
  h5 : 5^S ≤ B
  hnG : nG ≤ B
  hgS : nG*S ≤ B
  hsB : s00.ρ 7+nG*S ≤ B
  hsite : ∀ g < nG, ∀ k < S, s00.ρ 7+g*S+k < fr ∧ ((s00.ρ 7+g*S+k : ℕ) : ℤ) ∈ s00.r ∧
    (s00.μ (s00.ρ 7+g*S+k) = 0 ∨ s00.μ (s00.ρ 7+g*S+k) = 1)
  hcap : ∀ g < nG, s00.ρ 8+g < fr ∧ ((s00.ρ 8+g : ℕ) : ℤ) ∈ s00.r ∧ 0 ≤ s00.μ (s00.ρ 8+g)
  hacc : ∀ m ≤ 2^S, ∑ j ∈ Finset.range m, szD j ≤ B
  hszD : ∀ m < 2^S, ∀ b : ℕ → ℕ, (∀ k < S, b k ≤ 1) → ∑ k ∈ Finset.range S, b k * 2^k = m →
    szD m = if ∀ g < nG, ∑ k ∈ Finset.range S, bt s00.μ (s00.ρ 7+g*S+k) * b k ≤
        bt s00.μ (s00.ρ 8+g) then ∏ k ∈ Finset.range S, (4-3*b k) else 0

/-- The invariant of the mask loop: before round `m`, the bit array holds `m-1`. -/
def OffOInv (fr S : ℕ) (szD : ℕ → ℕ) (s00 : SlSt) (m : ℕ) (s : SlSt) : Prop :=
  s.ρ 15 = m ∧ (∀ x, (x ≤ 14 ∨ x = 20) → s.ρ x = s00.ρ x) ∧
  s.ρ 21 = ∑ j ∈ Finset.range m, szD j ∧ (∀ z < fr, s.μ z = s00.μ z) ∧
  (∀ k < S, 0 ≤ s.μ (fr+k) ∧ s.μ (fr+k) ≤ 1) ∧
  ∑ k ∈ Finset.range S, bt s.μ (fr+k) * 2^k = m-1 ∧
  (∀ j < m, s.μ (fr+S+j) = ((∑ i ∈ Finset.range j, szD i : ℕ) : ℤ)) ∧
  s00.r ⊆ s.r ∧ (∀ k < S, ((fr+k : ℕ) : ℤ) ∈ s.r) ∧ (∀ j < m, ((fr+S+j : ℕ) : ℤ) ∈ s.r)

/-- The state after the store, the increment loop, and `bad := 0`. -/
def offIncSt (S : ℕ) (s : SlSt) : SlSt :=
  smRun ktE offMMid (loopIt (smRun ktE offIncBody) 16 (smRun ktE offMPre s) S)

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem off_mask_A {fr S nG : ℕ} {s00 : SlSt} {szD : ℕ → ℕ} (hc : OffCtx lim B fr S nG s00 szD)
    (hw : (B : ℤ) ≤ lim.word) {m : ℕ} (hm : m < 2^S) {s : SlSt} (h : OffOInv fr S szD s00 m s) :
    Blk lim P d (smStmt offMPre ;; (Stmt.for 16 (v 5) (smStmt offIncBody) ;; smStmt offMMid))
      (offIncSt S) (108*S+300) s ∧
    (∀ x, x ≠ 16 → x ≠ 22 → x ≠ 23 → x ≠ 25 → x ≠ 26 → x ≠ 27 → x ≠ 28 →
      (offIncSt S s).ρ x = s.ρ x) ∧ (offIncSt S s).ρ 23 = 0 ∧
    (offIncSt S s).ρ 22 = ∏ k ∈ Finset.range S, (4-3*bt (offIncSt S s).μ (fr+k)) ∧
    (∀ k < S, 0 ≤ (offIncSt S s).μ (fr+k) ∧ (offIncSt S s).μ (fr+k) ≤ 1) ∧
    ∑ k ∈ Finset.range S, bt (offIncSt S s).μ (fr+k) * 2^k = m ∧
    (∀ z, (z < fr ∨ fr+S ≤ z) → (offIncSt S s).μ z = Function.update s.μ (fr+S+m) (s.ρ 21 : ℤ) z) ∧
    s.r ⊆ (offIncSt S s).r ∧ ((fr+S+m : ℕ) : ℤ) ∈ (offIncSt S s).r := by
  obtain ⟨i15, iρ, i21, iμ, ib, isum, ioff, ir, ilb, ilo⟩ := h
  have e2 : s.ρ 2 = fr := by rw [iρ 2 (by omega), hc.r2]
  have e20 : s.ρ 20 = fr+S := by rw [iρ 20 (by omega), hc.r20]
  have e5 : s.ρ 5 = S := by rw [iρ 5 (by omega), hc.r5]
  have hK : 2^S ≤ 5^S := Nat.pow_le_pow_left (by norm_num) _
  have hS5 : S < 2^S := Nat.lt_two_pow_self
  have h4 : 4^S ≤ B := le_trans (Nat.pow_le_pow_left (by norm_num) _) hc.h5
  have h5 := hc.h5
  have hsp := hc.hsp
  have hsp2 := hc.sp
  have hSB : S ≤ B := by omega
  have h8 : 8 ≤ B := by omega
  have hacc := hc.hacc m hm.le
  rw [← i21] at hacc
  have hpre : smOk ktE lim P d B offMPre s := by
    by_cases hm0 : 0 < m
    · simp +decide only [smOk, offMPre, Sm.ok, Sm.step, Cn.ok, Cn.b, slEv, slRok, Function.update_apply,
        e20, i15, hm0, ite_true, ite_false, decide_true]
      and_intros <;> first | trivial | assumption | omega
    · simp +decide only [smOk, offMPre, Sm.ok, Sm.step, Cn.ok, Cn.b, slEv, slRok, Function.update_apply,
        e20, i15, hm0, ite_true, ite_false, decide_false]
      and_intros <;> first | trivial | assumption | omega
  set sP := smRun ktE offMPre s with hsP
  have p25 : sP.ρ 25 = if 0 < m then 1 else 0 := by
    rw [hsP]; by_cases hm0 : 0 < m <;>
      simp +decide [smRun, offMPre, Sm.step, Cn.b, slEv, Function.update_apply, i15, hm0]
  have p22 : sP.ρ 22 = 1 := by
    rw [hsP]; simp +decide only [smRun, offMPre, Sm.step, slEv, Function.update_apply]
    split_ifs <;> rfl
  have pμ : sP.μ = Function.update s.μ (fr+S+m) ((s.ρ 21 : ℕ) : ℤ) := by
    rw [hsP]; simp +decide only [smRun, offMPre, Sm.step, slEv, Function.update_apply, e20, i15]
  have pr : sP.r = insert (((fr+S+m : ℕ)) : ℤ) s.r := by
    rw [hsP]; simp +decide only [smRun, offMPre, Sm.step, slEv, Function.update_apply, e20, i15]
  have pρ : ∀ x, x ≠ 22 → x ≠ 25 → sP.ρ x = s.ρ x := by
    intro x h22 h25
    rw [hsP]; simp +decide only [smRun, offMPre, Sm.step, slEv, Function.update_apply]
    split_ifs <;> simp_all
  have pb : ∀ k < S, 0 ≤ sP.μ (fr+k) ∧ sP.μ (fr+k) ≤ 1 := fun k hk => by
    rw [pμ, Function.update_of_ne (by omega)]; exact ib k hk
  have pmem : ∀ k, k < S → sP.μ (fr+k) = s.μ (fr+k) := fun k hk => by
    rw [pμ, Function.update_of_ne (by omega)]
  have hbody : ∀ a ∈ offIncBody, a.dest ≠ some 16 := by simp [offIncBody, Sm.dest]
  have hnS : (S : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hSB) hw
  have p2 : sP.ρ 2 = fr := by rw [pρ 2 (by norm_num) (by norm_num), e2]
  have p25' : sP.ρ 25 ≤ 1 := by rw [p25]; split_ifs <;> omega
  obtain ⟨hjb, hjI⟩ := blk_loop_sm (lim := lim) (P := P) (d := d) ktE hw 16 (v 5) S offIncBody 100 sP
    (OffIncInv fr S sP) hbody (fun j s h => h.1)
    (by
      refine ⟨by simp, fun x h16 _ _ _ _ _ => by simp [Function.update_apply, h16], fun z _ => rfl,
        fun k _ => rfl, fun k hk => absurd hk (by omega), by simp [p22], by simpa using p25', by simp,
        Set.Subset.refl _⟩)
    (fun j hj s' h' => off_inc_step p2 p25' p22 pb (fun k hk => by rw [pr]; exact Set.mem_insert_of_mem _ (ilb k hk))
      (by omega) hsp h4 h8 hj h')
    (fun j hj s' h' => by
      have := h'.2.1 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      refine ⟨trivial, ?_⟩
      simp only [slEv]; rw [this, pρ 5 (by norm_num) (by norm_num), e5])
    hnS
  set sI := loopIt (smRun ktE offIncBody) 16 sP S with hsI
  obtain ⟨j16, jρ, jμo, jμ, jμb, jp, jc, jsum, jr⟩ := hjI
  have hsumP : ∑ k ∈ Finset.range S, bt sP.μ (fr+k) * 2^k = m-1 :=
    (Finset.sum_congr rfl (fun k hk => by rw [show bt sP.μ (fr+k) = bt s.μ (fr+k) from by
      unfold bt; rw [pmem k (Finset.mem_range.mp hk)]])).trans isum
  have hcarry : sI.ρ 25 = 0 ∧ ∑ k ∈ Finset.range S, bt sI.μ (fr+k) * 2^k = m := by
    rw [hsumP, p25] at jsum
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp jc with h0 | h1
    · rw [h0] at jsum; refine ⟨h0, ?_⟩; split_ifs at jsum <;> omega
    · rw [h1] at jsum; split_ifs at jsum <;> omega
  have hmid : ∀ x, x ≠ 23 → (smRun ktE offMMid sI).ρ x = sI.ρ x := fun x hx => by
    simp [smRun, offMMid, Sm.step, Function.update_apply, hx]
  have hm23 : (smRun ktE offMMid sI).ρ 23 = 0 := by simp [smRun, offMMid, Sm.step, slEv]
  have hmμ : (smRun ktE offMMid sI).μ = sI.μ := rfl
  have hmr : (smRun ktE offMMid sI).r = sI.r := rfl
  have hblk := blk_seq (blk_sm ktE hw offMPre s hpre)
    (blk_seq hjb (blk_sm ktE hw offMMid sI (by simp [smOk, offMMid, Sm.ok, slRok])))
  have hcP : smCost ktE offMPre s ≤ 100 := by simp [smCost, offMPre, Sm.cost, Expr.cost, Cn.cost]
  have hcQ : smCost ktE offMMid sI ≤ 100 := by simp [smCost, offMMid, Sm.cost, Expr.cost]
  refine ⟨hblk.mono (by simp only [Expr.cost]; omega), ?_, ?_, ?_, ?_, hcarry.2, ?_, ?_, ?_⟩
  · intro x h16 h22 h23 h25 h26 h27 h28
    show (smRun ktE offMMid sI).ρ x = _
    rw [hmid x h23, jρ x h16 h22 h25 h26 h27 h28, pρ x h22 h25]
  · exact hm23
  · show (smRun ktE offMMid sI).ρ 22 = ∏ k ∈ Finset.range S, (4-3*bt (smRun ktE offMMid sI).μ (fr+k))
    rw [hmid 22 (by norm_num), jp, hmμ]
  · exact jμb
  · intro z hz
    show (smRun ktE offMMid sI).μ z = _
    rw [hmμ, jμo z hz, pμ]
  · show s.r ⊆ (smRun ktE offMMid sI).r
    rw [hmr]
    intro z hz
    exact jr (by rw [pr]; exact Set.mem_insert_of_mem _ hz)
  · show _ ∈ (smRun ktE offMMid sI).r
    rw [hmr]
    exact jr (by rw [pr]; exact Set.mem_insert _ _)

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankTabsOffMaskB` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `off`: one mask, part B (validity, size, the next offset)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The state after one mask. -/
def offMaskSt (S nG : ℕ) (s : SlSt) : SlSt :=
  smRun ktE offMPost (loopIt (offGrpSt S) 17 (offIncSt S s) nG)

theorem off_bad_zero_iff (μ : ℕ → ℤ) (fr S siteTab capTab nG : ℕ) :
    offBad μ fr S siteTab capTab nG = 0 ↔ ∀ g < nG, offCnt μ fr S siteTab g ≤ bt μ (capTab+g) := by
  unfold offBad
  rw [Finset.sum_eq_zero_iff]
  refine forall_congr' fun g => ?_
  simp only [Finset.mem_range]
  refine imp_congr_right fun _ => ?_
  split_ifs with h <;> simp [h] <;> omega

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem off_mask_step {fr S nG : ℕ} {s00 : SlSt} {szD : ℕ → ℕ} (hc : OffCtx lim B fr S nG s00 szD)
    (hw : (B : ℤ) ≤ lim.word) {m : ℕ} (hm : m < 2^S) {s : SlSt} (h : OffOInv fr S szD s00 m s) :
    Blk lim P d offMask (offMaskSt S nG) (nG*(108*S+308)+108*S+420) s ∧
      (offMaskSt S nG s).ρ 15 = m ∧
      OffOInv fr S szD s00 (m+1) { offMaskSt S nG s with
        ρ := Function.update (offMaskSt S nG s).ρ 15 (m+1) } := by
  have hA := off_mask_A (P := P) (d := d) hc hw hm h
  obtain ⟨hAb, hAρ, hA23, hA22, hAb01, hAsum, hAμ, hAr1, hAr2⟩ := hA
  obtain ⟨i15, iρ, i21, iμ, ib, isum, ioff, ir, ilb, ilo⟩ := h
  set sM := offIncSt S s with hsM
  have h5 := hc.h5
  have hsp := hc.hsp
  have hsp2 := hc.sp
  have hK : 2^S ≤ 5^S := Nat.pow_le_pow_left (by norm_num) _
  have hS5 : S < 2^S := Nat.lt_two_pow_self
  have hSB : S ≤ B := by omega
  have hreg : ∀ x, (x ≤ 14 ∨ x = 20) → sM.ρ x = s00.ρ x := fun x hx => by
    rw [hAρ x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), iρ x hx]
  have hμfr : ∀ z < fr, sM.μ z = s00.μ z := fun z hz => by
    rw [hAμ z (Or.inl hz), Function.update_of_ne (by omega), iμ z hz]
  have hrs : s00.r ⊆ sM.r := ir.trans hAr1
  have m2 : sM.ρ 2 = fr := by rw [hreg 2 (by omega), hc.r2]
  have m5 : sM.ρ 5 = S := by rw [hreg 5 (by omega), hc.r5]
  have m6 : sM.ρ 6 = nG := by rw [hreg 6 (by omega), hc.r6]
  have m7 : sM.ρ 7 = s00.ρ 7 := hreg 7 (by omega)
  have m8 : sM.ρ 8 = s00.ρ 8 := hreg 8 (by omega)
  have hsite' : ∀ g < nG, ∀ k < S, sM.ρ 7+g*S+k < lim.space ∧ ((sM.ρ 7+g*S+k : ℕ) : ℤ) ∈ sM.r ∧
      (sM.μ (sM.ρ 7+g*S+k) = 0 ∨ sM.μ (sM.ρ 7+g*S+k) = 1) := fun g hg k hk => by
    obtain ⟨a1, a2, a3⟩ := hc.hsite g hg k hk
    rw [m7]
    exact ⟨by omega, hrs a2, by rw [hμfr _ a1]; exact a3⟩
  have hcap' : ∀ g < nG, sM.ρ 8+g < lim.space ∧ ((sM.ρ 8+g : ℕ) : ℤ) ∈ sM.r ∧ 0 ≤ sM.μ (sM.ρ 8+g) :=
    fun g hg => by
    obtain ⟨a1, a2, a3⟩ := hc.hcap g hg
    rw [m8]
    exact ⟨by omega, hrs a2, by rw [hμfr _ a1]; exact a3⟩
  have hb' : ∀ k < S, fr+k < lim.space ∧ ((fr+k : ℕ) : ℤ) ∈ sM.r ∧
      (sM.μ (fr+k) = 0 ∨ sM.μ (fr+k) = 1) := fun k hk => by
    have := hAb01 k hk
    exact ⟨by omega, hAr1 (ilb k hk), by omega⟩
  have hnG' : (nG : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hc.hnG) hw
  obtain ⟨hgb, hgI⟩ := blk_loop (lim := lim) (P := P) (d := d) hw 17 (v 6) nG offGroup (offGrpSt S)
    (108*S+300) sM (OffGInv fr S sM)
    (by
      refine ⟨by simp, fun x h17 _ _ _ _ _ _ _ _ => by simp [Function.update_apply, h17], rfl, rfl, ?_⟩
      simp [offBad, hA23])
    (fun g hg s' h' => off_g_step m2 m5 hA23 hsite' hcap' hb' hsp hSB hc.hnG hw hc.hgS
      (by rw [m7]; exact hc.hsB) hg h')
    (fun g hg s' h' => by
      have := h'.2.1 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      refine ⟨trivial, ?_⟩
      simp only [slEv]; rw [this, m6])
    hnG'
  set sG := loopIt (offGrpSt S) 17 sM nG with hsG
  obtain ⟨g17, gρ, gμ, gr, gbad⟩ := hgI
  have q21 : sG.ρ 21 = s.ρ 21 := by
    rw [gρ 21 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num), hAρ 21 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  have q22 : sG.ρ 22 = ∏ k ∈ Finset.range S, (4-3*bt sM.μ (fr+k)) := by
    rw [gρ 22 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num), hA22]
  have hbb : ∀ k < S, bt sM.μ (fr+k) ≤ 1 := fun k hk => by
    have := hAb01 k hk; unfold bt; omega
  have hcond : (∀ g < nG, offCnt sM.μ fr S (sM.ρ 7) g ≤ bt sM.μ (sM.ρ 8+g)) ↔
      ∀ g < nG, ∑ k ∈ Finset.range S, bt s00.μ (s00.ρ 7+g*S+k) * bt sM.μ (fr+k) ≤
        bt s00.μ (s00.ρ 8+g) := by
    refine forall_congr' fun g => imp_congr_right fun hg => ?_
    have e1 : bt sM.μ (sM.ρ 8+g) = bt s00.μ (s00.ρ 8+g) := by
      unfold bt; rw [m8, hμfr _ (hc.hcap g hg).1]
    have e2 : offCnt sM.μ fr S (sM.ρ 7) g =
        ∑ k ∈ Finset.range S, bt s00.μ (s00.ρ 7+g*S+k) * bt sM.μ (fr+k) := by
      unfold offCnt
      refine Finset.sum_congr rfl fun k hk => ?_
      have := (hc.hsite g hg k (Finset.mem_range.mp hk)).1
      unfold bt; rw [m7, hμfr _ this]
    rw [e1, e2]
  have hsz : szD m = if offBad sM.μ fr S (sM.ρ 7) (sM.ρ 8) nG = 0 then sM.ρ 22 else 0 := by
    rw [hc.hszD m hm (fun k => bt sM.μ (fr+k)) hbb hAsum, hA22]
    simp only [off_bad_zero_iff, hcond]
  obtain ⟨bd, hbd⟩ : ∃ bd, offBad sM.μ fr S (sM.ρ 7) (sM.ρ 8) nG = bd := ⟨_, rfl⟩
  rw [hbd] at gbad hsz
  obtain ⟨pp, hpp⟩ : ∃ pp, sM.ρ 22 = pp := ⟨_, rfl⟩
  rw [hpp] at hsz
  have q22' : sG.ρ 22 = pp := by rw [gρ 22 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), hpp]
  have hacc := hc.hacc (m+1) hm
  rw [Finset.sum_range_succ, ← i21, hsz] at hacc
  have hpost : smOk ktE lim P d B offMPost sG := by
    by_cases hz : bd = 0
    · simp +decide only [smOk, offMPost, Sm.ok, Sm.step, Cn.ok, Cn.b, slEv, slRok,
        Function.update_apply, q21, q22', gbad, hz, ite_true, ite_false, decide_true]
      rw [if_pos hz] at hacc
      and_intros <;> first | trivial | assumption | omega
    · simp +decide only [smOk, offMPost, Sm.ok, Sm.step, Cn.ok, Cn.b, slEv, slRok,
        Function.update_apply, q21, q22', gbad, hz, ite_true, ite_false, decide_false]
      rw [if_neg hz] at hacc
      and_intros <;> first | trivial | assumption | omega
  have hF21 : (smRun ktE offMPost sG).ρ 21 = s.ρ 21 + szD m := by
    rw [hsz]; by_cases hz : bd = 0
    · simp +decide [smRun, offMPost, Sm.step, Cn.b, slEv, Function.update_apply, q21, q22', gbad, hz]
    · simp +decide [smRun, offMPost, Sm.step, Cn.b, slEv, Function.update_apply, q21, q22', gbad, hz]
  have hFx : ∀ x, x ≠ 21 → x ≠ 34 → (smRun ktE offMPost sG).ρ x = sG.ρ x := fun x h21 h34 => by
    rw [smRun_ρ_ne ktE offMPost sG (x := x) (by
      intro a ha; simp only [offMPost, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> simp [Sm.dest] <;> omega)]
  have hFμ : (smRun ktE offMPost sG).μ = sG.μ := rfl
  have hFr : (smRun ktE offMPost sG).r = sG.r := rfl
  have hblk := blk_seq hAb (blk_seq (blk_sm ktE hw [] sM trivial)
    (blk_seq hgb (blk_sm ktE hw offMPost sG hpost)))
  have hcQ : smCost ktE offMPost sG ≤ 100 := by simp [smCost, offMPost, Sm.cost, Expr.cost, Cn.cost]
  have hF15 : (offMaskSt S nG s).ρ 15 = m := by
    show (smRun ktE offMPost sG).ρ 15 = m
    rw [hFx 15 (by norm_num) (by norm_num),
      gρ 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num),
      hAρ 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num), i15]
  refine ⟨hblk.mono (by simp only [Expr.cost, smCost]; rw [show 1+(108*S+300)+7 = 108*S+308 by omega]; omega), hF15, ?_⟩
  show OffOInv fr S szD s00 (m+1) { smRun ktE offMPost sG with
    ρ := Function.update (smRun ktE offMPost sG).ρ 15 (m+1) }
  have hμF' : (smRun ktE offMPost sG).μ = sM.μ := hFμ.trans gμ
  have hμF : ∀ z, (smRun ktE offMPost sG).μ z = sM.μ z := fun z => by rw [hμF']
  have hrF : sM.r ⊆ (smRun ktE offMPost sG).r := by rw [hFr, gr]
  refine ⟨by simp, fun x hx => ?_, ?_, fun z hz => ?_, fun k hk => ?_, ?_, fun j hj => ?_,
    ir.trans (hAr1.trans hrF), fun k hk => hrF (hAr1 (ilb k hk)), fun j hj => ?_⟩
  · have h15 : x ≠ 15 := by omega
    simp only [Function.update_apply, if_neg h15]
    rw [hFx x (by omega) (by omega),
      gρ x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega), hreg x hx]
  · simp only [Function.update_apply, show (21:ℕ) ≠ 15 by norm_num, if_false]
    rw [hF21, i21, Finset.sum_range_succ]
  · simp only [hμF]; exact (hμfr z hz)
  · simp only [hμF]; exact hAb01 k hk
  · rw [hμF', hAsum]; omega
  · simp only [hμF]
    rw [hAμ _ (Or.inr (by omega))]
    by_cases hjm : j = m
    · subst hjm; simp [i21]
    · rw [Function.update_of_ne (by omega)]; exact ioff j (by omega)
  · by_cases hjm : j = m
    · subst hjm; exact hrF hAr2
    · exact hrF (hAr1 (ilo j (by omega)))

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankTabsOffInit` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `off`: the prologue (registers) and the zeroing loop (`K = 2^S`, bits := 0)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem off_getD3 (b r fr x : ℕ) (hx : 3 ≤ x) : [b, r, fr].getD x 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp only [List.length_cons, List.length_nil]; omega)]
  rfl

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem off_pre {b r fr rw dsc S nG siteTab capTab powT mid cut repT : ℕ} {mem : ℕ → ℤ}
    {live : Set ℤ} (hrf : r+6 ≤ fr) (hfr : fr ≤ lim.space) (hrw : rw+3 < fr) (hdsc : dsc+3 < fr)
    (m1 : mem (r+1) = rw) (m2 : mem (r+2) = powT) (m3 : mem (r+3) = mid) (m4 : mem (r+4) = cut)
    (m5 : mem (r+5) = repT) (l1 : ((r+1 : ℕ) : ℤ) ∈ live) (l2 : ((r+2 : ℕ) : ℤ) ∈ live)
    (l3 : ((r+3 : ℕ) : ℤ) ∈ live) (l4 : ((r+4 : ℕ) : ℤ) ∈ live) (l5 : ((r+5 : ℕ) : ℤ) ∈ live)
    (n2 : mem (rw+2) = dsc) (k2 : ((rw+2 : ℕ) : ℤ) ∈ live)
    (q0 : mem dsc = S) (q1 : mem (dsc+1) = nG) (q2 : mem (dsc+2) = siteTab) (q3 : mem (dsc+3) = capTab)
    (j0 : ((dsc : ℕ) : ℤ) ∈ live) (j1 : ((dsc+1 : ℕ) : ℤ) ∈ live) (j2 : ((dsc+2 : ℕ) : ℤ) ∈ live)
    (j3 : ((dsc+3 : ℕ) : ℤ) ∈ live) (hsp : lim.space ≤ B) (hSB : fr+S ≤ B) (h2 : 2 ≤ B) :
    smOk ktE lim P d B offPre (m3init [b,r,fr] mem live) ∧
    (let ρ := (smRun ktE offPre (m3init [b,r,fr] mem live)).ρ;
      ρ 0 = b ∧ ρ 1 = r ∧ ρ 2 = fr ∧ ρ 3 = rw ∧ ρ 4 = dsc ∧ ρ 5 = S ∧ ρ 6 = nG ∧ ρ 7 = siteTab ∧
        ρ 8 = capTab ∧ ρ 9 = powT ∧ ρ 10 = mid ∧ ρ 11 = cut ∧ ρ 12 = repT ∧ ρ 13 = 1 ∧
        ρ 20 = fr+S ∧ (∀ x, 14 ≤ x → x ≠ 20 → ρ x = 0)) ∧
    (smRun ktE offPre (m3init [b,r,fr] mem live)).μ = mem ∧
    (smRun ktE offPre (m3init [b,r,fr] mem live)).r = live := by
  simp +decide only [smOk, smRun, offPre, Sm.ok, Sm.step, slEv, slRok, m3init,
    Function.update_apply, m1, m2, m3, m4, m5, n2, q0, q1, q2, q3, Int.toNat_natCast,
    List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, ite_true, ite_false]
  refine ⟨?_, ?_, ?_⟩
  · and_intros <;> first | trivial | assumption | omega | exact Int.natCast_nonneg _
  · refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, trivial, trivial, ?_⟩
    intro x h14 h20
    have hn : ∀ y, y ≤ 13 → x ≠ y := fun y hy => by omega
    simp only [h20, hn 13 (by omega), hn 12 (by omega), hn 11 (by omega), hn 10 (by omega),
      hn 9 (by omega), hn 8 (by omega), hn 7 (by omega), hn 6 (by omega), hn 5 (by omega),
      hn 4 (by omega), hn 3 (by omega), hn 2 (by omega), hn 1 (by omega), hn 0 (by omega), if_false]
    exact off_getD3 b r fr x (by omega)
  · and_intros <;> first | rfl | trivial

/-- The invariant of the zeroing loop started in `s0`. -/
def OffZInv (fr : ℕ) (s0 : SlSt) (j : ℕ) (s : SlSt) : Prop :=
  s.ρ 14 = j ∧ (∀ x, x ≠ 13 → x ≠ 14 → s.ρ x = s0.ρ x) ∧ s.ρ 13 = 2^j ∧
  (∀ z, (z < fr ∨ fr+j ≤ z) → s.μ z = s0.μ z) ∧ (∀ k < j, s.μ (fr+k) = 0) ∧ s0.r ⊆ s.r ∧
  (∀ k < j, ((fr+k : ℕ) : ℤ) ∈ s.r)

theorem off_z_step {fr S : ℕ} {s0 : SlSt} (h2 : s0.ρ 2 = fr) (hfr : fr+S ≤ lim.space)
    (hsp : lim.space ≤ B) (hK : 2^S ≤ B) {j : ℕ} (hj : j < S) {s : SlSt} (h : OffZInv fr s0 j s) :
    smOk ktE lim P d B offZBody s ∧ smCost ktE offZBody s ≤ 100 ∧
      OffZInv fr s0 (j+1) { smRun ktE offZBody s with
        ρ := Function.update (smRun ktE offZBody s).ρ 14 (j+1) } := by
  obtain ⟨i14, iρ, i13, iμ, iz, ir, ilv⟩ := h
  have e2 : s.ρ 2 = fr := by rw [iρ 2 (by norm_num) (by norm_num), h2]
  have h2j : 2^j * 2 ≤ 2^S := by rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) hj
  refine ⟨?_, ?_, ?_⟩
  · simp +decide only [smOk, offZBody, Sm.ok, Sm.step, slEv, slRok, Function.update_apply, e2, i14,
      i13, ite_true, ite_false]
    and_intros <;> first | trivial | assumption | omega
  · simp [smCost, offZBody, Sm.cost, Expr.cost]
  · simp +decide only [OffZInv, smRun, offZBody, Sm.step, slEv, Function.update_apply, e2, i14, i13,
      ite_true, ite_false]
    refine ⟨trivial, fun x h13 h14 => ?_, by rw [pow_succ]; ring, fun z hz => ?_, fun k hk => ?_,
      fun z hz => Set.mem_insert_of_mem _ (ir hz), fun k hk => ?_⟩
    · rw [if_neg h14, if_neg h13]; exact iρ x h13 h14
    · rw [if_neg (by omega)]; exact iμ z (by omega)
    · by_cases hkj : k = j
      · subst hkj; simp
      · rw [if_neg (by omega)]; exact iz k (by omega)
    · by_cases hkj : k = j
      · subst hkj; exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (ilv k (by omega))

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankTabsOffFin` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `off`: the epilogue (last offset and the record)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem off_fin {fr S K cnt rw powT mid cut repT : ℕ} (sK : SlSt) (e13 : sK.ρ 13 = K)
    (e20 : sK.ρ 20 = fr+S) (e21 : sK.ρ 21 = cnt) (e3 : sK.ρ 3 = rw) (e9 : sK.ρ 9 = powT)
    (e10 : sK.ρ 10 = mid) (e11 : sK.ρ 11 = cut) (e12 : sK.ρ 12 = repT)
    (hsp : fr+S+K+1+8 ≤ lim.space) (hB : lim.space ≤ B) (hcnt : cnt ≤ B) :
    smOk ktE lim P d B offFin sK ∧ (smRun ktE offFin sK).ρ 0 = fr+S+K+1 ∧
    (∀ z, z ≠ fr+S+K → (z < fr+S+K+1 ∨ fr+S+K+9 ≤ z) → (smRun ktE offFin sK).μ z = sK.μ z) ∧
    (smRun ktE offFin sK).μ (fr+S+K) = (cnt : ℤ) ∧
    Seg (smRun ktE offFin sK).μ (fr+S+K+1) [((fr+S+K+9 : ℕ) : ℤ), (rw : ℤ), (powT : ℤ), (mid : ℤ),
      (cut : ℤ), (repT : ℤ), ((fr+S : ℕ) : ℤ), (cnt : ℤ)] ∧
    sK.r ⊆ (smRun ktE offFin sK).r ∧ (∀ i < 8, ((fr+S+K+1+i : ℕ) : ℤ) ∈ (smRun ktE offFin sK).r) ∧
    ((fr+S+K : ℕ) : ℤ) ∈ (smRun ktE offFin sK).r := by
  simp +decide only [smOk, smRun, offFin, Sm.ok, Sm.step, slEv, slRok, Function.update_apply,
    e13, e20, e21, e3, e9, e10, e11, e12, ite_true, ite_false, add_assoc]
  refine ⟨?_, trivial, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · and_intros <;> first | trivial | assumption | omega
  · intro z h1 h2
    split_ifs <;> first | rfl | (exfalso; omega)
  · split_ifs <;> first | rfl | (exfalso; omega)
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    interval_cases i <;> simp only [Function.update_apply, List.getElem_cons_zero, List.getElem_cons_succ] <;> split_ifs <;> first | rfl | (exfalso; omega) | skip
  · intro z hz
    simp [hz]
  · intro i hi
    interval_cases i <;> simp only [Nat.reduceAdd, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, add_zero, Set.mem_insert_iff, add_right_inj, OfNat.ofNat_eq_ofNat, Nat.reduceEqDiff, Nat.succ_ne_self, OfNat.ofNat_ne_one, OfNat.one_ne_ofNat, add_eq_left, one_ne_zero, OfNat.ofNat_ne_zero, false_or, true_or, or_true]  -- (pkg/port: simp? output; full simp times out in the merged context)
  · simp

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankTabsOffRun` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `off`: the run of the whole body
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def offTcost (S nG : ℕ) : ℕ := 2^S*(nG*(108*S+308)+108*S+428)+108*S+1100

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3kt_off_run {b r fr rw dsc S nG siteTab capTab powT mid cut repT : ℕ} {mem : ℕ → ℤ}
    {live : Set ℤ} (szD : ℕ → ℕ) (hS : Std lim)
    (hsp : fr+S+2^S+1+8 ≤ lim.space) (h5 : 5^S ≤ lim.space) (hnG : nG ≤ lim.space)
    (hgS : nG*S ≤ lim.space) (hsB : siteTab+nG*S ≤ lim.space)
    (hrf : r+6 ≤ fr) (hrw : rw+3 < fr) (hdsc : dsc+3 < fr)
    (m1 : mem (r+1) = rw) (m2 : mem (r+2) = powT) (m3 : mem (r+3) = mid) (m4 : mem (r+4) = cut)
    (m5 : mem (r+5) = repT) (l1 : ((r+1 : ℕ) : ℤ) ∈ live) (l2 : ((r+2 : ℕ) : ℤ) ∈ live)
    (l3 : ((r+3 : ℕ) : ℤ) ∈ live) (l4 : ((r+4 : ℕ) : ℤ) ∈ live) (l5 : ((r+5 : ℕ) : ℤ) ∈ live)
    (n2 : mem (rw+2) = dsc) (k2 : ((rw+2 : ℕ) : ℤ) ∈ live)
    (q0 : mem dsc = S) (q1 : mem (dsc+1) = nG) (q2 : mem (dsc+2) = siteTab) (q3 : mem (dsc+3) = capTab)
    (j0 : ((dsc : ℕ) : ℤ) ∈ live) (j1 : ((dsc+1 : ℕ) : ℤ) ∈ live) (j2 : ((dsc+2 : ℕ) : ℤ) ∈ live)
    (j3 : ((dsc+3 : ℕ) : ℤ) ∈ live)
    (hsite : ∀ g < nG, ∀ k < S, siteTab+g*S+k < fr ∧ ((siteTab+g*S+k : ℕ) : ℤ) ∈ live ∧
      (mem (siteTab+g*S+k) = 0 ∨ mem (siteTab+g*S+k) = 1))
    (hcap : ∀ g < nG, capTab+g < fr ∧ ((capTab+g : ℕ) : ℤ) ∈ live ∧ 0 ≤ mem (capTab+g))
    (hacc : ∀ m ≤ 2^S, ∑ j ∈ Finset.range m, szD j ≤ lim.space)
    (hszD : ∀ m < 2^S, ∀ b : ℕ → ℕ, (∀ k < S, b k ≤ 1) → ∑ k ∈ Finset.range S, b k * 2^k = m →
      szD m = if ∀ g < nG, ∑ k ∈ Finset.range S, bt mem (siteTab+g*S+k) * b k ≤ bt mem (capTab+g)
        then ∏ k ∈ Finset.range S, (4-3*b k) else 0) :
    IEnds lim P d h2q3ktOffBody ⟨frame [(b : ℤ),(r : ℤ),(fr : ℤ)], mem⟩ live (offTcost S nG)
      fun σ' r' => ∃ sF : SlSt, σ' = sF.σ ∧ sF.r ⊆ r' ∧ sF.ρ 0 = fr+S+2^S+1 ∧ live ⊆ sF.r ∧
        (∀ z, z < fr → sF.μ z = mem z) ∧ (∀ k < S, ((fr+k : ℕ) : ℤ) ∈ sF.r) ∧
        (∀ j ≤ 2^S, ((fr+S+j : ℕ) : ℤ) ∈ sF.r) ∧ (∀ i < 8, ((fr+S+2^S+1+i : ℕ) : ℤ) ∈ sF.r) ∧
        Seg sF.μ (fr+S+2^S+1) [((fr+S+2^S+9 : ℕ) : ℤ), (rw : ℤ), (powT : ℤ), (mid : ℤ), (cut : ℤ),
          (repT : ℤ), ((fr+S : ℕ) : ℤ), ((∑ j ∈ Finset.range (2^S), szD j : ℕ) : ℤ)] ∧
        (∀ j ≤ 2^S, sF.μ (fr+S+j) = ((∑ i ∈ Finset.range j, szD i : ℕ) : ℤ)) := by
  have hB : (lim.space : ℤ) ≤ lim.word := hS.space_le
  have hK : 2^S ≤ 5^S := Nat.pow_le_pow_left (by norm_num) _
  have hS5 : S < 2^S := Nat.lt_two_pow_self
  have hfr : fr ≤ lim.space := by omega
  obtain ⟨hpre, hρ, hμ0, hr0⟩ := off_pre (lim := lim) (P := P) (d := d) (b := b) (B := lim.space)
    (live := live) hrf hfr hrw hdsc m1 m2 m3 m4 m5 l1 l2 l3 l4 l5 n2 k2 q0 q1 q2 q3 j0 j1 j2 j3
    le_rfl (by omega) (by omega)
  obtain ⟨ρ0, ρ1, ρ2, ρ3, ρ4, ρ5, ρ6, ρ7, ρ8, ρ9, ρ10, ρ11, ρ12, ρ13, ρ20, ρhi⟩ := hρ
  set s1 := smRun ktE offPre (m3init [b,r,fr] mem live) with hs1
  have hbody : ∀ a ∈ offZBody, a.dest ≠ some 14 := by simp [offZBody, Sm.dest]
  have hnS : (S : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : S ≤ lim.space)) hB
  obtain ⟨hzb, hzI⟩ := blk_loop_sm (lim := lim) (P := P) (d := d) ktE hB 14 (v 5) S offZBody 100 s1
    (OffZInv fr s1) hbody (fun j s h => h.1)
    (by
      refine ⟨by simp, fun x h13 h14 => by simp [Function.update_apply, h14], by simp [ρ13],
        fun z _ => rfl, fun k hk => absurd hk (by omega), Set.Subset.refl _,
        fun k hk => absurd hk (by omega)⟩)
    (fun j hj s h => off_z_step ρ2 (by omega) le_rfl (by omega) hj h)
    (fun j hj s h => ⟨trivial, by
      simp only [slEv]; rw [h.2.1 5 (by norm_num) (by norm_num), ρ5]⟩)
    hnS
  set sZ := loopIt (smRun ktE offZBody) 14 s1 S with hsZ
  obtain ⟨z14, zρ, z13, zμ, zz, zr, zlv⟩ := hzI
  set s00 := smRun ktE offZPost sZ with hs00
  have c21 : s00.ρ 21 = 0 := by simp [hs00, smRun, offZPost, Sm.step, slEv]
  have cx : ∀ x, x ≠ 21 → s00.ρ x = sZ.ρ x := fun x hx => by
    simp [hs00, smRun, offZPost, Sm.step, Function.update_apply, hx]
  have cμ : s00.μ = sZ.μ := rfl
  have cr : s00.r = sZ.r := rfl
  have c2 : s00.ρ 2 = fr := by rw [cx 2 (by norm_num), zρ 2 (by norm_num) (by norm_num), ρ2]
  have c5 : s00.ρ 5 = S := by rw [cx 5 (by norm_num), zρ 5 (by norm_num) (by norm_num), ρ5]
  have c6 : s00.ρ 6 = nG := by rw [cx 6 (by norm_num), zρ 6 (by norm_num) (by norm_num), ρ6]
  have c7 : s00.ρ 7 = siteTab := by rw [cx 7 (by norm_num), zρ 7 (by norm_num) (by norm_num), ρ7]
  have c8 : s00.ρ 8 = capTab := by rw [cx 8 (by norm_num), zρ 8 (by norm_num) (by norm_num), ρ8]
  have c13 : s00.ρ 13 = 2^S := by rw [cx 13 (by norm_num), z13]
  have c20 : s00.ρ 20 = fr+S := by rw [cx 20 (by norm_num), zρ 20 (by norm_num) (by norm_num), ρ20]
  have cμfr : ∀ z < fr, s00.μ z = mem z := fun z hz => by
    rw [cμ, zμ z (Or.inl hz), hμ0]
  have clive : live ⊆ s00.r := by rw [cr, ← hr0]; exact zr
  have hsite' : ∀ g < nG, ∀ k < S, s00.ρ 7+g*S+k < fr ∧ ((s00.ρ 7+g*S+k : ℕ) : ℤ) ∈ s00.r ∧
      (s00.μ (s00.ρ 7+g*S+k) = 0 ∨ s00.μ (s00.ρ 7+g*S+k) = 1) := fun g hg k hk => by
    obtain ⟨a1, a2, a3⟩ := hsite g hg k hk
    rw [c7]
    exact ⟨a1, clive a2, by rw [cμfr _ a1]; exact a3⟩
  have hcap' : ∀ g < nG, s00.ρ 8+g < fr ∧ ((s00.ρ 8+g : ℕ) : ℤ) ∈ s00.r ∧ 0 ≤ s00.μ (s00.ρ 8+g) :=
    fun g hg => by
    obtain ⟨a1, a2, a3⟩ := hcap g hg
    rw [c8]
    exact ⟨a1, clive a2, by rw [cμfr _ a1]; exact a3⟩
  have hc : OffCtx lim lim.space fr S nG s00 szD :=
    ⟨c2, c5, c6, c13, c20, hsp, le_rfl, h5, hnG, hgS, by rw [c7]; exact hsB, hsite', hcap', hacc,
      fun m hm b hb hsum => by
        rw [hszD m hm b hb hsum]
        congr 1
        refine propext (forall_congr' fun g => imp_congr_right fun hg => ?_)
        have e1 : bt s00.μ (s00.ρ 8+g) = bt mem (capTab+g) := by
          unfold bt; rw [c8, cμfr _ (hcap g hg).1]
        have e2 : ∑ k ∈ Finset.range S, bt s00.μ (s00.ρ 7+g*S+k) * b k =
            ∑ k ∈ Finset.range S, bt mem (siteTab+g*S+k) * b k := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have := (hsite g hg k (Finset.mem_range.mp hk)).1
          unfold bt; rw [c7, cμfr _ this]
        rw [e1, e2]⟩
  have hnK : ((2^S : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : 2^S ≤ lim.space)) hB
  obtain ⟨hMb, hMI⟩ := blk_loop (lim := lim) (P := P) (d := d) hB 15 (v 13) (2^S) offMask
    (offMaskSt S nG) (nG*(108*S+308)+108*S+420) s00 (OffOInv fr S szD s00)
    (by
      refine ⟨by simp, fun x hx => ?_, by simp [c21], fun z _ => rfl, ?_, ?_,
        fun j hj => absurd hj (by omega), Set.Subset.refl _, ?_, fun j hj => absurd hj (by omega)⟩
      · simp [Function.update_apply, show x ≠ 15 by omega]
      · intro k hk
        show 0 ≤ s00.μ (fr+k) ∧ s00.μ (fr+k) ≤ 1
        rw [cμ, zz k hk]; simp
      · show ∑ k ∈ Finset.range S, bt s00.μ (fr+k) * 2^k = 0-1
        refine (Finset.sum_eq_zero fun k hk => ?_).trans rfl
        have : bt s00.μ (fr+k) = 0 := by
          unfold bt; rw [cμ, zz k (Finset.mem_range.mp hk)]; rfl
        rw [this]; simp
      · intro k hk
        show _ ∈ s00.r
        rw [cr]; exact zlv k hk)
    (fun m hm s' h' => off_mask_step hc hB hm h')
    (fun j hj s' h' => ⟨trivial, by simp only [slEv]; rw [h'.2.1 13 (by omega), c13]⟩) hnK
  set sK := loopIt (offMaskSt S nG) 15 s00 (2^S) with hsK
  obtain ⟨k15, kρ, k21, kμ, kb, ksum, koff, kr, klb, klo⟩ := hMI
  have kx : ∀ x, x ≤ 12 → sK.ρ x = s1.ρ x := fun x hx => by
    rw [kρ x (Or.inl (by omega)), cx x (by omega), zρ x (by omega) (by omega)]
  have hfin := off_fin (lim := lim) (P := P) (d := d) (B := lim.space) (fr := fr) (S := S) (K := 2^S)
    (cnt := ∑ j ∈ Finset.range (2^S), szD j) (rw := rw) (powT := powT) (mid := mid) (cut := cut)
    (repT := repT) sK (by rw [kρ 13 (Or.inl (by norm_num)), c13]) (by rw [kρ 20 (Or.inr rfl), c20])
    k21 (by rw [kx 3 (by norm_num), ρ3]) (by rw [kx 9 (by norm_num), ρ9])
    (by rw [kx 10 (by norm_num), ρ10]) (by rw [kx 11 (by norm_num), ρ11])
    (by rw [kx 12 (by norm_num), ρ12]) hsp le_rfl (hacc _ le_rfl)
  obtain ⟨hfok, hf0, hfμ, hfA, hfSeg, hfr1, hfr2, hfr3⟩ := hfin
  have hcZ : smCost ktE offZPost sZ ≤ 100 := by simp [smCost, offZPost, Sm.cost, Expr.cost]
  have hcP : smCost ktE offPre (m3init [b,r,fr] mem live) ≤ 100 := by
    simp [smCost, offPre, Sm.cost, Expr.cost]
  have hcF : smCost ktE offFin sK ≤ 300 := by simp [smCost, offFin, Sm.cost, Expr.cost]
  have hblk := blk_seq
    (blk_seq (blk_sm ktE hB offPre (m3init [b,r,fr] mem live) hpre)
      (blk_seq hzb (blk_sm ktE hB offZPost sZ (by simp [smOk, offZPost, Sm.ok, slRok]))))
    (blk_seq (blk_sm ktE hB [] s00 trivial) (blk_seq hMb (blk_sm ktE hB offFin sK hfok)))
  have hI := hblk live (by simp [m3init])
  rw [m3init_σ] at hI
  refine hI.mono (by
    simp only [Expr.cost, smCost, offTcost]
    rw [show 1+(nG*(108*S+308)+108*S+420)+7 = nG*(108*S+308)+108*S+428 by omega]
    omega) ?_
  rintro σ' r' ⟨rfl, hr'⟩
  refine ⟨smRun ktE offFin sK, rfl, hr', hf0, ?_, fun z hz => ?_, fun k hk => hfr1 (klb k hk), fun j hj => ?_, hfr2,
    hfSeg, fun j hj => ?_⟩
  · intro z hz
    exact hfr1 (kr (clive hz))
  · rw [hfμ z (by omega) (Or.inl (by omega)), kμ z hz, cμfr z hz]
  · rcases Nat.lt_or_ge j (2^S) with hj' | hj'
    · exact hfr1 (klo j hj')
    · rw [show j = 2^S by omega]; exact hfr3
  · rcases Nat.lt_or_ge j (2^S) with hj' | hj'
    · rw [hfμ _ (by omega) (Or.inl (by omega))]; exact koff j hj'
    · rw [show j = 2^S by omega, hfA]

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankTabsOffDoneA` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `off`: size arithmetic and the clock
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option exponentiation.threshold 6000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem off_arith (PP S : ℕ) (hPP : 1 ≤ PP) (h1 : S+8 ≤ 128*PP) (h2 : 5^S ≤ 2^144*PP^36) :
    S+2^S+9 ≤ 2^5000*PP^5000 ∧ 5^S ≤ 2^5000*PP^5000 ∧
      1836*(2^S*(S+1)^2) ≤ 2^5000*PP^5000 := by
  have hK : 2^S ≤ 2^144*PP^36 := (Nat.pow_le_pow_left (by norm_num) S).trans h2
  have hP1 : 1 ≤ PP^36 := Nat.one_le_pow _ _ hPP
  have hPle : PP ≤ PP^36 := by simpa using Nat.pow_le_pow_right hPP (show 1 ≤ 36 by norm_num)
  refine ⟨?_, h2.trans (h2q3kc_mono2 hPP (by norm_num) (by norm_num)), ?_⟩
  · have e1 : S+9 ≤ 2^8*PP^36 := by nlinarith
    have e2 : 2^8*PP^36+2^144*PP^36 ≤ 2^145*PP^36 := by nlinarith [Nat.one_le_two_pow (n := 144)]
    have e3 : 2^145*PP^36 ≤ 2^5000*PP^5000 := h2q3kc_mono2 hPP (by norm_num) (by norm_num)
    omega
  · have hs : (S+1)^2 ≤ 2^14*PP^2 := by
      calc (S+1)^2 ≤ (128*PP)^2 := Nat.pow_le_pow_left (by omega) _
        _ = 2^14*PP^2 := by ring
    have e1 : 2^S*(S+1)^2 ≤ (2^144*PP^36)*(2^14*PP^2) := Nat.mul_le_mul hK hs
    have e2 : 1836*(2^S*(S+1)^2) ≤ 2^11*((2^144*PP^36)*(2^14*PP^2)) :=
      Nat.mul_le_mul (by norm_num) e1
    have e3 : 2^11*((2^144*PP^36)*(2^14*PP^2)) = 2^169*PP^38 := by ring
    have e4 : 2^169*PP^38 ≤ 2^5000*PP^5000 := h2q3kc_mono2 hPP (by norm_num) (by norm_num)
    omega

theorem off_tcost_le (S nG : ℕ) (h : nG ≤ S+1) : offTcost S nG ≤ 1836*(2^S*(S+1)^2) := by
  unfold offTcost
  have hA : 1 ≤ 2^S := Nat.one_le_two_pow
  have h1 : nG*(108*S+308) ≤ 308*(S+1)^2 := by
    calc nG*(108*S+308) ≤ (S+1)*(108*S+308) := Nat.mul_le_mul_right _ h
      _ ≤ 308*(S+1)^2 := by nlinarith
  have h2 : nG*(108*S+308)+108*S+428 ≤ 736*(S+1)^2 := by nlinarith
  have h3 : 2^S*(nG*(108*S+308)+108*S+428) ≤ 2^S*(736*(S+1)^2) := Nat.mul_le_mul_left _ h2
  have h4 : 108*S+1100 ≤ 1100*(2^S*(S+1)^2) := by nlinarith [Nat.one_le_two_pow (n := S)]
  nlinarith

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankTabsOffDoneB` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `off`: the block sizes of a dictionary as a function of the code
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

open Classical in
/-- The size of the block of the code `m` (`0` beyond the codes). -/
def offSz (D : H2ADict x hp) (m : ℕ) : ℕ :=
  letI := D.fin
  letI := D.ord
  if h : m < 2^Fintype.card D.I then alignedMaskBlockSize D.sites D.cap ⟨m, h⟩ else 0

open Classical in
theorem offSz_sum (D : H2ADict x hp) :
    ∑ j ∈ Finset.range (2^@Fintype.card D.I D.fin), offSz D j = D.count := by
  letI := D.fin
  letI := D.ord
  unfold H2ADict.count
  rw [← Fin.sum_univ_eq_sum_range (fun j => offSz D j) (2^Fintype.card D.I)]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold offSz
  simp only [dif_pos j.isLt]

open Classical in
theorem offSz_offsets (D : H2ADict x hp) (m : ℕ) (hm : m ≤ 2^@Fintype.card D.I D.fin) :
    letI := D.fin
    letI := D.ord
    ((alignedBlockOffsets (alignedMaskBlockSize D.sites D.cap)).toList.getD m 0) =
      ∑ j ∈ Finset.range m, offSz D j := by
  letI := D.fin
  letI := D.ord
  exact off_offsets_getD (alignedMaskBlockSize D.sites D.cap) m hm

open Classical in
theorem offSz_le_count (D : H2ADict x hp) (m : ℕ) (hm : m ≤ 2^@Fintype.card D.I D.fin) :
    ∑ j ∈ Finset.range m, offSz D j ≤ D.count := by
  rw [← offSz_sum]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hm)

open Classical in
theorem offSz_eq (D : H2ADict x hp) (e : D.I ≃ Fin (h2QSites x hp))
    (he : letI := D.ord; StrictMono e) (nG siteTab capTab : ℕ) (eG : D.SG ≃ Fin nG) (mem : ℕ → ℤ)
    (hsite : ∀ g i, mem (siteTab+(eG g).val*h2QSites x hp+(e i).val) =
      if i ∈ D.sites g then 1 else 0)
    (hcap : ∀ g, mem (capTab+(eG g).val) = (D.cap g : ℤ)) (m : ℕ) (hm : m < 2^h2QSites x hp)
    (b : ℕ → ℕ) (hb : ∀ k < h2QSites x hp, b k ≤ 1)
    (hsum : ∑ k ∈ Finset.range (h2QSites x hp), b k * 2^k = m) :
    offSz D m = if ∀ g < nG, ∑ k ∈ Finset.range (h2QSites x hp),
        bt mem (siteTab+g*h2QSites x hp+k) * b k ≤ bt mem (capTab+g)
      then ∏ k ∈ Finset.range (h2QSites x hp), (4-3*b k) else 0 := by
  letI := D.fin
  letI := D.ord
  have hcard : Fintype.card D.I = h2QSites x hp := by simpa using Fintype.card_congr e
  have hm' : m < 2^Fintype.card D.I := by rw [hcard]; exact hm
  unfold offSz
  rw [dif_pos hm']
  exact off_size_eq D.sites D.cap e he nG eG (fun g' k => bt mem (siteTab+g'*h2QSites x hp+k))
    (fun g' => bt mem (capTab+g')) (fun g i => by
      unfold bt; rw [hsite]; split_ifs <;> simp)
    (fun g => by unfold bt; rw [hcap]; simp) b hb m hm' hsum

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankTabsOffDoneC` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `off`: the core of the stage spec
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 6000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem H2Q3KRepAt.frame {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {mem mem' : ℕ → ℤ} {live live' : Set ℤ} {repT fr fr' : ℕ}
    (h : H2Q3KRepAt D mem live repT fr) (hSame : ∀ z < fr, mem' z = mem z) (hLive : live ⊆ live')
    (hf : fr ≤ fr') : H2Q3KRepAt D mem' live' repT fr' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by omega, h2q3_dense_mono hLive h2, fun t ht c hc => ?_⟩
  have hq : t*D.cols+c < D.tags*D.cols := by nlinarith
  have e : mem' (repT+t*D.cols+c) = mem (repT+t*D.cols+c) := hSame _ (by omega)
  rw [e]
  exact h3 t ht c hc

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankTabsOffDoneD` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `off`: the core of the stage spec
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 6000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

open Classical in
theorem h2q3kt_off_core {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ}
    {r fr rw frw r₁ fr₁ dsc powT repT : ℕ} {D : H2ADict x hp} {e : D.I ≃ Fin (h2QSites x hp)}
    {P : Program} {d : ℕ} (hS : Std lim)
    (hSeg : Seg mem r [(fr : ℤ),(rw : ℤ),(powT : ℤ),(mid x hp : ℤ),
      (selectorLowFullFoldCutoff (mid x hp) : ℤ),(repT : ℤ)])
    (hSpan : oracleLightDenseSpan live r 6) (hfrw : frw ≤ r) (hrfr : r+6 ≤ fr)
    (hW : H2Q3KWordsAt Q ps lim x hp hn source plan b hb mem live D e r₁ fr₁ dsc rw frw)
    (hPow : H2Q3KPowAt x hp mem live powT r) (hRep : H2Q3KRepAt D mem live repT r)
    (hsp : fr+polyBound 5000 5000 (foldedScratchOracleTask.pars x) ≤ lim.space) :
    ∃ (out : State) (t : ℕ) (live' : Set ℤ) (r' fr' : ℕ),
      t ≤ 1836*(2^h2QSites x hp*(h2QSites x hp+1)^2) ∧
      OracleNativeInitializedExec lim P d h2q3ktOffBody ⟨frame [(b : ℤ),(r : ℤ),(fr : ℤ)],mem⟩
        out t live live' ∧
      out.loc 0 = (r' : ℤ) ∧ fr ≤ r' ∧ r' < fr' ∧
      fr' ≤ fr+polyBound 5000 5000 (foldedScratchOracleTask.pars x) ∧
      out.mem r' = (fr' : ℤ) ∧ ((r' : ℕ) : ℤ) ∈ live' ∧ (∀ z < fr, out.mem z = mem z) ∧
      H2Q3KTabO Q ps lim x hp hn source plan b hb out.mem live' r' fr' := by
  have hW0 := hW
  obtain ⟨hSegW, hSpanW, hfr1, hrw5, hRed, hNat, hFacts, hCol, hvol, hPack⟩ := hW0
  have hNat0 := hNat
  obtain ⟨nG, siteTab, capTab, reqTab, jobTab, qwTab, widTab, eG, hSegD, hSpD, hdf, hmono, hpos,
    hsite, hcap, hreq, hqw, hwid, b1, d1, b2, d2, b3, d3, b4, d4, b5, d5, b6, d6, hnG⟩ := hNat0
  obtain ⟨PP, hPP, hq, hqn, hpb⟩ := h2q3kc_pb_all x
  obtain ⟨hS8, h5⟩ := h2q3kc_sizes x hp PP hq
  obtain ⟨hA1, hA2, hA3⟩ := off_arith PP (h2QSites x hp) hPP hS8 h5
  rw [hpb] at hsp ⊢
  have gs := fun i (hi : i < 6) => h2q3m1_seg_get hSeg i (by simpa using hi)
  have gm := fun i (hi : i < 6) => h2q3m6_span_mem hSpan i hi
  have hcard : @Fintype.card D.I D.fin = h2QSites x hp := by
    letI := D.fin
    simpa using Fintype.card_congr e
  have hnG1 : nG ≤ h2QSites x hp+1 := hnG.1
  have hKS : 2^h2QSites x hp ≤ 5^h2QSites x hp := Nat.pow_le_pow_left (by norm_num) _
  have h5' : 5^h2QSites x hp ≤ lim.space := by omega
  have hsp' : fr+h2QSites x hp+2^h2QSites x hp+1+8 ≤ lim.space := by omega
  have hnG' : nG ≤ lim.space := by omega
  have hSq : (h2QSites x hp+1)^2 ≤ 2^5000*PP^5000 := by
    have : (h2QSites x hp+1)^2 ≤ 1836*(2^h2QSites x hp*(h2QSites x hp+1)^2) := by
      calc _ ≤ 2^h2QSites x hp*(h2QSites x hp+1)^2 := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
        _ ≤ _ := Nat.le_mul_of_pos_left _ (by norm_num)
    omega
  have hgS : nG*h2QSites x hp ≤ lim.space := by
    have h := Nat.mul_le_mul hnG1 (Nat.le_succ (h2QSites x hp))
    have e : (h2QSites x hp+1)*(h2QSites x hp+1) = (h2QSites x hp+1)^2 := (sq _).symm
    rw [e] at h
    clear * - h hSq hsp; omega
  have m1 : mem (r+1) = rw := by simpa using gs 1 (by norm_num)
  have m2 : mem (r+2) = powT := by simpa using gs 2 (by norm_num)
  have m3 : mem (r+3) = mid x hp := by simpa using gs 3 (by norm_num)
  have m4 : mem (r+4) = selectorLowFullFoldCutoff (mid x hp) := by simpa using gs 4 (by norm_num)
  have m5 : mem (r+5) = repT := by simpa using gs 5 (by norm_num)
  have hsite_raw : ∀ g < nG, ∀ k < h2QSites x hp, siteTab+g*h2QSites x hp+k < fr ∧
      ((siteTab+g*h2QSites x hp+k : ℕ) : ℤ) ∈ live ∧
      (mem (siteTab+g*h2QSites x hp+k) = 0 ∨ mem (siteTab+g*h2QSites x hp+k) = 1) := by
    intro g hg k hk
    have hlt : g*h2QSites x hp+k < nG*h2QSites x hp := by
      have h : (g+1)*h2QSites x hp ≤ nG*h2QSites x hp := Nat.mul_le_mul_right _ hg
      rw [Nat.add_mul, Nat.one_mul] at h
      clear * - h hk; omega
    refine ⟨by omega, ?_, ?_⟩
    · rw [Nat.add_assoc]; exact h2q3m6_span_mem d1 _ hlt
    · have := hsite (eG.symm ⟨g, hg⟩) (e.symm ⟨k, hk⟩)
      simp only [Equiv.apply_symm_apply] at this
      rw [this]; split_ifs <;> simp
  have hcap_raw : ∀ g < nG, capTab+g < fr ∧ ((capTab+g : ℕ) : ℤ) ∈ live ∧ 0 ≤ mem (capTab+g) := by
    intro g hg
    refine ⟨by omega, h2q3m6_span_mem d2 _ hg, ?_⟩
    have := hcap (eG.symm ⟨g, hg⟩)
    simp only [Equiv.apply_symm_apply] at this
    rw [this]; exact Int.natCast_nonneg _
  have hacc : ∀ m ≤ 2^h2QSites x hp, ∑ j ∈ Finset.range m, offSz D j ≤ lim.space := by
    intro m hm
    have h1 := offSz_le_count D m (by rw [hcard]; exact hm)
    have h2 := h2q3kc_count_le D
    rw [hcard] at h2
    omega
  have hrun := h2q3kt_off_run (lim := lim) (P := P) (d := d) (b := b) (r := r) (fr := fr) (rw := rw)
    (dsc := dsc) (S := h2QSites x hp) (nG := nG) (siteTab := siteTab) (capTab := capTab)
    (powT := powT) (mid := mid x hp) (cut := selectorLowFullFoldCutoff (mid x hp)) (repT := repT)
    (mem := mem) (live := live) (offSz D) hS hsp' h5' hnG' hgS (by omega) hrfr (by omega) (by omega)
    m1 m2 m3 m4 m5
    (gm 1 (by norm_num)) (gm 2 (by norm_num)) (gm 3 (by norm_num)) (gm 4 (by norm_num))
    (gm 5 (by norm_num))
    (by simpa using h2q3m1_seg_get hSegW 2 (by simp)) (h2q3m6_span_mem hSpanW 2 (by norm_num))
    (by simpa using h2q3m1_seg_get hSegD 0 (by simp)) (by simpa using h2q3m1_seg_get hSegD 1 (by simp))
    (by simpa using h2q3m1_seg_get hSegD 2 (by simp)) (by simpa using h2q3m1_seg_get hSegD 3 (by simp))
    (by simpa using h2q3m6_span_mem hSpD 0 (by norm_num)) (by simpa using h2q3m6_span_mem hSpD 1 (by norm_num))
    (by simpa using h2q3m6_span_mem hSpD 2 (by norm_num)) (by simpa using h2q3m6_span_mem hSpD 3 (by norm_num))
    hsite_raw hcap_raw hacc
    (fun m hm bb hbb hsum => offSz_eq D e hmono nG siteTab capTab eG mem (fun g i => by convert hsite g i) hcap m hm bb hbb hsum)
  generalize 2^5000*PP^5000 = K at *
  have hA1' : h2QSites x hp+2^h2QSites x hp+9 ≤ K := hA1
  clear hSq hA2 hA3 h5 hS8 hpb hq hqn hPP hsite_raw hcap_raw hacc hgS hsp hnG' h5' hKS
  obtain ⟨σ', t, r', hex, ht, sF, rfl, hr', p0, p1, p2, p3, p4, p5, p6, p7⟩ := hrun
  have hSame : ∀ z < fr, sF.σ.mem z = mem z := fun z hz => p2 z hz
  have hcnt : (∑ j ∈ Finset.range (2^h2QSites x hp), offSz D j) = D.count := by
    have := offSz_sum D
    rwa [hcard] at this
  rw [hcnt] at p6
  have hSw : ∀ z < frw, sF.σ.mem z = mem z := fun z hz => hSame z (by omega)
  have hSp : ∀ z < r, sF.σ.mem z = mem z := fun z hz => hSame z (by omega)
  have hLv : live ⊆ r' := p1.trans hr'
  have key : ∀ A S' : ℕ, fr ≤ fr+S'+A+1 ∧ fr+S'+A+1 < fr+S'+A+9 ∧ r ≤ fr+S'+A+1 ∧ frw ≤ fr+S'+A+1 := fun A S' => by omega
  obtain ⟨k1, k2, k3, k4⟩ := key (2^h2QSites x hp) (h2QSites x hp)
  refine ⟨sF.σ, t, r', fr+h2QSites x hp+2^h2QSites x hp+1,
    fr+h2QSites x hp+2^h2QSites x hp+9, ht.trans (off_tcost_le _ _ hnG1), hex, ?_, k1, k2,
    by omega, ?_, hr' (by simpa using p5 0 (by norm_num)), hSame, ?_⟩
  · show (sF.ρ 0 : ℤ) = _
    rw [p0]
  · show sF.μ (fr+h2QSites x hp+2^h2QSites x hp+1) = _
    simpa using h2q3m1_seg_get p6 0 (by simp)
  refine ⟨rw, frw, r₁, fr₁, dsc, powT, repT, fr+h2QSites x hp, D, e,
    ⟨p6, h2q3m6_span_of fun i hi => hr' (p5 i (by simpa using hi)), k4,
      by simp only [List.length_cons, List.length_nil]; omega, hW.frame hSw hLv⟩,
    hPow.frame (fr' := fr+h2QSites x hp+2^h2QSites x hp+1) hSp hLv k3,
    hRep.frame (fr' := fr+h2QSites x hp+2^h2QSites x hp+1) hSp hLv k3, ?_⟩
  refine ⟨le_of_eq (by ring), h2q3m6_span_of fun i hi => hr' (p4 i (Nat.lt_succ_iff.mp hi)), ?_⟩
  intro m hm
  have hm' : m ≤ 2^h2QSites x hp := by omega
  show sF.μ (fr+h2QSites x hp+m) = _
  rw [p7 m hm']
  exact congrArg Nat.cast (offSz_offsets D m (by rw [hcard]; exact hm')).symm

end
end Frontier
end APSPResearch
end

/-! ### merged from `FrontierH2_Q3_DictBankTabsOffStage` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `off`: the stage `frontierH2Q3KT_off_done`

Status: proved. Chain: `...OffLoop` (block calculus), `...OffBits`/`...OffMath` (mask math),
`...OffCode` (code), `...OffInc`/`...OffGrp`/`...OffMaskA`/`...OffMaskB`/`...OffInit`/`...OffFin`
(pieces), `...OffRun` (whole body), `...OffDoneA`-`D` (arithmetic and core), this file (clock, stage).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 6000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3kt_off_clock {Q : H2MDictReq} {K₀ N₀ : ℕ}
    (hK : ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (D : H2ADict x hp),
      h2Regular (max N₀ Q.N) (foldedScratchOracleTask.pars x) →
      H2MDictPack Q.U Q.Cp Q.Cs Q.η D → @Fintype.card D.I D.fin = h2QSites x hp →
      h2Q3KFillWork D+2^h2QSites x hp*(h2QSites x hp+1)^2+h2QReqs x hp ≤
        K₀*(h2Env (foldedScratchOracleTask.pars x)+1))
    (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (D : H2ADict x hp) {e : D.I ≃ Fin (h2QSites x hp)}
    (hPack : h2Regular Q.N (foldedScratchOracleTask.pars x) → H2MDictPack Q.U Q.Cp Q.Cs Q.η D) :
    1836*(2^h2QSites x hp*(h2QSites x hp+1)^2) ≤
      h2Clock (1836*K₀) (max N₀ Q.N) (fun pars => polyBound 5000 5000 pars)
        (foldedScratchOracleTask.pars x) := by
  classical
  unfold h2Clock
  by_cases hR : h2Regular (max N₀ Q.N) (foldedScratchOracleTask.pars x)
  · rw [if_pos hR]
    have hcard : @Fintype.card D.I D.fin = h2QSites x hp := by
      letI := D.fin
      simpa using Fintype.card_congr e
    have h := hK x hp D hR (hPack (h2Regular_mono (le_max_right N₀ Q.N) hR)) hcard
    have h4 : (1836*K₀)*(h2Env (foldedScratchOracleTask.pars x)+1) =
        1836*(K₀*(h2Env (foldedScratchOracleTask.pars x)+1)) := by ring
    omega
  · rw [if_neg hR]
    obtain ⟨PP, hPP, hq, hqn, hpb⟩ := h2q3kc_pb_all x
    obtain ⟨hS8, h5⟩ := h2q3kc_sizes x hp PP hq
    obtain ⟨-, -, hA3⟩ := off_arith PP (h2QSites x hp) hPP hS8 h5
    beta_reduce
    rw [hpb]
    omega

def h2q3ktOffNeed (pars : List ℕ) : Need :=
  ⟨polyBound 5000 5000 pars, polyBound 5000 5000 pars, 1⟩

/-- (off, native M) -/
theorem frontierH2Q3KT_off_done : type_of% @frontierH2Q3KT_off := fun Q ps hη hηM => by
  obtain ⟨K₀, N₀, hK⟩ := h2Q3K_fillCost_done Q hη hηM
  refine ⟨H2QStage.mk (fun _ => [h2q3ktOffBody]) 0 (1836*K₀) (max N₀ Q.N)
    (fun pars => polyBound 5000 5000 pars) h2q3ktOffNeed
    ⟨5000, 5000, fun pars => ⟨le_rfl, le_rfl, h2Q_polyBound_pos _ _ _⟩⟩ ?_⟩
  intro base P hInst lim d x _ hp hn source plan b hb mem live r fr hPre hNeed
  obtain ⟨rw, frw, r₁, fr₁, dsc, powT, repT, D, e, ⟨hSeg, hSpan, hfrw, hrfr, hW⟩, hPow, hRep⟩ :=
    hPre
  have hbody : P[base+0]? = some h2q3ktOffBody := by
    rw [hInst 0 (by simp)]; simp
  have hwd : (100 : ℤ) ≤ lim.word := by
    have h1 := hNeed.word
    have h2 := h2Q_polyBound_ge 5000 5000 (foldedScratchOracleTask.pars x)
    simp only [h2q3ktOffNeed] at h1
    omega
  have hS : Std lim := ⟨hNeed.space, hwd⟩
  have hc := hNeed.cells
  simp only [h2q3ktOffNeed] at hc
  obtain ⟨out, t, live', r', fr', ht, hex, hl0, hr1, hr2, hr3, hm, hlv, hsame, hpost⟩ :=
    h2q3kt_off_core (P := P) (d := d) hS hSeg hSpan hfrw hrfr hW hPow hRep (by omega)
  refine ⟨_, hbody, out, t, live', r', fr', ?_, hex, hl0, hr1, hr2, ?_, hm, hlv, hsame, hpost⟩
  · exact ht.trans (h2q3kt_off_clock hK x hp D (e := e) hW.2.2.2.2.2.2.2.2.2)
  · simp only [h2q3ktOffNeed]; omega

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierH2Q3KT_off_done

end

/-! ### merged from `FrontierH2_Q3_MargM11TimeB` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg M11 `driver`: the clock of one class code (pointwise bound of `StepT`)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- The per-`τ` unit work: `ctx` and `SUW` of every unit. -/
def m11tW (o : H2Q3MObj C x hp) (τ : Fin o.T) : ℕ :=
  ∑ f, (h2q3m11CtxC o τ f+h2Q3SUW ((o.G.fam τ).U f))

/-- The record weights of the run clocks. -/
def m11tRw (o : H2Q3MObj C x hp) (s : Fin o.ng) : ℕ := (o.F+1)*o.O.keys (o.gs s)*o.D.cols+1

theorem m11t_step_le (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (c7a c10 : ℕ) (τ : Fin o.T) (code : ℕ) :
    h2q3m11StepT o mem c7a c10 τ code+10 ≤
      40*h2q3m11K o+70+(c7a+c10+200)*(2*m11tW o τ+o.F+2)+
      50*(h2q3m11S o mem (τ.val*o.NC+code+1)-h2q3m11S o mem (τ.val*o.NC+code))+
      c10*(o.L+2)^3*(o.D.tags*o.D.cols)*
        (if h2q3m11S o mem (τ.val*o.NC+code) < h2q3m11S o mem (τ.val*o.NC+code+1) then
          h2Q3MClassW C o.G o.sel o.smp τ (h2Q3ClsOf (o.G.fam τ) code) else 0)+
      c10*(m11tH o (m11tRw o) (h2q3m11S o mem (τ.val*o.NC+code+1))-
        m11tH o (m11tRw o) (h2q3m11S o mem (τ.val*o.NC+code))) := by
  unfold h2q3m11StepT m11tRw
  split_ifs with hr
  · unfold h2q3m11MatchT h2q3m11RunB
    rw [m11t_range o (fun s => (o.F+1)*o.O.keys (o.gs s)*o.D.cols+1) _ _ hr.le]
    set CC := c7a+c10+200
    set W := m11tW o τ
    have hsu : ∑ f, h2Q3SUW ((o.G.fam τ).U f) ≤ W :=
      Finset.sum_le_sum fun f _ => Nat.le_add_left _ _
    have a1 : ∑ f, (c7a*h2q3m11CtxC o τ f+40) ≤ CC*W+CC*o.F := by
      calc ∑ f, (c7a*h2q3m11CtxC o τ f+40)
          ≤ ∑ f : Fin o.F, (CC*(h2q3m11CtxC o τ f+h2Q3SUW ((o.G.fam τ).U f))+CC) :=
            Finset.sum_le_sum fun f _ => by
              have : c7a*h2q3m11CtxC o τ f ≤
                  CC*(h2q3m11CtxC o τ f+h2Q3SUW ((o.G.fam τ).U f)) :=
                Nat.mul_le_mul (by omega) (Nat.le_add_right _ _)
              omega
        _ = CC*W+CC*o.F := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            simp [W, m11tW, Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_comm]
    have a3 : c10*∑ f, h2Q3SUW ((o.G.fam τ).U f) ≤ CC*W := Nat.mul_le_mul (by omega) hsu
    have e2 : CC*(2*W+o.F+2) = CC*W+CC*W+CC*o.F+2*CC := by ring
    have e3 : c10*((o.L+2)^3*h2Q3MClassW C o.G o.sel o.smp τ (h2Q3ClsOf (o.G.fam τ) code)*
        (o.D.tags*o.D.cols)+
        (m11tH o (fun s => (o.F+1)*o.O.keys (o.gs s)*o.D.cols+1)
          (h2q3m11S o mem (τ.val*o.NC+code+1))-
        m11tH o (fun s => (o.F+1)*o.O.keys (o.gs s)*o.D.cols+1)
          (h2q3m11S o mem (τ.val*o.NC+code)))+1+∑ f, h2Q3SUW ((o.G.fam τ).U f)) =
        c10*(o.L+2)^3*(o.D.tags*o.D.cols)*h2Q3MClassW C o.G o.sel o.smp τ (h2Q3ClsOf (o.G.fam τ) code)+
        c10*(m11tH o (fun s => (o.F+1)*o.O.keys (o.gs s)*o.D.cols+1)
          (h2q3m11S o mem (τ.val*o.NC+code+1))-
        m11tH o (fun s => (o.F+1)*o.O.keys (o.gs s)*o.D.cols+1)
          (h2q3m11S o mem (τ.val*o.NC+code)))+c10+
        c10*∑ f, h2Q3SUW ((o.G.fam τ).U f) := by ring
    rw [e3, e2]
    have : c10 ≤ CC := by omega
    omega
  · omega

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM11TimeC` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg M11 `driver`: the sums of the two loops
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

theorem m11t_split {T NC : ℕ} (a : ℕ) (b : Fin T → ℕ) (e d g : Fin T → ℕ → ℕ) :
    ∑ τ : Fin T, ∑ code ∈ Finset.range NC, (a+b τ+e τ code+d τ code+g τ code) =
      T*NC*a+NC*∑ τ, b τ+∑ τ, ∑ code ∈ Finset.range NC, e τ code+
        ∑ τ, ∑ code ∈ Finset.range NC, d τ code+∑ τ, ∑ code ∈ Finset.range NC, g τ code := by
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum]
  ring

theorem m11t_tele_mul (T NC k : ℕ) (f : ℕ → ℕ) (hf : Monotone f) :
    ∑ τ : Fin T, ∑ code ∈ Finset.range NC, k*(f (τ.val*NC+code+1)-f (τ.val*NC+code)) =
      k*(f (T*NC)-f 0) := by
  simp only [← Finset.mul_sum]
  rw [m11t_tele T NC f hf]

section

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
variable {Q : H2MDictReq} {Nb : ℕ} {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage} {lim : Limits}

open Classical in
/-- The two loops, in the atoms of the fill work. -/
theorem m11t_loop_le (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (hE : H2Q3MEnv C Q Nb Mn ε ps lim o mem live) (c7a c10 : ℕ) :
    h2q3m11LoopT o mem c7a c10 ≤
      o.T*o.NC*(40*h2q3m11K o+70)+
      o.NC*((c7a+c10+200)*(2*∑ τ, m11tW o τ+o.T*(o.F+2)))+50*o.ng+
      c10*((o.L+2)^3*(o.D.tags*o.D.cols))*
        (∑ τ, ∑ c ∈ Finset.univ.filter (fun c => (o.G.fam τ).ValidCls o.D.anchor c),
          h2Q3MClassW C o.G o.sel o.smp τ c)+
      c10*((o.F+1)*(∑ g, o.O.keys g)*o.D.cols+o.ng)+20*o.T+20 := by
  have hinj : Function.Injective o.gs := by
    obtain ⟨hn, source, plan, b, hb, hRec⟩ := hE
    obtain ⟨-, -, -, -, -, -, -, -, hR, -⟩ := hRec
    exact hR.1
  have hk := m11d_keys_le o hinj
  set S := h2q3m11S o mem
  set H := m11tH o (m11tRw o)
  have hSm : Monotone S := m11t_S_mono o mem
  have hHm : Monotone (fun j => H (S j)) := (m11t_H_mono o _).comp hSm
  set CC := c7a+c10+200
  -- the step bound, summed
  have h1 : h2q3m11LoopT o mem c7a c10 ≤ ∑ τ : Fin o.T, (∑ code ∈ Finset.range o.NC,
      (40*h2q3m11K o+70+CC*(2*m11tW o τ+o.F+2)+50*(S (τ.val*o.NC+code+1)-S (τ.val*o.NC+code))+
        c10*(o.L+2)^3*(o.D.tags*o.D.cols)*(if S (τ.val*o.NC+code) < S (τ.val*o.NC+code+1) then
          h2Q3MClassW C o.G o.sel o.smp τ (h2Q3ClsOf (o.G.fam τ) code) else 0)+
        c10*(H (S (τ.val*o.NC+code+1))-H (S (τ.val*o.NC+code))))+20)+20 := by
    unfold h2q3m11LoopT
    exact Nat.add_le_add_right (Finset.sum_le_sum fun τ _ => Nat.add_le_add_right
      (Finset.sum_le_sum fun code _ => m11t_step_le o mem c7a c10 τ code) _) _
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at h1
  rw [m11t_split (40*h2q3m11K o+70) (fun τ => CC*(2*m11tW o τ+o.F+2))
    (fun τ code => 50*(S (τ.val*o.NC+code+1)-S (τ.val*o.NC+code)))
    (fun τ code => c10*(o.L+2)^3*(o.D.tags*o.D.cols)*(if S (τ.val*o.NC+code) < S (τ.val*o.NC+code+1) then
          h2Q3MClassW C o.G o.sel o.smp τ (h2Q3ClsOf (o.G.fam τ) code) else 0))
    (fun τ code => c10*(H (S (τ.val*o.NC+code+1))-H (S (τ.val*o.NC+code))))] at h1
  rw [m11t_tele_mul _ _ 50 S hSm, m11t_tele_mul _ _ c10 (fun j => H (S j)) hHm] at h1
  -- the pieces
  have e2 : ∑ τ : Fin o.T, CC*(2*m11tW o τ+o.F+2) = CC*(2*∑ τ, m11tW o τ+o.T*(o.F+2)) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
  have e3 : 50*(S (o.T*o.NC)-S 0) ≤ 50*o.ng :=
    Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (m11t_S_le o mem _))
  have e4 : ∑ τ : Fin o.T, ∑ code ∈ Finset.range o.NC,
      c10*(o.L+2)^3*(o.D.tags*o.D.cols)*(if S (τ.val*o.NC+code) < S (τ.val*o.NC+code+1) then
          h2Q3MClassW C o.G o.sel o.smp τ (h2Q3ClsOf (o.G.fam τ) code) else 0) ≤
      c10*((o.L+2)^3*(o.D.tags*o.D.cols))*∑ τ, ∑ c ∈ Finset.univ.filter (fun c => (o.G.fam τ).ValidCls o.D.anchor c),
          h2Q3MClassW C o.G o.sel o.smp τ c := by
    simp only [← Finset.mul_sum]
    rw [show c10*((o.L+2)^3*(o.D.tags*o.D.cols)) = c10*(o.L+2)^3*(o.D.tags*o.D.cols) by ring]
    exact Nat.mul_le_mul_left _ (Finset.sum_le_sum fun τ _ =>
      m11t_cls_sum o mem live hE τ (h2Q3MClassW C o.G o.sel o.smp τ))
  have e5 : c10*(H (S (o.T*o.NC))-H (S 0)) ≤ c10*((o.F+1)*(∑ g, o.O.keys g)*o.D.cols+o.ng) := by
    refine Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans ((m11t_H_le o _ _).trans ?_))
    have : ∑ s, m11tRw o s = (o.F+1)*∑ s, o.O.keys (o.gs s)*o.D.cols+o.ng := by
      simp only [m11tRw, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, mul_assoc]
    rw [this, mul_assoc]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hk) _
  rw [e2] at h1
  omega

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM11Time` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg M11 `driver`: leaf `m11d_time` (proved)

`LoadT+SumT+LoopT ≤ c·(FillWork+1)` with `c = c1+3(c7a+c10+200)+1000`: the per-code bound
(`TimeB`) summed over `(τ, code)` (`TimeC`): the records telescope, the classes with records are
distinct valid classes, and the unit work `Σ_f (ctx+SUW)` is paid once per code (`SmpWork`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

open Classical in
theorem m11d_time_done : type_of% @m11d_time := by
  intro C Q Nb Mn ε ps c1 c7a c10
  refine ⟨c1+3*(c7a+c10+200)+1000, fun lim x _ hp o mem live hE hT => ?_⟩
  have hNC : o.NC = (o.nmax+1)^(o.F*(o.L+1)) := by
    obtain ⟨hn, source, plan, b, hb, hRec⟩ := hE
    exact hRec.2.2.2.2.2.2.2.2.2
  have hNC1 : 1 ≤ o.NC := by rw [hNC]; exact Nat.one_le_pow _ _ (by omega)
  have hloop := m11t_loop_le o mem live hE c7a c10
  -- the unit work is the samples work
  have hSW : o.NC*∑ τ, m11tW o τ ≤ h2Q3SmpWork o.G o.NC := by
    unfold h2Q3SmpWork
    refine le_trans (le_of_eq ?_) (Nat.le_add_left _ _)
    congr 1
    refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun f _ => ?_
    simp only [h2q3m11CtxC, (o.G.fam τ).hL f]
  have hMW : h2Q3MargWork C o.G o.sel o.smp o.O =
      (∑ τ, ∑ c ∈ Finset.univ.filter (fun c => (o.G.fam τ).ValidCls o.D.anchor c),
          h2Q3MClassW C o.G o.sel o.smp τ c)*(o.D.tags*o.D.cols)+
        (o.F+1)*(∑ g, o.O.keys g)*o.D.cols := rfl
  have hFW : h2Q3MFillWork C o.G o.sel o.smp o.O o.L o.ng o.NC =
      (o.L+2)^3*h2Q3MargWork C o.G o.sel o.smp o.O+o.ng+o.T*o.NC*(h2q3m11K o+1)+
        o.T*(h2QSites x hp+o.F+1)+1+h2Q3SmpWork o.G o.NC := rfl
  unfold h2q3m11LoadT h2q3m11SumT
  rw [hMW] at hFW
  generalize h2Q3MFillWork C o.G o.sel o.smp o.O o.L o.ng o.NC = FW at hFW ⊢
  generalize h2q3m11LoopT o mem c7a c10 = LT at hloop ⊢
  generalize h2Q3SmpWork o.G o.NC = SW at hSW hFW
  generalize ∑ τ, m11tW o τ = W at hSW hloop
  generalize (∑ τ, ∑ c ∈ Finset.univ.filter (fun c => (o.G.fam τ).ValidCls o.D.anchor c),
      h2Q3MClassW C o.G o.sel o.smp τ c) = M1 at hloop hFW
  generalize (o.F+1)*(∑ g, o.O.keys g)*o.D.cols = KC at hloop hFW
  generalize o.D.tags*o.D.cols = tc at hloop hFW
  have hK : o.F ≤ h2q3m11K o := Nat.le_mul_of_pos_right _ (by omega)
  generalize h2q3m11K o = K at hK hloop hFW ⊢
  have hPL : 1 ≤ (o.L+2)^3 := Nat.one_le_pow _ _ (by omega)
  generalize (o.L+2)^3 = PL at hPL hloop hFW
  generalize h2QSites x hp = st at hFW ⊢
  generalize hCCe : c7a+c10+200 = CC at hloop ⊢
  have hCC : c10 ≤ CC := by omega
  -- pieces
  have hTN : o.T ≤ o.T*o.NC := Nat.le_mul_of_pos_right _ hNC1
  have hTNK : o.T*o.NC ≤ o.T*o.NC*(K+1) := Nat.le_mul_of_pos_right _ (by omega)
  have hKK : K+1 ≤ o.T*o.NC*(K+1) := Nat.le_mul_of_pos_left _ (Nat.mul_pos hT hNC1)
  have ha : c1*(o.T*(st+o.F+1)+1) ≤ c1*FW := Nat.mul_le_mul_left _ (by omega)
  have hb : o.NC*(CC*(2*W+o.T*(o.F+2))) ≤ CC*(2*FW) := by
    rw [show o.NC*(CC*(2*W+o.T*(o.F+2))) = CC*(2*(o.NC*W)+o.T*o.NC*(o.F+2)) by ring]
    have : o.T*o.NC*(o.F+2) ≤ o.T*o.NC*(K+1)*2 := by
      rw [mul_assoc (o.T*o.NC)]; exact Nat.mul_le_mul_left _ (by omega)
    exact Nat.mul_le_mul_left _ (by omega)
  have hc : c10*(PL*tc)*M1+c10*(KC+o.ng) ≤ CC*FW := by
    have : PL*tc*M1+KC ≤ PL*(M1*tc+KC) := by
      have : KC ≤ PL*KC := Nat.le_mul_of_pos_left _ hPL
      nlinarith
    calc c10*(PL*tc)*M1+c10*(KC+o.ng) = c10*(PL*tc*M1+KC+o.ng) := by ring
      _ ≤ CC*FW := Nat.mul_le_mul hCC (by omega)
  have hd : o.T*o.NC*(40*K+70) ≤ 70*(o.T*o.NC*(K+1)) := by
    rw [show 70*(o.T*o.NC*(K+1)) = o.T*o.NC*(70*K+70) by ring]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [show (c1+3*CC+1000)*(FW+1) = c1*FW+CC*(2*FW)+CC*FW+1000*FW+(c1+3*CC+1000) by ring]
  omega

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM11Load` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg M11 `driver`: leaf `m11d_load` (`m11s_` prefix)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

set_option maxHeartbeats 4000000 in
theorem m11d_load_done : type_of% @m11d_load := by
  intro C Q Nb Mn ε ps A P c1 lim d x _ hp o mem live σ s T Qd hG hH hd hTp g1 g2 gm hT hk
  have hlay := (m11d_lay_done C Q Nb Mn ε ps lim o mem live hH.1 hTp).1
  obtain ⟨hE, hS, hcells, -, -, -⟩ := hH
  have hE0 := hE
  obtain ⟨hn, source, plan, bb, hb, hrec⟩ := hE
  obtain ⟨hseg0, hd11, hf11, hbase, hpol, -⟩ := hrec
  obtain ⟨hfrd, hDict, hLn, -⟩ := hbase
  obtain ⟨hF0, hDN0, -⟩ := hDict
  obtain ⟨ra, fra, dsc, geo, e, hsegr, hdr4, hfra, hf4, hDA, hDN, hGM⟩ := hDN0
  unfold H2ADictAt at hDA
  obtain ⟨ctx, hsegA, hdA, -, -, hrb, hbk, -⟩ := hDA
  obtain ⟨L, nmax, partTab, pickTab, unitTab, hgseg, hd7, hf7, hLn', -⟩ := hGM
  obtain ⟨polTab, entTab, hsegP, hdP, hfP, -⟩ := hpol
  have hL : L = o.L := by
    have := (hLn ⟨0, hTp⟩).1; have := (hLn' ⟨0, hTp⟩).1; omega
  have hN : nmax = o.nmax := by
    have := (hLn ⟨0, hTp⟩).2; have := (hLn' ⟨0, hTp⟩).2; omega
  subst hL hN
  have c1' : mem (o.r₀+1) = (o.rd : ℤ) := by simpa using hseg0 1 (by simp)
  have c2 : mem (o.rd+1) = (ra : ℤ) := by simpa using hsegr 1 (by simp)
  have c4 : mem (o.rd+3) = (geo : ℤ) := by simpa using hsegr 3 (by simp)
  have c5a : mem (ra+4) = (o.D.cols : ℤ) := by simpa using hsegA 4 (by simp)
  have c7 : mem (o.r₀+7) = (o.ng : ℤ) := by simpa using hseg0 7 (by simp)
  have c8 : mem (o.r₀+8) = (o.grp : ℤ) := by simpa using hseg0 8 (by simp)
  have c13 : mem (o.r₀+5) = (o.pol : ℤ) := by simpa using hseg0 5 (by simp)
  have c15 : mem o.pol = (o.NC : ℤ) := by simpa using hsegP 0 (by simp)
  have g0 : mem geo = (o.F : ℤ) := by simpa using hgseg 0 (by simp)
  have g1' : mem (geo+1) = (o.T : ℤ) := by simpa using hgseg 1 (by simp)
  have g2' : mem (geo+2) = (o.L : ℤ) := by simpa using hgseg 2 (by simp)
  have g3' : mem (geo+3) = (o.nmax : ℤ) := by simpa using hgseg 3 (by simp)
  have d1 := m2_dense_mem hd11 (i := 1) (by norm_num)
  have d5 := m2_dense_mem hd11 (i := 5) (by norm_num)
  have d7 := m2_dense_mem hd11 (i := 7) (by norm_num)
  have d8 := m2_dense_mem hd11 (i := 8) (by norm_num)
  have h1 := m2_dense_mem hdr4 (i := 1) (by norm_num)
  have h3 := m2_dense_mem hdr4 (i := 3) (by norm_num)
  have a4 := m2_dense_mem hdA (i := 4) (by norm_num)
  have e0 := m2_dense_mem hd7 (i := 0) (by norm_num)
  have e1 := m2_dense_mem hd7 (i := 1) (by norm_num)
  have e2 := m2_dense_mem hd7 (i := 2) (by norm_num)
  have e3 := m2_dense_mem hd7 (i := 3) (by norm_num)
  have p0 := m2_dense_mem hdP (i := 0) (by norm_num)
  simp only [add_zero] at e0 p0
  have hsp := hS.space_le
  have hw := hS.const_le
  have hW : h2q3m11W o = o.fr₀+10+o.T*o.F+o.F*(o.L+1)+4*o.ng+o.F*h2Q3SCtxW o.L+
      ∑ s, o.O.keys (o.gs s)*o.D.cols := by
    unfold h2q3m11W h2q3m11A0 h2q3m11Us h2q3m11Gp h2q3m11DG h2q3m11K; ring
  have hC : o.F*h2Q3SCtxW o.L = o.F*(o.L*3+14) := by unfold h2Q3SCtxW; ring
  have hK : o.F*o.L+o.F = o.F*(o.L+1) := by ring
  have hDG : h2q3m11DG o = o.fr₀+10+o.T*o.F := rfl
  have hK' : h2q3m11K o = o.F*(o.L+1) := rfl
  have hGp : h2q3m11Gp o = h2q3m11DG o + h2q3m11K o := rfl
  have hUs : h2q3m11Us o = h2q3m11Gp o + 4*o.ng := rfl
  have hA0 : h2q3m11A0 o = h2q3m11Us o + o.F*h2Q3SCtxW o.L := rfl
  have hFC : (o.T*o.F : ℕ) ≤ h2Q3MFillCells o.G C o.sel o.smp o.O o.ng := by
    unfold h2Q3MFillCells; omega
  have hSp : o.fr₀+10+o.T*o.F+o.F*(o.L+1)+4*o.ng+o.F*(o.L*3+14) ≤ lim.space := by omega
  have hT3 : 300 ≤ T := by unfold h2q3m11LoadT at hT; omega
  have hA0le : h2q3m11Us o + o.F*(o.L*3+14) ≤ lim.space := by rw [hUs, hGp, hDG, hK']; omega
  have hLe : o.L*3+14 ≤ o.F*(o.L*3+14) := Nat.le_mul_of_pos_left _ hF0
  have hLeZ : (o.L:ℤ)*3+14 ≤ (o.F:ℤ)*((o.L:ℤ)*3+14) := by exact_mod_cast hLe
  have hFZ : (o.F:ℤ)*((o.L:ℤ)*3+14) ≤ lim.word := by
    have : ((o.F*(o.L*3+14) : ℕ):ℤ) ≤ lim.word := by omega
    exact_mod_cast this
  have hUZ : (h2q3m11Us o : ℤ) + (o.F:ℤ)*((o.L:ℤ)*3+14) ≤ lim.word := by
    have : ((h2q3m11Us o + o.F*(o.L*3+14) : ℕ):ℤ) ≤ lim.word := by omega
    exact_mod_cast this
  have hr0 : o.r₀+11 ≤ o.fr₀ := hf11
  refine IEnds.seq 250 (Q₁ := fun σ1 r1 => σ1.mem = mem ∧ r1 = live ∧ H2q3m11Regs o σ1) ?_
    (fun σ1 r1 hQ => ?_) (by omega)
  · rw [← gm] at c1' c2 c4 c5a c7 c8 c13 c15 g0 g1' g2' g3'
    unfold h2q3m11Load
    refine IEnds.ngkSetV (o.rd : ℤ) (by rw [ngk_ldval (A := o.r₀) (by simp [Function.update_apply, g1])]; exact c1')
      (by ngk_side [g1]) (by ngk_side [g1, d1]) (by ngk_side []) ?_
    refine IEnds.ngkSetV (ra : ℤ) (by rw [ngk_ldval (A := o.rd) (by simp [Function.update_apply, g1])]; exact c2)
      (by ngk_side [g1]) (by ngk_side [g1, h1]) (by ngk_side []) ?_
    refine IEnds.ngkSetV (geo : ℤ) (by rw [ngk_ldval (A := o.rd) (by simp [Function.update_apply, g1])]; exact c4)
      (by ngk_side [g1]) (by ngk_side [g1, h3]) (by ngk_side []) ?_
    refine IEnds.ngkSetV (o.pol : ℤ) (by rw [ngk_ldval (A := o.r₀) (by simp [Function.update_apply, g1])]; exact c13)
      (by ngk_side [g1]) (by ngk_side [g1, d5]) (by ngk_side []) ?_
    refine IEnds.ngkSetV (o.F : ℤ) (by rw [ngk_ldval0 (x := 5) (A := geo) (by simp [Function.update_apply, g1])]; exact g0)
      (by ngk_side [g1]) (by ngk_side [g1, e0]) (by ngk_side []) ?_
    refine IEnds.ngkSetV (o.T : ℤ) (by rw [ngk_ldval (A := geo) (by simp [Function.update_apply, g1])]; exact g1')
      (by ngk_side [g1]) (by ngk_side [g1, e1]) (by ngk_side []) ?_
    refine IEnds.ngkSetV (o.L : ℤ) (by rw [ngk_ldval (A := geo) (by simp [Function.update_apply, g1])]; exact g2')
      (by ngk_side [g1]) (by ngk_side [g1, e2]) (by ngk_side []) ?_
    refine IEnds.ngkSetV (o.nmax : ℤ) (by rw [ngk_ldval (A := geo) (by simp [Function.update_apply, g1])]; exact g3')
      (by ngk_side [g1]) (by ngk_side [g1, e3]) (by ngk_side []) ?_
    refine IEnds.ngkSetV (o.NC : ℤ) (by rw [ngk_ldval0 (x := 6) (A := o.pol) (by simp [Function.update_apply, g1])]; exact c15)
      (by ngk_side [g1]) (by ngk_side [g1, p0]) (by ngk_side []) ?_
    refine IEnds.ngkSetV (o.ng : ℤ) (by rw [ngk_ldval (A := o.r₀) (by simp [Function.update_apply, g1])]; exact c7)
      (by ngk_side [g1]) (by ngk_side [g1, d7]) (by ngk_side []) ?_
    refine IEnds.ngkSetV (o.grp : ℤ) (by rw [ngk_ldval (A := o.r₀) (by simp [Function.update_apply, g1])]; exact c8)
      (by ngk_side [g1]) (by ngk_side [g1, d8]) (by ngk_side []) ?_
    refine IEnds.ngkSetV (o.D.cols : ℤ) (by rw [ngk_ldval (A := ra) (by simp [Function.update_apply, g1])]; exact c5a)
      (by ngk_side [g1]) (by ngk_side [g1, a4]) (by ngk_side []) ?_
    refine IEnds.ngkSetV (h2q3m11DG o : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply, g2, hDG])
      (by ngk_side [g2]) (by ngk_side [g2]) (by ngk_side []) ?_
    refine IEnds.ngkSetV (h2q3m11K o : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply, hK']; ring)
      (by ngk_side []) (by ngk_side []) (by ngk_side []) ?_
    refine IEnds.ngkSetV (h2q3m11Gp o : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply, hGp, hDG, hK'])
      (by ngk_side []) (by ngk_side []) (by ngk_side []) ?_
    refine IEnds.ngkSetV (h2q3m11Us o : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply, hUs, hGp, hDG, hK'])
      (by ngk_side []) (by ngk_side []) (by ngk_side []) ?_
    refine IEnds.ngkSetLV (h2q3m11A0 o : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply, hA0, hUs, hGp, hDG, hK', hC])
      (by ngk_side []) (by ngk_side []) (by ngk_side []) ?_
    refine ⟨by simpa using gm, rfl, ?_⟩
    simp [H2q3m11Regs, Function.update_apply, g1, g2]
  · obtain ⟨hm1, hr1, hR⟩ := hQ
    rw [hr1]
    have hR' := hR
    obtain ⟨q1, q2, q7, q8, q9, q10, q11, q12, q13, q15, q16, q17, q18, q21, q35⟩ := hR'
    have hglob := hG lim (d+1) o mem live o.fr₀ hE0 hS (by omega) le_rfl (by omega)
    have hLT : h2q3m11LoadT o c1 = 300+c1*(o.T*(h2QSites x hp+o.F+1)+1) := rfl
    rw [hLT] at hT hk
    generalize c1*(o.T*(h2QSites x hp+o.F+1)+1) = XX at hglob hT hk ⊢
    refine IEnds.callVP2b (regs := [1, 2]) (vals := [(o.r₀ : ℤ), (o.fr₀ : ℤ)]) (by rw [hm1]; exact hglob)
      (by simp [q1, q2]) ?_ (by omega) (by simp; omega) ?_
    · intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> rw [abs_of_nonneg (by positivity)] <;> omega
    · intro ret μ' r' hRR σ' h29 hy hmem
      obtain ⟨hso, hsub, hgl⟩ := hRR
      refine (hk σ' r' ?_ hsub ?_ ?_).mono (by simp; omega) (fun _ _ h => h)
      · have e : ∀ i, i ≠ 29 → σ'.loc i = σ1.loc i := fun i hi => hy i hi
        exact ⟨by rw [e 1 (by decide)]; exact q1, by rw [e 2 (by decide)]; exact q2,
          by rw [e 7 (by decide)]; exact q7, by rw [e 8 (by decide)]; exact q8,
          by rw [e 9 (by decide)]; exact q9, by rw [e 10 (by decide)]; exact q10,
          by rw [e 11 (by decide)]; exact q11, by rw [e 12 (by decide)]; exact q12,
          by rw [e 13 (by decide)]; exact q13, by rw [e 15 (by decide)]; exact q15,
          by rw [e 16 (by decide)]; exact q16, by rw [e 17 (by decide)]; exact q17,
          by rw [e 18 (by decide)]; exact q18, by rw [e 21 (by decide)]; exact q21,
          by rw [e 35 (by decide)]; exact q35⟩
      · intro y hy
        have hy' : y < o.fr₀ ∨ o.fr₀ + (10 + o.T*o.F) ≤ y := by
          rcases hy with h | h
          · exact Or.inl h
          · right; have : h2q3m11DG o = o.fr₀ + 10 + o.T*o.F := rfl; omega
        rw [hmem]; exact hso y hy'
      · rw [hmem]
        simpa [h2q3m11DG, Nat.add_assoc] using hgl

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM11SumA` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg M11 `driver`: `m11d_sum`, the first loop (`m11s_` prefix)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-- The invariant of the sum loop after `j` rounds. -/
def M11sInv1 (σ : State) (r : Set ℤ) (kt : ℕ → ℕ) (cols : ℕ) (j : ℕ) (σ' : State) (r' : Set ℤ) : Prop :=
  σ'.mem = σ.mem ∧ r' = r ∧ σ'.loc 22 = ((∑ t ∈ Finset.range j, kt t*cols : ℕ) : ℤ) ∧
    ∀ y, y ≠ 22 → y ≠ 28 → y ≠ 43 → σ'.loc y = σ.loc y

theorem m11s_loop1 {lim : Limits} {P : Program} {d : ℕ} (hS : Std lim) (σ : State) (r : Set ℤ)
    (ng grp cols : ℕ) (kt : ℕ → ℕ) (g11 : σ.loc 11 = (ng : ℤ)) (g12 : σ.loc 12 = (grp : ℤ))
    (g13 : σ.loc 13 = (cols : ℤ)) (g22 : σ.loc 22 = 0) (hsp : grp+5*ng ≤ lim.space)
    (hrec : ∀ t < ng, σ.mem (grp+5*t+2) = (kt t : ℤ) ∧ ((grp+5*t+2 : ℕ) : ℤ) ∈ r)
    (htot : ∑ t ∈ Finset.range ng, kt t*cols ≤ lim.space) :
    IEnds lim P d (Stmt.for 28 (v 11) (.set 43 (M ((v 12 +' (k 5 *' v 28)) +' k 2)) ;;
      .set 22 (v 22 +' (v 43 *' v 13)))) σ r (40*ng+10)
      (fun σ' r' => σ'.mem = σ.mem ∧ r' = r ∧
        σ'.loc 22 = ((∑ t ∈ Finset.range ng, kt t*cols : ℕ) : ℤ) ∧
        ∀ y, y ≠ 22 → y ≠ 28 → y ≠ 43 → σ'.loc y = σ.loc y) := by
  have hw := hS.const_le
  have hspw := hS.space_le
  have cS : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hspw
  have hpre : ∀ j, j ≤ ng → ∑ t ∈ Finset.range j, kt t*cols ≤ lim.space := fun j hj =>
    le_trans (Finset.sum_le_sum_of_subset (Finset.range_mono hj)) htot
  refine H2QS.IEnds.forSum (lim := lim) (P := P) (d := d) (M11sInv1 σ r kt cols) ng (fun _ => 30)
    ⟨by simp, rfl, by simp [Function.update_apply, g22], fun y h1 h2 h3 => by
      simp [Function.update_apply, h2]⟩ ?_ ?_ ?_ (cS ng (by omega)) ?_
  · rintro j σ1 r1 hj h28 ⟨hm, hr, h22, hl⟩
    subst hr
    have l11 : σ1.loc 11 = (ng : ℤ) := by rw [hl 11 (by decide) (by decide) (by decide)]; exact g11
    have l12 : σ1.loc 12 = (grp : ℤ) := by rw [hl 12 (by decide) (by decide) (by decide)]; exact g12
    have l13 : σ1.loc 13 = (cols : ℤ) := by rw [hl 13 (by decide) (by decide) (by decide)]; exact g13
    obtain ⟨r1', r2'⟩ := hrec j hj
    have A := H2q3s5.IPR.addN (H2q3s5.IPR.addN (H2q3s5.IPR.var (lim := lim) (r := r1) l12)
      (H2q3s5.IPR.mulN (H2q3s5.IPR.const (n := 5) (by omega)) (H2q3s5.IPR.var h28)
        (cS _ (by omega))) (cS _ (by omega))) (H2q3s5.IPR.const (n := 2) (by omega))
        (cS _ (by omega))
    have Ld := H2q3s5.IPR.load (w := (kt j : ℤ)) A (by omega) (by rw [hm]; exact r1') r2'
    refine H2q3s5.IEnds.setI Ld (by simp [Expr.cost]) fun σ2 a2 o2 m2 => ?_
    have l22 : σ2.loc 22 = ((∑ t ∈ Finset.range j, kt t*cols : ℕ) : ℤ) := by
      rw [o2 22 (by decide)]; exact h22
    have l13' : σ2.loc 13 = (cols : ℤ) := by rw [o2 13 (by decide)]; exact l13
    have hnx : ∑ t ∈ Finset.range j, kt t*cols + kt j*cols ≤ lim.space := by
      rw [← Finset.sum_range_succ]; exact hpre (j+1) (by omega)
    have kjc : kt j*cols ≤ lim.space := by omega
    have B := H2q3s5.IPR.addN (H2q3s5.IPR.var (lim := lim) (r := r1) l22)
      (H2q3s5.IPR.mulN (H2q3s5.IPR.var (lim := lim) (r := r1) a2) (H2q3s5.IPR.var (lim := lim) (r := r1) l13') (cS _ kjc)) (cS _ hnx)
    refine H2q3s5.IEnds.setL B (by simp [Expr.cost]) fun σ3 a3 o3 m3 => ?_
    refine ⟨by rw [o3 28 (by decide), o2 28 (by decide)]; exact h28, ?_⟩
    refine ⟨by simp [m3, m2, hm], rfl, ?_, fun y h1 h2 h3 => ?_⟩
    · simp only [Function.update_apply]
      rw [if_neg (by decide), a3, Finset.sum_range_succ]
    · simp only [Function.update_apply]
      rw [if_neg h2, o3 y h1, o2 y h3]; exact hl y h1 h2 h3
  · rintro σ1 r1 h28 ⟨hm, hr, h22, hl⟩
    exact ⟨hm, hr, h22, hl⟩
  · rintro j σ1 r1 hj h28 ⟨hm, hr, h22, hl⟩
    refine ⟨trivial, ?_, H2QS.reads_reg (by simp [oracleNativeRegisterExpr])⟩
    simp [Expr.val, hl 11 (by decide) (by decide) (by decide), g11]
  · simp only [Expr.cost]
    simp
    omega

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM11SumB` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg M11 `driver`: `m11d_sum`, the digit-zeroing loop (`m11s_` prefix)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-- The invariant of the zeroing loop after `j` rounds. -/
def M11sInv2 (σ : State) (r : Set ℤ) (dg : ℕ) (j : ℕ) (σ' : State) (r' : Set ℤ) : Prop :=
  (∀ y, (y < dg ∨ dg+j ≤ y) → σ'.mem y = σ.mem y) ∧
  (∀ e < j, σ'.mem (dg+e) = 0 ∧ ((dg+e : ℕ) : ℤ) ∈ r') ∧ r ⊆ r' ∧
  ∀ y, y ≠ 28 → σ'.loc y = σ.loc y

theorem m11s_loop2 {lim : Limits} {P : Program} {d : ℕ} (hS : Std lim) (σ : State) (r : Set ℤ)
    (dg K : ℕ) (g21 : σ.loc 21 = (dg : ℤ)) (g35 : σ.loc 35 = (K : ℤ)) (hsp : dg+K ≤ lim.space) :
    IEnds lim P d (Stmt.for 28 (v 35) (.store (v 21 +' v 28) (k 0))) σ r (40*K+10)
      (fun σ' r' => (∀ y, (y < dg ∨ dg+K ≤ y) → σ'.mem y = σ.mem y) ∧
        (∀ e < K, σ'.mem (dg+e) = 0 ∧ ((dg+e : ℕ) : ℤ) ∈ r') ∧ r ⊆ r' ∧
        ∀ y, y ≠ 28 → σ'.loc y = σ.loc y) := by
  have hw := hS.const_le
  have hspw := hS.space_le
  have cS : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hspw
  refine H2QS.IEnds.forSum (lim := lim) (P := P) (d := d) (M11sInv2 σ r dg) K (fun _ => 30)
    ⟨fun y _ => rfl, fun e he => by omega, fun _ h => h, fun y h1 => by
      simp [Function.update_apply, h1]⟩ ?_ ?_ ?_ (cS K (by omega)) ?_
  · rintro j σ1 r1 hj h28 ⟨hm, hz, hr, hl⟩
    have l21 : σ1.loc 21 = (dg : ℤ) := by rw [hl 21 (by decide)]; exact g21
    have A := H2q3s5.IPR.addN (H2q3s5.IPR.var (lim := lim) (r := r1) l21)
      (H2q3s5.IPR.var (lim := lim) (r := r1) h28) (cS _ (by omega))
    refine H2q3s5.IEnds.storeL (b := dg+j) A (H2q3s5.IPR.const (n := 0) (by omega)) (by omega)
      (by simp [Expr.cost]) fun σ2 e2 a2 o2 => ?_
    refine ⟨by rw [e2]; exact h28, ?_, ?_, ?_, ?_⟩
    · intro y hy
      simp only []
      rw [o2 y (by omega), hm y (by omega)]
    · intro e he
      simp only [e2]
      by_cases hej : e = j
      · subst hej
        exact ⟨by simpa using a2, Set.mem_insert _ _⟩
      · have : e < j := by omega
        obtain ⟨z1, z2⟩ := hz e this
        exact ⟨by rw [o2 _ (by omega)]; exact z1, Set.mem_insert_of_mem _ z2⟩
    · exact hr.trans (Set.subset_insert _ _)
    · intro y hy
      simp only [Function.update_apply, e2]
      rw [if_neg hy]; exact hl y hy
  · rintro σ1 r1 h28 ⟨hm, hz, hr, hl⟩
    exact ⟨fun y hy => hm y hy, hz, hr, hl⟩
  · rintro j σ1 r1 hj h28 ⟨hm, hz, hr, hl⟩
    refine ⟨trivial, ?_, H2QS.reads_reg (by simp [oracleNativeRegisterExpr])⟩
    simp [Expr.val, hl 35 (by decide), g35]
  · simp only [Expr.cost]
    simp
    omega

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM11Sum` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg M11 `driver`: leaf `m11d_sum` (`m11s_` prefix)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

theorem m11s_sum_range {n : ℕ} (f : Fin n → ℕ) (c : ℕ) :
    ∑ t ∈ Finset.range n, (fun t => if h : t < n then f ⟨t, h⟩ else 0) t * c = ∑ s, f s * c := by
  rw [← Fin.sum_univ_eq_sum_range (fun t => (fun t => if h : t < n then f ⟨t, h⟩ else 0) t * c)]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [s.isLt]

set_option maxHeartbeats 4000000 in
theorem m11d_sum_done : type_of% @m11d_sum := by
  intro C Q Nb Mn ε ps lim P d x _ hp o mem live σ r hH hTp hReg hlr hlow hGl
  have hlay := (m11d_lay_done C Q Nb Mn ε ps lim o mem live hH.1 hTp).1
  obtain ⟨hE, hS, hcells, -, -, -⟩ := hH
  obtain ⟨hn, source, plan, bb, hb, hrec⟩ := hE
  obtain ⟨-, -, hf11, hbase, -, -, -, -, hR, -⟩ := hrec
  obtain ⟨hinj, hgrp, hgrpd, -, -, -, -, hrecs, -⟩ := hR
  obtain ⟨q1, q2, q7, q8, q9, q10, q11, q12, q13, q15, q16, q17, q18, q21, q35⟩ := hReg
  have hsp := hS.space_le
  have hw := hS.const_le
  have cS : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsp
  have hW : h2q3m11W o = h2q3m11A0 o + ∑ s, o.O.keys (o.gs s)*o.D.cols := rfl
  have hA0 : h2q3m11A0 o = h2q3m11Us o + o.F*h2Q3SCtxW o.L := rfl
  have hUs : h2q3m11Us o = h2q3m11Gp o + 4*o.ng := rfl
  have hGp : h2q3m11Gp o = h2q3m11DG o + h2q3m11K o := rfl
  have hWs : h2q3m11W o ≤ lim.space := by omega
  set kt : ℕ → ℕ := fun t => if h : t < o.ng then o.O.keys (o.gs ⟨t, h⟩) else 0 with hkt
  have hSig : ∑ t ∈ Finset.range o.ng, kt t*o.D.cols = ∑ s, o.O.keys (o.gs s)*o.D.cols :=
    m11s_sum_range (fun s => o.O.keys (o.gs s)) o.D.cols
  have hrk : ∀ t < o.ng, σ.mem (o.grp+5*t+2) = (kt t : ℤ) ∧ ((o.grp+5*t+2 : ℕ) : ℤ) ∈ r := by
    intro t ht
    obtain ⟨hseg, -⟩ := hrecs ⟨t, ht⟩
    have e : mem (o.grp+5*t+2) = (o.O.keys (o.gs ⟨t, ht⟩) : ℤ) := by simpa using hseg 2 (by simp)
    have d2 := m2_dense_mem hgrpd (i := 5*t+2) (by show 5*t+2 < 5*o.ng; clear * - ht; omega)
    refine ⟨?_, hlr (by simpa [add_assoc] using d2)⟩
    rw [hlow (o.grp+5*t+2) (by omega), e]; simp [hkt, ht]
  have hsp1 : o.grp+5*o.ng ≤ lim.space := by omega
  have htot : ∑ t ∈ Finset.range o.ng, kt t*o.D.cols ≤ lim.space := by rw [hSig]; omega
  have hdgK : h2q3m11DG o+h2q3m11K o ≤ lim.space := by omega
  have hT : h2q3m11SumT o = 40*o.ng+40*h2q3m11K o+60 := rfl
  unfold h2q3m11Sum
  rw [hT]
  refine H2q3s5.IEnds.setI (H2q3s5.IPR.const (n := 0) (by omega)) (by simp [Expr.cost] <;> omega)
    fun σ1 a1 o1 m1 => ?_
  have p11 : σ1.loc 11 = (o.ng : ℤ) := by rw [o1 11 (by decide)]; exact q11
  have p12 : σ1.loc 12 = (o.grp : ℤ) := by rw [o1 12 (by decide)]; exact q12
  have p13 : σ1.loc 13 = (o.D.cols : ℤ) := by rw [o1 13 (by decide)]; exact q13
  refine IEnds.seq (40*o.ng+10) (m11s_loop1 hS σ1 r o.ng o.grp o.D.cols kt p11 p12 p13 (by simpa using a1)
    hsp1 (fun t ht => by rw [m1]; exact hrk t ht) htot) (fun σ2 r2 hq => ?_) (by simp [Expr.cost] <;> omega)
  obtain ⟨hm2, hr2, h22, hl2⟩ := hq
  subst hr2
  have p18 : σ2.loc 18 = (h2q3m11A0 o : ℤ) := by rw [hl2 18 (by decide) (by decide) (by decide), o1 18 (by decide)]; exact q18
  have hWw : ((h2q3m11A0 o + ∑ t ∈ Finset.range o.ng, kt t*o.D.cols : ℕ) : ℤ) ≤ lim.word := by
    rw [hSig, ← hW]; exact cS _ hWs
  have B := H2q3s5.IPR.addN (H2q3s5.IPR.var (lim := lim) (r := r2) p18)
    (H2q3s5.IPR.var (lim := lim) (r := r2) h22) hWw
  refine H2q3s5.IEnds.setI B (by simp [Expr.cost] <;> omega) fun σ3 a3 o3 m3 => ?_
  have p21 : σ3.loc 21 = (h2q3m11DG o : ℤ) := by
    rw [o3 21 (by decide), hl2 21 (by decide) (by decide) (by decide), o1 21 (by decide)]; exact q21
  have p35 : σ3.loc 35 = (h2q3m11K o : ℤ) := by
    rw [o3 35 (by decide), hl2 35 (by decide) (by decide) (by decide), o1 35 (by decide)]; exact q35
  refine IEnds.seq (40*h2q3m11K o+10) (m11s_loop2 hS σ3 r2 (h2q3m11DG o) (h2q3m11K o) p21 p35 hdgK)
    (fun σ4 r4 hq => ?_) (by simp [Expr.cost] <;> omega)
  obtain ⟨hm4, hz4, hr4, hl4⟩ := hq
  have p18' : σ4.loc 18 = (h2q3m11A0 o : ℤ) := by
    rw [hl4 18 (by decide), o3 18 (by decide)]; exact p18
  refine H2q3s5.IEnds.setI (H2q3s5.IPR.const (n := 0) (by omega)) (by simp [Expr.cost] <;> omega)
    fun σ5 a5 o5 m5 => ?_
  have p18'' : σ5.loc 18 = (h2q3m11A0 o : ℤ) := by rw [o5 18 (by decide)]; exact p18'
  refine H2q3s5.IEnds.setL (H2q3s5.IPR.var (lim := lim) (r := r4) p18'') (by simp [Expr.cost] <;> omega)
    fun σ6 a6 o6 m6 => ?_
  have e6 : ∀ y, y ≠ 19 → y ≠ 22 → y ≠ 28 → y ≠ 38 → y ≠ 39 → y ≠ 43 → σ6.loc y = σ.loc y := by
    intro y h19 h22' h28 h38 h39 h43
    rw [o6 y h39, o5 y h38, hl4 y h28, o3 y h19, hl2 y h22' h28 h43, o1 y h22']
  have mm : ∀ y, y < h2q3m11DG o → σ6.mem y = σ.mem y := by
    intro y hy
    rw [m6, m5, hm4 y (Or.inl hy), m3, hm2, m1]
  have hfrDG : o.fr₀ ≤ h2q3m11DG o := by unfold h2q3m11DG; omega
  refine ⟨⟨by rw [e6 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact q1,
    by rw [e6 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact q2,
    by rw [e6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact q7,
    by rw [e6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact q8,
    by rw [e6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact q9,
    by rw [e6 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact q10,
    by rw [e6 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact q11,
    by rw [e6 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact q12,
    by rw [e6 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact q13,
    by rw [e6 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact q15,
    by rw [e6 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact q16,
    by rw [e6 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact q17,
    by rw [e6 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact q18,
    by rw [e6 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact q21,
    by rw [e6 35 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact q35⟩,
    ?_, ?_, ?_, ?_⟩
  · rw [o6 19 (by decide), o5 19 (by decide), hl4 19 (by decide), a3, hW, hSig]
  · rw [o6 38 (by decide), a5]
    simp [h2q3m11S, h2q3m11Lo]
  · rw [a6]
    simp [h2q3m11Tot, h2q3m11Lo]
  · refine ⟨fun y hy => ?_, hlr.trans hr4, ?_, fun e he => ?_, ⟨fun _ => 0, fun s hs => ?_⟩⟩
    · rw [mm y (by omega), hlow y hy]
    · exact h2q3s7c_globAt_frame C hGl mm hr4 le_rfl
    · obtain ⟨z1, z2⟩ := hz4 e he
      refine ⟨?_, z2⟩
      rw [m6, m5, z1]; simp
    · simp [h2q3m11Lo] at hs

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX2Scan` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X2: one pool element scanned (shared by `score` and `drop`)

Registers `0 mk, 3 n, 4 P2 = 2^n, 9 address`; the block loads `x := mem[reg 9]` into `20`, and runs
the subset test `mk ⊆ x` (registers `10..19`); the result is in `17`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def osx2ScanPre : List Sm :=
  [.ld 20 (v 9), .set 10 (v 0), .set 11 (v 20), .set 12 (v 4), .set 13 (v 3), .set 17 (k 1)]

section

variable {lim : Limits} {P : Program} {d : ℕ} (E : SmEnv)

theorem osx2_scan_pre_run (n mk x a : ℕ) (s : SlSt) (h0 : s.ρ 0 = mk) (h3 : s.ρ 3 = n)
    (h4 : s.ρ 4 = 2^n) (h9 : s.ρ 9 = a) (hx : (s.μ a).toNat = x) :
    let s0 := smRun E osx2ScanPre s
    s0.ρ 10 = mk ∧ s0.ρ 11 = x ∧ s0.ρ 12 = 2^n ∧ s0.ρ 13 = n ∧ s0.ρ 17 = 1 ∧ s0.ρ 20 = x ∧
      s0.μ = s.μ ∧ s0.r = s.r ∧ (∀ y, y < 10 → s0.ρ y = s.ρ y) := by
  intro s0
  simp only [s0, smRun, osx2ScanPre, Sm.step, slEv, h0, h3, h4, h9, hx, Function.update_apply]
  refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, fun y hy => ?_⟩
  simp [show y ≠ 17 by omega, show y ≠ 13 by omega, show y ≠ 12 by omega, show y ≠ 11 by omega,
    show y ≠ 10 by omega, show y ≠ 20 by omega]

theorem osx2_scan_run (n mk x a : ℕ) (hmk : mk < 2^n) (hx : x < 2^n) (s : SlSt)
    (h0 : s.ρ 0 = mk) (h3 : s.ρ 3 = n) (h4 : s.ρ 4 = 2^n) (h9 : s.ρ 9 = a)
    (hld : (s.μ a).toNat = x) :
    let t := smIter E osx2SubBody 14 (smRun E osx2ScanPre s) n
    t.ρ 17 = osx2SubB n mk x ∧ t.ρ 20 = x ∧ (∀ y, y < 10 → t.ρ y = s.ρ y) ∧ t.μ = s.μ ∧
      t.r = s.r := by
  intro t
  obtain ⟨a10, a11, a12, a13, a17, a20, am, ar, afr⟩ := osx2_scan_pre_run E n mk x a s h0 h3 h4 h9 hld
  obtain ⟨⟨b10, b11, b12, b13, b14, b17, bm, br⟩, blo, bhi⟩ :=
    osx2_sub_iter E n mk x hmk hx _ a10 a11 a12 a13 a17 n le_rfl _ rfl
  refine ⟨?_, ?_, fun y hy => ?_, ?_, ?_⟩
  · rw [b17]; unfold osx2SubB
    by_cases h : osx2Sub n mk x
    · rw [if_pos ((osx2SubUp_full _ _ _).2 h), if_pos h]
    · rw [if_neg (fun h' => h ((osx2SubUp_full _ _ _).1 h')), if_neg h]
  · rw [bhi 20 (by omega), a20]
  · rw [blo y hy, afr y hy]
  · rw [bm, am]
  · rw [br, ar]

theorem osx2_scan_conds (B n mk x a : ℕ) (hmk : mk < 2^n) (hx : x < 2^n) (hnB : 2^n*2+1 ≤ B)
    (s : SlSt) (h0 : s.ρ 0 = mk) (h3 : s.ρ 3 = n) (h4 : s.ρ 4 = 2^n) (h9 : s.ρ 9 = a)
    (hld : (s.μ a).toNat = x) (hsp : a < lim.space) (hr : (a : ℤ) ∈ s.r) (hpos : 0 ≤ s.μ a) :
    smOk E lim P d B osx2ScanPre s ∧
      (∀ k ≤ n, slRok (smIter E osx2SubBody 14 (smRun E osx2ScanPre s) k).ρ B (v 13) ∧
        slEv (smIter E osx2SubBody 14 (smRun E osx2ScanPre s) k).ρ (v 13) = n) ∧
      (∀ k < n, smOk E lim P d B osx2SubBody (smIter E osx2SubBody 14 (smRun E osx2ScanPre s) k)) := by
  obtain ⟨a10, a11, a12, a13, a17, a20, am, ar, afr⟩ := osx2_scan_pre_run E n mk x a s h0 h3 h4 h9 hld
  have hk : ∀ k ≤ n, (smIter E osx2SubBody 14 (smRun E osx2ScanPre s) k).ρ 10 = mk*2^k % 2^n ∧
      (smIter E osx2SubBody 14 (smRun E osx2ScanPre s) k).ρ 11 = x*2^k % 2^n ∧
      (smIter E osx2SubBody 14 (smRun E osx2ScanPre s) k).ρ 12 = 2^n ∧
      (smIter E osx2SubBody 14 (smRun E osx2ScanPre s) k).ρ 13 = n := fun k hk => by
    obtain ⟨⟨b10, b11, b12, b13, -⟩, -⟩ :=
      osx2_sub_iter E n mk x hmk hx _ a10 a11 a12 a13 a17 k hk _ rfl
    exact ⟨b10, b11, b12, b13⟩
  have hnb : n < 2^n := Nat.lt_two_pow_self
  refine ⟨?_, fun k hkn => ?_, fun k hkn => ?_⟩
  · simp only [osx2ScanPre, smOk, Sm.ok, Sm.step, slRok, slEv, Function.update_apply, h0, h3, h4, h9,
      hld, hsp, hr, hpos, and_true, true_and, if_true, ite_true]
    omega
  · obtain ⟨-, -, -, h13⟩ := hk k hkn
    simp only [slRok, slEv, h13, and_self]
  · obtain ⟨h10, h11, h12, -⟩ := hk k hkn.le
    exact osx2_sub_ok E B n mk x k hkn hnB _ h10 h11 h12

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX2Drop` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# STATUS: done (the outer loop `osx2_drop_iter`, the side conditions and `osx2_drop_imeets` are in `X2DropIter`).
# shells X2: the leaf `drop(mk, src, m, n, P2, dst, flag)`

Compacts `mem[src..src+m)` into `mem[dst..)`, keeping the `x` with `¬ mk ⊆ x` (all of them when
`flag = 1`); returns the number kept. `src = dst` (in place) or `src+m ≤ dst`.
Locals `0 mk, 1 src, 2 m, 3 n, 4 P2, 5 dst, 6 flag, 7 j, 8 newm, 9 address`, the scan block `10..20`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def osx2DropP0 : List Sm := [.set 8 (k 0)]
def osx2DropPre : List Sm := .set 9 (v 1 +' v 7) :: osx2ScanPre
def osx2DropPost : List Sm :=
  [.cset (.eq (v 6) (k 1)) 17 (k 0), .st (v 5 +' v 8) (v 20), .set 8 (v 8 +' (k 1 -' v 17))]
def osx2DropP1 : List Sm := [.set 0 (v 8)]

def osx2Drop : Stmt :=
  smStmt osx2DropP0 ;; (Stmt.for 7 (v 2) (smStmt osx2DropPre ;;
    (Stmt.for 14 (v 13) (smStmt osx2SubBody) ;; smStmt osx2DropPost)) ;; smStmt osx2DropP1)

/-- The model: memory and number kept after `j` elements. -/
def osx2DropSt (μ : ℕ → ℤ) (src dst mk n flag : ℕ) : ℕ → (ℕ → ℤ) × ℕ
  | 0 => (μ, 0)
  | j+1 =>
    let st := osx2DropSt μ src dst mk n flag j
    let x := (st.1 (src+j)).toNat
    (Function.update st.1 (dst+st.2) (x : ℤ),
      st.2 + (1 - (if flag = 1 then 0 else osx2SubB n mk x)))

theorem osx2DropSt_le (μ : ℕ → ℤ) (src dst mk n flag : ℕ) :
    ∀ j, (osx2DropSt μ src dst mk n flag j).2 ≤ j
  | 0 => by simp [osx2DropSt]
  | j+1 => by
      have := osx2DropSt_le μ src dst mk n flag j
      simp only [osx2DropSt]; omega

theorem osx2DropSt_flag (μ : ℕ → ℤ) (src dst mk n : ℕ) :
    ∀ j, (osx2DropSt μ src dst mk n 1 j).2 = j
  | 0 => by simp [osx2DropSt]
  | j+1 => by
      have := osx2DropSt_flag μ src dst mk n j
      simp only [osx2DropSt, this]; simp

theorem osx2DropSt_read (μ : ℕ → ℤ) (src dst mk n flag m : ℕ) (hd : src = dst ∨ src+m ≤ dst) :
    ∀ j ≤ m, ∀ i, j ≤ i → i < m → (osx2DropSt μ src dst mk n flag j).1 (src+i) = μ (src+i)
  | 0 => by intro _ i _ _; simp [osx2DropSt]
  | j+1 => by
      intro hj i hi him
      have ih := osx2DropSt_read μ src dst mk n flag m hd j (by omega) i (by omega) him
      have := osx2DropSt_le μ src dst mk n flag j
      simp only [osx2DropSt]
      rw [Function.update_of_ne (by omega), ih]


section

variable {lim : Limits} {P : Program} {d : ℕ} (E : SmEnv)

def osx2DropInv (mk src m n dst flag : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (j : ℕ) (s : SlSt) : Prop :=
  s.ρ 0 = mk ∧ s.ρ 1 = src ∧ s.ρ 2 = m ∧ s.ρ 3 = n ∧ s.ρ 4 = 2^n ∧ s.ρ 5 = dst ∧ s.ρ 6 = flag ∧
    s.ρ 7 = j ∧ s.ρ 8 = (osx2DropSt μ src dst mk n flag j).2 ∧
    s.μ = (osx2DropSt μ src dst mk n flag j).1 ∧ r0 ⊆ s.r ∧
    ∀ i < j, ((dst + (osx2DropSt μ src dst mk n flag i).2 : ℕ) : ℤ) ∈ s.r

theorem osx2_drop_scan (n mk src m j x : ℕ) (hmk : mk < 2^n) (hx : x < 2^n) (s : SlSt)
    (h0 : s.ρ 0 = mk) (h1 : s.ρ 1 = src) (h3 : s.ρ 3 = n) (h4 : s.ρ 4 = 2^n) (h7 : s.ρ 7 = j)
    (hld : (s.μ (src+j)).toNat = x) :
    let t := smIter E osx2SubBody 14 (smRun E osx2DropPre s) n
    t.ρ 17 = osx2SubB n mk x ∧ t.ρ 20 = x ∧ (∀ y, y < 10 → y ≠ 9 → t.ρ y = s.ρ y) ∧ t.μ = s.μ ∧
      t.r = s.r := by
  have e9 : smRun E osx2DropPre s = smRun E osx2ScanPre (smRun E [.set 9 (v 1 +' v 7)] s) := rfl
  have s9 : (smRun E [.set 9 (v 1 +' v 7)] s).ρ 9 = src + j := by
    simp [smRun, Sm.step, slEv, h1, h7]
  have s9' : ∀ y, y ≠ 9 → (smRun E [.set 9 (v 1 +' v 7)] s).ρ y = s.ρ y := by
    intro y hy; simp [smRun, Sm.step, Function.update_apply, hy]
  obtain ⟨c1, c2, c3, c4, c5⟩ := osx2_scan_run E n mk x (src+j) hmk hx
    (smRun E [.set 9 (v 1 +' v 7)] s) (by rw [s9' 0 (by norm_num), h0]) (by rw [s9' 3 (by norm_num), h3])
    (by rw [s9' 4 (by norm_num), h4]) s9 (by simp [smRun, Sm.step, hld])
  rw [e9]
  refine ⟨c1, c2, fun y hy hy9 => ?_, ?_, ?_⟩
  · rw [c3 y hy, s9' y hy9]
  · rw [c4]; simp [smRun, Sm.step]
  · rw [c5]; simp [smRun, Sm.step]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX2Score` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X2: the leaf `score(mk, ws, m, n, P2)` = `∑ j<m, [mk ⊆ mem[ws+j]]`

Locals `0 mk, 1 ws, 2 m, 3 n, 4 P2, 5 j (outer counter), 6 cnt, 9 address`, the scan block `10..20`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def osx2ScoreP0 : List Sm := [.set 6 (k 0)]
def osx2ScorePre : List Sm := .set 9 (v 1 +' v 5) :: osx2ScanPre
def osx2ScorePost : List Sm := [.set 6 (v 6 +' v 17)]
def osx2ScoreP1 : List Sm := [.set 0 (v 6)]

def osx2Score : Stmt :=
  smStmt osx2ScoreP0 ;; (Stmt.for 5 (v 2) (smStmt osx2ScorePre ;;
    (Stmt.for 14 (v 13) (smStmt osx2SubBody) ;; smStmt osx2ScorePost)) ;; smStmt osx2ScoreP1)

/-- The coverage count. -/
def osx2ScoreM (μ : ℕ → ℤ) (ws m n mk : ℕ) : ℕ := ∑ j ∈ Finset.range m, osx2SubB n mk (μ (ws+j)).toNat

section

variable {lim : Limits} {P : Program} {d : ℕ} (E : SmEnv)

/-- The state invariant of the outer loop. -/
def osx2ScoreInv (mk ws m n : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (j : ℕ) (s : SlSt) : Prop :=
  s.ρ 0 = mk ∧ s.ρ 1 = ws ∧ s.ρ 2 = m ∧ s.ρ 3 = n ∧ s.ρ 4 = 2^n ∧ s.ρ 5 = j ∧
    s.ρ 6 = osx2ScoreM μ ws j n mk ∧ s.μ = μ ∧ s.r = r0

theorem osx2_score_step (n mk ws m j x : ℕ) (hmk : mk < 2^n) (hx : x < 2^n) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hld : (μ (ws+j)).toNat = x) (s : SlSt)
    (hs : osx2ScoreInv mk ws m n μ r0 j s) :
    let t := smIter E osx2SubBody 14 (smRun E osx2ScorePre s) n
    t.ρ 17 = osx2SubB n mk x ∧ t.ρ 20 = x ∧ (∀ y, y < 10 → y ≠ 9 → t.ρ y = s.ρ y) ∧ t.μ = s.μ ∧
      t.r = s.r ∧ (smRun E osx2ScanPre (smRun E [.set 9 (v 1 +' v 5)] s)).μ = s.μ := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, hm, hr⟩ := hs
  have e9 : smRun E osx2ScorePre s = smRun E osx2ScanPre (smRun E [.set 9 (v 1 +' v 5)] s) := rfl
  have s9 : (smRun E [.set 9 (v 1 +' v 5)] s).ρ 9 = ws + j := by
    simp [smRun, Sm.step, slEv, h1, h5]
  have s9' : ∀ y, y ≠ 9 → (smRun E [.set 9 (v 1 +' v 5)] s).ρ y = s.ρ y := by
    intro y hy; simp [smRun, Sm.step, Function.update_apply, hy]
  obtain ⟨c1, c2, c3, c4, c5⟩ := osx2_scan_run E n mk x (ws+j) hmk hx
    (smRun E [.set 9 (v 1 +' v 5)] s) (by rw [s9' 0 (by norm_num), h0]) (by rw [s9' 3 (by norm_num), h3])
    (by rw [s9' 4 (by norm_num), h4]) s9 (by simp [smRun, Sm.step, hm, hld])
  rw [e9]
  refine ⟨c1, c2, fun y hy hy9 => ?_, ?_, ?_, ?_⟩
  · rw [c3 y hy, s9' y hy9]
  · rw [c4]; simp [smRun, Sm.step]
  · rw [c5]; simp [smRun, Sm.step]
  · obtain ⟨-, -, -, -, -, -, am, -, -⟩ := osx2_scan_pre_run E n mk x (ws+j) (smRun E [.set 9 (v 1 +' v 5)] s)
      (by rw [s9' 0 (by norm_num), h0]) (by rw [s9' 3 (by norm_num), h3])
      (by rw [s9' 4 (by norm_num), h4]) s9 (by simp [smRun, Sm.step, hm, hld])
    rw [am]; simp [smRun, Sm.step]

theorem osx2_score_iter (mk ws m n : ℕ) (hmk : mk < 2^n) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hpool : ∀ j < m, (μ (ws+j)).toNat < 2^n) :
    ∀ j ≤ m, osx2ScoreInv mk ws m n μ r0 j
      (nikIter (osxNestStp E osx2ScorePre osx2SubBody osx2ScorePost 14 n) 5
        (smRun E osx2ScoreP0 (m3init [mk, ws, m, n, 2^n] μ r0)) j) := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [osx2ScoreInv, nikIter, osx2ScoreP0, smRun, Sm.step, m3init, slEv, osx2ScoreM,
      Function.update_apply]
  | succ j ih =>
    intro hj
    have hinv := ih (by omega)
    simp only [nikIter]
    generalize nikIter (osxNestStp E osx2ScorePre osx2SubBody osx2ScorePost 14 n) 5
      (smRun E osx2ScoreP0 (m3init [mk, ws, m, n, 2^n] μ r0)) j = s at *
    obtain ⟨c1, c2, c3, c4, c5, -⟩ := osx2_score_step E n mk ws m j _ hmk (hpool j (by omega)) μ r0 rfl s hinv
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, hm, hr⟩ := hinv
    simp only [osxNestStp, osx2ScorePost, smRun, Sm.step, slEv, Function.update_apply, osx2ScoreInv]
    refine ⟨by simp [c3 0 (by norm_num) (by norm_num), h0], by simp [c3 1 (by norm_num) (by norm_num), h1],
      by simp [c3 2 (by norm_num) (by norm_num), h2], by simp [c3 3 (by norm_num) (by norm_num), h3],
      by simp [c3 4 (by norm_num) (by norm_num), h4], by simp, ?_, by rw [c4, hm], by rw [c5, hr]⟩
    simp [c1, c3 6 (by norm_num) (by norm_num), h6, osx2ScoreM, Finset.sum_range_succ]

theorem osx2SubB_le (n a b : ℕ) : osx2SubB n a b ≤ 1 := by
  unfold osx2SubB; split_ifs <;> omega

theorem osx2ScoreM_le (μ : ℕ → ℤ) (ws n mk : ℕ) : ∀ j, osx2ScoreM μ ws j n mk ≤ j
  | 0 => by simp [osx2ScoreM]
  | j+1 => by
      have := osx2ScoreM_le μ ws n mk j
      have h1 := osx2SubB_le n mk (μ (ws+j)).toNat
      simp only [osx2ScoreM, Finset.sum_range_succ] at this ⊢
      omega

theorem osx2_score_ok (E : SmEnv) (B mk ws m n j : ℕ) (hmk : mk < 2^n) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hnB : 2^n*2+1 ≤ B) (hsB : lim.space ≤ B) (hsp : ws+m ≤ lim.space) (hj : j < m)
    (hpool : (μ (ws+j)).toNat < 2^n ∧ 0 ≤ μ (ws+j) ∧ ((ws+j : ℕ) : ℤ) ∈ r0) (s : SlSt)
    (hs : osx2ScoreInv mk ws m n μ r0 j s) :
    smOk E lim P d B osx2ScorePre s ∧
      (∀ k ≤ n, slRok (smIter E osx2SubBody 14 (smRun E osx2ScorePre s) k).ρ B (v 13) ∧
        slEv (smIter E osx2SubBody 14 (smRun E osx2ScorePre s) k).ρ (v 13) = n) ∧
      (∀ k < n, smOk E lim P d B osx2SubBody (smIter E osx2SubBody 14 (smRun E osx2ScorePre s) k)) ∧
      smOk E lim P d B osx2ScorePost (smIter E osx2SubBody 14 (smRun E osx2ScorePre s) n) := by
  obtain ⟨c1, c2, c3, c4, c5, -⟩ := osx2_score_step E n mk ws m j _ hmk hpool.1 μ r0 rfl s hs
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, hm, hr⟩ := hs
  have s9 : (smRun E [.set 9 (v 1 +' v 5)] s).ρ 9 = ws + j := by
    simp [smRun, Sm.step, slEv, h1, h5]
  have s9' : ∀ y, y ≠ 9 → (smRun E [.set 9 (v 1 +' v 5)] s).ρ y = s.ρ y := by
    intro y hy; simp [smRun, Sm.step, Function.update_apply, hy]
  have hcs := osx2_scan_conds (lim := lim) (P := P) (d := d) E B n mk _ (ws+j) hmk hpool.1 hnB
    (smRun E [.set 9 (v 1 +' v 5)] s) (by rw [s9' 0 (by norm_num), h0]) (by rw [s9' 3 (by norm_num), h3])
    (by rw [s9' 4 (by norm_num), h4]) s9 (by simp [smRun, Sm.step, hm]) (by omega)
    (by simp [smRun, Sm.step, hr]; exact hpool.2.2) (by simp [smRun, Sm.step, hm]; exact hpool.2.1)
  refine ⟨⟨?_, hcs.1⟩, hcs.2.1, hcs.2.2, ?_⟩
  · simp only [Sm.ok, slRok, slEv, h1, h5, and_true, true_and]; omega
  · have := osx2ScoreM_le μ ws n mk j
    simp only [osx2ScorePost, smOk, Sm.ok, slRok, slEv, and_true, true_and]
    rw [c3 6 (by norm_num) (by norm_num), c1, h6]
    have := osx2SubB_le n mk (μ (ws+j)).toNat
    omega

theorem osx2_score_imeets (E : SmEnv) {p B : ℕ} (hB : (B : ℤ) ≤ lim.word) (hp : P[p]? = some osx2Score)
    (mk ws m n : ℕ) (hmk : mk < 2^n) (μ : ℕ → ℤ) (r0 : Set ℤ) (hnB : 2^n*2+1 ≤ B)
    (hsB : lim.space ≤ B) (hsp : ws+m ≤ lim.space)
    (hpool : ∀ j < m, (μ (ws+j)).toNat < 2^n ∧ 0 ≤ μ (ws+j) ∧ ((ws+j : ℕ) : ℤ) ∈ r0)
    (hm : (m : ℤ) ≤ lim.word) (hn : (n : ℤ) ≤ lim.word) :
    IMeets lim P p d [(mk : ℤ), (ws : ℤ), (m : ℤ), (n : ℤ), ((2^n : ℕ) : ℤ)] μ r0 (100*(m+1)*(n+1))
      fun ret μ' r' => ret = ((osx2ScoreM μ ws m n mk : ℕ) : ℤ) ∧ μ' = μ ∧ r0 ⊆ r' := by
  have hit := osx2_score_iter E mk ws m n hmk μ r0 (fun j hj => (hpool j hj).1)
  have hnb : n < 2^n := Nat.lt_two_pow_self
  have h := osxNest_imeets (lim := lim) (P := P) (d := d) (B := B) E hB osx2ScoreP0 osx2ScoreP1
    osx2ScorePre osx2SubBody osx2ScorePost 5 14 (v 2) (v 13) m n [mk, ws, m, n, 2^n] μ r0 hp
    (by simp [osx2ScoreP0, smOk, Sm.ok, slRok]) (by simp [osx2ScorePre, osx2ScanPre, Sm.dest])
    (by simp [osx2ScorePost, Sm.dest]) (by simp [osx2SubBody, Sm.dest]) (by norm_num)
    (by simp [osx2SubBody, Sm.dest]) ?_ ?_ ?_ hm hn
  · refine (by simpa using h : IMeets lim P p d [(mk : ℤ), (ws : ℤ), (m : ℤ), (n : ℤ), ((2^n : ℕ) : ℤ)] μ r0 _ _).mono ?_ ?_
    · simp only [m3cost, smCost, Sm.cost, Expr.cost, Cn.cost, osx2ScoreP0, osx2ScoreP1, osx2ScorePre,
        osx2ScanPre, osx2ScorePost, osx2_sub_cost, Finset.sum_const, Finset.card_range, smul_eq_mul]
      nlinarith [Nat.zero_le (m*n), Nat.zero_le m, Nat.zero_le n]
    · rintro ret μ' r' ⟨h1, h2, h3⟩
      obtain ⟨a0, a1, a2, a3, a4, a5, a6, am, ar⟩ := hit m le_rfl
      unfold osxNestFin at h1 h2 h3
      simp only [osx2ScoreP1, smRun, Sm.step, slEv, Function.update_apply, a6, am, ar, ite_true] at h1 h2 h3
      exact ⟨h1, h2, h3⟩
  · intro j hj
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, am, ar⟩ := hit j hj
    exact ⟨by trivial, by simpa [slEv] using a2⟩
  · intro j hj
    have hinv := hit j hj.le
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, am, ar⟩ := hinv
    refine osx2_score_ok E B mk ws m n j hmk μ r0 hnB hsB hsp hj (hpool j hj) _ ⟨a0, a1, a2, a3, a4, a5, a6, am, ar⟩
  · simp [osx2ScoreP1, smOk, Sm.ok, slRok]

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX2DropIter` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X2: the leaf `drop`: the outer loop invariant
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ} (E : SmEnv)

theorem osx2_drop_post_run (t : SlSt) :
    smRun E osx2DropPost t =
      ⟨Function.update (Function.update t.ρ 17 (if t.ρ 6 = 1 then 0 else t.ρ 17)) 8
          (t.ρ 8 + (1 - (if t.ρ 6 = 1 then 0 else t.ρ 17))),
        Function.update t.μ ((t.ρ 5 + t.ρ 8 : ℕ)) ((t.ρ 20 : ℕ) : ℤ),
        insert (((t.ρ 5 + t.ρ 8 : ℕ)) : ℤ) t.r⟩ := by
  by_cases hf : t.ρ 6 = 1
  · simp [smRun, osx2DropPost, Sm.step, slEv, Cn.b, hf, Function.update_apply]
  · simp [smRun, osx2DropPost, Sm.step, slEv, Cn.b, hf, Function.update_apply]

theorem osx2_drop_step (n mk src m dst flag j : ℕ) (hmk : mk < 2^n) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hd : src = dst ∨ src+m ≤ dst) (hj : j < m) (hx : (μ (src+j)).toNat < 2^n) (s : SlSt)
    (hs : osx2DropInv mk src m n dst flag μ r0 j s) :
    osx2DropInv mk src m n dst flag μ r0 (j+1)
      { osxNestStp E osx2DropPre osx2SubBody osx2DropPost 14 n s with
        ρ := Function.update (osxNestStp E osx2DropPre osx2SubBody osx2DropPost 14 n s).ρ 7 (j+1) } := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, hm, hr0, hrc⟩ := hs
  have hld : (s.μ (src+j)).toNat = (μ (src+j)).toNat := by
    rw [hm, osx2DropSt_read μ src dst mk n flag m hd j hj.le j le_rfl hj]
  obtain ⟨c1, c2, c3, c4, c5⟩ := osx2_drop_scan E n mk src m j _ hmk hx s h0 h1 h3 h4 h7
    (by rw [hld])
  set t := smIter E osx2SubBody 14 (smRun E osx2DropPre s) n with ht
  have hp : osxNestStp E osx2DropPre osx2SubBody osx2DropPost 14 n s = smRun E osx2DropPost t := rfl
  rw [hp, osx2_drop_post_run]
  have t0 := c3 0 (by norm_num) (by norm_num)
  have t1 := c3 1 (by norm_num) (by norm_num)
  have t2 := c3 2 (by norm_num) (by norm_num)
  have t3 := c3 3 (by norm_num) (by norm_num)
  have t4 := c3 4 (by norm_num) (by norm_num)
  have t5 := c3 5 (by norm_num) (by norm_num)
  have t6 := c3 6 (by norm_num) (by norm_num)
  have t8 := c3 8 (by norm_num) (by norm_num)
  have t7 := c3 7 (by norm_num) (by norm_num)
  simp only [osx2DropInv, Function.update_apply]
  rw [t6, t5, t8, c2, c4, c5, h6, h5, h8, hm]
  refine ⟨by simp [t0, h0], by simp [t1, h1], by simp [t2, h2], by simp [t3, h3], by simp [t4, h4],
    by simp [t5, h5], by simp [t6, h6], by simp, ?_, ?_, ?_, ?_⟩
  · simp [osx2DropSt, hld, c1]
    split_ifs <;> simp_all
  · simp only [osx2DropSt]
    rw [← hm, hld]
  · intro y hy
    exact Set.mem_insert_of_mem _ (hr0 hy)
  · intro i hi
    by_cases hij : i < j
    · exact Set.mem_insert_of_mem _ (hrc i hij)
    · have : i = j := by omega
      subst this
      simp
theorem osx2_drop_post_ok (B : ℕ) (t : SlSt) (h17 : t.ρ 17 ≤ 1) (hB1 : 1 ≤ B)
    (ha : t.ρ 5 + t.ρ 8 ≤ B) (hsp : t.ρ 5 + t.ρ 8 < lim.space) (hc : t.ρ 8 + 1 ≤ B) :
    smOk E lim P d B osx2DropPost t := by
  by_cases hf : t.ρ 6 = 1
  · simp [smOk, osx2DropPost, Sm.ok, Sm.step, slRok, slEv, Cn.ok, Cn.b, hf, Function.update_apply, ha, hsp, hc, hB1]
  · simp [smOk, osx2DropPost, Sm.ok, Sm.step, slRok, slEv, Cn.ok, Cn.b, hf, Function.update_apply, ha, hsp, hc, hB1, h17]
    omega

theorem osx2_drop_iter (mk src m n dst flag : ℕ) (hmk : mk < 2^n) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hd : src = dst ∨ src+m ≤ dst) (hpool : ∀ j < m, (μ (src+j)).toNat < 2^n) :
    ∀ j ≤ m, osx2DropInv mk src m n dst flag μ r0 j
      (nikIter (osxNestStp E osx2DropPre osx2SubBody osx2DropPost 14 n) 7
        (smRun E osx2DropP0 (m3init [mk, src, m, n, 2^n, dst, flag] μ r0)) j) := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [osx2DropInv, nikIter, osx2DropP0, smRun, Sm.step, m3init, slEv, osx2DropSt,
      Function.update_apply]
  | succ j ih =>
    intro hj
    have hinv := ih (by omega)
    simp only [nikIter]
    generalize nikIter (osxNestStp E osx2DropPre osx2SubBody osx2DropPost 14 n) 7
      (smRun E osx2DropP0 (m3init [mk, src, m, n, 2^n, dst, flag] μ r0)) j = s at *
    exact osx2_drop_step E n mk src m dst flag j hmk μ r0 hd (by omega) (hpool j (by omega)) s hinv

theorem osx2_drop_ok (E : SmEnv) (B mk src m n dst flag j : ℕ) (hmk : mk < 2^n) (μ : ℕ → ℤ)
    (r0 : Set ℤ) (hnB : 2^n*2+1 ≤ B) (hsB : lim.space ≤ B) (hsp : src+m ≤ lim.space)
    (hdsp : dst+m ≤ lim.space) (hd : src = dst ∨ src+m ≤ dst) (hj : j < m)
    (hpool : (μ (src+j)).toNat < 2^n ∧ 0 ≤ μ (src+j) ∧ ((src+j : ℕ) : ℤ) ∈ r0) (s : SlSt)
    (hs : osx2DropInv mk src m n dst flag μ r0 j s) :
    smOk E lim P d B osx2DropPre s ∧
      (∀ k ≤ n, slRok (smIter E osx2SubBody 14 (smRun E osx2DropPre s) k).ρ B (v 13) ∧
        slEv (smIter E osx2SubBody 14 (smRun E osx2DropPre s) k).ρ (v 13) = n) ∧
      (∀ k < n, smOk E lim P d B osx2SubBody (smIter E osx2SubBody 14 (smRun E osx2DropPre s) k)) ∧
      smOk E lim P d B osx2DropPost (smIter E osx2SubBody 14 (smRun E osx2DropPre s) n) := by
  have hs' := hs
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, hm, hr0, hrc⟩ := hs'
  have hld : (s.μ (src+j)).toNat = (μ (src+j)).toNat := by
    rw [hm, osx2DropSt_read μ src dst mk n flag m hd j hj.le j le_rfl hj]
  have hld0 : s.μ (src+j) = μ (src+j) := by
    rw [hm, osx2DropSt_read μ src dst mk n flag m hd j hj.le j le_rfl hj]
  obtain ⟨c1, c2, c3, c4, c5⟩ := osx2_drop_scan E n mk src m j _ hmk hpool.1 s h0 h1 h3 h4 h7 hld
  have e9 : smRun E osx2DropPre s = smRun E osx2ScanPre (smRun E [.set 9 (v 1 +' v 7)] s) := rfl
  have s9 : (smRun E [.set 9 (v 1 +' v 7)] s).ρ 9 = src + j := by
    simp [smRun, Sm.step, slEv, h1, h7]
  have s9' : ∀ y, y ≠ 9 → (smRun E [.set 9 (v 1 +' v 7)] s).ρ y = s.ρ y := by
    intro y hy; simp [smRun, Sm.step, Function.update_apply, hy]
  have hcs := osx2_scan_conds (lim := lim) (P := P) (d := d) E B n mk _ (src+j) hmk hpool.1 hnB
    (smRun E [.set 9 (v 1 +' v 7)] s) (by rw [s9' 0 (by norm_num), h0])
    (by rw [s9' 3 (by norm_num), h3]) (by rw [s9' 4 (by norm_num), h4]) s9
    (by simp [smRun, Sm.step, hld]) (by omega)
    (by simp [smRun, Sm.step]; exact hr0 hpool.2.2) (by simp [smRun, Sm.step, hld0]; exact hpool.2.1)
  have hcnt := osx2DropSt_le μ src dst mk n flag j
  have hnb : n < 2^n := Nat.lt_two_pow_self
  have hsb := osx2SubB_le n mk (μ (src+j)).toNat
  refine ⟨⟨?_, hcs.1⟩, hcs.2.1, hcs.2.2, ?_⟩
  · simp only [Sm.ok, slRok, slEv, h1, h7, and_true, true_and]; omega
  · have t5 := c3 5 (by norm_num) (by norm_num)
    have t6 := c3 6 (by norm_num) (by norm_num)
    have t8 := c3 8 (by norm_num) (by norm_num)
    refine osx2_drop_post_ok E B _ ?_ (by omega) ?_ ?_ ?_
    · rw [c1]; exact osx2SubB_le _ _ _
    · rw [t5, t8, h5, h8]; omega
    · rw [t5, t8, h5, h8]; omega
    · rw [t8, h8]; omega

theorem osx2_drop_imeets (E : SmEnv) {p B : ℕ} (hB : (B : ℤ) ≤ lim.word)
    (hp : P[p]? = some osx2Drop) (mk src m n dst flag : ℕ) (hmk : mk < 2^n) (μ : ℕ → ℤ)
    (r0 : Set ℤ) (hnB : 2^n*2+1 ≤ B) (hsB : lim.space ≤ B) (hsp : src+m ≤ lim.space)
    (hdsp : dst+m ≤ lim.space) (hd : src = dst ∨ src+m ≤ dst)
    (hpool : ∀ j < m, (μ (src+j)).toNat < 2^n ∧ 0 ≤ μ (src+j) ∧ ((src+j : ℕ) : ℤ) ∈ r0)
    (hm : (m : ℤ) ≤ lim.word) (hn : (n : ℤ) ≤ lim.word) :
    IMeets lim P p d [(mk : ℤ), (src : ℤ), (m : ℤ), (n : ℤ), ((2^n : ℕ) : ℤ), (dst : ℤ), (flag : ℤ)]
      μ r0 (100*(m+1)*(n+1))
      fun ret μ' r' => ret = (((osx2DropSt μ src dst mk n flag m).2 : ℕ) : ℤ) ∧
        μ' = (osx2DropSt μ src dst mk n flag m).1 ∧ r0 ⊆ r' ∧
        (flag = 1 → m3cells dst m ⊆ r') := by
  have hit := osx2_drop_iter E mk src m n dst flag hmk μ r0 hd (fun j hj => (hpool j hj).1)
  have hnb : n < 2^n := Nat.lt_two_pow_self
  have h := osxNest_imeets (lim := lim) (P := P) (d := d) (B := B) E hB osx2DropP0 osx2DropP1
    osx2DropPre osx2SubBody osx2DropPost 7 14 (v 2) (v 13) m n [mk, src, m, n, 2^n, dst, flag] μ r0 hp
    (by simp [osx2DropP0, smOk, Sm.ok, slRok]) (by simp [osx2DropPre, osx2ScanPre, Sm.dest])
    (by simp [osx2DropPost, Sm.dest]) (by simp [osx2SubBody, Sm.dest]) (by norm_num)
    (by simp [osx2SubBody, Sm.dest]) ?_ ?_ ?_ hm hn
  · refine (by simpa using h : IMeets lim P p d [(mk : ℤ), (src : ℤ), (m : ℤ), (n : ℤ), ((2^n : ℕ) : ℤ),
      (dst : ℤ), (flag : ℤ)] μ r0 _ _).mono ?_ ?_
    · simp only [m3cost, smCost, Sm.cost, Expr.cost, Cn.cost, osx2DropP0, osx2DropP1, osx2DropPre,
        osx2ScanPre, osx2DropPost, osx2_sub_cost, Finset.sum_const, Finset.card_range, smul_eq_mul]
      nlinarith [Nat.zero_le (m*n), Nat.zero_le m, Nat.zero_le n]
    · rintro ret μ' r' ⟨h1, h2, h3⟩
      obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, am, ar, arc⟩ := hit m le_rfl
      have h3' := h3
      unfold osxNestFin at h1 h2 h3
      simp only [osx2DropP1, smRun, Sm.step, slEv, Function.update_apply, a8, am, ite_true] at h1 h2 h3
      refine ⟨h1, h2, ar.trans h3, fun hf z hz => h3 ?_⟩
      obtain ⟨hz1, hz2⟩ := hz
      obtain ⟨i, hi, rfl⟩ : ∃ i : ℕ, i < m ∧ z = ((dst + i : ℕ) : ℤ) := ⟨(z - dst).toNat, by omega, by omega⟩
      have := arc i hi
      have e : (osx2DropSt μ src dst mk n flag i).2 = i := by
        rw [hf]; exact osx2DropSt_flag _ _ _ _ _ _
      rwa [e] at this
  · intro j hj
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, am, ar, arc⟩ := hit j hj
    exact ⟨by trivial, by simpa [slEv] using a2⟩
  · intro j hj
    have hinv := hit j hj.le
    exact osx2_drop_ok E B mk src m n dst flag j hmk μ r0 hnB hsB hsp hdsp hd hj (hpool j hj) _ hinv
  · simp [osx2DropP1, smOk, Sm.ok, slRok]

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX2Env` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X2: the library environment and the call adapters

Library at `b`: `b` main (`sgreedy`), `b+1` pow2, `b+2` score, `b+3` best, `b+4` drop.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The first-maximum scan: the (index, score) after `j` candidates. -/
def osx2BSt (f : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | j+1 => if (osx2BSt f j).2 < f j then (j, f j) else osx2BSt f j

/-- The scores of the candidates at `ca`. -/
def osx2BF (μ : ℕ → ℤ) (ca ws m n : ℕ) (j : ℕ) : ℕ := osx2ScoreM μ ws m n (μ (ca+j)).toNat

def osx2E (b : ℕ) : SmEnv where
  O p vals μ := if p = b+1 then 2^(vals.getD 0 0)
    else if p = b+2 then osx2ScoreM μ (vals.getD 1 0) (vals.getD 2 0) (vals.getD 3 0) (vals.getD 0 0)
    else if p = b+3 then
      (osx2BSt (osx2BF μ (vals.getD 0 0) (vals.getD 2 0) (vals.getD 3 0) (vals.getD 4 0)) (vals.getD 1 0)).1
    else (osx2DropSt μ (vals.getD 1 0) (vals.getD 5 0) (vals.getD 0 0) (vals.getD 3 0)
      (vals.getD 6 0) (vals.getD 2 0)).2
  Mf p vals μ := if p = b+4 then (osx2DropSt μ (vals.getD 1 0) (vals.getD 5 0) (vals.getD 0 0)
      (vals.getD 3 0) (vals.getD 6 0) (vals.getD 2 0)).1 else μ
  Rf p vals r := if p = b+4 ∧ vals.getD 6 0 = 1 then r ∪ m3cells (vals.getD 5 0) (vals.getD 2 0) else r
  Tc p vals := if p = b+1 then 13*vals.getD 0 0+14
    else if p = b+2 ∨ p = b+4 then 100*(vals.getD 2 0+1)*(vals.getD 3 0+1)
    else 300*(vals.getD 1 0+1)*(vals.getD 3 0+1)*(vals.getD 4 0+1)

section

variable {lim : Limits} {P : Program} {d : ℕ} {b B : ℕ}

theorem osx2_ad_pow (hB : (B : ℤ) ≤ lim.word) (hp : P[b+1]? = some h2q3osx1Pow) (n : ℕ)
    (hnB : 2^n ≤ B) (μ : ℕ → ℤ) (r r0 : Set ℤ) (hr : r ⊆ r0) (hn : (n : ℤ) ≤ lim.word) :
    IMeets lim P (b+1) d [(n : ℤ)] μ r0 ((osx2E b).Tc (b+1) [n])
      fun ret μ' r' => ret = (((osx2E b).O (b+1) [n] μ : ℕ) : ℤ) ∧
        μ' = (osx2E b).Mf (b+1) [n] μ ∧ (osx2E b).Rf (b+1) [n] r ⊆ r' := by
  refine (h2q3osx1_pow_imeets (osx2E b) hB hp n hnB μ r0 hn).mono (by simp [osx2E]) ?_
  rintro ret μ' r' ⟨h1, h2, h3⟩
  refine ⟨by simpa [osx2E] using h1, by simpa [osx2E] using h2, ?_⟩
  simpa [osx2E] using hr.trans h3

theorem osx2_ad_score (hB : (B : ℤ) ≤ lim.word) (hp : P[b+2]? = some osx2Score) (mk ws m n : ℕ)
    (hmk : mk < 2^n) (μ : ℕ → ℤ) (r r0 : Set ℤ) (hr : r ⊆ r0) (hnB : 2^n*2+1 ≤ B)
    (hsB : lim.space ≤ B) (hsp : ws+m ≤ lim.space)
    (hpool : ∀ j < m, (μ (ws+j)).toNat < 2^n ∧ 0 ≤ μ (ws+j) ∧ ((ws+j : ℕ) : ℤ) ∈ r)
    (hm : (m : ℤ) ≤ lim.word) (hn : (n : ℤ) ≤ lim.word) :
    IMeets lim P (b+2) d [(mk : ℤ), (ws : ℤ), (m : ℤ), (n : ℤ), ((2^n : ℕ) : ℤ)] μ r0
      ((osx2E b).Tc (b+2) [mk, ws, m, n, 2^n])
      fun ret μ' r' => ret = (((osx2E b).O (b+2) [mk, ws, m, n, 2^n] μ : ℕ) : ℤ) ∧
        μ' = (osx2E b).Mf (b+2) [mk, ws, m, n, 2^n] μ ∧
        (osx2E b).Rf (b+2) [mk, ws, m, n, 2^n] r ⊆ r' := by
  refine (osx2_score_imeets (lim := lim) (P := P) (d := d) (osx2E b) hB hp mk ws m n hmk μ r0 hnB hsB hsp
    (fun j hj => ⟨(hpool j hj).1, (hpool j hj).2.1, hr (hpool j hj).2.2⟩) hm hn).mono
    (by simp [osx2E]) ?_
  rintro ret μ' r' ⟨h1, h2, h3⟩
  refine ⟨by simpa [osx2E] using h1, by simpa [osx2E] using h2, ?_⟩
  simpa [osx2E] using hr.trans h3

theorem osx2_ad_drop (hB : (B : ℤ) ≤ lim.word) (hp : P[b+4]? = some osx2Drop)
    (mk src m n dst flag : ℕ) (hmk : mk < 2^n) (μ : ℕ → ℤ) (r r0 : Set ℤ) (hr : r ⊆ r0)
    (hnB : 2^n*2+1 ≤ B) (hsB : lim.space ≤ B) (hsp : src+m ≤ lim.space) (hdsp : dst+m ≤ lim.space)
    (hd : src = dst ∨ src+m ≤ dst)
    (hpool : ∀ j < m, (μ (src+j)).toNat < 2^n ∧ 0 ≤ μ (src+j) ∧ ((src+j : ℕ) : ℤ) ∈ r)
    (hm : (m : ℤ) ≤ lim.word) (hn : (n : ℤ) ≤ lim.word) :
    IMeets lim P (b+4) d [(mk : ℤ), (src : ℤ), (m : ℤ), (n : ℤ), ((2^n : ℕ) : ℤ), (dst : ℤ), (flag : ℤ)]
      μ r0 ((osx2E b).Tc (b+4) [mk, src, m, n, 2^n, dst, flag])
      fun ret μ' r' => ret = (((osx2E b).O (b+4) [mk, src, m, n, 2^n, dst, flag] μ : ℕ) : ℤ) ∧
        μ' = (osx2E b).Mf (b+4) [mk, src, m, n, 2^n, dst, flag] μ ∧
        (osx2E b).Rf (b+4) [mk, src, m, n, 2^n, dst, flag] r ⊆ r' := by
  refine (osx2_drop_imeets (lim := lim) (P := P) (d := d) (osx2E b) hB hp mk src m n dst flag hmk μ r0
    hnB hsB hsp hdsp hd (fun j hj => ⟨(hpool j hj).1, (hpool j hj).2.1, hr (hpool j hj).2.2⟩) hm hn).mono
    (by simp [osx2E]) ?_
  rintro ret μ' r' ⟨h1, h2, h3, h4⟩
  refine ⟨by simpa [osx2E] using h1, by simpa [osx2E] using h2, ?_⟩
  by_cases hf : flag = 1
  · simp only [osx2E, hf, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.getD_some, and_self, ite_true]
    exact Set.union_subset (hr.trans h3) (h4 hf)
  · simp [osx2E, hf]
    exact hr.trans h3

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX2Best` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X2: the procedure `best(ca, nc, ws, m, n, P2)`: the first candidate of maximal score

Locals `0 ca, 1 nc, 2 ws, 3 m, 4 n, 5 P2, 6 i, 7 mk, 8 sc, 9 bests, 10 idx`; calls `score` at `b+2`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def osx2BestPre : List Sm := [.set 9 (k 0), .set 10 (k 0)]
def osx2BestBody (b : ℕ) : List Sm :=
  [.ld 7 (v 0 +' v 6), .call (b+2) [v 7, v 2, v 3, v 4, v 5] 8,
   .cset (.lt (v 9) (v 8)) 10 (v 6), .cset (.lt (v 9) (v 8)) 9 (v 8)]
def osx2BestPost : List Sm := [.set 0 (v 10)]

def osx2Best (b : ℕ) : Stmt :=
  smStmt osx2BestPre ;; (Stmt.for 6 (v 1) (smStmt (osx2BestBody b)) ;; smStmt osx2BestPost)

section

variable {lim : Limits} {P : Program} {d : ℕ} {b B : ℕ}

def osx2BestInv (ca nc ws m n : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (j : ℕ) (s : SlSt) : Prop :=
  s.ρ 0 = ca ∧ s.ρ 1 = nc ∧ s.ρ 2 = ws ∧ s.ρ 3 = m ∧ s.ρ 4 = n ∧ s.ρ 5 = 2^n ∧ s.ρ 6 = j ∧
    s.ρ 9 = (osx2BSt (osx2BF μ ca ws m n) j).2 ∧ s.ρ 10 = (osx2BSt (osx2BF μ ca ws m n) j).1 ∧
    s.μ = μ ∧ s.r = r0

theorem osx2_best_step_score (s : SlSt) :
    Sm.step (osx2E b) (.call (b+2) [v 7, v 2, v 3, v 4, v 5] 8) s =
      ⟨Function.update s.ρ 8 (osx2ScoreM s.μ (s.ρ 2) (s.ρ 3) (s.ρ 4) (s.ρ 7)), s.μ, s.r⟩ := by
  simp [Sm.step, slEv, osx2E]

theorem osx2_best_step_c10 (s : SlSt) :
    Sm.step (osx2E b) (.cset (.lt (v 9) (v 8)) 10 (v 6)) s =
      ⟨if s.ρ 9 < s.ρ 8 then Function.update s.ρ 10 (s.ρ 6) else s.ρ, s.μ, s.r⟩ := by
  by_cases h : s.ρ 9 < s.ρ 8 <;> simp [Sm.step, slEv, Cn.b, h]

theorem osx2_best_step_c9 (s : SlSt) :
    Sm.step (osx2E b) (.cset (.lt (v 9) (v 8)) 9 (v 8)) s =
      ⟨if s.ρ 9 < s.ρ 8 then Function.update s.ρ 9 (s.ρ 8) else s.ρ, s.μ, s.r⟩ := by
  by_cases h : s.ρ 9 < s.ρ 8 <;> simp [Sm.step, slEv, Cn.b, h]

theorem osx2_best_step_ld (s : SlSt) :
    Sm.step (osx2E b) (.ld 7 (v 0 +' v 6)) s =
      ⟨Function.update s.ρ 7 (s.μ (s.ρ 0 + s.ρ 6)).toNat, s.μ, s.r⟩ := by
  simp [Sm.step, slEv]

theorem osx2_best_run (s : SlSt) :
    smRun (osx2E b) (osx2BestBody b) s =
      ⟨fun x => if s.ρ 9 < osx2ScoreM s.μ (s.ρ 2) (s.ρ 3) (s.ρ 4) (s.μ (s.ρ 0 + s.ρ 6)).toNat then
          (if x = 9 then osx2ScoreM s.μ (s.ρ 2) (s.ρ 3) (s.ρ 4) (s.μ (s.ρ 0 + s.ρ 6)).toNat
            else if x = 10 then s.ρ 6 else if x = 8 then
              osx2ScoreM s.μ (s.ρ 2) (s.ρ 3) (s.ρ 4) (s.μ (s.ρ 0 + s.ρ 6)).toNat
            else if x = 7 then (s.μ (s.ρ 0 + s.ρ 6)).toNat else s.ρ x)
        else (if x = 8 then osx2ScoreM s.μ (s.ρ 2) (s.ρ 3) (s.ρ 4) (s.μ (s.ρ 0 + s.ρ 6)).toNat
          else if x = 7 then (s.μ (s.ρ 0 + s.ρ 6)).toNat else s.ρ x), s.μ, s.r⟩ := by
  simp only [smRun, osx2BestBody]
  rw [osx2_best_step_ld, osx2_best_step_score, osx2_best_step_c10, osx2_best_step_c9]
  simp only []
  congr 1
  funext x
  by_cases hc : s.ρ 9 < osx2ScoreM s.μ (s.ρ 2) (s.ρ 3) (s.ρ 4) (s.μ (s.ρ 0 + s.ρ 6)).toNat
  · simp [hc, Function.update_apply]
  · simp [hc, Function.update_apply]

theorem osx2_best_inv_succ (ca nc ws m n j : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (s : SlSt)
    (hs : osx2BestInv ca nc ws m n μ r0 j s) :
    osx2BestInv ca nc ws m n μ r0 (j+1)
      { smRun (osx2E b) (osx2BestBody b) s with
        ρ := Function.update (smRun (osx2E b) (osx2BestBody b) s).ρ 6 (j+1) } := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h9, h10, hm, hr⟩ := hs
  rw [osx2_best_run]
  simp only [osx2BestInv, osx2BSt, osx2BF, h0, h1, h2, h3, h4, h5, h6, h9, h10, hm, hr,
    Function.update_apply]
  refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, ?_, ?_, trivial, trivial⟩
  · by_cases hc : (osx2BSt (osx2BF μ ca ws m n) j).2 < osx2ScoreM μ ws m n (μ (ca+j)).toNat <;>
      simp [hc]
  · by_cases hc : (osx2BSt (osx2BF μ ca ws m n) j).2 < osx2ScoreM μ ws m n (μ (ca+j)).toNat <;>
      simp [hc]

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX2BestRun` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X2: `best` as an `IMeets`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ} {b B : ℕ}

theorem osx2_best_iter (ca nc ws m n : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) :
    ∀ j ≤ nc, osx2BestInv ca nc ws m n μ r0 j
      (smIter (osx2E b) (osx2BestBody b) 6
        (smRun (osx2E b) osx2BestPre (m3init [ca, nc, ws, m, n, 2^n] μ r0)) j) := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [osx2BestInv, smIter, osx2BestPre, smRun, Sm.step, m3init, slEv, osx2BSt, Function.update_apply]
  | succ j ih =>
    intro hj
    have := osx2_best_inv_succ (b := b) ca nc ws m n j μ r0 _ (ih (by omega))
    simpa only [smIter] using this

theorem osx2_ok_score (s : SlSt) (hB : (B : ℤ) ≤ lim.word) (hdep : d < lim.depth)
    (hp : P[b+2]? = some osx2Score) (h5 : s.ρ 5 = 2^(s.ρ 4)) (hmk : s.ρ 7 < 2^(s.ρ 4))
    (hnB : 2^(s.ρ 4)*2+1 ≤ B) (hsB : lim.space ≤ B) (hsp : s.ρ 2 + s.ρ 3 ≤ lim.space)
    (hpool : ∀ j < s.ρ 3, (s.μ (s.ρ 2+j)).toNat < 2^(s.ρ 4) ∧ 0 ≤ s.μ (s.ρ 2+j) ∧
      ((s.ρ 2+j : ℕ) : ℤ) ∈ s.r)
    (hm : ((s.ρ 3 : ℕ) : ℤ) ≤ lim.word) (hn : ((s.ρ 4 : ℕ) : ℤ) ≤ lim.word) :
    Sm.ok (osx2E b) lim P d B (.call (b+2) [v 7, v 2, v 3, v 4, v 5] 8) s := by
  refine ⟨by simp [slRok], hdep, by simp [osx2E], fun r0 hr0 => ?_⟩
  have := osx2_ad_score (d := d+1) hB hp (s.ρ 7) (s.ρ 2) (s.ρ 3) (s.ρ 4) hmk s.μ s.r r0 hr0 hnB hsB
    hsp hpool hm hn
  simpa only [List.map_cons, List.map_nil, slEv, h5] using this

theorem osx2_best_ok (ca nc ws m n j : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (hB : (B : ℤ) ≤ lim.word)
    (hdep : d < lim.depth) (hp : P[b+2]? = some osx2Score) (hnB : 2^n*2+1 ≤ B) (hsB : lim.space ≤ B)
    (hsp : ws+m ≤ lim.space) (hcsp : ca+nc ≤ lim.space) (hj : j < nc)
    (hca : ((μ (ca+j)).toNat < 2^n ∧ 0 ≤ μ (ca+j) ∧ ((ca+j : ℕ) : ℤ) ∈ r0))
    (hpool : ∀ i < m, (μ (ws+i)).toNat < 2^n ∧ 0 ≤ μ (ws+i) ∧ ((ws+i : ℕ) : ℤ) ∈ r0)
    (hm : (m : ℤ) ≤ lim.word) (hn : (n : ℤ) ≤ lim.word) (s : SlSt)
    (hs : osx2BestInv ca nc ws m n μ r0 j s) :
    smOk (osx2E b) lim P d B (osx2BestBody b) s := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h9, h10, hm', hr⟩ := hs
  have hld : Sm.step (osx2E b) (.ld 7 (v 0 +' v 6)) s =
      ⟨Function.update s.ρ 7 (μ (ca+j)).toNat, s.μ, s.r⟩ := by
    simp [Sm.step, slEv, h0, h6, hm']
  refine ⟨?_, ?_, ?_, ?_, trivial⟩
  · simp only [Sm.ok, slRok, slEv, h0, h6, true_and, and_true, hm', hr]
    refine ⟨by omega, by omega, hca.2.2, hca.2.1⟩
  · rw [hld]
    have := osx2_ok_score (b := b) (lim := lim) (P := P) (d := d) (B := B)
      ⟨Function.update s.ρ 7 (μ (ca+j)).toNat, s.μ, s.r⟩ hB hdep hp
      (by simp [Function.update_apply, h5, h4]) (by simpa [Function.update_apply, h4] using hca.1)
      (by simpa [h4] using hnB) hsB (by simpa [h2, h3] using hsp)
      (by simpa [h2, h3, h4, hm', hr] using hpool) (by simpa [h3] using hm) (by simpa [h4] using hn)
    exact this
  · simp [Sm.ok, Cn.ok, slRok, Sm.step, hld, osx2_best_step_score]
  · simp [Sm.ok, Cn.ok, slRok, Sm.step, hld, osx2_best_step_score, Cn.b]

theorem osx2_best_cost (ca nc ws m n j : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (s : SlSt)
    (hs : osx2BestInv ca nc ws m n μ r0 j s) :
    smCost (osx2E b) (osx2BestBody b) s = 100*(m+1)*(n+1) + 24 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h9, h10, hm', hr⟩ := hs
  have hld := osx2_best_step_ld (b := b) s
  have hTc : ∀ vals : List ℕ, (osx2E b).Tc (b+2) vals = 100*(vals.getD 2 0+1)*(vals.getD 3 0+1) := by
    intro vals; simp [osx2E]
  simp only [smCost, Sm.cost, osx2BestBody, hld, hTc, Expr.cost, Cn.cost, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  simp [slEv, Function.update_apply, h2, h3, h4, h5]
  ring

theorem osx2_best_imeets (hB : (B : ℤ) ≤ lim.word) {p : ℕ} (hp : P[p]? = some (osx2Best b))
    (hp2 : P[b+2]? = some osx2Score) (hdep : d < lim.depth) (ca nc ws m n : ℕ) (μ : ℕ → ℤ)
    (r0 : Set ℤ) (hnB : 2^n*2+1 ≤ B) (hsB : lim.space ≤ B) (hsp : ws+m ≤ lim.space)
    (hcsp : ca+nc ≤ lim.space)
    (hca : ∀ j < nc, (μ (ca+j)).toNat < 2^n ∧ 0 ≤ μ (ca+j) ∧ ((ca+j : ℕ) : ℤ) ∈ r0)
    (hpool : ∀ i < m, (μ (ws+i)).toNat < 2^n ∧ 0 ≤ μ (ws+i) ∧ ((ws+i : ℕ) : ℤ) ∈ r0)
    (hm : (m : ℤ) ≤ lim.word) (hn : (n : ℤ) ≤ lim.word) (hnc : (nc : ℤ) ≤ lim.word) :
    IMeets lim P p d [(ca : ℤ), (nc : ℤ), (ws : ℤ), (m : ℤ), (n : ℤ), ((2^n : ℕ) : ℤ)] μ r0
      (300*(nc+1)*(m+1)*(n+1))
      fun ret μ' r' => ret = (((osx2BSt (osx2BF μ ca ws m n) nc).1 : ℕ) : ℤ) ∧ μ' = μ ∧ r0 ⊆ r' := by
  have hit := osx2_best_iter (b := b) ca nc ws m n μ r0
  have h := m3proc3_imeets (lim := lim) (P := P) (d := d) (osx2E b) hB osx2BestPre osx2BestPost
    (osx2BestBody b) 6 (v 1) nc [ca, nc, ws, m, n, 2^n] μ r0 hp
    (by simp [osx2BestPre, smOk, Sm.ok, slRok]) (by simp [osx2BestBody, Sm.dest]) ?_ ?_ ?_ hnc
  · refine (by simpa using h : IMeets lim P p d [(ca : ℤ), (nc : ℤ), (ws : ℤ), (m : ℤ), (n : ℤ),
      ((2^n : ℕ) : ℤ)] μ r0 _ _).mono ?_ ?_
    · unfold m3cost
      have hc : ∀ j ≤ nc, smCost (osx2E b) (osx2BestBody b)
          (smIter (osx2E b) (osx2BestBody b) 6
            (smRun (osx2E b) osx2BestPre (m3init [ca, nc, ws, m, n, 2^n] μ r0)) j) =
          100*(m+1)*(n+1) + 24 := fun j hj => osx2_best_cost ca nc ws m n j μ r0 _ (hit j hj)
      rw [Finset.sum_congr rfl (fun j hj => by rw [hc j (by simp at hj; omega)])]
      simp only [smCost, Sm.cost, Expr.cost, Cn.cost, osx2BestPre, osx2BestPost, Finset.sum_const,
        Finset.card_range, smul_eq_mul]
      nlinarith [Nat.zero_le (nc*m*n), Nat.zero_le (nc*m), Nat.zero_le (nc*n), Nat.zero_le m,
        Nat.zero_le n, Nat.zero_le nc, Nat.zero_le (m*n), Nat.zero_le (nc*m*n)]
    · rintro ret μ' r' ⟨h1, h2, h3⟩
      obtain ⟨a0, a1, a2, a3, a4, a5, a6, a9, a10, am, ar⟩ := hit nc le_rfl
      unfold m3fin at h1 h2 h3
      simp only [osx2BestPost, smRun, Sm.step, slEv, Function.update_apply, a10, am, ar, ite_true]
        at h1 h2 h3
      exact ⟨h1, h2, h3⟩
  · intro j hj
    obtain ⟨a0, a1, -⟩ := hit j hj
    exact ⟨by trivial, a1⟩
  · intro j hj
    exact osx2_best_ok ca nc ws m n j μ r0 hB hdep hp2 hnB hsB hsp hcsp hj (hca j hj) hpool hm hn _
      (hit j hj.le)
  · simp [osx2BestPost, smOk, Sm.ok, slRok]

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX2Model` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X2: the list models of the memory operations

`osx2Keep` is what `drop` keeps; `osx2DropSt` is the memory and count after `j` elements.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The elements `drop` keeps. -/
def osx2Keep (n mk flag : ℕ) (l : List ℕ) : List ℕ :=
  l.filter fun x => decide (flag = 1 ∨ osx2SubB n mk x = 0)

/-- The coverage of the pool `l` by the mask `mk`. -/
def osx2Sc (n mk : ℕ) (l : List ℕ) : ℕ := (l.map (osx2SubB n mk)).sum

theorem osx2Keep_snoc (n mk flag : ℕ) (l : List ℕ) (x : ℕ) :
    osx2Keep n mk flag (l ++ [x]) = osx2Keep n mk flag l ++
      (if flag = 1 ∨ osx2SubB n mk x = 0 then [x] else []) := by
  by_cases h : flag = 1 ∨ osx2SubB n mk x = 0 <;> simp [osx2Keep, List.filter_append, h]

theorem osx2DropSt_content (μ : ℕ → ℤ) (src dst mk n flag m : ℕ) (hd : src = dst ∨ src+m ≤ dst)
    (L : List ℕ) (hL : ∀ i (h : i < L.length), μ (src+i) = (L[i] : ℤ)) (hm : m = L.length) :
    ∀ j ≤ m, (osx2DropSt μ src dst mk n flag j).2 = (osx2Keep n mk flag (L.take j)).length ∧
      (∀ i (h : i < (osx2Keep n mk flag (L.take j)).length),
        (osx2DropSt μ src dst mk n flag j).1 (dst+i) = ((osx2Keep n mk flag (L.take j))[i] : ℤ)) ∧
      (∀ y, (y < dst ∨ dst+m ≤ y) → (osx2DropSt μ src dst mk n flag j).1 y = μ y) := by
  intro j
  induction j with
  | zero => intro _; simp [osx2DropSt, osx2Keep]
  | succ j ih =>
    intro hj
    obtain ⟨c1, c2, c3⟩ := ih (by omega)
    have hjL : j < L.length := by omega
    have hrd := osx2DropSt_read μ src dst mk n flag m hd j (by omega) j le_rfl (by omega)
    have hx : ((osx2DropSt μ src dst mk n flag j).1 (src+j)).toNat = L[j] := by
      rw [hrd, hL j hjL]; simp
    have hsb := osx2SubB_le n mk L[j]
    have ht : L.take (j+1) = L.take j ++ [L[j]] := by
      rw [List.take_add_one]; simp [hjL]
    have hcnt := osx2DropSt_le μ src dst mk n flag j
    rw [ht, osx2Keep_snoc]
    simp only [osx2DropSt, hx]
    by_cases hk : flag = 1 ∨ osx2SubB n mk L[j] = 0
    · have e1 : (1 - (if flag = 1 then 0 else osx2SubB n mk L[j])) = 1 := by
        rcases hk with h | h <;> simp [h]
      simp only [hk, if_true, e1, List.length_append, List.length_singleton, c1]
      refine ⟨by first | rfl | trivial, ?_, ?_⟩
      · intro i hi
        rw [Function.update_apply]
        by_cases hij : i < (osx2Keep n mk flag (L.take j)).length
        · rw [if_neg (by omega), c2 i hij, List.getElem_append_left hij]
        · have : i = (osx2Keep n mk flag (L.take j)).length := by simp at hi; omega
          subst this
          simp [Function.update_apply, c1]
      · intro y hy
        rw [Function.update_apply, if_neg (by omega), c3 y hy]
    · have e1 : (1 - (if flag = 1 then 0 else osx2SubB n mk L[j])) = 0 := by
        push Not at hk
        simp [hk.1]; omega
      simp only [hk, if_false, e1, List.append_nil, c1, add_zero]
      refine ⟨by first | rfl | trivial, ?_, ?_⟩
      · intro i hi
        rw [Function.update_apply, if_neg (by omega), c2 i hi]
      · intro y hy
        rw [Function.update_apply, if_neg (by omega), c3 y hy]

theorem osx2ScoreM_seg (μ : ℕ → ℤ) (ws n mk : ℕ) (pl : List ℕ)
    (hL : ∀ i (h : i < pl.length), μ (ws+i) = (pl[i] : ℤ)) :
    ∀ m ≤ pl.length, osx2ScoreM μ ws m n mk = osx2Sc n mk (pl.take m) := by
  intro m
  induction m with
  | zero => intro _; simp [osx2ScoreM, osx2Sc]
  | succ m ih =>
    intro hm
    have hmL : m < pl.length := by omega
    have := ih (by omega)
    have ht : pl.take (m+1) = pl.take m ++ [pl[m]] := by
      rw [List.take_add_one]; simp [hmL]
    simp only [osx2ScoreM, Finset.sum_range_succ] at this ⊢
    rw [this, ht, hL m hmL]
    simp only [osx2Sc, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Int.toNat_natCast, add_zero]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX2Greedy` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X2: the program-level greedy model equals `runGreedyMasks`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The index the `best` scan returns on the pool `pl`. -/
def osx2Pick (n : ℕ) (cm pl : List ℕ) : ℕ :=
  (osx2BSt (fun j => osx2Sc n (cm.getD j 0) pl) cm.length).1

/-- One round: the new pool and the chosen mask. -/
def osx2Stp (n : ℕ) (cm pl : List ℕ) : List ℕ × ℕ :=
  (osx2Keep n (cm.getD (osx2Pick n cm pl) 0) 0 pl, cm.getD (osx2Pick n cm pl) 0)

/-- The pool and the chosen masks after `j` rounds. -/
def osx2PSt (n : ℕ) (cm pl0 : List ℕ) : ℕ → List ℕ × List ℕ
  | 0 => (pl0, [])
  | j+1 => ((osx2Stp n cm (osx2PSt n cm pl0 j).1).1,
      (osx2PSt n cm pl0 j).2 ++ [(osx2Stp n cm (osx2PSt n cm pl0 j).1).2])

theorem osx2PSt_snoc (n : ℕ) (cm pl0 : List ℕ) (j : ℕ) : osx2PSt n cm pl0 (j+1) =
    ((osx2Stp n cm (osx2PSt n cm pl0 j).1).1,
      (osx2PSt n cm pl0 j).2 ++ [(osx2Stp n cm (osx2PSt n cm pl0 j).1).2]) := rfl

theorem osx2PSt_succ (n : ℕ) (cm : List ℕ) :
    ∀ (R : ℕ) (pl0 : List ℕ), osx2PSt n cm pl0 (R+1) =
      ((osx2PSt n cm (osx2Stp n cm pl0).1 R).1,
        (osx2Stp n cm pl0).2 :: (osx2PSt n cm (osx2Stp n cm pl0).1 R).2)
  | 0, pl0 => by simp [osx2PSt]
  | R+1, pl0 => by
      have ih := osx2PSt_succ n cm R pl0
      rw [osx2PSt_snoc n cm pl0 (R+1), ih, osx2PSt_snoc n cm (osx2Stp n cm pl0).1 R]
      simp

theorem osx2BSt_argmax {α : Type*} (cs : List α) (F : α → ℕ) (f : ℕ → ℕ)
    (hf : ∀ j (h : j < cs.length), f j = F cs[j]) :
    ∀ j, j ≤ cs.length → j = 0 ∨ ∃ h : (osx2BSt f j).1 < cs.length,
      (cs.take j).argmax F = some cs[(osx2BSt f j).1] ∧ F cs[(osx2BSt f j).1] = (osx2BSt f j).2 := by
  intro j
  induction j with
  | zero => intro _; exact Or.inl rfl
  | succ k ih =>
    intro hk
    right
    have hkl : k < cs.length := by omega
    have ht : cs.take (k+1) = cs.take k ++ [cs[k]] := by rw [List.take_add_one]; simp [hkl]
    have hfk := hf k hkl
    have e : osx2BSt f (k+1) = if (osx2BSt f k).2 < f k then (k, f k) else osx2BSt f k := rfl
    rcases ih (by omega) with h0 | ⟨hi, h1, h2⟩
    · subst h0
      have e1 : osx2BSt f (0+1) = (0, f 0) := by
        rw [e]
        by_cases hc : 0 < f 0
        · simp [osx2BSt, hc]
        · simp [osx2BSt, hc]; omega
      have hi' : (osx2BSt f (0+1)).1 < cs.length := by rw [e1]; exact hkl
      refine ⟨hi', ?_, ?_⟩
      · simp only [e1, ht, List.take_zero, List.nil_append, List.argmax_singleton]
      · simp only [e1]; exact hfk.symm
    · have hcmp : (osx2BSt f k).2 < f k ↔ F cs[(osx2BSt f k).1] < F cs[k] := by rw [← h2, hfk]
      by_cases hc : (osx2BSt f k).2 < f k
      · have e' : osx2BSt f (k+1) = (k, f k) := by rw [e, if_pos hc]
        have hi' : (osx2BSt f (k+1)).1 < cs.length := by rw [e']; exact hkl
        refine ⟨hi', ?_, ?_⟩
        · simp only [e', ht, List.argmax_concat, h1]
          rw [if_pos (hcmp.1 hc)]
        · simp only [e']; exact hfk.symm
      · have e' : osx2BSt f (k+1) = osx2BSt f k := by rw [e, if_neg hc]
        have hi' : (osx2BSt f (k+1)).1 < cs.length := by rw [e']; exact hi
        refine ⟨hi', ?_, ?_⟩
        · simp only [e', ht, List.argmax_concat, h1]
          rw [if_neg (fun h => hc (hcmp.2 h))]
        · simp only [e']; exact h2

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX2Facts` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X2: list facts about the round model
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem osx2PSt_len (n : ℕ) (cm pl0 : List ℕ) : ∀ j, (osx2PSt n cm pl0 j).2.length = j
  | 0 => rfl
  | j+1 => by rw [osx2PSt_snoc]; simp [osx2PSt_len n cm pl0 j]

theorem osx2PSt_mem (n : ℕ) (cm pl0 : List ℕ) :
    ∀ j, ∀ x ∈ (osx2PSt n cm pl0 j).1, x ∈ pl0
  | 0 => fun x hx => hx
  | j+1 => by
      intro x hx
      rw [osx2PSt_snoc] at hx
      simp only [osx2Stp, osx2Keep, List.mem_filter] at hx
      exact osx2PSt_mem n cm pl0 j x hx.1

theorem osx2PSt_plen (n : ℕ) (cm pl0 : List ℕ) :
    ∀ j, (osx2PSt n cm pl0 j).1.length ≤ pl0.length
  | 0 => le_rfl
  | j+1 => by
      have := osx2PSt_plen n cm pl0 j
      rw [osx2PSt_snoc]
      simp only [osx2Stp, osx2Keep]
      exact (List.length_filter_le _ _).trans this

theorem osx2BSt_congr (f g : ℕ → ℕ) (N : ℕ) (h : ∀ j < N, f j = g j) :
    osx2BSt f N = osx2BSt g N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    have := ih (fun j hj => h j (by omega))
    simp only [osx2BSt, this, h N (by omega)]

theorem osx2Pick_lt (n : ℕ) (cm pl : List ℕ) (hcm : cm ≠ []) : osx2Pick n cm pl < cm.length := by
  have hf : ∀ j (h : j < cm.length), osx2Sc n (cm.getD j 0) pl = (fun x => osx2Sc n x pl) cm[j] := by
    intro j h; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  obtain ⟨hi, -⟩ := (osx2BSt_argmax cm (fun x => osx2Sc n x pl) _ hf cm.length le_rfl).resolve_left
    (by intro h; exact hcm (List.length_eq_zero_iff.mp h))
  exact hi

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX2Main` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X2: the main procedure `sgreedy` and its call steps

Locals `0 n, 1 ca, 2 nc, 3 qa, 4 nq, 5 R, 6 ws, 7 out, 8 P2, 9 m, 10 j, 11 idx, 12 mk, 13 Rr,
14 (call result)`. Library at `b`: `b` main, `b+1` pow2, `b+2` score, `b+3` best, `b+4` drop.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def osx2MainPre (b : ℕ) : List Sm :=
  [.call (b+1) [v 0] 8, .call (b+4) [k 0, v 3, v 4, v 0, v 8, v 6, k 1] 14, .set 9 (v 4),
   .set 13 (v 5), .cset (.eq (v 2) (k 0)) 13 (k 0)]

def osx2MainBody (b : ℕ) : List Sm :=
  [.call (b+3) [v 1, v 2, v 6, v 9, v 0, v 8] 11, .ld 12 (v 1 +' v 11), .st (v 7 +' v 10) (v 12),
   .call (b+4) [v 12, v 6, v 9, v 0, v 8, v 6, k 0] 9]

def osx2MainPost : List Sm := [.set 0 (v 13)]

def osx2Main (b : ℕ) : Stmt :=
  smStmt (osx2MainPre b) ;; (Stmt.for 10 (v 13) (smStmt (osx2MainBody b)) ;; smStmt osx2MainPost)

def osx2Lib (b : ℕ) : Program := [osx2Main b, h2q3osx1Pow, osx2Score, osx2Best b, osx2Drop]

section

variable {lim : Limits} {P : Program} {d : ℕ} {b B : ℕ}

theorem osx2_step_pow (s : SlSt) :
    Sm.step (osx2E b) (.call (b+1) [v 0] 8) s = ⟨Function.update s.ρ 8 (2^(s.ρ 0)), s.μ, s.r⟩ := by
  simp [Sm.step, slEv, osx2E]

theorem osx2_step_drop1 (s : SlSt) :
    Sm.step (osx2E b) (.call (b+4) [k 0, v 3, v 4, v 0, v 8, v 6, k 1] 14) s =
      ⟨Function.update s.ρ 14 (osx2DropSt s.μ (s.ρ 3) (s.ρ 6) 0 (s.ρ 0) 1 (s.ρ 4)).2,
        (osx2DropSt s.μ (s.ρ 3) (s.ρ 6) 0 (s.ρ 0) 1 (s.ρ 4)).1, s.r ∪ m3cells (s.ρ 6) (s.ρ 4)⟩ := by
  simp [Sm.step, slEv, osx2E]

theorem osx2_step_best (s : SlSt) :
    Sm.step (osx2E b) (.call (b+3) [v 1, v 2, v 6, v 9, v 0, v 8] 11) s =
      ⟨Function.update s.ρ 11 (osx2BSt (osx2BF s.μ (s.ρ 1) (s.ρ 6) (s.ρ 9) (s.ρ 0)) (s.ρ 2)).1,
        s.μ, s.r⟩ := by
  simp [Sm.step, slEv, osx2E]

theorem osx2_step_drop0 (s : SlSt) :
    Sm.step (osx2E b) (.call (b+4) [v 12, v 6, v 9, v 0, v 8, v 6, k 0] 9) s =
      ⟨Function.update s.ρ 9 (osx2DropSt s.μ (s.ρ 6) (s.ρ 6) (s.ρ 12) (s.ρ 0) 0 (s.ρ 9)).2,
        (osx2DropSt s.μ (s.ρ 6) (s.ρ 6) (s.ρ 12) (s.ρ 0) 0 (s.ρ 9)).1, s.r⟩ := by
  simp [Sm.step, slEv, osx2E]

theorem osx2_ad_best (hB : (B : ℤ) ≤ lim.word) (hp : P[b+3]? = some (osx2Best b))
    (hp2 : P[b+2]? = some osx2Score) (hdep : d < lim.depth) (ca nc ws m n : ℕ) (μ : ℕ → ℤ)
    (r r0 : Set ℤ) (hr : r ⊆ r0) (hnB : 2^n*2+1 ≤ B) (hsB : lim.space ≤ B) (hsp : ws+m ≤ lim.space)
    (hcsp : ca+nc ≤ lim.space)
    (hca : ∀ j < nc, (μ (ca+j)).toNat < 2^n ∧ 0 ≤ μ (ca+j) ∧ ((ca+j : ℕ) : ℤ) ∈ r)
    (hpool : ∀ i < m, (μ (ws+i)).toNat < 2^n ∧ 0 ≤ μ (ws+i) ∧ ((ws+i : ℕ) : ℤ) ∈ r)
    (hm : (m : ℤ) ≤ lim.word) (hn : (n : ℤ) ≤ lim.word) (hnc : (nc : ℤ) ≤ lim.word) :
    IMeets lim P (b+3) d [(ca : ℤ), (nc : ℤ), (ws : ℤ), (m : ℤ), (n : ℤ), ((2^n : ℕ) : ℤ)] μ r0
      ((osx2E b).Tc (b+3) [ca, nc, ws, m, n, 2^n])
      fun ret μ' r' => ret = (((osx2E b).O (b+3) [ca, nc, ws, m, n, 2^n] μ : ℕ) : ℤ) ∧
        μ' = (osx2E b).Mf (b+3) [ca, nc, ws, m, n, 2^n] μ ∧
        (osx2E b).Rf (b+3) [ca, nc, ws, m, n, 2^n] r ⊆ r' := by
  refine (osx2_best_imeets (lim := lim) (P := P) (d := d) (b := b) hB hp hp2 hdep ca nc ws m n μ r0
    hnB hsB hsp hcsp (fun j hj => ⟨(hca j hj).1, (hca j hj).2.1, hr (hca j hj).2.2⟩)
    (fun j hj => ⟨(hpool j hj).1, (hpool j hj).2.1, hr (hpool j hj).2.2⟩) hm hn hnc).mono
    (by simp [osx2E]) ?_
  rintro ret μ' r' ⟨h1, h2, h3⟩
  refine ⟨by simpa [osx2E, osx2BF] using h1, by simpa [osx2E] using h2, ?_⟩
  simpa [osx2E] using hr.trans h3

theorem osx2_ok_best (s : SlSt) (hB : (B : ℤ) ≤ lim.word) (hdep : d+1 < lim.depth)
    (hp : P[b+3]? = some (osx2Best b)) (hp2 : P[b+2]? = some osx2Score)
    (h8 : s.ρ 8 = 2^(s.ρ 0)) (hnB : 2^(s.ρ 0)*2+1 ≤ B) (hsB : lim.space ≤ B)
    (hsp : s.ρ 6 + s.ρ 9 ≤ lim.space) (hcsp : s.ρ 1 + s.ρ 2 ≤ lim.space)
    (hca : ∀ j < s.ρ 2, (s.μ (s.ρ 1+j)).toNat < 2^(s.ρ 0) ∧ 0 ≤ s.μ (s.ρ 1+j) ∧
      ((s.ρ 1+j : ℕ) : ℤ) ∈ s.r)
    (hpool : ∀ i < s.ρ 9, (s.μ (s.ρ 6+i)).toNat < 2^(s.ρ 0) ∧ 0 ≤ s.μ (s.ρ 6+i) ∧
      ((s.ρ 6+i : ℕ) : ℤ) ∈ s.r)
    (hm : ((s.ρ 9 : ℕ) : ℤ) ≤ lim.word) (hn : ((s.ρ 0 : ℕ) : ℤ) ≤ lim.word)
    (hnc : ((s.ρ 2 : ℕ) : ℤ) ≤ lim.word) :
    Sm.ok (osx2E b) lim P d B (.call (b+3) [v 1, v 2, v 6, v 9, v 0, v 8] 11) s := by
  refine ⟨by simp [slRok], by omega, by simp [osx2E], fun r0 hr0 => ?_⟩
  have := osx2_ad_best (d := d+1) hB hp hp2 hdep (s.ρ 1) (s.ρ 2) (s.ρ 6) (s.ρ 9) (s.ρ 0) s.μ s.r r0
    hr0 hnB hsB hsp hcsp hca hpool hm hn hnc
  simpa only [List.map_cons, List.map_nil, slEv, h8] using this

theorem osx2_ok_drop (s : SlSt) (ps pd pm pn pf : ℕ) (pk : ℕ) (hB : (B : ℤ) ≤ lim.word)
    (hdep : d < lim.depth) (hp : P[b+4]? = some osx2Drop) (args : List Expr) (x : ℕ)
    (hargs : ∀ e ∈ args, slRok s.ρ B e)
    (hmap : args.map (slEv s.ρ) = [pk, ps, pm, pn, 2^pn, pd, pf])
    (hmk : pk < 2^pn) (hnB : 2^pn*2+1 ≤ B) (hsB : lim.space ≤ B) (hsp : ps+pm ≤ lim.space)
    (hdsp : pd+pm ≤ lim.space) (hd : ps = pd ∨ ps+pm ≤ pd)
    (hpool : ∀ j < pm, (s.μ (ps+j)).toNat < 2^pn ∧ 0 ≤ s.μ (ps+j) ∧ ((ps+j : ℕ) : ℤ) ∈ s.r)
    (hm : (pm : ℤ) ≤ lim.word) (hn : (pn : ℤ) ≤ lim.word) :
    Sm.ok (osx2E b) lim P d B (.call (b+4) args x) s := by
  refine ⟨hargs, hdep, ?_, fun r0 hr0 => ?_⟩
  · rw [hmap]; by_cases hf : pf = 1 <;> simp [osx2E, hf]
  · rw [hmap]
    have := osx2_ad_drop (d := d+1) hB hp pk ps pm pn pd pf hmk s.μ s.r r0 hr0 hnB hsB hsp hdsp hd
      hpool hm hn
    simpa only [List.map_cons, List.map_nil, slEv] using this

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX2MainRun` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X2: one round of the main loop (state level)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ} {b B : ℕ}

theorem osx2_step_ld (s : SlSt) :
    Sm.step (osx2E b) (.ld 12 (v 1 +' v 11)) s =
      ⟨Function.update s.ρ 12 (s.μ (s.ρ 1 + s.ρ 11)).toNat, s.μ, s.r⟩ := by
  simp [Sm.step, slEv]

theorem osx2_step_st (s : SlSt) :
    Sm.step (osx2E b) (.st (v 7 +' v 10) (v 12)) s =
      ⟨s.ρ, Function.update s.μ (s.ρ 7 + s.ρ 10) ((s.ρ 12 : ℕ) : ℤ),
        insert (((s.ρ 7 + s.ρ 10 : ℕ)) : ℤ) s.r⟩ := by
  simp [Sm.step, slEv]

/-- The chosen index. -/
def osx2MIdx (s : SlSt) : ℕ := (osx2BSt (osx2BF s.μ (s.ρ 1) (s.ρ 6) (s.ρ 9) (s.ρ 0)) (s.ρ 2)).1

/-- The chosen mask. -/
def osx2MMk (s : SlSt) : ℕ := (s.μ (s.ρ 1 + osx2MIdx s)).toNat

/-- The memory after writing the mask to `out`. -/
def osx2MMu3 (s : SlSt) : ℕ → ℤ := Function.update s.μ (s.ρ 7 + s.ρ 10) ((osx2MMk s : ℕ) : ℤ)

/-- The drop. -/
def osx2MDrop (s : SlSt) : (ℕ → ℤ) × ℕ :=
  osx2DropSt (osx2MMu3 s) (s.ρ 6) (s.ρ 6) (osx2MMk s) (s.ρ 0) 0 (s.ρ 9)

theorem osx2_main_run (s : SlSt) :
    smRun (osx2E b) (osx2MainBody b) s =
      ⟨fun x => if x = 9 then (osx2MDrop s).2 else if x = 12 then osx2MMk s
        else if x = 11 then osx2MIdx s else s.ρ x, (osx2MDrop s).1,
        insert (((s.ρ 7 + s.ρ 10 : ℕ)) : ℤ) s.r⟩ := by
  simp only [smRun, osx2MainBody]
  rw [osx2_step_best, osx2_step_ld, osx2_step_st, osx2_step_drop0]
  simp only [osx2MDrop, osx2MMu3, osx2MMk, osx2MIdx, Function.update_apply]
  congr 1
  funext x
  simp
  split_ifs <;> simp_all

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX2MainInv` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X2: the main loop invariant
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The static data of a call of `sgreedy`. -/
structure OSX2Ctx (lim : Limits) (n R ca nc qa nq ws out : ℕ) (cm pl0 : List ℕ) (μ : ℕ → ℤ)
    (r0 : Set ℤ) : Prop where
  hcm : ∀ x ∈ cm, x < 2^n
  hpl : ∀ x ∈ pl0, x < 2^n
  hcl : cm.length = nc
  hpll : pl0.length = nq
  hcseg : ∀ i (h : i < cm.length), μ (ca+i) = ((cm[i] : ℕ) : ℤ)
  hpseg : ∀ i (h : i < pl0.length), μ (qa+i) = ((pl0[i] : ℕ) : ℤ)
  hcr : ∀ i < nc, ((ca+i : ℕ) : ℤ) ∈ r0
  hpr : ∀ i < nq, ((qa+i : ℕ) : ℤ) ∈ r0
  h1 : ca+nc ≤ ws
  h2 : qa+nq ≤ ws
  h3 : ws+nq ≤ out
  h4 : out+R ≤ lim.space

def osx2MInv (n ca nc qa nq R ws out : ℕ) (cm pl0 : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (j : ℕ)
    (s : SlSt) : Prop :=
  s.ρ 0 = n ∧ s.ρ 1 = ca ∧ s.ρ 2 = nc ∧ s.ρ 3 = qa ∧ s.ρ 4 = nq ∧ s.ρ 5 = R ∧ s.ρ 6 = ws ∧
    s.ρ 7 = out ∧ s.ρ 8 = 2^n ∧ s.ρ 9 = (osx2PSt n cm pl0 j).1.length ∧ s.ρ 10 = j ∧
    s.ρ 13 = (if nc = 0 then 0 else R) ∧
    (∀ i (h : i < (osx2PSt n cm pl0 j).1.length),
      s.μ (ws+i) = (((osx2PSt n cm pl0 j).1[i] : ℕ) : ℤ)) ∧
    (∀ i (h : i < (osx2PSt n cm pl0 j).2.length),
      s.μ (out+i) = (((osx2PSt n cm pl0 j).2[i] : ℕ) : ℤ)) ∧
    (∀ y, (y < ws ∨ ws+nq ≤ y) → (y < out ∨ out+j ≤ y) → s.μ y = μ y) ∧
    r0 ⊆ s.r ∧ m3cells ws nq ⊆ s.r ∧ (∀ i < j, ((out+i : ℕ) : ℤ) ∈ s.r)

section

variable {lim : Limits} {b : ℕ} {n R ca nc qa nq ws out : ℕ} {cm pl0 : List ℕ} {μ : ℕ → ℤ}
  {r0 : Set ℤ}

/-- The chosen index is the model's pick. -/
theorem osx2_main_idx (C : OSX2Ctx lim n R ca nc qa nq ws out cm pl0 μ r0) (j : ℕ) (s : SlSt)
    (hs : osx2MInv n ca nc qa nq R ws out cm pl0 μ r0 j s) :
    osx2MIdx s = osx2Pick n cm (osx2PSt n cm pl0 j).1 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h13, hp, ho, hy, hr, hc, hrc⟩ := hs
  unfold osx2MIdx osx2Pick
  rw [h0, h1, h2, h6, h9, ← C.hcl]
  congr 1
  apply osx2BSt_congr
  intro i hi
  have hcl := C.hcl
  have c1 := C.h1
  have c3 := C.h3
  have hi' : i < cm.length := by omega
  have e1 : s.μ (ca+i) = ((cm[i] : ℕ) : ℤ) := by
    rw [hy (ca+i) (Or.inl (by omega)) (Or.inl (by omega))]
    exact C.hcseg i hi'
  have e2 : osx2BF s.μ ca ws (osx2PSt n cm pl0 j).1.length n i =
      osx2Sc n cm[i] (osx2PSt n cm pl0 j).1 := by
    unfold osx2BF
    rw [e1, Int.toNat_natCast, osx2ScoreM_seg s.μ ws n cm[i] _ hp _ le_rfl, List.take_length]
  rw [e2]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX2MainStep` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X2: one round preserves the invariant
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {b : ℕ} {n R ca nc qa nq ws out : ℕ} {cm pl0 : List ℕ} {μ : ℕ → ℤ}
  {r0 : Set ℤ}

theorem osx2_main_mk (C : OSX2Ctx lim n R ca nc qa nq ws out cm pl0 μ r0) (hnc : nc ≠ 0) (j : ℕ)
    (s : SlSt) (hs : osx2MInv n ca nc qa nq R ws out cm pl0 μ r0 j s) :
    osx2Pick n cm (osx2PSt n cm pl0 j).1 < cm.length ∧
      osx2MMk s = cm.getD (osx2Pick n cm (osx2PSt n cm pl0 j).1) 0 := by
  have hidx := osx2_main_idx C j s hs
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h13, hp, ho, hy, hr, hc, hrc⟩ := hs
  have hcl := C.hcl
  have c1 := C.h1
  have c3 := C.h3
  have hpick : osx2Pick n cm (osx2PSt n cm pl0 j).1 < cm.length :=
    osx2Pick_lt n cm _ (by intro h; subst h; simp at hcl; omega)
  refine ⟨hpick, ?_⟩
  unfold osx2MMk
  rw [hidx, h1]
  have : s.μ (ca + osx2Pick n cm (osx2PSt n cm pl0 j).1) =
      ((cm[osx2Pick n cm (osx2PSt n cm pl0 j).1] : ℕ) : ℤ) := by
    rw [hy _ (Or.inl (by omega)) (Or.inl (by omega))]
    exact C.hcseg _ hpick
  rw [this, Int.toNat_natCast]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpick]

theorem osx2_main_succ (C : OSX2Ctx lim n R ca nc qa nq ws out cm pl0 μ r0) (hnc : nc ≠ 0) (j : ℕ)
    (hj : j < R) (s : SlSt) (hs : osx2MInv n ca nc qa nq R ws out cm pl0 μ r0 j s) :
    osx2MInv n ca nc qa nq R ws out cm pl0 μ r0 (j+1)
      { smRun (osx2E b) (osx2MainBody b) s with
        ρ := Function.update (smRun (osx2E b) (osx2MainBody b) s).ρ 10 (j+1) } := by
  obtain ⟨hpick, hmk⟩ := osx2_main_mk C hnc j s hs
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h13, hp, ho, hy, hr, hc, hrc⟩ := hs
  have hplen := osx2PSt_plen n cm pl0 j
  have hOlen := osx2PSt_len n cm pl0 j
  have hpll := C.hpll
  have c3 := C.h3
  have c4 := C.h4
  have hsucc := osx2PSt_snoc n cm pl0 j
  generalize hPj : (osx2PSt n cm pl0 j).1 = Pj at *
  generalize hOj : (osx2PSt n cm pl0 j).2 = Oj at *
  have hμ3 : ∀ i (h : i < Pj.length), osx2MMu3 s (ws+i) = ((Pj[i] : ℕ) : ℤ) := by
    intro i h
    unfold osx2MMu3
    rw [Function.update_apply, if_neg (by rw [h7, h10]; omega)]
    exact hp i h
  obtain ⟨d1, d2, d3⟩ := osx2DropSt_content (osx2MMu3 s) ws ws (osx2MMk s) n 0 Pj.length
    (Or.inl rfl) Pj hμ3 rfl Pj.length le_rfl
  rw [List.take_length] at d1 d2
  have hD : osx2MDrop s = osx2DropSt (osx2MMu3 s) ws ws (osx2MMk s) n 0 Pj.length := by
    unfold osx2MDrop; rw [h6, h0, h9]
  have hP' : (osx2PSt n cm pl0 (j+1)).1 = osx2Keep n (osx2MMk s) 0 Pj := by
    rw [hsucc]; simp only [osx2Stp, hmk]
  have hO' : (osx2PSt n cm pl0 (j+1)).2 = Oj ++ [osx2MMk s] := by
    rw [hsucc]; simp only [osx2Stp, hmk]
  rw [osx2_main_run, hD]
  simp only [osx2MInv, hP', hO']
  have hmq : ∀ x, 0 ≤ x → x ≤ 13 → True := fun _ _ _ => trivial
  have hlenK : (osx2Keep n (osx2MMk s) 0 Pj).length ≤ Pj.length := List.length_filter_le _ _
  refine ⟨by simp [h0], by simp [h1], by simp [h2], by simp [h3], by simp [h4], by simp [h5],
    by simp [h6], by simp [h7], by simp [h8], by simp [d1], by simp, by simp [h13], ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro i hi
    rw [d2 i hi]
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    rw [d3 _ (Or.inr (by omega))]
    unfold osx2MMu3
    rw [Function.update_apply]
    by_cases hij : i < j
    · rw [if_neg (by rw [h7, h10]; omega), ho i (by omega), List.getElem_append_left (by omega)]
    · have : i = j := by omega
      subst this
      rw [if_pos (by rw [h7, h10])]
      simp [hOlen]
  · intro y hy1 hy2
    rw [d3 y (by omega)]
    unfold osx2MMu3
    rw [Function.update_apply, if_neg (by rw [h7, h10]; omega)]
    exact hy y hy1 (by omega)
  · exact hr.trans (Set.subset_insert _ _)
  · exact hc.trans (Set.subset_insert _ _)
  · intro i hi
    by_cases hij : i < j
    · exact Set.mem_insert_of_mem _ (hrc i hij)
    · have : i = j := by omega
      subst this
      rw [h7, h10]
      exact Set.mem_insert _ _

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX2MainOk` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X2: the round's side conditions and cost
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The environment of a call of `sgreedy`. -/
structure OSX2Run (lim : Limits) (P : Program) (d B b n : ℕ) : Prop where
  hB : (B : ℤ) ≤ lim.word
  hdep : d+1 < lim.depth
  hp1 : P[b+1]? = some h2q3osx1Pow
  hp2 : P[b+2]? = some osx2Score
  hp3 : P[b+3]? = some (osx2Best b)
  hp4 : P[b+4]? = some osx2Drop
  hnB : 2^n*2+1 ≤ B
  hsB : lim.space ≤ B

theorem OSX2Run.cast {lim : Limits} {P : Program} {d B b n : ℕ} (E : OSX2Run lim P d B b n) (x : ℕ)
    (hx : x ≤ B) : (x : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hx) E.hB

section

variable {lim : Limits} {P : Program} {d B b : ℕ} {n R ca nc qa nq ws out : ℕ} {cm pl0 : List ℕ}
  {μ : ℕ → ℤ} {r0 : Set ℤ}

theorem osx2_s2 (s : SlSt) :
    Sm.step (osx2E b) (.ld 12 (v 1 +' v 11)) (Sm.step (osx2E b) (.call (b+3) [v 1, v 2, v 6, v 9, v 0, v 8] 11) s) =
      ⟨Function.update (Function.update s.ρ 11 (osx2MIdx s)) 12 (osx2MMk s), s.μ, s.r⟩ := by
  rw [osx2_step_best, osx2_step_ld]
  simp [osx2MMk, osx2MIdx, Function.update_apply]

theorem osx2_s3 (s : SlSt) :
    Sm.step (osx2E b) (.st (v 7 +' v 10) (v 12)) (Sm.step (osx2E b) (.ld 12 (v 1 +' v 11))
      (Sm.step (osx2E b) (.call (b+3) [v 1, v 2, v 6, v 9, v 0, v 8] 11) s)) =
      ⟨Function.update (Function.update s.ρ 11 (osx2MIdx s)) 12 (osx2MMk s), osx2MMu3 s,
        insert (((s.ρ 7 + s.ρ 10 : ℕ)) : ℤ) s.r⟩ := by
  rw [osx2_s2, osx2_step_st]
  simp [osx2MMu3, Function.update_apply]

theorem osx2_main_ok (E : OSX2Run lim P d B b n) (C : OSX2Ctx lim n R ca nc qa nq ws out cm pl0 μ r0)
    (hnc : nc ≠ 0) (j : ℕ) (hj : j < R) (s : SlSt)
    (hs : osx2MInv n ca nc qa nq R ws out cm pl0 μ r0 j s) :
    smOk (osx2E b) lim P d B (osx2MainBody b) s := by
  obtain ⟨hpick, hmk⟩ := osx2_main_mk C hnc j s hs
  have hidx := osx2_main_idx C j s hs
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h13, hp, ho, hy, hr, hc, hrc⟩ := hs
  have hplen := osx2PSt_plen n cm pl0 j
  have hpll := C.hpll
  have hcl := C.hcl
  have c1 := C.h1
  have c3 := C.h3
  have c4 := C.h4
  have hmem := osx2PSt_mem n cm pl0 j
  generalize hPj : (osx2PSt n cm pl0 j).1 = Pj at *
  have hmkv : osx2MMk s < 2^n := by
    rw [hmk]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpick, Option.getD_some]
    exact C.hcm _ (List.getElem_mem _)
  have hcaM : ∀ i < nc, (s.μ (ca+i)).toNat < 2^n ∧ 0 ≤ s.μ (ca+i) ∧ ((ca+i : ℕ) : ℤ) ∈ s.r := by
    intro i hi
    have hi' : i < cm.length := by omega
    rw [hy _ (Or.inl (by omega)) (Or.inl (by omega)), C.hcseg i hi']
    exact ⟨by simpa using C.hcm _ (List.getElem_mem hi'), by positivity, hr (C.hcr i hi)⟩
  have hpoM : ∀ i < Pj.length, (s.μ (ws+i)).toNat < 2^n ∧ 0 ≤ s.μ (ws+i) ∧
      ((ws+i : ℕ) : ℤ) ∈ s.r := by
    intro i hi
    rw [hp i hi]
    refine ⟨by simpa using C.hpl _ (hmem _ (List.getElem_mem hi)), by positivity, hc ?_⟩
    simp only [m3cells, Set.mem_ofPred_eq]; push_cast; omega
  have hnB := E.hnB
  have hsB := E.hsB
  have hBv : ∀ x, x ≤ lim.space → x ≤ B := fun x hx => hx.trans E.hsB
  simp only [smOk, osx2MainBody]
  refine ⟨?_, ?_, ?_, ?_, trivial⟩
  · refine osx2_ok_best s E.hB E.hdep E.hp3 E.hp2 (by rw [h8, h0]) (by rw [h0]; exact E.hnB) E.hsB
      (by rw [h6, h9]; omega) (by rw [h1, h2]; omega) ?_ ?_ ?_ ?_ ?_
    · rw [h1, h0, h2]; exact hcaM
    · rw [h6, h0, h9]; exact hpoM
    · rw [h9]; exact E.cast _ (hBv _ (by omega))
    · rw [h0]; exact E.cast _ (by have := Nat.lt_two_pow_self (n := n); omega)
    · rw [h2]; exact E.cast _ (hBv _ (by omega))
  · have hi : osx2MIdx s < nc := by rw [hidx]; omega
    have hI : (osx2BSt (osx2BF s.μ (s.ρ 1) (s.ρ 6) (s.ρ 9) (s.ρ 0)) (s.ρ 2)).1 = osx2MIdx s := rfl
    rw [osx2_step_best]
    simp only [Sm.ok, slRok, slEv, Function.update_apply, hI]
    simp only [h1, show (1:ℕ) ≠ 11 by norm_num, show (11:ℕ) = 11 from rfl, if_true, if_false,
      true_and, and_true, ne_eq, not_false_eq_true, ite_false, ite_true]
    have hcaM' := hcaM (osx2MIdx s) hi
    refine ⟨by omega, by omega, ?_, ?_⟩
    · have := hcaM'.2.2; simpa using this
    · exact hcaM'.2.1
  · rw [osx2_s2]
    simp only [Sm.ok, slRok, slEv, Function.update_apply]
    simp only [show (7:ℕ) ≠ 12 by norm_num, show (7:ℕ) ≠ 11 by norm_num,
      show (10:ℕ) ≠ 12 by norm_num, show (10:ℕ) ≠ 11 by norm_num, if_false, h7, h10, ite_false]
    refine ⟨⟨trivial, trivial, by omega⟩, trivial, by omega⟩
  · rw [osx2_s3]
    have hnot : ∀ i < Pj.length, ws + i ≠ out + j := fun i hi => by omega
    refine osx2_ok_drop (ps := ws) (pd := ws) (pm := Pj.length) (pn := n) (pf := 0)
      (pk := osx2MMk s) _ E.hB (by have := E.hdep; omega) E.hp4 _ 9 ?_ ?_ hmkv E.hnB E.hsB
      (by omega) (by omega) (Or.inl rfl) ?_ ?_ ?_
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [slRok]
    · simp [slEv, Function.update_apply, h6, h9, h0, h8]
    · intro i hi
      have := hpoM i hi
      have hne : ws + i ≠ s.ρ 7 + s.ρ 10 := by rw [h7, h10]; exact hnot i hi
      simp only [osx2MMu3, Function.update_apply, hne, if_false]
      exact ⟨this.1, this.2.1, Set.mem_insert_of_mem _ this.2.2⟩
    · exact E.cast _ (hBv _ (by omega))
    · exact E.cast _ (by have := Nat.lt_two_pow_self (n := n); omega)

theorem osx2_main_cost (s : SlSt) :
    smCost (osx2E b) (osx2MainBody b) s =
      300*(s.ρ 2+1)*(s.ρ 9+1)*(s.ρ 0+1) + 100*(s.ρ 9+1)*(s.ρ 0+1) + 27 := by
  have hTcb : ∀ vals : List ℕ, (osx2E b).Tc (b+3) vals =
      300*(vals.getD 1 0+1)*(vals.getD 3 0+1)*(vals.getD 4 0+1) := by
    intro vals; simp [osx2E]
  have hTcd : ∀ vals : List ℕ, (osx2E b).Tc (b+4) vals = 100*(vals.getD 2 0+1)*(vals.getD 3 0+1) := by
    intro vals; simp [osx2E]
  simp only [smCost, osx2MainBody]
  rw [osx2_s3]
  simp only [Sm.cost, hTcb, hTcd, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    smCost]
  simp [slEv, Function.update_apply]
  ring

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX2MainPre` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X2: the prologue of `sgreedy` (power of two, pool copy)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem osx2Keep_flag1 (n mk : ℕ) (l : List ℕ) : osx2Keep n mk 1 l = l := by
  simp [osx2Keep]

section

variable {lim : Limits} {P : Program} {d B b : ℕ} {n R ca nc qa nq ws out : ℕ} {cm pl0 : List ℕ}
  {μ : ℕ → ℤ} {r0 : Set ℤ}

/-- The state after the prologue. -/
theorem osx2_pre_run :
    smRun (osx2E b) (osx2MainPre b) (m3init [n, ca, nc, qa, nq, R, ws, out] μ r0) =
      ⟨fun x => if x = 13 then (if nc = 0 then 0 else R) else if x = 9 then nq
        else if x = 14 then (osx2DropSt μ qa ws 0 n 1 nq).2 else if x = 8 then 2^n
        else (m3init [n, ca, nc, qa, nq, R, ws, out] μ r0).ρ x,
        (osx2DropSt μ qa ws 0 n 1 nq).1, r0 ∪ m3cells ws nq⟩ := by
  simp only [smRun, osx2MainPre]
  rw [osx2_step_pow, osx2_step_drop1]
  by_cases hnc : nc = 0
  · simp [Sm.step, slEv, Cn.b, m3init, hnc, Function.update_apply]
    funext x
    split_ifs <;> simp_all
  · simp [Sm.step, slEv, Cn.b, m3init, hnc, Function.update_apply]
    funext x
    split_ifs <;> simp_all

theorem osx2_pre_inv (C : OSX2Ctx lim n R ca nc qa nq ws out cm pl0 μ r0) :
    osx2MInv n ca nc qa nq R ws out cm pl0 μ r0 0
      (smIter (osx2E b) (osx2MainBody b) 10
        (smRun (osx2E b) (osx2MainPre b) (m3init [n, ca, nc, qa, nq, R, ws, out] μ r0)) 0) := by
  have htk : pl0.take nq = pl0 := by rw [← C.hpll, List.take_length]
  obtain ⟨d1, d2, d3⟩ := osx2DropSt_content μ qa ws 0 n 1 nq (Or.inr C.h2) pl0 C.hpseg
    C.hpll.symm nq le_rfl
  rw [htk, osx2Keep_flag1] at d1 d2
  have hc1 := C.hpll
  simp only [smIter]
  rw [osx2_pre_run]
  simp only [osx2MInv, osx2PSt, Function.update_apply, m3init, List.getD]
  refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
    by simp [hc1], by simp, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi; exact d2 i hi
  · intro i hi; simp at hi
  · intro y hy1 hy2; exact d3 y hy1
  · exact Set.subset_union_left
  · exact Set.subset_union_right
  · intro i hi; omega

theorem osx2_ok_pow (E : OSX2Run lim P d B b n) (s : SlSt) (h0 : s.ρ 0 = n) :
    Sm.ok (osx2E b) lim P d B (.call (b+1) [v 0] 8) s := by
  refine ⟨by simp [slRok], by have := E.hdep; omega, by simp [osx2E], fun r0' hr0' => ?_⟩
  have := osx2_ad_pow (d := d+1) E.hB E.hp1 n (by have := Nat.lt_two_pow_self (n := n); have := E.hnB; omega)
    s.μ s.r r0' hr0' (E.cast _ (by have := Nat.lt_two_pow_self (n := n); have := E.hnB; omega))
  simpa only [List.map_cons, List.map_nil, slEv, h0] using this

theorem osx2_pre_ok (E : OSX2Run lim P d B b n) (C : OSX2Ctx lim n R ca nc qa nq ws out cm pl0 μ r0)
    (hnq : nq + ws ≤ lim.space) :
    smOk (osx2E b) lim P d B (osx2MainPre b) (m3init [n, ca, nc, qa, nq, R, ws, out] μ r0) := by
  have hnB := E.hnB
  have hsB := E.hsB
  have c2 := C.h2
  have c3 := C.h3
  have c4 := C.h4
  have hpllc := C.hpll
  have hn2 := Nat.lt_two_pow_self (n := n)
  simp only [smOk, osx2MainPre]
  refine ⟨osx2_ok_pow E _ (by simp [m3init]), ?_, ?_⟩
  · rw [osx2_step_pow]
    refine osx2_ok_drop (ps := qa) (pd := ws) (pm := nq) (pn := n) (pf := 1) (pk := 0) _ E.hB
      (by have := E.hdep; omega) E.hp4 _ 14 ?_ ?_ (by positivity) hnB hsB (by omega) (by omega)
      (Or.inr c2) ?_ (E.cast _ (by omega)) (E.cast _ (by omega))
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [slRok] <;> omega
    · simp [slEv, Function.update_apply, m3init]
    · intro i hi
      simp only [m3init]
      have hi' : i < pl0.length := by omega
      rw [C.hpseg i hi']
      exact ⟨by simpa using C.hpl _ (List.getElem_mem hi'), by positivity, C.hpr i hi⟩
  · simp [Sm.ok, slRok, Cn.ok, Cn.b]

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX2MainFin` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X2: the main loop and the procedure as an `IMeets`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d B b : ℕ} {n R ca nc qa nq ws out : ℕ} {cm pl0 : List ℕ}
  {μ : ℕ → ℤ} {r0 : Set ℤ}

theorem osx2_pre_cost :
    smCost (osx2E b) (osx2MainPre b) (m3init [n, ca, nc, qa, nq, R, ws, out] μ r0) =
      13*n + 14 + 100*(nq+1)*(n+1) + 22 := by
  have hTcp : ∀ vals : List ℕ, (osx2E b).Tc (b+1) vals = 13*vals.getD 0 0+14 := by
    intro vals; simp [osx2E]
  have hTcd : ∀ vals : List ℕ, (osx2E b).Tc (b+4) vals = 100*(vals.getD 2 0+1)*(vals.getD 3 0+1) := by
    intro vals; simp [osx2E]
  simp only [smCost, osx2MainPre]
  rw [osx2_step_pow, osx2_step_drop1]
  simp only [Sm.cost, hTcp, hTcd, Expr.cost, Cn.cost, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, smCost]
  simp [slEv, Function.update_apply, m3init]
  ring

theorem osx2_main_iter (E : OSX2Run lim P d B b n) (C : OSX2Ctx lim n R ca nc qa nq ws out cm pl0 μ r0)
    (hnc : nc ≠ 0) :
    ∀ j ≤ R, osx2MInv n ca nc qa nq R ws out cm pl0 μ r0 j
      (smIter (osx2E b) (osx2MainBody b) 10
        (smRun (osx2E b) (osx2MainPre b) (m3init [n, ca, nc, qa, nq, R, ws, out] μ r0)) j) := by
  intro j
  induction j with
  | zero => intro _; exact osx2_pre_inv C
  | succ j ih =>
    intro hj
    have := osx2_main_succ (b := b) C hnc j (by omega) _ (ih (by omega))
    simpa only [smIter] using this

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX2MainIM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X2: `sgreedy` as an `IMeets`, in terms of the list model
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d B b : ℕ} {n R ca nc qa nq ws out : ℕ} {cm pl0 : List ℕ}
  {μ : ℕ → ℤ} {r0 : Set ℤ}

theorem osx2_main_imeets (E : OSX2Run lim P d B b n) (C : OSX2Ctx lim n R ca nc qa nq ws out cm pl0 μ r0)
    {p : ℕ} (hp : P[p]? = some (osx2Main b)) :
    IMeets lim P p d [(n : ℤ), (ca : ℤ), (nc : ℤ), (qa : ℤ), (nq : ℤ), (R : ℤ), (ws : ℤ), (out : ℤ)]
      μ r0 (500*((n+1)*(R+1)*(nc+1)*(nq+1)))
      fun ret μ' r' => ret = (((if nc = 0 then 0 else R : ℕ)) : ℤ) ∧
        SameOn (fun y => (y < ws ∨ ws+nq ≤ y) ∧ (y < out ∨ out+R ≤ y)) μ μ' ∧ r0 ⊆ r' ∧
        (∀ i < (if nc = 0 then 0 else R), ((out+i : ℕ) : ℤ) ∈ r') ∧
        ∀ i (h : i < (osx2PSt n cm pl0 (if nc = 0 then 0 else R)).2.length),
          μ' (out+i) = (((osx2PSt n cm pl0 (if nc = 0 then 0 else R)).2[i] : ℕ) : ℤ) := by
  have hnB := E.hnB
  have hsB := E.hsB
  have c2 := C.h2
  have c3 := C.h3
  have c4 := C.h4
  have hn2 := Nat.lt_two_pow_self (n := n)
  have hit : ∀ j ≤ (if nc = 0 then 0 else R), osx2MInv n ca nc qa nq R ws out cm pl0 μ r0 j
      (smIter (osx2E b) (osx2MainBody b) 10
        (smRun (osx2E b) (osx2MainPre b) (m3init [n, ca, nc, qa, nq, R, ws, out] μ r0)) j) := by
    by_cases hnc : nc = 0
    · intro j hj
      simp only [hnc, if_true, nonpos_iff_eq_zero] at hj
      subst hj; exact osx2_pre_inv C
    · simp only [hnc, if_false]; exact osx2_main_iter E C hnc
  generalize hRr : (if nc = 0 then 0 else R) = Rr at hit
  have hRrR : Rr ≤ R := by rw [← hRr]; split_ifs <;> omega
  have h := m3proc3_imeets (lim := lim) (P := P) (d := d) (osx2E b) E.hB (osx2MainPre b) osx2MainPost
    (osx2MainBody b) 10 (v 13) Rr [n, ca, nc, qa, nq, R, ws, out] μ r0 hp
    (osx2_pre_ok E C (by omega)) (by simp [osx2MainBody, Sm.dest]) ?_ ?_ ?_ (E.cast _ (by omega))
  rotate_left
  · intro j hj
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h13, -⟩ := hit j hj
    exact ⟨trivial, by simpa [slEv, hRr] using h13⟩
  · intro j hj
    have hj0 := hj
    have hnc : nc ≠ 0 := by intro h0; rw [← hRr] at hj; simp [h0] at hj
    rw [← hRr] at hj; simp only [hnc, if_false] at hj
    exact osx2_main_ok E C hnc j hj _ (hit j hj0.le)
  · simp [osx2MainPost, smOk, Sm.ok, slRok]
  refine (by simpa using h : IMeets lim P p d [(n : ℤ), (ca : ℤ), (nc : ℤ), (qa : ℤ), (nq : ℤ), (R : ℤ),
    (ws : ℤ), (out : ℤ)] μ r0 _ _).mono ?_ ?_
  · unfold m3cost
    rw [osx2_pre_cost]
    set X := (nc+1)*(nq+1)*(n+1) with hX
    have hX1 : 1 ≤ X := Nat.one_le_iff_ne_zero.2 (by positivity)
    have hnX : n + 1 ≤ X := by
      have : 1 ≤ (nc+1)*(nq+1) := Nat.one_le_iff_ne_zero.2 (by positivity)
      calc n + 1 = 1*(n+1) := by ring
        _ ≤ (nc+1)*(nq+1)*(n+1) := Nat.mul_le_mul_right _ this
    have hqX : (nq+1)*(n+1) ≤ X := by
      calc (nq+1)*(n+1) = 1*((nq+1)*(n+1)) := by ring
        _ ≤ (nc+1)*((nq+1)*(n+1)) := Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.zero_le _))
        _ = X := by rw [hX]; ring
    have hterm : ∀ j ∈ Finset.range Rr, (v 13).cost +
        smCost (osx2E b) (osx2MainBody b) (smIter (osx2E b) (osx2MainBody b) 10
          (smRun (osx2E b) (osx2MainPre b) (m3init [n, ca, nc, qa, nq, R, ws, out] μ r0)) j) + 7
        ≤ 440*X := by
      intro j hj
      have hj' := Finset.mem_range.1 hj
      obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h13, -⟩ := hit j hj'.le
      have hplen := osx2PSt_plen n cm pl0 j
      have hpll := C.hpll
      rw [osx2_main_cost, h2, h9, h0]
      have hm1 : (osx2PSt n cm pl0 j).1.length + 1 ≤ nq + 1 := by omega
      have e1 : (nc+1)*((osx2PSt n cm pl0 j).1.length+1)*(n+1) ≤ X := by
        rw [hX]; gcongr
      have e2 : ((osx2PSt n cm pl0 j).1.length+1)*(n+1) ≤ X := by
        calc _ ≤ (nq+1)*(n+1) := Nat.mul_le_mul_right _ hm1
          _ ≤ X := hqX
      simp only [Expr.cost]
      nlinarith [e1, e2]
    have hsum := Finset.sum_le_card_nsmul _ _ _ hterm
    rw [Finset.card_range, smul_eq_mul] at hsum
    simp only [smCost, Sm.cost, osx2MainPost, Expr.cost]
    have hRX : Rr * (440*X) ≤ R * (440*X) := Nat.mul_le_mul_right _ hRrR
    have : (n+1)*(R+1)*(nc+1)*(nq+1) = (R+1)*X := by rw [hX]; ring
    rw [this]
    simp only [Expr.cost] at hsum
    nlinarith [hsum, hRX, hX1, hnX, hqX]
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨h0, h1', h2', h3', h4', h5', h6', h7', h8', h9', h10', h13, hp', ho, hy, hr, hc, hrc⟩ := hit Rr le_rfl
    unfold m3fin at h1 h2 h3
    simp only [osx2MainPost, smRun, Sm.step, slEv, Function.update_apply, h13, ite_true] at h1 h2 h3
    refine ⟨by rw [h1, hRr], ?_, hr.trans h3, ?_, ?_⟩
    · intro y hy'
      rw [h2]
      exact hy y hy'.1 (by rcases hy'.2 with h | h; exact Or.inl h; exact Or.inr (by omega))
    · intro i hi
      exact h3 (hrc i hi)
    · intro i hi
      rw [h2]
      exact ho i hi

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX2GreedyEq` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X2: the list model computes `runGreedyMasks`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

variable {n : ℕ}

theorem osx2SubB_mask (c q : Finset (Fin n)) :
    osx2SubB n (h2Q3Mask c) (h2Q3Mask q) = if c ⊆ q then 1 else 0 := by
  unfold osx2SubB
  have : osx2Sub n (h2Q3Mask c) (h2Q3Mask q) ↔ c ⊆ q := (h2q3s2a_subset_iff c q).symm
  by_cases h : c ⊆ q
  · rw [if_pos (this.2 h), if_pos h]
  · rw [if_neg (fun h' => h (this.1 h')), if_neg h]

theorem osx2Sc_mask (c : Finset (Fin n)) (ql : List (Finset (Fin n))) :
    osx2Sc n (h2Q3Mask c) (ql.map h2Q3Mask) = (ql.filter (fun q => decide (c ⊆ q))).length := by
  induction ql with
  | nil => simp [osx2Sc]
  | cons q t ih =>
    simp only [osx2Sc, List.map_cons, List.sum_cons, osx2SubB_mask, ← List.map_map] at ih ⊢
    rw [ih]
    by_cases h : c ⊆ q <;> simp [List.filter_cons, h] <;> omega

theorem osx2Keep_mask (c : Finset (Fin n)) (ql : List (Finset (Fin n))) :
    osx2Keep n (h2Q3Mask c) 0 (ql.map h2Q3Mask) =
      (ql.filter (fun q => decide (¬ c ⊆ q))).map h2Q3Mask := by
  unfold osx2Keep
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro q _
  simp only [Function.comp, osx2SubB_mask]
  by_cases h : c ⊆ q <;> simp [h]

theorem osx2_greedy_eq (cs : List (Finset (Fin n))) (hcs : cs ≠ []) :
    ∀ (R : ℕ) (ql : List (Finset (Fin n))), ql.Nodup →
      (runGreedyMasks cs R ql.toFinset).map h2Q3Mask =
        (osx2PSt n (cs.map h2Q3Mask) (ql.map h2Q3Mask) R).2 := by
  intro R
  induction R with
  | zero => intro ql _; simp [runGreedyMasks, osx2PSt]
  | succ R ih =>
    intro ql hnd
    set F : Finset (Fin n) → ℕ := fun c => (ql.filter (fun q => decide (c ⊆ q))).length with hFd
    have hcov : ∀ c, (coveredQueries ql.toFinset c).card = F c := by
      intro c
      have : coveredQueries ql.toFinset c = (ql.filter (fun q => decide (c ⊆ q))).toFinset := by
        simp [coveredQueries, List.toFinset_filter]
      rw [this, List.toFinset_card_of_nodup (hnd.filter _)]
    have hf : ∀ j (h : j < cs.length),
        osx2Sc n ((cs.map h2Q3Mask).getD j 0) (ql.map h2Q3Mask) = F cs[j] := by
      intro j h
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h,
        Option.map_some, Option.getD_some]
      exact osx2Sc_mask _ _
    have hlen : (cs.map h2Q3Mask).length = cs.length := List.length_map _
    obtain ⟨hi, h1, -⟩ := (osx2BSt_argmax cs F _ hf cs.length le_rfl).resolve_left
      (by intro h; exact hcs (List.length_eq_zero_iff.mp h))
    rw [List.take_length] at h1
    have hpick : osx2Pick n (cs.map h2Q3Mask) (ql.map h2Q3Mask) =
        (osx2BSt (fun j => osx2Sc n ((cs.map h2Q3Mask).getD j 0) (ql.map h2Q3Mask)) cs.length).1 := by
      unfold osx2Pick; rw [hlen]
    have hfun : (fun mask => (coveredQueries ql.toFinset mask).card) = F := funext hcov
    obtain ⟨idx, hidx, hpk, harg⟩ : ∃ idx, ∃ h : idx < cs.length,
        osx2Pick n (cs.map h2Q3Mask) (ql.map h2Q3Mask) = idx ∧ cs.argmax F = some cs[idx] :=
      ⟨_, hi, hpick, h1⟩
    have hmk : (cs.map h2Q3Mask).getD idx 0 = h2Q3Mask cs[idx] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
    rw [osx2PSt_succ]
    simp only [osx2Stp, hpk, hmk, osx2Keep_mask]
    simp only [runGreedyMasks, hfun, harg]
    change List.map h2Q3Mask (cs[idx] :: runGreedyMasks cs R
      (ql.toFinset.filter (fun q => ¬ cs[idx] ⊆ q))) = _
    have hdc : ql.toFinset.filter (fun q => ¬ cs[idx] ⊆ q) =
        (ql.filter (fun q => decide (¬ cs[idx] ⊆ q))).toFinset := by
      rw [List.toFinset_filter]; simp
    rw [hdc, List.map_cons, ih _ (hnd.filter _)]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX2Done` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X2: `h2q3os_x2_sgreedy_done`

The library `[sgreedy, pow2, score, best, drop]` at `A.sgreedy = base`; clock `500·(…)`.

STATUS: done. Files (all in the lakefile): X2Arith, X2Sub, X2Nest, X2Scan (subset test), X2Score, X2Drop,
X2DropIter (the two leaves), X2Env (library env, call adapters), X2Best, X2BestRun (mid procedure),
X2Model, X2Greedy, X2GreedyEq, X2Facts (list model = `runGreedyMasks`), X2Main, X2MainRun,
X2MainInv, X2MainStep, X2MainOk, X2MainPre, X2MainFin, X2MainIM (main loop), this file.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem osx2_masks_eq {n : ℕ} (G : List (Finset (Fin n))) (O : List ℕ)
    (h : G.map h2Q3Mask = O) : h2Q3OSMasks G = O.map (fun x : ℕ => (x : ℤ)) := by
  subst h; simp [h2Q3OSMasks, List.map_map, Function.comp]

theorem osx2_nil_greedy {n : ℕ} (R : ℕ) (Q : Finset (Finset (Fin n))) :
    runGreedyMasks ([] : List (Finset (Fin n))) R Q = [] := by
  cases R <;> simp [runGreedyMasks]

theorem h2q3os_x2_sgreedy_done : type_of% @h2q3os_x2_sgreedy := by
  refine ⟨500, ⟨⟨fun A => osx2Lib A.sgreedy, 5, fun A => rfl, fun _ => 0, ?_⟩⟩⟩
  intro A P base hown hinst _
  have hA : A.sgreedy = base := by simpa using hown 0
  intro lim d n R cs qs μ r ca qa ws out hnd hcseg hqseg hcr hqr h1 h2 h3 h4 hstd hd hw
  have i0 := hinst 0 (by simp [osx2Lib])
  have i1 := hinst 1 (by simp [osx2Lib])
  have i2 := hinst 2 (by simp [osx2Lib])
  have i3 := hinst 3 (by simp [osx2Lib])
  have i4 := hinst 4 (by simp [osx2Lib])
  rw [hA] at i0 i1 i2 i3 i4 ⊢
  simp only [osx2Lib, List.getElem?_cons_zero, List.getElem?_cons_succ, add_zero] at i0 i1 i2 i3 i4
  obtain ⟨hs1, hs2⟩ := hstd
  have hBw : ((lim.word.toNat : ℕ) : ℤ) ≤ lim.word := by omega
  have hsB : lim.space ≤ lim.word.toNat := by omega
  have h16 : 16^n ≤ lim.word.toNat := by omega
  have hBig := h2q3osx1_big n _ h16 (by omega)
  set B := lim.word.toNat with hBdef
  have hnB : 2^n*2+1 ≤ B := by nlinarith [Nat.one_le_two_pow (n := n)]
  have E : OSX2Run lim P d B base n :=
    ⟨hBw, by omega, i1, i2, i3, i4, hnB, hsB⟩
  have C : OSX2Ctx lim n R ca cs.length qa qs.length ws out (cs.map h2Q3Mask) (qs.map h2Q3Mask) μ r :=
    { hcm := by
        intro x hx
        obtain ⟨s, -, rfl⟩ := List.mem_map.1 hx
        exact h2q3s2a_mask_lt s
      hpl := by
        intro x hx
        obtain ⟨s, -, rfl⟩ := List.mem_map.1 hx
        exact h2q3s2a_mask_lt s
      hcl := List.length_map _
      hpll := List.length_map _
      hcseg := by
        intro i hi
        have := hcseg i (by simpa [h2Q3OSMasks] using hi)
        simpa [h2Q3OSMasks] using this
      hpseg := by
        intro i hi
        have := hqseg i (by simpa [h2Q3OSMasks] using hi)
        simpa [h2Q3OSMasks] using this
      hcr := by
        intro i hi
        have := hcr (i : ℤ) (by positivity) (by exact_mod_cast hi)
        simpa using this
      hpr := by
        intro i hi
        have := hqr (i : ℤ) (by positivity) (by exact_mod_cast hi)
        simpa using this
      h1 := h1
      h2 := h2
      h3 := h3
      h4 := h4 }
  have hG : (runGreedyMasks cs R qs.toFinset).map h2Q3Mask =
      (osx2PSt n (cs.map h2Q3Mask) (qs.map h2Q3Mask) (if cs.length = 0 then 0 else R)).2 := by
    by_cases hc : cs.length = 0
    · have : cs = [] := List.length_eq_zero_iff.mp hc
      subst this
      simp [osx2_nil_greedy, osx2PSt]
    · rw [if_neg hc]
      exact osx2_greedy_eq cs (by intro h; simp [h] at hc) R qs hnd
  have hlen : (runGreedyMasks cs R qs.toFinset).length = (if cs.length = 0 then 0 else R) := by
    rw [← List.length_map (f := h2Q3Mask), hG, osx2PSt_len]
  refine (osx2_main_imeets E C i0).mono le_rfl ?_
  rintro ret μ' r' ⟨h1', h2', h3', h4', h5'⟩
  refine ⟨by rw [h1', hlen], h2', h3', ?_, ?_⟩
  · intro i hi0 hi
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = k := ⟨i.toNat, by omega⟩
    have hk : k < (if cs.length = 0 then 0 else R) := by rw [← hlen]; exact_mod_cast hi
    have := h4' k hk
    simpa using this
  · intro i hi
    have hi' : i < (osx2PSt n (cs.map h2Q3Mask) (qs.map h2Q3Mask) (if cs.length = 0 then 0 else R)).2.length := by
      have hi1 : i < (runGreedyMasks cs R qs.toFinset).length := by simpa [h2Q3OSMasks] using hi
      rw [← hG, List.length_map]; exact hi1
    simp only [osx2_masks_eq _ _ hG, List.getElem_map]
    exact h5' i hi'

#print axioms h2q3os_x2_sgreedy_done

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX4Seg` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X4: `Seg` algebra and the row words of a catalog level
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem os4_seg_append {μ : ℕ → ℤ} {a : ℕ} {l1 l2 : List ℤ} :
    Seg μ a (l1 ++ l2) ↔ Seg μ a l1 ∧ Seg μ (a+l1.length) l2 := by
  unfold Seg
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have := h i (by simp; omega)
      rw [this, List.getElem_append_left]
    · have := h (l1.length+i) (by simp; omega)
      rw [show a+(l1.length+i) = a+l1.length+i by ring] at this
      rw [this, List.getElem_append_right (by omega)]
      simp
  · rintro ⟨h1, h2⟩ i hi
    by_cases hl : i < l1.length
    · rw [List.getElem_append_left hl]; exact h1 i hl
    · rw [List.getElem_append_right (by omega)]
      have := h2 (i-l1.length) (by simp at hi; omega)
      rw [show a+l1.length+(i-l1.length) = a+i by omega] at this
      exact this

theorem os4_seg_nil {μ : ℕ → ℤ} {a : ℕ} : Seg μ a [] := fun i hi => by simp at hi

theorem os4_seg_cons {μ : ℕ → ℤ} {a : ℕ} {x : ℤ} {l : List ℤ} :
    Seg μ a (x :: l) ↔ μ a = x ∧ Seg μ (a+1) l := by
  have := @os4_seg_append μ a [x] l
  simpa [Seg] using this

theorem os4_seg_congr {μ μ' : ℕ → ℤ} {a : ℕ} {l : List ℤ} (h : Seg μ a l)
    (hs : ∀ i < l.length, μ' (a+i) = μ (a+i)) : Seg μ' a l := fun i hi => by
  rw [hs i hi]; exact h i hi

/-- The words of the children of one parent, from the staged masks. -/
def os4Rows (prow : List ℤ) (ms : List ℤ) : List ℤ := ms.flatMap fun c => c :: prow

theorem os4Rows_length (prow ms : List ℤ) : (os4Rows prow ms).length = (prow.length+1)*ms.length := by
  unfold os4Rows
  induction ms with
  | nil => simp
  | cons c l ih => simp [List.flatMap_cons, ih]; ring

theorem os4Rows_take_succ (prow ms : List ℤ) (q : ℕ) (hq : q < ms.length) :
    os4Rows prow (ms.take (q+1)) = os4Rows prow (ms.take q) ++ (ms[q] :: prow) := by
  unfold os4Rows
  rw [List.take_add_one, List.getElem?_eq_getElem hq]
  simp only [Option.toList_some, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

section Hlp

variable {lim : Limits} {P : Program} {d : ℕ}

theorem os4_setThen {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr} {s : Stmt} {z : ℤ}
    {Q : State → Set ℤ → Prop} (he : e.Gives lim σ z) (hr : OracleNativeExpressionReads σ r e)
    (hT : e.cost+1 ≤ T)
    (h : IEnds lim P d s { σ with loc := Function.update σ.loc x z } r (T-(e.cost+1)) Q) :
    IEnds lim P d (.set x e ;; s) σ r T Q :=
  IEnds.seq _ (IEnds.set (Q := fun σ' r' => σ' = { σ with loc := Function.update σ.loc x z } ∧ r' = r)
    he.1 hr le_rfl (by rw [he.2]; exact ⟨rfl, rfl⟩)) (by rintro _ _ ⟨rfl, rfl⟩; exact h) hT

theorem os4_storeThen {σ : State} {r : Set ℤ} {T : ℕ} {a e : Expr} {s : Stmt} {b : ℕ} {z : ℤ}
    {Q : State → Set ℤ → Prop} (ha : a.Gives lim σ b) (he : e.Gives lim σ z) (hb : b < lim.space)
    (hra : OracleNativeExpressionReads σ r a) (hre : OracleNativeExpressionReads σ r e)
    (hT : a.cost+e.cost+1 ≤ T)
    (h : IEnds lim P d s { σ with mem := Function.update σ.mem b z } (insert (b : ℤ) r)
      (T-(a.cost+e.cost+1)) Q) :
    IEnds lim P d (.store a e ;; s) σ r T Q :=
  IEnds.seq _ (IEnds.store (Q := fun σ' r' => σ' = { σ with mem := Function.update σ.mem b z } ∧
    r' = insert (b : ℤ) r) ha.1 he.1 ⟨by rw [ha.2]; positivity, by rw [ha.2]; exact_mod_cast hb⟩
    hra hre le_rfl (by rw [ha.2, he.2, Int.toNat_natCast]; exact ⟨rfl, rfl⟩))
    (by rintro _ _ ⟨rfl, rfl⟩; exact h) hT

theorem os4_callThen {σ : State} {r : Set ℤ} {T p x : ℕ} {args : List Expr} {vals : List ℤ}
    {T' : ℕ} {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} {s : Stmt} {Q : State → Set ℤ → Prop}
    (hp : IMeets lim P p (d+1) vals σ.mem r T' R)
    (ha : ∀ e ∈ args, e.Safe lim σ) (hv : args.map (·.val σ) = vals)
    (hra : ∀ e ∈ args, OracleNativeExpressionReads σ r e) (hd : d < lim.depth)
    (hT : (args.map Expr.cost).sum+2+T' ≤ T)
    (h : ∀ ret μ' r', R ret μ' r' →
      IEnds lim P d s ⟨Function.update σ.loc x ret, μ'⟩ r' (T-((args.map Expr.cost).sum+2+T')) Q) :
    IEnds lim P d (.call p args x ;; s) σ r T Q :=
  IEnds.seq _ (IEnds.call (Q := fun σ' r' => ∃ ret μ', R ret μ' r' ∧
      σ' = ⟨Function.update σ.loc x ret, μ'⟩) hp ha hv hra hd le_rfl
    (fun ret μ' r' hR => ⟨ret, μ', hR, rfl⟩)) (by
      rintro _ r' ⟨ret, μ', hR, rfl⟩
      exact h ret μ' r' hR) hT

end Hlp

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX4Rows` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X4: the row writer `rows(L, pr, e, m, wsm)`

For each staged mask `ms[q]` (at `wsm+q`) write the row `ms[q] :: prow` at `e+(L+2)q`, where
`prow` (`L+1` words at `pr`) is copied with the `copy` procedure `pc`.
Locals: `0 L, 1 pr, 2 e, 3 m, 4 wsm, 5 i, 6 D, 7 mk, 8 (call result)`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

def os4RowsBody (pc : ℕ) : Stmt :=
  Stmt.for 5 (v 3)
    (.set 6 (v 2 +' ((v 0 +' k 2) *' v 5)) ;;
     (.set 7 (M (v 4 +' v 5)) ;;
      (.store (v 6) (v 7) ;;
       .call pc [v 1, v 6 +' k 1, v 0 +' k 1] 8)))

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem os4_rows_imeets {p pc : ℕ} (hp : P[p]? = some (os4RowsBody pc))
    (hc : P[pc]? = some copyBody) (hS : Std lim) (hd : d+1 < lim.depth)
    (L pr e m wsm : ℕ) (prow ms : List ℤ) (hprow : prow.length = L+1) (hms : ms.length = m)
    (hmsB : ∀ c ∈ ms, |c| ≤ lim.word) (μ : ℕ → ℤ) (r : Set ℤ) (hSp : Seg μ pr prow)
    (hSm : Seg μ wsm ms) (hlp : oracleLightDenseSpan r pr (L+1))
    (hlm : oracleLightDenseSpan r wsm m) (hsp : e+(L+2)*m ≤ lim.space) (h1 : pr+(L+1) ≤ e)
    (h2 : wsm+m ≤ e) :
    IMeets lim P p d [(L : ℤ),(pr : ℤ),(e : ℤ),(m : ℤ),(wsm : ℤ)] μ r
      (m*(copyTime (L+1)+80)+20)
      (fun _ μ' r' => Seg μ' e (os4Rows prow ms) ∧ (∀ z, Outside e ((L+2)*m) z → μ' z = μ z) ∧
        r ⊆ r' ∧ oracleLightDenseSpan r' e ((L+2)*m)) := by
  obtain ⟨hs1, hs2⟩ := hS
  refine IMeets.of_body hp ?_
  unfold os4RowsBody
  have hmW : ((m : ℕ) : ℤ) ≤ lim.word := by
    have : m ≤ lim.space := by nlinarith
    exact le_trans (by exact_mod_cast this) hs1
  refine IEnds.for (fun q σ rr => σ.loc 0 = L ∧ σ.loc 1 = pr ∧ σ.loc 2 = e ∧ σ.loc 3 = m ∧
      σ.loc 4 = wsm ∧ Seg σ.mem e (os4Rows prow (ms.take q)) ∧
      (∀ z, Outside e ((L+2)*q) z → σ.mem z = μ z) ∧ r ⊆ rr ∧
      oracleLightDenseSpan rr e ((L+2)*q)) m (copyTime (L+1)+60) ?_ ?_ ?_ ?_ hmW ?_
  · refine ⟨by simp [frame], by simp [frame], by simp [frame], by simp [frame], by simp [frame],
      ?_, fun z _ => rfl, subset_rfl, fun i hi hl => by omega⟩
    simp only [List.take_zero, os4Rows, List.flatMap_nil]
    exact os4_seg_nil
  · rintro j σ rr hj hloc ⟨l0, l1, l2, l3, l4, hSeg, hOut, hR, hSpan⟩
    have hjm : j < ms.length := by omega
    have hX : (L+2)*j+(L+2) ≤ (L+2)*m := by nlinarith
    have hXz : ((L : ℤ)+2)*(j : ℤ) = (((L+2)*j : ℕ) : ℤ) := by push_cast; ring
    have hmem : σ.mem (wsm+j) = ms[j] := by
      rw [hOut _ (Or.inl (by omega))]; exact hSm j hjm
    have hlive : ((wsm+j : ℕ) : ℤ) ∈ rr := hR (hlm (wsm+j-wsm) (by omega) (by omega) |> fun h => by simpa using h)
    have hab : |(L : ℤ)+2| = L+2 := abs_of_nonneg (by positivity)
    have hjz : (0 : ℤ) ≤ j := by positivity
    have hw1 : (lim.space : ℤ) ≤ lim.word := hs1
    have hX1 : (L+2)*j+(L+2) ≤ (L+2)*m := hX
    have hXz' : (((L+2)*j : ℕ) : ℤ) = ((L : ℤ)+2)*j := by push_cast; ring
    have gD : (v 2 +' ((v 0 +' k 2) *' v 5)).Gives lim σ ((e+(L+2)*j : ℕ) : ℤ) := by
      refine ⟨?_, ?_⟩
      · simp [Expr.Safe, Expr.val, Op.eval, l0, l2, hloc, abs_le, hab]; omega
      · simp [Expr.val, Op.eval, l0, l2, hloc]
    refine os4_setThen gD (reads_reg rfl) (by simp [Expr.cost]) ?_
    have gA : (v 4 +' v 5).Gives lim { σ with loc := Function.update σ.loc 6 ((e+(L+2)*j : ℕ) : ℤ) }
        ((wsm+j : ℕ) : ℤ) := by
      refine ⟨?_, ?_⟩
      · simp [Expr.Safe, Expr.val, Op.eval, l4, hloc, abs_le]; omega
      · simp [Expr.val, Op.eval, l4, hloc]
    have gM := lp_load_gives gA (by omega : wsm+j < lim.space) (by simpa using hmem)
    refine os4_setThen gM (lp_load_reads (reads_reg rfl) (by simp [Expr.val, Op.eval, l4, hloc]) hlive)
      (by simp [Expr.cost]) ?_
    have hmb := hmsB _ (List.getElem_mem hjm)
    have gv6 : (v 6).Gives lim { σ with loc := Function.update (Function.update σ.loc 6 ((e+(L+2)*j : ℕ) : ℤ)) 7 ms[j] }
        ((e+(L+2)*j : ℕ) : ℤ) := by
      refine ⟨?_, by simp [Expr.val]⟩
      simp [Expr.Safe, abs_le]
    have gv7 : (v 7).Gives lim { σ with loc := Function.update (Function.update σ.loc 6 ((e+(L+2)*j : ℕ) : ℤ)) 7 ms[j] }
        ms[j] := ⟨by simp [Expr.Safe], by simp [Expr.val]⟩
    refine os4_storeThen gv6 gv7 (by omega) (reads_reg rfl) (reads_reg rfl) (by simp [Expr.cost]) ?_
    set D : ℕ := e+(L+2)*j with hD
    have hIM := copy_imeets (lim := lim) (P := P) (d := d+1) (p := pc) (src := pr) (dst := D+1)
      (n := L+1) (μ := Function.update σ.mem D ms[j]) (r := insert ((D : ℕ) : ℤ) rr) hc hw1
      (by omega) (by omega) (Or.inl (by omega))
      (fun i hi hl => Set.mem_insert_of_mem _ (hR (by simpa using hlp i hi hl)))
    refine IEnds.call hIM ?_ ?_ ?_ (by omega) (by simp [Expr.cost, copyTime]; nlinarith) ?_
    · intro e' he'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
      rcases he' with rfl | rfl | rfl
      · simp [Expr.Safe, l1]
      · simp [Expr.Safe, Expr.val, Op.eval, abs_le]; omega
      · simp [Expr.Safe, Expr.val, Op.eval, l0, abs_le]; omega
    · simp [Expr.val, Op.eval, l1, l0]
    · intro e' he'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
      rcases he' with rfl | rfl | rfl <;> exact reads_reg rfl
    · rintro ret μ' r' ⟨hcp, hso, hrr, hsp'⟩
      have hLen : (os4Rows prow (ms.take j)).length = (L+2)*j := by
        rw [os4Rows_length, List.length_take, hprow]; rw [min_eq_left (by omega)]
      refine ⟨by simp [hloc], by simp [l0], by simp [l1], by simp [l2], by simp [l3], by simp [l4], ?_, ?_, ?_, ?_⟩
      · simp only
        rw [os4Rows_take_succ _ _ _ hjm, os4_seg_append, hLen, os4_seg_cons]
        refine ⟨?_, ?_, ?_⟩
        · refine os4_seg_congr hSeg fun i hi => ?_
          rw [hLen] at hi
          rw [hso _ (Or.inl (by omega))]
          simp only [Function.update_apply]
          rw [if_neg (by omega)]
        · rw [hso _ (Or.inl (by omega))]; simp [← hD]
        · intro i hi
          rw [hprow] at hi
          have h3 := hcp i (by omega)
          simp only [Function.update_apply] at h3
          rw [if_neg (by omega), hOut _ (Or.inl (by omega))] at h3
          rw [show e+(L+2)*j+1+i = D+1+i from rfl, h3]
          exact hSp i (by omega)
      · intro z hz
        have hm1 : (L+2)*(j+1) = (L+2)*j+(L+2) := by ring
        show μ' z = μ z
        rw [hso z (by rcases hz with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])]
        simp only [Function.update_apply]
        rw [if_neg (by rcases hz with h | h <;> omega)]
        exact hOut z (by rcases hz with h | h <;> [exact Or.inl h; exact Or.inr (by omega)])
      · exact hR.trans fun z hz => hrr (Set.mem_insert_of_mem _ hz)
      · intro i hi0 hi1
        obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hi0
        have hm1 : (L+2)*(j+1) = (L+2)*j+(L+2) := by ring
        have hm1z : (((L+2)*(j+1) : ℕ) : ℤ) = (((L+2)*j+(L+2) : ℕ) : ℤ) := by rw [hm1]
        have hi2 : i < (L+2)*j+(L+2) := by push_cast at hi1 hm1z; omega
        by_cases h3 : i < (L+2)*j
        · have := hSpan i (by positivity) (by push_cast; exact_mod_cast h3)
          exact hrr (Set.mem_insert_of_mem _ this)
        · by_cases h4 : i = (L+2)*j
          · subst h4
            exact hrr (Set.mem_insert _ _) |> fun h => by simpa [hD] using h
          · have := hsp' (i-((L+2)*j+1)) (by omega) (by push_cast; omega)
            convert this using 1
            push_cast [hD]; omega
  · rintro σ rr hloc ⟨l0, l1, l2, l3, l4, hSeg, hOut, hR, hSpan⟩
    refine ⟨?_, hOut, hR, hSpan⟩
    have : ms.take m = ms := by rw [← hms]; exact List.take_length
    rw [this] at hSeg; exact hSeg
  · rintro j σ rr hj hloc ⟨l0, l1, l2, l3, l4, hSeg, hOut, hR, hSpan⟩
    refine ⟨by simp [Expr.Safe, Limits.Addr], by simp [Expr.val, l3], by simp [OracleNativeExpressionReads]⟩
  · simp [Expr.cost]
    nlinarith

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX4Math` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X4: the words of the children and the level algebra
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem os4_hw_len {n : ℕ} (L : ℕ) (p : Hist n) : (h2Q3HistWords L p).length = L+2 := by
  simp [h2Q3HistWords]

theorem os4_words_child {n : ℕ} (L : ℕ) (c : Finset (Fin n)) (p : Hist n) :
    h2Q3HistWords L (c, p.1 :: p.2) = (h2Q3Mask c : ℤ) :: (h2Q3HistWords L p).take (L+1) := by
  apply List.ext_getElem
  · simp [h2Q3HistWords]
  · intro k h1 h2
    rcases k with _ | k
    · simp [h2Q3HistWords]
    · simp only [h2Q3HistWords, List.length_cons, List.length_map, List.length_range] at h1
      simp only [h2Q3HistWords, List.getElem_cons_succ, List.getElem_map, List.getElem_range,
        List.getElem_take]
      rcases k with _ | k
      · simp
      · simp

theorem os4_block {n : ℕ} (L h b : ℕ) (p : Hist n) :
    ((buildMaskChildren (List.finRange n) p.1 h b).map fun c => (c, p.1 :: p.2)).flatMap
        (h2Q3HistWords L) =
      os4Rows ((h2Q3HistWords L p).take (L+1))
        (h2Q3OSMasks (buildMaskChildren (List.finRange n) p.1 h b)) := by
  unfold os4Rows h2Q3OSMasks
  rw [List.flatMap_map, List.flatMap_map]
  exact List.flatMap_congr fun a _ => os4_words_child L a p

theorem os4_words_bound {n : ℕ} (L : ℕ) (p : Hist n) (z : ℤ) (hz : z ∈ h2Q3HistWords L p) :
    0 ≤ z ∧ z < 2^n := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
  have := h2q3s2a_hw_bound L p i
  simpa [h2q3s2aHw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using this

theorem os4_children_len (n h b : ℕ) (par : Finset (Fin n)) (hcb : par.card ≤ b) (hbh : b ≤ h)
    (hhn : h ≤ n) : (buildMaskChildren (List.finRange n) par h b).length ≤ (n+2)*2^n := by
  have hs := (buildMaskChildren_spec (List.finRange n) (List.nodup_finRange n) par h b
    (by simp) hcb hbh (by simpa using hhn)).1
  simp only [List.toFinset_finRange, Finset.card_univ, Fintype.card_fin] at hs
  have hc : (1 : ℝ) ≤ (h-par.card).choose (b-par.card) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have h2 : (((n-par.card).choose (b-par.card) : ℕ) : ℝ)/((h-par.card).choose (b-par.card) : ℕ) ≤ 2^n := by
    rw [div_le_iff₀ (by linarith)]
    have : (((n-par.card).choose (b-par.card) : ℕ) : ℝ) ≤ 2^n := by
      exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
  have h3 : ((buildMaskChildren (List.finRange n) par h b).length : ℝ) ≤ (((n+2)*2^n : ℕ) : ℝ) := by
    push_cast
    exact hs.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  exact_mod_cast h3

theorem os4_seg_block {μ : ℕ → ℤ} {a w : ℕ} {α : Type} (ps : List α) (f : α → List ℤ)
    (hf : ∀ p, (f p).length = w) (h : Seg μ a (ps.flatMap f)) (i : ℕ) (hi : i < ps.length) :
    Seg μ (a+w*i) (f ps[i]) := by
  have hsplit : ps.flatMap f = (ps.take i).flatMap f ++ (f ps[i] ++ (ps.drop (i+1)).flatMap f) := by
    have e1 : ps = ps.take i ++ (ps[i] :: ps.drop (i+1)) := by
      rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
    rw [List.flatMap_congr (l := ps) (g := f) (fun _ _ => rfl)]
    conv_lhs => rw [e1]
    simp only [List.flatMap_append, List.flatMap_cons]
  have hlen : ((ps.take i).flatMap f).length = w*i := by
    clear h hsplit
    induction ps generalizing i with
    | nil => simp at hi
    | cons x l ih =>
      rcases i with _ | i
      · simp
      · simp only [List.take_succ_cons, List.flatMap_cons, List.length_append, hf]
        rw [ih i (by simpa using hi)]; ring
  rw [hsplit, os4_seg_append, hlen, os4_seg_append] at h
  exact h.2.1

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX4Level` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X4: the level procedure, definitions

`level(n, L, h, b, pp, np, ws, e0)`: for each parent `i < np` (row at `pp+(L+2)i`) call `schild`
into the free area at `e`, stage the masks at `ws` with `copy`, write the rows with `rows`.
Returns the number of children. Locals `0 n, 1 L, 2 h, 3 b, 4 pp, 5 np, 6 ws, 7 e0, 8 i, 9 e,
10 cnt, 11 pr, 12 par, 13 m, 14 (call result)`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

def os4LevelBody (ps pr pc : ℕ) : Stmt :=
  .set 9 (v 7) ;; (.set 10 (k 0) ;;
    (Stmt.for 8 (v 5)
      (.set 11 (v 4 +' ((v 1 +' k 2) *' v 8)) ;;
       (.set 12 (M (v 11)) ;;
        (.call ps [v 0, v 2, v 3, v 12, v 6, v 9] 13 ;;
         (.call pc [v 9, v 6, v 13] 14 ;;
          (.call pr [v 1, v 11, v 9, v 13, v 6] 14 ;;
           (.set 9 (v 9 +' ((v 1 +' k 2) *' v 13)) ;;
            .set 10 (v 10 +' v 13)))))))
     ;; .set 0 (v 10)))

/-- All children of the parents. -/
def os4Kids (n h b : ℕ) (ps : List (Hist n)) : List (Finset (Fin n)) :=
  ps.flatMap fun p => buildMaskChildren (List.finRange n) p.1 h b

/-- The words written for the children of the parents. -/
def os4W (n L h b : ℕ) (ps : List (Hist n)) : List ℤ :=
  ps.flatMap fun p => os4Rows ((h2Q3HistWords L p).take (L+1))
    (h2Q3OSMasks (buildMaskChildren (List.finRange n) p.1 h b))

theorem os4Kids_take_succ {n : ℕ} (h b : ℕ) (ps : List (Hist n)) (i : ℕ) (hi : i < ps.length) :
    (os4Kids n h b (ps.take (i+1))).length =
      (os4Kids n h b (ps.take i)).length + (buildMaskChildren (List.finRange n) ps[i].1 h b).length := by
  unfold os4Kids
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  simp only [Option.toList_some, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.length_append]

theorem os4W_take_succ {n : ℕ} (L h b : ℕ) (ps : List (Hist n)) (i : ℕ) (hi : i < ps.length) :
    os4W n L h b (ps.take (i+1)) = os4W n L h b (ps.take i) ++
      os4Rows ((h2Q3HistWords L ps[i]).take (L+1))
        (h2Q3OSMasks (buildMaskChildren (List.finRange n) ps[i].1 h b)) := by
  unfold os4W
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  simp only [Option.toList_some, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]

theorem os4W_length {n : ℕ} (L h b : ℕ) (ps : List (Hist n)) :
    (os4W n L h b ps).length = (L+2)*(os4Kids n h b ps).length := by
  unfold os4W os4Kids
  induction ps with
  | nil => simp
  | cons p l ih =>
    simp only [List.flatMap_cons, List.length_append, ih, os4Rows_length]
    have : ((h2Q3HistWords L p).take (L+1)).length = L+1 := by
      rw [List.length_take, os4_hw_len]; omega
    rw [this, h2Q3OSMasks, List.length_map]; ring

theorem os4Kids_take_le {n : ℕ} (h b : ℕ) (ps : List (Hist n)) (i : ℕ) :
    (os4Kids n h b (ps.take i)).length ≤ (os4Kids n h b ps).length := by
  unfold os4Kids
  conv_rhs => rw [← List.take_append_drop i ps]
  simp only [List.flatMap_append, List.length_append]
  omega

theorem os4_mask_len_le (n : ℕ) : (n+2)*2^n ≤ h2Q3OSWs n := by
  unfold h2Q3OSWs
  have : 2^n ≤ 4^n := Nat.pow_le_pow_left (by norm_num) _
  calc (n+2)*2^n ≤ (n+2)*4^n := Nat.mul_le_mul_left _ this
    _ ≤ 16*(n+2)*4^n := by nlinarith [Nat.zero_le ((n+2)*4^n)]

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX4Inv` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X4: the level loop, context and invariant
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The static hypotheses of the level procedure. -/
structure OS4Ctx (lim : Limits) (P : Program) (A : H2Q3OSAddr) (c3 prA pcA d : ℕ)
    (n L h b pp ws e0 : ℕ) (ps : List (Hist n)) (μ : ℕ → ℤ) (r : Set ℤ) : Prop where
  hch : H2Q3OSChildSpec c3 A P
  hrows : P[prA]? = some (os4RowsBody pcA)
  hcopy : P[pcA]? = some copyBody
  hS : Std lim
  hd : d+5 ≤ lim.depth
  hw : ((16^n : ℕ) : ℤ) ≤ lim.word
  hcard : ∀ p ∈ ps, p.1.card ≤ b
  hbh : b ≤ h
  hhn : h ≤ n
  hSeg : Seg μ pp (ps.flatMap (h2Q3HistWords L))
  hlive : oracleLightDenseSpan r pp (((L+2)*ps.length : ℕ) : ℤ)
  hws : ws+h2Q3OSWs n ≤ pp
  hpp : pp+(L+2)*ps.length ≤ e0
  hcap : e0+(L+2)*(os4Kids n h b ps).length+(n+2)*2^n ≤ lim.space

/-- The loop invariant after `i` parents. -/
def os4Inv (n L h b pp ws e0 : ℕ) (ps : List (Hist n)) (μ : ℕ → ℤ) (r : Set ℤ) (i : ℕ)
    (σ : State) (rr : Set ℤ) : Prop :=
  σ.loc 0 = n ∧ σ.loc 1 = L ∧ σ.loc 2 = h ∧ σ.loc 3 = b ∧ σ.loc 4 = pp ∧ σ.loc 5 = ps.length ∧
  σ.loc 6 = ws ∧ σ.loc 7 = e0 ∧
  σ.loc 9 = ((e0+(L+2)*(os4Kids n h b (ps.take i)).length : ℕ) : ℤ) ∧
  σ.loc 10 = (((os4Kids n h b (ps.take i)).length : ℕ) : ℤ) ∧
  Seg σ.mem e0 (os4W n L h b (ps.take i)) ∧
  (∀ z, (z < ws ∨ ws+h2Q3OSWs n ≤ z) →
    Outside e0 ((n+2)*2^n+(L+2)*(os4Kids n h b (ps.take i)).length) z → σ.mem z = μ z) ∧
  r ⊆ rr ∧ oracleLightDenseSpan rr e0 (((L+2)*(os4Kids n h b (ps.take i)).length : ℕ) : ℤ)

/-- Time of one round. -/
def os4Rnd (c3 n L : ℕ) : ℕ :=
  c3*h2Q3OSChildW n + (n+2)*2^n*(16*L+120) + 16*((n+2)*2^n) + 400

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX4Round` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X4: one round of the level loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

def os4RoundBody (ps pr pc : ℕ) : Stmt :=
  (.set 11 (v 4 +' ((v 1 +' k 2) *' v 8)) ;;
   (.set 12 (M (v 11)) ;;
    (.call ps [v 0, v 2, v 3, v 12, v 6, v 9] 13 ;;
     (.call pc [v 9, v 6, v 13] 14 ;;
      (.call pr [v 1, v 11, v 9, v 13, v 6] 14 ;;
       (.set 9 (v 9 +' ((v 1 +' k 2) *' v 13)) ;;
        .set 10 (v 10 +' v 13)))))))

section

variable {lim : Limits} {P : Program} {A : H2Q3OSAddr} {c3 prA pcA d : ℕ}
  {n L h b pp ws e0 : ℕ} {ps : List (Hist n)} {μ : ℕ → ℤ} {r : Set ℤ}

/-- Facts on parent `i`. -/
theorem os4_parent (C : OS4Ctx lim P A c3 prA pcA d n L h b pp ws e0 ps μ r) (i : ℕ)
    (hi : i < ps.length) :
    Seg μ (pp+(L+2)*i) (h2Q3HistWords L ps[i]) := by
  have := os4_seg_block (a := pp) (w := L+2) ps (h2Q3HistWords L) (fun p => os4_hw_len L p)
    C.hSeg i hi
  exact this

theorem os4_prow (C : OS4Ctx lim P A c3 prA pcA d n L h b pp ws e0 ps μ r) (i : ℕ)
    (hi : i < ps.length) :
    Seg μ (pp+(L+2)*i) ((h2Q3HistWords L ps[i]).take (L+1)) := by
  have h1 := os4_parent C i hi
  rw [← List.take_append_drop (L+1) (h2Q3HistWords L ps[i]), os4_seg_append] at h1
  exact h1.1

theorem os4_mask_head (C : OS4Ctx lim P A c3 prA pcA d n L h b pp ws e0 ps μ r) (i : ℕ)
    (hi : i < ps.length) : μ (pp+(L+2)*i) = (h2Q3Mask ps[i].1 : ℤ) := by
  have h1 := os4_parent C i hi
  have := h1 0 (by simp [os4_hw_len])
  simpa [h2Q3HistWords] using this

theorem os4_round (C : OS4Ctx lim P A c3 prA pcA d n L h b pp ws e0 ps μ r) (i : ℕ)
    (hi : i < ps.length) (σ : State) (rr : Set ℤ) (hloc : σ.loc 8 = i)
    (hI : os4Inv n L h b pp ws e0 ps μ r i σ rr) :
    IEnds lim P d (os4RoundBody A.schild prA pcA) σ rr (os4Rnd c3 n L)
      (fun σ' r' => σ'.loc 8 = i ∧
        os4Inv n L h b pp ws e0 ps μ r (i+1) { σ' with loc := Function.update σ'.loc 8 ((i : ℤ)+1) } r') := by
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l9, l10, hMem, hOut, hR, hSp⟩ := hI
  obtain ⟨hs1, hs2⟩ := C.hS
  have hpi : ps[i] ∈ ps := List.getElem_mem hi
  set K := (os4Kids n h b (ps.take i)).length with hK
  set m := (buildMaskChildren (List.finRange n) ps[i].1 h b).length with hm
  have hmle : m ≤ (n+2)*2^n := os4_children_len n h b _ (C.hcard _ hpi) C.hbh C.hhn
  have hK1 : (os4Kids n h b (ps.take (i+1))).length = K+m := os4Kids_take_succ h b ps i hi
  have hKle : (os4Kids n h b (ps.take (i+1))).length ≤ (os4Kids n h b ps).length :=
    os4Kids_take_le h b ps (i+1)
  have hWs : (n+2)*2^n ≤ h2Q3OSWs n := os4_mask_len_le n
  have hcap := C.hcap
  have hdd := C.hd
  have hws := C.hws
  have hpp := C.hpp
  have hi1 : (L+2)*(i+1) ≤ (L+2)*ps.length := Nat.mul_le_mul_left _ hi
  have hi2 : (L+2)*(i+1) = (L+2)*i+(L+2) := by ring
  have hLK : (L+2)*(K+m) = (L+2)*K+(L+2)*m := by ring
  have hLK1 : (L+2)*(os4Kids n h b (ps.take (i+1))).length = (L+2)*K+(L+2)*m := by
    rw [hK1, hLK]
  have hLKle : (L+2)*(os4Kids n h b (ps.take (i+1))).length ≤ (L+2)*(os4Kids n h b ps).length :=
    Nat.mul_le_mul_left _ hKle
  have hpmem : ∀ k < L+2, σ.mem (pp+(L+2)*i+k) = μ (pp+(L+2)*i+k) := fun k hk =>
    hOut _ (Or.inr (by omega)) (Or.inl (by omega))
  have hprow : Seg σ.mem (pp+(L+2)*i) ((h2Q3HistWords L ps[i]).take (L+1)) :=
    os4_seg_congr (os4_prow C i hi) fun k hk => by
      rw [hpmem k (by simp [os4_hw_len] at hk ⊢; omega)]
  have hab : |(L : ℤ)+2| = L+2 := abs_of_nonneg (by positivity)
  have hiz : (0 : ℤ) ≤ i := by positivity
  have hw1 : (lim.space : ℤ) ≤ lim.word := hs1
  have hXz : (((L+2)*i : ℕ) : ℤ) = ((L : ℤ)+2)*i := by push_cast; ring
  set pr : ℕ := pp+(L+2)*i with hpr
  have hprsp : pr < lim.space := by omega
  have gP : (v 4 +' ((v 1 +' k 2) *' v 8)).Gives lim σ ((pr : ℕ) : ℤ) := by
    refine ⟨?_, ?_⟩
    · simp [Expr.Safe, Expr.val, Op.eval, l1, l4, hloc, abs_le, hab]; omega
    · simp [Expr.val, Op.eval, l1, l4, hloc, hpr]
  unfold os4RoundBody
  refine os4_setThen gP (reads_reg rfl) (by simp [Expr.cost, os4Rnd] <;> omega) ?_
  have hmaskv : σ.mem pr = (h2Q3Mask ps[i].1 : ℤ) := by
    rw [show pr = pp+(L+2)*i+0 by omega, hpmem 0 (by omega)]
    exact os4_mask_head C i hi
  have hprlive : ((pr : ℕ) : ℤ) ∈ rr := by
    have := C.hlive ((L+2)*i : ℕ) (by positivity) (by exact_mod_cast (by omega : (L+2)*i < (L+2)*ps.length))
    exact hR (by simpa [hpr] using this)
  have gA : (v 11).Gives lim { σ with loc := Function.update σ.loc 11 ((pr : ℕ) : ℤ) } ((pr : ℕ) : ℤ) :=
    ⟨by simp [Expr.Safe, abs_le] <;> omega, by simp [Expr.val]⟩
  have gM := lp_load_gives gA hprsp (by simpa using hmaskv)
  refine os4_setThen gM (lp_load_reads (reads_reg rfl) (by simp [Expr.val]) hprlive)
    (by simp [Expr.cost, os4Rnd] <;> omega) ?_
  have hM2 : 2 ≤ (n+2)*2^n := by
    have : 1 ≤ 2^n := Nat.one_le_two_pow
    nlinarith
  have hrowT : m*(16*(L+1)+6+80)+20 ≤ (n+2)*2^n*(16*L+120) := by
    have h1 : m*(16*(L+1)+6+80) ≤ (n+2)*2^n*(16*L+102) := Nat.mul_le_mul hmle (by omega)
    have h2 : (n+2)*2^n*(16*L+120) = (n+2)*2^n*(16*L+102)+18*((n+2)*2^n) := by ring
    omega
  have hn16 : n ≤ 16^n := by
    have := Nat.lt_two_pow_self (n := n)
    have h2 : 2^n ≤ 16^n := Nat.pow_le_pow_left (by norm_num) _
    omega
  have h16w : ((16^n : ℕ) : ℤ) ≤ lim.word := C.hw
  have hnw : (n : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hn16) h16w
  have hmk : (h2Q3Mask ps[i].1 : ℤ) < 2^n := by exact_mod_cast h2q3s2a_mask_lt _
  have h2n : ((2^n : ℕ) : ℤ) ≤ ((16^n : ℕ) : ℤ) := by
    exact_mod_cast Nat.pow_le_pow_left (by norm_num) _
  have hmkw : (h2Q3Mask ps[i].1 : ℤ) ≤ lim.word := by push_cast at h2n h16w hmk; linarith
  have hmk0 : (0 : ℤ) ≤ h2Q3Mask ps[i].1 := by positivity
  have hLKle' : (L+2)*K ≤ (L+2)*(os4Kids n h b ps).length :=
    Nat.mul_le_mul_left _ (os4Kids_take_le h b ps i)
  set ei : ℕ := e0+(L+2)*K with hei
  have heiB : ei ≤ lim.space := by omega
  have hschild := C.hch lim (d+1) n h b ps[i].1 σ.mem rr ws ei (C.hcard _ hpi) C.hbh C.hhn
    (by omega) (by omega) ⟨hs1, hs2⟩ (by omega) C.hw
  refine os4_callThen (x := 13) hschild ?_ ?_ ?_ (by omega) (by simp [Expr.cost, os4Rnd] <;> omega) ?_
  · intro e' he'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Expr.Safe, Function.update_apply, l0, l2, l3, l6, l9, hmaskv, abs_le] <;>
      omega
  · simp [Expr.val, Function.update_apply, l0, l2, l3, l6, l9, hmaskv, hei]
  · intro e' he'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl | rfl | rfl | rfl | rfl <;> exact reads_reg rfl
  intro ret μ1 r1 ⟨hret, hso1, hr1, hsp1, hseg1⟩
  have hmi : ws+m ≤ ei := by omega
  have hcopy := copy_imeets (lim := lim) (P := P) (d := d+1) (p := pcA) (src := ei) (dst := ws)
    (n := m) (μ := μ1) (r := r1) C.hcopy hw1 (by omega) (by omega) (Or.inr hmi) hsp1
  refine os4_callThen (x := 14) hcopy ?_ ?_ ?_ (by omega) (by simp [Expr.cost, copyTime, os4Rnd] <;> omega) ?_
  · intro e' he'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl | rfl <;>
      simp [Expr.Safe, Function.update_apply, l6, l9, hret, abs_le] <;> omega
  · simp [Expr.val, Function.update_apply, l6, l9, hret, hei] <;> exact hm.symm
  · intro e' he'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl | rfl <;> exact reads_reg rfl
  intro ret2 μ2 r2 ⟨hc1, hso2, hr2, hsp2⟩
  have hmsl : (h2Q3OSMasks (buildMaskChildren (List.finRange n) ps[i].1 h b)).length = m := by
    simp [h2Q3OSMasks, hm]
  have hprowl : ((h2Q3HistWords L ps[i]).take (L+1)).length = L+1 := by
    rw [List.length_take, os4_hw_len]; omega
  have hmsB : ∀ c ∈ h2Q3OSMasks (buildMaskChildren (List.finRange n) ps[i].1 h b),
      |c| ≤ lim.word := by
    intro c hc
    simp only [h2Q3OSMasks, List.mem_map] at hc
    obtain ⟨s', -, rfl⟩ := hc
    have hmk' : (h2Q3Mask s' : ℤ) < 2^n := by exact_mod_cast h2q3s2a_mask_lt _
    have hmk0' : (0 : ℤ) ≤ h2Q3Mask s' := by positivity
    rw [abs_of_nonneg hmk0']
    push_cast at h2n h16w; linarith
  have hSm2 : Seg μ2 ws (h2Q3OSMasks (buildMaskChildren (List.finRange n) ps[i].1 h b)) := by
    intro k hk
    rw [hmsl] at hk
    rw [hc1 k hk]
    exact hseg1 k (by rw [hmsl]; exact hk)
  have hSp2 : Seg μ2 pr ((h2Q3HistWords L ps[i]).take (L+1)) := by
    refine os4_seg_congr hprow fun k hk => ?_
    rw [hprowl] at hk
    rw [hso2 (pr+k) (Or.inr (by omega)), hso1 (pr+k) ⟨Or.inr (by omega), Or.inl (by omega)⟩]
  have hlp : oracleLightDenseSpan r2 (pr : ℤ) ((L : ℤ)+1) := by
    intro k hk0 hk1
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
    have := C.hlive ((L+2)*i+k) (by positivity)
      (by push_cast; have : k < L+1 := by omega
          have h3 : (L+2)*i+k < (L+2)*ps.length := by omega
          exact_mod_cast h3)
    exact hr2 (hr1 (hR (by simpa [hpr, add_assoc] using this)))
  have hrows := os4_rows_imeets (lim := lim) (P := P) (d := d+1) (p := prA) (pc := pcA) C.hrows
    C.hcopy ⟨hs1, hs2⟩ (by omega) L pr ei m ws _ _ hprowl hmsl hmsB μ2 r2 hSp2 hSm2 hlp hsp2
    (by omega) (by omega) (by omega)
  refine os4_callThen (x := 14) hrows ?_ ?_ ?_ (by omega) (by simp [Expr.cost, os4Rnd] <;> omega) ?_
  · intro e' he'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl | rfl | rfl | rfl <;>
      simp [Expr.Safe, Function.update_apply, l1, l6, l9, hret, hei, abs_le] <;> omega
  · simp [Expr.val, Function.update_apply, l1, l6, l9, hret, hei, hpr] <;> exact hm.symm
  · intro e' he'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl | rfl | rfl | rfl <;> exact reads_reg rfl
  intro ret3 μ3 r3 ⟨hseg3, hso3, hr3, hsp3⟩
  have hmz : (m : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : m ≤ lim.space)) hs1
  have hLmz : (((L+2)*m : ℕ) : ℤ) = ((L : ℤ)+2)*m := by push_cast; ring
  have hcapN : e0+(L+2)*K+(L+2)*m ≤ lim.space := by omega
  have hcapz : (e0 : ℤ)+((L : ℤ)+2)*K+((L : ℤ)+2)*m ≤ lim.space := by exact_mod_cast hcapN
  have hz0 : (0 : ℤ) ≤ ((L : ℤ)+2)*K := by positivity
  have hz1 : (0 : ℤ) ≤ ((L : ℤ)+2)*m := by positivity
  refine os4_setThen (z := ((ei+(L+2)*m : ℕ) : ℤ)) ⟨?_, ?_⟩ (reads_reg rfl)
    (by simp [Expr.cost, os4Rnd] <;> omega) ?_
  · simp [Expr.Safe, Expr.val, Op.eval, Function.update_apply, l1, l9, hret, hei, abs_le, hab, ← hm]
    omega
  · simp [Expr.val, Op.eval, Function.update_apply, l1, l9, hret, hei, ← hm]
  refine IEnds.set (e := v 10 +' v 13) ?_ (reads_reg rfl) (by simp [Expr.cost, os4Rnd] <;> omega) ?_
  · have a := Nat.le_mul_of_pos_left K (by omega : 0 < L+2)
    have b := Nat.le_mul_of_pos_left m (by omega : 0 < L+2)
    have hKm : K+m ≤ lim.space := by omega
    have hKmz : (K : ℤ)+m ≤ lim.word := le_trans (by exact_mod_cast hKm) hs1
    simp [Expr.Safe, Function.update_apply, l10, hret, abs_le, ← hm]
    omega
  beta_reduce
  have hLen3 : (os4W n L h b (ps.take i)).length = (L+2)*K := os4W_length L h b _
  have hwsm : ws+m ≤ ws+h2Q3OSWs n := by omega
  refine ⟨by simp [Function.update_apply, hloc], ?_⟩
  unfold os4Inv
  refine ⟨by simp [Function.update_apply, l0], by simp [Function.update_apply, l1],
    by simp [Function.update_apply, l2], by simp [Function.update_apply, l3],
    by simp [Function.update_apply, l4], by simp [Function.update_apply, l5],
    by simp [Function.update_apply, l6], by simp [Function.update_apply, l7], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Function.update_apply]; simp [hK1, hei, hret, ← hm]; ring
  · simp only [Function.update_apply]; simp [hK1, l10, hret, ← hm]
  · show Seg μ3 e0 (os4W n L h b (ps.take (i+1)))
    rw [os4W_take_succ L h b ps i hi, os4_seg_append, hLen3]
    refine ⟨?_, ?_⟩
    · refine os4_seg_congr hMem fun k hk => ?_
      rw [hLen3] at hk
      rw [hso3 _ (Or.inl (by omega)), hso2 _ (Or.inr (by omega)),
        hso1 _ ⟨Or.inr (by omega), Or.inl (by omega)⟩]
    · exact hseg3
  · intro z hz hz'
    show μ3 z = μ z
    have hz'' : z < e0 ∨ e0+((n+2)*2^n+(L+2)*K) ≤ z := by
      rcases hz' with h | h
      · exact Or.inl h
      · exact Or.inr (by rw [hLK1] at h; omega)
    rw [hso3 _ (by rcases hz' with h | h <;> [exact Or.inl (by omega); exact Or.inr (by rw [hLK1] at h; omega)]),
      hso2 _ (by rcases hz with h | h <;> [exact Or.inl h; exact Or.inr (by omega)]),
      hso1 _ ⟨hz, by rcases hz' with h | h <;> [exact Or.inl (by omega); exact Or.inr (by rw [hLK1] at h; omega)]⟩]
    exact hOut z hz hz''
  · exact hR.trans (hr1.trans (hr2.trans hr3))
  · intro k hk0 hk1
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
    have hk2 : k < (L+2)*K+(L+2)*m := by
      rw [hLK1] at hk1; push_cast at hk1; exact_mod_cast hk1
    by_cases hk3 : k < (L+2)*K
    · have := hSp k (by positivity) (by exact_mod_cast hk3)
      exact hr3 (hr2 (hr1 (hR.trans (fun _ h => h) |> fun _ => this |> fun h' => by exact h')))
    · have := hsp3 ((k-(L+2)*K : ℕ) : ℤ) (by positivity) (by
        have h4 : k-(L+2)*K < (L+2)*m := by omega
        rw [show ((L:ℤ)+2)*m = (((L+2)*m : ℕ) : ℤ) from by push_cast; ring]
        exact_mod_cast h4)
      convert this using 1
      have h6 : (((k-(L+2)*K : ℕ)) : ℤ) = k-(L+2)*K := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [h6, hei]; push_cast; ring
end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX4LvDone` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X4: the level procedure as an `IMeets`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {A : H2Q3OSAddr} {c3 prA pcA d : ℕ}
  {n L h b pp ws e0 : ℕ} {ps : List (Hist n)} {μ : ℕ → ℤ} {r : Set ℤ}

theorem os4_level_imeets (C : OS4Ctx lim P A c3 prA pcA d n L h b pp ws e0 ps μ r) {p : ℕ}
    (hp : P[p]? = some (os4LevelBody A.schild prA pcA)) :
    IMeets lim P p d [(n : ℤ),(L : ℤ),(h : ℤ),(b : ℤ),(pp : ℤ),(ps.length : ℤ),(ws : ℤ),(e0 : ℤ)]
      μ r (ps.length*(os4Rnd c3 n L+20)+40)
      (fun ret μ' r' => ret = (((os4Kids n h b ps).length : ℕ) : ℤ) ∧
        Seg μ' e0 (os4W n L h b ps) ∧
        (∀ z, (z < ws ∨ ws+h2Q3OSWs n ≤ z) →
          Outside e0 ((n+2)*2^n+(L+2)*(os4Kids n h b ps).length) z → μ' z = μ z) ∧ r ⊆ r' ∧
        oracleLightDenseSpan r' e0 (((L+2)*(os4Kids n h b ps).length : ℕ) : ℤ)) := by
  obtain ⟨hs1, hs2⟩ := C.hS
  refine IMeets.of_body hp ?_
  unfold os4LevelBody
  have hmul : ps.length*(os4Rnd c3 n L+20) = ps.length*(os4Rnd c3 n L+8)+12*ps.length := by ring
  have hcap := C.hcap
  have hpp := C.hpp
  have hnp : ((ps.length : ℕ) : ℤ) ≤ lim.word := by
    have : ps.length ≤ lim.space := by
      have := Nat.le_mul_of_pos_left ps.length (by omega : 0 < L+2); omega
    exact le_trans (by exact_mod_cast this) hs1
  have he0 : ((e0 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : e0 ≤ lim.space)) hs1
  refine os4_setThen (z := (e0 : ℤ)) ⟨by simp [Expr.Safe, abs_le] <;> omega, by simp [Expr.val, frame]⟩
    (reads_reg rfl) (by simp [Expr.cost, os4Rnd] <;> omega) ?_
  refine os4_setThen (z := ((0 : ℕ) : ℤ)) ⟨by simp [Expr.Safe] <;> omega, by simp [Expr.val]⟩
    (reads_reg rfl) (by simp [Expr.cost, os4Rnd] <;> omega) ?_
  refine IEnds.seq (ps.length*(os4Rnd c3 n L+8)+8)
    (Q₁ := fun σ rr => os4Inv n L h b pp ws e0 ps μ r ps.length σ rr)
    (IEnds.for (os4Inv n L h b pp ws e0 ps μ r) ps.length (os4Rnd c3 n L) ?_ ?_ ?_ ?_ hnp ?_) ?_ ?_
  · refine ⟨by simp [frame], by simp [frame], by simp [frame], by simp [frame], by simp [frame],
      by simp [frame], by simp [frame], by simp [frame], ?_, ?_, ?_, ?_, subset_rfl, ?_⟩
    · simp [os4Kids, Function.update_apply, frame]
    · simp [os4Kids, Function.update_apply, frame]
    · simp [os4W, os4_seg_nil]
    · intro z _ hz; rfl
    · intro k hk0 hk1; simp [os4Kids] at hk1; omega
  · intro j σ rr hj hloc hI
    exact os4_round C j hj σ rr hloc hI
  · intro σ rr _ hI; exact hI
  · intro j σ rr hj hloc hI
    refine ⟨by simp [Expr.Safe, abs_le], ?_, by simp [OracleNativeExpressionReads]⟩
    simp [Expr.val, hI.2.2.2.2.2.1]
  · simp [Expr.cost]; nlinarith
  · intro σ rr hI
    obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l9, l10, hMem, hOut, hR, hSp⟩ := hI
    rw [List.take_length] at l10 hMem hOut hSp
    have hKw : (((os4Kids n h b ps).length : ℕ) : ℤ) ≤ lim.word := by
      have := Nat.le_mul_of_pos_left (os4Kids n h b ps).length (by omega : 0 < L+2)
      exact le_trans (by exact_mod_cast (by omega : (os4Kids n h b ps).length ≤ lim.space)) hs1
    refine IEnds.set (e := v 10) (by simp [Expr.Safe, l10, abs_le] <;> omega) (reads_reg rfl)
      (by simp [Expr.cost]; omega) ?_
    refine ⟨by simp [Expr.val, l10], hMem, hOut, hR, hSp⟩
  · simp [Expr.cost]; omega

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX4Cat` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X4: the catalog levels as `os4W` and the cell accounting
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem os4_catalog_succ (U : UnitSpec) (t : ℕ) :
    U.catalog (t+1) = (U.catalog t).flatMap fun p =>
      (buildMaskChildren (List.finRange U.n) p.1 U.h (U.sizes (t+1))).map
        fun c => (c, p.1 :: p.2) := rfl

theorem os4_W_catalog (U : UnitSpec) (t : ℕ) :
    os4W U.n U.L U.h (U.sizes (t+1)) (U.catalog t) =
      (U.catalog (t+1)).flatMap (h2Q3HistWords U.L) := by
  rw [os4_catalog_succ, List.flatMap_assoc]
  unfold os4W
  exact List.flatMap_congr fun p _ => (os4_block U.L U.h (U.sizes (t+1)) p).symm

theorem os4_kids_catalog (U : UnitSpec) (t : ℕ) :
    (os4Kids U.n U.h (U.sizes (t+1)) (U.catalog t)).length = (U.catalog (t+1)).length := by
  rw [os4_catalog_succ]
  unfold os4Kids
  induction (U.catalog t) with
  | nil => simp
  | cons p l ih => simp [List.flatMap_cons, ih]

theorem os4_cat_card (U : UnitSpec) (t : ℕ) (ht : t ≤ U.L) (p : Hist U.n) (hp : p ∈ U.catalog t) :
    p.1.card = U.sizes t :=
  (((U.catalog_spec t ((U.hmono ht).trans U.hsize)).2 p hp).1)

/-- Cells of the first `t` levels. -/
def os4Cells (U : UnitSpec) (t : ℕ) : ℕ := ∑ s ∈ Finset.range t, (U.L+2)*(U.catalog s).length

theorem os4Cells_succ (U : UnitSpec) (t : ℕ) :
    os4Cells U (t+1) = os4Cells U t + (U.L+2)*(U.catalog t).length := by
  unfold os4Cells; rw [Finset.sum_range_succ]

theorem os4Cells_mono (U : UnitSpec) {s t : ℕ} (h : s ≤ t) : os4Cells U s ≤ os4Cells U t := by
  unfold os4Cells
  exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

theorem os4Cells_full (U : UnitSpec) : os4Cells U (U.L+1) = h2Q3OSCatCellsU U := by
  unfold os4Cells h2Q3OSCatCellsU
  rw [← Fin.sum_univ_eq_sum_range (fun s => (U.L+2)*(U.catalog s).length)]

theorem os4_cat_zero (U : UnitSpec) : U.catalog 0 = [(∅, [])] := rfl

theorem os4_words_zero (L : ℕ) (n : ℕ) :
    ([((∅ : Finset (Fin n)), ([] : List (Finset (Fin n))))].flatMap (h2Q3HistWords L)) =
      List.replicate (L+2) 0 := by
  simp [h2Q3HistWords, h2Q3Mask, List.replicate_succ, List.range_succ_eq_map]
  have : ((fun t : ℕ => (0 : ℤ)) ∘ Nat.succ) = fun _ => 0 := rfl
  rw [this, List.map_const', List.length_range]

theorem os4_flat_len {n : ℕ} (L : ℕ) (l : List (Hist n)) :
    (l.flatMap (h2Q3HistWords L)).length = (L+2)*l.length := by
  induction l with
  | nil => simp
  | cons p l ih => simp [List.flatMap_cons, os4_hw_len, ih]; ring

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX4ScInv` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X4: `scat`, definitions, context and invariant

`scat(n, L, u, ws, idx, out)`; locals `0 n, 1 L, 2 u, 3 ws, 4 idx, 5 out, 6 t, 7 e (end), 8 ptr_t,
9 |cat t|, 10 h, 11 b, 12 cnt, 13 (fill result)`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

def os4ScRound (pl : ℕ) : Stmt :=
  (.set 11 (M (v 2 +' (v 6 +' k 2))) ;;
   (.call pl [v 0, v 1, v 10, v 11, v 8, v 9, v 3, v 7] 12 ;;
    (.store (v 4 +' ((v 6 +' k 1) *' k 2)) (v 7) ;;
     (.store ((v 4 +' ((v 6 +' k 1) *' k 2)) +' k 1) (v 12) ;;
      (.set 8 (v 7) ;;
       (.set 7 (v 7 +' ((v 1 +' k 2) *' v 12)) ;;
        .set 9 (v 12)))))))

def os4ScatBody (pl pf : ℕ) : Stmt :=
  .set 10 (M (v 2)) ;;
  (.call pf [v 5, v 1 +' k 2, k 0] 13 ;;
   (.store (v 4) (v 5) ;; (.store (v 4 +' k 1) (k 1) ;;
    (.set 7 (v 5 +' (v 1 +' k 2)) ;; (.set 8 (v 5) ;; (.set 9 (k 1) ;;
      (Stmt.for 6 (v 1) (os4ScRound pl) ;; .set 0 (v 7))))))))

/-- The static hypotheses of `scat`. -/
structure OS4ScCtx (lim : Limits) (P : Program) (A : H2Q3OSAddr) (c3 prA pcA pl pf d : ℕ)
    (U : UnitSpec) (μ : ℕ → ℤ) (r : Set ℤ) (u ws idx out : ℕ) : Prop where
  hch : H2Q3OSChildSpec c3 A P
  hlevel : P[pl]? = some (os4LevelBody A.schild prA pcA)
  hrows : P[prA]? = some (os4RowsBody pcA)
  hcopy : P[pcA]? = some copyBody
  hfill : P[pf]? = some fillBody
  hS : Std lim
  hd : d+6 ≤ lim.depth
  hw : ((16^U.n : ℕ) : ℤ) ≤ lim.word
  hSegU : Seg μ u ((U.h : ℤ) :: (List.range (U.L+1)).map fun t => ((U.sizes t : ℕ) : ℤ))
  hspanU : oracleLightDenseSpan r u ((U.L+2 : ℕ) : ℤ)
  hu : u+(U.L+2) ≤ ws
  hws : ws+h2Q3OSWs U.n ≤ idx
  hidx : idx+2*(U.L+1) ≤ out
  hcap : out+h2Q3OSCatCellsU U+(U.n+2)*2^U.n ≤ lim.space

/-- The loop invariant: levels `0..t` are built. -/
def os4ScInv (U : UnitSpec) (μ : ℕ → ℤ) (r : Set ℤ) (u ws idx out : ℕ) (t : ℕ)
    (σ : State) (rr : Set ℤ) : Prop :=
  σ.loc 0 = U.n ∧ σ.loc 1 = U.L ∧ σ.loc 2 = u ∧ σ.loc 3 = ws ∧ σ.loc 4 = idx ∧ σ.loc 5 = out ∧
  σ.loc 10 = U.h ∧
  σ.loc 7 = ((out+os4Cells U (t+1) : ℕ) : ℤ) ∧ σ.loc 8 = ((out+os4Cells U t : ℕ) : ℤ) ∧
  σ.loc 9 = (((U.catalog t).length : ℕ) : ℤ) ∧
  (∀ s ≤ t, Seg σ.mem (idx+2*s) [((out+os4Cells U s : ℕ) : ℤ), (((U.catalog s).length : ℕ) : ℤ)] ∧
    Seg σ.mem (out+os4Cells U s) ((U.catalog s).flatMap (h2Q3HistWords U.L))) ∧
  (∀ z, (z < ws ∨ ws+h2Q3OSWs U.n ≤ z) →
    (z < idx ∨ idx+2*(U.L+1) ≤ z) →
    (z < out ∨ out+os4Cells U (t+1)+(U.n+2)*2^U.n ≤ z) → σ.mem z = μ z) ∧
  r ⊆ rr ∧ oracleLightDenseSpan rr idx ((2*(t+1) : ℕ) : ℤ) ∧
  (∀ s ≤ t, oracleLightDenseSpan rr (out+os4Cells U s) (((U.L+2)*(U.catalog s).length : ℕ) : ℤ))

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX4ScRound` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X4: one level of `scat`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- Time of one `scat` round. -/
def os4ScRnd (c3 n L : ℕ) : ℕ := (n+2)^L*2^n*(os4Rnd c3 n L+20)+300

section

variable {lim : Limits} {P : Program} {A : H2Q3OSAddr} {c3 prA pcA pl pf d : ℕ}
  {U : UnitSpec} {μ : ℕ → ℤ} {r : Set ℤ} {u ws idx out : ℕ}

theorem os4_sc_round (C : OS4ScCtx lim P A c3 prA pcA pl pf d U μ r u ws idx out) (t : ℕ)
    (ht : t < U.L) (σ : State) (rr : Set ℤ) (hloc : σ.loc 6 = t)
    (hI : os4ScInv U μ r u ws idx out t σ rr) :
    IEnds lim P d (os4ScRound pl) σ rr (os4ScRnd c3 U.n U.L)
      (fun σ' r' => σ'.loc 6 = t ∧
        os4ScInv U μ r u ws idx out (t+1) { σ' with loc := Function.update σ'.loc 6 ((t : ℤ)+1) } r') := by
  obtain ⟨l0, l1, l2, l3, l4, l5, l10, l7, l8, l9, hA, hB, hR, hSp, hSl⟩ := hI
  obtain ⟨hs1, hs2⟩ := C.hS
  have hdd := C.hd
  have hcap := C.hcap
  have hws := C.hws
  have hidx := C.hidx
  have hu := C.hu
  have ht1 : t+1 ≤ U.L := ht
  have hszh : U.sizes (t+1) ≤ U.h := (U.hmono ht1).trans U.hsize
  have hszt : U.sizes t ≤ U.sizes (t+1) := U.hmono (Nat.le_succ t)
  set pp : ℕ := out+os4Cells U t with hpp
  set e0 : ℕ := out+os4Cells U (t+1) with he0
  have hc1 : os4Cells U (t+1) = os4Cells U t + (U.L+2)*(U.catalog t).length := os4Cells_succ U t
  have hc2 : os4Cells U (t+2) = os4Cells U (t+1) + (U.L+2)*(U.catalog (t+1)).length :=
    os4Cells_succ U (t+1)
  have hc3 : os4Cells U (t+2) ≤ os4Cells U (U.L+1) := os4Cells_mono U (by omega)
  rw [os4Cells_full] at hc3
  have hK1 : (os4Kids U.n U.h (U.sizes (t+1)) (U.catalog t)).length = (U.catalog (t+1)).length :=
    os4_kids_catalog U t
  have hlen : (U.catalog t).length ≤ (U.n+2)^U.L*2^U.n := by
    have := h2Q3S_cat_len U t ht.le
    exact this.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) ht.le))
  -- the size cell
  have hsz : σ.mem (u+(t+2)) = ((U.sizes (t+1) : ℕ) : ℤ) := by
    rw [hB _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]
    have := C.hSegU (t+2) (by simp; omega)
    simpa using this
  have hszlive : ((u+(t+2) : ℕ) : ℤ) ∈ rr := by
    have := C.hspanU (t+2 : ℕ) (by positivity) (by push_cast; omega)
    exact hR (by simpa using this)
  have hab : |(U.L : ℤ)+2| = U.L+2 := abs_of_nonneg (by positivity)
  have ht0 : (0 : ℤ) ≤ t := by positivity
  have gA : (v 2 +' (v 6 +' k 2)).Gives lim σ ((u+(t+2) : ℕ) : ℤ) := by
    refine ⟨?_, ?_⟩
    · simp [Expr.Safe, Expr.val, Op.eval, l2, hloc, abs_le]; omega
    · simp [Expr.val, Op.eval, l2, hloc]
  have gM := lp_load_gives gA (by omega : u+(t+2) < lim.space) hsz
  unfold os4ScRound
  refine os4_setThen gM (lp_load_reads (reads_reg rfl) (by simp [Expr.val, Op.eval, l2, hloc])
    hszlive) (by simp [Expr.cost, os4ScRnd] <;> omega) ?_
  have hcard : ∀ p ∈ U.catalog t, p.1.card ≤ U.sizes (t+1) := fun p hp =>
    (os4_cat_card U t ht.le p hp).le.trans hszt
  have C' : OS4Ctx lim P A c3 prA pcA (d+1) U.n U.L U.h (U.sizes (t+1)) pp ws e0 (U.catalog t) σ.mem rr :=
    ⟨C.hch, C.hrows, C.hcopy, ⟨hs1, hs2⟩, by omega, C.hw, hcard, hszh, U.hh, (hA t le_rfl).2,
      hSl t le_rfl, by omega, by omega, by rw [hK1]; omega⟩
  have hlev := os4_level_imeets (p := pl) C' C.hlevel
  have hT' : (U.catalog t).length*(os4Rnd c3 U.n U.L+20) ≤
      (U.n+2)^U.L*2^U.n*(os4Rnd c3 U.n U.L+20) := Nat.mul_le_mul_right _ hlen
  have hnw : ((U.n : ℕ) : ℤ) ≤ lim.word := by
    have : U.n ≤ 16^U.n := by
      have := Nat.lt_two_pow_self (n := U.n)
      have h2 : 2^U.n ≤ 16^U.n := Nat.pow_le_pow_left (by norm_num) _
      omega
    exact le_trans (by exact_mod_cast this) C.hw
  have hLw : ((U.L : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : U.L ≤ lim.space)) hs1
  refine os4_callThen (x := 12) hlev ?_ ?_ ?_ (by omega) (by simp [Expr.cost, os4ScRnd] <;> omega) ?_
  · intro e' he'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Expr.Safe, Function.update_apply, l0, l1, l3, l7, l8, l9, l10, hsz, abs_le] <;> omega
  · simp [Expr.val, Function.update_apply, l0, l1, l3, l7, l8, l9, l10, hsz, hpp, he0]
  · intro e' he'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact reads_reg rfl
  intro ret μ1 r1 ⟨hret, hseg1, hout1, hr1, hsp1⟩
  rw [os4_W_catalog] at hseg1
  rw [hK1] at hret hout1 hsp1
  have hKt : (U.catalog (t+1)).length ≤ (U.n+2)^U.L*2^U.n := by
    have := h2Q3S_cat_len U (t+1) ht1
    exact this.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) ht1))
  have hKw : (((U.catalog (t+1)).length : ℕ) : ℤ) ≤ lim.word := by
    have : (U.catalog (t+1)).length ≤ lim.space := by
      have := Nat.le_mul_of_pos_left (U.catalog (t+1)).length (by omega : 0 < U.L+2); omega
    exact le_trans (by exact_mod_cast this) hs1
  have habt : |(t:ℤ)+1| = t+1 := abs_of_nonneg (by positivity)
  set a1 : ℕ := idx+2*(t+1) with ha1
  have ha1l : a1+1 < lim.space := by omega
  have gS1 : (v 4 +' ((v 6 +' k 1) *' k 2)).Gives lim
      ⟨Function.update (Function.update σ.loc 11 ((U.sizes (t+1) : ℕ) : ℤ)) 12 ret, μ1⟩ (a1 : ℤ) := by
    refine ⟨?_, ?_⟩
    · simp [Expr.Safe, Expr.val, Op.eval, Function.update_apply, l4, hloc, abs_le, habt]; omega
    · simp [Expr.val, Op.eval, Function.update_apply, l4, hloc, ha1]; ring
  have hT1 : os4ScRnd c3 U.n U.L = (U.n+2)^U.L*2^U.n*(os4Rnd c3 U.n U.L+20)+300 := rfl
  refine os4_storeThen (b := a1) (z := (e0 : ℤ)) gS1 ⟨by simp [Expr.Safe], by
    simp [Expr.val, Function.update_apply, l7]⟩ (by omega) (reads_reg rfl) (reads_reg rfl)
    (by simp [Expr.cost] <;> omega) ?_
  have gS2 : ((v 4 +' ((v 6 +' k 1) *' k 2)) +' k 1).Gives lim
      ⟨Function.update (Function.update σ.loc 11 ((U.sizes (t+1) : ℕ) : ℤ)) 12 ret,
        Function.update μ1 a1 (e0 : ℤ)⟩ ((a1+1 : ℕ) : ℤ) := by
    refine ⟨?_, ?_⟩
    · simp [Expr.Safe, Expr.val, Op.eval, Function.update_apply, l4, hloc, abs_le, habt]; omega
    · simp [Expr.val, Op.eval, Function.update_apply, l4, hloc, ha1]; ring
  refine os4_storeThen (b := a1+1) (z := ret) gS2 ⟨by simp [Expr.Safe], by
    simp [Expr.val, Function.update_apply]⟩ (by omega) (reads_reg rfl) (reads_reg rfl)
    (by simp [Expr.cost] <;> omega) ?_
  set M2 : ℕ → ℤ := Function.update (Function.update μ1 a1 (e0 : ℤ)) (a1+1) ret with hM2
  have hM2a : ∀ z, z ≠ a1 → z ≠ a1+1 → M2 z = μ1 z := fun z h1 h2 => by
    simp [hM2, Function.update_apply, h1, h2]
  have hM2b : M2 a1 = e0 := by simp [hM2, Function.update_apply]
  have hM2c : M2 (a1+1) = ret := by simp [hM2, Function.update_apply]
  have hflat : ∀ s, ((U.catalog s).flatMap (h2Q3HistWords U.L)).length = (U.L+2)*(U.catalog s).length :=
    fun s => os4_flat_len U.L _
  have hmono : ∀ s ≤ t, os4Cells U (s+1) ≤ os4Cells U (t+1) := fun s hs =>
    os4Cells_mono U (by omega)
  have hcs : ∀ s, os4Cells U (s+1) = os4Cells U s + (U.L+2)*(U.catalog s).length :=
    fun s => os4Cells_succ U s
  have hm1 : ∀ z, (z < ws ∨ ws+h2Q3OSWs U.n ≤ z) → (z < e0 ∨ e0+(U.n+2)*2^U.n+(U.L+2)*(U.catalog (t+1)).length ≤ z) →
      μ1 z = σ.mem z := fun z h1 h2 => hout1 z h1 (by rcases h2 with h | h <;> [exact Or.inl h; exact Or.inr (by omega)])
  refine os4_setThen (z := (e0:ℤ)) ⟨by simp [Expr.Safe], by simp [Expr.val, l7]⟩ (reads_reg rfl)
    (by simp [Expr.cost] <;> omega) ?_
  refine os4_setThen (z := ((e0+(U.L+2)*(U.catalog (t+1)).length : ℕ) : ℤ)) ⟨?_, ?_⟩ (reads_reg rfl)
    (by simp [Expr.cost] <;> omega) ?_
  · have hcN : e0 + (U.L+2)*(U.catalog (t+1)).length ≤ lim.space := by omega
    have hcZ : (e0 : ℤ) + ((U.L : ℤ)+2)*((U.catalog (t+1)).length : ℕ) ≤ lim.word := by
      have := le_trans (by exact_mod_cast hcN : ((e0 + (U.L+2)*(U.catalog (t+1)).length : ℕ) : ℤ) ≤ lim.space) hs1
      push_cast at this; exact this
    have hp0 : (0 : ℤ) ≤ ((U.L : ℤ)+2)*((U.catalog (t+1)).length : ℕ) := by positivity
    simp [Expr.Safe, Expr.val, Op.eval, Function.update_apply, l1, l7, hret, abs_le, hab]
    refine ⟨?_, ?_⟩ <;> omega
  · simp [Expr.val, Op.eval, Function.update_apply, l1, hret, l7]
  refine IEnds.set (e := v 12) (by simp [Expr.Safe, abs_le] <;> omega) (reads_reg rfl)
    (by simp [Expr.cost]; omega) ?_
  have hf1 : ∀ z, z < a1 → (z < ws ∨ ws+h2Q3OSWs U.n ≤ z) → z < e0 := fun z h1 h2 => by omega
  have hc2' : os4Cells U (t+1+1) = os4Cells U (t+1) + (U.L+2)*(U.catalog (t+1)).length := hc2
  have hbase : ∀ z, z < ws ∨ ws+h2Q3OSWs U.n ≤ z → z < a1 → M2 z = σ.mem z := fun z h2 h1 => by
    rw [hM2a z (by omega) (by omega), hm1 z h2 (Or.inl (by omega))]
  refine ⟨by simp [Function.update_apply, hloc], ?_⟩
  unfold os4ScInv
  refine ⟨by simp [Function.update_apply, l0], by simp [Function.update_apply, l1],
    by simp [Function.update_apply, l2], by simp [Function.update_apply, l3],
    by simp [Function.update_apply, l4], by simp [Function.update_apply, l5],
    by simp [Function.update_apply, l10], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Function.update_apply]; simp [l7, hret, l1, he0, hc2]; ring
  · simp [Function.update_apply, he0]
  · simp [Function.update_apply, hret]
  · intro s hs
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hs) with hs | rfl
    · have hs' : s ≤ t := by omega
      obtain ⟨hA1, hA2⟩ := hA s hs'
      have hc := hcs s
      have hcm := hmono s hs'
      refine ⟨?_, ?_⟩
      · refine os4_seg_congr hA1 fun k hk => ?_
        simp at hk
        show M2 _ = σ.mem _
        rw [hbase _ (Or.inr (by omega)) (by omega)]
      · refine os4_seg_congr hA2 fun k hk => ?_
        rw [hflat] at hk
        show M2 _ = σ.mem _
        rw [hM2a _ (by omega) (by omega), hm1 _ (Or.inr (by omega)) (Or.inl (by omega))]
    · refine ⟨?_, ?_⟩
      · show Seg M2 (idx+2*(t+1)) [((out+os4Cells U (t+1) : ℕ) : ℤ), (((U.catalog (t+1)).length : ℕ) : ℤ)]
        rw [← ha1, os4_seg_cons, os4_seg_cons]
        exact ⟨hM2b, hM2c.trans hret, os4_seg_nil⟩
      · refine os4_seg_congr hseg1 fun k hk => ?_
        rw [hflat] at hk
        show M2 _ = μ1 _
        rw [hM2a _ (by omega) (by omega)]
  · intro z h1 h2 h3
    show M2 z = μ z
    have hz1 : z ≠ a1 := by omega
    have hz2 : z ≠ a1+1 := by omega
    rw [hM2a z hz1 hz2, hm1 z h1 (by rcases h3 with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])]
    exact hB z h1 h2 (by rcases h3 with h | h <;> [exact Or.inl h; exact Or.inr (by omega)])
  · intro x hx
    exact Or.inr (Or.inr (hr1 (hR hx)))
  · intro i hi0 hi1
    have hi1' : i < ((2*(t+1+1) : ℕ) : ℤ) := hi1
    obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hi0
    have hi2 : i < 2*(t+1+1) := by exact_mod_cast hi1'
    by_cases hi3 : i < 2*(t+1)
    · have := hSp (i : ℤ) (by positivity) (by exact_mod_cast hi3)
      exact Or.inr (Or.inr (hr1 this))
    · have : i = 2*(t+1) ∨ i = 2*(t+1)+1 := by omega
      rcases this with rfl | rfl
      · exact Or.inr (Or.inl (by simp [ha1]))
      · exact Or.inl (by simp [ha1]; ring)
  · intro s hs
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hs) with hs | rfl
    · intro i hi0 hi1
      exact Or.inr (Or.inr (hr1 (hSl s (by omega) i hi0 hi1)))
    · intro i hi0 hi1
      have := hsp1 i hi0 hi1
      exact Or.inr (Or.inr (by simpa [he0] using this))
end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX4ScMain` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X4: `scat` as an `IMeets`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- Time of `scat`. -/
def os4ScT (c3 n L : ℕ) : ℕ := 13*(L+2)+6 + L*(os4ScRnd c3 n L+8) + 100

section

variable {lim : Limits} {P : Program} {A : H2Q3OSAddr} {c3 prA pcA pl pf d : ℕ}
  {U : UnitSpec} {μ : ℕ → ℤ} {r : Set ℤ} {u ws idx out : ℕ} {p : ℕ}

theorem os4_sc_imeets (C : OS4ScCtx lim P A c3 prA pcA pl pf d U μ r u ws idx out)
    (hp : P[p]? = some (os4ScatBody pl pf)) :
    IMeets lim P p d [(U.n : ℤ),(U.L : ℤ),(u : ℤ),(ws : ℤ),(idx : ℤ),(out : ℤ)] μ r
      (os4ScT c3 U.n U.L)
      (fun ret μ' r' => ret = ((out+h2Q3OSCatCellsU U : ℕ) : ℤ) ∧
        (∀ s ≤ U.L, Seg μ' (idx+2*s) [((out+os4Cells U s : ℕ) : ℤ), (((U.catalog s).length : ℕ) : ℤ)] ∧
          Seg μ' (out+os4Cells U s) ((U.catalog s).flatMap (h2Q3HistWords U.L))) ∧
        (∀ z, (z < ws ∨ ws+h2Q3OSWs U.n ≤ z) →
          (z < idx ∨ idx+2*(U.L+1) ≤ z) →
          (z < out ∨ out+os4Cells U (U.L+1)+(U.n+2)*2^U.n ≤ z) → μ' z = μ z) ∧
        r ⊆ r' ∧ oracleLightDenseSpan r' idx ((2*(U.L+1) : ℕ) : ℤ) ∧
        (∀ s ≤ U.L, oracleLightDenseSpan r' (out+os4Cells U s) (((U.L+2)*(U.catalog s).length : ℕ) : ℤ))) := by
  obtain ⟨hs1, hs2⟩ := C.hS
  have hdd := C.hd
  have hcap := C.hcap
  have hws := C.hws
  have hidx := C.hidx
  have hu := C.hu
  have hcf := os4Cells_full U
  have hc0 : os4Cells U 0 = 0 := by simp [os4Cells]
  have hc1 : os4Cells U 1 = U.L+2 := by
    rw [os4Cells_succ, hc0, os4_cat_zero]; simp
  refine IMeets.of_body hp ?_
  unfold os4ScatBody
  have hu0 : μ u = U.h := by have := C.hSegU 0 (by simp); simpa using this
  have hul : (u : ℤ) ∈ r := by simpa using C.hspanU 0 le_rfl (by push_cast; omega)
  have hlw : ((out : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : out ≤ lim.space)) hs1
  have hLw : ((U.L+2 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : U.L+2 ≤ lim.space)) hs1
  have hnw : ((U.n : ℕ) : ℤ) ≤ lim.word := by
    have : U.n ≤ 16^U.n := by
      have := Nat.lt_two_pow_self (n := U.n)
      have h2 : 2^U.n ≤ 16^U.n := Nat.pow_le_pow_left (by norm_num) _
      omega
    exact le_trans (by exact_mod_cast this) C.hw
  have hc1' : os4Cells U 1 ≤ h2Q3OSCatCellsU U := hcf ▸ os4Cells_mono U (by omega)
  have hfill := fill_imeets (d := d+1) (p := pf) (dst := out) (n := U.L+2) (x := 0) (μ := μ) (r := r)
    C.hfill hs1 (by omega)
  have hidxw : (idx : ℤ) + 1 ≤ lim.word := le_trans (by exact_mod_cast (by omega : idx+1 ≤ lim.space)) hs1
  have hLz : (0 : ℤ) ≤ U.L := by positivity
  refine os4_setThen (z := (U.h : ℤ))
    (lp_load_gives (e := v 2) (addr := u) ⟨by simp [Expr.Safe, frame, abs_le] <;> omega, by simp [Expr.val, frame]⟩
      (by omega) (by simp [frame, hu0])) (lp_load_reads (addr := u) (reads_reg rfl) (by simp [Expr.val, frame]) (by simpa using hul))
    (by simp [Expr.cost, os4ScT] <;> omega) ?_
  refine os4_callThen (x := 13) hfill ?_ ?_ ?_ (by omega) (by simp [Expr.cost, os4ScT] <;> omega) ?_
  · intro e' he'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl | rfl <;> simp [Expr.Safe, Function.update_apply, frame, abs_le] <;> omega
  · simp [Expr.val, Function.update_apply, frame]
  · intro e' he'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl | rfl <;> exact reads_reg rfl
  intro ret μf rf ⟨hfv, hso, hrf, hspf⟩
  have hoz : (out : ℤ) ≤ lim.word := hlw
  refine os4_storeThen (b := idx) (z := (out : ℤ))
    ⟨by simp [Expr.Safe, Function.update_apply, frame, abs_le] <;> omega, by simp [Expr.val, Function.update_apply, frame]⟩
    ⟨by simp [Expr.Safe, Function.update_apply, frame, abs_le] <;> omega, by simp [Expr.val, Function.update_apply, frame]⟩
    (by omega) (reads_reg rfl) (reads_reg rfl) (by simp [Expr.cost, os4ScT] <;> omega) ?_
  refine os4_storeThen (b := idx+1) (z := ((1 : ℕ) : ℤ))
    ⟨by simp [Expr.Safe, Function.update_apply, frame, abs_le] <;> omega, by simp [Expr.val, Op.eval, Function.update_apply, frame]⟩
    ⟨by simp [Expr.Safe] <;> omega, by simp [Expr.val]⟩
    (by omega) (reads_reg rfl) (reads_reg rfl) (by simp [Expr.cost, os4ScT] <;> omega) ?_
  refine os4_setThen (z := ((out+(U.L+2) : ℕ) : ℤ))
    ⟨by simp [Expr.Safe, Function.update_apply, frame, abs_le] <;> omega, by simp [Expr.val, Op.eval, Function.update_apply, frame]⟩
    (reads_reg rfl) (by simp [Expr.cost, os4ScT] <;> omega) ?_
  refine os4_setThen (z := (out : ℤ)) ⟨by simp [Expr.Safe, Function.update_apply, frame] <;> omega,
    by simp [Expr.val, Function.update_apply, frame]⟩ (reads_reg rfl) (by simp [Expr.cost, os4ScT] <;> omega) ?_
  refine os4_setThen (z := ((1 : ℕ) : ℤ)) ⟨by simp [Expr.Safe] <;> omega, by simp [Expr.val]⟩
    (reads_reg rfl) (by simp [Expr.cost, os4ScT] <;> omega) ?_
  have hc1'' : os4Cells U (0+1) = U.L+2 := hc1
  have hLzw : ((U.L : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : U.L ≤ lim.space)) hs1
  refine IEnds.seq (U.L*(os4ScRnd c3 U.n U.L+8)+8)
    (Q₁ := fun σ rr => os4ScInv U μ r u ws idx out U.L σ rr)
    (IEnds.for (os4ScInv U μ r u ws idx out) U.L (os4ScRnd c3 U.n U.L) ?_ ?_ ?_ ?_ hLzw ?_) ?_ ?_
  · refine ⟨by simp [Function.update_apply, frame], by simp [Function.update_apply, frame],
      by simp [Function.update_apply, frame], by simp [Function.update_apply, frame],
      by simp [Function.update_apply, frame], by simp [Function.update_apply, frame],
      by simp [Function.update_apply, frame], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Function.update_apply, frame, hc1]
    · simp [Function.update_apply, frame, hc0]
    · simp [Function.update_apply, frame, os4_cat_zero]
    · intro s hs
      obtain rfl : s = 0 := Nat.le_zero.mp hs
      refine ⟨?_, ?_⟩
      · show Seg (Function.update (Function.update μf idx (out : ℤ)) (idx+1) ((1 : ℕ) : ℤ)) (idx+2*0) _
        rw [os4_cat_zero, hc0, Nat.mul_zero, Nat.add_zero, os4_seg_cons, os4_seg_cons]
        refine ⟨by simp [Function.update_apply], by simp [Function.update_apply], os4_seg_nil⟩
      · show Seg (Function.update (Function.update μf idx (out : ℤ)) (idx+1) ((1 : ℕ) : ℤ)) (out+os4Cells U 0) _
        rw [os4_cat_zero, hc0, Nat.add_zero, os4_words_zero]
        intro i hi
        simp only [List.length_replicate] at hi
        simp [Function.update_apply, hfv i hi, show out+i ≠ idx by omega, show out+i ≠ idx+1 by omega]
    · intro z h1 h2 h3
      show Function.update (Function.update μf idx (out : ℤ)) (idx+1) ((1 : ℕ) : ℤ) z = μ z
      rw [hc1''] at h3
      simp only [Function.update_apply]
      rw [if_neg (by omega), if_neg (by omega)]
      exact hso z (by omega)
    · intro x hx
      exact Or.inr (Or.inr (hrf hx))
    · intro i hi0 hi1
      have hi2 : i < 2 := by exact_mod_cast hi1
      obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hi0
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · exact Or.inr (Or.inl (by simp))
      · exact Or.inl (by simp)
    · intro s hs
      obtain rfl : s = 0 := Nat.le_zero.mp hs
      intro i hi0 hi1
      exact Or.inr (Or.inr (by simpa [hc0] using hspf i hi0 (by simpa [os4_cat_zero] using hi1)))
  · intro j σ rr hj hloc hI
    exact os4_sc_round C j hj σ rr hloc hI
  · intro σ rr _ hI; exact hI
  · intro j σ rr hj hloc hI
    refine ⟨by simp [Expr.Safe, abs_le] <;> omega, ?_, by simp [OracleNativeExpressionReads]⟩
    simp [Expr.val, hI.2.1]
  · simp [Expr.cost]; nlinarith
  · intro σ rr hI
    obtain ⟨l0, l1, l2, l3, l4, l5, l10, l7, l8, l9, hA, hB, hR, hSp, hSl⟩ := hI
    refine IEnds.set (e := v 7) (by simp [Expr.Safe, l7, abs_le] <;> omega) (reads_reg rfl)
      (by simp [Expr.cost, os4ScT]; omega) ?_
    exact ⟨by simp [Function.update_apply, Expr.val, l7, hcf], hA, hB, hR, hSp, hSl⟩
  · simp [Expr.cost, os4ScT]; omega

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX4ScCost` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X4: the time of `scat` against `h2Q3OSCatW`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem os4_sc_poly (c L R Y : ℕ) (hY : 1 ≤ Y) (hR : R ≤ Y*(16*c+16*L+856)) :
    13*(L+2)+6+L*(R+8)+100 ≤ (16*c+1000)*((L+2)^2*Y) := by
  have h1 : L*(R+8) ≤ L*(Y*(16*c+16*L+864)) :=
    Nat.mul_le_mul_left _ (by nlinarith)
  have h2 : 13*(L+2)+106 ≤ (13*L+132)*Y := by nlinarith
  have h3 : (13*L+132)*Y + L*(Y*(16*c+16*L+864)) ≤ (16*c+1000)*((L+2)^2*Y) := by
    have : 13*L+132 + L*(16*c+16*L+864) ≤ (16*c+1000)*(L+2)^2 := by nlinarith [Nat.zero_le (c*L), Nat.zero_le (L*L)]
    calc (13*L+132)*Y + L*(Y*(16*c+16*L+864)) = (13*L+132+L*(16*c+16*L+864))*Y := by ring
      _ ≤ (16*c+1000)*(L+2)^2*Y := Nat.mul_le_mul_right _ this
      _ = _ := by ring
  omega

theorem os4_sc_time (c3 n L : ℕ) : os4ScT c3 n L ≤ (16*c3+1000)*h2Q3OSCatW n L := by
  have hB1 : (n+2)*2^n ≤ (n+2)^2*8^n := by
    have : 2^n ≤ 8^n := Nat.pow_le_pow_left (by norm_num) _
    have h2 : 2^n ≤ (n+2)*8^n := this.trans (Nat.le_mul_of_pos_left _ (by omega))
    calc (n+2)*2^n ≤ (n+2)*((n+2)*8^n) := Nat.mul_le_mul_left _ h2
      _ = _ := by ring
  have hX : 1 ≤ (n+2)^L*2^n := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hB : 1 ≤ (n+2)^2*8^n := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hY : (n+2)^L*2^n*((n+2)^2*8^n) = (n+2)^(L+2)*16^n := by
    rw [show (16:ℕ)^n = 2^n*8^n by rw [← mul_pow]; norm_num, pow_add]; ring
  have hCW : h2Q3OSCatW n L = (L+2)^2*((n+2)^L*2^n*((n+2)^2*8^n)) := by
    rw [hY]; unfold h2Q3OSCatW; ring
  set X := (n+2)^L*2^n
  set B := (n+2)^2*8^n
  have hRn : os4Rnd c3 n L + 20 ≤ B*(16*c3+16*L+556) := by
    unfold os4Rnd h2Q3OSChildW
    have e1 : (n+2)*2^n*(16*L+120) ≤ B*(16*L+120) := Nat.mul_le_mul_right _ hB1
    have e2 : 16*((n+2)*2^n) ≤ 16*B := by omega
    have e3 : 420 ≤ 420*B := by nlinarith
    have e4 : c3*(16*(n+2)^2*8^n) = B*(16*c3) := by simp only [B]; ring
    nlinarith
  have hS : os4ScRnd c3 n L ≤ (X*B)*(16*c3+16*L+856) := by
    have hd : os4ScRnd c3 n L = X*(os4Rnd c3 n L+20)+300 := rfl
    rw [hd]
    have : X*(os4Rnd c3 n L+20) ≤ X*(B*(16*c3+16*L+556)) := Nat.mul_le_mul_left _ hRn
    have hXB : 1 ≤ X*B := by nlinarith
    have e : X*(B*(16*c3+16*L+556)) = X*B*(16*c3+16*L+556) := by ring
    have e2 : 300 ≤ X*B*300 := by nlinarith
    have e3 : X*B*(16*c3+16*L+856) = X*B*(16*c3+16*L+556) + X*B*300 := by ring
    omega
  rw [hCW]
  exact os4_sc_poly c3 L _ (X*B) (by nlinarith) hS

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX4Done` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X4: `h2q3os_x4_scat_done`

Library `[scat, level, rows, copy, fill]` at `A.scat = base`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The library of `scat`. -/
def h2q3osx4Lib (A : H2Q3OSAddr) : Program :=
  [os4ScatBody (A.scat+1) (A.scat+4), os4LevelBody A.schild (A.scat+2) (A.scat+3),
    os4RowsBody (A.scat+3), copyBody, fillBody]

theorem h2q3os_x4_scat_done : type_of% @h2q3os_x4_scat := by
  intro c3
  refine ⟨16*c3+1000, ⟨⟨h2q3osx4Lib, 5, fun A => rfl, fun _ => 0, ?_⟩⟩⟩
  intro A P base hown hinst hneed
  have hA : A.scat = base := by simpa using hown 0
  have h0 := hinst 0 (by simp [h2q3osx4Lib])
  have h1 := hinst 1 (by simp [h2q3osx4Lib])
  have h2 := hinst 2 (by simp [h2q3osx4Lib])
  have h3 := hinst 3 (by simp [h2q3osx4Lib])
  have h4 := hinst 4 (by simp [h2q3osx4Lib])
  simp only [h2q3osx4Lib, List.getElem?_cons_zero, List.getElem?_cons_succ, add_zero, hA] at h0 h1 h2 h3 h4
  intro lim d U μ r u ws idx out hSeg hspan hu hws hidx hcap hS hd hw
  have C : OS4ScCtx lim P A c3 (base+2) (base+3) (base+1) (base+4) d U μ r u ws idx out :=
    ⟨hneed, h1, h2, h3, h4, hS, hd, hw, hSeg, by simpa using hspan, hu, hws, hidx, hcap⟩
  rw [hA]
  refine (os4_sc_imeets C h0).mono (os4_sc_time c3 U.n U.L) ?_
  rintro ret μ' r' ⟨hret, hAA, hBB, hRR, hSp, hSl⟩
  have hcf := os4Cells_full U
  refine ⟨out+h2Q3OSCatCellsU U, hret, by omega, le_rfl, ?_, hRR, by simpa using hSp, ?_⟩
  · intro y ⟨h1, h2, h3⟩
    rw [hcf] at hBB
    exact hBB y h1 h2 h3
  · intro t
    have ht : t.val ≤ U.L := by omega
    have hc : os4Cells U (t.val+1) ≤ h2Q3OSCatCellsU U := hcf ▸ os4Cells_mono U (by omega)
    have hc2 := os4Cells_succ U t.val
    refine ⟨out+os4Cells U t.val, (hAA t.val ht).1, (hAA t.val ht).2, by omega, by omega, ?_⟩
    simpa using hSl t.val ht

end
end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2q3os_x4_scat_done

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5ReqShell` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the shell masks of a path are the masks of `U.shell`
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

theorem osx5r_hw_level {n : ℕ} (L : ℕ) (p : Hist n) (t : ℕ) (ht : t ≤ L) :
    h2q3s2aHw L p (L-t) = (h2Q3Mask (histLevel L p t) : ℤ) := by
  rcases Nat.eq_or_lt_of_le ht with rfl | hlt
  · simp [histLevel, h2q3s2a_hw_zero]
  · have e : L - t = (L-t-1)+1 := by omega
    rw [e, h2q3s2a_hw_succ L p _ (by omega)]
    simp only [histLevel, if_neg (show t ≠ L by omega)]
    congr 3; omega

/-- The shell masks, from the words of the path. -/
theorem osx5r_shmask (U : UnitSpec) (q : Word U.n) (p : Hist U.n) (hfp : U.fullPath q = some p)
    (μ0 : ℕ → ℤ) (path : ℕ) (hw : ∀ k, k < U.L+2 → μ0 (path+k) = h2q3s2aHw U.L p k)
    (d : Fin (U.L+1)) :
    osx5ShMask μ0 U.L path (h2Q3Mask (privSet q)) d.val = h2Q3Mask (U.shell q d) := by
  obtain ⟨hmem, hsub⟩ := U.fullPath_spec hfp
  have hs : U.sizes U.L ≤ U.h := U.hsize
  unfold osx5ShMask UnitSpec.shell
  rw [hfp]
  simp only
  by_cases hd : d.val < U.L
  · rw [if_pos hd, if_pos hd]
    have e1 : μ0 (path+(U.L-d.val-1)) = (h2Q3Mask (histLevel U.L p (d.val+1)) : ℤ) := by
      rw [hw _ (by omega), show U.L-d.val-1 = U.L-(d.val+1) by omega,
        osx5r_hw_level U.L p _ (by omega)]
    have e2 : μ0 (path+(U.L-d.val)) = (h2Q3Mask (histLevel U.L p d.val) : ℤ) := by
      rw [hw _ (by omega), osx5r_hw_level U.L p _ (by omega)]
    rw [e1, e2]
    have hm := U.histLevel_mono hs hmem (a := d.val) (b := d.val+1) (by omega) (by omega)
    have := h2q3s2a_mask_sdiff hm
    simp only [Int.toNat_natCast]
    omega
  · rw [if_neg hd, if_neg hd]
    have e0 : μ0 path = (h2Q3Mask p.1 : ℤ) := by
      have := hw 0 (by omega)
      rw [add_zero] at this
      rw [this, h2q3s2a_hw_zero]
    rw [e0]
    have := h2q3s2a_mask_sdiff hsub
    simp only [Int.toNat_natCast] at *
    omega

theorem osx5r_shell_disj (U : UnitSpec) (q : Word U.n) (p : Hist U.n) (hfp : U.fullPath q = some p)
    (j : Fin U.n) (d d' : Fin (U.L+1)) (h1 : j ∈ U.shell q d) (h2 : j ∈ U.shell q d') :
    d = d' := by
  obtain ⟨hmem, hsub⟩ := U.fullPath_spec hfp
  have hs : U.sizes U.L ≤ U.h := U.hsize
  have notin : ∀ d' : Fin (U.L+1), j ∈ U.shell q d' → j ∉ histLevel U.L p d'.val := by
    intro d' h
    unfold UnitSpec.shell at h
    rw [hfp] at h
    simp only at h
    by_cases hd : d'.val < U.L
    · rw [if_pos hd] at h; exact (Finset.mem_sdiff.1 h).2
    · rw [if_neg hd] at h
      have : d'.val = U.L := by omega
      rw [this, U.histLevel_top]
      exact (Finset.mem_sdiff.1 h).2
  have up : ∀ d : Fin (U.L+1), d.val < U.L → j ∈ U.shell q d → j ∈ histLevel U.L p (d.val+1) := by
    intro d hd h
    unfold UnitSpec.shell at h
    rw [hfp] at h
    simp only at h
    rw [if_pos hd] at h
    exact (Finset.mem_sdiff.1 h).1
  have key : ∀ d d' : Fin (U.L+1), d.val < d'.val → j ∈ U.shell q d → j ∈ U.shell q d' → False := by
    intro d d' hlt h1 h2
    have := up d (by omega) h1
    exact notin d' h2 (U.histLevel_mono hs hmem (a := d.val+1) (b := d'.val) (by omega) (by omega) this)
  rcases lt_trichotomy d.val d'.val with h | h | h
  · exact (key d d' h h1 h2).elim
  · exact Fin.ext h
  · exact (key d' d h h2 h1).elim

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5ReqFirst` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: first-index and frame lemmas
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

theorem osx5r_first_spec (len : ℕ) (p : ℕ → Prop) : h2q3s2aFirst len p (osx5First len p) := by
  unfold osx5First h2q3s2aFirst
  by_cases h : ∃ i, i < len ∧ p i
  · rw [dif_pos h]
    refine Or.inr ⟨(Nat.find_spec h).1, (Nat.find_spec h).2, fun i hi hp => ?_⟩
    exact Nat.find_min h hi ⟨by have := (Nat.find_spec h).1; omega, hp⟩
  · rw [dif_neg h]
    exact Or.inl ⟨rfl, fun i hi hp => h ⟨i, hi, hp⟩⟩

theorem osx5r_first_congr {len idx : ℕ} {p p' : ℕ → Prop} (h : h2q3s2aFirst len p idx)
    (hc : ∀ i, i < len → (p i ↔ p' i)) : h2q3s2aFirst len p' idx := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨h1, fun i hi hp => h2 i hi ((hc i hi).2 hp)⟩
  · exact Or.inr ⟨h1, (hc idx h1).1 h2, fun i hi hp => h3 i hi ((hc i (by omega)).2 hp)⟩

theorem osx5r_first_lt {len : ℕ} {p : ℕ → Prop} : osx5First len p ≤ len := by
  rcases osx5r_first_spec len p with ⟨h, -⟩ | ⟨h, -⟩ <;> omega

theorem osx5r_shmem_frame (μ0 : ℕ → ℤ) (n L path priv dst dummy y : ℕ)
    (h1 : ∀ j < n, y ≠ dst+j) (h2 : y ≠ dummy) :
    ∀ e, osx5ShMem μ0 n L path priv dst dummy e y = μ0 y
  | 0 => rfl
  | e+1 => by
    show osx5DecMem _ _ _ _ _ _ _ = _
    rw [osx5r_decmem_out _ _ _ _ _ _ _ h1 h2]
    exact osx5r_shmem_frame μ0 n L path priv dst dummy y h1 h2 e

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5ReqMem` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the unit memory, with the find index as a parameter
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

/-- Memory after the two fills. -/
def osx5rM2 (μ : ℕ → ℤ) (ws L nmax sh : ℕ) : ℕ → ℤ := fun y =>
  if sh ≤ y ∧ y < sh+nmax then ((0 : ℕ) : ℤ)-1
  else if ws+3 ≤ y ∧ y < ws+3+(L+2) then ((1 : ℕ) : ℤ)-1 else μ y

def osx5rPath (μ : ℕ → ℤ) (ws cat L idx : ℕ) : ℕ :=
  if idx < osx5Len μ cat L then osx5Ptr μ cat L+idx*(L+2) else ws+3

/-- `osx5UnitMem` with the find index as a parameter. -/
def osx5rMem (μ : ℕ → ℤ) (n ws cat L nmax sh pre idx : ℕ) : ℕ → ℤ := fun y =>
  let path := osx5rPath μ ws cat L idx
  let g : ℕ := if idx < osx5Len μ cat L then 1 else 0
  let μ3 := osx5ShMem (osx5rM2 μ ws L nmax sh) n L path (if idx < osx5Len μ cat L then (μ ws).toNat else 0)
    sh (ws+L+5) (L+1)
  if pre ≤ y ∧ y < pre+L+1 then osx5PreVal μ3 L cat path g (y-pre) else μ3 y

theorem osx5r_unitMem_eq (μ : ℕ → ℤ) (n ws cat L nmax sh pre : ℕ) :
    osx5UnitMem μ n ws cat L nmax sh pre =
      osx5rMem μ n ws cat L nmax sh pre
        (osx5FindIdx μ (osx5Ptr μ cat L) (osx5Len μ cat L) (L+2) n (μ ws).toNat) := by
  funext y
  unfold osx5UnitMem osx5rMem osx5rPath osx5rM2
  simp only [osx5PreFn, osx5ShaFn, osx5FillFn, osx5A, List.getD_cons_zero, List.getD_cons_succ,
    decide_eq_true_eq]

theorem osx5r_m2_other (μ : ℕ → ℤ) (ws L nmax sh y : ℕ) (h1 : ¬ (sh ≤ y ∧ y < sh+nmax))
    (h2 : ¬ (ws+3 ≤ y ∧ y < ws+3+(L+2))) : osx5rM2 μ ws L nmax sh y = μ y := by
  unfold osx5rM2; rw [if_neg h1, if_neg h2]

theorem osx5r_m2_sh (μ : ℕ → ℤ) (ws L nmax sh j : ℕ) (hj : j < nmax) :
    osx5rM2 μ ws L nmax sh (sh+j) = -1 := by
  unfold osx5rM2; rw [if_pos ⟨by omega, by omega⟩]; simp

theorem osx5r_m2_ws (μ : ℕ → ℤ) (ws L nmax sh k : ℕ) (hk : k < L+2)
    (hd : sh+nmax ≤ ws+3 ∨ ws+3+(L+2) ≤ sh) : osx5rM2 μ ws L nmax sh (ws+3+k) = 0 := by
  unfold osx5rM2
  rw [if_neg (by omega), if_pos ⟨by omega, by omega⟩]; simp

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5ReqCtx` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the context of a unit and the shell cells
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

/-- The cells a unit writes (besides the header at `ws`). -/
def osx5rW (U : UnitSpec) (ws nmax sh pre y : ℕ) : Prop :=
  (ws+3 ≤ y ∧ y < ws+3+(U.L+2)) ∨ y = ws+U.L+5 ∨ (sh ≤ y ∧ y < sh+nmax) ∨
    (pre ≤ y ∧ y < pre+U.L+1)

/-- The facts a unit needs from memory: the private mask, the catalogs, the layout. -/
structure OSX5RCtx (U : UnitSpec) (q : Word U.n) (μ : ℕ → ℤ) (ws cat nmax sh pre : ℕ) : Prop where
  hn : U.n ≤ nmax
  hpr : μ ws = ((h2Q3Mask (privSet q) : ℕ) : ℤ)
  hlen : ∀ t ≤ U.L, osx5Len μ cat t = (U.catalog t).length
  hwd : ∀ t ≤ U.L, ∀ i (hi : i < (U.catalog t).length), ∀ k < U.L+2,
    μ (osx5Ptr μ cat t+i*(U.L+2)+k) = h2q3s2aHw U.L (U.catalog t)[i] k
  hro : ∀ y, (cat ≤ y ∧ y < cat+2*(U.L+1) ∨ ∃ t ≤ U.L, osx5Ptr μ cat t ≤ y ∧
    y < osx5Ptr μ cat t+(U.catalog t).length*(U.L+2)) → ¬ osx5rW U ws nmax sh pre y
  hd1 : sh+nmax ≤ pre ∨ pre+U.L+1 ≤ sh
  hd2 : ws+U.L+6 ≤ sh ∨ sh+nmax ≤ ws
  hd3 : ws+U.L+6 ≤ pre ∨ pre+U.L+1 ≤ ws

variable {U : UnitSpec} {q : Word U.n} {μ : ℕ → ℤ} {ws cat nmax sh pre : ℕ}

theorem OSX5RCtx.m2_ro (h : OSX5RCtx U q μ ws cat nmax sh pre) (y : ℕ)
    (hy : cat ≤ y ∧ y < cat+2*(U.L+1) ∨ ∃ t ≤ U.L, osx5Ptr μ cat t ≤ y ∧
      y < osx5Ptr μ cat t+(U.catalog t).length*(U.L+2)) :
    osx5rM2 μ ws U.L nmax sh y = μ y := by
  have := h.hro y hy
  unfold osx5rW at this
  exact osx5r_m2_other _ _ _ _ _ _ (by omega) (by omega)

theorem OSX5RCtx.m3_ro (h : OSX5RCtx U q μ ws cat nmax sh pre) (path priv : ℕ) (y : ℕ)
    (hy : cat ≤ y ∧ y < cat+2*(U.L+1) ∨ ∃ t ≤ U.L, osx5Ptr μ cat t ≤ y ∧
      y < osx5Ptr μ cat t+(U.catalog t).length*(U.L+2)) :
    osx5ShMem (osx5rM2 μ ws U.L nmax sh) U.n U.L path priv sh (ws+U.L+5) (U.L+1) y = μ y := by
  have := h.hro y hy
  unfold osx5rW at this
  rw [osx5r_shmem_frame _ _ _ _ _ _ _ _ (fun j hj => by have := h.hn; omega) (by omega),
    h.m2_ro y hy]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5ReqSem` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the shell cells of a unit
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

variable {U : UnitSpec} {q : Word U.n} {μ : ℕ → ℤ} {ws cat nmax sh pre : ℕ}

theorem osx5r_bit_iff (s : Finset (Fin U.n)) (j : Fin U.n) :
    osx5Bit (h2Q3Mask s) j.val ↔ j ∈ s := by
  unfold osx5Bit
  rw [h2q3s2a_mask_bit s j.val j.isLt]
  simp

/-- The cell `sh+j` after the decodings, given the masks. -/
theorem osx5r_shell_cell (μ0 : ℕ → ℤ) (path priv dst dummy : ℕ) (q : Word U.n) (p : Hist U.n)
    (hfp : U.fullPath q = some p)
    (hmask : ∀ d : Fin (U.L+1), osx5ShMask μ0 U.L path priv d.val = h2Q3Mask (U.shell q d))
    (j : Fin U.n) (hd : dummy ≠ dst+j.val) (h0 : μ0 (dst+j.val) = -1) (e : Fin (U.L+1)) :
    j ∈ U.shell q e ↔ osx5ShMem μ0 U.n U.L path priv dst dummy (U.L+1) (dst+j.val) = (e.val : ℤ) := by
  have hdis : ∀ d d', d < U.L+1 → d' < U.L+1 → osx5Bit (osx5ShMask μ0 U.L path priv d) j.val →
      osx5Bit (osx5ShMask μ0 U.L path priv d') j.val → d = d' := by
    intro d d' hd hd' b1 b2
    have e1 := hmask ⟨d, hd⟩
    have e2 := hmask ⟨d', hd'⟩
    simp only at e1 e2
    rw [e1, osx5r_bit_iff] at b1
    rw [e2, osx5r_bit_iff] at b2
    exact congrArg Fin.val (osx5r_shell_disj U q p hfp j _ _ b1 b2)
  have hv := osx5r_shmem_val μ0 U.n U.L path priv dst dummy j.val (U.L+1) j.isLt hd hdis (U.L+1) le_rfl
  have bitE : osx5Bit (osx5ShMask μ0 U.L path priv e.val) j.val ↔ j ∈ U.shell q e := by
    rw [hmask e, osx5r_bit_iff]
  constructor
  · intro h
    exact hv.1 e.val e.isLt (bitE.2 h)
  · intro h
    by_contra hn
    by_cases hex : ∃ d < U.L+1, osx5Bit (osx5ShMask μ0 U.L path priv d) j.val
    · obtain ⟨d, hd1, hb⟩ := hex
      have := hv.1 d hd1 hb
      rw [this] at h
      have : d = e.val := by exact_mod_cast h
      subst this
      exact hn (bitE.1 hb)
    · push_neg at hex
      rw [hv.2 hex, h0] at h
      omega

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5ReqShellCells` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the shell cells of a unit
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

variable {U : UnitSpec} {q : Word U.n} {μ : ℕ → ℤ} {ws cat nmax sh pre : ℕ}

theorem OSX5RCtx.shell_cells (h : OSX5RCtx U q μ ws cat nmax sh pre) (idx : ℕ)
    (hF : h2q3s2aFirst (U.catalog U.L).length
      (h2q3s2aFp U.n (h2Q3Mask (privSet q)) (h2q3s2aMs U)) idx)
    (j : Fin U.n) (e : Fin (U.L+1)) :
    j ∈ U.shell q e ↔ osx5rMem μ U.n ws cat U.L nmax sh pre idx (sh+j.val) = (e.val : ℤ) := by
  have hn := h.hn
  have hj := j.isLt
  have hlenL := h.hlen U.L le_rfl
  have hpre : ¬ (pre ≤ sh+j.val ∧ sh+j.val < pre+U.L+1) := by
    have := h.hd1; omega
  have hdum : ws+U.L+5 ≠ sh+j.val := by have := h.hd2; omega
  have hm2 : osx5rM2 μ ws U.L nmax sh (sh+j.val) = -1 := osx5r_m2_sh _ _ _ _ _ _ (by omega)
  unfold osx5rMem
  simp only [if_neg hpre]
  by_cases hlt : idx < (U.catalog U.L).length
  · have hfp := (h2q3s2a_fullPath_of_first U q idx hF).2 hlt
    have hlt' : idx < osx5Len μ cat U.L := by rw [hlenL]; exact hlt
    simp only [if_pos hlt']
    have hpt : (μ ws).toNat = h2Q3Mask (privSet q) := by rw [h.hpr]; simp
    refine osx5r_shell_cell _ _ _ _ _ q _ hfp (fun d => ?_) j hdum hm2 e
    have hP : osx5rPath μ ws cat U.L idx = osx5Ptr μ cat U.L+idx*(U.L+2) := by
      unfold osx5rPath; rw [if_pos hlt']
    rw [hpt]
    refine osx5r_shmask U q _ hfp _ _ (fun k hk => ?_) d
    have hc : osx5Ptr μ cat U.L+idx*(U.L+2)+k < osx5Ptr μ cat U.L+(U.catalog U.L).length*(U.L+2) := by
      exact h2q3s2a_cell_lt (c := osx5Ptr μ cat U.L) (top := osx5Ptr μ cat U.L+(U.catalog U.L).length*(U.L+2))
        hlt hk (by rw [Nat.mul_comm])
    rw [hP, h.m2_ro _ (Or.inr ⟨U.L, le_rfl, by omega, hc⟩)]
    exact h.hwd U.L le_rfl idx hlt k hk
  · have hidx : idx = (U.catalog U.L).length := by
      rcases hF with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact h1
      · exact absurd h1 hlt
    have hfp := (h2q3s2a_fullPath_of_first U q idx hF).1 hidx
    have hlt' : ¬ idx < osx5Len μ cat U.L := by rw [hlenL]; exact hlt
    simp only [if_neg hlt']
    have hshell : U.shell q e = ∅ := by unfold UnitSpec.shell; rw [hfp]
    rw [hshell]
    have hd2 := h.hd2
    have hz : ∀ k, k < U.L+2 → osx5rM2 μ ws U.L nmax sh (ws+3+k) = 0 := fun k hk =>
      osx5r_m2_ws _ _ _ _ _ _ hk (by omega)
    have hmz : ∀ d, osx5ShMask (osx5rM2 μ ws U.L nmax sh) U.L (osx5rPath μ ws cat U.L idx) 0 d = 0 := by
      intro d
      have hP : osx5rPath μ ws cat U.L idx = ws+3 := by unfold osx5rPath; rw [if_neg hlt']
      rw [hP]
      unfold osx5ShMask
      by_cases hd : d < U.L
      · rw [if_pos hd, hz (U.L-d-1) (by omega), hz (U.L-d) (by omega)]
        simp
      · rw [if_neg hd]
        have := hz 0 (by omega)
        simp only [add_zero] at this
        rw [this]; simp
    have hv := osx5r_shmem_val (osx5rM2 μ ws U.L nmax sh) U.n U.L (osx5rPath μ ws cat U.L idx) 0 sh
      (ws+U.L+5) j.val (U.L+1) hj hdum (fun d d' _ _ b1 b2 => by
        rw [hmz] at b1; simp [osx5Bit] at b1) (U.L+1) le_rfl
    rw [hv.2 (fun d _ hb => by rw [hmz] at hb; simp [osx5Bit] at hb), hm2]
    simp only [Finset.notMem_empty, false_iff]
    omega

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5ReqPreCells` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the prefix cells of a unit
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

variable {U : UnitSpec} {q : Word U.n} {μ : ℕ → ℤ} {ws cat nmax sh pre : ℕ}

theorem OSX5RCtx.pre_cells (h : OSX5RCtx U q μ ws cat nmax sh pre) (idx : ℕ)
    (hF : h2q3s2aFirst (U.catalog U.L).length
      (h2q3s2aFp U.n (h2Q3Mask (privSet q)) (h2q3s2aMs U)) idx)
    (t : Fin (U.L+1)) :
    osx5rMem μ U.n ws cat U.L nmax sh pre idx (pre+t.val) = h2Q3Prefix U t.val q := by
  have ht := t.isLt
  have hlenL := h.hlen U.L le_rfl
  unfold osx5rMem
  simp only
  rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
  set μ3 := osx5ShMem (osx5rM2 μ ws U.L nmax sh) U.n U.L (osx5rPath μ ws cat U.L idx)
    (if idx < osx5Len μ cat U.L then (μ ws).toNat else 0) sh (ws+U.L+5) (U.L+1) with hμ3
  have hm3 : ∀ y, (cat ≤ y ∧ y < cat+2*(U.L+1) ∨ ∃ t ≤ U.L, osx5Ptr μ cat t ≤ y ∧
      y < osx5Ptr μ cat t+(U.catalog t).length*(U.L+2)) → μ3 y = μ y := fun y hy =>
    h.m3_ro _ _ y hy
  have hptr : osx5Ptr μ3 cat t.val = osx5Ptr μ cat t.val := by
    unfold osx5Ptr; rw [hm3 (cat+2*t.val) (Or.inl ⟨by omega, by omega⟩)]
  have hln : osx5Len μ3 cat t.val = osx5Len μ cat t.val := by
    unfold osx5Len; rw [hm3 (cat+2*t.val+1) (Or.inl ⟨by omega, by omega⟩)]
  by_cases hlt : idx < (U.catalog U.L).length
  · have hfp := (h2q3s2a_fullPath_of_first U q idx hF).2 hlt
    have hlt' : idx < osx5Len μ cat U.L := by rw [hlenL]; exact hlt
    have hP : osx5rPath μ ws cat U.L idx = osx5Ptr μ cat U.L+idx*(U.L+2) := by
      unfold osx5rPath; rw [if_pos hlt']
    simp only [if_pos hlt'] at hμ3 ⊢
    have hlt1 := h.hlen t.val (by omega)
    let A : UnitAct U := ⟨t.val, by omega, fun _ => 0, fun _ _ => rfl⟩
    have hcell : ∀ i k, i < (U.catalog U.L).length → k < U.L+2 →
        osx5Ptr μ cat U.L+i*(U.L+2)+k < osx5Ptr μ cat U.L+(U.catalog U.L).length*(U.L+2) :=
      fun i k hi hk => h2q3s2a_cell_lt (c := osx5Ptr μ cat U.L)
        (top := osx5Ptr μ cat U.L+(U.catalog U.L).length*(U.L+2)) hi hk (by rw [Nat.mul_comm])
    have hcell2 : ∀ i k, i < (U.catalog t.val).length → k < U.L+2 →
        osx5Ptr μ cat t.val+i*(U.L+2)+k < osx5Ptr μ cat t.val+(U.catalog t.val).length*(U.L+2) :=
      fun i k hi hk => h2q3s2a_cell_lt (c := osx5Ptr μ cat t.val)
        (top := osx5Ptr μ cat t.val+(U.catalog t.val).length*(U.L+2)) hi hk (by rw [Nat.mul_comm])
    have hz : ∀ k, k ≤ U.L → μ (osx5rPath μ ws cat U.L idx+k) =
        h2q3s2aHw U.L (U.catalog U.L)[idx] k := fun k hk => by
      rw [hP]; exact h.hwd U.L le_rfl idx hlt k (by omega)
    have hpj := osx5r_first_spec (osx5Len μ3 cat t.val)
      (fun i => ∀ k < t.val+1, μ3 (osx5Ptr μ3 cat t.val+i*(U.L+2)+k) =
        μ3 (osx5rPath μ ws cat U.L idx+(U.L-t.val)+k))
    rw [hln, hlt1] at hpj
    have hF2 : h2q3s2aFirst (U.catalog A.j).length (h2q3s2aPp μ (osx5Ptr μ cat t.val) (U.L+2) A.j
        (osx5rPath μ ws cat U.L idx+(U.L-A.j)))
        (osx5First (U.catalog t.val).length (fun i => ∀ k < t.val+1,
          μ3 (osx5Ptr μ3 cat t.val+i*(U.L+2)+k) =
            μ3 (osx5rPath μ ws cat U.L idx+(U.L-t.val)+k))) := by
      refine osx5r_first_congr hpj (fun i hi => ?_)
      unfold h2q3s2aPp
      rw [hptr]
      refine forall_congr' fun k => imp_congr_right fun hk => ?_
      rw [hm3 _ (Or.inr ⟨t.val, by omega, by omega, hcell2 i k hi (by omega)⟩),
        hm3 _ (Or.inr ⟨U.L, le_rfl, by omega, ?_⟩)]
      · rw [hP, show osx5Ptr μ cat U.L+idx*(U.L+2)+(U.L-t.val)+k =
          osx5Ptr μ cat U.L+idx*(U.L+2)+(U.L-t.val+k) by ring]
        exact hcell idx _ hlt (by omega)
    have key := h2q3s2a_prefix_of_first U A q idx hlt hfp μ (osx5Ptr μ cat t.val)
      (osx5rPath μ ws cat U.L idx) _ (fun i hi k hk => h.hwd t.val (by omega) i hi k (by omega)) hz hF2
    unfold osx5PreVal
    rw [hptr, hln, hlt1]
    have hpi : h2Q3Prefix U t.val q = (match A.prefixIdx q with | none => (-1 : ℤ) | some p => (p.val : ℤ)) := by
      unfold h2Q3Prefix UnitAct.prefixIdx
      rw [hfp, Option.bind_some]
      rcases hx : List.finIdxOf? (histTrunc U.L t.val (U.catalog U.L)[idx]) (U.catalog t.val) with _ | k
      · simp [hx, A]
      · simp [hx, A]
    rw [hpi]
    refine Eq.trans ?_ key.symm
    unfold osx5ScanIdx
    simp only [one_mul, hptr, hln, hlt1]
    rfl
  · have hidx : idx = (U.catalog U.L).length := by
      rcases hF with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact h1
      · exact absurd h1 hlt
    have hfp := (h2q3s2a_fullPath_of_first U q idx hF).1 hidx
    have hlt' : ¬ idx < osx5Len μ cat U.L := by rw [hlenL]; exact hlt
    simp only [if_neg hlt', mul_zero] at hμ3 ⊢
    unfold osx5PreVal h2Q3Prefix
    rw [hfp]
    simp only [zero_mul]
    have := osx5r_first_lt (len := 0) (p := fun i => ∀ k < t.val+1,
      μ3 (osx5Ptr μ3 cat t.val+i*(U.L+2)+k) = μ3 (osx5rPath μ ws cat U.L idx+(U.L-t.val)+k))
    unfold osx5ScanIdx
    rw [show osx5First 0 _ = 0 by omega]
    simp

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5ReqFrame` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the frame of a unit
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

variable {U : UnitSpec} {q : Word U.n} {μ : ℕ → ℤ} {ws cat nmax sh pre : ℕ}

theorem osx5r_mem_frame (hn : U.n ≤ nmax) (n ws cat L nmax sh pre idx y : ℕ) (hnn : n ≤ nmax)
    (h1 : ¬ (ws+3 ≤ y ∧ y < ws+3+(L+2))) (h2 : y ≠ ws+L+5) (h3 : ¬ (sh ≤ y ∧ y < sh+nmax))
    (h4 : ¬ (pre ≤ y ∧ y < pre+L+1)) (μ : ℕ → ℤ) :
    osx5rMem μ n ws cat L nmax sh pre idx y = μ y := by
  unfold osx5rMem
  simp only
  rw [if_neg (by omega), osx5r_shmem_frame _ _ _ _ _ _ _ _ (fun j hj => by omega) h2,
    osx5r_m2_other _ _ _ _ _ _ h3 h1]

theorem OSX5RCtx.catMono (h : OSX5RCtx U q μ ws cat nmax sh pre) : osx5CatMono μ cat U.L := by
  intro i hi e he
  have hlenL := h.hlen U.L le_rfl
  rw [hlenL] at hi
  have hs : U.sizes U.L ≤ U.h := U.hsize
  have hmem : (U.catalog U.L)[i] ∈ U.catalog U.L := List.getElem_mem hi
  have w1 := h.hwd U.L le_rfl i hi (U.L-e) (by omega)
  have w2 := h.hwd U.L le_rfl i hi (U.L-e-1) (by omega)
  rw [w1, w2, osx5r_hw_level U.L _ e (by omega),
    show U.L-e-1 = U.L-(e+1) by omega, osx5r_hw_level U.L _ (e+1) (by omega)]
  have hm := U.histLevel_mono hs hmem (a := e) (b := e+1) (by omega) (by omega)
  have := h2q3s2a_mask_sdiff hm
  exact_mod_cast (by omega : h2Q3Mask (histLevel U.L (U.catalog U.L)[i] e) ≤
    h2Q3Mask (histLevel U.L (U.catalog U.L)[i] (e+1)))

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5ReqU` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the catalog facts of one unit, read from memory
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

/-- The catalog of one unit at `catF`, below `e` (`H2Q3OCatAt` for one `(τ,f)`). -/
structure OSX5RU (live : Set ℤ) (mem : ℕ → ℤ) (U : UnitSpec) (catF e : ℕ) : Prop where
  hE : catF+2*(U.L+1) ≤ e
  hIdx : oracleLightDenseSpan live catF (2*(U.L+1))
  cats : ∀ t : Fin (U.L+1), ∃ ptr : ℕ,
    Seg mem (catF+2*t.val) [(ptr : ℤ), ((U.catalog t.val).length : ℤ)] ∧
    Seg mem ptr ((U.catalog t.val).flatMap (h2Q3HistWords U.L)) ∧
    ptr+(U.L+2)*(U.catalog t.val).length ≤ e ∧
    oracleLightDenseSpan live ptr ((U.L+2)*(U.catalog t.val).length)

variable {live : Set ℤ} {mem : ℕ → ℤ} {U : UnitSpec} {catF e : ℕ}

theorem OSX5RU.read (h : OSX5RU live mem U catF e) (t : ℕ) (ht : t ≤ U.L) :
    osx5Len mem catF t = (U.catalog t).length ∧ osx5Ptr mem catF t+(U.catalog t).length*(U.L+2) ≤ e ∧
    (∀ i (hi : i < (U.catalog t).length), ∀ k < U.L+2,
      mem (osx5Ptr mem catF t+i*(U.L+2)+k) = h2q3s2aHw U.L (U.catalog t)[i] k) ∧
    oracleLightDenseSpan live (osx5Ptr mem catF t) ((U.L+2)*(U.catalog t).length) := by
  obtain ⟨ptr, hs1, hs2, hs3, hs4⟩ := h.cats ⟨t, by omega⟩
  have e0 : mem (catF+2*t) = (ptr : ℤ) := by
    have := hs1 0 (by simp); simpa using this
  have e1 : mem (catF+2*t+1) = ((U.catalog t).length : ℤ) := by
    have := hs1 1 (by simp); simpa using this
  have hp : osx5Ptr mem catF t = ptr := by unfold osx5Ptr; rw [e0]; simp
  have hl : osx5Len mem catF t = (U.catalog t).length := by
    unfold osx5Len; rw [e1]; simp
  refine ⟨hl, by rw [hp]; linarith [hs3, Nat.mul_comm (U.L+2) (U.catalog t).length], fun i hi k hk => ?_, by
    rw [hp]; exact hs4⟩
  rw [hp]
  exact h2q3s2a_cat_get U.L mem ptr _ hs2 i hi k hk

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5ReqCtx2` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the unit context from the catalog facts
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

variable {live : Set ℤ} {mem μ : ℕ → ℤ} {U : UnitSpec} {q : Word U.n} {catF e ws nmax shS preS : ℕ}

theorem OSX5RU.ptr_eq (h : OSX5RU live mem U catF e) (hμ : ∀ y < e, μ y = mem y) (t : ℕ)
    (ht : t ≤ U.L) : osx5Ptr μ catF t = osx5Ptr mem catF t ∧ osx5Len μ catF t = osx5Len mem catF t := by
  have := h.hE
  unfold osx5Ptr osx5Len
  rw [hμ _ (by omega), hμ _ (by omega)]
  exact ⟨rfl, rfl⟩

theorem OSX5RU.ctx (h : OSX5RU live mem U catF e) (hμ : ∀ y < e, μ y = mem y)
    (hn : U.n ≤ nmax) (hpr : μ ws = ((h2Q3Mask (privSet q) : ℕ) : ℤ))
    (l1 : e ≤ shS) (l2 : shS+nmax ≤ preS) (l3 : preS+U.L+1 ≤ ws) :
    OSX5RCtx U q μ ws catF nmax shS preS := by
  have hE := h.hE
  refine ⟨hn, hpr, fun t ht => ?_, fun t ht i hi k hk => ?_, fun y hy => ?_, Or.inl l2, ?_, ?_⟩
  · rw [(h.ptr_eq hμ t ht).2]; exact (h.read t ht).1
  · rw [(h.ptr_eq hμ t ht).1]
    obtain ⟨r1, r2, r3, -⟩ := h.read t ht
    rw [hμ _ ?_, r3 i hi k hk]
    have := h2q3s2a_cell_lt (c := osx5Ptr mem catF t) (top := osx5Ptr mem catF t+(U.catalog t).length*(U.L+2))
      hi hk (by rw [Nat.mul_comm])
    omega
  · unfold osx5rW
    rcases hy with hy | ⟨t, ht, hy1, hy2⟩
    · omega
    · rw [(h.ptr_eq hμ t ht).1] at hy1 hy2
      have := (h.read t ht).2.1
      omega
  · omega
  · omega

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5ReqHyp` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the hypothesis of the `unit` leaf
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

variable {live : Set ℤ} {mem μ : ℕ → ℤ} {U : UnitSpec} {q : Word U.n} {catF e ws nmax shS preS : ℕ}

theorem osx5r_hw_bound {n : ℕ} (L : ℕ) (p : Hist n) (k : ℕ) (hk : k < L+2) :
    0 ≤ h2q3s2aHw L p k ∧ h2q3s2aHw L p k ≤ ((2^n - 1 : ℕ) : ℤ) := by
  have hm : ∀ s : Finset (Fin n), 0 ≤ ((h2Q3Mask s : ℕ) : ℤ) ∧ ((h2Q3Mask s : ℕ) : ℤ) ≤ ((2^n-1 : ℕ) : ℤ) := by
    intro s
    have := h2q3s2a_mask_lt s
    refine ⟨by positivity, ?_⟩
    exact_mod_cast (by omega : h2Q3Mask s ≤ 2^n-1)
  rcases k with _ | j
  · rw [h2q3s2a_hw_zero]; exact hm _
  · rw [h2q3s2a_hw_succ L p j (by omega)]; exact hm _

theorem OSX5RU.idx_val (h : OSX5RU live mem U catF e) (i : ℕ) (hi : i < 2*(U.L+1)) :
    ∃ v : ℕ, mem (catF+i) = (v : ℤ) ∧ v ≤ e := by
  obtain ⟨t, rfl | rfl⟩ : ∃ t, i = 2*t ∨ i = 2*t+1 := ⟨i/2, by omega⟩
  · obtain ⟨ptr, hs1, hs2, hs3, hs4⟩ := h.cats ⟨t, by omega⟩
    refine ⟨ptr, by simpa using hs1 0 (by simp), by nlinarith [Nat.zero_le ((U.L+2)*(U.catalog t).length)]⟩
  · obtain ⟨ptr, hs1, hs2, hs3, hs4⟩ := h.cats ⟨t, by omega⟩
    refine ⟨(U.catalog t).length, by simpa [add_assoc] using hs1 1 (by simp), ?_⟩
    nlinarith [Nat.zero_le ptr, Nat.mul_le_mul_right (U.catalog t).length (show 1 ≤ U.L+2 by omega)]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5ReqHyp2` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the `unit` hypothesis holds
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

variable {live : Set ℤ} {mem μ : ℕ → ℤ} {U : UnitSpec} {q : Word U.n} {catF e ws nmax shS preS : ℕ}

theorem OSX5RU.unitHyp {lim : Limits} {d : ℕ} {r : Set ℤ} (h : OSX5RU live mem U catF e)
    (hs : Std lim) (hd : d+3 ≤ lim.depth) (hμ : ∀ y < e, μ y = mem y) (hr : live ⊆ r)
    (hctx : OSX5RCtx U q μ ws catF nmax shS preS) (hws : osx5Rd lim μ r ws 3 (2^U.n))
    (hw2 : μ (ws+2) = ((2^U.n : ℕ) : ℤ)) (hw0 : μ ws < ((2^U.n : ℕ) : ℤ)) (hn : U.n ≤ nmax)
    (l1 : e ≤ shS) (l2 : shS+nmax ≤ preS) (l3 : preS+U.L+1 ≤ ws)
    (hsp : ws+U.L+6 ≤ lim.space) (hsp2 : shS+nmax ≤ lim.space) (hsp3 : preS+U.L+1 ≤ lim.space)
    (hword : ((2^U.n*2+U.n+nmax+U.L+16 : ℕ) : ℤ) ≤ lim.word) :
    osx5UnitFn.hyp lim d [U.n, ws, catF, U.L, nmax, shS, preS] μ r := by
  have hE := h.hE
  have hS1 := hs.1
  simp only [osx5UnitFn, osx5A, List.getD_cons_zero, List.getD_cons_succ]
  refine ⟨hd, hn, hws, hw2, ?_, hsp, hsp2, hsp3, ?_, hctx.catMono, Or.inr (by omega),
    Or.inr (by omega), Or.inl l2, fun t ht => ?_, hword⟩
  · exact_mod_cast hw0
  · refine ⟨?_, fun t ht => ?_⟩
    · intro i hi
      obtain ⟨v, hv, hve⟩ := h.idx_val i hi
      refine ⟨by omega, ?_, by rw [hμ _ (by omega), hv]; positivity, ?_⟩
      · exact hr (by simpa using h.hIdx i (by omega) (by omega))
      · rw [hμ _ (by omega), hv]
        have : (v : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : v ≤ lim.space)) hS1
        omega
    · obtain ⟨r1, r2, r3, r4⟩ := h.read t ht
      rw [(h.ptr_eq hμ t ht).2, (h.ptr_eq hμ t ht).1, r1] at *
      refine ⟨?_, fun i hi k hk => ?_⟩
      · have := h2Q3S_cat_len U t ht
        exact this
      · have hc := h2q3s2a_cell_lt (c := osx5Ptr mem catF t) (top := osx5Ptr mem catF t+(U.catalog t).length*(U.L+2))
          hi hk (by rw [Nat.mul_comm])
        refine ⟨by omega, ?_, ?_, ?_⟩
        · have hlt : i*(U.L+2)+k < (U.L+2)*(U.catalog t).length := by
            have h' := h2q3s2a_cell_lt (c := 0) (LL := U.L+2) hi hk (le_refl _)
            simp only [zero_add] at h'
            exact h'
          have := r4 ((i*(U.L+2)+k : ℕ) : ℤ) (by positivity) (by exact_mod_cast hlt)
          apply hr
          rw [show ((osx5Ptr mem catF t + i*(U.L+2) + k : ℕ) : ℤ) =
            (osx5Ptr mem catF t : ℤ) + ((i*(U.L+2)+k : ℕ) : ℤ) by push_cast; ring]
          exact this
        · rw [hμ _ (by omega), r3 i hi k hk]
          exact (osx5r_hw_bound U.L _ k hk).1
        · rw [hμ _ (by omega), r3 i hi k hk]
          exact (osx5r_hw_bound U.L _ k hk).2
  · obtain ⟨r1, r2, r3, r4⟩ := h.read t ht
    rw [(h.ptr_eq hμ t ht).2, (h.ptr_eq hμ t ht).1, r1]
    refine ⟨Or.inr (by omega), Or.inr (by omega), Or.inr (by omega), Or.inr (by omega),
      Or.inr (by omega), Or.inr (by omega)⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5ReqUnitSem` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: what the `unit` memory holds
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

variable {μ : ℕ → ℤ} {U : UnitSpec} {q : Word U.n} {cat ws nmax sh pre : ℕ}

theorem OSX5RCtx.find_first (h : OSX5RCtx U q μ ws cat nmax sh pre) :
    h2q3s2aFirst (U.catalog U.L).length (h2q3s2aFp U.n (h2Q3Mask (privSet q)) (h2q3s2aMs U))
      (osx5FindIdx μ (osx5Ptr μ cat U.L) (osx5Len μ cat U.L) (U.L+2) U.n (μ ws).toNat) := by
  have hl := h.hlen U.L le_rfl
  unfold osx5FindIdx
  rw [hl]
  have hpt : (μ ws).toNat = h2Q3Mask (privSet q) := by rw [h.hpr]; simp
  rw [hpt]
  refine osx5r_first_congr (osx5r_first_spec _ _) (fun i hi => ?_)
  have hw := h.hwd U.L le_rfl i hi 0 (by omega)
  rw [add_zero, h2q3s2a_hw_zero] at hw
  have : (μ (osx5Ptr μ cat U.L+i*(U.L+2))).toNat = h2q3s2aMs U i := by
    rw [hw]; unfold h2q3s2aMs; rw [dif_pos hi]; simp
  unfold osx5Sub h2q3s2aFp
  rw [this]

theorem OSX5RCtx.unit_sem (h : OSX5RCtx U q μ ws cat nmax sh pre) :
    (∀ (j : Fin U.n) (e : Fin (U.L+1)), j ∈ U.shell q e ↔
      osx5UnitMem μ U.n ws cat U.L nmax sh pre (sh+j.val) = (e.val : ℤ)) ∧
    (∀ t : Fin (U.L+1), osx5UnitMem μ U.n ws cat U.L nmax sh pre (pre+t.val) = h2Q3Prefix U t.val q) ∧
    (∀ y, ¬ (ws+3 ≤ y ∧ y < ws+3+(U.L+2)) → y ≠ ws+U.L+5 → ¬ (sh ≤ y ∧ y < sh+nmax) →
      ¬ (pre ≤ y ∧ y < pre+U.L+1) → osx5UnitMem μ U.n ws cat U.L nmax sh pre y = μ y) := by
  rw [osx5r_unitMem_eq]
  have hF := h.find_first
  refine ⟨fun j e => h.shell_cells _ hF j e, fun t => h.pre_cells _ hF t, fun y h1 h2 h3 h4 => ?_⟩
  exact osx5r_mem_frame h.hn _ _ _ _ _ _ _ _ _ h.hn h1 h2 h3 h4 μ

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5ReqW` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the world of the loop over units, and the loop state
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

/-- The loop parameters. -/
structure OSX5RP where
  S : ℕ
  rowA : ℕ
  qwA : ℕ
  F : ℕ
  L : ℕ
  nmax : ℕ
  ws : ℕ
  cat : ℕ
  sh : ℕ
  pre : ℕ
  z : ℕ
  τ : ℕ

namespace OSX5RP
variable (p : OSX5RP)
def catF (f : ℕ) : ℕ := p.cat+(p.τ*p.F+f)*(p.L+1)*2
def shS (f : ℕ) : ℕ := p.sh+(p.z*p.F+f)*p.nmax
def preS (f : ℕ) : ℕ := p.pre+(p.z*p.F+f)*(p.L+1)
def rowArgs (f : ℕ) : List ℕ := [p.S, p.rowA, p.qwA, f, p.ws]
def unitArgs (n f : ℕ) : List ℕ := [n, p.ws, p.catF f, p.L, p.nmax, p.shS f, p.preS f]

/-- One unit step. -/
def step (f : ℕ) (s : (ℕ → ℤ) × Set ℤ) : (ℕ → ℤ) × Set ℤ :=
  let n := osx5RowFn.O (p.rowArgs f) s.1
  (osx5UnitFn.M (p.unitArgs n f) (osx5RowFn.M (p.rowArgs f) s.1),
    osx5UnitFn.R (p.unitArgs n f) (osx5RowFn.R (p.rowArgs f) s.2))

def run (s0 : (ℕ → ℤ) × Set ℤ) : ℕ → (ℕ → ℤ) × Set ℤ
  | 0 => s0
  | j+1 => step p j (run s0 j)

end OSX5RP

/-- Facts about memory, below `e ≤ sh`, for the units of one request. -/
structure OSX5RW (p : OSX5RP) (lim : Limits) (mem : ℕ → ℤ) (live : Set ℤ) (T R e : ℕ)
    (U : Fin p.F → UnitSpec) (q : ∀ f, Word (U f).n) : Prop where
  std : Std lim
  hF0 : 0 < p.F
  hFS : p.F ≤ p.S
  hzR : p.z < R
  hτT : p.τ < T
  hsp : p.ws+4*(p.S+p.L+2) ≤ lim.space
  lay1 : p.cat+T*p.F*(p.L+1)*2 ≤ e
  lay2 : e ≤ p.sh
  lay3 : p.sh+R*p.F*p.nmax ≤ p.pre
  lay4 : p.pre+R*p.F*(p.L+1) ≤ p.ws
  rowB : p.rowA+p.S ≤ p.sh
  qwB : p.qwA+p.S ≤ p.sh
  rowD : osx5Rd lim mem live p.rowA p.S (p.S+4)
  qwD : osx5Rd lim mem live p.qwA p.S (p.S+4)
  hUL : ∀ f, (U f).L = p.L
  hUn : ∀ f, (U f).n ≤ p.S ∧ (U f).n ≤ p.nmax
  rowSem : ∀ f : Fin p.F, osx5Row mem p.rowA p.qwA f.val p.S =
    ((U f).n, h2Q3Mask (privSet (q f)))
  catU : ∀ f : Fin p.F, OSX5RU live mem (U f) (p.catF f.val) e
  wordR : ((2^p.S*2+p.S+16 : ℕ) : ℤ) ≤ lim.word
  wordU : ∀ f, ((2^(U f).n*2+(U f).n+p.nmax+p.L+16 : ℕ) : ℤ) ≤ lim.word

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5ReqWrap` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the unit lemmas with the depth `L` as a variable
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

variable {live : Set ℤ} {mem μ : ℕ → ℤ} {U : UnitSpec} {q : Word U.n} {catF e ws nmax shS preS L : ℕ}

theorem OSX5RU.unitHyp' {lim : Limits} {d : ℕ} {r : Set ℤ} (h : OSX5RU live mem U catF e)
    (hL : U.L = L)
    (hs : Std lim) (hd : d+3 ≤ lim.depth) (hμ : ∀ y < e, μ y = mem y) (hr : live ⊆ r)
    (hctx : OSX5RCtx U q μ ws catF nmax shS preS) (hws : osx5Rd lim μ r ws 3 (2^U.n))
    (hw2 : μ (ws+2) = ((2^U.n : ℕ) : ℤ)) (hw0 : μ ws < ((2^U.n : ℕ) : ℤ)) (hn : U.n ≤ nmax)
    (l1 : e ≤ shS) (l2 : shS+nmax ≤ preS) (l3 : preS+L+1 ≤ ws)
    (hsp : ws+L+6 ≤ lim.space) (hsp2 : shS+nmax ≤ lim.space) (hsp3 : preS+L+1 ≤ lim.space)
    (hword : ((2^U.n*2+U.n+nmax+L+16 : ℕ) : ℤ) ≤ lim.word) :
    osx5UnitFn.hyp lim d [U.n, ws, catF, L, nmax, shS, preS] μ r := by
  subst hL
  exact h.unitHyp hs hd hμ hr hctx hws hw2 hw0 hn l1 l2 l3 hsp hsp2 hsp3 hword

theorem OSX5RCtx.unit_sem' (h : OSX5RCtx U q μ ws catF nmax shS preS) (hL : U.L = L) :
    (∀ (j : Fin U.n) (e : Fin (U.L+1)), j ∈ U.shell q e ↔
      osx5UnitMem μ U.n ws catF L nmax shS preS (shS+j.val) = (e.val : ℤ)) ∧
    (∀ t : Fin (U.L+1), osx5UnitMem μ U.n ws catF L nmax shS preS (preS+t.val) =
      h2Q3Prefix U t.val q) ∧
    (∀ y, ¬ (ws+3 ≤ y ∧ y < ws+3+(L+2)) → y ≠ ws+L+5 → ¬ (shS ≤ y ∧ y < shS+nmax) →
      ¬ (preS ≤ y ∧ y < preS+L+1) → osx5UnitMem μ U.n ws catF L nmax shS preS y = μ y) := by
  subst hL
  exact h.unit_sem

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5ReqInv` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the loop invariant and the row step
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

theorem osx5r_row_congr (μ μ' : ℕ → ℤ) (row qw f : ℕ) : ∀ m,
    (∀ i < m, μ (row+i) = μ' (row+i) ∧ μ (qw+i) = μ' (qw+i)) →
    osx5Row μ row qw f m = osx5Row μ' row qw f m
  | 0, _ => rfl
  | m+1, h => by
    have ih := osx5r_row_congr μ μ' row qw f m (fun i hi => h i (by omega))
    obtain ⟨h1, h2⟩ := h m (by omega)
    simp only [osx5Row, ih, h1, h2]

/-- The loop invariant after `j` units. -/
def OSX5RInv (p : OSX5RP) (mem : ℕ → ℤ) (live : Set ℤ) (U : Fin p.F → UnitSpec)
    (q : ∀ f, Word (U f).n) (j : ℕ) (s : (ℕ → ℤ) × Set ℤ) : Prop :=
  (∀ y, ¬ (p.ws ≤ y ∧ y < p.ws+p.L+6) → ¬ (p.shS 0 ≤ y ∧ y < p.shS 0+j*p.nmax) →
    ¬ (p.preS 0 ≤ y ∧ y < p.preS 0+j*(p.L+1)) → s.1 y = mem y) ∧
  live ⊆ s.2 ∧
  ∀ f (hf : f < p.F), f < j →
    (∀ i < p.nmax, ((p.shS f+i : ℕ) : ℤ) ∈ s.2) ∧ (∀ i < p.L+1, ((p.preS f+i : ℕ) : ℤ) ∈ s.2) ∧
    (∀ (jj : Fin (U ⟨f, hf⟩).n) (e : Fin ((U ⟨f, hf⟩).L+1)), jj ∈ (U ⟨f, hf⟩).shell (q ⟨f, hf⟩) e ↔
      s.1 (p.shS f+jj.val) = (e.val : ℤ)) ∧
    ∀ t : Fin ((U ⟨f, hf⟩).L+1), s.1 (p.preS f+t.val) =
      h2Q3Prefix (U ⟨f, hf⟩) t.val (q ⟨f, hf⟩)

variable {p : OSX5RP} {lim : Limits} {mem : ℕ → ℤ} {live : Set ℤ} {T R e : ℕ}
  {U : Fin p.F → UnitSpec} {q : ∀ f, Word (U f).n}

theorem OSX5RW.shS_ge (W : OSX5RW p lim mem live T R e U q) (f : ℕ) : p.sh ≤ p.shS f := by
  unfold OSX5RP.shS; omega

theorem OSX5RW.shS_le (W : OSX5RW p lim mem live T R e U q) (f : ℕ) (hf : f < p.F) :
    p.shS f+p.nmax ≤ p.pre := by
  have := W.lay3
  unfold OSX5RP.shS
  have h1 : (p.z*p.F+f+1)*p.nmax ≤ R*p.F*p.nmax := by
    apply Nat.mul_le_mul_right
    have : (p.z+1)*p.F ≤ R*p.F := Nat.mul_le_mul_right _ W.hzR
    nlinarith
  nlinarith

theorem OSX5RW.preS_le (W : OSX5RW p lim mem live T R e U q) (f : ℕ) (hf : f < p.F) :
    p.preS f+(p.L+1) ≤ p.ws := by
  have := W.lay4
  unfold OSX5RP.preS
  have h1 : (p.z*p.F+f+1)*(p.L+1) ≤ R*p.F*(p.L+1) := by
    apply Nat.mul_le_mul_right
    have : (p.z+1)*p.F ≤ R*p.F := Nat.mul_le_mul_right _ W.hzR
    nlinarith
  nlinarith

theorem OSX5RW.preS_ge (W : OSX5RW p lim mem live T R e U q) (f : ℕ) : p.pre ≤ p.preS f := by
  unfold OSX5RP.preS; omega

theorem OSX5RW.low (W : OSX5RW p lim mem live T R e U q) (j : ℕ) (s : (ℕ → ℤ) × Set ℤ)
    (hI : OSX5RInv p mem live U q j s) (y : ℕ) (hy : y < p.sh) : s.1 y = mem y := by
  apply hI.1 y
  · have := W.lay2; have := W.lay3; have := W.lay4; omega
  · have := W.shS_ge 0; omega
  · have := W.preS_ge 0; have := W.lay3; omega

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5ReqRowStep` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the row call of one iteration
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

variable {p : OSX5RP} {lim : Limits} {mem : ℕ → ℤ} {live : Set ℤ} {T R e : ℕ}
  {U : Fin p.F → UnitSpec} {q : ∀ f, Word (U f).n}

theorem OSX5RW.row_hyp (W : OSX5RW p lim mem live T R e U q) {j : ℕ} {s : (ℕ → ℤ) × Set ℤ}
    (hI : OSX5RInv p mem live U q j s) (hj : j < p.F) (d : ℕ) :
    osx5RowFn.hyp lim d (p.rowArgs j) s.1 s.2 := by
  simp only [osx5RowFn, OSX5RP.rowArgs, osx5A, List.getD_cons_zero, List.getD_cons_succ]
  have hsp := W.hsp
  have hS1 := W.std.1
  refine ⟨by omega, fun i hi => ?_, fun i hi => ?_, by have := W.hFS; omega, W.wordR⟩
  · obtain ⟨a, b, c, d'⟩ := W.rowD i hi
    have := W.rowB
    refine ⟨a, hI.2.1 b, by rw [W.low j s hI _ (by omega)]; exact c, by rw [W.low j s hI _ (by omega)]; exact d'⟩
  · obtain ⟨a, b, c, d'⟩ := W.qwD i hi
    have := W.qwB
    refine ⟨a, hI.2.1 b, by rw [W.low j s hI _ (by omega)]; exact c, by rw [W.low j s hI _ (by omega)]; exact d'⟩

theorem OSX5RW.row_out (W : OSX5RW p lim mem live T R e U q) {j : ℕ} {s : (ℕ → ℤ) × Set ℤ}
    (hI : OSX5RInv p mem live U q j s) (hj : j < p.F) :
    osx5RowFn.O (p.rowArgs j) s.1 = (U ⟨j, hj⟩).n ∧
    osx5RowFn.M (p.rowArgs j) s.1 p.ws = ((h2Q3Mask (privSet (q ⟨j, hj⟩)) : ℕ) : ℤ) ∧
    osx5RowFn.M (p.rowArgs j) s.1 (p.ws+1) = (((U ⟨j, hj⟩).n : ℕ) : ℤ) ∧
    osx5RowFn.M (p.rowArgs j) s.1 (p.ws+2) = ((2^(U ⟨j, hj⟩).n : ℕ) : ℤ) ∧
    (∀ y, ¬ (p.ws ≤ y ∧ y < p.ws+3) → osx5RowFn.M (p.rowArgs j) s.1 y = s.1 y) := by
  have hrow : osx5Row s.1 p.rowA p.qwA j p.S = ((U ⟨j, hj⟩).n, h2Q3Mask (privSet (q ⟨j, hj⟩))) := by
    rw [← W.rowSem ⟨j, hj⟩]
    apply osx5r_row_congr
    intro i hi
    have := W.rowB; have := W.qwB
    exact ⟨W.low j s hI _ (by omega), W.low j s hI _ (by omega)⟩
  simp only [osx5RowFn, OSX5RP.rowArgs, osx5A, List.getD_cons_zero, List.getD_cons_succ, osx5RowMem,
    hrow]
  refine ⟨trivial, by simp, by simp, by simp, fun y hy => ?_⟩
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5ReqUStep` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the unit call of one iteration
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

variable {p : OSX5RP} {lim : Limits} {mem : ℕ → ℤ} {live : Set ℤ} {T R e : ℕ}
  {U : Fin p.F → UnitSpec} {q : ∀ f, Word (U f).n}

theorem OSX5RW.mu1_low (W : OSX5RW p lim mem live T R e U q) {j : ℕ} {s : (ℕ → ℤ) × Set ℤ}
    (hI : OSX5RInv p mem live U q j s) (hj : j < p.F) :
    ∀ y < e, osx5RowFn.M (p.rowArgs j) s.1 y = mem y := by
  intro y hy
  have := W.lay2; have := W.lay3; have := W.lay4
  rw [(W.row_out hI hj).2.2.2.2 y (by omega), W.low j s hI y (by omega)]

theorem OSX5RW.unit_ctx (W : OSX5RW p lim mem live T R e U q) {j : ℕ} {s : (ℕ → ℤ) × Set ℤ}
    (hI : OSX5RInv p mem live U q j s) (hj : j < p.F) :
    OSX5RCtx (U ⟨j, hj⟩) (q ⟨j, hj⟩) (osx5RowFn.M (p.rowArgs j) s.1) p.ws (p.catF j) p.nmax
      (p.shS j) (p.preS j) :=
  (W.catU ⟨j, hj⟩).ctx (W.mu1_low hI hj) (W.hUn ⟨j, hj⟩).2 (W.row_out hI hj).2.1
    (by have := W.shS_ge j; have := W.lay2; omega) (by have := W.shS_le j hj; have := W.preS_ge j; omega)
    (by have := W.preS_le j hj; rw [W.hUL ⟨j, hj⟩]; omega)

theorem OSX5RW.unit_hyp (W : OSX5RW p lim mem live T R e U q) {j : ℕ} {s : (ℕ → ℤ) × Set ℤ}
    (hI : OSX5RInv p mem live U q j s) (hj : j < p.F) (d : ℕ) (hd : d+3 ≤ lim.depth) :
    osx5UnitFn.hyp lim d (p.unitArgs (osx5RowFn.O (p.rowArgs j) s.1) j)
      (osx5RowFn.M (p.rowArgs j) s.1) (osx5RowFn.R (p.rowArgs j) s.2) := by
  obtain ⟨o1, o2, o3, o4, o5⟩ := W.row_out hI hj
  have hrel : osx5RowFn.O (p.rowArgs j) s.1 = (U ⟨j, hj⟩).n := o1
  unfold OSX5RP.unitArgs
  rw [hrel]
  have hsp := W.hsp
  have hS1 := W.std.1
  have hmk := h2q3s2a_mask_lt (privSet (q ⟨j, hj⟩))
  have hpw : (U ⟨j, hj⟩).n < 2^(U ⟨j, hj⟩).n := Nat.lt_two_pow_self
  have := W.shS_ge j; have := W.lay2; have := W.shS_le j hj; have := W.preS_le j hj
  have := W.preS_ge j
  have := W.hUn ⟨j, hj⟩
  refine (W.catU ⟨j, hj⟩).unitHyp' (W.hUL ⟨j, hj⟩) W.std hd (W.mu1_low hI hj) ?_ (W.unit_ctx hI hj)
    ?_ o4 ?_ (W.hUn ⟨j, hj⟩).2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (W.wordU ⟨j, hj⟩)
  · exact hI.2.1.trans Set.subset_union_left
  · intro i hi
    have hws3 : ((p.ws+i : ℕ) : ℤ) ∈ osx5RowFn.R (p.rowArgs j) s.2 := by
      right
      simp only [OSX5RP.rowArgs, osx5A, List.getD_cons_zero, List.getD_cons_succ, m3cells]
      constructor <;> push_cast <;> omega
    refine ⟨by omega, hws3, ?_, ?_⟩
    · rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · rw [add_zero, o2]; positivity
      · rw [o3]; positivity
      · rw [o4]; positivity
    · rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · rw [add_zero, o2]; exact_mod_cast hmk.le
      · rw [o3]; exact_mod_cast hpw.le
      · rw [o4]
  · rw [o2]; exact_mod_cast hmk

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5ReqIStep` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the invariant is preserved by one iteration
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

variable {p : OSX5RP} {lim : Limits} {mem : ℕ → ℤ} {live : Set ℤ} {T R e : ℕ}
  {U : Fin p.F → UnitSpec} {q : ∀ f, Word (U f).n}

theorem OSX5RW.step_mem (W : OSX5RW p lim mem live T R e U q) {j : ℕ} {s : (ℕ → ℤ) × Set ℤ}
    (hI : OSX5RInv p mem live U q j s) (hj : j < p.F) :
    (p.step j s).1 = osx5UnitMem (osx5RowFn.M (p.rowArgs j) s.1) (U ⟨j, hj⟩).n p.ws (p.catF j) p.L
      p.nmax (p.shS j) (p.preS j) := by
  have := (W.row_out hI hj).1
  unfold OSX5RP.step
  simp only [osx5UnitFn, OSX5RP.unitArgs, osx5A, List.getD_cons_zero, List.getD_cons_succ, this]

theorem OSX5RW.step_set (W : OSX5RW p lim mem live T R e U q) {j : ℕ} {s : (ℕ → ℤ) × Set ℤ}
    (hI : OSX5RInv p mem live U q j s) (hj : j < p.F) :
    (p.step j s).2 = (s.2 ∪ m3cells p.ws 3) ∪ m3cells (p.ws+3) (p.L+2) ∪ m3cells (p.shS j) p.nmax ∪
      m3cells (p.preS j) (p.L+1) := by
  have := (W.row_out hI hj).1
  unfold OSX5RP.step
  simp only [osx5UnitFn, osx5RowFn, OSX5RP.unitArgs, OSX5RP.rowArgs, osx5A, List.getD_cons_zero,
    List.getD_cons_succ]

theorem OSX5RW.inv_step (W : OSX5RW p lim mem live T R e U q) {j : ℕ} {s : (ℕ → ℤ) × Set ℤ}
    (hI : OSX5RInv p mem live U q j s) (hj : j < p.F) : OSX5RInv p mem live U q (j+1) (p.step j s) := by
  have hsem := (W.unit_ctx hI hj).unit_sem' (W.hUL ⟨j, hj⟩)
  obtain ⟨sem1, sem2, sem3⟩ := hsem
  have hmem := W.step_mem hI hj
  have hset := W.step_set hI hj
  obtain ⟨o1, o2, o3, o4, o5⟩ := W.row_out hI hj
  have hsj : p.shS j = p.shS 0+j*p.nmax := by unfold OSX5RP.shS; ring
  have hpj : p.preS j = p.preS 0+j*(p.L+1) := by unfold OSX5RP.preS; ring
  have hsj1 : ∀ f, f < j → p.shS f+p.nmax ≤ p.shS j := by
    intro f hf; unfold OSX5RP.shS
    have : (p.z*p.F+f+1)*p.nmax ≤ (p.z*p.F+j)*p.nmax := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hpj1 : ∀ f, f < j → p.preS f+(p.L+1) ≤ p.preS j := by
    intro f hf; unfold OSX5RP.preS
    have : (p.z*p.F+f+1)*(p.L+1) ≤ (p.z*p.F+j)*(p.L+1) := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hlay := W.lay2; have := W.lay3; have := W.lay4; have := W.shS_ge j; have := W.preS_ge j
  have := W.shS_le j hj; have := W.preS_le j hj
  refine ⟨fun y h1 h2 h3 => ?_, ?_, fun f hf hfj => ?_⟩
  · have e1 : (j+1)*p.nmax = j*p.nmax+p.nmax := by ring
    have e2 : (j+1)*(p.L+1) = j*(p.L+1)+(p.L+1) := by ring
    rw [hmem, sem3 y (by omega) (by omega) (by omega) (by omega), o5 y (by omega)]
    exact hI.1 y h1 (by omega) (by omega)
  · rw [hset]
    exact hI.2.1.trans (fun x hx => Or.inl (Or.inl (Or.inl (Or.inl hx))))
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hfj with hlt | rfl
    · obtain ⟨m1, m2, m3, m4⟩ := hI.2.2 f hf hlt
      have hsf := hsj1 f hlt
      have hpf := hpj1 f hlt
      have hLf : (U ⟨f, hf⟩).L = p.L := W.hUL _
      have hnf := (W.hUn ⟨f, hf⟩).2
      have hsf0 := W.shS_ge f
      have hpf0 := W.preS_ge f
      have hpf1 := W.preS_le f hf
      have hsf1 := W.shS_le f hf
      have sub : s.2 ⊆ (p.step j s).2 := by
        rw [hset]; exact fun x hx => Or.inl (Or.inl (Or.inl (Or.inl hx)))
      refine ⟨fun i hi => sub (m1 i hi), fun i hi => sub (m2 i hi), fun jj e' => ?_, fun t => ?_⟩
      · rw [hmem, sem3 _ (by omega) (by omega) (by omega) (by omega), o5 _ (by omega)]
        exact m3 jj e'
      · rw [hmem, sem3 _ (by omega) (by omega) (by omega) (by omega), o5 _ (by omega)]
        exact m4 t
    · refine ⟨fun i hi => ?_, fun i hi => ?_, fun jj e' => ?_, fun t => ?_⟩
      · rw [hset]; left; right; constructor <;> push_cast <;> omega
      · rw [hset]; right; constructor <;> push_cast <;> omega
      · rw [hmem]; exact sem1 jj e'
      · rw [hmem]; exact sem2 t

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5ReqProg` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the program

Registers: `0 r₀, 1 z, 2 cat, 3 sh, 4 pre, 5 ws`, `6 dsc, 7 geo, 8 S, 9 qwTab, 10 F, 11 L, 12 nmax,
13 partTab, 14 pickTab, 15 τ, 16 rowA, 17 qwA, 18 cat+τF(L+1)2, 19 sh+zF·nmax,
21 pre+zF(L+1), 20 f, 22 n, 23 catF, 24 shS, 25 preS, 26 unit result`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

def osx5rPre : List Sm :=
  [.ld 6 (v 0 +' k 2), .ld 7 (v 0 +' k 3), .ld 8 (v 6), .ld 9 (v 6 +' k 7), .ld 10 (v 7),
   .ld 11 (v 7 +' k 2), .ld 12 (v 7 +' k 3), .ld 13 (v 7 +' k 4), .ld 14 (v 7 +' k 5),
   .ld 15 (v 14 +' v 1), .set 16 (v 13 +' (v 15 *' v 8)), .set 17 (v 9 +' (v 1 *' v 8)),
   .set 18 (v 2 +' (((v 15 *' v 10) *' (v 11 +' k 1)) *' k 2)),
   .set 19 (v 3 +' ((v 1 *' v 10) *' v 12)),
   .set 21 (v 4 +' ((v 1 *' v 10) *' (v 11 +' k 1)))]

def osx5rBody (b1 b2 : ℕ) : List Sm :=
  [.call b1 [v 8, v 16, v 17, v 20, v 5] 22,
   .set 23 (v 18 +' ((v 20 *' (v 11 +' k 1)) *' k 2)),
   .set 24 (v 19 +' (v 20 *' v 12)),
   .set 25 (v 21 +' (v 20 *' (v 11 +' k 1))),
   .call b2 [v 22, v 5, v 23, v 11, v 12, v 24, v 25] 26]

def osx5rS (b1 b2 : ℕ) : Stmt :=
  smStmt osx5rPre ;; (Stmt.for 20 (v 10) (smStmt (osx5rBody b1 b2)) ;; smStmt [])

def osx5rEnv (b1 b2 c1 c2 : ℕ) : SmEnv :=
  osx5Env (fun b => if b = b1 then osx5RowFn else osx5UnitFn) (fun b => if b = b1 then c1 else c2)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5ReqPre2` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the header reads
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- A readable header cell. -/
def osx5rLd (lim : Limits) (mem : ℕ → ℤ) (live : Set ℤ) (a v : ℕ) : Prop :=
  a < lim.space ∧ ((a : ℕ) : ℤ) ∈ live ∧ mem a = (v : ℤ)

/-- The header cells of the record, geometry and descriptor read by `sreq`. -/
structure OSX5RH (lim : Limits) (mem : ℕ → ℤ) (live : Set ℤ) (p : OSX5RP)
    (r₀ dsc geo partTab pickTab qwTab : ℕ) : Prop where
  c2 : osx5rLd lim mem live (r₀+2) dsc
  c3 : osx5rLd lim mem live (r₀+3) geo
  cS : osx5rLd lim mem live dsc p.S
  cq : osx5rLd lim mem live (dsc+7) qwTab
  cF : osx5rLd lim mem live geo p.F
  cL : osx5rLd lim mem live (geo+2) p.L
  cn : osx5rLd lim mem live (geo+3) p.nmax
  cp : osx5rLd lim mem live (geo+4) partTab
  ck : osx5rLd lim mem live (geo+5) pickTab
  ct : osx5rLd lim mem live (pickTab+p.z) p.τ
  hrowA : p.rowA = partTab+p.τ*p.S
  hqwA : p.qwA = qwTab+p.z*p.S

variable {lim : Limits} {P : Program} {d : ℕ} {mem : ℕ → ℤ} {live : Set ℤ} {p : OSX5RP}
  {r₀ dsc geo partTab pickTab qwTab : ℕ}

def osx5rS0 (p : OSX5RP) (r₀ : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) : SlSt :=
  m3init [r₀, p.z, p.cat, p.sh, p.pre, p.ws] mem live

theorem osx5r_pre_ok (E : SmEnv) (B : ℕ) (hB : lim.space ≤ B) (H : OSX5RH lim mem live p r₀ dsc geo partTab pickTab qwTab)
    (hb1 : p.τ*p.S ≤ B) (hb2 : p.z*p.S ≤ B) (hb3 : p.τ*p.F*(p.L+1)*2 ≤ B) (hb4 : p.z*p.F*p.nmax ≤ B)
    (hb5 : p.z*p.F*(p.L+1) ≤ B) (hb6 : partTab+p.τ*p.S ≤ B) (hb7 : qwTab+p.z*p.S ≤ B) (hb8 : p.cat+p.τ*p.F*(p.L+1)*2 ≤ B)
    (hb9 : p.sh+p.z*p.F*p.nmax ≤ B) (hb10 : p.pre+p.z*p.F*(p.L+1) ≤ B)
    (hb11 : p.L+1 ≤ B) (hb12 : p.τ*p.F ≤ B) (hb13 : p.z*p.F ≤ B) (hb14 : p.τ*p.F*(p.L+1) ≤ B)
    (hb15 : p.z*p.F*(p.L+1) ≤ B) (hb16 : p.L < B) (hB2 : 2 ≤ B) (hB7 : 7 ≤ B) (hB5 : 5 ≤ B) (hB3 : 3 ≤ B) (hB4 : 4 ≤ B) (hB1 : 1 ≤ B) :
    smOk E lim P d B osx5rPre (osx5rS0 p r₀ mem live) := by
  obtain ⟨a2, l2, c2⟩ := H.c2
  obtain ⟨a3, l3, c3⟩ := H.c3
  obtain ⟨aS, lS, cS⟩ := H.cS
  obtain ⟨aq, lq, cq⟩ := H.cq
  obtain ⟨aF, lF, cF⟩ := H.cF
  obtain ⟨aL, lL, cL⟩ := H.cL
  obtain ⟨an, ln, cn⟩ := H.cn
  obtain ⟨ap, lp, cp⟩ := H.cp
  obtain ⟨ak, lk, ck⟩ := H.ck
  obtain ⟨atx, ltx, ct⟩ := H.ct
  have hS1 := hB
  simp [osx5rPre, osx5rS0, smOk, Sm.ok, Sm.step, slRok, slEv, m3init, Function.update_apply, c2, c3,
    cS, cq, cF, cL, cn, cp, ck, ct]
  push_cast at l2 l3 lS lq lF lL ln lp lk ltx
  and_intros <;> first | omega | assumption

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5ReqBnd` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the word bounds of the program's arithmetic
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

variable {p : OSX5RP} {lim : Limits} {mem : ℕ → ℤ} {live : Set ℤ} {T R e : ℕ}
  {U : Fin p.F → UnitSpec} {q : ∀ f, Word (U f).n}

theorem OSX5RW.hB (W : OSX5RW p lim mem live T R e U q) : lim.space ≤ lim.word.toNat := by
  have := W.std.1; omega

theorem OSX5RW.ws_le (W : OSX5RW p lim mem live T R e U q) : p.ws ≤ lim.word.toNat := by
  have := W.hB; have := W.hsp; omega

theorem OSX5RW.tFL (W : OSX5RW p lim mem live T R e U q) :
    p.τ*p.F*(p.L+1)*2 ≤ lim.word.toNat ∧ p.τ*p.F*(p.L+1) ≤ lim.word.toNat ∧ p.τ*p.F ≤ lim.word.toNat ∧
      p.cat+p.τ*p.F*(p.L+1)*2 ≤ lim.word.toNat := by
  have h1 : p.τ*p.F*(p.L+1)*2 ≤ T*p.F*(p.L+1)*2 :=
    Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ W.hτT.le))
  have h2 : p.τ*p.F*(p.L+1) ≤ p.τ*p.F*(p.L+1)*2 := Nat.le_mul_of_pos_right _ (by norm_num)
  have h3 : p.τ*p.F ≤ p.τ*p.F*(p.L+1) := Nat.le_mul_of_pos_right _ (by omega)
  have := W.lay1; have := W.lay2; have := W.lay3; have := W.lay4; have := W.ws_le
  refine ⟨by omega, by omega, by omega, by omega⟩

theorem OSX5RW.zFL (W : OSX5RW p lim mem live T R e U q) :
    p.z*p.F*p.nmax ≤ lim.word.toNat ∧ p.z*p.F*(p.L+1) ≤ lim.word.toNat ∧ p.z*p.F ≤ lim.word.toNat ∧
      p.sh+p.z*p.F*p.nmax ≤ lim.word.toNat ∧ p.pre+p.z*p.F*(p.L+1) ≤ lim.word.toNat := by
  have h1 : p.z*p.F*p.nmax ≤ R*p.F*p.nmax :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ W.hzR.le)
  have h2 : p.z*p.F*(p.L+1) ≤ R*p.F*(p.L+1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ W.hzR.le)
  have h3 : p.z*p.F ≤ p.z*p.F*(p.L+1) := Nat.le_mul_of_pos_right _ (by omega)
  have := W.lay1; have := W.lay2; have := W.lay3; have := W.lay4; have := W.ws_le
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem OSX5RW.pre_ok (W : OSX5RW p lim mem live T R e U q) {P : Program} {d : ℕ} (E : SmEnv)
    {r₀ dsc geo partTab pickTab qwTab : ℕ} (H : OSX5RH lim mem live p r₀ dsc geo partTab pickTab qwTab) :
    smOk E lim P d lim.word.toNat osx5rPre (osx5rS0 p r₀ mem live) := by
  obtain ⟨t1, t2, t3, t4⟩ := W.tFL
  obtain ⟨z1, z2, z3, z4, z5⟩ := W.zFL
  have h100 : 100 ≤ lim.word.toNat := by have := W.std.2; omega
  have := W.hB; have := W.lay1; have := W.lay2; have := W.lay3; have := W.lay4; have := W.hsp
  have := H.hrowA; have := H.hqwA; have := W.rowB; have := W.qwB; have := W.hFS
  have hL : p.L < lim.word.toNat := by
    have := W.lay1; have := W.hτT
    have : p.L+1 ≤ T*p.F*(p.L+1)*2 := by
      have hT : 1 ≤ T*p.F := Nat.mul_pos (by omega) W.hF0
      nlinarith
    omega
  exact osx5r_pre_ok E _ W.hB H (hb1 := by omega) (hb2 := by omega) (hb3 := t1) (hb4 := z1)
    (hb5 := z2) (hb6 := by omega) (hb7 := by omega) (hb8 := t4) (hb9 := z4) (hb10 := z5)
    (hb11 := by omega) (hb12 := t3) (hb13 := z3) (hb14 := t2) (hb15 := z2) (hb16 := hL)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5ReqIter` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the loop state
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem osx5r_step_row (b1 b2 c1 c2 : ℕ) (es : List Expr) (x : ℕ) (s : SlSt) :
    Sm.step (osx5rEnv b1 b2 c1 c2) (.call b1 es x) s =
      ⟨Function.update s.ρ x (osx5RowFn.O (es.map (slEv s.ρ)) s.μ), osx5RowFn.M (es.map (slEv s.ρ)) s.μ,
        osx5RowFn.R (es.map (slEv s.ρ)) s.r⟩ := by
  unfold osx5rEnv; rw [osx5_step_call]; simp

theorem osx5r_step_unit (b1 b2 c1 c2 : ℕ) (hb : b2 ≠ b1) (es : List Expr) (x : ℕ) (s : SlSt) :
    Sm.step (osx5rEnv b1 b2 c1 c2) (.call b2 es x) s =
      ⟨Function.update s.ρ x (osx5UnitFn.O (es.map (slEv s.ρ)) s.μ), osx5UnitFn.M (es.map (slEv s.ρ)) s.μ,
        osx5UnitFn.R (es.map (slEv s.ρ)) s.r⟩ := by
  unfold osx5rEnv; rw [osx5_step_call]; simp [hb]

/-- The register state after `j` iterations. -/
def osx5rI (p : OSX5RP) (r₀ : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (s : SlSt) (j : ℕ) : Prop :=
  s.ρ 0 = r₀ ∧ s.ρ 1 = p.z ∧ s.ρ 2 = p.cat ∧ s.ρ 3 = p.sh ∧ s.ρ 4 = p.pre ∧ s.ρ 5 = p.ws ∧
  s.ρ 8 = p.S ∧ s.ρ 10 = p.F ∧ s.ρ 11 = p.L ∧ s.ρ 12 = p.nmax ∧ s.ρ 16 = p.rowA ∧
  s.ρ 17 = p.qwA ∧ s.ρ 18 = p.cat+p.τ*p.F*(p.L+1)*2 ∧ s.ρ 19 = p.sh+p.z*p.F*p.nmax ∧
  s.ρ 21 = p.pre+p.z*p.F*(p.L+1) ∧ s.ρ 20 = j ∧ s.μ = (p.run (mem, live) j).1 ∧
  s.r = (p.run (mem, live) j).2

variable {p : OSX5RP} {lim : Limits} {mem : ℕ → ℤ} {live : Set ℤ} {T R e : ℕ}
  {U : Fin p.F → UnitSpec} {q : ∀ f, Word (U f).n} {r₀ dsc geo partTab pickTab qwTab : ℕ}

theorem osx5r_I0 (E : SmEnv) (H : OSX5RH lim mem live p r₀ dsc geo partTab pickTab qwTab) :
    osx5rI p r₀ mem live (smRun E osx5rPre (osx5rS0 p r₀ mem live)) 0 := by
  obtain ⟨a2, l2, c2⟩ := H.c2
  obtain ⟨a3, l3, c3⟩ := H.c3
  obtain ⟨aS, lS, cS⟩ := H.cS
  obtain ⟨aq, lq, cq⟩ := H.cq
  obtain ⟨aF, lF, cF⟩ := H.cF
  obtain ⟨aL, lL, cL⟩ := H.cL
  obtain ⟨an, ln, cn⟩ := H.cn
  obtain ⟨ap, lp, cp⟩ := H.cp
  obtain ⟨ak, lk, ck⟩ := H.ck
  obtain ⟨atx, ltx, ct⟩ := H.ct
  have hr := H.hrowA
  have hq := H.hqwA
  simp [osx5rI, osx5rPre, osx5rS0, smRun, Sm.step, slEv, m3init, Function.update_apply, c2, c3,
    cS, cq, cF, cL, cn, cp, ck, ct, OSX5RP.run, hr, hq]

theorem osx5rEnv_row (b1 b2 c1 c2 : ℕ) :
    (osx5rEnv b1 b2 c1 c2).O b1 = osx5RowFn.O ∧ (osx5rEnv b1 b2 c1 c2).Mf b1 = osx5RowFn.M ∧
      (osx5rEnv b1 b2 c1 c2).Rf b1 = osx5RowFn.R ∧ (osx5rEnv b1 b2 c1 c2).Tc b1 = fun a => c1 * osx5RowFn.T a := by
  simp [osx5rEnv, osx5Env]

theorem osx5rEnv_unit (b1 b2 c1 c2 : ℕ) (hb : b2 ≠ b1) :
    (osx5rEnv b1 b2 c1 c2).O b2 = osx5UnitFn.O ∧ (osx5rEnv b1 b2 c1 c2).Mf b2 = osx5UnitFn.M ∧
      (osx5rEnv b1 b2 c1 c2).Rf b2 = osx5UnitFn.R ∧ (osx5rEnv b1 b2 c1 c2).Tc b2 = fun a => c2 * osx5UnitFn.T a := by
  simp [osx5rEnv, osx5Env, hb]

theorem osx5r_iter (b1 b2 c1 c2 : ℕ) (hb : b2 ≠ b1) (s : SlSt) (j : ℕ)
    (hI : osx5rI p r₀ mem live s j) :
    osx5rI p r₀ mem live
      { smRun (osx5rEnv b1 b2 c1 c2) (osx5rBody b1 b2) s with
        ρ := Function.update (smRun (osx5rEnv b1 b2 c1 c2) (osx5rBody b1 b2) s).ρ 20 (j+1) } (j+1) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h8, h10, h11, h12, h16, h17, h18, h19, h21, h20, hm, hr⟩ := hI
  have e1 : p.cat+p.τ*p.F*(p.L+1)*2+j*(p.L+1)*2 = p.catF j := by unfold OSX5RP.catF; ring
  have e2 : p.sh+p.z*p.F*p.nmax+j*p.nmax = p.shS j := by unfold OSX5RP.shS; ring
  have e3 : p.pre+p.z*p.F*(p.L+1)+j*(p.L+1) = p.preS j := by unfold OSX5RP.preS; ring
  have hstep : p.run (mem, live) (j+1) = p.step j (p.run (mem, live) j) := rfl
  simp [osx5rI, osx5rBody, smRun, osx5r_step_row, osx5r_step_unit b1 b2 c1 c2 hb, Sm.step, slEv,
    Function.update_apply, h0, h1, h2, h3, h4, h5, h8, h10, h11, h12, h16, h17, h18, h19, h21, h20,
    hm, hr, hstep, OSX5RP.step, OSX5RP.unitArgs, OSX5RP.rowArgs, List.map_cons, List.map_nil,
    (osx5rEnv_row b1 b2 c1 c2).1, (osx5rEnv_row b1 b2 c1 c2).2.1, (osx5rEnv_row b1 b2 c1 c2).2.2.1,
    (osx5rEnv_unit b1 b2 c1 c2 hb).1, (osx5rEnv_unit b1 b2 c1 c2 hb).2.1, (osx5rEnv_unit b1 b2 c1 c2 hb).2.2.1,
    e1, e2, e3]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5ReqLoop` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the loop
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

variable {p : OSX5RP} {lim : Limits} {mem : ℕ → ℤ} {live : Set ℤ} {T R e : ℕ}
  {U : Fin p.F → UnitSpec} {q : ∀ f, Word (U f).n} {r₀ dsc geo partTab pickTab qwTab : ℕ}

theorem osx5r_ok_row {lim : Limits} {P : Program} {d B c1 : ℕ} (b1 b2 c2 x : ℕ) (hF : osx5RowFn.Spec c1 P b1)
    (hstd : Std lim) (hdep : d < lim.depth) (es : List Expr) (s : SlSt)
    (hes : ∀ e ∈ es, slRok s.ρ B e) (hy : osx5RowFn.hyp lim (d+1) (es.map (slEv s.ρ)) s.μ s.r) :
    Sm.ok (osx5rEnv b1 b2 c1 c2) lim P d B (.call b1 es x) s := by
  have hRs : s.r ⊆ osx5RowFn.R (es.map (slEv s.ρ)) s.r := Set.subset_union_left
  have := osx5_ok_call (fn := fun b => if b = b1 then osx5RowFn else osx5UnitFn)
    (cs := fun b => if b = b1 then c1 else c2) (lim := lim) (P := P) (d := d) (B := B) b1 x es
    (by simpa using hF) hstd hdep s hes (by simpa using hy) (by simpa using hRs)
  exact this

theorem osx5r_ok_unit {lim : Limits} {P : Program} {d B c2 : ℕ} (b1 b2 c1 x : ℕ) (hb : b2 ≠ b1)
    (hF : osx5UnitFn.Spec c2 P b2)
    (hstd : Std lim) (hdep : d < lim.depth) (es : List Expr) (s : SlSt)
    (hes : ∀ e ∈ es, slRok s.ρ B e) (hy : osx5UnitFn.hyp lim (d+1) (es.map (slEv s.ρ)) s.μ s.r) :
    Sm.ok (osx5rEnv b1 b2 c1 c2) lim P d B (.call b2 es x) s := by
  have hRs : s.r ⊆ osx5UnitFn.R (es.map (slEv s.ρ)) s.r := by
    unfold osx5UnitFn; exact fun x hx => Or.inl (Or.inl (Or.inl hx))
  have := osx5_ok_call (fn := fun b => if b = b1 then osx5RowFn else osx5UnitFn)
    (cs := fun b => if b = b1 then c1 else c2) (lim := lim) (P := P) (d := d) (B := B) b2 x es
    (by simpa [hb] using hF) hstd hdep s hes (by simpa [hb] using hy) (by simpa [hb] using hRs)
  exact this

theorem osx5r_I_iter (b1 b2 c1 c2 : ℕ) (hb : b2 ≠ b1)
    (H : OSX5RH lim mem live p r₀ dsc geo partTab pickTab qwTab) :
    ∀ j, osx5rI p r₀ mem live
      (smIter (osx5rEnv b1 b2 c1 c2) (osx5rBody b1 b2) 20
        (smRun (osx5rEnv b1 b2 c1 c2) osx5rPre (osx5rS0 p r₀ mem live)) j) j
  | 0 => by
    have h := osx5r_I0 (osx5rEnv b1 b2 c1 c2) H
    obtain ⟨h0, h1, h2, h3, h4, h5, h8, h10, h11, h12, h16, h17, h18, h19, h21, h20, hm, hr⟩ := h
    simp [smIter, osx5rI, Function.update_apply, h0, h1, h2, h3, h4, h5, h8, h10, h11, h12, h16, h17,
      h18, h19, h21, hm, hr]
  | j+1 => by
    have := osx5r_iter b1 b2 c1 c2 hb _ j (osx5r_I_iter b1 b2 c1 c2 hb H j)
    simpa [smIter] using this

theorem osx5r_body_ok {P : Program} {d : ℕ} (W : OSX5RW p lim mem live T R e U q) (b1 b2 c1 c2 : ℕ)
    (hb : b2 ≠ b1) (hd : d+4 ≤ lim.depth) (hF1 : osx5RowFn.Spec c1 P b1)
    (hF2 : osx5UnitFn.Spec c2 P b2) (j : ℕ) (hj : j < p.F) (s : SlSt)
    (hs : osx5rI p r₀ mem live s j) (hI : OSX5RInv p mem live U q j (p.run (mem, live) j)) :
    smOk (osx5rEnv b1 b2 c1 c2) lim P d lim.word.toNat (osx5rBody b1 b2) s := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h8, h10, h11, h12, h16, h17, h18, h19, h21, h20, hm, hr⟩ := hs
  have hrow := W.row_hyp hI hj (d+1)
  have hunit := W.unit_hyp hI hj (d+1) (by omega)
  obtain ⟨o1, o2, o3, o4, o5⟩ := W.row_out hI hj
  have e1 : p.cat+p.τ*p.F*(p.L+1)*2+j*(p.L+1)*2 = p.catF j := by unfold OSX5RP.catF; ring
  have e2 : p.sh+p.z*p.F*p.nmax+j*p.nmax = p.shS j := by unfold OSX5RP.shS; ring
  have e3 : p.pre+p.z*p.F*(p.L+1)+j*(p.L+1) = p.preS j := by unfold OSX5RP.preS; ring
  set B := lim.word.toNat with hBdef
  set n1 := osx5RowFn.O (p.rowArgs j) (p.run (mem, live) j).1 with hn1
  set μ1 := osx5RowFn.M (p.rowArgs j) (p.run (mem, live) j).1 with hμ1
  set r1 := osx5RowFn.R (p.rowArgs j) (p.run (mem, live) j).2 with hr1
  have hargs1 : [v 8, v 16, v 17, v 20, v 5].map (slEv s.ρ) = p.rowArgs j := by
    simp [slEv, h8, h16, h17, h20, h5, OSX5RP.rowArgs]
  have hs1 : Sm.step (osx5rEnv b1 b2 c1 c2) (.call b1 [v 8, v 16, v 17, v 20, v 5] 22) s =
      ⟨Function.update s.ρ 22 n1, μ1, r1⟩ := by
    rw [osx5r_step_row, hargs1, hm, hr]
  have hs2 : Sm.step (osx5rEnv b1 b2 c1 c2)
      (.set 23 (v 18 +' ((v 20 *' (v 11 +' k 1)) *' k 2))) ⟨Function.update s.ρ 22 n1, μ1, r1⟩ =
      ⟨Function.update (Function.update s.ρ 22 n1) 23 (p.catF j), μ1, r1⟩ := by
    simp [Sm.step, slEv, h18, h20, h11, ← e1, Function.update_apply]
  have hs3 : Sm.step (osx5rEnv b1 b2 c1 c2) (.set 24 (v 19 +' (v 20 *' v 12)))
      ⟨Function.update (Function.update s.ρ 22 n1) 23 (p.catF j), μ1, r1⟩ =
      ⟨Function.update (Function.update (Function.update s.ρ 22 n1) 23 (p.catF j)) 24 (p.shS j), μ1, r1⟩ := by
    simp [Sm.step, slEv, h19, h20, h12, ← e2, Function.update_apply]
  have hs4 : Sm.step (osx5rEnv b1 b2 c1 c2) (.set 25 (v 21 +' (v 20 *' (v 11 +' k 1))))
      ⟨Function.update (Function.update (Function.update s.ρ 22 n1) 23 (p.catF j)) 24 (p.shS j), μ1, r1⟩ =
      ⟨Function.update (Function.update (Function.update (Function.update s.ρ 22 n1) 23 (p.catF j)) 24
        (p.shS j)) 25 (p.preS j), μ1, r1⟩ := by
    simp [Sm.step, slEv, h21, h20, h11, ← e3, Function.update_apply]
  have hjL : j*(p.L+1)*2 ≤ p.catF j := by omega
  have hjn : j*p.nmax ≤ p.shS j := by omega
  have hjp : j*(p.L+1) ≤ p.preS j := by omega
  have hE := (W.catU ⟨j, hj⟩).hE
  rw [W.hUL ⟨j, hj⟩] at hE
  simp only [Fin.val_mk] at hE
  have := W.hB; have := W.lay1; have := W.lay2; have := W.lay3; have := W.lay4; have := W.hsp
  have := W.shS_le j hj; have := W.preS_le j hj; have := W.preS_ge j; have := W.shS_ge j
  have hcf : p.catF j ≤ B := by omega
  have hsf : p.shS j ≤ B := by omega
  have hpf : p.preS j ≤ B := by omega
  have hjL' : j*(p.L+1) ≤ B := by omega
  have hjL2 : j*(p.L+1)*2 ≤ B := by omega
  have hjn' : j*p.nmax ≤ B := by omega
  have hL1 : p.L+1 ≤ B := by omega
  have hB2 : 2 ≤ B := by have := W.std.2; omega
  have hB1 : 1 ≤ B := by omega
  have ok1 : Sm.ok (osx5rEnv b1 b2 c1 c2) lim P d B (.call b1 [v 8, v 16, v 17, v 20, v 5] 22) s :=
    osx5r_ok_row b1 b2 c2 22 hF1 W.std (by omega) _ s
      (by intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> simp [slRok])
      (by rw [hargs1, hm, hr]; exact hrow)
  have hargs2 : [v 22, v 5, v 23, v 11, v 12, v 24, v 25].map (slEv
      (Function.update (Function.update (Function.update (Function.update s.ρ 22 n1) 23 (p.catF j)) 24
        (p.shS j)) 25 (p.preS j))) = p.unitArgs n1 j := by
    simp [slEv, Function.update_apply, h5, h11, h12, OSX5RP.unitArgs]
  have ok5 : Sm.ok (osx5rEnv b1 b2 c1 c2) lim P d B (.call b2 [v 22, v 5, v 23, v 11, v 12, v 24, v 25] 26)
      ⟨Function.update (Function.update (Function.update (Function.update s.ρ 22 n1) 23 (p.catF j)) 24
        (p.shS j)) 25 (p.preS j), μ1, r1⟩ :=
    osx5r_ok_unit b1 b2 c1 26 hb hF2 W.std (by omega) _ _
      (by intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [slRok])
      (by rw [hargs2]; exact hunit)
  simp only [smOk, osx5rBody, hs1, hs2, hs3, hs4]
  refine ⟨ok1, ?_, ?_, ?_, ok5, trivial⟩
  · simp [Sm.ok, slRok, slEv, Function.update_apply, h18, h20, h11, ← e1]
    omega
  · simp [Sm.ok, slRok, slEv, Function.update_apply, h19, h20, h12, ← e2]
    omega
  · simp [Sm.ok, slRok, slEv, Function.update_apply, h21, h20, h11, ← e3]
    omega

theorem osx5r_body_cost (W : OSX5RW p lim mem live T R e U q) (b1 b2 c1 c2 : ℕ)
    (hb : b2 ≠ b1) (j : ℕ) (hj : j < p.F) (s : SlSt)
    (hs : osx5rI p r₀ mem live s j) (hI : OSX5RInv p mem live U q j (p.run (mem, live) j)) :
    smCost (osx5rEnv b1 b2 c1 c2) (osx5rBody b1 b2) s ≤
      200+c1*(p.S+1)+c2*(h2Q3OSReqW (U ⟨j, hj⟩).n p.L+p.nmax+p.L+2) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h8, h10, h11, h12, h16, h17, h18, h19, h21, h20, hm, hr⟩ := hs
  obtain ⟨o1, o2, o3, o4, o5⟩ := W.row_out hI hj
  have hargs1 : [v 8, v 16, v 17, v 20, v 5].map (slEv s.ρ) = p.rowArgs j := by
    simp [slEv, h8, h16, h17, h20, h5, OSX5RP.rowArgs]
  have hs1 : Sm.step (osx5rEnv b1 b2 c1 c2) (.call b1 [v 8, v 16, v 17, v 20, v 5] 22) s =
      ⟨Function.update s.ρ 22 (osx5RowFn.O (p.rowArgs j) (p.run (mem, live) j).1),
        osx5RowFn.M (p.rowArgs j) (p.run (mem, live) j).1,
        osx5RowFn.R (p.rowArgs j) (p.run (mem, live) j).2⟩ := by
    rw [osx5r_step_row, hargs1, hm, hr]
  have hargs2 : [v 22, v 5, v 23, v 11, v 12, v 24, v 25].map (slEv
      (Function.update (Function.update (Function.update (Function.update s.ρ 22
        (osx5RowFn.O (p.rowArgs j) (p.run (mem, live) j).1)) 23 (p.catF j)) 24 (p.shS j)) 25
        (p.preS j))) = p.unitArgs (U ⟨j, hj⟩).n j := by
    rw [← o1]
    simp [slEv, Function.update_apply, h5, h11, h12, OSX5RP.unitArgs]
  have e1 : p.cat+p.τ*p.F*(p.L+1)*2+j*(p.L+1)*2 = p.catF j := by unfold OSX5RP.catF; ring
  have e2 : p.sh+p.z*p.F*p.nmax+j*p.nmax = p.shS j := by unfold OSX5RP.shS; ring
  have e3 : p.pre+p.z*p.F*(p.L+1)+j*(p.L+1) = p.preS j := by unfold OSX5RP.preS; ring
  have hs2 : Sm.step (osx5rEnv b1 b2 c1 c2)
      (.set 23 (v 18 +' ((v 20 *' (v 11 +' k 1)) *' k 2)))
      ⟨Function.update s.ρ 22 (osx5RowFn.O (p.rowArgs j) (p.run (mem, live) j).1),
        osx5RowFn.M (p.rowArgs j) (p.run (mem, live) j).1,
        osx5RowFn.R (p.rowArgs j) (p.run (mem, live) j).2⟩ =
      ⟨Function.update (Function.update s.ρ 22 (osx5RowFn.O (p.rowArgs j) (p.run (mem, live) j).1)) 23
        (p.catF j), osx5RowFn.M (p.rowArgs j) (p.run (mem, live) j).1,
        osx5RowFn.R (p.rowArgs j) (p.run (mem, live) j).2⟩ := by
    simp [Sm.step, slEv, h18, h20, h11, ← e1, Function.update_apply]
  have hs3 : Sm.step (osx5rEnv b1 b2 c1 c2) (.set 24 (v 19 +' (v 20 *' v 12)))
      ⟨Function.update (Function.update s.ρ 22 (osx5RowFn.O (p.rowArgs j) (p.run (mem, live) j).1)) 23
        (p.catF j), osx5RowFn.M (p.rowArgs j) (p.run (mem, live) j).1,
        osx5RowFn.R (p.rowArgs j) (p.run (mem, live) j).2⟩ =
      ⟨Function.update (Function.update (Function.update s.ρ 22
        (osx5RowFn.O (p.rowArgs j) (p.run (mem, live) j).1)) 23 (p.catF j)) 24 (p.shS j),
        osx5RowFn.M (p.rowArgs j) (p.run (mem, live) j).1,
        osx5RowFn.R (p.rowArgs j) (p.run (mem, live) j).2⟩ := by
    simp [Sm.step, slEv, h19, h20, h12, ← e2, Function.update_apply]
  have hs4 : Sm.step (osx5rEnv b1 b2 c1 c2) (.set 25 (v 21 +' (v 20 *' (v 11 +' k 1))))
      ⟨Function.update (Function.update (Function.update s.ρ 22
        (osx5RowFn.O (p.rowArgs j) (p.run (mem, live) j).1)) 23 (p.catF j)) 24 (p.shS j),
        osx5RowFn.M (p.rowArgs j) (p.run (mem, live) j).1,
        osx5RowFn.R (p.rowArgs j) (p.run (mem, live) j).2⟩ =
      ⟨Function.update (Function.update (Function.update (Function.update s.ρ 22
        (osx5RowFn.O (p.rowArgs j) (p.run (mem, live) j).1)) 23 (p.catF j)) 24 (p.shS j)) 25 (p.preS j),
        osx5RowFn.M (p.rowArgs j) (p.run (mem, live) j).1,
        osx5RowFn.R (p.rowArgs j) (p.run (mem, live) j).2⟩ := by
    simp [Sm.step, slEv, h21, h20, h11, ← e3, Function.update_apply]
  have hc1 : (osx5rEnv b1 b2 c1 c2).Tc b1 (p.rowArgs j) = c1*(p.S+1) := by
    rw [(osx5rEnv_row b1 b2 c1 c2).2.2.2]
    simp [OSX5RP.rowArgs, osx5RowFn, osx5A]
  have hc2 : (osx5rEnv b1 b2 c1 c2).Tc b2 (p.unitArgs (U ⟨j, hj⟩).n j) =
      c2*(h2Q3OSReqW (U ⟨j, hj⟩).n p.L+p.nmax+p.L+2) := by
    rw [(osx5rEnv_unit b1 b2 c1 c2 hb).2.2.2]
    simp [OSX5RP.unitArgs, osx5UnitFn, osx5A]
  simp only [smCost, osx5rBody, hs1, hs2, hs3, hs4, Sm.cost, hargs1, hargs2, hc1, hc2]
  simp [Expr.cost]
  omega

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5ReqCore` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the program meets its loop specification
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

variable {p : OSX5RP} {lim : Limits} {mem : ℕ → ℤ} {live : Set ℤ} {T R e : ℕ}
  {U : Fin p.F → UnitSpec} {q : ∀ f, Word (U f).n} {r₀ dsc geo partTab pickTab qwTab : ℕ}

theorem OSX5RW.inv_run (W : OSX5RW p lim mem live T R e U q) :
    ∀ j, j ≤ p.F → OSX5RInv p mem live U q j (p.run (mem, live) j)
  | 0, _ => ⟨fun y _ _ _ => rfl, Set.Subset.refl _, fun f hf h => absurd h (by omega)⟩
  | j+1, hj => W.inv_step (W.inv_run j (by omega)) (by omega)

/-- The cost bound of the whole program. -/
theorem osx5r_cost (W : OSX5RW p lim mem live T R e U q) (b1 b2 c1 c2 : ℕ)
    (hb : b2 ≠ b1) (H : OSX5RH lim mem live p r₀ dsc geo partTab pickTab qwTab) :
    m3cost (osx5rEnv b1 b2 c1 c2) osx5rPre (osx5rBody b1 b2) [] 20 (v 10) p.F
      (m3init [r₀, p.z, p.cat, p.sh, p.pre, p.ws] mem live) ≤
    (400+c1+c2)*((∑ f : Fin p.F, h2Q3OSReqW (U f).n p.L)+(p.S+1)*(p.F+1)+
      (p.F+1)*(p.nmax+p.L+2)) := by
  unfold m3cost
  have hpre : smCost (osx5rEnv b1 b2 c1 c2) osx5rPre (m3init [r₀, p.z, p.cat, p.sh, p.pre, p.ws] mem live) ≤ 300 := by
    simp [smCost, Sm.cost, osx5rPre, Expr.cost]
  have hit : ∀ j ∈ Finset.range p.F, (v 10).cost+smCost (osx5rEnv b1 b2 c1 c2) (osx5rBody b1 b2)
      (smIter (osx5rEnv b1 b2 c1 c2) (osx5rBody b1 b2) 20
        (smRun (osx5rEnv b1 b2 c1 c2) osx5rPre (m3init [r₀, p.z, p.cat, p.sh, p.pre, p.ws] mem live)) j)+7 ≤
      210+c1*(p.S+1)+c2*(p.nmax+p.L+2)+c2*(if h : j < p.F then h2Q3OSReqW (U ⟨j, h⟩).n p.L else 0) := by
    intro j hj
    have hj' : j < p.F := Finset.mem_range.1 hj
    have := osx5r_body_cost W b1 b2 c1 c2 hb j hj' _
      (osx5r_I_iter b1 b2 c1 c2 hb H j) (W.inv_run j hj'.le)
    rw [dif_pos hj']
    simp only [Expr.cost, osx5rS0] at this ⊢
    nlinarith
  have hsum := Finset.sum_le_sum hit
  have hfin : ∑ j ∈ Finset.range p.F, (if h : j < p.F then h2Q3OSReqW (U ⟨j, h⟩).n p.L else 0) =
      ∑ f : Fin p.F, h2Q3OSReqW (U f).n p.L := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => if h : j < p.F then h2Q3OSReqW (U ⟨j, h⟩).n p.L else 0)]
    exact Finset.sum_congr rfl fun f _ => by simp [f.isLt]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.mul_sum, hfin] at hsum
  have hpost : smCost (osx5rEnv b1 b2 c1 c2) [] (smIter (osx5rEnv b1 b2 c1 c2) (osx5rBody b1 b2) 20
      (smRun (osx5rEnv b1 b2 c1 c2) osx5rPre (m3init [r₀, p.z, p.cat, p.sh, p.pre, p.ws] mem live)) p.F) = 0 := rfl
  rw [hpost]
  simp only [Expr.cost] at *
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  generalize (∑ f : Fin p.F, h2Q3OSReqW (U f).n p.L) = X at *
  have hN : 2 ≤ p.nmax+p.L+2 := by omega
  generalize p.nmax+p.L+2 = N at *
  have a1 : p.F*(c1*(p.S+1)) ≤ c1*((p.S+1)*(p.F+1)) := by
    rw [show p.F*(c1*(p.S+1)) = c1*((p.S+1)*p.F) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_succ _))
  have a2 : p.F*(c2*N) ≤ c2*((p.F+1)*N) := by
    rw [show p.F*(c2*N) = c2*(p.F*N) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have a3 : 306+218*p.F ≤ 400*((p.F+1)*N) := by nlinarith
  nlinarith [Nat.zero_le (c1*X), Nat.zero_le (c2*X), Nat.zero_le (c1*((p.S+1)*(p.F+1))),
    Nat.zero_le (c2*((p.F+1)*N)), Nat.zero_le (400*X), Nat.zero_le (400*((p.S+1)*(p.F+1)))]

end

end Frontier
end APSPResearch

end

-- ported by pkg/scripts/port.py

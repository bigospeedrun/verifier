import Submission.M100
import Submission.M128
import Submission.M4
import Submission.M90
import Submission.M92
import Submission.M93
import Submission.M94
import Submission.M96
import Submission.M99

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `FrontierH2_Q3_MargM9Code` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `copy` (M9): the code and the pure iteration

Frame `[F, desc, kp, keys, ktp, ya, dp, vp, cols, cl]`; registers `10 t, 11 f, 12 bad, 13 idx,
14 stride, 15 code, 16 pref, 17 kt, 18 pw, 19 slot, 20 base, 21 q/target, 22 z`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- `z := 1` iff some output dimension is `0`. -/
def h2q3m9Z : Stmt :=
  .set 22 (k 0) ;; Stmt.for 11 (v 0) (.ite (M (v 6 +' v 11) =' k 0) (.set 22 (k 1)) .skip)

/-- One unit `f = v 11` of the key at `base = v 20`. -/
def h2q3m9B : Stmt :=
  .set 15 (M (v 20 +' (v 11 +' v 11))) ;;
  .ite (v 15 <' k 0) (.set 12 (k 1)) (
    .set 16 (M (v 1 +' k 2 +' (v 11 +' v 11))) ;;
    .set 17 (M (v 4 +' (v 11 +' v 11))) ;;
    .set 18 (M (v 4 +' (v 11 +' v 11) +' k 1)) ;;
    .set 21 (v 17 +' v 16 *' v 18 +' v 15) ;;
    .set 19 (M (v 21)) ;;
    .ite (v 19 <' k 0) (.set 12 (k 1)) (
      .set 13 (v 13 +' v 19 *' v 14) ;;
      .set 14 (v 14 *' M (v 6 +' v 11))))

def h2q3m9Inner : Stmt := Stmt.for 11 (v 0) (.ite (v 12 =' k 0) h2q3m9B .skip)

/-- One key `t = v 10`. -/
def h2q3m9T : Stmt :=
  .set 20 (v 2 +' v 10 *' (v 0 +' v 0)) ;; .set 12 (v 22) ;; .set 13 (k 0) ;; .set 14 (k 1) ;;
  h2q3m9Inner ;;
  .set 21 (v 7 +' v 10 *' v 8 +' v 9) ;;
  .ite (v 12 =' k 0) (.store (v 21) (M (v 5 +' v 13))) (.store (v 21) (k 0))

def h2q3m9Body : Stmt := h2q3m9Z ;; Stmt.for 10 (v 3) h2q3m9T

/-! ## The pure iteration over the units -/

section Pure

variable (mem : ℕ → ℤ) (desc kp ktp dp F t : ℕ)

def m9Code (j : ℕ) : ℤ := mem (kp+t*(2*F)+2*j)
def m9Q (j : ℕ) : ℕ := (mem (ktp+2*j)).toNat+(mem (desc+2+2*j)).toNat*(mem (ktp+2*j+1)).toNat+
  (m9Code mem kp F t j).toNat
def m9Do (j : ℕ) : ℕ := (mem (dp+j)).toNat

/-- The state `(bad, idx, stride)` after the unit `j`. -/
def m9Step (s : ℕ × ℕ × ℕ) (j : ℕ) : ℕ × ℕ × ℕ :=
  if s.1 ≠ 0 then s else
  if m9Code mem kp F t j < 0 then (1, s.2) else
  if mem (m9Q mem desc kp ktp F t j) < 0 then (1, s.2) else
  (0, s.2.1+(mem (m9Q mem desc kp ktp F t j)).toNat*s.2.2, s.2.2*m9Do mem dp j)

def m9Iter (b0 : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (b0, 0, 1)
  | j+1 => m9Step mem desc kp ktp dp F t (m9Iter b0 j) j

/-- Bounds: `idx < stride ≤ ∏_{f<j} dout f` (all `dout ≥ 1`, slots below `dout`). -/
theorem m9Iter_bd (b0 : ℕ)
    (hd : ∀ j < F, 1 ≤ m9Do mem dp j)
    (hs : ∀ j < F, 0 ≤ m9Code mem kp F t j → 0 ≤ mem (m9Q mem desc kp ktp F t j) →
      (mem (m9Q mem desc kp ktp F t j)).toNat < m9Do mem dp j) :
    ∀ j ≤ F, (m9Iter mem desc kp ktp dp F t b0 j).2.1 < (m9Iter mem desc kp ktp dp F t b0 j).2.2 ∧
      (m9Iter mem desc kp ktp dp F t b0 j).2.2 ≤ ∏ f ∈ Finset.range j, m9Do mem dp f := by
  intro j
  induction j with
  | zero => intro _; simp [m9Iter]
  | succ j ih =>
    intro hj
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hdj := hd j (by omega)
    have hsj := hs j (by omega)
    simp only [m9Iter, m9Step, Finset.prod_range_succ]
    generalize m9Iter mem desc kp ktp dp F t b0 j = s at *
    obtain ⟨b, i, st⟩ := s
    simp only at h1 h2 ⊢
    have hm : st ≤ st * m9Do mem dp j := Nat.le_mul_of_pos_right _ hdj
    have hm2 : st * m9Do mem dp j ≤ (∏ f ∈ Finset.range j, m9Do mem dp f) * m9Do mem dp j :=
      Nat.mul_le_mul_right _ h2
    split_ifs with c1 c2 c3 <;> simp only at * <;> try omega
    · refine ⟨?_, hm2⟩
      have := hsj (by omega) (by omega)
      calc i + (mem (m9Q mem desc kp ktp F t j)).toNat * st
          < st + (mem (m9Q mem desc kp ktp F t j)).toNat * st := by omega
        _ = ((mem (m9Q mem desc kp ktp F t j)).toNat + 1) * st := by ring
        _ ≤ m9Do mem dp j * st := Nat.mul_le_mul_right _ this
        _ = st * m9Do mem dp j := by ring
    all_goals exact ⟨by omega, by omega⟩

/-- Exactness with `b0 = 0`. -/
theorem m9Iter_ex :
    ∀ j ≤ F, ((m9Iter mem desc kp ktp dp F t 0 j).1 = 0 ↔
        ∀ f < j, 0 ≤ m9Code mem kp F t f ∧ 0 ≤ mem (m9Q mem desc kp ktp F t f)) ∧
      ((m9Iter mem desc kp ktp dp F t 0 j).1 = 0 →
        (m9Iter mem desc kp ktp dp F t 0 j).2.1 = ∑ f ∈ Finset.range j,
          (mem (m9Q mem desc kp ktp F t f)).toNat * ∏ g ∈ Finset.range f, m9Do mem dp g ∧
        (m9Iter mem desc kp ktp dp F t 0 j).2.2 = ∏ f ∈ Finset.range j, m9Do mem dp f) := by
  intro j
  induction j with
  | zero => intro _; simp [m9Iter]
  | succ j ih =>
    intro hj
    obtain ⟨h1, h2⟩ := ih (by omega)
    simp only [m9Iter, m9Step, Finset.prod_range_succ, Finset.sum_range_succ]
    generalize m9Iter mem desc kp ktp dp F t 0 j = s at *
    obtain ⟨b, i, st⟩ := s
    simp only at h1 h2 ⊢
    by_cases hb : b = 0
    · subst hb
      obtain ⟨e1, e2⟩ := h2 rfl
      by_cases c2 : m9Code mem kp F t j < 0
      · simp only [c2, ite_true, ite_false, ne_eq, not_true_eq_false]
        refine ⟨⟨fun h => by omega, fun h => ?_⟩, fun h => by omega⟩
        have := h j (by omega); omega
      · by_cases c3 : mem (m9Q mem desc kp ktp F t j) < 0
        · simp only [c2, c3, ite_true, ite_false, ne_eq, not_true_eq_false]
          refine ⟨⟨fun h => by omega, fun h => ?_⟩, fun h => by omega⟩
          have := h j (by omega); omega
        · simp only [c2, c3, ite_true, ite_false, ne_eq, not_true_eq_false]
          refine ⟨⟨fun _ f hf => ?_, fun _ => trivial⟩, fun _ => ⟨?_, ?_⟩⟩
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hf with hf | rfl
            · exact h1.mp rfl f hf
            · exact ⟨by omega, by omega⟩
          · rw [e1, e2]
          · rw [e2]
    · simp only [hb, ite_true, ne_eq, not_false_eq_true]
      refine ⟨⟨fun h => h.elim, fun h => ?_⟩, fun h => h.elim⟩
      exact absurd (h1.mpr fun f hf => h f (by omega)) hb

end Pure

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM9Zero` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `copy` (M9): the zero-dimension scan
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem m9_zloop {σ : State} {r : Set ℤ} {F dp : ℕ} (hS : Std lim)
    (l0 : σ.loc 0 = F) (l6 : σ.loc 6 = dp) (l22 : σ.loc 22 = 0) (hsp : dp+F ≤ lim.space)
    (hl : ∀ j < F, ((dp+j : ℕ) : ℤ) ∈ r) :
    IEnds lim P d (Stmt.for 11 (v 0) (.ite (M (v 6 +' v 11) =' k 0) (.set 22 (k 1)) .skip))
      σ r (40*F+40) fun σ' r' => (∀ x, x ≠ 11 → x ≠ 22 → σ'.loc x = σ.loc x) ∧ σ'.mem = σ.mem ∧
      r' = r ∧ (σ'.loc 22 = if ∃ f < F, σ.mem (dp+f) = 0 then 1 else 0) := by
  have hw := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  refine IEnds.for (fun j σ1 r1 => (∀ x, x ≠ 11 → x ≠ 22 → σ1.loc x = σ.loc x) ∧ σ1.mem = σ.mem ∧
      r1 = r ∧ (σ1.loc 22 = if ∃ f < j, σ.mem (dp+f) = 0 then 1 else 0)) F 30 ?_ ?_ ?_ ?_
    (cS _ (by omega)) ?_
  · refine ⟨fun x h1 h2 => by simp [Function.update_apply, h1], rfl, rfl, ?_⟩
    simp [Function.update_apply, l22]
  · rintro j σ1 r1 hj hl11 ⟨hloc, hm, hr, h22⟩
    subst hr
    have e6 : σ1.loc 6 = dp := by rw [hloc 6 (by omega) (by omega)]; exact l6
    have hdj : (dp : ℤ) + j < lim.space := by omega
    have hlj : (dp : ℤ) + j ∈ r1 := by exact_mod_cast hl j hj
    have ta : ((dp : ℤ) + (j : ℤ)).toNat = dp + j := by omega
    refine IEnds.ite (by m5s [e6, hl11]) (by m5s [e6, hl11, hlj]) (fun hc => ?_) (fun hc => ?_)
      (by simp [Cond.cost, Expr.cost])
    · refine IEnds.set (by m5s []) (by m5s []) (by simp [Expr.cost]) ?_
      have hz : σ.mem (dp+j) = 0 := by
        simp only [Cond.Holds, Expr.val, e6, hl11, ta, hm] at hc
        simpa using hc
      refine ⟨by simp [Function.update_apply, hl11], fun x h1 h2 => ?_, hm, rfl, ?_⟩
      · simp [Function.update_apply, h1, h2, hloc x h1 h2]
      · have hex : ∃ f < j+1, σ.mem (dp+f) = 0 := ⟨j, by omega, hz⟩
        simp [Function.update_apply, Expr.val]; exact ⟨j, le_rfl, hz⟩
    · have hz : σ.mem (dp+j) ≠ 0 := by
        intro h
        apply hc
        simp only [Cond.Holds, Expr.val, e6, hl11, ta, hm]
        simpa using h
      refine IEnds.skip ⟨by simp [Function.update_apply, hl11],
        fun x h1 h2 => by simp [Function.update_apply, h1, hloc x h1 h2], hm, rfl, ?_⟩
      simp only [Function.update_apply, show (22:ℕ) ≠ 11 by omega, if_false]
      rw [h22]
      have : (∃ f < j+1, σ.mem (dp+f) = 0) ↔ ∃ f < j, σ.mem (dp+f) = 0 := by
        constructor
        · rintro ⟨f, hf, h⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hf with hf | rfl
          · exact ⟨f, hf, h⟩
          · exact absurd h hz
        · rintro ⟨f, hf, h⟩; exact ⟨f, by omega, h⟩
      simp only [this]
  · intro σ1 r1 hl11 h; exact h
  · intro j σ1 r1 hj hl11 ⟨hloc, hm, hr, h22⟩
    have e0 : σ1.loc 0 = F := by rw [hloc 0 (by omega) (by omega)]; exact l0
    exact ⟨by m5s [e0], by m5s [e0], by m5s [e0]⟩
  · simp [Expr.cost]; nlinarith

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM9Round` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `copy` (M9): one unit of a key
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem m9_round {σ : State} {r : Set ℤ} {F desc kp ktp dp t j b i st : ℕ} (hS : Std lim)
    (e0 : σ.loc 0 = F) (e1 : σ.loc 1 = desc) (e4 : σ.loc 4 = ktp) (e6 : σ.loc 6 = dp)
    (e20 : σ.loc 20 = ((kp+t*(2*F) : ℕ) : ℤ)) (e11 : σ.loc 11 = j)
    (e12 : σ.loc 12 = b) (e13 : σ.loc 13 = i) (e14 : σ.loc 14 = st) (hj : j < F)
    (hc : ((kp+t*(2*F)+2*j : ℕ) : ℤ) ∈ r ∧ kp+t*(2*F)+2*j < lim.space)
    (hd : ((desc+2+2*j : ℕ) : ℤ) ∈ r ∧ desc+2+2*j < lim.space)
    (hk0 : ((ktp+2*j : ℕ) : ℤ) ∈ r ∧ ktp+2*j+1 < lim.space)
    (hk1 : ((ktp+2*j+1 : ℕ) : ℤ) ∈ r)
    (hp : ((dp+j : ℕ) : ℤ) ∈ r ∧ dp+j < lim.space)
    (nn : 0 ≤ σ.mem (desc+2+2*j) ∧ 0 ≤ σ.mem (ktp+2*j) ∧ 0 ≤ σ.mem (ktp+2*j+1) ∧
      0 ≤ σ.mem (dp+j))
    (hQ : 0 ≤ σ.mem (kp+t*(2*F)+2*j) →
      ((m9Q σ.mem desc kp ktp F t j : ℕ) : ℤ) ∈ r ∧ m9Q σ.mem desc kp ktp F t j < lim.space ∧
      (0 ≤ σ.mem (m9Q σ.mem desc kp ktp F t j) →
        (σ.mem (m9Q σ.mem desc kp ktp F t j)).toNat < m9Do σ.mem dp j))
    (hbd : b = 0 → i < st ∧ st * m9Do σ.mem dp j ≤ lim.space) :
    IEnds lim P d (.ite (v 12 =' k 0) h2q3m9B .skip) σ r 200 fun σ' r' =>
      (∀ x, (x ≤ 11 ∨ x = 20 ∨ x = 22) → σ'.loc x = σ.loc x) ∧ σ'.mem = σ.mem ∧ r' = r ∧
      σ'.loc 12 = ((m9Step σ.mem desc kp ktp dp F t (b, i, st) j).1 : ℕ) ∧
      σ'.loc 13 = ((m9Step σ.mem desc kp ktp dp F t (b, i, st) j).2.1 : ℕ) ∧
      σ'.loc 14 = ((m9Step σ.mem desc kp ktp dp F t (b, i, st) j).2.2 : ℕ) := by
  have hw := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  obtain ⟨base, hbase⟩ : ∃ base, base = kp+t*(2*F) := ⟨_, rfl⟩
  obtain ⟨c, hcd⟩ : ∃ c, σ.mem (kp+t*(2*F)+2*j) = c := ⟨_, rfl⟩
  obtain ⟨kt, hkt⟩ : ∃ n : ℕ, σ.mem (ktp+2*j) = n := ⟨(σ.mem (ktp+2*j)).toNat, by omega⟩
  obtain ⟨pw, hpw⟩ : ∃ n : ℕ, σ.mem (ktp+2*j+1) = n := ⟨(σ.mem (ktp+2*j+1)).toNat, by omega⟩
  obtain ⟨pr, hpr⟩ : ∃ n : ℕ, σ.mem (desc+2+2*j) = n := ⟨(σ.mem (desc+2+2*j)).toNat, by omega⟩
  obtain ⟨dj, hdj⟩ : ∃ n : ℕ, σ.mem (dp+j) = n := ⟨(σ.mem (dp+j)).toNat, by omega⟩
  simp only [m9Step, m9Q, m9Code, m9Do, hcd, hkt, hpw, hpr, hdj, Int.toNat_natCast] at hQ hbd ⊢
  rw [← hbase] at e20 hc
  rw [← hbase] at hcd
  refine IEnds.ite (by m5s [e12]) (by m5s [e12]) (fun h => ?_) (fun h => ?_) (by simp [Cond.cost, Expr.cost])
  · have hb0 : b = 0 := by simp only [Cond.Holds, Expr.val, e12] at h; exact_mod_cast h
    subst hb0
    obtain ⟨hi, hst⟩ := hbd rfl
    have hjj : (j : ℤ) + j ≤ lim.word := by have := cS (2*j) (by omega); push_cast at this; linarith
    have b1 : (((base:ℤ)) + ((j:ℤ)+(j:ℤ))) ≤ lim.word := by
      have := cS (base+2*j) (by omega); push_cast at this; linarith
    have ta : (((base:ℤ)) + ((j:ℤ)+(j:ℤ))).toNat = base+2*j := by omega
    have hcr : (((base:ℤ)) + ((j:ℤ)+(j:ℤ))) ∈ r := by
      have := hc.1; push_cast at this; convert this using 1; ring
    have hcs : (base:ℤ) + ((j:ℤ)+(j:ℤ)) < lim.space := by have := hc.2; omega
    have bw : (base : ℤ) ≤ lim.word := cS base (by omega)
    unfold h2q3m9B
    refine h2q3m5_seqSet (by m5s [e20, e11, ta, hcr, hcs, hjj, b1, bw]) (by m5s [e20, e11, ta, hcr])
      (by simp [Expr.cost]) ?_
    refine IEnds.ite (by m5s []) (by m5s []) (fun h1 => ?_) (fun h1 => ?_) (by simp [Cond.cost, Expr.cost])
    · have hcn : c < 0 := by simpa [Cond.Holds, Expr.val, Function.update_apply, e20, e11, ta, hcd] using h1
      refine IEnds.set (by m5s []) (by m5s []) (by simp [Expr.cost]) ?_
      refine ⟨fun x hx => ?_, rfl, rfl, ?_, ?_, ?_⟩
      · simp [Function.update_apply, show x ≠ 12 by omega, show x ≠ 15 by omega]
      all_goals simp [Function.update_apply, Expr.val, hcn, e13, e14]
    · have hc0 : 0 ≤ c := by
        by_contra hneg
        apply h1
        simp [Cond.Holds, Expr.val, Function.update_apply, e20, e11, ta, hcd]; omega
      obtain ⟨hqr, hqs, hqd⟩ := hQ hc0
      obtain ⟨c', rfl⟩ : ∃ n : ℕ, c = n := ⟨c.toNat, by omega⟩
      simp only [Int.toNat_natCast] at hqr hqs hqd
      have tb : (((desc:ℤ)) + 2 + ((j:ℤ)+(j:ℤ))).toNat = desc+2+2*j := by omega
      have tc : (((ktp:ℤ)) + ((j:ℤ)+(j:ℤ))).toNat = ktp+2*j := by omega
      have td : (((ktp:ℤ)) + ((j:ℤ)+(j:ℤ)) + 1).toNat = ktp+2*j+1 := by omega
      have rb : (((desc:ℤ)) + 2 + ((j:ℤ)+(j:ℤ))) ∈ r := by
        have := hd.1; push_cast at this; convert this using 1; ring
      have rc : (((ktp:ℤ)) + ((j:ℤ)+(j:ℤ))) ∈ r := by
        have := hk0.1; push_cast at this; convert this using 1; ring
      have rd : (((ktp:ℤ)) + ((j:ℤ)+(j:ℤ)) + 1) ∈ r := by
        have := hk1; push_cast at this; convert this using 1; ring
      have sb : (desc:ℤ) + 2 + ((j:ℤ)+(j:ℤ)) < lim.space := by have := hd.2; omega
      have sc : (ktp:ℤ) + ((j:ℤ)+(j:ℤ)) + 1 < lim.space := by have := hk0.2; omega
      have wb : (desc:ℤ) + 2 + ((j:ℤ)+(j:ℤ)) ≤ lim.word := by
        have := cS (desc+2+2*j) (by omega); push_cast at this; linarith
      have wb' : (desc:ℤ) + 2 ≤ lim.word := by
        have := cS (desc+2) (by omega); push_cast at this; linarith
      have wc : (ktp:ℤ) + ((j:ℤ)+(j:ℤ)) + 1 ≤ lim.word := by
        have := cS (ktp+2*j+1) (by omega); push_cast at this; linarith
      have wc' : (ktp:ℤ) + ((j:ℤ)+(j:ℤ)) ≤ lim.word := by linarith
      have wq : ((kt + pr*pw + c' : ℕ) : ℤ) ≤ lim.word := cS _ (by omega)
      have wq1 : ((pr*pw : ℕ) : ℤ) ≤ lim.word := cS _ (by omega)
      have wq2 : ((kt + pr*pw : ℕ) : ℤ) ≤ lim.word := cS _ (by omega)
      push_cast at wq wq1 wq2
      have wq3 : 0 ≤ (pr:ℤ)*pw := by positivity
      refine h2q3m5_seqSet (by m5s [e1, e11, tb, rb, sb, wb, wb', hpr]) (by m5s [e1, e11, tb, rb]) (by simp [Expr.cost]) ?_
      refine h2q3m5_seqSet (by m5s [e4, e11, tc, rc, sc, wc', hkt]) (by m5s [e4, e11, tc, rc]) (by simp [Expr.cost]) ?_
      refine h2q3m5_seqSet (by m5s [e4, e11, td, rd, sc, wc, wc', hpw]) (by m5s [e4, e11, td, rd]) (by simp [Expr.cost]) ?_
      refine h2q3m5_seqSet (by m5s [hpr, hpw, hkt, wq, wq1, wq2, wq3, tb, tc, td, e1, e4, e11, hcd, e20, ta]) (by m5s []) (by simp [Expr.cost]) ?_
      have tq : ((kt:ℤ) + (pr:ℤ)*(pw:ℤ) + (c':ℤ)).toNat = kt+pr*pw+c' := by
        have := Int.toNat_natCast (kt+pr*pw+c'); push_cast at this; exact this
      have rq : (kt:ℤ) + (pr:ℤ)*(pw:ℤ) + (c':ℤ) ∈ r := by push_cast at hqr; exact hqr
      have sq : (kt:ℤ) + (pr:ℤ)*(pw:ℤ) + (c':ℤ) < lim.space := by
        have : ((kt+pr*pw+c' : ℕ):ℤ) < lim.space := by exact_mod_cast hqs
        push_cast at this; exact this
      refine h2q3m5_seqSet (by m5s [tq, rq, sq, hpr, hpw, hkt, e1, e4, e11, hcd, e20, ta, tb, tc, td, wq, wq1, wq2, wq3])
        (by m5s [tq, rq, hpr, hpw, hkt, e1, e4, e11, hcd, e20, ta, tb, tc, td]) (by simp [Expr.cost]) ?_
      refine IEnds.ite (by m5s []) (by m5s []) (fun h2 => ?_) (fun h2 => ?_) (by simp [Cond.cost, Expr.cost])
      · have hsn : σ.mem (kt+pr*pw+c') < 0 := by
          simpa [Cond.Holds, Expr.val, Function.update_apply, tq, hpr, hpw, hkt, e1, e4, e11, hcd, e20, ta, tb, tc, td] using h2
        refine IEnds.set (by m5s []) (by m5s []) (by simp [Expr.cost]) ?_
        have h0 : ¬ (c' : ℤ) < 0 := by omega
        refine ⟨fun x hx => ?_, rfl, rfl, ?_, ?_, ?_⟩
        · simp [Function.update_apply, show x ≠ 12 by omega, show x ≠ 15 by omega,
            show x ≠ 16 by omega, show x ≠ 17 by omega, show x ≠ 18 by omega, show x ≠ 19 by omega,
            show x ≠ 21 by omega]
        all_goals simp [Function.update_apply, Expr.val, h0, hsn, e13, e14]
      · have hsn : 0 ≤ σ.mem (kt+pr*pw+c') := by
          by_contra hneg; apply h2
          simp [Cond.Holds, Expr.val, Function.update_apply, tq, hpr, hpw, hkt, e1, e4, e11, hcd, e20, ta, tb, tc, td]; omega
        obtain ⟨sn, hsn'⟩ : ∃ n : ℕ, σ.mem (kt+pr*pw+c') = n := ⟨_, (Int.toNat_of_nonneg hsn).symm⟩
        simp only [hsn', Int.toNat_natCast] at hqd
        have hqd := hqd (by positivity)
        have hmul : i + sn*st < lim.space := by
          have h1 := Nat.mul_le_mul_right st hqd; rw [Nat.succ_mul, Nat.mul_comm dj st] at h1; omega
        have wm : (sn:ℤ)*st ≤ lim.word := by
          have := cS (sn*st) (by omega); push_cast at this; exact this
        have wm2 : (i:ℤ) + sn*st ≤ lim.word := by
          have := cS (i+sn*st) (by omega); push_cast at this; exact this
        have wm3 : 0 ≤ (sn:ℤ)*st := by positivity
        have wm4 : (st:ℤ)*dj ≤ lim.word := by
          have := cS (st*dj) hst; push_cast at this; exact this
        have rp : (dp:ℤ) + j ∈ r := by have := hp.1; push_cast at this; exact this
        have sp : (dp:ℤ) + j < lim.space := by have := hp.2; omega
        have tp : ((dp:ℤ) + j).toNat = dp + j := by omega
        have lc : ∀ z, z ≠ 0 → True := fun _ _ => trivial
        refine h2q3m5_seqSet (by m5s [hsn', tq, hpr, hpw, hkt, e1, e4, e11, hcd, e20, ta, tb, tc, td, e13, e14, wm, wm2, wm3])
          (by m5s [hsn', tq, hpr, hpw, hkt, e1, e4, e11, hcd, e20, ta, tb, tc, td]) (by simp [Expr.cost]) ?_
        refine h2q3m5_lastSet (by m5s [e6, e11, e14, tp, rp, sp, hdj, wm4]) (by m5s [e6, e11, rp, tp]) (by simp [Expr.cost]) ?_
        have h0 : ¬ (c' : ℤ) < 0 := by omega
        have h0' : ¬ ((σ.mem (kt+pr*pw+c')) < 0) := by omega
        have h0'' : ¬ ((sn : ℤ) < 0) := by omega
        refine ⟨fun x hx => ?_, rfl, rfl, ?_, ?_, ?_⟩
        · simp [Function.update_apply, show x ≠ 12 by omega, show x ≠ 13 by omega, show x ≠ 14 by omega,
            show x ≠ 15 by omega, show x ≠ 16 by omega, show x ≠ 17 by omega, show x ≠ 18 by omega,
            show x ≠ 19 by omega, show x ≠ 21 by omega]
        all_goals simp [Function.update_apply, Expr.val, h0, h0', h0'', hsn', e12, e13, e14, tp, e6, e11, hdj, tq, hpr, hpw, hkt, e1, e4, hcd, e20, ta, tb, tc, td]
  · have hb0 : b ≠ 0 := by
      intro hb; apply h; simp only [Cond.Holds, Expr.val, e12, hb]
    refine IEnds.skip ⟨fun x hx => rfl, rfl, rfl, ?_, ?_, ?_⟩ <;>
      simp [hb0, e12, e13, e14]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM9Inner` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `copy` (M9): the loop over the units of a key
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem m9Iter_bad (mem : ℕ → ℤ) (desc kp ktp dp F t b0 : ℕ) (h : b0 ≠ 0) :
    ∀ j, (m9Iter mem desc kp ktp dp F t b0 j).1 ≠ 0
  | 0 => by simpa [m9Iter] using h
  | j+1 => by
      have := m9Iter_bad mem desc kp ktp dp F t b0 h j
      simp only [m9Iter, m9Step]
      rw [if_pos this]; exact this

/-- The side conditions of the unit loop of key `t`. -/
def M9In (lim : Limits) (r : Set ℤ) (mem : ℕ → ℤ) (F desc kp ktp dp t b0 : ℕ) : Prop :=
  (∀ j < F, ((kp+t*(2*F)+2*j : ℕ) : ℤ) ∈ r ∧ kp+t*(2*F)+2*j < lim.space) ∧
  (∀ j < F, ((desc+2+2*j : ℕ) : ℤ) ∈ r ∧ desc+2+2*j < lim.space) ∧
  (∀ j < F, ((ktp+2*j : ℕ) : ℤ) ∈ r ∧ ktp+2*j+1 < lim.space ∧ ((ktp+2*j+1 : ℕ) : ℤ) ∈ r) ∧
  (∀ j < F, ((dp+j : ℕ) : ℤ) ∈ r ∧ dp+j < lim.space) ∧
  (∀ j < F, 0 ≤ mem (desc+2+2*j) ∧ 0 ≤ mem (ktp+2*j) ∧ 0 ≤ mem (ktp+2*j+1) ∧ 0 ≤ mem (dp+j)) ∧
  (∀ j < F, 0 ≤ mem (kp+t*(2*F)+2*j) →
    ((m9Q mem desc kp ktp F t j : ℕ) : ℤ) ∈ r ∧ m9Q mem desc kp ktp F t j < lim.space ∧
    (0 ≤ mem (m9Q mem desc kp ktp F t j) → (mem (m9Q mem desc kp ktp F t j)).toNat <
      m9Do mem dp j)) ∧
  (b0 = 0 → ∀ j < F, 1 ≤ m9Do mem dp j) ∧
  ∏ f ∈ Finset.range F, m9Do mem dp f ≤ lim.space

theorem m9_inner {σ : State} {r : Set ℤ} {F desc kp ktp dp t b0 : ℕ} (hS : Std lim)
    (e0 : σ.loc 0 = F) (e1 : σ.loc 1 = desc) (e4 : σ.loc 4 = ktp) (e6 : σ.loc 6 = dp)
    (e20 : σ.loc 20 = ((kp+t*(2*F) : ℕ) : ℤ)) (e12 : σ.loc 12 = b0) (e13 : σ.loc 13 = 0)
    (e14 : σ.loc 14 = 1) (hF : (F : ℤ) ≤ lim.word)
    (H : M9In lim r σ.mem F desc kp ktp dp t b0) :
    IEnds lim P d h2q3m9Inner σ r (230*F+30) fun σ' r' =>
      (∀ x, (x < 11 ∨ x = 20 ∨ x = 22) → σ'.loc x = σ.loc x) ∧ σ'.mem = σ.mem ∧ r' = r ∧
      σ'.loc 12 = ((m9Iter σ.mem desc kp ktp dp F t b0 F).1 : ℕ) ∧
      σ'.loc 13 = ((m9Iter σ.mem desc kp ktp dp F t b0 F).2.1 : ℕ) ∧
      σ'.loc 14 = ((m9Iter σ.mem desc kp ktp dp F t b0 F).2.2 : ℕ) := by
  obtain ⟨hc, hd, hk, hp, nn, hQ, hd1, hPd⟩ := H
  have hw := hS.const_le
  refine IEnds.for (fun j σ1 r1 => (∀ x, (x < 11 ∨ x = 20 ∨ x = 22) → σ1.loc x = σ.loc x) ∧
      σ1.mem = σ.mem ∧ r1 = r ∧
      σ1.loc 12 = ((m9Iter σ.mem desc kp ktp dp F t b0 j).1 : ℕ) ∧
      σ1.loc 13 = ((m9Iter σ.mem desc kp ktp dp F t b0 j).2.1 : ℕ) ∧
      σ1.loc 14 = ((m9Iter σ.mem desc kp ktp dp F t b0 j).2.2 : ℕ)) F 210 ?_ ?_ ?_ ?_ hF ?_
  · refine ⟨fun x hx => ?_, rfl, rfl, ?_, ?_, ?_⟩
    · simp [Function.update_apply, show x ≠ 11 by omega]
    all_goals simp [m9Iter, Function.update_apply, e12, e13, e14]
  · rintro j σ1 r1 hj hl11 ⟨hloc, hm, hr, h12, h13, h14⟩
    subst hr
    have bd := m9Iter_bd σ.mem desc kp ktp dp F t b0
    have hb : (m9Iter σ.mem desc kp ktp dp F t b0 j).1 = 0 →
        (m9Iter σ.mem desc kp ktp dp F t b0 j).2.1 < (m9Iter σ.mem desc kp ktp dp F t b0 j).2.2 ∧
        (m9Iter σ.mem desc kp ktp dp F t b0 j).2.2 * m9Do σ.mem dp j ≤ lim.space := by
      intro h0
      by_cases hb0 : b0 = 0
      · have h1 := hd1 hb0
        have := bd h1 (fun j hj a b => by
          have := hQ j hj a
          exact this.2.2 b) j (by omega)
        refine ⟨this.1, le_trans ?_ hPd⟩
        calc _ ≤ (∏ f ∈ Finset.range j, m9Do σ.mem dp f) * m9Do σ.mem dp j :=
              Nat.mul_le_mul_right _ this.2
          _ = ∏ f ∈ Finset.range (j+1), m9Do σ.mem dp f := (Finset.prod_range_succ _ _).symm
          _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le' (Finset.range_mono (by omega))
              (fun f hf _ => h1 f (by simpa using hf))
      · exact absurd h0 (m9Iter_bad σ.mem desc kp ktp dp F t b0 hb0 j)
    have key := m9_round (P := P) (d := d) (σ := σ1) (r := r1) (F := F) (desc := desc) (kp := kp) (ktp := ktp)
      (dp := dp) (t := t) (j := j) (hS := hS)
      (by rw [hloc 0 (by omega)]; exact e0) (by rw [hloc 1 (by omega)]; exact e1)
      (by rw [hloc 4 (by omega)]; exact e4) (by rw [hloc 6 (by omega)]; exact e6)
      (by rw [hloc 20 (by omega)]; exact e20) hl11 h12 h13 h14 hj
      (hc j hj) (hd j hj) ⟨(hk j hj).1, (hk j hj).2.1⟩ (hk j hj).2.2 (hp j hj)
      (by rw [hm]; exact nn j hj) (by rw [hm]; exact hQ j hj) (by rw [hm]; exact hb)
    refine key.mono (by omega) ?_
    rintro σ' r' ⟨hl, hm', hr', e12', e13', e14'⟩
    refine ⟨by rw [hl 11 (by omega)]; exact hl11, ⟨fun x hx => ?_, by rw [hm', hm], hr', ?_, ?_, ?_⟩⟩
    · simp only [Function.update_apply]
      split_ifs
      · omega
      · rw [hl x (by omega), hloc x hx]
    · simpa [Function.update_apply, m9Iter, hm] using e12'
    · simpa [Function.update_apply, m9Iter, hm] using e13'
    · simpa [Function.update_apply, m9Iter, hm] using e14'
  · intro σ1 r1 hl11 h; exact h
  · intro j σ1 r1 hj hl11 h
    have e0' : σ1.loc 0 = F := by rw [h.1 0 (by omega)]; exact e0
    exact ⟨trivial, by simpa [Expr.val] using e0', trivial⟩
  · simp [Expr.cost]; nlinarith

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM9Key` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `copy` (M9): one key

STATUS (M9 copy): DONE. `h2Q3M_m9_copy_done` in MargM9Part (c = 400). Chain: Code -> Zero -> Round -> Inner -> Key -> Cong
(congruence) -> Loop (`M9In_cong`) -> Outer (`m9_outer`) -> Link (`h2q3m9_link`) -> Done (`m9_Z`) -> Meets
(`m9_meets`) -> Part.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The value written for key `t`. -/
def m9Val (mem : ℕ → ℤ) (desc kp ktp dp ya F t b0 : ℕ) : ℤ :=
  if (m9Iter mem desc kp ktp dp F t b0 F).1 = 0 then
    mem (ya+(m9Iter mem desc kp ktp dp F t b0 F).2.1) else 0

theorem m9_key {σ : State} {r : Set ℤ} {F desc kp ktp ya dp vp cols cl t b0 : ℕ} (hS : Std lim)
    (e0 : σ.loc 0 = F) (e1 : σ.loc 1 = desc) (e2 : σ.loc 2 = kp) (e4 : σ.loc 4 = ktp)
    (e5 : σ.loc 5 = ya) (e6 : σ.loc 6 = dp) (e7 : σ.loc 7 = vp) (e8 : σ.loc 8 = cols)
    (e9 : σ.loc 9 = cl) (e10 : σ.loc 10 = t) (e22 : σ.loc 22 = b0) (hb0 : b0 ≤ 1)
    (hF : (F : ℤ) ≤ lim.word) (hbs : kp+t*(2*F) ≤ lim.space) (hFs : 2*F ≤ lim.space)
    (htg : vp+t*cols+cl < lim.space)
    (H : M9In lim r σ.mem F desc kp ktp dp t b0)
    (hY : (m9Iter σ.mem desc kp ktp dp F t b0 F).1 = 0 →
      ((ya+(m9Iter σ.mem desc kp ktp dp F t b0 F).2.1 : ℕ) : ℤ) ∈ r ∧
      ya+(m9Iter σ.mem desc kp ktp dp F t b0 F).2.1 < lim.space ∧
      |σ.mem (ya+(m9Iter σ.mem desc kp ktp dp F t b0 F).2.1)| ≤ lim.word) :
    IEnds lim P d h2q3m9T σ r (250*F+300) fun σ' r' =>
      (∀ x, (x ≤ 10 ∨ x = 22) → σ'.loc x = σ.loc x) ∧
      σ'.mem = Function.update σ.mem (vp+t*cols+cl) (m9Val σ.mem desc kp ktp dp ya F t b0) ∧
      r' = insert ((vp+t*cols+cl : ℕ) : ℤ) r := by
  have hw := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have hb1 : (b0 : ℤ) ≤ lim.word := by have : (b0 : ℤ) ≤ 1 := by exact_mod_cast hb0
                                       omega
  unfold h2q3m9T
  have tw : ((t*(2*F) : ℕ) : ℤ) ≤ lim.word := cS _ (by omega)
  have bw : ((kp+t*(2*F) : ℕ) : ℤ) ≤ lim.word := cS _ hbs
  have ff : (F:ℤ) + F ≤ lim.word := by have := cS (2*F) hFs; push_cast at this; linarith
  push_cast at tw bw
  have tw' : (t:ℤ)*((F:ℤ)+F) ≤ lim.word := by
    have : (t:ℤ)*((F:ℤ)+F) = t*(2*F) := by ring
    linarith
  have tnn : 0 ≤ (t:ℤ)*((F:ℤ)+F) := by positivity
  refine h2q3m5_seqSet (by m5s [e0, e2, e10, tw, bw, ff, tw', tnn]) (by m5s []) (by simp [Expr.cost]) ?_
  refine h2q3m5_seqSet (by m5s [e22, hb1]) (by m5s []) (by simp [Expr.cost]) ?_
  refine h2q3m5_seqSet (by m5s []) (by m5s []) (by simp [Expr.cost]) ?_
  refine h2q3m5_seqSet (by m5s []) (by m5s []) (by simp [Expr.cost]) ?_
  refine IEnds.seq (230*F+30) (m9_inner (F := F) (desc := desc) (kp := kp) (ktp := ktp) (dp := dp)
    (t := t) (b0 := b0) hS (by simp [e0]) (by simp [e1]) (by simp [e4]) (by simp [e6])
    (by simp [e2, e10, e0, Function.update_apply]; first | done | (left; ring) | ring)
    (by simp [e22]) (by simp) (by simp) hF H) ?_ (by simp [Expr.cost]; omega)
  rintro σ1 r1 ⟨hl, hm, hr, h12, h13, h14⟩
  subst hr
  have l7 : σ1.loc 7 = vp := by rw [hl 7 (by omega)]; simp [e7, Function.update_apply]
  have l8 : σ1.loc 8 = cols := by rw [hl 8 (by omega)]; simp [e8, Function.update_apply]
  have l9 : σ1.loc 9 = cl := by rw [hl 9 (by omega)]; simp [e9, Function.update_apply]
  have l10 : σ1.loc 10 = t := by rw [hl 10 (by omega)]; simp [e10, Function.update_apply]
  have l5 : σ1.loc 5 = ya := by rw [hl 5 (by omega)]; simp [e5, Function.update_apply]
  have tc : ((t*cols : ℕ) : ℤ) ≤ lim.word := cS _ (by omega)
  have tc2 : ((vp+t*cols : ℕ) : ℤ) ≤ lim.word := cS _ (by omega)
  have tc3 : ((vp+t*cols+cl : ℕ) : ℤ) ≤ lim.word := cS _ (by omega)
  have vw : ((vp : ℕ) : ℤ) ≤ lim.word := cS _ (by omega)
  push_cast at tc tc2 tc3
  have tnn2 : 0 ≤ (t:ℤ)*cols := by positivity
  refine h2q3m5_seqSet (by m5s [l7, l8, l9, l10, tc, tc2, tc3, vw, tnn2]) (by m5s []) (by simp [Expr.cost]; omega) ?_
  have ht : ((vp+t*cols+cl : ℕ) : ℤ) = (vp : ℤ) + (t:ℤ)*cols + cl := by push_cast; ring
  have hts : (vp : ℤ) + (t:ℤ)*cols + cl < lim.space := by rw [← ht]; exact_mod_cast htg
  have ht0 : 0 ≤ (vp : ℤ) + (t:ℤ)*cols + cl := by positivity
  refine IEnds.ite (by m5s [h12]) (by m5s [h12]) (fun hc => ?_) (fun hc => ?_)
    (by simp [Cond.cost, Expr.cost]; omega)
  · have hbad : (m9Iter σ.mem desc kp ktp dp F t b0 F).1 = 0 := by
      simpa [Cond.Holds, Expr.val, h12, Function.update_apply] using hc
    obtain ⟨hyr, hys, hyw⟩ := hY hbad
    have ya1 : ((ya : ℤ) + ((m9Iter σ.mem desc kp ktp dp F t b0 F).2.1 : ℕ)) < lim.space := by
      have : ((ya+(m9Iter σ.mem desc kp ktp dp F t b0 F).2.1 : ℕ) : ℤ) < lim.space := by exact_mod_cast hys
      push_cast at this; exact this
    have ya2 : ((ya : ℤ) + ((m9Iter σ.mem desc kp ktp dp F t b0 F).2.1 : ℕ)) ∈ r1 := by
      have := hyr; push_cast at this; exact this
    have ya3 : ((ya : ℤ) + ((m9Iter σ.mem desc kp ktp dp F t b0 F).2.1 : ℕ)).toNat =
        ya+(m9Iter σ.mem desc kp ktp dp F t b0 F).2.1 := by omega
    have ya4 : (0:ℤ) ≤ (ya : ℤ) + ((m9Iter σ.mem desc kp ktp dp F t b0 F).2.1 : ℕ) := by positivity
    have tg : ((vp : ℤ) + (t:ℤ)*cols + cl).toNat = vp+t*cols+cl := by omega
    refine h2q3m5_lastStore (by m5s []) (by m5s [l5, h13, ya1, ya2, ya3, ya4]) (by m5s [hts, ht0, l7, l8, l9, l10]) (by m5s []) (by m5s [l5, h13, ya2, ya3]) (by simp [Expr.cost]; omega) ?_
    refine ⟨fun x hx => ?_, ?_, ?_⟩
    · simp [Function.update_apply, show x ≠ 21 by omega, show x ≠ 20 by omega, show x ≠ 12 by omega,
        show x ≠ 13 by omega, show x ≠ 14 by omega, hl x (by omega)]
    · simp only [Expr.val, m9Val, hbad, if_true, hm, Function.update_apply, l5, h13, ya3, tg]
      simp [Op.eval, l7, l8, l9, l10, tg, ya3, l5, h13]
    · simp [Expr.val, Function.update_apply, Op.eval, l7, l8, l9, l10]
  · have hbad : (m9Iter σ.mem desc kp ktp dp F t b0 F).1 ≠ 0 := by
      intro h0; apply hc
      simp [Cond.Holds, Expr.val, h12, Function.update_apply, h0]
    have tg : ((vp : ℤ) + (t:ℤ)*cols + cl).toNat = vp+t*cols+cl := by omega
    refine h2q3m5_lastStore (by m5s []) (by m5s []) (by m5s [hts, ht0, l7, l8, l9, l10]) (by m5s []) (by m5s []) (by simp [Expr.cost]; omega) ?_
    refine ⟨fun x hx => ?_, ?_, ?_⟩
    · simp [Function.update_apply, show x ≠ 21 by omega, show x ≠ 20 by omega, show x ≠ 12 by omega,
        show x ≠ 13 by omega, show x ≠ 14 by omega, hl x (by omega)]
    · simp [Expr.val, m9Val, hbad, hm, Function.update_apply, Op.eval, l7, l8, l9, l10, tg]
    · simp [Expr.val, Function.update_apply, Op.eval, l7, l8, l9, l10]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM9Cong` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `copy` (M9): congruence of the pure iteration under writes outside the read cells
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- Outside the value range `[vp, vp+keys*cols)`. -/
def m9Out (vp n : ℕ) (y : ℕ) : Prop := y < vp ∨ vp+n ≤ y

section

variable (mem0 mem1 : ℕ → ℤ) (desc kp ktp dp F t vp n : ℕ)

theorem m9Q_cong (hag : ∀ y, m9Out vp n y → mem1 y = mem0 y)
    (hc : ∀ j < F, m9Out vp n (kp+t*(2*F)+2*j) ∧ m9Out vp n (desc+2+2*j) ∧
      m9Out vp n (ktp+2*j) ∧ m9Out vp n (ktp+2*j+1)) (j : ℕ) (hj : j < F) :
    m9Code mem1 kp F t j = m9Code mem0 kp F t j ∧ m9Q mem1 desc kp ktp F t j = m9Q mem0 desc kp ktp F t j := by
  obtain ⟨a, b, c, e⟩ := hc j hj
  have h1 : m9Code mem1 kp F t j = m9Code mem0 kp F t j := by
    simp only [m9Code]; exact hag _ a
  refine ⟨h1, ?_⟩
  simp only [m9Q]
  rw [h1, hag _ b, hag _ c, hag _ e]

theorem m9Iter_cong (b0 : ℕ) (hag : ∀ y, m9Out vp n y → mem1 y = mem0 y)
    (hc : ∀ j < F, m9Out vp n (kp+t*(2*F)+2*j) ∧ m9Out vp n (desc+2+2*j) ∧
      m9Out vp n (ktp+2*j) ∧ m9Out vp n (ktp+2*j+1) ∧ m9Out vp n (dp+j))
    (hQ : ∀ j < F, 0 ≤ m9Code mem0 kp F t j → m9Out vp n (m9Q mem0 desc kp ktp F t j)) :
    ∀ j ≤ F, m9Iter mem1 desc kp ktp dp F t b0 j = m9Iter mem0 desc kp ktp dp F t b0 j := by
  intro j
  induction j with
  | zero => intro _; simp [m9Iter]
  | succ j ih =>
    intro hj
    have hj' : j < F := by omega
    have ih := ih (by omega)
    obtain ⟨q1, q2⟩ := m9Q_cong mem0 mem1 desc kp ktp F t vp n hag
      (fun j hj => let h := hc j hj; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) j hj'
    have hdo : m9Do mem1 dp j = m9Do mem0 dp j := by
      simp only [m9Do]; rw [hag _ (hc j hj').2.2.2.2]
    simp only [m9Iter, m9Step]
    rw [ih, q1, q2, hdo]
    by_cases h1 : m9Code mem0 kp F t j < 0
    · simp [h1]
    · have := hQ j hj' (by omega)
      rw [hag _ this]

theorem m9Val_cong (ya b0 : ℕ) (hag : ∀ y, m9Out vp n y → mem1 y = mem0 y)
    (hc : ∀ j < F, m9Out vp n (kp+t*(2*F)+2*j) ∧ m9Out vp n (desc+2+2*j) ∧
      m9Out vp n (ktp+2*j) ∧ m9Out vp n (ktp+2*j+1) ∧ m9Out vp n (dp+j))
    (hQ : ∀ j < F, 0 ≤ m9Code mem0 kp F t j → m9Out vp n (m9Q mem0 desc kp ktp F t j))
    (hY : (m9Iter mem0 desc kp ktp dp F t b0 F).1 = 0 →
      m9Out vp n (ya+(m9Iter mem0 desc kp ktp dp F t b0 F).2.1)) :
    m9Val mem1 desc kp ktp dp ya F t b0 = m9Val mem0 desc kp ktp dp ya F t b0 := by
  have := m9Iter_cong mem0 mem1 desc kp ktp dp F t vp n b0 hag hc hQ F le_rfl
  simp only [m9Val]
  rw [this]
  by_cases h : (m9Iter mem0 desc kp ktp dp F t b0 F).1 = 0
  · simp only [h, ite_true]; exact hag _ (hY h)
  · simp [h]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM9Loop` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `copy` (M9): the outer loop over the keys
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem m9Do_cong (mem0 mem1 : ℕ → ℤ) (dp vp n j : ℕ) (hag : ∀ y, m9Out vp n y → mem1 y = mem0 y)
    (h : m9Out vp n (dp+j)) : m9Do mem1 dp j = m9Do mem0 dp j := by
  simp only [m9Do]; rw [hag _ h]

theorem M9In_cong {r r1 : Set ℤ} {mem0 mem1 : ℕ → ℤ} {F desc kp ktp dp t b0 vp n : ℕ}
    (hag : ∀ y, m9Out vp n y → mem1 y = mem0 y) (hr : r ⊆ r1)
    (hc : ∀ j < F, m9Out vp n (kp+t*(2*F)+2*j) ∧ m9Out vp n (desc+2+2*j) ∧
      m9Out vp n (ktp+2*j) ∧ m9Out vp n (ktp+2*j+1) ∧ m9Out vp n (dp+j))
    (hQ : ∀ j < F, 0 ≤ m9Code mem0 kp F t j → m9Out vp n (m9Q mem0 desc kp ktp F t j))
    (H : M9In lim r mem0 F desc kp ktp dp t b0) : M9In lim r1 mem1 F desc kp ktp dp t b0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := H
  have hQc := m9Q_cong mem0 mem1 desc kp ktp F t vp n hag
    (fun j hj => let h := hc j hj; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
  have hD : ∀ j < F, m9Do mem1 dp j = m9Do mem0 dp j := fun j hj =>
    m9Do_cong mem0 mem1 dp vp n j hag (hc j hj).2.2.2.2
  refine ⟨fun j hj => ⟨hr (h1 j hj).1, (h1 j hj).2⟩, fun j hj => ⟨hr (h2 j hj).1, (h2 j hj).2⟩,
    fun j hj => ⟨hr (h3 j hj).1, (h3 j hj).2.1, hr (h3 j hj).2.2⟩,
    fun j hj => ⟨hr (h4 j hj).1, (h4 j hj).2⟩, fun j hj => ?_, fun j hj hc0 => ?_, fun hb j hj => ?_, ?_⟩
  · obtain ⟨a, b, c, e⟩ := h5 j hj
    obtain ⟨o1, o2, o3, o4, o5⟩ := hc j hj
    rw [hag _ o2, hag _ o3, hag _ o4, hag _ o5]; exact ⟨a, b, c, e⟩
  · have e1 := hQc j hj
    have hc0' : 0 ≤ m9Code mem0 kp F t j := by rw [← e1.1]; simpa [m9Code] using hc0
    obtain ⟨a, b, c⟩ := h6 j hj (by simpa [m9Code] using hc0')
    rw [e1.2]
    refine ⟨hr a, b, fun hn => ?_⟩
    rw [hag _ (hQ j hj hc0')] at hn ⊢
    rw [hD j hj]; exact c hn
  · rw [hD j hj]; exact h7 hb j hj
  · rw [Finset.prod_congr rfl (fun f hf => hD f (Finset.mem_range.mp hf))]; exact h8

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM9Outer` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `copy` (M9): the outer loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- All side conditions of the outer loop, on the original memory. -/
structure M9Outer (lim : Limits) (r : Set ℤ) (mem : ℕ → ℤ)
    (F desc kp keys ktp ya dp vp cols cl b0 : ℕ) : Prop where
  hb0 : b0 ≤ 1
  hF : (F : ℤ) ≤ lim.word
  hk : (keys : ℤ) ≤ lim.word
  hcl : cl < cols
  hbs : kp+keys*(2*F) ≤ lim.space
  hFs : 2*F ≤ lim.space
  hvs : vp+keys*cols ≤ lim.space
  H : ∀ t < keys, M9In lim r mem F desc kp ktp dp t b0
  hY : ∀ t < keys, (m9Iter mem desc kp ktp dp F t b0 F).1 = 0 →
    ((ya+(m9Iter mem desc kp ktp dp F t b0 F).2.1 : ℕ) : ℤ) ∈ r ∧
    ya+(m9Iter mem desc kp ktp dp F t b0 F).2.1 < lim.space ∧
    |mem (ya+(m9Iter mem desc kp ktp dp F t b0 F).2.1)| ≤ lim.word
  hc : ∀ t < keys, ∀ j < F, m9Out vp (keys*cols) (kp+t*(2*F)+2*j) ∧
    m9Out vp (keys*cols) (desc+2+2*j) ∧ m9Out vp (keys*cols) (ktp+2*j) ∧
    m9Out vp (keys*cols) (ktp+2*j+1) ∧ m9Out vp (keys*cols) (dp+j)
  hQ : ∀ t < keys, ∀ j < F, 0 ≤ m9Code mem kp F t j →
    m9Out vp (keys*cols) (m9Q mem desc kp ktp F t j)
  hYo : ∀ t < keys, (m9Iter mem desc kp ktp dp F t b0 F).1 = 0 →
    m9Out vp (keys*cols) (ya+(m9Iter mem desc kp ktp dp F t b0 F).2.1)

theorem m9_outer {σ : State} {r : Set ℤ} {F desc kp keys ktp ya dp vp cols cl b0 : ℕ} (hS : Std lim)
    (e0 : σ.loc 0 = F) (e1 : σ.loc 1 = desc) (e2 : σ.loc 2 = kp) (e3 : σ.loc 3 = keys)
    (e4 : σ.loc 4 = ktp) (e5 : σ.loc 5 = ya) (e6 : σ.loc 6 = dp) (e7 : σ.loc 7 = vp)
    (e8 : σ.loc 8 = cols) (e9 : σ.loc 9 = cl) (e22 : σ.loc 22 = b0)
    (H : M9Outer lim r σ.mem F desc kp keys ktp ya dp vp cols cl b0) :
    IEnds lim P d (Stmt.for 10 (v 3) h2q3m9T) σ r (keys*(250*F+310)+6) fun σ' r' =>
      (∀ y, (∀ t < keys, y ≠ vp+t*cols+cl) → σ'.mem y = σ.mem y) ∧
      (∀ t < keys, σ'.mem (vp+t*cols+cl) = m9Val σ.mem desc kp ktp dp ya F t b0) ∧
      (∀ t < keys, ((vp+t*cols+cl : ℕ) : ℤ) ∈ r') ∧ r ⊆ r' := by
  have tgt_out : ∀ t < keys, ∀ y, m9Out vp (keys*cols) y → y ≠ vp+t*cols+cl := by
    intro t ht y hy h
    subst h
    have : (t+1)*cols ≤ keys*cols := Nat.mul_le_mul_right _ ht
    have := H.hcl
    have h3 : (t+1)*cols = t*cols+cols := by ring
    unfold m9Out at hy; omega
  have tgt_lt : ∀ t < keys, vp+t*cols+cl < lim.space := by
    intro t ht
    have : (t+1)*cols ≤ keys*cols := Nat.mul_le_mul_right _ ht
    have := H.hcl; have := H.hvs
    have h3 : (t+1)*cols = t*cols+cols := by ring
    omega
  have tgt_inj : ∀ t t', vp+t*cols+cl = vp+t'*cols+cl → t = t' := by
    intro t t' h
    have : t*cols = t'*cols := by omega
    exact Nat.eq_of_mul_eq_mul_right (by have := H.hcl; omega) this
  refine IEnds.for (fun j σ1 r1 =>
    (∀ x, (x ≤ 9 ∨ x = 22) → σ1.loc x = σ.loc x) ∧
    (∀ y, (∀ t < j, y ≠ vp+t*cols+cl) → σ1.mem y = σ.mem y) ∧
    (∀ t < j, σ1.mem (vp+t*cols+cl) = m9Val σ.mem desc kp ktp dp ya F t b0) ∧
    (∀ t < j, ((vp+t*cols+cl : ℕ) : ℤ) ∈ r1) ∧ r ⊆ r1) keys (250*F+300) ?_ ?_ ?_ ?_ H.hk ?_
  · refine ⟨fun x hx => ?_, fun y _ => rfl, fun t ht => by omega, fun t ht => by omega, subset_rfl⟩
    simp [Function.update_apply, show x ≠ 10 by omega]
  · rintro j σ1 r1 hj hl10 ⟨hloc, hm, hv, hrr, hsub⟩
    have hag : ∀ y, m9Out vp (keys*cols) y → σ1.mem y = σ.mem y := fun y hy =>
      hm y (fun t ht => tgt_out t (by omega) y hy)
    have hI1 := M9In_cong hag hsub (H.hc j hj) (H.hQ j hj) (H.H j hj)
    have cg := m9Iter_cong σ.mem σ1.mem desc kp ktp dp F j vp (keys*cols) b0 hag (H.hc j hj) (H.hQ j hj)
    have hvc := m9Val_cong σ.mem σ1.mem desc kp ktp dp F j vp (keys*cols) ya b0 hag (H.hc j hj)
      (H.hQ j hj) (H.hYo j hj)
    have key := m9_key (P := P) (d := d) (σ := σ1) (r := r1) (F := F) (desc := desc) (kp := kp)
      (ktp := ktp) (ya := ya) (dp := dp) (vp := vp) (cols := cols) (cl := cl) (t := j) (b0 := b0) hS
      (by rw [hloc 0 (by omega)]; exact e0) (by rw [hloc 1 (by omega)]; exact e1)
      (by rw [hloc 2 (by omega)]; exact e2) (by rw [hloc 4 (by omega)]; exact e4)
      (by rw [hloc 5 (by omega)]; exact e5) (by rw [hloc 6 (by omega)]; exact e6)
      (by rw [hloc 7 (by omega)]; exact e7) (by rw [hloc 8 (by omega)]; exact e8)
      (by rw [hloc 9 (by omega)]; exact e9) hl10 (by rw [hloc 22 (by omega)]; exact e22)
      H.hb0 H.hF (by have := H.hbs; have : j*(2*F) ≤ keys*(2*F) := Nat.mul_le_mul_right _ hj.le
                     nlinarith) H.hFs (tgt_lt j hj) hI1
      (by rw [cg F le_rfl]; intro h0
          obtain ⟨a, b, c⟩ := H.hY j hj h0
          refine ⟨hsub a, b, ?_⟩
          rw [hag _ (H.hYo j hj h0)]; exact c)
    refine key.mono (by omega) ?_
    rintro σ' r' ⟨hl, hm', hr'⟩
    subst hr'
    have hjt : σ'.mem (vp+j*cols+cl) = m9Val σ.mem desc kp ktp dp ya F j b0 := by
      rw [hm']; simp [hvc]
    refine ⟨by rw [hl 10 (by omega)]; exact hl10, ⟨fun x hx => ?_, fun y hy => ?_, fun t ht => ?_,
      fun t ht => ?_, fun z hz => ?_⟩⟩
    · simp only [Function.update_apply]
      split_ifs
      · omega
      · rw [hl x (by omega), hloc x hx]
    · rw [hm']
      have hne : y ≠ vp+j*cols+cl := hy j (by omega)
      simp only [Function.update_apply, if_neg hne]
      exact hm y (fun t ht => hy t (by omega))
    · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
      · rw [hm']
        have hne : vp+t*cols+cl ≠ vp+j*cols+cl := fun h => by have := tgt_inj _ _ h; omega
        simp only [Function.update_apply, if_neg hne]
        exact hv t ht
      · exact hjt
    · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
      · exact Set.mem_insert_of_mem _ (hrr t ht)
      · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (hsub hz)
  · rintro σ1 r1 hl10 ⟨hloc, hm, hv, hrr, hsub⟩
    exact ⟨hm, hv, hrr, hsub⟩
  · rintro j σ1 r1 hj hl10 ⟨hloc, -⟩
    have e3' : σ1.loc 3 = keys := by rw [hloc 3 (by omega)]; exact e3
    exact ⟨trivial, by simpa [Expr.val] using e3', trivial⟩
  · simp [Expr.cost]; nlinarith

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM9Link` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `copy` (M9): `m9Val` is `h2Q3MCopyVal`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

section

theorem h2q3m9_rad {F : ℕ} (dout q : Fin F → ℕ) :
    h2Q3MRad dout q = ∑ f ∈ Finset.range F, (if h : f < F then q ⟨f, h⟩ else 0) *
      ∏ g ∈ Finset.range f, (if h : g < F then dout ⟨g, h⟩ else 1) := by
  unfold h2Q3MRad
  rw [← Fin.sum_univ_eq_sum_range (fun f => (if h : f < F then q ⟨f, h⟩ else 0) *
      ∏ g ∈ Finset.range f, (if h : g < F then dout ⟨g, h⟩ else 1)) F]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hf := f.2
  simp only [hf, dif_pos]
  congr 1
  refine Finset.prod_bij (fun a _ => a.val)
    (fun a ha => by have := (Finset.mem_filter.mp ha).2; rw [Finset.mem_range]; exact this)
    (by intro a _ b _ h; exact Fin.ext h)
    (fun b hb => by
      have hb' := Finset.mem_range.mp hb
      exact ⟨⟨b, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Fin.lt_def]; exact hb'⟩, rfl⟩)
    (fun a _ => by simp [a.2])

variable (mem : ℕ → ℤ) (desc kp ktp dp F t ya : ℕ) (kt pw dout : Fin F → ℕ)

theorem h2q3m9_link
    (hk : ∀ f : Fin F, mem (ktp+2*f.val) = kt f ∧ mem (ktp+2*f.val+1) = pw f)
    (hd : ∀ f : Fin F, mem (dp+f.val) = dout f)
    (hs : ∀ f : Fin F, 0 ≤ mem (kp+t*(2*F)+2*f.val) →
      0 ≤ mem (kt f+(mem (desc+2+2*f.val)).toNat*pw f+(mem (kp+t*(2*F)+2*f.val)).toNat) →
      (mem (kt f+(mem (desc+2+2*f.val)).toNat*pw f+(mem (kp+t*(2*F)+2*f.val)).toNat)).toNat <
        dout f) :
    m9Val mem desc kp ktp dp ya F t (if ∃ f < F, mem (dp+f) = 0 then 1 else 0) =
      h2Q3MCopyVal mem desc kp kt pw dout ya t := by
  have hQ : ∀ f : Fin F, m9Q mem desc kp ktp F t f.val = kt f+(mem (desc+2+2*f.val)).toNat*pw f+
      (mem (kp+t*(2*F)+2*f.val)).toNat := by
    intro f
    simp only [m9Q, m9Code, (hk f).1, (hk f).2]; simp
  have hDo : ∀ f : Fin F, m9Do mem dp f.val = dout f := fun f => by simp [m9Do, hd f]
  by_cases hz : ∃ f < F, mem (dp+f) = 0
  · rw [if_pos hz]
    have h0 : (m9Iter mem desc kp ktp dp F t 1 F).1 ≠ 0 := m9Iter_bad mem desc kp ktp dp F t 1 (by omega) F
    simp only [m9Val, h0, if_false]
    obtain ⟨f0, hf0, hz0⟩ := hz
    unfold h2Q3MCopyVal
    split_ifs with h1 h2
    · exfalso
      have := hs ⟨f0, hf0⟩ (h1 _) (h2 _)
      have hd0 := hd ⟨f0, hf0⟩
      simp only at hd0; rw [hz0] at hd0; omega
    · rfl
    · rfl
  · rw [if_neg hz]
    have hz' : ∀ j < F, 1 ≤ m9Do mem dp j := by
      intro j hj
      have h1 : 0 ≤ mem (dp+j) := by have := hd ⟨j, hj⟩; simp at this; omega
      have h2 : mem (dp+j) ≠ 0 := fun h => hz ⟨j, hj, h⟩
      simp only [m9Do]; omega
    have ex := m9Iter_ex mem desc kp ktp dp F t F le_rfl
    simp only [m9Val]
    by_cases hb : (m9Iter mem desc kp ktp dp F t 0 F).1 = 0
    · rw [if_pos hb]
      obtain ⟨hall, hid⟩ := ex
      have hall' := hall.mp hb
      obtain ⟨hidx, -⟩ := hid hb
      have c1 : ∀ f : Fin F, 0 ≤ mem (kp+t*(2*F)+2*f.val) := fun f => (hall' f f.2).1
      have c2 : ∀ f : Fin F, 0 ≤ mem (kt f+(mem (desc+2+2*f.val)).toNat*pw f+
          (mem (kp+t*(2*F)+2*f.val)).toNat) := fun f => by
        have := (hall' f f.2).2; rwa [hQ f] at this
      unfold h2Q3MCopyVal
      rw [if_pos c1, if_pos c2, hidx, h2q3m9_rad]
      congr 2
      refine Finset.sum_congr rfl fun f hf => ?_
      have hf := Finset.mem_range.mp hf
      simp only [hf, dif_pos]
      congr 1
      · rw [show m9Q mem desc kp ktp F t f = _ from hQ ⟨f, hf⟩]
      · refine Finset.prod_congr rfl fun g hg => ?_
        have hg := Finset.mem_range.mp hg
        simp only [show g < F by omega, dif_pos]
        exact hDo ⟨g, by omega⟩
    · rw [if_neg hb]
      unfold h2Q3MCopyVal
      split_ifs with h1 h2
      · exfalso; apply hb
        refine (ex.1.mpr fun f hf => ⟨h1 ⟨f, hf⟩, ?_⟩)
        rw [hQ ⟨f, hf⟩]; exact h2 ⟨f, hf⟩
      · rfl
      · rfl

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM9Done` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `copy` (M9): the whole procedure and the part
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem m9_Z {σ : State} {r : Set ℤ} {F dp : ℕ} (hS : Std lim)
    (l0 : σ.loc 0 = F) (l6 : σ.loc 6 = dp) (hsp : dp+F ≤ lim.space)
    (hl : ∀ j < F, ((dp+j : ℕ) : ℤ) ∈ r) :
    IEnds lim P d h2q3m9Z σ r (40*F+50) fun σ' r' =>
      (∀ x, x ≠ 11 → x ≠ 22 → σ'.loc x = σ.loc x) ∧ σ'.mem = σ.mem ∧
      r' = r ∧ (σ'.loc 22 = if ∃ f < F, σ.mem (dp+f) = 0 then 1 else 0) := by
  have hw := hS.const_le
  unfold h2q3m9Z
  refine IEnds.seq 2 (IEnds.set (e := k 0) (by simpa using (by omega : (0:ℤ) ≤ lim.word)) trivial (by simp) (Q := fun σ' r' =>
    σ' = { σ with loc := Function.update σ.loc 22 0 } ∧ r' = r) ⟨by simp [Expr.val], rfl⟩) ?_ (by omega)
  rintro σ0 r0 ⟨rfl, rfl⟩
  refine (m9_zloop (σ := { σ with loc := Function.update σ.loc 22 0 }) (r := r0) (F := F) (dp := dp)
    (P := P) (d := d) hS (by simp [Function.update_apply, l0]) (by simp [Function.update_apply, l6])
    (by simp) hsp hl).mono (by omega) ?_
  rintro σ' r' ⟨h1, h2, h3, h4⟩
  exact ⟨fun x hx1 hx2 => by rw [h1 x hx1 hx2]; simp [Function.update_apply, hx2], h2, h3, h4⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargAggCode` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `agg` (M6): the code and the zeroing loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- `mem[xa+i] := 0`. -/
def h2q3m6Zero : Stmt := .store (v 4 +' v 6) (k 0)

/-- Row `r = v 6`: `idx := bi[r]`; if `0 ≤ idx` then `x[idx] += cb[st·r]`. -/
def h2q3m6Add : Stmt :=
  .set 7 (M (v 0 +' v 6)) ;;
  .ite (v 7 <' k 0) .skip
    (.set 8 (M (v 2 +' (v 3 *' v 6))) ;;
     .store (v 4 +' v 7) (M (v 4 +' v 7) +' v 8))

/-- Frame `[bi, count, cb, st, xa, nin, i, idx, val]`. -/
def h2q3m6Body : Stmt :=
  Stmt.for 6 (v 5) h2q3m6Zero ;; Stmt.for 6 (v 1) h2q3m6Add

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3m6_zero {σ : State} {r : Set ℤ} {xa nin : ℕ} (hS : Std lim)
    (l4 : σ.loc 4 = xa) (l5 : σ.loc 5 = nin) (hsp : xa+nin ≤ lim.space) :
    IEnds lim P d (Stmt.for 6 (v 5) h2q3m6Zero) σ r (20*nin+20) fun σ' r' =>
      (∀ x, x ≠ 6 → σ'.loc x = σ.loc x) ∧ r ⊆ r' ∧
      (∀ k < nin, σ'.mem (xa+k) = 0 ∧ ((xa+k : ℕ) : ℤ) ∈ r') ∧
      ∀ z, (z < xa ∨ xa+nin ≤ z) → σ'.mem z = σ.mem z := by
  have hw := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  refine IEnds.for (fun j σ1 r1 => (∀ x, x ≠ 6 → σ1.loc x = σ.loc x) ∧ r ⊆ r1 ∧
      (∀ k < j, σ1.mem (xa+k) = 0 ∧ ((xa+k : ℕ) : ℤ) ∈ r1) ∧
      ∀ z, (z < xa ∨ xa+j ≤ z) → σ1.mem z = σ.mem z) nin 10 ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨fun x hx => by simp [Function.update_apply, hx], subset_rfl, fun k hk => by omega,
      fun z _ => rfl⟩
  · rintro j σ1 r1 hj hl6 ⟨hloc, hr, hz, hout⟩
    have a4 : σ1.loc 4 = xa := by rw [hloc 4 (by omega)]; exact l4
    have ha : IPR lim σ1 r1 (v 4 +' v 6) ((xa+j : ℕ) : ℤ) :=
      IPR.addN (IPR.var a4) (IPR.var hl6) (cS _ (by omega))
    have he : IPR lim σ1 r1 (k 0) 0 := (IPR.const (n := 0) (by omega)).eq (by simp)
    refine IEnds.storeL (b := xa+j) (z := 0) ha he (by omega) (by simp [Expr.cost]) ?_
    intro σ' hl hm hm'
    refine ⟨by simp [hl, hl6], fun x hx => ?_, hr.trans (fun z hz => Set.mem_insert_of_mem _ hz), ?_, ?_⟩
    · simp [Function.update_apply, hx, hl, hloc x hx]
    · intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · exact ⟨by rw [hm' _ (by omega)]; exact (hz k hk).1,
          Set.mem_insert_of_mem _ (hz k hk).2⟩
      · exact ⟨hm, Set.mem_insert _ _⟩
    · intro z hz'
      rw [hm' z (by omega)]; exact hout z (by omega)
  · intro σ1 r1 hl6 ⟨hloc, hr, hz, hout⟩
    exact ⟨hloc, hr, hz, hout⟩
  · intro j σ1 r1 hj hl6 ⟨hloc, hr, hz, hout⟩
    exact ⟨trivial, by simpa [Expr.val] using (hloc 5 (by omega)).trans l5, trivial⟩
  · exact cS _ (by omega)
  · simp [Expr.cost]; nlinarith

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargAggLoop` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `agg` (M6): the accumulation loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- The accumulated cell `k` after `j` rows. -/
def h2q3m6S (μ : ℕ → ℤ) (bi cb st : ℕ) (j k : ℕ) : ℤ :=
  ∑ q ∈ Finset.range j, if μ (bi+q) = (k : ℤ) then μ (cb+st*q) else 0

theorem h2q3m6S_succ (μ : ℕ → ℤ) (bi cb st j k : ℕ) :
    h2q3m6S μ bi cb st (j+1) k =
      h2q3m6S μ bi cb st j k + if μ (bi+j) = (k : ℤ) then μ (cb+st*j) else 0 := by
  unfold h2q3m6S; rw [Finset.sum_range_succ]

theorem h2q3m6S_abs (μ : ℕ → ℤ) (bi cb st j count k : ℕ) (h : j ≤ count) :
    |h2q3m6S μ bi cb st j k| ≤ ∑ q ∈ Finset.range count, |μ (cb+st*q)| := by
  unfold h2q3m6S
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun q _ => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun _ _ _ => abs_nonneg _)
  split_ifs <;> simp

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3m6_add {σ : State} {r : Set ℤ} {bi count cb st xa nin top : ℕ} (hS : Std lim)
    (l0 : σ.loc 0 = bi) (l1 : σ.loc 1 = count) (l2 : σ.loc 2 = cb) (l3 : σ.loc 3 = st)
    (l4 : σ.loc 4 = xa) (hbi : ∀ q < count, bi+q < top ∧ ((bi+q : ℕ) : ℤ) ∈ r)
    (hcb : ∀ q < count, cb+st*q < top ∧ ((cb+st*q : ℕ) : ℤ) ∈ r)
    (hidx : ∀ q < count, σ.mem (bi+q) = -1 ∨ (0 ≤ σ.mem (bi+q) ∧ σ.mem (bi+q) < nin))
    (hsum : ∑ q ∈ Finset.range count, |σ.mem (cb+st*q)| ≤ lim.word)
    (htop : top ≤ xa) (hsp : xa+nin ≤ lim.space) (hcnt : count ≤ lim.space)
    (hx : ∀ k < nin, σ.mem (xa+k) = 0 ∧ ((xa+k : ℕ) : ℤ) ∈ r) :
    IEnds lim P d (Stmt.for 6 (v 1) h2q3m6Add) σ r (80*count+20) fun σ' r' =>
      (∀ x, x ≠ 6 → x ≠ 7 → x ≠ 8 → σ'.loc x = σ.loc x) ∧ r ⊆ r' ∧
      (∀ k < nin, σ'.mem (xa+k) = h2q3m6S σ.mem bi cb st count k ∧ ((xa+k : ℕ) : ℤ) ∈ r') ∧
      ∀ z, (z < xa ∨ xa+nin ≤ z) → σ'.mem z = σ.mem z := by
  have hw := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have hnin : ∀ q, q < count → ∀ m : ℤ, σ.mem (bi+q) = m → m < 0 ∨ (0 ≤ m ∧ m < nin) := by
    intro q hq m hm
    rcases hidx q hq with h | h <;> [left; right] <;> rw [hm] at h <;> omega
  refine IEnds.for (fun j σ1 r1 => (∀ x, x ≠ 6 → x ≠ 7 → x ≠ 8 → σ1.loc x = σ.loc x) ∧ r ⊆ r1 ∧
      (∀ k < nin, σ1.mem (xa+k) = h2q3m6S σ.mem bi cb st j k ∧ ((xa+k : ℕ) : ℤ) ∈ r1) ∧
      ∀ z, (z < xa ∨ xa+nin ≤ z) → σ1.mem z = σ.mem z) count 70 ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨fun x h6 _ _ => by simp [Function.update_apply, h6], subset_rfl, fun k hk => ?_,
      fun z _ => rfl⟩
    simpa [h2q3m6S] using hx k hk
  · rintro j σ1 r1 hj hl6 ⟨hloc, hr, hk, hout⟩
    have a0 : σ1.loc 0 = bi := by rw [hloc 0 (by omega) (by omega) (by omega)]; exact l0
    have a2 : σ1.loc 2 = cb := by rw [hloc 2 (by omega) (by omega) (by omega)]; exact l2
    have a3 : σ1.loc 3 = st := by rw [hloc 3 (by omega) (by omega) (by omega)]; exact l3
    have a4 : σ1.loc 4 = xa := by rw [hloc 4 (by omega) (by omega) (by omega)]; exact l4
    obtain ⟨hb1, hb2⟩ := hbi j hj
    obtain ⟨hc1, hc2⟩ := hcb j hj
    have mb : σ1.mem (bi+j) = σ.mem (bi+j) := hout _ (Or.inl (by omega))
    have ha : IPR lim σ1 r1 (v 0 +' v 6) ((bi+j : ℕ) : ℤ) :=
      IPR.addN (IPR.var a0) (IPR.var hl6) (cS _ (by omega))
    have hld : IPR lim σ1 r1 (M (v 0 +' v 6)) (σ.mem (bi+j)) :=
      IPR.load ha (by omega) mb (hr hb2)
    unfold h2q3m6Add
    refine IEnds.setI hld (by simp [Expr.cost]) fun σ2 s7 sl sm => ?_
    have hm2 : σ2.mem = σ1.mem := sm
    have c0 : (0:ℤ) ≤ lim.word := by omega
    have hcond : ICR lim σ2 r1 (v 7 <' k 0) (σ.mem (bi+j) < 0) :=
      ICR.lt (IPR.var s7) ((IPR.const (n := 0) c0).eq (by simp))
    have hloc2 : ∀ x, x ≠ 6 → x ≠ 7 → x ≠ 8 → σ2.loc x = σ.loc x := fun x h6 h7 h8 => by
      rw [sl x h7, hloc x h6 h7 h8]
    have s6 : σ2.loc 6 = j := by rw [sl 6 (by omega)]; exact hl6
    refine IEnds.iteL hcond (fun ht => ?_) (fun ht => ?_) (by simp [Cond.cost, Expr.cost])
    · refine IEnds.skip ⟨s6, fun x h6 h7 h8 => ?_, hr, fun k hk' => ?_, fun z hz => ?_⟩
      · simpa [Function.update_apply, h6] using hloc2 x h6 h7 h8
      · rw [h2q3m6S_succ, if_neg (by omega), add_zero, hm2]; exact hk k hk'
      · rw [hm2]; exact hout z hz
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, σ.mem (bi+j) = (n : ℤ) ∧ n < nin := by
        rcases hidx j hj with h | h
        · exact absurd (by omega) ht
        · exact ⟨(σ.mem (bi+j)).toNat, by omega, by omega⟩
      obtain ⟨hn, hnn⟩ := hn
      have t7 : σ2.loc 7 = (n : ℤ) := by rw [s7, hn]
      have hcm : σ2.mem (cb+st*j) = σ.mem (cb+st*j) := by rw [hm2]; exact hout _ (Or.inl (by omega))
      have hs : IPR lim σ2 r1 (v 2 +' (v 3 *' v 6)) ((cb+st*j : ℕ) : ℤ) :=
        IPR.addN (IPR.var (by rw [sl 2 (by omega)]; exact a2))
          (IPR.mulN (IPR.var (by rw [sl 3 (by omega)]; exact a3)) (IPR.var s6) (cS _ (by omega)))
          (cS _ (by omega))
      have hv : IPR lim σ2 r1 (M (v 2 +' (v 3 *' v 6))) (σ.mem (cb+st*j)) :=
        IPR.load hs (by omega) hcm (hr hc2)
      refine IEnds.setI hv (by simp [Expr.cost]) fun σ3 s8 sl3 sm3 => ?_
      have hm3 : σ3.mem = σ1.mem := sm3.trans hm2
      have u4 : σ3.loc 4 = xa := by rw [sl3 4 (by omega), sl 4 (by omega)]; exact a4
      have u7 : σ3.loc 7 = (n : ℤ) := by rw [sl3 7 (by omega)]; exact t7
      have hxa : IPR lim σ3 r1 (v 4 +' v 7) ((xa+n : ℕ) : ℤ) :=
        IPR.addN (IPR.var u4) (IPR.var u7) (cS _ (by omega))
      have hmx : σ3.mem (xa+n) = h2q3m6S σ.mem bi cb st j n := by rw [hm3]; exact (hk n hnn).1
      have hld2 : IPR lim σ3 r1 (M (v 4 +' v 7)) (h2q3m6S σ.mem bi cb st j n) :=
        IPR.load hxa (by omega) hmx ((hk n hnn).2)
      have hnew : IPR lim σ3 r1 (M (v 4 +' v 7) +' v 8)
          (h2q3m6S σ.mem bi cb st (j+1) n) := by
        have h1 := h2q3m6S_abs σ.mem bi cb st (j+1) count n (by omega)
        have e1 := h2q3m6S_succ σ.mem bi cb st j n
        rw [if_pos hn] at e1
        exact (IPR.add hld2 (IPR.var s8) (by rw [← e1]; linarith)).eq e1.symm
      refine IEnds.storeL (b := xa+n) hxa hnew (by omega) (by simp [Expr.cost]) ?_
      intro σ4 hl4 hm4 hm4'
      refine ⟨by rw [hl4, sl3 6 (by omega)]; exact s6, fun x h6 h7 h8 => ?_,
        hr.trans (fun z hz => Set.mem_insert_of_mem _ hz), fun k hk' => ?_, fun z hz => ?_⟩
      · simp [Function.update_apply, h6, hl4, sl3 x h8, sl x h7, hloc x h6 h7 h8]
      · by_cases hkn : k = n
        · rw [hkn]; exact ⟨hm4, Set.mem_insert _ _⟩
        · rw [hm4' _ (by omega), hm3, h2q3m6S_succ, if_neg (by rw [hn]; exact_mod_cast Ne.symm hkn),
            add_zero]
          exact ⟨(hk k hk').1, Set.mem_insert_of_mem _ (hk k hk').2⟩
      · rw [hm4' z (by omega), hm3]; exact hout z hz
  · intro σ1 r1 hl6 ⟨hloc, hr, hk, hout⟩
    exact ⟨hloc, hr, hk, hout⟩
  · intro j σ1 r1 hj hl6 ⟨hloc, hr, hk, hout⟩
    exact ⟨trivial, by simpa [Expr.val] using (hloc 1 (by omega) (by omega) (by omega)).trans l1, trivial⟩
  · exact cS _ hcnt
  · simp [Expr.cost]; nlinarith

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargAgg` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `agg` (M6): the part
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

theorem h2q3m6_span_mem {r : Set ℤ} {a l : ℕ} (h : oracleLightDenseSpan r a l) (i : ℕ)
    (hi : i < l) : ((a+i : ℕ) : ℤ) ∈ r := by
  have := h (i : ℤ) (by positivity) (by exact_mod_cast hi)
  push_cast; exact this

theorem h2q3m6_span_of {r : Set ℤ} {a l : ℕ} (h : ∀ i < l, ((a+i : ℕ) : ℤ) ∈ r) :
    oracleLightDenseSpan r a l := by
  intro i h0 hi
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, i = t := ⟨i.toNat, by omega⟩
  have := h t (by exact_mod_cast hi)
  push_cast at this; exact this

theorem h2q3m6_meets {lim : Limits} {P : Program} {d addr : ℕ} (hP : P[addr]? = some h2q3m6Body)
    (mem : ℕ → ℤ) (live : Set ℤ) (bi count cb st xa nin top : ℕ) (hS : Std lim)
    (hIn : H2Q3SIn live 0 top bi count)
    (hcb : ∀ r < count, cb+st*r < top ∧ ((cb+st*r : ℕ) : ℤ) ∈ live)
    (hidx : ∀ r < count, mem (bi+r) = -1 ∨ (0 ≤ mem (bi+r) ∧ mem (bi+r) < nin))
    (hsum : ∑ r ∈ Finset.range count, |mem (cb+st*r)| ≤ lim.word)
    (htop : top ≤ xa) (hsp : xa+nin ≤ lim.space) :
    IMeets lim P addr d [(bi : ℤ),(count : ℤ),(cb : ℤ),(st : ℤ),(xa : ℤ),(nin : ℤ)] mem live
      (100*(count+nin+1))
      (fun _ μ' r' => SameOutside mem μ' xa nin ∧ live ⊆ r' ∧ H2Q3SIn r' 0 (xa+nin) xa nin ∧
        ∀ k < nin, μ' (xa+k) =
          ∑ r ∈ Finset.range count, if mem (bi+r) = (k : ℤ) then mem (cb+st*r) else 0) := by
  obtain ⟨-, hbc, hspan⟩ := hIn
  refine IMeets.of_body hP ?_
  unfold h2q3m6Body
  refine IEnds.thenI (20*nin+20)
    (h2q3m6_zero (σ := ⟨frame [(bi : ℤ),(count : ℤ),(cb : ℤ),(st : ℤ),(xa : ℤ),(nin : ℤ)], mem⟩)
      (r := live) (xa := xa) (nin := nin) hS (by simp [frame]) (by simp [frame]) hsp) (by omega) ?_
  rintro σ1 r1 ⟨hloc, hr, hz, hout⟩
  have hm : ∀ z, z < xa → σ1.mem z = mem z := fun z hz => hout z (Or.inl hz)
  have hcnt : count ≤ lim.space := by omega
  have key := h2q3m6_add (P := P) (d := d) (σ := σ1) (r := r1) (bi := bi) (count := count)
    (cb := cb) (st := st) (xa := xa) (nin := nin) (top := top) hS
    (by rw [hloc 0 (by omega)]; simp [frame]) (by rw [hloc 1 (by omega)]; simp [frame])
    (by rw [hloc 2 (by omega)]; simp [frame]) (by rw [hloc 3 (by omega)]; simp [frame])
    (by rw [hloc 4 (by omega)]; simp [frame])
    (fun q hq => ⟨by omega, hr (h2q3m6_span_mem hspan q hq)⟩)
    (fun q hq => ⟨(hcb q hq).1, hr (hcb q hq).2⟩)
    (fun q hq => by rw [hm _ (by omega)]; exact hidx q hq)
    (by rw [Finset.sum_congr rfl (fun q hq => by
        rw [hm (cb+st*q) (by have := (hcb q (Finset.mem_range.mp hq)).1; omega)])]; exact hsum)
    htop hsp hcnt hz
  refine key.mono (by omega) ?_
  rintro σ2 r2 ⟨-, hr2, hk, ho⟩
  have hS2 : ∀ k < nin, σ2.mem (xa+k) =
      ∑ q ∈ Finset.range count, if mem (bi+q) = (k : ℤ) then mem (cb+st*q) else 0 := by
    intro k hk'
    rw [(hk k hk').1]
    unfold h2q3m6S
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq' := Finset.mem_range.mp hq
    rw [hm (bi+q) (by omega), hm (cb+st*q) (by have := (hcb q hq').1; omega)]
  exact ⟨fun z hz => (ho z hz).trans (hout z hz), fun z h => hr2 (hr h),
    ⟨Nat.zero_le _, le_rfl, h2q3m6_span_of fun i hi => (hk i hi).2⟩, hS2⟩

/-- The constant is `100`. -/
def h2q3m6Part : H2Q3MPart 1 (fun A _ => A.agg) (fun _ _ => True) (H2Q3MAggSpec 100) where
  lib _ := [h2q3m6Body]
  len := 1
  hlen _ := rfl
  ent := ![0]
  spec := by
    intro A P base hown hinst _
    have hA : A.agg = base := by simpa using hown 0
    have hP : P[A.agg]? = some h2q3m6Body := by
      rw [hA]; simpa using hinst 0 (by simp)
    intro lim d mem live bi count cb st xa nin top hS _ hIn hcb hidx hsum htop hsp
    exact h2q3m6_meets hP mem live bi count cb st xa nin top hS hIn hcb hidx hsum htop hsp

/-- (M6, S) -/
theorem h2Q3M_m6_agg_done : type_of% @h2Q3M_m6_agg := ⟨100, ⟨h2q3m6Part⟩⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2Q3M_m6_agg_done

end

/-! ### merged from `FrontierH2_Q3_MargM9Meets` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `copy` (M9): the meets-lemma from the spec's hypotheses
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 8000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem m9_cost (keys F : ℕ) :
    keys*(250*F+310)+6+(40*F+50) ≤ 400*((keys+1)*(F+1)) := by nlinarith [Nat.zero_le (keys*F)]

theorem m9_spmem {r : Set ℤ} {a : ℕ} {L : ℤ} (h : oracleLightDenseSpan r a L) (i : ℕ)
    (hi : (i:ℤ) < L) : ((a+i:ℕ):ℤ) ∈ r := by
  have := h i (by positivity) hi; push_cast; exact this

theorem m9_meets {addr : ℕ} (hP : P[addr]? = some h2q3m9Body) (F : ℕ) (mem : ℕ → ℤ) (live : Set ℤ)
    (kt pw dout : Fin F → ℕ) (desc kp keys ktp ya dp vp cols cl top : ℕ) (hS : Std lim)
    (hseg : ∀ f : Fin F, Seg mem (ktp+2*f.val) [(kt f : ℤ),(pw f : ℤ)])
    (hdseg : Seg mem dp (List.ofFn fun f => (dout f : ℤ))) (h1 : ktp+2*F ≤ top) (h2 : dp+F ≤ top)
    (hcl : cl < cols) (htv : top ≤ vp) (hvs : vp+keys*cols ≤ lim.space)
    (sk : oracleLightDenseSpan live ktp (2*F)) (sd : oracleLightDenseSpan live dp F)
    (sde : oracleLightDenseSpan live desc (2+2*F)) (hde : desc+(2+2*F) ≤ lim.space)
    (hnn : ∀ f : Fin F, 0 ≤ mem (desc+2+2*f.val))
    (skp : oracleLightDenseSpan live kp (keys*(2*F))) (hkp : kp+keys*(2*F) ≤ lim.space)
    (sya : oracleLightDenseSpan live ya (∏ f, dout f)) (hya : ya+∏ f, dout f ≤ lim.space)
    (hyw : ∀ i < ∏ f, dout f, |mem (ya+i)| ≤ lim.word)
    (hsl : ∀ t < keys, ∀ f : Fin F, 0 ≤ mem (kp+t*(2*F)+2*f.val) →
      ((kt f+(mem (desc+2+2*f.val)).toNat*pw f+(mem (kp+t*(2*F)+2*f.val)).toNat : ℕ) : ℤ) ∈ live ∧
      kt f+(mem (desc+2+2*f.val)).toNat*pw f+(mem (kp+t*(2*F)+2*f.val)).toNat < lim.space ∧
      (0 ≤ mem (kt f+(mem (desc+2+2*f.val)).toNat*pw f+(mem (kp+t*(2*F)+2*f.val)).toNat) →
        (mem (kt f+(mem (desc+2+2*f.val)).toNat*pw f+(mem (kp+t*(2*F)+2*f.val)).toNat)).toNat <
          dout f))
    (d1 : kp+keys*(2*F) ≤ vp ∨ vp+keys*cols ≤ kp) (d2 : desc+(2+2*F) ≤ vp ∨ vp+keys*cols ≤ desc)
    (d3 : ya+∏ f, dout f ≤ vp ∨ vp+keys*cols ≤ ya)
    (d4 : ∀ t < keys, ∀ f : Fin F, 0 ≤ mem (kp+t*(2*F)+2*f.val) →
      (kt f+(mem (desc+2+2*f.val)).toNat*pw f+(mem (kp+t*(2*F)+2*f.val)).toNat < vp ∨
        vp+keys*cols ≤ kt f+(mem (desc+2+2*f.val)).toNat*pw f+(mem (kp+t*(2*F)+2*f.val)).toNat)) :
    IMeets lim P addr d [(F : ℤ),(desc : ℤ),(kp : ℤ),(keys : ℤ),(ktp : ℤ),(ya : ℤ),(dp : ℤ),
        (vp : ℤ),(cols : ℤ),(cl : ℤ)] mem live (400*((keys+1)*(F+1)))
      (fun _ μ' r' => SameOn (fun y => y < vp ∨ vp+keys*cols ≤ y ∨
          ∀ t < keys, y ≠ vp+t*cols+cl) mem μ' ∧ live ⊆ r' ∧
        (∀ t < keys, ((vp+t*cols+cl : ℕ) : ℤ) ∈ r') ∧
        ∀ t < keys, μ' (vp+t*cols+cl) = h2Q3MCopyVal mem desc kp kt pw dout ya t) := by
  have hw := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have hcp : 1 ≤ cols := by omega
  have hkc : keys ≤ keys*cols := Nat.le_mul_of_pos_right _ hcp
  have hvle : vp ≤ lim.space := by omega
  have hkt : ∀ j (hj : j < F), mem (ktp+2*j) = kt ⟨j,hj⟩ ∧ mem (ktp+2*j+1) = pw ⟨j,hj⟩ := fun j hj =>
    ⟨by simpa using hseg ⟨j,hj⟩ 0 (by simp), by simpa using hseg ⟨j,hj⟩ 1 (by simp)⟩
  have hdp : ∀ j (hj : j < F), mem (dp+j) = dout ⟨j,hj⟩ := fun j hj =>
    by rw [hdseg j (by simp [hj])]; simp [List.getElem_ofFn]
  have hQeq : ∀ t j (hj : j < F), m9Q mem desc kp ktp F t j =
      kt ⟨j,hj⟩+(mem (desc+2+2*j)).toNat*pw ⟨j,hj⟩+(mem (kp+t*(2*F)+2*j)).toNat := by
    intro t j hj
    simp only [m9Q, m9Code, (hkt j hj).1, (hkt j hj).2]; simp
  have hDo : ∀ j (hj : j < F), m9Do mem dp j = dout ⟨j,hj⟩ := fun j hj => by simp [m9Do, hdp j hj]
  have hprod : ∏ f ∈ Finset.range F, m9Do mem dp f = ∏ f, dout f := by
    rw [← Fin.prod_univ_eq_prod_range (fun f => m9Do mem dp f) F]
    exact Finset.prod_congr rfl fun f _ => hDo f.1 f.2
  refine IMeets.of_body hP ?_
  unfold h2q3m9Body
  set σ0 : State := ⟨frame [(F : ℤ),(desc : ℤ),(kp : ℤ),(keys : ℤ),(ktp : ℤ),(ya : ℤ),(dp : ℤ),
    (vp : ℤ),(cols : ℤ),(cl : ℤ)], mem⟩ with hσ0
  refine IEnds.thenI (40*F+50) (m9_Z (σ := σ0) (r := live) (F := F) (dp := dp) hS (by simp [σ0, frame])
    (by simp [σ0, frame]) (by omega)
    (fun j hj => m9_spmem sd j (by omega))) (by have := m9_cost keys F; omega) ?_
  rintro σ1 r1 ⟨hloc, hm, hr1, h22⟩
  subst hr1
  have hm' : σ1.mem = mem := hm
  have hl : ∀ x, x < 10 → σ1.loc x = σ0.loc x := fun x hx => hloc x (by omega) (by omega)
  set b0 : ℕ := if ∃ f < F, mem (dp+f) = 0 then 1 else 0 with hb0d
  have e22 : σ1.loc 22 = ((b0 : ℕ) : ℤ) := by rw [h22]; simp only [hb0d, σ0]; split_ifs <;> simp
  clear h22 hloc
  have hb01 : b0 ≤ 1 := by simp only [hb0d]; split_ifs <;> omega
  have hnz : b0 = 0 → ∀ j < F, 1 ≤ m9Do mem dp j := by
    intro hb j hj
    have hz : ¬ ∃ f < F, mem (dp+f) = 0 := by
      intro h; simp only [hb0d, if_pos h] at hb; omega
    have h1 : 0 ≤ mem (dp+j) := by rw [hdp j hj]; positivity
    have h2 : mem (dp+j) ≠ 0 := fun h => hz ⟨j, hj, h⟩
    simp only [m9Do]; omega
  have hvlt : ∀ t < keys, vp < lim.space := fun t ht => by
    have : 1 ≤ keys*cols := le_trans (by omega) hkc
    omega
  have tF : ∀ t < keys, t*(2*F)+2*F ≤ keys*(2*F) := fun t ht => by
    have : (t+1)*(2*F) ≤ keys*(2*F) := Nat.mul_le_mul_right _ ht
    nlinarith
  -- the slot facts, in `m9Q` form
  have hslot : ∀ t < keys, ∀ j (hj : j < F), 0 ≤ m9Code mem kp F t j →
      ((m9Q mem desc kp ktp F t j : ℕ) : ℤ) ∈ r1 ∧ m9Q mem desc kp ktp F t j < lim.space ∧
      (0 ≤ mem (m9Q mem desc kp ktp F t j) →
        (mem (m9Q mem desc kp ktp F t j)).toNat < m9Do mem dp j) := by
    intro t ht j hj hc
    rw [hQeq t j hj, hDo j hj]
    exact hsl t ht ⟨j, hj⟩ hc
  have hslotOut : ∀ t < keys, ∀ j (hj : j < F), 0 ≤ m9Code mem kp F t j →
      m9Out vp (keys*cols) (m9Q mem desc kp ktp F t j) := by
    intro t ht j hj hc
    rw [hQeq t j hj]
    exact d4 t ht ⟨j, hj⟩ hc
  -- the output index of a key lies in the output buffer
  have hidx : ∀ t < keys, (m9Iter mem desc kp ktp dp F t b0 F).1 = 0 →
      (m9Iter mem desc kp ktp dp F t b0 F).2.1 < ∏ f, dout f := by
    intro t ht h0
    have hb : b0 = 0 := by
      by_contra hne; exact m9Iter_bad mem desc kp ktp dp F t b0 hne F h0
    have := m9Iter_bd mem desc kp ktp dp F t b0 (hnz hb)
      (fun j hj a b => (hslot t ht j hj a).2.2 b) F le_rfl
    rw [hprod] at this
    exact lt_of_lt_of_le this.1 this.2
  have HIn : ∀ t < keys, M9In lim r1 mem F desc kp ktp dp t b0 := by
    intro t ht
    have tF' := tF t ht
    refine ⟨fun j hj => ⟨?_, by omega⟩, fun j hj => ⟨?_, by omega⟩, fun j hj => ⟨?_, by omega, ?_⟩,
      fun j hj => ⟨?_, by omega⟩, fun j hj => ⟨?_, ?_, ?_, ?_⟩, fun j hj hc => hslot t ht j hj hc,
      hnz, ?_⟩
    · have := m9_spmem skp (t*(2*F)+2*j) (by exact_mod_cast (show t*(2*F)+2*j < keys*(2*F) by omega))
      rwa [← add_assoc] at this
    · have := m9_spmem sde (2+2*j) (by push_cast; omega); rwa [← add_assoc] at this
    · exact m9_spmem sk (2*j) (by push_cast; omega)
    · have := m9_spmem sk (2*j+1) (by push_cast; omega); rwa [← add_assoc] at this
    · exact m9_spmem sd j (by omega)
    · exact hnn ⟨j, hj⟩
    · rw [(hkt j hj).1]; positivity
    · rw [(hkt j hj).2]; positivity
    · rw [hdp j hj]; positivity
    · rw [hprod]; omega
  have HY : ∀ t < keys, (m9Iter mem desc kp ktp dp F t b0 F).1 = 0 →
      ((ya+(m9Iter mem desc kp ktp dp F t b0 F).2.1 : ℕ) : ℤ) ∈ r1 ∧
      ya+(m9Iter mem desc kp ktp dp F t b0 F).2.1 < lim.space ∧
      |mem (ya+(m9Iter mem desc kp ktp dp F t b0 F).2.1)| ≤ lim.word := by
    intro t ht h0
    have := hidx t ht h0
    exact ⟨m9_spmem sya _ (by exact_mod_cast this), by omega, hyw _ this⟩
  have HYo : ∀ t < keys, (m9Iter mem desc kp ktp dp F t b0 F).1 = 0 →
      m9Out vp (keys*cols) (ya+(m9Iter mem desc kp ktp dp F t b0 F).2.1) := by
    intro t ht h0
    have := hidx t ht h0
    unfold m9Out; omega
  have HC : ∀ t < keys, ∀ j < F, m9Out vp (keys*cols) (kp+t*(2*F)+2*j) ∧
      m9Out vp (keys*cols) (desc+2+2*j) ∧ m9Out vp (keys*cols) (ktp+2*j) ∧
      m9Out vp (keys*cols) (ktp+2*j+1) ∧ m9Out vp (keys*cols) (dp+j) := by
    intro t ht j hj
    have tF' := tF t ht
    unfold m9Out
    omega
  have hO : M9Outer lim r1 mem F desc kp keys ktp ya dp vp cols cl b0 :=
    { hb0 := hb01, hF := cS F (by omega), hk := cS keys (by omega), hcl := hcl, hbs := hkp
      hFs := by omega, hvs := hvs, H := HIn, hY := HY, hc := HC
      hQ := fun t ht j hj hc => hslotOut t ht j hj hc, hYo := HYo }
  have key := m9_outer (P := P) (d := d) (σ := σ1) (r := r1) (F := F) (desc := desc) (kp := kp)
    (keys := keys) (ktp := ktp) (ya := ya) (dp := dp) (vp := vp) (cols := cols) (cl := cl) (b0 := b0) hS
    (by rw [hl 0 (by omega)]; simp [σ0, frame]) (by rw [hl 1 (by omega)]; simp [σ0, frame])
    (by rw [hl 2 (by omega)]; simp [σ0, frame]) (by rw [hl 3 (by omega)]; simp [σ0, frame])
    (by rw [hl 4 (by omega)]; simp [σ0, frame]) (by rw [hl 5 (by omega)]; simp [σ0, frame])
    (by rw [hl 6 (by omega)]; simp [σ0, frame]) (by rw [hl 7 (by omega)]; simp [σ0, frame])
    (by rw [hl 8 (by omega)]; simp [σ0, frame]) (by rw [hl 9 (by omega)]; simp [σ0, frame])
    e22 (by rw [hm']; exact hO)
  refine key.mono (Nat.le_sub_of_add_le (m9_cost keys F)) ?_
  rintro σ' r' ⟨hA, hB, hC, hD⟩
  rw [hm'] at hA hB
  have tgt_in : ∀ t < keys, vp ≤ vp+t*cols+cl ∧ vp+t*cols+cl < vp+keys*cols := by
    intro t ht
    have : (t+1)*cols ≤ keys*cols := Nat.mul_le_mul_right _ ht
    have h3 : (t+1)*cols = t*cols+cols := by ring
    omega
  refine ⟨fun y hy => hA y ?_, hD, hC, fun t ht => ?_⟩
  · intro t ht
    have := tgt_in t ht
    rcases hy with hy | hy | hy
    · omega
    · omega
    · exact hy t ht
  · rw [hB t ht]
    exact h2q3m9_link mem desc kp ktp dp F t ya kt pw dout (fun f => hkt f.1 f.2)
      (fun f => hdp f.1 f.2) (fun f h1 h2 => (hsl t ht f h1).2.2 h2)

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM9Part` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `copy` (M9): the part
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- The part; the constant is `400`. -/
def h2q3m9Part : H2Q3MPart 1 (fun A _ => A.copy) (fun _ _ => True) (H2Q3MCopySpec 400) where
  lib _ := [h2q3m9Body]
  len := 1
  hlen _ := rfl
  ent := ![0]
  spec := by
    intro A P base hown hinst _
    have hA : A.copy = base := by simpa using hown 0
    have hP : P[A.copy]? = some h2q3m9Body := by
      rw [hA]; simpa using hinst 0 (by simp)
    intro lim d F mem live kt pw dout desc kp keys ktp ya dp vp cols cl top hS _ h1 h2 h3 h4 h5 h6 h7 h8
      h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22
    exact m9_meets hP F mem live kt pw dout desc kp keys ktp ya dp vp cols cl top hS h1 h2 h3 h4 h5 h6 h7
      h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22

/-- (M9, M) -/
theorem h2Q3M_m9_copy_done : type_of% @h2Q3M_m9_copy := ⟨400, ⟨h2q3m9Part⟩⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunSCopy` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg run: `copy` with disjointness hypotheses (`h2Q3MR_copyD`)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 8000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3mr_copyD_meets {addr : ℕ} (hP : P[addr]? = some h2q3m9Body) (F : ℕ) (mem : ℕ → ℤ) (live : Set ℤ)
    (kt pw dout : Fin F → ℕ) (desc kp keys ktp ya dp vp cols cl : ℕ) (hS : Std lim)
    (hseg : ∀ f : Fin F, Seg mem (ktp+2*f.val) [(kt f : ℤ),(pw f : ℤ)])
    (hdseg : Seg mem dp (List.ofFn fun f => (dout f : ℤ))) (h1 : ktp+2*F ≤ vp ∨ vp+keys*cols ≤ ktp) (h2 : dp+F ≤ vp ∨ vp+keys*cols ≤ dp)
    (h1s : ktp+2*F ≤ lim.space) (h2s : dp+F ≤ lim.space)
    (hcl : cl < cols) (hvs : vp+keys*cols ≤ lim.space)
    (sk : oracleLightDenseSpan live ktp (2*F)) (sd : oracleLightDenseSpan live dp F)
    (sde : oracleLightDenseSpan live desc (2+2*F)) (hde : desc+(2+2*F) ≤ lim.space)
    (hnn : ∀ f : Fin F, 0 ≤ mem (desc+2+2*f.val))
    (skp : oracleLightDenseSpan live kp (keys*(2*F))) (hkp : kp+keys*(2*F) ≤ lim.space)
    (sya : oracleLightDenseSpan live ya (∏ f, dout f)) (hya : ya+∏ f, dout f ≤ lim.space)
    (hyw : ∀ i < ∏ f, dout f, |mem (ya+i)| ≤ lim.word)
    (hsl : ∀ t < keys, ∀ f : Fin F, 0 ≤ mem (kp+t*(2*F)+2*f.val) →
      ((kt f+(mem (desc+2+2*f.val)).toNat*pw f+(mem (kp+t*(2*F)+2*f.val)).toNat : ℕ) : ℤ) ∈ live ∧
      kt f+(mem (desc+2+2*f.val)).toNat*pw f+(mem (kp+t*(2*F)+2*f.val)).toNat < lim.space ∧
      (0 ≤ mem (kt f+(mem (desc+2+2*f.val)).toNat*pw f+(mem (kp+t*(2*F)+2*f.val)).toNat) →
        (mem (kt f+(mem (desc+2+2*f.val)).toNat*pw f+(mem (kp+t*(2*F)+2*f.val)).toNat)).toNat <
          dout f))
    (d1 : kp+keys*(2*F) ≤ vp ∨ vp+keys*cols ≤ kp) (d2 : desc+(2+2*F) ≤ vp ∨ vp+keys*cols ≤ desc)
    (d3 : ya+∏ f, dout f ≤ vp ∨ vp+keys*cols ≤ ya)
    (d4 : ∀ t < keys, ∀ f : Fin F, 0 ≤ mem (kp+t*(2*F)+2*f.val) →
      (kt f+(mem (desc+2+2*f.val)).toNat*pw f+(mem (kp+t*(2*F)+2*f.val)).toNat < vp ∨
        vp+keys*cols ≤ kt f+(mem (desc+2+2*f.val)).toNat*pw f+(mem (kp+t*(2*F)+2*f.val)).toNat)) :
    IMeets lim P addr d [(F : ℤ),(desc : ℤ),(kp : ℤ),(keys : ℤ),(ktp : ℤ),(ya : ℤ),(dp : ℤ),
        (vp : ℤ),(cols : ℤ),(cl : ℤ)] mem live (400*((keys+1)*(F+1)))
      (fun _ μ' r' => SameOn (fun y => y < vp ∨ vp+keys*cols ≤ y ∨
          ∀ t < keys, y ≠ vp+t*cols+cl) mem μ' ∧ live ⊆ r' ∧
        (∀ t < keys, ((vp+t*cols+cl : ℕ) : ℤ) ∈ r') ∧
        ∀ t < keys, μ' (vp+t*cols+cl) = h2Q3MCopyVal mem desc kp kt pw dout ya t) := by
  have hw := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have hcp : 1 ≤ cols := by omega
  have hkc : keys ≤ keys*cols := Nat.le_mul_of_pos_right _ hcp
  have hvle : vp ≤ lim.space := by omega
  have hkt : ∀ j (hj : j < F), mem (ktp+2*j) = kt ⟨j,hj⟩ ∧ mem (ktp+2*j+1) = pw ⟨j,hj⟩ := fun j hj =>
    ⟨by simpa using hseg ⟨j,hj⟩ 0 (by simp), by simpa using hseg ⟨j,hj⟩ 1 (by simp)⟩
  have hdp : ∀ j (hj : j < F), mem (dp+j) = dout ⟨j,hj⟩ := fun j hj =>
    by rw [hdseg j (by simp [hj])]; simp [List.getElem_ofFn]
  have hQeq : ∀ t j (hj : j < F), m9Q mem desc kp ktp F t j =
      kt ⟨j,hj⟩+(mem (desc+2+2*j)).toNat*pw ⟨j,hj⟩+(mem (kp+t*(2*F)+2*j)).toNat := by
    intro t j hj
    simp only [m9Q, m9Code, (hkt j hj).1, (hkt j hj).2]; simp
  have hDo : ∀ j (hj : j < F), m9Do mem dp j = dout ⟨j,hj⟩ := fun j hj => by simp [m9Do, hdp j hj]
  have hprod : ∏ f ∈ Finset.range F, m9Do mem dp f = ∏ f, dout f := by
    rw [← Fin.prod_univ_eq_prod_range (fun f => m9Do mem dp f) F]
    exact Finset.prod_congr rfl fun f _ => hDo f.1 f.2
  refine IMeets.of_body hP ?_
  unfold h2q3m9Body
  set σ0 : State := ⟨frame [(F : ℤ),(desc : ℤ),(kp : ℤ),(keys : ℤ),(ktp : ℤ),(ya : ℤ),(dp : ℤ),
    (vp : ℤ),(cols : ℤ),(cl : ℤ)], mem⟩ with hσ0
  refine IEnds.thenI (40*F+50) (m9_Z (σ := σ0) (r := live) (F := F) (dp := dp) hS (by simp [σ0, frame])
    (by simp [σ0, frame]) (by omega)
    (fun j hj => m9_spmem sd j (by omega))) (by have := m9_cost keys F; omega) ?_
  rintro σ1 r1 ⟨hloc, hm, hr1, h22⟩
  subst hr1
  have hm' : σ1.mem = mem := hm
  have hl : ∀ x, x < 10 → σ1.loc x = σ0.loc x := fun x hx => hloc x (by omega) (by omega)
  set b0 : ℕ := if ∃ f < F, mem (dp+f) = 0 then 1 else 0 with hb0d
  have e22 : σ1.loc 22 = ((b0 : ℕ) : ℤ) := by rw [h22]; simp only [hb0d, σ0]; split_ifs <;> simp
  clear h22 hloc
  have hb01 : b0 ≤ 1 := by simp only [hb0d]; split_ifs <;> omega
  have hnz : b0 = 0 → ∀ j < F, 1 ≤ m9Do mem dp j := by
    intro hb j hj
    have hz : ¬ ∃ f < F, mem (dp+f) = 0 := by
      intro h; simp only [hb0d, if_pos h] at hb; omega
    have h1 : 0 ≤ mem (dp+j) := by rw [hdp j hj]; positivity
    have h2 : mem (dp+j) ≠ 0 := fun h => hz ⟨j, hj, h⟩
    simp only [m9Do]; omega
  have hvlt : ∀ t < keys, vp < lim.space := fun t ht => by
    have : 1 ≤ keys*cols := le_trans (by omega) hkc
    omega
  have tF : ∀ t < keys, t*(2*F)+2*F ≤ keys*(2*F) := fun t ht => by
    have : (t+1)*(2*F) ≤ keys*(2*F) := Nat.mul_le_mul_right _ ht
    nlinarith
  -- the slot facts, in `m9Q` form
  have hslot : ∀ t < keys, ∀ j (hj : j < F), 0 ≤ m9Code mem kp F t j →
      ((m9Q mem desc kp ktp F t j : ℕ) : ℤ) ∈ r1 ∧ m9Q mem desc kp ktp F t j < lim.space ∧
      (0 ≤ mem (m9Q mem desc kp ktp F t j) →
        (mem (m9Q mem desc kp ktp F t j)).toNat < m9Do mem dp j) := by
    intro t ht j hj hc
    rw [hQeq t j hj, hDo j hj]
    exact hsl t ht ⟨j, hj⟩ hc
  have hslotOut : ∀ t < keys, ∀ j (hj : j < F), 0 ≤ m9Code mem kp F t j →
      m9Out vp (keys*cols) (m9Q mem desc kp ktp F t j) := by
    intro t ht j hj hc
    rw [hQeq t j hj]
    exact d4 t ht ⟨j, hj⟩ hc
  -- the output index of a key lies in the output buffer
  have hidx : ∀ t < keys, (m9Iter mem desc kp ktp dp F t b0 F).1 = 0 →
      (m9Iter mem desc kp ktp dp F t b0 F).2.1 < ∏ f, dout f := by
    intro t ht h0
    have hb : b0 = 0 := by
      by_contra hne; exact m9Iter_bad mem desc kp ktp dp F t b0 hne F h0
    have := m9Iter_bd mem desc kp ktp dp F t b0 (hnz hb)
      (fun j hj a b => (hslot t ht j hj a).2.2 b) F le_rfl
    rw [hprod] at this
    exact lt_of_lt_of_le this.1 this.2
  have HIn : ∀ t < keys, M9In lim r1 mem F desc kp ktp dp t b0 := by
    intro t ht
    have tF' := tF t ht
    refine ⟨fun j hj => ⟨?_, by omega⟩, fun j hj => ⟨?_, by omega⟩, fun j hj => ⟨?_, by omega, ?_⟩,
      fun j hj => ⟨?_, by omega⟩, fun j hj => ⟨?_, ?_, ?_, ?_⟩, fun j hj hc => hslot t ht j hj hc,
      hnz, ?_⟩
    · have := m9_spmem skp (t*(2*F)+2*j) (by exact_mod_cast (show t*(2*F)+2*j < keys*(2*F) by omega))
      rwa [← add_assoc] at this
    · have := m9_spmem sde (2+2*j) (by push_cast; omega); rwa [← add_assoc] at this
    · exact m9_spmem sk (2*j) (by push_cast; omega)
    · have := m9_spmem sk (2*j+1) (by push_cast; omega); rwa [← add_assoc] at this
    · exact m9_spmem sd j (by omega)
    · exact hnn ⟨j, hj⟩
    · rw [(hkt j hj).1]; positivity
    · rw [(hkt j hj).2]; positivity
    · rw [hdp j hj]; positivity
    · rw [hprod]; omega
  have HY : ∀ t < keys, (m9Iter mem desc kp ktp dp F t b0 F).1 = 0 →
      ((ya+(m9Iter mem desc kp ktp dp F t b0 F).2.1 : ℕ) : ℤ) ∈ r1 ∧
      ya+(m9Iter mem desc kp ktp dp F t b0 F).2.1 < lim.space ∧
      |mem (ya+(m9Iter mem desc kp ktp dp F t b0 F).2.1)| ≤ lim.word := by
    intro t ht h0
    have := hidx t ht h0
    exact ⟨m9_spmem sya _ (by exact_mod_cast this), by omega, hyw _ this⟩
  have HYo : ∀ t < keys, (m9Iter mem desc kp ktp dp F t b0 F).1 = 0 →
      m9Out vp (keys*cols) (ya+(m9Iter mem desc kp ktp dp F t b0 F).2.1) := by
    intro t ht h0
    have := hidx t ht h0
    unfold m9Out; omega
  have HC : ∀ t < keys, ∀ j < F, m9Out vp (keys*cols) (kp+t*(2*F)+2*j) ∧
      m9Out vp (keys*cols) (desc+2+2*j) ∧ m9Out vp (keys*cols) (ktp+2*j) ∧
      m9Out vp (keys*cols) (ktp+2*j+1) ∧ m9Out vp (keys*cols) (dp+j) := by
    intro t ht j hj
    have tF' := tF t ht
    unfold m9Out
    omega
  have hO : M9Outer lim r1 mem F desc kp keys ktp ya dp vp cols cl b0 :=
    { hb0 := hb01, hF := cS F (by omega), hk := cS keys (by omega), hcl := hcl, hbs := hkp
      hFs := by omega, hvs := hvs, H := HIn, hY := HY, hc := HC
      hQ := fun t ht j hj hc => hslotOut t ht j hj hc, hYo := HYo }
  have key := m9_outer (P := P) (d := d) (σ := σ1) (r := r1) (F := F) (desc := desc) (kp := kp)
    (keys := keys) (ktp := ktp) (ya := ya) (dp := dp) (vp := vp) (cols := cols) (cl := cl) (b0 := b0) hS
    (by rw [hl 0 (by omega)]; simp [σ0, frame]) (by rw [hl 1 (by omega)]; simp [σ0, frame])
    (by rw [hl 2 (by omega)]; simp [σ0, frame]) (by rw [hl 3 (by omega)]; simp [σ0, frame])
    (by rw [hl 4 (by omega)]; simp [σ0, frame]) (by rw [hl 5 (by omega)]; simp [σ0, frame])
    (by rw [hl 6 (by omega)]; simp [σ0, frame]) (by rw [hl 7 (by omega)]; simp [σ0, frame])
    (by rw [hl 8 (by omega)]; simp [σ0, frame]) (by rw [hl 9 (by omega)]; simp [σ0, frame])
    e22 (by rw [hm']; exact hO)
  refine key.mono (Nat.le_sub_of_add_le (m9_cost keys F)) ?_
  rintro σ' r' ⟨hA, hB, hC, hD⟩
  rw [hm'] at hA hB
  have tgt_in : ∀ t < keys, vp ≤ vp+t*cols+cl ∧ vp+t*cols+cl < vp+keys*cols := by
    intro t ht
    have : (t+1)*cols ≤ keys*cols := Nat.mul_le_mul_right _ ht
    have h3 : (t+1)*cols = t*cols+cols := by ring
    omega
  refine ⟨fun y hy => hA y ?_, hD, hC, fun t ht => ?_⟩
  · intro t ht
    have := tgt_in t ht
    rcases hy with hy | hy | hy
    · omega
    · omega
    · exact hy t ht
  · rw [hB t ht]
    exact h2q3m9_link mem desc kp ktp dp F t ya kt pw dout (fun f => hkt f.1 f.2)
      (fun f => hdp f.1 f.2) (fun f h1 h2 => (hsl t ht f h1).2.2 h2)

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersLibSortCopy` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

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

/-! ### merged from `FrontierH2_Q3_OwnersLibSortCmp` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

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

/-! ### merged from `FrontierH2_Q3_OwnersKeyKULoop` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K1 `kunit` (h2q3nku_): a counting loop over an arbitrary `Stmt` body

`smFor_iends` with the body a `Stmt` (not an `Sm` list): the body is given by its one-round state
function `bst`, which must keep the counter register.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem Sm.step_st_nku (E : SmEnv) (a e : Expr) (s : SlSt) :
    (Sm.st a e).step E s = ⟨s.ρ, Function.update s.μ (slEv s.ρ a) (slEv s.ρ e), insert ((slEv s.ρ a : ℕ) : ℤ) s.r⟩ := rfl
theorem Sm.step_call_nku (E : SmEnv) (p : ℕ) (args : List Expr) (x : ℕ) (s : SlSt) :
    (Sm.call p args x).step E s = ⟨Function.update s.ρ x (E.O p (args.map (slEv s.ρ)) s.μ),
      E.Mf p (args.map (slEv s.ρ)) s.μ, E.Rf p (args.map (slEv s.ρ)) s.r⟩ := rfl

section

variable {lim : Limits} {P : Program} {d B : ℕ}

/-- Iterates of a general round function. -/
def h2q3nkuIter (bst : SlSt → SlSt) (i : ℕ) (s0 : SlSt) : ℕ → SlSt
  | 0 => { s0 with ρ := Function.update s0.ρ i 0 }
  | j+1 =>
    let s1 := bst (h2q3nkuIter bst i s0 j)
    { s1 with ρ := Function.update s1.ρ i (j+1) }

theorem h2q3nkuIter_counter (bst : SlSt → SlSt) (i : ℕ) (s0 : SlSt) (hb : ∀ s, (bst s).ρ i = s.ρ i) :
    ∀ j, (h2q3nkuIter bst i s0 j).ρ i = j
  | 0 => by simp [h2q3nkuIter]
  | j+1 => by simp [h2q3nkuIter]

theorem h2q3nkuFor_iends (hB : (B : ℤ) ≤ lim.word) (i : ℕ) (hi : Expr) (n : ℕ) (body : Stmt)
    (bst : SlSt → SlSt) (bc : SlSt → ℕ) (s0 : SlSt) (r0 : Set ℤ) (hr0 : s0.r ⊆ r0)
    (hbi : ∀ s, (bst s).ρ i = s.ρ i)
    (hhi : ∀ j ≤ n, slRok (h2q3nkuIter bst i s0 j).ρ B hi ∧ slEv (h2q3nkuIter bst i s0 j).ρ hi = n)
    (hok : ∀ j < n, ∀ r1, (h2q3nkuIter bst i s0 j).r ⊆ r1 →
      IEnds lim P d body (h2q3nkuIter bst i s0 j).σ r1 (bc (h2q3nkuIter bst i s0 j))
        fun σ' r' => σ' = (bst (h2q3nkuIter bst i s0 j)).σ ∧ (bst (h2q3nkuIter bst i s0 j)).r ⊆ r')
    (hn : (n : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for i hi body) s0.σ r0
      ((∑ j ∈ Finset.range n, (hi.cost+bc (h2q3nkuIter bst i s0 j)+7))+hi.cost+5)
      fun σ' r' => σ' = (h2q3nkuIter bst i s0 n).σ ∧ (h2q3nkuIter bst i s0 n).r ⊆ r' := by
  refine IEnds.forVar (fun j σ r => σ = (h2q3nkuIter bst i s0 j).σ ∧ (h2q3nkuIter bst i s0 j).r ⊆ r) n
    (fun j => bc (h2q3nkuIter bst i s0 j)) ?_ ?_ ?_ ?_ hn le_rfl
  · refine ⟨?_, hr0⟩
    simp only [h2q3nkuIter, SlSt.σ, State.mk.injEq, and_true]
    exact (update_σ_loc s0 i 0)
  · rintro j σ r hj hc ⟨rfl, hr⟩
    refine (hok j hj r hr).mono le_rfl ?_
    rintro σ' r' ⟨rfl, hr'⟩
    have hc' : (bst (h2q3nkuIter bst i s0 j)).ρ i = j := by
      rw [hbi]; exact h2q3nkuIter_counter bst i s0 hbi j
    refine ⟨?_, ?_, hr'⟩
    · simpa [SlSt.σ] using congrArg (fun z : ℕ => (z : ℤ)) hc'
    · simp only [h2q3nkuIter, SlSt.σ, State.mk.injEq, and_true]
      exact (update_σ_loc (bst (h2q3nkuIter bst i s0 j)) i (j+1))
  · rintro σ r _ ⟨h1, h2⟩; exact ⟨h1, h2⟩
  · rintro j σ r hj hc ⟨rfl, hr⟩
    have := slEsr (r := r) (lim := lim) (σ := (h2q3nkuIter bst i s0 j).σ)
      (fun x => rfl) hB hi (hhi j hj).1
    rw [(hhi j hj).2] at this
    exact ⟨this.1, this.2.1, this.2.2⟩

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersSelK2Inner` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S2 `cdig`: the digit loop (subtract `pw` while it fits)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- One subtraction step: `rem := rem - pw ; dig := dig + 1` when `pw ≤ rem`
(registers `10 rem`, `12 pw`, `13 dig`). -/
def h2q3ns2Step : Stmt :=
  .ite (v 10 <' v 12) .skip (.set 10 (v 10 -' v 12) ;; .set 13 (v 13 +' k 1))

/-- The digit loop: `B` rounds (counter `14`, bound `v 6`). -/
def h2q3ns2Inner : Stmt := Stmt.for 14 (v 6) h2q3ns2Step

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3ns2_inner {σ : State} {r : Set ℤ} {B rem0 pw : ℕ}
    (hw : 100 ≤ lim.word) (hB : (B : ℤ) ≤ lim.word) (hrem : (rem0 : ℤ) ≤ lim.word)
    (l6 : σ.loc 6 = B) (l10 : σ.loc 10 = rem0) (l12 : σ.loc 12 = pw) (l13 : σ.loc 13 = 0)
    (hpw : 0 < pw) (hlt : rem0 < B*pw) :
    IEnds lim P d h2q3ns2Inner σ r (40*B+20) fun σ' r' =>
      (∀ x, x ≠ 10 → x ≠ 13 → x ≠ 14 → σ'.loc x = σ.loc x) ∧
      σ'.loc 10 = ((rem0 % pw : ℕ) : ℤ) ∧ σ'.loc 13 = ((rem0 / pw : ℕ) : ℤ) ∧
      σ'.mem = σ.mem ∧ r' = r := by
  have hq : rem0 / pw < B := by
    rw [Nat.div_lt_iff_lt_mul hpw]; exact hlt
  refine IEnds.for (fun j σ1 r1 => (∀ x, x ≠ 10 → x ≠ 13 → x ≠ 14 → σ1.loc x = σ.loc x) ∧
      σ1.loc 10 = ((rem0 - min j (rem0/pw) * pw : ℕ) : ℤ) ∧
      σ1.loc 13 = ((min j (rem0/pw) : ℕ) : ℤ) ∧ σ1.mem = σ.mem ∧ r1 = r) B 30 ?_ ?_ ?_ ?_ hB ?_
  · refine ⟨fun x h10 h13 h14 => by simp [Function.update_apply, h14], ?_, ?_, rfl, rfl⟩
    · simp [Function.update_apply, l10]
    · simp [Function.update_apply, l13]
  · rintro j σ1 r1 hj hl14 ⟨hloc, h10, h13, hm, hr⟩
    have a6 : σ1.loc 6 = B := by rw [hloc 6 (by omega) (by omega) (by omega)]; exact l6
    have a12 : σ1.loc 12 = pw := by rw [hloc 12 (by omega) (by omega) (by omega)]; exact l12
    have hcond : ICR lim σ1 r1 (v 10 <' v 12)
        (((rem0 - min j (rem0/pw) * pw : ℕ) : ℤ) < (pw : ℤ)) :=
      ICR.lt (IPR.var h10) (IPR.var a12)
    have hqpw : rem0 / pw * pw ≤ rem0 := Nat.div_mul_le_self rem0 pw
    have hmod : rem0 % pw < pw := Nat.mod_lt _ hpw
    have hdm : rem0 = pw * (rem0 / pw) + rem0 % pw := (Nat.div_add_mod rem0 pw).symm
    have hjs : (j+1) * pw = j*pw + pw := by ring
    have hqs : rem0 / pw * pw = rem0 - rem0 % pw := by
      rw [Nat.mul_comm]; omega
    refine IEnds.iteL hcond (fun ht => ?_) (fun ht => ?_) (by simp [Cond.cost, Expr.cost])
    · have ht' : rem0 - min j (rem0/pw) * pw < pw := by exact_mod_cast ht
      have hjq : rem0 / pw ≤ j := by
        by_contra hc
        have h1 : min j (rem0/pw) = j := min_eq_left (by omega)
        rw [h1] at ht'
        have : (j+1)*pw ≤ rem0/pw*pw := Nat.mul_le_mul_right _ (by omega)
        omega
      have e : min (j+1) (rem0/pw) = min j (rem0/pw) := by omega
      refine IEnds.skip ⟨by simpa using hl14, fun x h10' h13' h14 => ?_, ?_, ?_, hm, hr⟩
      · simp [Function.update_apply, h14]; exact hloc x h10' h13' h14
      · simp only [e]; simpa using h10
      · simp only [e]; simpa using h13
    · have ht' : ¬ (rem0 - min j (rem0/pw) * pw < pw) := by exact_mod_cast ht
      have hjq : j < rem0 / pw := by
        by_contra hc
        have h1 : min j (rem0/pw) = rem0/pw := min_eq_right (by omega)
        rw [h1] at ht'
        omega
      have h1 : min j (rem0/pw) = j := min_eq_left (by omega)
      have e : min (j+1) (rem0/pw) = j+1 := min_eq_left (by omega)
      rw [h1] at h10 h13 ht'
      have hs1 : IPR lim σ1 r1 (v 10 -' v 12) ((rem0 - j*pw - pw : ℕ) : ℤ) := by
        have := IPR.subN (r := r1) (IPR.var h10) (IPR.var a12) (by omega) (le_trans (by exact_mod_cast (by omega : rem0 - j*pw ≤ rem0)) hrem)
        exact this
      refine IEnds.setI hs1 (by simp [Expr.cost]) fun σ2 s10 sl sm => ?_
      have b13 : σ2.loc 13 = (j : ℤ) := by rw [sl 13 (by omega)]; simpa using h13
      have hj1 : IPR lim σ2 r1 (v 13 +' k 1) ((j+1 : ℕ) : ℤ) :=
        IPR.addN (IPR.var b13) (IPR.const (n := 1) (by omega)) (le_trans (by exact_mod_cast (by omega : j+1 ≤ B)) hB)
      refine IEnds.setL hj1 (by simp [Expr.cost]) fun σ3 s13 sl3 sm3 => ?_
      refine ⟨by simpa using hl14 ▸ (sl3 14 (by omega)).trans (sl 14 (by omega)), fun x h10' h13' h14 => ?_, ?_, ?_, ?_, hr⟩
      · simp [Function.update_apply, h14]
        rw [sl3 x h13', sl x h10']; exact hloc x h10' h13' h14
      · simp only [e]
        simp [Function.update_apply, sl3 10 (by omega), s10]
        omega
      · simp only [e]; simp [Function.update_apply, s13]
      · simp [sm3, sm, hm]
  · intro σ1 r1 hl14 ⟨hloc, h10, h13, hm, hr⟩
    have e : min B (rem0/pw) = rem0/pw := min_eq_right (by omega)
    have hdm : rem0 = pw * (rem0 / pw) + rem0 % pw := (Nat.div_add_mod rem0 pw).symm
    have hqs : rem0 / pw * pw = rem0 - rem0 % pw := by
      rw [Nat.mul_comm]; omega
    rw [e] at h10 h13
    refine ⟨hloc, ?_, h13, hm, hr⟩
    rw [h10]; congr 1; omega
  · intro j σ1 r1 hj hl14 ⟨hloc, h10, h13, hm, hr⟩
    exact ⟨trivial, by simpa [Expr.val] using (hloc 6 (by omega) (by omega) (by omega)).trans l6, trivial⟩
  · simp [Expr.cost]; nlinarith

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersSelK2Pow` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S2 `cdig`: the powers loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- `mem[dg+i] := pw ; pw := pw·B` (`3 dg`, `6 B`, `8 pw`, counter `9`). -/
def h2q3ns2Pow : Stmt := .store (v 3 +' v 9) (v 8) ;; .set 8 (v 8 *' v 6)

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3ns2_pow {σ : State} {r : Set ℤ} {B N dg : ℕ} (hS : Std lim)
    (l3 : σ.loc 3 = dg) (l6 : σ.loc 6 = B) (l7 : σ.loc 7 = N) (l8 : σ.loc 8 = 1)
    (hB1 : 1 ≤ B) (hsp : dg+N ≤ lim.space) (hBN : ((B^N : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 9 (v 7) h2q3ns2Pow) σ r (40*N+20) fun σ' r' =>
      (∀ x, x ≠ 8 → x ≠ 9 → σ'.loc x = σ.loc x) ∧ σ'.loc 8 = ((B^N : ℕ) : ℤ) ∧
      (∀ i < N, σ'.mem (dg+i) = ((B^i : ℕ) : ℤ)) ∧
      (∀ z, (z < dg ∨ dg+N ≤ z) → σ'.mem z = σ.mem z) ∧ r ⊆ r' ∧
      ∀ i < N, ((dg+i : ℕ) : ℤ) ∈ r' := by
  have hw := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have hBle : ∀ j, j ≤ N → ((B^j : ℕ) : ℤ) ≤ lim.word := fun j hj =>
    le_trans (by exact_mod_cast Nat.pow_le_pow_right hB1 hj) hBN
  refine IEnds.for (fun j σ1 r1 => (∀ x, x ≠ 8 → x ≠ 9 → σ1.loc x = σ.loc x) ∧
      σ1.loc 8 = ((B^j : ℕ) : ℤ) ∧ (∀ i < j, σ1.mem (dg+i) = ((B^i : ℕ) : ℤ)) ∧
      (∀ z, (z < dg ∨ dg+j ≤ z) → σ1.mem z = σ.mem z) ∧ r ⊆ r1 ∧
      ∀ i < j, ((dg+i : ℕ) : ℤ) ∈ r1) N 30 ?_ ?_ ?_ ?_ (cS N (by omega)) ?_
  · refine ⟨fun x h8 h9 => by simp [Function.update_apply, h9], by simpa using l8, fun i hi => by omega,
      fun z _ => rfl, subset_rfl, fun i hi => by omega⟩
  · rintro j σ1 r1 hj hl9 ⟨hloc, h8, hm, hout, hr, hl⟩
    have a3 : σ1.loc 3 = dg := by rw [hloc 3 (by omega) (by omega)]; exact l3
    have a6 : σ1.loc 6 = B := by rw [hloc 6 (by omega) (by omega)]; exact l6
    have ha : IPR lim σ1 r1 (v 3 +' v 9) ((dg+j : ℕ) : ℤ) :=
      IPR.addN (IPR.var a3) (IPR.var hl9) (cS _ (by omega))
    have hv : IPR lim σ1 r1 (v 8) ((B^j : ℕ) : ℤ) := IPR.var h8
    unfold h2q3ns2Pow
    refine IEnds.storeI (b := dg+j) ha hv (by omega) (by simp [Expr.cost]) fun σ2 sl sm sm' => ?_
    have b8 : σ2.loc 8 = ((B^j : ℕ) : ℤ) := by rw [sl]; exact h8
    have b6 : σ2.loc 6 = B := by rw [sl]; exact a6
    have hmul : IPR lim σ2 (insert ((dg+j : ℕ) : ℤ) r1) (v 8 *' v 6) ((B^(j+1) : ℕ) : ℤ) := by
      have := IPR.mulN (r := insert ((dg+j : ℕ) : ℤ) r1) (IPR.var b8) (IPR.var b6)
        (by rw [← pow_succ]; exact hBle (j+1) (by omega))
      rwa [← pow_succ] at this
    refine IEnds.setL hmul (by simp [Expr.cost]) fun σ3 s8 sl3 sm3 => ?_
    refine ⟨by rw [sl3 9 (by omega), sl]; exact hl9, fun x h8' h9 => ?_, by simpa using s8, ?_, ?_, ?_, ?_⟩
    · simp [Function.update_apply, h9]
      rw [sl3 x h8', sl]; exact hloc x h8' h9
    · intro i hi
      simp only [sm3]
      by_cases hij : i = j
      · subst hij; exact sm
      · rw [sm' _ (by omega)]; exact hm i (by omega)
    · intro z hz
      simp only [sm3]
      rw [sm' z (by omega)]; exact hout z (by omega)
    · exact hr.trans (Set.subset_insert _ _)
    · intro i hi
      by_cases hij : i = j
      · subst hij; exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (hl i (by omega))
  · intro σ1 r1 hl9 ⟨hloc, h8, hm, hout, hr, hl⟩
    exact ⟨hloc, h8, hm, hout, hr, hl⟩
  · intro j σ1 r1 hj hl9 ⟨hloc, h8, hm, hout, hr, hl⟩
    exact ⟨trivial, by simpa [Expr.val] using (hloc 7 (by omega) (by omega)).trans l7, trivial⟩
  · simp [Expr.cost]; nlinarith

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersSelK2Out` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S2 `cdig`: the digit pass (highest digit first)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- Round `j` of the digit pass: `i := N-1-j`, `pw := mem[dg+i]`, the digit by subtraction,
`mem[dg+i] := digit` (`3 dg`, `6 B`, `7 N`, `10 rem`, `11 i`, `12 pw`, `13 dig`). -/
def h2q3ns2Round : Stmt :=
  .set 11 (v 7 -' v 9 -' k 1) ;; .set 12 (M (v 3 +' v 11)) ;; .set 13 (k 0) ;;
  h2q3ns2Inner ;; .store (v 3 +' v 11) (v 13)

theorem h2q3ns2_digit_split (code B i : ℕ) (hB : 0 < B) :
    code % B^(i+1) % B^i = code % B^i ∧ code % B^(i+1) / B^i = code / B^i % B := by
  have hp : 0 < B^i := pow_pos hB _
  have h : code % B^(i+1) = code % B^i + B^i * (code / B^i % B) := Nat.mod_pow_succ
  have hr : code % B^i < B^i := Nat.mod_lt _ hp
  rw [h]
  constructor
  · rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt hr
  · rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hr, zero_add]

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3ns2_out {σ : State} {r : Set ℤ} {B N dg code : ℕ} (hS : Std lim)
    (l3 : σ.loc 3 = dg) (l6 : σ.loc 6 = B) (l7 : σ.loc 7 = N) (l10 : σ.loc 10 = code)
    (hB1 : 1 ≤ B) (hsp : dg+N ≤ lim.space) (hBN : ((B^N : ℕ) : ℤ) ≤ lim.word)
    (hcode : code < B^N) (hBw : (B : ℤ) ≤ lim.word)
    (hpow : ∀ i < N, σ.mem (dg+i) = ((B^i : ℕ) : ℤ)) (hl : ∀ i < N, ((dg+i : ℕ) : ℤ) ∈ r) :
    IEnds lim P d (Stmt.for 9 (v 7) h2q3ns2Round) σ r (40*B*N+80*N+20) fun σ' r' =>
      (∀ i < N, σ'.mem (dg+i) = ((code / B^i % B : ℕ) : ℤ)) ∧
      (∀ z, (z < dg ∨ dg+N ≤ z) → σ'.mem z = σ.mem z) ∧ r ⊆ r' ∧
      ∀ i < N, ((dg+i : ℕ) : ℤ) ∈ r' := by
  have hw := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have hBle : ∀ j, j ≤ N → ((B^j : ℕ) : ℤ) ≤ lim.word := fun j hj =>
    le_trans (by exact_mod_cast Nat.pow_le_pow_right hB1 hj) hBN
  have hcw : (code : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hcode.le) hBN
  refine IEnds.for (fun j σ1 r1 => (∀ x, x ≠ 9 → x ≠ 10 → x ≠ 11 → x ≠ 12 → x ≠ 13 → x ≠ 14 →
        σ1.loc x = σ.loc x) ∧
      σ1.loc 10 = ((code % B^(N-j) : ℕ) : ℤ) ∧ (∀ i < N-j, σ1.mem (dg+i) = ((B^i : ℕ) : ℤ)) ∧
      (∀ i, N-j ≤ i → i < N → σ1.mem (dg+i) = ((code / B^i % B : ℕ) : ℤ)) ∧
      (∀ z, (z < dg ∨ dg+N ≤ z) → σ1.mem z = σ.mem z) ∧ r ⊆ r1) N (40*B+60) ?_ ?_ ?_ ?_
      (cS N (by omega)) ?_
  · refine ⟨fun x h9 _ _ _ _ h14 => by simp [Function.update_apply, h9], ?_, ?_, fun i hi => by omega,
      fun z _ => rfl, subset_rfl⟩
    · simp [Function.update_apply, l10, Nat.mod_eq_of_lt hcode]
    · simpa using hpow
  · rintro j σ1 r1 hj hl9 ⟨hloc, h10, hm, hd, hout, hr⟩
    have a3 : σ1.loc 3 = dg := by rw [hloc 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l3
    have a6 : σ1.loc 6 = B := by rw [hloc 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l6
    have a7 : σ1.loc 7 = N := by rw [hloc 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l7
    obtain ⟨i, hi⟩ : ∃ i, i = N - j - 1 := ⟨_, rfl⟩
    have hNj : N - j = i + 1 := by omega
    have hiN : i < N := by omega
    have hp : 0 < B^i := pow_pos hB1 _
    obtain ⟨hs1, hs2⟩ := h2q3ns2_digit_split code B i hB1
    have hs : IPR lim σ1 r1 (v 7 -' v 9 -' k 1) ((i : ℕ) : ℤ) := by
      have h1 : IPR lim σ1 r1 (v 7 -' v 9) ((N - j : ℕ) : ℤ) :=
        IPR.subN (IPR.var a7) (IPR.var hl9) (by omega) (cS _ (by omega))
      have h2 := IPR.subN h1 (IPR.const (n := 1) (by omega)) (by omega) (cS _ (by omega))
      rwa [show N - j - 1 = i by omega] at h2
    unfold h2q3ns2Round
    refine IEnds.setI hs (by simp [Expr.cost]) fun σ2 s11 sl sm => ?_
    have b3 : σ2.loc 3 = dg := by rw [sl 3 (by omega)]; exact a3
    have b6 : σ2.loc 6 = B := by rw [sl 6 (by omega)]; exact a6
    have hmi : σ2.mem (dg+i) = ((B^i : ℕ) : ℤ) := by rw [sm]; exact hm i (by omega)
    have hld : IPR lim σ2 r1 (M (v 3 +' v 11)) ((B^i : ℕ) : ℤ) :=
      IPR.load (IPR.addN (IPR.var b3) (IPR.var s11) (cS _ (by omega))) (by omega) hmi (hr (hl i hiN))
    refine IEnds.setI hld (by simp [Expr.cost]) fun σ3 s12 sl3 sm3 => ?_
    refine IEnds.setI (z := ((0 : ℕ) : ℤ)) (IPR.const (n := 0) (by omega)) (by simp [Expr.cost])
      fun σ4 s13 sl4 sm4 => ?_
    have c6 : σ4.loc 6 = B := by rw [sl4 6 (by omega), sl3 6 (by omega)]; exact b6
    have c10 : σ4.loc 10 = ((code % B^(i+1) : ℕ) : ℤ) := by
      rw [sl4 10 (by omega), sl3 10 (by omega), sl 10 (by omega), h10, hNj]
    have c12 : σ4.loc 12 = ((B^i : ℕ) : ℤ) := by rw [sl4 12 (by omega)]; exact s12
    have c13 : σ4.loc 13 = 0 := by simpa using s13
    have hrem : ((code % B^(i+1) : ℕ) : ℤ) ≤ lim.word :=
      le_trans (by exact_mod_cast (Nat.mod_le _ _ |>.trans hcode.le)) hBN
    have hlt : code % B^(i+1) < B * B^i := by
      rw [show B * B^i = B^(i+1) by ring]
      exact Nat.mod_lt code (pow_pos hB1 (i+1))
    refine IEnds.thenI (40*B+20) (h2q3ns2_inner (σ := σ4) (r := r1) hw hBw hrem c6 c10 c12 c13 hp hlt)
      (by simp [Expr.cost] <;> omega) ?_
    rintro σ5 r5 ⟨hloc5, h10', h13', hm5, rfl⟩
    have d3 : σ5.loc 3 = dg := by
      rw [hloc5 3 (by omega) (by omega) (by omega), sl4 3 (by omega), sl3 3 (by omega)]; exact b3
    have d11 : σ5.loc 11 = i := by
      rw [hloc5 11 (by omega) (by omega) (by omega), sl4 11 (by omega), sl3 11 (by omega)]; exact s11
    have ha : IPR lim σ5 r5 (v 3 +' v 11) ((dg+i : ℕ) : ℤ) :=
      IPR.addN (IPR.var d3) (IPR.var d11) (cS _ (by omega))
    have he : IPR lim σ5 r5 (v 13) ((code / B^i % B : ℕ) : ℤ) := IPR.var (by rw [h13', hs2])
    refine IEnds.storeL (b := dg+i) ha he (by omega) (by simp [Expr.cost]) fun σ6 hl6 hm6 hm6' => ?_
    have hmm : ∀ y, y ≠ dg+i → σ6.mem y = σ1.mem y := fun y hy => by
      rw [hm6' y hy, hm5, sm4, sm3, sm]
    refine ⟨by rw [hl6, hloc5 9 (by omega) (by omega) (by omega), sl4 9 (by omega),
      sl3 9 (by omega), sl 9 (by omega)]; exact hl9, ?_⟩
    refine ⟨fun x h9 h10x h11 h12 h13x h14 => ?_, ?_, fun i' hi' => ?_, fun i' hi1 hi2 => ?_,
      fun z hz => ?_, hr.trans (Set.subset_insert _ _)⟩
    · simp only [Function.update_apply, if_neg h9]
      rw [hl6, hloc5 x h10x h13x h14, sl4 x h13x, sl3 x h12, sl x h11]; exact hloc x h9 h10x h11 h12 h13x h14
    · simp only [Function.update_apply, if_neg (show (10:ℕ) ≠ 9 by omega)]
      rw [hl6, h10', hs1, show N - (j+1) = i by omega]
    · rw [hmm _ (by omega)]; exact hm i' (by omega)
    · by_cases hii : i' = i
      · subst hii; simpa using hm6
      · rw [hmm _ (by omega)]; exact hd i' (by omega) hi2
    · rw [hmm _ (by omega)]; exact hout z hz
  · intro σ1 r1 hl9 ⟨hloc, h10, hm, hd, hout, hr⟩
    refine ⟨fun i hi => hd i (by omega) hi, hout, hr, fun i hi => hr (hl i hi)⟩
  · intro j σ1 r1 hj hl9 ⟨hloc, h10, hm, hd, hout, hr⟩
    exact ⟨trivial, by simpa [Expr.val] using (hloc 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans l7, trivial⟩
  · simp [Expr.cost]; nlinarith

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersSelK2` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S2 `cdig`: the part
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5
  APSP.PriceCertificate

noncomputable section

/-- The body. Registers: `4 F`, `5 L`, `6 B = nmax+1`, `7 N = F(L+1)`, `8` power, `9` counter,
`10` remainder. The powers `B^i` are first stored in the digit cells themselves. -/
def h2q3ns2Body : Stmt :=
  .set 4 (M (v 0 +' k 1)) ;; .set 5 (M (v 0 +' k 2)) ;; .set 6 (M (v 0 +' k 3) +' k 1) ;;
  .set 7 ((v 4 *' v 5) +' v 4) ;; .set 8 (k 1) ;;
  Stmt.for 9 (v 7) h2q3ns2Pow ;; .set 10 (v 2) ;; Stmt.for 9 (v 7) h2q3ns2Round

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3ns2_run {addr g τ code dg F L nmax : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    (hP : P[addr]? = some h2q3ns2Body) (hS : Std lim)
    (m1 : μ (g+1) = F) (m2 : μ (g+2) = L) (m3 : μ (g+3) = nmax)
    (l1 : ((g+1 : ℕ) : ℤ) ∈ r) (l2 : ((g+2 : ℕ) : ℤ) ∈ r) (l3 : ((g+3 : ℕ) : ℤ) ∈ r)
    (hg : g+3 < lim.space) (hsp : dg+F*(L+1) ≤ lim.space)
    (hcode : code < (nmax+1)^(F*(L+1)))
    (hBN : (((nmax+1)^(F*(L+1))*(nmax+1) : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P addr d [(g : ℤ),(τ : ℤ),(code : ℤ),(dg : ℤ)] μ r
      (200*((F*(L+1)+1)*(nmax+2)))
      (fun _ μ' r' => (∀ z, (z < dg ∨ dg+F*(L+1) ≤ z) → μ' z = μ z) ∧ r ⊆ r' ∧
        (∀ i < F*(L+1), ((dg+i : ℕ) : ℤ) ∈ r') ∧
        ∀ i < F*(L+1), μ' (dg+i) = ((code / (nmax+1)^i % (nmax+1) : ℕ) : ℤ)) := by
  have hw := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  obtain ⟨N, hNdef⟩ : ∃ N, N = F*(L+1) := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B, B = nmax+1 := ⟨_, rfl⟩
  rw [← hNdef] at hcode hBN hsp ⊢
  rw [← hBdef] at hcode hBN ⊢
  have hnm2 : nmax+2 = B+1 := by omega
  rw [hnm2]
  obtain ⟨X, hX⟩ : ∃ X, X = (N+1)*(B+1) := ⟨_, rfl⟩
  rw [← hX]
  have hXge : 40*(B*N)+120*N+100 ≤ 200*X := by rw [hX]; nlinarith
  have hB1 : 1 ≤ B := by omega
  have hBN' : ((B^N : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast Nat.le_mul_of_pos_right _ (by omega)) hBN
  have hBw : (B : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast Nat.le_mul_of_pos_left B (pow_pos (by omega) N)) hBN
  have hNw : N ≤ lim.space := by omega
  refine IMeets.of_body hP ?_
  unfold h2q3ns2Body
  have a0 : (⟨frame [(g : ℤ),(τ : ℤ),(code : ℤ),(dg : ℤ)], μ⟩ : State).loc 0 = g := by simp [frame]
  refine IEnds.setI (IPR.load (w := ((F : ℕ) : ℤ)) (IPR.addN (IPR.var a0) (IPR.const (n := 1) (by omega)) (cS _ (by omega)))
    (by omega) (by simpa using m1) l1) (by simp [Expr.cost]; omega) fun σ1 s4 sl sm => ?_
  have b0 : σ1.loc 0 = g := by rw [sl 0 (by omega)]; exact a0
  refine IEnds.setI (IPR.load (w := ((L : ℕ) : ℤ)) (IPR.addN (IPR.var b0) (IPR.const (n := 2) (by omega)) (cS _ (by omega)))
    (by omega) (by rw [sm]; simpa using m2) l2) (by simp [Expr.cost]; omega) fun σ2 s5 sl2 sm2 => ?_
  have c0 : σ2.loc 0 = g := by rw [sl2 0 (by omega)]; exact b0
  have hn3 : IPR lim σ2 r (M (v 0 +' k 3) +' k 1) ((B : ℕ) : ℤ) := by
    have := IPR.addN (IPR.load (IPR.addN (IPR.var c0) (IPR.const (n := 3) (by omega)) (cS _ (by omega)))
      (by omega) (by rw [sm2, sm]; simpa using m3) l3 : IPR lim σ2 r (M (v 0 +' k 3)) ((nmax : ℕ) : ℤ))
      (IPR.const (n := 1) (by omega)) (by rw [hBdef] at hBw; exact_mod_cast hBw)
    rwa [← hBdef] at this
  refine IEnds.setI hn3 (by simp [Expr.cost]; omega) fun σ3 s6 sl3 sm3 => ?_
  have d4 : σ3.loc 4 = F := by rw [sl3 4 (by omega), sl2 4 (by omega)]; exact s4
  have d5 : σ3.loc 5 = L := by rw [sl3 5 (by omega)]; exact s5
  have hn7 : IPR lim σ3 r ((v 4 *' v 5) +' v 4) ((N : ℕ) : ℤ) := by
    have hFL : F*L ≤ N := by rw [hNdef]; nlinarith
    have hFN : F ≤ N := by rw [hNdef]; nlinarith
    have hNe : F*L+F = N := by rw [hNdef]; ring
    have := IPR.addN (IPR.mulN (r := r) (IPR.var d4) (IPR.var d5) (cS _ (by omega))) (IPR.var d4)
      (cS _ (by omega))
    rwa [show F*L+F = N by rw [hNdef]; ring] at this
  refine IEnds.setI hn7 (by simp [Expr.cost]; omega) fun σ4 s7 sl4 sm4 => ?_
  refine IEnds.setI (IPR.const (n := 1) (by omega)) (by simp [Expr.cost]; omega) fun σ5 s8 sl5 sm5 => ?_
  have hmem5 : σ5.mem = μ := by rw [sm5, sm4, sm3, sm2, sm]
  have e3 : σ5.loc 3 = dg := by rw [sl5 3 (by omega), sl4 3 (by omega), sl3 3 (by omega), sl2 3 (by omega), sl 3 (by omega)]; simp [frame]
  have e6 : σ5.loc 6 = B := by rw [sl5 6 (by omega), sl4 6 (by omega)]; exact s6
  have e7 : σ5.loc 7 = N := by rw [sl5 7 (by omega)]; exact s7
  have e8 : σ5.loc 8 = 1 := by simpa using s8
  refine IEnds.thenI (40*N+20) (h2q3ns2_pow (σ := σ5) (r := r) hS e3 e6 e7 e8 hB1 hsp hBN')
    (by simp [Expr.cost]; omega) ?_
  rintro σ6 r6 ⟨hloc6, h8, hm6, hout6, hr6, hl6⟩
  have f2 : σ6.loc 2 = code := by
    rw [hloc6 2 (by omega) (by omega), sl5 2 (by omega), sl4 2 (by omega), sl3 2 (by omega),
      sl2 2 (by omega), sl 2 (by omega)]; simp [frame]
  refine IEnds.setI (IPR.var f2) (by simp [Expr.cost]; omega) fun σ7 s10 sl7 sm7 => ?_
  have g3 : σ7.loc 3 = dg := by rw [sl7 3 (by omega), hloc6 3 (by omega) (by omega)]; exact e3
  have g6 : σ7.loc 6 = B := by rw [sl7 6 (by omega), hloc6 6 (by omega) (by omega)]; exact e6
  have g7 : σ7.loc 7 = N := by rw [sl7 7 (by omega), hloc6 7 (by omega) (by omega)]; exact e7
  have hm7 : ∀ i < N, σ7.mem (dg+i) = ((B^i : ℕ) : ℤ) := fun i hi => by rw [sm7]; exact hm6 i hi
  have hkey : 40*B*N = 40*(B*N) := by ring
  refine ((h2q3ns2_out (σ := σ7) (r := r6) hS g3 g6 g7 s10 hB1 hsp hBN' hcode hBw hm7 hl6).mono
    (by simp [Expr.cost]; omega) ?_)
  rintro σ8 r8 ⟨hd, hout8, hr8, hl8⟩
  refine ⟨fun z hz => ?_, hr6.trans hr8, hl8, hd⟩
  rw [hout8 z hz, sm7, hout6 z hz, hmem5]

theorem h2q3ns2_seg_get {mem : ℕ → ℤ} {a : ℕ} {l : List ℤ} (h : Seg mem a l) (i : ℕ)
    (hi : i < l.length) : mem (a+i) = l[i] := h i hi

theorem h2q3ns2_spec (C : MixCert) (pr : ℕ) (P : Program)
    (hP : P[pr]? = some h2q3ns2Body) : H2Q3NCdigL C 200 pr P := by
  intro lim d x _ hp D hc F T G sel NC μ r g top τ code dg hGl hcode htop hsp hS hd hBN
  obtain ⟨L, nmax, unitTab, nTab, cat, polTab, hSeg, hIn, hLn, hNC, -⟩ := hGl
  obtain ⟨hL, hnm⟩ := hLn τ
  obtain ⟨-, hgt, hdense⟩ := hIn
  subst hL hnm
  rw [hNC] at hcode hBN
  have hmem : ∀ i, i < 3 → ((g+(i+1) : ℕ) : ℤ) ∈ r := fun i hi => by
    have := h2q3m6_span_mem hdense (i+1) (by omega)
    exact this
  obtain ⟨body, hbody, hE⟩ := h2q3ns2_run (addr := pr) (d := d) (τ := τ.val) (code := code)
    (dg := dg) (F := F) (L := (G.fam τ).L) (nmax := (G.fam τ).nmax) (μ := μ) (r := r) hP hS
    (by simpa using h2q3ns2_seg_get hSeg 1 (by simp)) (by simpa using h2q3ns2_seg_get hSeg 2 (by simp))
    (by simpa using h2q3ns2_seg_get hSeg 3 (by simp)) (hmem 0 (by omega)) (hmem 1 (by omega))
    (hmem 2 (by omega)) (by omega) hsp hcode hBN
  refine ⟨body, hbody, hE.mono le_rfl ?_⟩
  rintro σ' r' ⟨hout, hr, hl, hv⟩
  refine ⟨hout, hr, ⟨Nat.zero_le _, le_rfl, h2q3m6_span_of hl⟩, fun f e => ?_⟩
  have hi := h2q3_idx_lt f.isLt e.isLt
  have := hv (f.val*((G.fam τ).L+1)+e.val) hi
  rw [← Nat.add_assoc] at this
  rw [this]
  simp only [h2Q3ClsOf]

def h2q3ns2Part (C : MixCert) :
    H2Q3NSPart 1 (fun A _ => A.cdig) (fun _ _ => True) (H2Q3NCdigSpec C 200) where
  lib _ := [h2q3ns2Body]
  len := 1
  hlen _ := rfl
  ent := ![0]
  spec := by
    intro A P base hown hinst _
    have hA : A.cdig = base := by simpa using hown 0
    have hP : P[A.cdig]? = some h2q3ns2Body := by
      rw [hA]; simpa using hinst 0 (by simp)
    exact h2q3ns2_spec C A.cdig P hP

/-- (S2, S) -/
theorem h2q3nsel_s2_cdig_done : type_of% @h2q3nsel_s2_cdig :=
  fun C => ⟨200, ⟨h2q3ns2Part C⟩⟩

def h2q3ns2Leaf (C : MixCert) : H2Q3NLeaf (H2Q3NCdigL C 200) where
  lib := [h2q3ns2Body]
  ent := 0
  spec P base hI := by
    have hP : P[base+0]? = some h2q3ns2Body := by simpa using hI 0 (by simp)
    exact h2q3ns2_spec C (base+0) P hP

/-- (leaf, S) The class digits. -/
theorem h2q3nlib_cdig_done : type_of% @h2q3nlib_cdig :=
  fun C => ⟨200, ⟨h2q3ns2Leaf C⟩⟩

end

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2q3nsel_s2_cdig_done
#print axioms APSPResearch.Frontier.h2q3nlib_cdig_done

end

/-! ### merged from `FrontierH2_Q3_OwnersSelK3Scan` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S3 `qunit`: the scan of the partition row and the shell copy
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- One site `i = v 19`: `u := row[i]`; if `u = f` then `mem[qa+cnt] := qw[i]`, `cnt++`
(`2 f`, `3 qa`, `16` row base, `17` letters base, `18 cnt`, `21 u`). -/
def h2q3ns3Scan : Stmt :=
  .set 21 (M (v 16 +' v 19)) ;;
  .ite (v 21 =' v 2) (.store (v 3 +' v 18) (M (v 17 +' v 19)) ;; .set 18 (v 18 +' k 1)) .skip

/-- Shell copy `mem[qa+cnt+j] := mem[shb+j]` (`3 qa`, `18 cnt`, `20 shb`, counter `19`). -/
def h2q3ns3Copy : Stmt := .store ((v 3 +' v 18) +' v 19) (M (v 20 +' v 19))

/-- The unit sites among the first `t` sites. -/
def h2q3ns3Sites (μ : ℕ → ℤ) (rowb f t : ℕ) : List ℕ :=
  (List.range t).filter (fun i => decide (μ (rowb+i) = (f : ℤ)))

theorem h2q3ns3_sites_len (μ : ℕ → ℤ) (rowb f t : ℕ) :
    (h2q3ns3Sites μ rowb f t).length ≤ t := by
  unfold h2q3ns3Sites
  exact (List.length_filter_le _ _).trans (by simp)

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3ns3_scan {σ : State} {r : Set ℤ} {sites f qa rowb qwb : ℕ} (hS : Std lim)
    (l2 : σ.loc 2 = f) (l3 : σ.loc 3 = qa) (l9 : σ.loc 9 = sites) (l16 : σ.loc 16 = rowb)
    (l17 : σ.loc 17 = qwb) (l18 : σ.loc 18 = 0)
    (hrow : ∀ i < sites, rowb+i < lim.space ∧ ((rowb+i : ℕ) : ℤ) ∈ r)
    (hqw : ∀ i < sites, qwb+i < lim.space ∧ ((qwb+i : ℕ) : ℤ) ∈ r)
    (hdis1 : rowb+sites ≤ qa) (hdis2 : qwb+sites ≤ qa) (hsp : qa+sites ≤ lim.space) :
    IEnds lim P d (Stmt.for 19 (v 9) h2q3ns3Scan) σ r (60*sites+20) fun σ' r' =>
      (∀ x, x ≠ 18 → x ≠ 19 → x ≠ 21 → σ'.loc x = σ.loc x) ∧
      σ'.loc 18 = ((h2q3ns3Sites σ.mem rowb f sites).length : ℤ) ∧
      (∀ c < (h2q3ns3Sites σ.mem rowb f sites).length,
        σ'.mem (qa+c) = σ.mem (qwb+(h2q3ns3Sites σ.mem rowb f sites).getD c 0)) ∧
      (∀ z, (z < qa ∨ qa+(h2q3ns3Sites σ.mem rowb f sites).length ≤ z) → σ'.mem z = σ.mem z) ∧
      r ⊆ r' ∧ ∀ c < (h2q3ns3Sites σ.mem rowb f sites).length, ((qa+c : ℕ) : ℤ) ∈ r' := by
  have hw := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have hlen : ∀ t, (h2q3ns3Sites σ.mem rowb f t).length ≤ t := fun t => by
    unfold h2q3ns3Sites
    exact (List.length_filter_le _ _).trans (by simp)
  have hsucc : ∀ t, h2q3ns3Sites σ.mem rowb f (t+1) = h2q3ns3Sites σ.mem rowb f t ++
      (if σ.mem (rowb+t) = (f : ℤ) then [t] else []) := fun t => by
    unfold h2q3ns3Sites
    rw [List.range_succ, List.filter_append]
    congr 1
    by_cases h : σ.mem (rowb+t) = (f : ℤ) <;> simp [h]
  refine IEnds.for (fun j σ1 r1 => (∀ x, x ≠ 18 → x ≠ 19 → x ≠ 21 → σ1.loc x = σ.loc x) ∧
      σ1.loc 18 = ((h2q3ns3Sites σ.mem rowb f j).length : ℤ) ∧
      (∀ c < (h2q3ns3Sites σ.mem rowb f j).length,
        σ1.mem (qa+c) = σ.mem (qwb+(h2q3ns3Sites σ.mem rowb f j).getD c 0)) ∧
      (∀ z, (z < qa ∨ qa+(h2q3ns3Sites σ.mem rowb f j).length ≤ z) → σ1.mem z = σ.mem z) ∧
      r ⊆ r1 ∧ ∀ c < (h2q3ns3Sites σ.mem rowb f j).length, ((qa+c : ℕ) : ℤ) ∈ r1) sites 40 ?_ ?_ ?_ ?_
      (cS sites (by omega)) ?_
  · refine ⟨fun x h18 h19 h21 => by simp [Function.update_apply, h19], ?_, fun c hc => ?_,
      fun z _ => rfl, subset_rfl, fun c hc => ?_⟩
    · simp [Function.update_apply, h2q3ns3Sites, l18]
    · simp [h2q3ns3Sites] at hc
    · simp [h2q3ns3Sites] at hc
  · rintro j σ1 r1 hj hl19 ⟨hloc, h18, hm, hout, hr, hl⟩
    have a2 : σ1.loc 2 = f := by rw [hloc 2 (by omega) (by omega) (by omega)]; exact l2
    have a3 : σ1.loc 3 = qa := by rw [hloc 3 (by omega) (by omega) (by omega)]; exact l3
    have a16 : σ1.loc 16 = rowb := by rw [hloc 16 (by omega) (by omega) (by omega)]; exact l16
    have a17 : σ1.loc 17 = qwb := by rw [hloc 17 (by omega) (by omega) (by omega)]; exact l17
    obtain ⟨hr1, hr2⟩ := hrow j hj
    obtain ⟨hq1, hq2⟩ := hqw j hj
    have hnl := hlen j
    have mrow : σ1.mem (rowb+j) = σ.mem (rowb+j) := hout _ (Or.inl (by omega))
    have hld : IPR lim σ1 r1 (M (v 16 +' v 19)) (σ.mem (rowb+j)) :=
      IPR.load (IPR.addN (IPR.var a16) (IPR.var hl19) (cS _ (by omega))) hr1 mrow (hr hr2)
    unfold h2q3ns3Scan
    refine IEnds.setI hld (by simp [Expr.cost]) fun σ2 s21 sl sm => ?_
    have hm2 : σ2.mem = σ1.mem := sm
    have hcond : ICR lim σ2 r1 (v 21 =' v 2) (σ.mem (rowb+j) = (f : ℤ)) :=
      ICR.eq (IPR.var s21) (IPR.var (by rw [sl 2 (by omega)]; exact a2))
    refine IEnds.iteL hcond (fun ht => ?_) (fun ht => ?_) (by simp [Cond.cost, Expr.cost])
    · have b3 : σ2.loc 3 = qa := by rw [sl 3 (by omega)]; exact a3
      have b18 : σ2.loc 18 = ((h2q3ns3Sites σ.mem rowb f j).length : ℤ) := by
        rw [sl 18 (by omega)]; exact h18
      have b17 : σ2.loc 17 = qwb := by rw [sl 17 (by omega)]; exact a17
      have b19 : σ2.loc 19 = j := by rw [sl 19 (by omega)]; exact hl19
      have hqm : σ2.mem (qwb+j) = σ.mem (qwb+j) := by rw [hm2]; exact hout _ (Or.inl (by omega))
      have haddr : IPR lim σ2 r1 (v 3 +' v 18) ((qa+(h2q3ns3Sites σ.mem rowb f j).length : ℕ) : ℤ) :=
        IPR.addN (IPR.var b3) (IPR.var b18) (cS _ (by omega))
      have hval : IPR lim σ2 r1 (M (v 17 +' v 19)) (σ.mem (qwb+j)) :=
        IPR.load (IPR.addN (IPR.var b17) (IPR.var b19) (cS _ (by omega))) hq1 hqm (hr hq2)
      refine IEnds.storeI (b := qa+(h2q3ns3Sites σ.mem rowb f j).length) haddr hval (by omega)
        (by simp [Expr.cost]) fun σ3 sl3 sm3 sm3' => ?_
      have c18 : σ3.loc 18 = ((h2q3ns3Sites σ.mem rowb f j).length : ℤ) := by rw [sl3]; exact b18
      refine IEnds.setL (IPR.addN (IPR.var c18) (IPR.const (n := 1) (by omega)) (cS _ (by omega)))
        (by simp [Expr.cost]) fun σ4 s18 sl4 sm4 => ?_
      have e1 := hsucc j
      rw [if_pos ht] at e1
      refine ⟨by rw [sl4 19 (by omega), sl3, sl 19 (by omega)]; exact hl19, fun x h18x h19 h21 => ?_,
        ?_, fun c hc => ?_, fun z hz => ?_, hr.trans (Set.subset_insert _ _ |> fun h => h), fun c hc => ?_⟩
      · simp only [Function.update_apply, if_neg h19]
        rw [sl4 x h18x, sl3, sl x h21]; exact hloc x h18x h19 h21
      · rw [e1]; simp only [List.length_append, List.length_singleton]
        simpa using s18
      · rw [e1] at hc ⊢
        show σ4.mem (qa+c) = _
        have h4 : σ4.mem = σ3.mem := sm4
        have hl1 : (h2q3ns3Sites σ.mem rowb f j ++ [j]).length =
            (h2q3ns3Sites σ.mem rowb f j).length + 1 := by simp
        rw [hl1] at hc
        rw [h4]
        by_cases hcl : c < (h2q3ns3Sites σ.mem rowb f j).length
        · rw [sm3' _ (by omega), hm2, List.getD_append _ _ _ _ hcl]; exact hm c hcl
        · have hc' : c = (h2q3ns3Sites σ.mem rowb f j).length := by omega
          subst hc'
          rw [sm3]; simp
      · rw [e1] at hz
        show σ4.mem z = _
        have h4 : σ4.mem = σ3.mem := sm4
        have hl1 : (h2q3ns3Sites σ.mem rowb f j ++ [j]).length =
            (h2q3ns3Sites σ.mem rowb f j).length + 1 := by simp
        rw [hl1] at hz
        rw [h4, sm3' _ (by omega), hm2]; exact hout z (by omega)
      · rw [e1] at hc
        have hl1 : (h2q3ns3Sites σ.mem rowb f j ++ [j]).length =
            (h2q3ns3Sites σ.mem rowb f j).length + 1 := by simp
        rw [hl1] at hc
        by_cases hcl : c < (h2q3ns3Sites σ.mem rowb f j).length
        · exact Set.mem_insert_of_mem _ (hl c hcl)
        · have hc' : c = (h2q3ns3Sites σ.mem rowb f j).length := by omega
          subst hc'; exact Set.mem_insert _ _
    · have e1 := hsucc j
      rw [if_neg ht] at e1
      simp only [List.append_nil] at e1
      refine IEnds.skip ⟨(sl 19 (by omega)).trans hl19, fun x h18x h19 h21 => ?_,
        ?_, fun c hc => ?_, fun z hz => ?_, hr, fun c hc => ?_⟩
      · simp only [Function.update_apply, if_neg h19]
        rw [sl x h21]; exact hloc x h18x h19 h21
      · rw [e1]; simp only [Function.update_apply]; rw [if_neg (by omega), sl 18 (by omega)]; exact h18
      · rw [e1] at hc ⊢; show σ2.mem (qa+c) = _; rw [hm2]; exact hm c hc
      · rw [e1] at hz; show σ2.mem z = _; rw [hm2]; exact hout z hz
      · rw [e1] at hc; exact hl c hc
  · intro σ1 r1 hl19 ⟨hloc, h18, hm, hout, hr, hl⟩
    exact ⟨hloc, h18, hm, hout, hr, hl⟩
  · intro j σ1 r1 hj hl19 ⟨hloc, h18, hm, hout, hr, hl⟩
    exact ⟨trivial, by simpa [Expr.val] using (hloc 9 (by omega) (by omega) (by omega)).trans l9, trivial⟩
  · simp [Expr.cost]; nlinarith

theorem h2q3ns3_copy {σ : State} {r : Set ℤ} {n qa shb : ℕ} (hS : Std lim)
    (l3 : σ.loc 3 = qa) (l18 : σ.loc 18 = n) (l20 : σ.loc 20 = shb)
    (hsh : ∀ j < n, shb+j < lim.space ∧ ((shb+j : ℕ) : ℤ) ∈ r)
    (hdis : shb+n ≤ qa) (hsp : qa+n+n ≤ lim.space) :
    IEnds lim P d (Stmt.for 19 (v 18) h2q3ns3Copy) σ r (40*n+20) fun σ' r' =>
      (∀ x, x ≠ 19 → σ'.loc x = σ.loc x) ∧
      (∀ j < n, σ'.mem (qa+n+j) = σ.mem (shb+j)) ∧
      (∀ z, (z < qa+n ∨ qa+n+n ≤ z) → σ'.mem z = σ.mem z) ∧
      r ⊆ r' ∧ ∀ j < n, ((qa+n+j : ℕ) : ℤ) ∈ r' := by
  have hw := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  refine IEnds.for (fun j σ1 r1 => (∀ x, x ≠ 19 → σ1.loc x = σ.loc x) ∧
      (∀ i < j, σ1.mem (qa+n+i) = σ.mem (shb+i)) ∧
      (∀ z, (z < qa+n ∨ qa+n+j ≤ z) → σ1.mem z = σ.mem z) ∧
      r ⊆ r1 ∧ ∀ i < j, ((qa+n+i : ℕ) : ℤ) ∈ r1) n 30 ?_ ?_ ?_ ?_
      (by rw [← l18]; exact cS n (by omega) |> fun h => by simpa [l18] using h) ?_
  · exact ⟨fun x h19 => by simp [Function.update_apply, h19], fun i hi => by omega, fun z _ => rfl,
      subset_rfl, fun i hi => by omega⟩
  · rintro j σ1 r1 hj hl19 ⟨hloc, hm, hout, hr, hl⟩
    have a3 : σ1.loc 3 = qa := by rw [hloc 3 (by omega)]; exact l3
    have a18 : σ1.loc 18 = n := by rw [hloc 18 (by omega)]; exact l18
    have a20 : σ1.loc 20 = shb := by rw [hloc 20 (by omega)]; exact l20
    obtain ⟨hs1, hs2⟩ := hsh j hj
    have msh : σ1.mem (shb+j) = σ.mem (shb+j) := hout _ (Or.inl (by omega))
    have haddr : IPR lim σ1 r1 ((v 3 +' v 18) +' v 19) ((qa+n+j : ℕ) : ℤ) :=
      IPR.addN (IPR.addN (IPR.var a3) (IPR.var a18) (cS _ (by omega))) (IPR.var hl19) (cS _ (by omega))
    have hval : IPR lim σ1 r1 (M (v 20 +' v 19)) (σ.mem (shb+j)) :=
      IPR.load (IPR.addN (IPR.var a20) (IPR.var hl19) (cS _ (by omega))) hs1 msh (hr hs2)
    unfold h2q3ns3Copy
    refine IEnds.storeL (b := qa+n+j) haddr hval (by omega) (by simp [Expr.cost])
      fun σ2 sl sm sm' => ?_
    refine ⟨by rw [sl]; exact hl19, fun x h19 => ?_, fun i hi => ?_, fun z hz => ?_,
      hr.trans (Set.subset_insert _ _), fun i hi => ?_⟩
    · simp only [Function.update_apply, if_neg h19]; rw [sl]; exact hloc x h19
    · show σ2.mem (qa+n+i) = _
      by_cases hij : i = j
      · subst hij; exact sm
      · rw [sm' _ (by omega)]; exact hm i (by omega)
    · show σ2.mem z = _
      rw [sm' z (by omega)]; exact hout z (by omega)
    · by_cases hij : i = j
      · subst hij; exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (hl i (by omega))
  · intro σ1 r1 hl19 ⟨hloc, hm, hout, hr, hl⟩
    exact ⟨hloc, hm, fun z hz => hout z hz, hr, hl⟩
  · intro j σ1 r1 hj hl19 ⟨hloc, hm, hout, hr, hl⟩
    exact ⟨trivial, by simpa [Expr.val] using (hloc 18 (by omega)).trans l18, trivial⟩
  · simp [Expr.cost]; nlinarith

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersSelK3Tail` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S3 `qunit`: the scan and the copy after the loads
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5
  APSP.PriceCertificate

noncomputable section

/-- The tail of the body. -/
def h2q3ns3Tail : Stmt :=
  Stmt.for 19 (v 9) h2q3ns3Scan ;;
  .set 20 (v 6 +' (((v 1 *' v 13) *' v 14) +' (v 2 *' v 13))) ;;
  Stmt.for 19 (v 18) h2q3ns3Copy

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 2000000 in
theorem h2q3ns3_tail {σ : State} {r : Set ℤ} {z f qa sh sites qwTab partTab nmax F τ : ℕ}
    (hS : Std lim)
    (f1 : σ.loc 1 = z) (f2 : σ.loc 2 = f) (f3 : σ.loc 3 = qa) (f6 : σ.loc 6 = sh)
    (f9 : σ.loc 9 = sites) (f13 : σ.loc 13 = nmax) (f14 : σ.loc 14 = F)
    (f16 : σ.loc 16 = ((partTab+τ*sites : ℕ) : ℤ)) (f17 : σ.loc 17 = ((qwTab+z*sites : ℕ) : ℤ))
    (f18 : σ.loc 18 = ((0 : ℕ) : ℤ))
    (hsp : qa+2*sites ≤ lim.space)
    (hrow : ∀ i < sites, partTab+τ*sites+i < lim.space ∧ ((partTab+τ*sites+i : ℕ) : ℤ) ∈ r)
    (hqw : ∀ i < sites, qwTab+z*sites+i < lim.space ∧ ((qwTab+z*sites+i : ℕ) : ℤ) ∈ r)
    (hdis1 : partTab+τ*sites+sites ≤ qa) (hdis2 : qwTab+z*sites+sites ≤ qa)
    (hsh : ∀ j < (h2q3ns3Sites σ.mem (partTab+τ*sites) f sites).length,
      sh+(z*F+f)*nmax+j < lim.space ∧ ((sh+(z*F+f)*nmax+j : ℕ) : ℤ) ∈ r)
    (hdis3 : sh+(z*F+f)*nmax+(h2q3ns3Sites σ.mem (partTab+τ*sites) f sites).length ≤ qa)
    (hbig : z*nmax ≤ lim.space ∧ z*nmax*F ≤ lim.space ∧ f*nmax ≤ lim.space ∧
      sh+(z*nmax*F+f*nmax) ≤ lim.space) :
    IEnds lim P d h2q3ns3Tail σ r (100*sites+100) fun σ' r' =>
      (∀ y, (y < qa ∨ qa+2*sites ≤ y) → σ'.mem y = σ.mem y) ∧ r ⊆ r' ∧
        (∀ c < (h2q3ns3Sites σ.mem (partTab+τ*sites) f sites).length,
          σ'.mem (qa+c) = σ.mem (qwTab+z*sites+(h2q3ns3Sites σ.mem (partTab+τ*sites) f sites).getD c 0)) ∧
        (∀ j < (h2q3ns3Sites σ.mem (partTab+τ*sites) f sites).length,
          σ'.mem (qa+(h2q3ns3Sites σ.mem (partTab+τ*sites) f sites).length+j) =
            σ.mem (sh+(z*F+f)*nmax+j)) ∧
        ∀ c < 2*(h2q3ns3Sites σ.mem (partTab+τ*sites) f sites).length, ((qa+c : ℕ) : ℤ) ∈ r' := by
  have hw := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have hlen := h2q3ns3_sites_len σ.mem (partTab+τ*sites) f sites
  unfold h2q3ns3Tail
  have e18 : σ.loc 18 = 0 := by simpa using f18
  refine IEnds.thenI (60*sites+20) (h2q3ns3_scan (σ := σ) (r := r) hS f2 f3 f9 f16
    f17 e18 hrow hqw hdis1 hdis2 (by omega)) (by omega) ?_
  rintro σ16 r16 ⟨hl16, hlen16, hmem16, hout16, hr16, hrm16⟩
  have g6 : σ16.loc 6 = sh := by rw [hl16 6 (by omega) (by omega) (by omega)]; exact f6
  have g1 : σ16.loc 1 = z := by rw [hl16 1 (by omega) (by omega) (by omega)]; exact f1
  have g2 : σ16.loc 2 = f := by rw [hl16 2 (by omega) (by omega) (by omega)]; exact f2
  have g3 : σ16.loc 3 = qa := by rw [hl16 3 (by omega) (by omega) (by omega)]; exact f3
  have g13 : σ16.loc 13 = nmax := by rw [hl16 13 (by omega) (by omega) (by omega)]; exact f13
  have g14 : σ16.loc 14 = F := by rw [hl16 14 (by omega) (by omega) (by omega)]; exact f14
  obtain ⟨hb1, hb2, hb3, hb4⟩ := hbig
  have hshb : IPR lim σ16 r16 (v 6 +' (((v 1 *' v 13) *' v 14) +' (v 2 *' v 13)))
      ((sh+(z*F+f)*nmax : ℕ) : ℤ) := by
    have := IPR.addN (r := r16) (IPR.var g6) (IPR.addN (IPR.mulN (IPR.mulN (IPR.var g1) (IPR.var g13)
      (cS _ hb1)) (IPR.var g14) (cS _ hb2)) (IPR.mulN (IPR.var g2) (IPR.var g13) (cS _ hb3))
      (cS _ (by omega))) (cS _ hb4)
    refine this.eq ?_
    push_cast; ring
  refine IEnds.setI hshb (by simp [Expr.cost]; omega) fun σ17 s17 sl17 sm17 => ?_
  have h18 : σ17.loc 18 = ((h2q3ns3Sites σ.mem (partTab+τ*sites) f sites).length : ℕ) := by
    rw [sl17 18 (by omega)]; exact hlen16
  have h3 : σ17.loc 3 = qa := by rw [sl17 3 (by omega)]; exact g3
  have hcp := h2q3ns3_copy (P := P) (d := d) (σ := σ17) (r := r16)
    (n := (h2q3ns3Sites σ.mem (partTab+τ*sites) f sites).length)
    (qa := qa) (shb := sh+(z*F+f)*nmax) hS h3 h18 s17
    (fun j hj => by
      obtain ⟨h1, h2⟩ := hsh j hj
      exact ⟨h1, hr16 h2⟩) (by omega) (by omega)
  refine hcp.mono (by simp [Expr.cost]; omega) ?_
  rintro σ18 r18 ⟨-, hcm, hco, hcr, hcl⟩
  have hm17 : σ17.mem = σ16.mem := sm17
  rw [hm17] at hcm hco
  refine ⟨fun y hy => ?_, hr16.trans hcr, fun c hc => ?_, fun j hj => ?_, fun c hc => ?_⟩
  · rw [hco y (by omega)]; exact hout16 y (by omega)
  · rw [hco _ (by omega)]; exact hmem16 c hc
  · rw [hcm j hj]; exact hout16 _ (by omega)
  · by_cases hcn : c < (h2q3ns3Sites σ.mem (partTab+τ*sites) f sites).length
    · exact hcr (hrm16 c hcn)
    · have := hcl (c - (h2q3ns3Sites σ.mem (partTab+τ*sites) f sites).length) (by omega)
      rwa [show qa+(h2q3ns3Sites σ.mem (partTab+τ*sites) f sites).length+(c-(h2q3ns3Sites σ.mem (partTab+τ*sites) f sites).length) = qa+c by omega] at this

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersSelK3Run` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S3 `qunit`: the run on abstract loaded data
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5
  APSP.PriceCertificate

noncomputable section

/-- The body (registers: `4 r₀`, `5 rd`, `6 sh`, `7 dsc`, `8 geo`, `9 sites`, `10 qwTab`,
`11 partTab`, `12 pickTab`, `13 nmax`, `14 F`, `15 τ`, `16` row base, `17` letter row base,
`18 cnt`, `20` shell row base). -/
def h2q3ns3Leaf : Stmt :=
  .set 4 (v 0) ;; .set 5 (M (v 4 +' k 1)) ;; .set 6 (M (v 4 +' k 3)) ;;
  .set 7 (M (v 5 +' k 2)) ;; .set 8 (M (v 5 +' k 3)) ;; .set 9 (M (v 7)) ;;
  .set 10 (M (v 7 +' k 7)) ;; .set 11 (M (v 8 +' k 4)) ;; .set 12 (M (v 8 +' k 5)) ;;
  .set 13 (M (v 8 +' k 3)) ;; .set 14 (M (v 8)) ;; .set 15 (M (v 12 +' v 1)) ;;
  .set 16 (v 11 +' (v 15 *' v 9)) ;; .set 17 (v 10 +' (v 1 *' v 9)) ;; .set 18 (k 0) ;;
  h2q3ns3Tail

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option hygiene false in
local macro "ns3Omega" : tactic =>
  `(tactic| first
    | (clear * - hq2 hq3 hq4 hq5 hq6 hlen hX hsp hdis1 hdis2 hdis3 hbig hXge hw hsw; omega)
    | omega)

set_option maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
theorem h2q3ns3_runE {z f qa r0 rd sh dsc geo sites qwTab partTab pickTab nmax F τ : ℕ}
    {μ : ℕ → ℤ} {r : Set ℤ} (hS : Std lim)
    (m_r0a : μ (r0+1) = rd) (m_r0b : μ (r0+3) = sh)
    (m_rda : μ (rd+2) = dsc) (m_rdb : μ (rd+3) = geo) (m_dsc : μ dsc = sites)
    (m_qw : μ (dsc+7) = qwTab) (m_pt : μ (geo+4) = partTab) (m_pk : μ (geo+5) = pickTab)
    (m_nm : μ (geo+3) = nmax) (m_F : μ geo = F) (m_tau : μ (pickTab+z) = τ)
    (l_r0a : ((r0+1 : ℕ) : ℤ) ∈ r) (l_r0b : ((r0+3 : ℕ) : ℤ) ∈ r)
    (l_rda : ((rd+2 : ℕ) : ℤ) ∈ r) (l_rdb : ((rd+3 : ℕ) : ℤ) ∈ r) (l_dsc : (dsc : ℤ) ∈ r)
    (l_qw : ((dsc+7 : ℕ) : ℤ) ∈ r) (l_pt : ((geo+4 : ℕ) : ℤ) ∈ r) (l_pk : ((geo+5 : ℕ) : ℤ) ∈ r)
    (l_nm : ((geo+3 : ℕ) : ℤ) ∈ r) (l_F : (geo : ℤ) ∈ r) (l_tau : ((pickTab+z : ℕ) : ℤ) ∈ r)
    (hlow : r0+3 < qa ∧ rd+3 < qa ∧ dsc+7 < qa ∧ geo+5 < qa ∧ pickTab+z < qa)
    (hsp : qa+2*sites ≤ lim.space)
    (hrow : ∀ i < sites, partTab+τ*sites+i < lim.space ∧ ((partTab+τ*sites+i : ℕ) : ℤ) ∈ r)
    (hqw : ∀ i < sites, qwTab+z*sites+i < lim.space ∧ ((qwTab+z*sites+i : ℕ) : ℤ) ∈ r)
    (hdis1 : partTab+τ*sites+sites ≤ qa) (hdis2 : qwTab+z*sites+sites ≤ qa)
    (hsh : ∀ j < (h2q3ns3Sites μ (partTab+τ*sites) f sites).length,
      sh+(z*F+f)*nmax+j < lim.space ∧ ((sh+(z*F+f)*nmax+j : ℕ) : ℤ) ∈ r)
    (hdis3 : sh+(z*F+f)*nmax+(h2q3ns3Sites μ (partTab+τ*sites) f sites).length ≤ qa)
    (hbig : z*nmax ≤ lim.space ∧ z*nmax*F ≤ lim.space ∧ f*nmax ≤ lim.space ∧
      sh+(z*nmax*F+f*nmax) ≤ lim.space) :
    IEnds lim P d h2q3ns3Leaf ⟨frame [(r0 : ℤ),(z : ℤ),(f : ℤ),(qa : ℤ)], μ⟩ r
      (250*((sites+1)*(nmax+2)))
      (fun σ' r' => (∀ y, (y < qa ∨ qa+2*sites ≤ y) → σ'.mem y = μ y) ∧ r ⊆ r' ∧
        (∀ c < (h2q3ns3Sites μ (partTab+τ*sites) f sites).length,
          σ'.mem (qa+c) = μ (qwTab+z*sites+(h2q3ns3Sites μ (partTab+τ*sites) f sites).getD c 0)) ∧
        (∀ j < (h2q3ns3Sites μ (partTab+τ*sites) f sites).length,
          σ'.mem (qa+(h2q3ns3Sites μ (partTab+τ*sites) f sites).length+j) =
            μ (sh+(z*F+f)*nmax+j)) ∧
        ∀ c < 2*(h2q3ns3Sites μ (partTab+τ*sites) f sites).length, ((qa+c : ℕ) : ℤ) ∈ r') := by
  have hw := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  obtain ⟨hq2, hq3, hq4, hq5, hq6⟩ := hlow
  have hlen := h2q3ns3_sites_len μ (partTab+τ*sites) f sites
  obtain ⟨X, hX⟩ : ∃ X, X = (sites+1)*(nmax+2) := ⟨_, rfl⟩
  rw [← hX]
  have hXge : 100*sites+300 ≤ 250*X := by rw [hX]; nlinarith
  unfold h2q3ns3Leaf
  have f0_0 : (⟨frame [(r0 : ℤ),(z : ℤ),(f : ℤ),(qa : ℤ)], μ⟩ : State).loc 0 = r0 := by simp [frame]
  have f0_1 : (⟨frame [(r0 : ℤ),(z : ℤ),(f : ℤ),(qa : ℤ)], μ⟩ : State).loc 1 = z := by simp [frame]
  have f0_2 : (⟨frame [(r0 : ℤ),(z : ℤ),(f : ℤ),(qa : ℤ)], μ⟩ : State).loc 2 = f := by simp [frame]
  have f0_3 : (⟨frame [(r0 : ℤ),(z : ℤ),(f : ℤ),(qa : ℤ)], μ⟩ : State).loc 3 = qa := by simp [frame]
  have m0 : (⟨frame [(r0 : ℤ),(z : ℤ),(f : ℤ),(qa : ℤ)], μ⟩ : State).mem = μ := rfl
  refine IEnds.setI (IPR.var f0_0) (by simp [Expr.cost]; ns3Omega) fun σ1 s1 sl1 sm1 => ?_
  have m1 : σ1.mem = μ := sm1.trans m0
  have f1_0 : σ1.loc 0 = r0 := by rw [sl1 0 (by ns3Omega)]; exact f0_0
  have f1_1 : σ1.loc 1 = z := by rw [sl1 1 (by ns3Omega)]; exact f0_1
  have f1_2 : σ1.loc 2 = f := by rw [sl1 2 (by ns3Omega)]; exact f0_2
  have f1_3 : σ1.loc 3 = qa := by rw [sl1 3 (by ns3Omega)]; exact f0_3
  have f1_4 : σ1.loc 4 = r0 := s1
  clear s1 sl1 sm1 m0
  try clear f0_0 f0_1 f0_2 f0_3 f0_4 f0_5 f0_6 f0_7 f0_8 f0_9 f0_10 f0_11 f0_12 f0_13 f0_14 f0_15 f0_16 f0_17 f0_18
  refine IEnds.setI (IPR.load (w := ((rd : ℕ) : ℤ)) (IPR.addN (IPR.var f1_4) (IPR.const (n := 1) (by ns3Omega)) (cS _ (by ns3Omega))) (by ns3Omega) (by rw [m1]; exact m_r0a) l_r0a) (by simp [Expr.cost]; ns3Omega) fun σ2 s2 sl2 sm2 => ?_
  have m2 : σ2.mem = μ := sm2.trans m1
  have f2_0 : σ2.loc 0 = r0 := by rw [sl2 0 (by ns3Omega)]; exact f1_0
  have f2_1 : σ2.loc 1 = z := by rw [sl2 1 (by ns3Omega)]; exact f1_1
  have f2_2 : σ2.loc 2 = f := by rw [sl2 2 (by ns3Omega)]; exact f1_2
  have f2_3 : σ2.loc 3 = qa := by rw [sl2 3 (by ns3Omega)]; exact f1_3
  have f2_4 : σ2.loc 4 = r0 := by rw [sl2 4 (by ns3Omega)]; exact f1_4
  have f2_5 : σ2.loc 5 = rd := s2
  clear s2 sl2 sm2 m1
  try clear f1_0 f1_1 f1_2 f1_3 f1_4 f1_5 f1_6 f1_7 f1_8 f1_9 f1_10 f1_11 f1_12 f1_13 f1_14 f1_15 f1_16 f1_17 f1_18
  refine IEnds.setI (IPR.load (w := ((sh : ℕ) : ℤ)) (IPR.addN (IPR.var f2_4) (IPR.const (n := 3) (by ns3Omega)) (cS _ (by ns3Omega))) (by ns3Omega) (by rw [m2]; exact m_r0b) l_r0b) (by simp [Expr.cost]; ns3Omega) fun σ3 s3 sl3 sm3 => ?_
  have m3 : σ3.mem = μ := sm3.trans m2
  have f3_0 : σ3.loc 0 = r0 := by rw [sl3 0 (by ns3Omega)]; exact f2_0
  have f3_1 : σ3.loc 1 = z := by rw [sl3 1 (by ns3Omega)]; exact f2_1
  have f3_2 : σ3.loc 2 = f := by rw [sl3 2 (by ns3Omega)]; exact f2_2
  have f3_3 : σ3.loc 3 = qa := by rw [sl3 3 (by ns3Omega)]; exact f2_3
  have f3_4 : σ3.loc 4 = r0 := by rw [sl3 4 (by ns3Omega)]; exact f2_4
  have f3_5 : σ3.loc 5 = rd := by rw [sl3 5 (by ns3Omega)]; exact f2_5
  have f3_6 : σ3.loc 6 = sh := s3
  clear s3 sl3 sm3 m2
  try clear f2_0 f2_1 f2_2 f2_3 f2_4 f2_5 f2_6 f2_7 f2_8 f2_9 f2_10 f2_11 f2_12 f2_13 f2_14 f2_15 f2_16 f2_17 f2_18
  refine IEnds.setI (IPR.load (w := ((dsc : ℕ) : ℤ)) (IPR.addN (IPR.var f3_5) (IPR.const (n := 2) (by ns3Omega)) (cS _ (by ns3Omega))) (by ns3Omega) (by rw [m3]; exact m_rda) l_rda) (by simp [Expr.cost]; ns3Omega) fun σ4 s4 sl4 sm4 => ?_
  have m4 : σ4.mem = μ := sm4.trans m3
  have f4_0 : σ4.loc 0 = r0 := by rw [sl4 0 (by ns3Omega)]; exact f3_0
  have f4_1 : σ4.loc 1 = z := by rw [sl4 1 (by ns3Omega)]; exact f3_1
  have f4_2 : σ4.loc 2 = f := by rw [sl4 2 (by ns3Omega)]; exact f3_2
  have f4_3 : σ4.loc 3 = qa := by rw [sl4 3 (by ns3Omega)]; exact f3_3
  have f4_4 : σ4.loc 4 = r0 := by rw [sl4 4 (by ns3Omega)]; exact f3_4
  have f4_5 : σ4.loc 5 = rd := by rw [sl4 5 (by ns3Omega)]; exact f3_5
  have f4_6 : σ4.loc 6 = sh := by rw [sl4 6 (by ns3Omega)]; exact f3_6
  have f4_7 : σ4.loc 7 = dsc := s4
  clear s4 sl4 sm4 m3
  try clear f3_0 f3_1 f3_2 f3_3 f3_4 f3_5 f3_6 f3_7 f3_8 f3_9 f3_10 f3_11 f3_12 f3_13 f3_14 f3_15 f3_16 f3_17 f3_18
  refine IEnds.setI (IPR.load (w := ((geo : ℕ) : ℤ)) (IPR.addN (IPR.var f4_5) (IPR.const (n := 3) (by ns3Omega)) (cS _ (by ns3Omega))) (by ns3Omega) (by rw [m4]; exact m_rdb) l_rdb) (by simp [Expr.cost]; ns3Omega) fun σ5 s5 sl5 sm5 => ?_
  have m5 : σ5.mem = μ := sm5.trans m4
  have f5_0 : σ5.loc 0 = r0 := by rw [sl5 0 (by ns3Omega)]; exact f4_0
  have f5_1 : σ5.loc 1 = z := by rw [sl5 1 (by ns3Omega)]; exact f4_1
  have f5_2 : σ5.loc 2 = f := by rw [sl5 2 (by ns3Omega)]; exact f4_2
  have f5_3 : σ5.loc 3 = qa := by rw [sl5 3 (by ns3Omega)]; exact f4_3
  have f5_4 : σ5.loc 4 = r0 := by rw [sl5 4 (by ns3Omega)]; exact f4_4
  have f5_5 : σ5.loc 5 = rd := by rw [sl5 5 (by ns3Omega)]; exact f4_5
  have f5_6 : σ5.loc 6 = sh := by rw [sl5 6 (by ns3Omega)]; exact f4_6
  have f5_7 : σ5.loc 7 = dsc := by rw [sl5 7 (by ns3Omega)]; exact f4_7
  have f5_8 : σ5.loc 8 = geo := s5
  clear s5 sl5 sm5 m4
  try clear f4_0 f4_1 f4_2 f4_3 f4_4 f4_5 f4_6 f4_7 f4_8 f4_9 f4_10 f4_11 f4_12 f4_13 f4_14 f4_15 f4_16 f4_17 f4_18
  refine IEnds.setI (IPR.load (w := ((sites : ℕ) : ℤ)) (IPR.var f5_7) (by ns3Omega) (by rw [m5]; exact m_dsc) l_dsc) (by simp [Expr.cost]; ns3Omega) fun σ6 s6 sl6 sm6 => ?_
  have m6 : σ6.mem = μ := sm6.trans m5
  have f6_0 : σ6.loc 0 = r0 := by rw [sl6 0 (by ns3Omega)]; exact f5_0
  have f6_1 : σ6.loc 1 = z := by rw [sl6 1 (by ns3Omega)]; exact f5_1
  have f6_2 : σ6.loc 2 = f := by rw [sl6 2 (by ns3Omega)]; exact f5_2
  have f6_3 : σ6.loc 3 = qa := by rw [sl6 3 (by ns3Omega)]; exact f5_3
  have f6_4 : σ6.loc 4 = r0 := by rw [sl6 4 (by ns3Omega)]; exact f5_4
  have f6_5 : σ6.loc 5 = rd := by rw [sl6 5 (by ns3Omega)]; exact f5_5
  have f6_6 : σ6.loc 6 = sh := by rw [sl6 6 (by ns3Omega)]; exact f5_6
  have f6_7 : σ6.loc 7 = dsc := by rw [sl6 7 (by ns3Omega)]; exact f5_7
  have f6_8 : σ6.loc 8 = geo := by rw [sl6 8 (by ns3Omega)]; exact f5_8
  have f6_9 : σ6.loc 9 = sites := s6
  clear s6 sl6 sm6 m5
  try clear f5_0 f5_1 f5_2 f5_3 f5_4 f5_5 f5_6 f5_7 f5_8 f5_9 f5_10 f5_11 f5_12 f5_13 f5_14 f5_15 f5_16 f5_17 f5_18
  refine IEnds.setI (IPR.load (w := ((qwTab : ℕ) : ℤ)) (IPR.addN (IPR.var f6_7) (IPR.const (n := 7) (by ns3Omega)) (cS _ (by ns3Omega))) (by ns3Omega) (by rw [m6]; exact m_qw) l_qw) (by simp [Expr.cost]; ns3Omega) fun σ7 s7 sl7 sm7 => ?_
  have m7 : σ7.mem = μ := sm7.trans m6
  have f7_0 : σ7.loc 0 = r0 := by rw [sl7 0 (by ns3Omega)]; exact f6_0
  have f7_1 : σ7.loc 1 = z := by rw [sl7 1 (by ns3Omega)]; exact f6_1
  have f7_2 : σ7.loc 2 = f := by rw [sl7 2 (by ns3Omega)]; exact f6_2
  have f7_3 : σ7.loc 3 = qa := by rw [sl7 3 (by ns3Omega)]; exact f6_3
  have f7_4 : σ7.loc 4 = r0 := by rw [sl7 4 (by ns3Omega)]; exact f6_4
  have f7_5 : σ7.loc 5 = rd := by rw [sl7 5 (by ns3Omega)]; exact f6_5
  have f7_6 : σ7.loc 6 = sh := by rw [sl7 6 (by ns3Omega)]; exact f6_6
  have f7_7 : σ7.loc 7 = dsc := by rw [sl7 7 (by ns3Omega)]; exact f6_7
  have f7_8 : σ7.loc 8 = geo := by rw [sl7 8 (by ns3Omega)]; exact f6_8
  have f7_9 : σ7.loc 9 = sites := by rw [sl7 9 (by ns3Omega)]; exact f6_9
  have f7_10 : σ7.loc 10 = qwTab := s7
  clear s7 sl7 sm7 m6
  try clear f6_0 f6_1 f6_2 f6_3 f6_4 f6_5 f6_6 f6_7 f6_8 f6_9 f6_10 f6_11 f6_12 f6_13 f6_14 f6_15 f6_16 f6_17 f6_18
  refine IEnds.setI (IPR.load (w := ((partTab : ℕ) : ℤ)) (IPR.addN (IPR.var f7_8) (IPR.const (n := 4) (by ns3Omega)) (cS _ (by ns3Omega))) (by ns3Omega) (by rw [m7]; exact m_pt) l_pt) (by simp [Expr.cost]; ns3Omega) fun σ8 s8 sl8 sm8 => ?_
  have m8 : σ8.mem = μ := sm8.trans m7
  have f8_0 : σ8.loc 0 = r0 := by rw [sl8 0 (by ns3Omega)]; exact f7_0
  have f8_1 : σ8.loc 1 = z := by rw [sl8 1 (by ns3Omega)]; exact f7_1
  have f8_2 : σ8.loc 2 = f := by rw [sl8 2 (by ns3Omega)]; exact f7_2
  have f8_3 : σ8.loc 3 = qa := by rw [sl8 3 (by ns3Omega)]; exact f7_3
  have f8_4 : σ8.loc 4 = r0 := by rw [sl8 4 (by ns3Omega)]; exact f7_4
  have f8_5 : σ8.loc 5 = rd := by rw [sl8 5 (by ns3Omega)]; exact f7_5
  have f8_6 : σ8.loc 6 = sh := by rw [sl8 6 (by ns3Omega)]; exact f7_6
  have f8_7 : σ8.loc 7 = dsc := by rw [sl8 7 (by ns3Omega)]; exact f7_7
  have f8_8 : σ8.loc 8 = geo := by rw [sl8 8 (by ns3Omega)]; exact f7_8
  have f8_9 : σ8.loc 9 = sites := by rw [sl8 9 (by ns3Omega)]; exact f7_9
  have f8_10 : σ8.loc 10 = qwTab := by rw [sl8 10 (by ns3Omega)]; exact f7_10
  have f8_11 : σ8.loc 11 = partTab := s8
  clear s8 sl8 sm8 m7
  try clear f7_0 f7_1 f7_2 f7_3 f7_4 f7_5 f7_6 f7_7 f7_8 f7_9 f7_10 f7_11 f7_12 f7_13 f7_14 f7_15 f7_16 f7_17 f7_18
  refine IEnds.setI (IPR.load (w := ((pickTab : ℕ) : ℤ)) (IPR.addN (IPR.var f8_8) (IPR.const (n := 5) (by ns3Omega)) (cS _ (by ns3Omega))) (by ns3Omega) (by rw [m8]; exact m_pk) l_pk) (by simp [Expr.cost]; ns3Omega) fun σ9 s9 sl9 sm9 => ?_
  have m9 : σ9.mem = μ := sm9.trans m8
  have f9_0 : σ9.loc 0 = r0 := by rw [sl9 0 (by ns3Omega)]; exact f8_0
  have f9_1 : σ9.loc 1 = z := by rw [sl9 1 (by ns3Omega)]; exact f8_1
  have f9_2 : σ9.loc 2 = f := by rw [sl9 2 (by ns3Omega)]; exact f8_2
  have f9_3 : σ9.loc 3 = qa := by rw [sl9 3 (by ns3Omega)]; exact f8_3
  have f9_4 : σ9.loc 4 = r0 := by rw [sl9 4 (by ns3Omega)]; exact f8_4
  have f9_5 : σ9.loc 5 = rd := by rw [sl9 5 (by ns3Omega)]; exact f8_5
  have f9_6 : σ9.loc 6 = sh := by rw [sl9 6 (by ns3Omega)]; exact f8_6
  have f9_7 : σ9.loc 7 = dsc := by rw [sl9 7 (by ns3Omega)]; exact f8_7
  have f9_8 : σ9.loc 8 = geo := by rw [sl9 8 (by ns3Omega)]; exact f8_8
  have f9_9 : σ9.loc 9 = sites := by rw [sl9 9 (by ns3Omega)]; exact f8_9
  have f9_10 : σ9.loc 10 = qwTab := by rw [sl9 10 (by ns3Omega)]; exact f8_10
  have f9_11 : σ9.loc 11 = partTab := by rw [sl9 11 (by ns3Omega)]; exact f8_11
  have f9_12 : σ9.loc 12 = pickTab := s9
  clear s9 sl9 sm9 m8
  try clear f8_0 f8_1 f8_2 f8_3 f8_4 f8_5 f8_6 f8_7 f8_8 f8_9 f8_10 f8_11 f8_12 f8_13 f8_14 f8_15 f8_16 f8_17 f8_18
  refine IEnds.setI (IPR.load (w := ((nmax : ℕ) : ℤ)) (IPR.addN (IPR.var f9_8) (IPR.const (n := 3) (by ns3Omega)) (cS _ (by ns3Omega))) (by ns3Omega) (by rw [m9]; exact m_nm) l_nm) (by simp [Expr.cost]; ns3Omega) fun σ10 s10 sl10 sm10 => ?_
  have m10 : σ10.mem = μ := sm10.trans m9
  have f10_0 : σ10.loc 0 = r0 := by rw [sl10 0 (by ns3Omega)]; exact f9_0
  have f10_1 : σ10.loc 1 = z := by rw [sl10 1 (by ns3Omega)]; exact f9_1
  have f10_2 : σ10.loc 2 = f := by rw [sl10 2 (by ns3Omega)]; exact f9_2
  have f10_3 : σ10.loc 3 = qa := by rw [sl10 3 (by ns3Omega)]; exact f9_3
  have f10_4 : σ10.loc 4 = r0 := by rw [sl10 4 (by ns3Omega)]; exact f9_4
  have f10_5 : σ10.loc 5 = rd := by rw [sl10 5 (by ns3Omega)]; exact f9_5
  have f10_6 : σ10.loc 6 = sh := by rw [sl10 6 (by ns3Omega)]; exact f9_6
  have f10_7 : σ10.loc 7 = dsc := by rw [sl10 7 (by ns3Omega)]; exact f9_7
  have f10_8 : σ10.loc 8 = geo := by rw [sl10 8 (by ns3Omega)]; exact f9_8
  have f10_9 : σ10.loc 9 = sites := by rw [sl10 9 (by ns3Omega)]; exact f9_9
  have f10_10 : σ10.loc 10 = qwTab := by rw [sl10 10 (by ns3Omega)]; exact f9_10
  have f10_11 : σ10.loc 11 = partTab := by rw [sl10 11 (by ns3Omega)]; exact f9_11
  have f10_12 : σ10.loc 12 = pickTab := by rw [sl10 12 (by ns3Omega)]; exact f9_12
  have f10_13 : σ10.loc 13 = nmax := s10
  clear s10 sl10 sm10 m9
  try clear f9_0 f9_1 f9_2 f9_3 f9_4 f9_5 f9_6 f9_7 f9_8 f9_9 f9_10 f9_11 f9_12 f9_13 f9_14 f9_15 f9_16 f9_17 f9_18
  refine IEnds.setI (IPR.load (w := ((F : ℕ) : ℤ)) (IPR.var f10_8) (by ns3Omega) (by rw [m10]; exact m_F) l_F) (by simp [Expr.cost]; ns3Omega) fun σ11 s11 sl11 sm11 => ?_
  have m11 : σ11.mem = μ := sm11.trans m10
  have f11_0 : σ11.loc 0 = r0 := by rw [sl11 0 (by ns3Omega)]; exact f10_0
  have f11_1 : σ11.loc 1 = z := by rw [sl11 1 (by ns3Omega)]; exact f10_1
  have f11_2 : σ11.loc 2 = f := by rw [sl11 2 (by ns3Omega)]; exact f10_2
  have f11_3 : σ11.loc 3 = qa := by rw [sl11 3 (by ns3Omega)]; exact f10_3
  have f11_4 : σ11.loc 4 = r0 := by rw [sl11 4 (by ns3Omega)]; exact f10_4
  have f11_5 : σ11.loc 5 = rd := by rw [sl11 5 (by ns3Omega)]; exact f10_5
  have f11_6 : σ11.loc 6 = sh := by rw [sl11 6 (by ns3Omega)]; exact f10_6
  have f11_7 : σ11.loc 7 = dsc := by rw [sl11 7 (by ns3Omega)]; exact f10_7
  have f11_8 : σ11.loc 8 = geo := by rw [sl11 8 (by ns3Omega)]; exact f10_8
  have f11_9 : σ11.loc 9 = sites := by rw [sl11 9 (by ns3Omega)]; exact f10_9
  have f11_10 : σ11.loc 10 = qwTab := by rw [sl11 10 (by ns3Omega)]; exact f10_10
  have f11_11 : σ11.loc 11 = partTab := by rw [sl11 11 (by ns3Omega)]; exact f10_11
  have f11_12 : σ11.loc 12 = pickTab := by rw [sl11 12 (by ns3Omega)]; exact f10_12
  have f11_13 : σ11.loc 13 = nmax := by rw [sl11 13 (by ns3Omega)]; exact f10_13
  have f11_14 : σ11.loc 14 = F := s11
  clear s11 sl11 sm11 m10
  try clear f10_0 f10_1 f10_2 f10_3 f10_4 f10_5 f10_6 f10_7 f10_8 f10_9 f10_10 f10_11 f10_12 f10_13 f10_14 f10_15 f10_16 f10_17 f10_18
  refine IEnds.setI (IPR.load (w := ((τ : ℕ) : ℤ)) (IPR.addN (IPR.var f11_12) (IPR.var f11_1) (cS _ (by ns3Omega))) (by ns3Omega) (by rw [m11]; exact m_tau) l_tau) (by simp [Expr.cost]; ns3Omega) fun σ12 s12 sl12 sm12 => ?_
  have m12 : σ12.mem = μ := sm12.trans m11
  have f12_0 : σ12.loc 0 = r0 := by rw [sl12 0 (by ns3Omega)]; exact f11_0
  have f12_1 : σ12.loc 1 = z := by rw [sl12 1 (by ns3Omega)]; exact f11_1
  have f12_2 : σ12.loc 2 = f := by rw [sl12 2 (by ns3Omega)]; exact f11_2
  have f12_3 : σ12.loc 3 = qa := by rw [sl12 3 (by ns3Omega)]; exact f11_3
  have f12_4 : σ12.loc 4 = r0 := by rw [sl12 4 (by ns3Omega)]; exact f11_4
  have f12_5 : σ12.loc 5 = rd := by rw [sl12 5 (by ns3Omega)]; exact f11_5
  have f12_6 : σ12.loc 6 = sh := by rw [sl12 6 (by ns3Omega)]; exact f11_6
  have f12_7 : σ12.loc 7 = dsc := by rw [sl12 7 (by ns3Omega)]; exact f11_7
  have f12_8 : σ12.loc 8 = geo := by rw [sl12 8 (by ns3Omega)]; exact f11_8
  have f12_9 : σ12.loc 9 = sites := by rw [sl12 9 (by ns3Omega)]; exact f11_9
  have f12_10 : σ12.loc 10 = qwTab := by rw [sl12 10 (by ns3Omega)]; exact f11_10
  have f12_11 : σ12.loc 11 = partTab := by rw [sl12 11 (by ns3Omega)]; exact f11_11
  have f12_12 : σ12.loc 12 = pickTab := by rw [sl12 12 (by ns3Omega)]; exact f11_12
  have f12_13 : σ12.loc 13 = nmax := by rw [sl12 13 (by ns3Omega)]; exact f11_13
  have f12_14 : σ12.loc 14 = F := by rw [sl12 14 (by ns3Omega)]; exact f11_14
  have f12_15 : σ12.loc 15 = τ := s12
  clear s12 sl12 sm12 m11
  try clear f11_0 f11_1 f11_2 f11_3 f11_4 f11_5 f11_6 f11_7 f11_8 f11_9 f11_10 f11_11 f11_12 f11_13 f11_14 f11_15 f11_16 f11_17 f11_18
  refine IEnds.setI (IPR.addN (IPR.var f12_11) (IPR.mulN (IPR.var f12_15) (IPR.var f12_9) (cS _ (by ns3Omega))) (cS _ (by ns3Omega))) (by simp [Expr.cost]; ns3Omega) fun σ13 s13 sl13 sm13 => ?_
  have m13 : σ13.mem = μ := sm13.trans m12
  have f13_0 : σ13.loc 0 = r0 := by rw [sl13 0 (by ns3Omega)]; exact f12_0
  have f13_1 : σ13.loc 1 = z := by rw [sl13 1 (by ns3Omega)]; exact f12_1
  have f13_2 : σ13.loc 2 = f := by rw [sl13 2 (by ns3Omega)]; exact f12_2
  have f13_3 : σ13.loc 3 = qa := by rw [sl13 3 (by ns3Omega)]; exact f12_3
  have f13_4 : σ13.loc 4 = r0 := by rw [sl13 4 (by ns3Omega)]; exact f12_4
  have f13_5 : σ13.loc 5 = rd := by rw [sl13 5 (by ns3Omega)]; exact f12_5
  have f13_6 : σ13.loc 6 = sh := by rw [sl13 6 (by ns3Omega)]; exact f12_6
  have f13_7 : σ13.loc 7 = dsc := by rw [sl13 7 (by ns3Omega)]; exact f12_7
  have f13_8 : σ13.loc 8 = geo := by rw [sl13 8 (by ns3Omega)]; exact f12_8
  have f13_9 : σ13.loc 9 = sites := by rw [sl13 9 (by ns3Omega)]; exact f12_9
  have f13_10 : σ13.loc 10 = qwTab := by rw [sl13 10 (by ns3Omega)]; exact f12_10
  have f13_11 : σ13.loc 11 = partTab := by rw [sl13 11 (by ns3Omega)]; exact f12_11
  have f13_12 : σ13.loc 12 = pickTab := by rw [sl13 12 (by ns3Omega)]; exact f12_12
  have f13_13 : σ13.loc 13 = nmax := by rw [sl13 13 (by ns3Omega)]; exact f12_13
  have f13_14 : σ13.loc 14 = F := by rw [sl13 14 (by ns3Omega)]; exact f12_14
  have f13_15 : σ13.loc 15 = τ := by rw [sl13 15 (by ns3Omega)]; exact f12_15
  have f13_16 : σ13.loc 16 = ((partTab+τ*sites : ℕ) : ℤ) := s13
  clear s13 sl13 sm13 m12
  try clear f12_0 f12_1 f12_2 f12_3 f12_4 f12_5 f12_6 f12_7 f12_8 f12_9 f12_10 f12_11 f12_12 f12_13 f12_14 f12_15 f12_16 f12_17 f12_18
  refine IEnds.setI (IPR.addN (IPR.var f13_10) (IPR.mulN (IPR.var f13_1) (IPR.var f13_9) (cS _ (by ns3Omega))) (cS _ (by ns3Omega))) (by simp [Expr.cost]; ns3Omega) fun σ14 s14 sl14 sm14 => ?_
  have m14 : σ14.mem = μ := sm14.trans m13
  have f14_0 : σ14.loc 0 = r0 := by rw [sl14 0 (by ns3Omega)]; exact f13_0
  have f14_1 : σ14.loc 1 = z := by rw [sl14 1 (by ns3Omega)]; exact f13_1
  have f14_2 : σ14.loc 2 = f := by rw [sl14 2 (by ns3Omega)]; exact f13_2
  have f14_3 : σ14.loc 3 = qa := by rw [sl14 3 (by ns3Omega)]; exact f13_3
  have f14_4 : σ14.loc 4 = r0 := by rw [sl14 4 (by ns3Omega)]; exact f13_4
  have f14_5 : σ14.loc 5 = rd := by rw [sl14 5 (by ns3Omega)]; exact f13_5
  have f14_6 : σ14.loc 6 = sh := by rw [sl14 6 (by ns3Omega)]; exact f13_6
  have f14_7 : σ14.loc 7 = dsc := by rw [sl14 7 (by ns3Omega)]; exact f13_7
  have f14_8 : σ14.loc 8 = geo := by rw [sl14 8 (by ns3Omega)]; exact f13_8
  have f14_9 : σ14.loc 9 = sites := by rw [sl14 9 (by ns3Omega)]; exact f13_9
  have f14_10 : σ14.loc 10 = qwTab := by rw [sl14 10 (by ns3Omega)]; exact f13_10
  have f14_11 : σ14.loc 11 = partTab := by rw [sl14 11 (by ns3Omega)]; exact f13_11
  have f14_12 : σ14.loc 12 = pickTab := by rw [sl14 12 (by ns3Omega)]; exact f13_12
  have f14_13 : σ14.loc 13 = nmax := by rw [sl14 13 (by ns3Omega)]; exact f13_13
  have f14_14 : σ14.loc 14 = F := by rw [sl14 14 (by ns3Omega)]; exact f13_14
  have f14_15 : σ14.loc 15 = τ := by rw [sl14 15 (by ns3Omega)]; exact f13_15
  have f14_16 : σ14.loc 16 = ((partTab+τ*sites : ℕ) : ℤ) := by rw [sl14 16 (by ns3Omega)]; exact f13_16
  have f14_17 : σ14.loc 17 = ((qwTab+z*sites : ℕ) : ℤ) := s14
  clear s14 sl14 sm14 m13
  try clear f13_0 f13_1 f13_2 f13_3 f13_4 f13_5 f13_6 f13_7 f13_8 f13_9 f13_10 f13_11 f13_12 f13_13 f13_14 f13_15 f13_16 f13_17 f13_18
  refine IEnds.setI (IPR.const (n := 0) (by ns3Omega)) (by simp [Expr.cost]; ns3Omega) fun σ15 s15 sl15 sm15 => ?_
  have m15 : σ15.mem = μ := sm15.trans m14
  have f15_0 : σ15.loc 0 = r0 := by rw [sl15 0 (by ns3Omega)]; exact f14_0
  have f15_1 : σ15.loc 1 = z := by rw [sl15 1 (by ns3Omega)]; exact f14_1
  have f15_2 : σ15.loc 2 = f := by rw [sl15 2 (by ns3Omega)]; exact f14_2
  have f15_3 : σ15.loc 3 = qa := by rw [sl15 3 (by ns3Omega)]; exact f14_3
  have f15_4 : σ15.loc 4 = r0 := by rw [sl15 4 (by ns3Omega)]; exact f14_4
  have f15_5 : σ15.loc 5 = rd := by rw [sl15 5 (by ns3Omega)]; exact f14_5
  have f15_6 : σ15.loc 6 = sh := by rw [sl15 6 (by ns3Omega)]; exact f14_6
  have f15_7 : σ15.loc 7 = dsc := by rw [sl15 7 (by ns3Omega)]; exact f14_7
  have f15_8 : σ15.loc 8 = geo := by rw [sl15 8 (by ns3Omega)]; exact f14_8
  have f15_9 : σ15.loc 9 = sites := by rw [sl15 9 (by ns3Omega)]; exact f14_9
  have f15_10 : σ15.loc 10 = qwTab := by rw [sl15 10 (by ns3Omega)]; exact f14_10
  have f15_11 : σ15.loc 11 = partTab := by rw [sl15 11 (by ns3Omega)]; exact f14_11
  have f15_12 : σ15.loc 12 = pickTab := by rw [sl15 12 (by ns3Omega)]; exact f14_12
  have f15_13 : σ15.loc 13 = nmax := by rw [sl15 13 (by ns3Omega)]; exact f14_13
  have f15_14 : σ15.loc 14 = F := by rw [sl15 14 (by ns3Omega)]; exact f14_14
  have f15_15 : σ15.loc 15 = τ := by rw [sl15 15 (by ns3Omega)]; exact f14_15
  have f15_16 : σ15.loc 16 = ((partTab+τ*sites : ℕ) : ℤ) := by rw [sl15 16 (by ns3Omega)]; exact f14_16
  have f15_17 : σ15.loc 17 = ((qwTab+z*sites : ℕ) : ℤ) := by rw [sl15 17 (by ns3Omega)]; exact f14_17
  have f15_18 : σ15.loc 18 = ((0 : ℕ) : ℤ) := s15
  clear s15 sl15 sm15 m14
  try clear f14_0 f14_1 f14_2 f14_3 f14_4 f14_5 f14_6 f14_7 f14_8 f14_9 f14_10 f14_11 f14_12 f14_13 f14_14 f14_15 f14_16 f14_17 f14_18
  have htl := h2q3ns3_tail (P := P) (d := d) (σ := σ15) (r := r) hS f15_1 f15_2 f15_3 f15_6 f15_9
    f15_13 f15_14 f15_16 f15_17 f15_18 (by ns3Omega) hrow hqw hdis1 hdis2
    (by rw [m15]; exact hsh) (by rw [m15]; exact hdis3) hbig
  refine htl.mono (by simp [Expr.cost]; ns3Omega) ?_
  rintro σ' r' ⟨h1, h2, h3, h4, h5⟩
  rw [m15] at h1 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersSelK4Acc` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S4 `utest`: counting loops

A generic counting procedure `acc := 0; for i < n { body }; return acc` over `Sm` blocks:
registers `12` (counter) and `13` (accumulator); the body adds the flag `g i (s.ρ 13)` to `13`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate
  ThreeSumApsp

noncomputable section

/-- The accumulator after `i` rounds of `acc := g i acc`, from `0`. -/
def nskAcc (g : ℕ → ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => g i (nskAcc g i)

def nskAccProc (nreg : ℕ) (body : List Sm) : Stmt :=
  smStmt [.set 13 (k 0)] ;; (Stmt.for 12 (v nreg) (smStmt body) ;; smStmt [.set 0 (v 13)])

def NskAccInv (vals : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (g : ℕ → ℕ → ℕ) (i : ℕ) (s : SlSt) : Prop :=
  (∀ x < vals.length, s.ρ x = vals.getD x 0) ∧ s.ρ 12 = i ∧ s.ρ 13 = nskAcc g i ∧ s.μ = μ ∧
    s.r = r0

section

variable {lim : Limits} {P : Program} {d B : ℕ} (E : SmEnv)

theorem nskAcc_iter {vals : List ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ} {g : ℕ → ℕ → ℕ} {body : List Sm}
    (n : ℕ) (hlen : vals.length ≤ 12)
    (hrun : ∀ i, i < n → ∀ s, NskAccInv vals μ r0 g i s →
      (smRun E body s).ρ 12 = s.ρ 12 ∧ (smRun E body s).ρ 13 = g i (s.ρ 13) ∧
      (∀ x < vals.length, (smRun E body s).ρ x = s.ρ x) ∧ (smRun E body s).μ = s.μ ∧
      (smRun E body s).r = s.r) :
    ∀ j ≤ n, NskAccInv vals μ r0 g j
      (smIter E body 12 (smRun E [.set 13 (k 0)] (m3init vals μ r0)) j) := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [smIter, smRun, NskAccInv, Sm.step_set', m3init, nskAcc, slEv]
    refine ⟨fun x hx => ?_, by simp, by simp, by first | rfl | trivial, by first | rfl | trivial⟩
    simp only [Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega)]
  | succ j ih =>
    intro hj
    have h := ih (by omega)
    obtain ⟨r12, r13, rfix, rm, rr⟩ := hrun j (by omega) _ h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    simp only [smIter, NskAccInv, Function.update_apply]
    refine ⟨fun x hx => ?_, by simp, ?_, by rw [rm]; exact h4, by rw [rr]; exact h5⟩
    · rw [if_neg (by omega), rfix x hx]; exact h1 x hx
    · rw [if_neg (by omega), r13, h3]; simp [nskAcc]

theorem nskAcc_imeets {p : ℕ} {nreg : ℕ} {body : List Sm} {vals : List ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ}
    {g : ℕ → ℕ → ℕ} {n cb : ℕ} (hB : (B : ℤ) ≤ lim.word) (hp : P[p]? = some (nskAccProc nreg body))
    (hlen : vals.length ≤ 12) (hnreg : nreg < vals.length) (hn : vals.getD nreg 0 = n)
    (hnB : n+1 ≤ B) (hnw : (n : ℤ) ≤ lim.word) (hdest : ∀ a ∈ body, a.dest ≠ some 12)
    (hrun : ∀ i, i < n → ∀ s, NskAccInv vals μ r0 g i s →
      (smRun E body s).ρ 12 = s.ρ 12 ∧ (smRun E body s).ρ 13 = g i (s.ρ 13) ∧
      (∀ x < vals.length, (smRun E body s).ρ x = s.ρ x) ∧ (smRun E body s).μ = s.μ ∧
      (smRun E body s).r = s.r)
    (hok : ∀ i < n, ∀ s, NskAccInv vals μ r0 g i s → smOk E lim P d B body s)
    (hcost : ∀ s, smCost E body s ≤ cb) :
    IMeets lim P p d (vals.map (fun z : ℕ => (z : ℤ))) μ r0 ((cb+14)*n+30)
      fun ret μ' r' => ret = ((nskAcc g n : ℕ) : ℤ) ∧ μ' = μ ∧ r0 ⊆ r' := by
  have hit := nskAcc_iter E n hlen hrun
  have hit0 : ∀ j ≤ n, ∀ x < vals.length, (smIter E body 12 (smRun E [.set 13 (k 0)] (m3init vals μ r0)) j).ρ x =
      vals.getD x 0 := fun j hj x hx => (hit j hj).1 x hx
  refine (m3proc3_imeets (d := d) E hB [.set 13 (k 0)] [.set 0 (v 13)] body 12 (v nreg) n vals μ r0 hp
    ?_ ?_ ?_ ?_ ?_ hnw).mono ?_ ?_
  · simp only [smOk, Sm.ok, slRok, and_true]; omega
  · exact hdest
  · intro j hj
    have := hit0 j hj nreg hnreg
    simp only [slRok, slEv, this, hn]; simp
  · intro j hj
    exact hok j hj _ (hit j hj.le)
  · simp [smOk, Sm.ok, slRok]
  · unfold m3cost
    simp only [smCost, Sm.cost, Expr.cost]
    have hb : ∀ j ∈ Finset.range n, (1 + smCost E body (smIter E body 12 (smRun E [.set 13 (k 0)]
        (m3init vals μ r0)) j) + 7) ≤ cb+8 := by
      intro j hj
      have := hcost (smIter E body 12 (smRun E [.set 13 (k 0)] (m3init vals μ r0)) j)
      omega
    have := Finset.sum_le_card_nsmul _ _ _ hb
    simp only [Finset.card_range, smul_eq_mul] at this
    nlinarith
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨-, h12, h13, hm, hr⟩ := hit n le_rfl
    have e0 : ∀ s : SlSt, (smRun E [.set 0 (v 13)] s).ρ 0 = s.ρ 13 ∧
        (smRun E [.set 0 (v 13)] s).μ = s.μ ∧ (smRun E [.set 0 (v 13)] s).r = s.r := by
      intro s; simp [smRun, Sm.step_set', slEv]
    obtain ⟨q1, q2, q3⟩ := e0 (smIter E body 12 (smRun E [.set 13 (k 0)] (m3init vals μ r0)) n)
    unfold m3fin at h1 h2 h3
    rw [q1, h13] at h1
    rw [q2, hm] at h2
    rw [q3, hr] at h3
    exact ⟨h1, h2, h3⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersSelK4K2` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S4 `utest`: the Horner leaf `k2(u, j, n)`

`Σ_{d < j} ρ_d (n+1)^d` for the profile cells `mem[u+11+d]` (top-down Horner).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate
  ThreeSumApsp

noncomputable section

def h2q3nskK2Body : List Sm :=
  [.set 14 ((v 1 -' v 12) -' k 1), .ld 15 ((v 0 +' k 11) +' v 14),
   .set 13 ((v 13 *' (v 2 +' k 1)) +' v 15)]
def h2q3nskK2 : Stmt := nskAccProc 1 h2q3nskK2Body

/-- The `d`-th profile cell of the context at `u`. -/
def nskRho (μ : ℕ → ℤ) (u d : ℕ) : ℕ := (μ (u+11+d)).toNat

def nskK2G (μ : ℕ → ℤ) (u j n : ℕ) (t acc : ℕ) : ℕ := acc*(n+1)+nskRho μ u (j-t-1)

/-- The Horner value. -/
def nskK2Val (μ : ℕ → ℤ) (u j n : ℕ) : ℕ := nskAcc (nskK2G μ u j n) j

theorem nskK2_digits (μ : ℕ → ℤ) (u j n : ℕ) : ∀ t ≤ j,
    nskAcc (nskK2G μ u j n) t =
      Nat.ofDigits (n+1) ((List.range t).map fun e => nskRho μ u (j-t+e)) := by
  intro t
  induction t with
  | zero => intro _; simp [nskAcc]
  | succ t ih =>
    intro ht
    rw [nskAcc, ih (by omega), List.range_succ_eq_map, List.map_cons, List.map_map,
      Nat.ofDigits_cons]
    simp only [nskK2G, Function.comp]
    have h1 : j-(t+1)+0 = j-t-1 := by omega
    have h2 : ∀ e, j-(t+1)+(e+1) = j-t+e := by intro e; omega
    have h3 : List.map ((fun e => nskRho μ u (j-(t+1)+e)) ∘ Nat.succ) (List.range t) =
        List.map (fun e => nskRho μ u (j-t+e)) (List.range t) :=
      List.map_congr_left (fun e _ => by simp only [Function.comp, Nat.succ_eq_add_one, h2])
    rw [h3, h1]
    ring

theorem nskK2_val (μ : ℕ → ℤ) (u j n : ℕ) :
    nskK2Val μ u j n = Nat.ofDigits (n+1) ((List.range j).map fun e => nskRho μ u e) := by
  unfold nskK2Val
  rw [nskK2_digits μ u j n j le_rfl]
  simp

theorem nskK2_lt (μ : ℕ → ℤ) (u j n : ℕ) (hρ : ∀ d < j, nskRho μ u d ≤ n) :
    ∀ t ≤ j, nskAcc (nskK2G μ u j n) t < (n+1)^t := by
  intro t
  induction t with
  | zero => intro _; simp [nskAcc]
  | succ t ih =>
    intro ht
    have h1 := ih (by omega)
    have h2 := hρ (j-t-1) (by omega)
    simp only [nskAcc, nskK2G, pow_succ]
    nlinarith

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem nskK2_run (E : SmEnv) {u j n : ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ} (i : ℕ) (s : SlSt)
    (hs : NskAccInv [u, j, n] μ r0 (nskK2G μ u j n) i s) :
    (smRun E h2q3nskK2Body s).ρ 12 = s.ρ 12 ∧
      (smRun E h2q3nskK2Body s).ρ 13 = nskK2G μ u j n i (s.ρ 13) ∧
      (∀ y < ([u, j, n] : List ℕ).length, (smRun E h2q3nskK2Body s).ρ y = s.ρ y) ∧
      (smRun E h2q3nskK2Body s).μ = s.μ ∧ (smRun E h2q3nskK2Body s).r = s.r := by
  obtain ⟨h1, h12, h13, hm, hr⟩ := hs
  have e0 : s.ρ 0 = u := h1 0 (by simp)
  have e1 : s.ρ 1 = j := h1 1 (by simp)
  have e2 : s.ρ 2 = n := h1 2 (by simp)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [h2q3nskK2Body, smRun, Sm.step_set', Sm.step_ld', slEv, Function.update_apply]
  · simp only [h2q3nskK2Body, smRun, Sm.step_set', Sm.step_ld', slEv,
      Function.update_apply, e0, e1, e2, h12, hm, nskK2G, nskRho]
    simp
  · intro y hy
    simp only [List.length_cons, List.length_nil] at hy
    have f1 : y ≠ 13 := by omega
    have f2 : y ≠ 14 := by omega
    have f3 : y ≠ 15 := by omega
    simp [h2q3nskK2Body, smRun, Sm.step_set', Sm.step_ld', slEv,
      Function.update_apply, f1, f2, f3]
  · simp [h2q3nskK2Body, smRun, Sm.step_set', Sm.step_ld']
  · simp [h2q3nskK2Body, smRun, Sm.step_set', Sm.step_ld']

structure NskK2Ctx (μ : ℕ → ℤ) (r0 : Set ℤ) (u j n : ℕ) : Prop where
  nonneg : ∀ d < j, 0 ≤ μ (u+11+d)
  live : ∀ d < j, ((u+11+d : ℕ) : ℤ) ∈ r0
  le : ∀ d < j, nskRho μ u d ≤ n

theorem nskK2_ok (E : SmEnv) {u j n : ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ} (hc : NskK2Ctx μ r0 u j n)
    (hsp : u+11+j ≤ lim.space) (hsB : lim.space ≤ B) (hpw : (n+1)^j ≤ B) (hnB : n+1 ≤ B)
    (i : ℕ) (hi : i < j) (s : SlSt) (hs : NskAccInv [u, j, n] μ r0 (nskK2G μ u j n) i s) :
    smOk E lim P d B h2q3nskK2Body s := by
  obtain ⟨h1, h12, h13, hm, hr⟩ := hs
  have e0 : s.ρ 0 = u := h1 0 (by simp)
  have e1 : s.ρ 1 = j := h1 1 (by simp)
  have e2 : s.ρ 2 = n := h1 2 (by simp)
  have hlt := nskK2_lt μ u j n hc.le i hi.le
  have hlt1 := nskK2_lt μ u j n hc.le (i+1) hi
  have hrho := hc.le (j-i-1) (by omega)
  have lv := hc.live (j-i-1) (by omega)
  have nn := hc.nonneg (j-i-1) (by omega)
  have hpe : (n+1)^(i+1) ≤ (n+1)^j := Nat.pow_le_pow_right (by omega) hi
  simp only [nskAcc] at hlt1
  simp only [h2q3nskK2Body, smOk, Sm.ok, Sm.step_set', Sm.step_ld', slRok, slEv,
    Function.update_apply, e0, e1, e2, h12, hm, hr, h13, and_true]
  norm_num
  push_cast at lv
  have e3 : u+11+(j-i-1) < lim.space := by omega
  simp only [nskK2G, nskRho] at hlt1 hrho
  and_intros <;> first | omega | exact lv | exact nn

theorem nskK2_imeets (E : SmEnv) {p : ℕ} (hB : (B : ℤ) ≤ lim.word)
    (hp : P[p]? = some h2q3nskK2) {u j n : ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ} (hc : NskK2Ctx μ r0 u j n)
    (hsp : u+11+j ≤ lim.space) (hsB : lim.space ≤ B) (hpw : (n+1)^j ≤ B) (hnB : n+1 ≤ B)
    (hjB : j+1 ≤ B) (hjw : (j : ℤ) ≤ lim.word) :
    IMeets lim P p d [(u : ℤ),(j : ℤ),(n : ℤ)] μ r0 (80*j+30)
      fun ret μ' r' => ret = ((nskK2Val μ u j n : ℕ) : ℤ) ∧ μ' = μ ∧ r0 ⊆ r' := by
  have := nskAcc_imeets (d := d) (B := B) (E := E) (p := p) (nreg := 1) (body := h2q3nskK2Body)
    (vals := [u, j, n]) (μ := μ) (r0 := r0) (g := nskK2G μ u j n) (n := j) (cb := 40) hB hp
    (by simp) (by simp) (by simp) hjB hjw (by simp [h2q3nskK2Body, Sm.dest])
    (fun i _ s hs => nskK2_run E i s hs)
    (fun i hi s hs => nskK2_ok E hc hsp hsB hpw hnB i hi s hs)
    (fun s => by simp [h2q3nskK2Body, smCost, Sm.cost, Expr.cost, Cn.cost])
  exact this.mono (by omega) (fun _ _ _ h => h)

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersSelK4Ldc` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S4 `utest`: the clamped load `ldc` and the clamped copy `cp`

`ldc(a, big)` returns `mem[a]` if it is non-negative and `big` otherwise (the shell cells of the
unit query data may hold any integer for a site in no shell). `cp(src, dst, n, big)` copies `n`
cells through it.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5 APSP.PriceCertificate
  ThreeSumApsp

noncomputable section

def h2q3nskLdc : Stmt :=
  .set 2 (M (v 0)) ;; .ite (v 2 <' k 0) (.set 0 (v 1)) (.set 0 (v 2))

/-- The clamped value. -/
def nskClamp (z : ℤ) (big : ℕ) : ℕ := if z < 0 then big else z.toNat

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem nskLdc_imeets {p : ℕ} (hp : P[p]? = some h2q3nskLdc) (hS : Std lim) {a big : ℕ}
    {μ : ℕ → ℤ} {r0 : Set ℤ} (ha : a < lim.space) (hl : (a : ℤ) ∈ r0) (hbig : (big : ℤ) ≤ lim.word) :
    IMeets lim P p d [(a : ℤ),(big : ℤ)] μ r0 20
      fun ret μ' r' => ret = ((nskClamp (μ a) big : ℕ) : ℤ) ∧ μ' = μ ∧ r0 ⊆ r' := by
  have hw := hS.const_le
  have hsw := hS.space_le
  refine IMeets.of_body hp ?_
  unfold h2q3nskLdc
  have hv0 : IPR lim (⟨frame [(a : ℤ),(big : ℤ)], μ⟩ : State) r0 (v 0) (a : ℤ) :=
    IPR.var (by simp [frame])
  have hld : IPR lim (⟨frame [(a : ℤ),(big : ℤ)], μ⟩ : State) r0 (M (v 0)) (μ a) :=
    IPR.load hv0 ha rfl hl
  refine IEnds.setI hld (by simp [Expr.cost]) fun σ2 s2 sl sm => ?_
  have hm : σ2.mem = μ := sm
  have hc0 : (0 : ℤ) ≤ lim.word := by omega
  have hcond : ICR lim σ2 r0 (v 2 <' k 0) (μ a < 0) :=
    ICR.lt (IPR.var s2) (by simpa using IPR.const (lim := lim) (σ := σ2) (r := r0) (n := 0) hc0)
  refine IEnds.iteL hcond (fun ht => ?_) (fun ht => ?_) (by simp [Cond.cost, Expr.cost])
  · refine IEnds.setL (IPR.var (by rw [sl 1 (by omega)])) (by simp [Expr.cost])
      fun σ3 s3 sl3 sm3 => ?_
    refine ⟨?_, sm3.trans hm, Set.Subset.rfl⟩
    rw [s3]; simp [nskClamp, ht]
  · refine IEnds.setL (IPR.var s2) (by simp [Expr.cost]) fun σ3 s3 sl3 sm3 => ?_
    refine ⟨?_, sm3.trans hm, Set.Subset.rfl⟩
    rw [s3]; simp only [nskClamp, if_neg ht]; omega

end

/-! ## The clamped copy -/

def h2q3nskCpBody (pl : ℕ) : List Sm :=
  [.call pl [v 0 +' v 4, v 3] 5, .st (v 1 +' v 4) (v 5)]
def h2q3nskCp (pl : ℕ) : Stmt :=
  smStmt [] ;; (Stmt.for 4 (v 2) (smStmt (h2q3nskCpBody pl)) ;; smStmt [])

def nskECp (pl : ℕ) : SmEnv where
  O := fun p args μ => if p = pl then nskClamp (μ (args.getD 0 0)) (args.getD 1 0) else 0
  Mf := fun _ _ μ => μ
  Rf := fun _ _ r => r
  Tc := fun _ _ => 20

def nskCpMem (μ : ℕ → ℤ) (src dst big j : ℕ) : ℕ → ℤ := fun z =>
  if dst ≤ z ∧ z < dst+j then ((nskClamp (μ (src+(z-dst))) big : ℕ) : ℤ) else μ z

structure NskCpCtx (μ : ℕ → ℤ) (r0 : Set ℤ) (src dst n : ℕ) : Prop where
  live : ∀ i < n, ((src+i : ℕ) : ℤ) ∈ r0
  disj : src+n ≤ dst ∨ dst+n ≤ src

def NskCpInv (src dst n big : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (j : ℕ) (s : SlSt) : Prop :=
  s.ρ 0 = src ∧ s.ρ 1 = dst ∧ s.ρ 2 = n ∧ s.ρ 3 = big ∧ s.ρ 4 = j ∧
    s.μ = nskCpMem μ src dst big j ∧ r0 ⊆ s.r ∧ m3cells dst j ⊆ s.r

section

variable {lim : Limits} {P : Program} {d B : ℕ} (pl : ℕ)

theorem nskCp_step {src dst n big : ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ}
    (hc : NskCpCtx μ r0 src dst n) (j : ℕ) (hj : j < n) (s : SlSt)
    (hs : NskCpInv src dst n big μ r0 j s) :
    NskCpInv src dst n big μ r0 (j+1)
      { smRun (nskECp pl) (h2q3nskCpBody pl) s with
        ρ := Function.update (smRun (nskECp pl) (h2q3nskCpBody pl) s).ρ 4 (j+1) } := by
  obtain ⟨h0, h1, h2, h3, h4, hm, hr, hcl⟩ := hs
  have hmj : s.μ (src+j) = μ (src+j) := by
    rw [hm]; simp only [nskCpMem]; rw [if_neg (by have := hc.disj; omega)]
  simp only [h2q3nskCpBody, smRun, Sm.step_call', Sm.step_st', nskECp, slEv, List.map,
    Function.update_apply, h0, h1, h2, h3, h4, hmj, List.getD_cons_zero, List.getD_cons_succ,
    List.getD_nil, Nat.reduceEqDiff, reduceIte, show (5:ℕ) ≠ 4 by omega, show (5:ℕ) ≠ 0 by omega,
    show (5:ℕ) ≠ 1 by omega, show (5:ℕ) ≠ 2 by omega, show (5:ℕ) ≠ 3 by omega,
    show (4:ℕ) ≠ 0 by omega, show (4:ℕ) ≠ 1 by omega, show (4:ℕ) ≠ 2 by omega,
    show (4:ℕ) ≠ 3 by omega, show (4:ℕ) ≠ 5 by omega, if_true, if_false]
  refine ⟨by simp [Function.update_apply, h0], by simp [Function.update_apply, h1],
    by simp [Function.update_apply, h2], by simp [Function.update_apply, h3], by simp, ?_,
    hr.trans (Set.subset_insert _ _), ?_⟩
  · rw [hm]
    funext z
    simp only [nskCpMem, Function.update_apply]
    by_cases hz : z = dst+j
    · subst hz
      rw [if_pos rfl, if_pos ⟨by omega, by omega⟩]
      simp
    · rw [if_neg hz]
      by_cases hz2 : dst ≤ z ∧ z < dst+j
      · rw [if_pos hz2, if_pos ⟨hz2.1, by omega⟩]
      · rw [if_neg hz2, if_neg (by omega)]
  · intro z hz
    simp only [m3cells, Set.mem_setOf_eq] at hz
    by_cases hz2 : z = ((dst+j : ℕ) : ℤ)
    · rw [hz2]; exact Set.mem_insert _ _
    · refine Set.mem_insert_of_mem _ (hcl ?_)
      simp only [m3cells, Set.mem_setOf_eq]; push_cast at hz hz2 ⊢
      omega

theorem nskCp_pre {src dst n big : ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ} :
    NskCpInv src dst n big μ r0 0
      (Function.update (smRun (nskECp pl) [] (m3init [src, dst, n, big] μ r0)).ρ 4 0 |> fun ρ =>
        { smRun (nskECp pl) [] (m3init [src, dst, n, big] μ r0) with ρ := ρ }) := by
  simp only [smRun, m3init, NskCpInv]
  refine ⟨by simp [Function.update_apply], by simp [Function.update_apply],
    by simp [Function.update_apply], by simp [Function.update_apply], by simp, ?_,
    Set.Subset.rfl, ?_⟩
  · funext z; simp [nskCpMem]
  · intro z hz; simp [m3cells] at hz; omega

theorem nskCp_iter {src dst n big : ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ}
    (hc : NskCpCtx μ r0 src dst n) :
    ∀ j ≤ n, NskCpInv src dst n big μ r0 j
      (smIter (nskECp pl) (h2q3nskCpBody pl) 4 (smRun (nskECp pl) [] (m3init [src, dst, n, big] μ r0)) j) := by
  intro j
  induction j with
  | zero =>
    intro _
    exact nskCp_pre pl
  | succ j ih =>
    intro hj
    exact nskCp_step pl hc j (by omega) _ (ih (by omega))

theorem nskCp_bodyok (hpl : P[pl]? = some h2q3nskLdc) (hS : Std lim) {src dst n big : ℕ}
    {μ : ℕ → ℤ} {r0 : Set ℤ} (hc : NskCpCtx μ r0 src dst n) (hd : d < lim.depth) (j : ℕ) (hj : j < n)
    (s : SlSt) (hs : NskCpInv src dst n big μ r0 j s) (hsp1 : src+n ≤ lim.space)
    (hsp2 : dst+n ≤ lim.space) (hsB : lim.space ≤ B) (hbig : big ≤ B) (hB : (B : ℤ) ≤ lim.word) :
    smOk (nskECp pl) lim P d B (h2q3nskCpBody pl) s := by
  obtain ⟨h0, h1, h2, h3, h4, hm, hr, hcl⟩ := hs
  have hmj : s.μ (src+j) = μ (src+j) := by
    rw [hm]; simp only [nskCpMem]; rw [if_neg (by have := hc.disj; omega)]
  simp only [h2q3nskCpBody, smOk, Sm.ok, Sm.step_call', nskECp, slRok, slEv, List.map,
    Function.update_apply, h0, h1, h2, h3, h4, hmj, List.getD_cons_zero, List.getD_cons_succ,
    List.getD_nil, Nat.reduceEqDiff, reduceIte, and_true, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq]
  refine ⟨⟨⟨trivial, trivial, by omega⟩, hd, Set.Subset.rfl, fun r1 hr1 => ?_⟩,
    ⟨trivial, trivial, by omega⟩, trivial, by omega⟩
  have hl : (((src+j : ℕ)) : ℤ) ∈ r1 := hr1 (hr (hc.live j hj))
  refine (nskLdc_imeets (d := d+1) hpl hS (a := src+j) (big := big) (μ := s.μ) (r0 := r1)
    (by omega) hl (by omega)).mono le_rfl ?_
  rintro ret μ' r' ⟨h1, h2, h3⟩
  refine ⟨?_, h2, hr1.trans h3⟩
  rw [h1, hmj]

theorem nskCp_cost (s0 : SlSt) (n : ℕ) :
    m3cost (nskECp pl) [] (h2q3nskCpBody pl) [] 4 (v 2) n s0 ≤ 70*n+10 := by
  unfold m3cost
  simp [smCost, Sm.cost, Expr.cost, h2q3nskCpBody, nskECp, Finset.sum_const]
  omega

theorem nskCp_imeets {p : ℕ} (hp : P[p]? = some (h2q3nskCp pl)) (hpl : P[pl]? = some h2q3nskLdc)
    (hS : Std lim) {src dst n big : ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ} (hc : NskCpCtx μ r0 src dst n)
    (hd : d < lim.depth) (hsp1 : src+n ≤ lim.space) (hsp2 : dst+n ≤ lim.space)
    (hbig : (big : ℤ) ≤ lim.word) :
    IMeets lim P p d [(src : ℤ),(dst : ℤ),(n : ℤ),(big : ℤ)] μ r0 (70*n+10)
      fun ret μ' r' => ret = (src : ℤ) ∧ μ' = nskCpMem μ src dst big n ∧ r0 ⊆ r' ∧
        m3cells dst n ⊆ r' := by
  have hit := nskCp_iter pl (big := big) hc
  have hw := hS.const_le
  have hsw := hS.space_le
  have hBw : ((lim.word.toNat : ℕ) : ℤ) ≤ lim.word := by omega
  have hsB : lim.space ≤ lim.word.toNat := by omega
  have hbB : big ≤ lim.word.toNat := by omega
  have hnB : (n : ℤ) ≤ lim.word := by omega
  refine (m3proc3_imeets (d := d) (B := lim.word.toNat) (nskECp pl) hBw [] [] (h2q3nskCpBody pl) 4
    (v 2) n [src, dst, n, big] μ r0 hp ?_ ?_ ?_ ?_ ?_ hnB).mono (nskCp_cost pl _ n) ?_
  · trivial
  · simp [h2q3nskCpBody, Sm.dest]
  · intro j hj
    obtain ⟨h0, h1, h2, h3, -⟩ := hit j hj
    simp [slRok, slEv, h2]
  · intro j hj
    exact nskCp_bodyok pl hpl hS hc hd j hj _ (hit j hj.le) hsp1 hsp2 hsB hbB hBw
  · trivial
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨h0, h1', h2', h3', h4', hm, hr, hcl⟩ := hit n le_rfl
    simp only [m3fin, smRun] at h1 h2 h3
    have hm' : (smIter (nskECp pl) (h2q3nskCpBody pl) 4 (m3init [src, dst, n, big] μ r0) n).μ =
        nskCpMem μ src dst big n := hm
    rw [hm'] at h2
    refine ⟨by rw [h1]; exact_mod_cast h0, h2, hr.trans h3, hcl.trans h3⟩

theorem nskCpMem_out (μ : ℕ → ℤ) (src dst big n z : ℕ) (hz : z < dst ∨ dst+n ≤ z) :
    nskCpMem μ src dst big n z = μ z := by
  simp only [nskCpMem]; rw [if_neg (by omega)]

theorem nskCpMem_in (μ : ℕ → ℤ) (src dst big n i : ℕ) (hi : i < n) :
    nskCpMem μ src dst big n (dst+i) = ((nskClamp (μ (src+i)) big : ℕ) : ℤ) := by
  simp only [nskCpMem]; rw [if_pos ⟨by omega, by omega⟩]; simp

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersSelK4Dec` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S4 `utest`: the digit decoder `dec`

`dec(code, n, out, 0, ptab)`: `mem[out+i] := (code / 5^i) % 5` for `i < n`, from the power table
`mem[ptab+j] = 5^j`. Marg's segment A (the greedy digit) followed by a store.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate
  ThreeSumApsp

noncomputable section

def h2q3nskDecPre : List Sm := [.set 6 (v 0)]
def h2q3nskDecBody : List Sm :=
  h2q3m3DecSegA ++ [.st ((v 2 +' v 1) -' (v 5 +' k 1)) (v 10), .set 6 (v 6 -' (v 10 *' v 9))]
def h2q3nskDecPost : List Sm := [.set 0 (v 6)]
def h2q3nskDec : Stmt :=
  smStmt h2q3nskDecPre ;; (Stmt.for 5 (v 1) (smStmt h2q3nskDecBody) ;; smStmt h2q3nskDecPost)

theorem h2q3nsk_dig_eq (r pw : ℕ) (hpw : 0 < pw) (hr : r < 5*pw) : h2q3m3dig r pw = r/pw := by
  have h1 := Nat.div_add_mod r pw
  have h2 : r/pw < 5 := Nat.div_lt_of_lt_mul (by omega)
  have h3 := Nat.mod_lt r hpw
  generalize r % pw = m at h1 h3
  generalize r/pw = c at h1 h2 ⊢
  unfold h2q3m3dig
  interval_cases c <;> split_ifs <;> omega

/-- The memory after `t` steps. -/
def nskDecMem (μ : ℕ → ℤ) (code out n t : ℕ) : ℕ → ℤ := fun z =>
  if out+n-t ≤ z ∧ z < out+n then (((code/5^(z-out))%5 : ℕ) : ℤ) else μ z

structure NskDecCtx (μ : ℕ → ℤ) (r0 : Set ℤ) (code n out ptab : ℕ) : Prop where
  code_lt : code < 5^n
  pow_ : ∀ j < n, μ (ptab+j) = ((5^j : ℕ) : ℤ)
  live_pow : ∀ j < n, ((ptab+j : ℕ) : ℤ) ∈ r0
  disj : ptab+n ≤ out ∨ out+n ≤ ptab

def NskDecInv (code n out ptab : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (t : ℕ) (s : SlSt) : Prop :=
  s.ρ 0 = code ∧ s.ρ 1 = n ∧ s.ρ 2 = out ∧ s.ρ 4 = ptab ∧ s.ρ 5 = t ∧ s.ρ 6 = code % 5^(n-t) ∧
    s.μ = nskDecMem μ code out n t ∧ r0 ⊆ s.r ∧ m3cells (out+n-t) t ⊆ s.r

section

variable (E : SmEnv)

theorem nskDec_pre {code n out ptab : ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ} :
    let s1 := smRun E h2q3nskDecPre (m3init [code, n, out, 0, ptab] μ r0)
    s1.ρ 0 = code ∧ s1.ρ 1 = n ∧ s1.ρ 2 = out ∧ s1.ρ 4 = ptab ∧ s1.ρ 5 = 0 ∧ s1.ρ 6 = code ∧
      s1.μ = μ ∧ s1.r = r0 := by
  intro s1
  simp [s1, smRun, h2q3nskDecPre, Sm.step_set', m3init, slEv, Function.update_apply]

theorem nskDec_mem_pow {μ : ℕ → ℤ} {r0 : Set ℤ} {code n out ptab : ℕ}
    (hc : NskDecCtx μ r0 code n out ptab) (t : ℕ) (ht : t < n) :
    nskDecMem μ code out n t (ptab+n-(t+1)) = ((5^(n-1-t) : ℕ) : ℤ) := by
  have := hc.pow_ (n-1-t) (by omega)
  rw [show ptab+n-(t+1) = ptab+(n-1-t) by omega]
  simp only [nskDecMem]
  rw [if_neg (by have := hc.disj; omega)]
  exact this

theorem nskDec_step {code n out ptab : ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ}
    (hc : NskDecCtx μ r0 code n out ptab) (t : ℕ) (ht : t < n) (s : SlSt)
    (hs : NskDecInv code n out ptab μ r0 t s) :
    NskDecInv code n out ptab μ r0 (t+1)
      { smRun E h2q3nskDecBody s with
        ρ := Function.update (smRun E h2q3nskDecBody s).ρ 5 (t+1) } := by
  obtain ⟨h0, h1, h2, h4, h5, h6, hm, hr, hcl⟩ := hs
  have hpw : (s.μ (ptab+n-(t+1))).toNat = 5^(n-1-t) := by
    rw [hm, nskDec_mem_pow hc t ht]; exact Int.toNat_natCast _
  have hk : 5^(n-t) = 5*5^(n-1-t) := by
    rw [show n-t = (n-1-t)+1 by omega, pow_succ]; ring
  have hp0 : 0 < 5^(n-1-t) := by positivity
  have hrl : code % 5^(n-t) < 5*5^(n-1-t) := by
    rw [← hk]; exact Nat.mod_lt _ (by positivity)
  have hdig : h2q3m3dig (code % 5^(n-t)) (5^(n-1-t)) = (code/5^(n-1-t)) % 5 := by
    rw [h2q3nsk_dig_eq _ _ hp0 hrl, hk, Nat.mod_mul_left_div_self]
  have hrest : code % 5^(n-t) - h2q3m3dig (code % 5^(n-t)) (5^(n-1-t)) * 5^(n-1-t) =
      code % 5^(n-(t+1)) := by
    rw [h2q3nsk_dig_eq _ _ hp0 hrl]
    have : n-(t+1) = n-1-t := by omega
    rw [this, hk]
    have e1 := Nat.div_add_mod (code % (5*5^(n-1-t))) (5^(n-1-t))
    have e2 : code % (5*5^(n-1-t)) % 5^(n-1-t) = code % 5^(n-1-t) := Nat.mod_mul_left_mod _ _ _
    rw [mul_comm (code % (5*5^(n-1-t)) / 5^(n-1-t))]
    omega
  simp only [h2q3nskDecBody, smRun_append]
  rw [m3dec_segA E s n t (code % 5^(n-t)) ptab h1 h4 h5 h6 ht, hpw]
  rw [hdig] at hrest ⊢
  simp only [smRun, Sm.step_st', Sm.step_set', slEv, Function.update_apply, h1, h2, h5, h6,
    Nat.reduceEqDiff, reduceIte, show (9:ℕ) ≠ 6 by omega, show (10:ℕ) ≠ 6 by omega,
    show (9:ℕ) ≠ 10 by omega, show (10:ℕ) ≠ 9 by omega, if_false, if_true,
    show (5:ℕ) ≠ 9 by omega, show (5:ℕ) ≠ 10 by omega, show (2:ℕ) ≠ 9 by omega,
    show (1:ℕ) ≠ 9 by omega, show (2:ℕ) ≠ 10 by omega, show (1:ℕ) ≠ 10 by omega,
    show (5:ℕ) ≠ 6 by omega]
  have hnt : out+n-t-1 = out+n-(t+1) := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [h0, Function.update_apply]
  · simp [h1, Function.update_apply]
  · simp [h2, Function.update_apply]
  · simp [h4, Function.update_apply]
  · simp [Function.update_apply]
  · simp only [Function.update_apply]
    simp
    rw [← hrest]
  · rw [hm]
    funext z
    simp only [nskDecMem, Function.update_apply]
    by_cases hz : z = out+n-(t+1)
    · subst hz
      rw [if_pos rfl, if_pos ⟨by omega, by omega⟩]
      congr 2
      rw [show out+n-(t+1)-out = n-1-t by omega]
    · rw [if_neg hz]
      by_cases hz2 : out+n-t ≤ z ∧ z < out+n
      · rw [if_pos hz2, if_pos ⟨by omega, hz2.2⟩]
      · rw [if_neg hz2, if_neg (by omega)]
  · exact hr.trans (by intro z hz; simp only [Set.mem_insert_iff]; right; exact hz)
  · intro z hz
    simp only [m3cells, Set.mem_setOf_eq] at hz
    by_cases hz2 : z = ((out+n-(t+1) : ℕ) : ℤ)
    · rw [hz2]; exact Set.mem_insert _ _
    · refine Set.mem_insert_of_mem _ (hcl ?_)
      simp only [m3cells, Set.mem_setOf_eq]; push_cast at hz hz2 ⊢
      omega

theorem nskDec_iter {code n out ptab : ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ}
    (hc : NskDecCtx μ r0 code n out ptab) :
    ∀ t ≤ n, NskDecInv code n out ptab μ r0 t
      (smIter E h2q3nskDecBody 5 (smRun E h2q3nskDecPre (m3init [code, n, out, 0, ptab] μ r0)) t) := by
  intro t
  induction t with
  | zero =>
    intro _
    obtain ⟨p0, p1, p2, p4, p5, p6, pm, pr⟩ := nskDec_pre E (code := code) (n := n) (out := out)
      (ptab := ptab) (μ := μ) (r0 := r0)
    simp only [smIter, NskDecInv]
    generalize smRun E h2q3nskDecPre (m3init [code, n, out, 0, ptab] μ r0) = s1 at *
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Function.update_apply, p0]
    · simp [Function.update_apply, p1]
    · simp [Function.update_apply, p2]
    · simp [Function.update_apply, p4]
    · simp
    · simp [Function.update_apply, p6, Nat.mod_eq_of_lt hc.code_lt]
    · rw [pm]; funext z; simp [nskDecMem]
    · exact pr ▸ Set.Subset.rfl
    · intro z hz; simp [m3cells] at hz; omega
  | succ t ih =>
    intro ht
    exact nskDec_step E hc t (by omega) _ (ih (by omega))

theorem nskDec_bodyok {lim : Limits} {P : Program} {d B : ℕ} {code n out ptab : ℕ} {μ : ℕ → ℤ}
    {r0 : Set ℤ} (hc : NskDecCtx μ r0 code n out ptab) (t : ℕ) (ht : t < n) (s : SlSt)
    (hs : NskDecInv code n out ptab μ r0 t s) (hsp1 : ptab+n ≤ lim.space)
    (hsp2 : out+n ≤ lim.space) (hsB : lim.space ≤ B) (hw : 5^(n+1) ≤ B) :
    smOk E lim P d B h2q3nskDecBody s := by
  obtain ⟨h0, h1, h2, h4, h5, h6, hm, hr, hcl⟩ := hs
  have hn5 : 5^(n-t) ≤ 5^n := Nat.pow_le_pow_right (by omega) (by omega)
  have hn6 : 5^(n+1) = 5*5^n := by ring
  have hk : 5^(n-t) = 5*5^(n-1-t) := by
    rw [show n-t = (n-1-t)+1 by omega, pow_succ]; ring
  have hpw : (s.μ (ptab+n-(t+1))).toNat = 5^(n-1-t) := by
    rw [hm, nskDec_mem_pow hc t ht]; exact Int.toNat_natCast _
  have hmemA : s.μ (ptab+n-(t+1)) = ((5^(n-1-t) : ℕ) : ℤ) := by
    rw [hm, nskDec_mem_pow hc t ht]
  have hliveA : ((ptab+n-(t+1) : ℕ) : ℤ) ∈ s.r := by
    apply hr; rw [show ptab+n-(t+1) = ptab+(n-1-t) by omega]; exact hc.live_pow _ (by omega)
  have hrl : code % 5^(n-t) < 5^(n-t) := Nat.mod_lt _ (by positivity)
  have okA := m3dec_okA (P := P) (d := d) E s n t (code % 5^(n-t)) ptab h1 h4 h5 h6 ht hrl hmemA
    hliveA hsp1 hsB hw
  rw [h2q3nskDecBody, smOk_append]
  refine ⟨okA, ?_⟩
  rw [m3dec_segA E s n t (code % 5^(n-t)) ptab h1 h4 h5 h6 ht, hpw]
  have hle := h2q3m3dig_le (code % 5^(n-t)) (5^(n-1-t))
  have hmul := h2q3m3dig_mul (code % 5^(n-t)) (5^(n-1-t))
  have hp0 : 0 < 5^(n-1-t) := by positivity
  have hrB : code % 5^(n-t) < B := by omega
  simp only [smOk, Sm.ok, Sm.step_st', Sm.step_set', slRok, slEv, Function.update_apply, h1, h2, h5, h6,
    show (9:ℕ) ≠ 6 by omega, show (10:ℕ) ≠ 6 by omega, show (9:ℕ) ≠ 10 by omega,
    show (5:ℕ) ≠ 9 by omega, show (5:ℕ) ≠ 10 by omega, show (2:ℕ) ≠ 9 by omega,
    show (1:ℕ) ≠ 9 by omega, show (2:ℕ) ≠ 10 by omega, show (1:ℕ) ≠ 10 by omega,
    show (5:ℕ) ≠ 6 by omega, Nat.reduceEqDiff, reduceIte, ite_true, ite_false, and_true]
  and_intros <;> first | omega | trivial

theorem nskDec_post (s : SlSt) :
    (smRun E h2q3nskDecPost s).ρ 0 = s.ρ 6 ∧ (smRun E h2q3nskDecPost s).μ = s.μ ∧
      (smRun E h2q3nskDecPost s).r = s.r := by
  simp [smRun, h2q3nskDecPost, Sm.step_set', slEv, Function.update_apply]

theorem nskDec_cost (s0 : SlSt) (n : ℕ) :
    m3cost E h2q3nskDecPre h2q3nskDecBody h2q3nskDecPost 5 (v 1) n s0 ≤ 150*n+60 := by
  unfold m3cost
  simp [smCost, Sm.cost, Expr.cost, Cn.cost, h2q3nskDecPre, h2q3nskDecBody, h2q3nskDecPost,
    h2q3m3DecSegA, Finset.sum_const]
  omega

theorem nskDec_imeets {lim : Limits} {P : Program} {d B : ℕ} (E : SmEnv) {p : ℕ}
    (hB : (B : ℤ) ≤ lim.word) (hp : P[p]? = some h2q3nskDec)
    {code n out ptab : ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ} (hc : NskDecCtx μ r0 code n out ptab)
    (hsp1 : ptab+n ≤ lim.space) (hsp2 : out+n ≤ lim.space) (hsB : lim.space ≤ B)
    (hw : 5^(n+1) ≤ B) (hn : (n : ℤ) ≤ lim.word) :
    IMeets lim P p d [(code : ℤ),(n : ℤ),(out : ℤ),0,(ptab : ℤ)] μ r0 (150*n+60)
      fun ret μ' r' => ret = 0 ∧ μ' = nskDecMem μ code out n n ∧ r0 ⊆ r' ∧ m3cells out n ⊆ r' := by
  have hit := nskDec_iter E hc
  obtain ⟨p0, p1, p2, p4, p5, p6, pm, pr⟩ := nskDec_pre E (code := code) (n := n) (out := out)
    (ptab := ptab) (μ := μ) (r0 := r0)
  have hn6 : 5^(n+1) = 5*5^n := by ring
  have h5n : 1 ≤ 5^n := Nat.one_le_pow _ _ (by omega)
  refine (m3proc3_imeets (d := d) E hB h2q3nskDecPre h2q3nskDecPost h2q3nskDecBody 5 (v 1) n
    [code, n, out, 0, ptab] μ r0 hp ?_ ?_ ?_ ?_ ?_ hn).mono (nskDec_cost E _ n) ?_
  · simp only [smOk, h2q3nskDecPre, Sm.ok, Sm.step_set', slRok, slEv, m3init, and_true]
  · simp [h2q3nskDecBody, h2q3m3DecSegA, Sm.dest]
  · intro j hj
    obtain ⟨h0, h1, -⟩ := hit j hj
    simp [slRok, slEv, h1]
  · intro j hj
    exact nskDec_bodyok E hc j hj _ (hit j hj.le) hsp1 hsp2 hsB hw
  · obtain ⟨h0, h1, h2, h4, h5, h6, hm, hr, hcl⟩ := hit n le_rfl
    generalize smIter E h2q3nskDecBody 5 (smRun E h2q3nskDecPre (m3init [code, n, out, 0, ptab] μ r0)) n = s at *
    simp only [smOk, h2q3nskDecPost, Sm.ok, Sm.step_set', slRok, slEv, h6, and_true]
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨h0, h1', h2', h4', h5', h6', hm, hr, hcl⟩ := hit n le_rfl
    obtain ⟨q1, q2, q3⟩ := nskDec_post E (smIter E h2q3nskDecBody 5 (smRun E h2q3nskDecPre (m3init [code, n, out, 0, ptab] μ r0)) n)
    simp only [m3fin] at h1 h2 h3
    rw [q1, h6'] at h1
    rw [q2, hm] at h2
    rw [q3] at h3
    refine ⟨?_, h2, hr.trans h3, ?_⟩
    · rw [h1, Nat.sub_self]; simp
    · intro z hz
      apply h3; apply hcl
      simp only [m3cells, Set.mem_setOf_eq] at hz ⊢
      rw [show out+n-n = out by omega]; exact hz

theorem nskDecMem_out (μ : ℕ → ℤ) (code out n z : ℕ) (hz : z < out ∨ out+n ≤ z) :
    nskDecMem μ code out n n z = μ z := by
  simp only [nskDecMem]; rw [if_neg (by omega)]

theorem nskDecMem_in (μ : ℕ → ℤ) (code out n i : ℕ) (hi : i < n) :
    nskDecMem μ code out n n (out+i) = (((code/5^i)%5 : ℕ) : ℤ) := by
  simp only [nskDecMem]; rw [if_pos ⟨by omega, by omega⟩]; simp

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabDefs` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables: the explicit values of the native parts

Everything here is pure `ℕ`/`ℤ` and computable (except `wbJof`/`wbChCo`, which read the subset
visitor `selectorSubsetSequence`). The native parts of `FrontierL2_Build_BKVecOuterTabParts` are
specified with these functions. The math parts of `FrontierL2_Build_BKVecOuterTabMath` connect them
to `l2wbvoVal`.

## Sites

There are `n = 2k` sites `p < 2k`: `p < k` is `inl p` (normal), `p ≥ k` is `inr (p-k)` (opposite),
as in `finSumFinEquiv` and `l2wKeyCode`. For an axis `opp`, a start `t < k` and a width `W`, site
`p` is a window site iff it lies on axis `opp` and its window index `wbJx k t p = (q+k-t)%k` (`q`
its axis position) is `< W`. A rare set is a predicate `J` on window indices. The class
`wbCls … p` of a site is
* `0`/`1`: outside, normal/opposite;
* `2`/`3`: window, not in `J`, normal/opposite;
* `4`/`5`: window, in `J`, normal/opposite.

Per class: input radix `wbRin` (letters read), output radix `wbRout`, emit radix `wbReS` (label
digits of an anchor), letter offset `wbLo`, and the mode matrix `wbMat c o d` (output `o`, input
digit `d`, letter `wbLo c+d`). The output digit of an outside site is the label code `b₁+2b₂`; of a
window site the pair bit.

## The per-`J` pipeline (all mixed radix, little endian, `wbDig`)

1. **fill** `wbFillG`: the dense array over the restricted letters; entry `j` has letters
   `ℓ_p = lo_p+dig_p(j)`, is `R (Σ_p ℓ_p·ω_p)` (`ω` the base-12 outer index weights) if the rare
   count on axis `opp` is `≤ rem` and `t` is the least start whose window count is `≤ rem·W/k`
   (`wbOwnerOk`), and `0` otherwise.
2. **Yates** `wbYates`: `Y(i) = Σ_j Π_p A_p(dig_s(i,p), dig_r(j,p))·X(j)`.
3. **emit**: for every emit index `u` (digits `δ_p < e_p`), write `wbSgnG … u · Y(wbLin … ym u)` at
   `b0+stride·wbLin … cm u`. `wbLin … cm u` is the key code of the anchor with digits `δ`.

`wbVal k W opp t rem J R u` is the emitted value.
-/

namespace APSPResearch
namespace Frontier

open Finset

/-! ## Mixed radix -/

/-- Prefix product `Π_{q<p} R q`. -/
def wbPre (R : ℕ → ℕ) (p : ℕ) : ℕ := ∏ q ∈ range p, R q

/-- Digit `p` of `i` in the mixed radix `R`. -/
def wbDig (R : ℕ → ℕ) (i p : ℕ) : ℕ := i/wbPre R p%R p

/-- A linear form of the digits: `Σ_{p<n} dig_R(u,p)·w p`. -/
def wbLin (n : ℕ) (R w : ℕ → ℕ) (u : ℕ) : ℕ := ∑ p ∈ range n, wbDig R u p*w p

/-- The sign of the flagged digits: `Π_{p<n, sg p = 1} (-1)^{[dig_R(u,p) = 1]}`. -/
def wbSgnG (n : ℕ) (R sg : ℕ → ℕ) (u : ℕ) : ℤ :=
  ∏ p ∈ range n, if sg p = 1 ∧ wbDig R u p = 1 then -1 else 1

/-- The generic mixed-radix Yates transform (mode products at every site). -/
def wbYates (n : ℕ) (r s : ℕ → ℕ) (A : ℕ → ℕ → ℕ → ℤ) (X : ℕ → ℤ) (i : ℕ) : ℤ :=
  ∑ j ∈ range (wbPre r n), (∏ p ∈ range n, A p (wbDig s i p) (wbDig r j p))*X j

/-- The size of the Yates array after `m` stages (sites `< m` transformed). -/
def wbYSz (n : ℕ) (r s : ℕ → ℕ) (m : ℕ) : ℕ := wbPre s m*∏ p ∈ Ico m n, r p

/-- The offset of the final Yates array when the stages are laid out one after another. -/
def wbYOut (n : ℕ) (r s : ℕ → ℕ) : ℕ := ∑ m ∈ range n, wbYSz n r s m

/-- All the Yates arrays, the input included. -/
def wbYSpan (n : ℕ) (r s : ℕ → ℕ) : ℕ := wbYOut n r s+wbPre s n

/-- The work of the Yates stages: stage `m` reads `r_m` words per output word. -/
def wbYCost (n : ℕ) (r s : ℕ → ℕ) : ℕ := ∑ m ∈ range n, wbPre s (m+1)*∏ p ∈ Ico m n, r p

/-! ## Sites and classes -/

/-- The axis position of site `p < 2k`. -/
def wbAxQ (k p : ℕ) : ℕ := if p < k then p else p-k

/-- The window index of site `p` for start `t`. -/
def wbJx (k t p : ℕ) : ℕ := (wbAxQ k p+k-t)%k

/-- Site `p` is a window site of `(opp, t)`. -/
def wbInWin (k W : ℕ) (opp : Bool) (t p : ℕ) : Bool :=
  (decide (k ≤ p) == opp) && decide (wbJx k t p < W)

/-- The class of site `p` (see the module doc). -/
def wbCls (k W : ℕ) (opp : Bool) (t : ℕ) (J : ℕ → Bool) (p : ℕ) : ℕ :=
  (if wbInWin k W opp t p then (if J (wbJx k t p) then 4 else 2) else 0)+(if p < k then 0 else 1)

/-- Input radix of a class. -/
def wbRin (c : ℕ) : ℕ := if c = 0 then 4 else if c = 1 then 3 else if c < 4 then 2 else 1

/-- Output radix of a class. -/
def wbRout (c : ℕ) : ℕ := if c < 2 then 4 else if c < 4 then 2 else 1

/-- Letter offset of a class (the rare letter on `J`). -/
def wbLo (c : ℕ) : ℕ := if c = 4 then 3 else if c = 5 then 2 else 0

/-- The mode matrix of a class: output digit `o`, input digit `d` (letter `wbLo c+d`). -/
def wbMat (c o d : ℕ) : ℤ :=
  let e : ℕ → ℤ := fun a => if d = a then 1 else 0
  if c = 0 then (if o = 0 then e 0+e 3 else if o = 1 then e 1-e 3 else if o = 2 then e 0 else e 1)
  else if c = 1 then
    (if o = 0 then e 0+e 1 else if o = 1 then e 0+e 1-e 2 else if o = 2 then e 0-e 1 else e 0-e 1+e 2)
  else if c = 2 then e o
  else if c = 3 then (if o = 0 then e 0+e 1 else e 0-e 1)
  else if c = 4 then 1 else -1

/-- The six matrices as a list: entry `16c+4o+d` is `wbMat c o d`. -/
def wbMatList : List ℤ := (List.range 96).map fun i => wbMat (i/16) (i%16/4) (i%4)

/-- The weight of a letter of site `p` in the outer index `l2wbvOuterIdx`. -/
def wbOmega (k p : ℕ) : ℕ := if p < k then 3*12^p else 12^(p-k)

/-- Emit radix of site `p`: the pair bit on the window, the full label outside. -/
def wbReS (k W : ℕ) (opp : Bool) (t p : ℕ) : ℕ := if wbInWin k W opp t p then 2 else 4

/-- Key code multiplier of site `p`: the pair bit of an opposite window site is the high label bit. -/
def wbCmS (k W : ℕ) (opp : Bool) (t p : ℕ) : ℕ := (if wbInWin k W opp t p ∧ k ≤ p then 2 else 1)*4^p

/-- Yates output multiplier of site `p` (`0` on `J`). -/
def wbYm (k W : ℕ) (opp : Bool) (t : ℕ) (J : ℕ → Bool) (p : ℕ) : ℕ :=
  if 4 ≤ wbCls k W opp t J p then 0 else wbPre (fun q => wbRout (wbCls k W opp t J q)) p

/-- Sign flag of site `p` (`1` on `J`). -/
def wbSg (k W : ℕ) (opp : Bool) (t : ℕ) (J : ℕ → Bool) (p : ℕ) : ℕ :=
  if 4 ≤ wbCls k W opp t J p then 1 else 0

/-- The number of emitted words of `(opp, t)` (`2^{4k-W}`). -/
def wbE (k W : ℕ) (opp : Bool) (t : ℕ) : ℕ := wbPre (wbReS k W opp t) (2*k)

/-- The key code of emit index `u`. -/
def wbCode (k W : ℕ) (opp : Bool) (t u : ℕ) : ℕ := wbLin (2*k) (wbReS k W opp t) (wbCmS k W opp t) u

/-! ## The fill -/

/-- The window count of start `s`. -/
def wbWinCnt (k W : ℕ) (ρ : ℕ → Bool) (s : ℕ) : ℕ := ∑ j ∈ range W, if ρ ((s+j)%k) then 1 else 0

/-- The rare vector `ρ` (axis positions `< k`) has total count `≤ rem` and owner `t`: `t` is the
least start whose window count is `≤ rem·W/k`. -/
def wbOwnerOk (k W t rem : ℕ) (ρ : ℕ → Bool) : Bool :=
  decide ((∑ q ∈ range k, if ρ q then 1 else 0) ≤ rem) && decide (wbWinCnt k W ρ t ≤ rem*W/k) &&
    decide (∀ s < t, rem*W/k < wbWinCnt k W ρ s)

/-- The letter sum `Σ_p (lo_p+dig_r(j,p))·ω_p` of fill entry `j`. -/
def wbLsum (n : ℕ) (r lo ω : ℕ → ℕ) (j : ℕ) : ℕ := ∑ p ∈ range n, (lo p+wbDig r j p)*ω p

/-- Fill entry `j`: the letters `ℓ_p = lo_p+dig_r(j,p)`, rare letters `rl` at sites `off+q`, and the
read `R (wbLsum …)` if the owner check passes. -/
def wbFillG (n k W t rem off rl : ℕ) (r lo ω : ℕ → ℕ) (R : ℕ → ℤ) (j : ℕ) : ℤ :=
  if wbOwnerOk k W t rem (fun q => decide (lo (q+off)+wbDig r j (q+off) = rl)) then R (wbLsum n r lo ω j)
  else 0

/-- The emitted value of emit index `u` for rare set `J`. `R` reads the cyclic data by outer index. -/
def wbVal (k W : ℕ) (opp : Bool) (t rem : ℕ) (J : ℕ → Bool) (R : ℕ → ℤ) (u : ℕ) : ℤ :=
  let cls := wbCls k W opp t J
  wbSgnG (2*k) (wbReS k W opp t) (wbSg k W opp t J) u *
    wbYates (2*k) (fun p => wbRin (cls p)) (fun p => wbRout (cls p)) (fun p => wbMat (cls p))
      (wbFillG (2*k) k W t rem (if opp then k else 0) (if opp then 2 else 3) (fun p => wbRin (cls p))
        (fun p => wbLo (cls p)) (wbOmega k) R)
      (wbLin (2*k) (wbReS k W opp t) (wbYm k W opp t J) u)

/-! ## Visitors -/

/-- The coordinates of subset `g` of size `a` of `[0, S)` (the fixed-size visitor's order). -/
noncomputable def wbChCo (S a g : ℕ) : ℕ → ℕ :=
  if h : a ≤ S then (selectorSubsetSequence h g).coords else fun _ => 0

/-- Rare set `q` of size `j` of the window `[0, W)`, as a predicate on window indices. -/
noncomputable def wbJof (W j q : ℕ) (x : ℕ) : Bool :=
  decide (∃ i ∈ range j, wbChCo W j q i = x)

/-- The number of channel coordinates on the normal half `[0, M)`. -/
def wbCntN (M nA : ℕ) (co : ℕ → ℕ) : ℕ := ((range nA).filter fun i => co i < M).card

/-- The channel mask `Σ 2^{co i}`. -/
def wbChMask (nA : ℕ) (co : ℕ → ℕ) : ℕ := ∑ i ∈ range nA, 2^co i

/-- The opposite axis of a channel with `nN` normal and `nO` opposite sites (`selectorLowCyclicChannelAxis`). -/
def wbOpp (side : Bool) (nN nO : ℕ) : Bool := if side then decide (nO < nN) else decide (nN < nO)

/-- The budget of a channel (`l2wbvoRem`). -/
def wbRemOf (M nN nO : ℕ) : ℕ := M/2-max nN nO

/-- The opposite axis of the channel with coordinates `co`. -/
def wbChOpp (M : ℕ) (side : Bool) (nA : ℕ) (co : ℕ → ℕ) : Bool :=
  wbOpp side (wbCntN M nA co) (nA-wbCntN M nA co)

/-- The budget of the channel with coordinates `co`. -/
def wbChRem (M nA : ℕ) (co : ℕ → ℕ) : ℕ := wbRemOf M (wbCntN M nA co) (nA-wbCntN M nA co)

/-! ## Sizes and lines -/

/-- `2^{4k-W}` as in the Yates line. -/
def wbQ (k W : ℕ) : ℕ := 4^(2*k)/2^W

/-- The ball `Σ_{j ≤ cap} C(W, j)`. -/
def wbBall (W cap : ℕ) : ℕ := l2wcPre W (cap+1)

/-- The Yates line in the naturals (`l2wbvYatesLine`). -/
def wbLine (M k W cut : ℕ) : ℕ :=
  k*2*(wbQ k W+1)*(∑ a ∈ range cut, (2*M).choose a*wbBall W ((M-a)/2*W/k))*cut*(2*k+1)

/-- Arena of one rare set: site table (`32·2k`), digits (`2k`), fill and Yates arrays. -/
def wbArD (k : ℕ) : ℕ := 70*k+8+(2*k+1)*16^k

/-- Arena of one `(t, deg)`: rare-set coordinates and flags, then `wbArD`. -/
def wbArC (k W : ℕ) : ℕ := 2*W+4+wbArD k

/-- Arena of the channel visitor: channel coordinates, then `wbArC`. -/
def wbArA (M k W : ℕ) : ℕ := 2*M+4+wbArC k W

/-- The words of the context record (at `cx`, the matrices follow at `cx+32`). -/
def wbCxList (M k W cut sh u0 : ℕ) (side : Bool) (rb tbl a : ℕ) : List ℤ :=
  [(M : ℤ),(k : ℤ),(W : ℤ),(cut : ℤ),(sh : ℤ),(u0 : ℤ),(if side then 1 else 0),(rb : ℤ),(tbl : ℤ),
    (a : ℤ),((4^(2*k) : ℕ) : ℤ),((2^W : ℕ) : ℤ),((4^M : ℕ) : ℤ),((M/2 : ℕ) : ℤ),((2*M : ℕ) : ℤ)]

/-! ## Sites of the window types -/

/-- The site number of `i : Fin k ⊕ Fin k` (`inl q ↦ q`, `inr q ↦ k+q`). -/
def wbSiteP {k : ℕ} : Fin k ⊕ Fin k → ℕ := Sum.elim (fun q => q.val) (fun q => k+q.val)

/-- The emit index of a key `κ`: the pair bit on the window, the label code `b₁+2b₂` outside. -/
def wbEmitIdx (k W : ℕ) (opp : Bool) (t : ℕ) (κ : Fin k ⊕ Fin k → Bool × Bool) : ℕ :=
  ∑ i : Fin (k+k), (if wbInWin k W opp t i.val then
      (if lowWindowMixedPair κ (finSumFinEquiv.symm i) then 1 else 0)
    else (if (κ (finSumFinEquiv.symm i)).1 then 1 else 0)+(if (κ (finSumFinEquiv.symm i)).2 then 2 else 0))*
    wbPre (wbReS k W opp t) i.val

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabParts` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables: the native parts of `frontierL2WBVO_tables`

The tables procedure (`frontierL2WBVO_tables_of_parts`, file `…OuterTabGlue`) is the entry
`[lay, rb, w, rank₀, e] ↦ e`:
```
v5 := call pre [lay, rb, w, rank₀, e] ; v6 := call all [v5] ; return v4
```
The levels below are nested procedures; each `…_of` part builds a level from the one below it.
Frames are lower-only where a procedure scribbles: a level with arena `a` promises the cells below
`a` (minus the table cells it writes) and the cells from `a+arena` on.

| part | frame | content | size |
|---|---|---|---|
| `frontierL2WBVO_pre` (A1) | `[lay, rb, w, rank₀, e] ↦ cx` | constants, header at `e`, `itab`, context record `cx`, matrices | M–L |
| `frontierL2WBVO_all_of` (A2) | `[cx]` | graded channel visitor, calls `ch` with rank `g·sh+u0` | M |
| `frontierL2WBVO_ch_of` (B) | `[cx, co, nA, rank, a]` | mask, axis, budget of a channel; loops `t < k`, `deg < cut` | M |
| `frontierL2WBVO_TD_of` (C) | `[k, W, of, t, rem, mt, rbase, mul, b00, stride, a]` | cap, graded rare-set visitor, flags, calls `J` | M |
| `frontierL2WBVO_J_of` (Dg) | `[k, W, of, t, rem, cap, jf, mt, rbase, mul, b0, stride, a]` | sites, fill, Yates, emit | M |
| `frontierL2WBVO_sites` (D0) | `[k, W, of, t, jf, mt, st]` | the site table (`WBSiteTabAt`) | S–M |
| `frontierL2WBVO_fill` (D1) | `[st, n, k, W, t, rem, cap, off, rl, rbase, mul, dg, out]` | odometer, owner check, root read | M–L |
| `frontierL2WBVO_yates` (D2) | `[st, n, inB] ↦ out` | generic mixed-radix Yates, stages laid out in a row | M–L |
| `frontierL2WBVO_emit` (D3) | `[st, n, Y, b0, stride, dg]` | odometer over the emit digits, signed writes | M |

The site table at `st` has stride `16`: `[r, s, e, lo, ω, cm, ym, sg, mp]` (input, output and emit
radix, letter offset, outer index weight, key code multiplier, Yates output multiplier, sign flag,
matrix pointer). The matrices (`wbMatList`, 96 words) sit at `mt = cx+32`.

Per rare set (Dg), arena `a`: site table `[a, a+32k)`, digits `[a+32k, a+34k)`, fill at `a+34k`,
the Yates arrays after it (`wbYSpan`), all within `wbArD k`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## Memory formats -/

/-- The 96 matrix words at `mt`. -/
def WBMatAt (mem : ℕ → ℤ) (live : Set ℤ) (mt : ℕ) : Prop :=
  ∀ i < 96, mem (mt+i) = wbMatList.getD i 0 ∧ ((mt+i : ℕ) : ℤ) ∈ live

/-- The site table of `(k, W, opp, t, J)` at `st` (stride 16, words `0..8` of each site). -/
def WBSiteTabAt (mem : ℕ → ℤ) (live : Set ℤ) (st k W : ℕ) (opp : Bool) (t : ℕ) (J : ℕ → Bool)
    (mt : ℕ) : Prop :=
  ∀ p < 2*k, (∀ i < 9, ((st+16*p+i : ℕ) : ℤ) ∈ live) ∧
    mem (st+16*p) = (wbRin (wbCls k W opp t J p) : ℤ) ∧
    mem (st+16*p+1) = (wbRout (wbCls k W opp t J p) : ℤ) ∧
    mem (st+16*p+2) = (wbReS k W opp t p : ℤ) ∧
    mem (st+16*p+3) = (wbLo (wbCls k W opp t J p) : ℤ) ∧
    mem (st+16*p+4) = (wbOmega k p : ℤ) ∧
    mem (st+16*p+5) = (wbCmS k W opp t p : ℤ) ∧
    mem (st+16*p+6) = (wbYm k W opp t J p : ℤ) ∧
    mem (st+16*p+7) = (wbSg k W opp t J p : ℤ) ∧
    mem (st+16*p+8) = ((mt+16*wbCls k W opp t J p : ℕ) : ℤ)

/-- The word need of the lower parts for data bounded by `Bd`. -/
def wbWord (k Bd : ℕ) : ℕ := 16^(k+1)*(Bd+1)+2^17*(k+1)

/-- The table cell of `(rank, t, code, deg, c)`. -/
def wbCell (tbl k cut W rank t code deg c : ℕ) : ℕ :=
  tbl+l2wbvoIdx k (4^(2*k)) cut (2^W) rank t code deg+c

/-! ## D0: the site table -/

/-- (D0) `[k, W, of, t, jf, mt, st]`: the site table of the flags `J` at `jf`. -/
structure WBSites where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (k W t jf mt st : ℕ) (opp : Bool)
      (J : ℕ → Bool),
    1 ≤ k → W ≤ k → t < k →
    (∀ j < W, mem (jf+j) = if J j then 1 else 0) → oracleLightDenseSpan live jf W → jf+W ≤ st →
    st+32*k ≤ lim.space → mt+96 ≤ lim.space → d+depth ≤ lim.depth → (lim.space : ℤ) ≤ lim.word →
    ((16^(k+1) : ℕ) : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d [(k : ℤ),(W : ℤ),(if opp then 1 else 0),(t : ℤ),(jf : ℤ),(mt : ℤ),(st : ℤ)]
      mem live (C*(k+1)) fun _ μ' live' => live ⊆ live' ∧
        (∀ z, (z < st ∨ st+32*k ≤ z) → μ' z = mem z) ∧ WBSiteTabAt μ' live' st k W opp t J mt

/-! ## D1: the fill -/

/-- (D1) `[st, n, k, W, t, rem, cap, off, rl, rbase, mul, dg, out]`: the dense fill
`wbFillG` at `out` (digits scratch at `dg`). The site table provides `r`, `lo`, `ω`. -/
structure WBFill where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (mem : ℕ → ℤ) (live : Set ℤ)
      (st n k W t rem cap off rl rbase mul dg out Bd : ℕ) (r lo ω : ℕ → ℕ),
    (∀ p < n, mem (st+16*p) = r p ∧ mem (st+16*p+3) = lo p ∧ mem (st+16*p+4) = ω p ∧
      ((st+16*p : ℕ) : ℤ) ∈ live ∧ ((st+16*p+3 : ℕ) : ℤ) ∈ live ∧ ((st+16*p+4 : ℕ) : ℤ) ∈ live ∧
      1 ≤ r p ∧ r p ≤ 4) →
    1 ≤ mul → (∀ p < n, lo p ≤ 4) →
    1 ≤ k → W ≤ k → t < k → off+k ≤ n → rem ≤ k → cap = rem*W/k →
    (∀ j < wbPre r n, ((rbase+wbLsum n r lo ω j*mul : ℕ) : ℤ) ∈ live ∧
      rbase+wbLsum n r lo ω j*mul < dg ∧ |mem (rbase+wbLsum n r lo ω j*mul)| ≤ Bd) →
    st+16*n ≤ dg → dg+n ≤ out → out+wbPre r n ≤ lim.space →
    d+depth ≤ lim.depth → (lim.space : ℤ) ≤ lim.word → ((Bd+rl+2^16*(n+1) : ℕ) : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d [(st : ℤ),(n : ℤ),(k : ℤ),(W : ℤ),(t : ℤ),(rem : ℤ),(cap : ℤ),(off : ℤ),
        (rl : ℤ),(rbase : ℤ),(mul : ℤ),(dg : ℤ),(out : ℤ)]
      mem live (C*((wbPre r n+1)*(n+1)*(W+1))) fun _ μ' live' => live ⊆ live' ∧
        (∀ z, (z < dg ∨ out+wbPre r n ≤ z) → μ' z = mem z) ∧
        oracleLightDenseSpan live' out (wbPre r n) ∧
        ∀ j < wbPre r n, μ' (out+j) = wbFillG n k W t rem off rl r lo ω (fun L => mem (rbase+L*mul)) j

/-! ## D2: the Yates transform -/

/-- (D2) `[st, n, inB] ↦ out`: the mixed-radix Yates transform of the array at `inB` (radices `r`
in, `s` out, matrices at `mp p`, all from the site table). Stage `m` is written right after stage
`m-1`; the result is at `out = inB+wbYOut`. -/
structure WBYates where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (st n inB B : ℕ) (r s mp : ℕ → ℕ)
      (A : ℕ → ℕ → ℕ → ℤ) (X : ℕ → ℤ),
    (∀ p < n, mem (st+16*p) = r p ∧ mem (st+16*p+1) = s p ∧ mem (st+16*p+8) = mp p ∧
      ((st+16*p : ℕ) : ℤ) ∈ live ∧ ((st+16*p+1 : ℕ) : ℤ) ∈ live ∧ ((st+16*p+8 : ℕ) : ℤ) ∈ live ∧
      1 ≤ r p ∧ r p ≤ 4 ∧ 1 ≤ s p ∧ s p ≤ 4) →
    (∀ p < n, mp p+16 ≤ inB ∧ ∀ o < s p, ∀ c < r p, mem (mp p+4*o+c) = A p o c ∧
      ((mp p+4*o+c : ℕ) : ℤ) ∈ live ∧ |A p o c| ≤ 1) →
    (∀ j < wbPre r n, mem (inB+j) = X j ∧ |X j| ≤ B) → oracleLightDenseSpan live inB (wbPre r n) →
    st+16*n ≤ inB → inB+wbYSpan n r s ≤ lim.space →
    d+depth ≤ lim.depth → (lim.space : ℤ) ≤ lim.word → ((4^n*B+64 : ℕ) : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d [(st : ℤ),(n : ℤ),(inB : ℤ)] mem live (C*(wbYCost n r s+(n+1)^2))
      fun ret μ' live' => ret = ((inB+wbYOut n r s : ℕ) : ℤ) ∧ live ⊆ live' ∧
        (∀ z, (z < inB+wbPre r n ∨ inB+wbYSpan n r s ≤ z) → μ' z = mem z) ∧
        oracleLightDenseSpan live' (inB+wbYOut n r s) (wbPre s n) ∧
        ∀ i < wbPre s n, μ' (inB+wbYOut n r s+i) = wbYates n r s A X i

/-! ## D3: the emit -/

/-- (D3) `[st, n, Y, b0, stride, dg]`: for every emit index `u` (radices `e`), write
`wbSgnG … u · Y[wbLin … ym u]` at `b0+stride·wbLin … cm u` (digits scratch at `dg`). -/
structure WBEmit where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (st n Y b0 stride dg : ℕ)
      (e cm ym sg : ℕ → ℕ),
    (∀ p < n, mem (st+16*p+2) = e p ∧ mem (st+16*p+5) = cm p ∧ mem (st+16*p+6) = ym p ∧
      mem (st+16*p+7) = sg p ∧ (∀ i < 8, 2 ≤ i → ((st+16*p+i : ℕ) : ℤ) ∈ live) ∧
      1 ≤ e p ∧ e p ≤ 4) →
    (∀ u < wbPre e n, b0+stride*wbLin n e cm u < st) → 1 ≤ stride →
    (∀ u < wbPre e n, ∀ u' < wbPre e n, wbLin n e cm u = wbLin n e cm u' → u = u') →
    (∀ u < wbPre e n, ((Y+wbLin n e ym u : ℕ) : ℤ) ∈ live ∧ dg+n ≤ Y+wbLin n e ym u ∧
      Y+wbLin n e ym u < lim.space ∧ |mem (Y+wbLin n e ym u)| ≤ lim.word) →
    st+16*n ≤ dg → dg+n ≤ lim.space →
    d+depth ≤ lim.depth → (lim.space : ℤ) ≤ lim.word → ((2^16*(n+1) : ℕ) : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d [(st : ℤ),(n : ℤ),(Y : ℤ),(b0 : ℤ),(stride : ℤ),(dg : ℤ)] mem live
      (C*((wbPre e n+1)*(n+1))) fun _ μ' live' => live ⊆ live' ∧
        (∀ z, ((z < dg ∧ ∀ u < wbPre e n, z ≠ b0+stride*wbLin n e cm u) ∨ dg+n ≤ z) → μ' z = mem z) ∧
        ∀ u < wbPre e n, ((b0+stride*wbLin n e cm u : ℕ) : ℤ) ∈ live' ∧
          μ' (b0+stride*wbLin n e cm u) = wbSgnG n e sg u*mem (Y+wbLin n e ym u)

/-! ## Dg: one rare set -/

/-- (Dg) `[k, W, of, t, rem, cap, jf, mt, rbase, mul, b0, stride, a]`: the emitted values of the
rare set `J` (flags at `jf`) at `b0+stride·code`. The data is `L ↦ mem (rbase+L·mul)`. -/
structure WBJ where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (mem : ℕ → ℤ) (live : Set ℤ)
      (k W t rem cap jf mt rbase mul b0 stride a Bd : ℕ) (opp : Bool) (J : ℕ → Bool),
    1 ≤ k → 5*W ≤ k → t < k → rem ≤ k → cap = rem*W/k →
    (∀ j < W, mem (jf+j) = if J j then 1 else 0) → oracleLightDenseSpan live jf W →
    WBMatAt mem live mt →
    1 ≤ mul → (∀ L < 12^k, ((rbase+L*mul : ℕ) : ℤ) ∈ live ∧ |mem (rbase+L*mul)| ≤ Bd ∧ rbase+L*mul < a) →
    1 ≤ stride → (∀ code < 4^(2*k), b0+stride*code < a) → jf+W ≤ a → mt+96 ≤ a →
    a+wbArD k ≤ lim.space → d+depth ≤ lim.depth → (lim.space : ℤ) ≤ lim.word →
    ((wbWord k Bd : ℕ) : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d [(k : ℤ),(W : ℤ),(if opp then 1 else 0),(t : ℤ),(rem : ℤ),(cap : ℤ),
        (jf : ℤ),(mt : ℤ),(rbase : ℤ),(mul : ℤ),(b0 : ℤ),(stride : ℤ),(a : ℤ)]
      mem live (C*((wbQ k W+1)*(2*k+1))) fun _ μ' live' => live ⊆ live' ∧
        (∀ z, ((z < a ∧ ∀ code < 4^(2*k), z ≠ b0+stride*code) ∨ a+wbArD k ≤ z) → μ' z = mem z) ∧
        ∀ u < wbE k W opp t, ((b0+stride*wbCode k W opp t u : ℕ) : ℤ) ∈ live' ∧
          μ' (b0+stride*wbCode k W opp t u) = wbVal k W opp t rem J (fun L => mem (rbase+L*mul)) u

/-! ## C: one `(t, deg)` -/

/-- (C) `[k, W, of, t, rem, mt, rbase, mul, b00, stride, a]`: every rare set `J` of size
`j ≤ rem·W/k` (graded, the visitor's order; number `c = pre W j+q`), emitted at
`b00+c+stride·code`. -/
structure WBTD where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (mem : ℕ → ℤ) (live : Set ℤ)
      (k W t rem mt rbase mul b00 stride a Bd : ℕ) (opp : Bool),
    1 ≤ k → 5*W ≤ k → t < k → rem ≤ k → WBMatAt mem live mt →
    1 ≤ mul → (∀ L < 12^k, ((rbase+L*mul : ℕ) : ℤ) ∈ live ∧ |mem (rbase+L*mul)| ≤ Bd ∧ rbase+L*mul < a) →
    2^W ≤ stride → (∀ code < 4^(2*k), ∀ c < 2^W, b00+c+stride*code < a) → mt+96 ≤ a →
    (∀ code < 4^(2*k), ∀ c < 2^W, ∀ i < 96, mt+i ≠ b00+c+stride*code) →
    (∀ L < 12^k, ∀ code < 4^(2*k), ∀ c < 2^W, rbase+L*mul ≠ b00+c+stride*code) →
    a+wbArC k W ≤ lim.space → d+depth ≤ lim.depth → (lim.space : ℤ) ≤ lim.word →
    ((wbWord k Bd : ℕ) : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d [(k : ℤ),(W : ℤ),(if opp then 1 else 0),(t : ℤ),(rem : ℤ),(mt : ℤ),
        (rbase : ℤ),(mul : ℤ),(b00 : ℤ),(stride : ℤ),(a : ℤ)]
      mem live (C*(wbBall W (rem*W/k)*(wbQ k W+1)*(2*k+1))) fun _ μ' live' => live ⊆ live' ∧
        (∀ z, ((z < a ∧ ∀ code < 4^(2*k), ∀ c < 2^W, z ≠ b00+c+stride*code) ∨ a+wbArC k W ≤ z) →
          μ' z = mem z) ∧
        ∀ j ≤ rem*W/k, ∀ q < W.choose j, ∀ u < wbE k W opp t,
          ((b00+(l2wcPre W j+q)+stride*wbCode k W opp t u : ℕ) : ℤ) ∈ live' ∧
          μ' (b00+(l2wcPre W j+q)+stride*wbCode k W opp t u) =
            wbVal k W opp t rem (wbJof W j q) (fun L => mem (rbase+L*mul)) u

/-! ## B: one channel -/

/-- The block of the table of one rank. -/
def wbBlk (k cut W : ℕ) : ℕ := k*4^(2*k)*cut*2^W

/-- (B) `[cx, co, nA, rank, a]`: the channel with the `nA` coordinates at `co` (sites `< 2M`, the
graded site order): mask, axis and budget, then every `t < k`, `deg < cut`. The table cells of
`rank` lie in `[tbl+rank·blk, tbl+(rank+1)·blk)`. -/
structure WBCh where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (mem : ℕ → ℤ) (live : Set ℤ)
      (cx co nA rank a M k W cut sh u0 rb tbl aA Bd : ℕ) (side : Bool) (cof : ℕ → ℕ),
    Seg mem cx (wbCxList M k W cut sh u0 side rb tbl aA) → oracleLightDenseSpan live cx 15 →
    WBMatAt mem live (cx+32) →
    1 ≤ M → M+1 ≤ k → 5*W ≤ k → 1 ≤ cut → cut ≤ 2*M+1 →
    (∀ i < 12^k*4^M*(2*M+1), ((rb+1+i : ℕ) : ℤ) ∈ live ∧ |mem (rb+1+i)| ≤ Bd) →
    rb+1+12^k*4^M*(2*M+1) ≤ cx → cx+128 ≤ tbl → tbl+(rank+1)*wbBlk k cut W ≤ co →
    nA ≤ 2*M → wbChMask nA cof < 4^M → co+nA ≤ a →
    (∀ i < nA, mem (co+i) = cof i ∧ cof i < 2*M ∧ ((co+i : ℕ) : ℤ) ∈ live) →
    a+wbArC k W ≤ lim.space → d+depth ≤ lim.depth → (lim.space : ℤ) ≤ lim.word →
    ((wbWord k Bd : ℕ) : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d [(cx : ℤ),(co : ℤ),(nA : ℤ),(rank : ℤ),(a : ℤ)] mem live
      (C*(k*cut*wbBall W (wbChRem M nA cof*W/k)*(wbQ k W+1)*(2*k+1)+(M+1)^2))
      fun _ μ' live' => live ⊆ live' ∧
        (∀ z, (z < tbl+rank*wbBlk k cut W ∨ (tbl+(rank+1)*wbBlk k cut W ≤ z ∧ z < a) ∨
          a+wbArC k W ≤ z) → μ' z = mem z) ∧
        ∀ t < k, ∀ deg < cut, ∀ j ≤ wbChRem M nA cof*W/k, ∀ q < W.choose j,
          ∀ u < wbE k W (wbChOpp M side nA cof) t,
            ((wbCell tbl k cut W rank t (wbCode k W (wbChOpp M side nA cof) t u) deg (l2wcPre W j+q) : ℕ) : ℤ)
              ∈ live' ∧
            μ' (wbCell tbl k cut W rank t (wbCode k W (wbChOpp M side nA cof) t u) deg (l2wcPre W j+q)) =
              wbVal k W (wbChOpp M side nA cof) t (wbChRem M nA cof) (wbJof W j q)
                (fun L => mem (rb+1+((L*4^M+wbChMask nA cof)*(2*M+1)+deg))) u

/-! ## A2: all channels -/

/-- (A2) `[cx]`: every channel `g < C(2M, a')` of size `a' < cut` (the visitor's order), with rank
`(pre a'+g)·sh+u0`. Coordinates at the arena start `aA`. -/
structure WBAll where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (mem : ℕ → ℤ) (live : Set ℤ)
      (cx M k W cut sh u0 rb tbl aA Bd : ℕ) (side : Bool),
    Seg mem cx (wbCxList M k W cut sh u0 side rb tbl aA) → oracleLightDenseSpan live cx 15 →
    WBMatAt mem live (cx+32) →
    1 ≤ M → M+1 ≤ k → 5*W ≤ k → 1 ≤ cut → cut ≤ 2*M+1 → u0 < sh →
    (∀ i < 12^k*4^M*(2*M+1), ((rb+1+i : ℕ) : ℤ) ∈ live ∧ |mem (rb+1+i)| ≤ Bd) →
    rb+1+12^k*4^M*(2*M+1) ≤ cx → cx+128 ≤ tbl → tbl+l2wcPre (2*M) cut*sh*wbBlk k cut W ≤ aA →
    aA+wbArA M k W ≤ lim.space → d+depth ≤ lim.depth → (lim.space : ℤ) ≤ lim.word →
    ((wbWord k Bd : ℕ) : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d [(cx : ℤ)] mem live (C*(wbLine M k W cut+1))
      fun _ μ' live' => live ⊆ live' ∧
        (∀ z, (z < tbl ∨ aA+wbArA M k W ≤ z) → μ' z = mem z) ∧
        ∀ a' < cut, ∀ g < (2*M).choose a', ∀ t < k, ∀ deg < cut,
          ∀ j ≤ wbChRem M a' (wbChCo (2*M) a' g)*W/k, ∀ q < W.choose j,
          ∀ u < wbE k W (wbChOpp M side a' (wbChCo (2*M) a' g)) t,
            ((wbCell tbl k cut W ((l2wcPre (2*M) a'+g)*sh+u0) t
                (wbCode k W (wbChOpp M side a' (wbChCo (2*M) a' g)) t u) deg (l2wcPre W j+q) : ℕ) : ℤ) ∈ live' ∧
            μ' (wbCell tbl k cut W ((l2wcPre (2*M) a'+g)*sh+u0) t
                (wbCode k W (wbChOpp M side a' (wbChCo (2*M) a' g)) t u) deg (l2wcPre W j+q)) =
              wbVal k W (wbChOpp M side a' (wbChCo (2*M) a' g)) t (wbChRem M a' (wbChCo (2*M) a' g))
                (wbJof W j q)
                (fun L => mem (rb+1+((L*4^M+wbChMask a' (wbChCo (2*M) a' g))*(2*M+1)+deg))) u

/-! ## A1: the prelude -/

/-- (A1) `[lay, rb, w, rank₀, e] ↦ cx`: reads `M = sites/2`, `k`, `W`, `cut`, `sh`, `copies` (B1
header), computes `u0 = rank₀ % sh` and the side, writes the header `[f, tbl, itab, k, 4^{2k},
cut, 2^W]` at `e`, the inner sizes at `itab = e+7`, the context record at `cx = itab+M/2+1` and
the matrices at `cx+32`. Then `tbl = cx+128`, the arena `aA = tbl+copies·blk` and `f = aA+wbArA`. -/
structure WBPre (ps : PlanStage) where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  scratch : List ℕ → ℕ
  scratch_poly : ∃ s k : ℕ, ∀ pars, scratch pars ≤ polyBound s k pars
  word : List ℕ → ℕ
  word_poly : ∃ s k : ℕ, ∀ pars, word pars ≤ polyBound s k pars
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
      (source : ℕ → ℤ) (plan : Plan x hp) (gh : L2Ghost) (mem : ℕ → ℤ) (live : Set ℤ)
      (rb e rank₀ : ℕ) (w : ℤ),
    L2LaidAt ps lim x hp source plan gh mem live gh.lay → gh.lay+11 ≤ e →
    rank₀ < l2Copies x hp plan → 0 < outer x hp →
    d+depth ≤ lim.depth → e+scratch (foldedScratchOracleTask.pars x) ≤ lim.space →
    (lim.space : ℤ) ≤ lim.word → (word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d [(gh.lay : ℤ),(rb : ℤ),w,(rank₀ : ℤ),(e : ℤ)] mem live
      (C*((outer x hp+1)^3+l2wcPre (2*mid x hp) (selectorLowFullFoldCutoff (mid x hp))))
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
        aA+wbArA (mid x hp) (outer x hp) (l2Win x hp) ≤ e+scratch (foldedScratchOracleTask.pars x)

/-! ## The parts -/

/-- (D0, native S–M) -/
theorem frontierL2WBVO_sites : Nonempty WBSites := by
  sorry

/-- (D1, native M–L) -/
theorem frontierL2WBVO_fill : Nonempty WBFill := by
  sorry

/-- (D2, native M–L) -/
theorem frontierL2WBVO_yates : Nonempty WBYates := by
  sorry

/-- (D3, native M) -/
theorem frontierL2WBVO_emit : Nonempty WBEmit := by
  sorry

/-- (Dg, native M) One rare set from the four procedures and `wbm_costD`, `wbm_siteFacts`. -/
theorem frontierL2WBVO_J_of (D0 : WBSites) (D1 : WBFill) (D2 : WBYates) (D3 : WBEmit) : Nonempty WBJ := by
  sorry

/-- (C, native M) One `(t, deg)`: the graded rare-set visitor (`selectorSubset*` bodies, as in
`l2wc_chan_imeets`), the flags, one `J` call per rare set. -/
theorem frontierL2WBVO_TD_of (Dj : WBJ) : Nonempty WBTD := by
  sorry

/-- (B, native M) One channel: mask and counts, then the `(t, deg)` loops. -/
theorem frontierL2WBVO_ch_of (Ct : WBTD) : Nonempty WBCh := by
  sorry

/-- (A2, native M) The graded channel visitor (`l2wcTablesBody`/`l2wcChanBody` shape), uses
`wbm_rem_le` for the clock. -/
theorem frontierL2WBVO_all_of (B : WBCh) : Nonempty WBAll := by
  sorry

/-- (A1, native M–L) The prelude. -/
theorem frontierL2WBVO_pre (ps : PlanStage) : Nonempty (WBPre ps) := by
  sorry

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabMath` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables: the math parts

Pure facts used by the glue `frontierL2WBVO_tables_of_parts` and by the native parts.

| part | content | size |
|---|---|---|
| `wbm_params` | `1 ≤ M`, `M+1 ≤ k`, `5W ≤ k`, `1 ≤ cut ≤ 2M+1` for `0 < k` | S |
| `wbm_line` | `wbLine = l2wbvYatesLine` | **proved** |
| `wbm_line_ge` | the prelude clock fits in the Yates line | S |
| `wbm_rem_le` | a channel's budget is `≤ (M-a)/2` | **proved** |
| `wbm_decompC` | `c < ball ↦ (j, q)` | **proved** |
| `wbm_mat_abs`, `wbm_matList` | the matrices | S |
| `wbm_siteFacts` | the site radices, the letter sum, the key codes, the Yates index | M |
| `wbm_costD` | the clock and arena of one rare set | M |
| `wbm_yatesBound` | `|Yates| ≤ Πr·B` | S |
| `wbm_rootsBound` | every word of a roots table is a channel-root coefficient | M |
| `wbm_channel` | the channel of rank `(pre a'+g)·sh+u`: mask, axis, budget (cf. `l2wc_codeOf_eq`) | M |
| `wbm_coord` | the rare set of coordinate `pre W j+q` (`selectorSubsetPackedRoute_mem_coords`) | M |
| `wbm_anchorBits` | an anchor has its non-pair bits false on the window | S |
| `wbm_anchor` | the emit index of an anchor: in range, key code | M |
| `wbm_contr` | `wbVal` at the anchor's emit index is the signed contraction | L |
| `wbm_wordPoly` | `wbWord k (polyBound s k')` is polynomial | S |
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam Polynomial Finset

noncomputable section

/-! ## Parameters and lines -/

/-- (S) The parameter relations. -/
theorem wbm_params (x : OracleInst) (hp : 0 < x.p) (hk : 0 < outer x hp) :
    1 ≤ mid x hp ∧ mid x hp+1 ≤ outer x hp ∧ 5*l2Win x hp ≤ outer x hp ∧
      1 ≤ selectorLowFullFoldCutoff (mid x hp) ∧ selectorLowFullFoldCutoff (mid x hp) ≤ 2*mid x hp+1 := by
  sorry

theorem wbm_ball_eq (W cap : ℕ) : wbBall W cap = binaryBallVolume W cap := by
  rw [binaryBallVolume_eq_sum_choose]; rfl

/-- (proved) The Yates line in the naturals. -/
theorem wbm_line (x : OracleInst) (hp : 0 < x.p) :
    wbLine (mid x hp) (outer x hp) (l2Win x hp) (selectorLowFullFoldCutoff (mid x hp)) =
      l2wbvYatesLine x hp := by
  unfold wbLine l2wbvYatesLine wbQ
  simp only [wbm_ball_eq]

/-- (S) The prelude clock fits in the Yates line. -/
theorem wbm_line_ge {M k W cut : ℕ} (hk : 1 ≤ k) (hW : W ≤ k) (hc : 1 ≤ cut) :
    (k+1)^3+l2wcPre (2*M) cut ≤ 2*wbLine M k W cut := by
  sorry

/-- (proved) The budget of a channel of size `nA`. -/
theorem wbm_rem_le (M nA : ℕ) (co : ℕ → ℕ) : wbChRem M nA co ≤ (M-nA)/2 := by
  unfold wbChRem wbRemOf
  have : wbCntN M nA co ≤ nA := by
    unfold wbCntN
    exact (Finset.card_filter_le _ _).trans (by simp)
  have h := Nat.le_max_left (wbCntN M nA co) (nA-wbCntN M nA co)
  have h' := Nat.le_max_right (wbCntN M nA co) (nA-wbCntN M nA co)
  omega

/-- (proved) A rare-set number below the ball is `pre W j+q`. -/
theorem wbm_decompC {W cap c : ℕ} (hc : c < wbBall W cap) :
    ∃ j ≤ cap, ∃ q < W.choose j, c = l2wcPre W j+q := by
  unfold wbBall at hc
  have key : ∀ m g, g < l2wcPre W m → ∃ j < m, ∃ q < W.choose j, g = l2wcPre W j+q := by
    intro m
    induction m with
    | zero => intro g hg; simp [l2wcPre] at hg
    | succ m ih =>
      intro g hg
      have e : l2wcPre W (m+1) = l2wcPre W m+W.choose m := by
        unfold l2wcPre; rw [Finset.sum_range_succ]
      by_cases h : g < l2wcPre W m
      · obtain ⟨j,hj,q,hq,rfl⟩ := ih g h
        exact ⟨j,by omega,q,hq,rfl⟩
      · exact ⟨m,by omega,g-l2wcPre W m,by omega,by omega⟩
  obtain ⟨j,hj,q,hq,rfl⟩ := key (cap+1) c hc
  exact ⟨j,by omega,q,hq,rfl⟩

/-! ## The matrices and the sites -/

/-- (S) The matrix entries are `0`, `±1`. -/
theorem wbm_mat_abs (c o d : ℕ) : |wbMat c o d| ≤ 1 := by
  sorry

/-- (S) The matrix list. -/
theorem wbm_matList (c o d : ℕ) (hc : c < 6) (ho : o < 4) (hd : d < 4) :
    wbMatList.getD (16*c+4*o+d) 0 = wbMat c o d := by
  sorry

/-- (M) The facts of the site table of `(k, W, opp, t, J)`. -/
theorem wbm_siteFacts {k W : ℕ} (opp : Bool) (t : ℕ) (J : ℕ → Bool) (hk : 1 ≤ k) (hW : W ≤ k)
    (ht : t < k) :
    (∀ p < 2*k, wbCls k W opp t J p < 6 ∧ 1 ≤ wbRin (wbCls k W opp t J p) ∧ wbRin (wbCls k W opp t J p) ≤ 4 ∧
      1 ≤ wbRout (wbCls k W opp t J p) ∧ wbRout (wbCls k W opp t J p) ≤ 4 ∧
      1 ≤ wbReS k W opp t p ∧ wbReS k W opp t p ≤ 4) ∧
    (∀ j < wbPre (fun p => wbRin (wbCls k W opp t J p)) (2*k),
      wbLsum (2*k) (fun p => wbRin (wbCls k W opp t J p)) (fun p => wbLo (wbCls k W opp t J p)) (wbOmega k) j <
        12^k) ∧
    (∀ u < wbE k W opp t, wbCode k W opp t u < 4^(2*k)) ∧
    (∀ u < wbE k W opp t, ∀ u' < wbE k W opp t, wbCode k W opp t u = wbCode k W opp t u' → u = u') ∧
    (∀ u < wbE k W opp t, wbLin (2*k) (wbReS k W opp t) (wbYm k W opp t J) u <
      wbPre (fun p => wbRout (wbCls k W opp t J p)) (2*k)) ∧
    wbPre (fun p => wbRin (wbCls k W opp t J p)) (2*k) ≤ 12^k := by
  sorry

/-- (M) The clock and the arena of one rare set (`12^k·(W+1)·2^W ≤ 16^k` for `5W ≤ k`). -/
theorem wbm_costD {k W : ℕ} (opp : Bool) (t : ℕ) (J : ℕ → Bool) (hk : 1 ≤ k) (hW : 5*W ≤ k)
    (ht : t < k) :
    (wbPre (fun p => wbRin (wbCls k W opp t J p)) (2*k)+1)*(2*k+1)*(W+1) ≤ 2*(wbQ k W+1)*(2*k+1) ∧
    wbYCost (2*k) (fun p => wbRin (wbCls k W opp t J p)) (fun p => wbRout (wbCls k W opp t J p))+(2*k+1)^2 ≤
      8*(wbQ k W+1)*(2*k+1) ∧
    wbE k W opp t = wbQ k W ∧
    34*k+wbYSpan (2*k) (fun p => wbRin (wbCls k W opp t J p)) (fun p => wbRout (wbCls k W opp t J p)) ≤
      wbArD k := by
  sorry

/-- (S) The Yates transform of a bounded array. -/
theorem wbm_yatesBound (n : ℕ) (r s : ℕ → ℕ) (A : ℕ → ℕ → ℕ → ℤ) (X : ℕ → ℤ) (B : ℕ)
    (hA : ∀ p o d, |A p o d| ≤ 1) (hX : ∀ j < wbPre r n, |X j| ≤ B) (i : ℕ) :
    |wbYates n r s A X i| ≤ (wbPre r n*B : ℕ) := by
  sorry

/-! ## The roots and the channels -/

/-- (M) Every word of a roots table is a channel-root coefficient (`l2wbvOuterIdx` and
`l2wbvChMask` are onto `12^k` and `4^M`). -/
theorem wbm_rootsBound {x : OracleInst} {hp : 0 < x.p} {side : Bool}
    {raw : AlignedRawHalf (mid x hp) (outer x hp) → ℤ} {mem : ℕ → ℤ} {live : Set ℤ} {rb f : ℕ} {Bd : ℤ}
    (h : L2WBVRootsAt x hp side raw mem live rb f)
    (hb : ∀ (ch : Finset (LowRunSite (mid x hp))) (o : LowRunOuterLetters (outer x hp)) (deg : ℕ),
      |(lowRunChannelRoot side raw ch o).coeff deg| ≤ Bd) :
    ∀ i < 12^(outer x hp)*4^(mid x hp)*(2*mid x hp+1), ((rb+1+i : ℕ) : ℤ) ∈ live ∧ |mem (rb+1+i)| ≤ Bd := by
  sorry

/-- (M) The channel of rank `(pre a'+g)·sh+u`: its mask, axis and budget from the visitor's
coordinates (graded site order: `inl j ↦ j`, `inr j ↦ M+j`). Cf. `l2wc_codeOf_eq`. -/
theorem wbm_channel (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (plan : Plan x hp) (side : Bool)
    {a' g u : ℕ} (ha : a' < selectorLowFullFoldCutoff (mid x hp)) (hg : g < (2*mid x hp).choose a')
    (hu : u < plan.shiftsL.length*plan.shiftsR.length) :
    l2wbvChMask (l2wbvoChan x hp plan ((l2wcPre (2*mid x hp) a'+g)*(plan.shiftsL.length*plan.shiftsR.length)+u)) =
      wbChMask a' (wbChCo (2*mid x hp) a' g) ∧
    l2wbvoOpp x hp plan side ((l2wcPre (2*mid x hp) a'+g)*(plan.shiftsL.length*plan.shiftsR.length)+u) =
      wbChOpp (mid x hp) side a' (wbChCo (2*mid x hp) a' g) ∧
    l2wbvoRem x hp plan side ((l2wcPre (2*mid x hp) a'+g)*(plan.shiftsL.length*plan.shiftsR.length)+u) =
      wbChRem (mid x hp) a' (wbChCo (2*mid x hp) a' g) := by
  sorry

/-! ## The rare sets and the anchors -/

/-- (M) The rare set of coordinate `pre W j+q`: the window sites whose window index is a visitor
coordinate. -/
theorem wbm_coord (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) [NeZero (outer x hp)]
    (hW : l2Win x hp ≤ outer x hp) (G : L2WGroup (mid x hp) (outer x hp)) (hs : G.start < outer x hp)
    {j q : ℕ} (hj : j ≤ l2wCapOf x hp G.rem) (hq : q < (l2Win x hp).choose j)
    (hc : l2wcPre (l2Win x hp) j+q < l2wInner x hp hW G) (i : Fin (outer x hp) ⊕ Fin (outer x hp)) :
    i ∈ (l2wCoord x hp hW G ⟨_,hc⟩).val.map (Function.Embedding.subtype _) ↔
      i ∈ selectorLowMixedCyclicSites hW G.opp (l2wStart x hp G) ∧
        wbJof (l2Win x hp) j q (wbJx (outer x hp) G.start (wbSiteP i)) = true := by
  sorry

/-- (S) An anchor has its non-pair bits false on the window. -/
theorem wbm_anchorBits {k : ℕ} (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside]
    (κ : Fin k ⊕ Fin k → Bool × Bool)
    (h : κ = lowWindowMixedGroupAnchor inside (lowWindowMixedGroupKey inside κ)) (q : Fin k) :
    (inside (.inl q) → (κ (.inl q)).2 = false) ∧ (inside (.inr q) → (κ (.inr q)).1 = false) := by
  sorry

/-- (M) The emit index of an anchor is in range and has the anchor's key code. -/
theorem wbm_anchor {k W : ℕ} [NeZero k] (hW : W ≤ k) (opp : Bool) (t : Fin k)
    (κ : Fin k ⊕ Fin k → Bool × Bool)
    (hκ : ∀ q : Fin k, (Sum.inl q ∈ selectorLowMixedCyclicSites hW opp t → (κ (.inl q)).2 = false) ∧
      (Sum.inr q ∈ selectorLowMixedCyclicSites hW opp t → (κ (.inr q)).1 = false)) :
    wbEmitIdx k W opp t.val κ < wbE k W opp t.val ∧
      wbCode k W opp t.val (wbEmitIdx k W opp t.val κ) = l2wKeyCode κ := by
  sorry

/-- (L) The emitted value at an anchor's emit index is the signed contraction. -/
theorem wbm_contr {k W : ℕ} [NeZero k] (hW : W ≤ k) (opp : Bool) (t : Fin k) (rem : ℕ)
    (Jset : Finset (Fin k ⊕ Fin k)) (Jf : ℕ → Bool)
    (hJ : ∀ i, i ∈ Jset ↔ i ∈ selectorLowMixedCyclicSites hW opp t ∧ Jf (wbJx k t.val (wbSiteP i)) = true)
    (κ : Fin k ⊕ Fin k → Bool × Bool)
    (hκ : ∀ q : Fin k, (Sum.inl q ∈ selectorLowMixedCyclicSites hW opp t → (κ (.inl q)).2 = false) ∧
      (Sum.inr q ∈ selectorLowMixedCyclicSites hW opp t → (κ (.inr q)).1 = false))
    (data : LowRunOuterLetters k → ℤ[X]) (deg : ℕ) (R : ℕ → ℤ)
    (hR : ∀ o, R (l2wbvOuterIdx o) = (data o).coeff deg) :
    wbVal k W opp t.val rem Jf R (wbEmitIdx k W opp t.val κ) =
      l2wbvoSgn Jset κ*l2wbvoContr hW opp rem t data deg Jset κ := by
  sorry

/-- (S) The word need is polynomial. -/
theorem wbm_wordPoly (s k : ℕ) : ∃ s' k' : ℕ, ∀ pars,
    wbWord (l2wbrOut pars) (polyBound s k pars) ≤ polyBound s' k' pars := by
  sorry

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabVals` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables: the stored values

`wbTab_vals` turns the native values of the channel visitor into `l2wbvoVal`
(`frontierL2WBVO_value`, `wbm_contr`, `wbm_channel`, `wbm_coord`, `wbm_anchor`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## The values -/

theorem wbTab_idx_lt {L A m B d D : ℕ} (hL : L < A) (hm : m < B) (hd : d < D) :
    (L*B+m)*D+d < A*B*D := by
  have h1 : L*B+m+1 ≤ A*B := by
    have := Nat.mul_le_mul_right B (show L+1 ≤ A from hL); rw [Nat.add_mul,one_mul] at this; omega
  have := Nat.mul_le_mul_right D h1; rw [Nat.add_mul,one_mul] at this; omega

theorem wbTab_mod {X sh u : ℕ} (hu : u < sh) : (X*sh+u)%sh = u := by
  rw [Nat.mul_comm,Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hu

set_option maxHeartbeats 4000000 in
/-- (glue, math) The native values of the channel visitor are the stored entries `l2wbvoVal`. -/
theorem wbTab_vals (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (plan : Plan x hp) (side : Bool)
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
  obtain ⟨hmask,hoppE,hremE⟩ := wbm_channel x hp plan side ha' hg hu
  rw [← hrkE] at hmask hoppE hremE
  -- the rare set
  have hcB : c < wbBall (l2Win x hp) (G.rem*l2Win x hp/outer x hp) := by
    rw [l2wInner_eq_bv] at hc; exact hc
  obtain ⟨j,hj,q,hq,rfl⟩ := wbm_decompC hcB
  -- the anchor
  have hκ : ∀ q' : Fin (outer x hp),
      (Sum.inl q' ∈ selectorLowMixedCyclicSites hW G.opp (l2wStart x hp G) → (G.key (.inl q')).2 = false) ∧
      (Sum.inr q' ∈ selectorLowMixedCyclicSites hW G.opp (l2wStart x hp G) → (G.key (.inr q')).1 = false) :=
    fun q' => wbm_anchorBits (l2wInside x hp hW G) G.key hanc q'
  obtain ⟨huE,hcode⟩ := wbm_anchor hW G.opp (l2wStart x hp G) G.key hκ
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
  rw [hval,frontierL2WBVO_value x hp plan hW side raw rank G deg _ hc]
  -- the contraction
  have hJ : ∀ i, i ∈ (l2wCoord x hp hW G ⟨_,hc⟩).val.map (Function.Embedding.subtype _) ↔
      i ∈ selectorLowMixedCyclicSites hW G.opp (l2wStart x hp G) ∧
        wbJof (l2Win x hp) j q (wbJx (outer x hp) (l2wStart x hp G).val (wbSiteP i)) = true := by
    intro i; rw [hstart]; exact wbm_coord x hp hW G hst hj hq hc i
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
  have := wbm_contr hW G.opp (l2wStart x hp G) G.rem _ (wbJof (l2Win x hp) j q) hJ G.key hκ
    (lowRunChannelRoot side raw (l2wbvoChan x hp plan rank)) deg
    (fun L => μ₁ (rb+1+((L*4^(mid x hp)+wbChMask a' (wbChCo (2*mid x hp) a' g))*(2*mid x hp+1)+deg))) hR
  rw [hstart] at this
  exact this

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabGlue` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables: the composition

`frontierL2WBVO_tables_of_parts` proves `Nonempty (L2WBVOTables ps sR kR)` (the statement of
`frontierL2WBVO_tables`) from the parts of `FrontierL2_Build_BKVecOuterTabParts` and the math of
`FrontierL2_Build_BKVecOuterTabMath`. The entry body (frame `[lay, rb, w, rank₀, e]`):
```
v5 := call pre [lay, rb, w, rank₀, e] ; v6 := call all [v5] ; return e
```
`wbTab_vals` turns the native values of `all` into `l2wbvoVal` (`frontierL2WBVO_value`,
`wbm_contr`, `wbm_channel`, `wbm_coord`, `wbm_anchor`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## The procedure -/

/-- The entry `[lay, rb, w, rank₀, e] ↦ e`. -/
def wbEntryBody (pA1 pA2 : ℕ) : Stmt :=
  .call pA1 [v 0, v 1, v 2, v 3, v 4] 5 ;;
  .call pA2 [v 5] 6 ;;
  .set 0 (v 4)

def wbTabLib {ps : PlanStage} (A1 : WBPre ps) (A2 : WBAll) (base : ℕ) : Program :=
  [wbEntryBody (base+1+A1.entry) (base+1+(A1.lib (base+1)).length+A2.entry)] ++ A1.lib (base+1) ++
    A2.lib (base+1+(A1.lib (base+1)).length)

theorem wbTabLib_installed {ps : PlanStage} (A1 : WBPre ps) (A2 : WBAll) {P : Program} {base : ℕ}
    (h : Installed P base (wbTabLib A1 A2 base)) :
    P[base+0]? = some (wbEntryBody (base+1+A1.entry) (base+1+(A1.lib (base+1)).length+A2.entry)) ∧
    Installed P (base+1) (A1.lib (base+1)) ∧
    Installed P (base+1+(A1.lib (base+1)).length) (A2.lib (base+1+(A1.lib (base+1)).length)) := by
  refine ⟨?_,?_,?_⟩
  · have := h 0 (by simp [wbTabLib])
    rw [this]; simp [wbTabLib]
  · intro i hi
    have := h (1+i) (by simp [wbTabLib]; omega)
    rw [← Nat.add_assoc] at this
    rw [this,wbTabLib,List.append_assoc,List.getElem?_append_right (by simp)]
    simp only [List.length_singleton,Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left hi]
  · intro i hi
    have := h (1+(A1.lib (base+1)).length+i) (by simp [wbTabLib]; omega)
    rw [show base+(1+(A1.lib (base+1)).length+i) = base+1+(A1.lib (base+1)).length+i by omega] at this
    rw [this,wbTabLib,List.getElem?_append_right (by simp; omega)]
    simp only [List.length_append,List.length_singleton]
    congr 1
    omega

theorem wbTab_poly_add {f g : List ℕ → ℕ} (hf : ∃ s k : ℕ, ∀ pars, f pars ≤ polyBound s k pars)
    (hg : ∃ s k : ℕ, ∀ pars, g pars ≤ polyBound s k pars) :
    ∃ s k : ℕ, ∀ pars, f pars+g pars ≤ polyBound s k pars := by
  obtain ⟨s₁,k₁,h₁⟩ := hf
  obtain ⟨s₂,k₂,h₂⟩ := hg
  refine ⟨max s₁ s₂+1,max k₁ k₂,fun pars => ?_⟩
  have m₁ := polyBound_mono (le_max_left s₁ s₂) (le_max_left k₁ k₂) pars
  have m₂ := polyBound_mono (le_max_right s₁ s₂) (le_max_right k₁ k₂) pars
  have hs := h2Q_polyBound_succ (max s₁ s₂) (max k₁ k₂) pars
  have := h₁ pars
  have := h₂ pars
  omega

/-- The clock of the entry. -/
theorem wbTab_clock {C1 C2 X1 L Y : ℕ} (hge : X1 ≤ 2*Y) (hL : L = Y) :
    5+2+C1*X1 ≤ (2*C1+C2+20)*(Y+1) ∧
    1+2+C2*(L+1) ≤ (2*C1+C2+20)*(Y+1)-(5+2+C1*X1) ∧
    2 ≤ (2*C1+C2+20)*(Y+1)-(5+2+C1*X1)-(1+2+C2*(L+1)) := by
  rw [hL]
  have h1 : C1*X1 ≤ C1*(2*Y) := Nat.mul_le_mul_left _ hge
  have h2 : (2*C1+C2+20)*(Y+1) = C1*(2*Y)+C2*(Y+1)+2*C1+20*Y+20 := by ring
  omega

set_option maxHeartbeats 8000000 in
/-- (composition) The tables procedure from its parts. -/
theorem frontierL2WBVO_tables_of_parts (ps : PlanStage) (sR kR : ℕ) : Nonempty (L2WBVOTables ps sR kR) := by
  obtain ⟨A1⟩ := frontierL2WBVO_pre ps
  obtain ⟨D0⟩ := frontierL2WBVO_sites
  obtain ⟨D1⟩ := frontierL2WBVO_fill
  obtain ⟨D2⟩ := frontierL2WBVO_yates
  obtain ⟨D3⟩ := frontierL2WBVO_emit
  obtain ⟨Dj⟩ := frontierL2WBVO_J_of D0 D1 D2 D3
  obtain ⟨Ct⟩ := frontierL2WBVO_TD_of Dj
  obtain ⟨B⟩ := frontierL2WBVO_ch_of Ct
  obtain ⟨A2⟩ := frontierL2WBVO_all_of B
  refine ⟨{
    lib := wbTabLib A1 A2
    entry := 0
    C := 2*A1.C+A2.C+20
    depth := A1.depth+A2.depth+1
    scratch := A1.scratch
    scratch_poly := A1.scratch_poly
    word := fun pars => A1.word pars+wbWord (l2wbrOut pars) (polyBound sR kR pars)
    word_poly := wbTab_poly_add A1.word_poly (wbm_wordPoly sR kR)
    spec := ?_ }⟩
  intro base P hInst lim d x _ hp source plan gh mem live rb e rank₀ w raw hLaid hlayrb hRoots hbound
    hrank₀ hk hDep hSp hsw hWd
  obtain ⟨hb0,hI1,hI2⟩ := wbTabLib_installed A1 A2 hInst
  obtain ⟨hp1,hp2,hp3,hp4,hp5⟩ := wbm_params x hp hk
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
  have hRB := wbm_rootsBound hRoots hbound
  -- the copies
  have hcop : l2Copies x hp plan = l2wcPre (2*mid x hp) (selectorLowFullFoldCutoff (mid x hp))*
      (plan.shiftsL.length*plan.shiftsR.length) := l2wc_copies_eq
  have hsh : 0 < plan.shiftsL.length*plan.shiftsR.length := by
    rcases Nat.eq_zero_or_pos (plan.shiftsL.length*plan.shiftsR.length) with h|h
    · rw [hcop,h,Nat.mul_zero] at hrank₀; omega
    · exact h
  -- the clock
  have hge := wbm_line_ge (M := mid x hp) (k := outer x hp) (W := l2Win x hp)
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
  · exact wbTab_vals x hp plan (decide (w = 1)) raw rank₀ mem μ₁ μ₂ live live₂ rb e tbl hRoots hμ₁ hrank₀ hV2

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabM1` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables: the small math parts (parameters, matrices, Yates bound)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam Polynomial Finset

theorem wbm_params_done : type_of% @wbm_params := by
  intro x hp hk
  obtain ⟨h1,h2,h3⟩ := pcCeil_facts (mid x hp) _ rfl
  have hout : outer x hp = ⌈(10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ)⌉₊ - mid x hp := rfl
  have hM : 1 ≤ mid x hp := by
    by_contra h
    have : mid x hp = 0 := by omega
    have h0 : outer x hp = 0 := by rw [hout, this]; simp
    omega
  have h10 := (h1 (10*mid x hp)).2 (by omega)
  have hl : l2Win x hp = (36*mid x hp+24)/25 := rfl
  unfold selectorLowFullFoldCutoff
  rw [hl, hout]
  generalize mid x hp = M at *
  generalize ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ = T at *
  have h5 : 5*((36*M+24)/25) ≤ T-M := by
    by_cases hc : M ≤ 2
    · interval_cases M <;> omega
    · omega
  refine ⟨hM, by omega, h5, by omega, by omega⟩

theorem wbm_Q_ge (k W : ℕ) (hW : W ≤ k) : 4^k ≤ wbQ k W := by
  unfold wbQ
  have e : 4^(2*k) = 2^(4*k) := by
    rw [show (4:ℕ) = 2^2 by norm_num, ← pow_mul] <;> ring_nf
  have e2 : 4^k = 2^(2*k) := by
    rw [show (4:ℕ) = 2^2 by norm_num, ← pow_mul] <;> ring_nf
  rw [e, e2, Nat.pow_div (by omega) (by norm_num)]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem wbm_line_ge_done : type_of% @wbm_line_ge := by
  intro M k W cut hk hW hc
  have hQ := wbm_Q_ge k W hW
  have hk2 : k+1 ≤ 2^k := Nat.succ_le_of_lt Nat.lt_two_pow_self
  have h4 : (k+1)^2 ≤ 4^k := by
    rw [show (4:ℕ) = 2^2 by norm_num, ← pow_mul, mul_comm, pow_mul]
    exact Nat.pow_le_pow_left hk2 2
  set Q := wbQ k W with hQd
  have hQ2 : (k+1)^2 ≤ Q+1 := by omega
  set S := ∑ a ∈ range cut, (2*M).choose a*wbBall W ((M-a)/2*W/k) with hS
  have hP : l2wcPre (2*M) cut ≤ S := by
    unfold l2wcPre
    apply Finset.sum_le_sum
    intro a _
    have : 1 ≤ wbBall W ((M-a)/2*W/k) := by
      unfold wbBall l2wcPre
      rw [Finset.sum_range_succ']
      simp
    exact Nat.le_mul_of_pos_right _ this
  have hS1 : 1 ≤ S := by
    refine le_trans ?_ hP
    unfold l2wcPre
    obtain ⟨c', rfl⟩ : ∃ c', cut = c'+1 := ⟨cut-1, by omega⟩
    rw [Finset.sum_range_succ']
    simp
  unfold wbLine
  rw [← hQd, ← hS]
  set A := k*(2*k+1)*(Q+1) with hA
  have hA3 : (k+1)^3 ≤ A := by
    have : (k+1)^3 = (k+1)*(k+1)^2 := by ring
    rw [this, hA]
    calc (k+1)*(k+1)^2 ≤ (k*(2*k+1))*(Q+1) :=
          Nat.mul_le_mul (by nlinarith) hQ2
      _ = _ := by ring
  have e : k*2*(Q+1)*S*cut*(2*k+1) = 2*A*S*cut := by rw [hA]; ring
  rw [e]
  have h1 : A*S ≤ 2*A*S*cut := by
    calc A*S ≤ 2*A*S*1 := by nlinarith
      _ ≤ 2*A*S*cut := Nat.mul_le_mul_left _ hc
  have h2 : A ≤ A*S := Nat.le_mul_of_pos_right _ hS1
  have h3 : S ≤ A*S := Nat.le_mul_of_pos_left _ (by nlinarith [Nat.zero_le (k+1)])
  omega

theorem wbm_mat_abs_done : type_of% @wbm_mat_abs := by
  intro c o d
  unfold wbMat
  simp only []
  split_ifs <;> first | omega | (rw [abs_le]; constructor <;> omega) | norm_num

theorem wbm_matList_done : type_of% @wbm_matList := by
  intro c o d hc ho hd
  interval_cases c <;> interval_cases o <;> interval_cases d <;> decide

theorem wbm_yatesBound_done : type_of% @wbm_yatesBound := by
  intro n r s A X B hA hX i
  unfold wbYates
  have hp : ∀ j, |(∏ p ∈ range n, A p (wbDig s i p) (wbDig r j p))| ≤ 1 := by
    intro j
    rw [Finset.abs_prod]
    exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun p _ => hA _ _ _)
  calc |∑ j ∈ range (wbPre r n), (∏ p ∈ range n, A p (wbDig s i p) (wbDig r j p))*X j|
      ≤ ∑ j ∈ range (wbPre r n), |(∏ p ∈ range n, A p (wbDig s i p) (wbDig r j p))*X j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range (wbPre r n), (B : ℤ) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [abs_mul]
        calc _ ≤ 1*(B:ℤ) := mul_le_mul (hp j) (hX j (Finset.mem_range.1 hj)) (abs_nonneg _) zero_le_one
          _ = B := one_mul _
    _ = ((wbPre r n*B : ℕ) : ℤ) := by simp

theorem wbm_anchorBits_done : type_of% @wbm_anchorBits := by
  intro k inside _ κ h q
  constructor
  · intro hi
    have := congrFun h (.inl q)
    simp [lowWindowMixedGroupAnchor, lowWindowSplit, hi] at this
    rw [this]
  · intro hi
    have := congrFun h (.inr q)
    simp [lowWindowMixedGroupAnchor, lowWindowSplit, hi] at this
    rw [this]

theorem wbm_wordPoly_done : type_of% @wbm_wordPoly := by
  intro s k
  refine ⟨s+58,k+44,fun pars => ?_⟩
  have hA := l2wbr_A_le pars
  have hk := l2wbrOut_le pars
  obtain ⟨-,h16,-,hM⟩ := l2wbr_pow_bounds (l2wbrMid pars) (l2wbrOut pars) hk
  have hQ : 1 ≤ (pars.map (·+1)).prod := le_trans (by omega) (l2wbr_get_le pars 0)
  have h16' : 16^(l2wbrOut pars) ≤ (4^(l2wbrMid pars))^22 :=
    le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) h16
  have hA1 : 1 ≤ 4^(l2wbrMid pars) := Nat.one_le_pow _ _ (by norm_num)
  have hO : l2wbrOut pars+1 ≤ 11*4^(l2wbrMid pars) := by omega
  unfold wbWord polyBound
  generalize (pars.map (·+1)).prod = Q at hA hQ ⊢
  generalize 4^(l2wbrMid pars) = A at *
  generalize l2wbrOut pars = o at *
  have e1 : 16^(o+1) ≤ 2^56*Q^44 := by
    calc 16^(o+1) = 16*16^o := by ring
      _ ≤ 16*A^22 := Nat.mul_le_mul_left _ h16'
      _ ≤ 16*(5*Q^2)^22 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hA 22)
      _ = 16*5^22*Q^44 := by ring
      _ ≤ 2^56*Q^44 := Nat.mul_le_mul_right _ (by norm_num)
  have e2 : 2^17*(o+1) ≤ 2^24*Q^2 := by
    calc 2^17*(o+1) ≤ 2^17*(11*A) := Nat.mul_le_mul_left _ hO
      _ ≤ 2^17*(11*(5*Q^2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hA)
      _ ≤ 2^24*Q^2 := by nlinarith [Nat.zero_le (Q^2)]
  have hP : 1 ≤ 2^s*Q^k := Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos hQ)
  have e3 : 16^(o+1)*(2^s*Q^k+1) ≤ 2^(s+57)*Q^(k+44) := by
    calc 16^(o+1)*(2^s*Q^k+1) ≤ (2^56*Q^44)*(2*(2^s*Q^k)) :=
          Nat.mul_le_mul e1 (by omega)
      _ = 2^(s+57)*Q^(k+44) := by ring
  have e4 : 2^24*Q^2 ≤ 2^(s+57)*Q^(k+44) := by
    refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_right hQ (by omega))
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  calc _ ≤ 2^(s+57)*Q^(k+44)+2^(s+57)*Q^(k+44) := add_le_add e3 (e2.trans e4)
    _ = _ := by ring

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabYatesMath` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, D2: the Yates stages in the naturals

`wbYst r s A X m` is the array after `m` Yates stages, defined the way the native loop computes
it: stage `m` maps the index `a + L·o + L·s_m·b` (`L = pre s m`, `a < L`, `o < s_m`) to
`Σ_{c<r_m} A m o c · Y(a + L·c + L·r_m·b)`. `wbYst_eq_yates`: after `n` stages it is `wbYates`.
-/

namespace APSPResearch
namespace Frontier

open Finset

/-- One output word of stage `m`. -/
def wbYStep (r s : ℕ → ℕ) (A : ℕ → ℕ → ℕ → ℤ) (Y : ℕ → ℤ) (m a o b : ℕ) : ℤ :=
  ∑ c ∈ range (r m), A m o c*Y (a+wbPre s m*c+wbPre s m*r m*b)

/-- The array after `m` stages. -/
def wbYst (r s : ℕ → ℕ) (A : ℕ → ℕ → ℕ → ℤ) (X : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0 => X
  | m+1 => fun i => wbYStep r s A (wbYst r s A X m) m (i%wbPre s m) (i/wbPre s m%s m)
      (i/(wbPre s m*s m))

theorem wbPre_succ (R : ℕ → ℕ) (p : ℕ) : wbPre R (p+1) = wbPre R p*R p := by
  unfold wbPre; rw [Finset.prod_range_succ]

theorem wbPre_pos {R : ℕ → ℕ} {n : ℕ} (h : ∀ p < n, 1 ≤ R p) : ∀ m ≤ n, 0 < wbPre R m := by
  intro m hm
  induction m with
  | zero => simp [wbPre]
  | succ m ih =>
    rw [wbPre_succ]
    exact Nat.mul_pos (ih (by omega)) (h m (by omega))

theorem wbPre_le_four {R : ℕ → ℕ} {n : ℕ} (h : ∀ p < n, R p ≤ 4) : ∀ m ≤ n, wbPre R m ≤ 4^m := by
  intro m hm
  induction m with
  | zero => simp [wbPre]
  | succ m ih =>
    rw [wbPre_succ,pow_succ]
    exact Nat.mul_le_mul (ih (by omega)) (h m (by omega))

/-- The index split of stage `m`. -/
theorem wbYst_succ {r s : ℕ → ℕ} {A : ℕ → ℕ → ℕ → ℤ} {X : ℕ → ℤ} {m a o b : ℕ}
    (ha : a < wbPre s m) (ho : o < s m) :
    wbYst r s A X (m+1) (a+wbPre s m*o+wbPre s m*s m*b) = wbYStep r s A (wbYst r s A X m) m a o b := by
  have hL : 0 < wbPre s m := by omega
  have hs : 0 < s m := by omega
  have e1 : a+wbPre s m*o+wbPre s m*s m*b = a+wbPre s m*(o+s m*b) := by ring
  have h1 : (a+wbPre s m*(o+s m*b))%wbPre s m = a := by
    rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt ha
  have h2 : (a+wbPre s m*(o+s m*b))/wbPre s m = o+s m*b := by
    rw [Nat.add_mul_div_left _ _ hL, Nat.div_eq_of_lt ha, Nat.zero_add]
  have h3 : (o+s m*b)%s m = o := by rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt ho
  have h4 : (a+wbPre s m*(o+s m*b))/(wbPre s m*s m) = b := by
    rw [← Nat.div_div_eq_div_mul, h2, Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt ho, Nat.zero_add]
  show wbYStep r s A (wbYst r s A X m) m _ _ _ = _
  rw [e1, h1, h2, h3, h4]

/-- The sizes of stage `m`: input `L·r_m·H`, output `L·s_m·H`, `H = Π_{m<p<n} r p`. -/
theorem wbYSz_split {n : ℕ} (r s : ℕ → ℕ) {m : ℕ} (hm : m < n) :
    wbYSz n r s m = wbPre s m*r m*∏ p ∈ Ico (m+1) n, r p ∧
    wbYSz n r s (m+1) = wbPre s m*s m*∏ p ∈ Ico (m+1) n, r p := by
  unfold wbYSz
  refine ⟨?_, by rw [wbPre_succ]⟩
  rw [Finset.prod_eq_prod_Ico_succ_bot hm, Nat.mul_assoc]

theorem wbYSz_zero (n : ℕ) (r s : ℕ → ℕ) : wbYSz n r s 0 = wbPre r n := by
  unfold wbYSz wbPre; rw [Finset.range_eq_Ico]; simp

theorem wbYSz_last (n : ℕ) (r s : ℕ → ℕ) : wbYSz n r s n = wbPre s n := by
  unfold wbYSz; simp

/-- The stage outputs stay inside the stage input. -/
theorem wbYst_idx_lt {L rm H a b c : ℕ} (ha : a < L) (hc : c < rm) (hb : b < H) :
    a+L*c+L*rm*b < L*rm*H := by
  have h1 : a+L*c < L*rm := by
    have : L*c+L ≤ L*rm := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hc
    omega
  have h2 : L*rm*b+L*rm ≤ L*rm*H := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hb
  omega

/-- (S) The output index of stage `m` is in range. -/
theorem wbYst_out_lt {L sm H a o b : ℕ} (ha : a < L) (ho : o < sm) (hb : b < H) :
    a+L*o+L*sm*b < L*sm*H := wbYst_idx_lt (rm := sm) ha ho hb

/-- A bounded input gives bounded stages. -/
theorem wbYst_bound {n : ℕ} {r s : ℕ → ℕ} {A : ℕ → ℕ → ℕ → ℤ} {X : ℕ → ℤ} {B : ℕ}
    (hs : ∀ p < n, 1 ≤ s p)
    (hA : ∀ p < n, ∀ o < s p, ∀ c < r p, |A p o c| ≤ 1) (hX : ∀ j < wbPre r n, |X j| ≤ B) :
    ∀ m ≤ n, ∀ i < wbYSz n r s m, |wbYst r s A X m i| ≤ (wbPre r m*B : ℕ) := by
  intro m hm
  induction m with
  | zero =>
    intro i hi
    rw [wbYSz_zero] at hi
    simpa [wbYst, wbPre] using hX i hi
  | succ m ih =>
    intro i hi
    obtain ⟨e0, e1⟩ := wbYSz_split r s (show m < n by omega)
    rw [e1] at hi
    have hL : 0 < wbPre s m := wbPre_pos hs m (by omega)
    have hsm := hs m (by omega)
    set H := ∏ p ∈ Ico (m+1) n, r p
    have ha : i%wbPre s m < wbPre s m := Nat.mod_lt _ hL
    have ho : i/wbPre s m%s m < s m := Nat.mod_lt _ (by omega)
    have hb : i/(wbPre s m*s m) < H := by
      rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos hL (by omega))]
      calc i < wbPre s m*s m*H := hi
        _ = H*(wbPre s m*s m) := by ring
    show |wbYStep r s A (wbYst r s A X m) m _ _ _| ≤ _
    unfold wbYStep
    rw [wbPre_succ]
    calc |∑ c ∈ range (r m), A m (i/wbPre s m%s m) c*wbYst r s A X m
            (i%wbPre s m+wbPre s m*c+wbPre s m*r m*(i/(wbPre s m*s m)))|
        ≤ ∑ c ∈ range (r m), |A m (i/wbPre s m%s m) c*wbYst r s A X m
            (i%wbPre s m+wbPre s m*c+wbPre s m*r m*(i/(wbPre s m*s m)))| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ c ∈ range (r m), ((wbPre r m*B : ℕ) : ℤ) := by
        refine Finset.sum_le_sum fun c hc => ?_
        rw [Finset.mem_range] at hc
        rw [abs_mul]
        have h1 := ih (by omega) _ (by rw [e0]; exact wbYst_idx_lt ha hc hb)
        have h2 := hA m (by omega) _ ho c hc
        have h3 := abs_nonneg (wbYst r s A X m (i%wbPre s m+wbPre s m*c+wbPre s m*r m*(i/(wbPre s m*s m))))
        nlinarith
      _ = ((wbPre r m*r m*B : ℕ) : ℤ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-- A digit below `m` ignores the part above `pre m`. -/
theorem wbDig_low {R : ℕ → ℕ} {m p a t : ℕ} (hR : ∀ q < m, 1 ≤ R q) (hp : p < m) (_ha : a < wbPre R m) :
    wbDig R (a+wbPre R m*t) p = wbDig R a p := by
  unfold wbDig
  have hP : 0 < wbPre R p := wbPre_pos hR p hp.le
  obtain ⟨Q, hQ⟩ : ∃ Q, wbPre R m = wbPre R p*R p*Q := by
    refine ⟨∏ q ∈ Ico (p+1) m, R q, ?_⟩
    unfold wbPre
    rw [← Finset.prod_range_succ, ← Finset.prod_range_mul_prod_Ico _ (show p+1 ≤ m by omega)]
  rw [hQ, show wbPre R p*R p*Q*t = wbPre R p*(R p*(Q*t)) by ring, Nat.add_mul_div_left _ _ hP,
    Nat.add_mul_mod_self_left]

/-- The digit at `m`. -/
theorem wbDig_top {R : ℕ → ℕ} {m a o b : ℕ} (ha : a < wbPre R m) (ho : o < R m) :
    wbDig R (a+wbPre R m*(o+R m*b)) m = o := by
  unfold wbDig
  have hP : 0 < wbPre R m := by omega
  rw [Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt ha, Nat.zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt ho]

theorem wb_sum_range_mul (P R : ℕ) (f : ℕ → ℤ) :
    ∑ c ∈ range (P*R), f c = ∑ c ∈ range R, ∑ c0 ∈ range P, f (c0+P*c) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
    refine congrArg _ (Finset.sum_congr rfl fun c0 _ => ?_)
    rw [Nat.add_comm]

/-- The stages as partial transforms: `a < pre s m`, any upper index `b`. -/
theorem wbYst_partial {n : ℕ} {r s : ℕ → ℕ} (A : ℕ → ℕ → ℕ → ℤ) (X : ℕ → ℤ)
    (hr : ∀ p < n, 1 ≤ r p) (hs : ∀ p < n, 1 ≤ s p) :
    ∀ m ≤ n, ∀ a < wbPre s m, ∀ b, wbYst r s A X m (a+wbPre s m*b) =
      ∑ c ∈ range (wbPre r m), (∏ p ∈ range m, A p (wbDig s a p) (wbDig r c p))*X (c+wbPre r m*b) := by
  intro m hm
  induction m with
  | zero =>
    intro a ha b
    have : a = 0 := by simp [wbPre] at ha; omega
    subst this
    simp [wbYst, wbPre]
  | succ m ih =>
    intro a ha b
    have hL : 0 < wbPre s m := wbPre_pos hs m (by omega)
    have hsm : 0 < s m := hs m (by omega)
    have hr' : ∀ q < m+1, 1 ≤ r q := fun q hq => hr q (by omega)
    have hs' : ∀ q < m+1, 1 ≤ s q := fun q hq => hs q (by omega)
    rw [wbPre_succ] at ha
    have ha0 : a%wbPre s m < wbPre s m := Nat.mod_lt _ hL
    have ho : a/wbPre s m < s m := by rw [Nat.div_lt_iff_lt_mul hL]; linarith [ha]
    have hae : a = a%wbPre s m+wbPre s m*(a/wbPre s m) := (Nat.mod_add_div a _).symm
    have e1 : a+wbPre s (m+1)*b = a%wbPre s m+wbPre s m*(a/wbPre s m)+wbPre s m*s m*b := by
      rw [wbPre_succ]; nth_rw 1 [hae]
    rw [e1, wbYst_succ ha0 ho]
    unfold wbYStep
    rw [wbPre_succ r m, wb_sum_range_mul]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [Finset.mem_range] at hc
    rw [show a%wbPre s m+wbPre s m*c+wbPre s m*r m*b = a%wbPre s m+wbPre s m*(c+r m*b) by ring,
      ih (by omega) _ ha0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c0 hc0 => ?_
    rw [Finset.mem_range] at hc0
    have hdA : ∀ p < m, wbDig s a p = wbDig s (a%wbPre s m) p := by
      intro p hp
      conv_lhs => rw [hae]
      exact wbDig_low (fun q hq => hs q (by omega)) hp ha0
    have hdC : ∀ p < m, wbDig r (c0+wbPre r m*c) p = wbDig r c0 p :=
      fun p hp => wbDig_low (fun q hq => hr q (by omega)) hp hc0
    have hA : wbDig s a m = a/wbPre s m := by
      have := wbDig_top (R := s) (b := 0) ha0 ho
      rw [Nat.mul_zero, Nat.add_zero] at this
      conv_lhs => rw [hae]
      exact this
    have hC : wbDig r (c0+wbPre r m*c) m = c := by
      have := wbDig_top (R := r) (b := 0) hc0 hc
      rwa [Nat.mul_zero, Nat.add_zero] at this
    have hP : ∏ p ∈ range m, A p (wbDig s a p) (wbDig r (c0+wbPre r m*c) p) =
        ∏ p ∈ range m, A p (wbDig s (a%wbPre s m) p) (wbDig r c0 p) :=
      Finset.prod_congr rfl fun p hp => by
        rw [hdA p (Finset.mem_range.mp hp), hdC p (Finset.mem_range.mp hp)]
    rw [Finset.prod_range_succ, hA, hC, hP]
    rw [show c0+wbPre r m*c+wbPre r m*r m*b = c0+wbPre r m*(c+r m*b) by ring]
    ring

/-- After `n` stages: the Yates transform. -/
theorem wbYst_eq_yates {n : ℕ} {r s : ℕ → ℕ} (A : ℕ → ℕ → ℕ → ℤ) (X : ℕ → ℤ)
    (hr : ∀ p < n, 1 ≤ r p) (hs : ∀ p < n, 1 ≤ s p) :
    ∀ i < wbPre s n, wbYst r s A X n i = wbYates n r s A X i := by
  intro i hi
  have := wbYst_partial A X hr hs n le_rfl i hi 0
  simp only [Nat.mul_zero, Nat.add_zero] at this
  rw [this]; rfl

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabM2` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables: mixed radix expansions and the site facts
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam Polynomial Finset

/-- The digits of a digit sum. -/
theorem wbDigSum {R : ℕ → ℕ} (d : ℕ → ℕ) : ∀ n, (∀ p < n, d p < R p) →
    (∑ p ∈ range n, d p*wbPre R p < wbPre R n ∧
      ∀ p < n, wbDig R (∑ p ∈ range n, d p*wbPre R p) p = d p) := by
  intro n
  induction n with
  | zero => intro _; simp [wbPre]
  | succ n ih =>
    intro hd
    obtain ⟨hV, hdig⟩ := ih (fun p hp => hd p (by omega))
    have hR : ∀ q < n, 1 ≤ R q := fun q hq => by have := hd q (by omega); omega
    have hn := hd n (by omega)
    have e : ∑ p ∈ range (n+1), d p*wbPre R p =
        (∑ p ∈ range n, d p*wbPre R p) + wbPre R n*(d n+R n*0) := by
      rw [Finset.sum_range_succ]; ring
    rw [e, wbPre_succ]
    refine ⟨?_, ?_⟩
    · have : wbPre R n*(d n+R n*0) = wbPre R n * d n := by ring
      rw [this]
      have h1 : wbPre R n*(d n+1) ≤ wbPre R n*R n := Nat.mul_le_mul_left _ hn
      nlinarith
    · intro p hp
      rcases Nat.lt_succ_iff_lt_or_eq.1 hp with h | h
      · have := wbDig_low (R := R) (m := n) (p := p) (t := d n+R n*0) hR h hV
        rw [this]; exact hdig p h
      · subst h
        exact wbDig_top hV hn

/-- A number is the sum of its digits. -/
theorem wbDigRec {R : ℕ → ℕ} : ∀ n u, (∀ p < n, 1 ≤ R p) → u < wbPre R n →
    ∑ p ∈ range n, wbDig R u p*wbPre R p = u := by
  intro n
  induction n with
  | zero => intro u _ hu; simp [wbPre] at hu; simp [hu]
  | succ n ih =>
    intro u hR hu
    have hP : 0 < wbPre R n := wbPre_pos (fun q hq => hR q (by omega)) n le_rfl
    rw [wbPre_succ] at hu
    have ht : u/wbPre R n < R n := (Nat.div_lt_iff_lt_mul hP).2 (by rw [mul_comm]; exact hu)
    have ha : u%wbPre R n < wbPre R n := Nat.mod_lt _ hP
    have hu' : u = u%wbPre R n + wbPre R n*(u/wbPre R n+R n*0) := by
      have := Nat.mod_add_div u (wbPre R n); simp; omega
    have hlow : ∀ p < n, wbDig R u p = wbDig R (u%wbPre R n) p := by
      intro p hp
      conv_lhs => rw [hu']
      exact wbDig_low (fun q hq => hR q (by omega)) hp ha
    have htop : wbDig R u n = u/wbPre R n := by
      conv_lhs => rw [hu']
      exact wbDig_top ha ht
    rw [Finset.sum_range_succ, htop,
      Finset.sum_congr rfl (fun p hp => by rw [hlow p (Finset.mem_range.1 hp)]),
      ih _ (fun q hq => hR q (by omega)) ha]
    have := Nat.mod_add_div u (wbPre R n)
    nlinarith

/-! ## The site table -/

section Sites

variable (k W : ℕ) (opp : Bool) (t : ℕ) (J : ℕ → Bool)

theorem wbCls_lt6 (p : ℕ) : wbCls k W opp t J p < 6 := by
  unfold wbCls; split_ifs <;> omega

theorem wbCls_par (p : ℕ) :
    (p < k → wbCls k W opp t J p = 0 ∨ wbCls k W opp t J p = 2 ∨ wbCls k W opp t J p = 4) ∧
    (¬ p < k → wbCls k W opp t J p = 1 ∨ wbCls k W opp t J p = 3 ∨ wbCls k W opp t J p = 5) := by
  unfold wbCls; split_ifs <;> omega

theorem wbReS_eq (p : ℕ) : wbReS k W opp t p = if wbCls k W opp t J p < 2 then 4 else 2 := by
  unfold wbReS wbCls; split_ifs <;> omega

theorem wbCmS_dvd (p : ℕ) : wbCmS k W opp t p = 4^p ∨ (wbCmS k W opp t p = 2*4^p ∧ wbReS k W opp t p = 2) := by
  unfold wbCmS wbReS; split_ifs <;> simp_all

theorem wbRin_facts (c : ℕ) (hc : c < 6) : 1 ≤ wbRin c ∧ wbRin c ≤ 4 ∧ 1 ≤ wbRout c ∧ wbRout c ≤ 4 := by
  interval_cases c <;> decide

theorem wbRin_lo_N (c : ℕ) (hc : c = 0 ∨ c = 2 ∨ c = 4) : wbLo c+wbRin c ≤ 4 ∧ wbRin c ≤ 4 := by
  rcases hc with rfl | rfl | rfl <;> decide

theorem wbRin_lo_O (c : ℕ) (hc : c = 1 ∨ c = 3 ∨ c = 5) : wbLo c+wbRin c ≤ 3 ∧ wbRin c ≤ 3 := by
  rcases hc with rfl | rfl | rfl <;> decide

theorem wbRout_eq (c : ℕ) (hc : c < 6) : (if c < 4 then wbRin c else 1) ≥ 1 := by
  split_ifs <;> first | omega | (interval_cases c <;> decide)

end Sites

theorem wb_geo (k : ℕ) : 11*(∑ q ∈ range k, 12^q)+1 = 12^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega

section SitesMain

variable {k W : ℕ} (opp : Bool) (t : ℕ) (J : ℕ → Bool)

theorem wbSite_letter (p j : ℕ) :
    wbLo (wbCls k W opp t J p)+wbDig (fun p => wbRin (wbCls k W opp t J p)) j p ≤ (if p < k then 3 else 2) ∧
    wbRin (wbCls k W opp t J p) ≤ (if p < k then 4 else 3) := by
  have hc6 := wbCls_lt6 k W opp t J p
  have hd : wbDig (fun p => wbRin (wbCls k W opp t J p)) j p < wbRin (wbCls k W opp t J p) :=
    Nat.mod_lt _ (wbRin_facts _ hc6).1
  have hpar := wbCls_par k W opp t J p
  generalize wbCls k W opp t J p = c at *
  generalize wbDig (fun p => wbRin (wbCls k W opp t J p)) j p = d at *
  by_cases hp : p < k
  · rw [if_pos hp, if_pos hp]
    rcases hpar.1 hp with rfl | rfl | rfl <;> norm_num [wbRin, wbLo] at hd ⊢ <;> omega
  · rw [if_neg hp, if_neg hp]
    rcases hpar.2 hp with rfl | rfl | rfl <;> norm_num [wbRin, wbLo] at hd ⊢ <;> omega

theorem wbSite_lsum (hk : 1 ≤ k) (j : ℕ) :
    wbLsum (2*k) (fun p => wbRin (wbCls k W opp t J p)) (fun p => wbLo (wbCls k W opp t J p)) (wbOmega k) j <
      12^k := by
  unfold wbLsum
  have hf : ∀ p ∈ range (2*k),
      (wbLo (wbCls k W opp t J p)+wbDig (fun p => wbRin (wbCls k W opp t J p)) j p)*wbOmega k p ≤
      (if p < k then 9*12^p else 2*12^(p-k)) := by
    intro p _
    have h := (wbSite_letter (k := k) (W := W) opp t J p j).1
    unfold wbOmega
    by_cases hp : p < k
    · rw [if_pos hp, if_pos hp] at *
      calc _ ≤ 3*(3*12^p) := Nat.mul_le_mul_right _ h
        _ = _ := by ring
    · rw [if_neg hp, if_neg hp] at *
      exact Nat.mul_le_mul_right _ h
  have hg := wb_geo k
  calc _ ≤ ∑ p ∈ range (2*k), (if p < k then 9*12^p else 2*12^(p-k)) := Finset.sum_le_sum hf
    _ = ∑ p ∈ range k, 9*12^p + ∑ q ∈ range k, 2*12^q := by
        rw [two_mul, Finset.sum_range_add]
        congr 1
        · exact Finset.sum_congr rfl (fun p hp => by rw [if_pos (Finset.mem_range.1 hp)])
        · exact Finset.sum_congr rfl (fun q _ => by
            rw [if_neg (by omega), Nat.add_sub_cancel_left])
    _ < 12^k := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        generalize ∑ q ∈ range k, 12^q = S at hg ⊢
        have : 1 ≤ 12^k := Nat.one_le_pow _ _ (by norm_num)
        omega

theorem wbSite_preRin (k W : ℕ) :
    wbPre (fun p => wbRin (wbCls k W opp t J p)) (2*k) ≤ 12^k := by
  unfold wbPre
  rw [two_mul, Finset.prod_range_add]
  have h1 : ∏ p ∈ range k, wbRin (wbCls k W opp t J p) ≤ 4^k := by
    refine le_trans (Finset.prod_le_pow_card _ _ 4 (fun p hp => ?_)) (by simp)
    have := (wbSite_letter (k := k) (W := W) opp t J p 0).2
    rw [if_pos (Finset.mem_range.1 hp)] at this; exact this
  have h2 : ∏ q ∈ range k, wbRin (wbCls k W opp t J (k+q)) ≤ 3^k := by
    refine le_trans (Finset.prod_le_pow_card _ _ 3 (fun q hq => ?_)) (by simp)
    have := (wbSite_letter (k := k) (W := W) opp t J (k+q) 0).2
    rw [if_neg (by omega)] at this; exact this
  calc _ ≤ 4^k*3^k := Nat.mul_le_mul h1 h2
    _ = 12^k := by rw [← mul_pow]; norm_num

theorem wbCmS_div (p : ℕ) : wbCmS k W opp t p = (wbCmS k W opp t p/4^p)*4^p ∧
    ((wbCmS k W opp t p/4^p = 1) ∨ (wbCmS k W opp t p/4^p = 2 ∧ wbReS k W opp t p = 2)) := by
  have hp : 0 < 4^p := Nat.pow_pos (by norm_num)
  rcases wbCmS_dvd k W opp t p with h | ⟨h, h2⟩
  · rw [h, Nat.div_self hp]; simp
  · rw [h, Nat.mul_div_cancel _ hp]; exact ⟨rfl, Or.inr ⟨rfl, h2⟩⟩

theorem wbSite_code (hk : 1 ≤ k) :
    (∀ u, wbCode k W opp t u < 4^(2*k)) ∧
    (∀ u < wbE k W opp t, ∀ u' < wbE k W opp t, wbCode k W opp t u = wbCode k W opp t u' → u = u') := by
  set m : ℕ → ℕ := fun p => wbCmS k W opp t p/4^p with hm
  set d : ℕ → ℕ → ℕ := fun u p => wbDig (wbReS k W opp t) u p*m p with hd
  have hRe : ∀ p, 1 ≤ wbReS k W opp t p := by
    intro p; unfold wbReS; split_ifs <;> omega
  have hm0 : ∀ p, 0 < m p := by
    intro p; rcases (wbCmS_div (k := k) (W := W) opp t p).2 with h | ⟨h, _⟩ <;> simp only [hm] <;> omega
  have hd4 : ∀ u p, d u p < 4 := by
    intro u p
    have hlt : wbDig (wbReS k W opp t) u p < wbReS k W opp t p := Nat.mod_lt _ (hRe p)
    have hr : wbReS k W opp t p = 2 ∨ wbReS k W opp t p = 4 := by
      unfold wbReS; split_ifs <;> simp
    rcases (wbCmS_div (k := k) (W := W) opp t p).2 with h | ⟨h, h2⟩
    · simp only [hd, hm]; rw [h]; rcases hr with hr | hr <;> omega
    · simp only [hd, hm]; rw [h]; omega
  have hcode : ∀ u, wbCode k W opp t u = ∑ p ∈ range (2*k), d u p*wbPre (fun _ => 4) p := by
    intro u
    unfold wbCode wbLin
    refine Finset.sum_congr rfl (fun p _ => ?_)
    have : wbPre (fun _ => 4) p = 4^p := by simp [wbPre]
    rw [this, hd]
    simp only [hm]
    conv_lhs => rw [(wbCmS_div (k := k) (W := W) opp t p).1]
    ring
  refine ⟨fun u => ?_, ?_⟩
  · rw [hcode]
    have := (wbDigSum (R := fun _ => 4) (d u) (2*k) (fun p _ => hd4 u p)).1
    simpa [wbPre] using this
  · intro u hu u' hu' he
    rw [hcode, hcode] at he
    have h1 := (wbDigSum (R := fun _ => 4) (d u) (2*k) (fun p _ => hd4 u p)).2
    have h2 := (wbDigSum (R := fun _ => 4) (d u') (2*k) (fun p _ => hd4 u' p)).2
    rw [he] at h1
    have hdd : ∀ p < 2*k, wbDig (wbReS k W opp t) u p = wbDig (wbReS k W opp t) u' p := by
      intro p hp
      have := (h1 p hp).symm.trans (h2 p hp)
      simp only [hd] at this
      exact Nat.eq_of_mul_eq_mul_right (hm0 p) this
    have r1 := wbDigRec (R := wbReS k W opp t) (2*k) u (fun p _ => hRe p) hu
    have r2 := wbDigRec (R := wbReS k W opp t) (2*k) u' (fun p _ => hRe p) hu'
    rw [← r1, ← r2]
    exact Finset.sum_congr rfl (fun p hp => by rw [hdd p (Finset.mem_range.1 hp)])

theorem wbSite_ym (hk : 1 ≤ k) :
    ∀ u < wbE k W opp t, wbLin (2*k) (wbReS k W opp t) (wbYm k W opp t J) u <
      wbPre (fun p => wbRout (wbCls k W opp t J p)) (2*k) := by
  intro u _
  set d : ℕ → ℕ := fun p => if 4 ≤ wbCls k W opp t J p then 0 else wbDig (wbReS k W opp t) u p with hd
  have hRe : ∀ p, 1 ≤ wbReS k W opp t p := by
    intro p; unfold wbReS; split_ifs <;> omega
  have hdl : ∀ p < 2*k, d p < wbRout (wbCls k W opp t J p) := by
    intro p _
    have hlt : wbDig (wbReS k W opp t) u p < wbReS k W opp t p := Nat.mod_lt _ (hRe p)
    rw [wbReS_eq k W opp t J p] at hlt
    have h6 := wbCls_lt6 k W opp t J p
    simp only [hd]
    unfold wbRout
    split_ifs at hlt ⊢ <;> omega
  have e : wbLin (2*k) (wbReS k W opp t) (wbYm k W opp t J) u =
      ∑ p ∈ range (2*k), d p*wbPre (fun p => wbRout (wbCls k W opp t J p)) p := by
    unfold wbLin
    refine Finset.sum_congr rfl (fun p _ => ?_)
    simp only [hd, wbYm]
    split_ifs <;> simp
  rw [e]
  exact (wbDigSum (R := fun p => wbRout (wbCls k W opp t J p)) d (2*k) hdl).1

end SitesMain

theorem wbm_siteFacts_done : type_of% @wbm_siteFacts := by
  intro k W opp t J hk hW ht
  refine ⟨?_, fun j _ => wbSite_lsum (k := k) (W := W) opp t J hk j, ?_, ?_, wbSite_ym (k := k) (W := W) opp t J hk,
    wbSite_preRin opp t J k W⟩
  · intro p _
    have h6 := wbCls_lt6 k W opp t J p
    obtain ⟨a, b, c, d⟩ := wbRin_facts _ h6
    have hr : 1 ≤ wbReS k W opp t p ∧ wbReS k W opp t p ≤ 4 := by
      unfold wbReS; split_ifs <;> omega
    exact ⟨h6, a, b, c, d, hr.1, hr.2⟩
  · intro u _
    exact (wbSite_code (k := k) (W := W) opp t hk).1 u
  · exact (wbSite_code (k := k) (W := W) opp t hk).2

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabM4` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables: the roots table words are channel-root coefficients
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam Polynomial Finset

theorem wb_outerIdx_onto {k a : ℕ} (ha : a < 12^k) : ∃ o : LowRunOuterLetters k, l2wbvOuterIdx o = a := by
  set c : ℕ → ℕ := fun j => wbDig (fun _ => 12) a j with hcd
  have hc : ∀ j, c j < 12 := fun j => Nat.mod_lt _ (by norm_num)
  refine ⟨fun i => match i with
     | .inl j => (⟨c j.val / 3, by have := hc j; omega⟩ : Fin 4)
     | .inr j => (⟨c j.val % 3, by omega⟩ : Fin 3), ?_⟩
  have hr := wbDigRec (R := fun _ => 12) k a (fun _ _ => by norm_num) (by simpa [wbPre] using ha)
  have hr' : ∑ p ∈ range k, c p*12^p = a := by
    refine Eq.trans (Finset.sum_congr rfl (fun p _ => ?_)) hr
    simp [wbPre, hcd]
  unfold l2wbvOuterIdx
  refine Eq.trans (Finset.sum_congr rfl (fun j _ => ?_))
    ((Fin.sum_univ_eq_sum_range (fun p => c p*12^p) k).trans hr')
  show (3*(c j.val/3)+c j.val%3)*12^j.val = _
  rw [Nat.div_add_mod]

theorem wb_chMask_onto {M b : ℕ} (hb : b < 4^M) : ∃ ch : Finset (LowRunSite M), l2wbvChMask ch = b := by
  set d : ℕ → ℕ := fun p => wbDig (fun _ => 2) b p with hdd
  have hd2 : ∀ p, d p < 2 := fun p => Nat.mod_lt _ (by norm_num)
  have hpre : ∀ p, wbPre (fun _ => 2) p = 2^p := by intro p; simp [wbPre]
  have hr := wbDigRec (R := fun _ => 2) (M+M) b (fun _ _ => by norm_num)
    (by rw [hpre, ← two_mul, pow_mul]; simpa using hb)
  refine ⟨Finset.univ.filter (fun i => d (l2wbvSiteBit i) = 1), ?_⟩
  unfold l2wbvChMask
  rw [Finset.sum_filter]
  have e : ∀ i : LowRunSite M, (if d (l2wbvSiteBit i) = 1 then 2^l2wbvSiteBit i else 0) =
      d (l2wbvSiteBit i)*2^l2wbvSiteBit i := by
    intro i
    have := hd2 (l2wbvSiteBit i)
    split_ifs with h
    · rw [h]; ring
    · have : d (l2wbvSiteBit i) = 0 := by omega
      rw [this]; ring
  rw [Finset.sum_congr rfl (fun i _ => e i), Fintype.sum_sum_type]
  simp only [l2wbvSiteBit, Sum.elim_inl, Sum.elim_inr]
  rw [← hr, Finset.sum_range_add]
  simp only [hpre]
  congr 1
  · exact Fin.sum_univ_eq_sum_range (fun p => wbDig (fun _ => 2) b p*2^p) M
  · exact Fin.sum_univ_eq_sum_range (fun q => wbDig (fun _ => 2) b (M+q)*2^(M+q)) M

theorem wbm_rootsBound_done : type_of% @wbm_rootsBound := by
  intro x hp side raw mem live rb f Bd h hb i hi
  obtain ⟨-, -, hspan, hroot⟩ := h
  have hD : 0 < 2*mid x hp+1 := by omega
  have hP : 0 < 4^mid x hp := Nat.pow_pos (by norm_num)
  set D := 2*mid x hp+1 with hDd
  have hq : i/D < 12^outer x hp*4^mid x hp := by
    rw [Nat.div_lt_iff_lt_mul hD]; exact hi
  have ha : i/D/4^mid x hp < 12^outer x hp := by
    rw [Nat.div_lt_iff_lt_mul hP]; exact hq
  have hb' : i/D%4^mid x hp < 4^mid x hp := Nat.mod_lt _ hP
  obtain ⟨o, ho⟩ := wb_outerIdx_onto ha
  obtain ⟨ch, hch⟩ := wb_chMask_onto hb'
  have hdeg : i%D < D := Nat.mod_lt _ hD
  have hidx : i = (l2wbvOuterIdx o*4^mid x hp+l2wbvChMask ch)*D+i%D := by
    rw [ho, hch, Nat.div_add_mod' (i/D) (4^mid x hp), Nat.div_add_mod' i D]
  have hmem := hroot ch o (i%D) hdeg
  have hlive : (((rb+1+i : ℕ)) : ℤ) ∈ live := by
    have := hspan ((1+i : ℕ) : ℤ) (by positivity) (by
      have hi' : i < l2wbvRootsSize x hp := hi
      have : (1+i : ℕ) < 1+l2wbvRootsSize x hp := by omega
      exact_mod_cast this)
    convert this using 1
    push_cast; ring
  refine ⟨hlive, ?_⟩
  have e : rb+1+i = rb+1+((l2wbvOuterIdx o*4^mid x hp+l2wbvChMask ch)*D+i%D) :=
    congrArg (rb+1+·) hidx
  rw [e, hmem]
  exact hb ch o _

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabM3` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables: the window count and the clock/arena of one rare set
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam Polynomial Finset

theorem wb_mod2 {k x : ℕ} (hx : x < 2*k) : (x < k → x % k = x) ∧ (k ≤ x → x % k = x-k) := by
  refine ⟨fun h => Nat.mod_eq_of_lt h, fun h => ?_⟩
  rw [Nat.mod_eq_sub_mod h]
  exact Nat.mod_eq_of_lt (by omega)

/-- The window has `W` sites on its axis. -/
theorem wb_win_cnt {k W t : ℕ} (ht : t < k) (hW : W ≤ k) :
    ((range k).filter fun q => (q+k-t)%k < W).card = W := by
  have key := Finset.card_nbij' (s := (range k).filter fun q => (q+k-t)%k < W) (t := range W)
    (fun q => (q+k-t)%k) (fun m => (m+t)%k) ?_ ?_ ?_ ?_
  · simpa using key
  · intro q hq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hq ⊢
    exact hq.2
  · intro m hm
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hm ⊢
    have h1 := wb_mod2 (k := k) (x := m+t) (by omega)
    have h2 := wb_mod2 (k := k) (x := (m+t)%k+k-t) (by omega)
    have h3 : (m+t)%k < k := Nat.mod_lt _ (by omega)
    refine ⟨h3, ?_⟩
    by_cases hc : m+t < k
    · rw [h1.1 hc]
      have : m+t+k-t = m+k := by omega
      have h4 := wb_mod2 (k := k) (x := m+k) (by omega)
      rw [show m+t+k-t = m+k by omega, h4.2 (by omega)]; omega
    · have := h1.2 (by omega)
      rw [this]
      have h4 := wb_mod2 (k := k) (x := m+t-k+k-t) (by omega)
      rw [show m+t-k+k-t = m by omega, (wb_mod2 (k := k) (x := m) (by omega)).1 (by omega)]
      omega
  · intro q hq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hq
    show ((q+k-t)%k+t)%k = q
    have h1 := wb_mod2 (k := k) (x := q+k-t) (by omega)
    by_cases hc : q < t
    · rw [h1.1 (by omega)]
      have h2 := wb_mod2 (k := k) (x := q+k-t+t) (by omega)
      rw [show q+k-t+t = q+k by omega, (wb_mod2 (k := k) (x := q+k) (by omega)).2 (by omega)]
      omega
    · rw [h1.2 (by omega)]
      rw [show q+k-t-k+t = q by omega]
      exact (wb_mod2 (k := k) (x := q) (by omega)).1 hq.1
  · intro m hm
    simp only [Finset.mem_coe, Finset.mem_range] at hm
    show ((m+t)%k+k-t)%k = m
    have h1 := wb_mod2 (k := k) (x := m+t) (by omega)
    by_cases hc : m+t < k
    · rw [h1.1 hc]
      rw [show m+t+k-t = m+k by omega, (wb_mod2 (k := k) (x := m+k) (by omega)).2 (by omega)]
      omega
    · rw [h1.2 (by omega)]
      rw [show m+t-k+k-t = m by omega]
      exact (wb_mod2 (k := k) (x := m) (by omega)).1 (by omega)

theorem wb_half {k W t : ℕ} (ht : t < k) (hW : W ≤ k) :
    ∏ q ∈ range k, (if (q+k-t)%k < W then 2 else 4) = 2^W*4^(k-W) := by
  rw [Finset.prod_ite]
  have h1 := wb_win_cnt ht hW
  have h2 := Finset.card_filter_add_card_filter_not (s := range k) (fun q => (q+k-t)%k < W)
  rw [Finset.card_range] at h2
  simp only [Finset.prod_const, h1]
  congr 2
  omega

theorem wb_pow4 (a : ℕ) : 4^a = 2^(2*a) := by
  rw [show (4:ℕ) = 2^2 by norm_num, ← pow_mul]

theorem wb_Q_eq {k W : ℕ} (hW : W ≤ k) : wbQ k W = 2^(4*k-W) := by
  unfold wbQ
  rw [wb_pow4]
  have : 2^(2*(2*k)) = 2^W*2^(4*k-W) := by rw [← pow_add]; congr 1; omega
  rw [this, Nat.mul_div_cancel_left _ (Nat.pow_pos (by norm_num))]

theorem wb_reS_eq {k W : ℕ} (opp : Bool) {t : ℕ} (ht : t < k) (hW : W ≤ k) :
    wbPre (wbReS k W opp t) (2*k) = wbQ k W := by
  unfold wbPre
  rw [two_mul, Finset.prod_range_add, wb_Q_eq hW]
  have hA : ∀ q ∈ range k, wbReS k W opp t q =
      if opp = false then (if (q+k-t)%k < W then 2 else 4) else 4 := by
    intro q hq
    have hq := Finset.mem_range.1 hq
    unfold wbReS wbInWin wbJx wbAxQ
    cases opp <;> simp [hq, Nat.not_le.2 hq]
  have hB : ∀ q ∈ range k, wbReS k W opp t (k+q) =
      if opp = false then 4 else (if (q+k-t)%k < W then 2 else 4) := by
    intro q hq
    unfold wbReS wbInWin wbJx wbAxQ
    cases opp <;> simp
  rw [Finset.prod_congr rfl hA, Finset.prod_congr rfl hB]
  have h4 : ∏ q ∈ range k, (4:ℕ) = 4^k := by simp
  have hh := wb_half ht hW
  cases opp
  · simp only [if_true, h4, hh]
    rw [wb_pow4, wb_pow4, ← pow_add, ← pow_add]; congr 1; omega
  · simp only [Bool.true_eq_false, if_false, h4, hh]
    rw [wb_pow4, wb_pow4, ← pow_add, ← pow_add]; congr 1; omega

theorem wb_mix {n : ℕ} {R r s : ℕ → ℕ} (hr : ∀ p < n, r p ≤ R p) (hs : ∀ p < n, s p ≤ R p) {m : ℕ}
    (hm : m ≤ n) : wbPre s m*∏ p ∈ Ico m n, r p ≤ wbPre R n := by
  unfold wbPre
  rw [← Finset.prod_range_mul_prod_Ico R hm]
  refine Nat.mul_le_mul (Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => hs p ?_))
    (Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => hr p ?_))
  · have := Finset.mem_range.1 hp; omega
  · have := Finset.mem_Ico.1 hp; omega

section Cost

variable {k W : ℕ} (opp : Bool) {t : ℕ} (J : ℕ → Bool)

theorem wbSite_le_reS (p : ℕ) :
    wbRin (wbCls k W opp t J p) ≤ wbReS k W opp t p ∧ wbRout (wbCls k W opp t J p) ≤ wbReS k W opp t p := by
  rw [wbReS_eq k W opp t J p]
  have := wbCls_lt6 k W opp t J p
  generalize wbCls k W opp t J p = c at *
  interval_cases c <;> decide

theorem wbReS_le4 (p : ℕ) : wbReS k W opp t p ≤ 4 := by
  unfold wbReS; split_ifs <;> omega

theorem wb_K1 {k W : ℕ} (hW : 5*W ≤ k) : 12^k*(W+1) ≤ wbQ k W := by
  unfold wbQ
  rw [Nat.le_div_iff_mul_le (Nat.pow_pos (by norm_num))]
  obtain ⟨r, rfl⟩ : ∃ r, k = 5*W+r := ⟨k-5*W, by omega⟩
  have h1 : W+1 ≤ 2^W := Nat.succ_le_of_lt Nat.lt_two_pow_self
  have h2 : 3^(5*W+r)*4^W ≤ 4^(5*W+r) := by
    calc 3^(5*W+r)*4^W = (3^5*4)^W*3^r := by rw [pow_add, pow_mul, mul_pow]; ring
      _ ≤ (4^5)^W*4^r := Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) _) (Nat.pow_le_pow_left (by norm_num) _)
      _ = 4^(5*W+r) := by rw [pow_add, pow_mul]
  have h3 : (W+1)*2^W ≤ 4^W := by
    calc (W+1)*2^W ≤ 2^W*2^W := Nat.mul_le_mul_right _ h1
      _ = 4^W := by rw [← mul_pow]; norm_num
  have e : 12^(5*W+r) = 4^(5*W+r)*3^(5*W+r) := by rw [← mul_pow]; norm_num
  calc 12^(5*W+r)*(W+1)*2^W = 12^(5*W+r)*((W+1)*2^W) := by ring
    _ ≤ 12^(5*W+r)*4^W := Nat.mul_le_mul_left _ h3
    _ = 4^(5*W+r)*(3^(5*W+r)*4^W) := by rw [e]; ring
    _ ≤ 4^(5*W+r)*4^(5*W+r) := Nat.mul_le_mul_left _ h2
    _ = 4^(2*(5*W+r)) := by rw [← pow_add]; congr 1; omega

theorem wbm_costD_done : type_of% @wbm_costD := by
  intro k W opp t J hk hW ht
  have hW' : W ≤ k := by omega
  have hE := wb_reS_eq (k := k) (W := W) opp ht hW'
  have hbound : ∀ p < 2*k, wbRin (wbCls k W opp t J p) ≤ wbReS k W opp t p ∧
      wbRout (wbCls k W opp t J p) ≤ wbReS k W opp t p := fun p _ => wbSite_le_reS opp J p
  have hr : ∀ p < 2*k, wbRin (wbCls k W opp t J p) ≤ wbReS k W opp t p := fun p hp => (hbound p hp).1
  have hs : ∀ p < 2*k, wbRout (wbCls k W opp t J p) ≤ wbReS k W opp t p := fun p hp => (hbound p hp).2
  have hQ := wbm_Q_ge k W hW'
  have hkQ : k ≤ wbQ k W := le_trans (Nat.lt_pow_self (by norm_num)).le hQ
  have hQ16 : wbQ k W ≤ 16^k := by
    unfold wbQ
    refine le_trans (Nat.div_le_self _ _) ?_
    rw [pow_mul]; norm_num
  have hpre := wbSite_preRin (k := k) (W := W) opp t J
  have hK1 := wb_K1 hW
  refine ⟨?_, ?_, hE, ?_⟩
  · have h12 : 1 ≤ 12^k := Nat.one_le_pow _ _ (by norm_num)
    have : (wbPre (fun p => wbRin (wbCls k W opp t J p)) (2*k)+1)*(W+1) ≤ 2*(wbQ k W+1) := by
      calc _ ≤ (12^k+1)*(W+1) := Nat.mul_le_mul_right _ (by omega)
        _ ≤ (2*12^k)*(W+1) := Nat.mul_le_mul_right _ (by omega)
        _ = 2*(12^k*(W+1)) := by ring
        _ ≤ 2*(wbQ k W+1) := by omega
    calc _ = ((wbPre (fun p => wbRin (wbCls k W opp t J p)) (2*k)+1)*(W+1))*(2*k+1) := by ring
      _ ≤ (2*(wbQ k W+1))*(2*k+1) := Nat.mul_le_mul_right _ this
      _ = _ := by ring
  · unfold wbYCost
    have hterm : ∀ m ∈ range (2*k), wbPre (fun p => wbRout (wbCls k W opp t J p)) (m+1)*
        ∏ p ∈ Ico m (2*k), wbRin (wbCls k W opp t J p) ≤ 4*wbQ k W := by
      intro m hm
      have hm := Finset.mem_range.1 hm
      rw [wbPre_succ, mul_assoc]
      have e1 := wb_mix (n := 2*k) hr hs (m := m) hm.le
      calc _ = (fun p => wbRout (wbCls k W opp t J p)) m*(wbPre (fun p => wbRout (wbCls k W opp t J p)) m*
              ∏ p ∈ Ico m (2*k), wbRin (wbCls k W opp t J p)) := by ring
        _ ≤ 4*wbPre (wbReS k W opp t) (2*k) := by
            refine Nat.mul_le_mul ?_ e1
            exact le_trans (hs m hm) (wbReS_le4 opp m)
        _ = _ := by rw [hE]
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
    have hA : 2*k*(4*wbQ k W) ≤ (2*k+1)*(4*wbQ k W) := Nat.mul_le_mul_right _ (by omega)
    have hB : (2*k+1)*(2*k+1) ≤ (2*k+1)*(4*wbQ k W+8) := Nat.mul_le_mul_left _ (by omega)
    nlinarith [hsum, hA, hB]
  · unfold wbYSpan wbYOut wbYSz
    have hterm : ∀ m ∈ range (2*k), wbPre (fun p => wbRout (wbCls k W opp t J p)) m*
        ∏ p ∈ Ico m (2*k), wbRin (wbCls k W opp t J p) ≤ wbQ k W := by
      intro m hm
      have hm := Finset.mem_range.1 hm
      rw [← hE]
      exact wb_mix (n := 2*k) hr hs (m := m) hm.le
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
    have hl : wbPre (fun p => wbRout (wbCls k W opp t J p)) (2*k) ≤ wbQ k W := by
      rw [← hE]
      have := wb_mix (n := 2*k) hr hs (m := 2*k) le_rfl
      simpa using this
    have h3 : 2*k*wbQ k W ≤ 2*k*16^k := Nat.mul_le_mul_left _ hQ16
    unfold wbArD
    nlinarith [hsum, hl, h3, hQ16]

end Cost

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabM5` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables: the window sites and the anchors
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam Polynomial Finset

theorem wb_cyc {k W t q : ℕ} (ht : t < k) (hq : q < k) (hW : W ≤ k) :
    (∃ j < W, (t+j)%k = q) ↔ (q+k-t)%k < W := by
  constructor
  · rintro ⟨j, hj, hjq⟩
    have h1 := wb_mod2 (k := k) (x := t+j) (by omega)
    have h2 := wb_mod2 (k := k) (x := q+k-t) (by omega)
    by_cases h : t+j < k
    · have := h1.1 h
      have h3 : q+k-t = j+k := by omega
      rw [h3] at h2 ⊢
      have h4 := wb_mod2 (k := k) (x := j+k) (by omega)
      rw [h4.2 (by omega)]; omega
    · have := h1.2 (by omega)
      have h3 : q+k-t = j := by omega
      rw [h3, (wb_mod2 (k := k) (x := j) (by omega)).1 (by omega)]; exact hj
  · intro h
    refine ⟨(q+k-t)%k, h, ?_⟩
    have h2 := wb_mod2 (k := k) (x := q+k-t) (by omega)
    by_cases hc : q < t
    · rw [h2.1 (by omega)]
      have h4 := wb_mod2 (k := k) (x := t+(q+k-t)) (by omega)
      rw [h4.2 (by omega)]; omega
    · rw [h2.2 (by omega)]
      have h4 := wb_mod2 (k := k) (x := t+(q+k-t-k)) (by omega)
      rw [h4.1 (by omega)]; omega

theorem wb_mem_sites {k W : ℕ} [NeZero k] (hW : W ≤ k) (opp : Bool) (t : Fin k)
    (i : Fin k ⊕ Fin k) :
    i ∈ selectorLowMixedCyclicSites hW opp t ↔ wbInWin k W opp t.val (wbSiteP i) = true := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  unfold selectorLowMixedCyclicSites
  rw [Finset.mem_map]
  change (∃ a ∈ (Finset.univ : Finset (Fin W)),
    selectorLowCyclicAxis opp (selectorLowCyclicWindowIndex hW t a) = i) ↔ _
  rcases i with q | q <;> cases opp <;>
    simp [selectorLowCyclicAxis, selectorLowCyclicWindowIndex, wbInWin, wbSiteP, wbJx, wbAxQ,
      Fin.ext_iff, Fin.val_add]
  · have hq := q.isLt
    have hc := wb_cyc (k := k) (W := W) (t := t.val) (q := q.val) t.isLt hq hW
    simp only [show ¬ k ≤ q.val by omega, decide_false, true_and]
    rw [← hc]
    constructor
    · rintro ⟨a, h⟩; exact ⟨a, a.isLt, h⟩
    · rintro ⟨j, hj, h⟩; exact ⟨⟨j, hj⟩, h⟩
  · intro h
    have := q.isLt
    have := of_decide_eq_true h; omega
  · have hq := q.isLt
    have hc := wb_cyc (k := k) (W := W) (t := t.val) (q := q.val) t.isLt hq hW
    rw [← hc]
    constructor
    · rintro ⟨a, h⟩; exact ⟨a, a.isLt, h⟩
    · rintro ⟨j, hj, h⟩; exact ⟨⟨j, hj⟩, h⟩

/-- The label code of site `i` of a key. -/
def wbEd {k : ℕ} (κ : Fin k ⊕ Fin k → Bool × Bool) (i : Fin (k+k)) : ℕ :=
  (if (κ (finSumFinEquiv.symm i)).1 then 1 else 0)+(if (κ (finSumFinEquiv.symm i)).2 then 2 else 0)

/-- The emit digit of site `i` of a key. -/
def wbDd (k W : ℕ) (opp : Bool) (t : ℕ) (κ : Fin k ⊕ Fin k → Bool × Bool) (i : Fin (k+k)) : ℕ :=
  if wbInWin k W opp t i.val then (if lowWindowMixedPair κ (finSumFinEquiv.symm i) then 1 else 0)
  else wbEd κ i

theorem wb_symm_cases {k : ℕ} (i : Fin (k+k)) :
    (i.val < k ∧ ∃ q : Fin k, finSumFinEquiv.symm i = Sum.inl q ∧ q.val = i.val) ∨
    (k ≤ i.val ∧ ∃ q : Fin k, finSumFinEquiv.symm i = Sum.inr q ∧ k+q.val = i.val) := by
  have h := congrArg Fin.val (finSumFinEquiv.apply_symm_apply i)
  rcases hs : finSumFinEquiv.symm i with q | q
  · rw [hs] at h
    left
    simp at h
    refine ⟨by omega, q, rfl, h⟩
  · rw [hs] at h
    right
    simp at h
    refine ⟨by omega, q, rfl, by omega⟩

theorem wb_site_d {k W : ℕ} [NeZero k] (hW : W ≤ k) (opp : Bool) (t : Fin k)
    (κ : Fin k ⊕ Fin k → Bool × Bool)
    (hκ : ∀ q : Fin k, (Sum.inl q ∈ selectorLowMixedCyclicSites hW opp t → (κ (.inl q)).2 = false) ∧
      (Sum.inr q ∈ selectorLowMixedCyclicSites hW opp t → (κ (.inr q)).1 = false))
    (i : Fin (k+k)) :
    wbDd k W opp t.val κ i < wbReS k W opp t.val i.val ∧
      wbDd k W opp t.val κ i*(wbCmS k W opp t.val i.val/4^i.val) = wbEd κ i := by
  have h4 : 0 < 4^i.val := Nat.pow_pos (by norm_num)
  have hdiv : wbCmS k W opp t.val i.val/4^i.val =
      (if wbInWin k W opp t.val i.val ∧ k ≤ i.val then 2 else 1) := by
    unfold wbCmS; rw [Nat.mul_div_cancel _ h4]
  rw [hdiv]
  unfold wbDd wbReS
  by_cases hw : wbInWin k W opp t.val i.val = true
  · have hmem := (wb_mem_sites hW opp t (finSumFinEquiv.symm i)).2 (by
      rcases wb_symm_cases i with ⟨_, q, hq, hqi⟩ | ⟨_, q, hq, hqi⟩ <;> rw [hq] <;> simpa [wbSiteP, hqi] using hw)
    simp only [hw, if_true, true_and, and_true, decide_true]
    unfold wbEd
    rcases wb_symm_cases i with ⟨hlt, q, hq, hqi⟩ | ⟨hge, q, hq, hqi⟩
    · rw [hq] at hmem
      have := (hκ q).1 hmem
      simp only [hq, lowWindowMixedPair, this, if_neg (show ¬ k ≤ i.val by omega)]
      split_ifs <;> first | omega | simp_all | contradiction
    · rw [hq] at hmem
      have := (hκ q).2 hmem
      simp only [hq, lowWindowMixedPair, this, if_pos hge]
      split_ifs <;> first | omega | simp_all | contradiction
  · have hw' : wbInWin k W opp t.val i.val = false := by simpa using hw
    simp only [hw', Bool.false_eq_true, if_false, false_and]
    unfold wbEd
    split_ifs <;> omega

theorem wbm_anchor_done : type_of% @wbm_anchor := by
  intro k W _ hW opp t κ hκ
  have hsite := wb_site_d hW opp t κ hκ
  set D : ℕ → ℕ := fun p => if h : p < k+k then wbDd k W opp t.val κ ⟨p,h⟩ else 0 with hD
  have hDv : ∀ i : Fin (k+k), D i.val = wbDd k W opp t.val κ i := by
    intro i; simp only [hD, dif_pos i.isLt]
  have hemit : wbEmitIdx k W opp t.val κ = ∑ p ∈ range (2*k), D p*wbPre (wbReS k W opp t.val) p := by
    rw [two_mul, ← Fin.sum_univ_eq_sum_range (fun p => D p*wbPre (wbReS k W opp t.val) p) (k+k)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hDv]; rfl
  have hlt : ∀ p < 2*k, D p < wbReS k W opp t.val p := by
    intro p hp
    have := (hsite ⟨p, by omega⟩).1
    rw [← hDv ⟨p, by omega⟩] at this; exact this
  obtain ⟨hbd, hdig⟩ := wbDigSum (R := wbReS k W opp t.val) D (2*k) hlt
  rw [← hemit] at hbd hdig
  refine ⟨hbd, ?_⟩
  unfold wbCode wbLin l2wKeyCode
  rw [two_mul] at hdig ⊢
  rw [← Fin.sum_univ_eq_sum_range (fun p => wbDig (wbReS k W opp t.val) (wbEmitIdx k W opp t.val κ) p*
    wbCmS k W opp t.val p) (k+k)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [hdig i.val (by omega), hDv]
  have h4 : 0 < 4^i.val := Nat.pow_pos (by norm_num)
  have hc : wbCmS k W opp t.val i.val = (wbCmS k W opp t.val i.val/4^i.val)*4^i.val := by
    unfold wbCmS; rw [Nat.mul_div_cancel _ h4]
  rw [hc, ← mul_assoc, (hsite i).2]
  rfl

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabM6` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables: the channel of a rank (mask, axis, budget)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam Polynomial Finset

theorem wb_siteBit_symm {M : ℕ} (m : Fin (Fintype.card (LowRunSite M))) :
    l2wbvSiteBit ((selectorLowGradedSiteRank M).symm m) = m.val := by
  rcases hs : (selectorLowGradedSiteRank M).symm m with q | q
  · have := (l2wc_siteRank_inl m q).1 hs
    simp [l2wbvSiteBit, this]
  · have := (l2wc_siteRank_inr m q).1 hs
    simp [l2wbvSiteBit, this]

theorem wbm_channel_done : type_of% @wbm_channel := by
  intro x _ hp plan side a' g u ha hg hu
  set M := mid x hp with hM
  set cut := selectorLowFullFoldCutoff M with hcut
  set T := plan.shiftsL.length*plan.shiftsR.length with hT
  have hS := l2wc_sites M
  have hj2 : a' ≤ 2*M := by have := l2wc_cutoff_le M; omega
  have hjS : a' ≤ Fintype.card (LowRunSite M) := by rw [hS]; exact hj2
  have ht' : g < (Fintype.card (LowRunSite M)).choose a' := by rw [hS]; exact hg
  let lr := (finProdFinEquiv (m := plan.shiftsL.length) (n := plan.shiftsR.length)).symm ⟨u,hu⟩
  let e : ↥(lowRunChannels M cut) × Fin plan.shiftsL.length × Fin plan.shiftsR.length :=
    (selectorLowGradedChannel M cut ⟨⟨a',ha⟩,⟨g,ht'⟩⟩,lr.1,lr.2)
  have hRank : ((l2Rank x hp plan) e).val = (l2wcPre (2*M) a'+g)*T+u := by
    have h1 : (finProdFinEquiv (lr.1,lr.2)).val = u := by
      simp only [lr,Prod.mk.eta,Equiv.apply_symm_apply]
    have h2 := l2wc_rank_val (M := M) (cutoff := cut) (sL := plan.shiftsL.length)
      (sR := plan.shiftsR.length) ⟨a',ha⟩ ⟨g,ht'⟩ lr.1 lr.2
    rw [h1] at h2
    change ((selectorLowGradedCopyRank M cut plan.shiftsL.length plan.shiftsR.length) e).val = _
    rw [h2]
    unfold l2wcPre
    simp only [hS]
    rfl
  have hc : (l2wcPre (2*M) a'+g)*T+u < l2Copies x hp plan := hRank ▸ ((l2Rank x hp plan) e).isLt
  have hsymm : (l2Rank x hp plan).symm ⟨_,hc⟩ = e := by
    rw [Equiv.symm_apply_eq]; exact Fin.ext hRank.symm
  let sites : Fin (Fintype.card (LowRunSite M)) ≃ ↥(Finset.univ : Finset (LowRunSite M)) :=
    (selectorLowGradedSiteRank M).symm.trans
      (Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _)).symm
  set ch := ((l2Rank x hp plan).symm ⟨_,hc⟩).1.val with hch
  have hch' : ch = (selectorSubsetPackedRoute sites a' ⟨g,ht'⟩).val := by
    rw [hch,hsymm]; rfl
  set a := (selectorSubsetSequence hjS g).coords with ha_def
  have hav := (selectorSubsetSequence hjS g).coords_valid
  have hmem : ∀ s, s ∈ ch ↔ ∃ i : Fin a', (selectorLowGradedSiteRank M).symm
      ⟨a i.val,hav.1 i.val i.isLt⟩ = s := by
    intro s
    rw [hch',selectorSubsetPackedRoute_mem_coords sites hjS ⟨g,ht'⟩ s]
    rfl
  have hl : ∀ q : Fin M, Sum.inl q ∈ ch ↔ ∃ i < a', a i = q.val := by
    intro q
    rw [hmem]
    simp only [l2wc_siteRank_inl]
    exact ⟨fun ⟨i,h⟩ => ⟨i.val,i.isLt,h⟩,fun ⟨i,hi,h⟩ => ⟨⟨i,hi⟩,h⟩⟩
  have hr : ∀ q : Fin M, Sum.inr q ∈ ch ↔ ∃ i < a', a i = M+q.val := by
    intro q
    rw [hmem]
    simp only [l2wc_siteRank_inr]
    exact ⟨fun ⟨i,h⟩ => ⟨i.val,i.isLt,h⟩,fun ⟨i,hi,h⟩ => ⟨⟨i,hi⟩,h⟩⟩
  have hmono : ∀ i i', i < i' → i' < a' → a i < a i' := hav.2
  have haS : ∀ i < a', a i < M+M := fun i hi => by
    have := hav.1 i hi; change a i < Fintype.card (LowRunSite M) at this; omega
  have hco : wbChCo (2*M) a' g = a := by
    unfold wbChCo
    rw [dif_pos hj2, ha_def]
    exact (l2wc_seq_congr hS hjS hj2 g).symm
  have hA : wbCntN M a' (wbChCo (2*M) a' g) = ((Finset.range a').filter fun i => a i < M).card := by
    unfold wbCntN; rw [hco]
  have hcnt : ((Finset.range a').filter fun i => a i < M).card +
      ((Finset.range a').filter fun i => ¬ a i < M).card = a' := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.range a') (fun i => a i < M)
    rwa [Finset.card_range] at this
  have hL := l2wc_count_left a hmono ch hl
  have hR := l2wc_count_right a hmono haS ch hr
  rw [← hA] at hL hcnt
  set A := wbCntN M a' (wbChCo (2*M) a' g) with hAdef
  have hRc : (Finset.univ.filter fun q : Fin M => Sum.inr q ∈ ch).card = a'-A := by rw [hR]; exact Nat.eq_sub_of_add_eq' hcnt
  have hu0 : selectorLowChannelAxisUsed false false ch = A := by
    unfold selectorLowChannelAxisUsed; simpa [selectorLowCyclicAxis] using hL
  have hu1 : selectorLowChannelAxisUsed false true ch = a'-A := by
    unfold selectorLowChannelAxisUsed; simpa [selectorLowCyclicAxis] using hRc
  have hu2 : selectorLowChannelAxisUsed true false ch = a'-A := by
    unfold selectorLowChannelAxisUsed; simpa [selectorLowCyclicAxis] using hRc
  have hu3 : selectorLowChannelAxisUsed true true ch = A := by
    unfold selectorLowChannelAxisUsed; simpa [selectorLowCyclicAxis] using hL
  have hchan : l2wbvoChan x hp plan ((l2wcPre (2*M) a'+g)*T+u) = ch := by
    unfold l2wbvoChan; rw [dif_pos hc]
  have hopp : l2wbvoOpp x hp plan side ((l2wcPre (2*M) a'+g)*T+u) =
      selectorLowCyclicChannelAxis side ch := by
    unfold l2wbvoOpp; rw [hchan]
  refine ⟨?_, ?_, ?_⟩
  · rw [hchan]
    unfold l2wbvChMask wbChMask
    rw [hco]
    symm
    refine Finset.sum_bij (fun i hi => (selectorLowGradedSiteRank M).symm
        ⟨a i, hav.1 i (Finset.mem_range.1 hi)⟩) ?_ ?_ ?_ ?_
    · intro i hi
      exact (hmem _).2 ⟨⟨i, Finset.mem_range.1 hi⟩, rfl⟩
    · intro i hi i' hi' h
      have := congrArg (selectorLowGradedSiteRank M) h
      simp only [Equiv.apply_symm_apply, Fin.mk.injEq] at this
      exact l2wc_inj hmono (Finset.mem_range.1 hi) (Finset.mem_range.1 hi') this
    · intro s hs
      obtain ⟨i, hi⟩ := (hmem s).1 hs
      exact ⟨i.val, Finset.mem_range.2 i.isLt, hi⟩
    · intro i hi
      rw [wb_siteBit_symm]
  · rw [hopp]
    unfold wbChOpp wbOpp selectorLowCyclicChannelAxis
    rw [← hAdef]
    cases side
    · rw [hu0, hu1]; simp
    · rw [hu2, hu3]; simp
  · unfold l2wbvoRem wbChRem wbRemOf
    rw [hchan, hopp, selectorLowCyclicChannelAxis_used]
    rw [← hAdef]
    cases side
    · rw [hu0, hu1]
    · rw [hu2, hu3, max_comm]

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabM7` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables: the rare set of a window coordinate
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam Polynomial Finset

theorem wb_jx_axis {k W : ℕ} [NeZero k] (hW : W ≤ k) (opp : Bool) (start : Fin k) (j' : Fin W) :
    wbJx k start.val (wbSiteP (selectorLowCyclicAxis opp
      (selectorLowCyclicWindowIndex hW start j'))) = j'.val := by
  have hk := start.isLt
  have hj := j'.isLt
  have hv : (selectorLowCyclicWindowIndex hW start j').val = (start.val+j'.val)%k := by
    unfold selectorLowCyclicWindowIndex
    simp [Fin.val_add]
  have hs := (selectorLowCyclicWindowIndex hW start j').isLt
  generalize (selectorLowCyclicWindowIndex hW start j') = s at hv hs
  have h1 := wb_mod2 (k := k) (x := start.val+j'.val) (by omega)
  have key : (s.val+k-start.val)%k = j'.val := by
    have h2 := wb_mod2 (k := k) (x := s.val+k-start.val) (by omega)
    by_cases hc : start.val+j'.val < k
    · rw [h1.1 hc] at hv
      rw [show s.val+k-start.val = j'.val+k by omega, (wb_mod2 (k := k) (x := j'.val+k) (by omega)).2 (by omega)]
      omega
    · rw [h1.2 (by omega)] at hv
      rw [show s.val+k-start.val = j'.val by omega, (wb_mod2 (k := k) (x := j'.val) (by omega)).1 (by omega)]
  cases opp
  · simp only [selectorLowCyclicAxis, wbSiteP, Bool.false_eq_true, if_false, Sum.elim_inl, wbJx, wbAxQ]
    rw [if_pos hs]; exact key
  · simp only [selectorLowCyclicAxis, wbSiteP, if_true, Sum.elim_inr, wbJx, wbAxQ]
    rw [if_neg (by omega), Nat.add_sub_cancel_left]; exact key

theorem wb_coord_core {k W : ℕ} [NeZero k] (hW : W ≤ k) (opp : Bool) (start : Fin k) {j q : ℕ}
    (hq : q < W.choose j) (i : Fin k ⊕ Fin k) :
    i ∈ (selectorSubsetPackedRoute (l2wSiteDecode hW opp start) j ⟨q,hq⟩).val.map
        (Function.Embedding.subtype _) ↔
      i ∈ selectorLowMixedCyclicSites hW opp start ∧
        wbJof W j q (wbJx k start.val (wbSiteP i)) = true := by
  have hjW : j ≤ W := by
    by_contra h
    rw [Nat.choose_eq_zero_of_lt (by omega)] at hq; omega
  have hseq := (selectorSubsetSequence hjW q).coords_valid
  have hJ : wbJof W j q (wbJx k start.val (wbSiteP i)) = true ↔
      ∃ ii < j, (selectorSubsetSequence hjW q).coords ii = wbJx k start.val (wbSiteP i) := by
    unfold wbJof wbChCo
    rw [dif_pos hjW]
    simp [Finset.mem_range]
  rw [hJ, Finset.mem_map]
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨ii, hii⟩ := (selectorSubsetPackedRoute_mem_coords (l2wSiteDecode hW opp start) hjW
      ⟨q,hq⟩ a).1 ha
    have hai : a.val = selectorLowCyclicAxis opp (selectorLowCyclicWindowIndex hW start
        ⟨(selectorSubsetSequence hjW q).coords ii.val, hseq.1 ii.val ii.isLt⟩) := by
      rw [← hii]; rfl
    refine ⟨a.property, ii.val, ii.isLt, ?_⟩
    rw [hai, wb_jx_axis]
  · rintro ⟨hmem, ii, hii, hco⟩
    have hmem' := hmem
    unfold selectorLowMixedCyclicSites at hmem'
    rw [Finset.mem_map] at hmem'
    obtain ⟨j', _, hj'⟩ := hmem'
    have hj'' : selectorLowCyclicAxis opp (selectorLowCyclicWindowIndex hW start j') = i := hj'
    have hjx : wbJx k start.val (wbSiteP i) = j'.val := by rw [← hj'']; exact wb_jx_axis hW opp start j'
    rw [hjx] at hco
    refine ⟨⟨i, hmem⟩, ?_, rfl⟩
    refine (selectorSubsetPackedRoute_mem_coords (l2wSiteDecode hW opp start) hjW ⟨q,hq⟩ _).2
      ⟨⟨ii, hii⟩, ?_⟩
    apply Subtype.ext
    change selectorLowCyclicAxis opp (selectorLowCyclicWindowIndex hW start
        ⟨(selectorSubsetSequence hjW q).coords ii, _⟩) = i
    rw [← hj'']
    congr 3

theorem wbm_coord_done : type_of% @wbm_coord := by
  intro x _ hp _ hW G hs j q hj hq hc i
  have hjc : j < l2wCapOf x hp G.rem+1 := by omega
  have hsig : finSigmaFinEquiv.symm ⟨l2wcPre (l2Win x hp) j+q, hc⟩ =
      (⟨⟨j, hjc⟩, ⟨q, hq⟩⟩ : Σ j : Fin (l2wCapOf x hp G.rem+1), Fin ((l2Win x hp).choose j.val)) := by
    rw [Equiv.symm_apply_eq]
    apply Fin.ext
    rw [finSigmaFinEquiv_apply]
    simp only [l2wcPre, Fin.coe_castLE]
    rw [← Fin.sum_univ_eq_sum_range (fun i => (l2Win x hp).choose i) j]
  have hco : (l2wCoord x hp hW G ⟨_, hc⟩).val =
      (selectorSubsetPackedRoute (l2wSiteDecode hW G.opp (l2wStart x hp G)) j ⟨q, hq⟩).val := by
    have e1 : l2wCoord x hp hW G ⟨_, hc⟩ =
        (@l2wGraded {u // l2wInside x hp hW G u} (Finset.Subtype.fintype _) _ _
          (l2wSiteDecode hW G.opp (l2wStart x hp G)) (l2wCapOf x hp G.rem))
          (finSigmaFinEquiv.symm ⟨_, hc⟩) := rfl
    rw [e1, hsig]
    rfl
  rw [hco]
  have : (l2wStart x hp G).val = G.start := Nat.mod_eq_of_lt hs
  have h2 := wb_coord_core hW G.opp (l2wStart x hp G) hq i
  rw [this] at h2
  exact h2

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabM8` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables: the per-site factors of the contraction
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam Polynomial Finset

section Contr

variable {k W : ℕ} [NeZero k] (hW : W ≤ k) (opp : Bool) (t : Fin k)
  (Jset : Finset (Fin k ⊕ Fin k)) (Jf : ℕ → Bool)

/-- The output digit of site `i`. -/
def wbOd (W : ℕ) (κ : Fin k ⊕ Fin k → Bool × Bool) (i : Fin k ⊕ Fin k) : ℕ :=
  if i ∈ Jset then 0 else wbDd k W opp t.val κ (finSumFinEquiv i)

theorem wbSiteP_eq (i : Fin k ⊕ Fin k) : wbSiteP i = (finSumFinEquiv i).val := by
  rcases i with q | q <;> simp [wbSiteP, Nat.add_comm]

theorem wb_cls_eq
    (hJ : ∀ i, i ∈ Jset ↔ i ∈ selectorLowMixedCyclicSites hW opp t ∧
      Jf (wbJx k t.val (wbSiteP i)) = true) (i : Fin k ⊕ Fin k) :
    wbCls k W opp t.val Jf (wbSiteP i) =
      (if i ∈ Jset then 4 else if i ∈ selectorLowMixedCyclicSites hW opp t then 2 else 0) +
        (match i with | .inl _ => 0 | .inr _ => 1) := by
  have hm := wb_mem_sites hW opp t i
  have hj := hJ i
  unfold wbCls
  rcases i with q | q
  · have hp : wbSiteP (Sum.inl q : Fin k ⊕ Fin k) < k := by simp [wbSiteP]
    rw [if_pos hp]
    by_cases hw : wbInWin k W opp t.val (wbSiteP (Sum.inl q)) = true
    · by_cases hjf : Jf (wbJx k t.val (wbSiteP (Sum.inl q))) = true
      · have : (Sum.inl q : Fin k ⊕ Fin k) ∈ Jset := hj.2 ⟨hm.2 hw, hjf⟩
        simp [hw, hjf, this]
      · have : (Sum.inl q : Fin k ⊕ Fin k) ∉ Jset := fun h => hjf (hj.1 h).2
        simp [hw, hjf, this, hm.2 hw]
    · have h1 : (Sum.inl q : Fin k ⊕ Fin k) ∉ Jset := fun h => hw (hm.1 (hj.1 h).1)
      have h2 : (Sum.inl q : Fin k ⊕ Fin k) ∉ selectorLowMixedCyclicSites hW opp t := fun h => hw (hm.1 h)
      simp [hw, h1, h2]
  · have hp : ¬ wbSiteP (Sum.inr q : Fin k ⊕ Fin k) < k := by simp [wbSiteP]
    rw [if_neg hp]
    by_cases hw : wbInWin k W opp t.val (wbSiteP (Sum.inr q)) = true
    · by_cases hjf : Jf (wbJx k t.val (wbSiteP (Sum.inr q))) = true
      · have : (Sum.inr q : Fin k ⊕ Fin k) ∈ Jset := hj.2 ⟨hm.2 hw, hjf⟩
        simp [hw, hjf, this]
      · have : (Sum.inr q : Fin k ⊕ Fin k) ∉ Jset := fun h => hjf (hj.1 h).2
        simp [hw, hjf, this, hm.2 hw]
    · have h1 : (Sum.inr q : Fin k ⊕ Fin k) ∉ Jset := fun h => hw (hm.1 (hj.1 h).1)
      have h2 : (Sum.inr q : Fin k ⊕ Fin k) ∉ selectorLowMixedCyclicSites hW opp t := fun h => hw (hm.1 h)
      simp [hw, h1, h2]

theorem wb_factor
    (hJ : ∀ i, i ∈ Jset ↔ i ∈ selectorLowMixedCyclicSites hW opp t ∧
      Jf (wbJx k t.val (wbSiteP i)) = true) (κ : Fin k ⊕ Fin k → Bool × Bool)
    (i : Fin k ⊕ Fin k) (a : LowWindowLetter i)
    (hlo : wbLo (wbCls k W opp t.val Jf (wbSiteP i)) ≤ a.val)
    (hhi : a.val < wbLo (wbCls k W opp t.val Jf (wbSiteP i)) + wbRin (wbCls k W opp t.val Jf (wbSiteP i))) :
    wbMat (wbCls k W opp t.val Jf (wbSiteP i)) (wbOd opp t Jset W κ i)
        (a.val-wbLo (wbCls k W opp t.val Jf (wbSiteP i))) = l2wbvoFactor hW opp t Jset κ i a := by
  have hc := wb_cls_eq hW opp t Jset Jf hJ i
  obtain ⟨c, hcl⟩ : ∃ c, wbCls k W opp t.val Jf (wbSiteP i) = c := ⟨_, rfl⟩
  rw [hcl] at hc hlo hhi ⊢
  unfold wbOd l2wbvoFactor
  rcases i with q | q
  · by_cases hJm : (Sum.inl q : Fin k ⊕ Fin k) ∈ Jset
    · have hs := ((hJ _).1 hJm).1
      simp only [hJm, hs, if_true] at hc ⊢
      subst hc
      obtain ⟨av, hav⟩ := a
      norm_num [wbLo, wbRin] at hhi hlo
      have : av = 3 := by omega
      subst this
      simp [wbMat, lowWindowMixedBasis, lowWindowNormalBasis]
    · by_cases hs : (Sum.inl q : Fin k ⊕ Fin k) ∈ selectorLowMixedCyclicSites hW opp t
      · simp only [hJm, hs, if_true, if_false] at hc ⊢
        subst hc
        obtain ⟨av, hav⟩ := a
        norm_num [wbLo, wbRin] at hhi hlo
        have hin : wbInWin k W opp t.val (finSumFinEquiv (Sum.inl q : Fin k ⊕ Fin k)).val = true := by
          rw [← wbSiteP_eq]; exact (wb_mem_sites hW opp t _).1 hs
        unfold wbDd
        rw [if_pos hin]
        simp only [Equiv.symm_apply_apply]
        generalize lowWindowMixedPair κ (Sum.inl q) = b
        interval_cases av <;> cases b <;>
          simp [wbMat, lowWindowMixedBasis, lowWindowNormalBasis, wbLo, Fin.ext_iff]
      · simp only [hJm, hs, if_false] at hc ⊢
        subst hc
        have hin : wbInWin k W opp t.val (finSumFinEquiv (Sum.inl q : Fin k ⊕ Fin k)).val = false := by
          rw [← wbSiteP_eq]
          by_contra h
          exact hs ((wb_mem_sites hW opp t _).2 (by simpa using h))
        simp only [wbOd, hJm, if_false, wbDd, hin, Bool.false_eq_true, wbEd, Equiv.symm_apply_apply]
        obtain ⟨av, hav⟩ := a
        simp only [lowWindowMixedWeight, wbLo]
        norm_num at hav ⊢
        generalize κ (Sum.inl q) = lab
        obtain ⟨b1, b2⟩ := lab
        interval_cases av <;> cases b1 <;> cases b2 <;>
          simp [wbMat, alignedNormalForm, Fin.ext_iff]
  · by_cases hJm : (Sum.inr q : Fin k ⊕ Fin k) ∈ Jset
    · have hs := ((hJ _).1 hJm).1
      simp only [hJm, hs, if_true] at hc ⊢
      subst hc
      obtain ⟨av, hav⟩ := a
      norm_num [wbLo, wbRin] at hhi hlo
      have : av = 2 := by omega
      subst this
      simp [wbMat, lowWindowMixedBasis, lowWindowOppositeBasis]
    · by_cases hs : (Sum.inr q : Fin k ⊕ Fin k) ∈ selectorLowMixedCyclicSites hW opp t
      · simp only [hJm, hs, if_true, if_false] at hc ⊢
        subst hc
        obtain ⟨av, hav⟩ := a
        norm_num [wbLo, wbRin] at hhi hlo
        have hin : wbInWin k W opp t.val (finSumFinEquiv (Sum.inr q : Fin k ⊕ Fin k)).val = true := by
          rw [← wbSiteP_eq]; exact (wb_mem_sites hW opp t _).1 hs
        unfold wbDd
        rw [if_pos hin]
        simp only [Equiv.symm_apply_apply]
        generalize lowWindowMixedPair κ (Sum.inr q) = b
        interval_cases av <;> cases b <;>
          simp [wbMat, lowWindowMixedBasis, lowWindowOppositeBasis, wbLo, Fin.ext_iff]
      · simp only [hJm, hs, if_false] at hc ⊢
        subst hc
        have hin : wbInWin k W opp t.val (finSumFinEquiv (Sum.inr q : Fin k ⊕ Fin k)).val = false := by
          rw [← wbSiteP_eq]
          by_contra h
          exact hs ((wb_mem_sites hW opp t _).2 (by simpa using h))
        simp only [wbOd, hJm, if_false, wbDd, hin, Bool.false_eq_true, wbEd, Equiv.symm_apply_apply]
        obtain ⟨av, hav⟩ := a
        simp only [lowWindowMixedWeight, wbLo]
        norm_num at hav ⊢
        generalize κ (Sum.inr q) = lab
        obtain ⟨b1, b2⟩ := lab
        interval_cases av <;> cases b1 <;> cases b2 <;>
          simp [wbMat, alignedOppositeForm, Fin.ext_iff]

theorem wb_factor_zero
    (hJ : ∀ i, i ∈ Jset ↔ i ∈ selectorLowMixedCyclicSites hW opp t ∧
      Jf (wbJx k t.val (wbSiteP i)) = true) (κ : Fin k ⊕ Fin k → Bool × Bool)
    (i : Fin k ⊕ Fin k) (a : LowWindowLetter i)
    (h : ¬ (wbLo (wbCls k W opp t.val Jf (wbSiteP i)) ≤ a.val ∧
      a.val < wbLo (wbCls k W opp t.val Jf (wbSiteP i)) + wbRin (wbCls k W opp t.val Jf (wbSiteP i)))) :
    l2wbvoFactor hW opp t Jset κ i a = 0 := by
  have hc := wb_cls_eq hW opp t Jset Jf hJ i
  obtain ⟨c, hcl⟩ : ∃ c, wbCls k W opp t.val Jf (wbSiteP i) = c := ⟨_, rfl⟩
  rw [hcl] at hc h
  unfold l2wbvoFactor
  rcases i with q | q
  · by_cases hJm : (Sum.inl q : Fin k ⊕ Fin k) ∈ Jset
    · have hs := ((hJ _).1 hJm).1
      simp only [hJm, hs, if_true] at hc ⊢
      subst hc
      obtain ⟨av, hav⟩ := a
      norm_num [wbLo, wbRin] at h
      have : av ≠ 3 := by omega
      simp [lowWindowMixedBasis, lowWindowNormalBasis, Fin.ext_iff, this]
    · by_cases hs : (Sum.inl q : Fin k ⊕ Fin k) ∈ selectorLowMixedCyclicSites hW opp t
      · simp only [hJm, hs, if_true, if_false] at hc ⊢
        subst hc
        obtain ⟨av, hav⟩ := a
        norm_num [wbLo, wbRin] at h
        generalize lowWindowMixedPair κ (Sum.inl q) = b
        cases b <;> simp [lowWindowMixedBasis, lowWindowNormalBasis, Fin.ext_iff] <;> omega
      · simp only [hJm, hs, if_false] at hc ⊢
        subst hc
        obtain ⟨av, hav⟩ := a
        norm_num [wbLo, wbRin] at h hav
        omega
  · by_cases hJm : (Sum.inr q : Fin k ⊕ Fin k) ∈ Jset
    · have hs := ((hJ _).1 hJm).1
      simp only [hJm, hs, if_true] at hc ⊢
      subst hc
      obtain ⟨av, hav⟩ := a
      norm_num [wbLo, wbRin] at h
      have : av ≠ 2 := by omega
      simp [lowWindowMixedBasis, lowWindowOppositeBasis, Fin.ext_iff, this]
    · by_cases hs : (Sum.inr q : Fin k ⊕ Fin k) ∈ selectorLowMixedCyclicSites hW opp t
      · simp only [hJm, hs, if_true, if_false] at hc ⊢
        subst hc
        obtain ⟨av, hav⟩ := a
        norm_num [wbLo, wbRin] at h
        have : av = 2 := by
          have : av < 3 := hav
          omega
        subst this
        generalize lowWindowMixedPair κ (Sum.inr q) = b
        cases b <;> simp [lowWindowMixedBasis, lowWindowOppositeBasis, Fin.ext_iff]
      · simp only [hJm, hs, if_false] at hc ⊢
        subst hc
        obtain ⟨av, hav⟩ := a
        norm_num [wbLo, wbRin] at h hav
        omega

end Contr

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabM9` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables: the digits of the emit index and the sign
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam Polynomial Finset

section Contr

variable {k W : ℕ} [NeZero k] (hW : W ≤ k) (opp : Bool) (t : Fin k)

/-- The digits of the emit index of an anchor. -/
theorem wb_emit_dig
    (κ : Fin k ⊕ Fin k → Bool × Bool)
    (hκ : ∀ q : Fin k, (Sum.inl q ∈ selectorLowMixedCyclicSites hW opp t → (κ (.inl q)).2 = false) ∧
      (Sum.inr q ∈ selectorLowMixedCyclicSites hW opp t → (κ (.inr q)).1 = false))
    (p : Fin (k+k)) :
    wbDig (wbReS k W opp t.val) (wbEmitIdx k W opp t.val κ) p.val = wbDd k W opp t.val κ p := by
  have hsite := wb_site_d hW opp t κ hκ
  set D : ℕ → ℕ := fun p => if h : p < k+k then wbDd k W opp t.val κ ⟨p,h⟩ else 0 with hD
  have hDv : ∀ i : Fin (k+k), D i.val = wbDd k W opp t.val κ i := by
    intro i; simp only [hD, dif_pos i.isLt]
  have hemit : wbEmitIdx k W opp t.val κ = ∑ p ∈ range (2*k), D p*wbPre (wbReS k W opp t.val) p := by
    rw [two_mul, ← Fin.sum_univ_eq_sum_range (fun p => D p*wbPre (wbReS k W opp t.val) p) (k+k)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hDv]; rfl
  have hlt : ∀ p < 2*k, D p < wbReS k W opp t.val p := by
    intro p hp
    have := (hsite ⟨p, by omega⟩).1
    rw [← hDv ⟨p, by omega⟩] at this; exact this
  obtain ⟨-, hdig⟩ := wbDigSum (R := wbReS k W opp t.val) D (2*k) hlt
  rw [← hemit] at hdig
  rw [← hDv p]
  exact hdig p.val (by omega)

variable (Jset : Finset (Fin k ⊕ Fin k)) (Jf : ℕ → Bool)

theorem wb_ym_dig (u p : ℕ) (hp : p < 2*k) :
    wbDig (fun p => wbRout (wbCls k W opp t.val Jf p))
      (wbLin (2*k) (wbReS k W opp t.val) (wbYm k W opp t.val Jf) u) p =
      (if 4 ≤ wbCls k W opp t.val Jf p then 0 else wbDig (wbReS k W opp t.val) u p) := by
  set d : ℕ → ℕ := fun p => if 4 ≤ wbCls k W opp t.val Jf p then 0
    else wbDig (wbReS k W opp t.val) u p with hd
  have hRe : ∀ p, 1 ≤ wbReS k W opp t.val p := by
    intro p; unfold wbReS; split_ifs <;> omega
  have hdl : ∀ p < 2*k, d p < wbRout (wbCls k W opp t.val Jf p) := by
    intro p _
    have hlt : wbDig (wbReS k W opp t.val) u p < wbReS k W opp t.val p := Nat.mod_lt _ (hRe p)
    rw [wbReS_eq k W opp t.val Jf p] at hlt
    have h6 := wbCls_lt6 k W opp t.val Jf p
    simp only [hd]
    unfold wbRout
    split_ifs at hlt ⊢ <;> omega
  have e : wbLin (2*k) (wbReS k W opp t.val) (wbYm k W opp t.val Jf) u =
      ∑ p ∈ range (2*k), d p*wbPre (fun p => wbRout (wbCls k W opp t.val Jf p)) p := by
    unfold wbLin
    refine Finset.sum_congr rfl (fun p _ => ?_)
    simp only [hd, wbYm]
    split_ifs <;> simp
  rw [e]
  exact (wbDigSum (R := fun p => wbRout (wbCls k W opp t.val Jf p)) d (2*k) hdl).2 p hp

theorem wb_sgn
    (hJ : ∀ i, i ∈ Jset ↔ i ∈ selectorLowMixedCyclicSites hW opp t ∧
      Jf (wbJx k t.val (wbSiteP i)) = true) (κ : Fin k ⊕ Fin k → Bool × Bool)
    (hκ : ∀ q : Fin k, (Sum.inl q ∈ selectorLowMixedCyclicSites hW opp t → (κ (.inl q)).2 = false) ∧
      (Sum.inr q ∈ selectorLowMixedCyclicSites hW opp t → (κ (.inr q)).1 = false)) :
    wbSgnG (2*k) (wbReS k W opp t.val) (wbSg k W opp t.val Jf) (wbEmitIdx k W opp t.val κ) =
      l2wbvoSgn Jset κ := by
  unfold wbSgnG l2wbvoSgn
  rw [two_mul, ← Fin.prod_univ_eq_prod_range
    (fun p => if wbSg k W opp t.val Jf p = 1 ∧ wbDig (wbReS k W opp t.val) (wbEmitIdx k W opp t.val κ) p = 1
      then (-1 : ℤ) else 1) (k+k)]
  rw [← Fintype.prod_equiv finSumFinEquiv
    (fun i : Fin k ⊕ Fin k => if i ∈ Jset then (if lowWindowMixedPair κ i then (-1 : ℤ) else 1) else 1)
    (fun p : Fin (k+k) => if wbSg k W opp t.val Jf p.val = 1 ∧
      wbDig (wbReS k W opp t.val) (wbEmitIdx k W opp t.val κ) p.val = 1 then (-1 : ℤ) else 1) ?_]
  · rw [Finset.prod_ite_mem Finset.univ Jset (fun i => if lowWindowMixedPair κ i then (-1 : ℤ) else 1)]
    simp
  · intro i
    have hc := wb_cls_eq hW opp t Jset Jf hJ i
    rw [wb_emit_dig hW opp t κ hκ, ← wbSiteP_eq]
    unfold wbSg
    rw [hc]
    by_cases hJm : i ∈ Jset
    · have hs := ((hJ _).1 hJm).1
      have hin : wbInWin k W opp t.val (finSumFinEquiv i).val = true := by
        rw [← wbSiteP_eq]; exact (wb_mem_sites hW opp t _).1 hs
      unfold wbDd
      rw [if_pos hin]
      simp only [hJm, Equiv.symm_apply_apply, if_true]
      rcases i with q | q <;> simp <;> split_ifs <;> simp_all
    · simp only [hJm, if_false]
      rcases i with q | q <;> simp <;> split_ifs <;> simp_all <;> omega

end Contr

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabM10` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables: the owner check of the fill
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam Polynomial Finset

theorem wb_owner {k W : ℕ} [NeZero k] (hW : W ≤ k) (rare : Fin k → Bool) (ρ : ℕ → Bool)
    (hρ : ∀ q : Fin k, ρ q.val = rare q) (t : Fin k) (rem : ℕ) :
    wbOwnerOk k W t.val rem ρ = true ↔
      ∃ h : (∑ j : Fin k, if rare j then 1 else 0) ≤ rem,
        selectorLowCyclicWindowOwner hW rare h = t := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hcnt : ∀ s : Fin k, wbWinCnt k W ρ s.val = selectorLowCyclicWindowCount hW rare s := by
    intro s
    unfold wbWinCnt selectorLowCyclicWindowCount
    rw [← Fin.sum_univ_eq_sum_range (fun j => if ρ ((s.val+j)%k) = true then 1 else 0) W]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hv : (selectorLowCyclicWindowIndex hW s j).val = (s.val+j.val)%k := by
      unfold selectorLowCyclicWindowIndex
      simp [Fin.val_add]
    have := hρ (selectorLowCyclicWindowIndex hW s j)
    rw [hv] at this
    rw [this]
  have htot : (∑ q ∈ range k, if ρ q = true then 1 else 0) = ∑ j : Fin k, if rare j then 1 else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun q => if ρ q = true then 1 else 0) k]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hρ j]
  unfold wbOwnerOk
  simp only [Bool.and_eq_true, decide_eq_true_iff, htot]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, ?_⟩
    have hs := selectorLowCyclicWindowOwner_spec hW rare h1
    obtain ⟨hs1, hs2⟩ := hs
    set o := selectorLowCyclicWindowOwner hW rare h1 with ho
    apply le_antisymm
    · by_contra hlt
      have hlt' : t < o := not_le.1 hlt
      have := hs2 t hlt'
      rw [← hcnt t] at this
      omega
    · by_contra hlt
      have hlt' : o < t := not_le.1 hlt
      have := h3 o.val hlt'
      rw [hcnt o] at this
      omega
  · rintro ⟨h, he⟩
    have hs := selectorLowCyclicWindowOwner_spec hW rare h
    obtain ⟨hs1, hs2⟩ := hs
    rw [he] at hs1 hs2
    refine ⟨⟨h, by rw [hcnt t]; exact hs1⟩, ?_⟩
    intro s hs'
    have := hs2 ⟨s, by omega⟩ hs'
    rw [← hcnt ⟨s, by omega⟩] at this
    exact this

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabM11` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables: the letter words of the fill entries
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam Polynomial Finset

theorem wb_letter_lt {k : ℕ} (W : ℕ) (opp : Bool) (t : ℕ) (Jf : ℕ → Bool) (j : ℕ)
    (i : Fin k ⊕ Fin k) :
    wbLo (wbCls k W opp t Jf (wbSiteP i)) + wbDig (fun p => wbRin (wbCls k W opp t Jf p)) j (wbSiteP i) <
      Sum.elim (fun _ => 4) (fun _ => 3) i := by
  have h := (wbSite_letter (k := k) (W := W) opp t Jf (wbSiteP i) j).1
  rcases i with q | q
  · have hp : wbSiteP (Sum.inl q : Fin k ⊕ Fin k) < k := by simp [wbSiteP]
    rw [if_pos hp] at h
    simpa using (by omega : _ < 4)
  · have hp : ¬ wbSiteP (Sum.inr q : Fin k ⊕ Fin k) < k := by simp [wbSiteP]
    rw [if_neg hp] at h
    simpa using (by omega : _ < 3)

/-- The letter word of fill entry `j`. -/
def wbLetW {k : ℕ} (W : ℕ) (opp : Bool) (t : ℕ) (Jf : ℕ → Bool) (j : ℕ) : LowRunOuterLetters k :=
  fun i => ⟨wbLo (wbCls k W opp t Jf (wbSiteP i)) +
    wbDig (fun p => wbRin (wbCls k W opp t Jf p)) j (wbSiteP i), wb_letter_lt W opp t Jf j i⟩

theorem wbLetW_val {k : ℕ} (W : ℕ) (opp : Bool) (t : ℕ) (Jf : ℕ → Bool) (j : ℕ) (i : Fin k ⊕ Fin k) :
    ((wbLetW W opp t Jf j i).val : ℕ) = wbLo (wbCls k W opp t Jf (wbSiteP i)) +
      wbDig (fun p => wbRin (wbCls k W opp t Jf p)) j (wbSiteP i) := rfl

theorem wbSiteP_lt {k : ℕ} (i : Fin k ⊕ Fin k) : wbSiteP i < 2*k := by
  rcases i with q | q <;> simp [wbSiteP] <;> omega

theorem wbSiteP_surj {k : ℕ} {p : ℕ} (hp : p < 2*k) : ∃ i : Fin k ⊕ Fin k, wbSiteP i = p := by
  by_cases h : p < k
  · exact ⟨Sum.inl ⟨p, h⟩, by simp [wbSiteP]⟩
  · exact ⟨Sum.inr ⟨p-k, by omega⟩, by simp [wbSiteP]; omega⟩

theorem wbSiteP_inj {k : ℕ} {i i' : Fin k ⊕ Fin k} (h : wbSiteP i = wbSiteP i') : i = i' := by
  rcases i with q | q <;> rcases i' with q' | q' <;> simp [wbSiteP] at h
  · exact congrArg _ (Fin.ext h)
  · omega
  · omega
  · exact congrArg _ (Fin.ext h)

theorem wbLetW_inj {k : ℕ} (W : ℕ) (opp : Bool) (t : ℕ) (Jf : ℕ → Bool) {j j' : ℕ}
    (hj : j < wbPre (fun p => wbRin (wbCls k W opp t Jf p)) (2*k))
    (hj' : j' < wbPre (fun p => wbRin (wbCls k W opp t Jf p)) (2*k))
    (h : wbLetW W opp t Jf j = (wbLetW W opp t Jf j' : LowRunOuterLetters k)) : j = j' := by
  have hR : ∀ p < 2*k, 1 ≤ wbRin (wbCls k W opp t Jf p) :=
    fun p _ => (wbRin_facts _ (wbCls_lt6 k W opp t Jf p)).1
  have hd : ∀ p < 2*k, wbDig (fun p => wbRin (wbCls k W opp t Jf p)) j p =
      wbDig (fun p => wbRin (wbCls k W opp t Jf p)) j' p := by
    intro p hp
    obtain ⟨i, rfl⟩ := wbSiteP_surj (k := k) hp
    have := congrArg Fin.val (congrFun h i)
    rw [wbLetW_val, wbLetW_val] at this
    omega
  rw [← wbDigRec (2*k) j hR hj, ← wbDigRec (2*k) j' hR hj']
  exact Finset.sum_congr rfl (fun p hp => by rw [hd p (Finset.mem_range.1 hp)])

theorem wbLetW_surj {k : ℕ} (W : ℕ) (opp : Bool) (t : ℕ) (Jf : ℕ → Bool)
    (o : LowRunOuterLetters k)
    (hlo : ∀ i, wbLo (wbCls k W opp t Jf (wbSiteP i)) ≤ (o i).val)
    (hhi : ∀ i, (o i).val < wbLo (wbCls k W opp t Jf (wbSiteP i)) + wbRin (wbCls k W opp t Jf (wbSiteP i))) :
    ∃ j < wbPre (fun p => wbRin (wbCls k W opp t Jf p)) (2*k), wbLetW W opp t Jf j = o := by
  classical
  set dd : ℕ → ℕ := fun p => if h : ∃ i : Fin k ⊕ Fin k, wbSiteP i = p
    then (o h.choose).val - wbLo (wbCls k W opp t Jf p) else 0 with hdd
  have hdd' : ∀ i : Fin k ⊕ Fin k, dd (wbSiteP i) = (o i).val - wbLo (wbCls k W opp t Jf (wbSiteP i)) := by
    intro i
    have hex : ∃ i' : Fin k ⊕ Fin k, wbSiteP i' = wbSiteP i := ⟨i, rfl⟩
    simp only [hdd, dif_pos hex]
    have := wbSiteP_inj hex.choose_spec
    rw [this]
  have hlt : ∀ p < 2*k, dd p < wbRin (wbCls k W opp t Jf p) := by
    intro p hp
    obtain ⟨i, rfl⟩ := wbSiteP_surj (k := k) hp
    rw [hdd' i]
    have := hhi i; have := hlo i
    omega
  obtain ⟨hb, hdig⟩ := wbDigSum (R := fun p => wbRin (wbCls k W opp t Jf p)) dd (2*k) hlt
  refine ⟨_, hb, ?_⟩
  funext i
  apply Fin.ext
  rw [wbLetW_val, hdig _ (wbSiteP_lt i), hdd' i]
  have := hlo i
  omega

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabM12` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables: the fill is the cyclic component
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam Polynomial Finset

theorem wb_lsum_eq {k : ℕ} (W : ℕ) (opp : Bool) (t : ℕ) (Jf : ℕ → Bool) (j : ℕ) :
    wbLsum (2*k) (fun p => wbRin (wbCls k W opp t Jf p)) (fun p => wbLo (wbCls k W opp t Jf p))
      (wbOmega k) j = l2wbvOuterIdx (wbLetW W opp t Jf j : LowRunOuterLetters k) := by
  unfold wbLsum l2wbvOuterIdx
  rw [two_mul, Finset.sum_range_add]
  have e1 : ∀ q : Fin k, ((wbLetW W opp t Jf j : LowRunOuterLetters k) (Sum.inl q)).val =
      wbLo (wbCls k W opp t Jf q.val) + wbDig (fun p => wbRin (wbCls k W opp t Jf p)) j q.val := by
    intro q; rw [wbLetW_val]; simp [wbSiteP]
  have e2 : ∀ q : Fin k, ((wbLetW W opp t Jf j : LowRunOuterLetters k) (Sum.inr q)).val =
      wbLo (wbCls k W opp t Jf (k+q.val)) + wbDig (fun p => wbRin (wbCls k W opp t Jf p)) j (k+q.val) := by
    intro q; rw [wbLetW_val]; simp [wbSiteP]
  have h1 : ∑ p ∈ range k, (wbLo (wbCls k W opp t Jf p) + wbDig (fun p => wbRin (wbCls k W opp t Jf p)) j p) *
      wbOmega k p = ∑ q : Fin k, 3*(((wbLetW W opp t Jf j : LowRunOuterLetters k) (Sum.inl q)).val)*12^q.val := by
    rw [← Fin.sum_univ_eq_sum_range (fun p => (wbLo (wbCls k W opp t Jf p) +
      wbDig (fun p => wbRin (wbCls k W opp t Jf p)) j p) * wbOmega k p) k]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [e1]; unfold wbOmega; rw [if_pos q.isLt]; ring
  have h2 : ∑ q ∈ range k, (wbLo (wbCls k W opp t Jf (k+q)) +
      wbDig (fun p => wbRin (wbCls k W opp t Jf p)) j (k+q)) * wbOmega k (k+q) =
      ∑ q : Fin k, ((wbLetW W opp t Jf j : LowRunOuterLetters k) (Sum.inr q)).val*12^q.val := by
    rw [← Fin.sum_univ_eq_sum_range (fun q => (wbLo (wbCls k W opp t Jf (k+q)) +
      wbDig (fun p => wbRin (wbCls k W opp t Jf p)) j (k+q)) * wbOmega k (k+q)) k]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [e2]; unfold wbOmega; rw [if_neg (by omega), Nat.add_sub_cancel_left]
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  ring

theorem wb_fill {k W : ℕ} [NeZero k] (hW : W ≤ k) (opp : Bool) (t : Fin k) (rem : ℕ) (Jf : ℕ → Bool)
    (data : LowRunOuterLetters k → ℤ[X]) (deg : ℕ) (R : ℕ → ℤ)
    (hR : ∀ o, R (l2wbvOuterIdx o) = (data o).coeff deg) (j : ℕ) :
    wbFillG (2*k) k W t.val rem (if opp then k else 0) (if opp then 2 else 3)
        (fun p => wbRin (wbCls k W opp t.val Jf p)) (fun p => wbLo (wbCls k W opp t.val Jf p))
        (wbOmega k) R j =
      (selectorLowCyclicComponent (budget := rem) hW opp t data
        (wbLetW W opp t.val Jf j : LowRunOuterLetters k)).coeff deg := by
  unfold wbFillG selectorLowCyclicComponent
  dsimp only
  set o : LowRunOuterLetters k := wbLetW W opp t.val Jf j with ho
  set ρ : ℕ → Bool := fun q => decide ((fun p => wbLo (wbCls k W opp t.val Jf p)) (q+(if opp then k else 0)) +
    wbDig (fun p => wbRin (wbCls k W opp t.val Jf p)) j (q+(if opp then k else 0)) = (if opp then 2 else 3))
    with hρd
  set rare : Fin k → Bool := fun i => decide (lowWindowMixedRare (selectorLowCyclicAxis opp i)
    (o (selectorLowCyclicAxis opp i))) with hrare
  have hρ : ∀ q : Fin k, ρ q.val = rare q := by
    intro q
    cases opp
    · simp only [hρd, hrare, ho, selectorLowCyclicAxis]
      simp only [Bool.false_eq_true, if_false, Nat.add_zero]
      refine decide_eq_decide.2 ?_
      show _ ↔ wbLetW W false t.val Jf j (Sum.inl q) = (3 : Fin 4)
      constructor
      · intro h; apply Fin.ext; rw [wbLetW_val]; simpa [wbSiteP] using h
      · intro h; have := congrArg Fin.val h; rw [wbLetW_val] at this; simpa [wbSiteP] using this
    · simp only [hρd, hrare, ho, selectorLowCyclicAxis]
      simp only [if_true]
      refine decide_eq_decide.2 ?_
      show _ ↔ wbLetW W true t.val Jf j (Sum.inr q) = (2 : Fin 3)
      constructor
      · intro h; apply Fin.ext; rw [wbLetW_val]; simpa [wbSiteP, Nat.add_comm] using h
      · intro h; have := congrArg Fin.val h; rw [wbLetW_val] at this; simpa [wbSiteP, Nat.add_comm] using this
  have hown := wb_owner hW rare ρ hρ t rem
  by_cases hok : wbOwnerOk k W t.val rem ρ = true
  · obtain ⟨h, he⟩ := hown.1 hok
    rw [if_pos hok, dif_pos h, if_pos he, wb_lsum_eq, hR]
  · rw [if_neg hok]
    have : ¬ ∃ h : (∑ j : Fin k, if rare j then 1 else 0) ≤ rem,
        selectorLowCyclicWindowOwner hW rare h = t := fun h => hok (hown.2 h)
    by_cases h : (∑ j : Fin k, if rare j then 1 else 0) ≤ rem
    · rw [dif_pos h, if_neg (fun he => this ⟨h, he⟩)]; simp
    · rw [dif_neg h]; simp

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabM13` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables: the main contraction identity
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam Polynomial Finset

section Contr

variable {k W : ℕ} [NeZero k] (hW : W ≤ k) (opp : Bool) (t : Fin k)
  (Jset : Finset (Fin k ⊕ Fin k)) (Jf : ℕ → Bool)

theorem wb_prodA
    (hJ : ∀ i, i ∈ Jset ↔ i ∈ selectorLowMixedCyclicSites hW opp t ∧
      Jf (wbJx k t.val (wbSiteP i)) = true) (κ : Fin k ⊕ Fin k → Bool × Bool)
    (hκ : ∀ q : Fin k, (Sum.inl q ∈ selectorLowMixedCyclicSites hW opp t → (κ (.inl q)).2 = false) ∧
      (Sum.inr q ∈ selectorLowMixedCyclicSites hW opp t → (κ (.inr q)).1 = false)) (j : ℕ) :
    ∏ p ∈ range (2*k), wbMat (wbCls k W opp t.val Jf p)
        (wbDig (fun p => wbRout (wbCls k W opp t.val Jf p))
          (wbLin (2*k) (wbReS k W opp t.val) (wbYm k W opp t.val Jf) (wbEmitIdx k W opp t.val κ)) p)
        (wbDig (fun p => wbRin (wbCls k W opp t.val Jf p)) j p) =
      ∏ i, l2wbvoFactor hW opp t Jset κ i (wbLetW W opp t.val Jf j i) := by
  set g : ℕ → ℤ := fun p => wbMat (wbCls k W opp t.val Jf p)
        (wbDig (fun p => wbRout (wbCls k W opp t.val Jf p))
          (wbLin (2*k) (wbReS k W opp t.val) (wbYm k W opp t.val Jf) (wbEmitIdx k W opp t.val κ)) p)
        (wbDig (fun p => wbRin (wbCls k W opp t.val Jf p)) j p) with hg
  have e : ∏ p ∈ range (2*k), g p = ∏ p : Fin (k+k), g p.val := by
    rw [Fin.prod_univ_eq_prod_range g (k+k), two_mul]
  rw [e]
  refine (Fintype.prod_equiv finSumFinEquiv _ _ (fun i => ?_)).symm
  have hp : (finSumFinEquiv i).val < 2*k := by have := (finSumFinEquiv i).isLt; omega
  simp only [hg]
  rw [← wbSiteP_eq, wb_ym_dig opp t Jf _ _ (wbSiteP_lt i), wbSiteP_eq]
  have hd := wb_emit_dig hW opp t κ hκ (finSumFinEquiv i)
  rw [hd, ← wbSiteP_eq]
  have hc := wb_cls_eq hW opp t Jset Jf hJ i
  have hod : (if 4 ≤ wbCls k W opp t.val Jf (wbSiteP i) then 0 else wbDd k W opp t.val κ (finSumFinEquiv i)) =
      wbOd opp t Jset W κ i := by
    unfold wbOd
    by_cases hJm : i ∈ Jset
    · have h4 : 4 ≤ wbCls k W opp t.val Jf (wbSiteP i) := by
        rw [hc]; simp only [hJm, if_true]; omega
      rw [if_pos h4, if_pos hJm]
    · have h4 : ¬ 4 ≤ wbCls k W opp t.val Jf (wbSiteP i) := by
        rw [hc]; simp only [hJm, if_false]
        rcases i with q | q <;> split_ifs <;> simp
      rw [if_neg h4, if_neg hJm]
  rw [hod]
  have hlo : wbLo (wbCls k W opp t.val Jf (wbSiteP i)) ≤ (wbLetW W opp t.val Jf j i).val := by
    rw [wbLetW_val]; omega
  have hhi : (wbLetW W opp t.val Jf j i).val < wbLo (wbCls k W opp t.val Jf (wbSiteP i)) +
      wbRin (wbCls k W opp t.val Jf (wbSiteP i)) := by
    rw [wbLetW_val]
    have : wbDig (fun p => wbRin (wbCls k W opp t.val Jf p)) j (wbSiteP i) <
        wbRin (wbCls k W opp t.val Jf (wbSiteP i)) :=
      Nat.mod_lt _ (wbRin_facts _ (wbCls_lt6 k W opp t.val Jf _)).1
    omega
  have := wb_factor hW opp t Jset Jf hJ κ i (wbLetW W opp t.val Jf j i) hlo hhi
  rw [wbLetW_val, Nat.add_sub_cancel_left] at this
  exact this.symm

end Contr

theorem wbm_contr_done : type_of% @wbm_contr := by
  intro k W _ hW opp t rem Jset Jf hJ κ hκ data deg R hR
  have hsgn := wb_sgn hW opp t Jset Jf hJ κ hκ
  unfold wbVal
  dsimp only
  rw [hsgn]
  congr 1
  unfold wbYates l2wbvoContr
  refine Finset.sum_of_injOn (wbLetW W opp t.val Jf) ?_ ?_ ?_ ?_
  · intro j hj j' hj' h
    exact wbLetW_inj W opp t.val Jf (Finset.mem_range.1 hj) (Finset.mem_range.1 hj') h
  · intro j _
    exact Finset.mem_coe.2 (Finset.mem_univ _)
  · intro o _ ho
    by_cases hall : ∀ i, wbLo (wbCls k W opp t.val Jf (wbSiteP i)) ≤ (o i).val ∧
        (o i).val < wbLo (wbCls k W opp t.val Jf (wbSiteP i)) + wbRin (wbCls k W opp t.val Jf (wbSiteP i))
    · obtain ⟨j, hj, hjo⟩ := wbLetW_surj W opp t.val Jf o (fun i => (hall i).1) (fun i => (hall i).2)
      exact absurd ⟨j, Finset.mem_coe.2 (Finset.mem_range.2 hj), hjo⟩ ho
    · obtain ⟨i, hi⟩ := not_forall.1 hall
      have := wb_factor_zero hW opp t Jset Jf hJ κ i (o i) hi
      rw [Finset.prod_eq_zero (Finset.mem_univ i) this, zero_mul]
  · intro j _
    rw [wb_prodA hW opp t Jset Jf hJ κ hκ j, wb_fill hW opp t rem Jf data deg R hR j]

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabD0Math` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, D0: the arithmetic of the site loop

The site loop runs two halves `s = 0, 1` (normal, opposite sites), `j < k` sites each, `p = s*k+j`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Finset

noncomputable section

/-- The class of a site from the half `s`, the opposite flag `ob`, the window index `jx`. -/
def wbD0Wc (s ob jx W : ℕ) (Jb : Bool) : ℕ :=
  if s = ob ∧ jx < W then (if Jb then 4 else 2) else 0

theorem wbD0_axQ {k s j : ℕ} (hs : s < 2) (hj : j < k) : wbAxQ k (s*k+j) = j := by
  unfold wbAxQ
  interval_cases s <;> simp [hj]

theorem wbD0_jx {k t s j : ℕ} (hs : s < 2) (hj : j < k) : wbJx k t (s*k+j) = (j+k-t)%k := by
  unfold wbJx; rw [wbD0_axQ hs hj]

theorem wbD0_win {k W t s j : ℕ} {opp : Bool} (hs : s < 2) (hj : j < k) :
    wbInWin k W opp t (s*k+j) = (decide (s = if opp then 1 else 0) && decide ((j+k-t)%k < W)) := by
  unfold wbInWin
  rw [wbD0_jx hs hj]
  interval_cases s <;> cases opp <;> simp [hj]

theorem wbD0_cls {k W t s j : ℕ} {opp : Bool} {J : ℕ → Bool} (hs : s < 2) (hj : j < k) :
    wbCls k W opp t J (s*k+j) =
      wbD0Wc s (if opp then 1 else 0) ((j+k-t)%k) W (J ((j+k-t)%k)) + s := by
  unfold wbCls
  rw [wbD0_win hs hj, wbD0_jx hs hj]
  unfold wbD0Wc
  interval_cases s <;> cases opp <;> simp [hj] <;> split_ifs <;> simp_all

theorem wbD0_reS {k W t s j : ℕ} {opp : Bool} (hs : s < 2) (hj : j < k) :
    wbReS k W opp t (s*k+j) = if s = (if opp then 1 else 0) ∧ (j+k-t)%k < W then 2 else 4 := by
  unfold wbReS
  rw [wbD0_win hs hj]
  by_cases h : s = (if opp then 1 else 0) ∧ (j+k-t)%k < W <;> simp [h]

theorem wbD0_cmS {k W t s j : ℕ} {opp : Bool} (hs : s < 2) (hj : j < k) :
    wbCmS k W opp t (s*k+j) =
      (if s = (if opp then 1 else 0) ∧ (j+k-t)%k < W then 1+s else 1)*4^(s*k+j) := by
  unfold wbCmS
  rw [wbD0_win hs hj]
  interval_cases s <;> cases opp <;> simp [hj] <;> split_ifs <;> simp_all

theorem wbD0_omega {k s j : ℕ} (hs : s < 2) (hj : j < k) :
    wbOmega k (s*k+j) = (if s = 0 then 3 else 1)*12^j := by
  unfold wbOmega
  interval_cases s <;> simp [hj]

theorem wbD0_ym {k W t s j yp : ℕ} {opp : Bool} {J : ℕ → Bool}
    (hs : s < 2) (hj : j < k) (hyp : yp = wbPre (fun q => wbRout (wbCls k W opp t J q)) (s*k+j)) :
    wbYm k W opp t J (s*k+j) =
      if wbD0Wc s (if opp then 1 else 0) ((j+k-t)%k) W (J ((j+k-t)%k)) = 4 then 0 else yp := by
  unfold wbYm
  rw [wbD0_cls hs hj, ← hyp]
  unfold wbD0Wc
  interval_cases s <;> simp <;> split_ifs <;> simp_all

theorem wbD0_sg {k W t s j : ℕ} {opp : Bool} {J : ℕ → Bool} (hs : s < 2) (hj : j < k) :
    wbSg k W opp t J (s*k+j) =
      if wbD0Wc s (if opp then 1 else 0) ((j+k-t)%k) W (J ((j+k-t)%k)) = 4 then 1 else 0 := by
  unfold wbSg
  rw [wbD0_cls hs hj]
  unfold wbD0Wc
  interval_cases s <;> simp <;> split_ifs <;> simp_all

/-- The values of the class registers. -/
theorem wbD0_rin (wc s : ℕ) (hs : s < 2) (hwc : wc = 0 ∨ wc = 2 ∨ wc = 4) :
    wbRin (wc+s) = if wc = 0 then 4-s else if wc = 2 then 2 else 1 := by
  rcases hwc with rfl | rfl | rfl <;> interval_cases s <;> simp [wbRin]

theorem wbD0_rout (wc s : ℕ) (hs : s < 2) (hwc : wc = 0 ∨ wc = 2 ∨ wc = 4) :
    wbRout (wc+s) = if wc = 0 then 4 else if wc = 2 then 2 else 1 := by
  rcases hwc with rfl | rfl | rfl <;> interval_cases s <;> simp [wbRout]

theorem wbD0_lo (wc s : ℕ) (hs : s < 2) (hwc : wc = 0 ∨ wc = 2 ∨ wc = 4) :
    wbLo (wc+s) = if wc = 4 then 3-s else 0 := by
  rcases hwc with rfl | rfl | rfl <;> interval_cases s <;> simp [wbLo]

theorem wbD0_wc_cases (s ob jx W : ℕ) (Jb : Bool) :
    wbD0Wc s ob jx W Jb = 0 ∨ wbD0Wc s ob jx W Jb = 2 ∨ wbD0Wc s ob jx W Jb = 4 := by
  unfold wbD0Wc; split_ifs <;> simp

/-- Bound of a prefix product of radices `≤ 4`. -/
theorem wbD0_pre_le_pow (R : ℕ → ℕ) (h : ∀ q, R q ≤ 4) (p : ℕ) : wbPre R p ≤ 4^p := by
  unfold wbPre
  calc ∏ q ∈ range p, R q ≤ ∏ q ∈ range p, 4 := Finset.prod_le_prod' (fun q _ => h q)
    _ = 4^p := by simp

theorem wbD0_rout_le (c : ℕ) : wbRout c ≤ 4 := by unfold wbRout; split_ifs <;> omega

theorem wbD0_pre_succ (R : ℕ → ℕ) (p : ℕ) : wbPre R (p+1) = wbPre R p * R p := by
  unfold wbPre; rw [Finset.prod_range_succ]

theorem wbD0_mod_succ {k a : ℕ} (hk : 0 < k) :
    (if a%k+1 = k then 0 else a%k+1) = (a+1)%k := by
  have h1 : a%k < k := Nat.mod_lt _ hk
  have e : (a+1)%k = (a%k+1)%k := (Nat.mod_add_mod a k 1).symm
  rw [e]
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact (Nat.mod_eq_of_lt (by omega)).symm

theorem wbD0_jx_succ {k t j : ℕ} (hk : 0 < k) (ht : t < k) :
    (if (j+k-t)%k+1 = k then 0 else (j+k-t)%k+1) = (j+1+k-t)%k := by
  rw [wbD0_mod_succ hk]
  congr 1; omega

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabD3Math` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, D3: the arithmetic of the emit loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Finset

noncomputable section

theorem wbD3_pre_pos (e : ℕ → ℕ) {p : ℕ} (h : ∀ q < p, 1 ≤ e q) : 0 < wbPre e p := by
  unfold wbPre
  exact Finset.prod_pos fun q hq => h q (Finset.mem_range.mp hq)

theorem wbD3_dig_lt (e : ℕ → ℕ) (u p : ℕ) (h : 1 ≤ e p) : wbDig e u p < e p :=
  Nat.mod_lt _ h

/-- The new digit of the odometer. -/
def wbD3Nd (c D ep : ℕ) : ℕ := if c = 1 then (if D+1 = ep then 0 else D+1) else D

/-- The new carry of the odometer. -/
def wbD3Nc (c D ep : ℕ) : ℕ := if c = 1 ∧ D+1 = ep then 1 else 0

/-- The carry into site `p` when adding one to `u`. -/
def wbD3Cin (e : ℕ → ℕ) (u p : ℕ) : ℕ := if (u+1) % wbPre e p = 0 then 1 else 0

theorem wbD3_cin_zero (e : ℕ → ℕ) (u : ℕ) : wbD3Cin e u 0 = 1 := by
  simp [wbD3Cin, wbPre, Nat.mod_one]

theorem wbD3_odo {e : ℕ → ℕ} {u p : ℕ} (hpos : ∀ q < p, 1 ≤ e q) (hp : 1 ≤ e p) :
    wbD3Nd (wbD3Cin e u p) (wbDig e u p) (e p) = wbDig e (u+1) p ∧
    wbD3Nc (wbD3Cin e u p) (wbDig e u p) (e p) = wbD3Cin e u (p+1) := by
  have hm : 0 < wbPre e p := wbD3_pre_pos e hpos
  have hsucc : wbPre e (p+1) = wbPre e p*e p := by unfold wbPre; rw [Finset.prod_range_succ]
  set m := wbPre e p with hmdef
  have hD : wbDig e u p < e p := wbD3_dig_lt e u p hp
  have hdiv : (u+1)/m = u/m + (if m ∣ u+1 then 1 else 0) := Nat.succ_div
  unfold wbD3Nd wbD3Nc wbD3Cin wbDig
  rw [hsucc, ← hmdef, hdiv]
  by_cases hd : m ∣ u+1
  · have h1 : (u+1) % m = 0 := Nat.mod_eq_zero_of_dvd hd
    simp only [h1, hd, if_true]
    have hcarry : ((u+1) % (m*e p) = 0) ↔ (u/m + 1) % e p = 0 := by
      obtain ⟨q, hq⟩ := id hd
      have hq' : q = u/m + 1 := by
        have := Nat.mul_div_cancel_left q hm
        rw [← hq] at this; rw [← this]; exact (hdiv.trans (by simp [hd]))
      rw [← hq']
      constructor
      · intro h
        have h' := Nat.dvd_of_mod_eq_zero h
        rw [hq] at h'
        exact Nat.mod_eq_zero_of_dvd ((Nat.mul_dvd_mul_iff_left hm).1 h')
      · intro h
        apply Nat.mod_eq_zero_of_dvd
        rw [hq]
        exact (Nat.mul_dvd_mul_iff_left hm).2 (Nat.dvd_of_mod_eq_zero h)
    have hD' : u/m % e p < e p := hD
    have hmod : (u/m+1) % e p = ((u/m) % e p + 1) % e p := (Nat.mod_add_mod _ _ _).symm
    by_cases hw : (u/m) % e p + 1 = e p
    · have : (u/m+1) % e p = 0 := by rw [hmod, hw, Nat.mod_self]
      simp [hw, this, hcarry]
    · have h2 : (u/m+1) % e p = (u/m) % e p + 1 := by rw [hmod]; exact Nat.mod_eq_of_lt (by omega)
      have h3 : ¬ (u/m+1) % e p = 0 := by omega
      simp [hw, h2, h3, hcarry]
  · have h1 : ¬ (u+1) % m = 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
    have h2 : ¬ (u+1) % (m*e p) = 0 := fun h => hd ((Dvd.intro _ rfl).trans (Nat.dvd_of_mod_eq_zero h))
    simp [h1, h2, hd]

/-- A map from `[0, N)` into `[0, B)` that is injective has `N ≤ B`. -/
theorem wbD3_card_le {N B : ℕ} (f : ℕ → ℕ) (hf : ∀ u < N, f u < B)
    (hinj : ∀ u < N, ∀ u' < N, f u = f u' → u = u') : N ≤ B := by
  have := Finset.card_le_card_of_injOn (s := range N) (t := range B) f
    (fun u hu => Finset.mem_range.mpr (hf u (Finset.mem_range.mp hu)))
    (fun u hu u' hu' h => hinj u (Finset.mem_range.mp hu) u' (Finset.mem_range.mp hu') h)
  simpa using this

/-- Partial sums of `wbLin` are bounded by the full sum. -/
theorem wbD3_lin_prefix_le (n : ℕ) (R w : ℕ → ℕ) (u j : ℕ) (hj : j ≤ n) :
    ∑ p ∈ range j, wbDig R u p*w p ≤ wbLin n R w u := by
  unfold wbLin
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hj)

/-- Partial sign. -/
def wbD3SgnP (R sg : ℕ → ℕ) (u j : ℕ) : ℤ :=
  ∏ p ∈ range j, if sg p = 1 ∧ wbDig R u p = 1 then -1 else 1

theorem wbD3_sgn_abs (R sg : ℕ → ℕ) (u j : ℕ) : wbD3SgnP R sg u j = 1 ∨ wbD3SgnP R sg u j = -1 := by
  induction j with
  | zero => left; simp [wbD3SgnP]
  | succ j ih =>
    unfold wbD3SgnP at *
    rw [Finset.prod_range_succ]
    split_ifs <;> rcases ih with h | h <;> simp [h]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabD1Math` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, D1: the arithmetic of the fill loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Finset

noncomputable section

/-- The wrap of a window counter. -/
theorem wbD1_wrap {k s jj qq : ℕ} (hk : 0 < k) (hq : qq = (s+jj) % k) :
    (if qq+1 = k then 0 else qq+1) = (s+jj+1) % k := by
  have hlt : qq < k := by rw [hq]; exact Nat.mod_lt _ hk
  have h1 : (s+jj+1) % k = (qq+1) % k := by
    rw [hq, Nat.add_comm (s+jj) 1, Nat.add_comm ((s+jj)%k) 1, Nat.add_mod_mod]
  rw [h1]
  by_cases h : qq+1 = k
  · simp [h]
  · simp [h, Nat.mod_eq_of_lt (show qq+1 < k by omega)]

/-- The accumulated address offset of the fill loop. -/
def wbD1Ps (r lo ω : ℕ → ℕ) (mul j i : ℕ) : ℕ := ∑ q ∈ range i, (lo q+wbDig r j q)*ω q*mul

theorem wbD1_ps_succ (r lo ω : ℕ → ℕ) (mul j i : ℕ) :
    wbD1Ps r lo ω mul j (i+1) = wbD1Ps r lo ω mul j i + (lo i+wbDig r j i)*ω i*mul := by
  unfold wbD1Ps; rw [Finset.sum_range_succ]

theorem wbD1_ps_le (r lo ω : ℕ → ℕ) (mul j : ℕ) {i n : ℕ} (h : i ≤ n) :
    wbD1Ps r lo ω mul j i ≤ wbD1Ps r lo ω mul j n := by
  unfold wbD1Ps; exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

theorem wbD1_ps_eq (n : ℕ) (r lo ω : ℕ → ℕ) (mul j : ℕ) :
    wbD1Ps r lo ω mul j n = wbLsum n r lo ω j * mul := by
  unfold wbD1Ps wbLsum; rw [Finset.sum_mul]

/-- The prefix count of the rare vector. -/
def wbD1TotN (ρ : ℕ → Bool) (i : ℕ) : ℕ := ∑ q ∈ range i, if ρ q then 1 else 0

theorem wbD1_tot_succ (ρ : ℕ → Bool) (i : ℕ) :
    wbD1TotN ρ (i+1) = wbD1TotN ρ i + (if ρ i then 1 else 0) := by
  unfold wbD1TotN; rw [Finset.sum_range_succ]

/-- The prefix window count. -/
def wbD1Cnt (k : ℕ) (ρ : ℕ → Bool) (s i : ℕ) : ℕ := ∑ j ∈ range i, if ρ ((s+j)%k) then 1 else 0

theorem wbD1_cnt_succ (k : ℕ) (ρ : ℕ → Bool) (s i : ℕ) :
    wbD1Cnt k ρ s (i+1) = wbD1Cnt k ρ s i + (if ρ ((s+i)%k) then 1 else 0) := by
  unfold wbD1Cnt; rw [Finset.sum_range_succ]

theorem wbD1_cnt_full (k W : ℕ) (ρ : ℕ → Bool) (s : ℕ) : wbD1Cnt k ρ s W = wbWinCnt k W ρ s := rfl

/-- The violation of the window check at the starts `< i`. -/
def wbD1Viol (k t cap : ℕ) (cnt : ℕ → ℕ) (i : ℕ) : Prop :=
  ∃ s < i, (s < t ∧ cnt s ≤ cap) ∨ (¬ s < t ∧ cap < cnt s)

theorem wbD1_viol_succ (k t cap : ℕ) (cnt : ℕ → ℕ) (i : ℕ) :
    wbD1Viol k t cap cnt (i+1) ↔ wbD1Viol k t cap cnt i ∨
      ((i < t ∧ cnt i ≤ cap) ∨ (¬ i < t ∧ cap < cnt i)) := by
  unfold wbD1Viol
  constructor
  · rintro ⟨s, hs, h⟩
    by_cases hsi : s = i
    · subst hsi; exact Or.inr h
    · exact Or.inl ⟨s, by omega, h⟩
  · rintro (⟨s, hs, h⟩ | h)
    · exact ⟨s, by omega, h⟩
    · exact ⟨i, by omega, h⟩

/-- The owner test in terms of the counts. -/
theorem wbD1_owner_iff (k W t rem : ℕ) (ρ : ℕ → Bool) (ht : t < k) :
    wbOwnerOk k W t rem ρ = true ↔ ¬ rem < wbD1TotN ρ k ∧
      ¬ wbD1Viol k t (rem*W/k) (fun s => wbWinCnt k W ρ s) (t+1) := by
  unfold wbOwnerOk wbD1Viol wbD1TotN
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨by omega, ?_⟩
    rintro ⟨s, hs, (⟨hst, hc⟩ | ⟨hst, hc⟩)⟩
    · have := h3 s hst; omega
    · have : s = t := by omega
      subst this; omega
  · rintro ⟨h1, h2⟩
    refine ⟨⟨by omega, ?_⟩, fun s hs => ?_⟩
    · by_contra hc
      exact h2 ⟨t, by omega, Or.inr ⟨by omega, by omega⟩⟩
    · by_contra hc
      exact h2 ⟨s, by omega, Or.inl ⟨hs, by omega⟩⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabDjLib` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables: one rare set (`Dg`), the program

Body, frame `[k, W, of, t, rem, cap, jf, mt, rbase, mul, b0, stride, a]`:
```
v13 := 2k ; v14 := a+16·v13 (digits) ; v15 := v14+v13 (fill) ; v16 := of·k ; v17 := 3-of
v18 := D0 [k,W,of,t,jf,mt,a] ; v18 := D1 [a,v13,k,W,t,rem,cap,v16,v17,rbase,mul,v14,v15]
v18 := D2 [a,v13,v15] ; v18 := D3 [a,v13,v18,b0,stride,v14] ; v0 := 0
```
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

def wbJBody (p0 p1 p2 p3 : ℕ) : Stmt :=
  .set 13 (v 0 +' v 0) ;; .set 14 (v 12 +' k 16 *' v 13) ;; .set 15 (v 14 +' v 13) ;;
  .set 16 (v 2 *' v 0) ;; .set 17 (k 3 -' v 2) ;;
  .call p0 [v 0, v 1, v 2, v 3, v 6, v 7, v 12] 18 ;;
  .call p1 [v 12, v 13, v 0, v 1, v 3, v 4, v 5, v 16, v 17, v 8, v 9, v 14, v 15] 18 ;;
  .call p2 [v 12, v 13, v 15] 18 ;;
  .call p3 [v 12, v 13, v 18, v 10, v 11, v 14] 18 ;;
  .set 0 (k 0)

def wbJLib (D0 : WBSites) (D1 : WBFill) (D2 : WBYates) (D3 : WBEmit) (base : ℕ) : Program :=
  [wbJBody (base+1+D0.entry) (base+1+(D0.lib (base+1)).length+D1.entry)
    (base+1+(D0.lib (base+1)).length+(D1.lib (base+1+(D0.lib (base+1)).length)).length+D2.entry)
    (base+1+(D0.lib (base+1)).length+(D1.lib (base+1+(D0.lib (base+1)).length)).length+
      (D2.lib (base+1+(D0.lib (base+1)).length+(D1.lib (base+1+(D0.lib (base+1)).length)).length)).length+
      D3.entry)] ++
  D0.lib (base+1) ++ D1.lib (base+1+(D0.lib (base+1)).length) ++
  D2.lib (base+1+(D0.lib (base+1)).length+(D1.lib (base+1+(D0.lib (base+1)).length)).length) ++
  D3.lib (base+1+(D0.lib (base+1)).length+(D1.lib (base+1+(D0.lib (base+1)).length)).length+
    (D2.lib (base+1+(D0.lib (base+1)).length+(D1.lib (base+1+(D0.lib (base+1)).length)).length)).length)

theorem wbj_inst_left {P : Program} {b : ℕ} {l₁ l₂ : Program} (h : Installed P b (l₁ ++ l₂)) :
    Installed P b l₁ := by
  intro i hi
  have := h i (by simp; omega)
  rw [this, List.getElem?_append_left hi]

theorem wbj_inst_right {P : Program} {b : ℕ} {l₁ l₂ : Program} (h : Installed P b (l₁ ++ l₂)) :
    Installed P (b+l₁.length) l₂ := by
  intro i hi
  have := h (l₁.length+i) (by simp; omega)
  rw [show b+(l₁.length+i) = b+l₁.length+i by omega] at this
  rw [this, List.getElem?_append_right (by omega)]
  simp

theorem wbj_inst_head {P : Program} {b : ℕ} {s : Stmt} {l : Program} (h : Installed P b (s :: l)) :
    P[b+0]? = some s := by
  have := h 0 (by simp)
  simpa using this

theorem wbj_inst_seg {P : Program} {b : ℕ} {pre sub post : Program}
    (h : Installed P b (pre ++ sub ++ post)) : Installed P (b+pre.length) sub := by
  intro i hi
  have := h (pre.length+i) (by simp; omega)
  rw [show b+(pre.length+i) = b+pre.length+i by omega] at this
  rw [this, List.append_assoc, List.getElem?_append_right (by omega), List.getElem?_append_left
    (by simpa using hi)]
  simp

theorem wbJLib_installed (D0 : WBSites) (D1 : WBFill) (D2 : WBYates) (D3 : WBEmit) {P : Program} {base : ℕ}
    (h : Installed P base (wbJLib D0 D1 D2 D3 base)) :
    P[base+0]? = some (wbJBody (base+1+D0.entry) (base+1+(D0.lib (base+1)).length+D1.entry)
    (base+1+(D0.lib (base+1)).length+(D1.lib (base+1+(D0.lib (base+1)).length)).length+D2.entry)
    (base+1+(D0.lib (base+1)).length+(D1.lib (base+1+(D0.lib (base+1)).length)).length+
      (D2.lib (base+1+(D0.lib (base+1)).length+(D1.lib (base+1+(D0.lib (base+1)).length)).length)).length+
      D3.entry)) ∧
    Installed P (base+1) (D0.lib (base+1)) ∧
    Installed P (base+1+(D0.lib (base+1)).length) (D1.lib (base+1+(D0.lib (base+1)).length)) ∧
    Installed P (base+1+(D0.lib (base+1)).length+(D1.lib (base+1+(D0.lib (base+1)).length)).length)
      (D2.lib (base+1+(D0.lib (base+1)).length+(D1.lib (base+1+(D0.lib (base+1)).length)).length)) ∧
    Installed P (base+1+(D0.lib (base+1)).length+(D1.lib (base+1+(D0.lib (base+1)).length)).length+
        (D2.lib (base+1+(D0.lib (base+1)).length+(D1.lib (base+1+(D0.lib (base+1)).length)).length)).length)
      (D3.lib (base+1+(D0.lib (base+1)).length+(D1.lib (base+1+(D0.lib (base+1)).length)).length+
        (D2.lib (base+1+(D0.lib (base+1)).length+(D1.lib (base+1+(D0.lib (base+1)).length)).length)).length)) := by
  unfold wbJLib at h
  generalize wbJBody _ _ _ _ = s0 at h ⊢
  generalize D0.lib (base+1) = l0 at h ⊢
  generalize D1.lib (base+1+l0.length) = l1 at h ⊢
  generalize D2.lib (base+1+l0.length+l1.length) = l2 at h ⊢
  generalize D3.lib (base+1+l0.length+l1.length+l2.length) = l3 at h ⊢
  refine ⟨?_,?_,?_,?_,?_⟩
  · have := h 0 (by simp)
    simpa using this
  · have := wbj_inst_seg (pre := [s0]) (sub := l0) (post := l1 ++ l2 ++ l3) (by simpa using h)
    simpa using this
  · have := wbj_inst_seg (pre := [s0] ++ l0) (sub := l1) (post := l2 ++ l3) (by simpa using h)
    simp only [List.length_append, List.length_singleton] at this
    rw [show base+(1+l0.length) = base+1+l0.length by omega] at this
    exact this
  · have := wbj_inst_seg (pre := [s0] ++ l0 ++ l1) (sub := l2) (post := l3) (by simpa using h)
    simp only [List.length_append, List.length_singleton] at this
    rw [show base+(1+l0.length+l1.length) = base+1+l0.length+l1.length by omega] at this
    exact this
  · have := wbj_inst_seg (pre := [s0] ++ l0 ++ l1 ++ l2) (sub := l3) (post := []) (by simpa using h)
    simp only [List.length_append, List.length_singleton] at this
    rw [show base+(1+l0.length+l1.length+l2.length) = base+1+l0.length+l1.length+l2.length by omega] at this
    exact this

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabDjMath` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables: one rare set (`Dg`), the arithmetic
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The word bounds the four lower parts need, from `wbWord`. -/
theorem wbj_word (k Bd : ℕ) (hk : 1 ≤ k) :
    16^(k+1) ≤ wbWord k Bd ∧ Bd+3+2^16*(2*k+1) ≤ wbWord k Bd ∧ 16^k*Bd+64 ≤ wbWord k Bd ∧
    12^k*Bd ≤ wbWord k Bd ∧ 2^16*(2*k+1) ≤ wbWord k Bd := by
  unfold wbWord
  have hP : 16 ≤ 16^k := by
    calc 16 = 16^1 := by norm_num
      _ ≤ 16^k := Nat.pow_le_pow_right (by norm_num) hk
  have h12 : 12^k ≤ 16^k := Nat.pow_le_pow_left (by norm_num) k
  have hs : 16^(k+1) = 16*16^k := by rw [pow_succ]; ring
  rw [hs]
  have hm : 12^k*Bd ≤ 16^k*Bd := Nat.mul_le_mul_right _ h12
  have e1 : 16*16^k*(Bd+1) = 16*16^k*Bd+16*16^k := by ring
  have e2 : 16^k*Bd ≤ 16*16^k*Bd := by nlinarith [Nat.zero_le (16^k*Bd)]
  have e3 : Bd ≤ 16*16^k*Bd := by nlinarith [Nat.zero_le Bd]
  refine ⟨by nlinarith, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> nlinarith

/-- A fill entry depends on the data only through the read cells. -/
theorem wbj_fill_congr (n k W t rem off rl : ℕ) (r lo ω : ℕ → ℕ) (R₁ R₂ : ℕ → ℤ) (j : ℕ)
    (h : R₁ (wbLsum n r lo ω j) = R₂ (wbLsum n r lo ω j)) :
    wbFillG n k W t rem off rl r lo ω R₁ j = wbFillG n k W t rem off rl r lo ω R₂ j := by
  unfold wbFillG
  split_ifs
  · exact h
  · rfl

theorem wbj_fill_abs (n k W t rem off rl : ℕ) (r lo ω : ℕ → ℕ) (R : ℕ → ℤ) (j B : ℕ)
    (h : |R (wbLsum n r lo ω j)| ≤ B) : |wbFillG n k W t rem off rl r lo ω R j| ≤ B := by
  unfold wbFillG
  split_ifs
  · exact h
  · simp

theorem wbj_yates_congr (n : ℕ) (r s : ℕ → ℕ) (A : ℕ → ℕ → ℕ → ℤ) (X₁ X₂ : ℕ → ℤ) (i : ℕ)
    (h : ∀ j < wbPre r n, X₁ j = X₂ j) : wbYates n r s A X₁ i = wbYates n r s A X₂ i := by
  unfold wbYates
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [h j (Finset.mem_range.mp hj)]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabBLib` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables: one channel (B), the program

Frame `[cx, co, nA, rank, a]`; `cx` is the context record `wbCxList` (matrices at `cx+32`).
```
v5 := M ; v6 := k ; v7 := W ; v8 := cut ; v9 := rb ; v10 := tbl ; v11 := 4^{2k} ; v12 := 2^W
v13 := 4^M ; v14 := M/2 ; v15 := 2M ; v23 := side ; v16 := mask := 0 ; v17 := nN := 0
for v18 < nA: v19 := M[co+v18] ; v20 := 1 ; for v21 < v19: v20 := 2·v20 ; v16 += v20 ; nN += [v19 < M]
v22 := nA-nN ; v24 := opp ; v25 := max nN nO ; v26 := rem
v27 := cx+32 ; v28 := 4^M(2M+1) ; v29 := cut·2^W ; v30 := rb+1+mask(2M+1)
for v31 < k: v32 := (rank·k+t)·4^{2k}·v29 ; for v33 < cut:
   v34 := tbl+v32+deg·2^W ; v35 := v30+deg ; v36 := Ct [k,W,opp,t,rem,mt,v35,v28,v34,v29,a]
```
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The doubling loop: `v20 := 2^{v19}`. -/
def wbChPow : Stmt :=
  .set 20 (k 1) ;; .for 21 (v 19) (.set 20 (v 20 +' v 20))

/-- The mask and the normal count. -/
def wbChMaskLoop : Stmt :=
  .set 16 (k 0) ;; .set 17 (k 0) ;;
  .for 18 (v 2) (
    .set 19 (M (v 1 +' v 18)) ;; wbChPow ;;
    .set 16 (v 16 +' v 20) ;;
    .ite (v 19 <' v 5) (.set 17 (v 17 +' k 1)) .skip)

/-- The `(t, deg)` loops. -/
def wbChTD (pC : ℕ) : Stmt :=
  .for 31 (v 6) (
    .set 32 ((v 3 *' v 6 +' v 31) *' v 11 *' v 29) ;;
    .for 33 (v 8) (
      .set 34 (v 10 +' v 32 +' v 33 *' v 12) ;;
      .set 35 (v 30 +' v 33) ;;
      .call pC [v 6, v 7, v 24, v 31, v 26, v 27, v 35, v 28, v 34, v 29, v 4] 36))

def wbChBody (pC : ℕ) : Stmt :=
  .set 5 (M (v 0)) ;; .set 6 (M (v 0 +' k 1)) ;; .set 7 (M (v 0 +' k 2)) ;;
  .set 8 (M (v 0 +' k 3)) ;; .set 9 (M (v 0 +' k 7)) ;; .set 10 (M (v 0 +' k 8)) ;;
  .set 11 (M (v 0 +' k 10)) ;; .set 12 (M (v 0 +' k 11)) ;; .set 13 (M (v 0 +' k 12)) ;;
  .set 14 (M (v 0 +' k 13)) ;; .set 15 (M (v 0 +' k 14)) ;; .set 23 (M (v 0 +' k 6)) ;;
  wbChMaskLoop ;;
  .set 22 (v 2 -' v 17) ;;
  .ite (v 23 =' k 1)
    (.ite (v 22 <' v 17) (.set 24 (k 1)) (.set 24 (k 0)))
    (.ite (v 17 <' v 22) (.set 24 (k 1)) (.set 24 (k 0))) ;;
  .ite (v 17 <' v 22) (.set 25 (v 22)) (.set 25 (v 17)) ;;
  .ite (v 25 <' v 14 +' k 1) (.set 26 (v 14 -' v 25)) (.set 26 (k 0)) ;;
  .set 27 (v 0 +' k 32) ;; .set 28 (v 13 *' (v 15 +' k 1)) ;; .set 29 (v 8 *' v 12) ;;
  .set 30 (v 9 +' k 1 +' v 16 *' (v 15 +' k 1)) ;;
  wbChTD pC ;;
  .set 0 (k 0)

def wbChLib (Ct : WBTD) (base : ℕ) : Program :=
  [wbChBody (base+1+Ct.entry)] ++ Ct.lib (base+1)

theorem wbChLib_installed (Ct : WBTD) {P : Program} {base : ℕ}
    (h : Installed P base (wbChLib Ct base)) :
    P[base+0]? = some (wbChBody (base+1+Ct.entry)) ∧ Installed P (base+1) (Ct.lib (base+1)) := by
  refine ⟨?_,?_⟩
  · have := h 0 (by simp [wbChLib])
    simpa [wbChLib] using this
  · intro i hi
    have := h (1+i) (by simp [wbChLib]; omega)
    rw [← Nat.add_assoc] at this
    rw [this, wbChLib, List.getElem?_append_right (by simp)]
    simp

end

end Frontier
end APSPResearch

end

-- ported by pkg/scripts/port.py

import Submission.M100
import Submission.M128
import Submission.M131
import Submission.M137
import Submission.M145
import Submission.M146
import Submission.M4
import Submission.M92
import Submission.M97
import Submission.M99

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `FrontierH2_Q3_OwnersKeyKUOut` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K1 `kunit` (h2q3nku_): the outer mask loop, one round

Registers: `1 c`, `2 out`, `3 n`, `6 W5`, `7 W2`, `8 m`, `9 E`, `11 cnt` (`= |Fl|/2`), `12 M` (loop
variable), `13 res`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

def h2q3nkuEnv (ps : ℕ) : SmEnv where
  O := fun p args _ => if p = ps then
    h2q3nkuScanVal (args.getD 4 0) (args.getD 0 0) (args.getD 5 0) (args.getD 1 0) else 0
  Mf := fun _ _ μ => μ
  Rf := fun _ _ r => r
  Tc := fun _ args => 320*(args.getD 4 0)+100

def h2q3nkuCallA (ps : ℕ) : List Sm := [.call ps [v 1, v 12, v 6, v 7, v 3, v 8] 13]

def h2q3nkuStores : List Sm :=
  [.st (v 2 +' (v 11 *' k 2)) (v 13), .st ((v 2 +' (v 11 *' k 2)) +' k 1) (v 9),
    .set 11 (v 11 +' k 1)]

def h2q3nkuCn : Cn := .lt (v 13) (v 6)

def h2q3nkuOutBody (ps : ℕ) : Stmt :=
  smStmt (h2q3nkuCallA ps) ;; Stmt.ite h2q3nkuCn.cond (smStmt h2q3nkuStores) Stmt.skip

def h2q3nkuBst (ps : ℕ) (s : SlSt) : SlSt :=
  if h2q3nkuCn.b (smRun (h2q3nkuEnv ps) (h2q3nkuCallA ps) s).ρ then
    smRun (h2q3nkuEnv ps) h2q3nkuStores (smRun (h2q3nkuEnv ps) (h2q3nkuCallA ps) s)
  else smRun (h2q3nkuEnv ps) (h2q3nkuCallA ps) s

def h2q3nkuOutInv (n c m E out : ℕ) (μ0 : ℕ → ℤ) (r0 : Set ℤ) (j : ℕ) (s : SlSt) : Prop :=
  s.ρ 1 = c ∧ s.ρ 2 = out ∧ s.ρ 3 = n ∧ s.ρ 6 = 5^n ∧ s.ρ 7 = 2^n ∧ s.ρ 8 = m ∧ s.ρ 9 = E ∧
  s.ρ 11 * 2 = (h2q3nkuFl n c m E j).length ∧ s.ρ 12 = j ∧
  s.μ = h2q3nkuMem μ0 out (h2q3nkuFl n c m E j) ∧ r0 ⊆ s.r ∧
  ∀ z < (h2q3nkuFl n c m E j).length, ((out+z : ℕ) : ℤ) ∈ s.r

theorem h2q3nku_call_run (ps n c m E out : ℕ) (μ0 : ℕ → ℤ) (r0 : Set ℤ) (j : ℕ) (s : SlSt)
    (hs : h2q3nkuOutInv n c m E out μ0 r0 j s) :
    (smRun (h2q3nkuEnv ps) (h2q3nkuCallA ps) s).ρ =
        Function.update s.ρ 13 (h2q3nkuScanVal n c m j) ∧
      (smRun (h2q3nkuEnv ps) (h2q3nkuCallA ps) s).μ = s.μ ∧
      (smRun (h2q3nkuEnv ps) (h2q3nkuCallA ps) s).r = s.r := by
  obtain ⟨h1, h2, h3, h6, h7, h8, h9, h11, h12, hm, hr, hc⟩ := hs
  simp [h2q3nkuCallA, smRun, Sm.step_call_nku, h2q3nkuEnv, slEv, h1, h3, h6, h7, h8, h12]

theorem h2q3nku_out_step (ps n c m E out : ℕ) (μ0 : ℕ → ℤ) (r0 : Set ℤ) (j : ℕ) (s : SlSt)
    (hs : h2q3nkuOutInv n c m E out μ0 r0 j s) :
    h2q3nkuOutInv n c m E out μ0 r0 (j+1)
      { h2q3nkuBst ps s with ρ := Function.update (h2q3nkuBst ps s).ρ 12 (j+1) } := by
  obtain ⟨ρ13, hμ1, hr1⟩ := h2q3nku_call_run ps n c m E out μ0 r0 j s hs
  obtain ⟨h1, h2, h3, h6, h7, h8, h9, h11, h12, hm, hr, hc⟩ := hs
  have hlt := h2q3nku_scanVal_lt n c m j
  unfold h2q3nkuBst
  by_cases hv : h2q3nkuValid n c m j
  · have hb : h2q3nkuCn.b (smRun (h2q3nkuEnv ps) (h2q3nkuCallA ps) s).ρ = true := by
      simp [h2q3nkuCn, Cn.b, slEv, ρ13, h6, hlt.2 hv]
    rw [if_pos hb]
    have hk : h2q3nkuScanVal n c m j = h2q3nkuKept n c j := by simp [h2q3nkuScanVal, hv]
    simp only [h2q3nkuStores, smRun, Sm.step_st_nku, Sm.step_set', slEv, ρ13, hμ1, hr1,
      Function.update_apply, h2, h9, h11, hk, Nat.reduceEqDiff, reduceIte, ite_true]
    unfold h2q3nkuOutInv
    rw [h2q3nkuFl_succ, if_pos hv]
    have hl : (h2q3nkuFl n c m E j ++ [(h2q3nkuKept n c j : ℤ), (E : ℤ)]).length =
        (h2q3nkuFl n c m E j).length + 2 := by simp
    refine ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h6,
      by simpa using h7, by simpa using h8, by simpa using h9, ?_, by simp, ?_, ?_, ?_⟩
    · rw [hl]; simp [Function.update_apply]; omega
    · simp only [hm, h2q3nkuMem_snoc]
    · intro z hz; simp only [Set.mem_insert_iff]; exact Or.inr (Or.inr (hr hz))
    · intro z hz
      rw [hl] at hz
      simp only [Set.mem_insert_iff]
      by_cases hz1 : z < (h2q3nkuFl n c m E j).length
      · exact Or.inr (Or.inr (hc z hz1))
      · have : z = (h2q3nkuFl n c m E j).length ∨ z = (h2q3nkuFl n c m E j).length + 1 := by omega
        rcases this with rfl | rfl
        · right; left; rfl
        · left; rfl
  · have hb : h2q3nkuCn.b (smRun (h2q3nkuEnv ps) (h2q3nkuCallA ps) s).ρ = false := by
      simp [h2q3nkuCn, Cn.b, slEv, ρ13, h6]
      by_contra hh
      exact hv (hlt.1 (by omega))
    rw [if_neg (by simp [hb])]
    unfold h2q3nkuOutInv
    rw [h2q3nkuFl_succ, if_neg hv, List.append_nil]
    simp only [ρ13, hμ1, hr1, Function.update_apply, Nat.reduceEqDiff, reduceIte]
    exact ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h6,
      by simpa using h7, by simpa using h8, by simpa using h9, by simpa using h11, by simp, hm, hr, hc⟩


end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKUStepA` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K1 `kunit` (h2q3nku_): the scan round, first half (the digit of `Z`)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

/-- One subtraction round. -/
def h2q3nkuF (W : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := if W ≤ p.1 then (p.1 - W, p.2+1) else p

theorem h2q3nku_four (W Z : ℕ) (hW : 0 < W) (hZ : Z < 5*W) :
    h2q3nkuF W (h2q3nkuF W (h2q3nkuF W (h2q3nkuF W (Z, 0)))) = (Z % W, Z / W) := by
  obtain ⟨q, hq, hq5, hZe⟩ := h2q3nku_digs Z W hW hZ
  rw [← hq]
  have hr := Nat.mod_lt Z hW
  generalize Z % W = r at *
  subst hZe
  interval_cases q <;> simp only [h2q3nkuF] <;> split_ifs <;> simp <;> omega

section

variable (E : SmEnv)

theorem h2q3nku_c5_step (s : SlSt) :
    (smRun E h2q3nkuC5 s).ρ 0 = (h2q3nkuF (s.ρ 2) (s.ρ 0, s.ρ 7)).1 ∧
    (smRun E h2q3nkuC5 s).ρ 7 = (h2q3nkuF (s.ρ 2) (s.ρ 0, s.ρ 7)).2 ∧
    (∀ x, x ≠ 0 → x ≠ 7 → (smRun E h2q3nkuC5 s).ρ x = s.ρ x) ∧
    (smRun E h2q3nkuC5 s).μ = s.μ ∧ (smRun E h2q3nkuC5 s).r = s.r := by
  obtain ⟨ρ, μ, r⟩ := s
  simp only [h2q3nkuC5, smRun, Sm.step_cset', Cn.b, slEv, h2q3nkuF]
  by_cases h : ρ 2 < ρ 0 + 1
  · have h' : ρ 2 ≤ ρ 0 := by omega
    simp [h, h', Function.update_apply]
    intro x hx0 hx7; simp [hx0, hx7]
  · have h' : ¬ ρ 2 ≤ ρ 0 := by omega
    simp [h, h']

theorem h2q3nku_c5_two (s : SlSt) :
    (smRun E h2q3nkuC5 s).ρ 2 = s.ρ 2 := by
  have := (h2q3nku_c5_step E s).2.2.1 2 (by omega) (by omega); exact this

/-- The four rounds. -/
theorem h2q3nku_blockA (s : SlSt) (W Z : ℕ) (h0 : s.ρ 0 = Z) (h2 : s.ρ 2 = W) (hW : 0 < W)
    (hZ : Z < 5*W) :
    (smRun E ([.set 7 (k 0)] ++ h2q3nkuC5 ++ h2q3nkuC5 ++ h2q3nkuC5 ++ h2q3nkuC5) s).ρ 0 = Z % W ∧
    (smRun E ([.set 7 (k 0)] ++ h2q3nkuC5 ++ h2q3nkuC5 ++ h2q3nkuC5 ++ h2q3nkuC5) s).ρ 7 = Z / W ∧
    (∀ x, x ≠ 0 → x ≠ 7 → (smRun E ([.set 7 (k 0)] ++ h2q3nkuC5 ++ h2q3nkuC5 ++ h2q3nkuC5 ++
      h2q3nkuC5) s).ρ x = s.ρ x) ∧
    (smRun E ([.set 7 (k 0)] ++ h2q3nkuC5 ++ h2q3nkuC5 ++ h2q3nkuC5 ++ h2q3nkuC5) s).μ = s.μ ∧
    (smRun E ([.set 7 (k 0)] ++ h2q3nkuC5 ++ h2q3nkuC5 ++ h2q3nkuC5 ++ h2q3nkuC5) s).r = s.r := by
  simp only [smRun_append]
  set s0 := smRun E [.set 7 (k 0)] s with hs0
  have e0 : s0.ρ 0 = Z := by simp [hs0, smRun, Sm.step_set', Function.update_apply, h0]
  have e7 : s0.ρ 7 = 0 := by simp [hs0, smRun, Sm.step_set', slEv]
  have e2 : s0.ρ 2 = W := by simp [hs0, smRun, Sm.step_set', Function.update_apply, h2]
  obtain ⟨a0, a7, ao, am, ar⟩ := h2q3nku_c5_step E s0
  have b2 := h2q3nku_c5_two E s0
  set s1 := smRun E h2q3nkuC5 s0
  obtain ⟨c0, c7, co, cm, cr⟩ := h2q3nku_c5_step E s1
  have d2 := h2q3nku_c5_two E s1
  set s2 := smRun E h2q3nkuC5 s1
  obtain ⟨f0, f7, fo, fm, fr⟩ := h2q3nku_c5_step E s2
  have g2 := h2q3nku_c5_two E s2
  set s3 := smRun E h2q3nkuC5 s2
  obtain ⟨i0, i7, io, im, ir⟩ := h2q3nku_c5_step E s3
  have j2 := h2q3nku_c5_two E s3
  set s4 := smRun E h2q3nkuC5 s3
  have key := h2q3nku_four W Z hW hZ
  have hz : s4.ρ 0 = (h2q3nkuF W (h2q3nkuF W (h2q3nkuF W (h2q3nkuF W (Z, 0))))).1 ∧
      s4.ρ 7 = (h2q3nkuF W (h2q3nkuF W (h2q3nkuF W (h2q3nkuF W (Z, 0))))).2 := by
    rw [i0, i7, f0, f7, c0, c7, a0, a7]
    simp only [g2, d2, b2, e0, e7, e2, and_self]
  rw [key] at hz
  refine ⟨hz.1, hz.2, fun x h0' h7' => ?_, ?_, ?_⟩
  · rw [io x h0' h7', fo x h0' h7', co x h0' h7', ao x h0' h7']
    simp [hs0, smRun, Sm.step_set', Function.update_apply, h7']
  · rw [im, fm, cm, am]; rfl
  · rw [ir, fr, cr, ar]; rfl

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKUStepB` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K1 `kunit` (h2q3nku_): the scan round, second half (the tail) and `smOk` facts
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

def h2q3nkuTail : List Sm :=
  [.set 0 (v 0 *' k 5), .set 8 (k 0),
    .cset (.lt (v 3) (v 6 +' k 1)) 8 (v 8 +' k 1), .cset (.lt (v 3) (v 6 +' k 1)) 6 (v 6 -' v 3),
    .set 6 (v 6 *' k 2), .cset (.lt (v 7) (k 1)) 9 (v 9 +' v 8), .set 10 (v 10 +' v 8),
    .set 11 ((v 11 *' k 5) +' (v 7 *' (k 1 -' v 8)))]

theorem h2q3nku_body_eq : h2q3nkuScanBody =
    ([.set 7 (k 0)] ++ h2q3nkuC5 ++ h2q3nkuC5 ++ h2q3nkuC5 ++ h2q3nkuC5) ++ h2q3nkuTail := rfl

section

variable (E : SmEnv) {lim : Limits} {P : Program} {d B : ℕ}

theorem h2q3nku_smOk_append (l1 l2 : List Sm) (s : SlSt) :
    smOk E lim P d B (l1 ++ l2) s ↔ smOk E lim P d B l1 s ∧ smOk E lim P d B l2 (smRun E l1 s) := by
  induction l1 generalizing s with
  | nil => simp [smOk, smRun]
  | cons a l ih => simp only [List.cons_append, smOk, smRun, ih, and_assoc]

theorem h2q3nku_tail_run (s : SlSt) (zr q Y W2 : ℕ) (h0 : s.ρ 0 = zr) (h7 : s.ρ 7 = q)
    (h6 : s.ρ 6 = Y) (h3 : s.ρ 3 = W2) :
    let b := if W2 ≤ Y then 1 else 0
    (smRun E h2q3nkuTail s).ρ 0 = 5*zr ∧ (smRun E h2q3nkuTail s).ρ 6 = 2*(Y - b*W2) ∧
    (smRun E h2q3nkuTail s).ρ 8 = b ∧
    (smRun E h2q3nkuTail s).ρ 9 = s.ρ 9 + (if q = 0 then b else 0) ∧
    (smRun E h2q3nkuTail s).ρ 10 = s.ρ 10 + b ∧
    (smRun E h2q3nkuTail s).ρ 11 = 5*s.ρ 11 + q*(1-b) ∧
    (∀ x, x ≠ 0 → x ≠ 6 → x ≠ 8 → x ≠ 9 → x ≠ 10 → x ≠ 11 → (smRun E h2q3nkuTail s).ρ x = s.ρ x) ∧
    (smRun E h2q3nkuTail s).μ = s.μ ∧ (smRun E h2q3nkuTail s).r = s.r := by
  obtain ⟨ρ, μ, r⟩ := s
  simp only at h0 h7 h6 h3
  by_cases hy : W2 ≤ Y <;> by_cases hq : q = 0 <;>
  · simp [h2q3nkuTail, smRun, Sm.step_set', Sm.step_cset', Cn.b, slEv, Function.update_apply,
      h0, h7, h6, h3, hy, hq]
    try (and_intros <;> first | omega | (intro x h0' h6' h8' h9' h10' h11'; simp [h0', h6', h8', h9', h10', h11']))

theorem h2q3nku_step_run (μ : ℕ → ℤ) (r : Set ℤ) (ρ : ℕ → ℕ) (Z Y W5 W2 : ℕ)
    (h0 : ρ 0 = Z) (h2 : ρ 2 = W5) (h3 : ρ 3 = W2) (h6 : ρ 6 = Y)
    (hW5 : 0 < W5) (hW2 : 0 < W2) (hZ : Z < 5*W5) (hY : Y < 2*W2) :
    (smRun E h2q3nkuScanBody ⟨ρ, μ, r⟩).ρ 0 = 5*(Z % W5) ∧
    (smRun E h2q3nkuScanBody ⟨ρ, μ, r⟩).ρ 6 = 2*(Y % W2) ∧
    (smRun E h2q3nkuScanBody ⟨ρ, μ, r⟩).ρ 9 = ρ 9 + (if Z / W5 = 0 then Y / W2 else 0) ∧
    (smRun E h2q3nkuScanBody ⟨ρ, μ, r⟩).ρ 10 = ρ 10 + Y / W2 ∧
    (smRun E h2q3nkuScanBody ⟨ρ, μ, r⟩).ρ 11 = 5*ρ 11 + Z / W5 * (1 - Y / W2) ∧
    (∀ x, x ≠ 0 → x ≠ 6 → x ≠ 7 → x ≠ 8 → x ≠ 9 → x ≠ 10 → x ≠ 11 →
      (smRun E h2q3nkuScanBody ⟨ρ, μ, r⟩).ρ x = ρ x) ∧
    (smRun E h2q3nkuScanBody ⟨ρ, μ, r⟩).μ = μ ∧ (smRun E h2q3nkuScanBody ⟨ρ, μ, r⟩).r = r := by
  rw [h2q3nku_body_eq, smRun_append]
  obtain ⟨A0, A7, Ao, Am, Ar⟩ := h2q3nku_blockA E ⟨ρ, μ, r⟩ W5 Z h0 h2 hW5 hZ
  set sA := smRun E ([.set 7 (k 0)] ++ h2q3nkuC5 ++ h2q3nkuC5 ++ h2q3nkuC5 ++ h2q3nkuC5) ⟨ρ, μ, r⟩
  have e6 : sA.ρ 6 = Y := by rw [Ao 6 (by omega) (by omega)]; exact h6
  have e3 : sA.ρ 3 = W2 := by rw [Ao 3 (by omega) (by omega)]; exact h3
  obtain ⟨T0, T6, T8, T9, T10, T11, To, Tm, Tr⟩ := h2q3nku_tail_run E sA (Z % W5) (Z / W5) Y W2 A0 A7 e6 e3
  have hb : (if W2 ≤ Y then 1 else 0) = Y / W2 := by
    split_ifs with hy
    · exact (Nat.div_eq_of_lt_le (by omega) (by omega)).symm
    · exact (Nat.div_eq_of_lt (by omega)).symm
  have hm : Y - (if W2 ≤ Y then 1 else 0) * W2 = Y % W2 := by
    by_cases hy : W2 ≤ Y
    · have hd : Y / W2 = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      have := Nat.div_add_mod Y W2
      rw [hd] at this; simp only [hy, if_true]; omega
    · rw [if_neg hy, Nat.mod_eq_of_lt (by omega)]; simp
  refine ⟨T0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [T6, hm]
  · rw [T9, hb, Ao 9 (by omega) (by omega)]
  · rw [T10, hb, Ao 10 (by omega) (by omega)]
  · rw [T11, hb, Ao 11 (by omega) (by omega)]
  · intro x h0' h6' h7' h8' h9' h10' h11'
    rw [To x h0' h6' h8' h9' h10' h11', Ao x h0' h7']
  · rw [Tm, Am]
  · rw [Tr, Ar]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKUDig` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K1 `kunit` (h2q3nku_): the scan loop invariant, digit arithmetic
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

theorem h2q3nku_zdiv (b j t c : ℕ) (hb : 0 < b) :
    (b^(j+1) * (c % b^(t+1))) / b^(j+1+t) = c / b^t % b := by
  have hp : 0 < b^(j+1) := by positivity
  rw [pow_add b (j+1) t, Nat.mul_div_mul_left _ _ hp]
  rw [pow_succ, Nat.mod_mul_right_div_self]

theorem h2q3nku_zmod (b j t c : ℕ) (hb : 0 < b) :
    (b^(j+1) * (c % b^(t+1))) % b^(j+1+t) = b^(j+1) * (c % b^t) := by
  have hp : 0 < b^(j+1) := by positivity
  rw [pow_add b (j+1) t, Nat.mul_mod_mul_left]
  congr 1
  exact Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (by omega))

theorem h2q3nku_zlt (b j t c : ℕ) (hb : 0 < b) :
    b^(j+1) * (c % b^(t+1)) < b * b^(j+1+t) := by
  have hp : 0 < b^(j+1) := by positivity
  have := Nat.mod_lt c (show 0 < b^(t+1) by positivity)
  calc b^(j+1) * (c % b^(t+1)) < b^(j+1) * b^(t+1) := Nat.mul_lt_mul_of_pos_left this hp
    _ = b * b^(j+1+t) := by ring

/-- top-`j` bit sum, bad count (resolved-digit-zero erased bits). -/
def h2q3nkuTB (n M j : ℕ) : ℕ := ∑ i ∈ Finset.Ico (n-j) n, h2q3nkuBit M i
def h2q3nkuTBad (n c M j : ℕ) : ℕ :=
  ∑ i ∈ Finset.Ico (n-j) n, (if h2q3nkuDig c i = 0 then h2q3nkuBit M i else 0)

theorem h2q3nku_TB_succ (n M j t : ℕ) (h : n = j+1+t) :
    h2q3nkuTB n M (j+1) = h2q3nkuBit M t + h2q3nkuTB n M j := by
  subst h
  unfold h2q3nkuTB
  have e1 : j+1+t-(j+1) = t := by omega
  have e2 : j+1+t-j = t+1 := by omega
  rw [e1, e2, Finset.sum_eq_sum_Ico_succ_bot (by omega)]

theorem h2q3nku_TBad_succ (n c M j t : ℕ) (h : n = j+1+t) :
    h2q3nkuTBad n c M (j+1) =
      (if h2q3nkuDig c t = 0 then h2q3nkuBit M t else 0) + h2q3nkuTBad n c M j := by
  subst h
  unfold h2q3nkuTBad
  have e1 : j+1+t-(j+1) = t := by omega
  have e2 : j+1+t-j = t+1 := by omega
  rw [e1, e2, Finset.sum_eq_sum_Ico_succ_bot (by omega)]

theorem h2q3nku_kept_succ (n c M t : ℕ) (ht : t < n) :
    h2q3nkuKept n c M / 5^t =
      5*(h2q3nkuKept n c M / 5^(t+1)) + (if h2q3nkuBit M t = 1 then 0 else h2q3nkuDig c t) := by
  rw [← h2q3nku_kept_dig n c M t ht, pow_succ, ← Nat.div_div_eq_div_mul]
  have := Nat.div_add_mod (h2q3nkuKept n c M / 5^t) 5
  omega

/-- The scan invariant. -/
def h2q3nkuScanInv (n c m M : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (j : ℕ) (s : SlSt) : Prop :=
  s.ρ 0 = 5^(j+1)*(c % 5^(n-j)) ∧ s.ρ 1 = M ∧ s.ρ 2 = 5^n ∧ s.ρ 3 = 2^n ∧ s.ρ 4 = n ∧ s.ρ 5 = m ∧
  s.ρ 6 = 2^(j+1)*(M % 2^(n-j)) ∧ s.ρ 9 = h2q3nkuTBad n c M j ∧ s.ρ 10 = h2q3nkuTB n M j ∧
  s.ρ 11 = h2q3nkuKept n c M / 5^(n-j) ∧ s.ρ 12 = j ∧ s.μ = μ ∧ s.r = r0

theorem h2q3nku_scan_step (E : SmEnv) (n c m M : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (j : ℕ) (hj : j < n)
    (s : SlSt) (hs : h2q3nkuScanInv n c m M μ r0 j s) :
    h2q3nkuScanInv n c m M μ r0 (j+1)
      { smRun E h2q3nkuScanBody s with
        ρ := Function.update (smRun E h2q3nkuScanBody s).ρ 12 (j+1) } := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h9, h10, h11, h12, hm, hr⟩ := hs
  obtain ⟨t, rfl⟩ : ∃ t, n = j+1+t := ⟨n-j-1, by omega⟩
  have e1 : j+1+t-j = t+1 := by omega
  have e2 : j+1+t-(j+1) = t := by omega
  rw [e1] at h0 h6 h11
  have hW5 : 0 < 5^(j+1+t) := by positivity
  have hW2 : 0 < 2^(j+1+t) := by positivity
  have hZ : s.ρ 0 < 5*5^(j+1+t) := by rw [h0]; exact h2q3nku_zlt 5 j t c (by norm_num)
  have hY : s.ρ 6 < 2*2^(j+1+t) := by rw [h6]; exact h2q3nku_zlt 2 j t M (by norm_num)
  obtain ⟨a0, a6, a9, a10, a11, ao, am, ar⟩ := h2q3nku_step_run E s.μ s.r s.ρ (s.ρ 0) (s.ρ 6)
    (5^(j+1+t)) (2^(j+1+t)) rfl h2 h3 rfl hW5 hW2 hZ hY
  have dz : _ = h2q3nkuDig c t := h2q3nku_zdiv 5 j t c (by norm_num)
  have dy : _ = h2q3nkuBit M t := h2q3nku_zdiv 2 j t M (by norm_num)
  have mz := h2q3nku_zmod 5 j t c (by norm_num)
  have my := h2q3nku_zmod 2 j t M (by norm_num)
  have hbit := h2q3nku_bit_lt M t
  have hk := h2q3nku_kept_succ (j+1+t) c M t (by omega)
  rw [h0, mz] at a0
  rw [h6, my] at a6
  rw [h0, h6, dz, dy] at a9
  rw [h6, dy] at a10
  rw [h0, h6, dz, dy] at a11
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Function.update_apply, Nat.reduceEqDiff, reduceIte]; rw [e2, a0]; simp only [pow_succ]; ring
  · simp only [Function.update_apply, Nat.reduceEqDiff, reduceIte]; rw [ao 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simpa using h1
  · simp only [Function.update_apply, Nat.reduceEqDiff, reduceIte]; rw [ao 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simpa using h2
  · simp only [Function.update_apply, Nat.reduceEqDiff, reduceIte]; rw [ao 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simpa using h3
  · simp only [Function.update_apply, Nat.reduceEqDiff, reduceIte]; rw [ao 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simpa using h4
  · simp only [Function.update_apply, Nat.reduceEqDiff, reduceIte]; rw [ao 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simpa using h5
  · simp only [Function.update_apply, Nat.reduceEqDiff, reduceIte]; rw [e2, a6]; simp only [pow_succ]; ring
  · simp only [Function.update_apply, Nat.reduceEqDiff, reduceIte]; rw [a9, h2q3nku_TBad_succ _ c M j t rfl, h9]; split_ifs <;> omega
  · simp only [Function.update_apply, Nat.reduceEqDiff, reduceIte]; rw [a10, h2q3nku_TB_succ _ M j t rfl, h10]; omega
  · simp only [Function.update_apply, Nat.reduceEqDiff, reduceIte]; rw [e2, a11, h11, hk]
    have hb := h2q3nku_bit_lt M t
    rcases (by omega : h2q3nkuBit M t = 0 ∨ h2q3nkuBit M t = 1) with hb0 | hb1
    · simp [hb0]
    · simp [hb1]
  · simp
  · rw [am]; exact hm
  · rw [ar]; exact hr

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKUOk` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K1 `kunit` (h2q3nku_): the `smOk` side conditions of the scan round
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

section

variable (E : SmEnv) {lim : Limits} {P : Program} {d B : ℕ}

theorem h2q3nku_c5_ok (s : SlSt) (hB : 1 ≤ B) (h0 : s.ρ 0 + 1 ≤ B) (h7 : s.ρ 7 + 1 ≤ B) :
    smOk E lim P d B h2q3nkuC5 s := by
  obtain ⟨ρ, μ, r⟩ := s
  simp only at h0 h7
  by_cases h : ρ 2 < ρ 0 + 1
  · simp [h2q3nkuC5, smOk, Sm.ok, Cn.ok, slRok, slEv, Sm.step_cset', Cn.b, h, hB, h0, h7,
      Function.update_apply]
    omega
  · simp [h2q3nkuC5, smOk, Sm.ok, Cn.ok, slRok, slEv, Sm.step_cset', Cn.b, h, hB, h0, h7]

theorem h2q3nku_F_le (W : ℕ) (p : ℕ × ℕ) :
    (h2q3nkuF W p).1 ≤ p.1 ∧ (h2q3nkuF W p).2 ≤ p.2 + 1 := by
  unfold h2q3nkuF; split_ifs <;> simp <;> omega

theorem h2q3nku_c5_le (s : SlSt) :
    (smRun E h2q3nkuC5 s).ρ 0 ≤ s.ρ 0 ∧ (smRun E h2q3nkuC5 s).ρ 7 ≤ s.ρ 7 + 1 := by
  obtain ⟨a0, a7, -⟩ := h2q3nku_c5_step E s
  have := h2q3nku_F_le (s.ρ 2) (s.ρ 0, s.ρ 7)
  rw [a0, a7]; exact this

theorem h2q3nku_blockA_ok (s : SlSt) (hB : 5 ≤ B) (h0 : s.ρ 0 + 1 ≤ B) :
    smOk E lim P d B ([.set 7 (k 0)] ++ h2q3nkuC5 ++ h2q3nkuC5 ++ h2q3nkuC5 ++ h2q3nkuC5) s := by
  simp only [h2q3nku_smOk_append, smRun_append]
  set s0 := smRun E [.set 7 (k 0)] s with hs0
  have e0 : s0.ρ 0 = s.ρ 0 := by simp [hs0, smRun, Sm.step_set', Function.update_apply]
  have e7 : s0.ρ 7 = 0 := by simp [hs0, smRun, Sm.step_set', slEv]
  obtain ⟨l1, l2⟩ := h2q3nku_c5_le E s0
  set s1 := smRun E h2q3nkuC5 s0
  obtain ⟨m1, m2⟩ := h2q3nku_c5_le E s1
  set s2 := smRun E h2q3nkuC5 s1
  obtain ⟨n1, n2⟩ := h2q3nku_c5_le E s2
  set s3 := smRun E h2q3nkuC5 s2
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simp [smOk, Sm.ok, slRok, hB]
  · exact h2q3nku_c5_ok E s0 (by omega) (by omega) (by omega)
  · exact h2q3nku_c5_ok E s1 (by omega) (by omega) (by omega)
  · exact h2q3nku_c5_ok E s2 (by omega) (by omega) (by omega)
  · exact h2q3nku_c5_ok E s3 (by omega) (by omega) (by omega)

theorem h2q3nku_tail_ok (s : SlSt) (hB : 5 ≤ B) (h0 : 5*s.ρ 0 ≤ B) (h7 : s.ρ 7 ≤ 4)
    (h6 : s.ρ 6 < 2*s.ρ 3) (h3 : 2*s.ρ 3 ≤ B) (h9 : s.ρ 9 + 1 ≤ B) (h10 : s.ρ 10 + 1 ≤ B)
    (h11 : 5*s.ρ 11 + 5 ≤ B) : smOk E lim P d B h2q3nkuTail s := by
  obtain ⟨ρ, μ, r⟩ := s
  simp only at h0 h7 h6 h3 h9 h10 h11
  by_cases hy : ρ 3 ≤ ρ 6 <;> by_cases hq : ρ 7 = 0 <;>
  · simp [h2q3nkuTail, smOk, Sm.ok, Cn.ok, slRok, slEv, Sm.step_set', Sm.step_cset', Cn.b,
      Function.update_apply, hy, hq, hB, h0, h3, h9, h10]
    try (and_intros <;> omega)

theorem h2q3nku_step_ok (s : SlSt) (W5 W2 : ℕ)
    (h2 : s.ρ 2 = W5) (h3 : s.ρ 3 = W2) (hW5 : 0 < W5) (hW2 : 0 < W2)
    (hZ : s.ρ 0 < 5*W5) (hY : s.ρ 6 < 2*W2)
    (hB5 : 5*W5 ≤ B) (hB2 : 2*W2 ≤ B) (h9 : s.ρ 9 + 1 ≤ B) (h10 : s.ρ 10 + 1 ≤ B)
    (h11 : 5*s.ρ 11 + 5 ≤ B) : smOk E lim P d B h2q3nkuScanBody s := by
  rw [h2q3nku_body_eq, h2q3nku_smOk_append]
  refine ⟨h2q3nku_blockA_ok E s (by omega) (by omega), ?_⟩
  obtain ⟨A0, A7, Ao, Am, Ar⟩ := h2q3nku_blockA E s W5 (s.ρ 0) rfl h2 hW5 hZ
  set sA := smRun E ([.set 7 (k 0)] ++ h2q3nkuC5 ++ h2q3nkuC5 ++ h2q3nkuC5 ++ h2q3nkuC5) s
  have hr : s.ρ 0 % W5 < W5 := Nat.mod_lt _ hW5
  have hq : s.ρ 0 / W5 < 5 := by rw [Nat.div_lt_iff_lt_mul hW5]; linarith
  have e3 : sA.ρ 3 = W2 := by rw [Ao 3 (by omega) (by omega)]; exact h3
  have e6 : sA.ρ 6 = s.ρ 6 := Ao 6 (by omega) (by omega)
  refine h2q3nku_tail_ok E sA (by omega) (by rw [A0]; omega) (by rw [A7]; omega)
    (by rw [e6, e3]; exact hY) (by rw [e3]; exact hB2) ?_ ?_ ?_
  · rw [Ao 9 (by omega) (by omega)]; exact h9
  · rw [Ao 10 (by omega) (by omega)]; exact h10
  · rw [Ao 11 (by omega) (by omega)]; exact h11

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKUScanRun` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K1 `kunit` (h2q3nku_): the scan procedure as an `IMeets`

Frame `[c, M, W5, W2, n, m]`; returns `kept` if the mask `M` is valid, else `5^n`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

def h2q3nkuScanPre2 : List Sm :=
  [.set 0 (v 0 *' k 5), .set 6 (v 1 *' k 2), .set 9 (k 0), .set 10 (k 0), .set 11 (k 0)]

def h2q3nkuScanStmt : Stmt :=
  smStmt h2q3nkuScanPre2 ;; (Stmt.for 12 (v 4) (smStmt h2q3nkuScanBody) ;; smStmt h2q3nkuScanPost)

theorem h2q3nku_TB_le (n M j : ℕ) : h2q3nkuTB n M j ≤ j := by
  unfold h2q3nkuTB
  calc _ ≤ ∑ i ∈ Finset.Ico (n-j) n, 1 := Finset.sum_le_sum fun i _ => by
        have := h2q3nku_bit_lt M i; omega
    _ ≤ j := by simp; omega

theorem h2q3nku_TBad_le (n c M j : ℕ) : h2q3nkuTBad n c M j ≤ j := by
  unfold h2q3nkuTBad
  calc _ ≤ ∑ i ∈ Finset.Ico (n-j) n, 1 := Finset.sum_le_sum fun i _ => by
        have := h2q3nku_bit_lt M i; split_ifs <;> omega
    _ ≤ j := by simp; omega

section

variable (E : SmEnv) {lim : Limits} {P : Program} {d B : ℕ}

theorem h2q3nku_scan_init (n c m M : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (hc : c < 5^n) (hM : M < 2^n) :
    h2q3nkuScanInv n c m M μ r0 0
      (smIter E h2q3nkuScanBody 12 (smRun E h2q3nkuScanPre2
        (m3init [c, M, 5^n, 2^n, n, m] μ r0)) 0) := by
  simp [h2q3nkuScanInv, smIter, smRun, h2q3nkuScanPre2, m3init, Sm.step_set', slEv,
    Function.update_apply, h2q3nkuTBad, h2q3nkuTB, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hM,
    Nat.div_eq_of_lt (h2q3nku_kept_lt n c M)]
  omega

theorem h2q3nku_scan_iter (n c m M : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (hc : c < 5^n) (hM : M < 2^n) :
    ∀ j ≤ n, h2q3nkuScanInv n c m M μ r0 j
      (smIter E h2q3nkuScanBody 12 (smRun E h2q3nkuScanPre2
        (m3init [c, M, 5^n, 2^n, n, m] μ r0)) j) := by
  intro j
  induction j with
  | zero => intro _; exact h2q3nku_scan_init E n c m M μ r0 hc hM
  | succ j ih => intro hj; exact h2q3nku_scan_step E n c m M μ r0 j (by omega) _ (ih (by omega))

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKUFin` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K1 `kunit` (h2q3nku_): the scan's post block and validity
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

theorem h2q3nku_valid_iff (n c m M : ℕ) :
    h2q3nkuValid n c m M ↔ h2q3nkuTBad n c M n = 0 ∧ h2q3nkuTB n M n = m := by
  unfold h2q3nkuValid h2q3nkuTBad h2q3nkuTB
  rw [Nat.sub_self, ← Finset.range_eq_Ico]
  refine and_congr ?_ Iff.rfl
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h i hi
    have hi' := Finset.mem_range.mp hi
    have := h2q3nku_bit_lt M i
    split_ifs with h0
    · by_contra hne
      exact h i hi' (by omega) h0
    · rfl
  · intro h i hi hb h0
    have := h i (Finset.mem_range.mpr hi)
    rw [if_pos h0] at this
    omega

section

variable (E : SmEnv) {lim : Limits} {P : Program} {d B : ℕ}

theorem h2q3nku_post_run (n c m M : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (s : SlSt)
    (hs : h2q3nkuScanInv n c m M μ r0 n s) :
    (smRun E h2q3nkuScanPost s).ρ 0 = h2q3nkuScanVal n c m M ∧
    (smRun E h2q3nkuScanPost s).μ = μ ∧ (smRun E h2q3nkuScanPost s).r = r0 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h9, h10, h11, h12, hm, hr⟩ := hs
  have hv := h2q3nku_valid_iff n c m M
  simp only [Nat.sub_self, pow_zero, Nat.div_one] at h11
  obtain ⟨ρ, μ', r'⟩ := s
  simp only at h2 h5 h9 h10 h11 hm hr
  unfold h2q3nkuScanVal
  by_cases hval : h2q3nkuValid n c m M
  · obtain ⟨hb, hc⟩ := hv.1 hval
    simp [h2q3nkuScanPost, smRun, Sm.step_set', Sm.step_cset', Cn.b, slEv, Function.update_apply,
      hval, h9, h10, h11, h5, hb, hc, hm, hr]
  · have : ¬ (h2q3nkuTBad n c M n = 0 ∧ h2q3nkuTB n M n = m) := fun h => hval (hv.2 h)
    have e : ¬ (ρ 9 = 0 ∧ ρ 10 = m) := by rw [h9, h10]; exact this
    by_cases hb : 0 < ρ 9
    · simp [h2q3nkuScanPost, smRun, Sm.step_set', Sm.step_cset', Cn.b, slEv, Function.update_apply,
        hval, h2, hb, hm, hr]
    · have hb0 : ρ 9 = 0 := by omega
      have hne : ρ 10 ≠ m := fun h => e ⟨hb0, h⟩
      rcases Nat.lt_or_gt_of_ne hne with hl | hl
      · simp [h2q3nkuScanPost, smRun, Sm.step_set', Sm.step_cset', Cn.b, slEv,
          Function.update_apply, hval, h2, h5, hb0, hl, hm, hr]
      · simp [h2q3nkuScanPost, smRun, Sm.step_set', Sm.step_cset', Cn.b, slEv,
          Function.update_apply, hval, h2, h5, hb0, hl, hm, hr, not_lt.2 hl.le]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKUScanIM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K1 `kunit` (h2q3nku_): the scan procedure's `IMeets`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

def h2q3nkuE0 : SmEnv := ⟨fun _ _ _ => 0, fun _ _ μ => μ, fun _ _ r => r, fun _ _ => 0⟩

theorem h2q3nku_cost_body (s : SlSt) : smCost h2q3nkuE0 h2q3nkuScanBody s ≤ 300 := by
  simp [h2q3nkuScanBody, h2q3nkuC5, smCost, Sm.cost, Cn.cost, Expr.cost]

theorem h2q3nku_cost_pre (s : SlSt) : smCost h2q3nkuE0 h2q3nkuScanPre2 s ≤ 20 := by
  simp [h2q3nkuScanPre2, smCost, Sm.cost, Cn.cost, Expr.cost]

theorem h2q3nku_cost_post (s : SlSt) : smCost h2q3nkuE0 h2q3nkuScanPost s ≤ 40 := by
  simp [h2q3nkuScanPost, smCost, Sm.cost, Cn.cost, Expr.cost]

theorem h2q3nku_zlt' (b j n c : ℕ) (hb : 0 < b) (hj : j < n) :
    b^(j+1) * (c % b^(n-j)) < b * b^n := by
  obtain ⟨t, rfl⟩ : ∃ t, n = j+1+t := ⟨n-j-1, by omega⟩
  have e : j+1+t-j = t+1 := by omega
  rw [e]; exact h2q3nku_zlt b j t c hb

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem h2q3nku_scan_imeets (hB : (B : ℤ) ≤ lim.word) {p : ℕ}
    (hp : P[p]? = some h2q3nkuScanStmt) (n c m M : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hc : c < 5^n) (hM : M < 2^n) (hBn : 5^(n+1)+5 ≤ B) (hn : (n : ℤ) ≤ lim.word) :
    IMeets lim P p d ([c, M, 5^n, 2^n, n, m].map (fun z : ℕ => (z : ℤ))) μ r0 (320*n+100)
      (fun ret μ' r' => ret = ((h2q3nkuScanVal n c m M : ℕ) : ℤ) ∧ μ' = μ ∧ r0 ⊆ r') := by
  have hW5 : 0 < 5^n := by positivity
  have hW2 : 0 < 2^n := by positivity
  have h25 : 2^n ≤ 5^n := Nat.pow_le_pow_left (by norm_num) n
  have h5s : 5^(n+1) = 5*5^n := by ring
  have hit := h2q3nku_scan_iter h2q3nkuE0 n c m M μ r0 hc hM
  have hnn : n < 5^n := Nat.lt_pow_self (by norm_num)
  refine (m3proc3_imeets (d := d) h2q3nkuE0 hB h2q3nkuScanPre2 h2q3nkuScanPost h2q3nkuScanBody 12
    (v 4) n [c, M, 5^n, 2^n, n, m] μ r0 hp ?_ ?_ ?_ ?_ ?_ hn).mono ?_ ?_
  · simp [smOk, Sm.ok, h2q3nkuScanPre2, slRok, slEv, m3init, Sm.step_set', Function.update_apply]
    and_intros <;> omega
  · simp [h2q3nkuScanBody, h2q3nkuC5, Sm.dest]
  · intro j hj
    obtain ⟨-, -, -, -, h4, -⟩ := hit j hj
    simp [slRok, slEv, h4]
  · intro j hj
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h9, h10, h11, h12, hm, hr⟩ := hit j hj.le
    have hjn : j < n := hj
    have k1 : h2q3nkuKept n c M / 5^(n-j) < 5^j := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      calc _ < 5^n := h2q3nku_kept_lt n c M
        _ = 5^j * 5^(n-j) := by rw [← pow_add]; congr 1; omega
    have k5 : 5^(j+1) ≤ 5^n := Nat.pow_le_pow_right (by norm_num) hjn
    have k5' : 5^(j+1) = 5*5^j := by ring
    have t1 := h2q3nku_TBad_le n c M j
    have t2 := h2q3nku_TB_le n M j
    refine h2q3nku_step_ok h2q3nkuE0 _ (5^n) (2^n) h2 h3 hW5 hW2 ?_ ?_ (by omega) (by omega)
      (by omega) (by omega) (by omega)
    · rw [h0]; exact h2q3nku_zlt' 5 j n c (by norm_num) hjn
    · rw [h6]; exact h2q3nku_zlt' 2 j n M (by norm_num) hjn
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h9, h10, h11, h12, hm, hr⟩ := hit n le_rfl
    simp [smOk, Sm.ok, h2q3nkuScanPost, slRok, slEv, Cn.ok]
  · unfold m3cost
    have hb : ∀ j ∈ Finset.range n, ((v 4).cost + smCost h2q3nkuE0 h2q3nkuScanBody
        (smIter h2q3nkuE0 h2q3nkuScanBody 12 (smRun h2q3nkuE0 h2q3nkuScanPre2
          (m3init [c, M, 5^n, 2^n, n, m] μ r0)) j) + 7) ≤ 310 := by
      intro j _
      have := h2q3nku_cost_body (smIter h2q3nkuE0 h2q3nkuScanBody 12 (smRun h2q3nkuE0
        h2q3nkuScanPre2 (m3init [c, M, 5^n, 2^n, n, m] μ r0)) j)
      simp [Expr.cost]; omega
    have h1 := Finset.sum_le_card_nsmul _ _ _ hb
    simp only [Finset.card_range, smul_eq_mul] at h1
    have := h2q3nku_cost_pre (m3init [c, M, 5^n, 2^n, n, m] μ r0)
    have := h2q3nku_cost_post (smIter h2q3nkuE0 h2q3nkuScanBody 12 (smRun h2q3nkuE0
        h2q3nkuScanPre2 (m3init [c, M, 5^n, 2^n, n, m] μ r0)) n)
    simp only [smRun_append, Expr.cost] at *
    omega
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨p0, pm, pr⟩ := h2q3nku_post_run h2q3nkuE0 n c m M μ r0 _ (hit n le_rfl)
    simp only [m3fin] at h1 h2 h3
    exact ⟨by rw [h1, p0], by rw [h2, pm], by rw [← pr]; exact h3⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKUBody` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K1 `kunit` (h2q3nku_): the outer loop body as an `IEnds`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}

/-- The scan procedure's contract at depth `d+1`. -/
def h2q3nkuScanAt (lim : Limits) (P : Program) (d ps n c m : ℕ) : Prop :=
  ∀ M < 2^n, ∀ (μ : ℕ → ℤ) (r : Set ℤ),
    IMeets lim P ps (d+1) ([c, M, 5^n, 2^n, n, m].map (fun z : ℕ => (z : ℤ))) μ r (320*n+100)
      (fun ret μ' r' => ret = ((h2q3nkuScanVal n c m M : ℕ) : ℤ) ∧ μ' = μ ∧ r ⊆ r')

theorem h2q3nku_call_ok (ps n c m E out : ℕ) (μ0 : ℕ → ℤ) (r0 : Set ℤ) (j : ℕ) (hj : j < 2^n)
    (s : SlSt) (hs : h2q3nkuOutInv n c m E out μ0 r0 j s) (hd : d < lim.depth)
    (hscan : h2q3nkuScanAt lim P d ps n c m) (hBn : 5^(n+1)+5 ≤ B) :
    smOk (h2q3nkuEnv ps) lim P d B (h2q3nkuCallA ps) s := by
  obtain ⟨h1, h2, h3, h6, h7, h8, h9, h11, h12, hm, hr, hc⟩ := hs
  simp only [h2q3nkuCallA, smOk, Sm.ok, and_true]
  refine ⟨?_, hd, ?_, fun r2 hr2 => ?_⟩
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  · simp [h2q3nkuEnv]
  · simp only [List.map, slEv, h1, h3, h6, h7, h8, h12, h2q3nkuEnv]
    refine (hscan j hj s.μ r2).mono (by simp) ?_
    rintro ret μ' r' ⟨a, b, c'⟩
    simp only [h2q3nkuEnv, List.getD_cons_succ, List.getD_cons_zero, List.getD, ite_true]
    exact ⟨a, b, hr2.trans c'⟩

theorem h2q3nku_stores_ok (ps n c m E out : ℕ) (μ0 : ℕ → ℤ) (r0 : Set ℤ) (j : ℕ) (hj : j < 2^n)
    (s : SlSt) (hs : h2q3nkuOutInv n c m E out μ0 r0 j s)
    (hsp : out + 2*(1+2^n) ≤ lim.space) (hspB : lim.space ≤ B) (s1 : SlSt)
    (e2 : s1.ρ 2 = out) (e11 : s1.ρ 11 = s.ρ 11) (e9 : s1.ρ 9 = E) (hB5 : 5 ≤ B) :
    smOk (h2q3nkuEnv ps) lim P d B h2q3nkuStores s1 := by
  obtain ⟨h1, h2, h3, h6, h7, h8, h9, h11, h12, hm, hr, hc⟩ := hs
  have hl := h2q3nkuFl_len n c m E j
  have : 2 + 2*j ≤ 2*2^n := by omega
  simp only [h2q3nkuStores, smOk, Sm.ok, Sm.step_st_nku, Sm.step_set', slRok, slEv, e2, e11, e9,
    and_true, Function.update_apply, Nat.reduceEqDiff, reduceIte]
  and_intros <;> first | trivial | omega

theorem h2q3nku_out_body (hB : (B : ℤ) ≤ lim.word) (ps n c m E out : ℕ) (μ0 : ℕ → ℤ)
    (r0 : Set ℤ) (j : ℕ) (hj : j < 2^n) (s : SlSt) (r1 : Set ℤ) (hr1 : s.r ⊆ r1)
    (hs : h2q3nkuOutInv n c m E out μ0 r0 j s) (hd : d < lim.depth)
    (hscan : h2q3nkuScanAt lim P d ps n c m) (hBn : 5^(n+1)+5 ≤ B)
    (hsp : out + 2*(1+2^n) ≤ lim.space) (hspB : lim.space ≤ B) :
    IEnds lim P d (h2q3nkuOutBody ps) s.σ r1 (320*n+200)
      (fun σ' r' => σ' = (h2q3nkuBst ps s).σ ∧ (h2q3nkuBst ps s).r ⊆ r') := by
  have hB5 : 5 ≤ B := by
    have : 5 ≤ 5^(n+1) := by calc 5 = 5^1 := by norm_num
      _ ≤ 5^(n+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨ρ13, hμ1, hr1'⟩ := h2q3nku_call_run ps n c m E out μ0 r0 j s hs
  have hcall : smCost (h2q3nkuEnv ps) (h2q3nkuCallA ps) s = 320*n+108 := by
    have h3 := hs.2.2.1
    simp [smCost, Sm.cost, h2q3nkuEnv, h2q3nkuCallA, Expr.cost, slEv, h3]
    omega
  have hok1 := h2q3nku_call_ok ps n c m E out μ0 r0 j hj s hs hd hscan hBn (B := B)
  have hI1 := smIEnds (h2q3nkuEnv ps) hB (h2q3nkuCallA ps) s r1 hr1 hok1
  unfold h2q3nkuOutBody
  refine IEnds.seq _ hI1 ?_ (by rw [hcall]; omega)
  rintro σ' r' ⟨rfl, hr'⟩
  set s1 := smRun (h2q3nkuEnv ps) (h2q3nkuCallA ps) s with hs1
  have hσ : ∀ x, s1.σ.loc x = (s1.ρ x : ℤ) := fun x => rfl
  obtain ⟨h1, h2, h3, h6, h7, h8, h9, h11, h12, hm, hr, hc⟩ := hs
  have e2 : s1.ρ 2 = out := by rw [ρ13]; simp [Function.update_apply, h2]
  have e11 : s1.ρ 11 = s.ρ 11 := by rw [ρ13]; simp [Function.update_apply]
  have e9 : s1.ρ 9 = E := by rw [ρ13]; simp [Function.update_apply, h9]
  have e6 : s1.ρ 6 = 5^n := by rw [ρ13]; simp [Function.update_apply, h6]
  have e13 : s1.ρ 13 = h2q3nkuScanVal n c m j := by rw [ρ13]; simp [Function.update_apply]
  obtain ⟨hs0, hrd, hh⟩ := Cn.iends_ite (r := r') h2q3nkuCn hB hσ
    (by simp [h2q3nkuCn, Cn.ok, slRok])
  have hs' : h2q3nkuOutInv n c m E out μ0 r0 j s :=
    ⟨h1, h2, h3, h6, h7, h8, h9, h11, h12, hm, hr, hc⟩
  have hok2 := h2q3nku_stores_ok (B := B) (d := d) (lim := lim) (P := P) ps n c m E out μ0 r0 j hj s hs'
    hsp hspB s1 e2 e11 e9 hB5
  refine IEnds.ite hs0 hrd (fun ht => ?_) (fun ht => ?_) (by simp only [Cn.cond_cost]; simp [h2q3nkuCn, Cn.cost, Expr.cost]; omega)
  · have hb := hh.mp ht
    refine ((smIEnds (h2q3nkuEnv ps) hB h2q3nkuStores s1 r' hr' hok2).mono ?_ ?_)
    · simp only [Cn.cond_cost]; simp [smCost, Sm.cost, h2q3nkuCn, Cn.cost, Expr.cost, h2q3nkuStores]; omega
    · rintro σ'' r'' ⟨rfl, hr''⟩
      unfold h2q3nkuBst
      rw [if_pos hb]
      exact ⟨rfl, hr''⟩
  · have hb : h2q3nkuCn.b s1.ρ = false := by
      cases hb : h2q3nkuCn.b s1.ρ
      · rfl
      · exact absurd (hh.mpr hb) ht
    have hb' : h2q3nkuCn.b (smRun (h2q3nkuEnv ps) (h2q3nkuCallA ps) s).ρ = false := hb
    refine IEnds.skip ⟨?_, ?_⟩
    · unfold h2q3nkuBst; rw [if_neg (by simp [hb'])]
    · unfold h2q3nkuBst; rw [if_neg (by simp [hb'])]; exact hr'

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKULoopRun` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K1 `kunit` (h2q3nku_): the outer mask loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem h2q3nku_bst_12 (ps : ℕ) (s : SlSt) : (h2q3nkuBst ps s).ρ 12 = s.ρ 12 := by
  unfold h2q3nkuBst
  split_ifs <;> simp [h2q3nkuCallA, h2q3nkuStores, smRun, Sm.step_call_nku, Sm.step_st_nku,
    Sm.step_set', Function.update_apply]

theorem h2q3nku_out_iter (ps n c m E out : ℕ) (μ0 : ℕ → ℤ) (r0 : Set ℤ) (s0 : SlSt)
    (h0 : h2q3nkuOutInv n c m E out μ0 r0 0 (h2q3nkuIter (h2q3nkuBst ps) 12 s0 0)) :
    ∀ j ≤ 2^n, h2q3nkuOutInv n c m E out μ0 r0 j (h2q3nkuIter (h2q3nkuBst ps) 12 s0 j) := by
  intro j
  induction j with
  | zero => intro _; exact h0
  | succ j ih =>
    intro hj
    exact h2q3nku_out_step ps n c m E out μ0 r0 j _ (ih (by omega))

theorem h2q3nku_out_loop (hB : (B : ℤ) ≤ lim.word) (ps n c m E out : ℕ) (μ0 : ℕ → ℤ)
    (r0 : Set ℤ) (s0 : SlSt) (r1 : Set ℤ) (hr1 : s0.r ⊆ r1)
    (h0 : h2q3nkuOutInv n c m E out μ0 r0 0 (h2q3nkuIter (h2q3nkuBst ps) 12 s0 0))
    (hd : d < lim.depth) (hscan : h2q3nkuScanAt lim P d ps n c m) (hBn : 5^(n+1)+5 ≤ B)
    (hsp : out + 2*(1+2^n) ≤ lim.space) (hspB : lim.space ≤ B) (hW2 : 2^n ≤ B)
    (hn2 : ((2^n : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 12 (v 7) (h2q3nkuOutBody ps)) s0.σ r1
      ((∑ j ∈ Finset.range (2^n), ((v 7).cost + (320*n+200) + 7)) + (v 7).cost + 5)
      (fun σ' r' => σ' = (h2q3nkuIter (h2q3nkuBst ps) 12 s0 (2^n)).σ ∧
        (h2q3nkuIter (h2q3nkuBst ps) 12 s0 (2^n)).r ⊆ r') := by
  have hit := h2q3nku_out_iter ps n c m E out μ0 r0 s0 h0
  refine h2q3nkuFor_iends hB 12 (v 7) (2^n) _ (h2q3nkuBst ps) (fun _ => 320*n+200) s0 r1 hr1
    (h2q3nku_bst_12 ps) ?_ ?_ hn2
  · intro j hj
    obtain ⟨-, -, -, -, h7, -⟩ := hit j hj
    simp [slRok, slEv, h7]
  · intro j hj r2 hr2
    have hs := hit j hj.le
    refine h2q3nku_out_body hB ps n c m E out μ0 r0 j hj _ r2 hr2 hs hd hscan hBn hsp hspB

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKUProg` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K1 `kunit` (h2q3nku_): the main procedure

Frame `[u, c, out]`. Registers: `0 u/ret`, `1 c`, `2 out`, `3 n`, `4 L`, `5 j`, `6 W5`, `7 W2`, `8 m`,
`9 E`, `10 pw`, `11 cnt`, `12 M`, `13 res`, `14, 15` scratch, `16 d`, `17 i`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

def h2q3nkuP1 : List Sm :=
  [.ld 3 (v 0), .ld 4 (v 0 +' k 2), .ld 5 (v 0 +' k 3), .set 6 (k 1), .set 7 (k 1), .set 8 (k 0),
    .set 9 (k 0), .set 10 (k 1)]

def h2q3nkuP2 : List Sm := [.set 6 (v 6 *' k 5), .set 7 (v 7 *' k 2)]

def h2q3nkuP3 : List Sm :=
  [.ld 14 (((v 0 +' k 12) +' v 4) +' v 16), .set 8 (v 8 +' v 14), .ld 15 ((v 0 +' k 11) +' v 16),
    .cset (.lt (v 16) (v 5)) 9 (v 9 +' (v 15 *' v 10)), .set 10 (v 10 *' (v 3 +' k 1))]

def h2q3nkuP4 : List Sm := [.stm1 (v 2) (k 0), .st (v 2 +' k 1) (k 0), .set 11 (k 1)]

def h2q3nkuP6 : List Sm := [.set 0 (v 11)]

def h2q3nkuMain (ps : ℕ) : Stmt :=
  smStmt h2q3nkuP1 ;;
  (Stmt.for 17 (v 3) (smStmt h2q3nkuP2) ;;
  (Stmt.for 16 (v 4 +' k 1) (smStmt h2q3nkuP3) ;;
  (smStmt h2q3nkuP4 ;;
  (Stmt.for 12 (v 7) (h2q3nkuOutBody ps) ;; smStmt h2q3nkuP6))))

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKUFor` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K1 `kunit` (h2q3nku_): a generic invariant-driven `Sm` counting loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ} (E : SmEnv)

theorem h2q3nku_for_inv (hB : (B : ℤ) ≤ lim.word) (i : ℕ) (hi : Expr) (n : ℕ) (body : List Sm)
    (s0 : SlSt) (r0 : Set ℤ) (hr0 : s0.r ⊆ r0) (hbody : ∀ a ∈ body, a.dest ≠ some i)
    (Inv : ℕ → SlSt → Prop) (C : ℕ)
    (hbase : Inv 0 (smIter E body i s0 0))
    (hstep : ∀ j < n, ∀ s, Inv j s → Inv (j+1)
      { smRun E body s with ρ := Function.update (smRun E body s).ρ i (j+1) })
    (hok : ∀ j < n, ∀ s, Inv j s → smOk E lim P d B body s)
    (hcost : ∀ s, smCost E body s ≤ C)
    (hhi : ∀ j ≤ n, ∀ s, Inv j s → slRok s.ρ B hi ∧ slEv s.ρ hi = n)
    (hn : (n : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for i hi (smStmt body)) s0.σ r0 (n*(hi.cost+C+7)+hi.cost+5)
      (fun σ' r' => ∃ s', Inv n s' ∧ σ' = s'.σ ∧ s'.r ⊆ r') := by
  have hit : ∀ j ≤ n, Inv j (smIter E body i s0 j) := by
    intro j
    induction j with
    | zero => intro _; exact hbase
    | succ j ih => intro hj; exact hstep j (by omega) _ (ih (by omega))
  have := smFor_iends E hB i hi n body s0 r0 hr0 hbody (fun j hj => hhi j hj _ (hit j hj))
    (fun j hj => hok j hj _ (hit j hj.le)) hn
  refine this.mono ?_ ?_
  · have hb : ∀ j ∈ Finset.range n, hi.cost + smCost E body (smIter E body i s0 j) + 7 ≤
        hi.cost + C + 7 := fun j _ => by have := hcost (smIter E body i s0 j); omega
    have := Finset.sum_le_card_nsmul _ _ _ hb
    simp only [Finset.card_range, smul_eq_mul] at this
    omega
  · rintro σ' r' ⟨rfl, hr'⟩
    exact ⟨_, hit n le_rfl, rfl, hr'⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKUPre1` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K1 `kunit` (h2q3nku_): the prelude, part 1 (context loads, the powers)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

/-- The unit context words as the prelude reads them. -/
structure KCtx (μ : ℕ → ℤ) (r : Set ℤ) (u n L j space : ℕ) (ρf wf : ℕ → ℕ) : Prop where
  n_ : μ u = n
  L_ : μ (u+2) = L
  j_ : μ (u+3) = j
  rho : ∀ d ≤ L, μ (u+11+d) = ρf d
  w : ∀ d ≤ L, μ (u+12+L+d) = wf d
  live : ∀ z < 11+3*(L+1), ((u+z : ℕ) : ℤ) ∈ r
  sp : u+11+3*(L+1) ≤ space

section

variable {lim : Limits} {P : Program} {d B : ℕ} (E : SmEnv)

theorem h2q3nku_p1_ok (s : SlSt) (u n L j space : ℕ) (ρf wf : ℕ → ℕ)
    (hc : KCtx s.μ s.r u n L j space ρf wf) (h0 : s.ρ 0 = u) (hsp : space ≤ lim.space)
    (hspB : lim.space ≤ B) (hB : 5 ≤ B) : smOk E lim P d B h2q3nkuP1 s := by
  obtain ⟨cn, cL, cj, -, -, cl, csp⟩ := hc
  have l0 := cl 0 (by omega); have l2 := cl 2 (by omega); have l3 := cl 3 (by omega)
  simp only [h2q3nkuP1, smOk, Sm.ok, Sm.step_ld', Sm.step_set', slRok, slEv, h0,
    Function.update_apply, Nat.reduceEqDiff, reduceIte, and_true, add_zero] at l0 l2 l3 ⊢
  refine ⟨⟨trivial, by omega, l0, by omega⟩, ⟨⟨trivial, by omega, by omega⟩, by omega, l2, by omega⟩,
    ⟨⟨trivial, by omega, by omega⟩, by omega, l3, by omega⟩, ?_⟩
  and_intros <;> first | trivial | omega

theorem h2q3nku_p1_run (s : SlSt) (u c out n L j space : ℕ) (ρf wf : ℕ → ℕ)
    (hc : KCtx s.μ s.r u n L j space ρf wf) (h0 : s.ρ 0 = u) :
    let t := smRun E h2q3nkuP1 s
    t.ρ 0 = u ∧ t.ρ 3 = n ∧ t.ρ 4 = L ∧ t.ρ 5 = j ∧ t.ρ 6 = 1 ∧ t.ρ 7 = 1 ∧ t.ρ 8 = 0 ∧
      t.ρ 9 = 0 ∧ t.ρ 10 = 1 ∧ (∀ x, 3 ≠ x → 4 ≠ x → 5 ≠ x → x ≠ 6 → x ≠ 7 → x ≠ 8 → x ≠ 9 →
        x ≠ 10 → t.ρ x = s.ρ x) ∧ t.μ = s.μ ∧ t.r = s.r := by
  obtain ⟨cn, cL, cj, -, -, cl, csp⟩ := hc
  simp only [h2q3nkuP1, smRun, Sm.step_ld', Sm.step_set', slEv, h0, cn, cL, cj,
    Function.update_apply, Nat.reduceEqDiff, reduceIte, Int.toNat_natCast]
  and_intros <;> try simp
  intro x h3 h4 h5 h6 h7 h8 h9 h10
  simp [Ne.symm h3, Ne.symm h4, Ne.symm h5, h6, h7, h8, h9, h10]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKUPre2` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K1 `kunit` (h2q3nku_): the prelude, part 2 (`5^n`, `2^n`)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ} (E : SmEnv)

def h2q3nkuInv2 (s : SlSt) (j : ℕ) (t : SlSt) : Prop :=
  t.ρ 6 = 5^j ∧ t.ρ 7 = 2^j ∧ (∀ x, x ≠ 6 → x ≠ 7 → x ≠ 17 → t.ρ x = s.ρ x) ∧ t.ρ 17 = j ∧
    t.μ = s.μ ∧ t.r = s.r

theorem h2q3nku_p2_loop (hB : (B : ℤ) ≤ lim.word) (s : SlSt) (n : ℕ) (h3 : s.ρ 3 = n)
    (h6 : s.ρ 6 = 1) (h7 : s.ρ 7 = 1) (hBn : 5^(n+1)+5 ≤ B) (hn : (n : ℤ) ≤ lim.word)
    (r0 : Set ℤ) (hr0 : s.r ⊆ r0) :
    IEnds lim P d (Stmt.for 17 (v 3) (smStmt h2q3nkuP2)) s.σ r0 (n*((v 3).cost+30+7)+(v 3).cost+5)
      (fun σ' r' => ∃ t, h2q3nkuInv2 s n t ∧ σ' = t.σ ∧ t.r ⊆ r') := by
  have hdest : ∀ a ∈ h2q3nkuP2, a.dest ≠ some 17 := by simp [h2q3nkuP2, Sm.dest]
  refine h2q3nku_for_inv h2q3nkuE0 hB 17 (v 3) n h2q3nkuP2 s r0 hr0 hdest (h2q3nkuInv2 s) 30 ?_ ?_ ?_ ?_ ?_ hn
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [smIter, Function.update_apply, h6, h7]
    intro x _ _ h; simp [h]
  · intro j hj t ⟨a, b, c, e, f, g⟩
    simp only [h2q3nkuInv2, h2q3nkuP2, smRun, Sm.step_set', slEv, Function.update_apply,
      Nat.reduceEqDiff, reduceIte, a, b]
    refine ⟨by simp [pow_succ], by simp [pow_succ], fun x h6 h7 h17 => ?_, by simp, f, g⟩
    simp [h6, h7, h17, c x h6 h7 h17]
  · intro j hj t ⟨a, b, c, e, f, g⟩
    have : 5^(j+1) ≤ 5^n := Nat.pow_le_pow_right (by norm_num) hj
    have h5 : 5^(j+1) = 5*5^j := by ring
    have h55 : 5^n ≤ 5^(n+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h5B : 5 ≤ B := by
      have := Nat.pow_le_pow_right (show 0 < 5 by norm_num) (show 1 ≤ n+1 by omega); simp at this; omega
    have : 2^j ≤ 5^j := Nat.pow_le_pow_left (by norm_num) j
    simp only [h2q3nkuP2, smOk, Sm.ok, Sm.step_set', slRok, slEv, a, b, Function.update_apply,
      Nat.reduceEqDiff, reduceIte, and_true]
    refine ⟨⟨trivial, by omega, by omega⟩, trivial, by omega, by omega⟩
  · intro t; simp [h2q3nkuP2, smCost, Sm.cost, Expr.cost]
  · intro j hj t ⟨a, b, c, e, f, g⟩
    simp [slRok, slEv, c 3 (by omega) (by omega) (by omega), h3]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKUPre3` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K1 `kunit` (h2q3nku_): the prelude, part 3 (`Σ w` and the erased-word code)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}

def h2q3nkuInv3 (s : SlSt) (n j0 : ℕ) (ρf wf : ℕ → ℕ) (jj : ℕ) (t : SlSt) : Prop :=
  t.ρ 8 = ∑ e ∈ Finset.range jj, wf e ∧
  t.ρ 9 = ∑ e ∈ Finset.range jj, (if e < j0 then ρf e else 0) * (n+1)^e ∧
  t.ρ 10 = (n+1)^jj ∧ t.ρ 9 + 1 ≤ (n+1)^jj ∧ t.ρ 16 = jj ∧
  (∀ x, x ≠ 8 → x ≠ 9 → x ≠ 10 → x ≠ 14 → x ≠ 15 → x ≠ 16 → t.ρ x = s.ρ x) ∧
  t.μ = s.μ ∧ t.r = s.r

theorem h2q3nku_wsum_le (n L : ℕ) (wf : ℕ → ℕ) (hw : ∀ e ≤ L, wf e ≤ n) (jj : ℕ) (hj : jj ≤ L+1) :
    ∑ e ∈ Finset.range jj, wf e ≤ n*(L+1) := by
  calc _ ≤ ∑ e ∈ Finset.range jj, n := Finset.sum_le_sum fun e he => hw e (by
          have := Finset.mem_range.mp he; omega)
    _ = jj*n := by simp
    _ ≤ n*(L+1) := by nlinarith

theorem h2q3nku_p3_step (s t : SlSt) (u n L j0 space : ℕ) (ρf wf : ℕ → ℕ)
    (hc : KCtx s.μ s.r u n L j0 space ρf wf) (hρ : ∀ e ≤ L, ρf e ≤ n) (hw : ∀ e ≤ L, wf e ≤ n)
    (h0 : s.ρ 0 = u) (h3 : s.ρ 3 = n) (h4 : s.ρ 4 = L) (h5 : s.ρ 5 = j0)
    (jj : ℕ) (hjj : jj ≤ L) (ht : h2q3nkuInv3 s n j0 ρf wf jj t) :
    h2q3nkuInv3 s n j0 ρf wf (jj+1)
      { smRun h2q3nkuE0 h2q3nkuP3 t with ρ := Function.update (smRun h2q3nkuE0 h2q3nkuP3 t).ρ 16 (jj+1) } := by
  obtain ⟨a8, a9, a10, a9', a16, ao, am, ar⟩ := ht
  have t0 : t.ρ 0 = u := by rw [ao 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h0]
  have t3 : t.ρ 3 = n := by rw [ao 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h3]
  have t4 : t.ρ 4 = L := by rw [ao 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h4]
  have t5 : t.ρ 5 = j0 := by rw [ao 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h5]
  have e1 : u+12+L+jj = u+12+L+jj := rfl
  have mw := hc.w jj hjj
  have mr := hc.rho jj hjj
  have mr' := hc.rho jj hjj
  have e12 : u+11+jj = u+11+jj := rfl
  simp only [h2q3nkuP3, smRun, Sm.step_ld', Sm.step_set', Sm.step_cset', Cn.b, slEv, t0, t3, t4, t5,
    a16, a10, a8, am, ← ar, Function.update_apply, Nat.reduceEqDiff, reduceIte, mw, mr, Int.toNat_natCast,
    show u+12+L+jj = ((u+12)+L)+jj from rfl, show u+11+jj = ((u+11)+jj) from rfl]
  have hr' := hρ jj hjj
  unfold h2q3nkuInv3
  simp only [Function.update_apply, Nat.reduceEqDiff, reduceIte, Finset.sum_range_succ, a8, a9, a10,
    ← ar, ← am, true_and]
  have hp : (n+1)^(jj+1) = (n+1)^jj * (n+1) := pow_succ _ _
  refine ⟨?_, hp.symm, ?_, ?_⟩
  · by_cases hlt : jj < j0 <;> simp [hlt]
  · by_cases hlt : jj < j0
    · simp only [hlt, decide_true, ite_true]; rw [a9] at a9'; nlinarith
    · simp only [hlt, decide_false]; rw [← a9, hp]
      exact a9'.trans (Nat.le_mul_of_pos_right _ (by omega))
  · constructor
    · intro x h8 h9 h10 h14 h15 h16
      simp [h8, h9, h10, h14, h15, h16, ao x h8 h9 h10 h14 h15 h16]
    · first | rfl | exact ar | trivial

theorem h2q3nku_p3_ok (s t : SlSt) (u n L j0 space : ℕ) (ρf wf : ℕ → ℕ)
    (hc : KCtx s.μ s.r u n L j0 space ρf wf) (hρ : ∀ e ≤ L, ρf e ≤ n) (hw : ∀ e ≤ L, wf e ≤ n)
    (h0 : s.ρ 0 = u) (h3 : s.ρ 3 = n) (h4 : s.ρ 4 = L) (h5 : s.ρ 5 = j0)
    (jj : ℕ) (hjj : jj ≤ L) (ht : h2q3nkuInv3 s n j0 ρf wf jj t)
    (hsp : space ≤ lim.space) (hspB : lim.space ≤ B) (hmB : n*(L+1) ≤ B)
    (hEB : (n+1)^(L+1) ≤ B) :
    smOk h2q3nkuE0 lim P d B h2q3nkuP3 t := by
  obtain ⟨a8, a9, a10, a9', a16, ao, am, ar⟩ := ht
  have t0 : t.ρ 0 = u := by rw [ao 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h0]
  have t3 : t.ρ 3 = n := by rw [ao 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h3]
  have t4 : t.ρ 4 = L := by rw [ao 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h4]
  have t5 : t.ρ 5 = j0 := by rw [ao 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h5]
  have mw := hc.w jj hjj
  have mr := hc.rho jj hjj
  have lw := hc.live (12+L+jj) (by omega)
  have lr := hc.live (11+jj) (by omega)
  have cs := hc.sp
  have hwj := hw jj hjj
  have hrj := hρ jj hjj
  have hsum := h2q3nku_wsum_le n L wf hw (jj+1) (by omega)
  have hpw : (n+1)^jj ≤ (n+1)^L := Nat.pow_le_pow_right (by omega) hjj
  have hpw1 : (n+1)^(jj+1) ≤ (n+1)^(L+1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpp : (n+1)^(jj+1) = (n+1)^jj * (n+1) := pow_succ _ _

  simp only [h2q3nkuP3, smOk, Sm.ok, Sm.step_ld', Sm.step_set', Sm.step_cset', Cn.ok, Cn.b, slRok, slEv,
    t0, t3, t4, t5, a16, a10, a8, am, ar, Function.update_apply, Nat.reduceEqDiff, reduceIte,
    mw, mr, Int.toNat_natCast, add_assoc, and_true]
  have mw' : s.μ (u+(12+(L+jj))) = (wf jj : ℤ) := by rw [← mw]; congr 1; omega
  have mr' : s.μ (u+(11+jj)) = (ρf jj : ℤ) := by rw [← mr]; congr 1; omega
  have lw' : (((u+(12+(L+jj)) : ℕ)) : ℤ) ∈ s.r := by simpa [add_assoc] using lw
  have lr' : (((u+(11+jj)) : ℕ) : ℤ) ∈ s.r := by simpa [add_assoc] using lr
  simp only [mw', mr', Int.toNat_natCast]
  have hnp : (n+1)^jj * (n+1) = (n+1)^(jj+1) := hpp.symm
  rw [Finset.sum_range_succ] at hsum
  have hn1 : n+1 ≤ B := le_trans (Nat.le_self_pow (by omega) _) hEB
  have hmul : ρf jj * (n+1)^jj ≤ n * (n+1)^jj := Nat.mul_le_mul_right _ hrj
  have hnp2 : n * (n+1)^jj + (n+1)^jj = (n+1)^(jj+1) := by rw [hpp]; ring
  and_intros <;> first | trivial | omega | exact lw' | exact lr' | (intro _; and_intros <;> first | trivial | omega)

theorem h2q3nku_p3_loop (hB : (B : ℤ) ≤ lim.word) (s : SlSt) (u n L j0 space : ℕ)
    (ρf wf : ℕ → ℕ) (hc : KCtx s.μ s.r u n L j0 space ρf wf) (hρ : ∀ e ≤ L, ρf e ≤ n)
    (hw : ∀ e ≤ L, wf e ≤ n) (h0 : s.ρ 0 = u) (h3 : s.ρ 3 = n) (h4 : s.ρ 4 = L) (h5 : s.ρ 5 = j0)
    (h8 : s.ρ 8 = 0) (h9 : s.ρ 9 = 0) (h10 : s.ρ 10 = 1)
    (hsp : space ≤ lim.space) (hspB : lim.space ≤ B) (hmB : n*(L+1) ≤ B)
    (hEB : (n+1)^(L+1) ≤ B) (hn : ((L+1 : ℕ) : ℤ) ≤ lim.word) (r0 : Set ℤ) (hr0 : s.r ⊆ r0) :
    IEnds lim P d (Stmt.for 16 (v 4 +' k 1) (smStmt h2q3nkuP3)) s.σ r0
      ((L+1)*((v 4 +' k 1).cost+80+7)+(v 4 +' k 1).cost+5)
      (fun σ' r' => ∃ t, h2q3nkuInv3 s n j0 ρf wf (L+1) t ∧ σ' = t.σ ∧ t.r ⊆ r') := by
  have hdest : ∀ a ∈ h2q3nkuP3, a.dest ≠ some 16 := by simp [h2q3nkuP3, Sm.dest]
  have cs := hc.sp
  refine h2q3nku_for_inv h2q3nkuE0 hB 16 (v 4 +' k 1) (L+1) h2q3nkuP3 s r0 hr0 hdest
    (h2q3nkuInv3 s n j0 ρf wf) 80 ?_ ?_ ?_ ?_ ?_ hn
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [smIter, Function.update_apply, h8, h9, h10]
    intro x _ _ _ _ _ h; simp [h]
  · intro j hj t ht
    exact h2q3nku_p3_step s t u n L j0 space ρf wf hc hρ hw h0 h3 h4 h5 j (by omega) ht
  · intro j hj t ht
    exact h2q3nku_p3_ok (lim := lim) (P := P) (d := d) (B := B) s t u n L j0 space ρf wf hc hρ hw
      h0 h3 h4 h5 j (by omega) ht hsp hspB hmB hEB
  · intro t; simp [h2q3nkuP3, smCost, Sm.cost, Cn.cost, Expr.cost]
  · intro j hj t ht
    obtain ⟨-, -, -, -, -, ao, -⟩ := ht
    have t4 : t.ρ 4 = L := by rw [ao 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h4]
    simp [slRok, slEv, t4]
    omega

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKUPre4` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K1 `kunit` (h2q3nku_): the prelude, part 4 (the first option) and sequencing
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem h2q3nku_seq {σ : State} {r : Set ℤ} {T1 T2 : ℕ} {s1 s2 : Stmt}
    {Q1 Q : State → Set ℤ → Prop} (h1 : IEnds lim P d s1 σ r T1 Q1)
    (h2 : ∀ σ' r', Q1 σ' r' → IEnds lim P d s2 σ' r' T2 Q) :
    IEnds lim P d (s1 ;; s2) σ r (T1+T2) Q :=
  IEnds.seq T1 h1 (fun σ' r' q => by simpa using h2 σ' r' q) (Nat.le_add_right _ _)

theorem h2q3nku_p4_run (s : SlSt) (out : ℕ) (h2 : s.ρ 2 = out) :
    (smRun h2q3nkuE0 h2q3nkuP4 s).ρ 11 = 1 ∧ (∀ x, x ≠ 11 → (smRun h2q3nkuE0 h2q3nkuP4 s).ρ x = s.ρ x) ∧
    (smRun h2q3nkuE0 h2q3nkuP4 s).μ =
      Function.update (Function.update s.μ out (-1)) (out+1) 0 ∧
    (smRun h2q3nkuE0 h2q3nkuP4 s).r = insert ((out+1 : ℕ) : ℤ) (insert (out : ℤ) s.r) := by
  simp [h2q3nkuP4, smRun, Sm.step_set', Sm.step_st_nku, Sm.step, slEv, h2,
    Function.update_apply]
  intro x h1 h2; exact absurd h2 h1

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKUMain` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K1 `kunit` (h2q3nku_): the main chain as an `IEnds`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

theorem h2q3nku_tb (X n L : ℕ) (hX : 1 ≤ X) :
    100 + (n*(1+30+7)+1+5 + ((L+1)*(1+1+1+80+7)+(1+1+1)+5 + (40 + (X*(1+(320*n+200)+7)+1+5+20)))) ≤
      1000*((X+1)*(n+1)*(L+2)+400) := by
  have h1 : X*n ≤ (X+1)*(n+1)*(L+2) := by nlinarith [Nat.zero_le (L), Nat.zero_le (X*n*L), Nat.zero_le X, Nat.zero_le n]
  have h2 : X ≤ (X+1)*(n+1)*(L+2) := by nlinarith [Nat.zero_le (L), Nat.zero_le (X*n*L), Nat.zero_le X, Nat.zero_le n, Nat.zero_le (X*n), Nat.zero_le (n*L), Nat.zero_le (X*L)]
  have h3 : n ≤ (X+1)*(n+1)*(L+2) := by nlinarith [Nat.zero_le (L), Nat.zero_le (X*n*L), Nat.zero_le X, Nat.zero_le n, Nat.zero_le (X*n), Nat.zero_le (n*L), Nat.zero_le (X*L)]
  have h4 : L ≤ (X+1)*(n+1)*(L+2) := by nlinarith [Nat.zero_le (L), Nat.zero_le (X*n*L), Nat.zero_le X, Nat.zero_le n, Nat.zero_le (X*n), Nat.zero_le (n*L), Nat.zero_le (X*L)]
  nlinarith

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem h2q3nku_main_ends (hB : (B : ℤ) ≤ lim.word) (ps u c out n L j0 space m E : ℕ)
    (ρf wf : ℕ → ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (hc : KCtx μ r0 u n L j0 space ρf wf)
    (hρ : ∀ e ≤ L, ρf e ≤ n) (hw : ∀ e ≤ L, wf e ≤ n)
    (hm : m = ∑ e ∈ Finset.range (L+1), wf e)
    (hE : E = ∑ e ∈ Finset.range (L+1), (if e < j0 then ρf e else 0) * (n+1)^e)
    (hcode : c < 5^n) (hd : d < lim.depth) (hscan : h2q3nkuScanAt lim P d ps n c m)
    (hBn : 5^(n+1)+5 ≤ B) (hmB : n*(L+1) ≤ B) (hEB : (n+1)^(L+1) ≤ B)
    (hsp : space ≤ lim.space) (hspB : lim.space ≤ B) (hsp2 : out + 2*(1+2^n) ≤ lim.space)
    (hW2 : 2^n ≤ B) (hn : (n : ℤ) ≤ lim.word) (hL : ((L+1 : ℕ) : ℤ) ≤ lim.word)
    (hn2 : ((2^n : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (h2q3nkuMain ps) ⟨frame ([u, c, out].map (fun z : ℕ => (z : ℤ))), μ⟩ r0
      (1000*((2^n+1)*(n+1)*(L+2)+400))
      (fun σ' r' => σ'.loc 0 = (((h2q3nkuList n c m E).length : ℕ) : ℤ) ∧
        σ'.mem = h2q3nkuMem μ out (h2q3nkuFl n c m E (2^n)) ∧ r0 ⊆ r' ∧
        ∀ z < (h2q3nkuFl n c m E (2^n)).length, ((out+z : ℕ) : ℤ) ∈ r') := by
  have cs := hc.sp
  have hB5 : 5 ≤ B := by
    have := Nat.pow_le_pow_right (show 0 < 5 by norm_num) (show 1 ≤ n+1 by omega); simp at this; omega
  set s0 : SlSt := m3init [u, c, out] μ r0 with hs0
  have hσ0 : s0.σ = ⟨frame ([u, c, out].map (fun z : ℕ => (z : ℤ))), μ⟩ := m3init_σ _ _ _
  have s0ρ : ∀ x, s0.ρ x = [u, c, out].getD x 0 := fun x => rfl
  have hc0 : KCtx s0.μ s0.r u n L j0 space ρf wf := hc
  rw [← hσ0]
  unfold h2q3nkuMain
  suffices h : IEnds lim P d _ s0.σ r0
      (100 + ((n*((v 3).cost+30+7)+(v 3).cost+5) + (((L+1)*((v 4 +' k 1).cost+80+7)+(v 4 +' k 1).cost+5) +
        (40 + (((∑ j ∈ Finset.range (2^n), ((v 7).cost + (320*n+200) + 7)) + (v 7).cost + 5) + 20)))))
      (fun σ' r' => σ'.loc 0 = (((h2q3nkuList n c m E).length : ℕ) : ℤ) ∧
        σ'.mem = h2q3nkuMem μ out (h2q3nkuFl n c m E (2^n)) ∧ r0 ⊆ r' ∧
        ∀ z < (h2q3nkuFl n c m E (2^n)).length, ((out+z : ℕ) : ℤ) ∈ r') from
    h.mono (by
      simp only [Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]
      exact h2q3nku_tb (2^n) n L Nat.one_le_two_pow) (fun _ _ h => h)
  -- stage 1
  refine h2q3nku_seq (T1 := 100) ((smIEnds h2q3nkuE0 hB h2q3nkuP1 s0 r0 (Set.Subset.refl _)
    (h2q3nku_p1_ok h2q3nkuE0 s0 u n L j0 space ρf wf hc0 (by simp [s0ρ]) hsp hspB hB5)).mono
    (by simp [smCost, h2q3nkuP1, Sm.cost, Expr.cost]) (fun σ r h => h)) ?_
  rintro σ1 r1 ⟨rfl, hr1⟩
  obtain ⟨q0, q3, q4, q5, q6, q7, q8, q9, q10, qo, qm, qr⟩ :=
    h2q3nku_p1_run h2q3nkuE0 s0 u c out n L j0 space ρf wf hc0 (by simp [s0ρ])
  set s1 := smRun h2q3nkuE0 h2q3nkuP1 s0 with hs1
  -- stage 2
  refine h2q3nku_seq (h2q3nku_p2_loop hB s1 n q3 q6 q7 hBn hn r1 hr1) ?_
  rintro σ2 r2 ⟨t2, ⟨i6, i7, io, i17, im, ir⟩, rfl, hr2⟩
  have hc2 : KCtx t2.μ t2.r u n L j0 space ρf wf := by rw [im, ir, qm, qr]; exact hc0
  have u0 : t2.ρ 0 = u := by rw [io 0 (by omega) (by omega) (by omega), q0]
  have u3 : t2.ρ 3 = n := by rw [io 3 (by omega) (by omega) (by omega), q3]
  have u4 : t2.ρ 4 = L := by rw [io 4 (by omega) (by omega) (by omega), q4]
  have u5 : t2.ρ 5 = j0 := by rw [io 5 (by omega) (by omega) (by omega), q5]
  have u8 : t2.ρ 8 = 0 := by rw [io 8 (by omega) (by omega) (by omega), q8]
  have u9 : t2.ρ 9 = 0 := by rw [io 9 (by omega) (by omega) (by omega), q9]
  have u10 : t2.ρ 10 = 1 := by rw [io 10 (by omega) (by omega) (by omega), q10]
  have u1 : t2.ρ 1 = c := by
    rw [io 1 (by omega) (by omega) (by omega), qo 1 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)]; simp [s0ρ]
  have u2 : t2.ρ 2 = out := by
    rw [io 2 (by omega) (by omega) (by omega), qo 2 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)]; simp [s0ρ]
  -- stage 3
  refine h2q3nku_seq (h2q3nku_p3_loop hB t2 u n L j0 space ρf wf hc2 hρ hw u0 u3 u4 u5 u8 u9 u10
    hsp hspB hmB hEB hL r2 hr2) ?_
  rintro σ3 r3 ⟨t3, ⟨j8, j9, j10, j9', j16, jo, jm, jr⟩, rfl, hr3⟩
  have v1 : t3.ρ 1 = c := by rw [jo 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), u1]
  have v2 : t3.ρ 2 = out := by rw [jo 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), u2]
  have v3 : t3.ρ 3 = n := by rw [jo 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), u3]
  have v6 : t3.ρ 6 = 5^n := by rw [jo 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), i6]
  have v7 : t3.ρ 7 = 2^n := by rw [jo 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), i7]
  -- stage 4
  have hsp1 : out + 1 < lim.space := by have : 1 ≤ 2^n := Nat.one_le_two_pow; omega
  have hok4 : smOk h2q3nkuE0 lim P d B h2q3nkuP4 t3 := by
    simp only [h2q3nkuP4, smOk, Sm.ok, Sm.step, slRok, slEv, v2]
    and_intros <;> first | trivial | omega
  refine h2q3nku_seq (T1 := 40) ((smIEnds h2q3nkuE0 hB h2q3nkuP4 t3 r3 hr3 hok4).mono
    (by simp [smCost, h2q3nkuP4, Sm.cost, Expr.cost]) (fun σ r h => h)) ?_
  rintro σ4 r4 ⟨rfl, hr4⟩
  obtain ⟨p11, po, pm, pr⟩ := h2q3nku_p4_run t3 out v2
  set s4 := smRun h2q3nkuE0 h2q3nkuP4 t3 with hs4
  have t3μ : t3.μ = μ := by rw [jm, im, qm]; rfl
  have t3r : t3.r = r0 := by rw [jr, ir, qr]; rfl
  have hinit : h2q3nkuOutInv n c m E out μ r0 0 (h2q3nkuIter (h2q3nkuBst ps) 12 s4 0) := by
    simp only [h2q3nkuOutInv, h2q3nkuIter, h2q3nkuFl_zero, Function.update_apply, Nat.reduceEqDiff,
      reduceIte]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [po 1 (by omega), v1]
    · rw [po 2 (by omega), v2]
    · rw [po 3 (by omega), v3]
    · rw [po 6 (by omega), v6]
    · rw [po 7 (by omega), v7]
    · rw [po 8 (by omega), j8, hm]
    · rw [po 9 (by omega), j9, hE]
    · rw [p11]; rfl
    · trivial
    · rw [pm, t3μ]
      funext z
      simp only [h2q3nkuMem, Function.update_apply, List.length_cons, List.length_nil]
      by_cases h1 : z = out + 1
      · subst h1; simp
      · by_cases h2 : z = out
        · subst h2; simp
        · rw [if_neg h1, if_neg h2, if_neg (by omega)]
    · rw [pr, t3r]
      refine ⟨fun a ha => by simp [ha], fun z hz => ?_⟩
      simp only [List.length_cons, List.length_nil] at hz
      rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl <;> simp
  -- stage 5
  have hfin := h2q3nku_out_iter ps n c m E out μ r0 s4 hinit (2^n) le_rfl
  refine h2q3nku_seq (h2q3nku_out_loop hB ps n c m E out μ r0 s4 r4 hr4 hinit hd hscan hBn hsp2 hspB
    hW2 hn2) ?_
  rintro σ5 r5 ⟨rfl, hr5⟩
  set sf := h2q3nkuIter (h2q3nkuBst ps) 12 s4 (2^n) with hsf
  obtain ⟨f1, f2, f3, f6, f7, f8, f9, f11, f12, fm, fr, fl⟩ := hfin
  -- stage 6
  refine (smIEnds h2q3nkuE0 hB h2q3nkuP6 sf r5 hr5 (by simp [h2q3nkuP6, smOk, Sm.ok, slRok])).mono
    (by simp [smCost, h2q3nkuP6, Sm.cost, Expr.cost]) ?_
  rintro σ' r' ⟨rfl, hr'⟩
  have hl2 := h2q3nkuFl_len2 n c m E
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [h2q3nkuP6, smRun, Sm.step_set', slEv, SlSt.σ]
    omega
  · simpa [h2q3nkuP6, smRun, Sm.step_set', SlSt.σ] using fm
  · exact fr.trans hr'
  · intro z hz; exact hr' (by simpa [h2q3nkuP6, smRun, Sm.step_set'] using fl z hz)

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKUCtx` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K1 `kunit` (h2q3nku_): the unit context as `KCtx`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

theorem h2q3nku_ctx_get (U : UnitSpec) (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (catJ catL K tK tR : ℕ)
    (μ : ℕ → ℤ) (u : ℕ) (h : Seg μ u (h2Q3SCtxWords U A ρ catJ catL K tK tR)) :
    μ u = U.n ∧ μ (u+2) = U.L ∧ μ (u+3) = A.j ∧ (∀ d : Fin (U.L+1), μ (u+11+d.val) = ρ d) ∧
      (∀ d : Fin (U.L+1), μ (u+12+U.L+d.val) = A.w d) := by
  have hlen : (h2Q3SCtxWords U A ρ catJ catL K tK tR).length = 11 + 3*(U.L+1) := by
    simp [h2Q3SCtxWords]; ring
  refine ⟨?_, ?_, ?_, fun d => ?_, fun d => ?_⟩
  · have := h 0 (by omega)
    simpa [h2Q3SCtxWords] using this
  · have := h 2 (by omega)
    simpa [h2Q3SCtxWords] using this
  · have := h 3 (by omega)
    simpa [h2Q3SCtxWords] using this
  · have := h (11+d.val) (by have := d.2; omega)
    rw [← add_assoc] at this
    rw [this]
    have hd := d.2
    simp only [h2Q3SCtxWords, List.getElem_append, List.length_append, List.length_cons,
      List.length_nil, List.length_ofFn, List.getElem_ofFn]
    rw [dif_pos (by omega), dif_pos (by omega), dif_neg (by omega)]
    simp
  · have := h (12+U.L+d.val) (by have := d.2; omega)
    rw [show u+12+U.L+d.val = u+(12+U.L+d.val) by ring, this]
    have hd := d.2
    simp only [h2Q3SCtxWords, List.getElem_append, List.length_append, List.length_cons,
      List.length_nil, List.length_ofFn, List.getElem_ofFn]
    rw [dif_pos (by omega), dif_neg (by omega)]
    simp
    congr 1
    ext
    simp
    omega

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKUNum` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K1 `kunit` (h2q3nku_): the word bounds from `h2Q3SUnitWord`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

theorem h2q3nku_bern (n L : ℕ) : n*(L+1) + 1 ≤ (n+1)^(L+1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [pow_succ]
    nlinarith [Nat.zero_le n, Nat.zero_le (n*L)]

theorem h2q3nku_uw (n L s : ℕ) (hs : n ≤ s) :
    (5^(n+1)+5 ≤ h2Q3SUnitWord s L) ∧ n*(L+1) ≤ h2Q3SUnitWord s L ∧
    (n+1)^(L+1) ≤ h2Q3SUnitWord s L ∧ 2^n ≤ h2Q3SUnitWord s L ∧ L+1 ≤ h2Q3SUnitWord s L ∧
    n ≤ h2Q3SUnitWord s L := by
  unfold h2Q3SUnitWord
  have ht : 1 ≤ 2^(14*s+10) := Nat.one_le_two_pow
  have hA : (n+1)^(L+1) ≤ (s+2)^(L+8) := by
    calc (n+1)^(L+1) ≤ (s+2)^(L+1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (s+2)^(L+8) := Nat.pow_le_pow_right (by omega) (by omega)
  have hA1 : 1 ≤ (s+2)^(L+8) := Nat.one_le_pow _ _ (by omega)
  have h5 : 5^(n+1) ≤ 2^(3*(n+1)) := by
    calc 5^(n+1) ≤ 8^(n+1) := Nat.pow_le_pow_left (by norm_num) _
      _ = 2^(3*(n+1)) := by rw [pow_mul]; norm_num
  have h2 : 2^(3*(n+1)+1) ≤ 2^(14*s+10) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h5' : 5 ≤ 5^(n+1) := by
    calc 5 = 5^1 := by norm_num
      _ ≤ 5^(n+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hb := h2q3nku_bern n L
  have hn2 : 2^n ≤ 2^(14*s+10) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hmul : ∀ x, x ≤ 2^(14*s+10) → x ≤ (s+2)^(L+8) * 2^(14*s+10) := fun x hx => by
    calc x ≤ 2^(14*s+10) := hx
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
  have hmul' : ∀ x, x ≤ (s+2)^(L+8) → x ≤ (s+2)^(L+8) * 2^(14*s+10) := fun x hx => by
    calc x ≤ (s+2)^(L+8) := hx
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
  have hL : L+1 ≤ (s+2)^(L+8) := by
    have := Nat.lt_pow_self (show 1 < s+2 by omega) (n := L+8)
    omega
  refine ⟨hmul _ ?_, hmul' _ ?_, hmul' _ hA, hmul _ hn2, hmul' _ hL, hmul _ ?_⟩
  · have : 2^(3*(n+1)+1) = 2*2^(3*(n+1)) := by ring
    omega
  · calc n*(L+1) ≤ (n+1)^(L+1) := by omega
      _ ≤ _ := hA
  · have : n ≤ 2^n := Nat.lt_two_pow_self.le
    omega

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKUSpec` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K1 `kunit` (h2q3nku_): the specification
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

def h2q3nkuLib (A : H2Q3NKAddr) : Program := [h2q3nkuMain (A.kunit+1), h2q3nkuScanStmt]

theorem h2q3nku_spec (A : H2Q3NKAddr) (P : Program) (base : ℕ) (h : A.kunit = base)
    (hI : Installed P base (h2q3nkuLib A)) : H2Q3NKunitSpec 101000 A P := by
  intro lim d U Ac ρ p ω μ r u top out sites hctx hbnd hω htop hsites hsp hstd hd hword
  have hp0 : P[A.kunit]? = some (h2q3nkuMain (A.kunit+1)) := by
    have := hI 0 (by simp [h2q3nkuLib]); simpa [h2q3nkuLib, h] using this
  have hp1 : P[A.kunit+1]? = some h2q3nkuScanStmt := by
    have := hI 1 (by simp [h2q3nkuLib]); simpa [h2q3nkuLib, h] using this
  unfold H2Q3SCtxAt H2Q3SCtxRaw at hctx
  obtain ⟨catJ, catL, hSeg, hIn, -⟩ := hctx
  obtain ⟨cn, cL, cj, crho, cw⟩ := h2q3nku_ctx_get U Ac ρ catJ catL _ _ _ μ u hSeg
  have hspace : u + 11 + 3*(U.L+1) ≤ lim.space := by
    have := hIn.2.1; unfold h2Q3SCtxW at this; omega
  let ρf : ℕ → ℕ := fun e => if h : e < U.L+1 then ρ ⟨e, h⟩ else 0
  let wf : ℕ → ℕ := fun e => if h : e < U.L+1 then Ac.w ⟨e, h⟩ else 0
  have hKC : KCtx μ r u U.n U.L Ac.j lim.space ρf wf :=
    { n_ := cn, L_ := cL, j_ := cj
      rho := fun e he => by
        simp only [ρf, dif_pos (show e < U.L+1 by omega)]; exact crho ⟨e, by omega⟩
      w := fun e he => by
        simp only [wf, dif_pos (show e < U.L+1 by omega)]; exact cw ⟨e, by omega⟩
      live := fun z hz => by
        have := hIn.2.2 (z : ℤ) (by positivity) (by unfold h2Q3SCtxW; exact_mod_cast hz)
        simpa using this
      sp := hspace }
  have hρ : ∀ e ≤ U.L, ρf e ≤ U.n := fun e he => by
    simp only [ρf, dif_pos (show e < U.L+1 by omega)]; exact (hbnd ⟨e, by omega⟩).1
  have hw : ∀ e ≤ U.L, wf e ≤ U.n := fun e he => by
    simp only [wf, dif_pos (show e < U.L+1 by omega)]; exact (hbnd ⟨e, by omega⟩).2
  have hm : (∑ d : Fin (U.L+1), Ac.w d) = ∑ e ∈ Finset.range (U.L+1), wf e := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun d _ => by simp only [wf, dif_pos d.2]
  have hE : (∑ d : Fin (U.L+1), (if d.val < Ac.j then ρ d else 0) * (U.n+1)^d.val) =
      ∑ e ∈ Finset.range (U.L+1), (if e < Ac.j then ρf e else 0) * (U.n+1)^e := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun d _ => by simp only [ρf, dif_pos d.2]
  obtain ⟨u1, u2, u3, u4, u5, u6⟩ := h2q3nku_uw U.n U.L sites hsites
  have hw100 : 100 ≤ lim.word := hstd.const_le
  have hW : h2Q3SUnitWord sites U.L ≤ lim.word.toNat := by omega
  have hB : ((lim.word.toNat : ℕ) : ℤ) ≤ lim.word := by omega
  have hspB : lim.space ≤ lim.word.toNat := by have := hstd.space_le; omega
  set m := ∑ d : Fin (U.L+1), Ac.w d with hmdef
  set E := ∑ d : Fin (U.L+1), (if d.val < Ac.j then ρ d else 0) * (U.n+1)^d.val with hEdef
  have hc := h2q3m5_code_lt ω
  set c := h2Q3WordCode ω with hcdef
  have hscan : h2q3nkuScanAt lim P d (A.kunit+1) U.n c m := by
    intro M hM μ' r'
    exact h2q3nku_scan_imeets (d := d+1) (B := lim.word.toNat) hB hp1 U.n c m M μ' r' hc hM
      (by omega) (by omega)
  have hsp' : out + 2*(1+2^U.n) ≤ lim.space := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hsites; omega
  have hmain := h2q3nku_main_ends (d := d) (B := lim.word.toNat) hB (A.kunit+1) u c out U.n U.L
    Ac.j lim.space m E ρf wf μ r hKC hρ hw hm hE.symm.symm hc (by omega) hscan
    (by omega) (by omega) (by omega) (by omega) hspB hsp' (by omega) (by omega) (by omega)
    (by omega)
  have hA : 4 ≤ (2^U.n+1)*(U.n+1)*(U.L+2) := by
    have h1 : 2 ≤ 2^U.n+1 := by have : 1 ≤ 2^U.n := Nat.one_le_two_pow; omega
    calc 4 = 2*1*2 := by norm_num
      _ ≤ (2^U.n+1)*(U.n+1)*(U.L+2) := Nat.mul_le_mul (Nat.mul_le_mul h1 (by omega)) (by omega)
  refine IMeets.of_body hp0 (hmain.mono (by nlinarith) ?_)
  rintro σ' r' ⟨h0, hμ, hr, hlive⟩
  have hl2 := h2q3nkuFl_len2 U.n c m E
  have hmem := h2q3nku_mem Ac ρ p ω hω hbnd m E hmdef hEdef
  refine ⟨h2q3nkuList U.n c m E, h0, h2q3nku_length U.n c m E, h2q3nku_nodup U.n c m E, hmem,
    h2q3nku_list_len2 U.n c m E, ?_, hr, ?_, ?_⟩
  · intro z hz
    rw [hμ]
    simp only [h2q3nkuMem]
    rw [if_neg]
    rw [hl2] at *
    simp only [Outside] at hz
    omega
  · intro i hi0 hi1
    have := hlive i.toNat (by rw [hl2]; omega)
    have e : ((out + i.toNat : ℕ) : ℤ) = (out : ℤ) + i := by omega
    rw [e] at this; exact this
  · rw [h2q3nkuFl_flatten, hμ]
    exact h2q3nkuMem_seg _ _ _

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKUDone` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K1 `kunit` (h2q3nku_): the part
-/

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

theorem h2q3nkey_k1_kunit_done : type_of% @h2q3nkey_k1_kunit :=
  ⟨101000, ⟨⟨h2q3nkuLib, 2, fun _ => rfl, fun _ => 0,
    fun A P base h hI _ => h2q3nku_spec A P base (by simpa using h 0) hI⟩⟩⟩

end

end Frontier
end APSPResearch
#print axioms APSPResearch.Frontier.h2q3nkey_k1_kunit_done

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKRMath` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K2 `krec` (h2q3nkr_): the pure product facts
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3nkr_prod_cons (l : List (List ℤ)) (ls : List (List (List ℤ))) :
    h2Q3NProd [] (l :: ls) = l.flatMap fun it => (h2Q3NProd [] ls).map fun rest => it ++ rest := by
  simp [h2Q3NProd]

theorem h2q3nkr_prod_length : ∀ ls : List (List (List ℤ)),
    (h2Q3NProd [] ls).length = (ls.map List.length).prod
  | [] => by simp [h2Q3NProd]
  | l :: ls => by
    rw [h2q3nkr_prod_cons, List.length_flatMap]
    simp only [List.length_map, h2q3nkr_prod_length ls, List.map_const', List.sum_replicate,
      smul_eq_mul, List.map_cons, List.prod_cons]

theorem h2q3nkr_prod_mem : ∀ (ls : List (List (List ℤ))) (kw : List ℤ),
    kw ∈ h2Q3NProd [] ls ↔ ∃ ws : List (List ℤ), List.Forall₂ (fun w l => w ∈ l) ws ls ∧
      kw = ws.flatten
  | [], kw => by
    simp [h2Q3NProd]
  | l :: ls, kw => by
    rw [h2q3nkr_prod_cons]
    simp only [List.mem_flatMap, List.mem_map, h2q3nkr_prod_mem ls]
    constructor
    · rintro ⟨it, hit, rest, ⟨ws, hws, rfl⟩, rfl⟩
      exact ⟨it :: ws, List.Forall₂.cons hit hws, by simp⟩
    · rintro ⟨ws, hws, rfl⟩
      cases hws with
      | cons h1 h2 => exact ⟨_, h1, _, ⟨_, h2, rfl⟩, by simp⟩

theorem h2q3nkr_prod_nodup : ∀ ls : List (List (List ℤ)), (∀ l ∈ ls, l.Nodup) →
    (∀ l ∈ ls, ∀ it ∈ l, it.length = 2) → (h2Q3NProd [] ls).Nodup
  | [], _, _ => by simp [h2Q3NProd]
  | l :: ls, hn, hw => by
    rw [h2q3nkr_prod_cons, List.nodup_flatMap]
    have ih := h2q3nkr_prod_nodup ls (fun l' h => hn l' (by simp [h])) (fun l' h => hw l' (by simp [h]))
    refine ⟨fun it hit => ?_, ?_⟩
    · exact ih.map (fun a b h => List.append_cancel_left h)
    · have hl := hn l (by simp)
      refine hl.imp_of_mem (fun {a b} ha hb hab => ?_)
      show List.Disjoint _ _
      rw [List.disjoint_left]
      intro z hz hz'
      simp only [List.mem_map] at hz hz'
      obtain ⟨r1, -, rfl⟩ := hz
      obtain ⟨r2, -, h2⟩ := hz'
      have la := hw l (by simp) a ha
      have lb := hw l (by simp) b hb
      have := List.append_inj h2 (by omega)
      exact hab this.1.symm

/-- Items of `Fin`-indexed lists. -/
theorem h2q3nkr_prod_mem_fin {F : ℕ} (items : Fin F → List (List ℤ)) (kw : List ℤ) :
    kw ∈ h2Q3NProd [] (List.ofFn items) ↔
      ∃ kws : Fin F → List ℤ, (∀ f, kws f ∈ items f) ∧ kw = (List.finRange F).flatMap kws := by
  rw [h2q3nkr_prod_mem]
  constructor
  · rintro ⟨ws, hws, rfl⟩
    have hlen : ws.length = F := by simpa using hws.length_eq
    refine ⟨fun f => ws[f.val]'(by omega), fun f => ?_, ?_⟩
    · have := List.forall₂_iff_get.1 hws
      obtain ⟨-, h⟩ := this
      have := h f.val (by omega) (by simp)
      simpa using this
    · have : (List.finRange F).map (fun f : Fin F => ws[f.val]'(by omega)) = ws := by
        apply List.ext_getElem <;> simp [hlen]
      rw [List.flatMap_def, this]
  · rintro ⟨kws, hk, rfl⟩
    refine ⟨List.ofFn kws, ?_, ?_⟩
    · rw [List.forall₂_iff_get]
      refine ⟨by simp, fun i h1 h2 => ?_⟩
      simpa using hk ⟨i, by simpa using h1⟩
    · rw [List.ofFn_eq_map, List.flatMap_def]

/-- A duplicate-free list of the key words of a group has the key count as length. -/
theorem h2q3nkr_kcnt_eq {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3NObj C x hp) (τ : Fin o.T) (c : (o.G.fam τ).Cls)
    (hv : (o.G.fam τ).ValidCls o.D.anchor c)
    (p : ∀ f, (o.act τ c f).Pre) (ω : ∀ f, Word ((o.G.fam τ).U f).n) (t : ℕ)
    (kl : List (List ℤ)) (hnd : kl.Nodup)
    (hmem : ∀ kw, kw ∈ kl ↔ ∃ k : ∀ f, Option (UnitAct.RawKey ((o.G.fam τ).U f)),
      (∀ f κ, k f = some κ → (o.act τ c f).KeyFits ((o.G.fam τ).clsρ c f) (p f) (ω f) κ) ∧
      kw = (List.finRange o.F).flatMap fun f => h2Q3NKeyW _ (k f)) :
    kl.length = h2Q3NKCnt o (h2Q3NDescW o.F t τ.val (h2Q3ClsCode _ c) (fun f => ((p f).val : ℤ))
      (fun f => (h2Q3WordCode (ω f) : ℤ))) := by
  unfold h2Q3NKCnt
  have : h2Q3NKSet o (h2Q3NDescW o.F t τ.val (h2Q3ClsCode _ c) (fun f => ((p f).val : ℤ))
      (fun f => (h2Q3WordCode (ω f) : ℤ))) = {kw | kw ∈ kl} := by
    rw [h2q3nkk_kset_eq o τ c hv p ω t]
    ext kw
    rw [Set.mem_setOf_eq, hmem]
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨fun f => (k f).map Subtype.val, fun f κ h => ?_, rfl⟩
      rcases hkf : k f with _ | ⟨κ', hκ'⟩
      · simp [hkf] at h
      · simp only [hkf, Option.map_some, Option.some.injEq] at h
        subst h; exact hκ'
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨k', hk'⟩ := h2q3nkk_toKT o τ c p ω k hk
      exact ⟨k', hk'⟩
  rw [this]
  have h2 : {kw | kw ∈ kl} = ((kl.toFinset : Finset (List ℤ)) : Set (List ℤ)) := by
    ext; simp
  rw [h2, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKRProg` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K2 `krec` (h2q3nkr_): the procedure and its prelude

Frame `[r₃, g, grp, s, ws, kp]` = registers `0..5`. Registers: `6 r₀`, `7 gdT`, `8 F`, `9 L`,
`10 NC`, `12 w = 2F+3`, `13 a` (descriptor address), `14 τ`, `15 code`, `16 pol`, `17 entTab`,
`18 ent`, `19 L+1`, `20 u` (unit context), `21 tab` (item table), `22 out` (running end of the
option lists), `23` call junk, `24 f`, `25 ωc`, `26 len`, `27 j`, `28` copy, `29 kp'`, `30 rows`,
`31 tag`, `32 record address`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

def h2q3nkrPA : List Sm :=
  [.ld 6 (v 0 +' k 1), .ld 7 (v 0 +' k 3), .ld 8 (v 1 +' k 1), .ld 9 (v 1 +' k 2),
   .ld 10 (v 1 +' k 4), .set 12 ((v 8 +' v 8) +' k 3), .set 13 (v 7 +' (v 3 *' v 12)),
   .ld 14 (v 13), .ld 15 (v 13 +' k 1)]

def h2q3nkrPB : List Sm :=
  [.ld 16 (v 6 +' k 5), .ld 17 (v 16 +' k 2), .ld 18 ((v 17 +' (v 14 *' v 10)) +' v 15),
   .set 19 (v 9 +' k 1), .set 20 (v 4 +' (v 8 *' v 19)),
   .set 21 ((v 20 +' k 11) +' (k 3 *' v 19)), .set 22 (v 21 +' (v 8 +' v 8))]

/-- Reads of the prelude as plain facts. -/
def KRLd (μ : ℕ → ℤ) (r : Set ℤ) (space a v : ℕ) : Prop :=
  μ a = (v : ℤ) ∧ ((a : ℕ) : ℤ) ∈ r ∧ a < space

structure KRRd (μ : ℕ → ℤ) (r : Set ℤ) (space r3 g s r0 gdT F L NC τ code pol entTab ent : ℕ) :
    Prop where
  h1 : KRLd μ r space (r3+1) r0
  h2 : KRLd μ r space (r3+3) gdT
  h3 : KRLd μ r space (g+1) F
  h4 : KRLd μ r space (g+2) L
  h5 : KRLd μ r space (g+4) NC
  h6 : KRLd μ r space (gdT+s*(F+F+3)) τ
  h7 : KRLd μ r space (gdT+s*(F+F+3)+1) code
  h8 : KRLd μ r space (r0+5) pol
  h9 : KRLd μ r space (pol+2) entTab
  h10 : KRLd μ r space (entTab+τ*NC+code) ent

section

variable {lim : Limits} {P : Program} {d B : ℕ} (E : SmEnv)

theorem h2q3nkr_pa_ok (s : SlSt) (r3 g sn r0 gdT F L NC τ code pol entTab ent : ℕ)
    (hr : s.ρ 0 = r3) (hg : s.ρ 1 = g) (hs : s.ρ 3 = sn)
    (hd : KRRd s.μ s.r lim.space r3 g sn r0 gdT F L NC τ code pol entTab ent)
    (hB : lim.space ≤ B) (hB5 : 5 ≤ B) (hmul : sn*(F+F+3) + gdT ≤ lim.space) (hFB : F+F+3 ≤ B) :
    smOk E lim P d B h2q3nkrPA s := by
  obtain ⟨⟨m1, l1, p1⟩, ⟨m2, l2, p2⟩, ⟨m3, l3, p3⟩, ⟨m4, l4, p4⟩, ⟨m5, l5, p5⟩, ⟨m6, l6, p6⟩,
    ⟨m7, l7, p7⟩, -⟩ := hd
  simp only [h2q3nkrPA, smOk, Sm.ok, Sm.step_ld', Sm.step_set', slRok, slEv, hr, hg, hs,
    Function.update_apply, Nat.reduceEqDiff, reduceIte, and_true, add_zero, m1, m2, m3, m4, m5,
    Int.toNat_natCast] at *
  and_intros <;> first | trivial | omega | assumption

theorem h2q3nkr_pa_run (s : SlSt) (r3 g sn r0 gdT F L NC τ code : ℕ)
    (hr : s.ρ 0 = r3) (hg : s.ρ 1 = g) (hs : s.ρ 3 = sn)
    (m1 : s.μ (r3+1) = r0) (m2 : s.μ (r3+3) = gdT) (m3 : s.μ (g+1) = F) (m4 : s.μ (g+2) = L)
    (m5 : s.μ (g+4) = NC) (m6 : s.μ (gdT+sn*(F+F+3)) = τ) (m7 : s.μ (gdT+sn*(F+F+3)+1) = code) :
    let t := smRun E h2q3nkrPA s
    t.ρ 6 = r0 ∧ t.ρ 7 = gdT ∧ t.ρ 8 = F ∧ t.ρ 9 = L ∧ t.ρ 10 = NC ∧ t.ρ 12 = F+F+3 ∧
      t.ρ 13 = gdT+sn*(F+F+3) ∧ t.ρ 14 = τ ∧ t.ρ 15 = code ∧
      (∀ x, x ≠ 6 → x ≠ 7 → x ≠ 8 → x ≠ 9 → x ≠ 10 → x ≠ 12 → x ≠ 13 → x ≠ 14 → x ≠ 15 →
        t.ρ x = s.ρ x) ∧ t.μ = s.μ ∧ t.r = s.r := by
  simp only [h2q3nkrPA, smRun, Sm.step_ld', Sm.step_set', slEv, hr, hg, hs, m1, m2, m3, m4, m5, m6,
    m7, Function.update_apply, Nat.reduceEqDiff, reduceIte, Int.toNat_natCast]
  and_intros <;> try simp
  intro x h6 h7 h8 h9 h10 h12 h13 h14 h15
  simp [h6, h7, h8, h9, h10, h12, h13, h14, h15]

theorem h2q3nkr_pb_ok (s : SlSt) (r3 g sn r0 gdT F L NC τ code pol entTab ent ws : ℕ)
    (hd : KRRd s.μ s.r lim.space r3 g sn r0 gdT F L NC τ code pol entTab ent)
    (h4 : s.ρ 4 = ws) (h6 : s.ρ 6 = r0) (h8 : s.ρ 8 = F) (h9 : s.ρ 9 = L) (h10 : s.ρ 10 = NC)
    (h14 : s.ρ 14 = τ) (h15 : s.ρ 15 = code) (hB : lim.space ≤ B) (hB5 : 5 ≤ B)
    (hend : ws + F*(L+1) + 11 + 3*(L+1) + (F+F) ≤ B) :
    smOk E lim P d B h2q3nkrPB s := by
  obtain ⟨-, -, -, -, -, -, -, ⟨m8, l8, p8⟩, ⟨m9, l9, p9⟩, ⟨m10, l10, p10⟩⟩ := hd
  simp only [h2q3nkrPB, smOk, Sm.ok, Sm.step_ld', Sm.step_set', slRok, slEv, h4, h6, h8, h9, h10,
    h14, h15, Function.update_apply, Nat.reduceEqDiff, reduceIte, and_true, add_zero, m8, m9, m10,
    Int.toNat_natCast] at *
  and_intros <;> first | trivial | omega | assumption

theorem h2q3nkr_pb_run (s : SlSt) (r0 F L NC τ code pol entTab ent ws : ℕ)
    (h4 : s.ρ 4 = ws) (h6 : s.ρ 6 = r0) (h8 : s.ρ 8 = F) (h9 : s.ρ 9 = L) (h10 : s.ρ 10 = NC)
    (h14 : s.ρ 14 = τ) (h15 : s.ρ 15 = code)
    (m8 : s.μ (r0+5) = pol) (m9 : s.μ (pol+2) = entTab) (m10 : s.μ (entTab+τ*NC+code) = ent) :
    let t := smRun E h2q3nkrPB s
    t.ρ 16 = pol ∧ t.ρ 17 = entTab ∧ t.ρ 18 = ent ∧ t.ρ 19 = L+1 ∧ t.ρ 20 = ws+F*(L+1) ∧
      t.ρ 21 = ws+F*(L+1)+11+3*(L+1) ∧ t.ρ 22 = ws+F*(L+1)+11+3*(L+1)+(F+F) ∧
      (∀ x, x ≠ 16 → x ≠ 17 → x ≠ 18 → x ≠ 19 → x ≠ 20 → x ≠ 21 → x ≠ 22 → t.ρ x = s.ρ x) ∧
      t.μ = s.μ ∧ t.r = s.r := by
  simp only [h2q3nkrPB, smRun, Sm.step_ld', Sm.step_set', slEv, h4, h6, h8, h9, h10, h14, h15, m8, m9,
    m10, Function.update_apply, Nat.reduceEqDiff, reduceIte, Int.toNat_natCast]
  and_intros <;> try simp
  intro x h16 h17 h18 h19 h20 h21 h22
  simp [h16, h17, h18, h19, h20, h21, h22]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKRCall` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K2 `krec` (h2q3nkr_): calls with a relational contract
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem h2q3nkr_loc_upd (s : SlSt) (x : ℕ) (z : ℕ) :
    Function.update s.σ.loc x (z : ℤ) = (⟨Function.update s.ρ x z, s.μ, s.r⟩ : SlSt).σ.loc :=
  update_σ_loc s x z

/-- A call whose result is a natural number: the result register keeps it. -/
theorem h2q3nkr_call_nat (hB : (B : ℤ) ≤ lim.word) (p : ℕ) (args : List Expr) (x : ℕ) (s : SlSt)
    (r0 : Set ℤ) (hargs : ∀ e ∈ args, slRok s.ρ B e) (hd : d < lim.depth) {T' : ℕ}
    {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop}
    (hp : IMeets lim P p (d+1) ((args.map (slEv s.ρ)).map (fun z : ℕ => (z : ℤ))) s.μ r0 T' R)
    (hnn : ∀ ret μ' r', R ret μ' r' → 0 ≤ ret) :
    IEnds lim P d (.call p args x) s.σ r0 ((args.map Expr.cost).sum+2+T') fun σ' r' =>
      ∃ ret μ', R ret μ' r' ∧
        σ' = (⟨Function.update s.ρ x ret.toNat, μ', r'⟩ : SlSt).σ := by
  have hσ : ∀ y, s.σ.loc y = (s.ρ y : ℤ) := fun y => rfl
  refine IEnds.call (args := args) (vals := (args.map (slEv s.ρ)).map (fun z : ℕ => (z : ℤ)))
    hp (fun e he => (slEsr (r := r0) hσ hB e (hargs e he)).1) ?_
    (fun e he => (slEsr (r := r0) hσ hB e (hargs e he)).2.2) hd le_rfl ?_
  · rw [List.map_map]
    refine List.map_congr_left fun e he => ?_
    simp only [Function.comp]
    exact (slEsr (r := r0) hσ hB e (hargs e he)).2.1
  · intro ret μ' r' hR
    refine ⟨ret, μ', hR, ?_⟩
    have h0 := hnn ret μ' r' hR
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    simp only [Int.toNat_natCast]
    simp only [SlSt.σ, State.mk.injEq, and_true]
    exact update_σ_loc s x n

/-- A call whose result is discarded: the result register is cleared. -/
theorem h2q3nkr_call_zero (hB : (B : ℤ) ≤ lim.word) (p : ℕ) (args : List Expr) (x : ℕ) (s : SlSt)
    (r0 : Set ℤ) (hargs : ∀ e ∈ args, slRok s.ρ B e) (hd : d < lim.depth) {T' : ℕ}
    {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop}
    (hp : IMeets lim P p (d+1) ((args.map (slEv s.ρ)).map (fun z : ℕ => (z : ℤ))) s.μ r0 T' R) :
    IEnds lim P d (.call p args x ;; .set x (k 0)) s.σ r0
      ((args.map Expr.cost).sum+2+T'+2) fun σ' r' =>
      ∃ ret μ', R ret μ' r' ∧ σ' = (⟨Function.update s.ρ x 0, μ', r'⟩ : SlSt).σ := by
  have hσ : ∀ y, s.σ.loc y = (s.ρ y : ℤ) := fun y => rfl
  have hw : (0 : ℤ) ≤ lim.word := le_trans (by positivity) hB
  refine IEnds.seq ((args.map Expr.cost).sum+2+T') (Q₁ := fun σ' r' => ∃ ret μ', R ret μ' r' ∧
      σ' = ⟨Function.update s.σ.loc x ret, μ'⟩) ?_ ?_ (by omega)
  · refine IEnds.call (args := args) (vals := (args.map (slEv s.ρ)).map (fun z : ℕ => (z : ℤ)))
      hp (fun e he => (slEsr (r := r0) hσ hB e (hargs e he)).1) ?_
      (fun e he => (slEsr (r := r0) hσ hB e (hargs e he)).2.2) hd le_rfl
      (fun ret μ' r' hR => ⟨ret, μ', hR, rfl⟩)
    rw [List.map_map]
    refine List.map_congr_left fun e he => ?_
    simp only [Function.comp]
    exact (slEsr (r := r0) hσ hB e (hargs e he)).2.1
  · rintro σ' r' ⟨ret, μ', hR, rfl⟩
    have h0 : ESR lim (⟨Function.update s.σ.loc x ret, μ'⟩ : State) r' (k 0) 0 := by
      simpa using ESR.const (lim := lim) (σ := (⟨Function.update s.σ.loc x ret, μ'⟩ : State))
        (r := r') (n := 0) (by simpa using hw)
    refine IEnds.set h0.1 h0.2.2 (by simp [Expr.cost]) ?_
    rw [h0.2.1]
    refine ⟨ret, μ', hR, ?_⟩
    simp only [Function.update_idem, SlSt.σ, State.mk.injEq, and_true]
    have := update_σ_loc s x 0
    simp only [Nat.cast_zero] at this
    exact this

/-- A counting loop with an invariant on register states; the body keeps the counter. -/
theorem h2q3nkr_for (hB : (B : ℤ) ≤ lim.word) (i : ℕ) (hi : Expr) (n : ℕ) (body : Stmt)
    (s0 : SlSt) (r0 : Set ℤ) (hr0 : s0.r ⊆ r0) (Inv Inv' : ℕ → SlSt → Prop) (b : ℕ → ℕ)
    (hstart : Inv 0 { s0 with ρ := Function.update s0.ρ i 0 })
    (hcnt : ∀ j t, Inv j t → t.ρ i = j)
    (hround : ∀ j < n, ∀ t, Inv j t → ∀ r1, t.r ⊆ r1 →
      IEnds lim P d body t.σ r1 (b j) fun σ' r' =>
        ∃ t', Inv' j t' ∧ t'.ρ i = j ∧ σ' = t'.σ ∧ t'.r ⊆ r')
    (hstep : ∀ j t, Inv' j t → t.ρ i = j → Inv (j+1) { t with ρ := Function.update t.ρ i (j+1) })
    (hhi : ∀ j ≤ n, ∀ t, Inv j t → slRok t.ρ B hi ∧ slEv t.ρ hi = n)
    (hn : (n : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for i hi body) s0.σ r0
      ((∑ j ∈ Finset.range n, (hi.cost+b j+7))+hi.cost+5) fun σ' r' =>
        ∃ t, Inv n t ∧ σ' = t.σ ∧ t.r ⊆ r' := by
  refine IEnds.forVar (fun j σ r => ∃ t, Inv j t ∧ σ = t.σ ∧ t.r ⊆ r) n b ?_ ?_ ?_ ?_ hn le_rfl
  · refine ⟨_, hstart, ?_, hr0⟩
    simp only [SlSt.σ, State.mk.injEq, and_true]
    exact (update_σ_loc s0 i 0)
  · rintro j σ r hj hc ⟨t, hI, rfl, hr⟩
    refine (hround j hj t hI r hr).mono le_rfl ?_
    rintro σ' r' ⟨t', hI', hc', rfl, hr'⟩
    refine ⟨by simp [SlSt.σ, hc'], _, hstep j t' hI' hc', ?_, hr'⟩
    simp only [SlSt.σ, State.mk.injEq, and_true]
    exact (update_σ_loc t' i (j+1))
  · rintro σ r _ ⟨t, hI, rfl, hr⟩
    exact ⟨t, hI, rfl, hr⟩
  · rintro j σ r hj hc ⟨t, hI, rfl, hr⟩
    have := slEsr (r := r) (lim := lim) (σ := t.σ) (fun x => rfl) hB hi (hhi j hj t hI).1
    rw [(hhi j hj t hI).2] at this
    exact ⟨this.1, this.2.1, this.2.2⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKRSem` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K2 `krec` (h2q3nkr_): the semantic data of a record, and the two call contracts
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The routed group of a record: class, prefixes, words. -/
structure KRSem {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (k : H2Q3NGObj C x hp) where
  τ : Fin k.o.T
  c : (k.o.G.fam τ).Cls
  hv : (k.o.G.fam τ).ValidCls k.o.D.anchor c
  p : ∀ f, (k.o.act τ c f).Pre
  ω : ∀ f, Word ((k.o.G.fam τ).U f).n
  er : ∀ f, ∀ i ∈ (k.o.act τ c f).erased (p f), ω f i = none

namespace KRSem

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {k : H2Q3NGObj C x hp}
  (σ : KRSem k)

abbrev U (f : Fin k.o.F) : UnitSpec := (k.o.G.fam σ.τ).U f
abbrev A (f : Fin k.o.F) : UnitAct (σ.U f) := k.o.act σ.τ σ.c f
abbrev ρ (f : Fin k.o.F) : Fin ((σ.U f).L+1) → ℕ := (k.o.G.fam σ.τ).clsρ σ.c f
abbrev code : ℕ := h2Q3ClsCode _ σ.c

end KRSem

section

variable {lim : Limits} {P : Program} {d : ℕ} {C : MixCert} {x : OracleInst} [NeZero x.p]
  {hp : 0 < x.p} {k : H2Q3NGObj C x hp}

/-- The `ctx` call of unit `f` of the group of `σ`. -/
theorem h2q3nkr_ctx_call {c7a : ℕ} {A : H2Q3NKAddr}
    (Hs : H2Q3SClassSpec C c7a A.toS P) (σ : KRSem k) (μ : ℕ → ℤ) (r : Set ℤ) (g top dg : ℕ)
    (hG : H2Q3SGlobAt C k.o.G k.o.sel k.o.NC μ r g top) (hsp : top ≤ lim.space)
    (hcode : σ.code < k.o.NC)
    (hdig : ∀ (f : Fin k.o.F) (e : Fin ((k.o.G.fam σ.τ).L+1)),
      μ (dg+f.val*((k.o.G.fam σ.τ).L+1)+e.val) =
        ((h2Q3ClsOf (k.o.G.fam σ.τ) σ.code f e : ℕ) : ℤ))
    (hdIn : H2Q3SIn r 0 top dg (k.o.F*((k.o.G.fam σ.τ).L+1))) (hS : Std lim) (hd : d+4 ≤ lim.depth)
    (w1 : ((h2Q3SUnitWord (h2QSites x hp) (k.o.G.fam σ.τ).L : ℕ) : ℤ) ≤ lim.word)
    (w2 : ((h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) (k.o.G.fam σ.τ).L : ℕ) : ℤ) ≤ lim.word)
    (hn : ∀ f, ((k.o.G.fam σ.τ).U f).n ≤ h2QSites x hp)
    (w3 : ((∑ f : Fin k.o.F, (((k.o.G.fam σ.τ).U f).n+1) : ℕ) : ℤ) ≤ lim.word)
    (f : Fin k.o.F) (u sc : ℕ) (hu : top ≤ u) (hus : u+h2Q3SCtxW (k.o.G.fam σ.τ).L ≤ sc)
    (hsc : sc+(((k.o.G.fam σ.τ).U f).n+((k.o.G.fam σ.τ).U f).L+8) ≤ lim.space) :
    IMeets lim P A.ctx d [(g : ℤ),(σ.τ.val : ℤ),(σ.code : ℤ),(f.val : ℤ),(u : ℤ),(sc : ℤ),(dg : ℤ)]
      μ r (c7a*((k.o.F+1)*((k.o.G.fam σ.τ).L+2)+(((k.o.G.fam σ.τ).U f).n+((k.o.G.fam σ.τ).U f).L+2)^3))
      (fun _ μ' r' =>
        SameOn (fun z => (z < u ∨ u+h2Q3SCtxW (k.o.G.fam σ.τ).L ≤ z) ∧
          (z < sc ∨ sc+(((k.o.G.fam σ.τ).U f).n+((k.o.G.fam σ.τ).U f).L+8) ≤ z)) μ μ' ∧ r ⊆ r' ∧
        H2Q3SCtxAt (σ.U f) (σ.A f) (σ.ρ f) μ' r' u (u+h2Q3SCtxW (k.o.G.fam σ.τ).L) ∧
        H2Q3SBnd (σ.U f) (σ.A f) (σ.ρ f)) := by
  have e : h2Q3ClsOf (k.o.G.fam σ.τ) σ.code = σ.c := h2Q3S_clsOf_code_done _ _
  have h := (Hs lim d k.o.D k.o.hc k.o.G k.o.sel k.o.NC μ r g top σ.τ σ.code dg hG hsp hcode hdig
    hdIn hS hd w1 w2 hn w3).2 (by
      rw [e]; exact σ.hv) f u sc hu hus hsc
  rw [e] at h
  exact h

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKRInv` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K2 `krec` (h2q3nkr_): the per-unit loop, definitions and the invariant
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The per-unit loop body: `ctx`, the owner word code, `kunit`, the item table entry. -/
def h2q3nkrBody (A : H2Q3NKAddr) : Stmt :=
  ((.call A.ctx [v 1, v 14, v 15, v 24, v 20, v 22, v 4] 23 ;; .set 23 (k 0)) ;;
    smStmt [.ld 25 (v 13 +' (k 4 +' (v 24 +' v 24)))]) ;;
  (.call A.kunit [v 20, v 25, v 22] 26 ;;
  smStmt [.st (v 21 +' (v 24 +' v 24)) (v 22),
    .st (v 21 +' ((v 24 +' v 24) +' k 1)) (v 26), .set 22 (v 22 +' (v 26 +' v 26))])

def h2q3nkrB4 : List Sm :=
  [.st (v 21 +' (v 24 +' v 24)) (v 22), .st (v 21 +' ((v 24 +' v 24) +' k 1)) (v 26),
    .set 22 (v 22 +' (v 26 +' v 26))]

def h2q3nkrB2 : List Sm := [.ld 25 (v 13 +' (k 4 +' (v 24 +' v 24)))]

section

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {k : H2Q3NGObj C x hp}

/-- `2^{n_f}` bound of the unit sizes, extended by zero. -/
def KRnn (σ : KRSem k) (f : ℕ) : ℕ := if h : f < k.o.F then ((k.o.G.fam σ.τ).U ⟨f, h⟩).n else 0

/-- The room of the first `j` option lists. -/
def KRSumB (σ : KRSem k) (j : ℕ) : ℕ := ∑ f ∈ Finset.range j, 2*(1+2^(KRnn σ f))

/-- The facts about one option list. -/
def KRProps (σ : KRSem k) (f : Fin k.o.F) (l : List (List ℤ)) : Prop :=
  l.Nodup ∧ (∀ kw ∈ l, kw.length = 2) ∧ l.length ≤ 1+2^((σ.U f).n) ∧
  ∀ kw, kw ∈ l ↔ H2Q3NOptW (σ.A f) (σ.ρ f) (σ.p f) (σ.ω f) kw

/-- Item `f` is stored at `ptr` and entered in the table at `tab`. -/
def KRItem (μ : ℕ → ℤ) (r : Set ℤ) (tab f ptr : ℕ) (l : List (List ℤ)) : Prop :=
  Seg μ (tab+2*f) [(ptr : ℤ), ((l.length : ℕ) : ℤ)] ∧ Seg μ ptr l.flatten ∧
    oracleLightDenseSpan r ptr (l.length*2) ∧ ((tab+2*f : ℕ) : ℤ) ∈ r ∧ ((tab+2*f+1 : ℕ) : ℤ) ∈ r

/-- The loop invariant after `j` units, with the option lists `ls` (the registers `1, 4, 8, 13, 14,
15, 20, 21` hold `g, ws, F, a, τ, code, u, tab`). -/
def KRInv (σ : KRSem k) (t0 : SlSt) (g ws a u tab out0 wsEnd : ℕ) (ls : ℕ → List (List ℤ))
    (j : ℕ) (t : SlSt) : Prop :=
  t.ρ 24 = j ∧ t.ρ 1 = g ∧ t.ρ 4 = ws ∧ t.ρ 8 = k.o.F ∧ t.ρ 13 = a ∧ t.ρ 14 = σ.τ.val ∧
    t.ρ 15 = σ.code ∧ t.ρ 20 = u ∧ t.ρ 21 = tab ∧
    t.ρ 22 = out0+2*∑ f ∈ Finset.range j, (ls f).length ∧
    (∀ y, (y < u ∨ wsEnd ≤ y) → t.μ y = t0.μ y) ∧ t0.r ⊆ t.r ∧
    ∀ f : Fin k.o.F, f.val < j → KRProps σ f (ls f.val) ∧
      KRItem t.μ t.r tab f.val (out0+2*∑ f' ∈ Finset.range f.val, (ls f').length) (ls f.val)

theorem h2q3nkr_uw_mono {n s : ℕ} (L : ℕ) (h : n ≤ s) : h2Q3SUnitWord n L ≤ h2Q3SUnitWord s L := by
  unfold h2Q3SUnitWord
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- The static facts of the unit loop (about the state `t0` after the digits). -/
structure KRStat (lim : Limits) (σ : KRSem k) (t0 : SlSt) (g top ws a u tab out0 wsEnd : ℕ) : Prop where
  glob : H2Q3SGlobAt C k.o.G k.o.sel k.o.NC t0.μ t0.r g top
  hsp : wsEnd ≤ lim.space
  htop : top ≤ u
  code_lt : σ.code < k.o.NC
  dig : ∀ (f : Fin k.o.F) (e : Fin ((k.o.G.fam σ.τ).L+1)),
    t0.μ (ws+f.val*((k.o.G.fam σ.τ).L+1)+e.val) = ((h2Q3ClsOf (k.o.G.fam σ.τ) σ.code f e : ℕ) : ℤ)
  digIn : H2Q3SIn t0.r 0 top ws (k.o.F*((k.o.G.fam σ.τ).L+1))
  hS : Std lim
  w1 : ((h2Q3SUnitWord (h2QSites x hp) (k.o.G.fam σ.τ).L : ℕ) : ℤ) ≤ lim.word
  w2 : ((h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) (k.o.G.fam σ.τ).L : ℕ) : ℤ) ≤ lim.word
  hn : ∀ f, ((k.o.G.fam σ.τ).U f).n ≤ h2QSites x hp
  w3 : ((∑ f : Fin k.o.F, (((k.o.G.fam σ.τ).U f).n+1) : ℕ) : ℤ) ≤ lim.word
  desc : ∀ f : Fin k.o.F, t0.μ (a+(4+(f.val+f.val))) = (h2Q3WordCode (σ.ω f) : ℤ) ∧
    ((a+(4+(f.val+f.val)) : ℕ) : ℤ) ∈ t0.r ∧ a+(4+(f.val+f.val)) < ws
  hu : u = ws+k.o.F*((k.o.G.fam σ.τ).L+1)
  htab : tab = u+11+3*((k.o.G.fam σ.τ).L+1)
  hout0 : out0 = tab+(k.o.F+k.o.F)
  hcap : out0+KRSumB σ k.o.F+(h2QSites x hp+(k.o.G.fam σ.τ).L+8) ≤ wsEnd

theorem h2q3nkr_sum_le (σ : KRSem k) (ls : ℕ → List (List ℤ)) (j : ℕ)
    (h : ∀ f : Fin k.o.F, f.val < j → (ls f.val).length ≤ 1+2^((σ.U f).n)) (hj : j ≤ k.o.F) :
    2*∑ f ∈ Finset.range j, (ls f).length ≤ KRSumB σ j := by
  unfold KRSumB
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun f hf => ?_
  have hf' := Finset.mem_range.1 hf
  have := h ⟨f, by omega⟩ hf'
  simp only at this
  have e : KRnn σ f = (σ.U ⟨f, by omega⟩).n := by simp [KRnn, dif_pos (show f < k.o.F by omega)]
  rw [e]; omega

theorem h2q3nkr_sumB_mono (σ : KRSem k) {j j' : ℕ} (h : j ≤ j') : KRSumB σ j ≤ KRSumB σ j' :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

theorem h2q3nkr_sumB_succ (σ : KRSem k) (j : ℕ) :
    KRSumB σ (j+1) = KRSumB σ j + 2*(1+2^(KRnn σ j)) := Finset.sum_range_succ _ _

theorem h2q3nkr_flatten_len (l : List (List ℤ)) (h : ∀ kw ∈ l, kw.length = 2) :
    l.flatten.length = 2*l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    rw [h a (by simp), ih (fun kw hk => h kw (by simp [hk]))]; ring

theorem h2q3nkr_item_pres {μ μ' : ℕ → ℤ} {r r' : Set ℤ} {tab f ptr : ℕ} {l : List (List ℤ)}
    (h : KRItem μ r tab f ptr l) (hw : ∀ kw ∈ l, kw.length = 2) (hr : r ⊆ r')
    (h1 : μ' (tab+2*f) = μ (tab+2*f)) (h2 : μ' (tab+2*f+1) = μ (tab+2*f+1))
    (h3 : ∀ z, ptr ≤ z → z < ptr+2*l.length → μ' z = μ z) : KRItem μ' r' tab f ptr l := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h
  refine ⟨?_, ?_, h2q3_dense_mono hr a3, hr a4, hr a5⟩
  · intro i hi
    have hi' : i < 2 := by simpa using hi
    have := a1 i hi
    interval_cases i
    · simpa [h1] using this
    · simpa [h2] using this
  · refine a2.congr fun i hi => ?_
    rw [h2q3nkr_flatten_len l hw] at hi
    exact h3 _ (by omega) (by omega)

theorem h2q3nkr_ctx_mono {U : UnitSpec} {Ac : UnitAct U} {ρ : Fin (U.L+1) → ℕ} {μ : ℕ → ℤ}
    {r r' : Set ℤ} {u top : ℕ} (h : H2Q3SCtxAt U Ac ρ μ r u top) (hr : r ⊆ r') :
    H2Q3SCtxAt U Ac ρ μ r' u top := by
  obtain ⟨catJ, catL, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨catJ, catL, h1, h2q3s7c_in_mono h2 hr le_rfl, h3, h2q3s7c_in_mono h4 hr le_rfl, h5, h6,
    h2q3s7c_in_mono h7 hr le_rfl, h8⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKRIt1` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K2 `krec` (h2q3nkr_): one unit, the `ctx` call and the owner word
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ} {C : MixCert} {x : OracleInst} [NeZero x.p]
  {hp : 0 < x.p} {kk : H2Q3NGObj C x hp}

theorem h2q3nkr_it1 (hB : (B : ℤ) ≤ lim.word) (hBsp : lim.space ≤ B) {c7a : ℕ} {A : H2Q3NKAddr}
    (Hs : H2Q3SClassSpec C c7a A.toS P) (σ : KRSem kk) (t0 : SlSt)
    (g top ws a u tab out0 wsEnd : ℕ) (hst : KRStat lim σ t0 g top ws a u tab out0 wsEnd)
    (ls : ℕ → List (List ℤ)) (j : ℕ) (hj : j < kk.o.F) (t : SlSt)
    (hI : KRInv σ t0 g ws a u tab out0 wsEnd ls j t) (hd5 : d+5 ≤ lim.depth) (r1 : Set ℤ)
    (hr1 : t.r ⊆ r1) :
    IEnds lim P d ((.call A.ctx [v 1, v 14, v 15, v 24, v 20, v 22, v 4] 23 ;; .set 23 (k 0)) ;;
      smStmt h2q3nkrB2) t.σ r1
      (c7a*((kk.o.F+1)*((kk.o.G.fam σ.τ).L+2)+(((kk.o.G.fam σ.τ).U ⟨j, hj⟩).n+
        ((kk.o.G.fam σ.τ).U ⟨j, hj⟩).L+2)^3)+60) fun σ' r' =>
      ∃ t2 : SlSt, σ' = t2.σ ∧ t2.r ⊆ r' ∧ t.r ⊆ t2.r ∧
        (∀ i, i ≠ 23 → i ≠ 25 → t2.ρ i = t.ρ i) ∧ t2.ρ 25 = h2Q3WordCode (σ.ω ⟨j, hj⟩) ∧
        (∀ z, (z < u ∨ tab ≤ z) → (z < t.ρ 22 ∨ t.ρ 22+(σ.U ⟨j, hj⟩).n+(σ.U ⟨j, hj⟩).L+8 ≤ z) →
          t2.μ z = t.μ z) ∧
        H2Q3SCtxAt (σ.U ⟨j, hj⟩) (σ.A ⟨j, hj⟩) (σ.ρ ⟨j, hj⟩) t2.μ t2.r u tab ∧
        H2Q3SBnd (σ.U ⟨j, hj⟩) (σ.A ⟨j, hj⟩) (σ.ρ ⟨j, hj⟩) := by
  obtain ⟨i24, i1, i4, i8, i13, i14, i15, i20, i21, i22, hμ, hr0, hitems⟩ := hI
  set f : Fin kk.o.F := ⟨j, hj⟩ with hf
  have hu := hst.hu
  have htab := hst.htab
  have hout0 := hst.hout0
  have hsum := h2q3nkr_sum_le σ ls j (fun f hf => (hitems f hf).1.2.2.1) hj.le
  have hmono := h2q3nkr_sumB_mono σ (show j ≤ kk.o.F from hj.le)
  have hnS := hst.hn f
  have hn_ex : KRnn σ j = (σ.U f).n := by simp [KRnn, hf, dif_pos hj]
  have hLf : ((kk.o.G.fam σ.τ).U f).L = (kk.o.G.fam σ.τ).L := (kk.o.G.fam σ.τ).hL f
  have hcap := hst.hcap
  have htop := hst.htop
  have hsp := hst.hsp
  have hout : t.ρ 22 = out0+2*∑ f ∈ Finset.range j, (ls f).length := i22
  have hsucc := h2q3nkr_sumB_succ σ j
  have hFm := h2q3nkr_sumB_mono σ (show j+1 ≤ kk.o.F from hj)
  have hsc : t.ρ 22+((kk.o.G.fam σ.τ).U f).n+((kk.o.G.fam σ.τ).U f).L+8 ≤ wsEnd := by
    rw [hLf]; have : (σ.U f).n = ((kk.o.G.fam σ.τ).U f).n := rfl
    have := KRnn σ j; omega
  have hvals : (([v 1, v 14, v 15, v 24, v 20, v 22, v 4].map (slEv t.ρ)).map
      (fun z : ℕ => (z : ℤ))) = [(g : ℤ), (σ.τ.val : ℤ), (σ.code : ℤ), (f.val : ℤ), (u : ℤ),
        ((t.ρ 22 : ℕ) : ℤ), (ws : ℤ)] := by
    simp [slEv, i1, i14, i15, i24, i20, i4, hf]
  have hr1' : t0.r ⊆ r1 := hr0.trans hr1
  have hlow : ∀ z, z < u → t.μ z = t0.μ z := fun z hz => hμ z (Or.inl hz)
  have hG : H2Q3SGlobAt C kk.o.G kk.o.sel kk.o.NC t.μ r1 g top :=
    h2q3s7c_globAt_frame C hst.glob (fun z hz => hlow z (by omega)) hr1' le_rfl
  have hdig : ∀ (f : Fin kk.o.F) (e : Fin ((kk.o.G.fam σ.τ).L+1)),
      t.μ (ws+f.val*((kk.o.G.fam σ.τ).L+1)+e.val) = ((h2Q3ClsOf (kk.o.G.fam σ.τ) σ.code f e : ℕ) : ℤ) := by
    intro f' e
    have := h2q3_idx_lt f'.isLt e.isLt
    rw [hlow _ (by omega), hst.dig f' e]
  have hIn : H2Q3SIn r1 0 top ws (kk.o.F*((kk.o.G.fam σ.τ).L+1)) :=
    ⟨hst.digIn.1, hst.digIn.2.1, h2q3_dense_mono hr1' hst.digIn.2.2⟩
  have hctx := h2q3nkr_ctx_call (A := A) Hs σ t.μ r1 g top ws hG (by omega) hst.code_lt hdig hIn
    hst.hS (by omega) hst.w1 hst.w2 hst.hn hst.w3 f u (t.ρ 22) (by omega)
    (by unfold h2Q3SCtxW; omega) (by omega)
  have hcall := h2q3nkr_call_zero hB A.ctx [v 1, v 14, v 15, v 24, v 20, v 22, v 4] 23 t r1
    (by simp [slRok]) (by omega) (d := d) (T' := c7a*((kk.o.F+1)*((kk.o.G.fam σ.τ).L+2)+
      (((kk.o.G.fam σ.τ).U f).n+((kk.o.G.fam σ.τ).U f).L+2)^3)) (R := _) (by rw [hvals]; exact hctx)
  refine (h2q3nku_seq (T1 := (([v 1, v 14, v 15, v 24, v 20, v 22, v 4].map Expr.cost).sum+2+
    c7a*((kk.o.F+1)*((kk.o.G.fam σ.τ).L+2)+
      (((kk.o.G.fam σ.τ).U f).n+((kk.o.G.fam σ.τ).U f).L+2)^3)+2)) (T2 := 20) hcall ?_).mono
    (by simp [Expr.cost]; omega) (fun _ _ h => h)
  rintro σ' r' ⟨ret, μ1, ⟨hsame, hrr, hctxat, hbnd⟩, rfl⟩
  set t1 : SlSt := ⟨Function.update t.ρ 23 0, μ1, r'⟩ with ht1
  have hd0 := hst.desc f
  have hμ1 : ∀ z, z < u → μ1 z = t0.μ z := fun z hz => by
    rw [hsame z ⟨Or.inl hz, Or.inl (by omega)⟩]; exact hlow z hz
  have hd1 : t1.μ (a+(4+(f.val+f.val))) = (h2Q3WordCode (σ.ω f) : ℤ) := by
    rw [ht1]; simp only; rw [hμ1 _ (by omega)]; exact hd0.1
  have hok : smOk h2q3nkuE0 lim P d B h2q3nkrB2 t1 := by
    simp only [h2q3nkrB2, smOk, Sm.ok, slRok, slEv, ht1, Function.update_apply, Nat.reduceEqDiff,
      reduceIte, i13, i24, and_true, add_zero, hd1, Int.toNat_natCast]
    have hd1' : μ1 (a+(4+(j+j))) = (h2Q3WordCode (σ.ω f) : ℤ) := hd1
    have := hd0.2.2
    have hwsE : ws ≤ lim.space := by omega
    and_intros <;> first | trivial | omega | exact hrr (hr1 (hr0 hd0.2.1)) | (rw [hd1']; positivity)
  refine ((smIEnds h2q3nkuE0 hB h2q3nkrB2 t1 r' le_rfl hok).mono (by
    simp [smCost, h2q3nkrB2, Sm.cost, Expr.cost]) ?_)
  rintro σ'' r'' ⟨rfl, hr''⟩
  have hhd : μ1 (a+(4+(j+j))) = (h2Q3WordCode (σ.ω f) : ℤ) := hd1
  refine ⟨_, rfl, hr'', hr1.trans hrr, ?_, ?_, ?_, ?_, ?_⟩
  · intro i h23 h25
    simp [smRun, h2q3nkrB2, Sm.step_ld', ht1, Function.update_apply, h23, h25]
  · simp [smRun, h2q3nkrB2, Sm.step_ld', ht1, Function.update_apply, slEv, i13, i24, hhd]
  · intro z hz1 hz2
    simp only [smRun, h2q3nkrB2, Sm.step_ld']
    refine hsame z ⟨?_, ?_⟩
    · rcases hz1 with h | h
      · exact Or.inl h
      · exact Or.inr (by unfold h2Q3SCtxW; omega)
    · rcases hz2 with h | h
      · exact Or.inl h
      · exact Or.inr (by simpa only [Nat.add_assoc] using h)
  · simp only [smRun, h2q3nkrB2, Sm.step_ld']
    have e : u+h2Q3SCtxW (kk.o.G.fam σ.τ).L = tab := by unfold h2Q3SCtxW; omega
    rw [← e]
    exact hctxat
  · exact hbnd

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKRIt2` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K2 `krec` (h2q3nkr_): one unit, the `kunit` call and the table entry
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ} {C : MixCert} {x : OracleInst} [NeZero x.p]
  {hp : 0 < x.p} {kk : H2Q3NGObj C x hp}

set_option maxHeartbeats 4000000 in
theorem h2q3nkr_it2 (hB : (B : ℤ) ≤ lim.word) (hBsp : lim.space ≤ B) {c1 : ℕ} {A : H2Q3NKAddr}
    (Hk : H2Q3NKunitSpec c1 A P) (σ : KRSem kk) (t0 : SlSt)
    (g top ws a u tab out0 wsEnd : ℕ) (hst : KRStat lim σ t0 g top ws a u tab out0 wsEnd)
    (ls : ℕ → List (List ℤ)) (j : ℕ) (hj : j < kk.o.F) (t : SlSt)
    (hI : KRInv σ t0 g ws a u tab out0 wsEnd ls j t) (hd5 : d+5 ≤ lim.depth)
    (t2 : SlSt) (h2ρ : ∀ i, i ≠ 23 → i ≠ 25 → t2.ρ i = t.ρ i)
    (h25 : t2.ρ 25 = h2Q3WordCode (σ.ω ⟨j, hj⟩))
    (hμ2 : ∀ z, (z < u ∨ tab ≤ z) →
      (z < t.ρ 22 ∨ t.ρ 22+(σ.U ⟨j, hj⟩).n+(σ.U ⟨j, hj⟩).L+8 ≤ z) → t2.μ z = t.μ z)
    (hrt : t.r ⊆ t2.r)
    (hctx : H2Q3SCtxAt (σ.U ⟨j, hj⟩) (σ.A ⟨j, hj⟩) (σ.ρ ⟨j, hj⟩) t2.μ t2.r u tab)
    (hbnd : H2Q3SBnd (σ.U ⟨j, hj⟩) (σ.A ⟨j, hj⟩) (σ.ρ ⟨j, hj⟩)) (r2 : Set ℤ) (hr2 : t2.r ⊆ r2) :
    IEnds lim P d (.call A.kunit [v 20, v 25, v 22] 26 ;;
      smStmt h2q3nkrB4) t2.σ r2
      (c1*((2^((σ.U ⟨j, hj⟩).n)+1)*((σ.U ⟨j, hj⟩).n+1)*((σ.U ⟨j, hj⟩).L+2))+60) fun σ' r' =>
      ∃ (t' : SlSt) (ls' : ℕ → List (List ℤ)), t'.ρ 24 = j ∧
        KRInv σ t0 g ws a u tab out0 wsEnd ls' (j+1) { t' with ρ := Function.update t'.ρ 24 (j+1) } ∧
        (∀ i, i ≠ 22 → i ≠ 23 → i ≠ 25 → i ≠ 26 → t'.ρ i = t.ρ i) ∧
        σ' = t'.σ ∧ t'.r ⊆ r' := by
  obtain ⟨i24, i1, i4, i8, i13, i14, i15, i20, i21, i22, hμ, hr0, hitems⟩ := hI
  set f : Fin kk.o.F := ⟨j, hj⟩ with hf
  have hu := hst.hu
  have htab := hst.htab
  have hout0 := hst.hout0
  have hcap := hst.hcap
  have htop := hst.htop
  have hsp := hst.hsp
  have hsum := h2q3nkr_sum_le σ ls j (fun f hf => (hitems f hf).1.2.2.1) hj.le
  have hnS : (σ.U f).n ≤ h2QSites x hp := hst.hn f
  have hn_ex : KRnn σ j = (σ.U f).n := by simp [KRnn, hf, dif_pos hj]
  have hLf : ((kk.o.G.fam σ.τ).U f).L = (kk.o.G.fam σ.τ).L := (kk.o.G.fam σ.τ).hL f
  have hsucc := h2q3nkr_sumB_succ σ j
  rw [hn_ex] at hsucc
  have hFm := h2q3nkr_sumB_mono σ (show j+1 ≤ kk.o.F from hj)
  have hout : t.ρ 22 = out0+2*∑ f ∈ Finset.range j, (ls f).length := i22
  have e20 : t2.ρ 20 = u := by rw [h2ρ 20 (by omega) (by omega), i20]
  have e22 : t2.ρ 22 = t.ρ 22 := h2ρ 22 (by omega) (by omega)
  have hvals : (([v 20, v 25, v 22].map (slEv t2.ρ)).map (fun z : ℕ => (z : ℤ))) =
      [(u : ℤ), (h2Q3WordCode (σ.ω f) : ℤ), ((t.ρ 22 : ℕ) : ℤ)] := by
    simp [slEv, e20, h25, e22, hf]
  have hword : ((h2Q3SUnitWord (σ.U f).n (σ.U f).L : ℕ) : ℤ) ≤ lim.word := by
    have e : (σ.U f).L = (kk.o.G.fam σ.τ).L := hLf
    rw [e]
    exact le_trans (by exact_mod_cast h2q3nkr_uw_mono _ hnS) hst.w1
  have h1 : t.ρ 22 ≤ lim.space := by omega
  have hb1 : t.ρ 22 + 2*(1+2^(σ.U f).n) ≤ out0 + KRSumB σ (j+1) := by omega
  have hb2 : out0 + KRSumB σ (j+1) ≤ wsEnd := by
    have := Nat.zero_le (h2QSites x hp+(kk.o.G.fam σ.τ).L+8); omega
  have h2 : t.ρ 22 + 2*(1+2^(σ.U f).n) ≤ lim.space := by omega
  have hkun := Hk lim (d+1) (σ.U f) (σ.A f) (σ.ρ f) (σ.p f) (σ.ω f) t2.μ r2 u tab (t.ρ 22)
    (σ.U f).n (h2q3nkr_ctx_mono hctx hr2) hbnd (σ.er f) (by omega) le_rfl
    h2 hst.hS (by omega) hword
  have hcall := h2q3nkr_call_nat hB A.kunit [v 20, v 25, v 22] 26 t2 r2 (by simp [slRok]) (d := d) (by omega)
    (T' := c1*((2^((σ.U f).n)+1)*((σ.U f).n+1)*((σ.U f).L+2))) (R := _)
    (by rw [hvals]; exact hkun) (by
      rintro ret μ' r' ⟨l, rfl, -⟩; positivity)
  refine (h2q3nku_seq (T1 := ([v 20, v 25, v 22].map Expr.cost).sum+2+
    c1*((2^((σ.U f).n)+1)*((σ.U f).n+1)*((σ.U f).L+2))) (T2 := 40) hcall ?_).mono
    (by simp [Expr.cost]; omega) (fun _ _ h => h)
  rintro σ' r3 ⟨ret, μ3, ⟨l, rfl, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8⟩, rfl⟩
  simp only [Int.toNat_natCast]
  have hL' : (σ.U f).L = (kk.o.G.fam σ.τ).L := hLf
  have hsc : t.ρ 22+(σ.U f).n+(σ.U f).L+8 ≤ wsEnd := by
    omega
  have hbl : t.ρ 22 + 2*l.length ≤ wsEnd := by omega
  set t3 : SlSt := ⟨Function.update t2.ρ 26 l.length, μ3, r3⟩ with ht3
  have r21 : t3.ρ 21 = tab := by simp [ht3, Function.update_apply, h2ρ 21 (by omega) (by omega), i21]
  have r24 : t3.ρ 24 = j := by simp [ht3, Function.update_apply, h2ρ 24 (by omega) (by omega), i24]
  have r22 : t3.ρ 22 = t.ρ 22 := by simp [ht3, Function.update_apply, h2ρ 22 (by omega) (by omega)]
  have r26 : t3.ρ 26 = l.length := by simp [ht3]
  have hok : smOk h2q3nkuE0 lim P d B h2q3nkrB4 t3 := by
    simp only [h2q3nkrB4, smOk, Sm.ok, Sm.step_st_nku, Sm.step_set', slRok, slEv, r21, r24, r22, r26,
      Function.update_apply, Nat.reduceEqDiff, reduceIte, and_true, add_zero]
    and_intros <;> first | trivial | omega
  refine (smIEnds h2q3nkuE0 hB h2q3nkrB4 t3 r3 le_rfl hok).mono
    (by simp [smCost, h2q3nkrB4, Sm.cost, Expr.cost]) ?_
  rintro σ'' r'' ⟨rfl, hr''⟩
  have hrun : smRun h2q3nkuE0 h2q3nkrB4 t3 =
      ⟨Function.update t3.ρ 22 (t.ρ 22+(l.length+l.length)),
        Function.update (Function.update μ3 (tab+(j+j)) ((t.ρ 22 : ℕ) : ℤ)) (tab+((j+j)+1))
          ((l.length : ℕ) : ℤ),
        insert ((tab+((j+j)+1) : ℕ) : ℤ) (insert ((tab+(j+j) : ℕ) : ℤ) r3)⟩ := by
    simp only [smRun, h2q3nkrB4, Sm.step_st_nku, Sm.step_set', slEv, r21, r24, r22, r26]
    rfl
  have hρ : ∀ i, i ≠ 22 → i ≠ 23 → i ≠ 25 → i ≠ 26 →
      (smRun h2q3nkuE0 h2q3nkrB4 t3).ρ i = t.ρ i := by
    intro i h22 h23 h25 h26
    rw [hrun]; simp [ht3, Function.update_apply, h22, h26, h2ρ i h23 h25]
  have hsub : t0.r ⊆ (smRun h2q3nkuE0 h2q3nkrB4 t3).r := by
    rw [hrun]
    exact hr0.trans (hrt.trans (hr2.trans (hl6.trans (Set.subset_insert _ _ |>.trans
      (Set.subset_insert _ _)))))
  generalize smRun h2q3nkuE0 h2q3nkrB4 t3 = t' at hrun hρ hsub hr'' ⊢
  refine ⟨t', Function.update ls j l, ?_, ?_, hρ, rfl, hr''⟩
  · rw [hρ 24 (by omega) (by omega) (by omega) (by omega), i24]
  have hμ3 : ∀ y, (y < t.ρ 22 ∨ t.ρ 22+2*l.length ≤ y) → μ3 y = t2.μ y := fun y hy => hl5 y hy
  have hZa : ∀ y, y ≠ tab+(j+j) → y ≠ tab+((j+j)+1) → t'.μ y = μ3 y := by
    intro y h1 h2; rw [hrun]; simp [Function.update_apply, h1, h2]
  have hZ0 : t'.μ (tab+(j+j)) = ((t.ρ 22 : ℕ) : ℤ) := by
    rw [hrun]; simp [Function.update_apply]
  have hZ1 : t'.μ (tab+((j+j)+1)) = ((l.length : ℕ) : ℤ) := by
    rw [hrun]; simp [Function.update_apply]
  have hr' : t'.r = insert ((tab+((j+j)+1) : ℕ) : ℤ) (insert ((tab+(j+j) : ℕ) : ℤ) r3) := by
    rw [hrun]
  have hρ22 : t'.ρ 22 = t.ρ 22+(l.length+l.length) := by rw [hrun]; simp
  have hlow : ∀ y, y < tab+(j+j+1)+1 → u ≤ y → tab+(j+j+1) < wsEnd := by
    intro y _ _; omega
  have hsum' : ∑ f ∈ Finset.range j, (Function.update ls j l f).length =
      ∑ f ∈ Finset.range j, (ls f).length :=
    Finset.sum_congr rfl fun f hf => by
      rw [Function.update_of_ne (by have := Finset.mem_range.1 hf; omega)]
  have hsumS : ∑ f ∈ Finset.range (j+1), (Function.update ls j l f).length =
      ∑ f ∈ Finset.range j, (ls f).length + l.length := by
    rw [Finset.sum_range_succ, hsum']; simp
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsub, ?_⟩
  · show Function.update t'.ρ 24 (j+1) 1 = _
    rw [Function.update_of_ne (by omega), hρ 1 (by omega) (by omega) (by omega) (by omega), i1]
  · show Function.update t'.ρ 24 (j+1) 4 = _
    rw [Function.update_of_ne (by omega), hρ 4 (by omega) (by omega) (by omega) (by omega), i4]
  · show Function.update t'.ρ 24 (j+1) 8 = _
    rw [Function.update_of_ne (by omega), hρ 8 (by omega) (by omega) (by omega) (by omega), i8]
  · show Function.update t'.ρ 24 (j+1) 13 = _
    rw [Function.update_of_ne (by omega), hρ 13 (by omega) (by omega) (by omega) (by omega), i13]
  · show Function.update t'.ρ 24 (j+1) 14 = _
    rw [Function.update_of_ne (by omega), hρ 14 (by omega) (by omega) (by omega) (by omega), i14]
  · show Function.update t'.ρ 24 (j+1) 15 = _
    rw [Function.update_of_ne (by omega), hρ 15 (by omega) (by omega) (by omega) (by omega), i15]
  · show Function.update t'.ρ 24 (j+1) 20 = _
    rw [Function.update_of_ne (by omega), hρ 20 (by omega) (by omega) (by omega) (by omega), i20]
  · show Function.update t'.ρ 24 (j+1) 21 = _
    rw [Function.update_of_ne (by omega), hρ 21 (by omega) (by omega) (by omega) (by omega), i21]
  · show Function.update t'.ρ 24 (j+1) 22 =
      out0+2*∑ f ∈ Finset.range (j+1), (Function.update ls j l f).length
    rw [Function.update_of_ne (by omega), hρ22, hsumS, hout]; ring
  · intro y hy
    have hne1 : y ≠ tab+(j+j) := by omega
    have hne2 : y ≠ tab+((j+j)+1) := by omega
    show t'.μ y = t0.μ y
    rw [hZa y hne1 hne2, hμ3 y (by omega), hμ2 y (by omega) (by omega), hμ y hy]
  · intro f' hf'
    have hkeep : ∀ z, tab ≤ z → z < t.ρ 22 → (z < tab+(j+j) ∨ out0 ≤ z) → t'.μ z = t.μ z := by
      intro z h1 h2 h3
      rw [hZa z (by omega) (by omega), hμ3 z (by omega), hμ2 z (by omega) (by omega)]
    have hsub3 : t.r ⊆ t'.r := by
      rw [hr']
      exact hrt.trans (hr2.trans (hl6.trans ((Set.subset_insert _ _).trans (Set.subset_insert _ _))))
    rcases Nat.lt_or_ge f'.val j with hlt | hge
    · have hls : Function.update ls j l f'.val = ls f'.val := Function.update_of_ne (by omega) _ _
      have hS : ∑ f'' ∈ Finset.range f'.val, (Function.update ls j l f'').length =
          ∑ f'' ∈ Finset.range f'.val, (ls f'').length :=
        Finset.sum_congr rfl fun f'' hf'' => by
          rw [Function.update_of_ne (by have := Finset.mem_range.1 hf''; omega)]
      obtain ⟨hpr, hit⟩ := hitems f' hlt
      rw [hls, hS]
      refine ⟨hpr, ?_⟩
      have hle : out0+2*∑ f'' ∈ Finset.range f'.val, (ls f'').length + 2*(ls f'.val).length ≤
          t.ρ 22 := by
        have h1 : ∑ f'' ∈ Finset.range (f'.val+1), (ls f'').length ≤
            ∑ f'' ∈ Finset.range j, (ls f'').length :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
        rw [Finset.sum_range_succ] at h1
        omega
      have hge' : out0 ≤ out0+2*∑ f'' ∈ Finset.range f'.val, (ls f'').length := by omega
      refine h2q3nkr_item_pres hit hpr.2.1 hsub3 ?_ ?_ ?_
      · exact hkeep _ (by omega) (by omega) (Or.inl (by omega))
      · exact hkeep _ (by omega) (by omega) (Or.inl (by omega))
      · intro z h1 h2; exact hkeep z (by omega) (by omega) (Or.inr (by omega))
    · have hfj : f'.val = j := by omega
      have hf'f : f' = f := Fin.ext hfj
      subst hf'f
      show KRProps σ f (Function.update ls j l j) ∧ KRItem t'.μ t'.r tab j
        (out0+2*∑ f'' ∈ Finset.range j, (Function.update ls j l f'').length) (Function.update ls j l j)
      rw [Function.update_self, hsum', ← hout]
      refine ⟨⟨hl2, hl4, hl1, hl3⟩, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi
        have hi' : i < 2 := by simpa using hi
        interval_cases i
        · have e : tab+2*j+0 = tab+(j+j) := by omega
          rw [e, hZ0]; rfl
        · have e : tab+2*j+1 = tab+((j+j)+1) := by omega
          rw [e, hZ1]; rfl
      · intro i hi
        rw [h2q3nkr_flatten_len l hl4] at hi
        rw [hZa _ (by omega) (by omega)]
        exact hl8 i (by rw [h2q3nkr_flatten_len l hl4]; exact hi)
      · have h7' : oracleLightDenseSpan t'.r (t.ρ 22 : ℕ) ((2*l.length : ℕ) : ℤ) := by
          rw [hr']
          exact fun i h0 hi => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hl7 i h0 hi))
        intro i h0 hi
        exact h7' i h0 (by push_cast at hi ⊢; linarith)
      · rw [hr', show tab+2*j = tab+(j+j) by omega]
        exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      · rw [hr', show tab+2*j+1 = tab+((j+j)+1) by omega]
        exact Set.mem_insert _ _

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKRLoop` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K2 `krec` (h2q3nkr_): the loop over the units
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ} {C : MixCert} {x : OracleInst} [NeZero x.p]
  {hp : 0 < x.p} {kk : H2Q3NGObj C x hp}

/-- The time of round `j` of the unit loop. -/
def KRcost (σ : KRSem kk) (c7a c1 : ℕ) (j : ℕ) : ℕ :=
  if h : j < kk.o.F then
    c7a*((kk.o.F+1)*((kk.o.G.fam σ.τ).L+2)+(((kk.o.G.fam σ.τ).U ⟨j, h⟩).n+
      ((kk.o.G.fam σ.τ).U ⟨j, h⟩).L+2)^3) +
    c1*((2^((σ.U ⟨j, h⟩).n)+1)*((σ.U ⟨j, h⟩).n+1)*((σ.U ⟨j, h⟩).L+2)) + 120
  else 0

theorem h2q3nkr_loop (hB : (B : ℤ) ≤ lim.word) (hBsp : lim.space ≤ B) {c7a c1 : ℕ}
    {A : H2Q3NKAddr} (Hs : H2Q3SClassSpec C c7a A.toS P) (Hk : H2Q3NKunitSpec c1 A P)
    (σ : KRSem kk) (t0 : SlSt) (g top ws a u tab out0 wsEnd : ℕ)
    (hst : KRStat lim σ t0 g top ws a u tab out0 wsEnd) (hd5 : d+5 ≤ lim.depth)
    (e1 : t0.ρ 1 = g) (e4 : t0.ρ 4 = ws) (e8 : t0.ρ 8 = kk.o.F) (e13 : t0.ρ 13 = a)
    (e14 : t0.ρ 14 = σ.τ.val) (e15 : t0.ρ 15 = σ.code) (e20 : t0.ρ 20 = u) (e21 : t0.ρ 21 = tab)
    (e22 : t0.ρ 22 = out0) (r0 : Set ℤ) (hr0 : t0.r ⊆ r0) :
    IEnds lim P d (Stmt.for 24 (v 8) (h2q3nkrBody A)) t0.σ r0
      ((∑ j ∈ Finset.range kk.o.F, ((v 8).cost+KRcost σ c7a c1 j+7))+(v 8).cost+5)
      fun σ' r' => ∃ t, (∃ ls, KRInv σ t0 g ws a u tab out0 wsEnd ls kk.o.F t ∧
        (∀ i, i ≠ 22 → i ≠ 23 → i ≠ 24 → i ≠ 25 → i ≠ 26 → t.ρ i = t0.ρ i)) ∧ σ' = t.σ ∧
        t.r ⊆ r' := by
  have hsp := hst.hsp
  have hu := hst.hu
  have htab := hst.htab
  have hout0 := hst.hout0
  have hcap := hst.hcap
  refine h2q3nkr_for hB 24 (v 8) kk.o.F (h2q3nkrBody A) t0 r0 hr0
    (fun j t => ∃ ls, KRInv σ t0 g ws a u tab out0 wsEnd ls j t ∧
      ∀ i, i ≠ 22 → i ≠ 23 → i ≠ 24 → i ≠ 25 → i ≠ 26 → t.ρ i = t0.ρ i)
    (fun j t' => ∃ ls', t'.ρ 24 = j ∧
      KRInv σ t0 g ws a u tab out0 wsEnd ls' (j+1) { t' with ρ := Function.update t'.ρ 24 (j+1) } ∧
      ∀ i, i ≠ 22 → i ≠ 23 → i ≠ 24 → i ≠ 25 → i ≠ 26 → t'.ρ i = t0.ρ i)
    (KRcost σ c7a c1) ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨fun _ => [], ?_, fun i _ _ h24 _ _ => by simp [Function.update_apply, h24]⟩
    refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun y _ => rfl, Set.Subset.refl _, ?_⟩
    · simpa [Function.update_apply] using e1
    · simpa [Function.update_apply] using e4
    · simpa [Function.update_apply] using e8
    · simpa [Function.update_apply] using e13
    · simpa [Function.update_apply] using e14
    · simpa [Function.update_apply] using e15
    · simpa [Function.update_apply] using e20
    · simpa [Function.update_apply] using e21
    · simpa [Function.update_apply] using e22
    · intro f hf; omega
  · rintro j t ⟨ls, hI, hk⟩; exact hI.1
  · rintro j hj t ⟨ls, hI, hk⟩ r1 hr1
    have hj' : j < kk.o.F := hj
    have h1 := h2q3nkr_it1 (d := d) hB hBsp Hs σ t0 g top ws a u tab out0 wsEnd hst ls j hj' t hI hd5 r1 hr1
    refine (h2q3nku_seq (Q := fun σ' r' => ∃ (t' : SlSt) (ls' : ℕ → List (List ℤ)), t'.ρ 24 = j ∧
        KRInv σ t0 g ws a u tab out0 wsEnd ls' (j+1) { t' with ρ := Function.update t'.ρ 24 (j+1) } ∧
        (∀ i, i ≠ 22 → i ≠ 23 → i ≠ 25 → i ≠ 26 → t'.ρ i = t.ρ i) ∧
        σ' = t'.σ ∧ t'.r ⊆ r') (T2 := c1*((2^((σ.U ⟨j, hj'⟩).n)+1)*((σ.U ⟨j, hj'⟩).n+1)*
      ((σ.U ⟨j, hj'⟩).L+2))+60) h1 ?_).mono ?_ ?_
    · rintro σ' r' ⟨t2, rfl, hrt2, hrt, h2ρ, h25, hμ2, hctx, hbnd⟩
      exact h2q3nkr_it2 (d := d) hB hBsp Hk σ t0 g top ws a u tab out0 wsEnd hst ls j hj' t hI hd5
        t2 h2ρ h25 hμ2 hrt hctx hbnd r' hrt2
    · simp only [KRcost, dif_pos hj']
      omega
    · rintro σ' r' ⟨t', ls', h1, h2, h2ρ, h3, h4⟩
      refine ⟨t', ⟨ls', h1, h2, fun i a b c d e => ?_⟩, h1, h3, h4⟩
      rw [h2ρ i a b d e, hk i a b c d e]
  · rintro j t ⟨ls', h24, hI, hk⟩ _
    refine ⟨ls', hI, fun i a b c d e => ?_⟩
    show Function.update t.ρ 24 (j+1) i = _
    rw [Function.update_of_ne c]; exact hk i a b c d e
  · rintro j hj t ⟨ls, hI, hk⟩
    refine ⟨by simp [slRok], ?_⟩
    simp [slEv, hI.2.2.2.1]
  · have hF : kk.o.F ≤ lim.space := by omega
    have h1 := hst.hS.space_le
    have h2 : ((kk.o.F : ℕ) : ℤ) ≤ (lim.space : ℤ) := by exact_mod_cast hF
    linarith

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKRCopy` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K2 `krec` (h2q3nkr_): the descriptor copy
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

def h2q3nkrPC : List Sm :=
  [.st (v 5) (v 14), .st (v 5 +' k 1) (v 15), .set 29 (v 5 +' (k 2 +' (v 8 +' v 8)))]

def h2q3nkrPD : List Sm :=
  [.ld 28 (v 13 +' (k 3 +' v 27)), .st (v 5 +' (k 2 +' v 27)) (v 28)]

/-- The memory after `j` copy rounds. -/
def KRcm (μ : ℕ → ℤ) (kp a j : ℕ) : ℕ → ℤ := fun y =>
  if kp+2 ≤ y ∧ y < kp+2+j then μ (a+3+(y-(kp+2))) else μ y

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem h2q3nkr_copy_loop (hB : (B : ℤ) ≤ lim.word) (hBsp : lim.space ≤ B) (s1 : SlSt)
    (r0 : Set ℤ) (hr0 : s1.r ⊆ r0) (kp a F : ℕ) (h5 : s1.ρ 5 = kp) (h8 : s1.ρ 8 = F)
    (h13 : s1.ρ 13 = a) (hsep : a+3+(F+F) ≤ kp) (hsp : kp+2+(F+F) ≤ lim.space)
    (hlive : ∀ i < F+F, ((a+3+i : ℕ) : ℤ) ∈ s1.r) (hnn : ∀ i < F+F, 0 ≤ s1.μ (a+3+i))
    (hB5 : 5 ≤ B) (hFB : F+F ≤ B) :
    IEnds lim P d (Stmt.for 27 (v 8 +' v 8) (smStmt h2q3nkrPD)) s1.σ r0
      ((F+F)*((v 8 +' v 8).cost+20+7)+(v 8 +' v 8).cost+5) fun σ' r' =>
      ∃ t : SlSt, σ' = t.σ ∧ t.r ⊆ r' ∧ s1.r ⊆ t.r ∧ t.μ = KRcm s1.μ kp a (F+F) ∧
        (∀ i < F+F, ((kp+2+i : ℕ) : ℤ) ∈ t.r) ∧ (∀ i, i ≠ 27 → i ≠ 28 → t.ρ i = s1.ρ i) := by
  have hbody : ∀ x ∈ h2q3nkrPD, x.dest ≠ some 27 := by
    intro x hx
    simp only [h2q3nkrPD, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp [Sm.dest]
  have hn : ((F+F : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hFB) hB
  have hFF : ∀ i < F+F, a+3+i < lim.space := fun i hi => by omega
  refine (h2q3nku_for_inv (E := h2q3nkuE0) (d := d) hB 27 (v 8 +' v 8) (F+F) h2q3nkrPD s1 r0 hr0 hbody
    (fun j s => s.ρ 27 = j ∧ s.ρ 5 = kp ∧ s.ρ 8 = F ∧ s.ρ 13 = a ∧ s.μ = KRcm s1.μ kp a j ∧
      s1.r ⊆ s.r ∧ (∀ i < j, ((kp+2+i : ℕ) : ℤ) ∈ s.r) ∧ (∀ i, i ≠ 27 → i ≠ 28 → s.ρ i = s1.ρ i))
    20 ?_ ?_ ?_ ?_ ?_ hn).mono le_rfl ?_
  · refine ⟨by simp [smIter], by simp [smIter, Function.update_apply, h5], by simp [smIter, Function.update_apply, h8],
      by simp [smIter, Function.update_apply, h13], ?_, by simp [smIter], by simp, ?_⟩
    · funext y; simp [smIter, KRcm]
    · intro i h1 h2; simp [smIter, Function.update_apply, h1]
  · intro j hj s ⟨h27, h5', h8', h13', hμ, hr, hlv, hρ⟩
    have hrd : KRcm s1.μ kp a j (a+(3+j)) = s1.μ (a+(3+j)) := by
      simp only [KRcm]; rw [if_neg (by omega)]
    have hnj : 0 ≤ s1.μ (a+(3+j)) := by have := hnn j (by omega); rwa [← add_assoc]
    have hrun : smRun h2q3nkuE0 h2q3nkrPD s =
        ⟨Function.update (Function.update s.ρ 28 (s1.μ (a+(3+j))).toNat) 28 (s1.μ (a+(3+j))).toNat,
          Function.update (KRcm s1.μ kp a j) (kp+(2+j)) ((s1.μ (a+(3+j))).toNat : ℤ),
          insert ((kp+(2+j) : ℕ) : ℤ) s.r⟩ := by
      simp only [smRun, h2q3nkrPD, Sm.step_ld', Sm.step_st_nku, slEv, Function.update_apply, h27, h5',
        h13', hμ, hrd]
      simp
    rw [hrun]
    refine ⟨by simp, by simpa [Function.update_apply] using h5', by simpa [Function.update_apply] using h8',
      by simpa [Function.update_apply] using h13', ?_, ?_, ?_, ?_⟩
    · show Function.update (KRcm s1.μ kp a j) (kp+(2+j)) ((s1.μ (a+(3+j))).toNat : ℤ) =
        KRcm s1.μ kp a (j+1)
      funext y
      rw [Int.toNat_of_nonneg hnj]
      simp only [KRcm, Function.update_apply]
      by_cases h : y = kp+(2+j)
      · subst h; rw [if_pos rfl, if_pos (by omega)]; congr 1; omega
      · rw [if_neg h]
        by_cases h2 : kp+2 ≤ y ∧ y < kp+2+j
        · rw [if_pos h2, if_pos (by omega)]
        · rw [if_neg h2, if_neg (by omega)]
    · exact hr.trans (Set.subset_insert _ _)
    · intro i hi
      by_cases h : i = j
      · subst h
        show ((kp+2+i : ℕ) : ℤ) ∈ insert ((kp+(2+i) : ℕ) : ℤ) s.r
        rw [show kp+2+i = kp+(2+i) by omega]; exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (hlv i (by omega))
    · intro i h1 h2
      simp only [Function.update_apply, if_neg h1, if_neg h2]
      exact hρ i h1 h2
  · intro j hj s ⟨h27, h5', h8', h13', hμ, hr, hlv, hρ⟩
    have hrd : KRcm s1.μ kp a j (a+(3+j)) = s1.μ (a+(3+j)) := by
      simp only [KRcm]; rw [if_neg (by omega)]
    have hnj : 0 ≤ s1.μ (a+(3+j)) := by have := hnn j (by omega); rwa [← add_assoc]
    have hl : ((a+(3+j) : ℕ) : ℤ) ∈ s.r := hr (by have := hlive j (by omega); rwa [← add_assoc])
    simp only [h2q3nkrPD, smOk, Sm.ok, Sm.step_ld', Sm.step_st_nku, slRok, slEv, h27, h5', h13', hμ, hrd,
      Function.update_apply, Nat.reduceEqDiff, reduceIte, and_true, add_zero]
    and_intros <;> first | trivial | omega | exact hl | exact hnj
  · intro s
    simp [smCost, h2q3nkrPD, Sm.cost, Expr.cost]
  · intro j hj s ⟨h27, h5', h8', h13', hμ, hr, hlv, hρ⟩
    simp only [slRok, slEv, h8']
    and_intros <;> first | trivial | omega
  · rintro σ' r' ⟨s, ⟨h27, h5', h8', h13', hμ, hr, hlv, hρ⟩, rfl, hr'⟩
    exact ⟨s, rfl, hr', hr, hμ, hlv, hρ⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersSelMselCharOwn` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2Q3N_selChar`, the owner descriptor of an anchor
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

theorem h2q3nsm_ownD_iff {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3NObj C x hp) (z : Fin (h2QReqs x hp)) (β : o.D.Base)
    (c : (o.G.fam (o.tau z)).Cls) (p : ∀ f, (o.act (o.tau z) c f).Pre)
    (hpre : ∀ f, (o.act (o.tau z) c f).prefixIdx
      (o.G.qword (o.tau z) (o.D.query z) f) = some (p f))
    (ω : ∀ f, Word ((o.G.fam (o.tau z)).U f).n) :
    h2Q3NOwnD o z β = h2Q3NDescW o.F (o.D.request z) (o.tau z).val (h2Q3ClsCode _ c)
        (fun f => ((p f).val : ℤ)) (fun f => (h2Q3WordCode (ω f) : ℤ)) ↔
      (o.G.fam (o.tau z)).clsOf (o.G.qword (o.tau z) (o.D.query z)) (o.G.bw (o.tau z) β) = c ∧
      ∀ f, (o.act (o.tau z) c f).firstOwner (o.smp (o.tau z) c f) (p f)
        (o.G.qword (o.tau z) (o.D.query z) f)
        ((o.act (o.tau z) c f).rawKey (p f) (o.G.bw (o.tau z) β f)).1 = some (ω f) := by
  constructor
  · intro h
    unfold h2Q3NOwnD at h
    obtain ⟨-, -, hcode, -, hωv⟩ := h2q3nsm_descW_inj h
    have hc0 : (o.G.fam (o.tau z)).clsOf (o.G.qword (o.tau z) (o.D.query z))
        (o.G.bw (o.tau z) β) = c := by
      rw [← h2Q3S_clsOf_code_done _ ((o.G.fam (o.tau z)).clsOf (o.G.qword (o.tau z) (o.D.query z))
        (o.G.bw (o.tau z) β)), hcode, h2Q3S_clsOf_code_done]
    refine ⟨hc0, ?_⟩
    subst hc0
    intro f
    have := congrFun hωv f
    simp only [hpre f] at this
    rcases hfo : (o.act (o.tau z) _ f).firstOwner (o.smp (o.tau z) _ f) (p f)
      (o.G.qword (o.tau z) (o.D.query z) f)
      ((o.act (o.tau z) _ f).rawKey (p f) (o.G.bw (o.tau z) β f)).1 with _ | ω'
    · rw [hfo] at this; simp at this
    · rw [hfo] at this
      simp only at this
      have : ω' = ω f := h2q3s2a_code_inj _ _ (by exact_mod_cast this)
      rw [this]
  · rintro ⟨hc0, hfo⟩
    subst hc0
    unfold h2Q3NOwnD
    simp only [hpre, hfo]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersSelMselChar` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Proof of `h2Q3N_selChar`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

theorem h2Q3N_selChar_done : type_of% @h2Q3N_selChar := by
  intro C x _ hp o e mem live geo fr hgeo z c hv p hpre ω κ hκ
  classical
  let _ := o.D.fin
  let _ := o.D.ord
  obtain ⟨φ, hφ⟩ := h2q3nsm_geoEquiv o.G e mem live geo fr hgeo (o.tau z)
  constructor
  · rintro ⟨β, hβ, hown, hκβ⟩
    have hgi := (o.G.anch z β).mp hβ
    obtain ⟨hc0, hfo⟩ := (h2q3nsm_ownD_iff o z β c p hpre ω).mp hown
    intro f
    refine ⟨_, hκβ f, ?_, ?_⟩
    · refine (UnitAct.keyInc_iff _ _ (hpre f) _).mpr ?_
      have hρ : (o.G.fam (o.tau z)).clsρ c f =
          ((o.G.fam (o.tau z)).U f).profileOf (o.G.qword (o.tau z) (o.D.query z) f)
            (o.G.bw (o.tau z) β f) := by
        rw [← hc0]; funext d; rfl
      rw [hρ]
      exact ⟨(hgi.1 f).1, (hgi.1 f).2.1, (hgi.1 f).2.2, rfl⟩
    · exact hfo f
  · intro h
    choose κf hκf hsel using h
    have hreal : ∀ f, ∃ b : Word ((o.G.fam (o.tau z)).U f).n,
        ((o.G.fam (o.tau z)).U f).Inc ((o.G.fam (o.tau z)).clsρ c f)
          (o.G.qword (o.tau z) (o.D.query z) f) b ∧
          (o.act (o.tau z) c f).rawKey (p f) b = κf f := fun f =>
      (o.act (o.tau z) c f).h2q3nsm_realize _ (hv.2 f) (hpre f) (hκ f _ (hκf f)) (hsel f).1
    choose b0 hInc hRaw using hreal
    let B : o.D.I → Option (Bool × Bool) := fun s => b0 (φ.symm (e s)).1 (φ.symm (e s)).2
    have hB : ∀ f j, B (e.symm (φ ⟨f, j⟩)) = b0 f j := by
      intro f j
      have h1 : e (e.symm (φ ⟨f, j⟩)) = φ ⟨f, j⟩ := e.apply_symm_apply _
      show b0 (φ.symm (e (e.symm (φ ⟨f, j⟩)))).1 (φ.symm (e (e.symm (φ ⟨f, j⟩)))).2 = b0 f j
      rw [h1, φ.symm_apply_apply]
    have hqB : ∀ s : o.D.I, o.G.qword (o.tau z) (o.D.query z) (φ.symm (e s)).1 (φ.symm (e s)).2
        = o.D.query z s := by
      intro s
      have := (hφ (φ.symm (e s)).1 (φ.symm (e s)).2).1 (o.D.query z)
      rw [this]
      congr 1
      simp
    have hd : AlignedDescends (o.D.query z) B := by
      intro s l hs
      have h1 := (hInc (φ.symm (e s)).1).2.2.1 (φ.symm (e s)).2 l (by rw [hqB]; exact hs)
      exact h1
    have hcount : (ordinaryLeafSites B).card - (ordinaryLeafSites (o.D.query z)).card
        = o.D.anchor := by
      have hsub : ordinaryLeafSites (o.D.query z) ⊆ ordinaryLeafSites B := by
        intro s hs
        simp only [ordinaryLeafSites, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        cases h : o.D.query z s with
        | none => simp [h] at hs
        | some l => simp [hd s l h]
      rw [← Finset.card_sdiff_of_subset hsub]
      have e1 : ordinaryLeafSites B \ ordinaryLeafSites (o.D.query z) =
          Finset.univ.filter (fun s => o.D.query z s = none ∧ B s ≠ none) := by
        ext s
        simp only [ordinaryLeafSites, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
          true_and]
        cases h : o.D.query z s <;> cases h' : B s <;> simp
      rw [e1]
      rw [Finset.card_equiv (e.trans φ.symm)
        (t := Finset.univ.filter (fun a : (Σ f : Fin o.F, Fin ((o.G.fam (o.tau z)).U f).n) =>
          o.G.qword (o.tau z) (o.D.query z) a.1 a.2 = none ∧ b0 a.1 a.2 ≠ none)) ?_]
      · rw [Finset.card_filter, Fintype.sum_sigma, ← hv.1]
        apply Finset.sum_congr rfl
        intro f _
        rw [← Finset.card_filter, ← h2q3nsm_resolved_priv _ _ (hInc f)]
        unfold resolvedIn privSet
        rw [Finset.filter_filter]
      · intro s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.trans_apply]
        rw [hqB]
    have hl : (ordinaryLeafSites (alignedDescendantEquiv (o.D.query z) ⟨B, hd⟩)).card =
        o.D.anchor := (alignedDescendantEquiv_order _ ⟨B, hd⟩).trans hcount
    let k0 := alignedTargetOrderEquiv o.D.anchor
      ⟨alignedDescendantEquiv (o.D.query z) ⟨B, hd⟩, hl⟩
    let β := alignedAnchorCappedBase o.D.sites o.D.cap (o.D.query z) o.D.anchor (o.hc z) k0
    have hβB : β.val = B := by
      show ((alignedDescendantEquiv (o.D.query z)).symm
        ((alignedTargetOrderEquiv o.D.anchor).symm k0).val).val = B
      simp [k0]
    have hbw : o.G.bw (o.tau z) β = b0 := by
      funext f j; rw [(hφ f j).2 β, hβB, hB]
    refine ⟨β, ⟨k0, rfl⟩, ?_, ?_⟩
    · rw [h2q3nsm_ownD_iff o z β c p hpre ω, hbw]
      refine ⟨?_, ?_⟩
      · funext f d
        apply Fin.ext
        exact congrFun (hInc f).2.2.2 ((o.G.fam (o.tau z)).sh f d)
      · intro f; rw [hRaw f]; exact (hsel f).2
    · intro f; rw [hbw, hRaw f]; exact hκf f

end

end Frontier
end APSPResearch
#print axioms APSPResearch.Frontier.h2Q3N_selChar_done

end

/-! ### merged from `FrontierH2_Q3_OwnersSelK5Inj` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: key-word injectivity and slot extraction (pure)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

/-- Base-`B` digit sums are injective on digits `< B`. -/
theorem nsr_digits_inj (B : ℕ) : ∀ (m : ℕ) (a b : Fin m → ℕ), (∀ i, a i < B) → (∀ i, b i < B) →
    ∑ i, a i * B^i.val = ∑ i, b i * B^i.val → a = b
  | 0, a, b, _, _, _ => funext fun i => Fin.elim0 i
  | m+1, a, b, ha, hb, h => by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ] at h
    have e : ∀ f : Fin m → ℕ, ∑ i : Fin m, f i * B^(i.val+1) = B * ∑ i : Fin m, f i * B^i.val :=
      fun f => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e (fun i => a i.succ), e (fun i => b i.succ)] at h
    have h0 : a 0 = b 0 := by
      have h1 := ha 0
      have h2 := hb 0
      have := congrArg (· % B) h
      simp only [Nat.add_mul_mod_self_left] at this
      rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this
    have h3 : ∑ i : Fin m, a i.succ * B^i.val = ∑ i : Fin m, b i.succ * B^i.val := by
      rw [h0] at h
      have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (ha 0)
      have := Nat.add_left_cancel h
      exact Nat.eq_of_mul_eq_mul_left hB this
    have := nsr_digits_inj B m (fun i => a i.succ) (fun i => b i.succ) (fun i => ha _) (fun i => hb _) h3
    funext i
    refine Fin.cases h0 (fun i => ?_) i
    exact congrFun this i

theorem nsr_rawKeyWords_inj (U : UnitSpec) (κ κ' : UnitAct.RawKey U)
    (h : h2Q3RawKeyWords U κ = h2Q3RawKeyWords U κ') : κ = κ' := by
  unfold h2Q3RawKeyWords at h
  simp only [List.cons.injEq, and_true] at h
  obtain ⟨h1, h2⟩ := h
  have e1 : κ.1 = κ'.1 := h2q3s2a_code_inj _ _ (by exact_mod_cast h1)
  have e2 := nsr_digits_inj (U.n+1) (U.L+1) (fun d => (κ.2 d).val) (fun d => (κ'.2 d).val)
    (fun d => (κ.2 d).isLt) (fun d => (κ'.2 d).isLt) (by exact_mod_cast h2)
  refine Prod.ext e1 (funext fun d => Fin.ext (congrFun e2 d))

theorem nsr_keyW_inj (U : UnitSpec) (a b : Option (UnitAct.RawKey U))
    (h : h2Q3NKeyW U a = h2Q3NKeyW U b) : a = b := by
  cases a <;> cases b
  · rfl
  · simp [h2Q3NKeyW, h2Q3RawKeyWords] at h
  · simp [h2Q3NKeyW, h2Q3RawKeyWords] at h
  · rw [nsr_rawKeyWords_inj U _ _ h]

/-- A fixed-width flat map determines its pieces. -/
theorem nsr_flatMap_inj : ∀ (F w : ℕ) (g g' : Fin F → List ℤ),
    (∀ f, (g f).length = w) → (∀ f, (g' f).length = w) →
    (List.finRange F).flatMap g = (List.finRange F).flatMap g' → g = g'
  | 0, w, g, g', _, _, _ => funext fun f => Fin.elim0 f
  | F+1, w, g, g', hg, hg', h => by
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_cons, List.flatMap_map,
      List.flatMap_map] at h
    have hl := List.append_inj h (by rw [hg 0, hg' 0])
    have ih := nsr_flatMap_inj F w (fun i => g i.succ) (fun i => g' i.succ) (fun i => hg _)
      (fun i => hg' _) (by simpa [Function.comp_def] using hl.2)
    funext f
    refine Fin.cases hl.1 (fun i => ?_) f
    exact congrFun ih i

theorem nsr_keyW_len (U : UnitSpec) (o : Option (UnitAct.RawKey U)) : (h2Q3NKeyW U o).length = 2 := by
  cases o <;> simp [h2Q3NKeyW, h2Q3RawKeyWords]

theorem nsr_keyflat_len {F : ℕ} (g : Fin F → List ℤ) (hg : ∀ f, (g f).length = 2) :
    ((List.finRange F).flatMap g).length = 2*F := by
  rw [List.length_flatMap]
  simp [hg, List.sum_const_nat, Nat.mul_comm]

/-- Two segments at the same address of equal length agree. -/
theorem nsr_seg_unique {μ : ℕ → ℤ} {a : ℕ} {l l' : List ℤ} (h : Seg μ a l) (h' : Seg μ a l')
    (hl : l.length = l'.length) : l = l' := by
  refine List.ext_getElem hl fun i hi hi' => ?_
  rw [← h i hi, ← h' i hi']

/-- The `k`-th slot of a list of equal-width lists. -/
theorem nsr_flatten_slot {μ : ℕ → ℤ} {a w : ℕ} : ∀ (kl : List (List ℤ)), (∀ e ∈ kl, e.length = w) →
    Seg μ a kl.flatten → ∀ (k : ℕ) (hk : k < kl.length), Seg μ (a+k*w) kl[k]
  | [], _, _, k, hk => absurd hk (by simp)
  | e :: kl, hl, hs, k, hk => by
    rw [List.flatten_cons, h2q3s_seg_append] at hs
    have he := hl e (by simp)
    cases k with
    | zero => simpa using hs.1
    | succ k =>
      have := nsr_flatten_slot kl (fun e' h' => hl e' (by simp [h'])) (by
        have h2 := hs.2
        rwa [he, show a + w = a + w from rfl] at h2) k (by simpa using hk)
      simpa [Nat.succ_mul, show a + w + k * w = a + (k * w + w) by ring, show a + (k+1) * w = a + (k * w + w) by ring] using this

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersSelK5Rec` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: the per-slot test is the selection condition (pure)

For a route record `s = (rl z)[t]` and a slot `k < keys`: the slot's words decode to a
`kk : ∀ f, Option RawKey` fitting `(p, ω)`, and the selection condition holds iff every
component is present and passes `h2Q3NUnitSel`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

theorem nsr_rec_slot {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3NObj C x hp) (e : o.D.I ≃ Fin (h2QSites x hp)) {ng : ℕ} (gd : Fin ng → List ℤ)
    (rl : Fin (h2QReqs x hp) → List (Fin ng)) (mem : ℕ → ℤ) (live : Set ℤ) (geo fr' grp fr : ℕ)
    (hgeo : H2MGeomAt o.G e mem live geo fr') (hrec : H2Q3NRecAt o gd mem live grp fr)
    (z : Fin (h2QReqs x hp)) (t : Fin (rl z).length)
    (hrte : h2Q3NRte o z (gd ((rl z).get t))) :
    ∃ (c : (o.G.fam (o.tau z)).Cls) (p : ∀ f, (o.act (o.tau z) c f).Pre)
      (ω : ∀ f, Word ((o.G.fam (o.tau z)).U f).n) (keys descPtr keyPtr : ℕ),
      (o.G.fam (o.tau z)).ValidCls o.D.anchor c ∧
      (∀ f, (o.act (o.tau z) c f).prefixIdx (o.G.qword (o.tau z) (o.D.query z) f) = some (p f)) ∧
      gd ((rl z).get t) = h2Q3NDescW o.F (o.D.request z) (o.tau z).val (h2Q3ClsCode _ c)
        (fun f => ((p f).val : ℤ)) (fun f => (h2Q3WordCode (ω f) : ℤ)) ∧
      mem (grp+5*((rl z).get t).val+2) = (keys : ℤ) ∧
      mem (grp+5*((rl z).get t).val+3) = (descPtr : ℤ) ∧
      mem (grp+5*((rl z).get t).val+4) = (keyPtr : ℤ) ∧
      Seg mem descPtr ((gd ((rl z).get t)).eraseIdx 2) ∧ H2Q3SIn live 0 fr descPtr (2+2*o.F) ∧
      H2Q3SIn live 0 fr keyPtr (keys*(2*o.F)) ∧
      ∀ k < keys, ∃ kk : ∀ f, Option (UnitAct.RawKey ((o.G.fam (o.tau z)).U f)),
        (∀ f κ, kk f = some κ → (o.act (o.tau z) c f).KeyFits ((o.G.fam (o.tau z)).clsρ c f) (p f)
          (ω f) κ) ∧
        Seg mem (keyPtr+k*(2*o.F)) ((List.finRange o.F).flatMap fun f => h2Q3NKeyW _ (kk f)) ∧
        (h2Q3NSelCond o gd rl mem grp z t k ↔ ∀ f, ∃ κf, kk f = some κf ∧
          h2Q3NUnitSel (o.act (o.tau z) c f) ((o.G.fam (o.tau z)).clsρ c f)
            (o.smp (o.tau z) c f) (p f) (ω f) (o.G.qword (o.tau z) (o.D.query z) f) κf) := by
  classical
  let _ := o.D.fin
  let _ := o.D.ord
  obtain ⟨-, hrs⟩ := hrec
  obtain ⟨t', τ, c0, p0, ω0, keys, descPtr, keyPtr, kl, hdesc, hseg, hdseg, hdin, hks, hnd, hkseg,
    hkin, hkl⟩ := hrs ((rl z).get t)
  obtain ⟨c, hv, p, ω, hrte1, hrte2⟩ := hrte
  obtain ⟨hv0, hd0⟩ := hdesc
  rw [hrte1] at hd0
  obtain ⟨-, hτ, hcode, hpv, hωv⟩ := h2q3nsm_descW_inj hd0
  have hτ' : τ = o.tau z := Fin.ext (by exact_mod_cast hτ.symm)
  subst hτ'
  have hcc : c0 = c := by
    calc c0 = _ := (h2Q3S_clsOf_code_done (o.G.fam (o.tau z)) c0).symm
      _ = _ := by rw [← hcode]
      _ = c := h2Q3S_clsOf_code_done (o.G.fam (o.tau z)) c
  subst hcc
  have hpp : p0 = p := funext fun f => Fin.ext (by exact_mod_cast (congrFun hpv f).symm)
  have hωω : ω0 = ω := funext fun f => h2q3s2a_code_inj _ _ (by exact_mod_cast (congrFun hωv f).symm)
  subst hpp hωω
  have hs := fun i (hi : i < 5) => hseg i (by simpa using hi)
  have m2 : mem (grp+5*((rl z).get t).val+2) = (keys : ℤ) := by simpa using hs 2 (by omega)
  have m3 : mem (grp+5*((rl z).get t).val+3) = (descPtr : ℤ) := by simpa using hs 3 (by omega)
  have m4 : mem (grp+5*((rl z).get t).val+4) = (keyPtr : ℤ) := by simpa using hs 4 (by omega)
  have hpre : ∀ f, (o.act (o.tau z) c0 f).prefixIdx (o.G.qword (o.tau z) (o.D.query z) f) =
      some (p0 f) := fun f => (hrte2 f).1
  have hlen : ∀ kw ∈ kl, kw.length = 2*o.F := by
    intro kw hkw
    obtain ⟨kk, -, rfl⟩ := (hkl kw).mp hkw
    exact nsr_keyflat_len _ fun f => nsr_keyW_len _ _
  refine ⟨c0, p0, ω0, keys, descPtr, keyPtr, hv0, hpre, hrte1, m2, m3, m4, hdseg, hdin, hkin, ?_⟩
  intro k hk
  have hk' : k < kl.length := by rw [hks]; exact hk
  obtain ⟨kk, hfit, hkw⟩ := (hkl kl[k]).mp (List.getElem_mem hk')
  have hslot := nsr_flatten_slot kl hlen hkseg k hk'
  have hseg_kk : Seg mem (keyPtr+k*(2*o.F)) ((List.finRange o.F).flatMap fun f => h2Q3NKeyW _ (kk f)) :=
    hkw ▸ hslot
  refine ⟨kk, hfit, hseg_kk, ?_⟩
  have hcore : ∀ β : o.D.Base,
      (Seg mem (keyPtr+k*(2*o.F)) ((List.finRange o.F).flatMap fun f => h2Q3RawKeyWords _
        ((o.act (o.tau z) c0 f).rawKey (p0 f) (o.G.bw (o.tau z) β f))) ↔
      ∀ f, kk f = some ((o.act (o.tau z) c0 f).rawKey (p0 f) (o.G.bw (o.tau z) β f))) := by
    intro β
    have hl1 : ((List.finRange o.F).flatMap fun f => h2Q3NKeyW _ (kk f)).length = 2*o.F :=
      nsr_keyflat_len _ fun f => nsr_keyW_len _ _
    have hl2 : ((List.finRange o.F).flatMap fun f => h2Q3RawKeyWords _
        ((o.act (o.tau z) c0 f).rawKey (p0 f) (o.G.bw (o.tau z) β f))).length = 2*o.F :=
      nsr_keyflat_len _ fun f => by simp [h2Q3RawKeyWords]
    constructor
    · intro hs'
      have hu := nsr_seg_unique hseg_kk hs' (by rw [hl1, hl2])
      have hi := nsr_flatMap_inj o.F 2 _ _ (fun f => nsr_keyW_len _ _)
        (fun f => by simp [h2Q3RawKeyWords]) hu
      intro f
      exact nsr_keyW_inj _ _ _ (congrFun hi f)
    · intro h
      have hu : ((List.finRange o.F).flatMap fun f => h2Q3NKeyW _ (kk f)) =
          (List.finRange o.F).flatMap fun f => h2Q3RawKeyWords _
            ((o.act (o.tau z) c0 f).rawKey (p0 f) (o.G.bw (o.tau z) β f)) := by
        congr 1; funext f; rw [h f]; rfl
      rw [← hu]; exact hseg_kk
  constructor
  · rintro ⟨β, kp', hβ, hown, hkp, hlt, hseg'⟩
    have hkp' : kp' = keyPtr := by
      have := hkp.symm.trans m4
      exact_mod_cast this
    subst hkp'
    have hOwn : h2Q3NOwnD o z β = h2Q3NDescW o.F (o.D.request z) (o.tau z).val
        (h2Q3ClsCode _ c0) (fun f => ((p0 f).val : ℤ)) (fun f => (h2Q3WordCode (ω0 f) : ℤ)) :=
      hown.symm.trans hrte1
    obtain ⟨hcls, hfo⟩ := (h2q3nsm_ownD_iff o z β c0 p0 hpre ω0).mp hOwn
    dsimp only at hseg'
    generalize hcg : (o.G.fam (o.tau z)).clsOf (o.G.qword (o.tau z) (o.D.query z))
      (o.G.bw (o.tau z) β) = c' at hseg'
    have hc' : c0 = c' := (hcg.symm.trans hcls).symm
    subst hc'
    simp only [hpre] at hseg'
    have hk2 := (hcore β).mp hseg'
    exact (h2Q3N_selChar_done C o e mem live geo fr' hgeo z c0 hv0 p0 hpre ω0 kk hfit).mp
      ⟨β, hβ, hOwn, hk2⟩
  · intro hall
    obtain ⟨β, hβ, hOwn, hk2⟩ := (h2Q3N_selChar_done C o e mem live geo fr' hgeo z c0 hv0 p0 hpre
      ω0 kk hfit).mpr hall
    obtain ⟨hcls, hfo⟩ := (h2q3nsm_ownD_iff o z β c0 p0 hpre ω0).mp hOwn
    refine ⟨β, keyPtr, hβ, hrte1.trans hOwn.symm, m4, ?_, ?_⟩
    · rw [m2]; exact_mod_cast hk
    · dsimp only
      generalize hcg : (o.G.fam (o.tau z)).clsOf (o.G.qword (o.tau z) (o.D.query z))
        (o.G.bw (o.tau z) β) = c'
      have hc' : c0 = c' := (hcg.symm.trans hcls).symm
      subst hc'
      simp only [hpre]
      exact (hcore β).mpr hk2

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersSelK5Desc` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: reading the descriptor words (pure)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

theorem nsr_pairs_get : ∀ (n : ℕ) (pv ωv : Fin n → ℤ) (f : Fin n),
    ((List.finRange n).flatMap fun f => [pv f, ωv f])[2*f.val]? = some (pv f) ∧
    ((List.finRange n).flatMap fun f => [pv f, ωv f])[2*f.val+1]? = some (ωv f)
  | 0, pv, ωv, f => Fin.elim0 f
  | n+1, pv, ωv, f => by
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    refine Fin.cases ?_ (fun i => ?_) f
    · simp
    · have ih := nsr_pairs_get n (fun i => pv i.succ) (fun i => ωv i.succ) i
      have e1 : 2*(i.succ).val = 2*i.val+2 := by simp [Fin.val_succ]; ring
      rw [e1, show 2*i.val+2+1 = (2*i.val+1)+2 by ring]
      try simp only [Function.comp_def] at ih ⊢
      constructor
      · rw [List.getElem?_append_right (by simp) ]; simpa using ih.1
      · rw [List.getElem?_append_right (by simp) ]; simpa using ih.2

theorem nsr_desc_read {μ : ℕ → ℤ} {d F tag τ code : ℕ} {pv ωv : Fin F → ℤ}
    (h : Seg μ d ((h2Q3NDescW F tag τ code pv ωv).eraseIdx 2)) :
    μ d = τ ∧ μ (d+1) = code ∧ ∀ f : Fin F, μ (d+2+2*f.val) = pv f ∧ μ (d+3+2*f.val) = ωv f := by
  have e : (h2Q3NDescW F tag τ code pv ωv).eraseIdx 2 =
      [(τ : ℤ), (code : ℤ)] ++ (List.finRange F).flatMap fun f => [pv f, ωv f] := by
    simp [h2Q3NDescW, List.eraseIdx]
  rw [e, h2q3s_seg_append] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨by simpa using h1 0 (by simp), by simpa using h1 1 (by simp), fun f => ?_⟩
  have hl : ((List.finRange F).flatMap fun f => [pv f, ωv f]).length = 2*F := by
    simp [List.length_flatMap]; ring
  obtain ⟨g1, g2⟩ := nsr_pairs_get F pv ωv f
  have i1 : 2*f.val < ((List.finRange F).flatMap fun f => [pv f, ωv f]).length := by
    rw [hl]; omega
  have i2 : 2*f.val+1 < ((List.finRange F).flatMap fun f => [pv f, ωv f]).length := by
    rw [hl]; omega
  rw [List.getElem?_eq_getElem i1] at g1
  rw [List.getElem?_eq_getElem i2] at g2
  have a1 := h2 (2*f.val) i1
  have a2 := h2 (2*f.val+1) i2
  have L : ([(τ : ℤ), (code : ℤ)] : List ℤ).length = 2 := rfl
  rw [L] at a1 a2
  exact ⟨a1.trans (Option.some.inj g1), by
    have := a2.trans (Option.some.inj g2)
    rwa [show d+2+(2*f.val+1) = d+3+2*f.val by ring] at this⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP7cDone` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7c: the finished `smpTab` entries
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

theorem h2q3s7c_idx_inj {a a' f f' F : ℕ} (hf : f < F) (hf' : f' < F) (h : a*F+f = a'*F+f') :
    a = a' ∧ f = f' := by
  have hF : 0 < F := by omega
  have e1 : (a*F+f)/F = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hF, Nat.div_eq_of_lt hf, zero_add]
  have e2 : (a'*F+f')/F = a' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hF, Nat.div_eq_of_lt hf', zero_add]
  have e3 : (a*F+f)%F = f := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hf]
  have e4 : (a'*F+f')%F = f' := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hf']
  refine ⟨?_, ?_⟩
  · rw [← e1, ← e2, h]
  · rw [← e3, ← e4, h]

section

variable (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
  {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G)

/-- The finished entry of `(τ, c, f)`: its base pointer at `smpTab`, its outputs in `[top, bump)`. -/
def H2q3s7cEntry (NC smpTab top : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (bump : ℕ) (τ : Fin T)
    (c : (G.fam τ).Cls) (f : Fin F) : Prop :=
  ∃ base : ℕ, mem (smpTab+(τ.val*NC+h2Q3ClsCode (G.fam τ) c)*F+f.val) = (base : ℤ) ∧ top ≤ base ∧
    base+2*(((G.fam τ).U f).catalog ((G.fam τ).uact (selPolicy C (sel τ)) c f).j).length ≤ bump ∧
    oracleLightDenseSpan live base
      (2*(((G.fam τ).U f).catalog ((G.fam τ).uact (selPolicy C (sel τ)) c f).j).length) ∧
    ∀ p : ((G.fam τ).uact (selPolicy C (sel τ)) c f).Pre, ∃ ptr : ℕ,
      Seg mem (base+2*p.val) [(ptr : ℤ),((h2Q3Smp C G sel τ c f p).length : ℤ)] ∧
      Seg mem ptr ((h2Q3Smp C G sel τ c f p).map fun ω => (h2Q3WordCode ω : ℤ)) ∧
      base ≤ ptr ∧ ptr+(h2Q3Smp C G sel τ c f p).length ≤ bump ∧
      oracleLightDenseSpan live ptr (h2Q3Smp C G sel τ c f p).length

/-- All entries of index `< k`. -/
def H2q3s7cDone (NC smpTab top k : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (bump : ℕ) : Prop :=
  ∀ (τ : Fin T) (c : (G.fam τ).Cls), (G.fam τ).ValidCls D.anchor c → ∀ f : Fin F,
    (τ.val*NC+h2Q3ClsCode (G.fam τ) c)*F+f.val < k →
    H2q3s7cEntry C G sel NC smpTab top mem live bump τ c f

variable {C G sel}

theorem H2q3s7cEntry.frame {NC smpTab top : ℕ} {mem mem' : ℕ → ℤ} {live live' : Set ℤ}
    {bump bump' : ℕ} {τ : Fin T} {c : (G.fam τ).Cls} {f : Fin F}
    (h : H2q3s7cEntry C G sel NC smpTab top mem live bump τ c f)
    (hSame : ∀ z, top ≤ z → z < bump → mem' z = mem z)
    (hIdx : mem' (smpTab+(τ.val*NC+h2Q3ClsCode (G.fam τ) c)*F+f.val) =
      mem (smpTab+(τ.val*NC+h2Q3ClsCode (G.fam τ) c)*F+f.val))
    (hLive : live ⊆ live') (hb : bump ≤ bump') :
    H2q3s7cEntry C G sel NC smpTab top mem' live' bump' τ c f := by
  obtain ⟨base, e1, e2, e3, e4, e5⟩ := h
  refine ⟨base, hIdx.trans e1, e2, by omega, h2q3_dense_mono hLive e4, fun p => ?_⟩
  obtain ⟨ptr, s1, s2, s3, s4, s5⟩ := e5 p
  have hp := p.isLt
  refine ⟨ptr, s1.congr fun i hi => hSame _ (by omega) (by simp at hi; omega),
    s2.congr fun i hi => hSame _ (by omega) (by simp at hi; omega), s3, by omega,
    h2q3_dense_mono hLive s5⟩

theorem H2q3s7cDone.frame {NC smpTab top k : ℕ} {mem mem' : ℕ → ℤ} {live live' : Set ℤ}
    {bump bump' : ℕ} (h : H2q3s7cDone C G sel NC smpTab top k mem live bump)
    (hSame : ∀ z, top ≤ z → z < bump → mem' z = mem z)
    (hIdx : ∀ i, i < k → mem' (smpTab+i) = mem (smpTab+i))
    (hLive : live ⊆ live') (hb : bump ≤ bump') :
    H2q3s7cDone C G sel NC smpTab top k mem' live' bump' := fun τ c hv f hk =>
  (h τ c hv f hk).frame hSame (by rw [Nat.add_assoc, hIdx _ hk, ← Nat.add_assoc]) hLive hb

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP7cUnit` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7c: one unit of a valid class
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

theorem h2q3s7c_cellsU_ge (U : UnitSpec) : U.n+U.L+8 ≤ h2Q3SCellsU U := by
  unfold h2Q3SCellsU
  have h1 : U.n < 25^U.n := Nat.lt_pow_self (by norm_num)
  have h2 : (U.L+4)*(64+16*25^U.n) ≤ (h2Q3SCatS U+2)*(U.L+4)*(64+16*25^U.n) := by
    rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
  nlinarith

theorem h2q3s7c_glob_code {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} {G : H2MGeom D hc F T} {sel : Sel C G}
    {NC : ℕ} {mem : ℕ → ℤ} {live : Set ℤ} {g top : ℕ} (h : H2Q3SGlobAt C G sel NC mem live g top)
    (τ : Fin T) (c : (G.fam τ).Cls) : h2Q3ClsCode (G.fam τ) c < NC := by
  obtain ⟨L, nmax, -, -, -, -, -, -, hfam, hNC, -⟩ := h
  have := h2q3s7c_clsCode_lt (G.fam τ) c
  rw [(hfam τ).1, (hfam τ).2, ← hNC] at this; exact this

theorem h2q3s7c_glob_clsCode {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} {G : H2MGeom D hc F T} {sel : Sel C G}
    {NC : ℕ} {mem : ℕ → ℤ} {live : Set ℤ} {g top : ℕ} (h : H2Q3SGlobAt C G sel NC mem live g top)
    (τ : Fin T) {code : ℕ} (hcode : code < NC) :
    h2Q3ClsCode (G.fam τ) (h2Q3ClsOf (G.fam τ) code) = code := by
  obtain ⟨L, nmax, -, -, -, -, -, -, hfam, hNC, -⟩ := h
  exact h2q3s7a_clsCode_clsOf _ _ (by rw [(hfam τ).1, (hfam τ).2, ← hNC]; exact hcode)

namespace H2q3s5

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3s7c_unit {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} {G : H2MGeom D hc F T} {sel : Sel C G}
    {E : H2q3s7cD} {A : H2Q3SAddr} {c1 c2 : ℕ} {σ : State} {r : Set ℤ} {bump code : ℕ}
    (hCl : H2Q3SClassSpec C c1 A P) (hUR : H2Q3SUnitRunSpec c2 A P)
    (hS : Std lim) (hdep : d+6 ≤ lim.depth) (eF : E.F = F) (eT : E.T = T) (τ : Fin T) (eL : (G.fam τ).L = E.L)
    (hcode : code < E.NC) (hval : (G.fam τ).ValidCls D.anchor (h2Q3ClsOf (G.fam τ) code)) (f : Fin F)
    (hG : H2Q3SGlobAt C G sel E.NC σ.mem r E.fr E.top)
    (hdg : ∀ (f : Fin F) (d : Fin ((G.fam τ).L+1)),
      σ.mem (E.dg+f.val*((G.fam τ).L+1)+d.val) = ((h2Q3ClsOf (G.fam τ) code f d : ℕ) : ℤ))
    (hdgIn : H2Q3SIn r 0 E.top E.dg (F*((G.fam τ).L+1)))
    (hUW : ((h2Q3SUnitWord (h2QSites x hp) (G.fam τ).L : ℕ) : ℤ) ≤ lim.word)
    (hOW : ((h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) (G.fam τ).L : ℕ) : ℤ) ≤ lim.word)
    (hnS : ∀ f, ((G.fam τ).U f).n ≤ h2QSites x hp)
    (hsum : ((∑ f : Fin F, (((G.fam τ).U f).n+1) : ℕ) : ℤ) ≤ lim.word)
    (hR : E.Regs σ.loc) (h24 : σ.loc 24 = (bump : ℤ)) (h25 : σ.loc 25 = (τ.val : ℤ))
    (h26 : σ.loc 26 = (code : ℤ)) (h27 : σ.loc 27 = (f.val : ℤ))
    (hb : E.top ≤ bump)
    (hbs : bump+(h2Q3SCellsU ((G.fam τ).U f)+h2Q3SCtxW E.L) ≤ lim.space)
    (hD : H2q3s7cDone C G sel E.NC E.smpTab E.top ((τ.val*E.NC+code)*F+f.val) σ.mem r bump) :
    IEnds lim P d (h2q3s7cUnit A.ctx A.unitRun) σ r
      (c1*((F+1)*((G.fam τ).L+2)+(((G.fam τ).U f).n+((G.fam τ).U f).L+2)^3)+
        c2*h2Q3SUW ((G.fam τ).U f)+60) fun σ' r' =>
      ∃ bump' : ℕ, (∀ y, y ≠ 24 → y ≠ 32 → y ≠ 33 → y ≠ 34 → y ≠ 37 → σ'.loc y = σ.loc y) ∧
        σ'.loc 24 = (bump' : ℤ) ∧ bump ≤ bump' ∧
        bump' ≤ bump+(h2Q3SCellsU ((G.fam τ).U f)+h2Q3SCtxW E.L) ∧ r ⊆ r' ∧
        (∀ z, z < bump → z ≠ E.smpTab+((τ.val*E.NC+code)*F+f.val) → σ'.mem z = σ.mem z) ∧
        H2q3s7cDone C G sel E.NC E.smpTab E.top ((τ.val*E.NC+code)*F+f.val+1) σ'.mem r' bump' := by
  have hw := hS.const_le
  have hsp := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsp
  have hUL : ((G.fam τ).U f).L = E.L := by rw [(G.fam τ).hL f, eL]
  have hCW : h2Q3SCtxW E.L = 3*E.L+14 := by unfold h2Q3SCtxW; ring
  have hcu := h2q3s7c_cellsU_ge ((G.fam τ).U f)
  rw [hUL] at hcu
  have htop := hb
  have hTop' : E.top = E.smpTab+E.T*E.F*E.NC := rfl
  have hidx : (τ.val*E.NC+code)*F+f.val < E.T*E.F*E.NC := by
    have := h2q3_idx_lt (h2q3_idx_lt τ.isLt hcode) f.isLt
    rw [eT, eF, show T*F*E.NC = T*E.NC*F by ring]; exact this
  have l2 := hR.get 2 (z := E.fr) (by decide) rfl
  have l12 := hR.get 12 (z := E.F) (by decide) rfl
  have l14 := hR.get 14 (z := E.L) (by decide) rfl
  have l18 := hR.get 18 (z := E.NC) (by decide) rfl
  have l21 := hR.get 21 (z := E.dg) (by decide) rfl
  have l22 := hR.get 22 (z := E.smpTab) (by decide) rfl
  unfold h2q3s7cUnit
  refine IEnds.setI (IPR.var h24) (by simp [Expr.cost] <;> omega) fun σ1 a1 o1 m1 => ?_
  refine IEnds.setI (IPR.addN (IPR.var a1) (IPR.addN (IPR.mulN (IPR.var (by rw [o1 14 (by decide)]; exact l14))
    (IPR.const (n := 3) (by omega)) (cS _ (by omega))) (IPR.const (n := 14) (by omega)) (cS _ (by omega)))
    (cS _ (by omega))) (by simp [Expr.cost] <;> omega) fun σ2 a2' o2 m2 => ?_
  have a2 : σ2.loc 33 = ((bump+(3*E.L+14) : ℕ) : ℤ) := by rw [a2']; push_cast; ring
  have m12 : σ2.mem = σ.mem := m2.trans m1
  have q2 : ∀ y, y ≠ 32 → y ≠ 33 → σ2.loc y = σ.loc y := fun y h1 h2 => by rw [o2 y h2, o1 y h1]
  -- ctx
  have hctx := (hCl lim (d+1) D hc G sel E.NC σ2.mem r E.fr E.top τ code E.dg (by rw [m12]; exact hG)
    (by have := hS.space_le; omega) hcode (by rw [m12]; exact hdg) hdgIn hS (by omega) hUW hOW hnS
    hsum).2 hval f bump (bump+(3*E.L+14)) hb (by rw [eL, hCW]) (by rw [hUL]; omega)
  have l25 : σ2.loc 25 = (τ.val : ℤ) := by rw [q2 25 (by decide) (by decide)]; exact h25
  have l26 : σ2.loc 26 = (code : ℤ) := by rw [q2 26 (by decide) (by decide)]; exact h26
  have l27 : σ2.loc 27 = (f.val : ℤ) := by rw [q2 27 (by decide) (by decide)]; exact h27
  refine IEnds.callI hctx
    (.cons (IPR.var (by rw [q2 2 (by decide) (by decide)]; exact l2)) (.cons (IPR.var l25)
      (.cons (IPR.var l26) (.cons (IPR.var l27) (.cons (IPR.var (by rw [o2 32 (by decide)]; exact a1))
      (.cons (IPR.var a2) (.cons (IPR.var (by rw [q2 21 (by decide) (by decide)]; exact l21)) .nil)))))))
    (by omega) (by simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil]; omega) ?_
  rintro ret3 μ3 r3 ⟨hSame3, hsub3, hAt3, hBnd3⟩ σ3 a3 o3 m3
  -- unitRun
  have hUWf : ((h2Q3SUnitWord ((G.fam τ).U f).n ((G.fam τ).U f).L : ℕ) : ℤ) ≤ lim.word := by
    rw [(G.fam τ).hL f]
    exact le_trans (by exact_mod_cast h2q3s7a_unitWord_mono _ (hnS f)) hUW
  have hrun := hUR lim (d+1) ((G.fam τ).U f)
    ((G.fam τ).uact (selPolicy C (sel τ)) (h2Q3ClsOf (G.fam τ) code) f)
    ((G.fam τ).clsρ (h2Q3ClsOf (G.fam τ) code) f) μ3 r3 bump (bump+h2Q3SCtxW (G.fam τ).L)
    (bump+(3*E.L+14)) ⟨hS, by omega, hUWf⟩ hAt3 hBnd3 (by rw [eL, hCW]) (by omega)
  refine IEnds.callI (by rw [m3]; exact hrun)
    (.cons (IPR.var (by rw [o3 32 (by decide), o2 32 (by decide)]; exact a1))
      (.cons (IPR.var (by rw [o3 33 (by decide)]; exact a2)) .nil))
    (by omega) (by simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil]; omega) ?_
  rintro ret4 μ4 r4 ⟨o', hret, ho', hSame4, hsub4, hOut⟩ σ4 a4 o4 m4
  have q4 : ∀ y, y ≠ 32 → y ≠ 33 → y ≠ 34 → y ≠ 37 → σ4.loc y = σ.loc y := fun y h1 h2 h3 h4 => by
    rw [o4 y h3, o3 y h4, q2 y h1 h2]
  have hkF : (τ.val*E.NC+code)*F+f.val < E.T*E.F*E.NC := hidx
  have hτN : τ.val*E.NC ≤ E.T*E.F*E.NC := by
    have := Nat.le_mul_of_pos_right ((τ.val*E.NC+code)) (show 0 < F by have := f.isLt; omega); omega
  have hsT : E.smpTab+E.T*E.F*E.NC ≤ lim.space := by omega
  have hF1 : τ.val*E.NC+code ≤ (τ.val*E.NC+code)*F :=
    Nat.le_mul_of_pos_right _ (by have := f.isLt; omega)
  have k22 : σ4.loc 22 = (E.smpTab : ℤ) := by
    rw [q4 22 (by decide) (by decide) (by decide) (by decide)]; exact l22
  have k25 : σ4.loc 25 = (τ.val : ℤ) := by
    rw [q4 25 (by decide) (by decide) (by decide) (by decide)]; exact h25
  have k18 : σ4.loc 18 = (E.NC : ℤ) := by
    rw [q4 18 (by decide) (by decide) (by decide) (by decide)]; exact l18
  have k26 : σ4.loc 26 = (code : ℤ) := by
    rw [q4 26 (by decide) (by decide) (by decide) (by decide)]; exact h26
  have k12 : σ4.loc 12 = (F : ℤ) := by
    rw [q4 12 (by decide) (by decide) (by decide) (by decide), ← eF]; exact l12
  have k27 : σ4.loc 27 = (f.val : ℤ) := by
    rw [q4 27 (by decide) (by decide) (by decide) (by decide)]; exact h27
  have hAddr : IPR lim σ4 r4 (v 22 +' ((((v 25 *' v 18) +' v 26) *' v 12) +' v 27))
      ((E.smpTab+((τ.val*E.NC+code)*F+f.val) : ℕ) : ℤ) :=
    IPR.addN (IPR.var k22) (IPR.addN (IPR.mulN (IPR.addN (IPR.mulN (IPR.var k25) (IPR.var k18)
      (cS _ (by omega))) (IPR.var k26) (cS _ (by omega))) (IPR.var k12) (cS _ (by omega)))
      (IPR.var k27) (cS _ (by omega))) (cS _ (by omega))
  refine IEnds.storeI hAddr (IPR.var (by rw [o4 33 (by decide), o3 33 (by decide), a2]))
    (by omega) (by simp [Expr.cost] <;> omega) fun σ5 l5 m5 o5 => ?_
  refine IEnds.setL (IPR.var (by rw [l5, a4, hret])) (by simp [Expr.cost] <;> omega) fun σ6 a6 o6 m6 => ?_
  obtain ⟨hO1, hO2, hO3⟩ := hOut
  have hsame : ∀ z, z < bump → z ≠ E.smpTab+((τ.val*E.NC+code)*F+f.val) → σ6.mem z = σ.mem z := by
    intro z hz hne
    rw [m6, o5 z hne, m4, hSame4 z (Or.inl (by omega)), hSame3 z ⟨Or.inl hz, Or.inl (by omega)⟩, m12]
  have hup : ∀ z, bump+(3*E.L+14) ≤ z → σ6.mem z = μ4 z := fun z hz => by
    rw [m6, o5 z (by omega), m4]
  have hsub : r ⊆ insert ((E.smpTab+((τ.val*E.NC+code)*F+f.val) : ℕ) : ℤ) r4 :=
    fun z hz => Set.mem_insert_of_mem _ (hsub4 (hsub3 hz))
  have hcc := h2q3s7c_glob_clsCode hG τ hcode
  have hNew : H2q3s7cEntry C G sel E.NC E.smpTab E.top σ6.mem
      (insert ((E.smpTab+((τ.val*E.NC+code)*F+f.val) : ℕ) : ℤ) r4) o' τ (h2Q3ClsOf (G.fam τ) code) f := by
    refine ⟨bump+(3*E.L+14), ?_, by omega, hO1, h2q3_dense_mono (Set.subset_insert _ _) hO2, fun p => ?_⟩
    · rw [hcc, m6, Nat.add_assoc, m5]
    · obtain ⟨ptr, s1, s2, s3⟩ := hO3 p
      have hp := p.isLt
      refine ⟨ptr, s1.congr fun i hi => hup _ (by omega), s2.congr fun i hi => hup _ (by have := s3.1; omega),
        s3.1, s3.2.1, h2q3_dense_mono (Set.subset_insert _ _) s3.2.2⟩
  refine ⟨o', fun y h1 h2 h3 h4 h5 => ?_, by rw [a6], by omega, by rw [hCW]; omega, hsub, hsame, ?_⟩
  · rw [o6 y h1, l5]; exact q4 y h2 h3 h4 h5
  intro τ' c' hv' f' hk'
  rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with hlt | heq
  · refine (hD τ' c' hv' f' hlt).frame (fun z hz1 hz2 => hsame z hz2 (by omega)) ?_ hsub (by omega)
    exact hsame _ (by omega) (by omega)
  · have hc' := h2q3s7c_glob_code hG τ' c'
    obtain ⟨e1, e2⟩ := h2q3s7c_idx_inj f'.isLt f.isLt heq
    obtain ⟨e3, e4⟩ := h2q3s7c_idx_inj hc' hcode e1
    obtain rfl : τ' = τ := Fin.ext e3
    obtain rfl : f' = f := Fin.ext e2
    have hcls : c' = h2Q3ClsOf (G.fam τ') code := by
      rw [← e4, h2Q3S_clsOf_code_done]
    subst hcls
    exact hNew

end H2q3s5

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKRDat` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K2 `krec` (h2q3nkr_): the semantic data of record `s` and reading the descriptor
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- Reading the descriptor words (with the tag). -/
theorem h2q3nkr_gd_read {μ : ℕ → ℤ} {d F tag τ code : ℕ} {pv ωv : Fin F → ℤ}
    (h : Seg μ d (h2Q3NDescW F tag τ code pv ωv)) :
    μ d = τ ∧ μ (d+1) = code ∧ μ (d+2) = tag ∧ Seg μ (d+3) ((List.finRange F).flatMap fun f => [pv f, ωv f]) ∧
      ∀ f : Fin F, μ (d+3+2*f.val) = pv f ∧ μ (d+4+2*f.val) = ωv f := by
  have e : h2Q3NDescW F tag τ code pv ωv =
      [(τ : ℤ), (code : ℤ), (tag : ℤ)] ++ (List.finRange F).flatMap fun f => [pv f, ωv f] := rfl
  rw [e, h2q3s_seg_append] at h
  obtain ⟨h1, h2⟩ := h
  have L : ([(τ : ℤ), (code : ℤ), (tag : ℤ)] : List ℤ).length = 3 := rfl
  rw [L] at h2
  refine ⟨by simpa using h1 0 (by simp), by simpa using h1 1 (by simp),
    by simpa using h1 2 (by simp), h2, fun f => ?_⟩
  have hl : ((List.finRange F).flatMap fun f => [pv f, ωv f]).length = 2*F := by
    simp [List.length_flatMap]; ring
  obtain ⟨g1, g2⟩ := nsr_pairs_get F pv ωv f
  have i1 : 2*f.val < ((List.finRange F).flatMap fun f => [pv f, ωv f]).length := by
    rw [hl]; omega
  have i2 : 2*f.val+1 < ((List.finRange F).flatMap fun f => [pv f, ωv f]).length := by
    rw [hl]; omega
  rw [List.getElem?_eq_getElem i1] at g1
  rw [List.getElem?_eq_getElem i2] at g2
  have a1 := h2 (2*f.val) i1
  have a2 := h2 (2*f.val+1) i2
  exact ⟨a1.trans (Option.some.inj g1), by
    have := a2.trans (Option.some.inj g2)
    rwa [show d+3+(2*f.val+1) = d+4+2*f.val by ring] at this⟩

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ}

/-- The semantic data of record `s`: a valid class with the prefixes and the words of its
descriptor, `ω` being none on the erased masks. -/
theorem h2q3nkr_sem (k : H2Q3NGObj C x hp)
    (hRec : k.Rec Q Nb M ε ps lim hn source plan b hb mem live) (s : Fin k.ng) :
    ∃ (σ : KRSem k) (t : ℕ), k.gd s = h2Q3NDescW k.o.F t σ.τ.val σ.code
      (fun f => ((σ.p f).val : ℤ)) (fun f => (h2Q3WordCode (σ.ω f) : ℤ)) := by
  obtain ⟨hreq, hd⟩ := h2q3nkk_sdata k hRec
  obtain ⟨τ, c, hv, p, ω, hω, t, hgd, hz⟩ := hd s
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hall, -⟩ := hRec
  obtain ⟨z, hzs⟩ := hall s
  exact ⟨⟨τ, c, hv, p, ω, fun f i hi => ((hz z hzs).2.2 f).2.1 i hi⟩, t.val, hgd⟩

theorem h2q3nkr_seg_get {μ : ℕ → ℤ} {a i : ℕ} {l : List ℤ} {w : ℤ} (h : Seg μ a l)
    (hi : l[i]? = some w) : μ (a+i) = w := by
  obtain ⟨hl, e⟩ := List.getElem?_eq_some_iff.mp hi
  rw [h i hl, e]

theorem h2q3nkr_live {r : Set ℤ} {a n i : ℕ} (h : oracleLightDenseSpan r a n) (hi : i < n) :
    ((a+i : ℕ) : ℤ) ∈ r := by
  have := h i (by positivity) (by exact_mod_cast hi)
  simpa using this

/-- The reads of the prelude. -/
theorem h2q3nkr_rd (k : H2Q3NGObj C x hp)
    (hRec : k.Rec Q Nb M ε ps lim hn source plan b hb mem live) (g : ℕ) (s : Fin k.ng)
    (σ : KRSem k) (t : ℕ)
    (hgd : k.gd s = h2Q3NDescW k.o.F t σ.τ.val σ.code
      (fun f => ((σ.p f).val : ℤ)) (fun f => (h2Q3WordCode (σ.ω f) : ℤ)))
    (hG : H2Q3SGlobAt C k.o.G k.o.sel k.o.NC mem live g (g+(10+k.o.T*k.o.F)))
    (hfr : k.fr₃ ≤ g) (hsp : g+(10+k.o.T*k.o.F) ≤ lim.space) :
    ∃ pol entTab, KRRd mem live lim.space k.r₃ g s.val k.o.r₀ k.gdT k.o.F
      ((k.o.G.fam σ.τ).L) k.o.NC σ.τ.val σ.code pol entTab (k.o.entC σ.τ σ.c) := by
  obtain ⟨ho, hr0, hSeg, hspan, hr1, hgdIn, hgdSeg, hlen, hmono, hrOffIn, hrl, hall, hcnt⟩ := hRec
  obtain ⟨hr0Seg, hr0span, hr07, -, hPol, -⟩ := ho
  obtain ⟨polTab, entTab, hPS, hPspan, hP3, hPNC, -, -, hE1, hE2, hEnt⟩ := hPol
  have hcode : σ.code < k.o.NC := h2q3s7c_glob_code hG σ.τ σ.c
  have hTF := Nat.zero_le (k.o.T*k.o.F)
  obtain ⟨L, nmax, unitTab, nTab, cat, polTab', hgS, hgIn, hfam, hNC, -⟩ := hG
  obtain ⟨-, hgIn2, hgspan⟩ := hgIn
  have hLσ : (k.o.G.fam σ.τ).L = L := (hfam σ.τ).1
  have hgd2 := hgdSeg s
  rw [hgd] at hgd2
  obtain ⟨d1, d2, d3, -, -⟩ := h2q3nkr_gd_read hgd2
  have hsl : ∀ i, i < 3+2*k.o.F → ((k.gdT+s.val*(3+2*k.o.F)+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := h2q3nkr_live hgdIn.2.2 (i := s.val*(3+2*k.o.F)+i) (by
      have := h2q3_idx_lt s.isLt hi (b := i) (d := 3+2*k.o.F) (c := k.ng); nlinarith)
    simpa [add_assoc] using this
  have hgdb := hgdIn.2.1
  have hsb : s.val*(3+2*k.o.F)+(3+2*k.o.F) ≤ k.ng*(3+2*k.o.F) := by nlinarith [s.isLt]
  have hz : s.val*(k.o.F+k.o.F+3) = s.val*(3+2*k.o.F) := by ring
  have e1 : mem (k.r₃+1) = (k.o.r₀ : ℤ) := h2q3nkr_seg_get hSeg (by simp)
  have e3 : mem (k.r₃+3) = (k.gdT : ℤ) := h2q3nkr_seg_get hSeg (by simp)
  have e8 : mem (k.o.r₀+5) = (k.o.pol : ℤ) := h2q3nkr_seg_get hr0Seg (by simp)
  have e9 : mem (k.o.pol+2) = (entTab : ℤ) := h2q3nkr_seg_get hPS (by simp)
  have e10 := (hEnt σ.τ σ.c σ.hv).1
  have e2 : mem (g+1) = (k.o.F : ℤ) := h2q3nkr_seg_get hgS (by simp)
  have e4 : mem (g+2) = (L : ℤ) := h2q3nkr_seg_get hgS (by simp)
  have e5 : mem (g+4) = (k.o.NC : ℤ) := h2q3nkr_seg_get hgS (by simp)
  refine ⟨k.o.pol, entTab, ⟨⟨e1, h2q3nkr_live hspan (i := 1) (by norm_num), by omega⟩,
    ⟨e3, h2q3nkr_live hspan (i := 3) (by norm_num), by omega⟩,
    ⟨e2, h2q3nkr_live hgspan (i := 1) (by norm_num), by omega⟩,
    ⟨by rw [hLσ]; exact e4, by simpa using h2q3nkr_live hgspan (i := 2) (by norm_num), by omega⟩,
    ⟨e5, h2q3nkr_live hgspan (i := 4) (by norm_num), by omega⟩,
    ⟨by rw [show k.gdT+s.val*(k.o.F+k.o.F+3) = k.gdT+s.val*(3+2*k.o.F)+0 by ring]; exact d1,
      by have := hsl 0 (by omega); simpa [show k.gdT+s.val*(k.o.F+k.o.F+3) = k.gdT+s.val*(3+2*k.o.F) by ring] using this, by omega⟩,
    ⟨by rw [show k.gdT+s.val*(k.o.F+k.o.F+3)+1 = k.gdT+s.val*(3+2*k.o.F)+1 by ring]; exact d2,
      by have := hsl 1 (by omega); simpa [show k.gdT+s.val*(k.o.F+k.o.F+3)+1 = k.gdT+s.val*(3+2*k.o.F)+1 by ring] using this, by omega⟩,
    ⟨e8, h2q3nkr_live hr0span (i := 5) (by norm_num), by omega⟩,
    ⟨e9, h2q3nkr_live hPspan (i := 2) (by norm_num), by omega⟩,
    ⟨e10, by
      have := h2q3nkr_live hE2 (i := σ.τ.val*k.o.NC+σ.code) (h2q3_idx_lt σ.τ.isLt hcode)
      simpa [add_assoc] using this, by
      have := h2q3_idx_lt σ.τ.isLt hcode (d := k.o.NC)
      have := Nat.zero_le (k.o.T*k.o.NC)
      omega⟩⟩⟩

/-- The descriptor cells of record `s`. -/
theorem h2q3nkr_desc (k : H2Q3NGObj C x hp)
    (hRec : k.Rec Q Nb M ε ps lim hn source plan b hb mem live) (s : Fin k.ng)
    (σ : KRSem k) (t : ℕ)
    (hgd : k.gd s = h2Q3NDescW k.o.F t σ.τ.val σ.code
      (fun f => ((σ.p f).val : ℤ)) (fun f => (h2Q3WordCode (σ.ω f) : ℤ))) :
    k.gdT+s.val*(k.o.F+k.o.F+3)+3+(k.o.F+k.o.F) ≤ k.r₃ ∧
    mem (k.gdT+s.val*(k.o.F+k.o.F+3)+2) = (t : ℤ) ∧
    ((k.gdT+s.val*(k.o.F+k.o.F+3)+2 : ℕ) : ℤ) ∈ live ∧
    (∀ f : Fin k.o.F, mem (k.gdT+s.val*(k.o.F+k.o.F+3)+(4+(f.val+f.val))) =
      (h2Q3WordCode (σ.ω f) : ℤ) ∧
      ((k.gdT+s.val*(k.o.F+k.o.F+3)+(4+(f.val+f.val)) : ℕ) : ℤ) ∈ live) ∧
    (∀ i < k.o.F+k.o.F, ((k.gdT+s.val*(k.o.F+k.o.F+3)+3+i : ℕ) : ℤ) ∈ live ∧
      0 ≤ mem (k.gdT+s.val*(k.o.F+k.o.F+3)+3+i)) ∧
    Seg mem (k.gdT+s.val*(k.o.F+k.o.F+3)+3)
      ((List.finRange k.o.F).flatMap fun f => [((σ.p f).val : ℤ), (h2Q3WordCode (σ.ω f) : ℤ)]) := by
  obtain ⟨ho, hr0, hSeg, hspan, hr1, hgdIn, hgdSeg, hlen, hmono, hrOffIn, hrl, hall, hcnt⟩ := hRec
  have hgd2 := hgdSeg s
  rw [hgd] at hgd2
  obtain ⟨d1, d2, d3, d4, d5⟩ := h2q3nkr_gd_read hgd2
  have hz : s.val*(k.o.F+k.o.F+3) = s.val*(3+2*k.o.F) := by ring
  have hgdb := hgdIn.2.1
  have hsb : s.val*(3+2*k.o.F)+(3+2*k.o.F) ≤ k.ng*(3+2*k.o.F) := by nlinarith [s.isLt]
  have hsl : ∀ i, i < 3+2*k.o.F → ((k.gdT+s.val*(3+2*k.o.F)+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := h2q3nkr_live hgdIn.2.2 (i := s.val*(3+2*k.o.F)+i) (by
      have := h2q3_idx_lt s.isLt hi (b := i) (d := 3+2*k.o.F) (c := k.ng); nlinarith)
    simpa [add_assoc] using this
  rw [hz]
  refine ⟨by omega, d3, by simpa using hsl 2 (by omega), fun f => ⟨?_, ?_⟩, fun i hi => ?_, d4⟩
  · have := (d5 f).2
    rwa [show k.gdT+s.val*(3+2*k.o.F)+4+2*f.val = k.gdT+s.val*(3+2*k.o.F)+(4+(f.val+f.val)) by ring] at this
  · have := hsl (4+2*f.val) (by omega)
    rw [show k.gdT+s.val*(3+2*k.o.F)+(4+(f.val+f.val)) = k.gdT+s.val*(3+2*k.o.F)+(4+2*f.val) by ring]
    exact this
  · refine ⟨by simpa [add_assoc] using hsl (3+i) (by omega), ?_⟩
    rcases Nat.even_or_odd' i with ⟨m, hm | hm⟩
    · have hmF : m < k.o.F := by omega
      have := (d5 ⟨m, hmF⟩).1
      subst hm
      simp only at this
      rw [this]; exact Int.natCast_nonneg _
    · have hmF : m < k.o.F := by omega
      have := (d5 ⟨m, hmF⟩).2
      subst hm
      simp only at this
      rw [show k.gdT+s.val*(3+2*k.o.F)+3+(2*m+1) = k.gdT+s.val*(3+2*k.o.F)+4+2*m by ring, this]
      exact Int.natCast_nonneg _

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKRFacts` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K2 `krec` (h2q3nkr_): the numeric facts of a record
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3nkr_uw_ge (S L : ℕ) : 2^(14*S+10) ≤ h2Q3SUnitWord S L := by
  unfold h2Q3SUnitWord
  exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))

theorem h2q3nkr_prodw (K F S : ℕ) (hK : K ≤ 2^(2*S)) (hF : F ≤ S) :
    K*(2*F+1)+F ≤ 2^(14*S+10) := by
  have h1 : S < 2^S := Nat.lt_two_pow_self
  have h2 : S ≤ 2^(2*S) := by
    have : 2^S ≤ 2^(2*S) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h3 : 2^(3*S+2) ≤ 2^(14*S+10) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 2^(3*S+2) = 2^(2*S)*(2^S*4) := by
    rw [show 3*S+2 = 2*S+S+2 by ring, pow_add, pow_add]; ring
  have h5 : K*(2*F+1)+F ≤ 2^(2*S)*(2*S+1)+2^(2*S) := by
    have : K*(2*F+1) ≤ 2^(2*S)*(2*S+1) := Nat.mul_le_mul hK (by omega)
    omega
  have h6 : 2^(2*S)*(2*S+1)+2^(2*S) ≤ 2^(2*S)*(2^S*4) := by
    have : 2*S+2 ≤ 2^S*4 := by omega
    calc 2^(2*S)*(2*S+1)+2^(2*S) = 2^(2*S)*(2*S+2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ this
  omega

theorem h2q3nkr_sumw (S F : ℕ) (hF : F ≤ S) : S+F ≤ 2^(14*S+10) := by
  have h1 : S < 2^S := Nat.lt_two_pow_self
  have h3 : 2^(S+1) ≤ 2^(14*S+10) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_succ] at h3
  omega

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ}

/-- The numeric facts of a record. -/
theorem h2q3nkr_facts (k : H2Q3NGObj C x hp)
    (hRec : k.Rec Q Nb M ε ps lim hn source plan b hb mem live) :
    k.o.F ≤ h2QSites x hp ∧ (∀ τ f, ((k.o.G.fam τ).U f).n ≤ h2QSites x hp) ∧
    (∀ τ, (k.o.G.fam τ).L = k.o.L) ∧
    (∀ τ, k.o.NC*((k.o.G.fam τ).nmax+1) ≤ (x.n+h2QSites x hp+2)^2) ∧
    (∀ τ, ∑ f, ((k.o.G.fam τ).U f).n = h2QSites x hp) ∧
    (∀ s, h2Q3NKCnt k.o (k.gd s) ≤ 2^(2*h2QSites x hp)) := by
  obtain ⟨hF0, hFS, hT0, -, -, -, hnS, -, -, hK⟩ := h2q3nkk_atoms k hRec
  obtain ⟨ho, -⟩ := hRec
  obtain ⟨hF, hcap, hT, hsum, hLn⟩ := h2q3nsm_base_facts k.o ho
  refine ⟨hFS, hnS, fun τ => (hLn τ).1, fun τ => ?_, hsum, hK⟩
  have hNC := ho.2.2.2.2.2.2.2.2
  have hc2 := (hcap.2 τ).2
  rw [(hLn τ).1, (hLn τ).2] at hc2
  rw [(hLn τ).2]
  have hexp : 1 ≤ k.o.F*(k.o.L+1) := Nat.mul_pos hF (Nat.succ_pos _)
  have hpow : k.o.nmax+1 ≤ k.o.NC := by
    rw [hNC]
    calc k.o.nmax+1 = (k.o.nmax+1)^1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) hexp
  have hNC1 : k.o.NC ≤ x.n+h2QSites x hp+1 := by
    rw [hNC]
    calc (k.o.nmax+1)^(k.o.F*(k.o.L+1)) ≤ k.o.T*(k.o.nmax+1)^(k.o.F*(k.o.L+1)) :=
          Nat.le_mul_of_pos_left _ hT
      _ ≤ _ := hc2
  calc k.o.NC*(k.o.nmax+1) ≤ k.o.NC*k.o.NC := Nat.mul_le_mul_left _ hpow
    _ ≤ (x.n+h2QSites x hp+2)*(x.n+h2QSites x hp+2) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := (sq _).symm

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKRHyp` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K2 `krec` (h2q3nkr_): the hypotheses of the spec and the loop's static facts
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The hypotheses of `H2Q3NKrecSpec` (without the depth). -/
structure KRHyp (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)
    (lim : Limits) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (k : H2Q3NGObj C x hp)
    (mem : ℕ → ℤ) (live : Set ℤ) (g grp ws kp : ℕ) (s : Fin k.ng) : Prop where
  env : H2Q3NGEnv C Q Nb M ε ps lim k mem live
  glob : H2Q3SGlobAt C k.o.G k.o.sel k.o.NC mem live g (g+(10+k.o.T*k.o.F))
  fr : k.fr₃ ≤ g
  g_grp : g+(10+k.o.T*k.o.F) ≤ grp
  grp_ws : grp+5*k.ng ≤ ws
  ws_kp : ws+h2Q3NKWs k.o ≤ kp
  grpIn : oracleLightDenseSpan live grp (5*k.ng)
  sp : kp+(2+2*k.o.F)+h2Q3NKCnt k.o (k.gd s)*(2*k.o.F) ≤ lim.space
  std : Std lim
  w2 : ((h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) k.o.L : ℕ) : ℤ) ≤ lim.word
  w4 : ((((x.n+h2QSites x hp+2)^2 : ℕ) : ℤ) ≤ lim.word)

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {k : H2Q3NGObj C x hp} {mem : ℕ → ℤ} {live : Set ℤ} {g grp ws kp : ℕ} {s : Fin k.ng}

theorem KRHyp.rec' (H : KRHyp C Q Nb M ε ps lim k mem live g grp ws kp s) :
    ∃ (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length),
      k.Rec Q Nb M ε ps lim hn source plan b hb mem live := H.env

/-- The word bounds, as natural numbers. -/
theorem KRHyp.words (H : KRHyp C Q Nb M ε ps lim k mem live g grp ws kp s) :
    2^(14*h2QSites x hp+10) ≤ lim.word.toNat := by
  have h1 := h2q3nkr_uw_ge (h2QSites x hp) k.o.L
  have h2 : 1 ≤ h2Q3SOwnW C := h2Q3SOwnW_pos C
  have h3 : h2Q3SUnitWord (h2QSites x hp) k.o.L ≤ h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) k.o.L :=
    Nat.le_mul_of_pos_left _ h2
  have := H.w2
  omega

theorem KRHyp.words' (H : KRHyp C Q Nb M ε ps lim k mem live g grp ws kp s) :
    ((2^(14*h2QSites x hp+10) : ℕ) : ℤ) ≤ lim.word := by
  have h1 := H.words
  have h2 := H.std.const_le
  calc ((2^(14*h2QSites x hp+10) : ℕ) : ℤ) ≤ ((lim.word.toNat : ℕ) : ℤ) := by exact_mod_cast h1
    _ = lim.word := Int.toNat_of_nonneg (by omega)

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKRStat` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K2 `krec` (h2q3nkr_): the static facts of the unit loop after the digits
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {k : H2Q3NGObj C x hp} {mem : ℕ → ℤ} {live : Set ℤ} {g grp ws kp : ℕ} {s : Fin k.ng}

theorem h2q3nkr_sumB_le (σ : KRSem k) (hnS : ∀ f, ((k.o.G.fam σ.τ).U f).n ≤ h2QSites x hp) :
    KRSumB σ k.o.F ≤ k.o.F*(2*(1+2^(h2QSites x hp))) := by
  unfold KRSumB
  calc ∑ f ∈ Finset.range k.o.F, 2*(1+2^(KRnn σ f)) ≤
      ∑ f ∈ Finset.range k.o.F, 2*(1+2^(h2QSites x hp)) := by
        refine Finset.sum_le_sum fun f hf => ?_
        have : KRnn σ f ≤ h2QSites x hp := by
          unfold KRnn
          split_ifs with h
          · exact hnS _
          · omega
        have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) this
        omega
    _ = _ := by simp

theorem h2q3nkr_sumn (σ : KRSem k) (hs : ∑ f, ((k.o.G.fam σ.τ).U f).n = h2QSites x hp) :
    (∑ f : Fin k.o.F, (((k.o.G.fam σ.τ).U f).n+1)) = h2QSites x hp + k.o.F := by
  rw [Finset.sum_add_distrib, hs]; simp

/-- The static facts after the digits. -/
theorem h2q3nkr_mkstat (H : KRHyp C Q Nb M ε ps lim k mem live g grp ws kp s)
    (σ : KRSem k) (t : ℕ)
    (hgd : k.gd s = h2Q3NDescW k.o.F t σ.τ.val σ.code
      (fun f => ((σ.p f).val : ℤ)) (fun f => (h2Q3WordCode (σ.ω f) : ℤ)))
    (t0 : SlSt)
    (hμ : ∀ y, (y < ws ∨ ws+k.o.F*((k.o.G.fam σ.τ).L+1) ≤ y) → t0.μ y = mem y)
    (hr : live ⊆ t0.r)
    (hdig : ∀ (f : Fin k.o.F) (e : Fin ((k.o.G.fam σ.τ).L+1)),
      t0.μ (ws+f.val*((k.o.G.fam σ.τ).L+1)+e.val) =
        ((h2Q3ClsOf (k.o.G.fam σ.τ) σ.code f e : ℕ) : ℤ))
    (hdIn : H2Q3SIn t0.r 0 (ws+k.o.F*((k.o.G.fam σ.τ).L+1)) ws (k.o.F*((k.o.G.fam σ.τ).L+1))) :
    KRStat lim σ t0 g (ws+k.o.F*((k.o.G.fam σ.τ).L+1)) ws (k.gdT+s.val*(k.o.F+k.o.F+3))
      (ws+k.o.F*((k.o.G.fam σ.τ).L+1))
      (ws+k.o.F*((k.o.G.fam σ.τ).L+1)+11+3*((k.o.G.fam σ.τ).L+1))
      (ws+k.o.F*((k.o.G.fam σ.τ).L+1)+11+3*((k.o.G.fam σ.τ).L+1)+(k.o.F+k.o.F))
      (ws+h2Q3NKWs k.o) := by
  obtain ⟨hn, source, plan, b, hb, hR⟩ := H.rec'
  obtain ⟨hFS, hnS, hL, hNC, hsum, hK⟩ := h2q3nkr_facts k hR
  obtain ⟨hdc1, hdc2, hdc3, hdc4, hdc5, hdc6⟩ := h2q3nkr_desc k hR s σ t hgd
  have hcode : σ.code < k.o.NC := h2q3s7c_glob_code H.glob σ.τ σ.c
  have hWw := H.words
  have hKW : h2Q3NKWs k.o = k.o.F*(k.o.L+1)+h2Q3SCtxW k.o.L+(h2QSites x hp+k.o.L+8)+
      k.o.F*(2*2^(h2QSites x hp)+4)+16 := rfl
  have hLσ := hL σ.τ
  have hsumB := h2q3nkr_sumB_le σ (hnS σ.τ)
  have hrr : k.r₃+5 ≤ k.fr₃ := by
    obtain ⟨-, -, -, -, h, -⟩ := hR; exact h
  have hTF := Nat.zero_le (k.o.T*k.o.F)
  have hsp := H.sp
  have hws := H.ws_kp
  have hgg := H.g_grp
  have hfr := H.fr
  have hga := H.grp_ws
  have h2 : 1 ≤ h2Q3SOwnW C := h2Q3SOwnW_pos C
  have h3 : h2Q3SUnitWord (h2QSites x hp) k.o.L ≤ h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) k.o.L :=
    Nat.le_mul_of_pos_left _ h2
  refine ⟨?_, by omega, le_rfl, hcode, hdig, hdIn, H.std, ?_, ?_, hnS σ.τ, ?_, ?_, rfl, rfl, rfl, ?_⟩
  · exact h2q3s7c_globAt_frame C H.glob (fun z hz => hμ z (Or.inl (by omega))) hr (by omega)
  · rw [hLσ]; exact le_trans (by exact_mod_cast h3) H.w2
  · rw [hLσ]; exact H.w2
  · rw [h2q3nkr_sumn σ (hsum σ.τ)]
    have := h2q3nkr_sumw (h2QSites x hp) k.o.F hFS
    have := h2q3nkr_uw_ge (h2QSites x hp) k.o.L
    have h4 : (h2QSites x hp + k.o.F : ℕ) ≤ h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) k.o.L := by omega
    exact le_trans (by exact_mod_cast h4) H.w2
  · intro f
    obtain ⟨c1, c2⟩ := hdc4 f
    refine ⟨?_, ?_, by omega⟩
    · rw [hμ _ (Or.inl (by omega))]; exact c1
    · exact hr c2
  · rw [hLσ]
    rw [hKW]
    unfold h2Q3SCtxW
    have e1 : k.o.F*(2*(1+2^(h2QSites x hp))) = k.o.F*(2*2^(h2QSites x hp))+2*k.o.F := by ring
    have e2 : k.o.F*(2*2^(h2QSites x hp)+4) = k.o.F*(2*2^(h2QSites x hp))+4*k.o.F := by ring
    have e3 : k.o.F*(k.o.L+1) = k.o.F*k.o.L+k.o.F := by ring
    omega

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKRHead` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K2 `krec` (h2q3nkr_): the head, the loads and the digits
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {P : Program} {d B : ℕ} {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} {k : H2Q3NGObj C x hp} {mem : ℕ → ℤ} {live : Set ℤ} {g grp ws kp : ℕ}
    {s : Fin k.ng}

/-- The state after the two preludes. -/
theorem h2q3nkr_pre (hB : (B : ℤ) ≤ lim.word) (hBsp : lim.space ≤ B) (hB5 : 5 ≤ B)
    (H : KRHyp C Q Nb M ε ps lim k mem live g grp ws kp s)
    (σ : KRSem k) (t : ℕ)
    (hgd : k.gd s = h2Q3NDescW k.o.F t σ.τ.val σ.code
      (fun f => ((σ.p f).val : ℤ)) (fun f => (h2Q3WordCode (σ.ω f) : ℤ))) :
    let s0 := m3init [k.r₃, g, grp, s.val, ws, kp] mem live
    smOk h2q3nkuE0 lim P d B h2q3nkrPA s0 ∧
    smOk h2q3nkuE0 lim P d B h2q3nkrPB (smRun h2q3nkuE0 h2q3nkrPA s0) ∧
    (let t2 := smRun h2q3nkuE0 h2q3nkrPB (smRun h2q3nkuE0 h2q3nkrPA s0)
     t2.μ = mem ∧ t2.r = live ∧ t2.ρ 1 = g ∧ t2.ρ 2 = grp ∧ t2.ρ 3 = s.val ∧ t2.ρ 4 = ws ∧
      t2.ρ 5 = kp ∧ t2.ρ 8 = k.o.F ∧ t2.ρ 9 = (k.o.G.fam σ.τ).L ∧
      t2.ρ 13 = k.gdT+s.val*(k.o.F+k.o.F+3) ∧ t2.ρ 14 = σ.τ.val ∧ t2.ρ 15 = σ.code ∧
      t2.ρ 18 = k.o.entC σ.τ σ.c ∧ t2.ρ 20 = ws+k.o.F*((k.o.G.fam σ.τ).L+1) ∧
      t2.ρ 21 = ws+k.o.F*((k.o.G.fam σ.τ).L+1)+11+3*((k.o.G.fam σ.τ).L+1) ∧
      t2.ρ 22 = ws+k.o.F*((k.o.G.fam σ.τ).L+1)+11+3*((k.o.G.fam σ.τ).L+1)+(k.o.F+k.o.F)) := by
  intro s0
  obtain ⟨hn, source, plan, b, hb, hR⟩ := H.rec'
  obtain ⟨hFS, hnS, hL, hNC, hsum, hK⟩ := h2q3nkr_facts k hR
  obtain ⟨hdc1, -⟩ := h2q3nkr_desc k hR s σ t hgd
  have hgsp : g+(10+k.o.T*k.o.F) ≤ lim.space := by
    have h1 := H.g_grp; have h2 := H.grp_ws; have h3 := H.ws_kp; have h4 := H.sp
    have h5 := Nat.zero_le (h2Q3NKCnt k.o (k.gd s)*(2*k.o.F)); omega
  obtain ⟨pol, entTab, hrd⟩ := h2q3nkr_rd k hR g s σ t hgd H.glob H.fr hgsp
  have hrr : k.r₃+5 ≤ k.fr₃ := by
    obtain ⟨-, -, -, -, h, -⟩ := hR; exact h
  have hs0 : ∀ x, s0.ρ x = [k.r₃, g, grp, s.val, ws, kp].getD x 0 := fun x => rfl
  have hs0μ : s0.μ = mem := rfl
  have hs0r : s0.r = live := rfl
  have hTF := Nat.zero_le (k.o.T*k.o.F)
  have hws := H.ws_kp
  have hsp := H.sp
  have hKW : h2Q3NKWs k.o = k.o.F*(k.o.L+1)+h2Q3SCtxW k.o.L+(h2QSites x hp+k.o.L+8)+
      k.o.F*(2*2^(h2QSites x hp)+4)+16 := rfl
  have hLσ := hL σ.τ
  have hdc1' : k.gdT+s.val*(k.o.F+k.o.F+3)+3+(k.o.F+k.o.F) ≤ lim.space := by
    have := H.g_grp; have := H.fr; have := hdc1; omega
  have hmul : s.val*(k.o.F+k.o.F+3)+k.gdT ≤ lim.space := by omega
  have hFB : k.o.F+k.o.F+3 ≤ B := by omega
  have hpa := h2q3nkr_pa_ok (E := h2q3nkuE0) (lim := lim) (P := P) (d := d) (B := B) s0 k.r₃ g s.val
    k.o.r₀ k.gdT k.o.F (k.o.G.fam σ.τ).L k.o.NC σ.τ.val σ.code pol entTab (k.o.entC σ.τ σ.c)
    (hs0 0) (hs0 1) (hs0 3) hrd hBsp hB5 hmul hFB
  have hpr := h2q3nkr_pa_run h2q3nkuE0 s0 k.r₃ g s.val k.o.r₀ k.gdT k.o.F (k.o.G.fam σ.τ).L k.o.NC
    σ.τ.val σ.code (hs0 0) (hs0 1) (hs0 3) hrd.h1.1 hrd.h2.1 hrd.h3.1 hrd.h4.1 hrd.h5.1 hrd.h6.1
    hrd.h7.1
  obtain ⟨q6, q7, q8, q9, q10, q12, q13, q14, q15, qo, qm, qr⟩ := hpr
  set t1 := smRun h2q3nkuE0 h2q3nkrPA s0 with ht1
  have hrd1 : KRRd t1.μ t1.r lim.space k.r₃ g s.val k.o.r₀ k.gdT k.o.F (k.o.G.fam σ.τ).L k.o.NC
      σ.τ.val σ.code pol entTab (k.o.entC σ.τ σ.c) := by rw [qm, qr]; exact hrd
  have h4 : t1.ρ 4 = ws := by rw [qo 4 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)]; rfl
  have hend : ws+k.o.F*((k.o.G.fam σ.τ).L+1)+11+3*((k.o.G.fam σ.τ).L+1)+(k.o.F+k.o.F) ≤ B := by
    rw [hLσ]; rw [hKW] at hws
    unfold h2Q3SCtxW at hws
    have e2 : k.o.F*(2*2^(h2QSites x hp)+4) = k.o.F*(2*2^(h2QSites x hp))+4*k.o.F := by ring
    have e3 : k.o.F*(k.o.L+1) = k.o.F*k.o.L+k.o.F := by ring
    omega
  have hpb := h2q3nkr_pb_ok (E := h2q3nkuE0) (lim := lim) (P := P) (d := d) (B := B) t1 k.r₃ g s.val
    k.o.r₀ k.gdT k.o.F (k.o.G.fam σ.τ).L k.o.NC σ.τ.val σ.code pol entTab (k.o.entC σ.τ σ.c) ws hrd1 h4 q6 q8 q9
    q10 q14 q15 hBsp hB5 hend
  obtain ⟨r16, r17, r18, r19, r20, r21, r22, ro, rm, rr⟩ := h2q3nkr_pb_run h2q3nkuE0 t1 k.o.r₀
    k.o.F (k.o.G.fam σ.τ).L k.o.NC σ.τ.val σ.code pol entTab (k.o.entC σ.τ σ.c) ws h4 q6 q8 q9 q10
    q14 q15 hrd1.h8.1 hrd1.h9.1 hrd1.h10.1
  have hq : ∀ x, x ≠ 6 → x ≠ 7 → x ≠ 8 → x ≠ 9 → x ≠ 10 → x ≠ 12 → x ≠ 13 → x ≠ 14 → x ≠ 15 →
      x ≠ 16 → x ≠ 17 → x ≠ 18 → x ≠ 19 → x ≠ 20 → x ≠ 21 → x ≠ 22 →
      (smRun h2q3nkuE0 h2q3nkrPB t1).ρ x = s0.ρ x := fun x a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
      a13 a14 a15 a16 => by
    rw [ro x a10 a11 a12 a13 a14 a15 a16, qo x a1 a2 a3 a4 a5 a6 a7 a8 a9]
  refine ⟨hpa, hpb, ?_⟩
  have o8 : (smRun h2q3nkuE0 h2q3nkrPB t1).ρ 8 = k.o.F := by
    rw [ro 8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact q8
  have o9 : (smRun h2q3nkuE0 h2q3nkrPB t1).ρ 9 = (k.o.G.fam σ.τ).L := by
    rw [ro 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact q9
  have o13 : (smRun h2q3nkuE0 h2q3nkrPB t1).ρ 13 = k.gdT+s.val*(k.o.F+k.o.F+3) := by
    rw [ro 13 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact q13
  have o14 : (smRun h2q3nkuE0 h2q3nkrPB t1).ρ 14 = σ.τ.val := by
    rw [ro 14 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact q14
  have o15 : (smRun h2q3nkuE0 h2q3nkrPB t1).ρ 15 = σ.code := by
    rw [ro 15 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact q15
  show (smRun h2q3nkuE0 h2q3nkrPB t1).μ = mem ∧ _
  refine ⟨by rw [rm, qm]; rfl, by rw [rr, qr]; rfl, hq 1 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega), hq 2 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega), hq 3 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega), hq 4 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega), hq 5 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega), o8, o9, o13, o14, o15, r18, r20, r21, r22⟩

/-- The head: the loads and the digits. -/
theorem h2q3nkr_head (hB : (B : ℤ) ≤ lim.word) (hBsp : lim.space ≤ B) (hB5 : 5 ≤ B) {cd : ℕ}
    {A : H2Q3NKAddr} (Hc : H2Q3NCdigL C cd A.cdig P)
    (H : KRHyp C Q Nb M ε ps lim k mem live g grp ws kp s) (hd : d+3 ≤ lim.depth)
    (σ : KRSem k) (t : ℕ)
    (hgd : k.gd s = h2Q3NDescW k.o.F t σ.τ.val σ.code
      (fun f => ((σ.p f).val : ℤ)) (fun f => (h2Q3WordCode (σ.ω f) : ℤ))) :
    IEnds lim P d (smStmt h2q3nkrPA ;; (smStmt h2q3nkrPB ;;
      (.call A.cdig [v 1, v 14, v 15, v 4] 23 ;; .set 23 (Light.k 0))))
      ⟨frame [(k.r₃ : ℤ),(g : ℤ),(grp : ℤ),(s.val : ℤ),(ws : ℤ),(kp : ℤ)], mem⟩ live
      (220+cd*((k.o.F*((k.o.G.fam σ.τ).L+1)+1)*((k.o.G.fam σ.τ).nmax+2)))
      fun σ' r' => ∃ t0 : SlSt, σ' = t0.σ ∧ t0.r ⊆ r' ∧
        KRStat lim σ t0 g (ws+k.o.F*((k.o.G.fam σ.τ).L+1)) ws (k.gdT+s.val*(k.o.F+k.o.F+3))
          (ws+k.o.F*((k.o.G.fam σ.τ).L+1))
          (ws+k.o.F*((k.o.G.fam σ.τ).L+1)+11+3*((k.o.G.fam σ.τ).L+1))
          (ws+k.o.F*((k.o.G.fam σ.τ).L+1)+11+3*((k.o.G.fam σ.τ).L+1)+(k.o.F+k.o.F))
          (ws+h2Q3NKWs k.o) ∧
        live ⊆ t0.r ∧ (∀ y, (y < ws ∨ ws+k.o.F*((k.o.G.fam σ.τ).L+1) ≤ y) → t0.μ y = mem y) ∧
        t0.ρ 1 = g ∧ t0.ρ 2 = grp ∧ t0.ρ 3 = s.val ∧ t0.ρ 4 = ws ∧ t0.ρ 5 = kp ∧
        t0.ρ 8 = k.o.F ∧ t0.ρ 13 = k.gdT+s.val*(k.o.F+k.o.F+3) ∧ t0.ρ 14 = σ.τ.val ∧
        t0.ρ 15 = σ.code ∧ t0.ρ 18 = k.o.entC σ.τ σ.c ∧
        t0.ρ 20 = ws+k.o.F*((k.o.G.fam σ.τ).L+1) ∧
        t0.ρ 21 = ws+k.o.F*((k.o.G.fam σ.τ).L+1)+11+3*((k.o.G.fam σ.τ).L+1) ∧
        t0.ρ 22 = ws+k.o.F*((k.o.G.fam σ.τ).L+1)+11+3*((k.o.G.fam σ.τ).L+1)+(k.o.F+k.o.F) := by
  obtain ⟨hok1, hok2, hμ2, hr2, e1, e2, e3, e4, e5, e8, e9, e13, e14, e15, e18, e20, e21, e22⟩ :=
    h2q3nkr_pre hB hBsp hB5 H σ t hgd
  obtain ⟨hn, source, plan, b, hb, hR⟩ := H.rec'
  obtain ⟨hFS, hnS, hL, hNC, hsum, hK⟩ := h2q3nkr_facts k hR
  have hcode : σ.code < k.o.NC := h2q3s7c_glob_code H.glob σ.τ σ.c
  set s0 := m3init [k.r₃, g, grp, s.val, ws, kp] mem live with hs0
  have hσ0 : s0.σ = ⟨frame [(k.r₃ : ℤ),(g : ℤ),(grp : ℤ),(s.val : ℤ),(ws : ℤ),(kp : ℤ)], mem⟩ := by
    rw [hs0, m3init_σ]; rfl
  rw [← hσ0]
  set t1 := smRun h2q3nkuE0 h2q3nkrPA s0 with ht1
  set t2 := smRun h2q3nkuE0 h2q3nkrPB t1 with ht2
  refine IEnds.mono (T := 100+(100+(cd*((k.o.F*((k.o.G.fam σ.τ).L+1)+1)*((k.o.G.fam σ.τ).nmax+2))+8)))
    ?_ (by omega) (fun _ _ h => h)
  refine h2q3nku_seq (T1 := 100) ((smIEnds h2q3nkuE0 hB h2q3nkrPA s0 live (Set.Subset.refl _) hok1).mono
    (by simp [smCost, h2q3nkrPA, Sm.cost, Expr.cost]) (fun σ r h => h)) ?_
  rintro σ1 r1 ⟨rfl, hr1⟩
  refine h2q3nku_seq (T1 := 100) ((smIEnds h2q3nkuE0 hB h2q3nkrPB t1 r1 hr1 hok2).mono
    (by simp [smCost, h2q3nkrPB, Sm.cost, Expr.cost]) (fun σ r h => h)) ?_
  rintro σ2 r2 ⟨rfl, hr2'⟩
  have hr2l : live ⊆ r2 := by rw [← hr2]; exact hr2'
  have hgsp : g+(10+k.o.T*k.o.F) ≤ lim.space := by
    have h1 := H.g_grp; have h2 := H.grp_ws; have h3 := H.ws_kp; have h4 := H.sp
    have h5 := Nat.zero_le (h2Q3NKCnt k.o (k.gd s)*(2*k.o.F)); omega
  have hLσ := hL σ.τ
  have hKW : h2Q3NKWs k.o = k.o.F*(k.o.L+1)+h2Q3SCtxW k.o.L+(h2QSites x hp+k.o.L+8)+
      k.o.F*(2*2^(h2QSites x hp)+4)+16 := rfl
  have hdgsp : ws+k.o.F*((k.o.G.fam σ.τ).L+1) ≤ lim.space := by
    have h3 := H.ws_kp; have h4 := H.sp
    have h5 := Nat.zero_le (h2Q3NKCnt k.o (k.gd s)*(2*k.o.F))
    rw [hLσ]; rw [hKW] at h3; omega
  have hG2 : H2Q3SGlobAt C k.o.G k.o.sel k.o.NC mem r2 g (g+(10+k.o.T*k.o.F)) :=
    h2q3s7c_globAt_frame C H.glob (fun z hz => rfl) hr2l le_rfl
  have hwd : ((k.o.NC*((k.o.G.fam σ.τ).nmax+1) : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast hNC σ.τ) H.w4
  have hcd := Hc lim (d+1) k.o.D k.o.hc k.o.G k.o.sel k.o.NC mem r2 g (g+(10+k.o.T*k.o.F)) σ.τ
    σ.code ws hG2 hcode (by have := H.g_grp; have := H.grp_ws; omega) hdgsp H.std (by omega) hwd
  have hvals : (([v 1, v 14, v 15, v 4] : List Expr).map (slEv t2.ρ)).map (fun z : ℕ => (z : ℤ)) =
      [(g : ℤ), (σ.τ.val : ℤ), (σ.code : ℤ), (ws : ℤ)] := by
    simp [slEv, e1, e14, e15, e4]
  have hcd' : IMeets lim P A.cdig (d+1) ((([v 1, v 14, v 15, v 4] : List Expr).map (slEv t2.ρ)).map
      (fun z : ℕ => (z : ℤ))) t2.μ r2 (cd*((k.o.F*((k.o.G.fam σ.τ).L+1)+1)*((k.o.G.fam σ.τ).nmax+2)))
      (fun _ μ' r' => SameOutside mem μ' ws (k.o.F*((k.o.G.fam σ.τ).L+1)) ∧ r2 ⊆ r' ∧
        H2Q3SIn r' 0 (ws+k.o.F*((k.o.G.fam σ.τ).L+1)) ws (k.o.F*((k.o.G.fam σ.τ).L+1)) ∧
        ∀ (f : Fin k.o.F) (e : Fin ((k.o.G.fam σ.τ).L+1)),
          μ' (ws+f.val*((k.o.G.fam σ.τ).L+1)+e.val) =
            ((h2Q3ClsOf (k.o.G.fam σ.τ) σ.code f e : ℕ) : ℤ)) := by rw [hvals, hμ2]; exact hcd
  refine ((h2q3nkr_call_zero hB A.cdig [v 1, v 14, v 15, v 4] 23 t2 r2 (by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp [slRok] <;> omega) (by omega) hcd').mono
    (by simp [Expr.cost]; omega) ?_)
  rintro σ' r' ⟨ret, μ', ⟨hso, hrr, hin, hdg⟩, rfl⟩
  have hu : ∀ i, i ≠ 23 → (Function.update t2.ρ 23 0) i = t2.ρ i := fun i hi =>
    Function.update_of_ne hi _ _
  have hμ' : ∀ y, (y < ws ∨ ws+k.o.F*((k.o.G.fam σ.τ).L+1) ≤ y) → μ' y = mem y := fun y hy => by
    have := hso y (by simp only [Outside]; omega)
    exact this
  refine ⟨⟨Function.update t2.ρ 23 0, μ', r'⟩, rfl, le_rfl, ?_, hr2l.trans hrr, hμ', ?_⟩
  · refine h2q3nkr_mkstat H σ t hgd ⟨Function.update t2.ρ 23 0, μ', r'⟩ hμ' (hr2l.trans hrr) hdg hin
  · refine ⟨(hu 1 (by omega)).trans e1, (hu 2 (by omega)).trans e2, (hu 3 (by omega)).trans e3,
      (hu 4 (by omega)).trans e4, (hu 5 (by omega)).trans e5, (hu 8 (by omega)).trans e8,
      (hu 13 (by omega)).trans e13, (hu 14 (by omega)).trans e14, (hu 15 (by omega)).trans e15,
      (hu 18 (by omega)).trans e18, (hu 20 (by omega)).trans e20, (hu 21 (by omega)).trans e21,
      (hu 22 (by omega)).trans e22⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKRMid` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K2 `krec` (h2q3nkr_): the descriptor copy stage
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem h2q3nkr_cp (hB : (B : ℤ) ≤ lim.word) (hBsp : lim.space ≤ B) (hB5 : 5 ≤ B) (t : SlSt)
    (r0 : Set ℤ) (hr0 : t.r ⊆ r0) (kp a F τ code : ℕ) (h5 : t.ρ 5 = kp) (h8 : t.ρ 8 = F)
    (h13 : t.ρ 13 = a) (h14 : t.ρ 14 = τ) (h15 : t.ρ 15 = code) (hsep : a+3+(F+F) ≤ kp)
    (hsp : kp+2+(F+F) ≤ lim.space) (hlive : ∀ i < F+F, ((a+3+i : ℕ) : ℤ) ∈ t.r)
    (hnn : ∀ i < F+F, 0 ≤ t.μ (a+3+i)) (hFB : F+F ≤ B) :
    IEnds lim P d (smStmt h2q3nkrPC ;; Stmt.for 27 (v 8 +' v 8) (smStmt h2q3nkrPD)) t.σ r0
      (100+((F+F)*((v 8 +' v 8).cost+20+7)+(v 8 +' v 8).cost+5))
      fun σ' r' => ∃ t3 : SlSt, σ' = t3.σ ∧ t3.r ⊆ r' ∧ t.r ⊆ t3.r ∧
        t3.ρ 29 = kp+(2+(F+F)) ∧ (∀ i, i ≠ 27 → i ≠ 28 → i ≠ 29 → t3.ρ i = t.ρ i) ∧
        t3.μ kp = τ ∧ t3.μ (kp+1) = code ∧ (∀ i < F+F, t3.μ (kp+2+i) = t.μ (a+3+i)) ∧
        (∀ y, (y < kp ∨ kp+2+(F+F) ≤ y) → t3.μ y = t.μ y) ∧
        (∀ i < F+F+2, ((kp+i : ℕ) : ℤ) ∈ t3.r) := by
  have hok : smOk h2q3nkuE0 lim P d B h2q3nkrPC t := by
    simp only [h2q3nkrPC, smOk, Sm.ok, Sm.step_st_nku, Sm.step_set', slRok, slEv, h5, h8, h14, h15,
      Function.update_apply, Nat.reduceEqDiff, reduceIte, and_true, add_zero]
    and_intros <;> first | trivial | omega
  have hrun : smRun h2q3nkuE0 h2q3nkrPC t =
      ⟨Function.update t.ρ 29 (kp+(2+(F+F))),
        Function.update (Function.update t.μ kp (τ : ℤ)) (kp+1) (code : ℤ),
        insert ((kp+1 : ℕ) : ℤ) (insert (kp : ℤ) t.r)⟩ := by
    simp only [smRun, h2q3nkrPC, Sm.step_st_nku, Sm.step_set', slEv, h5, h8, h14, h15]
  refine IEnds.mono (T := 100+((F+F)*((v 8 +' v 8).cost+20+7)+(v 8 +' v 8).cost+5)) ?_ le_rfl
    (fun _ _ h => h)
  refine (h2q3nku_seq (T1 := 100) ((smIEnds h2q3nkuE0 hB h2q3nkrPC t r0 hr0 hok).mono
    (by simp [smCost, h2q3nkrPC, Sm.cost, Expr.cost]) (fun σ r h => h)) ?_)
  rintro σ1 r1 ⟨rfl, hr1⟩
  rw [hrun] at hr1 ⊢
  set s1 : SlSt := ⟨Function.update t.ρ 29 (kp+(2+(F+F))),
    Function.update (Function.update t.μ kp (τ : ℤ)) (kp+1) (code : ℤ),
    insert ((kp+1 : ℕ) : ℤ) (insert (kp : ℤ) t.r)⟩ with hs1
  have hcl := h2q3nkr_copy_loop (lim := lim) (P := P) (d := d) (B := B) hB hBsp s1 r1 hr1 kp a F
    (by simp [hs1, Function.update_apply, h5]) (by simp [hs1, Function.update_apply, h8])
    (by simp [hs1, Function.update_apply, h13]) hsep hsp
    (fun i hi => by
      show ((a+3+i : ℕ) : ℤ) ∈ insert ((kp+1 : ℕ) : ℤ) (insert (kp : ℤ) t.r)
      exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hlive i hi)))
    (fun i hi => by
      show 0 ≤ Function.update (Function.update t.μ kp (τ : ℤ)) (kp+1) (code : ℤ) (a+3+i)
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hnn i hi)
    hB5 hFB
  refine hcl.mono le_rfl ?_
  rintro σ' r' ⟨t3, rfl, hr3, hsub, hμ, hlv, hρ⟩
  refine ⟨t3, rfl, hr3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun z hz => hsub (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hz))
  · rw [hρ 29 (by omega) (by omega)]; simp [hs1]
  · intro i h27 h28 h29
    rw [hρ i h27 h28]; simp [hs1, Function.update_apply, h29]
  · rw [hμ]; simp [KRcm, hs1, Function.update_apply]
  · rw [hμ]; simp [KRcm, hs1, Function.update_apply]
  · intro i hi
    rw [hμ]
    simp only [KRcm, hs1]
    rw [if_pos ⟨by omega, by omega⟩, show kp+2+i-(kp+2) = i by omega]
    simp only [Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega)]
  · intro y hy
    rw [hμ]
    simp only [KRcm, hs1]
    rw [if_neg (by omega)]
    simp only [Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega)]
  · intro i hi
    by_cases h : i < 2
    · interval_cases i
      · exact hsub (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) |> fun h => by simpa using h
      · exact hsub (Set.mem_insert _ _) |> fun h => by simpa using h
    · have := hlv (i-2) (by omega)
      rwa [show kp+2+(i-2) = kp+i by omega] at this

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKRPM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K2 `krec` (h2q3nkr_): the product of the option lists is the key list
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {k : H2Q3NGObj C x hp}

theorem h2q3nkr_pm_nodup (σ : KRSem k) (items : Fin k.o.F → List (List ℤ))
    (hP : ∀ f, KRProps σ f (items f)) : (h2Q3NProd [] (List.ofFn items)).Nodup := by
  refine h2q3nkr_prod_nodup _ (fun l hl => ?_) (fun l hl it hit => ?_)
  · obtain ⟨f, rfl⟩ := List.mem_ofFn.1 hl
    exact (hP f).1
  · obtain ⟨f, rfl⟩ := List.mem_ofFn.1 hl
    exact (hP f).2.1 it hit

theorem h2q3nkr_pm_mem (σ : KRSem k) (items : Fin k.o.F → List (List ℤ))
    (hP : ∀ f, KRProps σ f (items f)) (kw : List ℤ) :
    kw ∈ h2Q3NProd [] (List.ofFn items) ↔
      ∃ kk : ∀ f, Option (UnitAct.RawKey ((k.o.G.fam σ.τ).U f)),
        (∀ f κ, kk f = some κ →
          (k.o.act σ.τ σ.c f).KeyFits ((k.o.G.fam σ.τ).clsρ σ.c f) (σ.p f) (σ.ω f) κ) ∧
        kw = (List.finRange k.o.F).flatMap fun f => h2Q3NKeyW _ (kk f) := by
  rw [h2q3nkr_prod_mem_fin]
  constructor
  · rintro ⟨kws, hk, rfl⟩
    have h : ∀ f, ∃ ko : Option (UnitAct.RawKey ((k.o.G.fam σ.τ).U f)),
        (∀ κ, ko = some κ → (σ.A f).KeyFits (σ.ρ f) (σ.p f) (σ.ω f) κ) ∧
        kws f = h2Q3NKeyW _ ko := fun f => ((hP f).2.2.2 (kws f)).1 (hk f)
    choose kk hkk hkw using h
    refine ⟨kk, fun f κ h => hkk f κ h, ?_⟩
    rw [show kws = fun f => h2Q3NKeyW _ (kk f) from funext hkw]
  · rintro ⟨kk, hkk, rfl⟩
    exact ⟨fun f => h2Q3NKeyW _ (kk f), fun f => ((hP f).2.2.2 _).2 ⟨kk f, hkk f, rfl⟩, rfl⟩

theorem h2q3nkr_pm_len (s : Fin k.ng) (σ : KRSem k) (t : ℕ)
    (hgd : k.gd s = h2Q3NDescW k.o.F t σ.τ.val σ.code
      (fun f => ((σ.p f).val : ℤ)) (fun f => (h2Q3WordCode (σ.ω f) : ℤ)))
    (items : Fin k.o.F → List (List ℤ)) (hP : ∀ f, KRProps σ f (items f)) :
    (h2Q3NProd [] (List.ofFn items)).length = h2Q3NKCnt k.o (k.gd s) := by
  rw [hgd]
  exact h2q3nkr_kcnt_eq k.o σ.τ σ.c σ.hv σ.p σ.ω t _ (h2q3nkr_pm_nodup σ items hP)
    (h2q3nkr_pm_mem σ items hP)

theorem h2q3nkr_pm_prod (items : Fin k.o.F → List (List ℤ)) :
    (∏ f, (items f).length) = (h2Q3NProd [] (List.ofFn items)).length := by
  rw [h2q3nkr_prod_length, List.map_ofFn]
  rw [List.prod_ofFn]; rfl

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKRProd` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K2 `krec` (h2q3nkr_): the `prod` call
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem h2q3nkr_span_of {r : Set ℤ} {a n : ℕ} (h : ∀ i < n, ((a+i : ℕ) : ℤ) ∈ r) :
    oracleLightDenseSpan r a n := by
  intro i hi0 hi
  lift i to ℕ using hi0
  have := h i (by exact_mod_cast hi)
  simpa using this

/-- The call of `prod` with the empty header. -/
theorem h2q3nkr_prod_call (hB : (B : ℤ) ≤ lim.word) {cp : ℕ} {A : H2Q3NKAddr}
    (Hp : H2Q3NProdL cp A.prod P) (hS : Std lim) (hd : d+3 ≤ lim.depth) (t3 : SlSt) (r0 : Set ℤ)
    (hr0 : t3.r ⊆ r0) (F tab out : ℕ) (h8 : t3.ρ 8 = F) (h21 : t3.ρ 21 = tab)
    (h29 : t3.ρ 29 = out) (items : Fin F → List (List ℤ)) (ptr : Fin F → ℕ)
    (hw : ∀ f, ∀ it ∈ items f, it.length = 2)
    (hit : ∀ f : Fin F, KRItem t3.μ r0 tab f.val (ptr f) (items f) ∧ ptr f+(items f).length*2 ≤ out)
    (htab : tab+2*F ≤ out) (hsp : out+(∏ f, (items f).length)*(0+F*2) ≤ lim.space)
    (hword : (((∏ f, (items f).length)*(0+F*2+1)+F : ℕ) : ℤ) ≤ lim.word) (hF : F ≤ B) (hout : out ≤ B) (hB5 : 5 ≤ B) :
    IEnds lim P d (.call A.prod [v 8, v 21, v 29, Light.k 0, Light.k 2, v 29] 30) t3.σ r0
      (cp*((∏ f, (items f).length)*(0+F*2+1)+F+1)+14)
      fun σ' r' => ∃ t4 : SlSt, σ' = t4.σ ∧ t4.r ⊆ r' ∧ r0 ⊆ t4.r ∧
        t4.ρ 30 = ∏ f, (items f).length ∧ (∀ i, i ≠ 30 → t4.ρ i = t3.ρ i) ∧
        SameOutside t3.μ t4.μ out ((∏ f, (items f).length)*(0+F*2)) ∧
        oracleLightDenseSpan t4.r out ((∏ f, (items f).length)*(0+F*2)) ∧
        Seg t4.μ out (h2Q3NProd [] (List.ofFn items)).flatten := by
  have hvals : (([v 8, v 21, v 29, Light.k 0, Light.k 2, v 29] : List Expr).map (slEv t3.ρ)).map
      (fun z : ℕ => (z : ℤ)) = [(F : ℤ), (tab : ℤ), (out : ℤ), ((0 : ℕ) : ℤ), ((2 : ℕ) : ℤ),
        (out : ℤ)] := by
    simp [slEv, h8, h21, h29]
  have hspan : oracleLightDenseSpan r0 tab (2*F) := by
    refine h2q3nkr_span_of fun i hi => ?_
    have hi' : i < 2*F := hi
    have hf : i/2 < F := by omega
    have := (hit ⟨i/2, hf⟩).1
    obtain ⟨-, -, -, m1, m2⟩ := this
    rcases Nat.even_or_odd' i with ⟨m, hm | hm⟩
    · have : m = i/2 := by omega
      subst this
      rw [show tab+i = tab+2*(i/2) by omega]; exact m1
    · have : m = i/2 := by omega
      subst this
      rw [show tab+i = tab+2*(i/2)+1 by omega]; exact m2
  have hp := Hp lim (d+1) F tab out 0 2 out [] items ptr t3.μ r0 hS (by omega) rfl hw
    (fun f => ⟨(hit f).1.1, (hit f).1.2.1, (hit f).1.2.2.1, (hit f).2⟩)
    hspan htab (by intro i hi; simp at hi) (fun i h0 hi => by simp at hi; omega) le_rfl hsp hword
  have hcall := h2q3nkr_call_nat hB A.prod [v 8, v 21, v 29, Light.k 0, Light.k 2, v 29] 30 t3 r0
    (by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [slRok, h8, h21, h29] <;> omega)
    (d := d) (by omega) (T' := cp*((∏ f, (items f).length)*(0+F*2+1)+F+1))
    (R := fun ret μ' r' => ret = (((∏ f, (items f).length : ℕ)) : ℤ) ∧
      SameOutside t3.μ μ' out ((∏ f, (items f).length)*(0+F*2)) ∧ r0 ⊆ r' ∧
      oracleLightDenseSpan r' out ((∏ f, (items f).length)*(0+F*2)) ∧
      Seg μ' out (h2Q3NProd [] (List.ofFn items)).flatten)
    (by rw [hvals]; exact hp) (by rintro ret μ' r' ⟨rfl, -⟩; positivity)
  refine (hcall.mono (by simp [Expr.cost]; omega) ?_)
  rintro σ' r' ⟨ret, μ', ⟨rfl, hso, hrr, hdn, hseg⟩, rfl⟩
  refine ⟨⟨Function.update t3.ρ 30 (∏ f, (items f).length), μ', r'⟩, rfl, le_rfl, hrr, ?_, ?_, hso, hdn, hseg⟩
  · simp [Int.toNat_natCast]
  · intro i hi; simp [Function.update_apply, hi]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKRTail` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K2 `krec` (h2q3nkr_): the record stores and the return register
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

def h2q3nkrPF : List Sm :=
  [.ld 31 (v 13 +' Light.k 2), .set 32 (v 2 +' (Light.k 5 *' v 3)), .st (v 32) (v 31),
    .st (v 32 +' Light.k 1) (v 18), .st (v 32 +' Light.k 2) (v 30), .st (v 32 +' Light.k 3) (v 5),
    .st (v 32 +' Light.k 4) (v 29), .set 0 (v 29 +' (v 30 *' (v 8 +' v 8)))]

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem h2q3nkr_tail (hB : (B : ℤ) ≤ lim.word) (hBsp : lim.space ≤ B) (hB5 : 5 ≤ B) (t4 : SlSt)
    (r0 : Set ℤ) (hr0 : t4.r ⊆ r0) (grp sn kp a F ent out rows tag : ℕ) (h2 : t4.ρ 2 = grp)
    (h3 : t4.ρ 3 = sn) (h5 : t4.ρ 5 = kp) (h8 : t4.ρ 8 = F) (h13 : t4.ρ 13 = a)
    (h18 : t4.ρ 18 = ent) (h29 : t4.ρ 29 = out) (h30 : t4.ρ 30 = rows)
    (htag : t4.μ (a+2) = (tag : ℤ)) (hlv : ((a+2 : ℕ) : ℤ) ∈ t4.r) (ha : a+2 < lim.space)
    (hrec : grp+5*sn+5 ≤ lim.space) (hret : out+rows*(F+F) ≤ lim.space) (hFF : F+F ≤ lim.space) :
    IEnds lim P d (smStmt h2q3nkrPF) t4.σ r0 200 fun σ' r' =>
      ∃ t5 : SlSt, σ' = t5.σ ∧ t5.r ⊆ r' ∧ t4.r ⊆ t5.r ∧ t5.ρ 0 = out+rows*(F+F) ∧
        Seg t5.μ (grp+5*sn) [(tag : ℤ), (ent : ℤ), (rows : ℤ), (kp : ℤ), (out : ℤ)] ∧
        (∀ y, (y < grp+5*sn ∨ grp+5*sn+5 ≤ y) → t5.μ y = t4.μ y) ∧
        (∀ i < 5, ((grp+5*sn+i : ℕ) : ℤ) ∈ t5.r) := by
  have hrd : t4.μ (a+2) = (tag : ℤ) := htag
  have hok : smOk h2q3nkuE0 lim P d B h2q3nkrPF t4 := by
    simp only [h2q3nkrPF, smOk, Sm.ok, Sm.step_ld', Sm.step_set', Sm.step_st_nku, slRok, slEv, h2, h3,
      h5, h8, h13, h18, h29, h30, Function.update_apply, Nat.reduceEqDiff, reduceIte, and_true,
      add_zero, hrd, Int.toNat_natCast]
    and_intros <;> first | trivial | omega | exact hlv | (rw [hrd]; exact Int.natCast_nonneg _)
  have hrun : smRun h2q3nkuE0 h2q3nkrPF t4 =
      ⟨Function.update (Function.update (Function.update t4.ρ 31 tag) 32 (grp+5*sn)) 0
          (out+rows*(F+F)),
        Function.update (Function.update (Function.update (Function.update (Function.update t4.μ
          (grp+5*sn) (tag : ℤ)) (grp+5*sn+1) (ent : ℤ)) (grp+5*sn+2) (rows : ℤ)) (grp+5*sn+3) (kp : ℤ))
          (grp+5*sn+4) (out : ℤ),
        insert ((grp+5*sn+4 : ℕ) : ℤ) (insert ((grp+5*sn+3 : ℕ) : ℤ) (insert ((grp+5*sn+2 : ℕ) : ℤ)
          (insert ((grp+5*sn+1 : ℕ) : ℤ) (insert ((grp+5*sn : ℕ) : ℤ) t4.r))))⟩ := by
    simp only [smRun, h2q3nkrPF, Sm.step_ld', Sm.step_set', Sm.step_st_nku, slEv, h2, h3, h5, h8, h13,
      h18, h29, h30, Function.update_apply, Nat.reduceEqDiff, reduceIte, hrd, Int.toNat_natCast]
  refine (smIEnds h2q3nkuE0 hB h2q3nkrPF t4 r0 hr0 hok).mono
    (by simp [smCost, h2q3nkrPF, Sm.cost, Expr.cost]) ?_
  rintro σ' r' ⟨rfl, hr'⟩
  rw [hrun] at hr' ⊢
  refine ⟨_, rfl, hr', ?_, by simp, ?_, ?_, ?_⟩
  · intro z hz
    simp only [Set.mem_insert_iff]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hz))))
  · intro i hi
    have hi' : i < 5 := by simpa using hi
    interval_cases i <;> simp [Function.update_apply]
  · intro y hy
    simp only [Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · intro i hi
    simp only [Set.mem_insert_iff]
    interval_cases i <;> simp
end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKRFront` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K2 `krec` (h2q3nkr_): the front, the head and the unit loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The state after the unit loop, as the rest of `krec` needs it. -/
structure KRAfter {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {k : H2Q3NGObj C x hp} (σ : KRSem k) (mem : ℕ → ℤ) (live : Set ℤ)
    (grp ws wsEnd a tab out0 kp ent : ℕ) (s : ℕ) (ls : ℕ → List (List ℤ)) (tL : SlSt) : Prop where
  r2 : tL.ρ 2 = grp
  r3 : tL.ρ 3 = s
  r5 : tL.ρ 5 = kp
  r8 : tL.ρ 8 = k.o.F
  r13 : tL.ρ 13 = a
  r14 : tL.ρ 14 = σ.τ.val
  r15 : tL.ρ 15 = σ.code
  r18 : tL.ρ 18 = ent
  r21 : tL.ρ 21 = tab
  r22 : tL.ρ 22 = out0+2*∑ f ∈ Finset.range k.o.F, (ls f).length
  mem : ∀ y, (y < ws ∨ wsEnd ≤ y) → tL.μ y = mem y
  live : live ⊆ tL.r
  items : ∀ f : Fin k.o.F, KRProps σ f (ls f.val) ∧
    KRItem tL.μ tL.r tab f.val (out0+2*∑ f' ∈ Finset.range f.val, (ls f').length) (ls f.val)

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {P : Program} {d B : ℕ} {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} {k : H2Q3NGObj C x hp} {mem : ℕ → ℤ} {live : Set ℤ} {g grp ws kp : ℕ}
    {s : Fin k.ng}

theorem h2q3nkr_front (hB : (B : ℤ) ≤ lim.word) (hBsp : lim.space ≤ B) (hB5 : 5 ≤ B) {cd c7a c1 : ℕ}
    {A : H2Q3NKAddr} (Hc : H2Q3NCdigL C cd A.cdig P) (Hs : H2Q3SClassSpec C c7a A.toS P)
    (Hk : H2Q3NKunitSpec c1 A P)
    (H : KRHyp C Q Nb M ε ps lim k mem live g grp ws kp s) (hd : d+5 ≤ lim.depth)
    (σ : KRSem k) (t : ℕ)
    (hgd : k.gd s = h2Q3NDescW k.o.F t σ.τ.val σ.code
      (fun f => ((σ.p f).val : ℤ)) (fun f => (h2Q3WordCode (σ.ω f) : ℤ))) :
    IEnds lim P d ((smStmt h2q3nkrPA ;; (smStmt h2q3nkrPB ;;
      (.call A.cdig [v 1, v 14, v 15, v 4] 23 ;; .set 23 (Light.k 0)))) ;;
        Stmt.for 24 (v 8) (h2q3nkrBody A))
      ⟨frame [(k.r₃ : ℤ),(g : ℤ),(grp : ℤ),(s.val : ℤ),(ws : ℤ),(kp : ℤ)], mem⟩ live
      (220+cd*((k.o.F*((k.o.G.fam σ.τ).L+1)+1)*((k.o.G.fam σ.τ).nmax+2)) +
        ((∑ j ∈ Finset.range k.o.F, ((v 8).cost+KRcost σ c7a c1 j+7))+(v 8).cost+5))
      fun σ' r' => ∃ (tL : SlSt) (ls : ℕ → List (List ℤ)), σ' = tL.σ ∧ tL.r ⊆ r' ∧
        KRAfter σ mem live grp ws (ws+h2Q3NKWs k.o) (k.gdT+s.val*(k.o.F+k.o.F+3))
          (ws+k.o.F*((k.o.G.fam σ.τ).L+1)+11+3*((k.o.G.fam σ.τ).L+1))
          (ws+k.o.F*((k.o.G.fam σ.τ).L+1)+11+3*((k.o.G.fam σ.τ).L+1)+(k.o.F+k.o.F)) kp
          (k.o.entC σ.τ σ.c) s.val ls tL := by
  obtain ⟨hn, source, plan, b, hb, hR⟩ := H.rec'
  obtain ⟨hFS, hnS, hL, hNC, hsum, hK⟩ := h2q3nkr_facts k hR
  obtain ⟨hdc1, hdc2, hdc3, hdc4, hdc5, hdc6⟩ := h2q3nkr_desc k hR s σ t hgd
  refine h2q3nku_seq (h2q3nkr_head hB hBsp hB5 Hc H (by omega) σ t hgd) ?_
  rintro σ1 r1 ⟨t0, rfl, hr1, hst, hlv0, hμ0, e1, e2, e3, e4, e5, e8, e13, e14, e15, e18, e20, e21, e22⟩
  refine (h2q3nkr_loop hB hBsp Hs Hk σ t0 g _ ws _ _ _ _ _ hst hd e1 e4 e8 e13 e14 e15 e20 e21 e22
    r1 hr1).mono le_rfl ?_
  rintro σ' r' ⟨tL, ⟨ls, hI, hkeep⟩, rfl, hr'⟩
  refine ⟨tL, ls, rfl, hr', ?_⟩
  obtain ⟨i24, i1, i4, i8, i13, i14, i15, i20, i21, i22, hμ, hr0, hitems⟩ := hI
  have hu : ws ≤ ws+k.o.F*((k.o.G.fam σ.τ).L+1) := by omega
  refine ⟨?_, ?_, ?_, i8, i13, i14, i15, ?_, i21, i22, ?_, hlv0.trans hr0, fun f => hitems f f.isLt⟩
  · rw [hkeep 2 (by omega) (by omega) (by omega) (by omega) (by omega), e2]
  · rw [hkeep 3 (by omega) (by omega) (by omega) (by omega) (by omega), e3]
  · rw [hkeep 5 (by omega) (by omega) (by omega) (by omega) (by omega), e5]
  · rw [hkeep 18 (by omega) (by omega) (by omega) (by omega) (by omega), e18]
  · intro y hy
    have hKW : ws+h2Q3NKWs k.o ≥ ws+k.o.F*((k.o.G.fam σ.τ).L+1) := by
      rw [(hL σ.τ)]; unfold h2Q3NKWs; omega
    rw [hμ y (by omega), hμ0 y (by omega)]


end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKRBack1` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K2 `krec` (h2q3nkr_): the copy and the product, after the unit loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The state after the product. -/
structure KRAfter2 {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {k : H2Q3NGObj C x hp} (σ : KRSem k) (mem : ℕ → ℤ) (live : Set ℤ)
    (grp ws wsEnd a kp ent : ℕ) (s : ℕ) (kcnt : ℕ) (kl : List (List ℤ)) (t4 : SlSt) : Prop where
  r2 : t4.ρ 2 = grp
  r3 : t4.ρ 3 = s
  r5 : t4.ρ 5 = kp
  r8 : t4.ρ 8 = k.o.F
  r13 : t4.ρ 13 = a
  r18 : t4.ρ 18 = ent
  r29 : t4.ρ 29 = kp+(2+(k.o.F+k.o.F))
  r30 : t4.ρ 30 = kcnt
  mm : ∀ y, (y < ws ∨ (wsEnd ≤ y ∧ (y < kp ∨ kp+(2+(k.o.F+k.o.F))+kcnt*(k.o.F+k.o.F) ≤ y))) →
    t4.μ y = mem y
  live : live ⊆ t4.r
  t0 : t4.μ kp = σ.τ.val
  t1 : t4.μ (kp+1) = σ.code
  hd : ∀ i < k.o.F+k.o.F, t4.μ (kp+2+i) = mem (a+3+i)
  hc : ∀ i < k.o.F+k.o.F+2, ((kp+i : ℕ) : ℤ) ∈ t4.r
  dn : oracleLightDenseSpan t4.r (kp+(2+(k.o.F+k.o.F))) (kcnt*(0+k.o.F*2))
  sg : Seg t4.μ (kp+(2+(k.o.F+k.o.F))) kl.flatten

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {P : Program} {d B : ℕ} {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} {k : H2Q3NGObj C x hp} {mem : ℕ → ℤ} {live : Set ℤ} {g grp ws kp : ℕ}
    {s : Fin k.ng}

theorem h2q3nkr_cap (σ : KRSem k) (hnS : ∀ f, ((k.o.G.fam σ.τ).U f).n ≤ h2QSites x hp)
    (hL : (k.o.G.fam σ.τ).L = k.o.L) :
    ws+k.o.F*((k.o.G.fam σ.τ).L+1)+11+3*((k.o.G.fam σ.τ).L+1)+(k.o.F+k.o.F)+KRSumB σ k.o.F ≤
      ws+h2Q3NKWs k.o := by
  have hsumB := h2q3nkr_sumB_le σ hnS
  have hKW : h2Q3NKWs k.o = k.o.F*(k.o.L+1)+h2Q3SCtxW k.o.L+(h2QSites x hp+k.o.L+8)+
      k.o.F*(2*2^(h2QSites x hp)+4)+16 := rfl
  rw [hL, hKW]
  unfold h2Q3SCtxW
  have e1 : k.o.F*(2*(1+2^(h2QSites x hp))) = k.o.F*(2*2^(h2QSites x hp))+2*k.o.F := by ring
  have e2 : k.o.F*(2*2^(h2QSites x hp)+4) = k.o.F*(2*2^(h2QSites x hp))+4*k.o.F := by ring
  have e3 : k.o.F*(k.o.L+1) = k.o.F*k.o.L+k.o.F := by ring
  omega

theorem h2q3nkr_back1 (hB : (B : ℤ) ≤ lim.word) (hBsp : lim.space ≤ B) (hB5 : 5 ≤ B) {cp : ℕ}
    {A : H2Q3NKAddr} (Hp : H2Q3NProdL cp A.prod P)
    (H : KRHyp C Q Nb M ε ps lim k mem live g grp ws kp s) (hd : d+3 ≤ lim.depth)
    (σ : KRSem k) (t : ℕ)
    (hgd : k.gd s = h2Q3NDescW k.o.F t σ.τ.val σ.code
      (fun f => ((σ.p f).val : ℤ)) (fun f => (h2Q3WordCode (σ.ω f) : ℤ)))
    (tL : SlSt) (ls : ℕ → List (List ℤ))
    (hA : KRAfter σ mem live grp ws (ws+h2Q3NKWs k.o) (k.gdT+s.val*(k.o.F+k.o.F+3))
      (ws+k.o.F*((k.o.G.fam σ.τ).L+1)+11+3*((k.o.G.fam σ.τ).L+1))
      (ws+k.o.F*((k.o.G.fam σ.τ).L+1)+11+3*((k.o.G.fam σ.τ).L+1)+(k.o.F+k.o.F)) kp
      (k.o.entC σ.τ σ.c) s.val ls tL)
    (r0 : Set ℤ) (hr0 : tL.r ⊆ r0) :
    IEnds lim P d ((smStmt h2q3nkrPC ;; Stmt.for 27 (v 8 +' v 8) (smStmt h2q3nkrPD)) ;;
      .call A.prod [v 8, v 21, v 29, Light.k 0, Light.k 2, v 29] 30) tL.σ r0
      ((100+((k.o.F+k.o.F)*((v 8 +' v 8).cost+20+7)+(v 8 +' v 8).cost+5)) +
        (cp*(h2Q3NKCnt k.o (k.gd s)*(0+k.o.F*2+1)+k.o.F+1)+14))
      fun σ' r' => ∃ t4 : SlSt, σ' = t4.σ ∧ t4.r ⊆ r' ∧
        KRAfter2 σ mem live grp ws (ws+h2Q3NKWs k.o) (k.gdT+s.val*(k.o.F+k.o.F+3)) kp
          (k.o.entC σ.τ σ.c) s.val (h2Q3NKCnt k.o (k.gd s))
          (h2Q3NProd [] (List.ofFn fun f : Fin k.o.F => ls f.val)) t4 := by
  obtain ⟨hn, source, plan, b, hb, hR⟩ := H.rec'
  obtain ⟨hFS, hnS, hL, hNC, hsum, hK⟩ := h2q3nkr_facts k hR
  obtain ⟨hdc1, hdc2, hdc3, hdc4, hdc5, hdc6⟩ := h2q3nkr_desc k hR s σ t hgd
  have hrr : k.r₃+5 ≤ k.fr₃ := by
    obtain ⟨-, -, -, -, h, -⟩ := hR; exact h
  set items : Fin k.o.F → List (List ℤ) := fun f => ls f.val with hitems
  have hP : ∀ f, KRProps σ f (items f) := fun f => (hA.items f).1
  have hlen := h2q3nkr_pm_len s σ t hgd items hP
  have hprod : (∏ f, (items f).length) = h2Q3NKCnt k.o (k.gd s) := (h2q3nkr_pm_prod items).trans hlen
  have hcap := h2q3nkr_cap (ws := ws) σ (hnS σ.τ) (hL σ.τ)
  have hsumle := h2q3nkr_sum_le σ ls k.o.F (fun f hf => (hA.items ⟨f, hf⟩).1.2.2.1) le_rfl
  have hsumB := hsumle.trans (le_refl _)
  have hws := H.ws_kp
  have hsp := H.sp
  have hgg := H.g_grp
  have hfr := H.fr
  have hga := H.grp_ws
  have hTF := Nat.zero_le (k.o.T*k.o.F)
  have hKn := Nat.zero_le (h2Q3NKCnt k.o (k.gd s)*(2*k.o.F))
  have hspace := H.std.space_le
  have hsep : k.gdT+s.val*(k.o.F+k.o.F+3)+3+(k.o.F+k.o.F) ≤ kp := by omega
  have hcp := h2q3nkr_cp (lim := lim) (P := P) (d := d) (B := B) hB hBsp hB5 tL r0 hr0 kp
    (k.gdT+s.val*(k.o.F+k.o.F+3)) k.o.F σ.τ.val σ.code hA.r5 hA.r8 hA.r13 hA.r14 hA.r15 hsep
    (by omega) (fun i hi => hA.live (hdc5 i hi).1)
    (fun i hi => by rw [hA.mem _ (Or.inl (by omega))]; exact (hdc5 i hi).2) (by omega)
  refine h2q3nku_seq hcp ?_
  rintro σ3 r3 ⟨t3, rfl, hr3, hsub3, h29, hρ3, hμkp, hμkp1, hμcopy, hμout, hcells⟩
  set a := k.gdT+s.val*(k.o.F+k.o.F+3) with ha
  set tab := ws+k.o.F*((k.o.G.fam σ.τ).L+1)+11+3*((k.o.G.fam σ.τ).L+1) with htab
  set out0 := tab+(k.o.F+k.o.F) with hout0
  set kc := h2Q3NKCnt k.o (k.gd s) with hkc
  have hrsub : tL.r ⊆ r3 := fun z hz => hr3 (hsub3 hz)
  have hρ3' : ∀ i, i ≠ 27 → i ≠ 28 → i ≠ 29 → t3.ρ i = tL.ρ i := hρ3
  have hptr : ∀ f : Fin k.o.F, out0+2*∑ f' ∈ Finset.range f.val, (ls f').length +
      (ls f.val).length*2 ≤ out0 + KRSumB σ k.o.F := by
    intro f
    have h1 : ∑ f'' ∈ Finset.range (f.val+1), (ls f'').length ≤
        ∑ f'' ∈ Finset.range k.o.F, (ls f'').length :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (by have := f.isLt; omega))
    rw [Finset.sum_range_succ] at h1
    omega
  have hhit : ∀ f : Fin k.o.F, KRItem t3.μ r3 tab f.val
      (out0+2*∑ f' ∈ Finset.range f.val, (ls f').length) (items f) ∧
      out0+2*∑ f' ∈ Finset.range f.val, (ls f').length + (items f).length*2 ≤ kp+(2+(k.o.F+k.o.F)) := by
    intro f
    have hf := hptr f
    have hf2 : out0+2*∑ f' ∈ Finset.range f.val, (ls f').length + (items f).length*2 ≤
        out0 + KRSumB σ k.o.F := hf
    have hlt : out0+2*∑ f' ∈ Finset.range f.val, (ls f').length + (ls f.val).length*2 ≤ kp := by
      omega
    refine ⟨h2q3nkr_item_pres (hA.items f).2 (hP f).2.1 hrsub ?_ ?_ ?_, by omega⟩
    · rw [hμout _ (Or.inl (by omega))]
    · rw [hμout _ (Or.inl (by omega))]
    · intro z h1 h2; rw [hμout z (Or.inl (by omega))]
  have hspc : kp+(2+(k.o.F+k.o.F))+(∏ f, (items f).length)*(0+k.o.F*2) ≤ lim.space := by
    rw [hprod]
    have e : kc*(0+k.o.F*2) = kc*(2*k.o.F) := by ring
    omega
  have hwd : (((∏ f, (items f).length)*(0+k.o.F*2+1)+k.o.F : ℕ) : ℤ) ≤ lim.word := by
    rw [hprod]
    have := h2q3nkr_prodw kc k.o.F (h2QSites x hp) (hK s) hFS
    have e : kc*(0+k.o.F*2+1) = kc*(2*k.o.F+1) := by ring
    exact le_trans (by exact_mod_cast (by omega : kc*(0+k.o.F*2+1)+k.o.F ≤ 2^(14*h2QSites x hp+10)))
      H.words'
  have hcall := h2q3nkr_prod_call (lim := lim) (P := P) (d := d) (B := B) hB Hp H.std hd t3 r3 hr3
    k.o.F tab (kp+(2+(k.o.F+k.o.F))) (by rw [hρ3' 8 (by omega) (by omega) (by omega)]; exact hA.r8)
    (by rw [hρ3' 21 (by omega) (by omega) (by omega)]; exact hA.r21) h29 items
    (fun f => out0+2*∑ f' ∈ Finset.range f.val, (ls f').length)
    (fun f it hit => (hP f).2.1 it hit) (fun f => hhit f) (by omega) hspc hwd (by omega) (by omega) hB5
  rw [hprod] at hcall
  refine hcall.mono le_rfl ?_
  rintro σ' r' ⟨t4, rfl, hr4, hsub4, h30, hρ4, hso, hdn, hseg⟩
  have hout : ∀ y, (y < kp+(2+(k.o.F+k.o.F)) ∨ kp+(2+(k.o.F+k.o.F))+kc*(k.o.F+k.o.F) ≤ y) →
      t4.μ y = t3.μ y := by
    intro y hy
    have e : kc*(0+k.o.F*2) = kc*(k.o.F+k.o.F) := by ring
    refine hso y ?_
    simp only [Outside]
    omega
  refine ⟨t4, rfl, hr4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hρ4 2 (by omega)).trans ((hρ3' 2 (by omega) (by omega) (by omega)).trans hA.r2)
  · exact (hρ4 3 (by omega)).trans ((hρ3' 3 (by omega) (by omega) (by omega)).trans hA.r3)
  · exact (hρ4 5 (by omega)).trans ((hρ3' 5 (by omega) (by omega) (by omega)).trans hA.r5)
  · exact (hρ4 8 (by omega)).trans ((hρ3' 8 (by omega) (by omega) (by omega)).trans hA.r8)
  · exact (hρ4 13 (by omega)).trans ((hρ3' 13 (by omega) (by omega) (by omega)).trans hA.r13)
  · exact (hρ4 18 (by omega)).trans ((hρ3' 18 (by omega) (by omega) (by omega)).trans hA.r18)
  · exact (hρ4 29 (by omega)).trans h29
  · exact h30
  · intro y hy
    have e : kc*(0+k.o.F*2) = kc*(k.o.F+k.o.F) := by ring
    rcases hy with hy | ⟨hy1, hy2 | hy2⟩
    · rw [hout y (Or.inl (by omega)), hμout y (Or.inl (by omega)), hA.mem y (Or.inl hy)]
    · rw [hout y (Or.inl (by omega)), hμout y (Or.inl hy2), hA.mem y (Or.inr hy1)]
    · rw [hout y (Or.inr hy2), hμout y (Or.inr (by omega)), hA.mem y (Or.inr (by omega))]
  · exact hA.live.trans (fun z hz => hsub4 (hr3 (hsub3 hz)))
  · rw [hout kp (Or.inl (by omega)), hμkp]
  · rw [hout (kp+1) (Or.inl (by omega)), hμkp1]
  · intro i hi
    rw [hout (kp+2+i) (Or.inl (by omega)), hμcopy i hi, hA.mem _ (Or.inl (by omega))]
  · intro i hi
    exact hsub4 (hr3 (hcells i hi))
  · exact hdn
  · exact hseg

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKRBack2` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K2 `krec` (h2q3nkr_): the record stores and the postcondition
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {P : Program} {d B : ℕ} {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} {k : H2Q3NGObj C x hp} {mem : ℕ → ℤ} {live : Set ℤ} {g grp ws kp : ℕ}
    {s : Fin k.ng}

/-- The postcondition of `H2Q3NKrecSpec`. -/
def KRPost (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (k : H2Q3NGObj C x hp)
    (mem : ℕ → ℤ) (live : Set ℤ) (grp ws kp : ℕ) (s : Fin k.ng) :
    ℤ → (ℕ → ℤ) → Set ℤ → Prop :=
  fun ret μ' r' => ret = ((kp+(2+2*k.o.F)+h2Q3NKCnt k.o (k.gd s)*(2*k.o.F) : ℕ) : ℤ) ∧
    SameOn (fun y => (y < grp+5*s.val ∨ grp+5*s.val+5 ≤ y) ∧ (y < ws ∨ ws+h2Q3NKWs k.o ≤ y) ∧
      (y < kp ∨ kp+(2+2*k.o.F)+h2Q3NKCnt k.o (k.gd s)*(2*k.o.F) ≤ y)) mem μ' ∧ live ⊆ r' ∧
    oracleLightDenseSpan r' kp ((2+2*k.o.F)+h2Q3NKCnt k.o (k.gd s)*(2*k.o.F)) ∧
    ∃ (t : ℕ) (τ : Fin k.o.T) (cc : (k.o.G.fam τ).Cls) (p : ∀ f, (k.o.act τ cc f).Pre)
      (ω : ∀ f, Word ((k.o.G.fam τ).U f).n) (kl : List (List ℤ)),
      h2Q3NIsDesc k.o (k.gd s) t τ cc p ω ∧
      Seg μ' (grp+5*s.val) [(t : ℤ),(k.o.entC τ cc : ℤ),(kl.length : ℤ),(kp : ℤ),
        ((kp+(2+2*k.o.F) : ℕ) : ℤ)] ∧
      Seg μ' kp ((k.gd s).eraseIdx 2) ∧ kl.Nodup ∧ Seg μ' (kp+(2+2*k.o.F)) kl.flatten ∧
      kl.length = h2Q3NKCnt k.o (k.gd s) ∧
      ∀ kw, kw ∈ kl ↔ ∃ kk : ∀ f, Option (UnitAct.RawKey ((k.o.G.fam τ).U f)),
        (∀ f κ, kk f = some κ →
          (k.o.act τ cc f).KeyFits ((k.o.G.fam τ).clsρ cc f) (p f) (ω f) κ) ∧
        kw = (List.finRange k.o.F).flatMap fun f => h2Q3NKeyW _ (kk f)

theorem h2q3nkr_back2 (hB : (B : ℤ) ≤ lim.word) (hBsp : lim.space ≤ B) (hB5 : 5 ≤ B)
    (H : KRHyp C Q Nb M ε ps lim k mem live g grp ws kp s) (σ : KRSem k) (t : ℕ)
    (hgd : k.gd s = h2Q3NDescW k.o.F t σ.τ.val σ.code
      (fun f => ((σ.p f).val : ℤ)) (fun f => (h2Q3WordCode (σ.ω f) : ℤ)))
    (items : Fin k.o.F → List (List ℤ)) (hP : ∀ f, KRProps σ f (items f))
    (t4 : SlSt) (r0 : Set ℤ) (hr0 : t4.r ⊆ r0)
    (hA : KRAfter2 σ mem live grp ws (ws+h2Q3NKWs k.o) (k.gdT+s.val*(k.o.F+k.o.F+3)) kp
      (k.o.entC σ.τ σ.c) s.val (h2Q3NKCnt k.o (k.gd s)) (h2Q3NProd [] (List.ofFn items)) t4) :
    IEnds lim P d (smStmt h2q3nkrPF) t4.σ r0 200
      fun σ' r' => KRPost C k mem live grp ws kp s (σ'.loc 0) σ'.mem r' := by
  obtain ⟨hn, source, plan, b, hb, hR⟩ := H.rec'
  obtain ⟨hFS, hnS, hL, hNC, hsum, hK⟩ := h2q3nkr_facts k hR
  obtain ⟨hdc1, hdc2, hdc3, hdc4, hdc5, hdc6⟩ := h2q3nkr_desc k hR s σ t hgd
  have hrr : k.r₃+5 ≤ k.fr₃ := by
    obtain ⟨-, -, -, -, h, -⟩ := hR; exact h
  set kc := h2Q3NKCnt k.o (k.gd s) with hkc
  have hlen := h2q3nkr_pm_len s σ t hgd items hP
  have hws := H.ws_kp
  have hsp : kp+(2+2*k.o.F)+kc*(2*k.o.F) ≤ lim.space := H.sp
  have hgg := H.g_grp
  have hfr := H.fr
  have hga := H.grp_ws
  have hTF := Nat.zero_le (k.o.T*k.o.F)
  have hKn := Nat.zero_le (kc*(2*k.o.F))
  have hspace := H.std.space_le
  have hs5 : 5*s.val+5 ≤ 5*k.ng := by have := s.isLt; omega
  have e2 : kc*(k.o.F+k.o.F) = kc*(2*k.o.F) := by ring
  have htag : t4.μ (k.gdT+s.val*(k.o.F+k.o.F+3)+2) = (t : ℤ) := by
    rw [hA.mm (k.gdT+s.val*(k.o.F+k.o.F+3)+2) (Or.inl (by omega)), hdc2]
  have hlv : ((k.gdT+s.val*(k.o.F+k.o.F+3)+2 : ℕ) : ℤ) ∈ t4.r := hA.live hdc3
  have hret : kp+(2+(k.o.F+k.o.F))+kc*(k.o.F+k.o.F) ≤ lim.space := by rw [e2]; omega
  have hrec : grp+5*s.val+5 ≤ lim.space := by omega
  have hA2 : k.gdT+s.val*(k.o.F+k.o.F+3)+2 < lim.space := by omega
  have hFF : k.o.F+k.o.F ≤ lim.space := by omega
  refine (h2q3nkr_tail hB hBsp hB5 t4 r0 hr0 grp s.val kp (k.gdT+s.val*(k.o.F+k.o.F+3)) k.o.F
    (k.o.entC σ.τ σ.c) (kp+(2+(k.o.F+k.o.F))) kc t hA.r2 hA.r3 hA.r5 hA.r8 hA.r13 hA.r18 hA.r29
    hA.r30 htag hlv hA2 hrec hret hFF).mono le_rfl ?_
  rintro σ' r' ⟨t5, rfl, hr5, hsub5, hret, hseg, hμ5, hcells⟩
  have e1 : (kp+(2+2*k.o.F) : ℕ) = kp+(2+(k.o.F+k.o.F)) := by omega
  have e3 : kp+(2+(k.o.F+k.o.F))+kc*(k.o.F+k.o.F) = kp+(2+2*k.o.F)+kc*(2*k.o.F) := by omega
  have hrec5 : ∀ y, kp ≤ y → t5.μ y = t4.μ y := fun y hy => hμ5 y (Or.inr (by omega))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show ((t5.ρ 0 : ℕ) : ℤ) = _
    rw [hret, e3]
  · rintro y ⟨h1, h2, h3⟩
    show t5.μ y = mem y
    rw [hμ5 y h1, hA.mm y ?_]
    rcases h2 with h2 | h2
    · exact Or.inl h2
    · exact Or.inr ⟨h2, by rcases h3 with h3 | h3; exact Or.inl h3; exact Or.inr (by have h3' : kp+(2+2*k.o.F)+kc*(2*k.o.F) ≤ y := h3; omega)⟩
  · exact fun z hz => hr5 (hsub5 (hA.live hz))
  · refine h2q3nkr_span_of fun i hi => ?_
    refine hr5 (hsub5 ?_)
    by_cases hi2 : i < k.o.F+k.o.F+2
    · exact hA.hc i hi2
    · have hi' : i < (2+2*k.o.F)+kc*(2*k.o.F) := hi
      have e : ((kc:ℤ)*(0+(k.o.F:ℤ)*2)) = ((kc*(2*k.o.F) : ℕ) : ℤ) := by push_cast; ring
      have hdn : oracleLightDenseSpan t4.r (kp+(2+(k.o.F+k.o.F)) : ℕ) (kc*(2*k.o.F) : ℕ) := by
        have := hA.dn
        rw [e] at this
        simpa using this
      have := h2q3nkr_live hdn (i := i-(2+(k.o.F+k.o.F))) (by omega)
      rwa [show kp+(2+(k.o.F+k.o.F))+(i-(2+(k.o.F+k.o.F))) = kp+i by omega] at this
  · refine ⟨t, σ.τ, σ.c, σ.p, σ.ω, h2Q3NProd [] (List.ofFn items), ⟨σ.hv, hgd⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e1, hlen]; exact hseg
    · have hE : (k.gd s).eraseIdx 2 = [(σ.τ.val : ℤ), σ.code] ++
          (List.finRange k.o.F).flatMap (fun f => [((σ.p f).val : ℤ), (h2Q3WordCode (σ.ω f) : ℤ)]) := by
        rw [hgd]; simp [h2Q3NDescW, List.eraseIdx]
      rw [hE]
      have hfl := hdc6
      have hflen : ((List.finRange k.o.F).flatMap (fun f =>
          [((σ.p f).val : ℤ), (h2Q3WordCode (σ.ω f) : ℤ)])).length = k.o.F+k.o.F := by
        simp [List.length_flatMap]; ring
      intro i hi
      simp only [List.length_append, List.length_cons, List.length_nil, hflen] at hi
      show t5.μ (kp+i) = _
      rw [hrec5 (kp+i) (by omega)]
      by_cases h0 : i = 0
      · subst h0; simpa [hrec5 kp le_rfl] using hA.t0
      by_cases h1 : i = 1
      · subst h1; simpa using hA.t1
      have hlt : i-2 < k.o.F+k.o.F := by omega
      have h3 := hA.hd (i-2) hlt
      rw [show kp+i = kp+2+(i-2) by omega, h3]
      have h4 := hfl (i-2) (by omega)
      rw [List.getElem_append_right (by simp; omega)]
      simpa using h4
    · exact h2q3nkr_pm_nodup σ items hP
    · rw [e1]
      refine hA.sg.congr fun i hi => ?_
      exact hrec5 _ (by omega)
    · exact hlen
    · exact h2q3nkr_pm_mem σ items hP

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKRRun` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K2 `krec` (h2q3nkr_): the body and its run
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The body of `krec`. -/
def h2q3nkrBodyAll (A : H2Q3NKAddr) : Stmt :=
  (((smStmt h2q3nkrPA ;; (smStmt h2q3nkrPB ;;
      (.call A.cdig [v 1, v 14, v 15, v 4] 23 ;; .set 23 (Light.k 0)))) ;;
        Stmt.for 24 (v 8) (h2q3nkrBody A)) ;;
    ((smStmt h2q3nkrPC ;; Stmt.for 27 (v 8 +' v 8) (smStmt h2q3nkrPD)) ;;
      .call A.prod [v 8, v 21, v 29, Light.k 0, Light.k 2, v 29] 30)) ;; smStmt h2q3nkrPF

def h2q3nkrLib (A : H2Q3NKAddr) : Program := [h2q3nkrBodyAll A]

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {P : Program} {d B : ℕ} {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} {k : H2Q3NGObj C x hp} {mem : ℕ → ℤ} {live : Set ℤ} {g grp ws kp : ℕ}
    {s : Fin k.ng}

theorem h2q3nkr_run (hB : (B : ℤ) ≤ lim.word) (hBsp : lim.space ≤ B) (hB5 : 5 ≤ B)
    {cd c7a c1 cp : ℕ} {A : H2Q3NKAddr} (Hc : H2Q3NCdigL C cd A.cdig P)
    (Hs : H2Q3SClassSpec C c7a A.toS P) (Hk : H2Q3NKunitSpec c1 A P)
    (Hp : H2Q3NProdL cp A.prod P)
    (H : KRHyp C Q Nb M ε ps lim k mem live g grp ws kp s) (hd : d+5 ≤ lim.depth)
    (σ : KRSem k) (t : ℕ)
    (hgd : k.gd s = h2Q3NDescW k.o.F t σ.τ.val σ.code
      (fun f => ((σ.p f).val : ℤ)) (fun f => (h2Q3WordCode (σ.ω f) : ℤ))) :
    IEnds lim P d (h2q3nkrBodyAll A)
      ⟨frame [(k.r₃ : ℤ),(g : ℤ),(grp : ℤ),(s.val : ℤ),(ws : ℤ),(kp : ℤ)], mem⟩ live
      ((220+cd*((k.o.F*((k.o.G.fam σ.τ).L+1)+1)*((k.o.G.fam σ.τ).nmax+2)) +
        ((∑ j ∈ Finset.range k.o.F, ((v 8).cost+KRcost σ c7a c1 j+7))+(v 8).cost+5)) +
       ((100+((k.o.F+k.o.F)*((v 8 +' v 8).cost+20+7)+(v 8 +' v 8).cost+5)) +
        (cp*(h2Q3NKCnt k.o (k.gd s)*(0+k.o.F*2+1)+k.o.F+1)+14)) + 200)
      fun σ' r' => KRPost C k mem live grp ws kp s (σ'.loc 0) σ'.mem r' := by
  have hfront := h2q3nkr_front hB hBsp hB5 Hc Hs Hk H hd σ t hgd
  have hmid := h2q3nku_seq (Q := fun σ' r' => ∃ (ls : ℕ → List (List ℤ)) (t4 : SlSt), σ' = t4.σ ∧
      t4.r ⊆ r' ∧ KRAfter2 σ mem live grp ws (ws+h2Q3NKWs k.o) (k.gdT+s.val*(k.o.F+k.o.F+3)) kp
        (k.o.entC σ.τ σ.c) s.val (h2Q3NKCnt k.o (k.gd s))
        (h2Q3NProd [] (List.ofFn fun f : Fin k.o.F => ls f.val)) t4 ∧
        ∀ f : Fin k.o.F, KRProps σ f (ls f.val)) hfront (fun σ1 r1 hq => by
    obtain ⟨tL, ls, rfl, hr1, hA⟩ := hq
    exact (h2q3nkr_back1 hB hBsp hB5 Hp H (by omega) σ t hgd tL ls hA r1 hr1).mono le_rfl
      (fun σ' r' h => by
        obtain ⟨t4, h1, h2, h3⟩ := h
        exact ⟨ls, t4, h1, h2, h3, fun f => (hA.items f).1⟩))
  refine h2q3nku_seq hmid (fun σ2 r2 hq => ?_)
  obtain ⟨ls, t4, rfl, hr4, hA2, hP⟩ := hq
  exact h2q3nkr_back2 hB hBsp hB5 H σ t hgd _ hP t4 r2 hr4 hA2

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKRTime` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K2 `krec` (h2q3nkr_): the time bound
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {k : H2Q3NGObj C x hp}

/-- The unit scans sum to at most the unit width. -/
theorem h2q3nkr_unitsum (σ : KRSem k) (hLo : (k.o.G.fam σ.τ).L = k.o.L) :
    ∑ j ∈ Finset.range k.o.F, (if h : j < k.o.F then
      (2^((σ.U ⟨j, h⟩).n)+1)*((σ.U ⟨j, h⟩).n+1)*((σ.U ⟨j, h⟩).L+2) else 0) ≤ h2Q3NKUnitW k.o := by
  have hL : ∀ f : Fin k.o.F, (σ.U f).L = k.o.L := fun f => by
    rw [show (σ.U f).L = (k.o.G.fam σ.τ).L from (k.o.G.fam σ.τ).hL f, hLo]
  rw [← Fin.sum_univ_eq_sum_range (fun j => if h : j < k.o.F then
      (2^((σ.U ⟨j, h⟩).n)+1)*((σ.U ⟨j, h⟩).n+1)*((σ.U ⟨j, h⟩).L+2) else 0)]
  unfold h2Q3NKUnitW
  refine le_trans ?_ (Finset.le_sup (f := fun τ : Fin k.o.T => ∑ f,
    (2^((k.o.G.fam τ).U f).n+1)*(((k.o.G.fam τ).U f).n+1)*(k.o.L+2)) (Finset.mem_univ σ.τ))
  refine Finset.sum_le_sum fun f _ => ?_
  have := hL f
  simp [f.2, this]

theorem h2q3nkr_sumcost (σ : KRSem k) (c7a c1 cv S : ℕ) (hLo : (k.o.G.fam σ.τ).L = k.o.L)
    (hnS : ∀ f, (σ.U f).n ≤ S) :
    ∑ j ∈ Finset.range k.o.F, (cv+KRcost σ c7a c1 j+7) ≤
      k.o.F*(cv+127) + c7a*(k.o.F*((k.o.F+1)*(k.o.L+2)+(S+k.o.L+2)^3)) +
        c1*h2Q3NKUnitW k.o := by
  have hL : ∀ f : Fin k.o.F, (σ.U f).L = k.o.L := fun f => by
    rw [show (σ.U f).L = (k.o.G.fam σ.τ).L from (k.o.G.fam σ.τ).hL f, hLo]
  set g : ℕ → ℕ := fun j => if h : j < k.o.F then
      (2^((σ.U ⟨j, h⟩).n)+1)*((σ.U ⟨j, h⟩).n+1)*((σ.U ⟨j, h⟩).L+2) else 0 with hg
  have hterm : ∀ j ∈ Finset.range k.o.F, cv+KRcost σ c7a c1 j+7 ≤
      (cv+127) + c7a*((k.o.F+1)*(k.o.L+2)+(S+k.o.L+2)^3) + c1*g j := by
    intro j hj
    have hj' : j < k.o.F := Finset.mem_range.1 hj
    have h1 := hL ⟨j, hj'⟩
    have h2 := hnS ⟨j, hj'⟩
    have h3 : (σ.U ⟨j, hj'⟩).n+k.o.L+2 ≤ S+k.o.L+2 := by omega
    simp only [KRcost, dif_pos hj', hg]
    rw [hLo, h1]
    have := Nat.pow_le_pow_left h3 3
    have := Nat.mul_le_mul_left c7a this
    nlinarith
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [← Finset.mul_sum]
  have h5 := h2q3nkr_unitsum σ hLo
  have h6 := Nat.mul_le_mul_left c1 h5
  have e : ∑ j ∈ Finset.range k.o.F, g j = ∑ j ∈ Finset.range k.o.F, (if h : j < k.o.F then
      (2^((σ.U ⟨j, h⟩).n)+1)*((σ.U ⟨j, h⟩).n+1)*((σ.U ⟨j, h⟩).L+2) else 0) := rfl
  rw [e]
  nlinarith

theorem h2q3nkr_arith (F L nm S K cd c7a c1 cp U cv cv2 SUM : ℕ) (hcv : cv ≤ 10) (hcv2 : cv2 ≤ 10)
    (hsum : SUM ≤ F*(cv+127)+c7a*(F*((F+1)*(L+2)+(S+L+2)^3))+c1*U) (hFS : F ≤ S) :
    220 + cd*((F*(L+1)+1)*(nm+2)) + (SUM+cv+5) +
      ((100+((F+F)*(cv2+20+7)+cv2+5)) + (cp*(K*(0+F*2+1)+F+1)+14)) + 200 ≤
    1000*(cd+c7a+c1+cp+1)*((F+1)*((F+1)*(L+2)*(nm+2)+(S+L+2)^3)+U+(K+1)*(2*F+1)*(S+1)*(L+2)) := by
  set R1 := (F+1)*((F+1)*(L+2)*(nm+2)+(S+L+2)^3) with hR1
  set Y := (K+1)*(2*F+1)*(S+1)*(L+2) with hY
  have hS3 : 8 ≤ (S+L+2)^3 := by
    calc 8 = 2^3 := by norm_num
      _ ≤ (S+L+2)^3 := Nat.pow_le_pow_left (by omega) 3
  have hR1b : F+1 ≤ R1 := by
    calc F+1 = (F+1)*1 := (mul_one _).symm
      _ ≤ R1 := Nat.mul_le_mul_left _ (by omega)
  have hR1a : (F*(L+1)+1)*(nm+2) ≤ R1 := by
    have h1 : (F*(L+1)+1)*(nm+2) ≤ (F+1)*(L+2)*(nm+2) := by
      apply Nat.mul_le_mul_right; nlinarith
    have h2 : (F+1)*(L+2)*(nm+2) ≤ (F+1)*((F+1)*(L+2)*(nm+2)) :=
      Nat.le_mul_of_pos_left _ (by omega)
    have h3 : (F+1)*((F+1)*(L+2)*(nm+2)) ≤ R1 := by
      rw [hR1]; exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    omega
  have hR1c : F*((F+1)*(L+2)+(S+L+2)^3) ≤ R1 := by
    have h1 : (F+1)*(L+2) ≤ (F+1)*(L+2)*(nm+2) := Nat.le_mul_of_pos_right _ (by omega)
    have h2 : (F+1)*(L+2)+(S+L+2)^3 ≤ (F+1)*(L+2)*(nm+2)+(S+L+2)^3 := by omega
    calc F*((F+1)*(L+2)+(S+L+2)^3) ≤ (F+1)*((F+1)*(L+2)+(S+L+2)^3) :=
          Nat.mul_le_mul_right _ (by omega)
      _ ≤ (F+1)*((F+1)*((L+2)*(nm+2))+(S+L+2)^3) := by
          apply Nat.mul_le_mul_left; nlinarith
      _ = R1 := by rw [hR1]; ring_nf
  have hYb : K*(0+F*2+1)+F+1 ≤ Y := by
    rw [hY]
    have : 2 ≤ (S+1)*(L+2) := by nlinarith
    nlinarith
  have hRpos : 1 ≤ R1 := by omega
  have hYpos : 1 ≤ Y := by
    rw [hY]; apply Nat.one_le_iff_ne_zero.2; positivity
  clear_value R1 Y
  have e1 := Nat.mul_le_mul_left cd hR1a
  have e2 := Nat.mul_le_mul_left c7a hR1c
  have e3 := Nat.mul_le_mul_left cp hYb
  have e4 : F*(cv+127) ≤ 137*R1 := by
    have := Nat.mul_le_mul_left F (show cv+127 ≤ 137 by omega)
    have : F*137 ≤ 137*R1 := by omega
    omega
  have e5 : (F+F)*(cv2+20+7) ≤ 74*R1 := by
    have := Nat.mul_le_mul_left (F+F) (show cv2+20+7 ≤ 37 by omega)
    have : (F+F)*37 ≤ 74*R1 := by omega
    omega
  have hA : 220 + cd*((F*(L+1)+1)*(nm+2)) + (SUM+cv+5) +
      ((100+((F+F)*(cv2+20+7)+cv2+5)) + (cp*(K*(0+F*2+1)+F+1)+14)) + 200 ≤
      cd*R1 + (137*R1+c7a*R1+c1*U) + 74*R1 + cp*Y + 600 + 30 := by
    linarith
  have hB : cd*R1 + (137*R1+c7a*R1+c1*U) + 74*R1 + cp*Y + 600 + 30 ≤
      1000*(cd+c7a+c1+cp+1)*(R1+U+Y) := by
    have hc1 : (cd+c7a+841)*R1 ≤ (1000*(cd+c7a+c1+cp+1))*R1 :=
      Nat.mul_le_mul_right _ (by omega)
    have hc2 : c1*U ≤ (1000*(cd+c7a+c1+cp+1))*U := Nat.mul_le_mul_right _ (by omega)
    have hc3 : cp*Y ≤ (1000*(cd+c7a+c1+cp+1))*Y := Nat.mul_le_mul_right _ (by omega)
    have hc4 : 630 ≤ 630*R1 := by omega
    have hc5 : 630*R1 ≤ (1000*(cd+c7a+c1+cp+1))*R1 := Nat.mul_le_mul_right _ (by omega)
    have hc6 : (cd+c7a+211)*R1 + 630*R1 ≤ (1000*(cd+c7a+c1+cp+1))*R1 := by
      rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
    have e : 1000*(cd+c7a+c1+cp+1)*(R1+U+Y) =
        (1000*(cd+c7a+c1+cp+1))*R1 + (1000*(cd+c7a+c1+cp+1))*U +
        (1000*(cd+c7a+c1+cp+1))*Y := by ring
    rw [e]
    have e2 : cd*R1 + (137*R1+c7a*R1+c1*U) + 74*R1 = (cd+c7a+211)*R1 + c1*U := by ring
    omega
  exact hA.trans hB

theorem h2q3nkr_total {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
    {lim : Limits} {mem : ℕ → ℤ} {live : Set ℤ} {g grp ws kp : ℕ} {s : Fin k.ng}
    (H : KRHyp C Q Nb M ε ps lim k mem live g grp ws kp s) (σ : KRSem k) (cd c7a c1 cp : ℕ) :
    ((220+cd*((k.o.F*((k.o.G.fam σ.τ).L+1)+1)*((k.o.G.fam σ.τ).nmax+2)) +
        ((∑ j ∈ Finset.range k.o.F, ((v 8).cost+KRcost σ c7a c1 j+7))+(v 8).cost+5)) +
       ((100+((k.o.F+k.o.F)*((v 8 +' v 8).cost+20+7)+(v 8 +' v 8).cost+5)) +
        (cp*(h2Q3NKCnt k.o (k.gd s)*(0+k.o.F*2+1)+k.o.F+1)+14)) + 200) ≤
    1000*(cd+c7a+c1+cp+1)*(h2Q3NKRecW k.o+(h2Q3NKCnt k.o (k.gd s)+1)*(2*k.o.F+1)*
      (h2QSites x hp+1)*(k.o.L+2)) := by
  obtain ⟨hn, source, plan, b, hb, hR⟩ := H.rec'
  obtain ⟨hFS, hnS, hL, hNC, hsum, hK⟩ := h2q3nkr_facts k hR
  obtain ⟨hF0, hcap, hT0, -, hLn⟩ := h2q3nsm_base_facts k.o hR.1
  have hLo := hL σ.τ
  have hnm := (hLn σ.τ).2
  have hsc := h2q3nkr_sumcost σ c7a c1 (v 8).cost (h2QSites x hp) hLo (fun f => hnS σ.τ f)
  have hcv : (v 8).cost ≤ 10 := by simp [Expr.cost]
  have hcv2 : (v 8 +' v 8).cost ≤ 10 := by simp [Expr.cost]
  rw [hLo, hnm]
  unfold h2Q3NKRecW
  exact h2q3nkr_arith _ _ _ _ _ cd c7a c1 cp _ _ _ _ hcv hcv2 hsc hFS

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKRDone` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K2 `krec` (h2q3nkr_): the part
-/

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

theorem h2q3nkr_spec (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (c7a cd cp c1 : ℕ) (A : H2Q3NKAddr) (P : Program) (base : ℕ)
    (h : A.krec = base) (hI : Installed P base (h2q3nkrLib A))
    (Hs : H2Q3SClassSpec C c7a A.toS P) (Hc : H2Q3NCdigL C cd A.cdig P)
    (Hp : H2Q3NProdL cp A.prod P) (Hk : H2Q3NKunitSpec c1 A P) :
    H2Q3NKrecSpec C Q Nb M ε ps (1000*(cd+c7a+c1+cp+1)) A P := by
  intro lim d x _ hp k mem live g grp ws kp s henv hglob hfr hgg hgw hwk hgrp hsp hstd hd hw2 hw4
  have hp0 : P[A.krec]? = some (h2q3nkrBodyAll A) := by
    have := hI 0 (by simp [h2q3nkrLib]); simpa [h2q3nkrLib, h] using this
  let H : KRHyp C Q Nb M ε ps lim k mem live g grp ws kp s :=
    ⟨henv, hglob, hfr, hgg, hgw, hwk, hgrp, hsp, hstd, hw2, hw4⟩
  obtain ⟨hn, source, plan, b, hb, hR⟩ := H.rec'
  obtain ⟨σ, t, hgd⟩ := h2q3nkr_sem k hR s
  have h100 : 100 ≤ lim.word := hstd.const_le
  have hB : ((lim.word.toNat : ℕ) : ℤ) ≤ lim.word := by omega
  have hBsp : lim.space ≤ lim.word.toNat := by have := hstd.space_le; omega
  have hB5 : 5 ≤ lim.word.toNat := by omega
  refine IMeets.mono (IMeets.of_body hp0 (h2q3nkr_run hB hBsp hB5 Hc Hs Hk Hp H
    (by omega) σ t hgd)) (h2q3nkr_total H σ cd c7a c1 cp) fun _ _ _ h => h

theorem h2q3nkey_k2_krec_done : type_of% @h2q3nkey_k2_krec :=
  fun C Q Nb M ε ps c7a cd cp c1 => ⟨1000*(cd+c7a+c1+cp+1), ⟨⟨h2q3nkrLib, 1, fun _ => rfl,
    fun _ => 0, fun A P base h hI hN =>
      h2q3nkr_spec C Q Nb M ε ps c7a cd cp c1 A P base (by simpa using h 0) hI hN.1 hN.2.1 hN.2.2.1
        hN.2.2.2⟩⟩⟩

end

end Frontier
end APSPResearch
#print axioms APSPResearch.Frontier.h2q3nkey_k2_krec_done

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKD1` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K3 `driver` (h2q3nkd_): the procedure, the record data and its frames
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- Registers: `3 r₀`, `4 ng`, `5 gdT`, `6 rOff`, `7 rd`, `8 dsc`, `9 sites`, `15 = 2^j`. -/
def h2q3nkdPA : List Sm :=
  [.ld 3 (v 1 +' k 1), .ld 4 (v 1 +' k 2), .ld 5 (v 1 +' k 3), .ld 6 (v 1 +' k 4),
   .ld 7 (v 3 +' k 1), .ld 8 (v 7 +' k 2), .ld 9 (v 8), .set 15 (k 1)]

def h2q3nkdPow : List Sm := [.set 15 (v 15 +' v 15)]

/-- `11 T`, `12 F`, `13 L`, `14 T·F`, `17 grp`, `25 5ng`, `18 ws`, `19..23` the workspace width,
`24 kp`. -/
def h2q3nkdPB : List Sm :=
  [.ld 11 (v 2), .ld 12 (v 2 +' k 1), .ld 13 (v 2 +' k 2), .set 14 (v 11 *' v 12),
   .set 17 ((v 2 +' v 14) +' k 10), .set 25 (v 4 *' k 5), .set 18 (v 17 +' v 25),
   .set 19 (v 12 *' (v 13 +' k 1)), .set 20 (v 19 +' ((k 3 *' (v 13 +' k 1)) +' k 11)),
   .set 21 (v 20 +' ((v 9 +' v 13) +' k 8)),
   .set 22 (v 21 +' (v 12 *' ((k 2 *' v 15) +' k 4))), .set 23 (v 22 +' k 16),
   .set 24 (v 18 +' v 23)]

/-- The stage record. -/
def h2q3nkdPZ : List Sm :=
  [.st (v 24) (v 24 +' k 6), .st (v 24 +' k 1) (v 3), .st (v 24 +' k 2) (v 4),
   .st (v 24 +' k 3) (v 5), .st (v 24 +' k 4) (v 6), .st (v 24 +' k 5) (v 17), .set 0 (v 24)]

/-- The round of the record loop. -/
def h2q3nkdRound (A : H2Q3NKAddr) : Stmt :=
  .call A.krec [v 1, v 2, v 17, v 26, v 18, v 24] 24

/-- The procedure `driver`. -/
def h2q3nkdBody (A : H2Q3NKAddr) : Stmt :=
  (smStmt h2q3nkdPA ;; (Stmt.for 16 (v 9) (smStmt h2q3nkdPow) ;; smStmt [])) ;;
    (((.call A.oglob [v 3, v 2] 10 ;; .set 10 (k 0)) ;; smStmt h2q3nkdPB) ;;
      (.call (A.driver+1) [v 17, v 25, k 0] 27 ;;
        (Stmt.for 26 (v 4) (h2q3nkdRound A) ;; smStmt h2q3nkdPZ)))

def h2q3nkdLib (A : H2Q3NKAddr) : Program := [h2q3nkdBody A, h2q3m3Init]

/-! ## The record data -/

section

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (k : H2Q3NGObj C x hp)

/-- The cells of the record `s`: descriptor copy and key list. -/
def h2q3nkdSz (s : Fin k.ng) : ℕ := (2+2*k.o.F)+h2Q3NKCnt k.o (k.gd s)*(2*k.o.F)

def h2q3nkdSzN (i : ℕ) : ℕ := if h : i < k.ng then h2q3nkdSz k ⟨i, h⟩ else 0

/-- Start of the cells of record `j`. -/
def h2q3nkdKp (kp0 j : ℕ) : ℕ := kp0+∑ i ∈ Finset.range j, h2q3nkdSzN k i

theorem h2q3nkdKp_succ (kp0 j : ℕ) (h : j < k.ng) :
    h2q3nkdKp k kp0 (j+1) = h2q3nkdKp k kp0 j+h2q3nkdSz k ⟨j, h⟩ := by
  simp [h2q3nkdKp, Finset.sum_range_succ, h2q3nkdSzN, h]
  omega

theorem h2q3nkdKp_mono (kp0 : ℕ) {i j : ℕ} (h : i ≤ j) : h2q3nkdKp k kp0 i ≤ h2q3nkdKp k kp0 j := by
  unfold h2q3nkdKp
  have := Finset.sum_le_sum_of_subset (f := h2q3nkdSzN k) (Finset.range_mono h)
  omega

theorem h2q3nkdKp_ng (kp0 : ℕ) :
    h2q3nkdKp k kp0 k.ng = kp0+∑ s : Fin k.ng, h2q3nkdSz k s := by
  unfold h2q3nkdKp
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (h2q3nkdSzN k) k.ng]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [h2q3nkdSzN, s.isLt]

theorem h2q3nkdKp_le (kp0 : ℕ) (s : Fin k.ng) :
    h2q3nkdKp k kp0 s.val+h2q3nkdSz k s ≤ kp0+∑ s : Fin k.ng, h2q3nkdSz k s := by
  rw [← h2q3nkdKp_ng, ← h2q3nkdKp_succ k kp0 s.val s.isLt]
  exact h2q3nkdKp_mono k kp0 s.isLt

/-- What `krec` leaves for the record `s` at `kp`. -/
def KDRec (μ : ℕ → ℤ) (r : Set ℤ) (grp kp : ℕ) (s : Fin k.ng) : Prop :=
  ∃ (t : ℕ) (τ : Fin k.o.T) (cc : (k.o.G.fam τ).Cls) (p : ∀ f, (k.o.act τ cc f).Pre)
    (ω : ∀ f, Word ((k.o.G.fam τ).U f).n) (kl : List (List ℤ)),
    h2Q3NIsDesc k.o (k.gd s) t τ cc p ω ∧
    Seg μ (grp+5*s.val) [(t : ℤ),(k.o.entC τ cc : ℤ),(kl.length : ℤ),(kp : ℤ),
      ((kp+(2+2*k.o.F) : ℕ) : ℤ)] ∧
    Seg μ kp ((k.gd s).eraseIdx 2) ∧ kl.Nodup ∧ Seg μ (kp+(2+2*k.o.F)) kl.flatten ∧
    kl.length = h2Q3NKCnt k.o (k.gd s) ∧ (∀ kw ∈ kl, kw.length = 2*k.o.F) ∧
    (∀ kw, kw ∈ kl ↔ ∃ kk : ∀ f, Option (UnitAct.RawKey ((k.o.G.fam τ).U f)),
      (∀ f κ, kk f = some κ →
        (k.o.act τ cc f).KeyFits ((k.o.G.fam τ).clsρ cc f) (p f) (ω f) κ) ∧
      kw = (List.finRange k.o.F).flatMap fun f => h2Q3NKeyW _ (kk f)) ∧
    oracleLightDenseSpan r kp (h2q3nkdSz k s)

theorem h2q3nkd_keyw_len (τ : Fin k.o.T)
    (kk : ∀ f, Option (UnitAct.RawKey ((k.o.G.fam τ).U f))) :
    ((List.finRange k.o.F).flatMap fun f => h2Q3NKeyW _ (kk f)).length = 2*k.o.F :=
  nsr_keyflat_len _ fun f => nsr_keyW_len _ _

theorem h2q3nkd_flat_len (kl : List (List ℤ)) (w : ℕ) (h : ∀ kw ∈ kl, kw.length = w) :
    kl.flatten.length = kl.length*w := by
  induction kl with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    rw [ih (fun kw hk => h kw (by simp [hk])), h a (by simp)]
    ring

theorem KDRec.frame {μ μ' : ℕ → ℤ} {r r' : Set ℤ} {grp kp : ℕ} {s : Fin k.ng}
    (h : KDRec k μ r grp kp s) (hgl : (k.gd s).length = 3+2*k.o.F) (hr : r ⊆ r')
    (hμ : ∀ y, (grp+5*s.val ≤ y ∧ y < grp+5*s.val+5) ∨ (kp ≤ y ∧ y < kp+h2q3nkdSz k s) →
      μ' y = μ y) : KDRec k μ' r' grp kp s := by
  obtain ⟨t, τ, cc, p, ω, kl, hd, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨t, τ, cc, p, ω, kl, hd, h1.congr fun i hi => hμ _ (Or.inl (by simp at hi; omega)),
    h2.congr fun i hi => hμ _ (Or.inr ?_), h3, h4.congr fun i hi => hμ _ (Or.inr ?_), h5, h6, h7,
    fun i h0 hi => hr (h8 i h0 hi)⟩
  · rw [List.length_eraseIdx_of_lt (by omega), hgl] at hi
    unfold h2q3nkdSz; omega
  · have hl : kl.flatten.length = kl.length*(2*k.o.F) := h2q3nkd_flat_len kl _ h6
    rw [hl, h5] at hi
    unfold h2q3nkdSz; omega

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKD2` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K3 `driver` (h2q3nkd_): frames of the group record
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3nkd_sin_mono {live live' : Set ℤ} {lo hi hi' a l : ℕ} (h : H2Q3SIn live lo hi a l)
    (hl : live ⊆ live') (hh : hi ≤ hi') : H2Q3SIn live' lo hi' a l :=
  ⟨h.1, by have := h.2.1; omega, h2q3_dense_mono hl h.2.2⟩

/-- A sub-span of a dense span. -/
theorem h2q3nkd_dense_sub {r : Set ℤ} {a l a' l' : ℕ} (h : oracleLightDenseSpan r a l)
    (h1 : a ≤ a') (h2 : a'+l' ≤ a+l) : oracleLightDenseSpan r a' l' := by
  intro i hi0 hi
  have := h ((a'-a : ℕ) + i) (by positivity) (by push_cast; omega)
  convert this using 1
  push_cast [Nat.cast_sub h1]; ring

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
  {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem mem' : ℕ → ℤ} {live live' : Set ℤ}

/-- The group record persists below `fr₃`. -/
theorem h2q3nkd_grec_frame {k : H2Q3NGObj C x hp}
    (h : k.Rec Q Nb M ε ps lim hn source plan b hb mem live)
    (hSame : ∀ z < k.fr₃, mem' z = mem z) (hLive : live ⊆ live') :
    k.Rec Q Nb M ε ps lim hn source plan b hb mem' live' := by
  obtain ⟨hRo, hr0, hSeg, hDense, hr3, hSIn, hgdS, hgdL, hgdO, hrIn, hrz, hsur, hsum⟩ := h
  have hrt : k.r₃+5 ≤ k.fr₃ := hr3
  have hRo' := h2q3ngk_rec_frame k.o hRo (fun z hz => hSame z (by omega)) hLive
  refine ⟨hRo', hr0, hSeg.congr fun i hi => hSame _ (by simp at hi; omega),
    h2q3_dense_mono hLive hDense, hr3, h2q3nkd_sin_mono hSIn hLive le_rfl, fun s => ?_, hgdL,
    hgdO, h2q3nkd_sin_mono hrIn hLive le_rfl, fun z => ?_, hsur, hsum⟩
  · refine (hgdS s).congr fun i hi => hSame _ ?_
    have h1 := hSIn.2.1
    have h2 : (s.val+1)*(3+2*k.o.F) ≤ k.ng*(3+2*k.o.F) := Nat.mul_le_mul_right _ s.isLt
    have h3 := hgdL s
    nlinarith
  · obtain ⟨z1, z2, z3, z4, z5⟩ := hrz z
    have hz := hrIn.2.1
    have hz3 := z3.2.1
    refine ⟨z1.congr fun i hi => hSame _ ?_, z2.congr fun i hi => hSame _ ?_,
      h2q3nkd_sin_mono z3 hLive le_rfl, z4, z5⟩
    · simp at hi
      have : z.val < h2QReqs x hp := z.isLt
      nlinarith
    · simp at hi
      omega

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersLibK1` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners library leaf `oglob` (h2q3nlk_)

Status: oglob is marg's M1 `glob` body, reused on the samples record (same first seven cells).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5
  APSP.PriceCertificate

noncomputable section

set_option maxHeartbeats 1000000 in
theorem h2q3nlk_oglob_spec (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (pr : ℕ) (P : Program)
    (hP : P[pr]? = some h2q3m1Body) : H2Q3NOglobL C Q Nb M ε ps 1000 pr P := by
  intro lim d x _ hp o mem live g hEnv hS hd hfr hg
  obtain ⟨hn, source, plan, b, hb, hRec⟩ := hEnv
  obtain ⟨hSeg0, hDense0, hr0fr, hBase, hPolAt, -, -, -, hNC⟩ := hRec
  obtain ⟨hfrd, hDA, hLn, hCat, -⟩ := hBase
  obtain ⟨hF0, hNat, -, -, -⟩ := hDA
  obtain ⟨ra, fra, dsc, geo, e, hSegR, hDenseR, -, hrdfr, -, hDNat, hGeo⟩ := hNat
  obtain ⟨nG, siteTab, capTab, reqTab, jobTab, qwTab, widTab, eG, hDSeg, hDDense, hDle, -⟩ := hDNat
  obtain ⟨L', nmax', partTab, pickTab, unitTab, hGSeg, hGDense, hGle, hGfam, hGpart, hGrows,
    hGunit, -, hGp1, hGp2, -, -, hGu1, hGu2⟩ := hGeo
  obtain ⟨polTab, entTab, hPSeg, hPDense, hPle, hPNC, hPt1, hPt2, hPe1, hPe2, hPcls⟩ := hPolAt
  have hT0 : 0 < o.T := (o.G.pick (fun _ => none)).pos
  have hTF : o.T ≤ o.T*o.F := Nat.le_mul_of_pos_right _ hF0
  have hFT : o.F ≤ o.T*o.F := Nat.le_mul_of_pos_left _ hT0
  have hsT : h2QSites x hp ≤ o.T*h2QSites x hp := Nat.le_mul_of_pos_left _ hT0
  obtain ⟨hr11, hr0⟩ : o.r₀+7 ≤ o.fr₀ ∧ o.fr₀ ≤ g := ⟨hr0fr, hfr⟩
  have hSp : ∀ i, i < 7 → ((o.r₀+i : ℕ) : ℤ) ∈ live := fun i hi => h2q3m6_span_mem hDense0 i hi
  have hSd : ∀ i, i < 4 → ((o.rd+i : ℕ) : ℤ) ∈ live := fun i hi => h2q3m6_span_mem hDenseR i hi
  have hSs : ∀ i, i < 9 → ((dsc+i : ℕ) : ℤ) ∈ live := fun i hi => h2q3m6_span_mem hDDense i hi
  have hSg : ∀ i, i < 7 → ((geo+i : ℕ) : ℤ) ∈ live := fun i hi => h2q3m6_span_mem hGDense i hi
  have hSq : ∀ i, i < 3 → ((o.pol+i : ℕ) : ℤ) ∈ live := fun i hi => h2q3m6_span_mem hPDense i hi
  have D : H2q3m1D lim mem live o.r₀ g o.rd dsc geo o.pol (h2QSites x hp) o.F o.T L' nmax'
      partTab unitTab o.NC o.cat polTab o.D.anchor :=
    { sp := by omega, hT := by omega, hF := by omega
      hs := by omega
      b0 := by omega, bd := by omega, bs := by omega, bg := by omega, bp := by omega
      m1 := by simpa using h2q3m1_seg_get hSeg0 1 (by simp)
      m2 := by simpa using h2q3m1_seg_get hSeg0 2 (by simp)
      m5 := by simpa using h2q3m1_seg_get hSeg0 5 (by simp)
      d2 := by simpa using h2q3m1_seg_get hSegR 2 (by simp)
      d3 := by simpa using h2q3m1_seg_get hSegR 3 (by simp)
      s0 := by simpa using h2q3m1_seg_get hDSeg 0 (by simp)
      s4 := by simpa using h2q3m1_seg_get hDSeg 4 (by simp)
      g0 := by simpa using h2q3m1_seg_get hGSeg 0 (by simp)
      g1 := by simpa using h2q3m1_seg_get hGSeg 1 (by simp)
      g2 := by simpa using h2q3m1_seg_get hGSeg 2 (by simp)
      g3 := by simpa using h2q3m1_seg_get hGSeg 3 (by simp)
      g4 := by simpa using h2q3m1_seg_get hGSeg 4 (by simp)
      g6 := by simpa using h2q3m1_seg_get hGSeg 6 (by simp)
      p0 := by simpa using h2q3m1_seg_get hPSeg 0 (by simp)
      p1 := by simpa using h2q3m1_seg_get hPSeg 1 (by simp)
      l1 := hSp 1 (by norm_num), l2 := hSp 2 (by norm_num), l5 := hSp 5 (by norm_num)
      ld2 := hSd 2 (by norm_num), ld3 := hSd 3 (by norm_num)
      ls0 := by simpa using hSs 0 (by norm_num), ls4 := hSs 4 (by norm_num)
      lg := hSg
      lp0 := by simpa using hSq 0 (by norm_num), lp1 := hSq 1 (by norm_num) }
  have hrows : ∀ τ < o.T, ∀ i < h2QSites x hp, partTab+τ*h2QSites x hp+i < g ∧
      ((partTab+τ*h2QSites x hp+i : ℕ) : ℤ) ∈ live ∧
      ∃ f < o.F, mem (partTab+τ*h2QSites x hp+i) = (f : ℤ) := by
    intro τ hτ i hi
    have hlt := h2q3_idx_lt hτ hi
    refine ⟨by omega, ?_, ?_⟩
    · have := h2q3m6_span_mem hGp2 (τ*h2QSites x hp+i) hlt
      rwa [← Nat.add_assoc] at this
    · obtain ⟨f, hf⟩ := hGpart ⟨τ, hτ⟩ ⟨i, hi⟩
      exact ⟨f.val, f.isLt, hf⟩
  obtain ⟨body, hbody, hE⟩ := h2q3m1_run (addr := pr) (d := d) hP hS D hrows (by omega)
  have hL : L' = o.L := by
    have τ0 := o.G.pick (fun _ => none)
    exact ((hGfam τ0).1).symm.trans (hLn τ0).1
  have hnm : nmax' = o.nmax := by
    have τ0 := o.G.pick (fun _ => none)
    exact ((hGfam τ0).2).symm.trans (hLn τ0).2
  subst hL hnm
  refine ⟨body, hbody, hE.mono (le_of_eq (by rw [show o.F + h2QSites x hp + 1 =
      h2QSites x hp + o.F + 1 by omega])) ?_⟩
  rintro σ' r' ⟨hout, hr, hSeg', hDn, hcnt⟩
  have hSame : ∀ z < g, σ'.mem z = mem z := fun z hz => hout z (Or.inl hz)
  refine ⟨fun z hz => hout z hz, hr, o.L, o.nmax, unitTab, g+10, o.cat, polTab, hSeg',
    ⟨Nat.zero_le _, by omega, hDn⟩, hGfam, hNC, fun τ f => ?_, ⟨Nat.zero_le _, by omega,
      h2q3_dense_mono hr hGu2⟩, fun τ f => ?_, ⟨Nat.zero_le _, by omega, ?_⟩,
    h2q3s7c_catAt_frame hCat (fun z hz => hSame z (by omega)) hr (by omega), fun τ c hv f => ?_,
    ⟨Nat.zero_le _, by omega, h2q3_dense_mono hr hPt2⟩⟩
  · refine (hGunit τ f).congr fun i hi => hSame _ ?_
    have := h2q3_idx_lt τ.isLt f.isLt
    simp at hi
    have : (τ.val*o.F+f.val)*(o.L+2)+(o.L+2) ≤ o.T*o.F*(o.L+2) := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  · have e : h2q3m1Cnt_ mem partTab (h2QSites x hp) τ.val (h2QSites x hp) f.val =
        ((o.G.fam τ).U f).n := (hGrows τ f).1
    rw [(hcnt τ.val τ.isLt f.val f.isLt).1, e]
  · refine h2q3m6_span_of fun i hi => ?_
    have h1 := (hcnt (i/o.F) (by
      rw [Nat.div_lt_iff_lt_mul hF0]; exact hi) (i%o.F) (Nat.mod_lt _ hF0)).2
    rwa [show g+10+i/o.F*o.F+i%o.F = g+10+i by
      have := Nat.div_add_mod' i o.F; omega] at h1
  · obtain ⟨e1, e2⟩ := hPcls τ c hv
    have hk : h2Q3ClsCode (o.G.fam τ) c < o.NC :=
      lt_of_lt_of_le (h2q3s7c_clsCode_lt (o.G.fam τ) c) (hPNC τ)
    have i1 := h2q3_idx_lt τ.isLt hk
    refine (e2 f).congr fun i hi => hSame _ ?_
    have := h2q3_idx_lt i1 f.isLt
    simp at hi
    have : ((τ.val*o.NC+h2Q3ClsCode (o.G.fam τ) c)*o.F+f.val)*2+2 ≤ o.T*o.NC*o.F*2 := by omega
    omega

def h2q3nlkOglobLeaf (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) : H2Q3NLeaf (H2Q3NOglobL C Q Nb M ε ps 1000) where
  lib := [h2q3m1Body]
  ent := 0
  spec P base hI := by
    have hP : P[base+0]? = some h2q3m1Body := by simpa using hI 0 (by simp)
    exact h2q3nlk_oglob_spec C Q Nb M ε ps (base+0) P hP

/-- (leaf, S) -/
theorem h2q3nlib_oglob_done : type_of% @h2q3nlib_oglob :=
  fun C Q Nb M ε ps => ⟨1000, ⟨h2q3nlkOglobLeaf C Q Nb M ε ps⟩⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2q3nlib_oglob_done

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKD3` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K3 `driver` (h2q3nkd_): the reads of the prelude
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
  {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ}

/-- The chain `r₀ → rd → dsc → sites`. -/
theorem h2q3nkd_ofacts (o : H2Q3NObj C x hp)
    (hR : o.Rec Q Nb M ε ps lim hn source plan b hb mem live) :
    ∃ dsc : ℕ, mem (o.r₀+1) = (o.rd : ℤ) ∧ ((o.r₀+1 : ℕ) : ℤ) ∈ live ∧
      mem (o.rd+2) = (dsc : ℤ) ∧ ((o.rd+2 : ℕ) : ℤ) ∈ live ∧
      mem dsc = (h2QSites x hp : ℤ) ∧ (dsc : ℤ) ∈ live ∧
      o.r₀+7 ≤ o.fr₀ ∧ o.rd+4 ≤ o.r₀ ∧ dsc+9 ≤ o.fr₀ := by
  obtain ⟨hSeg0, hDense0, hr0fr, hBase, -⟩ := hR
  obtain ⟨hfrd, hDA, hLn, hCat, -⟩ := hBase
  obtain ⟨hF0, hNat, -, -, -⟩ := hDA
  obtain ⟨ra, fra, dsc, geo, e, hSegR, hDenseR, -, hrdfr, -, hDNat, hGeo⟩ := hNat
  obtain ⟨nG, siteTab, capTab, reqTab, jobTab, qwTab, widTab, eG, hDSeg, hDDense, hDle, -⟩ := hDNat
  have sl : ∀ (a n : ℕ) (hs : oracleLightDenseSpan live a n) (i : ℕ), i < n →
      ((a+i : ℕ) : ℤ) ∈ live := fun a n hs i hi => by
    have := hs i (by positivity) (by exact_mod_cast hi); push_cast; exact this
  have m1 : mem (o.r₀+1) = o.rd := by simpa using h2q3m1_seg_get hSeg0 1 (by simp)
  have d2 : mem (o.rd+2) = dsc := by simpa using h2q3m1_seg_get hSegR 2 (by simp)
  have s0 : mem dsc = h2QSites x hp := by simpa using h2q3m1_seg_get hDSeg 0 (by simp)
  refine ⟨dsc, m1, sl _ 7 hDense0 1 (by norm_num), d2, sl _ 4 hDenseR 2 (by norm_num), s0,
    by simpa using sl _ 9 hDDense 0 (by norm_num), by omega, by omega, by omega⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKD4` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K3 `driver` (h2q3nkd_): the first block (`PA`) and the doubling loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem h2q3nkd_pa_ok (s : SlSt) (r3 g r0 ng gdT rOff rd dsc sites : ℕ)
    (h1 : s.ρ 1 = r3) (h2 : s.ρ 2 = g)
    (m1 : KRLd s.μ s.r lim.space (r3+1) r0) (m2 : KRLd s.μ s.r lim.space (r3+2) ng)
    (m3 : KRLd s.μ s.r lim.space (r3+3) gdT) (m4 : KRLd s.μ s.r lim.space (r3+4) rOff)
    (m5 : KRLd s.μ s.r lim.space (r0+1) rd) (m6 : KRLd s.μ s.r lim.space (rd+2) dsc)
    (m7 : KRLd s.μ s.r lim.space dsc sites) (hB : lim.space ≤ B) (hB5 : 5 ≤ B) :
    smOk h2q3nkuE0 lim P d B h2q3nkdPA s := by
  obtain ⟨a1, l1, p1⟩ := m1
  obtain ⟨a2, l2, p2⟩ := m2
  obtain ⟨a3, l3, p3⟩ := m3
  obtain ⟨a4, l4, p4⟩ := m4
  obtain ⟨a5, l5, p5⟩ := m5
  obtain ⟨a6, l6, p6⟩ := m6
  obtain ⟨a7, l7, p7⟩ := m7
  simp only [h2q3nkdPA, smOk, Sm.ok, Sm.step_ld', Sm.step_set', slRok, slEv, h1, h2,
    Function.update_apply, Nat.reduceEqDiff, reduceIte, and_true, add_zero, a1, a2, a3, a4, a5,
    a6, a7, Int.toNat_natCast] at *
  and_intros <;> first | trivial | omega | assumption

theorem h2q3nkd_pa_run (s : SlSt) (r3 g r0 ng gdT rOff rd dsc sites : ℕ)
    (h1 : s.ρ 1 = r3) (h2 : s.ρ 2 = g)
    (a1 : s.μ (r3+1) = r0) (a2 : s.μ (r3+2) = ng) (a3 : s.μ (r3+3) = gdT)
    (a4 : s.μ (r3+4) = rOff) (a5 : s.μ (r0+1) = rd) (a6 : s.μ (rd+2) = dsc)
    (a7 : s.μ dsc = sites) :
    let t := smRun h2q3nkuE0 h2q3nkdPA s
    t.ρ 3 = r0 ∧ t.ρ 4 = ng ∧ t.ρ 5 = gdT ∧ t.ρ 6 = rOff ∧ t.ρ 7 = rd ∧ t.ρ 8 = dsc ∧
      t.ρ 9 = sites ∧ t.ρ 15 = 1 ∧
      (∀ x, x ≠ 3 → x ≠ 4 → x ≠ 5 → x ≠ 6 → x ≠ 7 → x ≠ 8 → x ≠ 9 → x ≠ 15 → t.ρ x = s.ρ x) ∧
      t.μ = s.μ ∧ t.r = s.r := by
  simp only [h2q3nkdPA, smRun, Sm.step_ld', Sm.step_set', slEv, h1, h2, a1, a2, a3, a4, a5, a6,
    a7, Function.update_apply, Nat.reduceEqDiff, reduceIte, Int.toNat_natCast]
  and_intros <;> try simp
  intro x h3 h4 h5 h6 h7 h8 h9 h15
  simp [h3, h4, h5, h6, h7, h8, h9, h15]

/-- The doubling loop. -/
theorem h2q3nkd_pow_iter (s : SlSt) (sites : ℕ) :
    ∀ j, (smIter h2q3nkuE0 h2q3nkdPow 16 s j).ρ 15 = (s.ρ 15)*2^j ∧
      (smIter h2q3nkuE0 h2q3nkdPow 16 s j).ρ 16 = j ∧
      (∀ x, x ≠ 15 → x ≠ 16 → (smIter h2q3nkuE0 h2q3nkdPow 16 s j).ρ x = s.ρ x) ∧
      (smIter h2q3nkuE0 h2q3nkdPow 16 s j).μ = s.μ ∧ (smIter h2q3nkuE0 h2q3nkdPow 16 s j).r = s.r
  | 0 => by
    simp [smIter, Function.update_apply]
    intro x h15 h16; simp [h15, h16]
  | j+1 => by
    obtain ⟨i1, i2, i3, i4, i5⟩ := h2q3nkd_pow_iter s sites j
    simp only [smIter]
    generalize smIter h2q3nkuE0 h2q3nkdPow 16 s j = t at *
    simp only [smRun, h2q3nkdPow, Sm.step_set', slEv, Function.update_apply]
    refine ⟨by simp [i1]; ring, by simp, fun x h15 h16 => ?_, i4, i5⟩
    simp [h15, h16, i3 x h15 h16]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKD5` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K3 `driver` (h2q3nkd_): the first segment `PA ; for pow`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}

set_option maxHeartbeats 4000000 in
theorem h2q3nkd_s1 (hB : (B : ℤ) ≤ lim.word) (hBsp : lim.space ≤ B) (hB5 : 5 ≤ B)
    (b r3 g r0 ng gdT rOff rd dsc sites : ℕ) (mem : ℕ → ℤ) (live : Set ℤ)
    (hpow : 2^sites ≤ B)
    (m1 : KRLd mem live lim.space (r3+1) r0) (m2 : KRLd mem live lim.space (r3+2) ng)
    (m3 : KRLd mem live lim.space (r3+3) gdT) (m4 : KRLd mem live lim.space (r3+4) rOff)
    (m5 : KRLd mem live lim.space (r0+1) rd) (m6 : KRLd mem live lim.space (rd+2) dsc)
    (m7 : KRLd mem live lim.space dsc sites) :
    IEnds lim P d (smStmt h2q3nkdPA ;; (Stmt.for 16 (v 9) (smStmt h2q3nkdPow) ;; smStmt []))
      (m3init [b, r3, g] mem live).σ live (100+30*sites)
      fun σ' r' => ∃ t : SlSt, σ' = t.σ ∧ t.r ⊆ r' ∧ t.μ = mem ∧ t.r = live ∧ t.ρ 0 = b ∧
        t.ρ 1 = r3 ∧ t.ρ 2 = g ∧ t.ρ 3 = r0 ∧ t.ρ 4 = ng ∧ t.ρ 5 = gdT ∧ t.ρ 6 = rOff ∧
        t.ρ 9 = sites ∧ t.ρ 15 = 2^sites ∧ t.ρ 16 = sites := by
  have hsw : (sites : ℤ) ≤ lim.word := by
    have h1 := Nat.lt_two_pow_self (n := sites)
    exact le_trans (by exact_mod_cast (show sites ≤ B by omega)) hB
  set s0 := m3init [b, r3, g] mem live with hs0
  have hs0ρ : ∀ x, s0.ρ x = [b, r3, g].getD x 0 := fun x => rfl
  have hpa := h2q3nkd_pa_ok (lim := lim) (P := P) (d := d) (B := B) s0 r3 g r0 ng gdT rOff rd dsc
    sites (hs0ρ 1) (hs0ρ 2) m1 m2 m3 m4 m5 m6 m7 hBsp hB5
  have hpr := h2q3nkd_pa_run s0 r3 g r0 ng gdT rOff rd dsc sites (hs0ρ 1) (hs0ρ 2) m1.1 m2.1 m3.1
    m4.1 m5.1 m6.1 m7.1
  obtain ⟨q3, q4, q5, q6, q7, q8, q9, q15, qo, qm, qr⟩ := hpr
  have hit := h2q3nkd_pow_iter (smRun h2q3nkuE0 h2q3nkdPA s0) sites
  have hbody : ∀ a ∈ h2q3nkdPow, a.dest ≠ some 16 := by simp [h2q3nkdPow, Sm.dest]
  have hq : ∀ x, x ≠ 3 → x ≠ 4 → x ≠ 5 → x ≠ 6 → x ≠ 7 → x ≠ 8 → x ≠ 9 → x ≠ 15 →
      (smRun h2q3nkuE0 h2q3nkdPA s0).ρ x = [b, r3, g].getD x 0 := fun x a3 a4 a5 a6 a7 a8 a9 a15 => by
    rw [qo x a3 a4 a5 a6 a7 a8 a9 a15]; rfl
  refine (smProc3_iends h2q3nkuE0 hB h2q3nkdPA [] h2q3nkdPow 16 (v 9) sites s0 live le_rfl hpa hbody
    ?_ ?_ ?_ hsw).mono ?_ ?_
  · intro j hj
    obtain ⟨i1, i2, i3, i4, i5⟩ := hit j
    simp [slRok, slEv, i3 9 (by omega) (by omega), q9]
  · intro j hj
    obtain ⟨i1, i2, i3, i4, i5⟩ := hit j
    have hj2 : 2^j ≤ 2^sites := Nat.pow_le_pow_right (by omega) hj.le
    have hj3 : 2^(j+1) ≤ 2^sites := Nat.pow_le_pow_right (by omega) hj
    generalize smIter h2q3nkuE0 h2q3nkdPow 16 (smRun h2q3nkuE0 h2q3nkdPA s0) j = u at i1 ⊢
    simp only [smOk, h2q3nkdPow, Sm.ok, slRok, slEv, i1, q15, and_true, one_mul]
    refine ⟨trivial, trivial, ?_⟩
    rw [← two_mul, ← pow_succ']; omega
  · trivial
  · simp [smCost, Sm.cost, h2q3nkdPA, h2q3nkdPow, Expr.cost, Finset.sum_const]
    omega
  · intro σ' r' ⟨h1, h2⟩
    obtain ⟨i1, i2, i3, i4, i5⟩ := hit sites
    refine ⟨_, h1, h2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show (smIter h2q3nkuE0 h2q3nkdPow 16 (smRun h2q3nkuE0 h2q3nkdPA s0) sites).μ = mem
      rw [i4, qm]; rfl
    · show (smIter h2q3nkuE0 h2q3nkdPow 16 (smRun h2q3nkuE0 h2q3nkdPA s0) sites).r = live
      rw [i5, qr]; rfl
    · exact (i3 0 (by omega) (by omega)).trans (hq 0 (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega))
    · exact (i3 1 (by omega) (by omega)).trans (hq 1 (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega))
    · exact (i3 2 (by omega) (by omega)).trans (hq 2 (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega))
    · exact (i3 3 (by omega) (by omega)).trans q3
    · exact (i3 4 (by omega) (by omega)).trans q4
    · exact (i3 5 (by omega) (by omega)).trans q5
    · exact (i3 6 (by omega) (by omega)).trans q6
    · exact (i3 9 (by omega) (by omega)).trans q9
    · exact i1.trans (by rw [q15, one_mul])
    · exact i2

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKD6` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K3 `driver` (h2q3nkd_): the layout block `PB`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}

/-- The width of the workspace, as computed by the program. -/
theorem h2q3nkd_pb_ok (s : SlSt) (g T F L sites ng P2 : ℕ)
    (h2 : s.ρ 2 = g) (h4 : s.ρ 4 = ng) (h9 : s.ρ 9 = sites) (h15 : s.ρ 15 = P2)
    (m1 : KRLd s.μ s.r lim.space g T) (m2 : KRLd s.μ s.r lim.space (g+1) F)
    (m3 : KRLd s.μ s.r lim.space (g+2) L) (hB : lim.space ≤ B) (hB5 : 5 ≤ B) (hP : 2*P2+4 ≤ B)
    (hend : g+T*F+10+ng*5+F*(L+1)+(3*(L+1)+11)+(sites+L+8)+F*(2*P2+4)+16 ≤ B) :
    smOk h2q3nkuE0 lim P d B h2q3nkdPB s := by
  obtain ⟨a1, l1, p1⟩ := m1
  obtain ⟨a2, l2, p2⟩ := m2
  obtain ⟨a3, l3, p3⟩ := m3
  have hTF : T*F ≤ B := by omega
  have hF1 : F*(L+1) ≤ B := by omega
  have hF2 : F*(2*P2+4) ≤ B := by omega
  have hn5 : ng*5 ≤ B := by omega
  simp only [h2q3nkdPB, smOk, Sm.ok, Sm.step_ld', Sm.step_set', slRok, slEv, h2, h4, h9, h15,
    Function.update_apply, Nat.reduceEqDiff, reduceIte, and_true, add_zero, a1, a2, a3,
    Int.toNat_natCast] at *
  and_intros <;> first | trivial | omega | assumption

theorem h2q3nkd_pb_run (s : SlSt) (g T F L sites ng P2 : ℕ)
    (h2 : s.ρ 2 = g) (h4 : s.ρ 4 = ng) (h9 : s.ρ 9 = sites) (h15 : s.ρ 15 = P2)
    (a1 : s.μ g = T) (a2 : s.μ (g+1) = F) (a3 : s.μ (g+2) = L) :
    let t := smRun h2q3nkuE0 h2q3nkdPB s
    t.ρ 11 = T ∧ t.ρ 12 = F ∧ t.ρ 13 = L ∧ t.ρ 14 = T*F ∧ t.ρ 17 = g+T*F+10 ∧
      t.ρ 25 = ng*5 ∧ t.ρ 18 = g+T*F+10+ng*5 ∧
      t.ρ 24 = g+T*F+10+ng*5+(F*(L+1)+(3*(L+1)+11)+(sites+L+8)+F*(2*P2+4)+16) ∧
      (∀ x, x ≠ 11 → x ≠ 12 → x ≠ 13 → x ≠ 14 → x ≠ 17 → x ≠ 18 → x ≠ 19 → x ≠ 20 → x ≠ 21 →
        x ≠ 22 → x ≠ 23 → x ≠ 24 → x ≠ 25 → t.ρ x = s.ρ x) ∧ t.μ = s.μ ∧ t.r = s.r := by
  simp only [h2q3nkdPB, smRun, Sm.step_ld', Sm.step_set', slEv, h2, h4, h9, h15, a1, a2, a3,
    Function.update_apply, Nat.reduceEqDiff, reduceIte, Int.toNat_natCast]
  and_intros <;> try simp
  intro x h11 h12 h13 h14 h17 h18 h19 h20 h21 h22 h23 h24 h25
  simp [h11, h12, h13, h14, h17, h18, h19, h20, h21, h22, h23, h24, h25]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKD7` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K3 `driver` (h2q3nkd_): the loop invariant and its hypotheses
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The hypotheses of `H2Q3NKDriverSpec` (with `T > 0` discharged). -/
structure KDEnv (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)
    (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (k : H2Q3NGObj C x hp)
    (mem : ℕ → ℤ) (live : Set ℤ) : Prop where
  hrec : k.Rec Q Nb M ε ps lim hn source plan b hb mem live
  std : Std lim
  dep : d+8 ≤ lim.depth
  sp : k.fr₃+h2Q3NKeyCells k ≤ lim.space
  w2 : ((h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) k.o.L : ℕ) : ℤ) ≤ lim.word
  w4 : ((((x.n+h2QSites x hp+2)^2 : ℕ) : ℤ) ≤ lim.word)

section

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (k : H2Q3NGObj C x hp)

def h2q3nkdGrp : ℕ := k.fr₃+(10+k.o.T*k.o.F)
def h2q3nkdWs : ℕ := h2q3nkdGrp k+5*k.ng
def h2q3nkdKp0 : ℕ := h2q3nkdWs k+h2Q3NKWs k.o

/-- The state before the table of records is cleared. -/
structure KDPre (t0 : SlSt) (mem : ℕ → ℤ) (live : Set ℤ) : Prop where
  r1 : t0.ρ 1 = k.r₃
  r2 : t0.ρ 2 = k.fr₃
  r3 : t0.ρ 3 = k.o.r₀
  r4 : t0.ρ 4 = k.ng
  r5 : t0.ρ 5 = k.gdT
  r6 : t0.ρ 6 = k.rOff
  r17 : t0.ρ 17 = h2q3nkdGrp k
  r18 : t0.ρ 18 = h2q3nkdWs k
  r24 : t0.ρ 24 = h2q3nkdKp0 k
  r25 : t0.ρ 25 = k.ng*5
  below : ∀ z < k.fr₃, t0.μ z = mem z
  sub : live ⊆ t0.r
  glob : H2Q3SGlobAt C k.o.G k.o.sel k.o.NC t0.μ t0.r k.fr₃ (k.fr₃+(10+k.o.T*k.o.F))

/-- The state entering the record loop. -/
structure KDSt (t0 : SlSt) (mem : ℕ → ℤ) (live : Set ℤ) : Prop extends KDPre k t0 mem live where
  grpIn : oracleLightDenseSpan t0.r (h2q3nkdGrp k) (5*k.ng)

/-- The invariant of the record loop after `j` records. -/
def KDInv (t0 : SlSt) (j : ℕ) (t : SlSt) : Prop :=
  t.ρ 1 = k.r₃ ∧ t.ρ 2 = k.fr₃ ∧ t.ρ 3 = k.o.r₀ ∧ t.ρ 4 = k.ng ∧ t.ρ 5 = k.gdT ∧
  t.ρ 6 = k.rOff ∧ t.ρ 17 = h2q3nkdGrp k ∧ t.ρ 18 = h2q3nkdWs k ∧
  t.ρ 24 = h2q3nkdKp k (h2q3nkdKp0 k) j ∧ t.ρ 26 = j ∧
  (∀ y < h2q3nkdGrp k, t.μ y = t0.μ y) ∧ t0.r ⊆ t.r ∧
  ∀ s : Fin k.ng, s.val < j → KDRec k t.μ t.r (h2q3nkdGrp k) (h2q3nkdKp k (h2q3nkdKp0 k) s.val) s

/-- The clock of the round of record `j`. -/
def h2q3nkdRB (c2 j : ℕ) : ℕ :=
  if h : j < k.ng then
    c2*(h2Q3NKRecW k.o+(h2Q3NKCnt k.o (k.gd ⟨j, h⟩)+1)*(2*k.o.F+1)*(h2QSites x hp+1)*(k.o.L+2))+10
  else 0

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKD8` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K3 `driver` (h2q3nkd_): one round of the record loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {P : Program} {d B : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {k : H2Q3NGObj C x hp}
  {mem : ℕ → ℤ} {live : Set ℤ}

theorem h2q3nkd_gdlen {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
    {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    (h : k.Rec Q Nb M ε ps lim hn source plan b hb mem live) (s : Fin k.ng) :
    (k.gd s).length = 3+2*k.o.F := h.2.2.2.2.2.2.2.1 s

set_option maxHeartbeats 4000000 in
theorem h2q3nkd_round (hB : (B : ℤ) ≤ lim.word) {c2 : ℕ} {A : H2Q3NKAddr}
    (Hk : H2Q3NKrecSpec C Q Nb M ε ps c2 A P)
    (E : KDEnv C Q Nb M ε ps lim d hn source plan b hb k mem live)
    (t0 : SlSt) (hS : KDSt k t0 mem live) (j : ℕ) (hj : j < k.ng) (t : SlSt)
    (hI : KDInv k t0 j t) (r1 : Set ℤ) (hr1 : t.r ⊆ r1) :
    IEnds lim P d (h2q3nkdRound A) t.σ r1 (h2q3nkdRB k c2 j)
      fun σ' r' => ∃ t' : SlSt,
        KDInv k t0 (j+1) { t' with ρ := Function.update t'.ρ 26 (j+1) } ∧ t'.ρ 26 = j ∧
        σ' = t'.σ ∧ t'.r ⊆ r' := by
  obtain ⟨i1, i2, i3, i4, i5, i6, i17, i18, i24, i26, hlow, hsub, hrecs⟩ := hI
  set s : Fin k.ng := ⟨j, hj⟩ with hs
  have hspc := E.sp
  unfold h2Q3NKeyCells at hspc
  have hKle : h2q3nkdKp k (h2q3nkdKp0 k) j+h2q3nkdSz k s ≤
      h2q3nkdKp0 k+∑ s : Fin k.ng, h2q3nkdSz k s := h2q3nkdKp_le k (h2q3nkdKp0 k) s
  have hKge : h2q3nkdKp0 k ≤ h2q3nkdKp k (h2q3nkdKp0 k) j := by unfold h2q3nkdKp; omega
  have hsz : h2q3nkdSz k s = (2+2*k.o.F)+h2Q3NKCnt k.o (k.gd s)*(2*k.o.F) := rfl
  have hP0 : h2q3nkdGrp k = k.fr₃+(10+k.o.T*k.o.F) := rfl
  have hW0 : h2q3nkdWs k = h2q3nkdGrp k+5*k.ng := rfl
  have hK0 : h2q3nkdKp0 k = h2q3nkdWs k+h2Q3NKWs k.o := rfl
  have hSame : ∀ z < k.fr₃, t.μ z = mem z := fun z hz => by
    rw [hlow z (by omega), hS.below z hz]
  have hlive : live ⊆ r1 := hS.sub.trans (hsub.trans hr1)
  have henv : H2Q3NGEnv C Q Nb M ε ps lim k t.μ r1 :=
    ⟨hn, source, plan, b, hb, h2q3nkd_grec_frame E.hrec hSame hlive⟩
  have hglob : H2Q3SGlobAt C k.o.G k.o.sel k.o.NC t.μ r1 k.fr₃ (k.fr₃+(10+k.o.T*k.o.F)) :=
    h2q3s7c_globAt_frame C hS.glob (fun z hz => hlow z (by omega)) (hsub.trans hr1) le_rfl
  have hgrp : oracleLightDenseSpan r1 (h2q3nkdGrp k) (5*k.ng) :=
    h2q3_dense_mono (hsub.trans hr1) hS.grpIn
  have hsp : h2q3nkdKp k (h2q3nkdKp0 k) j+(2+2*k.o.F)+h2Q3NKCnt k.o (k.gd s)*(2*k.o.F) ≤
      lim.space := by
    have : ∑ s : Fin k.ng, h2q3nkdSz k s = ∑ s : Fin k.ng, ((2+2*k.o.F)+h2Q3NKCnt k.o (k.gd s)*(2*k.o.F)) := rfl
    omega
  have hk := Hk lim (d+1) k t.μ r1 k.fr₃ (h2q3nkdGrp k) (h2q3nkdWs k)
    (h2q3nkdKp k (h2q3nkdKp0 k) j) s henv hglob le_rfl (by omega) (by omega) (by omega) hgrp hsp
    E.std (by have := E.dep; omega) E.w2 E.w4
  have hv : (([v 1, v 2, v 17, v 26, v 18, v 24].map (slEv t.ρ)).map (fun z : ℕ => (z : ℤ))) =
      [(k.r₃ : ℤ),(k.fr₃ : ℤ),(h2q3nkdGrp k : ℤ),(s.val : ℤ),(h2q3nkdWs k : ℤ),
        (h2q3nkdKp k (h2q3nkdKp0 k) j : ℤ)] := by
    simp [slEv, i1, i2, i17, i26, i18, i24, hs]
  have hcall := h2q3nkr_call_nat (d := d) hB A.krec [v 1, v 2, v 17, v 26, v 18, v 24] 24 t r1
    (by simp [slRok]) (by have := E.dep; omega) (T' := c2*(h2Q3NKRecW k.o+
      (h2Q3NKCnt k.o (k.gd s)+1)*(2*k.o.F+1)*(h2QSites x hp+1)*(k.o.L+2))) (R := _)
    (by rw [hv]; exact hk) (by
      rintro ret μ' r' ⟨rfl, -⟩; positivity)
  refine hcall.mono ?_ ?_
  · simp only [h2q3nkdRB, hj, dite_true, ← hs]
    simp [Expr.cost]
    omega
  · rintro σ' r' ⟨ret, μ', ⟨hret, hsame, hsub', hdense, tt, τ, cc, p, ω, kl, hdesc, hseg1, hseg2, hnd,
      hseg3, hlen, hiff⟩, rfl⟩
    have hr' : ret.toNat = h2q3nkdKp k (h2q3nkdKp0 k) (j+1) := by
      rw [hret, Int.toNat_natCast, h2q3nkdKp_succ k _ j hj, hsz]
      omega
    have hgl := h2q3nkd_gdlen E.hrec
    have hKrec : KDRec k μ' r' (h2q3nkdGrp k) (h2q3nkdKp k (h2q3nkdKp0 k) j) s := by
      refine ⟨tt, τ, cc, p, ω, kl, hdesc, hseg1, hseg2, hnd, hseg3, hlen, fun kw hkw => ?_, hiff, ?_⟩
      · obtain ⟨kk, -, rfl⟩ := (hiff kw).1 hkw
        exact h2q3nkd_keyw_len k τ kk
      · convert hdense using 2
        rw [hsz]; push_cast; ring
    refine ⟨⟨Function.update t.ρ 24 ret.toNat, μ', r'⟩, ?_, by simp [Function.update_apply, i26], rfl, Set.Subset.refl _⟩
    refine ⟨by simp [Function.update_apply, i1], by simp [Function.update_apply, i2],
      by simp [Function.update_apply, i3], by simp [Function.update_apply, i4],
      by simp [Function.update_apply, i5], by simp [Function.update_apply, i6],
      by simp [Function.update_apply, i17], by simp [Function.update_apply, i18],
      by simp [Function.update_apply, hr'], by simp [Function.update_apply], fun y hy => ?_,
      hsub.trans (hr1.trans hsub'), fun s' hs' => ?_⟩
    · show μ' y = t0.μ y
      rw [hsame y ⟨by omega, by omega, by omega⟩, hlow y hy]
    · by_cases hsj : s'.val = j
      · have : s' = s := Fin.ext hsj
        subst this
        rw [hsj]
        exact hKrec
      · have hlt : s'.val < j := by omega
        refine (hrecs s' hlt).frame k (hgl s') (hr1.trans hsub') fun y hy => ?_
        have hsv : s.val = j := rfl
        have hK1 : h2q3nkdKp k (h2q3nkdKp0 k) (s'.val+1) =
            h2q3nkdKp k (h2q3nkdKp0 k) s'.val+h2q3nkdSz k s' :=
          h2q3nkdKp_succ k (h2q3nkdKp0 k) s'.val s'.isLt
        have hK2 := h2q3nkdKp_mono k (h2q3nkdKp0 k) (show s'.val+1 ≤ j by omega)
        have hK3 := h2q3nkdKp_mono k (h2q3nkdKp0 k) (show 0 ≤ s'.val from Nat.zero_le _)
        have hK4 : h2q3nkdKp k (h2q3nkdKp0 k) 0 = h2q3nkdKp0 k := by simp [h2q3nkdKp]
        have hs'1 : s'.val < k.ng := s'.isLt
        show μ' y = t.μ y
        refine hsame y ⟨?_, ?_, ?_⟩ <;> rcases hy with hy | hy <;> omega

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKD9` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K3 `driver` (h2q3nkd_): the loop over the records
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {P : Program} {d B : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {k : H2Q3NGObj C x hp}
  {mem : ℕ → ℤ} {live : Set ℤ}

theorem h2q3nkd_loop (hB : (B : ℤ) ≤ lim.word) {c2 : ℕ} {A : H2Q3NKAddr}
    (Hk : H2Q3NKrecSpec C Q Nb M ε ps c2 A P)
    (E : KDEnv C Q Nb M ε ps lim d hn source plan b hb k mem live)
    (t0 : SlSt) (hS : KDSt k t0 mem live) (hng : (k.ng : ℤ) ≤ lim.word)
    (r0 : Set ℤ) (hr0 : t0.r ⊆ r0) :
    IEnds lim P d (Stmt.for 26 (v 4) (h2q3nkdRound A)) t0.σ r0
      ((∑ j ∈ Finset.range k.ng, ((v 4).cost+h2q3nkdRB k c2 j+7))+(v 4).cost+5)
      fun σ' r' => ∃ t : SlSt, KDInv k t0 k.ng t ∧ σ' = t.σ ∧ t.r ⊆ r' := by
  refine h2q3nkr_for hB 26 (v 4) k.ng (h2q3nkdRound A) t0 r0 hr0 (KDInv k t0)
    (fun j t' => KDInv k t0 (j+1) { t' with ρ := Function.update t'.ρ 26 (j+1) })
    (h2q3nkdRB k c2) ?_ ?_ ?_ ?_ ?_ hng
  · have hK0 : h2q3nkdKp k (h2q3nkdKp0 k) 0 = h2q3nkdKp0 k := by simp [h2q3nkdKp]
    refine ⟨by simpa using hS.r1, by simpa using hS.r2, by simpa using hS.r3, by simpa using hS.r4,
      by simpa using hS.r5, by simpa using hS.r6, by simpa using hS.r17, by simpa using hS.r18,
      by simpa [hK0] using hS.r24, by simp, fun y _ => rfl, Set.Subset.refl _, fun s hs => ?_⟩
    omega
  · rintro j t ⟨-, -, -, -, -, -, -, -, -, h26, -⟩; exact h26
  · rintro j hj t hI r1 hr1
    exact h2q3nkd_round hB Hk E t0 hS j hj t hI r1 hr1
  · rintro j t h _; exact h
  · rintro j hj t ⟨-, -, -, h4, -⟩
    refine ⟨by simp [slRok], by simp [slEv, h4]⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKD10` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K3 `driver` (h2q3nkd_): the first segment, from the hypotheses
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3nkd_pow_le (s : ℕ) : 2*2^s+4 ≤ 2^(14*s+10) := by
  have h1 : 1 ≤ 2^s := Nat.one_le_two_pow
  have h2 : 2^(s+3) ≤ 2^(14*s+10) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 2^(s+3) = 8*2^s := by rw [pow_add]; ring
  omega

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {d : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {k : H2Q3NGObj C x hp}
  {mem : ℕ → ℤ} {live : Set ℤ}

/-- The word and space bounds in terms of `B = lim.word.toNat`. -/
theorem h2q3nkd_words (E : KDEnv C Q Nb M ε ps lim d hn source plan b hb k mem live) :
    ((lim.word.toNat : ℕ) : ℤ) ≤ lim.word ∧ lim.space ≤ lim.word.toNat ∧ 5 ≤ lim.word.toNat ∧
      2^(14*h2QSites x hp+10) ≤ lim.word.toNat := by
  have h100 : 100 ≤ lim.word := E.std.const_le
  have h1 := h2q3nkr_uw_ge (h2QSites x hp) k.o.L
  have h2 : 1 ≤ h2Q3SOwnW C := h2Q3SOwnW_pos C
  have h3 : h2Q3SUnitWord (h2QSites x hp) k.o.L ≤
      h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) k.o.L := Nat.le_mul_of_pos_left _ h2
  have h4 := E.w2
  have h5 := E.std.space_le
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- The reads of the first block. -/
theorem h2q3nkd_reads (E : KDEnv C Q Nb M ε ps lim d hn source plan b hb k mem live) :
    ∃ dsc : ℕ, KRLd mem live lim.space (k.r₃+1) k.o.r₀ ∧ KRLd mem live lim.space (k.r₃+2) k.ng ∧
      KRLd mem live lim.space (k.r₃+3) k.gdT ∧ KRLd mem live lim.space (k.r₃+4) k.rOff ∧
      KRLd mem live lim.space (k.o.r₀+1) k.o.rd ∧ KRLd mem live lim.space (k.o.rd+2) dsc ∧
      KRLd mem live lim.space dsc (h2QSites x hp) := by
  have hR := E.hrec
  obtain ⟨hRo, hr0, hSeg, hDense, hr3, -⟩ := hR
  obtain ⟨dsc, f1, l1, f2, l2, f3, l3, b1, b2, b3⟩ := h2q3nkd_ofacts k.o hRo
  have hsp := E.sp
  have sl : ∀ i < 5, ((k.r₃+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := hDense i (by positivity) (by exact_mod_cast hi); push_cast; exact this
  refine ⟨dsc, ⟨by simpa using h2q3m1_seg_get hSeg 1 (by simp), sl 1 (by norm_num), by omega⟩,
    ⟨by simpa using h2q3m1_seg_get hSeg 2 (by simp), sl 2 (by norm_num), by omega⟩,
    ⟨by simpa using h2q3m1_seg_get hSeg 3 (by simp), sl 3 (by norm_num), by omega⟩,
    ⟨by simpa using h2q3m1_seg_get hSeg 4 (by simp), sl 4 (by norm_num), by omega⟩,
    ⟨f1, l1, by omega⟩, ⟨f2, l2, by omega⟩, ⟨f3, l3, by omega⟩⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKD11` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K3 `driver` (h2q3nkd_): the globals call and the layout block
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {P : Program} {d B : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {k : H2Q3NGObj C x hp}
  {mem : ℕ → ℤ} {live : Set ℤ}

/-- The cost of the `oglob` call. -/
def h2q3nkdOgW (k : H2Q3NGObj C x hp) : ℕ :=
  k.o.T*(h2QSites x hp+k.o.F+1)+1

set_option maxHeartbeats 4000000 in
theorem h2q3nkd_sa (hB : (B : ℤ) ≤ lim.word) (hBsp : lim.space ≤ B) (hB5 : 5 ≤ B)
    (hPw : 2^(14*h2QSites x hp+10) ≤ B) {cg : ℕ} {A : H2Q3NKAddr}
    (Hog : H2Q3NOglobL C Q Nb M ε ps cg A.oglob P)
    (E : KDEnv C Q Nb M ε ps lim d hn source plan b hb k mem live)
    (t : SlSt) (r' : Set ℤ) (hr : t.r ⊆ r') (tμ : t.μ = mem) (tr : t.r = live)
    (i1 : t.ρ 1 = k.r₃) (i2 : t.ρ 2 = k.fr₃) (i3 : t.ρ 3 = k.o.r₀) (i4 : t.ρ 4 = k.ng)
    (i5 : t.ρ 5 = k.gdT) (i6 : t.ρ 6 = k.rOff) (i9 : t.ρ 9 = h2QSites x hp)
    (i15 : t.ρ 15 = 2^(h2QSites x hp)) {REST : Stmt} {T5 : ℕ} {Qf : State → Set ℤ → Prop}
    (hrest : ∀ (t3 : SlSt) (r3 : Set ℤ), KDPre k t3 mem live → t3.r ⊆ r3 →
      IEnds lim P d REST t3.σ r3 T5 Qf) :
    IEnds lim P d (((.call A.oglob [v 3, v 2] 10 ;; .set 10 (Light.k 0)) ;; smStmt h2q3nkdPB) ;; REST)
      t.σ r' (cg*h2q3nkdOgW k+208+T5) Qf := by
  have hspc := E.sp
  unfold h2Q3NKeyCells at hspc
  obtain ⟨hn0, hFS, hL, hNC, hsum, hK⟩ := h2q3nkr_facts k E.hrec
  obtain ⟨hF0, hcap, hT0, -, hLn⟩ := h2q3nsm_base_facts k.o E.hrec.1
  have hRo := E.hrec.1
  have hfrk : k.o.fr₀ ≤ k.fr₃ := by
    obtain ⟨-, h2, -, -, h5, -⟩ := E.hrec; omega
  have hEnv : H2Q3NEnv C Q Nb M ε ps lim k.o mem r' :=
    ⟨hn, source, plan, b, hb, h2q3ngk_rec_frame k.o hRo (fun _ _ => rfl) (tr ▸ hr)⟩
  have hv : (([v 3, v 2].map (slEv t.ρ)).map (fun z : ℕ => (z : ℤ))) =
      [(k.o.r₀ : ℤ),(k.fr₃ : ℤ)] := by simp [slEv, i3, i2]
  have hog := Hog lim (d+1) k.o mem r' k.fr₃ hEnv E.std (by have := E.dep; omega) hfrk (by omega)
  have hcall := h2q3nkr_call_zero (d := d) hB A.oglob [v 3, v 2] 10 t r' (by simp [slRok])
    (by have := E.dep; omega) (T' := cg*h2q3nkdOgW k) (R := _) (by rw [hv, tμ]; exact hog)
  refine h2q3nku_seq (T1 := (cg*h2q3nkdOgW k+8)+200) (T2 := T5)
    (Q1 := fun σ' r3 => ∃ t3 : SlSt, KDPre k t3 mem live ∧ σ' = t3.σ ∧ t3.r ⊆ r3) ?_
    (fun σ' r3 ⟨t3, h, hσ, hr3⟩ => hσ ▸ hrest t3 r3 h hr3)
  refine h2q3nku_seq (T1 := cg*h2q3nkdOgW k+8) (T2 := 200) (hcall.mono (by simp [Expr.cost]; omega)
    (fun _ _ h => h)) ?_
  rintro σ' r2 ⟨ret, μ', ⟨hso, hsub, hglob⟩, rfl⟩
  set t2 : SlSt := ⟨Function.update t.ρ 10 0, μ', r2⟩ with ht2
  have hg := hglob
  obtain ⟨L', nmax', unitTab, nTab, cat, polTab, hSeg, hgIn, hfam, -⟩ := hg
  have hLL : L' = k.o.L := ((hfam ⟨0, hT0⟩).1).symm.trans (hL ⟨0, hT0⟩)
  have sl : ∀ i < 10, ((k.fr₃+i : ℕ) : ℤ) ∈ r2 := fun i hi => by
    have := hgIn.2.2 i (by positivity) (by exact_mod_cast hi); push_cast; exact this
  have e1 : t2.ρ 2 = k.fr₃ := by simp [ht2, Function.update_apply, i2]
  have e4 : t2.ρ 4 = k.ng := by simp [ht2, Function.update_apply, i4]
  have e9 : t2.ρ 9 = h2QSites x hp := by simp [ht2, Function.update_apply, i9]
  have e15 : t2.ρ 15 = 2^(h2QSites x hp) := by simp [ht2, Function.update_apply, i15]
  have a1 : μ' k.fr₃ = k.o.T := by simpa using h2q3m1_seg_get hSeg 0 (by simp)
  have a2 : μ' (k.fr₃+1) = k.o.F := by simpa using h2q3m1_seg_get hSeg 1 (by simp)
  have a3 : μ' (k.fr₃+2) = k.o.L := by rw [← hLL]; simpa using h2q3m1_seg_get hSeg 2 (by simp)
  have hWs : h2Q3NKWs k.o = k.o.F*(k.o.L+1)+(3*(k.o.L+1)+11)+(h2QSites x hp+k.o.L+8)+
      k.o.F*(2*2^(h2QSites x hp)+4)+16 := by
    unfold h2Q3NKWs h2Q3SCtxW; omega
  have hend : k.fr₃+k.o.T*k.o.F+10+k.ng*5+k.o.F*(k.o.L+1)+(3*(k.o.L+1)+11)+
      (h2QSites x hp+k.o.L+8)+k.o.F*(2*2^(h2QSites x hp)+4)+16 ≤ B := by omega
  have hok := h2q3nkd_pb_ok (lim := lim) (P := P) (d := d) (B := B) t2 k.fr₃ k.o.T k.o.F k.o.L
    (h2QSites x hp) k.ng (2^(h2QSites x hp)) e1 e4 e9 e15 ⟨a1, sl 0 (by norm_num), by omega⟩
    ⟨a2, sl 1 (by norm_num), by omega⟩ ⟨a3, sl 2 (by norm_num), by omega⟩ hBsp hB5
    ((h2q3nkd_pow_le _).trans hPw) hend
  obtain ⟨q11, q12, q13, q14, q17, q25, q18, q24, qo, qm, qr⟩ := h2q3nkd_pb_run t2 k.fr₃ k.o.T
    k.o.F k.o.L (h2QSites x hp) k.ng (2^(h2QSites x hp)) e1 e4 e9 e15 a1 a2 a3
  refine (smIEnds h2q3nkuE0 hB h2q3nkdPB t2 r2 le_rfl hok).mono ?_ ?_
  · simp [smCost, Sm.cost, h2q3nkdPB, Expr.cost]
  · rintro σ3 r3 ⟨rfl, hr3⟩
    have hq : ∀ y, (y < 11 ∨ y = 15 ∨ y = 16 ∨ 26 ≤ y) →
        (smRun h2q3nkuE0 h2q3nkdPB t2).ρ y = t2.ρ y := fun y hy =>
      qo y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega)
    have hΩ : ∀ y, t2.ρ y = if y = 10 then 0 else t.ρ y := fun y => by
      simp [ht2, Function.update_apply]
    refine ⟨_, ⟨(hq 1 (by omega)).trans (by simp [hΩ, i1]), (hq 2 (by omega)).trans e1,
      (hq 3 (by omega)).trans (by simp [hΩ, i3]), (hq 4 (by omega)).trans e4,
      (hq 5 (by omega)).trans (by simp [hΩ, i5]), (hq 6 (by omega)).trans (by simp [hΩ, i6]),
      by rw [q17]; unfold h2q3nkdGrp; omega, by rw [q18]; unfold h2q3nkdWs h2q3nkdGrp; omega,
      by rw [q24]; unfold h2q3nkdKp0 h2q3nkdWs h2q3nkdGrp; omega, q25, fun z hz => ?_, ?_, ?_⟩,
      rfl, hr3⟩
    · rw [qm]
      exact hso z (Or.inl hz)
    · rw [qr]
      exact (tr ▸ hr).trans hsub
    · rw [qm, qr]
      exact hglob

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKD12` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K3 `driver` (h2q3nkd_): clearing the table of records
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {P : Program} {d B : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {k : H2Q3NGObj C x hp}
  {mem : ℕ → ℤ} {live : Set ℤ}

set_option maxHeartbeats 4000000 in
theorem h2q3nkd_sb (hB : (B : ℤ) ≤ lim.word) (hBsp : lim.space ≤ B) {A : H2Q3NKAddr}
    (hinit : P[A.driver+1]? = some h2q3m3Init)
    (E : KDEnv C Q Nb M ε ps lim d hn source plan b hb k mem live)
    (t3 : SlSt) (r3 : Set ℤ) (hP : KDPre k t3 mem live) (hr : t3.r ⊆ r3)
    {REST : Stmt} {T5 : ℕ} {Qf : State → Set ℤ → Prop}
    (hrest : ∀ (t4 : SlSt) (r4 : Set ℤ), KDSt k t4 mem live → t4.r ⊆ r4 →
      IEnds lim P d REST t4.σ r4 T5 Qf) :
    IEnds lim P d (.call (A.driver+1) [v 17, v 25, Light.k 0] 27 ;; REST) t3.σ r3
      (13*(k.ng*5)+16+T5) Qf := by
  have hspc := E.sp
  unfold h2Q3NKeyCells at hspc
  have hP0 : h2q3nkdGrp k = k.fr₃+(10+k.o.T*k.o.F) := rfl
  have hW0 : h2q3nkdWs k = h2q3nkdGrp k+5*k.ng := rfl
  have hv : (([v 17, v 25, Light.k 0].map (slEv t3.ρ)).map (fun z : ℕ => (z : ℤ))) =
      [(h2q3nkdGrp k : ℤ),((k.ng*5 : ℕ) : ℤ),((0 : ℕ) : ℤ)] := by
    simp [slEv, hP.r17, hP.r25]
  have hini := h2q3m3Init_imeets (d := d+1) h2q3nkuE0 hB hinit (h2q3nkdGrp k) (k.ng*5) 0 t3.μ r3
    (by omega) hBsp (by omega) (by
      have h1 := E.std.space_le
      exact le_trans (by exact_mod_cast (show k.ng*5 ≤ B by omega)) hB)
  have hcall := h2q3nkr_call_nat (d := d) hB (A.driver+1) [v 17, v 25, Light.k 0] 27 t3 r3
    (by simp [slRok]) (by have := E.dep; omega) (T' := 13*(k.ng*5)+6) (R := _)
    (by rw [hv]; exact hini) (by rintro ret μ' r' ⟨rfl, -⟩; positivity)
  refine h2q3nku_seq (T1 := 13*(k.ng*5)+16) (T2 := T5) (hcall.mono (by simp [Expr.cost]; omega) fun _ _ h => h) ?_
  rintro σ' r4 ⟨ret, μ', ⟨hret, hμ, hrr, hcells⟩, rfl⟩
  have hρ : ∀ y, y ≠ 27 → (⟨Function.update t3.ρ 27 ret.toNat, μ', r4⟩ : SlSt).ρ y = t3.ρ y :=
    fun y hy => by simp [Function.update_apply, hy]
  refine hrest _ r4 ⟨⟨by rw [hρ 1 (by omega)]; exact hP.r1, by rw [hρ 2 (by omega)]; exact hP.r2,
    by rw [hρ 3 (by omega)]; exact hP.r3, by rw [hρ 4 (by omega)]; exact hP.r4,
    by rw [hρ 5 (by omega)]; exact hP.r5, by rw [hρ 6 (by omega)]; exact hP.r6,
    by rw [hρ 17 (by omega)]; exact hP.r17, by rw [hρ 18 (by omega)]; exact hP.r18,
    by rw [hρ 24 (by omega)]; exact hP.r24, by rw [hρ 25 (by omega)]; exact hP.r25,
    fun z hz => ?_, hP.sub.trans (hr.trans hrr),
    h2q3s7c_globAt_frame C hP.glob (fun z hz => ?_) (hr.trans hrr) le_rfl⟩, ?_⟩ (Set.Subset.refl _)
  · show μ' z = mem z
    rw [hμ]
    simp only [m3initMem]
    rw [if_neg (by omega)]
    exact hP.below z hz
  · show μ' z = t3.μ z
    rw [hμ]
    simp only [m3initMem]
    rw [if_neg (by omega)]
  · intro i hi0 hi
    exact hcells (by simp only [m3cells, Set.mem_setOf_eq]; push_cast at hi ⊢; constructor <;> omega)

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKD13` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K3 `driver` (h2q3nkd_): the stage record
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem h2q3nkd_pz_ok (s : SlSt) (kpe r0 ng gdT rOff grp : ℕ)
    (h24 : s.ρ 24 = kpe) (h3 : s.ρ 3 = r0) (h4 : s.ρ 4 = ng) (h5 : s.ρ 5 = gdT)
    (h6 : s.ρ 6 = rOff) (h17 : s.ρ 17 = grp) (hsp : kpe+6 ≤ lim.space) (hB : lim.space ≤ B)
    (hB5 : 6 ≤ B) (hv : max (max (max r0 ng) (max gdT rOff)) grp ≤ lim.space) :
    smOk h2q3nkuE0 lim P d B h2q3nkdPZ s := by
  simp only [h2q3nkdPZ, smOk, Sm.ok, Sm.step_st_nku, Sm.step_set', slRok, slEv, h24, h3, h4, h5,
    h6, h17, Function.update_apply, Nat.reduceEqDiff, reduceIte, and_true, add_zero]
  and_intros <;> first | trivial | omega

theorem h2q3nkd_pz_run (s : SlSt) (kpe r0 ng gdT rOff grp : ℕ)
    (h24 : s.ρ 24 = kpe) (h3 : s.ρ 3 = r0) (h4 : s.ρ 4 = ng) (h5 : s.ρ 5 = gdT)
    (h6 : s.ρ 6 = rOff) (h17 : s.ρ 17 = grp) :
    let t := smRun h2q3nkuE0 h2q3nkdPZ s
    t.ρ 0 = kpe ∧ (∀ y, (y < kpe ∨ kpe+6 ≤ y) → t.μ y = s.μ y) ∧ t.μ kpe = ((kpe+6 : ℕ) : ℤ) ∧
      t.μ (kpe+1) = r0 ∧ t.μ (kpe+2) = ng ∧ t.μ (kpe+3) = gdT ∧ t.μ (kpe+4) = rOff ∧
      t.μ (kpe+5) = grp ∧ (∀ i < 6, ((kpe+i : ℕ) : ℤ) ∈ t.r) ∧ s.r ⊆ t.r := by
  simp only [h2q3nkdPZ, smRun, Sm.step_st_nku, Sm.step_set', slEv, h24, h3, h4, h5, h6, h17,
    Function.update_apply, Nat.reduceEqDiff, reduceIte, and_true, add_zero]
  refine ⟨by simp, fun y hy => ?_, by simp, by simp, by simp, by simp, by simp, by simp,
    fun i hi => ?_, fun z hz => by simp [hz]⟩
  · split_ifs <;> first | omega | rfl
  · simp only [Set.mem_insert_iff]
    interval_cases i <;> simp

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKD14` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K3 `driver` (h2q3nkd_): the loop, the record and the stage predicate
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The result of the driver. -/
def KDPost (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)
    (lim : Limits) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (k : H2Q3NGObj C x hp)
    (mem : ℕ → ℤ) (σ' : State) (r' : Set ℤ) : Prop :=
  ∃ rc : ℕ, σ'.loc 0 = rc ∧ k.fr₃ ≤ rc ∧ rc+6 ≤ k.fr₃+h2Q3NKeyCells k ∧
    σ'.mem rc = ((rc+6 : ℕ) : ℤ) ∧ (rc : ℤ) ∈ r' ∧ (∀ z < k.fr₃, σ'.mem z = mem z) ∧
    H2Q3NKeys C Q Nb M ε ps lim x hp hn source plan b hb σ'.mem r' rc (rc+6)

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {P : Program} {d B : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {k : H2Q3NGObj C x hp}
  {mem : ℕ → ℤ} {live : Set ℤ}

/-- The records of the final state give `H2Q3NRecAt`. -/
theorem h2q3nkd_recat (E : KDEnv C Q Nb M ε ps lim d hn source plan b hb k mem live)
    {μ : ℕ → ℤ} {r : Set ℤ} {kpe : ℕ}
    (hkpe : kpe = h2q3nkdKp k (h2q3nkdKp0 k) k.ng)
    (hgrp : oracleLightDenseSpan r (h2q3nkdGrp k) (5*k.ng))
    (hrecs : ∀ s : Fin k.ng, KDRec k μ r (h2q3nkdGrp k) (h2q3nkdKp k (h2q3nkdKp0 k) s.val) s) :
    H2Q3NRecAt k.o k.gd μ r (h2q3nkdGrp k) kpe := by
  have hW0 : h2q3nkdWs k = h2q3nkdGrp k+5*k.ng := rfl
  have hK0 : h2q3nkdKp0 k = h2q3nkdWs k+h2Q3NKWs k.o := rfl
  have hKmono := h2q3nkdKp_mono k (h2q3nkdKp0 k) (Nat.zero_le k.ng)
  have hKz : h2q3nkdKp k (h2q3nkdKp0 k) 0 = h2q3nkdKp0 k := by simp [h2q3nkdKp]
  refine ⟨⟨Nat.zero_le _, by omega, hgrp⟩, fun s => ?_⟩
  obtain ⟨tt, τ, cc, p, ω, kl, hdesc, h1, h2, hnd, h3, hlen, hl2, hiff, hdense⟩ := hrecs s
  have hKle : h2q3nkdKp k (h2q3nkdKp0 k) s.val+h2q3nkdSz k s ≤ kpe := by
    rw [hkpe, h2q3nkdKp_ng]
    exact h2q3nkdKp_le k (h2q3nkdKp0 k) s
  have hsz : h2q3nkdSz k s = (2+2*k.o.F)+h2Q3NKCnt k.o (k.gd s)*(2*k.o.F) := rfl
  refine ⟨tt, τ, cc, p, ω, kl.length, h2q3nkdKp k (h2q3nkdKp0 k) s.val,
    h2q3nkdKp k (h2q3nkdKp0 k) s.val+(2+2*k.o.F), kl, hdesc, h1, h2,
    ⟨Nat.zero_le _, by omega, h2q3nkd_dense_sub hdense le_rfl (by omega)⟩, rfl, hnd, h3,
    ⟨Nat.zero_le _, by rw [hlen]; omega, h2q3nkd_dense_sub hdense (by omega) (by rw [hlen]; omega)⟩,
    hiff⟩

set_option maxHeartbeats 8000000 in
theorem h2q3nkd_sc (hB : (B : ℤ) ≤ lim.word) (hBsp : lim.space ≤ B) {c2 : ℕ} {A : H2Q3NKAddr}
    (Hk : H2Q3NKrecSpec C Q Nb M ε ps c2 A P)
    (E : KDEnv C Q Nb M ε ps lim d hn source plan b hb k mem live)
    (t0 : SlSt) (hS : KDSt k t0 mem live) (hng : (k.ng : ℤ) ≤ lim.word)
    (r0 : Set ℤ) (hr0 : t0.r ⊆ r0) :
    IEnds lim P d (Stmt.for 26 (v 4) (h2q3nkdRound A) ;; smStmt h2q3nkdPZ) t0.σ r0
      (((∑ j ∈ Finset.range k.ng, ((v 4).cost+h2q3nkdRB k c2 j+7))+(v 4).cost+5)+200)
      (KDPost C Q Nb M ε ps lim hn source plan b hb k mem) := by
  refine h2q3nku_seq (T2 := 200) (h2q3nkd_loop hB Hk E t0 hS hng r0 hr0) ?_
  rintro σ1 r1 ⟨t, hI, rfl, hr1⟩
  obtain ⟨i1, i2, i3, i4, i5, i6, i17, i18, i24, i26, hlow, hsub, hrecs⟩ := hI
  have hspc := E.sp
  unfold h2Q3NKeyCells at hspc
  obtain ⟨hRo, hfr0, hSeg3, hD3, hr35, hSInG, hgdS, hgdL, hgdO, hSInR, hrz, hsur, hsum⟩ := E.hrec
  have hr7 : k.o.r₀+7 ≤ k.o.fr₀ := hRo.2.2.1
  have hP0 : h2q3nkdGrp k = k.fr₃+(10+k.o.T*k.o.F) := rfl
  have hW0 : h2q3nkdWs k = h2q3nkdGrp k+5*k.ng := rfl
  have hK0 : h2q3nkdKp0 k = h2q3nkdWs k+h2Q3NKWs k.o := rfl
  have hKng := h2q3nkdKp_ng k (h2q3nkdKp0 k)
  have hKmono := h2q3nkdKp_mono k (h2q3nkdKp0 k) (Nat.zero_le k.ng)
  have hKz : h2q3nkdKp k (h2q3nkdKp0 k) 0 = h2q3nkdKp0 k := by simp [h2q3nkdKp]
  have hSS : ∑ s : Fin k.ng, h2q3nkdSz k s =
      ∑ s : Fin k.ng, ((2+2*k.o.F)+h2Q3NKCnt k.o (k.gd s)*(2*k.o.F)) := rfl
  have hsg := hSInG.2.1
  have hsr := hSInR.2.1
  have hkp6 : h2q3nkdKp k (h2q3nkdKp0 k) k.ng+6 ≤ lim.space := by omega
  have hv : max (max (max k.o.r₀ k.ng) (max k.gdT k.rOff)) (h2q3nkdGrp k) ≤ lim.space := by
    have e1 : k.o.r₀ ≤ lim.space := by omega
    have e2 : k.ng ≤ lim.space := by omega
    have e3 : k.gdT ≤ lim.space := by omega
    have e4 : k.rOff ≤ lim.space := by omega
    have e5 : h2q3nkdGrp k ≤ lim.space := by omega
    exact max_le (max_le (max_le e1 e2) (max_le e3 e4)) e5
  have hok := h2q3nkd_pz_ok (P := P) (d := d) t (h2q3nkdKp k (h2q3nkdKp0 k) k.ng) k.o.r₀ k.ng k.gdT k.rOff
    (h2q3nkdGrp k) i24 i3 i4 i5 i6 i17 hkp6 hBsp (by omega) hv
  obtain ⟨z0, zμ, z1, z2, z3, z4, z5, z6, zcells, zsub⟩ := h2q3nkd_pz_run t
    (h2q3nkdKp k (h2q3nkdKp0 k) k.ng) k.o.r₀ k.ng k.gdT k.rOff (h2q3nkdGrp k) i24 i3 i4 i5 i6 i17
  refine (smIEnds h2q3nkuE0 hB h2q3nkdPZ t r1 hr1 hok).mono ?_ ?_
  · simp [smCost, Sm.cost, h2q3nkdPZ, Expr.cost]
  rintro σ' r' ⟨rfl, hr'⟩
  set tf := smRun h2q3nkuE0 h2q3nkdPZ t with htf
  set kpe := h2q3nkdKp k (h2q3nkdKp0 k) k.ng with hkpe
  have hSame : ∀ z < k.fr₃, tf.μ z = mem z := fun z hz => by
    rw [zμ z (Or.inl (by omega)), hlow z (by omega), hS.below z hz]
  have hlive : live ⊆ r' := hS.sub.trans (hsub.trans (zsub.trans hr'))
  have hR' := h2q3nkd_grec_frame E.hrec hSame hlive
  have hrecs' : ∀ s : Fin k.ng, KDRec k tf.μ r' (h2q3nkdGrp k)
      (h2q3nkdKp k (h2q3nkdKp0 k) s.val) s := fun s => by
    refine (hrecs s s.isLt).frame k (hgdL s) (zsub.trans hr') fun y hy => ?_
    have hKl := h2q3nkdKp_le k (h2q3nkdKp0 k) s
    have hs1 : s.val < k.ng := s.isLt
    have hKs := h2q3nkdKp_mono k (h2q3nkdKp0 k) (show 0 ≤ s.val from Nat.zero_le _)
    apply zμ y
    rcases hy with hy | hy <;> [left; left] <;> omega
  have hgrp' : oracleLightDenseSpan r' (h2q3nkdGrp k) (5*k.ng) :=
    h2q3_dense_mono (hsub.trans (zsub.trans hr')) hS.grpIn
  have hrec := h2q3nkd_recat E (μ := tf.μ) (r := r') rfl hgrp' hrecs'
  obtain ⟨hRo', hfr0', hSeg3', hD3', hr35', hSInG', hgdS', hgdL', hgdO', hSInR', hrz', hsur',
    hsum'⟩ := hR'
  have hr3k : k.r₃ ≤ kpe := by omega
  refine ⟨kpe, by simp [SlSt.σ, z0], by omega, by unfold h2Q3NKeyCells; omega, z1, hr' (zcells 0 (by norm_num)), hSame,
    k.o, k.ng, k.gdT, k.rOff, h2q3nkdGrp k, k.gd, k.rl, k.rPtr, hRo', by omega, ?_, ?_, le_refl _,
    h2q3nkd_sin_mono hSInG' le_rfl hr3k, hgdS', hgdL', hgdO',
    h2q3nkd_sin_mono hSInR' le_rfl hr3k, fun z => ?_, hsur', hsum', hrec⟩
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    interval_cases i <;> simp [SlSt.σ, z1, z2, z3, z4, z5, z6]
  · intro i h0 hi
    lift i to ℕ using h0
    have := hr' (zcells i (by exact_mod_cast hi))
    simpa using this
  · obtain ⟨y1, y2, y3, y4, y5⟩ := hrz' z
    exact ⟨y1, y2, h2q3nkd_sin_mono y3 le_rfl hr3k, y4, y5⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKD15` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K3 `driver` (h2q3nkd_): the cost sum
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (k : H2Q3NGObj C x hp)

/-- The per-record work of the keys stage. -/
def h2q3nkdWk (s : Fin k.ng) : ℕ :=
  h2Q3NKRecW k.o+(h2Q3NKCnt k.o (k.gd s)+1)*(2*k.o.F+1)*(h2QSites x hp+1)*(k.o.L+2)

theorem h2q3nkd_sumRB (c2 cv : ℕ) :
    ∑ j ∈ Finset.range k.ng, (cv+h2q3nkdRB k c2 j+7) =
      k.ng*(cv+17)+c2*∑ s : Fin k.ng, h2q3nkdWk k s := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => cv+h2q3nkdRB k c2 j+7) k.ng]
  have : ∀ s : Fin k.ng, cv+h2q3nkdRB k c2 s.val+7 = (cv+17)+c2*h2q3nkdWk k s := fun s => by
    simp only [h2q3nkdRB, s.isLt, dite_true, h2q3nkdWk, Fin.eta]
    omega
  simp only [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, ← Finset.mul_sum]
  ring

theorem h2q3nkd_recw_pos {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3NObj C x hp) : 1 ≤ h2Q3NKRecW o := by
  unfold h2Q3NKRecW
  have h1 : 1 ≤ (o.F+1) := by omega
  have h2 : 1 ≤ (h2QSites x hp+o.L+2)^3 := Nat.one_le_pow _ _ (by omega)
  have : 1 ≤ (o.F+1)*((o.F+1)*(o.L+2)*(o.nmax+2)+(h2QSites x hp+o.L+2)^3) :=
    Nat.mul_pos h1 (by omega)
  omega

theorem h2q3nkd_wk_pos (s : Fin k.ng) : 1 ≤ h2q3nkdWk k s := by
  unfold h2q3nkdWk
  have := h2q3nkd_recw_pos k.o
  omega

theorem h2q3nkd_arith (cg c2 sites ng O X cv : ℕ) (hO : 1 ≤ O) (hs : sites ≤ O) (hng : ng ≤ X)
    (hcv : cv ≤ 10) :
    100+30*sites+(cg*O+208+(13*(ng*5)+16+(((ng*(cv+17)+c2*X)+cv+5)+200))) ≤
      (cg+c2+600)*(X+O+1) := by
  have e1 : cg*O ≤ cg*(X+O+1) := Nat.mul_le_mul_left _ (by omega)
  have e2 : c2*X ≤ c2*(X+O+1) := Nat.mul_le_mul_left _ (by omega)
  have e3 : 600*(X+O+1) = 600*X+600*O+600 := by ring
  have e4 : ng*(cv+17) ≤ ng*27 := Nat.mul_le_mul_left _ (by omega)
  have e5 : (cg+c2+600)*(X+O+1) = cg*(X+O+1)+c2*(X+O+1)+600*(X+O+1) := by ring
  omega

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKD16` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K3 `driver` (h2q3nkd_): the specification, the part and `_done`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

set_option maxHeartbeats 8000000 in
theorem h2q3nkd_spec (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (cg c2 : ℕ) (A : H2Q3NKAddr) (P : Program)
    (hP : P[A.driver]? = some (h2q3nkdBody A)) (hinit : P[A.driver+1]? = some h2q3m3Init)
    (Hog : H2Q3NOglobL C Q Nb M ε ps cg A.oglob P) (Hk : H2Q3NKrecSpec C Q Nb M ε ps c2 A P) :
    H2Q3NKDriverSpec C Q Nb M ε ps (cg+c2+600) A P := by
  intro lim d x _ hp hn source plan b hb mem live k hRec hS hd hroom hw2 hw4
  obtain ⟨hF0, hcap, hT0, -, hLn⟩ := h2q3nsm_base_facts k.o hRec.1
  have E : KDEnv C Q Nb M ε ps lim d hn source plan b hb k mem live :=
    ⟨hRec, hS, hd, hroom, hw2 hT0, hw4⟩
  refine ⟨h2q3nkdBody A, hP, ?_⟩
  obtain ⟨hB, hBsp, hB5, hPw⟩ := h2q3nkd_words E
  obtain ⟨dsc, m1, m2, m3, m4, m5, m6, m7⟩ := h2q3nkd_reads E
  have hspc := hroom
  unfold h2Q3NKeyCells at hspc
  have hng : (k.ng : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (show k.ng ≤ lim.word.toNat by omega)) hB
  have hpw : 2^(h2QSites x hp) ≤ lim.word.toNat :=
    (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hPw
  have h1 := h2q3nkd_s1 (lim := lim) (P := P) (d := d) hB hBsp hB5 b k.r₃ k.fr₃ k.o.r₀ k.ng k.gdT
    k.rOff k.o.rd dsc (h2QSites x hp) mem live hpw m1 m2 m3 m4 m5 m6 m7
  have hI : IEnds lim P d (h2q3nkdBody A) ⟨frame [(b : ℤ),(k.r₃ : ℤ),(k.fr₃ : ℤ)],mem⟩ live
      (100+30*h2QSites x hp+(cg*h2q3nkdOgW k+208+(13*(k.ng*5)+16+
        (((k.ng*(((v 4).cost)+17)+c2*∑ s : Fin k.ng, h2q3nkdWk k s)+(v 4).cost+5)+200))))
      (KDPost C Q Nb M ε ps lim hn source plan b hb k mem) := by
    unfold h2q3nkdBody
    rw [m3init_σ] at h1
    refine h2q3nku_seq h1 ?_
    rintro σ' r' ⟨t, rfl, hr, tμ, tr, i0, i1, i2, i3, i4, i5, i6, i9, i15, i16⟩
    refine h2q3nkd_sa (lim := lim) (P := P) (d := d) (B := lim.word.toNat) hB hBsp hB5 hPw Hog E t
      r' hr tμ tr i1 i2 i3 i4 i5 i6 i9 i15
      (T5 := 13*(k.ng*5)+16+(((k.ng*(((v 4).cost)+17)+c2*∑ s : Fin k.ng, h2q3nkdWk k s)+
        (v 4).cost+5)+200)) ?_
    intro t3 r3 hP3 hr3
    refine h2q3nkd_sb (lim := lim) (P := P) (d := d) (B := lim.word.toNat) hB hBsp hinit E t3 r3
      hP3 hr3 ?_
    intro t4 r4 hS4 hr4
    have := h2q3nkd_sc (lim := lim) (P := P) (d := d) (B := lim.word.toNat) hB hBsp Hk E t4 hS4
      hng r4 hr4
    rw [h2q3nkd_sumRB] at this
    exact this
  obtain ⟨σ', c, r', hex, hc, hq⟩ := hI
  obtain ⟨rc, l0, hf1, hf2, hm0, hlive, hbase, hkeys⟩ := hq
  refine ⟨σ', c, r', rc, ?_, hex, by simpa using l0, hf1, hf2, hm0, hlive, hbase, hkeys⟩
  refine hc.trans ?_
  have hX : k.ng ≤ ∑ s : Fin k.ng, h2q3nkdWk k s := by
    calc k.ng = ∑ s : Fin k.ng, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun s _ => h2q3nkd_wk_pos k s
  have hKW : h2Q3NKeyWork k = ∑ s : Fin k.ng, h2q3nkdWk k s + h2q3nkdOgW k := rfl
  have hO : h2QSites x hp ≤ h2q3nkdOgW k := by
    unfold h2q3nkdOgW
    have : 1*(h2QSites x hp) ≤ k.o.T*(h2QSites x hp+k.o.F+1) :=
      Nat.mul_le_mul hT0 (by omega)
    omega
  have := h2q3nkd_arith cg c2 (h2QSites x hp) k.ng (h2q3nkdOgW k) (∑ s : Fin k.ng, h2q3nkdWk k s)
    ((v 4).cost) (by unfold h2q3nkdOgW; omega) hO hX (by simp [Expr.cost])
  rw [hKW]
  exact this

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKD17` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K3 `driver` (h2q3nkd_): the part and `_done`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

def h2q3nkdPart (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (cg c2 : ℕ) : H2Q3NKPart 1 (fun A _ => A.driver)
    (fun A P => H2Q3NOglobL C Q Nb M ε ps cg A.oglob P ∧ H2Q3NKrecSpec C Q Nb M ε ps c2 A P)
    (H2Q3NKDriverSpec C Q Nb M ε ps (cg+c2+600)) where
  lib A := h2q3nkdLib A
  len := 2
  hlen _ := rfl
  ent := ![0]
  spec := by
    intro A P base hown hinst hneed
    have hA : A.driver = base := by simpa using hown 0
    have hP : P[A.driver]? = some (h2q3nkdBody A) := by
      rw [hA]; simpa [h2q3nkdLib] using hinst 0 (by simp [h2q3nkdLib])
    have hi : P[A.driver+1]? = some h2q3m3Init := by
      rw [hA]; simpa [h2q3nkdLib] using hinst 1 (by simp [h2q3nkdLib])
    exact h2q3nkd_spec C Q Nb M ε ps cg c2 A P hP hi hneed.1 hneed.2

/-- (K3, M) -/
theorem h2q3nkey_k3_driver_done : type_of% @h2q3nkey_k3_driver :=
  fun C Q Nb M ε ps cg c2 => ⟨cg+c2+600, ⟨h2q3nkdPart C Q Nb M ε ps cg c2⟩⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2q3nkey_k3_driver_done

end

/-! ### merged from `FrontierH2_Q3_OwnersLibK2` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners library `prod` (h2q3nlk_): the list math of the product rows

Status: list math only (proved, builds). The `prod` program and its IEnds proof (h2q3nlib_prod) are NOT
written. Plan: zero-check and product loops, a header loop, then one flattened column-major
Sm loop (columns descending so `inner` grows by multiplication; digit counters a, b, kk).

`h2Q3NProd hdr ls` is `hdr`-prefixed rows; row `k` of `ls` (all rows) is
`h2q3nlkRow ls k`, whose cell `f·iw+w` is word `w` of item `(k / Rs(ls.drop (f+1))) % len` of unit `f`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

noncomputable section

/-- The number of rows. -/
def h2q3nlkRs (ls : List (List (List ℤ))) : ℕ := (ls.map List.length).prod

/-- Row `k` without the header. -/
def h2q3nlkRow : List (List (List ℤ)) → ℕ → List ℤ
  | [], _ => []
  | l :: ls, k => l.getD (k / h2q3nlkRs ls) [] ++ h2q3nlkRow ls (k % h2q3nlkRs ls)

theorem h2q3nlk_rs_cons (l : List (List ℤ)) (ls : List (List (List ℤ))) :
    h2q3nlkRs (l :: ls) = l.length * h2q3nlkRs ls := by simp [h2q3nlkRs]

theorem h2q3nlk_prod_hdr (hdr : List ℤ) : ∀ ls : List (List (List ℤ)),
    h2Q3NProd hdr ls = (h2Q3NProd [] ls).map (hdr ++ ·)
  | [] => by simp [h2Q3NProd]
  | l :: ls => by
      simp only [h2Q3NProd, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def,
        List.nil_append]
      refine List.flatMap_congr fun it _ => ?_
      refine List.map_congr_left fun rest _ => ?_
      simp

theorem h2q3nlk_flatMap_len {α β : Type} (l : List α) (g : α → List β) (n : ℕ)
    (h : ∀ a, (g a).length = n) : (l.flatMap g).length = l.length * n := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, h, ih, Nat.succ_mul]; omega

theorem h2q3nlk_flatMap_get {α β : Type} (g : α → List β) (n : ℕ) (hn : 0 < n)
    (h : ∀ a, (g a).length = n) : ∀ (l : List α) (k : ℕ) (hk : k / n < l.length),
    (l.flatMap g)[k]? = (g l[k / n])[k % n]? := by
  intro l
  induction l with
  | nil => intro k hk; simp at hk
  | cons a l ih =>
    intro k hk
    by_cases hkn : k < n
    · have : k / n = 0 := Nat.div_eq_of_lt hkn
      simp only [List.flatMap_cons, this, List.getElem_cons_zero, Nat.mod_eq_of_lt hkn]
      rw [List.getElem?_append_left (by rw [h]; exact hkn)]
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + n := ⟨k - n, by omega⟩
      have h1 : (m + n) / n = m / n + 1 := Nat.add_div_right _ hn
      have h2 : (m + n) % n = m % n := Nat.add_mod_right _ _
      simp only [List.flatMap_cons]
      rw [List.getElem?_append_right (by rw [h]; omega), h, Nat.add_sub_cancel]
      have hk' : m / n < l.length := by simp only [h1, List.length_cons] at hk; omega
      rw [ih m hk']
      simp [h1, h2]

theorem h2q3nlk_prod_len : ∀ ls : List (List (List ℤ)), (h2Q3NProd [] ls).length = h2q3nlkRs ls
  | [] => by simp [h2Q3NProd, h2q3nlkRs]
  | l :: ls => by
      simp only [h2Q3NProd, List.nil_append]
      rw [h2q3nlk_flatMap_len _ _ (h2q3nlkRs ls) (fun a => by
        simp [h2q3nlk_prod_len ls]), h2q3nlk_rs_cons]

theorem h2q3nlk_prod_get : ∀ (ls : List (List (List ℤ))) (k : ℕ), k < h2q3nlkRs ls →
    (h2Q3NProd [] ls)[k]? = some (h2q3nlkRow ls k)
  | [], k, hk => by
      simp [h2q3nlkRs] at hk
      subst hk; simp [h2Q3NProd, h2q3nlkRow]
  | l :: ls, k, hk => by
      rw [h2q3nlk_rs_cons] at hk
      have hn : 0 < h2q3nlkRs ls := by
        rcases Nat.eq_zero_or_pos (h2q3nlkRs ls) with h | h
        · rw [h] at hk; simp at hk
        · exact h
      have hd : k / h2q3nlkRs ls < l.length := (Nat.div_lt_iff_lt_mul hn).2 (by linarith)
      simp only [h2Q3NProd, List.nil_append]
      rw [h2q3nlk_flatMap_get _ (h2q3nlkRs ls) hn (fun a => by simp [h2q3nlk_prod_len ls]) l k hd]
      simp only [List.getElem?_map]
      rw [h2q3nlk_prod_get ls (k % h2q3nlkRs ls) (Nat.mod_lt _ hn)]
      simp [h2q3nlkRow, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hd]

theorem h2q3nlk_rs_split (ls : List (List (List ℤ))) (j : ℕ) (hj : j < ls.length) :
    ∃ q, h2q3nlkRs ls = h2q3nlkRs (ls.drop (j+1)) * q ∧ ls[j].length ∣ q := by
  refine ⟨h2q3nlkRs (ls.take j) * ls[j].length, ?_, Dvd.intro_left _ rfl⟩
  have h1 : ls = ls.take j ++ ls[j] :: ls.drop (j+1) := by
    rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
  conv_lhs => rw [h1]
  simp only [h2q3nlkRs, List.map_append, List.prod_append, List.map_cons, List.prod_cons]
  ring

theorem h2q3nlk_row_len (iw : ℕ) : ∀ (ls : List (List (List ℤ))) (k : ℕ),
    (∀ l ∈ ls, ∀ it ∈ l, it.length = iw) → (∀ l ∈ ls, 0 < l.length) → k < h2q3nlkRs ls →
    (h2q3nlkRow ls k).length = ls.length * iw
  | [], k, _, _, _ => by simp [h2q3nlkRow]
  | l :: ls, k, hw, hp, hk => by
      rw [h2q3nlk_rs_cons] at hk
      have hn : 0 < h2q3nlkRs ls := by
        rcases Nat.eq_zero_or_pos (h2q3nlkRs ls) with h | h
        · rw [h] at hk; simp at hk
        · exact h
      have hd : k / h2q3nlkRs ls < l.length := (Nat.div_lt_iff_lt_mul hn).2 (by linarith)
      have hl : (l.getD (k / h2q3nlkRs ls) []).length = iw := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hd]
        exact hw l (by simp) _ (List.getElem_mem hd)
      simp only [h2q3nlkRow, List.length_append, hl, List.length_cons]
      rw [h2q3nlk_row_len iw ls _ (fun l' h => hw l' (by simp [h])) (fun l' h => hp l' (by simp [h]))
        (Nat.mod_lt _ hn)]
      ring

theorem h2q3nlk_row_cell (iw : ℕ) : ∀ (ls : List (List (List ℤ))) (k f w : ℕ),
    (∀ l ∈ ls, ∀ it ∈ l, it.length = iw) → (∀ l ∈ ls, 0 < l.length) → k < h2q3nlkRs ls →
    ∀ hf : f < ls.length, w < iw →
    (h2q3nlkRow ls k)[f*iw+w]? =
      (ls[f].getD ((k / h2q3nlkRs (ls.drop (f+1))) % ls[f].length) [])[w]?
  | [], k, f, w, _, _, _, hf, _ => by simp at hf
  | l :: ls, k, f, w, hw, hp, hk, hf, hwi => by
      rw [h2q3nlk_rs_cons] at hk
      have hn : 0 < h2q3nlkRs ls := by
        rcases Nat.eq_zero_or_pos (h2q3nlkRs ls) with h | h
        · rw [h] at hk; simp at hk
        · exact h
      have hd : k / h2q3nlkRs ls < l.length := (Nat.div_lt_iff_lt_mul hn).2 (by linarith)
      have hl : (l.getD (k / h2q3nlkRs ls) []).length = iw := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hd]
        exact hw l (by simp) _ (List.getElem_mem hd)
      cases f with
      | zero =>
        simp only [h2q3nlkRow, Nat.zero_mul, Nat.zero_add]
        rw [List.getElem?_append_left (by omega)]
        simp [Nat.mod_eq_of_lt hd]
      | succ j =>
        have hj : j < ls.length := by simpa using hf
        simp only [h2q3nlkRow]
        rw [show (j+1)*iw+w = (l.getD (k / h2q3nlkRs ls) []).length + (j*iw+w) by rw [hl]; ring,
          List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
        rw [h2q3nlk_row_cell iw ls (k % h2q3nlkRs ls) j w (fun l' h => hw l' (by simp [h]))
          (fun l' h => hp l' (by simp [h])) (Nat.mod_lt _ hn) hj hwi]
        obtain ⟨q, hq, hdv⟩ := h2q3nlk_rs_split ls j hj
        have hm : 0 < h2q3nlkRs (ls.drop (j+1)) := by
          rcases Nat.eq_zero_or_pos (h2q3nlkRs (ls.drop (j+1))) with h | h
          · rw [h] at hq; omega
          · exact h
        simp only [List.getElem_cons_succ, List.drop_succ_cons]
        rw [hq, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hdv]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersSel` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, b2' `owners` / `select`: the kit, the stage and the composition (proved)

* `h2q3nsel_kit`: the parts of `FrontierH2_Q3_OwnersSelParts` with their constants;
* `H2Q3NSKit.driver_spec`: the linked library meets the driver specification;
* `h2q3nselStage`: the stage `H2Q3NKeys → H2Q3NSel` from the kit, the regular-set cost and the
  every-input caps;
* `frontierH2Q3N_select_done : type_of% @frontierH2Q3N_select`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-- All select parts with their constants. -/
structure H2Q3NSKit (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) where
  c3b : ℕ
  c7a : ℕ
  c0 : ℕ
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
  c4 : ℕ
  c5 : ℕ
  c6 : ℕ
  X3b : H2Q3NSPart 1 (fun A _ => A.consts) (fun _ _ => True) (fun A P => H2Q3SConstSpec c3b A.toS P)
  X7a : H2Q3NSPart 2 (fun A => ![A.valid, A.ctx]) (fun A P => H2Q3SConstSpec c3b A.toS P)
    (fun A P => H2Q3SClassSpec C c7a A.toS P)
  X0 : H2Q3NSPart 1 (fun A _ => A.sort) (fun _ _ => True) (fun A P => H2Q3NSortSpec c0 A.sort P)
  X1 : H2Q3NSPart 1 (fun A _ => A.sglob) (fun _ _ => True) (H2Q3NSglobSpec C Q Nb M ε ps c1)
  X2 : H2Q3NSPart 1 (fun A _ => A.cdig) (fun _ _ => True) (H2Q3NCdigSpec C c2)
  X3 : H2Q3NSPart 1 (fun A _ => A.qunit) (fun _ _ => True) (H2Q3NQunitSpec C Q Nb M ε ps c3)
  X4 : H2Q3NSPart 1 (fun A _ => A.utest) (fun _ _ => True) (H2Q3NUtestSpec c4)
  X5 : H2Q3NSPart 1 (fun A _ => A.row)
    (fun A P => H2Q3SClassSpec C c7a A.toS P ∧ H2Q3NCdigSpec C c2 A P ∧
      H2Q3NQunitSpec C Q Nb M ε ps c3 A P ∧ H2Q3NUtestSpec c4 A P)
    (H2Q3NRowSpec C Q Nb M ε ps c5)
  X6 : H2Q3NSPart 1 (fun A _ => A.driver)
    (fun A P => H2Q3NSortSpec c0 A.sort P ∧ H2Q3NSglobSpec C Q Nb M ε ps c1 A P ∧
      H2Q3NRowSpec C Q Nb M ε ps c5 A P)
    (H2Q3NSDriverSpec C Q Nb M ε ps c6)

/-- (proved) The kit from the parts. -/
theorem h2q3nsel_kit (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) : Nonempty (H2Q3NSKit C Q Nb M ε ps) := by
  obtain ⟨c3b, ⟨X3b⟩⟩ := h2Q3S_p3b_consts
  obtain ⟨c7a, ⟨X7a⟩⟩ := h2Q3S_p7a_class C c3b
  obtain ⟨c0, ⟨X0⟩⟩ := h2q3nlib_sort
  obtain ⟨c1, ⟨X1⟩⟩ := h2q3nsel_s1_sglob C Q Nb M ε ps
  obtain ⟨c2, ⟨X2⟩⟩ := h2q3nsel_s2_cdig C
  obtain ⟨c3, ⟨X3⟩⟩ := h2q3nsel_s3_qunit C Q Nb M ε ps
  obtain ⟨c4, ⟨X4⟩⟩ := h2q3nsel_s4_utest
  obtain ⟨c5, ⟨X5⟩⟩ := h2q3nsel_s5_row C Q Nb M ε ps c7a c2 c3 c4
  obtain ⟨c6, ⟨X6⟩⟩ := h2q3nsel_s6_driver C Q Nb M ε ps c0 c1 c5
  exact ⟨⟨c3b,c7a,c0,c1,c2,c3,c4,c5,c6,X3b.toNS,X7a.toNS,X0.toNS (fun A => A.sort),X1,X2,X3,X4,
    X5,X6⟩⟩

namespace H2Q3NSKit

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  (K : H2Q3NSKit C Q Nb M ε ps)

/-- Slot offsets of the nine libraries. -/
def o2 : ℕ := K.X3b.len
def o3 : ℕ := K.o2+K.X7a.len
def o4 : ℕ := K.o3+K.X0.len
def o5 : ℕ := K.o4+K.X1.len
def o6 : ℕ := K.o5+K.X2.len
def o7 : ℕ := K.o6+K.X3.len
def o8 : ℕ := K.o7+K.X4.len
def o9 : ℕ := K.o8+K.X5.len

/-- The address record of the library at `base`. -/
def addr (base : ℕ) : H2Q3NSAddr where
  consts := base+K.X3b.ent 0
  valid := base+K.o2+K.X7a.ent 0
  ctx := base+K.o2+K.X7a.ent 1
  sort := base+K.o3+K.X0.ent 0
  sglob := base+K.o4+K.X1.ent 0
  cdig := base+K.o5+K.X2.ent 0
  qunit := base+K.o6+K.X3.ent 0
  utest := base+K.o7+K.X4.ent 0
  row := base+K.o8+K.X5.ent 0
  driver := base+K.o9+K.X6.ent 0

/-- The linked library at `base`. -/
def lib (base : ℕ) : Program :=
  K.X3b.lib (K.addr base) ++ (K.X7a.lib (K.addr base) ++ (K.X0.lib (K.addr base) ++
    (K.X1.lib (K.addr base) ++ (K.X2.lib (K.addr base) ++ (K.X3.lib (K.addr base) ++
    (K.X4.lib (K.addr base) ++ (K.X5.lib (K.addr base) ++ K.X6.lib (K.addr base))))))))

/-- (proved) The linked library meets the driver specification. -/
theorem driver_spec {P : Program} {base : ℕ} (h : Installed P base (K.lib base)) :
    H2Q3NSDriverSpec C Q Nb M ε ps K.c6 (K.addr base) P := by
  set A := K.addr base with hA
  unfold lib at h
  obtain ⟨h3b, h⟩ := h2Q3S_installed_append h
  obtain ⟨h7a, h⟩ := h2Q3S_installed_append h
  obtain ⟨h0, h⟩ := h2Q3S_installed_append h
  obtain ⟨h1, h⟩ := h2Q3S_installed_append h
  obtain ⟨h2, h⟩ := h2Q3S_installed_append h
  obtain ⟨h3, h⟩ := h2Q3S_installed_append h
  obtain ⟨h4, h⟩ := h2Q3S_installed_append h
  obtain ⟨h5, h6⟩ := h2Q3S_installed_append h
  simp only [K.X3b.hlen, K.X7a.hlen, K.X0.hlen, K.X1.hlen, K.X2.hlen, K.X3.hlen, K.X4.hlen,
    K.X5.hlen] at h7a h0 h1 h2 h3 h4 h5 h6
  have g3b : H2Q3SConstSpec K.c3b A.toS P := K.X3b.spec A P base (fun i => by fin_cases i; rfl)
    h3b trivial
  have g7a : H2Q3SClassSpec C K.c7a A.toS P := K.X7a.spec A P (base+K.o2)
    (fun i => by fin_cases i <;> rfl) (h2Q3S_installed_eq (by simp only [o2]) h7a) g3b
  have g0 : H2Q3NSortSpec K.c0 A.sort P := K.X0.spec A P (base+K.o3)
    (fun i => by fin_cases i; rfl) (h2Q3S_installed_eq (by simp only [o2, o3]; omega) h0) trivial
  have g1 : H2Q3NSglobSpec C Q Nb M ε ps K.c1 A P := K.X1.spec A P (base+K.o4)
    (fun i => by fin_cases i; rfl) (h2Q3S_installed_eq (by simp only [o2, o3, o4]; omega) h1) trivial
  have g2 : H2Q3NCdigSpec C K.c2 A P := K.X2.spec A P (base+K.o5)
    (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4, o5]; omega) h2) trivial
  have g3 : H2Q3NQunitSpec C Q Nb M ε ps K.c3 A P := K.X3.spec A P (base+K.o6)
    (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4, o5, o6]; omega) h3) trivial
  have g4 : H2Q3NUtestSpec K.c4 A P := K.X4.spec A P (base+K.o7)
    (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4, o5, o6, o7]; omega) h4) trivial
  have g5 : H2Q3NRowSpec C Q Nb M ε ps K.c5 A P := K.X5.spec A P (base+K.o8)
    (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4, o5, o6, o7, o8]; omega) h5) ⟨g7a, g2, g3, g4⟩
  exact K.X6.spec A P (base+K.o9) (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4, o5, o6, o7, o8, o9]; omega) h6) ⟨g0, g1, g5⟩

end H2Q3NSKit

/-! ## The select stage -/

set_option maxHeartbeats 4000000 in
/-- (proved) The select stage from the kit, the regular-set cost and the caps. -/
def h2q3nselStage (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)
    (K : H2Q3NSKit C Q Nb M ε ps) (K₁ N s k : ℕ)
    (hcost : ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (kk : H2Q3NKObj C x hp), kk.Rec Q Nb M ε ps lim hn source plan b hb mem live →
      h2Regular N (foldedScratchOracleTask.pars x) →
      h2Q3NSelWork kk mem ≤ K₁*(h2Env (foldedScratchOracleTask.pars x)+1))
    (hcap : ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (kk : H2Q3NKObj C x hp), kk.Rec Q Nb M ε ps lim hn source plan b hb mem live →
      h2Q3NSelWork kk mem ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      h2Q3NSelCells kk mem ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      5^(h2QSites x hp+1) ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      (0 < kk.o.T → h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) kk.o.L ≤
        polyBound s k (foldedScratchOracleTask.pars x)) ∧
      (x.n+h2QSites x hp+2)^2 ≤ polyBound s k (foldedScratchOracleTask.pars x)) :
    H2QStage (H2Q3NKeys C Q Nb M ε ps) (H2Q3NSel C Q Nb M ε ps) where
  lib := K.lib
  entry := K.o9+K.X6.ent 0
  K := K.c6*(K₁+1)
  N := N
  g pars := K.c6*(polyBound s k pars+1)
  need pars := ⟨polyBound (s+7) k pars, polyBound (s+7) k pars, 9⟩
  need_poly := ⟨s+7, k, fun pars => ⟨le_rfl, le_rfl, by
    show 9 ≤ polyBound (s+7) k pars
    have := h2Q3S_polyBound_ge (s+7) k pars
    have h7 : 2^7 ≤ 2^(s+7) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega⟩⟩
  spec base P hInst lim d x _ hp hn source plan b hb mem live r fr hPre hNeed := by
    obtain ⟨kk, rfl, rfl, hRec⟩ := h2q3nsel_keys_iff.mp hPre
    obtain ⟨hWk, hCl, h5, hOW, hNS⟩ := hcap lim x hp hn source plan b hb mem live kk hRec
    have hW := hNeed.word
    have hC := hNeed.cells
    have hSp := hNeed.space
    have hD := hNeed.depth
    simp only at hW hC hD
    set pars := foldedScratchOracleTask.pars x with hpars
    have hle := h2Q3S_polyBound_le s k pars
    have h2s := h2Q3S_polyBound_ge (s+7) k pars
    have h27 : 2^7 ≤ 2^(s+7) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hstd : Std lim := ⟨hSp, by
      have : ((100 : ℕ) : ℤ) ≤ ((polyBound (s+7) k pars : ℕ) : ℤ) := by exact_mod_cast (by omega)
      push_cast at this
      linarith⟩
    have hwd : ∀ n : ℕ, n ≤ polyBound s k pars → (n : ℤ) ≤ lim.word := by
      intro n hn'
      have : (n : ℤ) ≤ ((polyBound (s+7) k pars : ℕ) : ℤ) := by exact_mod_cast hn'.trans hle
      linarith
    obtain ⟨body,hbody,out,t,live',r',ht,hexec,hret,hfr,hcells,hrec,hlive,hkeep,hVals⟩ :=
      K.driver_spec hInst lim d x hp hn source plan b hb mem live kk hRec hstd (by omega)
        (by have := hCl.trans hle; omega) (hwd _ h5) (fun hT => hwd _ (hOW hT)) (hwd _ hNS)
    have hc2 := hCl.trans hle
    refine ⟨body, ?_, out, t, live', r', r'+7, ?_, hexec, hret, hfr, by omega,
      (show r'+7 ≤ kk.fr₁+polyBound (s+7) k pars by omega), hrec, hlive, hkeep, hVals⟩
    · simpa [H2Q3NSKit.addr, Nat.add_assoc] using hbody
    · unfold h2Clock
      split_ifs with hRg
      · have hWk' : h2Q3NSelWork kk mem ≤ K₁*(h2Env pars+1) :=
          hcost lim x hp hn source plan b hb mem live kk hRec hRg
        have h2 := Nat.mul_le_mul_left K.c6 (Nat.add_le_add_right hWk' 1)
        rw [Nat.add_zero]
        have h4 : K.c6*(K₁*(h2Env pars+1)+1) ≤ K.c6*(K₁+1)*(h2Env pars+1) := by
          rw [Nat.mul_assoc]; apply Nat.mul_le_mul_left; nlinarith
        omega
      · beta_reduce
        have h2 := Nat.mul_le_mul_left K.c6 (Nat.add_le_add_right hWk 1)
        have h3 := Nat.le_add_left (K.c6*(polyBound s k pars+1)) (K.c6*(K₁+1)*(h2Env pars+1))
        omega

/-- (select, proved from the parts) The selected key slots `H2Q3NSelAt`. -/
theorem frontierH2Q3N_select_done : type_of% @frontierH2Q3N_select :=
  fun C Q Nb M ε ps hH => by
  obtain ⟨K₁, N, hcost⟩ := h2q3nsel_cost C Q Nb M ε ps hH
  obtain ⟨s, k, hcap⟩ := h2q3nsel_caps C Q Nb M ε ps
  obtain ⟨K⟩ := h2q3nsel_kit C Q Nb M ε ps
  exact ⟨h2q3nselStage C Q Nb M ε ps K K₁ N s k hcost hcap⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierH2Q3N_select_done

end

/-! ### merged from `FrontierH2_Q3_OwnersSelK1` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S1 `sglob`: marg's M1 behind a one-load prelude (`r₀ := M[r₁+1]`)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5
  APSP.PriceCertificate

noncomputable section

def h2q3ns1Body : Stmt := .set 0 (M (v 0 +' k 1)) ;; h2q3m1Body

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3ns1_run {addr r1 r0 g rd dsc geo pol sites F T L nmax partTab unitTab NC cat polTab
    anchor : ℕ}
    {μ : ℕ → ℤ} {r : Set ℤ} (hP : P[addr]? = some h2q3ns1Body) (hS : Std lim)
    (hm : μ (r1+1) = r0) (hl : ((r1+1 : ℕ) : ℤ) ∈ r) (hsp1 : r1+1 < lim.space)
    (D : H2q3m1D lim μ r r0 g rd dsc geo pol sites F T L nmax partTab unitTab NC cat polTab anchor)
    (hrow : ∀ τ < T, ∀ i < sites, partTab+τ*sites+i < g ∧
      ((partTab+τ*sites+i : ℕ) : ℤ) ∈ r ∧ ∃ f < F, μ (partTab+τ*sites+i) = (f : ℤ))
    (hsites : sites+1 ≤ lim.space) :
    IMeets lim P addr d [(r1 : ℤ),(g : ℤ)] μ r (1010*(T*(F+sites+1)+1))
      (fun _ μ' r' => (∀ z, (z < g ∨ g+(10+T*F) ≤ z) → μ' z = μ z) ∧ r ⊆ r' ∧
        Seg μ' g [(T : ℤ),(F : ℤ),(L : ℤ),(nmax : ℤ),(NC : ℤ),(unitTab : ℤ),((g+10 : ℕ) : ℤ),
          (cat : ℤ),(polTab : ℤ),(anchor : ℤ)] ∧ oracleLightDenseSpan r' g 10 ∧
        ∀ τ < T, ∀ f < F, μ' (g+10+τ*F+f) = (h2q3m1Cnt_ μ partTab sites τ sites f : ℤ) ∧
          ((g+10+τ*F+f : ℕ) : ℤ) ∈ r') := by
  have hw := hS.const_le
  have hsp := D.sp
  refine IMeets.of_body hP ?_
  unfold h2q3ns1Body
  refine h2q3m1_ld (a := r1) hS (by simp [frame]) hsp1 hm hl (by omega) ?_
  have e : ({ (⟨frame [(r1 : ℤ),(g : ℤ)], μ⟩ : State) with
      loc := Function.update (frame [(r1 : ℤ),(g : ℤ)]) 0 (r0 : ℤ) } : State) =
      ⟨frame [(r0 : ℤ),(g : ℤ)], μ⟩ := by
    show State.mk _ μ = State.mk _ μ
    congr 1
    funext i
    rcases i with _ | _ | i <;> simp [frame, Function.update_apply]
  simp only [e]
  unfold h2q3m1Body
  refine IEnds.thenI 100 (h2q3m1_load hS D (Q := fun σ' r' => r' = r ∧ σ'.mem = μ ∧
      σ'.loc 0 = r0 ∧ σ'.loc 1 = g ∧ σ'.loc 7 = F ∧ σ'.loc 8 = T ∧ σ'.loc 9 = partTab ∧
      σ'.loc 30 = sites ∧ σ'.loc 10 = L ∧ σ'.loc 11 = nmax ∧ σ'.loc 12 = NC ∧
      σ'.loc 13 = unitTab ∧ σ'.loc 14 = ((g+10 : ℕ) : ℤ) ∧ σ'.loc 15 = cat ∧ σ'.loc 16 = polTab ∧
      σ'.loc 17 = anchor)
    fun σ' m a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 =>
      ⟨rfl, m, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩) (by omega) ?_
  rintro σ1 r1' ⟨rfl, m1, a0, a1, a7, a8, a9, a30, a10, a11, a12, a13, a14, a15, a16, a17⟩
  refine IEnds.thenI 61 (h2q3s7c_stores hS 1 [8,7,10,11,12,13,14,15,16,17] 0 σ1 r1' g a1
    (by simp; omega)) (by omega) ?_
  rintro σ2 r2 ⟨hl2, hr2, hc2, ho2⟩
  have hrow' : ∀ τ < T, ∀ i < sites, partTab+τ*sites+i < g+10 ∧
      ((partTab+τ*sites+i : ℕ) : ℤ) ∈ r2 ∧ ∃ f < F, σ2.mem (partTab+τ*sites+i) = (f : ℤ) := by
    intro τ hτ i hi
    obtain ⟨h1, h2, f0, hf0, h3⟩ := hrow τ hτ i hi
    exact ⟨by omega, hr2 h2, f0, hf0, by rw [ho2 _ (Or.inl h1), m1]; exact h3⟩
  have key := h2q3m1_tau (P := P) (d := d) (σ := σ2) (r := r2) (nTab := g+10) (F := F) (T := T)
    (partTab := partTab) (sites := sites) hS (by rw [hl2]; exact a7) (by rw [hl2]; exact a8)
    (by rw [hl2]; exact a9) (by rw [hl2]; simpa using a14) (by rw [hl2]; exact a30) hrow'
    (by omega) D.hT D.hF hsites
  refine key.mono (by omega) ?_
  rintro σ3 r3 ⟨-, hr3, hc3, ho3⟩
  have hnc : ∀ τ < T, ∀ f < F,
      h2q3m1Cnt_ σ2.mem partTab sites τ sites f = h2q3m1Cnt_ μ partTab sites τ sites f := by
    intro τ hτ f hf
    refine h2q3m1Cnt_congr _ _ _ _ _ fun i hi => ?_
    obtain ⟨h1, -⟩ := hrow τ hτ i hi
    rw [ho2 _ (Or.inl h1), m1]
  refine ⟨fun z hz => ?_, hr2.trans hr3, ?_, ?_, fun τ hτ f hf => ?_⟩
  · rw [ho3 z (by omega), ho2 z (by simp; omega), m1]
  · intro i hi
    have hi' : i < 10 := by simpa using hi
    have e := (hc2 i (by simpa using hi')).1
    rw [Nat.add_zero] at e
    rw [ho3 (g+i) (Or.inl (by omega)), e]
    interval_cases i <;> simp [a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, hl2]
  · exact h2q3m6_span_of fun i hi => hr3 (by
      have := (hc2 i (by simpa using hi)).2
      rwa [Nat.add_zero] at this)
  · obtain ⟨c1, c2⟩ := hc3 τ hτ f hf
    exact ⟨by rw [c1, hnc τ hτ f hf], c2⟩

end


theorem h2q3ns1_seg_get {mem : ℕ → ℤ} {a : ℕ} {l : List ℤ} (h : Seg mem a l) (i : ℕ)
    (hi : i < l.length) : mem (a+i) = l[i] := h i hi

set_option maxHeartbeats 1000000 in
theorem h2q3ns1_spec (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (A : H2Q3NSAddr) (P : Program)
    (hP : P[A.sglob]? = some h2q3ns1Body) : H2Q3NSglobSpec C Q Nb M ε ps 1010 A P := by
  intro lim d x _ hp k mem live g hEnv hS hd hfr hg
  obtain ⟨o, ng, gdT, rOff, grp, gd, rl, rPtr, r₁, fr₁⟩ := k
  obtain ⟨hn, source, plan, b, hb, hRec⟩ := hEnv
  obtain ⟨hRo, hr0r1, hSegK, hDenseK, hr1fr, -⟩ := hRec
  dsimp only at hRo hr0r1 hSegK hDenseK hr1fr hfr hg ⊢
  obtain ⟨hSeg0, hDense0, hr0fr, hBase, hPolAt, -, -, -, hNC⟩ := hRo
  obtain ⟨hfrd, hDA, hLn, hCat, -⟩ := hBase
  obtain ⟨hF0, hNat, -, -, -⟩ := hDA
  obtain ⟨ra, fra, dsc, geo, e, hSegR, hDenseR, -, hrdfr, -, hDNat, hGeo⟩ := hNat
  obtain ⟨nG, siteTab, capTab, reqTab, jobTab, qwTab, widTab, eG, hDSeg, hDDense, hDle, -⟩ := hDNat
  obtain ⟨L', nmax', partTab, pickTab, unitTab, hGSeg, hGDense, hGle, hGfam, hGpart, hGrows,
    hGunit, -, hGp1, hGp2, -, -, hGu1, hGu2⟩ := hGeo
  obtain ⟨polTab, entTab, hPSeg, hPDense, hPle, hPNC, hPt1, hPt2, hPe1, hPe2, hPcls⟩ := hPolAt
  have hT0 : 0 < o.T := (o.G.pick (fun _ => none)).pos
  have hTF : o.T ≤ o.T*o.F := Nat.le_mul_of_pos_right _ hF0
  have hFT : o.F ≤ o.T*o.F := Nat.le_mul_of_pos_left _ hT0
  have hsT : h2QSites x hp ≤ o.T*h2QSites x hp := Nat.le_mul_of_pos_left _ hT0
  have hSp : ∀ i, i < 7 → ((o.r₀+i : ℕ) : ℤ) ∈ live := fun i hi => h2q3m6_span_mem hDense0 i hi
  have hSd : ∀ i, i < 4 → ((o.rd+i : ℕ) : ℤ) ∈ live := fun i hi => h2q3m6_span_mem hDenseR i hi
  have hSs : ∀ i, i < 9 → ((dsc+i : ℕ) : ℤ) ∈ live := fun i hi => h2q3m6_span_mem hDDense i hi
  have hSg : ∀ i, i < 7 → ((geo+i : ℕ) : ℤ) ∈ live := fun i hi => h2q3m6_span_mem hGDense i hi
  have hSq : ∀ i, i < 3 → ((o.pol+i : ℕ) : ℤ) ∈ live := fun i hi => h2q3m6_span_mem hPDense i hi
  have hm1 : mem (r₁+1) = (o.r₀ : ℤ) := by simpa using h2q3ns1_seg_get hSegK 1 (by simp)
  have hl1 : ((r₁+1 : ℕ) : ℤ) ∈ live := h2q3m6_span_mem hDenseK 1 (by norm_num)
  have D : H2q3m1D lim mem live o.r₀ g o.rd dsc geo o.pol (h2QSites x hp) o.F o.T L' nmax'
      partTab unitTab o.NC o.cat polTab o.D.anchor :=
    { sp := by omega, hT := by omega, hF := by omega
      hs := by omega
      b0 := by omega, bd := by omega, bs := by omega, bg := by omega, bp := by omega
      m1 := by simpa using h2q3ns1_seg_get hSeg0 1 (by simp)
      m2 := by simpa using h2q3ns1_seg_get hSeg0 2 (by simp)
      m5 := by simpa using h2q3ns1_seg_get hSeg0 5 (by simp)
      d2 := by simpa using h2q3ns1_seg_get hSegR 2 (by simp)
      d3 := by simpa using h2q3ns1_seg_get hSegR 3 (by simp)
      s0 := by simpa using h2q3ns1_seg_get hDSeg 0 (by simp)
      s4 := by simpa using h2q3ns1_seg_get hDSeg 4 (by simp)
      g0 := by simpa using h2q3ns1_seg_get hGSeg 0 (by simp)
      g1 := by simpa using h2q3ns1_seg_get hGSeg 1 (by simp)
      g2 := by simpa using h2q3ns1_seg_get hGSeg 2 (by simp)
      g3 := by simpa using h2q3ns1_seg_get hGSeg 3 (by simp)
      g4 := by simpa using h2q3ns1_seg_get hGSeg 4 (by simp)
      g6 := by simpa using h2q3ns1_seg_get hGSeg 6 (by simp)
      p0 := by simpa using h2q3ns1_seg_get hPSeg 0 (by simp)
      p1 := by simpa using h2q3ns1_seg_get hPSeg 1 (by simp)
      l1 := hSp 1 (by norm_num), l2 := hSp 2 (by norm_num), l5 := hSp 5 (by norm_num)
      ld2 := hSd 2 (by norm_num), ld3 := hSd 3 (by norm_num)
      ls0 := by simpa using hSs 0 (by norm_num), ls4 := hSs 4 (by norm_num)
      lg := hSg
      lp0 := by simpa using hSq 0 (by norm_num), lp1 := hSq 1 (by norm_num) }
  have hrows : ∀ τ < o.T, ∀ i < h2QSites x hp, partTab+τ*h2QSites x hp+i < g ∧
      ((partTab+τ*h2QSites x hp+i : ℕ) : ℤ) ∈ live ∧
      ∃ f < o.F, mem (partTab+τ*h2QSites x hp+i) = (f : ℤ) := by
    intro τ hτ i hi
    have hlt := h2q3_idx_lt hτ hi
    refine ⟨by omega, ?_, ?_⟩
    · have := h2q3m6_span_mem hGp2 (τ*h2QSites x hp+i) hlt
      rwa [← Nat.add_assoc] at this
    · obtain ⟨f, hf⟩ := hGpart ⟨τ, hτ⟩ ⟨i, hi⟩
      exact ⟨f.val, f.isLt, hf⟩
  obtain ⟨body, hbody, hE⟩ := h2q3ns1_run (addr := A.sglob) (d := d) hP hS hm1 hl1 (by omega) D hrows (by omega)
  have hL : L' = o.L := by
    have τ0 := o.G.pick (fun _ => none)
    exact ((hGfam τ0).1).symm.trans (hLn τ0).1
  have hnm : nmax' = o.nmax := by
    have τ0 := o.G.pick (fun _ => none)
    exact ((hGfam τ0).2).symm.trans (hLn τ0).2
  subst hL hnm
  refine ⟨body, hbody, hE.mono (le_of_eq (by rw [show o.F + h2QSites x hp + 1 =
      h2QSites x hp + o.F + 1 by omega])) ?_⟩
  rintro σ' r' ⟨hout, hr, hSeg', hDn, hcnt⟩
  have hSame : ∀ z < g, σ'.mem z = mem z := fun z hz => hout z (Or.inl hz)
  refine ⟨fun z hz => hout z hz, hr, o.L, o.nmax, unitTab, g+10, o.cat, polTab, hSeg',
    ⟨Nat.zero_le _, by omega, hDn⟩, hGfam, hNC, fun τ f => ?_, ⟨Nat.zero_le _, by omega,
      h2q3_dense_mono hr hGu2⟩, fun τ f => ?_, ⟨Nat.zero_le _, by omega, ?_⟩,
    h2q3s7c_catAt_frame hCat (fun z hz => hSame z (by omega)) hr (by omega), fun τ c hv f => ?_,
    ⟨Nat.zero_le _, by omega, h2q3_dense_mono hr hPt2⟩⟩
  · refine (hGunit τ f).congr fun i hi => hSame _ ?_
    have := h2q3_idx_lt τ.isLt f.isLt
    simp at hi
    have : (τ.val*o.F+f.val)*(o.L+2)+(o.L+2) ≤ o.T*o.F*(o.L+2) := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  · have e : h2q3m1Cnt_ mem partTab (h2QSites x hp) τ.val (h2QSites x hp) f.val =
        ((o.G.fam τ).U f).n := (hGrows τ f).1
    rw [(hcnt τ.val τ.isLt f.val f.isLt).1, e]
  · refine h2q3m6_span_of fun i hi => ?_
    have h1 := (hcnt (i/o.F) (by
      rw [Nat.div_lt_iff_lt_mul hF0]; exact hi) (i%o.F) (Nat.mod_lt _ hF0)).2
    rwa [show g+10+i/o.F*o.F+i%o.F = g+10+i by
      have := Nat.div_add_mod' i o.F; omega] at h1
  · obtain ⟨e1, e2⟩ := hPcls τ c hv
    have hk : h2Q3ClsCode (o.G.fam τ) c < o.NC :=
      lt_of_lt_of_le (h2q3s7c_clsCode_lt (o.G.fam τ) c) (hPNC τ)
    have i1 := h2q3_idx_lt τ.isLt hk
    refine (e2 f).congr fun i hi => hSame _ ?_
    have := h2q3_idx_lt i1 f.isLt
    simp at hi
    have : ((τ.val*o.NC+h2Q3ClsCode (o.G.fam τ) c)*o.F+f.val)*2+2 ≤ o.T*o.NC*o.F*2 := by omega
    omega

def h2q3ns1Part (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage) :
    H2Q3NSPart 1 (fun A _ => A.sglob) (fun _ _ => True) (H2Q3NSglobSpec C Q Nb M ε ps 1010) where
  lib _ := [h2q3ns1Body]
  len := 1
  hlen _ := rfl
  ent := ![0]
  spec := by
    intro A P base hown hinst _
    have hA : A.sglob = base := by simpa using hown 0
    have hP : P[A.sglob]? = some h2q3ns1Body := by
      rw [hA]; simpa using hinst 0 (by simp)
    exact h2q3ns1_spec C Q Nb M ε ps A P hP

/-- (S1, S) -/
theorem h2q3nsel_s1_sglob_done : type_of% @h2q3nsel_s1_sglob :=
  fun C Q Nb M ε ps => ⟨1010, ⟨h2q3ns1Part C Q Nb M ε ps⟩⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2q3nsel_s1_sglob_done

end

/-! ### merged from `FrontierH2_Q3_OwnersSelK4Cnt` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S4 `utest`: counting loops

A generic counting procedure `acc := 0; for i < n { body }; return acc` over `Sm` blocks:
registers `12` (counter) and `13` (accumulator); the body adds the flag `ff i` to `13`.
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

/-- The number of `i < n` with a set flag. -/
def nskCnt (ff : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => nskCnt ff i + ff i

theorem nskCnt_le (ff : ℕ → ℕ) (h : ∀ i, ff i ≤ 1) : ∀ n, nskCnt ff n ≤ n
  | 0 => le_rfl
  | i+1 => by have := nskCnt_le ff h i; have := h i; simp only [nskCnt]; omega

def nskCntProc (nreg : ℕ) (body : List Sm) : Stmt :=
  smStmt [.set 13 (k 0)] ;; (Stmt.for 12 (v nreg) (smStmt body) ;; smStmt [.set 0 (v 13)])

def NskCntInv (vals : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (ff : ℕ → ℕ) (i : ℕ) (s : SlSt) : Prop :=
  (∀ x < vals.length, s.ρ x = vals.getD x 0) ∧ s.ρ 12 = i ∧ s.ρ 13 = nskCnt ff i ∧ s.μ = μ ∧
    s.r = r0

section

variable {lim : Limits} {P : Program} {d B : ℕ} (E : SmEnv)

theorem nskCnt_iter {vals : List ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ} {ff : ℕ → ℕ} {body : List Sm}
    (hlen : vals.length ≤ 12)
    (hrun : ∀ i s, NskCntInv vals μ r0 ff i s →
      (smRun E body s).ρ 12 = s.ρ 12 ∧ (smRun E body s).ρ 13 = s.ρ 13 + ff i ∧
      (∀ x < vals.length, (smRun E body s).ρ x = s.ρ x) ∧ (smRun E body s).μ = s.μ ∧
      (smRun E body s).r = s.r) (n : ℕ) :
    ∀ j ≤ n, NskCntInv vals μ r0 ff j
      (smIter E body 12 (smRun E [.set 13 (k 0)] (m3init vals μ r0)) j) := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [smIter, smRun, NskCntInv, Sm.step_set', m3init, nskCnt, slEv]
    refine ⟨fun x hx => ?_, by simp, by simp, by first | rfl | trivial, by first | rfl | trivial⟩
    simp only [Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega)]
  | succ j ih =>
    intro hj
    have h := ih (by omega)
    obtain ⟨r12, r13, rfix, rm, rr⟩ := hrun j _ h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    simp only [smIter, NskCntInv, Function.update_apply]
    refine ⟨fun x hx => ?_, by simp, ?_, by rw [rm]; exact h4, by rw [rr]; exact h5⟩
    · rw [if_neg (by omega), rfix x hx]; exact h1 x hx
    · rw [if_neg (by omega), r13, h3]; simp [nskCnt]

theorem nskCnt_imeets {p : ℕ} {nreg : ℕ} {body : List Sm} {vals : List ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ}
    {ff : ℕ → ℕ} {n cb : ℕ} (hB : (B : ℤ) ≤ lim.word) (hp : P[p]? = some (nskCntProc nreg body))
    (hlen : vals.length ≤ 12) (hnreg : nreg < vals.length) (hn : vals.getD nreg 0 = n)
    (hnB : n+1 ≤ B) (hnw : (n : ℤ) ≤ lim.word) (hdest : ∀ a ∈ body, a.dest ≠ some 12)
    (hrun : ∀ i s, NskCntInv vals μ r0 ff i s →
      (smRun E body s).ρ 12 = s.ρ 12 ∧ (smRun E body s).ρ 13 = s.ρ 13 + ff i ∧
      (∀ x < vals.length, (smRun E body s).ρ x = s.ρ x) ∧ (smRun E body s).μ = s.μ ∧
      (smRun E body s).r = s.r)
    (hok : ∀ i < n, ∀ s, NskCntInv vals μ r0 ff i s → smOk E lim P d B body s)
    (hcost : ∀ s, smCost E body s ≤ cb) :
    IMeets lim P p d (vals.map (fun z : ℕ => (z : ℤ))) μ r0 ((cb+14)*n+30)
      fun ret μ' r' => ret = ((nskCnt ff n : ℕ) : ℤ) ∧ μ' = μ ∧ r0 ⊆ r' := by
  have hit := nskCnt_iter E hlen hrun n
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

/-! ### merged from `FrontierH2_Q3_OwnersSelK4Dig` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S4 `utest`: letters and digits of word codes
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

theorem nskLetter_lt (a : Ltr) : h2QLetter a < 5 := by
  rcases a with _ | ⟨x, y⟩
  · simp [h2QLetter]
  · cases x <;> cases y <;> simp [h2QLetter]

theorem nskLetter_zero (a : Ltr) : h2QLetter a = 0 ↔ a = none := by
  rcases a with _ | ⟨a, b⟩
  · simp [h2QLetter]
  · cases a <;> cases b <;> simp [h2QLetter]

theorem nskLetter_inj {a b : Ltr} (h : h2QLetter a = h2QLetter b) : a = b := by
  rcases a with _ | ⟨a, b'⟩ <;> rcases b with _ | ⟨c, d⟩ <;>
    (try cases a) <;> (try cases b') <;> (try cases c) <;> (try cases d) <;> simp_all [h2QLetter]

/-- Digit `i` of the code of a word is the letter code. -/
theorem nskCode_digit : ∀ {n : ℕ} (w : Word n) (i : Fin n),
    h2Q3WordCode w / 5^i.val % 5 = h2QLetter (w i)
  | 0, _, i => i.elim0
  | n+1, w, i => by
    have hc : h2Q3WordCode w = h2QLetter (w 0) + 5 * h2Q3WordCode (fun j : Fin n => w j.succ) := by
      unfold h2Q3WordCode
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by ring
    have hl := nskLetter_lt (w 0)
    rcases i with ⟨i, hi⟩
    cases i with
    | zero =>
      have e0 : (⟨0, hi⟩ : Fin (n+1)) = 0 := rfl
      rw [e0, hc]; simp only [Fin.val_zero, pow_zero, Nat.div_one]; omega
    | succ i =>
      have ih := nskCode_digit (fun j : Fin n => w j.succ) ⟨i, by omega⟩
      rw [hc, pow_succ, mul_comm (5^i) 5, ← Nat.div_div_eq_div_mul]
      have : (h2QLetter (w 0) + 5 * h2Q3WordCode (fun j : Fin n => w j.succ)) / 5 =
          h2Q3WordCode (fun j : Fin n => w j.succ) := by
        rw [Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt hl]; simp
      rw [this]; exact ih

end

end Frontier
end APSPResearch

end

-- ported by pkg/scripts/port.py

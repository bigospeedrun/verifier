import Submission.M100
import Submission.M128
import Submission.M130
import Submission.M131
import Submission.M134
import Submission.M135
import Submission.M136
import Submission.M137
import Submission.M138
import Submission.M139
import Submission.M141
import Submission.M143
import Submission.M144
import Submission.M146
import Submission.M149
import Submission.M154
import Submission.M4
import Submission.M78
import Submission.M90
import Submission.M92
import Submission.M96
import Submission.M97
import Submission.M98
import Submission.M99

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `FrontierH2_Q3_DictGeomK5Walk2` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

/-- The walk block, part 1: the memo record of the current node. -/
def h5W1 : List Sm :=
  [.set 16 (v 4 +' k 4 *' ((k 2 *' v 12 +' v 11) -' k 1)),
   .ld 17 (v 16), .ld 18 (v 16 +' k 1), .ld 19 (v 16 +' k 2), .ld 20 (v 16 +' k 3)]

/-- Part 2: the split `w'`, the digits `s`, `i1`, `i2`. -/
def h5W2 (dv : ℕ) : List Sm :=
  [.call dv [v 10 *' v 19, v 11, v 7] 21,
   .set 22 (v 17 *' v 18),
   .call dv [v 13, v 22, v 7] 23,
   .set 24 (v 13 -' v 23 *' v 22),
   .call dv [v 24, v 18, v 20] 25,
   .set 26 (v 24 -' v 25 *' v 18)]

/-- Part 3a: the rotated position `q`. -/
def h5W3a : List Sm :=
  [.set 27 (v 14 +' v 10 -' v 23),
   .cset (.lt (v 23) (v 14 +' k 1)) 27 (v 14 -' v 23)]

/-- Part 3b: the child node. -/
def h5W3b : List Sm :=
  [.set 28 (v 21), .set 29 (v 19), .set 30 (v 12), .set 31 (v 25), .set 32 (v 27),
   .cset (.lt (v 21) (v 27 +' k 1)) 28 (v 10 -' v 21),
   .cset (.lt (v 21) (v 27 +' k 1)) 29 (v 11 -' v 19),
   .cset (.lt (v 21) (v 27 +' k 1)) 30 (v 12 +' v 19),
   .cset (.lt (v 21) (v 27 +' k 1)) 31 (v 26),
   .cset (.lt (v 21) (v 27 +' k 1)) 32 (v 27 -' v 21),
   .set 10 (v 28), .set 11 (v 29), .set 12 (v 30), .set 13 (v 31), .set 14 (v 32)]

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h5_w1_ok {dv tc Bw M : ℕ} (s : SlSt) (a : H5W) (hF2 : 2 ≤ a.F)
    (r11 : s.ρ 11 = a.F) (r12 : s.ρ 12 = a.off) (r4 : s.ρ 4 = M) (hB1 : 4 ≤ Bw)
    (hsp : M+4*(2*a.off+a.F-1)+3 < lim.space) (hBs : M+4*(2*a.off+a.F-1)+3 < Bw)
    (hoff : 2*a.off+a.F ≤ Bw)
    (o1 : s.μ (M+4*(2*a.off+a.F-1)) = ((h2q3gTc (a.n*(a.F/2)/a.F) (a.F/2) : ℕ) : ℤ))
    (o2 : s.μ (M+4*(2*a.off+a.F-1)+1) = ((h2q3gTc (a.n-a.n*(a.F/2)/a.F) (a.F-a.F/2) : ℕ) : ℤ))
    (o3 : s.μ (M+4*(2*a.off+a.F-1)+2) = ((a.F/2 : ℕ) : ℤ))
    (o4 : s.μ (M+4*(2*a.off+a.F-1)+3) = ((Nat.log 2 (h2q3gTc (a.n*(a.F/2)/a.F) (a.F/2)+1)+1 : ℕ) : ℤ))
    (o5 : ∀ k < 4, ((M+4*(2*a.off+a.F-1)+k : ℕ) : ℤ) ∈ s.r) :
    smOk (h5E dv tc) lim P d Bw h5W1 s := by
  have h0 := o5 0 (by norm_num)
  have h1 := o5 1 (by norm_num)
  have h2 := o5 2 (by norm_num)
  have h3 := o5 3 (by norm_num)
  simp [smOk, Sm.ok, Sm.step, slRok, slEv, h5W1, Function.update_apply, r11, r12, r4, o1, o2, o3, o4]
  repeat' apply And.intro
  all_goals first | omega | simpa using h0 | simpa using h1 | simpa using h2 | simpa using h3 | positivity

theorem h5_w1_run {dv tc M : ℕ} (s : SlSt) (a : H5W)
    (r11 : s.ρ 11 = a.F) (r12 : s.ρ 12 = a.off) (r4 : s.ρ 4 = M)
    (o1 : s.μ (M+4*(2*a.off+a.F-1)) = ((h2q3gTc (a.n*(a.F/2)/a.F) (a.F/2) : ℕ) : ℤ))
    (o2 : s.μ (M+4*(2*a.off+a.F-1)+1) = ((h2q3gTc (a.n-a.n*(a.F/2)/a.F) (a.F-a.F/2) : ℕ) : ℤ))
    (o3 : s.μ (M+4*(2*a.off+a.F-1)+2) = ((a.F/2 : ℕ) : ℤ))
    (o4 : s.μ (M+4*(2*a.off+a.F-1)+3) = ((Nat.log 2 (h2q3gTc (a.n*(a.F/2)/a.F) (a.F/2)+1)+1 : ℕ) : ℤ))
    (hF2 : 2 ≤ a.F) :
    (smRun (h5E dv tc) h5W1 s).μ = s.μ ∧ (smRun (h5E dv tc) h5W1 s).r = s.r ∧
    (∀ x, (x < 16 ∨ 20 < x) → (smRun (h5E dv tc) h5W1 s).ρ x = s.ρ x) ∧
    (smRun (h5E dv tc) h5W1 s).ρ 17 = h2q3gTc (a.n*(a.F/2)/a.F) (a.F/2) ∧
    (smRun (h5E dv tc) h5W1 s).ρ 18 = h2q3gTc (a.n-a.n*(a.F/2)/a.F) (a.F-a.F/2) ∧
    (smRun (h5E dv tc) h5W1 s).ρ 19 = a.F/2 ∧
    (smRun (h5E dv tc) h5W1 s).ρ 20 = Nat.log 2 (h2q3gTc (a.n*(a.F/2)/a.F) (a.F/2)+1)+1 := by
  refine ⟨by simp [smRun, Sm.step, h5W1], by simp [smRun, Sm.step, h5W1], ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    refine smRun_ρ_ne (h5E dv tc) h5W1 s (fun b hb => ?_)
    simp [h5W1] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl <;> simp [Sm.dest] <;> omega
  all_goals (simp [smRun, Sm.step, slEv, h5W1, Function.update_apply, r11, r12, r4, o1, o2, o3, o4] <;> omega)

theorem h5_w2_ok {dv tc Bw n F τ mS T1 T2 h m1 : ℕ} (hne : tc ≠ dv) (s : SlSt) (hS : Std lim)
    (hdv : P[dv]? = some h2q3sDivBody) (hd : d < lim.depth) (hB : (Bw : ℤ) ≤ lim.word)
    (r10 : s.ρ 10 = n) (r11 : s.ρ 11 = F) (r13 : s.ρ 13 = τ) (r7 : s.ρ 7 = mS)
    (r17 : s.ρ 17 = T1) (r18 : s.ρ 18 = T2) (r19 : s.ρ 19 = h) (r20 : s.ρ 20 = m1)
    (hF1 : 1 ≤ F) (hq1 : n*h < F*2^mS) (hw1 : 2*(F*2^mS) ≤ Bw) (hmS : mS ≤ Bw) (hnh : n*h ≤ Bw)
    (hP1 : 1 ≤ T1*T2) (hq2 : τ < (T1*T2)*2^mS) (hw2 : 2*((T1*T2)*2^mS) ≤ Bw)
    (hPB : T1*T2 ≤ Bw) (hτB : τ ≤ Bw)
    (hq3 : τ - τ/(T1*T2)*(T1*T2) < T2*2^m1) (hw3 : 2*(T2*2^m1) ≤ Bw) (hm1B : m1 ≤ Bw)
    (hT2 : 1 ≤ T2) :
    smOk (h5E dv tc) lim P d Bw (h5W2 dv) s := by
  have hw1' : ((2*(F*2^mS) : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hw1) hB
  have hw2' : ((2*((T1*T2)*2^mS) : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hw2) hB
  have hw3' : ((2*(T2*2^m1) : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hw3) hB
  have hmS' : (mS : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hmS) hB
  have hm1' : (m1 : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hm1B) hB
  have hsm : τ/(T1*T2)*(T1*T2) ≤ τ := Nat.div_mul_le_self _ _
  simp [smOk, Sm.ok, Sm.step, slRok, slEv, h5E, h5W2, Function.update_apply, hne, hne.symm,
    r10, r11, r13, r7, r17, r18, r19, r20]
  have hdiv : ∀ {N D m : ℕ} (r0 : Set ℤ), 1 ≤ D → N < D*2^m → ((2*(D*2^m) : ℕ) : ℤ) ≤ lim.word →
      (m : ℤ) ≤ lim.word → s.r ⊆ r0 →
      IMeets lim P dv (d + 1) [(N : ℤ), (D : ℤ), (m : ℤ)] s.μ r0 (40*(m+1))
        (fun ret μ' r' => ret = ((N / D : ℕ) : ℤ) ∧ μ' = s.μ ∧ s.r ⊆ r') := by
    intro N D m r0 hD hN hw hm hr
    exact (h2q3bDiv_imeets (lim := lim) (P := P) (d := d) (pDiv := dv) (N := N) (D := D) (m := m)
      (μ := s.μ) (r := r0) hS hD hdv hN hw hm).mono le_rfl
      (fun ret μ' r' h => ⟨h.1, h.2.1, by rw [h.2.2]; exact hr⟩)
  refine ⟨⟨hnh, hd, fun r0 hr0 => ?_⟩, hPB, ⟨hd, fun r0 hr0 => ?_⟩,
    ⟨by omega, hsm, by omega⟩, ⟨hd, fun r0 hr0 => ?_⟩,
    le_trans (Nat.div_mul_le_self _ _) (le_trans (Nat.sub_le _ _) hτB),
    Nat.div_mul_le_self _ _, by omega⟩
  · have := hdiv (N := n*h) (D := F) (m := mS) r0 hF1 hq1 hw1' hmS' hr0
    push_cast at this; exact this
  · have := hdiv (N := τ) (D := T1*T2) (m := mS) r0 hP1 hq2 hw2' hmS' hr0
    push_cast at this; exact this
  · have := hdiv (N := τ - τ/(T1*T2)*(T1*T2)) (D := T2) (m := m1) r0 hT2 hq3 hw3' hm1' hr0
    exact this

theorem h5_w2_run {dv tc n F τ mS T1 T2 h m1 : ℕ} (hne : tc ≠ dv) (s : SlSt)
    (r10 : s.ρ 10 = n) (r11 : s.ρ 11 = F) (r13 : s.ρ 13 = τ) (r7 : s.ρ 7 = mS)
    (r17 : s.ρ 17 = T1) (r18 : s.ρ 18 = T2) (r19 : s.ρ 19 = h) (r20 : s.ρ 20 = m1) :
    (smRun (h5E dv tc) (h5W2 dv) s).μ = s.μ ∧ (smRun (h5E dv tc) (h5W2 dv) s).r = s.r ∧
    (∀ x, (x < 21 ∨ 26 < x) → (smRun (h5E dv tc) (h5W2 dv) s).ρ x = s.ρ x) ∧
    (smRun (h5E dv tc) (h5W2 dv) s).ρ 21 = n*h/F ∧
    (smRun (h5E dv tc) (h5W2 dv) s).ρ 22 = T1*T2 ∧
    (smRun (h5E dv tc) (h5W2 dv) s).ρ 23 = τ/(T1*T2) ∧
    (smRun (h5E dv tc) (h5W2 dv) s).ρ 24 = τ - τ/(T1*T2)*(T1*T2) ∧
    (smRun (h5E dv tc) (h5W2 dv) s).ρ 25 = (τ - τ/(T1*T2)*(T1*T2))/T2 ∧
    (smRun (h5E dv tc) (h5W2 dv) s).ρ 26 =
      (τ - τ/(T1*T2)*(T1*T2)) - (τ - τ/(T1*T2)*(T1*T2))/T2*T2 := by
  refine ⟨by simp [smRun, Sm.step, h5W2, h5E, hne.symm], by simp [smRun, Sm.step, h5W2, h5E, hne.symm],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    refine smRun_ρ_ne (h5E dv tc) (h5W2 dv) s (fun b hb => ?_)
    simp [h5W2] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Sm.dest] <;> omega
  all_goals simp [smRun, Sm.step, slEv, h5W2, h5E, Function.update_apply, hne, hne.symm,
    r10, r11, r13, r7, r17, r18, r19, r20]

theorem h5_w3a_ok {dv tc Bw n pos s' : ℕ} (s : SlSt) (r10 : s.ρ 10 = n) (r14 : s.ρ 14 = pos)
    (r23 : s.ρ 23 = s') (hsn : s' < n) (hpn : pos < n) (hB1 : pos+n ≤ Bw) :
    smOk (h5E dv tc) lim P d Bw h5W3a s := by
  simp [smOk, Sm.ok, Sm.step, slRok, slEv, Cn.ok, Cn.b, h5E, h5W3a, Function.update_apply,
    r10, r14, r23]
  exact ⟨⟨hB1, by omega, by omega⟩, ⟨by omega, by omega⟩, fun h => ⟨h, by omega⟩⟩

theorem h5_w3a_run {dv tc n pos s' : ℕ} (s : SlSt) (r10 : s.ρ 10 = n) (r14 : s.ρ 14 = pos)
    (r23 : s.ρ 23 = s') :
    (smRun (h5E dv tc) h5W3a s).μ = s.μ ∧ (smRun (h5E dv tc) h5W3a s).r = s.r ∧
    (∀ x, x ≠ 27 → (smRun (h5E dv tc) h5W3a s).ρ x = s.ρ x) ∧
    (smRun (h5E dv tc) h5W3a s).ρ 27 = (if s' ≤ pos then pos - s' else pos + n - s') := by
  refine ⟨by simp [smRun, Sm.step, h5W3a], by simp [smRun, Sm.step, h5W3a], ?_, ?_⟩
  · intro x hx
    simp [smRun, Sm.step, slEv, h5W3a, Function.update_apply, hx]
    split_ifs <;> simp [Function.update_apply, hx]
  · simp [smRun, Sm.step, slEv, Cn.b, h5W3a, Function.update_apply, r10, r14, r23]
    split_ifs <;> simp

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomK5Walk3` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h5_w3b_ok {dv tc Bw n F off h w q i1 i2 : ℕ} (s : SlSt)
    (r10 : s.ρ 10 = n) (r11 : s.ρ 11 = F) (r12 : s.ρ 12 = off) (r19 : s.ρ 19 = h)
    (r21 : s.ρ 21 = w) (r25 : s.ρ 25 = i1) (r26 : s.ρ 26 = i2) (r27 : s.ρ 27 = q)
    (hwn : w ≤ n) (hnB : n ≤ Bw) (hFB : F ≤ Bw) (hhF : h ≤ F) (hq1 : q+1 ≤ Bw) (hoh : off+h ≤ Bw) :
    smOk (h5E dv tc) lim P d Bw h5W3b s := by
  by_cases hc : w ≤ q
  · simp [smOk, Sm.ok, Sm.step, slRok, slEv, Cn.ok, Cn.b, h5E, h5W3b, Function.update_apply,
      r10, r11, r12, r19, r21, r25, r26, r27, hc]
    omega
  · simp [smOk, Sm.ok, Sm.step, slRok, slEv, Cn.ok, Cn.b, h5E, h5W3b, Function.update_apply,
      r10, r11, r12, r19, r21, r25, r26, r27, hc]
    omega

theorem h5_w3b_run {dv tc n F off h w q i1 i2 : ℕ} (s : SlSt)
    (r10 : s.ρ 10 = n) (r11 : s.ρ 11 = F) (r12 : s.ρ 12 = off) (r19 : s.ρ 19 = h)
    (r21 : s.ρ 21 = w) (r25 : s.ρ 25 = i1) (r26 : s.ρ 26 = i2) (r27 : s.ρ 27 = q) :
    (smRun (h5E dv tc) h5W3b s).μ = s.μ ∧ (smRun (h5E dv tc) h5W3b s).r = s.r ∧
    (∀ x, (x < 10 ∨ (14 < x ∧ x < 28) ∨ 32 < x) →
      (smRun (h5E dv tc) h5W3b s).ρ x = s.ρ x) ∧
    (q < w → (smRun (h5E dv tc) h5W3b s).ρ 10 = w ∧ (smRun (h5E dv tc) h5W3b s).ρ 11 = h ∧
      (smRun (h5E dv tc) h5W3b s).ρ 12 = off ∧ (smRun (h5E dv tc) h5W3b s).ρ 13 = i1 ∧
      (smRun (h5E dv tc) h5W3b s).ρ 14 = q) ∧
    (¬ q < w → (smRun (h5E dv tc) h5W3b s).ρ 10 = n - w ∧ (smRun (h5E dv tc) h5W3b s).ρ 11 = F - h ∧
      (smRun (h5E dv tc) h5W3b s).ρ 12 = off + h ∧ (smRun (h5E dv tc) h5W3b s).ρ 13 = i2 ∧
      (smRun (h5E dv tc) h5W3b s).ρ 14 = q - w) := by
  refine ⟨by simp [smRun, Sm.step, h5W3b], by simp [smRun, Sm.step, h5W3b], ?_, ?_, ?_⟩
  · intro x hx
    refine smRun_ρ_ne (h5E dv tc) h5W3b s (fun b hb => ?_)
    simp [h5W3b] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Sm.dest] <;> omega
  · intro hc
    have : ¬ w ≤ q := by omega
    simp [smRun, Sm.step, slEv, Cn.b, h5W3b, Function.update_apply, r10, r11, r12, r19, r21, r25, r26, r27, this]
  · intro hc
    have : w ≤ q := by omega
    simp [smRun, Sm.step, slEv, Cn.b, h5W3b, Function.update_apply, r10, r11, r12, r19, r21, r25, r26, r27, this]

theorem h5_smOk_append {E : SmEnv} {B : ℕ} : ∀ (l1 l2 : List Sm) (s : SlSt),
    smOk E lim P d B (l1 ++ l2) s ↔ smOk E lim P d B l1 s ∧ smOk E lim P d B l2 (smRun E l1 s)
  | [], l2, s => by simp [smOk, smRun]
  | a :: l, l2, s => by
      simp only [List.cons_append, smOk, smRun]
      rw [h5_smOk_append l l2 (a.step E s), and_assoc]

theorem h5_smCost_append {E : SmEnv} : ∀ (l1 l2 : List Sm) (s : SlSt),
    smCost E (l1 ++ l2) s = smCost E l1 s + smCost E l2 (smRun E l1 s)
  | [], l2, s => by simp [smCost, smRun]
  | a :: l, l2, s => by
      simp only [List.cons_append, smCost, smRun]
      rw [h5_smCost_append l l2 (a.step E s)]; ring

end

/-- The whole walk block. -/
def h5Walk (dv : ℕ) : List Sm := h5W1 ++ (h5W2 dv ++ (h5W3a ++ h5W3b))

/-- The numeric bounds from the word hypothesis. -/
theorem h5_bounds {S F0 T0 Bw : ℕ} (h : 8*(T0+1)*(S+1)*(F0+1) ≤ Bw) :
    S ≤ Bw ∧ T0 ≤ Bw ∧ F0 ≤ Bw ∧ 8 ≤ Bw ∧ 8*(T0+1) ≤ Bw ∧ 4*(F0+1)*(S+1) ≤ Bw ∧
    4*(T0+1)*(S+1) ≤ Bw ∧ 4*(S+1)*(F0+1) ≤ Bw := by
  have := h5_prod_ge T0 S F0
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩ <;>
    nlinarith [Nat.zero_le T0, Nat.zero_le S, Nat.zero_le F0, Nat.zero_le (T0*S),
      Nat.zero_le (T0*F0), Nat.zero_le (S*F0), Nat.zero_le (T0*S*F0)]

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomK5Walk4` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

/-- The registers `10..14` hold the walk state. -/
def H5Reg (s : SlSt) (a : H5W) : Prop :=
  s.ρ 10 = a.n ∧ s.ρ 11 = a.F ∧ s.ρ 12 = a.off ∧ s.ρ 13 = a.τ ∧ s.ρ 14 = a.pos

/-- The numeric side conditions of the three divisions. -/
theorem h5_nf {S F0 T0 mS Bw n F T1 T2 τ : ℕ} (hF2' : F/2 ≤ F) (h2 : n ≤ S) (hFF : F ≤ F0+1)
    (hF1 : 1 ≤ F) (hm1 : S < 2^mS) (hm2 : 2^mS ≤ 2*(S+1)) (hP : 0 < T1*T2) (hPle : T1*T2 ≤ T0)
    (h5 : τ < n*(T1*T2)) (hlog : 2^(Nat.log 2 (T1+1)+1) ≤ 2*(T1+1))
    (hlog2 : T1 < 2^(Nat.log 2 (T1+1)+1)) (hW : 8*(T0+1)*(S+1)*(F0+1) ≤ Bw)
    (bFS : 4*(F0+1)*(S+1) ≤ Bw) (bTS : 4*(T0+1)*(S+1) ≤ Bw) (bT8 : 8*(T0+1) ≤ Bw)
    (hT1p : 1 ≤ T1) (hT2p : 1 ≤ T2) :
    n*(F/2) < F*2^mS ∧ 2*(F*2^mS) ≤ Bw ∧ mS ≤ Bw ∧ τ < (T1*T2)*2^mS ∧
    2*((T1*T2)*2^mS) ≤ Bw ∧ τ - τ/(T1*T2)*(T1*T2) < T2*2^(Nat.log 2 (T1+1)+1) ∧
    2*(T2*2^(Nat.log 2 (T1+1)+1)) ≤ Bw := by
  have hmod : τ - τ/(T1*T2)*(T1*T2) = τ%(T1*T2) := by
    rw [Nat.mod_def]; rw [Nat.mul_comm]
  have hnm : n < 2^mS := lt_of_le_of_lt h2 hm1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc n*(F/2) ≤ n*F := Nat.mul_le_mul_left n hF2'
      _ < 2^mS*F := Nat.mul_lt_mul_of_pos_right hnm hF1
      _ = F*2^mS := Nat.mul_comm _ _
  · have := Nat.mul_le_mul (show F ≤ F0+1 by omega) hm2
    nlinarith
  · have := Nat.lt_two_pow_self (n := mS)
    nlinarith
  · calc τ < n*(T1*T2) := h5
      _ ≤ 2^mS*(T1*T2) := Nat.mul_le_mul_right _ hnm.le
      _ = (T1*T2)*2^mS := Nat.mul_comm _ _
  · have := Nat.mul_le_mul hPle hm2
    nlinarith
  · rw [hmod]
    have := Nat.mod_lt τ hP
    calc τ%(T1*T2) < T1*T2 := this
      _ ≤ 2^(Nat.log 2 (T1+1)+1)*T2 := Nat.mul_le_mul hlog2.le le_rfl
      _ = T2*2^(Nat.log 2 (T1+1)+1) := Nat.mul_comm _ _
  · have := Nat.mul_le_mul_left T2 hlog
    nlinarith

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h5_walk {dv tc Bw S F0 T0 M mS : ℕ} (hne : tc ≠ dv) (s : SlSt) (hS : Std lim)
    (hdv : P[dv]? = some h2q3sDivBody) (hd : d < lim.depth) (hB : (Bw : ℤ) ≤ lim.word)
    (a : H5W) (hF2 : 2 ≤ a.F) (hI : H5Inv S F0 T0 a) (hR : H5Reg s a)
    (r4 : s.ρ 4 = M) (r7 : s.ρ 7 = mS) (hm1 : S < 2^mS) (hm2 : 2^mS ≤ 2*(S+1))
    (hsp : M+8*F0 ≤ lim.space) (hMB : M+8*F0 ≤ Bw) (hW : 8*(T0+1)*(S+1)*(F0+1) ≤ Bw)
    (hok : h5Ok M s.μ s.r a.n a.F a.off) :
    smOk (h5E dv tc) lim P d Bw (h5Walk dv) s ∧
    (smRun (h5E dv tc) (h5Walk dv) s).μ = s.μ ∧ (smRun (h5E dv tc) (h5Walk dv) s).r = s.r ∧
    (∀ x, x < 10 → (smRun (h5E dv tc) (h5Walk dv) s).ρ x = s.ρ x) ∧
    H5Reg (smRun (h5E dv tc) (h5Walk dv) s) (h2q3gk5Step a) ∧
    smCost (h5E dv tc) (h5Walk dv) s ≤ 80*(mS+1)+40*(Nat.log 2 (T0+1)+2)+500 := by
  obtain ⟨r10, r11, r12, r13, r14⟩ := hR
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hI
  obtain ⟨bS, bT, bF, b8, bT8, bFS, bTS, bSF⟩ := h5_bounds hW
  have hn1 : 1 ≤ a.n := by omega
  have hc := h5_tc_facts (n := a.n) (F := a.F) hF2 hn1
  obtain ⟨w, hw⟩ : ∃ w, w = a.n*(a.F/2)/a.F := ⟨_, rfl⟩
  obtain ⟨T1, hT1⟩ : ∃ T1, T1 = h2q3gTc w (a.F/2) := ⟨_, rfl⟩
  obtain ⟨T2, hT2⟩ : ∃ T2, T2 = h2q3gTc (a.n-w) (a.F-a.F/2) := ⟨_, rfl⟩
  obtain ⟨sg, hs⟩ : ∃ sg, sg = a.τ/(T1*T2) := ⟨_, rfl⟩
  obtain ⟨i1, hi1⟩ : ∃ i1, i1 = a.τ%(T1*T2)/T2 := ⟨_, rfl⟩
  obtain ⟨i2, hi2⟩ : ∃ i2, i2 = a.τ%T2 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = if sg ≤ a.pos then a.pos - sg else a.pos + a.n - sg := ⟨_, rfl⟩
  have hoke := (h5Ok_nt (M := M) (μ := s.μ) (r := s.r) (n := a.n) (F := a.F) (off := a.off)
    (by omega)).1 hok
  obtain ⟨⟨o1, o2, o3, o4, o5⟩, -, -⟩ := hoke
  have ok1 := h5_w1_ok (lim := lim) (P := P) (d := d) (dv := dv) (tc := tc) (Bw := Bw) s a hF2 r11 r12 r4
    (by omega) (by omega) (by omega) (by omega) o1 o2 o3 o4 o5
  have run1 := h5_w1_run (dv := dv) (tc := tc) s a r11 r12 r4 o1 o2 o3 o4 hF2
  simp only [← hw, ← hT1, ← hT2] at hc o1 o2 o4 run1
  obtain ⟨hTe, hT1p, hT2p, hT1le, hT2le⟩ := hc
  have hwn : w ≤ a.n := by
    rw [hw]; exact Nat.div_le_of_le_mul (by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (Nat.div_le_self _ _))
  have hP : 0 < T1*T2 := Nat.mul_pos hT1p hT2p
  have hsn : sg < a.n := by
    rw [hs]; rw [hTe] at h5
    exact (Nat.div_lt_iff_lt_mul hP).mpr (by linarith [Nat.mul_comm a.n (T1*T2)])
  have hqn : q < a.n := by rw [hq]; split_ifs <;> omega
  have hPle : T1*T2 ≤ T0 := by
    have : T1*T2 ≤ h2q3gTc a.n a.F := by rw [hTe]; exact Nat.le_mul_of_pos_left _ hn1
    omega
  have hT1T0 : T1 ≤ T0 := by omega
  have hstep := h2q3gk5_step_eq (a := a) hF2 hw hT1 hT2 hs hi1 hi2 hq
  have hmod : a.τ - a.τ/(T1*T2)*(T1*T2) = a.τ%(T1*T2) := by
    rw [Nat.mod_def]; rw [Nat.mul_comm]
  have hF2' : a.F/2 ≤ a.F := Nat.div_le_self _ _
  have hlog : 2^(Nat.log 2 (T1+1)+1) ≤ 2*(T1+1) := by
    rw [pow_succ]; have := Nat.pow_log_le_self 2 (show T1+1 ≠ 0 by omega); omega
  have hlog2 : T1 < 2^(Nat.log 2 (T1+1)+1) := by
    have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (T1+1); omega
  have hlog3 : Nat.log 2 (T1+1) ≤ T1 := by
    have := Nat.log_lt_self 2 (show T1+1 ≠ 0 by omega) ; omega
  have hnF : a.n*(a.F/2) ≤ S*F0 := Nat.mul_le_mul h2 (by omega)
  -- stage 1
  have hSF0 : S*F0 ≤ Bw := by
    have e : 4*(S+1)*(F0+1) = 4*(S*F0)+4*S+4*F0+4 := by ring
    omega
  obtain ⟨m1μ, m1r, m1ρ, e17, e18, e19, e20⟩ := run1
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = smRun (h5E dv tc) h5W1 s := ⟨_, rfl⟩
  rw [← hs1] at m1μ m1r m1ρ e17 e18 e19 e20
  -- numeric facts for the divisions
  set m1 := Nat.log 2 (T1+1)+1 with hm1d
  obtain ⟨hq1, hw1, hmS, hq2, hw2, hq3, hw3⟩ := h5_nf (S := S) (F0 := F0) (T0 := T0) (mS := mS)
    (Bw := Bw) (n := a.n) (F := a.F) (T1 := T1) (T2 := T2) (τ := a.τ) hF2' h2 (by omega) (by omega)
    hm1 hm2 hP hPle (by rw [← hTe]; exact h5) hlog hlog2 hW bFS bTS bT8 hT1p hT2p
  have hτB : a.τ ≤ Bw := by omega
  have hm1B : m1 ≤ Bw := by omega
  have hnh : a.n*(a.F/2) ≤ Bw := by omega
  have ok2 := h5_w2_ok (lim := lim) (P := P) (d := d) hne s1 hS hdv hd hB ((m1ρ 10 (by omega)).trans r10)
    ((m1ρ 11 (by omega)).trans r11) ((m1ρ 13 (by omega)).trans r13)
    ((m1ρ 7 (by omega)).trans r7) e17 e18 e19 e20 (by omega) hq1 hw1 hmS hnh
    (by omega) hq2 hw2 (by omega) hτB hq3 hw3 hm1B hT2p
  have run2 := h5_w2_run (dv := dv) (tc := tc) hne s1 ((m1ρ 10 (by omega)).trans r10)
    ((m1ρ 11 (by omega)).trans r11) ((m1ρ 13 (by omega)).trans r13)
    ((m1ρ 7 (by omega)).trans r7) e17 e18 e19 e20
  obtain ⟨m2μ, m2r, m2ρ, e21, e22, e23, e24, e25, e26⟩ := run2
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = smRun (h5E dv tc) (h5W2 dv) s1 := ⟨_, rfl⟩
  rw [← hs2] at m2μ m2r m2ρ e21 e22 e23 e24 e25 e26
  have e21' : s2.ρ 21 = w := by rw [e21]; exact hw.symm
  have e23' : s2.ρ 23 = sg := by rw [e23, hs]
  have e25' : s2.ρ 25 = i1 := by rw [e25, hmod, hi1]
  have e26' : s2.ρ 26 = i2 := by
    rw [e26, hmod, hi2]
    have h1 := Nat.mod_def (a.τ%(T1*T2)) T2
    rw [Nat.mul_comm T2] at h1; rw [← h1]
    exact Nat.mod_mod_of_dvd _ (Dvd.intro_left T1 rfl)
  have hB2 : 2*S+2 ≤ Bw := by
    have e : 4*(S+1)*(F0+1) = 4*(S*F0)+4*S+4*F0+4 := by ring
    omega
  have ok3a := h5_w3a_ok (lim := lim) (P := P) (d := d) (dv := dv) (tc := tc) s2
    ((m2ρ 10 (by omega)).trans ((m1ρ 10 (by omega)).trans r10))
    ((m2ρ 14 (by omega)).trans ((m1ρ 14 (by omega)).trans r14)) e23' hsn h1 (show a.pos + a.n ≤ Bw by omega)
  have run3a := h5_w3a_run (dv := dv) (tc := tc) s2
    ((m2ρ 10 (by omega)).trans ((m1ρ 10 (by omega)).trans r10))
    ((m2ρ 14 (by omega)).trans ((m1ρ 14 (by omega)).trans r14)) e23'
  obtain ⟨m3μ, m3r, m3ρ, e27⟩ := run3a
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = smRun (h5E dv tc) h5W3a s2 := ⟨_, rfl⟩
  rw [← hs3] at m3μ m3r m3ρ e27
  have e27' : s3.ρ 27 = q := by rw [e27, hq]
  have g3 : ∀ x, x ≠ 27 → s3.ρ x = s2.ρ x := m3ρ
  have ok3b := h5_w3b_ok (lim := lim) (P := P) (d := d) (dv := dv) (tc := tc) (Bw := Bw) s3
    ((g3 10 (by omega)).trans ((m2ρ 10 (by omega)).trans ((m1ρ 10 (by omega)).trans r10)))
    ((g3 11 (by omega)).trans ((m2ρ 11 (by omega)).trans ((m1ρ 11 (by omega)).trans r11)))
    ((g3 12 (by omega)).trans ((m2ρ 12 (by omega)).trans ((m1ρ 12 (by omega)).trans r12)))
    ((g3 19 (by omega)).trans ((m2ρ 19 (by omega)).trans e19))
    ((g3 21 (by omega)).trans e21') ((g3 25 (by omega)).trans e25')
    ((g3 26 (by omega)).trans e26') e27' hwn (by omega) (by omega) hF2' (by omega) (by omega)
  have run3b := h5_w3b_run (dv := dv) (tc := tc) s3
    ((g3 10 (by omega)).trans ((m2ρ 10 (by omega)).trans ((m1ρ 10 (by omega)).trans r10)))
    ((g3 11 (by omega)).trans ((m2ρ 11 (by omega)).trans ((m1ρ 11 (by omega)).trans r11)))
    ((g3 12 (by omega)).trans ((m2ρ 12 (by omega)).trans ((m1ρ 12 (by omega)).trans r12)))
    ((g3 19 (by omega)).trans ((m2ρ 19 (by omega)).trans e19))
    ((g3 21 (by omega)).trans e21') ((g3 25 (by omega)).trans e25')
    ((g3 26 (by omega)).trans e26') e27'
  obtain ⟨m4μ, m4r, m4ρ, c1, c2⟩ := run3b
  have hrun : smRun (h5E dv tc) (h5Walk dv) s = smRun (h5E dv tc) h5W3b s3 := by
    rw [h5Walk, smRun_append, smRun_append, smRun_append, ← hs1, ← hs2, ← hs3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h5Walk, h5_smOk_append, h5_smOk_append, h5_smOk_append, ← hs1, ← hs2, ← hs3]
    exact ⟨ok1, ok2, ok3a, ok3b⟩
  · rw [hrun, m4μ, m3μ, m2μ, m1μ]
  · rw [hrun, m4r, m3r, m2r, m1r]
  · intro x hx
    rw [hrun, m4ρ x (by omega), g3 x (by omega), m2ρ x (by omega), m1ρ x (by omega)]
  · rw [hrun, hstep]
    by_cases hqw : q < w
    · rw [if_pos hqw]; exact c1 hqw
    · rw [if_neg hqw]; exact c2 hqw
  · rw [h5Walk, h5_smCost_append, h5_smCost_append, h5_smCost_append, ← hs1, ← hs2, ← hs3]
    have hlg : Nat.log 2 (T1+1) ≤ Nat.log 2 (T0+1) := Nat.log_mono_right (by omega)
    have c1 : smCost (h5E dv tc) h5W1 s ≤ 100 := by
      simp [smCost, Sm.cost, Expr.cost, h5W1, Sm.step, slEv, h5E, Function.update_apply, r4, r10, r11, r12]
    have c2 : smCost (h5E dv tc) (h5W2 dv) s1 ≤ 80*(mS+1) + 40*(m1+1) + 100 := by
      simp [smCost, Sm.cost, Expr.cost, h5W2, Sm.step, slEv, h5E, Function.update_apply, hne, hne.symm,
        (m1ρ 10 (by omega)).trans r10, (m1ρ 11 (by omega)).trans r11, (m1ρ 13 (by omega)).trans r13,
        (m1ρ 7 (by omega)).trans r7, e17, e18, e19, e20]
      omega
    have c3 : smCost (h5E dv tc) h5W3a s2 ≤ 100 := by
      simp [smCost, Sm.cost, Expr.cost, h5W3a, Cn.cost]
    have c4 : smCost (h5E dv tc) h5W3b s3 ≤ 200 := by
      simp [smCost, Sm.cost, Expr.cost, h5W3b, Cn.cost]
    have hm1le : m1 ≤ Nat.log 2 (T0+1)+1 := by omega
    omega

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomK5Walk5` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

theorem h5_exists {S F0 T0 : ℕ} : ∀ (F : ℕ) (a : H5W), a.F = F → H5Inv S F0 T0 a →
    ∃ n ≤ a.F, ((h2q3gk5Step^[n]) a).F < 2 := by
  intro F
  induction F using Nat.strong_induction_on with
  | _ F ih =>
    intro a haF hI
    by_cases h : a.F < 2
    · exact ⟨0, by omega, h⟩
    · obtain ⟨hI', hlt⟩ := h5_inv_step (S := S) (F0 := F0) (T0 := T0) (by omega) hI
      obtain ⟨n, hn, hn2⟩ := ih _ (by omega) (h2q3gk5Step a) rfl hI'
      exact ⟨n+1, by omega, by rw [Function.iterate_succ_apply]; exact hn2⟩

theorem h5_inv_iter {S F0 T0 : ℕ} {a : H5W} (hI : H5Inv S F0 T0 a) : ∀ i,
    (∀ j < i, 2 ≤ ((h2q3gk5Step^[j]) a).F) → H5Inv S F0 T0 ((h2q3gk5Step^[i]) a)
  | 0, _ => hI
  | i+1, h => by
      rw [Function.iterate_succ_apply']
      exact (h5_inv_step (h i (by omega)) (h5_inv_iter hI i (fun j hj => h j (by omega)))).1

theorem h5_ok_step {M : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} {a : H5W} (hF2 : 2 ≤ a.F) (hn : 1 ≤ a.n)
    (h : h5Ok M μ r a.n a.F a.off) : h5Ok M μ r (h2q3gk5Step a).n (h2q3gk5Step a).F (h2q3gk5Step a).off := by
  obtain ⟨-, b1, b2⟩ := (h5Ok_nt (M := M) (μ := μ) (r := r) (n := a.n) (F := a.F) (off := a.off)
    (by omega)).1 h
  unfold h2q3gk5Step
  rw [if_neg (by omega)]
  simp only []
  split_ifs <;> first | exact b1 | exact b2

theorem h5_ok_iter {M : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} {S F0 T0 : ℕ} {a : H5W} (hI : H5Inv S F0 T0 a)
    (h : h5Ok M μ r a.n a.F a.off) (i : ℕ) (hlt : ∀ j < i, 2 ≤ ((h2q3gk5Step^[j]) a).F) :
    h5Ok M μ r ((h2q3gk5Step^[i]) a).n ((h2q3gk5Step^[i]) a).F ((h2q3gk5Step^[i]) a).off := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have hI' := h5_inv_iter hI i (fun j hj => hlt j (by omega))
    exact h5_ok_step (hlt i (by omega)) (by obtain ⟨h1, _⟩ := hI'; omega)
      (ih (fun j hj => hlt j (by omega)))

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The while loop of one site: iterate the walk block until `F < 2`. -/
theorem h5_loop {dv tc Bw S F0 T0 M mS : ℕ} (hne : tc ≠ dv) (s : SlSt) (hS : Std lim)
    (hdv : P[dv]? = some h2q3sDivBody) (hd : d < lim.depth) (hB : (Bw : ℤ) ≤ lim.word)
    (a : H5W) (hI : H5Inv S F0 T0 a) (hR : H5Reg s a)
    (r4 : s.ρ 4 = M) (r7 : s.ρ 7 = mS) (hm1 : S < 2^mS) (hm2 : 2^mS ≤ 2*(S+1))
    (hsp : M+8*F0 ≤ lim.space) (hMB : M+8*F0 ≤ Bw) (hW : 8*(T0+1)*(S+1)*(F0+1) ≤ Bw)
    (hok : h5Ok M s.μ s.r a.n a.F a.off) (r0 : Set ℤ) (hr0 : s.r ⊆ r0) :
    IEnds lim P d (.while (k 1 <' v 11) (smStmt (h5Walk dv))) s.σ r0
      ((F0-1)*(4+(80*(mS+1)+40*(Nat.log 2 (T0+1)+2)+500)) + 4)
      (fun σ' r' => ∃ t : SlSt, σ' = t.σ ∧ s.r ⊆ r' ∧ t.μ = s.μ ∧ t.r = s.r ∧
        (∀ x, x < 10 → t.ρ x = s.ρ x) ∧ ∀ K, a.F ≤ K+1 → t.ρ 12 = ((h2q3gk5Step^[K]) a).off) := by
  obtain ⟨n0, hn0, hn0F⟩ := h5_exists (S := S) (F0 := F0) (T0 := T0) a.F a rfl hI
  classical
  have hex : ∃ n, ((h2q3gk5Step^[n]) a).F < 2 := ⟨n0, hn0F⟩
  set n := Nat.find hex with hn
  have hnle : n ≤ a.F := (Nat.find_min' hex hn0F).trans hn0
  have hnF : ((h2q3gk5Step^[n]) a).F < 2 := Nat.find_spec hex
  have hlt : ∀ j < n, 2 ≤ ((h2q3gk5Step^[j]) a).F := fun j hj => by
    have := Nat.find_min hex hj; omega
  have hinv : ∀ i ≤ n, H5Inv S F0 T0 ((h2q3gk5Step^[i]) a) := fun i hi =>
    h5_inv_iter hI i (fun j hj => hlt j (by omega))
  have hF0 : a.F ≤ F0 := by obtain ⟨_, _, _, h4, _⟩ := hI; omega
  let Rel : ℕ → SlSt → Prop := fun i t => H5Reg t ((h2q3gk5Step^[i]) a) ∧ t.μ = s.μ ∧ t.r = s.r ∧
    ∀ x, x < 10 → t.ρ x = s.ρ x
  have key : ∀ i, i ≤ n → ∀ t, Rel i t →
      Rel i t ∧ (i < n → smOk (h5E dv tc) lim P d Bw (h5Walk dv) t ∧
        Rel (i+1) (smRun (h5E dv tc) (h5Walk dv) t) ∧
        smCost (h5E dv tc) (h5Walk dv) t ≤ 80*(mS+1)+40*(Nat.log 2 (T0+1)+2)+500) := by
    intro i hi t ⟨h1, h2, h3, h4⟩
    refine ⟨⟨h1, h2, h3, h4⟩, fun hin => ?_⟩
    have hok' : h5Ok M t.μ t.r ((h2q3gk5Step^[i]) a).n ((h2q3gk5Step^[i]) a).F ((h2q3gk5Step^[i]) a).off := by
      rw [h2, h3]; exact h5_ok_iter hI hok i (fun j hj => hlt j (by omega))
    have := h5_walk (lim := lim) (P := P) (d := d) hne t hS hdv hd hB _ (hlt i hin) (hinv i hi) h1
      ((h4 4 (by omega)).trans r4) ((h4 7 (by omega)).trans r7) hm1 hm2 hsp hMB hW hok'
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := this
    exact ⟨o1, ⟨by rw [Function.iterate_succ_apply']; exact o5, by rw [o2, h2], by rw [o3, h3], fun x hx => (o4 x hx).trans (h4 x hx)⟩, o6⟩
  have hdec : ∀ j ≤ n, ((h2q3gk5Step^[j]) a).F + j ≤ a.F := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      rw [Function.iterate_succ_apply']
      have := (h5_inv_step (hlt j (by omega)) (hinv j (by omega))).2
      omega
  have hn1 : n ≤ a.F - 1 := by
    have := hdec n le_rfl; have := (hinv n le_rfl).2.2.1; omega
  set B0 := 80*(mS+1)+40*(Nat.log 2 (T0+1)+2)+500 with hB0
  have hcc : (k 1 <' v 11).cost = 3 := by simp [Cond.cost, Expr.cost]
  have hcond : ∀ (t : SlSt) (r : Set ℤ), (k 1 <' v 11).Safe lim t.σ ∧
      OracleNativeConditionReads t.σ r (k 1 <' v 11) ∧
      ((k 1 <' v 11).Holds t.σ ↔ 1 < t.ρ 11) := by
    intro t r
    have := Cn.iends_ite (B := Bw) (lim := lim) (r := r) (σ := t.σ) (ρ := t.ρ)
      (Cn.lt (k 1) (v 11)) hB (fun x => rfl) ⟨by simp [slRok]; have := (h5_bounds hW).2.2.2.1; omega, trivial⟩
    exact ⟨this.1, this.2.1, by rw [show (k 1 <' v 11) = (Cn.lt (k 1) (v 11)).cond from rfl, this.2.2]; simp only [Cn.b, slEv]; exact decide_eq_true_iff⟩
  refine (IEnds.while (c := k 1 <' v 11) (s := smStmt (h5Walk dv))
    (Q := fun σ' r' => ∃ t : SlSt, σ' = t.σ ∧ s.r ⊆ r' ∧ t.μ = s.μ ∧ t.r = s.r ∧
        (∀ x, x < 10 → t.ρ x = s.ρ x) ∧ ∀ K, a.F ≤ K+1 → t.ρ 12 = ((h2q3gk5Step^[K]) a).off)
    (fun i σ r => ∃ t, σ = t.σ ∧ s.r ⊆ r ∧ Rel i t) n B0 ⟨s, rfl, hr0, hR, rfl, rfl, fun _ _ => rfl⟩
    ?_ ?_).mono ?_ (fun _ _ h => h)
  · rintro i σ r hi ⟨t, rfl, hr, hRel⟩
    obtain ⟨hRel', hk⟩ := key i hi.le t hRel
    obtain ⟨hok1, hRel2, hcost⟩ := hk hi
    obtain ⟨hs1, hrd, hh⟩ := hcond t _
    refine ⟨hs1, hh.2 (by have := hlt i hi; rw [hRel.1.2.1]; omega), hrd, ?_⟩
    refine (smIEnds (h5E dv tc) hB (h5Walk dv) t r (by rw [hRel.2.2.1]; exact hr) hok1).mono hcost ?_
    rintro σ' r' ⟨rfl, hr'⟩
    refine ⟨_, rfl, ?_, hRel2⟩
    rw [← hRel2.2.2.1]; exact hr'
  · rintro σ r ⟨t, rfl, hr, hRel⟩
    obtain ⟨hs1, hrd, hh⟩ := hcond t _
    refine ⟨hs1, fun hc => ?_, hrd, t, rfl, hr, hRel.2.1, hRel.2.2.1, hRel.2.2.2, fun K hK => ?_⟩
    · have := (hh.1 hc); rw [hRel.1.2.1] at this; omega
    · rw [hRel.1.2.2.1]
      obtain ⟨j, hj⟩ : ∃ j, K = j + n := ⟨K-n, by omega⟩
      rw [hj, Function.iterate_add_apply, h2q3gk5_iter_small hnF]
  · rw [hcc]
    have : n*(3+1+B0) ≤ (F0-1)*(4+B0) := Nat.mul_le_mul (by omega) (by omega)
    exact Nat.add_le_add (by simpa [Nat.add_comm] using this) le_rfl

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomK5Site` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

/-- Start of the walk of site `i`. -/
def h5Pre : List Sm := [.set 10 (v 0), .set 11 (v 1), .set 12 (k 0), .set 13 (v 2), .set 14 (v 8)]

/-- Store the result of the site. -/
def h5Post : List Sm := [.st (v 3 +' v 8) (v 12)]

/-- The body of the per-site loop. -/
def h5SiteBody (dv : ℕ) : Stmt :=
  smStmt h5Pre ;; (.while (k 1 <' v 11) (smStmt (h5Walk dv)) ;; smStmt h5Post)

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h5_site {dv tc Bw S F T0 M mS out τ i : ℕ} (hne : tc ≠ dv) (s : SlSt) (hS : Std lim)
    (hdv : P[dv]? = some h2q3sDivBody) (hd : d < lim.depth) (hB : (Bw : ℤ) ≤ lim.word)
    (q0 : s.ρ 0 = S) (q1 : s.ρ 1 = F) (q2 : s.ρ 2 = τ) (q3 : s.ρ 3 = out) (q4 : s.ρ 4 = M)
    (q7 : s.ρ 7 = mS) (q8 : s.ρ 8 = i) (hi : i < S) (hF1 : 1 ≤ F) (hτ : τ < h2q3gTc S F)
    (hT0 : h2q3gTc S F ≤ T0) (hm1 : S < 2^mS) (hm2 : 2^mS ≤ 2*(S+1))
    (hsp : M+8*F ≤ lim.space) (hMB : M+8*F ≤ Bw) (hW : 8*(T0+1)*(S+1)*(F+1) ≤ Bw)
    (hok : h5Ok M s.μ s.r S F 0) (hout : out+S ≤ Bw) (hos : out+S ≤ lim.space)
    (r0 : Set ℤ) (hr0 : s.r ⊆ r0) :
    IEnds lim P d (h5SiteBody dv) s.σ r0
      (40 + ((F-1)*(4+(80*(mS+1)+40*(Nat.log 2 (T0+1)+2)+500)) + 4))
      (fun σ' r' => ∃ t : SlSt, σ' = t.σ ∧ insert ((out+i : ℕ) : ℤ) s.r ⊆ r' ∧
        t.μ = Function.update s.μ (out+i) ((h2q3gRow F S τ i : ℕ) : ℤ) ∧
        t.r = insert ((out+i : ℕ) : ℤ) s.r ∧ ∀ x, x < 10 → t.ρ x = s.ρ x) := by
  obtain ⟨bS, bT, bF, b8, bT8, bFS, bTS, bSF⟩ := h5_bounds hW
  have hpre : smOk (h5E dv tc) lim P d Bw h5Pre s := by
    simp [smOk, Sm.ok, Sm.step, slRok, h5Pre]
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = smRun (h5E dv tc) h5Pre s := ⟨_, rfl⟩
  have e1 : ∀ x, x < 10 → s1.ρ x = s.ρ x := by
    intro x hx; rw [hs1]
    refine smRun_ρ_ne (h5E dv tc) h5Pre s (fun b hb => ?_)
    simp [h5Pre] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl <;> simp [Sm.dest] <;> omega
  have e1m : s1.μ = s.μ := by rw [hs1]; simp [smRun, Sm.step, h5Pre]
  have e1r : s1.r = s.r := by rw [hs1]; simp [smRun, Sm.step, h5Pre]
  have e1v : s1.ρ 10 = S ∧ s1.ρ 11 = F ∧ s1.ρ 12 = 0 ∧ s1.ρ 13 = τ ∧ s1.ρ 14 = i := by
    rw [hs1]; simp [smRun, Sm.step, slEv, h5Pre, Function.update_apply, q0, q1, q2, q8]
  have hI : H5Inv S F T0 ⟨S, F, 0, τ, i⟩ := ⟨hi, le_rfl, hF1, by simp, hτ, hT0⟩
  have hpc : smCost (h5E dv tc) h5Pre s ≤ 30 := by simp [smCost, Sm.cost, Expr.cost, h5Pre]
  refine IEnds.seq _ (smIEnds (h5E dv tc) hB h5Pre s r0 hr0 hpre) ?_ (by omega)
  rintro σ1 r1 ⟨rfl, hr1⟩
  rw [← hs1] at hr1 ⊢
  have hloop := h5_loop (lim := lim) (P := P) (d := d) (dv := dv) (tc := tc) (Bw := Bw) (S := S)
    (F0 := F) (T0 := T0) (M := M) (mS := mS) hne s1 hS hdv hd hB ⟨S, F, 0, τ, i⟩ hI e1v
    ((e1 4 (by omega)).trans q4) ((e1 7 (by omega)).trans q7) hm1 hm2 hsp hMB hW
    (by rw [e1m, e1r]; exact hok) r1 hr1
  refine IEnds.seq _ hloop ?_ (by omega)
  rintro σ2 r2 ⟨t, rfl, hr2, tμ, tr, tρ, tK⟩
  have hτ' : τ < (h2q3gFam F S).length := by rw [h2q3gFam_length]; exact hτ
  have hrow := h2q3gk5_row_final F S τ i (F-1) hF1 (by omega) hi hτ'
  have t12 := tK (F-1) (by simp; omega)
  have t12' : t.ρ 12 = h2q3gRow F S τ i := t12.trans hrow.symm
  have t3 : t.ρ 3 = out := (tρ 3 (by omega)).trans ((e1 3 (by omega)).trans q3)
  have t8 : t.ρ 8 = i := (tρ 8 (by omega)).trans ((e1 8 (by omega)).trans q8)
  have hpost : smOk (h5E dv tc) lim P d Bw h5Post t := by
    simp [smOk, Sm.ok, Sm.step, slRok, slEv, h5Post, t3, t8]
    omega
  refine (smIEnds (h5E dv tc) hB h5Post t r2 (by rw [tr]; exact hr2) hpost).mono (by simp [smCost, Sm.cost, Expr.cost, h5Post]; omega) ?_
  rintro σ' r' ⟨rfl, hr'⟩
  refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
  · have := hr'
    simp [smRun, Sm.step, h5Post, slEv, t3, t8, tr, e1r] at this ⊢
    exact this
  · simp [smRun, Sm.step, h5Post, slEv, t3, t8, tμ, e1m, t12']
  · simp [smRun, Sm.step, h5Post, slEv, t3, t8, tr, e1r]
  · intro x hx
    simp [smRun, Sm.step, h5Post, tρ x hx, e1 x hx]

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomK5Sites` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

/-- The time of one site. -/
def h5SiteT (mS F T0 : ℕ) : ℕ :=
  40 + ((F-1)*(4+(80*(mS+1)+40*(Nat.log 2 (T0+1)+2)+500)) + 4)

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The loop over the sites. -/
theorem h5_sites {dv tc Bw S F T0 M mS out τ : ℕ} (hne : tc ≠ dv) (t0 : SlSt) (hS : Std lim)
    (hdv : P[dv]? = some h2q3sDivBody) (hd : d < lim.depth) (hB : (Bw : ℤ) ≤ lim.word)
    (q0 : t0.ρ 0 = S) (q1 : t0.ρ 1 = F) (q2 : t0.ρ 2 = τ) (q3 : t0.ρ 3 = out) (q4 : t0.ρ 4 = M)
    (q7 : t0.ρ 7 = mS) (hF1 : 1 ≤ F) (hτ : τ < h2q3gTc S F)
    (hT0 : h2q3gTc S F ≤ T0) (hm1 : S < 2^mS) (hm2 : 2^mS ≤ 2*(S+1))
    (hsp : M+8*F ≤ lim.space) (hMB : M+8*F ≤ Bw) (hW : 8*(T0+1)*(S+1)*(F+1) ≤ Bw)
    (hok : h5Ok M t0.μ t0.r S F 0) (hoM : out+S ≤ M) (hout : out+S ≤ Bw) (hos : out+S ≤ lim.space)
    (r0 : Set ℤ) (hr0 : t0.r ⊆ r0) :
    IEnds lim P d (.for 8 (v 0) (h5SiteBody dv)) t0.σ r0 (S*(h5SiteT mS F T0+8)+6)
      (fun σ' r' => ∃ t : SlSt, σ' = t.σ ∧ t.r ⊆ r' ∧ t0.r ⊆ t.r ∧
        (∀ i < S, ((out+i : ℕ) : ℤ) ∈ t.r ∧ t.μ (out+i) = ((h2q3gRow F S τ i : ℕ) : ℤ)) ∧
        ∀ y, (y < out ∨ out+S ≤ y) → t.μ y = t0.μ y) := by
  obtain ⟨bS, bT, bF, b8, bT8, bFS, bTS, bSF⟩ := h5_bounds hW
  let Pj : ℕ → SlSt → Prop := fun j t => t.ρ 0 = S ∧ t.ρ 1 = F ∧ t.ρ 2 = τ ∧ t.ρ 3 = out ∧
    t.ρ 4 = M ∧ t.ρ 7 = mS ∧ t0.r ⊆ t.r ∧ (∀ y, (y < out ∨ out+j ≤ y) → t.μ y = t0.μ y) ∧
    ∀ i < j, ((out+i : ℕ) : ℤ) ∈ t.r ∧ t.μ (out+i) = ((h2q3gRow F S τ i : ℕ) : ℤ)
  have hc : ((Expr.cost (v 0)) : ℕ) = 1 := by simp [Expr.cost]
  refine IEnds.forVar (hi := v 0) (fun j σ r => ∃ t : SlSt, σ = t.σ ∧ t.r ⊆ r ∧ Pj j t) S
    (fun _ => h5SiteT mS F T0) ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨{ t0 with ρ := Function.update t0.ρ 8 0 }, ?_, hr0, ?_⟩
    · simp only [SlSt.σ]; congr 1; funext y; by_cases h : y = 8 <;> simp [Function.update_apply, h]
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, le_rfl, fun y _ => rfl, fun i hi => absurd hi (by omega)⟩ <;>
        simp [Function.update_apply, q0, q1, q2, q3, q4, q7]
  · rintro j σ r hj hcnt ⟨t, rfl, htr, p0, p1, p2, p3, p4, p7, p5, p6, p8⟩
    have t8 : t.ρ 8 = j := by simpa [SlSt.σ] using hcnt
    have hokt : h5Ok M t.μ t.r S F 0 :=
      h5Ok_congr F M S 0 t0.μ t.μ t0.r t.r p5 (fun y h1 h2 => p6 y (Or.inr (by omega))) hok
    have hsite := h5_site (lim := lim) (P := P) (d := d) (dv := dv) (tc := tc) (Bw := Bw) (S := S)
      (F := F) (T0 := T0) (M := M) (mS := mS) (out := out) (τ := τ) (i := j) hne t hS hdv hd hB
      p0 p1 p2 p3 p4 p7 t8 hj hF1 hτ hT0 hm1 hm2 hsp hMB hW hokt hout hos r htr
    refine hsite.mono (by unfold h5SiteT; omega) ?_
    rintro σ' r' ⟨t', rfl, hr', tμ, tr, tρ⟩
    refine ⟨?_, { t' with ρ := Function.update t'.ρ 8 (j+1) }, ?_, ?_, ?_⟩
    · simpa [SlSt.σ, tρ 8 (by omega), t8] using rfl
    · simp only [SlSt.σ]; congr 1; funext y; by_cases h : y = 8 <;> simp [Function.update_apply, h]
    · show t'.r ⊆ r'; rw [tr]; exact hr'
    · refine ⟨by simp [Function.update_apply, tρ 0 (by omega), p0], by simp [Function.update_apply, tρ 1 (by omega), p1],
        by simp [Function.update_apply, tρ 2 (by omega), p2], by simp [Function.update_apply, tρ 3 (by omega), p3],
        by simp [Function.update_apply, tρ 4 (by omega), p4], by simp [Function.update_apply, tρ 7 (by omega), p7],
        ?_, ?_, ?_⟩
      · simp only []; rw [tr]; exact p5.trans (Set.subset_insert _ _)
      · intro y hy
        simp only []; rw [tμ, Function.update_apply, if_neg (by omega)]
        exact p6 y (by omega)
      · intro i hi
        simp only []
        rw [tr, tμ]
        by_cases hij : i = j
        · subst hij; simp
        · refine ⟨Set.mem_insert_of_mem _ (p8 i (by omega)).1, ?_⟩
          rw [Function.update_apply, if_neg (by omega)]; exact (p8 i (by omega)).2
  · rintro σ r hσ ⟨t, rfl, htr, p0, p1, p2, p3, p4, p7, p5, p6, p8⟩
    exact ⟨t, rfl, htr, p5, p8, fun y hy => p6 y hy⟩
  · rintro j σ r hj hcnt ⟨t, rfl, htr, p0, p1, p2, p3, p4, p7, p5, p6, p8⟩
    have := slEsr (r := r) (lim := lim) (σ := t.σ) (ρ := t.ρ) (B := Bw) (fun x => rfl) hB (v 0) trivial
    simp only [slEv, p0] at this
    exact this
  · have : (S : ℤ) ≤ lim.word := le_trans (by exact_mod_cast bS) hB
    exact this
  · rw [Finset.sum_const, Finset.card_range, hc]
    simp only [smul_eq_mul]
    nlinarith

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomK5Top` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

/-- The row body for `S ≥ 1`: `mS`, the memo (`tcm`), then the sites. -/
def h5RowRest (dv tc : ℕ) : Stmt :=
  h2q3gkLog 5 6 0 ;; (smStmt [.set 7 (v 6 +' k 1), .call tc [v 0, v 1, k 0, v 4, v 7] 9] ;;
    .for 8 (v 0) (h5SiteBody dv))

/-- The row body. -/
def h5RowBody (dv tc : ℕ) : Stmt := .ite (v 0 <' k 1) .skip (h5RowRest dv tc)

/-- The clock of the row body. -/
def h5RowT (S F : ℕ) : ℕ :=
  100 + 20*Nat.log 2 (S+1) + h2q3gkV (h5Y (Nat.log 2 S + 1) S F) F +
    S*(h5SiteT (Nat.log 2 S + 1) F (h2q3gTc S F) + 8) + 6

/-- The postcondition of the row. -/
def H5RowPost (S F τ out w : ℕ) (μ μ' : ℕ → ℤ) (live r' : Set ℤ) : Prop :=
  SameOn (fun y => (y < out ∨ out+S ≤ y) ∧ (y < w ∨ w+h2q3gRowWs S F ≤ y)) μ μ' ∧ live ⊆ r' ∧
    oracleLightDenseSpan r' out S ∧ ∀ i < S, μ' (out+i) = (h2q3gRow F S τ i : ℤ)

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h5_row_big {dv tc : ℕ} (hne : tc ≠ dv) (hdv : P[dv]? = some h2q3sDivBody)
    (htc : P[tc]? = some (h5Body dv tc)) (hS : Std lim)
    (S F τ out w : ℕ) (μ : ℕ → ℤ) (live : Set ℤ) (hd : d+8+F ≤ lim.depth) (hS1 : 1 ≤ S)
    (hF1 : 1 ≤ F) (hτ : τ < h2q3gTc S F)
    (hw : ((8*(h2q3gTc S F+1)*(S+1)*(F+1) : ℕ) : ℤ) ≤ lim.word) (hos : out+S ≤ w)
    (hsp : w+h2q3gRowWs S F ≤ lim.space) :
    IEnds lim P d (h5RowRest dv tc) ⟨frame [(S : ℤ),(F : ℤ),(τ : ℤ),(out : ℤ),(w : ℤ)], μ⟩ live
      (h5RowT S F - 4)
      fun σ' r' => H5RowPost S F τ out w μ σ'.mem live r' := by
  have h100 := hS.const_le
  have hsw := hS.space_le
  obtain ⟨Bw, hBwdef⟩ : ∃ Bw, Bw = lim.word.toNat := ⟨_, rfl⟩
  have hwd0 : (0 : ℤ) ≤ lim.word := by linarith
  have hwB : (Bw : ℤ) ≤ lim.word := by rw [hBwdef]; exact le_of_eq (Int.toNat_of_nonneg hwd0)
  have hwn : 8*(h2q3gTc S F+1)*(S+1)*(F+1) ≤ Bw := by
    have : ((8*(h2q3gTc S F+1)*(S+1)*(F+1) : ℕ) : ℤ) ≤ Bw := by
      rw [hBwdef, Int.toNat_of_nonneg hwd0]; exact hw
    exact_mod_cast this
  have hspB : ∀ z : ℕ, z ≤ lim.space → z ≤ Bw := fun z hz => by
    have : ((z : ℕ) : ℤ) ≤ Bw := by
      rw [hBwdef, Int.toNat_of_nonneg hwd0]; exact le_trans (by exact_mod_cast hz) hsw
    exact_mod_cast this
  obtain ⟨bS, bT, bF, b8, bT8, bFS, bTS, bSF⟩ := h5_bounds hwn
  have h2S : 2*S+2 ≤ Bw := le_trans (by nlinarith) bSF
  have hRW : 8*(F+1) ≤ h2q3gRowWs S F := by
    unfold h2q3gRowWs
    have : 4*(S+1)*(F+1) ≥ 8*(F+1) := by nlinarith
    omega
  set s0 : SlSt := ⟨fun x => if x = 0 then S else if x = 1 then F else if x = 2 then τ
    else if x = 3 then out else if x = 4 then w else 0, μ, live⟩ with hs0
  have hfr : (⟨frame [(S : ℤ),(F : ℤ),(τ : ℤ),(out : ℤ),(w : ℤ)], μ⟩ : State) = s0.σ := by
    simp only [SlSt.σ, hs0, State.mk.injEq, and_true]
    funext x; rcases x with _ | _ | _ | _ | _ | x <;> simp [frame]
  rw [hfr]
  have hw1 : ((2*S+2 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h2S) hwB
  have hl1 := h2q3gkLog_iends (P := P) (d := d) s0 (pw := 5) (lg := 6) (t := 0) (N := S)
    (by omega) (by omega) (by omega) (by simp [hs0]) hS1 hw1
  set s1 := h2q3gkLogSt s0 5 6 S with hs1
  have a0 : s1.ρ 0 = S := by simp [hs1, h2q3gkLogSt, hs0, Function.update_apply]
  have a1 : s1.ρ 1 = F := by simp [hs1, h2q3gkLogSt, hs0, Function.update_apply]
  have a2 : s1.ρ 2 = τ := by simp [hs1, h2q3gkLogSt, hs0, Function.update_apply]
  have a3 : s1.ρ 3 = out := by simp [hs1, h2q3gkLogSt, hs0, Function.update_apply]
  have a4 : s1.ρ 4 = w := by simp [hs1, h2q3gkLogSt, hs0, Function.update_apply]
  have a6 : s1.ρ 6 = Nat.log 2 S := by simp [hs1, h2q3gkLogSt]
  have m1 : s1.μ = μ := by simp [hs1, h2q3gkLogSt, hs0]
  have r1 : s1.r = live := by simp [hs1, h2q3gkLogSt, hs0]
  obtain ⟨mS, hmS⟩ : ∃ mS, mS = Nat.log 2 S + 1 := ⟨_, rfl⟩
  have hm1 : S < 2^mS := by rw [hmS]; exact Nat.lt_pow_succ_log_self (by norm_num) S
  have hm2 : 2^mS ≤ 2*(S+1) := by
    rw [hmS, pow_succ]; have := Nat.pow_log_le_self 2 (show S ≠ 0 by omega); omega
  have hsp8 : w+8*F ≤ lim.space := by omega
  have hmSB : mS ≤ Bw := by
    have := Nat.lt_two_pow_self (n := mS); omega
  have hok2 : smOk (h5E dv tc) lim P d Bw [.set 7 (v 6 +' k 1), .call tc [v 0, v 1, k 0, v 4, v 7] 9] s1 := by
    have hcast : ((Nat.log 2 S : ℤ) + 1) = (mS : ℤ) := by rw [hmS]; push_cast; ring
    have hlg : Nat.log 2 S + 1 = mS := hmS.symm
    simp [smOk, Sm.ok, Sm.step, slRok, slEv, Function.update_apply, a0, a1, a4, a6, h5E, hne, hne.symm,
      hcast, hlg]
    refine ⟨⟨by omega, by omega⟩, by omega, h5Live_sub F w S 0 s1.r, fun r0 hr0 => ?_⟩
    have hm := h5_meets (lim := lim) (P := P) hne hdv htc hS F hF1 S 0 w mS S (d+1) s1.μ r0
      (by omega) le_rfl hm1 hm2 (by omega) hw
    refine hm.mono le_rfl ?_
    rintro ret μ' r' ⟨h1, h2, h3⟩
    exact ⟨h1, h2, (h5Live_mono F w S 0 _ _ hr0).trans h3⟩
  have hT : h5RowT S F = 100 + 20*Nat.log 2 (S+1) + h2q3gkV (h5Y mS S F) F +
      S*(h5SiteT mS F (h2q3gTc S F) + 8) + 6 := by unfold h5RowT; rw [← hmS]
  have hlgm : Nat.log 2 S ≤ Nat.log 2 (S+1) := Nat.log_mono_right (by omega)
  have hcost : smCost (h5E dv tc) [.set 7 (v 6 +' k 1), .call tc [v 0, v 1, k 0, v 4, v 7] 9] s1 ≤
      h2q3gkV (h5Y mS S F) F + 20 := by
    have hlg : Nat.log 2 S + 1 = mS := hmS.symm
    simp [smCost, Sm.cost, Expr.cost, h5E, Sm.step, slEv, Function.update_apply, hne, hne.symm,
      a0, a1, a4, a6, hlg]
    omega
  refine IEnds.seq _ hl1 ?_ (by omega)
  rintro σ' r' ⟨rfl, hr0⟩
  refine IEnds.seq _ (smIEnds (h5E dv tc) hwB _ s1 r' (by rw [hr0, r1]) hok2) ?_ (by omega)
  rintro σ' r' ⟨rfl, hr'⟩
  set s2 := smRun (h5E dv tc) [.set 7 (v 6 +' k 1), .call tc [v 0, v 1, k 0, v 4, v 7] 9] s1 with hs2
  have hlg : Nat.log 2 S + 1 = mS := hmS.symm
  have b0 : s2.ρ 0 = S := by
    simp [hs2, smRun, Sm.step, slEv, h5E, Function.update_apply, a0, a1, a4, a6, hne.symm]
  have b1 : s2.ρ 1 = F := by
    simp [hs2, smRun, Sm.step, slEv, h5E, Function.update_apply, a1, a6, hne.symm]
  have b2 : s2.ρ 2 = τ := by
    simp [hs2, smRun, Sm.step, slEv, h5E, Function.update_apply, a2, a6, hne.symm]
  have b3 : s2.ρ 3 = out := by
    simp [hs2, smRun, Sm.step, slEv, h5E, Function.update_apply, a3, a6, hne.symm]
  have b4 : s2.ρ 4 = w := by
    simp [hs2, smRun, Sm.step, slEv, h5E, Function.update_apply, a4, a6, hne.symm]
  have b7 : s2.ρ 7 = mS := by
    simp [hs2, smRun, Sm.step, slEv, h5E, Function.update_apply, a6, hlg]
  have m2 : s2.μ = h5Fill w S F 0 μ := by
    simp [hs2, smRun, Sm.step, slEv, h5E, Function.update_apply, a0, a1, a4, a6, hne.symm, m1]
  have hr2 : s2.r = h5Live w S F 0 live := by
    simp [hs2, smRun, Sm.step, slEv, h5E, Function.update_apply, a0, a1, a4, a6, hne.symm, r1]
  set t0 : SlSt := ⟨s2.ρ, s2.μ, r'⟩ with ht0
  have hok : h5Ok w t0.μ t0.r S F 0 := by
    have := h5Ok_fill F w S 0 μ live
    refine h5Ok_congr F w S 0 _ _ _ _ ?_ (fun y _ _ => by simp [ht0, m2]) this
    rw [← hr2]; exact hr'
  have hsites := h5_sites (lim := lim) (P := P) (d := d) (dv := dv) (tc := tc) (Bw := Bw) (S := S)
    (F := F) (T0 := h2q3gTc S F) (M := w) (mS := mS) (out := out) (τ := τ) hne t0 hS hdv
    (by omega) hwB b0 b1 b2 b3 b4 b7 hF1 hτ le_rfl hm1 hm2 hsp8 (hspB _ hsp8) hwn hok hos
    (hspB _ (by omega)) (by omega) r' le_rfl
  refine hsites.mono (by rw [hT]; unfold h5SiteT; omega) ?_
  rintro σ' r'' ⟨t, rfl, htr, hr0t, hrows, hfr⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b hb
    show t.μ b = μ b
    rw [hfr b hb.1, show t0.μ b = h5Fill w S F 0 μ b by simp [ht0, m2]]
    refine h5Fill_frame F w S 0 μ b ?_
    rcases hb.2 with h | h
    · left; omega
    · right; omega
  · refine (h5Live_sub F w S 0 live).trans ?_
    rw [← hr2]
    exact hr'.trans' (Set.Subset.refl _) |>.trans (hr0t.trans htr) |>.trans' (Set.Subset.refl _)
  · intro i hi0 hiS
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = (j : ℤ) := ⟨i.toNat, by omega⟩
    have := (hrows j (by omega)).1
    exact htr (by simpa using this)
  · intro i hi
    exact (hrows i hi).2

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomK5Fin` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

theorem h5_cost_arith (F S l mS V lg : ℕ) (hF : 1 ≤ F) (h2 : 2 ≤ F → mS ≤ l+1) (hmS : mS ≤ S+1)
    (hlg : lg ≤ S+1) (hV : V ≤ 1000*(F+1)*(mS+l+2)) :
    100 + 20*lg + V + S*(40 + ((F-1)*(4+(80*(mS+1)+40*(l+2)+500)) + 4) + 8) + 6 ≤
      3000*((F+1)*(S+1)*(l+2)) := by
  have hP : 1 ≤ (F+1)*(S+1)*(l+2) := by
    have : 1 ≤ (F+1)*(S+1) := Nat.mul_pos (by omega) (by omega)
    exact Nat.mul_pos this (by omega)
  have hA : (F-1)*(4+(80*(mS+1)+40*(l+2)+500)) ≤ F*(1000*(l+2)) := by
    by_cases h1 : F = 1
    · subst h1; simp
    · have := h2 (by omega)
      have h3 : 4+(80*(mS+1)+40*(l+2)+500) ≤ 1000*(l+2) := by omega
      exact Nat.mul_le_mul (by omega) h3
  have hB : S*(40 + ((F-1)*(4+(80*(mS+1)+40*(l+2)+500)) + 4) + 8) ≤ S*(52 + F*(1000*(l+2))) :=
    Nat.mul_le_mul_left _ (by omega)
  have hC : V ≤ 1500*((F+1)*(S+1)*(l+2)) := by
    have : mS+l+2 ≤ (S+1)*(l+3) := by nlinarith
    calc V ≤ 1000*(F+1)*(mS+l+2) := hV
      _ ≤ 1000*(F+1)*((S+1)*(l+3)) := Nat.mul_le_mul_left _ this
      _ ≤ 1500*((F+1)*(S+1)*(l+2)) := by nlinarith [Nat.zero_le ((F+1)*(S+1)), Nat.zero_le ((F+1)*(S+1)*l)]
  have hD : S*(52 + F*(1000*(l+2))) ≤ 1100*((F+1)*(S+1)*(l+2)) := by
    nlinarith [Nat.zero_le (S*F*l), Nat.zero_le (S*F), Nat.zero_le (S*l), Nat.zero_le (F*l), Nat.zero_le (S*F*(l+2))]
  have hE : 20*lg ≤ 20*((F+1)*(S+1)*(l+2)) := by
    have : S+1 ≤ (F+1)*(S+1)*(l+2) := by nlinarith [Nat.zero_le (F*(S+1)), Nat.zero_le ((F+1)*(S+1)*l)]
    omega
  linarith

theorem h5_row_cost {S F : ℕ} (hS : 1 ≤ S) (hF : 1 ≤ F) :
    h5RowT S F ≤ 3000*h2q3gRowTime S F (h2q3gTc S F) := by
  unfold h5RowT h5SiteT h2q3gRowTime
  refine h5_cost_arith F S (Nat.log 2 (h2q3gTc S F + 1)) (Nat.log 2 S + 1) _
    (Nat.log 2 (S+1)) hF ?_ ?_ ?_ ?_
  · intro h2
    have hT : S ≤ h2q3gTc S F := by
      have := h5_tc_facts (n := S) (F := F) h2 hS
      rw [this.1]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos this.2.1 this.2.2.1)
    have := Nat.log_mono_right (b := 2) (show S ≤ h2q3gTc S F + 1 by omega)
    omega
  · have := Nat.log_le_self 2 S; omega
  · have := Nat.log_le_self 2 (S+1); omega
  · refine (h2q3gkV_le _ _).trans (le_of_eq ?_)
    unfold h5Y
    ring

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomK5Part` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h5_row_meets {dv tc : ℕ} (hne : tc ≠ dv) (hdv : P[dv]? = some h2q3sDivBody)
    (htc : P[tc]? = some (h5Body dv tc)) (hS : Std lim)
    (S F τ out w : ℕ) (μ : ℕ → ℤ) (live : Set ℤ) (hd : d+8+F ≤ lim.depth)
    (hF1 : 1 ≤ F) (hτ : τ < h2q3gTc S F)
    (hw : ((8*(h2q3gTc S F+1)*(S+1)*(F+1) : ℕ) : ℤ) ≤ lim.word) (hos : out+S ≤ w)
    (hsp : w+h2q3gRowWs S F ≤ lim.space) :
    IEnds lim P d (h5RowBody dv tc) ⟨frame [(S : ℤ),(F : ℤ),(τ : ℤ),(out : ℤ),(w : ℤ)], μ⟩ live
      (3000*h2q3gRowTime S F (h2q3gTc S F))
      fun σ' r' => H5RowPost S F τ out w μ σ'.mem live r' := by
  have h100 := hS.const_le
  have hRT : 4 ≤ 3000*h2q3gRowTime S F (h2q3gTc S F) := by
    unfold h2q3gRowTime
    have : 1 ≤ (F+1)*(S+1) := Nat.mul_pos (by omega) (by omega)
    nlinarith [Nat.zero_le ((F+1)*(S+1)*Nat.log 2 (h2q3gTc S F + 1))]
  unfold h5RowBody
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, frame]; linarith) ⟨reads_reg rfl, reads_reg rfl⟩
    ?_ ?_ (by simp [Cond.cost, Expr.cost]; omega)
  · intro hlt
    have hS0 : S = 0 := by simp [Cond.Holds, Expr.val, frame] at hlt; omega
    subst hS0
    refine IEnds.skip ⟨fun b _ => rfl, subset_rfl, ?_, fun i hi => absurd hi (by omega)⟩
    intro i hi0 hi1; simp at hi1; omega
  · intro hge
    have hS1 : 1 ≤ S := by
      by_contra h; apply hge
      simp [Cond.Holds, Expr.val, frame]; omega
    refine (h5_row_big hne hdv htc hS S F τ out w μ live hd hS1 hF1 hτ hw hos hsp).mono ?_
      (fun _ _ h => h)
    have := h5_row_cost hS1 hF1
    have hc : (v 0 <' k 1).cost = 3 := by simp [Cond.cost, Expr.cost]
    rw [hc]; omega

end

def h2q3gk5Part : H2Q3GPart 1 (fun A _ => A.row) (fun A P => H2Q3GDivSpec A P)
    (H2Q3GRowSpec 3000) where
  lib A := [h5RowBody A.div (A.row+1), h5Body A.div (A.row+1)]
  len := 2
  hlen _ := rfl
  ent := ![0]
  spec := by
    intro A P base hown hinst hdiv lim d S F τ out w μ live hS hd hF1 hτ hw hos hsp
    have hA : A.row = base := by simpa using hown 0
    have hP0 : P[A.row]? = some (h5RowBody A.div (A.row+1)) := by
      have h0 := hinst 0 (by simp)
      simp at h0
      rw [← hA] at h0
      exact h0
    have hP1 : P[A.row+1]? = some (h5Body A.div (A.row+1)) := by
      have h0 := hinst 1 (by simp)
      simp at h0
      rw [← hA] at h0
      exact h0
    have hne : A.row+1 ≠ A.div := by
      intro h
      rw [h, hdiv] at hP1
      have := Option.some.inj hP1
      unfold h5Body h2q3sDivBody at this
      cases this
    rw [h2q3gFam_length] at hτ hw ⊢
    refine ⟨_, hP0, (h5_row_meets hne hdiv hP1 hS S F τ out w μ live (by omega) hF1 hτ
      (by exact_mod_cast hw) hos hsp).mono le_rfl ?_⟩
    intro σ' r' h
    exact h

/-- (G5, L) -/
theorem h2q3g_p5_row_done : type_of% @h2q3g_p5_row := ⟨3000, ⟨h2q3gk5Part⟩⟩

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomKCost3` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, geometry cost: the regular-set bound
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

private theorem gkc_e (A V : ℝ) (m : ℕ) :
    100002*(A*(22*V)^(m+1))^5 = 100002*(A*22^(m+1))^5*V^(5*(m+1)) := by ring

private theorem gkc_f (A V reqs : ℝ) (m : ℕ) :
    100002*(A*22^(m+1))^5*V^(5*(m+1))*(2*(reqs*(25*V))) =
      100002*(A*22^(m+1))^5*2*25*V^(5*(m+1)+1)*reqs := by ring

theorem h2q3gkco_cost (C : MixCert) (F₀ : ℕ) : ∃ K₁ N₀ : ℕ,
    ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p),
      h2Regular N₀ (foldedScratchOracleTask.pars x) →
      h2q3gWork C F₀ x hp ≤ K₁*(h2Env (foldedScratchOracleTask.pars x)+1) := by
  set δ : ℝ := 1/10^11 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  set K0 : ℝ := 100002*((F₀+C.g.sizes.length+2)*22^(F₀+1))^5*2*25 with hK0
  obtain ⟨M₀, hM₀⟩ := h2Q3_poly_le_two_pow K0 (5*(F₀+1)+1) (s := 2*δ) (by positivity)
  obtain ⟨N₁, hN₁⟩ := h2Q3_mid_large M₀
  refine ⟨128, max N₁ (6^12), ?_⟩
  intro x _ hp hreg
  have hB := h2Q3_budgets_nonneg
  set pars := foldedScratchOracleTask.pars x with hpars
  have ePN : parN pars = x.n := rfl
  have ePP : parP pars = x.p := rfl
  have ePS : parS pars = x.s := rfl
  obtain ⟨hN, hS, hp2, hP⟩ := hreg
  rw [ePN] at hN hS hP
  rw [ePS] at hS
  rw [ePP] at hp2 hP
  have h612 : 6^12 ≤ x.n := le_trans (le_max_right _ _) hN
  have hn2 : 2 ≤ x.n := le_trans (by norm_num) h612
  have hnN1 : N₁ ≤ x.n := le_trans (le_max_left _ _) hN
  have hn1 : 1 ≤ x.n := by omega
  have hnR : (1 : ℝ) ≤ x.n := by exact_mod_cast hn1
  have hn1R : (1 : ℝ) < x.n := by exact_mod_cast (show 1 < x.n by omega)
  have hpR : (0 : ℝ) < x.p := by exact_mod_cast hp
  have hm : M₀ ≤ mid x hp := hN₁ x hp hnN1 hS
  have hPhase : 0 ≤ h2Phase pars := by
    unfold h2Phase
    rw [ePN, ePP]
    exact Real.logb_nonneg hn1R (by exact_mod_cast (show 1 ≤ x.p by omega))
  have hPh : (x.p : ℝ) ≤ 1*(x.n : ℝ)^(h2Phase pars) := by
    unfold h2Phase
    rw [ePN, ePP, one_mul, Real.rpow_logb (by linarith) (by linarith) hpR]
  have hS0 : 0 < x.s := by rw [hS]; exact (fullFoldWitnessBlock_bounds hn1).2.2.1
  -- the guard
  have hgd : (x.s*x.p)^4 ≤ x.n := by
    by_contra hcon
    push_neg at hcon
    have hQ12 := h2q3km_Q12 x hn2 hS hP
    have h1 : (x.n : ℝ) < (((x.s+1)*(x.p+1) : ℕ) : ℝ)^4 := by
      have : x.n < ((x.s+1)*(x.p+1))^4 :=
        lt_of_lt_of_le hcon (Nat.pow_le_pow_left (Nat.mul_le_mul (by omega) (by omega)) 4)
      have := (Nat.cast_lt (α := ℝ)).mpr this
      push_cast at this ⊢
      exact this
    have h2 : (x.n : ℝ)^3 < ((((x.s+1)*(x.p+1) : ℕ) : ℝ)^4)^3 :=
      pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
    have h3 : ((((x.s+1)*(x.p+1) : ℕ) : ℝ)^4)^3 ≤ (x.n : ℝ)^3 := by
      rw [← pow_mul]
      refine hQ12.trans ?_
      have : (6:ℝ)^12 ≤ x.n := by exact_mod_cast h612
      nlinarith [sq_nonneg (x.n : ℝ)]
    linarith
  have hW := h2q3gkco_work_V C F₀ x hp hgd hS0 (by omega)
  have hbc : 0 < walshNativeBlockCount x.n x.s := by
    unfold walshNativeBlockCount
    exact Nat.div_pos (by omega) hS0
  have hlen : x.len = walshNativeBlockCount x.n x.s*x.n*x.n := h2q3km_len_eq x
  have hlen1 : 1 ≤ x.len := by
    rw [hlen]; exact Nat.mul_pos (Nat.mul_pos hbc (by omega)) (by omega)
  set reqs : ℝ := ((walshNativeBlockCount x.n x.s*x.n*x.n : ℕ) : ℝ) with hreqs
  have hreqR : ((x.n : ℝ))^2 ≤ reqs := by
    have : x.n*x.n ≤ walshNativeBlockCount x.n x.s*x.n*x.n := by
      rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ hbc
    rw [hreqs, sq]; exact_mod_cast this
  have hreqpos : 0 < reqs := lt_of_lt_of_le (by positivity) hreqR
  set Dm : ℝ := (2 : ℝ)^(2*mid x hp : ℕ) with hDm
  have hDm1 : (1 : ℝ) ≤ Dm := by rw [hDm]; exact one_le_pow₀ (by norm_num)
  set Dδ : ℝ := Dm^δ with hDδ
  have hDδ' : Dδ = (2 : ℝ)^((2*δ)*(mid x hp : ℕ)) := by
    rw [hDδ, hDm, h2Q3_Dm_rpow]; congr 1; ring
  have hpoly := hM₀ (mid x hp) hm
  rw [← hDδ'] at hpoly
  have hSites := h2Q3_sites_le x hp
  set u : ℝ := (h2QSites x hp : ℝ)+1 with hu
  have hV : (mid x hp : ℝ)+1 ≥ 1 := by
    have : (0 : ℝ) ≤ mid x hp := Nat.cast_nonneg _
    linarith
  have hu25 : u ≤ 25*((mid x hp : ℝ)+1) := by rw [hu]; linarith
  have hRe : ((h2QReqs x hp : ℕ) : ℝ) = reqs*u := by
    have hr : ((runs x hp : ℕ) : ℝ) = u := by
      rw [hu]; unfold runs; push_cast; ring
    have hl : (x.len : ℝ) = reqs := by rw [hreqs, ← hlen]
    calc ((h2QReqs x hp : ℕ) : ℝ) = (x.len : ℝ)*((runs x hp : ℕ) : ℝ) := Nat.cast_mul _ _
      _ = reqs*u := by rw [hl, hr]
  have hWR : ((h2q3gWork C F₀ x hp : ℕ) : ℝ) ≤ reqs*Dδ := by
    have h1 := (Nat.cast_le (α := ℝ)).mpr hW
    push_cast at h1
    set V : ℝ := (mid x hp : ℝ)+1 with hVd
    have e1 : (100002*(((F₀:ℝ)+C.g.sizes.length+2)*(22*V)^(F₀+1))^5*(((h2QReqs x hp : ℕ) : ℝ)+1)) ≤
        K0*V^(5*(F₀+1)+1)*reqs := by
      rw [hRe]
      have hr1 : 1 ≤ reqs := by clear * - hreqR hn1R; nlinarith
      have hu1 : 1 ≤ u := by rw [hu]; have : (0 : ℝ) ≤ h2QSites x hp := Nat.cast_nonneg _
                             linarith
      have : reqs*u+1 ≤ 2*(reqs*u) := by
        have h := mul_le_mul hr1 hu1 zero_le_one hreqpos.le
        linarith only [h]
      have h2 : reqs*u ≤ reqs*(25*V) := mul_le_mul_of_nonneg_left hu25 hreqpos.le
      have e : 100002*(((F₀:ℝ)+C.g.sizes.length+2)*(22*V)^(F₀+1))^5 =
          100002*(((F₀:ℝ)+C.g.sizes.length+2)*22^(F₀+1))^5*V^(5*(F₀+1)) := gkc_e _ _ _
      rw [e, hK0]
      have hP0 : 0 ≤ 100002*(((F₀:ℝ)+C.g.sizes.length+2)*22^(F₀+1))^5*V^(5*(F₀+1)) := by positivity
      calc _ ≤ 100002*(((F₀:ℝ)+C.g.sizes.length+2)*22^(F₀+1))^5*V^(5*(F₀+1))*(2*(reqs*(25*V))) :=
            mul_le_mul_of_nonneg_left (by linarith) hP0
        _ = _ := gkc_f _ _ _ _
    have hpoly' : K0*V^(5*(F₀+1)+1) ≤ Dδ := by rw [hVd]; exact hpoly
    calc _ ≤ _ := by exact_mod_cast h1
      _ ≤ K0*V^(5*(F₀+1)+1)*reqs := by exact_mod_cast e1
      _ ≤ Dδ*reqs := mul_le_mul_of_nonneg_right hpoly' hreqpos.le
      _ = _ := by ring
  have hCsδ : 0 ≤ (0:ℝ)+δ := by linarith
  set Us : ℝ := 1*reqs*x.p*Dm^(0-savedHighProductPrimeGain) with hUs
  have hUspos : 0 < Us := by
    rw [hUs]; have : 0 < reqs*x.p := by positivity
    have := Real.rpow_pos_of_pos (by linarith : 0 < Dm) (0-savedHighProductPrimeGain)
    positivity
  set cost : ℝ := ((h2q3gWork C F₀ x hp : ℕ) : ℝ) with hcost
  have hcostle : cost ≤ 1*(Us*Dm^(0+δ)+reqs*Dm^(0+δ)) := by
    rw [zero_add, ← hDδ]
    have : 0 ≤ Us*Dδ := by have : 0 < Dδ := Real.rpow_pos_of_pos (by linarith) _
                           positivity
    nlinarith
  have hmix := mixSlack_groupedCost_le (cost := cost) (x := x) hp 0 (h2Phase pars) 1 0 0 δ 0 0
    1 Us reqs 1 hn1 hS hPhase le_rfl hPh (by norm_num) (by norm_num) le_rfl le_rfl
    (by rw [hδ]; norm_num) hUspos hCsδ hCsδ hB.1 hB.2 le_rfl (le_of_eq (by rw [Real.rpow_zero, mul_one])) (by simpa using hcostle)
  have hSl : (0 : ℝ) ≤ h2EnvSlack := by unfold h2EnvSlack; norm_num
  have e1 : (x.n : ℝ)^(savedHighProductPerTrialStartupExponent (h2Phase pars)) ≤
      (x.n : ℝ)^(savedHighProductPerTrialStartupExponent (h2Phase pars)+h2EnvSlack) :=
    Real.rpow_le_rpow_of_exponent_le hnR (by linarith)
  have e2 : (x.n : ℝ)^(savedHighSparsePerTrialReadExponent (h2Phase pars)) ≤
      (x.n : ℝ)^(savedHighSparsePerTrialReadExponent (h2Phase pars)+h2EnvSlack) :=
    Real.rpow_le_rpow_of_exponent_le hnR (by linarith)
  have hEnv := (Nat.le_ceil _).trans (h2Env_ceil_le pars)
  rw [ePN] at hEnv
  have p1 : (0 : ℝ) ≤ (x.n : ℝ)^(savedHighProductPerTrialStartupExponent (h2Phase pars)) := by
    positivity
  have p2 : (0 : ℝ) ≤ (x.n : ℝ)^(savedHighSparsePerTrialReadExponent (h2Phase pars)) := by
    positivity
  have hE0 : (0 : ℝ) ≤ (h2Env pars : ℝ) := Nat.cast_nonneg _
  have hfin : cost ≤ 128*((h2Env pars : ℝ)+1) := by
    refine hmix.trans ?_
    nlinarith
  have : cost ≤ ((128 : ℕ) : ℝ)*((h2Env pars : ℝ)+1) := by exact_mod_cast hfin
  rw [hcost] at this
  exact_mod_cast this

/-- (math M) -/
theorem h2Q3G_cost_done : type_of% @h2Q3G_cost := h2q3gkco_cost

end
end Frontier
end APSPResearch


end

/-! ### merged from `FrontierH2_Q3_DictWordsFinal` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words: `frontierH2Q3D_words_final`

The top of the words stage, `frontierH2Q3D_words_of_parts` restated with the `_done` versions of
every stage and math part (no sorry).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem frontierH2Q3D_words_final : type_of% @frontierH2Q3D_words := fun ps => by
  obtain ⟨Cp,hCp,hT⟩ := frontierH2Q3W_tags_done ps
  obtain ⟨Cs,hCs,hC⟩ := h2q3w_count_done
  refine ⟨Cp,Cs,hCp,hCs,fun Q hQp hQs hη hU0 hU1 hUq => ?_⟩
  obtain ⟨N₀,hN⟩ := hT Q hQp hU0 hU1 hUq
  obtain ⟨N₂,hCN⟩ := hC Q.U Q.η Cp hη hU0 hU1
  refine ⟨max N₀ N₂,fun N hN₀ => ?_⟩
  obtain ⟨S₁⟩ := frontierH2Q3W_pos_done ps
  obtain ⟨S₂⟩ := frontierH2Q3W_cat_done ps
  obtain ⟨S₃⟩ := frontierH2Q3W_words_done ps
  obtain ⟨S₄⟩ := hN N (le_trans (le_max_left _ _) hN₀)
  obtain ⟨aNum,aDen,N₁,hA⟩ := h2q3w_anchors_done
  obtain ⟨S₅⟩ := frontierH2Q3W_desc_done aNum aDen N₁ ps { Q with N := N } hA
    (fun x _ hp hn source tags cols req job hR hF => by
      have := hCN x hp hn source tags cols req job
        (h2Regular_mono (le_trans (le_max_right _ _) hN₀) hR)
        (by simpa [hQp] using hF)
      simpa [hQs] using this)
  exact ⟨S₁.seq (S₂.seq (S₃.seq (S₄.seq S₅)))⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierH2Q3D_words_final

end

/-! ### merged from `FrontierH2_Q3_MargM4Cfg` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `keyTab` (M4): the configuration, register and table predicates
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The numbers of a run. -/
structure M4C (lim : Limits) (B : ℕ) where
  u : ℕ
  sb : ℕ
  kt : ℕ
  ws : ℕ
  n : ℕ
  h : ℕ
  L : ℕ
  j : ℕ
  catJ : ℕ
  cat : ℕ
  top : ℕ
  hS : Std lim
  hBw : (B : ℤ) ≤ lim.word
  hBs : lim.space ≤ B
  h5B : 5^n ≤ B
  hnB : n*(L+3)+200 ≤ B
  hj : j ≤ L
  hsb : sb+2*cat ≤ top
  hctx : u+11+3*(L+1) ≤ top
  hcat : catJ+(L+2)*cat ≤ top
  htop : top ≤ kt
  hum : kt+cat*5^n ≤ ws
  hws : ws+((n+2)^2+4*(n+L+4)+16) ≤ lim.space

namespace M4C

variable {lim : Limits} {B : ℕ} (c : M4C lim B)

/-- The addresses of the scratch. -/
def pw2 : ℕ := c.ws+c.n+1
def pm5 : ℕ := c.ws+2*c.n+2
def i5 : ℕ := c.ws+2*c.n+7
def i2 : ℕ := c.ws+2*c.n+12
def ltr : ℕ := c.ws+2*c.n+14
def ba : ℕ := c.ws+5*c.n+14
def bb : ℕ := c.ws+8*c.n+14
def en : ℕ := c.ws+11*c.n+14

theorem en_le : c.en ≤ c.ws+((c.n+2)^2+4*(c.n+c.L+4)+16) := by
  unfold en; nlinarith [Nat.zero_le c.L, Nat.zero_le c.n]

theorem en_sp : c.en ≤ lim.space := by
  have := c.en_le; have := c.hws; omega

end M4C

/-- The registers of the run (all but the loop variables and temporaries). -/
def M4Regs {lim : Limits} {B : ℕ} (c : M4C lim B) (s : SlSt) : Prop :=
  s.ρ 0 = c.u ∧ s.ρ 1 = c.sb ∧ s.ρ 2 = c.kt ∧ s.ρ 3 = c.ws ∧ s.ρ 4 = c.n ∧ s.ρ 5 = c.h ∧
  s.ρ 6 = c.L ∧ s.ρ 7 = c.j ∧ s.ρ 8 = c.catJ ∧ s.ρ 9 = c.cat ∧ s.ρ 11 = c.pw2 ∧ s.ρ 12 = c.pm5 ∧
  s.ρ 13 = c.i5 ∧ s.ρ 14 = c.i2 ∧ s.ρ 15 = c.ltr ∧ s.ρ 16 = c.ba ∧ s.ρ 17 = c.bb ∧
  s.ρ 18 = 5^c.n

/-- The tables of the scratch: powers of `5` and `2`, the permutation and the identities. -/
def M4Tabs {lim : Limits} {B : ℕ} (c : M4C lim B) (μ : ℕ → ℤ) (r : Set ℤ) : Prop :=
  (∀ k ≤ c.n, μ (c.ws+k) = ((5^k : ℕ) : ℤ) ∧ ((c.ws+k : ℕ) : ℤ) ∈ r) ∧
  (∀ k ≤ c.n, μ (c.pw2+k) = ((2^k : ℕ) : ℤ) ∧ ((c.pw2+k : ℕ) : ℤ) ∈ r) ∧
  (∀ t < 5, μ (c.pm5+t) = ((h2q3m5Pi t : ℕ) : ℤ) ∧ ((c.pm5+t : ℕ) : ℤ) ∈ r) ∧
  (∀ t < 5, μ (c.i5+t) = ((t : ℕ) : ℤ) ∧ ((c.i5+t : ℕ) : ℤ) ∈ r) ∧
  (∀ t < 2, μ (c.i2+t) = ((t : ℕ) : ℤ) ∧ ((c.i2+t : ℕ) : ℤ) ∈ r)

section
variable {lim : Limits} {B : ℕ} (c : M4C lim B)

/-- The static part of the state: registers, tables, agreement with the original memory outside
the map table and the scratch, and the original live set. -/
def M4St (mem0 : ℕ → ℤ) (live0 : Set ℤ) (s : SlSt) : Prop :=
  M4Regs c s ∧ M4Tabs c s.μ s.r ∧
  (∀ z, (z < c.kt ∨ c.kt+c.cat*5^c.n ≤ z) → (z < c.ws ∨ c.ws+((c.n+2)^2+4*(c.n+c.L+4)+16) ≤ z) →
    s.μ z = mem0 z) ∧ live0 ⊆ s.r

theorem M4St.frame {mem0 : ℕ → ℤ} {live0 : Set ℤ} {s s' : SlSt} (h : M4St c mem0 live0 s)
    (lo : ℕ) (hlo : c.ltr ≤ lo)
    (hμ : ∀ z, (z < c.kt ∨ c.kt+c.cat*5^c.n ≤ z) → (z < lo ∨ c.en ≤ z) → s'.μ z = s.μ z)
    (hr : s.r ⊆ s'.r)
    (hρ : ∀ y, (y ≤ 9 ∨ (11 ≤ y ∧ y ≤ 18)) → s'.ρ y = s.ρ y) : M4St c mem0 live0 s' := by
  obtain ⟨⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r11, r12, r13, r14, r15, r16, r17, r18⟩,
    ⟨tw5, tw2, tpm, ti5, ti2⟩, hag, hl⟩ := h
  have hen := c.en_le
  have eb : c.ba = c.ws+5*c.n+14 := rfl
  have el : c.ltr = c.ws+2*c.n+14 := rfl
  have ep : c.pw2 = c.ws+c.n+1 := rfl
  have ei : c.i2 = c.ws+2*c.n+12 := rfl
  have ei5 : c.i5 = c.ws+2*c.n+7 := rfl
  have epm : c.pm5 = c.ws+2*c.n+2 := rfl
  have een : c.en = c.ws+11*c.n+14 := rfl
  have hws := c.hws
  have hμ' : ∀ z, c.ws ≤ z → z < c.ltr → s'.μ z = s.μ z := fun z h1 h2 => by
    refine hμ z (Or.inr ?_) (Or.inl (by omega))
    have := c.hum; omega
  refine ⟨⟨by rw [hρ 0 (by omega)]; exact r0, by rw [hρ 1 (by omega)]; exact r1,
    by rw [hρ 2 (by omega)]; exact r2, by rw [hρ 3 (by omega)]; exact r3,
    by rw [hρ 4 (by omega)]; exact r4, by rw [hρ 5 (by omega)]; exact r5,
    by rw [hρ 6 (by omega)]; exact r6, by rw [hρ 7 (by omega)]; exact r7,
    by rw [hρ 8 (by omega)]; exact r8, by rw [hρ 9 (by omega)]; exact r9,
    by rw [hρ 11 (by omega)]; exact r11, by rw [hρ 12 (by omega)]; exact r12,
    by rw [hρ 13 (by omega)]; exact r13, by rw [hρ 14 (by omega)]; exact r14,
    by rw [hρ 15 (by omega)]; exact r15, by rw [hρ 16 (by omega)]; exact r16,
    by rw [hρ 17 (by omega)]; exact r17, by rw [hρ 18 (by omega)]; exact r18⟩,
    ⟨fun k hk => by rw [hμ' _ (by omega) (by omega)]; exact ⟨(tw5 k hk).1, hr (tw5 k hk).2⟩,
     fun k hk => by rw [hμ' _ (by omega) (by omega)]; exact ⟨(tw2 k hk).1, hr (tw2 k hk).2⟩,
     fun t ht => by rw [hμ' _ (by omega) (by omega)]; exact ⟨(tpm t ht).1, hr (tpm t ht).2⟩,
     fun t ht => by rw [hμ' _ (by omega) (by omega)]; exact ⟨(ti5 t ht).1, hr (ti5 t ht).2⟩,
     fun t ht => by rw [hμ' _ (by omega) (by omega)]; exact ⟨(ti2 t ht).1, hr (ti2 t ht).2⟩⟩,
    fun z h1 h2 => by
      rw [hμ z h1 (by rcases h2 with h | h; exacts [Or.inl (by omega), Or.inr (by omega)])]; exact hag z h1 h2,
    hl.trans hr⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM4Step` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
STATUS (M4 `h2Q3M_m4_keyTab`, spec fixed with `U.L` factor): built, no sorry: Cfg, Setup, Math, Cnt, Step,
Mk, Inv, MBody, MStep, MLoop, SPre, SBody, SLoop, PPre, PBody, PLoop (marks), Fill (`m4_fill`),
Sum (`m4_sumloop`), Rd/Rk/RBody/RLoop (rank walk: `m4_router`, invariant `M4RkInv`, hypotheses `M4RkH`).
TODO: (1) main HT for `m4Main` chaining `m5Setup`, `set 31/34`, `m4_sumloop`, `m4_fill`, `m4_ploop`,
`m4_router` and the final `set 0 (v 34)`; (2) instantiate `M4RkH` with tb = `m4mk`, row = `m5row allWords (m4pp)`,
off = `m4off` (injectivity of `m4Cd` via `h2q3m5_rank_code`, `h2q3m5_code_inj`, `nodup_allWords`);
(3) `M4Sem` from `H2Q3SCtxAt`/`H2Q3MSmpAt`; (4) cost arithmetic and `h2Q3M_m4_keyTab_done`.
-/

/-!
# H2 / Q3, marg `keyTab` (M4): the program, and one-call block rules
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The sum of `w`: the shell `d = v 24`. -/
def m4SumBody : List Sm := [.ld 27 (((v 0 +' k 12) +' v 6) +' v 24), .set 10 (v 10 +' v 27)]

/-- The fill of the table by zeros. -/
def m4Fill : List Sm := [.st (v 2 +' v 19) (k 0)]

/-- The start of a prefix: sample pointer and length, the erased mask digits. -/
def m4PreP (a : ℕ) : List Sm :=
  [.ld 23 (v 1 +' (k 2 *' v 20)), .ld 24 ((v 1 +' (k 2 *' v 20)) +' k 1),
   .set 28 (v 8 +' ((v 6 +' k 2) *' v 20)), .ld 29 (v 28),
   .call (a+2) [v 29, k 2, v 4, v 11, v 17, v 14] 27]

/-- The start of a sample: the digits of the owner word, `nn`, the erased test. -/
def m4PreS (a : ℕ) : List Sm :=
  [.ld 37 (v 23 +' v 21), .call (a+2) [v 37, k 5, v 4, v 3, v 15, v 13] 27,
   .call (a+3) [v 15 +' v 4, v 15 +' v 4, v 15 +' v 4, v 4] 25,
   .call (a+3) [v 17, v 15 +' v 4, v 15 +' v 4, v 4] 26]

/-- One mask: the bit digits, the bit count, the code. -/
def m4PreM (a : ℕ) : List Sm :=
  [.call (a+2) [v 22, k 2, v 4, v 11, v 16, v 14] 27,
   .call (a+3) [v 16, v 15 +' v 4, v 15 +' v 4, v 4] 32,
   .call (a+3) [v 16, v 16, v 15 +' (k 2 *' v 4), v 4] 33]

/-- The cell of the current prefix and code `v 33`. -/
def m4Cell : Expr := (v 2 +' (v 20 *' v 18)) +' v 33

def m4MBody (a : ℕ) : Stmt :=
  smStmt (m4PreM a) ;; Stmt.ite (Cn.eq (v 25 -' v 32) (v 10)).cond (smStmt [.st m4Cell (k 1)]) .skip

def m4SBody (a : ℕ) : Stmt :=
  smStmt (m4PreS a) ;; Stmt.ite (Cn.eq (v 26) (k 0)).cond (Stmt.for 22 (v 31) (m4MBody a)) .skip

def m4PBody (a : ℕ) : Stmt :=
  smStmt (m4PreP a) ;; Stmt.for 21 (v 24) (m4SBody a)

/-- One rank of the walk. -/
def m4RPre (a : ℕ) : List Sm :=
  [.call (a+2) [v 19, k 5, v 4, v 3, v 15, v 12] 21, .set 35 ((v 2 +' (v 20 *' v 18)) +' v 21),
   .ld 36 (v 35)]

def m4RBody (a : ℕ) : Stmt :=
  smStmt (m4RPre a) ;; Stmt.ite (Cn.eq (v 36) (k 1)).cond
    (smStmt [.st (v 35) (v 34), .set 34 (v 34 +' k 1)]) (smStmt [.stm1 (v 35) (k 0)])

def m4Main (a : ℕ) : Stmt :=
  smStmt (m5Setup a) ;; (smStmt [.ld 31 (v 11 +' v 4), .set 34 (k 0)] ;;
  (Stmt.for 24 (v 6 +' k 1) (smStmt m4SumBody) ;;
  (Stmt.for 19 (v 9 *' v 18) (smStmt m4Fill) ;;
  (Stmt.for 20 (v 9) (m4PBody a) ;;
  (Stmt.for 20 (v 9) (Stmt.for 19 (v 18) (m4RBody a)) ;; smStmt [.set 0 (v 34)])))))

section

variable {lim : Limits} {P : Program} {d B a : ℕ}

/-- The step of a `dec` call. -/
theorem m4_step_dec (es : List Expr) (x' : ℕ) (s : SlSt) (x b n pw out perm : ℕ)
    (hes : es.map (slEv s.ρ) = [x, b, n, pw, out, perm]) :
    (Sm.call (a+2) es x').step (m5E a) s =
      ⟨Function.update s.ρ x' (h2q3m5Acc (fun t => (s.μ (perm+t)).toNat) x b n n),
        m5DecMem s.μ x b n out, s.r ∪ m3cells out (3*n)⟩ := by
  simp [Sm.step, m5E_Odec, m5E_Mdec, m5E_Rdec, hes]

theorem m4_step_dot (es : List Expr) (x' : ℕ) (s : SlSt) (pa pb pc n : ℕ)
    (hes : es.map (slEv s.ρ) = [pa, pb, pc, n]) :
    (Sm.call (a+3) es x').step (m5E a) s =
      ⟨Function.update s.ρ x' (∑ i ∈ Finset.range n, (s.μ (pa+i)).toNat *
        (s.μ (pb+i)).toNat * (s.μ (pc+i)).toNat), s.μ, s.r⟩ := by
  simp [Sm.step, m5E_Odot, m5E_Mdot, m5E_Rdot, hes]

theorem m4_cost_dec (es : List Expr) (x' : ℕ) (s : SlSt) (x b n pw out perm : ℕ)
    (hes : es.map (slEv s.ρ) = [x, b, n, pw, out, perm]) :
    (Sm.call (a+2) es x').cost (m5E a) s = (es.map Expr.cost).sum + 2 + (n*(30*b+210)+40) := by
  simp [Sm.cost, m5E_Tdec, hes]

theorem m4_cost_dot (es : List Expr) (x' : ℕ) (s : SlSt) (pa pb pc n : ℕ)
    (hes : es.map (slEv s.ρ) = [pa, pb, pc, n]) :
    (Sm.call (a+3) es x').cost (m5E a) s = (es.map Expr.cost).sum + 2 + (60*n+40) := by
  simp [Sm.cost, m5E_Tdot, hes]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM4Mk` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `keyTab` (M4): the marks written so far (a lexicographic prefix of the triples)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- The indicator of a nonzero letter. -/
def m4nzf (t : ℕ) : ℕ := if t = 0 then 0 else 1

/-- The code of the owner word `x` kept on the set bits of `m`. -/
def m4codeX (n x m : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, h2q3m5Dg m 2 k * h2q3m5Dg m 2 k * (h2q3m5Dg x 5 k * 5^k)

/-- The number of ordinary sites of the owner word `x`. -/
def m4nnX (n x : ℕ) : ℕ := ∑ k ∈ Finset.range n, m4nzf (h2q3m5Dg x 5 k)

/-- The program's test and target code of the triple `(·, x, m)` (erased digits `E`). -/
def m4hit (n : ℕ) (E : ℕ → ℕ) (W x m cc : ℕ) : Prop :=
  ∑ k ∈ Finset.range n, E k * m4nzf (h2q3m5Dg x 5 k) = 0 ∧
  m4nnX n x - ∑ k ∈ Finset.range n, h2q3m5Dg m 2 k * m4nzf (h2q3m5Dg x 5 k) = W ∧
  cc = m4codeX n x m

/-- The cells marked after the triples before `(p, s, m)`. -/
def m4mk (n W : ℕ) (E : ℕ → ℕ → ℕ) (L : ℕ → List ℕ) (p s m q cc : ℕ) : Prop :=
  (q < p ∧ ∃ x ∈ L q, ∃ m' < 2^n, m4hit n (E q) W x m' cc) ∨
  (q = p ∧ ((∃ x ∈ (L p).take s, ∃ m' < 2^n, m4hit n (E p) W x m' cc) ∨
    ∃ x, (L p)[s]? = some x ∧ ∃ m' < m, m4hit n (E p) W x m' cc))

section

variable (n W : ℕ) (E : ℕ → ℕ → ℕ) (L : ℕ → List ℕ)

theorem m4mk_m_succ (p s m q cc : ℕ) :
    m4mk n W E L p s (m+1) q cc ↔ m4mk n W E L p s m q cc ∨
      (q = p ∧ ∃ x, (L p)[s]? = some x ∧ m4hit n (E p) W x m cc) := by
  unfold m4mk
  constructor
  · rintro (h | ⟨hq, h | ⟨x, hx, m', hm', hh⟩⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨hq, Or.inl h⟩)
    · by_cases hmm : m' < m
      · exact Or.inl (Or.inr ⟨hq, Or.inr ⟨x, hx, m', hmm, hh⟩⟩)
      · have : m' = m := by omega
        subst this; exact Or.inr ⟨hq, x, hx, hh⟩
  · rintro ((h | ⟨hq, h | ⟨x, hx, m', hm', hh⟩⟩) | ⟨hq, x, hx, hh⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hq, Or.inl h⟩
    · exact Or.inr ⟨hq, Or.inr ⟨x, hx, m', by omega, hh⟩⟩
    · exact Or.inr ⟨hq, Or.inr ⟨x, hx, m, by omega, hh⟩⟩

theorem m4mk_s_succ (p s q cc : ℕ) (hs : s < (L p).length) :
    m4mk n W E L p s (2^n) q cc ↔ m4mk n W E L p (s+1) 0 q cc := by
  unfold m4mk
  have hx : (L p)[s]? = some (L p)[s] := List.getElem?_eq_getElem hs
  have ht : (L p).take (s+1) = (L p).take s ++ [(L p)[s]] := by
    rw [List.take_succ, hx]; rfl
  constructor
  · rintro (h | ⟨hq, h | ⟨x, hx', m', hm', hh⟩⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hq, Or.inl (by
        obtain ⟨y, hy, r⟩ := h
        exact ⟨y, by rw [ht]; exact List.mem_append_left _ hy, r⟩)⟩
    · rw [hx] at hx'
      cases hx'
      exact Or.inr ⟨hq, Or.inl ⟨_, by rw [ht]; exact List.mem_append_right _ (List.mem_singleton_self _), m', hm', hh⟩⟩
  · rintro (h | ⟨hq, ⟨y, hy, m', hm', hh⟩ | ⟨x, hx', m', hm', hh⟩⟩)
    · exact Or.inl h
    · rw [ht] at hy
      rcases List.mem_append.mp hy with hy | hy
      · exact Or.inr ⟨hq, Or.inl ⟨y, hy, m', hm', hh⟩⟩
      · simp at hy; subst hy
        exact Or.inr ⟨hq, Or.inr ⟨_, hx, m', hm', hh⟩⟩
    · omega

theorem m4mk_p_succ (p q cc : ℕ) :
    m4mk n W E L p (L p).length 0 q cc ↔ m4mk n W E L (p+1) 0 0 q cc := by
  unfold m4mk
  simp only [List.take_length, List.getElem?_eq_none (le_refl (L p).length), List.take_zero,
    List.not_mem_nil, false_and, exists_false, Nat.not_lt_zero, and_false, or_false,
    reduceCtorEq, Option.some_ne_none, false_or, List.getElem?_eq_none, exists_const]
  constructor
  · rintro (h | ⟨hq, h⟩)
    · exact ⟨by omega, h.2⟩
    · subst hq; exact ⟨by omega, h⟩
  · rintro ⟨hq, h⟩
    by_cases hqp : q < p
    · exact Or.inl ⟨hqp, h⟩
    · have : q = p := by omega
      subst this; exact Or.inr ⟨rfl, h⟩

theorem m4mk_zero (q cc : ℕ) : ¬ m4mk n W E L 0 0 0 q cc := by
  unfold m4mk; simp

theorem m4mk_final (cat q cc : ℕ) :
    m4mk n W E L cat 0 0 q cc ↔ q < cat ∧ ∃ x ∈ L q, ∃ m' < 2^n, m4hit n (E q) W x m' cc := by
  unfold m4mk; simp

end

/-- The test of the program on the owner word `ω` is that of `m4Cond`. -/
theorem m4_hit_iff {n : ℕ} (Es : Finset (Fin n)) (W : ℕ) (ω : Word n) (m cc : ℕ) :
    m4hit n (m5in Es) W (h2Q3WordCode ω) m cc ↔
      m4Cond Es W ω m ∧ cc = m4code ω m := by
  have hd : ∀ k ∈ Finset.range n, h2q3m5Dg (h2Q3WordCode ω) 5 k = h2q3m5Ltr ω k := fun k hk =>
    h2q3m5_code_digit ω k (Finset.mem_range.mp hk)
  have e1 : ∀ k, m4nzf (h2q3m5Ltr ω k) = m5nz ω k := fun k => by unfold m4nzf m5nz; rfl
  have s1 : ∑ k ∈ Finset.range n, m5in Es k * m4nzf (h2q3m5Dg (h2Q3WordCode ω) 5 k) =
      ∑ k ∈ Finset.range n, m5in Es k * m5nz ω k :=
    Finset.sum_congr rfl fun k hk => by rw [hd k hk, e1]
  have s2 : ∀ m, ∑ k ∈ Finset.range n, h2q3m5Dg m 2 k * m4nzf (h2q3m5Dg (h2Q3WordCode ω) 5 k) =
      ∑ k ∈ Finset.range n, h2q3m5Dg m 2 k * m5nz ω k := fun m =>
    Finset.sum_congr rfl fun k hk => by rw [hd k hk, e1]
  have s3 : m4nnX n (h2Q3WordCode ω) = m4nn ω :=
    Finset.sum_congr rfl fun k hk => by rw [hd k hk, e1]
  have s4 : m4codeX n (h2Q3WordCode ω) m = m4code ω m :=
    Finset.sum_congr rfl fun k hk => by rw [hd k hk]
  unfold m4hit m4Cond
  rw [s1, s2, s3, s4]; tauto

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM4Inv` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `keyTab` (M4): the shared invariants and arithmetic of the loops
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem m4nzf_le (t : ℕ) : m4nzf t ≤ 1 := by unfold m4nzf; split_ifs <;> omega

theorem m4_bits_le (n x m : ℕ) :
    ∑ k ∈ Finset.range n, h2q3m5Dg m 2 k * m4nzf (h2q3m5Dg x 5 k) ≤ m4nnX n x := by
  unfold m4nnX
  refine Finset.sum_le_sum fun k _ => ?_
  have := m4_dg2_le m k
  calc _ ≤ 1 * m4nzf (h2q3m5Dg x 5 k) := Nat.mul_le_mul_right _ this
    _ = _ := one_mul _

theorem m4nnX_le (n x : ℕ) : m4nnX n x ≤ n := by
  unfold m4nnX
  calc _ ≤ ∑ k ∈ Finset.range n, 1 := Finset.sum_le_sum fun k _ => m4nzf_le _
    _ = n := by simp

theorem m4codeX_lt (n x m : ℕ) : m4codeX n x m < 5^n := by
  unfold m4codeX
  have := h2q3m5_sum_lt 5 n (by norm_num) (fun k => h2q3m5Dg m 2 k * h2q3m5Dg m 2 k * h2q3m5Dg x 5 k)
    (fun k _ => by
      have h1 := m4_dg2_le m k
      have h2 : h2q3m5Dg x 5 k < 5 := Nat.mod_lt _ (by norm_num)
      calc _ ≤ 1 * 1 * h2q3m5Dg x 5 k := Nat.mul_le_mul (Nat.mul_le_mul h1 h1) le_rfl
        _ < 5 := by omega)
  refine lt_of_eq_of_lt (Finset.sum_congr rfl fun k _ => by ring) this

theorem m4_dg5_lt (x k : ℕ) : h2q3m5Dg x 5 k < 5 := Nat.mod_lt _ (by norm_num)

section

variable {lim : Limits} {B : ℕ} (c : M4C lim B)

open Classical in
/-- The table cells hold the marks `tb`. -/
def M4Tab (s : SlSt) (tb : ℕ → ℕ → Prop) : Prop :=
  ∀ q < c.cat, ∀ cc < 5^c.n, s.μ (c.kt+q*5^c.n+cc) = (if tb q cc then 1 else 0) ∧
    ((c.kt+q*5^c.n+cc : ℕ) : ℤ) ∈ s.r

/-- The arrays of the owner word `x`: the indicators and the weighted digits. -/
def M4Arr (s : SlSt) (x : ℕ) : Prop :=
  ∀ k < c.n, s.μ (c.ltr+c.n+k) = (m4nzf (h2q3m5Dg x 5 k) : ℤ) ∧ ((c.ltr+c.n+k : ℕ) : ℤ) ∈ s.r ∧
    s.μ (c.ltr+2*c.n+k) = ((h2q3m5Dg x 5 k * 5^k : ℕ) : ℤ) ∧ ((c.ltr+2*c.n+k : ℕ) : ℤ) ∈ s.r

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM4MBody` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `keyTab` (M4): one mask of one owner word
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M4C lim B) (mem0 : ℕ → ℤ) (live0 : Set ℤ)

/-- The state before the three calls of a mask. -/
def M4MPre (x m p W : ℕ) (tb : ℕ → ℕ → Prop) (s : SlSt) : Prop :=
  M4St c mem0 live0 s ∧ s.ρ 20 = p ∧ s.ρ 22 = m ∧ s.ρ 25 = m4nnX c.n x ∧ s.ρ 10 = W ∧
  p < c.cat ∧ m < 2^c.n ∧ x < 5^c.n ∧ W ≤ B ∧ M4Arr c s x ∧ M4Tab c s tb

open Classical in
/-- After the three calls: the registers `32`, `33` hold the bit count and the code. -/
def M4MMid (x m : ℕ) (s s1 : SlSt) : Prop :=
  M4St c mem0 live0 s1 ∧
  s1.ρ 32 = ∑ k ∈ Finset.range c.n, h2q3m5Dg m 2 k * m4nzf (h2q3m5Dg x 5 k) ∧
  s1.ρ 33 = m4codeX c.n x m ∧ (∀ y, y ≠ 27 → y ≠ 32 → y ≠ 33 → s1.ρ y = s.ρ y) ∧
  (∀ z, (z < c.ba ∨ c.ba+3*c.n ≤ z) → s1.μ z = s.μ z) ∧ s.r ⊆ s1.r ∧
  (∀ k < c.n, ((c.ba+k : ℕ) : ℤ) ∈ s1.r)

set_option maxHeartbeats 4000000 in
theorem m4_pre (hB : (B : ℤ) ≤ lim.word) (hI : M5Inst P a) (hd : d < lim.depth)
    (x m p W : ℕ) (tb : ℕ → ℕ → Prop) (s : SlSt) (hs : M4MPre c mem0 live0 x m p W tb s) :
    smOkQT (lim := lim) (P := P) (d := d) (B := B) (m5E a) (m4PreM a) s (400*c.n+300)
      (fun s1 => M4MMid c mem0 live0 x m s s1) := by
  obtain ⟨hst, h20, h22, h25, h10, hp, hm, hx, hWB, hArr, hTab⟩ := hs
  have hst0 := hst
  obtain ⟨⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r11, r12, r13, r14, r15, r16, r17, r18⟩,
    ⟨tw5, tw2, tpm, ti5, ti2⟩, ag, hl0⟩ := hst
  have hws := c.hws; have hnB := c.hnB; have h5B := c.h5B; have hBs := c.hBs
  have hsp0 := c.en_sp
  have el : c.ltr = c.ws+2*c.n+14 := rfl
  have ep : c.pw2 = c.ws+c.n+1 := rfl
  have ei2 : c.i2 = c.ws+2*c.n+12 := rfl
  have eb : c.ba = c.ws+5*c.n+14 := rfl
  have een : c.en = c.ws+11*c.n+14 := rfl
  have h2n : 2^c.n ≤ 5^c.n := Nat.pow_le_pow_left (by norm_num) _
  have hword : ((2^c.n : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h2n.trans h5B) c.hBw
  have hnle : c.n ≤ B := by
    have := Nat.le_mul_of_pos_right c.n (show 0 < c.L+3 by omega); omega
  have hnW : (c.n : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hnle) c.hBw
  unfold m4PreM
  refine smOkQT_cons _ (T1 := c.n*270+100) (T2 := 400*c.n+300-(c.n*270+100)) ?_ ?_
    (fun s1 e1 => ?_) (by omega)
  · refine m5_ok_dec (a := a) hI.dec [v 22, k 2, v 4, v 11, v 16, v 14] 27 s m 2 c.n c.pw2 c.ba c.i2
      (by simp [slEv, h22, r4, r11, r16, r14])
      (by intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [slRok] <;> omega)
      hd c.hS (by norm_num) hm hword (by omega) (fun k hk => tw2 k hk) (Or.inl (by omega)) (by omega)
      (fun t ht => ⟨t, (ti2 t ht).1, ht, (ti2 t ht).2⟩) (Or.inl (by omega)) (by omega)
  · rw [m4_cost_dec _ _ _ m 2 c.n c.pw2 c.ba c.i2 (by simp [slEv, h22, r4, r11, r16, r14])]
    simp [Expr.cost]; omega
  have es1 := m4_step_dec (a := a) [v 22, k 2, v 4, v 11, v 16, v 14] 27 s m 2 c.n c.pw2 c.ba c.i2
    (by simp [slEv, h22, r4, r11, r16, r14])
  rw [← e1] at es1
  have ρ1 : s1.ρ = Function.update s.ρ 27 (h2q3m5Acc (fun t => (s.μ (c.i2+t)).toNat) m 2 c.n c.n) := by
    rw [es1]
  have μ1 : s1.μ = m5DecMem s.μ m 2 c.n c.ba := by rw [es1]
  have rr1 : s1.r = s.r ∪ m3cells c.ba (3*c.n) := by rw [es1]
  have hμ1o : ∀ z, (z < c.ba ∨ c.ba+3*c.n ≤ z) → s1.μ z = s.μ z := fun z hz => by
    rw [μ1]; exact m5DecMem_out hz
  have hr1 : s.r ⊆ s1.r := by rw [rr1]; exact Set.subset_union_left
  have hbit : ∀ k < c.n, s1.μ (c.ba+k) = ((h2q3m5Dg m 2 k : ℕ) : ℤ) := fun k hk => by
    rw [μ1, m5DecMem_dg hk]
  have hbr : ∀ k < c.n, ((c.ba+k : ℕ) : ℤ) ∈ s1.r := fun k hk => by
    rw [rr1]; exact Or.inr (m3cells_mem.mpr ⟨by omega, by omega⟩)
  have hnz1 : ∀ k < c.n, s1.μ (c.ltr+c.n+k) = (m4nzf (h2q3m5Dg x 5 k) : ℤ) := fun k hk => by
    rw [hμ1o _ (Or.inl (by omega))]; exact (hArr k hk).1
  have hnzr : ∀ k < c.n, ((c.ltr+c.n+k : ℕ) : ℤ) ∈ s1.r := fun k hk => hr1 (hArr k hk).2.1
  have hwt1 : ∀ k < c.n, s1.μ (c.ltr+2*c.n+k) = ((h2q3m5Dg x 5 k * 5^k : ℕ) : ℤ) := fun k hk => by
    rw [hμ1o _ (Or.inl (by omega))]; exact (hArr k hk).2.2.1
  have hwtr : ∀ k < c.n, ((c.ltr+2*c.n+k : ℕ) : ℤ) ∈ s1.r := fun k hk => hr1 (hArr k hk).2.2.2
  have h1W : (1 : ℤ) ≤ lim.word := le_trans (by norm_num) c.hS.const_le
  have hsum2 : ∑ i ∈ Finset.range c.n, (s1.μ (c.ba+i)).toNat * (s1.μ (c.ltr+c.n+i)).toNat *
      (s1.μ (c.ltr+c.n+i)).toNat = ∑ k ∈ Finset.range c.n, h2q3m5Dg m 2 k * m4nzf (h2q3m5Dg x 5 k) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [hbit i hi', hnz1 i hi']; simp only [Int.toNat_natCast]
    have : m4nzf (h2q3m5Dg x 5 i) * m4nzf (h2q3m5Dg x 5 i) = m4nzf (h2q3m5Dg x 5 i) := by
      unfold m4nzf; split_ifs <;> simp
    rw [mul_assoc, this]
  have hsum3 : ∑ i ∈ Finset.range c.n, (s1.μ (c.ba+i)).toNat * (s1.μ (c.ba+i)).toNat *
      (s1.μ (c.ltr+2*c.n+i)).toNat = m4codeX c.n x m := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [hbit i hi', hwt1 i hi']; simp only [Int.toNat_natCast]
  have hb2 : ∑ k ∈ Finset.range c.n, h2q3m5Dg m 2 k * m4nzf (h2q3m5Dg x 5 k) ≤ c.n :=
    (m4_bits_le c.n x m).trans (m4nnX_le c.n x)
  have hcodeW : ((m4codeX c.n x m : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (m4codeX_lt c.n x m).le.trans h5B) c.hBw
  have hδ : ∀ y, y ≠ 27 → s1.ρ y = s.ρ y := fun y hy => by
    rw [ρ1]; simp [Function.update_apply, hy]
  have hρ1 : ∀ y, s1.ρ y = s.ρ y ∨ y = 27 := fun y => by
    by_cases hy : y = 27
    · exact Or.inr hy
    · exact Or.inl (hδ y hy)
  have he2 : ([v 16, v 15 +' v 4, v 15 +' v 4, v 4] : List Expr).map (slEv s1.ρ) =
      [c.ba, c.ltr+c.n, c.ltr+c.n, c.n] := by
    simp [slEv, hδ 16 (by norm_num), hδ 15 (by norm_num), hδ 4 (by norm_num), r16, r15, r4]
  refine smOkQT_cons _ (T1 := c.n*60+100) (T2 := 400*c.n+300-(c.n*270+100)-(c.n*60+100)) ?_ ?_
    (fun s2 e2 => ?_) (by omega)
  · refine m5_ok_dot (a := a) hI.dot [v 16, v 15 +' v 4, v 15 +' v 4, v 4] 32 s1
      c.ba (c.ltr+c.n) (c.ltr+c.n) c.n he2 ?_ hd c.hS ?_ ?_ ?_ ?_ ?_ ?_
    · intro e he; simp at he
      rcases he with rfl | rfl | rfl | rfl <;>
        simp [slRok, slEv, hδ 16 (by norm_num), hδ 15 (by norm_num), hδ 4 (by norm_num), r16, r15, r4] <;> omega
    · intro i hi; rw [hbit i hi]; exact ⟨by positivity, hbr i hi⟩
    · intro i hi; rw [hnz1 i hi]; exact ⟨by positivity, hnzr i hi⟩
    · intro i hi; rw [hnz1 i hi]; exact ⟨by positivity, hnzr i hi⟩
    · omega
    · intro i hi; rw [hbit i hi, hnz1 i hi]; simp only [Int.toNat_natCast]
      have := m4_dg2_le m i
      exact le_trans (by exact_mod_cast (show h2q3m5Dg m 2 i * m4nzf (h2q3m5Dg x 5 i) ≤ 1 from by
        have h1 := m4_dg2_le m i; have h2 := m4nzf_le (h2q3m5Dg x 5 i)
        exact (Nat.mul_le_mul h1 h2))) h1W
    · rw [hsum2]; exact le_trans (by exact_mod_cast hb2) hnW
  · rw [m4_cost_dot _ _ _ c.ba (c.ltr+c.n) (c.ltr+c.n) c.n he2]
    simp [Expr.cost]; omega
  have es2 := m4_step_dot (a := a) [v 16, v 15 +' v 4, v 15 +' v 4, v 4] 32 s1 c.ba (c.ltr+c.n)
    (c.ltr+c.n) c.n he2
  rw [← e2] at es2
  have ρ2 : s2.ρ = Function.update s1.ρ 32 (∑ k ∈ Finset.range c.n,
      h2q3m5Dg m 2 k * m4nzf (h2q3m5Dg x 5 k)) := by rw [es2, hsum2]
  have μ2 : s2.μ = s1.μ := by rw [es2]
  have rr2 : s2.r = s1.r := by rw [es2]
  have he3 : ([v 16, v 16, v 15 +' (k 2 *' v 4), v 4] : List Expr).map (slEv s2.ρ) =
      [c.ba, c.ba, c.ltr+2*c.n, c.n] := by
    simp [slEv, ρ2, Function.update_apply, hδ 16 (by norm_num), hδ 15 (by norm_num),
      hδ 4 (by norm_num), r16, r15, r4]
  refine smOkQT_cons _ (T1 := c.n*60+100) (T2 := 0) ?_ ?_ (fun s3 e3 => smOkQT_nil _ ?_) (by omega)
  · refine m5_ok_dot (a := a) hI.dot [v 16, v 16, v 15 +' (k 2 *' v 4), v 4] 33 s2
      c.ba c.ba (c.ltr+2*c.n) c.n he3 ?_ hd c.hS ?_ ?_ ?_ ?_ ?_ ?_
    · intro e he; simp at he
      rcases he with rfl | rfl | rfl | rfl <;>
        simp [slRok, slEv, ρ2, Function.update_apply, hδ 16 (by norm_num), hδ 15 (by norm_num),
          hδ 4 (by norm_num), r16, r15, r4] <;> omega
    · intro i hi; rw [μ2, hbit i hi]; exact ⟨by positivity, by rw [rr2]; exact hbr i hi⟩
    · intro i hi; rw [μ2, hbit i hi]; exact ⟨by positivity, by rw [rr2]; exact hbr i hi⟩
    · intro i hi; rw [μ2, hwt1 i hi]; exact ⟨by positivity, by rw [rr2]; exact hwtr i hi⟩
    · omega
    · intro i hi; rw [μ2, hbit i hi]; simp only [Int.toNat_natCast]
      have := m4_dg2_le m i
      exact le_trans (by exact_mod_cast (show h2q3m5Dg m 2 i * h2q3m5Dg m 2 i ≤ 1 from Nat.mul_le_mul (m4_dg2_le m i) (m4_dg2_le m i))) h1W
    · have : ∑ i ∈ Finset.range c.n, (s2.μ (c.ba+i)).toNat * (s2.μ (c.ba+i)).toNat *
          (s2.μ (c.ltr+2*c.n+i)).toNat = m4codeX c.n x m := by rw [μ2]; exact hsum3
      rw [this]; exact hcodeW
  · rw [m4_cost_dot _ _ _ c.ba c.ba (c.ltr+2*c.n) c.n he3]
    simp [Expr.cost]; omega
  have es3 := m4_step_dot (a := a) [v 16, v 16, v 15 +' (k 2 *' v 4), v 4] 33 s2 c.ba c.ba
    (c.ltr+2*c.n) c.n he3
  rw [← e3] at es3
  have hs3 : ∑ i ∈ Finset.range c.n, (s2.μ (c.ba+i)).toNat * (s2.μ (c.ba+i)).toNat *
          (s2.μ (c.ltr+2*c.n+i)).toNat = m4codeX c.n x m := by rw [μ2]; exact hsum3
  have ρ3 : s3.ρ = Function.update s2.ρ 33 (m4codeX c.n x m) := by rw [es3, hs3]
  have μ3 : s3.μ = s1.μ := by rw [es3, μ2]
  have rr3 : s3.r = s1.r := by rw [es3, rr2]
  have hδ3 : ∀ y, y ≠ 27 → y ≠ 32 → y ≠ 33 → s3.ρ y = s.ρ y := fun y h1 h2 h3 => by
    rw [ρ3, ρ2]; simp [Function.update_apply, h1, h2, h3, hδ y h1]
  refine ⟨?_, ?_, ?_, hδ3, fun z hz => by rw [μ3]; exact hμ1o z hz, by rw [rr3]; exact hr1,
    fun k hk => by rw [rr3]; exact hbr k hk⟩
  · refine M4St.frame c hst0 c.ba (by simp [M4C.ba, M4C.ltr] <;> omega)
      (fun z _ hz => by rw [μ3]; exact hμ1o z (by rcases hz with h | h; exacts [Or.inl h, Or.inr (by omega)]))
      (by rw [rr3]; exact hr1) (fun y hy => hδ3 y (by omega) (by omega) (by omega))
  · rw [ρ3, ρ2]; simp [Function.update_apply]
  · rw [ρ3]; simp

open Classical in
/-- The state at the test of a mask. -/
def M4MP2 (x m p W : ℕ) (tb : ℕ → ℕ → Prop) (s : SlSt) : Prop :=
  M4St c mem0 live0 s ∧ s.ρ 20 = p ∧ s.ρ 25 = m4nnX c.n x ∧ s.ρ 10 = W ∧ p < c.cat ∧ W ≤ B ∧
  s.ρ 32 = ∑ k ∈ Finset.range c.n, h2q3m5Dg m 2 k * m4nzf (h2q3m5Dg x 5 k) ∧
  s.ρ 33 = m4codeX c.n x m ∧ M4Arr c s x ∧ M4Tab c s tb

open Classical in
def M4MPost (x m p W : ℕ) (tb : ℕ → ℕ → Prop) (s s' : SlSt) : Prop :=
  M4St c mem0 live0 s' ∧ (∀ y, y ≠ 27 → y ≠ 32 → y ≠ 33 → s'.ρ y = s.ρ y) ∧ M4Arr c s' x ∧
  M4Tab c s' (fun q cc => tb q cc ∨ (q = p ∧ m4nnX c.n x - ∑ k ∈ Finset.range c.n,
    h2q3m5Dg m 2 k * m4nzf (h2q3m5Dg x 5 k) = W ∧ cc = m4codeX c.n x m)) ∧ s.r ⊆ s'.r ∧
  (∀ z, (z < c.kt ∨ c.kt+c.cat*5^c.n ≤ z) → (z < c.ba ∨ c.ba+3*c.n ≤ z) → s'.μ z = s.μ z)

theorem m4_mid_p2 (hB : (B : ℤ) ≤ lim.word) (x m p W : ℕ) (tb : ℕ → ℕ → Prop) (s s1 : SlSt)
    (hs : M4MPre c mem0 live0 x m p W tb s) (hm : M4MMid c mem0 live0 x m s s1) :
    M4MP2 c mem0 live0 x m p W tb s1 := by
  obtain ⟨hst, h20, h22, h25, h10, hp, hm', hx, hWB, hArr, hTab⟩ := hs
  obtain ⟨hst1, h32, h33, hδ, hμo, hr, hbr⟩ := hm
  have hws := c.hws; have hum := c.hum
  have eb : c.ba = c.ws+5*c.n+14 := rfl
  have hcell : ∀ q < c.cat, ∀ cc < 5^c.n, c.kt+q*5^c.n+cc < c.ba := fun q hq cc hcc => by
    have : (q+1)*5^c.n ≤ c.cat*5^c.n := Nat.mul_le_mul_right _ hq
    rw [Nat.succ_mul] at this
    clear * - this hcc hum hws eb
    omega
  refine ⟨hst1, by rw [hδ 20 (by norm_num) (by norm_num) (by norm_num), h20], by rw [hδ 25 (by norm_num) (by norm_num) (by norm_num), h25],
    by rw [hδ 10 (by norm_num) (by norm_num) (by norm_num), h10], hp, hWB, h32, h33, ?_, ?_⟩
  · intro k hk
    obtain ⟨a1, a2, a3, a4⟩ := hArr k hk
    have hl : c.ltr+2*c.n+k < c.ba := by simp [M4C.ltr, M4C.ba]; omega
    have hl' : c.ltr+c.n+k < c.ba := by simp [M4C.ltr, M4C.ba]; omega
    exact ⟨by rw [hμo _ (Or.inl hl')]; exact a1, hr a2, by rw [hμo _ (Or.inl hl)]; exact a3, hr a4⟩
  · intro q hq cc hcc
    obtain ⟨b1, b2⟩ := hTab q hq cc hcc
    exact ⟨by rw [hμo _ (Or.inl (hcell q hq cc hcc))]; exact b1, hr b2⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM4SPre` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `keyTab` (M4): the start of a sample (decode, `nn`, the erased test)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M4C lim B) (mem0 : ℕ → ℤ) (live0 : Set ℤ)

/-- The erased-mask digits at `bb`. -/
def M4Bb (s : SlSt) (E : ℕ → ℕ) : Prop :=
  ∀ k < c.n, s.μ (c.bb+k) = (E k : ℤ) ∧ ((c.bb+k : ℕ) : ℤ) ∈ s.r ∧ E k ≤ 1

def M4SPreC (x sI p ptr W : ℕ) (E : ℕ → ℕ) (tb : ℕ → ℕ → Prop) (s : SlSt) : Prop :=
  M4St c mem0 live0 s ∧ s.ρ 20 = p ∧ s.ρ 21 = sI ∧ s.ρ 23 = ptr ∧ s.ρ 10 = W ∧ s.ρ 31 = 2^c.n ∧
  s.μ (ptr+sI) = (x : ℤ) ∧ ((ptr+sI : ℕ) : ℤ) ∈ s.r ∧ ptr+sI < lim.space ∧ x < 5^c.n ∧
  p < c.cat ∧ W ≤ B ∧ M4Bb c s E ∧ M4Tab c s tb

def M4SMid (x : ℕ) (E : ℕ → ℕ) (tb : ℕ → ℕ → Prop) (s s1 : SlSt) : Prop :=
  M4St c mem0 live0 s1 ∧ s1.ρ 37 = x ∧ s1.ρ 25 = m4nnX c.n x ∧
  s1.ρ 26 = ∑ k ∈ Finset.range c.n, E k * m4nzf (h2q3m5Dg x 5 k) ∧
  (∀ y, y ≠ 27 → y ≠ 25 → y ≠ 26 → y ≠ 37 → s1.ρ y = s.ρ y) ∧
  (∀ z, (z < c.ltr ∨ c.ltr+3*c.n ≤ z) → s1.μ z = s.μ z) ∧ s.r ⊆ s1.r ∧
  M4Arr c s1 x ∧ M4Bb c s1 E ∧ M4Tab c s1 tb

set_option maxHeartbeats 4000000 in
theorem m4_preS (hB : (B : ℤ) ≤ lim.word) (hI : M5Inst P a) (hd : d < lim.depth)
    (x sI p ptr W : ℕ) (E : ℕ → ℕ) (tb : ℕ → ℕ → Prop) (s : SlSt)
    (hs : M4SPreC c mem0 live0 x sI p ptr W E tb s) :
    smOkQT (lim := lim) (P := P) (d := d) (B := B) (m5E a) (m4PreS a) s (500*c.n+400)
      (fun s1 => M4SMid c mem0 live0 x E tb s s1) := by
  obtain ⟨hst, h20, h21, h23, h10, h31, hxm, hxr, hsp, hx, hp, hWB, hBb, hTab⟩ := hs
  have hst0 := hst
  obtain ⟨⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r11, r12, r13, r14, r15, r16, r17, r18⟩,
    ⟨tw5, tw2, tpm, ti5, ti2⟩, ag, hl0⟩ := hst
  have hws := c.hws; have hnB := c.hnB; have h5B := c.h5B; have hBs := c.hBs
  have hsp0 := c.en_sp
  have el : c.ltr = c.ws+2*c.n+14 := rfl
  have ei5 : c.i5 = c.ws+2*c.n+7 := rfl
  have eb : c.ba = c.ws+5*c.n+14 := rfl
  have ebb : c.bb = c.ws+8*c.n+14 := rfl
  have een : c.en = c.ws+11*c.n+14 := rfl
  have hword : ((5^c.n : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h5B) c.hBw
  have hnle : c.n ≤ B := by
    have := Nat.le_mul_of_pos_right c.n (show 0 < c.L+3 by omega); omega
  have hnW : (c.n : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hnle) c.hBw
  have h1W : (1 : ℤ) ≤ lim.word := le_trans (by norm_num) c.hS.const_le
  have hxB : x ≤ B := by have := Nat.pow_le_pow_right (show 0 < 5 by norm_num) (le_refl c.n); omega
  have hnz1 : ∀ i, m4nzf i * m4nzf i = m4nzf i := fun i => by unfold m4nzf; split_ifs <;> simp
  unfold m4PreS
  refine smOkQT_cons _ (T1 := 20) (T2 := 500*c.n+400-20) ?_ ?_ (fun s0 e0 => ?_) (by omega)
  · simp only [Sm.ok, slRok, slEv, h23, h21]
    refine ⟨⟨trivial, trivial, by omega⟩, hsp, hxr, by rw [hxm]; positivity⟩
  · simp [Sm.cost, Expr.cost]
  have ρ0 : s0.ρ = Function.update s.ρ 37 x := by
    rw [e0]; simp [Sm.step, slEv, h23, h21, hxm]
  have μ0 : s0.μ = s.μ := by rw [e0]; rfl
  have rr0 : s0.r = s.r := by rw [e0]; rfl
  have es1 := fun (es : List Expr) (hes : es.map (slEv s0.ρ) = [x, 5, c.n, c.ws, c.ltr, c.i5]) =>
    m4_step_dec (a := a) es 27 s0 x 5 c.n c.ws c.ltr c.i5 hes
  have hes1 : ([v 37, k 5, v 4, v 3, v 15, v 13] : List Expr).map (slEv s0.ρ) =
      [x, 5, c.n, c.ws, c.ltr, c.i5] := by
    simp [slEv, ρ0, Function.update_apply, r4, r3, r15, r13]
  refine smOkQT_cons _ (T1 := c.n*360+100) (T2 := 500*c.n+400-20-(c.n*360+100)) ?_ ?_
    (fun s1 e1 => ?_) (by omega)
  · refine m5_ok_dec (a := a) hI.dec [v 37, k 5, v 4, v 3, v 15, v 13] 27 s0 x 5 c.n c.ws c.ltr c.i5
      hes1 (by intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [slRok, ρ0, Function.update_apply, r4, r3, r15, r13] <;> omega)
      hd c.hS (by norm_num) hx hword (by omega)
      (fun k hk => by rw [μ0, rr0]; exact tw5 k hk) (Or.inl (by omega)) (by omega)
      (fun t ht => ⟨t, by rw [μ0]; exact (ti5 t ht).1, ht, by rw [rr0]; exact (ti5 t ht).2⟩)
      (Or.inl (by omega)) (by omega)
  · rw [m4_cost_dec _ _ _ x 5 c.n c.ws c.ltr c.i5 hes1]
    simp [Expr.cost]; omega
  have es1' := m4_step_dec (a := a) [v 37, k 5, v 4, v 3, v 15, v 13] 27 s0 x 5 c.n c.ws c.ltr c.i5 hes1
  rw [← e1] at es1'
  have ρ1 : s1.ρ = Function.update s0.ρ 27 (h2q3m5Acc (fun t => (s0.μ (c.i5+t)).toNat) x 5 c.n c.n) := by
    rw [es1']
  have μ1 : s1.μ = m5DecMem s0.μ x 5 c.n c.ltr := by rw [es1']
  have rr1 : s1.r = s0.r ∪ m3cells c.ltr (3*c.n) := by rw [es1']
  have hμ1o : ∀ z, (z < c.ltr ∨ c.ltr+3*c.n ≤ z) → s1.μ z = s.μ z := fun z hz => by
    rw [μ1, m5DecMem_out hz, μ0]
  have hr1 : s.r ⊆ s1.r := by rw [rr1, rr0]; exact Set.subset_union_left
  have hnz : ∀ k < c.n, s1.μ (c.ltr+c.n+k) = (m4nzf (h2q3m5Dg x 5 k) : ℤ) := fun k hk => by
    rw [μ1, m5DecMem_nz hk]; unfold m4nzf; split_ifs <;> simp
  have hdp : ∀ k < c.n, s1.μ (c.ltr+2*c.n+k) = ((h2q3m5Dg x 5 k * 5^k : ℕ) : ℤ) := fun k hk => by
    rw [μ1, m5DecMem_dp hk]
  have hlr : ∀ k < 3*c.n, ((c.ltr+k : ℕ) : ℤ) ∈ s1.r := fun k hk => by
    rw [rr1]; exact Or.inr (m3cells_mem.mpr ⟨by omega, by omega⟩)
  have hnzr : ∀ k < c.n, ((c.ltr+c.n+k : ℕ) : ℤ) ∈ s1.r := fun k hk => by
    have := hlr (c.n+k) (by omega); rwa [← add_assoc] at this
  have hdpr : ∀ k < c.n, ((c.ltr+2*c.n+k : ℕ) : ℤ) ∈ s1.r := fun k hk => by
    have := hlr (2*c.n+k) (by omega); rwa [← add_assoc] at this
  have hδ1 : ∀ y, y ≠ 27 → y ≠ 37 → s1.ρ y = s.ρ y := fun y h1 h2 => by
    rw [ρ1, ρ0]; simp [Function.update_apply, h1, h2]
  have hρ37 : s1.ρ 37 = x := by rw [ρ1, ρ0]; simp [Function.update_apply]
  have hbb1 : ∀ k < c.n, s1.μ (c.bb+k) = (E k : ℤ) := fun k hk => by
    rw [hμ1o _ (Or.inr (by omega))]; exact (hBb k hk).1
  have hbbr : ∀ k < c.n, ((c.bb+k : ℕ) : ℤ) ∈ s1.r := fun k hk => hr1 (hBb k hk).2.1
  have he2 : ([v 15 +' v 4, v 15 +' v 4, v 15 +' v 4, v 4] : List Expr).map (slEv s1.ρ) =
      [c.ltr+c.n, c.ltr+c.n, c.ltr+c.n, c.n] := by
    simp [slEv, hδ1 15 (by norm_num) (by norm_num), hδ1 4 (by norm_num) (by norm_num), r15, r4]
  have hsum2 : ∑ i ∈ Finset.range c.n, (s1.μ (c.ltr+c.n+i)).toNat * (s1.μ (c.ltr+c.n+i)).toNat *
      (s1.μ (c.ltr+c.n+i)).toNat = m4nnX c.n x := by
    unfold m4nnX
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hnz i (Finset.mem_range.mp hi)]; simp only [Int.toNat_natCast]
    rw [hnz1, hnz1]
  have hnn : m4nnX c.n x ≤ c.n := m4nnX_le c.n x
  refine smOkQT_cons _ (T1 := c.n*60+100) (T2 := 500*c.n+400-20-(c.n*360+100)-(c.n*60+100)) ?_ ?_
    (fun s2 e2 => ?_) (by omega)
  · refine m5_ok_dot (a := a) hI.dot [v 15 +' v 4, v 15 +' v 4, v 15 +' v 4, v 4] 25 s1
      (c.ltr+c.n) (c.ltr+c.n) (c.ltr+c.n) c.n he2 ?_ hd c.hS ?_ ?_ ?_ (by omega) ?_ ?_
    · intro e he; simp at he
      rcases he with rfl | rfl | rfl | rfl <;>
        simp [slRok, slEv, hδ1 15 (by norm_num) (by norm_num), hδ1 4 (by norm_num) (by norm_num), r15, r4] <;> omega
    · intro i hi; rw [hnz i hi]; exact ⟨by positivity, hnzr i hi⟩
    · intro i hi; rw [hnz i hi]; exact ⟨by positivity, hnzr i hi⟩
    · intro i hi; rw [hnz i hi]; exact ⟨by positivity, hnzr i hi⟩
    · intro i hi; rw [hnz i hi]; simp only [Int.toNat_natCast]
      have := m4nzf_le (h2q3m5Dg x 5 i)
      exact le_trans (by exact_mod_cast (show m4nzf (h2q3m5Dg x 5 i) * m4nzf (h2q3m5Dg x 5 i) ≤ 1 from (hnz1 _).le.trans (m4nzf_le _))) h1W
    · rw [hsum2]; exact le_trans (by exact_mod_cast hnn) hnW
  · rw [m4_cost_dot _ _ _ (c.ltr+c.n) (c.ltr+c.n) (c.ltr+c.n) c.n he2]
    simp [Expr.cost]; omega
  have es2 := m4_step_dot (a := a) [v 15 +' v 4, v 15 +' v 4, v 15 +' v 4, v 4] 25 s1 (c.ltr+c.n)
    (c.ltr+c.n) (c.ltr+c.n) c.n he2
  rw [← e2] at es2
  have ρ2 : s2.ρ = Function.update s1.ρ 25 (m4nnX c.n x) := by rw [es2, hsum2]
  have μ2 : s2.μ = s1.μ := by rw [es2]
  have rr2 : s2.r = s1.r := by rw [es2]
  have hδ2 : ∀ y, y ≠ 25 → s2.ρ y = s1.ρ y := fun y h => by rw [ρ2]; simp [Function.update_apply, h]
  have he3 : ([v 17, v 15 +' v 4, v 15 +' v 4, v 4] : List Expr).map (slEv s2.ρ) =
      [c.bb, c.ltr+c.n, c.ltr+c.n, c.n] := by
    simp [slEv, hδ2 17 (by norm_num), hδ2 15 (by norm_num), hδ2 4 (by norm_num),
      hδ1 17 (by norm_num) (by norm_num), hδ1 15 (by norm_num) (by norm_num),
      hδ1 4 (by norm_num) (by norm_num), r17, r15, r4]
  have hsum3 : ∑ i ∈ Finset.range c.n, (s2.μ (c.bb+i)).toNat * (s2.μ (c.ltr+c.n+i)).toNat *
      (s2.μ (c.ltr+c.n+i)).toNat = ∑ k ∈ Finset.range c.n, E k * m4nzf (h2q3m5Dg x 5 k) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [μ2, hbb1 i hi', hnz i hi']; simp only [Int.toNat_natCast]
    rw [mul_assoc, hnz1]
  have hsb : ∑ k ∈ Finset.range c.n, E k * m4nzf (h2q3m5Dg x 5 k) ≤ c.n := by
    calc _ ≤ ∑ k ∈ Finset.range c.n, 1 := Finset.sum_le_sum fun k hk => by
          exact le_trans (Nat.mul_le_mul (hBb k (Finset.mem_range.mp hk)).2.2 (m4nzf_le (h2q3m5Dg x 5 k))) (by norm_num)
      _ = c.n := by simp
  refine smOkQT_cons _ (T1 := c.n*60+100) (T2 := 0) ?_ ?_ (fun s3 e3 => smOkQT_nil _ ?_) (by omega)
  · refine m5_ok_dot (a := a) hI.dot [v 17, v 15 +' v 4, v 15 +' v 4, v 4] 26 s2
      c.bb (c.ltr+c.n) (c.ltr+c.n) c.n he3 ?_ hd c.hS ?_ ?_ ?_ (by omega) ?_ ?_
    · intro e he; simp at he
      rcases he with rfl | rfl | rfl | rfl <;>
        simp [slRok, slEv, hδ2 17 (by norm_num), hδ2 15 (by norm_num), hδ2 4 (by norm_num),
          hδ1 17 (by norm_num) (by norm_num), hδ1 15 (by norm_num) (by norm_num),
          hδ1 4 (by norm_num) (by norm_num), r17, r15, r4] <;> omega
    · intro i hi; rw [μ2, hbb1 i hi]; exact ⟨by positivity, by rw [rr2]; exact hbbr i hi⟩
    · intro i hi; rw [μ2, hnz i hi]; exact ⟨by positivity, by rw [rr2]; exact hnzr i hi⟩
    · intro i hi; rw [μ2, hnz i hi]; exact ⟨by positivity, by rw [rr2]; exact hnzr i hi⟩
    · intro i hi; rw [μ2, hbb1 i hi, hnz i hi]; simp only [Int.toNat_natCast]
      exact le_trans (by exact_mod_cast (show E i * m4nzf (h2q3m5Dg x 5 i) ≤ 1 from
        le_trans (Nat.mul_le_mul (hBb i hi).2.2 (m4nzf_le (h2q3m5Dg x 5 i))) (by norm_num))) h1W
    · rw [hsum3]; exact le_trans (by exact_mod_cast hsb) hnW
  · rw [m4_cost_dot _ _ _ c.bb (c.ltr+c.n) (c.ltr+c.n) c.n he3]
    simp [Expr.cost]; omega
  have es3 := m4_step_dot (a := a) [v 17, v 15 +' v 4, v 15 +' v 4, v 4] 26 s2 c.bb (c.ltr+c.n)
    (c.ltr+c.n) c.n he3
  rw [← e3] at es3
  have ρ3 : s3.ρ = Function.update s2.ρ 26 (∑ k ∈ Finset.range c.n, E k * m4nzf (h2q3m5Dg x 5 k)) := by
    rw [es3, hsum3]
  have μ3 : s3.μ = s1.μ := by rw [es3, μ2]
  have rr3 : s3.r = s1.r := by rw [es3, rr2]
  have hδ3 : ∀ y, y ≠ 27 → y ≠ 25 → y ≠ 26 → y ≠ 37 → s3.ρ y = s.ρ y := fun y h1 h2 h3 h4 => by
    rw [ρ3]; simp only [Function.update_apply, if_neg h3]
    rw [hδ2 y h2, hδ1 y h1 h4]
  refine ⟨?_, ?_, ?_, ?_, hδ3, fun z hz => by rw [μ3]; exact hμ1o z hz, by rw [rr3]; exact hr1, ?_, ?_, ?_⟩
  · refine M4St.frame c hst0 c.ltr le_rfl
      (fun z _ hz => by rw [μ3]; exact hμ1o z (by rcases hz with h | h; exacts [Or.inl h, Or.inr (by omega)])) (by rw [rr3]; exact hr1)
      (fun y hy => hδ3 y (by omega) (by omega) (by omega) (by omega))
  · rw [ρ3, ρ2]; simp [Function.update_apply, hρ37]
  · rw [ρ3, ρ2]; simp [Function.update_apply]
  · rw [ρ3]; simp
  · intro k hk
    rw [μ3, rr3]
    exact ⟨hnz k hk, hnzr k hk, hdp k hk, hdpr k hk⟩
  · intro k hk
    rw [μ3, rr3]
    exact ⟨hbb1 k hk, hbbr k hk, (hBb k hk).2.2⟩
  · intro q hq cc hcc
    obtain ⟨b1, b2⟩ := hTab q hq cc hcc
    have : c.kt+q*5^c.n+cc < c.ltr := by
      have : (q+1)*5^c.n ≤ c.cat*5^c.n := Nat.mul_le_mul_right _ hq
      have := c.hum
      rw [Nat.succ_mul] at *
      omega
    rw [μ3, rr3, hμ1o _ (Or.inl this)]
    exact ⟨b1, hr1 b2⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM4MStep` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `keyTab` (M4): the test and the mark of a mask
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M4C lim B) (mem0 : ℕ → ℤ) (live0 : Set ℤ)

open Classical in
set_option maxHeartbeats 4000000 in
theorem m4_mark (hB : (B : ℤ) ≤ lim.word) (x m p W : ℕ) (tb : ℕ → ℕ → Prop) (hx : x < 5^c.n) :
    HT lim P d (Stmt.ite (Cn.eq (v 25 -' v 32) (v 10)).cond (smStmt [.st m4Cell (k 1)]) .skip)
      (M4MP2 c mem0 live0 x m p W tb) (fun _ => 60) (M4MPost c mem0 live0 x m p W tb · ·) := by
  have hws := c.hws; have hum := c.hum; have hBs := c.hBs; have h5B := c.h5B
  have eb : c.ba = c.ws+5*c.n+14 := rfl
  have hnle : c.n ≤ B := by
    have := Nat.le_mul_of_pos_right c.n (show 0 < c.L+3 by omega); omega
  refine HT.mono (HT.ite (B := B) hB (Cn.eq (v 25 -' v 32) (v 10))
    (S1 := smStmt [.st m4Cell (k 1)]) (S2 := .skip) (pre := M4MP2 c mem0 live0 x m p W tb)
    (T := fun _ => 40) (post := M4MPost c mem0 live0 x m p W tb) (fun s hs => ?_) ?_ ?_)
    (fun s hs => hs) (fun s _ => by simp [Cn.cost, Expr.cost]) (fun s s' _ h => h)
  · obtain ⟨hst, h20, h25, h10, hp, hWB, h32, h33, hArr, hTab⟩ := hs
    have hnle : c.n ≤ B := by
      have := Nat.le_mul_of_pos_right c.n (show 0 < c.L+3 by omega); omega
    have hle : s.ρ 32 ≤ s.ρ 25 := by rw [h32, h25]; exact m4_bits_le c.n x m
    simp only [Cn.ok, slRok, slEv]
    have h25le : s.ρ 25 ≤ c.n := by rw [h25]; exact m4nnX_le c.n x
    refine ⟨⟨trivial, trivial, hle, by omega⟩, trivial⟩
  · refine HT.smQT (m5E 0) hB _ _ 40 _ ?_
    rintro s ⟨⟨hst, h20, h25, h10, hp, hWB, h32, h33, hArr, hTab⟩, hb⟩
    have hst0 := hst
    obtain ⟨⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r11, r12, r13, r14, r15, r16, r17, r18⟩,
      ⟨tw5, tw2, tpm, ti5, ti2⟩, ag, hl⟩ := hst
    have hcl : m4codeX c.n x m < 5^c.n := m4codeX_lt c.n x m
    have hcell : p*5^c.n+m4codeX c.n x m < c.cat*5^c.n := by
      have : (p+1)*5^c.n ≤ c.cat*5^c.n := Nat.mul_le_mul_right _ hp
      nlinarith
    have eA : slEv s.ρ m4Cell = c.kt+p*5^c.n+m4codeX c.n x m := by
      simp [m4Cell, slEv, r2, r18, h20, h33]
    have hcond : s.ρ 25 - s.ρ 32 = s.ρ 10 := by
      have h := hb; simp [Cn.b, Cn.eq, slEv] at h; first | exact h | exact decide_eq_true_iff.mp h
    refine smOkQT_cons _ (T1 := 30) (T2 := 10) ?_ ?_ (fun s1 e1 => smOkQT_nil _ ?_) (by omega)
    · simp only [Sm.ok]
      refine ⟨?_, ?_, ?_⟩
      · simp [slRok, m4Cell, slEv, r2, r18, h20, h33]; omega
      · simp [slRok]; exact le_trans (by norm_num) (show 1 ≤ B by omega)
      · rw [eA]; omega
    · simp [Sm.cost, Expr.cost, m4Cell]
    · have es : s1 = ⟨s.ρ, Function.update s.μ (slEv s.ρ m4Cell) (slEv s.ρ (k 1)),
          insert ((slEv s.ρ m4Cell : ℕ) : ℤ) s.r⟩ := by rw [e1]; rfl
      have hcellN : c.kt+p*5^c.n+m4codeX c.n x m < c.kt+c.cat*5^c.n := by omega
      refine ⟨?_, fun y _ _ _ => by rw [es], ?_, ?_, ?_, ?_⟩
      · refine M4St.frame c hst0 c.ba (by simp [M4C.ba, M4C.ltr] <;> omega) (fun z hz _ => ?_)
          (by rw [es]; exact Set.subset_insert _ _) (fun y hy => by rw [es])
        rw [es]; simp only [Function.update_apply]; rw [if_neg]; rw [eA]; omega
      · intro k hk
        obtain ⟨a1, a2, a3, a4⟩ := hArr k hk
        rw [es]
        simp only [Function.update_apply]
        rw [if_neg (by rw [eA]; simp [M4C.ltr] at *; omega), if_neg (by rw [eA]; simp [M4C.ltr] at *; omega)]
        exact ⟨a1, Set.mem_insert_of_mem _ a2, a3, Set.mem_insert_of_mem _ a4⟩
      · intro q hq cc hcc
        obtain ⟨b1, b2⟩ := hTab q hq cc hcc
        rw [es]
        simp only [Function.update_apply]
        have hq1 : (q+1)*5^c.n ≤ c.cat*5^c.n := Nat.mul_le_mul_right _ hq
        by_cases hq' : q = p ∧ cc = m4codeX c.n x m
        · obtain ⟨rfl, rfl⟩ := hq'
          have : c.kt+q*5^c.n+m4codeX c.n x m = slEv s.ρ m4Cell := by rw [eA]
          rw [this, if_pos rfl]
          refine ⟨?_, Set.mem_insert _ _⟩
          rw [if_pos (Or.inr ⟨rfl, by simpa [h25, h32, h10] using hcond, rfl⟩)]
          simp [slEv]
        · have hne : c.kt+q*5^c.n+cc ≠ slEv s.ρ m4Cell := by
            rw [eA]; intro h
            have : q*5^c.n+cc = p*5^c.n+m4codeX c.n x m := by omega
            apply hq'
            have hq5 : 0 < 5^c.n := by positivity
            have e1 : (q*5^c.n+cc)/5^c.n = q := by
              rw [Nat.mul_comm, Nat.mul_add_div hq5, Nat.div_eq_of_lt hcc, add_zero]
            have e2 : (p*5^c.n+m4codeX c.n x m)/5^c.n = p := by
              rw [Nat.mul_comm, Nat.mul_add_div hq5, Nat.div_eq_of_lt hcl, add_zero]
            have hqp : q = p := by rw [← e1, ← e2, this]
            refine ⟨hqp, ?_⟩
            subst hqp; omega
          rw [if_neg hne]
          refine ⟨?_, Set.mem_insert_of_mem _ b2⟩
          rw [b1]
          have : ¬ (q = p ∧ s.ρ 25 - s.ρ 32 = s.ρ 10 ∧ cc = m4codeX c.n x m) := fun h => hq' ⟨h.1, h.2.2⟩
          simp only [h25, h32, h10] at this
          by_cases ht : tb q cc
          · simp [ht]
          · simpa [ht] using this
      · rw [es]; exact Set.subset_insert _ _
      · intro z hz _
        rw [es]; simp only [Function.update_apply]; rw [if_neg]; rw [eA]; omega
  · -- skip branch
    refine HT.mono (HT.skip (lim := lim) (P := P) (d := d)) (fun s hs => hs.1) (fun s _ => by omega)
      (fun s s' hs h => ?_)
    obtain ⟨⟨hst, h20, h25, h10, hp, hWB, h32, h33, hArr, hTab⟩, hb⟩ := hs
    have hcond : ¬ (s.ρ 25 - s.ρ 32 = s.ρ 10) := by
      intro h; simp [Cn.b, Cn.eq, slEv, h] at hb
    subst h
    refine ⟨hst, fun y _ _ _ => rfl, hArr, fun q hq cc hcc => ?_, subset_rfl, fun z _ _ => rfl⟩
    obtain ⟨b1, b2⟩ := hTab q hq cc hcc
    refine ⟨?_, b2⟩
    rw [b1]
    have : ¬ (q = p ∧ m4nnX c.n x - ∑ k ∈ Finset.range c.n,
        h2q3m5Dg m 2 k * m4nzf (h2q3m5Dg x 5 k) = W ∧ cc = m4codeX c.n x m) := fun h => by
      apply hcond; rw [h25, h32, h10]; exact h.2.1
    by_cases ht : tb q cc
    · simp [ht]
    · simpa [ht] using this

set_option maxHeartbeats 4000000 in
theorem m4_mbody (hB : (B : ℤ) ≤ lim.word) (hI : M5Inst P a) (hd : d < lim.depth)
    (x m p W : ℕ) (tb : ℕ → ℕ → Prop) (hx : x < 5^c.n) :
    HT lim P d (m4MBody a) (M4MPre c mem0 live0 x m p W tb)
      (fun _ => 400*c.n+360) (M4MPost c mem0 live0 x m p W tb) := by
  refine HT.seq (HT.smQT (m5E a) hB (m4PreM a) (M4MPre c mem0 live0 x m p W tb) (400*c.n+300)
    (fun s s1 => M4MMid c mem0 live0 x m s s1) (fun s hs => m4_pre c mem0 live0 hB hI hd x m p W tb s hs))
    (m4_mark c mem0 live0 hB x m p W tb hx) (fun s hs => hs)
    (fun s s1 hs hq => m4_mid_p2 c mem0 live0 hB x m p W tb s s1 hs hq) (fun s _ => by omega)
    (fun s s1 _ _ => by omega) (fun s s1 s2 hs hq h2 => ?_)
  obtain ⟨hst2, hρ2, hA2, hT2, hr2, hF2⟩ := h2
  obtain ⟨-, -, -, hδ, hμo, hr1, -⟩ := hq
  refine ⟨hst2, fun y h1 h2 h3 => ?_, hA2, hT2, hr1.trans hr2, fun z hz1 hz2 => ?_⟩
  · rw [hρ2 y h1 h2 h3, hδ y h1 h2 h3]
  · rw [hF2 z hz1 hz2, hμo z hz2]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM4MLoop` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `keyTab` (M4): the loop over the masks of one owner word
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M4C lim B) (mem0 : ℕ → ℤ) (live0 : Set ℤ)

theorem M4Tab.congr {s : SlSt} {tb tb' : ℕ → ℕ → Prop} (h : M4Tab c s tb)
    (e : ∀ q cc, tb q cc ↔ tb' q cc) : M4Tab c s tb' := by
  intro q hq cc hcc
  obtain ⟨h1, h2⟩ := h q hq cc hcc
  refine ⟨?_, h2⟩
  rw [h1]
  by_cases t : tb q cc
  · simp [t, (e q cc).mp t]
  · have : ¬ tb' q cc := fun h => t ((e q cc).mpr h)
    simp [t, this]

/-- The marks of the masks below `j`. -/
def m4tbj (n W p x : ℕ) (tb : ℕ → ℕ → Prop) (j : ℕ) : ℕ → ℕ → Prop := fun q cc =>
  tb q cc ∨ (q = p ∧ ∃ m' < j, m4nnX n x - ∑ k ∈ Finset.range n,
    h2q3m5Dg m' 2 k * m4nzf (h2q3m5Dg x 5 k) = W ∧ cc = m4codeX n x m')

/-- The invariant of the mask loop (register file `R`, marks `tb`). -/
def M4MInv (R : ℕ → ℕ) (r0 : Set ℤ) (μ0 : ℕ → ℤ) (x p W : ℕ) (tb : ℕ → ℕ → Prop) (j : ℕ)
    (s : SlSt) : Prop :=
  M4St c mem0 live0 s ∧ (∀ y, y ≠ 22 → y ≠ 27 → y ≠ 32 → y ≠ 33 → s.ρ y = R y) ∧
  M4Arr c s x ∧ M4Tab c s (m4tbj c.n W p x tb j) ∧ r0 ⊆ s.r ∧
  (∀ z, (z < c.kt ∨ c.kt+c.cat*5^c.n ≤ z) → (z < c.ba ∨ c.ba+3*c.n ≤ z) → s.μ z = μ0 z)

theorem M4St.upd22 {mem0 : ℕ → ℤ} {live0 : Set ℤ} {s : SlSt} (h : M4St c mem0 live0 s) (v : ℕ) :
    M4St c mem0 live0 ⟨Function.update s.ρ 22 v, s.μ, s.r⟩ :=
  M4St.frame c h c.ltr le_rfl (fun z _ _ => rfl) subset_rfl (fun y hy => by
    simp only [Function.update_apply]; rw [if_neg (by omega)])

set_option maxHeartbeats 4000000 in
theorem m4_mloop (hB : (B : ℤ) ≤ lim.word) (hI : M5Inst P a) (hd : d < lim.depth)
    (R : ℕ → ℕ) (r0 : Set ℤ) (μ0 : ℕ → ℤ) (x p W : ℕ) (tb : ℕ → ℕ → Prop) (hx : x < 5^c.n) (hp : p < c.cat) (hWB : W ≤ B)
    (h20 : R 20 = p) (h25 : R 25 = m4nnX c.n x) (h10 : R 10 = W) (h31 : R 31 = 2^c.n) :
    HT lim P d (Stmt.for 22 (v 31) (m4MBody a))
      (fun s => M4MInv c mem0 live0 R r0 μ0 x p W tb 0 s)
      (fun _ => (2^c.n)*(400*c.n+360+10)+20)
      (fun _ s' => M4MInv c mem0 live0 R r0 μ0 x p W tb (2^c.n) s') := by
  have h2n : 2^c.n ≤ 5^c.n := Nat.pow_le_pow_left (by norm_num) _
  have h5B := c.h5B
  have key := HT.for (lim := lim) (P := P) (d := d) (B := B) hB 22 (v 31) (2^c.n) (m4MBody a)
    (fun j s => M4MInv c mem0 live0 R r0 μ0 x p W tb j s) (fun _ => 400*c.n+360)
    (fun j hj s hinv => by
      have := hinv.2.1 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      refine ⟨by simp [slRok], by simp [slEv, this, h31]⟩)
    (fun j hj => ?_)
    (le_trans (by exact_mod_cast h2n.trans h5B) c.hBw)
  · refine HT.mono key (fun s hs => ?_) (fun s hs => ?_) (fun s s' hs h => h.2)
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hs
      refine ⟨M4St.upd22 c h1 0, fun y hy1 hy2 hy3 hy4 => ?_, ?_, ?_, h5, h6⟩
      · simp only [Function.update_apply]; rw [if_neg hy1]; exact h2 y hy1 hy2 hy3 hy4
      · exact h3
      · exact h4
    · have hc : (v 31 : Expr).cost ≤ 3 := by simp [Expr.cost]
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
      generalize 2^c.n = N
      nlinarith
  · refine HT.mono (m4_mbody c mem0 live0 hB hI hd x j p W (m4tbj c.n W p x tb j) hx)
      (fun s hs => ?_) (fun s _ => le_rfl) (fun s s' hs h => ?_)
    · obtain ⟨⟨hst, hR, hA, hT, hr0, hF0⟩, h22⟩ := hs
      refine ⟨hst, by rw [hR 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num), h20], h22,
        by rw [hR 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num), h25],
        by rw [hR 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num), h10], hp, hj, hx, hWB, hA, hT⟩
    · obtain ⟨⟨hst, hR, hA, hT, hr0, hF0⟩, h22⟩ := hs
      obtain ⟨hst', hρ, hA', hT', hr', hF'⟩ := h
      have hρ22 : s'.ρ 22 = j := by
        rw [hρ 22 (by norm_num) (by norm_num) (by norm_num)]; exact h22
      refine ⟨hρ22, M4St.upd22 c hst' (j+1), fun y h1 h2 h3 h4 => ?_, hA', ?_, hr0.trans hr', fun z hz1 hz2 => by rw [hF' z hz1 hz2, hF0 z hz1 hz2]⟩
      · simp only [Function.update_apply]; rw [if_neg h1, hρ y h2 h3 h4, hR y h1 h2 h3 h4]
      · refine M4Tab.congr c hT' (fun q cc => ?_)
        unfold m4tbj
        constructor
        · rintro ((h | ⟨hq, m', hm', hh⟩) | ⟨hq, hh1, hh2⟩)
          · exact Or.inl h
          · exact Or.inr ⟨hq, m', by omega, hh⟩
          · exact Or.inr ⟨hq, j, by omega, hh1, hh2⟩
        · rintro (h | ⟨hq, m', hm', hh⟩)
          · exact Or.inl (Or.inl h)
          · by_cases hmj : m' < j
            · exact Or.inl (Or.inr ⟨hq, m', hmj, hh⟩)
            · have : m' = j := by omega
              subst this; exact Or.inr ⟨hq, hh⟩
/-- The mask loop from any state satisfying the pre-conditions. -/
theorem m4_mloop' (hB : (B : ℤ) ≤ lim.word) (hI : M5Inst P a) (hd : d < lim.depth)
    (x p W : ℕ) (tb : ℕ → ℕ → Prop) (hx : x < 5^c.n) (hp : p < c.cat) (hWB : W ≤ B) :
    HT lim P d (Stmt.for 22 (v 31) (m4MBody a))
      (fun s => M4St c mem0 live0 s ∧ s.ρ 20 = p ∧ s.ρ 25 = m4nnX c.n x ∧ s.ρ 10 = W ∧
        s.ρ 31 = 2^c.n ∧ M4Arr c s x ∧ M4Tab c s tb)
      (fun _ => (2^c.n)*(400*c.n+360+10)+20)
      (fun s s' => M4St c mem0 live0 s' ∧ (∀ y, y ≠ 22 → y ≠ 27 → y ≠ 32 → y ≠ 33 → s'.ρ y = s.ρ y) ∧
        M4Arr c s' x ∧ M4Tab c s' (m4tbj c.n W p x tb (2^c.n)) ∧ s.r ⊆ s'.r ∧
        (∀ z, (z < c.kt ∨ c.kt+c.cat*5^c.n ≤ z) → (z < c.ba ∨ c.ba+3*c.n ≤ z) → s'.μ z = s.μ z)) := by
  intro s r0 hr hs
  obtain ⟨h1, h20, h25, h10, h31, hA, hT⟩ := hs
  have := m4_mloop c mem0 live0 hB hI hd s.ρ s.r s.μ x p W tb hx hp hWB h20 h25 h10 h31
    s r0 hr ⟨h1, fun y _ _ _ _ => rfl, hA, ?_, subset_rfl, fun z _ _ => rfl⟩
  · exact this
  · exact hT.congr c (fun q cc => by unfold m4tbj; simp)

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM4SBody` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `keyTab` (M4): one sample of one prefix
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M4C lim B) (mem0 : ℕ → ℤ) (live0 : Set ℤ)

/-- The marks after the sample `x`. -/
def m4tbS (n W p x : ℕ) (E : ℕ → ℕ) (tb : ℕ → ℕ → Prop) : ℕ → ℕ → Prop := fun q cc =>
  tb q cc ∨ (q = p ∧ ∃ m' < 2^n, m4hit n E W x m' cc)

/-- The state between the decode and the test. -/
def M4S2 (x p W : ℕ) (E : ℕ → ℕ) (tb : ℕ → ℕ → Prop) (s : SlSt) : Prop :=
  M4St c mem0 live0 s ∧ s.ρ 25 = m4nnX c.n x ∧
  s.ρ 26 = ∑ k ∈ Finset.range c.n, E k * m4nzf (h2q3m5Dg x 5 k) ∧ s.ρ 10 = W ∧
  s.ρ 31 = 2^c.n ∧ s.ρ 20 = p ∧ M4Arr c s x ∧ M4Bb c s E ∧ M4Tab c s tb ∧
  p < c.cat ∧ x < 5^c.n ∧ W ≤ B

def M4SPost2 (x p W : ℕ) (E : ℕ → ℕ) (tb : ℕ → ℕ → Prop) (s s' : SlSt) : Prop :=
  M4St c mem0 live0 s' ∧ (∀ y, y ≠ 22 → y ≠ 27 → y ≠ 32 → y ≠ 33 → s'.ρ y = s.ρ y) ∧
  M4Bb c s' E ∧ M4Tab c s' (m4tbS c.n W p x E tb) ∧ s.r ⊆ s'.r

set_option maxHeartbeats 4000000 in
theorem m4_stest (hB : (B : ℤ) ≤ lim.word) (hI : M5Inst P a) (hd : d < lim.depth)
    (x p W : ℕ) (E : ℕ → ℕ) (tb : ℕ → ℕ → Prop) (hx : x < 5^c.n) (hp : p < c.cat) (hWB : W ≤ B) :
    HT lim P d (Stmt.ite (Cn.eq (v 26) (k 0)).cond (Stmt.for 22 (v 31) (m4MBody a)) .skip)
      (M4S2 c mem0 live0 x p W E tb)
      (fun _ => (2^c.n)*(400*c.n+360+10)+40) (M4SPost2 c mem0 live0 x p W E tb) := by
  have hnle : c.n ≤ B := by
    have := Nat.le_mul_of_pos_right c.n (show 0 < c.L+3 by omega); have := c.hnB; omega
  refine HT.ite (B := B) hB (Cn.eq (v 26) (k 0)) (S1 := Stmt.for 22 (v 31) (m4MBody a)) (S2 := .skip)
    (pre := M4S2 c mem0 live0 x p W E tb) (T := fun _ => (2^c.n)*(400*c.n+360+10)+20)
    (post := M4SPost2 c mem0 live0 x p W E tb) (fun s hs => ?_) ?_ ?_ |>.mono (fun s hs => hs)
    (fun s _ => by simp [Cn.cost, Expr.cost]; omega) (fun s s' _ h => h)
  · simp only [Cn.ok, slRok]
    exact ⟨trivial, by omega⟩
  · refine HT.mono (m4_mloop' c mem0 live0 hB hI hd x p W tb hx hp hWB) (fun s hs => ?_) (fun s _ => le_rfl)
      (fun s s' hs h => ?_)
    · obtain ⟨⟨hst, h25, h26, h10, h31, h20, hA, hBb, hT, -⟩, hb⟩ := hs
      exact ⟨hst, h20, h25, h10, h31, hA, hT⟩
    · obtain ⟨⟨hst, h25, h26, h10, h31, h20, hA, hBb, hT, -⟩, hb⟩ := hs
      obtain ⟨hst', hρ, hA', hT', hr', hF'⟩ := h
      have h26z : s.ρ 26 = 0 := by
        have h := hb; simp [Cn.b, Cn.eq, slEv] at h; first | exact h | exact decide_eq_true_iff.mp h
      have hz : ∑ k ∈ Finset.range c.n, E k * m4nzf (h2q3m5Dg x 5 k) = 0 := by rw [← h26, h26z]
      refine ⟨hst', hρ, fun k hk => ?_, ?_, hr'⟩
      · obtain ⟨b1, b2, b3⟩ := hBb k hk
        have hk1 : c.bb + k < c.kt ∨ c.kt + c.cat*5^c.n ≤ c.bb + k := Or.inr (by have := c.hum; have : c.ws ≤ c.bb := (by simp [M4C.bb]; omega); omega)
        refine ⟨by rw [hF' _ hk1 (Or.inr (by simp [M4C.bb, M4C.ba]; omega))]; exact b1, hr' b2, b3⟩
      · refine hT'.congr c (fun q cc => ?_)
        unfold m4tbj m4tbS m4hit
        constructor
        · rintro (h | ⟨hq, m', hm', hh⟩)
          · exact Or.inl h
          · exact Or.inr ⟨hq, m', hm', by rw [hz]; exact ⟨rfl, hh⟩⟩
        · rintro (h | ⟨hq, m', hm', hh1, hh⟩)
          · exact Or.inl h
          · exact Or.inr ⟨hq, m', hm', hh⟩
  · refine HT.mono (HT.skip (lim := lim) (P := P) (d := d)) (fun s hs => hs.1) (fun s _ => by omega)
      (fun s s' hs h => ?_)
    obtain ⟨⟨hst, h25, h26, h10, h31, h20, hA, hBb, hT, -⟩, hb⟩ := hs
    subst h
    have hnz : ¬ (∑ k ∈ Finset.range c.n, E k * m4nzf (h2q3m5Dg x 5 k) = 0) := by
      rw [← h26]; intro h; simp [Cn.b, Cn.eq, slEv, h] at hb
    refine ⟨hst, fun y _ _ _ _ => rfl, hBb, hT.congr c (fun q cc => ?_), subset_rfl⟩
    unfold m4tbS m4hit
    constructor
    · exact Or.inl
    · rintro (h | ⟨hq, m', hm', hh, -⟩)
      · exact h
      · exact absurd hh hnz

def M4SPost (x p W : ℕ) (E : ℕ → ℕ) (tb : ℕ → ℕ → Prop) (s s' : SlSt) : Prop :=
  M4St c mem0 live0 s' ∧
  (∀ y, y ≠ 22 → y ≠ 27 → y ≠ 32 → y ≠ 33 → y ≠ 25 → y ≠ 26 → y ≠ 37 → s'.ρ y = s.ρ y) ∧
  M4Bb c s' E ∧ M4Tab c s' (m4tbS c.n W p x E tb) ∧ s.r ⊆ s'.r

set_option maxHeartbeats 4000000 in
theorem m4_sbody (hB : (B : ℤ) ≤ lim.word) (hI : M5Inst P a) (hd : d < lim.depth)
    (x sI p ptr W : ℕ) (E : ℕ → ℕ) (tb : ℕ → ℕ → Prop) (hx : x < 5^c.n) (hp : p < c.cat)
    (hWB : W ≤ B) :
    HT lim P d (m4SBody a) (M4SPreC c mem0 live0 x sI p ptr W E tb)
      (fun _ => 500*c.n+400+((2^c.n)*(400*c.n+360+10)+40)) (M4SPost c mem0 live0 x p W E tb) := by
  refine HT.seq (HT.smQT (m5E a) hB (m4PreS a) (M4SPreC c mem0 live0 x sI p ptr W E tb) (500*c.n+400)
    (fun s s1 => M4SMid c mem0 live0 x E tb s s1)
    (fun s hs => m4_preS c mem0 live0 hB hI hd x sI p ptr W E tb s hs))
    (m4_stest c mem0 live0 hB hI hd x p W E tb hx hp hWB) (fun s hs => hs)
    (fun s s1 hs hq => ?_) (fun s _ => by omega) (fun s s1 _ _ => by omega) (fun s s1 s2 hs hq h2 => ?_)
  · obtain ⟨-, h20, -, -, h10, h31, -⟩ := hs
    obtain ⟨hst1, h37, h25, h26, hδ, -, -, hA, hBb, hT⟩ := hq
    exact ⟨hst1, h25, h26, by rw [hδ 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num), h10],
      by rw [hδ 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num), h31],
      by rw [hδ 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num), h20], hA, hBb, hT, hp, hx, hWB⟩
  · obtain ⟨hst2, hρ2, hB2, hT2, hr2⟩ := h2
    obtain ⟨-, -, -, -, hδ, -, hr1, -⟩ := hq
    exact ⟨hst2, fun y h1 h2 h3 h4 h5 h6 h7 => by rw [hρ2 y h1 h2 h3 h4, hδ y h2 h5 h6 h7],
      hB2, hT2, hr1.trans hr2⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM4SLoop` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `keyTab` (M4): the loop over the samples of one prefix
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M4C lim B) (mem0 : ℕ → ℤ) (live0 : Set ℤ)

theorem M4St.upd {mem0 : ℕ → ℤ} {live0 : Set ℤ} {s : SlSt} (h : M4St c mem0 live0 s) (y v : ℕ)
    (hy : 19 ≤ y) : M4St c mem0 live0 ⟨Function.update s.ρ y v, s.μ, s.r⟩ :=
  M4St.frame c h c.ltr le_rfl (fun z _ _ => rfl) subset_rfl (fun y' hy' => by
    simp only [Function.update_apply]; rw [if_neg (by omega)])

theorem m4mk_step (n W : ℕ) (E : ℕ → ℕ → ℕ) (L : ℕ → List ℕ) (p j q cc : ℕ) (hj : j < (L p).length) :
    m4mk n W E L p (j+1) 0 q cc ↔ m4mk n W E L p j 0 q cc ∨
      (q = p ∧ ∃ m' < 2^n, m4hit n (E p) W ((L p).getD j 0) m' cc) := by
  have hx : (L p)[j]? = some (L p)[j] := List.getElem?_eq_getElem hj
  have ht : (L p).take (j+1) = (L p).take j ++ [(L p)[j]] := by
    rw [List.take_succ, hx]; rfl
  have hg : (L p).getD j 0 = (L p)[j] := by simp [List.getD_eq_getElem?_getD, hx]
  rw [hg]
  unfold m4mk
  constructor
  · rintro (h | ⟨hq, (⟨y, hy, m', hm', hh⟩ | ⟨x, hx', m', hm', hh⟩)⟩)
    · exact Or.inl (Or.inl h)
    · rw [ht] at hy
      rcases List.mem_append.mp hy with hy | hy
      · exact Or.inl (Or.inr ⟨hq, Or.inl ⟨y, hy, m', hm', hh⟩⟩)
      · simp at hy; subst hy; exact Or.inr ⟨hq, m', hm', hh⟩
    · omega
  · rintro ((h | ⟨hq, (⟨y, hy, m', hm', hh⟩ | ⟨x, hx', m', hm', hh⟩)⟩) | ⟨hq, m', hm', hh⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hq, Or.inl ⟨y, by rw [ht]; exact List.mem_append_left _ hy, m', hm', hh⟩⟩
    · omega
    · exact Or.inr ⟨hq, Or.inl ⟨_, by rw [ht]; exact List.mem_append_right _ (List.mem_singleton_self _), m', hm', hh⟩⟩

/-- The invariant of the sample loop. -/
def M4SInv (R : ℕ → ℕ) (r0 : Set ℤ) (Em : ℕ → ℕ → ℕ) (L : ℕ → List ℕ) (p W : ℕ) (j : ℕ)
    (s : SlSt) : Prop :=
  M4St c mem0 live0 s ∧
  (∀ y, y ≠ 21 → y ≠ 22 → y ≠ 27 → y ≠ 32 → y ≠ 33 → y ≠ 25 → y ≠ 26 → y ≠ 37 → s.ρ y = R y) ∧
  M4Bb c s (Em p) ∧ M4Tab c s (m4mk c.n W Em L p j 0) ∧ r0 ⊆ s.r

set_option maxHeartbeats 4000000 in
theorem m4_sloop (hB : (B : ℤ) ≤ lim.word) (hI : M5Inst P a) (hd : d < lim.depth)
    (R : ℕ → ℕ) (r0 : Set ℤ) (Em : ℕ → ℕ → ℕ) (L : ℕ → List ℕ) (p ptr W : ℕ)
    (hp : p < c.cat) (hWB : W ≤ B) (h20 : R 20 = p) (h23 : R 23 = ptr) (h10 : R 10 = W)
    (h31 : R 31 = 2^c.n) (h24 : R 24 = (L p).length)
    (hsm : ∀ j < (L p).length, mem0 (ptr+j) = (((L p).getD j 0 : ℕ) : ℤ) ∧
      ((ptr+j : ℕ) : ℤ) ∈ live0)
    (hptr : ptr+(L p).length ≤ c.kt) (hxl : ∀ x ∈ L p, x < 5^c.n) :
    HT lim P d (Stmt.for 21 (v 24) (m4SBody a))
      (fun s => M4SInv c mem0 live0 R r0 Em L p W 0 s)
      (fun _ => (L p).length*(500*c.n+400+((2^c.n)*(400*c.n+360+10)+40)+10)+20)
      (fun _ s' => M4SInv c mem0 live0 R r0 Em L p W (L p).length s') := by
  have hws := c.hws; have hum := c.hum
  have hnle : c.n ≤ B := by
    have := Nat.le_mul_of_pos_right c.n (show 0 < c.L+3 by omega); have := c.hnB; omega
  have hlenB : (L p).length ≤ B := by
    have := hptr; have := c.hBs; omega
  have key := HT.for (lim := lim) (P := P) (d := d) (B := B) hB 21 (v 24) (L p).length (m4SBody a)
    (fun j s => M4SInv c mem0 live0 R r0 Em L p W j s)
    (fun _ => 500*c.n+400+((2^c.n)*(400*c.n+360+10)+40))
    (fun j hj s hinv => by
      have := hinv.2.1 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
      exact ⟨by simp [slRok], by simp [slEv, this, h24]⟩)
    (fun j hj => ?_)
    (le_trans (by exact_mod_cast hlenB) c.hBw)
  · refine HT.mono key (fun s hs => ?_) (fun s hs => ?_) (fun s s' hs h => h.2)
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hs
      refine ⟨M4St.upd c h1 21 0 (by norm_num), fun y hy1 hy2 hy3 hy4 hy5 hy6 hy7 hy8 => ?_, h3, h4, h5⟩
      simp only [Function.update_apply]; rw [if_neg hy1]; exact h2 y hy1 hy2 hy3 hy4 hy5 hy6 hy7 hy8
    · have hc : (v 24 : Expr).cost ≤ 3 := by simp [Expr.cost]
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
      generalize (L p).length = N
      nlinarith
  · have hjx : (L p).getD j 0 ∈ L p := by
      rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
    refine HT.mono (m4_sbody c mem0 live0 hB hI hd ((L p).getD j 0) j p ptr W (Em p)
      (m4mk c.n W Em L p j 0) (hxl _ hjx) hp hWB) (fun s hs => ?_) (fun s _ => le_rfl)
      (fun s s' hs h => ?_)
    · obtain ⟨⟨hst, hR, hBb, hT, hr0⟩, h21⟩ := hs
      have hkt : ptr+j < c.kt := by omega
      obtain ⟨hmj, hlj⟩ := hsm j hj
      have hag := hst.2.2.1 (ptr+j) (Or.inl hkt) (Or.inl (by omega))
      refine ⟨hst, by rw [hR 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h20],
        h21, by rw [hR 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h23],
        by rw [hR 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h10],
        by rw [hR 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h31],
        by rw [hag, hmj], hst.2.2.2 hlj, by omega, hxl _ hjx, hp, hWB, hBb, hT⟩
    · obtain ⟨⟨hst, hR, hBb, hT, hr0⟩, h21⟩ := hs
      obtain ⟨hst', hρ, hBb', hT', hr'⟩ := h
      have hρ21 : s'.ρ 21 = j := by
        rw [hρ 21 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact h21
      refine ⟨hρ21, M4St.upd c hst' 21 (j+1) (by norm_num), fun y h1 h2 h3 h4 h5 h6 h7 h8 => ?_, hBb',
        ?_, hr0.trans hr'⟩
      · simp only [Function.update_apply]; rw [if_neg h1, hρ y h2 h3 h4 h5 h6 h7 h8, hR y h1 h2 h3 h4 h5 h6 h7 h8]
      · exact hT'.congr c (fun q cc => by
          unfold m4tbS
          rw [m4mk_step c.n W Em L p j q cc hj])

/-- The sample loop from any state satisfying the pre-conditions. -/
theorem m4_sloop' (hB : (B : ℤ) ≤ lim.word) (hI : M5Inst P a) (hd : d < lim.depth)
    (Em : ℕ → ℕ → ℕ) (L : ℕ → List ℕ) (p ptr W : ℕ)
    (hp : p < c.cat) (hWB : W ≤ B)
    (hsm : ∀ j < (L p).length, mem0 (ptr+j) = (((L p).getD j 0 : ℕ) : ℤ) ∧
      ((ptr+j : ℕ) : ℤ) ∈ live0)
    (hptr : ptr+(L p).length ≤ c.kt) (hxl : ∀ x ∈ L p, x < 5^c.n) :
    HT lim P d (Stmt.for 21 (v 24) (m4SBody a))
      (fun s => M4St c mem0 live0 s ∧ s.ρ 20 = p ∧ s.ρ 23 = ptr ∧ s.ρ 10 = W ∧ s.ρ 31 = 2^c.n ∧
        s.ρ 24 = (L p).length ∧ M4Bb c s (Em p) ∧ M4Tab c s (m4mk c.n W Em L p 0 0 ))
      (fun _ => (L p).length*(500*c.n+400+((2^c.n)*(400*c.n+360+10)+40)+10)+20)
      (fun s s' => M4St c mem0 live0 s' ∧
        (∀ y, y ≠ 21 → y ≠ 22 → y ≠ 27 → y ≠ 32 → y ≠ 33 → y ≠ 25 → y ≠ 26 → y ≠ 37 →
          s'.ρ y = s.ρ y) ∧ M4Bb c s' (Em p) ∧ M4Tab c s' (m4mk c.n W Em L p (L p).length 0) ∧
        s.r ⊆ s'.r) := by
  intro s r0 hr hs
  obtain ⟨h1, h20, h23, h10, h31, h24, hB', hT⟩ := hs
  exact m4_sloop c mem0 live0 hB hI hd s.ρ s.r Em L p ptr W hp hWB h20 h23 h10 h31 h24 hsm hptr hxl
    s r0 hr ⟨h1, fun y _ _ _ _ _ _ _ _ => rfl, hB', hT, subset_rfl⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM4Fill` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `keyTab` (M4): the zero fill of the table
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M4C lim B) (mem0 : ℕ → ℤ) (live0 : Set ℤ)

def M4FInv (R : ℕ → ℕ) (r0 : Set ℤ) (j : ℕ) (s : SlSt) : Prop :=
  M4St c mem0 live0 s ∧ (∀ y, y ≠ 19 → s.ρ y = R y) ∧
  (∀ z < j, s.μ (c.kt+z) = 0 ∧ ((c.kt+z : ℕ) : ℤ) ∈ s.r) ∧ r0 ⊆ s.r

theorem M4Tab.zero {s : SlSt} (h : ∀ z < c.cat*5^c.n, s.μ (c.kt+z) = 0 ∧ ((c.kt+z : ℕ) : ℤ) ∈ s.r) :
    M4Tab c s (m4mk c.n 0 (fun _ _ => 0) (fun _ => []) 0 0 0) := by
  intro q hq cc hcc
  have hz : q*5^c.n+cc < c.cat*5^c.n := by
    have : (q+1)*5^c.n ≤ c.cat*5^c.n := Nat.mul_le_mul_right _ hq
    nlinarith
  obtain ⟨h1, h2⟩ := h _ hz
  rw [show c.kt+q*5^c.n+cc = c.kt+(q*5^c.n+cc) by ring]
  exact ⟨by rw [h1]; simp [m4mk_zero], h2⟩

set_option maxHeartbeats 4000000 in
theorem m4_fill (hB : (B : ℤ) ≤ lim.word) (R : ℕ → ℕ) (r0 : Set ℤ) (hR9 : R 9 = c.cat)
    (hR18 : R 18 = 5^c.n) (hR2 : R 2 = c.kt) :
    HT lim P d (Stmt.for 19 (v 9 *' v 18) (smStmt m4Fill))
      (fun s => M4FInv c mem0 live0 R r0 0 s)
      (fun _ => c.cat*5^c.n*40+30)
      (fun _ s' => M4FInv c mem0 live0 R r0 (c.cat*5^c.n) s') := by
  have hum := c.hum; have hBs := c.hBs; have hws := c.hws
  have hN : c.cat*5^c.n ≤ B := by omega
  have key := HT.for (lim := lim) (P := P) (d := d) (B := B) hB 19 (v 9 *' v 18) (c.cat*5^c.n)
    (smStmt m4Fill) (fun j s => M4FInv c mem0 live0 R r0 j s) (fun _ => 20)
    (fun j hj s hinv => by
      have h9 := hinv.2.1 9 (by norm_num); have h18 := hinv.2.1 18 (by norm_num)
      refine ⟨⟨trivial, trivial, by simp [slEv, h9, h18, hR9, hR18]; omega⟩, by simp [slEv, h9, h18, hR9, hR18]⟩)
    (fun j hj => ?_)
    (le_trans (by exact_mod_cast hN) c.hBw)
  · refine HT.mono key (fun s hs => ?_) (fun s hs => ?_) (fun s s' hs h => h.2)
    · obtain ⟨h1, h2, h3, h4⟩ := hs
      refine ⟨M4St.upd c h1 19 0 (by norm_num), fun y hy => ?_, fun z hz => by omega, h4⟩
      simp only [Function.update_apply]; rw [if_neg hy]; exact h2 y hy
    · have hc : (v 9 *' v 18 : Expr).cost ≤ 10 := by simp [Expr.cost]
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
      generalize c.cat*5^c.n = N at *
      nlinarith [Nat.mul_le_mul_left N hc]
  · refine HT.smQT (m5E 0) hB _ _ 20 _ ?_
    rintro s ⟨⟨hst, hR, hcell, hr0⟩, h19⟩
    have hst0 := hst
    obtain ⟨⟨r0', r1, r2, r3, r4, r5, r6, r7, r8, r9, r11, r12, r13, r14, r15, r16, r17, r18⟩,
      ⟨tw5, tw2, tpm, ti5, ti2⟩, ag, hl⟩ := hst
    unfold m4Fill
    refine smOkQT_cons _ (T1 := 20) (T2 := 0) ?_ ?_ (fun s1 e1 => smOkQT_nil _ ?_) (by omega)
    · simp only [Sm.ok, slRok, slEv, r2, h19]
      and_intros <;> first | trivial | omega
    · simp [Sm.cost, Expr.cost]
    · have es : s1 = ⟨s.ρ, Function.update s.μ (c.kt+j) 0, insert ((c.kt+j : ℕ) : ℤ) s.r⟩ := by
        rw [e1]; simp [Sm.step, slEv, r2, h19]
      have hjk : j < c.cat*5^c.n := hj
      have hst1 : M4St c mem0 live0 s1 := by
        refine M4St.frame c hst0 c.ltr le_rfl (fun z hz _ => ?_) (by rw [es]; exact Set.subset_insert _ _)
          (fun y hy => by rw [es])
        rw [es]; simp only [Function.update_apply]; rw [if_neg]; omega
      refine ⟨by rw [es]; exact h19, M4St.upd c hst1 19 (j+1) (by norm_num), fun y hy => ?_, fun z hz => ?_, ?_⟩
      · simp only [Function.update_apply]; rw [if_neg hy, es]; exact hR y hy
      · show s1.μ (c.kt+z) = 0 ∧ _
        rw [es]; simp only [Function.update_apply]
        by_cases hzj : z = j
        · subst hzj; simp
        · rw [if_neg (by omega)]
          obtain ⟨a1, a2⟩ := hcell z (by omega)
          exact ⟨a1, Set.mem_insert_of_mem _ a2⟩
      · show r0 ⊆ s1.r
        rw [es]; exact hr0.trans (Set.subset_insert _ _)

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM4Sum` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `keyTab` (M4): the sum of the owner additions
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M4C lim B) (mem0 : ℕ → ℤ) (live0 : Set ℤ)

def M4SumInv (R : ℕ → ℕ) (wv : ℕ → ℕ) (t : ℕ) (s : SlSt) : Prop :=
  M4St c mem0 live0 s ∧ s.ρ 10 = ∑ d ∈ Finset.range t, wv d ∧
  (∀ y, y ≠ 10 → y ≠ 24 → y ≠ 27 → s.ρ y = R y)

set_option maxHeartbeats 4000000 in
theorem m4_sumloop (hB : (B : ℤ) ≤ lim.word) (R : ℕ → ℕ) (wv : ℕ → ℕ) (hR0 : R 0 = c.u) (hR6 : R 6 = c.L)
    (hw : ∀ t ≤ c.L, mem0 (c.u+12+c.L+t) = (wv t : ℤ) ∧ ((c.u+12+c.L+t : ℕ) : ℤ) ∈ live0)
    (hW : ∑ t ∈ Finset.range (c.L+1), wv t + c.n ≤ B) :
    HT lim P d (Stmt.for 24 (v 6 +' k 1) (smStmt m4SumBody))
      (fun s => M4SumInv c mem0 live0 R wv 0 s)
      (fun _ => (c.L+1)*50+10)
      (fun _ s' => M4SumInv c mem0 live0 R wv (c.L+1) s') := by
  have hctx := c.hctx; have htop := c.htop; have hum := c.hum; have hws := c.hws; have hBs := c.hBs
  have hLB : c.L + 1 ≤ B := by omega
  have hpart : ∀ t, t ≤ c.L+1 → ∑ d ∈ Finset.range t, wv d ≤ ∑ d ∈ Finset.range (c.L+1), wv d :=
    fun t ht => Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr ht)
  have key := HT.for (lim := lim) (P := P) (d := d) (B := B) hB 24 (v 6 +' k 1) (c.L+1)
    (smStmt m4SumBody) (fun t s => M4SumInv c mem0 live0 R wv t s) (fun _ => 40)
    (fun t ht s hinv => by
      have := hinv.2.2 6 (by norm_num) (by norm_num) (by norm_num)
      exact ⟨by simp [slRok, slEv, this, hR6]; omega, by simp [slEv, this, hR6]⟩)
    (fun t ht => ?_)
    (le_trans (by exact_mod_cast hLB) c.hBw)
  · refine HT.mono key (fun s hs => ?_) (fun s hs => ?_) (fun s s' hs h => h.2)
    · obtain ⟨h1, h2, h3⟩ := hs
      refine ⟨M4St.upd c h1 24 0 (by norm_num), by simpa [Function.update_apply] using h2,
        fun y hy1 hy2 hy3 => ?_⟩
      simp only [Function.update_apply]; rw [if_neg hy2]; exact h3 y hy1 hy2 hy3
    · have h1 : (v 6 +' k 1 : Expr).cost = 3 := by simp [Expr.cost]
      simp only [h1, Finset.sum_const, Finset.card_range, smul_eq_mul]
      omega
  · refine HT.smQT (m5E 0) hB _ _ 40 _ (fun s hs => ?_)
    obtain ⟨⟨hst, h10, hR⟩, h24⟩ := hs
    have hst0 := hst
    obtain ⟨⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r11, r12, r13, r14, r15, r16, r17, r18⟩,
      tabs, ag, hl⟩ := hst
    obtain ⟨hmem0, hlive⟩ := hw t (by omega)
    have hmem : s.μ (c.u+12+c.L+t) = (wv t : ℤ) := by
      rw [ag _ (Or.inl (by omega)) (Or.inl (by omega))]; exact hmem0
    have hrr : ((c.u+12+c.L+t : ℕ) : ℤ) ∈ s.r := hl hlive
    have hp1 := hpart (t+1) (by omega)
    have hp1' : ∑ d ∈ Finset.range t, wv d + wv t ≤ B := by
      rw [← Finset.sum_range_succ]; omega
    unfold m4SumBody
    refine smOkQT_cons _ (T1 := 20) (T2 := 20) ?_ ?_ (fun s1 e1 => ?_) (by omega)
    · simp only [Sm.ok, slRok, slEv, r0, r6, h24]
      and_intros <;> first | trivial | omega | exact hrr | (rw [hmem]; positivity)
    · simp [Sm.cost, Expr.cost]
    have ρ1 : s1.ρ = Function.update s.ρ 27 (wv t) := by
      rw [e1]; simp [Sm.step, slEv, r0, r6, h24, hmem]
    refine smOkQT_cons _ (T1 := 20) (T2 := 0) ?_ ?_ (fun s2 e2 => smOkQT_nil _ ?_) (by omega)
    · simp only [Sm.ok, slRok, slEv, ρ1, Function.update_apply, h10]
      and_intros <;> simp <;> omega
    · simp [Sm.cost, Expr.cost]
    · have ρ2 : s2.ρ = Function.update s1.ρ 10 (∑ d ∈ Finset.range t, wv d + wv t) := by
        rw [e2]; simp [Sm.step, slEv, ρ1, Function.update_apply, h10]
      have μ2 : s2.μ = s.μ := by rw [e2, e1]; rfl
      have rr2 : s2.r = s.r := by rw [e2, e1]; rfl
      have hρ24 : s2.ρ 24 = t := by rw [ρ2]; simp [Function.update_apply, ρ1, h24]
      have hρ2 : ∀ y, y ≠ 10 → y ≠ 27 → s2.ρ y = s.ρ y := fun y h1 h2 => by
        rw [ρ2, ρ1]; simp [Function.update_apply, h1, h2]
      refine ⟨hρ24, ?_, ?_, ?_⟩
      · refine M4St.frame c hst0 c.ltr le_rfl (fun z _ _ => by rw [μ2]) (by rw [rr2])
          (fun y hy => ?_)
        show Function.update s2.ρ 24 (t+1) y = s.ρ y
        simp only [Function.update_apply]; rw [if_neg (by omega), hρ2 y (by omega) (by omega)]
      · show Function.update s2.ρ 24 (t+1) 10 = _
        rw [Function.update_of_ne (by norm_num), ρ2]; simp [Function.update_apply, Finset.sum_range_succ]
      · intro y h1 h2 h3
        show Function.update s2.ρ 24 (t+1) y = R y
        simp only [Function.update_apply]; rw [if_neg h2, hρ2 y h1 h3, hR y h1 h2 h3]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM4PPre` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `keyTab` (M4): the start of a prefix (sample header, erased mask digits)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M4C lim B) (mem0 : ℕ → ℤ) (live0 : Set ℤ)

/-- The static facts of the input memory: sample headers, samples, erased masks. -/
structure M4Sem (W : ℕ) (Em : ℕ → ℕ → ℕ) (L : ℕ → List ℕ) (ptrf Mf : ℕ → ℕ) : Prop where
  hdr : ∀ q < c.cat, mem0 (c.sb+2*q) = (ptrf q : ℤ) ∧ ((c.sb+2*q : ℕ) : ℤ) ∈ live0 ∧
    mem0 (c.sb+2*q+1) = (((L q).length : ℕ) : ℤ) ∧ ((c.sb+2*q+1 : ℕ) : ℤ) ∈ live0
  smp : ∀ q < c.cat, ∀ j < (L q).length, mem0 (ptrf q+j) = (((L q).getD j 0 : ℕ) : ℤ) ∧
    ((ptrf q+j : ℕ) : ℤ) ∈ live0
  ptrle : ∀ q < c.cat, ptrf q + (L q).length ≤ c.kt
  xl : ∀ q < c.cat, ∀ x ∈ L q, x < 5^c.n
  cat : ∀ q < c.cat, mem0 (c.catJ+(c.L+2)*q) = (Mf q : ℤ) ∧ ((c.catJ+(c.L+2)*q : ℕ) : ℤ) ∈ live0
  mlt : ∀ q < c.cat, Mf q < 2^c.n
  em : ∀ q k, Em q k = h2q3m5Dg (Mf q) 2 k
  hW : W ≤ B

def M4PMid (p ptr len : ℕ) (Em : ℕ → ℕ → ℕ) (tb : ℕ → ℕ → Prop) (s s1 : SlSt) : Prop :=
  M4St c mem0 live0 s1 ∧ s1.ρ 23 = ptr ∧ s1.ρ 24 = len ∧
  (∀ y, y ≠ 23 → y ≠ 24 → y ≠ 28 → y ≠ 29 → y ≠ 27 → s1.ρ y = s.ρ y) ∧
  M4Bb c s1 (Em p) ∧ M4Tab c s1 tb ∧ s.r ⊆ s1.r

set_option maxHeartbeats 4000000 in
theorem m4_preP (hB : (B : ℤ) ≤ lim.word) (hI : M5Inst P a) (hd : d < lim.depth)
    (W : ℕ) (Em : ℕ → ℕ → ℕ) (L : ℕ → List ℕ) (ptrf Mf : ℕ → ℕ) (sem : M4Sem c mem0 live0 W Em L ptrf Mf)
    (p : ℕ) (hp : p < c.cat) (tb : ℕ → ℕ → Prop) (s : SlSt)
    (hs : M4St c mem0 live0 s ∧ s.ρ 20 = p ∧ M4Tab c s tb) :
    smOkQT (lim := lim) (P := P) (d := d) (B := B) (m5E a) (m4PreP a) s (300*c.n+200)
      (fun s1 => M4PMid c mem0 live0 p (ptrf p) (L p).length Em tb s s1) := by
  obtain ⟨hst, h20, hTab⟩ := hs
  have hst0 := hst
  obtain ⟨⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r11, r12, r13, r14, r15, r16, r17, r18⟩,
    ⟨tw5, tw2, tpm, ti5, ti2⟩, ag, hl0⟩ := hst
  have hws := c.hws; have hnB := c.hnB; have h5B := c.h5B; have hBs := c.hBs
  have hsp0 := c.en_sp; have hum := c.hum; have hsb := c.hsb; have htop := c.htop
  have hcat := c.hcat
  have ebb : c.bb = c.ws+8*c.n+14 := rfl
  have ep : c.pw2 = c.ws+c.n+1 := rfl
  have ei2 : c.i2 = c.ws+2*c.n+12 := rfl
  have een : c.en = c.ws+11*c.n+14 := rfl
  have h2n : 2^c.n ≤ 5^c.n := Nat.pow_le_pow_left (by norm_num) _
  have hword : ((2^c.n : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h2n.trans h5B) c.hBw
  obtain ⟨hh1, hh2, hh3, hh4⟩ := sem.hdr p hp
  obtain ⟨hc1, hc2⟩ := sem.cat p hp
  have hmlt := sem.mlt p hp
  have ag1 : s.μ (c.sb+2*p) = (ptrf p : ℤ) := by
    rw [ag _ (Or.inl (by omega)) (Or.inl (by omega))]; exact hh1
  have ag2 : s.μ (c.sb+2*p+1) = (((L p).length : ℕ) : ℤ) := by
    rw [ag _ (Or.inl (by omega)) (Or.inl (by omega))]; exact hh3
  have ag3 : s.μ (c.catJ+(c.L+2)*p) = (Mf p : ℤ) := by
    have : (c.L+2)*p+(c.L+2) ≤ (c.L+2)*c.cat := (Nat.mul_succ (c.L+2) p).symm.le.trans (Nat.mul_le_mul_left _ hp)
    rw [ag _ (Or.inl (by omega)) (Or.inl (by omega))]; exact hc1
  have hlt1 : c.sb+2*p < c.kt := by omega
  have hlt2 : c.sb+2*p+1 < c.kt := by omega
  have hlt3 : c.catJ+(c.L+2)*p < c.kt := by
    have : (c.L+2)*p+(c.L+2) ≤ (c.L+2)*c.cat := (Nat.mul_succ (c.L+2) p).symm.le.trans (Nat.mul_le_mul_left _ hp)
    omega
  unfold m4PreP
  refine smOkQT_cons _ (T1 := 20) (T2 := 300*c.n+200-20) ?_ ?_ (fun s0 e0 => ?_) (by omega)
  · simp only [Sm.ok, slRok, slEv, r1, h20]
    and_intros <;> first | trivial | omega | exact hl0 hh2 | (rw [ag1]; positivity)
  · simp [Sm.cost, Expr.cost]
  have ρ0 : s0.ρ = Function.update s.ρ 23 (ptrf p) := by
    rw [e0]; simp [Sm.step, slEv, r1, h20, ag1]
  have μ0 : s0.μ = s.μ := by rw [e0]; rfl
  have rr0 : s0.r = s.r := by rw [e0]; rfl
  refine smOkQT_cons _ (T1 := 20) (T2 := 300*c.n+200-20-20) ?_ ?_ (fun s1 e1 => ?_) (by omega)
  · simp [Sm.ok, slRok, slEv, ρ0, Function.update_apply, r1, h20]
    and_intros <;> first | trivial | omega | (rw [rr0]; exact hl0 hh4) | (rw [μ0, ag2]; positivity)
  · simp [Sm.cost, Expr.cost]
  have ρ1 : s1.ρ = Function.update s0.ρ 24 (L p).length := by
    rw [e1]; simp [Sm.step, slEv, ρ0, Function.update_apply, r1, h20, μ0, ag2]
  have μ1 : s1.μ = s.μ := by rw [e1]; exact μ0
  have rr1 : s1.r = s.r := by rw [e1]; exact rr0
  refine smOkQT_cons _ (T1 := 20) (T2 := 300*c.n+200-20-20-20) ?_ ?_ (fun s2 e2 => ?_) (by omega)
  · simp [Sm.ok, slRok, slEv, ρ1, ρ0, Function.update_apply, r8, r6, h20]
    have : (c.L+2)*p+(c.L+2) ≤ (c.L+2)*c.cat := (Nat.mul_succ (c.L+2) p).symm.le.trans (Nat.mul_le_mul_left _ hp)
    and_intros <;> first | trivial | omega
  · simp [Sm.cost, Expr.cost]
  have ρ2 : s2.ρ = Function.update s1.ρ 28 (c.catJ+(c.L+2)*p) := by
    rw [e2]; simp [Sm.step, slEv, ρ1, ρ0, Function.update_apply, r8, r6, h20]
  have μ2 : s2.μ = s.μ := by rw [e2]; exact μ1
  have rr2 : s2.r = s.r := by rw [e2]; exact rr1
  refine smOkQT_cons _ (T1 := 20) (T2 := 300*c.n+200-20-20-20-20) ?_ ?_ (fun s3 e3 => ?_) (by omega)
  · simp [Sm.ok, slRok, slEv, ρ2, Function.update_apply]
    and_intros <;> first | trivial | omega | (rw [rr2]; exact hl0 hc2) | (rw [μ2, ag3]; positivity)
  · simp [Sm.cost, Expr.cost]
  have ρ3 : s3.ρ = Function.update s2.ρ 29 (Mf p) := by
    rw [e3]; simp [Sm.step, slEv, ρ2, Function.update_apply, μ2, ag3]
  have μ3 : s3.μ = s.μ := by rw [e3]; exact μ2
  have rr3 : s3.r = s.r := by rw [e3]; exact rr2
  have hes : ([v 29, k 2, v 4, v 11, v 17, v 14] : List Expr).map (slEv s3.ρ) =
      [Mf p, 2, c.n, c.pw2, c.bb, c.i2] := by
    simp [slEv, ρ3, ρ2, ρ1, ρ0, Function.update_apply, r4, r11, r17, r14]
  refine smOkQT_cons _ (T1 := c.n*270+100) (T2 := 0) ?_ ?_ (fun s4 e4 => smOkQT_nil _ ?_) (by omega)
  · refine m5_ok_dec (a := a) hI.dec [v 29, k 2, v 4, v 11, v 17, v 14] 27 s3 (Mf p) 2 c.n c.pw2 c.bb c.i2
      hes (by intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [slRok, ρ3, ρ2, ρ1, ρ0, Function.update_apply, r4, r11, r17, r14] <;> omega)
      hd c.hS (by norm_num) hmlt hword (by omega)
      (fun k hk => by rw [μ3, rr3]; exact tw2 k hk) (Or.inl (by omega)) (by omega)
      (fun t ht => ⟨t, by rw [μ3]; exact (ti2 t ht).1, ht, by rw [rr3]; exact (ti2 t ht).2⟩)
      (Or.inl (by omega)) (by omega)
  · rw [m4_cost_dec _ _ _ (Mf p) 2 c.n c.pw2 c.bb c.i2 hes]
    simp [Expr.cost]; omega
  have es4 := m4_step_dec (a := a) [v 29, k 2, v 4, v 11, v 17, v 14] 27 s3 (Mf p) 2 c.n c.pw2 c.bb c.i2 hes
  rw [← e4] at es4
  have ρ4 : s4.ρ = Function.update s3.ρ 27 (h2q3m5Acc (fun t => (s3.μ (c.i2+t)).toNat) (Mf p) 2 c.n c.n) := by rw [es4]
  have μ4 : s4.μ = m5DecMem s3.μ (Mf p) 2 c.n c.bb := by rw [es4]
  have rr4 : s4.r = s3.r ∪ m3cells c.bb (3*c.n) := by rw [es4]
  have hμ4o : ∀ z, (z < c.bb ∨ c.bb+3*c.n ≤ z) → s4.μ z = s.μ z := fun z hz => by
    rw [μ4, m5DecMem_out hz, μ3]
  have hr4 : s.r ⊆ s4.r := by rw [rr4, rr3]; exact Set.subset_union_left
  have hδ4 : ∀ y, y ≠ 23 → y ≠ 24 → y ≠ 28 → y ≠ 29 → y ≠ 27 → s4.ρ y = s.ρ y := fun y h1 h2 h3 h4 h5 => by
    rw [ρ4, ρ3, ρ2, ρ1, ρ0]; simp [Function.update_apply, h1, h2, h3, h4, h5]
  refine ⟨?_, ?_, ?_, hδ4, ?_, ?_, hr4⟩
  · refine M4St.frame c hst0 c.bb (by simp [M4C.ltr, M4C.bb]; omega)
      (fun z _ hz => hμ4o z (by rcases hz with h | h; exacts [Or.inl h, Or.inr (by omega)])) hr4
      (fun y hy => hδ4 y (by omega) (by omega) (by omega) (by omega) (by omega))
  · rw [ρ4]; simp [Function.update_apply, ρ3, ρ2, ρ1, ρ0]
  · rw [ρ4]; simp [Function.update_apply, ρ3, ρ2, ρ1]
  · intro k hk
    have hdg : s4.μ (c.bb+k) = ((h2q3m5Dg (Mf p) 2 k : ℕ) : ℤ) := by rw [μ4, m5DecMem_dg hk]
    refine ⟨by rw [hdg, sem.em], ?_, by rw [sem.em]; exact m4_dg2_le _ _⟩
    rw [rr4]; exact Or.inr (m3cells_mem.mpr ⟨by omega, by omega⟩)
  · intro q hq cc hcc
    obtain ⟨b1, b2⟩ := hTab q hq cc hcc
    have : c.kt+q*5^c.n+cc < c.bb := by
      have : (q+1)*5^c.n ≤ c.cat*5^c.n := Nat.mul_le_mul_right _ hq
      rw [Nat.succ_mul] at this
      omega
    exact ⟨by rw [hμ4o _ (Or.inl this)]; exact b1, hr4 b2⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM4PBody` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `keyTab` (M4): one prefix, and the loop over the prefixes
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M4C lim B) (mem0 : ℕ → ℤ) (live0 : Set ℤ)

/-- The cost of a sample. -/
def m4Cs (n : ℕ) : ℕ := 500*n+400+((2^n)*(400*n+360+10)+40)+10

set_option maxHeartbeats 4000000 in
theorem m4_pbody (hB : (B : ℤ) ≤ lim.word) (hI : M5Inst P a) (hd : d < lim.depth)
    (W : ℕ) (Em : ℕ → ℕ → ℕ) (L : ℕ → List ℕ) (ptrf Mf : ℕ → ℕ)
    (sem : M4Sem c mem0 live0 W Em L ptrf Mf) (p : ℕ) (hp : p < c.cat) :
    HT lim P d (m4PBody a)
      (fun s => M4St c mem0 live0 s ∧ s.ρ 20 = p ∧ s.ρ 10 = W ∧ s.ρ 31 = 2^c.n ∧
        M4Tab c s (m4mk c.n W Em L p 0 0))
      (fun _ => 300*c.n+200+((L p).length*m4Cs c.n+20))
      (fun s s' => M4St c mem0 live0 s' ∧
        (∀ y, y ≠ 21 → y ≠ 22 → y ≠ 27 → y ≠ 32 → y ≠ 33 → y ≠ 25 → y ≠ 26 → y ≠ 37 → y ≠ 23 →
          y ≠ 24 → y ≠ 28 → y ≠ 29 → s'.ρ y = s.ρ y) ∧
        M4Tab c s' (m4mk c.n W Em L (p+1) 0 0) ∧ s.r ⊆ s'.r) := by
  refine HT.seq (HT.smQT (m5E a) hB (m4PreP a)
    (fun s => M4St c mem0 live0 s ∧ s.ρ 20 = p ∧ s.ρ 10 = W ∧ s.ρ 31 = 2^c.n ∧
        M4Tab c s (m4mk c.n W Em L p 0 0)) (300*c.n+200)
    (fun s s1 => M4PMid c mem0 live0 p (ptrf p) (L p).length Em (m4mk c.n W Em L p 0 0) s s1)
    (fun s hs => m4_preP c mem0 live0 hB hI hd W Em L ptrf Mf sem p hp _ s ⟨hs.1, hs.2.1, hs.2.2.2.2⟩))
    (m4_sloop' c mem0 live0 hB hI hd Em L p (ptrf p) W hp sem.hW (sem.smp p hp) (sem.ptrle p hp)
      (sem.xl p hp)) (fun s hs => hs) (fun s s1 hs hq => ?_) (fun s _ => Nat.le_add_right _ _)
    (fun s s1 _ _ => by
      show (L p).length * m4Cs c.n + 20 ≤ 300*c.n+200+((L p).length*m4Cs c.n+20) - (300*c.n+200)
      omega) (fun s s1 s2 hs hq h2 => ?_)
  · obtain ⟨-, h20, h10, h31, -⟩ := hs
    obtain ⟨hst1, h23, h24, hδ, hBb, hT1, hr1⟩ := hq
    exact ⟨hst1, by rw [hδ 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h20],
      h23, by rw [hδ 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h10],
      by rw [hδ 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h31], h24, hBb, hT1⟩
  · obtain ⟨hst2, hρ2, hBb2, hT2, hr2⟩ := h2
    obtain ⟨-, -, -, hδ, -, -, hr1⟩ := hq
    refine ⟨hst2, fun y h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 => ?_, ?_, hr1.trans hr2⟩
    · rw [hρ2 y h1 h2 h3 h4 h5 h6 h7 h8, hδ y h9 h10 h11 h12 h3]
    · exact hT2.congr c (fun q cc => by rw [m4mk_p_succ])

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM4PLoop` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `keyTab` (M4): the marking phase (loop over the prefixes)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M4C lim B) (mem0 : ℕ → ℤ) (live0 : Set ℤ)

def M4PInv (R : ℕ → ℕ) (r0 : Set ℤ) (W : ℕ) (Em : ℕ → ℕ → ℕ) (L : ℕ → List ℕ) (j : ℕ)
    (s : SlSt) : Prop :=
  M4St c mem0 live0 s ∧
  (∀ y, y ≠ 20 → y ≠ 21 → y ≠ 22 → y ≠ 27 → y ≠ 32 → y ≠ 33 → y ≠ 25 → y ≠ 26 → y ≠ 37 →
    y ≠ 23 → y ≠ 24 → y ≠ 28 → y ≠ 29 → s.ρ y = R y) ∧
  M4Tab c s (m4mk c.n W Em L j 0 0) ∧ r0 ⊆ s.r

set_option maxHeartbeats 4000000 in
theorem m4_ploop (hB : (B : ℤ) ≤ lim.word) (hI : M5Inst P a) (hd : d < lim.depth)
    (R : ℕ → ℕ) (r0 : Set ℤ) (W : ℕ) (Em : ℕ → ℕ → ℕ) (L : ℕ → List ℕ) (ptrf Mf : ℕ → ℕ)
    (sem : M4Sem c mem0 live0 W Em L ptrf Mf) (h10 : R 10 = W) (h31 : R 31 = 2^c.n) :
    HT lim P d (Stmt.for 20 (v 9) (m4PBody a))
      (fun s => M4PInv c mem0 live0 R r0 W Em L 0 s)
      (fun _ => (∑ j ∈ Finset.range c.cat, (300*c.n+200+((L j).length*m4Cs c.n+20)+10))+10)
      (fun _ s' => M4PInv c mem0 live0 R r0 W Em L c.cat s') := by
  have hcatB : c.cat ≤ B := by have := c.hum; have := c.hBs; have := c.hws
                               have : c.cat ≤ c.cat*5^c.n := Nat.le_mul_of_pos_right _ (by positivity)
                               omega
  have key := HT.for (lim := lim) (P := P) (d := d) (B := B) hB 20 (v 9) c.cat (m4PBody a)
    (fun j s => M4PInv c mem0 live0 R r0 W Em L j s)
    (fun j => 300*c.n+200+((L j).length*m4Cs c.n+20))
    (fun j hj s hinv => by
      have := hinv.1.1.2.2.2.2.2.2.2.2.2.1
      exact ⟨by simp [slRok], by simp [slEv, this]⟩)
    (fun j hj => ?_)
    (le_trans (by exact_mod_cast hcatB) c.hBw)
  · refine HT.mono key (fun s hs => ?_) (fun s hs => ?_) (fun s s' hs h => h.2)
    · obtain ⟨h1, h2, h3, h4⟩ := hs
      refine ⟨M4St.upd c h1 20 0 (by norm_num), fun y hy1 hy2 hy3 hy4 hy5 hy6 hy7 hy8 hy9 hy10 hy11 hy12 hy13 => ?_, h3, h4⟩
      simp only [Function.update_apply]; rw [if_neg hy1]; exact h2 y hy1 hy2 hy3 hy4 hy5 hy6 hy7 hy8 hy9 hy10 hy11 hy12 hy13
    · have hc : (v 9 : Expr).cost ≤ 3 := by simp [Expr.cost]
      have : ∑ j ∈ Finset.range c.cat, ((v 9 : Expr).cost+(300*c.n+200+((L j).length*m4Cs c.n+20))+7) ≤
          ∑ j ∈ Finset.range c.cat, (300*c.n+200+((L j).length*m4Cs c.n+20)+10) :=
        Finset.sum_le_sum fun j _ => by omega
      omega
  · refine HT.mono (m4_pbody c mem0 live0 hB hI hd W Em L ptrf Mf sem j hj) (fun s hs => ?_)
      (fun s _ => le_rfl) (fun s s' hs h => ?_)
    · obtain ⟨⟨hst, hR, hT, hr0⟩, h20⟩ := hs
      exact ⟨hst, h20, by rw [hR 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h10],
        by rw [hR 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h31], hT⟩
    · obtain ⟨⟨hst, hR, hT, hr0⟩, h20⟩ := hs
      obtain ⟨hst', hρ, hT', hr'⟩ := h
      have hρ20 : s'.ρ 20 = j := by
        rw [hρ 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact h20
      refine ⟨hρ20, M4St.upd c hst' 20 (j+1) (by norm_num),
        fun y h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 => ?_, hT', hr0.trans hr'⟩
      simp only [Function.update_apply]
      rw [if_neg h1, hρ y h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13, hR y h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM4Rd` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `keyTab` (M4): the read of one rank (decode, cell address, cell value)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem m4_acc_lt (π : ℕ → ℕ) (hπ : ∀ t < 5, π t < 5) (x n : ℕ) :
    h2q3m5Acc π x 5 n n < 5^n := by
  unfold h2q3m5Acc
  have := h2q3m5_sum_lt 5 n (by norm_num) (fun k => π (h2q3m5Dg x 5 (n-1-k)))
    (fun k _ => hπ _ (Nat.mod_lt _ (by norm_num)))
  exact this

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M4C lim B) (mem0 : ℕ → ℤ) (live0 : Set ℤ)

/-- The code of rank `r`. -/
def m4Cd (n r : ℕ) : ℕ := h2q3m5Acc h2q3m5Pi r 5 n n

theorem m4Cd_lt (n r : ℕ) : m4Cd n r < 5^n :=
  m4_acc_lt _ (fun t ht => by unfold h2q3m5Pi; split_ifs <;> omega) r n

set_option maxHeartbeats 4000000 in
theorem m4_rd (hI : M5Inst P a) (hd : d < lim.depth) (q r : ℕ) (hq : q < c.cat) (hr : r < 5^c.n)
    (s : SlSt) (hst : M4St c mem0 live0 s) (h19 : s.ρ 19 = r) (h20 : s.ρ 20 = q)
    (hlive : ((c.kt+q*5^c.n+m4Cd c.n r : ℕ) : ℤ) ∈ s.r) (hnn : 0 ≤ s.μ (c.kt+q*5^c.n+m4Cd c.n r)) :
    smOkQT (lim := lim) (P := P) (d := d) (B := B) (m5E a) (m4RPre a) s (360*c.n+200) (fun s3 =>
      M4St c mem0 live0 s3 ∧ s3.ρ 21 = m4Cd c.n r ∧ s3.ρ 35 = c.kt+q*5^c.n+m4Cd c.n r ∧
      s3.ρ 36 = (s.μ (c.kt+q*5^c.n+m4Cd c.n r)).toNat ∧
      (∀ y, y ≠ 21 → y ≠ 27 → y ≠ 35 → y ≠ 36 → s3.ρ y = s.ρ y) ∧
      (∀ z, (z < c.ltr ∨ c.ltr+3*c.n ≤ z) → s3.μ z = s.μ z) ∧ s.r ⊆ s3.r) := by
  have hst0 := hst
  obtain ⟨⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r11, r12, r13, r14, r15, r16, r17, r18⟩,
    ⟨tw5, tw2, tpm, ti5, ti2⟩, ag, hl0⟩ := hst
  have hws := c.hws; have hnB := c.hnB; have h5B := c.h5B; have hB := c.hBs
  have hsp0 := c.en_sp
  have el : c.ltr = c.ws+2*c.n+14 := rfl
  have ep : c.pw2 = c.ws+c.n+1 := rfl
  have epm : c.pm5 = c.ws+2*c.n+2 := rfl
  have een : c.en = c.ws+11*c.n+14 := rfl
  have hword : ((5^c.n : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h5B) c.hBw
  have hPi : ∀ t < 5, h2q3m5Pi t < 5 := fun t ht => by unfold h2q3m5Pi; split_ifs <;> omega
  have hcl := m4Cd_lt c.n r
  have hum := c.hum
  have hcell : q*5^c.n+m4Cd c.n r < c.cat*5^c.n := by
    have : (q+1)*5^c.n ≤ c.cat*5^c.n := Nat.mul_le_mul_right _ hq
    linarith only [this, hcl]
  unfold m4RPre
  refine smOkQT_cons _ (T1 := c.n*360+100) (T2 := 100) ?_ ?_ (fun s1 e1 => ?_) (by omega)
  · refine m5_ok_dec (a := a) hI.dec [v 19, k 5, v 4, v 3, v 15, v 12] 21 s r 5 c.n c.ws c.ltr c.pm5
      (by simp [slEv, h19, r4, r3, r15, r12])
      (by intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [slRok] <;> omega)
      hd c.hS (by norm_num) hr hword (by omega) (fun k hk => tw5 k hk) (Or.inl (by omega)) (by omega)
      (fun t ht => ⟨h2q3m5Pi t, (tpm t ht).1, hPi t ht, (tpm t ht).2⟩) (Or.inl (by omega)) (by omega)
  · simp [Sm.cost, Expr.cost, m5E_Tdec, slEv, h19, r4] <;> omega
  have ρ1 : s1.ρ = Function.update s.ρ 21 (m4Cd c.n r) := by
    rw [e1]; simp only [Sm.step, m5E_Odec]
    simp [slEv, h19, r4, r3, r15, r12, m4Cd]
    congr 1
    refine m5_acc_congr _ _ r 5 c.n c.n (by norm_num) (fun t ht => ?_)
    rw [tpm t ht |>.1]; simp
  have μ1 : s1.μ = m5DecMem s.μ r 5 c.n c.ltr := by
    rw [e1]; simp [Sm.step, m5E_Mdec, slEv, h19, r4, r3, r15, r12]
  have rr1 : s1.r = s.r ∪ m3cells c.ltr (3*c.n) := by
    rw [e1]; simp [Sm.step, m5E_Rdec, slEv, h19, r4, r3, r15, r12]
  have hμo : ∀ z, (z < c.ltr ∨ c.ltr+3*c.n ≤ z) → s1.μ z = s.μ z := fun z hz => by
    rw [μ1]; exact m5DecMem_out hz
  have hr1 : s.r ⊆ s1.r := by rw [rr1]; exact Set.subset_union_left
  have hc21 : s1.ρ 21 = m4Cd c.n r := by rw [ρ1]; simp
  have hc20 : s1.ρ 20 = q := by rw [ρ1, Function.update_of_ne (by norm_num)]; exact h20
  have hcA : slEv s1.ρ ((v 2 +' (v 20 *' v 18)) +' v 21) = c.kt+q*5^c.n+m4Cd c.n r := by
    simp [slEv, ρ1, Function.update_apply, r2, r18, h20]
  have hcl2 : c.kt+q*5^c.n+m4Cd c.n r < c.kt+c.cat*5^c.n := by omega
  have hcμ : s1.μ (c.kt+q*5^c.n+m4Cd c.n r) = s.μ (c.kt+q*5^c.n+m4Cd c.n r) :=
    hμo _ (Or.inl (by omega))
  refine smOkQT_cons _ (T1 := 50) (T2 := 50) ?_ ?_ (fun s2 e2 => ?_) (by omega)
  · simp only [Sm.ok, slRok, slEv, ρ1, Function.update_apply, r2, r18, h20]
    and_intros <;> simp <;> omega
  · simp [Sm.cost, Expr.cost]
  have ρ2 : s2.ρ = Function.update s1.ρ 35 (c.kt+q*5^c.n+m4Cd c.n r) := by
    rw [e2]; simp only [Sm.step]; rw [hcA]
  have μ2 : s2.μ = s1.μ := by rw [e2]; rfl
  have rr2 : s2.r = s1.r := by rw [e2]; rfl
  have hc35 : s2.ρ 35 = c.kt+q*5^c.n+m4Cd c.n r := by rw [ρ2]; simp
  refine smOkQT_cons _ (T1 := 50) (T2 := 0) ?_ ?_ (fun s3 e3 => smOkQT_nil _ ?_) (by omega)
  · simp only [Sm.ok, slRok, slEv, hc35]
    refine ⟨?_, ?_, ?_, ?_⟩
    · trivial
    · omega
    · rw [rr2, rr1]; exact Or.inl hlive
    · rw [μ2, hcμ]; exact hnn
  · simp [Sm.cost, Expr.cost]
  · have ρ3 : s3.ρ = Function.update s2.ρ 36 (s.μ (c.kt+q*5^c.n+m4Cd c.n r)).toNat := by
      rw [e3]; simp [Sm.step, slEv, hc35, μ2, hcμ]
    have μ3 : s3.μ = s1.μ := by rw [e3]; simp [Sm.step, μ2]
    have rr3 : s3.r = s1.r := by rw [e3]; simp [Sm.step, rr2]
    have hρ3 : ∀ y, y ≠ 21 → y ≠ 27 → y ≠ 35 → y ≠ 36 → s3.ρ y = s.ρ y := fun y h1 _ h3 h4 => by
      rw [ρ3, ρ2, ρ1]; simp [Function.update_apply, h1, h3, h4]
    refine ⟨M4St.frame c hst0 c.ltr le_rfl (fun z hz hz2 => ?_) (by rw [rr3]; exact hr1)
      (fun y hy => hρ3 y (by omega) (by omega) (by omega) (by omega)), ?_, ?_, ?_, hρ3,
      fun z hz => by rw [μ3]; exact hμo z hz, by rw [rr3]; exact hr1⟩
    · rw [μ3]; exact hμo z (by omega)
    · rw [ρ3]; simp [Function.update_apply, ρ2, ρ1]
    · rw [ρ3]; simp [Function.update_apply, ρ2]
    · rw [ρ3]; simp

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM4Rk` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `keyTab` (M4): the invariant of the rank walk
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem m4_addr_inj (N q q' x x' : ℕ) (hx : x < N) (hx' : x' < N) (h : q*N+x = q'*N+x') :
    q = q' ∧ x = x' := by
  have h0 : 0 < N := by omega
  have e1 : (q*N+x)/N = q := by rw [Nat.mul_comm, Nat.mul_add_div h0, Nat.div_eq_of_lt hx, add_zero]
  have e2 : (q'*N+x')/N = q' := by rw [Nat.mul_comm, Nat.mul_add_div h0, Nat.div_eq_of_lt hx', add_zero]
  have hq : q = q' := by rw [← e1, ← e2, h]
  subst hq; exact ⟨rfl, by omega⟩

section

variable {lim : Limits} {B : ℕ} (c : M4C lim B) (mem0 : ℕ → ℤ) (live0 : Set ℤ)

/-- The facts on the marks, the row counts and the offsets. -/
structure M4RkH (tb : ℕ → ℕ → Prop) (row : ℕ → ℕ → ℕ) (off : ℕ → ℕ) : Prop where
  inj : ∀ r r', r < 5^c.n → r' < 5^c.n → m4Cd c.n r = m4Cd c.n r' → r = r'
  rsucc : ∀ q r, r < 5^c.n → row q (r+1) = row q r + (by classical exact if tb q (m4Cd c.n r) then 1 else 0)
  rle : ∀ q r, row q r ≤ r
  osucc : ∀ q, off (q+1) = off q + row q (5^c.n)
  o0 : off 0 = 0
  rz : ∀ q, row q 0 = 0

theorem M4RkH.off_le {tb row off} (h : M4RkH c tb row off) (q : ℕ) : off q ≤ q*5^c.n := by
  induction q with
  | zero => simp [h.o0]
  | succ q ih => rw [h.osucc, Nat.succ_mul]; have := h.rle q (5^c.n); omega

open Classical in
/-- The final value of the cell of rank `r` in row `q`. -/
def m4fv (tb : ℕ → ℕ → Prop) (row : ℕ → ℕ → ℕ) (off : ℕ → ℕ) (q r : ℕ) : ℤ :=
  if tb q (m4Cd c.n r) then ((off q + row q r : ℕ) : ℤ) else -1

open Classical in
/-- The cells before rank `r` of row `q`. -/
def M4RkCells (tb : ℕ → ℕ → Prop) (row : ℕ → ℕ → ℕ) (off : ℕ → ℕ) (q r : ℕ) (s : SlSt) : Prop :=
  ∀ q' < c.cat, ∀ r' < 5^c.n,
    s.μ (c.kt+q'*5^c.n+m4Cd c.n r') = (if q' < q ∨ (q' = q ∧ r' < r) then m4fv c tb row off q' r'
      else if tb q' (m4Cd c.n r') then 1 else 0) ∧ ((c.kt+q'*5^c.n+m4Cd c.n r' : ℕ) : ℤ) ∈ s.r

def M4RkInv (tb : ℕ → ℕ → Prop) (row : ℕ → ℕ → ℕ) (off : ℕ → ℕ) (r0 : Set ℤ) (q r : ℕ) (s : SlSt) : Prop :=
  M4St c mem0 live0 s ∧ s.ρ 20 = q ∧ s.ρ 34 = off q + row q r ∧ r0 ⊆ s.r ∧
  M4RkCells c tb row off q r s

theorem M4RkCells.step {tb row off} (h : M4RkH c tb row off) {q r : ℕ} (hq : q < c.cat) (hr : r < 5^c.n)
    {s s' : SlSt} (hs : M4RkCells c tb row off q r s)
    (hμ : s'.μ = Function.update s.μ (c.kt+q*5^c.n+m4Cd c.n r) (m4fv c tb row off q r))
    (hrr : s'.r = insert ((c.kt+q*5^c.n+m4Cd c.n r : ℕ) : ℤ) s.r) :
    M4RkCells c tb row off q (r+1) s' := by
  classical
  intro q' hq' r' hr'
  obtain ⟨a1, a2⟩ := hs q' hq' r' hr'
  rw [hμ, hrr]
  simp only [Function.update_apply]
  by_cases hs' : q' = q ∧ r' = r
  · obtain ⟨rfl, rfl⟩ := hs'
    rw [if_pos rfl]
    refine ⟨?_, Set.mem_insert _ _⟩
    rw [if_pos (Or.inr ⟨rfl, by omega⟩)]
  · have hne : c.kt+q'*5^c.n+m4Cd c.n r' ≠ c.kt+q*5^c.n+m4Cd c.n r := by
      intro e
      obtain ⟨e1, e2⟩ := m4_addr_inj (5^c.n) q' q (m4Cd c.n r') (m4Cd c.n r) (m4Cd_lt _ _) (m4Cd_lt _ _) (by omega)
      exact hs' ⟨e1, h.inj _ _ hr' hr e2⟩
    rw [if_neg hne]
    refine ⟨?_, Set.mem_insert_of_mem _ a2⟩
    rw [a1]
    have : (q' < q ∨ (q' = q ∧ r' < r+1)) ↔ (q' < q ∨ (q' = q ∧ r' < r)) := by
      constructor
      · rintro (h1 | ⟨h1, h2⟩)
        · exact Or.inl h1
        · exact Or.inr ⟨h1, by
            rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h3 | h3
            · exact h3
            · exact absurd ⟨h1, h3⟩ hs'⟩
      · rintro (h1 | ⟨h1, h2⟩)
        · exact Or.inl h1
        · exact Or.inr ⟨h1, by omega⟩
    simp only [this]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM4RBody` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `keyTab` (M4): one rank of the walk
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M4C lim B) (mem0 : ℕ → ℤ) (live0 : Set ℤ)
  (tb : ℕ → ℕ → Prop) (row : ℕ → ℕ → ℕ) (off : ℕ → ℕ) (r0 : Set ℤ)

open Classical in
/-- After the read: the cell address and value are in registers. -/
def M4RMid (q r : ℕ) (s1 : SlSt) : Prop :=
  M4RkInv c mem0 live0 tb row off r0 q r s1 ∧ s1.ρ 19 = r ∧
  s1.ρ 35 = c.kt+q*5^c.n+m4Cd c.n r ∧ s1.ρ 36 = (if tb q (m4Cd c.n r) then 1 else 0)

theorem m4_cell_lt (q x : ℕ) (hq : q < c.cat) (hx : x < 5^c.n) : q*5^c.n+x < c.cat*5^c.n := by
  have : (q+1)*5^c.n ≤ c.cat*5^c.n := Nat.mul_le_mul_right _ hq
  nlinarith

theorem m4_hb (tb : ℕ → ℕ → Prop) (q r : ℕ) (s : SlSt)
    (h36 : s.ρ 36 = (by classical exact if tb q (m4Cd c.n r) then 1 else 0)) :
    (Cn.eq (v 36) (k 1)).b s.ρ = true ↔ tb q (m4Cd c.n r) := by
  classical
  simp only [Cn.b, Cn.eq, slEv, h36]
  by_cases ht : tb q (m4Cd c.n r) <;> simp [ht]

theorem m4_cnt_le (h : M4RkH c tb row off) (q r : ℕ) (hq : q < c.cat) (hr : r < 5^c.n) :
    off q + row q r < c.cat*5^c.n := by
  have h1 := h.off_le c q; have h2 := h.rle q r
  have : (q+1)*5^c.n ≤ c.cat*5^c.n := Nat.mul_le_mul_right _ hq
  nlinarith

set_option maxHeartbeats 4000000 in
theorem m4_rdq (hB : (B : ℤ) ≤ lim.word) (hI : M5Inst P a) (hd : d < lim.depth)
    (q r : ℕ) (hq : q < c.cat) (hr : r < 5^c.n) :
    HT lim P d (smStmt (m4RPre a)) (fun s => M4RkInv c mem0 live0 tb row off r0 q r s ∧ s.ρ 19 = r)
      (fun _ => 360*c.n+200) (fun _ s1 => M4RMid c mem0 live0 tb row off r0 q r s1) := by
  classical
  refine HT.smQT (m5E a) hB _ _ _ _ (fun s hs => ?_)
  obtain ⟨⟨hst, h20, h34, hr0, hcells⟩, h19⟩ := hs
  obtain ⟨hc1, hc2⟩ := hcells q hq r hr
  have hnn : 0 ≤ s.μ (c.kt+q*5^c.n+m4Cd c.n r) := by
    rw [hc1, if_neg (by simp)]; split_ifs <;> simp
  refine smOkQT_mono (m4_rd c mem0 live0 hI hd q r hq hr s hst h19 h20 hc2 hnn) ?_
  rintro s1 ⟨hst1, h21, h35, h36, hρ, hμ, hrr⟩
  have hws := c.hws; have hum := c.hum
  have hcl := m4Cd_lt c.n r
  have el : c.ltr = c.ws+2*c.n+14 := rfl
  refine ⟨⟨hst1, by rw [hρ 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact h20,
    by rw [hρ 34 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact h34, hr0.trans hrr, ?_⟩,
    by rw [hρ 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact h19, h35, ?_⟩
  · intro q' hq' r' hr'
    obtain ⟨b1, b2⟩ := hcells q' hq' r' hr'
    have := m4_cell_lt c q' (m4Cd c.n r') hq' (m4Cd_lt _ _)
    rw [hμ _ (Or.inl (by omega))]
    exact ⟨b1, hrr b2⟩
  · rw [h36, hc1, if_neg (by simp)]; split_ifs <;> simp

open Classical in
set_option maxHeartbeats 4000000 in
theorem m4_rtrue (hB : (B : ℤ) ≤ lim.word) (h : M4RkH c tb row off) (q r : ℕ) (hq : q < c.cat)
    (hr : r < 5^c.n) :
    HT lim P d (smStmt [.st (v 35) (v 34), .set 34 (v 34 +' k 1)])
      (fun s => M4RMid c mem0 live0 tb row off r0 q r s ∧ (Cn.eq (v 36) (k 1)).b s.ρ = true)
      (fun _ => 60) (fun _ s' => s'.ρ 19 = r ∧ M4RkInv c mem0 live0 tb row off r0 q (r+1) s') := by
  have hws := c.hws; have hum := c.hum; have hBs := c.hBs
  have el : c.ltr = c.ws+2*c.n+14 := rfl
  refine HT.smQT (m5E 0) hB _ _ 60 _ ?_
  rintro s ⟨⟨⟨hst, h20, h34, hr0, hcells⟩, h19, h35, h36⟩, hbt⟩
  have htb := (m4_hb c tb q r s h36).mp hbt
  have hst0 := hst
  have hcnt := m4_cnt_le c tb row off h q r hq hr
  have hcl := m4_cell_lt c q _ hq (m4Cd_lt c.n r)
  have hrs := h.rsucc q r hr
  rw [if_pos htb] at hrs
  refine smOkQT_cons _ (T1 := 30) (T2 := 30) ?_ ?_ (fun s1 e1 => ?_) (by omega)
  · simp only [Sm.ok, slRok, slEv, h35, h34]
    and_intros <;> first | trivial | omega
  · simp [Sm.cost, Expr.cost]
  have es : s1 = ⟨s.ρ, Function.update s.μ (c.kt+q*5^c.n+m4Cd c.n r) ((off q + row q r : ℕ) : ℤ),
      insert ((c.kt+q*5^c.n+m4Cd c.n r : ℕ) : ℤ) s.r⟩ := by
    rw [e1]; simp [Sm.step, slEv, h35, h34]
  refine smOkQT_cons _ (T1 := 30) (T2 := 0) ?_ ?_ (fun s2 e2 => smOkQT_nil _ ?_) (by omega)
  · rw [es]; simp only [Sm.ok, slRok, slEv, h34]; and_intros <;> first | trivial | omega
  · simp [Sm.cost, Expr.cost]
  have ρ2 : s2.ρ = Function.update s.ρ 34 (off q + row q r + 1) := by
    rw [e2, es]; simp [Sm.step, slEv, h34]
  have μ2 : s2.μ = Function.update s.μ (c.kt+q*5^c.n+m4Cd c.n r) ((off q + row q r : ℕ) : ℤ) := by
    rw [e2, es]; rfl
  have rr2 : s2.r = insert ((c.kt+q*5^c.n+m4Cd c.n r : ℕ) : ℤ) s.r := by rw [e2, es]; rfl
  have hfv : m4fv c tb row off q r = ((off q + row q r : ℕ) : ℤ) := by unfold m4fv; rw [if_pos htb]
  refine ⟨by rw [ρ2]; simp [h19], ?_, ?_, ?_, ?_, ?_⟩
  · refine M4St.frame c hst0 c.ltr le_rfl (fun z hz _ => ?_) (by rw [rr2]; exact Set.subset_insert _ _)
      (fun y hy => by rw [ρ2]; simp [Function.update_apply]; omega)
    rw [μ2]; simp only [Function.update_apply]; rw [if_neg]; omega
  · rw [ρ2]; simp [h20]
  · rw [ρ2, hrs]; simp; omega
  · rw [rr2]; exact hr0.trans (Set.subset_insert _ _)
  · refine M4RkCells.step c h hq hr hcells (by rw [μ2, hfv]) rr2

open Classical in
set_option maxHeartbeats 4000000 in
theorem m4_rfalse (hB : (B : ℤ) ≤ lim.word) (h : M4RkH c tb row off) (q r : ℕ) (hq : q < c.cat)
    (hr : r < 5^c.n) :
    HT lim P d (smStmt [.stm1 (v 35) (k 0)])
      (fun s => M4RMid c mem0 live0 tb row off r0 q r s ∧ (Cn.eq (v 36) (k 1)).b s.ρ = false)
      (fun _ => 60) (fun _ s' => s'.ρ 19 = r ∧ M4RkInv c mem0 live0 tb row off r0 q (r+1) s') := by
  have hws := c.hws; have hum := c.hum; have hBs := c.hBs
  have el : c.ltr = c.ws+2*c.n+14 := rfl
  refine HT.smQT (m5E 0) hB _ _ 60 _ ?_
  rintro s ⟨⟨⟨hst, h20, h34, hr0, hcells⟩, h19, h35, h36⟩, hbt⟩
  have htb : ¬ tb q (m4Cd c.n r) := fun ht => by
    have := (m4_hb c tb q r s h36).mpr ht; rw [hbt] at this; exact absurd this (by simp)
  have hst0 := hst
  have hcl := m4_cell_lt c q _ hq (m4Cd_lt c.n r)
  have hrs := h.rsucc q r hr
  rw [if_neg htb] at hrs
  refine smOkQT_cons _ (T1 := 50) (T2 := 0) ?_ ?_ (fun s1 e1 => smOkQT_nil _ ?_) (by omega)
  · simp only [Sm.ok, slRok, slEv, h35]
    and_intros <;> first | trivial | omega
  · simp [Sm.cost, Expr.cost]
  have es : s1 = ⟨s.ρ, Function.update s.μ (c.kt+q*5^c.n+m4Cd c.n r) (-1),
      insert ((c.kt+q*5^c.n+m4Cd c.n r : ℕ) : ℤ) s.r⟩ := by
    rw [e1]; simp [Sm.step, slEv, h35]
  have hfv : m4fv c tb row off q r = -1 := by unfold m4fv; rw [if_neg htb]
  refine ⟨by rw [es]; exact h19, ?_, ?_, ?_, ?_, ?_⟩
  · refine M4St.frame c hst0 c.ltr le_rfl (fun z hz _ => ?_) (by rw [es]; exact Set.subset_insert _ _)
      (fun y hy => by rw [es])
    rw [es]; simp only [Function.update_apply]; rw [if_neg]; omega
  · rw [es]; exact h20
  · rw [es, h34, hrs]; simp
  · rw [es]; exact hr0.trans (Set.subset_insert _ _)
  · exact M4RkCells.step c h hq hr hcells (by rw [es, hfv]) (by rw [es])

open Classical in
set_option maxHeartbeats 4000000 in
theorem m4_rbody (hB : (B : ℤ) ≤ lim.word) (hI : M5Inst P a) (hd : d < lim.depth) (h : M4RkH c tb row off)
    (q r : ℕ) (hq : q < c.cat) (hr : r < 5^c.n) :
    HT lim P d (m4RBody a) (fun s => M4RkInv c mem0 live0 tb row off r0 q r s ∧ s.ρ 19 = r)
      (fun _ => 360*c.n+400) (fun _ s' => s'.ρ 19 = r ∧ M4RkInv c mem0 live0 tb row off r0 q (r+1) s') := by
  have hT1 := m4_rtrue (P := P) (d := d) c mem0 live0 tb row off r0 hB h q r hq hr
  have hT2 := m4_rfalse (P := P) (d := d) c mem0 live0 tb row off r0 hB h q r hq hr
  refine HT.seq (m4_rdq c mem0 live0 tb row off r0 hB hI hd q r hq hr)
    (HT.ite (B := B) hB (Cn.eq (v 36) (k 1)) (pre := fun s => M4RMid c mem0 live0 tb row off r0 q r s)
      (T := fun _ => 60) (post := fun _ s' => s'.ρ 19 = r ∧ M4RkInv c mem0 live0 tb row off r0 q (r+1) s')
      (fun s hs => ?_) hT1 hT2) (fun s hs => hs) (fun s s1 _ h1 => h1) (fun s _ => by omega)
    (fun s s1 _ _ => ?_) (fun s s1 s2 _ _ h2 => h2)
  · have h36 := hs.2.2.2
    have : s.ρ 36 ≤ 1 := by rw [h36]; split_ifs <;> simp
    have hB1 : 2 ≤ B := by have := c.hnB; omega
    simp only [Cn.ok, slRok, slEv]
    and_intros <;> first | trivial | omega
  · have : (Cn.eq (v 36) (k 1)).cost ≤ 10 := by simp [Cn.cost, Expr.cost]
    show _ + 1 + 60 ≤ _
    omega

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM4RLoop` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `keyTab` (M4): the rank loops
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M4C lim B) (mem0 : ℕ → ℤ) (live0 : Set ℤ)
  (tb : ℕ → ℕ → Prop) (row : ℕ → ℕ → ℕ) (off : ℕ → ℕ) (r0 : Set ℤ)

theorem M4RkInv.upd {q r : ℕ} {s : SlSt} (h : M4RkInv c mem0 live0 tb row off r0 q r s) (y v : ℕ)
    (hy : 19 ≤ y) (hy20 : y ≠ 20) (hy34 : y ≠ 34) :
    M4RkInv c mem0 live0 tb row off r0 q r ⟨Function.update s.ρ y v, s.μ, s.r⟩ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨M4St.upd c h1 y v hy, ?_, ?_, h4, h5⟩
  · show Function.update s.ρ y v 20 = q
    rw [Function.update_of_ne (Ne.symm hy20)]; exact h2
  · show Function.update s.ρ y v 34 = _
    rw [Function.update_of_ne (Ne.symm hy34)]; exact h3

theorem M4RkInv.next (h : M4RkH c tb row off) {q : ℕ} {s : SlSt}
    (hs : M4RkInv c mem0 live0 tb row off r0 q (5^c.n) s) :
    M4RkInv c mem0 live0 tb row off r0 (q+1) 0 ⟨Function.update s.ρ 20 (q+1), s.μ, s.r⟩ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  refine ⟨M4St.upd c h1 20 (q+1) (by norm_num), by simp, ?_, h4, ?_⟩
  · show Function.update s.ρ 20 (q+1) 34 = _
    rw [Function.update_of_ne (by norm_num), h3, h.osucc, h.rz]; simp
  · intro q' hq' r' hr'
    have := h5 q' hq' r' hr'
    have e : (q' < q ∨ (q' = q ∧ r' < 5^c.n)) ↔ (q' < q+1 ∨ (q' = q+1 ∧ r' < 0)) := by omega
    simp only [e] at this
    exact this

set_option maxHeartbeats 4000000 in
theorem m4_rinner (hB : (B : ℤ) ≤ lim.word) (hI : M5Inst P a) (hd : d < lim.depth) (h : M4RkH c tb row off)
    (q : ℕ) (hq : q < c.cat) :
    HT lim P d (Stmt.for 19 (v 18) (m4RBody a)) (fun s => M4RkInv c mem0 live0 tb row off r0 q 0 s)
      (fun _ => 5^c.n*(360*c.n+420)+20)
      (fun _ s' => M4RkInv c mem0 live0 tb row off r0 q (5^c.n) s') := by
  have hB5 := c.h5B; have hBs := c.hBs
  have key := HT.for (lim := lim) (P := P) (d := d) (B := B) hB 19 (v 18) (5^c.n) (m4RBody a)
    (fun j s => M4RkInv c mem0 live0 tb row off r0 q j s) (fun _ => 360*c.n+400)
    (fun j hj s hinv => by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, this⟩ := hinv.1.1
      exact ⟨by simp [slRok, this], by simp [slEv, this]⟩)
    (fun j hj => m4_rbody c mem0 live0 tb row off r0 hB hI hd h q j hq hj)
    (le_trans (by exact_mod_cast hB5) c.hBw)
  refine HT.mono key (fun s hs => ?_) (fun s hs => ?_) (fun s s' hs h => h.2)
  · exact hs.upd c mem0 live0 tb row off r0 19 0 le_rfl (by norm_num) (by norm_num)
  · have hc : (v 18 : Expr).cost ≤ 3 := by simp [Expr.cost]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    generalize 5^c.n = N at *
    nlinarith [Nat.mul_le_mul_left N hc]

set_option maxHeartbeats 4000000 in
theorem m4_router (hB : (B : ℤ) ≤ lim.word) (hI : M5Inst P a) (hd : d < lim.depth) (h : M4RkH c tb row off) :
    HT lim P d (Stmt.for 20 (v 9) (Stmt.for 19 (v 18) (m4RBody a)))
      (fun s => M4St c mem0 live0 s ∧ s.ρ 34 = off 0 + row 0 0 ∧ r0 ⊆ s.r ∧ M4RkCells c tb row off 0 0 s)
      (fun _ => c.cat*(5^c.n*(360*c.n+420)+40)+20)
      (fun _ s' => M4RkInv c mem0 live0 tb row off r0 c.cat 0 s') := by
  have hBs := c.hBs; have hws := c.hws; have hum := c.hum
  have hcB : c.cat ≤ B := by
    have : c.cat ≤ c.cat*5^c.n := Nat.le_mul_of_pos_right _ (by positivity)
    omega
  have key := HT.for (lim := lim) (P := P) (d := d) (B := B) hB 20 (v 9) c.cat (Stmt.for 19 (v 18) (m4RBody a))
    (fun j s => M4RkInv c mem0 live0 tb row off r0 j 0 s) (fun _ => 5^c.n*(360*c.n+420)+30)
    (fun j hj s hinv => by
      obtain ⟨-, -, -, -, -, -, -, -, -, this, -, -, -, -, -, -, -, -⟩ := hinv.1.1
      exact ⟨by simp [slRok, this], by simp [slEv, this]⟩)
    (fun j hj => by
      refine HT.mono (m4_rinner c mem0 live0 tb row off r0 hB hI hd h j hj) (fun s hs => hs.1)
        (fun s _ => by omega) (fun s s' hs hq => ⟨hq.2.1, hq.next c mem0 live0 tb row off r0 h⟩))
    (le_trans (by exact_mod_cast hcB) c.hBw)
  refine HT.mono key (fun s hs => ?_) (fun s hs => ?_) (fun s s' hs h => h.2)
  · obtain ⟨a1, a3, a4, a5⟩ := hs
    refine ⟨M4St.upd c a1 20 0 (by norm_num), by simp, ?_, a4, a5⟩
    show Function.update s.ρ 20 0 34 = _
    rw [Function.update_of_ne (by norm_num)]; exact a3
  · have hc : (v 9 : Expr).cost ≤ 3 := by simp [Expr.cost]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    generalize c.cat = N at *
    nlinarith [Nat.mul_le_mul_left N hc]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM4Setup` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `keyTab` (M4): the setup block
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}

end


section

variable {lim : Limits} {P : Program} {d B : ℕ} (c : M4C lim B)

set_option maxHeartbeats 4000000 in
theorem m4_setupR (E : SmEnv) (mem0 : ℕ → ℤ) (live0 : Set ℤ) (s : SlSt)
    (h0 : s.ρ 0 = c.u) (h1 : s.ρ 1 = c.sb) (h2 : s.ρ 2 = c.kt) (h3 : s.ρ 3 = c.ws)
    (hv : ∀ k < 6, s.μ (c.u+k) = (([c.n, c.h, c.L, c.j, c.catJ, c.cat].getD k 0 : ℕ) : ℤ) ∧
      ((c.u+k : ℕ) : ℤ) ∈ s.r) :
    smOkQT (lim := lim) (P := P) (d := d) (B := B) E m5SR s 300 (fun s' =>
      s'.ρ 0 = c.u ∧ s'.ρ 1 = c.sb ∧ s'.ρ 2 = c.kt ∧ s'.ρ 3 = c.ws ∧ s'.ρ 4 = c.n ∧ s'.ρ 5 = c.h ∧
      s'.ρ 6 = c.L ∧ s'.ρ 7 = c.j ∧ s'.ρ 8 = c.catJ ∧ s'.ρ 9 = c.cat ∧ s'.ρ 11 = c.pw2 ∧
      s'.ρ 12 = c.pm5 ∧ s'.ρ 13 = c.i5 ∧ s'.ρ 14 = c.i2 ∧ s'.ρ 15 = c.ltr ∧ s'.ρ 16 = c.ba ∧
      s'.ρ 17 = c.bb ∧ (∀ y, (y < 4 ∨ 18 ≤ y) → s'.ρ y = s.ρ y) ∧ s'.μ = s.μ ∧ s'.r = s.r) := by
  have hctx := c.hctx; have htop := c.htop; have hum := c.hum; have hws := c.hws
  have hBs := c.hBs; have hsp0 := c.en_sp
  have ep : c.pw2 = c.ws+c.n+1 := rfl
  have epm : c.pm5 = c.ws+2*c.n+2 := rfl
  have ei5 : c.i5 = c.ws+2*c.n+7 := rfl
  have ei2 : c.i2 = c.ws+2*c.n+12 := rfl
  have el : c.ltr = c.ws+2*c.n+14 := rfl
  have eb : c.ba = c.ws+5*c.n+14 := rfl
  have ebb : c.bb = c.ws+8*c.n+14 := rfl
  have een : c.en = c.ws+11*c.n+14 := rfl
  unfold m5SR
  have hvk : ∀ k < 6, (s.μ (c.u+k)).toNat = [c.n, c.h, c.L, c.j, c.catJ, c.cat].getD k 0 := fun k hk => by
    rw [(hv k hk).1]; simp
  have hv0 := hv 0 (by norm_num); have hv1 := hv 1 (by norm_num); have hv2 := hv 2 (by norm_num)
  have hv3 := hv 3 (by norm_num); have hv4 := hv 4 (by norm_num); have hv5 := hv 5 (by norm_num)
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.add_zero] at hv0 hv1 hv2 hv3 hv4 hv5
  have hm0 := hv0.2; have hm1 := hv1.2; have hm2 := hv2.2; have hm3 := hv3.2; have hm4 := hv4.2
  have hm5 := hv5.2
  push_cast at hm0 hm1 hm2 hm3 hm4 hm5
  have e0 : s.μ c.u = (c.n : ℤ) := hv0.1
  refine ⟨?_, ?_, ?_⟩
  · simp only [smOk, Sm.ok, Sm.step, slEv, slRok, Function.update_apply, h0, h3]
    simp (config := {decide := true}) [e0, hv0, hv1, hv2, hv3, hv4, hv5]
    and_intros <;> try omega
  · simp [smCost, Sm.cost, Expr.cost]
  · simp only [smRun, Sm.step, slEv, Function.update_apply, h0, h1, h2, h3, e0]
    simp (config := {decide := true}) [hv1, hv2, hv3, hv4, hv5, ep, epm, ei5, ei2, el, eb, ebb]
    refine ⟨by omega, by omega, fun y hy => ?_⟩
    rcases hy with hy | hy <;> simp only [show y ≠ 17 by omega, show y ≠ 16 by omega, show y ≠ 15 by omega, show y ≠ 14 by omega, show y ≠ 13 by omega, show y ≠ 12 by omega, show y ≠ 11 by omega, show y ≠ 9 by omega, show y ≠ 8 by omega, show y ≠ 7 by omega, show y ≠ 6 by omega, show y ≠ 5 by omega, show y ≠ 4 by omega, if_false]

end

/-! The second part of the setup: the small tables. -/

section

variable {lim : Limits} {P : Program} {d B : ℕ} (c : M4C lim B)

set_option maxHeartbeats 4000000 in
theorem m4_setupT (E : SmEnv) (s : SlSt)
    (h12 : s.ρ 12 = c.pm5) (h13 : s.ρ 13 = c.i5) (h14 : s.ρ 14 = c.i2) :
    smOkQT (lim := lim) (P := P) (d := d) (B := B) E m5ST s 200 (fun s' =>
      s'.ρ = s.ρ ∧ (∀ t < 5, s'.μ (c.pm5+t) = ((h2q3m5Pi t : ℕ) : ℤ) ∧ ((c.pm5+t : ℕ) : ℤ) ∈ s'.r) ∧
      (∀ t < 5, s'.μ (c.i5+t) = ((t : ℕ) : ℤ) ∧ ((c.i5+t : ℕ) : ℤ) ∈ s'.r) ∧
      (∀ t < 2, s'.μ (c.i2+t) = ((t : ℕ) : ℤ) ∧ ((c.i2+t : ℕ) : ℤ) ∈ s'.r) ∧
      (∀ z, (z < c.pm5 ∨ c.i2+2 ≤ z) → s'.μ z = s.μ z) ∧ s.r ⊆ s'.r) := by
  have hws := c.hws; have hBs := c.hBs; have hsp0 := c.en_sp
  have epm : c.pm5 = c.ws+2*c.n+2 := rfl
  have ei5 : c.i5 = c.ws+2*c.n+7 := rfl
  have ei2 : c.i2 = c.ws+2*c.n+12 := rfl
  have een : c.en = c.ws+11*c.n+14 := rfl
  unfold m5ST
  refine ⟨?_, ?_, ?_⟩
  · simp only [smOk, Sm.ok, Sm.step, slEv, slRok, h12, h13, h14, Function.update_apply]
    simp (config := {decide := true}) []
    and_intros <;> omega
  · simp [smCost, Sm.cost, Expr.cost]
  · simp only [smRun, Sm.step, slEv, h12, h13, h14]
    refine ⟨trivial, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht; interval_cases t <;> simp [Function.update_apply, h2q3m5Pi] <;> omega
    · intro t ht; interval_cases t <;> simp [Function.update_apply] <;> omega
    · intro t ht; interval_cases t <;> simp [Function.update_apply] <;> omega
    · intro z hz
      simp only [Function.update_apply]
      split_ifs <;> first | rfl | omega
    · intro x hx; simp [hx]

end

/-! The third part of the setup: the power tables, `5^n`, the sum. -/

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M4C lim B)

set_option maxHeartbeats 4000000 in
theorem m4_setupP (hI : M5Inst P a) (hd : d < lim.depth) (s : SlSt)
    (h3 : s.ρ 3 = c.ws) (h4 : s.ρ 4 = c.n) (h11 : s.ρ 11 = c.pw2) :
    smOkQT (lim := lim) (P := P) (d := d) (B := B) (m5E a) (m5SP a) s (160*c.n+400) (fun s' =>
      (∀ k ≤ c.n, s'.μ (c.ws+k) = ((5^k : ℕ) : ℤ) ∧ ((c.ws+k : ℕ) : ℤ) ∈ s'.r) ∧
      (∀ k ≤ c.n, s'.μ (c.pw2+k) = ((2^k : ℕ) : ℤ) ∧ ((c.pw2+k : ℕ) : ℤ) ∈ s'.r) ∧
      s'.ρ 18 = 5^c.n ∧ s'.ρ 10 = 0 ∧ (∀ y, y ≠ 18 → y ≠ 10 → y ≠ 27 → s'.ρ y = s.ρ y) ∧
      (∀ z, (z < c.ws ∨ c.pw2+c.n+1 ≤ z) → s'.μ z = s.μ z) ∧ s.r ⊆ s'.r) := by
  have hws := c.hws; have hnB := c.hnB; have h5B := c.h5B; have hBs := c.hBs
  have hsp0 := c.en_sp
  have ep : c.pw2 = c.ws+c.n+1 := rfl
  have een : c.en = c.ws+11*c.n+14 := rfl
  have hnle : c.n ≤ B := by
    have := Nat.le_mul_of_pos_right c.n (show 0 < c.L+3 by omega); omega
  have h5W : ((5^c.n : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h5B) c.hBw
  have h2n : 2^c.n ≤ 5^c.n := Nat.pow_le_pow_left (by norm_num) _
  have h2W : ((2^c.n : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h2n) h5W
  unfold m5SP
  refine smOkQT_cons _ (T1 := 40*c.n+100) (T2 := 160*c.n+400-(40*c.n+100)) ?_ ?_
    (fun s1 e1 => ?_) (by omega)
  · refine m5_ok_pw (a := a) hI.pw [k 5, v 4, v 3] 27 s 5 c.n c.ws
      (by simp [slEv, h4, h3]) (by intro e he; simp at he; rcases he with rfl | rfl | rfl <;>
        simp [slRok, h3, h4] <;> omega) hd c.hS (by norm_num) (by omega) h5W
  · simp [Sm.cost, Expr.cost, m5E, slEv, h4]; omega
  obtain ⟨v1, ρ1⟩ : ∃ v, s1.ρ = Function.update s.ρ 27 v := ⟨_, by rw [e1]; rfl⟩
  have μ1 : s1.μ = m5PwMem s.μ 5 c.n c.ws := by
    rw [e1]; simp [Sm.step, m5E_Mpw, slEv, h4, h3]
  have rr1 : s1.r = s.r ∪ m3cells c.ws (c.n+1) := by
    rw [e1]; simp [Sm.step, m5E_Rpw, slEv, h4, h3]
  have hμ1v : ∀ k ≤ c.n, s1.μ (c.ws+k) = ((5^k : ℕ) : ℤ) := fun k hk => by
    rw [μ1]; exact m5PwMem_val hk
  have hμ1o : ∀ z, (z < c.ws ∨ c.ws+c.n+1 ≤ z) → s1.μ z = s.μ z := fun z hz => by
    rw [μ1]; exact m5PwMem_out hz
  have hr1 : s.r ⊆ s1.r := by rw [rr1]; exact Set.subset_union_left
  have h11' : s1.ρ 11 = c.pw2 := by rw [ρ1]; simp [Function.update_apply, h11]
  have h4' : s1.ρ 4 = c.n := by rw [ρ1]; simp [Function.update_apply, h4]
  refine smOkQT_cons _ (T1 := 40*c.n+100) (T2 := 160*c.n+400-(40*c.n+100)-(40*c.n+100)) ?_ ?_
    (fun s2 e2 => ?_) (by omega)
  · refine m5_ok_pw (a := a) hI.pw [k 2, v 4, v 11] 27 s1 2 c.n c.pw2
      (by simp [slEv, h4', h11']) (by intro e he; simp at he; rcases he with rfl | rfl | rfl <;>
        simp [slRok, h11', h4'] <;> omega) hd c.hS (by norm_num) (by omega) h2W
  · simp [Sm.cost, Expr.cost, m5E, slEv, h4']; omega
  obtain ⟨v2, ρ2⟩ : ∃ v, s2.ρ = Function.update s1.ρ 27 v := ⟨_, by rw [e2]; rfl⟩
  have μ2 : s2.μ = m5PwMem s1.μ 2 c.n c.pw2 := by
    rw [e2]; simp [Sm.step, m5E_Mpw, slEv, h4', h11']
  have rr2 : s2.r = s1.r ∪ m3cells c.pw2 (c.n+1) := by
    rw [e2]; simp [Sm.step, m5E_Rpw, slEv, h4', h11']
  have hμ2o1 : ∀ k ≤ c.n, s2.μ (c.ws+k) = ((5^k : ℕ) : ℤ) := fun k hk => by
    rw [μ2, m5PwMem_out (Or.inl (by omega))]; exact hμ1v k hk
  have hμ2v : ∀ k ≤ c.n, s2.μ (c.pw2+k) = ((2^k : ℕ) : ℤ) := fun k hk => by
    rw [μ2]; exact m5PwMem_val hk
  have hμ2o : ∀ z, (z < c.ws ∨ c.pw2+c.n+1 ≤ z) → s2.μ z = s.μ z := fun z hz => by
    rw [μ2, m5PwMem_out (by omega : z < c.pw2 ∨ c.pw2+c.n+1 ≤ z)]; exact hμ1o z (by omega)
  have hr2 : s.r ⊆ s2.r := by rw [rr2]; exact hr1.trans Set.subset_union_left
  have hc1 : ∀ k ≤ c.n, ((c.ws+k : ℕ) : ℤ) ∈ s2.r := fun k hk => by
    rw [rr2, rr1]; exact Or.inl (Or.inr (m3cells_mem.mpr ⟨by omega, by omega⟩))
  have hc2 : ∀ k ≤ c.n, ((c.pw2+k : ℕ) : ℤ) ∈ s2.r := fun k hk => by
    rw [rr2]; exact Or.inr (m3cells_mem.mpr ⟨by omega, by omega⟩)
  have h3' : s2.ρ 3 = c.ws := by
    rw [ρ2, ρ1]; simp [Function.update_apply, h3]
  have h4'' : s2.ρ 4 = c.n := by rw [ρ2, ρ1]; simp [Function.update_apply, h4]
  refine smOkQT_cons _ (T1 := 10) (T2 := 10) ?_ ?_ (fun s3 e3 => ?_) (by omega)
  · simp only [Sm.ok, slRok, slEv, h3', h4'']
    and_intros
    all_goals try omega
    all_goals first | trivial | (have := hc1 c.n le_rfl; simpa using this) | (rw [hμ2o1 c.n le_rfl]; positivity)
  · simp [Sm.cost, Expr.cost]
  have ρ3 : s3.ρ = Function.update s2.ρ 18 (5^c.n) := by
    rw [e3]; simp only [Sm.step, slEv, h3', h4'']
    rw [hμ2o1 c.n le_rfl, Int.toNat_natCast]
  have μ3 : s3.μ = s2.μ := by rw [e3]; rfl
  have rr3 : s3.r = s2.r := by rw [e3]; rfl
  refine smOkQT_cons _ (T1 := 10) (T2 := 0) ?_ ?_ (fun s4 e4 => smOkQT_nil _ ?_) (by omega)
  · simp [Sm.ok, slRok, slEv]
  · simp [Sm.cost, Expr.cost]
  have ρ4 : s4.ρ = Function.update s3.ρ 10 0 := by rw [e4]; simp [Sm.step, slEv]
  have μ4 : s4.μ = s2.μ := by rw [e4]; exact μ3
  have rr4 : s4.r = s2.r := by rw [e4]; exact rr3
  refine ⟨fun k hk => ?_, fun k hk => ?_, ?_, ?_, fun y h18 h10 h27 => ?_, fun z hz => ?_, ?_⟩
  · rw [μ4, rr4]; exact ⟨hμ2o1 k hk, hc1 k hk⟩
  · rw [μ4, rr4]; exact ⟨hμ2v k hk, hc2 k hk⟩
  · rw [ρ4, ρ3]; simp [Function.update_apply]
  · rw [ρ4]; simp
  · rw [ρ4, ρ3, ρ2, ρ1]; simp [Function.update_apply, h18, h10, h27]
  · rw [μ4]; exact hμ2o z hz
  · rw [rr4]; exact hr2

end

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M4C lim B)


set_option maxHeartbeats 4000000 in
theorem m4_setup (hI : M5Inst P a) (hd : d < lim.depth) (mem0 : ℕ → ℤ) (live0 : Set ℤ) (s : SlSt)
    (h0 : s.ρ 0 = c.u) (h1 : s.ρ 1 = c.sb) (h2 : s.ρ 2 = c.kt) (h3 : s.ρ 3 = c.ws)
    (hμ : s.μ = mem0) (hr : s.r = live0)
    (hv : ∀ k < 6, mem0 (c.u+k) = (([c.n, c.h, c.L, c.j, c.catJ, c.cat].getD k 0 : ℕ) : ℤ) ∧
      ((c.u+k : ℕ) : ℤ) ∈ live0) :
    smOkQT (lim := lim) (P := P) (d := d) (B := B) (m5E a) (m5Setup a) s (160*c.n+900) (fun s' =>
      M4St c mem0 live0 s' ∧ s'.ρ 10 = 0 ∧ s'.ρ 20 = s.ρ 20) := by
  have hws := c.hws; have hsp0 := c.en_sp
  have ep : c.pw2 = c.ws+c.n+1 := rfl
  have epm : c.pm5 = c.ws+2*c.n+2 := rfl
  have ei2 : c.i2 = c.ws+2*c.n+12 := rfl
  have een : c.en = c.ws+11*c.n+14 := rfl
  rw [m5Setup_eq]
  have := smOkQT_append (lim := lim) (P := P) (d := d) (B := B) (m5E a) (m5SR ++ m5ST) (m5SP a) s
    500 (160*c.n+400) (fun s' => M4St c mem0 live0 s' ∧ s'.ρ 10 = 0 ∧ s'.ρ 20 = s.ρ 20) ?_
  · simpa [show 500 + (160*c.n+400) = 160*c.n+900 by omega] using this
  subst hμ hr
  have hR := m4_setupR (P := P) (d := d) c (m5E a) s.μ s.r s h0 h1 h2 h3 hv
  refine smOkQT_append _ _ _ s 300 200 _ (smOkQT_mono hR (fun s1 hq => ?_))
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q11, q12, q13, q14, q15, q16, q17, qρ, qμ, qr⟩ := hq
  refine smOkQT_mono (m4_setupT (P := P) (d := d) c (m5E a) s1 q12 q13 q14) (fun s2 qt => ?_)
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := qt
  have h3' : s2.ρ 3 = c.ws := by rw [t1]; exact q3
  have h4' : s2.ρ 4 = c.n := by rw [t1]; exact q4
  have h11' : s2.ρ 11 = c.pw2 := by rw [t1]; exact q11
  refine smOkQT_mono (m4_setupP (P := P) (d := d) c hI hd s2 h3' h4' h11') (fun s3 qp => ?_)
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := qp
  have hws := c.hws; have hsp0 := c.en_sp
  have ep : c.pw2 = c.ws+c.n+1 := rfl
  have epm : c.pm5 = c.ws+2*c.n+2 := rfl
  have ei5 : c.i5 = c.ws+2*c.n+7 := rfl
  have ei2 : c.i2 = c.ws+2*c.n+12 := rfl
  have een : c.en = c.ws+11*c.n+14 := rfl
  have hρ : ∀ y, y ≠ 18 → y ≠ 10 → y ≠ 27 → s3.ρ y = s1.ρ y := fun y a b c' => by
    rw [p5 y a b c', t1]
  have hr3 : s.r ⊆ s3.r := (qr.symm ▸ subset_rfl : s.r ⊆ s1.r).trans (t6.trans p7)
  have hr1 : s1.r = s.r := qr
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨p1, p2, ?_, ?_, ?_⟩, ?_, hr3⟩, p4, by rw [hρ 20 (by omega) (by omega) (by omega), qρ 20 (Or.inr (by omega))]⟩
  · rw [hρ 0 (by omega) (by omega) (by omega)]; exact q0
  · rw [hρ 1 (by omega) (by omega) (by omega)]; exact q1
  · rw [hρ 2 (by omega) (by omega) (by omega)]; exact q2
  · rw [hρ 3 (by omega) (by omega) (by omega)]; exact q3
  · rw [hρ 4 (by omega) (by omega) (by omega)]; exact q4
  · rw [hρ 5 (by omega) (by omega) (by omega)]; exact q5
  · rw [hρ 6 (by omega) (by omega) (by omega)]; exact q6
  · rw [hρ 7 (by omega) (by omega) (by omega)]; exact q7
  · rw [hρ 8 (by omega) (by omega) (by omega)]; exact q8
  · rw [hρ 9 (by omega) (by omega) (by omega)]; exact q9
  · rw [hρ 11 (by omega) (by omega) (by omega)]; exact q11
  · rw [hρ 12 (by omega) (by omega) (by omega)]; exact q12
  · rw [hρ 13 (by omega) (by omega) (by omega)]; exact q13
  · rw [hρ 14 (by omega) (by omega) (by omega)]; exact q14
  · rw [hρ 15 (by omega) (by omega) (by omega)]; exact q15
  · rw [hρ 16 (by omega) (by omega) (by omega)]; exact q16
  · rw [hρ 17 (by omega) (by omega) (by omega)]; exact q17
  · exact p3
  · intro t ht
    obtain ⟨e1, e2⟩ := (t2 t ht)
    exact ⟨by rw [p6 _ (Or.inr (by omega)), e1], p7 e2⟩
  · intro t ht
    obtain ⟨e1, e2⟩ := (t3 t ht)
    exact ⟨by rw [p6 _ (Or.inr (by omega)), e1], p7 e2⟩
  · intro t ht
    obtain ⟨e1, e2⟩ := (t4 t ht)
    exact ⟨by rw [p6 _ (Or.inr (by omega)), e1], p7 e2⟩
  · intro z _ hz
    rw [p6 z (by omega), t5 z (by omega), qμ]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM4Main1` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `keyTab` (M4): the stages of the main program, as one-state Hoare triples
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M4C lim B) (mem0 : ℕ → ℤ) (live0 : Set ℤ)

/-- After the setup and the two initial registers. -/
def M4IB (W : ℕ) (s : SlSt) : Prop :=
  M4St c mem0 live0 s ∧ s.ρ 10 = W ∧ s.ρ 31 = 2^c.n ∧ s.ρ 34 = 0

theorem m4_main_set (hB : (B : ℤ) ≤ lim.word) :
    HT lim P d (smStmt [.ld 31 (v 11 +' v 4), .set 34 (k 0)])
      (fun s => M4St c mem0 live0 s ∧ s.ρ 10 = 0) (fun _ => 40) (fun _ s' => M4IB c mem0 live0 0 s') := by
  refine HT.smQT (m5E 0) hB _ _ 40 _ (fun s hs => ?_)
  obtain ⟨hst, h10⟩ := hs
  have hst0 := hst
  obtain ⟨⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r11, r12, r13, r14, r15, r16, r17, r18⟩,
    ⟨tw5, tw2, tpm, ti5, ti2⟩, ag, hl⟩ := hst
  have hws := c.hws; have hnB := c.hnB; have hBs := c.hBs
  have ep : c.pw2 = c.ws+c.n+1 := rfl
  have h2n : 2^c.n ≤ 5^c.n := Nat.pow_le_pow_left (by norm_num) _
  obtain ⟨t1, t2⟩ := tw2 c.n le_rfl
  have hsp := c.en_sp
  have een : c.en = c.ws+11*c.n+14 := rfl
  refine smOkQT_cons _ (T1 := 20) (T2 := 20) ?_ ?_ (fun s1 e1 => ?_) (by omega)
  · simp only [Sm.ok, slRok, slEv, r11, r4]
    and_intros <;> first | trivial | omega | exact t2 | exact Nat.zero_le _ | (rw [t1]; positivity)
  · simp [Sm.cost, Expr.cost]
  have ρ1 : s1.ρ = Function.update s.ρ 31 (2^c.n) := by
    rw [e1]; simp [Sm.step, slEv, r11, r4, t1]; congr 1
  refine smOkQT_cons _ (T1 := 20) (T2 := 0) ?_ ?_ (fun s2 e2 => smOkQT_nil _ ?_) (by omega)
  · simp only [Sm.ok, slRok, slEv] <;> first | trivial | exact Nat.zero_le _
  · simp [Sm.cost, Expr.cost]
  · have ρ2 : s2.ρ = Function.update s1.ρ 34 0 := by
      rw [e2]; simp [Sm.step, slEv]
    have μ2 : s2.μ = s.μ := by rw [e2, e1]; rfl
    have rr2 : s2.r = s.r := by rw [e2, e1]; rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine M4St.frame c hst0 c.ltr le_rfl (fun z _ _ => by rw [μ2]) (by rw [rr2])
        (fun y hy => ?_)
      rw [ρ2, ρ1]; simp only [Function.update_apply]
      rw [if_neg (by omega), if_neg (by omega)]
    · rw [ρ2, ρ1]; simp [Function.update_apply, h10]
    · rw [ρ2, ρ1]; simp [Function.update_apply]
    · rw [ρ2]; simp


theorem HT.pt {S : Stmt} {pre : SlSt → Prop} {T : SlSt → ℕ} {post : SlSt → SlSt → Prop}
    (h : ∀ s0, pre s0 → HT lim P d S (fun s => s = s0) T post) : HT lim P d S pre T post :=
  fun s r0 hr hs => h s hs s r0 hr rfl

theorem m4_main_sum (hB : (B : ℤ) ≤ lim.word) (wv : ℕ → ℕ)
    (hw : ∀ t ≤ c.L, mem0 (c.u+12+c.L+t) = (wv t : ℤ) ∧ ((c.u+12+c.L+t : ℕ) : ℤ) ∈ live0)
    (hW : ∑ t ∈ Finset.range (c.L+1), wv t + c.n ≤ B) :
    HT lim P d (Stmt.for 24 (v 6 +' k 1) (smStmt m4SumBody))
      (fun s => M4IB c mem0 live0 0 s) (fun _ => (c.L+1)*50+10)
      (fun _ s' => M4IB c mem0 live0 (∑ t ∈ Finset.range (c.L+1), wv t) s') :=
  HT.pt fun s0 hs0 => HT.mono (m4_sumloop c mem0 live0 hB s0.ρ wv hs0.1.1.1 hs0.1.1.2.2.2.2.2.2.1 hw hW)
    (fun s hs => by subst hs; exact ⟨hs0.1, by simp [hs0.2.1], fun y _ _ _ => rfl⟩)
    (fun s _ => le_rfl) (fun s s' hs h => by
      subst hs
      exact ⟨h.1, h.2.1, by rw [h.2.2 31 (by norm_num) (by norm_num) (by norm_num)]; exact hs0.2.2.1,
        by rw [h.2.2 34 (by norm_num) (by norm_num) (by norm_num)]; exact hs0.2.2.2⟩)

theorem m4_main_fill (hB : (B : ℤ) ≤ lim.word) (W : ℕ) (Em : ℕ → ℕ → ℕ) (L : ℕ → List ℕ) :
    HT lim P d (Stmt.for 19 (v 9 *' v 18) (smStmt m4Fill))
      (fun s => M4IB c mem0 live0 W s) (fun _ => c.cat*5^c.n*40+30)
      (fun _ s' => M4IB c mem0 live0 W s' ∧
        M4Tab c s' (m4mk c.n W Em L 0 0 0)) := by
  refine HT.pt fun s0 hs0 => ?_
  obtain ⟨⟨⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r11, r12, r13, r14, r15, r16, r17, r18⟩, _⟩, h10, h31, h34⟩ := id hs0
  refine HT.mono (m4_fill c mem0 live0 hB s0.ρ s0.r r9 r18 r2)
    (fun s hs => ?_) (fun s _ => le_rfl) (fun s s' hs h => ?_)
  · subst hs; exact ⟨hs0.1, fun y _ => rfl, fun z hz => by omega, subset_rfl⟩
  · subst hs
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨⟨h1, by rw [h2 10 (by norm_num)]; exact h10, by rw [h2 31 (by norm_num)]; exact h31,
      by rw [h2 34 (by norm_num)]; exact h34⟩, ?_⟩
    exact (M4Tab.zero c h3).congr c (fun q cc => ⟨fun h => absurd h (m4mk_zero _ _ _ _ _ _), fun h => absurd h (m4mk_zero _ _ _ _ _ _)⟩)

/-- After the marks: the table holds `tb`. -/
def M4IE (tb : ℕ → ℕ → Prop) (s : SlSt) : Prop := M4St c mem0 live0 s ∧ s.ρ 34 = 0 ∧ M4Tab c s tb

theorem m4_main_ploop (hB : (B : ℤ) ≤ lim.word) (hI : M5Inst P a) (hd : d < lim.depth)
    (W : ℕ) (Em : ℕ → ℕ → ℕ) (L : ℕ → List ℕ) (ptrf Mf : ℕ → ℕ)
    (sem : M4Sem c mem0 live0 W Em L ptrf Mf) :
    HT lim P d (Stmt.for 20 (v 9) (m4PBody a))
      (fun s => M4IB c mem0 live0 W s ∧ M4Tab c s (m4mk c.n W Em L 0 0 0))
      (fun _ => (∑ j ∈ Finset.range c.cat, (300*c.n+200+((L j).length*m4Cs c.n+20)+10))+10)
      (fun _ s' => M4IE c mem0 live0 (m4mk c.n W Em L c.cat 0 0) s') := by
  refine HT.pt fun s0 hs0 => ?_
  obtain ⟨⟨hst, h10, h31, h34⟩, hT⟩ := hs0
  refine HT.mono (m4_ploop c mem0 live0 hB hI hd s0.ρ s0.r W Em L ptrf Mf sem h10 h31)
    (fun s hs => ?_) (fun s _ => ?_) (fun s s' hs h => ?_)
  · subst hs; exact ⟨hst, fun y _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl, hT, subset_rfl⟩
  · exact le_rfl
  · subst hs
    obtain ⟨h1, h2, h3, h4⟩ := h
    exact ⟨h1, by rw [h2 34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact h34, h3⟩


theorem m4_main_router (hB : (B : ℤ) ≤ lim.word) (hI : M5Inst P a) (hd : d < lim.depth)
    (tb : ℕ → ℕ → Prop) (row : ℕ → ℕ → ℕ) (off : ℕ → ℕ) (h : M4RkH c tb row off) :
    HT lim P d (Stmt.for 20 (v 9) (Stmt.for 19 (v 18) (m4RBody a)))
      (fun s => M4IE c mem0 live0 tb s)
      (fun _ => c.cat*(5^c.n*(360*c.n+420)+40)+20)
      (fun _ s' => M4St c mem0 live0 s' ∧ s'.ρ 34 = off c.cat ∧ M4RkCells c tb row off c.cat 0 s') := by
  refine HT.pt fun s0 hs0 => ?_
  obtain ⟨hst, h34, hT⟩ := hs0
  refine HT.mono (m4_router c mem0 live0 tb row off s0.r hB hI hd h)
    (fun s hs => ?_) (fun s _ => le_rfl) (fun s s' hs hq => ?_)
  · subst hs
    refine ⟨hst, by rw [h34, h.o0, h.rz], subset_rfl, ?_⟩
    intro q' hq' r' hr'
    have := hT q' hq' (m4Cd c.n r') (m4Cd_lt _ _)
    simpa using this
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hq
    exact ⟨h1, by rw [h3, h.rz]; rfl, h5⟩

theorem m4_main_fin (hB : (B : ℤ) ≤ lim.word) :
    HT lim P d (smStmt [.set 0 (v 34)]) (fun _ => True) (fun _ => 20)
      (fun s s' => s'.ρ 0 = s.ρ 34 ∧ s'.μ = s.μ ∧ s'.r = s.r) := by
  refine HT.smQT (m5E 0) hB _ _ 20 _ (fun s _ => ?_)
  refine smOkQT_cons _ (T1 := 20) (T2 := 0) ?_ ?_ (fun s1 e1 => smOkQT_nil _ ?_) (by omega)
  · simp only [Sm.ok, slRok, slEv] <;> first | trivial | exact Nat.zero_le _
  · simp [Sm.cost, Expr.cost]
  · rw [e1]; simp [Sm.step, slEv]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM4Inst` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `keyTab` (M4): the real data of the marks, and the hypotheses of the rank walk
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

section

variable (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : Ac.Sample)

/-- The erased masks of the prefixes. -/
def m4Mf (q : ℕ) : ℕ := if h : q < (U.catalog Ac.j).length then h2Q3Mask (Ac.erased ⟨q, h⟩) else 0

/-- Their digits. -/
def m4Em (q k : ℕ) : ℕ := h2q3m5Dg (m4Mf U Ac q) 2 k

/-- The sampled word codes. -/
def m4Ls (q : ℕ) : List ℕ :=
  if h : q < (U.catalog Ac.j).length then (S ⟨q, h⟩).map h2Q3WordCode else []

theorem m4hit_congr (n : ℕ) (E E' : ℕ → ℕ) (hE : ∀ k < n, E k = E' k) (W x m cc : ℕ) :
    m4hit n E W x m cc ↔ m4hit n E' W x m cc := by
  unfold m4hit
  have : ∑ k ∈ Finset.range n, E k * m4nzf (h2q3m5Dg x 5 k) =
      ∑ k ∈ Finset.range n, E' k * m4nzf (h2q3m5Dg x 5 k) :=
    Finset.sum_congr rfl fun k hk => by rw [hE k (Finset.mem_range.mp hk)]
  rw [this]

theorem m4_mem_pp (p : Ac.Pre) (γ : Word U.n) :
    (p.val, h2Q3WordCode γ) ∈ h2Q3MSlots U Ac ρ S ↔ m4pp U Ac ρ S p.val γ = true := by
  rw [m5_slots_mem]
  simp [m4pp, p.2]

theorem m4_tb_iff (p : Ac.Pre) (hb : H2Q3SBnd U Ac ρ) (γ : Word U.n) :
    m4mk U.n (∑ d, Ac.w d) (m4Em U Ac) (m4Ls U Ac S) (U.catalog Ac.j).length 0 0 p.val
        (h2Q3WordCode γ) ↔ m4pp U Ac ρ S p.val γ = true := by
  rw [m4mk_final]
  have hp : p.val < (U.catalog Ac.j).length := p.2
  have hLs : m4Ls U Ac S p.val = (S p).map h2Q3WordCode := by
    simp [m4Ls, hp]
  have hEm : ∀ k < U.n, m4Em U Ac p.val k = m5in (Ac.erased p) k := fun k hk => by
    unfold m4Em m4Mf
    rw [dif_pos hp]; exact m5mask_dg _ k hk
  rw [← m4_mem_pp U Ac ρ S p γ, m4_slots_mem U Ac ρ S hb]
  rw [hLs]
  constructor
  · rintro ⟨-, x, hx, m, hm, hh⟩
    obtain ⟨ω, hω, rfl⟩ := List.mem_map.mp hx
    rw [m4hit_congr _ _ _ hEm, m4_hit_iff] at hh
    exact ⟨ω, hω, m, hm, hh.1, hh.2⟩
  · rintro ⟨ω, hω, m, hm, hc, hcode⟩
    refine ⟨p.2, _, List.mem_map.mpr ⟨ω, hω, rfl⟩, m, hm, ?_⟩
    rw [m4hit_congr _ _ _ hEm, m4_hit_iff]
    exact ⟨hc, hcode⟩

variable {lim : Limits} {B : ℕ} (c : M4C lim B)

/-- The marks, as the program finishes with them. -/
def m4TB (W : ℕ) : ℕ → ℕ → Prop := m4mk c.n W (m4Em U Ac) (m4Ls U Ac S) c.cat 0 0

theorem m4_tb_rank (hb : H2Q3SBnd U Ac ρ) (hn : c.n = U.n) (hcat : c.cat = (U.catalog Ac.j).length)
    (q r : ℕ) (hr : r < 5^c.n) (hl : r < (allWords U.n).length) :
    m4TB U Ac S c (∑ d, Ac.w d) q (m4Cd c.n r) ↔
      m4pp U Ac ρ S q ((allWords U.n)[r]'hl) = true := by
  have hcd : m4Cd c.n r = h2Q3WordCode ((allWords U.n)[r]'hl) := by
    rw [h2q3m5_rank_code U.n r (by rw [← hn]; exact hr) hl]
    unfold m4Cd h2q3m5Acc h2q3m5Dg
    rw [hn]
  by_cases hq : q < (U.catalog Ac.j).length
  · have := m4_tb_iff U Ac ρ S ⟨q, hq⟩ hb ((allWords U.n)[r]'hl)
    unfold m4TB; rw [hcd, hn, hcat]; exact this
  · have h1 : ¬ m4TB U Ac S c (∑ d, Ac.w d) q (m4Cd c.n r) := by
      unfold m4TB; rw [m4mk_final]; rw [hcat]; exact fun h => hq h.1
    have h2 : m4pp U Ac ρ S q ((allWords U.n)[r]'hl) = false := by simp [m4pp, hq]
    simp [h1, h2]

theorem m4_rkH (hb : H2Q3SBnd U Ac ρ) (hn : c.n = U.n) (hcat : c.cat = (U.catalog Ac.j).length) :
    M4RkH c (m4TB U Ac S c (∑ d, Ac.w d)) (fun q r => m5row (allWords U.n) (m4pp U Ac ρ S q) r)
      (m4off U Ac ρ S) where
  inj := fun r r' hr hr' h => by
    have hl : r < (allWords U.n).length := by rw [h2q3m5_len_allWords, ← hn]; exact hr
    have hl' : r' < (allWords U.n).length := by rw [h2q3m5_len_allWords, ← hn]; exact hr'
    have e : ∀ r (hl : r < (allWords U.n).length), m4Cd c.n r = h2Q3WordCode ((allWords U.n)[r]'hl) := by
      intro r hl
      rw [h2q3m5_rank_code U.n r (by rw [h2q3m5_len_allWords] at hl; exact hl) hl]
      unfold m4Cd h2q3m5Acc h2q3m5Dg
      rw [hn]
    rw [e r hl, e r' hl'] at h
    exact (List.Nodup.getElem_inj_iff (nodup_allWords U.n)).mp (h2q3m5_code_inj h)
  rsucc := fun q r hr => by
    have hl : r < (allWords U.n).length := by rw [h2q3m5_len_allWords, ← hn]; exact hr
    rw [m5row_succ _ _ r hl]
    have := m4_tb_rank U Ac ρ S c hb hn hcat q r hr hl
    simp only [this]
  rle := fun q r => m5row_le _ _ _
  osucc := fun q => by
    rw [m4_off_succ]
    congr 1
    unfold m4row
    rw [List.length_map, ← m5row_full, h2q3m5_len_allWords, hn]
  o0 := by simp [m4off]
  rz := fun q => by simp [m5row]


end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM4Main2` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `keyTab` (M4): the main program
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M4C lim B) (mem0 : ℕ → ℤ) (live0 : Set ℤ)

theorem m4_tsub (x y : ℕ) : y ≤ x + y - x := by rw [Nat.add_sub_cancel_left]

/-- The final state of the program. -/
def M4QF (tb : ℕ → ℕ → Prop) (row : ℕ → ℕ → ℕ) (off : ℕ → ℕ) (mem0 : ℕ → ℤ) (live0 : Set ℤ)
    (s' : SlSt) : Prop :=
  s'.ρ 0 = off c.cat ∧
    (∀ z, (z < c.kt ∨ c.kt+c.cat*5^c.n ≤ z) →
      (z < c.ws ∨ c.ws+((c.n+2)^2+4*(c.n+c.L+4)+16) ≤ z) → s'.μ z = mem0 z) ∧
    live0 ⊆ s'.r ∧ M4RkCells c tb row off c.cat 0 s'

set_option maxHeartbeats 4000000 in
theorem m4_main (hB : (B : ℤ) ≤ lim.word) (hI : M5Inst P a) (hd : d < lim.depth)
    (W : ℕ) (Em : ℕ → ℕ → ℕ) (L : ℕ → List ℕ) (ptrf Mf wv : ℕ → ℕ)
    (sem : M4Sem c mem0 live0 W Em L ptrf Mf)
    (hw : ∀ t ≤ c.L, mem0 (c.u+12+c.L+t) = (wv t : ℤ) ∧ ((c.u+12+c.L+t : ℕ) : ℤ) ∈ live0)
    (hW : ∑ t ∈ Finset.range (c.L+1), wv t + c.n ≤ B) (hWd : ∑ t ∈ Finset.range (c.L+1), wv t = W)
    (hv : ∀ k < 6, mem0 (c.u+k) = (([c.n, c.h, c.L, c.j, c.catJ, c.cat].getD k 0 : ℕ) : ℤ) ∧
      ((c.u+k : ℕ) : ℤ) ∈ live0)
    (row : ℕ → ℕ → ℕ) (off : ℕ → ℕ) (h : M4RkH c (m4mk c.n W Em L c.cat 0 0) row off) :
    HT lim P d (m4Main a)
      (fun s => s.ρ 0 = c.u ∧ s.ρ 1 = c.sb ∧ s.ρ 2 = c.kt ∧ s.ρ 3 = c.ws ∧ s.μ = mem0 ∧ s.r = live0)
      (fun _ => (160*c.n+900) + (40 + (((c.L+1)*50+10) + ((c.cat*5^c.n*40+30) +
        (((∑ j ∈ Finset.range c.cat, (300*c.n+200+((L j).length*m4Cs c.n+20)+10))+10) +
        ((c.cat*(5^c.n*(360*c.n+420)+40)+20) + 20))))))
      (fun _ s' => M4QF c (m4mk c.n W Em L c.cat 0 0) row off mem0 live0 s') := by
  subst hWd
  unfold m4Main
  have H0 : HT lim P d (smStmt (m5Setup a))
      (fun s => s.ρ 0 = c.u ∧ s.ρ 1 = c.sb ∧ s.ρ 2 = c.kt ∧ s.ρ 3 = c.ws ∧ s.μ = mem0 ∧ s.r = live0)
      (fun _ => 160*c.n+900) (fun s s' => M4St c mem0 live0 s' ∧ s'.ρ 10 = 0 ∧ s'.ρ 20 = s.ρ 20) :=
    HT.smQT (m5E a) hB _ _ _ _ (fun s hs =>
      m4_setup c hI hd mem0 live0 s hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2 hv)
  have H56 : HT lim P d (Stmt.for 20 (v 9) (Stmt.for 19 (v 18) (m4RBody a)) ;; smStmt [.set 0 (v 34)])
      (fun s => M4IE c mem0 live0 (m4mk c.n _ Em L c.cat 0 0) s)
      (fun _ => (c.cat*(5^c.n*(360*c.n+420)+40)+20) + 20)
      (fun _ s' => M4QF c (m4mk c.n _ Em L c.cat 0 0) row off mem0 live0 s') :=
    HT.seq (m4_main_router c mem0 live0 hB hI hd _ row off h)
      (m4_main_fin (lim := lim) (P := P) (d := d) (B := B) hB)
      (fun s hs => hs) (fun s s1 hs hq => trivial) (fun s _ => Nat.le_add_right _ _) (fun s s1 _ _ => m4_tsub _ _)
      (fun s s1 s2 _ hq1 hq2 => by
        obtain ⟨h1, h2, h3⟩ := hq1
        obtain ⟨-, -, hag, hl⟩ := h1
        refine ⟨by rw [hq2.1, h2], fun z hz1 hz2 => by rw [hq2.2.1]; exact hag z hz1 hz2,
          by rw [hq2.2.2]; exact hl, ?_⟩
        intro q' hq' r' hr'
        have := h3 q' hq' r' hr'
        rw [hq2.2.1, hq2.2.2]; exact this)
  refine HT.seq H0 (HT.seq (m4_main_set c mem0 live0 hB)
    (HT.seq (m4_main_sum c mem0 live0 hB wv hw hW)
      (HT.seq (m4_main_fill c mem0 live0 hB _ Em L)
        (HT.seq (m4_main_ploop c mem0 live0 hB hI hd _ Em L ptrf Mf sem) H56
          (fun s hs => hs) (fun s s1 hs hq => hq) (fun s _ => Nat.le_add_right _ _) (fun s s1 _ _ => m4_tsub _ _)
          (fun s s1 s2 _ _ hq => hq))
        (fun s hs => hs) (fun s s1 hs hq => hq) (fun s _ => Nat.le_add_right _ _) (fun s s1 _ _ => m4_tsub _ _)
        (fun s s1 s2 _ _ hq => hq))
      (fun s hs => hs) (fun s s1 hs hq => hq) (fun s _ => Nat.le_add_right _ _) (fun s s1 _ _ => m4_tsub _ _)
      (fun s s1 s2 _ _ hq => hq))
    (fun s hs => hs) (fun s s1 hs hq => hq) (fun s _ => Nat.le_add_right _ _) (fun s s1 _ _ => m4_tsub _ _)
    (fun s s1 s2 _ _ hq => hq))
    (fun s hs => hs) (fun s s1 hs hq => ⟨hq.1, hq.2.1⟩) (fun s _ => Nat.le_add_right _ _) (fun s s1 _ _ => m4_tsub _ _)
    (fun s s1 s2 _ _ hq => hq)

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM5Main` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `umap` (M5): the sum loop and the procedure body
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M5C lim B) {U : UnitSpec} {Ac : UnitAct U}
  (ρ : Fin (U.L+1) → ℕ) {S : Ac.Sample} (mem0 : ℕ → ℤ) (live0 : Set ℤ)

theorem m5_sum_fin (n : ℕ) (f : Fin n → ℕ) (g : ℕ → ℕ) (hg : ∀ i : Fin n, g i = f i) :
    ∑ i, f i = ∑ i ∈ Finset.range n, g i := by
  rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun i _ => (hg i).symm

set_option maxHeartbeats 4000000 in
theorem m5_sumloop (hB : (B : ℤ) ≤ lim.word) (sem : M5Sem c U Ac ρ S mem0 live0)
    (hsB : ∑ d, ρ d + c.n ≤ B) :
    HT lim P d (Stmt.for 24 (v 6 +' k 1) (smStmt m5SumBody))
      (fun s => M5St c mem0 live0 s ∧ s.ρ 10 = 0 ∧ s.ρ 20 = 0)
      (fun _ => (c.L+1)*50+10)
      (fun s s' => M5St c mem0 live0 s' ∧ s'.ρ 10 = ∑ d, ρ d ∧ s'.ρ 20 = 0) := by
  have hctx := c.hctx; have htop := c.htop; have hum := c.hum; have hws := c.hws; have hBs := c.hBs
  have hLB : c.L + 1 ≤ B := by omega
  have hL : c.L = U.L := sem.hL
  have htot : ∑ d ∈ Finset.range (c.L+1), m5rho ρ d = ∑ d, ρ d := by
    rw [hL]; exact (m5_sum_fin _ ρ (m5rho ρ) (fun i => by simp [m5rho, i.2])).symm
  have hpart : ∀ t, t ≤ c.L+1 → ∑ d ∈ Finset.range t, m5rho ρ d ≤ ∑ d, ρ d := fun t ht => by
    rw [← htot]
    exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr ht)
  have key := HT.for (lim := lim) (P := P) (d := d) (B := B) hB 24 (v 6 +' k 1) (c.L+1)
    (smStmt m5SumBody) (fun t s => M5St c mem0 live0 s ∧ s.ρ 10 = ∑ d ∈ Finset.range t, m5rho ρ d ∧ s.ρ 20 = 0)
    (fun _ => 40)
    (fun t ht s hinv => by
      obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, -⟩ := hinv.1.1
      exact ⟨by simp [slRok, slEv, r6]; omega, by simp [slEv, r6]⟩)
    (fun t ht => by
      refine HT.smQT (m5E 0) hB _ _ 40 _ (fun s hs => ?_)
      obtain ⟨⟨hst, h10, h20⟩, h24⟩ := hs
      have hρt := sem.rho ⟨t, by omega⟩
      have hst0 := hst
      obtain ⟨⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, -⟩, tabs, ag, hl⟩ := hst
      have hmem : s.μ (c.u+11+t) = (ρ ⟨t, by omega⟩ : ℤ) := by
        rw [ag _ (Or.inl (by omega)) (Or.inl (by omega))]; exact hρt.1
      have hrr : ((c.u+11+t : ℕ) : ℤ) ∈ s.r := hl hρt.2
      have hp1 := hpart (t+1) (by omega)
      have hrt : m5rho ρ t = ρ ⟨t, by omega⟩ := by simp [m5rho, show t < U.L+1 by omega]
      unfold m5SumBody
      have hp1' : ∑ d ∈ Finset.range t, m5rho ρ d + ρ ⟨t, by omega⟩ ≤ B := by
        rw [← hrt, ← Finset.sum_range_succ]; omega
      refine smOkQT_cons _ (T1 := 20) (T2 := 20) ?_ ?_ (fun s1 e1 => ?_) (by omega)
      · simp only [Sm.ok, slRok, slEv, r0, h24]
        and_intros
        all_goals first | trivial | omega | exact hrr | (rw [hmem]; positivity)
      · simp [Sm.cost, Expr.cost]
      have ρ1 : s1.ρ = Function.update s.ρ 27 (ρ ⟨t, by omega⟩) := by
        rw [e1]; simp [Sm.step, slEv, r0, h24, hmem]
      refine smOkQT_cons _ (T1 := 20) (T2 := 0) ?_ ?_ (fun s2 e2 => smOkQT_nil _ ?_) (by omega)
      · simp only [Sm.ok, slRok, slEv, ρ1, Function.update_apply, h10]
        and_intros <;> simp <;> omega
      · simp [Sm.cost, Expr.cost]
      · have ρ2 : s2.ρ = Function.update s1.ρ 10 (∑ d ∈ Finset.range t, m5rho ρ d + ρ ⟨t, by omega⟩) := by
          rw [e2]; simp [Sm.step, slEv, ρ1, Function.update_apply, h10]
        have μ2 : s2.μ = s.μ := by rw [e2, e1]; rfl
        have rr2 : s2.r = s.r := by rw [e2, e1]; rfl
        have hρ24 : s2.ρ 24 = t := by rw [ρ2]; simp [Function.update_apply, ρ1, h24]
        refine ⟨hρ24, ?_, ?_, ?_⟩
        · refine M5St.frame c hst0 c.ba (by simp [M5C.ba, M5C.ltr] <;> omega)
            (fun z _ _ => by show s2.μ z = s.μ z; rw [μ2]) (by show s.r ⊆ s2.r; rw [rr2])
            (fun y hy => ?_)
          show Function.update s2.ρ 24 (t+1) y = s.ρ y
          rw [ρ2, ρ1]
          simp only [Function.update_apply]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        · show Function.update s2.ρ 24 (t+1) 10 = _
          rw [ρ2]
          simp [Function.update_apply, Finset.sum_range_succ, hrt]
        · show Function.update s2.ρ 24 (t+1) 20 = _
          rw [ρ2, ρ1]
          simp only [Function.update_apply]
          simpa using h20)

    (le_trans (by exact_mod_cast (show c.L+1 ≤ B by omega)) hB)
  refine HT.mono key (fun s hs => ?_) (fun s hs => ?_) (fun s s' hs h => ?_)
  · refine ⟨M5St.frame c hs.1 c.ba (by simp [M5C.ba, M5C.ltr] <;> omega) (fun z _ _ => rfl)
      subset_rfl (fun y hy => ?_), ?_, ?_⟩
    · simp only [Function.update_apply]; rw [if_neg (by omega)]
    · simp only [Function.update_apply]; rw [if_neg (by omega), hs.2.1]; simp
    · simp only [Function.update_apply]; rw [if_neg (by omega), hs.2.2]
  · have h1 : (v 6 +' k 1).cost = 3 := by simp [Expr.cost]
    simp only [h1, Finset.sum_const, Finset.card_range, smul_eq_mul]
    omega
  · exact ⟨h.2.1, by rw [h.2.2.1, htot], h.2.2.2⟩

end

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M5C lim B) {U : UnitSpec} {Ac : UnitAct U}
  (ρ : Fin (U.L+1) → ℕ) {S : Ac.Sample} (mem0 : ℕ → ℤ) (live0 : Set ℤ)

set_option maxHeartbeats 4000000 in
theorem m5_main (hB : (B : ℤ) ≤ lim.word) (hI : M5Inst P a) (hd : d < lim.depth)
    (sem : M5Sem c U Ac ρ S mem0 live0) (hh : c.h = U.h) (hdin : c.din = (h2Q3MProf U ρ).length)
    (hsB : ∑ d, ρ d + c.n ≤ B) (hhB : c.h + c.n ≤ B)
    (hv : ∀ k < 6, mem0 (c.u+k) = (([c.n, c.h, c.L, c.j, c.catJ, c.cat].getD k 0 : ℕ) : ℤ) ∧
      ((c.u+k : ℕ) : ℤ) ∈ live0) :
    HT lim P d (m5Main a)
      (fun s => s.ρ 0 = c.u ∧ s.ρ 1 = c.kt ∧ s.ρ 2 = c.um ∧ s.ρ 3 = c.ws ∧ s.μ = mem0 ∧
        s.r = live0 ∧ s.ρ 20 = 0)
      (fun _ => (160*c.n+900) + ((c.L+1)*50+10) + (5^c.n*(800*c.n+440) +
        c.din*(c.cat*(c.j*(700*c.n+520)+400*c.n+410)+40) + 10))
      (fun _ s' => M5RInv c ρ mem0 live0 S (5^c.n) s') := by
  unfold m5Main
  have hsetup : HT lim P d (smStmt (m5Setup a))
      (fun s => s.ρ 0 = c.u ∧ s.ρ 1 = c.kt ∧ s.ρ 2 = c.um ∧ s.ρ 3 = c.ws ∧ s.μ = mem0 ∧
        s.r = live0) (fun _ => 160*c.n+900) (fun s s' => M5St c mem0 live0 s' ∧ s'.ρ 10 = 0 ∧ s'.ρ 20 = s.ρ 20) :=
    HT.smQT (m5E a) hB _ _ _ _ (fun s hs =>
      m5_setup c hI hd mem0 live0 s hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2 hv)
  have hSR : HT lim P d (Stmt.for 24 (v 6 +' k 1) (smStmt m5SumBody) ;; Stmt.for 19 (v 18) (m5RBody a))
      (fun s => M5St c mem0 live0 s ∧ s.ρ 10 = 0 ∧ s.ρ 20 = 0)
      (fun _ => ((c.L+1)*50+10) + (5^c.n*(800*c.n+440) +
        c.din*(c.cat*(c.j*(700*c.n+520)+400*c.n+410)+40) + 10))
      (fun _ s' => M5RInv c ρ mem0 live0 S (5^c.n) s') :=
    HT.seq (m5_sumloop c ρ mem0 live0 hB sem hsB)
      (m5_rloop c ρ mem0 live0 hB hI hd sem hh hdin hsB hhB) (fun s hs => hs)
      (fun s s1 hs hq => ⟨hq.1, hq.2.1, hq.2.2⟩) (fun s _ => by omega) (fun s s1 _ _ => by omega)
      (fun s s1 s2 _ _ hq => hq)
  refine HT.seq hsetup hSR (fun s hs => ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1⟩)
    (fun s s1 hs hq => ⟨hq.1, hq.2.1, ?_⟩)
    (fun s _ => by omega) (fun s s1 _ _ => by omega) (fun s s1 s2 _ _ hq => hq)
  rw [hq.2.2, hs.2.2.2.2.2.2]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM5Sem` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `umap` (M5): the static facts of the context
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

section

variable {U : UnitSpec} (Ac : UnitAct U)

/-- The level words of a prefix row in the catalog table. -/
theorem m5_lvl (mem : ℕ → ℤ) (live : Set ℤ) (catJ top : ℕ)
    (hseg : Seg mem catJ ((U.catalog Ac.j).flatMap (h2Q3HistWords U.L)))
    (hin : H2Q3SIn live 0 top catJ ((U.L+2)*(U.catalog Ac.j).length))
    (p : Ac.Pre) (t : ℕ) (ht : t ≤ Ac.j) :
    mem (catJ+(U.L+2)*p.val+(Ac.j-t)) = (h2Q3Mask (histLevel Ac.j (Ac.pre p) t) : ℤ) ∧
      ((catJ+(U.L+2)*p.val+(Ac.j-t) : ℕ) : ℤ) ∈ live := by
  have hj := Ac.hj
  have hlen : ∀ h : Hist U.n, (h2Q3HistWords U.L h).length = U.L+2 := fun h => by
    simp [h2Q3HistWords]
  have hidx : Ac.j - t < U.L+2 := by omega
  have hflen : ((U.catalog Ac.j).flatMap (h2Q3HistWords U.L)).length =
      (U.catalog Ac.j).length*(U.L+2) := by
    simp [List.length_flatMap, hlen]
  have hpl : p.val < (U.catalog Ac.j).length := p.2
  have hlt : p.val*(U.L+2)+(Ac.j-t) < ((U.catalog Ac.j).flatMap (h2Q3HistWords U.L)).length := by
    rw [hflen]
    have := Nat.mul_le_mul_right (U.L+2) (Nat.succ_le_of_lt hpl)
    rw [Nat.succ_mul] at this; omega
  have hget := h2q3m5_flatMap_get (h2Q3HistWords U.L) (U.L+2) hlen (U.catalog Ac.j) p.val (Ac.j-t)
    hpl hidx hlt
  have e1 : (U.L+2)*p.val = p.val*(U.L+2) := Nat.mul_comm _ _
  refine ⟨?_, ?_⟩
  · rw [e1, add_assoc]
    have hs := hseg (p.val*(U.L+2)+(Ac.j-t)) hlt
    rw [hs, hget]
    have hpre : (U.catalog Ac.j)[p.val]'hpl = Ac.pre p := by simp [UnitAct.pre]
    rw [hpre]
    by_cases hte : t = Ac.j
    · subst hte; simp [h2Q3HistWords, histLevel]
    · have h1 : Ac.j - t = (Ac.j - t - 1) + 1 := by omega
      have hl : histLevel Ac.j (Ac.pre p) t = (Ac.pre p).2.getD (Ac.j-1-t) ∅ := by
        simp [histLevel, hte]
      rw [hl]
      simp only [h2Q3HistWords]
      rw [List.getElem_cons, dif_neg (by omega)]
      simp only [List.getElem_map, List.getElem_range]
      congr 3; omega
  · have hb : p.val*(U.L+2)+(Ac.j-t) < (U.L+2)*(U.catalog Ac.j).length := by
      have := Nat.mul_le_mul_right (U.L+2) (Nat.succ_le_of_lt hpl)
      rw [Nat.succ_mul] at this
      rw [Nat.mul_comm (U.L+2) (U.catalog Ac.j).length]; omega
    have := hin.2.2 ((p.val*(U.L+2)+(Ac.j-t) : ℕ) : ℤ) (by positivity) (by exact_mod_cast hb)
    have e2 : catJ+(U.L+2)*p.val+(Ac.j-t) = catJ+(p.val*(U.L+2)+(Ac.j-t)) := by
      rw [e1]; ring
    rw [e2]; push_cast at this ⊢; exact this

variable (A : UnitAct U)

theorem m5_ctx_hdr (ρ : Fin (U.L+1) → ℕ) (mem : ℕ → ℤ) (u catJ catL K tK tR : ℕ)
    (hseg : Seg mem u (h2Q3SCtxWords U A ρ catJ catL K tK tR)) :
    mem u = U.n ∧ mem (u+1) = U.h ∧ mem (u+2) = U.L ∧ mem (u+3) = A.j ∧ mem (u+4) = catJ ∧
      mem (u+5) = (U.catalog A.j).length := by
  have e : ∀ i (h : i < (h2Q3SCtxWords U A ρ catJ catL K tK tR).length), True := fun _ _ => trivial
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [h2Q3SCtxWords] using hseg 0 (by simp [h2Q3SCtxWords])
  · simpa [h2Q3SCtxWords] using hseg 1 (by simp [h2Q3SCtxWords])
  · simpa [h2Q3SCtxWords] using hseg 2 (by simp [h2Q3SCtxWords])
  · simpa [h2Q3SCtxWords] using hseg 3 (by simp [h2Q3SCtxWords])
  · simpa [h2Q3SCtxWords] using hseg 4 (by simp [h2Q3SCtxWords])
  · simpa [h2Q3SCtxWords] using hseg 5 (by simp [h2Q3SCtxWords])

theorem m5_ctx_rho (ρ : Fin (U.L+1) → ℕ) (mem : ℕ → ℤ) (u catJ catL K tK tR : ℕ)
    (hseg : Seg mem u (h2Q3SCtxWords U A ρ catJ catL K tK tR)) (d : Fin (U.L+1)) :
    mem (u+11+d.val) = (ρ d : ℤ) := by
  have hl : 11+d.val < (h2Q3SCtxWords U A ρ catJ catL K tK tR).length := by
    simp [h2Q3SCtxWords]; omega
  have h1 := hseg (11+d.val) hl
  have hq : (h2Q3SCtxWords U A ρ catJ catL K tK tR)[11+d.val]? = some (ρ d : ℤ) := by
    have hh : (h2Q3SCtxWords U A ρ catJ catL K tK tR) =
        [(U.n : ℤ),(U.h : ℤ),(U.L : ℤ),(A.j : ℤ),(catJ : ℤ),((U.catalog A.j).length : ℤ),(catL : ℤ),
          ((U.catalog U.L).length : ℤ),(K : ℤ),(tK : ℤ),(tR : ℤ)] ++
        (List.ofFn (fun d : Fin (U.L+1) => (ρ d : ℤ)) ++ (List.ofFn (fun d : Fin (U.L+1) => (A.w d : ℤ)) ++
          List.ofFn (fun d : Fin (U.L+1) => (U.sizes d.val : ℤ)))) := by
      simp [h2Q3SCtxWords, List.append_assoc]
    rw [hh, List.getElem?_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [List.length_cons, List.length_nil, show 11 + d.val - (0+1+1+1+1+1+1+1+1+1+1+1) = d.val by omega]
    rw [List.getElem?_append_left (by rw [List.length_ofFn]; exact d.2), List.getElem?_ofFn]
    simp [d.2]
  rw [List.getElem?_eq_getElem hl] at hq
  rw [show u+11+d.val = u+(11+d.val) by ring, h1]
  exact Option.some.inj hq

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM5Done` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `umap` (M5): the spec for the whole procedure
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

set_option maxHeartbeats 8000000 in
theorem h2q3m5_meets {P : Program} {a : ℕ} (hI : M5Inst P a) (hP : P[a]? = some (m5Main a))
    (lim : Limits) (d : ℕ) (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : Ac.Sample)
    (mem : ℕ → ℤ) (live : Set ℤ) (u top kt um ws : ℕ) (hlim : H2Q3SUnitLim U lim d 2)
    (hctx : H2Q3SCtxAt U Ac ρ mem live u top) (hbnd : H2Q3SBnd U Ac ρ)
    (hkt : H2Q3MKeyTab U Ac ρ S mem kt)
    (hIn : H2Q3SIn live 0 top kt ((U.catalog Ac.j).length*5^U.n)) (htop : top ≤ um)
    (hum : um+(h2Q3MProf U ρ).length*(U.catalog Ac.j).length ≤ ws)
    (hws : ws+h2Q3MScr U.n U.L ≤ lim.space) :
    IMeets lim P a d [(u : ℤ),(kt : ℤ),(um : ℤ),(ws : ℤ)] mem live
      (3300*((U.n+1)*(U.L+2)*(5^U.n+((h2Q3MProf U ρ).length+1)*((U.catalog Ac.j).length+1))))
      (fun _ μ' r' => SameOn (fun y => (y < um ∨ um+(h2Q3MProf U ρ).length*(U.catalog Ac.j).length ≤ y) ∧
          (y < ws ∨ ws+h2Q3MScr U.n U.L ≤ y)) mem μ' ∧ live ⊆ r' ∧
        H2Q3SIn r' 0 (um+(h2Q3MProf U ρ).length*(U.catalog Ac.j).length) um
          ((h2Q3MProf U ρ).length*(U.catalog Ac.j).length) ∧
        ∀ (i : Fin (h2Q3MProf U ρ).length) (p : Ac.Pre),
          μ' (um+i.val*(U.catalog Ac.j).length+p.val) = h2Q3MMap U Ac ρ S ((h2Q3MProf U ρ).get i) p) := by
  obtain ⟨hS, hdep, hword⟩ := hlim
  obtain ⟨catJ, catL, hseg, hin, hsegJ, hinJ, -, -, -, -⟩ := hctx
  have hwpos : (0 : ℤ) ≤ lim.word := le_trans (by norm_num) hS.const_le
  have hBw : ((lim.word.toNat : ℕ) : ℤ) ≤ lim.word := by rw [Int.toNat_of_nonneg hwpos]
  have hunit := m5_unitWord_ge U.n U.L
  have hu1 : h2Q3SUnitWord U.n U.L ≤ lim.word.toNat := by
    have := Int.toNat_le_toNat hword; simpa using this
  have hBs : lim.space ≤ lim.word.toNat := by
    have := hS.space_le
    have h2 : ((lim.space : ℕ) : ℤ) ≤ ((lim.word.toNat : ℕ) : ℤ) := by rw [Int.toNat_of_nonneg hwpos]; exact this
    exact_mod_cast h2
  let c : M5C lim lim.word.toNat :=
    { u := u, kt := kt, um := um, ws := ws, n := U.n, h := U.h, L := U.L, j := Ac.j, catJ := catJ
      cat := (U.catalog Ac.j).length, top := top, din := (h2Q3MProf U ρ).length
      hS := hS, hBw := hBw, hBs := hBs, h5B := hunit.1.trans hu1, hnB := hunit.2.trans hu1
      hj := Ac.hj, hkt := hIn.2.1, hctx := by have := hin.2.1; simp only [h2Q3SCtxW] at this; omega
      hcat := hinJ.2.1, htop := htop, hum := hum
      hws := by simpa [h2Q3MScr] using hws }
  have hn5 : c.n = U.n := rfl
  have hhdr := m5_ctx_hdr Ac ρ mem u catJ catL (Ac.rateK ρ) (Ac.tK ρ) (Ac.tR ρ) hseg
  have hdense : ∀ k < h2Q3SCtxW U.L, ((u+k : ℕ) : ℤ) ∈ live := fun k hk => by
    have := hin.2.2 (k : ℤ) (by positivity) (by exact_mod_cast hk)
    simpa using this
  have sem : M5Sem c U Ac ρ S mem live :=
    { hn := rfl, hL := rfl, hj := rfl, hcat := rfl, hbnd := hbnd
      lvl := fun p t ht => m5_lvl Ac mem live catJ top hsegJ hinJ p t ht
      rho := fun dd => ⟨m5_ctx_rho Ac ρ mem u catJ catL (Ac.rateK ρ) (Ac.tK ρ) (Ac.tR ρ) hseg dd,
        by have := hdense (11+dd.val) (by simp [h2Q3SCtxW]; have := dd.2; omega)
           rwa [← add_assoc] at this⟩
      ktv := hkt
      ktl := fun z hz => by
        have := hIn.2.2 (z : ℤ) (by positivity) (by exact_mod_cast hz)
        simpa using this }
  have hv : ∀ k < 6, mem (c.u+k) = (([c.n, c.h, c.L, c.j, c.catJ, c.cat].getD k 0 : ℕ) : ℤ) ∧
      ((c.u+k : ℕ) : ℤ) ∈ live := fun k hk => by
    refine ⟨?_, hdense k (by simp [h2Q3SCtxW]; omega)⟩
    obtain ⟨e0, e1, e2, e3, e4, e5⟩ := hhdr
    interval_cases k <;> simp only [List.getD_cons_zero, List.getD_cons_succ, List.getD_nil] <;>
      first | exact e0 | exact e1 | exact e2 | exact e3 | exact e4 | exact e5
  have hnB' : U.n*(U.L+3)+200 ≤ lim.word.toNat := hunit.2.trans hu1
  have hsB : ∑ dd, ρ dd + c.n ≤ lim.word.toNat := by
    have h1 : ∑ dd, ρ dd ≤ ∑ dd : Fin (U.L+1), U.n := Finset.sum_le_sum fun dd _ => (hbnd dd).1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    have h2 : (U.L+1)*U.n ≤ U.n*(U.L+3) := by nlinarith [Nat.zero_le U.n]
    show _ + U.n ≤ _
    nlinarith [hnB', h1, h2]
  have hhB : c.h + c.n ≤ lim.word.toNat := by
    have := U.hh
    have h2 : U.n ≤ U.n*(U.L+3) := Nat.le_mul_of_pos_right _ (by omega)
    show U.h + U.n ≤ _
    nlinarith [hnB', this, h2]
  have hd : d < lim.depth := by omega
  have key := m5_main c ρ mem live hBw hI hd sem rfl rfl hsB hhB hv
  refine IMeets.of_body hP ?_
  let ρ0 : ℕ → ℕ := fun x => if x = 0 then u else if x = 1 then kt else if x = 2 then um
    else if x = 3 then ws else 0
  have hσ : (⟨ρ0, mem, live⟩ : SlSt).σ = ⟨frame [(u : ℤ),(kt : ℤ),(um : ℤ),(ws : ℤ)], mem⟩ := by
    simp only [SlSt.σ, State.mk.injEq, and_true]
    funext x
    rcases x with _ | _ | _ | _ | x <;> simp [ρ0, frame]
  have hk := key ⟨ρ0, mem, live⟩ live subset_rfl
    ⟨by simp [ρ0]; rfl, by simp [ρ0]; rfl, by simp [ρ0]; rfl, by simp [ρ0]; rfl, rfl, rfl, by simp [ρ0]⟩
  rw [hσ] at hk
  have hrow : m5row (allWords U.n) (m5pred ρ) (5^c.n) = (h2Q3MProf U ρ).length := by
    have := m5row_full (allWords U.n) (m5pred ρ)
    rw [h2q3m5_len_allWords] at this
    rw [this, m5_prof]
  refine hk.mono (m5_cost_le U.n U.L Ac.j _ _ Ac.hj) ?_
  rintro σ' r' ⟨s', ⟨hst, h10, h20, hcl⟩, rfl, hr'⟩
  obtain ⟨hreg, htab, hag, hl⟩ := hst
  have hcl' : ∀ i p (hi : i < (h2Q3MProf U ρ).length) (hp : p < (U.catalog Ac.j).length),
      s'.μ (um+i*(U.catalog Ac.j).length+p) =
        h2Q3MMap U Ac ρ S ((h2Q3MProf U ρ).get ⟨i, hi⟩) ⟨p, hp⟩ ∧
      ((um+i*(U.catalog Ac.j).length+p : ℕ) : ℤ) ∈ s'.r := fun i p hi hp =>
    hcl i p hi hp (by rw [hrow]; exact hi)
  refine ⟨fun y hy => ?_, fun z hz => hr' (hl hz), ⟨Nat.zero_le _, le_rfl, ?_⟩, ?_⟩
  · obtain ⟨h1, h2⟩ := hy
    exact hag y h1 (by simpa [h2Q3MScr] using h2)
  · intro i hi0 hi
    have hcatpos : 0 < (U.catalog Ac.j).length := by
      by_contra hc
      have : (U.catalog Ac.j).length = 0 := by omega
      rw [this, Nat.mul_zero] at hi
      omega
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hi0
    have hk : k < (h2Q3MProf U ρ).length * (U.catalog Ac.j).length := by exact_mod_cast hi
    have hrk : k / (U.catalog Ac.j).length < (h2Q3MProf U ρ).length :=
      (Nat.div_lt_iff_lt_mul hcatpos).mpr hk
    have hpk : k % (U.catalog Ac.j).length < (U.catalog Ac.j).length := Nat.mod_lt _ hcatpos
    have := (hcl' _ _ hrk hpk).2
    have e : um + k / (U.catalog Ac.j).length * (U.catalog Ac.j).length +
        k % (U.catalog Ac.j).length = um + k := by
      have := Nat.div_add_mod k (U.catalog Ac.j).length
      rw [Nat.mul_comm] at this; omega
    rw [e] at this
    exact hr' (by simpa using this)
  · intro i p
    exact (hcl' i.val p.val i.2 p.2).1


/-- The procedure with its three leaves; the constant is `3300`. -/
def h2q3m5Part : H2Q3MPart 1 (fun A _ => A.umap) (fun _ _ => True) (H2Q3MUmapSpec 3300) where
  lib A := [m5Main A.umap, h2q3m5PwBody, h2q3m5DecBody, h2q3m5DotBody]
  len := 4
  hlen _ := rfl
  ent := ![0]
  spec := by
    intro A P base hown hinst _
    have hA : A.umap = base := by simpa using hown 0
    have hI : M5Inst P A.umap :=
      { pw := by rw [hA]; simpa using hinst 1 (by simp)
        dec := by rw [hA]; simpa using hinst 2 (by simp)
        dot := by rw [hA]; simpa using hinst 3 (by simp) }
    have hP : P[A.umap]? = some (m5Main A.umap) := by
      rw [hA]; simpa [hA] using hinst 0 (by simp)
    intro lim d U Ac ρ S mem live u top kt um ws hlim hctx hbnd hkt hIn htop hum hws
    exact h2q3m5_meets hI hP lim d U Ac ρ S mem live u top kt um ws hlim hctx hbnd hkt hIn htop
      hum hws

/-- (M5, M) -/
theorem h2Q3M_m5_umap_done : type_of% @h2Q3M_m5_umap := ⟨3300, ⟨h2q3m5Part⟩⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2Q3M_m5_umap_done

end

/-! ### merged from `FrontierH2_Q3_MargM4Sem` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `keyTab` (M4): the static facts of the input memory
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {B : ℕ} (c : M4C lim B) {U : UnitSpec} {Ac : UnitAct U}
  (ρ : Fin (U.L+1) → ℕ) {S : Ac.Sample} (mem0 : ℕ → ℤ) (live0 : Set ℤ)

theorem m4_dense {live : Set ℤ} {top a l : ℕ} (h : H2Q3SIn live 0 top a l) {k : ℕ} (hk : k < l) :
    ((a+k : ℕ) : ℤ) ∈ live := by
  have := h.2.2 (k : ℤ) (by positivity) (by exact_mod_cast hk)
  simpa using this

theorem m4_sem (hn : c.n = U.n) (hL : c.L = U.L) (hj : c.j = Ac.j)
    (hcat : c.cat = (U.catalog Ac.j).length) (catJ : ℕ) (hcJ : c.catJ = catJ)
    (hsegJ : Seg mem0 catJ ((U.catalog Ac.j).flatMap (h2Q3HistWords U.L)))
    (hinJ : H2Q3SIn live0 0 c.top catJ ((U.L+2)*(U.catalog Ac.j).length))
    (hsmp : H2Q3MSmpAt U Ac S mem0 live0 c.sb c.top) (hsum : ∑ d, Ac.w d ≤ B) :
    M4Sem c mem0 live0 (∑ d, Ac.w d) (m4Em U Ac) (m4Ls U Ac S)
      (fun q => if h : q < (U.catalog Ac.j).length then Classical.choose (hsmp.2 ⟨q, h⟩) else 0)
      (m4Mf U Ac) := by
  obtain ⟨hsb1, hsb2⟩ := hsmp
  have hq' : ∀ q, q < c.cat → q < (U.catalog Ac.j).length := fun q hq => by omega
  have spec := fun q (hq : q < c.cat) => Classical.choose_spec (hsb2 ⟨q, hq' q hq⟩)
  have hLs : ∀ q (hq : q < c.cat), m4Ls U Ac S q = (S ⟨q, hq' q hq⟩).map h2Q3WordCode := fun q hq => by
    simp [m4Ls, hq' q hq]
  have hpt : ∀ q (hq : q < c.cat), (if h : q < (U.catalog Ac.j).length then Classical.choose (hsb2 ⟨q, h⟩) else 0)
      = Classical.choose (hsb2 ⟨q, hq' q hq⟩) := fun q hq => by simp [hq' q hq]
  refine ⟨fun q hq => ?_, fun q hq j hj' => ?_, fun q hq => ?_, fun q hq x hx => ?_, fun q hq => ?_,
    fun q hq => ?_, fun q k => rfl, ?_⟩
  · obtain ⟨s1, s2, s3⟩ := spec q hq
    rw [hpt q hq]
    have d1 := s1 0 (by simp)
    have d2 := s1 1 (by simp)
    simp only [Nat.add_zero] at d1
    refine ⟨by simpa using d1, ?_, by rw [hLs q hq, List.length_map]; simpa using d2, ?_⟩
    · exact m4_dense hsb1 (k := 2*q) (by omega)
    · have := m4_dense hsb1 (k := 2*q+1) (by omega)
      simpa [add_assoc] using this
  · obtain ⟨s1, s2, s3⟩ := spec q hq
    rw [hpt q hq]
    have hl : j < (S ⟨q, hq' q hq⟩).length := by rw [hLs q hq, List.length_map] at hj'; exact hj'
    refine ⟨?_, m4_dense s3 hl⟩
    have := s2 j (by simpa using hl)
    rw [this, hLs q hq]
    simp [List.getElem?_eq_getElem hl]
  · obtain ⟨s1, s2, s3⟩ := spec q hq
    rw [hpt q hq, hLs q hq, List.length_map]
    have := s3.2.1
    have := c.htop
    omega
  · rw [hLs q hq] at hx
    obtain ⟨ω, -, rfl⟩ := List.mem_map.mp hx
    rw [hn]; exact h2q3m5_code_lt ω
  · have := m5_lvl Ac mem0 live0 catJ c.top hsegJ hinJ ⟨q, hq' q hq⟩ Ac.j le_rfl
    rw [Nat.sub_self, Nat.add_zero] at this
    rw [hcJ, hL]
    refine ⟨?_, by simpa using this.2⟩
    simp only [m4Mf, dif_pos (hq' q hq)]
    simpa [histLevel, UnitAct.erased, hcJ, hL] using this.1
  · have := m5mask_lt (Ac.erased ⟨q, hq' q hq⟩)
    simp only [m4Mf, dif_pos (hq' q hq)]
    rw [hn]; exact this
  · exact hsum

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM4Meets` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `keyTab` (M4): cost arithmetic, surjectivity of the codes, the context sums
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

theorem m4_cost_le (n L cat : ℕ) (ls : ℕ → ℕ) :
    (160*n+900) + (40 + (((L+1)*50+10) + ((cat*5^n*40+30) +
      (((∑ j ∈ Finset.range cat, (300*n+200+(ls j*m4Cs n+20)+10))+10) +
      ((cat*(5^n*(360*n+420)+40)+20) + 20))))) ≤
    5000*((n+1)*(L+2)*((cat+1)*5^n + (∑ j ∈ Finset.range cat, ls j)*2^n)) := by
  have hs : ∑ j ∈ Finset.range cat, (300*n+200+(ls j*m4Cs n+20)+10) =
      cat*(300*n+230) + (∑ j ∈ Finset.range cat, ls j)*m4Cs n := by
    rw [Finset.sum_mul]
    have : ∀ j ∈ Finset.range cat, (300*n+200+(ls j*m4Cs n+20)+10) = (300*n+230) + ls j*m4Cs n :=
      fun j _ => by ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib]
    simp [mul_comm]
  have hX : 1 ≤ 5^n := Nat.one_le_pow _ _ (by norm_num)
  have hY : 1 ≤ 2^n := Nat.one_le_pow _ _ (by norm_num)
  have hCs : m4Cs n ≤ 2^n * (1000*(n+1)) := by
    unfold m4Cs
    nlinarith [Nat.mul_le_mul_right (500*n+450) hY, Nat.zero_le n]
  rw [hs]
  set X := 5^n
  set Y := 2^n
  set SS := ∑ j ∈ Finset.range cat, ls j
  have hM : 2 ≤ L+2 := by omega
  have ha : SS * m4Cs n ≤ 1000*((n+1)*(L+2)*SS*Y) := by
    calc SS * m4Cs n ≤ SS * (Y * (1000*(n+1))) := Nat.mul_le_mul_left _ hCs
      _ = 1000*((n+1)*1*SS*Y) := by ring
      _ ≤ 1000*((n+1)*(L+2)*SS*Y) := by
        have : (n+1)*1*SS*Y ≤ (n+1)*(L+2)*SS*Y := by
          apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_left; omega
        omega
  have hb : (160*n+900) + (40 + (((L+1)*50+10) + 30 + 10 + 20 + 20)) ≤ 1500*((n+1)*(L+2)*X) := by
    have h3 : (n+1)*(L+2) ≤ (n+1)*(L+2)*X := Nat.le_mul_of_pos_right _ (by omega)
    nlinarith [Nat.zero_le n, Nat.zero_le L, Nat.mul_le_mul_left (n+1) hM]
  have hc : cat*X*40 + cat*(300*n+230) + cat*(X*(360*n+420)+40) ≤ 1500*((n+1)*(L+2)*(cat*X)) := by
    have h3 : cat*(300*n+230) ≤ cat*X*(300*n+230) := by
      calc cat*(300*n+230) ≤ cat*(X*(300*n+230)) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
        _ = cat*X*(300*n+230) := by ring
    have h4 : cat*40 ≤ cat*X*40 := by nlinarith [Nat.zero_le cat]
    have h5 : cat*X*(300*n+230) + cat*X*(360*n+420) + cat*X*40 + cat*X*40 ≤ 1500*((n+1)*1*(cat*X)) := by
      nlinarith [Nat.zero_le (cat*X), Nat.zero_le n, Nat.zero_le (cat*X*n)]
    have h6 : 1500*((n+1)*1*(cat*X)) ≤ 1500*((n+1)*(L+2)*(cat*X)) := by
      have : (n+1)*1*(cat*X) ≤ (n+1)*(L+2)*(cat*X) := by
        apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_left; omega
      omega
    nlinarith
  nlinarith [Nat.zero_le (cat*X)]

theorem m4_surj (n : ℕ) (hinj : ∀ r r', r < 5^n → r' < 5^n → m4Cd n r = m4Cd n r' → r = r') :
    ∀ cc < 5^n, ∃ r < 5^n, m4Cd n r = cc := by
  intro cc hcc
  have := Finset.surj_on_of_inj_on_of_card_le (s := Finset.range (5^n)) (t := Finset.range (5^n))
    (fun r _ => m4Cd n r) (fun r hr => Finset.mem_range.mpr (m4Cd_lt _ _))
    (fun a b ha hb h => hinj a b (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) h) le_rfl cc
    (Finset.mem_range.mpr hcc)
  obtain ⟨r, hr, e⟩ := this
  exact ⟨r, Finset.mem_range.mp hr, e.symm⟩

theorem m4_ls_sum (U : UnitSpec) (Ac : UnitAct U) (S : Ac.Sample) :
    ∑ j ∈ Finset.range (U.catalog Ac.j).length, (m4Ls U Ac S j).length = ∑ p : Ac.Pre, (S p).length := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => (m4Ls U Ac S j).length)]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [m4Ls, p.2]

theorem m4_ctx_w {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (mem : ℕ → ℤ)
    (u catJ catL K tK tR : ℕ) (hseg : Seg mem u (h2Q3SCtxWords U A ρ catJ catL K tK tR))
    (d : Fin (U.L+1)) : mem (u+12+U.L+d.val) = (A.w d : ℤ) := by
  have hl : 12+U.L+d.val < (h2Q3SCtxWords U A ρ catJ catL K tK tR).length := by
    simp [h2Q3SCtxWords]; omega
  have h1 := hseg (12+U.L+d.val) hl
  have hq : (h2Q3SCtxWords U A ρ catJ catL K tK tR)[12+U.L+d.val]? = some (A.w d : ℤ) := by
    have hh : (h2Q3SCtxWords U A ρ catJ catL K tK tR) =
        [(U.n : ℤ),(U.h : ℤ),(U.L : ℤ),(A.j : ℤ),(catJ : ℤ),((U.catalog A.j).length : ℤ),(catL : ℤ),
          ((U.catalog U.L).length : ℤ),(K : ℤ),(tK : ℤ),(tR : ℤ)] ++
        (List.ofFn (fun d : Fin (U.L+1) => (ρ d : ℤ)) ++ (List.ofFn (fun d : Fin (U.L+1) => (A.w d : ℤ)) ++
          List.ofFn (fun d : Fin (U.L+1) => (U.sizes d.val : ℤ)))) := by
      simp [h2Q3SCtxWords, List.append_assoc]
    rw [hh, List.getElem?_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [List.length_cons, List.length_nil,
      show 12 + U.L + d.val - (0+1+1+1+1+1+1+1+1+1+1+1) = U.L+1+d.val by omega]
    rw [List.getElem?_append_right (by rw [List.length_ofFn]; omega), List.length_ofFn,
      show U.L+1+d.val-(U.L+1) = d.val by omega]
    rw [List.getElem?_append_left (by rw [List.length_ofFn]; exact d.2), List.getElem?_ofFn]
    simp [d.2]
  rw [List.getElem?_eq_getElem hl] at hq
  rw [show u+12+U.L+d.val = u+(12+U.L+d.val) by ring, h1]
  exact Option.some.inj hq

theorem m4_cd_code (n r : ℕ) (hl : r < (allWords n).length) :
    m4Cd n r = h2Q3WordCode ((allWords n)[r]'hl) := by
  rw [h2q3m5_rank_code n r (by rw [h2q3m5_len_allWords] at hl; exact hl) hl]
  unfold m4Cd h2q3m5Acc h2q3m5Dg
  rfl

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM4Meets2` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `keyTab` (M4): the procedure meets its specification
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

set_option maxHeartbeats 8000000 in
theorem h2q3m4_meets {P : Program} {a : ℕ} (hI : M5Inst P a) (hP : P[a]? = some (m4Main a))
    (lim : Limits) (d : ℕ) (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : Ac.Sample)
    (mem : ℕ → ℤ) (live : Set ℤ) (u top sb kt ws : ℕ) (hlim : H2Q3SUnitLim U lim d 2)
    (hctx : H2Q3SCtxAt U Ac ρ mem live u top) (hbnd : H2Q3SBnd U Ac ρ)
    (hsmp : H2Q3MSmpAt U Ac S mem live sb top) (htop : top ≤ kt)
    (hkt : kt+(U.catalog Ac.j).length*5^U.n ≤ ws) (hws : ws+h2Q3MScr U.n U.L ≤ lim.space) :
    IMeets lim P a d [(u : ℤ),(sb : ℤ),(kt : ℤ),(ws : ℤ)] mem live
      (5000*((U.n+1)*(U.L+2)*(((U.catalog Ac.j).length+1)*5^U.n+(∑ p : Ac.Pre, (S p).length)*2^U.n)))
      (fun ret μ' r' => ret = ((h2Q3MSlots U Ac ρ S).length : ℤ) ∧
        SameOn (fun y => (y < kt ∨ kt+(U.catalog Ac.j).length*5^U.n ≤ y) ∧
          (y < ws ∨ ws+h2Q3MScr U.n U.L ≤ y)) mem μ' ∧ live ⊆ r' ∧
        H2Q3SIn r' 0 (kt+(U.catalog Ac.j).length*5^U.n) kt ((U.catalog Ac.j).length*5^U.n) ∧
        H2Q3MKeyTab U Ac ρ S μ' kt) := by
  obtain ⟨hS, hdep, hword⟩ := hlim
  obtain ⟨catJ, catL, hseg, hin, hsegJ, hinJ, -, -, -, -⟩ := hctx
  have hwpos : (0 : ℤ) ≤ lim.word := le_trans (by norm_num) hS.const_le
  have hBw : ((lim.word.toNat : ℕ) : ℤ) ≤ lim.word := by rw [Int.toNat_of_nonneg hwpos]
  have hunit := m5_unitWord_ge U.n U.L
  have hu1 : h2Q3SUnitWord U.n U.L ≤ lim.word.toNat := by
    have := Int.toNat_le_toNat hword; simpa using this
  have hBs : lim.space ≤ lim.word.toNat := by
    have := hS.space_le
    have h2 : ((lim.space : ℕ) : ℤ) ≤ ((lim.word.toNat : ℕ) : ℤ) := by rw [Int.toNat_of_nonneg hwpos]; exact this
    exact_mod_cast h2
  let c : M4C lim lim.word.toNat :=
    { u := u, sb := sb, kt := kt, ws := ws, n := U.n, h := U.h, L := U.L, j := Ac.j, catJ := catJ
      cat := (U.catalog Ac.j).length, top := top
      hS := hS, hBw := hBw, hBs := hBs, h5B := hunit.1.trans hu1, hnB := hunit.2.trans hu1
      hj := Ac.hj, hsb := hsmp.1.2.1, hctx := by have := hin.2.1; simp only [h2Q3SCtxW] at this; omega
      hcat := hinJ.2.1, htop := htop, hum := hkt
      hws := by simpa [h2Q3MScr] using hws }
  have hhdr := m5_ctx_hdr Ac ρ mem u catJ catL (Ac.rateK ρ) (Ac.tK ρ) (Ac.tR ρ) hseg
  have hdense : ∀ k < h2Q3SCtxW U.L, ((u+k : ℕ) : ℤ) ∈ live := fun k hk => by
    have := hin.2.2 (k : ℤ) (by positivity) (by exact_mod_cast hk)
    simpa using this
  have hv : ∀ k < 6, mem (c.u+k) = (([c.n, c.h, c.L, c.j, c.catJ, c.cat].getD k 0 : ℕ) : ℤ) ∧
      ((c.u+k : ℕ) : ℤ) ∈ live := fun k hk => by
    refine ⟨?_, hdense k (by simp [h2Q3SCtxW]; omega)⟩
    obtain ⟨e0, e1, e2, e3, e4, e5⟩ := hhdr
    interval_cases k <;> simp only [List.getD_cons_zero, List.getD_cons_succ, List.getD_nil] <;>
      first | exact e0 | exact e1 | exact e2 | exact e3 | exact e4 | exact e5
  have hnB' : U.n*(U.L+3)+200 ≤ lim.word.toNat := hunit.2.trans hu1
  have hsB : ∑ dd, Ac.w dd + U.n ≤ lim.word.toNat := by
    have h1 : ∑ dd, Ac.w dd ≤ ∑ dd : Fin (U.L+1), U.n := Finset.sum_le_sum fun dd _ => (hbnd dd).2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    have h2 : (U.L+1)*U.n ≤ U.n*(U.L+3) := by nlinarith [Nat.zero_le U.n]
    nlinarith [hnB', h1, h2]
  let wv : ℕ → ℕ := fun t => if h : t < U.L+1 then Ac.w ⟨t, h⟩ else 0
  have hw : ∀ t ≤ c.L, mem (c.u+12+c.L+t) = (wv t : ℤ) ∧ ((c.u+12+c.L+t : ℕ) : ℤ) ∈ live := fun t ht => by
    have ht' : t < U.L+1 := by show t < U.L+1; have : t ≤ U.L := ht; omega
    refine ⟨?_, ?_⟩
    · have := m4_ctx_w Ac ρ mem u catJ catL (Ac.rateK ρ) (Ac.tK ρ) (Ac.tR ρ) hseg ⟨t, ht'⟩
      simp only [wv, dif_pos ht']; exact this
    · have := hdense (12+U.L+t) (by simp [h2Q3SCtxW]; omega)
      rw [← add_assoc, ← add_assoc] at this; exact this
  have hWd : ∑ t ∈ Finset.range (c.L+1), wv t = ∑ dd, Ac.w dd := by
    show ∑ t ∈ Finset.range (U.L+1), wv t = _
    rw [← Fin.sum_univ_eq_sum_range wv (U.L+1)]
    exact Finset.sum_congr rfl fun dd _ => by simp only [wv, dif_pos dd.2]
  have sem := m4_sem c mem live rfl rfl rfl rfl catJ rfl hsegJ hinJ hsmp (le_trans (Nat.le_add_right _ _) hsB)
  have hrk := m4_rkH U Ac ρ S c hbnd rfl rfl
  have hd' : d < lim.depth := by omega
  have key := m4_main c mem live hBw hI hd' (∑ dd, Ac.w dd) (m4Em U Ac) (m4Ls U Ac S) _ (m4Mf U Ac) wv sem hw
    (by simpa [hWd] using hsB) hWd hv _ _ hrk
  refine IMeets.of_body hP ?_
  let ρ0 : ℕ → ℕ := fun x => if x = 0 then u else if x = 1 then sb else if x = 2 then kt
    else if x = 3 then ws else 0
  have hσ : (⟨ρ0, mem, live⟩ : SlSt).σ = ⟨frame [(u : ℤ),(sb : ℤ),(kt : ℤ),(ws : ℤ)], mem⟩ := by
    simp only [SlSt.σ, State.mk.injEq, and_true]
    funext x
    rcases x with _ | _ | _ | _ | x <;> simp [ρ0, frame]
  have hk := key ⟨ρ0, mem, live⟩ live subset_rfl
    ⟨by simp [ρ0]; rfl, by simp [ρ0]; rfl, by simp [ρ0]; rfl, by simp [ρ0]; rfl, rfl, rfl⟩
  rw [hσ] at hk
  refine hk.mono ?_ ?_
  · refine le_trans ?_ (m4_cost_le U.n U.L (U.catalog Ac.j).length (fun j => (m4Ls U Ac S j).length) |>.trans ?_)
    · exact le_rfl
    · rw [m4_ls_sum]
  rintro σ' r' ⟨s', ⟨hρ0, hag, hlive, hcells⟩, rfl, hr'⟩
  refine ⟨?_, fun y hy => ?_, fun z hz => hr' (hlive hz), ⟨Nat.zero_le _, le_rfl, ?_⟩, ?_⟩
  · show (s'.ρ 0 : ℤ) = _
    rw [hρ0, m4_slots_len]
  · obtain ⟨h1, h2⟩ := hy
    exact hag y h1 (by simpa [h2Q3MScr] using h2)
  · intro i hi0 hi
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hi0
    have hk : k < (U.catalog Ac.j).length*5^U.n := by exact_mod_cast hi
    have h5 : 0 < 5^U.n := by positivity
    have hq : k / 5^U.n < (U.catalog Ac.j).length := (Nat.div_lt_iff_lt_mul h5).mpr hk
    obtain ⟨r, hr, he⟩ := m4_surj U.n hrk.inj (k % 5^U.n) (Nat.mod_lt _ h5)
    have h2 := (hcells (k/5^U.n) hq r hr).2
    have e : c.kt + k/5^U.n*5^U.n + m4Cd U.n r = kt + k := by
      have := Nat.div_add_mod k (5^U.n); rw [he]; show kt + _ + _ = _; nlinarith
    have h3 : ((kt + k : ℕ) : ℤ) ∈ s'.r := by rw [← e]; exact h2
    have h4 := hr' h3
    simpa using h4
  · intro p γ
    obtain ⟨r, hr, e⟩ := List.mem_iff_getElem.mp (mem_allWords γ)
    have hr5 : r < 5^U.n := by rw [h2q3m5_len_allWords] at hr; exact hr
    have hcd := m4_cd_code U.n r hr
    have hc := (hcells p.val p.2 r hr5).1
    rw [if_pos (Or.inl p.2)] at hc
    subst e
    show s'.μ _ = _
    rw [← hcd]
    have hcc : c.kt+p.val*5^U.n+m4Cd U.n r = kt+p.val*5^U.n+m4Cd U.n r := rfl
    rw [hcc] at hc
    rw [hc]
    unfold m4fv
    by_cases ht : m4mk c.n (∑ dd, Ac.w dd) (m4Em U Ac) (m4Ls U Ac S) c.cat 0 0 p.val (m4Cd c.n r)
    · have hpp := (m4_tb_rank U Ac ρ S c hbnd rfl rfl p.val r hr5 hr).mp ht
      rw [if_pos ht, if_pos (by rw [hcd]; exact (m4_mem_pp U Ac ρ S p _).mpr hpp), hcd,
        m4_slots_idx U Ac ρ S p.val r p.2 hr hpp]
    · have hpp : ¬ m4pp U Ac ρ S p.val (allWords U.n)[r] = true := fun h =>
        ht ((m4_tb_rank U Ac ρ S c hbnd rfl rfl p.val r hr5 hr).mpr h)
      rw [if_neg ht, if_neg (fun h => hpp ((m4_mem_pp U Ac ρ S p _).mp (by rw [← hcd]; exact h)))]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM4Done` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `keyTab` (M4): the procedure and its `_done`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

/-- The procedure with its three leaves; the constant is `5000`. -/
def h2q3m4Part : H2Q3MPart 1 (fun A _ => A.keyTab) (fun _ _ => True) (H2Q3MKeyTabSpec 5000) where
  lib A := [m4Main A.keyTab, h2q3m5PwBody, h2q3m5DecBody, h2q3m5DotBody]
  len := 4
  hlen _ := rfl
  ent := ![0]
  spec := by
    intro A P base hown hinst _
    have hA : A.keyTab = base := by simpa using hown 0
    have hI : M5Inst P A.keyTab :=
      { pw := by rw [hA]; simpa using hinst 1 (by simp)
        dec := by rw [hA]; simpa using hinst 2 (by simp)
        dot := by rw [hA]; simpa using hinst 3 (by simp) }
    have hP : P[A.keyTab]? = some (m4Main A.keyTab) := by
      rw [hA]; simpa [hA] using hinst 0 (by simp)
    intro lim d U Ac ρ S mem live u top sb kt ws hlim hctx hbnd hsmp htop hkt hws
    exact h2q3m4_meets hI hP lim d U Ac ρ S mem live u top sb kt ws hlim hctx hbnd hsmp htop
      hkt hws

/-- (M4, L) -/
theorem h2Q3M_m4_keyTab_done : type_of% @h2Q3M_m4_keyTab := ⟨5000, ⟨h2q3m4Part⟩⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2Q3M_m4_keyTab_done

end

/-! ### merged from `FrontierH2_Q3_OwnersMRouteCount` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 owners, `h2Q3N_routeCount`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section Cnt

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)

theorem h2q3nmr_rc_count (z : Fin (h2QReqs x hp)) (ie : List (List ℤ)) (hnd : ie.Nodup)
    (hie : ∀ e, e ∈ ie ↔ h2Q3NRte o z e)
    (B : Fin o.F → ℕ)
    (hB : ∀ c f p, (o.smp (o.tau z) c f p).length ≤ B f) :
    ie.length ≤ Fintype.card ((o.G.fam (o.tau z)).Cls) * ∏ f, B f := by
  classical
  let A : (o.G.fam (o.tau z)).Cls → ∀ f : Fin o.F, Finset (Word ((o.G.fam (o.tau z)).U f).n) := fun c f =>
    match (o.act (o.tau z) c f).prefixIdx (o.G.qword (o.tau z) (o.D.query z) f) with
    | none => ∅
    | some p => (o.smp (o.tau z) c f p).toFinset
  let Dsc : (Σ c : (o.G.fam (o.tau z)).Cls, ∀ f : Fin o.F, Word ((o.G.fam (o.tau z)).U f).n) → List ℤ :=
    fun cw => h2Q3NDescW o.F (o.D.request z) (o.tau z).val (h2Q3ClsCode _ cw.1)
      (fun f => match (o.act (o.tau z) cw.1 f).prefixIdx (o.G.qword (o.tau z) (o.D.query z) f) with
        | none => -1
        | some p => ((p.val : ℕ) : ℤ))
      (fun f => (h2Q3WordCode (cw.2 f) : ℤ))
  let S : Finset (Σ c : (o.G.fam (o.tau z)).Cls, ∀ f : Fin o.F, Word ((o.G.fam (o.tau z)).U f).n) :=
    (Finset.univ : Finset ((o.G.fam (o.tau z)).Cls)).sigma fun c => Fintype.piFinset (A c)
  have hsub : ie.toFinset ⊆ S.image Dsc := by
    intro e he
    rw [List.mem_toFinset, hie] at he
    obtain ⟨c, hv, p, ω, rfl, hf⟩ := he
    rw [Finset.mem_image]
    refine ⟨⟨c, ω⟩, ?_, ?_⟩
    · simp only [S, Finset.mem_sigma, Finset.mem_univ, true_and, Fintype.mem_piFinset]
      intro f
      simp only [A, (hf f).1]
      exact List.mem_toFinset.2 (hf f).2.1
    · simp only [Dsc]
      congr 1
      funext f
      simp only [(hf f).1]
  have h1 : ie.length = ie.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
  have h2 : S.card ≤ Fintype.card ((o.G.fam (o.tau z)).Cls) * ∏ f, B f := by
    simp only [S, Finset.card_sigma, Fintype.card_piFinset]
    calc ∑ c : (o.G.fam (o.tau z)).Cls, ∏ f, (A c f).card ≤ ∑ c : (o.G.fam (o.tau z)).Cls, ∏ f, B f := by
          refine Finset.sum_le_sum fun c _ => Finset.prod_le_prod' fun f _ => ?_
          simp only [A]
          split
          · simp
          · exact (List.toFinset_card_le _).trans (hB _ _ _)
      _ = _ := by simp
  calc ie.length = ie.toFinset.card := h1
    _ ≤ (S.image Dsc).card := Finset.card_le_card hsub
    _ ≤ S.card := Finset.card_image_le
    _ ≤ _ := h2

end Cnt

theorem h2q3nmr_rc_sites (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) :
    h2QSites x hp ≤ 21*mid x hp+2 := by
  have hm : mid x hp ≤ ⌈(10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ)⌉₊ := by
    have : ((mid x hp : ℕ) : ℝ) ≤ (10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ) := by
      nlinarith [(Nat.cast_nonneg (mid x hp) : (0 : ℝ) ≤ mid x hp)]
    exact_mod_cast this.trans (Nat.le_ceil _)
  have hc := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ))
  have e : h2QSites x hp = 2*⌈(10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ)⌉₊ := by
    unfold h2QSites outer
    omega
  rw [e]
  have h0 : (0 : ℝ) ≤ mid x hp := by positivity
  have : ((2*⌈(10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ)⌉₊ : ℕ) : ℝ) ≤ ((21*mid x hp+2 : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast this

theorem h2q3nmr_rc_mid (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hsp : (x.s*x.p)^4 ≤ x.n) :
    (1 ≤ mid x hp → 2^(8*(mid x hp-1)) ≤ x.n) ∧ (mid x hp = 1 → 16 ≤ x.n) := by
  have e : mid x hp = Nat.clog 4 (x.s*x.p) := rfl
  constructor
  · intro h1
    rw [e] at h1 ⊢
    have h2 : 1 < x.s*x.p := by
      by_contra hc
      have : Nat.clog 4 (x.s*x.p) = 0 := Nat.clog_of_right_le_one (by omega) _
      omega
    have h3 := Nat.pow_pred_clog_lt_self (b := 4) (by norm_num) h2
    have h4 : (4^(Nat.clog 4 (x.s*x.p)-1))^4 ≤ (x.s*x.p)^4 := Nat.pow_le_pow_left h3.le _
    calc 2^(8*(Nat.clog 4 (x.s*x.p)-1)) = (4^(Nat.clog 4 (x.s*x.p)-1))^4 := by
          rw [← pow_mul, show (4:ℕ) = 2^2 by norm_num, ← pow_mul]; ring_nf
      _ ≤ _ := h4.trans hsp
  · intro h1
    rw [e] at h1
    have h2 : 1 < x.s*x.p := by
      by_contra hc
      have : Nat.clog 4 (x.s*x.p) = 0 := Nat.clog_of_right_le_one (by omega) _
      omega
    have : 2^4 ≤ (x.s*x.p)^4 := Nat.pow_le_pow_left h2 _
    omega

theorem h2Q3N_routeCount_done : type_of% @h2Q3N_routeCount := by
  intro C Q Nb M ε ps lim x _ hp hn source plan b hb mem live o ho ie hie
  classical
  obtain ⟨hF0, hcap, hT0, hsum, hL⟩ := h2q3nsm_base_facts o ho
  obtain ⟨-, -, -, hB, -, -, -, hSG, -⟩ := ho
  obtain ⟨-, hD, -, -⟩ := hB
  obtain ⟨-, hNat, -, -⟩ := hD
  obtain ⟨ra, fra, dsc, geo, e, -, -, -, -, hAt, -, -⟩ := hNat
  obtain ⟨ctx, -, -, -, hctx, -⟩ := hAt
  obtain ⟨-, hsp⟩ := h2Q3K_guard_done hctx
  obtain ⟨hmid1, hmid2⟩ := h2q3nmr_rc_mid x hp hsp
  have hS := h2q3nmr_rc_sites x hp
  have hR : h2QReqs x hp ≤ 89*x.n^4 := h2q3ctk_slab_le hp hn hsp
  have hper : ∀ z, (ie z).length ≤ (x.n+h2QSites x hp+1)*(2^o.F*25^(h2QSites x hp)) := by
    intro z
    have hnd := (hie z).1
    have hcnt := h2q3nmr_rc_count o z (ie z) hnd (hie z).2
      (fun f => 5^((o.G.fam (o.tau z)).U f).n+5^((o.G.fam (o.tau z)).U f).n*
        5^((o.G.fam (o.tau z)).U f).n) (fun c f p => hSG.2.1 _ c f p)
    refine hcnt.trans (Nat.mul_le_mul ?_ ?_)
    · have hc1 : Fintype.card ((o.G.fam (o.tau z)).Cls) =
          ((o.G.fam (o.tau z)).nmax+1)^(o.F*((o.G.fam (o.tau z)).L+1)) := by
        simp [Fintype.card_pi, ← pow_mul, mul_comm]
      rw [hc1]
      have hT : 0 < o.T := Nat.pos_of_ne_zero fun h => by
        have := (o.tau z).2; omega
      have h1 := (hcap.2 (o.tau z)).2
      exact le_trans (Nat.le_mul_of_pos_left _ hT) h1
    · calc ∏ f, (5^((o.G.fam (o.tau z)).U f).n+5^((o.G.fam (o.tau z)).U f).n*
            5^((o.G.fam (o.tau z)).U f).n) ≤ ∏ f : Fin o.F, (2*25^((o.G.fam (o.tau z)).U f).n) := by
            refine Finset.prod_le_prod' fun f _ => ?_
            have : 5^((o.G.fam (o.tau z)).U f).n ≤ 25^((o.G.fam (o.tau z)).U f).n :=
              Nat.pow_le_pow_left (by norm_num) _
            have e2 : 5^((o.G.fam (o.tau z)).U f).n*5^((o.G.fam (o.tau z)).U f).n =
                25^((o.G.fam (o.tau z)).U f).n := by rw [← mul_pow]; norm_num
            omega
        _ = 2^o.F*25^(h2QSites x hp) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              Finset.prod_pow_eq_pow_sum]
            have := hsum (o.tau z)
            rw [this]
  have htot : (∑ z, (ie z).length) ≤
      h2QReqs x hp*((x.n+h2QSites x hp+1)*(2^o.F*25^(h2QSites x hp))) := by
    calc (∑ z, (ie z).length) ≤ ∑ z : Fin (h2QReqs x hp),
          ((x.n+h2QSites x hp+1)*(2^o.F*25^(h2QSites x hp))) :=
          Finset.sum_le_sum fun z _ => hper z
      _ = _ := by simp
  refine htot.trans ?_
  have hpb : polyBound 64 32 [x.n] = 2^64*(x.n+1)^32 := by
    unfold polyBound; simp
  rw [hpb]
  exact h2q3nmr_rc_num x.n (mid x hp) (h2QSites x hp) o.F _ hn hS hcap.1 hR hmid1 hmid2

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargMathVolK` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-- The fitting raw keys of a unit group inject into the subsets of its sites. -/
theorem h2q3mv_keyfits_card (U : UnitSpec) (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (p : A.Pre)
    (ω : Word U.n) :
    Nat.card {κ : UnitAct.RawKey U // A.KeyFits ρ p ω κ} ≤ 2^U.n := by
  classical
  let Ψ : {κ : UnitAct.RawKey U // A.KeyFits ρ p ω κ} → Finset (Fin U.n) :=
    fun κ => Finset.univ.filter fun i => κ.1.1 i ≠ none
  have hinj : Function.Injective Ψ := by
    rintro ⟨κ, f1⟩ ⟨κ', f2⟩ h
    apply Subtype.ext
    apply Prod.ext
    · funext i
      have hi := Finset.ext_iff.mp h i
      simp only [Ψ, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases e : κ.1 i with _ | l
      · rcases e' : κ'.1 i with _ | l'
        · rfl
        · exact absurd (hi.mpr (by rw [e']; simp)) (by rw [e]; simp)
      · rcases e' : κ'.1 i with _ | l'
        · exact absurd (hi.mp (by rw [e]; simp)) (by rw [e']; simp)
        · have a1 := f1.2.1 i l e
          have a2 := f2.2.1 i l' e'
          rw [a1] at a2
          exact congrArg some (Option.some.inj a2)
    · funext d
      by_cases hd : d.val < A.j
      · exact Fin.ext ((f1.2.2.2.1 d hd).trans (f2.2.2.2.1 d hd).symm)
      · rw [f1.2.2.2.2 d (by omega), f2.2.2.2.2 d (by omega)]
  have := Nat.card_le_card_of_injective Ψ hinj
  simpa [Nat.card_eq_fintype_card, Fintype.card_finset] using this

/-- A unit system's key type has at most `2^n+1` keys. -/
theorem h2q3mv_unit_keys (U : UnitSpec) (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : A.Sample)
    (g : A.Grp S) : Nat.card ((A.unitSys ρ S).K g) ≤ 2^U.n+1 := by
  classical
  show Nat.card (Option {κ : UnitAct.RawKey U // A.FitsG ρ S g κ}) ≤ _
  rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card]
  rcases g with _ | ⟨p, ω⟩
  · have : IsEmpty {κ : UnitAct.RawKey U // A.FitsG ρ S none κ} := ⟨fun ⟨_, h⟩ => h⟩
    rw [Nat.card_of_isEmpty]
    simp
  · have := h2q3mv_keyfits_card U A ρ p ω.1
    exact Nat.add_le_add_right this 1

/-- Per class group: at most `∏ (2^{n_f}+1)` keys. -/
theorem h2q3mv_class_keys {F : ℕ} (fam : UnitFam F) (anchor : ℕ) (pol : fam.Policy)
    (smp : fam.Smp pol) (c : fam.Cls) (u : (fam.classSys anchor pol smp c).G) :
    Nat.card ((fam.classSys anchor pol smp c).K u) ≤ ∏ f, (2^(fam.U f).n+1) := by
  have key : ∀ (P : Prop) {_ : Decidable P} (S₁ S₂ : MixSys fam.UW fam.UW) (B : ℕ),
      (∀ g, Nat.card (S₁.K g) ≤ B) → (∀ g, Nat.card (S₂.K g) ≤ B) →
      ∀ g, Nat.card ((if P then S₁ else S₂).K g) ≤ B := by
    intro P _ S₁ S₂ B h₁ h₂
    by_cases h : P
    · rw [if_pos h]; exact h₁
    · rw [if_neg h]; exact h₂
  revert u
  unfold UnitFam.classSys
  refine key _ _ _ _ (fun u => ?_) (fun u => ?_)
  · show Nat.card (∀ f, ((fam.uact pol c f).unitSys (fam.clsρ c f) (smp c f)).K (u f)) ≤ _
    rw [Nat.card_pi]
    exact Finset.prod_le_prod' fun f _ => h2q3mv_unit_keys _ _ _ _ (u f)
  · have h1 : Nat.card ((MixSys.empty fam.UW fam.UW).K u) ≤ 1 := by
      show Nat.card Unit ≤ 1
      simp
    exact h1.trans (Finset.one_le_prod' fun f _ => by have := Nat.one_le_two_pow (n := (fam.U f).n); omega)

/-- Every group of the explicit owner has at most `2^(S+F)` keys. -/
theorem h2q3mv_owner_keys (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G)
    (smp : SmpAll C G sel) (hreq : ∀ z, D.request z < D.tags) (entC : ∀ τ, (G.fam τ).Cls → ℕ)
    (S : ℕ) (hsum : ∀ τ, ∑ f, ((G.fam τ).U f).n = S)
    (g : Fin (h2Q3Owner C G sel smp hreq entC).groups) :
    (h2Q3Owner C G sel smp hreq entC).keys g ≤ 2^(S+F) := by
  unfold H2MOwner.keys
  rw [← @Nat.card_eq_fintype_card _ ((h2Q3Owner C G sel smp hreq entC).finK g)]
  show Nat.card ((ownerSys C G sel smp hreq).K ((Fintype.equivFin (ownerSys C G sel smp hreq).G).symm g)) ≤ _
  generalize (Fintype.equivFin (ownerSys C G sel smp hreq).G).symm g = g'
  rcases g' with ⟨⟨τ, c, u⟩, t⟩
  have h1 := h2q3mv_class_keys (G.fam τ) D.anchor (selPolicy C (sel τ)) (smp τ) c u
  refine le_trans ?_ (h1.trans ?_)
  · exact le_rfl
  · calc ∏ f, (2^((G.fam τ).U f).n+1) ≤ ∏ f : Fin F, 2^(((G.fam τ).U f).n+1) :=
          Finset.prod_le_prod' fun f _ => by
            rw [pow_succ]; have := Nat.one_le_two_pow (n := ((G.fam τ).U f).n); omega
      _ = 2^(S+F) := by
          rw [Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, hsum τ]; simp


theorem h2q3mv_num' (a K ng cols : ℕ) (ha : 1 ≤ a) (hK : K ≤ 2^46*a^6) (hng : ng ≤ 2^64*a^32)
    (hcols : cols ≤ 2^4096*a^4096) : ng*K*cols ≤ 2^h2Q3VolK*a^h2Q3VolK := by
  have e1 : (2^64*a^32)*(2^46*a^6)*(2^4096*a^4096) = (2^64*2^46*2^4096)*(a^32*a^6*a^4096) := by
    simp only [mul_assoc, mul_left_comm]
  have e2 : (2:ℕ)^64*2^46*2^4096 = 2^4206 := by rw [← pow_add, ← pow_add]
  have e3 : a^32*a^6*a^4096 = a^4134 := by rw [← pow_add, ← pow_add]
  calc ng*K*cols ≤ (2^64*a^32)*(2^46*a^6)*(2^4096*a^4096) :=
        Nat.mul_le_mul (Nat.mul_le_mul hng hK) hcols
    _ = 2^4206*a^4134 := by rw [e1, e2, e3]
    _ ≤ 2^h2Q3VolK*a^h2Q3VolK := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by simp [h2Q3VolK, h2Q3ValK]))
        (Nat.pow_le_pow_right ha (by simp [h2Q3VolK, h2Q3ValK]))

theorem h2q3mv_K (n m S F : ℕ) (hS : S ≤ 21*m+2) (hF : F ≤ S)
    (hmid : 1 ≤ m → 2^(8*(m-1)) ≤ n) : 2^(S+F) ≤ 2^46*(n+1)^6 := by
  have h1 : 2^(S+F) ≤ 2^(42*m+4) := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine h1.trans ?_
  rcases Nat.eq_zero_or_pos m with h0 | hm
  · subst h0
    have : 1 ≤ (n+1)^6 := Nat.one_le_pow _ _ (by omega)
    have h4 : (2:ℕ)^(42*0+4) ≤ 2^46 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    calc (2:ℕ)^(42*0+4) ≤ 2^46*1 := by rw [Nat.mul_one]; exact h4
      _ ≤ 2^46*(n+1)^6 := Nat.mul_le_mul le_rfl this
  · have h2 := hmid hm
    have e : 42*m+4 = 46+42*(m-1) := by omega
    rw [e, pow_add]
    refine Nat.mul_le_mul le_rfl ?_
    calc 2^(42*(m-1)) ≤ 2^(8*(m-1)*6) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = (2^(8*(m-1)))^6 := by rw [pow_mul]
      _ ≤ (n+1)^6 := Nat.pow_le_pow_left (by omega) 6

/-- **The operand volume on every input**, from the marg record and the guard. -/
theorem h2q3mv_vol {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} (o : H2Q3MObj C x hp)
    (h : o.Rec Q Nb M ε ps lim hn source plan b hb mem live) :
    (∑ s, o.O.keys (o.gs s)*o.D.cols) ≤ polyBound h2Q3VolK h2Q3VolK [x.n] := by
  obtain ⟨-, hGC, -, hsum, -, hCell, -⟩ := h2q3mm_base_facts o h
  obtain ⟨hngle, hP, -⟩ := h2q3mm_routes_facts o h
  have hRec := h
  obtain ⟨-, -, -, hB, -⟩ := hRec
  obtain ⟨-, hD, -⟩ := hB
  obtain ⟨-, hNat, -⟩ := hD
  obtain ⟨ra, fra, dsc, geo, e, -, -, -, -, hAt, -, -⟩ := hNat
  obtain ⟨ctx, -, -, -, hctx, -⟩ := hAt
  obtain ⟨-, hsp⟩ := h2Q3K_guard_done hctx
  obtain ⟨hmid1, -⟩ := h2q3nmr_rc_mid x hp hsp
  have hS := h2q3nmr_rc_sites x hp
  have hpb : polyBound h2Q3VolK h2Q3VolK [x.n] = 2^h2Q3VolK*(x.n+1)^h2Q3VolK := by unfold polyBound; simp
  have hpb64 : polyBound 64 32 [x.n] = 2^64*(x.n+1)^32 := by unfold polyBound; simp
  have hpbV : polyBound h2Q3ValK h2Q3ValK [x.n] = 2^4096*(x.n+1)^4096 := by
    unfold polyBound h2Q3ValK; simp
  rw [hpb]
  rcases Nat.eq_zero_or_pos o.ng with h0 | hng0
  · have : (Finset.univ : Finset (Fin o.ng)) = ∅ := by
      rw [Finset.univ_eq_empty_iff]; rw [h0]; exact Fin.isEmpty'
    rw [this, Finset.sum_empty]; exact Nat.zero_le _
  -- a routed record has a request, so `tags > 0`
  have htags : 0 < o.D.tags := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hsurj, -⟩ := h.2.2.2.2.2.2.2.2.1
    obtain ⟨z, -⟩ := hsurj ⟨0, hng0⟩
    exact lt_of_le_of_lt (Nat.zero_le _) (o.hreq z)
  have hcols : o.D.cols ≤ 2^4096*(x.n+1)^4096 := by
    have h3 := hCell.2.2
    rw [hpbV] at h3
    have hc1 := h2q3kc_count_pos o.D
    calc o.D.cols ≤ o.D.tags*(o.D.cols*o.D.count) := by
          calc o.D.cols ≤ o.D.cols*o.D.count := Nat.le_mul_of_pos_right _ hc1
            _ ≤ _ := Nat.le_mul_of_pos_left _ htags
      _ ≤ _ := h3
  have hk : ∀ s, o.O.keys (o.gs s) ≤ 2^(h2QSites x hp+o.F) := fun s =>
    h2q3mv_owner_keys C o.G o.sel o.smp o.hreq o.entC _ hsum (o.gs s)
  calc (∑ s, o.O.keys (o.gs s)*o.D.cols) ≤ ∑ _s : Fin o.ng, 2^(h2QSites x hp+o.F)*o.D.cols :=
        Finset.sum_le_sum fun s _ => Nat.mul_le_mul_right _ (hk s)
    _ = o.ng*2^(h2QSites x hp+o.F)*o.D.cols := by simp [Finset.sum_const, mul_assoc]
    _ ≤ _ := h2q3mv_num' (x.n+1) _ o.ng o.D.cols (by omega)
        (h2q3mv_K x.n (mid x hp) (h2QSites x hp) o.F hS hGC.1 hmid1)
        (hngle.trans (hP.trans hpb64.le)) hcols

end

end Frontier
end APSPResearch

namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix
noncomputable section

/-- (M) `h2Q3M_caps`, conjuncts 1-5 from `h2q3mm_caps5` and the operand volume from `h2q3mv_vol`. -/
theorem h2Q3M_caps_done : type_of% @h2Q3M_caps := by
  intro C Q Nb M ε ps
  obtain ⟨s, k, h⟩ := h2q3mm_caps5 C Q Nb M ε ps
  refine ⟨s, k, fun lim x _ hp hn source plan b hb mem live o hRec => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := h lim x hp hn source plan b hb mem live o hRec
  exact ⟨h1, h2, h3, h4, h5, h2q3mv_vol o hRec⟩

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargPack` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `pack`: the stage
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

set_option maxHeartbeats 1000000 in
/-- The pack stage: one constant-size record. -/
def h2q3mpStage (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage) :
    H2QStage (H2Q3MVals C Q Nb M ε ps) (H2Q3OMarg C Q Nb M ε ps) where
  lib _ := [h2q3mpBody]
  entry := 0
  K := 200
  N := 0
  g := fun _ => 0
  need _ := ⟨100, 6, 1⟩
  need_poly := ⟨7, 0, fun pars => ⟨by simp [polyBound], by simp [polyBound], by simp [polyBound]⟩⟩
  spec base P hInst lim d x _ hp hn source plan b hb mem live r fr hPre hNeed := by
    obtain ⟨o, grp', valPtr, hRec, hf0, hSeg, hSpan, hrfr, hGrpIn, hvol, hper⟩ := hPre
    have hRec0 := hRec
    obtain ⟨hSeg0, hDense0, hr0fr, -⟩ := hRec0
    have hw : (100 : ℤ) ≤ lim.word := by have := hNeed.word; simpa using this
    have hcells : fr+6 ≤ lim.space := hNeed.cells
    have hS : Std lim := ⟨hNeed.space, hw⟩
    have hbody : P[base+0]? = some h2q3mpBody := by
      rw [hInst 0 (by simp)]; simp
    have key := h2q3mp_run (P := P) (d := d) (b := b) (r := r) (fr := fr) (r0 := o.r₀)
      (grp := grp') (rd := o.rd) (ng := o.ng) (rOff := o.rOff) (aOff := o.aOff) (mem := mem)
      (live := live) hS hcells hrfr (by omega)
      (by simpa using h2q3m1_seg_get hSeg 1 (by simp))
      (by simpa using h2q3m1_seg_get hSeg 2 (by simp))
      (h2q3m6_span_mem hSpan 1 (by norm_num)) (h2q3m6_span_mem hSpan 2 (by norm_num))
      (by simpa using h2q3m1_seg_get hSeg0 1 (by simp))
      (by simpa using h2q3m1_seg_get hSeg0 7 (by simp))
      (by simpa using h2q3m1_seg_get hSeg0 9 (by simp))
      (by simpa using h2q3m1_seg_get hSeg0 10 (by simp))
      (h2q3m6_span_mem hDense0 1 (by norm_num)) (h2q3m6_span_mem hDense0 7 (by norm_num))
      (h2q3m6_span_mem hDense0 9 (by norm_num)) (h2q3m6_span_mem hDense0 10 (by norm_num))
    obtain ⟨σ', t, live', hex, ht, hl0, hLive, hSeg', hSp', hout⟩ := key
    have hSame : ∀ z < fr, σ'.mem z = mem z := fun z hz => hout z (Or.inl hz)
    have hSpan' : oracleLightDenseSpan live' fr 6 := h2q3m6_span_of fun i hi => hSp' i hi
    refine ⟨h2q3mpBody, by simpa using hbody, σ', t, live', fr, fr+6, ?_, hex, hl0, le_rfl,
      by omega, le_rfl, ?_, ?_, hSame,
      h2q3mp_post C Q Nb M ε ps lim hn source plan b hb mem σ'.mem live live' r fr o grp' valPtr
        hRec hf0 hrfr hGrpIn hvol hper hSame hLive hSeg' hSpan'⟩
    · unfold h2Clock
      have := Nat.le_mul_of_pos_right 200 (Nat.succ_pos (h2Env (foldedScratchOracleTask.pars x)))
      have h2 : t ≤ 200 := ht
      show t ≤ 200*(h2Env (foldedScratchOracleTask.pars x)+1)+_
      omega
    · simpa using h2q3m1_seg_get hSeg' 0 (by simp)
    · simpa using hSp' 0 (by norm_num)

/-- (pack, native S) -/
theorem frontierH2Q3M_pack_done : type_of% @frontierH2Q3M_pack :=
  fun C Q Nb M ε ps => ⟨h2q3mpStage C Q Nb M ε ps⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierH2Q3M_pack_done

end

/-! ### merged from `FrontierH2_Q3_MargMathVal1` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2Q3M_value`: unit level, the erased shells and the profile
-/

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

/-- The prefix history of a catalog prefix is in the depth-`j` catalog. -/
theorem h2q3mm_pre_mem {U : UnitSpec} (A : UnitAct U) (p : A.Pre) :
    A.pre p ∈ U.catalog A.j := List.get_mem _ _

/-- Resolved sites of the erased mask: the sum over the erased shells. -/
theorem h2q3mm_erased_res {U : UnitSpec} (A : UnitAct U) (p : A.Pre) (w : Word U.n) :
    resolvedIn (A.erased p) w =
      ∑ d : Fin (U.L+1), if d.val < A.j then resolvedIn (A.pshell p d) w else 0 := by
  have hsz : U.sizes A.j ≤ U.h := (U.hmono A.hj).trans U.hsize
  have hmem := h2q3mm_pre_mem A p
  have key : ∀ t, t ≤ A.j → resolvedIn (histLevel A.j (A.pre p) t) w =
      ∑ d : Fin (U.L+1), if d.val < t then resolvedIn (A.pshell p d) w else 0 := by
    intro t
    induction t with
    | zero =>
      intro _
      have h0 : histLevel A.j (A.pre p) 0 = ∅ := by
        have := U.histLevel_card' A.j A.hj _ hmem 0 (Nat.zero_le _)
        rw [U.hzero] at this
        exact Finset.card_eq_zero.mp this
      simp [h0, resolvedIn]
    | succ t ih =>
      intro ht
      have ih := ih (by omega)
      have hsub : histLevel A.j (A.pre p) t ⊆ histLevel A.j (A.pre p) (t+1) :=
        U.histLevel_mono hsz hmem (Nat.le_succ _) ht
      have hu := Finset.union_sdiff_of_subset hsub
      have hres : resolvedIn (histLevel A.j (A.pre p) (t+1)) w =
          resolvedIn (histLevel A.j (A.pre p) t) w +
            resolvedIn (histLevel A.j (A.pre p) (t+1) \ histLevel A.j (A.pre p) t) w := by
        unfold resolvedIn
        conv_lhs => rw [← hu]
        rw [Finset.filter_union, Finset.card_union_of_disjoint]
        exact Finset.disjoint_filter_filter Finset.disjoint_sdiff
      have htL : t < U.L+1 := by have := A.hj; omega
      rw [hres, ih]
      have hp : A.pshell p ⟨t, htL⟩ = histLevel A.j (A.pre p) (t+1) \ histLevel A.j (A.pre p) t := rfl
      have : ∀ d : Fin (U.L+1), (if d.val < t+1 then resolvedIn (A.pshell p d) w else 0) =
          (if d.val < t then resolvedIn (A.pshell p d) w else 0) +
            (if d = ⟨t, htL⟩ then resolvedIn (A.pshell p ⟨t, htL⟩) w else 0) := by
        intro d
        by_cases h1 : d = ⟨t, htL⟩
        · subst h1; simp
        · have : d.val ≠ t := fun h => h1 (Fin.ext h)
          simp only [h1, ite_false]
          by_cases h2 : d.val < t
          · simp [h2, show d.val < t+1 by omega]
          · simp [h2, show ¬ d.val < t+1 by omega]
      rw [Finset.sum_congr rfl fun d _ => this d, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp [hp]
  have := key A.j le_rfl
  rw [← this]
  unfold UnitAct.erased UnitAct.pre
  simp [histLevel]

open Classical in
/-- Profile membership: a word whose raw key fits a shaped sampled word has the profile. -/
theorem h2q3mm_prof_mem {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : A.Sample)
    (hsh : A.Shaped ρ S) (p : A.Pre) (ω : Word U.n) (hω : ω ∈ S p) (κ : UnitAct.RawKey U)
    (hk : A.KeyFits ρ p ω κ) (w : Word U.n) (hw : A.rawKey p w = κ) :
    w ∈ h2Q3MProf U ρ := by
  unfold h2Q3MProf
  rw [List.mem_filter]
  refine ⟨mem_allWords w, ?_⟩
  simp only [decide_eq_true_eq]
  obtain ⟨-, hord⟩ := hsh p ω hω
  obtain ⟨-, k2, k3, k4, -⟩ := hk
  have hκ1 : ∀ i, κ.1 i = if i ∈ A.erased p then none else w i := by
    intro i; rw [← hw]; rfl
  have hE : resolvedIn (A.erased p) w = ∑ d : Fin (U.L+1), if d.val < A.j then ρ d else 0 := by
    rw [h2q3mm_erased_res]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hd : d.val < A.j
    · simp only [hd, ite_true]
      have h1 := k4 d hd
      have h2 : (κ.2 d : ℕ) = resolvedIn (A.pshell p d) w := by
        rw [← hw]; simp [UnitAct.rawKey, hd]
      omega
    · simp [hd]
  -- ord of w
  have c1 : (ordSet w).card = (ordSet κ.1).card + resolvedIn (A.erased p) w := by
    have := Finset.card_filter_add_card_filter_not (s := ordSet w) (fun i => i ∈ A.erased p)
    have e1 : (ordSet w).filter (fun i => i ∈ A.erased p) = (A.erased p).filter (fun i => w i ≠ none) := by
      ext i; simp [ordSet]; tauto
    have e2 : (ordSet w).filter (fun i => ¬ i ∈ A.erased p) = ordSet κ.1 := by
      ext i; simp only [ordSet, Finset.mem_filter, Finset.mem_univ, true_and, hκ1 i]
      by_cases hi : i ∈ A.erased p <;> simp [hi]
    rw [e1, e2] at this
    unfold resolvedIn; omega
  have c2 : (ordSet ω).card = (ordSet κ.1).card + ∑ d, A.w d := by
    have := Finset.card_filter_add_card_filter_not (s := ordSet ω) (fun i => κ.1 i ≠ none)
    have e1 : (ordSet ω).filter (fun i => κ.1 i ≠ none) = ordSet κ.1 := by
      ext i
      simp only [ordSet, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h
        obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp h
        exact ⟨by rw [k2 i l hl]; simp, h⟩
    have e2 : (ordSet ω).filter (fun i => ¬ κ.1 i ≠ none) =
        Finset.univ.filter fun i => κ.1 i = none ∧ ω i ≠ none := by
      ext i; simp [ordSet]; tauto
    rw [e1, e2, k3] at this
    omega
  have c3 : (privSet w).card + (ordSet w).card = U.n := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin U.n)))
      (fun i => w i = none)
    simpa [privSet, ordSet] using this
  have hsplit : ∑ d : Fin (U.L+1), ρ d = (∑ d : Fin (U.L+1), if d.val < A.j then ρ d else 0) +
      ∑ d : Fin (U.L+1), if A.j ≤ d.val then ρ d else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hd : d.val < A.j
    · simp [hd, not_le.mpr hd]
    · simp [hd, not_lt.mp hd]
  have hsum2 : (∑ d : Fin (U.L+1), if A.j ≤ d.val then ρ d + A.w d else 0) =
      (∑ d : Fin (U.L+1), if A.j ≤ d.val then ρ d else 0) + ∑ d, A.w d := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hd : A.j ≤ d.val
    · simp [hd]
    · simp [hd, A.hw d (not_le.mp hd)]
  have hh := U.hh
  omega

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargMathVal2` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2Q3M_value`: unit level, the 0/1 matrix
-/

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

/-- A fitting key has the canonical erased counts. -/
theorem h2q3mm_canon {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (p : A.Pre)
    (ω : Word U.n) (κ : UnitAct.RawKey U) (hk : A.KeyFits ρ p ω κ) :
    κ = (κ.1, A.canonKey ρ) := by
  obtain ⟨-, -, -, k4, k5⟩ := hk
  refine Prod.ext rfl ?_
  funext d
  apply Fin.ext
  by_cases hd : d.val < A.j
  · have := k4 d hd
    have hlt := (κ.2 d).isLt
    simp only [UnitAct.canonKey, hd, ite_true]
    show (κ.2 d : ℕ) = ρ d % (U.n+1)
    rw [this]; rw [this] at hlt
    exact (Nat.mod_eq_of_lt hlt).symm
  · have := k5 d (not_lt.mp hd)
    simp [UnitAct.canonKey, hd, this]

open Classical in
theorem h2q3mm_slot_mem {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : A.Sample)
    (p : A.Pre) (ω : Word U.n) (hω : ω ∈ S p) (κ : UnitAct.RawKey U) (hk : A.KeyFits ρ p ω κ) :
    (p.val, h2Q3WordCode κ.1) ∈ h2Q3MSlots U A ρ S := by
  rw [m5_slots_mem]
  exact ⟨ω, hω, by rw [← h2q3mm_canon A ρ p ω κ hk]; exact hk⟩

open Classical in
/-- The `0/1` unit matrix at a fitting key. -/
theorem h2q3mm_mat {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : A.Sample)
    (p : A.Pre) (ω : Word U.n) (hω : ω ∈ S p) (κ : UnitAct.RawKey U) (hk : A.KeyFits ρ p ω κ)
    (w : Word U.n) (i : ℕ) (hi : (h2Q3MProf U ρ).getD i (fun _ => none) = w) :
    h2Q3MMat U A ρ S ((h2Q3MSlots U A ρ S).idxOf (p.val, h2Q3WordCode κ.1)) i =
      if A.rawKey p w = κ then 1 else 0 := by
  unfold h2Q3MMat
  rw [hi]
  have hm0 := h2q3mm_slot_mem A ρ S p ω hω κ hk
  have hP : ∀ p' : A.Pre, (h2Q3MMap U A ρ S w p' =
      (((h2Q3MSlots U A ρ S).idxOf (p.val, h2Q3WordCode κ.1) : ℕ) : ℤ)) ↔
      (p' = p ∧ A.rawKey p w = κ) := by
    intro p'
    constructor
    · intro h
      unfold h2Q3MMap at h
      by_cases hf : ∃ ω' ∈ S p', A.KeyFits ρ p' ω' (A.rawKey p' w)
      · rw [if_pos hf] at h
        obtain ⟨ω', hω', hk'⟩ := hf
        have hm' := h2q3mm_slot_mem A ρ S p' ω' hω' _ hk'
        have h1 : (h2Q3MSlots U A ρ S).idxOf (p'.val, h2Q3WordCode (A.rawKey p' w).1) =
            (h2Q3MSlots U A ρ S).idxOf (p.val, h2Q3WordCode κ.1) := by exact_mod_cast h
        have h2 := (List.idxOf_inj hm').mp h1
        simp only [Prod.mk.injEq] at h2
        have hp' : p' = p := Fin.ext h2.1
        have hc := h2q3m5_code_inj h2.2
        refine ⟨hp', ?_⟩
        subst hp'
        rw [h2q3mm_canon A ρ p' ω' _ hk', h2q3mm_canon A ρ p' ω κ hk, hc]
      · rw [if_neg hf] at h
        have : (0 : ℤ) ≤ ((((h2Q3MSlots U A ρ S).idxOf (p.val, h2Q3WordCode κ.1) : ℕ)) : ℤ) :=
          Int.natCast_nonneg _
        omega
    · rintro ⟨rfl, hr⟩
      unfold h2Q3MMap
      have hf : ∃ ω' ∈ S p', A.KeyFits ρ p' ω' (A.rawKey p' w) := ⟨ω, hω, by rw [hr]; exact hk⟩
      rw [if_pos hf, hr]
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  have : ((List.finRange (U.catalog A.j).length).filter
      (fun p' => decide (h2Q3MMap U A ρ S w p' =
        (((h2Q3MSlots U A ρ S).idxOf (p.val, h2Q3WordCode κ.1) : ℕ) : ℤ)))).toFinset =
      if A.rawKey p w = κ then {p} else ∅ := by
    ext p'
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
      hP]
    by_cases hT : A.rawKey p w = κ <;> simp [hT]
  rw [this]
  split_ifs <;> simp

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargMathRad` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2Q3M_value`: the mixed radix is injective on the box
-/

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

theorem h2q3mm_rad_eq {F : ℕ} (dims i : Fin F → ℕ) (D I : ℕ → ℕ) (hD : ∀ f : Fin F, D f.val = dims f)
    (hI : ∀ f : Fin F, I f.val = i f) :
    h2Q3MRad dims i = ∑ f ∈ Finset.range F, I f*∏ g ∈ Finset.range f, D g := by
  unfold h2Q3MRad
  rw [← Fin.sum_univ_eq_sum_range (fun f => I f*∏ g ∈ Finset.range f, D g) F]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [hI]
  congr 1
  refine Finset.prod_nbij (fun x : Fin F => x.val) ?_ ?_ ?_ ?_
  · intro x hx; simpa using hx
  · intro x _ y _ h; exact Fin.ext h
  · intro g hg
    have hg' : g < f.val := by simpa using hg
    exact ⟨⟨g, by omega⟩, by rw [Finset.mem_coe, Finset.mem_filter]; exact ⟨Finset.mem_univ _, by exact hg'⟩, rfl⟩
  · intro x _; exact (hD x).symm

theorem h2q3mm_nat_inj (D I I' : ℕ → ℕ) : ∀ e, (∀ g, g < e → I g < D g) → (∀ g, g < e → I' g < D g) →
    ∑ g ∈ Finset.range e, I g * ∏ g' ∈ Finset.range g, D g' =
      ∑ g ∈ Finset.range e, I' g * ∏ g' ∈ Finset.range g, D g' → ∀ g, g < e → I g = I' g := by
  intro e
  induction e with
  | zero => intro _ _ _ g hg; omega
  | succ e ih =>
    intro h1 h2 h g hg
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at h
    have hl := h2q3m7_mixed_lt D I 0 e (Nat.zero_le _) (fun g _ hg => h1 g (by omega))
    have hl' := h2q3m7_mixed_lt D I' 0 e (Nat.zero_le _) (fun g _ hg => h2 g (by omega))
    rw [← Finset.range_eq_Ico] at hl hl'
    simp only [← Finset.range_eq_Ico] at hl hl'
    set P := ∏ g' ∈ Finset.range e, D g' with hP
    have hPpos : 0 < P := by
      rw [hP]; exact Finset.prod_pos fun g hg =>
        lt_of_le_of_lt (Nat.zero_le _) (h1 g (by simpa using Finset.mem_range.mp hg |>.trans (Nat.lt_succ_self _)))
    set a := ∑ g ∈ Finset.range e, I g * ∏ g' ∈ Finset.range g, D g'
    set a' := ∑ g ∈ Finset.range e, I' g * ∏ g' ∈ Finset.range g, D g'
    have hd : I e = I' e := by
      have e1 : (a + I e * P) / P = I e := by
        rw [mul_comm, Nat.add_mul_div_left _ _ hPpos, Nat.div_eq_of_lt hl]; simp
      have e2 : (a' + I' e * P) / P = I' e := by
        rw [mul_comm, Nat.add_mul_div_left _ _ hPpos, Nat.div_eq_of_lt hl']; simp
      rw [← e1, ← e2, h]
    rw [hd] at h
    have ha : a = a' := by omega
    by_cases hge : g < e
    · exact ih (fun g hg => h1 g (by omega)) (fun g hg => h2 g (by omega)) ha g hge
    · have : g = e := by omega
      subst this; exact hd

theorem h2q3mm_rad_inj {F : ℕ} (dims i i' : Fin F → ℕ) (hi : ∀ f, i f < dims f)
    (hi' : ∀ f, i' f < dims f) (h : h2Q3MRad dims i = h2Q3MRad dims i') : i = i' := by
  classical
  let D : ℕ → ℕ := fun n => if hn : n < F then dims ⟨n, hn⟩ else 0
  let I : ℕ → ℕ := fun n => if hn : n < F then i ⟨n, hn⟩ else 0
  let I' : ℕ → ℕ := fun n => if hn : n < F then i' ⟨n, hn⟩ else 0
  have hD : ∀ f : Fin F, D f.val = dims f := fun f => by simp [D]
  have e1 := h2q3mm_rad_eq dims i D I hD (fun f => by simp [I])
  have e2 := h2q3mm_rad_eq dims i' D I' hD (fun f => by simp [I'])
  rw [e1, e2] at h
  funext f
  have := h2q3mm_nat_inj D I I' F
    (fun g hg => by simp only [I, D, hg, dif_pos]; exact hi _)
    (fun g hg => by simp only [I', D, hg, dif_pos]; exact hi' _) h f.val f.2
  simpa [I, I'] using this

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargMathVal3` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2Q3M_value`: the class-level identity
-/

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

theorem h2q3mm_getD_idxOf {α : Type} [BEq α] [LawfulBEq α] (l : List α) (a : α) (d : α) (h : a ∈ l) :
    l.getD (l.idxOf a) d = a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_idxOf h]; rfl

open Classical in
theorem h2q3mm_value_core {F : ℕ} (fam : UnitFam F) (pol : fam.Policy) (smp : fam.Smp pol)
    (c : fam.Cls) (hsh : ∀ f, (fam.uact pol c f).Shaped (fam.clsρ c f) (smp c f))
    {B : Type} [Fintype B] (bw : B → fam.UW) (val : B → ℤ)
    (p : ∀ f, (fam.uact pol c f).Pre) (κ : ∀ f, UnitAct.RawKey (fam.U f))
    (hκ : ∀ f, ∃ ω ∈ smp c f (p f), (fam.uact pol c f).KeyFits (fam.clsρ c f) (p f) ω (κ f)) :
    (∑ β ∈ Finset.univ.filter (fun β => ∀ f, (fam.uact pol c f).rawKey (p f) (bw β f) = κ f), val β) =
      h2Q3MKr (h2Q3MDin fam c) (h2Q3MMats fam pol smp c) Finset.univ
        (fun i => ∑ β ∈ Finset.univ.filter (fun β =>
          h2Q3MBIdx fam c (bw β) = (h2Q3MRad (h2Q3MDin fam c) i : ℤ)), val β)
        (fun f => (h2Q3MSlots (fam.U f) (fam.uact pol c f) (fam.clsρ c f) (smp c f)).idxOf
          ((p f).val, h2Q3WordCode (κ f).1)) := by
  set din := h2Q3MDin fam c with hdin
  have hlen : ∀ f, din f = (h2Q3MProf (fam.U f) (fam.clsρ c f)).length := fun f => rfl
  let idxF : B → Fin F → ℕ := fun β f => (h2Q3MProf (fam.U f) (fam.clsρ c f)).idxOf (bw β f)
  -- profile membership
  have hmem : ∀ β, (∀ f, (fam.uact pol c f).rawKey (p f) (bw β f) = κ f) →
      ∀ f, bw β f ∈ h2Q3MProf (fam.U f) (fam.clsρ c f) := by
    intro β hβ f
    obtain ⟨ω, hω, hk⟩ := hκ f
    exact h2q3mm_prof_mem _ _ _ (hsh f) (p f) ω hω (κ f) hk _ (hβ f)
  have hbidx : ∀ β, (∀ f, bw β f ∈ h2Q3MProf (fam.U f) (fam.clsρ c f)) →
      h2Q3MBIdx fam c (bw β) = (h2Q3MRad din (idxF β) : ℤ) := by
    intro β h
    unfold h2Q3MBIdx; rw [if_pos h]
  have hbidx' : ∀ β, ¬ (∀ f, bw β f ∈ h2Q3MProf (fam.U f) (fam.clsρ c f)) →
      h2Q3MBIdx fam c (bw β) = -1 := by
    intro β h
    unfold h2Q3MBIdx; rw [if_neg h]
  have hbox : ∀ β, (∀ f, bw β f ∈ h2Q3MProf (fam.U f) (fam.clsρ c f)) → ∀ f, idxF β f < din f :=
    fun β h f => List.idxOf_lt_length_iff.2 (h f)
  have hwi : ∀ β, (∀ f, bw β f ∈ h2Q3MProf (fam.U f) (fam.clsρ c f)) → ∀ f,
      (h2Q3MProf (fam.U f) (fam.clsρ c f)).getD (idxF β f) (fun _ => none) = bw β f :=
    fun β h f => h2q3mm_getD_idxOf _ _ _ (h f)
  -- the Kronecker sum
  have hR : ∀ i ∈ h2Q3MBox din,
      (if ∀ f ∉ (Finset.univ : Finset (Fin F)), i f = (fun f => (h2Q3MSlots (fam.U f)
          (fam.uact pol c f) (fam.clsρ c f) (smp c f)).idxOf ((p f).val, h2Q3WordCode (κ f).1)) f then
        (∏ f ∈ (Finset.univ : Finset (Fin F)), ((h2Q3MMats fam pol smp c f ((fun f => (h2Q3MSlots (fam.U f)
          (fam.uact pol c f) (fam.clsρ c f) (smp c f)).idxOf ((p f).val, h2Q3WordCode (κ f).1)) f)
          (i f) : ℕ) : ℤ)) * (∑ β ∈ Finset.univ.filter (fun β =>
          h2Q3MBIdx fam c (bw β) = (h2Q3MRad din i : ℤ)), val β) else 0) =
      ∑ β ∈ (Finset.univ.filter (fun β => ∀ f, (fam.uact pol c f).rawKey (p f) (bw β f) = κ f)).filter
        (fun β => idxF β = i), val β := by
    intro i hi
    have hi' : ∀ f, i f < din f := fun f => by
      have := Fintype.mem_piFinset.mp hi f; simpa using this
    rw [if_pos (by simp)]
    have hM : ∀ f, ((h2Q3MMats fam pol smp c f ((h2Q3MSlots (fam.U f) (fam.uact pol c f)
        (fam.clsρ c f) (smp c f)).idxOf ((p f).val, h2Q3WordCode (κ f).1)) (i f) : ℕ) : ℤ) =
        if (fam.uact pol c f).rawKey (p f) ((h2Q3MProf (fam.U f) (fam.clsρ c f)).getD (i f)
          (fun _ => none)) = κ f then 1 else 0 := by
      intro f
      obtain ⟨ω, hω, hk⟩ := hκ f
      have := h2q3mm_mat (fam.uact pol c f) (fam.clsρ c f) (smp c f) (p f) ω hω (κ f) hk _ (i f) rfl
      unfold h2Q3MMats
      rw [this]; split_ifs <;> simp
    simp_rw [hM]
    rw [Finset.prod_boole]
    by_cases hC : ∀ f, (fam.uact pol c f).rawKey (p f) ((h2Q3MProf (fam.U f) (fam.clsρ c f)).getD (i f)
          (fun _ => none)) = κ f
    · rw [if_pos (fun f _ => hC f), one_mul]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext β
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        by_cases hin : ∀ f, bw β f ∈ h2Q3MProf (fam.U f) (fam.clsρ c f)
        · rw [hbidx β hin] at h
          have hr := h2q3mm_rad_inj din (idxF β) i (hbox β hin) hi' (by exact_mod_cast h)
          refine ⟨fun f => ?_, hr⟩
          have := hwi β hin f
          rw [← hr] at hC
          rw [← this]; exact hC f
        · rw [hbidx' β hin] at h
          have : (0 : ℤ) ≤ (h2Q3MRad din i : ℤ) := Int.natCast_nonneg _
          omega
      · rintro ⟨h1, h2⟩
        have hin := hmem β h1
        rw [hbidx β hin, h2]
    · rw [if_neg (fun h => hC (fun f => h f (Finset.mem_univ f))), zero_mul]
      symm
      refine Finset.sum_eq_zero fun β hβ => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ
      exfalso
      apply hC
      have hin := hmem β hβ.1
      intro f
      have := hwi β hin f
      rw [hβ.2] at this
      rw [this]; exact hβ.1 f
  have hmapsto : ∀ β ∈ Finset.univ.filter (fun β => ∀ f,
      (fam.uact pol c f).rawKey (p f) (bw β f) = κ f), idxF β ∈ h2Q3MBox din := by
    intro β hβ
    have hin := hmem β (Finset.mem_filter.mp hβ).2
    rw [Fintype.mem_piFinset]
    intro f; simpa using hbox β hin f
  rw [← Finset.sum_fiberwise_of_maps_to hmapsto]
  unfold h2Q3MKr
  refine Finset.sum_congr rfl fun i hi => (hR i hi).symm

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargMathValue` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Proof of `h2Q3M_value`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

theorem h2Q3M_value_done : type_of% @h2Q3M_value := by
  intro C Nb x _ hp D hc F T G sel smp hS τ c hv p κ hκ val
  exact h2q3mm_value_core (G.fam τ) (selPolicy C (sel τ)) (smp τ) c
    (fun f => (hS.1 τ c hv f).2) (G.bw τ) val p κ hκ

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2Q3M_value_done

end

/-! ### merged from `FrontierH2_Q3_MargRunSVal` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg run: the value bridge (`h2Q3MR_value`)

`h2q3mrCV` is the owner value: at a reached slot (some copied base has the key) the slot's words
are the raw-key words of the descriptor (`H2Q3ODescOK`), and `h2Q3M_value` gives the Kronecker
sum; at an unreached slot with fitting words the same identity gives the empty sum (the set of
bases with these raw keys is the set of copied bases of the slot, by distinct slots); otherwise
a word is `-1`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false
set_option maxHeartbeats 1600000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

variable (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)

open Classical in
theorem h2Q3MR_value_done : type_of% @h2Q3MR_value := by
  intro C Q Nb M ε ps lim x _ hp o mem μ live τ cl s₀ s₁ hE hC hfix hμ s hs k cc
  have hsm : s₀ ≤ s.val ∧ s.val < s₁ := by simpa [h2q3mrIn] using hs
  obtain ⟨p, ω, hseg, h1, h2, h3, h4, h5, h6⟩ := h2q3mr_decode Q Nb M ε ps o mem live τ cl s₀ s₁ hE
    hC s hsm.1 hsm.2
  have hS : H2Q3OSmpGood C Nb o.G o.sel o.smp := by
    obtain ⟨hn, source, plan, b, hb, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩ := hE
    exact r8
  have hval : (fun β => μ (o.D.cell (o.O.tag (o.gs s)) (o.D.rank β).val cc.val)) =
      fun β => mem (o.D.cell (o.O.tag (o.gs s)) (o.D.rank β).val cc.val) :=
    funext fun β => hμ _ (h2q3mr_cell_lt Q Nb M ε ps o mem live hE s β cc.val cc.isLt)
  rw [hval]
  have htt : (o.slot (o.gs s) k).val < o.O.keys (o.gs s) := (o.slot (o.gs s) k).isLt
  have hL : ∀ β f, (h2Q3RawKeyWords ((o.G.fam τ).U f)
      (((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f).rawKey (p f) (o.G.bw τ β f))).length = 2 :=
    fun β f => by simp [h2Q3RawKeyWords]
  -- the words of a copied base at its slot
  have hW : ∀ β, o.O.copied (o.gs s) β → ∀ (f : Fin o.F) j, j < 2 →
      mem (o.keyPtr s+(o.slot (o.gs s) (o.O.key (o.gs s) β)).val*(2*o.F)+2*f.val+j) =
      (h2Q3RawKeyWords ((o.G.fam τ).U f)
        (((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f).rawKey (p f) (o.G.bw τ β f))).getD j 0 :=
    fun β hc f j hj => h2q3mr_seg_flat (hL β) (h5 β hc) f j hj
  unfold h2q3mrCV alignedCompressedOwnerValue
  by_cases hA1 : ∀ f : Fin o.F, 0 ≤ mem (o.keyPtr s+(o.slot (o.gs s) k).val*(2*o.F)+2*f.val)
  swap
  · rw [if_neg hA1]
    symm
    refine Finset.sum_eq_zero fun β hβ => ?_
    exfalso
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ
    obtain ⟨hc, hk⟩ := hβ
    apply hA1; intro f
    have := hW β hc f 0 (by omega)
    rw [hk] at this
    have e : o.keyPtr s+(o.slot (o.gs s) k).val*(2*o.F)+2*f.val =
      o.keyPtr s+(o.slot (o.gs s) k).val*(2*o.F)+2*f.val+0 := rfl
    rw [e, this]
    simp [h2Q3RawKeyWords]
  rw [if_pos hA1]
  choose κ hfit hsegκ using fun f : Fin o.F => h6 _ htt f (hA1 f)
  have w0 : ∀ f : Fin o.F, mem (o.keyPtr s+(o.slot (o.gs s) k).val*(2*o.F)+2*f.val) =
      ((h2Q3WordCode (κ f).1 : ℕ) : ℤ) := fun f => by
    have := hsegκ f 0 (by simp [h2Q3RawKeyWords])
    simpa [h2Q3RawKeyWords] using this
  have hseg2 : Seg mem (o.descPtr s+2) ((List.finRange o.F).flatMap fun f =>
      [((p f).val : ℤ),(h2Q3WordCode (ω f) : ℤ)]) := fun i hi => by
    have := hseg (2+i) (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    rw [← add_assoc, List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; omega)] at this
    simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel_left] at this
    exact this
  have d0 : ∀ f : Fin o.F, mem (o.descPtr s+2+2*f.val) = ((p f).val : ℤ) := fun f => by
    have := h2q3mr_seg_flat (L := fun f => [((p f).val : ℤ),(h2Q3WordCode (ω f) : ℤ)])
      (fun f => rfl) hseg2 f 0 (by omega)
    simpa using this
  have hT : ∀ f : Fin o.F, ((mem (o.descPtr s+2+2*f.val)).toNat,
      (mem (o.keyPtr s+(o.slot (o.gs s) k).val*(2*o.F)+2*f.val)).toNat) =
      ((p f).val, h2Q3WordCode (κ f).1) := fun f => by rw [d0, w0]; simp
  have hA2 : ∀ f : Fin o.F, ((mem (o.descPtr s+2+2*f.val)).toNat,
      (mem (o.keyPtr s+(o.slot (o.gs s) k).val*(2*o.F)+2*f.val)).toNat) ∈
      h2Q3MSlots ((o.G.fam τ).U f) ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f)
        ((o.G.fam τ).clsρ cl f) (o.smp τ cl f) := fun f => by
    rw [hT]; exact h2q3mm_slot_mem _ _ _ _ (ω f) (h1 f) _ (hfit f)
  rw [if_pos hA2]
  have hset : ∀ β : o.D.Base, (o.O.copied (o.gs s) β ∧ o.O.key (o.gs s) β = k) ↔
      (∀ f, ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f).rawKey (p f) (o.G.bw τ β f) = κ f) := by
    intro β
    constructor
    · rintro ⟨hc, hk⟩ f
      have := hW β hc f 0 (by omega)
      rw [hk] at this
      have e : o.keyPtr s+(o.slot (o.gs s) k).val*(2*o.F)+2*f.val =
        o.keyPtr s+(o.slot (o.gs s) k).val*(2*o.F)+2*f.val+0 := rfl
      have e1 := w0 f
      rw [e, this] at e1
      simp only [h2Q3RawKeyWords, List.getD_cons_zero] at e1
      have e2 := h2q3m5_code_inj (by exact_mod_cast e1)
      have c1 := h2q3mm_canon _ _ _ _ _ ((h2 β).1 hc f)
      have c2 := h2q3mm_canon _ _ _ _ _ (hfit f)
      calc _ = _ := c1
        _ = ((κ f).1, _) := by rw [e2]
        _ = κ f := c2.symm
    · intro hraw
      have hc : o.O.copied (o.gs s) β := (h2 β).2 fun f => by rw [hraw f]; exact hfit f
      refine ⟨hc, ?_⟩
      refine (o.slot (o.gs s)).injective (h4 _ _ fun i hi => ?_)
      have hf : i/2 < o.F := by omega
      have := hW β hc ⟨i/2, hf⟩ (i%2) (Nat.mod_lt _ (by omega))
      have e : o.keyPtr s+(o.slot (o.gs s) (o.O.key (o.gs s) β)).val*(2*o.F)+i =
          o.keyPtr s+(o.slot (o.gs s) (o.O.key (o.gs s) β)).val*(2*o.F)+2*(i/2)+i%2 := by omega
      rw [e, this, hraw ⟨i/2, hf⟩]
      have hjl : i%2 < (h2Q3RawKeyWords ((o.G.fam τ).U ⟨i/2, hf⟩) (κ ⟨i/2, hf⟩)).length := by
        simp [h2Q3RawKeyWords]; omega
      have h7 : mem (o.keyPtr s+(o.slot (o.gs s) k).val*(2*o.F)+2*(i/2)+i%2) =
          (h2Q3RawKeyWords ((o.G.fam τ).U ⟨i/2, hf⟩) (κ ⟨i/2, hf⟩))[i%2] :=
        hsegκ ⟨i/2, hf⟩ (i%2) hjl
      have e' : o.keyPtr s+(o.slot (o.gs s) k).val*(2*o.F)+i =
          o.keyPtr s+(o.slot (o.gs s) k).val*(2*o.F)+2*(i/2)+i%2 := by omega
      rw [e', h7, List.getD_eq_getElem _ _ hjl]
  have hv := @h2Q3M_value_done C Nb x _ hp o.D o.hc o.F o.T o.G o.sel o.smp hS τ cl hC.1 p κ
    (fun f => ⟨ω f, h1 f, hfit f⟩) (fun β => mem (o.D.cell (o.O.tag (o.gs s)) (o.D.rank β).val cc.val))
  rw [Finset.sum_congr (Finset.filter_congr fun β _ => hset β) fun _ _ => rfl]
  simp only [hT]
  exact hv.symm

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunSZero` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg run: the value bridge for an empty profile (`h2Q3MR_value_zero`)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

variable (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)

theorem h2Q3MR_value_zero_done : type_of% @h2Q3MR_value_zero := by
  intro C Q Nb M ε ps lim x _ hp o mem live τ cl s₀ s₁ hE hC h0 s hs k val
  have hsm : s₀ ≤ s.val ∧ s.val < s₁ := by simpa [h2q3mrIn] using hs
  obtain ⟨p, ω, -, h1, h2, -, -, -, -⟩ := h2q3mr_decode Q Nb M ε ps o mem live τ cl s₀ s₁ hE hC s
    hsm.1 hsm.2
  have hS : H2Q3OSmpGood C Nb o.G o.sel o.smp := by
    obtain ⟨hn, source, plan, b, hb, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩ := hE
    exact r8
  unfold alignedCompressedOwnerValue
  refine Finset.sum_eq_zero fun b hb => ?_
  exfalso
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
  have hv := @h2Q3M_value_done C Nb x _ hp o.D o.hc o.F o.T o.G o.sel o.smp hS τ cl hC.1 p
    (fun f => ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f).rawKey (p f) (o.G.bw τ b f))
    (fun f => ⟨ω f, h1 f, (h2 b).1 hb.1 f⟩) (fun _ => 1)
  have hz : ∀ i ∈ h2Q3MBox (h2Q3MDin (o.G.fam τ) cl), False := by
    intro i hi
    obtain ⟨f, -, hf⟩ := Finset.prod_eq_zero_iff.1 h0
    have := (Fintype.mem_piFinset.1 hi) f
    simp only [Finset.mem_range] at this
    omega
  have hKr : h2Q3MKr (h2Q3MDin (o.G.fam τ) cl)
      (h2Q3MMats (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl) Finset.univ
      (fun i => ∑ β ∈ Finset.univ.filter (fun β =>
        h2Q3MBIdx (o.G.fam τ) cl (o.G.bw τ β) = (h2Q3MRad (h2Q3MDin (o.G.fam τ) cl) i : ℤ)), (1 : ℤ))
      (fun f => (h2Q3MSlots ((o.G.fam τ).U f) ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f)
        ((o.G.fam τ).clsρ cl f) (o.smp τ cl f)).idxOf
        ((p f).val, h2Q3WordCode
          (((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f).rawKey (p f) (o.G.bw τ b f)).1)) = 0 :=
    Finset.sum_eq_zero fun i hi => (hz i hi).elim
  rw [hKr] at hv
  have hmem : b ∈ Finset.univ.filter (fun β => ∀ f,
      ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f).rawKey (p f) (o.G.bw τ β f) =
      ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f).rawKey (p f) (o.G.bw τ b f)) := by
    simp
  have hpos := Finset.card_pos.2 ⟨b, hmem⟩
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hv
  have hc : (0 : ℤ) < _ := Int.natCast_pos.2 hpos
  linarith

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersGrp` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, b2' `owners` / `groups`: the kit, the stage and the composition (proved)

* `h2q3ngrp_kit`: the parts of `FrontierH2_Q3_OwnersGrpParts` with their constants;
* `H2Q3NGKit.driver_spec`: the linked library meets the driver specification;
* `h2q3ngrpStage`: the stage `H2Q3NInc → H2Q3NGrp`;
* `frontierH2Q3N_groups_done : type_of% @frontierH2Q3N_groups`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-- All groups parts with their constants. -/
structure H2Q3NGKit (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) where
  c0 : ℕ
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
  c4 : ℕ
  X0 : H2Q3NGPart 1 (fun A _ => A.sort) (fun _ _ => True) (fun A P => H2Q3NSortSpec c0 A.sort P)
  X1 : H2Q3NGPart 1 (fun A _ => A.gcopy) (fun _ _ => True) (H2Q3NGcopySpec C Q Nb M ε ps c1)
  X2 : H2Q3NGPart 1 (fun A _ => A.gnum) (fun _ _ => True) (H2Q3NGnumSpec c2)
  X3 : H2Q3NGPart 1 (fun A _ => A.rlist) (fun _ _ => True) (H2Q3NRlistSpec c3)
  X4 : H2Q3NGPart 1 (fun A _ => A.driver)
    (fun A P => H2Q3NSortSpec c0 A.sort P ∧ H2Q3NGcopySpec C Q Nb M ε ps c1 A P ∧
      H2Q3NGnumSpec c2 A P ∧ H2Q3NRlistSpec c3 A P)
    (H2Q3NGDriverSpec C Q Nb M ε ps c4)

/-- (proved) The kit from the parts. -/
theorem h2q3ngrp_kit (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) : Nonempty (H2Q3NGKit C Q Nb M ε ps) := by
  obtain ⟨c0, ⟨X0⟩⟩ := h2q3nlib_sort
  obtain ⟨c1, ⟨X1⟩⟩ := h2q3ngrp_g1_gcopy C Q Nb M ε ps
  obtain ⟨c2, ⟨X2⟩⟩ := h2q3ngrp_g2_gnum
  obtain ⟨c3, ⟨X3⟩⟩ := h2q3ngrp_g3_rlist
  obtain ⟨c4, ⟨X4⟩⟩ := h2q3ngrp_g4_driver C Q Nb M ε ps c0 c1 c2 c3
  exact ⟨⟨c0,c1,c2,c3,c4,X0.toNG (fun A => A.sort),X1,X2,X3,X4⟩⟩

namespace H2Q3NGKit

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  (K : H2Q3NGKit C Q Nb M ε ps)

/-- Slot offsets of the five libraries. -/
def o1 : ℕ := K.X0.len
def o2 : ℕ := K.o1+K.X1.len
def o3 : ℕ := K.o2+K.X2.len
def o4 : ℕ := K.o3+K.X3.len

/-- The address record of the library at `base`. -/
def addr (base : ℕ) : H2Q3NGAddr where
  sort := base+K.X0.ent 0
  gcopy := base+K.o1+K.X1.ent 0
  gnum := base+K.o2+K.X2.ent 0
  rlist := base+K.o3+K.X3.ent 0
  driver := base+K.o4+K.X4.ent 0

/-- The linked library at `base`. -/
def lib (base : ℕ) : Program :=
  K.X0.lib (K.addr base) ++ (K.X1.lib (K.addr base) ++ (K.X2.lib (K.addr base) ++
    (K.X3.lib (K.addr base) ++ K.X4.lib (K.addr base))))

/-- (proved) The linked library meets the driver specification. -/
theorem driver_spec {P : Program} {base : ℕ} (h : Installed P base (K.lib base)) :
    H2Q3NGDriverSpec C Q Nb M ε ps K.c4 (K.addr base) P := by
  set A := K.addr base with hA
  unfold lib at h
  obtain ⟨h0, h⟩ := h2Q3S_installed_append h
  obtain ⟨h1, h⟩ := h2Q3S_installed_append h
  obtain ⟨h2, h⟩ := h2Q3S_installed_append h
  obtain ⟨h3, h4⟩ := h2Q3S_installed_append h
  simp only [K.X0.hlen, K.X1.hlen, K.X2.hlen, K.X3.hlen] at h1 h2 h3 h4
  have g0 : H2Q3NSortSpec K.c0 A.sort P := K.X0.spec A P base (fun i => by fin_cases i; rfl)
    h0 trivial
  have g1 : H2Q3NGcopySpec C Q Nb M ε ps K.c1 A P := K.X1.spec A P (base+K.o1)
    (fun i => by fin_cases i; rfl) (h2Q3S_installed_eq (by simp only [o1]) h1) trivial
  have g2 : H2Q3NGnumSpec K.c2 A P := K.X2.spec A P (base+K.o2)
    (fun i => by fin_cases i; rfl) (h2Q3S_installed_eq (by simp only [o1, o2]; omega) h2) trivial
  have g3 : H2Q3NRlistSpec K.c3 A P := K.X3.spec A P (base+K.o3)
    (fun i => by fin_cases i; rfl) (h2Q3S_installed_eq (by simp only [o1, o2, o3]; omega) h3)
    trivial
  exact K.X4.spec A P (base+K.o4) (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o1, o2, o3, o4]; omega) h4) ⟨g0, g1, g2, g3⟩

end H2Q3NGKit

/-! ## The groups stage -/

set_option maxHeartbeats 4000000 in
/-- (proved) The groups stage from the kit, the regular-set cost and the caps. -/
def h2q3ngrpStage (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)
    (K : H2Q3NGKit C Q Nb M ε ps) (K₁ N s k : ℕ)
    (hcost : ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (kk : H2Q3NIObj C x hp), kk.Rec Q Nb M ε ps lim hn source plan b hb mem live →
      h2Regular N (foldedScratchOracleTask.pars x) →
      h2Q3NGrpWork kk ≤ K₁*(h2Env (foldedScratchOracleTask.pars x)+1))
    (hcap : ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (kk : H2Q3NIObj C x hp), kk.Rec Q Nb M ε ps lim hn source plan b hb mem live →
      h2Q3NGrpWork kk ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      h2Q3NGrpCells kk ≤ polyBound s k (foldedScratchOracleTask.pars x)) :
    H2QStage (H2Q3NInc C Q Nb M ε ps) (H2Q3NGrp C Q Nb M ε ps) where
  lib := K.lib
  entry := K.o4+K.X4.ent 0
  K := K.c4*(K₁+1)
  N := N
  g pars := K.c4*(polyBound s k pars+1)
  need pars := ⟨polyBound (s+7) k pars, polyBound (s+7) k pars, 8⟩
  need_poly := ⟨s+7, k, fun pars => ⟨le_rfl, le_rfl, by
    show 8 ≤ polyBound (s+7) k pars
    have := h2Q3S_polyBound_ge (s+7) k pars
    have h7 : 2^7 ≤ 2^(s+7) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega⟩⟩
  spec base P hInst lim d x _ hp hn source plan b hb mem live r fr hPre hNeed := by
    obtain ⟨kk, rfl, rfl, hRec⟩ := h2q3ngrp_inc_iff.mp hPre
    obtain ⟨hWk, hCl⟩ := hcap lim x hp hn source plan b hb mem live kk hRec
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
    obtain ⟨body,hbody,out,t,live',r',ht,hexec,hret,hfr,hcells,hrec,hlive,hkeep,hVals⟩ :=
      K.driver_spec hInst lim d x hp hn source plan b hb mem live kk hRec hstd (by omega)
        (by have := hCl.trans hle; omega)
    have hc2 := hCl.trans hle
    refine ⟨body, ?_, out, t, live', r', r'+5, ?_, hexec, hret, hfr, by omega,
      (show r'+5 ≤ kk.fr₂+polyBound (s+7) k pars by omega), hrec, hlive, hkeep, hVals⟩
    · simpa [H2Q3NGKit.addr, Nat.add_assoc] using hbody
    · unfold h2Clock
      split_ifs with hRg
      · have hWk' : h2Q3NGrpWork kk ≤ K₁*(h2Env pars+1) :=
          hcost lim x hp hn source plan b hb mem live kk hRec hRg
        have h2 := Nat.mul_le_mul_left K.c4 (Nat.add_le_add_right hWk' 1)
        rw [Nat.add_zero]
        have h4 : K.c4*(K₁*(h2Env pars+1)+1) ≤ K.c4*(K₁+1)*(h2Env pars+1) := by
          rw [Nat.mul_assoc]; apply Nat.mul_le_mul_left; nlinarith
        omega
      · beta_reduce
        have h2 := Nat.mul_le_mul_left K.c4 (Nat.add_le_add_right hWk 1)
        have h3 := Nat.le_add_left (K.c4*(polyBound s k pars+1)) (K.c4*(K₁+1)*(h2Env pars+1))
        omega

/-- (groups, proved from the parts) -/
theorem frontierH2Q3N_groups_done : type_of% @frontierH2Q3N_groups :=
  fun C Q Nb M ε ps hH => by
  obtain ⟨K₁, N, hcost⟩ := h2q3ngrp_cost C Q Nb M ε ps hH
  obtain ⟨s, k, hcap⟩ := h2q3ngrp_caps C Q Nb M ε ps
  obtain ⟨K⟩ := h2q3ngrp_kit C Q Nb M ε ps
  exact ⟨h2q3ngrpStage C Q Nb M ε ps K K₁ N s k hcost hcap⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierH2Q3N_groups_done

end

/-! ### merged from `FrontierH2_Q3_OwnersGrpKDrvE` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `groups`, G4 `driver`: the tail (layout, four calls, record)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The part of the body after the `gcopy` call. -/
def h2q3ngkDrvTail (A : H2Q3NGAddr) : Stmt :=
  h2q3ngkDrvLay ;; .call A.sort [v 14, v 15, v 2, v 16] 24 ;;
  .call A.gnum [v 2, v 14, v 13, v 17, v 18] 23 ;; .call A.sort [v 14, k 2, v 18, v 19] 24 ;;
  .call A.rlist [v 18, v 14, v 10, v 20, v 21] 24 ;; h2q3ngkDrvRec

theorem h2q3ngkDrvBody_eq (A : H2Q3NGAddr) :
    h2q3ngkDrvBody A = (h2q3ngkDrvRd ;; .call A.gcopy [v 1, v 2] 14 ;; h2q3ngkDrvTail A) := rfl

/-- What the tail leaves behind. -/
def h2q3ngkMidPost {n : ℕ} (ie : Fin n → List (List ℤ)) (w a r₀ gdT rOff lp rc : ℕ)
    (μ : ℕ → ℤ) (L : Set ℤ) (σ' : State) (r' : Set ℤ) : Prop :=
  σ'.loc 0 = rc ∧ (∀ y, y < a → σ'.mem y = μ y) ∧ L ⊆ r' ∧
  Seg σ'.mem gdT (h2Q3NDist w (h2q3ngkItems ie)).flatten ∧
  (∀ z : Fin n, Seg σ'.mem (rOff+2*z.val)
    [((lp+(((h2Q3NSorted (h2q3ngkItems ie)).map (h2Q3NPair w (h2q3ngkItems ie))).filter
        fun p => decide (p.getD 0 0 < (z.val : ℤ))).length : ℕ) : ℤ),
      ((h2Q3NRl (h2q3ngkSp (w := w) ie) z.val).length : ℤ)]) ∧
  Seg σ'.mem lp ((h2q3ngkSp (w := w) ie).map fun p => p.getD 1 0) ∧
  oracleLightDenseSpan r' (gdT : ℤ) (((h2Q3NDist w (h2q3ngkItems ie)).length * w : ℕ) : ℤ) ∧
  oracleLightDenseSpan r' (rOff : ℤ) ((2*n : ℕ) : ℤ) ∧
  oracleLightDenseSpan r' (lp : ℤ) (((h2q3ngkItems ie).length : ℕ) : ℤ) ∧
  oracleLightDenseSpan r' (rc : ℤ) 5 ∧ σ'.mem rc = ((rc+5 : ℕ) : ℤ) ∧ σ'.mem (rc+1) = r₀ ∧
  σ'.mem (rc+2) = (((h2Q3NDist w (h2q3ngkItems ie)).length : ℕ) : ℤ) ∧ σ'.mem (rc+3) = gdT ∧
  σ'.mem (rc+4) = rOff ∧ ((rc : ℕ) : ℤ) ∈ r'

theorem ngk_args_ok {lim : Limits} {σ : State} {L : Set ℤ} (hc : 100 ≤ lim.word) {args : List Expr}
    (h : ∀ e ∈ args, (∃ i, e = v i) ∨ e = k 2) :
    (∀ e ∈ args, e.Safe lim σ) ∧ (∀ e ∈ args, OracleNativeExpressionReads σ L e) := by
  constructor
  · intro e he
    rcases h e he with ⟨i, rfl⟩ | rfl
    · simp [Expr.Safe]
    · simp [Expr.Safe]; omega
  · intro e he
    rcases h e he with ⟨i, rfl⟩ | rfl
    · exact reads_reg (by simp [oracleNativeRegisterExpr])
    · exact reads_reg (by simp [oracleNativeRegisterExpr])

set_option hygiene false in
local macro "ngkDrvOmega" : tactic =>
  `(tactic| first
    | (clear * - hsp' hM1 hM2 hgd hro hlp hrc hpr hws2 hr0 hm hw hc hE; omega)
    | omega)

set_option maxHeartbeats 8000000 in
theorem h2q3ngkDrvMid {lim : Limits} {P : Program} {d : ℕ} {A : H2Q3NGAddr}
    {c0 c2 c3 n w a r₀ m M1 M2 gdT rOff lp rc : ℕ} (ie : Fin n → List (List ℤ))
    {σ : State} {L : Set ℤ} (hS : Std lim) (hd : d+3 ≤ lim.depth)
    (hSort : H2Q3NSortSpec c0 A.sort P) (hGn : H2Q3NGnumSpec c2 A P)
    (hRl : H2Q3NRlistSpec c3 A P) (hl : ∀ z, ∀ e ∈ ie z, e.length = w)
    (hm : (h2q3ngkItems ie).length = m) (hM1 : M1 = m*(w+1)) (hM2 : M2 = m*w)
    (hgd : gdT = a+M1+M1) (hro : rOff = a+M1+M1+M2+m+m+m+m) (hlp : lp = rOff+n+n)
    (hrc : rc = lp+m) (h2 : σ.loc 2 = a) (h3 : σ.loc 3 = r₀) (h10 : σ.loc 10 = n)
    (h13 : σ.loc 13 = (w : ℤ)) (h14 : σ.loc 14 = m)
    (hsp : a+(m+1)*(3*w+7)+2*n+5 ≤ lim.space) (hr0 : r₀ ≤ a)
    (hseg : Seg σ.mem a (h2q3ngkItems ie).flatten)
    (hdense : oracleLightDenseSpan L (a : ℤ) ((m*(w+1) : ℕ) : ℤ)) :
    IEnds lim P d (h2q3ngkDrvTail A) σ L
      (100 + ((c0*((m+1)*(Nat.log 2 m+1)*(w+1+1)) + 20) + ((c2*((m+1)*(w+1)) + 20) +
        ((c0*((m+1)*(Nat.log 2 m+1)*(2+1)) + 20) + ((c3*(m+n+1) + 20) + 100)))))
      (h2q3ngkMidPost ie w a r₀ gdT rOff lp rc σ.mem L) := by
  have hw := hS.space_le
  have hc := hS.const_le
  have hE : (m+1)*(3*w+7) = M1+M1+M2+m+m+m+m+m+(3*w+7) := by subst hM1 hM2; ring
  have hIT := h2q3ngkItems_len ie hl
  obtain ⟨pr, hpr⟩ : ∃ pr, pr = gdT+M2 := ⟨_, rfl⟩
  obtain ⟨ws2, hws2⟩ : ∃ ws2, ws2 = pr+m+m := ⟨_, rfl⟩
  have hsp' := hsp
  rw [hE] at hsp'
  unfold h2q3ngkDrvTail
  refine IEnds.ngkSeq 100 _ (h2q3ngkDrvLay_run hS h2 h10 h13 h14 hsp) ?_
  rintro σ1 r1 ⟨f1, fm, fr, l15, l16, l17, l18, l19, l20, l21, l22⟩
  subst r1
  have e16 : σ1.loc 16 = ((a+M1 : ℕ) : ℤ) := by rw [l16, hM1]
  have e17 : σ1.loc 17 = (gdT : ℤ) := by rw [l17]; norm_cast; ngkDrvOmega
  have e18 : σ1.loc 18 = (pr : ℤ) := by rw [l18]; norm_cast; ngkDrvOmega
  have e19 : σ1.loc 19 = (ws2 : ℤ) := by rw [l19]; norm_cast; ngkDrvOmega
  have e20 : σ1.loc 20 = (rOff : ℤ) := by rw [l20]; norm_cast; ngkDrvOmega
  have e21 : σ1.loc 21 = (lp : ℤ) := by rw [l21]; norm_cast; ngkDrvOmega
  have e22 : σ1.loc 22 = (rc : ℤ) := by rw [l22]; norm_cast; ngkDrvOmega
  have g2 : σ1.loc 2 = a := by rw [f1 2 (by ngkDrvOmega), h2]
  have g3 : σ1.loc 3 = r₀ := by rw [f1 3 (by ngkDrvOmega), h3]
  have g10 : σ1.loc 10 = n := by rw [f1 10 (by ngkDrvOmega), h10]
  have g13 : σ1.loc 13 = (w : ℤ) := by rw [f1 13 (by ngkDrvOmega), h13]
  have g14 : σ1.loc 14 = m := by rw [f1 14 (by ngkDrvOmega), h14]
  have hrowsL := fun row (h : row ∈ h2q3ngkItems ie) => hIT row h
  have hpl : ((h2Q3NSorted (h2q3ngkItems ie)).map (h2Q3NPair w (h2q3ngkItems ie))).length = m := by
    rw [List.length_map, h2q3ngk_sorted_length, hm]
  have hslen : (h2Q3NSorted (h2q3ngkItems ie)).length = m := by rw [h2q3ngk_sorted_length, hm]
  -- sort 1
  have hp1 := hSort lim (d+1) m (w+1) a (a+M1) (h2q3ngkItems ie) σ.mem L hS (by ngkDrvOmega) (by ngkDrvOmega)
    hm hrowsL hseg (by simpa using hdense) (by ngkDrvOmega) (by ngkDrvOmega)
    (le_trans (by exact_mod_cast (show m*(w+1) ≤ lim.space by ngkDrvOmega)) hw)
  obtain ⟨sf1, rd1⟩ := ngk_args_ok (σ := σ1) (L := L) hc (args := [v 14, v 15, v 2, v 16]) (by simp)
  refine IEnds.ngkCall (c0*((m+1)*(Nat.log 2 m+1)*(w+1+1)) + 20) _
    (vals := [(m : ℤ), ((w+1 : ℕ) : ℤ), (a : ℤ), ((a+M1 : ℕ) : ℤ)])
    (by rw [fm]; exact hp1) sf1 (by simp [Expr.val, l15, e16, g2, g14]) rd1
    (by ngkDrvOmega) (by simp [Expr.cost]; ngkDrvOmega) ?_
  rintro ret μ2 r2 ⟨hso1, hsub1, hden1, hseg1⟩
  have hword : ∀ N : ℕ, N ≤ lim.space → (N : ℤ) ≤ lim.word := fun N h => le_trans (by exact_mod_cast h) hw
  have hden1' : oracleLightDenseSpan r2 (a : ℤ) (((m*(w+1) : ℕ)) : ℤ) := by simpa using hden1
  -- gnum
  have hp3 := hGn lim (d+1) m w a gdT pr (h2q3ngkItems ie) μ2 r2 hS (by ngkDrvOmega) hm hrowsL hseg1
    (by simpa using hden1) (by ngkDrvOmega) (by ngkDrvOmega) (by ngkDrvOmega) (hword _ (by ngkDrvOmega))
  obtain ⟨sf3, rd3⟩ := ngk_args_ok (σ := ⟨Function.update σ1.loc 24 ret, μ2⟩) (L := r2) hc
    (args := [v 2, v 14, v 13, v 17, v 18]) (by simp)
  refine IEnds.ngkCall (c2*((m+1)*(w+1)) + 20) _
    (vals := [(a : ℤ), (m : ℤ), (w : ℤ), (gdT : ℤ), (pr : ℤ)])
    hp3 sf3 (by simp [Expr.val, Function.update_apply, g2, g14, g13, e17, e18]) rd3
    (by ngkDrvOmega) (by simp [Expr.cost]; ngkDrvOmega) ?_
  rintro ret3 μ3 r3 ⟨hret3, hso3, hsub3, hdenG, hsegG, hdenP, hsegP⟩
  -- sort 2
  have hrows2 : ∀ row ∈ (h2Q3NSorted (h2q3ngkItems ie)).map (h2Q3NPair w (h2q3ngkItems ie)),
      row.length = 2 := by
    intro row hr
    simp only [List.mem_map] at hr
    obtain ⟨x, -, rfl⟩ := hr
    simp [h2Q3NPair]
  have hp4 := hSort lim (d+1) m 2 pr ws2 ((h2Q3NSorted (h2q3ngkItems ie)).map
    (h2Q3NPair w (h2q3ngkItems ie))) μ3 r3 hS (by ngkDrvOmega) (by ngkDrvOmega) hpl hrows2 hsegP
    (by simpa [mul_comm] using hdenP) (by ngkDrvOmega) (by ngkDrvOmega) (hword _ (by ngkDrvOmega))
  obtain ⟨sf4, rd4⟩ := ngk_args_ok
    (σ := ⟨Function.update (Function.update σ1.loc 24 ret) 23 ret3, μ3⟩) (L := r3) hc
    (args := [v 14, k 2, v 18, v 19]) (by simp)
  refine IEnds.ngkCall (c0*((m+1)*(Nat.log 2 m+1)*(2+1)) + 20) _
    (vals := [(m : ℤ), (2 : ℤ), (pr : ℤ), (ws2 : ℤ)])
    hp4 sf4 (by simp [Expr.val, Function.update_apply, g14, e18, e19]) rd4
    (by ngkDrvOmega) (by simp [Expr.cost]; ngkDrvOmega) ?_
  rintro ret4 μ4 r4 ⟨hso4, hsub4, hden4, hseg4⟩
  -- rlist
  have hp5 := hRl lim (d+1) m n pr rOff lp ((h2Q3NSorted (h2q3ngkItems ie)).map
    (h2Q3NPair w (h2q3ngkItems ie))) μ4 r4 hS (by ngkDrvOmega) hpl
    (fun p hp => h2q3ngk_pairs_first ie hl p hp) hseg4 (by simpa [mul_comm] using hden4)
    (by ngkDrvOmega) (by ngkDrvOmega) (by ngkDrvOmega) (hword _ (by ngkDrvOmega))
  obtain ⟨sf5, rd5⟩ := ngk_args_ok
    (σ := ⟨Function.update (Function.update (Function.update σ1.loc 24 ret) 23 ret3) 24 ret4, μ4⟩)
    (L := r4) hc (args := [v 18, v 14, v 10, v 20, v 21]) (by simp)
  refine IEnds.ngkCall (c3*(m+n+1) + 20) _
    (vals := [(pr : ℤ), (m : ℤ), (n : ℤ), (rOff : ℤ), (lp : ℤ)])
    hp5 sf5 (by simp [Expr.val, Function.update_apply, g14, g10, e18, e20, e21]) rd5
    (by ngkDrvOmega) (by simp [Expr.cost]; ngkDrvOmega) ?_
  rintro ret5 μ5 r5 ⟨hso5, hsub5, hden5R, hden5L, hseg5L, hseg5Z⟩
  -- the record
  have hng : ((h2Q3NDist w (h2q3ngkItems ie)).length) ≤ m := by
    have := h2q3ngk_dist_le w (h2q3ngkItems ie); ngkDrvOmega
  refine IEnds.mono (h2q3ngkDrvRec_run (rc := rc) (r₀ := r₀)
    (ng := (h2Q3NDist w (h2q3ngkItems ie)).length) (gdT := gdT) (rOff := rOff) hS
    (by simp [Function.update_apply, e22]) (by simp [Function.update_apply, g3])
    (by simp [Function.update_apply, hret3]) (by simp [Function.update_apply, e17])
    (by simp [Function.update_apply, e20]) (by ngkDrvOmega)
    (by simp only [max_le_iff]; ngkDrvOmega)) le_rfl ?_
  rintro σ6 r6 ⟨l0, hfr, m0, m1, m2, m3, m4, hsub6, hmem6⟩
  have hflat := h2q3ngk_flat_length (c := w) (h2Q3NDist w (h2q3ngkItems ie))
    (fun b hb => h2q3ngk_dist_len ie hl b hb)
  have hflat' : (h2Q3NDist w (h2q3ngkItems ie)).flatten.length ≤ M2 := by
    rw [hflat, hM2]; exact Nat.mul_le_mul_right _ hng
  obtain ⟨F1, F2, F3, F4, F5, F6⟩ : gdT ≤ pr ∧ pr ≤ ws2 ∧ ws2 ≤ rOff ∧ rOff ≤ lp ∧ lp ≤ rc ∧
      a ≤ gdT := by ngkDrvOmega
  have hSp : (h2q3ngkSp (w := w) ie).length = m := by
    unfold h2q3ngkSp; rw [h2q3ngk_sorted_length, hpl]
  have c53 : ∀ y, y < pr → σ6.mem y = μ3 y := by
    intro y hy
    rw [hfr y (Or.inl (hy.trans_le (F2.trans (F3.trans (F4.trans F5)))))]
    show μ5 y = μ3 y
    rw [hso5 y ⟨Or.inl (hy.trans_le (F2.trans F3)), Or.inl (hy.trans_le (F2.trans (F3.trans F4)))⟩,
      hso4 y ⟨Or.inl hy, Or.inl (hy.trans_le F2)⟩]
  have c56 : ∀ y, y < rc → σ6.mem y = μ5 y := fun y hy => hfr y (Or.inl hy)
  have hsub : L ⊆ r6 := hsub1.trans (hsub3.trans (hsub4.trans (hsub5.trans hsub6)))
  have hsub3' : r3 ⊆ r6 := hsub4.trans (hsub5.trans hsub6)
  have hsub5' : r5 ⊆ r6 := hsub6
  refine ⟨l0, ?_, hsub, ?_, ?_, ?_, ?_, ?_, ?_, ?_, m0, m1, m2, m3, m4, ?_⟩
  · intro y hy
    have hya : y < a+M1 := hy.trans_le (Nat.le_add_right _ _)
    rw [c53 y (hy.trans_le (F6.trans F1)), hso3 y ⟨Or.inl (hy.trans_le F6), Or.inl (hy.trans_le (F6.trans F1))⟩,
      hso1 y ⟨Or.inl hy, Or.inl hya⟩]
  · exact h2q3ngk_seg_tr hsegG fun y h1 h2 => by
      rw [c53 y (by clear * - h2 hflat' hpr; omega)]
  · intro z
    have hz := z.2
    have := hseg5Z z.val hz
    exact h2q3ngk_seg_tr this fun y h1 h2 => by
      simp at h2
      rw [c56 y (by clear * - h2 hz hlp hrc; omega)]
  · exact h2q3ngk_seg_tr hseg5L fun y h1 h2 => by
      simp [hSp] at h2
      rw [c56 y (by clear * - h2 hrc; omega)]
  · exact h2q3ngk_dense_mono (by simpa using hdenG) hsub3'
  · exact h2q3ngk_dense_mono (by simpa using hden5R) hsub5'
  · rw [hm]; exact h2q3ngk_dense_mono hden5L hsub5'
  · intro i h0 hi
    obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have := hmem6 j (by ngkDrvOmega)
    simpa using this
  · simpa using hmem6 0 (by ngkDrvOmega)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersGrpKDrvG` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `groups`, G4 `driver`: the groups record from the tail's memory facts
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

set_option maxHeartbeats 8000000 in
theorem h2q3ngkDrv_fin {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem μ1 : ℕ → ℤ} {live r1 r' : Set ℤ}
    (k : H2Q3NIObj C x hp) {σ' : State} {gdT rOff lp rc M1 M2 : ℕ}
    (hRec : k.Rec Q Nb M ε ps lim hn source plan b hb mem live)
    (hso : ∀ y, y < k.fr₂ → μ1 y = mem y) (hsub : live ⊆ r1)
    (hM1 : M1 = k.m*(3+2*k.o.F+1)) (hM2 : M2 = k.m*(3+2*k.o.F))
    (hgd : gdT = k.fr₂+M1+M1) (hro : rOff = k.fr₂+M1+M1+M2+k.m+k.m+k.m+k.m)
    (hlp : lp = rOff+h2QReqs x hp+h2QReqs x hp) (hrc : rc = lp+k.m)
    (hroom : k.fr₂+h2Q3NGrpCells k ≤ lim.space)
    (hpost : h2q3ngkMidPost k.ie (3+2*k.o.F) k.fr₂ k.o.r₀ gdT rOff lp rc μ1 r1 σ' r') :
    k.fr₂ ≤ rc ∧ rc+5 ≤ k.fr₂+h2Q3NGrpCells k ∧ (∀ z < k.fr₂, σ'.mem z = mem z) ∧
      H2Q3NGrp C Q Nb M ε ps lim x hp hn source plan b hb σ'.mem r' rc (rc+5) := by
  obtain ⟨l0, hbelow, hsubL, A1, A3, A5, dgd, dro, dlp, drc, m0, m1, m2, m3, m4, hrcm⟩ := hpost
  have hRec' := hRec
  obtain ⟨hRo, hr1, hSeg, hDense, hr1fr, hSIn, htab, hsum⟩ := hRec'
  have hE : M1+M1+M2+k.m+k.m+k.m+k.m+k.m = k.m*(6*k.o.F+16) := by
    subst hM1 hM2; ring
  have hcells : h2Q3NGrpCells k = 5+2*h2QReqs x hp+(k.m+1)*(6*k.o.F+16)+16 := rfl
  have hE6 : (k.m+1)*(6*k.o.F+16) = k.m*(6*k.o.F+16)+(6*k.o.F+16) := by ring
  have hlen : (h2q3ngkItems k.ie).length = k.m := h2q3ngkItems_length k.ie
  have hng : (h2Q3NDist (3+2*k.o.F) (h2q3ngkItems k.ie)).length ≤ k.m := by
    have := h2q3ngk_dist_le (3+2*k.o.F) (h2q3ngkItems k.ie); omega
  have hngw : (h2Q3NDist (3+2*k.o.F) (h2q3ngkItems k.ie)).length*(3+2*k.o.F) ≤ M2 := by
    rw [hM2]; exact Nat.mul_le_mul_right _ hng
  have hl : ∀ z, ∀ e ∈ k.ie z, e.length = 3+2*k.o.F := fun z e he => (htab z).2.2.2.1 e he
  have hnd : ∀ z, (k.ie z).Nodup := fun z => (htab z).2.2.2.2.1
  have hie : ∀ z e, e ∈ k.ie z ↔ h2Q3NRte k.o z e := fun z e => (htab z).2.2.2.2.2 e
  have hr0 : k.o.fr₀ ≤ k.r₂ := hr1
  have hr2 := hr1fr
  have hbase : ∀ z < k.fr₂, σ'.mem z = mem z := fun z hz => by rw [hbelow z hz, hso z hz]
  refine ⟨by omega, by omega, hbase, ?_⟩
  obtain ⟨gd, rl, rPtr, hgd1, hgd2, hgd3, hz, hsur, hsum'⟩ := h2q3ngk_grp_sem k.ie hl hnd
    (fun z e => h2Q3NRte k.o z e) hie (polyBound 64 32 [x.n]) hsum σ'.mem r' rc gdT rOff lp A1 A3 A5
    dlp (by omega)
  have hRecO := h2q3ngk_rec_frame k.o hRec.1 (fun z hz => hbase z (by omega)) (hsub.trans hsubL)
  refine ⟨k.o, _, gdT, rOff, gd, rl, rPtr, hRecO, by omega, ?_, drc, le_refl _,
    ⟨Nat.zero_le _, by omega, dgd⟩, hgd1, hgd2, hgd3, ⟨Nat.zero_le _, by omega, dro⟩, hz, hsur, hsum'⟩
  intro i hi
  simp at hi
  interval_cases i <;> simp [m0, m1, m2, m3, m4]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersGrpKDrvF` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `groups`, G4 `driver`: the driver specification
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

set_option maxHeartbeats 8000000 in
/-- The driver: the read block, `gcopy`, and the tail. -/
theorem h2q3ngkDrv_key (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (A : H2Q3NGAddr) (P : Program) (c0 c1 c2 c3 : ℕ)
    (h0 : H2Q3NSortSpec c0 A.sort P) (h1 : H2Q3NGcopySpec C Q Nb M ε ps c1 A P)
    (h2 : H2Q3NGnumSpec c2 A P) (h3 : H2Q3NRlistSpec c3 A P)
    (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem : ℕ → ℤ) (live : Set ℤ) (k : H2Q3NIObj C x hp)
    (hRec : k.Rec Q Nb M ε ps lim hn source plan b hb mem live) (hS : Std lim)
    (hd : d+4 ≤ lim.depth) (hroom : k.fr₂+h2Q3NGrpCells k ≤ lim.space) :
    IEnds lim P d (h2q3ngkDrvBody A) ⟨frame [(b : ℤ),(k.r₂ : ℤ),(k.fr₂ : ℤ)], mem⟩ live
      (200 + ((c1*((k.m+1)*(2*k.o.F+5)+h2QReqs x hp) + 20) + (100 + ((c0*((k.m+1)*(Nat.log 2 k.m+1)*(2*k.o.F+5)) + 20) +
        ((c2*((k.m+1)*(2*k.o.F+4)) + 20) + ((c0*((k.m+1)*(Nat.log 2 k.m+1)*(2+1)) + 20) +
        ((c3*(k.m+h2QReqs x hp+1) + 20) + 100)))))))
      (fun σ' r' => ∃ rc : ℕ, σ'.loc 0 = rc ∧ k.fr₂ ≤ rc ∧ rc+5 ≤ k.fr₂+h2Q3NGrpCells k ∧
        σ'.mem rc = ((rc+5 : ℕ) : ℤ) ∧ ((rc : ℕ) : ℤ) ∈ r' ∧ (∀ z < k.fr₂, σ'.mem z = mem z) ∧
        H2Q3NGrp C Q Nb M ε ps lim x hp hn source plan b hb σ'.mem r' rc (rc+5)) := by
  have hE : H2Q3NIEnv C Q Nb M ε ps lim k mem live := ⟨hn, source, plan, b, hb, hRec⟩
  obtain ⟨rd, ra, ctx, geo, hrd, lrd, hra, lra, hgeo, lgeo, hctx, lctx, hreq, l9, l10, hF, lF,
    b1, b2, b3, b4⟩ := h2q3ngk_facts k hE
  obtain ⟨t1, t2, lt1, lt2, hinc, hfr2, htab, hlen, hsrc, hr7⟩ := h2q3ngk_gc_tab k hE
  have hW := hS.space_le
  have hc := hS.const_le
  have hroom' := hroom
  unfold h2Q3NGrpCells at hroom'
  have hE6 : (k.m+1)*(6*k.o.F+16) = k.m*(6*k.o.F+16)+(6*k.o.F+16) := by ring
  have hFw : 2*k.o.F+3 ≤ lim.space := by omega
  have hreqsW : 2*h2QReqs x hp ≤ lim.space := by omega
  rw [h2q3ngkDrvBody_eq]
  refine IEnds.ngkSeq 200 _ (h2q3ngkDrvRd_run (fr₂ := k.fr₂) (σ := ⟨frame [(b : ℤ),(k.r₂ : ℤ),(k.fr₂ : ℤ)], mem⟩)
    (r := live) hS (by simp [frame]) t1 lt1 hrd lrd hra lra hgeo lgeo hctx lctx hreq l9 l10 hF lF
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hFw
    (le_trans (by exact_mod_cast (show h2QReqs x hp ≤ lim.space by omega)) hW)) ?_
  rintro σ1 r1 ⟨f1, fm, fr, g3, g10, g13⟩
  subst r1
  have f1' : ∀ x, (x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 4 ∨ 14 ≤ x) →
      σ1.loc x = (frame [(b : ℤ),(k.r₂ : ℤ),(k.fr₂ : ℤ)]) x := fun x hx => f1 x (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have q1 : σ1.loc 1 = k.r₂ := by rw [f1' 1 (by omega)]; simp [frame]
  have q2 : σ1.loc 2 = k.fr₂ := by rw [f1' 2 (by omega)]; simp [frame]
  obtain ⟨sf, rd⟩ := ngk_args_ok (σ := σ1) (L := live) hc (args := [v 1, v 2]) (by simp)
  have hp1 := h1 lim (d+1) k mem live k.fr₂ hE hS (by omega) (le_refl _) (by nlinarith)
  refine IEnds.ngkCall (c1*((k.m+1)*(2*k.o.F+5)+h2QReqs x hp) + 20) _
    (vals := [(k.r₂ : ℤ), (k.fr₂ : ℤ)]) (by rw [fm]; exact hp1) sf
    (by simp [Expr.val, q1, q2]) rd (by omega) (by simp [Expr.cost] <;> omega) ?_
  rintro ret μ1 r1 ⟨hret, hso, hsub, hden, hseg⟩
  obtain ⟨M1, hM1⟩ : ∃ M1, M1 = k.m*(3+2*k.o.F+1) := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M2, M2 = k.m*(3+2*k.o.F) := ⟨_, rfl⟩
  obtain ⟨gdT, hgd⟩ : ∃ g, g = k.fr₂+M1+M1 := ⟨_, rfl⟩
  obtain ⟨rOff, hro⟩ : ∃ g, g = k.fr₂+M1+M1+M2+k.m+k.m+k.m+k.m := ⟨_, rfl⟩
  obtain ⟨lp, hlp⟩ : ∃ g, g = rOff+h2QReqs x hp+h2QReqs x hp := ⟨_, rfl⟩
  obtain ⟨rc, hrc⟩ : ∃ g, g = lp+k.m := ⟨_, rfl⟩
  have hlenI : (h2q3ngkItems k.ie).length = k.m := h2q3ngkItems_length k.ie
  have hl : ∀ z, ∀ e ∈ k.ie z, e.length = 3+2*k.o.F := fun z e he => hRec.2.2.2.2.2.2.1 z |>.2.2.2.1 e he
  have hdense : oracleLightDenseSpan r1 (k.fr₂ : ℤ) ((k.m*(3+2*k.o.F+1) : ℕ) : ℤ) := by
    have : ((k.m*(3+2*k.o.F+1) : ℕ) : ℤ) = (k.m : ℤ)*(4+2*k.o.F) := by push_cast; ring
    rw [this]; exact hden
  have hspm : k.fr₂+(k.m+1)*(3*(3+2*k.o.F)+7)+2*h2QReqs x hp+5 ≤ lim.space := by
    have : (k.m+1)*(3*(3+2*k.o.F)+7) = (k.m+1)*(6*k.o.F+16) := by ring
    omega
  have hmid := h2q3ngkDrvMid (lim := lim) (P := P) (d := d) (A := A) (c0 := c0) (c2 := c2) (c3 := c3)
    (n := h2QReqs x hp) (w := 3+2*k.o.F) (a := k.fr₂) (r₀ := k.o.r₀) (m := k.m) (M1 := M1) (M2 := M2)
    (gdT := gdT) (rOff := rOff) (lp := lp) (rc := rc) k.ie
    (σ := ⟨Function.update σ1.loc 14 ret, μ1⟩) (L := r1) hS (by omega) h0 h2 h3 hl hlenI hM1 hM2 hgd hro hlp hrc
    (by simp [Function.update_apply, q2]) (by simp [Function.update_apply, g3])
    (by simp [Function.update_apply, g10]) (by simp [Function.update_apply, g13]; omega)
    (by simp [Function.update_apply, hret]) hspm (by omega) hseg hdense
  refine hmid.mono ?_ ?_
  · simp only [show 3+2*k.o.F+1+1 = 2*k.o.F+5 from by omega, show 3+2*k.o.F+1 = 2*k.o.F+4 from by omega]
    exact le_rfl
  · intro σ' r' hpost
    obtain ⟨hf1, hf2, hf3, hf4⟩ := h2q3ngkDrv_fin k hRec (fun y hy => hso y (Or.inl hy)) hsub hM1 hM2 hgd hro hlp hrc
      hroom hpost
    exact ⟨rc, hpost.1, hf1, hf2, hpost.2.2.2.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hf3, hf4⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersGrpKDrvH` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `groups`, G4 `driver`: the specification, the part and `_done`
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3ngkDrv_spec (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (A : H2Q3NGAddr) (P : Program) (c0 c1 c2 c3 : ℕ)
    (hP : P[A.driver]? = some (h2q3ngkDrvBody A))
    (h0 : H2Q3NSortSpec c0 A.sort P) (h1 : H2Q3NGcopySpec C Q Nb M ε ps c1 A P)
    (h2 : H2Q3NGnumSpec c2 A P) (h3 : H2Q3NRlistSpec c3 A P) :
    H2Q3NGDriverSpec C Q Nb M ε ps (2*c0+c1+c2+c3+700) A P := by
  intro lim d x _ hp hn source plan b hb mem live k hRec hS hd hroom
  refine ⟨h2q3ngkDrvBody A, hP, ?_⟩
  have key := h2q3ngkDrv_key C Q Nb M ε ps A P c0 c1 c2 c3 h0 h1 h2 h3 lim d hn source plan b hb mem
    live k hRec hS hd hroom
  have hc := h2q3ngk_drv_cost c0 c1 c2 c3 k.m k.o.F (h2QReqs x hp)
  have hT : 200 + ((c1*((k.m+1)*(2*k.o.F+5)+h2QReqs x hp) + 20) + (100 + ((c0*((k.m+1)*(Nat.log 2 k.m+1)*(2*k.o.F+5)) + 20) +
        ((c2*((k.m+1)*(2*k.o.F+4)) + 20) + ((c0*((k.m+1)*(Nat.log 2 k.m+1)*3) + 20) +
        ((c3*(k.m+h2QReqs x hp+1) + 20) + 100)))))) ≤
      (2*c0+c1+c2+c3+700)*(h2Q3NGrpWork k+1) := by
    unfold h2Q3NGrpWork
    omega
  obtain ⟨σ', t, r', he, ht, rc, l0, hf1, hf2, hm0, hlive, hbase, hgrp⟩ := key
  exact ⟨σ', t, r', rc, ht.trans hT, he, l0, hf1, hf2, hm0, hlive, hbase, hgrp⟩

def h2q3ngkDrvPart (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (c0 c1 c2 c3 : ℕ) : H2Q3NGPart 1 (fun A _ => A.driver)
    (fun A P => H2Q3NSortSpec c0 A.sort P ∧ H2Q3NGcopySpec C Q Nb M ε ps c1 A P ∧
      H2Q3NGnumSpec c2 A P ∧ H2Q3NRlistSpec c3 A P)
    (H2Q3NGDriverSpec C Q Nb M ε ps (2*c0+c1+c2+c3+700)) where
  lib A := [h2q3ngkDrvBody A]
  len := 1
  hlen _ := rfl
  ent := ![0]
  spec := by
    intro A P base hown hinst hneed
    have hA : A.driver = base := by simpa using hown 0
    have hP : P[A.driver]? = some (h2q3ngkDrvBody A) := by
      rw [hA]; simpa using hinst 0 (by simp)
    obtain ⟨n0, n1, n2, n3⟩ := hneed
    exact h2q3ngkDrv_spec C Q Nb M ε ps A P c0 c1 c2 c3 hP n0 n1 n2 n3

/-- (G4, M) -/
theorem h2q3ngrp_g4_driver_done : type_of% @h2q3ngrp_g4_driver :=
  fun C Q Nb M ε ps c0 c1 c2 c3 => ⟨2*c0+c1+c2+c3+700, ⟨h2q3ngkDrvPart C Q Nb M ε ps c0 c1 c2 c3⟩⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2q3ngrp_g4_driver_done

end

/-! ### merged from `FrontierH2_Q3_OwnersGrpKCostC` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `groups`: `h2q3ngrp_cost`
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3ngkc_logm (m n : ℕ) (hm : m ≤ polyBound 64 32 [n]) :
    Nat.log 2 m+1 ≤ 97*(Nat.log 2 n+1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · simp; omega
  have h1 : n+1 ≤ 2^(Nat.log 2 n+1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h2 : (n+1)^32 ≤ (2^(Nat.log 2 n+1))^32 := Nat.pow_le_pow_left h1 _
  have h3 : m < 2^(64+32*(Nat.log 2 n+1)+1) := by
    have : polyBound 64 32 [n] ≤ 2^64*2^(32*(Nat.log 2 n+1)) := by
      unfold polyBound
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      calc 2^64*(n+1)^32 ≤ 2^64*(2^(Nat.log 2 n+1))^32 := Nat.mul_le_mul_left _ h2
        _ = _ := by rw [← pow_mul, mul_comm (Nat.log 2 n+1) 32]
    have e : 2^(64+32*(Nat.log 2 n+1)+1) = 2*(2^64*2^(32*(Nat.log 2 n+1))) := by ring
    have : 0 < 2^64*2^(32*(Nat.log 2 n+1)) := by positivity
    omega
  have := Nat.log_lt_of_lt_pow (by omega) h3
  omega

theorem h2q3ngkc_logn (x : OracleInst) [NeZero x.p] (hReg : h2Regular 0 (foldedScratchOracleTask.pars x)) :
    Nat.log 2 x.n+1 ≤ h2Env (foldedScratchOracleTask.pars x) := by
  obtain ⟨hN,hs,hp2,hpb⟩ := hReg
  set pars := foldedScratchOracleTask.pars x with hpars
  have hnx : parN pars = x.n := rfl
  have hb0 : fullFoldWitnessBlockExponent+1/10^14 ≤ 1 := by
    unfold fullFoldWitnessBlockExponent; norm_num
  have hbpos : 0 < fullFoldWitnessBlockExponent+1/10^14 := by
    unfold fullFoldWitnessBlockExponent; norm_num
  have hn1 : 1 ≤ x.n := by
    by_contra h
    have h0 : x.n = 0 := by omega
    have : (parP pars : ℝ) ≤ 0 := by
      have := hpb
      rw [hnx, h0, Nat.cast_zero, Real.zero_rpow hbpos.ne'] at this
      exact_mod_cast this
    have : (2 : ℝ) ≤ parP pars := by exact_mod_cast hp2
    linarith
  have hℓ : Nat.log 2 x.n+1 ≤ x.n := by
    have := Nat.log_lt_self 2 (show x.n ≠ 0 by omega)
    have h2 := Nat.lt_pow_self (by norm_num : 1 < 2) (n := Nat.log 2 x.n)
    omega
  have h1 : parN pars ≤ parN pars^2*(Nat.log 2 (parU pars+1)+1) := by
    have : parN pars ≤ parN pars^2 := by nlinarith
    exact this.trans (Nat.le_mul_of_pos_right _ (by omega))
  have := h1.trans (h2EnvU_le pars)
  omega

theorem h2q3ngkc_facts {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} (hH : H2Q3NHyp C Q M ε) (k : H2Q3NIObj C x hp)
    (hRec : k.Rec Q Nb M ε ps lim hn source plan b hb mem live)
    (hreg : h2Regular (max Q.N (max Nb M.N)) (foldedScratchOracleTask.pars x)) :
    k.o.F = Q.F ∧ (∀ hreq : ∀ z, k.o.D.request z < k.o.D.tags,
      H2MInventory M (h2Q3Owner C k.o.G k.o.sel k.o.smp hreq k.o.entC)) := by
  have hregQ : h2Regular Q.N (foldedScratchOracleTask.pars x) :=
    h2Regular_mono (le_max_left _ _) hreg
  have hregNb : h2Regular Nb (foldedScratchOracleTask.pars x) :=
    h2Regular_mono (le_trans (le_max_left _ _) (le_max_right _ _)) hreg
  obtain ⟨ho, -⟩ := hRec
  obtain ⟨-, -, -, hB, -, hPol, -, hSmp, -⟩ := ho
  obtain ⟨-, hD, -, -⟩ := hB
  obtain ⟨-, hNat, -, -, hReg⟩ := hD
  obtain ⟨hF, hS, hNh, hUM, hPack⟩ := hReg hregQ
  exact ⟨hF, fun hreq => h2q3nsc_inv_aux hH k.o.G hF hS hNh hUM hPack k.o.sel k.o.entC k.o.smp
    hPol hSmp hregNb hreq⟩

theorem h2q3ngrp_cost_done : type_of% @h2q3ngrp_cost := by
  intro C Q Nb M ε ps hH
  obtain ⟨Kabs, Nabs, habs⟩ := h2q3nsc_absorb 0
  obtain ⟨KB, hKB⟩ := h2q3ngkc_env M
  refine ⟨97*(2*Q.F+5)*(KB+1)+Kabs+1, max Nabs (max Q.N (max Nb M.N)), ?_⟩
  intro lim x _ hp hn source plan b hb mem live k hRec hreg
  have hregA : h2Regular Nabs (foldedScratchOracleTask.pars x) := h2Regular_mono (le_max_left _ _) hreg
  have hreg' : h2Regular (max Q.N (max Nb M.N)) (foldedScratchOracleTask.pars x) :=
    h2Regular_mono (le_max_right _ _) hreg
  have hreg0 : h2Regular 0 (foldedScratchOracleTask.pars x) := h2Regular_mono (Nat.zero_le _) hreg
  have hregM : h2Regular M.N (foldedScratchOracleTask.pars x) :=
    h2Regular_mono (le_trans (le_max_right _ _) (le_max_right _ _)) hreg'
  obtain ⟨hF, hInv⟩ := h2q3ngkc_facts hH k hRec hreg'
  obtain ⟨hreq, hlink⟩ := h2q3ngkc_link k hRec
  have hI := (hInv hreq hregM).2.2
  have hsum : (k.m : ℝ) ≤ M.rowC*(x.n : ℝ)^(savedHighSparseIncidenceExponent
      (h2Phase (foldedScratchOracleTask.pars x)) M.rate) := by
    have : k.m ≤ ∑ z, ((h2Q3Owner C k.o.G k.o.sel k.o.smp hreq k.o.entC).route z).card := by
      unfold H2Q3NIObj.m; exact Finset.sum_le_sum fun z _ => hlink z
    exact (Nat.cast_le.mpr this).trans hI
  have hB := hKB x hreg0 k.m hsum
  have hBn : k.m*(Nat.log 2 x.n+1) ≤ KB*(h2Env (foldedScratchOracleTask.pars x)+1) := by
    exact_mod_cast hB
  have hlogn := h2q3ngkc_logn x hreg0
  have hlogm := h2q3ngkc_logm k.m x.n hRec.2.2.2.2.2.2.2
  have hreqs : h2QReqs x hp ≤ Kabs*(h2Env (foldedScratchOracleTask.pars x)+1) := by
    have h1 := habs x hp hregA
    have h2 : ((h2QReqs x hp : ℕ) : ℝ) ≤ ((h2QReqs x hp : ℕ) : ℝ)*(((h2QSites x hp : ℝ)+1)^0*
        (((Nat.log 2 (h2QReqs x hp) : ℕ) : ℝ)+1)) := by
      have : (0 : ℝ) ≤ ((h2QReqs x hp : ℕ) : ℝ) := Nat.cast_nonneg _
      have h3 : (0 : ℝ) ≤ ((Nat.log 2 (h2QReqs x hp) : ℕ) : ℝ) := Nat.cast_nonneg _
      simp only [pow_zero, one_mul]
      nlinarith
    exact_mod_cast h2.trans h1
  unfold h2Q3NGrpWork
  rw [hF]
  set E := h2Env (foldedScratchOracleTask.pars x) with hE
  set ℓ := Nat.log 2 x.n with hℓ
  have step1 : (k.m+1)*(Nat.log 2 k.m+1)*(2*Q.F+5) ≤ (2*Q.F+5)*97*(k.m*(ℓ+1)+(ℓ+1)) := by
    calc (k.m+1)*(Nat.log 2 k.m+1)*(2*Q.F+5) ≤ (k.m+1)*(97*(ℓ+1))*(2*Q.F+5) := by gcongr
      _ = _ := by ring
  have step2 : (2*Q.F+5)*97*(k.m*(ℓ+1)+(ℓ+1)) ≤ (2*Q.F+5)*97*(KB*(E+1)+E) :=
    Nat.mul_le_mul_left _ (by omega)
  have step3 : (2*Q.F+5)*97*(KB*(E+1)+E) ≤ 97*(2*Q.F+5)*(KB+1)*(E+1) := by
    have : KB*(E+1)+E ≤ (KB+1)*(E+1) := by nlinarith
    calc (2*Q.F+5)*97*(KB*(E+1)+E) ≤ (2*Q.F+5)*97*((KB+1)*(E+1)) := Nat.mul_le_mul_left _ this
      _ = _ := by ring
  nlinarith [step1, step2, step3, hreqs]

#print axioms APSPResearch.Frontier.h2q3ngrp_cost_done

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersGrpKCaps` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `groups`: the every-input caps
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- (caps, math S) -/
theorem h2q3ngrp_caps_done : type_of% @h2q3ngrp_caps := by
  intro C Q Nb M ε ps
  refine ⟨C.g.sizes.length+300, 200, ?_⟩
  intro lim x _ hp hn source plan b hb mem live kk hR
  set ℓ := C.g.sizes.length with hℓ
  set S := h2QSites x hp with hS
  set Qv := ((foldedScratchOracleTask.pars x).map (·+1)).prod with hQv
  have hQ : 1 ≤ Qv := h2q3nsm_Q_pos _
  obtain ⟨ho, -, -, -, -, -, -, hm⟩ := hR
  obtain ⟨hF, hcap, -, -, -⟩ := h2q3nsm_base_facts kk.o ho
  have hFS : kk.o.F ≤ S := hcap.1
  have hW1 : S+1 ≤ h2Q3SW ℓ S := by
    have h1 : S < 2^S := Nat.lt_two_pow_self
    have h2 : 2^S ≤ 128*(ℓ+2)*2^S := Nat.le_mul_of_pos_left _ (by omega : 0 < 128*(ℓ+2))
    show S+1 ≤ 128*(ℓ+2)*2^S
    omega
  have hmP := h2q3nsm_pb_P x kk.m (by simpa [H2Q3NIObj.m] using hm)
  have hlog : h2q3nsmPB Qv 65 32 (Nat.log 2 kk.m+1) :=
    h2q3nsmPB_le (Nat.add_le_add_right (Nat.log_le_self 2 kk.m) 1) hmP
  have hWp := h2q3nsm_pb_W x hp ℓ
  have h7 : h2q3nsmPB Qv 3 0 7 := h2q3nsmPB_const (by norm_num) hQ
  have h22 : h2q3nsmPB Qv 5 0 22 := h2q3nsmPB_const (by norm_num) hQ
  have h2c : h2q3nsmPB Qv 5 0 19 := h2q3nsmPB_const (by norm_num) hQ
  have hF7 := h2q3nsmPB_le (y := 2*kk.o.F+5) (y' := 7*h2Q3SW ℓ S) (by omega)
    (h2q3nsmPB_mul h7 hWp)
  have hF22 := h2q3nsmPB_le (y := 6*kk.o.F+16) (y' := 22*h2Q3SW ℓ S) (by omega)
    (h2q3nsmPB_mul h22 hWp)
  have hrq := h2q3nsm_pb_reqs x hp
  have hX := h2q3nsmPB_mul (h2q3nsmPB_mul hmP hlog) hF7
  have hA1 := h2q3nsmPB_mul hmP hF22
  have hA2 := h2q3nsmPB_add hrq hrq
  constructor
  · have hsum := h2q3nsmPB_add
      (h2q3nsmPB_mono (a' := ℓ+299) (b' := 200) hQ (by omega) (by omega) hX)
      (h2q3nsmPB_mono (a' := ℓ+299) (b' := 200) hQ (by omega) (by omega) hrq)
    refine h2q3nsmPB_poly _ _ _ _ (h2q3nsmPB_le ?_ hsum)
    unfold h2Q3NGrpWork H2Q3NIObj.m at *
    omega
  · have t1 := h2q3nsmPB_mono (a' := ℓ+298) (b' := 200) hQ (by omega) (by omega) hA1
    have t2 := h2q3nsmPB_mono (a' := ℓ+298) (b' := 200) hQ (by omega) (by omega) hA2
    have t3 := h2q3nsmPB_mono (a' := ℓ+299) (b' := 200) hQ (by omega) (by omega) h2c
    have hs := h2q3nsmPB_add (h2q3nsmPB_mono (a' := ℓ+299) (b' := 200) hQ (by omega) (by omega)
      (h2q3nsmPB_add t1 t2)) t3
    refine h2q3nsmPB_poly _ _ _ _ (h2q3nsmPB_le ?_ hs)
    unfold h2Q3NGrpCells H2Q3NIObj.m at *
    nlinarith

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2q3ngrp_caps_done

end

/-! ### merged from `FrontierH2_Q3_OwnersGrpFinal` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners: the groups stage, sorry-free

`frontierH2Q3N_groups_done` (in `FrontierH2_Q3_OwnersGrp`) composes the groups stage from the
stubs of `FrontierH2_Q3_OwnersGrpParts`. Here the same composition uses their proved `_done`
versions, so `frontierH2Q3N_groups_final` depends only on the standard axioms.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

theorem h2q3ngrp_kit_final (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) : Nonempty (H2Q3NGKit C Q Nb M ε ps) := by
  obtain ⟨c0, ⟨X0⟩⟩ := h2q3nlib_sort_done
  obtain ⟨c1, ⟨X1⟩⟩ := h2q3ngrp_g1_gcopy_done C Q Nb M ε ps
  obtain ⟨c2, ⟨X2⟩⟩ := h2q3ngrp_g2_gnum_done
  obtain ⟨c3, ⟨X3⟩⟩ := h2q3ngrp_g3_rlist_done
  obtain ⟨c4, ⟨X4⟩⟩ := h2q3ngrp_g4_driver_done C Q Nb M ε ps c0 c1 c2 c3
  exact ⟨⟨c0,c1,c2,c3,c4,X0.toNG (fun A => A.sort),X1,X2,X3,X4⟩⟩

/-- (groups, sorry-free) -/
theorem frontierH2Q3N_groups_final : type_of% @frontierH2Q3N_groups :=
  fun C Q Nb M ε ps hH => by
  obtain ⟨K₁, N, hcost⟩ := h2q3ngrp_cost_done C Q Nb M ε ps hH
  obtain ⟨s, k, hcap⟩ := h2q3ngrp_caps_done C Q Nb M ε ps
  obtain ⟨K⟩ := h2q3ngrp_kit_final C Q Nb M ε ps
  exact ⟨h2q3ngrpStage C Q Nb M ε ps K K₁ N s k hcost hcap⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierH2Q3N_groups_final

end

/-! ### merged from `FrontierH2_Q3_OwnersIncFmt` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, b2' `owners` / `incid`: formats and procedure specifications

The incid stage (`H2Q3OSmp → H2Q3NInc`) writes, per request `z`, its route descriptors
(`h2Q3NRte`, duplicate-free, width `3+2F`).

| part | procedure | calls | size |
|---|---|---|---|
| leaf | `oglob`, `cdig`, `qunit`, `prod` (`FrontierH2_Q3_OwnersLib`) | – | (lib) |
| samples | `consts`, `valid`/`ctx` (`H2Q3SClassSpec`) | – | (samples P3b, P7a) |
| I1 | `iroute(u, qa, sl, len, p, ws, out)`: the routed sampled words of one unit, duplicate-free, as items `[p, code ω]` | – | M |
| I2 | `ireq(r₀, g, z, ws, out)`: the route descriptors of request `z` | `cdig, valid, ctx, qunit, iroute, prod` | L |
| I3 | `driver` | `oglob, ireq` | M |

**I2 `ireq`.** `τ = pick (query z)` (from the geometry, `H2MGeomAt`), per unit `qunit`. For every
code `< NC`: `cdig`, `valid`; for a valid class, per unit `ctx`, the prefix `p_f` at depth `j_f`
(`pre` table, `H2Q3OShellAt`; `-1`: the class has no route), the sample list of `(τ, code, f, p_f)`
(`H2Q3OSmpAt`), `iroute`; then `prod` with the header `[τ, code, tag]` (`tag = request z`). The
descriptors of different codes differ in their second word, and within a code the product of
duplicate-free item lists is duplicate-free.

**I3 driver** (samples record at `r₀`, frontier `fr₀`). From `fr₀`: the globals, `incOff`
(`2·reqs`), the workspace, the descriptors of every request in turn, finally the record
`[fr', r₀, incOff]` (3 cells, above every table).

**Duplicates.** The sample lists may repeat a word, so `iroute` keeps the first occurrence only,
with a mark table of `5^n` cells indexed by word code (cleared on entry): linear time
`(|S|+5^n+1)·poly`, not quadratic. A quadratic scan would not fit the regular-set clock
(`Λ² ≤ C·n^{3.7·10^{-13}}` exceeds the envelope slack `n^{2.5·10^{-13}}` over the requests, see
`h2q3ninc_cost`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-- (proved) `H2Q3OSmp` is `H2Q3NObj.Rec` for some objects. -/
theorem h2q3ninc_smp_iff {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ} :
    H2Q3OSmp C Q Nb M ε ps lim x hp hn source plan b hb mem live r fr ↔
      ∃ o : H2Q3NObj C x hp, o.r₀ = r ∧ o.fr₀ = fr ∧
        o.Rec Q Nb M ε ps lim hn source plan b hb mem live := by
  constructor
  · rintro ⟨rd,frd,cat,sh,pre,pol,smpT,L,nmax,NC,D,hc,F,T,G,sel,entC,smp,h⟩
    exact ⟨⟨D,hc,F,T,G,sel,entC,smp,L,nmax,NC,rd,frd,cat,sh,pre,pol,smpT,r,fr⟩,rfl,rfl,h⟩
  · rintro ⟨o,rfl,rfl,h⟩
    exact ⟨o.rd,o.frd,o.cat,o.sh,o.pre,o.pol,o.smpT,o.L,o.nmax,o.NC,o.D,o.hc,o.F,o.T,o.G,o.sel,
      o.entC,o.smp,h⟩

/-! ## Sizes and work -/

/-- The route count of request `z`. -/
def h2Q3NRCnt {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)
    (z : Fin (h2QReqs x hp)) : ℕ :=
  {e | h2Q3NRte o z e}.ncard

open Classical in
/-- The scanned sample-list length of unit `f` for request `z` and class code `code`: the list of
the query's prefix if the class is valid and the prefix exists, else `0`. -/
def h2Q3NLam {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)
    (z : Fin (h2QReqs x hp)) (code : ℕ) (f : Fin o.F) : ℕ :=
  if (o.G.fam (o.tau z)).ValidCls o.D.anchor (h2Q3ClsOf (o.G.fam (o.tau z)) code) then
    match (o.act (o.tau z) (h2Q3ClsOf (o.G.fam (o.tau z)) code) f).prefixIdx
      (o.G.qword (o.tau z) (o.D.query z) f) with
    | none => 0
    | some p => (o.smp (o.tau z) (h2Q3ClsOf (o.G.fam (o.tau z)) code) f p).length
  else 0

/-- The work of request `z`. -/
def h2Q3NIReqW {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)
    (z : Fin (h2QReqs x hp)) : ℕ :=
  (∑ code ∈ Finset.range o.NC, ((o.F+1)*((o.F+1)*(o.L+2)*(o.nmax+2)+(h2QSites x hp+o.L+2)^3) +
    ∑ f, (h2Q3NLam o z code f+5^((o.G.fam (o.tau z)).U f).n+1)*(h2QSites x hp+1)*(o.L+2))) +
  h2Q3NRCnt o z*(3+2*o.F)+(o.F+1)*(h2QSites x hp+1)*(o.nmax+2)+1

/-- The per-request workspace: digits, the unit context and its scratch, the unit query data,
the item lists (`≤ 5^{n}+25^{n}` items of width 2 per unit), the mark table of `iroute`
(`5^{sites}`), the item table. -/
def h2Q3NIWs {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp) : ℕ :=
  o.F*(o.L+1)+h2Q3SCtxW o.L+(h2QSites x hp+o.L+8)+o.F*(2*h2QSites x hp)+
    o.F*(2*(5^h2QSites x hp+25^h2QSites x hp))+5^h2QSites x hp+2*o.F+16

/-- The incid work. -/
def h2Q3NIncWork {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3NObj C x hp) : ℕ :=
  ∑ z, h2Q3NIReqW o z+o.T*(h2QSites x hp+o.F+1)+h2QReqs x hp+1

/-- The incid cells. -/
def h2Q3NIncCells {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3NObj C x hp) : ℕ :=
  (10+o.T*o.F)+2*h2QReqs x hp+h2Q3NIWs o+∑ z, h2Q3NRCnt o z*(3+2*o.F)+16

/-! ## Linking -/

/-- Entry addresses of the incid procedures. -/
structure H2Q3NIAddr where
  consts : ℕ
  valid : ℕ
  ctx : ℕ
  oglob : ℕ
  cdig : ℕ
  qunit : ℕ
  prod : ℕ
  iroute : ℕ
  ireq : ℕ
  driver : ℕ

/-- The samples addresses of the incid library (only `consts`, `valid`, `ctx` are linked). -/
def H2Q3NIAddr.toS (A : H2Q3NIAddr) : H2Q3SAddr where
  rank := 0
  wiTab := 0
  shaped := 0
  inc := 0
  elig := 0
  keyFits := 0
  route := 0
  covHat := 0
  capHat := 0
  consts := A.consts
  sets := 0
  greedy := 0
  complete := 0
  valid := A.valid
  ctx := A.ctx
  unitRun := 0
  driver := 0

/-- A relocatable part of the incid library. -/
structure H2Q3NIPart (m : ℕ) (own : H2Q3NIAddr → Fin m → ℕ)
    (Need Give : H2Q3NIAddr → Program → Prop) where
  lib : H2Q3NIAddr → Program
  len : ℕ
  hlen : ∀ A, (lib A).length = len
  ent : Fin m → ℕ
  spec : ∀ (A : H2Q3NIAddr) (P : Program) (base : ℕ), (∀ i, own A i = base+ent i) →
    Installed P base (lib A) → Need A P → Give A P

/-- (proved) A samples part as an incid part. -/
def H2Q3SPart.toNI {m : ℕ} {own : H2Q3SAddr → Fin m → ℕ} {Need Give : H2Q3SAddr → Program → Prop}
    (X : H2Q3SPart m own Need Give) : H2Q3NIPart m (fun A => own A.toS) (fun A => Need A.toS)
      (fun A => Give A.toS) where
  lib A := X.lib A.toS
  len := X.len
  hlen A := X.hlen A.toS
  ent := X.ent
  spec A P base h hI hN := X.spec A.toS P base h hI hN

/-- (proved) A shared leaf as an incid part. -/
def H2Q3NLeaf.toNI {Give : ℕ → Program → Prop} (X : H2Q3NLeaf Give) (sel : H2Q3NIAddr → ℕ) :
    H2Q3NIPart 1 (fun A _ => sel A) (fun _ _ => True) (fun A P => Give (sel A) P) where
  lib _ := X.lib
  len := X.lib.length
  hlen _ := rfl
  ent _ := X.ent
  spec A P base h hI _ := by
    have := h 0
    rw [this]
    exact X.spec P base hI

/-! ## Specifications -/

/-- (I1) `iroute(u, qa, sl, len, p, ws, out)`: with the unit context of `(A, ρ)` at `u`, the unit
query data of `q` at `qa` (`p` its prefix), and the sampled word codes of `S` at `sl`: writes the
items `[p, code ω]` of a duplicate-free list of exactly the routed words of `S` at `out`, returns
its length. The mark table `[ws, ws+5^sites)` (indexed by word code, cleared on entry) finds
repeated words in linear time. -/
def H2Q3NIrouteSpec (c : ℕ) (A : H2Q3NIAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (p : Ac.Pre)
    (q : Word U.n) (S : List (Word U.n)) (μ : ℕ → ℤ) (r : Set ℤ)
    (u top qa qtop sl ws out sites : ℕ),
    H2Q3SCtxAt U Ac ρ μ r u top → H2Q3SBnd U Ac ρ → H2Q3NQAt U q μ r qa qtop →
    Ac.prefixIdx q = some p → Seg μ sl (S.map fun ω => (h2Q3WordCode ω : ℤ)) →
    oracleLightDenseSpan r sl S.length → top ≤ ws → qtop ≤ ws → sl+S.length ≤ ws →
    ws+5^sites ≤ out → U.n ≤ sites → out+2*S.length ≤ lim.space → Std lim → d+2 ≤ lim.depth →
    ((h2Q3SUnitWord sites U.L : ℕ) : ℤ) ≤ lim.word →
    IMeets lim P A.iroute d
      [(u : ℤ),(qa : ℤ),(sl : ℤ),(S.length : ℤ),(p.val : ℤ),(ws : ℤ),(out : ℤ)] μ r
      (c*((S.length+5^U.n+1)*(U.n+1)*(U.L+2)))
      (fun ret μ' r' => ∃ l : List (Word U.n), ret = (l.length : ℤ) ∧ l.Nodup ∧
        (∀ ω, ω ∈ l ↔ ω ∈ S ∧ Ac.RouteOK ρ p q ω) ∧
        SameOn (fun y => (y < ws ∨ ws+5^sites ≤ y) ∧ (y < out ∨ out+2*l.length ≤ y)) μ μ' ∧
        r ⊆ r' ∧ oracleLightDenseSpan r' out (2*l.length) ∧
        Seg μ' out (l.flatMap fun ω => [(p.val : ℤ),(h2Q3WordCode ω : ℤ)]))

/-- (I2) `ireq(r₀, g, z, ws, out)`: the route descriptors of request `z` at `out`, the workspace
at `ws`; returns their number. -/
def H2Q3NIreqSpec (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)
    (c : ℕ) (A : H2Q3NIAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)
    (mem : ℕ → ℤ) (live : Set ℤ) (g ws out : ℕ) (z : Fin (h2QReqs x hp)),
    H2Q3NEnv C Q Nb M ε ps lim o mem live →
    H2Q3SGlobAt C o.G o.sel o.NC mem live g (g+(10+o.T*o.F)) →
    o.fr₀ ≤ g → g+(10+o.T*o.F) ≤ ws → ws+h2Q3NIWs o ≤ out →
    out+h2Q3NRCnt o z*(3+2*o.F) ≤ lim.space → Std lim → d+6 ≤ lim.depth →
    ((h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) o.L : ℕ) : ℤ) ≤ lim.word →
    ((((x.n+h2QSites x hp+2)^2 : ℕ) : ℤ) ≤ lim.word) →
    IMeets lim P A.ireq d [(o.r₀ : ℤ),(g : ℤ),(z.val : ℤ),(ws : ℤ),(out : ℤ)] mem live
      (c*h2Q3NIReqW o z)
      (fun ret μ' r' => ∃ l : List (List ℤ), ret = (l.length : ℤ) ∧ l.length = h2Q3NRCnt o z ∧
        l.Nodup ∧ (∀ e, e ∈ l ↔ h2Q3NRte o z e) ∧ (∀ e ∈ l, e.length = 3+2*o.F) ∧
        SameOn (fun y => (y < ws ∨ ws+h2Q3NIWs o ≤ y) ∧
          (y < out ∨ out+h2Q3NRCnt o z*(3+2*o.F) ≤ y)) mem μ' ∧ live ⊆ r' ∧
        oracleLightDenseSpan r' out (l.length*(3+2*o.F)) ∧ Seg μ' out l.flatten)

/-- (I3) **The stage body** at `driver`. Cells below `fr₀` are unchanged. -/
def H2Q3NIDriverSpec (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (c : ℕ) (A : H2Q3NIAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem : ℕ → ℤ) (live : Set ℤ) (o : H2Q3NObj C x hp),
    o.Rec Q Nb M ε ps lim hn source plan b hb mem live → Std lim → d+8 ≤ lim.depth →
    o.fr₀+h2Q3NIncCells o ≤ lim.space →
    (0 < o.T → ((h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) o.L : ℕ) : ℤ) ≤ lim.word) →
    ((((x.n+h2QSites x hp+2)^2 : ℕ) : ℤ) ≤ lim.word) →
    ∃ body, P[A.driver]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ) (r' : ℕ),
        t ≤ c*(h2Q3NIncWork o+1) ∧
        OracleNativeInitializedExec lim P d body ⟨frame [(b : ℤ),(o.r₀ : ℤ),(o.fr₀ : ℤ)],mem⟩ out t
          live live' ∧
        out.loc 0 = (r' : ℤ) ∧ o.fr₀ ≤ r' ∧ r'+3 ≤ o.fr₀+h2Q3NIncCells o ∧
        out.mem r' = ((r'+3 : ℕ) : ℤ) ∧ ((r' : ℕ) : ℤ) ∈ live' ∧ (∀ z < o.fr₀, out.mem z = mem z) ∧
        H2Q3NInc C Q Nb M ε ps lim x hp hn source plan b hb out.mem live' r' (r'+3)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncParts` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, b2' `owners` / `incid`: the parts (stubs)

One theorem per procedure of the incid kit (`FrontierH2_Q3_OwnersIncFmt`), and the math parts.
The assembly `FrontierH2_Q3_OwnersInc` (proved) links them with the samples parts
`h2Q3S_p3b_consts`, `h2Q3S_p7a_class` and the shared leaves `oglob`, `cdig`, `qunit`, `prod`.

| part | size | notes |
|---|---|---|
| `h2q3ninc_i1_iroute` | M | clear the mark table; per sampled word: decode (comparison with `5^i`), `RouteOK` (erased mask = query shells `< j`, `pshell_eq`; descent; counts per visible shell), skip if marked, else mark and emit |
| `h2q3ninc_i2_ireq` | L | module doc of the Fmt; `h2Q3ClsOf`/`h2Q3ClsCode` round trip for valid classes; `prod` rows are `h2Q3NDescW`; distinctness across codes; `l.length = h2Q3NRCnt` from `Nodup` and the membership |
| `h2q3ninc_i3_driver` | M | loop over the requests; `incOff` table; frames; `Σ|ie z| ≤ polyBound 64 32 [n]` from `h2Q3N_routeCount` |
| `h2q3ninc_cost` | L | math: regular-set work (see its doc) |
| `h2q3ninc_caps` | M | math: every-input caps |
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-- (I1, M) -/
theorem h2q3ninc_i1_iroute : ∃ c : ℕ,
    Nonempty (H2Q3NIPart 1 (fun A _ => A.iroute) (fun _ _ => True) (H2Q3NIrouteSpec c)) := by
  sorry

/-- (I2, L) -/
theorem h2q3ninc_i2_ireq (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (c7a cd cq cp c1 : ℕ) : ∃ c : ℕ,
    Nonempty (H2Q3NIPart 1 (fun A _ => A.ireq)
      (fun A P => H2Q3SClassSpec C c7a A.toS P ∧ H2Q3NCdigL C cd A.cdig P ∧
        H2Q3NQunitL C Q Nb M ε ps cq A.qunit P ∧ H2Q3NProdL cp A.prod P ∧ H2Q3NIrouteSpec c1 A P)
      (H2Q3NIreqSpec C Q Nb M ε ps c)) := by
  sorry

/-- (I3, M) -/
theorem h2q3ninc_i3_driver (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (cg c2 : ℕ) : ∃ c : ℕ,
    Nonempty (H2Q3NIPart 1 (fun A _ => A.driver)
      (fun A P => H2Q3NOglobL C Q Nb M ε ps cg A.oglob P ∧ H2Q3NIreqSpec C Q Nb M ε ps c2 A P)
      (H2Q3NIDriverSpec C Q Nb M ε ps c)) := by
  sorry

/-- (cost, math L) **The incid work fits the clock on the regular set.** The work is charged to
the requests through the read slack of the envelope; no route or anchor per request and no
`0 < cols` is needed.
* Requests: `reqs·n^{δ} ≤ C·(h2Env+1)` for every `δ < h2EnvSlack = 2.5·10^{-13}` (fixed), by the
  proof of `h2Width_main` (`FrontierH2_C5B_Width`): `reqs ≤ 2·n^{3-blockExp}·25(log n+1)`,
  `3-blockExp ≤` the read exponent (`savedHighSparseRowsExponent_le_read`), and
  `h2Env ≥ n^{read+h2EnvSlack}`; that proof spends only `n^{10^{-14}}` on the log factor.
* Per request: `h2Q3NIReqW o z ≤ C·NC·F·(Λ+5^{n_f}+1)·(sites+1)^c + RCnt z·(2F+3)`. On the regular
  set `F = Q.F`, `L`, are constants, `NC ≤ (nmax+1)^{F(L+1)}` and `(sites+1)^c` are
  polylogarithmic (`≤ C·n^{10^{-14}}`), and `Λ+5^{n_f} ≤ 3·25^{n_f} ≤ C·Dm^{0.073ε}` (`n_f ≤
  |c|(2·mid/F+1)+2` by `UnitMatches`, `hFε`), with `Dm ≤ 4·(s·p) ≤ 4·n^{1/4}` (`h2Q3K_guard`) and
  `ε ≤ 10^{-11}`: `≤ C·n^{1.9·10^{-13}}`, inside the slack.
* `Σ_z RCnt z·(2F+3) ≤ (2F+3)·Σ_z |route z|` of the explicit owner, `≤ C·(h2Env+1)` by
  `h2Q3CR_incEnv` (inventory from `hH.1`).
(A quadratic duplicate scan, `Λ² ≤ C·n^{3.7·10^{-13}}`, would not fit: hence the mark table.) -/
theorem h2q3ninc_cost (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (hH : H2Q3NHyp C Q M ε) : ∃ K₁ N : ℕ,
    ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (o : H2Q3NObj C x hp), o.Rec Q Nb M ε ps lim hn source plan b hb mem live →
      h2Regular N (foldedScratchOracleTask.pars x) →
      h2Q3NIncWork o ≤ K₁*(h2Env (foldedScratchOracleTask.pars x)+1) := by
  sorry

/-- (caps, math M) **Every-input caps.** `Λ ≤ 5^{n_f}+25^{n_f}` (`H2Q3OSmpGood`, every input),
`T·NC ≤ n+sites+1`, `F ≤ sites`, `L+1 ≤ |sizes|` (`H2MGeoCap`), `sites = O(log n)`
(`h2Q3K_guard`), `Σ_z RCnt z ≤ polyBound 64 32 [n]` (`h2Q3N_routeCount`), `nmax ≤ n+sites`. -/
theorem h2q3ninc_caps (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) : ∃ s k : ℕ,
    ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (o : H2Q3NObj C x hp), o.Rec Q Nb M ε ps lim hn source plan b hb mem live →
      h2Q3NIncWork o ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      h2Q3NIncCells o ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      (0 < o.T → h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) o.L ≤
        polyBound s k (foldedScratchOracleTask.pars x)) ∧
      (x.n+h2QSites x hp+2)^2 ≤ polyBound s k (foldedScratchOracleTask.pars x) := by
  sorry

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersInc` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, b2' `owners` / `incid`: the kit, the stage and the composition (proved)

* `h2q3ninc_kit`: the parts of `FrontierH2_Q3_OwnersIncParts` with their constants;
* `H2Q3NIKit.driver_spec`: the linked library meets the driver specification;
* `h2q3nincStage`: the stage `H2Q3OSmp → H2Q3NInc`;
* `frontierH2Q3N_incid_done : type_of% @frontierH2Q3N_incid`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-- All incid parts with their constants. -/
structure H2Q3NIKit (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) where
  c3b : ℕ
  c7a : ℕ
  cg : ℕ
  cd : ℕ
  cq : ℕ
  cp : ℕ
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
  X3b : H2Q3NIPart 1 (fun A _ => A.consts) (fun _ _ => True) (fun A P => H2Q3SConstSpec c3b A.toS P)
  X7a : H2Q3NIPart 2 (fun A => ![A.valid, A.ctx]) (fun A P => H2Q3SConstSpec c3b A.toS P)
    (fun A P => H2Q3SClassSpec C c7a A.toS P)
  Xg : H2Q3NIPart 1 (fun A _ => A.oglob) (fun _ _ => True)
    (fun A P => H2Q3NOglobL C Q Nb M ε ps cg A.oglob P)
  Xc : H2Q3NIPart 1 (fun A _ => A.cdig) (fun _ _ => True) (fun A P => H2Q3NCdigL C cd A.cdig P)
  Xq : H2Q3NIPart 1 (fun A _ => A.qunit) (fun _ _ => True)
    (fun A P => H2Q3NQunitL C Q Nb M ε ps cq A.qunit P)
  Xp : H2Q3NIPart 1 (fun A _ => A.prod) (fun _ _ => True) (fun A P => H2Q3NProdL cp A.prod P)
  X1 : H2Q3NIPart 1 (fun A _ => A.iroute) (fun _ _ => True) (H2Q3NIrouteSpec c1)
  X2 : H2Q3NIPart 1 (fun A _ => A.ireq)
    (fun A P => H2Q3SClassSpec C c7a A.toS P ∧ H2Q3NCdigL C cd A.cdig P ∧
      H2Q3NQunitL C Q Nb M ε ps cq A.qunit P ∧ H2Q3NProdL cp A.prod P ∧ H2Q3NIrouteSpec c1 A P)
    (H2Q3NIreqSpec C Q Nb M ε ps c2)
  X3 : H2Q3NIPart 1 (fun A _ => A.driver)
    (fun A P => H2Q3NOglobL C Q Nb M ε ps cg A.oglob P ∧ H2Q3NIreqSpec C Q Nb M ε ps c2 A P)
    (H2Q3NIDriverSpec C Q Nb M ε ps c3)

/-- (proved) The kit from the parts. -/
theorem h2q3ninc_kit (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) : Nonempty (H2Q3NIKit C Q Nb M ε ps) := by
  obtain ⟨c3b, ⟨X3b⟩⟩ := h2Q3S_p3b_consts
  obtain ⟨c7a, ⟨X7a⟩⟩ := h2Q3S_p7a_class C c3b
  obtain ⟨cg, ⟨Xg⟩⟩ := h2q3nlib_oglob C Q Nb M ε ps
  obtain ⟨cd, ⟨Xc⟩⟩ := h2q3nlib_cdig C
  obtain ⟨cq, ⟨Xq⟩⟩ := h2q3nlib_qunit C Q Nb M ε ps
  obtain ⟨cp, ⟨Xp⟩⟩ := h2q3nlib_prod
  obtain ⟨c1, ⟨X1⟩⟩ := h2q3ninc_i1_iroute
  obtain ⟨c2, ⟨X2⟩⟩ := h2q3ninc_i2_ireq C Q Nb M ε ps c7a cd cq cp c1
  obtain ⟨c3, ⟨X3⟩⟩ := h2q3ninc_i3_driver C Q Nb M ε ps cg c2
  exact ⟨⟨c3b,c7a,cg,cd,cq,cp,c1,c2,c3,X3b.toNI,X7a.toNI,Xg.toNI (fun A => A.oglob),
    Xc.toNI (fun A => A.cdig),Xq.toNI (fun A => A.qunit),Xp.toNI (fun A => A.prod),X1,X2,X3⟩⟩

namespace H2Q3NIKit

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  (K : H2Q3NIKit C Q Nb M ε ps)

/-- Slot offsets of the nine libraries. -/
def o2 : ℕ := K.X3b.len
def o3 : ℕ := K.o2+K.X7a.len
def o4 : ℕ := K.o3+K.Xg.len
def o5 : ℕ := K.o4+K.Xc.len
def o6 : ℕ := K.o5+K.Xq.len
def o7 : ℕ := K.o6+K.Xp.len
def o8 : ℕ := K.o7+K.X1.len
def o9 : ℕ := K.o8+K.X2.len

/-- The address record of the library at `base`. -/
def addr (base : ℕ) : H2Q3NIAddr where
  consts := base+K.X3b.ent 0
  valid := base+K.o2+K.X7a.ent 0
  ctx := base+K.o2+K.X7a.ent 1
  oglob := base+K.o3+K.Xg.ent 0
  cdig := base+K.o4+K.Xc.ent 0
  qunit := base+K.o5+K.Xq.ent 0
  prod := base+K.o6+K.Xp.ent 0
  iroute := base+K.o7+K.X1.ent 0
  ireq := base+K.o8+K.X2.ent 0
  driver := base+K.o9+K.X3.ent 0

/-- The linked library at `base`. -/
def lib (base : ℕ) : Program :=
  K.X3b.lib (K.addr base) ++ (K.X7a.lib (K.addr base) ++ (K.Xg.lib (K.addr base) ++
    (K.Xc.lib (K.addr base) ++ (K.Xq.lib (K.addr base) ++ (K.Xp.lib (K.addr base) ++
    (K.X1.lib (K.addr base) ++ (K.X2.lib (K.addr base) ++ K.X3.lib (K.addr base))))))))

/-- (proved) The linked library meets the driver specification. -/
theorem driver_spec {P : Program} {base : ℕ} (h : Installed P base (K.lib base)) :
    H2Q3NIDriverSpec C Q Nb M ε ps K.c3 (K.addr base) P := by
  set A := K.addr base with hA
  unfold lib at h
  obtain ⟨h3b, h⟩ := h2Q3S_installed_append h
  obtain ⟨h7a, h⟩ := h2Q3S_installed_append h
  obtain ⟨hg, h⟩ := h2Q3S_installed_append h
  obtain ⟨hc, h⟩ := h2Q3S_installed_append h
  obtain ⟨hq, h⟩ := h2Q3S_installed_append h
  obtain ⟨hpp, h⟩ := h2Q3S_installed_append h
  obtain ⟨h1, h⟩ := h2Q3S_installed_append h
  obtain ⟨h2, h3⟩ := h2Q3S_installed_append h
  simp only [K.X3b.hlen, K.X7a.hlen, K.Xg.hlen, K.Xc.hlen, K.Xq.hlen, K.Xp.hlen, K.X1.hlen,
    K.X2.hlen] at h7a hg hc hq hpp h1 h2 h3
  have g3b : H2Q3SConstSpec K.c3b A.toS P := K.X3b.spec A P base (fun i => by fin_cases i; rfl)
    h3b trivial
  have g7a : H2Q3SClassSpec C K.c7a A.toS P := K.X7a.spec A P (base+K.o2)
    (fun i => by fin_cases i <;> rfl) (h2Q3S_installed_eq (by simp only [o2]) h7a) g3b
  have gg : H2Q3NOglobL C Q Nb M ε ps K.cg A.oglob P := K.Xg.spec A P (base+K.o3)
    (fun i => by fin_cases i; rfl) (h2Q3S_installed_eq (by simp only [o2, o3]; omega) hg) trivial
  have gc : H2Q3NCdigL C K.cd A.cdig P := K.Xc.spec A P (base+K.o4)
    (fun i => by fin_cases i; rfl) (h2Q3S_installed_eq (by simp only [o2, o3, o4]; omega) hc) trivial
  have gq : H2Q3NQunitL C Q Nb M ε ps K.cq A.qunit P := K.Xq.spec A P (base+K.o5)
    (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4, o5]; omega) hq) trivial
  have gp : H2Q3NProdL K.cp A.prod P := K.Xp.spec A P (base+K.o6)
    (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4, o5, o6]; omega) hpp) trivial
  have g1 : H2Q3NIrouteSpec K.c1 A P := K.X1.spec A P (base+K.o7)
    (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4, o5, o6, o7]; omega) h1) trivial
  have g2 : H2Q3NIreqSpec C Q Nb M ε ps K.c2 A P := K.X2.spec A P (base+K.o8)
    (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4, o5, o6, o7, o8]; omega) h2)
    ⟨g7a, gc, gq, gp, g1⟩
  exact K.X3.spec A P (base+K.o9) (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4, o5, o6, o7, o8, o9]; omega) h3) ⟨gg, g2⟩

end H2Q3NIKit

/-! ## The incid stage -/

set_option maxHeartbeats 4000000 in
/-- (proved) The incid stage from the kit, the regular-set cost and the caps. -/
def h2q3nincStage (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)
    (K : H2Q3NIKit C Q Nb M ε ps) (K₁ N s k : ℕ)
    (hcost : ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (o : H2Q3NObj C x hp), o.Rec Q Nb M ε ps lim hn source plan b hb mem live →
      h2Regular N (foldedScratchOracleTask.pars x) →
      h2Q3NIncWork o ≤ K₁*(h2Env (foldedScratchOracleTask.pars x)+1))
    (hcap : ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (o : H2Q3NObj C x hp), o.Rec Q Nb M ε ps lim hn source plan b hb mem live →
      h2Q3NIncWork o ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      h2Q3NIncCells o ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      (0 < o.T → h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) o.L ≤
        polyBound s k (foldedScratchOracleTask.pars x)) ∧
      (x.n+h2QSites x hp+2)^2 ≤ polyBound s k (foldedScratchOracleTask.pars x)) :
    H2QStage (H2Q3OSmp C Q Nb M ε ps) (H2Q3NInc C Q Nb M ε ps) where
  lib := K.lib
  entry := K.o9+K.X3.ent 0
  K := K.c3*(K₁+1)
  N := N
  g pars := K.c3*(polyBound s k pars+1)
  need pars := ⟨polyBound (s+7) k pars, polyBound (s+7) k pars, 8⟩
  need_poly := ⟨s+7, k, fun pars => ⟨le_rfl, le_rfl, by
    show 8 ≤ polyBound (s+7) k pars
    have := h2Q3S_polyBound_ge (s+7) k pars
    have h7 : 2^7 ≤ 2^(s+7) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega⟩⟩
  spec base P hInst lim d x _ hp hn source plan b hb mem live r fr hPre hNeed := by
    obtain ⟨o, rfl, rfl, hRec⟩ := h2q3ninc_smp_iff.mp hPre
    obtain ⟨hWk, hCl, hOW, hNS⟩ := hcap lim x hp hn source plan b hb mem live o hRec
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
      K.driver_spec hInst lim d x hp hn source plan b hb mem live o hRec hstd (by omega)
        (by have := hCl.trans hle; omega) (fun hT => hwd _ (hOW hT)) (hwd _ hNS)
    have hc2 := hCl.trans hle
    refine ⟨body, ?_, out, t, live', r', r'+3, ?_, hexec, hret, hfr, by omega,
      (show r'+3 ≤ o.fr₀+polyBound (s+7) k pars by omega), hrec, hlive, hkeep, hVals⟩
    · simpa [H2Q3NIKit.addr, Nat.add_assoc] using hbody
    · unfold h2Clock
      split_ifs with hRg
      · have hWk' : h2Q3NIncWork o ≤ K₁*(h2Env pars+1) :=
          hcost lim x hp hn source plan b hb mem live o hRec hRg
        have h2 := Nat.mul_le_mul_left K.c3 (Nat.add_le_add_right hWk' 1)
        rw [Nat.add_zero]
        have h4 : K.c3*(K₁*(h2Env pars+1)+1) ≤ K.c3*(K₁+1)*(h2Env pars+1) := by
          rw [Nat.mul_assoc]; apply Nat.mul_le_mul_left; nlinarith
        omega
      · beta_reduce
        have h2 := Nat.mul_le_mul_left K.c3 (Nat.add_le_add_right hWk 1)
        have h3 := Nat.le_add_left (K.c3*(polyBound s k pars+1)) (K.c3*(K₁+1)*(h2Env pars+1))
        omega

/-- (incid, proved from the parts) -/
theorem frontierH2Q3N_incid_done : type_of% @frontierH2Q3N_incid :=
  fun C Q Nb M ε ps hH => by
  obtain ⟨K₁, N, hcost⟩ := h2q3ninc_cost C Q Nb M ε ps hH
  obtain ⟨s, k, hcap⟩ := h2q3ninc_caps C Q Nb M ε ps
  obtain ⟨K⟩ := h2q3ninc_kit C Q Nb M ε ps
  exact ⟨h2q3nincStage C Q Nb M ε ps K K₁ N s k hcost hcap⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierH2Q3N_incid_done

end

/-! ### merged from `FrontierL2_Build_IndexFinal` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# The low index stage

`frontierL2W_index` from the five proved index stages.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

theorem frontierL2W_index_final : type_of% @APSPResearch.Frontier.frontierL2W_index := fun ps => by
  obtain ⟨S₁⟩ := frontierL2WI_setup_done ps
  obtain ⟨S₂⟩ := frontierL2WI_pairs_done ps
  obtain ⟨S₃⟩ := frontierL2WI_cols_done ps
  obtain ⟨S₄⟩ := frontierL2WI_buckets_done ps
  obtain ⟨S₅⟩ := frontierL2WI_jobs_done ps
  exact ⟨(S₁.seq (S₂.seq (S₃.seq (S₄.seq S₅)))).mapPost
    fun _ _ _ _ _ _ _ _ _ _ _ _ h => l2wIOut_indexed h⟩

end Frontier
end APSPResearch

end

-- ported by pkg/scripts/port.py

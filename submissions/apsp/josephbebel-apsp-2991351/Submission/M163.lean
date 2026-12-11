import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Star
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Linarith.Lemmas
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.Zify
import Submission.M100
import Submission.M133
import Submission.M136
import Submission.M137
import Submission.M143
import Submission.M158
import Submission.M4
import Submission.M86
import Submission.M88
import Submission.M92
import Submission.M93
import Submission.M96
import Submission.M98

set_option autoImplicit true
set_option maxHeartbeats 800000

/- STATUS (key leaf): DONE. `h2q3k1atp_key_done` is proved in FrontierH2_Q3_DictBankL1aTopKey.lean from this core
   via TopKeyDone{A,B,C,C2,D,E}; bq.sh builds, axioms are propext/choice/Quot.sound only. -/

/- STATUS (fill driver `fTop`): DONE. `h2Q3K1a2_fTop_done : type_of% @h2Q3K1a2_fTop`
   (file `FillTopDrvT`, standard axioms only, time constant `c = 2000000*(c1+c2+c3+c4+1)`).
   Files: Fmt (code, specs); IncMath/IncRun/IncDone (`h2q3kft_inc_done`); WordMath .. WordDone
   (`h2q3kft_word_done`) and TailA..TailF, WordPost; DrvA (`h2q3kft_word_surj`); DrvB (prefix: registers,
   safety, cost); DrvC/DrvD (entry context `H2q3kftEnt`, invariant `H2q3kftInv`, `H2q3kftMainEnv`);
   DrvE..DrvG (one round, the `12^L` main loop `h2q3kft_main`); DrvH (prefix + power loop,
   `h2q3kft_stageA`); DrvI (zero loop); DrvJ (suffix: zero loop + main loop); DrvK (entry context after
   `prep`); DrvL (`prep` call, load of `nR`); DrvM/DrvN (layout and time arithmetic); DrvO (restriction
   to `⟨word, oc+colWs, depth⟩`, conclusion from the invariant); DrvP/DrvQ (output relation, facts from
   the record); DrvR (`h2q3kft_rest`: prep call to the end, environment of the main loop); DrvS
   (`h2q3kft_run`: the `IMeets`); DrvT (the `H2Q3KSub` `h2q3kftTop`, `_done`). The suffix runs under the
   restricted limits (the `prep` call runs under the full ones, since its record mentions `lim`).
   The specs are true. -/

/-! ### merged from `FrontierH2_Q3_DictBankL1aTopTabsCode` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a `top`, `tabs`: the code

Locals `0 r₀, 1 z, 2 side, 3 oc`, `4 rw, 5 dsc, 6 S, 7 cnt, 8 runs, 9 z+1, 10 c, 11 m, 12 q, 13 ρ,
14 L, 15 tab, 16 p4, 17 p3, 18 L+1, 19` (the call result). The library at `a`: the body, `clog₄`,
`div`, `half`, `powTable`. The run `ρ-L` is stored last (it may be negative).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The oracles of the calls: `clog₄` at `a+1`, `div` at `a+2`, `half` at `a+3`, `powTable` at `a+4`. -/
def h2q3k1tpE (a : ℕ) : SmEnv where
  O p vals _ := if p = a+1 then Nat.clog 4 (vals.getD 0 0*vals.getD 1 0)
    else if p = a+2 then vals.getD 0 0 / vals.getD 1 0
    else if p = a+3 then vals.getD 0 0 / 2 else vals.getD 0 0
  Mf p vals μ := if p = a+4 then (fun z =>
    if vals.getD 0 0 ≤ z ∧ z < vals.getD 0 0 + vals.getD 1 0
    then ((vals.getD 2 0 ^ (z - vals.getD 0 0) : ℕ) : ℤ) else μ z) else μ
  Rf p vals r := if p = a+4 then r ∪ m3cells (vals.getD 0 0) (vals.getD 1 0) else r
  Tc p vals := if p = a+1 then 12*Nat.clog 4 (vals.getD 0 0*vals.getD 1 0)+20
    else if p = a+2 then 40*(vals.getD 2 0+1)
    else if p = a+3 then 60*(vals.getD 0 0 / 2)+40 else powTableTime (vals.getD 1 0)

theorem h2q3k1tpE_O (a p : ℕ) (vals : List ℕ) (μ : ℕ → ℤ) :
    (h2q3k1tpE a).O p vals μ = if p = a+1 then Nat.clog 4 (vals.getD 0 0*vals.getD 1 0)
    else if p = a+2 then vals.getD 0 0 / vals.getD 1 0
    else if p = a+3 then vals.getD 0 0 / 2 else vals.getD 0 0 := rfl

theorem h2q3k1tpE_Mf (a p : ℕ) (vals : List ℕ) (μ : ℕ → ℤ) :
    (h2q3k1tpE a).Mf p vals μ = if p = a+4 then (fun z =>
    if vals.getD 0 0 ≤ z ∧ z < vals.getD 0 0 + vals.getD 1 0
    then ((vals.getD 2 0 ^ (z - vals.getD 0 0) : ℕ) : ℤ) else μ z) else μ := rfl

theorem h2q3k1tpE_Rf (a p : ℕ) (vals : List ℕ) (r : Set ℤ) :
    (h2q3k1tpE a).Rf p vals r = if p = a+4 then r ∪ m3cells (vals.getD 0 0) (vals.getD 1 0) else r :=
  rfl

theorem h2q3k1tpE_Tc (a p : ℕ) (vals : List ℕ) :
    (h2q3k1tpE a).Tc p vals = if p = a+1 then 12*Nat.clog 4 (vals.getD 0 0*vals.getD 1 0)+20
    else if p = a+2 then 40*(vals.getD 2 0+1)
    else if p = a+3 then 60*(vals.getD 0 0 / 2)+40 else powTableTime (vals.getD 1 0) := rfl

/-- The straight-line part of `tabs`. -/
def h2q3k1tpTabsSm (a : ℕ) : List Sm :=
  [.ld 4 (v 0 +' k 1), .ld 5 (v 4 +' k 2), .ld 6 (v 5), .ld 7 (v 0 +' k 6),
   .set 8 (v 6 +' k 1), .set 9 (v 1 +' k 1),
   .call (a+1) [k 1, v 9] 10, .set 11 (v 10 +' v 10),
   .call (a+2) [v 1, v 8, v 11] 12, .set 13 (v 1 -' (v 12 *' v 8)),
   .call (a+3) [v 6] 14,
   .set 15 ((((v 3 +' (k 16 *' ((v 6 +' k 8) *' (v 6 +' k 8)))) +' (v 6 *' v 6)) +' v 7) +' v 7),
   .set 16 (v 3 +' k 8), .set 17 ((v 16 +' v 6) +' k 1),
   .st (v 3 +' k 2) (v 15), .st (v 3 +' k 3) (v 16), .st (v 3 +' k 4) (v 17),
   .set 18 (v 14 +' k 1), .call (a+4) [v 16, v 18, k 4] 19, .call (a+4) [v 17, v 14, k 3] 19]

def h2q3k1tpTabsBody (a : ℕ) : Stmt :=
  smStmt (h2q3k1tpTabsSm a) ;; .store (v 3 +' k 1) (v 13 -' v 14)

/-- The library at `a`. -/
def h2q3k1tpTabsLib (a : ℕ) : Program :=
  [h2q3k1tpTabsBody a, pcClog4Body, h2q3sDivBody, h2q3k1lHalf, powTableBody]

theorem h2q3k1tpTabsLib_get {P : Program} {a : ℕ} (h : Installed P a (h2q3k1tpTabsLib a)) :
    P[a]? = some (h2q3k1tpTabsBody a) ∧ P[a+1]? = some pcClog4Body ∧ P[a+2]? = some h2q3sDivBody ∧
    P[a+3]? = some h2q3k1lHalf ∧ P[a+4]? = some powTableBody :=
  ⟨by simpa [h2q3k1tpTabsLib] using h 0 (by simp [h2q3k1tpTabsLib]),
   by simpa [h2q3k1tpTabsLib] using h 1 (by simp [h2q3k1tpTabsLib]),
   by simpa [h2q3k1tpTabsLib] using h 2 (by simp [h2q3k1tpTabsLib]),
   by simpa [h2q3k1tpTabsLib] using h 3 (by simp [h2q3k1tpTabsLib]),
   by simpa [h2q3k1tpTabsLib] using h 4 (by simp [h2q3k1tpTabsLib])⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aTopTabsRun` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a `top`, `tabs`: the registers, memory and live set after the straight line
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The tab address of the reader record. -/
def h2q3k1tpTabV (oc S cnt : ℕ) : ℕ := oc+16*((S+8)*(S+8))+S*S+cnt+cnt

theorem h2q3k1tpTabV_eq (oc S cnt : ℕ) : h2q3k1tpTabV oc S cnt = h2q3k1aTab oc S cnt := by
  unfold h2q3k1tpTabV h2q3k1aTab h2q3k1aTb h2q3k1aLc; ring

/-- The registers after the straight line. -/
theorem h2q3k1tpTabs_regs (a S cnt r0 z side oc rw dsc : ℕ) (μ : ℕ → ℤ) (r : Set ℤ)
    (hm1 : μ (r0+1) = rw) (hm2 : μ (rw+2) = dsc) (hm3 : μ dsc = S) (hm4 : μ (r0+6) = cnt) :
    let s := smRun (h2q3k1tpE a) (h2q3k1tpTabsSm a) (m3init [r0, z, side, oc] μ r)
    s.ρ 0 = r0 ∧ s.ρ 1 = z ∧ s.ρ 3 = oc ∧ s.ρ 6 = S ∧ s.ρ 8 = S+1 ∧
    s.ρ 10 = Nat.clog 4 (z+1) ∧ s.ρ 11 = Nat.clog 4 (z+1)+Nat.clog 4 (z+1) ∧
    s.ρ 12 = z/(S+1) ∧ s.ρ 13 = z-z/(S+1)*(S+1) ∧ s.ρ 14 = S/2 ∧
    s.ρ 15 = h2q3k1tpTabV oc S cnt ∧ s.ρ 16 = oc+8 ∧ s.ρ 17 = oc+8+S+1 ∧ s.ρ 18 = S/2+1 := by
  intro s
  simp [s, h2q3k1tpTabsSm, smRun, Sm.step, slEv, m3init, Function.update_apply, h2q3k1tpE_O,
    h2q3k1tpE_Mf, hm1, hm2, hm3, hm4, h2q3k1tpTabV]

/-- The memory after the straight line. -/
theorem h2q3k1tpTabs_mem (a S cnt r0 z side oc rw dsc : ℕ) (μ : ℕ → ℤ) (r : Set ℤ)
    (hm1 : μ (r0+1) = rw) (hm2 : μ (rw+2) = dsc) (hm3 : μ dsc = S) (hm4 : μ (r0+6) = cnt) :
    (smRun (h2q3k1tpE a) (h2q3k1tpTabsSm a) (m3init [r0, z, side, oc] μ r)).μ = fun y =>
      if oc+8+S+1 ≤ y ∧ y < oc+8+S+1+S/2 then ((3^(y-(oc+8+S+1)) : ℕ) : ℤ)
      else if oc+8 ≤ y ∧ y < oc+8+(S/2+1) then ((4^(y-(oc+8)) : ℕ) : ℤ)
      else if y = oc+4 then ((oc+8+S+1 : ℕ) : ℤ) else if y = oc+3 then ((oc+8 : ℕ) : ℤ)
      else if y = oc+2 then ((h2q3k1tpTabV oc S cnt : ℕ) : ℤ) else μ y := by
  funext y
  simp [h2q3k1tpTabsSm, smRun, Sm.step, slEv, m3init, Function.update_apply, h2q3k1tpE_O,
    h2q3k1tpE_Mf, hm1, hm2, hm3, hm4, h2q3k1tpTabV]

/-- The live set after the straight line. -/
theorem h2q3k1tpTabs_live (a S cnt r0 z side oc rw dsc : ℕ) (μ : ℕ → ℤ) (r : Set ℤ)
    (hm1 : μ (r0+1) = rw) (hm2 : μ (rw+2) = dsc) (hm3 : μ dsc = S) (hm4 : μ (r0+6) = cnt) :
    (smRun (h2q3k1tpE a) (h2q3k1tpTabsSm a) (m3init [r0, z, side, oc] μ r)).r =
      insert ((oc : ℤ)+4) (insert ((oc : ℤ)+3) (insert ((oc : ℤ)+2) r)) ∪
        m3cells (oc+8) (S/2+1) ∪ m3cells (oc+8+S+1) (S/2) := by
  simp [h2q3k1tpTabsSm, smRun, Sm.step, slEv, m3init, Function.update_apply, h2q3k1tpE_O,
    h2q3k1tpE_Rf, hm1, hm2, hm3, hm4]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aTopTabsOk` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a `top`, `tabs`: the straight line is `smOk`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3k1tpTabs_ok {lim : Limits} {P : Program} {d a B S L cnt r0 z side oc rw dsc : ℕ}
    {μ : ℕ → ℤ} {r : Set ℤ}
    (hm1 : μ (r0+1) = rw) (hm2 : μ (rw+2) = dsc) (hm3 : μ dsc = S) (hm4 : μ (r0+6) = cnt)
    (hL : S = 2*L) (hStd : Std lim)
    (hB : (B : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (l1 : (r0 : ℤ)+1 ∈ r) (l2 : (rw : ℤ)+2 ∈ r) (l3 : (dsc : ℤ) ∈ r) (l4 : (r0 : ℤ)+6 ∈ r)
    (s1 : r0+1 < lim.space) (s2 : rw+2 < lim.space) (s3 : dsc < lim.space)
    (s4 : r0+6 < lim.space)
    (b1 : r0+6 ≤ B) (b2 : rw+2 ≤ B) (hz : z+1 ≤ B) (h4B : 4 ≤ B)
    (hc : Nat.clog 4 (z+1)+Nat.clog 4 (z+1) ≤ B) (h4c : 4^(Nat.clog 4 (z+1)) ≤ B)
    (hfit : oc+16*((S+8)*(S+8))+S*S+cnt+cnt+16 ≤ B) (hS8U : S+8 ≤ (S+8)*(S+8))
    (hsp : oc+16*((S+8)*(S+8))+S*S+cnt+cnt+16 ≤ lim.space) (hspB : lim.space ≤ B)
    (hdw : ((2*((S+1)*2^(Nat.clog 4 (z+1)+Nat.clog 4 (z+1))) : ℕ) : ℤ) ≤ lim.word)
    (hpow4 : ∀ j ≤ L+1, ((4 ^ j : ℕ) : ℤ) ≤ lim.word) (hpow3 : ∀ j ≤ L, ((3 ^ j : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hSw : (S : ℤ) ≤ lim.word) (hBL : 4*L+4 ≤ B)
    (hPc : P[a+1]? = some pcClog4Body) (hPd : P[a+2]? = some h2q3sDivBody)
    (hPh : P[a+3]? = some h2q3k1lHalf) (hPm : P[a+4]? = some powTableBody) :
    smOk (h2q3k1tpE a) lim P d B (h2q3k1tpTabsSm a) (m3init [r0, z, side, oc] μ r) := by
  have hqz : z/(S+1)*(S+1) ≤ z := Nat.div_mul_le_self _ _
  have hh : S/2 = L := by omega
  simp [hh, h2q3k1tpTabsSm, smOk, Sm.ok, smRun, Sm.step, slRok, slEv, m3init, Function.update_apply,
    h2q3k1tpE_O, h2q3k1tpE_Mf, h2q3k1tpE_Rf, hm1, hm2, hm3, hm4]
  and_intros
  all_goals try omega
  all_goals try assumption
  · intro r0' hr
    refine (l2_clog_imeets (B := B) hPc hB (by simpa using h4c) h4B).mono ?_ ?_
    · simp [h2q3k1tpE_Tc]
    · rintro ret μ' r' ⟨h1, h2, h3⟩
      exact ⟨by rw [h1]; simp, h2, hr.trans h3⟩
  · intro r0' hr
    have hN : z < (S+1)*2^(Nat.clog 4 (z+1)+Nat.clog 4 (z+1)) := by
      have h1 := Nat.le_pow_clog (b := 4) (by norm_num) (z+1)
      have h2 : 4^(Nat.clog 4 (z+1)) = 2^(Nat.clog 4 (z+1)+Nat.clog 4 (z+1)) := by
        rw [← two_mul, pow_mul]; norm_num
      have h3 : 1 ≤ S+1 := by omega
      calc z < 4^(Nat.clog 4 (z+1)) := by omega
        _ = 1*2^(Nat.clog 4 (z+1)+Nat.clog 4 (z+1)) := by rw [h2, one_mul]
        _ ≤ _ := Nat.mul_le_mul_right _ h3
    have hm : ((Nat.clog 4 (z+1)+Nat.clog 4 (z+1) : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hc) hB
    have h := h2q3bDiv_imeets (lim := lim) (P := P) (d := d) (pDiv := a+2) (N := z) (D := S+1)
      (m := Nat.clog 4 (z+1)+Nat.clog 4 (z+1)) (μ := μ) (r := r0') hStd (by omega) hPd hN hdw hm
    push_cast at h
    refine h.mono ?_ ?_
    · simp [h2q3k1tpE_Tc]
    · rintro ret μ' r' ⟨h1, h2, h3⟩
      exact ⟨by first | exact h1 | simpa using h1, h2, by rw [h3]; exact hr⟩
  · intro r0' hr
    subst hL
    refine (h2q3k1l_half_imeets (E := h2q3k1tpE a) hB hPh L hBL μ r0' (by exact_mod_cast hSw)).mono ?_ ?_
    · simp [h2q3k1tpE_Tc]
    · rintro ret μ' r' ⟨h1, h2, h3⟩
      exact ⟨by first | exact h1 | simpa using h1, h2, hr.trans h3⟩
  · intro r0' hr
    refine (h2q3k1l_pow_call (s := insert ((oc : ℤ)+4) (insert ((oc : ℤ)+3) (insert ((oc : ℤ)+2) r)))
      (r0 := r0') (dst := oc+8) (L := L+1) (bs := 4) hPm hsw (by omega) hpow4 hr).mono ?_ ?_
    · simp [h2q3k1tpE_Tc]
    · rintro ret μ' r' ⟨h1, h2, h3⟩
      refine ⟨by rw [h1]; push_cast; try rfl, by simpa [Function.update_apply] using h2, ?_, ?_⟩
      · exact (Set.union_subset_iff.mp h3).1
      · exact (Set.union_subset_iff.mp h3).2
  · intro r0' hr hc'
    refine (h2q3k1l_pow_call (s := insert ((oc : ℤ)+4) (insert ((oc : ℤ)+3) (insert ((oc : ℤ)+2) r)) ∪
      m3cells (oc+8) (L+1)) (r0 := r0') (dst := oc+8+S+1) (L := L) (bs := 3) hPm hsw (by omega) hpow3 (Set.union_subset hr hc')).mono ?_ ?_
    · simp [h2q3k1tpE_Tc]
    · rintro ret μ' r' ⟨h1, h2, h3⟩
      obtain ⟨h3', h3c⟩ := Set.union_subset_iff.mp h3
      obtain ⟨h3a, h3b⟩ := Set.union_subset_iff.mp h3'
      exact ⟨by rw [h1]; push_cast; try rfl, by simpa [Function.update_apply] using h2, ⟨h3a, h3b⟩, h3c⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aTopTabsIEnds` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a `top`, `tabs`: the body as an `IEnds`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The final store `M[oc+1] := ρ-L`. -/
theorem h2q3k1tp_store_run {lim : Limits} {P : Program} {d : ℕ} {σ : State} {r : Set ℤ}
    {T oc ρ L : ℕ} {Q : State → Set ℤ → Prop} (h3 : σ.loc 3 = oc) (h13 : σ.loc 13 = ρ)
    (h14 : σ.loc 14 = L) (hsp : oc+1 < lim.space) (hw : ((oc+1 : ℕ) : ℤ) ≤ lim.word)
    (hρ : |(ρ : ℤ)-L| ≤ lim.word) (h1 : (1 : ℤ) ≤ lim.word) (hT : 10 ≤ T)
    (h : Q { σ with mem := Function.update σ.mem (oc+1) ((ρ : ℤ)-L) } (insert ((oc+1 : ℕ) : ℤ) r)) :
    IEnds lim P d (.store (v 3 +' k 1) (v 13 -' v 14)) σ r T Q := by
  refine IEnds.store ?_ ?_ ?_ (reads_reg (by decide)) (reads_reg (by decide))
    (by simp [Expr.cost]; omega) ?_
  · simp [Expr.Safe, Expr.val, Op.eval, h3]
    refine ⟨h1, ?_⟩
    rw [abs_of_nonneg (by positivity)]; push_cast at hw; linarith
  · simp [Expr.Safe, Expr.val, Op.eval, h13, h14]
    exact hρ
  · simp [Expr.val, Op.eval, h3, Limits.Addr]; omega
  · simpa [Expr.val, Op.eval, h3, h13, h14] using h

theorem h2q3k1tpTabs_cost (a S cnt r0 z side oc rw dsc : ℕ) (μ : ℕ → ℤ) (r : Set ℤ)
    (hm1 : μ (r0+1) = rw) (hm2 : μ (rw+2) = dsc) (hm3 : μ dsc = S) (hm4 : μ (r0+6) = cnt) :
    smCost (h2q3k1tpE a) (h2q3k1tpTabsSm a) (m3init [r0, z, side, oc] μ r) ≤
      500+92*Nat.clog 4 (z+1)+70*S := by
  simp [h2q3k1tpTabsSm, smCost, Sm.cost, Expr.cost, smRun, Sm.step, slEv, m3init, Function.update_apply,
    h2q3k1tpE_O, h2q3k1tpE_Mf, h2q3k1tpE_Tc, powTableTime, hm1, hm2, hm3, hm4]
  omega

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aTopTabsFacts` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a `top`, `tabs`: the facts read from the records
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The cells read by `tabs` (and `key`) in the current memory. -/
theorem h2q3k1tp_reads {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {d : ℕ} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem₀ mem : ℕ → ℤ} {live₀ live : Set ℤ}
    {o : H2Q3KObj x hp} {oc : ℕ}
    (h : H2Q3K1aPre Q ps lim d hn source plan b hb mem₀ mem live₀ live o oc) :
    mem (o.r₀+1) = o.rw ∧ mem (o.rw+2) = o.dsc ∧ mem o.dsc = h2QSites x hp ∧
    mem (o.r₀+6) = o.D.count ∧ mem (o.r₀+7) = (mid x hp : ℤ) ∧ mem (o.r₀+9) = (b : ℤ) ∧
    ((o.r₀+1 : ℕ) : ℤ) ∈ live ∧ ((o.rw+2 : ℕ) : ℤ) ∈ live ∧ ((o.dsc : ℕ) : ℤ) ∈ live ∧
    ((o.r₀+6 : ℕ) : ℤ) ∈ live ∧ ((o.r₀+7 : ℕ) : ℤ) ∈ live ∧ ((o.r₀+9 : ℕ) : ℤ) ∈ live ∧
    o.r₀+10 ≤ oc ∧ o.rw+2 < oc ∧ o.dsc < oc := by
  obtain ⟨hRec, hStd, hd, hfr, hsp, hW, hlow, hlive⟩ := h
  have hrf := h2q3k1bl_rec_facts hRec
  obtain ⟨g1, g2, g3, -, -, g6, g7, g8, g9, g10, g11, -⟩ := hrf
  have hSeg := hRec.1
  have hSp := hRec.2.1
  have tr : ∀ y < oc, ∀ c : ℤ, mem₀ y = c → mem y = c := fun y hy c h => by rw [hlow y hy]; exact h
  refine ⟨tr _ (by omega) _ g1, tr _ (by omega) _ g2, tr _ (by omega) _ g3, ?_, ?_, ?_,
    hlive g9, hlive g10, hlive g11, ?_, ?_, ?_, by omega, by omega, by omega⟩
  · exact tr _ (by omega) _ (by simpa using hSeg 6 (by simp))
  · exact tr _ (by omega) _ (by simpa using hSeg 7 (by simp))
  · exact tr _ (by omega) _ (by simpa using hSeg 9 (by simp))
  · exact hlive (by simpa using hSp 6 (by norm_num) (by norm_num))
  · exact hlive (by simpa using hSp 7 (by norm_num) (by norm_num))
  · exact hlive (by simpa using hSp 9 (by norm_num) (by norm_num))

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aTopTabsPost` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a `top`, `tabs`: the postcondition from the final memory and live set
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The final memory of `tabs`. -/
def h2q3k1tpTabsMem (μ : ℕ → ℤ) (oc S cnt L ρ : ℕ) : ℕ → ℤ :=
  Function.update (fun y =>
      if oc+8+S+1 ≤ y ∧ y < oc+8+S+1+L then ((3^(y-(oc+8+S+1)) : ℕ) : ℤ)
      else if oc+8 ≤ y ∧ y < oc+8+(L+1) then ((4^(y-(oc+8)) : ℕ) : ℤ)
      else if y = oc+4 then ((oc+8+S+1 : ℕ) : ℤ) else if y = oc+3 then ((oc+8 : ℕ) : ℤ)
      else if y = oc+2 then ((h2q3k1tpTabV oc S cnt : ℕ) : ℤ) else μ y) (oc+1) ((ρ : ℤ)-L)

theorem h2q3k1tp_post_mem (μ : ℕ → ℤ) (oc S cnt L ρ : ℕ) (hS : S = 2*L) :
    (∀ y, (y < oc ∨ h2q3k1aLc oc S ≤ y) → h2q3k1tpTabsMem μ oc S cnt L ρ y = μ y) ∧
    h2q3k1tpTabsMem μ oc S cnt L ρ (oc+1) = (ρ : ℤ)-L ∧
    Seg (h2q3k1tpTabsMem μ oc S cnt L ρ) (oc+2)
      [((h2q3k1aTab oc S cnt : ℕ) : ℤ),((oc+8 : ℕ) : ℤ),((oc+8+(S+1) : ℕ) : ℤ)] ∧
    Seg (h2q3k1tpTabsMem μ oc S cnt L ρ) (oc+8) (powList 4 (L+1)) ∧
    Seg (h2q3k1tpTabsMem μ oc S cnt L ρ) (oc+8+(S+1)) (powList 3 L) := by
  have hsq : S+8 ≤ (S+8)*(S+8) := Nat.le_mul_self _
  have hlc : h2q3k1aLc oc S = oc+16*((S+8)*(S+8)) := by unfold h2q3k1aLc; ring
  refine ⟨fun y hy => ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlc] at hy
    unfold h2q3k1tpTabsMem
    rw [Function.update_of_ne (by omega)]
    split_ifs <;> first | rfl | omega
  · simp [h2q3k1tpTabsMem]
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    interval_cases i <;>
      simp [h2q3k1tpTabsMem, Function.update_apply, h2q3k1tpTabV_eq] <;> omega
  · intro i hi
    simp only [powList, List.length_map, List.length_range] at hi
    simp only [powList, List.getElem_map, List.getElem_range, h2q3k1tpTabsMem, Function.update_apply]
    split_ifs <;> first | omega | simp
  · intro i hi
    simp only [powList, List.length_map, List.length_range] at hi
    simp only [powList, List.getElem_map, List.getElem_range, h2q3k1tpTabsMem, Function.update_apply]
    split_ifs <;> first | omega | (simp; omega)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aTopTabsCore` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a `top`, `tabs`: the body as an `IEnds` on plain naturals
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxHeartbeats 400000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3k1tpTabs_core {lim : Limits} {P : Program} {d a B S L cnt r0 z side oc rw dsc : ℕ}
    {μ : ℕ → ℤ} {r : Set ℤ}
    (hm1 : μ (r0+1) = rw) (hm2 : μ (rw+2) = dsc) (hm3 : μ dsc = S) (hm4 : μ (r0+6) = cnt)
    (hL : S = 2*L) (hStd : Std lim)
    (hB : (B : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (l1 : (r0 : ℤ)+1 ∈ r) (l2 : (rw : ℤ)+2 ∈ r) (l3 : (dsc : ℤ) ∈ r) (l4 : (r0 : ℤ)+6 ∈ r)
    (s1 : r0+1 < lim.space) (s2 : rw+2 < lim.space) (s3 : dsc < lim.space)
    (s4 : r0+6 < lim.space)
    (b1 : r0+6 ≤ B) (b2 : rw+2 ≤ B) (hz : z+1 ≤ B) (h4B : 4 ≤ B)
    (hc : Nat.clog 4 (z+1)+Nat.clog 4 (z+1) ≤ B) (h4c : 4^(Nat.clog 4 (z+1)) ≤ B)
    (hfit : oc+16*((S+8)*(S+8))+S*S+cnt+cnt+16 ≤ B) (hS8U : S+8 ≤ (S+8)*(S+8))
    (hsp : oc+16*((S+8)*(S+8))+S*S+cnt+cnt+16 ≤ lim.space) (hspB : lim.space ≤ B)
    (hdw : ((2*((S+1)*2^(Nat.clog 4 (z+1)+Nat.clog 4 (z+1))) : ℕ) : ℤ) ≤ lim.word)
    (hpow4 : ∀ j ≤ L+1, ((4 ^ j : ℕ) : ℤ) ≤ lim.word) (hpow3 : ∀ j ≤ L, ((3 ^ j : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hSw : (S : ℤ) ≤ lim.word) (hBL : 4*L+4 ≤ B)
    (hPc : P[a+1]? = some pcClog4Body) (hPd : P[a+2]? = some h2q3sDivBody)
    (hPh : P[a+3]? = some h2q3k1lHalf) (hPm : P[a+4]? = some powTableBody) :
    IEnds lim P d (h2q3k1tpTabsBody a) (m3init [r0, z, side, oc] μ r).σ r
      (520+92*Nat.clog 4 (z+1)+70*S) fun σ' r' =>
      σ'.mem = h2q3k1tpTabsMem μ oc S cnt L (z-z/(S+1)*(S+1)) ∧
      insert ((oc+1 : ℕ) : ℤ) (insert ((oc : ℤ)+4) (insert ((oc : ℤ)+3) (insert ((oc : ℤ)+2) r)) ∪
        m3cells (oc+8) (L+1) ∪ m3cells (oc+8+S+1) L) ⊆ r' := by
  have hok := h2q3k1tpTabs_ok (B := B) (S := S) (L := L) (cnt := cnt) (r0 := r0) (z := z)
    (side := side) (oc := oc) (rw := rw) (dsc := dsc) (μ := μ) (r := r) hm1 hm2 hm3 hm4 hL hStd hB hd
    l1 l2 l3 l4 s1 s2 s3 s4 b1 b2 hz h4B hc h4c hfit hS8U hsp hspB hdw hpow4 hpow3 hsw hSw hBL
    hPc hPd hPh hPm
  have hreg := h2q3k1tpTabs_regs a S cnt r0 z side oc rw dsc μ r hm1 hm2 hm3 hm4
  have hmem := h2q3k1tpTabs_mem a S cnt r0 z side oc rw dsc μ r hm1 hm2 hm3 hm4
  have hliv := h2q3k1tpTabs_live a S cnt r0 z side oc rw dsc μ r hm1 hm2 hm3 hm4
  have hcost := h2q3k1tpTabs_cost a S cnt r0 z side oc rw dsc μ r hm1 hm2 hm3 hm4
  have hhalf : S/2 = L := by omega
  have hI := smIEnds (h2q3k1tpE a) hB (h2q3k1tpTabsSm a) (m3init [r0, z, side, oc] μ r) r
    (Set.Subset.refl _) hok
  unfold h2q3k1tpTabsBody
  generalize hT : smCost (h2q3k1tpE a) (h2q3k1tpTabsSm a) (m3init [r0, z, side, oc] μ r) = T0 at hI hcost
  refine IEnds.mono (T := T0+20) ?_ (by omega) (fun _ _ h => h)
  refine IEnds.seq T0 hI ?_ (by omega)
  rintro σ' r' ⟨rfl, hr'⟩
  obtain ⟨r0e, r1e, r3e, r6e, r8e, r10e, r11e, r12e, r13e, r14e, r15e, r16e, r17e, r18e⟩ := hreg
  rw [hhalf] at r14e
  have hq : z/(S+1)*(S+1) ≤ z := Nat.div_mul_le_self _ _
  have hSd : 0 < lim.word := by have := hStd.const_le; omega
  refine h2q3k1tp_store_run (oc := oc) (ρ := z-z/(S+1)*(S+1)) (L := L) ?_ ?_ ?_ (by omega) ?_ ?_ ?_ (by omega) ?_
  · simp [SlSt.σ, r3e]
  · simp [SlSt.σ, r13e]
  · simp [SlSt.σ, r14e]
  · push_cast; omega
  · have hρ : z-z/(S+1)*(S+1) ≤ S := by
      have h1 := Nat.mod_lt z (show 0 < S+1 by omega)
      have h2 := Nat.mod_add_div z (S+1)
      have h3 : (S+1)*(z/(S+1)) = z/(S+1)*(S+1) := Nat.mul_comm _ _
      omega
    generalize z-z/(S+1)*(S+1) = ρ at hρ ⊢
    rw [abs_le]
    have : (ρ : ℤ) ≤ S := by exact_mod_cast hρ
    have h0 : (0 : ℤ) ≤ lim.word := by have := hStd.const_le; omega
    have : (L : ℤ) ≤ S := by exact_mod_cast (by omega : L ≤ S)
    constructor <;> omega
  · have := hStd.const_le; omega
  · refine ⟨?_, ?_⟩
    · show Function.update (smRun (h2q3k1tpE a) (h2q3k1tpTabsSm a) (m3init [r0, z, side, oc] μ r)).μ _ _ = _
      rw [hmem, hhalf]
      simp only [h2q3k1tpTabsMem]
    · rw [hliv, hhalf] at hr'
      exact Set.insert_subset_insert hr'

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aTopTabsLive` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a `top`, `tabs`: the live-set part of the postcondition
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3k1tp_post_live {r r' : Set ℤ} {oc S L : ℕ}
    (h : insert ((oc+1 : ℕ) : ℤ) (insert ((oc : ℤ)+4) (insert ((oc : ℤ)+3) (insert ((oc : ℤ)+2) r)) ∪
        m3cells (oc+8) (L+1) ∪ m3cells (oc+8+S+1) L) ⊆ r') :
    ((oc+1 : ℕ) : ℤ) ∈ r' ∧ oracleLightDenseSpan r' ((oc+2 : ℕ) : ℤ) 3 ∧
    oracleLightDenseSpan r' ((oc+8 : ℕ) : ℤ) ((L+1 : ℕ) : ℤ) ∧
    oracleLightDenseSpan r' ((oc+8+(S+1) : ℕ) : ℤ) (L : ℤ) ∧ r ⊆ r' := by
  have key : ∀ z : ℤ, z ∈ insert ((oc+1 : ℕ) : ℤ) (insert ((oc : ℤ)+4) (insert ((oc : ℤ)+3) (insert ((oc : ℤ)+2) r)) ∪
        m3cells (oc+8) (L+1) ∪ m3cells (oc+8+S+1) L) → z ∈ r' := fun z hz => h hz
  refine ⟨key _ (Set.mem_insert _ _), fun i h0 hi => key _ ?_, fun i h0 hi => key _ ?_,
    fun i h0 hi => key _ ?_, fun z hz => key _ ?_⟩
  · have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp <;> omega
  · simp only [Set.mem_insert_iff, Set.mem_union, m3cells, Set.mem_ofPred_eq]
    right; left; right; push_cast at hi ⊢; constructor <;> omega
  · simp only [Set.mem_insert_iff, Set.mem_union, m3cells, Set.mem_ofPred_eq]
    right; right; push_cast at hi ⊢; constructor <;> omega
  · exact Set.mem_insert_of_mem _ (Set.mem_union_left _ (Set.mem_union_left _
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hz)))))

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aTopTabsDone` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a `top`, `tabs`: the specification
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 6000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3k1tp_run_eq (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (z : Fin (h2QReqs x hp)) :
    ((finProdFinEquiv.symm z).2.val : ℕ) = z.val - z.val/(h2QSites x hp+1)*(h2QSites x hp+1) := by
  have e : ((finProdFinEquiv.symm z).2.val : ℕ) = z.val % (h2QSites x hp+1) := by
    simp [finProdFinEquiv, Fin.modNat, runs, h2q3k1tp_sites_eq x hp]
  rw [e]
  have h2 := Nat.mod_add_div z.val (h2QSites x hp+1)
  have h3 : (h2QSites x hp+1)*(z.val/(h2QSites x hp+1)) = z.val/(h2QSites x hp+1)*(h2QSites x hp+1) :=
    Nat.mul_comm _ _
  omega

theorem h2q3k1tp_tabs_spec (Q : H2MDictReq) (ps : PlanStage) (a : ℕ) (P : Program)
    (hinst : Installed P a (h2q3k1tpTabsLib a)) : H2Q3K1aTpTabsSpec Q ps 1000 a P := by
  obtain ⟨hB0, hPc, hPd, hPh, hPm⟩ := h2q3k1tpTabsLib_get hinst
  intro lim d x _ hp hn source plan b hb mem₀ mem live₀ live o z right oc hPre
  have hreads := h2q3k1tp_reads hPre
  obtain ⟨m1, m2, m3, m4, -, -, l1, l2, l3, l4, -, -, hr10, hrw, hdsc⟩ := hreads
  obtain ⟨hRec, hStd, hd, hfr, hsp, hW, hlow, hlive⟩ := hPre
  obtain ⟨hs1, hpn, hsp4⟩ := h2q3kw_of_rec hRec
  have hS : h2QSites x hp = 2*(mid x hp+outer x hp) := h2q3k1tp_sites_eq x hp
  have hcnt12 := h2Q3KT_twelve_le_done hRec
  have hdiv := h2q3k1tp_div_word x hp hn hs1 hpn hsp4 z
  have hzle := h2q3k1tp_z_le x hp hn hs1 z
  have hW1 := h2q3k1tp_pow_mul_le x hp hpn hsp4 1 3 (by norm_num) (by norm_num)
  have hW2 := h2q3k1tp_pow_mul_le x hp hpn hsp4 1 0 (by norm_num) (by norm_num)
  have hW3 := h2q3km_pow_le_W x hp hpn hsp4 1 2 (by norm_num) (by norm_num)
  have hclog := h2q3k1tp_clog_le x hp hn hs1 z
  have hCW : h2Q3KColWs o.D = 64*(o.D.count+1)*(h2QSites x hp+8)^2+4096*(h2QSites x hp+8)^2 := rfl
  have hsw := hStd.space_le
  have hw100 := hStd.const_le
  have hWw : ((h2Q3KW x : ℕ) : ℤ) ≤ lim.word := hW
  have hWB : ∀ n : ℕ, n ≤ h2Q3KW x → (n : ℤ) ≤ lim.word := fun n hn' =>
    le_trans (by exact_mod_cast hn') hWw
  have hY : h2Q3KY o.D = (o.D.count+1)*(h2QSites x hp+1)^4+(Nat.log 2 x.n+1) := rfl
  have hrun := h2q3k1tp_run_eq x hp z
  have hRunDef : h2q3k1aRun z = ((finProdFinEquiv.symm z).2.val : ℤ)-((mid x hp+outer x hp : ℕ) : ℤ) := rfl
  have hLc : h2q3k1aLc oc (h2QSites x hp) = oc+16*((h2QSites x hp+8)*(h2QSites x hp+8)) := by
    unfold h2q3k1aLc; ring
  generalize hSd : h2QSites x hp = S at *
  generalize hLd : mid x hp+outer x hp = L at *
  obtain ⟨c, hcd⟩ : ∃ c, c = Nat.clog 4 (z.val+1) := ⟨_, rfl⟩
  rw [← hcd] at hdiv hclog
  have hw0 : (0 : ℤ) ≤ lim.word := by omega
  have hBB : ((lim.word.toNat : ℕ) : ℤ) = lim.word := Int.toNat_of_nonneg hw0
  set B := lim.word.toNat with hBdef
  have hU : (S+8)*(S+8) = (S+8)^2 := by ring
  have hU64 : 64 ≤ (S+8)*(S+8) :=
    le_trans (by norm_num) (Nat.mul_le_mul (show 8 ≤ S+8 by omega) (show 8 ≤ S+8 by omega))
  have hSS : S*S ≤ (S+8)*(S+8) := Nat.mul_le_mul (by omega) (by omega)
  have hspc : oc+16*((S+8)*(S+8))+S*S+o.D.count+o.D.count+16 ≤ lim.space := by
    rw [hCW, ← hU] at hsp
    generalize (S+8)*(S+8) = U at *
    nlinarith [Nat.zero_le (o.D.count*U)]
  have hocsp : oc+16 ≤ lim.space := by omega
  have hz1 : z.val+1 ≤ h2Q3KW x := by
    have h1 : x.n^3 ≤ (x.n+1)^3 := Nat.pow_le_pow_left (by omega) 3
    have h2 : S+1 ≤ 2^S := Nat.lt_two_pow_self
    calc z.val+1 ≤ x.n^3*(S+1) := hzle
      _ ≤ (x.n+1)^3*2^S := Nat.mul_le_mul h1 h2
      _ = 2^(1*S)*(x.n+1)^3 := by ring
      _ ≤ _ := hW1
  have h2c : 2^(c+c) ≤ (S+1)*2^(c+c) := Nat.le_mul_of_pos_left _ (by omega)
  have hcc : c+c < 2^(c+c) := Nat.lt_two_pow_self
  have h4c : 4^c = 2^(c+c) := by rw [← two_mul, pow_mul]; norm_num
  have hpw4 : 4^(L+1) ≤ h2Q3KW x := by
    have : 4^(L+1) = 2^(1*S+2) := by
      rw [show (4:ℕ) = 2^2 by norm_num, ← pow_mul]; congr 1; omega
    rw [this]; exact hW3
  have hLS : L < 2^S := by
    have := Nat.lt_two_pow_self (n := L)
    exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hSS2 : S < 2^S := Nat.lt_two_pow_self
  have h2S : 2^(1*S) ≤ h2Q3KW x := by simpa using hW2
  have hbody : IEnds lim P d (h2q3k1tpTabsBody a) (m3init [o.r₀, z.val, (if right then 1 else 0), oc] mem live).σ
      live (520+92*Nat.clog 4 (z.val+1)+70*S) _ :=
    h2q3k1tpTabs_core (a := a) (P := P) (B := B) (S := S) (L := L) (cnt := o.D.count) (r0 := o.r₀) (z := z.val)
      (side := if right then 1 else 0) (oc := oc) (rw := o.rw) (dsc := o.dsc) (μ := mem) (r := live)
      m1 m2 m3 m4 hS hStd hBB.le (by omega)
      (by exact_mod_cast l1) (by exact_mod_cast l2) (by exact_mod_cast l3) (by exact_mod_cast l4)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by have := hWB _ hz1; omega) (by omega)
      (by have := hWB _ (le_trans (by omega : c+c ≤ 2*((S+1)*2^(c+c))) hdiv); rw [← hcd]; omega)
      (by have := hWB _ (le_trans (by omega : 4^c ≤ 2*((S+1)*2^(c+c))) hdiv); rw [← hcd]; omega)
      (by omega) (Nat.le_mul_self _) hspc (by omega) (by rw [← hcd]; exact hWB _ hdiv)
      (fun j hj => by
        have h3 : 4^j ≤ 4^(L+1) := Nat.pow_le_pow_right (by norm_num) hj
        exact hWB _ (h3.trans hpw4))
      (fun j hj => by
        have h3 : 3^j ≤ 4^(L+1) := le_trans (Nat.pow_le_pow_left (by norm_num : 3 ≤ 4) j)
          (Nat.pow_le_pow_right (by norm_num) (by omega))
        exact hWB _ (h3.trans hpw4))
      hsw (hWB _ (le_trans hSS2.le (by simpa using h2S))) (by have := hWB _ hW3; have e : 2^(1*S+2) = 4*2^S := (by ring); omega)
      hPc hPd hPh hPm
  refine IMeets.of_body hB0 ?_
  have hσ : (⟨frame [(o.r₀ : ℤ), (z.val : ℤ), (if right then 1 else 0), (oc : ℤ)], mem⟩ : State) =
      (m3init [o.r₀, z.val, (if right then 1 else 0), oc] mem live).σ := by
    rw [m3init_σ]; cases right <;> simp
  rw [hσ]
  have hYb : 520+92*Nat.clog 4 (z.val+1)+70*S ≤ 1000*h2Q3KY o.D := by
    rw [hY]
    have h1 : S+1 ≤ (o.D.count+1)*(S+1)^4 :=
      le_trans (Nat.le_self_pow (by norm_num) _) (Nat.le_mul_of_pos_left _ (by omega))
    rw [← hcd] at hbody ⊢
    omega
  refine IEnds.mono hbody hYb ?_
  rintro σ' r' ⟨hm', hr'⟩
  obtain ⟨p1, p2, p3, p4, p5⟩ := h2q3k1tp_post_mem mem oc S o.D.count L
    (z.val-z.val/(S+1)*(S+1)) hS
  obtain ⟨q1, q2, q3, q4, q5⟩ := h2q3k1tp_post_live hr'
  have hρ : z.val-z.val/(S+1)*(S+1) ≤ S := by
    have h1 := Nat.mod_lt z.val (show 0 < S+1 by omega)
    have h2 := Nat.mod_add_div z.val (S+1)
    have h3 : (S+1)*(z.val/(S+1)) = z.val/(S+1)*(S+1) := Nat.mul_comm _ _
    omega
  have hrunv : h2q3k1aRun z = ((z.val-z.val/(S+1)*(S+1) : ℕ) : ℤ)-(L : ℤ) := by
    rw [hRunDef, hrun]
  rw [hm']
  have habs : |h2q3k1aRun z| ≤ lim.word := by
    rw [hrunv, abs_le]
    generalize z.val-z.val/(S+1)*(S+1) = ρ at hρ ⊢
    have h1 : (ρ : ℤ) ≤ S := by exact_mod_cast hρ
    have h2 : (L : ℤ) ≤ S := by exact_mod_cast (by omega : L ≤ S)
    have h3 : (S : ℤ) ≤ lim.word := hWB _ (le_trans hSS2.le (by simpa using h2S))
    constructor <;> omega
  refine ⟨fun y hy => p1 y hy, q5, habs, ?_, q1, p3, q2, p4, ?_, p5, ?_⟩
  · rw [p2, hrunv]
  · simpa using q3
  · simpa using q4

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aTopTabs` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a `top`: the leaf `tabs`

Status: proved (`h2q3k1atp_tabs_done`). Code `TopTabsCode`, runs `TopTabsRun`, `TopTabsOk`,
`TopTabsIEnds`, `TopTabsCore`, post `TopTabsPost`, `TopTabsLive`, spec `TopTabsDone`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3k1atp_tabs_done : type_of% @h2q3k1atp_tabs := by
  intro Q ps
  refine ⟨1000, ⟨{
    lib := fun a => h2q3k1tpTabsLib a
    len := 5
    hlen := fun a => by simp [h2q3k1tpTabsLib]
    ent := ![0]
    spec := fun a P base hown hinst _ => ?_ }⟩⟩
  have hA : a = base := by simpa using hown 0
  subst hA
  exact h2q3k1tp_tabs_spec Q ps a P hinst

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2q3k1atp_tabs_done

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aTopKeyReads` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a `top`, `key`: the cells the key reads

`rw = mem(r₀+1)`, `r₁ = mem(rw+1)`, `ctx = mem(r₁+1)`, `red = mem(r₁+2)`, `n = mem ctx`,
`p = mem(ctx+6)`, `dsc = mem(rw+2)`, `S = mem dsc`, `M = mem(r₀+7)`, `b = mem(r₀+9)`, and the
reduced target `mem(red+t) = res t`, all below `oc`, live.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3k1ak_reads {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {d : ℕ} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem₀ mem : ℕ → ℤ} {live₀ live : Set ℤ}
    {o : H2Q3KObj x hp} {oc : ℕ}
    (h : H2Q3K1aPre Q ps lim d hn source plan b hb mem₀ mem live₀ live o oc) :
    ∃ ctx red : ℕ, mem (o.r₁+1) = ctx ∧ mem (o.r₁+2) = red ∧ mem (o.rw+1) = o.r₁ ∧
      mem ctx = x.n ∧ mem (ctx+6) = x.p ∧
      ((o.rw+1 : ℕ) : ℤ) ∈ live ∧ ((o.r₁+1 : ℕ) : ℤ) ∈ live ∧ ((o.r₁+2 : ℕ) : ℤ) ∈ live ∧
      (ctx : ℤ) ∈ live ∧ ((ctx+6 : ℕ) : ℤ) ∈ live ∧
      o.rw+1 < oc ∧ o.r₁+2 < oc ∧ ctx+6 < oc ∧
      ∀ t < x.n*x.n, mem (red+t) = ((h2q3wpRes x source t : ℕ) : ℤ) ∧ ((red+t : ℕ) : ℤ) ∈ live ∧
        red+t < oc ∧ h2q3wpRes x source t < oracleUnitSide x.p*oracleUnitSide x.p := by
  obtain ⟨hRec, hStd, hd, hfr, hsp, hW, hlow, hlive⟩ := h
  have hrf := h2q3k1bl_rec_facts hRec
  obtain ⟨-, -, -, -, -, g6, g7, g8, -⟩ := hrf
  obtain ⟨hSeg, hSp, hfrw, hr09, hWords, hRep, hStat⟩ := hRec
  obtain ⟨hSegW, hSpW, hfr₁, hrw5, hRed, hDN, -⟩ := hWords
  have tr : ∀ y < oc, ∀ c : ℤ, mem₀ y = c → mem y = c := fun y hy c h => by rw [hlow y hy]; exact h
  obtain ⟨ctx, red, hSegR, hSpanR, hctx, hr3, ⟨fr0, stop, hPI⟩, hRedAt⟩ := hRed
  obtain ⟨⟨hIn, -, -, hFree⟩, -, hstop, hCtx, hCtxL, -⟩ := hPI
  have m1 : mem₀ (o.r₁+1) = ctx := by simpa using hSegR 1 (by simp)
  have m2 : mem₀ (o.r₁+2) = red := by simpa using hSegR 2 (by simp)
  have m3 : mem₀ (o.rw+1) = o.r₁ := by simpa using hSegW 1 (by simp)
  have l1 : ((o.r₁+1 : ℕ) : ℤ) ∈ live₀ := by
    have := hSpanR 1 (by norm_num) (by norm_num); push_cast; simpa using this
  have l2 : ((o.r₁+2 : ℕ) : ℤ) ∈ live₀ := by
    have := hSpanR 2 (by norm_num) (by norm_num); push_cast; simpa using this
  have l3 : ((o.rw+1 : ℕ) : ℤ) ∈ live₀ := by
    have := hSpW 1 (by norm_num) (by norm_num); push_cast; simpa using this
  have lc : ∀ i < 14, ((ctx+i : ℕ) : ℤ) ∈ live₀ := fun i hi => by
    have := hCtxL i (by positivity) (by exact_mod_cast hi); push_cast; simpa using this
  have c0 : mem₀ ctx = (x.n : ℤ) := by
    have := hCtx 0 (by simp [passContext,slabArgVals,foldedScratchOracleTask])
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using this
  have c6 : mem₀ (ctx+6) = (x.p : ℤ) := by
    have := hCtx 6 (by simp [passContext,slabArgVals,foldedScratchOracleTask])
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using this
  obtain ⟨hR1, hR2, hR3⟩ := hRedAt
  obtain ⟨hs1, hs2, hs3, hs4⟩ := oracleUnitSide_bounds hp
  have hrw : o.rw+5 ≤ o.r₀ := hrw5.trans hfrw
  have hr1' : o.r₁+3 ≤ o.fr₁ := hr3
  have hfr1 : o.fr₁ ≤ o.rw := hfr₁
  have hocr : o.r₀+10 ≤ oc := by omega
  refine ⟨ctx, red, tr _ (by omega) _ m1, tr _ (by omega) _ m2, tr _ (by omega) _ m3,
    tr _ (by omega) _ c0, tr _ (by omega) _ c6, hlive l3, hlive l1, hlive l2,
    hlive (by simpa using lc 0 (by norm_num)), hlive (by simpa using lc 6 (by norm_num)),
    by omega, by omega, by omega, ?_⟩
  intro t ht
  have hi : t/x.n < x.n := (Nat.div_lt_iff_lt_mul hn).2 ht
  have hj : t%x.n < x.n := Nat.mod_lt _ hn
  have hh := hR3 0 ⟨t/x.n, hi⟩ ⟨t%x.n, hj⟩
  simp only [Fin.val_zero, zero_mul, Nat.zero_add] at hh
  have hm : h2Q3Mat x 0 = x.ab := rfl
  have e : x.ab+t/x.n*x.n+t%x.n = x.ab+t := by have := Nat.div_add_mod' t x.n; omega
  have e' : red+0+t/x.n*x.n+t%x.n = red+t := by have := Nat.div_add_mod' t x.n; omega
  rw [hm, e, e'] at hh
  have hnn0 : 0 ≤ source (x.ab+t) % (x.p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hp.ne')
  have hlt : source (x.ab+t) % (x.p : ℤ) < x.p := Int.emod_lt_of_pos _ (by exact_mod_cast hp)
  have hres : ((h2q3wpRes x source t : ℕ) : ℤ) = source (x.ab+t) % (x.p : ℤ) :=
    Int.toNat_of_nonneg hnn0
  have h3 : t < x.n*x.n := ht
  have hredlt : red+t < o.fr₁ := by omega
  refine ⟨tr _ (by omega) _ (by rw [hres]; exact hh), hlive ?_, by omega, ?_⟩
  · have h1 : (t : ℤ) < x.n*x.n := by exact_mod_cast ht
    have h2 : (0 : ℤ) ≤ x.n*x.n := by positivity
    have := hR2 (t : ℤ) (by positivity) (by push_cast; linarith)
    push_cast; simpa using this
  · have : ((h2q3wpRes x source t : ℕ) : ℤ) < x.p := by rw [hres]; exact hlt
    have : h2q3wpRes x source t < x.p := by exact_mod_cast this
    omega

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aTopKeyCode` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a `top`, `key`: the code

Locals `0 r₀, 1 z, 2 side, 3 oc`, then
`4 rw, 5 r₁, 6 ctx, 7 red, 8 n, 9 p, 10 dsc, 11 S, 12 M, 13 n², 14 S+1, 15 z+1, 16 c, 17 m, 18 q,
19 slab, 20 t, 21 a, 22 side, 23 res, 24 rq, 25 rr, 26 tq, 27 tr, 28 ℓ, 29 r, 30 idx, 31 L, 32 gt,
33 g, 34 k, 35 4^k, 36 width, 37 idx+1, 38 c', 39 m', 40 bandNo, 41 b`.
The library at `a`: body, `clog₄` (`a+1`), `div` (`a+2`), `pow` (`a+3`), `half` (`a+4`),
`gsum` (`a+5`), `pcm` (`a+6`). The whole key never writes outside `[oc+5, oc+8)`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The oracles of the calls: `clog₄` `a+1`, `div` `a+2`, `pow` `a+3`, `half` `a+4`, `gsum` `a+5`. -/
def h2q3k1akE (a : ℕ) : SmEnv where
  O p vals μ := if p = a+1 then Nat.clog 4 (vals.getD 0 0*vals.getD 1 0)
    else if p = a+2 then vals.getD 0 0 / vals.getD 1 0
    else if p = a+3 then vals.getD 0 0 ^ vals.getD 1 0
    else if p = a+4 then vals.getD 0 0 / 2
    else (h2q3k1abSg (vals.getD 2 0) μ (vals.getD 0 0) (2^(vals.getD 1 0))).length
  Mf _ _ μ := μ
  Rf _ _ r := r
  Tc p vals := if p = a+1 then 12*Nat.clog 4 (vals.getD 0 0*vals.getD 1 0)+20
    else if p = a+2 then 40*(vals.getD 2 0+1)
    else if p = a+3 then 20*vals.getD 1 0+40
    else if p = a+4 then 60*(vals.getD 0 0 / 2)+40
    else 2^(vals.getD 1 0)*(60*(vals.getD 1 0+1)^2+70)+20*vals.getD 1 0+100

def h2q3k1akS1 : List Sm :=
  [.ld 4 (v 0 +' k 1), .ld 5 (v 4 +' k 1), .ld 6 (v 5 +' k 1), .ld 7 (v 5 +' k 2),
   .ld 8 (v 6), .ld 9 (v 6 +' k 6), .ld 10 (v 4 +' k 2), .ld 11 (v 10), .ld 12 (v 0 +' k 7),
   .set 13 (v 8 *' v 8), .set 14 (v 11 +' k 1)]

def h2q3k1akS2 (a : ℕ) : List Sm :=
  [.set 15 (v 1 +' k 1), .call (a+1) [k 1, v 15] 16, .set 17 (v 16 +' v 16),
   .call (a+2) [v 1, v 14, v 17] 18, .call (a+2) [v 18, v 13, v 17] 19,
   .set 20 (v 18 -' (v 19 *' v 13)), .call (a+1) [k 1, v 9] 21, .call (a+3) [k 2, v 21] 22,
   .ld 23 (v 7 +' v 20), .call (a+2) [v 23, v 22, v 21] 24, .set 25 (v 23 -' (v 24 *' v 22)),
   .call (a+2) [v 20, v 8, v 17] 26, .set 27 (v 20 -' (v 26 *' v 8)),
   .set 28 (v 25 +' (v 22 *' v 27)), .set 29 (v 24 +' (v 22 *' v 26)),
   .set 30 (v 28), .cset (.eq (v 2) (k 1)) 30 (v 29)]

def h2q3k1akS3 (a : ℕ) : List Sm :=
  [.call (a+4) [v 11] 31,
   .set 32 ((v 3 +' (k 16 *' ((v 11 +' k 8) *' (v 11 +' k 8)))) +' (v 31 *' v 31)),
   .call (a+5) [v 32, v 31, v 12, v 0] 33, .set 34 (v 31 -' v 12),
   .call (a+3) [k 4, v 34] 35, .set 36 (v 33 *' v 35)]

def h2q3k1akS4 (a : ℕ) : List Sm :=
  [.set 37 (v 30 +' k 1), .call (a+1) [k 1, v 37] 38, .set 39 (v 38 +' v 38),
   .call (a+2) [v 30, v 36, v 39] 40, .ld 41 (v 0 +' k 9),
   .st (v 3 +' k 5) (v 19), .st (v 3 +' k 6) (v 40), .st (v 3 +' k 7) (v 41)]

def h2q3k1akSm (a : ℕ) : List Sm := h2q3k1akS1 ++ h2q3k1akS2 a ++ h2q3k1akS3 a ++ h2q3k1akS4 a

def h2q3k1akBody (a : ℕ) : Stmt := smStmt (h2q3k1akSm a)

/-- The library at `a`. -/
def h2q3k1akLib (a : ℕ) : Program :=
  [h2q3k1akBody a, pcClog4Body, h2q3sDivBody, h2q3k1akPowBody, h2q3k1lHalf,
   h2q3k1akGProc (a+3) (a+6), h2q3k1akPcProc (a+3)]

theorem h2q3k1akLib_get {P : Program} {a : ℕ} (h : Installed P a (h2q3k1akLib a)) :
    P[a]? = some (h2q3k1akBody a) ∧ P[a+1]? = some pcClog4Body ∧ P[a+2]? = some h2q3sDivBody ∧
    P[a+3]? = some h2q3k1akPowBody ∧ P[a+4]? = some h2q3k1lHalf ∧
    P[a+5]? = some (h2q3k1akGProc (a+3) (a+6)) ∧ P[a+6]? = some (h2q3k1akPcProc (a+3)) :=
  ⟨by simpa [h2q3k1akLib] using h 0 (by simp [h2q3k1akLib]),
   by simpa [h2q3k1akLib] using h 1 (by simp [h2q3k1akLib]),
   by simpa [h2q3k1akLib] using h 2 (by simp [h2q3k1akLib]),
   by simpa [h2q3k1akLib] using h 3 (by simp [h2q3k1akLib]),
   by simpa [h2q3k1akLib] using h 4 (by simp [h2q3k1akLib]),
   by simpa [h2q3k1akLib] using h 5 (by simp [h2q3k1akLib]),
   by simpa [h2q3k1akLib] using h 6 (by simp [h2q3k1akLib])⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aTopKeyRun` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a `top`, `key`: the registers after the first two segments
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3k1akE_O (a p : ℕ) (vals : List ℕ) (μ : ℕ → ℤ) :
    (h2q3k1akE a).O p vals μ = if p = a+1 then Nat.clog 4 (vals.getD 0 0*vals.getD 1 0)
    else if p = a+2 then vals.getD 0 0 / vals.getD 1 0
    else if p = a+3 then vals.getD 0 0 ^ vals.getD 1 0
    else if p = a+4 then vals.getD 0 0 / 2
    else (h2q3k1abSg (vals.getD 2 0) μ (vals.getD 0 0) (2^(vals.getD 1 0))).length := rfl

theorem h2q3k1akE_Tc (a p : ℕ) (vals : List ℕ) :
    (h2q3k1akE a).Tc p vals = if p = a+1 then 12*Nat.clog 4 (vals.getD 0 0*vals.getD 1 0)+20
    else if p = a+2 then 40*(vals.getD 2 0+1)
    else if p = a+3 then 20*vals.getD 1 0+40
    else if p = a+4 then 60*(vals.getD 0 0 / 2)+40
    else 2^(vals.getD 1 0)*(60*(vals.getD 1 0+1)^2+70)+20*vals.getD 1 0+100 := rfl

theorem h2q3k1akE_Mf (a p : ℕ) (vals : List ℕ) (μ : ℕ → ℤ) : (h2q3k1akE a).Mf p vals μ = μ := rfl

theorem h2q3k1akE_Rf (a p : ℕ) (vals : List ℕ) (r : Set ℤ) : (h2q3k1akE a).Rf p vals r = r := rfl

/-- The state after the first segment. -/
theorem h2q3k1akS1_run (a r0 z side oc rw r1 ctx red n p dsc S M : ℕ) (μ : ℕ → ℤ) (r : Set ℤ)
    (m1 : μ (r0+1) = rw) (m2 : μ (rw+1) = r1) (m3 : μ (r1+1) = ctx) (m4 : μ (r1+2) = red)
    (m5 : μ ctx = n) (m6 : μ (ctx+6) = p) (m7 : μ (rw+2) = dsc) (m8 : μ dsc = S)
    (m9 : μ (r0+7) = M) :
    let s := smRun (h2q3k1akE a) h2q3k1akS1 (m3init [r0, z, side, oc] μ r)
    s.ρ 0 = r0 ∧ s.ρ 1 = z ∧ s.ρ 2 = side ∧ s.ρ 3 = oc ∧ s.ρ 4 = rw ∧ s.ρ 5 = r1 ∧ s.ρ 6 = ctx ∧
    s.ρ 7 = red ∧ s.ρ 8 = n ∧ s.ρ 9 = p ∧ s.ρ 10 = dsc ∧ s.ρ 11 = S ∧ s.ρ 12 = M ∧
    s.ρ 13 = n*n ∧ s.ρ 14 = S+1 ∧ s.μ = μ ∧ s.r = r := by
  simp [smRun, h2q3k1akS1, Sm.step, slEv, m3init, Function.update_apply, m1, m2, m3, m4, m5, m6,
    m7, m8, m9]

/-- The state after the second segment. -/
theorem h2q3k1akS2_run (a z f red n p S : ℕ) (s : SlSt)
    (c q slab t aa sd res rq rr tq tr : ℕ)
    (a1 : s.ρ 1 = z) (a2 : s.ρ 2 = f) (a7 : s.ρ 7 = red) (a8 : s.ρ 8 = n) (a9 : s.ρ 9 = p)
    (a13 : s.ρ 13 = n*n) (a14 : s.ρ 14 = S+1)
    (hc : c = Nat.clog 4 (z+1)) (hq : q = z/(S+1)) (hslab : slab = q/(n*n))
    (ht : t = q-slab*(n*n)) (haa : aa = Nat.clog 4 p) (hsd : sd = 2^aa)
    (hres : (s.μ (red+t)).toNat = res) (hrq : rq = res/sd) (hrr : rr = res-rq*sd)
    (htq : tq = t/n) (htr : tr = t-tq*n) :
    let s' := smRun (h2q3k1akE a) (h2q3k1akS2 a) s
    s'.ρ 1 = z ∧ s'.ρ 2 = f ∧ s'.ρ 3 = s.ρ 3 ∧ s'.ρ 0 = s.ρ 0 ∧ s'.ρ 7 = red ∧ s'.ρ 8 = n ∧
    s'.ρ 9 = p ∧ s'.ρ 11 = s.ρ 11 ∧ s'.ρ 12 = s.ρ 12 ∧ s'.ρ 13 = n*n ∧ s'.ρ 14 = S+1 ∧
    s'.ρ 16 = c ∧ s'.ρ 17 = c+c ∧ s'.ρ 18 = q ∧ s'.ρ 19 = slab ∧ s'.ρ 20 = t ∧ s'.ρ 21 = aa ∧
    s'.ρ 22 = sd ∧ s'.ρ 23 = res ∧ s'.ρ 24 = rq ∧ s'.ρ 25 = rr ∧ s'.ρ 26 = tq ∧ s'.ρ 27 = tr ∧
    s'.ρ 28 = rr+sd*tr ∧ s'.ρ 29 = rq+sd*tq ∧
    s'.ρ 30 = (if f = 1 then rq+sd*tq else rr+sd*tr) ∧ s'.μ = s.μ ∧ s'.r = s.r := by
  subst hc hq hslab ht haa hsd hrq hrr htq htr
  by_cases hf : f = 1 <;>
  simp [hf, smRun, h2q3k1akS2, Sm.step, slEv, Cn.b, Function.update_apply, a1, a2, a7, a8, a9, a13,
    a14, h2q3k1akE_O, h2q3k1akE_Mf, h2q3k1akE_Rf, hres]

/-- The state after the third segment. -/
theorem h2q3k1akS3_run (a oc S M : ℕ) (s : SlSt) (L gt g k p4 w : ℕ)
    (a3 : s.ρ 3 = oc) (a11 : s.ρ 11 = S) (a12 : s.ρ 12 = M) (a0 : s.ρ 0 = s.ρ 0)
    (hL : L = S/2) (hgt : gt = oc+16*((S+8)*(S+8))+L*L)
    (hg : g = (h2q3k1abSg M s.μ gt (2^L)).length) (hk : k = L-M) (hp4 : p4 = 4^k) (hw : w = g*p4) :
    let s' := smRun (h2q3k1akE a) (h2q3k1akS3 a) s
    (∀ x, x ≠ 31 → x ≠ 32 → x ≠ 33 → x ≠ 34 → x ≠ 35 → x ≠ 36 → s'.ρ x = s.ρ x) ∧
    s'.ρ 31 = L ∧ s'.ρ 32 = gt ∧ s'.ρ 33 = g ∧ s'.ρ 34 = k ∧ s'.ρ 35 = p4 ∧ s'.ρ 36 = w ∧
    s'.μ = s.μ ∧ s'.r = s.r := by
  subst hL hgt hg hk hp4 hw
  refine ⟨fun x h1 h2 h3 h4 h5 h6 => ?_, ?_⟩
  · simp [smRun, h2q3k1akS3, Sm.step, slEv, Function.update_apply, h1, h2, h3, h4, h5, h6]
  · simp [smRun, h2q3k1akS3, Sm.step, slEv, Function.update_apply, a3, a11, a12,
      h2q3k1akE_O, h2q3k1akE_Mf, h2q3k1akE_Rf]

/-- The state after the fourth segment. -/
theorem h2q3k1akS4_run (a r0 oc b : ℕ) (s : SlSt) (idx width slab bn : ℕ)
    (a0 : s.ρ 0 = r0) (a3 : s.ρ 3 = oc) (a19 : s.ρ 19 = slab) (a30 : s.ρ 30 = idx)
    (a36 : s.ρ 36 = width) (hb : s.μ (r0+9) = b)
    (hbn : bn = idx/width) :
    let s' := smRun (h2q3k1akE a) (h2q3k1akS4 a) s
    s'.μ = (fun y => if y = oc+7 then (b : ℤ) else if y = oc+6 then (bn : ℤ)
      else if y = oc+5 then (slab : ℤ) else s.μ y) ∧
    s'.r = insert ((oc : ℤ)+7) (insert ((oc : ℤ)+6) (insert ((oc : ℤ)+5) s.r)) := by
  subst hbn
  refine ⟨?_, ?_⟩
  · funext y
    simp [smRun, h2q3k1akS4, Sm.step, slEv, Function.update_apply, a0, a3, a19, a30, a36, hb,
      h2q3k1akE_O, h2q3k1akE_Mf, h2q3k1akE_Rf]
  · simp [smRun, h2q3k1akS4, Sm.step, slEv, Function.update_apply, a0, a3, a19, a30, a36, hb,
      h2q3k1akE_O, h2q3k1akE_Mf, h2q3k1akE_Rf]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aTopKeyOk2` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a `top`, `key`: the call helpers and the second segment is `smOk`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d a : ℕ}

theorem h2q3k1ak_divcall (hStd : Std lim) (hPd : P[a+2]? = some h2q3sDivBody) (N D m Q : ℕ) (hQ : Q = N/D)
    (hD : 1 ≤ D) (hN : N < D*2^m) (hw : ((2*(D*2^m) : ℕ) : ℤ) ≤ lim.word) (hm : (m : ℤ) ≤ lim.word)
    (μ : ℕ → ℤ) (r r0 : Set ℤ) (hr : r ⊆ r0) :
    IMeets lim P (a+2) (d+1) [(N : ℤ), (D : ℤ), (m : ℤ)] μ r0
      ((h2q3k1akE a).Tc (a+2) [N, D, m]) (fun ret μ' r' => ret = (Q : ℤ) ∧ μ' = μ ∧ r ⊆ r') := by
  subst hQ
  have h := h2q3bDiv_imeets (lim := lim) (P := P) (d := d) (pDiv := a+2) (N := N) (D := D) (m := m)
    (μ := μ) (r := r0) hStd hD hPd hN hw hm
  refine h.mono ?_ ?_
  · simp [h2q3k1akE_Tc]
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    exact ⟨h1, h2, hr.trans (by rw [h3])⟩

theorem h2q3k1ak_clogcall {B : ℕ} (hB : (B : ℤ) ≤ lim.word) (hPc : P[a+1]? = some pcClog4Body) (u C : ℕ) (hC : C = Nat.clog 4 u)
    (h4u : 4^(Nat.clog 4 u) ≤ B) (h4B : 4 ≤ B) (μ : ℕ → ℤ) (r r0 : Set ℤ) (hr : r ⊆ r0) :
    IMeets lim P (a+1) (d+1) [1, (u : ℤ)] μ r0 ((h2q3k1akE a).Tc (a+1) [1, u])
      (fun ret μ' r' => ret = (C : ℤ) ∧ μ' = μ ∧ r ⊆ r') := by
  subst hC
  have h := l2_clog_imeets (lim := lim) (P := P) (d := d+1) (p := a+1) (s := 1) (q := u) (B := B)
    (μ := μ) (r := r0) hPc hB (by simpa using h4u) h4B
  refine h.mono ?_ ?_
  · simp [h2q3k1akE_Tc]
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    exact ⟨by simpa using h1, h2, hr.trans h3⟩

theorem h2q3k1ak_powcall {B : ℕ} (hB : (B : ℤ) ≤ lim.word) (hPp : P[a+3]? = some h2q3k1akPowBody)
    (b e R : ℕ) (hR : R = b^e) (hpw : ∀ j ≤ e, b^j ≤ B) (h1B : 1 ≤ B) (he : (e : ℤ) ≤ lim.word)
    (μ : ℕ → ℤ) (r r0 : Set ℤ) (hr : r ⊆ r0) :
    IMeets lim P (a+3) (d+1) [(b : ℤ), (e : ℤ)] μ r0 ((h2q3k1akE a).Tc (a+3) [b, e])
      (fun ret μ' r' => ret = (R : ℤ) ∧ μ' = μ ∧ r ⊆ r') := by
  subst hR
  have h := h2q3k1akPow_imeets (d := d+1) (P := P) (h2q3k1akE a) hB hPp b e μ r0 hpw h1B he
  refine h.mono ?_ ?_
  · simp [h2q3k1akE_Tc]
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    exact ⟨h1, h2, hr.trans h3⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aTopKeyOkB` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a `top`, `key`: the second segment is `smOk`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3k1akS2_ok {lim : Limits} {P : Program} {d a B : ℕ} (hStd : Std lim)
    (hB : (B : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (hPc : P[a+1]? = some pcClog4Body) (hPd : P[a+2]? = some h2q3sDivBody)
    (hPp : P[a+3]? = some h2q3k1akPowBody)
    (z f red n p S : ℕ) (s : SlSt)
    (c q slab t aa sd res rq rr tq tr : ℕ)
    (a1 : s.ρ 1 = z) (a2 : s.ρ 2 = f) (a7 : s.ρ 7 = red) (a8 : s.ρ 8 = n) (a9 : s.ρ 9 = p)
    (a13 : s.ρ 13 = n*n) (a14 : s.ρ 14 = S+1)
    (hc : c = Nat.clog 4 (z+1)) (hq : q = z/(S+1)) (hslab : slab = q/(n*n))
    (ht : t = q-slab*(n*n)) (haa : aa = Nat.clog 4 p) (hsd : sd = 2^aa)
    (hres : (s.μ (red+t)).toNat = res) (hrq : rq = res/sd) (hrr : rr = res-rq*sd)
    (htq : tq = t/n) (htr : tr = t-tq*n)
    (hn1 : 1 ≤ n) (hz1 : z+1 ≤ B) (h4B : 4 ≤ B) (hc4 : 4^c ≤ B) (hcc : c+c ≤ B)
    (hzm : z < 2^(c+c)) (hS1 : 1 ≤ S+1)
    (hdw1 : ((2*((S+1)*2^(c+c)) : ℕ) : ℤ) ≤ lim.word)
    (hdw2 : ((2*((n*n)*2^(c+c)) : ℕ) : ℤ) ≤ lim.word)
    (hdw3 : ((2*(n*2^(c+c)) : ℕ) : ℤ) ≤ lim.word)
    (hdw4 : ((2*(sd*2^aa) : ℕ) : ℤ) ≤ lim.word)
    (hresv : t < n*n → (red+t < lim.space ∧ ((red+t : ℕ) : ℤ) ∈ s.r ∧ red+t ≤ B))
    (hresn : t < n*n → 0 ≤ s.μ (red+t)) (hresl : res < sd*sd)
    (hpB : 4^aa ≤ B) (hnnB : n*n ≤ B) (hsdn : sd ≤ n)
    (haB : aa ≤ B) (hpow : ∀ j ≤ aa, 2^j ≤ B) (hpw : ((aa : ℕ) : ℤ) ≤ lim.word) :
    smOk (h2q3k1akE a) lim P d B (h2q3k1akS2 a) s := by
  have hB1 : 1 ≤ B := by omega
  have hqz : q ≤ z := by rw [hq]; exact Nat.div_le_self _ _
  have hn0 : 0 < n := hn1
  have hnn0 : 0 < n*n := Nat.mul_pos hn0 hn0
  have hqm : slab*(n*n) ≤ q := by rw [hslab]; exact Nat.div_mul_le_self _ _
  have htle : t ≤ q := by omega
  have htlt : t < n*n := by
    rw [ht, hslab]; have := Nat.mod_add_div q (n*n)
    have h2 : (n*n)*(q/(n*n)) = q/(n*n)*(n*n) := Nat.mul_comm _ _
    have := Nat.mod_lt q hnn0
    omega
  have htqn : tq < n := by
    rw [htq]; exact (Nat.div_lt_iff_lt_mul hn0).2 htlt
  have htrn : tr < n := by
    rw [htr, htq]; have := Nat.mod_add_div t n
    have h2 : n*(t/n) = t/n*n := Nat.mul_comm _ _
    have := Nat.mod_lt t hn0
    omega
  have hsd0 : 0 < sd := by rw [hsd]; positivity
  have hrqs : rq < sd := by
    rw [hrq]; exact (Nat.div_lt_iff_lt_mul hsd0).2 hresl
  have hrrs : rr < sd := by
    rw [hrr, hrq]; have := Nat.mod_add_div res sd
    have h2 : sd*(res/sd) = res/sd*sd := Nat.mul_comm _ _
    have := Nat.mod_lt res hsd0
    omega
  have hrqm : rq*sd ≤ res := by rw [hrq]; exact Nat.div_mul_le_self _ _
  have htqm : tq*n ≤ t := by rw [htq]; exact Nat.div_mul_le_self _ _
  have hsn : sd*n ≤ n*n := Nat.mul_le_mul_right _ hsdn
  have hsB : sd*n ≤ B := hsn.trans hnnB
  have hsdB : sd ≤ B := le_trans (Nat.le_mul_of_pos_right _ hn0) hsB
  have hsdt : sd*tr ≤ B := le_trans (Nat.mul_le_mul_left _ htrn.le) hsB
  have hsdq : sd*tq ≤ B := le_trans (Nat.mul_le_mul_left _ htqn.le) hsB
  have hℓ : rr+sd*tr ≤ B := by
    have h1 : sd*(tr+1) ≤ sd*n := Nat.mul_le_mul_left _ htrn
    have e : sd*(tr+1) = sd*tr+sd := by ring
    clear * - h1 e hrrs hsB
    omega
  have hr' : rq+sd*tq ≤ B := by
    have h1 : sd*(tq+1) ≤ sd*n := Nat.mul_le_mul_left _ htqn
    have e : sd*(tq+1) = sd*tq+sd := by ring
    clear * - h1 e hrqs hsB
    omega
  have hss : sd*sd ≤ n*n := Nat.mul_le_mul hsdn hsdn
  have hresB : res ≤ B := by clear * - hresl hss hnnB; omega
  have hrv := hresv htlt
  have hrn := hresn htlt
  have hdc : 4^(Nat.clog 4 p) ≤ B := by rw [← haa]; exact hpB
  have hmB : ((c+c : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hcc) hB
  have hzN : z < (S+1)*2^(c+c) := lt_of_lt_of_le hzm (Nat.le_mul_of_pos_left _ hS1)
  have hqN : q < (n*n)*2^(c+c) := lt_of_lt_of_le (lt_of_le_of_lt hqz hzm) (Nat.le_mul_of_pos_left _ hnn0)
  have htN : t < n*2^(c+c) :=
    lt_of_lt_of_le (lt_of_le_of_lt (htle.trans hqz) hzm) (Nat.le_mul_of_pos_left _ hn0)
  have hrN : res < sd*2^aa := by rw [← hsd]; exact hresl
  have haw : ((aa : ℕ) : ℤ) ≤ lim.word := hpw
  have hS : ∀ (hf : True), True := fun _ => trivial
  have hc1 : ∀ r0 : Set ℤ, s.r ⊆ r0 → IMeets lim P (a+1) (d+1) [1, ((z+1 : ℕ) : ℤ)] s.μ r0
      ((h2q3k1akE a).Tc (a+1) [1, z+1]) (fun ret μ' r' => ret = (c : ℤ) ∧ μ' = s.μ ∧ s.r ⊆ r') :=
    fun r0 hr => h2q3k1ak_clogcall hB hPc (z+1) c hc (by rw [← hc]; exact hc4) h4B s.μ s.r r0 hr
  have hc2 : ∀ r0 : Set ℤ, s.r ⊆ r0 → IMeets lim P (a+1) (d+1) [1, (p : ℤ)] s.μ r0
      ((h2q3k1akE a).Tc (a+1) [1, p]) (fun ret μ' r' => ret = (aa : ℤ) ∧ μ' = s.μ ∧ s.r ⊆ r') :=
    fun r0 hr => h2q3k1ak_clogcall hB hPc p aa haa (by rw [← haa]; exact hpB) h4B s.μ s.r r0 hr
  have hd1 : ∀ r0 : Set ℤ, s.r ⊆ r0 → IMeets lim P (a+2) (d+1) [(z : ℤ), ((S+1 : ℕ) : ℤ), ((c+c : ℕ) : ℤ)]
      s.μ r0 ((h2q3k1akE a).Tc (a+2) [z, S+1, c+c]) (fun ret μ' r' => ret = (q : ℤ) ∧ μ' = s.μ ∧ s.r ⊆ r') :=
    fun r0 hr => h2q3k1ak_divcall hStd hPd z (S+1) (c+c) q hq hS1 hzN hdw1 hmB s.μ s.r r0 hr
  have hd2 : ∀ r0 : Set ℤ, s.r ⊆ r0 → IMeets lim P (a+2) (d+1) [(q : ℤ), ((n*n : ℕ) : ℤ), ((c+c : ℕ) : ℤ)]
      s.μ r0 ((h2q3k1akE a).Tc (a+2) [q, n*n, c+c]) (fun ret μ' r' => ret = (slab : ℤ) ∧ μ' = s.μ ∧ s.r ⊆ r') :=
    fun r0 hr => h2q3k1ak_divcall hStd hPd q (n*n) (c+c) slab hslab hnn0 hqN hdw2 hmB s.μ s.r r0 hr
  have hd3 : ∀ r0 : Set ℤ, s.r ⊆ r0 → IMeets lim P (a+2) (d+1) [(res : ℤ), (sd : ℤ), (aa : ℤ)]
      s.μ r0 ((h2q3k1akE a).Tc (a+2) [res, sd, aa]) (fun ret μ' r' => ret = (rq : ℤ) ∧ μ' = s.μ ∧ s.r ⊆ r') :=
    fun r0 hr => h2q3k1ak_divcall hStd hPd res sd aa rq hrq hsd0 hrN hdw4 haw s.μ s.r r0 hr
  have hd4 : ∀ r0 : Set ℤ, s.r ⊆ r0 → IMeets lim P (a+2) (d+1) [(t : ℤ), (n : ℤ), ((c+c : ℕ) : ℤ)]
      s.μ r0 ((h2q3k1akE a).Tc (a+2) [t, n, c+c]) (fun ret μ' r' => ret = (tq : ℤ) ∧ μ' = s.μ ∧ s.r ⊆ r') :=
    fun r0 hr => h2q3k1ak_divcall hStd hPd t n (c+c) tq htq hn1 htN hdw3 hmB s.μ s.r r0 hr
  have hp1 : ∀ r0 : Set ℤ, s.r ⊆ r0 → IMeets lim P (a+3) (d+1) [(2 : ℕ), (aa : ℤ)] s.μ r0
      ((h2q3k1akE a).Tc (a+3) [2, aa]) (fun ret μ' r' => ret = (sd : ℤ) ∧ μ' = s.μ ∧ s.r ⊆ r') :=
    fun r0 hr => h2q3k1ak_powcall hB hPp 2 aa sd hsd hpow hB1 haw s.μ s.r r0 hr
  have hz : z < B := by omega
  have hc0 : c+c ≤ B := hcc
  have hresv' := hresv htlt
  have hrn := hresn htlt
  have hsB' : sd*sd ≤ B := hss.trans hnnB
  by_cases hf : f = 1 <;>
  · simp [hf, smOk, h2q3k1akS2, Sm.ok, Sm.step, slRok, slEv, Cn.ok, Cn.b, Function.update_apply, a1,
      a2, a7, a8, a9, a13, a14, h2q3k1akE_O, h2q3k1akE_Mf, h2q3k1akE_Rf, hres, hc.symm, hq.symm,
      hslab.symm, ht.symm, haa.symm, hsd.symm, hrq.symm, hrr.symm, htq.symm, htr.symm]
    and_intros
    all_goals try omega
    all_goals try assumption
    all_goals first
      | (intro r0 hr; simpa using hc1 r0 hr) | (intro r0 hr; simpa using hc2 r0 hr)
      | (intro r0 hr; simpa using hd1 r0 hr) | (intro r0 hr; simpa using hd2 r0 hr)
      | (intro r0 hr; simpa using hd3 r0 hr) | (intro r0 hr; simpa using hd4 r0 hr)
      | (intro r0 hr; simpa using hp1 r0 hr)
      | (have := hresv'.2.1; push_cast at this; exact this)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aTopKeyOkA` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a `top`, `key`: the first and the last segments are `smOk`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3k1akS1_ok {lim : Limits} {P : Program} {d a B : ℕ}
    (r0 z side oc rw r1 ctx red n p dsc S M : ℕ) (μ : ℕ → ℤ) (r : Set ℤ)
    (m1 : μ (r0+1) = rw) (m2 : μ (rw+1) = r1) (m3 : μ (r1+1) = ctx) (m4 : μ (r1+2) = red)
    (m5 : μ ctx = n) (m6 : μ (ctx+6) = p) (m7 : μ (rw+2) = dsc) (m8 : μ dsc = S)
    (m9 : μ (r0+7) = M)
    (l1 : (r0 : ℤ)+1 ∈ r) (l2 : (rw : ℤ)+1 ∈ r) (l3 : (r1 : ℤ)+1 ∈ r) (l4 : (r1 : ℤ)+2 ∈ r)
    (l5 : (ctx : ℤ) ∈ r) (l6 : (ctx : ℤ)+6 ∈ r) (l7 : (rw : ℤ)+2 ∈ r) (l8 : (dsc : ℤ) ∈ r)
    (l9 : (r0 : ℤ)+7 ∈ r)
    (s1 : r0+1 < lim.space) (s2 : rw+1 < lim.space) (s3 : r1+1 < lim.space) (s4 : r1+2 < lim.space)
    (s5 : ctx < lim.space) (s6 : ctx+6 < lim.space) (s7 : rw+2 < lim.space) (s8 : dsc < lim.space)
    (s9 : r0+7 < lim.space)
    (hB1 : 1 ≤ B) (b1 : r0+7 ≤ B) (b2 : rw+2 ≤ B) (b3 : r1+2 ≤ B) (b4 : ctx+6 ≤ B)
    (b5 : dsc ≤ B) (hnn : n*n ≤ B) (hS : S+1 ≤ B) :
    smOk (h2q3k1akE a) lim P d B h2q3k1akS1 (m3init [r0, z, side, oc] μ r) := by
  simp [smOk, h2q3k1akS1, Sm.ok, Sm.step, slRok, slEv, m3init, Function.update_apply, m1, m2, m3,
    m4, m5, m6, m7, m8, m9]
  and_intros
  all_goals try omega
  all_goals try assumption

theorem h2q3k1akS4_ok {lim : Limits} {P : Program} {d a B : ℕ} (hStd : Std lim)
    (hB : (B : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (hPc : P[a+1]? = some pcClog4Body) (hPd : P[a+2]? = some h2q3sDivBody)
    (r0 oc b slab idx width cb bn : ℕ) (s : SlSt)
    (a0 : s.ρ 0 = r0) (a3 : s.ρ 3 = oc) (a19 : s.ρ 19 = slab) (a30 : s.ρ 30 = idx)
    (a36 : s.ρ 36 = width) (hb : s.μ (r0+9) = b)
    (hcb : cb = Nat.clog 4 (idx+1)) (hbn : bn = idx/width)
    (h4B : 4 ≤ B) (hi1 : idx+1 ≤ B) (hc4 : 4^cb ≤ B) (hcc : cb+cb ≤ B)
    (hw1 : 1 ≤ width) (hidx : idx < 2^(cb+cb))
    (hdw : ((2*(width*2^(cb+cb)) : ℕ) : ℤ) ≤ lim.word)
    (hl : (r0 : ℤ)+9 ∈ s.r) (hsp : r0+9 < lim.space) (hbB : r0+9 ≤ B)
    (hbb : b ≤ B) (hsl : slab ≤ B) (hoc : oc+8 ≤ B) (hocs : oc+8 ≤ lim.space)
    (hbnB : bn ≤ B) :
    smOk (h2q3k1akE a) lim P d B (h2q3k1akS4 a) s := by
  have hB1 : 1 ≤ B := by omega
  have hmB : ((cb+cb : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hcc) hB
  have hN : idx < width*2^(cb+cb) := lt_of_lt_of_le hidx (Nat.le_mul_of_pos_left _ hw1)
  have hc1 : ∀ r0' : Set ℤ, s.r ⊆ r0' → IMeets lim P (a+1) (d+1) [1, ((idx+1 : ℕ) : ℤ)] s.μ r0'
      ((h2q3k1akE a).Tc (a+1) [1, idx+1]) (fun ret μ' r' => ret = (cb : ℤ) ∧ μ' = s.μ ∧ s.r ⊆ r') :=
    fun r0' hr => h2q3k1ak_clogcall hB hPc (idx+1) cb hcb (by rw [← hcb]; exact hc4) h4B s.μ s.r r0' hr
  have hd1 : ∀ r0' : Set ℤ, s.r ⊆ r0' → IMeets lim P (a+2) (d+1)
      [(idx : ℤ), (width : ℤ), ((cb+cb : ℕ) : ℤ)] s.μ r0'
      ((h2q3k1akE a).Tc (a+2) [idx, width, cb+cb]) (fun ret μ' r' => ret = (bn : ℤ) ∧ μ' = s.μ ∧ s.r ⊆ r') :=
    fun r0' hr => h2q3k1ak_divcall hStd hPd idx width (cb+cb) bn hbn hw1 hN hdw hmB s.μ s.r r0' hr
  have hqle : bn ≤ idx := by rw [hbn]; exact Nat.div_le_self _ _
  simp [smOk, h2q3k1akS4, Sm.ok, Sm.step, slRok, slEv, Function.update_apply, a0, a3, a19, a30, a36,
    hb, h2q3k1akE_O, h2q3k1akE_Mf, h2q3k1akE_Rf, hcb.symm, hbn.symm]
  and_intros
  all_goals try omega
  all_goals try assumption
  all_goals first
    | (intro r0' hr; simpa using hc1 r0' hr) | (intro r0' hr; simpa using hd1 r0' hr)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aTopKeyOk3` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a `top`, `key`: the third segment (`half`, `gsum`, the width) is `smOk`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3k1ak_halfcall {lim : Limits} {P : Program} {d a B : ℕ} (hB : (B : ℤ) ≤ lim.word)
    (hPh : P[a+4]? = some h2q3k1lHalf) (S L : ℕ) (hS : S = 2*L) (hBL : 4*L+4 ≤ B)
    (μ : ℕ → ℤ) (r r0 : Set ℤ) (hr : r ⊆ r0) :
    IMeets lim P (a+4) (d+1) [(S : ℤ)] μ r0 ((h2q3k1akE a).Tc (a+4) [S])
      (fun ret μ' r' => ret = (L : ℤ) ∧ μ' = μ ∧ r ⊆ r') := by
  subst hS
  have h := h2q3k1l_half_imeets (lim := lim) (P := P) (d := d+1) (h2q3k1akE a) hB hPh L hBL μ r0
    (le_trans (by exact_mod_cast (by omega : 2*L ≤ B)) hB)
  refine h.mono ?_ ?_
  · simp [h2q3k1akE_Tc]
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    exact ⟨h1, h2, hr.trans h3⟩

theorem h2q3k1ak_gsumcall {lim : Limits} {P : Program} {d a B : ℕ} (hB : (B : ℤ) ≤ lim.word)
    (hd : d+2 < lim.depth) (hPg : P[a+5]? = some (h2q3k1akGProc (a+3) (a+6)))
    (hPc : P[a+6]? = some (h2q3k1akPcProc (a+3))) (hPp : P[a+3]? = some h2q3k1akPowBody)
    (gt L M dummy g : ℕ) (μ : ℕ → ℤ) (r r0 : Set ℤ) (hr : r ⊆ r0)
    (hg : g = (h2q3k1abSg M μ gt (2^L)).length)
    (hLB : 2^L ≤ B) (hgt : gt+2^L ≤ B) (h2B : 2 ≤ B) (hLw : (L : ℤ) ≤ lim.word)
    (hH : H2q3k1akGHyp M L gt dummy μ r0 lim.space) :
    IMeets lim P (a+5) (d+1) [(gt : ℤ), (L : ℤ), (M : ℤ), (dummy : ℤ)] μ r0
      ((h2q3k1akE a).Tc (a+5) [gt, L, M, dummy]) (fun ret μ' r' => ret = (g : ℤ) ∧ μ' = μ ∧ r ⊆ r') := by
  have h := h2q3k1akG_imeets (d := d+1) (P := P) (B := B) (p := a+5) (pwA := a+3) (pcA := a+6) hB
    (by omega) (by omega) hPg hPc hPp gt L M dummy μ r0 hLB hgt h2B hLw hH
  refine h.mono ?_ ?_
  · simp [h2q3k1akE_Tc]
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    exact ⟨by rw [h1, hg], h2, hr.trans h3⟩

theorem h2q3k1akS3_ok {lim : Limits} {P : Program} {d a B : ℕ} (hB : (B : ℤ) ≤ lim.word)
    (hd : d+2 < lim.depth) (hPp : P[a+3]? = some h2q3k1akPowBody)
    (hPh : P[a+4]? = some h2q3k1lHalf) (hPg : P[a+5]? = some (h2q3k1akGProc (a+3) (a+6)))
    (hPc : P[a+6]? = some (h2q3k1akPcProc (a+3)))
    (oc S M : ℕ) (s : SlSt) (L gt g k p4 w : ℕ)
    (a0 : s.ρ 0 = s.ρ 0) (a3 : s.ρ 3 = oc) (a11 : s.ρ 11 = S) (a12 : s.ρ 12 = M)
    (hL : L = S/2) (hS2 : S = 2*L) (hgt : gt = oc+16*((S+8)*(S+8))+L*L)
    (hg : g = (h2q3k1abSg M s.μ gt (2^L)).length) (hk : k = L-M) (hp4 : p4 = 4^k) (hw : w = g*p4)
    (h16 : 16 ≤ B) (hML : M ≤ L) (hBL : 4*L+4 ≤ B) (h2B : 2 ≤ B) (hLB : 2^L ≤ B) (hgtB : gt+2^L ≤ B)
    (hU : (S+8)*(S+8) ≤ B) (hU16 : 16*((S+8)*(S+8)) ≤ B) (hSB : S+8 ≤ B) (hLL : L*L ≤ B)
    (hoc16 : oc+16*((S+8)*(S+8)) ≤ B)
    (hpow : ∀ j ≤ k, 4^j ≤ B) (hkw : (k : ℤ) ≤ lim.word) (hwB : g*p4 ≤ B)
    (hH : ∀ r0' : Set ℤ, s.r ⊆ r0' → H2q3k1akGHyp M L gt (s.ρ 0) s.μ r0' lim.space) :
    smOk (h2q3k1akE a) lim P d B (h2q3k1akS3 a) s := by
  have hB1 : 1 ≤ B := by omega
  have hLw : (L : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : L ≤ B)) hB
  have hLB' : L ≤ B := by omega
  have hh : ∀ r0 : Set ℤ, s.r ⊆ r0 → IMeets lim P (a+4) (d+1) [(S : ℤ)] s.μ r0
      ((h2q3k1akE a).Tc (a+4) [S]) (fun ret μ' r' => ret = (L : ℤ) ∧ μ' = s.μ ∧ s.r ⊆ r') :=
    fun r0 hr => h2q3k1ak_halfcall hB hPh S L hS2 hBL s.μ s.r r0 hr
  have hgg : ∀ r0 : Set ℤ, s.r ⊆ r0 → IMeets lim P (a+5) (d+1) [(gt : ℤ), (L : ℤ), (M : ℤ), ((s.ρ 0 : ℕ) : ℤ)]
      s.μ r0 ((h2q3k1akE a).Tc (a+5) [gt, L, M, s.ρ 0])
      (fun ret μ' r' => ret = (g : ℤ) ∧ μ' = s.μ ∧ s.r ⊆ r') :=
    fun r0 hr => h2q3k1ak_gsumcall hB hd hPg hPc hPp gt L M (s.ρ 0) g s.μ s.r r0 hr hg hLB
      hgtB h2B hLw (hH r0 hr)
  have hpp : ∀ r0 : Set ℤ, s.r ⊆ r0 → IMeets lim P (a+3) (d+1) [(4 : ℕ), (k : ℤ)] s.μ r0
      ((h2q3k1akE a).Tc (a+3) [4, k]) (fun ret μ' r' => ret = (p4 : ℤ) ∧ μ' = s.μ ∧ s.r ⊆ r') :=
    fun r0 hr => h2q3k1ak_powcall hB hPp 4 k p4 hp4 hpow hB1 hkw s.μ s.r r0 hr
  have hgt1 : gt = oc+16*((S+8)*(S+8))+L*L := hgt
  simp [smOk, h2q3k1akS3, Sm.ok, Sm.step, slRok, slEv, Function.update_apply, a3, a11, a12,
    h2q3k1akE_O, h2q3k1akE_Mf, h2q3k1akE_Rf, hL.symm, hgt.symm, hg.symm, hk.symm, hp4.symm, hw.symm]
  and_intros
  all_goals try omega
  all_goals try assumption
  all_goals first | exact h16 | exact le_trans (Nat.le_add_right _ _) hgtB

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aTopKeyQt1` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a `top`, `key`: the segments with their costs (first and second)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3k1akS1_cost (a : ℕ) (s : SlSt) : smCost (h2q3k1akE a) h2q3k1akS1 s ≤ 100 := by
  simp [smCost, Sm.cost, Expr.cost, h2q3k1akS1]

theorem h2q3k1akS2_cost (a z f red n p S : ℕ) (s : SlSt)
    (c q slab t aa sd res rq rr tq tr : ℕ)
    (a1 : s.ρ 1 = z) (a2 : s.ρ 2 = f) (a7 : s.ρ 7 = red) (a8 : s.ρ 8 = n) (a9 : s.ρ 9 = p)
    (a13 : s.ρ 13 = n*n) (a14 : s.ρ 14 = S+1)
    (hc : c = Nat.clog 4 (z+1)) (hq : q = z/(S+1)) (hslab : slab = q/(n*n))
    (ht : t = q-slab*(n*n)) (haa : aa = Nat.clog 4 p) (hsd : sd = 2^aa)
    (hres : (s.μ (red+t)).toNat = res) (hrq : rq = res/sd) (hrr : rr = res-rq*sd)
    (htq : tq = t/n) (htr : tr = t-tq*n) :
    smCost (h2q3k1akE a) (h2q3k1akS2 a) s ≤ 500+300*c+100*aa := by
  by_cases hf : f = 1 <;>
  · simp [hf, smCost, Sm.cost, Expr.cost, Cn.cost, h2q3k1akS2, Sm.step, slEv, Cn.b,
      Function.update_apply, a1, a2, a7, a8, a9, a13, a14, h2q3k1akE_O, h2q3k1akE_Mf, h2q3k1akE_Rf,
      h2q3k1akE_Tc, hres, hc.symm, hq.symm, hslab.symm, ht.symm, haa.symm, hsd.symm, hrq.symm,
      hrr.symm, htq.symm, htr.symm]
    omega

theorem h2q3k1akS3_cost (a oc S M : ℕ) (s : SlSt) (L gt g k p4 w : ℕ)
    (a3 : s.ρ 3 = oc) (a11 : s.ρ 11 = S) (a12 : s.ρ 12 = M)
    (hL : L = S/2) (hS2 : S = 2*L) (hgt : gt = oc+16*((S+8)*(S+8))+L*L)
    (hg : g = (h2q3k1abSg M s.μ gt (2^L)).length) (hk : k = L-M) (hp4 : p4 = 4^k) (hw : w = g*p4) :
    smCost (h2q3k1akE a) (h2q3k1akS3 a) s ≤ 2^L*(60*(L+1)^2+70)+100*L+400 := by
  have hSL : S/2 = L := by omega
  simp [smCost, Sm.cost, Expr.cost, h2q3k1akS3, Sm.step, slEv, Function.update_apply, a3, a11, a12,
    h2q3k1akE_O, h2q3k1akE_Mf, h2q3k1akE_Rf, h2q3k1akE_Tc, hSL, hgt.symm, hg.symm, hk.symm, hp4.symm]
  omega

theorem h2q3k1akS4_cost (a r0 oc b : ℕ) (s : SlSt) (idx width slab cb : ℕ)
    (a0 : s.ρ 0 = r0) (a3 : s.ρ 3 = oc) (a19 : s.ρ 19 = slab) (a30 : s.ρ 30 = idx)
    (a36 : s.ρ 36 = width) (hcb : cb = Nat.clog 4 (idx+1)) :
    smCost (h2q3k1akE a) (h2q3k1akS4 a) s ≤ 200+100*cb := by
  simp [smCost, Sm.cost, Expr.cost, h2q3k1akS4, Sm.step, slEv, Function.update_apply, a0, a3, a19,
    a30, a36, h2q3k1akE_O, h2q3k1akE_Mf, h2q3k1akE_Rf, h2q3k1akE_Tc, hcb.symm]
  omega

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aTopKeyCore` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a `top`, `key`: the body as an `IEnds` on plain naturals
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxHeartbeats 800000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3k1akKey_core {lim : Limits} {P : Program} {d a B : ℕ} (hStd : Std lim)
    (hB : (B : ℤ) ≤ lim.word) (hd : d+2 < lim.depth)
    (hPc : P[a+1]? = some pcClog4Body) (hPd : P[a+2]? = some h2q3sDivBody)
    (hPp : P[a+3]? = some h2q3k1akPowBody) (hPh : P[a+4]? = some h2q3k1lHalf)
    (hPg : P[a+5]? = some (h2q3k1akGProc (a+3) (a+6)))
    (hPq : P[a+6]? = some (h2q3k1akPcProc (a+3)))
    (r0 z f oc rw r1 ctx red n p dsc S M : ℕ) (μ : ℕ → ℤ) (r : Set ℤ)
    (c q slab t aa sd res rq rr tq tr L gt g k p4 w idx cb bn b : ℕ)
    -- the memory
    (m1 : μ (r0+1) = rw) (m2 : μ (rw+1) = r1) (m3 : μ (r1+1) = ctx) (m4 : μ (r1+2) = red)
    (m5 : μ ctx = n) (m6 : μ (ctx+6) = p) (m7 : μ (rw+2) = dsc) (m8 : μ dsc = S)
    (m9 : μ (r0+7) = M) (mb : μ (r0+9) = b)
    -- the definitions
    (hc : c = Nat.clog 4 (z+1)) (hq : q = z/(S+1)) (hslab : slab = q/(n*n))
    (ht : t = q-slab*(n*n)) (haa : aa = Nat.clog 4 p) (hsd : sd = 2^aa)
    (hres : (μ (red+t)).toNat = res) (hrq : rq = res/sd) (hrr : rr = res-rq*sd)
    (htq : tq = t/n) (htr : tr = t-tq*n)
    (hL : L = S/2) (hS2 : S = 2*L) (hgt : gt = oc+16*((S+8)*(S+8))+L*L)
    (hg : g = (h2q3k1abSg M μ gt (2^L)).length) (hk : k = L-M) (hp4 : p4 = 4^k) (hw : w = g*p4)
    (hidx : idx = if f = 1 then rq+sd*tq else rr+sd*tr) (hcb : cb = Nat.clog 4 (idx+1))
    (hbn : bn = idx/w)
    -- S1 facts
    (l1 : (r0 : ℤ)+1 ∈ r) (l2 : (rw : ℤ)+1 ∈ r) (l3 : (r1 : ℤ)+1 ∈ r) (l4 : (r1 : ℤ)+2 ∈ r)
    (l5 : (ctx : ℤ) ∈ r) (l6 : (ctx : ℤ)+6 ∈ r) (l7 : (rw : ℤ)+2 ∈ r) (l8 : (dsc : ℤ) ∈ r)
    (l9 : (r0 : ℤ)+7 ∈ r)
    (s1 : r0+1 < lim.space) (s2 : rw+1 < lim.space) (s3 : r1+1 < lim.space) (s4 : r1+2 < lim.space)
    (s5 : ctx < lim.space) (s6 : ctx+6 < lim.space) (s7 : rw+2 < lim.space) (s8 : dsc < lim.space)
    (s9 : r0+7 < lim.space)
    (hB1 : 1 ≤ B) (b1 : r0+7 ≤ B) (b2 : rw+2 ≤ B) (b3 : r1+2 ≤ B) (b4 : ctx+6 ≤ B)
    (b5 : dsc ≤ B) (hnn : n*n ≤ B) (hS : S+1 ≤ B)
    -- S2 facts
    (hn1 : 1 ≤ n) (hz1 : z+1 ≤ B) (h4B : 4 ≤ B) (hc4 : 4^c ≤ B) (hcc : c+c ≤ B)
    (hzm : z < 2^(c+c)) (hS1 : 1 ≤ S+1)
    (hdw1 : ((2*((S+1)*2^(c+c)) : ℕ) : ℤ) ≤ lim.word)
    (hdw2 : ((2*((n*n)*2^(c+c)) : ℕ) : ℤ) ≤ lim.word)
    (hdw3 : ((2*(n*2^(c+c)) : ℕ) : ℤ) ≤ lim.word)
    (hdw4 : ((2*(sd*2^aa) : ℕ) : ℤ) ≤ lim.word)
    (hresv : t < n*n → (red+t < lim.space ∧ ((red+t : ℕ) : ℤ) ∈ r ∧ red+t ≤ B))
    (hresn : t < n*n → 0 ≤ μ (red+t)) (hresl : res < sd*sd)
    (hpB : 4^aa ≤ B) (hsdn : sd ≤ n)
    (haB : aa ≤ B) (hpow : ∀ j ≤ aa, 2^j ≤ B) (hpw : ((aa : ℕ) : ℤ) ≤ lim.word)
    -- S3 facts
    (h16 : 16 ≤ B) (hML : M ≤ L) (hBL : 4*L+4 ≤ B) (h2B : 2 ≤ B) (hLB : 2^L ≤ B)
    (hgtB : gt+2^L ≤ B) (hU : (S+8)*(S+8) ≤ B) (hU16 : 16*((S+8)*(S+8)) ≤ B) (hSB : S+8 ≤ B)
    (hLL : L*L ≤ B) (hoc16 : oc+16*((S+8)*(S+8)) ≤ B)
    (hpow4 : ∀ j ≤ k, 4^j ≤ B) (hkw : (k : ℤ) ≤ lim.word) (hwB : g*p4 ≤ B)
    (hH : ∀ r0' : Set ℤ, r ⊆ r0' → H2q3k1akGHyp M L gt r0 μ r0' lim.space)
    -- S4 facts
    (hi1 : idx+1 ≤ B) (hc4' : 4^cb ≤ B) (hcc' : cb+cb ≤ B) (hw1 : 1 ≤ w) (hidxm : idx < 2^(cb+cb))
    (hdw : ((2*(w*2^(cb+cb)) : ℕ) : ℤ) ≤ lim.word)
    (hl : (r0 : ℤ)+9 ∈ r) (hsp : r0+9 < lim.space) (hbB : r0+9 ≤ B)
    (hbb : b ≤ B) (hsl : slab ≤ B) (hoc : oc+8 ≤ B) (hocs : oc+8 ≤ lim.space) (hbnB : bn ≤ B) :
    IEnds lim P d (h2q3k1akBody a) (m3init [r0, z, f, oc] μ r).σ r
      (100+(500+300*c+100*aa)+(2^L*(60*(L+1)^2+70)+100*L+400)+(200+100*cb))
      (fun σ' r' => σ'.mem = (fun y => if y = oc+7 then (b : ℤ) else if y = oc+6 then (bn : ℤ)
        else if y = oc+5 then (slab : ℤ) else μ y) ∧
        insert ((oc : ℤ)+7) (insert ((oc : ℤ)+6) (insert ((oc : ℤ)+5) r)) ⊆ r') := by
  set s0 := m3init [r0, z, f, oc] μ r with hs0
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, eμ, er⟩ :=
    h2q3k1akS1_run a r0 z f oc rw r1 ctx red n p dsc S M μ r m1 m2 m3 m4 m5 m6 m7 m8 m9
  set st1 := smRun (h2q3k1akE a) h2q3k1akS1 s0 with hst1
  have hok1 : smOk (h2q3k1akE a) lim P d B h2q3k1akS1 s0 :=
    h2q3k1akS1_ok r0 z f oc rw r1 ctx red n p dsc S M μ r m1 m2 m3 m4 m5 m6 m7 m8 m9 l1 l2 l3 l4 l5
      l6 l7 l8 l9 s1 s2 s3 s4 s5 s6 s7 s8 s9 hB1 b1 b2 b3 b4 b5 hnn hS
  have hres' : (st1.μ (red+t)).toNat = res := by rw [eμ]; exact hres
  have hrun2 := h2q3k1akS2_run a z f red n p S st1 c q slab t aa sd res rq rr tq tr e1 e2 e7 e8 e9
    e13 e14 hc hq hslab ht haa hsd hres' hrq hrr htq htr
  obtain ⟨f1, f2, f3, f0, f7, f8, f9, f11, f12, f13, f14, f16, f17, f18, f19, f20, f21, f22, f23, f24,
    f25, f26, f27, f28, f29, f30, fμ, fr⟩ := hrun2
  set st2 := smRun (h2q3k1akE a) (h2q3k1akS2 a) st1 with hst2
  have hok2 : smOk (h2q3k1akE a) lim P d B (h2q3k1akS2 a) st1 :=
    h2q3k1akS2_ok (d := d) hStd hB (by omega) hPc hPd hPp z f red n p S st1 c q slab t aa sd res rq rr
      tq tr e1 e2 e7 e8 e9 e13 e14 hc hq hslab ht haa hsd hres' hrq hrr htq htr hn1 hz1 h4B hc4 hcc
      hzm hS1 hdw1 hdw2 hdw3 hdw4 (by rw [er]; exact hresv) (by rw [eμ]; exact hresn) hresl hpB
      hnn hsdn haB hpow hpw
  have hg' : g = (h2q3k1abSg M st2.μ gt (2^L)).length := by rw [fμ, eμ]; exact hg
  have hrun3 := h2q3k1akS3_run a oc S M st2 L gt g k p4 w (by rw [f3, e3]) (by rw [f11, e11])
    (by rw [f12, e12]) rfl hL hgt hg' hk hp4 hw
  obtain ⟨g1, g31, g32, g33, g34, g35, g36, gμ, gr⟩ := hrun3
  set st3 := smRun (h2q3k1akE a) (h2q3k1akS3 a) st2 with hst3
  have hok3 : smOk (h2q3k1akE a) lim P d B (h2q3k1akS3 a) st2 :=
    h2q3k1akS3_ok (d := d) hB hd hPp hPh hPg hPq oc S M st2 L gt g k p4 w rfl (by rw [f3, e3])
      (by rw [f11, e11]) (by rw [f12, e12]) hL hS2 hgt hg' hk hp4 hw h16 hML hBL h2B hLB hgtB hU hU16
      hSB hLL hoc16 hpow4 hkw hwB (by
        intro r0' hr'
        rw [fμ, eμ, f0, e0]
        rw [fr, er] at hr'
        exact hH r0' hr')
  have b0 : st3.ρ 0 = r0 := by rw [g1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), f0, e0]
  have b3' : st3.ρ 3 = oc := by rw [g1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), f3, e3]
  have b19 : st3.ρ 19 = slab := by rw [g1 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), f19]
  have b30 : st3.ρ 30 = idx := by rw [g1 30 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), f30, hidx]
  have bμ : st3.μ = μ := by rw [gμ, fμ, eμ]
  have hb' : st3.μ (r0+9) = b := by rw [bμ]; exact mb
  have bR : st3.r = r := by rw [gr, fr, er]
  have hrun4 := h2q3k1akS4_run a r0 oc b st3 idx w slab bn b0 b3' b19 b30 g36 hb' hbn
  have hok4 : smOk (h2q3k1akE a) lim P d B (h2q3k1akS4 a) st3 :=
    h2q3k1akS4_ok hStd hB (by omega) hPc hPd r0 oc b slab idx w cb bn st3 b0 b3' b19 b30 g36 hb' hcb
      hbn h4B hi1 hc4' hcc' hw1 hidxm hdw (by rw [bR]; exact hl) hsp hbB hbb hsl hoc hocs hbnB
  have hokall : smOk (h2q3k1akE a) lim P d B (h2q3k1akSm a) s0 := by
    unfold h2q3k1akSm
    rw [smOk_append, smOk_append, smOk_append, smRun_append, smRun_append]
    exact ⟨⟨⟨hok1, hok2⟩, hok3⟩, hok4⟩
  have hI := smIEnds (h2q3k1akE a) hB (h2q3k1akSm a) s0 r (Set.Subset.refl _) hokall
  have hc1 := h2q3k1akS1_cost a s0
  have hc2 := h2q3k1akS2_cost a z f red n p S st1 c q slab t aa sd res rq rr tq tr e1 e2 e7 e8 e9 e13
    e14 hc hq hslab ht haa hsd hres' hrq hrr htq htr
  have hc3 := h2q3k1akS3_cost a oc S M st2 L gt g k p4 w (by rw [f3, e3]) (by rw [f11, e11])
    (by rw [f12, e12]) hL hS2 hgt hg' hk hp4 hw
  have hc4'' := h2q3k1akS4_cost a r0 oc b st3 idx w slab cb b0 b3' b19 b30 g36 hcb
  unfold h2q3k1akBody
  refine IEnds.mono hI ?_ ?_
  · unfold h2q3k1akSm
    rw [smCost_append, smCost_append, smCost_append, smRun_append, smRun_append, smRun_append]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hc1 hc2) hc3) hc4''
  · rintro σ' r' ⟨h1, h2⟩
    unfold h2q3k1akSm at h1 h2
    rw [smRun_append, smRun_append, smRun_append] at h1 h2
    obtain ⟨hm4, hr4⟩ := hrun4
    refine ⟨?_, ?_⟩
    · rw [h1]
      simp only [SlSt.σ]
      rw [hm4, bμ]
    · rw [hr4, bR] at h2; exact h2

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aTopKeyDoneB` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a `top`, `key`: the good-table sum from the locator record
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3k1ak_g_eq {M k gt : ℕ} {μ : ℕ → ℤ}
    (H : ∀ Q : WalshBandBlock M k, μ (gt+h2q3k1aMask Q.1) =
      if Q ∈ selectorPhysicalGoodCatalog M k then 1 else 0) :
    (h2q3k1abSg M μ gt (2^(M+k))).length = (selectorPhysicalGoodCatalog M k).card := by
  rw [← h2q3k1ab_sorted_eq H]
  unfold h2q3k1a2Sorted
  rw [Finset.length_sort, Finset.card_map]

theorem h2q3k1ak_g_le (M k gt : ℕ) (μ : ℕ → ℤ) :
    (h2q3k1abSg M μ gt (2^(M+k))).length ≤ 2^(M+k) := by
  unfold h2q3k1abSg
  exact (List.length_filter_le _ _).trans (by simp)

theorem h2q3k1ak_ghyp {M k lc space dummy : ℕ} {μ : ℕ → ℤ} {live r0' : Set ℤ}
    (hL : H2Q3K1aLocAt μ live M k lc) (hsub : live ⊆ r0')
    (hsp : lc+(M+k)*(M+k)+2^(M+k) ≤ space)
    (hdl : (dummy : ℤ) ∈ live) (hdn : 0 ≤ μ dummy) (hds : dummy < space) :
    H2q3k1akGHyp M (M+k) (lc+(M+k)*(M+k)) dummy μ r0' space := by
  obtain ⟨-, -, h3, h4⟩ := hL
  refine ⟨?_, ?_, hsp, hsub hdl, hdn, hds⟩
  · intro m hm hpc
    obtain ⟨Q, hQ⟩ := h2q3k1ab_exists_mask hm
    have hc : Q.card = M := by rw [← h2q3k1abPc_mask, hQ]; exact hpc
    have := h3 ⟨Q, hc⟩
    simp only [hQ] at this
    rw [this]
    split_ifs <;> simp
  · intro m hm hpc
    apply hsub
    have := h4 (m + (M+k)*(M+k) : ℕ) (by positivity)
      (by exact_mod_cast (show m+(M+k)*(M+k) < (M+k)*(M+k)+2^(M+k) by omega))
    convert this using 1
    push_cast; ring

theorem h2q3k1ak_post {mem μ' : ℕ → ℤ} {live r' : Set ℤ} {oc slab bn b : ℕ}
    (hm : μ' = fun y => if y = oc+7 then (b : ℤ) else if y = oc+6 then (bn : ℤ)
      else if y = oc+5 then (slab : ℤ) else mem y)
    (hr : insert ((oc : ℤ)+7) (insert ((oc : ℤ)+6) (insert ((oc : ℤ)+5) live)) ⊆ r') :
    (∀ y, (y < oc+5 ∨ oc+8 ≤ y) → μ' y = mem y) ∧ live ⊆ r' ∧
      H2Q3K1aKeyAt μ' r' oc slab bn b := by
  subst hm
  refine ⟨fun y hy => ?_, fun z hz => hr (by simp [hz]), ?_, ?_⟩
  · simp only
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi; omega
    rcases this with rfl | rfl | rfl <;> simp
  · intro i h0 hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    apply hr
    rcases this with rfl | rfl | rfl <;> simp <;> (try ring_nf) <;> simp
  
end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aFillTopFmt` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill`: the driver `fTop` (code and sub-specs)

Status: IN PROGRESS. The driver is proved from two procedure specs (`H2q3kftIncSpec`,
`H2q3kftWordSpec`) in the files `FillTopRun*`; the two specs are proved in `FillTopInc*`
and `FillTopWord*`. (No `sorry` stubs: the proof of the driver takes the two specs as hypotheses.)

Library at `b`: `[top, ceil, inc, word]`, with the helpers `scan, addr, crop, prep` at `a1 … a4`.

* `inc(st, L)`: the mixed-radix odometer step over `2L` digit cells (base 4 for the first `L`,
  base 3 for the rest): the word of index `c` becomes the word of index `c+1`.
* `word(M,k,st,out,pw,lc,tb,rg,nR,right,oc)`: the operand value of the word at `st`.
* `top(r₀, z, side, oc)`: lay out, `prep`, zero the word, then for `c < 12^L`:
  `tab[c] := word(…)`, `inc`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false

noncomputable section

/-! ## The odometer -/

/-- The radix product below position `i`: `4^i` for `i < L`, then `4^L·3^(i-L)`. -/
def h2q3kftPr (L i : ℕ) : ℕ := if i < L then 4^i else 4^L*3^(i-L)

/-- The base at position `i`. -/
def h2q3kftBs (L i : ℕ) : ℕ := if i < L then 4 else 3

/-- The digit of `c` at position `i`. -/
def h2q3kftDig (L c i : ℕ) : ℕ := c / h2q3kftPr L i % h2q3kftBs L i

/-- The loop body of `inc`, registers `0 st, 1 L, 2 carry, 3 i, 4 t, 5 base, 6 n, 7 wrap`. -/
def h2q3kftIncLoop : List Sm :=
  [.ld 4 (v 0 +' v 3), .set 5 (k 3), .cset (.lt (v 3) (v 1)) 5 (k 4), .set 6 (v 4 +' v 2),
   .set 7 (k 0), .cset (.eq (v 6) (v 5)) 7 (k 1), .set 6 (v 6 -' v 5 *' v 7),
   .st (v 0 +' v 3) (v 6), .set 2 (v 7)]

/-- `inc(st, L)`. -/
def h2q3kftIncBody : Stmt :=
  smStmt [.set 2 (k 1)] ;; (Stmt.for 3 (v 1 +' v 1) (smStmt h2q3kftIncLoop) ;; smStmt [])

/-- `inc` steps the odometer word from index `c` to `c+1`. -/
def H2q3kftIncSpec (p : ℕ) (P : Program) : Prop :=
  P[p]? = some h2q3kftIncBody →
  ∀ (lim : Limits) (d L st c : ℕ) (mem : ℕ → ℤ) (live : Set ℤ),
    Std lim → d < lim.depth → st+2*L ≤ lim.space →
    H2Q3K1a2WordAt mem live L st (h2q3k1alWord L c) →
    IMeets lim P p d [(st : ℤ), (L : ℤ)] mem live (100*(L+1))
      (fun _ μ' r' => (∀ y, Outside st (2*L) y → μ' y = mem y) ∧ live ⊆ r' ∧
        H2Q3K1a2WordAt μ' r' L st (h2q3k1alWord L (c+1)))

/-! ## The word procedure -/

/-- The part of `word` after the scan: registers `0 M, 1 k, 2 st, 3 out, 4 pw, 5 lc, 6 tb,
7 rg, 8 nR, 9 right, 10 oc, 11 L, 13–17` the scan words (`|private|, mask, |rareN|, |rareO|,
nbits`), `18–21` the good flag, `22–24` the three addresses, `25` the crop bit, `26–33` the band
cell, `34` the run plus `L`, `35–37` the run test, `38, 39` the flag, `40` the band address,
`41` the address of `2^|rareN|`. -/
def h2q3kftWB (a2 a3 : ℕ) : List Sm :=
  [.set 11 (v 0 +' v 1),
   .ld 13 (v 3), .ld 14 (v 3 +' k 1), .ld 15 (v 3 +' k 2), .ld 16 (v 3 +' k 3), .ld 17 (v 3 +' k 4),
   .set 18 (k 0), .cset (.eq (v 13) (v 0)) 18 (k 1),
   .set 19 (v 4), .cset (.eq (v 13) (v 0)) 19 (v 5 +' v 11 *' v 11 +' v 14),
   .ld 20 (v 19), .set 21 (v 18 *' v 20),
   .call a2 [v 5, v 0, v 11, v 2, k 3, v 4] 22,
   .call a2 [v 5, v 0, v 11, v 2 +' v 11, k 2, v 4] 23,
   .call a2 [v 5 +' v 0 *' v 11, v 1, v 11, v 2 +' v 11, k 1, v 4] 24,
   .call a3 [v 7, v 8, v 11, v 2] 25,
   .ld 26 (v 4 +' v 11), .set 27 (v 26 *' v 26), .ld 28 (v 4 +' v 0), .set 29 (v 28 *' v 28),
   .ld 30 (v 4 +' v 1),
   .set 31 (v 22), .set 32 (v 23), .cset (.eq (v 9) (k 1)) 31 (v 23),
   .cset (.eq (v 9) (k 1)) 32 (v 22),
   .set 33 (v 14 *' v 27 +' (v 17 *' v 30 +' v 24) *' v 29 +' v 31 *' v 28 +' v 32),
   .set 35 (v 15), .set 36 (v 16), .cset (.eq (v 9) (k 0)) 35 (v 16),
   .cset (.eq (v 9) (k 0)) 36 (v 15),
   .set 37 (k 0), .cset (.eq (v 35 +' v 11) (v 34 +' v 36)) 37 (k 1),
   .set 38 (v 21 *' v 25), .set 39 (v 38 *' v 37),
   .set 40 (v 4), .cset (.eq (v 39) (k 1)) 40 (v 6 +' v 33),
   .set 41 (v 4 +' v 15)]

/-- `word(M,k,st,out,pw,lc,tb,rg,nR,right,oc)`. -/
def h2q3kftWordBody (a1 a2 a3 : ℕ) : Stmt :=
  .call a1 [v 0, v 1, v 2, v 4, v 3] 12 ;; (.set 12 (k 0) ;;
  (.set 34 (M (v 10 +' k 1) +' (v 0 +' v 1)) ;;
  (smStmt (h2q3kftWB a2 a3) ;; .set 0 ((v 39 *' M (v 41)) *' M (v 40)))))

/-- The time of `word`. -/
def h2q3kftWordTime (c1 c2 c3 nR L : ℕ) : ℕ := (2000+c1+3*c2+c3)*((nR+1)*(L+1)^2)

/-- `word` returns the operand value of the word at `st`, and writes only the scan cells. -/
def H2q3kftWordSpec (ps : PlanStage) (c1 c2 c3 : ℕ) (A : H2Q3K1a2Addr) (p : ℕ) (P : Program) :
    Prop :=
  P[p]? = some (h2q3kftWordBody A.a1 A.a2 A.a3) →
  H2Q3K1a2ScanSpec c1 A P → H2Q3K1a2AddrSpec c2 A P → H2Q3K1a2CropSpec c3 A P →
  ∀ (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (z : Fin (h2QReqs x hp)) (right : Bool) (mem : ℕ → ℤ) (live : Set ℤ)
    (oc lc tb st out pw rg nR : ℕ) (u : WalshOperandWords (mid x hp+outer x hp)),
    Std lim → d+6 ≤ lim.depth → ((2^(4*(mid x hp+outer x hp)+8) : ℕ) : ℤ) ≤ lim.word →
    nR ≤ ps.pairC → ps.pairC ≤ planPairC →
    Seg mem pw (powList 2 (mid x hp+outer x hp+1)) →
    oracleLightDenseSpan live pw (mid x hp+outer x hp+1) →
    plan.regions = Finset.range nR →
    H2Q3K1a2RowsAt mem live (mid x hp+outer x hp) nR rg plan.sites
      (if right then plan.capR else plan.capL) (if right then plan.capL else plan.capR) →
    H2Q3K1aLocAt mem live (mid x hp) (outer x hp) lc →
    H2Q3K1aBandAt mem live (h2q3k1aBand hn source plan b hb z right) tb →
    mem (oc+1) = h2q3k1aRun z → ((oc+1 : ℕ) : ℤ) ∈ live → oc+1 < lim.space →
    H2Q3K1a2WordAt mem live (mid x hp+outer x hp) st u →
    lc+((mid x hp+outer x hp)*(mid x hp+outer x hp)+2^(mid x hp+outer x hp)) ≤ lim.space →
    tb+8^(mid x hp+outer x hp) ≤ lim.space → pw+(mid x hp+outer x hp+1) ≤ lim.space →
    rg+nR*(mid x hp+outer x hp+2) ≤ lim.space → st+2*(mid x hp+outer x hp) ≤ lim.space →
    out+5 ≤ lim.space →
    lc+((mid x hp+outer x hp)*(mid x hp+outer x hp)+2^(mid x hp+outer x hp)) ≤ out →
    tb+8^(mid x hp+outer x hp) ≤ out → pw+(mid x hp+outer x hp+1) ≤ out →
    rg+nR*(mid x hp+outer x hp+2) ≤ out → st+2*(mid x hp+outer x hp) ≤ out → oc+2 ≤ out →
    IMeets lim P p d [((mid x hp : ℕ) : ℤ), ((outer x hp : ℕ) : ℤ), (st : ℤ), (out : ℤ), (pw : ℤ),
        (lc : ℤ), (tb : ℤ), (rg : ℤ), (nR : ℤ), (if right then 1 else 0 : ℤ), (oc : ℤ)] mem live
      (h2q3kftWordTime c1 c2 c3 nR (mid x hp+outer x hp))
      (fun ret μ' r' => ret = h2Q3KOp hn source plan b hb z right u ∧
        (∀ y, Outside out 5 y → μ' y = mem y) ∧ live ⊆ r')

/-! ## The driver -/

/-- The sub-part layout numbers: the context of `prep` at `pr = Wk`, then the word, then the scan
cells. `654+325·L = FLen` at `pairC = 324`. -/
def h2q3kftSt (pr L : ℕ) : ℕ := pr+(654+325*L)

/-- The prefix of the driver: `M, L, k, S, lc, cnt, tb, tab, pr, pw, rg, st, out`. -/
def h2q3kftPre (b : ℕ) : List Sm :=
  [.ld 4 (v 0 +' k 7), .call (b+1) [v 4] 5, .set 6 (v 5 -' v 4), .set 7 (v 5 +' v 5),
   .set 8 (v 7 +' k 8), .set 9 (v 8 *' v 8), .set 10 (v 3 +' (k 16 *' v 9)),
   .ld 11 (v 0 +' k 6), .set 12 (v 10 +' v 7 *' v 7 +' v 11), .set 13 (v 12 +' v 11),
   .set 14 (v 13 +' v 11), .set 15 (v 14 +' k 5), .set 16 (v 15 +' v 5 +' k 1),
   .set 17 (v 14 +' (k 654 +' k 325 *' v 5)), .set 18 (v 17 +' v 5 +' v 5), .set 20 (k 1)]

/-- The driver body. -/
def h2q3kftTopBody (b a4 : ℕ) : Stmt :=
  smStmt (h2q3kftPre b) ;;
  (Stmt.for 21 (v 5) (smStmt [.set 20 (v 20 *' k 12)]) ;;
  (.call a4 [v 0, v 2, v 14] 19 ;;
  (smStmt [.ld 22 (v 14 +' k 2)] ;;
  (Stmt.for 23 (v 7) (smStmt [.st (v 17 +' v 23) (k 0)]) ;;
  (Stmt.for 24 (v 20)
    (.call (b+3) ([4, 6, 17, 18, 15, 10, 12, 16, 22, 2, 3].map v) 25 ;;
      (.store (v 13 +' v 24) (v 25) ;; .call (b+2) ([17, 5].map v) 26)) ;; .skip)))))

/-- The library of the driver at `b`. -/
def h2q3kftLib (b a1 a2 a3 a4 : ℕ) : Program :=
  [h2q3kftTopBody b a4, pcCeilBody, h2q3kftIncBody, h2q3kftWordBody a1 a2 a3]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aFillTopWordMath` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: the value of `word` (math)

The operand value of a word is the product of three tests and a band read:
`op u = [crop] · [run] · 2^|rareN| · [card = M] · [Q ∈ good] · band(Q, bits, freq, middle)`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

noncomputable section

theorem h2q3kft_cell_lt {M k : ℕ} (Q : WalshBandBlock M k) (normal freq : Fin k → Bool)
    (h : (Fin M → Bool) × (Fin M → Bool)) : h2q3k1aCell Q normal freq h < 8^(M+k) := by
  unfold h2q3k1aCell
  have h1 := h2q3k1ab_mask_lt Q.1
  have h2 := h2q3k1at_bits_lt normal
  have h3 := h2q3k1at_bits_lt freq
  have h4 := h2q3k1at_bits_lt h.1
  have h5 := h2q3k1at_bits_lt h.2
  have e1 : (4:ℕ)^(M+k) = 4^M*4^k := pow_add _ _ _
  have e2 : (8:ℕ)^(M+k) = 2^(M+k)*4^(M+k) := by
    rw [show (8:ℕ) = 2*4 by norm_num, mul_pow]
  have e3 : (4:ℕ)^M = 2^M*2^M := by rw [show (4:ℕ) = 2*2 by norm_num, mul_pow]
  have e4 : (4:ℕ)^k = 2^k*2^k := by rw [show (4:ℕ) = 2*2 by norm_num, mul_pow]
  set A := h2q3k1aBits normal
  set F := h2q3k1aBits freq
  set H1 := h2q3k1aBits h.1
  set H2 := h2q3k1aBits h.2
  have hA : A*2^k+F < 4^k := by
    rw [e4]; nlinarith [Nat.zero_le (2^k)]
  have hH : H1*2^M+H2 < 4^M := by
    rw [e3]; nlinarith [Nat.zero_le (2^M)]
  have hmid : (A*2^k+F)*4^M+(H1*2^M+H2) < 4^(M+k) := by
    rw [e1]
    have : (A*2^k+F+1)*4^M ≤ 4^k*4^M := Nat.mul_le_mul_right _ hA
    nlinarith [Nat.zero_le (4^M)]
  have hm : h2q3k1aMask Q.1*4^(M+k) + 4^(M+k) ≤ 2^(M+k)*4^(M+k) :=
    by nlinarith [Nat.zero_le (4^(M+k))]
  rw [e2]
  have e5 : h2q3k1aMask Q.1*4^(M+k)+(A*2^k+F)*4^M+H1*2^M+H2 =
      h2q3k1aMask Q.1*4^(M+k)+((A*2^k+F)*4^M+(H1*2^M+H2)) := by ring
  nlinarith

open Classical in
/-- The operand value, from the global read. -/
theorem h2q3kft_op_formula {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (z : Fin (h2QReqs x hp)) (right : Bool) (nR : ℕ) (hreg : plan.regions = Finset.range nR)
    (u : WalshOperandWords (mid x hp+outer x hp)) :
    h2Q3KOp hn source plan b hb z right u =
      if h2q3k1a2CropOk nR plan.sites (if right then plan.capR else plan.capL)
          (if right then plan.capL else plan.capR) u = true then
        if walshGlobalRun right u.1 u.2 = h2q3k1aRun z then
          (2:ℤ)^(alignedNormalRare u.1).card *
            walshGlobalRead right (selectorPhysicalGoodCatalog (mid x hp) (outer x hp))
              (APSP.PriceCertificate.deterministicBinaryLocatorMatrices (mid x hp) (outer x hp)
                Finset.univ).1
              (APSP.PriceCertificate.deterministicBinaryLocatorMatrices (mid x hp) (outer x hp)
                Finset.univ).2
              (h2q3k1aBand hn source plan b hb z right) u.1 u.2
        else 0
      else 0 := by
  rw [h2q3k1a_op_eq]
  unfold walshRegionalCrop walshGlobalOperand h2q3k1a2CropOk
  simp only [hreg, Finset.mem_range, decide_eq_true_eq]

open Classical in
/-- The register value of `word` is the operand value. `g` is the good-table bit read at the
mask, `ok` the flag product, `cellv` the band cell read at the address of the cell. -/
theorem h2q3kft_val {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (z : Fin (h2QReqs x hp)) (right : Bool) (nR : ℕ) (hreg : plan.regions = Finset.range nR)
    (u : WalshOperandWords (mid x hp+outer x hp)) (g cr runeq : ℕ) (cellv : ℤ) (tbv : ℕ → ℤ)
    (hg : (alignedNormalPrivate u.1).card = mid x hp →
      g = if (∃ hc : (alignedNormalPrivate u.1).card = mid x hp,
        (⟨alignedNormalPrivate u.1, hc⟩ : WalshBandBlock (mid x hp) (outer x hp)) ∈
          selectorPhysicalGoodCatalog (mid x hp) (outer x hp)) then 1 else 0)
    (hcr : cr = if h2q3k1a2CropOk nR plan.sites (if right then plan.capR else plan.capL)
          (if right then plan.capL else plan.capR) u = true then 1 else 0)
    (hrun : runeq = if walshGlobalRun right u.1 u.2 = h2q3k1aRun z then 1 else 0)
    (hband : ∀ (Q : WalshBandBlock (mid x hp) (outer x hp)) normal freq h,
      tbv (h2q3k1aCell Q normal freq h) = h2q3k1aBand hn source plan b hb z right Q normal freq h)
    (hcell : (if (alignedNormalPrivate u.1).card = mid x hp then 1 else 0) * g * cr * runeq = 1 →
      cellv = tbv (h2q3k1aMask (alignedNormalPrivate u.1)*(2^(mid x hp+outer x hp))^2 +
        (h2q3k1a2NBits u.1*2^(outer x hp) +
          h2q3k1aBits (walshRawAddress (APSP.PriceCertificate.deterministicBinaryLocatorMatrices
            (mid x hp) (outer x hp) Finset.univ).2 u.2 (1 : Fin 3)))*(2^(mid x hp))^2 +
        (if right then h2q3k1aBits (walshRawAddress
            (APSP.PriceCertificate.deterministicBinaryLocatorMatrices (mid x hp) (outer x hp)
              Finset.univ).1 u.2 (2 : Fin 3))
          else h2q3k1aBits (walshRawAddress
            (APSP.PriceCertificate.deterministicBinaryLocatorMatrices (mid x hp) (outer x hp)
              Finset.univ).1 u.1 (3 : Fin 4)))*2^(mid x hp) +
        (if right then h2q3k1aBits (walshRawAddress
            (APSP.PriceCertificate.deterministicBinaryLocatorMatrices (mid x hp) (outer x hp)
              Finset.univ).1 u.1 (3 : Fin 4))
          else h2q3k1aBits (walshRawAddress
            (APSP.PriceCertificate.deterministicBinaryLocatorMatrices (mid x hp) (outer x hp)
              Finset.univ).1 u.2 (2 : Fin 3)))) ) :
    ((((if (alignedNormalPrivate u.1).card = mid x hp then 1 else 0) * g * cr * runeq : ℕ) : ℤ) *
        2^(alignedNormalRare u.1).card) * cellv = h2Q3KOp hn source plan b hb z right u := by
  rw [h2q3kft_op_formula hn source plan b hb z right nR hreg u]
  by_cases hC : (alignedNormalPrivate u.1).card = mid x hp
  · by_cases hQ : (⟨alignedNormalPrivate u.1, hC⟩ : WalshBandBlock (mid x hp) (outer x hp)) ∈
        selectorPhysicalGoodCatalog (mid x hp) (outer x hp)
    · have hg1 : g = 1 := by rw [hg hC]; simp [hC, hQ]
      by_cases hc1 : h2q3k1a2CropOk nR plan.sites (if right then plan.capR else plan.capL)
          (if right then plan.capL else plan.capR) u = true
      · by_cases hr1 : walshGlobalRun right u.1 u.2 = h2q3k1aRun z
        · have hcr1 : cr = 1 := by rw [hcr]; simp [hc1]
          have hrun1 : runeq = 1 := by rw [hrun]; simp [hr1]
          have hcv := hcell (by simp [hC, hg1, hcr1, hrun1])
          rw [hcv]
          simp only [hc1, hr1, if_true, hC, hg1, hcr1, hrun1]
          unfold walshGlobalRead
          simp only [hC, dif_pos, hQ, if_true]
          have := hband ⟨alignedNormalPrivate u.1, hC⟩
          unfold h2q3k1aCell at this
          have e1 : (2^(mid x hp+outer x hp))^2 = 4^(mid x hp+outer x hp) := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          have e2 : (2^(mid x hp))^2 = 4^(mid x hp) := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          have hnb : h2q3k1a2NBits u.1 = h2q3k1aBits (fun j : Fin (outer x hp) =>
              decide (u.1 ((binaryLocatorIndex (mid x hp) (outer x hp)
                ⟨alignedNormalPrivate u.1, hC⟩) (Sum.inr j)) = 1)) := by
            unfold h2q3k1a2NBits; rw [dif_pos hC]
          rw [e1, e2, hnb]
          cases right
          · have key := this (fun j : Fin (outer x hp) => decide (u.1 ((binaryLocatorIndex (mid x hp)
              (outer x hp) ⟨alignedNormalPrivate u.1, hC⟩) (Sum.inr j)) = 1))
              (walshRawAddress (deterministicBinaryLocatorMatrices (mid x hp) (outer x hp)
                Finset.univ).2 u.2 1)
              (walshRawAddress (deterministicBinaryLocatorMatrices (mid x hp) (outer x hp)
                Finset.univ).1 u.1 3, walshRawAddress (deterministicBinaryLocatorMatrices (mid x hp)
                (outer x hp) Finset.univ).1 u.2 2)
            simp only [Bool.false_eq_true, if_false, Nat.cast_one, one_mul, mul_one]
            rw [key]
          · have key := this (fun j : Fin (outer x hp) => decide (u.1 ((binaryLocatorIndex (mid x hp)
              (outer x hp) ⟨alignedNormalPrivate u.1, hC⟩) (Sum.inr j)) = 1))
              (walshRawAddress (deterministicBinaryLocatorMatrices (mid x hp) (outer x hp)
                Finset.univ).2 u.2 1)
              (walshRawAddress (deterministicBinaryLocatorMatrices (mid x hp) (outer x hp)
                Finset.univ).1 u.2 2, walshRawAddress (deterministicBinaryLocatorMatrices (mid x hp)
                (outer x hp) Finset.univ).1 u.1 3)
            simp only [if_true, Nat.cast_one, one_mul, mul_one, Prod.swap]
            rw [key]
        · have hrun0 : runeq = 0 := by rw [hrun]; simp [hr1]
          simp [hrun0, hr1, hc1]
      · have hcr0 : cr = 0 := by rw [hcr]; simp [hc1]
        simp [hcr0, hc1]
    · have hg0 : g = 0 := by rw [hg hC]; simp [hC, hQ]
      simp only [hg0, mul_zero, zero_mul, Nat.cast_zero]
      unfold walshGlobalRead
      simp [hC, hQ]
  · have : (if (alignedNormalPrivate u.1).card = mid x hp then 1 else 0) = 0 := by simp [hC]
    rw [this]
    unfold walshGlobalRead
    simp [hC]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aFillTopIncMath` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: the odometer step (math)

`h2q3kftDig L c i` is the digit of `c` at position `i`. Adding one: the carry into position `i`
is `[Pr i ∣ c+1]`, the new digit is `(dig + carry) mod base`, and the carry out is
`[dig + carry = base]`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false

noncomputable section

theorem h2q3kftPr_pos (L i : ℕ) : 0 < h2q3kftPr L i := by
  unfold h2q3kftPr; split_ifs <;> positivity

theorem h2q3kftBs_pos (L i : ℕ) : 0 < h2q3kftBs L i := by
  unfold h2q3kftBs; split_ifs <;> norm_num

theorem h2q3kftPr_succ (L i : ℕ) : h2q3kftPr L (i+1) = h2q3kftPr L i * h2q3kftBs L i := by
  unfold h2q3kftPr h2q3kftBs
  by_cases h : i < L
  · by_cases h' : i+1 < L
    · simp [h, h', pow_succ]
    · obtain rfl : L = i+1 := by omega
      simp [pow_succ]
  · have h' : ¬ i+1 < L := by omega
    simp only [h, h', ite_false]
    have : i+1-L = (i-L)+1 := by omega
    rw [this, pow_succ]; ring

/-- The carry into position `i` of `c+1`. -/
def h2q3kftCar (L c i : ℕ) : ℕ := if h2q3kftPr L i ∣ c+1 then 1 else 0

theorem h2q3kftCar_zero (L c : ℕ) : h2q3kftCar L c 0 = 1 := by
  simp [h2q3kftCar, h2q3kftPr]

theorem h2q3kftCar_le (L c i : ℕ) : h2q3kftCar L c i ≤ 1 := by
  unfold h2q3kftCar; split_ifs <;> omega

theorem h2q3kft_div_succ (L c i : ℕ) :
    (c+1) / h2q3kftPr L i = c / h2q3kftPr L i + h2q3kftCar L c i := by
  unfold h2q3kftCar; exact Nat.succ_div

theorem h2q3kftDig_lt (L c i : ℕ) : h2q3kftDig L c i < h2q3kftBs L i :=
  Nat.mod_lt _ (h2q3kftBs_pos L i)

theorem h2q3kft_dvd_succ (q b : ℕ) (hb : 0 < b) : b ∣ q+1 ↔ q % b + 1 = b := by
  have hr := Nat.mod_lt q hb
  by_cases hb1 : b = 1
  · subst hb1; simp [Nat.mod_one]
  · have h1 : 1 % b = 1 := Nat.mod_eq_of_lt (by omega)
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, h1]
    constructor
    · intro h
      by_contra hne
      rw [Nat.mod_eq_of_lt (by omega)] at h
      omega
    · intro h; rw [h, Nat.mod_self]

/-- The carry out of position `i`. -/
theorem h2q3kftCar_succ (L c i : ℕ) :
    h2q3kftCar L c (i+1) = if h2q3kftDig L c i + h2q3kftCar L c i = h2q3kftBs L i then 1 else 0 := by
  have hP := h2q3kftPr_pos L i
  have hb := h2q3kftBs_pos L i
  have hd := h2q3kftDig_lt L c i
  have hdiv := h2q3kft_div_succ L c i
  have key : h2q3kftPr L (i+1) ∣ c+1 ↔ (h2q3kftPr L i ∣ c+1 ∧
      h2q3kftDig L c i + h2q3kftCar L c i = h2q3kftBs L i) := by
    rw [h2q3kftPr_succ]
    constructor
    · intro h
      have h1 : h2q3kftPr L i ∣ c+1 := Dvd.dvd.trans (Dvd.intro _ rfl) h
      refine ⟨h1, ?_⟩
      have he : h2q3kftCar L c i = 1 := by simp [h2q3kftCar, h1]
      obtain ⟨m, hm⟩ := h
      have hm2 : (c+1) / h2q3kftPr L i = h2q3kftBs L i * m := by
        rw [hm, Nat.mul_assoc]; exact Nat.mul_div_cancel_left _ hP
      rw [hdiv, he] at hm2
      have : h2q3kftBs L i ∣ c / h2q3kftPr L i + 1 := ⟨m, hm2⟩
      rw [h2q3kft_dvd_succ _ _ hb] at this
      rw [he]; exact this
    · rintro ⟨h1, h2⟩
      have he : h2q3kftCar L c i = 1 := by simp [h2q3kftCar, h1]
      rw [he] at h2
      have h3 : h2q3kftBs L i ∣ c / h2q3kftPr L i + 1 := (h2q3kft_dvd_succ _ _ hb).2 h2
      rw [← he, ← hdiv] at h3
      obtain ⟨m, hm⟩ := h3
      refine ⟨m, ?_⟩
      have := Nat.div_mul_cancel h1
      rw [hm] at this
      rw [← this]; ring
  unfold h2q3kftCar at *
  by_cases h : h2q3kftPr L (i+1) ∣ c+1
  · rw [if_pos h]; rw [if_pos (key.1 h).2]
  · rw [if_neg h, if_neg]
    intro h'
    apply h
    exact key.2 ⟨by by_contra hc; simp [hc] at h'; omega, h'⟩

/-- The new digit. -/
theorem h2q3kftDig_succ (L c i : ℕ) :
    h2q3kftDig L (c+1) i =
      h2q3kftDig L c i + h2q3kftCar L c i -
        h2q3kftBs L i * (if h2q3kftDig L c i + h2q3kftCar L c i = h2q3kftBs L i then 1 else 0) := by
  have hb := h2q3kftBs_pos L i
  have hd := h2q3kftDig_lt L c i
  have he := h2q3kftCar_le L c i
  have e1 : h2q3kftDig L (c+1) i = (h2q3kftDig L c i + h2q3kftCar L c i) % h2q3kftBs L i := by
    unfold h2q3kftDig at *
    rw [h2q3kft_div_succ, Nat.mod_add_mod]
  rw [e1]
  by_cases hw : h2q3kftDig L c i + h2q3kftCar L c i = h2q3kftBs L i
  · rw [if_pos hw, hw, Nat.mod_self]; omega
  · rw [if_neg hw, Nat.mod_eq_of_lt (by omega)]; omega

theorem h2q3kftDig_lo {L c i : ℕ} (h : i < L) : h2q3kftDig L c i = c / 4^i % 4 := by
  simp [h2q3kftDig, h2q3kftPr, h2q3kftBs, h]

theorem h2q3kftDig_hi {L c j : ℕ} : h2q3kftDig L c (L+j) = c / 4^L / 3^j % 3 := by
  simp [h2q3kftDig, h2q3kftPr, h2q3kftBs, Nat.div_div_eq_div_mul]

/-- The word cells hold the digits. -/
theorem h2q3kft_wordAt_iff (mem : ℕ → ℤ) (live : Set ℤ) (L st c : ℕ) :
    H2Q3K1a2WordAt mem live L st (h2q3k1alWord L c) ↔
      (∀ i < 2*L, mem (st+i) = ((h2q3kftDig L c i : ℕ) : ℤ)) ∧ oracleLightDenseSpan live st (2*L) := by
  unfold H2Q3K1a2WordAt
  constructor
  · rintro ⟨hA, hd⟩
    refine ⟨fun i hi => ?_, hd⟩
    by_cases h : i < L
    · have := (hA ⟨i, h⟩).1
      simp only [h2q3k1alWord] at this
      rw [this, h2q3kftDig_lo h]
    · have := (hA ⟨i-L, by omega⟩).2
      simp only [h2q3k1alWord] at this
      have e : st+L+(i-L) = st+i := by omega
      rw [e] at this
      rw [this, show i = L+(i-L) by omega, h2q3kftDig_hi]
      simp
  · rintro ⟨hA, hd⟩
    refine ⟨fun i => ⟨?_, ?_⟩, hd⟩
    · rw [hA i.val (by omega), h2q3kftDig_lo i.isLt]; rfl
    · rw [show st+L+i.val = st+(L+i.val) by ring, hA (L+i.val) (by omega), h2q3kftDig_hi]; rfl

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aFillTopIncRun` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: the odometer step `inc` (the run)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

/-- The environment of a call-free block. -/
def h2q3kftE0 : SmEnv := ⟨fun _ _ _ => 0, fun _ _ μ => μ, fun _ _ r => r, fun _ _ => 0⟩

/-- The memory after `j` digit updates. -/
def h2q3kftIncMem (μ0 : ℕ → ℤ) (st L c j : ℕ) : ℕ → ℤ := fun y =>
  if st ≤ y ∧ y < st+j then ((h2q3kftDig L (c+1) (y-st) : ℕ) : ℤ) else μ0 y

/-- The state after the prefix. -/
def h2q3kftS0 (st L : ℕ) (μ : ℕ → ℤ) (r : Set ℤ) : SlSt :=
  smRun h2q3kftE0 [.set 2 (k 1)] (m3init [st, L] μ r)

theorem h2q3kftInc_step (s : SlSt) (st L j d e : ℕ) (h0 : s.ρ 0 = st) (h1 : s.ρ 1 = L)
    (h2 : s.ρ 2 = e) (h3 : s.ρ 3 = j) (hmj : s.μ (st+j) = (d : ℤ)) :
    (smRun h2q3kftE0 h2q3kftIncLoop s).ρ 0 = st ∧ (smRun h2q3kftE0 h2q3kftIncLoop s).ρ 1 = L ∧
    (smRun h2q3kftE0 h2q3kftIncLoop s).ρ 2 = (if d+e = (if j < L then 4 else 3) then 1 else 0) ∧
    (smRun h2q3kftE0 h2q3kftIncLoop s).ρ 3 = j ∧
    (smRun h2q3kftE0 h2q3kftIncLoop s).μ = Function.update s.μ (st+j)
      (((d+e-(if j < L then 4 else 3)*(if d+e = (if j < L then 4 else 3) then 1 else 0) : ℕ)) : ℤ) ∧
    (smRun h2q3kftE0 h2q3kftIncLoop s).r = insert ((st+j : ℕ) : ℤ) s.r := by
  by_cases hjL : j < L
  · simp only [hjL, ite_true]
    by_cases hw : d+e = 4 <;>
    simp [smRun, h2q3kftIncLoop, Sm.step, slEv, Function.update_apply, h0, h1, h2, h3, hmj, Cn.b,
      hjL, hw]
  · simp only [hjL, ite_false]
    by_cases hw : d+e = 3 <;>
    simp [smRun, h2q3kftIncLoop, Sm.step, slEv, Function.update_apply, h0, h1, h2, h3, hmj, Cn.b,
      hjL, hw]

theorem h2q3kftInc_iter (st L c : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hμ : ∀ i < 2*L, μ (st+i) = ((h2q3kftDig L c i : ℕ) : ℤ)) :
    ∀ j ≤ 2*L,
      (smIter h2q3kftE0 h2q3kftIncLoop 3 (h2q3kftS0 st L μ r0) j).ρ 0 = st ∧
      (smIter h2q3kftE0 h2q3kftIncLoop 3 (h2q3kftS0 st L μ r0) j).ρ 1 = L ∧
      (smIter h2q3kftE0 h2q3kftIncLoop 3 (h2q3kftS0 st L μ r0) j).ρ 2 = h2q3kftCar L c j ∧
      (smIter h2q3kftE0 h2q3kftIncLoop 3 (h2q3kftS0 st L μ r0) j).ρ 3 = j ∧
      (smIter h2q3kftE0 h2q3kftIncLoop 3 (h2q3kftS0 st L μ r0) j).μ = h2q3kftIncMem μ st L c j ∧
      r0 ⊆ (smIter h2q3kftE0 h2q3kftIncLoop 3 (h2q3kftS0 st L μ r0) j).r ∧
      ∀ i < j, ((st+i : ℕ) : ℤ) ∈ (smIter h2q3kftE0 h2q3kftIncLoop 3 (h2q3kftS0 st L μ r0) j).r := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [smIter, h2q3kftS0, smRun, m3init, Sm.step, slEv, Function.update_apply,
      h2q3kftCar_zero, h2q3kftIncMem]
    funext y; simp [h2q3kftIncMem]
  | succ j ih =>
    intro hj
    obtain ⟨h0, h1, h2, h3, hm, hr, hc⟩ := ih (by omega)
    simp only [smIter]
    generalize smIter h2q3kftE0 h2q3kftIncLoop 3 (h2q3kftS0 st L μ r0) j = s at *
    have hdig : μ (st+j) = ((h2q3kftDig L c j : ℕ) : ℤ) := hμ j (by omega)
    have hmj : s.μ (st+j) = ((h2q3kftDig L c j : ℕ) : ℤ) := by
      rw [hm]; simp [h2q3kftIncMem, hdig]
    obtain ⟨g0, g1, g2, g3, g4, g5⟩ := h2q3kftInc_step s st L j _ _ h0 h1 h2 h3 hmj
    have hnew := h2q3kftDig_succ L c j
    have hcar := h2q3kftCar_succ L c j
    have hlt : h2q3kftBs L j = if j < L then 4 else 3 := rfl
    rw [← hlt] at g2 g4
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using g0
    · simpa using g1
    · simp [g2, hcar]
    · simp
    · simp only [g4, hm]
      funext y
      by_cases hy : y = st+j
      · subst hy
        have : (h2q3kftDig L c j + h2q3kftCar L c j -
            if h2q3kftDig L c j + h2q3kftCar L c j = h2q3kftBs L j then h2q3kftBs L j else 0) =
            h2q3kftDig L (c+1) j := by rw [hnew]; split_ifs <;> simp
        simp [h2q3kftIncMem, Function.update_apply, this]
      · simp only [Function.update_apply, hy, if_false, h2q3kftIncMem]
        by_cases hy2 : st ≤ y ∧ y < st+j
        · simp [hy2, show st ≤ y ∧ y < st+(j+1) by omega]
        · have : ¬ (st ≤ y ∧ y < st+(j+1)) := by omega
          simp [hy2, this]
    · simp only [g5]; exact fun z hz => Or.inr (hr hz) |> fun h => by simpa using h
    · intro i hi
      simp only [g5]
      by_cases hij : i = j
      · subst hij; simp
      · exact Set.mem_insert_of_mem _ (hc i (by omega))

theorem h2q3kftInc_ok {lim : Limits} {P : Program} {d B : ℕ} (st L c : ℕ) (μ : ℕ → ℤ)
    (r0 : Set ℤ) (hμ : ∀ i < 2*L, μ (st+i) = ((h2q3kftDig L c i : ℕ) : ℤ))
    (hr : ∀ i < 2*L, ((st+i : ℕ) : ℤ) ∈ r0) (hsp : st+2*L ≤ lim.space) (hsB : lim.space ≤ B)
    (h100 : 100 ≤ B) :
    ∀ j < 2*L, smOk h2q3kftE0 lim P d B h2q3kftIncLoop
      (smIter h2q3kftE0 h2q3kftIncLoop 3 (h2q3kftS0 st L μ r0) j) := by
  intro j hj
  obtain ⟨h0, h1, h2, h3, hm, hr', hc⟩ := h2q3kftInc_iter st L c μ r0 hμ j hj.le
  generalize smIter h2q3kftE0 h2q3kftIncLoop 3 (h2q3kftS0 st L μ r0) j = s at *
  have hdig : μ (st+j) = ((h2q3kftDig L c j : ℕ) : ℤ) := hμ j hj
  have hmj : s.μ (st+j) = ((h2q3kftDig L c j : ℕ) : ℤ) := by
    rw [hm]; simp [h2q3kftIncMem, hdig]
  have hlive : ((st+j : ℕ) : ℤ) ∈ s.r := hr' (hr j hj)
  have hlive' : (st : ℤ)+j ∈ s.r := by exact_mod_cast hlive
  have hd := h2q3kftDig_lt L c j
  have he := h2q3kftCar_le L c j
  have hlt : h2q3kftBs L j = if j < L then 4 else 3 := rfl
  generalize h2q3kftDig L c j = d' at *
  generalize h2q3kftCar L c j = e' at *
  by_cases hjL : j < L
  · simp only [hjL, ite_true] at hlt
    rw [hlt] at hd
    by_cases hw : d'+e' = 4 <;>
    simp [smOk, h2q3kftIncLoop, Sm.ok, Sm.step, slRok, slEv, Function.update_apply, h0, h1, h2, h3,
      hmj, Cn.b, Cn.ok, hjL, hw, hlive] <;> and_intros <;> first | omega | exact hlive'
  · simp only [hjL, ite_false] at hlt
    rw [hlt] at hd
    by_cases hw : d'+e' = 3 <;>
    simp [smOk, h2q3kftIncLoop, Sm.ok, Sm.step, slRok, slEv, Function.update_apply, h0, h1, h2, h3,
      hmj, Cn.b, Cn.ok, hjL, hw, hlive] <;> and_intros <;> first | omega | exact hlive'

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aFillTopIncDone` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: `inc` meets its spec (`h2q3kft_inc_done`)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

example (a n y : ℕ) : Outside a n y ↔ (y < a ∨ a+n ≤ y) := Iff.rfl

theorem h2q3kftInc_bodycost (st L c : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hμ : ∀ i < 2*L, μ (st+i) = ((h2q3kftDig L c i : ℕ) : ℤ)) (j : ℕ) (hj : j ≤ 2*L) :
    smCost h2q3kftE0 h2q3kftIncLoop (smIter h2q3kftE0 h2q3kftIncLoop 3 (h2q3kftS0 st L μ r0) j) =
      38 := by
  obtain ⟨h0, h1, h2, h3, hm, hr', hc⟩ := h2q3kftInc_iter st L c μ r0 hμ j hj
  generalize smIter h2q3kftE0 h2q3kftIncLoop 3 (h2q3kftS0 st L μ r0) j = s at *
  simp [smCost, Sm.cost, Expr.cost, h2q3kftIncLoop, Cn.cost]

theorem h2q3kftInc_cost (st L c : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hμ : ∀ i < 2*L, μ (st+i) = ((h2q3kftDig L c i : ℕ) : ℤ)) :
    m3cost h2q3kftE0 [.set 2 (k 1)] h2q3kftIncLoop [] 3 (v 1 +' v 1) (2*L)
      (m3init [st, L] μ r0) ≤ 100*(L+1) := by
  unfold m3cost
  have : ∑ j ∈ Finset.range (2*L), (Expr.cost (v 1 +' v 1) + smCost h2q3kftE0 h2q3kftIncLoop
      (smIter h2q3kftE0 h2q3kftIncLoop 3 (smRun h2q3kftE0 [.set 2 (k 1)] (m3init [st, L] μ r0)) j)
      + 7) = ∑ j ∈ Finset.range (2*L), 48 := Finset.sum_congr rfl fun j hj => by
    have := h2q3kftInc_bodycost st L c μ r0 hμ j (Finset.mem_range.1 hj).le
    simp only [h2q3kftS0] at this
    rw [this]; simp [Expr.cost]
  rw [this]
  simp [smCost, Sm.cost, Expr.cost, Sm.step, slEv, Finset.sum_const]
  omega

theorem h2q3kft_inc_done (p : ℕ) (P : Program) : H2q3kftIncSpec p P := by
  intro hp lim d L st c mem live hS hd hsp hW
  obtain ⟨hμ, hdense⟩ := (h2q3kft_wordAt_iff mem live L st c).1 hW
  have hr : ∀ i < 2*L, ((st+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := hdense i (by positivity) (by exact_mod_cast hi)
    simpa using this
  set B := lim.word.toNat with hBdef
  have hB : (B : ℤ) ≤ lim.word := (Int.toNat_of_nonneg (by linarith [hS.const_le])).le
  have hsB : lim.space ≤ B := by have := hS.space_le; omega
  have h100 : 100 ≤ B := by have := hS.const_le; omega
  have hit := h2q3kftInc_iter st L c mem live hμ
  have hok := h2q3kftInc_ok (lim := lim) (P := P) (d := d) (B := B) st L c mem live hμ hr hsp hsB h100
  have h2LB : 2*L ≤ B := by omega
  refine (m3proc3_imeets (d := d) h2q3kftE0 hB [.set 2 (k 1)] [] h2q3kftIncLoop 3 (v 1 +' v 1)
    (2*L) [st, L] mem live hp ?_ ?_ ?_ hok ?_ ?_).mono ?_ ?_
  · simp [smOk, Sm.ok, slRok, Sm.step, slEv, m3init]; omega
  · simp [h2q3kftIncLoop, Sm.dest]
  · intro j hj
    have h1 : (smIter h2q3kftE0 h2q3kftIncLoop 3 (smRun h2q3kftE0 [.set 2 (k 1)]
        (m3init [st, L] mem live)) j).ρ 1 = L := (hit j hj).2.1
    simp only [slRok, slEv, h1]; exact ⟨⟨trivial, trivial, by omega⟩, by omega⟩
  · simp [smOk]
  · exact le_trans (by exact_mod_cast h2LB) hB
  · exact h2q3kftInc_cost st L c mem live hμ
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨-, -, -, -, hm, hr0, hc⟩ := hit (2*L) le_rfl
    simp only [m3fin] at h1 h2 h3
    have hm' : μ' = h2q3kftIncMem mem st L c (2*L) := by rw [h2]; exact hm
    have hc' : ∀ i < 2*L, ((st+i : ℕ) : ℤ) ∈ r' := fun i hi => h3 (hc i hi)
    refine ⟨fun y hy => ?_, fun z hz => h3 (hr0 hz), ?_⟩
    · rw [hm']
      have : ¬ (st ≤ y ∧ y < st+2*L) := by
        rcases hy with hy | hy <;> omega
      simp [h2q3kftIncMem, this]
    · refine (h2q3kft_wordAt_iff μ' r' L st (c+1)).2 ⟨fun i hi => ?_, fun i h0 hi => ?_⟩
      · rw [hm']
        simp [h2q3kftIncMem, hi]
      · have := hc' i.toNat (by omega)
        have e : i = ((i.toNat : ℕ) : ℤ) := by omega
        rw [e]; simpa using this

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aFillTopWordRun` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: the register run of `word` after the scan
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

/-- The environment of `word` after the scan: the two helper calls return fixed values. A call
with six arguments is an address, one with four is the crop. -/
def h2q3kftWE (c2 c3 m1 m2 fr cr : ℕ) : SmEnv where
  O _ vals _ := if vals.length = 6 then
    (if vals.getD 4 0 = 3 then m1 else if vals.getD 4 0 = 2 then m2 else fr) else cr
  Mf _ _ μ := μ
  Rf _ _ r := r
  Tc _ vals := if vals.length = 6 then c2*((vals.getD 1 0+1)*(vals.getD 2 0+1))
    else c3*((vals.getD 1 0+1)*(vals.getD 2 0+1))

/-- The registers at the start of the part after the scan. -/
structure H2q3kftWIn (s : SlSt) (M k st out pw lc tb rg nR rt oc ρv : ℕ) : Prop where
  r0 : s.ρ 0 = M
  r1 : s.ρ 1 = k
  r2 : s.ρ 2 = st
  r3 : s.ρ 3 = out
  r4 : s.ρ 4 = pw
  r5 : s.ρ 5 = lc
  r6 : s.ρ 6 = tb
  r7 : s.ρ 7 = rg
  r8 : s.ρ 8 = nR
  r9 : s.ρ 9 = rt
  r34 : s.ρ 34 = ρv

/-- The values the part reads from memory. -/
structure H2q3kftWMem (μ : ℕ → ℤ) (M k out pw lc : ℕ) (card mask nr or nb g : ℕ) : Prop where
  c13 : μ out = (card : ℤ)
  c14 : μ (out+1) = (mask : ℤ)
  c15 : μ (out+2) = (nr : ℤ)
  c16 : μ (out+3) = (or : ℤ)
  c17 : μ (out+4) = (nb : ℤ)
  cg : μ (if card = M then lc+(M+k)*(M+k)+mask else pw) = (g : ℤ)
  pL : μ (pw+(M+k)) = ((2^(M+k) : ℕ) : ℤ)
  pM : μ (pw+M) = ((2^M : ℕ) : ℤ)
  pk : μ (pw+k) = ((2^k : ℕ) : ℤ)

/-- The flag of the run test. -/
def h2q3kftRunEq (rt L nr or ρv : ℕ) : ℕ :=
  if (if rt = 0 then or else nr)+L = ρv+(if rt = 0 then nr else or) then 1 else 0

/-- The band cell. -/
def h2q3kftCellV (M k mask nb fr m1 m2 rt : ℕ) : ℕ :=
  mask*(2^(M+k)*2^(M+k))+(nb*2^k+fr)*(2^M*2^M)+(if rt = 1 then m2 else m1)*2^M+
    (if rt = 1 then m1 else m2)

theorem h2q3kft_toNat_pow (n : ℕ) : ((2:ℤ)^n).toNat = 2^n := by
  have := Int.toNat_natCast (2^n)
  push_cast at this
  exact this

theorem h2q3kftWB_run {s : SlSt} {M k st out pw lc tb rg nR rt oc ρv card mask nr or nb g m1 m2 fr cr
    c2 c3 a2 a3 : ℕ} (hs : H2q3kftWIn s M k st out pw lc tb rg nR rt oc ρv)
    (hm : H2q3kftWMem s.μ M k out pw lc card mask nr or nb g) (hrt : rt = 0 ∨ rt = 1) :
    (smRun (h2q3kftWE c2 c3 m1 m2 fr cr) (h2q3kftWB a2 a3) s).ρ 39 =
      (if card = M then 1 else 0)*g*cr*h2q3kftRunEq rt (M+k) nr or ρv ∧
    (smRun (h2q3kftWE c2 c3 m1 m2 fr cr) (h2q3kftWB a2 a3) s).ρ 41 = pw+nr ∧
    (smRun (h2q3kftWE c2 c3 m1 m2 fr cr) (h2q3kftWB a2 a3) s).ρ 40 =
      (if (if card = M then 1 else 0)*g*cr*h2q3kftRunEq rt (M+k) nr or ρv = 1 then
        tb+h2q3kftCellV M k mask nb fr m1 m2 rt else pw) ∧
    (smRun (h2q3kftWE c2 c3 m1 m2 fr cr) (h2q3kftWB a2 a3) s).μ = s.μ ∧
    (smRun (h2q3kftWE c2 c3 m1 m2 fr cr) (h2q3kftWB a2 a3) s).r = s.r := by
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r34⟩ := hs
  obtain ⟨c13, c14, c15, c16, c17, cg, pL, pM, pk⟩ := hm
  rcases hrt with h | h <;> by_cases hc : card = M <;> simp only [hc, ite_true, ite_false] at cg <;>
  simp [h2q3kftWB, smRun, Sm.step, slEv, Function.update_apply, r0, r1, r2, r3, r4, r5, r6, r7, r8,
    r9, r34, c13, c14, c15, c16, c17, hc, cg, pL, pM, pk, Cn.b, h2q3kftWE, h2q3kftRunEq,
    h2q3kftCellV, h, h2q3kft_toNat_pow, ite_apply]

theorem h2q3kft_cell_num (M k mask nb fr h1 h2 : ℕ) (hmask : mask < 2^(M+k)) (hnb : nb < 2^k)
    (hfr : fr < 2^k) (h1l : h1 < 2^M) (h2l : h2 < 2^M) :
    mask*(2^(M+k)*2^(M+k))+(nb*2^k+fr)*(2^M*2^M)+h1*2^M+h2 < 8^(M+k) := by
  have e2 : (8:ℕ)^(M+k) = 2^(M+k)*(2^(M+k)*2^(M+k)) := by
    rw [← pow_add, ← pow_add, show (8:ℕ) = 2^3 by norm_num, ← pow_mul]
    congr 1; ring
  have e3 : (2^(M+k)*2^(M+k)) = 2^M*2^M*(2^k*2^k) := by
    rw [pow_add]; ring
  have hA : nb*2^k+fr < 2^k*2^k := by nlinarith [Nat.zero_le (2^k)]
  have hH : h1*2^M+h2 < 2^M*2^M := by nlinarith [Nat.zero_le (2^M)]
  have hmid : (nb*2^k+fr)*(2^M*2^M)+(h1*2^M+h2) < 2^(M+k)*2^(M+k) := by
    rw [e3]
    have : (nb*2^k+fr+1)*(2^M*2^M) ≤ 2^k*2^k*(2^M*2^M) := Nat.mul_le_mul_right _ hA
    nlinarith [Nat.zero_le (2^M*2^M)]
  have hm : (mask+1)*(2^(M+k)*2^(M+k)) ≤ 2^(M+k)*(2^(M+k)*2^(M+k)) :=
    Nat.mul_le_mul_right _ hmask
  rw [e2]
  nlinarith

set_option maxHeartbeats 8000000 in
/-- The side conditions of the part after the scan. -/
theorem h2q3kftWB_ok {lim : Limits} {P : Program} {d B : ℕ} {s : SlSt}
    {M k st out pw lc tb rg nR rt oc ρv card mask nr or nb g m1 m2 fr cr c2 c3 a2 a3 : ℕ}
    (hs : H2q3kftWIn s M k st out pw lc tb rg nR rt oc ρv)
    (hm : H2q3kftWMem s.μ M k out pw lc card mask nr or nb g) (hrt : rt = 0 ∨ rt = 1)
    (hd : d < lim.depth) (hB : 2^(4*(M+k)+8) ≤ B) (hsB : lim.space ≤ B)
    (hsp1 : lc+((M+k)*(M+k)+2^(M+k)) ≤ lim.space) (hsp2 : tb+8^(M+k) ≤ lim.space)
    (hsp3 : pw+(M+k+1) ≤ lim.space) (hsp4 : out+5 ≤ lim.space) (hsp5 : st+2*(M+k) ≤ lim.space)
    (hρ : ρv ≤ 2*(M+k)+1)
    (hmask : mask < 2^(M+k)) (hnb : nb < 2^k) (hfr : fr < 2^k) (hm1 : m1 < 2^M) (hm2 : m2 < 2^M)
    (hcr : cr ≤ 1) (hg : card = M → g ≤ 1) (hnr : nr ≤ M+k) (hor : or ≤ M+k)
    (hl0 : (out : ℤ) ∈ s.r) (hl1 : (out : ℤ)+1 ∈ s.r) (hl2 : (out : ℤ)+2 ∈ s.r)
    (hl3 : (out : ℤ)+3 ∈ s.r) (hl4 : (out : ℤ)+4 ∈ s.r)
    (hlg : card = M → (lc : ℤ)+((M : ℤ)+k)*((M : ℤ)+k)+mask ∈ s.r) (hlp : (pw : ℤ) ∈ s.r)
    (hlL : (pw : ℤ)+((M : ℤ)+k) ∈ s.r) (hlM : (pw : ℤ)+M ∈ s.r) (hlk : (pw : ℤ)+k ∈ s.r)
    (hA1 : ∀ r0 : Set ℤ, s.r ⊆ r0 → IMeets lim P a2 (d+1)
      [(lc : ℤ), (M : ℤ), (M : ℤ)+k, (st : ℤ), 3, (pw : ℤ)] s.μ r0 (c2*((M+1)*(M+k+1)))
      fun ret μ' r' => ret = (m1 : ℤ) ∧ μ' = s.μ ∧ s.r ⊆ r')
    (hA2 : ∀ r0 : Set ℤ, s.r ⊆ r0 → IMeets lim P a2 (d+1)
      [(lc : ℤ), (M : ℤ), (M : ℤ)+k, (st : ℤ)+((M : ℤ)+k), 2, (pw : ℤ)] s.μ r0
      (c2*((M+1)*(M+k+1))) fun ret μ' r' => ret = (m2 : ℤ) ∧ μ' = s.μ ∧ s.r ⊆ r')
    (hA3 : ∀ r0 : Set ℤ, s.r ⊆ r0 → IMeets lim P a2 (d+1)
      [(lc : ℤ)+(M : ℤ)*((M : ℤ)+k), (k : ℤ), (M : ℤ)+k, (st : ℤ)+((M : ℤ)+k), 1, (pw : ℤ)]
      s.μ r0 (c2*((k+1)*(M+k+1))) fun ret μ' r' => ret = (fr : ℤ) ∧ μ' = s.μ ∧ s.r ⊆ r')
    (hC : ∀ r0 : Set ℤ, s.r ⊆ r0 → IMeets lim P a3 (d+1)
      [(rg : ℤ), (nR : ℤ), (M : ℤ)+k, (st : ℤ)] s.μ r0 (c3*((nR+1)*(M+k+1)))
      fun ret μ' r' => ret = (cr : ℤ) ∧ μ' = s.μ ∧ s.r ⊆ r') :
    smOk (h2q3kftWE c2 c3 m1 m2 fr cr) lim P d B (h2q3kftWB a2 a3) s := by
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r34⟩ := hs
  obtain ⟨c13, c14, c15, c16, c17, cg, pL, pM, pk⟩ := hm
  have hL4 : 4*(M+k)+8 ≤ B := le_trans (Nat.lt_two_pow_self (n := 4*(M+k)+8)).le hB
  have hP2 : 2^(M+k)*2^(M+k) ≤ B := by
    rw [← pow_add]; exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hB
  have hQ2 : 2^M*2^M ≤ B := by
    rw [← pow_add]; exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hB
  have h8 : 8^(M+k) ≤ B := by
    have : (8:ℕ)^(M+k) ≤ 2^(4*(M+k)+8) := by
      rw [show (8:ℕ) = 2^3 by norm_num, ← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact le_trans this hB
  have hn1 : 1 ≤ 2^M*2^M := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hn2 : 1 ≤ 2^(M+k)*2^(M+k) := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hcm := h2q3kft_cell_num M k mask nb fr
  have hnbk : nb*2^k ≤ nb*2^k+fr := Nat.le_add_right _ _
  have hAB : nb*2^k+fr ≤ (nb*2^k+fr)*(2^M*2^M) := Nat.le_mul_of_pos_right _ (by omega)
  have hmk : mask ≤ mask*(2^(M+k)*2^(M+k)) := Nat.le_mul_of_pos_right _ (by omega)
  have hlc2 : (M+k)*(M+k) + 2^(M+k) + lc ≤ B := by omega
  have hM1 : M ≤ M+k := by omega
  have hM2 : M*(M+k) ≤ (M+k)*(M+k) := Nat.mul_le_mul_right _ hM1
  have hcell1 := hcm m1 m2 hmask hnb hfr hm1 hm2
  have hcell2 := hcm m2 m1 hmask hnb hfr hm2 hm1
  have hB1 : 1 ≤ B := by omega
  have hgcr : card = M → g*cr ≤ 1 := fun hc => by
    have := Nat.mul_le_mul (hg hc) hcr; simpa using this
  rcases hrt with h | h <;> by_cases hc : card = M <;> simp only [hc, ite_true, ite_false] at cg <;>
  simp [h2q3kftWB, smOk, Sm.ok, smRun, Sm.step, slEv, slRok, Function.update_apply, r0, r1, r2,
    r3, r4, r5, r6, r7, r8, r9, r34, c13, c14, c15, c16, c17, hc, cg, pL, pM, pk, Cn.b, Cn.ok,
    h2q3kftWE, h2q3kftRunEq, h2q3kftCellV, h, h2q3kft_toNat_pow, ite_apply] <;>
  and_intros <;> first | omega | assumption | exact hlg hc | (intro _; omega) |
    (have := hgcr hc; split_ifs <;> omega) | skip

theorem h2q3kftWB_cost {s : SlSt}
    {M k st out pw lc tb rg nR rt oc ρv card mask nr or nb g m1 m2 fr cr c2 c3 a2 a3 : ℕ}
    (hs : H2q3kftWIn s M k st out pw lc tb rg nR rt oc ρv) :
    smCost (h2q3kftWE c2 c3 m1 m2 fr cr) (h2q3kftWB a2 a3) s =
      201 + 2*(c2*((M+1)*(M+k+1))) + c2*((k+1)*(M+k+1)) + c3*((nR+1)*(M+k+1)) := by
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r34⟩ := hs
  simp [h2q3kftWB, smCost, Sm.cost, Expr.Safe, Expr.cost, Cn.cost, Sm.step, slEv,
    Function.update_apply, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, h2q3kftWE, Cn.b, ite_apply]
  ring

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aFillTopWordFacts` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: small facts about the scan words
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

noncomputable section

theorem h2q3kft_rare_le {n : ℕ} (u : Fin n → Fin 4) : (alignedNormalRare u).card ≤ n := by
  have := Finset.card_le_univ (alignedNormalRare u)
  simpa using this

theorem h2q3kft_orare_le {n : ℕ} (u : Fin n → Fin 3) : (alignedOppositeRare u).card ≤ n := by
  have := Finset.card_le_univ (alignedOppositeRare u)
  simpa using this

theorem h2q3kft_nbits_lt {M k : ℕ} (N : Fin (M+k) → Fin 4) : h2q3k1a2NBits N < 2^k := by
  unfold h2q3k1a2NBits
  split_ifs
  · exact h2q3k1at_bits_lt _
  · exact Nat.two_pow_pos k

/-- The good-table bit at the mask of a word with `M` private sites. -/
theorem h2q3kft_good {M k : ℕ} (N : Fin (M+k) → Fin 4) (hC : (alignedNormalPrivate N).card = M)
    (mem : ℕ → ℤ) (lc : ℕ)
    (hG : ∀ Q : WalshBandBlock M k, mem (lc+(M+k)*(M+k)+h2q3k1aMask Q.1) =
      if Q ∈ selectorPhysicalGoodCatalog M k then 1 else 0) :
    ∃ g : ℕ, mem (lc+(M+k)*(M+k)+h2q3k1aMask (alignedNormalPrivate N)) = (g : ℤ) ∧ g ≤ 1 ∧
      g = (if (∃ hc : (alignedNormalPrivate N).card = M,
        (⟨alignedNormalPrivate N, hc⟩ : WalshBandBlock M k) ∈ selectorPhysicalGoodCatalog M k)
        then 1 else 0) := by
  have h := hG ⟨alignedNormalPrivate N, hC⟩
  by_cases hQ : (⟨alignedNormalPrivate N, hC⟩ : WalshBandBlock M k) ∈
      selectorPhysicalGoodCatalog M k
  · refine ⟨1, ?_, le_rfl, ?_⟩
    · simpa [hQ] using h
    · simp [hC, hQ]
  · refine ⟨0, ?_, by omega, ?_⟩
    · simpa [hQ] using h
    · have : ¬ ∃ hc : (alignedNormalPrivate N).card = M,
          (⟨alignedNormalPrivate N, hc⟩ : WalshBandBlock M k) ∈ selectorPhysicalGoodCatalog M k := by
        rintro ⟨hc, h2⟩; exact hQ h2
      simp [this]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aFillTopWordCore` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: the part of `word` after the scan (the run)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

/-- The flag of `word`. -/
def h2q3kftFlag (M k card g cr rt nr or ρv : ℕ) : ℕ :=
  (if card = M then 1 else 0)*g*cr*h2q3kftRunEq rt (M+k) nr or ρv

/-- The address of the band read. -/
def h2q3kftAddr (M k tb pw mask nb fr m1 m2 rt F : ℕ) : ℕ :=
  if F = 1 then tb+h2q3kftCellV M k mask nb fr m1 m2 rt else pw

/-- The tail of `word`, from the scan-flag reset. -/
def h2q3kftTail (a2 a3 : ℕ) : Stmt :=
  .set 12 (k 0) ;; (.set 34 (M (v 10 +' k 1) +' (v 0 +' v 1)) ;;
  (smStmt (h2q3kftWB a2 a3) ;; .set 0 ((v 39 *' M (v 41)) *' M (v 40))))

set_option maxHeartbeats 4000000 in
theorem h2q3kft_word_core {lim : Limits} {P : Program} {d B : ℕ} (hB : (B : ℤ) ≤ lim.word)
    (hw0 : (0 : ℤ) ≤ lim.word)
    {M k st out pw lc tb rg nR rt oc ρv card mask nr or nb g m1 m2 fr cr c2 c3 a2 a3 : ℕ}
    (σ1 : State) (r1 : Set ℤ) (ρ0 : ℕ → ℕ) (hσ1 : ∀ x, x ≠ 12 → σ1.loc x = (ρ0 x : ℤ))
    (h0 : ρ0 0 = M) (h1 : ρ0 1 = k) (h2 : ρ0 2 = st) (h3 : ρ0 3 = out) (h4 : ρ0 4 = pw)
    (h5 : ρ0 5 = lc) (h6 : ρ0 6 = tb) (h7 : ρ0 7 = rg) (h8 : ρ0 8 = nR) (h9 : ρ0 9 = rt)
    (h10 : ρ0 10 = oc)
    (hsB : lim.space ≤ B) (hsp : oc+1 < lim.space) (hl : ((oc+1 : ℕ) : ℤ) ∈ r1)
    (hrunv : σ1.mem (oc+1) + ((M+k : ℕ) : ℤ) = (ρv : ℤ)) (hρb : ρv ≤ B)
    (hMk : M+k ≤ B)
    (hm : H2q3kftWMem σ1.mem M k out pw lc card mask nr or nb g) (hrt : rt = 0 ∨ rt = 1)
    (hok : smOk (h2q3kftWE c2 c3 m1 m2 fr cr) lim P d B (h2q3kftWB a2 a3)
      ⟨Function.update (Function.update ρ0 12 0) 34 ρv, σ1.mem, r1⟩)
    (hF : h2q3kftFlag M k card g cr rt nr or ρv ≤ 1)
    (hpwnr : σ1.mem (pw+nr) = ((2^nr : ℕ) : ℤ)) (hpwnr1 : pw+nr < lim.space)
    (hpwnr2 : ((pw+nr : ℕ) : ℤ) ∈ r1) (h2nr : 2^nr ≤ B)
    (haddr1 : h2q3kftAddr M k tb pw mask nb fr m1 m2 rt (h2q3kftFlag M k card g cr rt nr or ρv)
      < lim.space)
    (haddr2 : ((h2q3kftAddr M k tb pw mask nb fr m1 m2 rt (h2q3kftFlag M k card g cr rt nr or ρv)
      : ℕ) : ℤ) ∈ r1)
    (hbnd : |((h2q3kftFlag M k card g cr rt nr or ρv : ℕ) : ℤ) * (2^nr : ℤ) *
      σ1.mem (h2q3kftAddr M k tb pw mask nb fr m1 m2 rt
        (h2q3kftFlag M k card g cr rt nr or ρv))| ≤ lim.word)
    {T : ℕ} (hT : 220+2*(c2*((M+1)*(M+k+1)))+c2*((k+1)*(M+k+1))+c3*((nR+1)*(M+k+1)) ≤ T) :
    IEnds lim P d (h2q3kftTail a2 a3) σ1 r1 T
      (fun σ' r' => σ'.loc 0 = ((h2q3kftFlag M k card g cr rt nr or ρv : ℕ) : ℤ) * (2^nr : ℤ) *
        σ1.mem (h2q3kftAddr M k tb pw mask nb fr m1 m2 rt
          (h2q3kftFlag M k card g cr rt nr or ρv)) ∧ σ'.mem = σ1.mem ∧ r1 ⊆ r') := by
  have hWin : H2q3kftWIn ⟨Function.update (Function.update ρ0 12 0) 34 ρv, σ1.mem, r1⟩
      M k st out pw lc tb rg nR rt oc ρv := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Function.update_apply, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  set s3 : SlSt := ⟨Function.update (Function.update ρ0 12 0) 34 ρv, σ1.mem, r1⟩ with hs3
  have hrun := h2q3kftWB_run (s := s3) (c2 := c2) (c3 := c3) (m1 := m1) (m2 := m2) (fr := fr)
    (cr := cr) (a2 := a2) (a3 := a3) hWin hm hrt
  have hcost := h2q3kftWB_cost (s := s3) (c2 := c2) (c3 := c3) (m1 := m1) (m2 := m2) (fr := fr)
    (cr := cr) (a2 := a2) (a3 := a3) (card := card) (mask := mask) (nr := nr) (or := or)
    (nb := nb) (g := g) hWin
  obtain ⟨hr39, hr41, hr40, hrmu, hrr⟩ := hrun
  unfold h2q3kftTail
  have hρ12 : ∀ x, x ≠ 12 → (Function.update ρ0 12 0 x) = ρ0 x := fun x hx => by
    simp [Function.update_apply, hx]
  have hσ2 : (⟨Function.update σ1.loc 12 0, σ1.mem⟩ : State) =
      (⟨Function.update ρ0 12 0, σ1.mem, r1⟩ : SlSt).σ := by
    have : Function.update σ1.loc 12 0 = fun x => ((Function.update ρ0 12 0 x : ℕ) : ℤ) := by
      funext x
      by_cases hx : x = 12
      · subst hx; simp
      · simp [Function.update_apply, hx, hσ1 x hx]
    simp only [SlSt.σ]; rw [this]
  have hB1 : (B : ℤ) ≤ lim.word := hB
  have e12 : IEnds lim P d (.set 12 (Expr.const 0)) σ1 r1 2
      (fun σ' r' => σ' = (⟨Function.update ρ0 12 0, σ1.mem, r1⟩ : SlSt).σ ∧ r' = r1) :=
    IEnds.set (ESR.const (lim := lim) (σ := σ1) (r := r1) (n := 0) (by simpa using hw0)).1 trivial (by simp [Expr.cost]) ⟨by
      rw [← hσ2]; simp [Expr.val], rfl⟩
  have hs2 : ∀ x, (⟨Function.update ρ0 12 0, σ1.mem, r1⟩ : SlSt).σ.loc x =
      ((Function.update ρ0 12 0 x : ℕ) : ℤ) := fun x => rfl
  have hMkz : ((M+k : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hMk) hB1
  have hocz : ((oc : ℕ) : ℤ) = ((Function.update ρ0 12 0 10 : ℕ) : ℤ) := by simp [h10]
  have e34 : IEnds lim P d (.set 34 (Expr.load (v 10 +' Expr.const 1) +' (v 0 +' v 1)))
      (⟨Function.update ρ0 12 0, σ1.mem, r1⟩ : SlSt).σ r1 9
      (fun σ' r' => σ' = s3.σ ∧ r' = r1) := by
    have hv10 : ESR lim (⟨Function.update ρ0 12 0, σ1.mem, r1⟩ : SlSt).σ r1 (v 10) (oc : ℕ) :=
      ESR.var (by rw [hs2]; simp [h10])
    have h1B : (1 : ℤ) ≤ lim.word :=
      le_trans (by exact_mod_cast le_trans (Nat.one_le_two_pow (n := nr)) h2nr) hB1
    have hk1 : ESR lim (⟨Function.update ρ0 12 0, σ1.mem, r1⟩ : SlSt).σ r1 (Expr.const 1) ((1 : ℕ) : ℤ) :=
      ESR.const (n := 1) h1B
    have hadd := ESR.addN hv10 hk1 (by
      have : oc + 1 ≤ B := by omega
      exact le_trans (by exact_mod_cast this) hB1)
    have hld := ESR.load hadd (z := oc+1) (w := σ1.mem (oc+1)) hsp rfl hl
    have hv0 : ESR lim (⟨Function.update ρ0 12 0, σ1.mem, r1⟩ : SlSt).σ r1 (v 0) (M : ℕ) :=
      ESR.var (by rw [hs2]; simp [h0])
    have hv1 : ESR lim (⟨Function.update ρ0 12 0, σ1.mem, r1⟩ : SlSt).σ r1 (v 1) (k : ℕ) :=
      ESR.var (by rw [hs2]; simp [h1])
    have hMk' := ESR.addN hv0 hv1 hMkz
    have habs : |σ1.mem (oc+1) + ((M+k : ℕ) : ℤ)| ≤ lim.word := by
      rw [hrunv, abs_of_nonneg (Int.natCast_nonneg ρv)]
      exact le_trans (Int.ofNat_le.2 hρb) hB1
    have htot0 := ESR.add hld hMk' habs
    have htot : ESR lim (⟨Function.update ρ0 12 0, σ1.mem, r1⟩ : SlSt).σ r1
        (Expr.load (v 10 +' Expr.const 1) +' (v 0 +' v 1)) (ρv : ℤ) := by
      rw [hrunv] at htot0; exact htot0
    refine IEnds.set htot.1 htot.2.2 (by simp [Expr.cost]) ⟨?_, rfl⟩
    rw [htot.2.1]
    have : Function.update (⟨Function.update ρ0 12 0, σ1.mem, r1⟩ : SlSt).σ.loc 34 (ρv : ℤ) =
        fun x => ((Function.update (Function.update ρ0 12 0) 34 ρv x : ℕ) : ℤ) := by
      funext x
      by_cases hx : x = 34
      · subst hx; simp
      · simp [Function.update_apply, hx, SlSt.σ]
    simp only [hs3, SlSt.σ] at this ⊢; rw [this]
  refine IEnds.seq 2 e12 ?_ (by omega)
  rintro _ r' ⟨rfl, hr1⟩
  rw [hr1]
  refine IEnds.seq 9 e34 ?_ (by omega)
  rintro _ r' ⟨rfl, hr1⟩
  rw [hr1]
  have hWB := smIEnds (h2q3kftWE c2 c3 m1 m2 fr cr) hB1 (h2q3kftWB a2 a3) s3 r1 subset_rfl hok
  have hcT : 11 + smCost (h2q3kftWE c2 c3 m1 m2 fr cr) (h2q3kftWB a2 a3) s3 + 8 ≤ T := by
    rw [hcost]; linarith
  refine IEnds.seq _ hWB ?_ (by omega)
  rintro σ' r' ⟨rfl, hr'⟩
  have hsub : r1 ⊆ r' := by rw [hrr] at hr'; exact hr'
  set R := smRun (h2q3kftWE c2 c3 m1 m2 fr cr) (h2q3kftWB a2 a3) s3 with hR
  have hmem : ∀ z, R.σ.mem z = σ1.mem z := fun z => congrFun hrmu z
  have e39 : ESR lim R.σ r' (v 39) ((h2q3kftFlag M k card g cr rt nr or ρv : ℕ) : ℤ) :=
    ESR.var (by show ((R.ρ 39 : ℕ) : ℤ) = _; rw [hr39]; rfl)
  have e41 : ESR lim R.σ r' (v 41) ((pw+nr : ℕ) : ℤ) :=
    ESR.var (by show ((R.ρ 41 : ℕ) : ℤ) = _; rw [hr41])
  have e40 : ESR lim R.σ r' (v 40)
      ((h2q3kftAddr M k tb pw mask nb fr m1 m2 rt (h2q3kftFlag M k card g cr rt nr or ρv) : ℕ) : ℤ) :=
    ESR.var (by show ((R.ρ 40 : ℕ) : ℤ) = _; rw [hr40]; rfl)
  have eM41 := ESR.load e41 (z := pw+nr) (w := ((2^nr : ℕ) : ℤ)) hpwnr1 (by rw [hmem]; exact hpwnr)
    (hsub hpwnr2)
  have eM40 := ESR.load e40 (w := σ1.mem (h2q3kftAddr M k tb pw mask nb fr m1 m2 rt
      (h2q3kftFlag M k card g cr rt nr or ρv))) haddr1 (hmem _) (hsub haddr2)
  have hfl : (h2q3kftFlag M k card g cr rt nr or ρv * 2^nr : ℕ) ≤ B := by
    calc _ ≤ 1 * 2^nr := Nat.mul_le_mul_right _ hF
      _ ≤ B := by simpa using h2nr
  have e1 := ESR.mulN e39 eM41 (le_trans (by exact_mod_cast hfl) hB1)
  have e2 := ESR.mul e1 eM40 (by push_cast; exact hbnd)
  refine IEnds.set e2.1 e2.2.2 (by simp [Expr.cost]; omega) ⟨?_, ?_, hsub⟩
  · simp only [e2.2.1]; simp
  · exact funext hmem
end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aFillTopTailA` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: the memory facts of `word` after the scan
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

theorem h2q3kft_pow_get {μ : ℕ → ℤ} {pw n i : ℕ} (hpw : Seg μ pw (powList 2 n)) (hi : i < n) :
    μ (pw+i) = ((2^i : ℕ) : ℤ) := by
  have := hpw i (by simpa [powList] using hi)
  simpa [powList] using this

/-- The memory record of `H2q3kftWMem`, from the scan words, the powers and the good table. -/
theorem h2q3kft_wmem {M k out pw lc : ℕ} (μ : ℕ → ℤ) (u : WalshOperandWords (M+k))
    (hseg : Seg μ out (h2q3k1a2Scan u)) (hpw : Seg μ pw (powList 2 (M+k+1)))
    (hG : ∀ Q : WalshBandBlock M k, μ (lc+(M+k)*(M+k)+h2q3k1aMask Q.1) =
      if Q ∈ selectorPhysicalGoodCatalog M k then 1 else 0) :
    ∃ g : ℕ, g ≤ 1 ∧
      H2q3kftWMem μ M k out pw lc (alignedNormalPrivate u.1).card
        (h2q3k1aMask (alignedNormalPrivate u.1)) (alignedNormalRare u.1).card
        (alignedOppositeRare u.2).card (h2q3k1a2NBits u.1) g ∧
      ((alignedNormalPrivate u.1).card = M →
        g = if (∃ hc : (alignedNormalPrivate u.1).card = M,
          (⟨alignedNormalPrivate u.1, hc⟩ : WalshBandBlock M k) ∈
            selectorPhysicalGoodCatalog M k) then 1 else 0) := by
  have s0 := hseg 0 (by simp [h2q3k1a2Scan])
  have s1 := hseg 1 (by simp [h2q3k1a2Scan])
  have s2 := hseg 2 (by simp [h2q3k1a2Scan])
  have s3 := hseg 3 (by simp [h2q3k1a2Scan])
  have s4 := hseg 4 (by simp [h2q3k1a2Scan])
  simp only [h2q3k1a2Scan, add_zero] at s0 s1 s2 s3 s4
  simp at s0 s1 s2 s3 s4
  have pL := h2q3kft_pow_get hpw (i := M+k) (by omega)
  have pM := h2q3kft_pow_get hpw (i := M) (by omega)
  have pk := h2q3kft_pow_get hpw (i := k) (by omega)
  have p0 := h2q3kft_pow_get hpw (i := 0) (by omega)
  by_cases hC : (alignedNormalPrivate u.1).card = M
  · obtain ⟨g, hg, hg1, hg2⟩ := h2q3kft_good u.1 hC μ lc hG
    refine ⟨g, hg1, ⟨?_, ?_, ?_, ?_, ?_, ?_, pL, pM, pk⟩, fun _ => hg2⟩
    · exact s0
    · exact s1
    · exact s2
    · exact s3
    · exact s4
    · simpa [hC] using hg
  · refine ⟨1, le_rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, pL, pM, pk⟩, fun h => absurd h hC⟩
    · exact s0
    · exact s1
    · exact s2
    · exact s3
    · exact s4
    · simpa [hC] using p0

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aFillTopTailB` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: the helper calls of `word` after the scan
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

theorem h2q3kft_dense_nat {r : Set ℤ} {a b m : ℕ} {N : ℤ} (h : oracleLightDenseSpan r (a : ℤ) N)
    (hab : a ≤ b) (hbm : ((b+m : ℕ) : ℤ) ≤ a+N) : oracleLightDenseSpan r (b : ℤ) (m : ℤ) := by
  intro i hi0 hi
  push_cast at hbm
  have := h ((b : ℤ)-a+i) (by omega) (by omega)
  have e : (a : ℤ)+((b : ℤ)-a+i) = b+i := by ring
  rwa [e] at this

theorem h2q3kft_dense_mono {r r0 : Set ℤ} {a n : ℤ} (h : oracleLightDenseSpan r a n)
    (hr : r ⊆ r0) : oracleLightDenseSpan r0 a n := fun i h1 h2 => hr (h i h1 h2)

theorem h2q3kft_word_lt {M k dd : ℕ} {W : ℤ} (hdd : dd ≤ M+k)
    (hW : ((2^(4*(M+k)+8) : ℕ) : ℤ) ≤ W) : ((2^(dd+1)*(M+k+1) : ℕ) : ℤ) ≤ W := by
  refine le_trans ?_ hW
  have h1 : M+k+1 < 2^(M+k+1) := Nat.lt_two_pow_self
  have h2 : 2^(dd+1)*(M+k+1) ≤ 2^(dd+1)*2^(M+k+1) := Nat.mul_le_mul_left _ h1.le
  have h3 : 2^(dd+1)*2^(M+k+1) ≤ 2^(4*(M+k)+8) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  exact_mod_cast le_trans h2 h3

/-- One `addr` call, in the form the part after the scan expects. -/
theorem h2q3kft_addr_one {lim : Limits} {P : Program} {d c2 : ℕ} {A : H2Q3K1a2Addr}
    (hAddr : H2Q3K1a2AddrSpec c2 A P) (M k dd l mat st pw : ℕ)
    (Mx : Matrix (Fin dd) (Fin (M+k)) (ZMod 2)) (w : Fin (M+k) → Fin l) (letter : Fin l)
    (μ : ℕ → ℤ) (r : Set ℤ) (hS : Std lim) (hd : d+5 ≤ lim.depth) (hdd : dd ≤ M+k)
    (hW : ((2^(4*(M+k)+8) : ℕ) : ℤ) ≤ lim.word)
    (hmat : ∀ (i : Fin dd) (j : Fin (M+k)), μ (mat+i.val*(M+k)+j.val) = ((Mx i j).val : ℤ))
    (hdm : oracleLightDenseSpan r mat (dd*(M+k)))
    (hw : ∀ j : Fin (M+k), μ (st+j.val) = ((w j).val : ℤ)) (hds : oracleLightDenseSpan r st (M+k))
    (hpw : Seg μ pw (powList 2 (dd+1))) (hdp : oracleLightDenseSpan r pw (dd+1))
    (s1 : mat+dd*(M+k) ≤ lim.space) (s2 : st+(M+k) ≤ lim.space) (s3 : pw+(dd+1) ≤ lim.space) :
    ∀ r0 : Set ℤ, r ⊆ r0 → IMeets lim P A.a2 (d+1)
      [(mat : ℤ),(dd : ℤ),((M+k : ℕ) : ℤ),(st : ℤ),((letter.val : ℕ) : ℤ),(pw : ℤ)] μ r0
      (c2*((dd+1)*(M+k+1)))
      (fun ret μ' r' => ret = (h2q3k1aBits (walshRawAddress Mx w letter) : ℤ) ∧ μ' = μ ∧
        r ⊆ r') := by
  intro r0 hr
  have := hAddr lim (d+1) M k dd l mat st pw Mx w letter μ r0 hS (by omega)
    (h2q3kft_word_lt hdd hW) hmat (h2q3kft_dense_mono hdm hr) hw (h2q3kft_dense_mono hds hr)
    hpw (h2q3kft_dense_mono hdp hr) s1 s2 s3
  refine this.mono le_rfl ?_
  rintro ret μ' r' ⟨h1, h2, h3⟩
  exact ⟨h1, h2, h3 ▸ hr⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aFillTopTailC` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: the part of `word` after the scan (the post-scan context)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

theorem h2q3kft_pow_seg {μ : ℕ → ℤ} {pw n m : ℕ} (hpw : Seg μ pw (powList 2 n)) (hm : m ≤ n) :
    Seg μ pw (powList 2 m) := by
  intro i hi
  have := hpw i (by simp [powList] at hi ⊢; omega)
  simpa [powList] using this

/-- The context of `word` after the scan: the memory `μ` and live set `r` after `scan`. -/
structure H2q3kftPost (lim : Limits) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (z : Fin (h2QReqs x hp)) (right : Bool) (μ : ℕ → ℤ) (r : Set ℤ)
    (oc lc tb st out pw rg nR : ℕ) (u : WalshOperandWords (mid x hp+outer x hp)) : Prop where
  pw_seg : Seg μ pw (powList 2 (mid x hp+outer x hp+1))
  pw_den : oracleLightDenseSpan r pw (mid x hp+outer x hp+1)
  reg : plan.regions = Finset.range nR
  rows : H2Q3K1a2RowsAt μ r (mid x hp+outer x hp) nR rg plan.sites
    (if right then plan.capR else plan.capL) (if right then plan.capL else plan.capR)
  loc : H2Q3K1aLocAt μ r (mid x hp) (outer x hp) lc
  band : H2Q3K1aBandAt μ r (h2q3k1aBand hn source plan b hb z right) tb
  run : μ (oc+1) = h2q3k1aRun z
  run_l : ((oc+1 : ℕ) : ℤ) ∈ r
  run_sp : oc+1 < lim.space
  word : H2Q3K1a2WordAt μ r (mid x hp+outer x hp) st u
  scan : Seg μ out (h2q3k1a2Scan u)
  scan_den : oracleLightDenseSpan r out 5
  s_lc : lc+((mid x hp+outer x hp)*(mid x hp+outer x hp)+2^(mid x hp+outer x hp)) ≤ lim.space
  s_tb : tb+8^(mid x hp+outer x hp) ≤ lim.space
  s_pw : pw+(mid x hp+outer x hp+1) ≤ lim.space
  s_rg : rg+nR*(mid x hp+outer x hp+2) ≤ lim.space
  s_st : st+2*(mid x hp+outer x hp) ≤ lim.space
  s_out : out+5 ≤ lim.space

/-- The three `addr` calls and the `crop` call of `word`, with their values. -/
theorem h2q3kft_calls {lim : Limits} {P : Program} {d c2 c3 : ℕ} {A : H2Q3K1a2Addr}
    (hAddr : H2Q3K1a2AddrSpec c2 A P) (hCrop : H2Q3K1a2CropSpec c3 A P)
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (z : Fin (h2QReqs x hp)) (right : Bool) (μ : ℕ → ℤ) (r : Set ℤ)
    {oc lc tb st out pw rg nR : ℕ} {u : WalshOperandWords (mid x hp+outer x hp)}
    (hS : Std lim) (hd : d+5 ≤ lim.depth)
    (hW : ((2^(4*(mid x hp+outer x hp)+8) : ℕ) : ℤ) ≤ lim.word)
    (hP : H2q3kftPost lim hn source plan b hb z right μ r oc lc tb st out pw rg nR u) :
    (∀ r0 : Set ℤ, r ⊆ r0 → IMeets lim P A.a2 (d+1)
      [(lc : ℤ), (mid x hp : ℤ), (mid x hp : ℤ)+outer x hp, (st : ℤ), 3, (pw : ℤ)] μ r0
      (c2*((mid x hp+1)*(mid x hp+outer x hp+1)))
      fun ret μ' r' => ret = (h2q3k1aBits (walshRawAddress
          (deterministicBinaryLocatorMatrices (mid x hp) (outer x hp) Finset.univ).1 u.1
          (3 : Fin 4)) : ℤ) ∧ μ' = μ ∧ r ⊆ r') ∧
    (∀ r0 : Set ℤ, r ⊆ r0 → IMeets lim P A.a2 (d+1)
      [(lc : ℤ), (mid x hp : ℤ), (mid x hp : ℤ)+outer x hp, (st : ℤ)+((mid x hp : ℤ)+outer x hp),
        2, (pw : ℤ)] μ r0 (c2*((mid x hp+1)*(mid x hp+outer x hp+1)))
      fun ret μ' r' => ret = (h2q3k1aBits (walshRawAddress
          (deterministicBinaryLocatorMatrices (mid x hp) (outer x hp) Finset.univ).1 u.2
          (2 : Fin 3)) : ℤ) ∧ μ' = μ ∧ r ⊆ r') ∧
    (∀ r0 : Set ℤ, r ⊆ r0 → IMeets lim P A.a2 (d+1)
      [(lc : ℤ)+(mid x hp : ℤ)*((mid x hp : ℤ)+outer x hp), (outer x hp : ℤ),
        (mid x hp : ℤ)+outer x hp, (st : ℤ)+((mid x hp : ℤ)+outer x hp), 1, (pw : ℤ)]
      μ r0 (c2*((outer x hp+1)*(mid x hp+outer x hp+1)))
      fun ret μ' r' => ret = (h2q3k1aBits (walshRawAddress
          (deterministicBinaryLocatorMatrices (mid x hp) (outer x hp) Finset.univ).2 u.2
          (1 : Fin 3)) : ℤ) ∧ μ' = μ ∧ r ⊆ r') ∧
    (∀ r0 : Set ℤ, r ⊆ r0 → IMeets lim P A.a3 (d+1)
      [(rg : ℤ), (nR : ℤ), (mid x hp : ℤ)+outer x hp, (st : ℤ)] μ r0
      (c3*((nR+1)*(mid x hp+outer x hp+1)))
      fun ret μ' r' => ret = ((if h2q3k1a2CropOk nR plan.sites
          (if right then plan.capR else plan.capL) (if right then plan.capL else plan.capR) u
          then 1 else 0 : ℕ) : ℤ) ∧ μ' = μ ∧ r ⊆ r') := by
  obtain ⟨hpw, hdp, hreg, hrows, ⟨hΓ, hΞ, hG, hdl⟩, -, -, -, -, ⟨hwd, hdw⟩, -, -, s_lc, -, s_pw, s_rg,
    s_st, -⟩ := hP
  have hMk : mid x hp ≤ mid x hp+outer x hp := Nat.le_add_right _ _
  have hkM : outer x hp ≤ mid x hp+outer x hp := Nat.le_add_left _ _
  have hMM : mid x hp*(mid x hp+outer x hp) ≤ (mid x hp+outer x hp)*(mid x hp+outer x hp) :=
    Nat.mul_le_mul_right _ hMk
  have hMM2 : mid x hp*(mid x hp+outer x hp)+outer x hp*(mid x hp+outer x hp) =
      (mid x hp+outer x hp)*(mid x hp+outer x hp) := by ring
  have hh1 : lc+mid x hp*(mid x hp+outer x hp) ≤
      lc+((mid x hp+outer x hp)*(mid x hp+outer x hp)+2^(mid x hp+outer x hp)) :=
    Nat.add_le_add_left (le_trans hMM (Nat.le_add_right _ _)) lc
  have hh2 : lc+mid x hp*(mid x hp+outer x hp)+outer x hp*(mid x hp+outer x hp) ≤
      lc+((mid x hp+outer x hp)*(mid x hp+outer x hp)+2^(mid x hp+outer x hp)) := by
    rw [Nat.add_assoc, hMM2]; exact Nat.add_le_add_left (Nat.le_add_right _ _) lc
  have e1 : lc+mid x hp*(mid x hp+outer x hp) ≤ lim.space := le_trans hh1 s_lc
  have e2 : lc+mid x hp*(mid x hp+outer x hp)+outer x hp*(mid x hp+outer x hp) ≤ lim.space :=
    le_trans hh2 s_lc
  have hdst : oracleLightDenseSpan r (st : ℤ) ((mid x hp : ℤ)+outer x hp) := by
    have := h2q3kft_dense_nat hdw (b := st) (m := mid x hp+outer x hp) le_rfl (by push_cast; omega)
    push_cast at this; exact this
  have hdst2 : oracleLightDenseSpan r ((st+(mid x hp+outer x hp) : ℕ) : ℤ)
      ((mid x hp : ℤ)+outer x hp) := by
    have := h2q3kft_dense_nat hdw (b := st+(mid x hp+outer x hp)) (m := mid x hp+outer x hp)
      (by omega) (by push_cast; omega)
    push_cast at this ⊢; exact this
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := h2q3kft_addr_one hAddr (mid x hp) (outer x hp) (mid x hp) 4 lc st pw _ u.1 3 μ r hS hd
      hMk hW hΓ
      (by
        have := h2q3kft_dense_nat hdl (b := lc) (m := mid x hp*(mid x hp+outer x hp)) le_rfl
          (by exact_mod_cast hh1)
        push_cast at this ⊢; exact this)
      (fun j => (hwd j).1) hdst (h2q3kft_pow_seg hpw (by omega))
      (by
        have := h2q3kft_dense_nat hdp (b := pw) (m := mid x hp+1) le_rfl (by push_cast; omega)
        push_cast at this ⊢; exact this)
      e1 (by omega) (by omega)
    intro r0 hr
    have h := this r0 hr
    simpa using h
  · have := h2q3kft_addr_one hAddr (mid x hp) (outer x hp) (mid x hp) 3 lc (st+(mid x hp+outer x hp)) pw
      _ u.2 2 μ r hS hd hMk hW hΓ
      (by
        have := h2q3kft_dense_nat hdl (b := lc) (m := mid x hp*(mid x hp+outer x hp)) le_rfl
          (by exact_mod_cast hh1)
        push_cast at this ⊢; exact this)
      (fun j => (hwd j).2) hdst2 (h2q3kft_pow_seg hpw (by omega))
      (by
        have := h2q3kft_dense_nat hdp (b := pw) (m := mid x hp+1) le_rfl (by push_cast; omega)
        push_cast at this ⊢; exact this)
      e1 (by omega) (by omega)
    intro r0 hr
    have h := this r0 hr
    simpa using h
  · have := h2q3kft_addr_one hAddr (mid x hp) (outer x hp) (outer x hp) 3
      (lc+mid x hp*(mid x hp+outer x hp)) (st+(mid x hp+outer x hp)) pw
      _ u.2 1 μ r hS hd hkM hW
      (fun i j => by
        have := hΞ i j
        rw [show lc+mid x hp*(mid x hp+outer x hp)+i.val*(mid x hp+outer x hp)+j.val =
          lc+(mid x hp+i.val)*(mid x hp+outer x hp)+j.val by ring]
        exact this)
      (by
        have := h2q3kft_dense_nat hdl (b := lc+mid x hp*(mid x hp+outer x hp))
          (m := outer x hp*(mid x hp+outer x hp)) (by omega) (by exact_mod_cast hh2)
        push_cast at this ⊢; exact this)
      (fun j => (hwd j).2) hdst2 (h2q3kft_pow_seg hpw (by omega))
      (by
        have := h2q3kft_dense_nat hdp (b := pw) (m := outer x hp+1) le_rfl (by push_cast; omega)
        push_cast at this ⊢; exact this)
      e2 (by omega) (by omega)
    intro r0 hr
    have h := this r0 hr
    simpa using h
  · intro r0 hr
    have := hCrop lim (d+1) (mid x hp+outer x hp) nR rg st plan.sites
      (if right then plan.capR else plan.capL) (if right then plan.capL else plan.capR) u μ r0 hS
      (by omega) (by
        refine le_trans ?_ hW
        have : mid x hp+outer x hp+2 ≤ 2^(4*(mid x hp+outer x hp)+8) := by
          have := Nat.lt_two_pow_self (n := 4*(mid x hp+outer x hp)+8); omega
        exact_mod_cast this)
      ⟨hrows.1, h2q3kft_dense_mono hrows.2 hr⟩ ⟨hwd, h2q3kft_dense_mono hdw hr⟩ s_rg s_st
    refine (IMeets.mono (R := _) this le_rfl ?_ : IMeets lim P A.a3 (d+1) _ μ r0 _ _)
    rintro ret μ' r' ⟨h1, h2, h3⟩
    refine ⟨by simpa using h1, h2, h3 ▸ hr⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aFillTopTailD` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: the part of `word` after the scan (the run)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

/-- The registers of `word` at entry. -/
def h2q3kftRegs (M k st out pw lc tb rg nR rt oc : ℕ) : List ℕ :=
  [M, k, st, out, pw, lc, tb, rg, nR, rt, oc]

theorem h2q3kft_frame_regs (M k st out pw lc tb rg nR rt oc : ℕ) (ret : ℤ) (x : ℕ) (hx : x ≠ 12) :
    frame (setLocal ((h2q3kftRegs M k st out pw lc tb rg nR rt oc).map (fun n : ℕ => (n : ℤ))) 12 ret) x
      = (((h2q3kftRegs M k st out pw lc tb rg nR rt oc).getD x 0 : ℕ) : ℤ) := by
  rw [← update_frame_setLocal, Function.update_of_ne hx]
  simp only [frame, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases h : (h2q3kftRegs M k st out pw lc tb rg nR rt oc)[x]? <;> simp

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aFillTopTailE` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: the side conditions of the part after the scan
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

theorem h2q3kft_runeq {M k : ℕ} (right : Bool) (u : WalshOperandWords (M+k)) (ρv : ℕ) :
    h2q3kftRunEq (if right then 1 else 0) (M+k) (alignedNormalRare u.1).card
      (alignedOppositeRare u.2).card ρv =
      if walshGlobalRun right u.1 u.2 = (ρv : ℤ)-((M+k : ℕ) : ℤ) then 1 else 0 := by
  cases right <;> simp [h2q3kftRunEq, walshGlobalRun] <;> split_ifs <;> omega

theorem h2q3kft_flag_le {M k card g cr rt nr or ρv : ℕ} (hg : card = M → g ≤ 1) (hcr : cr ≤ 1) :
    h2q3kftFlag M k card g cr rt nr or ρv ≤ 1 := by
  unfold h2q3kftFlag h2q3kftRunEq
  by_cases hc : card = M
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hg hc) with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hcr with rfl | rfl <;> simp [hc] <;> split_ifs <;> simp
  · simp [hc]

theorem h2q3kft_flag_one {M k card g cr rt nr or ρv : ℕ} (hg : card = M → g ≤ 1) (hcr : cr ≤ 1)
    (h : h2q3kftFlag M k card g cr rt nr or ρv = 1) :
    card = M ∧ g = 1 ∧ cr = 1 ∧ h2q3kftRunEq rt (M+k) nr or ρv = 1 := by
  unfold h2q3kftFlag at h
  by_cases hc : card = M
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hg hc) with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hcr with rfl | rfl <;>
    simp [hc] at h ⊢ <;> assumption
  · simp [hc] at h

/-- The band cell of the part after the scan is the cell of the band table. -/
theorem h2q3kft_cellV_eq (M k mask nb fr m1 m2 : ℕ) (right : Bool) :
    h2q3kftCellV M k mask nb fr m1 m2 (if right then 1 else 0) =
      mask*(2^(M+k))^2 + (nb*2^k+fr)*(2^M)^2 + (if right then m2 else m1)*2^M +
        (if right then m1 else m2) := by
  cases right <;> simp [h2q3kftCellV, pow_two]

theorem h2q3kft_cast_le (a : ℕ) {w : ℤ} (hw : 0 ≤ w) (h : (a : ℤ) ≤ w) : a ≤ w.toNat :=
  (Int.le_toNat hw).2 h

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aFillTopTailF` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: the part of `word` after the scan (the run)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

set_option maxHeartbeats 4000000 in
theorem h2q3kft_tail {lim : Limits} {P : Program} {d c2 c3 : ℕ} {A : H2Q3K1a2Addr}
    (hAddr : H2Q3K1a2AddrSpec c2 A P) (hCrop : H2Q3K1a2CropSpec c3 A P)
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (z : Fin (h2QReqs x hp)) (right : Bool) (μ : ℕ → ℤ) (r : Set ℤ)
    {oc lc tb st out pw rg nR : ℕ} {u : WalshOperandWords (mid x hp+outer x hp)} (ret : ℤ)
    (hS : Std lim) (hd : d+5 ≤ lim.depth)
    (hW : ((2^(4*(mid x hp+outer x hp)+8) : ℕ) : ℤ) ≤ lim.word)
    (hP : H2q3kftPost lim hn source plan b hb z right μ r oc lc tb st out pw rg nR u)
    {T : ℕ} (hT : 220+2*(c2*((mid x hp+1)*(mid x hp+outer x hp+1)))+
      c2*((outer x hp+1)*(mid x hp+outer x hp+1))+c3*((nR+1)*(mid x hp+outer x hp+1)) ≤ T) :
    IEnds lim P d (h2q3kftTail A.a2 A.a3)
      ⟨frame (setLocal ((h2q3kftRegs (mid x hp) (outer x hp) st out pw lc tb rg nR
        (if right then 1 else 0) oc).map (fun n : ℕ => (n : ℤ))) 12 ret), μ⟩ r T
      (fun σ' r' => σ'.loc 0 = h2Q3KOp hn source plan b hb z right u ∧ σ'.mem = μ ∧ r ⊆ r') := by
  obtain ⟨ca1, ca2, ca3, cc⟩ := h2q3kft_calls hAddr hCrop hn source plan b hb z right μ r hS hd hW hP
  obtain ⟨g, hg1, hmem, hgdef⟩ := h2q3kft_wmem μ u hP.scan hP.pw_seg hP.loc.2.2.1
  obtain ⟨m1, hm1⟩ : ∃ m1, m1 = h2q3k1aBits (walshRawAddress
    (deterministicBinaryLocatorMatrices (mid x hp) (outer x hp) Finset.univ).1 u.1 (3 : Fin 4)) :=
    ⟨_, rfl⟩
  obtain ⟨m2, hm2⟩ : ∃ m2, m2 = h2q3k1aBits (walshRawAddress
    (deterministicBinaryLocatorMatrices (mid x hp) (outer x hp) Finset.univ).1 u.2 (2 : Fin 3)) :=
    ⟨_, rfl⟩
  obtain ⟨fr, hfr⟩ : ∃ fr, fr = h2q3k1aBits (walshRawAddress
    (deterministicBinaryLocatorMatrices (mid x hp) (outer x hp) Finset.univ).2 u.2 (1 : Fin 3)) :=
    ⟨_, rfl⟩
  obtain ⟨cr, hcr⟩ : ∃ cr, cr = (if h2q3k1a2CropOk nR plan.sites
      (if right then plan.capR else plan.capL) (if right then plan.capL else plan.capR) u
      then 1 else 0 : ℕ) := ⟨_, rfl⟩
  rw [← hm1] at ca1
  rw [← hm2] at ca2
  rw [← hfr] at ca3
  rw [← hcr] at cc
  have hm1l : m1 < 2^(mid x hp) := by rw [hm1]; exact h2q3k1at_bits_lt _
  have hm2l : m2 < 2^(mid x hp) := by rw [hm2]; exact h2q3k1at_bits_lt _
  have hfrl : fr < 2^(outer x hp) := by rw [hfr]; exact h2q3k1at_bits_lt _
  have hcr1 : cr ≤ 1 := by rw [hcr]; split_ifs <;> simp
  have hw0 : (0:ℤ) ≤ lim.word := le_trans (by positivity) hW
  have hB : ((lim.word.toNat : ℕ) : ℤ) ≤ lim.word := (Int.toNat_of_nonneg hw0).le
  have hWB : 2^(4*(mid x hp+outer x hp)+8) ≤ lim.word.toNat := h2q3kft_cast_le _ hw0 hW
  have hsB : lim.space ≤ lim.word.toNat := h2q3kft_cast_le _ hw0 hS.space_le
  have hlt8 := Nat.lt_two_pow_self (n := 4*(mid x hp+outer x hp)+8)
  obtain ⟨ρv, hρv⟩ : ∃ ρv, ρv = (finProdFinEquiv.symm z).2.val := ⟨_, rfl⟩
  have hρlt : ρv < 2*(mid x hp+outer x hp)+1 := by rw [hρv]; exact Fin.isLt _
  have hrunv : μ (oc+1) + (((mid x hp+outer x hp : ℕ)) : ℤ) = (ρv : ℤ) := by
    rw [hP.run, hρv]; unfold h2q3k1aRun; ring
  have hrt : (if right then 1 else 0 : ℕ) = 0 ∨ (if right then 1 else 0 : ℕ) = 1 := by
    cases right <;> simp
  obtain ⟨hcard, hmask', hnr, hor, hnb⟩ : True ∧ h2q3k1aMask (alignedNormalPrivate u.1) <
      2^(mid x hp+outer x hp) ∧ (alignedNormalRare u.1).card ≤ mid x hp+outer x hp ∧
      (alignedOppositeRare u.2).card ≤ mid x hp+outer x hp ∧
      h2q3k1a2NBits u.1 < 2^(outer x hp) :=
    ⟨trivial, h2q3k1ab_mask_lt _, h2q3kft_rare_le _, h2q3kft_orare_le _, h2q3kft_nbits_lt _⟩
  have hgc : (alignedNormalPrivate u.1).card = mid x hp → g ≤ 1 := fun _ => hg1
  have hF := h2q3kft_flag_le (M := mid x hp) (k := outer x hp)
    (card := (alignedNormalPrivate u.1).card) (g := g) (cr := cr)
    (rt := if right then 1 else 0) (nr := (alignedNormalRare u.1).card)
    (or := (alignedOppositeRare u.2).card) (ρv := ρv) hgc hcr1
  obtain ⟨ρ0, hρ0⟩ : ∃ ρ0 : ℕ → ℕ, ρ0 = fun i =>
      (h2q3kftRegs (mid x hp) (outer x hp) st out pw lc tb rg nR (if right then 1 else 0) oc).getD i 0 :=
    ⟨_, rfl⟩
  have hσ1 : ∀ y, y ≠ 12 → (frame (setLocal ((h2q3kftRegs (mid x hp) (outer x hp) st out pw lc tb rg nR
        (if right then 1 else 0) oc).map (fun n : ℕ => (n : ℤ))) 12 ret) y : ℤ) = (ρ0 y : ℤ) := by
    intro y hy; rw [hρ0]; exact h2q3kft_frame_regs _ _ _ _ _ _ _ _ _ _ _ ret y hy
  have h0 : ρ0 0 = mid x hp := by rw [hρ0]; rfl
  have h1 : ρ0 1 = outer x hp := by rw [hρ0]; rfl
  have h2 : ρ0 2 = st := by rw [hρ0]; rfl
  have h3 : ρ0 3 = out := by rw [hρ0]; rfl
  have h4 : ρ0 4 = pw := by rw [hρ0]; rfl
  have h5 : ρ0 5 = lc := by rw [hρ0]; rfl
  have h6 : ρ0 6 = tb := by rw [hρ0]; rfl
  have h7 : ρ0 7 = rg := by rw [hρ0]; rfl
  have h8 : ρ0 8 = nR := by rw [hρ0]; rfl
  have h9 : ρ0 9 = (if right then 1 else 0) := by rw [hρ0]; rfl
  have h10 : ρ0 10 = oc := by rw [hρ0]; rfl
  have hWin : H2q3kftWIn ⟨Function.update (Function.update ρ0 12 0) 34 ρv, μ, r⟩
      (mid x hp) (outer x hp) st out pw lc tb rg nR (if right then 1 else 0) oc ρv := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Function.update_apply, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  have hden : ∀ i : ℕ, i < 5 → ((out : ℤ)+i) ∈ r := fun i hi =>
    hP.scan_den i (Int.natCast_nonneg _) (by exact_mod_cast hi)
  have hok := h2q3kftWB_ok (lim := lim) (P := P) (d := d) (B := lim.word.toNat)
    (s := ⟨Function.update (Function.update ρ0 12 0) 34 ρv, μ, r⟩)
    (c2 := c2) (c3 := c3) (a2 := A.a2) (a3 := A.a3) (m1 := m1) (m2 := m2) (fr := fr) (cr := cr)
    hWin hmem hrt (by omega) hWB hsB hP.s_lc hP.s_tb hP.s_pw hP.s_out hP.s_st (by omega)
    hmask' hnb hfrl hm1l hm2l hcr1 hgc hnr hor
    (by simpa using hden 0 (by norm_num)) (by simpa using hden 1 (by norm_num))
    (by simpa using hden 2 (by norm_num)) (by simpa using hden 3 (by norm_num))
    (by simpa using hden 4 (by norm_num))
    (fun hc => by
      have := hP.loc.2.2.2 (((mid x hp+outer x hp)*(mid x hp+outer x hp)+
        h2q3k1aMask (alignedNormalPrivate u.1) : ℕ) : ℤ) (Int.natCast_nonneg _) (by
          push_cast
          have : ((h2q3k1aMask (alignedNormalPrivate u.1) : ℕ) : ℤ) < 2^(mid x hp+outer x hp) := by
            exact_mod_cast hmask'
          linarith)
      convert this using 1; push_cast; ring)
    (by simpa using hP.pw_den 0 (by norm_num) (by omega))
    (by simpa using hP.pw_den ((mid x hp+outer x hp : ℕ) : ℤ) (by omega) (by push_cast; omega))
    (by simpa using hP.pw_den (mid x hp : ℤ) (by omega) (by push_cast; omega))
    (by simpa using hP.pw_den (outer x hp : ℤ) (by omega) (by push_cast; omega))
    ca1 ca2 ca3 cc
  have hnrB : (alignedNormalRare u.1).card ≤ lim.word.toNat := by
    have : (alignedNormalRare u.1).card ≤ mid x hp+outer x hp := hnr
    omega
  have hrunE : h2q3kftRunEq (if right then 1 else 0) (mid x hp+outer x hp)
      (alignedNormalRare u.1).card (alignedOppositeRare u.2).card ρv =
      if walshGlobalRun right u.1 u.2 = h2q3k1aRun z then 1 else 0 := by
    rw [h2q3kft_runeq right u ρv]
    unfold h2q3k1aRun; rw [← hρv]
  have hcell : h2q3kftFlag (mid x hp) (outer x hp) (alignedNormalPrivate u.1).card g cr
        (if right then 1 else 0) (alignedNormalRare u.1).card (alignedOppositeRare u.2).card ρv = 1 →
      μ (h2q3kftAddr (mid x hp) (outer x hp) tb pw (h2q3k1aMask (alignedNormalPrivate u.1))
        (h2q3k1a2NBits u.1) fr m1 m2 (if right then 1 else 0)
        (h2q3kftFlag (mid x hp) (outer x hp) (alignedNormalPrivate u.1).card g cr
          (if right then 1 else 0) (alignedNormalRare u.1).card (alignedOppositeRare u.2).card ρv)) =
      μ (tb + (h2q3k1aMask (alignedNormalPrivate u.1)*(2^(mid x hp+outer x hp))^2 +
        (h2q3k1a2NBits u.1*2^(outer x hp) + fr)*(2^(mid x hp))^2 +
        (if right then m2 else m1)*2^(mid x hp) + (if right then m1 else m2))) := by
    intro hf
    unfold h2q3kftAddr; rw [if_pos hf, h2q3kft_cellV_eq]
  have hval := h2q3kft_val hn source plan b hb z right nR hP.reg u g cr _
    (μ (h2q3kftAddr (mid x hp) (outer x hp) tb pw (h2q3k1aMask (alignedNormalPrivate u.1))
        (h2q3k1a2NBits u.1) fr m1 m2 (if right then 1 else 0)
        (h2q3kftFlag (mid x hp) (outer x hp) (alignedNormalPrivate u.1).card g cr
          (if right then 1 else 0) (alignedNormalRare u.1).card (alignedOppositeRare u.2).card ρv)))
    (fun c => μ (tb+c)) hgdef hcr hrunE
    (fun Q n f h => hP.band.1 Q n f h)
    (by
      intro hf
      have := hcell hf
      subst hm1 hm2 hfr
      exact this)
  have hcl : ∀ rt, (rt = 0 ∨ rt = 1) → h2q3kftCellV (mid x hp) (outer x hp)
      (h2q3k1aMask (alignedNormalPrivate u.1)) (h2q3k1a2NBits u.1) fr m1 m2 rt <
        8^(mid x hp+outer x hp) := by
    intro rt h
    rcases h with rfl | rfl
    · simpa [h2q3kftCellV] using h2q3kft_cell_num (mid x hp) (outer x hp) _ _ fr m1 m2 hmask' hnb hfrl hm1l hm2l
    · simpa [h2q3kftCellV] using h2q3kft_cell_num (mid x hp) (outer x hp) _ _ fr m2 m1 hmask' hnb hfrl hm2l hm1l
  have haddr : h2q3kftAddr (mid x hp) (outer x hp) tb pw (h2q3k1aMask (alignedNormalPrivate u.1))
      (h2q3k1a2NBits u.1) fr m1 m2 (if right then 1 else 0)
      (h2q3kftFlag (mid x hp) (outer x hp) (alignedNormalPrivate u.1).card g cr
        (if right then 1 else 0) (alignedNormalRare u.1).card (alignedOppositeRare u.2).card ρv)
      < lim.space ∧ ((h2q3kftAddr (mid x hp) (outer x hp) tb pw
        (h2q3k1aMask (alignedNormalPrivate u.1)) (h2q3k1a2NBits u.1) fr m1 m2
        (if right then 1 else 0) (h2q3kftFlag (mid x hp) (outer x hp)
          (alignedNormalPrivate u.1).card g cr (if right then 1 else 0)
          (alignedNormalRare u.1).card (alignedOppositeRare u.2).card ρv) : ℕ) : ℤ) ∈ r := by
    by_cases hf : h2q3kftFlag (mid x hp) (outer x hp) (alignedNormalPrivate u.1).card g cr
        (if right then 1 else 0) (alignedNormalRare u.1).card (alignedOppositeRare u.2).card ρv = 1
    · unfold h2q3kftAddr; rw [ite_cond_eq_true _ _ (by simp [hf])]
      have := hcl _ hrt
      refine ⟨by have := hP.s_tb; omega, ?_⟩
      have h8 := hP.band.2 ((h2q3kftCellV (mid x hp) (outer x hp)
        (h2q3k1aMask (alignedNormalPrivate u.1)) (h2q3k1a2NBits u.1) fr m1 m2
        (if right then 1 else 0) : ℕ) : ℤ) (Int.natCast_nonneg _) (by exact_mod_cast this)
      push_cast at h8 ⊢; exact h8
    · unfold h2q3kftAddr; rw [ite_cond_eq_false _ _ (by simp [hf])]
      refine ⟨by have := hP.s_pw; omega, ?_⟩
      simpa using hP.pw_den 0 (by norm_num) (by omega)
  have hval' : ((h2q3kftFlag (mid x hp) (outer x hp) (alignedNormalPrivate u.1).card g cr
        (if right then 1 else 0) (alignedNormalRare u.1).card (alignedOppositeRare u.2).card ρv
        : ℕ) : ℤ) * (2^(alignedNormalRare u.1).card : ℤ) * μ (h2q3kftAddr (mid x hp) (outer x hp)
        tb pw (h2q3k1aMask (alignedNormalPrivate u.1)) (h2q3k1a2NBits u.1) fr m1 m2
        (if right then 1 else 0) (h2q3kftFlag (mid x hp) (outer x hp)
          (alignedNormalPrivate u.1).card g cr (if right then 1 else 0)
          (alignedNormalRare u.1).card (alignedOppositeRare u.2).card ρv)) =
      h2Q3KOp hn source plan b hb z right u := hval
  have hbnd : |((h2q3kftFlag (mid x hp) (outer x hp) (alignedNormalPrivate u.1).card g cr
        (if right then 1 else 0) (alignedNormalRare u.1).card (alignedOppositeRare u.2).card ρv
        : ℕ) : ℤ) * (2^(alignedNormalRare u.1).card : ℤ) * μ (h2q3kftAddr (mid x hp) (outer x hp)
        tb pw (h2q3k1aMask (alignedNormalPrivate u.1)) (h2q3k1a2NBits u.1) fr m1 m2
        (if right then 1 else 0) (h2q3kftFlag (mid x hp) (outer x hp)
          (alignedNormalPrivate u.1).card g cr (if right then 1 else 0)
          (alignedNormalRare u.1).card (alignedOppositeRare u.2).card ρv))| ≤ lim.word := by
    rw [hval']
    refine le_trans (h2q3kw_op_abs hn source plan b hb z right u) (le_trans ?_ hW)
    have : 2^(mid x hp+outer x hp)*2^(outer x hp) ≤ 2^(4*(mid x hp+outer x hp)+8) := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast this
  have hpwnr2 : (((pw+(alignedNormalRare u.1).card : ℕ)) : ℤ) ∈ r := by
    have hnr1 : (alignedNormalRare u.1).card < mid x hp+outer x hp+1 := by omega
    have hnr2 : ((alignedNormalRare u.1).card : ℤ) < (mid x hp : ℤ)+outer x hp+1 := by
      exact_mod_cast hnr1
    have := hP.pw_den ((alignedNormalRare u.1).card : ℤ) (Int.natCast_nonneg _) hnr2
    push_cast; exact this
  have hcore := h2q3kft_word_core (lim := lim) (P := P) (d := d) (B := lim.word.toNat) hB hw0
    (M := mid x hp) (k := outer x hp) (st := st) (out := out) (pw := pw) (lc := lc) (tb := tb)
    (rg := rg) (nR := nR) (rt := if right then 1 else 0) (oc := oc) (ρv := ρv)
    (c2 := c2) (c3 := c3) (a2 := A.a2) (a3 := A.a3) (m1 := m1) (m2 := m2) (fr := fr) (cr := cr)
    ⟨frame (setLocal ((h2q3kftRegs (mid x hp) (outer x hp) st out pw lc tb rg nR
        (if right then 1 else 0) oc).map (fun n : ℕ => (n : ℤ))) 12 ret), μ⟩ r ρ0 hσ1
    h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hsB hP.run_sp hP.run_l hrunv (by omega) (by omega) hmem hrt
    hok (h2q3kft_flag_le hgc hcr1) (h2q3kft_pow_get hP.pw_seg (by omega)) (by have := hP.s_pw; omega)
    hpwnr2
    (by
      refine le_trans (Nat.pow_le_pow_right (by norm_num) (by omega :
        (alignedNormalRare u.1).card ≤ 4*(mid x hp+outer x hp)+8)) hWB)
    haddr.1 haddr.2 hbnd hT
  exact hcore.mono le_rfl (fun σ' r' h => ⟨by rw [h.1]; exact hval', h.2.1, h.2.2⟩)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aFillTopWordPost` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: the post-scan context from the entry context
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

theorem h2q3kft_idx_lt {i j a c : ℕ} (hi : i < a) (hj : j < c) : i*c+j < a*c := by
  calc i*c+j < i*c+c := by omega
    _ = (i+1)*c := by ring
    _ ≤ a*c := Nat.mul_le_mul_right c hi

theorem h2q3kft_post_of {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (z : Fin (h2QReqs x hp)) (right : Bool) {mem μ' : ℕ → ℤ} {live r' : Set ℤ}
    {oc lc tb st out pw rg nR : ℕ} {u : WalshOperandWords (mid x hp+outer x hp)}
    (hag : ∀ y, y < out → μ' y = mem y) (hsub : live ⊆ r')
    (hpw : Seg mem pw (powList 2 (mid x hp+outer x hp+1)))
    (hdpw : oracleLightDenseSpan live pw (mid x hp+outer x hp+1))
    (hreg : plan.regions = Finset.range nR)
    (hrows : H2Q3K1a2RowsAt mem live (mid x hp+outer x hp) nR rg plan.sites
      (if right then plan.capR else plan.capL) (if right then plan.capL else plan.capR))
    (hloc : H2Q3K1aLocAt mem live (mid x hp) (outer x hp) lc)
    (hband : H2Q3K1aBandAt mem live (h2q3k1aBand hn source plan b hb z right) tb)
    (hrun : mem (oc+1) = h2q3k1aRun z) (hlive : ((oc+1 : ℕ) : ℤ) ∈ live) (hsp : oc+1 < lim.space)
    (hword : H2Q3K1a2WordAt mem live (mid x hp+outer x hp) st u)
    (hsc : Seg μ' out (h2q3k1a2Scan u)) (hdo : oracleLightDenseSpan r' out 5)
    (s_lc : lc+((mid x hp+outer x hp)*(mid x hp+outer x hp)+2^(mid x hp+outer x hp)) ≤ lim.space)
    (s_tb : tb+8^(mid x hp+outer x hp) ≤ lim.space)
    (s_pw : pw+(mid x hp+outer x hp+1) ≤ lim.space)
    (s_rg : rg+nR*(mid x hp+outer x hp+2) ≤ lim.space)
    (s_st : st+2*(mid x hp+outer x hp) ≤ lim.space) (s_out : out+5 ≤ lim.space)
    (o_lc : lc+((mid x hp+outer x hp)*(mid x hp+outer x hp)+2^(mid x hp+outer x hp)) ≤ out)
    (o_tb : tb+8^(mid x hp+outer x hp) ≤ out) (o_pw : pw+(mid x hp+outer x hp+1) ≤ out)
    (o_rg : rg+nR*(mid x hp+outer x hp+2) ≤ out) (o_st : st+2*(mid x hp+outer x hp) ≤ out)
    (o_oc : oc+2 ≤ out) :
    H2q3kftPost lim hn source plan b hb z right μ' r' oc lc tb st out pw rg nR u := by
  have mono : ∀ {a n : ℤ}, oracleLightDenseSpan live a n → oracleLightDenseSpan r' a n :=
    fun h => h2q3kft_dense_mono h hsub
  refine ⟨?_, mono hdpw, hreg, ?_, ?_, ?_, ?_, hsub hlive, hsp, ?_, hsc, hdo, s_lc, s_tb, s_pw, s_rg,
    s_st, s_out⟩
  · intro i hi
    have hi' : i < mid x hp+outer x hp+1 := by simpa [powList] using hi
    rw [hag (pw+i) (by omega)]; exact hpw i hi
  · refine ⟨fun rr hrr => ?_, mono hrows.2⟩
    obtain ⟨h1, h2, h3⟩ := hrows.1 rr hrr
    have hb1 : rr*(mid x hp+outer x hp+2) + (mid x hp+outer x hp+2) ≤
        nR*(mid x hp+outer x hp+2) := by
      have := Nat.mul_le_mul_right (mid x hp+outer x hp+2) (show rr+1 ≤ nR from hrr)
      linarith
    refine ⟨fun t => ?_, ?_, ?_⟩
    · refine (hag _ ?_).trans (h1 t)
      have := t.2; omega
    · refine (hag _ ?_).trans (h2)
      omega
    · refine (hag _ ?_).trans (h3)
      omega
  · obtain ⟨hG, hX, hQ, hd⟩ := hloc
    refine ⟨fun i j => ?_, fun i j => ?_, fun Q => ?_, mono hd⟩
    · have h1' := h2q3kft_idx_lt i.2 j.2
      have h2' : mid x hp*(mid x hp+outer x hp) ≤ (mid x hp+outer x hp)*(mid x hp+outer x hp) :=
        Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      refine (hag _ ?_).trans (hG i j)
      calc lc+i.val*(mid x hp+outer x hp)+j.val = lc+(i.val*(mid x hp+outer x hp)+j.val) := by ring
        _ < lc+mid x hp*(mid x hp+outer x hp) := Nat.add_lt_add_left h1' lc
        _ ≤ out := le_trans (Nat.add_le_add_left (le_trans h2' (Nat.le_add_right _ _)) lc) o_lc
    · have h1' := h2q3kft_idx_lt (a := outer x hp) (c := mid x hp+outer x hp) i.2 j.2
      have e2 : (mid x hp+outer x hp)*(mid x hp+outer x hp) =
          mid x hp*(mid x hp+outer x hp)+outer x hp*(mid x hp+outer x hp) := by ring
      refine (hag _ ?_).trans (hX i j)
      calc lc+(mid x hp+i.val)*(mid x hp+outer x hp)+j.val =
            lc+mid x hp*(mid x hp+outer x hp)+(i.val*(mid x hp+outer x hp)+j.val) := by ring
        _ < lc+mid x hp*(mid x hp+outer x hp)+outer x hp*(mid x hp+outer x hp) :=
            Nat.add_lt_add_left h1' _
        _ ≤ out := by
            rw [Nat.add_assoc, ← e2]
            exact le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) lc) o_lc
    · have := h2q3k1ab_mask_lt Q.1
      refine (hag _ ?_).trans (hQ Q)
      omega
  · refine ⟨fun Q n f h => ?_, mono hband.2⟩
    have := h2q3kft_cell_lt Q n f h
    refine (hag _ ?_).trans (hband.1 Q n f h)
    omega
  · refine (hag _ ?_).trans (hrun)
    omega
  · refine ⟨fun i => ?_, mono hword.2⟩
    obtain ⟨h1, h2⟩ := hword.1 i
    have := i.2
    refine ⟨?_, ?_⟩
    · refine (hag _ ?_).trans (h1)
      omega
    · refine (hag _ ?_).trans (h2)
      omega

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aFillTopWordDone` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: the word procedure `word` (the spec `H2q3kftWordSpec`)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

theorem h2q3kft_time (c1 c2 c3 nR M k : ℕ) :
    (5+2+c1*(M+k+1)) + (220+2*(c2*((M+1)*(M+k+1)))+c2*((k+1)*(M+k+1))+
      c3*((nR+1)*(M+k+1))) ≤ h2q3kftWordTime c1 c2 c3 nR (M+k) := by
  unfold h2q3kftWordTime
  have hN : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a*b ≤ (nR+1)*(M+k+1)^2 → True := fun _ _ _ _ _ => trivial
  have h1 : M+k+1 ≤ (nR+1)*(M+k+1)^2 := by
    have : 1 ≤ nR+1 := by omega
    calc M+k+1 = 1*(M+k+1)^1 := by ring
      _ ≤ (nR+1)*(M+k+1)^2 := Nat.mul_le_mul this (Nat.pow_le_pow_right (by omega) (by omega))
  have h2 : (M+1)*(M+k+1) ≤ (nR+1)*(M+k+1)^2 := by
    calc (M+1)*(M+k+1) ≤ (M+k+1)*(M+k+1) := Nat.mul_le_mul_right _ (by omega)
      _ = 1*(M+k+1)^2 := by ring
      _ ≤ _ := Nat.mul_le_mul (by omega) le_rfl
  have h3 : (k+1)*(M+k+1) ≤ (nR+1)*(M+k+1)^2 := by
    calc (k+1)*(M+k+1) ≤ (M+k+1)*(M+k+1) := Nat.mul_le_mul_right _ (by omega)
      _ = 1*(M+k+1)^2 := by ring
      _ ≤ _ := Nat.mul_le_mul (by omega) le_rfl
  have h4 : (nR+1)*(M+k+1) ≤ (nR+1)*(M+k+1)^2 := by
    calc (nR+1)*(M+k+1) = (nR+1)*(M+k+1)^1 := by ring
      _ ≤ _ := Nat.mul_le_mul le_rfl (Nat.pow_le_pow_right (by omega) (by omega))
  have h5 : 1 ≤ (nR+1)*(M+k+1)^2 := le_trans (by omega) h1
  generalize (nR+1)*(M+k+1)^2 = N at *
  have e1 := Nat.mul_le_mul_left c1 h1
  have e2 := Nat.mul_le_mul_left c2 h2
  have e3 := Nat.mul_le_mul_left c2 h3
  have e4 := Nat.mul_le_mul_left c3 h4
  nlinarith

theorem h2q3kft_word_done (ps : PlanStage) (c1 c2 c3 : ℕ) (A : H2Q3K1a2Addr) (p : ℕ)
    (P : Program) : H2q3kftWordSpec ps c1 c2 c3 A p P := by
  intro hP hScan hAddr hCrop lim d x _ hp hn source plan b hb z right mem live oc lc tb st out pw rg
    nR u hS hd hW hnR hnR2 hpw hdpw hreg hrows hloc hband hrun hlive hsp hword s1 s2 s3 s4 s5 s6
    o1 o2 o3 o4 o5 o6
  refine IMeets.of_body hP ?_
  have hl : ([((mid x hp : ℕ) : ℤ), ((outer x hp : ℕ) : ℤ), (st : ℤ), (out : ℤ), (pw : ℤ), (lc : ℤ),
      (tb : ℤ), (rg : ℤ), (nR : ℤ), (if right then 1 else 0 : ℤ), (oc : ℤ)] : List ℤ) =
      (h2q3kftRegs (mid x hp) (outer x hp) st out pw lc tb rg nR (if right then 1 else 0) oc).map
        (fun n : ℕ => (n : ℤ)) := by
    cases right <;> simp [h2q3kftRegs]
  rw [hl]
  have hscan := hScan lim (d+1) (mid x hp) (outer x hp) st pw out u mem live hS (by omega)
    (by
      refine le_trans ?_ hW
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega))
    hword hpw hdpw s5 s3 s6 (Or.inr o5) (Or.inr o3)
  refine IEnds.callToThen (l := (h2q3kftRegs (mid x hp) (outer x hp) st out pw lc tb rg nR
    (if right then 1 else 0) oc).map (fun n : ℕ => (n : ℤ))) (x := 12) hscan ?_ ?_ (by omega) ?_ ?_
  · refine ⟨fun e he => ?_, ?_⟩
    · simp at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> trivial
    · simp [Expr.val, frame, h2q3kftRegs]
  · intro e he
    simp at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> trivial
  · have := h2q3kft_time c1 c2 c3 nR (mid x hp) (outer x hp)
    simp [Expr.cost]
    omega
  · rintro ret μ' r' ⟨hout, hsub, hseg, hdo⟩
    have hag : ∀ y, y < out → μ' y = mem y := fun y hy => hout y (Or.inl hy)
    have hpost := h2q3kft_post_of hn source plan b hb z right hag hsub hpw hdpw hreg hrows hloc
      hband hrun hlive hsp hword hseg hdo s1 s2 s3 s4 s5 s6 o1 o2 o3 o4 o5 o6
    have hT := h2q3kft_time c1 c2 c3 nR (mid x hp) (outer x hp)
    refine (h2q3kft_tail hAddr hCrop hn source plan b hb z right μ' r' ret hS (by omega) hW hpost
      (T := h2q3kftWordTime c1 c2 c3 nR (mid x hp+outer x hp) -
        ((([v 0, v 1, v 2, v 4, v 3] : List Expr).map Expr.cost).sum+2+c1*(mid x hp+outer x hp+1)))
      (by simp [Expr.cost] at hT ⊢; omega)).mono le_rfl ?_
    rintro σ' r'' ⟨h1, h2, h3⟩
    exact ⟨h1, by rw [h2]; exact hout, hsub.trans h3⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aFillTopDrvA` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: the words are the decoded indices
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

/-- Every operand word is the decoded word of an index below `12^L`. -/
theorem h2q3kft_word_surj (L : ℕ) (u : WalshOperandWords L) :
    ∃ n < 12^L, h2q3k1alWord L n = u := by
  have hinj : Function.Injective (fun n : Fin (12^L) => h2q3k1alWord L n.val) := by
    intro a b h
    have := congrArg (@h2q3k1aIdx L) h
    simp only [h2q3k1al_idx_word L a.val a.isLt, h2q3k1al_idx_word L b.val b.isLt] at this
    exact Fin.ext this
  have hcard : Fintype.card (Fin (12^L)) = Fintype.card (WalshOperandWords L) := by
    simp [WalshOperandWords, Fintype.card_prod, Fintype.card_fun, ← pow_mul, ← mul_pow]
  obtain ⟨n, hn⟩ := ((Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, hcard⟩).2 u
  exact ⟨n.val, n.isLt, hn⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aFillTopDrvB` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: the prefix (the registers, safety and cost)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

/-- The oracle of the register call (`ceil`). -/
def h2q3kftE (b : ℕ) : SmEnv where
  O _ vals _ := h2q3k1ltCeil (vals.getD 0 0)
  Mf _ _ μ := μ
  Rf _ _ r := r
  Tc _ vals := 10*h2q3k1ltCeil (vals.getD 0 0)+20

/-- The layout numbers: `lc`, `tb`, `tab`, `wk = pr`. -/
def h2q3kftTbN (oc L cnt : ℕ) : ℕ := h2q3k1ltLc oc L+(L+L)*(L+L)+cnt
def h2q3kftTabN (oc L cnt : ℕ) : ℕ := h2q3kftTbN oc L cnt+cnt

theorem h2q3kftWk_eq (oc L cnt : ℕ) : h2q3k1ltW oc L cnt = h2q3kftTabN oc L cnt+cnt := by
  simp only [h2q3k1ltW, h2q3kftTabN, h2q3kftTbN]

/-- The registers after the prefix. -/
theorem h2q3kft_pre_run (b r₀ z side oc M cnt : ℕ) (μ : ℕ → ℤ) (r : Set ℤ) (hM : μ (r₀+7) = M)
    (hc : μ (r₀+6) = cnt) :
    let L := h2q3k1ltCeil M
    let s := smRun (h2q3kftE b) (h2q3kftPre b) (m3init [r₀, z, side, oc] μ r)
    s.ρ 0 = r₀ ∧ s.ρ 1 = z ∧ s.ρ 2 = side ∧ s.ρ 3 = oc ∧ s.ρ 4 = M ∧ s.ρ 5 = L ∧ s.ρ 6 = L-M ∧
    s.ρ 7 = L+L ∧ s.ρ 10 = h2q3k1ltLc oc L ∧ s.ρ 11 = cnt ∧ s.ρ 12 = h2q3kftTbN oc L cnt ∧
    s.ρ 13 = h2q3kftTabN oc L cnt ∧ s.ρ 14 = h2q3k1ltW oc L cnt ∧
    s.ρ 15 = h2q3k1ltW oc L cnt+5 ∧ s.ρ 16 = h2q3k1ltW oc L cnt+5+L+1 ∧
    s.ρ 17 = h2q3k1ltW oc L cnt+(654+325*L) ∧ s.ρ 18 = h2q3k1ltW oc L cnt+(654+325*L)+(L+L) ∧
    s.ρ 20 = 1 ∧ s.μ = μ ∧ s.r = r := by
  intro L s
  simp [s, L, h2q3kftPre, smRun, Sm.step, slEv, m3init, h2q3kftE, hM, hc, h2q3k1ltW,
    h2q3k1ltLc, h2q3kftTabN, h2q3kftTbN, Function.update_apply]
  omega

theorem h2q3kft_pre_ok {lim : Limits} {P : Program} {d : ℕ} (b r₀ z side oc M cnt L : ℕ)
    (μ : ℕ → ℤ) (r : Set ℤ) (hStd : Std lim) (hd : d < lim.depth) (hL : L = h2q3k1ltCeil M)
    (hw : ((2^(20*L+16) : ℕ) : ℤ) ≤ lim.word) (hM : μ (r₀+7) = M) (hc : μ (r₀+6) = cnt)
    (hr7 : ((r₀+7 : ℕ) : ℤ) ∈ r) (hr6 : ((r₀+6 : ℕ) : ℤ) ∈ r) (hs7 : r₀+7 < lim.space)
    (hs6 : r₀+6 < lim.space)
    (hRoom : h2q3k1ltW oc L cnt+(654+325*L)+(L+L)+5 ≤ lim.space)
    (h1 : P[b+1]? = some pcCeilBody) :
    smOk (h2q3kftE b) lim P d lim.space (h2q3kftPre b) (m3init [r₀, z, side, oc] μ r) := by
  have hML : M ≤ L := by rw [hL]; unfold h2q3k1ltCeil; omega
  have hW : L < 2^L := Nat.lt_two_pow_self
  obtain ⟨hwb1, hwb2⟩ := h2q3k1lt_wb L
  unfold h2q3k1ltW h2q3k1ltLc at hRoom
  simp [h2q3kftPre, smOk, Sm.ok, smRun, Sm.step, slRok, slEv, m3init, Function.update_apply,
    h2q3kftE, hM, hc, ← hL]
  have hLs : L ≤ L*L := Nat.le_mul_self L
  have hB : ((2^(20*L+16) : ℕ) : ℤ) ≤ lim.word := hw
  and_intros
  all_goals try omega
  all_goals try assumption
  · intro r0 hr
    refine (h2q3k1lt_ceil h1 M μ r0 (le_trans (by exact_mod_cast hwb2.trans_eq' (by rw [← hL])) hB)).mono
      (by simp [h2q3kftE, ← hL]) ?_
    rintro ret μ' r' ⟨a, b, c⟩
    exact ⟨by rw [← hL] at a; exact a, b, hr.trans c⟩

theorem h2q3kft_pre_cost (b r₀ z side oc M cnt L : ℕ) (μ : ℕ → ℤ) (r : Set ℤ)
    (hL : L = h2q3k1ltCeil M) (hM : μ (r₀+7) = M) (hc : μ (r₀+6) = cnt) :
    smCost (h2q3kftE b) (h2q3kftPre b) (m3init [r₀, z, side, oc] μ r) ≤ 400+10*L := by
  simp [smCost, Sm.cost, Expr.cost, h2q3kftPre, Sm.step, slEv, m3init, h2q3kftE, hM, hc, ← hL,
    Function.update_apply]
  omega

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aFillTopDrvC` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: the entry context of `word`, and its transfer along the loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

/-- The entry context of `word`, without the word and the scan cells. -/
structure H2q3kftEnt (lim : Limits) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (z : Fin (h2QReqs x hp)) (right : Bool) (μ : ℕ → ℤ) (r : Set ℤ)
    (oc lc tb pw rg nR : ℕ) : Prop where
  pw_seg : Seg μ pw (powList 2 (mid x hp+outer x hp+1))
  pw_den : oracleLightDenseSpan r pw (mid x hp+outer x hp+1)
  rows : H2Q3K1a2RowsAt μ r (mid x hp+outer x hp) nR rg plan.sites
    (if right then plan.capR else plan.capL) (if right then plan.capL else plan.capR)
  loc : H2Q3K1aLocAt μ r (mid x hp) (outer x hp) lc
  band : H2Q3K1aBandAt μ r (h2q3k1aBand hn source plan b hb z right) tb
  run : μ (oc+1) = h2q3k1aRun z
  run_l : ((oc+1 : ℕ) : ℤ) ∈ r

theorem h2q3kft_ent_xfer {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {z : Fin (h2QReqs x hp)} {right : Bool}
    {μ1 μ : ℕ → ℤ} {r1 r : Set ℤ} {oc lc tb pw rg nR tab wk st : ℕ}
    (h : H2q3kftEnt lim hn source plan b hb z right μ1 r1 oc lc tb pw rg nR)
    (hag : ∀ y, y < st → (y < tab ∨ wk ≤ y) → μ y = μ1 y) (hsub : r1 ⊆ r)
    (o_lc : lc+((mid x hp+outer x hp)*(mid x hp+outer x hp)+2^(mid x hp+outer x hp)) ≤ tab)
    (o_tb : tb+8^(mid x hp+outer x hp) ≤ tab) (o_tw : tab ≤ wk) (o_oc : oc+2 ≤ tab) (o_pw : wk ≤ pw)
    (o_pw2 : pw+(mid x hp+outer x hp+1) ≤ st)
    (o_rg : wk ≤ rg) (o_rg2 : rg+nR*(mid x hp+outer x hp+2) ≤ st) :
    H2q3kftEnt lim hn source plan b hb z right μ r oc lc tb pw rg nR := by
  have mono : ∀ {a n : ℤ}, oracleLightDenseSpan r1 a n → oracleLightDenseSpan r a n :=
    fun h => h2q3kft_dense_mono h hsub
  refine ⟨?_, mono h.pw_den, ?_, ?_, ?_, ?_, hsub h.run_l⟩
  · intro i hi
    have hi' : i < mid x hp+outer x hp+1 := by simpa [powList] using hi
    refine (hag _ (by omega) (Or.inr (by omega))).trans (h.pw_seg i hi)
  · refine ⟨fun rr hrr => ?_, mono h.rows.2⟩
    obtain ⟨h1, h2, h3⟩ := h.rows.1 rr hrr
    have hb1 : rr*(mid x hp+outer x hp+2) + (mid x hp+outer x hp+2) ≤
        nR*(mid x hp+outer x hp+2) := by
      have := Nat.mul_le_mul_right (mid x hp+outer x hp+2) (show rr+1 ≤ nR from hrr)
      linarith
    refine ⟨fun t => ?_, ?_, ?_⟩
    · refine (hag _ (by have := t.2; omega) (Or.inr (by omega))).trans (h1 t)
    · exact (hag _ (by omega) (Or.inr (by omega))).trans h2
    · exact (hag _ (by omega) (Or.inr (by omega))).trans h3
  · obtain ⟨hG, hX, hQ, hd⟩ := h.loc
    refine ⟨fun i j => ?_, fun i j => ?_, fun Q => ?_, mono hd⟩
    · have h1' := h2q3kft_idx_lt i.2 j.2
      have h2' : mid x hp*(mid x hp+outer x hp) ≤ (mid x hp+outer x hp)*(mid x hp+outer x hp) :=
        Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      refine (hag _ ?_ (Or.inl ?_)).trans (hG i j)
      · have : lc+i.val*(mid x hp+outer x hp)+j.val < tab := by
          calc lc+i.val*(mid x hp+outer x hp)+j.val = lc+(i.val*(mid x hp+outer x hp)+j.val) := by ring
            _ < lc+mid x hp*(mid x hp+outer x hp) := Nat.add_lt_add_left h1' lc
            _ ≤ tab := le_trans (Nat.add_le_add_left (le_trans h2' (Nat.le_add_right _ _)) lc) o_lc
        omega
      · calc lc+i.val*(mid x hp+outer x hp)+j.val = lc+(i.val*(mid x hp+outer x hp)+j.val) := by ring
          _ < lc+mid x hp*(mid x hp+outer x hp) := Nat.add_lt_add_left h1' lc
          _ ≤ tab := le_trans (Nat.add_le_add_left (le_trans h2' (Nat.le_add_right _ _)) lc) o_lc
    · have h1' := h2q3kft_idx_lt (a := outer x hp) (c := mid x hp+outer x hp) i.2 j.2
      have e2 : (mid x hp+outer x hp)*(mid x hp+outer x hp) =
          mid x hp*(mid x hp+outer x hp)+outer x hp*(mid x hp+outer x hp) := by ring
      have key : lc+(mid x hp+i.val)*(mid x hp+outer x hp)+j.val < tab := by
        calc lc+(mid x hp+i.val)*(mid x hp+outer x hp)+j.val =
              lc+mid x hp*(mid x hp+outer x hp)+(i.val*(mid x hp+outer x hp)+j.val) := by ring
          _ < lc+mid x hp*(mid x hp+outer x hp)+outer x hp*(mid x hp+outer x hp) :=
              Nat.add_lt_add_left h1' _
          _ ≤ tab := by
              rw [Nat.add_assoc, ← e2]
              exact le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) lc) o_lc
      exact (hag _ (by omega) (Or.inl key)).trans (hX i j)
    · have := h2q3k1ab_mask_lt Q.1
      have key : lc+(mid x hp+outer x hp)*(mid x hp+outer x hp)+h2q3k1aMask Q.1 < tab := by
        have := Nat.add_lt_add_left this ((mid x hp+outer x hp)*(mid x hp+outer x hp))
        have h3 : lc+((mid x hp+outer x hp)*(mid x hp+outer x hp)+h2q3k1aMask Q.1) <
            lc+((mid x hp+outer x hp)*(mid x hp+outer x hp)+2^(mid x hp+outer x hp)) :=
          Nat.add_lt_add_left this lc
        rw [Nat.add_assoc]
        exact lt_of_lt_of_le h3 o_lc
      exact (hag _ (by omega) (Or.inl key)).trans (hQ Q)
  · refine ⟨fun Q n f hh => ?_, mono h.band.2⟩
    have := h2q3kft_cell_lt Q n f hh
    exact (hag _ (by omega) (Or.inl (by omega))).trans (h.band.1 Q n f hh)
  · exact (hag _ (by omega) (Or.inl (by omega))).trans h.run

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aFillTopDrvD` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: the loop invariant and the environment of the main loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

/-- The values of the registers during the main loop. -/
def h2q3kftRV (side M k lc tb tab st out pw rg n12 nR oc : ℕ) : ℕ → ℕ
  | 2 => side | 3 => oc | 4 => M | 5 => M+k | 6 => k | 10 => lc | 12 => tb | 13 => tab
  | 15 => pw | 16 => rg | 17 => st | 18 => out | 20 => n12 | 22 => nR | _ => 0

/-- The registers read in the loop. -/
def h2q3kftRegIdx : List ℕ := [2, 3, 4, 5, 6, 10, 12, 13, 15, 16, 17, 18, 20, 22]

/-- The environment of the main loop: the specs of `word` and `inc`, the context and the layout. -/
structure H2q3kftMainEnv (lim : Limits) (P : Program) (d : ℕ) (ps : PlanStage) (c1 c2 c3 : ℕ)
    (A : H2Q3K1a2Addr) (b : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (bb : ℕ)
    (hb : bb < plan.shiftsL.length*plan.shiftsR.length) (z : Fin (h2QReqs x hp)) (right : Bool)
    (μ1 : ℕ → ℤ) (r1 : Set ℤ) (oc lc tb tab wk st out pw rg nR cnt : ℕ) : Prop where
  std : Std lim
  depth : d+7 ≤ lim.depth
  word : ((2^(4*(mid x hp+outer x hp)+8) : ℕ) : ℤ) ≤ lim.word
  wspec : H2q3kftWordSpec ps c1 c2 c3 A (b+3) P
  w3 : P[b+3]? = some (h2q3kftWordBody A.a1 A.a2 A.a3)
  ispec : H2q3kftIncSpec (b+2) P
  i2 : P[b+2]? = some h2q3kftIncBody
  scan : H2Q3K1a2ScanSpec c1 A P
  addr : H2Q3K1a2AddrSpec c2 A P
  crop : H2Q3K1a2CropSpec c3 A P
  nR_le : nR ≤ ps.pairC
  pc_le : ps.pairC ≤ planPairC
  ent : H2q3kftEnt lim hn source plan bb hb z right μ1 r1 oc lc tb pw rg nR
  reg : plan.regions = Finset.range nR
  o_lc : lc+((mid x hp+outer x hp)*(mid x hp+outer x hp)+2^(mid x hp+outer x hp)) ≤ tab
  o_tb : tb+8^(mid x hp+outer x hp) ≤ tab
  o_oc : oc+2 ≤ tab
  o_tw : tab+cnt = wk
  o_wp : wk ≤ pw
  o_pw : pw+(mid x hp+outer x hp+1) ≤ rg
  o_rg : rg+nR*(mid x hp+outer x hp+2) ≤ st
  o_st : st+2*(mid x hp+outer x hp) ≤ out
  s_out : out+5 ≤ lim.space
  hsp : oc+1 < lim.space
  c12 : 12^(mid x hp+outer x hp) ≤ cnt

/-- The invariant of the main loop at round `j`. -/
def H2q3kftInv {lim : Limits} {P : Program} {d : ℕ} {ps : PlanStage} {c1 c2 c3 : ℕ}
    {A : H2Q3K1a2Addr} {b : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {bb : ℕ} {hb : bb < plan.shiftsL.length*plan.shiftsR.length}
    {z : Fin (h2QReqs x hp)} {right : Bool} {μ1 : ℕ → ℤ} {r1 : Set ℤ}
    {oc lc tb tab wk st out pw rg nR cnt : ℕ} (side : ℕ)
    (E : H2q3kftMainEnv lim P d ps c1 c2 c3 A b hn source plan bb hb z right μ1 r1 oc lc tb tab wk
      st out pw rg nR cnt)
    (j : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  (∀ y ∈ h2q3kftRegIdx, σ.loc y = ((h2q3kftRV side (mid x hp) (outer x hp) lc tb tab st out pw rg
      (12^(mid x hp+outer x hp)) nR oc y : ℕ) : ℤ)) ∧
  (∀ y, ¬ ((tab ≤ y ∧ y < tab+cnt) ∨ st ≤ y) → σ.mem y = μ1 y) ∧
  (∀ c < j, σ.mem (tab+c) = h2Q3KOp hn source plan bb hb z right
    (h2q3k1alWord (mid x hp+outer x hp) c)) ∧
  (∀ c < j, ((tab+c : ℕ) : ℤ) ∈ r) ∧
  H2Q3K1a2WordAt σ.mem r (mid x hp+outer x hp) st (h2q3k1alWord (mid x hp+outer x hp) j) ∧
  r1 ⊆ r

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aFillTopDrvE` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: the `word` call of a round
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

theorem h2q3kft_reg {lim : Limits} {P : Program} {d : ℕ} {ps : PlanStage} {c1 c2 c3 : ℕ}
    {A : H2Q3K1a2Addr} {b : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {bb : ℕ} {hb : bb < plan.shiftsL.length*plan.shiftsR.length}
    {z : Fin (h2QReqs x hp)} {right : Bool} {μ1 : ℕ → ℤ} {r1 : Set ℤ}
    {oc lc tb tab wk st out pw rg nR cnt : ℕ} {side : ℕ}
    {E : H2q3kftMainEnv lim P d ps c1 c2 c3 A b hn source plan bb hb z right μ1 r1 oc lc tb tab wk
      st out pw rg nR cnt}
    {j : ℕ} {σ : State} {r : Set ℤ} (hI : H2q3kftInv side E j σ r) :
    σ.loc 2 = (side : ℤ) ∧ σ.loc 3 = (oc : ℤ) ∧ σ.loc 4 = ((mid x hp : ℕ) : ℤ) ∧
    σ.loc 5 = ((mid x hp+outer x hp : ℕ) : ℤ) ∧ σ.loc 6 = ((outer x hp : ℕ) : ℤ) ∧
    σ.loc 10 = (lc : ℤ) ∧ σ.loc 12 = (tb : ℤ) ∧ σ.loc 13 = (tab : ℤ) ∧ σ.loc 15 = (pw : ℤ) ∧
    σ.loc 16 = (rg : ℤ) ∧ σ.loc 17 = (st : ℤ) ∧ σ.loc 18 = (out : ℤ) ∧
    σ.loc 20 = ((12^(mid x hp+outer x hp) : ℕ) : ℤ) ∧ σ.loc 22 = (nR : ℤ) := by
  have h := hI.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  first
  | simpa [h2q3kftRV] using h 2 (by simp [h2q3kftRegIdx])
  | simpa [h2q3kftRV] using h 3 (by simp [h2q3kftRegIdx])
  | simpa [h2q3kftRV] using h 4 (by simp [h2q3kftRegIdx])
  | simpa [h2q3kftRV] using h 5 (by simp [h2q3kftRegIdx])
  | simpa [h2q3kftRV] using h 6 (by simp [h2q3kftRegIdx])
  | simpa [h2q3kftRV] using h 10 (by simp [h2q3kftRegIdx])
  | simpa [h2q3kftRV] using h 12 (by simp [h2q3kftRegIdx])
  | simpa [h2q3kftRV] using h 13 (by simp [h2q3kftRegIdx])
  | simpa [h2q3kftRV] using h 15 (by simp [h2q3kftRegIdx])
  | simpa [h2q3kftRV] using h 16 (by simp [h2q3kftRegIdx])
  | simpa [h2q3kftRV] using h 17 (by simp [h2q3kftRegIdx])
  | simpa [h2q3kftRV] using h 18 (by simp [h2q3kftRegIdx])
  | simpa [h2q3kftRV] using h 20 (by simp [h2q3kftRegIdx])
  | simpa [h2q3kftRV] using h 22 (by simp [h2q3kftRegIdx])

set_option maxHeartbeats 4000000 in
theorem h2q3kft_round_word {lim : Limits} {P : Program} {d : ℕ} {ps : PlanStage} {c1 c2 c3 : ℕ}
    {A : H2Q3K1a2Addr} {b : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {bb : ℕ} {hb : bb < plan.shiftsL.length*plan.shiftsR.length}
    {z : Fin (h2QReqs x hp)} {right : Bool} {μ1 : ℕ → ℤ} {r1 : Set ℤ}
    {oc lc tb tab wk st out pw rg nR cnt : ℕ} {side : ℕ} (hside : side = if right then 1 else 0)
    {E : H2q3kftMainEnv lim P d ps c1 c2 c3 A b hn source plan bb hb z right μ1 r1 oc lc tb tab wk
      st out pw rg nR cnt}
    {j : ℕ} {σ : State} {r : Set ℤ} (hI : H2q3kftInv side E j σ r) :
    IEnds lim P d (.call (b+3) ([4, 6, 17, 18, 15, 10, 12, 16, 22, 2, 3].map v) 25) σ r
      (h2q3kftWordTime c1 c2 c3 nR (mid x hp+outer x hp)+20)
      (fun σ' r' => σ'.loc 25 = h2Q3KOp hn source plan bb hb z right (h2q3k1alWord (mid x hp+outer x hp) j) ∧
        (∀ y, y ≠ 25 → σ'.loc y = σ.loc y) ∧ (∀ y, Outside out 5 y → σ'.mem y = σ.mem y) ∧
        r ⊆ r') := by
  obtain ⟨r2, r3, r4, r5, r6, r10, r12, r13, r15, r16, r17, r18, r20, r22⟩ := h2q3kft_reg hI
  obtain ⟨-, hag, -, -, hw, hsub⟩ := hI
  have hag' : ∀ y, y < st → (y < tab ∨ wk ≤ y) → σ.mem y = μ1 y := fun y h1 h2 =>
    hag y (by have := E.o_tw; omega)
  have hent := h2q3kft_ent_xfer E.ent hag' hsub E.o_lc E.o_tb (by have := E.o_tw; omega) E.o_oc
    E.o_wp (by have := E.o_rg; have := E.o_pw; omega) (by have := E.o_pw; have := E.o_wp; omega)
    (by have := E.o_rg; omega)
  have f1 := E.o_lc
  have f2 := E.o_tb
  have f3 := E.o_tw
  have f4 := E.o_wp
  have f5 := E.o_pw
  have f6 := E.o_rg
  have f7 := E.o_st
  have f8 := E.s_out
  have f9 := E.o_oc
  have f10 := E.depth
  have hwi := E.wspec E.w3 E.scan E.addr E.crop lim (d+1) hn source plan bb hb z right σ.mem r oc lc
    tb st out pw rg nR (h2q3k1alWord (mid x hp+outer x hp) j) E.std (by have := E.depth; omega)
    E.word E.nR_le E.pc_le hent.pw_seg hent.pw_den E.reg hent.rows hent.loc hent.band hent.run
    hent.run_l E.hsp hw (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine IEnds.call (Q := fun σ' r' => σ'.loc 25 = h2Q3KOp hn source plan bb hb z right
        (h2q3k1alWord (mid x hp+outer x hp) j) ∧ (∀ y, y ≠ 25 → σ'.loc y = σ.loc y) ∧
        (∀ y, Outside out 5 y → σ'.mem y = σ.mem y) ∧ r ⊆ r') hwi ?_ ?_ ?_ (by omega) ?_ ?_
  · intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  · simp [Expr.val, r2, r3, r4, r5, r6, r10, r12, r13, r15, r16, r17, r18, r22, hside]
  · intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  · simp [Expr.cost]; omega
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    refine ⟨by simp [h1], fun y hy => by simp [Function.update_apply, hy], h2, h3⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aFillTopDrvF` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: one round of the main loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

set_option maxHeartbeats 4000000 in
theorem h2q3kft_round {lim : Limits} {P : Program} {d : ℕ} {ps : PlanStage} {c1 c2 c3 : ℕ}
    {A : H2Q3K1a2Addr} {b : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {bb : ℕ} {hb : bb < plan.shiftsL.length*plan.shiftsR.length}
    {z : Fin (h2QReqs x hp)} {right : Bool} {μ1 : ℕ → ℤ} {r1 : Set ℤ}
    {oc lc tb tab wk st out pw rg nR cnt : ℕ} {side : ℕ} (hside : side = if right then 1 else 0)
    {E : H2q3kftMainEnv lim P d ps c1 c2 c3 A b hn source plan bb hb z right μ1 r1 oc lc tb tab wk
      st out pw rg nR cnt}
    {j : ℕ} (hj : j < 12^(mid x hp+outer x hp)) {σ : State} {r : Set ℤ} (hσj : σ.loc 24 = j)
    (hI : H2q3kftInv side E j σ r) :
    IEnds lim P d
      (.call (b+3) ([4, 6, 17, 18, 15, 10, 12, 16, 22, 2, 3].map v) 25 ;;
        (.store (v 13 +' v 24) (v 25) ;; .call (b+2) ([17, 5].map v) 26)) σ r
      (h2q3kftWordTime c1 c2 c3 nR (mid x hp+outer x hp)+100*(mid x hp+outer x hp+1)+60)
      (fun σ' r' => σ'.loc 24 = j ∧
        H2q3kftInv side E (j+1) {σ' with loc := Function.update σ'.loc 24 ((j : ℤ)+1)} r') := by
  have f1 := E.o_lc
  have f3 := E.o_tw
  have f4 := E.o_wp
  have f5 := E.o_pw
  have f6 := E.o_rg
  have f7 := E.o_st
  have f8 := E.s_out
  have f10 := E.depth
  have hjc := E.c12
  obtain ⟨r2, r3, r4, r5, r6, r10, r12, r13, r15, r16, r17, r18, r20, r22⟩ := h2q3kft_reg hI
  obtain ⟨hreg, hag, htab, hlive, hw, hsub⟩ := hI
  have hword := hw
  refine IEnds.seq (h2q3kftWordTime c1 c2 c3 nR (mid x hp+outer x hp)+20)
    (h2q3kft_round_word (E := E) hside ⟨hreg, hag, htab, hlive, hw, hsub⟩) ?_ (Nat.add_le_add (Nat.le_add_right _ _) (by omega))
  rintro σ1 r1' ⟨h25, hloc, hout, hsub'⟩
  have l13 : σ1.loc 13 = (tab : ℤ) := by rw [hloc 13 (by norm_num), r13]
  have l24 : σ1.loc 24 = (j : ℤ) := by rw [hloc 24 (by norm_num), hσj]
  have l17 : σ1.loc 17 = (st : ℤ) := by rw [hloc 17 (by norm_num), r17]
  have l5 : σ1.loc 5 = ((mid x hp+outer x hp : ℕ) : ℤ) := by rw [hloc 5 (by norm_num), r5]
  have hsB := E.std.space_le
  have hle : (((tab+j : ℕ)) : ℤ) ≤ lim.word := by
    refine le_trans ?_ hsB
    exact_mod_cast (by omega : tab+j ≤ lim.space)
  have hadd := ESR.addN (lim := lim) (σ := σ1) (r := r1') (ESR.var (z := ((tab : ℕ) : ℤ)) l13)
    (ESR.var (z := ((j : ℕ) : ℤ)) l24) hle
  obtain ⟨Opv, hOp⟩ : ∃ Opv, Opv = h2Q3KOp hn source plan bb hb z right
      (h2q3k1alWord (mid x hp+outer x hp) j) := ⟨_, rfl⟩
  rw [← hOp] at h25
  have hv25 : ESR lim σ1 r1' (v 25) Opv := ESR.var h25
  refine IEnds.seq 10 (Q₁ := fun σ' r' => σ' = {σ1 with mem := Function.update σ1.mem (tab+j) Opv} ∧
      r' = insert ((tab+j : ℕ) : ℤ) r1')
    (IEnds.store (a := v 13 +' v 24) (e := v 25) hadd.1 hv25.1
      ⟨by rw [hadd.2.1]; exact Int.natCast_nonneg _, by rw [hadd.2.1]; exact_mod_cast (by omega : tab+j < lim.space)⟩
      hadd.2.2 hv25.2.2 (by simp [Expr.cost]) ?_) ?_ (by omega)
  · rw [hadd.2.1, hv25.2.1]
    refine ⟨?_, rfl⟩
    simp
  rintro σ2 r2' ⟨rfl, rfl⟩
  have f9 : tab+j < st := by omega
  have hm2 : ∀ y, st ≤ y → y < st+2*(mid x hp+outer x hp) →
      (Function.update σ1.mem (tab+j) Opv) y = σ.mem y := by
    intro y h1 h2
    rw [Function.update_of_ne (by omega)]
    exact hout y (Or.inl (by omega))
  have hword2 : H2Q3K1a2WordAt (Function.update σ1.mem (tab+j) Opv)
      (insert ((tab+j : ℕ) : ℤ) r1') (mid x hp+outer x hp) st
      (h2q3k1alWord (mid x hp+outer x hp) j) := by
    refine ⟨fun i => ⟨?_, ?_⟩, ?_⟩
    · rw [hm2 _ (by omega) (by have := i.2; omega)]; exact (hword.1 i).1
    · rw [hm2 _ (by omega) (by have := i.2; omega)]; exact (hword.1 i).2
    · exact h2q3kft_dense_mono hword.2 (hsub'.trans (Set.subset_insert _ _))
  have hinc := E.ispec E.i2 lim (d+1) (mid x hp+outer x hp) st j _ _ E.std (by omega) (by omega)
    hword2
  refine IEnds.call (Q := fun σ' r' => σ'.loc 24 = j ∧
      H2q3kftInv side E (j+1) {σ' with loc := Function.update σ'.loc 24 ((j : ℤ)+1)} r') hinc
    ?_ ?_ ?_ (by omega) ?_ ?_
  · intro e he; simp at he; rcases he with rfl | rfl <;> trivial
  · simp [Expr.val, l17, l5]
  · intro e he; simp at he; rcases he with rfl | rfl <;> trivial
  · simp [Expr.cost]; omega
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    have hs2 : ∀ y, y < st → μ' y = (Function.update σ1.mem (tab+j) Opv) y := fun y hy =>
      h1 y (Or.inl hy)
    have hsub2 : r1' ⊆ r' := (Set.subset_insert _ _).trans h2
    refine ⟨by simp [Function.update_apply, hloc 24 (by norm_num), hσj], ?_⟩
    refine ⟨fun y hy => ?_, fun y hy => ?_, fun c hc => ?_, fun c hc => ?_, ?_, ?_⟩
    · have hy' : y ≠ 24 ∧ y ≠ 26 ∧ y ≠ 25 := by
        simp [h2q3kftRegIdx] at hy; omega
      simp only [Function.update_apply, hy'.1, hy'.2.1, if_false]
      rw [hloc y hy'.2.2]
      exact hreg y hy
    · have hy1 : y < st := by omega
      show μ' y = μ1 y
      rw [hs2 y hy1, Function.update_of_ne (by omega), hout y (Or.inl (by omega))]
      exact hag y hy
    · show μ' (tab+c) = _
      rw [hs2 _ (by omega)]
      by_cases hcj : c = j
      · subst hcj; simp [hOp]
      · rw [Function.update_of_ne (by omega), hout _ (Or.inl (by omega))]
        exact htab c (by omega)
    · by_cases hcj : c = j
      · subst hcj; exact h2 (Set.mem_insert _ _)
      · exact h2 (Set.subset_insert _ _ (hsub' (hlive c (by omega))))
    · exact h3
    · exact hsub.trans (hsub'.trans hsub2)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aFillTopDrvG` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: the main loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

/-- The time of one round. -/
def h2q3kftRound (c1 c2 c3 nR L : ℕ) : ℕ := h2q3kftWordTime c1 c2 c3 nR L+100*(L+1)+60

theorem h2q3kft_main {lim : Limits} {P : Program} {d : ℕ} {ps : PlanStage} {c1 c2 c3 : ℕ}
    {A : H2Q3K1a2Addr} {b : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {bb : ℕ} {hb : bb < plan.shiftsL.length*plan.shiftsR.length}
    {z : Fin (h2QReqs x hp)} {right : Bool} {μ1 : ℕ → ℤ} {r1 : Set ℤ}
    {oc lc tb tab wk st out pw rg nR cnt : ℕ} {side : ℕ} (hside : side = if right then 1 else 0)
    {E : H2q3kftMainEnv lim P d ps c1 c2 c3 A b hn source plan bb hb z right μ1 r1 oc lc tb tab wk
      st out pw rg nR cnt}
    {σ : State} {r : Set ℤ}
    (hstart : H2q3kftInv side E 0 {σ with loc := Function.update σ.loc 24 0} r) {T : ℕ}
    (hT : 12^(mid x hp+outer x hp)*(h2q3kftRound c1 c2 c3 nR (mid x hp+outer x hp)+8)+6 ≤ T) :
    IEnds lim P d (Stmt.for 24 (v 20)
      (.call (b+3) ([4, 6, 17, 18, 15, 10, 12, 16, 22, 2, 3].map v) 25 ;;
        (.store (v 13 +' v 24) (v 25) ;; .call (b+2) ([17, 5].map v) 26))) σ r T
      (fun σ' r' => H2q3kftInv side E (12^(mid x hp+outer x hp)) σ' r') := by
  have f3 := E.o_tw
  have f4 := E.o_wp
  have f5 := E.o_pw
  have f6 := E.o_rg
  have f7 := E.o_st
  have f8 := E.s_out
  have hc12 := E.c12
  refine IEnds.for (fun j σ' r' => H2q3kftInv side E j σ' r') (12^(mid x hp+outer x hp))
    (h2q3kftRound c1 c2 c3 nR (mid x hp+outer x hp)) hstart ?_ (fun σ' r' _ hI => hI) ?_ ?_ ?_
  · intro j σ' r' hj hσ hI
    exact (h2q3kft_round hside hj hσ hI).mono (by unfold h2q3kftRound; omega) (fun _ _ h => h)
  · intro j σ' r' hj hσ hI
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h20, -⟩ := h2q3kft_reg hI
    refine ⟨trivial, ?_, trivial⟩
    simpa [Expr.val] using h20
  · refine le_trans (by exact_mod_cast (by omega : 12^(mid x hp+outer x hp) ≤ lim.space))
      E.std.space_le
  · refine le_trans ?_ hT
    simp [Expr.cost]
    nlinarith

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aFillTopDrvH` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: the prefix and the `12^L` loop (stage A)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

/-- The body of the power loop. -/
def h2q3kftPowBody : List Sm := [.set 20 (v 20 *' k 12)]

/-- The registers fixed by the prefix and the power loop. -/
def h2q3kftRegsA : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20]

/-- Their values (`L = ceil M`). -/
def h2q3kftRA (r₀ z side oc M cnt L : ℕ) : ℕ → ℕ
  | 0 => r₀ | 1 => z | 2 => side | 3 => oc | 4 => M | 5 => L | 6 => L-M | 7 => L+L
  | 10 => h2q3k1ltLc oc L | 11 => cnt | 12 => h2q3kftTbN oc L cnt | 13 => h2q3kftTabN oc L cnt
  | 14 => h2q3k1ltW oc L cnt | 15 => h2q3k1ltW oc L cnt+5 | 16 => h2q3k1ltW oc L cnt+5+L+1
  | 17 => h2q3k1ltW oc L cnt+(654+325*L) | 18 => h2q3k1ltW oc L cnt+(654+325*L)+(L+L)
  | 20 => 12^L | _ => 0

theorem h2q3kft_pow_run (b : ℕ) (s : SlSt) :
    smRun (h2q3kftE b) h2q3kftPowBody s = ⟨Function.update s.ρ 20 (s.ρ 20 * 12), s.μ, s.r⟩ := by
  simp [h2q3kftPowBody, smRun, Sm.step, slEv]

theorem h2q3kft_pow_iter (b : ℕ) (s0 : SlSt) (j : ℕ) :
    (smIter (h2q3kftE b) h2q3kftPowBody 21 s0 j).ρ 20 = s0.ρ 20 * 12^j ∧
    (smIter (h2q3kftE b) h2q3kftPowBody 21 s0 j).ρ 21 = j ∧
    (∀ y, y ≠ 20 → y ≠ 21 → (smIter (h2q3kftE b) h2q3kftPowBody 21 s0 j).ρ y = s0.ρ y) ∧
    (smIter (h2q3kftE b) h2q3kftPowBody 21 s0 j).μ = s0.μ ∧
    (smIter (h2q3kftE b) h2q3kftPowBody 21 s0 j).r = s0.r := by
  induction j with
  | zero => simp [smIter, Function.update_apply]; intro y h1 h2 h3; exact absurd h3 h2
  | succ j ih =>
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih
    have e : smIter (h2q3kftE b) h2q3kftPowBody 21 s0 (j+1) =
        ⟨Function.update (Function.update (smIter (h2q3kftE b) h2q3kftPowBody 21 s0 j).ρ 20
          ((smIter (h2q3kftE b) h2q3kftPowBody 21 s0 j).ρ 20 * 12)) 21 (j+1),
          (smIter (h2q3kftE b) h2q3kftPowBody 21 s0 j).μ,
          (smIter (h2q3kftE b) h2q3kftPowBody 21 s0 j).r⟩ := by
      simp only [smIter, h2q3kft_pow_run]
    rw [e]
    refine ⟨?_, ?_, fun y h1 h2 => ?_, i4, i5⟩
    · simp [Function.update_apply, i1, pow_succ, mul_assoc]
    · simp
    · simp [Function.update_apply, h1, h2, i3 y h1 h2]

theorem h2q3kft_stageA {lim : Limits} {P : Program} {d : ℕ} (b r₀ z side oc M cnt L : ℕ)
    (μ : ℕ → ℤ) (r : Set ℤ) (hStd : Std lim) (hd : d < lim.depth) (hL : L = h2q3k1ltCeil M)
    (hw : ((2^(20*L+16) : ℕ) : ℤ) ≤ lim.word) (hM : μ (r₀+7) = M) (hc : μ (r₀+6) = cnt)
    (hr7 : ((r₀+7 : ℕ) : ℤ) ∈ r) (hr6 : ((r₀+6 : ℕ) : ℤ) ∈ r) (hs7 : r₀+7 < lim.space)
    (hs6 : r₀+6 < lim.space)
    (hRoom : h2q3k1ltW oc L cnt+(654+325*L)+(L+L)+5 ≤ lim.space)
    (h1 : P[b+1]? = some pcCeilBody) (h12 : 12^L ≤ lim.space) {REST : Stmt} {T2 : ℕ}
    {Qf : State → Set ℤ → Prop}
    (hrest : ∀ σ' r', σ'.mem = μ → r ⊆ r' →
      (∀ y ∈ h2q3kftRegsA, σ'.loc y = ((h2q3kftRA r₀ z side oc M cnt L y : ℕ) : ℤ)) →
      IEnds lim P d REST σ' r' T2 Qf) :
    IEnds lim P d (smStmt (h2q3kftPre b) ;; (Stmt.for 21 (v 5) (smStmt h2q3kftPowBody) ;; REST))
      (m3init [r₀, z, side, oc] μ r).σ r (500+30*L+T2) Qf := by
  have hB := hStd.space_le
  have hok := h2q3kft_pre_ok (lim := lim) (P := P) (d := d) b r₀ z side oc M cnt L μ r hStd hd hL hw
    hM hc hr7 hr6 hs7 hs6 hRoom h1
  have hc1 := h2q3kft_pre_cost b r₀ z side oc M cnt L μ r hL hM hc
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p10, p11, p12, p13, p14, p15, p16, p17, p18, p20, pm, pr⟩ :=
    h2q3kft_pre_run b r₀ z side oc M cnt μ r hM hc
  rw [← hL] at p5 p6 p7 p10 p12 p13 p14 p15 p16 p17 p18
  set s1 := smRun (h2q3kftE b) (h2q3kftPre b) (m3init [r₀, z, side, oc] μ r) with hs1
  have hLM : M ≤ L := by rw [hL]; unfold h2q3k1ltCeil; omega
  have hL12 : L ≤ 12^L := le_trans (Nat.lt_two_pow_self (n := L)).le
    (Nat.pow_le_pow_left (by norm_num) _)
  have hlt : ∀ j, j < L → 12 ≤ lim.space := fun j hj =>
    le_trans (by simpa using Nat.pow_le_pow_right (show 0 < 12 by norm_num) (show 1 ≤ L by omega)) h12
  have h12' : ∀ j, j < L → 12 ≤ 12^L := fun j hj => by
    simpa using Nat.pow_le_pow_right (show 0 < 12 by norm_num) (show 1 ≤ L by omega)
  refine IEnds.seq _ (smIEnds (h2q3kftE b) hB _ _ _ (Set.Subset.refl _) hok) ?_ (by omega)
  rintro σ1 r1 ⟨rfl, hr1⟩
  have fi := h2q3kft_pow_iter b s1
  have hF := smFor_iends (lim := lim) (P := P) (d := d) (B := lim.space) (h2q3kftE b) hB 21 (v 5) L
    h2q3kftPowBody s1 r1 hr1 (by simp [h2q3kftPowBody, Sm.dest]) ?_ ?_ ?_
  rotate_left
  · intro j hj
    refine ⟨trivial, ?_⟩
    rw [slEv, (fi j).2.2.1 5 (by norm_num) (by norm_num), p5]
  · intro j hj
    have e20 : (smIter (h2q3kftE b) h2q3kftPowBody 21 s1 j).ρ 20 = 12^j := by
      rw [(fi j).1, p20, one_mul]
    simp only [smOk, h2q3kftPowBody, Sm.ok, slRok, slEv, and_true] at e20 ⊢
    rw [e20]
    refine ⟨trivial, le_trans (h12' j hj) h12, ?_⟩
    calc 12^j * 12 = 12^(j+1) := by ring
      _ ≤ 12^L := Nat.pow_le_pow_right (by norm_num) hj
      _ ≤ lim.space := h12
  · exact le_trans (by exact_mod_cast hL12.trans h12) hB
  refine IEnds.seq (100+20*L) (Q₁ := fun σ' r' =>
    σ' = (smIter (h2q3kftE b) h2q3kftPowBody 21 s1 L).σ ∧
      (smIter (h2q3kftE b) h2q3kftPowBody 21 s1 L).r ⊆ r') (hF.mono ?_ (fun _ _ h => h)) ?_ (by omega)
  · simp [smCost, Sm.cost, Expr.cost, h2q3kftPowBody, Finset.sum_const]
    omega
  rintro σ' r' ⟨rfl, hr'⟩
  refine (hrest _ r' ?_ ?_ ?_).mono (by omega) (fun _ _ h => h)
  · simp [SlSt.σ, (fi L).2.2.2.1, pm]
  · rw [← pr]
    exact ((fi L).2.2.2.2).symm ▸ hr'
  · intro y hy
    simp only [h2q3kftRegsA, List.mem_cons, List.not_mem_nil, or_false] at hy
    show (((smIter (h2q3kftE b) h2q3kftPowBody 21 s1 L).ρ y : ℕ) : ℤ) = _
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (rw [(fi L).1, p20]; simp [h2q3kftRA])
      | (rw [(fi L).2.2.1 _ (by norm_num) (by norm_num)]
         simp [h2q3kftRA, p0, p1, p2, p3, p4, p5, p6, p7, p10, p11, p12, p13, p14, p15, p16, p17, p18])

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aFillTopDrvI` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: the zero loop (stage D)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

/-- The zero loop writes `0` to `st … st+n-1`, and changes nothing else but the counter. -/
theorem h2q3kft_zero {lim : Limits} {P : Program} {d : ℕ} {st n : ℕ} {σ : State} {r : Set ℤ}
    (hStd : Std lim) (hroom : st+n ≤ lim.space) (l17 : σ.loc 17 = (st : ℤ))
    (l7 : σ.loc 7 = (n : ℤ)) :
    IEnds lim P d (Stmt.for 23 (v 7) (smStmt [.st (v 17 +' v 23) (k 0)])) σ r (20*n+10)
      (fun σ' r' => (∀ y, y ≠ 23 → σ'.loc y = σ.loc y) ∧
        (∀ y, st ≤ y → y < st+n → σ'.mem y = 0) ∧
        (∀ y, ¬ (st ≤ y ∧ y < st+n) → σ'.mem y = σ.mem y) ∧
        (∀ i < n, ((st+i : ℕ) : ℤ) ∈ r') ∧ r ⊆ r') := by
  have hB := hStd.space_le
  have hc100 := hStd.const_le
  refine IEnds.for (fun j σ' r' => (∀ y, y ≠ 23 → σ'.loc y = σ.loc y) ∧
      (∀ y, st ≤ y → y < st+j → σ'.mem y = 0) ∧
      (∀ y, ¬ (st ≤ y ∧ y < st+j) → σ'.mem y = σ.mem y) ∧
      (∀ i < j, ((st+i : ℕ) : ℤ) ∈ r') ∧ r ⊆ r') n 10 ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨fun y hy => by simp [Function.update_apply, hy], fun y h1 h2 => by omega,
      fun y _ => rfl, fun i hi => by omega, Set.Subset.refl _⟩
  · rintro j σ' r' hj hσj ⟨h1, h2, h3, h4, h5⟩
    have l17' : σ'.loc 17 = (st : ℤ) := by rw [h1 17 (by norm_num), l17]
    have hle : (((st+j : ℕ)) : ℤ) ≤ lim.word :=
      le_trans (by exact_mod_cast (by omega : st+j ≤ lim.space)) hB
    have hadd := ESR.addN (lim := lim) (σ := σ') (r := r') (ESR.var (z := ((st : ℕ) : ℤ)) l17')
      (ESR.var (z := ((j : ℕ) : ℤ)) hσj) hle
    have hk : ESR lim σ' r' (k 0) ((0 : ℕ) : ℤ) := ESR.const (by simp; omega)
    refine IEnds.seq 10 (Q₁ := fun σ1 r1 => σ1 = {σ' with mem := Function.update σ'.mem (st+j) 0} ∧
        r1 = insert ((st+j : ℕ) : ℤ) r')
      (IEnds.store (a := v 17 +' v 23) (e := k 0) hadd.1 hk.1
        ⟨by rw [hadd.2.1]; exact Int.natCast_nonneg _, by rw [hadd.2.1]; exact_mod_cast (by omega : st+j < lim.space)⟩
        hadd.2.2 hk.2.2 (by simp [Expr.cost]) ?_) ?_ (by omega)
    · rw [hadd.2.1, hk.2.1]
      refine ⟨?_, rfl⟩
      simp
    rintro σ1 r1 ⟨rfl, rfl⟩
    refine IEnds.skip ⟨hσj, ?_, ?_, ?_, ?_, ?_⟩
    · intro y hy; dsimp only; rw [Function.update_of_ne hy]; exact h1 y hy
    · intro y hy1 hy2
      dsimp only
      by_cases hyj : y = st+j
      · subst hyj; simp
      · rw [Function.update_of_ne hyj]; exact h2 y hy1 (by omega)
    · intro y hy
      dsimp only
      rw [Function.update_of_ne (by omega)]; exact h3 y (by omega)
    · intro i hi
      by_cases hij : i = j
      · subst hij; exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (h4 i (by omega))
    · exact h5.trans (Set.subset_insert _ _)
  · rintro σ' r' hc ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, h4, h5⟩
  · rintro j σ' r' hj hc ⟨h1, -⟩
    have : σ'.loc 7 = (n : ℤ) := by rw [h1 7 (by norm_num), l7]
    exact ⟨trivial, by simpa [Expr.val] using this, trivial⟩
  · exact le_trans (by exact_mod_cast (by omega : n ≤ lim.space)) hB
  · simp [Expr.cost]; omega

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aFillTopDrvJ` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: the suffix (zero loop, then the main loop)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

/-- The main loop of the driver, as in `H2q3kftTopBody`. -/
def h2q3kftMainStmt (b : ℕ) : Stmt :=
  Stmt.for 24 (v 20)
    (.call (b+3) ([4, 6, 17, 18, 15, 10, 12, 16, 22, 2, 3].map v) 25 ;;
      (.store (v 13 +' v 24) (v 25) ;; .call (b+2) ([17, 5].map v) 26))

set_option maxHeartbeats 4000000 in
theorem h2q3kft_suffix {lim : Limits} {P : Program} {d : ℕ} {ps : PlanStage} {c1 c2 c3 : ℕ}
    {A : H2Q3K1a2Addr} {b : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {bb : ℕ} {hb : bb < plan.shiftsL.length*plan.shiftsR.length}
    {z : Fin (h2QReqs x hp)} {right : Bool} {μ1 : ℕ → ℤ} {r1 : Set ℤ}
    {oc lc tb tab wk st out pw rg nR cnt : ℕ} {side : ℕ} (hside : side = if right then 1 else 0)
    (E : H2q3kftMainEnv lim P d ps c1 c2 c3 A b hn source plan bb hb z right μ1 r1 oc lc tb tab wk
      st out pw rg nR cnt)
    {σ : State} {r : Set ℤ}
    (hreg : ∀ y ∈ h2q3kftRegIdx, σ.loc y = ((h2q3kftRV side (mid x hp) (outer x hp) lc tb tab st
      out pw rg (12^(mid x hp+outer x hp)) nR oc y : ℕ) : ℤ))
    (l7 : σ.loc 7 = (((mid x hp+outer x hp)+(mid x hp+outer x hp) : ℕ) : ℤ)) (hmem : σ.mem = μ1)
    (hr : r1 ⊆ r) {T : ℕ}
    (hT : 20*((mid x hp+outer x hp)+(mid x hp+outer x hp))+10 +
      (12^(mid x hp+outer x hp)*(h2q3kftRound c1 c2 c3 nR (mid x hp+outer x hp)+8)+6) ≤ T) :
    IEnds lim P d
      (Stmt.for 23 (v 7) (smStmt [.st (v 17 +' v 23) (k 0)]) ;; (h2q3kftMainStmt b ;; .skip)) σ r T
      (fun σ' r' => H2q3kftInv side E (12^(mid x hp+outer x hp)) σ' r') := by
  have f7 := E.o_st
  have f8 := E.s_out
  have l17 : σ.loc 17 = (st : ℤ) := by
    have := hreg 17 (by simp [h2q3kftRegIdx]); simpa [h2q3kftRV] using this
  refine IEnds.seq _ (h2q3kft_zero (lim := lim) (P := P) (d := d) (st := st)
    (n := (mid x hp+outer x hp)+(mid x hp+outer x hp)) E.std (by omega) l17 l7) ?_ (by omega)
  rintro σ1 r1' ⟨h1, h2, h3, h4, h5⟩
  refine IEnds.seq _ (h2q3kft_main (E := E) hside (σ := σ1) (r := r1') ?_ (le_refl _)) ?_ (by omega)
  · refine ⟨fun y hy => ?_, fun y hy => ?_, fun c hc => absurd hc (by omega),
      fun c hc => absurd hc (by omega), ?_, hr.trans h5⟩
    · have hy' : y ≠ 23 ∧ y ≠ 24 := by simp [h2q3kftRegIdx] at hy; omega
      simp only [Function.update_apply, hy'.2, ite_false]
      rw [h1 y hy'.1]; exact hreg y hy
    · have : y < st := by omega
      show σ1.mem y = μ1 y
      rw [h3 y (by omega), hmem]
    · rw [h2q3kft_wordAt_iff]
      refine ⟨fun i hi => ?_, fun i hi0 hi1 => ?_⟩
      · show σ1.mem (st+i) = _
        rw [h2 (st+i) (by omega) (by omega)]
        simp [h2q3kftDig]
      · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hi0
        have := h4 i (by have h := hi1; push_cast at h; omega)
        simpa using this
  · intro σ2 r2 hQ
    exact IEnds.skip hQ

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aFillTopDrvK` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: the entry context after `prep`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

theorem h2q3kft_ent_mk {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {z : Fin (h2QReqs x hp)} {right : Bool}
    {μ0 μ1 : ℕ → ℤ} {r0 r1 : Set ℤ} {oc lc tb pw rg nR pr : ℕ}
    (hLoc : H2Q3K1aLocAt μ0 r0 (mid x hp) (outer x hp) lc)
    (hBand : H2Q3K1aBandAt μ0 r0 (h2q3k1aBand hn source plan b hb z right) tb)
    (hrun : μ0 (oc+1) = h2q3k1aRun z) (hrl : ((oc+1 : ℕ) : ℤ) ∈ r0)
    (hag : ∀ y, y < pr → μ1 y = μ0 y) (hsub : r0 ⊆ r1)
    (o_lc : lc+((mid x hp+outer x hp)*(mid x hp+outer x hp)+2^(mid x hp+outer x hp)) ≤ pr)
    (o_tb : tb+8^(mid x hp+outer x hp) ≤ pr) (o_oc : oc+2 ≤ pr)
    (hpw : Seg μ1 pw (powList 2 (mid x hp+outer x hp+1)))
    (hpd : oracleLightDenseSpan r1 pw (mid x hp+outer x hp+1))
    (hrows : H2Q3K1a2RowsAt μ1 r1 (mid x hp+outer x hp) nR rg plan.sites
      (if right then plan.capR else plan.capL) (if right then plan.capL else plan.capR)) :
    H2q3kftEnt lim hn source plan b hb z right μ1 r1 oc lc tb pw rg nR := by
  have mono : ∀ {a n : ℤ}, oracleLightDenseSpan r0 a n → oracleLightDenseSpan r1 a n :=
    fun h => h2q3kft_dense_mono h hsub
  refine ⟨hpw, hpd, hrows, ?_, ?_, ?_, hsub hrl⟩
  · obtain ⟨hG, hX, hQ, hd⟩ := hLoc
    refine ⟨fun i j => ?_, fun i j => ?_, fun Q => ?_, mono hd⟩
    · have h1' := h2q3kft_idx_lt i.2 j.2
      have h2' : mid x hp*(mid x hp+outer x hp) ≤ (mid x hp+outer x hp)*(mid x hp+outer x hp) :=
        Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      have : lc+i.val*(mid x hp+outer x hp)+j.val < pr := by
        calc lc+i.val*(mid x hp+outer x hp)+j.val = lc+(i.val*(mid x hp+outer x hp)+j.val) := by ring
          _ < lc+mid x hp*(mid x hp+outer x hp) := Nat.add_lt_add_left h1' lc
          _ ≤ pr := le_trans (Nat.add_le_add_left (le_trans h2' (Nat.le_add_right _ _)) lc) o_lc
      exact (hag _ this).trans (hG i j)
    · have h1' := h2q3kft_idx_lt (a := outer x hp) (c := mid x hp+outer x hp) i.2 j.2
      have e2 : (mid x hp+outer x hp)*(mid x hp+outer x hp) =
          mid x hp*(mid x hp+outer x hp)+outer x hp*(mid x hp+outer x hp) := by ring
      have key : lc+(mid x hp+i.val)*(mid x hp+outer x hp)+j.val < pr := by
        calc lc+(mid x hp+i.val)*(mid x hp+outer x hp)+j.val =
              lc+mid x hp*(mid x hp+outer x hp)+(i.val*(mid x hp+outer x hp)+j.val) := by ring
          _ < lc+mid x hp*(mid x hp+outer x hp)+outer x hp*(mid x hp+outer x hp) :=
              Nat.add_lt_add_left h1' _
          _ ≤ pr := by
              rw [Nat.add_assoc, ← e2]
              exact le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) lc) o_lc
      exact (hag _ key).trans (hX i j)
    · have := h2q3k1ab_mask_lt Q.1
      have key : lc+(mid x hp+outer x hp)*(mid x hp+outer x hp)+h2q3k1aMask Q.1 < pr := by
        have := Nat.add_lt_add_left this ((mid x hp+outer x hp)*(mid x hp+outer x hp))
        have h3 : lc+((mid x hp+outer x hp)*(mid x hp+outer x hp)+h2q3k1aMask Q.1) <
            lc+((mid x hp+outer x hp)*(mid x hp+outer x hp)+2^(mid x hp+outer x hp)) :=
          Nat.add_lt_add_left this lc
        rw [Nat.add_assoc]
        exact lt_of_lt_of_le h3 o_lc
      exact (hag _ key).trans (hQ Q)
  · refine ⟨fun Q n f hh => ?_, mono hBand.2⟩
    have := h2q3kft_cell_lt Q n f hh
    exact (hag _ (by omega)).trans (hBand.1 Q n f hh)
  · exact (hag _ (by omega)).trans hrun

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aFillTopDrvL` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: the `prep` call and the load of `nR` (stages B, C)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

theorem h2q3kft_prepcall {lim : Limits} {P : Program} {d : ℕ} {Q : H2MDictReq} {ps : PlanStage}
    {c4 : ℕ} {A : H2Q3K1a2Addr} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {bb : ℕ} {hb : bb < plan.shiftsL.length*plan.shiftsR.length}
    {mem₀ mem : ℕ → ℤ} {live₀ r : Set ℤ} {o : H2Q3KObj x hp} {oc pr : ℕ} {right : Bool}
    (σ : State) (hPrep : H2Q3K1a2FPrepSpec Q ps c4 A P)
    (hPre : H2Q3K1a2Pre Q ps lim hn source plan bb hb mem₀ mem live₀ r o oc)
    (hd : d+9 ≤ lim.depth) (hWk : h2q3k1aWk oc (h2QSites x hp) o.D.count ≤ pr)
    (hRm : pr+h2q3k1a2FLen (mid x hp+outer x hp) ps.pairC ≤ oc+h2Q3KColWs o.D)
    (hσm : σ.mem = mem) (l0 : σ.loc 0 = (o.r₀ : ℤ)) (l2 : σ.loc 2 = (if right then 1 else 0 : ℤ))
    (l14 : σ.loc 14 = (pr : ℤ)) :
    IEnds lim P d (.call A.a4 [v 0, v 2, v 14] 19) σ r (c4*(h2QSites x hp+1)^2+10)
      (fun σ' r' => (∀ y, y ≠ 19 → σ'.loc y = σ.loc y) ∧
        (∀ y, Outside pr (h2q3k1a2FLen (mid x hp+outer x hp) ps.pairC) y → σ'.mem y = mem y) ∧
        r ⊆ r' ∧ H2Q3K1a2FCtxAt plan right σ'.mem r' pr) := by
  subst hσm
  have hsp := hPrep lim (d+1) hn source plan bb hb mem₀ σ.mem live₀ r o oc pr right hPre (by omega)
    hWk hRm
  refine IEnds.call (x := 19) (vals := [(o.r₀ : ℤ), (if right then 1 else 0 : ℤ), (pr : ℤ)])
    hsp ?_ ?_ ?_ (by omega) ?_ ?_
  · intro e he; simp at he; rcases he with rfl | rfl | rfl <;> trivial
  · simp [Expr.val, l0, l2, l14]
  · intro e he; simp at he; rcases he with rfl | rfl | rfl <;> trivial
  · simp [Expr.cost]; omega
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    refine ⟨fun y hy => ?_, ?_, h2, h3⟩
    · simp [Function.update_apply, hy]
    · exact h1

theorem h2q3kft_ldnR {lim : Limits} {P : Program} {d : ℕ} {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} {plan : Plan x hp} {right : Bool} {pr nR : ℕ} {σ : State} {r : Set ℤ}
    (hStd : Std lim) (hsp : pr+5 ≤ lim.space)
    (hseg : Seg σ.mem pr [(mid x hp : ℤ),(outer x hp : ℤ),(nR : ℤ),
      ((pr+5+(mid x hp+outer x hp+1) : ℕ) : ℤ),((pr+5 : ℕ) : ℤ)])
    (hdn : oracleLightDenseSpan r pr 5) (l14 : σ.loc 14 = (pr : ℤ)) :
    IEnds lim P d (smStmt [.ld 22 (v 14 +' k 2)]) σ r 10
      (fun σ' r' => σ'.loc 22 = (nR : ℤ) ∧ (∀ y, y ≠ 22 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧
        r' = r) := by
  have hB := hStd.space_le
  have hle : ((pr+2 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : pr+2 ≤ lim.space)) hB
  have hadd := ESR.addN (lim := lim) (σ := σ) (r := r) (ESR.var (z := ((pr : ℕ) : ℤ)) l14)
    (ESR.const (n := 2) (by have := hStd.const_le; omega) : ESR lim σ r (k 2) ((2 : ℕ) : ℤ)) hle
  have hm : σ.mem (pr+2) = (nR : ℤ) := by simpa using hseg 2 (by simp)
  have hl : ((pr+2 : ℕ) : ℤ) ∈ r := by simpa using hdn 2 (by norm_num) (by norm_num)
  have hld := ESR.load hadd (by omega) hm hl
  refine IEnds.seq 8 (Q₁ := fun σ' r' => σ' = {σ with loc := Function.update σ.loc 22 (nR : ℤ)} ∧ r' = r)
    (IEnds.set (x := 22) (e := M (v 14 +' k 2)) hld.1 hld.2.2 (by simp [Expr.cost]) ?_) ?_ (by omega)
  · rw [hld.2.1]; exact ⟨rfl, rfl⟩
  · rintro σ1 r1 ⟨rfl, rfl⟩
    exact IEnds.skip ⟨by simp, fun y hy => by simp [Function.update_apply, hy], rfl, rfl⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aFillTopDrvM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: layout arithmetic
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

/-- The driver's work extent fits the work area. -/
theorem h2q3kft_room (oc L cnt : ℕ) :
    h2q3k1ltW oc L cnt+(654+325*L)+(L+L)+5 ≤
      oc+(64*(cnt+1)*(L+L+8)^2+4096*(L+L+8)^2) := by
  unfold h2q3k1ltW h2q3k1ltLc
  have e1 : (L+L+8)*(L+L+8) = (L+L+8)^2 := by ring
  have e2 : (L+L)*(L+L) ≤ (L+L+8)^2 := by nlinarith
  have e3 : 64+32*L ≤ (L+L+8)^2 := by nlinarith
  have e4 : 64*(cnt+1)*(L+L+8)^2 = 64*(cnt*(L+L+8)^2)+64*(L+L+8)^2 := by ring
  have e5 : cnt*64 ≤ cnt*(L+L+8)^2 := Nat.mul_le_mul_left _ (by nlinarith)
  rw [e1, e4]
  generalize (L+L+8)^2 = B at *
  generalize cnt*B = G at *
  generalize (L+L)*(L+L) = H at *
  omega

theorem h2q3kft_lay_lc (oc L cnt : ℕ) (hc : 2^L ≤ cnt) :
    h2q3k1ltLc oc L+(L*L+2^L) ≤ h2q3kftTabN oc L cnt := by
  unfold h2q3kftTabN h2q3kftTbN
  have : L*L ≤ (L+L)*(L+L) := Nat.mul_le_mul (by omega) (by omega)
  omega

theorem h2q3kft_lay_tb (oc L cnt : ℕ) (hc : 8^L ≤ cnt) :
    h2q3kftTbN oc L cnt+8^L ≤ h2q3kftTabN oc L cnt := by
  unfold h2q3kftTabN; omega

theorem h2q3kft_lay_oc (oc L cnt : ℕ) : oc+2 ≤ h2q3kftTabN oc L cnt := by
  unfold h2q3kftTabN h2q3kftTbN h2q3k1ltLc
  have : 64 ≤ 16*((L+L+8)*(L+L+8)) := by nlinarith
  omega

theorem h2q3kft_lay_rg (W L nR : ℕ) (h : nR ≤ 324) :
    W+5+L+1+nR*(L+2) ≤ W+(654+325*L) := by
  have := Nat.mul_le_mul_right (L+2) h
  omega

theorem h2q3kft_lay_flen (W L pc : ℕ) (h : pc ≤ 324) :
    W+h2q3k1a2FLen L pc ≤ W+(654+325*L) := by
  unfold h2q3k1a2FLen
  have := Nat.mul_le_mul_right (L+2) h
  omega

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aFillTopDrvN` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: the time bound
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

/-- The time of one run of the driver. -/
def h2q3kftTotal (c1 c2 c3 c4 L nR : ℕ) : ℕ :=
  500+30*L + ((c4*(L+L+1)^2+10) + (10 + (20*(L+L)+10 +
    (12^L*(h2q3kftRound c1 c2 c3 nR L+8)+6))))

theorem h2q3kft_time_le (c1 c2 c3 c4 L nR cnt : ℕ) (hnR : nR ≤ 324) (hc : 12^L ≤ cnt) :
    h2q3kftTotal c1 c2 c3 c4 L nR ≤ 2000000*(c1+c2+c3+c4+1)*((cnt+1)*(L+L+1)^4) := by
  have h1 : (L+1)^2 ≤ (L+L+1)^4 := by
    calc (L+1)^2 ≤ (L+L+1)^2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (L+L+1)^4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h2 : (L+L+1)^2 ≤ (L+L+1)^4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : L+1 ≤ (L+L+1)^4 := le_trans (by nlinarith) h1
  generalize (L+L+1)^4 = a at *
  have hr : h2q3kftRound c1 c2 c3 nR L + 8 ≤ (1000000*(c1+c2+c3+c4+1))*a := by
    unfold h2q3kftRound h2q3kftWordTime
    have h5 : (nR+1)*(L+1)^2 ≤ 325*a := Nat.mul_le_mul (by omega) h1
    have h6 := Nat.mul_le_mul_left (2000+c1+3*c2+c3) h5
    have h7 : (325*(2000+c1+3*c2+c3)+168) ≤ 1000000*(c1+c2+c3+c4+1) := by omega
    have h8 := Nat.mul_le_mul_right a h7
    have h9 : (325*(2000+c1+3*c2+c3)+168)*a = (2000+c1+3*c2+c3)*(325*a)+168*a := by ring
    omega
  have h10 := Nat.mul_le_mul hc hr
  have h11 : c4*(L+L+1)^2 ≤ c4*a := Nat.mul_le_mul_left _ h2
  have h12 : c4*a ≤ (c1+c2+c3+c4+1)*a := Nat.mul_le_mul_right _ (by omega)
  unfold h2q3kftTotal
  have e1 : 2000000*(c1+c2+c3+c4+1)*((cnt+1)*a) =
      2000000*((c1+c2+c3+c4+1)*(cnt*a))+2000000*((c1+c2+c3+c4+1)*a) := by ring
  have e2 : cnt*((1000000*(c1+c2+c3+c4+1))*a) = 1000000*((c1+c2+c3+c4+1)*(cnt*a)) := by ring
  have e3 : (1000000*(c1+c2+c3+c4+1))*a = 1000000*((c1+c2+c3+c4+1)*a) := by ring
  have h14 : a ≤ (c1+c2+c3+c4+1)*a := by
    have := Nat.mul_le_mul_right a (show 1 ≤ c1+c2+c3+c4+1 by omega)
    simpa using this
  rw [e1]
  rw [e2] at h10
  generalize (c1+c2+c3+c4+1)*(cnt*a) = G at *
  generalize (c1+c2+c3+c4+1)*a = Z at *
  generalize c4*a = Y at *
  omega

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aFillTopDrvO` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: restriction and the conclusion from the invariant
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

/-- `IEnds` under restricted limits gives `IEnds` under `lim` with the upper frame. -/
theorem h2q3kft_iends_restrict {lim : Limits} {top : ℕ} (htop : top ≤ lim.space) {P : Program}
    {d : ℕ} {s : Stmt} {σ : State} {r : Set ℤ} {T : ℕ} {Q : State → Set ℤ → Prop}
    (h : IEnds (h2Q3KLim lim top) P d s σ r T Q) :
    IEnds lim P d s σ r T (fun σ' r' => Q σ' r' ∧ ∀ z, top ≤ z → σ'.mem z = σ.mem z) := by
  obtain ⟨σ', c, r', he, hc, hq⟩ := h
  obtain ⟨he', hup⟩ := h2Q3K_iexec_restrict htop he
  exact ⟨σ', c, r', he', hc, hq, hup⟩

/-- The conclusion of `fill` from the invariant at the end. -/
theorem h2q3kft_fin {lim : Limits} {P : Program} {d : ℕ} {ps : PlanStage} {c1 c2 c3 : ℕ}
    {A : H2Q3K1a2Addr} {b : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {bb : ℕ} {hb : bb < plan.shiftsL.length*plan.shiftsR.length}
    {z : Fin (h2QReqs x hp)} {right : Bool} {μ1 : ℕ → ℤ} {r1 : Set ℤ}
    {oc lc tb tab wk st out pw rg nR cnt : ℕ} {side : ℕ}
    (E : H2q3kftMainEnv lim P d ps c1 c2 c3 A b hn source plan bb hb z right μ1 r1 oc lc tb tab wk
      st out pw rg nR cnt)
    {σ : State} {r : Set ℤ} (hI : H2q3kftInv side E (12^(mid x hp+outer x hp)) σ r)
    {mem : ℕ → ℤ} {live : Set ℤ} {top pr : ℕ} (hag : ∀ y, y < pr → μ1 y = mem y)
    (hpr : wk ≤ pr) (hlv : live ⊆ r1) (hup : ∀ z, top ≤ z → σ.mem z = mem z) :
    (∀ y, Outside tab cnt y → (y < wk ∨ top ≤ y) → σ.mem y = mem y) ∧ live ⊆ r ∧
      oracleLightDenseSpan r tab ((12^(mid x hp+outer x hp) : ℕ) : ℤ) ∧
      ∀ u, σ.mem (tab+h2q3k1aIdx u) = h2Q3KOp hn source plan bb hb z right u := by
  obtain ⟨hreg, hag', htab, hlive, hw, hsub⟩ := hI
  have f3 := E.o_tw
  have f4 := E.o_wp
  have f5 := E.o_pw
  have f6 := E.o_rg
  refine ⟨fun y hy hy2 => ?_, hlv.trans hsub, fun i h0 h1 => ?_, fun u => ?_⟩
  · rcases hy2 with hy2 | hy2
    · have hy' : y < tab := by rcases hy with hy | hy <;> omega
      rw [hag' y (by omega), hag y (by omega)]
    · exact hup y hy2
  · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have := hlive i (by exact_mod_cast h1)
    simpa using this
  · obtain ⟨n, hn12, rfl⟩ := h2q3kft_word_surj (mid x hp+outer x hp) u
    rw [h2q3k1al_idx_word _ _ hn12]
    exact htab n hn12

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aFillTopDrvP` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: the rest of the body after the prefix (stages B to E)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

/-- The time after the prefix. -/
def h2q3kftRestT (c1 c2 c3 c4 L nR : ℕ) : ℕ :=
  (c4*(L+L+1)^2+10) + (10 + (20*(L+L)+10 + (12^L*(h2q3kftRound c1 c2 c3 nR L+8)+6)))

theorem h2q3kft_total_eq (c1 c2 c3 c4 L nR : ℕ) :
    h2q3kftTotal c1 c2 c3 c4 L nR = 500+30*L+h2q3kftRestT c1 c2 c3 c4 L nR := rfl

theorem h2q3kft_rest_mono (c1 c2 c3 c4 L nR : ℕ) (h : nR ≤ 324) :
    h2q3kftRestT c1 c2 c3 c4 L nR ≤ h2q3kftRestT c1 c2 c3 c4 L 324 := by
  unfold h2q3kftRestT h2q3kftRound h2q3kftWordTime
  have h1 : (nR+1)*(L+1)^2 ≤ (324+1)*(L+1)^2 := Nat.mul_le_mul_right _ (by omega)
  have h2 : (2000+c1+3*c2+c3)*((nR+1)*(L+1)^2) ≤ (2000+c1+3*c2+c3)*((324+1)*(L+1)^2) :=
    Nat.mul_le_mul_left _ h1
  have h3 : 12^L*((2000+c1+3*c2+c3)*((nR+1)*(L+1)^2)+100*(L+1)+60+8) ≤
      12^L*((2000+c1+3*c2+c3)*((324+1)*(L+1)^2)+100*(L+1)+60+8) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

/-- The output relation of `fill`. -/
def H2q3kftOut {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n) (source : ℕ → ℤ)
    (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (o : H2Q3KObj x hp) (z : Fin (h2QReqs x hp)) (right : Bool) (oc : ℕ) (mem : ℕ → ℤ)
    (live : Set ℤ) (μ' : ℕ → ℤ) (r' : Set ℤ) : Prop :=
  H2Q3K1aFrame mem μ' oc (h2QSites x hp) o.D.count (oc+h2Q3KColWs o.D)
      (h2q3k1aTab oc (h2QSites x hp) o.D.count) o.D.count ∧
    live ⊆ r' ∧
    oracleLightDenseSpan r' (h2q3k1aTab oc (h2QSites x hp) o.D.count)
      (12^(mid x hp+outer x hp)) ∧
    ∀ u, μ' (h2q3k1aTab oc (h2QSites x hp) o.D.count+h2q3k1aIdx u) =
      h2Q3KOp hn source plan b hb z right u

theorem h2q3kft_eTab {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (oc cnt : ℕ) :
    h2q3k1aTab oc (h2QSites x hp) cnt = h2q3kftTabN oc (mid x hp+outer x hp) cnt := by
  have hS : h2QSites x hp = 2*(mid x hp+outer x hp) := by simp only [h2QSites]; omega
  simp only [h2q3k1aTab, h2q3k1aTb, h2q3k1aLc, h2q3kftTabN, h2q3kftTbN, h2q3k1ltLc, hS]
  ring

theorem h2q3kft_eWk {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (oc cnt : ℕ) :
    h2q3k1aWk oc (h2QSites x hp) cnt = h2q3k1ltW oc (mid x hp+outer x hp) cnt := by
  have hS : h2QSites x hp = 2*(mid x hp+outer x hp) := by simp only [h2QSites]; omega
  simp only [h2q3k1aWk, h2q3k1aTab, h2q3k1aTb, h2q3k1aLc, h2q3k1ltW, h2q3k1ltLc, hS]
  ring

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aFillTopDrvQ` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: facts from the record
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

theorem h2q3kft_eLc {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (oc : ℕ) :
    h2q3k1aLc oc (h2QSites x hp) = h2q3k1ltLc oc (mid x hp+outer x hp) := by
  simp only [h2q3k1aLc, h2q3k1ltLc, h2QSites]; ring

theorem h2q3kft_eTb {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (oc cnt : ℕ) :
    h2q3k1aTb oc (h2QSites x hp) cnt = h2q3kftTbN oc (mid x hp+outer x hp) cnt := by
  simp only [h2q3k1aTb, h2q3kftTbN, h2q3kft_eLc, h2QSites]

/-- The numeric facts of the record used by the driver. -/
theorem h2q3kft_facts {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {bb : ℕ}
    {hb : bb < plan.shiftsL.length*plan.shiftsR.length} {mem₀ : ℕ → ℤ} {live₀ : Set ℤ}
    {o : H2Q3KObj x hp} (hRec : o.Rec Q ps lim hn source plan bb hb mem₀ live₀)
    (hW : ((h2Q3KW x : ℕ) : ℤ) ≤ lim.word) :
    mid x hp+outer x hp = h2q3k1ltCeil (mid x hp) ∧
    ((2^(20*(mid x hp+outer x hp)+16) : ℕ) : ℤ) ≤ lim.word ∧
    12^(mid x hp+outer x hp) ≤ o.D.count ∧
    mem₀ (o.r₀+7) = (mid x hp : ℤ) ∧ mem₀ (o.r₀+6) = (o.D.count : ℤ) ∧
    ((o.r₀+7 : ℕ) : ℤ) ∈ live₀ ∧ ((o.r₀+6 : ℕ) : ℤ) ∈ live₀ := by
  have hcnt12 := h2Q3KT_twelve_le_done hRec
  obtain ⟨-, hpn, hsx⟩ := h2q3kw_of_rec hRec
  have hS : h2QSites x hp = 2*(mid x hp+outer x hp) := by simp only [h2QSites]; omega
  have hseg := hRec.1
  have hden := hRec.2.1
  refine ⟨h2q3k1lt_uniq (pcCeil_facts (mid x hp) _ (pcW_eq x hp)).1, ?_, hcnt12,
    by simpa using hseg 7 (by simp), by simpa using hseg 6 (by simp), ?_, ?_⟩
  · have h1 := h2q3km_pow_le_W x hp hpn hsx 10 16 (by norm_num) (by norm_num)
    have e : 10*h2QSites x hp+16 = 20*(mid x hp+outer x hp)+16 := by omega
    rw [e] at h1
    exact le_trans (by exact_mod_cast h1) hW
  · simpa using hden 7 (by norm_num) (by norm_num)
  · simpa using hden 6 (by norm_num) (by norm_num)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aFillTopDrvR` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: the rest of the body (the prep call to the end)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

set_option maxHeartbeats 4000000 in
theorem h2q3kft_rest {lim : Limits} {P : Program} {d : ℕ} {Q : H2MDictReq} {ps : PlanStage}
    {c1 c2 c3 c4 : ℕ} {A : H2Q3K1a2Addr}
    (c2' : P[A.top+2]? = some h2q3kftIncBody)
    (c3' : P[A.top+3]? = some (h2q3kftWordBody A.a1 A.a2 A.a3))
    (hScan : H2Q3K1a2ScanSpec c1 A P) (hAddr : H2Q3K1a2AddrSpec c2 A P)
    (hCrop : H2Q3K1a2CropSpec c3 A P) (hPrep : H2Q3K1a2FPrepSpec Q ps c4 A P)
    (hpc : ps.pairC ≤ planPairC) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {bb : ℕ} {hb : bb < plan.shiftsL.length*plan.shiftsR.length}
    {mem₀ mem : ℕ → ℤ} {live₀ live : Set ℤ} {o : H2Q3KObj x hp} {z : Fin (h2QReqs x hp)}
    {right : Bool} {oc : ℕ}
    (hPre : H2Q3K1a2Pre Q ps lim hn source plan bb hb mem₀ mem live₀ live o oc)
    (hd20 : d+20 ≤ lim.depth)
    (hLoc : H2Q3K1aLocAt mem live (mid x hp) (outer x hp) (h2q3k1aLc oc (h2QSites x hp)))
    (hBand : H2Q3K1aBandAt mem live (h2q3k1aBand hn source plan bb hb z right)
      (h2q3k1aTb oc (h2QSites x hp) o.D.count))
    (hRun : mem (oc+1) = h2q3k1aRun z) (hRunL : ((oc+1 : ℕ) : ℤ) ∈ live)
    {σ : State} {r : Set ℤ} (hσm : σ.mem = mem) (hr : live ⊆ r)
    (hregs : ∀ y ∈ h2q3kftRegsA, σ.loc y = ((h2q3kftRA o.r₀ z.val (if right then 1 else 0) oc
      (mid x hp) o.D.count (mid x hp+outer x hp) y : ℕ) : ℤ)) :
    IEnds lim P d (.call A.a4 [v 0, v 2, v 14] 19 ;; (smStmt [.ld 22 (v 14 +' k 2)] ;;
      (Stmt.for 23 (v 7) (smStmt [.st (v 17 +' v 23) (k 0)]) ;; (h2q3kftMainStmt A.top ;; .skip))))
      σ r (h2q3kftRestT c1 c2 c3 c4 (mid x hp+outer x hp) 324)
      (fun σ' r' => H2q3kftOut hn source plan bb hb o z right oc mem live σ'.mem r') := by
  obtain ⟨hL, hwd, hcnt12, hM, hc, hr7, hr6⟩ := h2q3kft_facts hPre.1 hPre.2.2.2.2.1
  have hpf := h2q3k1af_prep_facts hPre.1
  obtain ⟨hRec, hStd, hfr, hsp, hW, hbelow, hlive0⟩ := hPre
  obtain ⟨-, hpn, hsx⟩ := h2q3kw_of_rec hRec
  have hS' : h2QSites x hp = (mid x hp+outer x hp)+(mid x hp+outer x hp) := by
    simp only [h2QSites]
  have hCW : h2Q3KColWs o.D = 64*(o.D.count+1)*(mid x hp+outer x hp+(mid x hp+outer x hp)+8)^2+
      4096*(mid x hp+outer x hp+(mid x hp+outer x hp)+8)^2 := rfl
  have hroom := h2q3kft_room oc (mid x hp+outer x hp) o.D.count
  rw [← hCW] at hroom
  have hc2 : 2^(mid x hp+outer x hp) ≤ o.D.count :=
    le_trans (Nat.pow_le_pow_left (by norm_num) _) hcnt12
  have hc8 : 8^(mid x hp+outer x hp) ≤ o.D.count :=
    le_trans (Nat.pow_le_pow_left (by norm_num) _) hcnt12
  have hpc324 : ps.pairC ≤ 324 := hpc
  have hr0 : o.r₀+10 ≤ o.fr₀ := hRec.2.2.2.1
  have hM' : mem (o.r₀+7) = (mid x hp : ℤ) := by rw [hbelow _ (by omega)]; exact hM
  have hDW := h2q3kft_lay_flen (h2q3k1ltW oc (mid x hp+outer x hp) o.D.count) (mid x hp+outer x hp) ps.pairC hpc324
  have hlc := h2q3kft_lay_lc oc (mid x hp+outer x hp) o.D.count hc2
  have htb := h2q3kft_lay_tb oc (mid x hp+outer x hp) o.D.count hc8
  have hoc := h2q3kft_lay_oc oc (mid x hp+outer x hp) o.D.count
  have hwk := h2q3kftWk_eq oc (mid x hp+outer x hp) o.D.count
  have l0 : σ.loc 0 = (o.r₀ : ℤ) := by simpa [h2q3kftRA] using hregs 0 (by simp [h2q3kftRegsA])
  have l2 : σ.loc 2 = (if right then 1 else 0 : ℤ) := by
    have := hregs 2 (by simp [h2q3kftRegsA]); simp [h2q3kftRA] at this; rw [this]
  have l14 : σ.loc 14 = (h2q3k1ltW oc (mid x hp+outer x hp) o.D.count : ℤ) := by
    simpa [h2q3kftRA] using hregs 14 (by simp [h2q3kftRegsA])
  have hPre2 : H2Q3K1a2Pre Q ps lim hn source plan bb hb mem₀ mem live₀ r o oc :=
    ⟨hRec, hStd, hfr, hsp, hW, hbelow, hlive0.trans hr⟩
  have hB := h2q3kft_prepcall (d := d) (σ := σ) hPrep hPre2 (by omega)
    (by rw [h2q3kft_eWk]) (by omega) hσm l0 l2 l14
  rw [hS'] at hB
  refine IEnds.seq (c4*((mid x hp+outer x hp)+(mid x hp+outer x hp)+1)^2+10) hB ?_
    (by unfold h2q3kftRestT; omega)
  rintro σ1 r1 ⟨hl1, hfr1, hsub1, hctx⟩
  obtain ⟨nR, hseg, hdn, hpws, hpwd, hreg, hrows⟩ := hctx
  have l14' : σ1.loc 14 = (h2q3k1ltW oc (mid x hp+outer x hp) o.D.count : ℤ) := by
    rw [hl1 14 (by norm_num), l14]
  refine IEnds.seq 10 (h2q3kft_ldnR (plan := plan) (right := right) (σ := σ1) (r := r1) hStd (by omega) hseg hdn l14') ?_
    (by unfold h2q3kftRestT; omega)
  rintro σ2 r2 ⟨l22, hl2, hm2, hr2⟩
  subst hr2
  obtain ⟨ctx, fb, stop, rc, rp, -, -, -, -, -, -, hreg', hrc, -⟩ := hpf
  have hnR : nR = rc := by
    have := congrArg Finset.card (hreg.symm.trans hreg'); simpa using this
  have hnR324 : nR ≤ 324 := by omega
  have hmono := h2q3kft_rest_mono c1 c2 c3 c4 (mid x hp+outer x hp) nR hnR324
  have hlive1 : live ⊆ r2 := hr.trans hsub1
  have hag : ∀ y, y < h2q3k1ltW oc (mid x hp+outer x hp) o.D.count → σ1.mem y = mem y :=
    fun y hy => hfr1 y (Or.inl hy)
  have hEnt := h2q3kft_ent_mk (lim := h2Q3KLim lim (oc+h2Q3KColWs o.D)) (μ0 := mem)
    (μ1 := σ1.mem) (r0 := live) (r1 := r2) (oc := oc) (nR := nR)
    (pr := h2q3k1ltW oc (mid x hp+outer x hp) o.D.count)
    (by rw [h2q3kft_eLc] at hLoc; exact hLoc) (by rw [h2q3kft_eTb] at hBand; exact hBand)
    hRun hRunL hag hlive1 (by omega) (by omega) (by omega) hpws hpwd hrows
  have hlimStd : Std (h2Q3KLim lim (oc+h2Q3KColWs o.D)) :=
    ⟨le_trans (by exact_mod_cast hsp) hStd.space_le, hStd.const_le⟩
  have hB64 : 64 ≤ (mid x hp+outer x hp+(mid x hp+outer x hp)+8)^2 := by nlinarith
  have hCW2 : 4096 ≤ h2Q3KColWs o.D := by
    rw [hCW]
    exact le_trans (Nat.le_mul_of_pos_right 4096 (by omega :
      0 < (mid x hp+outer x hp+(mid x hp+outer x hp)+8)^2)) (Nat.le_add_left _ _)
  have hE := H2q3kftMainEnv.mk (lim := h2Q3KLim lim (oc+h2Q3KColWs o.D)) (P := P) (d := d)
    (ps := ps) (c1 := c1) (c2 := c2) (c3 := c3) (A := A) (b := A.top) (hn := hn) (source := source)
    (plan := plan) (bb := bb) (hb := hb) (z := z) (right := right) (μ1 := σ1.mem) (r1 := r2)
    (oc := oc) (lc := h2q3k1ltLc oc (mid x hp+outer x hp))
    (tb := h2q3kftTbN oc (mid x hp+outer x hp) o.D.count)
    (tab := h2q3kftTabN oc (mid x hp+outer x hp) o.D.count)
    (wk := h2q3k1ltW oc (mid x hp+outer x hp) o.D.count)
    (st := h2q3k1ltW oc (mid x hp+outer x hp) o.D.count+(654+325*(mid x hp+outer x hp)))
    (out := h2q3k1ltW oc (mid x hp+outer x hp) o.D.count+(654+325*(mid x hp+outer x hp))+
      ((mid x hp+outer x hp)+(mid x hp+outer x hp)))
    (pw := h2q3k1ltW oc (mid x hp+outer x hp) o.D.count+5)
    (rg := h2q3k1ltW oc (mid x hp+outer x hp) o.D.count+5+(mid x hp+outer x hp)+1)
    (nR := nR) (cnt := o.D.count) hlimStd (by show d+7 ≤ lim.depth; omega)
    (le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)) hwd)
    (h2q3kft_word_done ps c1 c2 c3 A (A.top+3) P) c3' (h2q3kft_inc_done (A.top+2) P) c2'
    hScan hAddr hCrop (by omega) hpc hEnt hreg hlc htb hoc hwk.symm (by omega) (by omega)
    (h2q3kft_lay_rg _ _ _ hnR324) (by omega) (by show _ ≤ oc+h2Q3KColWs o.D; omega)
    (by show oc+1 < oc+h2Q3KColWs o.D; omega) hcnt12
  have hRV : ∀ y ∈ h2q3kftRegIdx, σ2.loc y = ((h2q3kftRV (if right then 1 else 0) (mid x hp)
      (outer x hp) (h2q3k1ltLc oc (mid x hp+outer x hp))
      (h2q3kftTbN oc (mid x hp+outer x hp) o.D.count)
      (h2q3kftTabN oc (mid x hp+outer x hp) o.D.count)
      (h2q3k1ltW oc (mid x hp+outer x hp) o.D.count+(654+325*(mid x hp+outer x hp)))
      (h2q3k1ltW oc (mid x hp+outer x hp) o.D.count+(654+325*(mid x hp+outer x hp))+
        ((mid x hp+outer x hp)+(mid x hp+outer x hp)))
      (h2q3k1ltW oc (mid x hp+outer x hp) o.D.count+5)
      (h2q3k1ltW oc (mid x hp+outer x hp) o.D.count+5+(mid x hp+outer x hp)+1)
      (12^(mid x hp+outer x hp)) nR oc y : ℕ) : ℤ) := by
    intro y hy
    by_cases h22 : y = 22
    · subst h22; simpa [h2q3kftRV] using l22
    · have hy' : y ≠ 22 ∧ y ≠ 19 := by simp [h2q3kftRegIdx] at hy; omega
      have hyA : y ∈ h2q3kftRegsA := by
        simp only [h2q3kftRegIdx, h2q3kftRegsA, List.mem_cons, List.not_mem_nil, or_false] at hy ⊢
        omega
      rw [hl2 y hy'.1, hl1 y hy'.2, hregs y hyA]
      simp only [h2q3kftRegIdx, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact absurd rfl h22 | simp [h2q3kftRA, h2q3kftRV]
  have l7 : σ2.loc 7 = (((mid x hp+outer x hp)+(mid x hp+outer x hp) : ℕ) : ℤ) := by
    rw [hl2 7 (by norm_num), hl1 7 (by norm_num)]
    simpa [h2q3kftRA] using hregs 7 (by simp [h2q3kftRegsA])
  have hsuf := h2q3kft_suffix (lim := h2Q3KLim lim (oc+h2Q3KColWs o.D)) (P := P) (d := d)
    (side := if right then 1 else 0) rfl hE hRV l7 hm2 (Set.Subset.refl _)
    (T := 20*((mid x hp+outer x hp)+(mid x hp+outer x hp))+10 +
      (12^(mid x hp+outer x hp)*(h2q3kftRound c1 c2 c3 nR (mid x hp+outer x hp)+8)+6)) (le_refl _)
  have hres := h2q3kft_iends_restrict hsp hsuf
  refine hres.mono (by unfold h2q3kftRestT at hmono ⊢; omega) ?_
  rintro σ' r' ⟨hI, hup⟩
  have hup' : ∀ z, oc+h2Q3KColWs o.D ≤ z → σ'.mem z = mem z := fun z hz => by
    rw [hup z hz, hm2]
    exact hfr1 z (Or.inr (by omega))
  obtain ⟨f1, f2, f3, f4⟩ := h2q3kft_fin hE hI hag (le_refl _) hlive1 hup'
  refine ⟨?_, f2, ?_, ?_⟩
  · intro y hy1 hy2
    rw [h2q3kft_eTab] at hy1
    rw [h2q3kft_eWk] at hy2
    exact f1 y hy1 hy2
  · rw [h2q3kft_eTab]; exact f3
  · intro u; rw [h2q3kft_eTab]; exact f4 u

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aFillTopDrvS` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: the whole run
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

set_option maxHeartbeats 4000000 in
theorem h2q3kft_run {lim : Limits} {P : Program} {d : ℕ} {Q : H2MDictReq} {ps : PlanStage}
    {c1 c2 c3 c4 : ℕ} {A : H2Q3K1a2Addr}
    (hIns : Installed P A.top (h2q3kftLib A.top A.a1 A.a2 A.a3 A.a4))
    (hScan : H2Q3K1a2ScanSpec c1 A P) (hAddr : H2Q3K1a2AddrSpec c2 A P)
    (hCrop : H2Q3K1a2CropSpec c3 A P) (hPrep : H2Q3K1a2FPrepSpec Q ps c4 A P)
    (hpc : ps.pairC ≤ planPairC) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {bb : ℕ} {hb : bb < plan.shiftsL.length*plan.shiftsR.length}
    {mem₀ mem : ℕ → ℤ} {live₀ live : Set ℤ} {o : H2Q3KObj x hp} {z : Fin (h2QReqs x hp)}
    {right : Bool} {oc : ℕ}
    (hPre : H2Q3K1aPre Q ps lim d hn source plan bb hb mem₀ mem live₀ live o oc)
    (hLoc : H2Q3K1aLocAt mem live (mid x hp) (outer x hp) (h2q3k1aLc oc (h2QSites x hp)))
    (hBand : H2Q3K1aBandAt mem live (h2q3k1aBand hn source plan bb hb z right)
      (h2q3k1aTb oc (h2QSites x hp) o.D.count))
    (hRun : mem (oc+1) = h2q3k1aRun z) (hRunL : ((oc+1 : ℕ) : ℤ) ∈ live) :
    IMeets lim P A.top d [(o.r₀ : ℤ), (z.val : ℤ), (if right then 1 else 0), (oc : ℤ)] mem live
      (2000000*(c1+c2+c3+c4+1)*((o.D.count+1)*(h2QSites x hp+1)^4))
      (fun _ μ' r' => H2q3kftOut hn source plan bb hb o z right oc mem live μ' r') := by
  obtain ⟨hPre2, hd20⟩ := h2q3k1a2_pre hPre
  obtain ⟨hL, hwd, hcnt12, hM, hc, hr7, hr6⟩ := h2q3kft_facts hPre2.1 hPre2.2.2.2.2.1
  have hS' : h2QSites x hp = (mid x hp+outer x hp)+(mid x hp+outer x hp) := by
    simp only [h2QSites]
  have hCW : h2Q3KColWs o.D = 64*(o.D.count+1)*(mid x hp+outer x hp+(mid x hp+outer x hp)+8)^2+
      4096*(mid x hp+outer x hp+(mid x hp+outer x hp)+8)^2 := rfl
  have hroom := h2q3kft_room oc (mid x hp+outer x hp) o.D.count
  rw [← hCW] at hroom
  obtain ⟨hRec, hStd, hfr, hsp, hW, hbelow, hlive0⟩ := hPre2
  have hr0 : o.r₀+10 ≤ o.fr₀ := hRec.2.2.2.1
  have hM' : mem (o.r₀+7) = (mid x hp : ℤ) := by rw [hbelow _ (by omega)]; exact hM
  have hc' : mem (o.r₀+6) = (o.D.count : ℤ) := by rw [hbelow _ (by omega)]; exact hc
  have hbody : P[A.top]? = some (h2q3kftTopBody A.top A.a4) := by
    simpa [h2q3kftLib] using hIns 0 (by simp [h2q3kftLib])
  have c1' : P[A.top+1]? = some pcCeilBody := by
    simpa [h2q3kftLib] using hIns 1 (by simp [h2q3kftLib])
  have c2' : P[A.top+2]? = some h2q3kftIncBody := by
    simpa [h2q3kftLib] using hIns 2 (by simp [h2q3kftLib])
  have c3' : P[A.top+3]? = some (h2q3kftWordBody A.a1 A.a2 A.a3) := by
    simpa [h2q3kftLib] using hIns 3 (by simp [h2q3kftLib])
  have hwk := h2q3kftWk_eq oc (mid x hp+outer x hp) o.D.count
  have h12 : 12^(mid x hp+outer x hp) ≤ lim.space := by unfold h2q3k1ltW at hroom; omega
  refine IMeets.of_body hbody ?_
  unfold h2q3kftTopBody
  have hs0 : (⟨frame [(o.r₀ : ℤ), (z.val : ℤ), (if right then 1 else 0), (oc : ℤ)], mem⟩ : State) =
      (m3init [o.r₀, z.val, (if right then 1 else 0 : ℕ), oc] mem live).σ := by
    rw [m3init_σ]; congr 2; cases right <;> simp
  rw [hs0]
  refine (h2q3kft_stageA (lim := lim) (P := P) (d := d) A.top o.r₀ z.val (if right then 1 else 0)
    oc (mid x hp) o.D.count (mid x hp+outer x hp) mem live hStd (by omega) hL hwd hM' hc'
    (by simpa using hlive0 hr7) (by simpa using hlive0 hr6) (by omega) (by omega) (by omega) c1' h12
    (REST := _) (T2 := h2q3kftRestT c1 c2 c3 c4 (mid x hp+outer x hp) 324)
    (Qf := fun σ' r' => H2q3kftOut hn source plan bb hb o z right oc mem live σ'.mem r')
    (fun σ' r' hm hr hregs => h2q3kft_rest c2' c3' hScan hAddr hCrop hPrep hpc
      ⟨hRec, hStd, hfr, hsp, hW, hbelow, hlive0⟩ hd20 hLoc hBand hRun hRunL hm hr hregs)).mono
    ?_ (fun _ _ h => h)
  rw [hS', ← h2q3kft_total_eq]
  exact h2q3kft_time_le c1 c2 c3 c4 _ 324 o.D.count le_rfl hcnt12

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aFillTopDrvT` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: the sub-part `fTop` (assembly)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

/-- The `fTop` driver. -/
def h2q3kftTop (Q : H2MDictReq) (ps : PlanStage) (c1 c2 c3 c4 : ℕ) :
    H2Q3KSub H2Q3K1a2Addr 1 (fun A _ => A.top)
      (fun A P => H2Q3K1a2ScanSpec c1 A P ∧ H2Q3K1a2AddrSpec c2 A P ∧ H2Q3K1a2CropSpec c3 A P ∧
        H2Q3K1a2FPrepSpec Q ps c4 A P)
      (H2Q3K1a2FillGive Q ps (2000000*(c1+c2+c3+c4+1))) where
  lib A := h2q3kftLib A.top A.a1 A.a2 A.a3 A.a4
  len := 4
  hlen _ := rfl
  ent := ![0]
  spec A P base hown hinst hNeed A' hA' := by
    have hA : A.top = base := by simpa using hown 0
    subst hA
    obtain ⟨hScan, hAddr, hCrop, hPrep⟩ := hNeed
    intro hpc lim d x _ hp hn source plan b hb mem₀ mem live₀ live o z right oc hPre hLoc hBand
      hRun hRunL
    rw [hA']
    exact h2q3kft_run hinst hScan hAddr hCrop hPrep hpc hPre hLoc hBand hRun hRunL

theorem h2Q3K1a2_fTop_done : type_of% @h2Q3K1a2_fTop := fun Q ps c1 c2 c3 c4 =>
  ⟨2000000*(c1+c2+c3+c4+1), ⟨h2q3kftTop Q ps c1 c2 c3 c4⟩⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2Q3K1a2_fTop_done

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aBandTopCellsCode` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2q3k1at_cellsLoop`, the code

Locals: `0 M, 1 k, 2 tb, 3 rk, 4 src, 5 gt, 6 s, 7 t, 8 pw, 9 scr, 10 side`, then the constants
`11 NM=2^M, 12 NK=2^k, 13 NL=2^L, 14 NM², 15 NK², 16 4^L, 17 scr2 = scr+2^M+3M`, the loop variables
`18 m, 19 c (or the zero loop), 20 h1, 21 h2`, and `22 w` (the write pointer), `23 rank`,
`24 sb0 = src+rank·NK²·NM²`, `25 gbm = gt+rank·NM`, `26 sbc = sb0+c·NM²`, `27 sb1 = sbc+X1[h1]`,
`28 gb = gbm+(1-side)·h1`, `29` (call result).
The writes go to `tb, tb+1, …` in the flat order `(m, c, h1, h2)`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

/-- The `h2` round: one cell. -/
def h2q3k1atcR4 : Stmt :=
  .ite (M (v 28 +' v 10 *' v 21) =' k 0) (.store (v 22) (k 0))
    (.store (v 22) (M (v 27 +' v 11 *' M (v 17 +' v 21)))) ;;
  .set 22 (v 22 +' k 1)

/-- The `h1` round. -/
def h2q3k1atcR3 : Stmt :=
  .set 27 (v 26 +' M (v 9 +' v 20)) ;;
  .set 28 (v 25 +' (k 1 -' v 10) *' v 20) ;;
  Stmt.for 21 (v 11) h2q3k1atcR4

/-- The `c` round. -/
def h2q3k1atcR2 : Stmt :=
  .set 26 (v 24 +' v 19 *' v 14) ;;
  Stmt.for 20 (v 11) h2q3k1atcR3

/-- The block of a good mask. -/
def h2q3k1atcMain : Stmt :=
  .set 24 (v 4 +' v 23 *' v 15 *' v 14) ;;
  .set 25 (v 5 +' v 23 *' v 11) ;;
  Stmt.for 19 (v 15) h2q3k1atcR2

/-- One zero cell. -/
def h2q3k1atcZ : Stmt := .store (v 22) (k 0) ;; .set 22 (v 22 +' k 1)

/-- The `m` round. -/
def h2q3k1atcR1 : Stmt :=
  .set 23 (M (v 3 +' v 18)) ;;
  .ite (v 23 <' k 0) (Stmt.for 19 (v 16) h2q3k1atcZ) h2q3k1atcMain

/-- The procedure, calling the `xor` procedure at `x`. -/
def h2q3k1atcBody (x : ℕ) : Stmt :=
  .set 11 (M (v 8 +' v 0)) ;; .set 12 (M (v 8 +' v 1)) ;;
  .set 13 (M (v 8 +' v 0 +' v 1)) ;;
  .set 14 (v 11 *' v 11) ;; .set 15 (v 12 *' v 12) ;; .set 16 (v 13 *' v 13) ;;
  .set 17 (v 9 +' v 11 +' v 0 +' v 0 +' v 0) ;;
  .call x [v 0, v 6, v 8, v 9] 29 ;;
  .call x [v 0, v 7, v 8, v 17] 29 ;;
  .set 22 (v 2) ;;
  Stmt.for 18 (v 13) h2q3k1atcR1

/-- The library: the procedure, then the `xor` library at its own address. -/
def h2q3k1atcLib {c0 : ℕ}
    (X : H2Q3KSub ℕ 1 (fun e _ => e) (fun _ _ => True) (H2Q3K1atXorSpec c0)) (A : ℕ) : Program :=
  [h2q3k1atcBody (A+1+X.ent 0)] ++ X.lib (A+1+X.ent 0)

/-- The data of a run: the arguments, the rank values, the memory after the `xor` calls. -/
structure H2CD where
  M : ℕ
  k : ℕ
  tb : ℕ
  rk : ℕ
  src : ℕ
  gt : ℕ
  s : ℕ
  t : ℕ
  pw : ℕ
  scr : ℕ
  side : ℕ
  B : ℕ
  rkv : ℕ → ℤ
  μ0 : ℕ → ℤ

/-- The values of the first `18` locals. -/
def h2cLst (D : H2CD) : List ℤ :=
  [(D.M : ℤ),(D.k : ℤ),(D.tb : ℤ),(D.rk : ℤ),(D.src : ℤ),(D.gt : ℤ),
    (D.s : ℤ),(D.t : ℤ),(D.pw : ℤ),(D.scr : ℤ),(D.side : ℤ),((2^D.M : ℕ) : ℤ),((2^D.k : ℕ) : ℤ),
    ((2^(D.M+D.k) : ℕ) : ℤ),((2^D.M*2^D.M : ℕ) : ℤ),((2^D.k*2^D.k : ℕ) : ℤ),
    ((2^D.k*2^D.k*(2^D.M*2^D.M) : ℕ) : ℤ),((D.scr+(2^D.M+3*D.M) : ℕ) : ℤ)]

/-- The first `n` locals. -/
def H2CLn (n : ℕ) (σ : State) (D : H2CD) : Prop := ∀ i < n, σ.loc i = frame (h2cLst D) i

/-- The first `18` locals. -/
def H2CL (σ : State) (D : H2CD) : Prop := H2CLn 18 σ D

theorem H2CL.of_loc {σ σ' : State} {D : H2CD} (h : H2CL σ D)
    (hl : ∀ y, y < 18 → σ'.loc y = σ.loc y) : H2CL σ' D :=
  fun i hi => by rw [hl i hi]; exact h i hi

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aBandTopCellsArith` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2q3k1at_cellsLoop`, the arithmetic (pure `ℕ`)
-/

namespace APSPResearch
namespace Frontier

set_option autoImplicit false

/-- The flat index of a cell. -/
def h2caIdx (C A m c h1 h2 : ℕ) : ℕ := m*(C*(A*A))+c*(A*A)+h1*A+h2

theorem h2ca_dm {q r N : ℕ} (h : r < N) : (q*N+r)/N = q ∧ (q*N+r)%N = r := by
  have hN : 0 < N := by omega
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.add_mul_mod_self_right]
  exact ⟨by rw [Nat.div_eq_of_lt h]; simp, Nat.mod_eq_of_lt h⟩

theorem h2ca_dec {C A m c h1 h2 : ℕ} (hc : c < C) (h1' : h1 < A) (h2' : h2 < A) :
    h2caIdx C A m c h1 h2 / (C*(A*A)) = m ∧ h2caIdx C A m c h1 h2 % (C*(A*A)) / (A*A) = c ∧
    h2caIdx C A m c h1 h2 % (A*A) / A = h1 ∧ h2caIdx C A m c h1 h2 % A = h2 := by
  have hA : 0 < A := by omega
  have hAA : h1*A+h2 < A*A := by nlinarith
  have hS : c*(A*A)+(h1*A+h2) < C*(A*A) := by nlinarith
  have e1 : h2caIdx C A m c h1 h2 = m*(C*(A*A))+(c*(A*A)+(h1*A+h2)) := by
    unfold h2caIdx; ring
  have e2 : h2caIdx C A m c h1 h2 = (m*C+c)*(A*A)+(h1*A+h2) := by unfold h2caIdx; ring
  have e3 : h2caIdx C A m c h1 h2 = (m*C*A+c*A+h1)*A+h2 := by unfold h2caIdx; ring
  have d1 := h2ca_dm (q := m) hS
  have d2 := h2ca_dm (q := c) hAA
  have d3 := h2ca_dm (q := h1) h2'
  have d4 := h2ca_dm (q := m*C+c) hAA
  have d5 := h2ca_dm (q := m*C*A+c*A+h1) h2'
  rw [← e1] at d1
  rw [← e2] at d4
  rw [← e3] at d5
  refine ⟨d1.1, ?_, ?_, d5.2⟩
  · rw [d1.2]; exact d2.1
  · rw [d4.2]; exact d3.1

theorem h2ca_four (M k : ℕ) : 4^(M+k) = 2^k*2^k*(2^M*2^M) := by
  rw [pow_add, ← mul_pow, ← mul_pow]; norm_num; ring

theorem h2ca_eight (M k : ℕ) : 2^(M+k)*(2^k*2^k*(2^M*2^M)) = 8^(M+k) := by
  rw [pow_add]
  have : (8:ℕ)^(M+k) = (2^3)^(M+k) := by norm_num
  rw [this, ← pow_mul, show 3*(M+k) = M+M+M+(k+k+k) by ring, pow_add, pow_add, pow_add, pow_add, pow_add]
  ring

theorem h2ca_gate_eq {side gt rr A h1 j : ℕ} (h : side ≤ 1) :
    gt+rr*A+(1-side)*h1+side*j = gt+rr*A+(if side = 1 then j else h1) := by
  rcases (by omega : side = 0 ∨ side = 1) with e | e <;> subst e <;> simp

theorem h2ca_rA_lt {rr B A x : ℕ} (hr : rr < B) (hx : x < A) : rr*A+x < B*A := by
  nlinarith

theorem h2ca_src_lt {rr B C A c x1 x2 : ℕ} (hr : rr < B) (hc : c < C) (h1 : x1 < A) (h2 : x2 < A) :
    (rr*C+c)*(A*A)+x1+A*x2 < B*(C*(A*A)) := by
  have e1 : x1+A*x2 < A*A := by nlinarith
  have e2 : rr*C+c < B*C := by nlinarith
  nlinarith

theorem h2ca_idx_lt {NL C A m c h1 h2 : ℕ} (hm : m < NL) (hc : c < C) (h1' : h1 < A) (h2' : h2 < A) :
    h2caIdx C A m c h1 h2 < NL*(C*(A*A)) := by
  unfold h2caIdx
  have e1 : h1*A+h2 < A*A := by nlinarith
  have e2 : c*(A*A)+(h1*A+h2) < C*(A*A) := by nlinarith
  have e3 : (m+1)*(C*(A*A)) ≤ NL*(C*(A*A)) := Nat.mul_le_mul_right _ hm
  have e4 : (m+1)*(C*(A*A)) = m*(C*(A*A)) + C*(A*A) := by ring
  omega

theorem h2ca_idx_zero {C A m c h1 j : ℕ} :
    h2caIdx C A m c h1 0 + j = h2caIdx C A m c h1 j := by
  unfold h2caIdx; omega

theorem h2ca_xor_lt {x y n : ℕ} (hx : x < 2^n) (hy : y < 2^n) : x ^^^ y < 2^n :=
  Nat.xor_lt_two_pow hx hy

theorem h2ca_sq_le (M k : ℕ) : 2^M*2^M ≤ 8^(M+k) := by
  have : 2^M*2^M = 4^M := by rw [← mul_pow]; norm_num
  rw [this]
  calc 4^M ≤ 8^M := Nat.pow_le_pow_left (by norm_num) _
    _ ≤ 8^(M+k) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem h2ca_a_le (M k : ℕ) : 2^M ≤ 8^(M+k) := by
  have := h2ca_sq_le M k
  have := Nat.two_pow_pos M
  nlinarith

theorem h2ca_idx_h1 {C A m c h1 : ℕ} : h2caIdx C A m c h1 A = h2caIdx C A m c (h1+1) 0 := by
  unfold h2caIdx; ring

theorem h2ca_idx_c {C A m c : ℕ} : h2caIdx C A m c A 0 = h2caIdx C A m (c+1) 0 0 := by
  unfold h2caIdx; ring

theorem h2ca_idx_m {C A m : ℕ} : h2caIdx C A m C 0 0 = h2caIdx C A (m+1) 0 0 0 := by
  unfold h2caIdx; ring

theorem h2ca_src_lt0 {rr B C A c x1 : ℕ} (hr : rr < B) (hc : c < C) (h1 : x1 < A) :
    (rr*C+c)*(A*A)+x1 < B*(C*(A*A)) := by
  have := h2ca_src_lt (A := A) (x2 := 0) hr hc h1 (by omega)
  simpa using this

theorem h2ca_mul_le {a b c : ℕ} (h : a ≤ 1) (hb : b ≤ c) : a*b ≤ c := by
  nlinarith

theorem h2ca_k_le (M k : ℕ) : 2^k*2^k ≤ 8^(M+k) := by
  have : 2^k*2^k = 4^k := by rw [← mul_pow]; norm_num
  rw [this]
  calc 4^k ≤ 8^k := Nat.pow_le_pow_left (by norm_num) _
    _ ≤ 8^(M+k) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem h2ca_L_le (M k : ℕ) : 2^(M+k) ≤ 8^(M+k) :=
  Nat.pow_le_pow_left (by norm_num) _

theorem h2ca_S3_le (M k : ℕ) : 2^k*2^k*(2^M*2^M) ≤ 8^(M+k) := by
  rw [← h2ca_four]
  exact Nat.pow_le_pow_left (by norm_num) _

theorem h2ca_z_lt {NL C A m z : ℕ} (hm : m < NL) (hz : z < C*(A*A)) :
    h2caIdx C A m 0 0 0 + z < NL*(C*(A*A)) := by
  unfold h2caIdx
  have e3 : (m+1)*(C*(A*A)) ≤ NL*(C*(A*A)) := Nat.mul_le_mul_right _ hm
  have e4 : (m+1)*(C*(A*A)) = m*(C*(A*A)) + C*(A*A) := by ring
  omega

theorem h2ca_idx_z {C A m : ℕ} : h2caIdx C A m 0 0 0 + C*(A*A) = h2caIdx C A (m+1) 0 0 0 := by
  unfold h2caIdx; ring

theorem h2ca_idx_zero3 {C A m z : ℕ} : h2caIdx C A m 0 0 0 + z = m*(C*(A*A)) + z := by
  unfold h2caIdx; ring

theorem h2ca_main24 {rr B C A : ℕ} (hr : rr < B) (hC : 0 < C) (hA : 0 < A) :
    rr*C ≤ rr*C*(A*A) ∧ rr*C*(A*A) < B*(C*(A*A)) := by
  have hAA : 0 < A*A := Nat.mul_pos hA hA
  refine ⟨Nat.le_mul_of_pos_right _ hAA, ?_⟩
  have : rr*(C*(A*A)) < B*(C*(A*A)) := Nat.mul_lt_mul_of_pos_right hr (Nat.mul_pos hC hAA)
  calc rr*C*(A*A) = rr*(C*(A*A)) := by ring
    _ < _ := this

theorem h2ca_four1 (M : ℕ) : 4^M = 2^M*2^M := by
  rw [← mul_pow]; norm_num

theorem h2ca_idx_spec {M k m nb a h1 h2 : ℕ} :
    m*4^(M+k)+(nb*2^k+a)*4^M+h1*2^M+h2 = h2caIdx (2^k*2^k) (2^M) m (nb*2^k+a) h1 h2 := by
  unfold h2caIdx
  rw [h2ca_four, h2ca_four1]

theorem h2ca_src_spec {M k rr nb a x1 x2 src : ℕ} :
    src+(((rr*2^k+nb)*2^k+a)*4^M+x1+2^M*x2) =
      src+(rr*(2^k*2^k)+(nb*2^k+a))*(2^M*2^M)+x1+2^M*x2 := by
  rw [h2ca_four1]; ring

theorem h2ca_c_lt {k nb a : ℕ} (hnb : nb < 2^k) (ha : a < 2^k) : nb*2^k+a < 2^k*2^k := by
  nlinarith

theorem h2ca_sqL (M k : ℕ) : 2^(M+k)*2^(M+k) = 2^k*2^k*(2^M*2^M) := by
  rw [pow_add]; ring

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aBandTopCellsInv` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2q3k1at_cellsLoop`, the facts and the written prefix
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

/-- The static facts of a run (about the memory `μ0` after the `xor` calls and its live set). -/
structure H2CK (lim : Limits) (D : H2CD) (r0 : Set ℤ) : Prop where
  std : Std lim
  word : ((2^(3*(D.M+D.k)+3) : ℕ) : ℤ) ≤ lim.word
  s_lt : D.s < 2^D.M
  t_lt : D.t < 2^D.M
  side_le : D.side ≤ 1
  rk : ∀ m < 2^(D.M+D.k), D.μ0 (D.rk+m) = D.rkv m ∧ ((D.rk+m : ℕ) : ℤ) ∈ r0 ∧
    D.rkv m < (D.B : ℤ)
  src : ∀ i < D.B*4^(D.M+D.k), ((D.src+i : ℕ) : ℤ) ∈ r0
  gt : ∀ i < D.B*2^D.M, ((D.gt+i : ℕ) : ℤ) ∈ r0 ∧ (D.μ0 (D.gt+i) = 0 ∨ D.μ0 (D.gt+i) = 1)
  x1 : ∀ h < 2^D.M, D.μ0 (D.scr+h) = ((h ^^^ D.s : ℕ) : ℤ) ∧ ((D.scr+h : ℕ) : ℤ) ∈ r0
  x2 : ∀ h < 2^D.M, D.μ0 (D.scr+(2^D.M+3*D.M)+h) = ((h ^^^ D.t : ℕ) : ℤ) ∧
    ((D.scr+(2^D.M+3*D.M)+h : ℕ) : ℤ) ∈ r0
  o_rk : D.tb+8^(D.M+D.k) ≤ D.rk
  o_src : D.tb+8^(D.M+D.k) ≤ D.src
  o_gt : D.tb+8^(D.M+D.k) ≤ D.gt
  o_scr : D.tb+8^(D.M+D.k) ≤ D.scr
  e_rk : D.rk+2^(D.M+D.k) ≤ D.scr
  e_src : D.src+D.B*4^(D.M+D.k) ≤ D.scr
  e_gt : D.gt+D.B*2^D.M ≤ D.scr
  space : D.scr+2*(2^D.M+3*D.M) ≤ lim.space
  space_tb : D.tb+8^(D.M+D.k) ≤ lim.space

/-- The value of a cell. -/
def h2cV (D : H2CD) (m c h1 h2 : ℕ) : ℤ :=
  if D.rkv m < 0 then 0 else
    if D.μ0 (D.gt+(D.rkv m).toNat*2^D.M+(if D.side = 1 then h2 else h1)) = 0 then 0
    else D.μ0 (D.src+((D.rkv m).toNat*(2^D.k*2^D.k)+c)*(2^D.M*2^D.M)+(h1 ^^^ D.s)+
      2^D.M*(h2 ^^^ D.t))

/-- The value of the flat cell `i`. -/
def h2cF (D : H2CD) (i : ℕ) : ℤ :=
  h2cV D (i/(2^D.k*2^D.k*(2^D.M*2^D.M))) (i%(2^D.k*2^D.k*(2^D.M*2^D.M))/(2^D.M*2^D.M))
    (i%(2^D.M*2^D.M)/2^D.M) (i%2^D.M)

/-- The flat index. -/
abbrev H2CD.idx (D : H2CD) (m c h1 h2 : ℕ) : ℕ := h2caIdx (2^D.k*2^D.k) (2^D.M) m c h1 h2

theorem h2cF_idx (D : H2CD) {m c h1 h2 : ℕ} (hc : c < 2^D.k*2^D.k) (h1' : h1 < 2^D.M)
    (h2' : h2 < 2^D.M) : h2cF D (D.idx m c h1 h2) = h2cV D m c h1 h2 := by
  obtain ⟨a, b, c', d⟩ := h2ca_dec (m := m) hc h1' h2'
  unfold h2cF
  rw [show 2^D.M*2^D.M = 2^D.M*2^D.M from rfl]
  unfold H2CD.idx
  rw [a, b, c', d]

/-- The written prefix `tb … tb+len-1` carries `F`, and nothing else changed. -/
def H2CW (F : ℕ → ℤ) (μ0 : ℕ → ℤ) (r0 : Set ℤ) (tb len : ℕ) (μ : ℕ → ℤ) (r : Set ℤ) : Prop :=
  (∀ i < len, μ (tb+i) = F i ∧ ((tb+i : ℕ) : ℤ) ∈ r) ∧
    (∀ y, (y < tb ∨ tb+len ≤ y) → μ y = μ0 y) ∧ r0 ⊆ r

theorem H2CW.snoc {F μ0 r0 tb len μ μ' r} (h : H2CW F μ0 r0 tb len μ r) (hv : μ' (tb+len) = F len)
    (ho : ∀ y, y ≠ tb+len → μ' y = μ y) :
    H2CW F μ0 r0 tb (len+1) μ' (insert ((tb+len : ℕ) : ℤ) r) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun i hi => ?_, fun y hy => ?_, h3.trans (Set.subset_insert _ _)⟩
  · by_cases e : i = len
    · subst e; exact ⟨hv, Set.mem_insert _ _⟩
    · rw [ho _ (by omega)]
      exact ⟨(h1 i (by omega)).1, Set.mem_insert_of_mem _ (h1 i (by omega)).2⟩
  · rw [ho _ (by omega)]; exact h2 y (by omega)

theorem H2CW.start {F μ0 r0 tb μ r} (h : ∀ y, μ y = μ0 y) (hr : r0 ⊆ r) :
    H2CW F μ0 r0 tb 0 μ r :=
  ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun y _ => h y, hr⟩

/-- Reading a cell of `μ0` above the written prefix. -/
theorem H2CW.ld {F μ0 r0 tb len μ r z} (h : H2CW F μ0 r0 tb len μ r) (hz : tb+len ≤ z)
    (hl : ((z : ℕ) : ℤ) ∈ r0) : μ z = μ0 z ∧ ((z : ℕ) : ℤ) ∈ r :=
  ⟨h.2.1 z (Or.inr hz), h.2.2 hl⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aBandTopCellsFor` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2q3k1at_cellsLoop`, the generic counting loop and the frames
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

/-- The locals outside `S` agree. -/
def H2CAg (S : Finset ℕ) (σ σ' : State) : Prop := ∀ y, y ∉ S → σ'.loc y = σ.loc y

theorem H2CAg.refl (S : Finset ℕ) (σ : State) : H2CAg S σ σ := fun _ _ => rfl

theorem H2CAg.trans {S S' T : Finset ℕ} {σ σ1 σ2 : State} (h1 : H2CAg S σ σ1)
    (h2 : H2CAg S' σ1 σ2) (hT : S ∪ S' ⊆ T) : H2CAg T σ σ2 := fun y hy => by
  rw [h2 y (fun h => hy (hT (Finset.mem_union_right _ h))),
    h1 y (fun h => hy (hT (Finset.mem_union_left _ h)))]

theorem H2CAg.mono {S T : Finset ℕ} {σ σ' : State} (h : H2CAg S σ σ') (hT : S ⊆ T) :
    H2CAg T σ σ' := fun y hy => h y (fun h' => hy (hT h'))

theorem H2CAg.upd {S : Finset ℕ} {σ σ' : State} (h : H2CAg S σ σ') {x : ℕ} (hx : x ∈ S) (z : ℤ) :
    H2CAg S σ ⟨Function.update σ'.loc x z, σ'.mem⟩ := fun y hy => by
  show Function.update σ'.loc x z y = _
  rw [Function.update_of_ne (fun e => hy (by rw [e]; exact hx))]; exact h y hy

theorem H2CAg.of_set {S : Finset ℕ} {σ σ' : State} {x : ℕ} (hx : x ∈ S)
    (h : ∀ y, y ≠ x → σ'.loc y = σ.loc y) : H2CAg S σ σ' := fun y hy =>
  h y (fun e => hy (by rw [e]; exact hx))

/-- A counting loop with a round bound, an invariant that is blind to the loop variable. -/
theorem h2c_for {lim : Limits} {P : Program} {d : ℕ} {σ : State} {r : Set ℤ} {i : ℕ} {hi : Expr}
    {body : Stmt} {n B T : ℕ} (Inv : ℕ → State → Set ℤ → Prop)
    (start : Inv 0 ⟨Function.update σ.loc i 0, σ.mem⟩ r)
    (upd : ∀ j σ' r' z, Inv j σ' r' → Inv j ⟨Function.update σ'.loc i z, σ'.mem⟩ r')
    (round : ∀ j σ' r', j < n → σ'.loc i = (j : ℤ) → Inv j σ' r' →
      IEnds lim P d body σ' r' B (fun σ'' r'' => σ''.loc i = (j : ℤ) ∧ Inv (j+1) σ'' r''))
    (bound : ∀ j σ' r', j ≤ n → Inv j σ' r' → ESR lim σ' r' hi (n : ℤ))
    (hn : (n : ℤ) ≤ lim.word) (hT : n*(hi.cost+B+7)+hi.cost+5 ≤ T) :
    IEnds lim P d (Stmt.for i hi body) σ r T (fun σ' r' => Inv n σ' r') := by
  refine IEnds.forVar (i := i) (hi := hi) (I := Inv) n (fun _ => B) start
    (fun j σ' r' hj h hI => (round j σ' r' hj h hI).mono le_rfl
      (fun σ'' r'' hq => ⟨hq.1, upd _ _ _ _ hq.2⟩))
    (fun _ _ _ hI => hI) (fun j σ' r' hj _ hI => bound j σ' r' hj hI) hn ?_
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  exact hT

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aBandTopCellsR4` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2q3k1at_cellsLoop`, the innermost round (one cell)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

theorem H2CL.l {σ : State} {D : H2CD} (h : H2CL σ D) {i : ℕ} (hi : i < 18) :
    σ.loc i = frame [(D.M : ℤ),(D.k : ℤ),(D.tb : ℤ),(D.rk : ℤ),(D.src : ℤ),(D.gt : ℤ),
    (D.s : ℤ),(D.t : ℤ),(D.pw : ℤ),(D.scr : ℤ),(D.side : ℤ),((2^D.M : ℕ) : ℤ),((2^D.k : ℕ) : ℤ),
    ((2^(D.M+D.k) : ℕ) : ℤ),((2^D.M*2^D.M : ℕ) : ℤ),((2^D.k*2^D.k : ℕ) : ℤ),
    ((2^D.k*2^D.k*(2^D.M*2^D.M) : ℕ) : ℤ),((D.scr+(2^D.M+3*D.M) : ℕ) : ℤ)] i := h i hi

theorem IEnds.h2cStore {lim : Limits} {P : Program} {d : ℕ} {F μ0 : ℕ → ℤ} {r0 : Set ℤ}
    {tb len : ℕ} {σ : State} {r : Set ℤ} {a e : Expr} {T : ℕ}
    (hw : H2CW F μ0 r0 tb len σ.mem r) (ha : ESR lim σ r a ((tb+len : ℕ) : ℤ))
    (he : ESR lim σ r e (F len)) (hb : tb+len < lim.space) (hT : a.cost+e.cost+1 ≤ T) :
    IEnds lim P d (.store a e) σ r T
      (fun σ' r' => σ'.loc = σ.loc ∧ H2CW F μ0 r0 tb (len+1) σ'.mem r') :=
  IEnds.l2vsStoreL ha he hb hT fun σ' hl hm ho => ⟨hl, hw.snoc hm ho⟩

/-- The pointer step `w := w+1`. -/
theorem IEnds.h2cPtr {lim : Limits} {P : Program} {d : ℕ} {σ : State} {r : Set ℤ} {w : ℕ}
    {T : ℕ} {Q : State → Set ℤ → Prop} (h22 : σ.loc 22 = (w : ℤ)) (hw : w+1 ≤ lim.space)
    (h1 : (1 : ℤ) ≤ lim.word) (hsp : (lim.space : ℤ) ≤ lim.word) (hT : 5 ≤ T)
    (h : ∀ σ' : State, σ'.loc 22 = ((w+1 : ℕ) : ℤ) → (∀ y, y ≠ 22 → σ'.loc y = σ.loc y) →
      σ'.mem = σ.mem → Q σ' r) :
    IEnds lim P d (.set 22 (v 22 +' k 1)) σ r T Q := by
  refine IEnds.l2vsSetL (z := ((w+1 : ℕ) : ℤ))
    (ESR.addN (za := w) (zb := 1) (ESR.var h22) (ESR.const (n := 1) h1) ?_) (by simp only [Expr.cost]; omega) h
  push_cast; have : ((w : ℤ)+1) ≤ lim.space := by exact_mod_cast hw
  omega

/-- The invariant of the `h2` loop. -/
def H2CI4 (D : H2CD) (r0 : Set ℤ) (m c h1 rr j : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  H2CL σ D ∧ H2CW (h2cF D) D.μ0 r0 D.tb (D.idx m c h1 j) σ.mem r ∧
  σ.loc 22 = ((D.tb+D.idx m c h1 j : ℕ) : ℤ) ∧
  σ.loc 27 = ((D.src+(rr*(2^D.k*2^D.k)+c)*(2^D.M*2^D.M)+(h1 ^^^ D.s) : ℕ) : ℤ) ∧
  σ.loc 28 = ((D.gt+rr*2^D.M+(1-D.side)*h1 : ℕ) : ℤ)

theorem H2CI4.upd {D r0 m c h1 rr j σ r} (h : H2CI4 D r0 m c h1 rr j σ r) (x : ℕ) (hx : 18 ≤ x)
    (h22' : x ≠ 22) (h27' : x ≠ 27) (h28' : x ≠ 28) (z : ℤ) : H2CI4 D r0 m c h1 rr j ⟨Function.update σ.loc x z, σ.mem⟩ r := by
  obtain ⟨a, b, c', d, e⟩ := h
  refine ⟨fun i hi => ?_, b, ?_, ?_, ?_⟩
  · show Function.update σ.loc x z i = _
    rw [Function.update_of_ne (by omega)]; exact a i hi
  · show Function.update σ.loc x z 22 = _
    rw [Function.update_of_ne (Ne.symm h22')]; exact c'
  · show Function.update σ.loc x z 27 = _
    rw [Function.update_of_ne (Ne.symm h27')]; exact d
  · show Function.update σ.loc x z 28 = _
    rw [Function.update_of_ne (Ne.symm h28')]; exact e

theorem h2c_round4 {lim : Limits} {P : Program} {d : ℕ} {D : H2CD} {r0 : Set ℤ}
    (hK : H2CK lim D r0) {m c h1 rr j : ℕ} (hm : m < 2^(D.M+D.k)) (hc : c < 2^D.k*2^D.k)
    (hh : h1 < 2^D.M) (hj : j < 2^D.M) (hrr : D.rkv m = (rr : ℤ)) {σ : State} {r : Set ℤ}
    (h21 : σ.loc 21 = (j : ℤ)) (hI : H2CI4 D r0 m c h1 rr j σ r) :
    IEnds lim P d h2q3k1atcR4 σ r 60 (fun σ' r' => σ'.loc 21 = (j : ℤ) ∧
      H2CI4 D r0 m c h1 rr (j+1) σ' r' ∧ H2CAg {22} σ σ') := by
  obtain ⟨hL, hCW, h22, h27, h28⟩ := hI
  have l10 : σ.loc 10 = D.side := by simpa [frame] using hL.l (i := 10) (by decide)
  have l11 : σ.loc 11 = ((2^D.M : ℕ) : ℤ) := by simpa [frame] using hL.l (i := 11) (by decide)
  have l17 : σ.loc 17 = ((D.scr+(2^D.M+3*D.M) : ℕ) : ℤ) := by
    simpa [frame] using hL.l (i := 17) (by decide)
  have hrk := hK.rk m hm
  rw [hrr] at hrk
  have hrB : rr < D.B := by exact_mod_cast hrk.2.2
  have hsw := hK.std.space_le
  have h100 := hK.std.const_le
  have hWd : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hsw
  have h0w : ((0 : ℕ) : ℤ) ≤ lim.word := le_trans (by norm_num) h100
  have h1w : (1 : ℤ) ≤ lim.word := le_trans (by norm_num) h100
  have hlen : D.idx m c h1 j < 8^(D.M+D.k) := by
    have := h2ca_idx_lt (NL := 2^(D.M+D.k)) hm hc hh hj
    rwa [h2ca_eight] at this
  have hsp8 := hK.space_tb
  have hAs := h2ca_a_le D.M D.k
  have hAA := h2ca_sq_le D.M D.k
  have hxor1 : (h1 ^^^ D.s) < 2^D.M := h2ca_xor_lt hh hK.s_lt
  have hxor2 : (j ^^^ D.t) < 2^D.M := h2ca_xor_lt hj hK.t_lt
  -- the gate cell
  have hxg : (if D.side = 1 then j else h1) < 2^D.M := by split_ifs <;> assumption
  have hgate := h2ca_gate_eq (gt := D.gt) (rr := rr) (A := 2^D.M) (h1 := h1) (j := j) hK.side_le
  generalize hx : (if D.side = 1 then j else h1) = x at hxg hgate
  have hGlt : rr*2^D.M+x < D.B*2^D.M := h2ca_rA_lt hrB hxg
  have hG := hK.gt _ hGlt
  have hGe : D.gt+rr*2^D.M+x = D.gt+(rr*2^D.M+x) := by omega
  have hGsp : D.gt+(rr*2^D.M+x) < lim.space := by
    have := hK.e_gt; have := hK.space; have := Nat.two_pow_pos D.M; omega
  have hGo : D.tb+D.idx m c h1 j ≤ D.gt+(rr*2^D.M+x) := by
    have := hK.o_gt; omega
  obtain ⟨hGm, hGl⟩ := hCW.ld hGo hG.1
  have ea : ESR lim σ r (v 28 +' v 10 *' v 21)
      ((D.gt+rr*2^D.M+(1-D.side)*h1+D.side*j : ℕ) : ℤ) := ESR.addN (ESR.var h28) (ESR.mulN (ESR.var l10) (ESR.var h21)
    (hWd _ (by have := hK.side_le; have := Nat.mul_le_mul this hj.le; omega)))
    (hWd _ (by rw [hgate]; omega))
  rw [hgate, hGe] at ea
  have ea' : ESR lim σ r (M (v 28 +' v 10 *' v 21)) (D.μ0 (D.gt+(rr*2^D.M+x))) := ESR.load ea hGsp hGm hGl
  -- the source cell
  have hX2 := hK.x2 j hj
  have hX2o : D.tb+D.idx m c h1 j ≤ D.scr+(2^D.M+3*D.M)+j := by have := hK.o_scr; omega
  obtain ⟨hX2m, hX2l⟩ := hCW.ld hX2o hX2.2
  have hX2sp : D.scr+(2^D.M+3*D.M)+j < lim.space := by
    have := hK.space; have := Nat.two_pow_pos D.M; omega
  have ex2 := ESR.load (ESR.addN (ESR.var l17) (ESR.var h21) (hWd _ hX2sp.le)) hX2sp hX2m hX2l
  rw [hX2.1] at ex2
  have hSlt := h2ca_src_lt (rr := rr) (B := D.B) (C := 2^D.k*2^D.k) (A := 2^D.M) (c := c) hrB hc hxor1 hxor2
  rw [← h2ca_four] at hSlt
  have hS := hK.src _ hSlt
  have hSe : D.src+((rr*(2^D.k*2^D.k)+c)*(2^D.M*2^D.M)+(h1 ^^^ D.s)+2^D.M*(j ^^^ D.t)) =
      D.src+(rr*(2^D.k*2^D.k)+c)*(2^D.M*2^D.M)+(h1 ^^^ D.s)+2^D.M*(j ^^^ D.t) := by omega
  rw [hSe] at hS
  have hSsp : D.src+(rr*(2^D.k*2^D.k)+c)*(2^D.M*2^D.M)+(h1 ^^^ D.s)+2^D.M*(j ^^^ D.t) <
      lim.space := by
    have := hK.e_src; have := hK.space; have := Nat.two_pow_pos D.M
    rw [← hSe]; omega
  have hSo : D.tb+D.idx m c h1 j ≤
      D.src+(rr*(2^D.k*2^D.k)+c)*(2^D.M*2^D.M)+(h1 ^^^ D.s)+2^D.M*(j ^^^ D.t) := by
    have := hK.o_src; omega
  obtain ⟨hSm, hSl⟩ := hCW.ld hSo hS
  have em := ESR.mulN (ESR.var l11) ex2 (hWd _ (by
    have := Nat.mul_le_mul (le_refl (2^D.M)) hxor2.le
    omega))
  have es := ESR.addN (ESR.var h27) em (hWd _ hSsp.le)
  have es' := ESR.load es hSsp hSm hSl
  have hF : h2cF D (D.idx m c h1 j) = h2cV D m c h1 j := h2cF_idx D hc hh hj
  have hV : h2cV D m c h1 j = if D.μ0 (D.gt+(rr*2^D.M+x)) = 0 then 0 else
      D.μ0 (D.src+(rr*(2^D.k*2^D.k)+c)*(2^D.M*2^D.M)+(h1 ^^^ D.s)+2^D.M*(j ^^^ D.t)) := by
    unfold h2cV
    rw [hrr]
    simp only [Int.toNat_natCast, hx, hGe]
    simp
  have hb : D.tb+D.idx m c h1 j < lim.space := by omega
  have hidx : D.idx m c h1 (j+1) = D.idx m c h1 j + 1 := by unfold H2CD.idx h2caIdx; omega
  refine IEnds.l2vsSeq (T₁ := 40) (Q₁ := fun σ' r' => σ'.loc = σ.loc ∧
    H2CW (h2cF D) D.μ0 r0 D.tb (D.idx m c h1 j+1) σ'.mem r') ?_ ?_ (by omega)
  · refine IEnds.l2vsIteEq ea' (ESR.const h0w) (fun h => ?_) (fun h => ?_)
      (by simp only [Expr.cost]; omega)
    · refine IEnds.h2cStore hCW (ESR.var h22) ?_ hb (by simp only [Expr.cost]; omega)
      rw [hF, hV, if_pos (by exact_mod_cast h)]
      exact ESR.const h0w
    · refine IEnds.h2cStore hCW (ESR.var h22) ?_ hb (by simp only [Expr.cost]; omega)
      rw [hF, hV, if_neg (by exact_mod_cast h)]
      exact es'
  · rintro σ' r' ⟨hl, hW'⟩
    refine IEnds.h2cPtr (w := D.tb+D.idx m c h1 j) (by rw [hl]; exact h22) (by omega) h1w hsw
      (by omega) fun σ'' h22'' hl'' hm'' => ?_
    have e21 : σ''.loc 21 = (j : ℤ) := by rw [hl'' 21 (by decide), hl]; exact h21
    refine ⟨e21, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · refine hL.of_loc fun y hy => ?_
      rw [hl'' y (by omega), hl]
    · rw [hm'']; rw [hidx]; exact hW'
    · rw [hidx, h22'']; push_cast; ring
    · rw [hl'' 27 (by decide), hl]; exact h27
    · rw [hl'' 28 (by decide), hl]; exact h28
    · exact fun y hy => by rw [hl'' y (by simpa using hy), hl]

theorem h2c_loop4 {lim : Limits} {P : Program} {d : ℕ} {D : H2CD} {r0 : Set ℤ}
    (hK : H2CK lim D r0) {m c h1 rr : ℕ} (hm : m < 2^(D.M+D.k)) (hc : c < 2^D.k*2^D.k)
    (hh : h1 < 2^D.M) (hrr : D.rkv m = (rr : ℤ)) {σ : State} {r : Set ℤ}
    (hI : H2CI4 D r0 m c h1 rr 0 σ r) :
    IEnds lim P d (Stmt.for 21 (v 11) h2q3k1atcR4) σ r (2^D.M*68+6)
      (fun σ' r' => H2CI4 D r0 m c h1 rr (2^D.M) σ' r' ∧ H2CAg {21,22} σ σ') := by
  have hsw := hK.std.space_le
  have hAs := h2ca_a_le D.M D.k
  have hsp8 := hK.space_tb
  refine h2c_for (i := 21) (n := 2^D.M) (B := 60)
    (fun j σ' r' => H2CI4 D r0 m c h1 rr j σ' r' ∧ H2CAg {21,22} σ σ')
    ⟨hI.upd 21 (by omega) (by omega) (by omega) (by omega) _, fun y hy => by
      show Function.update σ.loc 21 0 y = _
      rw [Function.update_of_ne (by simp at hy; exact hy.1)]⟩ ?_ ?_ ?_ ?_ (by simp only [Expr.cost]; omega)
  · intro j σ' r' z hq
    exact ⟨hq.1.upd 21 (by omega) (by omega) (by omega) (by omega) z, hq.2.upd (by simp) z⟩
  · intro j σ' r' hj h21 hq
    refine (h2c_round4 hK hm hc hh hj hrr h21 hq.1).mono le_rfl ?_
    rintro σ'' r'' ⟨a, b, c'⟩
    exact ⟨a, b, hq.2.trans c' (by decide)⟩
  · intro j σ' r' hj hq
    have l11 : σ'.loc 11 = ((2^D.M : ℕ) : ℤ) := by
      simpa [frame] using hq.1.1.l (i := 11) (by decide)
    exact ESR.var l11
  · exact le_trans (by exact_mod_cast (by omega : 2^D.M ≤ lim.space)) hsw

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aBandTopCellsR3` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2q3k1at_cellsLoop`, the `h1` round and loop
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

/-- The invariant of the `h1` loop. -/
def H2CI3 (D : H2CD) (r0 : Set ℤ) (m c rr j : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  H2CL σ D ∧ H2CW (h2cF D) D.μ0 r0 D.tb (D.idx m c j 0) σ.mem r ∧
  σ.loc 22 = ((D.tb+D.idx m c j 0 : ℕ) : ℤ) ∧
  σ.loc 26 = ((D.src+(rr*(2^D.k*2^D.k)+c)*(2^D.M*2^D.M) : ℕ) : ℤ) ∧
  σ.loc 25 = ((D.gt+rr*2^D.M : ℕ) : ℤ)

theorem H2CI3.upd {D r0 m c rr j σ r} (h : H2CI3 D r0 m c rr j σ r) (x : ℕ) (hx : 18 ≤ x)
    (h22' : x ≠ 22) (h26' : x ≠ 26) (h25' : x ≠ 25) (z : ℤ) :
    H2CI3 D r0 m c rr j ⟨Function.update σ.loc x z, σ.mem⟩ r := by
  obtain ⟨a, b, c', d, e⟩ := h
  refine ⟨fun i hi => ?_, b, ?_, ?_, ?_⟩
  · show Function.update σ.loc x z i = _
    rw [Function.update_of_ne (by omega)]; exact a i hi
  · show Function.update σ.loc x z 22 = _
    rw [Function.update_of_ne (Ne.symm h22')]; exact c'
  · show Function.update σ.loc x z 26 = _
    rw [Function.update_of_ne (Ne.symm h26')]; exact d
  · show Function.update σ.loc x z 25 = _
    rw [Function.update_of_ne (Ne.symm h25')]; exact e

theorem h2c_round3 {lim : Limits} {P : Program} {d : ℕ} {D : H2CD} {r0 : Set ℤ}
    (hK : H2CK lim D r0) {m c rr j : ℕ} (hm : m < 2^(D.M+D.k)) (hc : c < 2^D.k*2^D.k)
    (hj : j < 2^D.M) (hrr : D.rkv m = (rr : ℤ)) {σ : State} {r : Set ℤ}
    (h20 : σ.loc 20 = (j : ℤ)) (hI : H2CI3 D r0 m c rr j σ r) :
    IEnds lim P d h2q3k1atcR3 σ r (2^D.M*68+46) (fun σ' r' => σ'.loc 20 = (j : ℤ) ∧
      H2CI3 D r0 m c rr (j+1) σ' r' ∧ H2CAg {21,22,27,28} σ σ') := by
  obtain ⟨hL, hCW, h22, h26, h25⟩ := hI
  have l9 : σ.loc 9 = D.scr := by simpa [frame] using hL.l (i := 9) (by decide)
  have l10 : σ.loc 10 = D.side := by simpa [frame] using hL.l (i := 10) (by decide)
  have hrk := hK.rk m hm
  rw [hrr] at hrk
  have hrB : rr < D.B := by exact_mod_cast hrk.2.2
  have hsw := hK.std.space_le
  have h100 := hK.std.const_le
  have hWd : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hsw
  have h1w : (1 : ℤ) ≤ lim.word := le_trans (by norm_num) h100
  have hlen : D.idx m c j 0 < 8^(D.M+D.k) := by
    have := h2ca_idx_lt (NL := 2^(D.M+D.k)) hm hc hj (Nat.two_pow_pos D.M)
    rwa [h2ca_eight] at this
  have hsp8 := hK.space_tb
  have hspace := hK.space
  have hpos := Nat.two_pow_pos D.M
  have hxor1 : (j ^^^ D.s) < 2^D.M := h2ca_xor_lt hj hK.s_lt
  -- the first table cell
  have hX1 := hK.x1 j hj
  have hX1o : D.tb+D.idx m c j 0 ≤ D.scr+j := by have := hK.o_scr; omega
  obtain ⟨hX1m, hX1l⟩ := hCW.ld hX1o hX1.2
  have hX1sp : D.scr+j < lim.space := by omega
  have ex1 : ESR lim σ r (M (v 9 +' v 20)) ((j ^^^ D.s : ℕ) : ℤ) := by
    have := ESR.load (ESR.addN (ESR.var l9) (ESR.var h20) (hWd _ hX1sp.le)) hX1sp hX1m hX1l
    rwa [hX1.1] at this
  have hS1 := h2ca_src_lt0 (rr := rr) (B := D.B) (C := 2^D.k*2^D.k) (A := 2^D.M) (c := c) hrB hc hxor1
  rw [← h2ca_four] at hS1
  have hS1' : D.src+(rr*(2^D.k*2^D.k)+c)*(2^D.M*2^D.M)+(j ^^^ D.s) < lim.space := by
    have := hK.e_src; omega
  have es1 : ESR lim σ r (v 26 +' M (v 9 +' v 20))
      ((D.src+(rr*(2^D.k*2^D.k)+c)*(2^D.M*2^D.M)+(j ^^^ D.s) : ℕ) : ℤ) :=
    ESR.addN (ESR.var h26) ex1 (hWd _ hS1'.le)
  refine IEnds.setG (x := 27) es1 (by simp only [Expr.cost]; omega) fun σ1 h27 hl1 hm1 => ?_
  -- the gate base
  have hgl : rr*2^D.M+j < D.B*2^D.M := h2ca_rA_lt hrB hj
  have hgb : D.gt+rr*2^D.M+(1-D.side)*j < lim.space := by
    have := h2ca_mul_le (a := 1-D.side) (b := j) (c := j) (by omega) le_rfl
    have := hK.e_gt; omega
  have e1s : ESR lim σ1 r (k 1 -' v 10) ((1-D.side : ℕ) : ℤ) :=
    ESR.subN (za := 1) (zb := D.side) (ESR.const (n := 1) h1w) (ESR.var (by rw [hl1 10 (by decide)]; exact l10))
      hK.side_le h1w
  have e1m : ESR lim σ1 r ((k 1 -' v 10) *' v 20) (((1-D.side)*j : ℕ) : ℤ) :=
    ESR.mulN e1s (ESR.var (by rw [hl1 20 (by decide)]; exact h20))
      (hWd _ (by have := h2ca_mul_le (a := 1-D.side) (b := j) (c := j) (by omega) le_rfl; omega))
  have e1a : ESR lim σ1 r (v 25 +' (k 1 -' v 10) *' v 20)
      ((D.gt+rr*2^D.M+(1-D.side)*j : ℕ) : ℤ) :=
    ESR.addN (ESR.var (by rw [hl1 25 (by decide)]; exact h25)) e1m (hWd _ hgb.le)
  refine IEnds.setG (x := 28) e1a (by simp only [Expr.cost]; omega) fun σ2 h28 hl2 hm2 => ?_
  have hI4 : H2CI4 D r0 m c j rr 0 σ2 r := by
    refine ⟨?_, ?_, ?_, ?_, h28⟩
    · refine hL.of_loc fun y hy => ?_
      rw [hl2 y (by omega), hl1 y (by omega)]
    · rw [hm2, hm1]; simpa using hCW
    · rw [hl2 22 (by decide), hl1 22 (by decide), h22]
    · rw [hl2 27 (by decide), h27]
  refine (h2c_loop4 hK hm hc hj hrr hI4).mono (by simp only [Expr.cost]; omega) ?_
  rintro σ' r' ⟨hq, hag⟩
  have hag1 : H2CAg {27} σ σ1 := H2CAg.of_set (by simp) hl1
  have hag2 : H2CAg {28} σ1 σ2 := H2CAg.of_set (by simp) hl2
  have hag12 : H2CAg {27,28} σ σ2 := hag1.trans hag2 (by decide)
  have hall : H2CAg {21,22,27,28} σ σ' := hag12.trans hag (by decide)
  have e : D.idx m c (j+1) 0 = D.idx m c j (2^D.M) := h2ca_idx_h1.symm
  have hl : ∀ y, y ∉ ({21,22,27,28} : Finset ℕ) → σ'.loc y = σ.loc y := hall
  refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_⟩, hall⟩
  · rw [hl 20 (by decide)]; exact h20
  · refine hL.of_loc fun y hy => ?_
    rw [hl y (by simp; omega)]
  · rw [e]; exact hq.2.1
  · rw [e, hq.2.2.1]
  · rw [hl 26 (by decide)]; exact h26
  · rw [hl 25 (by decide)]; exact h25

/-- The time of the `h1` loop. -/
def h2cT3 (A : ℕ) : ℕ := A*(A*68+54)+6

theorem h2c_loop3 {lim : Limits} {P : Program} {d : ℕ} {D : H2CD} {r0 : Set ℤ}
    (hK : H2CK lim D r0) {m c rr : ℕ} (hm : m < 2^(D.M+D.k)) (hc : c < 2^D.k*2^D.k)
    (hrr : D.rkv m = (rr : ℤ)) {σ : State} {r : Set ℤ} (hI : H2CI3 D r0 m c rr 0 σ r) :
    IEnds lim P d (Stmt.for 20 (v 11) h2q3k1atcR3) σ r (h2cT3 (2^D.M))
      (fun σ' r' => H2CI3 D r0 m c rr (2^D.M) σ' r' ∧ H2CAg {20,21,22,27,28} σ σ') := by
  have hsw := hK.std.space_le
  have hAs := h2ca_a_le D.M D.k
  have hsp8 := hK.space_tb
  refine h2c_for (i := 20) (n := 2^D.M) (B := 2^D.M*68+46)
    (fun j σ' r' => H2CI3 D r0 m c rr j σ' r' ∧ H2CAg {20,21,22,27,28} σ σ')
    ⟨hI.upd 20 (by omega) (by omega) (by omega) (by omega) _, fun y hy => by
      show Function.update σ.loc 20 0 y = _
      rw [Function.update_of_ne (by simp at hy; exact hy.1)]⟩ ?_ ?_ ?_ ?_
    (le_of_eq (by unfold h2cT3; simp only [Expr.cost]; ring))
  · intro j σ' r' z hq
    exact ⟨hq.1.upd 20 (by omega) (by omega) (by omega) (by omega) z, hq.2.upd (by simp) z⟩
  · intro j σ' r' hj h20 hq
    refine (h2c_round3 hK hm hc hj hrr h20 hq.1).mono le_rfl ?_
    rintro σ'' r'' ⟨a, b, c'⟩
    exact ⟨a, b, hq.2.trans c' (by decide)⟩
  · intro j σ' r' hj hq
    have l11 : σ'.loc 11 = ((2^D.M : ℕ) : ℤ) := by
      simpa [frame] using hq.1.1.l (i := 11) (by decide)
    exact ESR.var l11
  · exact le_trans (by exact_mod_cast (by omega : 2^D.M ≤ lim.space)) hsw

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aBandTopCellsR2` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2q3k1at_cellsLoop`, the `c` round and loop
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

/-- The invariant of the `c` loop. -/
def H2CI2 (D : H2CD) (r0 : Set ℤ) (m rr c : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  H2CL σ D ∧ H2CW (h2cF D) D.μ0 r0 D.tb (D.idx m c 0 0) σ.mem r ∧
  σ.loc 22 = ((D.tb+D.idx m c 0 0 : ℕ) : ℤ) ∧
  σ.loc 24 = ((D.src+rr*(2^D.k*2^D.k)*(2^D.M*2^D.M) : ℕ) : ℤ) ∧
  σ.loc 25 = ((D.gt+rr*2^D.M : ℕ) : ℤ)

theorem H2CI2.upd {D r0 m rr c σ r} (h : H2CI2 D r0 m rr c σ r) (x : ℕ) (hx : 18 ≤ x)
    (h22' : x ≠ 22) (h24' : x ≠ 24) (h25' : x ≠ 25) (z : ℤ) :
    H2CI2 D r0 m rr c ⟨Function.update σ.loc x z, σ.mem⟩ r := by
  obtain ⟨a, b, c', d, e⟩ := h
  refine ⟨fun i hi => ?_, b, ?_, ?_, ?_⟩
  · show Function.update σ.loc x z i = _
    rw [Function.update_of_ne (by omega)]; exact a i hi
  · show Function.update σ.loc x z 22 = _
    rw [Function.update_of_ne (Ne.symm h22')]; exact c'
  · show Function.update σ.loc x z 24 = _
    rw [Function.update_of_ne (Ne.symm h24')]; exact d
  · show Function.update σ.loc x z 25 = _
    rw [Function.update_of_ne (Ne.symm h25')]; exact e

theorem h2c_round2 {lim : Limits} {P : Program} {d : ℕ} {D : H2CD} {r0 : Set ℤ}
    (hK : H2CK lim D r0) {m rr c : ℕ} (hm : m < 2^(D.M+D.k)) (hc : c < 2^D.k*2^D.k)
    (hrr : D.rkv m = (rr : ℤ)) {σ : State} {r : Set ℤ}
    (h19 : σ.loc 19 = (c : ℤ)) (hI : H2CI2 D r0 m rr c σ r) :
    IEnds lim P d h2q3k1atcR2 σ r (h2cT3 (2^D.M)+10) (fun σ' r' => σ'.loc 19 = (c : ℤ) ∧
      H2CI2 D r0 m rr (c+1) σ' r' ∧ H2CAg {20,21,22,26,27,28} σ σ') := by
  obtain ⟨hL, hCW, h22, h24, h25⟩ := hI
  have l14 : σ.loc 14 = ((2^D.M*2^D.M : ℕ) : ℤ) := by
    simpa [frame] using hL.l (i := 14) (by decide)
  have hrk := hK.rk m hm
  rw [hrr] at hrk
  have hrB : rr < D.B := by exact_mod_cast hrk.2.2
  have hsw := hK.std.space_le
  have hWd : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hsw
  have hspace := hK.space
  have hS := h2ca_src_lt0 (rr := rr) (B := D.B) (C := 2^D.k*2^D.k) (A := 2^D.M) (c := c) (x1 := 0)
    hrB hc (Nat.two_pow_pos D.M)
  rw [← h2ca_four] at hS
  have hS' : D.src+rr*(2^D.k*2^D.k)*(2^D.M*2^D.M)+c*(2^D.M*2^D.M) < lim.space := by
    have := hK.e_src
    have e : (rr*(2^D.k*2^D.k)+c)*(2^D.M*2^D.M) =
      rr*(2^D.k*2^D.k)*(2^D.M*2^D.M)+c*(2^D.M*2^D.M) := by ring
    rw [e] at hS
    omega
  have hmul : c*(2^D.M*2^D.M) ≤ D.src+rr*(2^D.k*2^D.k)*(2^D.M*2^D.M)+c*(2^D.M*2^D.M) := by omega
  have e26 : ESR lim σ r (v 24 +' v 19 *' v 14)
      ((D.src+rr*(2^D.k*2^D.k)*(2^D.M*2^D.M)+c*(2^D.M*2^D.M) : ℕ) : ℤ) :=
    ESR.addN (ESR.var h24) (ESR.mulN (ESR.var h19) (ESR.var l14) (hWd _ (by omega))) (hWd _ hS'.le)
  refine IEnds.setG (x := 26) e26 (by simp only [Expr.cost]; omega) fun σ1 h26 hl1 hm1 => ?_
  have hI3 : H2CI3 D r0 m c rr 0 σ1 r := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine hL.of_loc fun y hy => ?_
      rw [hl1 y (by omega)]
    · rw [hm1]; exact hCW
    · rw [hl1 22 (by decide), h22]
    · rw [h26]; congr 1; ring
    · rw [hl1 25 (by decide), h25]
  refine (h2c_loop3 hK hm hc hrr hI3).mono (by simp only [Expr.cost]; omega) ?_
  rintro σ' r' ⟨hq, hag⟩
  have hag1 : H2CAg {26} σ σ1 := H2CAg.of_set (by simp) hl1
  have hall : H2CAg {20,21,22,26,27,28} σ σ' := hag1.trans hag (by decide)
  have hl : ∀ y, y ∉ ({20,21,22,26,27,28} : Finset ℕ) → σ'.loc y = σ.loc y := hall
  have e : D.idx m (c+1) 0 0 = D.idx m c (2^D.M) 0 := h2ca_idx_c.symm
  refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_⟩, hall⟩
  · rw [hl 19 (by decide)]; exact h19
  · refine hL.of_loc fun y hy => ?_
    rw [hl y (by simp; omega)]
  · rw [e]; exact hq.2.1
  · rw [e, hq.2.2.1]
  · rw [hl 24 (by decide)]; exact h24
  · exact hq.2.2.2.2

/-- The time of the `c` loop. -/
def h2cT2 (A C : ℕ) : ℕ := C*(h2cT3 A+18)+6

theorem h2c_loop2 {lim : Limits} {P : Program} {d : ℕ} {D : H2CD} {r0 : Set ℤ}
    (hK : H2CK lim D r0) {m rr : ℕ} (hm : m < 2^(D.M+D.k))
    (hrr : D.rkv m = (rr : ℤ)) {σ : State} {r : Set ℤ} (hI : H2CI2 D r0 m rr 0 σ r) :
    IEnds lim P d (Stmt.for 19 (v 15) h2q3k1atcR2) σ r (h2cT2 (2^D.M) (2^D.k*2^D.k))
      (fun σ' r' => H2CI2 D r0 m rr (2^D.k*2^D.k) σ' r' ∧ H2CAg {19,20,21,22,26,27,28} σ σ') := by
  have hsw := hK.std.space_le
  have hAs := h2ca_k_le D.M D.k
  have hsp8 := hK.space_tb
  refine h2c_for (i := 19) (n := 2^D.k*2^D.k) (B := h2cT3 (2^D.M)+10)
    (fun c σ' r' => H2CI2 D r0 m rr c σ' r' ∧ H2CAg {19,20,21,22,26,27,28} σ σ')
    ⟨hI.upd 19 (by omega) (by omega) (by omega) (by omega) _, fun y hy => by
      show Function.update σ.loc 19 0 y = _
      rw [Function.update_of_ne (by simp at hy; exact hy.1)]⟩ ?_ ?_ ?_ ?_
    (le_of_eq (by unfold h2cT2; simp only [Expr.cost]; ring))
  · intro j σ' r' z hq
    exact ⟨hq.1.upd 19 (by omega) (by omega) (by omega) (by omega) z, hq.2.upd (by simp) z⟩
  · intro j σ' r' hj h19 hq
    refine (h2c_round2 hK hm hj hrr h19 hq.1).mono le_rfl ?_
    rintro σ'' r'' ⟨a, b, c'⟩
    exact ⟨a, b, hq.2.trans c' (by decide)⟩
  · intro j σ' r' hj hq
    have l15 : σ'.loc 15 = ((2^D.k*2^D.k : ℕ) : ℤ) := by
      simpa [frame] using hq.1.1.l (i := 15) (by decide)
    exact ESR.var l15
  · exact le_trans (by exact_mod_cast (by omega : 2^D.k*2^D.k ≤ lim.space)) hsw

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aBandTopCellsR1` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2q3k1at_cellsLoop`, the block of one mask
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

/-- The invariant of the `m` loop. -/
def H2CI1 (D : H2CD) (r0 : Set ℤ) (m : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  H2CL σ D ∧ H2CW (h2cF D) D.μ0 r0 D.tb (D.idx m 0 0 0) σ.mem r ∧
  σ.loc 22 = ((D.tb+D.idx m 0 0 0 : ℕ) : ℤ)

theorem H2CI1.upd {D r0 m σ r} (h : H2CI1 D r0 m σ r) (x : ℕ) (hx : 18 ≤ x) (h22' : x ≠ 22)
    (z : ℤ) : H2CI1 D r0 m ⟨Function.update σ.loc x z, σ.mem⟩ r := by
  obtain ⟨a, b, c'⟩ := h
  refine ⟨fun i hi => ?_, b, ?_⟩
  · show Function.update σ.loc x z i = _
    rw [Function.update_of_ne (by omega)]; exact a i hi
  · show Function.update σ.loc x z 22 = _
    rw [Function.update_of_ne (Ne.symm h22')]; exact c'

/-- The time of a good block. -/
def h2cTm (A C : ℕ) : ℕ := h2cT2 A C+30

/-- A block of a good mask (rank `rr`). -/
theorem h2c_main {lim : Limits} {P : Program} {d : ℕ} {D : H2CD} {r0 : Set ℤ}
    (hK : H2CK lim D r0) {m rr : ℕ} (hm : m < 2^(D.M+D.k)) (hrr : D.rkv m = (rr : ℤ))
    {σ : State} {r : Set ℤ} (h23 : σ.loc 23 = (rr : ℤ)) (hI : H2CI1 D r0 m σ r) :
    IEnds lim P d h2q3k1atcMain σ r (h2cTm (2^D.M) (2^D.k*2^D.k))
      (fun σ' r' => H2CI1 D r0 (m+1) σ' r' ∧ H2CAg {19,20,21,22,24,25,26,27,28} σ σ') := by
  obtain ⟨hL, hCW, h22⟩ := hI
  have l4 : σ.loc 4 = D.src := by simpa [frame] using hL.l (i := 4) (by decide)
  have l5 : σ.loc 5 = D.gt := by simpa [frame] using hL.l (i := 5) (by decide)
  have l11 : σ.loc 11 = ((2^D.M : ℕ) : ℤ) := by simpa [frame] using hL.l (i := 11) (by decide)
  have l14 : σ.loc 14 = ((2^D.M*2^D.M : ℕ) : ℤ) := by simpa [frame] using hL.l (i := 14) (by decide)
  have l15 : σ.loc 15 = ((2^D.k*2^D.k : ℕ) : ℤ) := by simpa [frame] using hL.l (i := 15) (by decide)
  have hrk := hK.rk m hm
  rw [hrr] at hrk
  have hrB : rr < D.B := by exact_mod_cast hrk.2.2
  have hsw := hK.std.space_le
  have hWd : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hsw
  have hspace := hK.space
  have hpos := Nat.two_pow_pos D.M
  have hposk : 0 < 2^D.k*2^D.k := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  have hm24 := h2ca_main24 (rr := rr) (B := D.B) (C := 2^D.k*2^D.k) (A := 2^D.M) hrB hposk hpos
  rw [← h2ca_four] at hm24
  have hsrc := hK.e_src
  have hgt := hK.e_gt
  have hgl : rr*2^D.M+0 < D.B*2^D.M := h2ca_rA_lt hrB hpos
  have e24 : ESR lim σ r (v 4 +' v 23 *' v 15 *' v 14)
      ((D.src+rr*(2^D.k*2^D.k)*(2^D.M*2^D.M) : ℕ) : ℤ) :=
    ESR.addN (ESR.var l4) (ESR.mulN (ESR.mulN (ESR.var h23) (ESR.var l15) (hWd _ (by omega)))
      (ESR.var l14) (hWd _ (by omega))) (hWd _ (by omega))
  refine IEnds.setG (x := 24) e24 (by unfold h2cTm; simp only [Expr.cost]; omega) fun σ1 h24 hl1 hm1 => ?_
  have e25 : ESR lim σ1 r (v 5 +' v 23 *' v 11) ((D.gt+rr*2^D.M : ℕ) : ℤ) :=
    ESR.addN (ESR.var (by rw [hl1 5 (by decide)]; exact l5))
      (ESR.mulN (ESR.var (by rw [hl1 23 (by decide)]; exact h23))
        (ESR.var (by rw [hl1 11 (by decide)]; exact l11)) (hWd _ (by omega))) (hWd _ (by omega))
  refine IEnds.setG (x := 25) e25 (by unfold h2cTm; simp only [Expr.cost]; omega) fun σ2 h25 hl2 hm2 => ?_
  have hI2 : H2CI2 D r0 m rr 0 σ2 r := by
    refine ⟨?_, ?_, ?_, ?_, h25⟩
    · refine hL.of_loc fun y hy => ?_
      rw [hl2 y (by omega), hl1 y (by omega)]
    · rw [hm2, hm1]; exact hCW
    · rw [hl2 22 (by decide), hl1 22 (by decide), h22]
    · rw [hl2 24 (by decide), h24]
  refine (h2c_loop2 hK hm hrr hI2).mono (by unfold h2cTm; simp only [Expr.cost]; omega) ?_
  rintro σ' r' ⟨hq, hag⟩
  have hag1 : H2CAg {24} σ σ1 := H2CAg.of_set (by simp) hl1
  have hag2 : H2CAg {25} σ1 σ2 := H2CAg.of_set (by simp) hl2
  have hag12 : H2CAg {24,25} σ σ2 := hag1.trans hag2 (by decide)
  have hall : H2CAg {19,20,21,22,24,25,26,27,28} σ σ' := hag12.trans hag (by decide)
  have hl : ∀ y, y ∉ ({19,20,21,22,24,25,26,27,28} : Finset ℕ) → σ'.loc y = σ.loc y := hall
  have e : D.idx (m+1) 0 0 0 = D.idx m (2^D.k*2^D.k) 0 0 := h2ca_idx_m.symm
  refine ⟨⟨?_, ?_, ?_⟩, hall⟩
  · refine hL.of_loc fun y hy => ?_
    rw [hl y (by simp; omega)]
  · rw [e]; exact hq.2.1
  · rw [e, hq.2.2.1]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aBandTopCellsR0` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2q3k1at_cellsLoop`, the `m` round and loop
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

/-- The invariant of the zero loop. -/
def H2CIz (D : H2CD) (r0 : Set ℤ) (m z : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  H2CL σ D ∧ H2CW (h2cF D) D.μ0 r0 D.tb (D.idx m 0 0 0 + z) σ.mem r ∧
  σ.loc 22 = ((D.tb+(D.idx m 0 0 0 + z) : ℕ) : ℤ)

theorem H2CIz.upd {D r0 m z σ r} (h : H2CIz D r0 m z σ r) (x : ℕ) (hx : 18 ≤ x) (h22' : x ≠ 22)
    (v : ℤ) : H2CIz D r0 m z ⟨Function.update σ.loc x v, σ.mem⟩ r := by
  obtain ⟨a, b, c'⟩ := h
  refine ⟨fun i hi => ?_, b, ?_⟩
  · show Function.update σ.loc x v i = _
    rw [Function.update_of_ne (by omega)]; exact a i hi
  · show Function.update σ.loc x v 22 = _
    rw [Function.update_of_ne (Ne.symm h22')]; exact c'

theorem h2cF_zero (D : H2CD) {m z : ℕ} (hneg : D.rkv m < 0)
    (hz : z < 2^D.k*2^D.k*(2^D.M*2^D.M)) : h2cF D (D.idx m 0 0 0 + z) = 0 := by
  unfold h2cF
  rw [h2ca_idx_zero3, (h2ca_dm (q := m) hz).1]
  unfold h2cV
  simp [hneg]

theorem h2c_roundz {lim : Limits} {P : Program} {d : ℕ} {D : H2CD} {r0 : Set ℤ}
    (hK : H2CK lim D r0) {m z : ℕ} (hm : m < 2^(D.M+D.k)) (hneg : D.rkv m < 0)
    (hz : z < 2^D.k*2^D.k*(2^D.M*2^D.M)) {σ : State} {r : Set ℤ} (hI : H2CIz D r0 m z σ r) :
    IEnds lim P d h2q3k1atcZ σ r 20 (fun σ' r' => H2CIz D r0 m (z+1) σ' r' ∧ H2CAg {22} σ σ') := by
  obtain ⟨hL, hCW, h22⟩ := hI
  have hsw := hK.std.space_le
  have h100 := hK.std.const_le
  have h0w : ((0 : ℕ) : ℤ) ≤ lim.word := le_trans (by norm_num) h100
  have h1w : (1 : ℤ) ≤ lim.word := le_trans (by norm_num) h100
  have hlen : D.idx m 0 0 0 + z < 8^(D.M+D.k) := by
    have := h2ca_z_lt (NL := 2^(D.M+D.k)) (A := 2^D.M) (C := 2^D.k*2^D.k) hm hz
    rwa [h2ca_eight] at this
  have hsp8 := hK.space_tb
  have hb : D.tb+(D.idx m 0 0 0 + z) < lim.space := by omega
  refine IEnds.l2vsSeq (T₁ := 10) (Q₁ := fun σ' r' => σ'.loc = σ.loc ∧
    H2CW (h2cF D) D.μ0 r0 D.tb (D.idx m 0 0 0 + z+1) σ'.mem r') ?_ ?_ (by omega)
  · refine IEnds.h2cStore hCW (ESR.var h22) ?_ hb (by simp only [Expr.cost]; omega)
    rw [h2cF_zero D hneg hz]
    exact ESR.const h0w
  · rintro σ' r' ⟨hl, hW'⟩
    refine IEnds.h2cPtr (w := D.tb+(D.idx m 0 0 0 + z)) (by rw [hl]; exact h22) (by omega) h1w hsw
      (by omega) fun σ'' h22'' hl'' hm'' => ?_
    refine ⟨⟨?_, ?_, ?_⟩, fun y hy => by rw [hl'' y (by simpa using hy), hl]⟩
    · refine hL.of_loc fun y hy => ?_
      rw [hl'' y (by omega), hl]
    · rw [hm'']; exact hW'
    · rw [h22'']; push_cast; ring

/-- The time of the zero loop. -/
def h2cTz (S : ℕ) : ℕ := S*28+6

theorem h2c_loopz {lim : Limits} {P : Program} {d : ℕ} {D : H2CD} {r0 : Set ℤ}
    (hK : H2CK lim D r0) {m : ℕ} (hm : m < 2^(D.M+D.k)) (hneg : D.rkv m < 0)
    {σ : State} {r : Set ℤ} (hI : H2CI1 D r0 m σ r) :
    IEnds lim P d (Stmt.for 19 (v 16) h2q3k1atcZ) σ r (h2cTz (2^D.k*2^D.k*(2^D.M*2^D.M)))
      (fun σ' r' => H2CI1 D r0 (m+1) σ' r' ∧ H2CAg {19,22} σ σ') := by
  have hsw := hK.std.space_le
  have hAs := h2ca_S3_le D.M D.k
  have hsp8 := hK.space_tb
  have hI0 : H2CIz D r0 m 0 σ r := by
    obtain ⟨a, b, c'⟩ := hI
    exact ⟨a, by simpa using b, by simpa using c'⟩
  have key : IEnds lim P d (Stmt.for 19 (v 16) h2q3k1atcZ) σ r (h2cTz (2^D.k*2^D.k*(2^D.M*2^D.M)))
      (fun σ' r' => H2CIz D r0 m (2^D.k*2^D.k*(2^D.M*2^D.M)) σ' r' ∧ H2CAg {19,22} σ σ') := by
    refine h2c_for (i := 19) (n := 2^D.k*2^D.k*(2^D.M*2^D.M)) (B := 20)
      (fun z σ' r' => H2CIz D r0 m z σ' r' ∧ H2CAg {19,22} σ σ')
      ⟨hI0.upd 19 (by omega) (by omega) _, fun y hy => by
        show Function.update σ.loc 19 0 y = _
        rw [Function.update_of_ne (by simp at hy; exact hy.1)]⟩ ?_ ?_ ?_ ?_
      (le_of_eq (by unfold h2cTz; simp only [Expr.cost]; try ring))
    · intro j σ' r' z hq
      exact ⟨hq.1.upd 19 (by omega) (by omega) z, hq.2.upd (by simp) z⟩
    · intro j σ' r' hj h19 hq
      refine (h2c_roundz hK hm hneg hj hq.1).mono le_rfl ?_
      rintro σ'' r'' ⟨a, c'⟩
      exact ⟨by rw [c' 19 (by decide)]; exact h19, a, hq.2.trans c' (by decide)⟩
    · intro j σ' r' hj hq
      have l16 : σ'.loc 16 = ((2^D.k*2^D.k*(2^D.M*2^D.M) : ℕ) : ℤ) := by
        simpa [frame] using hq.1.1.l (i := 16) (by decide)
      exact ESR.var l16
    · exact le_trans (by exact_mod_cast (by omega : 2^D.k*2^D.k*(2^D.M*2^D.M) ≤ lim.space)) hsw
  refine key.mono le_rfl ?_
  rintro σ' r' ⟨⟨a, b, c'⟩, hag⟩
  have e : D.idx (m+1) 0 0 0 = D.idx m 0 0 0 + 2^D.k*2^D.k*(2^D.M*2^D.M) := h2ca_idx_z.symm
  exact ⟨⟨a, by rw [e]; exact b, by rw [e]; exact c'⟩, hag⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aBandTopCellsM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2q3k1at_cellsLoop`, the `m` round and loop
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

/-- The time of one `m` round. -/
def h2cT1 (A C : ℕ) : ℕ := h2cTz (C*(A*A))+h2cTm A C+40

theorem h2c_round1 {lim : Limits} {P : Program} {d : ℕ} {D : H2CD} {r0 : Set ℤ}
    (hK : H2CK lim D r0) {m : ℕ} (hm : m < 2^(D.M+D.k)) {σ : State} {r : Set ℤ}
    (h18 : σ.loc 18 = (m : ℤ)) (hI : H2CI1 D r0 m σ r) :
    IEnds lim P d h2q3k1atcR1 σ r (h2cT1 (2^D.M) (2^D.k*2^D.k)) (fun σ' r' =>
      σ'.loc 18 = (m : ℤ) ∧ H2CI1 D r0 (m+1) σ' r' ∧
      H2CAg {19,20,21,22,23,24,25,26,27,28} σ σ') := by
  have hI0 := hI
  obtain ⟨hL, hCW, h22⟩ := hI
  have l3 : σ.loc 3 = D.rk := by simpa [frame] using hL.l (i := 3) (by decide)
  have hrk := hK.rk m hm
  have hsw := hK.std.space_le
  have h100 := hK.std.const_le
  have hWd : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hsw
  have h0w : ((0 : ℕ) : ℤ) ≤ lim.word := le_trans (by norm_num) h100
  have hlen : D.idx m 0 0 0 < 8^(D.M+D.k) := by
    have := h2ca_z_lt (NL := 2^(D.M+D.k)) (A := 2^D.M) (C := 2^D.k*2^D.k) hm
      (Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))
        (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))) (z := 0)
    rw [h2ca_eight] at this
    simpa using this
  have hsp8 := hK.space_tb
  have hrksp : D.rk+m < lim.space := by
    have := hK.e_rk; have := hK.space; have := Nat.two_pow_pos D.M
    have : m < 2^(D.M+D.k) := hm
    omega
  have hrko : D.tb+D.idx m 0 0 0 ≤ D.rk+m := by have := hK.o_rk; omega
  obtain ⟨hrm, hrl⟩ := hCW.ld hrko hrk.2.1
  have e23 : ESR lim σ r (M (v 3 +' v 18)) (D.rkv m) := by
    have := ESR.load (ESR.addN (ESR.var l3) (ESR.var h18) (hWd _ hrksp.le)) hrksp hrm hrl
    rwa [hrk.1] at this
  refine IEnds.setG (x := 23) e23 (by unfold h2cT1; simp only [Expr.cost]; omega)
    fun σ1 h23 hl1 hm1 => ?_
  have hI1 : H2CI1 D r0 m σ1 r := by
    refine ⟨hL.of_loc fun y hy => ?_, by rw [hm1]; exact hCW, ?_⟩
    · rw [hl1 y (by omega)]
    · rw [hl1 22 (by decide)]; exact h22
  have hag1 : H2CAg {23} σ σ1 := H2CAg.of_set (by simp) hl1
  refine IEnds.l2vsIteLt (ESR.var h23) (ESR.const h0w) (fun hneg => ?_) (fun hnn => ?_)
    (by unfold h2cT1; simp only [Expr.cost, Cond.cost]; omega)
  · have hneg' : D.rkv m < 0 := by simpa using hneg
    refine (h2c_loopz hK hm hneg' hI1).mono (by unfold h2cT1; simp only [Expr.cost]; omega) ?_
    rintro σ' r' ⟨hq, hag⟩
    have hall : H2CAg {19,20,21,22,23,24,25,26,27,28} σ σ' :=
      hag1.trans hag (by decide)
    exact ⟨by rw [hall 18 (by decide)]; exact h18, hq, hall⟩
  · have hnn' : 0 ≤ D.rkv m := by simpa using hnn
    have hrr : D.rkv m = ((D.rkv m).toNat : ℤ) := (Int.toNat_of_nonneg hnn').symm
    refine (h2c_main hK hm hrr (by rw [h23]; exact hrr) hI1).mono
      (by unfold h2cT1; simp only [Expr.cost]; omega) ?_
    rintro σ' r' ⟨hq, hag⟩
    have hall : H2CAg {19,20,21,22,23,24,25,26,27,28} σ σ' :=
      hag1.trans hag (by decide)
    exact ⟨by rw [hall 18 (by decide)]; exact h18, hq, hall⟩

/-- The time of the `m` loop. -/
def h2cTL (NL A C : ℕ) : ℕ := NL*(h2cT1 A C+8)+6

theorem h2c_loop1 {lim : Limits} {P : Program} {d : ℕ} {D : H2CD} {r0 : Set ℤ}
    (hK : H2CK lim D r0) {σ : State} {r : Set ℤ} (hI : H2CI1 D r0 0 σ r) :
    IEnds lim P d (Stmt.for 18 (v 13) h2q3k1atcR1) σ r
      (h2cTL (2^(D.M+D.k)) (2^D.M) (2^D.k*2^D.k))
      (fun σ' r' => H2CI1 D r0 (2^(D.M+D.k)) σ' r') := by
  have hsw := hK.std.space_le
  have hAs := h2ca_L_le D.M D.k
  have hsp8 := hK.space_tb
  have key : IEnds lim P d (Stmt.for 18 (v 13) h2q3k1atcR1) σ r
      (h2cTL (2^(D.M+D.k)) (2^D.M) (2^D.k*2^D.k))
      (fun σ' r' => H2CI1 D r0 (2^(D.M+D.k)) σ' r' ∧
        H2CAg {18,19,20,21,22,23,24,25,26,27,28} σ σ') := by
    refine h2c_for (i := 18) (n := 2^(D.M+D.k)) (B := h2cT1 (2^D.M) (2^D.k*2^D.k))
      (fun m σ' r' => H2CI1 D r0 m σ' r' ∧ H2CAg {18,19,20,21,22,23,24,25,26,27,28} σ σ')
      ⟨hI.upd 18 (by omega) (by omega) _, fun y hy => by
        show Function.update σ.loc 18 0 y = _
        rw [Function.update_of_ne (by simp at hy; exact hy.1)]⟩ ?_ ?_ ?_ ?_
      (le_of_eq (by unfold h2cTL; simp only [Expr.cost]; try ring))
    · intro j σ' r' z hq
      exact ⟨hq.1.upd 18 (by omega) (by omega) z, hq.2.upd (by simp) z⟩
    · intro j σ' r' hj h18 hq
      refine (h2c_round1 hK hj h18 hq.1).mono le_rfl ?_
      rintro σ'' r'' ⟨a, b, c'⟩
      exact ⟨a, b, hq.2.trans c' (by decide)⟩
    · intro j σ' r' hj hq
      have l13 : σ'.loc 13 = ((2^(D.M+D.k) : ℕ) : ℤ) := by
        simpa [frame] using hq.1.1.l (i := 13) (by decide)
      exact ESR.var l13
    · exact le_trans (by exact_mod_cast (by omega : 2^(D.M+D.k) ≤ lim.space)) hsw
  exact key.mono le_rfl fun σ' r' h => h.1

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aBandTopCellsPost` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2q3k1at_cellsLoop`, the postcondition from the written prefix
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

theorem h2c_post_cell {lim : Limits} {D : H2CD} {r0 : Set ℤ} (hK : H2CK lim D r0) {mem : ℕ → ℤ}
    (hμ : ∀ y, (y < D.scr ∨ D.scr+2*(2^D.M+3*D.M) ≤ y) → D.μ0 y = mem y) {μ' : ℕ → ℤ}
    {r' : Set ℤ} (hW : H2CW (h2cF D) D.μ0 r0 D.tb (8^(D.M+D.k)) μ' r') :
    ∀ m < 2^(D.M+D.k), ∀ nb < 2^D.k, ∀ a < 2^D.k, ∀ h1 < 2^D.M, ∀ h2 < 2^D.M,
      μ' (D.tb+(m*4^(D.M+D.k)+(nb*2^D.k+a)*4^D.M+h1*2^D.M+h2)) =
        if D.rkv m < 0 then 0 else
          mem (D.gt+(D.rkv m).toNat*2^D.M+(if D.side = 1 then h2 else h1)) *
          mem (D.src+((((D.rkv m).toNat*2^D.k+nb)*2^D.k+a)*4^D.M+(h1 ^^^ D.s)+
            2^D.M*(h2 ^^^ D.t))) := by
  intro m hm nb hnb a ha h1 hh1 h2 hh2
  have hc := h2ca_c_lt hnb ha
  rw [h2ca_idx_spec]
  have hlt : D.idx m (nb*2^D.k+a) h1 h2 < 8^(D.M+D.k) := by
    have := h2ca_idx_lt (NL := 2^(D.M+D.k)) hm hc hh1 hh2
    rwa [h2ca_eight] at this
  have hcell := (hW.1 _ hlt).1
  rw [h2cF_idx D hc hh1 hh2] at hcell
  rw [hcell]
  by_cases hneg : D.rkv m < 0
  · simp [h2cV, hneg]
  · have hnn : 0 ≤ D.rkv m := not_lt.mp hneg
    have hrk := hK.rk m hm
    have hrB : (D.rkv m).toNat < D.B := by
      have := hrk.2.2; omega
    have hx : (if D.side = 1 then h2 else h1) < 2^D.M := by split_ifs <;> assumption
    generalize hxe : (if D.side = 1 then h2 else h1) = x at hx
    have hGlt := h2ca_rA_lt hrB hx
    have hG := hK.gt _ hGlt
    have hGe : D.gt+(D.rkv m).toNat*2^D.M+x = D.gt+((D.rkv m).toNat*2^D.M+x) := by omega
    have hGsc : D.gt+((D.rkv m).toNat*2^D.M+x) < D.scr := by have := hK.e_gt; omega
    have hx1 : (h1 ^^^ D.s) < 2^D.M := h2ca_xor_lt hh1 hK.s_lt
    have hx2 : (h2 ^^^ D.t) < 2^D.M := h2ca_xor_lt hh2 hK.t_lt
    have hSlt := h2ca_src_lt (rr := (D.rkv m).toNat) (B := D.B) (C := 2^D.k*2^D.k) (A := 2^D.M)
      (c := nb*2^D.k+a) hrB hc hx1 hx2
    rw [← h2ca_four] at hSlt
    have hSsc : D.src+(((D.rkv m).toNat*(2^D.k*2^D.k)+(nb*2^D.k+a))*(2^D.M*2^D.M)+(h1 ^^^ D.s)+
        2^D.M*(h2 ^^^ D.t)) < D.scr := by have := hK.e_src; omega
    rw [h2ca_src_spec]
    have hSe : D.src+((D.rkv m).toNat*(2^D.k*2^D.k)+(nb*2^D.k+a))*(2^D.M*2^D.M)+(h1 ^^^ D.s)+
        2^D.M*(h2 ^^^ D.t) = D.src+(((D.rkv m).toNat*(2^D.k*2^D.k)+(nb*2^D.k+a))*(2^D.M*2^D.M)+
        (h1 ^^^ D.s)+2^D.M*(h2 ^^^ D.t)) := by omega
    have hSsc' : D.src+((D.rkv m).toNat*(2^D.k*2^D.k)+(nb*2^D.k+a))*(2^D.M*2^D.M)+(h1 ^^^ D.s)+
        2^D.M*(h2 ^^^ D.t) < D.scr := by rw [hSe]; exact hSsc
    have hmS := (hμ _ (Or.inl hSsc')).symm
    have hmG := (hμ (D.gt+(D.rkv m).toNat*2^D.M+x) (Or.inl (by omega))).symm
    simp only [h2cV, if_neg hneg, hxe]
    rw [hmS, hmG, hGe]
    rcases hG.2 with h | h <;> simp [h]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aBandTopCellsTime` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2q3k1at_cellsLoop`, the time bound
-/

namespace APSPResearch
namespace Frontier

set_option autoImplicit false

theorem h2c_time {NL A C : ℕ} (hNL : 1 ≤ NL) (hA : 1 ≤ A) (hC : 1 ≤ C) :
    h2cTL NL A C ≤ 300*(NL*(C*(A*A))) := by
  have hAA : 1 ≤ A*A := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hS : 1 ≤ C*(A*A) := Nat.mul_le_mul hC hAA
  have hN : 1 ≤ NL*(C*(A*A)) := Nat.mul_le_mul hNL hS
  have h3 : h2cT3 A ≤ 128*(A*A) := by
    unfold h2cT3; nlinarith
  have h2 : h2cT2 A C ≤ 152*(C*(A*A)) := by
    unfold h2cT2; nlinarith
  have h1 : h2cT1 A C ≤ 256*(C*(A*A)) := by
    unfold h2cT1 h2cTm h2cTz; nlinarith
  unfold h2cTL
  nlinarith

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aBandTopCellsRun` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2q3k1at_cellsLoop`, the procedure body (setup, two `xor` calls, loops)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

theorem h2c_pow_get {μ : ℕ → ℤ} {pw n i : ℕ} (hpw : Seg μ pw (powList 2 n)) (hi : i < n) :
    μ (pw+i) = ((2^i : ℕ) : ℤ) := by
  have := hpw i (by simpa [powList] using hi)
  simpa [powList] using this

theorem h2c_pow_seg {μ : ℕ → ℤ} {pw n m : ℕ} (hpw : Seg μ pw (powList 2 n)) (hm : m ≤ n) :
    Seg μ pw (powList 2 m) := by
  intro i hi
  have := hpw i (by simp [powList] at hi ⊢; omega)
  simpa [powList] using this

theorem h2c_dense {r : Set ℤ} {b n : ℕ} {N : ℤ} (hN : N = (n : ℤ)) (h : oracleLightDenseSpan r (b : ℤ) N) :
    ∀ i < n, ((b+i : ℕ) : ℤ) ∈ r := fun i hi => by
  have := h (i : ℤ) (by positivity) (by rw [hN]; exact_mod_cast hi)
  simpa using this

theorem h2c_dense' {r : Set ℤ} {b n : ℕ} {N : ℤ} (hN : N = (n : ℤ))
    (h : ∀ i < n, ((b+i : ℕ) : ℤ) ∈ r) : oracleLightDenseSpan r (b : ℤ) N := by
  intro i hi0 hi1
  lift i to ℕ using hi0
  rw [hN] at hi1
  simpa using h i (by exact_mod_cast hi1)

theorem h2c_stage {n : ℕ} {σ σ' : State} {D : H2CD} {z : ℤ} (hn : H2CLn n σ D)
    (hz : frame (h2cLst D) n = z) (h : σ'.loc n = z) (hl : ∀ y, y ≠ n → σ'.loc y = σ.loc y) :
    H2CLn (n+1) σ' D := fun i hi => by
  by_cases e : i = n
  · subst e; rw [h, hz]
  · rw [hl i e]; exact hn i (by omega)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aBandTopCellsRunC` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2q3k1at_cellsLoop`, the facts after the two `xor` calls
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

theorem h2c_K {lim : Limits} {M k tb rk src gt s t pw scr side B : ℕ} {rkv mem μ1 μ2 : ℕ → ℤ}
    {live r1 r2 : Set ℤ} (hS : Std lim) (hw : ((2^(3*(M+k)+3) : ℕ) : ℤ) ≤ lim.word)
    (hs : s < 2^M) (ht : t < 2^M) (hside : side ≤ 1)
    (hrk : ∀ m < 2^(M+k), mem (rk+m) = rkv m ∧ rkv m < (B : ℤ))
    (hrkd : oracleLightDenseSpan live (rk : ℤ) ((2 : ℤ)^(M+k)))
    (hsrcd : oracleLightDenseSpan live (src : ℤ) ((B : ℤ)*(4 : ℤ)^(M+k)))
    (hgtd : oracleLightDenseSpan live (gt : ℤ) ((B : ℤ)*(2 : ℤ)^M))
    (hgate : ∀ i < B*2^M, mem (gt+i) = 0 ∨ mem (gt+i) = 1)
    (o_rk : tb+8^(M+k) ≤ rk) (o_src : tb+8^(M+k) ≤ src) (o_gt : tb+8^(M+k) ≤ gt)
    (o_scr : tb+8^(M+k) ≤ scr) (e_rk : rk+2^(M+k) ≤ scr) (e_src : src+B*4^(M+k) ≤ scr)
    (e_gt : gt+B*2^M ≤ scr) (hsp : scr+2*(2^M+3*M) ≤ lim.space) (hsptb : tb+8^(M+k) ≤ lim.space)
    (hR1 : (∀ y, Outside scr (2^M+3*M) y → μ1 y = mem y) ∧ live ⊆ r1 ∧
      oracleLightDenseSpan r1 (scr : ℤ) ((2^M : ℕ) : ℤ) ∧ ∀ h < 2^M, μ1 (scr+h) = ((h ^^^ s : ℕ) : ℤ))
    (hR2 : (∀ y, Outside (scr+(2^M+3*M)) (2^M+3*M) y → μ2 y = μ1 y) ∧ r1 ⊆ r2 ∧
      oracleLightDenseSpan r2 ((scr+(2^M+3*M) : ℕ) : ℤ) ((2^M : ℕ) : ℤ) ∧
      ∀ h < 2^M, μ2 (scr+(2^M+3*M)+h) = ((h ^^^ t : ℕ) : ℤ)) :
    H2CK lim ⟨M, k, tb, rk, src, gt, s, t, pw, scr, side, B, rkv, μ2⟩ r2 ∧
      (∀ y, (y < scr ∨ scr+2*(2^M+3*M) ≤ y) → μ2 y = mem y) ∧ live ⊆ r2 := by
  have hpos := Nat.two_pow_pos M
  have hfr : ∀ y, (y < scr ∨ scr+2*(2^M+3*M) ≤ y) → μ2 y = mem y := fun y hy => by
    rw [hR2.1 y (by unfold Outside; omega), hR1.1 y (by unfold Outside; omega)]
  have hsub : live ⊆ r2 := hR1.2.1.trans hR2.2.1
  have hrk' := h2c_dense (b := rk) (n := 2^(M+k)) (N := (2 : ℤ)^(M+k)) (by push_cast; rfl) hrkd
  have hsrc' := h2c_dense (b := src) (n := B*4^(M+k)) (N := (B : ℤ)*(4 : ℤ)^(M+k))
    (by push_cast; rfl) hsrcd
  have hgt' := h2c_dense (b := gt) (n := B*2^M) (N := (B : ℤ)*(2 : ℤ)^M) (by push_cast; rfl) hgtd
  have hx1 := h2c_dense (b := scr) (n := 2^M) (N := ((2^M : ℕ) : ℤ)) rfl hR1.2.2.1
  have hx2 := h2c_dense (b := scr+(2^M+3*M)) (n := 2^M) (N := ((2^M : ℕ) : ℤ)) rfl hR2.2.2.1
  refine ⟨⟨hS, hw, hs, ht, hside, fun m hm => ?_, fun i hi => hsub (hsrc' i hi),
    fun i hi => ⟨hsub (hgt' i hi), ?_⟩, fun h hh => ?_, fun h hh => ?_, o_rk, o_src, o_gt, o_scr,
    e_rk, e_src, e_gt, hsp, hsptb⟩, hfr, hsub⟩
  · have hm : m < 2^(M+k) := hm
    refine ⟨?_, hsub (hrk' m hm), (hrk m hm).2⟩
    show μ2 (rk+m) = rkv m
    rw [hfr (rk+m) (Or.inl (by omega)), (hrk m hm).1]
  · have hi : i < B*2^M := hi
    show μ2 (gt+i) = 0 ∨ μ2 (gt+i) = 1
    rw [hfr (gt+i) (Or.inl (by omega))]; exact hgate i hi
  · have hh : h < 2^M := hh
    refine ⟨?_, hR2.2.1 (hx1 h hh)⟩
    show μ2 (scr+h) = _
    rw [hR2.1 (scr+h) (by unfold Outside; omega), hR1.2.2.2 h hh]
  · have hh : h < 2^M := hh
    exact ⟨hR2.2.2.2 h hh, hx2 h hh⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aBandTopCellsRunB` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2q3k1at_cellsLoop`, the procedure (setup and two `xor` calls)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

set_option maxHeartbeats 4000000 in
theorem h2c_run {c0 x p : ℕ} {P : Program} (hbody : P[p]? = some (h2q3k1atcBody x))
    (hX : H2Q3K1atXorSpec c0 x P) : H2Q3K1atCellsSpec (2*c0+500) p P := by
  intro lim d M k tb rk src gt s t pw scr side B rkv mem live hS hd hw hs ht hside hseg hden hrk
    hrkd hsrcd hgtd hgate o_pw o_rk o_src o_gt e_pw e_rk e_src e_gt hsp hsptb
  refine IMeets.of_body hbody ?_
  have hsw := hS.space_le
  have h100 := hS.const_le
  have hWd : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hsw
  have hA8 := h2ca_a_le M k
  have hAA8 := h2ca_sq_le M k
  have hK8 := h2ca_k_le M k
  have hL8 := h2ca_L_le M k
  have hS8 := h2ca_S3_le M k
  have hpos := Nat.two_pow_pos M
  have hspM : scr+(2^M+3*M) ≤ lim.space := by omega
  have hTL := h2c_time (NL := 2^(M+k)) (A := 2^M) (C := 2^k*2^k) (Nat.two_pow_pos _)
    hpos (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))
  rw [h2ca_eight] at hTL
  have hXb : c0*((M+1)*2^M) ≤ c0*((M+k+1)*8^(M+k)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
  have h8pos : 1 ≤ 8^(M+k) := Nat.one_le_pow _ _ (by norm_num)
  refine IEnds.mono (T := 110 + 2*(c0*((M+1)*2^M)) +
    h2cTL (2^(M+k)) (2^M) (2^k*2^k)) ?_ ?_ (fun _ _ h => h)
  swap
  · clear * - hTL hXb h8pos
    have h1 : 8^(M+k) ≤ (M+k+1)*8^(M+k) := Nat.le_mul_of_pos_left _ (by omega)
    have e : (2*c0+500)*((M+k+1)*8^(M+k)) =
      2*(c0*((M+k+1)*8^(M+k))) + 500*((M+k+1)*8^(M+k)) := by ring
    rw [e]
    omega
  unfold h2q3k1atcBody
  -- the powers
  have hpw := fun i (hi : i < M+k+1) => h2c_pow_get hseg hi
  have hpwd := h2c_dense (b := pw) (n := M+k+1) (N := (M : ℤ)+k+1) (by push_cast; ring) hden
  -- the locals
  let D0 : H2CD := ⟨M, k, tb, rk, src, gt, s, t, pw, scr, side, B, rkv, mem⟩
  have L0 : H2CLn 11 ⟨frame [(M : ℤ),(k : ℤ),(tb : ℤ),(rk : ℤ),(src : ℤ),(gt : ℤ),(s : ℤ),(t : ℤ),
      (pw : ℤ),(scr : ℤ),(side : ℤ)], mem⟩ D0 := fun i hi => by
    interval_cases i <;> rfl
  have hspc : ∀ z : ℕ, z ≤ 8^(M+k) → z ≤ lim.space := fun z hz => by omega
  -- set 11
  refine IEnds.setG (x := 11) (z := ((2^M : ℕ) : ℤ))
    (ESR.load (ESR.addN (ESR.var (z := (pw : ℤ)) (L0 8 (by decide))) (ESR.var (z := (M : ℤ)) (L0 0 (by decide)))
      (hWd _ (by omega))) (by omega) (hpw M (by omega)) (hpwd M (by omega)))
    (by simp only [Expr.cost]; omega) fun σ1 g1 hl1 hm1 => ?_
  have L1 := h2c_stage L0 (D := D0) rfl g1 hl1
  -- set 12
  refine IEnds.setG (x := 12) (z := ((2^k : ℕ) : ℤ))
    (ESR.load (ESR.addN (ESR.var (z := (pw : ℤ)) (L1 8 (by decide))) (ESR.var (z := (k : ℤ)) (L1 1 (by decide)))
      (hWd _ (by omega))) (by omega) (by rw [hm1]; exact hpw k (by omega)) (hpwd k (by omega)))
    (by simp only [Expr.cost]; omega) fun σ2 g2 hl2 hm2 => ?_
  have L2 := h2c_stage L1 (D := D0) rfl g2 hl2
  -- set 13
  refine IEnds.setG (x := 13) (z := ((2^(M+k) : ℕ) : ℤ))
    (ESR.load (ESR.addN (ESR.addN (ESR.var (z := (pw : ℤ)) (L2 8 (by decide))) (ESR.var (z := (M : ℤ)) (L2 0 (by decide)))
      (hWd _ (by omega))) (ESR.var (z := (k : ℤ)) (L2 1 (by decide))) (hWd _ (by omega))) (by omega)
      (by rw [hm2, hm1, Nat.add_assoc]; exact hpw (M+k) (by omega))
      (by rw [Nat.add_assoc]; exact hpwd (M+k) (by omega)))
    (by simp only [Expr.cost]; omega) fun σ3 g3 hl3 hm3 => ?_
  have L3 := h2c_stage L2 (D := D0) rfl g3 hl3
  -- set 14, 15, 16
  refine IEnds.setG (x := 14) (z := ((2^M*2^M : ℕ) : ℤ))
    (ESR.mulN (ESR.var (z := ((2^M : ℕ) : ℤ)) (L3 11 (by decide))) (ESR.var (z := ((2^M : ℕ) : ℤ)) (L3 11 (by decide))) (hWd _ (by omega)))
    (by simp only [Expr.cost]; omega) fun σ4 g4 hl4 hm4 => ?_
  have L4 := h2c_stage L3 (D := D0) rfl g4 hl4
  refine IEnds.setG (x := 15) (z := ((2^k*2^k : ℕ) : ℤ))
    (ESR.mulN (ESR.var (z := ((2^k : ℕ) : ℤ)) (L4 12 (by decide))) (ESR.var (z := ((2^k : ℕ) : ℤ)) (L4 12 (by decide))) (hWd _ (by omega)))
    (by simp only [Expr.cost]; omega) fun σ5 g5 hl5 hm5 => ?_
  have L5 := h2c_stage L4 (D := D0) rfl g5 hl5
  refine IEnds.setG (x := 16) (z := ((2^k*2^k*(2^M*2^M) : ℕ) : ℤ))
    (by
      rw [← h2ca_sqL]
      exact ESR.mulN (ESR.var (z := ((2^(M+k) : ℕ) : ℤ)) (L5 13 (by decide)))
        (ESR.var (z := ((2^(M+k) : ℕ) : ℤ)) (L5 13 (by decide)))
        (hWd _ (by rw [h2ca_sqL]; omega)))
    (by simp only [Expr.cost]; omega) fun σ6 g6 hl6 hm6 => ?_
  have L6 := h2c_stage L5 (D := D0) rfl g6 hl6
  refine IEnds.setG (x := 17) (z := ((scr+(2^M+3*M) : ℕ) : ℤ))
    (by
      rw [show scr+(2^M+3*M) = scr+2^M+M+M+M by omega]
      exact ESR.addN (ESR.addN (ESR.addN (ESR.addN (ESR.var (z := (scr : ℤ)) (L6 9 (by decide)))
        (ESR.var (z := ((2^M : ℕ) : ℤ)) (L6 11 (by decide))) (hWd _ (by omega)))
        (ESR.var (z := (M : ℤ)) (L6 0 (by decide))) (hWd _ (by omega)))
        (ESR.var (z := (M : ℤ)) (L6 0 (by decide))) (hWd _ (by omega)))
        (ESR.var (z := (M : ℤ)) (L6 0 (by decide))) (hWd _ (by omega)))
    (by simp only [Expr.cost]; omega) fun σ7 g7 hl7 hm7 => ?_
  have L7 := h2c_stage L6 (D := D0) rfl g7 hl7
  have hmem7 : σ7.mem = mem := by rw [hm7, hm6, hm5, hm4, hm3, hm2, hm1]
  have hdep : d < lim.depth := by omega
  have hw1 : ((2^(M+1) : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)) hw
  have hseg1 : Seg mem pw (powList 2 (M+1)) := h2c_pow_seg hseg (by omega)
  have hden1 : oracleLightDenseSpan live (pw : ℤ) ((M : ℤ)+1) := fun i h0 h1 =>
    hden i h0 (by have : (0 : ℤ) ≤ k := by positivity
                  linarith)
  -- call 1
  have hc1 := hX lim (d+1) M s pw scr σ7.mem live hS (by omega) hw1 hs (by rw [hmem7]; exact hseg1)
    hden1 (Or.inl (by omega)) (by omega) (by omega)
  refine IEnds.callG (x := 29) hc1
    (.cons (ESR.var (z := (M : ℤ)) (L7 0 (by decide)))
      (.cons (ESR.var (z := (s : ℤ)) (L7 6 (by decide)))
        (.cons (ESR.var (z := (pw : ℤ)) (L7 8 (by decide)))
          (.cons (ESR.var (z := (scr : ℤ)) (L7 9 (by decide))) .nil)))) hdep
    (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]; omega) ?_
  intro ret μ1 r1 hR1 σ8 g8 hl8 hm8
  rw [hmem7] at hR1
  have L8 : H2CLn 18 σ8 D0 := fun i hi => by rw [hl8 i (by omega)]; exact L7 i hi
  -- call 2
  have hpwf : ∀ i, i < M+1 → μ1 (pw+i) = mem (pw+i) := fun i hi =>
    hR1.1 _ (by unfold Outside; omega)
  have hseg2 : Seg σ8.mem pw (powList 2 (M+1)) := by
    rw [hm8]; intro i hi
    rw [hpwf i (by simp [powList] at hi; omega)]; exact hseg1 i hi
  have hden2 : oracleLightDenseSpan r1 (pw : ℤ) ((M : ℤ)+1) := fun i h0 h1 =>
    hR1.2.1 (hden1 i h0 h1)
  have hc2 := hX lim (d+1) M t pw (scr+(2^M+3*M)) σ8.mem r1 hS (by omega) hw1 ht hseg2 hden2
    (Or.inl (by omega)) (by omega) (by omega)
  refine IEnds.callG (x := 29) hc2
    (.cons (ESR.var (z := (M : ℤ)) (L8 0 (by decide)))
      (.cons (ESR.var (z := (t : ℤ)) (L8 7 (by decide)))
        (.cons (ESR.var (z := (pw : ℤ)) (L8 8 (by decide)))
          (.cons (ESR.var (z := ((scr+(2^M+3*M) : ℕ) : ℤ)) (L8 17 (by decide))) .nil)))) hdep
    (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]; omega) ?_
  intro ret2 μ2 r2 hR2 σ9 g9 hl9 hm9
  rw [hm8] at hR2
  have L9 : H2CLn 18 σ9 D0 := fun i hi => by rw [hl9 i (by omega)]; exact L8 i hi
  obtain ⟨hK, hfr, hsub⟩ := h2c_K hS hw hs ht hside hrk hrkd hsrcd hgtd hgate o_rk o_src o_gt
    (by omega) e_rk e_src e_gt hsp hsptb hR1 hR2
  -- set 22
  refine IEnds.setG (x := 22) (z := (tb : ℤ)) (ESR.var (z := (tb : ℤ)) (L9 2 (by decide)))
    (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]; omega)
    fun σ10 g10 hl10 hm10 => ?_
  have L10 : H2CLn 18 σ10 D0 := fun i hi => by rw [hl10 i (by omega)]; exact L9 i hi
  have hI : H2CI1 ⟨M, k, tb, rk, src, gt, s, t, pw, scr, side, B, rkv, μ2⟩ r2 0 σ10 r2 := by
    refine ⟨L10, ?_, ?_⟩
    · have e0 : h2caIdx (2^k*2^k) (2^M) 0 0 0 0 = 0 := by simp [h2caIdx]
      show H2CW _ μ2 r2 tb (h2caIdx (2^k*2^k) (2^M) 0 0 0 0) σ10.mem r2
      rw [e0]
      exact H2CW.start (fun y => by rw [hm10, hm9]) subset_rfl
    · have e0 : h2caIdx (2^k*2^k) (2^M) 0 0 0 0 = 0 := by simp [h2caIdx]
      show σ10.loc 22 = ((tb + h2caIdx (2^k*2^k) (2^M) 0 0 0 0 : ℕ) : ℤ)
      rw [g10, e0]; simp
  have hloop := h2c_loop1 (P := P) (d := d) hK hI
  refine hloop.mono ?_ ?_
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]
    omega
  · rintro σ' r' ⟨-, hW, -⟩
    have e8 : h2caIdx (2^k*2^k) (2^M) (2^(M+k)) 0 0 0 = 8^(M+k) := by
      rw [← h2ca_eight]; simp [h2caIdx]
    have hW' : H2CW (h2cF ⟨M, k, tb, rk, src, gt, s, t, pw, scr, side, B, rkv, μ2⟩) μ2 r2 tb
        (8^(M+k)) σ'.mem r' := by
      rw [← e8]; exact hW
    refine ⟨fun y hy hy2 => ?_, hsub.trans hW'.2.2, ?_, ?_⟩
    · rw [hW'.2.1 y (by unfold Outside at hy; omega)]; exact hfr y hy2
    · exact h2c_dense' (b := tb) (n := 8^(M+k)) (N := (8 : ℤ)^(M+k)) (by push_cast; rfl)
        (fun i hi => (hW'.1 i hi).2)
    · exact h2c_post_cell hK (mem := mem) hfr hW'

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aBandTopCells` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2q3k1at_cellsLoop` (done)

STATUS: `h2q3k1at_cellsLoop_done` proved. Files `…BandTopCells{Code,Arith,Inv,For,R4,R3,R2,R1,R0,M,
Post,Time,Run,RunC,RunB}` and this one.

The procedure builds `X1[h] = h ^^^ s` and `X2[h] = h ^^^ t` by two calls to the installed `xor`
(at `scr` and `scr+2^M+3M`), then runs four nested loops `(m, c, h1, h2)` writing the cells in flat
order from `tb`. A cell is `0` when `rk[m] < 0` or the gate is `0`, else the source cell (the gate
is `0` or `1`). The loop invariant `H2CW` is "the flat prefix `tb … tb+len-1` carries `h2cF`", one
`h2c_for` wrapper per level (`H2CI4, H2CI3, H2CI2, H2CI1, H2CIz`), with the frames `H2CAg`.
Cost `(2*c0+500)*((L+1)*8^L)`; depth `d+8`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

/-- (cells loop) `h2q3k1at_cellsLoop`. -/
theorem h2q3k1at_cellsLoop_done : type_of% @h2q3k1at_cellsLoop := by
  intro c0 X
  refine ⟨2*c0+500, ⟨⟨fun A => h2q3k1atcLib X A, 1+X.len, fun A => ?_, ![0],
    fun A P b hown hinst _ => ?_⟩⟩⟩
  · simp [h2q3k1atcLib, X.hlen]; omega
  · have hb : A = b := by simpa using hown 0
    subst hb
    obtain ⟨h1, h2⟩ := h2Q3K_installed_append (l₁ := [h2q3k1atcBody (A+1+X.ent 0)])
      (l₂ := X.lib (A+1+X.ent 0)) hinst
    have h0 : P[A]? = some (h2q3k1atcBody (A+1+X.ent 0)) := by simpa using h1 0 (by simp)
    have hXs : H2Q3K1atXorSpec c0 (A+1+X.ent 0) P :=
      X.spec (A+1+X.ent 0) P (A+1) (fun i => by
        have : i = 0 := Subsingleton.elim i 0
        subst this; simp) (by simpa using h2) trivial
    exact h2c_run h0 hXs

#print axioms h2q3k1at_cellsLoop_done

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankTabsOrdMath` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `ord`: the leaf of rank `j` sits in the block of its mask (pure math)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem ord_leaf_card {I : Type*} [Fintype I] (leaf : I → Option (Bool × Bool)) :
    (ordinaryLeafSites leaf).card = Fintype.card I - (alignedBasePrivateSites leaf).card := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset I))
    (fun i => (leaf i).isSome)
  have h2 : (Finset.univ.filter fun i => ¬ (leaf i).isSome = true) = alignedBasePrivateSites leaf := by
    ext i; simp [alignedBasePrivateSites]
  rw [h2] at h
  simp only [Finset.card_univ] at h
  unfold ordinaryLeafSites
  convert (Nat.eq_sub_of_add_eq h)

/-- The leaf of rank `j` has `card I - |mask|` ordinary sites, for every mask whose block holds `j`. -/
theorem ord_leaf_block {I G : Type*} [Fintype I] [LinearOrder I] (sites : G → Finset I)
    (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (j : Fin (∑ code, alignedMaskBlockSize sites cap code)) (c : Fin (2 ^ Fintype.card I))
    (h1 : (alignedBlockOffsets (alignedMaskBlockSize sites cap)).get c.castSucc ≤ j.val)
    (h2 : j.val < (alignedBlockOffsets (alignedMaskBlockSize sites cap)).get c.succ) :
    (ordinaryLeafSites
      ((alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl).symm j).val).card =
      Fintype.card I - (alignedMaskCode.symm c).card := by
  set offs := alignedBlockOffsets (alignedMaskBlockSize sites cap) with hoffs
  set rk := alignedCappedBaseOffsetRank sites cap offs rfl with hrk
  set β := rk.symm j with hβ
  have hj : (rk β).val = j.val := by rw [hβ, Equiv.apply_symm_apply]
  have hrank := h2q3m2_rank_val sites cap offs rfl β
  have hj' : (alignedCappedBaseOffsetRank sites cap offs rfl β).val = j.val := hj
  rw [hj'] at hrank
  obtain ⟨hk1, hk2⟩ := h2q3m2_key_snd sites cap β
  set c0 := alignedMaskCode (alignedBasePrivateSites β.val) with hc0
  have hlt := (alignedCappedBaseOffsetKey sites cap β).2.isLt
  have hcode : (alignedCappedBaseOffsetKey sites cap β).1 = c0 := hk1
  have hs : offs.get c0.succ = offs.get c0.castSucc + alignedMaskBlockSize sites cap c0 :=
    alignedBlockOffsets_succ _ c0
  have hlt' : (alignedLabelRank _ (fun j : Fin (Fintype.card I - (alignedBasePrivateSites β.val).card) =>
        (β.val ((alignedOrdinarySiteRank (alignedBasePrivateSites β.val)).symm j).val).getD
          (false, false))).val < alignedMaskBlockSize sites cap c0 := by
    rw [← hk2]; exact hlt.trans_eq (by rw [hcode])
  have hmono : Monotone offs.get := Fin.monotone_iff_le_succ.mpr (by
    intro code; rw [alignedBlockOffsets_succ]; exact Nat.le_add_right _ _)
  have hlo : offs.get c0.castSucc ≤ j.val := by omega
  have hhi : j.val < offs.get c0.succ := by omega
  have hcc : c = c0 := by
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h) : c.val ≠ c0.val) with hl | hl
    · have : offs.get c.succ ≤ offs.get c0.castSucc := hmono (by
        simp only [Fin.le_def, Fin.val_succ, Fin.coe_castSucc]; omega)
      omega
    · have : offs.get c0.succ ≤ offs.get c.castSucc := hmono (by
        simp only [Fin.le_def, Fin.val_succ, Fin.coe_castSucc]; omega)
      omega
  rw [ord_leaf_card, hcc, hc0, Equiv.symm_apply_apply]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankTabsOrdPop` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `ord`: the popcount of a mask code (pure math)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The number of ones of the binary expansion. -/
def ordPc : ℕ → ℕ
  | 0 => 0
  | m+1 => ordPc ((m+1)/2) + (m+1)%2
termination_by m => m
decreasing_by omega

theorem ordPc_rec (a : ℕ) : ordPc a = ordPc (a/2) + a%2 := by
  cases a with
  | zero => simp [ordPc]
  | succ m => rw [ordPc]

theorem ordPc_le (m : ℕ) : ordPc m ≤ m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | h
    · simp [ordPc]
    · rw [ordPc_rec]; have := ih (m/2) (by omega); omega

theorem ordPc_pow_add (m : ℕ) : ∀ a < 2^m, ordPc (2^m+a) = ordPc a + 1 := by
  induction m with
  | zero => intro a ha; obtain rfl : a = 0 := by omega
            simp [ordPc_rec 1, ordPc]
  | succ m ih =>
    intro a ha
    have h1 : (2^(m+1)+a)/2 = 2^m+a/2 := by rw [pow_succ]; omega
    have h2 : (2^(m+1)+a)%2 = a%2 := by rw [pow_succ]; omega
    rw [ordPc_rec (2^(m+1)+a), h1, h2, ih (a/2) (by rw [pow_succ] at ha; omega), ordPc_rec a]
    ring

theorem ordPc_le_log (n : ℕ) : ∀ m < 2^n, ordPc m ≤ n := by
  induction n with
  | zero => intro m hm; obtain rfl : m = 0 := by simpa using hm
            simp [ordPc]
  | succ n ih =>
    intro m hm
    rw [ordPc_rec]
    have := ih (m/2) (by rw [pow_succ] at hm; omega)
    omega

theorem ord_mono_le {offs : ℕ → ℕ} {P : ℕ} (h : ∀ m < P, offs m ≤ offs (m+1)) :
    ∀ m ≤ P, offs m ≤ offs P := by
  suffices ∀ d m, m + d = P → offs m ≤ offs P from fun m hm => this (P-m) m (by omega)
  intro d
  induction d with
  | zero => intro m hm; obtain rfl : m = P := by omega
            exact le_rfl
  | succ d ih => intro m hm; exact (h m (by omega)).trans (ih (m+1) (by omega))

theorem ordPc_sum (S : Finset ℕ) : ordPc (∑ k ∈ S, 2^k) = S.card := by
  induction S using Finset.induction_on_max with
  | empty => simp [ordPc]
  | insert m S hlt ih =>
    have hm : m ∉ S := fun h => lt_irrefl _ (hlt m h)
    rw [Finset.sum_insert hm, Finset.card_insert_of_notMem hm]
    have hlt' : ∑ k ∈ S, 2^k < 2^m := by
      have : ∑ k ∈ S, 2^k ≤ ∑ k ∈ Finset.range m, 2^k :=
        Finset.sum_le_sum_of_subset (fun k hk => Finset.mem_range.mpr (hlt k hk))
      have h2 : ∑ k ∈ Finset.range m, 2^k < 2^m := by
        rw [Nat.geomSum_eq (le_refl 2)]
        have := Nat.one_le_two_pow (n := m)
        omega
      omega
    rw [ordPc_pow_add m _ hlt', ih]

theorem ordPc_mask_card {I : Type*} [Fintype I] [LinearOrder I] (c : Fin (2 ^ Fintype.card I)) :
    (alignedMaskCode.symm c).card = ordPc c.val := by
  have h := h2q3m2_maskCode_val (alignedMaskCode.symm c)
  rw [Equiv.apply_symm_apply] at h
  rw [h]
  have hinj : Set.InjOn (fun i : I => (h2q3m2Ordered I i).val) (alignedMaskCode.symm c : Set I) :=
    fun a _ b _ hab => (h2q3m2Ordered I).injective (Fin.ext hab)
  rw [← Finset.sum_image (f := fun k => 2^k) (g := fun i : I => (h2q3m2Ordered I i).val) hinj,
    ordPc_sum, Finset.card_image_of_injOn hinj]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankTabsOrdLoopsAB` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `ord`: the first two loops (`2^sites`, the popcount table)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- Loop A (counter 20): `P := 2·P` (register 12). -/
def ordABody : List Sm := [.set 12 (v 12 +' v 12)]

/-- Loop B (counter 20; table base 13, `h = j/2` in 21, parity `j%2` in 22): writes
`T[j+1] = T[(j+1)/2] + (j+1)%2`. -/
def ordBBody : List Sm :=
  [.set 23 (v 21 +' v 22), .set 24 (k 1 -' v 22), .ld 25 (v 13 +' v 23),
   .st ((v 13 +' v 20) +' k 1) (v 25 +' v 24), .set 21 (v 23), .set 22 (v 24)]

def ordBMem (μ : ℕ → ℤ) (Tb j : ℕ) : ℕ → ℤ :=
  fun z => if Tb ≤ z ∧ z ≤ Tb+j then ((ordPc (z-Tb) : ℕ) : ℤ) else μ z

section

variable (E : SmEnv)

theorem ord_a_iter (s0 : SlSt) (h12 : s0.ρ 12 = 1) :
    ∀ j, (∀ x, x ≠ 20 → x ≠ 12 → (smIter E ordABody 20 s0 j).ρ x = s0.ρ x) ∧
      (smIter E ordABody 20 s0 j).ρ 20 = j ∧ (smIter E ordABody 20 s0 j).ρ 12 = 2^j ∧
      (smIter E ordABody 20 s0 j).μ = s0.μ ∧ (smIter E ordABody 20 s0 j).r = s0.r := by
  intro j
  induction j with
  | zero =>
    simp only [smIter]
    exact ⟨fun x hx _ => by simp [Function.update_apply, hx], by simp, by simp [h12], by simp, by simp⟩
  | succ j ih =>
    obtain ⟨h0, h1, h2, hm, hr⟩ := ih
    simp only [smIter]
    generalize smIter E ordABody 20 s0 j = s at *
    simp only [smRun, ordABody, Sm.step, slEv, Function.update_apply, h2]
    refine ⟨fun x hx h12' => by simp [hx, h12', h0 x hx h12'], by simp, by simp [pow_succ]; ring, hm, hr⟩

theorem ord_b_iter (s0 : SlSt) (Tb : ℕ) (h13 : s0.ρ 13 = Tb) (h21 : s0.ρ 21 = 0) (h22 : s0.ρ 22 = 0)
    (hT0 : s0.μ Tb = 0) (hr0 : (Tb : ℤ) ∈ s0.r) :
    ∀ j, (∀ x, x ≠ 20 → x ≠ 21 → x ≠ 22 → x ≠ 23 → x ≠ 24 → x ≠ 25 →
        (smIter E ordBBody 20 s0 j).ρ x = s0.ρ x) ∧
      (smIter E ordBBody 20 s0 j).ρ 20 = j ∧ (smIter E ordBBody 20 s0 j).ρ 21 = j/2 ∧
      (smIter E ordBBody 20 s0 j).ρ 22 = j%2 ∧
      (smIter E ordBBody 20 s0 j).μ = ordBMem s0.μ Tb j ∧
      s0.r ⊆ (smIter E ordBBody 20 s0 j).r ∧ m3cells Tb (j+1) ⊆ (smIter E ordBBody 20 s0 j).r := by
  intro j
  induction j with
  | zero =>
    simp only [smIter]
    refine ⟨fun x hx _ _ _ _ _ => by simp [Function.update_apply, hx], by simp, by simp [h21],
      by simp [h22], ?_, Set.Subset.refl _, ?_⟩
    · funext z; simp only [ordBMem]; split_ifs with h
      · obtain rfl : z = Tb := by omega
        simp [hT0, ordPc]
      · rfl
    · intro z hz
      simp only [m3cells, Set.mem_ofPred_eq] at hz
      obtain rfl : z = Tb := by omega
      exact hr0
  | succ j ih =>
    obtain ⟨h0, h1, h2, h3, hm, hr, hc⟩ := ih
    simp only [smIter]
    generalize smIter E ordBBody 20 s0 j = s at *
    have e13 : s.ρ 13 = Tb := by rw [h0 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num), h13]
    have hd : (j+1)/2 = j/2+j%2 := by omega
    have hdl : (j+1)/2 ≤ j := by omega
    have hrd : s.μ (Tb+(j+1)/2) = ((ordPc ((j+1)/2) : ℕ) : ℤ) := by
      rw [hm]; simp only [ordBMem]; rw [if_pos ⟨by omega, by omega⟩]; simp
    have hpar : 1-j%2 = (j+1)%2 := by omega
    simp +decide only [smRun, ordBBody, Sm.step, slEv, Function.update_apply, h1, h2, h3, e13, hrd,
      Int.toNat_natCast, add_assoc, ite_true, ite_false]
    rw [hd] at hrd
    rw [hrd, Int.toNat_natCast]
    refine ⟨fun x a b c d e f => ?_, trivial, hd.symm, hpar, ?_, fun z hz => Set.mem_insert_of_mem _ (hr hz), ?_⟩
    · simp only [a, b, c, d, e, f, if_false]
      exact h0 x a b c d e f
    · funext z
      by_cases hz : z = Tb+(j+1)
      · subst hz
        rw [Function.update_self]
        simp only [ordBMem, if_pos (show Tb ≤ Tb+(j+1) ∧ Tb+(j+1) ≤ Tb+(j+1) from ⟨by omega, le_rfl⟩)]
        rw [Nat.add_sub_cancel_left, ordPc_rec (j+1), hd, ← hpar]
      · rw [Function.update_of_ne hz, hm]; simp only [ordBMem]
        by_cases h3 : Tb ≤ z ∧ z ≤ Tb+(j+1)
        · rw [if_pos ⟨h3.1, by omega⟩, if_pos h3]
        · rw [if_neg (by omega), if_neg h3]
    · intro z hz
      simp only [m3cells, Set.mem_ofPred_eq] at hz
      by_cases h : z = ((Tb+(j+1) : ℕ) : ℤ)
      · subst h; exact Set.mem_insert _ _
      · refine Set.mem_insert_of_mem _ (hc ?_)
        simp only [m3cells, Set.mem_ofPred_eq]; push_cast at h hz ⊢; omega

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankTabsOrdLoopsC` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `ord`: the fill loop

One flat loop of `N+P` steps over the state `(c, jj)` (register 28, 29): the mask `c` and the
rank `jj`. A step writes the value of mask `c` at `ordT+jj`, then either advances `c` (when the
block of `c` is exhausted: `offs (c+1) ≤ jj`) or advances `jj`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def ordCBody : List Sm :=
  [.ld 30 ((v 10 +' v 28) +' k 1), .ld 31 (v 13 +' v 28), .set 32 (v 5 -' v 31),
   .set 33 (k 0), .cset (.lt (v 16) (v 32 +' k 1)) 33 (v 32 -' v 16), .st (v 14 +' v 29) (v 33),
   .cset (.lt (v 30) (v 29 +' k 1)) 28 (v 28 +' k 1),
   .cset (.lt (v 29) (v 30)) 29 (v 29 +' k 1)]

/-- The fill invariant at state `(c, jj)`. -/
def OrdCInv (μ0 μ : ℕ → ℤ) (offs val : ℕ → ℕ) (P N Ot c jj : ℕ) : Prop :=
  c ≤ P ∧ jj ≤ N ∧ (c < P → offs c ≤ jj ∧ jj ≤ offs (c+1)) ∧ (c = P → jj = N) ∧
  (∀ j' < jj, ∃ c' < P, offs c' ≤ j' ∧ j' < offs (c'+1) ∧
    μ (Ot+j') = ((val c' : ℕ) : ℤ)) ∧
  (∀ z, (z < Ot ∨ Ot+N < z) → μ z = μ0 z)

section

variable (E : SmEnv)

theorem ord_c_iter (s0 : SlSt) (S Of Tb Ot tw P N : ℕ) (offs pcv val : ℕ → ℕ)
    (hval : ∀ c, (if tw < S - pcv c + 1 then S - pcv c - tw else 0) = val c)
    (h5 : s0.ρ 5 = S) (h10 : s0.ρ 10 = Of) (h13 : s0.ρ 13 = Tb) (h14 : s0.ρ 14 = Ot)
    (h16 : s0.ρ 16 = tw) (h28 : s0.ρ 28 = 0) (h29 : s0.ρ 29 = 0)
    (hoff : ∀ m ≤ P, s0.μ (Of+m) = offs m) (hpc : ∀ m < P, s0.μ (Tb+m) = pcv m)
    (hmono : ∀ m < P, offs m ≤ offs (m+1)) (h0 : offs 0 = 0) (hP : offs P = N)
    (hbd : ∀ m ≤ P, offs m ≤ N)
    (hOf : Of+P < Ot) (hTb : Tb+P ≤ Ot) (hP1 : 0 < P) :
    ∀ t, t ≤ N+P → ∃ c jj,
      (∀ x, x ≠ 20 → x ≠ 28 → x ≠ 29 → x ≠ 30 → x ≠ 31 → x ≠ 32 → x ≠ 33 →
        (smIter E ordCBody 20 s0 t).ρ x = s0.ρ x) ∧
      (smIter E ordCBody 20 s0 t).ρ 20 = t ∧ (smIter E ordCBody 20 s0 t).ρ 28 = c ∧
      (smIter E ordCBody 20 s0 t).ρ 29 = jj ∧ c+jj = t ∧
      OrdCInv s0.μ (smIter E ordCBody 20 s0 t).μ offs val P N Ot c jj ∧
      s0.r ⊆ (smIter E ordCBody 20 s0 t).r ∧ m3cells Ot jj ⊆ (smIter E ordCBody 20 s0 t).r := by
  intro t
  induction t with
  | zero =>
    intro _
    simp only [smIter]
    refine ⟨0, 0, fun x hx _ _ _ _ _ _ => by simp [Function.update_apply, hx], by simp, by simp [h28],
      by simp [h29], rfl, ⟨Nat.zero_le _, Nat.zero_le _, fun _ => ⟨le_of_eq h0, Nat.zero_le _⟩,
        fun h => by omega, fun j hj => absurd hj (by omega), fun z _ => rfl⟩, Set.Subset.refl _, ?_⟩
    intro z hz
    simp only [m3cells, Set.mem_ofPred_eq] at hz
    omega
  | succ t ih =>
    intro htl
    obtain ⟨c, jj, g0, g1, g2, g3, g4, ⟨i1, i2, i3, i4, i5, i6⟩, hr, hc⟩ := ih (by omega)
    simp only [smIter]
    generalize smIter E ordCBody 20 s0 t = s at *
    have hcP : c < P := by
      by_contra hh
      have := i4 (by omega); omega
    obtain ⟨j1, j2⟩ := i3 hcP
    have e5 : s.ρ 5 = S := by rw [g0 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num), h5]
    have e10 : s.ρ 10 = Of := by rw [g0 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num), h10]
    have e13 : s.ρ 13 = Tb := by rw [g0 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num), h13]
    have e14 : s.ρ 14 = Ot := by rw [g0 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num), h14]
    have e16 : s.ρ 16 = tw := by rw [g0 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num), h16]
    have m1 : s.μ (Of+(c+1)) = offs (c+1) := by
      rw [i6 _ (Or.inl (by omega)), hoff _ (by omega)]
    have m2 : s.μ (Tb+c) = pcv c := by
      rw [i6 _ (Or.inl (by omega)), hpc _ hcP]
    by_cases htw : tw < S - pcv c + 1
    · have hvc : val c = S - pcv c - tw := by rw [← hval c, if_pos htw]
      by_cases hadv : offs (c+1) < jj+1
      · have hlt2 : ¬ jj < offs (c+1) := by omega
        simp +decide only [smRun, ordCBody, Sm.step, slEv, Cn.b, Function.update_apply, g1, g2, g3, e5,
          e10, e13, e14, e16, add_assoc, m1, m2, Int.toNat_natCast, ite_true, ite_false, if_true,
          if_false, hadv, hlt2, decide_true, decide_false, decide_eq_true_eq, htw]
        refine ⟨c+1, jj, fun x a b c' d e f g => ?_, trivial, rfl, rfl, by omega, ⟨by omega, i2, ?_, ?_, ?_, ?_⟩,
          hr.trans (Set.subset_insert _ _), fun z hz => Set.mem_insert_of_mem _ (hc hz)⟩
        · simp only [a, b, c', d, e, f, g, if_false]
          exact g0 x a b c' d e f g
        · intro hc1
          exact ⟨by omega, le_trans (by omega) (hmono (c+1) hc1)⟩
        · intro hc1
          have : offs (c+1) = N := by rw [show c+1 = P by omega]; exact hP
          omega
        · intro j' hj'
          obtain ⟨c', hc', k1, k2, k3⟩ := i5 j' hj'
          exact ⟨c', hc', k1, k2, by rw [Function.update_of_ne (by omega), k3]⟩
        · intro z hz
          rw [Function.update_of_ne (by omega), i6 z hz]
      · have hlt2 : jj < offs (c+1) := by omega
        simp +decide only [smRun, ordCBody, Sm.step, slEv, Cn.b, Function.update_apply, g1, g2, g3, e5,
          e10, e13, e14, e16, add_assoc, m1, m2, Int.toNat_natCast, ite_true, ite_false, if_true,
          if_false, hadv, hlt2, decide_true, decide_false, decide_eq_true_eq, htw]
        refine ⟨c, jj+1, fun x a b c' d e f g => ?_, trivial, rfl, rfl, by omega,
          ⟨i1, by have := hbd (c+1) (by omega); omega, ?_, ?_, ?_, ?_⟩,
          hr.trans (Set.subset_insert _ _), ?_⟩
        · simp only [a, b, c', d, e, f, g, if_false]
          exact g0 x a b c' d e f g
        · intro _
          exact ⟨by omega, by omega⟩
        · intro h; omega
        · intro j' hj'
          by_cases hjj : j' = jj
          · subst hjj
            exact ⟨c, hcP, j1, hlt2, by simp [hvc]⟩
          · obtain ⟨c', hc', k1, k2, k3⟩ := i5 j' (by omega)
            exact ⟨c', hc', k1, k2, by rw [Function.update_of_ne (by omega), k3]⟩
        · intro z hz
          rw [Function.update_of_ne (by omega), i6 z hz]
        · intro z hz
          simp only [m3cells, Set.mem_ofPred_eq] at hz
          by_cases h : z = ((Ot+jj : ℕ) : ℤ)
          · subst h; exact Set.mem_insert _ _
          · refine Set.mem_insert_of_mem _ (hc ?_)
            simp only [m3cells, Set.mem_ofPred_eq]; push_cast at h hz ⊢; omega

    · have hvc : val c = 0 := by rw [← hval c, if_neg htw]
      by_cases hadv : offs (c+1) < jj+1
      · have hlt2 : ¬ jj < offs (c+1) := by omega
        simp +decide only [smRun, ordCBody, Sm.step, slEv, Cn.b, Function.update_apply, g1, g2, g3, e5,
          e10, e13, e14, e16, add_assoc, m1, m2, Int.toNat_natCast, ite_true, ite_false, if_true,
          if_false, hadv, hlt2, decide_true, decide_false, decide_eq_true_eq, htw]
        refine ⟨c+1, jj, fun x a b c' d e f g => ?_, trivial, rfl, rfl, by omega, ⟨by omega, i2, ?_, ?_, ?_, ?_⟩,
          hr.trans (Set.subset_insert _ _), fun z hz => Set.mem_insert_of_mem _ (hc hz)⟩
        · simp only [a, b, c', d, e, f, g, if_false]
          exact g0 x a b c' d e f g
        · intro hc1
          exact ⟨by omega, le_trans (by omega) (hmono (c+1) hc1)⟩
        · intro hc1
          have : offs (c+1) = N := by rw [show c+1 = P by omega]; exact hP
          omega
        · intro j' hj'
          obtain ⟨c', hc', k1, k2, k3⟩ := i5 j' hj'
          exact ⟨c', hc', k1, k2, by rw [Function.update_of_ne (by omega), k3]⟩
        · intro z hz
          rw [Function.update_of_ne (by omega), i6 z hz]
      · have hlt2 : jj < offs (c+1) := by omega
        simp +decide only [smRun, ordCBody, Sm.step, slEv, Cn.b, Function.update_apply, g1, g2, g3, e5,
          e10, e13, e14, e16, add_assoc, m1, m2, Int.toNat_natCast, ite_true, ite_false, if_true,
          if_false, hadv, hlt2, decide_true, decide_false, decide_eq_true_eq, htw]
        refine ⟨c, jj+1, fun x a b c' d e f g => ?_, trivial, rfl, rfl, by omega,
          ⟨i1, by have := hbd (c+1) (by omega); omega, ?_, ?_, ?_, ?_⟩,
          hr.trans (Set.subset_insert _ _), ?_⟩
        · simp only [a, b, c', d, e, f, g, if_false]
          exact g0 x a b c' d e f g
        · intro _
          exact ⟨by omega, by omega⟩
        · intro h; omega
        · intro j' hj'
          by_cases hjj : j' = jj
          · subst hjj
            exact ⟨c, hcP, j1, hlt2, by simp [hvc]⟩
          · obtain ⟨c', hc', k1, k2, k3⟩ := i5 j' (by omega)
            exact ⟨c', hc', k1, k2, by rw [Function.update_of_ne (by omega), k3]⟩
        · intro z hz
          rw [Function.update_of_ne (by omega), i6 z hz]
        · intro z hz
          simp only [m3cells, Set.mem_ofPred_eq] at hz
          by_cases h : z = ((Ot+jj : ℕ) : ℤ)
          · subst h; exact Set.mem_insert _ _
          · refine Set.mem_insert_of_mem _ (hc ?_)
            simp only [m3cells, Set.mem_ofPred_eq]; push_cast at h hz ⊢; omega


end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankTabsOrdCode` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `ord`: the code and its first block

Registers: `1 r, 2 fr, 3 rw, 4 dsc, 5 sites, 6 powT, 7 mid, 8 cut, 9 repT, 10 offT, 11 count,
12 P = 2^sites, 13 table base (= fr), 14 ordT, 15 2·mid, 16 2·outer, 20 loop counter, 21/22 the
table loop state, 26 ordT end, 27 record, 28 mask, 29 rank, 30..33 temporaries, 34 new `fr`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def ordPre : List Sm :=
  [.ld 3 (v 1 +' k 1), .ld 4 (v 3 +' k 2), .ld 5 (v 4), .ld 6 (v 1 +' k 2), .ld 7 (v 1 +' k 3),
   .ld 8 (v 1 +' k 4), .ld 9 (v 1 +' k 5), .ld 10 (v 1 +' k 6), .ld 11 (v 1 +' k 7),
   .set 12 (k 1)]

def ordPostA : List Sm :=
  [.set 13 (v 2), .set 14 (v 13 +' v 12), .set 15 (v 7 +' v 7), .set 16 (v 5 -' v 15),
   .st (v 13) (k 0), .set 21 (k 0), .set 22 (k 0)]

def ordPostB : List Sm :=
  [.set 28 (k 0), .set 29 (k 0), .set 26 (v 14 +' v 11), .set 27 (v 26 +' k 1), .set 34 (v 27 +' k 10)]

def ordPostC : List Sm :=
  [.st (v 27) (v 34),
   .st (v 27 +' k 1) (v 3), .st (v 27 +' k 2) (v 9), .st (v 27 +' k 3) (v 14),
   .st (v 27 +' k 4) (v 10), .st (v 27 +' k 5) (v 6), .st (v 27 +' k 6) (v 11),
   .st (v 27 +' k 7) (v 7), .st (v 27 +' k 8) (v 8), .st (v 27 +' k 9) (v 0), .set 0 (v 27)]

def h2q3ktOrdBody : Stmt :=
  (smStmt ordPre ;; (Stmt.for 20 (v 5) (smStmt ordABody) ;; smStmt ordPostA)) ;;
  ((smStmt [] ;; (Stmt.for 20 (v 12 -' k 1) (smStmt ordBBody) ;; smStmt ordPostB)) ;;
   (smStmt [] ;; (Stmt.for 20 (v 11 +' v 12) (smStmt ordCBody) ;; smStmt ordPostC)))

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem ord_pre {b r fr rw dsc S powT mid cut repT offT N : ℕ} {mem : ℕ → ℤ} {live : Set ℤ}
    (hr : r+7 < lim.space) (hrw : rw+2 < lim.space) (hds : dsc < lim.space) (hB : 1 ≤ lim.space)
    (m1 : mem (r+1) = rw) (m2 : mem (rw+2) = dsc) (m3 : mem dsc = S) (m4 : mem (r+2) = powT)
    (m5 : mem (r+3) = mid) (m6 : mem (r+4) = cut) (m7 : mem (r+5) = repT) (m8 : mem (r+6) = offT)
    (m9 : mem (r+7) = N) (l1 : ((r+1 : ℕ) : ℤ) ∈ live) (l2 : ((rw+2 : ℕ) : ℤ) ∈ live)
    (l3 : ((dsc : ℕ) : ℤ) ∈ live) (l4 : ((r+2 : ℕ) : ℤ) ∈ live) (l5 : ((r+3 : ℕ) : ℤ) ∈ live)
    (l6 : ((r+4 : ℕ) : ℤ) ∈ live) (l7 : ((r+5 : ℕ) : ℤ) ∈ live) (l8 : ((r+6 : ℕ) : ℤ) ∈ live)
    (l9 : ((r+7 : ℕ) : ℤ) ∈ live) :
    smOk ktE lim P d lim.space ordPre (m3init [b,r,fr] mem live) ∧
    (let ρ := (smRun ktE ordPre (m3init [b,r,fr] mem live)).ρ;
      ρ 0 = b ∧ ρ 1 = r ∧ ρ 2 = fr ∧ ρ 3 = rw ∧ ρ 4 = dsc ∧ ρ 5 = S ∧ ρ 6 = powT ∧ ρ 7 = mid ∧
        ρ 8 = cut ∧ ρ 9 = repT ∧ ρ 10 = offT ∧ ρ 11 = N ∧ ρ 12 = 1) ∧
    (smRun ktE ordPre (m3init [b,r,fr] mem live)).μ = mem ∧
    (smRun ktE ordPre (m3init [b,r,fr] mem live)).r = live := by
  simp +decide only [smOk, smRun, ordPre, Sm.ok, Sm.step, slEv, slRok, m3init,
    Function.update_apply, m1, m2, m3, m4, m5, m6, m7, m8, m9, Int.toNat_natCast, List.getD_cons_succ,
    List.getD_cons_zero, List.getD_nil, ite_true, ite_false, add_assoc]
  refine ⟨?_, ?_⟩
  · and_intros <;> first | trivial | assumption | omega | exact Int.natCast_nonneg _
  · and_intros <;> first | rfl | trivial

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankTabsOrdSeg1` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `ord`: the first segment (read the record, `P = 2^sites`, the table base)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem ord_a_ok (s0 : SlSt) (S Pw : ℕ) (h12 : s0.ρ 12 = 1) (hS : S ≤ S) (hP : 2^S ≤ lim.space) :
    ∀ j < S, smOk ktE lim P d lim.space ordABody (smIter ktE ordABody 20 s0 j) := by
  intro j hj
  obtain ⟨g0, g1, g2, -, -⟩ := ord_a_iter ktE s0 h12 j
  generalize smIter ktE ordABody 20 s0 j = s at *
  have hp : 2^(j+1) ≤ 2^S := Nat.pow_le_pow_right (by norm_num) hj
  have hq : 2^j ≤ 2^(j+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  simp +decide only [smOk, ordABody, Sm.ok, slEv, slRok, g2]
  refine ⟨⟨trivial, trivial, ?_⟩, trivial⟩
  calc 2^j+2^j = 2^(j+1) := by ring
    _ ≤ _ := hp.trans hP

theorem ord_seg1 {b r fr rw dsc S powT mid cut repT offT N : ℕ} {mem : ℕ → ℤ} {live r0 : Set ℤ}
    (hS : Std lim) (hr0 : live ⊆ r0) (hr : r+7 < lim.space) (hrw : rw+2 < lim.space)
    (hds : dsc < lim.space) (hB : 1 ≤ lim.space) (hPs : 2^S ≤ lim.space)
    (hfr : fr+2^S < lim.space) (hmid : mid+mid ≤ S)
    (m1 : mem (r+1) = rw) (m2 : mem (rw+2) = dsc) (m3 : mem dsc = S) (m4 : mem (r+2) = powT)
    (m5 : mem (r+3) = mid) (m6 : mem (r+4) = cut) (m7 : mem (r+5) = repT) (m8 : mem (r+6) = offT)
    (m9 : mem (r+7) = N) (l1 : ((r+1 : ℕ) : ℤ) ∈ live) (l2 : ((rw+2 : ℕ) : ℤ) ∈ live)
    (l3 : ((dsc : ℕ) : ℤ) ∈ live) (l4 : ((r+2 : ℕ) : ℤ) ∈ live) (l5 : ((r+3 : ℕ) : ℤ) ∈ live)
    (l6 : ((r+4 : ℕ) : ℤ) ∈ live) (l7 : ((r+5 : ℕ) : ℤ) ∈ live) (l8 : ((r+6 : ℕ) : ℤ) ∈ live)
    (l9 : ((r+7 : ℕ) : ℤ) ∈ live) :
    ∃ sF : SlSt, IEnds lim P d (smStmt ordPre ;; (Stmt.for 20 (v 5) (smStmt ordABody) ;;
        smStmt ordPostA)) (m3init [b,r,fr] mem live).σ r0 (108*S+700)
        (fun σ' r' => σ' = sF.σ ∧ sF.r ⊆ r') ∧
      sF.μ = Function.update mem fr 0 ∧ live ⊆ sF.r ∧ ((fr : ℕ) : ℤ) ∈ sF.r ∧
      sF.ρ 0 = b ∧ sF.ρ 1 = r ∧ sF.ρ 2 = fr ∧ sF.ρ 3 = rw ∧ sF.ρ 5 = S ∧ sF.ρ 6 = powT ∧
      sF.ρ 7 = mid ∧ sF.ρ 8 = cut ∧ sF.ρ 9 = repT ∧ sF.ρ 10 = offT ∧ sF.ρ 11 = N ∧
      sF.ρ 12 = 2^S ∧ sF.ρ 13 = fr ∧ sF.ρ 14 = fr+2^S ∧ sF.ρ 16 = S-(mid+mid) ∧
      sF.ρ 21 = 0 ∧ sF.ρ 22 = 0 := by
  have hB' : (lim.space : ℤ) ≤ lim.word := hS.space_le
  obtain ⟨hpre, hρ, hμ0, hr0'⟩ := ord_pre (lim := lim) (P := P) (d := d) (b := b) (fr := fr)
    (live := live) (by omega) hrw hds hB m1 m2 m3 m4 m5 m6 m7 m8 m9 l1 l2 l3 l4 l5 l6 l7 l8 l9
  obtain ⟨ρ0, ρ1, ρ2, ρ3, ρ4, ρ5, ρ6, ρ7, ρ8, ρ9, ρ10, ρ11, ρ12⟩ := hρ
  set s1 := smRun ktE ordPre (m3init [b,r,fr] mem live) with hs1
  have hit := ord_a_iter ktE s1 ρ12
  have hbody : ∀ a ∈ ordABody, a.dest ≠ some 20 := by simp [ordABody, Sm.dest]
  have hSB : S ≤ lim.space := le_trans (Nat.lt_two_pow_self).le hPs
  have hhi : ∀ j ≤ S, slRok (smIter ktE ordABody 20 s1 j).ρ lim.space (v 5) ∧
      slEv (smIter ktE ordABody 20 s1 j).ρ (v 5) = S := fun j hj => by
    have e5 : (smIter ktE ordABody 20 s1 j).ρ 5 = S := by
      rw [(hit j).1 5 (by norm_num) (by norm_num), ρ5]
    exact ⟨by simp [slRok], by simp only [slEv]; exact e5⟩
  have hok := ord_a_ok (lim := lim) (P := P) (d := d) s1 S 0 ρ12 le_rfl hPs
  obtain ⟨g0, g1, g2, gμ, gr⟩ := hit S
  set sN := smIter ktE ordABody 20 s1 S with hsN
  have n1 : sN.ρ 1 = r := by rw [g0 1 (by norm_num) (by norm_num), ρ1]
  have n0 : sN.ρ 0 = b := by rw [g0 0 (by norm_num) (by norm_num), ρ0]
  have n2 : sN.ρ 2 = fr := by rw [g0 2 (by norm_num) (by norm_num), ρ2]
  have n3 : sN.ρ 3 = rw := by rw [g0 3 (by norm_num) (by norm_num), ρ3]
  have n5 : sN.ρ 5 = S := by rw [g0 5 (by norm_num) (by norm_num), ρ5]
  have n6 : sN.ρ 6 = powT := by rw [g0 6 (by norm_num) (by norm_num), ρ6]
  have n7 : sN.ρ 7 = mid := by rw [g0 7 (by norm_num) (by norm_num), ρ7]
  have n8 : sN.ρ 8 = cut := by rw [g0 8 (by norm_num) (by norm_num), ρ8]
  have n9 : sN.ρ 9 = repT := by rw [g0 9 (by norm_num) (by norm_num), ρ9]
  have n10 : sN.ρ 10 = offT := by rw [g0 10 (by norm_num) (by norm_num), ρ10]
  have n11 : sN.ρ 11 = N := by rw [g0 11 (by norm_num) (by norm_num), ρ11]
  have hpost : smOk ktE lim P d lim.space ordPostA sN := by
    generalize sN = st at *
    simp +decide only [smOk, ordPostA, Sm.ok, Sm.step, slEv, slRok, Function.update_apply, n2, n5, n7,
      g2, ite_true, ite_false, add_assoc]
    generalize 2^S = Pw at *
    and_intros <;> first | trivial | omega
  have key := smProc3_iends (lim := lim) (P := P) (d := d) (B := lim.space) ktE hB' ordPre ordPostA
    ordABody 20 (v 5) S (m3init [b,r,fr] mem live) r0 (by simpa [m3init] using hr0) hpre hbody hhi hok
    hpost (le_trans (by exact_mod_cast hSB) hB')
  have hcb : ∀ st, smCost ktE ordABody st ≤ 100 := by
    intro st; simp [smCost, ordABody, Sm.cost, Expr.cost]
  have hpc1 : smCost ktE ordPre (m3init [b,r,fr] mem live) ≤ 300 := by
    simp [smCost, ordPre, Sm.cost, Expr.cost]
  have hpc2 : smCost ktE ordPostA sN ≤ 300 := by
    simp [smCost, ordPostA, Sm.cost, Expr.cost]
  refine ⟨smRun ktE ordPostA sN, key.mono ?_ (fun σ r h => h), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : ∑ j ∈ Finset.range S, ((v 5).cost + smCost ktE ordABody
        (smIter ktE ordABody 20 (smRun ktE ordPre (m3init [b,r,fr] mem live)) j) + 7) ≤ S*108 := by
      have := Finset.sum_le_card_nsmul (Finset.range S) (fun j => (v 5).cost + smCost ktE
        ordABody (smIter ktE ordABody 20 (smRun ktE ordPre (m3init [b,r,fr] mem live)) j) + 7) 108
        (fun j _ => by
          have := hcb (smIter ktE ordABody 20 (smRun ktE ordPre (m3init [b,r,fr] mem live)) j)
          simp [Expr.cost]; omega)
      simpa using this
    refine le_trans (Nat.add_le_add hpc1 (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add h1 le_rfl) le_rfl) hpc2)) ?_
    simp only [Expr.cost]
    omega
  · simp +decide only [smRun, ordPostA, Sm.step, slEv, Function.update_apply, n2, n5, n7, g2,
      ite_true, ite_false]
    rw [gμ, hμ0]; simp
  · simp +decide only [smRun, ordPostA, Sm.step, slEv, Function.update_apply, n2, n5, n7, g2,
      ite_true, ite_false]
    rw [gr, hr0']; exact Set.subset_insert _ _
  · simp +decide only [smRun, ordPostA, Sm.step, slEv, Function.update_apply, n2, n5, n7, g2,
      ite_true, ite_false]
    exact Set.mem_insert _ _
  all_goals simp +decide only [smRun, ordPostA, Sm.step, slEv, Function.update_apply, n0, n1, n2, n3,
    n5, n6, n7, n8, n9, n10, n11, g2, ite_true, ite_false]

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankTabsOrdSeg2` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `ord`: the second segment (the popcount table)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem ord_b_ok (s0 : SlSt) (Tb Pw : ℕ) (h13 : s0.ρ 13 = Tb) (h21 : s0.ρ 21 = 0)
    (h22 : s0.ρ 22 = 0) (hT0 : s0.μ Tb = 0) (hr0 : (Tb : ℤ) ∈ s0.r) (hsp : Tb+Pw ≤ lim.space)
    (hP1 : 1 ≤ Pw) :
    ∀ j < Pw-1, smOk ktE lim P d lim.space ordBBody (smIter ktE ordBBody 20 s0 j) := by
  intro j hj
  obtain ⟨g0, g1, g2, g3, gμ, -, gc⟩ := ord_b_iter ktE s0 Tb h13 h21 h22 hT0 hr0 j
  have e13 : (smIter ktE ordBBody 20 s0 j).ρ 13 = Tb := by
    rw [g0 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h13]
  have hd : (j+1)/2 = j/2+j%2 := by omega
  have hdl : (j+1)/2 ≤ j := by omega
  have hrd : (smIter ktE ordBBody 20 s0 j).μ (Tb+(j+1)/2) = ((ordPc ((j+1)/2) : ℕ) : ℤ) := by
    rw [gμ]; simp only [ordBMem]; rw [if_pos ⟨by omega, by omega⟩]; simp
  have hrl : (((Tb+(j+1)/2 : ℕ)) : ℤ) ∈ (smIter ktE ordBBody 20 s0 j).r :=
    gc (by simp only [m3cells, Set.mem_ofPred_eq]; push_cast; omega)
  generalize smIter ktE ordBBody 20 s0 j = s at *
  have hc1 : 1-j%2 = (j+1)%2 := by omega
  simp +decide only [smOk, ordBBody, Sm.ok, Sm.step, slEv, slRok, Function.update_apply, g1, g2, g3,
    e13, hrd, Int.toNat_natCast, add_assoc, ite_true, ite_false]
  have hpl := ordPc_le ((j+1)/2)
  rw [← hd]
  rw [hrd, Int.toNat_natCast]
  refine ⟨⟨trivial, trivial, by omega⟩, ⟨by omega, trivial, by omega, by omega⟩,
    ⟨⟨trivial, trivial, by omega⟩, by omega, hrl, Int.natCast_nonneg _⟩,
    ⟨⟨⟨trivial, trivial, by omega⟩, by omega, by omega⟩, ⟨trivial, trivial, by omega⟩, by omega⟩,
    trivial⟩

theorem ord_seg2 {r0 : Set ℤ} (hS : Std lim) (s : SlSt) (Tb Pw : ℕ) (hr0 : s.r ⊆ r0)
    (h12 : s.ρ 12 = Pw) (h13 : s.ρ 13 = Tb) (h21 : s.ρ 21 = 0) (h22 : s.ρ 22 = 0)
    (hT0 : s.μ Tb = 0) (hTr : (Tb : ℤ) ∈ s.r) (hsp : Tb+Pw ≤ lim.space) (hP1 : 1 ≤ Pw)
    (Ot N : ℕ) (h14 : s.ρ 14 = Ot) (h11 : s.ρ 11 = N) (hON : Ot+N+11 ≤ lim.space) :
    ∃ sF : SlSt, IEnds lim P d (smStmt [] ;; (Stmt.for 20 (v 12 -' k 1) (smStmt ordBBody) ;;
        smStmt ordPostB)) s.σ r0 (108*Pw+300) (fun σ' r' => σ' = sF.σ ∧ sF.r ⊆ r') ∧
      sF.μ = ordBMem s.μ Tb (Pw-1) ∧ s.r ⊆ sF.r ∧ m3cells Tb Pw ⊆ sF.r ∧
      (∀ x, x ≤ 19 → sF.ρ x = s.ρ x) ∧ sF.ρ 28 = 0 ∧ sF.ρ 29 = 0 ∧ sF.ρ 27 = Ot+N+1 ∧ sF.ρ 34 = Ot+N+11 := by
  have hB : (lim.space : ℤ) ≤ lim.word := hS.space_le
  have hit := ord_b_iter ktE s Tb h13 h21 h22 hT0 hTr
  have hbody : ∀ a ∈ ordBBody, a.dest ≠ some 20 := by simp [ordBBody, Sm.dest]
  have hPB : Pw ≤ lim.space := by omega
  have hhi : ∀ j ≤ Pw-1, slRok (smIter ktE ordBBody 20 s j).ρ lim.space (v 12 -' k 1) ∧
      slEv (smIter ktE ordBBody 20 s j).ρ (v 12 -' k 1) = Pw-1 := fun j hj => by
    have e12 : (smIter ktE ordBBody 20 s j).ρ 12 = Pw := by
      rw [(hit j).1 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num), h12]
    refine ⟨?_, ?_⟩
    · simp only [slRok, slEv, e12]; exact ⟨trivial, by omega, by omega⟩
    · simp only [slEv, e12]
  have hok := ord_b_ok (lim := lim) (P := P) (d := d) s Tb Pw h13 h21 h22 hT0 hTr hsp hP1
  obtain ⟨g0, g1, g2, g3, gμ, gr, gc⟩ := hit (Pw-1)
  set sN := smIter ktE ordBBody 20 s (Pw-1) with hsN
  have n14 : sN.ρ 14 = Ot := by rw [g0 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num), h14]
  have n11 : sN.ρ 11 = N := by rw [g0 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num), h11]
  have hpost : smOk ktE lim P d lim.space ordPostB sN := by
    generalize sN = st at *
    simp +decide only [smOk, ordPostB, Sm.ok, Sm.step, slEv, slRok, Function.update_apply, n14, n11,
      ite_true, ite_false, add_assoc]
    and_intros <;> first | trivial | omega
  have key := smProc3_iends (lim := lim) (P := P) (d := d) (B := lim.space) ktE hB [] ordPostB
    ordBBody 20 (v 12 -' k 1) (Pw-1) s r0 hr0 trivial hbody hhi hok hpost
    (le_trans (by exact_mod_cast (show Pw-1 ≤ lim.space by omega)) hB)
  have hcb : ∀ st, smCost ktE ordBBody st ≤ 60 := by
    intro st; simp [smCost, ordBBody, Sm.cost, Expr.cost]
  have hpc2 : smCost ktE ordPostB sN ≤ 200 := by
    simp [smCost, ordPostB, Sm.cost, Expr.cost]
  refine ⟨smRun ktE ordPostB sN, key.mono ?_ (fun σ r h => h), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : ∑ j ∈ Finset.range (Pw-1), ((v 12 -' k 1).cost + smCost ktE ordBBody
        (smIter ktE ordBBody 20 (smRun ktE [] s) j) + 7) ≤ (Pw-1)*108 := by
      have := Finset.sum_le_card_nsmul (Finset.range (Pw-1)) (fun j => (v 12 -' k 1).cost + smCost ktE
        ordBBody (smIter ktE ordBBody 20 (smRun ktE [] s) j) + 7) 108 (fun j _ => by
          have := hcb (smIter ktE ordBBody 20 (smRun ktE [] s) j)
          simp [Expr.cost]; omega)
      simpa using this
    have h0 : smCost ktE [] s = 0 := rfl
    refine le_trans (Nat.add_le_add (le_of_eq h0) (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add h1 le_rfl) le_rfl) hpc2)) ?_
    simp only [Expr.cost]
    omega
  · simp only [smRun, ordPostB, Sm.step, slEv, Function.update_apply]; exact gμ
  · exact gr
  · intro z hz
    refine (gc (?_)) 
    · simp only [m3cells, Set.mem_ofPred_eq] at hz ⊢; have : Pw-1+1 = Pw := by omega
      rw [this]; exact hz
  · intro x hx
    simp only [smRun, ordPostB, Sm.step, slEv, Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact g0 x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · simp [smRun, ordPostB, Sm.step, slEv, Function.update_apply]
  · simp [smRun, ordPostB, Sm.step, slEv, Function.update_apply]
  · simp [smRun, ordPostB, Sm.step, slEv, Function.update_apply, n14, n11]
  · simp [smRun, ordPostB, Sm.step, slEv, Function.update_apply, n14, n11]

end

end
end Frontier
end APSPResearch

end

-- ported by pkg/scripts/port.py

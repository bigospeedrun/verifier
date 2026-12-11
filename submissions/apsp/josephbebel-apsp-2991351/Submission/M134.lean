import Submission.M100
import Submission.M128
import Submission.M130
import Submission.M131
import Submission.M133
import Submission.M137
import Submission.M139
import Submission.M145
import Submission.M4
import Submission.M6
import Submission.M85
import Submission.M86
import Submission.M90
import Submission.M92
import Submission.M97
import Submission.M98
import Submission.M99

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `FrontierH2_Q3_CsrJobsScatterBridge` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JB: the bridge `h2q3cjsBridge_proof : H2cjsBridge`
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3cjs_span {r : Set ℤ} {a n : ℕ} (h : ∀ i < n, ((a+i : ℕ) : ℤ) ∈ r) :
    oracleLightDenseSpan r (a : ℤ) (n : ℤ) := by
  intro i h0 hi
  obtain ⟨i', rfl⟩ : ∃ i' : ℕ, i = i' := ⟨i.toNat, by omega⟩
  have := h i' (by omega)
  simpa using this

theorem h2q3cjs_pre_succ (f : ℕ → ℕ) (j : ℕ) :
    h2q3cjsPre f (j+1) = h2q3cjsPre f j + f j := by
  unfold h2q3cjsPre; rw [List.range_succ]; simp

section Zl

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (I : H2Q3CIn x hp) (M : H2MMenu)

theorem h2q3cjs_zl_loc (c : ℕ) (hc : c < (h2q3cjF I).length) :
    ∃ z, h2q3cjZl I c = z ∧ z ∈ h2q3cjF I ∧
      (h2q3cjF I).countP (fun a => decide (a < z)) ≤ c ∧
      c < (h2q3cjF I).countP (fun a => decide (a < z)) +
        (h2q3cjF I).countP (fun a => decide (a = z)) := by
  have hS := h2q3cs_sorted (h2q3cjF I)
  have hperm := h2q3cs_perm (h2q3cjF I)
  have hc' : c < (h2q3csSort (h2q3cjF I)).length := by rw [h2q3cs_length]; exact hc
  refine ⟨(h2q3csSort (h2q3cjF I))[c], ?_, ?_, ?_, ?_⟩
  · show (h2q3csSort (h2q3cjF I)).getD c 0 = _
    rw [List.getD_eq_getElem _ _ hc']
  · exact hperm.mem_iff.mp (List.getElem_mem hc')
  · have := h2q3cs_count_le _ hS (fun a => decide (a < (h2q3csSort (h2q3cjF I))[c]))
      (by intro a b hab ha; simp at ha ⊢; omega) c hc' (by simp)
    rwa [hperm.countP_eq] at this
  · have := h2q3cs_count_gt _ hS (fun a => decide (a ≤ (h2q3csSort (h2q3cjF I))[c]))
      (by intro a b hab hb; simp at hb ⊢; omega) c hc' (by simp)
    rw [hperm.countP_eq, h2q3cs_le_split] at this
    omega

end Zl

theorem h2q3cjsBridge_proof : H2cjsBridge := by
  intro x _ hp I M y mem r hL hN hq hrow hjob hct hqb hqbl hrbl hzt hztl
  obtain ⟨hSqN, hrange⟩ := h2q3cjsRange_proof x hp I M hrow hjob
  have hlay : y.ct+3*(y.L+1) = y.qb ∧ y.qb+y.N = y.rb2 ∧ y.rb2+2*y.N = y.zt ∧
      y.zt+y.N = y.rcd := by
    simp [H2cjsLay.qb, H2cjsLay.rb2, H2cjsLay.zt, H2cjsLay.rcd]
  obtain ⟨l1, l2, l3, l4⟩ := hlay
  have hSqY : (h2q3cjsSq I M).length = y.N := by rw [hSqN, hN]
  unfold H2Q3CJBAt
  refine ⟨by omega, ?_, by omega, ⟨?_, ?_⟩, ?_⟩
  · have := h2q3cjs_span (r := r) (a := y.ct) (n := 3*(h2q3cjJobs I M).length) (by
      intro i hi
      have h := (hct (i/3) (by omega)).2.2.2 (i%3) (by omega)
      have e : y.ct+i = y.ct+3*(i/3)+i%3 := by omega
      rw [e]; exact h)
    push_cast at this; exact this
  · have := h2q3cjs_span (r := r) (a := y.zt) (n := (h2q3cjF I).length) (by
      intro i hi; exact hztl i (by omega))
    push_cast at this; exact this
  · intro c hc
    obtain ⟨z, hz, hzF, h1, h2⟩ := h2q3cjs_zl_loc I c hc
    have hzq : z < y.q := by
      rw [← h2q3cjsSq_map_fst I M] at hzF
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hzF
      exact (hrange e he).1.trans_eq hq.symm
    have hpre := h2q3cjs_pre_cntZ I M z
    have hcnt := h2q3cjs_cntZ_eq I M z
    have := hzt z hzq (c - h2q3cjsPre (h2q3cjsCntZ (h2q3cjsSq I M)) z) (by omega)
    have e : y.zt+c = y.zt+h2q3cjsPre (h2q3cjsCntZ (h2q3cjsSq I M)) z +
        (c - h2q3cjsPre (h2q3cjsCntZ (h2q3cjsSq I M)) z) := by omega
    rw [e, this, hz]
  · intro j hj
    dsimp only
    have hqj : (h2q3cjJobs I M)[j]? = some (h2q3cjJobs I M)[j] := List.getElem?_eq_getElem hj
    generalize (h2q3cjJobs I M)[j] = q at hqj ⊢
    obtain ⟨s, rb, cb⟩ := q
    obtain ⟨hrb, hcb, -⟩ := h2q3cjsJobs_index I M s hqj
    have hhas : 0 < h2q3cjNR I M s*h2q3cjNC I M s := Nat.mul_pos (by omega) (by omega)
    have hjL : j < y.L := by rw [hL]; exact hj
    set Sq := h2q3cjsSq I M with hSq
    have hcnt : h2q3cjCnt I M (s,rb,cb) = h2q3cjsCntJ Sq j := by
      have hocc := h2q3cjs_occ I M hrow hjob hqj
      have h1 := congrArg List.length hocc
      rw [List.length_map] at h1
      have h2 := h2q3cjs_range_filter (0,0,0,0) (fun e : H2cjsEnt => decide (e.2.1 = j)) Sq
      unfold h2q3cjCnt
      unfold h2q3cjsCntJ
      rw [← h2]
      rw [← h1]
      rfl
    have hpre := h2q3cjs_sumcnt Sq (fun e => e.2.1) (j+1)
    have hpre' : h2q3cjsPre (h2q3cjsCntJ Sq) (j+1) ≤ y.N := by
      have : h2q3cjsPre (h2q3cjsCntJ Sq) (j+1) = (Sq.filter fun e => decide (e.2.1 < j+1)).length := hpre
      rw [this, ← hSqY]; exact List.length_filter_le _ _
    rw [h2q3cjs_pre_succ] at hpre'
    refine ⟨y.qb+h2q3cjsPre (h2q3cjsCntJ Sq) j, y.rb2+2*h2q3cjsPre (h2q3cjsCntJ Sq) j, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      have hl : i < 3 := by simpa using hi
      have h := hct j hjL.le
      rw [hcnt]
      interval_cases i
      · simpa using h.1
      · simpa using h.2.1
      · simpa using h.2.2.1
    · omega
    · have := h2q3cjs_span (r := r) (a := y.qb+h2q3cjsPre (h2q3cjsCntJ Sq) j)
        (n := h2q3cjCnt I M (s,rb,cb)) (by
          intro i hi
          rw [hcnt] at hi
          have h := hqbl (h2q3cjsPre (h2q3cjsCntJ Sq) j+i) (by omega)
          have e : y.qb+h2q3cjsPre (h2q3cjsCntJ Sq) j+i = y.qb+(h2q3cjsPre (h2q3cjsCntJ Sq) j+i) := by omega
          rw [e]; exact h)
      exact_mod_cast this
    · omega
    · have := h2q3cjs_span (r := r) (a := y.rb2+2*h2q3cjsPre (h2q3cjsCntJ Sq) j)
        (n := 2*h2q3cjCnt I M (s,rb,cb)) (by
          intro i hi
          rw [hcnt] at hi
          have h := hrbl (2*h2q3cjsPre (h2q3cjsCntJ Sq) j+i) (by omega)
          have e : y.rb2+2*h2q3cjsPre (h2q3cjsCntJ Sq) j+i = y.rb2+(2*h2q3cjsPre (h2q3cjsCntJ Sq) j+i) := by omega
          rw [e]; exact h)
      exact_mod_cast this
    · intro i hi
      have hi' : i < (h2q3cjIdx I M (s,rb,cb)).length := hi
      obtain ⟨t, hidx, ht, hInc, hCell, h1, h2⟩ := h2q3ctc_inc I M (s,rb,cb) i hi'
      have hit : (h2q3cjIdx I M (s,rb,cb))[i] = t := (List.getElem?_eq_some_iff.mp hidx).2
      have hk := h2q3cjsSq_get I M s ht
      have hkN : h2q3cjPos I s t < y.N := by
        have := (List.getElem?_eq_some_iff.mp hk).1
        have h' : (h2q3cjsSq I M).length = y.N := hSqY
        omega
      have hslot := h2q3cjs_slot_eq I M hrow hjob hqj i hi'
      rw [hit] at hslot
      have hq3 := hqb _ hkN _ hk
      rw [hslot] at hq3
      refine ⟨?_, (I.il s)[t], hInc, ?_, ?_⟩
      · have e : y.qb+h2q3cjsPre (h2q3cjsCntJ Sq) j+i = y.qb+(h2q3cjsPre (h2q3cjsCntJ Sq) j+i) := by omega
        rw [e, hq3.1, h2q3cjs_cellK_eq, ← hCell]
      · have e : y.rb2+2*h2q3cjsPre (h2q3cjsCntJ Sq) j+2*i = y.rb2+2*(h2q3cjsPre (h2q3cjsCntJ Sq) j+i) := by omega
        rw [e, hq3.2.1]
        simp [h2q3cjsEnt, hhas]
      · have e : y.rb2+2*h2q3cjsPre (h2q3cjsCntJ Sq) j+2*i+1 = y.rb2+2*(h2q3cjsPre (h2q3cjsCntJ Sq) j+i)+1 := by omega
        rw [e, hq3.2.2]
        simp [h2q3cjsEnt, hhas]

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2q3cjsRange_proof
#print axioms APSPResearch.Frontier.h2q3cjsBridge_proof

end

/-! ### merged from `FrontierH2_Q3_OwnersGrpKDrvA` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `groups`, G4 `driver`: the procedure and its register segments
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

/-- Reads: `r₀`, the request count `reqs` (`M[10]`) and `w = 2F+3` (`M[13]`). -/
def h2q3ngkDrvRd : Stmt :=
  .set 3 (M (v 1 +' k 1)) ;; .set 5 (M (v 3 +' k 1)) ;; .set 6 (M (v 5 +' k 1)) ;;
  .set 7 (M (v 6 +' k 1)) ;; .set 8 (M (v 7 +' k 9)) ;; .set 9 (M (v 7 +' k 10)) ;;
  .set 10 (v 9 -' v 8) ;; .set 11 (M (v 5 +' k 3)) ;; .set 12 (M (v 11)) ;;
  .set 13 (v 12 +' v 12 +' k 3)

/-- The layout from the item count `M[14]`. -/
def h2q3ngkDrvLay : Stmt :=
  .set 15 (v 13 +' k 1) ;; .set 16 (v 2 +' v 14 *' v 15) ;; .set 17 (v 16 +' v 14 *' v 15) ;;
  .set 18 (v 17 +' v 14 *' v 13) ;; .set 19 (v 18 +' v 14 +' v 14) ;;
  .set 20 (v 19 +' v 14 +' v 14) ;; .set 21 (v 20 +' v 10 +' v 10) ;; .set 22 (v 21 +' v 14)

/-- The five record words. -/
def h2q3ngkDrvRec : Stmt :=
  .store (v 22) (v 22 +' k 5) ;; .store (v 22 +' k 1) (v 3) ;; .store (v 22 +' k 2) (v 23) ;;
  .store (v 22 +' k 3) (v 17) ;; .store (v 22 +' k 4) (v 20) ;; .set 0 (v 22)

/-- The procedure `driver`. -/
def h2q3ngkDrvBody (A : H2Q3NGAddr) : Stmt :=
  h2q3ngkDrvRd ;; .call A.gcopy [v 1, v 2] 14 ;; h2q3ngkDrvLay ;;
  .call A.sort [v 14, v 15, v 2, v 16] 24 ;; .call A.gnum [v 2, v 14, v 13, v 17, v 18] 23 ;;
  .call A.sort [v 14, k 2, v 18, v 19] 24 ;; .call A.rlist [v 18, v 14, v 10, v 20, v 21] 24 ;;
  h2q3ngkDrvRec

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
theorem h2q3ngkDrvRd_run {σ : State} {r : Set ℤ} {r₂ fr₂ r₀ rd ra ctx geo F reqs : ℕ}
    (hS : Std lim) (h1 : σ.loc 1 = r₂)
    (t1 : σ.mem (r₂+1) = r₀) (l1 : ((r₂+1 : ℕ) : ℤ) ∈ r)
    (hrd : σ.mem (r₀+1) = rd) (lrd : ((r₀+1 : ℕ) : ℤ) ∈ r)
    (hra : σ.mem (rd+1) = ra) (lra : ((rd+1 : ℕ) : ℤ) ∈ r)
    (hgeo : σ.mem (rd+3) = geo) (lgeo : ((rd+3 : ℕ) : ℤ) ∈ r)
    (hctx : σ.mem (ra+1) = ctx) (lctx : ((ra+1 : ℕ) : ℤ) ∈ r)
    (hreq : σ.mem (ctx+10)-σ.mem (ctx+9) = (reqs : ℤ))
    (l9 : ((ctx+9 : ℕ) : ℤ) ∈ r) (l10 : ((ctx+10 : ℕ) : ℤ) ∈ r)
    (hF : σ.mem geo = F) (lF : (geo : ℤ) ∈ r)
    (hsp : r₂+1 < lim.space) (hsp2 : rd+4 < lim.space) (hsp3 : ra+2 < lim.space)
    (hsp4 : ctx+11 < lim.space) (hsp5 : r₀+2 < lim.space) (hsp6 : geo < lim.space)
    (hFw : 2*F+3 ≤ lim.space) (hrw : (reqs : ℤ) ≤ lim.word) :
    IEnds lim P d h2q3ngkDrvRd σ r 200 fun σ' r' =>
      (∀ x, x ≠ 3 → x ≠ 5 → x ≠ 6 → x ≠ 7 → x ≠ 8 → x ≠ 9 → x ≠ 10 → x ≠ 11 → x ≠ 12 → x ≠ 13 →
        σ'.loc x = σ.loc x) ∧ σ'.mem = σ.mem ∧ r' = r ∧ σ'.loc 3 = r₀ ∧
      σ'.loc 10 = reqs ∧ σ'.loc 13 = ((2*F+3 : ℕ) : ℤ) := by
  have hw := hS.space_le
  have hc := hS.const_le
  unfold h2q3ngkDrvRd
  refine IEnds.ngkSetV (r₀ : ℤ) (by rw [ngk_ldval (A := r₂) h1]; exact t1)
    (by ngk_side [h1]) (by ngk_side [h1, l1]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (rd : ℤ) (by rw [ngk_ldval (A := r₀) (by simp [Function.update_apply])]; exact hrd)
    (by ngk_side []) (by ngk_side [lrd]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (ra : ℤ) (by rw [ngk_ldval (A := rd) (by simp [Function.update_apply])]; exact hra)
    (by ngk_side []) (by ngk_side [lra]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (ctx : ℤ) (by rw [ngk_ldval (A := ra) (by simp [Function.update_apply])]; exact hctx)
    (by ngk_side []) (by ngk_side [lctx]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (σ.mem (ctx+9)) (by rw [ngk_ldval (A := ctx) (by simp [Function.update_apply])])
    (by ngk_side []) (by ngk_side [l9]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (σ.mem (ctx+10)) (by rw [ngk_ldval (A := ctx) (by simp [Function.update_apply])])
    (by ngk_side []) (by ngk_side [l10]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (reqs : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply]; omega)
    (by ngk_side []) (by ngk_side []) (by ngk_side []) ?_
  refine IEnds.ngkSetV (geo : ℤ) (by rw [ngk_ldval (A := rd) (by simp [Function.update_apply])]; exact hgeo)
    (by ngk_side []) (by ngk_side [lgeo]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (F : ℤ) (by rw [ngk_ldval0 (A := geo) (by simp [Function.update_apply])]; exact hF)
    (by ngk_side []) (by ngk_side [lF]) (by ngk_side []) ?_
  refine IEnds.ngkSetLV ((2*F+3 : ℕ) : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply]; omega)
    (by ngk_side []) (by ngk_side []) (by ngk_side []) ?_
  refine ⟨fun x h3 h5 h6 h7 h8 h9 h10 h11 h12 h13 => ?_, rfl, rfl, ?_, ?_, ?_⟩
  · simp [Function.update_apply, h3, h5, h6, h7, h8, h9, h10, h11, h12, h13]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersGrpKDrvB` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `groups`, G4 `driver`: run lemmas for the layout and the record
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
section
variable {lim : Limits} {P : Program} {d : ℕ}

macro "ngk_val" " [" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp [Expr.val, Op.eval, Function.update_apply, $ts,*] <;> (push_cast; ring)))

/-- Side conditions of one step, with a linear fallback for the products. -/
macro "ngk_lin" " [" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp [Limits.Addr, abs_le, -abs_mul, Expr.Safe, Cond.Safe, Cond.Holds, Expr.val,
    Op.eval, OracleNativeExpressionReads, OracleNativeConditionReads, Function.update_apply,
    Expr.cost, Cond.cost, $ts,*] <;>
    first | omega | assumption_mod_cast | (push_cast at *; and_intros <;> nlinarith)))

theorem h2q3ngkDrvLay_run {σ : State} {r : Set ℤ} {fr₂ m w reqs : ℕ}
    (hS : Std lim) (h2 : σ.loc 2 = fr₂) (h10 : σ.loc 10 = reqs)
    (h13 : σ.loc 13 = (w : ℤ)) (h14 : σ.loc 14 = m)
    (hsp : fr₂+(m+1)*(3*w+7)+2*reqs+5 ≤ lim.space) :
    IEnds lim P d h2q3ngkDrvLay σ r 100 fun σ' r' =>
      (∀ x, (x < 15 ∨ 22 < x) → σ'.loc x = σ.loc x) ∧ σ'.mem = σ.mem ∧ r' = r ∧
      σ'.loc 15 = ((w+1 : ℕ) : ℤ) ∧ σ'.loc 16 = ((fr₂+m*(w+1) : ℕ) : ℤ) ∧
      σ'.loc 17 = ((fr₂+m*(w+1)+m*(w+1) : ℕ) : ℤ) ∧
      σ'.loc 18 = ((fr₂+m*(w+1)+m*(w+1)+m*(w) : ℕ) : ℤ) ∧
      σ'.loc 19 = ((fr₂+m*(w+1)+m*(w+1)+m*(w)+m+m : ℕ) : ℤ) ∧
      σ'.loc 20 = ((fr₂+m*(w+1)+m*(w+1)+m*(w)+m+m+m+m : ℕ) : ℤ) ∧
      σ'.loc 21 = ((fr₂+m*(w+1)+m*(w+1)+m*(w)+m+m+m+m+reqs+reqs : ℕ) : ℤ) ∧
      σ'.loc 22 = ((fr₂+m*(w+1)+m*(w+1)+m*(w)+m+m+m+m+reqs+reqs+m : ℕ) : ℤ) := by
  have hw := hS.space_le
  have hc := hS.const_le
  have hFw : w+1 ≤ lim.space := by nlinarith
  have hmF : (0:ℤ) ≤ (m:ℤ)*w := by positivity
  unfold h2q3ngkDrvLay
  refine IEnds.ngkSetV (((w+1) : ℕ) : ℤ) (by ngk_val [h13, h2, h10, h14]) (by ngk_lin [h13, h2, h10, h14]) (by ngk_lin []) (by ngk_lin []) ?_
  refine IEnds.ngkSetV (((fr₂+m*(w+1)) : ℕ) : ℤ) (by ngk_val [h13, h2, h10, h14]) (by ngk_lin [h13, h2, h10, h14]) (by ngk_lin []) (by ngk_lin []) ?_
  refine IEnds.ngkSetV (((fr₂+m*(w+1)+m*(w+1)) : ℕ) : ℤ) (by ngk_val [h13, h2, h10, h14]) (by ngk_lin [h13, h2, h10, h14]) (by ngk_lin []) (by ngk_lin []) ?_
  refine IEnds.ngkSetV (((fr₂+m*(w+1)+m*(w+1)+m*(w)) : ℕ) : ℤ) (by ngk_val [h13, h2, h10, h14]) (by ngk_lin [h13, h2, h10, h14]) (by ngk_lin []) (by ngk_lin []) ?_
  refine IEnds.ngkSetV (((fr₂+m*(w+1)+m*(w+1)+m*(w)+m+m) : ℕ) : ℤ) (by ngk_val [h13, h2, h10, h14]) (by ngk_lin [h13, h2, h10, h14]) (by ngk_lin []) (by ngk_lin []) ?_
  refine IEnds.ngkSetV (((fr₂+m*(w+1)+m*(w+1)+m*(w)+m+m+m+m) : ℕ) : ℤ) (by ngk_val [h13, h2, h10, h14]) (by ngk_lin [h13, h2, h10, h14]) (by ngk_lin []) (by ngk_lin []) ?_
  refine IEnds.ngkSetV (((fr₂+m*(w+1)+m*(w+1)+m*(w)+m+m+m+m+reqs+reqs) : ℕ) : ℤ) (by ngk_val [h13, h2, h10, h14]) (by ngk_lin [h13, h2, h10, h14]) (by ngk_lin []) (by ngk_lin []) ?_
  refine IEnds.ngkSetLV (((fr₂+m*(w+1)+m*(w+1)+m*(w)+m+m+m+m+reqs+reqs+m) : ℕ) : ℤ) (by ngk_val [h13, h2, h10, h14]) (by ngk_lin [h13, h2, h10, h14]) (by ngk_lin []) (by ngk_lin []) ?_
  refine ⟨fun x hx => by simp [Function.update_apply]; omega, rfl, rfl, ?_⟩
  simp [Function.update_apply]

theorem h2q3ngkDrvRec_run {σ : State} {r : Set ℤ} {rc r₀ ng gdT rOff : ℕ}
    (hS : Std lim) (h22 : σ.loc 22 = rc) (h3 : σ.loc 3 = r₀) (h23 : σ.loc 23 = ng)
    (h17 : σ.loc 17 = gdT) (h20 : σ.loc 20 = rOff) (hsp : rc+5 ≤ lim.space)
    (hv : max (max (max r₀ ng) (max gdT rOff)) 0 ≤ lim.space) :
    IEnds lim P d h2q3ngkDrvRec σ r 100 fun σ' r' =>
      σ'.loc 0 = rc ∧ (∀ y, (y < rc ∨ rc+5 ≤ y) → σ'.mem y = σ.mem y) ∧
      σ'.mem rc = ((rc+5 : ℕ) : ℤ) ∧ σ'.mem (rc+1) = r₀ ∧ σ'.mem (rc+2) = ng ∧
      σ'.mem (rc+3) = gdT ∧ σ'.mem (rc+4) = rOff ∧ r ⊆ r' ∧
      (∀ i, i < 5 → ((rc+i : ℕ) : ℤ) ∈ r') := by
  have hw := hS.space_le
  have hc := hS.const_le
  unfold h2q3ngkDrvRec
  have hsum : rc+4 < lim.space := by omega
  refine IEnds.ngkStoreV rc ((rc+5 : ℕ) : ℤ) (by ngk_val [h22]) (by ngk_val [h22]) (by ngk_lin [h22]) (by ngk_lin [h22]) (by omega) (by ngk_lin [h22]) (by ngk_lin [h22]) (by ngk_lin []) ?_
  refine IEnds.ngkStoreV (rc+1) (r₀ : ℤ) (by ngk_val [h22]) (by ngk_val [h3]) (by ngk_lin [h22]) (by ngk_lin [h3]) (by omega) (by ngk_lin [h22]) (by ngk_lin [h3]) (by ngk_lin []) ?_
  refine IEnds.ngkStoreV (rc+2) (ng : ℤ) (by ngk_val [h22]) (by ngk_val [h23]) (by ngk_lin [h22]) (by ngk_lin [h23]) (by omega) (by ngk_lin [h22]) (by ngk_lin [h23]) (by ngk_lin []) ?_
  refine IEnds.ngkStoreV (rc+3) (gdT : ℤ) (by ngk_val [h22]) (by ngk_val [h17]) (by ngk_lin [h22]) (by ngk_lin [h17]) (by omega) (by ngk_lin [h22]) (by ngk_lin [h17]) (by ngk_lin []) ?_
  refine IEnds.ngkStoreV (rc+4) (rOff : ℤ) (by ngk_val [h22]) (by ngk_val [h20]) (by ngk_lin [h22]) (by ngk_lin [h20]) (by omega) (by ngk_lin [h22]) (by ngk_lin [h20]) (by ngk_lin []) ?_
  refine IEnds.ngkSetLV (rc : ℤ) (by ngk_val [h22]) (by ngk_lin [h22]) (by ngk_lin []) (by ngk_lin []) ?_
  refine ⟨by simp [Function.update_apply], fun y hy => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Function.update_apply]
    split_ifs <;> first | omega | rfl
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · intro y hy
    simp only [Set.mem_insert_iff]
    right; right; right; right; right; exact hy
  · intro i hi
    simp only [Set.mem_insert_iff]
    interval_cases i <;> simp
end
end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersGrpKDrvC` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `groups`, G4 `driver`: sequencing helpers and the cost arithmetic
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

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- Sequencing with explicit budgets. -/
theorem IEnds.ngkSeq {σ : State} {r : Set ℤ} {s₁ s₂ : Stmt} {Q Q₁ : State → Set ℤ → Prop}
    (T₁ Tr : ℕ) (h₁ : IEnds lim P d s₁ σ r T₁ Q₁)
    (h₂ : ∀ σ' r', Q₁ σ' r' → IEnds lim P d s₂ σ' r' Tr Q) :
    IEnds lim P d (s₁ ;; s₂) σ r (T₁+Tr) Q :=
  IEnds.seq T₁ h₁ (fun σ' r' h => (h₂ σ' r' h).mono (by omega) (fun _ _ h => h)) (by omega)

/-- A call followed by the rest. -/
theorem IEnds.ngkCall {σ : State} {r : Set ℤ} {p x : ℕ} {args : List Expr} {vals : List ℤ}
    {T' : ℕ} {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} {s : Stmt} {Q : State → Set ℤ → Prop}
    (Tc Tr : ℕ) (hp : IMeets lim P p (d+1) vals σ.mem r T' R) (ha : ∀ e ∈ args, e.Safe lim σ)
    (hv : args.map (·.val σ) = vals) (hra : ∀ e ∈ args, OracleNativeExpressionReads σ r e)
    (hd : d < lim.depth) (hT : (args.map Expr.cost).sum+2+T' ≤ Tc)
    (h : ∀ ret μ' r', R ret μ' r' →
      IEnds lim P d s ⟨Function.update σ.loc x ret, μ'⟩ r' Tr Q) :
    IEnds lim P d (.call p args x ;; s) σ r (Tc+Tr) Q :=
  IEnds.ngkSeq Tc Tr (Q₁ := fun σ' r' => ∃ ret μ', R ret μ' r' ∧
      σ' = ⟨Function.update σ.loc x ret, μ'⟩)
    (IEnds.call hp ha hv hra hd hT (fun ret μ' r' hR => ⟨ret, μ', hR, rfl⟩))
    (by rintro σ' r' ⟨ret, μ', hR, rfl⟩; exact h ret μ' r' hR)

end

/-- The cost arithmetic: all stages fit `c·(work+1)`. -/
theorem h2q3ngk_drv_cost (c0 c1 c2 c3 m F reqs : ℕ) :
    200 + (c1*((m+1)*(2*F+5)+reqs) + 20) + (100 + ((c0*((m+1)*(Nat.log 2 m+1)*(2*F+5)) + 20) +
      ((c2*((m+1)*(2*F+4)) + 20) + ((c0*((m+1)*(Nat.log 2 m+1)*3) + 20) +
      ((c3*(m+reqs+1) + 20) + 100))))) ≤
    (2*c0+c1+c2+c3+700)*(((m+1)*(Nat.log 2 m+1)*(2*F+5)+reqs+1)+1) := by
  set L := Nat.log 2 m + 1 with hL
  have hL1 : 1 ≤ L := by omega
  set X := (m+1)*L*(2*F+5) with hX
  have h1 : (m+1)*(2*F+5) ≤ X := by
    rw [hX]; nlinarith [Nat.zero_le (m*F), Nat.zero_le (m*L)]
  have h2 : (m+1)*(2*F+4) ≤ X := by
    have : (m+1)*(2*F+4) ≤ (m+1)*(2*F+5) := Nat.mul_le_mul_left _ (by omega)
    omega
  have h3 : (m+1)*L*3 ≤ X := by
    rw [hX]; exact Nat.mul_le_mul_left _ (by omega)
  have h4 : m+1 ≤ X := by
    have : (m+1)*1 ≤ (m+1)*(2*F+5) := Nat.mul_le_mul_left _ (by omega)
    omega
  have e1 : c1*((m+1)*(2*F+5)+reqs) ≤ c1*(X+reqs+1+1) := Nat.mul_le_mul_left _ (by omega)
  have e2 : c0*X ≤ c0*(X+reqs+1+1) := Nat.mul_le_mul_left _ (by omega)
  have e3 : c2*((m+1)*(2*F+4)) ≤ c2*(X+reqs+1+1) := Nat.mul_le_mul_left _ (by omega)
  have e4 : c0*((m+1)*L*3) ≤ c0*(X+reqs+1+1) := Nat.mul_le_mul_left _ (by omega)
  have e5 : c3*(m+reqs+1) ≤ c3*(X+reqs+1+1) := Nat.mul_le_mul_left _ (by omega)
  have e6 : 700 ≤ 700*(X+reqs+1+1) := by nlinarith
  nlinarith

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomD9A` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 geometry, p9 `driver`: the program (prefix `h2q3g9_`, files `DictGeomD9*`)

STATUS: DONE.  `h2q3g_p9_driver_done` is in D9P (c = cp+cw+ck+cu+800); axioms propext, Classical.choice,
Quot.sound.  Files: A program/registers, B reads, C layout/header/record run lemmas, D word arithmetic,
E plan numerics (`h2q3g9_nums`), F rows stage, G plan+units stages, H row/pick lemmas, I pick loop,
J tail post def, K tail chain, L qwTab lemma, M frame/raise of the old formats, N `H2Q3GRes` assembly,
O key theorem, P cost + spec + part + `_done`.
Spec changes made (approved): `h2q3gDepth F0 := 33+F0`, PlanSpec hyp `d+h2q3gDepth Q.F <= lim.depth+1`
(the call to `plan` is at depth d+1), K4Part hdd line.  D9K compiles in ~3 min.

Registers: 0 = b/ret, 1 = r0, 2 = fr0, 3 = ra, 4 = dsc, 5 = qwTab, 6 = S, 7 = R, 8 = m, 9 = F,
10 = T, 11 = L, 12 = nmax, 13 = partTab, 14 = pickTab, 15 = unitTab, 16 = r', 17 = w0,
18 = loop var z, 19 = call scratch, 20 = pick value.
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

/-- `ra`, `dsc`, `qwTab`. -/
def h2q3g9Rd1 : Stmt :=
  .set 3 (M (v 1 +' k 1)) ;; .set 4 (M (v 1 +' k 2)) ;; .set 5 (M (v 4 +' k 7))

/-- The plan record: `S,R,m,F,T,L,nmax` (cells `fr0+7+{0,1,2,4,5,6,7}`). -/
def h2q3g9Rd2 : Stmt :=
  .set 6 (M (v 2 +' k 7)) ;; .set 7 (M (v 2 +' k 8)) ;; .set 8 (M (v 2 +' k 9)) ;;
  .set 9 (M (v 2 +' k 11)) ;; .set 10 (M (v 2 +' k 12)) ;; .set 11 (M (v 2 +' k 13)) ;;
  .set 12 (M (v 2 +' k 14))

/-- The layout. -/
def h2q3g9Lay : Stmt :=
  .set 13 (v 2 +' k 15) ;; .set 14 (v 13 +' v 10 *' v 6) ;; .set 15 (v 14 +' v 7) ;;
  .set 16 (v 15 +' v 10 *' v 9 *' (v 11 +' k 2)) ;; .set 17 (v 16 +' k 4)

/-- The header `[F,T,L,nmax,partTab,pickTab,unitTab]` at `fr0`. -/
def h2q3g9Hdr : Stmt :=
  .store (v 2) (v 9) ;; .store (v 2 +' k 1) (v 10) ;; .store (v 2 +' k 2) (v 11) ;;
  .store (v 2 +' k 3) (v 12) ;; .store (v 2 +' k 4) (v 13) ;; .store (v 2 +' k 5) (v 14) ;;
  .store (v 2 +' k 6) (v 15)

/-- One request: `pickTab+z := pick(S,F,T,partTab, qwTab+z*S, w0)`. -/
def h2q3g9Loop (pick : ℕ) : Stmt :=
  Stmt.for 18 (v 7)
    (.call pick [v 6, v 9, v 10, v 13, v 5 +' v 18 *' v 6, v 17] 20 ;;
      .store (v 14 +' v 18) (v 20))

/-- The record `[fr', ra, dsc, geo]` at `r'`, result `r'`. -/
def h2q3g9Rec : Stmt :=
  .store (v 16) (v 17) ;; .store (v 16 +' k 1) (v 3) ;; .store (v 16 +' k 2) (v 4) ;;
  .store (v 16 +' k 3) (v 2) ;; .set 0 (v 16)

/-- Everything after the plan call. -/
def h2q3g9Tail (A : H2Q3GAddr) : Stmt :=
  h2q3g9Rd2 ;; h2q3g9Lay ;; h2q3g9Hdr ;; .call A.rows [v 6, v 9, v 10, v 13, v 17] 19 ;;
  h2q3g9Loop A.pick ;; .call A.units [v 8, v 9, v 11, v 10, v 15] 19 ;; h2q3g9Rec

/-- The driver body. -/
def h2q3g9Body (A : H2Q3GAddr) : Stmt :=
  h2q3g9Rd1 ;; .call A.plan [v 1, v 2 +' k 7, v 2 +' k 15] 19 ;; h2q3g9Tail A

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomD9B` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 geometry, p9 `driver`: run lemmas of the straight-line blocks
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

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3g9Rd1_run {σ : State} {r : Set ℤ} {r₀ ra dsc qw : ℕ} (hS : Std lim)
    (h1 : σ.loc 1 = r₀) (m1 : σ.mem (r₀+1) = ra) (l1 : ((r₀+1 : ℕ) : ℤ) ∈ r)
    (m2 : σ.mem (r₀+2) = dsc) (l2 : ((r₀+2 : ℕ) : ℤ) ∈ r)
    (m7 : σ.mem (dsc+7) = qw) (l7 : ((dsc+7 : ℕ) : ℤ) ∈ r)
    (hsp : max (r₀+2) (dsc+7) < lim.space) :
    IEnds lim P d h2q3g9Rd1 σ r 100 fun σ' r' =>
      (∀ x, x ≠ 3 → x ≠ 4 → x ≠ 5 → σ'.loc x = σ.loc x) ∧ σ'.mem = σ.mem ∧ r' = r ∧
        σ'.loc 3 = ra ∧ σ'.loc 4 = dsc ∧ σ'.loc 5 = qw := by
  have hw := hS.space_le
  have hc := hS.const_le
  unfold h2q3g9Rd1
  refine IEnds.ngkSetV (ra : ℤ) (by rw [ngk_ldval (A := r₀) h1]; exact m1)
    (by ngk_side [h1]) (by ngk_side [h1, l1]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (dsc : ℤ) (by rw [ngk_ldval (A := r₀) (by simp [Function.update_apply, h1])]; exact m2)
    (by ngk_side [h1]) (by ngk_side [h1, l2]) (by ngk_side []) ?_
  refine IEnds.ngkSetLV (qw : ℤ) (by rw [ngk_ldval (A := dsc) (by simp [Function.update_apply])]; exact m7)
    (by ngk_side []) (by ngk_side [l7]) (by ngk_side []) ?_
  refine ⟨fun x h3 h4 h5 => ?_, rfl, rfl, ?_, ?_, ?_⟩
  · simp [Function.update_apply, h3, h4, h5]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]

theorem h2q3g9Rd2_run {σ : State} {r : Set ℤ} {fr₀ S R m n F T L nm : ℕ} (hS : Std lim)
    (h2 : σ.loc 2 = fr₀)
    (hseg : Seg σ.mem (fr₀+7) [(S : ℤ),(R : ℤ),(m : ℤ),(n : ℤ),(F : ℤ),(T : ℤ),(L : ℤ),(nm : ℤ)])
    (hden : oracleLightDenseSpan r (fr₀+7 : ℕ) 8) (hsp : fr₀+15 < lim.space) :
    IEnds lim P d h2q3g9Rd2 σ r 200 fun σ' r' =>
      (∀ x, x < 6 ∨ 12 < x → σ'.loc x = σ.loc x) ∧ σ'.mem = σ.mem ∧ r' = r ∧
        σ'.loc 6 = S ∧ σ'.loc 7 = R ∧ σ'.loc 8 = m ∧ σ'.loc 9 = F ∧ σ'.loc 10 = T ∧
        σ'.loc 11 = L ∧ σ'.loc 12 = nm := by
  have hw := hS.space_le
  have hc := hS.const_le
  have lv : ∀ i : ℕ, i < 8 → ((fr₀+7+i : ℕ) : ℤ) ∈ r := fun i hi => by
    have := hden i (by positivity) (by exact_mod_cast hi); simpa using this
  have g : ∀ i w, i < 8 → ([(S : ℤ),(R : ℤ),(m : ℤ),(n : ℤ),(F : ℤ),(T : ℤ),(L : ℤ),(nm : ℤ)])[i]? = some w →
      σ.mem (fr₀+7+i) = w := fun i w _ hi => by
    obtain ⟨hl, e⟩ := List.getElem?_eq_some_iff.mp hi
    rw [hseg i hl, e]
  have a0 := g 0 _ (by omega) rfl
  have a1 := g 1 _ (by omega) rfl
  have a2 := g 2 _ (by omega) rfl
  have a4 := g 4 _ (by omega) rfl
  have a5 := g 5 _ (by omega) rfl
  have a6 := g 6 _ (by omega) rfl
  have a7 := g 7 _ (by omega) rfl
  have l0 := lv 0 (by omega)
  have l1 := lv 1 (by omega)
  have l2 := lv 2 (by omega)
  have l4 := lv 4 (by omega)
  have l5 := lv 5 (by omega)
  have l6 := lv 6 (by omega)
  have l7 := lv 7 (by omega)
  unfold h2q3g9Rd2
  refine IEnds.ngkSetV (S : ℤ) (by rw [ngk_ldval (A := fr₀) h2]; exact a0)
    (by ngk_side [h2]) (by ngk_side [h2, l0]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (R : ℤ) (by rw [ngk_ldval (A := fr₀) (by simp [Function.update_apply, h2])]; exact a1)
    (by ngk_side [h2]) (by ngk_side [h2, l1]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (m : ℤ) (by rw [ngk_ldval (A := fr₀) (by simp [Function.update_apply, h2])]; exact a2)
    (by ngk_side [h2]) (by ngk_side [h2, l2]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (F : ℤ) (by rw [ngk_ldval (A := fr₀) (by simp [Function.update_apply, h2])]; exact a4)
    (by ngk_side [h2]) (by ngk_side [h2, l4]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (T : ℤ) (by rw [ngk_ldval (A := fr₀) (by simp [Function.update_apply, h2])]; exact a5)
    (by ngk_side [h2]) (by ngk_side [h2, l5]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (L : ℤ) (by rw [ngk_ldval (A := fr₀) (by simp [Function.update_apply, h2])]; exact a6)
    (by ngk_side [h2]) (by ngk_side [h2, l6]) (by ngk_side []) ?_
  refine IEnds.ngkSetLV (nm : ℤ) (by rw [ngk_ldval (A := fr₀) (by simp [Function.update_apply, h2])]; exact a7)
    (by ngk_side [h2]) (by ngk_side [h2, l7]) (by ngk_side []) ?_
  refine ⟨fun x hx => ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Function.update_apply]
    omega
  all_goals simp [Function.update_apply]

end
end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomD9C` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 geometry, p9 `driver`: layout, header and record run lemmas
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

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3g9Lay_run {σ : State} {r : Set ℤ} {fr₀ S R F T L : ℕ} (hS : Std lim)
    (h2 : σ.loc 2 = fr₀) (h6 : σ.loc 6 = S) (h7 : σ.loc 7 = R) (h9 : σ.loc 9 = F)
    (h10 : σ.loc 10 = T) (h11 : σ.loc 11 = L)
    (hsp : fr₀+15+T*S+R+T*F*(L+2)+4 ≤ lim.space) (hL : (L : ℤ)+2 ≤ lim.word) :
    IEnds lim P d h2q3g9Lay σ r 100 fun σ' r' =>
      (∀ x, x < 13 ∨ 17 < x → σ'.loc x = σ.loc x) ∧ σ'.mem = σ.mem ∧ r' = r ∧
        σ'.loc 13 = ((fr₀+15 : ℕ) : ℤ) ∧ σ'.loc 14 = ((fr₀+15+T*S : ℕ) : ℤ) ∧
        σ'.loc 15 = ((fr₀+15+T*S+R : ℕ) : ℤ) ∧
        σ'.loc 16 = ((fr₀+15+T*S+R+T*F*(L+2) : ℕ) : ℤ) ∧
        σ'.loc 17 = ((fr₀+15+T*S+R+T*F*(L+2)+4 : ℕ) : ℤ) := by
  have hw := hS.space_le
  have hc := hS.const_le
  have hTF : 0 ≤ (T : ℤ)*F := by positivity
  have hTS : 0 ≤ (T : ℤ)*S := by positivity
  have hq : T*F ≤ T*F*(L+2) := Nat.le_mul_of_pos_right _ (by omega)
  have hq2 : (T*F : ℕ) ≤ lim.space := by omega
  have hq3 : T*S ≤ lim.space := by omega
  unfold h2q3g9Lay
  refine IEnds.ngkSetV (((fr₀+15) : ℕ) : ℤ) (by ngk_val [h2]) (by ngk_lin [h2]) (by ngk_lin []) (by ngk_lin []) ?_
  refine IEnds.ngkSetV (((fr₀+15+T*S) : ℕ) : ℤ) (by ngk_val [h6, h10]) (by ngk_lin [h6, h10]) (by ngk_lin []) (by ngk_lin []) ?_
  refine IEnds.ngkSetV (((fr₀+15+T*S+R) : ℕ) : ℤ) (by ngk_val [h7]) (by ngk_lin [h7]) (by ngk_lin []) (by ngk_lin []) ?_
  refine IEnds.ngkSetV (((fr₀+15+T*S+R+T*F*(L+2)) : ℕ) : ℤ) (by ngk_val [h9, h10, h11]) (by ngk_lin [h9, h10, h11]) (by ngk_lin []) (by ngk_lin []) ?_
  refine IEnds.ngkSetLV (((fr₀+15+T*S+R+T*F*(L+2)+4) : ℕ) : ℤ) (by ngk_val []) (by ngk_lin []) (by ngk_lin []) (by ngk_lin []) ?_
  refine ⟨fun x hx => by simp [Function.update_apply]; omega, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Function.update_apply]

theorem h2q3g9Hdr_run {σ : State} {r : Set ℤ} {fr₀ F T L nm pt pk ut : ℕ} (hS : Std lim)
    (h2 : σ.loc 2 = fr₀) (h9 : σ.loc 9 = F) (h10 : σ.loc 10 = T) (h11 : σ.loc 11 = L)
    (h12 : σ.loc 12 = nm) (h13 : σ.loc 13 = pt) (h14 : σ.loc 14 = pk) (h15 : σ.loc 15 = ut)
    (hsp : fr₀+7 ≤ lim.space) (hLw : (L : ℤ) ≤ lim.word)
    (hv : (F : ℤ) ≤ lim.word ∧ (T : ℤ) ≤ lim.word ∧ (nm : ℤ) ≤ lim.word ∧ (pt : ℤ) ≤ lim.word ∧
      (pk : ℤ) ≤ lim.word ∧ (ut : ℤ) ≤ lim.word) :
    IEnds lim P d h2q3g9Hdr σ r 200 fun σ' r' =>
      σ'.loc = σ.loc ∧ (∀ y, (y < fr₀ ∨ fr₀+7 ≤ y) → σ'.mem y = σ.mem y) ∧ r ⊆ r' ∧
      Seg σ'.mem fr₀ [(F : ℤ),(T : ℤ),(L : ℤ),(nm : ℤ),(pt : ℤ),(pk : ℤ),(ut : ℤ)] ∧
      (∀ i, i < 7 → ((fr₀+i : ℕ) : ℤ) ∈ r') := by
  have hw := hS.space_le
  have hc := hS.const_le
  obtain ⟨v1, v2, v4, v5, v6, v7⟩ := hv
  unfold h2q3g9Hdr
  refine IEnds.ngkStoreV fr₀ (F : ℤ) (by ngk_val [h2]) (by ngk_val [h9]) (by ngk_lin [h2]) (by ngk_lin [h9]) (by omega) (by ngk_lin [h2]) (by ngk_lin [h9]) (by ngk_lin []) ?_
  refine IEnds.ngkStoreV (fr₀+1) (T : ℤ) (by ngk_val [h2]) (by ngk_val [h10]) (by ngk_lin [h2]) (by ngk_lin [h10]) (by omega) (by ngk_lin [h2]) (by ngk_lin [h10]) (by ngk_lin []) ?_
  refine IEnds.ngkStoreV (fr₀+2) (L : ℤ) (by ngk_val [h2]) (by ngk_val [h11]) (by ngk_lin [h2]) (by ngk_lin [h11]) (by omega) (by ngk_lin [h2]) (by ngk_lin [h11]) (by ngk_lin []) ?_
  refine IEnds.ngkStoreV (fr₀+3) (nm : ℤ) (by ngk_val [h2]) (by ngk_val [h12]) (by ngk_lin [h2]) (by ngk_lin [h12]) (by omega) (by ngk_lin [h2]) (by ngk_lin [h12]) (by ngk_lin []) ?_
  refine IEnds.ngkStoreV (fr₀+4) (pt : ℤ) (by ngk_val [h2]) (by ngk_val [h13]) (by ngk_lin [h2]) (by ngk_lin [h13]) (by omega) (by ngk_lin [h2]) (by ngk_lin [h13]) (by ngk_lin []) ?_
  refine IEnds.ngkStoreV (fr₀+5) (pk : ℤ) (by ngk_val [h2]) (by ngk_val [h14]) (by ngk_lin [h2]) (by ngk_lin [h14]) (by omega) (by ngk_lin [h2]) (by ngk_lin [h14]) (by ngk_lin []) ?_
  refine IEnds.ngkStoreLV (fr₀+6) (ut : ℤ) (by ngk_val [h2]) (by ngk_val [h15]) (by ngk_lin [h2]) (by ngk_lin [h15]) (by omega) (by ngk_lin [h2]) (by ngk_lin [h15]) (by ngk_lin []) ?_
  refine ⟨rfl, fun y hy => ?_, ?_, ?_, ?_⟩
  · simp only [Function.update_apply]
    split_ifs <;> first | omega | rfl
  · intro y hy
    simp only [Set.mem_insert_iff]
    tauto
  · intro i hi
    simp at hi
    interval_cases i <;> simp [Function.update_apply]
  · intro i hi
    simp only [Set.mem_insert_iff]
    interval_cases i <;> simp

theorem h2q3g9Rec_run {σ : State} {r : Set ℤ} {fr₀ ra dsc rc w0 : ℕ} (hS : Std lim)
    (h2 : σ.loc 2 = fr₀) (h3 : σ.loc 3 = ra) (h4 : σ.loc 4 = dsc) (h16 : σ.loc 16 = rc)
    (h17 : σ.loc 17 = w0) (hsp : rc+4 ≤ lim.space)
    (hv : (w0 : ℤ) ≤ lim.word ∧ (ra : ℤ) ≤ lim.word ∧ (dsc : ℤ) ≤ lim.word ∧ (fr₀ : ℤ) ≤ lim.word) :
    IEnds lim P d h2q3g9Rec σ r 100 fun σ' r' =>
      σ'.loc 0 = rc ∧ (∀ y, (y < rc ∨ rc+4 ≤ y) → σ'.mem y = σ.mem y) ∧
      σ'.mem rc = (w0 : ℤ) ∧ σ'.mem (rc+1) = ra ∧ σ'.mem (rc+2) = dsc ∧ σ'.mem (rc+3) = fr₀ ∧
      r ⊆ r' ∧ (∀ i, i < 4 → ((rc+i : ℕ) : ℤ) ∈ r') := by
  have hw := hS.space_le
  have hc := hS.const_le
  obtain ⟨v1, v2, v3, v4⟩ := hv
  unfold h2q3g9Rec
  refine IEnds.ngkStoreV rc (w0 : ℤ) (by ngk_val [h16]) (by ngk_val [h17]) (by ngk_lin [h16]) (by ngk_lin [h17]) (by omega) (by ngk_lin [h16]) (by ngk_lin [h17]) (by ngk_lin []) ?_
  refine IEnds.ngkStoreV (rc+1) (ra : ℤ) (by ngk_val [h16]) (by ngk_val [h3]) (by ngk_lin [h16]) (by ngk_lin [h3]) (by omega) (by ngk_lin [h16]) (by ngk_lin [h3]) (by ngk_lin []) ?_
  refine IEnds.ngkStoreV (rc+2) (dsc : ℤ) (by ngk_val [h16]) (by ngk_val [h4]) (by ngk_lin [h16]) (by ngk_lin [h4]) (by omega) (by ngk_lin [h16]) (by ngk_lin [h4]) (by ngk_lin []) ?_
  refine IEnds.ngkStoreV (rc+3) (fr₀ : ℤ) (by ngk_val [h16]) (by ngk_val [h2]) (by ngk_lin [h16]) (by ngk_lin [h2]) (by omega) (by ngk_lin [h16]) (by ngk_lin [h2]) (by ngk_lin []) ?_
  refine IEnds.ngkSetLV (rc : ℤ) (by ngk_val [h16]) (by ngk_lin [h16]) (by ngk_lin []) (by ngk_lin []) ?_
  refine ⟨by simp [Function.update_apply], fun y hy => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Function.update_apply]
    split_ifs <;> first | omega | rfl
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · intro y hy; simp only [Set.mem_insert_iff]; tauto
  · intro i hi; simp only [Set.mem_insert_iff]; interval_cases i <;> simp

end
end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomD9D` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 geometry, p9 `driver`: the word arithmetic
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

/-- `h2q3gW` is at least `2^13 · 2^E · 2^|sizes| · (n+1)^2`. -/
theorem h2q3g9_W_ge (C : MixCert) (x : OracleInst) :
    2^13*(2^(8*(h2q3gDen C+2)^2)*2^C.g.sizes.length)*(x.n+1)^2 ≤ h2q3gW C x := by
  unfold h2q3gW polyBound
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  have h2 : 2^13*(2^(8*(h2q3gDen C+2)^2)*2^C.g.sizes.length) ≤
      2^(h2Q3ValK+8*(h2q3gDen C+2)^2+C.g.sizes.length) := by
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by unfold h2Q3ValK; omega)
  have h3 : (x.n+1)^2 ≤ (x.n+1)^h2Q3ValK := Nat.pow_le_pow_right (by omega) (by unfold h2Q3ValK; omega)
  exact Nat.mul_le_mul h2 h3

theorem h2q3g9_W_sum (C : MixCert) (x : OracleInst) (m F T L : ℕ) (hm : m ≤ 2*x.n)
    (hF : F ≤ 22*x.n) (hT : T ≤ 23*x.n+1) (hL : L+2 ≤ C.g.sizes.length+1) :
    h2q3gUW C m+8*(m+1)*(F+1)+8*(T+1)*(F+1)*(L+2) ≤ h2q3gW C x := by
  refine le_trans ?_ (h2q3g9_W_ge C x)
  set N := x.n+1 with hN
  set X := 2^(8*(h2q3gDen C+2)^2) with hX
  set Y := 2^C.g.sizes.length with hY
  have hN1 : 1 ≤ N := by omega
  have hX1 : 1 ≤ X := Nat.one_le_two_pow
  have hY1 : 1 ≤ Y := Nat.one_le_two_pow
  have hE : 8*(h2q3gDen C+2)^2 ≤ X := le_of_lt Nat.lt_two_pow_self
  have hl : C.g.sizes.length+1 ≤ Y := Nat.lt_two_pow_self
  have hXY : 1 ≤ X*Y := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hN2 : N ≤ N^2 := by nlinarith
  have t1 : h2q3gUW C m ≤ X*(2*N) := by
    unfold h2q3gUW
    exact Nat.mul_le_mul hE (by omega)
  have t2 : 8*(m+1)*(F+1) ≤ 8*(2*N)*(23*N) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 8 (by omega)) (by omega)
  have t3 : 8*(T+1)*(F+1)*(L+2) ≤ 8*(24*N)*(23*N)*Y :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 8 (by omega)) (by omega)) (by omega)
  have u1 : X*(2*N) ≤ X*Y*N^2*2 := by nlinarith [Nat.zero_le (X*Y*N^2), Nat.mul_le_mul hX1 hY1]
  have u2 : 8*(2*N)*(23*N) ≤ X*Y*N^2*368 := by nlinarith [Nat.mul_le_mul_right (N^2) hXY]
  have u3 : 8*(24*N)*(23*N)*Y ≤ X*Y*N^2*4416 := by
    have : 8*(24*N)*(23*N)*Y = N^2*Y*4416 := by ring
    rw [this]; nlinarith [Nat.zero_le (N^2*Y)]
  have : 2^13 = 8192 := by norm_num
  rw [this]
  nlinarith [Nat.zero_le (X*Y*N^2)]

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomD9E` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 geometry, p9 `driver`: the numeric facts of the plan on a record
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

theorem h2q3g9_N3 (n q : ℕ) (h : q ≤ 200000*(n+1)^3) : q ≤ 2^30*(n+1)^8 := by
  have h1 : (n+1)^3 ≤ (n+1)^8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  nlinarith

theorem h2q3g9_plan_FQ (C : MixCert) (F₀ n S : ℕ) : (h2q3gPlan C F₀ n S).F ≤ F₀+1 := by
  unfold h2q3gPlan
  dsimp only
  split_ifs
  · simp only [max_le_iff]; omega
  · simp

/-- Numeric facts of the plan on a banked record. -/
theorem h2q3g9_nums (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) {lim : Limits}
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
    {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} {o : H2Q3GObj x hp}
    (hrec : o.Rec Q ps lim hn source plan b hb mem live) :
    let pl := h2q3gPlan C Q.F x.n (h2QSites x hp)
    0 < h2QSites x hp ∧ 1 ≤ pl.F ∧ pl.F ≤ h2QSites x hp ∧ pl.F ≤ Q.F+1 ∧
    pl.T = (h2q3gFam pl.F (h2QSites x hp)).length ∧ pl.L+1 ≤ C.g.sizes.length ∧
    8*(pl.T+1)*(h2QSites x hp+1)*(pl.F+1) ≤ h2q3gW C x ∧
    h2q3gUW C (2*mid x hp)+8*(2*mid x hp+1)*(pl.F+1)+8*(pl.T+1)*(pl.F+1)*(pl.L+2) ≤ h2q3gW C x := by
  dsimp only
  obtain ⟨dsc, ctx, lo, F⟩ := h2q3gk4_facts hrec
  obtain ⟨hg, hs1, hp1⟩ := F.guard
  obtain ⟨hsp0, hmid1, hmidn, hS22, hS2⟩ := h2q3gk4_nb x hp hg hs1 hp1
  obtain ⟨hF1, hFS, hT, hL, -, -⟩ := h2q3gm_plan_facts C Q.F x.n (h2QSites x hp) (by omega)
  obtain ⟨-, hT2, -⟩ := h2q3gkc_plan C Q.F x.n (h2QSites x hp)
  set pl := h2q3gPlan C Q.F x.n (h2QSites x hp) with hpl
  refine ⟨by omega, hF1, hFS, h2q3g9_plan_FQ C _ _ _, hT, hL, ?_, ?_⟩
  · apply h2q3gk4_W_ge C x _ (h2q3g9_N3 x.n _ ?_)
    set N := x.n+1 with hN
    have a1 : pl.T+1 ≤ 24*N := by omega
    have a2 : h2QSites x hp+1 ≤ 23*N := by omega
    have a3 : pl.F+1 ≤ 23*N := by omega
    calc 8*(pl.T+1)*(h2QSites x hp+1)*(pl.F+1) ≤ 8*(24*N)*(23*N)*(23*N) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 8 a1) a2) a3
      _ ≤ 200000*N^3 := by nlinarith [Nat.zero_le (N^3)]
  · apply h2q3g9_W_sum C x _ _ _ _ (by omega) (by omega) (by omega) (by omega)

end
end Frontier
end APSPResearch
end

/-! ### merged from `FrontierH2_Q3_DictGeomD9F` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 geometry, p9 `driver`: the call stages (plan, rows, units)

Each stage is one `IEnds` of a single call statement with the post the driver needs.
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

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The rows stage. -/
theorem h2q3g9_rows_stage (cw : ℕ) (A : H2Q3GAddr) (hR : H2Q3GRowsSpec cw A P)
    {σ : State} {r : Set ℤ} {S F T pt w0 : ℕ} (hS : Std lim)
    (h6 : σ.loc 6 = S) (h9 : σ.loc 9 = F) (h10 : σ.loc 10 = T) (h13 : σ.loc 13 = pt)
    (h17 : σ.loc 17 = w0) (hd : d+11+F ≤ lim.depth) (hF : 1 ≤ F)
    (hT : T = (h2q3gFam F S).length) (hW : ((8*(T+1)*(S+1)*(F+1) : ℕ) : ℤ) ≤ lim.word)
    (hpt : pt+T*S ≤ w0) (hws : w0+h2q3gRowWs S F ≤ lim.space) :
    IEnds lim P d (.call A.rows [v 6, v 9, v 10, v 13, v 17] 19) σ r (cw*h2q3gRowsTime S F T+20)
      fun σ' r' => (∀ x, x ≠ 19 → σ'.loc x = σ.loc x) ∧
        SameOn (fun y => (y < pt ∨ pt+T*S ≤ y) ∧ (y < w0 ∨ w0+h2q3gRowWs S F ≤ y)) σ.mem σ'.mem ∧
        r ⊆ r' ∧ oracleLightDenseSpan r' pt (T*S) ∧
        ∀ τ < T, ∀ i < S, σ'.mem (pt+τ*S+i) = (h2q3gRow F S τ i : ℤ) := by
  have hw := hS.space_le
  have hc := hS.const_le
  have hcall := hR lim (d+1) S F T pt w0 σ.mem r hS (by omega) hF hT hW (by omega) hws
  refine IEnds.call (σ := σ) (T' := cw*h2q3gRowsTime S F T) (vals := [(S : ℤ),(F : ℤ),(T : ℤ),(pt : ℤ),(w0 : ℤ)])
    hcall ?_ ?_ ?_ (by omega) (by simp [Expr.cost]; omega) ?_
  · intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> simp [Expr.Safe]
  · simp [Expr.val, h6, h9, h10, h13, h17]
  · intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> exact reads_reg rfl
  · intro ret μ' r' ⟨s1, s2, s3, s4⟩
    refine ⟨fun x hx => by simp [Function.update_apply, hx], s1, s2, ?_, s4⟩
    simpa using s3

end
end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomD9G` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 geometry, p9 `driver`: the plan and units call stages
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

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The units stage. -/
theorem h2q3g9_units_stage (C : MixCert) (cu : ℕ) (A : H2Q3GAddr) (hU : H2Q3GUnitsSpec C cu A P)
    {σ : State} {r : Set ℤ} {m F L T ut : ℕ} (hS : Std lim)
    (h8 : σ.loc 8 = m) (h9 : σ.loc 9 = F) (h11 : σ.loc 11 = L) (h10 : σ.loc 10 = T)
    (h15 : σ.loc 15 = ut) (hd : d+9+F ≤ lim.depth) (hF : 1 ≤ F) (hL : L+1 ≤ C.g.sizes.length)
    (hW : ((h2q3gUW C m+8*(m+1)*(F+1)+8*(T+1)*(F+1)*(L+2) : ℕ) : ℤ) ≤ lim.word)
    (hsp : ut+T*F*(L+2) ≤ lim.space) :
    IEnds lim P d (.call A.units [v 8, v 9, v 11, v 10, v 15] 19) σ r (cu*h2q3gUnitsTime m F L T+20)
      fun σ' r' => (∀ x, x ≠ 19 → σ'.loc x = σ.loc x) ∧
        SameOn (fun y => y < ut ∨ ut+T*F*(L+2) ≤ y) σ.mem σ'.mem ∧ r ⊆ r' ∧
        oracleLightDenseSpan r' ut (T*F*(L+2)) ∧
        ∀ τ < T, ∀ f < F, ∀ k < L+2, σ'.mem (ut+(τ*F+f)*(L+2)+k) = (h2q3gUnitCell C m F f k : ℤ) := by
  have hw := hS.space_le
  have hc := hS.const_le
  have hcall := hU lim (d+1) m F L T ut σ.mem r hS (by omega) hF hL hW hsp
  refine IEnds.call (σ := σ) (T' := cu*h2q3gUnitsTime m F L T)
    (vals := [(m : ℤ),(F : ℤ),(L : ℤ),(T : ℤ),(ut : ℤ)])
    hcall ?_ ?_ ?_ (by omega) (by simp [Expr.cost]; omega) ?_
  · intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> simp [Expr.Safe]
  · simp [Expr.val, h8, h9, h11, h10, h15]
  · intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> exact reads_reg rfl
  · intro ret μ' r' ⟨s1, s2, s3, s4⟩
    refine ⟨fun x hx => by simp [Function.update_apply, hx], s1, s2, ?_, s4⟩
    simpa using s3

/-- The plan stage. -/
theorem h2q3g9_plan_stage (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) (cp : ℕ) (A : H2Q3GAddr)
    (hPl : H2Q3GPlanSpec C Q ps cp A P) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ}
    {o : H2Q3GObj x hp} (hrec : o.Rec Q ps lim hn source plan b hb mem live)
    {σ : State} (hS : Std lim) (hσ : σ.mem = mem) (h1 : σ.loc 1 = o.r₀) (h2 : σ.loc 2 = o.fr₀)
    (hd : d+h2q3gDepth Q.F ≤ lim.depth) (hsp : o.fr₀+79 ≤ lim.space)
    (hword : ((h2q3gW C x : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (.call A.plan [v 1, v 2 +' k 7, v 2 +' k 15] 19) σ live
      (cp*h2q3gPlanTime Q.F (h2QSites x hp) x.n+20)
      fun σ' r' => (∀ y, y ≠ 19 → σ'.loc y = σ.loc y) ∧
        SameOn (fun y => (y < o.fr₀+7 ∨ o.fr₀+7+8 ≤ y) ∧ (y < o.fr₀+15 ∨ o.fr₀+15+h2q3gPlanWs ≤ y))
          mem σ'.mem ∧ live ⊆ r' ∧ oracleLightDenseSpan r' ((o.fr₀+7 : ℕ) : ℤ) 8 ∧
        Seg σ'.mem (o.fr₀+7) [(h2QSites x hp : ℤ),(h2QReqs x hp : ℤ),((2*mid x hp : ℕ) : ℤ),(x.n : ℤ),
          ((h2q3gPlan C Q.F x.n (h2QSites x hp)).F : ℤ),((h2q3gPlan C Q.F x.n (h2QSites x hp)).T : ℤ),
          ((h2q3gPlan C Q.F x.n (h2QSites x hp)).L : ℤ),
          ((h2q3gPlan C Q.F x.n (h2QSites x hp)).nmax : ℤ)] := by
  have hw := hS.space_le
  have hc := hS.const_le
  have hr3 : o.r₀+3 ≤ o.fr₀ := hrec.2.2.2.1
  have hd33 : d+33 ≤ lim.depth := by unfold h2q3gDepth at hd; omega
  have hcall := hPl lim (d+1) hn source plan b hb mem live o (o.fr₀+7) (o.fr₀+15) hrec hS (by omega)
    (by omega) (by omega) (by unfold h2q3gPlanWs; omega) hword
  refine IEnds.call (σ := σ) (T' := cp*h2q3gPlanTime Q.F (h2QSites x hp) x.n)
    (vals := [(o.r₀ : ℤ),((o.fr₀+7 : ℕ) : ℤ),((o.fr₀+15 : ℕ) : ℤ)])
    (by rw [hσ]; exact hcall) ?_ ?_ ?_ (by omega) (by simp [Expr.cost]; omega) ?_
  · intro e he; simp at he; rcases he with rfl | rfl | rfl
    · simp [Expr.Safe]
    all_goals (simp [Expr.Safe, Expr.val, h2, abs_le]; omega)
  · simp [Expr.val, h1, h2]
  · intro e he; simp at he; rcases he with rfl | rfl | rfl
    · exact reads_reg rfl
    all_goals (exact reads_reg (by simp [oracleNativeRegisterExpr]))
  · intro ret μ' r' ⟨s1, s2, s3, s4⟩
    exact ⟨fun y hy => by simp [Function.update_apply, hy], s1, s2, s3, s4⟩

end
end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomD9H` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 geometry, p9 `driver`: small lemmas on `h2q3gRow` and `h2q3gPick`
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

theorem h2q3g9_row_lt (F S τ i : ℕ) (hF : 1 ≤ F) : h2q3gRow F S τ i < F := by
  unfold h2q3gRow
  rcases hg : (h2q3gFam F S)[τ]? with _ | g
  · simp; omega
  · simp only
    split_ifs with h
    · exact (g ⟨i, h⟩).isLt
    · exact hF

theorem h2q3g9_find_congr {α : Type} (p q : α → Bool) (l : List α) (h : ∀ a ∈ l, p a = q a) :
    l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.find?_cons, h a (by simp), ih (fun b hb => h b (by simp [hb]))]

theorem h2q3g9_bal_congr (S F : ℕ) (r1 r2 w1 w2 : ℕ → ℕ) (hr : ∀ i < S, r1 i = r2 i)
    (hw : ∀ i < S, w1 i = w2 i) : h2q3gBal S F r1 w1 = h2q3gBal S F r2 w2 := by
  have hp : (List.range S).filter (fun i => w1 i == 0) = (List.range S).filter (fun i => w2 i == 0) :=
    List.filter_congr fun i hi => by rw [hw i (List.mem_range.mp hi)]
  unfold h2q3gBal
  simp only [hp]
  refine congrArg (fun p => (List.range F).all p) (funext fun f => ?_)
  have : (List.range S).filter (fun i => w1 i == 0 && r1 i == f) =
      (List.range S).filter (fun i => w2 i == 0 && r2 i == f) :=
    List.filter_congr fun i hi => by
      rw [hw i (List.mem_range.mp hi), hr i (List.mem_range.mp hi)]
  rw [this]

theorem h2q3g9_pick_congr (S F T : ℕ) (r1 r2 : ℕ → ℕ → ℕ) (w1 w2 : ℕ → ℕ)
    (hr : ∀ τ < T, ∀ i < S, r1 τ i = r2 τ i) (hw : ∀ i < S, w1 i = w2 i) :
    h2q3gPick S F T r1 w1 = h2q3gPick S F T r2 w2 := by
  unfold h2q3gPick
  rw [h2q3g9_find_congr _ (fun τ => h2q3gBal S F (r2 τ) w2) (List.range T)
    (fun τ hτ => h2q3g9_bal_congr S F _ _ _ _ (hr τ (List.mem_range.mp hτ)) hw)]

theorem h2q3g9_dense_sub {r : Set ℤ} {a len : ℕ} (h : oracleLightDenseSpan r a (len : ℤ)) {o l : ℕ}
    (hl : o+l ≤ len) : oracleLightDenseSpan r ((a+o : ℕ) : ℤ) (l : ℤ) := by
  intro i hi0 hi
  have := h (o+i) (by omega) (by omega)
  have e : (a : ℤ)+((o : ℤ)+i) = ((a+o : ℕ) : ℤ)+i := by push_cast; ring
  rwa [e] at this

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomD9I` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 geometry, p9 `driver`: the pick loop over the requests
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

theorem h2q3g9_dense_snoc {r r' : Set ℤ} {a j : ℕ} (h : oracleLightDenseSpan r a (j : ℤ))
    (hr : r ⊆ r') (hn : ((a+j : ℕ) : ℤ) ∈ r') : oracleLightDenseSpan r' a ((j+1 : ℕ) : ℤ) := by
  intro i hi0 hi
  by_cases hij : i < (j : ℤ)
  · exact hr (h i hi0 hij)
  · have : i = j := by push_cast at hi; omega
    subst this
    simpa using hn

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
theorem h2q3g9_pick_loop (ck : ℕ) (A : H2Q3GAddr) (hK : H2Q3GPickSpec ck A P)
    {σ : State} {r : Set ℤ} {S R F T qw pt pk w0 : ℕ} (wd : ℕ → ℕ → ℕ) (hS : Std lim)
    (h5 : σ.loc 5 = qw) (h6 : σ.loc 6 = S) (h7 : σ.loc 7 = R) (h9 : σ.loc 9 = F)
    (h10 : σ.loc 10 = T) (h13 : σ.loc 13 = pt) (h14 : σ.loc 14 = pk) (h17 : σ.loc 17 = w0)
    (hd : d+10+F ≤ lim.depth) (hF : 1 ≤ F)
    (hW : ((8*(T+1)*(S+1)*(F+1) : ℕ) : ℤ) ≤ lim.word)
    (hrows : ∀ τ < T, ∀ i < S, σ.mem (pt+τ*S+i) = (h2q3gRow F S τ i : ℤ))
    (hdr : oracleLightDenseSpan r pt ((T*S : ℕ) : ℤ)) (hdq : oracleLightDenseSpan r qw ((R*S : ℕ) : ℤ))
    (hqw : ∀ z < R, ∀ j < S, σ.mem (qw+z*S+j) = (wd z j : ℤ))
    (hl1 : qw+R*S ≤ pt) (hl2 : pt+T*S ≤ pk) (hl3 : pk+R ≤ w0)
    (hws : w0+h2q3gPickWs F ≤ lim.space) :
    IEnds lim P d (h2q3g9Loop A.pick) σ r (R*(ck*h2q3gPickTime S F T+80)+20)
      fun σ' r' => (∀ x, x ≠ 18 → x ≠ 20 → σ'.loc x = σ.loc x) ∧
        SameOn (fun y => (y < pk ∨ pk+R ≤ y) ∧ (y < w0 ∨ w0+h2q3gPickWs F ≤ y)) σ.mem σ'.mem ∧
        r ⊆ r' ∧ oracleLightDenseSpan r' pk (R : ℤ) ∧
        ∀ z < R, σ'.mem (pk+z) = (h2q3gPick S F T (fun τ i => h2q3gRow F S τ i) (wd z) : ℤ) := by
  have hw := hS.space_le
  have hc := hS.const_le
  have hRw : (R : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : R ≤ lim.space)) hw
  unfold h2q3g9Loop
  refine IEnds.for (i := 18) (hi := v 7)
    (fun j σ1 r1 => (∀ x, x ≠ 18 → x ≠ 20 → σ1.loc x = σ.loc x) ∧
      SameOn (fun y => (y < pk ∨ pk+R ≤ y) ∧ (y < w0 ∨ w0+h2q3gPickWs F ≤ y)) σ.mem σ1.mem ∧
      r ⊆ r1 ∧ oracleLightDenseSpan r1 pk (j : ℤ) ∧
      ∀ z < j, σ1.mem (pk+z) = (h2q3gPick S F T (fun τ i => h2q3gRow F S τ i) (wd z) : ℤ))
    R (ck*h2q3gPickTime S F T+60) ?_ ?_ ?_ ?_ hRw ?_
  · refine ⟨fun x h1 h2 => by simp [Function.update_apply, h1], fun y _ => rfl, subset_rfl, ?_,
      fun z hz => by omega⟩
    intro i hi0 hi; simp at hi; omega
  · rintro j σ1 r1 hj hc18 ⟨hreg, hsame, hlive, hden, hvals⟩
    have a5 : σ1.loc 5 = qw := by rw [hreg 5 (by omega) (by omega)]; exact h5
    have a6 : σ1.loc 6 = S := by rw [hreg 6 (by omega) (by omega)]; exact h6
    have a9 : σ1.loc 9 = F := by rw [hreg 9 (by omega) (by omega)]; exact h9
    have a10 : σ1.loc 10 = T := by rw [hreg 10 (by omega) (by omega)]; exact h10
    have a13 : σ1.loc 13 = pt := by rw [hreg 13 (by omega) (by omega)]; exact h13
    have a14 : σ1.loc 14 = pk := by rw [hreg 14 (by omega) (by omega)]; exact h14
    have a17 : σ1.loc 17 = w0 := by rw [hreg 17 (by omega) (by omega)]; exact h17
    have hjS : j*S ≤ R*S := Nat.mul_le_mul_right _ hj.le
    have hjS1 : (j+1)*S ≤ R*S := Nat.mul_le_mul_right _ hj
    have hjS2 : (j+1)*S = j*S+S := Nat.succ_mul _ _
    have hm : ∀ y, y < pk → σ1.mem y = σ.mem y := fun y hy => hsame y ⟨Or.inl hy, Or.inl (by omega)⟩
    have hrows1 : ∀ τ < T, ∀ i < S, 0 ≤ σ1.mem (pt+τ*S+i) ∧ σ1.mem (pt+τ*S+i) < F := by
      intro τ hτ i hi
      have := h2q3_idx_lt hτ hi
      rw [hm _ (by omega), hrows τ hτ i hi]
      exact ⟨Int.natCast_nonneg _, by exact_mod_cast h2q3g9_row_lt F S τ i hF⟩
    have hdp : oracleLightDenseSpan r1 pt ((T*S : ℕ) : ℤ) := h2q3_dense_mono hlive hdr
    have hdw : oracleLightDenseSpan r1 ((qw+j*S : ℕ) : ℤ) (S : ℤ) :=
      h2q3_dense_mono hlive (h2q3g9_dense_sub hdq (o := j*S) (l := S) (by omega))
    have hcall := hK lim (d+1) S F T pt (qw+j*S) w0 σ1.mem r1 hS (by omega) hF hW hrows1
      (by simpa using hdp) hdw (Or.inl (by omega)) (Or.inl (by omega)) (by omega) (by omega) hws
    have hjw : ((j*S : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : j*S ≤ lim.space)) hw
    have hqj : ((qw+j*S : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : qw+j*S ≤ lim.space)) hw
    have hvS : (S : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : S ≤ lim.space)) hw
    refine IEnds.ngkCall (ck*h2q3gPickTime S F T+20) 40
      (vals := [(S : ℤ),(F : ℤ),(T : ℤ),(pt : ℤ),((qw+j*S : ℕ) : ℤ),(w0 : ℤ)])
      hcall ?_ ?_ ?_ (by omega) (by simp [Expr.cost]; omega) ?_
    · have h1 : (qw : ℤ)+(j : ℤ)*S ≤ lim.word := by exact_mod_cast hqj
      have h2 : (j : ℤ)*S ≤ lim.word := by exact_mod_cast hjw
      have h3 : (0 : ℤ) ≤ (j : ℤ)*S := by positivity
      have h4 : (0 : ℤ) ≤ qw := by positivity
      intro e he; simp at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | (simp [Expr.Safe]; done)
        | (simp only [Expr.Safe, Expr.val, Op.eval, a5, a6, hc18, abs_mul, abs_le]
           rw [abs_of_nonneg (Int.natCast_nonneg j), abs_of_nonneg (Int.natCast_nonneg S)]
           refine ⟨trivial, ⟨trivial, trivial, h2⟩, by linarith, h1⟩)
    · simp [Expr.val, Op.eval, a5, a6, a9, a10, a13, a17, hc18]
    · intro e he; simp at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | exact reads_reg rfl
        | exact reads_reg (by simp [oracleNativeRegisterExpr])
    · rintro ret μ' r' ⟨s1, s2, s3⟩
      have e18 : (⟨Function.update σ1.loc 20 ret, μ'⟩ : State).loc 18 = j := by simp [Function.update_apply, hc18]
      have e14 : (⟨Function.update σ1.loc 20 ret, μ'⟩ : State).loc 14 = pk := by simp [Function.update_apply, a14]
      have hret : ret = (h2q3gPick S F T (fun τ i => h2q3gRow F S τ i) (wd j) : ℤ) := by
        rw [s3]
        congr 1
        refine h2q3g9_pick_congr S F T _ _ _ _ (fun τ hτ i hi => ?_) (fun i hi => ?_)
        · have := h2q3_idx_lt hτ hi
          rw [hm _ (by omega), hrows τ hτ i hi, Int.toNat_natCast]
        · have : qw+j*S+i < qw+R*S := by omega
          rw [hm _ (by omega), hqw j hj i hi, Int.toNat_natCast]
      have hpj : pk+j < pk+R := by omega
      refine IEnds.ngkStoreLV (pk+j) ret (by simp [Expr.val, Op.eval, Function.update_apply, hc18, a14]) (by simp [Expr.val]) ?_ ?_ (by omega) ?_ ?_ (by simp [Expr.cost]) ?_
      · simp [Expr.Safe, Expr.val, Op.eval, e14, e18, abs_le]
        constructor <;> (try push_cast) <;> omega
      · simp [Expr.Safe]
      · simp [OracleNativeExpressionReads, oracleNativeRegisterExpr]
      · exact reads_reg (by simp [oracleNativeRegisterExpr])
      · refine ⟨by simp [Function.update_apply, hc18], fun x h1 h2 => ?_, fun y hy => ?_, ?_, ?_, fun z hz => ?_⟩
        · simp [Function.update_apply, h1, h2]; exact hreg x h1 h2
        · show Function.update μ' (pk+j) ret y = σ.mem y
          rw [Function.update_of_ne (by rcases hy.1 with h | h <;> omega), s1 y hy.2]
          exact hsame y hy
        · exact hlive.trans (s2.trans (Set.subset_insert _ _))
        · exact h2q3g9_dense_snoc hden (s2.trans (Set.subset_insert _ _)) (Set.mem_insert _ _)
        · show Function.update μ' (pk+j) ret (pk+z) = _
          by_cases hzj : z = j
          · subst hzj; rw [Function.update_self]; exact hret
          · rw [Function.update_of_ne (by omega), s1 _ (Or.inl (by omega))]
            exact hvals z (by omega)
  · intro σ1 r1 hc ⟨hreg, hsame, hlive, hden, hvals⟩
    exact ⟨hreg, hsame, hlive, hden, hvals⟩
  · rintro j σ1 r1 hj hc18 ⟨hreg, hsame, hlive, hden, hvals⟩
    refine ⟨by simp [Expr.Safe], ?_, reads_reg rfl⟩
    simp [Expr.val, hreg 7 (by omega) (by omega), h7]
  · simp only [Expr.cost]
    have : R*(1+(ck*h2q3gPickTime S F T+60)+7) ≤ R*(ck*h2q3gPickTime S F T+80) :=
      Nat.mul_le_mul_left _ (by omega)
    omega

end
end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomD9J` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 geometry, p9 `driver`: the tail of the body (layout, header, rows, picks, units, record)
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

/-- The postcondition of the tail (the tables are at `pt = fr₀+15`, `pk`, `ut`; record at `rc`). -/
def h2q3g9TailPost (C : MixCert) (S R m F T L nm ra dsc fr₀ : ℕ) (wd : ℕ → ℕ → ℕ)
    (σ σ' : State) (r r' : Set ℤ) : Prop :=
  σ'.loc 0 = ((fr₀+15+T*S+R+T*F*(L+2) : ℕ) : ℤ) ∧
  (∀ y, y < fr₀ → σ'.mem y = σ.mem y) ∧ r ⊆ r' ∧
  Seg σ'.mem fr₀ [(F : ℤ),(T : ℤ),(L : ℤ),(nm : ℤ),((fr₀+15 : ℕ) : ℤ),((fr₀+15+T*S : ℕ) : ℤ),
    ((fr₀+15+T*S+R : ℕ) : ℤ)] ∧ oracleLightDenseSpan r' fr₀ 7 ∧
  (∀ τ < T, ∀ i < S, σ'.mem (fr₀+15+τ*S+i) = (h2q3gRow F S τ i : ℤ)) ∧
  oracleLightDenseSpan r' ((fr₀+15 : ℕ) : ℤ) ((T*S : ℕ) : ℤ) ∧
  (∀ z < R, σ'.mem (fr₀+15+T*S+z) =
    (h2q3gPick S F T (fun τ i => h2q3gRow F S τ i) (wd z) : ℤ)) ∧
  oracleLightDenseSpan r' ((fr₀+15+T*S : ℕ) : ℤ) (R : ℤ) ∧
  (∀ τ < T, ∀ f < F, ∀ k < L+2,
    σ'.mem (fr₀+15+T*S+R+(τ*F+f)*(L+2)+k) = (h2q3gUnitCell C m F f k : ℤ)) ∧
  oracleLightDenseSpan r' ((fr₀+15+T*S+R : ℕ) : ℤ) ((T*F*(L+2) : ℕ) : ℤ) ∧
  σ'.mem (fr₀+15+T*S+R+T*F*(L+2)) = ((fr₀+15+T*S+R+T*F*(L+2)+4 : ℕ) : ℤ) ∧
  σ'.mem (fr₀+15+T*S+R+T*F*(L+2)+1) = ra ∧ σ'.mem (fr₀+15+T*S+R+T*F*(L+2)+2) = dsc ∧
  σ'.mem (fr₀+15+T*S+R+T*F*(L+2)+3) = fr₀ ∧
  (∀ i, i < 4 → ((fr₀+15+T*S+R+T*F*(L+2)+i : ℕ) : ℤ) ∈ r')

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomD9K` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 geometry, p9 `driver`: the tail chain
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

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3g9_dense_of_mem {r : Set ℤ} {a n : ℕ} (h : ∀ i : ℕ, i < n → ((a+i : ℕ) : ℤ) ∈ r) :
    oracleLightDenseSpan r (a : ℤ) (n : ℤ) := by
  intro i hi0 hi
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hi0
  have := h k (by exact_mod_cast hi)
  simpa using this

private theorem d9k_le8 (a b c : ℕ) : a ≤ 8*(a+1)*(b+1)*(c+1) := by
  nlinarith [Nat.zero_le (a*b), Nat.zero_le (a*c), Nat.zero_le (b*c), Nat.zero_le (a*b*c)]

private theorem d9k_pos8 (a b : ℕ) : 1 ≤ 8*(a+1)*(b+1) := by
  nlinarith [Nat.zero_le (a*b), Nat.zero_le a, Nat.zero_le b]

set_option maxHeartbeats 16000000 in
theorem h2q3g9_tail (C : MixCert) (cw ck cu : ℕ) (A : H2Q3GAddr) (hRows : H2Q3GRowsSpec cw A P)
    (hK : H2Q3GPickSpec ck A P) (hU : H2Q3GUnitsSpec C cu A P) (wd : ℕ → ℕ → ℕ)
    {σ : State} {r : Set ℤ} {fr₀ ra dsc qw S R m n F T L nm : ℕ} (hS : Std lim)
    (h2 : σ.loc 2 = fr₀) (h3 : σ.loc 3 = ra) (h4 : σ.loc 4 = dsc) (h5 : σ.loc 5 = qw)
    (hseg : Seg σ.mem (fr₀+7) [(S : ℤ),(R : ℤ),(m : ℤ),(n : ℤ),(F : ℤ),(T : ℤ),(L : ℤ),(nm : ℤ)])
    (hden : oracleLightDenseSpan r ((fr₀+7 : ℕ) : ℤ) 8)
    (hF : 1 ≤ F) (hT : T = (h2q3gFam F S).length) (hLs : L+1 ≤ C.g.sizes.length)
    (hnm : nm ≤ S)
    (hW1 : ((8*(T+1)*(S+1)*(F+1) : ℕ) : ℤ) ≤ lim.word)
    (hW2 : ((h2q3gUW C m+8*(m+1)*(F+1)+8*(T+1)*(F+1)*(L+2) : ℕ) : ℤ) ≤ lim.word)
    (hroom : fr₀+15+T*S+R+T*F*(L+2)+4+
      (h2q3gRowWs S F+h2q3gPickWs F+h2q3gPlanWs+64) ≤ lim.space)
    (hra : (ra : ℤ) ≤ lim.word) (hdsc : (dsc : ℤ) ≤ lim.word) (hd : d+11+F ≤ lim.depth)
    (hdq : oracleLightDenseSpan r qw ((R*S : ℕ) : ℤ)) (hql : qw+R*S ≤ fr₀)
    (hqw : ∀ z < R, ∀ j < S, σ.mem (qw+z*S+j) = (wd z j : ℤ)) :
    IEnds lim P d (h2q3g9Tail A) σ r
      (200+(100+(200+((cw*h2q3gRowsTime S F T+20)+((R*(ck*h2q3gPickTime S F T+80)+20)+
        ((cu*h2q3gUnitsTime m F L T+20)+100))))))
      (fun σ' r' => h2q3g9TailPost C S R m F T L nm ra dsc fr₀ wd σ σ' r r') := by
  have hw := hS.space_le
  have hc := hS.const_le
  have hRW : h2q3gRowWs S F = 4*(S+1)*(F+1)+64 := rfl
  have hPW : h2q3gPickWs F = 4*(F+1)+64 := rfl
  have hPlW : h2q3gPlanWs = 64 := rfl
  have hTS0 : 0 ≤ T*S := Nat.zero_le _
  have hTFL : T*F ≤ T*F*(L+2) := Nat.le_mul_of_pos_right _ (by omega_lite)
  have hLw : (L : ℤ)+2 ≤ lim.word := by
    have : L+2 ≤ 8*(T+1)*(F+1)*(L+2) := by
      have h1 : 1 ≤ 8*(T+1)*(F+1) := d9k_pos8 T F
      calc L+2 = 1*(L+2) := (one_mul _).symm
        _ ≤ (8*(T+1)*(F+1))*(L+2) := Nat.mul_le_mul_right _ h1
    have := le_trans (by exact_mod_cast this : ((L+2 : ℕ) : ℤ) ≤ ((8*(T+1)*(F+1)*(L+2) : ℕ) : ℤ))
      (le_trans (by omega_lite) hW2)
    push_cast at this ⊢; linarith
  unfold h2q3g9Tail
  -- Rd2
  refine IEnds.ngkSeq 200 _ (h2q3g9Rd2_run hS h2 hseg hden (by omega_lite)) ?_
  rintro σ1 r1 ⟨f1, fm1, rfl, g6, g7, g8, g9, g10, g11, g12⟩
  have e2 : σ1.loc 2 = fr₀ := by rw [f1 2 (by omega_lite)]; exact h2
  have e3 : σ1.loc 3 = ra := by rw [f1 3 (by omega_lite)]; exact h3
  have e4 : σ1.loc 4 = dsc := by rw [f1 4 (by omega_lite)]; exact h4
  have e5 : σ1.loc 5 = qw := by rw [f1 5 (by omega_lite)]; exact h5
  -- Lay
  refine IEnds.ngkSeq 100 _ (h2q3g9Lay_run hS e2 g6 g7 g9 g10 g11 (by omega_lite) hLw) ?_
  rintro σ2 r2 ⟨f2, fm2, rfl, l13, l14, l15, l16, l17⟩
  have k2 : σ2.loc 2 = fr₀ := by rw [f2 2 (by omega_lite)]; exact e2
  have k3 : σ2.loc 3 = ra := by rw [f2 3 (by omega_lite)]; exact e3
  have k4 : σ2.loc 4 = dsc := by rw [f2 4 (by omega_lite)]; exact e4
  have k5 : σ2.loc 5 = qw := by rw [f2 5 (by omega_lite)]; exact e5
  have k6 : σ2.loc 6 = S := by rw [f2 6 (by omega_lite)]; exact g6
  have k7 : σ2.loc 7 = R := by rw [f2 7 (by omega_lite)]; exact g7
  have k8 : σ2.loc 8 = m := by rw [f2 8 (by omega_lite)]; exact g8
  have k9 : σ2.loc 9 = F := by rw [f2 9 (by omega_lite)]; exact g9
  have k10 : σ2.loc 10 = T := by rw [f2 10 (by omega_lite)]; exact g10
  have k11 : σ2.loc 11 = L := by rw [f2 11 (by omega_lite)]; exact g11
  have k12 : σ2.loc 12 = nm := by rw [f2 12 (by omega_lite)]; exact g12
  rw [fm1] at fm2
  -- Hdr
  have hLw' : (L : ℤ) ≤ lim.word := by linarith
  have hP : ∀ q, q ≤ 8*(T+1)*(S+1)*(F+1) → (q : ℤ) ≤ lim.word :=
    fun q hq => le_trans (by exact_mod_cast hq) hW1
  have hTq : T ≤ 8*(T+1)*(S+1)*(F+1) := d9k_le8 T S F
  have hFq : F ≤ 8*(T+1)*(S+1)*(F+1) := (d9k_le8 F T S).trans (le_of_eq (by ring))
  have hSq : S ≤ 8*(T+1)*(S+1)*(F+1) := (d9k_le8 S T F).trans (le_of_eq (by ring))
  have hsw : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq => le_trans (by exact_mod_cast hq) hw
  refine IEnds.ngkSeq 200 _ (h2q3g9Hdr_run (σ := σ2) hS k2 k9 k10 k11 k12 l13 l14 l15 (by omega_lite) hLw'
    ⟨hP _ hFq, hP _ hTq, hP _ (by omega_lite), hsw _ (by first | omega_lite | omega), hsw _ (by first | omega_lite | omega), hsw _ (by first | omega_lite | omega)⟩) ?_
  rintro σ3 r3 ⟨fl3, fm3, hr3, hsg3, hmem3⟩
  have n6 : σ3.loc 6 = S := by rw [fl3]; exact k6
  have n9 : σ3.loc 9 = F := by rw [fl3]; exact k9
  have n10 : σ3.loc 10 = T := by rw [fl3]; exact k10
  have n13 : σ3.loc 13 = ((fr₀+15 : ℕ) : ℤ) := by rw [fl3]; exact l13
  have n17 : σ3.loc 17 = ((fr₀+15+T*S+R+T*F*(L+2)+4 : ℕ) : ℤ) := by rw [fl3]; exact l17
  have mem3 : ∀ y, y < fr₀ → σ3.mem y = σ.mem y := fun y hy => by rw [fm3 y (Or.inl hy), fm2]
  -- rows
  have hd' : d+11+F ≤ lim.depth := hd
  refine IEnds.ngkSeq (cw*h2q3gRowsTime S F T+20) _
    (h2q3g9_rows_stage cw A hRows hS n6 n9 n10 n13 n17 hd' hF hT hW1 (by omega_lite) (by first | omega_lite | omega)) ?_
  rintro σ4 r4 ⟨fl4, sm4, hr4, hd4, hrow4⟩
  have k14 : σ3.loc 14 = ((fr₀+15+T*S : ℕ) : ℤ) := by rw [fl3]; exact l14
  have k15 : σ3.loc 15 = ((fr₀+15+T*S+R : ℕ) : ℤ) := by rw [fl3]; exact l15
  have n5 : σ3.loc 5 = qw := by rw [fl3]; exact k5
  have n7 : σ3.loc 7 = R := by rw [fl3]; exact k7
  have n8 : σ3.loc 8 = m := by rw [fl3]; exact k8
  have n11 : σ3.loc 11 = L := by rw [fl3]; exact k11
  have n16 : σ3.loc 16 = ((fr₀+15+T*S+R+T*F*(L+2) : ℕ) : ℤ) := by rw [fl3]; exact l16
  have n2 : σ3.loc 2 = fr₀ := by rw [fl3]; exact k2
  have n3 : σ3.loc 3 = ra := by rw [fl3]; exact k3
  have n4 : σ3.loc 4 = dsc := by rw [fl3]; exact k4
  have p6 : σ4.loc 6 = S := by rw [fl4 6 (by omega_lite)]; exact n6
  have p5 : σ4.loc 5 = qw := by rw [fl4 5 (by omega_lite)]; exact n5
  have p7 : σ4.loc 7 = R := by rw [fl4 7 (by omega_lite)]; exact n7
  have p9 : σ4.loc 9 = F := by rw [fl4 9 (by omega_lite)]; exact n9
  have p10 : σ4.loc 10 = T := by rw [fl4 10 (by omega_lite)]; exact n10
  have p13 : σ4.loc 13 = ((fr₀+15 : ℕ) : ℤ) := by rw [fl4 13 (by omega_lite)]; exact n13
  have p14 : σ4.loc 14 = ((fr₀+15+T*S : ℕ) : ℤ) := by rw [fl4 14 (by omega_lite)]; exact k14
  have p17 : σ4.loc 17 = ((fr₀+15+T*S+R+T*F*(L+2)+4 : ℕ) : ℤ) := by rw [fl4 17 (by omega_lite)]; exact n17
  have c43 : ∀ y, y < fr₀+15 → σ4.mem y = σ3.mem y := fun y hy => sm4 y ⟨Or.inl hy, Or.inl (by omega_lite)⟩
  have hr34 : r3 ⊆ r4 := by
    intro z hz; exact hr4 hz
  refine IEnds.ngkSeq (R*(ck*h2q3gPickTime S F T+80)+20) _
    (h2q3g9_pick_loop ck A hK wd hS p5 p6 p7 p9 p10 p13 p14 p17 (by omega_lite) hF hW1
      (fun τ hτ i hi => hrow4 τ hτ i hi) (by simpa using hd4)
      (h2q3_dense_mono (hr3.trans hr34) hdq)
      (fun z hz j hj => by
        have : qw+z*S+j < qw+R*S := by
          rw [Nat.add_assoc]
          exact Nat.add_lt_add_left (h2q3_idx_lt hz hj) _
        rw [c43 _ (by omega_lite), mem3 _ (by first | omega_lite | omega)]; exact hqw z hz j hj)
      (by omega_lite) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega)) ?_
  rintro σ5 r5 ⟨fl5, sm5, hr5, hd5, hv5⟩
  have q8 : σ5.loc 8 = m := by rw [fl5 8 (by omega_lite) (by first | omega_lite | omega), fl4 8 (by first | omega_lite | omega)]; exact n8
  have q9 : σ5.loc 9 = F := by rw [fl5 9 (by omega_lite) (by first | omega_lite | omega), fl4 9 (by first | omega_lite | omega)]; exact n9
  have q10 : σ5.loc 10 = T := by rw [fl5 10 (by omega_lite) (by first | omega_lite | omega), fl4 10 (by first | omega_lite | omega)]; exact n10
  have q11 : σ5.loc 11 = L := by rw [fl5 11 (by omega_lite) (by first | omega_lite | omega), fl4 11 (by first | omega_lite | omega)]; exact n11
  have q15 : σ5.loc 15 = ((fr₀+15+T*S+R : ℕ) : ℤ) := by
    rw [fl5 15 (by omega_lite) (by first | omega_lite | omega), fl4 15 (by first | omega_lite | omega)]; exact k15
  refine IEnds.ngkSeq (cu*h2q3gUnitsTime m F L T+20) _
    (h2q3g9_units_stage C cu A hU hS q8 q9 q11 q10 q15 (by omega_lite) hF hLs hW2 (by first | omega_lite | omega)) ?_
  rintro σ6 r6 ⟨fl6, sm6, hr6, hd6, hu6⟩
  have s2' : σ6.loc 2 = fr₀ := by rw [fl6 2 (by omega_lite), fl5 2 (by first | omega_lite | omega) (by first | omega_lite | omega), fl4 2 (by first | omega_lite | omega)]; exact n2
  have s3' : σ6.loc 3 = ra := by rw [fl6 3 (by omega_lite), fl5 3 (by first | omega_lite | omega) (by first | omega_lite | omega), fl4 3 (by first | omega_lite | omega)]; exact n3
  have s4' : σ6.loc 4 = dsc := by rw [fl6 4 (by omega_lite), fl5 4 (by first | omega_lite | omega) (by first | omega_lite | omega), fl4 4 (by first | omega_lite | omega)]; exact n4
  have s16 : σ6.loc 16 = ((fr₀+15+T*S+R+T*F*(L+2) : ℕ) : ℤ) := by
    rw [fl6 16 (by omega_lite), fl5 16 (by first | omega_lite | omega) (by first | omega_lite | omega), fl4 16 (by first | omega_lite | omega)]; exact n16
  have s17 : σ6.loc 17 = ((fr₀+15+T*S+R+T*F*(L+2)+4 : ℕ) : ℤ) := by
    rw [fl6 17 (by omega_lite), fl5 17 (by first | omega_lite | omega) (by first | omega_lite | omega), fl4 17 (by first | omega_lite | omega)]; exact n17
  refine IEnds.mono (h2q3g9Rec_run (σ := σ6) hS s2' s3' s4' s16 s17 (by omega_lite)
    ⟨hsw _ (by omega_lite), hra, hdsc, hsw _ (by first | omega_lite | omega)⟩) le_rfl ?_
  rintro σ7 r7 ⟨l0, hb7, m0, m1, m2, m3, hs7, hmem7⟩
  have c76 : ∀ y, y < fr₀+15+T*S+R+T*F*(L+2) → σ7.mem y = σ6.mem y := fun y hy => hb7 y (Or.inl hy)
  have c65 : ∀ y, y < fr₀+15+T*S+R → σ6.mem y = σ5.mem y := fun y hy => sm6 y (Or.inl hy)
  have c54 : ∀ y, y < fr₀+15+T*S → σ5.mem y = σ4.mem y := fun y hy => sm5 y ⟨Or.inl hy, Or.inl (by omega_lite)⟩
  have hsub := hr3.trans (hr34.trans (hr5.trans (hr6.trans hs7)))
  have hs34 : r3 ⊆ r7 := hr34.trans (hr5.trans (hr6.trans hs7))
  have hs47 : r4 ⊆ r7 := hr5.trans (hr6.trans hs7)
  have hs57 : r5 ⊆ r7 := hr6.trans hs7
  have hs67 : r6 ⊆ r7 := hs7
  have lowc : ∀ y, y < fr₀+15 → σ7.mem y = σ3.mem y := fun y hy => by
    rw [c76 y (by omega_lite), c65 y (by first | omega_lite | omega), c54 y (by first | omega_lite | omega), c43 y hy]
  refine ⟨l0, fun y hy => ?_, hsub, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, m0, m1, m2, m3, hmem7⟩
  · rw [lowc y (by omega_lite), mem3 y hy]
  · intro i hi
    have hl : i < 7 := by simpa using hi
    rw [lowc (fr₀+i) (by omega_lite)]
    exact hsg3 i hi
  · exact h2q3g9_dense_of_mem (fun i hi => hs34 (hmem3 i hi))
  · intro τ hτ i hi
    have := h2q3_idx_lt hτ hi
    rw [c76 _ (by omega_lite), c65 _ (by first | omega_lite | omega), c54 _ (by first | omega_lite | omega)]
    exact hrow4 τ hτ i hi
  · have := h2q3_dense_mono hs47 (by simpa using hd4 : oracleLightDenseSpan r4 ((fr₀+15 : ℕ) : ℤ) ((T*S : ℕ) : ℤ))
    exact this
  · intro z hz
    rw [c76 _ (by omega_lite), c65 _ (by first | omega_lite | omega)]
    exact hv5 z hz
  · exact h2q3_dense_mono hs57 hd5
  · intro τ hτ f hf k hk
    have h1 := h2q3_idx_lt hτ hf
    have h2 := h2q3_idx_lt h1 hk
    rw [c76 _ (by omega_lite)]
    exact hu6 τ hτ f hf k hk
  · exact h2q3_dense_mono hs67 (by simpa using hd6)

end
end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomKFcap` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- `fcap(n)`: frame `[n]`. -/
def h2q3gk1Body : Stmt :=
  .ite (v 0 <' k 2) (.set 0 (k 0))
    (h2q3gkLog 1 2 0 ;; h2q3gkLog 3 4 2 ;; .set 0 (v 4))

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3gk1_iends (μ : ℕ → ℤ) (live : Set ℤ) (n : ℕ) (hS : Std lim)
    (hw : ((2*n+2 : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d h2q3gk1Body ⟨frame [(n : ℤ)], μ⟩ live (130*(Nat.log 2 n+1))
      fun σ' r' => σ'.loc 0 = (h2q3gFcap n : ℤ) ∧ σ'.mem = μ ∧ r' = live := by
  have h100 := hS.const_le
  have hn0 : (n : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : n ≤ 2*n+2)) hw
  have l0 : (⟨frame [(n : ℤ)], μ⟩ : State).loc 0 = n := by simp [frame]
  have hcc : Cond.cost (v 0 <' k 2) = 3 := by simp [Cond.cost, Expr.cost]
  unfold h2q3gk1Body
  by_cases h2 : n < 2
  · refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, l0]; omega) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
      (by simp [Cond.cost, Expr.cost]; omega)
    · intro _
      refine IEnds.set (by simp [Expr.Safe]; omega) (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
      have : Nat.log 2 n = 0 := Nat.log_eq_zero_iff.mpr (Or.inl h2)
      simp [h2q3gFcap, this]
    · intro hc; exfalso; apply hc
      simp [Cond.Holds, Expr.val, l0]; omega
  · replace h2 : 2 ≤ n := by omega
    refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, l0]; omega) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
      (by simp [Cond.cost, Expr.cost]; omega)
    · intro hc; exfalso
      simp [Cond.Holds, Expr.val, l0] at hc; omega
    · intro _
      set s : SlSt := ⟨fun x => if x = 0 then n else 0, μ, live⟩ with hs
      have hσ : (⟨frame [(n : ℤ)], μ⟩ : State) = s.σ := by
        simp only [SlSt.σ, hs, State.mk.injEq, and_true]
        funext x
        rcases x with _ | _ | x <;> simp [frame]
      rw [hσ]
      have hL1 : Nat.log 2 n ≥ 1 := Nat.log_pos (by norm_num) h2
      have hLn : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
      have A := h2q3gkLog_iends (P := P) (d := d) s (pw := 1) (lg := 2) (t := 0) (N := n)
        (by omega) (by omega) (by omega) (by simp [hs]) (by omega) hw
      set s1 := h2q3gkLogSt s 1 2 n with hs1
      have hw2 : ((2*Nat.log 2 n+2 : ℕ) : ℤ) ≤ lim.word :=
        le_trans (by exact_mod_cast (by omega : 2*Nat.log 2 n+2 ≤ 2*n+2)) hw
      have B := h2q3gkLog_iends (P := P) (d := d) s1 (pw := 3) (lg := 4) (t := 2)
        (N := Nat.log 2 n) (by omega) (by omega) (by omega)
        (by simp [hs1, h2q3gkLogSt, Function.update_apply]) hL1 hw2
      have hlog : Nat.log 2 (Nat.log 2 n) ≤ Nat.log 2 n := Nat.log_le_self 2 _
      refine IEnds.seq _ A ?_ (by omega)
      rintro σ' r' ⟨rfl, rfl⟩
      refine IEnds.seq _ B ?_ (by omega)
      rintro σ'' r'' ⟨rfl, rfl⟩
      refine IEnds.set (by simp [Expr.Safe, h2q3gkLogSt, SlSt.σ, Function.update_apply])
        (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
      simp [h2q3gkLogSt, SlSt.σ, Function.update_apply, hs1, h2q3gFcap, hs]

end

def h2q3gk1Part : H2Q3GPart 1 (fun A _ => A.fcap) (fun A P => H2Q3GDivSpec A P)
    (H2Q3GFcapSpec 130) where
  lib _ := [h2q3gk1Body]
  len := 1
  hlen _ := rfl
  ent := ![0]
  spec := by
    intro A P base hown hinst _ lim d n μ live hS hd hw
    have hA : A.fcap = base := by simpa using hown 0
    have hP : P[A.fcap]? = some h2q3gk1Body := by
      rw [hA]; simpa using hinst 0 (by simp)
    exact IMeets.of_body hP (h2q3gk1_iends μ live n hS hw)

/-- (G1, S) -/
theorem h2q3g_p1_fcap_done : type_of% @h2q3g_p1_fcap := ⟨130, ⟨h2q3gk1Part⟩⟩

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomKPickC` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- Private letters among the first `j` of the word. -/
def h2q3gkpPc (letter : ℕ → ℤ) (j : ℕ) : ℕ :=
  ((List.range j).filter fun i => decide (letter i < 1)).length

/-- Private letters among the first `j` of the word in unit `f`. -/
def h2q3gkpCn (letter rowv : ℕ → ℤ) (f j : ℕ) : ℕ :=
  ((List.range j).filter fun i => decide (letter i < 1 ∧ rowv i = f)).length

theorem h2q3gkpPc_succ (letter : ℕ → ℤ) (j : ℕ) :
    h2q3gkpPc letter (j+1) = h2q3gkpPc letter j + (if letter j < 1 then 1 else 0) := by
  unfold h2q3gkpPc
  rw [List.range_succ, List.filter_append]
  by_cases h : letter j < 1 <;> simp [h]

theorem h2q3gkpCn_succ (letter rowv : ℕ → ℤ) (f j : ℕ) :
    h2q3gkpCn letter rowv f (j+1) =
      h2q3gkpCn letter rowv f j + (if letter j < 1 ∧ rowv j = f then 1 else 0) := by
  unfold h2q3gkpCn
  rw [List.range_succ, List.filter_append]
  by_cases h : letter j < 1 ∧ rowv j = f <;> simp [h]

theorem h2q3gkpPc_le (letter : ℕ → ℤ) (j : ℕ) : h2q3gkpPc letter j ≤ j := by
  unfold h2q3gkpPc
  exact (List.length_filter_le _ _).trans (by simp)

theorem h2q3gkpCn_le (letter rowv : ℕ → ℤ) (f j : ℕ) : h2q3gkpCn letter rowv f j ≤ j := by
  unfold h2q3gkpCn
  exact (List.length_filter_le _ _).trans (by simp)

/-- Count the private letters, in total and per unit, of partition `τ`:
registers `0 = S`, `3 = part`, `4 = wp`, `5 = w`, `6 = τ`, `9 = priv`, `10 = j`, `12 = u`. -/
def h2q3gkpC : Stmt :=
  Stmt.for 10 (v 0) (.ite (M (v 4 +' v 10) <' k 1)
    (.set 9 (v 9 +' k 1) ;; .set 12 (M (v 3 +' v 6 *' v 0 +' v 10)) ;;
      .store (v 5 +' v 12) (M (v 5 +' v 12) +' k 1))
    .skip)

theorem h2q3gkp_big (T S F : ℕ) : S+1 ≤ 8*(T+1)*(S+1)*(F+1) := by
  have h1 : S+1 ≤ 8*(T+1)*(S+1) := Nat.le_mul_of_pos_left _ (by omega)
  exact h1.trans (Nat.le_mul_of_pos_right _ (by omega))

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- A load at `base + off` (two registers). -/
theorem h2q3gkp_ld2 {σ : State} {r : Set ℤ} {xb xo base off : ℕ} (hS : Std lim)
    (hb : σ.loc xb = base) (ho : σ.loc xo = off) (hlt : base+off < lim.space)
    (hr : ((base+off : ℕ) : ℤ) ∈ r) :
    (M (v xb +' v xo)).Safe lim σ ∧ (M (v xb +' v xo)).val σ = σ.mem (base+off) ∧
      OracleNativeExpressionReads σ r (M (v xb +' v xo)) := by
  have hsw := hS.space_le
  have hv : (v xb +' v xo).val σ = ((base+off : ℕ) : ℤ) := by
    simp [Expr.val, Op.eval, hb, ho]
  refine ⟨⟨⟨trivial, trivial, ?_⟩, ?_⟩, ?_, ?_⟩
  · simp only [Expr.val, Op.eval, hb, ho]
    rw [show ((base : ℤ) + off) = ((base+off : ℕ) : ℤ) by push_cast; ring,
      abs_of_nonneg (by positivity)]
    exact le_trans (by exact_mod_cast hlt.le) hsw
  · rw [show (v xb +' v xo).val σ = ((base+off : ℕ) : ℤ) from hv]
    exact ⟨by positivity, by exact_mod_cast hlt⟩
  · simp only [Expr.val, Op.eval, hb, ho]
    rw [show ((base : ℤ) + off) = ((base+off : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
  · refine ⟨⟨trivial, trivial⟩, ?_⟩
    simp only [Expr.val, Op.eval, hb, ho]
    rw [show ((base : ℤ) + off) = ((base+off : ℕ) : ℤ) by push_cast; ring]; exact hr

/-- A load at `part + τ·S + j`. -/
theorem h2q3gkp_ld3 {σ : State} {r : Set ℤ} {part τ S j : ℕ} (hS : Std lim)
    (h3 : σ.loc 3 = part) (h6 : σ.loc 6 = τ) (h0 : σ.loc 0 = S) (h10 : σ.loc 10 = j)
    (hlt : part+τ*S+j < lim.space) (hr : ((part+τ*S+j : ℕ) : ℤ) ∈ r) :
    (M (v 3 +' v 6 *' v 0 +' v 10)).Safe lim σ ∧
      (M (v 3 +' v 6 *' v 0 +' v 10)).val σ = σ.mem (part+τ*S+j) ∧
      OracleNativeExpressionReads σ r (M (v 3 +' v 6 *' v 0 +' v 10)) := by
  have hsw := hS.space_le
  have hv : (v 3 +' v 6 *' v 0 +' v 10).val σ = ((part+τ*S+j : ℕ) : ℤ) := by
    simp [Expr.val, Op.eval, h3, h6, h0, h10]
  have hb1 : ((part+τ*S+j : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hlt.le) hsw
  have hb2 : ((τ*S : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : τ*S ≤ lim.space)) hsw
  have hb3 : ((part+τ*S : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : part+τ*S ≤ lim.space)) hsw
  refine ⟨⟨⟨⟨trivial, ⟨trivial, trivial, ?_⟩, ?_⟩, trivial, ?_⟩, ?_⟩, ?_, ?_⟩
  · simp only [Expr.val, Op.eval, h6, h0]
    rw [abs_of_nonneg (by positivity)]; exact_mod_cast hb2
  · simp only [Expr.val, Op.eval, h3, h6, h0]
    rw [abs_of_nonneg (by positivity)]; exact_mod_cast hb3
  · simp only [Expr.val, Op.eval, h3, h6, h0, h10]
    rw [abs_of_nonneg (by positivity)]; exact_mod_cast hb1
  · simp only [Expr.val, Op.eval, h3, h6, h0, h10]
    rw [show ((part : ℤ) + (τ : ℤ) * S + j) = ((part+τ*S+j : ℕ) : ℤ) by push_cast; ring]
    exact ⟨by positivity, by exact_mod_cast hlt⟩
  · simp only [Expr.val, Op.eval, h3, h6, h0, h10]
    rw [show ((part : ℤ) + (τ : ℤ) * S + j) = ((part+τ*S+j : ℕ) : ℤ) by push_cast; ring,
      Int.toNat_natCast]
  · refine ⟨⟨⟨trivial, ⟨trivial, trivial⟩⟩, trivial⟩, ?_⟩
    simp only [Expr.val, Op.eval, h3, h6, h0, h10]
    rw [show ((part : ℤ) + (τ : ℤ) * S + j) = ((part+τ*S+j : ℕ) : ℤ) by push_cast; ring]
    exact hr

theorem h2q3gkpC_iends (σ : State) (r : Set ℤ) (S F T part wp w τ : ℕ) (letter rowv : ℕ → ℤ)
    (hS : Std lim) (h0 : σ.loc 0 = S) (h3 : σ.loc 3 = part) (h4 : σ.loc 4 = wp)
    (h5 : σ.loc 5 = w) (h6 : σ.loc 6 = τ) (h9 : σ.loc 9 = 0) (hτ : τ < T)
    (hW : ((8*(T+1)*(S+1)*(F+1) : ℕ) : ℤ) ≤ lim.word)
    (hspw : w+F ≤ lim.space) (hwp : wp+S ≤ lim.space) (hpt : part+T*S ≤ lim.space)
    (hAw : wp+S ≤ w ∨ w+F ≤ wp) (hAp : part+T*S ≤ w ∨ w+F ≤ part)
    (hL : ∀ j < S, σ.mem (wp+j) = letter j) (hR : ∀ i < S, σ.mem (part+τ*S+i) = rowv i)
    (hRb : ∀ i < S, 0 ≤ rowv i ∧ rowv i < F)
    (hLr : ∀ j < S, ((wp+j : ℕ) : ℤ) ∈ r) (hRr : ∀ i < S, ((part+τ*S+i : ℕ) : ℤ) ∈ r)
    (hCr : ∀ f < F, ((w+f : ℕ) : ℤ) ∈ r) (hC0 : ∀ f < F, σ.mem (w+f) = 0) :
    IEnds lim P d h2q3gkpC σ r (38*S+6) fun σ' r' =>
      (∀ x, x ≠ 9 → x ≠ 10 → x ≠ 12 → σ'.loc x = σ.loc x) ∧ σ'.loc 9 = (h2q3gkpPc letter S : ℤ) ∧
      (∀ y, (y < w ∨ w+F ≤ y) → σ'.mem y = σ.mem y) ∧
      (∀ f < F, σ'.mem (w+f) = (h2q3gkpCn letter rowv f S : ℤ)) ∧ r ⊆ r' := by
  have hsw := hS.space_le
  have h100 := hS.const_le
  have hSW1 : ((S+1 : ℕ) : ℤ) ≤ lim.word := le_trans (by
    exact_mod_cast h2q3gkp_big T S F) hW
  have hSW : (S : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : S ≤ S+1)) hSW1
  unfold h2q3gkpC
  refine IEnds.for (i := 10) (hi := v 0)
    (fun j σ' r' => (∀ x, x ≠ 9 → x ≠ 10 → x ≠ 12 → σ'.loc x = σ.loc x) ∧
      σ'.loc 9 = (h2q3gkpPc letter j : ℤ) ∧
      (∀ y, (y < w ∨ w+F ≤ y) → σ'.mem y = σ.mem y) ∧
      (∀ f < F, σ'.mem (w+f) = (h2q3gkpCn letter rowv f j : ℤ)) ∧ r ⊆ r') S 30 ?_ ?_ ?_ ?_ hSW ?_
  · refine ⟨fun x h9' h10 h12 => by simp [Function.update_apply, h10], by simp [Function.update_apply, h9, h2q3gkpPc],
      fun y hy => rfl, fun f hf => by simp [h2q3gkpCn, hC0 f hf], subset_rfl⟩
  · rintro j σ' r' hj hc ⟨a1, a2, a3, a4, a5⟩
    have e0 : σ'.loc 0 = S := by rw [a1 0 (by omega) (by omega) (by omega), h0]
    have e3 : σ'.loc 3 = part := by rw [a1 3 (by omega) (by omega) (by omega), h3]
    have e4 : σ'.loc 4 = wp := by rw [a1 4 (by omega) (by omega) (by omega), h4]
    have e5 : σ'.loc 5 = w := by rw [a1 5 (by omega) (by omega) (by omega), h5]
    have e6 : σ'.loc 6 = τ := by rw [a1 6 (by omega) (by omega) (by omega), h6]
    have hwj : wp+j < lim.space := by omega
    have hmj : σ'.mem (wp+j) = letter j := by
      rw [a3 _ (by rcases hAw with h | h <;> [left; right] <;> omega), hL j hj]
    have hld := h2q3gkp_ld2 (σ := σ') (r := r') (xb := 4) (xo := 10) (base := wp) (off := j) hS e4 hc
      hwj (a5 (hLr j hj))
    have hcsafe : (M (v 4 +' v 10) <' k 1).Safe lim σ' := ⟨hld.1, by simp [Expr.Safe]; omega⟩
    have hcr : OracleNativeConditionReads σ' r' (M (v 4 +' v 10) <' k 1) := ⟨hld.2.2, trivial⟩
    have hpc := h2q3gkpPc_le letter j
    have hcc : (M (v 4 +' v 10) <' k 1).cost = 6 := by simp [Cond.cost, Expr.cost]
    refine IEnds.ite hcsafe hcr ?_ ?_ (by rw [hcc]; omega)
    · intro hh
      have hl : letter j < 1 := by
        simp only [Cond.Holds, hld.2.1, hmj] at hh; simpa using hh
      have hrow := hRb j hj
      obtain ⟨u, hu⟩ : ∃ u : ℕ, (u : ℤ) = rowv j := ⟨(rowv j).toNat, Int.toNat_of_nonneg hrow.1⟩
      have huF : u < F := by have := hrow.2; rw [← hu] at this; exact_mod_cast this
      have hτS : τ*S+S ≤ T*S := by
        have := Nat.mul_le_mul_right S (Nat.succ_le_of_lt hτ)
        rw [Nat.succ_mul] at this; exact this
      have hpj : (h2q3gkpPc letter j : ℤ)+1 ≤ lim.word := le_trans (by
        exact_mod_cast (by omega : h2q3gkpPc letter j+1 ≤ S+1)) hSW1
      refine IEnds.seq 4 (IEnds.set (e := v 9 +' k 1) ?_ (reads_reg rfl) (by simp [Expr.cost])
        (Q := fun σ1 r1 => σ1.loc 9 = (h2q3gkpPc letter j : ℤ)+1 ∧
          (∀ x, x ≠ 9 → σ1.loc x = σ'.loc x) ∧ σ1.mem = σ'.mem ∧ r1 = r')
        ⟨by simp [Expr.val, Op.eval, a2], fun x hx => by simp [Function.update_apply, hx], rfl, rfl⟩)
        ?_ (by omega)
      · simp only [Expr.Safe, Expr.val, Op.eval, a2]
        refine ⟨trivial, by simpa using (by omega : (1:ℤ) ≤ lim.word), ?_⟩
        rw [abs_of_nonneg (by positivity)]; exact hpj
      rintro σ1 r1 ⟨b9, b1, bm, hr1⟩
      rw [hr1]
      have f0 : σ1.loc 0 = S := by rw [b1 0 (by omega), e0]
      have f3 : σ1.loc 3 = part := by rw [b1 3 (by omega), e3]
      have f6 : σ1.loc 6 = τ := by rw [b1 6 (by omega), e6]
      have f10 : σ1.loc 10 = j := by rw [b1 10 (by omega), hc]
      have hpl : part+τ*S+j < lim.space := by omega
      have hrv : σ1.mem (part+τ*S+j) = rowv j := by
        rw [bm, a3 _ (by rcases hAp with h | h <;> [left; right] <;> omega), hR j hj]
      have hld3 := h2q3gkp_ld3 (σ := σ1) (r := r') (part := part) (τ := τ) (S := S) (j := j) hS
        f3 f6 f0 f10 hpl (a5 (hRr j hj))
      refine IEnds.seq 9 (IEnds.set (e := M (v 3 +' v 6 *' v 0 +' v 10)) hld3.1 hld3.2.2
        (by simp [Expr.cost])
        (Q := fun σ2 r2 => σ2.loc 12 = rowv j ∧ (∀ x, x ≠ 12 → σ2.loc x = σ1.loc x) ∧
          σ2.mem = σ1.mem ∧ r2 = r')
        ⟨by show Function.update σ1.loc 12 _ 12 = _; rw [Function.update_self]; exact hld3.2.1.trans hrv, fun x hx => by simp [Function.update_apply, hx], rfl, rfl⟩)
        ?_ (by omega)
      rintro σ2 r2 ⟨c12, c1, cm, hr2⟩
      rw [hr2]
      have g5 : σ2.loc 5 = w := by rw [c1 5 (by omega), b1 5 (by omega), e5]
      have g12 : σ2.loc 12 = (u : ℤ) := by rw [c12, hu]
      have hwu : w+u < lim.space := by omega
      have hmu : σ2.mem (w+u) = (h2q3gkpCn letter rowv u j : ℤ) := by
        rw [cm, bm, a4 u huF]
      have hld2 := h2q3gkp_ld2 (σ := σ2) (r := r') (xb := 5) (xo := 12) (base := w) (off := u) hS
        g5 g12 hwu (a5 (hCr u huF))
      have hcn := h2q3gkpCn_le letter rowv u j
      have hav : (v 5 +' v 12).val σ2 = ((w+u : ℕ) : ℤ) := by
        simp [Expr.val, Op.eval, g5, g12]
      have hev : (M (v 5 +' v 12) +' k 1).val σ2 = ((h2q3gkpCn letter rowv u j + 1 : ℕ) : ℤ) := by
        change (M (v 5 +' v 12)).val σ2 + ((1 : ℕ) : ℤ) = _
        rw [hld2.2.1, hmu]; push_cast; ring
      have hasafe : (v 5 +' v 12).Safe lim σ2 := by
        simp only [Expr.Safe, Expr.val, Op.eval, g5, g12]
        refine ⟨trivial, trivial, ?_⟩
        rw [abs_of_nonneg (by positivity)]
        exact le_trans (by exact_mod_cast (by omega : w+u ≤ lim.space)) hsw
      have hesafe : (M (v 5 +' v 12) +' k 1).Safe lim σ2 := by
        refine ⟨hld2.1, by simpa using (by omega : (1:ℤ) ≤ lim.word), ?_⟩
        have := hev
        simp only [Expr.val, Op.eval] at this ⊢
        rw [this, abs_of_nonneg (by positivity)]
        exact le_trans (by exact_mod_cast (by omega : h2q3gkpCn letter rowv u j+1 ≤ S+1)) hSW1
      refine IEnds.store hasafe hesafe (by rw [hav]; exact ⟨by positivity, by exact_mod_cast hwu⟩)
        (reads_reg rfl) ⟨hld2.2.2, trivial⟩ (by simp [Expr.cost]) ?_
      rw [hav, hev]
      simp only [Int.toNat_natCast]
      have g10 : σ2.loc 10 = j := by rw [c1 10 (by omega), b1 10 (by omega), hc]
      refine ⟨by simpa using g10, ?_⟩
      have l12 : ∀ x, x ≠ 9 → x ≠ 10 → x ≠ 12 → σ2.loc x = σ.loc x := fun x h9' h10 h12 => by
        rw [c1 x h12, b1 x h9', a1 x h9' h10 h12]
      refine ⟨fun x h9' h10 h12 => by simp [Function.update_apply, h10, l12 x h9' h10 h12], ?_, ?_, ?_, ?_⟩
      · have : σ2.loc 9 = (h2q3gkpPc letter j : ℤ)+1 := by rw [c1 9 (by omega), b9]
        simp [Function.update_apply, this, h2q3gkpPc_succ, hl]
      · intro y hy
        have hne : y ≠ w+u := by omega
        simp only [Function.update_apply]
        rw [if_neg hne, cm, bm]; exact a3 y hy
      · intro f hf
        rw [h2q3gkpCn_succ]
        simp only [Function.update_apply]
        by_cases hfu : f = u
        · subst hfu
          simp [hl, hu]
        · have : ¬ (w+f = w+u) → True := fun _ => trivial
          rw [if_neg (by omega), cm, bm, a4 f hf]
          have hne : ¬ rowv j = (f : ℤ) := by
            intro h; apply hfu
            have : (u : ℤ) = f := hu.trans h
            exact_mod_cast this.symm
          simp [hne]
      · exact a5.trans (Set.subset_insert _ _)
    · intro hh
      have hl : ¬ letter j < 1 := by
        intro hl; apply hh
        simp only [Cond.Holds, hld.2.1, hmj]; simpa using hl
      refine IEnds.skip ⟨by simp [hc], ?_⟩
      refine ⟨fun x h9' h10 h12 => by simp [Function.update_apply, h10, a1 x h9' h10 h12],
        ?_, a3, ?_, a5⟩
      · simp [Function.update_apply, a2, h2q3gkpPc_succ, hl]
      · intro f hf
        rw [h2q3gkpCn_succ]
        simp [hl, a4 f hf]
  · rintro σ' r' hc ⟨a1, a2, a3, a4, a5⟩
    exact ⟨a1, a2, a3, a4, a5⟩
  · rintro j σ' r' hj hc ⟨a1, a2, a3, a4, a5⟩
    refine ⟨by simp [Expr.Safe], by simp [Expr.val, a1 0 (by omega) (by omega) (by omega), h0],
      reads_reg rfl⟩
  · simp [Expr.cost]; omega

end
end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomKPickV` -/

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

/-- Compare the counters with the shares: registers `1 = F`, `5 = w`, `9 = priv`, `11 = f`,
`13 = ok`, `14 = share`. -/
def h2q3gkpV (sh : ℕ) : Stmt :=
  Stmt.for 11 (v 1) (.call sh [v 9, v 1, v 11] 14 ;;
    .ite (M (v 5 +' v 11) =' v 14) .skip (.set 13 (k 0)))

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3gkpV_iends (cs : ℕ) (A : H2Q3GAddr) (hsh : H2Q3GShareSpec cs A P)
    (σ : State) (r : Set ℤ) (F priv w B : ℕ) (cnt : ℕ → ℕ) (hS : Std lim)
    (hB : cs*h2q3gDivTime priv F ≤ B) (h1 : σ.loc 1 = F) (h5 : σ.loc 5 = w)
    (h9 : σ.loc 9 = priv) (h13 : σ.loc 13 = 1) (hd : d+5+F ≤ lim.depth)
    (hW : ((8*(priv+1)*(F+1) : ℕ) : ℤ) ≤ lim.word) (hsp : w+F ≤ lim.space)
    (hr : ∀ f < F, ((w+f : ℕ) : ℤ) ∈ r) (hcnt : ∀ f < F, σ.mem (w+f) = (cnt f : ℤ)) :
    IEnds lim P d (h2q3gkpV A.share) σ r (F*(B+22)+6) fun σ' r' =>
      (∀ x, x ≠ 11 → x ≠ 13 → x ≠ 14 → σ'.loc x = σ.loc x) ∧ σ'.mem = σ.mem ∧ r' = r ∧
      σ'.loc 13 = (if ∀ f < F, cnt f = propShare priv F f then 1 else 0) := by
  have hsw := hS.space_le
  have h100 := hS.const_le
  have hFw : (F : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : F ≤ lim.space)) hsw
  unfold h2q3gkpV
  refine IEnds.for (i := 11) (hi := v 1)
    (fun j σ' r' => (∀ x, x ≠ 11 → x ≠ 13 → x ≠ 14 → σ'.loc x = σ.loc x) ∧ σ'.mem = σ.mem ∧ r' = r ∧
      σ'.loc 13 = (if ∀ f < j, cnt f = propShare priv F f then 1 else 0)) F (B+14) ?_ ?_ ?_ ?_ hFw ?_
  · refine ⟨fun x h11 h13' h14 => by simp [Function.update_apply, h11], rfl, rfl, ?_⟩
    simp [Function.update_apply, h13]
  · rintro j σ' r' hj hc ⟨a1, a2, a3, a4⟩
    have e1 : σ'.loc 1 = F := by rw [a1 1 (by omega) (by omega) (by omega), h1]
    have e5 : σ'.loc 5 = w := by rw [a1 5 (by omega) (by omega) (by omega), h5]
    have e9 : σ'.loc 9 = priv := by rw [a1 9 (by omega) (by omega) (by omega), h9]
    have hcall := hsh lim (d+1) priv F j σ'.mem r' hS (by omega) hW
    have hres : IEnds lim P d (.call A.share [v 9, v 1, v 11] 14) σ' r' (B+5)
        fun σ1 r1 => σ1.loc 14 = (propShare priv F j : ℤ) ∧ (∀ x, x ≠ 14 → σ1.loc x = σ'.loc x) ∧
          σ1.mem = σ'.mem ∧ r1 = r' := by
      refine IEnds.call (σ := σ') (T' := cs*h2q3gDivTime priv F)
        (vals := [(priv : ℤ),(F : ℤ),(j : ℤ)]) hcall ?_ ?_ ?_ (by omega) ?_ ?_
      · intro e he; simp at he; rcases he with rfl | rfl | rfl <;> simp [Expr.Safe] <;> omega
      · simp [Expr.val, e9, e1, hc]
      · intro e he; simp at he; rcases he with rfl | rfl | rfl <;> exact reads_reg rfl
      · simp [Expr.cost]; omega
      · intro ret μ' r1 ⟨s1, s2, s3⟩
        refine ⟨by simp [s1], fun x hx => by simp [Function.update_apply, hx], by simp [s2], s3⟩
    refine IEnds.seq (B+5) hres ?_ (by omega)
    rintro σ1 r1 ⟨b14, b1, bm, hr1⟩
    rw [hr1]
    have f5 : σ1.loc 5 = w := by rw [b1 5 (by omega), e5]
    have f11 : σ1.loc 11 = j := by rw [b1 11 (by omega), hc]
    have hwj : w+j < lim.space := by omega
    have hmj : σ1.mem (w+j) = (cnt j : ℤ) := by rw [bm, a2, hcnt j hj]
    have hld := h2q3gkp_ld2 (σ := σ1) (r := r') (xb := 5) (xo := 11) (base := w) (off := j) hS f5 f11
      hwj (by rw [a3]; exact hr j hj)
    have hv14 : (v 14).val σ1 = σ1.loc 14 := rfl
    have hcsafe : (M (v 5 +' v 11) =' v 14).Safe lim σ1 := ⟨hld.1, trivial⟩
    have hcr : OracleNativeConditionReads σ1 r' (M (v 5 +' v 11) =' v 14) := ⟨hld.2.2, trivial⟩
    have hcc : (M (v 5 +' v 11) =' v 14).cost = 6 := by simp [Cond.cost, Expr.cost]
    have hl13 : σ1.loc 13 = (if ∀ f < j, cnt f = propShare priv F f then 1 else 0) := by
      rw [b1 13 (by omega), a4]
    refine IEnds.ite hcsafe hcr ?_ ?_ (by rw [hcc]; omega)
    · intro hh
      have heq : cnt j = propShare priv F j := by
        simp only [Cond.Holds, hld.2.1, hmj, hv14, b14] at hh; exact_mod_cast hh
      refine IEnds.skip ⟨f11, ?_, ?_, ?_, ?_⟩
      · intro x h11 h13' h14
        simp [Function.update_apply, h11, b1 x h14, a1 x h11 h13' h14]
      · simp [bm, a2]
      · exact a3
      · have : (∀ f < j+1, cnt f = propShare priv F f) ↔ ∀ f < j, cnt f = propShare priv F f := by
          constructor
          · intro h f hf; exact h f (by omega)
          · intro h f hf
            by_cases hfj : f = j
            · subst hfj; exact heq
            · exact h f (by omega)
        simp only [Function.update_apply, if_neg (show (13:ℕ) ≠ 11 by omega)]
        rw [hl13]
        simp only [this]
    · intro hh
      have hne : ¬ cnt j = propShare priv F j := by
        intro h; apply hh
        simp only [Cond.Holds, hld.2.1, hmj, hv14, b14]; exact_mod_cast h
      refine IEnds.set (by simp [Expr.Safe]; omega) (reads_reg rfl) (by simp [Expr.cost]) ?_
      refine ⟨by simp [Function.update_apply, f11], ?_, ?_, ?_, ?_⟩
      · intro x h11 h13' h14
        simp [Function.update_apply, h11, h13', b1 x h14, a1 x h11 h13' h14]
      · simp [bm, a2]
      · exact a3
      · have : ¬ ∀ f < j+1, cnt f = propShare priv F f := fun h => hne (h j (by omega))
        rw [if_neg this]
        simp [Function.update_apply, Expr.val]
  · rintro σ' r' hc ⟨a1, a2, a3, a4⟩
    exact ⟨a1, a2, a3, a4⟩
  · rintro j σ' r' hj hc ⟨a1, a2, a3, a4⟩
    exact ⟨by simp [Expr.Safe], by simp [Expr.val, a1 1 (by omega) (by omega) (by omega), h1], reads_reg rfl⟩
  · exact le_of_eq (by simp only [Expr.cost]; ring)

end
end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomKPickB` -/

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

theorem h2q3gkpBal_iff (S F : ℕ) (letter rowv : ℕ → ℤ) (wf rowf : ℕ → ℕ)
    (hw : ∀ j < S, (letter j).toNat = wf j) (hr : ∀ i < S, (rowv i).toNat = rowf i)
    (hr0 : ∀ i < S, 0 ≤ rowv i) :
    h2q3gBal S F rowf wf = true ↔
      ∀ f < F, h2q3gkpCn letter rowv f S = propShare (h2q3gkpPc letter S) F f := by
  have hpc : ((List.range S).filter (fun i => wf i == 0)).length = h2q3gkpPc letter S := by
    unfold h2q3gkpPc
    congr 1
    apply List.filter_congr
    intro i hi
    have hi' := List.mem_range.mp hi
    have := hw i hi'
    by_cases h : letter i < 1
    · have : wf i = 0 := by omega
      simp [this, h]
    · have : wf i ≠ 0 := by omega
      simp [this, h]
  have hcn : ∀ f, ((List.range S).filter (fun i => wf i == 0 && rowf i == f)).length =
      h2q3gkpCn letter rowv f S := by
    intro f
    unfold h2q3gkpCn
    congr 1
    apply List.filter_congr
    intro i hi
    have hi' := List.mem_range.mp hi
    have h1 := hw i hi'
    have h2 := hr i hi'
    have h3 := hr0 i hi'
    by_cases h : letter i < 1 ∧ rowv i = f
    · have : wf i = 0 := by omega
      have : rowf i = f := by omega
      simp [*]
    · have : ¬ (wf i = 0 ∧ rowf i = f) := by omega
      simpa [h] using this
  unfold h2q3gBal
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
  rw [hpc]
  constructor
  · intro h f hf; rw [← hcn f]; exact h f hf
  · intro h f hf; rw [hcn f]; exact h f hf

/-- One partition of `pick`. -/
def h2q3gkpBody (sh : ℕ) : Stmt :=
  h2q3gkpZ ;; .set 9 (k 0) ;; h2q3gkpC ;; .set 13 (k 1) ;; h2q3gkpV sh ;;
  .ite (v 13 =' k 1) (.set 7 (v 6) ;; .set 8 (k 1)) .skip

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3gkpBody_iends (cs : ℕ) (A : H2Q3GAddr) (hsh : H2Q3GShareSpec cs A P)
    (σ : State) (r : Set ℤ) (S F T part wp w τ : ℕ) (wf rowf : ℕ → ℕ) (hS : Std lim)
    (h0 : σ.loc 0 = S) (h1 : σ.loc 1 = F) (h3 : σ.loc 3 = part) (h4 : σ.loc 4 = wp)
    (h5 : σ.loc 5 = w) (h6 : σ.loc 6 = τ) (hτ : τ < T)
    (hW : ((8*(T+1)*(S+1)*(F+1) : ℕ) : ℤ) ≤ lim.word) (hd : d+8+F ≤ lim.depth)
    (hspw : w+F ≤ lim.space) (hwp : wp+S ≤ lim.space) (hpt : part+T*S ≤ lim.space)
    (hAw : wp+S ≤ w ∨ w+F ≤ wp) (hAp : part+T*S ≤ w ∨ w+F ≤ part)
    (hRb : ∀ i < S, 0 ≤ σ.mem (part+τ*S+i) ∧ σ.mem (part+τ*S+i) < F)
    (hwf : ∀ j < S, (σ.mem (wp+j)).toNat = wf j) (hrf : ∀ i < S, (σ.mem (part+τ*S+i)).toNat = rowf i)
    (hLr : ∀ j < S, ((wp+j : ℕ) : ℤ) ∈ r) (hRr : ∀ i < S, ((part+τ*S+i : ℕ) : ℤ) ∈ r) :
    IEnds lim P d (h2q3gkpBody A.share) σ r (38*S+F*(cs*h2q3gDivTime S F)+35*F+30) fun σ' r' =>
      (∀ x, x ≠ 7 → x ≠ 8 → x ≠ 9 → x ≠ 10 → x ≠ 11 → x ≠ 12 → x ≠ 13 → x ≠ 14 →
        σ'.loc x = σ.loc x) ∧
      σ'.loc 7 = (if h2q3gBal S F rowf wf = true then (τ : ℤ) else σ.loc 7) ∧
      σ'.loc 8 = (if h2q3gBal S F rowf wf = true then 1 else σ.loc 8) ∧
      (∀ y, (y < w ∨ w+F ≤ y) → σ'.mem y = σ.mem y) ∧ r ⊆ r' := by
  have hsw := hS.space_le
  have h100 := hS.const_le
  set B := cs*h2q3gDivTime S F with hB
  set letter : ℕ → ℤ := fun j => σ.mem (wp+j) with hletter
  set rowv : ℕ → ℤ := fun i => σ.mem (part+τ*S+i) with hrowv
  have hτS : τ*S+S ≤ T*S := by
    have := Nat.mul_le_mul_right S (Nat.succ_le_of_lt hτ)
    rw [Nat.succ_mul] at this; exact this
  have hBal := h2q3gkpBal_iff S F letter rowv wf rowf hwf hrf (fun i hi => (hRb i hi).1)
  unfold h2q3gkpBody
  -- zero the counters
  have hZ := h2q3gkpZ_iends (P := P) (d := d) σ r F w hS h1 h5 hspw
  refine IEnds.seq (13*F+6) hZ ?_ (by omega)
  rintro σ1 r1 ⟨z1, z2, z3, z4, z5⟩
  have g0 : σ1.loc 0 = S := by rw [z1 0 (by omega), h0]
  have g1 : σ1.loc 1 = F := by rw [z1 1 (by omega), h1]
  have g3 : σ1.loc 3 = part := by rw [z1 3 (by omega), h3]
  have g4 : σ1.loc 4 = wp := by rw [z1 4 (by omega), h4]
  have g5 : σ1.loc 5 = w := by rw [z1 5 (by omega), h5]
  have g6 : σ1.loc 6 = τ := by rw [z1 6 (by omega), h6]
  -- priv := 0
  refine IEnds.seq 2 (IEnds.set (e := k 0) (by simpa [Expr.Safe] using (by omega : (0:ℤ) ≤ lim.word))
    (reads_reg rfl) (by simp [Expr.cost])
    (Q := fun σ2 r2 => σ2.loc 9 = 0 ∧ (∀ x, x ≠ 9 → σ2.loc x = σ1.loc x) ∧ σ2.mem = σ1.mem ∧ r2 = r1)
    ⟨by simp [Expr.val], fun x hx => by simp [Function.update_apply, hx], rfl, rfl⟩) ?_ (by omega)
  rintro σ2 r2 ⟨y9, y1, ym, hr2⟩
  rw [hr2]
  have k0 : σ2.loc 0 = S := by rw [y1 0 (by omega), g0]
  have k3 : σ2.loc 3 = part := by rw [y1 3 (by omega), g3]
  have k4 : σ2.loc 4 = wp := by rw [y1 4 (by omega), g4]
  have k5 : σ2.loc 5 = w := by rw [y1 5 (by omega), g5]
  have k6 : σ2.loc 6 = τ := by rw [y1 6 (by omega), g6]
  have hLo : ∀ j < S, σ2.mem (wp+j) = letter j := fun j hj => by
    rw [ym, z2 _ (by rcases hAw with h | h <;> [left; right] <;> omega)]
  have hRo : ∀ i < S, σ2.mem (part+τ*S+i) = rowv i := fun i hi => by
    rw [ym, z2 _ (by rcases hAp with h | h <;> [left; right] <;> omega)]
  have hC := h2q3gkpC_iends (P := P) (d := d) σ2 r1 S F T part wp w τ letter rowv hS k0 k3 k4 k5 k6 y9
    hτ hW hspw hwp hpt hAw hAp hLo hRo (fun i hi => hRb i hi) (fun j hj => z4 (hLr j hj))
    (fun i hi => z4 (hRr i hi)) z5 (fun f hf => by rw [ym, z3 f hf])
  refine IEnds.seq (38*S+6) hC ?_ (by omega)
  rintro σ3 r3 ⟨c1, c9, c3, c4, c5⟩
  have m0 : σ3.loc 1 = F := by rw [c1 1 (by omega) (by omega) (by omega), y1 1 (by omega), g1]
  have m5 : σ3.loc 5 = w := by rw [c1 5 (by omega) (by omega) (by omega), k5]
  -- ok := 1
  refine IEnds.seq 2 (IEnds.set (e := k 1) (by simpa [Expr.Safe] using (by omega : (1:ℤ) ≤ lim.word))
    (reads_reg rfl) (by simp [Expr.cost])
    (Q := fun σ4 r4 => σ4.loc 13 = 1 ∧ (∀ x, x ≠ 13 → σ4.loc x = σ3.loc x) ∧ σ4.mem = σ3.mem ∧ r4 = r3)
    ⟨by simp [Expr.val], fun x hx => by simp [Function.update_apply, hx], rfl, rfl⟩) ?_ (by omega)
  rintro σ4 r4 ⟨d13, d1, dm, hr4⟩
  rw [hr4]
  have n1 : σ4.loc 1 = F := by rw [d1 1 (by omega), m0]
  have n5 : σ4.loc 5 = w := by rw [d1 5 (by omega), m5]
  have n9 : σ4.loc 9 = (h2q3gkpPc letter S : ℤ) := by rw [d1 9 (by omega), c9]
  have hprS := h2q3gkpPc_le letter S
  have hW2 : ((8*(h2q3gkpPc letter S+1)*(F+1) : ℕ) : ℤ) ≤ lim.word := le_trans (by
    exact_mod_cast (by
      calc 8*(h2q3gkpPc letter S+1)*(F+1) ≤ 8*(T+1)*(S+1)*(F+1) := by
            apply Nat.mul_le_mul_right
            calc 8*(h2q3gkpPc letter S+1) ≤ 8*(S+1) := by omega
              _ ≤ 8*(T+1)*(S+1) := Nat.mul_le_mul_right _ (by omega)
        )) hW
  have hDT : cs*h2q3gDivTime (h2q3gkpPc letter S) F ≤ B := by
    apply Nat.mul_le_mul_left
    unfold h2q3gDivTime
    apply Nat.mul_le_mul_left
    have := Nat.log_mono_right (b := 2) (show h2q3gkpPc letter S+1 ≤ S+1 by omega)
    omega
  have hV := h2q3gkpV_iends (P := P) (d := d) cs A hsh σ4 r3 F (h2q3gkpPc letter S) w B
    (fun f => h2q3gkpCn letter rowv f S) hS hDT n1 n5 n9 d13 (by omega) hW2 hspw
    (fun f hf => c5 (z5 f hf)) (fun f hf => by rw [dm]; exact c4 f hf)
  have hV' := hV.mono (show F*(B+22)+6 ≤ F*B+22*F+6 by rw [Nat.mul_add]; omega) (fun _ _ h => h)
  refine IEnds.seq (F*B+22*F+6) hV' ?_ (by omega)
  rintro σ5 r5 ⟨v1, v2, v3, v4⟩
  rw [v3]
  have p13 := v4
  have p6 : σ5.loc 6 = τ := by rw [v1 6 (by omega) (by omega) (by omega), d1 6 (by omega),
    c1 6 (by omega) (by omega) (by omega), k6]
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]; omega) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
    (by simp [Cond.cost, Expr.cost]; omega)
  · intro hh
    have hok : ∀ f < F, h2q3gkpCn letter rowv f S = propShare (h2q3gkpPc letter S) F f := by
      by_contra hn
      rw [if_neg hn] at p13
      simp only [Cond.Holds, Expr.val, p13] at hh
      simp at hh
    have hb : h2q3gBal S F rowf wf = true := hBal.mpr hok
    refine IEnds.seq 2 (IEnds.set (e := v 6) (by simp [Expr.Safe]) (reads_reg rfl) (by simp [Expr.cost])
      (Q := fun σ6 r6 => σ6.loc 7 = (τ : ℤ) ∧ (∀ x, x ≠ 7 → σ6.loc x = σ5.loc x) ∧ σ6.mem = σ5.mem ∧ r6 = r3)
      ⟨by simp [Expr.val, p6], fun x hx => by simp [Function.update_apply, hx], rfl, rfl⟩) ?_ (by simp [Cond.cost, Expr.cost]; omega)
    rintro σ6 r6 ⟨w7, w1, wm, hr6⟩
    rw [hr6]
    refine IEnds.set (by simp [Expr.Safe]; omega) (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
    refine ⟨?_, by simp [Function.update_apply, w7, hb], by simp [Function.update_apply, hb], ?_, ?_⟩
    · intro x h7 h8 h9' h10 h11 h12 h13 h14
      simp [Function.update_apply, h8, w1 x h7, v1 x h11 h13 h14, d1 x h13,
        c1 x h9' h10 h12, y1 x h9', z1 x h11]
    · intro y hy
      simp [wm, v2, dm, c3 y hy, ym, z2 y hy]
    · exact z4.trans c5
  · intro hh
    have hok : ¬ ∀ f < F, h2q3gkpCn letter rowv f S = propShare (h2q3gkpPc letter S) F f := by
      intro hok
      apply hh
      rw [if_pos hok] at p13
      simp [Cond.Holds, Expr.val, p13]
    have hb : ¬ h2q3gBal S F rowf wf = true := fun h => hok (hBal.mp h)
    refine IEnds.skip ⟨?_, by simp [hb, v1 7 (by omega) (by omega) (by omega), d1 7 (by omega), c1 7 (by omega) (by omega) (by omega), y1 7 (by omega), z1 7 (by omega)], by simp [hb, v1 8 (by omega) (by omega) (by omega), d1 8 (by omega), c1 8 (by omega) (by omega) (by omega), y1 8 (by omega), z1 8 (by omega)], ?_, ?_⟩
    · intro x h7 h8 h9' h10 h11 h12 h13 h14
      rw [v1 x h11 h13 h14, d1 x h13, c1 x h9' h10 h12, y1 x h9', z1 x h11]
    · intro y hy
      rw [v2, dm, c3 y hy, ym, z2 y hy]
    · exact z4.trans c5

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomKPick` -/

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

/-- `pick(S,F,T,part,wp,w)`: frame `[S,F,T,part,wp,w]`; `6 = τ`, `7 = result`, `8 = found`. -/
def h2q3gk7Body (sh : ℕ) : Stmt :=
  .set 7 (k 0) ;; .set 8 (k 0) ;;
  Stmt.for 6 (v 2) (.ite (v 8 =' k 0) (h2q3gkpBody sh) .skip) ;;
  .set 0 (v 7)

theorem h2q3gkp_find_succ (p : ℕ → Bool) (j : ℕ) :
    (List.range (j+1)).find? p = ((List.range j).find? p).or (if p j then some j else none) := by
  rw [List.range_succ, List.find?_append]
  by_cases h : p j <;> simp [h]

theorem h2q3gkp_time (cs S F T : ℕ) :
    T*(38*S+F*(cs*h2q3gDivTime S F)+35*F+30+12)+14 ≤ (cs+42)*h2q3gPickTime S F T := by
  unfold h2q3gPickTime
  set DT := h2q3gDivTime S F with hDT
  have hDT2 : 2 ≤ DT := by
    rw [hDT]; unfold h2q3gDivTime
    calc 2 ≤ 1*2 := by norm_num
      _ ≤ (F+1)*(Nat.log 2 (S+1)+2) := Nat.mul_le_mul (by omega) (by omega)
  set X := (S+1)+(F+1)*DT with hX
  have hY : 38*S+F*(cs*DT)+35*F+30+12 ≤ (cs+42)*X := by
    have h1 : F*(cs*DT) ≤ cs*((F+1)*DT) := by
      calc F*(cs*DT) = cs*(F*DT) := by ring
        _ ≤ cs*((F+1)*DT) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    have h2 : 2*(F+1) ≤ (F+1)*DT := by nlinarith
    have : (cs+42)*X = cs*(S+1)+cs*((F+1)*DT)+42*(S+1)+42*((F+1)*DT) := by rw [hX]; ring
    rw [this]
    nlinarith [Nat.zero_le (cs*(S+1))]
  have hX1 : 1 ≤ X := by rw [hX]; omega
  calc T*(38*S+F*(cs*DT)+35*F+30+12)+14 ≤ T*((cs+42)*X)+(cs+42)*X := by
        apply Nat.add_le_add (Nat.mul_le_mul_left _ hY)
        calc 14 ≤ 42*1 := by norm_num
          _ ≤ (cs+42)*X := Nat.mul_le_mul (by omega) hX1
    _ = (cs+42)*((T+1)*X) := by ring

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3gk7_iends (cs : ℕ) (A : H2Q3GAddr) (hsh : H2Q3GShareSpec cs A P)
    (S F T part wp w : ℕ) (μ : ℕ → ℤ) (live : Set ℤ) (hS : Std lim)
    (hd : d+8+F ≤ lim.depth) (hW : ((8*(T+1)*(S+1)*(F+1) : ℕ) : ℤ) ≤ lim.word)
    (hrows : ∀ τ < T, ∀ i < S, 0 ≤ μ (part+τ*S+i) ∧ μ (part+τ*S+i) < F)
    (hpart : oracleLightDenseSpan live part (T*S)) (hwpS : oracleLightDenseSpan live wp S)
    (hAp : Apart part (T*S) w (h2q3gPickWs F)) (hAw : Apart wp S w (h2q3gPickWs F))
    (hsp : w+h2q3gPickWs F ≤ lim.space) (hpt : part+T*S ≤ lim.space) (hwp : wp+S ≤ lim.space) :
    IEnds lim P d (h2q3gk7Body A.share) ⟨frame [(S : ℤ),(F : ℤ),(T : ℤ),(part : ℤ),(wp : ℤ),(w : ℤ)], μ⟩
      live ((cs+42)*h2q3gPickTime S F T) fun σ' r' =>
      SameOn (fun y => y < w ∨ w+h2q3gPickWs F ≤ y) μ σ'.mem ∧ live ⊆ r' ∧
      σ'.loc 0 = (h2q3gPick S F T (fun τ i => (μ (part+τ*S+i)).toNat) (fun j => (μ (wp+j)).toNat) : ℤ) := by
  have hsw := hS.space_le
  have h100 := hS.const_le
  have hPW : h2q3gPickWs F = 4*(F+1)+64 := rfl
  have hspF : w+F ≤ lim.space := by omega
  have hAp' : part+T*S ≤ w ∨ w+F ≤ part := by rcases hAp with h | h <;> [left; right] <;> omega
  have hAw' : wp+S ≤ w ∨ w+F ≤ wp := by rcases hAw with h | h <;> [left; right] <;> omega
  have hmemP : ∀ q < T*S, ((part+q : ℕ) : ℤ) ∈ live := fun q hq => by
    have := hpart (q : ℤ) (by positivity) (by exact_mod_cast hq)
    simpa using this
  have hmemW : ∀ q < S, ((wp+q : ℕ) : ℤ) ∈ live := fun q hq => by
    have := hwpS (q : ℤ) (by positivity) (by exact_mod_cast hq)
    simpa using this
  have hτS : ∀ τ i, τ < T → i < S → τ*S+i < T*S := fun τ i hτ hi => by
    have := Nat.mul_le_mul_right S (Nat.succ_le_of_lt hτ)
    rw [Nat.succ_mul] at this; omega
  set p : ℕ → Bool := fun τ => h2q3gBal S F (fun i => (μ (part+τ*S+i)).toNat)
    (fun j => (μ (wp+j)).toNat) with hp
  have hpick : h2q3gPick S F T (fun τ i => (μ (part+τ*S+i)).toNat) (fun j => (μ (wp+j)).toNat) =
      ((List.range T).find? p).getD 0 := rfl
  set bb := 38*S+F*(cs*h2q3gDivTime S F)+35*F+30 with hbb
  have htot : T*(bb+12)+14 ≤ (cs+42)*h2q3gPickTime S F T := h2q3gkp_time cs S F T
  have hTw : (T : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by
    have h1 : T ≤ 8*(T+1) := by omega
    have h2 : 8*(T+1) ≤ 8*(T+1)*(S+1) := Nat.le_mul_of_pos_right _ (by omega)
    exact (h1.trans h2).trans (Nat.le_mul_of_pos_right _ (by omega)) : T ≤ 8*(T+1)*(S+1)*(F+1))) hW
  unfold h2q3gk7Body
  refine IEnds.seq 2 (IEnds.set (e := k 0) (by simpa [Expr.Safe] using (by omega : (0:ℤ) ≤ lim.word))
    (reads_reg rfl) (by simp [Expr.cost])
    (Q := fun σ1 r1 => σ1 = ⟨Function.update (frame [(S : ℤ),(F : ℤ),(T : ℤ),(part : ℤ),(wp : ℤ),(w : ℤ)]) 7 0, μ⟩ ∧ r1 = live)
    ⟨by simp [Expr.val], rfl⟩) ?_ (by omega)
  rintro σ1 r1 ⟨hσ1, hr1⟩
  subst hσ1; rw [hr1]
  refine IEnds.seq 2 (IEnds.set (e := k 0) (by simpa [Expr.Safe] using (by omega : (0:ℤ) ≤ lim.word))
    (reads_reg rfl) (by simp [Expr.cost])
    (Q := fun σ2 r2 => σ2 = ⟨Function.update (Function.update (frame [(S : ℤ),(F : ℤ),(T : ℤ),(part : ℤ),(wp : ℤ),(w : ℤ)]) 7 0) 8 0, μ⟩ ∧ r2 = live)
    ⟨by simp [Expr.val], rfl⟩) ?_ (by omega)
  rintro σ2 r2 ⟨hσ2, hr2⟩
  subst hσ2; rw [hr2]
  refine IEnds.seq (T*(bb+12)+6) (IEnds.for (lim := lim) (P := P) (d := d) (i := 6) (hi := v 2)
    (body := .ite (v 8 =' k 0) (h2q3gkpBody A.share) .skip)
    (Q := fun σ' r' => SameOn (fun y => y < w ∨ w+h2q3gPickWs F ≤ y) μ σ'.mem ∧ live ⊆ r' ∧
      σ'.loc 7 = (((List.range T).find? p).getD 0 : ℕ))
    (fun j σ r => (σ.loc 0 = S ∧ σ.loc 1 = F ∧ σ.loc 2 = T ∧ σ.loc 3 = part ∧ σ.loc 4 = wp ∧
        σ.loc 5 = w) ∧ σ.loc 7 = (((List.range j).find? p).getD 0 : ℕ) ∧
      σ.loc 8 = (if ((List.range j).find? p).isSome then 1 else 0) ∧
      (∀ y, (y < w ∨ w+F ≤ y) → σ.mem y = μ y) ∧ live ⊆ r) T (bb+4) ?_ ?_ ?_ ?_ hTw ?_) ?_ (by omega)
  · refine ⟨⟨by simp [frame, Function.update_apply], by simp [frame, Function.update_apply],
      by simp [frame, Function.update_apply], by simp [frame, Function.update_apply],
      by simp [frame, Function.update_apply], by simp [frame, Function.update_apply]⟩,
      by simp [frame, Function.update_apply], by simp [frame, Function.update_apply],
      fun y hy => rfl, subset_rfl⟩
  · rintro j σ r hj hc ⟨⟨e0, e1, e2, e3, e4, e5⟩, e7, e8, em, er⟩
    have hcc : (v 8 =' k 0).cost = 3 := by simp [Cond.cost, Expr.cost]
    refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]; omega) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
      (by rw [hcc]; omega)
    · intro hh
      have h8 : σ.loc 8 = 0 := by simpa [Cond.Holds, Expr.val] using hh
      have hnone : (List.range j).find? p = none := by
        by_contra hne
        have : ((List.range j).find? p).isSome = true := by
          cases hh' : (List.range j).find? p <;> simp_all
        rw [e8] at h8; simp [this] at h8
      have hbody := h2q3gkpBody_iends (P := P) (d := d) cs A hsh σ r S F T part wp w j
        (fun j' => (μ (wp+j')).toNat) (fun i => (μ (part+j*S+i)).toNat) hS e0 e1 e3 e4 e5 hc hj hW
        hd hspF hwp hpt hAw' hAp'
        (fun i hi => by rw [em _ (by rcases hAp' with h | h <;> [left; right] <;> have := hτS j i hj hi <;> omega)]; exact hrows j hj i hi)
        (fun j' hj' => by rw [em _ (by rcases hAw' with h | h <;> [left; right] <;> omega)])
        (fun i hi => by rw [em _ (by rcases hAp' with h | h <;> [left; right] <;> have := hτS j i hj hi <;> omega)])
        (fun j' hj' => er (hmemW j' hj')) (fun i hi => er (by
          have := hmemP (j*S+i) (hτS j i hj hi); simpa [Nat.add_assoc] using this))
      refine (hbody.mono (by rw [hcc]; omega) ?_)
      rintro σ' r' ⟨b1, b7, b8, bm, br⟩
      have hfs := h2q3gkp_find_succ p j
      rw [hnone] at hfs
      have hpj : p j = h2q3gBal S F (fun i => (μ (part+j*S+i)).toNat) (fun j' => (μ (wp+j')).toNat) := rfl
      have hx : ∀ x, x ≠ 7 → x ≠ 8 → x ≠ 9 → x ≠ 10 → x ≠ 11 → x ≠ 12 → x ≠ 13 → x ≠ 14 →
          σ'.loc x = σ.loc x := b1
      have e7' : σ.loc 7 = 0 := by rw [e7, hnone]; rfl
      have hl7 : σ'.loc 7 = (((List.range (j+1)).find? p).getD 0 : ℕ) := by
        rw [b7, e7', hfs]
        by_cases hb : h2q3gBal S F (fun i => (μ (part+j*S+i)).toNat) (fun j' => (μ (wp+j')).toNat) = true
        · have : p j = true := hb
          simp [this, hb]
        · have : p j = false := by
            rcases Bool.eq_false_or_eq_true (p j) with h | h
            · exact absurd h hb
            · exact h
          simp [this, hb]
      have hl8 : σ'.loc 8 = (if ((List.range (j+1)).find? p).isSome then 1 else 0) := by
        rw [b8, h8, hfs]
        by_cases hb : h2q3gBal S F (fun i => (μ (part+j*S+i)).toNat) (fun j' => (μ (wp+j')).toNat) = true
        · have : p j = true := hb
          simp [this, hb]
        · have : p j = false := by
            rcases Bool.eq_false_or_eq_true (p j) with h | h
            · exact absurd h hb
            · exact h
          simp [this, hb]
      refine ⟨by simpa using hx 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) |>.trans hc,
        ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩⟩
      · simpa [Function.update_apply] using (hx 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans e0
      · simpa [Function.update_apply] using (hx 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans e1
      · simpa [Function.update_apply] using (hx 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans e2
      · simpa [Function.update_apply] using (hx 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans e3
      · simpa [Function.update_apply] using (hx 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans e4
      · simpa [Function.update_apply] using (hx 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans e5
      · simpa [Function.update_apply] using hl7
      · simpa [Function.update_apply] using hl8
      · intro y hy
        exact (bm y hy).trans (em y hy)
      · exact er.trans br
    · intro hh
      have h8 : σ.loc 8 ≠ 0 := by
        intro h; apply hh; simpa [Cond.Holds, Expr.val] using h
      have hsome : ((List.range j).find? p).isSome = true := by
        by_contra hne
        have : ((List.range j).find? p).isSome = false := by simpa using hne
        rw [e8, this] at h8; simp at h8
      have hfs := h2q3gkp_find_succ p j
      have hfs' : (List.range (j+1)).find? p = (List.range j).find? p := by
        rw [hfs]
        cases hh' : (List.range j).find? p with
        | none => rw [hh'] at hsome; simp at hsome
        | some t => simp
      refine IEnds.skip ⟨by simp [hc], ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, em, er⟩
      · simpa [Function.update_apply] using e0
      · simpa [Function.update_apply] using e1
      · simpa [Function.update_apply] using e2
      · simpa [Function.update_apply] using e3
      · simpa [Function.update_apply] using e4
      · simpa [Function.update_apply] using e5
      · simp only [Function.update_apply]; simpa [hfs'] using e7
      · simp only [Function.update_apply]; simpa [hfs'] using e8
  · rintro σ r hc ⟨⟨e0, e1, e2, e3, e4, e5⟩, e7, e8, em, er⟩
    exact ⟨fun y hy => em y (by rcases hy with h | h <;> [left; right] <;> omega), er, by simpa using e7⟩
  · rintro j σ r hj hc ⟨⟨e0, e1, e2, e3, e4, e5⟩, e7, e8, em, er⟩
    exact ⟨by simp [Expr.Safe], by simp [Expr.val, e2], reads_reg rfl⟩
  · exact le_of_eq (by simp only [Expr.cost]; ring)
  · rintro σ3 r3 ⟨s1, s2, s3⟩
    refine IEnds.set (by simp [Expr.Safe]) (reads_reg rfl) (by simp [Expr.cost]; omega) ⟨s1, s2, ?_⟩
    simp [Function.update_apply, Expr.val, s3, hpick]

end

def h2q3gk7Part (cs : ℕ) : H2Q3GPart 1 (fun A _ => A.pick) (fun A P => H2Q3GShareSpec cs A P)
    (H2Q3GPickSpec (cs+42)) where
  lib A := [h2q3gk7Body A.share]
  len := 1
  hlen _ := rfl
  ent := ![0]
  spec := by
    intro A P base hown hinst hsh lim d S F T part wp w μ live hS hd hF hW hrows hpart hwpS hAp hAw
      hpt hwp hsp
    have hA : A.pick = base := by simpa using hown 0
    have hP : P[A.pick]? = some (h2q3gk7Body A.share) := by
      rw [hA]; simpa using hinst 0 (by simp)
    refine IMeets.of_body hP ?_
    refine (h2q3gk7_iends cs A hsh S F T part wp w μ live hS hd hW ?_ hpart hwpS hAp hAw hsp hpt hwp).mono
      le_rfl ?_
    · intro τ hτ i hi
      have := hrows τ hτ i hi
      exact ⟨this.1, by exact_mod_cast this.2⟩
    · rintro σ' r' ⟨h1, h2, h3⟩
      exact ⟨h1, h2, h3⟩

/-- (G7, M) -/
theorem h2q3g_p7_pick_done : type_of% @h2q3g_p7_pick := fun cs => ⟨cs+42, ⟨h2q3gk7Part cs⟩⟩

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomKRows` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- `rows(S,F,T,out,w)`: frame `[S,F,T,out,w,τ,acc,ret]`. -/
def h2q3gk6Body (row : ℕ) : Stmt :=
  .set 6 (v 3) ;;
  Stmt.for 5 (v 2) (.call row [v 0, v 1, v 5, v 6, v 4] 7 ;; .set 6 (v 6 +' v 0))

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3gk6_span_step {r : Set ℤ} {out S j : ℕ} (h1 : oracleLightDenseSpan r out (j*S))
    (h2 : oracleLightDenseSpan r ((out+j*S : ℕ) : ℤ) S) : oracleLightDenseSpan r out ((j+1)*S) := by
  intro i hi0 hi
  by_cases hij : i < (j : ℤ)*S
  · exact h1 i hi0 hij
  · have := h2 (i-(j : ℤ)*S) (by omega) (by push_cast at hi ⊢; nlinarith)
    have e : ((out+j*S : ℕ) : ℤ)+(i-(j : ℤ)*S) = out+i := by push_cast; ring
    rwa [e] at this

theorem h2q3gk6_iends (cr : ℕ) (A : H2Q3GAddr) (hrow : H2Q3GRowSpec cr A P)
    (S F T out w : ℕ) (μ : ℕ → ℤ) (live : Set ℤ) (hS : Std lim)
    (hd : d+10+F ≤ lim.depth) (hF : 1 ≤ F) (hT : T = (h2q3gFam F S).length)
    (hW : ((8*(T+1)*(S+1)*(F+1) : ℕ) : ℤ) ≤ lim.word)
    (h1 : out+T*S ≤ w) (h2 : w+h2q3gRowWs S F ≤ lim.space) :
    IEnds lim P d (h2q3gk6Body A.row) ⟨frame [(S : ℤ),(F : ℤ),(T : ℤ),(out : ℤ),(w : ℤ)], μ⟩ live
      ((cr+40)*h2q3gRowsTime S F T)
      fun σ' r' => SameOn (fun y => (y < out ∨ out+T*S ≤ y) ∧ (y < w ∨ w+h2q3gRowWs S F ≤ y))
          μ σ'.mem ∧
        live ⊆ r' ∧ oracleLightDenseSpan r' out (T*S) ∧
        ∀ τ < T, ∀ i < S, σ'.mem (out+τ*S+i) = (h2q3gRow F S τ i : ℤ) := by
  have h100 := hS.const_le
  have hsw := hS.space_le
  have hWo : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hwS : w+h2q3gRowWs S F ≤ lim.space := h2
  have hRW : h2q3gRowWs S F = 4*(S+1)*(F+1)+64 := rfl
  set RT := h2q3gRowTime S F T with hRT
  have hRows : 1 ≤ h2q3gRowsTime S F T := by unfold h2q3gRowsTime; exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hRT' : h2q3gRowTime S F (h2q3gFam F S).length = RT := by rw [← hT]
  have hTw : (T : ℤ) ≤ lim.word := by
    have : T ≤ 8*(T+1)*(S+1)*(F+1) := by
      have h3 : 1 ≤ 8*(S+1)*(F+1) := by nlinarith
      calc T ≤ (T+1)*1 := by omega
        _ ≤ (T+1)*(8*(S+1)*(F+1)) := Nat.mul_le_mul_left _ h3
        _ = _ := by ring
    exact le_trans (by exact_mod_cast this) hW
  unfold h2q3gk6Body
  refine IEnds.seq 2 (IEnds.set (e := v 3) (by simp [Expr.Safe, frame])
    (reads_reg rfl) (by simp [Expr.cost]) (Q := fun σ' r' =>
      σ' = ⟨Function.update (frame [(S : ℤ),(F : ℤ),(T : ℤ),(out : ℤ),(w : ℤ)]) 6 (out : ℤ), μ⟩ ∧
        r' = live) ⟨by simp [Expr.val, frame], rfl⟩) ?_ (by nlinarith [hRows])
  rintro σ0 r0 ⟨hσ0, hr0⟩
  subst hσ0; rw [hr0]
  refine IEnds.for (i := 5) (hi := v 2)
    (fun j σ r => σ.loc 0 = S ∧ σ.loc 1 = F ∧ σ.loc 2 = T ∧ σ.loc 3 = out ∧ σ.loc 4 = w ∧
      σ.loc 6 = ((out+j*S : ℕ) : ℤ) ∧
      SameOn (fun y => (y < out ∨ out+j*S ≤ y) ∧ (y < w ∨ w+h2q3gRowWs S F ≤ y)) μ σ.mem ∧
      live ⊆ r ∧ oracleLightDenseSpan r out (j*S) ∧
      ∀ τ < j, ∀ i < S, σ.mem (out+τ*S+i) = (h2q3gRow F S τ i : ℤ)) T (cr*RT+20) ?_ ?_ ?_ ?_
    hTw ?_
  · refine ⟨by simp [frame], by simp [frame], by simp [frame], by simp [frame], by simp [frame],
      by simp [frame], fun y hy => rfl, subset_rfl, ?_, fun τ hτ => by omega⟩
    · intro i hi0 hi; simp at hi; omega
  · rintro j σ r hj hc ⟨a0,a1,a2,a3,a4,a6,hsame,hlive,hspan,hrows⟩
    have hjS : (j+1)*S ≤ T*S := Nat.mul_le_mul_right _ hj
    have hjS' : j*S+S = (j+1)*S := by ring
    have hcall := hrow lim (d+1) S F j (out+j*S) w σ.mem r hS (by omega) hF (by omega) (by
      rw [← hT]; exact hW) (by omega) h2
    have hres : IEnds lim P d (.call A.row [v 0, v 1, v 5, v 6, v 4] 7) σ r
        (cr*RT+10) fun σ' r' => σ'.loc 5 = j ∧ σ'.loc 0 = S ∧ σ'.loc 1 = F ∧ σ'.loc 2 = T ∧
          σ'.loc 3 = out ∧ σ'.loc 4 = w ∧ σ'.loc 6 = ((out+j*S : ℕ) : ℤ) ∧
          SameOn (fun y => (y < out+j*S ∨ out+j*S+S ≤ y) ∧ (y < w ∨ w+h2q3gRowWs S F ≤ y))
            σ.mem σ'.mem ∧ r ⊆ r' ∧ oracleLightDenseSpan r' (out+j*S : ℕ) S ∧
          ∀ i < S, σ'.mem (out+j*S+i) = (h2q3gRow F S j i : ℤ) := by
      refine IEnds.call (σ := σ) (T' := cr*h2q3gRowTime S F (h2q3gFam F S).length)
        (vals := [(S : ℤ),(F : ℤ),(j : ℤ),((out+j*S : ℕ) : ℤ),(w : ℤ)]) hcall ?_ ?_ ?_ (by omega) ?_ ?_
      · intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> simp [Expr.Safe]
      · simp [Expr.val, a0, a1, hc, a6, a4]
      · intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> exact reads_reg rfl
      · simp [Expr.cost]; rw [hRT']; omega
      · intro ret μ' r' ⟨s1, s2, s3, s4⟩
        refine ⟨by simp [hc], by simp [a0], by simp [a1], by simp [a2], by simp [a3], by simp [a4],
          by simp [a6], s1, s2, ?_, s4⟩
        simpa using s3
    refine IEnds.seq (cr*RT+10) hres ?_ (by omega)
    rintro σ' r' ⟨c5,c0,c1,c2,c3,c4,c6,s1,s2,s3,s4⟩
    have hb : (((out+(j+1)*S : ℕ)) : ℤ) ≤ lim.word := hWo _ (by nlinarith)
    have hv : (((out+j*S : ℕ) : ℤ) + (S : ℤ)) = ((out+(j+1)*S : ℕ) : ℤ) := by push_cast; ring
    refine IEnds.set (by
      simp only [Expr.Safe, Expr.val, Op.eval, c6, c0, hv]
      refine ⟨trivial, trivial, ?_⟩
      rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact hb) (reads_reg rfl)
      (by simp [Expr.cost]) ?_
    refine ⟨c5, ?_⟩
    have e6 : (Expr.val σ' (v 6 +' v 0)) = ((out+(j+1)*S : ℕ) : ℤ) := by
      simp only [Expr.val, Op.eval, c6, c0, hv]
    have hsc : (j+1)*S = j*S+S := Nat.succ_mul _ _
    refine ⟨by simp [c0], by simp [c1], by simp [c2], by simp [c3], by simp [c4],
      by simp [Expr.val, Op.eval, c6, c0]; push_cast; ring, ?_, hlive.trans s2, ?_, ?_⟩
    · refine SameOn.then hsame s1 (fun y hy => ⟨⟨?_, hy.2⟩, ⟨?_, hy.2⟩⟩)
      · rcases hy.1 with h | h
        · exact Or.inl h
        · exact Or.inr (by omega)
      · rcases hy.1 with h | h
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
    · exact h2q3gk6_span_step (fun i a b => s2 (hspan i a b)) s3
    · intro τ hτ i hi
      by_cases hτj : τ < j
      · have hlt : τ*S+i < j*S := by
          have := Nat.mul_le_mul_right S (Nat.succ_le_of_lt hτj)
          rw [Nat.succ_mul] at this; omega
        have hjw : out+(j+1)*S ≤ w := by omega
        have := s1 (out+τ*S+i) ⟨Or.inl (by omega), Or.inl (by omega)⟩
        rw [this]; exact hrows τ hτj i hi
      · obtain rfl : τ = j := by omega
        exact s4 i hi
  · intro σ r hc ⟨a0,a1,a2,a3,a4,a6,hsame,hlive,hspan,hrows⟩
    exact ⟨hsame, hlive, hspan, hrows⟩
  · rintro j σ r hj hc ⟨a0,a1,a2,a3,a4,a6,hsame,hlive,hspan,hrows⟩
    refine ⟨by simp [Expr.Safe], by simp [Expr.val, a2], reads_reg rfl⟩
  · simp only [Expr.cost, h2q3gRowsTime]
    rw [← hRT]
    have : T * (1 + (cr * RT + 20) + 7) + 1 + 5 + 2 ≤ (cr+40)*((T+1)*(RT+1)) := by nlinarith [Nat.zero_le (T*RT*cr), Nat.zero_le (T*RT), Nat.zero_le RT, Nat.zero_le T, Nat.zero_le cr, Nat.zero_le (T*cr), Nat.zero_le (RT*cr)]
    exact Nat.le_sub_of_add_le this

end

def h2q3gk6Part (cr : ℕ) : H2Q3GPart 1 (fun A _ => A.rows) (fun A P => H2Q3GRowSpec cr A P)
    (H2Q3GRowsSpec (cr+40)) where
  lib A := [h2q3gk6Body A.row]
  len := 1
  hlen _ := rfl
  ent := ![0]
  spec := by
    intro A P base hown hinst hrow lim d S F T out w μ live hS hd hF hT hW h1 h2
    have hA : A.rows = base := by simpa using hown 0
    have hP : P[A.rows]? = some (h2q3gk6Body A.row) := by
      rw [hA]; simpa using hinst 0 (by simp)
    exact IMeets.of_body hP (h2q3gk6_iends cr A hrow S F T out w μ live hS hd hF hT hW h1 h2)

/-- (G6, S) -/
theorem h2q3g_p6_rows_done : type_of% @h2q3g_p6_rows := fun cr => ⟨cr+40, ⟨h2q3gk6Part cr⟩⟩

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomKShare` -/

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

/-- The set-up of `share`: clamp `f`, `X+1`, the two logarithms. -/
def h2q3gk2Pre : Stmt :=
  .ite (v 1 <' v 2) (.set 2 (v 1)) .skip ;;
  slStmt [.set 3 (v 0 +' k 1)] ;; h2q3gkLog 4 5 3 ;;
  .ite (v 1 <' k 2) .skip (h2q3gkLog 6 7 1)

/-- `share(X,F,f)`: frame `[X,F,f]`. -/
def h2q3gk2Body (dv : ℕ) : Stmt :=
  h2q3gk2Pre ;; .while (k 1 <' v 1) (h2q3gk2Round dv)

/-- The `log F` register of the loop. -/
def h2q3gkMF (F : ℕ) : ℕ := if 2 ≤ F then Nat.log 2 F else 0

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The state before the loop. -/
structure H2q3gkPre (X F f : ℕ) (μ : ℕ → ℤ) (live : Set ℤ) (s : SlSt) : Prop where
  m : s.μ = μ
  r : s.r = live
  r0 : s.ρ 0 = X
  r1 : s.ρ 1 = F
  r2 : s.ρ 2 = min f F
  r5 : s.ρ 5 = Nat.log 2 (X+1)
  r7 : s.ρ 7 = h2q3gkMF F

theorem h2q3gk2_pre (X F f : ℕ) (μ : ℕ → ℤ) (live : Set ℤ) (hS : Std lim)
    (hw : ((8*(X+1)*(F+1) : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d h2q3gk2Pre ⟨frame [(X : ℤ),(F : ℤ),(f : ℤ)], μ⟩ live
      (20*Nat.log 2 (X+1)+20*h2q3gkMF F+200)
      fun σ' r' => ∃ s : SlSt, σ' = s.σ ∧ r' = live ∧ H2q3gkPre X F f μ live s := by
  have h100 := hS.const_le
  have hB1 : ((2*(X+1)+2 : ℕ) : ℤ) ≤ lim.word := le_trans (by
    exact_mod_cast (by nlinarith [Nat.zero_le X, Nat.zero_le F] : 2*(X+1)+2 ≤ 8*(X+1)*(F+1))) hw
  have hB2 : ((2*F+2 : ℕ) : ℤ) ≤ lim.word := le_trans (by
    exact_mod_cast (by nlinarith [Nat.zero_le X, Nat.zero_le F] : 2*F+2 ≤ 8*(X+1)*(F+1))) hw
  have hXw : ((X+1 : ℕ) : ℤ) ≤ lim.word := le_trans (by
    exact_mod_cast (by nlinarith [Nat.zero_le X, Nat.zero_le F] : X+1 ≤ 8*(X+1)*(F+1))) hw
  set s0 : SlSt := ⟨fun x => if x = 0 then X else if x = 1 then F else if x = 2 then min f F else 0,
    μ, live⟩ with hs0
  have hfr : ∀ g : ℕ, (⟨frame [(X : ℤ),(F : ℤ),(g : ℤ)], μ⟩ : State) =
      ⟨fun x => ((if x = 0 then X else if x = 1 then F else if x = 2 then g else 0 : ℕ) : ℤ), μ⟩ := by
    intro g
    simp only [State.mk.injEq, and_true]
    funext x
    rcases x with _ | _ | _ | x <;> simp [frame]
  have hcc : Cond.cost (v 1 <' v 2) = 3 := by simp [Cond.cost, Expr.cost]
  have hcc2 : Cond.cost (v 1 <' k 2) = 3 := by simp [Cond.cost, Expr.cost]
  -- clamp
  have hA : IEnds lim P d (.ite (v 1 <' v 2) (.set 2 (v 1)) .skip)
      ⟨frame [(X : ℤ),(F : ℤ),(f : ℤ)], μ⟩ live 10 fun σ' r' => σ' = s0.σ ∧ r' = live := by
    refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
      (by omega)
    · intro hc
      have hc' : F < f := by
        simp [Cond.Holds, Expr.val, frame] at hc; exact_mod_cast hc
      refine IEnds.set (by simp [Expr.Safe]) (reads_reg rfl) (by simp [Expr.cost]) ?_
      refine ⟨?_, rfl⟩
      rw [hfr]
      simp only [SlSt.σ, hs0, State.mk.injEq, and_true]
      funext x
      rcases x with _ | _ | _ | x <;> simp [frame, Function.update_apply, Expr.val, hc'.le]
    · intro hc
      have hc' : f ≤ F := by
        by_contra h; apply hc
        simp [Cond.Holds, Expr.val, frame]; exact_mod_cast (by omega : F < f)
      refine IEnds.skip ⟨?_, rfl⟩
      rw [hfr]
      simp only [SlSt.σ, hs0, State.mk.injEq, and_true]
      funext x
      rcases x with _ | _ | _ | x <;> simp [Nat.min_eq_left hc']
  -- X+1
  have hB : ((8*(X+1)*(F+1) : ℕ) : ℤ) ≤ lim.word := hw
  have hok1 : slOk (fun _ _ => 0) (fun _ _ => 0) lim P d (8*(X+1)*(F+1)) [.set 3 (v 0 +' k 1)] s0 := by
    simp [slOk, Sl.ok, slRok, slEv, hs0, Sl.step]
    refine ⟨by nlinarith [Nat.zero_le X, Nat.zero_le F], by nlinarith [Nat.zero_le X, Nat.zero_le F]⟩
  have hB1' := slIEnds (lim := lim) (P := P) (d := d) (fun _ _ => 0) (fun _ _ => 0) hB _ s0 hok1
  set s1 := slRun (fun _ _ => 0) [.set 3 (v 0 +' k 1)] s0 with hs1
  have t1 : s1.ρ 3 = X+1 := by simp [hs1, slRun, Sl.step, slEv, hs0]
  have hlog1 := h2q3gkLog_iends (P := P) (d := d) s1 (pw := 4) (lg := 5) (t := 3) (N := X+1)
    (by omega) (by omega) (by omega) t1 (by omega) hB1
  set s2 := h2q3gkLogSt s1 4 5 (X+1) with hs2
  have f2 : ∀ x, x ≠ 4 → x ≠ 5 → s2.ρ x = s1.ρ x := by
    intro x h4 h5; simp [hs2, h2q3gkLogSt, Function.update_apply, h4, h5]
  have f5 : s2.ρ 5 = Nat.log 2 (X+1) := by simp [hs2, h2q3gkLogSt]
  have g0 : ∀ x, x ≠ 3 → s1.ρ x = s0.ρ x := by
    intro x h3; simp [hs1, slRun, Sl.step, slEv, Function.update_apply, h3]
  have m2 : s2.μ = μ := by simp [hs2, h2q3gkLogSt, hs1, slRun, Sl.step, hs0]
  have r2 : s2.r = live := by simp [hs2, h2q3gkLogSt, hs1, slRun, Sl.step, hs0]
  have a0 : s2.ρ 0 = X := by rw [f2 0 (by omega) (by omega), g0 0 (by omega)]; simp [hs0]
  have a1 : s2.ρ 1 = F := by rw [f2 1 (by omega) (by omega), g0 1 (by omega)]; simp [hs0]
  have a2 : s2.ρ 2 = min f F := by rw [f2 2 (by omega) (by omega), g0 2 (by omega)]; simp [hs0]
  have a7 : s2.ρ 7 = 0 := by rw [f2 7 (by omega) (by omega), g0 7 (by omega)]; simp [hs0]
  have hD : IEnds lim P d (.ite (v 1 <' k 2) .skip (h2q3gkLog 6 7 1)) s2.σ s2.r
      (20*h2q3gkMF F+80) fun σ' r' => ∃ s : SlSt, σ' = s.σ ∧ r' = live ∧ H2q3gkPre X F f μ live s := by
    refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]; linarith) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_ (by omega)
    · intro hc
      have hF : F < 2 := by
        have : s2.σ.loc 1 < 2 := by simpa [Cond.Holds, Expr.val] using hc
        simp only [SlSt.σ_loc, a1] at this; exact_mod_cast this
      refine IEnds.skip ⟨s2, rfl, by rw [← r2], ⟨m2, r2, a0, a1, a2, f5, ?_⟩⟩
      simp [a7, h2q3gkMF, show ¬ 2 ≤ F by omega]
    · intro hc
      have hF : 2 ≤ F := by
        by_contra h; apply hc
        simp only [Cond.Holds, Expr.val, SlSt.σ_loc, a1]; exact_mod_cast (by omega : F < 2)
      have hl := h2q3gkLog_iends (P := P) (d := d) s2 (pw := 6) (lg := 7) (t := 1) (N := F)
        (by omega) (by omega) (by omega) a1 (by omega) hB2
      refine hl.mono (by simp [Cond.cost, h2q3gkMF, hF, hcc2]) ?_
      rintro σ' r' ⟨rfl, rfl⟩
      refine ⟨_, rfl, r2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [h2q3gkLogSt, Function.update_apply, m2, r2, a0, a1, a2, f5, h2q3gkMF, hF]
  unfold h2q3gk2Pre
  refine IEnds.seq 10 hA ?_ (by omega)
  rintro σ' r' ⟨hσ, hr⟩
  subst hσ
  rw [hr]
  refine IEnds.seq 20 (hB1'.mono (by simp [slCost, Sl.cost, Expr.cost]) (fun _ _ h => h)) ?_ (by omega)
  rintro σ' r' ⟨rfl, rfl⟩
  refine IEnds.seq (20*Nat.log 2 (X+1)+60) hlog1 ?_ (by omega)
  rintro σ' r' ⟨rfl, rfl⟩
  refine hD.mono ?_ (fun _ _ h => h)
  simp [slCost, Sl.cost, Expr.cost] at *
  omega

/-- The loop invariant. -/
def H2q3gkInv (X F f : ℕ) (μ : ℕ → ℤ) (live : Set ℤ) (n0 i : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  ∃ s : SlSt, σ = s.σ ∧ r = live ∧ s.μ = μ ∧ s.r = live ∧ s.ρ 5 = Nat.log 2 (X+1) ∧
    s.ρ 7 = h2q3gkMF F ∧ s.ρ 2 ≤ s.ρ 1 ∧ s.ρ 1 ≤ F ∧ s.ρ 0 ≤ X ∧
    propShare (s.ρ 0) (s.ρ 1) (s.ρ 2) = propShare X F f ∧ h2q3gShSteps (s.ρ 1) (s.ρ 2) + i = n0

theorem h2q3gShNext_snd (X F f : ℕ) : (h2q3gShNext X F f).2 = (h2q3gShNext 0 F f).2 := by
  unfold h2q3gShNext; split_ifs <;> rfl

set_option maxHeartbeats 1000000 in
theorem h2q3gk2_loop {dv : ℕ} (X F f : ℕ) (μ : ℕ → ℤ) (live : Set ℤ) (hS : Std lim)
    (hdv : P[dv]? = some h2q3sDivBody) (hd : d < lim.depth)
    (hw : ((8*(X+1)*(F+1) : ℕ) : ℤ) ≤ lim.word) (σ0 : State) (n0 : ℕ)
    (h0 : H2q3gkInv X F f μ live n0 0 σ0 live) :
    IEnds lim P d (.while (k 1 <' v 1) (h2q3gk2Round dv)) σ0 live
      (n0*(3+1+(40*(h2q3gkMF F+1)+40*(Nat.log 2 (X+1)+1)+50))+4)
      fun σ' r' => σ'.loc 0 = (propShare X F f : ℤ) ∧ σ'.mem = μ ∧ r' = live := by
  have h100 := hS.const_le
  have hcc : Cond.cost (k 1 <' v 1) = 3 := by simp [Cond.cost, Expr.cost]
  set B := 8*(X+1)*(F+1) with hBdef
  have hFB : F ≤ B := by nlinarith [Nat.zero_le X, Nat.zero_le F]
  have hXB : X+1 ≤ B := by nlinarith [Nat.zero_le X, Nat.zero_le F]
  have hXY : 2^Nat.log 2 (X+1) ≤ X+1 := Nat.pow_log_le_self 2 (by omega)
  have hXY' : X+1 < 2^(Nat.log 2 (X+1)+1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hYle : Nat.log 2 (X+1) ≤ X+1 := Nat.log_le_self 2 _
  refine (IEnds.while (lim := lim) (P := P) (d := d) (c := k 1 <' v 1) (s := h2q3gk2Round dv)
    (σ := σ0) (r := live) (Q := fun σ' r' => σ'.loc 0 = (propShare X F f : ℤ) ∧ σ'.mem = μ ∧ r' = live)
    (H2q3gkInv X F f μ live n0) n0 (40*(h2q3gkMF F+1)+40*(Nat.log 2 (X+1)+1)+50) h0 ?_ ?_).mono
    (by rw [hcc]) (fun _ _ h => h)
  · rintro i σ r hi ⟨s, rfl, rfl, hm, hr, h5, h7, hf, hF1, hX, hps, hst⟩
    subst hr
    have hF2 : 2 ≤ s.ρ 1 := by
      by_contra hlt
      rw [h2q3gShSteps_le_one (by omega)] at hst; omega
    have hF2' : 2 ≤ F := by omega
    have hmF : h2q3gkMF F = Nat.log 2 F := by simp [h2q3gkMF, hF2']
    have hFl : 2^Nat.log 2 F ≤ F := Nat.pow_log_le_self 2 (by omega)
    have hFl' : F < 2^(Nat.log 2 F+1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have hLF : Nat.log 2 F ≤ F := Nat.log_le_self 2 _
    have hcond : (k 1 <' v 1).Safe lim s.σ := by simp [Cond.Safe, Expr.Safe]; linarith
    refine ⟨hcond, ?_, ⟨reads_reg rfl, reads_reg rfl⟩, ?_⟩
    · simp only [Cond.Holds, Expr.val, SlSt.σ_loc]; exact_mod_cast hF2
    · rw [hmF] at h7
      have hB' : (B : ℤ) ≤ lim.word := hw
      have key := h2q3gk2_round (d := d) (dv := dv) (B := B) s hS hdv hd hB' hF2
        (by rw [h7]; rw [pow_succ] at hFl'; omega) (by rw [h5]; omega)
        (by rw [h7]; nlinarith) (by
          rw [h5]; have := Nat.mul_le_mul hF1 hXY; nlinarith [Nat.zero_le X, Nat.zero_le F])
        (by have := Nat.mul_le_mul hX hF1; nlinarith [Nat.zero_le X, Nat.zero_le F])
        (by rw [h7]; omega) (by rw [h5]; omega) (by omega) (by omega) hf (by omega)
      refine key.mono ?_ ?_
      · rw [h7, h5, hmF]
      rintro σ' r' ⟨s', rfl, rfl, hm', hr', e5, e7, e0, e1, e2⟩
      have hq : s.ρ 0*(s.ρ 1/2)/s.ρ 1 ≤ s.ρ 0 := by
        apply Nat.div_le_of_le_mul
        calc s.ρ 0*(s.ρ 1/2) ≤ s.ρ 0*s.ρ 1 := Nat.mul_le_mul_left _ (Nat.div_le_self _ _)
          _ = s.ρ 1*s.ρ 0 := Nat.mul_comm _ _
      have hh : s.ρ 1/2 ≤ s.ρ 1 := Nat.div_le_self _ _
      have hnx : (h2q3gShNext (s.ρ 0) (s.ρ 1) (s.ρ 2)).2.2 ≤ (h2q3gShNext (s.ρ 0) (s.ρ 1) (s.ρ 2)).2.1 ∧
          (h2q3gShNext (s.ρ 0) (s.ρ 1) (s.ρ 2)).2.1 ≤ s.ρ 1 ∧
          (h2q3gShNext (s.ρ 0) (s.ρ 1) (s.ρ 2)).1 ≤ s.ρ 0 := by
        unfold h2q3gShNext
        by_cases hlt : s.ρ 2 < s.ρ 1/2 <;> simp [hlt] <;> omega
      have hpn : propShare (h2q3gShNext (s.ρ 0) (s.ρ 1) (s.ρ 2)).1
          (h2q3gShNext (s.ρ 0) (s.ρ 1) (s.ρ 2)).2.1 (h2q3gShNext (s.ρ 0) (s.ρ 1) (s.ρ 2)).2.2 =
          propShare (s.ρ 0) (s.ρ 1) (s.ρ 2) := by
        rw [propShare_ge_two hF2]; unfold h2q3gShNext; split_ifs <;> rfl
      have hsn := h2q3gShSteps_ge_two (F := s.ρ 1) (f := s.ρ 2) hF2
      have hNx := h2q3gShNext_snd (s.ρ 0) (s.ρ 1) (s.ρ 2)
      rw [← hNx] at hsn
      refine ⟨s', rfl, rfl, hm'.trans hm, hr', e5.trans h5, by rw [e7, h7, hmF], ?_, ?_, ?_, ?_, ?_⟩
      · rw [e2, e1]; exact hnx.1
      · rw [e1]; exact hnx.2.1.trans hF1
      · rw [e0]; exact hnx.2.2.trans hX
      · rw [e0, e1, e2, hpn, hps]
      · rw [e1, e2]; omega
  · rintro σ r ⟨s, rfl, rfl, hm, hr, h5, h7, hf, hF1, hX, hps, hst⟩
    subst hr
    have hF2 : s.ρ 1 ≤ 1 := by
      by_contra hlt
      have := h2q3gShSteps_ge_two (F := s.ρ 1) (f := s.ρ 2) (by omega)
      omega
    refine ⟨by simp [Cond.Safe, Expr.Safe]; linarith, ?_, ⟨reads_reg rfl, reads_reg rfl⟩, ?_, ?_, ?_⟩
    · simp only [Cond.Holds, Expr.val, SlSt.σ_loc]; exact_mod_cast (by omega : ¬ 1 < s.ρ 1)
    · rw [← hps, propShare_le_one hF2]; rfl
    · exact hm
    · rfl

theorem h2q3gk2_time (X F n0 : ℕ) (h1 : F < 2 → n0 = 0)
    (h2 : 2 ≤ F → n0 ≤ Nat.log 2 F+1) :
    (20*Nat.log 2 (X+1)+20*h2q3gkMF F+200) +
      (n0*(3+1+(40*(h2q3gkMF F+1)+40*(Nat.log 2 (X+1)+1)+50))+4) ≤ 1000*h2q3gDivTime X F := by
  unfold h2q3gDivTime
  set Y := Nat.log 2 (X+1) with hY
  by_cases hF : F < 2
  · rw [h1 hF]; simp [h2q3gkMF, show ¬ 2 ≤ F by omega]
    nlinarith [Nat.zero_le F, Nat.zero_le Y]
  · have hF2 : 2 ≤ F := by omega
    have hmF : h2q3gkMF F = Nat.log 2 F := by simp [h2q3gkMF, hF2]
    rw [hmF]
    have hn := h2 hF2
    have hsq := h2q3gLog_sq F (by omega)
    have hlt : Nat.log 2 F < 2^Nat.log 2 F := Nat.lt_two_pow_self
    have hpow : 2^Nat.log 2 F ≤ F := Nat.pow_log_le_self 2 (by omega)
    set L := Nat.log 2 F
    have hLF : L+1 ≤ F := by omega
    have hA : n0*(3+1+(40*(L+1)+40*(Y+1)+50)) ≤ (L+1)*(40*L+40*Y+134) := by
      apply Nat.mul_le_mul (by omega) (by omega)
    have hB : (L+1)*(40*L+40*Y+134) ≤ 160*F+40*(F*Y)+134*F := by
      have e : (L+1)*(40*L+40*Y+134) = 40*((L+1)*(L+1)) + 40*((L+1)*Y) + 94*(L+1) := by ring
      have h3 : (L+1)*Y ≤ F*Y := Nat.mul_le_mul_right _ hLF
      omega
    nlinarith [Nat.zero_le Y, Nat.zero_le (F*Y)]

/-- `share`: the body. -/
theorem h2q3gk2_iends {dv : ℕ} (hdv : P[dv]? = some h2q3sDivBody) (hS : Std lim)
    (hd : d < lim.depth) (X F f : ℕ) (μ : ℕ → ℤ) (live : Set ℤ)
    (hw : ((8*(X+1)*(F+1) : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (h2q3gk2Body dv) ⟨frame [(X : ℤ),(F : ℤ),(f : ℤ)], μ⟩ live
      (1000*h2q3gDivTime X F)
      fun σ' r' => σ'.loc 0 = (propShare X F f : ℤ) ∧ σ'.mem = μ ∧ r' = live := by
  have hpre := h2q3gk2_pre (d := d) (P := P) X F f μ live hS hw
  unfold h2q3gk2Body
  have hT := h2q3gk2_time X F (h2q3gShSteps F (min f F))
    (fun h => h2q3gShSteps_le_one (by omega))
    (fun h => h2q3gShSteps_le _ F _ (by
      have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) F
      omega))
  refine IEnds.seq (20*Nat.log 2 (X+1)+20*h2q3gkMF F+200) hpre ?_ (by omega)
  rintro σ' r' ⟨s, rfl, rfl, hP⟩
  refine (h2q3gk2_loop (d := d) (P := P) (dv := dv) X F f μ r' hS hdv hd hw s.σ
    (h2q3gShSteps F (min f F)) ?_).mono (by omega) (fun _ _ h => h)
  refine ⟨s, rfl, ?_, hP.m, hP.r, hP.r5, hP.r7, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rw [hP.r2, hP.r1]; exact Nat.min_le_right _ _
  · rw [hP.r1]
  · rw [hP.r0]
  · rw [hP.r0, hP.r1, hP.r2]; exact (propShare_clamp F X f).symm
  · rw [hP.r1, hP.r2]; rfl

end

def h2q3gk2Part : H2Q3GPart 1 (fun A _ => A.share) (fun A P => H2Q3GDivSpec A P)
    (H2Q3GShareSpec 1000) where
  lib A := [h2q3gk2Body A.div]
  len := 1
  hlen _ := rfl
  ent := ![0]
  spec := by
    intro A P base hown hinst hdiv lim d X F f μ live hS hd hw
    have hA : A.share = base := by simpa using hown 0
    have hP : P[A.share]? = some (h2q3gk2Body A.div) := by
      rw [hA]; simpa using hinst 0 (by simp)
    exact IMeets.of_body hP ((h2q3gk2_iends hdiv hS (by omega) X F f μ live hw).mono le_rfl
      (fun σ' r' h => h))

/-- (G2, M) -/
theorem h2q3g_p2_share_done : type_of% @h2q3g_p2_share := ⟨1000, ⟨h2q3gk2Part⟩⟩

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomKTcount` -/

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

/-- The leaf of `tcount` (`F ≤ 1`): `0` for `F = 0`, `min B 1` for `F = 1`. -/
def h2q3gk3Leaf : Stmt :=
  .ite (v 1 <' k 1) (.set 0 (k 0)) (.ite (v 2 <' k 1) (.set 0 (k 0)) (.set 0 (k 1)))

/-- The blocks of the recursion step. -/
def h2q3gk3L2 (dv : ℕ) : List Sl := [.call dv [v 1, k 2, v 5] 6, .set 7 (v 0 +' k 1)]

def h2q3gk3L4 (dv tc : ℕ) : List Sl := [.set 10 (v 0 *' v 6), .call dv [v 10, v 1, v 9] 11, .set 12 (v 0 -' v 11),
    .call tc [v 11, v 6, v 2] 13, .set 14 (v 1 -' v 6), .call tc [v 12, v 14, v 2] 15,
    .set 16 (v 0)]

def h2q3gk3L7 : List Sl := [.set 17 (v 16 *' v 13), .set 17 (v 17 *' v 15)]

/-- The recursion step. Registers `0 S, 1 F, 2 B, 4-5 log F, 6 h, 7 S+1, 8-9 log(S+1), 10 S*h,
11 w, 12 S-w, 13 a, 14 F-h, 15 b, 16 M', 17 product`. -/
def h2q3gk3Big (dv tc : ℕ) : Stmt :=
  h2q3gkLog 4 5 1 ;;
  slStmt (h2q3gk3L2 dv) ;;
  h2q3gkLog 8 9 7 ;;
  slStmt (h2q3gk3L4 dv tc) ;;
  .ite (v 16 <' k 1) (.set 16 (k 1)) (.set 16 (v 16)) ;;
  .ite (v 2 <' v 16) (.set 16 (v 2)) (.set 16 (v 16)) ;;
  slStmt h2q3gk3L7 ;;
  .ite (v 2 <' v 17) (.set 0 (v 2)) (.set 0 (v 17))

/-- `tcount(S,F,B)`: frame `[S,F,B]`. -/
def h2q3gk3Body (dv tc : ℕ) : Stmt :=
  .ite (v 1 <' k 2) h2q3gk3Leaf (h2q3gk3Big dv tc)

/-- The call oracle. -/
def h2q3gk3O (dv tc : ℕ) (p : ℕ) (vals : List ℕ) : ℕ :=
  if p = dv then vals.getD 0 0 / vals.getD 1 0
  else if p = tc then min (vals.getD 2 0) (h2q3gTc (vals.getD 0 0) (vals.getD 1 0)) else 0

def h2q3gk3T (dv tc : ℕ) (p : ℕ) (vals : List ℕ) : ℕ :=
  if p = dv then 40*(vals.getD 2 0+1)
  else if p = tc then h2q3gkV (Nat.log 2 (vals.getD 0 0+1)) (vals.getD 1 0) else 0

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3gk3_leaf (S F B : ℕ) (μ : ℕ → ℤ) (live : Set ℤ) (hS : Std lim) (hF : F < 2) :
    IEnds lim P d h2q3gk3Leaf ⟨frame [(S : ℤ),(F : ℤ),(B : ℤ)], μ⟩ live 20
      fun σ' r' => σ'.loc 0 = ((min B (h2q3gTc S F) : ℕ) : ℤ) ∧ σ'.mem = μ ∧ r' = live := by
  have h100 := hS.const_le
  have c1 : Cond.cost (v 1 <' k 1) = 3 := by simp [Cond.cost, Expr.cost]
  have c2 : Cond.cost (v 2 <' k 1) = 3 := by simp [Cond.cost, Expr.cost]
  unfold h2q3gk3Leaf
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]; linarith) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
    (by omega)
  · intro hc
    have hF0 : F = 0 := by
      simp [Cond.Holds, Expr.val, frame] at hc; omega
    subst hF0
    refine IEnds.set (by simp [Expr.Safe]; linarith) (reads_reg rfl) (by simp [Expr.cost]) ?_
    simp [h2q3gTc_zero]
  · intro hc
    have hF1 : F = 1 := by
      by_contra h; apply hc
      simp [Cond.Holds, Expr.val, frame]; omega
    subst hF1
    refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, frame]; linarith) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
      (by omega)
    · intro hc2
      have hB0 : B = 0 := by
        simp [Cond.Holds, Expr.val, frame] at hc2; omega
      subst hB0
      refine IEnds.set (by simp [Expr.Safe]; linarith) (reads_reg rfl) (by simp [Expr.cost]) ?_
      simp [h2q3gTc_one]
    · intro hc2
      have hB1 : 1 ≤ B := by
        by_contra h; apply hc2
        simp [Cond.Holds, Expr.val, frame]; omega
      refine IEnds.set (by simp [Expr.Safe]; linarith) (reads_reg rfl) (by simp [Expr.cost]) ?_
      simp [h2q3gTc_one, Nat.min_eq_right hB1]

theorem h2q3gk3_ite_min (s : SlSt) (a b c : ℕ) (hS : Std lim) :
    IEnds lim P d (.ite (v b <' v c) (.set a (v b)) (.set a (v c))) s.σ s.r 10
      fun σ' r' => σ' = (⟨Function.update s.ρ a (min (s.ρ b) (s.ρ c)), s.μ, s.r⟩ : SlSt).σ ∧
        r' = s.r := by
  have hc : Cond.cost (v b <' v c) = 3 := by simp [Cond.cost, Expr.cost]
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_ (by omega)
  · intro h
    have h' : s.ρ b < s.ρ c := by
      simp only [Cond.Holds, Expr.val, SlSt.σ_loc] at h; exact_mod_cast h
    refine IEnds.set (by simp [Expr.Safe]) (reads_reg rfl) (by simp [Expr.cost]) ?_
    refine ⟨?_, rfl⟩
    simp only [SlSt.σ, State.mk.injEq, and_true, Expr.val]
    funext y
    by_cases hy : y = a
    · subst hy; simp [Function.update_apply, h'.le]
    · simp [Function.update_apply, hy]
  · intro h
    have h' : s.ρ c ≤ s.ρ b := by
      by_contra h2; apply h
      simp only [Cond.Holds, Expr.val, SlSt.σ_loc]; exact_mod_cast (by omega : s.ρ b < s.ρ c)
    refine IEnds.set (by simp [Expr.Safe]) (reads_reg rfl) (by simp [Expr.cost]) ?_
    refine ⟨?_, rfl⟩
    simp only [SlSt.σ, State.mk.injEq, and_true, Expr.val]
    funext y
    by_cases hy : y = a
    · subst hy; simp [Function.update_apply, h']
    · simp [Function.update_apply, hy]

theorem h2q3gk3_ite_max1 (s : SlSt) (a : ℕ) (hS : Std lim) :
    IEnds lim P d (.ite (v a <' k 1) (.set a (k 1)) (.set a (v a))) s.σ s.r 10
      fun σ' r' => σ' = (⟨Function.update s.ρ a (max 1 (s.ρ a)), s.μ, s.r⟩ : SlSt).σ ∧
        r' = s.r := by
  have h100 := hS.const_le
  have hc : Cond.cost (v a <' k 1) = 3 := by simp [Cond.cost, Expr.cost]
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]; linarith) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
    (by omega)
  · intro h
    have h' : s.ρ a < 1 := by
      simp only [Cond.Holds, Expr.val, SlSt.σ_loc] at h; exact_mod_cast h
    refine IEnds.set (by simp [Expr.Safe]; linarith) (reads_reg rfl) (by simp [Expr.cost]) ?_
    refine ⟨?_, rfl⟩
    simp only [SlSt.σ, State.mk.injEq, and_true, Expr.val]
    funext y
    by_cases hy : y = a
    · subst hy; simp [Function.update_apply]; omega
    · simp [Function.update_apply, hy]
  · intro h
    have h' : 1 ≤ s.ρ a := by
      by_contra h2; apply h
      simp only [Cond.Holds, Expr.val, SlSt.σ_loc]; exact_mod_cast (by omega : s.ρ a < 1)
    refine IEnds.set (by simp [Expr.Safe]) (reads_reg rfl) (by simp [Expr.cost]) ?_
    refine ⟨?_, rfl⟩
    simp only [SlSt.σ, State.mk.injEq, and_true, Expr.val]
    funext y
    by_cases hy : y = a
    · subst hy; simp [Function.update_apply]; omega
    · simp [Function.update_apply, hy]

/-- The inductive hypothesis: `tcount` on smaller `F`. -/
def H3IH (lim : Limits) (P : Program) (tc F : ℕ) : Prop :=
  ∀ F' < F, ∀ (S' B' d' : ℕ) (μ' : ℕ → ℤ) (live' : Set ℤ), d'+4+F' ≤ lim.depth →
    (((B'+1)^3+8*(S'+1)*(F'+1) : ℕ) : ℤ) ≤ lim.word →
    IMeets lim P tc d' [(S' : ℤ),(F' : ℤ),(B' : ℤ)] μ' live' (h2q3gkV (Nat.log 2 (S'+1)) F')
      fun ret μ'' r'' => ret = ((min B' (h2q3gTc S' F') : ℕ) : ℤ) ∧ μ'' = μ' ∧ r'' = live'

theorem h2q3gk3_blk2 {dv tc Bw : ℕ} (s : SlSt) (hS : Std lim) (hdv : P[dv]? = some h2q3sDivBody)
    (hd : d < lim.depth) (hB : (Bw : ℤ) ≤ lim.word) (hF2 : 2 ≤ s.ρ 1)
    (hFc : s.ρ 1 < 2*2^(s.ρ 5)) (hW1 : 2*(2*2^(s.ρ 5)) ≤ Bw) (hm5 : s.ρ 5 ≤ Bw)
    (hF : s.ρ 1 ≤ Bw) (hB2 : 2 ≤ Bw) (hS1 : s.ρ 0+1 ≤ Bw) :
    slOk (h2q3gk3O dv tc) (h2q3gk3T dv tc) lim P d Bw (h2q3gk3L2 dv) s := by
  have hw1 : ((2*(2*2^(s.ρ 5)) : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hW1) hB
  have hmw5 : ((s.ρ 5 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hm5) hB
  simp [slOk, Sl.ok, Sl.step, slRok, slEv, h2q3gk3O, h2q3gk3T, h2q3gk3L2, Function.update_apply]
  refine ⟨⟨hB2, hd, ?_⟩, by omega, by omega⟩
  have := h2q3bDiv_imeets (lim := lim) (P := P) (d := d) (pDiv := dv) (N := s.ρ 1) (D := 2)
    (m := s.ρ 5) (μ := s.μ) (r := s.r) hS (by norm_num) hdv hFc hw1 hmw5
  push_cast at this; exact this

theorem h2q3gk3_blk4 {dv tc Bw : ℕ} (hne : tc ≠ dv) (s : SlSt) (hS : Std lim)
    (hdv : P[dv]? = some h2q3sDivBody) (hd : d < lim.depth) (hB : (Bw : ℤ) ≤ lim.word)
    (hF2 : 2 ≤ s.ρ 1) (hh : s.ρ 6 = s.ρ 1/2)
    (hq : s.ρ 0*s.ρ 6 < s.ρ 1*2^(s.ρ 9)) (hW2 : 2*(s.ρ 1*2^(s.ρ 9)) ≤ Bw)
    (hm9 : s.ρ 9 ≤ Bw) (hW3 : s.ρ 0*s.ρ 6 ≤ Bw) (hIH : H3IH lim P tc (s.ρ 1))
    (hdepth : d+4+s.ρ 1 ≤ lim.depth) (hX : s.ρ 0 ≤ Bw) (hF : s.ρ 1 ≤ Bw)
    (hwI : ((Bw : ℕ) : ℤ) ≤ lim.word) (hBw : ∀ S' F', S' ≤ s.ρ 0 → F' ≤ s.ρ 1 →
      (((s.ρ 2+1)^3+8*(S'+1)*(F'+1) : ℕ) : ℤ) ≤ lim.word) :
    slOk (h2q3gk3O dv tc) (h2q3gk3T dv tc) lim P d Bw (h2q3gk3L4 dv tc) s := by
  simp [slOk, Sl.ok, Sl.step, slRok, slEv, h2q3gk3O, h2q3gk3T, h2q3gk3L4, Function.update_apply, hne]
  have hw2 : ((2*(s.ρ 1*2^(s.ρ 9)) : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hW2) hB
  have hmw9 : ((s.ρ 9 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hm9) hB
  have hh1 : 1 ≤ s.ρ 6 := by omega
  have hh2 : s.ρ 6 < s.ρ 1 := by omega
  have hwS : s.ρ 0*s.ρ 6/s.ρ 1 ≤ s.ρ 0 := by
    apply Nat.div_le_of_le_mul
    calc s.ρ 0*s.ρ 6 ≤ s.ρ 0*s.ρ 1 := Nat.mul_le_mul_left _ hh2.le
      _ = s.ρ 1*s.ρ 0 := Nat.mul_comm _ _
  have hd' : d < lim.depth := by omega
  refine ⟨hW3, ⟨hd', ?_⟩, ⟨hwS, le_trans hX (Nat.le_add_right _ _)⟩, ⟨hd', ?_⟩, ⟨hh2.le, le_trans hF (Nat.le_add_right _ _)⟩, hd', ?_⟩
  · have := h2q3bDiv_imeets (lim := lim) (P := P) (d := d) (pDiv := dv) (N := s.ρ 0*s.ρ 6)
      (D := s.ρ 1) (m := s.ρ 9) (μ := s.μ) (r := s.r) hS (by omega) hdv hq hw2 hmw9
    push_cast at this; exact this
  · have := hIH (s.ρ 6) hh2 (s.ρ 0*s.ρ 6/s.ρ 1) (s.ρ 2) (d+1) s.μ s.r (by omega)
      (hBw _ _ hwS hh2.le)
    push_cast at this; exact this
  · have := hIH (s.ρ 1 - s.ρ 6) (by omega) (s.ρ 0 - s.ρ 0*s.ρ 6/s.ρ 1) (s.ρ 2) (d+1) s.μ s.r
      (by omega) (hBw _ _ (Nat.sub_le _ _) (Nat.sub_le _ _))
    push_cast at this; exact this

set_option maxHeartbeats 4000000 in
theorem h2q3gk3_big {dv tc : ℕ} (hne : tc ≠ dv) (hdv : P[dv]? = some h2q3sDivBody)
    (hS : Std lim) (S F B : ℕ) (hd : d+4+F ≤ lim.depth) (hF : 2 ≤ F) (hIH : H3IH lim P tc F)
    (μ : ℕ → ℤ) (live : Set ℤ) (hw : (((B+1)^3+8*(S+1)*(F+1) : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (h2q3gk3Big dv tc) ⟨frame [(S : ℤ),(F : ℤ),(B : ℤ)], μ⟩ live
      (h2q3gkV (Nat.log 2 (S+1)) F - 4)
      fun σ' r' => σ'.loc 0 = ((min B (h2q3gTc S F) : ℕ) : ℤ) ∧ σ'.mem = μ ∧ r' = live := by
  have h100 := hS.const_le
  obtain ⟨Bw, hBw⟩ : ∃ Bw, Bw = (B+1)^3+8*(S+1)*(F+1) := ⟨_, rfl⟩
  rw [← hBw] at hw
  have hXa : F+1 ≤ 8*(S+1)*(F+1) := Nat.le_mul_of_pos_left _ (by omega)
  have hXb : 8*(F+1) ≤ 8*(S+1)*(F+1) := Nat.mul_le_mul_right _ (by omega)
  have hXc : 8*(S+1) ≤ 8*(S+1)*(F+1) := Nat.le_mul_of_pos_right _ (by omega)
  have hFB : F ≤ Bw := by rw [hBw]; clear * - hXa; omega
  have hSB : S+1 ≤ Bw := by rw [hBw]; clear * - hXc; omega
  have hB3 : (B+1)^3 ≤ Bw := by rw [hBw]; omega
  have hBB : B ≤ Bw := by
    have : B ≤ (B+1)^3 := le_trans (Nat.le_succ B) (Nat.le_self_pow (by norm_num) _)
    omega
  have hL1 : 2^Nat.log 2 F ≤ F := Nat.pow_log_le_self 2 (by omega)
  have hL2 : F < 2^(Nat.log 2 F+1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hY1 : 2^Nat.log 2 (S+1) ≤ S+1 := Nat.pow_log_le_self 2 (by omega)
  have hY2 : S+1 < 2^(Nat.log 2 (S+1)+1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hLF : Nat.log 2 F ≤ F := Nat.log_le_self 2 _
  have hYS : Nat.log 2 (S+1) ≤ S+1 := Nat.log_le_self 2 _
  have hwB : (Bw : ℤ) ≤ lim.word := hw
  have hFB2 : 2*F+2 ≤ Bw := by rw [hBw]; clear * - hXb; omega
  have hSB2 : 2*(S+1)+2 ≤ Bw := by rw [hBw]; clear * - hXc; omega
  have h8F : 8*F ≤ Bw := by rw [hBw]; clear * - hXb; omega
  have h8S : 8*(S+1) ≤ Bw := by rw [hBw]; clear * - hXc; omega
  have hw1 : ((2*F+2 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hFB2) hwB
  have hw2 : ((2*(S+1)+2 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hSB2) hwB
  set s0 : SlSt := ⟨fun x => if x = 0 then S else if x = 1 then F else if x = 2 then B else 0, μ,
    live⟩ with hs0
  have hfr : (⟨frame [(S : ℤ),(F : ℤ),(B : ℤ)], μ⟩ : State) = s0.σ := by
    simp only [SlSt.σ, hs0, State.mk.injEq, and_true]
    funext x; rcases x with _ | _ | _ | x <;> simp [frame]
  rw [hfr]
  -- the first logarithm
  have hl1 := h2q3gkLog_iends (P := P) (d := d) s0 (pw := 4) (lg := 5) (t := 1) (N := F)
    (by omega) (by omega) (by omega) (by simp [hs0]) (by omega) hw1
  set s1 := h2q3gkLogSt s0 4 5 F with hs1
  have p1 : ∀ x, x ≠ 4 → x ≠ 5 → s1.ρ x = s0.ρ x := by
    intro x h4 h5; simp [hs1, h2q3gkLogSt, Function.update_apply, h4, h5]
  have a0 : s1.ρ 0 = S := by rw [p1 0 (by omega) (by omega)]; simp [hs0]
  have a1 : s1.ρ 1 = F := by rw [p1 1 (by omega) (by omega)]; simp [hs0]
  have a2 : s1.ρ 2 = B := by rw [p1 2 (by omega) (by omega)]; simp [hs0]
  have a5 : s1.ρ 5 = Nat.log 2 F := by simp [hs1, h2q3gkLogSt]
  have m1 : s1.μ = μ := by simp [hs1, h2q3gkLogSt, hs0]
  have r1 : s1.r = live := by simp [hs1, h2q3gkLogSt, hs0]
  -- block 2
  have hok2 := h2q3gk3_blk2 (d := d) (dv := dv) (tc := tc) (Bw := Bw) s1 hS hdv (by omega) hwB
    (by omega) (by rw [a1, a5]; rw [pow_succ] at hL2; omega)
    (by rw [a5]; omega) (by rw [a5]; omega) (by omega) (by omega)
    (by rw [a0]; omega)
  have h2 := slIEnds (lim := lim) (P := P) (d := d) (h2q3gk3O dv tc) (h2q3gk3T dv tc) hwB _ s1 hok2
  set s2 := slRun (h2q3gk3O dv tc) (h2q3gk3L2 dv) s1 with hs2
  have b0 : s2.ρ 0 = S := by simp [hs2, slRun, Sl.step, slEv, h2q3gk3O, h2q3gk3L2, Function.update_apply, a0]
  have b1 : s2.ρ 1 = F := by simp [hs2, slRun, Sl.step, slEv, h2q3gk3O, h2q3gk3L2, Function.update_apply, a1]
  have b2 : s2.ρ 2 = B := by simp [hs2, slRun, Sl.step, slEv, h2q3gk3O, h2q3gk3L2, Function.update_apply, a2]
  have b6 : s2.ρ 6 = F/2 := by
    simp [hs2, slRun, Sl.step, slEv, h2q3gk3O, h2q3gk3L2, Function.update_apply, a1, a5]
  have b7 : s2.ρ 7 = S+1 := by
    simp [hs2, slRun, Sl.step, slEv, h2q3gk3O, h2q3gk3L2, Function.update_apply, a0]
  have m2 : s2.μ = μ := by simp [hs2, slRun, Sl.step, h2q3gk3L2, m1]
  have r2 : s2.r = live := by simp [hs2, slRun, Sl.step, h2q3gk3L2, r1]
  have hl2 := h2q3gkLog_iends (P := P) (d := d) s2 (pw := 8) (lg := 9) (t := 7) (N := S+1)
    (by omega) (by omega) (by omega) b7 (by omega) hw2
  set s3 := h2q3gkLogSt s2 8 9 (S+1) with hs3
  have p3 : ∀ x, x ≠ 8 → x ≠ 9 → s3.ρ x = s2.ρ x := by
    intro x h4 h5; simp [hs3, h2q3gkLogSt, Function.update_apply, h4, h5]
  have c0 : s3.ρ 0 = S := by rw [p3 0 (by omega) (by omega)]; exact b0
  have c1 : s3.ρ 1 = F := by rw [p3 1 (by omega) (by omega)]; exact b1
  have c2 : s3.ρ 2 = B := by rw [p3 2 (by omega) (by omega)]; exact b2
  have c6 : s3.ρ 6 = F/2 := by rw [p3 6 (by omega) (by omega)]; exact b6
  have c9 : s3.ρ 9 = Nat.log 2 (S+1) := by simp [hs3, h2q3gkLogSt]
  have m3 : s3.μ = μ := by simp [hs3, h2q3gkLogSt, m2]
  have r3 : s3.r = live := by simp [hs3, h2q3gkLogSt, r2]
  have hhF : F/2 < F := by omega
  have hh1 : 1 ≤ F/2 := by omega
  have hq : S*(F/2) < F*2^(Nat.log 2 (S+1)) := by
    have e1 : (F/2)*2 ≤ F := Nat.div_mul_le_self F 2
    have e2 : S*((F/2)*2) ≤ S*F := Nat.mul_le_mul_left _ e1
    have e3 : S < 2*2^(Nat.log 2 (S+1)) := by rw [pow_succ] at hY2; omega
    have e4 : S*F < 2*2^(Nat.log 2 (S+1))*F := Nat.mul_lt_mul_of_pos_right e3 (by omega)
    have e5 : S*((F/2)*2) = (S*(F/2))*2 := by ring
    have e6 : 2*2^(Nat.log 2 (S+1))*F = (F*2^(Nat.log 2 (S+1)))*2 := by ring
    omega
  have hW2 : 2*(F*2^(Nat.log 2 (S+1))) ≤ Bw := by
    have : F*2^(Nat.log 2 (S+1)) ≤ F*(S+1) := Nat.mul_le_mul_left _ hY1
    have e : 8*(S+1)*(F+1) = 8*(F*(S+1)) + 8*(S+1) := by ring
    rw [hBw, e]; clear * - this; omega
  have hW3 : S*(F/2) ≤ Bw := by
    have : S*(F/2) ≤ S*F := Nat.mul_le_mul_left _ (Nat.div_le_self _ _)
    have e : 8*(S+1)*(F+1) = 8*(S*F)+8*S+8*F+8 := by ring
    rw [hBw, e]; clear * - this; omega
  have hBw' : ∀ S' F', S' ≤ s3.ρ 0 → F' ≤ s3.ρ 1 →
      (((s3.ρ 2+1)^3+8*(S'+1)*(F'+1) : ℕ) : ℤ) ≤ lim.word := by
    intro S' F' hS' hF'
    rw [c0] at hS'; rw [c1] at hF'; rw [c2]
    have key : (B+1)^3+8*(S'+1)*(F'+1) ≤ Bw := by
      rw [hBw]
      have h : 8*(S'+1)*(F'+1) ≤ 8*(S+1)*(F+1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 8 (by omega)) (by omega)
      omega
    exact le_trans (by exact_mod_cast key) hwB
  have hok4 := h2q3gk3_blk4 (d := d) (dv := dv) (tc := tc) (Bw := Bw) hne s3 hS hdv (by omega) hwB
    (by omega) (by rw [c6, c1]) (by rw [c0, c6, c9]; exact hq) (by rw [c1, c9]; exact hW2)
    (by rw [c9]; omega) (by rw [c0, c6]; exact hW3) (by rw [c1]; exact hIH) (by rw [c1]; exact hd)
    (by rw [c0]; omega) (by rw [c1]; omega) hwB hBw'
  have h4 := slIEnds (lim := lim) (P := P) (d := d) (h2q3gk3O dv tc) (h2q3gk3T dv tc) hwB _ s3 hok4
  set s4 := slRun (h2q3gk3O dv tc) (h2q3gk3L4 dv tc) s3 with hs4
  have d0 : s4.ρ 0 = S := by
    simp [hs4, slRun, Sl.step, slEv, h2q3gk3O, h2q3gk3L4, hne, Function.update_apply, c0, c1, c6, c9]
  have d2 : s4.ρ 2 = B := by
    simp [hs4, slRun, Sl.step, slEv, h2q3gk3O, h2q3gk3L4, hne, Function.update_apply, c2]
  have d13 : s4.ρ 13 = min B (h2q3gTc (S*(F/2)/F) (F/2)) := by
    simp [hs4, slRun, Sl.step, slEv, h2q3gk3O, h2q3gk3L4, hne, Function.update_apply, c0, c1, c2, c6, c9]
  have d15 : s4.ρ 15 = min B (h2q3gTc (S - S*(F/2)/F) (F - F/2)) := by
    simp [hs4, slRun, Sl.step, slEv, h2q3gk3O, h2q3gk3L4, hne, Function.update_apply, c0, c1, c2, c6, c9]
  have d16 : s4.ρ 16 = S := by
    simp [hs4, slRun, Sl.step, slEv, h2q3gk3O, h2q3gk3L4, hne, Function.update_apply, c0]
  have m4 : s4.μ = μ := by simp [hs4, slRun, Sl.step, h2q3gk3L4, m3]
  have r4 : s4.r = live := by simp [hs4, slRun, Sl.step, h2q3gk3L4, r3]
  have h5 := h2q3gk3_ite_max1 (d := d) (P := P) s4 16 hS
  set s5 : SlSt := ⟨Function.update s4.ρ 16 (max 1 (s4.ρ 16)), s4.μ, s4.r⟩ with hs5
  have h6 := h2q3gk3_ite_min (d := d) (P := P) s5 16 2 16 hS
  set s6 : SlSt := ⟨Function.update s5.ρ 16 (min (s5.ρ 2) (s5.ρ 16)), s5.μ, s5.r⟩ with hs6
  have e16 : s6.ρ 16 = min B (max 1 S) := by
    simp [hs6, hs5, Function.update_apply, d2, d16]
  have e13 : s6.ρ 13 = s4.ρ 13 := by simp [hs6, hs5, Function.update_apply]
  have e15 : s6.ρ 15 = s4.ρ 15 := by simp [hs6, hs5, Function.update_apply]
  have e2 : s6.ρ 2 = B := by simp [hs6, hs5, Function.update_apply, d2]
  have eM : s6.μ = μ := by simp [hs6, hs5, m4]
  have eR : s6.r = live := by simp [hs6, hs5, r4]
  have hT1 : 1 ≤ h2q3gTc (S*(F/2)/F) (F/2) := h2q3gTc_pos _ _ hh1
  have hT2 : 1 ≤ h2q3gTc (S - S*(F/2)/F) (F - F/2) := h2q3gTc_pos _ _ (by omega)
  have hBle : ∀ n, min B n ≤ B := fun n => min_le_left _ _
  have hB2 : B*B*B ≤ Bw := by
    have : B*B*B ≤ (B+1)^3 := calc B*B*B = B^3 := by ring
      _ ≤ (B+1)^3 := Nat.pow_le_pow_left (Nat.le_succ B) 3
    omega
  have hok7 : slOk (h2q3gk3O dv tc) (h2q3gk3T dv tc) lim P d Bw h2q3gk3L7 s6 := by
    have h16 : s6.ρ 16 ≤ B := by rw [e16]; exact hBle _
    have h13 : s6.ρ 13 ≤ B := by rw [e13, d13]; exact hBle _
    have h15 : s6.ρ 15 ≤ B := by rw [e15, d15]; exact hBle _
    have p1 : s6.ρ 16 * s6.ρ 13 ≤ B*B := Nat.mul_le_mul h16 h13
    have p2 : s6.ρ 16 * s6.ρ 13 * s6.ρ 15 ≤ B*B*B := Nat.mul_le_mul p1 h15
    have p3 : B*B ≤ B*B*B ∨ B = 0 := by
      rcases Nat.eq_zero_or_pos B with h | h
      · exact Or.inr h
      · exact Or.inl (Nat.le_mul_of_pos_right _ h)
    simp [slOk, Sl.ok, Sl.step, slRok, slEv, h2q3gk3L7, Function.update_apply]
    refine ⟨?_, le_trans p2 hB2⟩
    have hBB2 : B*B ≤ Bw := by
      rcases p3 with h | h
      · exact le_trans h hB2
      · subst h; simp
    exact le_trans p1 hBB2
  have h7 := slIEnds (lim := lim) (P := P) (d := d) (h2q3gk3O dv tc) (h2q3gk3T dv tc) hwB _ s6 hok7
  set s7 := slRun (h2q3gk3O dv tc) h2q3gk3L7 s6 with hs7
  have f17 : s7.ρ 17 = s6.ρ 16 * s6.ρ 13 * s6.ρ 15 := by
    simp [hs7, slRun, Sl.step, slEv, h2q3gk3L7, Function.update_apply]
  have f2 : s7.ρ 2 = B := by simp [hs7, slRun, Sl.step, slEv, h2q3gk3L7, Function.update_apply, e2]
  have fM : s7.μ = μ := by simp [hs7, slRun, Sl.step, h2q3gk3L7, eM]
  have fR : s7.r = live := by simp [hs7, slRun, Sl.step, h2q3gk3L7, eR]
  have h8 := h2q3gk3_ite_min (d := d) (P := P) s7 0 2 17 hS
  set s8 : SlSt := ⟨Function.update s7.ρ 0 (min (s7.ρ 2) (s7.ρ 17)), s7.μ, s7.r⟩ with hs8
  -- the clocks
  have hwle : S*(F/2)/F ≤ S := by
    apply Nat.div_le_of_le_mul
    calc S*(F/2) ≤ S*F := Nat.mul_le_mul_left _ (Nat.div_le_self _ _)
      _ = F*S := Nat.mul_comm _ _
  have hwle1 : S*(F/2)/F+1 ≤ S+1 := by omega
  have hwle2 : S - S*(F/2)/F+1 ≤ S+1 := by
    generalize S*(F/2)/F = t; omega
  have hm1 := h2q3gkV_mono (Y := Nat.log 2 (S+1)) (Y' := Nat.log 2 (S*(F/2)/F+1))
    (Nat.log_mono_right hwle1) (F/2)
  have hm2 := h2q3gkV_mono (Y := Nat.log 2 (S+1)) (Y' := Nat.log 2 (S - S*(F/2)/F+1))
    (Nat.log_mono_right hwle2) (F - F/2)
  have hVs := h2q3gkV_step (Y := Nat.log 2 (S+1)) hF
  have hcost2 : slCost (h2q3gk3O dv tc) (h2q3gk3T dv tc) (h2q3gk3L2 dv) s1 ≤
      40*(Nat.log 2 F+1)+12 := by
    simp [slCost, Sl.cost, Expr.cost, h2q3gk3T, h2q3gk3L2, Sl.step, slEv, Function.update_apply, a5]
    omega
  have hcost4 : slCost (h2q3gk3O dv tc) (h2q3gk3T dv tc) (h2q3gk3L4 dv tc) s3 ≤
      40*(Nat.log 2 (S+1)+1) + h2q3gkV (Nat.log 2 (S+1)) (F/2) +
        h2q3gkV (Nat.log 2 (S+1)) (F-F/2) + 40 := by
    simp [slCost, Sl.cost, Expr.cost, h2q3gk3T, h2q3gk3L4, Sl.step, slEv, hne, h2q3gk3O,
      Function.update_apply, c0, c1, c2, c6, c9]
    omega
  have hcost7 : slCost (h2q3gk3O dv tc) (h2q3gk3T dv tc) h2q3gk3L7 s6 ≤ 10 := by
    simp [slCost, Sl.cost, Expr.cost, h2q3gk3L7, Sl.step]
  have hTc : h2q3gTc S F = max 1 S * h2q3gTc (S*(F/2)/F) (F/2) *
      h2q3gTc (S - S*(F/2)/F) (F - F/2) := h2q3gTc_ge_two hF
  refine IEnds.seq _ hl1 ?_ (by omega)
  rintro σ' r' ⟨rfl, rfl⟩
  refine IEnds.seq _ h2 ?_ (by omega)
  rintro σ' r' ⟨rfl, rfl⟩
  refine IEnds.seq _ hl2 ?_ (by omega)
  rintro σ' r' ⟨rfl, rfl⟩
  refine IEnds.seq _ h4 ?_ (by omega)
  rintro σ' r' ⟨rfl, rfl⟩
  refine IEnds.seq _ h5 ?_ (by omega)
  rintro σ' r' ⟨rfl, rfl⟩
  refine IEnds.seq _ h6 ?_ (by omega)
  rintro σ' r' ⟨rfl, rfl⟩
  refine IEnds.seq _ h7 ?_ (by omega)
  rintro σ' r' ⟨rfl, rfl⟩
  refine (h8.mono (by omega) ?_)
  rintro σ' r' ⟨rfl, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · have v0 : s8.ρ 0 = min B (min B (max 1 S) * min B (h2q3gTc (S*(F/2)/F) (F/2)) *
        min B (h2q3gTc (S - S*(F/2)/F) (F - F/2))) := by
      simp [hs8, Function.update_apply, f17, f2, e16, e13, e15, d13, d15]
    have key : min B (h2q3gTc S F) = s8.ρ 0 := by
      rw [v0, hTc, ← min_cap3 B _ _ _ (by omega) hT1 hT2]
    rw [SlSt.σ_loc, key]
  · simp [hs8, SlSt.σ, fM]
  · exact fR

theorem h2q3gk3_meets {dv tc : ℕ} (hne : tc ≠ dv) (hdv : P[dv]? = some h2q3sDivBody)
    (htc : P[tc]? = some (h2q3gk3Body dv tc)) (hS : Std lim) :
    ∀ (F S B d : ℕ) (μ : ℕ → ℤ) (live : Set ℤ), d+4+F ≤ lim.depth →
      (((B+1)^3+8*(S+1)*(F+1) : ℕ) : ℤ) ≤ lim.word →
      IMeets lim P tc d [(S : ℤ),(F : ℤ),(B : ℤ)] μ live (h2q3gkV (Nat.log 2 (S+1)) F)
        fun ret μ' r' => ret = ((min B (h2q3gTc S F) : ℕ) : ℤ) ∧ μ' = μ ∧ r' = live := by
  have h100 := hS.const_le
  intro F
  induction F using Nat.strong_induction_on with
  | _ F ih =>
    intro S B d μ live hd hw
    have hc : Cond.cost (v 1 <' k 2) = 3 := by simp [Cond.cost, Expr.cost]
    refine IMeets.of_body htc ?_
    unfold h2q3gk3Body
    refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, frame]; linarith) ⟨reads_reg rfl, reads_reg rfl⟩
      ?_ ?_ (by unfold h2q3gkV; omega)
    · intro hlt
      have hF : F < 2 := by
        simp [Cond.Holds, Expr.val, frame] at hlt; omega
      refine (h2q3gk3_leaf S F B μ live hS hF).mono ?_ (fun _ _ h => h)
      have : 40*(F+1) ≤ h2q3gkV (Nat.log 2 (S+1)) F := by unfold h2q3gkV; omega
      omega
    · intro hge
      have hF : 2 ≤ F := by
        by_contra h; apply hge
        simp [Cond.Holds, Expr.val, frame]; omega
      refine (h2q3gk3_big hne hdv hS S F B hd hF (fun F' hF' S' B' d' μ' live' hd' hw' =>
        ih F' hF' S' B' d' μ' live' hd' hw') μ live hw).mono ?_ (fun _ _ h => h)
      omega

end

def h2q3gk3Part : H2Q3GPart 1 (fun A _ => A.tcount) (fun A P => H2Q3GDivSpec A P)
    (H2Q3GTcountSpec 1000) where
  lib A := [h2q3gk3Body A.div A.tcount]
  len := 1
  hlen _ := rfl
  ent := ![0]
  spec := by
    intro A P base hown hinst hdiv lim d S F B μ live hS hd hw
    have hA : A.tcount = base := by simpa using hown 0
    have hP : P[A.tcount]? = some (h2q3gk3Body A.div A.tcount) := by
      have h0 := hinst 0 (by simp)
      simp at h0
      rw [← hA] at h0
      exact h0
    have hne : A.tcount ≠ A.div := by
      intro h
      rw [h, hdiv] at hP
      have := Option.some.inj hP
      unfold h2q3gk3Body h2q3sDivBody at this
      cases this
    have hw' : (((B+1)^3+8*(S+1)*(F+1) : ℕ) : ℤ) ≤ lim.word := by
      have : (B+1)^3+8*(S+1)*(F+1) ≤ (B+1)^3+8*(S+1)*(F+1) := le_rfl
      exact_mod_cast hw
    refine ((h2q3gk3_meets hne hdiv hP hS F S B d μ live (by omega) hw').mono
      (le_trans (h2q3gkV_le _ _) (by unfold h2q3gDivTime; exact le_rfl)) ?_)
    rintro ret μ' r' ⟨h1, h2, h3⟩
    exact ⟨by rw [h1, h2q3gFam_length]; push_cast; rfl, h2, h3⟩

/-- (G3, M) -/
theorem h2q3g_p3_tcount_done : type_of% @h2q3g_p3_tcount := ⟨1000, ⟨h2q3gk3Part⟩⟩

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomKUnitSel` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- Select the literal pair `ps[t]` (`t` in register 11, consumed): `12 := num`, `13 := den`. -/
def h2q3gkuSel : List (ℕ × ℕ) → Stmt
  | [] => .skip
  | (a, b) :: rest => .ite (v 11 =' k 0) (.set 12 (k a) ;; .set 13 (k b))
      (.set 11 (v 11 -' k 1) ;; h2q3gkuSel rest)

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3gkuSel_iends (hS : Std lim) :
    ∀ (ps : List (ℕ × ℕ)) (σ : State) (r : Set ℤ) (t : ℕ), σ.loc 11 = t → t < ps.length → (t : ℤ) ≤ lim.word →
      (∀ q ∈ ps, (q.1 : ℤ) ≤ lim.word ∧ (q.2 : ℤ) ≤ lim.word) →
      IEnds lim P d (h2q3gkuSel ps) σ r (8*ps.length) fun σ' r' =>
        σ'.loc 12 = ((ps.getD t (0,0)).1 : ℤ) ∧ σ'.loc 13 = ((ps.getD t (0,0)).2 : ℤ) ∧
        (∀ x, x ≠ 11 → x ≠ 12 → x ≠ 13 → σ'.loc x = σ.loc x) ∧ σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  intro ps
  induction ps with
  | nil => intro σ r t _ ht _; simp at ht
  | cons q rest ih =>
    obtain ⟨a, b⟩ := q
    intro σ r t h11 ht htw hw
    have hab := hw (a, b) (by simp)
    have hcc : (v 11 =' k 0).cost = 3 := by simp [Cond.cost, Expr.cost]
    unfold h2q3gkuSel
    refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]; omega) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
      (by rw [hcc]; simp; omega)
    · intro hh
      have ht0 : t = 0 := by
        have : σ.loc 11 = 0 := by simpa [Cond.Holds, Expr.val] using hh
        omega
      subst ht0
      refine IEnds.seq 2 (IEnds.set (e := k a) (by simpa [Expr.Safe] using hab.1) (reads_reg rfl)
        (by simp [Expr.cost])
        (Q := fun σ1 r1 => σ1.loc 12 = a ∧ (∀ x, x ≠ 12 → σ1.loc x = σ.loc x) ∧ σ1.mem = σ.mem ∧ r1 = r)
        ⟨by simp [Expr.val], fun x hx => by simp [Function.update_apply, hx], rfl, rfl⟩) ?_
        (by rw [hcc]; simp; omega)
      rintro σ1 r1 ⟨b12, b1, bm, hr1⟩
      rw [hr1]
      refine IEnds.set (by simpa [Expr.Safe] using hab.2) (reads_reg rfl) (by simp only [Expr.cost]; omega) ?_
      refine ⟨by simp [Function.update_apply, b12], by simp [Expr.val], ?_, by simp [bm], rfl⟩
      intro x h11' h12 h13
      simp [Function.update_apply, h13, b1 x h12]
    · intro hh
      have ht1 : 0 < t := by
        by_contra h0; apply hh
        have : t = 0 := by omega
        simp [Cond.Holds, Expr.val, h11, this]
      refine IEnds.seq 4 (IEnds.set (e := v 11 -' k 1) ?_ (reads_reg rfl) (by simp [Expr.cost])
        (Q := fun σ1 r1 => σ1.loc 11 = ((t-1 : ℕ) : ℤ) ∧ (∀ x, x ≠ 11 → σ1.loc x = σ.loc x) ∧
          σ1.mem = σ.mem ∧ r1 = r)
        ⟨by simp [Expr.val, Op.eval, h11]; omega, fun x hx => by simp [Function.update_apply, hx], rfl, rfl⟩)
        ?_ (by rw [hcc]; simp; omega)
      · simp only [Expr.Safe, Expr.val, Op.eval, h11]
        refine ⟨trivial, by simpa using (by omega : (1:ℤ) ≤ lim.word), ?_⟩
        rw [abs_le]; constructor <;> push_cast <;> omega
      rintro σ1 r1 ⟨b11, b1, bm, hr1⟩
      rw [hr1]
      have hrest := ih σ1 r (t-1) b11 (by simp at ht; omega) (by omega) (fun q hq => hw q (by simp [hq]))
      refine hrest.mono (by rw [hcc]; simp; omega) ?_
      rintro σ' r' ⟨c12, c13, c1, cm, hr'⟩
      refine ⟨?_, ?_, ?_, by rw [cm, bm], by rw [hr']⟩
      · rw [c12]; obtain ⟨t', rfl⟩ : ∃ t', t = t'+1 := ⟨t-1, by omega⟩; simp
      · rw [c13]; obtain ⟨t', rfl⟩ : ∃ t', t = t'+1 := ⟨t-1, by omega⟩; simp
      · intro x h11' h12 h13
        rw [c1 x h11' h12 h13, b1 x h11']

end
end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomKUnitStep` -/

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

/-- The target value of cell `idx` of one `τ`-block. -/
def h2q3gkuV (C : MixCert) (m F L idx : ℕ) : ℤ :=
  (h2q3gUnitCell C m F (idx/(L+2)) (idx%(L+2)) : ℤ)

/-- The first `c` cells of the block at `out` hold `V`, nothing else changed. -/
def h2q3gkuInv (V : ℕ → ℤ) (μ : ℕ → ℤ) (live : Set ℤ) (out c : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  (∀ idx < c, σ.mem (out+idx) = V idx) ∧ (∀ y, (y < out ∨ out+c ≤ y) → σ.mem y = μ y) ∧
  live ⊆ r ∧ ∀ idx < c, ((out+idx : ℕ) : ℤ) ∈ r

theorem h2q3gkuInv_store {V : ℕ → ℤ} {μ : ℕ → ℤ} {live : Set ℤ} {out c : ℕ} {σ σ' : State}
    {r r' : Set ℤ} (h : h2q3gkuInv V μ live out c σ r)
    (hm : σ'.mem = Function.update σ.mem (out+c) (V c))
    (hr : r' = insert ((out+c : ℕ) : ℤ) r) : h2q3gkuInv V μ live out (c+1) σ' r' := by
  obtain ⟨a1, a2, a3, a4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro idx hidx
    rw [hm]
    by_cases hc : idx = c
    · subst hc; simp
    · have : out+idx ≠ out+c := by omega
      rw [Function.update_of_ne this]
      exact a1 idx (by omega)
  · intro y hy
    rw [hm]
    have : y ≠ out+c := by omega
    rw [Function.update_of_ne this]
    exact a2 y (by omega)
  · rw [hr]; exact a3.trans (Set.subset_insert _ _)
  · intro idx hidx
    rw [hr]
    by_cases hc : idx = c
    · subst hc; exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (a4 idx (by omega))

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3gku_nat_abs {n : ℕ} (hS : Std lim) (h : n ≤ lim.space) : |(n : ℤ)| ≤ lim.word :=
  Limits.abs_le_of_le hS.space_le h



theorem h2q3gku_uw_a (D m : ℕ) : m+2 ≤ 8*((D+2)^2)*(m+2) := by
  have : 1 ≤ 8*((D+2)^2) := by nlinarith [Nat.zero_le D]
  calc m+2 = 1*(m+2) := (one_mul _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ this

theorem h2q3gku_uw_b (D m : ℕ) : 2*(D*(2*(m+1))) ≤ 8*((D+2)^2)*(m+2) := by
  have e1 : D ≤ (D+2)^2 := by nlinarith [Nat.zero_le D]
  have e2 : D*(m+1) ≤ (D+2)^2*(m+2) := Nat.mul_le_mul e1 (by omega)
  have e3 : 2*(D*(2*(m+1))) = 4*(D*(m+1)) := by ring
  have e4 : 8*((D+2)^2)*(m+2) = 8*((D+2)^2*(m+2)) := by ring
  rw [e3, e4]; omega

theorem h2q3gku_uw_c (D : ℕ) : D ≤ 8*((D+2)^2) := by nlinarith [Nat.zero_le D]

/-- One size cell of the unit block `f`. -/
def h2q3gkuCell (dv : ℕ) (ps : List (ℕ × ℕ)) : Stmt :=
  .set 11 (v 10) ;; h2q3gkuSel ps ;;
  .call dv [v 12 *' v 9, v 13, v 7] 14 ;;
  .store (v 4 +' v 8 *' v 15 +' v 10 +' k 1) (v 14)

theorem h2q3gku_pair_le (C : MixCert) (t : ℕ) :
    (h2q3gkuPair C t).1 ≤ (h2q3gkuPair C t).2 ∧ (h2q3gkuPair C t).2 ≤ h2q3gDen C ∧
      1 ≤ (h2q3gkuPair C t).2 :=
  ⟨h2q3gku_num_le C t, h2q3gku_den_le C t, (h2q3gkuQ C t).den_pos⟩

theorem h2q3gkuCell_iends (hS : Std lim) (C : MixCert) {dv : ℕ} (hdv : P[dv]? = some h2q3sDivBody)
    (hd : d < lim.depth) (σ : State) (r : Set ℤ) (μ : ℕ → ℤ) (live : Set ℤ)
    (m F L out f k' lg : ℕ) (hlg : lg = Nat.log 2 (m+1))
    (h0 : σ.loc 0 = m) (h1 : σ.loc 1 = F) (h4 : σ.loc 4 = out) (h7 : σ.loc 7 = ((lg+1 : ℕ) : ℤ))
    (h8 : σ.loc 8 = f) (h9 : σ.loc 9 = (propShare m F f : ℤ)) (h10 : σ.loc 10 = k')
    (h15 : σ.loc 15 = ((L+2 : ℕ) : ℤ)) (hk : k' ≤ L) (hf : f < F)
    (hLs : L+1 ≤ C.g.sizes.length) (hUW : (h2q3gUW C m : ℤ) ≤ lim.word)
    (hsp : out+F*(L+2) ≤ lim.space)
    (hinv : h2q3gkuInv (h2q3gkuV C m F L) μ live out (f*(L+2)+1+k') σ r) :
    IEnds lim P d (h2q3gkuCell dv (h2q3gkuPs C)) σ r
      (8*(h2q3gkuPs C).length+40*(lg+2)+20) fun σ' r' =>
      (∀ x, x ≠ 11 → x ≠ 12 → x ≠ 13 → x ≠ 14 → σ'.loc x = σ.loc x) ∧
      h2q3gkuInv (h2q3gkuV C m F L) μ live out (f*(L+2)+1+k'+1) σ' r' := by
  have hsw := hS.space_le
  have h100 := hS.const_le
  have hps := h2q3gku_ps_length C
  have hDenW : ∀ t, ((h2q3gkuPair C t).1 : ℤ) ≤ lim.word ∧ ((h2q3gkuPair C t).2 : ℤ) ≤ lim.word := by
    intro t
    obtain ⟨a, b, c⟩ := h2q3gku_pair_le C t
    have hD : h2q3gDen C ≤ h2q3gUW C m :=
      (h2q3gku_uw_c (h2q3gDen C)).trans (Nat.le_mul_of_pos_right _ (by omega))
    have : (h2q3gDen C : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hD) hUW
    exact ⟨le_trans (by exact_mod_cast a.trans b) this, le_trans (by exact_mod_cast b) this⟩
  unfold h2q3gkuCell
  have hkL : k' < (h2q3gkuPs C).length := by omega
  -- set 11
  refine IEnds.seq 2 (IEnds.set (e := v 10) (by simp [Expr.Safe]) (reads_reg rfl) (by simp [Expr.cost])
    (Q := fun σ1 r1 => σ1.loc 11 = k' ∧ (∀ x, x ≠ 11 → σ1.loc x = σ.loc x) ∧ σ1.mem = σ.mem ∧ r1 = r)
    ⟨by simp [Expr.val, h10], fun x hx => by simp [Function.update_apply, hx], rfl, rfl⟩) ?_ (by omega)
  rintro σ1 r1 ⟨b11, b1, bm, hr1⟩
  rw [hr1]
  -- the literal pair
  have hFL : L+2 ≤ F*(L+2) := Nat.le_mul_of_pos_left _ (by omega)
  have hksw : (k' : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : k' ≤ lim.space)) hsw
  have hsel := h2q3gkuSel_iends (P := P) (d := d) hS (h2q3gkuPs C) σ1 r k' b11 hkL hksw (by
    intro q hq
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
    exact hDenW t)
  refine IEnds.seq (8*(h2q3gkuPs C).length) hsel ?_ (by omega)
  rintro σ2 r2 ⟨c12, c13, c1, cm, hr2⟩
  rw [hr2]
  have hget := h2q3gku_ps_get C (t := k') (by omega)
  rw [hget] at c12 c13
  set pr := h2q3gkuPair C k' with hpr
  obtain ⟨hnd, hdW, hd1⟩ := h2q3gku_pair_le C k'
  set hh := propShare m F f with hhh
  have hhm : hh ≤ m := propShare_le_self F m f
  have hlgp : m+1 < 2^(lg+1) := by rw [hlg]; exact Nat.lt_pow_succ_log_self (by norm_num) _
  have hlgq : 2^lg ≤ m+1 := by rw [hlg]; exact Nat.pow_log_le_self 2 (by omega)
  have hNlt : pr.1*hh < pr.2*2^(lg+1) := by
    calc pr.1*hh ≤ pr.2*hh := Nat.mul_le_mul_right _ hnd
      _ < pr.2*2^(lg+1) := Nat.mul_lt_mul_of_pos_left (by omega) hd1
  have hUWn : h2q3gUW C m = 8*((h2q3gDen C+2)^2)*(m+2) := rfl
  have hwN : ((2*(pr.2*2^(lg+1)) : ℕ) : ℤ) ≤ lim.word := le_trans (by
    exact_mod_cast (by
      have h1 : pr.2*2^(lg+1) ≤ pr.2*(2*(m+1)) := Nat.mul_le_mul_left _ (by
        have e : 2^(lg+1) = 2*2^lg := by ring
        omega)
      have h2 : pr.2*(2*(m+1)) ≤ h2q3gDen C*(2*(m+1)) := Nat.mul_le_mul_right _ hdW
      have h3 := h2q3gku_uw_b (h2q3gDen C) m
      have h4 : 2*(pr.2*2^(lg+1)) ≤ 2*(h2q3gDen C*(2*(m+1))) := by omega
      exact h4.trans h3 : 2*(pr.2*2^(lg+1)) ≤ h2q3gUW C m)) hUW
  have hmmw : ((lg+1 : ℕ) : ℤ) ≤ lim.word := le_trans (by
    exact_mod_cast (by
      have := Nat.log_le_self 2 (m+1)
      have h4 := h2q3gku_uw_a (h2q3gDen C) m
      show lg+1 ≤ 8*((h2q3gDen C+2)^2)*(m+2)
      omega : lg+1 ≤ h2q3gUW C m)) hUW
  have hNw : ((pr.1*hh : ℕ) : ℤ) ≤ lim.word := le_trans (by
    exact_mod_cast hNlt.le.trans (by omega : pr.2*2^(lg+1) ≤ 2*(pr.2*2^(lg+1)))) hwN
  have g0 : σ2.loc 0 = m := by rw [c1 0 (by omega) (by omega) (by omega), b1 0 (by omega), h0]
  have g9 : σ2.loc 9 = (hh : ℤ) := by rw [c1 9 (by omega) (by omega) (by omega), b1 9 (by omega), h9]
  have g7 : σ2.loc 7 = ((lg+1 : ℕ) : ℤ) := by
    rw [c1 7 (by omega) (by omega) (by omega), b1 7 (by omega), h7]
  have hcall := h2q3bDiv_imeets (lim := lim) (P := P) (d := d) (pDiv := dv) (N := pr.1*hh) (D := pr.2)
    (m := lg+1) (μ := σ2.mem) (r := r) hS hd1 hdv hNlt hwN hmmw
  have hDiv : IEnds lim P d (.call dv [v 12 *' v 9, v 13, v 7] 14) σ2 r (5+2+40*(lg+2))
      fun σ3 r3 => σ3.loc 14 = ((pr.1*hh/pr.2 : ℕ) : ℤ) ∧ (∀ x, x ≠ 14 → σ3.loc x = σ2.loc x) ∧
        σ3.mem = σ2.mem ∧ r3 = r := by
    refine IEnds.call (σ := σ2) (T' := 40*(lg+1+1)) (vals := [((pr.1*hh : ℕ) : ℤ), (pr.2 : ℤ), ((lg+1 : ℕ) : ℤ)])
      hcall ?_ ?_ ?_ hd (by simp [Expr.cost]) ?_
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · simp only [Expr.Safe, Expr.val, Op.eval, c12, g9]
        refine ⟨trivial, trivial, ?_⟩
        rw [← Nat.cast_mul, abs_of_nonneg (by positivity)]
        exact hNw
      · simp [Expr.Safe]
      · simp [Expr.Safe]
    · simp [Expr.val, Op.eval, c12, c13, g9, g7]
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> exact reads_reg rfl
    · intro ret μ' r' ⟨s1, s2, s3⟩
      refine ⟨by simp [s1], fun x hx => by simp [Function.update_apply, hx], by simp [s2], s3⟩
  refine IEnds.seq (5+2+40*(lg+2)) hDiv ?_ (by omega)
  rintro σ3 r3 ⟨d14, d1, dm, hr3⟩
  rw [hr3]
  -- the store
  have e4 : σ3.loc 4 = out := by rw [d1 4 (by omega), c1 4 (by omega) (by omega) (by omega), b1 4 (by omega), h4]
  have e8 : σ3.loc 8 = f := by rw [d1 8 (by omega), c1 8 (by omega) (by omega) (by omega), b1 8 (by omega), h8]
  have e10 : σ3.loc 10 = k' := by rw [d1 10 (by omega), c1 10 (by omega) (by omega) (by omega), b1 10 (by omega), h10]
  have e15 : σ3.loc 15 = ((L+2 : ℕ) : ℤ) := by
    rw [d1 15 (by omega), c1 15 (by omega) (by omega) (by omega), b1 15 (by omega), h15]
  have hcidx : f*(L+2)+1+k' < F*(L+2) := by
    have : (f+1)*(L+2) ≤ F*(L+2) := Nat.mul_le_mul_right _ hf
    rw [Nat.succ_mul] at this; omega
  have hav : (v 4 +' v 8 *' v 15 +' v 10 +' k 1).val σ3 = ((out+(f*(L+2)+1+k') : ℕ) : ℤ) := by
    simp only [Expr.val, Op.eval, e4, e8, e10, e15]; push_cast; ring
  have hasafe : (v 4 +' v 8 *' v 15 +' v 10 +' k 1).Safe lim σ3 := by
    simp only [Expr.Safe, Expr.val, Op.eval, e4, e8, e10, e15]
    have b1' : |(out : ℤ) + f*((L+2 : ℕ) : ℤ)| ≤ lim.word := by
      rw [show (out : ℤ) + f*((L+2 : ℕ) : ℤ) = ((out+f*(L+2) : ℕ) : ℤ) by push_cast; ring]
      exact h2q3gku_nat_abs hS (by omega)
    have b2' : |(out : ℤ) + f*((L+2 : ℕ) : ℤ) + k'| ≤ lim.word := by
      rw [show (out : ℤ) + f*((L+2 : ℕ) : ℤ) + k' = ((out+f*(L+2)+k' : ℕ) : ℤ) by push_cast; ring]
      exact h2q3gku_nat_abs hS (by omega)
    have b3' : |(out : ℤ) + f*((L+2 : ℕ) : ℤ) + k' + 1| ≤ lim.word := by
      rw [show (out : ℤ) + f*((L+2 : ℕ) : ℤ) + k' + 1 = ((out+f*(L+2)+k'+1 : ℕ) : ℤ) by push_cast; ring]
      exact h2q3gku_nat_abs hS (by omega)
    have b4' : |f*((L+2 : ℕ) : ℤ)| ≤ lim.word := by
      rw [show (f : ℤ)*((L+2 : ℕ) : ℤ) = ((f*(L+2) : ℕ) : ℤ) by push_cast; ring]
      exact h2q3gku_nat_abs hS (by omega)
    refine ⟨⟨⟨trivial, ⟨trivial, trivial, b4'⟩, b1'⟩, trivial, b2'⟩, ?_, b3'⟩
    simpa using (by omega : (1:ℤ) ≤ lim.word)
  have hinv3 : h2q3gkuInv (h2q3gkuV C m F L) μ live out (f*(L+2)+1+k') σ3 r := by
    obtain ⟨i1, i2, i3, i4⟩ := hinv
    refine ⟨fun idx hidx => by rw [dm, cm, bm]; exact i1 idx hidx,
      fun y hy => by rw [dm, cm, bm]; exact i2 y hy, i3, i4⟩
  have hVc : h2q3gkuV C m F L (f*(L+2)+1+k') = ((pr.1*hh/pr.2 : ℕ) : ℤ) := by
    unfold h2q3gkuV
    have e1 : (f*(L+2)+1+k')/(L+2) = f := by
      rw [show f*(L+2)+1+k' = (k'+1)+f*(L+2) by ring, Nat.add_mul_div_right _ _ (by omega),
        Nat.div_eq_of_lt (by omega), zero_add]
    have e2 : (f*(L+2)+1+k')%(L+2) = k'+1 := by
      rw [show f*(L+2)+1+k' = (k'+1)+f*(L+2) by ring, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [e1, e2]
    unfold h2q3gUnitCell
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    rw [h2q3gku_size]
  refine IEnds.store hasafe (by simp [Expr.Safe]) (by
      rw [hav]; exact ⟨by positivity, by exact_mod_cast (by omega : out+(f*(L+2)+1+k') < lim.space)⟩)
    (reads_reg rfl) (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
  rw [hav]
  simp only [Int.toNat_natCast]
  have hev : (v 14).val σ3 = h2q3gkuV C m F L (f*(L+2)+1+k') := by
    rw [hVc]; exact d14
  refine ⟨fun x h11 h12 h13 h14 => by
      show σ3.loc x = σ.loc x
      rw [d1 x h14, c1 x h11 h12 h13, b1 x h11], ?_⟩
  exact h2q3gkuInv_store hinv3 (by simp only; rw [hev]) rfl


end
end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomKUnitCopy` -/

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

/-- Copy of block 0 to blocks `1 .. T-1`. -/
def h2q3gkuCopy : Stmt :=
  Stmt.for 16 (v 3 -' k 1) (Stmt.for 17 (v 19)
    (.store (v 4 +' v 16 *' v 19 +' v 19 +' v 17) (M (v 4 +' v 17))))

def h2q3gkuP (V : ℕ → ℤ) (μ : ℕ → ℤ) (live : Set ℤ) (out N b i : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  (∀ τ < b, ∀ idx < N, σ.mem (out+τ*N+idx) = V idx) ∧
  (∀ idx < i, σ.mem (out+b*N+idx) = V idx) ∧
  (∀ y, (y < out ∨ out+b*N+i ≤ y) → σ.mem y = μ y) ∧ live ⊆ r ∧
  (∀ τ < b, ∀ idx < N, ((out+τ*N+idx : ℕ) : ℤ) ∈ r) ∧
  (∀ idx < i, ((out+b*N+idx : ℕ) : ℤ) ∈ r)

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3gkuCopyInner_iends (hS : Std lim) (V μ : ℕ → ℤ) (live : Set ℤ) (out N T b j : ℕ)
    (σ : State) (r : Set ℤ) (hb : b = j+1) (hbT : b < T)
    (h3 : σ.loc 3 = T) (h4 : σ.loc 4 = out) (h16 : σ.loc 16 = j) (h19 : σ.loc 19 = N)
    (hsp : out+T*N ≤ lim.space) (hP : h2q3gkuP V μ live out N b 0 σ r) :
    IEnds lim P d (Stmt.for 17 (v 19)
      (.store (v 4 +' v 16 *' v 19 +' v 19 +' v 17) (M (v 4 +' v 17)))) σ r (N*32+6)
      fun σ' r' => σ'.loc 16 = j ∧ σ'.loc 3 = T ∧ σ'.loc 4 = out ∧ σ'.loc 19 = N ∧
        h2q3gkuP V μ live out N (b+1) 0 σ' r' := by
  have hsw := hS.space_le
  have h100 := hS.const_le
  have hbN : (b+1)*N ≤ T*N := Nat.mul_le_mul_right _ hbT
  have hbN' : (b+1)*N = b*N+N := by ring
  have hNw : (N : ℤ) ≤ lim.word := le_trans (by
    exact_mod_cast (by
      have : b*N ≤ T*N := Nat.mul_le_mul_right _ hbT.le
      have : N ≤ b*N := Nat.le_mul_of_pos_left _ (by omega)
      omega : N ≤ lim.space)) hsw
  refine IEnds.for (i := 17) (hi := v 19)
    (fun i σ' r' => σ'.loc 16 = j ∧ σ'.loc 3 = T ∧ σ'.loc 4 = out ∧ σ'.loc 19 = N ∧
      h2q3gkuP V μ live out N b i σ' r') N 24 ?_ ?_ ?_ ?_ hNw ?_
  · refine ⟨by simpa [Function.update_apply] using h16, by simpa [Function.update_apply] using h3,
      by simpa [Function.update_apply] using h4, by simpa [Function.update_apply] using h19, ?_⟩
    exact hP
  · rintro i σ' r' hi hc ⟨a16, a3, a4, a19, ⟨p1, p2, p3, p4, p5, p6⟩⟩
    have hbpos : 1 ≤ b := by omega
    have hN1 : N ≤ b*N := Nat.le_mul_of_pos_left _ (by omega)
    have hbN2 : b*N ≤ T*N := Nat.mul_le_mul_right _ hbT.le
    have hTN : T ≤ T*N := Nat.le_mul_of_pos_right _ (by omega)
    have hbi : out+b*N+i < out+T*N := by omega
    have hlt : out+b*N+i < lim.space := by omega
    have hav : (v 4 +' v 16 *' v 19 +' v 19 +' v 17).val σ' = ((out+b*N+i : ℕ) : ℤ) := by
      simp only [Expr.val, Op.eval, a4, a16, a19, hc]
      rw [hb]; push_cast; ring
    have hn1 : ∀ n : ℕ, n ≤ lim.space → |(n : ℤ)| ≤ lim.word := fun n h => h2q3gku_nat_abs hS h
    have hsafe : (v 4 +' v 16 *' v 19 +' v 19 +' v 17).Safe lim σ' := by
      simp only [Expr.Safe, Expr.val, Op.eval, a4, a16, a19, hc]
      have e1 : j*N ≤ T*N := Nat.mul_le_mul_right _ (by omega)
      have e3 : b*N = j*N+N := by rw [hb]; ring
      have e1 : j*N ≤ T*N := Nat.mul_le_mul_right _ (by omega)
      have c1 := hn1 (j*N) (by omega)
      have c2 := hn1 (out+j*N) (by omega)
      have c3 := hn1 (out+j*N+N) (by omega)
      have c4 := hn1 out (by omega)
      have c5 := hn1 (out+j*N+N+i) (by omega)
      have c6 := hn1 N (by omega)
      have c7 := hn1 i (by omega)
      have c8 := hn1 j (by omega)
      push_cast at c1 c2 c3 c5
      repeat' (first | exact trivial | constructor)
      all_goals first | assumption | skip
    have hsrc := h2q3gkp_ld2 (σ := σ') (r := r') (xb := 4) (xo := 17) (base := out) (off := i) hS a4 hc
      (by omega) (p5 0 (by omega) i (by omega) |> fun h => by simpa using h)
    have hv0 : σ'.mem (out+i) = V i := by simpa using p1 0 (by omega) i (by omega)
    refine IEnds.store hsafe hsrc.1 (by
        rw [hav]; exact ⟨by positivity, by exact_mod_cast hlt⟩)
      (reads_reg rfl) hsrc.2.2 (by simp [Expr.cost]) ?_
    rw [hav, hsrc.2.1, hv0]
    simp only [Int.toNat_natCast]
    refine ⟨hc, by simpa [Function.update_apply] using a16, by simpa [Function.update_apply] using a3,
      by simpa [Function.update_apply] using a4, by simpa [Function.update_apply] using a19, ?_⟩
    dsimp only [h2q3gkuP]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro τ hτ idx hidx
      have hne : out+τ*N+idx ≠ out+b*N+i := by
        have : (τ+1)*N ≤ b*N := Nat.mul_le_mul_right _ (by omega : τ+1 ≤ b)
        have : (τ+1)*N = τ*N+N := by ring
        omega
      rw [Function.update_of_ne hne]
      exact p1 τ (by omega) idx hidx
    · intro idx hidx
      by_cases hh : idx = i
      · subst hh; simp
      · rw [Function.update_of_ne (by omega)]
        exact p2 idx (by omega)
    · intro y hy
      rw [Function.update_of_ne (by omega)]
      exact p3 y (by omega)
    · exact p4.trans (Set.subset_insert _ _)
    · intro τ hτ idx hidx
      exact Set.mem_insert_of_mem _ (p5 τ hτ idx hidx)
    · intro idx hidx
      by_cases hh : idx = i
      · subst hh; exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (p6 idx (by omega))
  · rintro σ' r' hc ⟨a16, a3, a4, a19, ⟨p1, p2, p3, p4, p5, p6⟩⟩
    refine ⟨a16, a3, a4, a19, ?_⟩
    refine ⟨?_, by intro idx hidx; omega, ?_, p4, ?_, by intro idx hidx; omega⟩
    · intro τ hτ idx hidx
      by_cases hh : τ < b
      · exact p1 τ hh idx hidx
      · have : τ = b := by omega
        subst this
        exact p2 idx hidx
    · intro y hy
      apply p3
      have : (b+1)*N = b*N+N := by ring
      omega
    · intro τ hτ idx hidx
      by_cases hh : τ < b
      · exact p5 τ hh idx hidx
      · have : τ = b := by omega
        subst this
        exact p6 idx hidx
  · rintro i σ' r' hi hc ⟨a16, a3, a4, a19, _⟩
    refine ⟨by simp [Expr.Safe, h2q3gkuCopy], ?_, reads_reg rfl⟩
    · simp [Expr.val, a19]
  · simp [Expr.cost]

theorem h2q3gkuCopy_iends (hS : Std lim) (V : ℕ → ℤ) (live : Set ℤ) (out N T : ℕ)
    (σ : State) (r : Set ℤ) (hT1 : 1 ≤ T)
    (h3 : σ.loc 3 = T) (h4 : σ.loc 4 = out) (h19 : σ.loc 19 = N)
    (hsp : out+T*N ≤ lim.space) (hN : 1 ≤ N) (hlive : live ⊆ r)
    (hb0 : ∀ idx < N, σ.mem (out+idx) = V idx) (hr0 : ∀ idx < N, ((out+idx : ℕ) : ℤ) ∈ r) :
    IEnds lim P d h2q3gkuCopy σ r (T*(N*32+20)+10) fun σ' r' =>
      (∀ y, (y < out ∨ out+T*N ≤ y) → σ'.mem y = σ.mem y) ∧ live ⊆ r' ∧
      (∀ τ < T, ∀ idx < N, σ'.mem (out+τ*N+idx) = V idx) ∧
      ∀ τ < T, ∀ idx < N, ((out+τ*N+idx : ℕ) : ℤ) ∈ r' := by
  have hsw := hS.space_le
  have h100 := hS.const_le
  have hTN : T ≤ T*N := Nat.le_mul_of_pos_right _ (by omega)
  have hTw : (T : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : T ≤ lim.space)) hsw
  have hT1w : ((T-1 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : T-1 ≤ T)) hTw
  unfold h2q3gkuCopy
  refine IEnds.for (i := 16) (hi := v 3 -' k 1)
    (fun j σ' r' => σ'.loc 3 = T ∧ σ'.loc 4 = out ∧ σ'.loc 19 = N ∧
      h2q3gkuP V σ.mem live out N (j+1) 0 σ' r') (T-1) (N*32+6) ?_ ?_ ?_ ?_ hT1w ?_
  · refine ⟨by simpa [Function.update_apply] using h3, by simpa [Function.update_apply] using h4,
      by simpa [Function.update_apply] using h19, ?_⟩
    refine ⟨?_, by intro idx hidx; omega, ?_, hlive, ?_, by intro idx hidx; omega⟩
    · intro τ hτ idx hidx
      have : τ = 0 := by omega
      subst this; simpa using hb0 idx hidx
    · intro y hy; rfl
    · intro τ hτ idx hidx
      have : τ = 0 := by omega
      subst this; simpa using hr0 idx hidx
  · rintro j σ' r' hj hc ⟨a3, a4, a19, hP⟩
    refine (h2q3gkuCopyInner_iends (P := P) (d := d) hS V σ.mem live out N T (j+1) j σ' r' rfl
      (by omega) a3 a4 hc a19 hsp hP).mono (by omega) ?_
    rintro σ'' r'' ⟨b16, b3, b4, b19, hP'⟩
    refine ⟨b16, ?_⟩
    exact ⟨by simpa [Function.update_apply] using b3, by simpa [Function.update_apply] using b4,
      by simpa [Function.update_apply] using b19, hP'⟩
  · rintro σ' r' hc ⟨a3, a4, a19, hP⟩
    obtain ⟨p1, -, p3, p4, p5, -⟩ := hP
    have e : T-1+1 = T := by omega
    rw [e] at p1 p3 p5
    exact ⟨fun y hy => p3 y (by simpa using hy), p4, fun τ hτ idx hidx => p1 τ hτ idx hidx, p5⟩
  · rintro j σ' r' hj hc ⟨a3, a4, a19, hP⟩
    refine ⟨?_, ?_, reads_reg rfl⟩
    · simp [Expr.Safe, a3]
      refine ⟨by omega, ?_⟩
      rw [abs_le]; constructor <;> omega
    · simp [Expr.val, Op.eval, a3]
      omega
  · simp [Expr.cost]
    obtain ⟨T', rfl⟩ : ∃ T', T = T'+1 := ⟨T-1, by omega⟩
    simp only [Nat.add_sub_cancel]
    nlinarith

end
end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomKUnitRow` -/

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

theorem h2q3gku_row_arith (Z X L : ℕ) :
    (L+1)*(3+(X+20)+7)+3+5 ≤ Z+(L+1)*(X+40)+30-Z-12 := by
  have e : (L+1)*(X+40) = (L+1)*(3+(X+20)+7)+(L+1)*10 := by ring
  have : 10 ≤ (L+1)*10 := by nlinarith
  omega

/-- One unit `f`: the share, the cell `0`, then the `L+1` size cells. -/
def h2q3gkuRow (sh dv : ℕ) (ps : List (ℕ × ℕ)) : Stmt :=
  .call sh [v 0, v 1, v 8] 9 ;;
  .store (v 4 +' v 8 *' v 15) (v 9) ;;
  Stmt.for 10 (v 2 +' k 1) (h2q3gkuCell dv ps)

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3gkuRow_iends (hS : Std lim) (C : MixCert) {dv sh cs : ℕ}
    (hdv : P[dv]? = some h2q3sDivBody) (hsh : ∀ (lim : Limits) (d X F f : ℕ) (μ : ℕ → ℤ) (live : Set ℤ),
      Std lim → d+4+F ≤ lim.depth → ((8*(X+1)*(F+1) : ℕ) : ℤ) ≤ lim.word →
      IMeets lim P sh d [(X : ℤ),(F : ℤ),(f : ℤ)] μ live (cs*h2q3gDivTime X F)
        (fun ret μ' r' => ret = (propShare X F f : ℤ) ∧ μ' = μ ∧ r' = live))
    (σ : State) (r : Set ℤ) (μ : ℕ → ℤ) (live : Set ℤ)
    (m F L out f lg : ℕ) (hd : d+8+F ≤ lim.depth) (hlg : lg = Nat.log 2 (m+1)) (hF : 1 ≤ F)
    (h0 : σ.loc 0 = m) (h1 : σ.loc 1 = F) (h2 : σ.loc 2 = L) (h4 : σ.loc 4 = out)
    (h7 : σ.loc 7 = ((lg+1 : ℕ) : ℤ)) (h8 : σ.loc 8 = f) (h15 : σ.loc 15 = ((L+2 : ℕ) : ℤ))
    (hf : f < F) (hLs : L+1 ≤ C.g.sizes.length) (hUW : (h2q3gUW C m : ℤ) ≤ lim.word)
    (hW : ((8*(m+1)*(F+1) : ℕ) : ℤ) ≤ lim.word)
    (hsp : out+F*(L+2) ≤ lim.space)
    (hinv : h2q3gkuInv (h2q3gkuV C m F L) μ live out (f*(L+2)) σ r) :
    IEnds lim P d (h2q3gkuRow sh dv (h2q3gkuPs C)) σ r
      (cs*h2q3gDivTime m F+(L+1)*(8*(h2q3gkuPs C).length+40*(lg+2)+40)+40)
      fun σ' r' =>
      (∀ x, (x < 9 ∨ 15 ≤ x) → σ'.loc x = σ.loc x) ∧
      h2q3gkuInv (h2q3gkuV C m F L) μ live out ((f+1)*(L+2)) σ' r' := by
  have hsw := hS.space_le
  have h100 := hS.const_le
  have hFL : (f+1)*(L+2) ≤ F*(L+2) := Nat.mul_le_mul_right _ hf
  have hfL : (f+1)*(L+2) = f*(L+2)+L+2 := by ring
  have hhh : (propShare m F f) ≤ m := propShare_le_self F m f
  have hmw : (m : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by nlinarith : m ≤ 8*(m+1)*(F+1))) hW
  have hFw : (F : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by
    have : F ≤ F+1 := by omega
    nlinarith : F ≤ 8*(m+1)*(F+1))) hW
  have hfw : (f : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : f ≤ F)) hFw
  have hshE := hsh lim (d+1) m F f σ.mem r hS (by omega) hW
  unfold h2q3gkuRow
  refine IEnds.seq (cs*h2q3gDivTime m F+10) (IEnds.call (σ := σ) (x := 9)
    (vals := [(m : ℤ), (F : ℤ), (f : ℤ)]) (T' := cs*h2q3gDivTime m F) hshE ?_ ?_ ?_ (by omega)
    (by simp [Expr.cost]; omega) (Q := fun σ' r' => σ'.loc 9 = (propShare m F f : ℤ) ∧
      (∀ x, x ≠ 9 → σ'.loc x = σ.loc x) ∧ σ'.mem = σ.mem ∧ r' = r) ?_) ?_ (by omega)
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · simp only [Expr.Safe, Expr.val, h0]; first | exact (by simpa using hmw) | skip
    · simp only [Expr.Safe, Expr.val, h1]; first | exact (by simpa using hFw) | skip
    · simp only [Expr.Safe, Expr.val, h8]; first | exact (by simpa using hfw) | skip
  · simp [Expr.val, h0, h1, h8]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> exact reads_reg rfl
  · rintro ret μ' r' ⟨s1, s2, s3⟩
    exact ⟨by simp [s1], fun x hx => by simp [Function.update_apply, hx], by simp [s2], s3⟩
  rintro σ3 r3 ⟨d9, d1, dm, hr3⟩
  rw [hr3]
  have e0 : σ3.loc 0 = m := by rw [d1 0 (by omega), h0]
  have e1 : σ3.loc 1 = F := by rw [d1 1 (by omega), h1]
  have e2 : σ3.loc 2 = L := by rw [d1 2 (by omega), h2]
  have e4 : σ3.loc 4 = out := by rw [d1 4 (by omega), h4]
  have e7 : σ3.loc 7 = ((lg+1 : ℕ) : ℤ) := by rw [d1 7 (by omega), h7]
  have e8 : σ3.loc 8 = f := by rw [d1 8 (by omega), h8]
  have e15 : σ3.loc 15 = ((L+2 : ℕ) : ℤ) := by rw [d1 15 (by omega), h15]
  have hinv3 : h2q3gkuInv (h2q3gkuV C m F L) μ live out (f*(L+2)) σ3 r := by
    obtain ⟨i1, i2, i3, i4⟩ := hinv
    exact ⟨fun idx hidx => by rw [dm]; exact i1 idx hidx, fun y hy => by rw [dm]; exact i2 y hy, i3, i4⟩
  have hav : (v 4 +' v 8 *' v 15).val σ3 = ((out+f*(L+2) : ℕ) : ℤ) := by
    simp only [Expr.val, Op.eval, e4, e8, e15]; push_cast; ring
  have hlt : out+f*(L+2) < lim.space := by
    have : f*(L+2)+(L+2) ≤ F*(L+2) := by nlinarith
    omega
  have hasafe : (v 4 +' v 8 *' v 15).Safe lim σ3 := by
    simp only [Expr.Safe, Expr.val, Op.eval, e4, e8, e15]
    have b1 : |(f : ℤ) * ((L+2 : ℕ) : ℤ)| ≤ lim.word := by
      rw [← Nat.cast_mul]; exact h2q3gku_nat_abs hS (by omega)
    have b2 : |(out : ℤ) + (f : ℤ) * ((L+2 : ℕ) : ℤ)| ≤ lim.word := by
      rw [show (out : ℤ) + (f : ℤ) * ((L+2 : ℕ) : ℤ) = ((out+f*(L+2) : ℕ) : ℤ) by push_cast; ring]
      exact h2q3gku_nat_abs hS (by omega)
    exact ⟨trivial, ⟨trivial, trivial, b1⟩, b2⟩
  have hVc : h2q3gkuV C m F L (f*(L+2)) = (propShare m F f : ℤ) := by
    unfold h2q3gkuV h2q3gUnitCell
    rw [Nat.mul_div_cancel _ (by omega : 0 < L+2), Nat.mul_mod_left]
    simp
  have hLw : ((L+2 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by
    have : L+2 ≤ F*(L+2) := Nat.le_mul_of_pos_left _ (by omega)
    omega : L+2 ≤ lim.space)) hsw
  refine IEnds.seq 12 (IEnds.store hasafe (by simp [Expr.Safe]) (by
      rw [hav]; exact ⟨by positivity, by exact_mod_cast hlt⟩)
    (reads_reg rfl) (reads_reg rfl) (by simp [Expr.cost]) (Q := fun σ4 r4 => σ4.loc = σ3.loc ∧
      σ4.mem = Function.update σ3.mem (out+f*(L+2)) (propShare m F f : ℤ) ∧
      r4 = insert ((out+f*(L+2) : ℕ) : ℤ) r) ?_) ?_ (by omega)
  · rw [hav]
    refine ⟨rfl, ?_, rfl⟩
    simp only [Int.toNat_natCast, Expr.val, d9]
  rintro σ4 r4 ⟨l4, m4, hr4⟩
  have hinv4 : h2q3gkuInv (h2q3gkuV C m F L) μ live out (f*(L+2)+1) σ4 r4 := by
    refine h2q3gkuInv_store (c := f*(L+2)) (σ := σ3) hinv3 ?_ hr4
    rw [m4, hVc]
  have hLw1 : ((L+1 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : L+1 ≤ L+2)) hLw
  have hcell := fun (j : ℕ) (σ' : State) (r' : Set ℤ) (hj : j < L+1)
      (pres : ∀ x, x ≠ 10 → x ≠ 11 → x ≠ 12 → x ≠ 13 → x ≠ 14 → σ'.loc x = σ3.loc x)
      (hc : σ'.loc 10 = j)
      (hI : h2q3gkuInv (h2q3gkuV C m F L) μ live out (f*(L+2)+1+j) σ' r') =>
    h2q3gkuCell_iends (P := P) (d := d) hS C hdv (by omega) σ' r' μ live m F L out f j lg hlg
      (by rw [pres 0 (by omega) (by omega) (by omega) (by omega) (by omega), e0])
      (by rw [pres 1 (by omega) (by omega) (by omega) (by omega) (by omega), e1])
      (by rw [pres 4 (by omega) (by omega) (by omega) (by omega) (by omega), e4])
      (by rw [pres 7 (by omega) (by omega) (by omega) (by omega) (by omega), e7])
      (by rw [pres 8 (by omega) (by omega) (by omega) (by omega) (by omega), e8])
      (by rw [pres 9 (by omega) (by omega) (by omega) (by omega) (by omega), d9])
      hc (by rw [pres 15 (by omega) (by omega) (by omega) (by omega) (by omega), e15])
      (by omega) hf hLs hUW hsp hI
  refine IEnds.for (i := 10) (hi := v 2 +' k 1)
    (fun j σ' r' => (∀ x, x ≠ 10 → x ≠ 11 → x ≠ 12 → x ≠ 13 → x ≠ 14 → σ'.loc x = σ3.loc x) ∧
      h2q3gkuInv (h2q3gkuV C m F L) μ live out (f*(L+2)+1+j) σ' r') (L+1)
    (8*(h2q3gkuPs C).length+40*(lg+2)+20) ?_ ?_ ?_ ?_ hLw1 ?_
  · refine ⟨fun x h10 _ _ _ _ => by simp [Function.update_apply, h10, l4], ?_⟩
    exact hinv4
  · rintro j σ' r' hj hc ⟨pres, hI⟩
    refine (hcell j σ' r' hj pres hc hI).mono (by omega) ?_
    rintro σ'' r'' ⟨q1, q2⟩
    refine ⟨by rw [q1 10 (by omega) (by omega) (by omega) (by omega), hc], ?_, q2⟩
    intro x h10 h11 h12 h13 h14
    simp only [Function.update_apply, if_neg h10]
    rw [q1 x h11 h12 h13 h14, pres x h10 h11 h12 h13 h14]
  · rintro σ' r' hc ⟨pres, hI⟩
    have e : f*(L+2)+1+(L+1) = (f+1)*(L+2) := by omega
    rw [e] at hI
    refine ⟨fun x hx => ?_, hI⟩
    rw [pres x (by omega) (by omega) (by omega) (by omega) (by omega), d1 x (by omega)]
  · rintro j σ' r' hj hc ⟨pres, hI⟩
    have e2 : σ'.loc 2 = L := by rw [pres 2 (by omega) (by omega) (by omega) (by omega) (by omega), e2]
    refine ⟨?_, ?_, reads_reg rfl⟩
    · simp only [Expr.Safe, Expr.val, Op.eval, e2]
      refine ⟨trivial, ?_, ?_⟩
      · simpa using (by omega : (1:ℤ) ≤ lim.word)
      · push_cast at hLw1 ⊢
        rw [abs_of_nonneg (by positivity)]; exact hLw1
    · simp [Expr.val, Op.eval, e2]
  · simp [Expr.cost]
    exact h2q3gku_row_arith (cs * h2q3gDivTime m F) (8 * (h2q3gkuPs C).length + 40 * (lg + 2)) L

end
end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomKUnitLoop` -/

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

theorem h2q3gkuLoop_iends (hS : Std lim) (C : MixCert) {dv sh cs : ℕ}
    (hdv : P[dv]? = some h2q3sDivBody) (hsh : ∀ (lim : Limits) (d X F f : ℕ) (μ : ℕ → ℤ) (live : Set ℤ),
      Std lim → d+4+F ≤ lim.depth → ((8*(X+1)*(F+1) : ℕ) : ℤ) ≤ lim.word →
      IMeets lim P sh d [(X : ℤ),(F : ℤ),(f : ℤ)] μ live (cs*h2q3gDivTime X F)
        (fun ret μ' r' => ret = (propShare X F f : ℤ) ∧ μ' = μ ∧ r' = live))
    (σ : State) (r : Set ℤ) (μ : ℕ → ℤ) (live : Set ℤ)
    (m F L out lg : ℕ) (hd : d+8+F ≤ lim.depth) (hlg : lg = Nat.log 2 (m+1)) (hF : 1 ≤ F)
    (h0 : σ.loc 0 = m) (h1 : σ.loc 1 = F) (h2 : σ.loc 2 = L) (h4 : σ.loc 4 = out)
    (h7 : σ.loc 7 = ((lg+1 : ℕ) : ℤ)) (h15 : σ.loc 15 = ((L+2 : ℕ) : ℤ))
    (hLs : L+1 ≤ C.g.sizes.length) (hUW : (h2q3gUW C m : ℤ) ≤ lim.word)
    (hW : ((8*(m+1)*(F+1) : ℕ) : ℤ) ≤ lim.word)
    (hsp : out+F*(L+2) ≤ lim.space)
    (hinv : h2q3gkuInv (h2q3gkuV C m F L) μ live out 0 σ r) :
    IEnds lim P d (Stmt.for 8 (v 1) (h2q3gkuRow sh dv (h2q3gkuPs C))) σ r
      (F*(cs*h2q3gDivTime m F+(L+1)*(8*(h2q3gkuPs C).length+40*(lg+2)+40)+40+9)+10)
      fun σ' r' => (∀ x, (x < 8 ∨ 15 ≤ x) → σ'.loc x = σ.loc x) ∧
        h2q3gkuInv (h2q3gkuV C m F L) μ live out (F*(L+2)) σ' r' := by
  have hsw := hS.space_le
  have h100 := hS.const_le
  have hFw : (F : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by
    have : F ≤ F*(L+2) := Nat.le_mul_of_pos_right _ (by omega)
    omega : F ≤ lim.space)) hsw
  refine IEnds.for (i := 8) (hi := v 1)
    (fun j σ' r' => (∀ x, (x < 8 ∨ 15 ≤ x) → σ'.loc x = σ.loc x) ∧
      h2q3gkuInv (h2q3gkuV C m F L) μ live out (j*(L+2)) σ' r') F
    (cs*h2q3gDivTime m F+(L+1)*(8*(h2q3gkuPs C).length+40*(lg+2)+40)+40) ?_ ?_ ?_ ?_ hFw ?_
  · refine ⟨fun x hx => ?_, by rw [Nat.zero_mul]; exact hinv⟩
    have h8 : x ≠ 8 := by omega
    simp [Function.update_apply, h8]
  · rintro j σ' r' hj hc ⟨pres, hI⟩
    have g0 : σ'.loc 0 = m := by rw [pres 0 (by omega), h0]
    have g1 : σ'.loc 1 = F := by rw [pres 1 (by omega), h1]
    have g2 : σ'.loc 2 = L := by rw [pres 2 (by omega), h2]
    have g4 : σ'.loc 4 = out := by rw [pres 4 (by omega), h4]
    have g7 : σ'.loc 7 = ((lg+1 : ℕ) : ℤ) := by rw [pres 7 (by omega), h7]
    have g15 : σ'.loc 15 = ((L+2 : ℕ) : ℤ) := by rw [pres 15 (by omega), h15]
    refine (h2q3gkuRow_iends (P := P) (d := d) hS C hdv hsh σ' r' μ live m F L out j lg hd hlg hF
      g0 g1 g2 g4 g7 hc g15 hj hLs hUW hW hsp hI).mono (by omega) ?_
    rintro σ'' r'' ⟨q1, q2⟩
    refine ⟨q1 8 (by omega) |>.trans hc, ?_, ?_⟩
    · intro x hx
      have h8 : x ≠ 8 := by omega
      simp only [Function.update_apply, if_neg h8]
      rw [q1 x (by omega), pres x hx]
    · exact q2
  · rintro σ' r' hc ⟨pres, hI⟩
    exact ⟨pres, hI⟩
  · rintro j σ' r' hj hc ⟨pres, hI⟩
    have g1 : σ'.loc 1 = F := by rw [pres 1 (by omega), h1]
    refine ⟨by simp [Expr.Safe, g1], by simp [Expr.val, g1], reads_reg rfl⟩
  · simp only [Expr.cost]
    generalize cs*h2q3gDivTime m F+(L+1)*(8*(h2q3gkuPs C).length+40*(lg+2)+40)+40 = Rt
    nlinarith

end
end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomKUnits` -/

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

theorem h2q3gku_time (cs len lg F L T DT : ℕ) (hF : 1 ≤ F) :
    (20*lg+120) + 12 + (F*(cs*DT + (L+1)*(8*len+40*(lg+2)+40)+40+9)+10) + (T*(F*(L+2)*32+20)+10)
      ≤ (cs+8*len+250) * ((F+1)*DT + (F+1)*(L+2)*(lg+2)+(T+1)*(F+1)*(L+2)) := by
  have hA : 2 ≤ (F+1)*(L+2) := by nlinarith
  set B := (F+1)*(L+2) with hB
  have h1 : F*(L+1) ≤ B := by nlinarith
  have h2 : F*cs*DT ≤ cs*((F+1)*DT) := by nlinarith [Nat.zero_le (cs*DT)]
  have h3 : F*(L+1)*(8*len+40*(lg+2)+40) ≤ B*(lg+2)*(8*len+80) := by
    have : 8*len+40*(lg+2)+40 ≤ (8*len+80)*(lg+2) := by nlinarith
    calc F*(L+1)*(8*len+40*(lg+2)+40) ≤ B*((8*len+80)*(lg+2)) := Nat.mul_le_mul h1 this
      _ = B*(lg+2)*(8*len+80) := by ring
  have h4 : T*(F*(L+2)*32) ≤ 32*((T+1)*B) := by nlinarith
  have h5 : F*49+10+20*lg+132+T*20+10 ≤ 100*(B*(lg+2)) + 20*((T+1)*B) := by nlinarith
  have e : (T+1)*(F+1)*(L+2) = (T+1)*B := by rw [hB]; ring
  rw [e]
  have k1 : cs*((F+1)*DT) ≤ (cs+8*len+250)*((F+1)*DT) := Nat.mul_le_mul_right _ (by omega)
  have k2 : (8*len+180)*(B*(lg+2)) ≤ (cs+8*len+250)*(B*(lg+2)) := Nat.mul_le_mul_right _ (by omega)
  have k3 : 52*((T+1)*B) ≤ (cs+8*len+250)*((T+1)*B) := Nat.mul_le_mul_right _ (by omega)
  nlinarith

/-- `units(m,F,L,T,out)`: frame `[m,F,L,T,out]`. -/
def h2q3gkuBody (sh dv : ℕ) (ps : List (ℕ × ℕ)) : Stmt :=
  h2q3gkuPre ;;
  .ite (v 3 =' k 0) .skip (Stmt.for 8 (v 1) (h2q3gkuRow sh dv ps) ;; h2q3gkuCopy)

/-- The exact time used. -/
def h2q3gkuTL (cs len lg F L DT : ℕ) : ℕ := F*(cs*DT + (L+1)*(8*len+40*(lg+2)+40)+40+9)+10

def h2q3gkuTC (F L T : ℕ) : ℕ := T*(F*(L+2)*32+20)+10

def h2q3gkuTm (cs len lg F L T DT : ℕ) : ℕ :=
  (20*lg+120) + 12 + h2q3gkuTL cs len lg F L DT + h2q3gkuTC F L T

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3gku_iends (hS : Std lim) (C : MixCert) {dv sh cs : ℕ}
    (hdv : P[dv]? = some h2q3sDivBody) (hsh : ∀ (lim : Limits) (d X F f : ℕ) (μ : ℕ → ℤ) (live : Set ℤ),
      Std lim → d+4+F ≤ lim.depth → ((8*(X+1)*(F+1) : ℕ) : ℤ) ≤ lim.word →
      IMeets lim P sh d [(X : ℤ),(F : ℤ),(f : ℤ)] μ live (cs*h2q3gDivTime X F)
        (fun ret μ' r' => ret = (propShare X F f : ℤ) ∧ μ' = μ ∧ r' = live))
    (m F L T out : ℕ) (μ : ℕ → ℤ) (live : Set ℤ)
    (hd : d+8+F ≤ lim.depth) (hF : 1 ≤ F) (hLs : L+1 ≤ C.g.sizes.length)
    (hw : ((h2q3gUW C m+8*(m+1)*(F+1)+8*(T+1)*(F+1)*(L+2) : ℕ) : ℤ) ≤ lim.word)
    (hsp : out+T*F*(L+2) ≤ lim.space) :
    IEnds lim P d (h2q3gkuBody sh dv (h2q3gkuPs C)) ⟨frame [(m : ℤ),(F : ℤ),(L : ℤ),(T : ℤ),(out : ℤ)], μ⟩ live
      (h2q3gkuTm cs (h2q3gkuPs C).length (Nat.log 2 (m+1)) F L T (h2q3gDivTime m F))
      fun σ' r' => SameOn (fun y => y < out ∨ out+T*F*(L+2) ≤ y) μ σ'.mem ∧ live ⊆ r' ∧
        oracleLightDenseSpan r' out (T*F*(L+2)) ∧
        ∀ τ < T, ∀ f < F, ∀ k < L+2, σ'.mem (out+(τ*F+f)*(L+2)+k) = (h2q3gUnitCell C m F f k : ℤ) := by
  have hsw := hS.space_le
  have h100 := hS.const_le
  have hUWn : h2q3gUW C m ≤ h2q3gUW C m+8*(m+1)*(F+1)+8*(T+1)*(F+1)*(L+2) := by omega
  have hUW : (h2q3gUW C m : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hUWn) hw
  have hWn : 8*(m+1)*(F+1) ≤ h2q3gUW C m+8*(m+1)*(F+1)+8*(T+1)*(F+1)*(L+2) := by omega
  have hW : ((8*(m+1)*(F+1) : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hWn) hw
  have hPn : F*(L+2)+L+2*m+8 ≤ h2q3gUW C m+8*(m+1)*(F+1)+8*(T+1)*(F+1)*(L+2) := by
    nlinarith [Nat.zero_le (h2q3gUW C m), Nat.zero_le (T*F*L), Nat.zero_le (T*F), Nat.zero_le (T*L),
      Nat.zero_le (m*F), Nat.zero_le T, Nat.zero_le (F*L)]
  have hwP : ((F*(L+2)+L+2*m+8 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hPn) hw
  have hpre := h2q3gkuPre_iends (lim := lim) (P := P) (d := d) m F L T out μ live hS hwP
  unfold h2q3gkuBody
  refine IEnds.seq (20*Nat.log 2 (m+1)+120) hpre ?_ (by unfold h2q3gkuTm; omega)
  rintro σ1 r1 ⟨g0, g1, g2, g3, g4, g15, g19, g7, gm, gr⟩
  rw [gr]
  have hcs : (v 3 =' k 0).Safe lim σ1 := ⟨by simp [Expr.Safe], by simp [Expr.Safe]; omega⟩
  refine IEnds.ite hcs (condReads_reg rfl rfl).2 ?_ ?_ (by simp [Cond.cost, Expr.cost]; unfold h2q3gkuTm; omega)
  · intro hh
    have hT0 : T = 0 := by
      simp only [Cond.Holds, Expr.val, g3] at hh; exact_mod_cast hh
    subst hT0
    refine IEnds.skip ⟨fun y _ => by simp [gm], subset_rfl, ?_, by intro τ hτ; omega⟩
    intro i hi0 hi1; simp at hi1; omega
  · intro hh
    have hT1 : 1 ≤ T := by
      by_contra hc
      apply hh
      have : T = 0 := by omega
      simp [Cond.Holds, Expr.val, g3, this]
    have hN : 1 ≤ F*(L+2) := Nat.mul_pos (by omega) (by omega)
    have hTN : T*F*(L+2) = T*(F*(L+2)) := by ring
    have hNT : F*(L+2) ≤ T*(F*(L+2)) := Nat.le_mul_of_pos_left _ (by omega)
    have hsp1 : out+F*(L+2) ≤ lim.space := by omega
    have hinv0 : h2q3gkuInv (h2q3gkuV C m F L) μ live out 0 σ1 live :=
      ⟨fun idx hidx => by omega, fun y _ => by rw [gm], subset_rfl, fun idx hidx => by omega⟩
    have hloop := h2q3gkuLoop_iends (P := P) (d := d) hS C hdv hsh σ1 live μ live m F L out
      (Nat.log 2 (m+1)) hd rfl hF g0 g1 g2 g4 g7 g15 hLs hUW hW hsp1 hinv0
    have hloop' : IEnds lim P d (Stmt.for 8 (v 1) (h2q3gkuRow sh dv (h2q3gkuPs C))) σ1 live
        (h2q3gkuTL cs (h2q3gkuPs C).length (Nat.log 2 (m+1)) F L (h2q3gDivTime m F)) _ := hloop
    refine IEnds.seq _ hloop' ?_ (by simp only [Cond.cost, Expr.cost]; unfold h2q3gkuTm; omega)
    rintro σ2 r2 ⟨pres, i1, i2, i3, i4⟩
    have c3 : σ2.loc 3 = T := by rw [pres 3 (by omega), g3]
    have c4 : σ2.loc 4 = out := by rw [pres 4 (by omega), g4]
    have c19 : σ2.loc 19 = ((F*(L+2) : ℕ) : ℤ) := by rw [pres 19 (by omega), g19]
    have hb0 : ∀ idx < F*(L+2), σ2.mem (out+idx) = h2q3gkuV C m F L idx := fun idx hidx => by
      simpa using i1 idx hidx
    have hr0 : ∀ idx < F*(L+2), ((out+idx : ℕ) : ℤ) ∈ r2 := fun idx hidx => i4 idx hidx
    have hcopy := h2q3gkuCopy_iends (P := P) (d := d) hS (h2q3gkuV C m F L) live out (F*(L+2)) T σ2 r2
      hT1 c3 c4 c19 (by omega) hN i3 hb0 hr0
    have hcopy' : IEnds lim P d h2q3gkuCopy σ2 r2 (h2q3gkuTC F L T) _ := hcopy
    refine hcopy'.mono (by simp only [Cond.cost, Expr.cost]; unfold h2q3gkuTm; omega) ?_
    rintro σ' r' ⟨q1, q2, q3, q4⟩
    refine ⟨fun y hy => ?_, q2, ?_, ?_⟩
    · rw [q1 y (by omega), i2 y (by omega)]
    · intro i hi0 hi1
      obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n := ⟨i.toNat, (Int.toNat_of_nonneg hi0).symm⟩
      have hn : n < T*(F*(L+2)) := by rw [← hTN]; exact_mod_cast hi1
      have := q4 (n/(F*(L+2))) (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hn)) (n%(F*(L+2)))
        (Nat.mod_lt _ (by omega))
      have e : out+n/(F*(L+2))*(F*(L+2))+n%(F*(L+2)) = out+n := by
        have h := Nat.div_add_mod n (F*(L+2))
        rw [Nat.mul_comm (n/(F*(L+2)))]
        omega
      rw [e] at this
      simpa using this
    · intro τ hτ f hf k hk
      have e : out+(τ*F+f)*(L+2)+k = out+τ*(F*(L+2))+(f*(L+2)+k) := by ring
      have hidx : f*(L+2)+k < F*(L+2) := by
        have : (f+1)*(L+2) ≤ F*(L+2) := Nat.mul_le_mul_right _ hf
        have : (f+1)*(L+2) = f*(L+2)+(L+2) := by ring
        omega
      rw [e, q3 τ hτ _ hidx]
      unfold h2q3gkuV
      have d1 : (f*(L+2)+k)/(L+2) = f := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hk, zero_add]
      have d2 : (f*(L+2)+k)%(L+2) = k := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
      rw [d1, d2]

def h2q3gkuPart (C : MixCert) (cs : ℕ) : H2Q3GPart 1 (fun A _ => A.units)
    (fun A P => H2Q3GShareSpec cs A P ∧ H2Q3GDivSpec A P)
    (H2Q3GUnitsSpec C (cs+8*C.g.sizes.length+250)) where
  lib A := [h2q3gkuBody A.share A.div (h2q3gkuPs C)]
  len := 1
  hlen _ := rfl
  ent := ![0]
  spec := by
    intro A P base hown hinst ⟨hsh, hdiv⟩ lim d m F L T out μ live hS hd hF hLs hw hsp
    have hA : A.units = base := by simpa using hown 0
    have hP : P[A.units]? = some (h2q3gkuBody A.share A.div (h2q3gkuPs C)) := by
      rw [hA]; simpa using hinst 0 (by simp)
    refine IMeets.of_body hP ?_
    have hd' : d+8+F ≤ lim.depth := hd
    refine (h2q3gku_iends (P := P) hS C hdiv hsh m F L T out μ live hd' hF hLs hw hsp).mono ?_ ?_
    · have := h2q3gku_time cs (h2q3gkuPs C).length (Nat.log 2 (m+1)) F L T (h2q3gDivTime m F) hF
      rw [h2q3gku_ps_length] at this
      unfold h2q3gkuTm h2q3gkuTL h2q3gkuTC
      rw [h2q3gku_ps_length]
      unfold h2q3gUnitsTime
      exact this
    · rintro σ' r' ⟨h1, h2, h3, h4⟩
      refine ⟨h1, h2, ?_, h4⟩
      simpa using h3

/-- (G8, M) -/
theorem h2q3g_p8_units_done : type_of% @h2q3g_p8_units := fun C cs =>
  ⟨cs+8*C.g.sizes.length+250, ⟨h2q3gkuPart C cs⟩⟩

end
end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomM3` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, geometry existence: the unit specs, `Fits`, and the profile sum
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

/-- The unit `f` of the partition `g`: `n` sites, `h = propShare m F f`, sizes `⌊(Σ take t)·h⌋`. -/
def h2q3gmU (C : MixCert) {S F : ℕ} (g : Fin S → Fin F) (m L : ℕ) (f : Fin F)
    (hh : propShare m F f.val ≤ (h2q3gmUsl g f).length) : UnitSpec where
  n := (h2q3gmUsl g f).length
  h := propShare m F f.val
  L := L
  sizes := h2q3gSizeAt C (propShare m F f.val)
  hzero := h2q3gm_sizeAt_zero C _
  hmono := h2q3gm_sizeAt_mono C _
  hsize := h2q3gm_sizeAt_le C _ _
  hh := hh

theorem h2q3gm_fits {S F : ℕ} (C : MixCert) (g : Fin S → Fin F) (m L : ℕ) (f : Fin F)
    (hh : propShare m F f.val ≤ (h2q3gmUsl g f).length)
    (w b : Fin S → Option (Bool × Bool))
    (hc : (Finset.univ.filter fun i => g i = f ∧ w i = none).card = propShare m F f.val)
    (hd : MixDescends (h2q3gmQw g w f) (h2q3gmQw g b f)) :
    (h2q3gmU C g m L f hh).Fits (h2q3gmQw g w f) (h2q3gmQw g b f) := by
  refine ⟨(h2q3gm_priv_card g w f).trans hc, ?_, hd⟩
  have hc' : (privSet (h2q3gmQw g w f)).card = (h2q3gmU C g m L f hh).h :=
    (h2q3gm_priv_card g w f).trans hc
  unfold UnitSpec.fullPath
  obtain ⟨p, hp, -⟩ := findMaskHistory_spec (List.finRange (h2q3gmU C g m L f hh).n)
    (List.nodup_finRange _) (h2q3gmU C g m L f hh).h
    (by rw [List.toFinset_card_of_nodup (List.nodup_finRange _)]; simp [h2q3gmU]; exact hh)
    (h2q3gmU C g m L f hh).sizes (h2q3gmU C g m L f hh).hzero (h2q3gmU C g m L f hh).hmono
    (h2q3gmU C g m L f hh).L (h2q3gmU C g m L f hh).hsize (privSet (h2q3gmQw g w f))
    (by intro i _; simp) hc'
  exact Option.isSome_iff_exists.mpr ⟨p, hp⟩

/-- Profile sum of a fitting unit: the private sites resolved by `b`. -/
theorem h2q3gm_profile_sum (U : UnitSpec) (q b : Word U.n) (h : U.Fits q b) :
    (∑ d, U.profileOf q b d) = (Finset.univ.filter fun j => q j = none ∧ b j ≠ none).card := by
  obtain ⟨hpriv, hsome, -⟩ := h
  obtain ⟨fp, hfp⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨hmem, hsub⟩ := U.fullPath_spec hfp
  have h0 : histLevel U.L fp 0 = ∅ := by
    apply Finset.card_eq_zero.mp
    rw [U.histLevel_card U.L le_rfl fp hmem 0 (Nat.zero_le _)]
    exact U.hzero
  have := U.card_eq_sum_shell hfp (fun j => q j = none ∧ b j ≠ none) 0 (Nat.zero_le _) (by
    intro i hi
    refine ⟨by simp [privSet, hi.1], ?_⟩
    rw [h0]; simp)
  rw [this]
  apply Finset.sum_congr rfl
  intro d _
  unfold UnitSpec.profileOf resolvedIn
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hs' : i ∈ U.shell q d → q i = none := by
    intro hs
    have := U.shell_sub_priv hfp d hs
    simpa [privSet] using this
  constructor
  · intro h; exact ⟨h.1, hs' h.1, h.2⟩
  · intro h; exact ⟨h.1, h.2.2⟩

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomM4` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, geometry existence: `pick` finds a balanced partition
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

theorem h2q3gm_finRange_val (S : ℕ) : (List.finRange S).map Fin.val = List.range S := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

theorem h2q3gm_range_len (S : ℕ) (P : ℕ → Bool) :
    ((List.range S).filter P).length = (Finset.univ.filter fun i : Fin S => P i.val = true).card := by
  rw [card_filter_univ_eq_countP, List.countP_eq_length_filter, ← h2q3gm_finRange_val,
    List.filter_map, List.length_map]
  simp only [Function.comp_def]
  congr 1
  apply List.filter_congr
  intro x _; simp

/-- The word as letter codes on the flat coordinates. -/
def h2q3gmCode {S : ℕ} (w : Fin S → Option (Bool × Bool)) : ℕ → ℕ :=
  fun j => if h : j < S then h2QLetter (w ⟨j,h⟩) else 0

theorem h2q3gm_letter_zero (o : Option (Bool × Bool)) : h2QLetter o = 0 ↔ o = none := by
  cases o with
  | none => simp [h2QLetter]
  | some p => simp [h2QLetter]

theorem h2q3gm_row_eq (F S τ i : ℕ) (g : Fin S → Fin F) (hg : (h2q3gFam F S)[τ]? = some g)
    (hi : i < S) : h2q3gRow F S τ i = (g ⟨i,hi⟩ : ℕ) := by
  simp [h2q3gRow, hg, hi]

theorem h2q3gm_bal_iff (F S τ : ℕ) (g : Fin S → Fin F) (hg : (h2q3gFam F S)[τ]? = some g)
    (w : Fin S → Option (Bool × Bool)) :
    h2q3gBal S F (fun i => h2q3gRow F S τ i) (h2q3gmCode w) = true ↔
      ∀ f : Fin F, (Finset.univ.filter fun i => g i = f ∧ w i = none).card =
        propShare (Finset.univ.filter fun i => w i = none).card F f.val := by
  have hpriv : ((List.range S).filter fun i => h2q3gmCode w i == 0).length =
      (Finset.univ.filter fun i => w i = none).card := by
    rw [h2q3gm_range_len]
    congr 1; ext i
    simp [h2q3gmCode, i.isLt, h2q3gm_letter_zero]
  have hcnt : ∀ f : ℕ, ((List.range S).filter fun i => h2q3gmCode w i == 0 &&
      h2q3gRow F S τ i == f).length =
      (Finset.univ.filter fun i => (g i : ℕ) = f ∧ w i = none).card := by
    intro f
    rw [h2q3gm_range_len]
    congr 1; ext i
    simp [h2q3gmCode, i.isLt, h2q3gm_letter_zero, h2q3gm_row_eq F S τ i g hg i.isLt, and_comm]
  unfold h2q3gBal
  simp only [hpriv, List.all_eq_true, List.mem_range, beq_iff_eq, hcnt]
  constructor
  · intro h f
    have := h f.val f.isLt
    simpa [Fin.ext_iff] using this
  · intro h f hf
    have := h ⟨f, hf⟩
    simpa [Fin.ext_iff] using this

/-- `pick` returns a partition of the family in which the word is exactly balanced. -/
theorem h2q3gm_pick_spec (F S : ℕ) (hF : 0 < F) (w : Fin S → Option (Bool × Bool)) :
    ∃ g : Fin S → Fin F, (h2q3gFam F S)[h2q3gPick S F (h2q3gFam F S).length
        (fun τ i => h2q3gRow F S τ i) (h2q3gmCode w)]? = some g ∧
      h2q3gPick S F (h2q3gFam F S).length (fun τ i => h2q3gRow F S τ i) (h2q3gmCode w) <
        (h2q3gFam F S).length ∧
      ∀ f : Fin F, (Finset.univ.filter fun i => g i = f ∧ w i = none).card =
        propShare (Finset.univ.filter fun i => w i = none).card F f.val := by
  obtain ⟨-, -, hbal⟩ := balFam_finRange_spec S F hF
  obtain ⟨g0, hg0, hb0⟩ := hbal (Finset.univ.filter fun i => w i = none)
  have hg0' : g0 ∈ h2q3gFam F S := hg0
  obtain ⟨τ0, hτ0⟩ := List.mem_iff_getElem?.mp hg0'
  have hτ0l : τ0 < (h2q3gFam F S).length := by
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at hτ0; simp at hτ0
  have hbal0 : h2q3gBal S F (fun i => h2q3gRow F S τ0 i) (h2q3gmCode w) = true := by
    rw [h2q3gm_bal_iff F S τ0 g0 hτ0 w]
    intro f
    have e : (Finset.univ.filter fun i => g0 i = f ∧ w i = none) =
        (Finset.univ.filter fun i => w i = none).filter (fun i => g0 i = f) := by
      ext i; simp [and_comm]
    rw [e]; exact hb0 f
  unfold h2q3gPick
  have hsome : ((List.range (h2q3gFam F S).length).find? fun τ =>
      h2q3gBal S F (fun i => h2q3gRow F S τ i) (h2q3gmCode w)).isSome = true := by
    rw [List.find?_isSome]
    exact ⟨τ0, List.mem_range.mpr hτ0l, hbal0⟩
  obtain ⟨τ1, hτ1⟩ := Option.isSome_iff_exists.mp hsome
  have h1 := List.mem_of_find?_eq_some hτ1
  have h2 := List.find?_some hτ1
  rw [hτ1]
  simp only [Option.getD_some]
  have hlt := List.mem_range.mp h1
  obtain ⟨g, hg⟩ : ∃ g, (h2q3gFam F S)[τ1]? = some g :=
    ⟨_, List.getElem?_eq_getElem hlt⟩
  exact ⟨g, hg, hlt, (h2q3gm_bal_iff F S τ1 g hg w).mp h2⟩

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomM6` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, geometry existence: counting lemmas for the anchors
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

theorem h2q3gm_card_equiv {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B) (P : A → Prop)
    [DecidablePred P] :
    (Finset.univ.filter fun b : B => P (e.symm b)).card = (Finset.univ.filter P).card := by
  apply Finset.card_bij (fun b _ => e.symm b)
  · intro b hb; simpa using hb
  · intro a _ b _ h; exact e.symm.injective h
  · intro a ha; exact ⟨e a, by simpa using ha, by simp⟩

theorem h2q3gm_fiber_sum {S F : ℕ} (g : Fin S → Fin F) (P : Fin S → Prop) [DecidablePred P] :
    (∑ f : Fin F, (Finset.univ.filter fun i => g i = f ∧ P i).card) =
      (Finset.univ.filter P).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := g) (t := Finset.univ) (by simp)]
  apply Finset.sum_congr rfl
  intro f _
  congr 1; ext i; simp [and_comm]

theorem h2q3gm_ordinary_diff {I : Type} [Fintype I] [DecidableEq I] (q b : I → Option (Bool × Bool))
    (hd : AlignedDescends q b) :
    (ordinaryLeafSites b).card - (ordinaryLeafSites q).card =
      (Finset.univ.filter fun i => q i = none ∧ b i ≠ none).card := by
  have hsub : ordinaryLeafSites q ⊆ ordinaryLeafSites b := by
    intro i hi
    simp only [ordinaryLeafSites, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp hi
    rw [hd i l hl]; rfl
  have e : ordinaryLeafSites b = ordinaryLeafSites q ∪
      (Finset.univ.filter fun i => q i = none ∧ b i ≠ none) := by
    ext i
    simp only [ordinaryLeafSites, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro h
      by_cases hq : (q i).isSome = true
      · exact Or.inl hq
      · right
        refine ⟨by simpa using hq, by intro h'; simp [h'] at h⟩
    · rintro (h | ⟨-, h⟩)
      · obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp h
        rw [hd i l hl]; rfl
      · simpa [Option.isSome_iff_ne_none] using h
  have hdis : Disjoint (ordinaryLeafSites q) (Finset.univ.filter fun i => q i = none ∧ b i ≠ none) := by
    rw [Finset.disjoint_left]
    intro i hi hi2
    simp only [ordinaryLeafSites, Finset.mem_filter, Finset.mem_univ, true_and] at hi hi2
    simp [hi2.1] at hi
  rw [e, Finset.card_union_of_disjoint hdis]
  omega

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomM7` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, geometry existence: the partitions of the family and the global incidence
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

/-- The `τ`-th partition of the family (total, with a default off range). -/
def h2q3gmPart {F : ℕ} (S : ℕ) (hF : 0 < F) (τ : ℕ) : Fin S → Fin F :=
  ((h2q3gFam F S)[τ]?).getD (fun _ => ⟨0, hF⟩)

theorem h2q3gm_part_get {F S τ : ℕ} (hF : 0 < F) (h : τ < (h2q3gFam F S).length) :
    (h2q3gFam F S)[τ]? = some (h2q3gmPart S hF τ) := by
  simp [h2q3gmPart, List.getElem?_eq_getElem h]

theorem h2q3gm_part_mem {F S τ : ℕ} (hF : 0 < F) (h : τ < (h2q3gFam F S).length) :
    h2q3gmPart S hF τ ∈ h2q3gFam F S := by
  rw [List.mem_iff_getElem?]; exact ⟨τ, h2q3gm_part_get hF h⟩

theorem h2q3gm_usl_len_eq {F S τ : ℕ} (hF : 0 < F) (h : τ < (h2q3gFam F S).length) (f : Fin F) :
    (h2q3gmUsl (h2q3gmPart S hF τ) f).length = propShare S F f.val := by
  rw [h2q3gm_usl_len]
  exact (balFam_finRange_spec S F hF).2.1 _ (h2q3gm_part_mem hF h) f

theorem h2q3gm_hh {F S τ : ℕ} (hF : 0 < F) (h : τ < (h2q3gFam F S).length) {m : ℕ} (hm : m ≤ S)
    (f : Fin F) : propShare m F f.val ≤ (h2q3gmUsl (h2q3gmPart S hF τ) f).length := by
  rw [h2q3gm_usl_len_eq hF h]; exact h2q3gm_propShare_mono F m S f.val hm

/-- The anchor equivalence on the flat sites, for a balanced partition. -/
theorem h2q3gm_global (C : MixCert) {S F : ℕ} (g : Fin S → Fin F) (m L : ℕ)
    (hh : ∀ f : Fin F, propShare m F f.val ≤ (h2q3gmUsl g f).length)
    (w b : Fin S → Option (Bool × Bool)) (hcnt : (Finset.univ.filter fun i => w i = none).card = m)
    (hbal : ∀ f : Fin F, (Finset.univ.filter fun i => g i = f ∧ w i = none).card =
        propShare (Finset.univ.filter fun i => w i = none).card F f.val) (a : ℕ) :
    ((∀ f, (h2q3gmU C g m L f (hh f)).Fits (h2q3gmQw g w f) (h2q3gmQw g b f)) ∧
      (∑ f : Fin F, ∑ d, (h2q3gmU C g m L f (hh f)).profileOf (h2q3gmQw g w f) (h2q3gmQw g b f) d)
        = a) ↔
    ((∀ i l, w i = some l → b i = some l) ∧
      (Finset.univ.filter fun i => w i = none ∧ b i ≠ none).card = a) := by
  classical
  constructor
  · rintro ⟨hf, hs⟩
    refine ⟨(h2q3gm_descends g w b).mp fun f => (hf f).2.2, ?_⟩
    rw [← hs]
    rw [← h2q3gm_fiber_sum g (fun i => w i = none ∧ b i ≠ none)]
    apply Finset.sum_congr rfl
    intro f _
    rw [h2q3gm_profile_sum _ _ _ (hf f)]
    first | exact h2q3gm_card_unit g f (fun i => w i = none ∧ b i ≠ none) | exact (h2q3gm_card_unit g f (fun i => w i = none ∧ b i ≠ none)).symm
  · rintro ⟨hd, hs⟩
    have hdf := (h2q3gm_descends g w b).mpr hd
    have hfits : ∀ f, (h2q3gmU C g m L f (hh f)).Fits (h2q3gmQw g w f) (h2q3gmQw g b f) :=
      fun f => h2q3gm_fits C g m L f (hh f) w b (by rw [hbal f, hcnt]) (hdf f)
    refine ⟨hfits, ?_⟩
    rw [← hs, ← h2q3gm_fiber_sum g (fun i => w i = none ∧ b i ≠ none)]
    apply Finset.sum_congr rfl
    intro f _
    rw [h2q3gm_profile_sum _ _ _ (hfits f)]
    first | exact h2q3gm_card_unit g f (fun i => w i = none ∧ b i ≠ none) | exact (h2q3gm_card_unit g f (fun i => w i = none ∧ b i ≠ none)).symm

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomM8` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, geometry existence: the geometry object
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

section

variable (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp)
  (e : D.I ≃ Fin (h2QSites x hp)) (F L nmax : ℕ) (hF : 0 < F)
  (hm : 2*mid x hp ≤ h2QSites x hp) (hnm : ∀ f < F, propShare (h2QSites x hp) F f ≤ nmax)

/-- The unit spec `f` of the partition `τ` of the family. -/
def h2q3gmUnitOf (τ : Fin (h2q3gFam F (h2QSites x hp)).length) (f : Fin F) : UnitSpec :=
  h2q3gmU C (h2q3gmPart (h2QSites x hp) hF τ.val) (2*mid x hp) L f
    (h2q3gm_hh hF τ.isLt hm f)

/-- The unit family of partition `τ`. -/
def h2q3gmFam (τ : Fin (h2q3gFam F (h2QSites x hp)).length) : Mix.UnitFam F where
  L := L
  U := h2q3gmUnitOf C F L hF hm τ
  hL := fun f => rfl
  nmax := nmax
  hn := fun f => by
    show (h2q3gmUsl (h2q3gmPart (h2QSites x hp) hF τ.val) f).length ≤ nmax
    rw [h2q3gm_usl_len_eq hF τ.isLt]; exact hnm f f.isLt

theorem h2q3gm_card_query (z : Fin (x.len*runs x hp)) :
    (Finset.univ.filter fun i : Fin (h2QSites x hp) => D.query z (e.symm i) = none).card =
      2*mid x hp := by
  letI := D.fin
  rw [h2q3gm_card_equiv e (fun a => D.query z a = none)]
  have := (h2Q3K_queryCounts D z).1
  rw [Fintype.card_coe] at this
  convert this using 2
  ext a; simp [alignedBasePrivateSites]

/-- **The geometry** of the explicit family. -/
def h2q3gmGeom (hc : D.AnchorsCapped) : H2MGeom D hc F (h2q3gFam F (h2QSites x hp)).length where
  fam := h2q3gmFam C F L nmax hF hm hnm
  qword τ w := fun f => h2q3gmQw (h2q3gmPart (h2QSites x hp) hF τ.val) (fun i => w (e.symm i)) f
  bw τ β := fun f => h2q3gmQw (h2q3gmPart (h2QSites x hp) hF τ.val) (fun i => β.val (e.symm i)) f
  pick w := ⟨h2q3gPick (h2QSites x hp) F (h2q3gFam F (h2QSites x hp)).length
      (fun τ i => h2q3gRow F (h2QSites x hp) τ i) (h2q3gmCode (fun i => w (e.symm i))),
    (h2q3gm_pick_spec F (h2QSites x hp) hF (fun i => w (e.symm i))).choose_spec.2.1⟩
  anch := by
    intro z β
    letI := D.fin
    letI := D.ord
    obtain ⟨g0, hg0, hlt0, hbal⟩ := h2q3gm_pick_spec F (h2QSites x hp) hF
      (fun i => D.query z (e.symm i))
    set τ := h2q3gPick (h2QSites x hp) F (h2q3gFam F (h2QSites x hp)).length
      (fun τ i => h2q3gRow F (h2QSites x hp) τ i) (h2q3gmCode (fun i => D.query z (e.symm i))) with hτ
    have hgτ : h2q3gmPart (h2QSites x hp) hF τ = g0 := by
      simp [h2q3gmPart, hg0]
    have hcnt := h2q3gm_card_query D e z
    have hbal' : ∀ f : Fin F, (Finset.univ.filter fun i => h2q3gmPart (h2QSites x hp) hF τ i = f ∧
        D.query z (e.symm i) = none).card = propShare (Finset.univ.filter fun i =>
          D.query z (e.symm i) = none).card F f.val := by
      rw [hgτ]; exact hbal
    have hmem := alignedAnchorCappedBase_mem_range D.sites D.cap (D.query z) D.anchor (hc z) β
    have hglob := h2q3gm_global C (h2q3gmPart (h2QSites x hp) hF τ) (2*mid x hp) L
      (fun f => h2q3gm_hh hF hlt0 hm f) (fun i => D.query z (e.symm i)) (fun i => β.val (e.symm i))
      hcnt hbal' D.anchor
    refine Iff.trans hmem (Iff.trans ?_ hglob.symm)
    have hdesc : AlignedDescends (D.query z) β.val ↔
        ∀ i l, D.query z (e.symm i) = some l → β.val (e.symm i) = some l := by
      constructor
      · intro h i l hl; exact h _ l hl
      · intro h a l hl
        have := h (e a) l (by simpa using hl)
        simpa using this
    rw [hdesc]
    constructor
    · rintro ⟨hd, hs⟩
      refine ⟨hd, ?_⟩
      rw [← hs, h2q3gm_ordinary_diff _ _ (hdesc.mpr hd)]
      exact h2q3gm_card_equiv e (fun a => D.query z a = none ∧ β.val a ≠ none)
    · rintro ⟨hd, hs⟩
      refine ⟨hd, ?_⟩
      rw [h2q3gm_ordinary_diff _ _ (hdesc.mpr hd)]
      rw [← h2q3gm_card_equiv e (fun a => D.query z a = none ∧ β.val a ≠ none)]
      exact hs

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomM9` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, geometry existence: the geometry is pinned to the tables
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

theorem h2q3gm_unitSites {S F : ℕ} (g : Fin S → Fin F) (rowf : ℕ → ℤ)
    (hr : ∀ i : Fin S, rowf i.val = ((g i : ℕ) : ℤ)) (f : Fin F) :
    h2MUnitSites S rowf f.val = (h2q3gmUsl g f).map Fin.val := by
  unfold h2MUnitSites h2q3gmUsl
  rw [← h2q3gm_finRange_val, List.filter_map]
  congr 1
  apply List.filter_congr
  intro i _
  simp [hr i, Fin.ext_iff]

theorem h2q3gm_geomAt (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (D : H2ADict x hp) (hc : D.AnchorsCapped) (e : D.I ≃ Fin (h2QSites x hp)) (F L nmax : ℕ)
    (hF : 0 < F) (hm : 2*mid x hp ≤ h2QSites x hp)
    (hnm : ∀ f < F, propShare (h2QSites x hp) F f ≤ nmax) (mem : ℕ → ℤ) (live : Set ℤ)
    (geo r : ℕ)
    (htab : ∃ partTab pickTab unitTab : ℕ,
      Seg mem geo [(F : ℤ),((h2q3gFam F (h2QSites x hp)).length : ℤ),(L : ℤ),(nmax : ℤ),
        (partTab : ℤ),(pickTab : ℤ),(unitTab : ℤ)] ∧
      oracleLightDenseSpan live geo 7 ∧ geo+7 ≤ r ∧
      (∀ τ < (h2q3gFam F (h2QSites x hp)).length, ∀ i < h2QSites x hp,
        mem (partTab+τ*h2QSites x hp+i) = (h2q3gRow F (h2QSites x hp) τ i : ℤ)) ∧
      (∀ z : Fin (h2QReqs x hp), mem (pickTab+z.val) =
        (h2q3gPick (h2QSites x hp) F (h2q3gFam F (h2QSites x hp)).length
          (fun τ i => h2q3gRow F (h2QSites x hp) τ i) (h2q3gWord D e z) : ℤ)) ∧
      (∀ τ < (h2q3gFam F (h2QSites x hp)).length, ∀ f < F, ∀ k < L+2,
        mem (unitTab+(τ*F+f)*(L+2)+k) = (h2q3gUnitCell C (2*mid x hp) F f k : ℤ)) ∧
      partTab+(h2q3gFam F (h2QSites x hp)).length*h2QSites x hp ≤ r ∧
      oracleLightDenseSpan live partTab ((h2q3gFam F (h2QSites x hp)).length*h2QSites x hp) ∧
      pickTab+h2QReqs x hp ≤ r ∧ oracleLightDenseSpan live pickTab (h2QReqs x hp) ∧
      unitTab+(h2q3gFam F (h2QSites x hp)).length*F*(L+2) ≤ r ∧
      oracleLightDenseSpan live unitTab ((h2q3gFam F (h2QSites x hp)).length*F*(L+2))) :
    H2MGeomAt (h2q3gmGeom C D e F L nmax hF hm hnm hc) e mem live geo r := by
  obtain ⟨partTab, pickTab, unitTab, hseg, hspan, hgeo, hA, hB, hCu, h1, h2, h3, h4, h5, h6⟩ := htab
  refine ⟨L, nmax, partTab, pickTab, unitTab, hseg, hspan, hgeo, fun τ => ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_,
    h1, h2, h3, h4, h5, h6⟩
  · intro τ i
    refine ⟨h2q3gmPart (h2QSites x hp) hF τ.val i, ?_⟩
    rw [hA τ.val τ.isLt i i.isLt,
      h2q3gm_row_eq F _ τ.val i _ (h2q3gm_part_get hF τ.isLt) i.isLt]
  · intro τ f
    have hu := h2q3gm_unitSites (h2q3gmPart (h2QSites x hp) hF τ.val)
      (fun i => mem (partTab+τ.val*h2QSites x hp+i)) (fun i => by
        rw [hA τ.val τ.isLt i i.isLt,
          h2q3gm_row_eq F _ τ.val i _ (h2q3gm_part_get hF τ.isLt) i.isLt]) f
    refine ⟨?_, ?_⟩
    · rw [hu, List.length_map]; rfl
    · intro j
      refine ⟨(h2q3gmUsl (h2q3gmPart (h2QSites x hp) hF τ.val) f).get j, ?_, ?_, ?_⟩
      · have hj : j.val < (h2q3gmUsl (h2q3gmPart (h2QSites x hp) hF τ.val) f).length := j.isLt
        rw [hu, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
      · intro w; rfl
      · intro β; rfl
  · intro τ f k hk
    have hk' : k < L+2 := by simp at hk; omega
    have := hCu τ.val τ.isLt f.val f.isLt k hk'
    rw [show ((τ.val*F+f.val)*(L+2)) = (τ.val*F+f.val)*(L+2) from rfl]
    rw [this]
    rcases k with _ | t
    · simp [h2q3gUnitCell]; rfl
    · simp [h2q3gUnitCell]; rfl
  · intro z
    rw [hB z]
    congr 2

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomM10` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, geometry existence: `h2Q3G_geom_ex_done`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

theorem h2Q3G_geom_ex_done : type_of% @h2Q3G_geom_ex := by
  intro C Q ps lim x _ hp hn source plan b hb mem live o hc geo r hAt hT hS
  have hm : 2*mid x hp ≤ h2QSites x hp := by simp only [h2QSites]; omega
  have hfacts := h2q3gm_plan_facts C Q.F x.n (h2QSites x hp) hS
  unfold H2Q3GTabsAt at hT
  dsimp only at hT hfacts ⊢
  generalize h2q3gPlan C Q.F x.n (h2QSites x hp) = pl at hT hfacts ⊢
  obtain ⟨F, T, L, nm⟩ := pl
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hfacts
  dsimp only at h1 h2 h3 h4 h5 h6 hT ⊢
  subst h3
  refine ⟨F, _, h2q3gmGeom C o.D o.e F L nm h1 hm h5 hc, h1, rfl,
    h2q3gm_geomAt C o.D hc o.e F L nm h1 hm h5 mem live geo r hT, h2, fun τ => ⟨h4, h6⟩⟩

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomM11` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, regular set: `Σ propShare = m`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

theorem h2q3gm_sum_range : ∀ (F m : ℕ), 1 ≤ F →
    ∑ f ∈ Finset.range F, propShare m F f = m := by
  intro F
  induction F using Nat.strong_induction_on with
  | _ F ih =>
  intro m hF
  rcases Nat.lt_or_ge F 2 with h1 | h2
  · obtain rfl : F = 1 := by omega
    simp [h2q3gm_ps_le1]
  · have e : F = F/2 + (F-F/2) := by omega
    have hs : ∑ f ∈ Finset.range F, propShare m F f =
        ∑ f ∈ Finset.range (F/2), propShare m F f +
          ∑ f ∈ Finset.range (F-F/2), propShare m F (F/2+f) := by
      conv_lhs => rw [e]
      rw [Finset.sum_range_add]
      conv_lhs => rw [← e]
    rw [hs]
    have a1 : ∑ f ∈ Finset.range (F/2), propShare m F f =
        ∑ f ∈ Finset.range (F/2), propShare (m*(F/2)/F) (F/2) f := by
      apply Finset.sum_congr rfl
      intro f hf
      rw [propShare_ge_two h2, if_pos (Finset.mem_range.mp hf)]
    have a2 : ∑ f ∈ Finset.range (F-F/2), propShare m F (F/2+f) =
        ∑ f ∈ Finset.range (F-F/2), propShare (m-m*(F/2)/F) (F-F/2) f := by
      apply Finset.sum_congr rfl
      intro f hf
      rw [propShare_ge_two h2, if_neg (by omega)]
      congr 1; omega
    rw [a1, a2, ih (F/2) (by omega) _ (by omega), ih (F-F/2) (by omega) _ (by omega)]
    have : m*(F/2)/F ≤ m := by
      apply Nat.div_le_of_le_mul
      calc m*(F/2) ≤ m*F := Nat.mul_le_mul_left _ (Nat.div_le_self _ _)
        _ = F*m := Nat.mul_comm _ _
    omega

theorem h2q3gm_sum_fin (F m : ℕ) (hF : 1 ≤ F) : ∑ f : Fin F, propShare m F f.val = m := by
  rw [Fin.sum_univ_eq_sum_range (fun f => propShare m F f) F]
  exact h2q3gm_sum_range F m hF

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomM12` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, regular set: the unit data of an arbitrary pinned geometry
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

/-- The tables' conclusion, in the shape of `h2q3gm_geomAt`. -/
def H2q3gmTab (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp)
    (e : D.I ≃ Fin (h2QSites x hp)) (F T L nmax : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (geo r : ℕ) :
    Prop :=
  ∃ partTab pickTab unitTab : ℕ,
      Seg mem geo [(F : ℤ),(T : ℤ),(L : ℤ),(nmax : ℤ),
        (partTab : ℤ),(pickTab : ℤ),(unitTab : ℤ)] ∧
      oracleLightDenseSpan live geo 7 ∧ geo+7 ≤ r ∧
      (∀ τ < T, ∀ i < h2QSites x hp,
        mem (partTab+τ*h2QSites x hp+i) = (h2q3gRow F (h2QSites x hp) τ i : ℤ)) ∧
      (∀ z : Fin (h2QReqs x hp), mem (pickTab+z.val) =
        (h2q3gPick (h2QSites x hp) F T
          (fun τ i => h2q3gRow F (h2QSites x hp) τ i) (h2q3gWord D e z) : ℤ)) ∧
      (∀ τ < T, ∀ f < F, ∀ k < L+2,
        mem (unitTab+(τ*F+f)*(L+2)+k) = (h2q3gUnitCell C (2*mid x hp) F f k : ℤ)) ∧
      partTab+T*h2QSites x hp ≤ r ∧
      oracleLightDenseSpan live partTab (T*h2QSites x hp) ∧
      pickTab+h2QReqs x hp ≤ r ∧ oracleLightDenseSpan live pickTab (h2QReqs x hp) ∧
      unitTab+T*F*(L+2) ≤ r ∧ oracleLightDenseSpan live unitTab (T*F*(L+2))

theorem h2q3gm_seg7 {mem : ℕ → ℤ} {a : ℕ} {a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 : ℤ}
    (h : Seg mem a [a0,a1,a2,a3,a4,a5,a6]) (h' : Seg mem a [b0,b1,b2,b3,b4,b5,b6]) :
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 ∧ a5 = b5 ∧ a6 = b6 := by
  have e : ∀ i (hi : i < 7), ([a0,a1,a2,a3,a4,a5,a6] : List ℤ)[i]'(by simpa using hi) =
      ([b0,b1,b2,b3,b4,b5,b6] : List ℤ)[i]'(by simpa using hi) := by
    intro i hi
    rw [← h i (by simpa using hi), ← h' i (by simpa using hi)]
  exact ⟨e 0 (by norm_num), e 1 (by norm_num), e 2 (by norm_num), e 3 (by norm_num),
    e 4 (by norm_num), e 5 (by norm_num), e 6 (by norm_num)⟩

theorem h2q3gm_unit_data (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (D : H2ADict x hp) (hc : D.AnchorsCapped) (e : D.I ≃ Fin (h2QSites x hp))
    {F T : ℕ} (G : H2MGeom D hc F T) (L nmax : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (geo r : ℕ)
    (hF : 0 < F) (hT : T = (h2q3gFam F (h2QSites x hp)).length)
    (htab : H2q3gmTab C D e F T L nmax mem live geo r)
    (hG : H2MGeomAt G e mem live geo r) :
    ∀ τ : Fin T, (G.fam τ).L = L ∧ (G.fam τ).nmax = nmax ∧ ∀ f : Fin F,
      ((G.fam τ).U f).n = propShare (h2QSites x hp) F f.val ∧
      ((G.fam τ).U f).h = propShare (2*mid x hp) F f.val ∧
      ∀ t ≤ L, ((G.fam τ).U f).sizes t = h2q3gSizeAt C (propShare (2*mid x hp) F f.val) t := by
  obtain ⟨pt, kt, ut, hseg, -, -, hA, -, hCu, -⟩ := htab
  obtain ⟨L', nm', pt', kt', ut', hseg', -, -, hLn, -, hrow, hUblk, -⟩ := hG
  obtain ⟨-, -, e3, e4, e5, e6, e7⟩ := h2q3gm_seg7 hseg' hseg
  have hL : L' = L := by exact_mod_cast e3
  have hnm : nm' = nmax := by exact_mod_cast e4
  have hpt : pt' = pt := by exact_mod_cast e5
  have hut : ut' = ut := by exact_mod_cast e7
  subst hL hnm hpt hut
  intro τ
  have hlt : τ.val < (h2q3gFam F (h2QSites x hp)).length := hT ▸ τ.isLt
  refine ⟨(hLn τ).1, (hLn τ).2, fun f => ?_⟩
  have hr : ∀ i : Fin (h2QSites x hp), mem (pt'+τ.val*h2QSites x hp+i.val) =
      ((h2q3gmPart (h2QSites x hp) hF τ.val i : ℕ) : ℤ) := by
    intro i
    rw [hA τ.val τ.isLt i i.isLt,
      h2q3gm_row_eq F _ τ.val i _ (h2q3gm_part_get hF hlt) i.isLt]
  have hu := h2q3gm_unitSites (h2q3gmPart (h2QSites x hp) hF τ.val)
    (fun i => mem (pt'+τ.val*h2QSites x hp+i)) hr f
  refine ⟨?_, ?_, ?_⟩
  · have := (hrow τ f).1
    rw [hu, List.length_map, h2q3gm_usl_len_eq hF hlt] at this
    exact this.symm
  · have h0 := hUblk τ f 0 (by simp)
    have h1 := hCu τ.val τ.isLt f.val f.isLt 0 (by omega)
    simp only [Nat.add_zero] at h0 h1
    simp at h0
    rw [h0] at h1
    simp [h2q3gUnitCell] at h1
    exact_mod_cast h1
  · intro t ht
    have h0 := hUblk τ f (t+1) (by simp; omega)
    have h1 := hCu τ.val τ.isLt f.val f.isLt (t+1) (by omega)
    simp at h0
    rw [h0] at h1
    simp [h2q3gUnitCell] at h1
    exact_mod_cast h1

theorem h2q3gm_T_eq (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (D : H2ADict x hp) (hc : D.AnchorsCapped) (e : D.I ≃ Fin (h2QSites x hp))
    {F T T0 : ℕ} (G : H2MGeom D hc F T) (L nmax : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (geo r : ℕ)
    (htab : H2q3gmTab C D e F T0 L nmax mem live geo r)
    (hG : H2MGeomAt G e mem live geo r) : T = T0 := by
  obtain ⟨pt, kt, ut, hseg, -⟩ := htab
  obtain ⟨L', nm', pt', kt', ut', hseg', -⟩ := hG
  obtain ⟨-, e2, -⟩ := h2q3gm_seg7 hseg' hseg
  exact_mod_cast e2

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomM13` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, regular set: unit words inject into the global bases
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

theorem h2q3gm_card_sigma_priv {F : ℕ} (n : Fin F → ℕ) (b : ∀ f, Word (n f)) :
    (Finset.univ.filter fun σ : (Σ f : Fin F, Fin (n f)) => b σ.1 σ.2 = none).card =
      ∑ f, (privSet (b f)).card := by
  classical
  rw [Finset.card_filter, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro f _
  rw [privSet, Finset.card_filter]

/-- The unit words with `k` private sites inject into the global words with `k` private sites. -/
theorem h2q3gm_inj {I : Type} [Fintype I] [DecidableEq I] {F : ℕ} (g : I → Fin F)
    (n : Fin F → ℕ) (hn : ∀ f, (Finset.univ.filter fun a => g a = f).card = n f) (k : ℕ) :
    ∃ φ : {b : (∀ f, Word (n f)) // (∑ f, (privSet (b f)).card) = k} →
        {β : I → Option (Bool × Bool) // (Finset.univ.filter fun a => β a = none).card = k},
      Function.Injective φ := by
  classical
  have κ : ∀ f, {a // g a = f} ≃ Fin (n f) := fun f =>
    Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype]; exact hn f)
  let E : (Σ f : Fin F, Fin (n f)) ≃ I :=
    (Equiv.sigmaCongrRight fun f => (κ f).symm).trans (Equiv.sigmaFiberEquiv g)
  refine ⟨fun b => ⟨fun a => b.1 (E.symm a).1 (E.symm a).2, ?_⟩, ?_⟩
  · have h1 := h2q3gm_card_equiv E (fun σ => b.1 σ.1 σ.2 = none)
    rw [h1, h2q3gm_card_sigma_priv n b.1]
    exact b.2
  · intro b b' h
    apply Subtype.ext
    funext f j
    have := congrFun (congrArg Subtype.val h) (E ⟨f, j⟩)
    have e : E.symm (E ⟨f, j⟩) = ⟨f, j⟩ := E.symm_apply_apply _
    change b.1 (E.symm (E ⟨f, j⟩)).1 (E.symm (E ⟨f, j⟩)).2 =
      b'.1 (E.symm (E ⟨f, j⟩)).1 (E.symm (E ⟨f, j⟩)).2 at this
    rw [e] at this
    exact this

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomM14` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, regular set: `baseCount ≤ count` from the loose caps
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

/-- Every base with `2·mid-anchor` private sites is within the caps. -/
def H2q3gmLoose {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp) : Prop :=
  letI := D.fin
  letI := D.ord
  ∀ b : D.I → Option (Bool × Bool),
    (Finset.univ.filter fun i => b i = none).card = 2*mid x hp - D.anchor →
    AlignedBaseWithinCaps D.sites D.cap b

theorem h2q3gm_baseCount_le {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp)
    (hloose : H2q3gmLoose D) {F : ℕ} (fam : Mix.UnitFam F) (g : D.I → Fin F)
    (hfib : ∀ f, (@Finset.filter D.I (fun a => g a = f) _ (@Finset.univ D.I D.fin)).card =
      (fam.U f).n)
    (hmass : fam.mass = 2*mid x hp) : fam.baseCount D.anchor ≤ D.count := by
  letI := D.fin
  letI := D.ord
  classical
  obtain ⟨φ, hφ⟩ := h2q3gm_inj g (fun f => (fam.U f).n) hfib (fam.mass - D.anchor)
  let ψ : {β : D.I → Option (Bool × Bool) //
      (Finset.univ.filter fun a => β a = none).card = fam.mass - D.anchor} → D.Base :=
    fun β => ⟨β.1, hloose β.1 (by rw [β.2, hmass])⟩
  have hψ : Function.Injective ψ := by
    intro a b h
    have h' : (ψ a).1 = (ψ b).1 := congrArg Subtype.val h
    exact Subtype.ext h'
  have hrank : Function.Injective D.rank := by
    unfold H2ADict.rank
    exact Equiv.injective _
  have := Fintype.card_le_of_injective (fun b => D.rank (ψ (φ b))) (hrank.comp (hψ.comp hφ))
  refine le_trans (le_of_eq ?_) (le_trans this (le_of_eq (Fintype.card_fin _)))
  rfl

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomM15` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, regular set: asymptotics (the plan is the candidate with `F = Q.F`)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

theorem h2q3gm_guard (x : OracleInst) (N : ℕ) (h612 : 6^12 ≤ N)
    (hreg : h2Regular N (foldedScratchOracleTask.pars x)) : (x.s*x.p)^4 ≤ x.n := by
  obtain ⟨hN, hS, hp2, hP⟩ := hreg
  have ePN : parN (foldedScratchOracleTask.pars x) = x.n := rfl
  have ePP : parP (foldedScratchOracleTask.pars x) = x.p := rfl
  have ePS : parS (foldedScratchOracleTask.pars x) = x.s := rfl
  rw [ePN] at hN hS hP
  rw [ePS] at hS
  rw [ePP] at hp2 hP
  have h612' : 6^12 ≤ x.n := le_trans h612 hN
  have hn2 : 2 ≤ x.n := le_trans (by norm_num) h612'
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
    have : (6:ℝ)^12 ≤ x.n := by exact_mod_cast h612'
    nlinarith [sq_nonneg (x.n : ℝ)]
  linarith

theorem h2q3gm_foldl_le (l : List ℕ) (g : ℕ → ℕ) (a c : ℕ) (ha : a ≤ c) (hg : ∀ f ∈ l, g f ≤ c) :
    l.foldl (fun a f => max a (g f)) a ≤ c := by
  induction l generalizing a with
  | nil => simpa using ha
  | cons x l ih =>
    simp only [List.foldl_cons]
    exact ih _ (max_le ha (hg x (by simp))) (fun f hf => hg f (by simp [hf]))

theorem h2q3gm_ps_le (F : ℕ) : ∀ S f, propShare S F f ≤ S := by
  induction F using Nat.strong_induction_on with
  | _ F ih =>
    intro S f
    by_cases hF : F ≤ 1
    · rw [h2q3gm_ps_le1 hF]
    · rw [propShare_ge_two (by omega)]
      have h1 : S*(F/2)/F ≤ S := by
        apply Nat.div_le_of_le_mul
        calc S*(F/2) ≤ S*F := Nat.mul_le_mul_left _ (Nat.div_le_self _ _)
          _ = F*S := Nat.mul_comm _ _
      split_ifs
      · exact le_trans (ih (F/2) (by omega) _ _) h1
      · exact le_trans (ih (F-F/2) (by omega) _ _) (Nat.sub_le _ _)

theorem h2q3gm_nmax_le (S F : ℕ) : h2q3gNmax S F ≤ S :=
  h2q3gm_foldl_le _ _ _ _ (Nat.zero_le _) (fun f _ => h2q3gm_ps_le F S f)

theorem h2q3gm_asym (C : MixCert) (F Nh : ℕ) (hF : 0 < F) : ∃ N₁ : ℕ,
    ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p),
      h2Regular N₁ (foldedScratchOracleTask.pars x) →
      (x.s*x.p)^4 ≤ x.n ∧ F ≤ h2q3gFcap x.n ∧ F*(Nh+1) ≤ mid x hp ∧
      F ≤ h2QSites x hp ∧
      (h2q3gFam F (h2QSites x hp)).length * (h2q3gNmax (h2QSites x hp) F+1)^
        (F*(C.g.sizes.length-1+1)) ≤ x.n+h2QSites x hp+1 := by
  set K := F*(C.g.sizes.length+2) with hK
  obtain ⟨M1, hM1⟩ := h2Q3_poly_le_two_pow ((22 : ℝ)^K) K (s := 1) one_pos
  obtain ⟨N2, hN2⟩ := h2Q3_mid_large (F*(Nh+1))
  refine ⟨max (6^12) (max N2 (max (2^(2^F)) (2^M1))), ?_⟩
  intro x _ hp hreg
  have hN := hreg.1
  have hN' : max (6^12) (max N2 (max (2^(2^F)) (2^M1))) ≤ x.n := hN
  have h612 : 6^12 ≤ x.n := le_trans (le_max_left _ _) hN'
  have hN2' : N2 ≤ x.n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN'
  have hF2 : 2^(2^F) ≤ x.n :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN'
  have hM2 : 2^M1 ≤ x.n :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN'
  have hg := h2q3gm_guard x _ (le_max_left _ _) hreg
  have hS0 : 1 ≤ x.s := by
    have := (fullFoldWitnessBlock_bounds (show 1 ≤ x.n by omega)).2.2.1
    have hs : x.s = fullFoldWitnessBlock x.n := hreg.2.1
    omega
  have hp1 : 1 < x.p := by have := hreg.2.2.1; exact this
  have hmid : F*(Nh+1) ≤ mid x hp := hN2 x hp hN2' hreg.2.1
  obtain ⟨hsb1, hsb2⟩ := h2q3gk4_sites_bounds x hp
  obtain ⟨-, hmidl⟩ := h2q3gk4_mid_le_log x hp hg hS0 hp1
  have hlogF : F ≤ h2q3gFcap x.n := by
    unfold h2q3gFcap
    apply Nat.le_log_of_pow_le (by norm_num)
    exact Nat.le_log_of_pow_le (by norm_num) hF2
  have hM : M1 ≤ Nat.log 2 x.n := Nat.le_log_of_pow_le (by norm_num) hM2
  refine ⟨hg, hlogF, hmid, by nlinarith, ?_⟩
  set m := Nat.log 2 x.n with hm
  set S := h2QSites x hp with hSd
  have hSle : S+1 ≤ 22*(m+1) := by omega
  have hT := balFam_length_le F hF (List.finRange S)
  rw [List.length_finRange] at hT
  have hT' : (h2q3gFam F S).length ≤ (22*(m+1))^(F-1) := by
    refine hT.trans (Nat.pow_le_pow_left ?_ _)
    omega
  have hnm : h2q3gNmax S F+1 ≤ 22*(m+1) := by have := h2q3gm_nmax_le S F; omega
  have hpow : (22*(m+1))^K ≤ x.n := by
    have h1 := hM1 m hM
    have h2 : (2:ℝ)^((1:ℝ)*(m:ℝ)) ≤ x.n := by
      rw [one_mul, Real.rpow_natCast]
      exact_mod_cast Nat.pow_log_le_self 2 (show x.n ≠ 0 by omega)
    have h3 : ((22*(m+1))^K : ℝ) ≤ x.n := by
      calc ((22*(m+1))^K : ℝ) = 22^K*((m:ℝ)+1)^K := by rw [mul_pow]
        _ ≤ _ := h1
        _ ≤ _ := h2
    exact_mod_cast h3
  calc (h2q3gFam F S).length * (h2q3gNmax S F+1)^(F*(C.g.sizes.length-1+1))
      ≤ (22*(m+1))^(F-1) * (22*(m+1))^(F*(C.g.sizes.length-1+1)) :=
        Nat.mul_le_mul hT' (Nat.pow_le_pow_left hnm _)
    _ = (22*(m+1))^(F-1+F*(C.g.sizes.length-1+1)) := (pow_add _ _ _).symm
    _ ≤ (22*(m+1))^K := by
        apply Nat.pow_le_pow_right (by omega)
        have h1 : F*(C.g.sizes.length-1+1) ≤ F*(C.g.sizes.length+1) :=
          Nat.mul_le_mul_left _ (by omega)
        have h2 : F*(C.g.sizes.length+2) = F*(C.g.sizes.length+1)+F := by ring
        omega
    _ ≤ x.n := hpow
    _ ≤ _ := by omega

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomM16` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, regular set: scalar clauses of `UnitMatches`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

theorem h2q3gm_floor_cast (q : ℚ) : ⌊((q : ℚ) : ℝ)⌋₊ = ⌊q⌋₊ := by
  rw [← Int.floor_toNat, ← Int.floor_toNat, Rat.floor_cast]

theorem h2q3gm_sizeAt_real (C : MixCert) (h t : ℕ) :
    h2q3gSizeAt C h t = ⌊(((C.g.sizes.take t).sum : ℚ) : ℝ)*(h : ℝ)⌋₊ := by
  unfold h2q3gSizeAt
  rw [← h2q3gm_floor_cast]
  congr 1
  push_cast; ring

theorem h2q3gm_anchor_clause (M anchor : ℕ) (v : ℚ) (hv : v = 8024864471460624/10^17)
    (h1 : anchor ≤ selectorLowFullFoldCutoff M) (h2 : selectorLowFullFoldCutoff M ≤ anchor+1) :
    |(anchor : ℝ)-(v : ℝ)*((2*M : ℕ) : ℝ)| ≤ 2 := by
  unfold selectorLowFullFoldCutoff at h1 h2
  set q := 2*M*8024864471460624/10^17 with hq
  have hlo : q*10^17 ≤ 2*M*8024864471460624 := Nat.div_mul_le_self _ _
  have hhi : 2*M*8024864471460624 < (q+1)*10^17 := by
    have := Nat.lt_div_mul_add (a := 2*M*8024864471460624) (b := 10^17) (by norm_num)
    omega
  have hlo' : (q : ℝ)*10^17 ≤ 2*M*8024864471460624 := by exact_mod_cast hlo
  have hhi' : (2*M*8024864471460624 : ℝ) < ((q:ℝ)+1)*10^17 := by exact_mod_cast hhi
  have hvr : (v : ℝ) = 8024864471460624/10^17 := by rw [hv]; push_cast; ring
  have ha1 : (anchor : ℝ) ≤ q+1 := by exact_mod_cast (by omega : anchor ≤ q+1)
  have ha2 : (q : ℝ) ≤ anchor := by exact_mod_cast (by omega : q ≤ anchor)
  rw [hvr]
  push_cast
  have e : (8024864471460624/10^17 : ℝ)*(2*M) = 2*M*8024864471460624/10^17 := by ring
  have hX1 : (q:ℝ) ≤ 2*M*8024864471460624/10^17 := by
    rw [le_div_iff₀ (by norm_num)]; exact hlo'
  have hX2 : 2*M*8024864471460624/10^17 < (q:ℝ)+1 := by
    rw [div_lt_iff₀ (by norm_num)]; exact hhi'
  rw [e, abs_le]
  constructor <;> linarith

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomM17` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, regular set: `h2q3gm_regular_of` (and the stub with the caps clause)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

/-- `propShare` is large and balanced. -/
theorem h2q3gm_share_lower (F m f Nh : ℕ) (hF : 1 ≤ F) (hm : 2*F*(Nh+1) ≤ m) :
    Nh ≤ propShare m F f := by
  have h := umfix_propShare_dev F m f hF
  have h1 := (abs_le.mp h).1
  by_contra hlt
  push_neg at hlt
  have h2 : ((propShare m F f : ℕ) : ℤ)+1 ≤ (Nh : ℤ) := by exact_mod_cast hlt
  have hF0 : (0 : ℤ) ≤ F := by positivity
  have h3 := mul_le_mul_of_nonneg_left h2 hF0
  have hm' : ((2*F*(Nh+1) : ℕ) : ℤ) ≤ m := by exact_mod_cast hm
  push_cast at hm'
  nlinarith

theorem h2q3gm_share_spread (F m f f' : ℕ) (hF : 1 ≤ F) :
    propShare m F f ≤ propShare m F f' + 1 := by
  have h := umfix_propShare_dev F m f hF
  have h' := umfix_propShare_dev F m f' hF
  have h1 := (abs_le.mp h).2
  have h2 := (abs_le.mp h').1
  by_contra hlt
  push_neg at hlt
  have h3 : ((propShare m F f' : ℕ) : ℤ)+2 ≤ (propShare m F f : ℕ) := by exact_mod_cast hlt
  have hF0 : (0 : ℤ) ≤ F := by positivity
  have h4 := mul_le_mul_of_nonneg_left h3 hF0
  have hF1 : (1 : ℤ) ≤ F := by exact_mod_cast hF
  nlinarith

theorem h2q3gm_regular_of (C : MixCert) (Q : H2MDictReq) (hF : 0 < Q.F) : ∃ N₀ : ℕ, ∀ N, N₀ ≤ N →
    ∀ (ps : PlanStage) {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem : ℕ → ℤ) (live : Set ℤ) (o : H2Q3GObj x hp) (hc : o.D.AnchorsCapped) (geo r : ℕ)
    {F T : ℕ} (G : H2MGeom o.D hc F T),
    H2ADictAt ps o.D lim hn source plan b hb mem live o.ra o.fra →
    H2q3gmLoose o.D →
    H2Q3GTabsAt C Q.F o.D o.e mem live geo r → H2MGeomAt G o.e mem live geo r →
    F = (h2q3gPlan C Q.F x.n (h2QSites x hp)).F →
    h2Regular N (foldedScratchOracleTask.pars x) →
    H2MDictPack Q.U Q.Cp Q.Cs Q.η o.D → selectorLowFullFoldCutoff (mid x hp) ≤ o.D.anchor+1 →
    F = Q.F ∧ G.Sized ∧ (∀ τ f, Q.Nh ≤ ((G.fam τ).U f).h) ∧
      (∀ τ, UnitMatches C (G.fam τ) o.D.anchor) ∧ H2MDictPack Q.U Q.Cp Q.Cs Q.η o.D := by
  obtain ⟨N₁, hN₁⟩ := h2q3gm_asym C Q.F Q.Nh hF
  refine ⟨N₁, fun N hN ps lim x _ hp hn source plan b hb mem live o hc geo r F T G
    hAt hLoose hTab hG hFe hreg hPack hLo => ?_⟩
  have hreg1 : h2Regular N₁ (foldedScratchOracleTask.pars x) :=
    ⟨hN.trans hreg.1, hreg.2.1, hreg.2.2.1, hreg.2.2.2⟩
  obtain ⟨hg, hFc, hmid, hFS, hcap⟩ := hN₁ x hp hreg1
  set S := h2QSites x hp with hSd
  have hS0 : 0 < S := by omega
  have hsz := h2q3gm_sizes_pos C
  have hpl : h2q3gPlan C Q.F x.n S =
      ⟨Q.F, (h2q3gFam Q.F S).length, C.g.sizes.length-1, h2q3gNmax S Q.F⟩ := by
    simp only [h2q3gPlan]
    have e1 : max 1 (min (min Q.F (h2q3gFcap x.n)) S) = Q.F := by omega
    rw [e1, if_pos hcap]
  rw [hpl] at hFe
  obtain rfl : F = Q.F := hFe
  have hTab' : H2q3gmTab C o.D o.e Q.F (h2q3gFam Q.F S).length (C.g.sizes.length-1)
      (h2q3gNmax S Q.F) mem live geo r := by
    have := hTab
    unfold H2Q3GTabsAt at this
    rw [hpl] at this
    exact this
  obtain rfl := h2q3gm_T_eq C o.D hc o.e G _ _ mem live geo r hTab' hG
  have hdata := h2q3gm_unit_data C o.D hc o.e G _ _ mem live geo r hF rfl hTab' hG
  have hm2 : 2*Q.F*(Q.Nh+1) ≤ 2*mid x hp := by nlinarith
  have hmass : ∀ τ, (G.fam τ).mass = 2*mid x hp := by
    intro τ
    unfold Mix.UnitFam.mass
    rw [Finset.sum_congr rfl (fun f _ => (hdata τ).2.2 f |>.2.1)]
    exact h2q3gm_sum_fin Q.F _ hF
  obtain ⟨ctx, -, -, -, -, -, -, -, -, hanc, -, -⟩ := hAt
  refine ⟨rfl, ⟨?_, hmass, ?_, ?_⟩, ?_, ?_, hPack⟩
  · letI := o.D.fin
    have hc' : Fintype.card o.D.I = S := (Fintype.card_congr o.e).trans (Fintype.card_fin _)
    rw [hc']
    have := (balFam_finRange_spec S Q.F hF).1
    simpa [h2q3gFam] using this
  · intro τ
    letI := o.D.fin
    have hlt : τ.val < (h2q3gFam Q.F S).length := τ.isLt
    refine h2q3gm_baseCount_le o.D hLoose (G.fam τ) (fun a => h2q3gmPart S hF τ.val (o.e a)) ?_
      (hmass τ)
    intro f
    have h1 := h2q3gm_card_equiv o.e (fun a => h2q3gmPart S hF τ.val (o.e a) = f)
    simp only [Equiv.apply_symm_apply] at h1
    rw [← h1, (hdata τ).2.2 f |>.1, ← h2q3gm_usl_len_eq hF hlt f, h2q3gm_usl_len]
  · intro τ
    rw [(hdata τ).2.1]
    have := h2q3gm_nmax_le S Q.F
    have := (h2q3gk4_sites_bounds x hp).2
    rw [hmass τ]
    omega
  · intro τ f
    rw [(hdata τ).2.2 f |>.2.1]
    exact h2q3gm_share_lower Q.F _ f.val Q.Nh hF hm2
  · intro τ
    have hd := hdata τ
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hd.1]; omega
    · intro f t ht
      rw [hd.1] at ht
      rw [(hd.2.2 f).2.2 t ht, (hd.2.2 f).2.1, h2q3gm_sizeAt_real]
    · rw [hmass τ]
      exact h2q3gm_anchor_clause (mid x hp) o.D.anchor C.g.v C.hvq hanc hLo
    · intro f
      rw [(hd.2.2 f).1, hmass τ, umfix_c_cast C.g.c C.hcq]
      have := umfix_sites_clause (10107/1000 : ℝ) (by norm_num) (mid x hp) Q.F f.val hF
      rw [← umfix_sites_eq x hp] at this
      exact this
    · intro f f'
      rw [(hd.2.2 f).2.1, (hd.2.2 f').2.1]
      exact h2q3gm_share_spread Q.F _ _ _ hF

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomM18` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3: `h2Q3G_regular_done`
-/

namespace APSPResearch
namespace Frontier

noncomputable section

theorem h2Q3G_regular_done : type_of% @h2Q3G_regular := by
  intro C Q hF
  obtain ⟨N₀, h⟩ := h2q3gm_regular_of C Q hF
  exact ⟨N₀, h⟩

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictWordsMathCount` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Dict words math: `h2q3w_count`
-/

namespace APSPResearch
namespace Frontier

open Filter Light Light.Filter2 APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

open Classical in
theorem h2q3w_sum_cast (a b : ℕ) (h : a = b) (cap : ℕ) :
    (∑ code : Fin (2 ^ Fintype.card (Fin a)), alignedMaskBlockSize
      (fun _ : Unit => (Finset.univ : Finset (Fin a))) (fun _ => cap) code) =
    ∑ code : Fin (2 ^ Fintype.card (Fin b)), alignedMaskBlockSize
      (fun _ : Unit => (Finset.univ : Finset (Fin b))) (fun _ => cap) code := by
  subst h; rfl

theorem h2q3w_sites_eq (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) :
    h2QSites x hp = 2*⌈(10107/1000 : ℝ)*(mid x hp : ℝ)⌉₊ := by
  have h1 : mid x hp ≤ ⌈(10107/1000 : ℝ)*(mid x hp : ℝ)⌉₊ := by
    have : (mid x hp : ℝ) ≤ (10107/1000 : ℝ)*(mid x hp : ℝ) := by
      nlinarith [(Nat.cast_nonneg (mid x hp) : (0 : ℝ) ≤ mid x hp)]
    exact_mod_cast this.trans (Nat.le_ceil _)
  unfold h2QSites outer
  omega

theorem h2q3w_count_eq (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ)
    (hn : 0 < x.n) (tags cols : ℕ) (req job : Fin (x.len*runs x hp) → ℕ) :
    (h2q3wDict x hp source hn 0 tags cols req job).count =
      ∑ code : Fin (2 ^ Fintype.card (Fin (2*⌈(10107/1000 : ℝ)*(mid x hp : ℝ)⌉₊))),
        alignedMaskBlockSize (fun _ : Unit => (Finset.univ : Finset (Fin (2*⌈(10107/1000 : ℝ)*(mid x hp : ℝ)⌉₊))))
          (fun _ => ⌊(1-8024864471460624/10^17 : ℝ)*(2*(mid x hp : ℝ))⌋₊) code := by
  classical
  have := h2q3w_sum_cast (h2QSites x hp) _ (h2q3w_sites_eq x hp) (h2q3wCap x hp)
  have h0 : (h2q3wDict x hp source hn 0 tags cols req job).count =
      ∑ code : Fin (2 ^ Fintype.card (Fin (h2QSites x hp))), alignedMaskBlockSize
        (fun _ : Unit => (Finset.univ : Finset (Fin (h2QSites x hp)))) (fun _ => h2q3wCap x hp) code := by
    unfold H2ADict.count
    refine Finset.sum_congr rfl fun code _ => ?_
    congr 1
  exact h0.trans this

theorem h2q3w_count_done : type_of% @h2q3w_count := by
  refine ⟨1, one_pos, ?_⟩
  intro U η Cp hη hU0 hU1
  obtain ⟨C, hC0, hCev⟩ := selectorWitnessPhysicalInventory_le (η/2) (by positivity)
  obtain ⟨M₁, hM₁⟩ := h2Q3_poly_le_two_pow (50*(C+1)) 1 (s := η) hη
  obtain ⟨N₂, hN₂⟩ := h2Q3_mid_large M₁
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp hCev
  obtain ⟨N₄, hN₄⟩ := eventually_atTop.mp h2q3w_fit_ev
  refine ⟨max (max N₂ N₃) (max N₄ 2), ?_⟩
  intro x _ hp hn source tags cols req job hReg hF
  obtain ⟨hNn, hSblk, hp2, hpn⟩ := hReg
  have hS : x.s = fullFoldWitnessBlock x.n := hSblk
  have hNn' : max (max N₂ N₃) (max N₄ 2) ≤ x.n := hNn
  have hmM : M₁ ≤ mid x hp := hN₂ x hp (by omega) hS
  have hW := hN₄ x.n (by omega) x hp rfl hS hp2 hpn
  have hInv := hN₃ x.n (by omega) x hp 0 rfl hS
  dsimp only at hInv
  have hcount := h2q3w_count_eq x hp source hn tags cols req job
  have key : (walshNativeBlockCount x.n x.s : ℝ)*((h2q3wBands x hp : ℕ) : ℝ)^2*
      (((h2q3wDict x hp source hn 0 tags cols req job).count : ℕ) : ℝ) ≤
      C*((walshNativeBlockCount x.n x.s*x.n*x.n : ℕ) : ℝ)*x.p*
        ((2 : ℝ)^(2*mid x hp))^(η/2-savedHighProductPrimeGain) := by
    rw [hcount]
    exact hInv hW
  obtain ⟨-,-,-,-,-,hTC⟩ := hF
  set Dm : ℝ := (2 : ℝ)^(2*mid x hp : ℕ) with hDm
  set reqs : ℝ := ((walshNativeBlockCount x.n x.s*x.n*x.n : ℕ) : ℝ) with hreqs
  set cnt : ℝ := (((h2q3wDict x hp source hn 0 tags cols req job).count : ℕ) : ℝ) with hcnt
  set J : ℝ := (walshNativeBlockCount x.n x.s : ℝ) with hJ
  set B : ℝ := ((h2q3wBands x hp : ℕ) : ℝ) with hB
  obtain ⟨r, hr⟩ : ∃ r, r = runs x hp := ⟨_, rfl⟩
  have hTC' : (tags : ℝ)*cols ≤ 2*(J*B^2*(r : ℝ)) := by
    rw [← hr] at hTC
    have : ((tags*cols : ℕ) : ℝ) ≤ ((2*(walshNativeBlockCount x.n x.s*h2q3wBands x hp^2*r) : ℕ) : ℝ) :=
      by exact_mod_cast hTC
    push_cast at this
    exact this
  have hcnt0 : 0 ≤ cnt := Nat.cast_nonneg _
  have hJ0 : 0 ≤ J := Nat.cast_nonneg _
  have hDm0 : 0 < Dm := by positivity
  have hm0 : (0 : ℝ) ≤ (mid x hp : ℝ) := Nat.cast_nonneg _
  have hruns : (r : ℝ) ≤ 22*(mid x hp : ℝ)+3 := by
    have := pack_runs_le hp
    rw [← hr] at this
    have h2 : (r : ℝ) ≤ ((11*(2*mid x hp)+3 : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h2
    linarith
  have hpoly := hM₁ (mid x hp) hmM
  have hDmη : Dm^(η/2) = (2 : ℝ)^((mid x hp : ℝ)*η) := by
    rw [hDm, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    push_cast
    ring_nf
  have habs : 2*(r : ℝ)*C ≤ Dm^(η/2) := by
    rw [hDmη]
    refine le_trans ?_ (by simpa [mul_comm] using hpoly)
    have : (0 : ℝ) ≤ C := hC0
    nlinarith
  have hsplit : Dm^(η-savedHighProductPrimeGain) = Dm^(η/2)*Dm^(η/2-savedHighProductPrimeGain) := by
    rw [← Real.rpow_add hDm0]; congr 1; ring
  have hpos : 0 ≤ reqs*x.p*Dm^(η/2-savedHighProductPrimeGain) := by positivity
  calc (tags : ℝ)*cols*cnt ≤ 2*(J*B^2*(r : ℝ))*cnt :=
        mul_le_mul_of_nonneg_right hTC' hcnt0
    _ = 2*(r : ℝ)*(J*B^2*cnt) := by ring
    _ ≤ 2*(r : ℝ)*(C*reqs*x.p*Dm^(η/2-savedHighProductPrimeGain)) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = (2*(r : ℝ)*C)*(reqs*x.p*Dm^(η/2-savedHighProductPrimeGain)) := by ring
    _ ≤ Dm^(η/2)*(reqs*x.p*Dm^(η/2-savedHighProductPrimeGain)) :=
        mul_le_mul_of_nonneg_right habs hpos
    _ = 1*reqs*x.p*Dm^(η-savedHighProductPrimeGain) := by rw [hsplit]; ring

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2q3w_count_done

end

/-! ### merged from `FrontierH2_Q3_Marg` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, b2' `marg`: sub-skeleton of `frontierH2Q3O_marg`

`frontierH2Q3O_marg_of_parts : type_of% @frontierH2Q3O_marg` is proved here from two native
stages (`H2QStage.seq`):

| part | stage | size |
|---|---|---|
| `frontierH2Q3M_fill` | `H2Q3ORoutes → H2Q3MVals`, **proved** here from the fill kit (`FrontierH2_Q3_MargFmt` specs, `FrontierH2_Q3_MargParts` stubs), the regular-set cost `h2Q3M_cost` and the caps `h2Q3M_caps` | (parts) |
| `frontierH2Q3M_pack` | `H2Q3MVals → H2Q3OMarg`. The record `[fr,rd,ng,grp',rOff,aOff]`; `H2MTabsAt` from the new records and the route and anchor lists of `H2Q3ORoutesAt'` (`0 < keys` by `h2Q3Owner_keys_pos`). | S |
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-! ## The fill kit -/

/-- All fill parts with their constants (the reused samples parts at `A.toS`). -/
structure H2Q3MKit (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage) where
  c3b : ℕ
  c7a : ℕ
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
  c4 : ℕ
  c5 : ℕ
  c6 : ℕ
  c7 : ℕ
  c8 : ℕ
  c9 : ℕ
  c10 : ℕ
  c11 : ℕ
  X3b : H2Q3MPart 1 (fun A _ => A.consts) (fun _ _ => True) (fun A P => H2Q3SConstSpec c3b A.toS P)
  X7a : H2Q3MPart 2 (fun A => ![A.valid, A.ctx]) (fun A P => H2Q3SConstSpec c3b A.toS P)
    (fun A P => H2Q3SClassSpec C c7a A.toS P)
  X1 : H2Q3MPart 1 (fun A _ => A.glob) (fun _ _ => True) (H2Q3MGlobSpec C Q Nb M ε ps c1)
  X2 : H2Q3MPart 1 (fun A _ => A.bases) (fun _ _ => True) (H2Q3MBasesSpec C Q Nb M ε ps c2)
  X3 : H2Q3MPart 1 (fun A _ => A.bidx) (fun _ _ => True) (H2Q3MBidxSpec c3)
  X4 : H2Q3MPart 1 (fun A _ => A.keyTab) (fun _ _ => True) (H2Q3MKeyTabSpec c4)
  X5 : H2Q3MPart 1 (fun A _ => A.umap) (fun _ _ => True) (H2Q3MUmapSpec c5)
  X6 : H2Q3MPart 1 (fun A _ => A.agg) (fun _ _ => True) (H2Q3MAggSpec c6)
  X7 : H2Q3MPart 1 (fun A _ => A.kpass) (fun _ _ => True) (H2Q3MKpassSpec c7)
  X8 : H2Q3MPart 1 (fun A _ => A.kron) (fun A P => H2Q3MKpassSpec c7 A P) (H2Q3MKronSpec c8)
  X9 : H2Q3MPart 1 (fun A _ => A.copy) (fun _ _ => True) (H2Q3MCopySpec c9)
  X10 : H2Q3MPart 1 (fun A _ => A.run)
    (fun A P => H2Q3MBasesSpec C Q Nb M ε ps c2 A P ∧ H2Q3MBidxSpec c3 A P ∧
      H2Q3MKeyTabSpec c4 A P ∧ H2Q3MUmapSpec c5 A P ∧ H2Q3MAggSpec c6 A P ∧
      H2Q3MKronSpec c8 A P ∧ H2Q3MCopySpec c9 A P)
    (H2Q3MRunSpec C Q Nb M ε ps c10)
  X11 : H2Q3MPart 1 (fun A _ => A.driver)
    (fun A P => H2Q3MGlobSpec C Q Nb M ε ps c1 A P ∧ H2Q3SClassSpec C c7a A.toS P ∧
      H2Q3MRunSpec C Q Nb M ε ps c10 A P)
    (H2Q3MDriverSpec C Q Nb M ε ps c11)

/-- (proved) The kit from the parts. -/
theorem h2Q3M_kit (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage) :
    Nonempty (H2Q3MKit C Q Nb M ε ps) := by
  obtain ⟨c3b, ⟨X3b⟩⟩ := h2Q3S_p3b_consts
  obtain ⟨c7a, ⟨X7a⟩⟩ := h2Q3S_p7a_class C c3b
  obtain ⟨c1, ⟨X1⟩⟩ := h2Q3M_m1_glob C Q Nb M ε ps
  obtain ⟨c2, ⟨X2⟩⟩ := h2Q3M_m2_bases C Q Nb M ε ps
  obtain ⟨c3, ⟨X3⟩⟩ := h2Q3M_m3_bidx
  obtain ⟨c4, ⟨X4⟩⟩ := h2Q3M_m4_keyTab
  obtain ⟨c5, ⟨X5⟩⟩ := h2Q3M_m5_umap
  obtain ⟨c6, ⟨X6⟩⟩ := h2Q3M_m6_agg
  obtain ⟨c7, ⟨X7⟩⟩ := h2Q3M_m7_kpass
  obtain ⟨c8, ⟨X8⟩⟩ := h2Q3M_m8_kron c7
  obtain ⟨c9, ⟨X9⟩⟩ := h2Q3M_m9_copy
  obtain ⟨c10, ⟨X10⟩⟩ := h2Q3M_m10_run C Q Nb M ε ps c2 c3 c4 c5 c6 c8 c9
  obtain ⟨c11, ⟨X11⟩⟩ := h2Q3M_m11_driver C Q Nb M ε ps c1 c7a c10
  exact ⟨⟨c3b,c7a,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,X3b.toM,X7a.toM,X1,X2,X3,X4,X5,X6,X7,X8,X9,
    X10,X11⟩⟩

namespace H2Q3MKit

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  (K : H2Q3MKit C Q Nb M ε ps)

/-- Slot offsets of the thirteen libraries. -/
def o2 : ℕ := K.X3b.len
def o3 : ℕ := K.o2+K.X7a.len
def o4 : ℕ := K.o3+K.X1.len
def o5 : ℕ := K.o4+K.X2.len
def o6 : ℕ := K.o5+K.X3.len
def o7 : ℕ := K.o6+K.X4.len
def o8 : ℕ := K.o7+K.X5.len
def o9 : ℕ := K.o8+K.X6.len
def o10 : ℕ := K.o9+K.X7.len
def o11 : ℕ := K.o10+K.X8.len
def o12 : ℕ := K.o11+K.X9.len
def o13 : ℕ := K.o12+K.X10.len

/-- The address record of the library at `base`. -/
def addr (base : ℕ) : H2Q3MAddr where
  consts := base+K.X3b.ent 0
  valid := base+K.o2+K.X7a.ent 0
  ctx := base+K.o2+K.X7a.ent 1
  glob := base+K.o3+K.X1.ent 0
  bases := base+K.o4+K.X2.ent 0
  bidx := base+K.o5+K.X3.ent 0
  keyTab := base+K.o6+K.X4.ent 0
  umap := base+K.o7+K.X5.ent 0
  agg := base+K.o8+K.X6.ent 0
  kpass := base+K.o9+K.X7.ent 0
  kron := base+K.o10+K.X8.ent 0
  copy := base+K.o11+K.X9.ent 0
  run := base+K.o12+K.X10.ent 0
  driver := base+K.o13+K.X11.ent 0

/-- The linked library at `base`. -/
def lib (base : ℕ) : Program :=
  K.X3b.lib (K.addr base) ++ (K.X7a.lib (K.addr base) ++ (K.X1.lib (K.addr base) ++
    (K.X2.lib (K.addr base) ++ (K.X3.lib (K.addr base) ++ (K.X4.lib (K.addr base) ++
    (K.X5.lib (K.addr base) ++ (K.X6.lib (K.addr base) ++ (K.X7.lib (K.addr base) ++
    (K.X8.lib (K.addr base) ++ (K.X9.lib (K.addr base) ++ (K.X10.lib (K.addr base) ++
    K.X11.lib (K.addr base))))))))))))

/-- (proved) The linked library meets the driver specification. -/
theorem driver_spec {P : Program} {base : ℕ} (h : Installed P base (K.lib base)) :
    H2Q3MDriverSpec C Q Nb M ε ps K.c11 (K.addr base) P := by
  set A := K.addr base with hA
  unfold lib at h
  obtain ⟨h3b, h⟩ := h2Q3S_installed_append h
  obtain ⟨h7a, h⟩ := h2Q3S_installed_append h
  obtain ⟨h1, h⟩ := h2Q3S_installed_append h
  obtain ⟨h2, h⟩ := h2Q3S_installed_append h
  obtain ⟨h3, h⟩ := h2Q3S_installed_append h
  obtain ⟨h4, h⟩ := h2Q3S_installed_append h
  obtain ⟨h5, h⟩ := h2Q3S_installed_append h
  obtain ⟨h6, h⟩ := h2Q3S_installed_append h
  obtain ⟨h7, h⟩ := h2Q3S_installed_append h
  obtain ⟨h8, h⟩ := h2Q3S_installed_append h
  obtain ⟨h9, h⟩ := h2Q3S_installed_append h
  obtain ⟨h10, h11⟩ := h2Q3S_installed_append h
  simp only [K.X3b.hlen, K.X7a.hlen, K.X1.hlen, K.X2.hlen, K.X3.hlen, K.X4.hlen, K.X5.hlen,
    K.X6.hlen, K.X7.hlen, K.X8.hlen, K.X9.hlen, K.X10.hlen] at h7a h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have g3b : H2Q3SConstSpec K.c3b A.toS P := K.X3b.spec A P base (fun i => by fin_cases i; rfl) h3b
    trivial
  have g7a : H2Q3SClassSpec C K.c7a A.toS P := K.X7a.spec A P (base+K.o2)
    (fun i => by fin_cases i <;> rfl) (h2Q3S_installed_eq (by simp only [o2]) h7a) g3b
  have g1 : H2Q3MGlobSpec C Q Nb M ε ps K.c1 A P := K.X1.spec A P (base+K.o3)
    (fun i => by fin_cases i; rfl) (h2Q3S_installed_eq (by simp only [o2, o3]; omega) h1) trivial
  have g2 : H2Q3MBasesSpec C Q Nb M ε ps K.c2 A P := K.X2.spec A P (base+K.o4)
    (fun i => by fin_cases i; rfl) (h2Q3S_installed_eq (by simp only [o2, o3, o4]; omega) h2) trivial
  have g3 : H2Q3MBidxSpec K.c3 A P := K.X3.spec A P (base+K.o5) (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4, o5]; omega) h3) trivial
  have g4 : H2Q3MKeyTabSpec K.c4 A P := K.X4.spec A P (base+K.o6) (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4, o5, o6]; omega) h4) trivial
  have g5 : H2Q3MUmapSpec K.c5 A P := K.X5.spec A P (base+K.o7) (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4, o5, o6, o7]; omega) h5) trivial
  have g6 : H2Q3MAggSpec K.c6 A P := K.X6.spec A P (base+K.o8) (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4, o5, o6, o7, o8]; omega) h6) trivial
  have g7 : H2Q3MKpassSpec K.c7 A P := K.X7.spec A P (base+K.o9) (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4, o5, o6, o7, o8, o9]; omega) h7) trivial
  have g8 : H2Q3MKronSpec K.c8 A P := K.X8.spec A P (base+K.o10) (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4, o5, o6, o7, o8, o9, o10]; omega) h8) g7
  have g9 : H2Q3MCopySpec K.c9 A P := K.X9.spec A P (base+K.o11) (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4, o5, o6, o7, o8, o9, o10, o11]; omega) h9) trivial
  have g10 : H2Q3MRunSpec C Q Nb M ε ps K.c10 A P := K.X10.spec A P (base+K.o12)
    (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12]; omega) h10)
    ⟨g2, g3, g4, g5, g6, g8, g9⟩
  exact K.X11.spec A P (base+K.o13) (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13]; omega)
      h11) ⟨g1, g7a, g10⟩

end H2Q3MKit

/-! ## The fill stage -/

set_option maxHeartbeats 4000000 in
/-- (proved) The fill stage from the kit, the regular-set cost and the caps. -/
def h2Q3MStage (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)
    (K : H2Q3MKit C Q Nb M ε ps) (K₁ N s k : ℕ)
    (hcost : ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (o : H2Q3MObj C x hp), o.Rec Q Nb M ε ps lim hn source plan b hb mem live →
      h2Regular N (foldedScratchOracleTask.pars x) →
      h2Q3MFillWork C o.G o.sel o.smp o.O o.L o.ng o.NC ≤
        K₁*(h2Env (foldedScratchOracleTask.pars x)+1))
    (hcap : ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (o : H2Q3MObj C x hp), o.Rec Q Nb M ε ps lim hn source plan b hb mem live →
      h2Q3MFillWork C o.G o.sel o.smp o.O o.L o.ng o.NC ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      h2Q3MFillCells o.G C o.sel o.smp o.O o.ng ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      5^(h2QSites x hp+1) ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      (0 < o.T → h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) o.L ≤
        polyBound s k (foldedScratchOracleTask.pars x)) ∧
      (∀ t < o.D.tags, ∀ r < o.D.count, ∀ k' < o.D.cols,
        (o.D.count+1)*((mem (o.D.cell t r k')).natAbs+1) ≤
          polyBound s k (foldedScratchOracleTask.pars x)) ∧
      (∑ s', o.O.keys (o.gs s')*o.D.cols) ≤ polyBound h2Q3VolK h2Q3VolK [x.n]) :
    H2QStage (H2Q3ORoutes C Q Nb M ε ps) (H2Q3MVals C Q Nb M ε ps) where
  lib := K.lib
  entry := K.o13+K.X11.ent 0
  K := K.c11*(K₁+1)
  N := N
  g pars := K.c11*(polyBound s k pars+1)
  need pars := ⟨polyBound (s+7) k pars, polyBound (s+7) k pars, 6⟩
  need_poly := ⟨s+7, k, fun pars => ⟨le_rfl, le_rfl, by
    show 6 ≤ polyBound (s+7) k pars
    have := h2Q3S_polyBound_ge (s+7) k pars
    have h7 : 2^7 ≤ 2^(s+7) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega⟩⟩
  spec base P hInst lim d x _ hp hn source plan b hb mem live r fr hPre hNeed := by
    obtain ⟨rd,frd,cat,sh,pre,pol,smpT,ng,grp,rOff,aOff,L,nmax,NC,D,hc,F,T,G,sel,entC,smp,hreq,
      hSeg,hSpan,hrfr,hBase,hPolAt,hPolGood,hSmpAt,hSmpGood,hRoutes,hNC⟩ := hPre
    obtain ⟨gs,slot,descPtr,keyPtr,rl,sk,rPtr,aPtr,hR'⟩ := hRoutes
    let o : H2Q3MObj C x hp := ⟨D,hc,F,T,G,sel,entC,smp,hreq,L,nmax,NC,rd,frd,cat,sh,pre,pol,smpT,
      ng,grp,rOff,aOff,gs,slot,descPtr,keyPtr,rl,sk,rPtr,aPtr,r,fr⟩
    have hRec : o.Rec Q Nb M ε ps lim hn source plan b hb mem live :=
      ⟨hSeg,hSpan,hrfr,hBase,hPolAt,hPolGood,hSmpAt,hSmpGood,hR',hNC⟩
    obtain ⟨hWk, hCl, h5, hOW, hBk, hVol⟩ := hcap lim x hp hn source plan b hb mem live o hRec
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
        (by show fr+_ ≤ _; have := hCl.trans hle; omega)
        (hwd _ h5) (fun t ht r hr k' hk => hwd _ (hBk t ht r hr k' hk)) (fun hT => hwd _ (hOW hT)) hVol
    have hc' : r'+3 ≤ fr+h2Q3MFillCells o.G C o.sel o.smp o.O o.ng := hcells
    have hc2 := hCl.trans hle
    refine ⟨body, ?_, out, t, live', r', r'+3, ?_, hexec, hret, hfr, by omega,
      (show r'+3 ≤ fr+polyBound (s+7) k pars by omega), hrec,
      hlive, hkeep, hVals⟩
    · simpa [H2Q3MKit.addr, Nat.add_assoc] using hbody
    · unfold h2Clock
      split_ifs with hRg
      · have hWk' : h2Q3MFillWork C o.G o.sel o.smp o.O o.L o.ng o.NC ≤ K₁*(h2Env pars+1) :=
          hcost lim x hp hn source plan b hb mem live o hRec hRg
        have h2 := Nat.mul_le_mul_left K.c11 (Nat.add_le_add_right hWk' 1)
        rw [Nat.add_zero]
        have h4 : K.c11*(K₁*(h2Env pars+1)+1) ≤ K.c11*(K₁+1)*(h2Env pars+1) := by
          rw [Nat.mul_assoc]; apply Nat.mul_le_mul_left; nlinarith
        omega
      · beta_reduce
        have h2 := Nat.mul_le_mul_left K.c11 (Nat.add_le_add_right hWk 1)
        have h3 := Nat.le_add_left (K.c11*(polyBound s k pars+1)) (K.c11*(K₁+1)*(h2Env pars+1))
        omega

/-! ## The native stages -/

/-- (fill, proved from the parts) The group records and the compressed operands. -/
theorem frontierH2Q3M_fill (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (hε : 0 < ε) (hε1 : ε ≤ 1/10^11) (hFε : h2Q3MargConst C ≤ ε*Q.F) :
    ∃ K₀ : ℕ, ∀ KM N₀ : ℕ, H2Q3OMargCost C Q.Cp Q.Cs M Q.F Q.Nh ε KM N₀ →
      Q.U = M.U → Q.η = ε/4 →
      ∃ S : H2QStage (H2Q3ORoutes C Q Nb M ε ps) (H2Q3MVals C Q Nb M ε ps), S.K ≤ K₀*(KM+1) := by
  obtain ⟨K₁, N₁, hcost⟩ := h2Q3M_cost C Q Nb M ε ps hε hε1 hFε
  obtain ⟨s, k, hcap⟩ := h2Q3M_caps C Q Nb M ε ps
  obtain ⟨K⟩ := h2Q3M_kit C Q Nb M ε ps
  refine ⟨K.c11*(K₁+1), fun KM N₀ hMC hU hη => ⟨h2Q3MStage C Q Nb M ε ps K (K₁*(KM+1))
    (max N₁ (max Q.N (max Nb (max M.N N₀)))) s k
    (fun lim x _ hp hn source plan b hb mem live o hR hRg =>
      hcost KM N₀ hMC hU hη lim x hp hn source plan b hb mem live o hR hRg) hcap, ?_⟩⟩
  show K.c11*(K₁*(KM+1)+1) ≤ K.c11*(K₁+1)*(KM+1)
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  nlinarith

/-- (pack, native S) The record `[fr,rd,ng,grp',rOff,aOff]` and `H2MTabsAt`. -/
theorem frontierH2Q3M_pack (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) : Nonempty (H2QStage (H2Q3MVals C Q Nb M ε ps) (H2Q3OMarg C Q Nb M ε ps)) := by
  sorry

/-! ## Composition (proved) -/

theorem frontierH2Q3O_marg_of_parts : type_of% @frontierH2Q3O_marg :=
  fun C Q Nb M ε ps hε hε1 hFε => by
  obtain ⟨K₀, hF⟩ := frontierH2Q3M_fill C Q Nb M ε ps hε hε1 hFε
  obtain ⟨Sp⟩ := frontierH2Q3M_pack C Q Nb M ε ps
  refine ⟨K₀+Sp.K+20, fun KM N₀ hMC hU hη => ?_⟩
  obtain ⟨S, hS⟩ := hF KM N₀ hMC hU hη
  refine ⟨S.seq Sp, ?_⟩
  show S.K+Sp.K+20 ≤ (K₀+Sp.K+20)*(KM+1)
  nlinarith

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierH2Q3O_marg_of_parts

end

/-! ### merged from `FrontierH2_Q3_MargM5Arith` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `umap` (M5): arithmetic of the word size and the cost
-/

namespace APSPResearch
namespace Frontier

theorem m5_bern (n : ℕ) : ∀ m, 1 + m*(n+1) ≤ (n+2)^m
  | 0 => by simp
  | m+1 => by
    have ih := m5_bern n m
    rw [pow_succ]
    have := Nat.mul_le_mul_right (n+2) ih
    nlinarith [Nat.zero_le (m*n*n), Nat.zero_le (m*n), Nat.zero_le m, Nat.zero_le n]

theorem m5_unitWord_ge (n L : ℕ) : 5^n ≤ h2Q3SUnitWord n L ∧ n*(L+3)+200 ≤ h2Q3SUnitWord n L := by
  unfold h2Q3SUnitWord
  have h2 : 2^(14*n+10) ≥ 2^(14*n) * 1024 := by
    rw [pow_add]; norm_num
  have hp : 5^n ≤ 2^(14*n) := by
    calc 5^n ≤ 8^n := Nat.pow_le_pow_left (by norm_num) n
      _ = 2^(3*n) := by rw [pow_mul]; norm_num
      _ ≤ 2^(14*n) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hb := m5_bern n (L+8)
  have hq : 2^(14*n) ≥ 1 := Nat.one_le_two_pow
  have h1024 : 2^(14*n+10) ≥ 1024 := by nlinarith
  constructor
  · calc 5^n ≤ 2^(14*n) := hp
      _ ≤ (n+2)^(L+8)*2^(14*n+10) := by
        have : 1 ≤ (n+2)^(L+8) := Nat.one_le_pow _ _ (by omega)
        nlinarith
  · calc n*(L+3)+200 ≤ (1 + (L+8)*(n+1))*1024 := by nlinarith
      _ ≤ (n+2)^(L+8)*2^(14*n+10) := Nat.mul_le_mul hb h1024

theorem m5_cost_aux (n L j din cat X : ℕ) (hj : j ≤ L) (hX1 : n+L+2 ≤ X)
    (hX3 : L*(700*n+520)+400*n+410 ≤ 1100*X) :
    (160*n+900) + ((L+1)*50+10) + (5^n*(800*n+440) +
        din*(cat*(j*(700*n+520)+400*n+410)+40) + 10) ≤ 3300*(X*(5^n+(din+1)*(cat+1))) := by
  have h1 : (160*n+900) + ((L+1)*50+10) + 10 ≤ 1100*X := by omega
  have h2 : 5^n*(800*n+440) ≤ 1100*X*5^n := by
    have : 800*n+440 ≤ 1100*X := by omega
    calc 5^n*(800*n+440) ≤ 5^n*(1100*X) := Nat.mul_le_mul_left _ this
      _ = 1100*X*5^n := by ring
  have h3 : j*(700*n+520)+400*n+410 ≤ 1100*X := by
    have hjl : j*(700*n+520) ≤ L*(700*n+520) := Nat.mul_le_mul_right _ hj
    exact le_trans (Nat.add_le_add_right (Nat.add_le_add_right hjl (400*n)) 410) hX3
  have hX2 : 1 ≤ X := by omega
  have h4 : din*(cat*(j*(700*n+520)+400*n+410)+40) ≤ 1100*X*((din+1)*(cat+1)) := by
    have e1 : cat*(j*(700*n+520)+400*n+410) ≤ cat*(1100*X) := Nat.mul_le_mul_left _ h3
    have e2 : cat*(1100*X)+40 ≤ (cat+1)*(1100*X) := by rw [Nat.add_mul, Nat.one_mul]; omega
    calc din*(cat*(j*(700*n+520)+400*n+410)+40) ≤ din*((cat+1)*(1100*X)) :=
          Nat.mul_le_mul_left _ (le_trans (Nat.add_le_add_right e1 40) e2)
      _ ≤ (din+1)*((cat+1)*(1100*X)) := Nat.mul_le_mul_right _ (by omega)
      _ = 1100*X*((din+1)*(cat+1)) := by ring
  have h5 : 1100*X ≤ 1100*X*((din+1)*(cat+1)) := by
    have : 1 ≤ (din+1)*(cat+1) := Nat.mul_pos (by omega) (by omega)
    exact Nat.le_mul_of_pos_right _ this
  have e1 : 1100*X*5^n = 1100*(X*5^n) := by ring
  have e2' : 1100*X*((din+1)*(cat+1)) = 1100*(X*((din+1)*(cat+1))) := by ring
  have e3 : 3300*(X*(5^n+(din+1)*(cat+1))) = 3300*(X*5^n) + 3300*(X*((din+1)*(cat+1))) := by ring
  rw [e3]
  rw [e1] at h2
  rw [e2'] at h4 h5
  generalize X*5^n = a at *
  generalize X*((din+1)*(cat+1)) = b at *
  omega

theorem m5_cost_le (n L j din cat : ℕ) (hj : j ≤ L) :
    (160*n+900) + ((L+1)*50+10) + (5^n*(800*n+440) +
        din*(cat*(j*(700*n+520)+400*n+410)+40) + 10) ≤
      3300*((n+1)*(L+2)*(5^n+(din+1)*(cat+1))) := by
  refine m5_cost_aux n L j din cat ((n+1)*(L+2)) hj ?_ ?_
  · nlinarith [Nat.zero_le (n*L)]
  · nlinarith [Nat.zero_le (n*L)]

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM7Math` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `kpass` (M7): the reindexing of the input cells

STATUS (M7 kpass, IN PROGRESS; not yet `h2Q3M_m7_kpass_done`). Design: (1) flag scan `h2q3m7Z`
(m = 0 or another dim 0 => only store `dp+f := m`, no products, so no overflow); (2) `h2q3m7U`
products lo/hi/din; store dim; `Pn = lo*m*hi`; zero-fill; (3) scatter `h2q3m7S` = four nested loops
(h<hi, i<din, l<lo, p<cat) accumulating `x[l+lo*(i+din*h)]` into `a'+l+lo*(j+m*h)` (j = map entry,
skipped if < 0). Files: M7Math (reindex n <-> (l,i,h)), M7Rad (mixed radix split), M7Dec (`m7_rad_dec`,
`m7_prod_split`), M7Fin (`m7_final`: scattered sum = `∑ cnt*z`, PROVED), M7Code (code), M7Step
(`m7_pstep`: one p-step, PROVED), M7Inv (`M7I` invariant, `m7_inv_step`, PROVED), M7Loops
(`m7_partial` word bound, `M7Ctx`). TODO: p/l/i/h loops over `M7I`, surjectivity of `rad` onto
`range ∏new` (to turn the spec's word bound into `m7B` bounds), flag/unit scans, zero fill,
assembly + Part (`H2Q3MPart 1 (fun A _ => A.kpass)`, lib [h2q3m7Body]).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Finset

theorem h2q3m7_reindex {M : Type*} [AddCommMonoid M] (lo din hi : ℕ) (G : ℕ → ℕ → ℕ → M) :
    ∑ n ∈ range (lo*din*hi), G (n%lo) ((n/lo)%din) (n/(lo*din)) =
      ∑ h ∈ range hi, ∑ i ∈ range din, ∑ l ∈ range lo, G l i h := by
  rcases Nat.eq_zero_or_pos lo with rfl | hlo
  · simp
  rcases Nat.eq_zero_or_pos din with rfl | hdin
  · simp
  have e : ∑ h ∈ range hi, ∑ i ∈ range din, ∑ l ∈ range lo, G l i h =
      ∑ x ∈ range hi ×ˢ (range din ×ˢ range lo), G x.2.2 x.2.1 x.1 := by
    rw [Finset.sum_product]; refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_product]
  rw [e]
  refine Finset.sum_nbij' (fun n => (n/(lo*din), (n/lo)%din, n%lo))
    (fun x => x.2.2 + lo*(x.2.1 + din*x.1)) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    have hn := Finset.mem_range.mp hn
    simp only [Finset.mem_product, Finset.mem_range]
    refine ⟨?_, Nat.mod_lt _ hdin, Nat.mod_lt _ hlo⟩
    exact (Nat.div_lt_iff_lt_mul (Nat.mul_pos hlo hdin)).mpr (by linarith [hn, show lo*din*hi = hi*(lo*din) by ring])
  · rintro ⟨h, i, l⟩ hx
    simp only [Finset.mem_product, Finset.mem_range] at hx ⊢
    obtain ⟨h1, h2, h3⟩ := hx
    have : l + lo*(i+din*h) < lo*din*hi := by
      have e1 : l + lo*(i+din*h) ≤ lo - 1 + lo*(din - 1 + din*h) := by
        have := Nat.mul_le_mul_left lo (show i + din*h ≤ din - 1 + din*h by omega)
        omega
      have e2 : lo - 1 + lo*(din - 1 + din*(hi-1)) + 1 = lo*din*hi := by
        obtain ⟨a, rfl⟩ : ∃ a, lo = a+1 := ⟨lo-1, by omega⟩
        obtain ⟨b, rfl⟩ : ∃ b, din = b+1 := ⟨din-1, by omega⟩
        obtain ⟨c, rfl⟩ : ∃ c, hi = c+1 := ⟨hi-1, by omega⟩
        simp only [Nat.add_sub_cancel]; ring
      have e3 : din*h ≤ din*(hi-1) := Nat.mul_le_mul_left _ (by omega)
      have e4 := Nat.mul_le_mul_left lo (show din - 1 + din*h ≤ din - 1 + din*(hi-1) by omega)
      omega
    exact this
  · intro n hn
    have hlo' := Nat.pos_of_ne_zero (by omega : lo ≠ 0)
    simp only
    have h1 := Nat.div_add_mod n lo
    have h2 := Nat.div_add_mod (n/lo) din
    rw [Nat.div_div_eq_div_mul] at h2
    have h3 : n/lo = (n/lo)%din + din*(n/(lo*din)) := by omega
    rw [← h3]; omega
  · rintro ⟨h, i, l⟩ hx
    simp only [Finset.mem_product, Finset.mem_range] at hx
    obtain ⟨h1, h2, h3⟩ := hx
    simp only
    have e1 : (l + lo*(i+din*h))/lo = i + din*h := by
      rw [Nat.add_mul_div_left _ _ hlo, Nat.div_eq_of_lt h3]; simp
    have e2 : (l + lo*(i+din*h))%lo = l := by
      rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt h3
    have e3 : (i + din*h)%din = i := by
      rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt h2
    have e4 : (i + din*h)/din = h := by
      rw [Nat.add_mul_div_left _ _ hdin, Nat.div_eq_of_lt h2]; simp
    rw [← Nat.div_div_eq_div_mul, e1, e2, e3, e4]
  · intro n hn
    simp only

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM7Rad` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `kpass` (M7): the mixed radix split at one unit
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Finset

/-- A mixed radix number built from digits `K` below the bounds `D` (from index `s`) is below the
product of the bounds. -/
theorem h2q3m7_mixed_lt (D K : ℕ → ℕ) (s : ℕ) :
    ∀ e, s ≤ e → (∀ g, s ≤ g → g < e → K g < D g) →
      ∑ g ∈ Ico s e, K g * ∏ g' ∈ Ico s g, D g' < ∏ g' ∈ Ico s e, D g' := by
  intro e hse
  induction e, hse using Nat.le_induction with
  | base => intro _; simp
  | succ e hse ih =>
    intro h
    have ih := ih (fun g h1 h2 => h g h1 (by omega))
    have hk := h e hse (by omega)
    rw [Finset.sum_Ico_succ_top hse, Finset.prod_Ico_succ_top hse]
    have h3 : (K e + 1) * (∏ g' ∈ Ico s e, D g') ≤ D e * (∏ g' ∈ Ico s e, D g') :=
      Nat.mul_le_mul_right _ hk
    nlinarith [ih, h3]

theorem h2q3m7_rad_split (D K : ℕ → ℕ) (F f : ℕ) (hf : f < F) :
    ∑ g ∈ range F, K g * ∏ g' ∈ range g, D g' =
      (∑ g ∈ range f, K g * ∏ g' ∈ range g, D g') +
        (∏ g' ∈ range f, D g') * (K f + D f * ∑ g ∈ Ico (f+1) F,
          K g * ∏ g' ∈ Ico (f+1) g, D g') := by
  rw [← Finset.sum_range_add_sum_Ico _ (show f ≤ F by omega),
    Finset.sum_eq_sum_Ico_succ_bot hf]
  have e1 : ∀ g ∈ Ico (f+1) F, K g * ∏ g' ∈ range g, D g' =
      (∏ g' ∈ range f, D g') * D f * (K g * ∏ g' ∈ Ico (f+1) g, D g') := by
    intro g hg
    have hg := Finset.mem_Ico.mp hg
    rw [← Finset.prod_range_mul_prod_Ico D (show f+1 ≤ g by omega), Finset.prod_range_succ]
    ring
  rw [Finset.sum_congr rfl e1, ← Finset.mul_sum]
  ring

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM7Dec` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `kpass` (M7): the radix decomposition around one unit
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Finset

section

variable {F : ℕ}

def m7Dn (dims : Fin F → ℕ) : ℕ → ℕ := fun g => if h : g < F then dims ⟨g, h⟩ else 1
def m7Kn (k : Fin F → ℕ) : ℕ → ℕ := fun g => if h : g < F then k ⟨g, h⟩ else 0

/-- The part of the radix below / above unit `f`. -/
def m7Lo (dims : Fin F → ℕ) (f : ℕ) : ℕ := ∏ g ∈ range f, m7Dn dims g
def m7L (dims : Fin F → ℕ) (k : Fin F → ℕ) (f : ℕ) : ℕ :=
  ∑ g ∈ range f, m7Kn k g * ∏ g' ∈ range g, m7Dn dims g'
def m7Hi (dims : Fin F → ℕ) (f : ℕ) : ℕ := ∏ g ∈ Ico (f+1) F, m7Dn dims g
def m7H (dims : Fin F → ℕ) (k : Fin F → ℕ) (f : ℕ) : ℕ :=
  ∑ g ∈ Ico (f+1) F, m7Kn k g * ∏ g' ∈ Ico (f+1) g, m7Dn dims g'

theorem m7_rad_dec (dims k : Fin F → ℕ) (f : Fin F) (x : ℕ) :
    h2Q3MRad (Function.update dims f x) k =
      m7L dims k f + m7Lo dims f * (k f + x * m7H dims k f) := by
  rw [h2q3m9_rad]
  have hD : ∀ g, m7Dn (Function.update dims f x) g = if g = f.val then x else m7Dn dims g := by
    intro g
    by_cases hg : g < F
    · by_cases h : g = f.val
      · subst h; simp [m7Dn, hg]
      · have : (⟨g, hg⟩ : Fin F) ≠ f := fun e => h (by rw [← e])
        simp [m7Dn, hg, h, Function.update_of_ne this]
    · have : g ≠ f.val := by have := f.2; omega
      simp [m7Dn, hg, this]
  have hK : ∀ g, (if h : g < F then k ⟨g, h⟩ else 0) = m7Kn k g := fun g => rfl
  have hD' : ∀ g, (if h : g < F then Function.update dims f x ⟨g, h⟩ else 1) =
      m7Dn (Function.update dims f x) g := fun g => rfl
  simp only [hK, hD']
  rw [h2q3m7_rad_split (m7Dn (Function.update dims f x)) (m7Kn k) F f f.2]
  have e1 : ∑ g ∈ range f, m7Kn k g * ∏ g' ∈ range g, m7Dn (Function.update dims f x) g' =
      m7L dims k f := by
    refine Finset.sum_congr rfl fun g hg => ?_
    have hg := Finset.mem_range.mp hg
    congr 1
    refine Finset.prod_congr rfl fun g' hg' => ?_
    have := Finset.mem_range.mp hg'
    rw [hD]; simp; omega
  have e2 : ∏ g' ∈ range f, m7Dn (Function.update dims f x) g' = m7Lo dims f := by
    refine Finset.prod_congr rfl fun g' hg' => ?_
    have := Finset.mem_range.mp hg'
    rw [hD]; simp; omega
  have e3 : ∑ g ∈ Ico (f.val+1) F, m7Kn k g * ∏ g' ∈ Ico (f.val+1) g,
      m7Dn (Function.update dims f x) g' = m7H dims k f := by
    refine Finset.sum_congr rfl fun g hg => ?_
    congr 1
    refine Finset.prod_congr rfl fun g' hg' => ?_
    have := Finset.mem_Ico.mp hg'
    rw [hD]; simp; omega
  have e4 : m7Dn (Function.update dims f x) f = x := by rw [hD]; simp
  have e5 : m7Kn k f = k f := by simp [m7Kn]
  rw [e1, e2, e3, e4, e5]

theorem m7_L_upd (dims k : Fin F → ℕ) (f : Fin F) (i : ℕ) :
    m7L dims (Function.update k f i) f = m7L dims k f ∧ m7H dims (Function.update k f i) f = m7H dims k f := by
  have hK : ∀ g, g ≠ f.val → m7Kn (Function.update k f i) g = m7Kn k g := by
    intro g hg
    by_cases h : g < F
    · have : (⟨g, h⟩ : Fin F) ≠ f := fun e => hg (by rw [← e])
      simp [m7Kn, h, Function.update_of_ne this]
    · simp [m7Kn, h]
  constructor
  · refine Finset.sum_congr rfl fun g hg => ?_
    rw [hK g (by have := Finset.mem_range.mp hg; omega)]
  · refine Finset.sum_congr rfl fun g hg => ?_
    rw [hK g (by have := Finset.mem_Ico.mp hg; omega)]

theorem m7_prod_split (dims : Fin F → ℕ) (f : Fin F) :
    ∏ g, dims g = m7Lo dims f * dims f * m7Hi dims f := by
  have h1 : ∏ g, dims g = ∏ g ∈ range F, m7Dn dims g := by
    rw [← Fin.prod_univ_eq_prod_range (fun g => m7Dn dims g) F]
    exact Finset.prod_congr rfl fun g _ => by simp [m7Dn, g.2]
  rw [h1, ← Finset.prod_range_mul_prod_Ico _ (show f.val+1 ≤ F by have := f.2; omega),
    Finset.prod_range_succ]
  simp [m7Lo, m7Hi, m7Dn]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM7Fin` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `kpass` (M7): the scattered sum is the transformed array
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

namespace APSPResearch
namespace Frontier

open Finset

theorem m7_uniq {lo m l l' j j' h h' : ℕ} (hl : l < lo) (hl' : l' < lo) (hj : j < m) (hj' : j' < m)
    (e : l + lo*(j+m*h) = l' + lo*(j'+m*h')) : l = l' ∧ j = j' ∧ h = h' := by
  have h1 : l = l' := by
    have := congrArg (· % lo) e
    simp only [Nat.add_mul_mod_self_left] at this
    rwa [Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hl'] at this
  subst h1
  have h2 : lo*(j+m*h) = lo*(j'+m*h') := by omega
  have h3 := Nat.eq_of_mul_eq_mul_left (by omega) h2
  have h4 : j = j' := by
    have := congrArg (· % m) h3
    simp only [Nat.add_mul_mod_self_left] at this
    rwa [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'] at this
  subst h4
  refine ⟨rfl, rfl, ?_⟩
  have : m*h = m*h' := by omega
  exact Nat.eq_of_mul_eq_mul_left (by omega) this

theorem m7_decomp_id (n lo din : ℕ) (hlo : 0 < lo) (hdin : 0 < din) :
    n%lo + lo*((n/lo)%din + din*(n/(lo*din))) = n := by
  have h1 := Nat.div_add_mod n lo
  have h2 := Nat.div_add_mod (n/lo) din
  rw [Nat.div_div_eq_div_mul] at h2
  have h3 : n/lo = (n/lo)%din + din*(n/(lo*din)) := by omega
  rw [← h3]; omega

def m7Add (mem x : ℕ → ℤ) (um cat lo din m n o : ℕ) : ℤ :=
  ∑ p ∈ range cat, if 0 ≤ mem (um+(n/lo%din)*cat+p) ∧
    n%lo + lo*((mem (um+(n/lo%din)*cat+p)).toNat + m*(n/(lo*din))) = o then x n else 0

theorem m7_final {F : ℕ} (mem x : ℕ → ℤ) (um cat m : ℕ) (dims : Fin F → ℕ)
    (z : (Fin F → ℕ) → ℤ) (f : Fin F)
    (hArr : ∀ k ∈ h2Q3MBox dims, x (h2Q3MRad dims k) = z k)
    (hmap : ∀ i < dims f, ∀ p < cat, mem (um+i*cat+p) < m)
    (k : Fin F → ℕ) (hk : k ∈ h2Q3MBox (Function.update dims f m)) :
    ∑ n ∈ range (∏ g, dims g), m7Add mem x um cat (m7Lo dims f) (dims f) m n
        (h2Q3MRad (Function.update dims f m) k) =
      ∑ i ∈ range (dims f), (h2Q3MCnt mem um cat (k f) i : ℤ) * z (Function.update k f i) := by
  have hkb : ∀ g, k g < Function.update dims f m g := by
    intro g; exact Finset.mem_range.mp (Fintype.mem_piFinset.mp hk g)
  have hkf : k f < m := by simpa using hkb f
  have hkg : ∀ g, g ≠ f → k g < dims g := fun g hg => by
    simpa [Function.update_of_ne hg] using hkb g
  have hlo0 : 0 < m7Lo dims f := by
    unfold m7Lo
    refine Finset.prod_pos fun g hg => ?_
    have hg := Finset.mem_range.mp hg
    have := hkg ⟨g, by have := f.2; omega⟩ (fun h => by have := congrArg Fin.val h; simp at this; omega)
    simp [m7Dn, show g < F by have := f.2; omega]; omega
  by_cases hd0 : dims f = 0
  · simp [hd0, m7_prod_split dims f]
  have hd : 0 < dims f := Nat.pos_of_ne_zero hd0
  set lo := m7Lo dims f with hlo
  set L := m7L dims k f with hL
  set H := m7H dims k f with hH
  have hLlt : L < lo := by
    have := h2q3m7_mixed_lt (m7Dn dims) (m7Kn k) 0 f (by omega) (fun g _ hg => by
      have hgF : g < F := by have := f.2; omega
      have := hkg ⟨g, hgF⟩ (fun h => by have := congrArg Fin.val h; simp at this; omega)
      simpa [m7Dn, m7Kn, hgF] using this)
    simpa [hL, hlo, m7L, m7Lo] using this
  have hHlt : H < m7Hi dims f := by
    have := h2q3m7_mixed_lt (m7Dn dims) (m7Kn k) (f.val+1) F (by have := f.2; omega) (fun g h1 hg => by
      have := hkg ⟨g, hg⟩ (fun h => by have := congrArg Fin.val h; simp at this; omega)
      simpa [m7Dn, m7Kn, hg] using this)
    simpa [hH, m7H, m7Hi] using this
  have ho : h2Q3MRad (Function.update dims f m) k = L + lo*(k f + m*H) := m7_rad_dec dims k f m
  rw [m7_prod_split dims f, ho]
  have hre := h2q3m7_reindex lo (dims f) (m7Hi dims f) (fun l i h =>
    ∑ p ∈ range cat, if 0 ≤ mem (um+i*cat+p) ∧ l + lo*((mem (um+i*cat+p)).toNat + m*h) = L + lo*(k f + m*H)
      then x (l + lo*(i + dims f*h)) else 0)
  have hsum : ∑ n ∈ range (lo * dims f * m7Hi dims f), m7Add mem x um cat lo (dims f) m n (L + lo*(k f + m*H)) =
      ∑ n ∈ range (lo * dims f * m7Hi dims f), (fun l i h =>
    ∑ p ∈ range cat, if 0 ≤ mem (um+i*cat+p) ∧ l + lo*((mem (um+i*cat+p)).toNat + m*h) = L + lo*(k f + m*H)
      then x (l + lo*(i + dims f*h)) else 0) (n%lo) ((n/lo)%(dims f)) (n/(lo*dims f)) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    simp only [m7Add]
    have hid := m7_decomp_id n lo (dims f) hlo0 hd
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hid]
  rw [hsum, hre]
  have hbox : Function.update k f 0 ∈ h2Q3MBox dims → True := fun _ => trivial
  have key : ∀ h < m7Hi dims f, ∀ i < dims f, ∀ l < lo,
      (∑ p ∈ range cat, if 0 ≤ mem (um+i*cat+p) ∧
        l + lo*((mem (um+i*cat+p)).toNat + m*h) = L + lo*(k f + m*H)
        then x (l + lo*(i + dims f*h)) else 0) =
      if l = L ∧ h = H then (h2Q3MCnt mem um cat (k f) i : ℤ) * z (Function.update k f i) else 0 := by
    intro h hh i hi l hl
    have hmi : ∀ p < cat, mem (um+i*cat+p) < m := hmap i hi
    have hc : ∀ p ∈ range cat, (0 ≤ mem (um+i*cat+p) ∧
        l + lo*((mem (um+i*cat+p)).toNat + m*h) = L + lo*(k f + m*H)) ↔
        (l = L ∧ h = H ∧ mem (um+i*cat+p) = (k f : ℤ)) := by
      intro p hp
      have hp := Finset.mem_range.mp hp
      constructor
      · rintro ⟨h0, e⟩
        have hj : (mem (um+i*cat+p)).toNat < m := by have := hmi p hp; omega
        obtain ⟨e1, e2, e3⟩ := m7_uniq hl hLlt hj hkf e
        exact ⟨e1, e3, by omega⟩
      · rintro ⟨e1, e3, e2⟩
        subst e1; subst e3
        exact ⟨by omega, by rw [e2]; simp⟩
    rw [Finset.sum_congr rfl (fun p hp => by rw [if_congr (hc p hp) rfl rfl])]
    by_cases hlh : l = L ∧ h = H
    · obtain ⟨hl1, hh1⟩ := hlh
      subst hl1; subst hh1
      simp only [true_and, if_true]
      have hz : x (L + lo*(i + dims f*H)) = z (Function.update k f i) := by
        have hb : Function.update k f i ∈ h2Q3MBox dims := by
          rw [Fintype.mem_piFinset]; intro g
          by_cases hg : g = f
          · subst hg; simpa using hi
          · simpa [Function.update_of_ne hg] using hkg g hg
        have := hArr _ hb
        have e := m7_rad_dec dims (Function.update k f i) f (dims f)
        rw [Function.update_eq_self, (m7_L_upd dims k f i).1, (m7_L_upd dims k f i).2] at e
        rw [e] at this
        simpa using this
      rw [hz, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rfl
    · rw [if_neg hlh]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [if_neg]
      rintro ⟨e1, e2, -⟩; exact hlh ⟨e1, e2⟩
  rw [Finset.sum_congr rfl fun h hh => Finset.sum_congr rfl fun i hi =>
    Finset.sum_congr rfl fun l hl => key h (Finset.mem_range.mp hh) i (Finset.mem_range.mp hi) l
      (Finset.mem_range.mp hl)]
  simp [ite_and, Finset.sum_ite_eq', Finset.mem_range, hLlt, hHlt]

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM7Code` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `kpass` (M7): the code

Frame `[F, dp, f, m, um, cat, a, a']`; registers `8 h, 9 i, 10 l, 11 p, 12 lo, 13 hi, 14 din,
15 g, 16 Pn, 17 zero-flag`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- `v 17 := 1` iff `m = 0` or some other dimension is `0`. -/
def h2q3m7Z : Stmt :=
  .ite (v 3 =' k 0) (.set 17 (k 1)) (.set 17 (k 0)) ;;
  Stmt.for 15 (v 0) (.ite (v 15 =' v 2) .skip (.ite (M (v 1 +' v 15) =' k 0) (.set 17 (k 1)) .skip))

/-- The products below, at and above the unit. -/
def h2q3m7U : Stmt :=
  .set 12 (k 1) ;; .set 13 (k 1) ;; .set 14 (k 0) ;;
  Stmt.for 15 (v 0) (.ite (v 15 <' v 2) (.set 12 (v 12 *' M (v 1 +' v 15)))
    (.ite (v 15 =' v 2) (.set 14 (M (v 1 +' v 15))) (.set 13 (v 13 *' M (v 1 +' v 15)))))

/-- The slot of the `p`-th map entry of row `i`. -/
def h2q3m7J : Expr := M (v 4 +' v 9 *' v 5 +' v 11)

/-- The target cell. -/
def h2q3m7T : Expr := v 7 +' v 10 +' v 12 *' (h2q3m7J +' v 3 *' v 8)

def h2q3m7P : Stmt :=
  .ite (h2q3m7J <' k 0) .skip
    (.store h2q3m7T (M h2q3m7T +' M (v 6 +' v 10 +' v 12 *' (v 9 +' v 14 *' v 8))))

def h2q3m7S : Stmt :=
  Stmt.for 8 (v 13) (Stmt.for 9 (v 14) (Stmt.for 10 (v 12) (Stmt.for 11 (v 5) h2q3m7P)))

def h2q3m7Body : Stmt :=
  h2q3m7Z ;;
  .ite (v 17 =' k 0)
    (h2q3m7U ;; .store (v 1 +' v 2) (v 3) ;; .set 16 (v 12 *' v 3 *' v 13) ;;
      Stmt.for 8 (v 16) (.store (v 7 +' v 8) (k 0)) ;; h2q3m7S)
    (.store (v 1 +' v 2) (v 3))

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM7Step` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `kpass` (M7): one scatter step
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- The target cell of map entry `p` of row `i`, input cell `(l, i, h)`. -/
def m7Tg (mem : ℕ → ℤ) (a' um cat lo m h i l p : ℕ) : ℕ :=
  a'+l+lo*((mem (um+i*cat+p)).toNat+m*h)

def m7Pm (mem : ℕ → ℤ) (a a' um cat lo din m h i l p : ℕ) : ℕ → ℤ :=
  if 0 ≤ mem (um+i*cat+p) then
    Function.update mem (m7Tg mem a' um cat lo m h i l p)
      (mem (m7Tg mem a' um cat lo m h i l p) + mem (a+(l+lo*(i+din*h))))
  else mem

def m7Pr (mem : ℕ → ℤ) (r : Set ℤ) (a' um cat lo m h i l p : ℕ) : Set ℤ :=
  if 0 ≤ mem (um+i*cat+p) then insert ((m7Tg mem a' um cat lo m h i l p : ℕ) : ℤ) r else r

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem m7_pstep {σ : State} {r : Set ℤ} {a a' um cat lo din m h i l p : ℕ} (hS : Std lim)
    (e3 : σ.loc 3 = m) (e4 : σ.loc 4 = um) (e5 : σ.loc 5 = cat) (e6 : σ.loc 6 = a)
    (e7 : σ.loc 7 = a') (e8 : σ.loc 8 = h) (e9 : σ.loc 9 = i) (e10 : σ.loc 10 = l)
    (e11 : σ.loc 11 = p) (e12 : σ.loc 12 = lo) (e14 : σ.loc 14 = din)
    (hJ : ((um+i*cat+p : ℕ) : ℤ) ∈ r ∧ um+i*cat+p < lim.space)
    (hit : 0 ≤ σ.mem (um+i*cat+p) →
      (σ.mem (um+i*cat+p)).toNat < m ∧ 1 ≤ lo ∧
      m7Tg σ.mem a' um cat lo m h i l p < lim.space ∧
      ((m7Tg σ.mem a' um cat lo m h i l p : ℕ) : ℤ) ∈ r ∧
      a+(l+lo*(i+din*h)) < lim.space ∧ ((a+(l+lo*(i+din*h)) : ℕ) : ℤ) ∈ r ∧
      (l+lo*(i+din*h) < lim.space) ∧
      |σ.mem (m7Tg σ.mem a' um cat lo m h i l p) + σ.mem (a+(l+lo*(i+din*h)))| ≤ lim.word) :
    IEnds lim P d h2q3m7P σ r 150 fun σ' r' => σ'.loc = σ.loc ∧
      σ'.mem = m7Pm σ.mem a a' um cat lo din m h i l p ∧
      r' = m7Pr σ.mem r a' um cat lo m h i l p := by
  have hw := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have jw : ((um+i*cat+p : ℕ) : ℤ) ≤ lim.word := cS _ (by omega)
  have ic : ((i*cat : ℕ) : ℤ) ≤ lim.word := cS _ (by have := Nat.le_add_left (i*cat) um; omega)
  have uc : ((um+i*cat : ℕ) : ℤ) ≤ lim.word := cS _ (by omega)
  push_cast at jw ic uc
  have tJ : ((um : ℤ) + i*cat + p).toNat = um+i*cat+p := by omega
  have ic' : (i:ℤ)*cat ≤ lim.word := by exact_mod_cast ic
  have inn : 0 ≤ (i:ℤ)*cat := by positivity
  have hJ1 : (um:ℤ)+i*cat+p ∈ r := by have := hJ.1; push_cast at this; exact this
  unfold h2q3m7P h2q3m7J h2q3m7T
  refine IEnds.ite (by m5s [e4, e5, e9, e11, jw, ic', uc, inn]) (by m5s [e4, e5, e9, e11, tJ, hJ1, jw, ic', uc, inn]) (fun hc => ?_) (fun hc => ?_) (by simp [Cond.cost, Expr.cost])
  · -- miss
    have hmiss : ¬ 0 ≤ σ.mem (um+i*cat+p) := by
      simp only [Cond.Holds, Expr.val, Op.eval, e4, e5, e9, e11, tJ] at hc
      push_cast at hc; omega
    refine IEnds.skip ⟨rfl, ?_, ?_⟩
    · simp [m7Pm, hmiss]
    · simp [m7Pr, hmiss]
  · have hh : 0 ≤ σ.mem (um+i*cat+p) := by
      simp only [Cond.Holds, Expr.val, Op.eval, e4, e5, e9, e11, tJ] at hc
      push_cast at hc; omega
    obtain ⟨hj, hl1, htg, htr, hn1, hnr, hn2, hsum⟩ := hit hh
    obtain ⟨Jn, hJn⟩ : ∃ Jn : ℕ, σ.mem (um+i*cat+p) = Jn := ⟨_, (Int.toNat_of_nonneg hh).symm⟩
    have hJt : (σ.mem (um+i*cat+p)).toNat = Jn := by rw [hJn]; simp
    rw [hJt] at hj
    set tg := m7Tg σ.mem a' um cat lo m h i l p with htgd
    have htg' : tg = a'+l+lo*(Jn+m*h) := by simp [htgd, m7Tg, hJt]
    set nn := a+(l+lo*(i+din*h)) with hnn
    have hmh : m*h ≤ lo*(Jn+m*h) := by
      have := Nat.mul_le_mul_right (Jn+m*h) hl1; omega
    have hdh : din*h ≤ lo*(i+din*h) := by
      have := Nat.mul_le_mul_right (i+din*h) hl1; omega
    have hx1 : ((m*h : ℕ) : ℤ) ≤ lim.word := cS _ (by omega)
    have hx2 : ((Jn+m*h : ℕ) : ℤ) ≤ lim.word := cS _ (by nlinarith)
    have hx3 : ((lo*(Jn+m*h) : ℕ) : ℤ) ≤ lim.word := cS _ (by omega)
    have hx4 : ((a'+l : ℕ) : ℤ) ≤ lim.word := cS _ (by omega)
    have hx5 : ((tg : ℕ) : ℤ) ≤ lim.word := cS _ (by omega)
    have hy1 : ((din*h : ℕ) : ℤ) ≤ lim.word := cS _ (by omega)
    have hy2 : ((i+din*h : ℕ) : ℤ) ≤ lim.word := cS _ (by nlinarith)
    have hy3 : ((lo*(i+din*h) : ℕ) : ℤ) ≤ lim.word := cS _ (by omega)
    have hy4 : ((a+l : ℕ) : ℤ) ≤ lim.word := cS _ (by omega)
    have hy5 : ((nn : ℕ) : ℤ) ≤ lim.word := cS _ (by omega)
    push_cast at hx1 hx2 hx3 hx4 hx5 hy1 hy2 hy3 hy4 hy5
    have nx1 : (0:ℤ) ≤ (m:ℤ)*h := by positivity
    have tT : ((a':ℤ) + l + lo*(Jn+m*h)).toNat = tg := by
      have : (a':ℤ) + l + lo*(Jn+m*h) = ((a'+l+lo*(Jn+m*h) : ℕ):ℤ) := by push_cast; ring
      rw [this, Int.toNat_natCast, htg']
    have nT : ((a:ℤ) + l + lo*(i+din*h)).toNat = nn := by
      have : (a:ℤ) + l + lo*(i+din*h) = ((a+(l+lo*(i+din*h)) : ℕ):ℤ) := by push_cast; ring
      rw [this, Int.toNat_natCast]
    have hmem : σ.mem (um+i*cat+p) = (Jn:ℤ) := hJn
    have tgS : (tg : ℤ) < lim.space := by exact_mod_cast htg
    have tgI : ((tg:ℕ):ℤ) ∈ r := htr
    have nnS : (nn : ℤ) < lim.space := by exact_mod_cast hn1
    have nnI : ((nn:ℕ):ℤ) ∈ r := hnr
    push_cast at tgI nnI tgS nnS
    have tgI' : (a':ℤ)+l+lo*(Jn+m*h) ∈ r := by rw [htg'] at tgI; push_cast at tgI; exact tgI
    have nnI' : (a:ℤ)+l+lo*(i+din*h) ∈ r := by
      have : ((nn:ℕ):ℤ) = (a:ℤ)+l+lo*(i+din*h) := by rw [hnn]; push_cast; ring
      rw [← this]; exact hnr
    refine h2q3m5_lastStore (by m5s [e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e14, hmem, tJ, tT, nT, hsum, hx1, hx2, hx3, hx4, hx5, hy1, hy2, hy3, hy4, hy5, tgI', nnI', h2q3m7J, h2q3m7T, nx1, nnS, tgS, tgI, nnI, jw, ic', uc, inn, hJ1]) (by m5s [e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e14, hmem, tJ, tT, nT, hsum, hx1, hx2, hx3, hx4, hx5, hy1, hy2, hy3, hy4, hy5, tgI', nnI', h2q3m7J, h2q3m7T, nx1, nnS, tgS, tgI, nnI, jw, ic', uc, inn, hJ1]) (by m5s [e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e14, hmem, tJ, tT, nT, hsum, hx1, hx2, hx3, hx4, hx5, hy1, hy2, hy3, hy4, hy5, tgI', nnI', h2q3m7J, h2q3m7T, nx1, nnS, tgS, tgI, nnI, jw, ic', uc, inn, hJ1])
      (by m5s [e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e14, hmem, tJ, tT, nT, hsum, hx1, hx2, hx3, hx4, hx5, hy1, hy2, hy3, hy4, hy5, tgI', nnI', h2q3m7J, h2q3m7T, nx1, nnS, tgS, tgI, nnI, jw, ic', uc, inn, hJ1]) (by m5s [e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e14, hmem, tJ, tT, nT, hsum, hx1, hx2, hx3, hx4, hx5, hy1, hy2, hy3, hy4, hy5, tgI', nnI', h2q3m7J, h2q3m7T, nx1, nnS, tgS, tgI, nnI, jw, ic', uc, inn, hJ1]) (by simp [Expr.cost, Cond.cost, h2q3m7J, h2q3m7T]) ?_
    refine ⟨rfl, ?_, ?_⟩
    · simp only [h2q3m7J, h2q3m7T, Expr.val, Op.eval, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e14, tJ, hmem, tT, nT, m7Pm, hh, if_true]
      rfl
    · have hcast : (a':ℤ)+l+lo*(Jn+m*h) = (tg:ℤ) := by rw [htg']; push_cast; ring
      simp only [h2q3m7J, h2q3m7T, Expr.val, Op.eval, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e14, tJ, hmem, tT, m7Pr, hh, if_true]
      rw [if_pos (Int.natCast_nonneg _), hcast]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM7Inv` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `kpass` (M7): the scatter invariant
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Finset

section

variable (mem0 : ℕ → ℤ) (a um cat lo din m : ℕ)

/-- The input cells `(a+n)` as a function. -/
def m7X (n : ℕ) : ℤ := mem0 (a+n)

/-- The contribution of map entry `p` of the cell `n` to the output cell `o`. -/
def m7Tm (n p o : ℕ) : ℤ :=
  if 0 ≤ mem0 (um+(n/lo%din)*cat+p) ∧
    n%lo + lo*((mem0 (um+(n/lo%din)*cat+p)).toNat + m*(n/(lo*din))) = o then mem0 (a+n) else 0

def m7Q (n q o : ℕ) : ℤ := ∑ p ∈ range q, m7Tm mem0 a um cat lo din m n p o
def m7S (N o : ℕ) : ℤ := ∑ n ∈ range N, m7Q mem0 a um cat lo din m n cat o

theorem m7_Add_eq (n o : ℕ) : m7Add mem0 (m7X mem0 a) um cat lo din m n o =
    m7Q mem0 a um cat lo din m n cat o := rfl

theorem m7_dec (l i h : ℕ) (hl : l < lo) (hi : i < din) :
    (l + lo*(i+din*h)) % lo = l ∧ (l + lo*(i+din*h)) / lo % din = i ∧
      (l + lo*(i+din*h)) / (lo*din) = h := by
  have hlo : 0 < lo := by omega
  have hdin : 0 < din := by omega
  have e1 : (l + lo*(i+din*h))/lo = i + din*h := by
    rw [Nat.add_mul_div_left _ _ hlo, Nat.div_eq_of_lt hl]; simp
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt hl
  · rw [e1, Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt hi
  · rw [← Nat.div_div_eq_div_mul, e1, Nat.add_mul_div_left _ _ hdin,
      Nat.div_eq_of_lt hi]; simp

/-- The invariant: outside the output untouched, the output is the zero-filled scatter so far. -/
def M7I (r0 : Set ℤ) (a' Pn : ℕ) (μ : ℕ → ℤ) (r : Set ℤ) (N q : ℕ) : Prop :=
  (∀ y, (y < a' ∨ a'+Pn ≤ y) → μ y = mem0 y) ∧
  (∀ o < Pn, μ (a'+o) = m7S mem0 a um cat lo din m N o + m7Q mem0 a um cat lo din m N q o) ∧
  r0 ⊆ r ∧ (∀ o < Pn, ((a'+o : ℕ) : ℤ) ∈ r)

theorem m7_inv_step {r0 : Set ℤ} {a' Pn : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} {N q l i h : ℕ}
    (hI : M7I mem0 a um cat lo din m r0 a' Pn μ r N q) (hN : N = l+lo*(i+din*h))
    (hl : l < lo) (hi : i < din)
    (hUm : um+i*cat+q < a' ∨ a'+Pn ≤ um+i*cat+q) (hIn : a+N < a' ∨ a'+Pn ≤ a+N)
    (hT : 0 ≤ mem0 (um+i*cat+q) → m7Tg mem0 a' um cat lo m h i l q < a'+Pn) :
    M7I mem0 a um cat lo din m r0 a' Pn
      (m7Pm μ a a' um cat lo din m h i l q) (m7Pr μ r a' um cat lo m h i l q) N (q+1) := by
  obtain ⟨h1, h2, h3, h4⟩ := hI
  obtain ⟨d1, d2, d3⟩ := m7_dec lo din l i h hl hi
  have hJ : μ (um+i*cat+q) = mem0 (um+i*cat+q) := h1 _ hUm
  have hX : μ (a+(l+lo*(i+din*h))) = mem0 (a+N) := by rw [← hN]; exact h1 _ hIn
  have hTm : ∀ o, m7Tm mem0 a um cat lo din m N q o =
      if 0 ≤ mem0 (um+i*cat+q) ∧ a'+o = m7Tg mem0 a' um cat lo m h i l q then mem0 (a+N) else 0 := by
    intro o
    simp only [m7Tm, hN, d1, d2, d3, m7Tg]
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨x, y⟩; exact ⟨x, by omega⟩
    · rintro ⟨x, y⟩; exact ⟨x, by omega⟩
  have hQ : ∀ o, m7Q mem0 a um cat lo din m N (q+1) o = m7Q mem0 a um cat lo din m N q o +
      m7Tm mem0 a um cat lo din m N q o := fun o => Finset.sum_range_succ _ _
  by_cases hh : 0 ≤ mem0 (um+i*cat+q)
  · have hcond : 0 ≤ μ (um+i*cat+q) := by rw [hJ]; exact hh
    have hlt := hT hh
    have hTg : m7Tg μ a' um cat lo m h i l q = m7Tg mem0 a' um cat lo m h i l q := by simp [m7Tg, hJ]
    simp only [m7Pm, m7Pr, hcond, hJ, hh, if_true, hTg]
    refine ⟨fun y hy => ?_, fun o ho => ?_, fun z hz => ?_, fun o ho => ?_⟩
    · rw [Function.update_of_ne (by unfold m7Tg at hlt ⊢; omega)]; exact h1 y hy
    · rw [hQ, hTm]
      simp only [hh, true_and]
      by_cases ho' : a'+o = m7Tg mem0 a' um cat lo m h i l q
      · rw [← ho', Function.update_self, if_pos rfl, h2 o ho, hX]; ring
      · rw [Function.update_of_ne ho', if_neg ho', h2 o ho]; ring
    · exact Set.mem_insert_of_mem _ (h3 hz)
    · exact Set.mem_insert_of_mem _ (h4 o ho)
  · have hcond : ¬ 0 ≤ μ (um+i*cat+q) := by rw [hJ]; exact hh
    simp only [m7Pm, m7Pr, hcond, if_false]
    refine ⟨h1, fun o ho => ?_, h3, h4⟩
    rw [hQ, hTm, h2 o ho]
    simp [hh]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM7Loops` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `kpass` (M7): the scatter loops
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Finset Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

section

/-- The absolute scatter sum of the output cell `o` (the word bound). -/
def m7B (mem0 : ℕ → ℤ) (a um cat lo din m Pin o : ℕ) : ℤ :=
  ∑ n ∈ range Pin, ∑ p ∈ range cat,
    if 0 ≤ mem0 (um+(n/lo%din)*cat+p) ∧
      n%lo + lo*((mem0 (um+(n/lo%din)*cat+p)).toNat + m*(n/(lo*din))) = o then |mem0 (a+n)| else 0

/-- The static facts of a scatter. -/
structure M7Ctx (lim : Limits) (r0 : Set ℤ) (mem0 : ℕ → ℤ) (a a' um cat lo din m hi : ℕ) : Prop where
  hmap : ∀ i < din, ∀ p < cat, mem0 (um+i*cat+p) < m
  hUm : ∀ i < din, ∀ p < cat, ((um+i*cat+p : ℕ) : ℤ) ∈ r0 ∧ um+i*cat+p < lim.space ∧ um+i*cat+p < a'
  hIn : ∀ n < lo*din*hi, ((a+n : ℕ) : ℤ) ∈ r0 ∧ a+n < lim.space ∧ (a+n < a' ∨ a'+lo*m*hi ≤ a+n)
  hout : a'+lo*m*hi ≤ lim.space
  hlo : 1 ≤ lo
  hB : ∀ o < lo*m*hi, m7B mem0 a um cat lo din m (lo*din*hi) o ≤ lim.word

theorem m7_tg_lt {mem0 : ℕ → ℤ} {a' um cat lo din m hi h i l p : ℕ} (hh : h < hi) (hl : l < lo)
    (hj : (mem0 (um+i*cat+p)).toNat < m) :
    m7Tg mem0 a' um cat lo m h i l p < a'+lo*m*hi := by
  unfold m7Tg
  have h1 : (mem0 (um+i*cat+p)).toNat + m*h + 1 ≤ m*hi := by nlinarith
  have h2 : lo*((mem0 (um+i*cat+p)).toNat + m*h + 1) ≤ lo*(m*hi) := Nat.mul_le_mul_left _ h1
  have h3 : lo*((mem0 (um+i*cat+p)).toNat + m*h + 1) = lo*((mem0 (um+i*cat+p)).toNat + m*h) + lo := by ring
  have h4 : lo*m*hi = lo*(m*hi) := by ring
  omega

/-- A partial scatter sum is bounded by the absolute one. -/
theorem m7_partial {mem0 : ℕ → ℤ} {a um cat lo din m Pin o N q : ℕ} (hN : N < Pin) (hq : q ≤ cat) :
    |m7S mem0 a um cat lo din m N o + m7Q mem0 a um cat lo din m N q o| ≤
      m7B mem0 a um cat lo din m Pin o := by
  have habs : ∀ n p, |m7Tm mem0 a um cat lo din m n p o| = if 0 ≤ mem0 (um+(n/lo%din)*cat+p) ∧
      n%lo + lo*((mem0 (um+(n/lo%din)*cat+p)).toNat + m*(n/(lo*din))) = o then |mem0 (a+n)| else 0 := by
    intro n p; unfold m7Tm; split_ifs <;> simp
  have hnn : ∀ n p, 0 ≤ |m7Tm mem0 a um cat lo din m n p o| := fun n p => abs_nonneg _
  have e1 : |m7S mem0 a um cat lo din m N o + m7Q mem0 a um cat lo din m N q o| ≤
      (∑ n ∈ range N, ∑ p ∈ range cat, |m7Tm mem0 a um cat lo din m n p o|) +
        ∑ p ∈ range q, |m7Tm mem0 a um cat lo din m N p o| := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
      exact Finset.abs_sum_le_sum_abs _ _
    · exact Finset.abs_sum_le_sum_abs _ _
  refine e1.trans ?_
  have e2 : ∑ p ∈ range q, |m7Tm mem0 a um cat lo din m N p o| ≤
      ∑ p ∈ range cat, |m7Tm mem0 a um cat lo din m N p o| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hq) fun p _ _ => hnn N p
  have e3 : (∑ n ∈ range N, ∑ p ∈ range cat, |m7Tm mem0 a um cat lo din m n p o|) +
      ∑ p ∈ range cat, |m7Tm mem0 a um cat lo din m N p o| =
      ∑ n ∈ range (N+1), ∑ p ∈ range cat, |m7Tm mem0 a um cat lo din m n p o| :=
    (Finset.sum_range_succ _ _).symm
  have e4 : ∑ n ∈ range (N+1), ∑ p ∈ range cat, |m7Tm mem0 a um cat lo din m n p o| ≤
      ∑ n ∈ range Pin, ∑ p ∈ range cat, |m7Tm mem0 a um cat lo din m n p o| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN) fun n _ _ =>
      Finset.sum_nonneg fun p _ => hnn n p
  have e5 : (∑ n ∈ range Pin, ∑ p ∈ range cat, |m7Tm mem0 a um cat lo din m n p o|) =
      m7B mem0 a um cat lo din m Pin o := by
    unfold m7B
    exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun p _ => habs n p
  linarith

variable {lim : Limits} {P : Program} {d : ℕ}

theorem m7_Tm_hit (mem0 : ℕ → ℤ) (a a' um cat lo din m N q l i h : ℕ) (hN : N = l+lo*(i+din*h))
    (hl : l < lo) (hi : i < din) (o : ℕ) :
    m7Tm mem0 a um cat lo din m N q o =
      if 0 ≤ mem0 (um+i*cat+q) ∧ a'+o = m7Tg mem0 a' um cat lo m h i l q then mem0 (a+N) else 0 := by
  obtain ⟨d1, d2, d3⟩ := m7_dec lo din l i h hl hi
  simp only [m7Tm, hN, d1, d2, d3, m7Tg]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨x, y⟩; exact ⟨x, by omega⟩
  · rintro ⟨x, y⟩; exact ⟨x, by omega⟩

theorem m7_ploop {σ : State} {r0 r : Set ℤ} {mem0 : ℕ → ℤ} {a a' um cat lo din m hi h i l N : ℕ}
    (hS : Std lim) (C : M7Ctx lim r0 mem0 a a' um cat lo din m hi)
    (e3 : σ.loc 3 = m) (e4 : σ.loc 4 = um) (e5 : σ.loc 5 = cat) (e6 : σ.loc 6 = a)
    (e7 : σ.loc 7 = a') (e8 : σ.loc 8 = h) (e9 : σ.loc 9 = i) (e10 : σ.loc 10 = l)
    (e12 : σ.loc 12 = lo) (e14 : σ.loc 14 = din) (hcat : (cat : ℤ) ≤ lim.word)
    (hh : h < hi) (hi' : i < din) (hl : l < lo) (hN : N = l+lo*(i+din*h))
    (hI : M7I mem0 a um cat lo din m r0 a' (lo*m*hi) σ.mem r N 0) :
    IEnds lim P d (Stmt.for 11 (v 5) h2q3m7P) σ r (cat*160+10) fun σ' r' =>
      (∀ x, x ≠ 11 → σ'.loc x = σ.loc x) ∧ M7I mem0 a um cat lo din m r0 a' (lo*m*hi) σ'.mem r' N cat := by
  have hw := hS.const_le
  have hNp : N < lo*din*hi := by
    subst hN
    have : l + lo*(i+din*h) < lo*din*hi := by
      have h1 : i + din*h + 1 ≤ din*hi := by nlinarith
      have h2 : lo*(i+din*h+1) ≤ lo*(din*hi) := Nat.mul_le_mul_left _ h1
      have h3 : lo*(i+din*h+1) = lo*(i+din*h) + lo := by ring
      have h4 : lo*din*hi = lo*(din*hi) := by ring
      omega
    exact this
  refine IEnds.for (fun j σ1 r1 => (∀ x, x ≠ 11 → σ1.loc x = σ.loc x) ∧
    M7I mem0 a um cat lo din m r0 a' (lo*m*hi) σ1.mem r1 N j) cat 150 ?_ ?_ ?_ ?_ hcat ?_
  · exact ⟨fun x hx => by simp [Function.update_apply, hx], hI⟩
  · rintro q σ1 r1 hq hl11 ⟨hloc, hI1⟩
    obtain ⟨hJr, hJs, hJa⟩ := C.hUm i hi' q hq
    have hr01 := hI1.2.2.1
    have hmj := C.hmap i hi' q hq
    have hJ1 : σ1.mem (um+i*cat+q) = mem0 (um+i*cat+q) := hI1.1 _ (Or.inl hJa)
    have hNs := C.hIn N hNp
    have hX1 : σ1.mem (a+(l+lo*(i+din*h))) = mem0 (a+N) := by
      rw [← hN]; exact hI1.1 _ (by have := hNs.2.2; omega)
    have hTg1 : m7Tg σ1.mem a' um cat lo m h i l q = m7Tg mem0 a' um cat lo m h i l q := by
      simp [m7Tg, hJ1]
    have hit : 0 ≤ σ1.mem (um+i*cat+q) →
        (σ1.mem (um+i*cat+q)).toNat < m ∧ 1 ≤ lo ∧
        m7Tg σ1.mem a' um cat lo m h i l q < lim.space ∧
        ((m7Tg σ1.mem a' um cat lo m h i l q : ℕ) : ℤ) ∈ r1 ∧
        a+(l+lo*(i+din*h)) < lim.space ∧ ((a+(l+lo*(i+din*h)) : ℕ) : ℤ) ∈ r1 ∧
        (l+lo*(i+din*h) < lim.space) ∧
        |σ1.mem (m7Tg σ1.mem a' um cat lo m h i l q) + σ1.mem (a+(l+lo*(i+din*h)))| ≤ lim.word := by
      intro hnn
      rw [hJ1] at hnn ⊢
      have hjm : (mem0 (um+i*cat+q)).toNat < m := by omega
      have hlt := m7_tg_lt (a' := a') (din := din) (hi := hi) hh hl hjm
      rw [hTg1]
      have hge : a' ≤ m7Tg mem0 a' um cat lo m h i l q := by unfold m7Tg; omega
      obtain ⟨o, ho, hoe⟩ : ∃ o, o < lo*m*hi ∧ a'+o = m7Tg mem0 a' um cat lo m h i l q :=
        ⟨m7Tg mem0 a' um cat lo m h i l q - a', by omega, by omega⟩
      have hI2 := hI1.2.1 o ho
      rw [hoe] at hI2
      have hxN : (a+(l+lo*(i+din*h))) = a+N := by rw [hN]
      refine ⟨hjm, C.hlo, by have := C.hout; omega, ?_, by rw [hxN]; exact hNs.2.1, ?_, by omega, ?_⟩
      · have := hI1.2.2.2 o ho
        rw [hoe] at this; exact this
      · rw [hxN]; exact hr01 hNs.1
      · rw [hI2, hX1]
        have hq' : m7Q mem0 a um cat lo din m N (q+1) o = m7Q mem0 a um cat lo din m N q o +
            m7Tm mem0 a um cat lo din m N q o := Finset.sum_range_succ _ _
        have hT2 := m7_Tm_hit mem0 a a' um cat lo din m N q l i h hN hl hi' o
        rw [if_pos ⟨hnn, hoe⟩] at hT2
        have : m7S mem0 a um cat lo din m N o + m7Q mem0 a um cat lo din m N q o + mem0 (a+N) =
            m7S mem0 a um cat lo din m N o + m7Q mem0 a um cat lo din m N (q+1) o := by
          rw [hq', hT2]; ring
        rw [this]
        exact (m7_partial hNp (by omega)).trans (C.hB o ho)
    have key := m7_pstep (P := P) (d := d) (σ := σ1) (r := r1) (a := a) (a' := a') (um := um)
      (cat := cat) (lo := lo) (din := din) (m := m) (h := h) (i := i) (l := l) (p := q) hS
      (by rw [hloc 3 (by omega)]; exact e3) (by rw [hloc 4 (by omega)]; exact e4)
      (by rw [hloc 5 (by omega)]; exact e5) (by rw [hloc 6 (by omega)]; exact e6)
      (by rw [hloc 7 (by omega)]; exact e7) (by rw [hloc 8 (by omega)]; exact e8)
      (by rw [hloc 9 (by omega)]; exact e9) (by rw [hloc 10 (by omega)]; exact e10)
      hl11 (by rw [hloc 12 (by omega)]; exact e12) (by rw [hloc 14 (by omega)]; exact e14)
      ⟨hr01 hJr, hJs⟩ hit
    refine key.mono (by omega) ?_
    rintro σ' r' ⟨hl', hm', hr'⟩
    refine ⟨by rw [hl']; exact hl11, fun x hx => ?_, ?_⟩
    · simp only [Function.update_apply]
      split_ifs with hx11
      · exact absurd hx11 hx
      · rw [hl']; exact hloc x hx
    · have hst := m7_inv_step mem0 a um cat lo din m (r0 := r0) (a' := a') (Pn := lo*m*hi) hI1 hN hl hi'
        (Or.inl hJa) (by have := hNs.2.2; omega)
        (fun hnn => m7_tg_lt (a' := a') (din := din) (hi := hi) hh hl (by have := C.hmap i hi' q hq; omega))
      simp only []
      rw [hm', hr']; exact hst
  · intro σ1 r1 hl11 h; exact h
  · rintro j σ1 r1 hj hl11 ⟨hloc, -⟩
    have e5' : σ1.loc 5 = cat := by rw [hloc 5 (by omega)]; exact e5
    exact ⟨trivial, by simpa [Expr.val] using e5', trivial⟩
  · simp [Expr.cost]; omega

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM7Loops2` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `kpass` (M7): the scatter loops over `l`, `i`, `h`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Finset Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem m7_inv_next {mem0 : ℕ → ℤ} {a um cat lo din m : ℕ} {r0 : Set ℤ} {a' Pn : ℕ}
    {μ : ℕ → ℤ} {r : Set ℤ} {N : ℕ} (hI : M7I mem0 a um cat lo din m r0 a' Pn μ r N cat) :
    M7I mem0 a um cat lo din m r0 a' Pn μ r (N+1) 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := hI
  refine ⟨h1, fun o ho => ?_, h3, h4⟩
  rw [h2 o ho]
  simp [m7S, m7Q, Finset.sum_range_succ]

/-- The facts of the scatter registers (not the loop variables). -/
structure M7Reg (σ : State) (m um cat a a' lo din : ℕ) : Prop where
  e3 : σ.loc 3 = m
  e4 : σ.loc 4 = um
  e5 : σ.loc 5 = cat
  e6 : σ.loc 6 = a
  e7 : σ.loc 7 = a'
  e12 : σ.loc 12 = lo
  e14 : σ.loc 14 = din

theorem m7_lloop {σ : State} {r0 r : Set ℤ} {mem0 : ℕ → ℤ} {a a' um cat lo din m hi h i N0 : ℕ}
    (hS : Std lim) (C : M7Ctx lim r0 mem0 a a' um cat lo din m hi) (R : M7Reg σ m um cat a a' lo din)
    (e8 : σ.loc 8 = h) (e9 : σ.loc 9 = i) (hcat : 0 < din → (cat : ℤ) ≤ lim.word) (hlw : (lo : ℤ) ≤ lim.word)
    (hh : h < hi) (hi' : i < din) (hN0 : N0 = lo*(i+din*h))
    (hI : M7I mem0 a um cat lo din m r0 a' (lo*m*hi) σ.mem r N0 0) :
    IEnds lim P d (Stmt.for 10 (v 12) (Stmt.for 11 (v 5) h2q3m7P)) σ r (lo*(cat*160+20)+10)
      fun σ' r' => (∀ x, x ≠ 10 → x ≠ 11 → σ'.loc x = σ.loc x) ∧
        M7I mem0 a um cat lo din m r0 a' (lo*m*hi) σ'.mem r' (N0+lo) 0 := by
  refine IEnds.for (fun j σ1 r1 => (∀ x, x ≠ 10 → x ≠ 11 → σ1.loc x = σ.loc x) ∧
    M7I mem0 a um cat lo din m r0 a' (lo*m*hi) σ1.mem r1 (N0+j) 0) lo (cat*160+10) ?_ ?_ ?_ ?_ hlw ?_
  · exact ⟨fun x h10 h11 => by simp [Function.update_apply, h10], hI⟩
  · rintro j σ1 r1 hj hl10 ⟨hloc, hI1⟩
    have hs : ∀ x, x ≠ 10 → x ≠ 11 → σ1.loc x = σ.loc x := hloc
    have key := m7_ploop (P := P) (d := d) (σ := σ1) (r0 := r0) (r := r1) (mem0 := mem0) (a := a)
      (a' := a') (um := um) (cat := cat) (lo := lo) (din := din) (m := m) (hi := hi) (h := h)
      (i := i) (l := j) (N := N0+j) hS C (by rw [hs 3 (by omega) (by omega)]; exact R.e3)
      (by rw [hs 4 (by omega) (by omega)]; exact R.e4) (by rw [hs 5 (by omega) (by omega)]; exact R.e5)
      (by rw [hs 6 (by omega) (by omega)]; exact R.e6) (by rw [hs 7 (by omega) (by omega)]; exact R.e7)
      (by rw [hs 8 (by omega) (by omega)]; exact e8) (by rw [hs 9 (by omega) (by omega)]; exact e9)
      hl10 (by rw [hs 12 (by omega) (by omega)]; exact R.e12)
      (by rw [hs 14 (by omega) (by omega)]; exact R.e14) (hcat (by omega)) hh hi' hj (by omega) hI1
    refine key.mono le_rfl ?_
    rintro σ' r' ⟨hl', hI'⟩
    refine ⟨by rw [hl' 10 (by omega)]; exact hl10, fun x h10 h11 => ?_, ?_⟩
    · simp only [Function.update_apply]
      split_ifs with hx
      · exact absurd hx h10
      · rw [hl' x h11]; exact hs x h10 h11
    · show M7I mem0 a um cat lo din m r0 a' (lo*m*hi) σ'.mem r' (N0+(j+1)) 0
      rw [← add_assoc]; exact m7_inv_next hI'
  · intro σ1 r1 hl10 h; exact h
  · rintro j σ1 r1 hj hl10 ⟨hloc, -⟩
    have e12' : σ1.loc 12 = lo := by rw [hloc 12 (by omega) (by omega)]; exact R.e12
    exact ⟨trivial, by simpa [Expr.val] using e12', trivial⟩
  · simp [Expr.cost]; nlinarith [Nat.zero_le lo, Nat.zero_le (lo*cat)]

theorem m7_iloop {σ : State} {r0 r : Set ℤ} {mem0 : ℕ → ℤ} {a a' um cat lo din m hi h N1 : ℕ}
    (hS : Std lim) (C : M7Ctx lim r0 mem0 a a' um cat lo din m hi) (R : M7Reg σ m um cat a a' lo din)
    (e8 : σ.loc 8 = h) (hcat : 0 < din → (cat : ℤ) ≤ lim.word) (hlw : (lo : ℤ) ≤ lim.word)
    (hdw : (din : ℤ) ≤ lim.word) (hh : h < hi) (hN1 : N1 = lo*(din*h))
    (hI : M7I mem0 a um cat lo din m r0 a' (lo*m*hi) σ.mem r N1 0) :
    IEnds lim P d (Stmt.for 9 (v 14) (Stmt.for 10 (v 12) (Stmt.for 11 (v 5) h2q3m7P))) σ r
      (din*(lo*(cat*160+20)+10+10)+10)
      fun σ' r' => (∀ x, x ≠ 9 → x ≠ 10 → x ≠ 11 → σ'.loc x = σ.loc x) ∧
        M7I mem0 a um cat lo din m r0 a' (lo*m*hi) σ'.mem r' (N1+lo*din) 0 := by
  refine IEnds.for (fun j σ1 r1 => (∀ x, x ≠ 9 → x ≠ 10 → x ≠ 11 → σ1.loc x = σ.loc x) ∧
    M7I mem0 a um cat lo din m r0 a' (lo*m*hi) σ1.mem r1 (N1+lo*j) 0) din (lo*(cat*160+20)+10) ?_ ?_ ?_ ?_ hdw ?_
  · exact ⟨fun x h9 h10 h11 => by simp [Function.update_apply, h9], by simpa using hI⟩
  · rintro j σ1 r1 hj hl9 ⟨hloc, hI1⟩
    have hs : ∀ x, x ≠ 9 → x ≠ 10 → x ≠ 11 → σ1.loc x = σ.loc x := hloc
    have key := m7_lloop (P := P) (d := d) (σ := σ1) (r0 := r0) (r := r1) (mem0 := mem0) (a := a)
      (a' := a') (um := um) (cat := cat) (lo := lo) (din := din) (m := m) (hi := hi) (h := h)
      (i := j) (N0 := N1+lo*j) hS C ⟨by rw [hs 3 (by omega) (by omega) (by omega)]; exact R.e3,
        by rw [hs 4 (by omega) (by omega) (by omega)]; exact R.e4,
        by rw [hs 5 (by omega) (by omega) (by omega)]; exact R.e5,
        by rw [hs 6 (by omega) (by omega) (by omega)]; exact R.e6,
        by rw [hs 7 (by omega) (by omega) (by omega)]; exact R.e7,
        by rw [hs 12 (by omega) (by omega) (by omega)]; exact R.e12,
        by rw [hs 14 (by omega) (by omega) (by omega)]; exact R.e14⟩
      (by rw [hs 8 (by omega) (by omega) (by omega)]; exact e8) hl9 (fun _ => hcat (by omega)) hlw hh hj
      (by rw [hN1]; ring) hI1
    refine key.mono le_rfl ?_
    rintro σ' r' ⟨hl', hI'⟩
    refine ⟨by rw [hl' 9 (by omega) (by omega)]; exact hl9, fun x h9 h10 h11 => ?_, ?_⟩
    · simp only [Function.update_apply]
      split_ifs with hx
      · exact absurd hx h9
      · rw [hl' x h10 h11]; exact hs x h9 h10 h11
    · show M7I mem0 a um cat lo din m r0 a' (lo*m*hi) σ'.mem r' (N1+lo*(j+1)) 0
      have : N1+lo*(j+1) = N1+lo*j+lo := by ring
      rw [this]; exact hI'
  · intro σ1 r1 hl9 h; exact h
  · rintro j σ1 r1 hj hl9 ⟨hloc, -⟩
    have e14' : σ1.loc 14 = din := by rw [hloc 14 (by omega) (by omega) (by omega)]; exact R.e14
    exact ⟨trivial, by simpa [Expr.val] using e14', trivial⟩
  · simp [Expr.cost]; nlinarith [Nat.zero_le din, Nat.zero_le (din*lo)]

theorem m7_hloop {σ : State} {r0 r : Set ℤ} {mem0 : ℕ → ℤ} {a a' um cat lo din m hi : ℕ}
    (hS : Std lim) (C : M7Ctx lim r0 mem0 a a' um cat lo din m hi) (R : M7Reg σ m um cat a a' lo din)
    (hcat : 0 < din → (cat : ℤ) ≤ lim.word) (hlw : (lo : ℤ) ≤ lim.word) (hdw : (din : ℤ) ≤ lim.word)
    (hhw : (hi : ℤ) ≤ lim.word) (e13 : σ.loc 13 = hi)
    (hI : M7I mem0 a um cat lo din m r0 a' (lo*m*hi) σ.mem r 0 0) :
    IEnds lim P d h2q3m7S σ r (hi*(din*(lo*(cat*160+20)+10+10)+10+10)+10)
      fun σ' r' => M7I mem0 a um cat lo din m r0 a' (lo*m*hi) σ'.mem r' (lo*din*hi) 0 := by
  unfold h2q3m7S
  refine IEnds.for (fun j σ1 r1 => (∀ x, x ≠ 8 → x ≠ 9 → x ≠ 10 → x ≠ 11 → σ1.loc x = σ.loc x) ∧
    M7I mem0 a um cat lo din m r0 a' (lo*m*hi) σ1.mem r1 (lo*din*j) 0) hi (din*(lo*(cat*160+20)+10+10)+10) ?_ ?_ ?_ ?_ hhw ?_
  · exact ⟨fun x h8 h9 h10 h11 => by simp [Function.update_apply, h8], by simpa using hI⟩
  · rintro j σ1 r1 hj hl8 ⟨hloc, hI1⟩
    have hs : ∀ x, x ≠ 8 → x ≠ 9 → x ≠ 10 → x ≠ 11 → σ1.loc x = σ.loc x := hloc
    have key := m7_iloop (P := P) (d := d) (σ := σ1) (r0 := r0) (r := r1) (mem0 := mem0) (a := a)
      (a' := a') (um := um) (cat := cat) (lo := lo) (din := din) (m := m) (hi := hi) (h := j)
      (N1 := lo*din*j) hS C ⟨by rw [hs 3 (by omega) (by omega) (by omega) (by omega)]; exact R.e3,
        by rw [hs 4 (by omega) (by omega) (by omega) (by omega)]; exact R.e4,
        by rw [hs 5 (by omega) (by omega) (by omega) (by omega)]; exact R.e5,
        by rw [hs 6 (by omega) (by omega) (by omega) (by omega)]; exact R.e6,
        by rw [hs 7 (by omega) (by omega) (by omega) (by omega)]; exact R.e7,
        by rw [hs 12 (by omega) (by omega) (by omega) (by omega)]; exact R.e12,
        by rw [hs 14 (by omega) (by omega) (by omega) (by omega)]; exact R.e14⟩
      hl8 hcat hlw hdw hj (by ring) hI1
    refine key.mono le_rfl ?_
    rintro σ' r' ⟨hl', hI'⟩
    refine ⟨by rw [hl' 8 (by omega) (by omega) (by omega)]; exact hl8, fun x h8 h9 h10 h11 => ?_, ?_⟩
    · simp only [Function.update_apply]
      split_ifs with hx
      · exact absurd hx h8
      · rw [hl' x h9 h10 h11]; exact hs x h8 h9 h10 h11
    · show M7I mem0 a um cat lo din m r0 a' (lo*m*hi) σ'.mem r' (lo*din*(j+1)) 0
      have : lo*din*(j+1) = lo*din*j+lo*din := by ring
      rw [this]; exact hI'
  · rintro σ1 r1 hl8 ⟨-, h⟩; exact h
  · rintro j σ1 r1 hj hl8 ⟨hloc, -⟩
    have e13' : σ1.loc 13 = hi := by rw [hloc 13 (by omega) (by omega) (by omega) (by omega)]; exact e13
    exact ⟨trivial, by simpa [Expr.val] using e13', trivial⟩
  · simp [Expr.cost]; nlinarith [Nat.zero_le hi, Nat.zero_le (hi*din)]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM7Zero` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `kpass` (M7): the zero fill of the output
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Finset Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem m7_zero {σ : State} {r : Set ℤ} {a' Pn : ℕ} (hS : Std lim)
    (l7 : σ.loc 7 = a') (l16 : σ.loc 16 = Pn) (hsp : a'+Pn ≤ lim.space) :
    IEnds lim P d (Stmt.for 8 (v 16) (.store (v 7 +' v 8) (k 0))) σ r (20*Pn+10) fun σ' r' =>
      (∀ x, x ≠ 8 → σ'.loc x = σ.loc x) ∧ (∀ y, (y < a' ∨ a'+Pn ≤ y) → σ'.mem y = σ.mem y) ∧
      (∀ o < Pn, σ'.mem (a'+o) = 0) ∧ r ⊆ r' ∧ (∀ o < Pn, ((a'+o : ℕ) : ℤ) ∈ r') := by
  have hw := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have hPw : (Pn : ℤ) ≤ lim.word := cS _ (by omega)
  refine IEnds.for (fun j σ1 r1 => (∀ x, x ≠ 8 → σ1.loc x = σ.loc x) ∧
    (∀ y, (y < a' ∨ a'+Pn ≤ y) → σ1.mem y = σ.mem y) ∧ (∀ o < j, σ1.mem (a'+o) = 0) ∧ r ⊆ r1 ∧
    (∀ o < j, ((a'+o : ℕ) : ℤ) ∈ r1)) Pn 8 ?_ ?_ ?_ ?_ hPw ?_
  · refine ⟨fun x h8 => by simp [Function.update_apply, h8], fun y _ => rfl, by simp, fun _ h => h, by simp⟩
  · rintro j σ1 r1 hj hl8 ⟨hloc, hout, hz, hr, hin⟩
    have e7 : σ1.loc 7 = a' := by rw [hloc 7 (by omega)]; exact l7
    have hta : ((a' : ℤ) + j).toNat = a'+j := by omega
    have hds : (a' : ℤ)+j < lim.space := by exact_mod_cast (by omega : a' + j < lim.space)
    have hdw : (a' : ℤ)+j ≤ lim.word := by have := cS (a'+j) (by omega); push_cast at this; exact this
    have hdp : (0:ℤ) ≤ a'+j := by positivity
    refine IEnds.store (by m5s [e7, hl8, hdw, hds, hdp]) (by m5s [hw]) (by m5s [e7, hl8, hds, hdp])
      (by m5s [e7, hl8, hdw, hds, hdp]) (by m5s [hw]) (by simp [Expr.cost]) ?_
    simp only [Expr.val, Op.eval, e7, hl8]
    have hne : ∀ y, (y < a' ∨ a'+Pn ≤ y) → y ≠ a'+j := fun y hy => by omega
    refine ⟨by simpa [Function.update_apply] using hl8, ⟨fun x h8 => by simp [Function.update_apply, h8, hloc x h8], ?_, ?_, ?_, ?_⟩⟩
    · intro y hy
      simp only [Function.update_apply]
      rw [if_neg (by have := hne y hy; omega)]
      exact hout y hy
    · intro o ho
      by_cases h : o = j
      · subst h; simp [hta]
      · simp only [Function.update_apply]
        rw [if_neg (by omega)]
        exact hz o (by omega)
    · exact fun z hz' => Set.mem_insert_of_mem _ (hr hz')
    · intro o ho
      by_cases h : o = j
      · subst h; simp
      · exact Set.mem_insert_of_mem _ (hin o (by omega))
  · rintro σ1 r1 hl8 ⟨hloc, hout, hz, hr, hin⟩ ; exact ⟨hloc, hout, hz, hr, hin⟩
  · rintro j σ1 r1 hj hl8 ⟨hloc, -⟩
    have e16 : σ1.loc 16 = Pn := by rw [hloc 16 (by omega)]; exact l16
    exact ⟨by m5s [e16, hPw], by simp [Expr.val, e16], reads_reg (by simp [oracleNativeRegisterExpr])⟩
  · simp [Expr.cost]; omega

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM7Prod` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `kpass` (M7): the product scan (`h2q3m7U`)

`m7_U`: registers 12, 13, 14 get `∏_{g<f} dm g`, `∏_{f<g<F} dm g` and `dm f`, where `dm g` is
the dimension `mem (dp+g)`. All partial products are `≤` the finals (other dims `≥ 1`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Finset Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The invariant of the product scan at step `j`. -/
def M7UI (dm : ℕ → ℕ) (f : ℕ) (σ0 : State) (r0 : Set ℤ) (j : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  r = r0 ∧ σ.mem = σ0.mem ∧ (∀ x, x ≠ 12 → x ≠ 13 → x ≠ 14 → x ≠ 15 → σ.loc x = σ0.loc x) ∧
    σ.loc 12 = ((∏ g ∈ range (min j f), dm g : ℕ) : ℤ) ∧
    σ.loc 13 = ((∏ g ∈ Ico (f+1) j, dm g : ℕ) : ℤ) ∧
    σ.loc 14 = if f < j then (dm f : ℤ) else 0

theorem m7_Ufor {σ0 : State} {r0 : Set ℤ} {F dp f : ℕ} (dm : ℕ → ℕ) (hS : Std lim)
    (l0 : σ0.loc 0 = F) (l1 : σ0.loc 1 = dp) (l2 : σ0.loc 2 = f)
    (hsp : dp+F ≤ lim.space) (hl : ∀ j < F, ((dp+j : ℕ) : ℤ) ∈ r0) (hf : f < F)
    (hdm : ∀ g < F, σ0.mem (dp+g) = dm g) (hpos : ∀ g < F, g ≠ f → 1 ≤ dm g)
    (hLo : ((∏ g ∈ range f, dm g : ℕ) : ℤ) ≤ lim.word)
    (hHi : ((∏ g ∈ Ico (f+1) F, dm g : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 15 (v 0) (.ite (v 15 <' v 2) (.set 12 (v 12 *' M (v 1 +' v 15)))
      (.ite (v 15 =' v 2) (.set 14 (M (v 1 +' v 15))) (.set 13 (v 13 *' M (v 1 +' v 15))))))
      { σ0 with loc := Function.update (Function.update (Function.update σ0.loc 12 1) 13 1) 14 0 } r0
      (40*F+50) fun σ' r' => M7UI dm f σ0 r0 F σ' r' := by
  have hw := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have hFw : (F : ℤ) ≤ lim.word := cS _ (by omega)
  refine IEnds.for (M7UI dm f σ0 r0) F 30 ?_ ?_ ?_ ?_ hFw ?_
  · refine ⟨rfl, rfl, fun x h12 h13 h14 h15 => ?_, ?_, ?_, ?_⟩
    · simp [Function.update_apply, h12, h13, h14, h15]
    · simp [Function.update_apply]
    · simp [Function.update_apply]
    · simp [Function.update_apply]
  · rintro j σ1 r1 hj hl15 ⟨hr1, hm1, hloc, h12, h13, h14⟩
    have e1 : σ1.loc 1 = dp := by rw [hloc 1 (by omega) (by omega) (by omega) (by omega)]; exact l1
    have e2 : σ1.loc 2 = f := by rw [hloc 2 (by omega) (by omega) (by omega) (by omega)]; exact l2
    have hds : ((dp+j : ℕ) : ℤ) < lim.space := by exact_mod_cast (by omega : dp + j < lim.space)
    have hds' : (dp : ℤ)+j < lim.space := by push_cast at hds; exact hds
    have hdw' : (dp : ℤ)+j ≤ lim.word := by have := cS (dp+j) (by omega); push_cast at this; exact this
    have hdp : (0:ℤ) ≤ dp+j := by positivity
    have hlj' : (dp : ℤ)+j ∈ r1 := by rw [hr1]; exact_mod_cast hl j hj
    have hT : ((dp : ℤ)+j).toNat = dp+j := by omega
    have hmj : σ1.mem (dp+j) = dm j := by rw [hm1]; exact hdm j hj
    have hjw : (j : ℤ) ≤ lim.word := cS _ (by omega)
    have hfin : ∀ σ2 : State, σ2.loc 15 = j → σ2.mem = σ1.mem →
        (∀ x, x ≠ 12 → x ≠ 13 → x ≠ 14 → x ≠ 15 → σ2.loc x = σ1.loc x) →
        σ2.loc 12 = ((∏ g ∈ range (min (j+1) f), dm g : ℕ) : ℤ) →
        σ2.loc 13 = ((∏ g ∈ Ico (f+1) (j+1), dm g : ℕ) : ℤ) →
        σ2.loc 14 = (if f < j+1 then (dm f : ℤ) else 0) →
        σ2.loc 15 = j ∧ M7UI dm f σ0 r0 (j+1)
          { σ2 with loc := Function.update σ2.loc 15 ((j : ℤ)+1) } r1 := by
      intro σ2 h15 hm2 hl2 a b c
      refine ⟨h15, hr1, by simp [hm2, hm1], fun x h12' h13' h14' h15' => ?_, ?_, ?_, ?_⟩
      · simp [Function.update_apply, h15', hl2 x h12' h13' h14' h15', hloc x h12' h13' h14' h15']
      · simpa [Function.update_apply] using a
      · simpa [Function.update_apply] using b
      · simpa [Function.update_apply] using c
    refine IEnds.ite (by m5s [e2, hl15, hjw]) (by m5s [e2, hl15, hjw]) (fun hc => ?_) (fun hc => ?_)
      (by simp [Cond.cost, Expr.cost])
    · have hjf : j < f := by simpa [Cond.Holds, Expr.val, e2, hl15] using hc
      have hpr : ((∏ g ∈ range (j+1), dm g : ℕ) : ℤ) ≤ lim.word := by
        have h1 : ∏ g ∈ range (j+1), dm g ≤ ∏ g ∈ range f, dm g :=
          Finset.prod_le_prod_of_subset_of_one_le' (Finset.range_mono (by omega))
          (fun g hg _ => hpos g (by have := Finset.mem_range.1 hg; omega) (by have := Finset.mem_range.1 hg; omega))
        exact le_trans (by exact_mod_cast h1) hLo
      have hk12 : σ1.loc 12 = ((∏ g ∈ range j, dm g : ℕ) : ℤ) := by rw [h12, min_eq_left (by omega)]
      have hnew : σ1.loc 12 * dm j = ((∏ g ∈ range (j+1), dm g : ℕ) : ℤ) := by
        rw [hk12, Finset.prod_range_succ]; push_cast; ring
      have hpr2 : |∏ i ∈ range (j+1), (dm i : ℤ)| ≤ lim.word := by
        rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ => by positivity)]; exact_mod_cast hpr
      have hnew2 : σ1.loc 12 * dm j = ∏ i ∈ range (j+1), (dm i : ℤ) := by rw [hnew]; push_cast; rfl
      refine IEnds.set (by m5s [e1, hl15, hmj, hT, hnew2, hpr2, hds', hdw', hdp, hw]) (by m5s [e1, hl15, hlj', hT]) (by simp [Expr.cost, Cond.cost]) ?_
      refine hfin _ (by simp [Function.update_apply, hl15]) rfl
        (fun x a b c e => by simp [Function.update_apply, a]) ?_ ?_ ?_
      · simp [Function.update_apply, Expr.val, Op.eval, e1, hl15, hT, hmj, hnew2, min_eq_left (show j+1 ≤ f by omega)]
      · simp [Function.update_apply, h13, Finset.Ico_eq_empty (show ¬ f+1 < j by omega),
          Finset.Ico_eq_empty (show ¬ f+1 < j+1 by omega)]
      · have := h14; simp [Function.update_apply, show ¬ f < j by omega, show ¬ f < j+1 by omega] at this ⊢
        exact this
    · have hfj : f ≤ j := by simpa [Cond.Holds, Expr.val, e2, hl15] using hc
      refine IEnds.ite (by m5s [e2, hl15, hjw]) (by m5s [e2, hl15, hjw]) (fun hc2 => ?_) (fun hc2 => ?_)
        (by simp [Cond.cost, Expr.cost])
      · have hjf : j = f := by simpa [Cond.Holds, Expr.val, e2, hl15] using hc2
        subst hjf
        refine IEnds.set (by m5s [e1, hl15, hmj, hT, hds', hdw', hdp, hw]) (by m5s [e1, hl15, hlj', hT]) (by simp [Expr.cost, Cond.cost]) ?_
        refine hfin _ (by simp [Function.update_apply, hl15]) rfl
          (fun x a b c e => by simp [Function.update_apply, c]) ?_ ?_ ?_
        · simp [Function.update_apply, h12]
        · simp [Function.update_apply, h13]
        · simp [Function.update_apply, Expr.val, e1, hl15, hT, hmj]
      · have hjf : f < j := by
          have : j ≠ f := fun h => hc2 (by simp [Cond.Holds, Expr.val, e2, hl15, h])
          omega
        have hk13 : σ1.loc 13 = ((∏ g ∈ Ico (f+1) j, dm g : ℕ) : ℤ) := h13
        have hnew : σ1.loc 13 * dm j = ((∏ g ∈ Ico (f+1) (j+1), dm g : ℕ) : ℤ) := by
          rw [hk13, Finset.prod_Ico_succ_top (by omega)]; push_cast; ring
        have hpr : ((∏ g ∈ Ico (f+1) (j+1), dm g : ℕ) : ℤ) ≤ lim.word := by
          have h1 : ∏ g ∈ Ico (f+1) (j+1), dm g ≤ ∏ g ∈ Ico (f+1) F, dm g :=
            Finset.prod_le_prod_of_subset_of_one_le' (by
              intro g hg; simp only [Finset.mem_Ico] at hg ⊢; omega)
              (fun g hg _ => hpos g (by have := Finset.mem_Ico.1 hg; omega)
                (by have := Finset.mem_Ico.1 hg; omega))
          exact le_trans (by exact_mod_cast h1) hHi
        have hpr2 : |∏ i ∈ Ico (f+1) (j+1), (dm i : ℤ)| ≤ lim.word := by
          rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ => by positivity)]; exact_mod_cast hpr
        have hnew2 : σ1.loc 13 * dm j = ∏ i ∈ Ico (f+1) (j+1), (dm i : ℤ) := by rw [hnew]; push_cast; rfl
        refine IEnds.set (by m5s [e1, hl15, hmj, hT, hnew2, hpr2, hds', hdw', hdp, hw]) (by m5s [e1, hl15, hlj', hT]) (by simp [Expr.cost, Cond.cost]) ?_
        refine hfin _ (by simp [Function.update_apply, hl15]) rfl
          (fun x a b c e => by simp [Function.update_apply, b]) ?_ ?_ ?_
        · simp [Function.update_apply, h12, min_eq_right (show f ≤ j by omega), min_eq_right (show f ≤ j+1 by omega)]
        · simp [Function.update_apply, Expr.val, Op.eval, e1, hl15, hT, hmj, hnew2]
        · have := h14; simp [Function.update_apply, show f < j by omega, show f < j+1 by omega] at this ⊢
          exact this
  · rintro σ1 r1 hl15 h; exact h
  · rintro j σ1 r1 hj hl15 ⟨hr1, hm1, hloc, h12, h13, h14⟩
    have e0 : σ1.loc 0 = F := by rw [hloc 0 (by omega) (by omega) (by omega) (by omega)]; exact l0
    refine ⟨by m5s [e0, hFw], by simp [Expr.val, e0], reads_reg (by simp [oracleNativeRegisterExpr])⟩
  · simp [Expr.cost]; omega

theorem m7_U {σ : State} {r : Set ℤ} {F dp f : ℕ} (dm : ℕ → ℕ) (hS : Std lim)
    (l0 : σ.loc 0 = F) (l1 : σ.loc 1 = dp) (l2 : σ.loc 2 = f)
    (hsp : dp+F ≤ lim.space) (hl : ∀ j < F, ((dp+j : ℕ) : ℤ) ∈ r) (hf : f < F)
    (hdm : ∀ g < F, σ.mem (dp+g) = dm g) (hpos : ∀ g < F, g ≠ f → 1 ≤ dm g)
    (hLo : ((∏ g ∈ range f, dm g : ℕ) : ℤ) ≤ lim.word)
    (hHi : ((∏ g ∈ Ico (f+1) F, dm g : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d h2q3m7U σ r (40*F+60) fun σ' r' =>
      r' = r ∧ σ'.mem = σ.mem ∧ (∀ x, x ≠ 12 → x ≠ 13 → x ≠ 14 → x ≠ 15 → σ'.loc x = σ.loc x) ∧
      σ'.loc 12 = ((∏ g ∈ range f, dm g : ℕ) : ℤ) ∧
      σ'.loc 13 = ((∏ g ∈ Ico (f+1) F, dm g : ℕ) : ℤ) ∧ σ'.loc 14 = dm f := by
  have hw := hS.const_le
  unfold h2q3m7U
  refine h2q3m5_seqSet (by m5s [hw]) (by m5s [hw]) (by simp [Expr.cost]) ?_
  refine h2q3m5_seqSet (by m5s [hw]) (by m5s [hw]) (by simp [Expr.cost]) ?_
  refine h2q3m5_seqSet (by m5s [hw]) (by m5s [hw]) (by simp [Expr.cost]) ?_
  refine (m7_Ufor (σ0 := σ) (r0 := r) dm hS l0 l1 l2 hsp hl hf hdm hpos hLo hHi).mono ?_ ?_
  · simp [Expr.cost]
  · rintro σ' r' ⟨hr, hm, hloc, h12, h13, h14⟩
    refine ⟨hr, hm, hloc, ?_, ?_, ?_⟩
    · simpa [min_eq_right hf.le] using h12
    · simpa using h13
    · simpa [hf] using h14

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM7Main` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `kpass` (M7): the main (nonzero) branch
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Finset Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The code of the main branch after the product scan. -/
def h2q3m7Main : Stmt :=
  .set 16 (v 12 *' v 3 *' v 13) ;; Stmt.for 8 (v 16) (.store (v 7 +' v 8) (k 0)) ;; h2q3m7S ;;
    .store (v 1 +' v 2) (v 3)

theorem m7_hloop' {σ : State} {r0 r : Set ℤ} {mem0 : ℕ → ℤ} {a a' um cat lo din m hi : ℕ}
    (hS : Std lim) (C : M7Ctx lim r0 mem0 a a' um cat lo din m hi) (R : M7Reg σ m um cat a a' lo din)
    (hcat : 0 < din → (cat : ℤ) ≤ lim.word) (hlw : (lo : ℤ) ≤ lim.word) (hdw : (din : ℤ) ≤ lim.word)
    (hhw : (hi : ℤ) ≤ lim.word) (e13 : σ.loc 13 = hi)
    (hI : M7I mem0 a um cat lo din m r0 a' (lo*m*hi) σ.mem r 0 0) :
    IEnds lim P d h2q3m7S σ r (hi*(din*(lo*(cat*160+20)+10+10)+10+10)+10)
      fun σ' r' => M7I mem0 a um cat lo din m r0 a' (lo*m*hi) σ'.mem r' (lo*din*hi) 0 ∧
        ∀ x, x ≠ 8 → x ≠ 9 → x ≠ 10 → x ≠ 11 → σ'.loc x = σ.loc x := by
  obtain ⟨σ', c, r', he, hc, hq⟩ := m7_hloop (P := P) (d := d) hS C R hcat hlw hdw hhw e13 hI
  refine ⟨σ', c, r', he, hc, hq, fun x h8 h9 h10 h11 => ?_⟩
  exact he.exec.loc_eq_of_notMem_assigns (by
    simp [Stmt.assigns, h2q3m7S, h2q3m7P, Stmt.for, h8, h9, h10, h11])

theorem m7_main {σ : State} {r : Set ℤ} {F dp f m um cat a a' lo hi din : ℕ} (hS : Std lim)
    (l1 : σ.loc 1 = dp) (l2 : σ.loc 2 = f) (l3 : σ.loc 3 = m) (l4 : σ.loc 4 = um)
    (l5 : σ.loc 5 = cat) (l6 : σ.loc 6 = a) (l7 : σ.loc 7 = a')
    (l12 : σ.loc 12 = lo) (l13 : σ.loc 13 = hi) (l14 : σ.loc 14 = din)
    (hf : f < F) (hdpa : dp+F ≤ a') (hm1 : 1 ≤ m) (hm : (m : ℤ) ≤ lim.word) (hlo : 1 ≤ lo) (hhi : 1 ≤ hi)
    (hout : a'+lo*m*hi ≤ lim.space) (hcw : 0 < din → (cat : ℤ) ≤ lim.word) (hdw : din ≤ lo*din*hi) (hPd : lo*din*hi ≤ lim.space)
    (hmap : ∀ i < din, ∀ p < cat, σ.mem (um+i*cat+p) < m)
    (hUm : ∀ i < din, ∀ p < cat, ((um+i*cat+p : ℕ) : ℤ) ∈ r ∧ um+i*cat+p < lim.space ∧ um+i*cat+p < a')
    (hIn : ∀ n < lo*din*hi, ((a+n : ℕ) : ℤ) ∈ r ∧ a+n < lim.space ∧ (a+n < a' ∨ a'+lo*m*hi ≤ a+n))
    (hB : ∀ o < lo*m*hi, m7B σ.mem a um cat lo din m (lo*din*hi) o ≤ lim.word) :
    IEnds lim P d h2q3m7Main σ r (10+(20*(lo*m*hi)+10)+(hi*(din*(lo*(cat*160+20)+10+10)+10+10)+10)+10)
      fun σ' r' => (∀ y, (y < a' ∨ a'+lo*m*hi ≤ y) → y ≠ dp+f → σ'.mem y = σ.mem y) ∧
        σ'.mem (dp+f) = m ∧
        (∀ o < lo*m*hi, σ'.mem (a'+o) = m7S σ.mem a um cat lo din m (lo*din*hi) o) ∧
        r ⊆ r' ∧ (∀ o < lo*m*hi, ((a'+o : ℕ) : ℤ) ∈ r') := by
  have hw := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have hPle : lo*m*hi ≤ lim.space := by omega
  have hlm : lo*m ≤ lo*m*hi := Nat.le_mul_of_pos_right _ hhi
  have hlo' : lo ≤ lo*m := Nat.le_mul_of_pos_right _ hm1
  have hhi' : hi ≤ lo*m*hi := by
    have := Nat.mul_le_mul_right hi (Nat.mul_le_mul hlo hm1); simpa using this
  have hlw : (lo : ℤ) ≤ lim.word := cS _ (by omega)
  have hhw : (hi : ℤ) ≤ lim.word := cS _ (by omega)
  have hPw : ((lo*m*hi : ℕ) : ℤ) ≤ lim.word := cS _ hPle
  have hlmw : ((lo*m : ℕ) : ℤ) ≤ lim.word := cS _ (by omega)
  have hlmw' : (lo : ℤ)*m ≤ lim.word := by exact_mod_cast hlmw
  have hPw' : (lo : ℤ)*m*hi ≤ lim.word := by exact_mod_cast hPw
  unfold h2q3m7Main
  refine h2q3m5_seqSet (by m5s [l12, l3, l13, hlmw', hPw', hw]) (by m5s [hw]) (by simp [Expr.cost]) ?_
  set σ1 : State := { σ with loc := Function.update σ.loc 16 ((v 12 *' v 3 *' v 13).val σ) } with hσ1
  have e16 : σ1.loc 16 = ((lo*m*hi : ℕ) : ℤ) := by
    simp [hσ1, Expr.val, Op.eval, l12, l3, l13]
  have e7 : σ1.loc 7 = a' := by simpa [hσ1, Function.update_apply] using l7
  refine IEnds.seq (20*(lo*m*hi)+10) (m7_zero (a' := a') (Pn := lo*m*hi) hS e7 (by simpa using e16) hout) ?_ (by simp [Expr.cost]; omega)
  rintro σ2 r2 ⟨hl2, hout2, hz2, hr2, hin2⟩
  have hI : M7I σ.mem a um cat lo din m r a' (lo*m*hi) σ2.mem r2 0 0 := by
    refine ⟨fun y hy => ?_, fun o ho => ?_, hr2, hin2⟩
    · rw [hout2 y hy]
    · rw [hz2 o ho]; simp [m7S, m7Q]
  have C : M7Ctx lim r σ.mem a a' um cat lo din m hi :=
    ⟨hmap, hUm, hIn, hout, hlo, hB⟩
  have R : M7Reg σ2 m um cat a a' lo din := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hl2 3 (by omega)]; simpa [hσ1, Function.update_apply] using l3
    · rw [hl2 4 (by omega)]; simpa [hσ1, Function.update_apply] using l4
    · rw [hl2 5 (by omega)]; simpa [hσ1, Function.update_apply] using l5
    · rw [hl2 6 (by omega)]; simpa [hσ1, Function.update_apply] using l6
    · rw [hl2 7 (by omega)]; exact e7
    · rw [hl2 12 (by omega)]; simpa [hσ1, Function.update_apply] using l12
    · rw [hl2 14 (by omega)]; simpa [hσ1, Function.update_apply] using l14
  have e13 : σ2.loc 13 = hi := by rw [hl2 13 (by omega)]; simpa [hσ1, Function.update_apply] using l13
  refine IEnds.seq (hi*(din*(lo*(cat*160+20)+10+10)+10+10)+10)
    (m7_hloop' (P := P) (d := d) hS C R (fun h => hcw h) hlw (cS _ (by omega)) hhw e13 hI) ?_ (by simp [Expr.cost]; omega)
  rintro σ3 r3 ⟨hI3, hl3⟩
  have g1 : σ3.loc 1 = dp := by rw [hl3 1 (by omega) (by omega) (by omega) (by omega), hl2 1 (by omega)]; simpa [hσ1, Function.update_apply] using l1
  have g2 : σ3.loc 2 = f := by rw [hl3 2 (by omega) (by omega) (by omega) (by omega), hl2 2 (by omega)]; simpa [hσ1, Function.update_apply] using l2
  have g3 : σ3.loc 3 = m := by rw [hl3 3 (by omega) (by omega) (by omega) (by omega)]; exact R.e3
  have hdf : dp+f < lim.space := by omega
  have hdf' : (dp : ℤ)+f < lim.space := by exact_mod_cast hdf
  have hdw' : (dp : ℤ)+f ≤ lim.word := by have := cS (dp+f) (by omega); push_cast at this; exact this
  have hr3 : ∀ j < F, True := fun _ _ => trivial
  have hT : ((dp : ℤ)+f).toNat = dp+f := by omega
  refine IEnds.store (by m5s [g1, g2, hdf', hdw', hw]) (by m5s [g3, hm]) (by m5s [g1, g2, hdf', hw])
    (by m5s [hw]) (by m5s [hw]) (by simp [Expr.cost]; omega) ?_
  obtain ⟨h1, h2, h3, h4⟩ := hI3
  simp only [Expr.val, Op.eval, g1, g2, g3, hT]
  refine ⟨fun y hy hne => ?_, by simp, fun o ho => ?_, fun z hz => ?_, fun o ho => ?_⟩
  · simp only [Function.update_apply]; rw [if_neg (by omega)]; exact h1 y hy
  · simp only [Function.update_apply]; rw [if_neg (by omega)]
    rw [h2 o ho]; simp [m7S, m7Q]
  · exact Set.mem_insert_of_mem _ (h3 hz)
  · exact Set.mem_insert_of_mem _ (h4 o ho)


end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM7Surj` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `kpass` (M7): `h2Q3MRad` is onto `range ∏ dims` (from the box)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Finset

theorem m7_mixed_exists (D : ℕ → ℕ) : ∀ F o, o < ∏ g ∈ range F, D g →
    ∃ K : ℕ → ℕ, (∀ g < F, K g < D g) ∧ ∑ g ∈ range F, K g * ∏ g' ∈ range g, D g' = o := by
  intro F
  induction F with
  | zero => intro o ho; simp at ho; exact ⟨fun _ => 0, by simp, by simp [ho]⟩
  | succ F ih =>
    intro o ho
    rw [Finset.prod_range_succ] at ho
    set P := ∏ g ∈ range F, D g with hP
    have hPpos : 0 < P := by
      rcases Nat.eq_zero_or_pos P with h | h
      · rw [h] at ho; simp at ho
      · exact h
    have hq : o % P < ∏ g ∈ range F, D g := Nat.mod_lt _ hPpos
    obtain ⟨K, hK, hs⟩ := ih (o % P) hq
    have ht : o / P < D F := by
      rw [Nat.div_lt_iff_lt_mul hPpos]; linarith
    refine ⟨fun g => if g < F then K g else o / P, fun g hg => ?_, ?_⟩
    · by_cases h : g < F
      · simp [h]; exact hK g h
      · have : g = F := by omega
        subst this; simpa using ht
    · rw [Finset.sum_range_succ]
      have : ∑ g ∈ range F, (if g < F then K g else o / P) * ∏ g' ∈ range g, D g' =
          ∑ g ∈ range F, K g * ∏ g' ∈ range g, D g' :=
        Finset.sum_congr rfl fun g hg => by simp [Finset.mem_range.1 hg]
      rw [this, hs]
      simp only [lt_irrefl, if_false]
      rw [← hP]
      have := Nat.mod_add_div o P
      linarith

theorem m7_rad_surj {F : ℕ} (dims : Fin F → ℕ) (o : ℕ) (ho : o < ∏ g, dims g) :
    ∃ k ∈ h2Q3MBox dims, h2Q3MRad dims k = o := by
  have h1 : ∏ g, dims g = ∏ g ∈ range F, m7Dn dims g := by
    rw [← Fin.prod_univ_eq_prod_range (fun g => m7Dn dims g) F]
    exact Finset.prod_congr rfl fun g _ => by simp [m7Dn, g.2]
  rw [h1] at ho
  obtain ⟨K, hK, hs⟩ := m7_mixed_exists (m7Dn dims) F o ho
  refine ⟨fun g => K g.val, ?_, ?_⟩
  · rw [Fintype.mem_piFinset]; intro g
    have := hK g.val g.2
    simpa [m7Dn, g.2] using this
  · rw [h2q3m9_rad]
    rw [← hs]
    refine Finset.sum_congr rfl fun g hg => ?_
    have hg := Finset.mem_range.1 hg
    simp [hg, m7Dn]

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM7WB` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `kpass` (M7): the word bound of the scatter from the spec's word bound
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Finset

section

variable {F : ℕ}

theorem m7_lo_upd (dims : Fin F → ℕ) (f : Fin F) (x : ℕ) :
    m7Lo (Function.update dims f x) f = m7Lo dims f ∧ m7Hi (Function.update dims f x) f = m7Hi dims f := by
  have hD : ∀ g, g ≠ f.val → m7Dn (Function.update dims f x) g = m7Dn dims g := by
    intro g hg
    by_cases h : g < F
    · have : (⟨g, h⟩ : Fin F) ≠ f := fun e => hg (by rw [← e])
      simp [m7Dn, h, Function.update_of_ne this]
    · simp [m7Dn, h]
  constructor
  · exact Finset.prod_congr rfl fun g hg => hD g (by have := Finset.mem_range.1 hg; omega)
  · exact Finset.prod_congr rfl fun g hg => hD g (by have := Finset.mem_Ico.1 hg; omega)

theorem m7_prod_upd (dims : Fin F → ℕ) (f : Fin F) (m : ℕ) :
    ∏ g, Function.update dims f m g = m7Lo dims f * m * m7Hi dims f := by
  rw [m7_prod_split (Function.update dims f m) f, (m7_lo_upd dims f m).1, (m7_lo_upd dims f m).2]
  simp

theorem m7_hB (mem : ℕ → ℤ) (a um cat m : ℕ) (dims : Fin F → ℕ) (z : (Fin F → ℕ) → ℤ) (f : Fin F)
    (W : ℤ) (hArr : ∀ k ∈ h2Q3MBox dims, mem (a+h2Q3MRad dims k) = z k)
    (hmap : ∀ i < dims f, ∀ p < cat, mem (um+i*cat+p) < m)
    (hW : ∀ k ∈ h2Q3MBox (Function.update dims f m), ∑ i ∈ Finset.range (dims f),
      (h2Q3MCnt mem um cat (k f) i : ℤ)*|z (Function.update k f i)| ≤ W)
    (o : ℕ) (ho : o < m7Lo dims f * m * m7Hi dims f) :
    m7B mem a um cat (m7Lo dims f) (dims f) m (m7Lo dims f * dims f * m7Hi dims f) o ≤ W := by
  obtain ⟨k, hk, hko⟩ := m7_rad_surj (Function.update dims f m) o (by rw [m7_prod_upd]; exact ho)
  have key := m7_final mem (fun n => |mem (a+n)|) um cat m dims (fun k => |z k|) f
    (by intro k hk; simp [hArr k hk]) hmap k hk
  rw [hko, m7_prod_split dims f] at key
  subst hko
  refine le_trans (le_of_eq ?_) (hW k hk)
  rw [← key]
  rfl

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM7Post` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `kpass` (M7): the postcondition pieces
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Finset Light ThreeSumApsp.WordRam APSPResearch.Mix

section

variable {F : ℕ}

theorem m7_rad_lt (dims : Fin F → ℕ) (k : Fin F → ℕ) (hk : k ∈ h2Q3MBox dims) :
    h2Q3MRad dims k < ∏ g, dims g := by
  have h1 : ∏ g, dims g = ∏ g ∈ range F, m7Dn dims g := by
    rw [← Fin.prod_univ_eq_prod_range (fun g => m7Dn dims g) F]
    exact Finset.prod_congr rfl fun g _ => by simp [m7Dn, g.2]
  rw [h1, h2q3m9_rad]
  have := h2q3m7_mixed_lt (m7Dn dims) (m7Kn k) 0 F (Nat.zero_le _) (fun g _ hg => by
    have := Finset.mem_range.1 (Fintype.mem_piFinset.1 hk ⟨g, hg⟩)
    simpa [m7Dn, m7Kn, hg] using this)
  simp only [Nat.Ico_zero_eq_range] at this
  exact this

theorem m7_post_arr (mem μ' : ℕ → ℤ) (a a' um cat m : ℕ) (dims : Fin F → ℕ) (z : (Fin F → ℕ) → ℤ)
    (f : Fin F) (hArr : ∀ k ∈ h2Q3MBox dims, mem (a+h2Q3MRad dims k) = z k)
    (hmap : ∀ i < dims f, ∀ p < cat, mem (um+i*cat+p) < m)
    (hS : ∀ o < ∏ g, Function.update dims f m g, μ' (a'+o) =
      m7S mem a um cat (m7Lo dims f) (dims f) m (m7Lo dims f * dims f * m7Hi dims f) o) :
    H2Q3MArr (Function.update dims f m)
      (fun k => ∑ i ∈ Finset.range (dims f), (h2Q3MCnt mem um cat (k f) i : ℤ)*z (Function.update k f i))
      μ' a' := by
  intro k hk
  rw [hS _ (m7_rad_lt _ k hk)]
  have := m7_final mem (m7X mem a) um cat m dims z f (fun k hk => by simpa [m7X] using hArr k hk) hmap k hk
  beta_reduce
  rw [← this, m7_prod_split dims f]
  unfold m7S
  exact Finset.sum_congr rfl fun n _ => (m7_Add_eq mem a um cat (m7Lo dims f) (dims f) m n _).symm

theorem m7_post_seg (mem μ' : ℕ → ℤ) (dp a' m : ℕ) (dims : Fin F → ℕ) (f : Fin F)
    (hseg : Seg mem dp (List.ofFn fun f => (dims f : ℤ))) (hdp : dp+F ≤ a')
    (h1 : ∀ y, y < a' → y ≠ dp+f.val → μ' y = mem y) (h2 : μ' (dp+f.val) = m) :
    Seg μ' dp (List.ofFn fun g => (Function.update dims f m g : ℤ)) := by
  intro i hi
  have hiF : i < F := by simpa using hi
  simp only [List.getElem_ofFn]
  by_cases h : i = f.val
  · subst h; simpa using h2
  · have hne : (⟨i, hiF⟩ : Fin F) ≠ f := fun e => h (by rw [← e])
    rw [h1 (dp+i) (by omega) (by omega), hseg i (by simpa using hiF), Function.update_of_ne hne]
    simp

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM7Nz` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `kpass` (M7): the nonzero branch, from the spec's hypotheses
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Finset Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ} {F : ℕ}

theorem m7_pos (dims : Fin F → ℕ) (f : Fin F) (hpos : ∀ g : Fin F, g ≠ f → 1 ≤ dims g) :
    1 ≤ m7Lo dims f ∧ 1 ≤ m7Hi dims f := by
  constructor
  · show 0 < ∏ g ∈ range f, m7Dn dims g
    refine Finset.prod_pos fun g hg => ?_
    have := Finset.mem_range.1 hg
    have hgF : g < F := by have := f.2; omega
    have h1 := hpos ⟨g, hgF⟩ (fun e => by have := congrArg Fin.val e; simp at this; omega)
    simp only [m7Dn, hgF, dif_pos]; omega
  · show 0 < ∏ g ∈ Ico (f.val+1) F, m7Dn dims g
    refine Finset.prod_pos fun g hg => ?_
    have := Finset.mem_Ico.1 hg
    have h1 := hpos ⟨g, this.2⟩ (fun e => by have h3 := congrArg Fin.val e; simp at h3; omega)
    simp only [m7Dn, this.2, dif_pos]; omega

/-- The facts the main branch needs, from the spec's. -/
theorem m7_ctx {mem : ℕ → ℤ} {live : Set ℤ} {dims : Fin F → ℕ} {z : (Fin F → ℕ) → ℤ} {f : Fin F}
    {m um cat a a' top : ℕ} (hm1 : 1 ≤ m) (hpos : ∀ g : Fin F, g ≠ f → 1 ≤ dims g)
    (hmap : ∀ i < dims f, ∀ p < cat, mem (um+i*cat+p) < m) (hArr : H2Q3MArr dims z mem a)
    (hum : H2Q3SIn live 0 top um (dims f*cat)) (hin : oracleLightDenseSpan live a (∏ f, dims f) ∧ a+∏ f, dims f ≤ lim.space)
    (htop : top ≤ a') (hs : a'+∏ g, Function.update dims f m g ≤ lim.space)
    (hdis : (a'+∏ g, Function.update dims f m g ≤ a ∨ a+∏ g, dims g ≤ a')) 
    (hW : ∀ k ∈ h2Q3MBox (Function.update dims f m), ∑ i ∈ Finset.range (dims f),
      (h2Q3MCnt mem um cat (k f) i : ℤ)*|z (Function.update k f i)| ≤ lim.word) :
    M7Ctx lim live mem a a' um cat (m7Lo dims f) (dims f) m (m7Hi dims f) := by
  obtain ⟨hlo, hhi⟩ := m7_pos dims f hpos
  have hPn := m7_prod_upd dims f m
  refine ⟨hmap, fun i hi p hp => ?_, fun n hn => ?_, by rw [← hPn]; exact hs, hlo, ?_⟩
  · have hlt : um+i*cat+p < um+dims f*cat := by nlinarith
    have : um+dims f*cat ≤ top := hum.2.1
    refine ⟨?_, by omega, by omega⟩
    have := hum.2.2 (i*cat+p) (by positivity) (by exact_mod_cast (by nlinarith : i*cat+p < dims f*cat))
    simpa [add_assoc] using this
  · rw [← m7_prod_split] at hn
    have h1 := hin.2
    refine ⟨?_, by omega, ?_⟩
    · have := hin.1 n (by positivity) (by exact_mod_cast hn)
      simpa using this
    · rcases hdis with h | h
      · right; rw [hPn] at h; omega
      · left; omega
  · intro o ho
    exact m7_hB mem a um cat m dims z f lim.word hArr hmap hW o ho

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM7Nz2` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `kpass` (M7): the nonzero branch (U scan and main)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Finset Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ} {F : ℕ}

/-- The postcondition of the spec. -/
def M7Post (live : Set ℤ) (mem : ℕ → ℤ) (dims : Fin F → ℕ) (z : (Fin F → ℕ) → ℤ) (f : Fin F)
    (m dp um cat a a' : ℕ) (μ' : ℕ → ℤ) (r' : Set ℤ) : Prop :=
  SameOn (fun y => (y < a' ∨ a'+∏ g, Function.update dims f m g ≤ y) ∧ (y < dp ∨ dp+F ≤ y)) mem μ' ∧
    live ⊆ r' ∧ Seg μ' dp (List.ofFn fun g => (Function.update dims f m g : ℤ)) ∧
    H2Q3SIn r' 0 (a'+∏ g, Function.update dims f m g) a' (∏ g, Function.update dims f m g) ∧
    H2Q3MArr (Function.update dims f m)
      (fun k => ∑ i ∈ Finset.range (dims f), (h2Q3MCnt mem um cat (k f) i : ℤ)*z (Function.update k f i))
      μ' a'

/-- From the pointwise facts of the output to the spec's postcondition. -/
theorem m7_post {live : Set ℤ} {mem μ' : ℕ → ℤ} {dims : Fin F → ℕ} {z : (Fin F → ℕ) → ℤ} {f : Fin F}
    {m dp um cat a a' : ℕ} {r' : Set ℤ} (hseg : Seg mem dp (List.ofFn fun f => (dims f : ℤ)))
    (hdpa : dp+F ≤ a') (hArr : H2Q3MArr dims z mem a)
    (hmap : ∀ i < dims f, ∀ p < cat, mem (um+i*cat+p) < m)
    (h1 : ∀ y, (y < a' ∨ a'+∏ g, Function.update dims f m g ≤ y) → y ≠ dp+f.val → μ' y = mem y)
    (h2 : μ' (dp+f.val) = m)
    (h3 : ∀ o < ∏ g, Function.update dims f m g, μ' (a'+o) =
      m7S mem a um cat (m7Lo dims f) (dims f) m (m7Lo dims f * dims f * m7Hi dims f) o)
    (h4 : live ⊆ r') (h5 : ∀ o < ∏ g, Function.update dims f m g, ((a'+o : ℕ) : ℤ) ∈ r') :
    M7Post live mem dims z f m dp um cat a a' μ' r' := by
  refine ⟨fun y ⟨hy1, hy2⟩ => h1 y hy1 (by omega), h4,
    m7_post_seg mem μ' dp a' m dims f hseg hdpa (fun y hy hne => h1 y (Or.inl hy) hne) h2,
    ⟨Nat.zero_le _, le_rfl, fun i hi hil => ?_⟩, m7_post_arr mem μ' a a' um cat m dims z f hArr hmap h3⟩
  have := h5 i.toNat (by omega)
  simpa [Int.toNat_of_nonneg hi] using this

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM7Nz3` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `kpass` (M7): the nonzero branch, assembled
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Finset Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ} {F : ℕ}

theorem m7_nz {σ : State} {mem : ℕ → ℤ} {live : Set ℤ} {dims : Fin F → ℕ} {z : (Fin F → ℕ) → ℤ}
    {f : Fin F} {m dp um cat a a' top : ℕ} (hS : Std lim) (hm : (m : ℤ) ≤ lim.word)
    (hseg : Seg mem dp (List.ofFn fun f => (dims f : ℤ))) (hdspan : oracleLightDenseSpan live dp F)
    (hum : H2Q3SIn live 0 top um (dims f*cat))
    (hmap : ∀ i < dims f, ∀ p < cat, mem (um+i*cat+p) < m) (hArr : H2Q3MArr dims z mem a)
    (hin : oracleLightDenseSpan live a (∏ f, dims f) ∧ a+∏ f, dims f ≤ lim.space) (htop : top ≤ a')
    (hs : a'+∏ g, Function.update dims f m g ≤ lim.space)
    (hdis : (a'+∏ g, Function.update dims f m g ≤ a ∨ a+∏ g, dims g ≤ a')) (hdpa : dp+F ≤ a')
    (hW : ∀ k ∈ h2Q3MBox (Function.update dims f m), ∑ i ∈ Finset.range (dims f),
      (h2Q3MCnt mem um cat (k f) i : ℤ)*|z (Function.update k f i)| ≤ lim.word)
    (hm1 : 1 ≤ m) (hpos : ∀ g : Fin F, g ≠ f → 1 ≤ dims g) (hmem : σ.mem = mem)
    (l0 : σ.loc 0 = F) (l1 : σ.loc 1 = dp) (l2 : σ.loc 2 = f.val) (l3 : σ.loc 3 = m)
    (l4 : σ.loc 4 = um) (l5 : σ.loc 5 = cat) (l6 : σ.loc 6 = a) (l7 : σ.loc 7 = a') :
    IEnds lim P d (h2q3m7U ;; h2q3m7Main) σ live
      (40*F+60 + (10+(20*(m7Lo dims f*m*m7Hi dims f)+10)+(m7Hi dims f*(dims f*(m7Lo dims f*(cat*160+20)+10+10)+10+10)+10)+10))
      (fun σ' r' => M7Post live mem dims z f m dp um cat a a' σ'.mem r') := by
  have hw := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have hctx := m7_ctx (lim := lim) (live := live) hm1 hpos hmap hArr hum hin htop hs hdis hW
  obtain ⟨hlo, hhi⟩ := m7_pos dims f hpos
  have hPn := m7_prod_upd dims f m
  have hpd := m7_prod_split dims f
  have hfF := f.2
  have hdf : m7Dn dims f.val = dims f := by simp [m7Dn, hfF]
  have hPle : m7Lo dims f * m * m7Hi dims f ≤ lim.space := by rw [← hPn]; omega
  have hlom : m7Lo dims f ≤ m7Lo dims f * m * m7Hi dims f := by
    have := Nat.mul_le_mul_right (m7Hi dims f) (Nat.mul_le_mul_left (m7Lo dims f) hm1)
    nlinarith
  have hhim : m7Hi dims f ≤ m7Lo dims f * m * m7Hi dims f := by
    have := Nat.mul_le_mul_right (m7Hi dims f) (Nat.mul_le_mul hlo hm1); simpa using this
  have hdm : ∀ g < F, σ.mem (dp+g) = ((m7Dn dims g : ℕ) : ℤ) := fun g hg => by
    rw [hmem, hseg g (by simpa using hg)]; simp [m7Dn, hg]
  have hsp : dp+F ≤ lim.space := by omega
  have hdl : ∀ j < F, ((dp+j : ℕ) : ℤ) ∈ live := fun j hj => by
    have := hdspan j (by positivity) (by exact_mod_cast hj); simpa using this
  refine IEnds.seq (40*F+60) (m7_U (m7Dn dims) hS l0 l1 l2 hsp hdl hfF hdm (fun g hg hne => ?_) ?_ ?_) ?_ (by omega)
  · have h1 := hpos ⟨g, hg⟩ (fun e => hne (by simpa using congrArg Fin.val e))
    simp only [m7Dn, hg, dif_pos]; omega
  · exact le_trans (by exact_mod_cast hlom) (cS _ hPle)
  · exact le_trans (by exact_mod_cast hhim) (cS _ hPle)
  rintro σ2 r2 ⟨hr, hm2, hloc, h12, h13, h14⟩
  subst hr
  have hmem2 : σ2.mem = mem := hm2.trans hmem
  have key := m7_main (P := P) (d := d) (σ := σ2) (r := r2) (F := F) (dp := dp) (f := f.val) (m := m) (um := um) (cat := cat)
    (a := a) (a' := a') (lo := m7Lo dims f) (hi := m7Hi dims f) (din := dims f) hS
    (by rw [hloc 1 (by omega) (by omega) (by omega) (by omega)]; exact l1)
    (by rw [hloc 2 (by omega) (by omega) (by omega) (by omega)]; exact l2)
    (by rw [hloc 3 (by omega) (by omega) (by omega) (by omega)]; exact l3)
    (by rw [hloc 4 (by omega) (by omega) (by omega) (by omega)]; exact l4)
    (by rw [hloc 5 (by omega) (by omega) (by omega) (by omega)]; exact l5)
    (by rw [hloc 6 (by omega) (by omega) (by omega) (by omega)]; exact l6)
    (by rw [hloc 7 (by omega) (by omega) (by omega) (by omega)]; exact l7)
    (by simpa [m7Lo] using h12) (by simpa [m7Hi] using h13) (by simpa [hdf] using h14)
    hfF hdpa hm1 hm hlo hhi (by rw [← hPn]; exact hs)
    (fun h => by
      have : cat ≤ dims f*cat := Nat.le_mul_of_pos_left _ h
      have := hum.2.1; exact cS _ (by omega))
    (by have := Nat.mul_le_mul (Nat.mul_le_mul hlo (le_refl (dims f))) hhi; simpa using this) (by rw [← hpd]; have := hin.2; omega)
    (by rw [hmem2]; exact hctx.hmap) hctx.hUm hctx.hIn
    (by rw [hmem2]; exact hctx.hB)
  rw [hmem2] at key
  refine key.mono (by omega) ?_
  rintro σ' r' ⟨h1, h2, h3, h4, h5⟩
  rw [← hPn] at h1 h3 h5
  have h4 : r2 ⊆ r' := h4
  exact m7_post hseg hdpa hArr hmap h1 h2 h3 h4 h5

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankWGuard` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3kw_guard {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {mem : ℕ → ℤ} {live : Set ℤ}
    {ctx : ℕ} (h : H2QCtxOk ps lim x hp hn source plan b mem live ctx) :
    x.p ≤ x.n ∧ (x.s*x.p)^4 ≤ x.n := by
  obtain ⟨fr0, stop, hF, -⟩ := h
  have hg := hF.1.guard
  exact ⟨hg.1.1.1, hg.2.2⟩

theorem h2Q3K_guard_done : type_of% @h2Q3K_guard := fun h => h2q3kw_guard h

end
end Frontier
end APSPResearch

end

-- ported by pkg/scripts/port.py

import Submission.M128
import Submission.M131
import Submission.M134
import Submission.M146
import Submission.M157
import Submission.M4
import Submission.M92
import Submission.M96

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `FrontierH2_Q3_OwnersSelK6G25` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 select K6 `driver` (prefix `nsd_`), part G25: the `0 < cols` branch
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix H2q3s5

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {P : Program} {d B : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {k : H2Q3NKObj C x hp}
  {mem : ℕ → ℤ} {live : Set ℤ} {rt wt dsc : ℕ}

/-- The time bound of the `0 < cols` branch. -/
def nsdBpos (k : H2Q3NKObj C x hp) (mem : ℕ → ℤ) (rt wt c0 c1 c5 : ℕ) : ℕ :=
  410+c1*(k.o.T*(h2QSites x hp+k.o.F+1)+1)+c0*((h2QReqs x hp+1)*(Nat.log 2 (h2QReqs x hp)+1)*(3+1))+
    439*h2QReqs x hp+21*k.ng+
    c5*∑ z ∈ nsdReps (x := x) (hp := hp) rt wt mem (h2QReqs x hp), h2Q3NRowWork k mem z

theorem nsd_pos (hB : (B : ℤ) ≤ lim.word) (hBsp : lim.space ≤ B) (hB10 : 10 ≤ B)
    {A : H2Q3NSAddr} {c0 c1 c5 : ℕ}
    (hsort : H2Q3NSortSpec c0 A.sort P) (hSg : H2Q3NSglobSpec C Q Nb M ε ps c1 A P)
    (hrow : H2Q3NRowSpec C Q Nb M ε ps c5 A P)
    (htri : P[A.driver+2]? = some nsdTri) (hks : P[A.driver+3]? = some nsdKs)
    (hrp : P[A.driver+4]? = some nsdRp)
    (E : NsdEnv C Q Nb M ε ps lim d hn source plan b hb k mem live) {rd ra ctx lo : ℕ}
    (hr : NsdRd k mem live lim.space rd ra ctx dsc rt wt lo) (hcols : 0 < k.o.D.cols)
    (t0 : SlSt) (h1 : t0.ρ 1 = k.r₁) (h2 : t0.ρ 2 = k.fr₁) (tμ : t0.μ = mem) (tr : t0.r = live) :
    IEnds lim P d (smStmt nsdPA ;; .ite (.eq (v 11) (Light.k 0)) (nsdZB A) (nsdPB A)) t0.σ live
      (nsdBpos k mem rt wt c0 c1 c5)
      (NsdPost C Q Nb M ε ps lim hn source plan b hb k mem) := by
  refine IEnds.mono (nsd_s1 hB hBsp hB10 E hr t0 h1 h2 tμ tr (T5 := 310+c1*(k.o.T*(h2QSites x hp+k.o.F+1)+1)+
      c0*((h2QReqs x hp+1)*(Nat.log 2 (h2QReqs x hp)+1)*(3+1))+439*h2QReqs x hp+21*k.ng+
      c5*∑ z ∈ nsdReps (x := x) (hp := hp) rt wt mem (h2QReqs x hp), h2Q3NRowWork k mem z)
    (REST := .ite (.eq (v 11) (Light.k 0)) (nsdZB A) (nsdPB A)) ?_) (by unfold nsdBpos; omega) (fun _ _ h => h)
  intro t hreg tμ' tr' hρ r' hr'
  have h11 : t.σ.loc 11 = ((k.o.D.cols : ℕ) : ℤ) := by
    show ((t.ρ 11 : ℕ) : ℤ) = _
    rw [hreg.r11]
  have h0 : ((k.o.D.cols : ℕ) : ℤ) ≠ ((0 : ℕ) : ℤ) := by
    have : k.o.D.cols ≠ 0 := by omega
    exact_mod_cast this
  refine IEnds.iteL (t := ((k.o.D.cols : ℕ) : ℤ) = ((0 : ℕ) : ℤ))
    (ICR.eq (IPR.var h11) (IPR.const (n := 0) (by have := E.std.const_le; omega)))
    (fun ht => absurd ht h0) (fun _ => ?_) (by simp [Cond.cost, Expr.cost]; omega)
  simp only [nsdPB, nsdSeq]
  have hcost := nsd_tail_cost (k := k) (mem := mem) (rt := rt) (wt := wt) c5
  refine IEnds.mono (nsd_st_a hB hBsp hSg E t hreg (fun y hy => by rw [tμ']) (by rw [tr']) r' hr'
    (T5 := 22+43*h2QReqs x hp+c0*((h2QReqs x hp+1)*(Nat.log 2 (h2QReqs x hp)+1)*(3+1))+(35+21*k.ng+80*h2QReqs x hp+(316*h2QReqs x hp+c5*∑ z ∈ nsdReps (x := x) (hp := hp) rt wt mem (h2QReqs x hp), h2Q3NRowWork k mem z+212))) fun t1 hb1 r1 hr1 => ?_)
    (by simp [Cond.cost, Expr.cost]; omega) (fun _ _ h => h)
  refine IEnds.mono (nsd_st_b hB hBsp htri hsort E hr t1 hb1 r1 hr1
    (T5 := 35+21*k.ng+80*h2QReqs x hp+(316*h2QReqs x hp+c5*∑ z ∈ nsdReps (x := x) (hp := hp) rt wt mem (h2QReqs x hp), h2Q3NRowWork k mem z+212)) fun t2 hb2 hseg hden r2 hr2 => ?_)
    (by simp [Expr.cost]; omega) (fun _ _ h => h)
  refine IEnds.mono (nsd_st_c hB hBsp hks hrp E t2 hb2 hseg hden r2 hr2
    (T5 := 316*h2QReqs x hp+c5*∑ z ∈ nsdReps (x := x) (hp := hp) rt wt mem (h2QReqs x hp), h2Q3NRowWork k mem z+212) fun t3 hLS r3 hr3 => ?_) (by simp [Expr.cost]; omega) (fun _ _ h => h)
  exact IEnds.mono (nsd_tail hB hBsp hrow E hr hcols t3 hLS r3 hr3) (by rw [hcost]) (fun _ _ h => h)

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersSelK6G26` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 select K6 `driver` (prefix `nsd_`), part G26: the `cols = 0` branch
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix H2q3s5

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {P : Program} {d B : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {k : H2Q3NKObj C x hp}
  {mem : ℕ → ℤ} {live : Set ℤ} {rt wt dsc : ℕ}

theorem nsd_neg (hB : (B : ℤ) ≤ lim.word) (hBsp : lim.space ≤ B) (hB10 : 10 ≤ B)
    {A : H2Q3NSAddr}
    (hinit : P[A.driver+1]? = some h2q3m3Init) (hao : P[A.driver+5]? = some nsdAo)
    (E : NsdEnv C Q Nb M ε ps lim d hn source plan b hb k mem live) {rd ra ctx lo : ℕ}
    (hr : NsdRd k mem live lim.space rd ra ctx dsc rt wt lo) (hc0 : k.o.D.cols = 0)
    (t0 : SlSt) (h1 : t0.ρ 1 = k.r₁) (h2 : t0.ρ 2 = k.fr₁) (tμ : t0.μ = mem) (tr : t0.r = live) :
    IEnds lim P d (smStmt nsdPA ;; .ite (.eq (v 11) (Light.k 0)) (nsdZB A) (nsdPB A)) t0.σ live
      (360+26*k.ng+33*h2QReqs x hp)
      (NsdPost C Q Nb M ε ps lim hn source plan b hb k mem) := by
  refine IEnds.mono (nsd_s1 hB hBsp hB10 E hr t0 h1 h2 tμ tr (T5 := 260+26*k.ng+33*h2QReqs x hp)
    (REST := .ite (.eq (v 11) (Light.k 0)) (nsdZB A) (nsdPB A)) ?_) (by omega) (fun _ _ h => h)
  intro t hreg tμ' tr' hρ r' hr'
  have h11 : t.σ.loc 11 = ((k.o.D.cols : ℕ) : ℤ) := by
    show ((t.ρ 11 : ℕ) : ℤ) = _
    rw [hreg.r11]
  refine IEnds.iteL (t := ((k.o.D.cols : ℕ) : ℤ) = ((0 : ℕ) : ℤ))
    (ICR.eq (IPR.var h11) (IPR.const (n := 0) (by have := E.std.const_le; omega)))
    (fun _ => ?_) (fun ht => absurd (by rw [hc0]) ht) (by simp [Cond.cost, Expr.cost]; omega)
  have hz := nsd_zb hB hBsp hinit hao E hr t hreg tμ' tr' hc0 r' hr'
  refine IEnds.mono hz (by simp [Expr.cost]; omega) (fun _ _ h => h)

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersSelK6G27` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 select K6 `driver` (prefix `nsd_`), part G27: the cost bounds
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix H2q3s5

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {P : Program} {d B : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {k : H2Q3NKObj C x hp}
  {mem : ℕ → ℤ} {live : Set ℤ} {rt wt dsc : ℕ}

theorem nsd_rows_pos (h : k.Rec Q Nb M ε ps lim hn source plan b hb mem live) (s : Fin k.ng) :
    1 ≤ k.rows s := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hsur, -⟩ := h
  obtain ⟨z, hz⟩ := hsur s
  unfold H2Q3NKObj.rows
  refine Finset.card_pos.2 ⟨k.o.D.query z, Finset.mem_image.2 ⟨z, Finset.mem_filter.2 ⟨Finset.mem_univ _, hz⟩, rfl⟩⟩

theorem nsd_ng_le_rows (h : k.Rec Q Nb M ε ps lim hn source plan b hb mem live) (f : Fin k.ng → ℕ)
    (hf : ∀ s, 1 ≤ f s) : k.ng ≤ ∑ s, k.rows s*f s := by
  calc k.ng = ∑ s : Fin k.ng, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun s _ => by
      have := nsd_rows_pos h s; have := hf s; nlinarith

/-- The work facts used by both branches. -/
theorem nsd_work_facts (h : k.Rec Q Nb M ε ps lim hn source plan b hb mem live) :
    h2QReqs x hp+1 ≤ (h2QReqs x hp+1)*(Nat.log 2 (h2QReqs x hp)+1)*(k.o.F+1)*(h2QSites x hp+1)*(k.o.nmax+2) ∧
    (h2QReqs x hp+1)*(Nat.log 2 (h2QReqs x hp)+1)*(3+1) ≤
      2*((h2QReqs x hp+1)*(Nat.log 2 (h2QReqs x hp)+1)*(k.o.F+1)*(h2QSites x hp+1)*(k.o.nmax+2)) := by
  set a := (h2QReqs x hp+1)*(Nat.log 2 (h2QReqs x hp)+1) with ha
  have h1 : 1 ≤ a := Nat.mul_pos (by omega) (by omega)
  have h2 : 1 ≤ a ∧ a ≥ h2QReqs x hp+1 := ⟨h1, by
    rw [ha]; exact Nat.le_mul_of_pos_right _ (by omega)⟩
  have h3 : 2 ≤ (k.o.F+1)*(h2QSites x hp+1)*(k.o.nmax+2) := by
    have : 1 ≤ (k.o.F+1)*(h2QSites x hp+1) := Nat.mul_pos (by omega) (by omega)
    nlinarith
  have e : a*(k.o.F+1)*(h2QSites x hp+1)*(k.o.nmax+2) = a*((k.o.F+1)*(h2QSites x hp+1)*(k.o.nmax+2)) := by
    ring
  rw [e]
  refine ⟨?_, ?_⟩
  · nlinarith [h2.2]
  · nlinarith

theorem nsd_bpos_le (c0 c1 c5 : ℕ) (E : NsdEnv C Q Nb M ε ps lim d hn source plan b hb k mem live)
    {rd ra ctx lo : ℕ} (hr : NsdRd k mem live lim.space rd ra ctx dsc rt wt lo)
    (hcols : 0 < k.o.D.cols) :
    nsdBpos k mem rt wt c0 c1 c5 ≤ (2*c0+c1+c5+1000)*(h2Q3NSelWork k mem+1) := by
  obtain ⟨hw1, hw2⟩ := nsd_work_facts E.hrec
  have hrw := nsd_rows_work k E.hrec (nsdReps (x := x) (hp := hp) rt wt mem (h2QReqs x hp))
    (nsd_reps_uniq hr _) mem
  have hng := nsd_ng_le_rows E.hrec (fun s => h2Q3NCtxW k.o+k.keysOf mem s*h2Q3NScanW k.o+1)
    (fun s => by omega)
  unfold nsdBpos h2Q3NSelWork
  rw [if_pos hcols]
  set W0 := (h2QReqs x hp+1)*(Nat.log 2 (h2QReqs x hp)+1)*(k.o.F+1)*(h2QSites x hp+1)*(k.o.nmax+2)
  set S := ∑ s, k.rows s*(h2Q3NCtxW k.o+k.keysOf mem s*h2Q3NScanW k.o+1)
  set Tt := k.o.T*(h2QSites x hp+k.o.F+1)
  set W := W0+S+Tt+1 with hW
  have a1 : c1*(Tt+1) ≤ c1*W := Nat.mul_le_mul_left _ (by omega)
  have a2 : c0*((h2QReqs x hp+1)*(Nat.log 2 (h2QReqs x hp)+1)*(3+1)) ≤ c0*(2*W) :=
    Nat.mul_le_mul_left _ (by omega)
  have a3 : c5*∑ z ∈ nsdReps (x := x) (hp := hp) rt wt mem (h2QReqs x hp), h2Q3NRowWork k mem z ≤ c5*W :=
    Nat.mul_le_mul_left _ (by omega)
  have e : (2*c0+c1+c5+1000)*(W+1) = 2*(c0*W)+c1*W+c5*W+1000*W+(2*c0+c1+c5+1000) := by ring
  have e2 : c0*(2*W) = 2*(c0*W) := by ring
  rw [e]
  omega

theorem nsd_bneg_le (c0 c1 c5 : ℕ) (E : NsdEnv C Q Nb M ε ps lim d hn source plan b hb k mem live)
    (hcols : ¬ 0 < k.o.D.cols) :
    360+26*k.ng+33*h2QReqs x hp ≤ (2*c0+c1+c5+1000)*(h2Q3NSelWork k mem+1) := by
  obtain ⟨hw1, hw2⟩ := nsd_work_facts E.hrec
  unfold h2Q3NSelWork
  rw [if_neg hcols]
  set W0 := (h2QReqs x hp+1)*(Nat.log 2 (h2QReqs x hp)+1)*(k.o.F+1)*(h2QSites x hp+1)*(k.o.nmax+2)
  have e : (2*c0+c1+c5+1000)*(W0+k.ng+k.o.T*(h2QSites x hp+k.o.F+1)+1+1) ≥
      1000*(W0+k.ng+k.o.T*(h2QSites x hp+k.o.F+1)+1+1) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersSelK6G28` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 select K6 `driver` (prefix `nsd_`), part G28: the driver spec
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix H2q3s5

noncomputable section

theorem nsd_spec (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)
    (c0 c1 c5 : ℕ) (A : H2Q3NSAddr) (P : Program)
    (hP : P[A.driver]? = some (nsdBody A)) (hinit : P[A.driver+1]? = some h2q3m3Init)
    (htri : P[A.driver+2]? = some nsdTri) (hks : P[A.driver+3]? = some nsdKs)
    (hrp : P[A.driver+4]? = some nsdRp) (hao : P[A.driver+5]? = some nsdAo)
    (hsort : H2Q3NSortSpec c0 A.sort P) (hSg : H2Q3NSglobSpec C Q Nb M ε ps c1 A P)
    (hrow : H2Q3NRowSpec C Q Nb M ε ps c5 A P) :
    H2Q3NSDriverSpec C Q Nb M ε ps (2*c0+c1+c5+1000) A P := by
  intro lim d x _ hp hn source plan b hb mem live k hRec hS hd hroom hw1 hw2 hw4
  refine ⟨nsdBody A, hP, ?_⟩
  obtain ⟨hF0, hT0, -⟩ := nsr_obj_facts k.o hRec.1
  have E : NsdEnv C Q Nb M ε ps lim d hn source plan b hb k mem live :=
    ⟨hRec, hS, hd, hroom, hw1, hw2, hw4⟩
  obtain ⟨hB, hBsp, hB10⟩ := nsd_words E
  have hfr : k.fr₁ ≤ lim.space := by
    have := E.sp; omega
  obtain ⟨rd, ra, ctx, dsc, rt, wt, lo, hr⟩ := nsd_rd k hRec hfr
  set t0 : SlSt := m3init [b, k.r₁, k.fr₁] mem live with ht0
  have h1 : t0.ρ 1 = k.r₁ := by simp [ht0, m3init]
  have h2 : t0.ρ 2 = k.fr₁ := by simp [ht0, m3init]
  have hσ : t0.σ = ⟨frame [(b : ℤ), (k.r₁ : ℤ), (k.fr₁ : ℤ)], mem⟩ := by
    rw [ht0, m3init_σ]; simp
  have hI : IEnds lim P d (nsdBody A) ⟨frame [(b : ℤ), (k.r₁ : ℤ), (k.fr₁ : ℤ)], mem⟩ live
      ((2*c0+c1+c5+1000)*(h2Q3NSelWork k mem+1))
      (NsdPost C Q Nb M ε ps lim hn source plan b hb k mem) := by
    rw [← hσ]
    unfold nsdBody
    by_cases hc : 0 < k.o.D.cols
    · exact IEnds.mono (nsd_pos hB hBsp hB10 hsort hSg hrow htri hks hrp E hr hc t0 h1 h2 rfl rfl)
        (nsd_bpos_le c0 c1 c5 E hr hc) (fun _ _ h => h)
    · exact IEnds.mono (nsd_neg hB hBsp hB10 hinit hao E hr (by omega) t0 h1 h2 rfl rfl)
        (nsd_bneg_le c0 c1 c5 E hc) (fun _ _ h => h)
  obtain ⟨σ', c, r', hex, hc, hq⟩ := hI
  obtain ⟨rc, l0, hf1, hf2, hm0, hlive, hbase, hkeys⟩ := hq
  exact ⟨σ', c, r', rc, hc, hex, by simpa using l0, hf1, hf2, hm0, hlive, hbase, hkeys⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersSelK6G29` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 select K6 `driver` (prefix `nsd_`), part G29: the part and `h2q3nsel_s6_driver_done`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

def nsdPart (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)
    (c0 c1 c5 : ℕ) : H2Q3NSPart 1 (fun A _ => A.driver)
    (fun A P => H2Q3NSortSpec c0 A.sort P ∧ H2Q3NSglobSpec C Q Nb M ε ps c1 A P ∧
      H2Q3NRowSpec C Q Nb M ε ps c5 A P)
    (H2Q3NSDriverSpec C Q Nb M ε ps (2*c0+c1+c5+1000)) where
  lib A := nsdLib A
  len := 6
  hlen _ := rfl
  ent := ![0]
  spec := by
    intro A P base hown hinst hneed
    have hA : A.driver = base := by simpa using hown 0
    subst hA
    obtain ⟨n1, n2, n3⟩ := hneed
    have g : ∀ i (hi : i < 6), P[A.driver+i]? = (nsdLib A)[i]? := fun i hi => hinst i hi
    exact nsd_spec C Q Nb M ε ps c0 c1 c5 A P (by simpa [nsdLib] using g 0 (by norm_num))
      (by simpa [nsdLib] using g 1 (by norm_num)) (by simpa [nsdLib] using g 2 (by norm_num))
      (by simpa [nsdLib] using g 3 (by norm_num)) (by simpa [nsdLib] using g 4 (by norm_num))
      (by simpa [nsdLib] using g 5 (by norm_num)) n1 n2 n3

/-- (S6, M) -/
theorem h2q3nsel_s6_driver_done : type_of% @h2q3nsel_s6_driver :=
  fun C Q Nb M ε ps c0 c1 c5 => ⟨2*c0+c1+c5+1000, ⟨nsdPart C Q Nb M ε ps c0 c1 c5⟩⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2q3nsel_s6_driver_done

end

/-! ### merged from `FrontierH2_Q3_MargRunQCpDefs` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run`, inline blocks `copys`, `tagblk`, `blocks`: the copy hypotheses

(Status note of the whole `MargRunQ*` series: see the top of `FrontierH2_Q3_MargRunQCopys`.)

The hypotheses of `h2Q3MR_copyD`, split into the part that is the same for every record of a block
(`MRQCpG`: slot-table descriptors `ktp`, output dims `dp`, output array `ya`), the part of one
record (`MRQCpR`: descriptor, key list, slot validity), and the apartness of all read regions from
the value range `[v, vend)` (`MRQCpAp`). Copying writes only into `[v, vend)`, so these hold again
in every memory that is `MRQFrozen` (equal outside `[v, vend)`): `mrq_cpG_tr`, `mrq_cpR_tr`,
`mrq_copyval_tr`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- `μ` agrees with `mem` outside the value range `[v, vend)`. -/
def MRQFrozen (μ mem : ℕ → ℤ) (v vend : ℕ) : Prop := ∀ y, (y < v ∨ vend ≤ y) → μ y = mem y

/-- The span `[x, x+len)` is disjoint from the value range `[v, vend)`. -/
def MRQAp (v vend x len : ℕ) : Prop := x+len ≤ v ∨ vend ≤ x

/-- The slot-table cell of key slot `t`, unit `f`. -/
def mrqSlot {F : ℕ} (mem : ℕ → ℤ) (kt pw : Fin F → ℕ) (desc kp t : ℕ) (f : Fin F) : ℕ :=
  kt f+(mem (desc+2+2*f.val)).toNat*pw f+(mem (kp+t*(2*F)+2*f.val)).toNat

/-- Record-independent hypotheses of `copy'`. -/
def MRQCpG (lim : Limits) {F : ℕ} (mem : ℕ → ℤ) (live : Set ℤ) (kt pw dout : Fin F → ℕ)
    (ktp dp ya : ℕ) : Prop :=
  (∀ f : Fin F, Seg mem (ktp+2*f.val) [(kt f : ℤ),(pw f : ℤ)]) ∧
  Seg mem dp (List.ofFn fun f => (dout f : ℤ)) ∧ ktp+2*F ≤ lim.space ∧ dp+F ≤ lim.space ∧
  oracleLightDenseSpan live ktp (2*F) ∧ oracleLightDenseSpan live dp F ∧
  oracleLightDenseSpan live ya (∏ f, dout f) ∧ ya+∏ f, dout f ≤ lim.space ∧
  (∀ i < ∏ f, dout f, |mem (ya+i)| ≤ lim.word)

/-- Per-record hypotheses of `copy'` (descriptor, key list, slot validity). -/
def MRQCpR (lim : Limits) {F : ℕ} (mem : ℕ → ℤ) (live : Set ℤ) (kt pw dout : Fin F → ℕ)
    (desc kp keys : ℕ) : Prop :=
  oracleLightDenseSpan live desc (2+2*F) ∧ desc+(2+2*F) ≤ lim.space ∧
  (∀ f : Fin F, 0 ≤ mem (desc+2+2*f.val)) ∧
  oracleLightDenseSpan live kp (keys*(2*F)) ∧ kp+keys*(2*F) ≤ lim.space ∧
  ∀ t < keys, ∀ f : Fin F, 0 ≤ mem (kp+t*(2*F)+2*f.val) →
    ((mrqSlot mem kt pw desc kp t f : ℕ) : ℤ) ∈ live ∧ mrqSlot mem kt pw desc kp t f < lim.space ∧
    (0 ≤ mem (mrqSlot mem kt pw desc kp t f) →
      (mem (mrqSlot mem kt pw desc kp t f)).toNat < dout f)

/-- Apartness of the global read regions from `[v, vend)`. -/
def MRQCpApG (v vend : ℕ) {F : ℕ} (dout : Fin F → ℕ) (ktp dp ya : ℕ) : Prop :=
  MRQAp v vend ktp (2*F) ∧ MRQAp v vend dp F ∧ MRQAp v vend ya (∏ f, dout f)

/-- Apartness of the read regions of one record from `[v, vend)`. -/
def MRQCpApR (v vend : ℕ) {F : ℕ} (mem : ℕ → ℤ) (kt pw : Fin F → ℕ) (desc kp keys : ℕ) : Prop :=
  MRQAp v vend desc (2+2*F) ∧ MRQAp v vend kp (keys*(2*F)) ∧
  ∀ t < keys, ∀ f : Fin F, 0 ≤ mem (kp+t*(2*F)+2*f.val) →
    mrqSlot mem kt pw desc kp t f < v ∨ vend ≤ mrqSlot mem kt pw desc kp t f

theorem MRQAp.fr {v vend x len : ℕ} (h : MRQAp v vend x len) {μ mem : ℕ → ℤ}
    (hf : MRQFrozen μ mem v vend) {i : ℕ} (hi : i < len) : μ (x+i) = mem (x+i) :=
  hf _ (by unfold MRQAp at h; omega)

theorem mrq_oracleSpan_mono {live r : Set ℤ} (h : live ⊆ r) {a l : ℤ}
    (hs : oracleLightDenseSpan live a l) : oracleLightDenseSpan r a l :=
  fun i h0 h1 => h (hs i h0 h1)

theorem mrq_cpG_tr {lim : Limits} {F : ℕ} {mem μ : ℕ → ℤ} {live r : Set ℤ} {kt pw dout : Fin F → ℕ}
    {ktp dp ya v vend : ℕ} (H : MRQCpG lim mem live kt pw dout ktp dp ya)
    (A : MRQCpApG v vend dout ktp dp ya) (hf : MRQFrozen μ mem v vend) (hr : live ⊆ r) :
    MRQCpG lim μ r kt pw dout ktp dp ya := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := H
  obtain ⟨a1, a2, a3⟩ := A
  refine ⟨fun f i hi => ?_, fun i hi => ?_, h3, h4, mrq_oracleSpan_mono hr h5,
    mrq_oracleSpan_mono hr h6, mrq_oracleSpan_mono hr h7, h8, fun i hi => ?_⟩
  · have : i < 2 := by simpa using hi
    rw [← h1 f i hi]
    have := a1.fr hf (i := 2*f.val+i) (by omega)
    rwa [← add_assoc] at this
  · rw [← h2 i hi]
    exact a2.fr hf (by simpa using hi)
  · rw [a3.fr hf hi]; exact h9 i hi

theorem mrq_desc_tr {F v vend desc : ℕ} {mem μ : ℕ → ℤ} (a : MRQAp v vend desc (2+2*F))
    (hf : MRQFrozen μ mem v vend) (f : Fin F) : μ (desc+2+2*f.val) = mem (desc+2+2*f.val) := by
  have := a.fr hf (i := 2+2*f.val) (by omega)
  rwa [← add_assoc] at this

theorem mrq_kp_tr {F v vend kp keys : ℕ} {mem μ : ℕ → ℤ} (a : MRQAp v vend kp (keys*(2*F)))
    (hf : MRQFrozen μ mem v vend) {t : ℕ} (ht : t < keys) (f : Fin F) :
    μ (kp+t*(2*F)+2*f.val) = mem (kp+t*(2*F)+2*f.val) := by
  have h1 : (t+1)*(2*F) ≤ keys*(2*F) := Nat.mul_le_mul_right _ ht
  have := a.fr hf (i := t*(2*F)+2*f.val) (by nlinarith [f.isLt])
  rwa [← add_assoc] at this

theorem mrq_slot_tr {F v vend desc kp keys : ℕ} {mem μ : ℕ → ℤ} {kt pw : Fin F → ℕ}
    (a : MRQAp v vend desc (2+2*F)) (b : MRQAp v vend kp (keys*(2*F)))
    (hf : MRQFrozen μ mem v vend) {t : ℕ} (ht : t < keys) (f : Fin F) :
    mrqSlot μ kt pw desc kp t f = mrqSlot mem kt pw desc kp t f := by
  unfold mrqSlot; rw [mrq_desc_tr a hf, mrq_kp_tr b hf ht]

theorem mrq_cpR_tr {lim : Limits} {F : ℕ} {mem μ : ℕ → ℤ} {live r : Set ℤ} {kt pw dout : Fin F → ℕ}
    {desc kp keys v vend : ℕ} (H : MRQCpR lim mem live kt pw dout desc kp keys)
    (A : MRQCpApR v vend mem kt pw desc kp keys) (hf : MRQFrozen μ mem v vend) (hr : live ⊆ r) :
    MRQCpR lim μ r kt pw dout desc kp keys := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H
  obtain ⟨a1, a2, a3⟩ := A
  refine ⟨mrq_oracleSpan_mono hr h1, h2, fun f => by rw [mrq_desc_tr a1 hf]; exact h3 f,
    mrq_oracleSpan_mono hr h4, h5, fun t ht f hc => ?_⟩
  rw [mrq_kp_tr a2 hf ht] at hc
  rw [mrq_slot_tr a1 a2 hf ht]
  obtain ⟨c1, c2, c3⟩ := h6 t ht f hc
  refine ⟨hr c1, c2, fun hn => ?_⟩
  have hs : μ (mrqSlot mem kt pw desc kp t f) = mem (mrqSlot mem kt pw desc kp t f) :=
    hf _ (a3 t ht f hc)
  rw [hs] at hn ⊢
  exact c3 hn

theorem mrq_copyval_tr {lim : Limits} {F : ℕ} {mem μ : ℕ → ℤ} {live : Set ℤ} {kt pw dout : Fin F → ℕ}
    {desc kp keys ya v vend : ℕ} (H : MRQCpR lim mem live kt pw dout desc kp keys)
    (A : MRQCpApR v vend mem kt pw desc kp keys) (G : MRQAp v vend ya (∏ f, dout f))
    (hf : MRQFrozen μ mem v vend) {t : ℕ} (ht : t < keys) :
    h2Q3MCopyVal μ desc kp kt pw dout ya t = h2Q3MCopyVal mem desc kp kt pw dout ya t := by
  obtain ⟨-, -, -, -, -, h6⟩ := H
  obtain ⟨a1, a2, a3⟩ := A
  have e1 : ∀ f : Fin F, μ (kp+t*(2*F)+2*f.val) = mem (kp+t*(2*F)+2*f.val) :=
    fun f => mrq_kp_tr a2 hf ht f
  have e2 : ∀ f : Fin F, μ (desc+2+2*f.val) = mem (desc+2+2*f.val) := fun f => mrq_desc_tr a1 hf f
  unfold h2Q3MCopyVal
  simp only [e1]
  by_cases hc : ∀ f : Fin F, 0 ≤ mem (kp+t*(2*F)+2*f.val)
  · have e3 : ∀ f : Fin F, μ (kt f+(mem (desc+2+2*f.val)).toNat*pw f+
        (mem (kp+t*(2*F)+2*f.val)).toNat) = mem (kt f+(mem (desc+2+2*f.val)).toNat*pw f+
        (mem (kp+t*(2*F)+2*f.val)).toNat) := fun f => hf _ (a3 t ht f (hc f))
    simp only [e2, e3, if_pos hc]
    by_cases hd : ∀ f : Fin F, 0 ≤ mem (kt f+(mem (desc+2+2*f.val)).toNat*pw f+
        (mem (kp+t*(2*F)+2*f.val)).toNat)
    · simp only [if_pos hd]
      have hbox : (fun f : Fin F => (mem (kt f+(mem (desc+2+2*f.val)).toNat*pw f+
          (mem (kp+t*(2*F)+2*f.val)).toNat)).toNat) ∈ h2Q3MBox dout := by
        simp only [Fintype.mem_piFinset, Finset.mem_range]
        intro f
        exact (h6 t ht f (hc f)).2.2 (hd f)
      have hlt := m7_rad_lt dout _ hbox
      exact hf _ (by have := G; unfold MRQAp at this; omega)
    · simp only [if_neg hd]
  · simp only [if_neg hc]

theorem mrq_apR_tr {F : ℕ} {mem μ : ℕ → ℤ} {kt pw : Fin F → ℕ} {desc kp keys v vend : ℕ}
    (A : MRQCpApR v vend mem kt pw desc kp keys) (hf : MRQFrozen μ mem v vend) :
    MRQCpApR v vend μ kt pw desc kp keys := by
  obtain ⟨a1, a2, a3⟩ := A
  refine ⟨a1, a2, fun t ht f hc => ?_⟩
  rw [mrq_kp_tr a2 hf ht] at hc
  rw [mrq_slot_tr a1 a2 hf ht]
  exact a3 t ht f hc

theorem mrq_cpR_agree {lim : Limits} {F : ℕ} {mem μ : ℕ → ℤ} {live r : Set ℤ} {kt pw dout : Fin F → ℕ}
    {desc kp keys : ℕ} (H : MRQCpR lim mem live kt pw dout desc kp keys)
    (hd : ∀ f : Fin F, μ (desc+2+2*f.val) = mem (desc+2+2*f.val))
    (hk : ∀ t < keys, ∀ f : Fin F, μ (kp+t*(2*F)+2*f.val) = mem (kp+t*(2*F)+2*f.val))
    (hs : ∀ t < keys, ∀ f : Fin F, 0 ≤ mem (kp+t*(2*F)+2*f.val) →
      μ (mrqSlot mem kt pw desc kp t f) = mem (mrqSlot mem kt pw desc kp t f)) (hr : live ⊆ r) :
    MRQCpR lim μ r kt pw dout desc kp keys := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H
  refine ⟨mrq_oracleSpan_mono hr h1, h2, fun f => by rw [hd f]; exact h3 f,
    mrq_oracleSpan_mono hr h4, h5, fun t ht f hc => ?_⟩
  rw [hk t ht] at hc
  have e : mrqSlot μ kt pw desc kp t f = mrqSlot mem kt pw desc kp t f := by
    unfold mrqSlot; rw [hd f, hk t ht]
  rw [e]
  obtain ⟨c1, c2, c3⟩ := h6 t ht f hc
  refine ⟨hr c1, c2, fun hn => ?_⟩
  rw [hs t ht f hc] at hn ⊢
  exact c3 hn

theorem mrq_apR_agree {F : ℕ} {mem μ : ℕ → ℤ} {kt pw : Fin F → ℕ} {desc kp keys v vend : ℕ}
    (A : MRQCpApR v vend mem kt pw desc kp keys)
    (hd : ∀ f : Fin F, μ (desc+2+2*f.val) = mem (desc+2+2*f.val))
    (hk : ∀ t < keys, ∀ f : Fin F, μ (kp+t*(2*F)+2*f.val) = mem (kp+t*(2*F)+2*f.val)) :
    MRQCpApR v vend μ kt pw desc kp keys := by
  obtain ⟨a1, a2, a3⟩ := A
  refine ⟨a1, a2, fun t ht f hc => ?_⟩
  rw [hk t ht] at hc
  have e : mrqSlot μ kt pw desc kp t f = mrqSlot mem kt pw desc kp t f := by
    unfold mrqSlot; rw [hd f, hk t ht]
  rw [e]
  exact a3 t ht f hc

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunQCpRound` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run`, block `copys`: one round of the record loop

One iteration of `h2q3mrCopys` for the record `s+j` (see `mrq_copys_round`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The body of the `COPYS` loop. -/
def mrqCpBody (A : H2Q3MAddr) : Stmt :=
  .set 67 (v 17 +' k 5 *' (v 56 +' v 65)) ;;
  .set 68 (M (v 67 +' k 3)) ;; .set 69 (M (v 67 +' k 4)) ;; .set 70 (M (v 67 +' k 2)) ;;
  .call (A.run+1) [v 16, v 68, v 69, v 70, v 29 +' k 6 *' v 16, v 63, v 29 +' v 16, v 66, v 12, v 61] 39 ;;
  .set 66 (v 66 +' v 70 *' v 12)

theorem mrq_copys_unfold (A : H2Q3MAddr) :
    h2q3mrCopys A = (.set 66 (v 57) ;; Stmt.for 65 (v 59 -' v 56) (mrqCpBody A)) := rfl

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- `x := p(args) ; s` for an arbitrary state (a relational callee post). -/
theorem IEnds.mrqCallThen {σ : State} {r : Set ℤ} {T p x : ℕ} {args : List Expr} {vals : List ℤ}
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

theorem mrq_ap_vp {vlo vend x len vp n : ℕ} (h : MRQAp vlo vend x len) (h1 : vlo ≤ vp)
    (h2 : vp+n ≤ vend) : x+len ≤ vp ∨ vp+n ≤ x := by
  unfold MRQAp at h; omega

set_option maxHeartbeats 4000000 in
/-- One record of `h2q3mrCopys`: registers `16 F, 17 grp, 29 sm, 12 cols, 56 s, 61 cc, 63 ya`,
`65 = j`, `66 = vp (s+j)`; the record `[tag, entry, keys, desc, kp]` at `grp+5(s+j)`.
Afterwards only `39, 66..70` change; `66` is advanced by `keys·cols`. -/
theorem mrq_copys_round (A : H2Q3MAddr) (hC : P[A.run+1]? = some h2q3m9Body) (hS : Std lim)
    (hd : d < lim.depth) {σ : State} {r : Set ℤ}
    {F grp sm cols cc ya s j vlo vend vp keys desc kp : ℕ} {kt pw dout : Fin F → ℕ}
    (r16 : σ.loc 16 = F) (r17 : σ.loc 17 = grp) (r29 : σ.loc 29 = sm) (r12 : σ.loc 12 = cols)
    (r56 : σ.loc 56 = s) (r61 : σ.loc 61 = cc) (r63 : σ.loc 63 = ya) (r65 : σ.loc 65 = j)
    (r66 : σ.loc 66 = vp)
    (m2 : σ.mem (grp+5*(s+j)+2) = keys) (m3 : σ.mem (grp+5*(s+j)+3) = desc)
    (m4 : σ.mem (grp+5*(s+j)+4) = kp)
    (L2 : ((grp+5*(s+j)+2 : ℕ) : ℤ) ∈ r) (L3 : ((grp+5*(s+j)+3 : ℕ) : ℤ) ∈ r)
    (L4 : ((grp+5*(s+j)+4 : ℕ) : ℤ) ∈ r) (s4 : grp+5*(s+j)+4 < lim.space)
    (HG : MRQCpG lim σ.mem r kt pw dout (sm+6*F) (sm+F) ya)
    (HR : MRQCpR lim σ.mem r kt pw dout desc kp keys)
    (AG : MRQCpApG vlo vend dout (sm+6*F) (sm+F) ya) (AR : MRQCpApR vlo vend σ.mem kt pw desc kp keys)
    (hcc : cc < cols) (hv : vlo ≤ vp) (hve : vp+keys*cols ≤ vend) (hvs : vend ≤ lim.space)
    (hsm : sm+8*F ≤ lim.space) :
    IEnds lim P d (mrqCpBody A) σ r (400*((keys+1)*(F+1))+80) fun σ' r' =>
      (∀ x, x ≠ 39 → (x < 66 ∨ 70 < x) → σ'.loc x = σ.loc x) ∧ σ'.loc 66 = ((vp+keys*cols : ℕ) : ℤ) ∧
      SameOn (fun y => y < vp ∨ vp+keys*cols ≤ y ∨ ∀ t < keys, y ≠ vp+t*cols+cc) σ.mem σ'.mem ∧
      r ⊆ r' ∧ (∀ t < keys, ((vp+t*cols+cc : ℕ) : ℤ) ∈ r') ∧
      ∀ t < keys, σ'.mem (vp+t*cols+cc) = h2Q3MCopyVal σ.mem desc kp kt pw dout ya t := by
  have hw := hS.space_le
  have hc := hS.const_le
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := HG
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := HR
  obtain ⟨a1, a2, a3⟩ := AG
  obtain ⟨b1, b2, b3⟩ := AR
  have hF8 : F ≤ lim.space := by omega
  unfold mrqCpBody
  refine IEnds.ngkSetV ((grp+5*(s+j) : ℕ) : ℤ) (by simp [Expr.val, Op.eval, r17, r56, r65])
    (by ngk_side [r17, r56, r65]) (by ngk_side [r17, r56, r65]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (desc : ℤ) (by rw [ngk_ldval (A := grp+5*(s+j)) (by simp [Function.update_apply])]; exact m3)
    (by ngk_side [r17, r56, r65]) (by ngk_side [L3]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (kp : ℤ) (by rw [ngk_ldval (A := grp+5*(s+j)) (by simp [Function.update_apply])]; exact m4)
    (by ngk_side [r17, r56, r65]) (by ngk_side [L4]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (keys : ℤ) (by rw [ngk_ldval (A := grp+5*(s+j)) (by simp [Function.update_apply])]; exact m2)
    (by ngk_side [r17, r56, r65]) (by ngk_side [L2]) (by ngk_side []) ?_
  have hk1 : ∀ x, ((Function.update (Function.update (Function.update (Function.update σ.loc 67
      ((grp+5*(s+j) : ℕ) : ℤ)) 68 (desc : ℤ)) 69 (kp : ℤ)) 70 (keys : ℤ)) x) = σ.loc x ∨ x = 67 ∨ x = 68 ∨ x = 69 ∨ x = 70 := by
    intro x; simp only [Function.update_apply]; split_ifs <;> simp_all
  have hcols1 : 1 ≤ cols := by
    have := hcc; omega
  have hvp : vp+keys*cols ≤ lim.space := by omega
  have hCopy := h2Q3MR_copyD (d := d+1) hC F σ.mem r kt pw dout desc kp keys (sm+6*F) ya (sm+F) vp
    cols cc hS g1 g2 (mrq_ap_vp a1 hv hve) (mrq_ap_vp a2 hv hve) g3 g4 hcc hvp g5 g6 q1 q2 q3 q4 q5
    g7 g8 g9 q6 (mrq_ap_vp b2 hv hve) (mrq_ap_vp b1 hv hve) (mrq_ap_vp a3 hv hve)
    (fun t ht f hf => by
      have h := b3 t ht f hf
      unfold mrqSlot at h
      omega)
  refine IEnds.mrqCallThen hCopy ?_ ?_ ?_ hd ?_ ?_
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      ngk_side [r16, r29, r63, r66, r12, r61]
  · simp [Expr.val, Op.eval, Function.update_apply, r16, r29, r63, r66, r12, r61]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      ngk_side [r16, r29, r63, r66, r12, r61]
  · simp [Expr.cost]; omega
  · intro ret μ' r' hR
    obtain ⟨hs, hl, hcl, hvl⟩ := hR
    refine IEnds.ngkSetLV (((vp+keys*cols : ℕ) : ℤ)) (by simp [Expr.val, Op.eval, r12, r66]) (by ngk_side [r12, r66]) (by ngk_side [r12, r66])
      (by simp [Expr.cost]; omega) ?_
    refine ⟨fun x hx39 hx => ?_, by simp, hs, hl, hcl, hvl⟩
    simp only [Function.update_apply]
    split_ifs <;> first | omega | rfl

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunQCopys` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/- STATUS (Q-series): DONE+bq-verified: mrq_copys (QCopys), mrq_col (QCol), mrq_cols (QCols),
   mrq_tagblk (QTag; shapes in header of QTagblk), mrq_blocks (QBlocks; pre/post in its header;
   support files QBlocks{Loop,Ctx,Inv,Step}).
   Spec fix S1 DONE: H2Q3MKronSpec now only needs the 0/1 count bound for i < din f (M8 K.cnt,
   m8_wordbd adapted; h2Q3M_m8_kron_done axioms: propext, Classical.choice, Quot.sound);
   MRQKronSpec is now an abbrev for H2Q3MKronSpec.
   MRQBlk changes for blocks: fields v0 (start of the whole value range, v0 <= vp s), hv0, hslV;
   bank_lt/hgrp/hdk bound by v0; KB uses v0; KBw (vp s) is the post-condition of cols/tagblk. -/
/-!
# H2 / Q3, marg `run`, inline block `copys` (`h2q3mrCopys`)

STATUS of the `MargRunQ*` series (blocks `copys`, `tagblk`, `blocks` of `h2Q3MR_pre`):
* `MargRunQCpDefs`: `MRQCpG/R/ApG/ApR` (the hypotheses of `h2Q3MR_copyD`, split), `MRQFrozen`,
  transfer lemmas to a memory that differs only in the value range `[vlo, vend)`.
* `MargRunQCpRound`: `mrq_copys_round` (one record), `IEnds.mrqCallThen`.
* `MargRunQCopys` (this file): `mrq_copys` (the whole loop). Uses the stub `h2Q3MR_copyD`.

Pre of `mrq_copys` (state `σ`, live set `r ⊇ live`; value pointers `vp s' = vp s + Σ_{s ≤ i < s'}
keys i * cols`): registers `16 F, 17 grp, 29 sm, 12 cols, 56 s, 59 e, 57 = vp s, 61 cc, 63 ya`;
records `[tag, entry, keys, desc, kp]` at `grp + 5 s'` (live, below `vp s`); `sm = dp`-table base:
`dp = sm + F` holds `dout`, `ktp = sm + 6F` holds `[kt f, 5^n_f]`; spans live; slot facts
(`MRQCpR`); read regions disjoint from the value range `[vp s, vp e)` (`MRQCpApG/R`).
Post: only `65..70`, `39` change (`66 = vp e`); memory changes only at the cells
`vp s' + t·cols + cc`, which hold `h2Q3MCopyVal σ.mem …`, and are live.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem mrq_vp_mono {vp keys : ℕ → ℕ} {s e cols : ℕ}
    (hvp : ∀ s', s ≤ s' → s' < e → vp (s'+1) = vp s' + keys s' * cols) :
    ∀ j, s ≤ j → j ≤ e → ∀ i, s ≤ i → i ≤ j → vp i ≤ vp j := by
  intro j
  induction j with
  | zero => intro h1 h2 i h3 h4; obtain rfl : i = 0 := by omega
            exact le_rfl
  | succ j ih =>
    intro h1 h2 i h3 h4
    rcases Nat.eq_or_lt_of_le h4 with rfl | h5
    · exact le_rfl
    · have := ih (by omega) (by omega) i h3 (by omega)
      have := hvp j (by omega) (by omega)
      omega

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
theorem mrq_copys (A : H2Q3MAddr) (hC : P[A.run+1]? = some h2q3m9Body) (hS : Std lim)
    (hd : d < lim.depth) {σ : State} {r live : Set ℤ}
    {F grp sm cols cc ya s e : ℕ} {kt pw dout : Fin F → ℕ} {keys desc kp vp : ℕ → ℕ}
    (r16 : σ.loc 16 = F) (r17 : σ.loc 17 = grp) (r29 : σ.loc 29 = sm) (r12 : σ.loc 12 = cols)
    (r56 : σ.loc 56 = s) (r59 : σ.loc 59 = e) (r57 : σ.loc 57 = vp s) (r61 : σ.loc 61 = cc)
    (r63 : σ.loc 63 = ya) (hse : s ≤ e)
    (hvp : ∀ s', s ≤ s' → s' < e → vp (s'+1) = vp s' + keys s' * cols)
    (hvs : vp e ≤ lim.space) (hgrp : grp+5*e ≤ vp s) (hsm : sm+8*F ≤ lim.space) (hcc : cc < cols)
    (hlive : live ⊆ r)
    (hrec : ∀ s', s ≤ s' → s' < e → σ.mem (grp+5*s'+2) = keys s' ∧ σ.mem (grp+5*s'+3) = desc s' ∧
      σ.mem (grp+5*s'+4) = kp s' ∧ ((grp+5*s'+2 : ℕ) : ℤ) ∈ live ∧ ((grp+5*s'+3 : ℕ) : ℤ) ∈ live ∧
      ((grp+5*s'+4 : ℕ) : ℤ) ∈ live)
    (HG : MRQCpG lim σ.mem live kt pw dout (sm+6*F) (sm+F) ya)
    (AG : MRQCpApG (vp s) (vp e) dout (sm+6*F) (sm+F) ya)
    (HR : ∀ s', s ≤ s' → s' < e → MRQCpR lim σ.mem live kt pw dout (desc s') (kp s') (keys s'))
    (AR : ∀ s', s ≤ s' → s' < e →
      MRQCpApR (vp s) (vp e) σ.mem kt pw (desc s') (kp s') (keys s')) :
    IEnds lim P d (h2q3mrCopys A) σ r
      (∑ j ∈ Finset.range (e-s), (400*((keys (s+j)+1)*(F+1))+100) + 100) fun σ' r' =>
      (∀ x, x ≠ 39 → (x < 65 ∨ 70 < x) → σ'.loc x = σ.loc x) ∧ σ'.loc 66 = (vp e : ℕ) ∧
      SameOn (fun y => y < vp s ∨ vp e ≤ y ∨
        ∀ s', s ≤ s' → s' < e → ∀ t < keys s', y ≠ vp s'+t*cols+cc) σ.mem σ'.mem ∧
      r ⊆ r' ∧ (∀ s', s ≤ s' → s' < e → ∀ t < keys s', ((vp s'+t*cols+cc : ℕ) : ℤ) ∈ r') ∧
      ∀ s', s ≤ s' → s' < e → ∀ t < keys s',
        σ'.mem (vp s'+t*cols+cc) = h2Q3MCopyVal σ.mem (desc s') (kp s') kt pw dout ya t := by
  have hw := hS.space_le
  have hc := hS.const_le
  have mono := mrq_vp_mono (s := s) (e := e) (cols := cols) hvp
  have hsv : vp s ≤ vp e := mono e hse le_rfl s le_rfl hse
  have hse' : e ≤ lim.space := by omega
  rw [mrq_copys_unfold]
  refine IEnds.ngkSetV ((vp s : ℕ) : ℤ) (by simp [Expr.val, r57]) (by ngk_side [r57])
    (by ngk_side [r57]) (by ngk_side []) ?_
  refine IEnds.m8forSum (lim := lim) (P := P) (d := d)
    (fun j σj rj => (∀ x, x ≠ 39 → (x < 65 ∨ 70 < x) → σj.loc x = σ.loc x) ∧
      σj.loc 66 = ((vp (s+j) : ℕ) : ℤ) ∧
      SameOn (fun y => y < vp s ∨ vp e ≤ y ∨ ∀ i < j, ∀ t < keys (s+i), y ≠ vp (s+i)+t*cols+cc)
        σ.mem σj.mem ∧ r ⊆ rj ∧
      ∀ i < j, ∀ t < keys (s+i), ((vp (s+i)+t*cols+cc : ℕ) : ℤ) ∈ rj ∧
        σj.mem (vp (s+i)+t*cols+cc) = h2Q3MCopyVal σ.mem (desc (s+i)) (kp (s+i)) kt pw dout ya t)
    (e-s) (fun j => 400*((keys (s+j)+1)*(F+1))+80) ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨fun x hx39 hx => ?_, by simp, fun y hy => rfl, Set.Subset.rfl, fun i hi => absurd hi (by omega)⟩
    simp only [Function.update_apply]
    split_ifs <;> first | omega | rfl
  · rintro j σj rj hj hl65 ⟨hpres, h66, hsame, hr, hcells⟩
    have hfz : MRQFrozen σj.mem σ.mem (vp s) (vp e) := fun y hy =>
      hsame y (by rcases hy with h | h <;> simp [h])
    have hlr : live ⊆ rj := hlive.trans hr
    have hsj : s+j < e := by omega
    have hmv : vp s ≤ vp (s+j) := mono (s+j) (by omega) (by omega) s le_rfl (by omega)
    have hve : vp (s+j)+keys (s+j)*cols ≤ vp e := by
      rw [← hvp (s+j) (by omega) hsj]; exact mono e (by omega) le_rfl (s+j+1) (by omega) hsj
    obtain ⟨m2, m3, m4, L2, L3, L4⟩ := hrec (s+j) (by omega) hsj
    have hlt : grp+5*(s+j)+4 < vp s := by omega
    have hp := fun x (h1 : x ≠ 39) (h2 : x < 65 ∨ 70 < x) => (hpres x h1 h2)
    have key := mrq_copys_round A hC hS hd (σ := σj) (r := rj) (F := F) (grp := grp) (sm := sm)
      (cols := cols) (cc := cc) (ya := ya) (s := s) (j := j) (vlo := vp s) (vend := vp e)
      (vp := vp (s+j)) (keys := keys (s+j)) (desc := desc (s+j)) (kp := kp (s+j))
      (kt := kt) (pw := pw) (dout := dout)
      (by rw [hp 16 (by norm_num) (by norm_num)]; exact r16)
      (by rw [hp 17 (by norm_num) (by norm_num)]; exact r17)
      (by rw [hp 29 (by norm_num) (by norm_num)]; exact r29)
      (by rw [hp 12 (by norm_num) (by norm_num)]; exact r12)
      (by rw [hp 56 (by norm_num) (by norm_num)]; exact r56)
      (by rw [hp 61 (by norm_num) (by norm_num)]; exact r61)
      (by rw [hp 63 (by norm_num) (by norm_num)]; exact r63) hl65 h66
      (by rw [hfz _ (Or.inl (by omega))]; exact m2)
      (by rw [hfz _ (Or.inl (by omega))]; exact m3)
      (by rw [hfz _ (Or.inl (by omega))]; exact m4)
      (hlr L2) (hlr L3) (hlr L4) (by omega)
      (mrq_cpG_tr HG AG hfz hlr) (mrq_cpR_tr (HR _ (by omega) hsj) (AR _ (by omega) hsj) hfz hlr)
      AG (mrq_apR_tr (AR _ (by omega) hsj) hfz) hcc hmv hve hvs hsm
    refine key.mono le_rfl ?_
    rintro σ' r' ⟨hq, hq66, hqs, hqr, hqc, hqv⟩
    refine ⟨by rw [hq 65 (by norm_num) (by norm_num)]; exact hl65, fun x hx39 hx => ?_,
      by dsimp only; rw [Function.update_of_ne (by norm_num), hq66, show s+(j+1) = s+j+1 from rfl, hvp (s+j) (by omega) hsj],
      fun y hy => ?_, hr.trans hqr, fun i hi t ht => ?_⟩
    · have hx65 : x ≠ 65 := by omega
      dsimp only
      rw [Function.update_of_ne hx65, hq x hx39 (by omega), hpres x hx39 hx]
    · dsimp only
      have h1 : σ'.mem y = σj.mem y := by
        refine hqs y ?_
        rcases hy with h | h | h
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr (h j (by omega)))
      rw [h1]
      refine hsame y ?_
      rcases hy with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (fun i hi => h i (by omega)))
    · dsimp only
      by_cases hij : i = j
      · subst hij
        refine ⟨hqc t ht, ?_⟩
        rw [hqv t ht]
        exact mrq_copyval_tr (HR _ (by omega) hsj) (AR _ (by omega) hsj) AG.2.2 hfz ht
      · have hi' : i < j := by omega
        obtain ⟨hin, hval⟩ := hcells i hi' t ht
        refine ⟨hqr hin, ?_⟩
        have hk := hvp (s+i) (by omega) (by omega)
        have h1 : (t+1)*cols ≤ keys (s+i)*cols := Nat.mul_le_mul_right _ ht
        have h2 := mono (s+j) (by omega) (by omega) (s+i+1) (by omega) (by omega)
        rw [hqs _ (Or.inl (by nlinarith)), hval]
  · rintro σ' r' h65 ⟨hpres, h66, hsame, hr, hcells⟩
    have hn : s+(e-s) = e := by omega
    rw [hn] at h66
    refine ⟨hpres, h66, fun y hy => hsame y ?_, hr, fun s' h1 h2 t ht => ?_, fun s' h1 h2 t ht => ?_⟩
    · rcases hy with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (fun i hi t ht => h (s+i) (by omega) (by omega) t ht))
    · obtain ⟨i, rfl⟩ : ∃ i, s' = s+i := ⟨s'-s, by omega⟩
      exact (hcells i (by omega) t ht).1
    · obtain ⟨i, rfl⟩ : ∃ i, s' = s+i := ⟨s'-s, by omega⟩
      exact (hcells i (by omega) t ht).2
  · rintro j σj rj hj hl65 ⟨hpres, h66, hsame, hr, hcells⟩
    have h59 : σj.loc 59 = e := by rw [hpres 59 (by norm_num) (by norm_num)]; exact r59
    have h56 : σj.loc 56 = s := by rw [hpres 56 (by norm_num) (by norm_num)]; exact r56
    refine ⟨by ngk_side [h59, h56], by simp [Expr.val, Op.eval, h59, h56]; omega,
      by ngk_side [h59, h56]⟩
  · have := hse'
    omega
  · have : ∑ j ∈ Finset.range (e-s), ((v 59 -' v 56).cost + (400*((keys (s+j)+1)*(F+1))+80) + 7) ≤
        ∑ j ∈ Finset.range (e-s), (400*((keys (s+j)+1)*(F+1))+100) :=
      Finset.sum_le_sum (fun j _ => by simp [Expr.cost]; omega)
    have c1 : (v 59 -' v 56).cost = 3 := rfl
    have c2 : (v 57).cost = 1 := rfl
    rw [c1] at this ⊢
    rw [c2]
    omega

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunQTagDefs` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run`, block `tagblk`: definitions and arithmetic lemmas

`MRQTabs`: the unit tables at the stage after SETUP (memory `mem`, live set `live`): the dimension
vectors `dz = din` at `sm+2F`, `dq = dout` at `sm+F`, the descriptors `tp = [um,cat,dout]` at
`sm+3F`, the slot tables `ktp = [kt,5^n]` at `sm+6F`, the map tables `um`, the buffers `a₁, a₂`.
`mrqXk`: the aggregated array of one column (`agg`'s post). `mrqCVal`: the value of key slot `t`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The unit tables and buffers after SETUP. -/
structure MRQTabs (lim : Limits) {F : ℕ} (mem : ℕ → ℤ) (live : Set ℤ) (sm a1 a2 V : ℕ)
    (din dout um cat kt pw : Fin F → ℕ) : Prop where
  din_pos : ∀ f, 1 ≤ din f
  dz_seg : Seg mem (sm+2*F) (List.ofFn fun f => (din f : ℤ))
  dz_span : oracleLightDenseSpan live (sm+2*F) F
  dq_seg : Seg mem (sm+F) (List.ofFn fun f => (dout f : ℤ))
  dq_span : oracleLightDenseSpan live (sm+F) F
  tp_seg : ∀ f : Fin F, Seg mem (sm+3*F+3*f.val) [(um f : ℤ),(cat f : ℤ),(dout f : ℤ)]
  tp_in : H2Q3SIn live 0 a1 (sm+3*F) (3*F)
  kt_seg : ∀ f : Fin F, Seg mem (sm+6*F+2*f.val) [(kt f : ℤ),(pw f : ℤ)]
  kt_span : oracleLightDenseSpan live (sm+6*F) (2*F)
  um_in : ∀ f, H2Q3SIn live 0 a1 (um f) (din f*cat f)
  um_lt : ∀ f, ∀ i < din f, ∀ p < cat f, mem (um f+i*cat f+p) < dout f
  cnt_le : ∀ f j, ∀ i < din f, h2Q3MCnt mem (um f) (cat f) j i ≤ 1
  um_ge : ∀ f, sm+8*F ≤ um f
  V_ge : max (∏ f, din f) (∏ f, dout f) ≤ V
  buf_in : H2Q3SIn live 0 (a1+V) a1 V
  sm_le : sm+8*F ≤ a1
  a_le : a1+V ≤ a2
  a2_le : a2+V ≤ lim.space

/-- The aggregated array of a column at index `k` (the post of `agg`). -/
def mrqXk (mem : ℕ → ℤ) (bi count cb st : ℕ) (k : ℕ) : ℤ :=
  ∑ r ∈ Finset.range count, if mem (bi+r) = (k : ℤ) then mem (cb+st*r) else 0

/-- The value `copy` writes for key slot `t`, as the Kronecker sum of the aggregated array. -/
def mrqCVal {F : ℕ} (mem : ℕ → ℤ) (din : Fin F → ℕ) (um cat kt pw : Fin F → ℕ)
    (x : (Fin F → ℕ) → ℤ) (desc kp t : ℕ) : ℤ :=
  if ∀ f : Fin F, 0 ≤ mem (kp+t*(2*F)+2*f.val) then
    if ∀ f : Fin F, 0 ≤ mem (mrqSlot mem kt pw desc kp t f) then
      h2Q3MKr din (fun f => h2Q3MCnt mem (um f) (cat f)) Finset.univ x
        (fun f => (mem (mrqSlot mem kt pw desc kp t f)).toNat)
    else 0
  else 0

/-- `h2Q3MRad` is injective on the box. -/
theorem mrq_rad_inj {F : ℕ} (dims : Fin F → ℕ) :
    Set.InjOn (h2Q3MRad dims) (h2Q3MBox dims : Set (Fin F → ℕ)) := by
  refine Finset.injOn_of_surjOn_of_card_le (t := Finset.range (∏ g, dims g)) (h2Q3MRad dims) (fun k hk => ?_) (fun o ho => ?_) ?_
  · have := m7_rad_lt dims k hk
    simp only [Finset.coe_range, Set.mem_Iio]; exact this
  · simp only [Finset.coe_range, Set.mem_Iio] at ho
    obtain ⟨k, hk, e⟩ := m7_rad_surj dims o ho
    exact ⟨k, hk, e⟩
  · simp [Fintype.card_piFinset]

/-- `kron`'s word bound on the aggregated array. -/
theorem mrq_box_sum {F : ℕ} (din : Fin F → ℕ) (mem : ℕ → ℤ) (bi count cb st : ℕ) :
    ∑ i ∈ h2Q3MBox din, |mrqXk mem bi count cb st (h2Q3MRad din i)| ≤
      ∑ r ∈ Finset.range count, |mem (cb+st*r)| := by
  calc ∑ i ∈ h2Q3MBox din, |mrqXk mem bi count cb st (h2Q3MRad din i)|
      ≤ ∑ i ∈ h2Q3MBox din, ∑ r ∈ Finset.range count,
          if mem (bi+r) = (h2Q3MRad din i : ℤ) then |mem (cb+st*r)| else 0 := by
        refine Finset.sum_le_sum fun i _ => ?_
        unfold mrqXk
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
        split_ifs <;> simp
    _ = ∑ r ∈ Finset.range count, ∑ i ∈ h2Q3MBox din,
          if mem (bi+r) = (h2Q3MRad din i : ℤ) then |mem (cb+st*r)| else 0 := Finset.sum_comm
    _ ≤ ∑ r ∈ Finset.range count, |mem (cb+st*r)| := by
        refine Finset.sum_le_sum fun r _ => ?_
        rw [← Finset.sum_filter]
        simp only [Finset.sum_const, nsmul_eq_mul]
        have : ((Finset.filter (fun i => mem (bi+r) = (h2Q3MRad din i : ℤ)) (h2Q3MBox din)).card : ℤ) ≤ 1 := by
          have h1 : (Finset.filter (fun i => mem (bi+r) = (h2Q3MRad din i : ℤ)) (h2Q3MBox din)).card ≤ 1 := by
            rw [Finset.card_le_one]
            intro a ha b hb
            simp only [Finset.mem_filter] at ha hb
            exact mrq_rad_inj din ha.1 hb.1 (by exact_mod_cast ha.2.symm.trans hb.2)
          exact_mod_cast h1
        nlinarith [abs_nonneg (mem (cb+st*r))]

/-- `|Kr| ≤ Σ |x|` for `0/1` matrices. -/
theorem mrq_kr_abs {F : ℕ} (din : Fin F → ℕ) (A : Fin F → ℕ → ℕ → ℕ) (hA : ∀ f j, ∀ i < din f, A f j i ≤ 1)
    (x : (Fin F → ℕ) → ℤ) (k : Fin F → ℕ) :
    |h2Q3MKr din A Finset.univ x k| ≤ ∑ i ∈ h2Q3MBox din, |x i| := by
  unfold h2Q3MKr
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hi' : ∀ f, i f < din f := fun f => by
    simpa [Fintype.mem_piFinset] using Fintype.mem_piFinset.1 hi f
  split_ifs
  · rw [abs_mul]
    have : |∏ f, ((A f (k f) (i f) : ℕ) : ℤ)| ≤ 1 := by
      rw [← Nat.cast_prod, abs_of_nonneg (Nat.cast_nonneg _)]
      have : ∏ f, A f (k f) (i f) ≤ 1 := Finset.prod_le_one' fun f _ => hA f _ _ (hi' f)
      exact_mod_cast this
    nlinarith [abs_nonneg (x i)]
  · simp

/-- The static data of one tag block `[s, e)` (all facts about the memory `M0` after SETUP). -/
structure MRQBlk (lim : Limits) (M0 : ℕ → ℤ) (live : Set ℤ) where
  F : ℕ
  count : ℕ
  cols : ℕ
  bi : ℕ
  sm : ℕ
  a1 : ℕ
  a2 : ℕ
  V : ℕ
  IN : ℕ
  base : ℕ
  grp : ℕ
  s : ℕ
  e : ℕ
  /-- start of the whole value range (cells `[v0, vp e)` may differ from `M0`) -/
  v0 : ℕ
  din : Fin F → ℕ
  dout : Fin F → ℕ
  um : Fin F → ℕ
  cat : Fin F → ℕ
  kt : Fin F → ℕ
  pw : Fin F → ℕ
  keys : ℕ → ℕ
  desc : ℕ → ℕ
  kp : ℕ → ℕ
  vp : ℕ → ℕ
  tabs : MRQTabs lim M0 live sm a1 a2 V din dout um cat kt pw
  hIN : IN = ∏ f, din f
  base_le : base+cols ≤ lim.space
  cc_le : cols*count ≤ lim.space
  bi_in : H2Q3SIn live 0 a1 bi count
  bi_val : ∀ r < count, M0 (bi+r) = -1 ∨ (0 ≤ M0 (bi+r) ∧ M0 (bi+r) < IN)
  bi_K : vp e ≤ bi ∧ bi+count ≤ sm
  bank_lt : ∀ r < count, ∀ cc < cols, base+cc+cols*r < v0
  bank_live : ∀ r < count, ∀ cc < cols, ((base+cc+cols*r : ℕ) : ℤ) ∈ live
  bank_w : ∀ cc < cols, ∑ r ∈ Finset.range count, |M0 (base+cc+cols*r)| ≤ lim.word
  hse : s ≤ e
  hv0 : v0 ≤ vp s
  hvp : ∀ s', s ≤ s' → s' < e → vp (s'+1) = vp s' + keys s' * cols
  hvend : vp e ≤ sm
  hgrp : grp+5*e ≤ v0
  hrec : ∀ s', s ≤ s' → s' < e → M0 (grp+5*s'+2) = keys s' ∧ M0 (grp+5*s'+3) = desc s' ∧
    M0 (grp+5*s'+4) = kp s' ∧ ((grp+5*s'+2 : ℕ) : ℤ) ∈ live ∧ ((grp+5*s'+3 : ℕ) : ℤ) ∈ live ∧
    ((grp+5*s'+4 : ℕ) : ℤ) ∈ live
  hdk : ∀ s', s ≤ s' → s' < e → desc s'+(2+2*F) ≤ v0 ∧ kp s'+keys s'*(2*F) ≤ v0
  HR : ∀ s', s ≤ s' → s' < e → MRQCpR lim M0 live kt pw dout (desc s') (kp s') (keys s')
  AR : ∀ s', s ≤ s' → s' < e → MRQCpApR (vp s) (vp e) M0 kt pw (desc s') (kp s') (keys s')
  hslV : ∀ s', s ≤ s' → s' < e → ∀ t < keys s', ∀ f : Fin F, 0 ≤ M0 (kp s'+t*(2*F)+2*f.val) →
    mrqSlot M0 kt pw (desc s') (kp s') t f < v0 ∨ vp e ≤ mrqSlot M0 kt pw (desc s') (kp s') t f
  hslK : ∀ s', s ≤ s' → s' < e → ∀ t < keys s', ∀ f : Fin F, 0 ≤ M0 (kp s'+t*(2*F)+2*f.val) →
    (mrqSlot M0 kt pw (desc s') (kp s') t f < sm ∨ sm+F ≤ mrqSlot M0 kt pw (desc s') (kp s') t f) ∧
    (mrqSlot M0 kt pw (desc s') (kp s') t f < a1 ∨ a2+V ≤ mrqSlot M0 kt pw (desc s') (kp s') t f)

/-- The registers of MAIN at the start of a column (`61 = cc`) of the tag block `C`. -/
def MRQBlk.Regs {lim : Limits} {M0 : ℕ → ℤ} {live : Set ℤ} (C : MRQBlk lim M0 live) (σ : State) : Prop :=
  σ.loc 11 = C.count ∧ σ.loc 12 = C.cols ∧ σ.loc 16 = C.F ∧ σ.loc 17 = C.grp ∧ σ.loc 28 = C.bi ∧
  σ.loc 29 = C.sm ∧ σ.loc 31 = C.IN ∧ σ.loc 35 = C.V ∧ σ.loc 36 = C.a1 ∧ σ.loc 37 = C.a2 ∧
  σ.loc 56 = C.s ∧ σ.loc 57 = C.vp C.s ∧ σ.loc 59 = C.e ∧ σ.loc 62 = C.base

/-- The part of memory that no column step touches except the value range: scratch `dp`,
buffers, value range. -/
def MRQBlk.KB {lim : Limits} {M0 : ℕ → ℤ} {live : Set ℤ} (C : MRQBlk lim M0 live) (y : ℕ) : Prop :=
  (y < C.sm ∨ C.sm+C.F ≤ y) ∧ (y < C.a1 ∨ C.a2+C.V ≤ y) ∧ (y < C.v0 ∨ C.vp C.e ≤ y)

/-- What a block leaves unchanged: only dp, the buffers and the value range `[vp s, vp e)` change. -/
def MRQBlk.KBw {lim : Limits} {M0 : ℕ → ℤ} {live : Set ℤ} (C : MRQBlk lim M0 live) (y : ℕ) : Prop :=
  (y < C.sm ∨ C.sm+C.F ≤ y) ∧ (y < C.a1 ∨ C.a2+C.V ≤ y) ∧ (y < C.vp C.s ∨ C.vp C.e ≤ y)

theorem MRQBlk.KB_KBw {lim : Limits} {M0 : ℕ → ℤ} {live : Set ℤ} (C : MRQBlk lim M0 live) {y : ℕ}
    (h : C.KB y) : C.KBw y := ⟨h.1, h.2.1, by rcases h.2.2 with h | h; exacts [Or.inl (by have := C.hv0; omega), Or.inr h]⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunQBridge` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run`, block `tagblk`: `copy`'s value is the Kronecker value `mrqCVal`
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem mrq_kr_congr {F : ℕ} (din : Fin F → ℕ) (A A' : Fin F → ℕ → ℕ → ℕ)
    (hA : ∀ f j i, i < din f → A f j i = A' f j i) (x : (Fin F → ℕ) → ℤ) (k : Fin F → ℕ) :
    h2Q3MKr din A Finset.univ x k = h2Q3MKr din A' Finset.univ x k := by
  unfold h2Q3MKr
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : ∀ f, i f < din f := fun f => by
    simpa [Fintype.mem_piFinset] using Fintype.mem_piFinset.1 hi f
  simp only [Finset.mem_univ, not_true_eq_false, false_implies, implies_true, if_true]
  rw [Finset.prod_congr rfl fun f _ => by rw [hA f (k f) (i f) (hi' f)]]

theorem mrq_cnt_congr {mem μ : ℕ → ℤ} {um cat din : ℕ}
    (h : ∀ i < din, ∀ p < cat, μ (um+i*cat+p) = mem (um+i*cat+p)) (j i : ℕ) (hi : i < din) :
    h2Q3MCnt μ um cat j i = h2Q3MCnt mem um cat j i := by
  unfold h2Q3MCnt
  congr 1
  refine List.filter_congr fun p hp => ?_
  have := h i hi p (List.mem_range.1 hp)
  simp [this]

/-- `copy`'s value (in the memory `μ3` after `kron`) is the Kronecker value `mrqCVal` (in the
memory `M0`), given agreement of the read cells. -/
theorem mrq_copyval_kron {F : ℕ} {M0 μ2 μ3 : ℕ → ℤ} {din dout um cat kt pw : Fin F → ℕ}
    {x : (Fin F → ℕ) → ℤ} {desc kp keys ya t : ℕ} (ht : t < keys)
    (hArr : H2Q3MArr dout (h2Q3MKr din (fun f => h2Q3MCnt μ2 (um f) (cat f)) Finset.univ x) μ3 ya)
    (hcnt : ∀ f, ∀ i < din f, ∀ p < cat f, μ2 (um f+i*cat f+p) = M0 (um f+i*cat f+p))
    (hkp : ∀ f : Fin F, μ3 (kp+t*(2*F)+2*f.val) = M0 (kp+t*(2*F)+2*f.val))
    (hdesc : ∀ f : Fin F, μ3 (desc+2+2*f.val) = M0 (desc+2+2*f.val))
    (hsl : (∀ f : Fin F, 0 ≤ M0 (kp+t*(2*F)+2*f.val)) →
      ∀ f : Fin F, μ3 (mrqSlot M0 kt pw desc kp t f) = M0 (mrqSlot M0 kt pw desc kp t f))
    (hdig : (∀ f : Fin F, 0 ≤ M0 (kp+t*(2*F)+2*f.val)) →
      (∀ f : Fin F, 0 ≤ M0 (mrqSlot M0 kt pw desc kp t f)) →
      ∀ f : Fin F, (M0 (mrqSlot M0 kt pw desc kp t f)).toNat < dout f) :
    h2Q3MCopyVal μ3 desc kp kt pw dout ya t = mrqCVal M0 din um cat kt pw x desc kp t := by
  unfold h2Q3MCopyVal mrqCVal
  unfold mrqSlot at hsl hdig ⊢
  simp only [hkp]
  by_cases hc : ∀ f : Fin F, 0 ≤ M0 (kp+t*(2*F)+2*f.val)
  · have e3 : ∀ f : Fin F, μ3 (kt f+(M0 (desc+2+2*f.val)).toNat*pw f+
        (M0 (kp+t*(2*F)+2*f.val)).toNat) = M0 (kt f+(M0 (desc+2+2*f.val)).toNat*pw f+
        (M0 (kp+t*(2*F)+2*f.val)).toNat) := by
      intro f
      have := hsl hc f
      simpa only [hdesc] using this
    simp only [hdesc, e3, hc, implies_true, ite_true]
    by_cases hd : ∀ f : Fin F, 0 ≤ M0 (kt f+(M0 (desc+2+2*f.val)).toNat*pw f+
        (M0 (kp+t*(2*F)+2*f.val)).toNat)
    · simp only [hd, implies_true, ite_true]
      have hbox : (fun f : Fin F => (M0 (kt f+(M0 (desc+2+2*f.val)).toNat*pw f+
          (M0 (kp+t*(2*F)+2*f.val)).toNat)).toNat) ∈ h2Q3MBox dout := by
        simp only [Fintype.mem_piFinset, Finset.mem_range]
        exact hdig hc hd
      rw [hArr _ hbox]
      exact mrq_kr_congr din _ _ (fun f j i hi => by
        exact mrq_cnt_congr (fun i' hi' p hp => hcnt f i' hi' p hp) j i hi) _ _
    · simp only [hd, ite_false]
  · simp only [hc, ite_false]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunQReset` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run`, block `tagblk`: the reset `dp := dz`

`for 64 < F: mem[sm+i] := mem[sm+2F+i]` (the per-column reset of kron's dimension vector).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The reset loop of `h2q3mrTagblk`. -/
def mrqReset : Stmt :=
  Stmt.for 64 (v 16) (.store (v 29 +' v 64) (M (v 29 +' k 2 *' v 16 +' v 64)))

set_option maxHeartbeats 4000000 in
theorem mrq_reset (hS : Std lim) {σ : State} {r : Set ℤ} {F sm : ℕ}
    (r16 : σ.loc 16 = F) (r29 : σ.loc 29 = sm) (hsm : sm+3*F ≤ lim.space)
    (hz : ∀ i < F, ((sm+2*F+i : ℕ) : ℤ) ∈ r) :
    IEnds lim P d mrqReset σ r (40*F+20) fun σ' r' =>
      (∀ x, x ≠ 64 → σ'.loc x = σ.loc x) ∧
      SameOn (fun y => y < sm ∨ sm+F ≤ y) σ.mem σ'.mem ∧ r ⊆ r' ∧
      (∀ i < F, σ'.mem (sm+i) = σ.mem (sm+2*F+i) ∧ ((sm+i : ℕ) : ℤ) ∈ r') := by
  have hw := hS.space_le
  have hc := hS.const_le
  unfold mrqReset
  refine IEnds.m8forSum (lim := lim) (P := P) (d := d)
    (fun j σj rj => (∀ x, x ≠ 64 → σj.loc x = σ.loc x) ∧
      (∀ y, (y < sm ∨ sm+j ≤ y) → σj.mem y = σ.mem y) ∧ r ⊆ rj ∧
      ∀ i < j, σj.mem (sm+i) = σ.mem (sm+2*F+i) ∧ ((sm+i : ℕ) : ℤ) ∈ rj)
    F (fun _ => 20) ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨fun x hx => ?_, fun y hy => rfl, Set.Subset.rfl, fun i hi => absurd hi (by omega)⟩
    simp [Function.update_apply, hx]
  · rintro j σj rj hj hl64 ⟨hpres, hm, hr, hcells⟩
    have g16 : σj.loc 16 = F := by rw [hpres 16 (by norm_num)]; exact r16
    have g29 : σj.loc 29 = sm := by rw [hpres 29 (by norm_num)]; exact r29
    have hrd : ((sm+2*F+j : ℕ) : ℤ) ∈ rj := hr (hz j hj)
    have hv : σj.mem (sm+2*F+j) = σ.mem (sm+2*F+j) := hm _ (Or.inr (by omega))
    refine IEnds.ngkStoreLV (sm+j) (σj.mem (sm+2*F+j)) (by ngk_side [g29, hl64])
      (by simp only [Expr.val, Op.eval, g29, g16, hl64]; congr 1)
      (by ngk_side [g29, hl64]) (by ngk_side [g29, g16, hl64, hrd]) (by omega)
      (by ngk_side [g29, hl64]) (by ngk_side [g29, g16, hl64, hrd]) (by simp [Expr.cost]) ?_
    refine ⟨hl64, ⟨fun x hx => ?_, fun y hy => ?_, hr.trans (Set.subset_insert _ _), fun i hi => ?_⟩⟩
    · simp [Function.update_apply, hx, hpres x hx]
    · dsimp only
      rw [Function.update_of_ne (by omega), hm y (by omega)]
    · dsimp only
      by_cases hij : i = j
      · rw [hij]
        simp [hv]
      · obtain ⟨h1, h2⟩ := hcells i (by omega)
        refine ⟨?_, Set.mem_insert_of_mem _ h2⟩
        rw [Function.update_of_ne (by omega), h1]
  · rintro σ' r' h64 ⟨hpres, hm, hr, hcells⟩
    exact ⟨hpres, fun y hy => hm y (by omega), hr, hcells⟩
  · rintro j σj rj hj hl64 ⟨hpres, hm, hr, hcells⟩
    have g16 : σj.loc 16 = F := by rw [hpres 16 (by norm_num)]; exact r16
    exact ⟨by ngk_side [g16], by simp [Expr.val, g16], by ngk_side [g16]⟩
  · omega
  · have : v 16 = v 16 := rfl
    simp [Expr.cost]
    nlinarith

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunQAgg` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run`, block `tagblk`: the `agg` call of a column
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section


section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem mrq_span_mono {live r : Set ℤ} (h : live ⊆ r) {a b hi : ℕ}
    (hs : H2Q3SIn live 0 hi a b) : H2Q3SIn r 0 hi a b :=
  ⟨hs.1, hs.2.1, mrq_oracleSpan_mono h hs.2.2⟩

/-- `agg(bi, count, base+cc, cols, a₁, IN)` then `rest`, for the column `cc` of the block `C`. -/
theorem mrq_agg_then (A : H2Q3MAddr) {c6 : ℕ} (hAgg : H2Q3MAggSpec c6 A P) (hS : Std lim)
    (hd : d+3 ≤ lim.depth) {M0 : ℕ → ℤ} {live : Set ℤ} (C : MRQBlk lim M0 live)
    {σ : State} {r : Set ℤ} {cc : ℕ} (hcc : cc < C.cols) (hr : C.Regs σ) (r61 : σ.loc 61 = cc)
    (hμ : SameOn C.KB M0 σ.mem) (hlive : live ⊆ r) {rest : Stmt} {Q : State → Set ℤ → Prop}
    {T T₂ : ℕ} (hT : c6*(C.count+C.IN+1)+30+T₂ ≤ T)
    (h : ∀ (ret : ℤ) (μ' : ℕ → ℤ) (r' : Set ℤ), SameOutside σ.mem μ' C.a1 C.IN → r ⊆ r' →
      H2Q3SIn r' 0 (C.a1+C.IN) C.a1 C.IN →
      (∀ k < C.IN, μ' (C.a1+k) = mrqXk M0 C.bi C.count (C.base+cc) C.cols k) →
      IEnds lim P d rest ⟨Function.update σ.loc 39 ret, μ'⟩ r' T₂ Q) :
    IEnds lim P d (.call A.agg [v 28, v 11, v 62 +' v 61, v 12, v 36, v 31] 39 ;; rest) σ r T Q := by
  obtain ⟨g11, g12, g16, g17, g28, g29, g31, g35, g36, g37, g56, g57, g59, g62⟩ := hr
  have hw := hS.space_le
  have hc := hS.const_le
  have T := C.tabs
  have hsm8 := T.sm_le
  have hIN : C.IN ≤ C.V := by rw [C.hIN]; exact le_trans (le_max_left _ _) T.V_ge
  have hse := C.hvend
  have hmono : C.vp C.s ≤ C.vp C.e := mrq_vp_mono C.hvp C.e C.hse le_rfl C.s le_rfl C.hse
  have hsame : ∀ y, C.KB y → σ.mem y = M0 y := hμ
  have hbK : ∀ r < C.count, σ.mem (C.bi+r) = M0 (C.bi+r) := fun r hr =>
    hsame _ ⟨by have := C.bi_K; omega, by have := C.bi_K; omega, Or.inr (by have := C.bi_K; omega)⟩
  have hv0 := C.hv0
  have hcl : ∀ r < C.count, C.base+cc+C.cols*r < C.v0 := fun r hr => C.bank_lt r hr cc hcc
  have hcK : ∀ r < C.count, σ.mem (C.base+cc+C.cols*r) = M0 (C.base+cc+C.cols*r) := fun r hr =>
    hsame _ ⟨by have := hcl r hr; omega, by have := hcl r hr; omega, Or.inl (hcl r hr)⟩
  have hp := hAgg lim (d+1) σ.mem r C.bi C.count (C.base+cc) C.cols C.a1 C.IN C.a1 hS (by omega)
    (mrq_span_mono hlive C.bi_in)
    (fun r' hr' => ⟨by have := hcl r' hr'; omega, hlive (C.bank_live r' hr' cc hcc)⟩)
    (fun r' hr' => by
      rw [hbK r' hr']
      rcases C.bi_val r' hr' with h | h
      · exact Or.inl h
      · exact Or.inr h)
    (by
      rw [Finset.sum_congr rfl fun r' hr' => by rw [hcK r' (Finset.mem_range.1 hr')]]
      exact C.bank_w cc hcc)
    le_rfl (by have := T.a_le; have := T.a2_le; omega)
  have hbl := C.base_le
  refine IEnds.mrqCallThen hp ?_ ?_ ?_ (by omega) ?_ ?_
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
      ngk_side [g11, g12, g28, g31, g36, g62, r61]
  · simp [Expr.val, Op.eval, g11, g12, g28, g31, g36, g62, r61]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
      ngk_side [g11, g12, g28, g31, g36, g62, r61]
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]; omega
  · intro ret μ' r' ⟨hs, hl, hin, hv⟩
    refine (h ret μ' r' hs hl hin ?_).mono
      (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]; omega)
      (fun _ _ h => h)
    intro k hk
    rw [hv k hk]
    unfold mrqXk
    refine Finset.sum_congr rfl fun r' hr' => ?_
    have := Finset.mem_range.1 hr'
    rw [hbK r' this, hcK r' this]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunQKronSpec` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run`, block `tagblk`: the `kron` call of a column

`MRQKronSpec` is now just `H2Q3MKronSpec` (whose count bound was restricted to `i < din f`, S1).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- Now equal to `H2Q3MKronSpec` (spec fix S1: the `0/1` bound only on the box `i < din f`). -/
abbrev MRQKronSpec (c : ℕ) (A : H2Q3MAddr) (P : Program) : Prop := H2Q3MKronSpec c A P

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunQKron` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run`, block `tagblk`: the `kron` call of a column
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem mrq_span_nat {r : Set ℤ} {a F : ℕ} (h : ∀ i < F, ((a+i : ℕ) : ℤ) ∈ r) :
    oracleLightDenseSpan r a F := fun i h0 h1 => by
  have e : (a : ℤ)+i = ((a+i.toNat : ℕ) : ℤ) := by push_cast; omega
  rw [e]; exact h _ (by omega)

theorem mrq_seg_tr {M0 μ : ℕ → ℤ} {a : ℕ} {l : List ℤ} (h : Seg M0 a l)
    (hg : ∀ i < l.length, μ (a+i) = M0 (a+i)) : Seg μ a l := fun i hi => (hg i hi).trans (h i hi)

/-- The aggregated array of column `cc` as a function of the unit indices. -/
def MRQBlk.X {lim : Limits} {M0 : ℕ → ℤ} {live : Set ℤ} (C : MRQBlk lim M0 live) (cc : ℕ) :
    (Fin C.F → ℕ) → ℤ := fun i => mrqXk M0 C.bi C.count (C.base+cc) C.cols (h2Q3MRad C.din i)

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem mrq_kron_then (A : H2Q3MAddr) {c8 : ℕ} (hKron : MRQKronSpec c8 A P) (hS : Std lim)
    (hd : d+4 ≤ lim.depth) {M0 : ℕ → ℤ} {live : Set ℤ} (C : MRQBlk lim M0 live)
    {σ : State} {r : Set ℤ} {cc : ℕ}
    (g16 : σ.loc 16 = C.F) (g29 : σ.loc 29 = C.sm) (g35 : σ.loc 35 = C.V) (g36 : σ.loc 36 = C.a1)
    (g37 : σ.loc 37 = C.a2) (hlive : live ⊆ r)
    (hag : ∀ y, C.sm+C.F ≤ y → y < C.a1 → σ.mem y = M0 y)
    (hdp : ∀ i < C.F, σ.mem (C.sm+i) = M0 (C.sm+2*C.F+i) ∧ ((C.sm+i : ℕ) : ℤ) ∈ r)
    (harr : ∀ k < C.IN, σ.mem (C.a1+k) = mrqXk M0 C.bi C.count (C.base+cc) C.cols k)
    (hX : ∑ r ∈ Finset.range C.count, |M0 (C.base+cc+C.cols*r)| ≤ lim.word)
    {rest : Stmt} {Q : State → Set ℤ → Prop} {T T₂ : ℕ}
    (hT : c8*((∑ f, C.cat f+C.F+1)*C.V+(C.F+1)^2)+30+T₂ ≤ T)
    (h : ∀ (ret : ℤ) (μ' : ℕ → ℤ) (r' : Set ℤ), (ret = C.a1 ∨ ret = C.a2) →
      SameOn (fun y => (y < C.a1 ∨ C.a2+C.V ≤ y) ∧ (y < C.sm ∨ C.sm+C.F ≤ y)) σ.mem μ' → r ⊆ r' →
      H2Q3SIn r' 0 (C.a2+C.V) ret.toNat (∏ f, C.dout f) →
      (∀ i < ∏ f, C.dout f, |μ' (ret.toNat+i)| ≤ lim.word) →
      H2Q3MArr C.dout (h2Q3MKr C.din (fun f => h2Q3MCnt σ.mem (C.um f) (C.cat f)) Finset.univ
        (C.X cc)) μ' ret.toNat →
      IEnds lim P d rest ⟨Function.update σ.loc 63 ret, μ'⟩ r' T₂ Q) :
    IEnds lim P d (.call A.kron [v 16, v 29, v 29 +' k 3 *' v 16, v 36, v 37, v 35] 63 ;; rest)
      σ r T Q := by
  have hw := hS.space_le
  have hc := hS.const_le
  have T0 := C.tabs
  have hsm8 := T0.sm_le
  have hs3 : C.sm+3*C.F ≤ lim.space := by have := T0.a_le; have := T0.a2_le; omega
  have hxw : ∑ i ∈ h2Q3MBox C.din, |C.X cc i| ≤ lim.word :=
    (mrq_box_sum C.din M0 C.bi C.count (C.base+cc) C.cols).trans hX
  have hcnt1 : ∀ f j, ∀ i < C.din f, h2Q3MCnt σ.mem (C.um f) (C.cat f) j i ≤ 1 := fun f j i hi => by
    rw [mrq_cnt_congr (mem := M0) (din := C.din f) (fun i' hi' p hp => hag _ (by
      have := T0.um_ge f; omega) (by
      have := (T0.um_in f).2.1
      have : i'*C.cat f+p < C.din f*C.cat f := by nlinarith
      omega)) j i hi]
    exact T0.cnt_le f j i hi
  have hp := hKron lim (d+1) C.F σ.mem r C.din C.dout C.um C.cat (C.X cc) C.sm (C.sm+3*C.F)
    C.a1 C.a2 C.V C.a1 hS (by omega) T0.din_pos
    (fun i hi => by rw [(hdp i (by simpa using hi)).1]; exact T0.dz_seg i hi)
    (mrq_span_nat fun i hi => (hdp i hi).2)
    (fun f => mrq_seg_tr (T0.tp_seg f) (fun i hi => hag _ (by omega) (by
      have := f.isLt; simp at hi; omega)))
    (mrq_span_mono hlive T0.tp_in) (fun f => mrq_span_mono hlive (T0.um_in f))
    (fun f i hi p hp => by
      rw [hag _ (by have := T0.um_ge f; omega) (by
        have := (T0.um_in f).2.1
        have : i*C.cat f+p < C.din f*C.cat f := by nlinarith
        omega)]
      exact T0.um_lt f i hi p hp)
    hcnt1 (Or.inr (by omega)) (fun f => Or.inr (by have := T0.um_ge f; omega))
    (fun f => Or.inr (by have := T0.um_ge f; omega))
    (fun k hk => by
      rw [harr _ (by rw [C.hIN]; exact m7_rad_lt C.din k hk)]; rfl)
    T0.V_ge (mrq_span_mono hlive T0.buf_in) le_rfl T0.a_le T0.a2_le (by omega) hxw
  refine IEnds.mrqCallThen hp ?_ ?_ ?_ (by omega) ?_ ?_
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> ngk_side [g16, g29, g35, g36, g37]
  · simp [Expr.val, Op.eval, g16, g29, g35, g36, g37]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> ngk_side [g16, g29, g35, g36, g37]
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]; omega
  · intro ret μ' r' ⟨hret, hsame, hlv, hin, harr'⟩
    have hret0 : 0 ≤ ret := by rcases hret with h | h <;> rw [h] <;> positivity
    refine (h ret μ' r' hret (fun y hy => hsame y ⟨hy.1, by omega⟩) hlv hin ?_ harr').mono
      (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]; omega)
      (fun _ _ h => h)
    intro i hi
    obtain ⟨k, hk, e⟩ := m7_rad_surj C.dout i hi
    have := harr' k hk
    rw [e] at this
    rw [this]
    exact (mrq_kr_abs C.din _ hcnt1 _ k).trans hxw

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunQCol` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run`, block `tagblk`: one column `agg ;; reset ;; kron ;; copys`
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem mrq_span_get {r : Set ℤ} {a F : ℕ} (h : oracleLightDenseSpan r a F) {i : ℕ} (hi : i < F) :
    ((a+i : ℕ) : ℤ) ∈ r := by
  have := h i (by omega) (by omega)
  simpa using this

/-- The body of the column loop of `h2q3mrTagblk`. -/
def mrqColBody (A : H2Q3MAddr) : Stmt :=
  .call A.agg [v 28, v 11, v 62 +' v 61, v 12, v 36, v 31] 39 ;;
  mrqReset ;;
  .call A.kron [v 16, v 29, v 29 +' k 3 *' v 16, v 36, v 37, v 35] 63 ;;
  h2q3mrCopys A

/-- The steps of one column. -/
def MRQBlk.colT {lim : Limits} {M0 : ℕ → ℤ} {live : Set ℤ} (C : MRQBlk lim M0 live) (c6 c8 : ℕ) : ℕ :=
  c6*(C.count+C.IN+1)+(40*C.F+20)+c8*((∑ f, C.cat f+C.F+1)*C.V+(C.F+1)^2)+
    (∑ j ∈ Finset.range (C.e-C.s), (400*((C.keys (C.s+j)+1)*(C.F+1))+100)+100)+100

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
theorem mrq_col (A : H2Q3MAddr) {c6 c8 : ℕ} (hAgg : H2Q3MAggSpec c6 A P)
    (hKron : MRQKronSpec c8 A P) (hC : P[A.run+1]? = some h2q3m9Body) (hS : Std lim)
    (hd : d+4 ≤ lim.depth) {M0 : ℕ → ℤ} {live : Set ℤ} (C : MRQBlk lim M0 live)
    {σ : State} {r : Set ℤ} {cc : ℕ} (hcc : cc < C.cols) (hr : C.Regs σ) (r61 : σ.loc 61 = cc)
    (hμ : SameOn C.KB M0 σ.mem) (hlive : live ⊆ r) :
    IEnds lim P d (mrqColBody A) σ r (C.colT c6 c8) fun σ' r' =>
      (∀ x, x ≠ 39 → (x < 63 ∨ 70 < x) → σ'.loc x = σ.loc x) ∧
      SameOn (fun y => (y < C.sm ∨ C.sm+C.F ≤ y) ∧ (y < C.a1 ∨ C.a2+C.V ≤ y) ∧
        (y < C.vp C.s ∨ C.vp C.e ≤ y ∨
          ∀ s', C.s ≤ s' → s' < C.e → ∀ t < C.keys s', y ≠ C.vp s'+t*C.cols+cc)) σ.mem σ'.mem ∧
      r ⊆ r' ∧ ∀ s', C.s ≤ s' → s' < C.e → ∀ t < C.keys s',
        ((C.vp s'+t*C.cols+cc : ℕ) : ℤ) ∈ r' ∧
        σ'.mem (C.vp s'+t*C.cols+cc) =
          mrqCVal M0 C.din C.um C.cat C.kt C.pw (C.X cc) (C.desc s') (C.kp s') t := by
  have hr0 := hr
  obtain ⟨g11, g12, g16, g17, g28, g29, g31, g35, g36, g37, g56, g57, g59, g62⟩ := hr
  have hw := hS.space_le
  have hc := hS.const_le
  have T0 := C.tabs
  have hsm8 := T0.sm_le
  have ha12 := T0.a_le
  have ha2 := T0.a2_le
  have hmono : C.vp C.s ≤ C.vp C.e := mrq_vp_mono C.hvp C.e C.hse le_rfl C.s le_rfl C.hse
  have hve := C.hvend
  have hIN : C.IN ≤ C.V := by rw [C.hIN]; exact le_trans (le_max_left _ _) T0.V_ge
  unfold mrqColBody
  refine mrq_agg_then A hAgg hS (by omega) C hcc hr0 r61 hμ hlive
    (T₂ := (40*C.F+20)+(c8*((∑ f, C.cat f+C.F+1)*C.V+(C.F+1)^2)+
      ((∑ j ∈ Finset.range (C.e-C.s), (400*((C.keys (C.s+j)+1)*(C.F+1))+100)+100)+70)))
    (by unfold MRQBlk.colT; omega) ?_
  intro ret1 μ1 r1 hs1 hr1 hin1 hv1
  have hs1' : ∀ y, (y < C.a1 ∨ C.a1+C.IN ≤ y) → μ1 y = σ.mem y := fun y hy => hs1 y hy
  have ch1 : ∀ y, C.KB y → μ1 y = M0 y := fun y hy => by
    rw [hs1' y (by rcases hy.2.1 with h | h <;> [exact Or.inl h; exact Or.inr (by omega)])]
    exact hμ y hy
  have hl39 : ∀ x, x ≠ 39 → (Function.update σ.loc 39 ret1) x = σ.loc x := fun x hx => by
    simp [Function.update_apply, hx]
  refine IEnds.seq (40*C.F+20)
    (mrq_reset (σ := ⟨Function.update σ.loc 39 ret1, μ1⟩) (r := r1) hS (F := C.F) (sm := C.sm)
      (by simp [Function.update_apply, g16]) (by simp [Function.update_apply, g29]) (by omega)
      (fun i hi => hr1 (hlive (mrq_span_get T0.dz_span hi)))) ?_ (by omega)
  rintro σ2 r2 ⟨hp2, hs2, hr2, hc2⟩
  have hl2 : ∀ x, x ≠ 39 → x ≠ 64 → σ2.loc x = σ.loc x := fun x h1 h2 => by
    rw [hp2 x h2]; exact hl39 x h1
  have ch2 : ∀ y, C.sm+C.F ≤ y → y < C.a1 → σ2.mem y = M0 y := fun y h1 h2 => by
    have : σ2.mem y = μ1 y := hs2 y (Or.inr h1)
    rw [this]; exact ch1 y ⟨Or.inr h1, Or.inl h2, Or.inr (by omega)⟩
  refine mrq_kron_then A hKron hS hd C (σ := σ2) (r := r2) (cc := cc)
    (by rw [hl2 16 (by norm_num) (by norm_num)]; exact g16)
    (by rw [hl2 29 (by norm_num) (by norm_num)]; exact g29)
    (by rw [hl2 35 (by norm_num) (by norm_num)]; exact g35)
    (by rw [hl2 36 (by norm_num) (by norm_num)]; exact g36)
    (by rw [hl2 37 (by norm_num) (by norm_num)]; exact g37)
    (hlive.trans (hr1.trans hr2)) ch2
    (fun i hi => by
      obtain ⟨e1, e2⟩ := hc2 i hi
      refine ⟨by rw [e1]; exact (ch1 _ ⟨Or.inr (by omega), Or.inl (by omega), Or.inr (by omega)⟩), e2⟩)
    (fun k hk => by rw [hs2 _ (Or.inr (by omega))]; exact hv1 k hk)
    (C.bank_w cc hcc) (T₂ := (∑ j ∈ Finset.range (C.e-C.s), (400*((C.keys (C.s+j)+1)*(C.F+1))+100)+100)+40)
    (by omega) ?_
  intro ret3 μ3 r3 hret hs3 hr3 hin3 hw3 harr3
  have hret0 : 0 ≤ ret3 := by rcases hret with h | h <;> rw [h] <;> positivity
  have hya : ret3 = ((ret3.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg hret0).symm
  have hya1 : C.a1 ≤ ret3.toNat := by rcases hret with h | h <;> rw [h] <;> simp <;> omega
  have hs3' : ∀ y, ((y < C.a1 ∨ C.a2+C.V ≤ y) ∧ (y < C.sm ∨ C.sm+C.F ≤ y)) → μ3 y = σ2.mem y :=
    fun y hy => hs3 y hy
  have ch3 : ∀ y, C.KB y → μ3 y = M0 y := fun y hy => by
    rw [hs3' y ⟨hy.2.1, hy.1⟩, hs2 y hy.1]; exact ch1 y hy
  have hl3 : ∀ x, x ≠ 39 → x ≠ 63 → x ≠ 64 → (Function.update σ2.loc 63 ret3) x = σ.loc x :=
    fun x h1 h2 h3 => by simp [Function.update_apply, h2, hl2 x h1 h3]
  have hr34 : r ⊆ r3 := hr1.trans (hr2.trans hr3)
  have hlv3 : live ⊆ r3 := hlive.trans hr34
  have hv0 := C.hv0
  have hsK : ∀ y, y < C.v0 → C.KB y := fun y hy => ⟨Or.inl (by omega), Or.inl (by omega), Or.inl hy⟩
  have hdk' : ∀ s', C.s ≤ s' → s' < C.e → C.desc s'+(2+2*C.F) ≤ C.v0 ∧
      C.kp s'+C.keys s'*(2*C.F) ≤ C.v0 := C.hdk
  have hd_ag : ∀ s', C.s ≤ s' → s' < C.e → ∀ f : Fin C.F,
      μ3 (C.desc s'+2+2*f.val) = M0 (C.desc s'+2+2*f.val) := fun s' h1 h2 f =>
    ch3 _ (hsK _ (by have := (hdk' s' h1 h2).1; have := f.isLt; omega))
  have hk_ag : ∀ s', C.s ≤ s' → s' < C.e → ∀ t < C.keys s', ∀ f : Fin C.F,
      μ3 (C.kp s'+t*(2*C.F)+2*f.val) = M0 (C.kp s'+t*(2*C.F)+2*f.val) := fun s' h1 h2 t ht f =>
    ch3 _ (hsK _ (by
      have := (hdk' s' h1 h2).2
      have h3 : (t+1)*(2*C.F) ≤ C.keys s'*(2*C.F) := Nat.mul_le_mul_right _ ht
      have := f.isLt
      nlinarith))
  have hs_ag : ∀ s', C.s ≤ s' → s' < C.e → ∀ t < C.keys s', ∀ f : Fin C.F,
      0 ≤ M0 (C.kp s'+t*(2*C.F)+2*f.val) →
      μ3 (mrqSlot M0 C.kt C.pw (C.desc s') (C.kp s') t f) =
        M0 (mrqSlot M0 C.kt C.pw (C.desc s') (C.kp s') t f) := fun s' h1 h2 t ht f hc =>
    ch3 _ ⟨(C.hslK s' h1 h2 t ht f hc).1, (C.hslK s' h1 h2 t ht f hc).2, C.hslV s' h1 h2 t ht f hc⟩
  have hcopy := mrq_copys (P := P) (d := d) A hC hS (by omega)
    (σ := ⟨Function.update σ2.loc 63 ret3, μ3⟩) (r := r3) (live := r3) (F := C.F) (grp := C.grp)
    (sm := C.sm) (cols := C.cols) (cc := cc) (ya := ret3.toNat) (s := C.s) (e := C.e)
    (kt := C.kt) (pw := C.pw) (dout := C.dout) (keys := C.keys) (desc := C.desc) (kp := C.kp)
    (vp := C.vp)
    (by show (Function.update σ2.loc 63 ret3) 16 = _; rw [hl3 16 (by norm_num) (by norm_num) (by norm_num)]; exact g16)
    (by show (Function.update σ2.loc 63 ret3) 17 = _; rw [hl3 17 (by norm_num) (by norm_num) (by norm_num)]; exact g17)
    (by show (Function.update σ2.loc 63 ret3) 29 = _; rw [hl3 29 (by norm_num) (by norm_num) (by norm_num)]; exact g29)
    (by show (Function.update σ2.loc 63 ret3) 12 = _; rw [hl3 12 (by norm_num) (by norm_num) (by norm_num)]; exact g12)
    (by show (Function.update σ2.loc 63 ret3) 56 = _; rw [hl3 56 (by norm_num) (by norm_num) (by norm_num)]; exact g56)
    (by show (Function.update σ2.loc 63 ret3) 59 = _; rw [hl3 59 (by norm_num) (by norm_num) (by norm_num)]; exact g59)
    (by show (Function.update σ2.loc 63 ret3) 57 = _; rw [hl3 57 (by norm_num) (by norm_num) (by norm_num)]; exact g57)
    (by show (Function.update σ2.loc 63 ret3) 61 = _; rw [hl3 61 (by norm_num) (by norm_num) (by norm_num)]; exact r61)
    (by show (Function.update σ2.loc 63 ret3) 63 = _; rw [Function.update_self]; exact hya) C.hse C.hvp (by omega) (C.hgrp.trans C.hv0) (by omega) hcc Set.Subset.rfl
    (fun s' h1 h2 => by
      have hg : ∀ k, k ≤ 4 → C.grp+5*s'+k < C.v0 := fun k hk => by
        have := C.hgrp; omega
      obtain ⟨e2, e3, e4, l2, l3, l4⟩ := C.hrec s' h1 h2
      exact ⟨by show μ3 (C.grp+5*s'+2) = _; rw [ch3 _ (hsK _ (hg 2 (by omega)))]; exact e2,
        by show μ3 (C.grp+5*s'+3) = _; rw [ch3 _ (hsK _ (hg 3 (by omega)))]; exact e3,
        by show μ3 (C.grp+5*s'+4) = _; rw [ch3 _ (hsK _ (hg 4 (by omega)))]; exact e4, hlv3 l2, hlv3 l3, hlv3 l4⟩)
    ⟨fun f => mrq_seg_tr (T0.kt_seg f) (fun i hi => ch3 _ ⟨Or.inr (by omega), Or.inl (by
        have := f.isLt; simp at hi; omega), Or.inr (by omega)⟩),
      mrq_seg_tr T0.dq_seg (fun i hi => ch3 _ ⟨Or.inr (by omega), Or.inl (by
        simp at hi; omega), Or.inr (by omega)⟩),
      by omega, by omega, mrq_oracleSpan_mono hlv3 T0.kt_span, mrq_oracleSpan_mono hlv3 T0.dq_span,
      (by simpa using hin3.2.2), by have := hin3.2.1; omega, hw3⟩
    ⟨Or.inr (by omega), Or.inr (by omega), Or.inr (by omega)⟩
    (fun s' h1 h2 => mrq_cpR_agree (C.HR s' h1 h2) (hd_ag s' h1 h2) (hk_ag s' h1 h2)
      (hs_ag s' h1 h2) hlv3)
    (fun s' h1 h2 => mrq_apR_agree (C.AR s' h1 h2) (hd_ag s' h1 h2) (hk_ag s' h1 h2))
  refine hcopy.mono (by omega) ?_
  rintro σ4 r4 ⟨hp4, h66, hs4, hr4, hc4, hv4⟩
  refine ⟨fun x hx39 hx => ?_, fun y hy => ?_, hr34.trans hr4, fun s' h1 h2 t ht => ?_⟩
  · rw [hp4 x hx39 (by omega)]
    show (Function.update σ2.loc 63 ret3) x = _
    exact hl3 x hx39 (by omega) (by omega)
  · have e4 : σ4.mem y = μ3 y := hs4 y hy.2.2
    rw [e4, hs3' y ⟨hy.2.1, hy.1⟩, hs2 y hy.1]
    exact hs1' y (by rcases hy.2.1 with h | h <;> [exact Or.inl h; exact Or.inr (by omega)])
  · refine ⟨hc4 s' h1 h2 t ht, ?_⟩
    rw [hv4 s' h1 h2 t ht]
    refine mrq_copyval_kron (M0 := M0) (μ2 := σ2.mem) (μ3 := μ3) (din := C.din) (um := C.um)
      (cat := C.cat) (x := C.X cc) ht (by simpa using harr3) ?_ (hk_ag s' h1 h2 t ht)
      (hd_ag s' h1 h2) (fun hc f => hs_ag s' h1 h2 t ht f (hc f)) ?_
    · intro f i hi p hp
      have hmm := (T0.um_in f).2.1
      have : i*C.cat f+p < C.din f*C.cat f := by nlinarith
      have := T0.um_ge f
      exact ch2 _ (by omega) (by omega)
    · intro hc hd f
      exact ((C.HR s' h1 h2).2.2.2.2.2 t ht f (hc f)).2.2 (hd f)

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunQCols` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run`, block `tagblk`: the loop over the columns
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem mrq_regs_pres {lim : Limits} {M0 : ℕ → ℤ} {live : Set ℤ} {C : MRQBlk lim M0 live}
    {σ σ' : State} (hr : C.Regs σ)
    (h : ∀ x, x ≠ 39 → x ≠ 61 → (x < 63 ∨ 70 < x) → σ'.loc x = σ.loc x) : C.Regs σ' := by
  obtain ⟨g11, g12, g16, g17, g28, g29, g31, g35, g36, g37, g56, g57, g59, g62⟩ := hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | (rw [h 11 (by norm_num) (by norm_num) (by norm_num)]; assumption)
    | (rw [h 12 (by norm_num) (by norm_num) (by norm_num)]; assumption)
    | (rw [h 16 (by norm_num) (by norm_num) (by norm_num)]; assumption)
    | (rw [h 17 (by norm_num) (by norm_num) (by norm_num)]; assumption)
    | (rw [h 28 (by norm_num) (by norm_num) (by norm_num)]; assumption)
    | (rw [h 29 (by norm_num) (by norm_num) (by norm_num)]; assumption)
    | (rw [h 31 (by norm_num) (by norm_num) (by norm_num)]; assumption)
    | (rw [h 35 (by norm_num) (by norm_num) (by norm_num)]; assumption)
    | (rw [h 36 (by norm_num) (by norm_num) (by norm_num)]; assumption)
    | (rw [h 37 (by norm_num) (by norm_num) (by norm_num)]; assumption)
    | (rw [h 56 (by norm_num) (by norm_num) (by norm_num)]; assumption)
    | (rw [h 57 (by norm_num) (by norm_num) (by norm_num)]; assumption)
    | (rw [h 59 (by norm_num) (by norm_num) (by norm_num)]; assumption)
    | (rw [h 62 (by norm_num) (by norm_num) (by norm_num)]; assumption)

/-- The cells of a tag block lie in `[vp s, vp e)`. -/
theorem mrq_cell_bounds {vp keys : ℕ → ℕ} {s e cols : ℕ}
    (hvp : ∀ s', s ≤ s' → s' < e → vp (s'+1) = vp s' + keys s' * cols)
    {s' t cc : ℕ} (h1 : s ≤ s') (h2 : s' < e) (ht : t < keys s') (hcc : cc < cols) :
    vp s ≤ vp s'+t*cols+cc ∧ vp s'+t*cols+cc < vp e := by
  have mono := mrq_vp_mono (s := s) (e := e) (cols := cols) hvp
  have b1 : (t+1)*cols ≤ keys s'*cols := Nat.mul_le_mul_right _ ht
  have := hvp s' h1 h2
  have := mono s' h1 (by omega) s le_rfl h1
  have := mono e (by omega) le_rfl (s'+1) (by omega) h2
  constructor <;> nlinarith

/-- Cells of different columns are different. -/
theorem mrq_cell_ne {vp keys : ℕ → ℕ} {s e cols : ℕ}
    (hvp : ∀ s', s ≤ s' → s' < e → vp (s'+1) = vp s' + keys s' * cols)
    {s1 s2 t1 t2 c1 c2 : ℕ} (h1 : s ≤ s1) (h1' : s1 < e) (h2 : s ≤ s2) (h2' : s2 < e)
    (ht1 : t1 < keys s1) (ht2 : t2 < keys s2) (hc1 : c1 < cols) (hc2 : c2 < cols)
    (heq : vp s1+t1*cols+c1 = vp s2+t2*cols+c2) : c1 = c2 := by
  have mono := mrq_vp_mono (s := s) (e := e) (cols := cols) hvp
  have b1 : (t1+1)*cols ≤ keys s1*cols := Nat.mul_le_mul_right _ ht1
  have b2 : (t2+1)*cols ≤ keys s2*cols := Nat.mul_le_mul_right _ ht2
  rcases lt_trichotomy s1 s2 with h | rfl | h
  · have := hvp s1 h1 h1'
    have := mono s2 h2 (by omega) (s1+1) (by omega) (by omega)
    nlinarith
  · have : t1*cols+c1 = t2*cols+c2 := by omega
    have h3 := Nat.add_mul_mod_self_right c1 t1 cols
    have h4 := Nat.add_mul_mod_self_right c2 t2 cols
    have e1 : (c1 + t1*cols) % cols = c1 := by rw [h3]; exact Nat.mod_eq_of_lt hc1
    have e2 : (c2 + t2*cols) % cols = c2 := by rw [h4]; exact Nat.mod_eq_of_lt hc2
    rw [← e1, ← e2]; congr 1; omega
  · have := hvp s2 h2 h2'
    have := mono s1 h1 (by omega) (s2+1) (by omega) (by omega)
    nlinarith

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
/-- The loop over the columns of a tag block. -/
theorem mrq_cols (A : H2Q3MAddr) {c6 c8 : ℕ} (hAgg : H2Q3MAggSpec c6 A P)
    (hKron : MRQKronSpec c8 A P) (hC : P[A.run+1]? = some h2q3m9Body) (hS : Std lim)
    (hd : d+4 ≤ lim.depth) {M0 : ℕ → ℤ} {live : Set ℤ} (C : MRQBlk lim M0 live)
    {σ : State} {r : Set ℤ} (hr : C.Regs σ) (hμ : SameOn C.KB M0 σ.mem) (hlive : live ⊆ r) :
    IEnds lim P d (Stmt.for 61 (v 12) (mrqColBody A)) σ r (C.cols*(C.colT c6 c8+20)+20)
      fun σ' r' =>
      (∀ x, x ≠ 39 → x ≠ 61 → (x < 63 ∨ 70 < x) → σ'.loc x = σ.loc x) ∧
      SameOn C.KBw σ.mem σ'.mem ∧ r ⊆ r' ∧ ∀ cc < C.cols, ∀ s', C.s ≤ s' → s' < C.e →
        ∀ t < C.keys s', ((C.vp s'+t*C.cols+cc : ℕ) : ℤ) ∈ r' ∧
        σ'.mem (C.vp s'+t*C.cols+cc) =
          mrqCVal M0 C.din C.um C.cat C.kt C.pw (C.X cc) (C.desc s') (C.kp s') t := by
  have hw := hS.space_le
  have hc := hS.const_le
  have T0 := C.tabs
  have hr0 := hr
  obtain ⟨g11, g12, g16, g17, g28, g29, g31, g35, g36, g37, g56, g57, g59, g62⟩ := hr
  have hcolsw : C.cols ≤ lim.space := by
    have := C.base_le; omega
  refine IEnds.m8forSum (lim := lim) (P := P) (d := d)
    (fun j σj rj => (∀ x, x ≠ 39 → x ≠ 61 → (x < 63 ∨ 70 < x) → σj.loc x = σ.loc x) ∧
      SameOn C.KBw σ.mem σj.mem ∧ r ⊆ rj ∧ ∀ cc < j, ∀ s', C.s ≤ s' → s' < C.e →
        ∀ t < C.keys s', ((C.vp s'+t*C.cols+cc : ℕ) : ℤ) ∈ rj ∧
        σj.mem (C.vp s'+t*C.cols+cc) =
          mrqCVal M0 C.din C.um C.cat C.kt C.pw (C.X cc) (C.desc s') (C.kp s') t)
    C.cols (fun _ => C.colT c6 c8) ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨fun x h1 h2 h3 => ?_, fun y hy => rfl, Set.Subset.rfl, fun cc hcc => absurd hcc (by omega)⟩
    simp [Function.update_apply, h2]
  · rintro j σj rj hj hl61 ⟨hpres, hsame, hrj, hcells⟩
    have hRj : C.Regs σj := mrq_regs_pres hr0 hpres
    have hμj : SameOn C.KB M0 σj.mem := fun y hy => by rw [hsame y (MRQBlk.KB_KBw C hy)]; exact hμ y hy
    refine (mrq_col A hAgg hKron hC hS hd C hj hRj hl61 hμj (hlive.trans hrj)).mono le_rfl ?_
    rintro σ' r' ⟨hp', hs', hr', hc'⟩
    refine ⟨by rw [hp' 61 (by norm_num) (by norm_num)]; exact hl61, fun x h1 h2 h3 => ?_,
      fun y hy => ?_, hrj.trans hr', fun cc hcc s' h1 h2 t ht => ?_⟩
    · simp only [Function.update_apply, if_neg h2]
      rw [hp' x h1 h3, hpres x h1 h2 h3]
    · dsimp only
      rw [hs' y ⟨hy.1, hy.2.1, by rcases hy.2.2 with h | h <;> simp [h]⟩]
      exact hsame y hy
    · dsimp only
      by_cases hcj : cc = j
      · subst hcj
        exact hc' s' h1 h2 t ht
      · have hcj' : j < C.cols := hj
        obtain ⟨hin, hval⟩ := hcells cc (by omega) s' h1 h2 t ht
        refine ⟨hr' hin, ?_⟩
        obtain ⟨b1, b2⟩ := mrq_cell_bounds C.hvp h1 h2 ht (by omega : cc < C.cols)
        have hve := C.hvend
        have h8 := T0.sm_le
        rw [hs' _ ⟨Or.inl (by omega), Or.inl (by omega), Or.inr (Or.inr (fun s'' k1 k2 t'' kt heq =>
          hcj (mrq_cell_ne C.hvp h1 h2 k1 k2 ht kt (by omega) hcj' heq)))⟩, hval]
  · rintro σ' r' h61 ⟨hpres, hsame, hr', hcells⟩
    exact ⟨hpres, hsame, hr', hcells⟩
  · rintro j σj rj hj hl61 ⟨hpres, hsame, hr', hcells⟩
    have h12 : σj.loc 12 = C.cols := by rw [hpres 12 (by norm_num) (by norm_num) (by norm_num)]; exact g12
    exact ⟨by ngk_side [h12], by simp [Expr.val, h12], by ngk_side [h12]⟩
  · omega
  · have e1 : (v 12).cost = 1 := rfl
    simp only [e1, Finset.sum_const, Finset.card_range, smul_eq_mul]
    nlinarith

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunQTagblk` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run`, inline block `tagblk` (`h2q3mrTagblk`): the whole tag block

STATUS: `mrq_tagblk` proved from `mrq_cols` (columns: `agg`, reset `dp := dz`, `kron`, `copys`),
`mrq_col`, `mrq_copys`; uses the stubs `h2Q3MR_copyD` (through `mrq_copys_round`), and the
hypotheses `H2Q3MAggSpec c6`, `MRQKronSpec c8` (= `H2Q3MKronSpec` with the `0/1` bound of the
count matrices only on the box; see the report), and `P[A.run+1]? = some h2q3m9Body`.

Pre (all about `M0`, the memory after SETUP, in `MRQBlk`): the unit tables (`MRQTabs`: `dz = din`
at `sm+2F`, `dq = dout` at `sm+F`, `tp` at `sm+3F`, `ktp` at `sm+6F`, maps `um f ≥ sm+8F`,
buffers `a₁, a₂`), `bi`, the bank cells `base + cc + cols·r` (`base = bank + t·cols·count`),
the records `[tag, entry, keys, desc, kp]` of `[s, e)` at `grp + 5 s'`, the value pointers
`vp s' = vp s + Σ_{s ≤ i < s'} keys i · cols`; the value range `[vp s, vp e)` lies below `sm`.
The current memory `σ.mem` agrees with `M0` on `C.KB` (outside `dp`, the buffers, the values).
Registers: `C.Regs0` (`11 count, 12 cols, 14 bank, 16 F, 17 grp, 28 bi, 29 sm, 31 IN, 35 V,
36 a₁, 37 a₂, 56 s, 57 = vp s, 58 = t, 59 e`).
Post: `57 = vp e`, memory changed only outside `C.KB` (dp, buffers, values), and every value cell
`vp s' + t·cols + cc` (`cc < cols`) is live and holds `mrqCVal M0 … (C.X cc) …`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The registers at the start of `h2q3mrTagblk` (`62` is not set yet). -/
def MRQBlk.Regs0 {lim : Limits} {M0 : ℕ → ℤ} {live : Set ℤ} (C : MRQBlk lim M0 live) (σ : State)
    (bank t : ℕ) : Prop :=
  σ.loc 11 = C.count ∧ σ.loc 12 = C.cols ∧ σ.loc 16 = C.F ∧ σ.loc 17 = C.grp ∧ σ.loc 28 = C.bi ∧
  σ.loc 29 = C.sm ∧ σ.loc 31 = C.IN ∧ σ.loc 35 = C.V ∧ σ.loc 36 = C.a1 ∧ σ.loc 37 = C.a2 ∧
  σ.loc 56 = C.s ∧ σ.loc 57 = C.vp C.s ∧ σ.loc 59 = C.e ∧ σ.loc 14 = bank ∧ σ.loc 58 = t ∧
  C.base = bank+t*(C.cols*C.count)

/-- The steps of a tag block. -/
def MRQBlk.tagT {lim : Limits} {M0 : ℕ → ℤ} {live : Set ℤ} (C : MRQBlk lim M0 live) (c6 c8 : ℕ) : ℕ :=
  C.cols*(C.colT c6 c8+20)+50*(C.e-C.s)+100

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The final loop of `h2q3mrTagblk`: `57 := vp e`. -/
theorem mrq_tag_adv {M0 : ℕ → ℤ} {live : Set ℤ} (C : MRQBlk lim M0 live) (hS : Std lim)
    {σ : State} {r : Set ℤ} (hr : C.Regs σ) (hμ : SameOn C.KB M0 σ.mem) (hlive : live ⊆ r) :
    IEnds lim P d (Stmt.for 64 (v 59 -' v 56)
      (.set 57 (v 57 +' M (v 17 +' k 5 *' (v 56 +' v 64) +' k 2) *' v 12))) σ r
      (50*(C.e-C.s)+20) fun σ' r' =>
      (∀ x, x ≠ 57 → x ≠ 64 → σ'.loc x = σ.loc x) ∧ σ'.loc 57 = ((C.vp C.e : ℕ) : ℤ) ∧
      σ'.mem = σ.mem ∧ r' = r := by
  have hw := hS.space_le
  have hc := hS.const_le
  obtain ⟨g11, g12, g16, g17, g28, g29, g31, g35, g36, g37, g56, g57, g59, g62⟩ := hr
  have hse := C.hse
  have hsv : C.vp C.s ≤ C.vp C.e := mrq_vp_mono C.hvp C.e C.hse le_rfl C.s le_rfl C.hse
  have hve := C.hvend
  have h8 := C.tabs.sm_le
  have hgl := C.hgrp
  have hv0 := C.hv0
  have hvs : C.vp C.e ≤ lim.space := by have := C.hvend; have := C.tabs.sm_le; have := C.tabs.a_le
                                        have := C.tabs.a2_le; omega
  refine IEnds.m8forSum (lim := lim) (P := P) (d := d)
    (fun j σj rj => (∀ x, x ≠ 57 → x ≠ 64 → σj.loc x = σ.loc x) ∧
      σj.loc 57 = ((C.vp (C.s+j) : ℕ) : ℤ) ∧ σj.mem = σ.mem ∧ rj = r)
    (C.e-C.s) (fun _ => 30) ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨fun x h1 h2 => ?_, by simpa [Function.update_apply] using g57, rfl, rfl⟩
    simp [Function.update_apply, h2]
  · rintro j σj rj hj hl64 ⟨hpres, h57, hm, hrj⟩
    subst hrj
    have h17 : σj.loc 17 = C.grp := by rw [hpres 17 (by norm_num) (by norm_num)]; exact g17
    have h56 : σj.loc 56 = C.s := by rw [hpres 56 (by norm_num) (by norm_num)]; exact g56
    have h12 : σj.loc 12 = C.cols := by rw [hpres 12 (by norm_num) (by norm_num)]; exact g12
    obtain ⟨e2, -, -, l2, -, -⟩ := C.hrec (C.s+j) (by omega) (by omega)
    have hk : σj.mem (C.grp+5*(C.s+j)+2) = C.keys (C.s+j) := by
      rw [hm, hμ _ ⟨Or.inl (by omega), Or.inl (by omega), Or.inl (by omega)⟩]; exact e2
    have hvv : C.vp (C.s+j+1) = C.vp (C.s+j)+C.keys (C.s+j)*C.cols := C.hvp _ (by omega) (by omega)
    have hlt : C.grp+5*(C.s+j)+2 < lim.space := by omega
    have hv : (M (v 17 +' k 5 *' (v 56 +' v 64) +' k 2)).val σj = (C.keys (C.s+j) : ℤ) := by
      simp only [Expr.val, Op.eval, h17, h56, hl64]
      rw [← hk]; congr 1
    have hv1 : C.vp (C.s+j+1) ≤ C.vp C.e := mrq_vp_mono C.hvp C.e C.hse le_rfl (C.s+j+1) (by omega) (by omega)
    have hkc : C.keys (C.s+j)*C.cols ≤ C.vp C.e := by omega
    have hmx : ∀ X : ℤ, X = ((C.grp+5*(C.s+j)+2 : ℕ) : ℤ) → σj.mem X.toNat = C.keys (C.s+j) := by
      intro X hX; rw [hX, Int.toNat_natCast]; exact hk
    have hkcz : (C.keys (C.s+j) : ℤ)*C.cols ≤ lim.space := by
      have : ((C.keys (C.s+j)*C.cols : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (by omega)
      simpa using this
    have hkc0 : (0 : ℤ) ≤ (C.keys (C.s+j) : ℤ)*C.cols := by positivity
    have hS57 : (v 57 +' M (v 17 +' k 5 *' (v 56 +' v 64) +' k 2) *' v 12).Safe lim σj := by
      simp only [Expr.Safe, Limits.Addr, Op.eval, Expr.val, h17, h56, hl64, h57, h12, abs_le]
      rw [hmx]
      · have := hvv
        have h57' : ((C.vp (C.s+j) : ℕ) : ℤ) + (C.keys (C.s+j) : ℤ)*C.cols ≤ lim.space := by
          have : C.vp (C.s+j) + C.keys (C.s+j)*C.cols ≤ lim.space := by omega
          exact_mod_cast this
        repeat' (first | exact trivial | constructor)
        all_goals first | omega | nlinarith [hkcz, hkc0, h57', hw, hc]
      · push_cast; ring
    have hR57 : OracleNativeExpressionReads σj rj (v 57 +' M (v 17 +' k 5 *' (v 56 +' v 64) +' k 2) *' v 12) := by
      simp only [OracleNativeExpressionReads, Expr.val, Op.eval, h17, h56, hl64, and_true, true_and]
      have := hlive l2
      convert this using 1
      push_cast; ring
    have hval : (v 57 +' M (v 17 +' k 5 *' (v 56 +' v 64) +' k 2) *' v 12).val σj =
        ((C.vp (C.s+j+1) : ℕ) : ℤ) := by
      have : (v 57 +' M (v 17 +' k 5 *' (v 56 +' v 64) +' k 2) *' v 12).val σj =
          σj.loc 57 + (M (v 17 +' k 5 *' (v 56 +' v 64) +' k 2)).val σj * σj.loc 12 := rfl
      rw [this, hv, h57, h12, hvv]; push_cast; ring
    refine IEnds.ngkSetLV (((C.vp (C.s+j+1) : ℕ) : ℤ)) hval hS57 hR57 (by simp [Expr.cost]) ?_
    refine ⟨hl64, fun x h1 h2 => ?_, by simp [Nat.add_assoc], hm, rfl⟩
    simp [Function.update_apply, h1, h2, hpres x h1 h2]
  · rintro σ' r' h64 ⟨hpres, h57, hm, hrj⟩
    refine ⟨hpres, ?_, hm, hrj⟩
    rw [h57]; congr 2; omega
  · rintro j σj rj hj hl64 ⟨hpres, h57, hm, hrj⟩
    have h59 : σj.loc 59 = C.e := by rw [hpres 59 (by norm_num) (by norm_num)]; exact g59
    have h56 : σj.loc 56 = C.s := by rw [hpres 56 (by norm_num) (by norm_num)]; exact g56
    refine ⟨by ngk_side [h59, h56], by simp [Expr.val, Op.eval, h59, h56]; omega,
      by ngk_side [h59, h56]⟩
  · have := C.hvend; have := C.tabs.sm_le; have := C.tabs.a_le; have := C.tabs.a2_le
    have : C.e ≤ lim.space := by omega
    omega
  · have e1 : (v 59 -' v 56).cost = 3 := rfl
    simp only [e1, Finset.sum_const, Finset.card_range, smul_eq_mul]
    nlinarith

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunQTag` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run`, inline block `tagblk`: the composition `mrq_tagblk`
(shapes: see the header of `MargRunQTagblk`)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
/-- **`tagblk`**: `h2q3mrTagblk` for one tag block. -/
theorem mrq_tagblk (A : H2Q3MAddr) {c6 c8 : ℕ} (hAgg : H2Q3MAggSpec c6 A P)
    (hKron : MRQKronSpec c8 A P) (hC : P[A.run+1]? = some h2q3m9Body) (hS : Std lim)
    (hd : d+4 ≤ lim.depth) {M0 : ℕ → ℤ} {live : Set ℤ} (C : MRQBlk lim M0 live)
    {σ : State} {r : Set ℤ} {bank t : ℕ} (hr : C.Regs0 σ bank t)
    (hμ : SameOn C.KB M0 σ.mem) (hlive : live ⊆ r) :
    IEnds lim P d (h2q3mrTagblk A) σ r (C.tagT c6 c8) fun σ' r' =>
      (∀ x, x ≠ 39 → x ≠ 57 → x ≠ 61 → x ≠ 62 → x ≠ 64 → (x < 63 ∨ 70 < x) →
        σ'.loc x = σ.loc x) ∧ σ'.loc 57 = ((C.vp C.e : ℕ) : ℤ) ∧
      SameOn C.KBw σ.mem σ'.mem ∧ r ⊆ r' ∧ ∀ cc < C.cols, ∀ s', C.s ≤ s' → s' < C.e →
        ∀ t < C.keys s', ((C.vp s'+t*C.cols+cc : ℕ) : ℤ) ∈ r' ∧
        σ'.mem (C.vp s'+t*C.cols+cc) =
          mrqCVal M0 C.din C.um C.cat C.kt C.pw (C.X cc) (C.desc s') (C.kp s') t := by
  have hw := hS.space_le
  have hc := hS.const_le
  obtain ⟨g11, g12, g16, g17, g28, g29, g31, g35, g36, g37, g56, g57, g59, g14, g58, hbase⟩ := hr
  unfold h2q3mrTagblk
  have hb1 := C.base_le
  have hb2 := C.cc_le
  rw [hbase] at hb1
  have hb3 : t*(C.cols*C.count) ≤ lim.space := by omega
  have hb4 : bank+t*(C.cols*C.count) ≤ lim.space := by omega
  have n1 : (0 : ℤ) ≤ ((C.cols*C.count : ℕ) : ℤ) := by positivity
  have n2 : (0 : ℤ) ≤ ((t*(C.cols*C.count) : ℕ) : ℤ) := by positivity
  have n3 : (0 : ℤ) ≤ ((bank+t*(C.cols*C.count) : ℕ) : ℤ) := by positivity
  have n4 : ((C.cols*C.count : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hb2
  have n5 : ((t*(C.cols*C.count) : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hb3
  have n6 : ((bank+t*(C.cols*C.count) : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hb4
  push_cast at n1 n2 n3 n4 n5 n6
  refine IEnds.ngkSetV ((C.base : ℕ) : ℤ) (by
      simp only [Expr.val, Op.eval, g14, g58, g12, g11, hbase]; push_cast; ring)
    (by
      simp only [Expr.Safe, Limits.Addr, Op.eval, Expr.val, abs_le, g14, g58, g12, g11]
      repeat' (first | exact trivial | constructor)
      all_goals first | omega | nlinarith [n1, n2, n3, n4, n5, n6, hw])
    (by simp only [OracleNativeExpressionReads]; trivial)
    (by simp only [Expr.cost]; unfold MRQBlk.tagT; omega) ?_
  have hr1 : C.Regs ⟨Function.update σ.loc 62 ((C.base : ℕ) : ℤ), σ.mem⟩ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Function.update_apply, g11, g12, g16, g17, g28, g29, g31, g35, g36, g37, g56, g57, g59]
  refine IEnds.seq (C.cols*(C.colT c6 c8+20)+20) (mrq_cols A hAgg hKron hC hS hd C hr1 hμ hlive) ?_
    (by simp only [Expr.cost]; unfold MRQBlk.tagT; omega)
  rintro σc rc ⟨hpc, hsc, hrc, hcc⟩
  have hRc : C.Regs σc := mrq_regs_pres hr1 hpc
  have hμc : SameOn C.KB M0 σc.mem := fun y hy => by rw [hsc y (MRQBlk.KB_KBw C hy)]; exact hμ y hy
  refine (mrq_tag_adv (P := P) (d := d) C hS hRc hμc (hlive.trans hrc)).mono ?_ ?_
  · simp only [Expr.cost]; unfold MRQBlk.tagT; omega
  rintro σ' r' ⟨hpa, h57, hma, hra⟩
  refine ⟨fun x h1 h2 h3 h4 h5 h6 => ?_, h57, fun y hy => ?_, hrc.trans hra.ge, fun cc hcc' s' h1 h2 t ht => ?_⟩
  · rw [hpa x h2 h5, hpc x h1 h3 h6]
    simp [Function.update_apply, h4]
  · rw [hma, hsc y hy]
  · rw [hma, hra]
    exact hcc cc hcc' s' h1 h2 t ht

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunQBlocksLoop` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run`, block `blocks`: loop skeleton and the inner scan

`mrq_while_ind`: a `while` loop run by well-founded induction on a ghost index.
`mrqEnd`: the end of the maximal run of equal tags starting at `s`.
`mrq_scan`: the inner scan loop of `h2q3mrBlocks` ends at `59 = mrqEnd tag s1 s`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- A `while` loop by strong induction on a measure of a ghost index `i`. -/
theorem mrq_while_ind {c : Cond} {s : Stmt} {Q : State → Set ℤ → Prop}
    (J : ℕ → State → Set ℤ → Prop) (μ T b : ℕ → ℕ) (R : ℕ → ℕ → Prop)
    (hs : ∀ i σ r, J i σ r →
      (c.Safe lim σ ∧ ¬ c.Holds σ ∧ OracleNativeConditionReads σ r c ∧ Q σ r ∧ c.cost+1 ≤ T i) ∨
      (c.Safe lim σ ∧ c.Holds σ ∧ OracleNativeConditionReads σ r c ∧
        IEnds lim P d s σ r (b i) (fun σ' r' => ∃ i', R i i' ∧ J i' σ' r') ∧
        ∀ i', R i i' → c.cost+1+b i+T i' ≤ T i ∧ μ i' < μ i)) :
    ∀ i σ r, J i σ r → IEnds lim P d (.while c s) σ r (T i) Q := by
  suffices h : ∀ n i σ r, μ i = n → J i σ r → IEnds lim P d (.while c s) σ r (T i) Q from
    fun i σ r hJ => h _ i σ r rfl hJ
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i σ r hn hJ
    rcases hs i σ r hJ with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩
    · exact ⟨σ, _, r, .whileFalse h1 h2 h3, by simpa using h5, h4⟩
    · obtain ⟨σ', k₁, r', he₁, hk₁, i', hR, hJ'⟩ := h4
      obtain ⟨σ'', k₂, r'', he₂, hk₂, hq⟩ :=
        ih (μ i') (by have := (h5 i' hR).2; omega) i' σ' r' rfl hJ'
      refine ⟨σ'', _, r'', .whileTrue h1 h2 h3 he₁ he₂, ?_, hq⟩
      have := (h5 i' hR).1
      omega

end

open Classical in
/-- The end of the maximal run of tags equal to `tag s` starting at `s` (within `[s, s1)`). -/
def mrqEnd (tag : ℕ → ℕ) (s1 s : ℕ) : ℕ :=
  if h : ∃ j, s < j ∧ (s1 ≤ j ∨ tag j ≠ tag s) then Nat.find h else s+1

theorem mrqEnd_spec (tag : ℕ → ℕ) (s1 s : ℕ) :
    s < mrqEnd tag s1 s ∧ (s1 ≤ mrqEnd tag s1 s ∨ tag (mrqEnd tag s1 s) ≠ tag s) ∧
      ∀ j, s < j → j < mrqEnd tag s1 s → j < s1 ∧ tag j = tag s := by
  have h : ∃ j, s < j ∧ (s1 ≤ j ∨ tag j ≠ tag s) := ⟨max (s+1) s1, by omega, Or.inl (le_max_right _ _)⟩
  unfold mrqEnd
  rw [dif_pos h]
  refine ⟨(Nat.find_spec h).1, (Nat.find_spec h).2, fun j hj1 hj2 => ?_⟩
  have := Nat.find_min h hj2
  push_neg at this
  have := this hj1
  omega

theorem mrqEnd_le (tag : ℕ → ℕ) {s1 s : ℕ} (hs : s < s1) : mrqEnd tag s1 s ≤ s1 := by
  have h : ∃ j, s < j ∧ (s1 ≤ j ∨ tag j ≠ tag s) := ⟨s1, hs, Or.inl le_rfl⟩
  unfold mrqEnd
  rw [dif_pos h]
  exact Nat.find_min' h ⟨hs, Or.inl le_rfl⟩

/-- The inner scan of `h2q3mrBlocks`. -/
def mrqScan : Stmt :=
  .while (.lt (k 0) (v 60))
    (.ite (.lt (v 59) (v 2))
      (.ite (.eq (M (v 17 +' k 5 *' v 59)) (v 58)) (.set 59 (v 59 +' k 1)) (.set 60 (k 0)))
      (.set 60 (k 0)))

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem mrq_scan (hS : Std lim) (tag : ℕ → ℕ) {s s1 grp : ℕ} {σ0 σ : State} {r : Set ℤ}
    (hs : s < s1) (hgr : grp+5*s1 ≤ lim.space)
    (htag : ∀ j, s ≤ j → j < s1 → σ0.mem (grp+5*j) = tag j ∧ ((grp+5*j : ℕ) : ℤ) ∈ r)
    (h2 : σ0.loc 2 = s1) (h17 : σ0.loc 17 = grp) (h58 : σ0.loc 58 = tag s)
    {p : ℕ} (hp : s < p) (hpe : p ≤ mrqEnd tag s1 s)
    (hst : (∀ x, x ≠ 59 → x ≠ 60 → σ.loc x = σ0.loc x) ∧ σ.loc 59 = p ∧ σ.loc 60 = 1 ∧
      σ.mem = σ0.mem) :
    IEnds lim P d mrqScan σ r (40*(mrqEnd tag s1 s - p)+50) fun σ' r' =>
      (∀ x, x ≠ 59 → x ≠ 60 → σ'.loc x = σ0.loc x) ∧ σ'.loc 59 = mrqEnd tag s1 s ∧
      σ'.mem = σ0.mem ∧ r' = r := by
  obtain ⟨he1, he2, he3⟩ := mrqEnd_spec tag s1 s
  have hes1 := mrqEnd_le tag hs
  set e := mrqEnd tag s1 s with he
  have hw := hS.space_le
  have hc := hS.const_le
  have hw0 : 0 ≤ lim.word := by omega
  have hgr' : ∀ j, j < s1 → grp+5*j ≤ lim.space := fun j hj => by omega
  obtain ⟨hpr, h59, h60, hm⟩ := hst
  have key := mrq_while_ind (lim := lim) (P := P) (d := d) (c := .lt (k 0) (v 60))
    (s := (.ite (.lt (v 59) (v 2))
      (.ite (.eq (M (v 17 +' k 5 *' v 59)) (v 58)) (.set 59 (v 59 +' k 1)) (.set 60 (k 0)))
      (.set 60 (k 0))))
    (Q := fun σ' r' => (∀ x, x ≠ 59 → x ≠ 60 → σ'.loc x = σ0.loc x) ∧ σ'.loc 59 = e ∧
      σ'.mem = σ0.mem ∧ r' = r)
    (J := fun q σ' r' => (q ≤ e ∧ s < q ∧ σ'.loc 60 = 1 ∧ σ'.loc 59 = q ∨
        q = e+1 ∧ σ'.loc 60 = 0 ∧ σ'.loc 59 = e) ∧
      (∀ x, x ≠ 59 → x ≠ 60 → σ'.loc x = σ0.loc x) ∧ σ'.mem = σ0.mem ∧ r' = r)
    (μ := fun q => e+1-q) (T := fun q => 40*(e+1-q)+10) (b := fun _ => 30)
    (R := fun q q' => q' = q+1 ∨ (q = e ∧ q' = e+1)) ?_ p σ r
    ⟨Or.inl ⟨hpe, hp, h60, h59⟩, hpr, hm, rfl⟩
  · refine key.mono (by omega) (fun _ _ h => h)
  rintro q σ' r' ⟨hJ, hpr', hm', hr'⟩
  subst hr'
  rcases hJ with ⟨hqe, hsq, h60', h59'⟩ | ⟨hq, h60', h59'⟩
  · right
    have h2' : σ'.loc 2 = s1 := by rw [hpr' 2 (by norm_num) (by norm_num)]; exact h2
    have h17' : σ'.loc 17 = grp := by rw [hpr' 17 (by norm_num) (by norm_num)]; exact h17
    have h58' : σ'.loc 58 = tag s := by rw [hpr' 58 (by norm_num) (by norm_num)]; exact h58
    have hcn : ((0 : ℤ) < σ'.loc 60) := by omega
    refine ⟨by ngk_side [h60'], by ngk_side [h60'], by ngk_side [h60'], ?_, fun i' hR => ?_⟩
    · have hset : ∀ (z : ℤ) (x : ℕ), Expr.Safe lim σ' (k 0) → True := fun _ _ _ => trivial
      refine IEnds.ite (c := .lt (v 59) (v 2)) (by ngk_side [h59', h2']) (by ngk_side [h59', h2'])
        (fun hc => ?_) (fun hc => ?_) (by simp [Cond.cost, Expr.cost])
      · have hq1 : q < s1 := by simpa [Cond.Holds, h59', h2'] using hc
        obtain ⟨hmq, hlq⟩ : q < s1 ∧ True := ⟨hq1, trivial⟩
        have hT := htag q (by omega) hq1
        have hl : ((grp : ℤ)+5*q) ∈ r' := by simpa using hT.2
        have hqv : (M (v 17 +' k 5 *' v 59)).val σ' = (tag q : ℤ) := by
          have := hT.1
          rw [← hm'] at this
          simp only [Expr.val, Op.eval, h17', h59']
          have e : ((grp : ℤ)+((5:ℕ):ℤ)*q) = ((grp+5*q : ℕ) : ℤ) := by push_cast; ring
          rw [e, Int.toNat_natCast]
          exact this
        have hsafe := hgr' q hq1
        refine IEnds.ite (c := .eq (M (v 17 +' k 5 *' v 59)) (v 58))
          (by ngk_side [h59', h17', h58']) (by ngk_side [h59', h17', h58', hl])
          (fun hc2 => ?_) (fun hc2 => ?_) (by simp [Cond.cost, Expr.cost])
        · have hq2 : tag q = tag s := by
            have : (M (v 17 +' k 5 *' v 59)).val σ' = (v 58).val σ' := by simpa [Cond.Holds] using hc2
            have h58v : (v 58).val σ' = (tag s : ℤ) := h58'
            rw [hqv, h58v] at this
            exact_mod_cast this
          refine IEnds.ngkSetLV ((q+1 : ℕ) : ℤ) (by simp [Expr.val, Op.eval, h59']) (by ngk_side [h59'])
            (by ngk_side [h59']) (by simp [Expr.cost]) ?_
          refine ⟨q+1, Or.inl rfl, Or.inl ⟨?_, by omega, by simpa using h60', by simp⟩, fun x h1 h2 => ?_, hm', rfl⟩
          · by_contra hne
            have : q = e := by omega
            subst this
            rcases he2 with h | h
            · omega
            · exact h hq2
          · simp [Function.update_apply, h1, hpr' x h1 h2]
        · have hq2 : tag q ≠ tag s := by
            intro h
            apply hc2
            have : (M (v 17 +' k 5 *' v 59)).val σ' = (v 58).val σ' := by
              have h58v : (v 58).val σ' = (tag s : ℤ) := h58'
              rw [hqv, h58v, h]
            simpa [Cond.Holds] using this
          have hqe' : q = e := by
            by_contra hne
            exact hq2 (he3 q hsq (by omega)).2
          refine IEnds.ngkSetLV 0 (by simp [Expr.val]) (by ngk_side []) (by ngk_side []) (by simp [Expr.cost]) ?_
          refine ⟨e+1, Or.inr ⟨hqe', rfl⟩, Or.inr ⟨rfl, by simp, by simp [hqe', h59']⟩, fun x h1 h2 => ?_, hm', rfl⟩
          simp [Function.update_apply, h1, h2, hpr' x h1 h2]
      · have hq1 : ¬ q < s1 := by simpa [Cond.Holds, h59', h2'] using hc
        have hqe' : q = e := by
          by_contra hne
          have := (he3 q hsq (by omega)).1
          omega
        refine IEnds.ngkSetLV 0 (by simp [Expr.val]) (by ngk_side []) (by ngk_side []) (by simp [Expr.cost]) ?_
        refine ⟨e+1, Or.inr ⟨hqe', rfl⟩, Or.inr ⟨rfl, by simp, by simp [hqe', h59']⟩, fun x h1 h2 => ?_, hm', rfl⟩
        simp [Function.update_apply, h1, h2, hpr' x h1 h2]
    · rcases hR with rfl | ⟨rfl, rfl⟩
      · simp only [Cond.cost, Expr.cost]; omega
      · simp only [Cond.cost, Expr.cost]; omega
  · left
    refine ⟨by ngk_side [h60'], by ngk_side [h60'], by ngk_side [h60'], ⟨hpr', by simpa using h59', hm', rfl⟩, ?_⟩
    simp [hq, Cond.cost, Expr.cost]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunQBlocksCtx` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run`, block `blocks`: the global context and its tag blocks

`MRQAll`: an `MRQBlk` for the whole range `[s₀, s₁)` (with `v0 = vp s₀`), the tag of every record, and
the bank facts for every tag `t < tags` (`base_t = bank + t·(cols·count)`).
`MRQAll.blk`: the `MRQBlk` of a sub-range `[s, e)` with the base of `tag s`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem mrq_apR_mono {F : ℕ} {mem : ℕ → ℤ} {kt pw : Fin F → ℕ} {desc kp keys v v' vend vend' : ℕ}
    (h : MRQCpApR v vend mem kt pw desc kp keys) (h1 : v ≤ v') (h2 : vend' ≤ vend) :
    MRQCpApR v' vend' mem kt pw desc kp keys := by
  obtain ⟨a1, a2, a3⟩ := h
  refine ⟨?_, ?_, fun t ht f hc => ?_⟩
  · unfold MRQAp at a1 ⊢; omega
  · unfold MRQAp at a2 ⊢; omega
  · have := a3 t ht f hc; omega

/-- The global data of the blocks loop. `C` is an `MRQBlk` for the whole range `[C.s, C.e)`. -/
structure MRQAll (lim : Limits) (M0 : ℕ → ℤ) (live : Set ℤ) where
  C : MRQBlk lim M0 live
  bank : ℕ
  tags : ℕ
  tag : ℕ → ℕ
  hv0 : C.v0 = C.vp C.s
  htag : ∀ s', C.s ≤ s' → s' < C.e → M0 (C.grp+5*s') = (tag s' : ℤ) ∧
    ((C.grp+5*s' : ℕ) : ℤ) ∈ live ∧ tag s' < tags
  hmono : ∀ i j, C.s ≤ i → i ≤ j → j < C.e → tag i ≤ tag j
  hbase_le : ∀ t < tags, bank+t*(C.cols*C.count)+C.cols ≤ lim.space
  hbl : ∀ t < tags, ∀ r < C.count, ∀ cc < C.cols, bank+t*(C.cols*C.count)+cc+C.cols*r < C.v0
  hblive : ∀ t < tags, ∀ r < C.count, ∀ cc < C.cols,
    ((bank+t*(C.cols*C.count)+cc+C.cols*r : ℕ) : ℤ) ∈ live
  hbw : ∀ t < tags, ∀ cc < C.cols,
    ∑ r ∈ Finset.range C.count, |M0 (bank+t*(C.cols*C.count)+cc+C.cols*r)| ≤ lim.word

variable {lim : Limits} {M0 : ℕ → ℤ} {live : Set ℤ}

theorem MRQAll.vmono (A : MRQAll lim M0 live) {i j : ℕ} (h1 : A.C.s ≤ i) (h2 : i ≤ j)
    (h3 : j ≤ A.C.e) : A.C.vp i ≤ A.C.vp j :=
  mrq_vp_mono A.C.hvp j (by omega) h3 i h1 h2

/-- The tag block `[s, e)` of the range. -/
def MRQAll.blk (A : MRQAll lim M0 live) (s e : ℕ) (h1 : A.C.s ≤ s) (h2 : s ≤ e) (h3 : e ≤ A.C.e)
    (ht : A.tag s < A.tags) : MRQBlk lim M0 live :=
  { A.C with
    s := s, e := e, base := A.bank + A.tag s * (A.C.cols*A.C.count)
    base_le := A.hbase_le _ ht
    bi_K := ⟨by
      have := A.vmono (i := e) (j := A.C.e) (by omega) h3 le_rfl
      have := A.C.bi_K.1; omega, A.C.bi_K.2⟩
    bank_lt := fun r hr cc hcc => A.hbl _ ht r hr cc hcc
    bank_live := fun r hr cc hcc => A.hblive _ ht r hr cc hcc
    bank_w := fun cc hcc => A.hbw _ ht cc hcc
    hse := h2
    hv0 := by have := A.hv0; have := A.vmono (i := A.C.s) (j := s) le_rfl h1 (by omega); omega
    hvp := fun s' a b => A.C.hvp s' (by omega) (by omega)
    hvend := by
      have := A.vmono (i := e) (j := A.C.e) (by omega) h3 le_rfl
      have := A.C.hvend; omega
    hgrp := by have := A.C.hgrp; omega
    hrec := fun s' a b => A.C.hrec s' (by omega) (by omega)
    hdk := fun s' a b => A.C.hdk s' (by omega) (by omega)
    HR := fun s' a b => A.C.HR s' (by omega) (by omega)
    AR := fun s' a b => mrq_apR_mono (A.C.AR s' (by omega) (by omega))
      (A.vmono le_rfl h1 (by omega)) (A.vmono (i := e) (j := A.C.e) (by omega) h3 le_rfl)
    hslV := fun s' a b t ht' f hc => by
      have := A.C.hslV s' (by omega) (by omega) t ht' f hc
      have := A.vmono (i := e) (j := A.C.e) (by omega) h3 le_rfl
      omega
    hslK := fun s' a b => A.C.hslK s' (by omega) (by omega) }

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunQBlocksInv` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run`, block `blocks`: the loop invariant and the time bound
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

variable {lim : Limits} {M0 : ℕ → ℤ} {live : Set ℤ}

/-- Memory cells that the blocks before position `i` do not touch (`dp`, buffers, values `[vp s₀, vp i)`). -/
def MRQAll.KBp (A : MRQAll lim M0 live) (i y : ℕ) : Prop :=
  (y < A.C.sm ∨ A.C.sm+A.C.F ≤ y) ∧ (y < A.C.a1 ∨ A.C.a2+A.C.V ≤ y) ∧
    (y < A.C.vp A.C.s ∨ A.C.vp i ≤ y)

/-- The value `copy` writes at slot `t` of record `s'`, column `cc` (tag block of `s'`). -/
def MRQAll.Val (A : MRQAll lim M0 live) (s' cc t : ℕ) : ℤ :=
  mrqCVal M0 A.C.din A.C.um A.C.cat A.C.kt A.C.pw
    (fun i => mrqXk M0 A.C.bi A.C.count (A.bank+A.tag s'*(A.C.cols*A.C.count)+cc) A.C.cols
      (h2Q3MRad A.C.din i)) (A.C.desc s') (A.C.kp s') t

/-- The invariant of the blocks loop at position `i` (from the start state `σ0`, `r0`). -/
structure MRQInv (A : MRQAll lim M0 live) (σ0 : State) (r0 : Set ℤ) (i : ℕ) (σ : State)
    (r : Set ℤ) : Prop where
  lo : A.C.s ≤ i
  hi : i ≤ A.C.e
  regs : ∀ x, x ≠ 39 → x ≠ 56 → x ≠ 57 → x ≠ 58 → x ≠ 59 → x ≠ 60 → x ≠ 61 → x ≠ 62 → x ≠ 64 →
    (x < 63 ∨ 70 < x) → σ.loc x = σ0.loc x
  r56 : σ.loc 56 = i
  r57 : σ.loc 57 = ((A.C.vp i : ℕ) : ℤ)
  mem : ∀ y, A.KBp i y → σ0.mem y = σ.mem y
  live : r0 ⊆ r
  cells : ∀ s', A.C.s ≤ s' → s' < i → ∀ cc < A.C.cols, ∀ t < A.C.keys s',
    ((A.C.vp s'+t*A.C.cols+cc : ℕ) : ℤ) ∈ r ∧ σ.mem (A.C.vp s'+t*A.C.cols+cc) = A.Val s' cc t

/-- Per-record weight of the column time. -/
def MRQAll.w (A : MRQAll lim M0 live) (i : ℕ) : ℕ := 400*((A.C.keys i+1)*(A.C.F+1))+100
def MRQAll.u (A : MRQAll lim M0 live) (i : ℕ) : ℕ := A.C.cols*A.w i+90
def MRQAll.G (A : MRQAll lim M0 live) (c6 c8 : ℕ) : ℕ :=
  c6*(A.C.count+A.C.IN+1)+(40*A.C.F+20)+c8*((∑ f, A.C.cat f+A.C.F+1)*A.C.V+(A.C.F+1)^2)+200
/-- The per-block constant. -/
def MRQAll.K0 (A : MRQAll lim M0 live) (c6 c8 : ℕ) : ℕ := A.C.cols*(A.G c6 c8+20)+300
/-- The steps of the body of the blocks loop for the block starting at `i`. -/
def MRQAll.bT (A : MRQAll lim M0 live) (c6 c8 i : ℕ) : ℕ :=
  A.K0 c6 c8+∑ j ∈ Finset.Ico i (mrqEnd A.tag A.C.e i), A.u j
/-- **The steps of `h2q3mrBlocks`.** -/
def MRQAll.T (A : MRQAll lim M0 live) (c6 c8 : ℕ) : ℕ :=
  A.tags*(A.K0 c6 c8+10)+∑ j ∈ Finset.Ico A.C.s A.C.e, A.u j+60

theorem MRQAll.u_sum (A : MRQAll lim M0 live) (s e : ℕ) :
    ∑ j ∈ Finset.Ico s e, A.u j = A.C.cols*∑ j ∈ Finset.range (e-s), A.w (s+j) + 90*(e-s) := by
  rw [Finset.sum_Ico_eq_sum_range]
  unfold MRQAll.u
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

theorem MRQAll.tagT_eq (A : MRQAll lim M0 live) (c6 c8 : ℕ) {s e : ℕ} (h1 : A.C.s ≤ s)
    (h2 : s ≤ e) (h3 : e ≤ A.C.e) (ht : A.tag s < A.tags) :
    (A.blk s e h1 h2 h3 ht).tagT c6 c8 = A.C.cols*(A.G c6 c8+20)+
      A.C.cols*∑ j ∈ Finset.range (e-s), A.w (s+j)+50*(e-s)+100 := by
  unfold MRQBlk.tagT MRQBlk.colT MRQAll.blk MRQAll.G MRQAll.w
  simp only
  ring

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunQBlocksStep` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run`, block `blocks`: one iteration of the loop (`mrq_blocks_body`)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The body of the outer loop of `h2q3mrBlocks`. -/
def mrqBody (A : H2Q3MAddr) : Stmt :=
  .set 58 (M (v 17 +' k 5 *' v 56)) ;; .set 59 (v 56 +' k 1) ;; .set 60 (k 1) ;;
    mrqScan ;; h2q3mrTagblk A ;; .set 56 (v 59)

theorem h2q3mrBlocks_eq (A : H2Q3MAddr) : h2q3mrBlocks A =
    (.set 56 (v 1) ;; .set 57 (v 5) ;; .while (.lt (v 56) (v 2)) (mrqBody A)) := rfl

section

variable {lim : Limits} {P : Program} {d : ℕ} {M0 : ℕ → ℤ} {live : Set ℤ}

/-- The registers that `mrq_tagblk` needs, about the start state `σ0`. -/
structure MRQRegs0 (A : MRQAll lim M0 live) (σ0 : State) : Prop where
  g2 : σ0.loc 2 = ((A.C.e : ℕ) : ℤ)
  g11 : σ0.loc 11 = A.C.count
  g12 : σ0.loc 12 = A.C.cols
  g14 : σ0.loc 14 = A.bank
  g16 : σ0.loc 16 = A.C.F
  g17 : σ0.loc 17 = A.C.grp
  g28 : σ0.loc 28 = A.C.bi
  g29 : σ0.loc 29 = A.C.sm
  g31 : σ0.loc 31 = A.C.IN
  g35 : σ0.loc 35 = A.C.V
  g36 : σ0.loc 36 = A.C.a1
  g37 : σ0.loc 37 = A.C.a2

set_option maxHeartbeats 8000000 in
theorem mrq_blocks_body (Ad : H2Q3MAddr) {c6 c8 : ℕ} (hAgg : H2Q3MAggSpec c6 Ad P)
    (hKron : MRQKronSpec c8 Ad P) (hC : P[Ad.run+1]? = some h2q3m9Body) (hS : Std lim)
    (hd : d+4 ≤ lim.depth) (A : MRQAll lim M0 live) {σ0 σ : State} {r0 r : Set ℤ} {i : ℕ}
    (hg : MRQRegs0 A σ0) (hμ0 : ∀ y, (y < A.C.sm ∨ A.C.sm+A.C.F ≤ y) →
      (y < A.C.a1 ∨ A.C.a2+A.C.V ≤ y) → σ0.mem y = M0 y) (hlive : live ⊆ r0)
    (hinv : MRQInv A σ0 r0 i σ r) (hi : i < A.C.e) :
    IEnds lim P d (mrqBody Ad) σ r (A.bT c6 c8 i) fun σ' r' =>
      MRQInv A σ0 r0 (mrqEnd A.tag A.C.e i) σ' r' := by
  have hw := hS.space_le
  have hc := hS.const_le
  obtain ⟨he1, he2, he3⟩ := mrqEnd_spec A.tag A.C.e i
  have hes1 := mrqEnd_le A.tag hi
  obtain ⟨hli, hr0r, hcells⟩ := (⟨hinv.lo, hinv.live, hinv.cells⟩ :
    A.C.s ≤ i ∧ r0 ⊆ r ∧ _)
  set e := mrqEnd A.tag A.C.e i with he
  obtain ⟨ht1, ht2, ht3⟩ := A.htag i hinv.lo hi
  have hgrp := A.C.hgrp
  have hv0 := A.hv0
  have hvs := A.C.hvend
  have hsm := A.C.tabs.sm_le
  have ha := A.C.tabs.a_le
  have ha2 := A.C.tabs.a2_le
  have hvi : A.C.vp A.C.s ≤ A.C.vp i := A.vmono le_rfl hinv.lo hinv.hi
  have hve : A.C.vp i ≤ A.C.vp e := A.vmono hinv.lo (by omega) (by omega)
  have hvce : A.C.vp e ≤ A.C.vp A.C.e := A.vmono (by omega) (by omega) le_rfl
  have hbT : (A.blk i e hinv.lo (by omega) (by omega) ht3).tagT c6 c8 + 40*(e-i)+200 = A.bT c6 c8 i := by
    rw [MRQAll.tagT_eq]
    unfold MRQAll.bT MRQAll.K0
    rw [MRQAll.u_sum]
    ring
  have hcellL : ∀ j, j < A.C.e → A.C.grp+5*j < A.C.vp A.C.s := fun j hj => by omega
  have hcellKB : ∀ j, j < A.C.e → A.KBp i (A.C.grp+5*j) := fun j hj =>
    ⟨Or.inl (by have := hcellL j hj; omega), Or.inl (by have := hcellL j hj; omega), Or.inl (hcellL j hj)⟩
  have hcm : ∀ j, A.C.s ≤ j → j < A.C.e → σ.mem (A.C.grp+5*j) = (A.tag j : ℤ) := fun j h1 h2 => by
    rw [← hinv.mem _ (hcellKB j h2), hμ0 _ (hcellKB j h2).1 (hcellKB j h2).2.1]
    exact (A.htag j h1 h2).1
  have hcl : ∀ j, A.C.s ≤ j → j < A.C.e → ((A.C.grp+5*j : ℕ) : ℤ) ∈ r := fun j h1 h2 =>
    hinv.live (hlive (by exact (A.htag j h1 h2).2.1))
  have hR : ∀ x, (x = 2 ∨ x = 11 ∨ x = 12 ∨ x = 14 ∨ x = 16 ∨ x = 17 ∨ x = 28 ∨ x = 29 ∨ x = 31 ∨
      x = 35 ∨ x = 36 ∨ x = 37) → σ.loc x = σ0.loc x := fun x hx => by
    refine hinv.regs x ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> omega
  have key : ∀ σ1 : State, σ1.loc 58 = (A.tag i : ℤ) → σ1.loc 59 = ((i+1 : ℕ) : ℤ) → σ1.loc 60 = 1 →
      (∀ x, x ≠ 58 → x ≠ 59 → x ≠ 60 → σ1.loc x = σ.loc x) → σ1.mem = σ.mem →
      IEnds lim P d (mrqScan ;; h2q3mrTagblk Ad ;; .set 56 (v 59)) σ1 r
        ((A.blk i e hinv.lo (by omega) (by omega) ht3).tagT c6 c8+40*(e-i)+120)
        fun σ' r' => MRQInv A σ0 r0 e σ' r' := by
    intro σ1 h58 h59 h60 hpres hm1
    have hz : ∀ x, (x = 2 ∨ x = 11 ∨ x = 12 ∨ x = 14 ∨ x = 16 ∨ x = 17 ∨ x = 28 ∨ x = 29 ∨ x = 31 ∨
        x = 35 ∨ x = 36 ∨ x = 37) → σ1.loc x = σ0.loc x := fun x hx => by
      rw [hpres x (by omega) (by omega) (by omega)]; exact hR x hx
    have hscan := mrq_scan (P := P) (d := d) hS A.tag (s := i) (s1 := A.C.e) (grp := A.C.grp)
      (σ0 := σ1) (σ := σ1) (r := r) hi (by have := A.C.hgrp; omega)
      (fun j h1 h2 => ⟨by rw [hm1]; exact hcm j (by omega) h2, hcl j (by omega) h2⟩)
      (by rw [hz 2 (by omega)]; exact hg.g2) (by rw [hz 17 (by omega)]; exact hg.g17) h58
      (Nat.lt_succ_self i) (by omega) ⟨fun _ _ _ => rfl, h59, h60, rfl⟩
    refine IEnds.seq (40*(e-(i+1))+50) hscan ?_ (by omega)
    rintro σ2 r2 ⟨hp2, h59', hm2, hr2⟩
    subst hr2
    have hσ2 : ∀ x, x ≠ 58 → x ≠ 59 → x ≠ 60 → σ2.loc x = σ.loc x := fun x a b c => by
      rw [hp2 x b c, hpres x a b c]
    have hr0' : ∀ x, (x = 2 ∨ x = 11 ∨ x = 12 ∨ x = 14 ∨ x = 16 ∨ x = 17 ∨ x = 28 ∨ x = 29 ∨ x = 31 ∨
        x = 35 ∨ x = 36 ∨ x = 37) → σ2.loc x = σ0.loc x := fun x hx => by
      rw [hσ2 x (by omega) (by omega) (by omega), hR x hx]
    have hr0 : (A.blk i e hinv.lo (by omega) (by omega) ht3).Regs0 σ2 A.bank (A.tag i) :=
      ⟨by rw [hr0' 11 (by omega)]; exact hg.g11, by rw [hr0' 12 (by omega)]; exact hg.g12,
       by rw [hr0' 16 (by omega)]; exact hg.g16, by rw [hr0' 17 (by omega)]; exact hg.g17,
       by rw [hr0' 28 (by omega)]; exact hg.g28, by rw [hr0' 29 (by omega)]; exact hg.g29,
       by rw [hr0' 31 (by omega)]; exact hg.g31, by rw [hr0' 35 (by omega)]; exact hg.g35,
       by rw [hr0' 36 (by omega)]; exact hg.g36, by rw [hr0' 37 (by omega)]; exact hg.g37,
       by rw [hσ2 56 (by omega) (by omega) (by omega)]; exact hinv.r56,
       by rw [hσ2 57 (by omega) (by omega) (by omega)]; exact hinv.r57, h59',
       by rw [hr0' 14 (by omega)]; exact hg.g14,
       by rw [hp2 58 (by omega) (by omega)]; exact h58, rfl⟩
    have hμb : SameOn (A.blk i e hinv.lo (by omega) (by omega) ht3).KB M0 σ2.mem := fun y hy => by
      rw [hm2, hm1, ← hinv.mem y ⟨hy.1, hy.2.1, ?_⟩]
      · exact hμ0 y hy.1 hy.2.1
      · rcases hy.2.2 with h | h
        · exact Or.inl (by rw [← hv0]; exact h)
        · exact Or.inr (le_trans hve h)
    refine IEnds.seq ((A.blk i e hinv.lo (by omega) (by omega) ht3).tagT c6 c8)
      (mrq_tagblk Ad hAgg hKron hC hS hd _ hr0 hμb (hlive.trans hinv.live)) ?_ (by omega)
    rintro σ3 r3 ⟨hp3, h57, hm3, hr3, hcl3⟩
    refine IEnds.ngkSetLV ((e : ℕ) : ℤ) (by show σ3.loc 59 = _; rw [hp3 59 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h59')
      (by simp [Expr.Safe] <;> omega) (by simp [OracleNativeExpressionReads]) (by simp [Expr.cost] <;> omega) ?_
    have hmem3 : ∀ y, ((y < A.C.sm ∨ A.C.sm+A.C.F ≤ y) ∧ (y < A.C.a1 ∨ A.C.a2+A.C.V ≤ y)) →
        (y < A.C.vp i ∨ A.C.vp e ≤ y) → σ3.mem y = σ.mem y := fun y h1 h2 => by
      rw [hm3 y ⟨h1.1, h1.2, h2⟩, hm2, hm1]
    refine ⟨hinv.lo.trans (by omega), by omega, fun x h39 h56 h57' h58' h59'' h60' h61 h62 h64 hx => ?_,
      by simp, by simp [Function.update_apply]; exact h57, fun y hy => ?_, hinv.live.trans hr3,
      fun s' h1 h2 cc hcc t ht => ?_⟩
    · simp only [Function.update_apply, if_neg h56]
      rw [hp3 x h39 h57' h61 h62 h64 hx, hp2 x h59'' h60', hpres x h58' h59'' h60']
      exact hinv.regs x h39 h56 h57' h58' h59'' h60' h61 h62 h64 hx
    · show σ0.mem y = σ3.mem y
      rw [hmem3 y ⟨hy.1, hy.2.1⟩ (by rcases hy.2.2 with h | h <;> [exact Or.inl (by omega); exact Or.inr h])]
      exact hinv.mem y ⟨hy.1, hy.2.1, by rcases hy.2.2 with h | h <;> [exact Or.inl h; exact Or.inr (by omega)]⟩
    · by_cases hs' : s' < i
      · obtain ⟨hl, hv⟩ := hinv.cells s' h1 hs' cc hcc t ht
        obtain ⟨b1, b2⟩ := mrq_cell_bounds (vp := A.C.vp) (keys := A.C.keys) (s := A.C.s) (e := i)
          (cols := A.C.cols) (fun s'' a b => A.C.hvp s'' a (by omega)) h1 hs' ht hcc
        refine ⟨hr3 hl, ?_⟩
        show σ3.mem _ = _
        rw [hmem3 _ ⟨Or.inl (by omega), Or.inl (by omega)⟩ (Or.inl b2)]
        exact hv
      · have hi' : i ≤ s' := by omega
        have htg : A.tag s' = A.tag i := by
          rcases Nat.eq_or_lt_of_le hi' with h | h
          · rw [← h]
          · exact (he3 s' h h2).2
        obtain ⟨hl, hv⟩ := hcl3 cc hcc s' hi' h2 t ht
        refine ⟨hl, ?_⟩
        refine (hv : σ3.mem (A.C.vp s'+t*A.C.cols+cc) = _).trans ?_
        rw [MRQAll.Val, htg]
        rfl
  unfold mrqBody
  have h17 : σ.loc 17 = A.C.grp := by rw [hR 17 (by omega)]; exact hg.g17
  have h56 := hinv.r56
  have hl : ((A.C.grp : ℤ)+5*i) ∈ r := by simpa using hcl i hinv.lo hi
  have hgi : A.C.grp+5*i < lim.space := by omega
  refine IEnds.ngkSetV (A.tag i : ℤ) (by
      simp only [Expr.val, Op.eval, h17, h56]
      have e : ((A.C.grp : ℤ)+((5:ℕ):ℤ)*i) = ((A.C.grp+5*i : ℕ) : ℤ) := by push_cast; ring
      rw [e, Int.toNat_natCast]; exact hcm i hinv.lo hi)
    (by ngk_side [h17, h56]) (by ngk_side [h17, h56, hl]) (by simp [Expr.cost]; omega) ?_
  refine IEnds.ngkSetV (((i+1 : ℕ)) : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply, h56])
    (by ngk_side [h56]) (by ngk_side [h56]) (by simp [Expr.cost]; omega) ?_
  refine IEnds.ngkSetV (1 : ℤ) (by simp [Expr.val]) (by ngk_side []) (by ngk_side [])
    (by simp [Expr.cost]; omega) ?_
  refine IEnds.mono (key _ ?_ ?_ ?_ ?_ ?_) ?_ (fun _ _ h => h)
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · intro x a b c; simp [Function.update_apply, a, b, c]
  · rfl
  · simp [Expr.cost]; omega

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunQBlocks` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run`, inline block `blocks` (`h2q3mrBlocks`)

STATUS: `mrq_blocks` proved (files `MargRunQBlocks{Loop,Ctx,Inv,Step}`, this file), modulo the stubs
used by `mrq_tagblk`; hypotheses `H2Q3MAggSpec c6`, `MRQKronSpec c8` (= `H2Q3MKronSpec c8`),
`P[A.run+1]? = some h2q3m9Body`, and `d+4 ≤ lim.depth`.

Pre (for the chain author). `M0` is the memory at the start of BLOCKS (e.g. `M0 := σ0.mem`; only the
cells outside `dp = [sm, sm+F)` and the buffers `[a1, a2+V)` have to agree, `hμ0`). Data: `A : MRQAll lim M0 live`
(`MargRunQBlocksCtx`): an `MRQBlk` `A.C` for the whole range `[s₀, s₁) = [A.C.s, A.C.e)` with
`A.C.v0 = vp s₀` (all of the static facts of `MRQBlk`, with `base` unused), the tag function `A.tag`
(`M0 (grp+5 s') = tag s'`, live, `tag s' < tags`, nondecreasing on `[s₀, s₁)`), and for every `t < tags`
the bank facts for `base_t = bank + t·(cols·count)` (`hbase_le`, `hbl : cells < v0`, `hblive`, `hbw`).
Registers of `σ0` (`MRQRegs0`): `2 = s₁, 11 count, 12 cols, 14 bank, 16 F, 17 grp, 28 bi, 29 sm,
31 IN, 35 V, 36 a₁, 37 a₂`, plus `1 = s₀`, `5 = vp s₀`. `live ⊆ r0`.
Post (`MRQInv A σ0 r0 s₁ σ' r'`): regs other than `39, 56..62, 64, 63..70` unchanged, `57 = vp s₁`,
memory unchanged outside `dp`, the buffers and `[vp s₀, vp s₁)` (`σ0.mem y = σ'.mem y` for `A.KBp s₁ y`),
`r0 ⊆ r'`, and for every record `s' ∈ [s₀, s₁)`, `cc < cols`, `t < keys s'` the cell
`vp s' + t·cols + cc` is live and holds `A.Val s' cc t` (= `mrqCVal M0 … (X of the tag block of s')`).
Steps: `A.T c6 c8 = tags·(K0+10) + Σ_{s₀ ≤ j < s₁} (cols·w j + 90) + 60`
(`w j = 400((keys j+1)(F+1))+100`, `K0 = cols·(G+20)+300`, `G` as in `MRQAll.G`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ} {M0 : ℕ → ℤ} {live : Set ℤ}

set_option maxHeartbeats 8000000 in
theorem mrq_blocks (Ad : H2Q3MAddr) {c6 c8 : ℕ} (hAgg : H2Q3MAggSpec c6 Ad P)
    (hKron : MRQKronSpec c8 Ad P) (hC : P[Ad.run+1]? = some h2q3m9Body) (hS : Std lim)
    (hd : d+4 ≤ lim.depth) (A : MRQAll lim M0 live) {σ0 : State} {r0 : Set ℤ}
    (hg : MRQRegs0 A σ0) (g1 : σ0.loc 1 = ((A.C.s : ℕ) : ℤ))
    (g5 : σ0.loc 5 = ((A.C.vp A.C.s : ℕ) : ℤ))
    (hμ0 : ∀ y, (y < A.C.sm ∨ A.C.sm+A.C.F ≤ y) →
      (y < A.C.a1 ∨ A.C.a2+A.C.V ≤ y) → σ0.mem y = M0 y) (hlive : live ⊆ r0) :
    IEnds lim P d (h2q3mrBlocks Ad) σ0 r0 (A.T c6 c8) fun σ' r' =>
      MRQInv A σ0 r0 A.C.e σ' r' := by
  have hw := hS.space_le
  have hc := hS.const_le
  have hw0 : 0 ≤ lim.word := by omega
  have hse := A.C.hse
  have hs : ∀ i σ r, MRQInv A σ0 r0 i σ r →
      ((Cond.lt (v 56) (v 2)).Safe lim σ ∧ ¬ (Cond.lt (v 56) (v 2)).Holds σ ∧
        OracleNativeConditionReads σ r (Cond.lt (v 56) (v 2)) ∧ MRQInv A σ0 r0 A.C.e σ r ∧
        (Cond.lt (v 56) (v 2)).cost+1 ≤ (if i < A.C.e then (A.tags-A.tag i)*(A.K0 c6 c8+10) else 0) +
          ∑ j ∈ Finset.Ico i A.C.e, A.u j + 10) ∨
      ((Cond.lt (v 56) (v 2)).Safe lim σ ∧ (Cond.lt (v 56) (v 2)).Holds σ ∧
        OracleNativeConditionReads σ r (Cond.lt (v 56) (v 2)) ∧
        IEnds lim P d (mrqBody Ad) σ r (A.bT c6 c8 i) (fun σ' r' => ∃ i', (i < A.C.e ∧ i' = mrqEnd A.tag A.C.e i) ∧
          MRQInv A σ0 r0 i' σ' r') ∧
        ∀ i', (i < A.C.e ∧ i' = mrqEnd A.tag A.C.e i) →
          (Cond.lt (v 56) (v 2)).cost+1+A.bT c6 c8 i +
            ((if i' < A.C.e then (A.tags-A.tag i')*(A.K0 c6 c8+10) else 0) +
              ∑ j ∈ Finset.Ico i' A.C.e, A.u j + 10) ≤
            (if i < A.C.e then (A.tags-A.tag i)*(A.K0 c6 c8+10) else 0) +
              ∑ j ∈ Finset.Ico i A.C.e, A.u j + 10 ∧ A.C.e - i' < A.C.e - i) := by
    intro i σ r hinv
    have h2 : σ.loc 2 = A.C.e := by
      rw [hinv.regs 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact hg.g2
    have h56 := hinv.r56
    by_cases hi : i < A.C.e
    · right
      refine ⟨by ngk_side [h56, h2], by ngk_side [h56, h2], by ngk_side [h56, h2],
        (mrq_blocks_body Ad hAgg hKron hC hS hd A hg hμ0 hlive hinv hi).mono le_rfl
          (fun σ' r' h => ⟨_, ⟨hi, rfl⟩, h⟩), ?_⟩
      rintro i' ⟨-, rfl⟩
      obtain ⟨he1, he2, he3⟩ := mrqEnd_spec A.tag A.C.e i
      have hes1 := mrqEnd_le A.tag hi
      refine ⟨?_, by omega⟩
      have hlo := hinv.lo
      have hhi := hinv.hi
      unfold MRQAll.bT
      generalize mrqEnd A.tag A.C.e i = e at he1 he2 he3 hes1 ⊢
      obtain ⟨ht1, -, ht3⟩ := A.htag i hinv.lo hi
      have hsplit : ∑ j ∈ Finset.Ico i A.C.e, A.u j =
          ∑ j ∈ Finset.Ico i e, A.u j + ∑ j ∈ Finset.Ico e A.C.e, A.u j :=
        (Finset.sum_Ico_consecutive _ he1.le hes1).symm
      rw [if_pos hi]
      by_cases hlt : e < A.C.e
      · rw [if_pos hlt]
        obtain ⟨-, -, ht3e⟩ := A.htag e (by omega) hlt
        have htl : A.tag i < A.tag e := lt_of_le_of_ne (A.hmono i e hinv.lo he1.le hlt)
          (by rcases he2 with h | h
              · omega
              · exact fun x => h x.symm)
        have hm : (A.tags - A.tag e + 1)*(A.K0 c6 c8+10) ≤ (A.tags - A.tag i)*(A.K0 c6 c8+10) :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at hm
        simp only [Cond.cost, Expr.cost]
        omega
      · rw [if_neg hlt]
        have hee : e = A.C.e := by omega
        have hm : (A.K0 c6 c8+10) ≤ (A.tags - A.tag i)*(A.K0 c6 c8+10) :=
          Nat.le_mul_of_pos_left _ (by omega)
        have h0 : ∑ j ∈ Finset.Ico e A.C.e, A.u j = 0 := by rw [hee]; simp
        simp only [Cond.cost, Expr.cost]
        omega
    · left
      have : i = A.C.e := by have := hinv.hi; omega
      subst this
      refine ⟨by ngk_side [h56, h2], by ngk_side [h56, h2], by ngk_side [h56, h2], hinv, ?_⟩
      simp [Cond.cost, Expr.cost]
  rw [h2q3mrBlocks_eq]
  refine IEnds.ngkSetV ((A.C.s : ℕ) : ℤ) (by simpa [Expr.val] using g1) (by ngk_side [g1])
    (by ngk_side [g1]) (by simp [Expr.cost]; unfold MRQAll.T; omega) ?_
  refine IEnds.ngkSetV ((A.C.vp A.C.s : ℕ) : ℤ) (by simpa [Expr.val] using g5) (by ngk_side [g5])
    (by ngk_side [g5]) (by simp [Expr.cost]; unfold MRQAll.T; omega) ?_
  refine IEnds.mono (mrq_while_ind (lim := lim) (P := P) (d := d) (c := .lt (v 56) (v 2))
    (s := mrqBody Ad) (Q := fun σ' r' => MRQInv A σ0 r0 A.C.e σ' r')
    (J := fun i σ r => MRQInv A σ0 r0 i σ r) (μ := fun i => A.C.e - i)
    (T := fun i => (if i < A.C.e then (A.tags-A.tag i)*(A.K0 c6 c8+10) else 0) +
      ∑ j ∈ Finset.Ico i A.C.e, A.u j + 10)
    (b := fun i => A.bT c6 c8 i) (R := fun i i' => i < A.C.e ∧ i' = mrqEnd A.tag A.C.e i) hs
    A.C.s _ r0 ?_) ?_ (fun _ _ h => h)
  · refine ⟨le_rfl, hse, fun x h39 h56 h57 h58 h59 h60 h61 h62 h64 hx => ?_, by simp, by simp [Function.update_apply, g5],
      fun y hy => rfl, Set.Subset.rfl, fun s' h1 h2 => absurd h2 (by omega)⟩
    simp [Function.update_apply, h56, h57]
  · by_cases hlt : A.C.s < A.C.e
    · rw [if_pos hlt]
      simp only [MRQAll.T, Cond.cost, Expr.cost]
      have : (A.tags - A.tag A.C.s)*(A.K0 c6 c8+10) ≤ A.tags*(A.K0 c6 c8+10) :=
        Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      omega
    · rw [if_neg hlt]
      have : A.C.e = A.C.s := by omega
      simp only [MRQAll.T, Cond.cost, Expr.cost, this]
      simp

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX2Nest` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X2: nested counting loops over `Sm` blocks

`pre0 ; for io (pre ; for ii body ; post) ; post0`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ} (E : SmEnv)

theorem smIter_ρ_ne (body : List Sm) (i x : ℕ) (hx : x ≠ i) (hb : ∀ a ∈ body, a.dest ≠ some x)
    (s0 : SlSt) : ∀ k, (smIter E body i s0 k).ρ x = s0.ρ x
  | 0 => by simp [smIter, Function.update_apply, hx]
  | k+1 => by
      simp only [smIter, Function.update_apply, if_neg hx]
      rw [smRun_ρ_ne E body _ hb]; exact smIter_ρ_ne body i x hx hb s0 k

/-- The outer iteration step. -/
def osxNestStp (pre body post : List Sm) (ii nI : ℕ) (s : SlSt) : SlSt :=
  smRun E post (smIter E body ii (smRun E pre s) nI)

theorem osxNest_iends (hB : (B : ℤ) ≤ lim.word) (pre0 post0 pre body post : List Sm) (io ii : ℕ)
    (hio hii : Expr) (nO nI : ℕ) (s0 : SlSt) (r0 : Set ℤ) (hr0 : s0.r ⊆ r0)
    (hpre0 : smOk E lim P d B pre0 s0)
    (hdpre : ∀ a ∈ pre, a.dest ≠ some io) (hdpost : ∀ a ∈ post, a.dest ≠ some io)
    (hdbody : ∀ a ∈ body, a.dest ≠ some io) (hne : ii ≠ io) (hbi : ∀ a ∈ body, a.dest ≠ some ii)
    (hhiO : ∀ j ≤ nO, slRok (nikIter (osxNestStp E pre body post ii nI) io (smRun E pre0 s0) j).ρ B hio ∧
      slEv (nikIter (osxNestStp E pre body post ii nI) io (smRun E pre0 s0) j).ρ hio = nO)
    (hin : ∀ j < nO, let s := nikIter (osxNestStp E pre body post ii nI) io (smRun E pre0 s0) j
      smOk E lim P d B pre s ∧
      (∀ k ≤ nI, slRok (smIter E body ii (smRun E pre s) k).ρ B hii ∧
        slEv (smIter E body ii (smRun E pre s) k).ρ hii = nI) ∧
      (∀ k < nI, smOk E lim P d B body (smIter E body ii (smRun E pre s) k)) ∧
      smOk E lim P d B post (smIter E body ii (smRun E pre s) nI))
    (hpost0 : smOk E lim P d B post0
      (nikIter (osxNestStp E pre body post ii nI) io (smRun E pre0 s0) nO))
    (hnO : (nO : ℤ) ≤ lim.word) (hnI : (nI : ℤ) ≤ lim.word) :
    IEnds lim P d (smStmt pre0 ;; (Stmt.for io hio (smStmt pre ;; (Stmt.for ii hii (smStmt body) ;;
        smStmt post)) ;; smStmt post0)) s0.σ r0
      (smCost E pre0 s0 + (((∑ j ∈ Finset.range nO, (hio.cost +
        m3cost E pre body post ii hii nI
          (nikIter (osxNestStp E pre body post ii nI) io (smRun E pre0 s0) j) + 7)) + hio.cost + 5) +
        smCost E post0 (nikIter (osxNestStp E pre body post ii nI) io (smRun E pre0 s0) nO)))
      fun σ' r' => σ' = (smRun E post0
          (nikIter (osxNestStp E pre body post ii nI) io (smRun E pre0 s0) nO)).σ ∧
        (smRun E post0 (nikIter (osxNestStp E pre body post ii nI) io (smRun E pre0 s0) nO)).r ⊆ r' := by
  refine IEnds.seq _ (smIEnds E hB pre0 s0 r0 hr0 hpre0) ?_ (by omega)
  rintro σ1 r1 ⟨rfl, hr1⟩
  refine IEnds.seq _ (nikFor_iends (lim := lim) (P := P) (d := d) (B := B) hB io hio nO
    (smStmt pre ;; (Stmt.for ii hii (smStmt body) ;; smStmt post))
    (osxNestStp E pre body post ii nI) (fun s => m3cost E pre body post ii hii nI s)
    (smRun E pre0 s0) r1 hr1 ?_ hhiO ?_ hnO) ?_ (by omega)
  · intro s
    unfold osxNestStp
    rw [smRun_ρ_ne E post _ hdpost, smIter_ρ_ne E body ii io (Ne.symm hne) hdbody,
      smRun_ρ_ne E pre _ hdpre]
  · intro j hj r hr
    obtain ⟨h1, h2, h3, h4⟩ := hin j hj
    exact smProc3_iends E hB pre post body ii hii nI _ r hr h1 hbi h2 h3 h4 hnI
  · rintro σ2 r2 ⟨rfl, hr2⟩
    refine (smIEnds E hB post0 _ r2 hr2 hpost0).mono (by omega) ?_
    exact fun _ _ h => h

/-- The final state of a nested procedure. -/
def osxNestFin (pre0 post0 pre body post : List Sm) (io ii nI nO : ℕ) (s0 : SlSt) : SlSt :=
  smRun E post0 (nikIter (osxNestStp E pre body post ii nI) io (smRun E pre0 s0) nO)

theorem osxNest_imeets {p : ℕ} (hB : (B : ℤ) ≤ lim.word) (pre0 post0 pre body post : List Sm)
    (io ii : ℕ) (hio hii : Expr) (nO nI : ℕ) (vals : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hp : P[p]? = some (smStmt pre0 ;; (Stmt.for io hio (smStmt pre ;; (Stmt.for ii hii (smStmt body) ;;
        smStmt post)) ;; smStmt post0)))
    (hpre0 : smOk E lim P d B pre0 (m3init vals μ r0))
    (hdpre : ∀ a ∈ pre, a.dest ≠ some io) (hdpost : ∀ a ∈ post, a.dest ≠ some io)
    (hdbody : ∀ a ∈ body, a.dest ≠ some io) (hne : ii ≠ io) (hbi : ∀ a ∈ body, a.dest ≠ some ii)
    (hhiO : ∀ j ≤ nO, slRok (nikIter (osxNestStp E pre body post ii nI) io
        (smRun E pre0 (m3init vals μ r0)) j).ρ B hio ∧
      slEv (nikIter (osxNestStp E pre body post ii nI) io (smRun E pre0 (m3init vals μ r0)) j).ρ hio = nO)
    (hin : ∀ j < nO, let s := nikIter (osxNestStp E pre body post ii nI) io (smRun E pre0 (m3init vals μ r0)) j
      smOk E lim P d B pre s ∧
      (∀ k ≤ nI, slRok (smIter E body ii (smRun E pre s) k).ρ B hii ∧
        slEv (smIter E body ii (smRun E pre s) k).ρ hii = nI) ∧
      (∀ k < nI, smOk E lim P d B body (smIter E body ii (smRun E pre s) k)) ∧
      smOk E lim P d B post (smIter E body ii (smRun E pre s) nI))
    (hpost0 : smOk E lim P d B post0
      (nikIter (osxNestStp E pre body post ii nI) io (smRun E pre0 (m3init vals μ r0)) nO))
    (hnO : (nO : ℤ) ≤ lim.word) (hnI : (nI : ℤ) ≤ lim.word) :
    IMeets lim P p d (vals.map (fun z : ℕ => (z : ℤ))) μ r0
      (smCost E pre0 (m3init vals μ r0) + (((∑ j ∈ Finset.range nO, (hio.cost +
        m3cost E pre body post ii hii nI
          (nikIter (osxNestStp E pre body post ii nI) io (smRun E pre0 (m3init vals μ r0)) j) + 7)) +
        hio.cost + 5) +
        smCost E post0 (nikIter (osxNestStp E pre body post ii nI) io
          (smRun E pre0 (m3init vals μ r0)) nO)))
      fun ret μ' r' => ret = (((osxNestFin E pre0 post0 pre body post io ii nI nO
          (m3init vals μ r0)).ρ 0 : ℕ) : ℤ) ∧
        μ' = (osxNestFin E pre0 post0 pre body post io ii nI nO (m3init vals μ r0)).μ ∧
        (osxNestFin E pre0 post0 pre body post io ii nI nO (m3init vals μ r0)).r ⊆ r' := by
  refine IMeets.of_body hp ?_
  have h := osxNest_iends E hB pre0 post0 pre body post io ii hio hii nO nI (m3init vals μ r0) r0
    (Set.Subset.refl _) hpre0 hdpre hdpost hdbody hne hbi hhiO hin hpost0 hnO hnI
  rw [m3init_σ] at h
  refine h.mono le_rfl ?_
  rintro σ' r' ⟨rfl, hr⟩
  exact ⟨rfl, rfl, hr⟩

end

end
end Frontier
end APSPResearch

end

-- ported by pkg/scripts/port.py

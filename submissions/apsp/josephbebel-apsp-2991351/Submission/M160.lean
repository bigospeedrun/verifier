import Submission.M100
import Submission.M128
import Submission.M131
import Submission.M133
import Submission.M141
import Submission.M144
import Submission.M145
import Submission.M146
import Submission.M157
import Submission.M158
import Submission.M159
import Submission.M165
import Submission.M4
import Submission.M6
import Submission.M87
import Submission.M92
import Submission.M96
import Submission.M97
import Submission.M98

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `FrontierH2_Q3_MargRunP1Hdr` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: block `hdr` (the header reads), core step lemma

STATUS: `h2Q3MR_pre_done` is PROVED in `MargRunPreAh` (chain `MargRunPreA..PreAh`, `PreT*`); it depends on the
sorry-stub `h2Q3MR_copyD` (Parts) only, through `mrq_blocks`. Block files (old notes below):
* `MargRunP1Hdr`: `mrp_hdr_core` (14 loads, regs 7..20), `mrp_hdr_env` (from `H2Q3MEnv`, cost 200).
* `MargRunP2Cls`: `mrp_cls_core` (regs 21..25), `mrp_lay_core` (regs 26..30), straight-line cores.
* `MargRunP3Sum`: `mrp_sum_n` : `Σ_f n_f = sites` from the env (partition rows).
* `MargRunP4Cls`: `mrp_cls_env`: `h2q3mrCls ;; h2q3mrLayS` from env + `H2Q3MRCls` + `H2Q3MUnits`
  (cost 400; outputs regs 21..30; also `hlay`: `w+4+count*F+sites+count+8F ≤ w+Ws`).
* `MargRunP5Pow/Ite/Step/Inv/Loop/Dims/Fam`: block `dims` DONE: `mrp_dims` (MargRunP5Fam, shape in its header; cost
  `60·Σ_f h2Q3MScr n_f L + 100`; needs `hwsum : kt+Σ_f(cat·(5^n+din)+scr) ≤ space` and `5^(Σn+1) ≤ word`;
  registers 3,16,24,26,29,30 + `σ.mem = mem`; calls `A.run+2/+3/+4` at depth `d+1 < depth`).
  Also `mrp_ite31`, `mrp_ite52`, `mrp_ite45`, `mrp_pow_loop` (generic block helpers, MargRunP5Ite/Pow).
* `MargRunU1Defs..U8Units`: block `units` DONE for the CORRECTED program `mrpUnits` (MargRunU1Defs; replaces
  `h2q3mrUnits` in MargRunFmt: the `OUT` product is formed after the loop, only if no `dout = 0`, since the
  in-loop product could overflow `lim.word`). Theorem `mru_units` (MargRunU8Units; pre/post shapes in its
  header, static hypotheses `MruCfg`/`MruP` in U4Inv, clock `mruUnitsT`). Per-unit offsets `mruKt kt₀ f`,
  `mruUm um₀ f`; post gives `MruTabs` (slot table + map table) and the `dp/dq/tp/ktp` cells of `sm`.
* `setup` = four sub-lemmas, composed by the chain (shapes in each file header):
  `MargRunS3Bases` `mrs_bases` (call `bases`, o-level), `MargRunS2Bidx` `mrs_bidx` (`32 := kt₀+M[rr]`,
  `33 := 32+M[rr+1]`, call `bidx`; needs the units' contexts framed to `top = bw+count·F`), then `mru_units`
  (above), then `MargRunS1Tail` `mrs_tail` (`V = max IN OUT`, `a₁ = sc+Σscr`, `a₂ = a₁+V`, ZERO of `[a₁,a₁+2V)`).
  Not yet composed into one `setup` theorem (needs `W r := o.G.bw τ (rank⁻¹ r)` for `bidx`).
Technique: `IEnds.ngkSetV`/`ngkSetLV` + `ngk_side` (OwnersGrpKBase), loads via `ngk_ldval`/`mrp_ld_val`.
Seq of non-right-nested blocks: `IEnds.seq`.
NEXT (in order; `dims`, `units` done, `setup` pieces done, composition pending): `setup` chain; (old plan for dims: `for 40` over units, calls `A.run+2` RHO via `h2q3m3Rho_imeets`, `A.run+3`
NTAB via `h2q3m3Ntab_imeets`, inner `for 47` computes `5^n`; invariant: stores of units `< j`; values:
`m3fam_Df` gives `din = h2Q3MDin`, rho value = `m3rhoVal`), then `units` (keyTab/umap loop), `setup`
(bases, bidx, ZERO), `copys` (`h2Q3MR_copyD`), `tagblk` (agg, kron, copys), `blocks` (while over
tag blocks, `IEnds.whileSum`), `time` (`h2q3mrKT ≤ 3·Σ h2Q3SUW`, budget arithmetic), `pre` chain
(hdr; ite (s0<s1); ite (0<cols); cls/lay; dims; ite (0<IN); setup; blocks; flag).
No spec problem found so far. Addresses used by hdr/cls need `o.fr₀ ≤ lim.space`.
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
/-- The header reads of MAIN: registers `7..20`. -/
theorem mrp_hdr_core {σ : State} {r : Set ℤ}
    {r0 rd ra dsc geo count cols tags bank sites F grp pol smpT NC : ℕ}
    (hS : Std lim) (g0 : σ.loc 0 = r0)
    (m1 : σ.mem (r0+1) = rd) (m2 : σ.mem (rd+1) = ra) (m3 : σ.mem (rd+2) = dsc)
    (m4 : σ.mem (rd+3) = geo) (m5 : σ.mem (ra+5) = count) (m6 : σ.mem (ra+4) = cols)
    (m7 : σ.mem (ra+3) = tags) (m8 : σ.mem (ra+2) = bank) (m9 : σ.mem dsc = sites)
    (m10 : σ.mem geo = F) (m11 : σ.mem (r0+8) = grp) (m12 : σ.mem (r0+5) = pol)
    (m13 : σ.mem (r0+6) = smpT) (m14 : σ.mem pol = NC)
    (L1 : ((r0+1 : ℕ) : ℤ) ∈ r) (L2 : ((rd+1 : ℕ) : ℤ) ∈ r) (L3 : ((rd+2 : ℕ) : ℤ) ∈ r)
    (L4 : ((rd+3 : ℕ) : ℤ) ∈ r) (L5 : ((ra+5 : ℕ) : ℤ) ∈ r) (L6 : ((ra+4 : ℕ) : ℤ) ∈ r)
    (L7 : ((ra+3 : ℕ) : ℤ) ∈ r) (L8 : ((ra+2 : ℕ) : ℤ) ∈ r) (L9 : (dsc : ℤ) ∈ r)
    (L10 : (geo : ℤ) ∈ r) (L11 : ((r0+8 : ℕ) : ℤ) ∈ r) (L12 : ((r0+5 : ℕ) : ℤ) ∈ r)
    (L13 : ((r0+6 : ℕ) : ℤ) ∈ r) (L14 : (pol : ℤ) ∈ r)
    (s1 : r0+8 < lim.space) (s2 : rd+3 < lim.space) (s3 : ra+5 < lim.space)
    (s4 : dsc < lim.space) (s5 : geo < lim.space) (s6 : pol < lim.space) :
    IEnds lim P d h2q3mrHdr σ r 200 fun σ' r' =>
      σ'.mem = σ.mem ∧ r' = r ∧ (∀ i, (i < 7 ∨ 20 < i) → σ'.loc i = σ.loc i) ∧
      σ'.loc 7 = rd ∧ σ'.loc 8 = ra ∧ σ'.loc 9 = dsc ∧ σ'.loc 10 = geo ∧ σ'.loc 11 = count ∧
      σ'.loc 12 = cols ∧ σ'.loc 13 = tags ∧ σ'.loc 14 = bank ∧ σ'.loc 15 = sites ∧
      σ'.loc 16 = F ∧ σ'.loc 17 = grp ∧ σ'.loc 18 = pol ∧ σ'.loc 19 = smpT ∧ σ'.loc 20 = NC := by
  have hw := hS.space_le
  have hc := hS.const_le
  unfold h2q3mrHdr
  refine IEnds.ngkSetV (rd : ℤ) (by rw [ngk_ldval (A := r0) (by simp [Function.update_apply, g0])]; exact m1)
    (by ngk_side [g0]) (by ngk_side [g0, L1]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (ra : ℤ) (by rw [ngk_ldval (A := rd) (by simp [Function.update_apply])]; exact m2)
    (by ngk_side [g0]) (by ngk_side [g0, L2]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (dsc : ℤ) (by rw [ngk_ldval (A := rd) (by simp [Function.update_apply])]; exact m3)
    (by ngk_side [g0]) (by ngk_side [g0, L3]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (geo : ℤ) (by rw [ngk_ldval (A := rd) (by simp [Function.update_apply])]; exact m4)
    (by ngk_side [g0]) (by ngk_side [g0, L4]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (count : ℤ) (by rw [ngk_ldval (A := ra) (by simp [Function.update_apply])]; exact m5)
    (by ngk_side [g0]) (by ngk_side [g0, L5]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (cols : ℤ) (by rw [ngk_ldval (A := ra) (by simp [Function.update_apply])]; exact m6)
    (by ngk_side [g0]) (by ngk_side [g0, L6]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (tags : ℤ) (by rw [ngk_ldval (A := ra) (by simp [Function.update_apply])]; exact m7)
    (by ngk_side [g0]) (by ngk_side [g0, L7]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (bank : ℤ) (by rw [ngk_ldval (A := ra) (by simp [Function.update_apply])]; exact m8)
    (by ngk_side [g0]) (by ngk_side [g0, L8]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (sites : ℤ) (by rw [ngk_ldval0 (x := 9) (A := dsc) (by simp [Function.update_apply])]; exact m9)
    (by ngk_side [g0]) (by ngk_side [g0, L9]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (F : ℤ) (by rw [ngk_ldval0 (x := 10) (A := geo) (by simp [Function.update_apply])]; exact m10)
    (by ngk_side [g0]) (by ngk_side [g0, L10]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (grp : ℤ) (by rw [ngk_ldval (A := r0) (by simp [Function.update_apply, g0])]; exact m11)
    (by ngk_side [g0]) (by ngk_side [g0, L11]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (pol : ℤ) (by rw [ngk_ldval (A := r0) (by simp [Function.update_apply, g0])]; exact m12)
    (by ngk_side [g0]) (by ngk_side [g0, L12]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (smpT : ℤ) (by rw [ngk_ldval (A := r0) (by simp [Function.update_apply, g0])]; exact m13)
    (by ngk_side [g0]) (by ngk_side [g0, L13]) (by ngk_side []) ?_
  refine IEnds.ngkSetLV (NC : ℤ) (by rw [ngk_ldval0 (x := 18) (A := pol) (by simp [Function.update_apply])]; exact m14)
    (by ngk_side [g0]) (by ngk_side [g0, L14]) (by ngk_side []) ?_
  refine ⟨rfl, rfl, fun i hi => ?_, ?_⟩
  · simp only [Function.update_apply]
    rcases hi with hi | hi <;> simp [show i ≠ 7 by omega, show i ≠ 8 by omega, show i ≠ 9 by omega, show i ≠ 10 by omega, show i ≠ 11 by omega, show i ≠ 12 by omega, show i ≠ 13 by omega, show i ≠ 14 by omega, show i ≠ 15 by omega, show i ≠ 16 by omega, show i ≠ 17 by omega, show i ≠ 18 by omega, show i ≠ 19 by omega, show i ≠ 20 by omega]
  · simp [Function.update_apply]

section Env

variable (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)

set_option maxHeartbeats 4000000 in
/-- `hdr` from the environment: registers `7..20` hold the header values. -/
theorem mrp_hdr_env {lim : Limits} {P : Program} {d : ℕ} {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (hE : H2Q3MEnv C Q Nb M ε ps lim o mem live) (hS : Std lim) (hfr : o.fr₀ ≤ lim.space)
    {σ : State} (hσm : σ.mem = mem) (g0 : σ.loc 0 = o.r₀) :
    IEnds lim P d h2q3mrHdr σ live 200 fun σ' r' =>
      σ'.mem = mem ∧ r' = live ∧ (∀ i, (i < 7 ∨ 20 < i) → σ'.loc i = σ.loc i) ∧
      σ'.loc 7 = o.rd ∧ σ'.loc 11 = o.D.count ∧ σ'.loc 12 = o.D.cols ∧ σ'.loc 13 = o.D.tags ∧
      σ'.loc 14 = o.D.bank ∧ σ'.loc 15 = h2QSites x hp ∧ σ'.loc 16 = o.F ∧ σ'.loc 17 = o.grp ∧
      σ'.loc 18 = o.pol ∧ σ'.loc 19 = o.smpT ∧ σ'.loc 20 = o.NC := by
  obtain ⟨hn, source, plan, bb, hb, hrec⟩ := hE
  obtain ⟨hseg0, hd11, hf11, hbase, hpol, -⟩ := hrec
  obtain ⟨hfrd, hDict, -⟩ := hbase
  obtain ⟨hF0, hDN0, hgcap, -, -⟩ := hDict
  obtain ⟨ra, fra, dsc, geo, e, hsegr, hdr4, hfra, hf4, hDA, hDN, hGM⟩ := hDN0
  unfold H2ADictAt at hDA
  obtain ⟨ctx, hsegA, hdA, -, -, hrb, hbk, -⟩ := hDA
  obtain ⟨nG, st, ct, eG, c6, c7, c8, c9, hd9, hf9, hmono, hs, hc, hst, hsd, hct, hcd, hnG⟩ :=
    m2_dn_unpack o.D e mem live dsc o.rd hDN
  obtain ⟨pT, c10, c11, hd7, hf7, -⟩ := m2_gm_unpack o.G e mem live geo o.rd hGM
  obtain ⟨polTab, entTab, hsegP, hdP, hfP, -⟩ := hpol
  have c1 : mem (o.r₀+1) = (o.rd : ℤ) := by simpa using hseg0 1 (by simp)
  have c2 : mem (o.rd+1) = (ra : ℤ) := by simpa using hsegr 1 (by simp)
  have c3 : mem (o.rd+2) = (dsc : ℤ) := by simpa using hsegr 2 (by simp)
  have c4 : mem (o.rd+3) = (geo : ℤ) := by simpa using hsegr 3 (by simp)
  have c5 : mem (ra+5) = (o.D.count : ℤ) := by simpa using hsegA 5 (by simp)
  have c5a : mem (ra+4) = (o.D.cols : ℤ) := by simpa using hsegA 4 (by simp)
  have c5b : mem (ra+3) = (o.D.tags : ℤ) := by simpa using hsegA 3 (by simp)
  have c5c : mem (ra+2) = (o.D.bank : ℤ) := by simpa using hsegA 2 (by simp)
  have c12 : mem (o.r₀+8) = (o.grp : ℤ) := by simpa using hseg0 8 (by simp)
  have c13 : mem (o.r₀+5) = (o.pol : ℤ) := by simpa using hseg0 5 (by simp)
  have c14 : mem (o.r₀+6) = (o.smpT : ℤ) := by simpa using hseg0 6 (by simp)
  have c15 : mem o.pol = (o.NC : ℤ) := by simpa using hsegP 0 (by simp)
  have d1 := m2_dense_mem hd11 (i := 1) (by norm_num)
  have d5 := m2_dense_mem hd11 (i := 5) (by norm_num)
  have d6 := m2_dense_mem hd11 (i := 6) (by norm_num)
  have d8 := m2_dense_mem hd11 (i := 8) (by norm_num)
  have h1 := m2_dense_mem hdr4 (i := 1) (by norm_num)
  have h2 := m2_dense_mem hdr4 (i := 2) (by norm_num)
  have h3 := m2_dense_mem hdr4 (i := 3) (by norm_num)
  have a5 := m2_dense_mem hdA (i := 5) (by norm_num)
  have a4 := m2_dense_mem hdA (i := 4) (by norm_num)
  have a3 := m2_dense_mem hdA (i := 3) (by norm_num)
  have a2 := m2_dense_mem hdA (i := 2) (by norm_num)
  have e9 := m2_dense_mem hd9 (i := 0) (by norm_num)
  have e7 := m2_dense_mem hd7 (i := 0) (by norm_num)
  have p0 := m2_dense_mem hdP (i := 0) (by norm_num)
  simp only [add_zero] at e9 e7 p0
  have hsp := hS.space_le
  refine (mrp_hdr_core (σ := σ) (r := live) (d := d) (P := P) hS g0 (by rw [hσm]; exact c1)
    (by rw [hσm]; exact c2) (by rw [hσm]; exact c3) (by rw [hσm]; exact c4) (by rw [hσm]; exact c5)
    (by rw [hσm]; exact c5a) (by rw [hσm]; exact c5b) (by rw [hσm]; exact c5c)
    (by rw [hσm]; exact c6) (by rw [hσm]; exact c10) (by rw [hσm]; exact c12)
    (by rw [hσm]; exact c13) (by rw [hσm]; exact c14) (by rw [hσm]; exact c15)
    d1 h1 h2 h3 a5 a4 a3 a2 e9 e7 d8 d5 d6 p0
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).mono le_rfl ?_
  rintro σ' r' ⟨hm, hr, hl, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20⟩
  exact ⟨by rw [hm, hσm], hr, hl, l7, l11, l12, l13, l14, by simpa using l15, l16, l17, l18, l19, l20⟩

end Env

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunP2Cls` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: blocks `cls` and `lay` (core step lemma)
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

/-- Value of a load whose address expression evaluates to `a`. -/
theorem mrp_ld_val {σ : State} {e : Expr} {a : ℕ} (h : e.val σ = (a : ℤ)) :
    (M e).val σ = σ.mem a := by
  simp only [Expr.val, h, Int.toNat_natCast]

set_option maxHeartbeats 4000000 in
/-- CLS: registers `21..25`. -/
theorem mrp_cls_core {σ : State} {r : Set ℤ}
    {s₀ us F grp smpT NC dp τ code L : ℕ}
    (hS : Std lim) (g1 : σ.loc 1 = s₀) (g3 : σ.loc 3 = us)
    (g16 : σ.loc 16 = F) (g17 : σ.loc 17 = grp)
    (g19 : σ.loc 19 = smpT) (g20 : σ.loc 20 = NC)
    (m1 : σ.mem (grp+5*s₀+3) = dp) (m2 : σ.mem dp = τ) (m3 : σ.mem (dp+1) = code)
    (m4 : σ.mem (us+2) = L)
    (L1 : ((grp+5*s₀+3 : ℕ) : ℤ) ∈ r) (L2 : (dp : ℤ) ∈ r) (L3 : ((dp+1 : ℕ) : ℤ) ∈ r)
    (L4 : ((us+2 : ℕ) : ℤ) ∈ r)
    (s1 : grp+5*s₀+3 < lim.space) (s2 : dp+1 < lim.space) (s3 : us+2 < lim.space)
    (hsb : smpT+(τ*NC+code)*F ≤ lim.space) (hF1 : 1 ≤ F) :
    IEnds lim P d h2q3mrCls σ r 200 fun σ' r' =>
      σ'.mem = σ.mem ∧ r' = r ∧ (∀ i, (i < 21 ∨ 25 < i) → σ'.loc i = σ.loc i) ∧
      σ'.loc 21 = dp ∧ σ'.loc 22 = τ ∧ σ'.loc 23 = code ∧ σ'.loc 24 = L ∧
      σ'.loc 25 = ((smpT+(τ*NC+code)*F : ℕ) : ℤ) := by
  have hw := hS.space_le
  have hc := hS.const_le
  unfold h2q3mrCls
  refine IEnds.ngkSetV (dp : ℤ) (by
      rw [mrp_ld_val (a := grp+5*s₀+3) (by simp [Expr.val, Op.eval, g17, g1])]; exact m1)
    (by ngk_side [g1, g17]) (by ngk_side [g1, g17, L1]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (τ : ℤ) (by rw [ngk_ldval0 (x := 21) (A := dp) (by simp [Function.update_apply])]; exact m2)
    (by ngk_side []) (by ngk_side [L2]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (code : ℤ) (by rw [ngk_ldval (x := 21) (A := dp) (by simp [Function.update_apply])]; exact m3)
    (by ngk_side []) (by ngk_side [L3]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (L : ℤ) (by
      rw [mrp_ld_val (a := us+2) (by simp [Expr.val, Op.eval, Function.update_apply, g3])]; exact m4)
    (by ngk_side [g3]) (by ngk_side [g3, L4]) (by ngk_side []) ?_
  have e25 : (v 19 +' (v 22 *' v 20 +' v 23) *' v 16 : Expr).val
      ({ σ with loc := Function.update (Function.update (Function.update (Function.update σ.loc 21 (dp:ℤ)) 22 (τ:ℤ)) 23 (code:ℤ)) 24 (L:ℤ) } : State) = ((smpT+(τ*NC+code)*F : ℕ) : ℤ) := by
    simp [Expr.val, Op.eval, Function.update_apply, g19, g20, g16]
  refine IEnds.ngkSetLV (((smpT+(τ*NC+code)*F : ℕ)) : ℤ) e25 ?_ ?_ ?_ ?_
  · have n1 : τ*NC+code ≤ (τ*NC+code)*F := Nat.le_mul_of_pos_right _ hF1
    have n2 : τ*NC ≤ τ*NC+code := Nat.le_add_right _ _
    have n3 : (τ*NC+code)*F ≤ smpT+(τ*NC+code)*F := Nat.le_add_left _ _
    have q1 : ((τ*NC : ℕ) : ℤ) ≤ lim.word := by omega
    have q2 : ((τ*NC+code : ℕ) : ℤ) ≤ lim.word := by omega
    have q3 : (((τ*NC+code)*F : ℕ) : ℤ) ≤ lim.word := by omega
    have q4 : ((smpT+(τ*NC+code)*F : ℕ) : ℤ) ≤ lim.word := by omega
    simp only [Nat.cast_mul, Nat.cast_add] at q1 q2 q3 q4
    simp [Expr.Safe, Expr.val, Op.eval, Function.update_apply, g19, g20, g16, abs_le, -abs_mul]
    have a1 : (0:ℤ) ≤ (τ:ℤ)*NC := by positivity
    have a2 : (0:ℤ) ≤ (τ:ℤ)*NC+code := by positivity
    have a3 : (0:ℤ) ≤ ((τ:ℤ)*NC+code)*F := by positivity
    have a4 : (0:ℤ) ≤ (smpT:ℤ)+((τ:ℤ)*NC+code)*F := by positivity
    refine ⟨⟨⟨⟨?_, q1⟩, ?_, q2⟩, ?_, q3⟩, ?_, q4⟩ <;> linarith
  · simp [OracleNativeExpressionReads, Function.update_apply]
  · simp [Expr.cost]
  · refine ⟨rfl, rfl, fun i hi => ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp [Function.update_apply]
    rcases hi with hi | hi <;> simp [show i ≠ 21 by omega, show i ≠ 22 by omega, show i ≠ 23 by omega, show i ≠ 24 by omega, show i ≠ 25 by omega]

set_option maxHeartbeats 4000000 in
/-- LAY: registers `26..30`. -/
theorem mrp_lay_core {σ : State} {r : Set ℤ} {w count sites F : ℕ}
    (hS : Std lim) (g6 : σ.loc 6 = w) (g11 : σ.loc 11 = count) (g15 : σ.loc 15 = sites)
    (g16 : σ.loc 16 = F) (hlay : w+4+count*F+sites+count+8*F ≤ lim.space) :
    IEnds lim P d h2q3mrLayS σ r 200 fun σ' r' =>
      σ'.mem = σ.mem ∧ r' = r ∧ (∀ i, (i < 26 ∨ 30 < i) → σ'.loc i = σ.loc i) ∧
      σ'.loc 26 = w ∧ σ'.loc 27 = ((w+4 : ℕ) : ℤ) ∧
      σ'.loc 28 = ((w+4+count*F+sites : ℕ) : ℤ) ∧ σ'.loc 29 = ((w+4+count*F+sites+count : ℕ) : ℤ) ∧
      σ'.loc 30 = ((w+4+count*F+sites+count+8*F : ℕ) : ℤ) := by
  have hw := hS.space_le
  have hc := hS.const_le
  have q1 : ((w+4 : ℕ) : ℤ) ≤ lim.word := by omega
  have q2 : ((w+4+count*F : ℕ) : ℤ) ≤ lim.word := by omega
  have q3 : ((count*F : ℕ) : ℤ) ≤ lim.word := by omega
  have q4 : ((w+4+count*F+sites : ℕ) : ℤ) ≤ lim.word := by omega
  have q5 : ((w+4+count*F+sites+count : ℕ) : ℤ) ≤ lim.word := by omega
  have q6 : ((8*F : ℕ) : ℤ) ≤ lim.word := by omega
  have q7 : ((w+4+count*F+sites+count+8*F : ℕ) : ℤ) ≤ lim.word := by omega
  have q0 : (w : ℤ) ≤ lim.word := by omega
  push_cast at q1 q2 q3 q4 q5 q6 q7
  have a1 : (0:ℤ) ≤ (count:ℤ)*F := by positivity
  have n1 : (0:ℤ) ≤ w := by positivity
  have n2 : (0:ℤ) ≤ sites := by positivity
  have n3 : (0:ℤ) ≤ count := by positivity
  have n4 : (0:ℤ) ≤ F := by positivity
  unfold h2q3mrLayS
  refine IEnds.ngkSetV (w : ℤ) (by simp [Expr.val, g6]) (by ngk_side []) (by ngk_side []) (by ngk_side []) ?_
  refine IEnds.ngkSetV ((w+4 : ℕ) : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply, g6])
    (by simp [Expr.Safe, Expr.val, Op.eval, Function.update_apply, g6, abs_le]; (repeat' apply And.intro) <;> linarith)
    (by ngk_side []) (by ngk_side []) ?_
  refine IEnds.ngkSetV ((w+4+count*F+sites : ℕ) : ℤ)
    (by simp [Expr.val, Op.eval, Function.update_apply, g6, g11, g15, g16] <;> ring)
    (by simp [Expr.Safe, Expr.val, Op.eval, Function.update_apply, g6, g11, g15, g16, abs_le, -abs_mul]
        (repeat' apply And.intro) <;> linarith)
    (by ngk_side []) (by ngk_side []) ?_
  refine IEnds.ngkSetV ((w+4+count*F+sites+count : ℕ) : ℤ)
    (by simp [Expr.val, Op.eval, Function.update_apply, g11] <;> ring)
    (by simp [Expr.Safe, Expr.val, Op.eval, Function.update_apply, g11, abs_le]
        (repeat' apply And.intro) <;> linarith)
    (by ngk_side []) (by ngk_side []) ?_
  refine IEnds.ngkSetLV ((w+4+count*F+sites+count+8*F : ℕ) : ℤ)
    (by simp [Expr.val, Op.eval, Function.update_apply, g16] <;> ring)
    (by simp [Expr.Safe, Expr.val, Op.eval, Function.update_apply, g16, abs_le]
        (repeat' apply And.intro) <;> linarith)
    (by ngk_side []) (by ngk_side []) ?_
  refine ⟨rfl, rfl, fun i hi => ?_, ?_⟩
  · simp [Function.update_apply]
    rcases hi with hi | hi <;> simp [show i ≠ 26 by omega, show i ≠ 27 by omega, show i ≠ 28 by omega, show i ≠ 29 by omega, show i ≠ 30 by omega]
  · simp [Function.update_apply]

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunP3Sum` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: `Σ_f n_f = sites` from the environment
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The unit sites of the rows partition the sites. -/
theorem mrp_unitSites_sum (nI F : ℕ) (row : ℕ → ℤ) (h : ∀ i < nI, ∃ f : Fin F, row i = (f.val : ℤ)) :
    ∑ f : Fin F, (h2MUnitSites nI row f.val).length = nI := by
  classical
  have e : ∀ f : Fin F, (h2MUnitSites nI row f.val).length =
      ((Finset.range nI).filter fun i => row i = (f.val : ℤ)).card := by
    intro f
    simp only [h2MUnitSites]
    rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
    congr 1
    ext i; simp
  simp only [e]
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have : ∀ i ∈ Finset.range nI, ∑ f : Fin F, (if row i = (f.val : ℤ) then 1 else 0) = 1 := by
    intro i hi
    obtain ⟨f, hf⟩ := h i (Finset.mem_range.mp hi)
    rw [Finset.sum_eq_single f]
    · simp [hf]
    · intro g _ hg
      rw [hf]
      have : (f.val : ℤ) ≠ g.val := fun hh => hg (Fin.ext (by exact_mod_cast hh.symm))
      simp [this]
    · simp
  rw [Finset.sum_congr rfl this]
  simp

section Env

variable (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)

/-- `Σ_f n_f = sites` (the units of a partition row partition the sites). -/
theorem mrp_sum_n {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (hE : H2Q3MEnv C Q Nb M ε ps lim o mem live) (τ : Fin o.T) :
    ∑ f, ((o.G.fam τ).U f).n = h2QSites x hp := by
  obtain ⟨hn, source, plan, bb, hb, hrec⟩ := hE
  obtain ⟨-, -, -, hbase, -⟩ := hrec
  obtain ⟨-, hDict, -⟩ := hbase
  obtain ⟨-, hDN0, -⟩ := hDict
  obtain ⟨ra, fra, dsc, geo, e, hsegr, hdr4, hfra, hf4, hDA, hDN, hGM⟩ := hDN0
  obtain ⟨pT, c10, c11, hd7, hf7, hpart, -, -, hunit⟩ := m2_gm_unpack o.G e mem live geo o.rd hGM
  have := mrp_unitSites_sum (h2QSites x hp) o.F (fun i => mem (pT+τ.val*h2QSites x hp+i))
    (fun i hi => by simpa using hpart τ ⟨i, hi⟩)
  rw [← this]
  exact Finset.sum_congr rfl fun f _ => (hunit τ f).1.symm

end Env

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunP4Cls` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: blocks `cls`, `lay` from the environment
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)

/-- The sample-table address of a class is below the table end. -/
theorem mrp_smp_bound (τ code NC T F : ℕ) (hτ : τ < T) (hc : code < NC) :
    (τ*NC+code)*F+F ≤ T*NC*F := by
  have h1 : τ*NC+code+1 ≤ T*NC := by
    have : (τ+1)*NC ≤ T*NC := Nat.mul_le_mul_right _ hτ
    nlinarith
  calc (τ*NC+code)*F+F = (τ*NC+code+1)*F := by ring
    _ ≤ T*NC*F := Nat.mul_le_mul_right _ h1

set_option maxHeartbeats 4000000 in
/-- CLS and LAY from the environment. -/
theorem mrp_cls_env {lim : Limits} {P : Program} {d : ℕ} {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (τ : Fin o.T) (cl : (o.G.fam τ).Cls) (s₀ s₁ us top w : ℕ)
    (hE : H2Q3MEnv C Q Nb M ε ps lim o mem live) (hS : Std lim) (hfr : o.fr₀ ≤ lim.space)
    (hC : H2Q3MRCls o τ cl mem s₀ s₁) (hU : H2Q3MUnits (o.G.fam τ) (selPolicy C (o.sel τ)) cl mem live us top)
    (hs01 : s₀ < s₁) (htop : top ≤ lim.space)
    (hws : w+h2Q3MWs (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl o.D.count ≤ lim.space)
    {σ : State} (hσm : σ.mem = mem) (g1 : σ.loc 1 = s₀) (g3 : σ.loc 3 = us) (g6 : σ.loc 6 = w)
    (g11 : σ.loc 11 = o.D.count) (g15 : σ.loc 15 = h2QSites x hp) (g16 : σ.loc 16 = o.F)
    (g17 : σ.loc 17 = o.grp) (g19 : σ.loc 19 = o.smpT) (g20 : σ.loc 20 = o.NC) :
    IEnds lim P d (h2q3mrCls ;; h2q3mrLayS) σ live 400 fun σ' r' =>
      σ'.mem = mem ∧ r' = live ∧ (∀ i, (i < 21 ∨ 30 < i) → σ'.loc i = σ.loc i) ∧
      (∀ s : Fin o.ng, s.val = s₀ → σ'.loc 21 = o.descPtr s) ∧ σ'.loc 22 = τ.val ∧
      σ'.loc 23 = h2Q3ClsCode (o.G.fam τ) cl ∧ σ'.loc 24 = o.L ∧
      σ'.loc 25 = ((o.smpT+(τ.val*o.NC+h2Q3ClsCode (o.G.fam τ) cl)*o.F : ℕ) : ℤ) ∧
      σ'.loc 26 = w ∧ σ'.loc 27 = ((w+4 : ℕ) : ℤ) ∧
      σ'.loc 28 = ((w+4+o.D.count*o.F+h2QSites x hp : ℕ) : ℤ) ∧
      σ'.loc 29 = ((w+4+o.D.count*o.F+h2QSites x hp+o.D.count : ℕ) : ℤ) ∧
      σ'.loc 30 = ((w+4+o.D.count*o.F+h2QSites x hp+o.D.count+8*o.F : ℕ) : ℤ) := by
  have hsum := mrp_sum_n C Q Nb M ε ps o mem live hE τ
  obtain ⟨hv, h01, h1n, hdesc⟩ := hC
  have hsng : s₀ < o.ng := by omega
  set s : Fin o.ng := ⟨s₀, hsng⟩ with hsdef
  obtain ⟨hn, source, plan, bb, hb, hrec⟩ := hE
  obtain ⟨hseg0, hd11, hf11, hbase, hpolAt, -, hsmpAt, -, hR, hNC⟩ := hrec
  obtain ⟨hfrd, hDict, hLn, -⟩ := hbase
  obtain ⟨hF0, -⟩ := hDict
  obtain ⟨-, hgf, hgd, -, -, -, -, hrecs, -⟩ := hR
  obtain ⟨polTab, entTab, hsegP, hdP, hfP, hNCle, -⟩ := hpolAt
  obtain ⟨hsmf, -, -⟩ := hsmpAt
  have hs0 : s₀ ≤ s.val := le_rfl
  have hs1 : s.val < s₁ := hs01
  have hcode : h2Q3ClsCode (o.G.fam τ) cl < o.NC := by
    have := h2q3s7c_clsCode_lt (o.G.fam τ) cl
    rw [hNC]
    have e1 := (hLn τ).1
    have e2 := (hLn τ).2
    rw [e1, e2] at this
    exact this
  have hsp3 : o.r₀+11 ≤ lim.space := by omega
  have m1 : mem (o.grp+5*s₀+3) = (o.descPtr s : ℤ) := by
    have := (hrecs s).1 3 (by simp)
    simpa using this
  have m2 := (hdesc s hs0 hs1).1
  have m3 := (hdesc s hs0 hs1).2
  obtain ⟨hctx, -⟩ := hU ⟨0, hF0⟩
  obtain ⟨catJ, catL, hcseg, hcin, -⟩ := hctx
  have m4 : mem (us+2) = (o.L : ℤ) := by
    have := hcseg 2 (by simp [h2Q3SCtxWords])
    simp only [h2Q3SCtxWords] at this
    simpa [(o.G.fam τ).hL, (hLn τ).1] using this
  have L1 : ((o.grp+5*s₀+3 : ℕ) : ℤ) ∈ live := by
    have hh : 5*s₀+3 < 5*o.ng := by omega
    have h := m2_dense_mem hgd (i := 5*s₀+3) hh
    simpa [add_assoc] using h
  have hd : oracleLightDenseSpan live (o.descPtr s) (2+2*o.F) := by
    have := (hrecs s).2.2.1
    exact_mod_cast this
  have L2 : ((o.descPtr s : ℕ) : ℤ) ∈ live := by
    simpa using m2_dense_mem hd (i := 0) (show 0 < 2+2*o.F by omega)
  have L3 : ((o.descPtr s+1 : ℕ) : ℤ) ∈ live := m2_dense_mem hd (i := 1) (show 1 < 2+2*o.F by omega)
  have L4 : ((us+2 : ℕ) : ℤ) ∈ live := by
    have h := m2_dense_mem (a := us+0*h2Q3SCtxW (o.G.fam τ).L) (l := h2Q3SCtxW ((o.G.fam τ).U ⟨0, hF0⟩).L)
      (by simpa using hcin.2.2) (i := 2) (by simp only [h2Q3SCtxW]; omega)
    simpa using h
  have s1 : o.grp+5*s₀+3 < lim.space := by have := hgf; omega
  have s2 : o.descPtr s+1 < lim.space := by have := (hrecs s).2.1; omega
  have s3 : us+2 < lim.space := by
    have := hcin.2.1
    simp only [Nat.zero_mul, Nat.add_zero] at this
    simp only [h2Q3SCtxW] at this
    have := (hcin.1)
    omega
  have hTn : τ.val < o.T := τ.isLt
  have hsb0 := mrp_smp_bound τ.val (h2Q3ClsCode (o.G.fam τ) cl) o.NC o.T o.F τ.isLt hcode
  have hsb : o.smpT+(τ.val*o.NC+h2Q3ClsCode (o.G.fam τ) cl)*o.F ≤ lim.space := by
    have : o.smpT+o.T*o.NC*o.F ≤ o.r₀ := hsmf
    omega
  have hF1 : 1 ≤ o.F := hF0
  have hlay : w+4+o.D.count*o.F+h2QSites x hp+o.D.count+8*o.F ≤ lim.space := by
    refine le_trans ?_ hws
    simp only [h2Q3MWs]
    rw [← hsum]
    have h8 : 8*o.F ≤ ∑ f, (h2Q3SCtxW (o.G.fam τ).L+(((o.G.fam τ).U f).n+((o.G.fam τ).U f).L+8)+8+
        (((o.G.fam τ).U f).catalog ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f).j).length*
          (5^((o.G.fam τ).U f).n+h2Q3MDin (o.G.fam τ) cl f)+
        h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L) := by
      calc 8*o.F = ∑ f : Fin o.F, 8 := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun f _ => by omega
    have e : o.D.count*(o.F+1) = o.D.count*o.F+o.D.count := by ring
    omega
  have hcls := mrp_cls_core (σ := σ) (r := live) (d := d) (P := P) hS g1 g3 g16 g17 g19 g20
    (by rw [hσm]; exact m1) (by rw [hσm]; exact m2) (by rw [hσm]; exact m3) (by rw [hσm]; exact m4)
    L1 L2 L3 L4 s1 s2 s3 hsb hF1
  refine IEnds.seq 200 hcls ?_ (by omega)
  rintro σ1 r1 ⟨hm1, hr1, hl1, l21, l22, l23, l24, l25⟩
  subst hr1
  refine (mrp_lay_core (σ := σ1) (r := r1) (d := d) (P := P) hS (by rw [hl1 6 (by omega)]; exact g6)
    (by rw [hl1 11 (by omega)]; exact g11) (by rw [hl1 15 (by omega)]; exact g15)
    (by rw [hl1 16 (by omega)]; exact g16) hlay).mono (by omega) ?_
  rintro σ2 r2 ⟨hm2, hr2, hl2, l26, l27, l28, l29, l30⟩
  refine ⟨by rw [hm2, hm1, hσm], hr2, fun i hi => ?_, fun s' hs' => ?_, ?_, ?_, ?_, ?_, l26, l27, l28, l29, l30⟩
  · rw [hl2 i (by omega), hl1 i (by omega)]
  · have : s' = s := Fin.ext (by simpa using hs')
    subst this
    rw [hl2 21 (by omega), l21]
  · rw [hl2 22 (by omega), l22]
  · rw [hl2 23 (by omega), l23]
  · rw [hl2 24 (by omega), l24]
  · rw [hl2 25 (by omega), l25]



end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunP5Pow` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: block `dims`, the `5^n` loop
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

/-- The loop `for 47 (n) { 46 := 46·5 }` leaves `5^n` in register 46. -/
theorem mrp_pow_loop {σ : State} {r : Set ℤ} {n : ℕ} (hS : Std lim)
    (g42 : σ.loc 42 = n) (g46 : σ.loc 46 = 1) (hw : ((5^n : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 47 (v 42) (.set 46 (v 46 *' k 5))) σ r (20*n+20) fun σ' r' =>
      σ' = ⟨Function.update (Function.update σ.loc 46 ((5^n : ℕ) : ℤ)) 47 (n : ℤ), σ.mem⟩ ∧ r' = r := by
  have hc := hS.const_le
  refine IEnds.for (fun j σ' r' => σ'.loc 46 = ((5^j : ℕ) : ℤ) ∧ σ'.mem = σ.mem ∧ r' = r ∧
      σ'.loc 42 = n ∧ ∀ i, i ≠ 46 → i ≠ 47 → σ'.loc i = σ.loc i) n 5 ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨by simp [Function.update_apply, g46], rfl, rfl, by simp [Function.update_apply, g42], ?_⟩
    intro i h1 h2; simp only [Function.update_apply]
    split_ifs <;> first | omega | rfl
  · rintro j σ1 r1 hj hl ⟨h46, hm, hr, h42, hrest⟩
    have h5 : 5^(j+1) ≤ 5^n := Nat.pow_le_pow_right (by norm_num) hj
    have h5' : ((5^(j+1) : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h5) hw
    refine IEnds.ngkSetLV (((5^(j+1) : ℕ) : ℤ)) ?_ ?_ ?_ (by simp [Expr.cost]) ?_
    · simp [Expr.val, Op.eval, h46, pow_succ]
    · simp [Expr.Safe, Expr.val, Op.eval, h46, abs_le, pow_succ] at h5' ⊢
      refine ⟨?_, ?_⟩ <;> first | nlinarith | omega
    · exact reads_reg (by simp [oracleNativeRegisterExpr])
    · refine ⟨hl, ?_, hm, hr, ?_, ?_⟩
      · simp [Function.update_apply]
      · simp [Function.update_apply, h42]
      · intro i h1 h2
        simp only [Function.update_apply]
        split_ifs <;> first | omega | exact hrest i h1 h2
  · rintro σ1 r1 hl ⟨h46, hm, hr, h42, hrest⟩
    refine ⟨?_, hr⟩
    rcases σ1 with ⟨l1, m1⟩
    simp only at hm hl h46 hrest
    subst hm
    congr 1
    funext i
    by_cases h1 : i = 47
    · subst h1; simp [hl]
    · by_cases h2 : i = 46
      · subst h2; simp [h46]
      · simp [Function.update_apply, h1, h2, hrest i h2 h1]
  · rintro j σ1 r1 hj hl ⟨h46, hm, hr, h42, hrest⟩
    refine ⟨?_, ?_, reads_reg (by simp [oracleNativeRegisterExpr])⟩
    · simp [Expr.Safe, h42, abs_le]
    · simp [Expr.val, h42]
  · have : n < 5^n := Nat.lt_pow_self (by norm_num)
    exact le_trans (by exact_mod_cast this.le) hw
  · simp [Expr.cost]; omega

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunP5Ite` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: block `dims`, the two conditionals of a round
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

/-- The load of `din` from the `NTAB` table. -/
theorem mrp_ite45 {σ : State} {r : Set ℤ} {T n mm kt : ℕ} (hS : Std lim)
    (g42 : σ.loc 42 = n) (g44 : σ.loc 44 = mm) (g30 : σ.loc 30 = kt) (g45 : σ.loc 45 = 0)
    (hmm : mm ≤ n+1) (hsp : kt+m3ntSize n ≤ lim.space)
    (hmem : mm ≤ n → σ.mem (kt+(n*(n+2)+(mm+1))) = ((m3Nq n (mm+1) : ℕ) : ℤ))
    (hlive : mm ≤ n → ((kt+(n*(n+2)+(mm+1)) : ℕ) : ℤ) ∈ r) (hT : 60 ≤ T) :
    IEnds lim P d (.ite (.lt (v 44) (v 42 +' k 1))
        (.set 45 (M (v 30 +' v 42 *' (v 42 +' k 2) +' v 44 +' k 1))) .skip) σ r T fun σ' r' =>
      σ' = ⟨Function.update σ.loc 45 (((if mm ≤ n then m3Nq n (mm+1) else 0 : ℕ)) : ℤ), σ.mem⟩ ∧
        r' = r := by
  have hspw := hS.space_le
  have hc100 := hS.const_le
  have hsz : m3ntSize n = (n+1)*(n+2)+1 := rfl
  have hnn : n*(n+2) + (n+2) = (n+1)*(n+2) := by ring
  have hsp' : kt+((n+1)*(n+2)+1) ≤ lim.space := by rw [← hsz]; exact hsp
  have hn1 : n+1 ≤ (n+1)*(n+2) := Nat.le_mul_of_pos_right _ (by omega)
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, g42, g44, abs_le]; omega)
    (condReads_reg (a := v 44) (b := v 42 +' k 1) (by simp [oracleNativeRegisterExpr])
      (by simp [oracleNativeRegisterExpr])).1 ?_ ?_ (by simp [Cond.cost, Expr.cost]; omega)
  · intro hc
    have hc' : mm ≤ n := by simp [Cond.Holds, Expr.val, Op.eval, g42, g44] at hc; omega
    have hv : (M (v 30 +' v 42 *' (v 42 +' k 2) +' v 44 +' k 1)).val σ =
        ((m3Nq n (mm+1) : ℕ) : ℤ) := by
      rw [← hmem hc']
      simp only [Expr.val, Op.eval, g42, g44, g30]
      have key : ∀ x : ℤ, x = ((kt+(n*(n+2)+(mm+1)):ℕ):ℤ) →
          σ.mem x.toNat = σ.mem (kt+(n*(n+2)+(mm+1))) := by
        rintro x rfl; rw [Int.toNat_natCast]
      exact key _ (by push_cast; ring)
    refine IEnds.ngkSetLV _ hv ?_ ?_ (by simp [Expr.cost]; omega) ⟨?_, rfl⟩
    · simp [Expr.Safe, Expr.val, Op.eval, Limits.Addr, abs_le, -abs_mul, g42, g44, g30]
      have e1 : ((n:ℤ) * ((n:ℤ)+2)) = ((n*(n+2) : ℕ):ℤ) := by push_cast; ring
      omega
    · have := hlive hc'
      simp [OracleNativeExpressionReads, Expr.val, Op.eval, g42, g44, g30]
      convert this using 1
      push_cast; ring
    · simp [hc']
  · intro hc
    have hc' : ¬ mm ≤ n := by simp [Cond.Holds, Expr.val, Op.eval, g42, g44] at hc; omega
    refine IEnds.skip ⟨?_, rfl⟩
    simp only [hc', ite_false, Nat.cast_zero]
    rcases σ with ⟨l, m⟩
    simp only at g45 ⊢
    congr 1
    funext i
    by_cases h : i = 45
    · subst h; simp [g45]
    · simp [Function.update_apply, h]


/-- The flag and the running product. -/
theorem mrp_ite52 {σ : State} {r : Set ℤ} {T Dn D0 Z0 : ℕ} (hS : Std lim)
    (g45 : σ.loc 45 = Dn) (g51 : σ.loc 51 = D0) (g52 : σ.loc 52 = Z0) (hZ01 : Z0 = 0 ∨ Z0 = 1)
    (hwD : ((D0*Dn : ℕ) : ℤ) ≤ lim.word) (hwD0 : (D0 : ℤ) ≤ lim.word) (hwDn : (Dn : ℤ) ≤ lim.word)
    (hT : 60 ≤ T) :
    IEnds lim P d (.ite (.lt (v 45) (k 1)) (.set 52 (k 1))
        (.ite (.lt (k 0) (v 52)) .skip (.set 51 (v 51 *' v 45)))) σ r T fun σ' r' =>
      σ' = ⟨Function.update (Function.update σ.loc 52 ((if Dn = 0 then 1 else Z0 : ℕ) : ℤ)) 51
        ((if Dn = 0 ∨ Z0 = 1 then D0 else D0*Dn : ℕ) : ℤ), σ.mem⟩ ∧ r' = r := by
  have hspw := hS.space_le
  have hc100 := hS.const_le
  have hr45 := condReads_reg (σ := σ) (r := r) (a := v 45) (b := k 1) (by simp [oracleNativeRegisterExpr])
    (by simp [oracleNativeRegisterExpr])
  have hr52 := condReads_reg (σ := σ) (r := r) (a := k 0) (b := v 52) (by simp [oracleNativeRegisterExpr])
    (by simp [oracleNativeRegisterExpr])
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, g45, abs_le]; omega) hr45.1 ?_ ?_ (by simp [Cond.cost, Expr.cost]; omega)
  · intro hc
    have h0 : Dn = 0 := by simp [Cond.Holds, Expr.val, Op.eval, g45] at hc; omega
    subst h0
    refine IEnds.ngkSetLV 1 (by simp [Expr.val]) (by simp [Expr.Safe, abs_le]; omega) trivial
      (by simp [Expr.cost]; omega) ⟨?_, rfl⟩
    rcases σ with ⟨l, m⟩
    simp only at g45 g51 g52 ⊢
    congr 1
    funext i
    by_cases h1 : i = 51
    · subst h1; simp [g51]
    · by_cases h2 : i = 52
      · subst h2; simp
      · simp [Function.update_apply, h1, h2]
  · intro hc
    have h0 : 1 ≤ Dn := by simp [Cond.Holds, Expr.val, Op.eval, g45] at hc; omega
    refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, g52, abs_le]; omega) hr52.1 ?_ ?_ (by simp [Cond.cost, Expr.cost]; omega)
    · intro hc2
      have h1 : Z0 = 1 := by simp [Cond.Holds, Expr.val, Op.eval, g52] at hc2; omega
      refine IEnds.skip ⟨?_, rfl⟩
      subst h1
      have : Dn ≠ 0 := by omega
      simp only [this, ite_false, false_or, true_or, ite_true, Nat.cast_one, ite_false]
      rcases σ with ⟨l, m⟩
      simp only at g45 g51 g52 ⊢
      congr 1
      funext i
      by_cases h1 : i = 51
      · subst h1; simp [g51]
      · by_cases h2 : i = 52
        · subst h2; simp [g52]
        · simp [Function.update_apply, h1, h2]
    · intro hc2
      have h1 : Z0 = 0 := by simp [Cond.Holds, Expr.val, Op.eval, g52] at hc2; omega
      subst h1
      have : Dn ≠ 0 := by omega
      refine IEnds.ngkSetLV ((D0*Dn : ℕ) : ℤ) (by simp [Expr.val, Op.eval, g45, g51]) ?_ ?_
        (by simp [Expr.cost]; omega) ⟨?_, rfl⟩
      · simp [Expr.Safe, Expr.val, Op.eval, g45, g51, abs_le, -abs_mul]
        have e1 : ((D0:ℤ) * (Dn:ℤ)) = ((D0*Dn : ℕ):ℤ) := by push_cast; ring
        omega
      · exact reads_reg (by simp [oracleNativeRegisterExpr])
      · simp only [this, ite_false, Nat.cast_zero]
        simp
        rcases σ with ⟨l, m⟩
        simp only at g45 g51 g52 ⊢
        congr 1
        funext i
        by_cases h1 : i = 51
        · subst h1; simp
        · by_cases h2 : i = 52
          · subst h2; simp [g52]
          · simp [Function.update_apply, h1, h2]


/-- The result `IN = Π din` (`0` if some `din = 0`). -/
theorem mrp_ite31 {σ : State} {r : Set ℤ} {T F Z D : ℕ} {Df : ℕ → ℕ} (hS : Std lim)
    (g52 : σ.loc 52 = Z) (g51 : σ.loc 51 = D) (hz01 : Z = 0 ∨ Z = 1)
    (hzi : Z = 0 ↔ ∀ f < F, 1 ≤ Df f) (hdp : Z = 0 → D = ∏ f ∈ Finset.range F, Df f)
    (hT : 60 ≤ T) :
    IEnds lim P d (.ite (.lt (k 0) (v 52)) (.set 31 (k 0)) (.set 31 (v 51))) σ r T fun σ' r' =>
      σ' = ⟨Function.update σ.loc 31 ((∏ f ∈ Finset.range F, Df f : ℕ) : ℤ), σ.mem⟩ ∧ r' = r := by
  have hspw := hS.space_le
  have hc100 := hS.const_le
  have hr52 := condReads_reg (σ := σ) (r := r) (a := k 0) (b := v 52) (by simp [oracleNativeRegisterExpr])
    (by simp [oracleNativeRegisterExpr])
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, g52, abs_le]; omega) hr52.1 ?_ ?_
    (by simp [Cond.cost, Expr.cost]; omega)
  · intro hc
    have h1 : Z ≠ 0 := by simp [Cond.Holds, Expr.val, Op.eval, g52] at hc; omega
    have h2 : ¬ ∀ f < F, 1 ≤ Df f := fun h => h1 (hzi.2 h)
    have h3 : ∏ f ∈ Finset.range F, Df f = 0 := by
      push Not at h2
      obtain ⟨f, hf, hf0⟩ := h2
      exact Finset.prod_eq_zero (Finset.mem_range.2 hf) (by omega)
    refine IEnds.ngkSetLV 0 (by simp [Expr.val]) (by simp [Expr.Safe]; omega) trivial
      (by simp [Expr.cost]; omega) ⟨?_, rfl⟩
    simp [h3]
  · intro hc
    have h1 : Z = 0 := by simp [Cond.Holds, Expr.val, Op.eval, g52] at hc; omega
    refine IEnds.ngkSetLV (D : ℤ) (by simp [Expr.val, g51]) (by simp [Expr.Safe]) (reads_reg (by simp [oracleNativeRegisterExpr]))
      (by simp [Expr.cost]; omega) ⟨?_, rfl⟩
    rw [hdp h1]

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunP5Step` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: block `dims`, one unit's round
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

/-- The padded input dimension of a unit from its size, bound and `Σρ`. -/
def mrpDin (n h s : ℕ) : ℕ := if m3rhoVal n h s ≤ n then m3Nq n (m3rhoVal n h s+1) else 0

/-- The round of the `dims` loop (the body of `for 40`). -/
def mrpDimsBody (A : H2Q3MAddr) : Stmt :=
    .set 42 (M (v 41)) ;; .set 43 (M (v 41 +' k 5)) ;;
    .call (A.run+2) [v 41] 44 ;;
    .call (A.run+3) [v 30, v 42] 39 ;;
    .set 45 (k 0) ;;
    .ite (.lt (v 44) (v 42 +' k 1)) (.set 45 (M (v 30 +' v 42 *' (v 42 +' k 2) +' v 44 +' k 1))) .skip ;;
    .set 46 (k 1) ;; Stmt.for 47 (v 42) (.set 46 (v 46 *' k 5)) ;;
    .store (v 29 +' v 40) (v 45) ;; .store (v 29 +' k 2 *' v 16 +' v 40) (v 45) ;;
    .store (v 29 +' k 3 *' v 16 +' k 3 *' v 40 +' k 1) (v 43) ;;
    .store (v 29 +' k 6 *' v 16 +' k 2 *' v 40 +' k 1) (v 46) ;;
    .set 48 (v 48 +' v 43 *' v 46) ;; .set 49 (v 49 +' v 45 *' v 43) ;;
    .set 50 (v 50 +' ((v 42 +' k 2) *' (v 42 +' k 2) +' k 4 *' (v 42 +' v 24 +' k 4) +' k 16)) ;;
    .ite (.lt (v 45) (k 1)) (.set 52 (k 1)) (.ite (.lt (k 0) (v 52)) .skip (.set 51 (v 51 *' v 45))) ;;
    .set 41 (v 41 +' (k 14 +' k 3 *' v 24))

theorem mrp_dims_eq (A : H2Q3MAddr) : h2q3mrDims A =
    (.set 48 (k 0) ;; .set 49 (k 0) ;; .set 50 (k 0) ;; .set 51 (k 1) ;; .set 52 (k 0) ;;
    .set 41 (v 3) ;; Stmt.for 40 (v 16) (mrpDimsBody A) ;;
    .store (v 26) (v 48) ;; .store (v 26 +' k 1) (v 49) ;; .store (v 26 +' k 2) (v 50) ;;
    .ite (.lt (k 0) (v 52)) (.set 31 (k 0)) (.set 31 (v 51))) := rfl

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- `x := p(args) ; s` on an arbitrary state. -/
theorem IEnds.mrpCallThen {σ : State} {r : Set ℤ} {T p x : ℕ} {args : List Expr} {vals : List ℤ}
    {T' : ℕ} {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} {s : Stmt} {Q : State → Set ℤ → Prop}
    (hp : IMeets lim P p (d+1) vals σ.mem r T' R) (ha : ∀ e ∈ args, e.Safe lim σ)
    (hv : args.map (·.val σ) = vals) (hra : ∀ e ∈ args, OracleNativeExpressionReads σ r e)
    (hd : d < lim.depth) (hT : (args.map Expr.cost).sum+2+T' ≤ T)
    (h : ∀ ret μ' r', R ret μ' r' →
      IEnds lim P d s ⟨Function.update σ.loc x ret, μ'⟩ r' (T-((args.map Expr.cost).sum+2+T')) Q) :
    IEnds lim P d (.call p args x ;; s) σ r T Q :=
  IEnds.seq _ (IEnds.call (Q := fun σ' r' => ∃ ret μ', R ret μ' r' ∧
      σ' = ⟨Function.update σ.loc x ret, μ'⟩) hp ha hv hra hd le_rfl
    (fun ret μ' r' hR => ⟨ret, μ', hR, rfl⟩)) (by
      rintro _ r' ⟨ret, μ', hR, rfl⟩
      exact h ret μ' r' hR) hT

/-- `x := p(args)` (last) on an arbitrary state. -/
theorem IEnds.mrpCallL {σ : State} {r : Set ℤ} {T p x : ℕ} {args : List Expr} {vals : List ℤ}
    {T' : ℕ} {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} {Q : State → Set ℤ → Prop}
    (hp : IMeets lim P p (d+1) vals σ.mem r T' R) (ha : ∀ e ∈ args, e.Safe lim σ)
    (hv : args.map (·.val σ) = vals) (hra : ∀ e ∈ args, OracleNativeExpressionReads σ r e)
    (hd : d < lim.depth) (hT : (args.map Expr.cost).sum+2+T' ≤ T)
    (h : ∀ ret μ' r', R ret μ' r' → Q ⟨Function.update σ.loc x ret, μ'⟩ r') :
    IEnds lim P d (.call p args x) σ r T Q :=
  IEnds.call hp ha hv hra hd hT h


theorem mrp_state_upd {σ σ' : State} {x : ℕ} {z : ℤ} (hm : σ'.mem = σ.mem) (hx : σ'.loc x = z)
    (hr : ∀ i, i ≠ x → σ'.loc i = σ.loc i) : σ' = ⟨Function.update σ.loc x z, σ.mem⟩ := by
  rcases σ' with ⟨l, m⟩
  simp only at hm hx hr
  subst hm
  congr 1
  funext i
  by_cases h : i = x
  · subst h; simp [hx]
  · simp [Function.update_apply, h, hr i h]

set_option maxHeartbeats 4000000 in
/-- One round of the `dims` loop: unit `u`, size `n`. -/
theorem mrp_dims_step (A : H2Q3MAddr) (hS : Std lim) (hd : d+1 < lim.depth)
    (hRho : P[A.run+2]? = some h2q3m3Rho) (hNt : P[A.run+3]? = some (h2q3m3Ntab (A.run+4)))
    (hZ : P[A.run+4]? = some h2q3m3Zero)
    {σ : State} {r : Set ℤ} {F L sm kt u j n h cat A0 B0 C0 D0 Z0 Dn T : ℕ} {ρv : ℕ → ℕ}
    (hDn : mrpDin n h (∑ d ∈ Finset.range (L+1), ρv d) = Dn)
    (g16 : σ.loc 16 = F) (g24 : σ.loc 24 = L) (g29 : σ.loc 29 = sm) (g30 : σ.loc 30 = kt)
    (g40 : σ.loc 40 = j) (g41 : σ.loc 41 = u) (g48 : σ.loc 48 = A0) (g49 : σ.loc 49 = B0)
    (g50 : σ.loc 50 = C0) (g51 : σ.loc 51 = D0) (g52 : σ.loc 52 = Z0) (hZ01 : Z0 = 0 ∨ Z0 = 1)
    (hc : M3RhoCtx σ.mem r u n h L ρv) (hcat : σ.mem (u+5) = cat)
    (hj : j < F) (hsm : sm+8*F ≤ kt) (hkt : kt+m3ntSize n ≤ lim.space) (hu : u+(14+3*L) ≤ kt)
    (hh : h ≤ n) (hρ : ∀ d ≤ L, ρv d ≤ n) (hw : ((5^(n+1) : ℕ) : ℤ) ≤ lim.word)
    (hdin5 : Dn ≤ 5^n)
    (hwcat : (cat : ℤ) ≤ lim.word) (hwA : ((A0+cat*5^n : ℕ) : ℤ) ≤ lim.word)
    (hwB : ((B0+Dn*cat : ℕ) : ℤ) ≤ lim.word)
    (hwC : ((C0+((n+2)^2+4*(n+L+4)+16) : ℕ) : ℤ) ≤ lim.word)
    (hwD : ((D0*Dn : ℕ) : ℤ) ≤ lim.word)
    (hwD0 : (D0 : ℤ) ≤ lim.word)
    (hT : 40*(L+1)+60*((n+1)*(n+2))+20*n+700 ≤ T) :
    IEnds lim P d (mrpDimsBody A) σ r T fun σ' r' =>
      (∀ i, (i < 39 ∨ i = 40 ∨ 52 < i) → σ'.loc i = σ.loc i) ∧ σ'.loc 41 = ((u+(14+3*L) : ℕ) : ℤ) ∧
      σ'.loc 48 = ((A0+cat*5^n : ℕ) : ℤ) ∧
      σ'.loc 49 = ((B0+Dn*cat : ℕ) : ℤ) ∧
      σ'.loc 50 = ((C0+((n+2)^2+4*(n+L+4)+16) : ℕ) : ℤ) ∧
      σ'.loc 52 = ((if Dn = 0 then 1 else Z0 : ℕ) : ℤ) ∧
      σ'.loc 51 = ((if Dn = 0 ∨ Z0 = 1 then D0
        else D0*Dn : ℕ) : ℤ) ∧
      σ'.mem = Function.update (Function.update (Function.update (Function.update
        (m3ntFinal σ.mem kt n) (sm+j) ((Dn : ℕ) : ℤ))
        (sm+2*F+j) ((Dn : ℕ) : ℤ))
        (sm+3*F+3*j+1) (cat : ℤ)) (sm+6*F+2*j+1) ((5^n : ℕ) : ℤ) ∧
      r ⊆ r' ∧ ((sm+j : ℕ) : ℤ) ∈ r' ∧ ((sm+2*F+j : ℕ) : ℤ) ∈ r' ∧
      ((sm+3*F+3*j+1 : ℕ) : ℤ) ∈ r' ∧ ((sm+6*F+2*j+1 : ℕ) : ℤ) ∈ r' := by
  subst hDn
  have hspw := hS.space_le
  have hc100 := hS.const_le
  have hLu : ((u : ℕ) : ℤ) ∈ r := hc.live u le_rfl (by omega)
  have hLu5 : ((u+5 : ℕ) : ℤ) ∈ r := hc.live (u+5) (by omega) (by omega)
  unfold mrpDimsBody
  refine IEnds.ngkSetV (n : ℤ) (by rw [ngk_ldval0 g41]; exact hc.n_)
    (by ngk_side [g41]) (by ngk_side [g41]) (by ngk_side []) ?_
  have hsz1 : 1 ≤ m3ntSize n := by unfold m3ntSize; omega
  have hB : ((lim.word.toNat : ℕ) : ℤ) ≤ lim.word := by
    rw [Int.toNat_of_nonneg (by omega)]
  have hsB : lim.space ≤ lim.word.toNat := by omega
  have hn1 : n+1 ≤ 5^(n+1) := Nat.le_of_lt (Nat.lt_pow_self (by norm_num))
  have hn2 := m3_two_n n
  have hnB : 5^(n+1) ≤ lim.word.toNat := (Int.le_toNat (by omega)).2 hw
  have hdin5' := hdin5
  set Dn := mrpDin n h (∑ d ∈ Finset.range (L+1), ρv d) with hDn
  set mm := m3rhoVal n h (∑ d ∈ Finset.range (L+1), ρv d) with hmm
  have hmm1 : mm ≤ n+1 := by
    rw [hmm]; unfold m3rhoVal; split_ifs <;> omega
  refine IEnds.ngkSetV (cat : ℤ) (by rw [ngk_ldval (A := u) (by simp [Function.update_apply, g41])]; exact hcat)
    (by ngk_side [g41]) (by ngk_side [g41, hLu5]) (by ngk_side []) ?_
  refine IEnds.mrpCallThen (r := r) (vals := [(u : ℤ)]) (T' := 40*(L+1)+70)
    (R := fun ret μ' r' => ret = ((mm : ℕ) : ℤ) ∧ μ' = σ.mem ∧ r ⊆ r') ?_ ?_ ?_ ?_ (by omega)
    (by simp [Expr.cost]; omega) ?_
  · exact (h2q3m3Rho_imeets m3EZ (P := P) (lim := lim) (d := d+1) (B := lim.word.toNat) hB hRho hc
      (by omega) hsB (by omega) (by omega) hρ (by omega) (by omega)).mono le_rfl (fun _ _ _ h => h)
  · intro e he; simp only [List.mem_singleton] at he; subst he; ngk_side [g41]
  · simp [Expr.val, g41, Function.update_apply]
  · intro e he; simp only [List.mem_singleton] at he; subst he
    exact reads_reg (by simp [oracleNativeRegisterExpr])
  rintro ret μ1 r1 ⟨rfl, rfl, hr1⟩
  refine IEnds.mrpCallThen (r := r1) (vals := [(kt : ℤ), (n : ℤ)]) (T' := 60*((n+1)*(n+2))+100)
    (R := fun ret μ' r' => ret = (kt : ℤ) ∧ μ' = m3ntFinal σ.mem kt n ∧ r1 ⊆ r' ∧
      m3cells kt (m3ntSize n) ⊆ r') ?_ ?_ ?_ ?_ (by omega) (by simp [Expr.cost]; omega) ?_
  · exact (h2q3m3Ntab_imeets (A.run+4) (P := P) (lim := lim) (d := d+1) hB hNt hZ (by omega) kt n σ.mem r1
      hkt hsB (by omega) (by
        have := hkt; unfold m3ntSize at this; push_cast
        have e : ((n:ℤ)+1)*((n:ℤ)+2) = (n:ℤ)*((n:ℤ)+2) + ((n:ℤ)+2) := by ring
        have e' : (((n+1)*(n+2) : ℕ) : ℤ) = ((n+1 : ℕ) : ℤ)*((n+2 : ℕ) : ℤ) := by push_cast; rfl
        zify at this
        push_cast at this
        omega)).mono le_rfl (fun _ _ _ h => h)
  · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> ngk_side [g30]
  · simp [Expr.val, g30, Function.update_apply]
  · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> exact reads_reg (by simp [oracleNativeRegisterExpr])
  rintro ret μ2 r2 ⟨rfl, rfl, hr2, hr2c⟩
  have hcell : mm ≤ n → ((kt+(n*(n+2)+(mm+1)) : ℕ) : ℤ) ∈ r2 := by
    intro hmn
    refine hr2c ?_
    simp only [m3cells, Set.mem_ofPred_eq, m3ntSize]
    push_cast
    have : mm*1 ≤ n*1 := by omega
    have e : ((n:ℤ)+1)*((n:ℤ)+2) = (n:ℤ)*((n:ℤ)+2) + ((n:ℤ)+2) := by ring
    have hn0 : (0:ℤ) ≤ (n:ℤ)*((n:ℤ)+2) := Int.mul_nonneg (Int.natCast_nonneg n) (by omega)
    constructor <;> omega
  have hmem0 : mm ≤ n → m3ntFinal σ.mem kt n (kt+(n*(n+2)+(mm+1))) = ((m3Nq n (mm+1) : ℕ) : ℤ) := by
    intro hmn
    have := m3ntFinal_get σ.mem kt n n (mm+1) le_rfl (by omega)
    rw [show kt+(n*(n+2)+(mm+1)) = kt+(n*(n+2)+(mm+1)) from rfl]
    exact this
  refine IEnds.ngkSetV (0 : ℤ) (by simp [Expr.val]) (by simp [Expr.Safe]; omega) trivial (by simp [Expr.cost]; omega) ?_
  refine IEnds.seq 60 (mrp_ite45 (n := n) (mm := mm) (kt := kt) hS (by simp [Function.update_apply]) (by simp [Function.update_apply])
    (by simp [Function.update_apply, g30]) (by simp [Function.update_apply]) hmm1 hkt hmem0 hcell le_rfl) ?_ (by simp [Expr.cost]; omega)
  rintro σ3 r3 ⟨rfl, rfl⟩
  have hDn' : (if mm ≤ n then m3Nq n (mm+1) else 0) = Dn := rfl
  rw [hDn']
  have hw5 : ((5^n : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)) hw
  have hwDn : (Dn : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hdin5) hw5
  have hsmj : sm+6*F+2*j+1 < lim.space := by omega
  refine IEnds.ngkSetV (1 : ℤ) (by simp [Expr.val]) (by simp [Expr.Safe]; omega) trivial
    (by simp [Expr.cost]; omega) ?_
  refine IEnds.seq (20*n+20) (mrp_pow_loop (n := n) hS (by simp [Function.update_apply])
    (by simp [Function.update_apply]) hw5) ?_ (by simp [Expr.cost]; omega)
  rintro σ4 r4 ⟨rfl, rfl⟩
  refine IEnds.ngkStoreV (sm+j) (Dn : ℤ) (by simp [Expr.val, Op.eval, g29, g40, Function.update_apply])
    (by simp [Expr.val, Function.update_apply]) (by ngk_side [g29, g40]) (by ngk_side [])
    (by omega) (reads_reg (by simp [oracleNativeRegisterExpr])) (reads_reg (by simp [oracleNativeRegisterExpr]))
    (by simp [Expr.cost]; omega) ?_
  refine IEnds.ngkStoreV (sm+2*F+j) (Dn : ℤ) (by simp [Expr.val, Op.eval, g29, g40, g16, Function.update_apply])
    (by simp [Expr.val, Function.update_apply]) (by ngk_side [g29, g40, g16]) (by ngk_side [])
    (by omega) (reads_reg (by simp [oracleNativeRegisterExpr])) (reads_reg (by simp [oracleNativeRegisterExpr]))
    (by simp [Expr.cost]; omega) ?_
  refine IEnds.ngkStoreV (sm+3*F+3*j+1) (cat : ℤ) (by simp [Expr.val, Op.eval, g29, g40, g16, Function.update_apply])
    (by simp [Expr.val, Function.update_apply]) (by ngk_side [g29, g40, g16]) (by ngk_side [])
    (by omega) (reads_reg (by simp [oracleNativeRegisterExpr])) (reads_reg (by simp [oracleNativeRegisterExpr]))
    (by simp [Expr.cost]; omega) ?_
  refine IEnds.ngkStoreV (sm+6*F+2*j+1) ((5^n : ℕ) : ℤ) (by simp [Expr.val, Op.eval, g29, g40, g16, Function.update_apply])
    (by simp [Expr.val, Function.update_apply]) (by ngk_side [g29, g40, g16]) (by ngk_side [])
    (by omega) (reads_reg (by simp [oracleNativeRegisterExpr])) (reads_reg (by simp [oracleNativeRegisterExpr]))
    (by simp [Expr.cost]; omega) ?_
  have eA : ((cat:ℤ) * (5:ℤ)^n) = ((cat*5^n : ℕ) : ℤ) := by push_cast; ring
  have eB : ((Dn:ℤ) * (cat:ℤ)) = ((Dn*cat : ℕ) : ℤ) := by push_cast; ring
  have eC : (((n:ℤ)+2)*((n:ℤ)+2) + 4*((n:ℤ)+L+4)+16) = (((n+2)^2+4*(n+L+4)+16 : ℕ) : ℤ) := by push_cast; ring
  have hpA : ((cat*5^n : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast Nat.le_add_left _ _) hwA
  have hpB : ((Dn*cat : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast Nat.le_add_left _ _) hwB
  have hpC : (((n+2)^2+4*(n+L+4)+16 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast Nat.le_add_left _ _) hwC
  refine IEnds.ngkSetV ((A0+cat*5^n : ℕ) : ℤ) (by simp [Expr.val, Op.eval, g48, Function.update_apply])
    (by simp [Expr.Safe, Expr.val, Op.eval, abs_le, -abs_mul, g48, Function.update_apply]; omega) (reads_reg (by simp [oracleNativeRegisterExpr])) (by simp [Expr.cost]; omega) ?_
  refine IEnds.ngkSetV ((B0+Dn*cat : ℕ) : ℤ) (by simp [Expr.val, Op.eval, g49, Function.update_apply])
    (by simp [Expr.Safe, Expr.val, Op.eval, abs_le, -abs_mul, g49, Function.update_apply]; omega)
    (reads_reg (by simp [oracleNativeRegisterExpr])) (by simp [Expr.cost]; omega) ?_
  refine IEnds.ngkSetV ((C0+((n+2)^2+4*(n+L+4)+16) : ℕ) : ℤ) (by simp [Expr.val, Op.eval, g50, g24, Function.update_apply]; push_cast; ring)
    (by simp [Expr.Safe, Expr.val, Op.eval, abs_le, -abs_mul, g50, g24, Function.update_apply]; omega)
    (reads_reg (by simp [oracleNativeRegisterExpr])) (by simp [Expr.cost]; omega) ?_
  refine IEnds.seq 60 (mrp_ite52 (Dn := Dn) (D0 := D0) (Z0 := Z0) hS (by simp [Function.update_apply])
    (by simp [Function.update_apply, g51]) (by simp [Function.update_apply, g52]) hZ01 hwD hwD0 hwDn le_rfl)
    ?_ (by simp [Expr.cost]; omega)
  rintro σ5 r5 ⟨rfl, rfl⟩
  refine IEnds.ngkSetLV ((u+(14+3*L) : ℕ) : ℤ) (by simp [Expr.val, Op.eval, g41, g24, Function.update_apply])
    (by simp [Expr.Safe, Expr.val, Op.eval, abs_le, -abs_mul, g41, g24, Function.update_apply]; omega)
    (reads_reg (by simp [oracleNativeRegisterExpr])) (by simp [Expr.cost]; omega) ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have h39 : i ≠ 39 := by omega
    have h41 : i ≠ 41 := by omega
    have h42 : i ≠ 42 := by omega
    have h43 : i ≠ 43 := by omega
    have h44 : i ≠ 44 := by omega
    have h45 : i ≠ 45 := by omega
    have h46 : i ≠ 46 := by omega
    have h47 : i ≠ 47 := by omega
    have h48 : i ≠ 48 := by omega
    have h49 : i ≠ 49 := by omega
    have h50 : i ≠ 50 := by omega
    have h51 : i ≠ 51 := by omega
    have h52 : i ≠ 52 := by omega
    simp [Function.update_apply, h39, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · rfl
  · intro z hz
    simp only [Set.mem_insert_iff]
    exact Or.inr (Or.inr (Or.inr (Or.inr (hr2 (hr1 hz)))))
  · simp
  · simp
  · simp
  · simp

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunP5Inv` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: block `dims`, the loop invariant and its step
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

/-- The catalog size of unit `f`, read from its context. -/
def mrpC (R : PaP) (f : ℕ) : ℕ := (R.μ0 (R.us+f*m3ctxW R.L+5)).toNat

/-- The scratch size of unit `f`. -/
def mrpSc (R : PaP) (f : ℕ) : ℕ := h2Q3MScr (R.nf f) R.L

/-- The loop invariant of `dims` after `j` units. -/
structure MrpInv (R : PaP) (live : Set ℤ) (F rr sm kt : ℕ) (σ0 : State) (j : ℕ) (σ : State) (r : Set ℤ) : Prop where
  o : ∀ i, (i < 31 ∨ (31 < i ∧ i < 39) ∨ 52 < i) → σ.loc i = σ0.loc i
  g3 : σ.loc 3 = R.us
  g16 : σ.loc 16 = F
  g24 : σ.loc 24 = R.L
  g26 : σ.loc 26 = rr
  g29 : σ.loc 29 = sm
  g30 : σ.loc 30 = kt
  g41 : σ.loc 41 = ((R.us+j*m3ctxW R.L : ℕ) : ℤ)
  g48 : σ.loc 48 = ((∑ f ∈ Finset.range j, mrpC R f*5^(R.nf f) : ℕ) : ℤ)
  g49 : σ.loc 49 = ((∑ f ∈ Finset.range j, R.Df f*mrpC R f : ℕ) : ℤ)
  g50 : σ.loc 50 = ((∑ f ∈ Finset.range j, mrpSc R f : ℕ) : ℤ)
  fl : ∃ Z D : ℕ, σ.loc 52 = Z ∧ σ.loc 51 = D ∧ (Z = 0 ∨ Z = 1) ∧ (Z = 0 ↔ ∀ f < j, 1 ≤ R.Df f) ∧
    D ≤ ∏ f ∈ Finset.range j, 5^(R.nf f) ∧ (Z = 0 → D = ∏ f ∈ Finset.range j, R.Df f)
  m1 : ∀ y, (y < sm ∨ sm+8*F ≤ y) → (y < kt ∨ kt+∑ f ∈ Finset.range F, mrpSc R f ≤ y) →
    σ.mem y = R.μ0 y
  m2 : ∀ f < j, σ.mem (sm+f) = (R.Df f : ℕ) ∧ σ.mem (sm+2*F+f) = (R.Df f : ℕ) ∧
    σ.mem (sm+3*F+3*f+1) = (mrpC R f : ℕ) ∧ σ.mem (sm+6*F+2*f+1) = ((5^(R.nf f) : ℕ) : ℤ)
  lv : live ⊆ r
  lv2 : ∀ f < j, ((sm+f : ℕ) : ℤ) ∈ r ∧ ((sm+2*F+f : ℕ) : ℤ) ∈ r ∧
    ((sm+3*F+3*f+1 : ℕ) : ℤ) ∈ r ∧ ((sm+6*F+2*f+1 : ℕ) : ℤ) ∈ r

theorem mrp_ntSize_le (n L : ℕ) : m3ntSize n ≤ h2Q3MScr n L := by
  unfold m3ntSize h2Q3MScr; nlinarith

theorem m3ntFinal_out {μ : ℕ → ℤ} {kt n y : ℕ} (h : y < kt ∨ kt+m3ntSize n ≤ y) :
    m3ntFinal μ kt n y = μ y := by
  simp only [m3ntFinal, m3ntMem]
  rw [if_neg (by omega)]

section

variable {R : PaP} {live : Set ℤ} {F rr sm kt j : ℕ} {σ0 : State}

/-- One round preserves the invariant. -/
theorem MrpInv.step {σ σ' : State} {r r' : Set ℤ} {Z D : ℕ} (hI : MrpInv R live F rr sm kt σ0 j σ r)
    (hj : j < F) (hsm : sm+8*F ≤ kt)
    (hz01 : Z = 0 ∨ Z = 1) (hzi : Z = 0 ↔ ∀ f < j, 1 ≤ R.Df f)
    (hdb : D ≤ ∏ f ∈ Finset.range j, 5^(R.nf f))
    (hdp : Z = 0 → D = ∏ f ∈ Finset.range j, R.Df f) (hDle : R.Df j ≤ 5^(R.nf j))
    (l : ∀ i, (i < 39 ∨ i = 40 ∨ 52 < i) → σ'.loc i = σ.loc i)
    (h41 : σ'.loc 41 = ((R.us+j*m3ctxW R.L+(14+3*R.L) : ℕ) : ℤ))
    (h48 : σ'.loc 48 = ((∑ f ∈ Finset.range j, mrpC R f*5^(R.nf f)+mrpC R j*5^(R.nf j) : ℕ) : ℤ))
    (h49 : σ'.loc 49 = ((∑ f ∈ Finset.range j, R.Df f*mrpC R f+R.Df j*mrpC R j : ℕ) : ℤ))
    (h50 : σ'.loc 50 = ((∑ f ∈ Finset.range j, mrpSc R f+mrpSc R j : ℕ) : ℤ))
    (h52 : σ'.loc 52 = ((if R.Df j = 0 then 1 else Z : ℕ) : ℤ))
    (h51 : σ'.loc 51 = ((if R.Df j = 0 ∨ Z = 1 then D else D*R.Df j : ℕ) : ℤ))
    (hmem : σ'.mem = Function.update (Function.update (Function.update (Function.update
        (m3ntFinal σ.mem kt (R.nf j)) (sm+j) ((R.Df j : ℕ) : ℤ))
        (sm+2*F+j) ((R.Df j : ℕ) : ℤ)) (sm+3*F+3*j+1) ((mrpC R j : ℕ) : ℤ))
        (sm+6*F+2*j+1) ((5^(R.nf j) : ℕ) : ℤ))
    (hr : r ⊆ r') (c1 : ((sm+j : ℕ) : ℤ) ∈ r') (c2 : ((sm+2*F+j : ℕ) : ℤ) ∈ r')
    (c3 : ((sm+3*F+3*j+1 : ℕ) : ℤ) ∈ r') (c4 : ((sm+6*F+2*j+1 : ℕ) : ℤ) ∈ r') :
    MrpInv R live F rr sm kt σ0 (j+1) { σ' with loc := Function.update σ'.loc 40 ((j : ℤ)+1) } r' := by
  have hnt : m3ntSize (R.nf j) ≤ ∑ f ∈ Finset.range F, mrpSc R f :=
    le_trans (mrp_ntSize_le (R.nf j) R.L) (Finset.single_le_sum (f := fun f => mrpSc R f) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 hj))
  have key : ∀ y, y ≠ sm+j → y ≠ sm+2*F+j → y ≠ sm+3*F+3*j+1 → y ≠ sm+6*F+2*j+1 →
      (y < kt ∨ kt+m3ntSize (R.nf j) ≤ y) → σ'.mem y = σ.mem y := by
    intro y h1 h2 h3 h4 h5
    rw [hmem]; simp only [Function.update_apply, h1, h2, h3, h4, ite_false]
    exact m3ntFinal_out h5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp [Function.update_apply, l i (by omega), hI.o i hi, show i ≠ 40 by omega]
  · simp [Function.update_apply, l 3 (by omega), hI.g3]
  · simp [Function.update_apply, l 16 (by omega), hI.g16]
  · simp [Function.update_apply, l 24 (by omega), hI.g24]
  · simp [Function.update_apply, l 26 (by omega), hI.g26]
  · simp [Function.update_apply, l 29 (by omega), hI.g29]
  · simp [Function.update_apply, l 30 (by omega), hI.g30]
  · simp [Function.update_apply, h41]; unfold m3ctxW; push_cast; ring
  · simp [Function.update_apply, h48, Finset.sum_range_succ]
  · simp [Function.update_apply, h49, Finset.sum_range_succ]
  · simp [Function.update_apply, h50, Finset.sum_range_succ]
  · refine ⟨if R.Df j = 0 then 1 else Z, if R.Df j = 0 ∨ Z = 1 then D else D*R.Df j, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Function.update_apply, h52]
    · simp [Function.update_apply, h51]
    · split_ifs <;> omega
    · rw [Nat.forall_lt_succ_right]
      by_cases h0 : R.Df j = 0
      · simp only [h0, if_true]; constructor
        · intro h; omega
        · intro h; have := h.2; omega
      · simp only [h0, if_false]; rw [hzi]; constructor
        · intro h; exact ⟨h, by omega⟩
        · intro h; exact h.1
    · rw [Finset.prod_range_succ]
      split_ifs
      · exact le_trans hdb (Nat.le_mul_of_pos_right _ (by positivity))
      · exact Nat.mul_le_mul hdb hDle
    · intro hz
      have h0 : R.Df j ≠ 0 := by intro h; simp [h] at hz
      have hz0 : Z = 0 := by simpa [h0] using hz
      rw [Finset.prod_range_succ, ← hdp hz0]
      simp [h0, hz0]
  · intro y hy1 hy2
    simp only [Function.update_apply]
    rw [key y (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact hI.m1 y hy1 hy2
  · intro f hf
    have n1 : sm+j ≠ sm+6*F+2*j+1 := by omega
    have n2 : sm+j ≠ sm+3*F+3*j+1 := by omega
    have n3 : sm+j ≠ sm+2*F+j := by omega
    have n4 : sm+2*F+j ≠ sm+6*F+2*j+1 := by omega
    have n5 : sm+2*F+j ≠ sm+3*F+3*j+1 := by omega
    have n6 : sm+3*F+3*j+1 ≠ sm+6*F+2*j+1 := by omega
    rcases Nat.lt_succ_iff_lt_or_eq.mp hf with hf | rfl
    · obtain ⟨e1, e2, e3, e4⟩ := hI.m2 f hf
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [key _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact e1
      · rw [key _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact e2
      · rw [key _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact e3
      · rw [key _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact e4
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simp [hmem, Function.update_apply, n1, n2, n3]
      · simp [hmem, Function.update_apply, n4, n5, n3.symm]
      · have n6' : ¬ (sm+3*F+3*f = sm+6*F+2*f) := by omega
        have n6'' : ¬ (sm+3*f+3*F = sm+6*F+2*f) := by omega
        simp [hmem, Function.update_apply, n6, n6', n6'', n2.symm, n5.symm]
      · simp [hmem, Function.update_apply]
  · exact hI.lv.trans hr
  · intro f hf
    rcases Nat.lt_succ_iff_lt_or_eq.mp hf with hf | rfl
    · obtain ⟨e1, e2, e3, e4⟩ := hI.lv2 f hf
      exact ⟨hr e1, hr e2, hr e3, hr e4⟩
    · exact ⟨c1, c2, c3, c4⟩

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunP5Loop` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: block `dims`, the loop over units (helpers)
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

theorem mrp_partial (g h : ℕ → ℕ) (hgh : ∀ f, g f ≤ h f) {m F : ℕ} (hm : m ≤ F) :
    ∑ f ∈ Finset.range m, g f ≤ ∑ f ∈ Finset.range F, h f :=
  le_trans (Finset.sum_le_sum fun f _ => hgh f)
    (Finset.sum_le_sum_of_subset (Finset.range_mono hm))

theorem mrp_prod_le (nf : ℕ → ℕ) {m F : ℕ} (hm : m ≤ F) :
    ∏ f ∈ Finset.range m, 5^(nf f) ≤ 5^(∑ f ∈ Finset.range F, nf f) := by
  rw [Finset.prod_pow_eq_pow_sum]
  exact Nat.pow_le_pow_right (by norm_num)
    (le_trans (le_refl _) (mrp_partial nf nf (fun _ => le_rfl) hm))

section

variable {R : PaP} {live : Set ℤ} {N j : ℕ}

theorem mrp_din_eq (hc : M3PaCtx R live N) (hj : j < N) :
    mrpDin (R.nf j) (R.hf j) (∑ d ∈ Finset.range (R.L+1), (R.μ0 (R.us+j*m3ctxW R.L+11+d)).toNat) =
      R.Df j := by
  have hL0 : (R.μ0 (R.us+j*m3ctxW R.L+2)).toNat = R.L := by rw [hc.L_ j hj]; simp
  unfold mrpDin PaP.Df PaP.mf m3rhoSum
  rw [hL0]

theorem mrp_rhoCtx {μ : ℕ → ℤ} {r : Set ℤ} (hc : M3PaCtx R live N) (hj : j < N) (hr : live ⊆ r)
    (hμ : ∀ z, R.us+j*m3ctxW R.L ≤ z → z < R.us+j*m3ctxW R.L+m3ctxW R.L → μ z = R.μ0 z) :
    M3RhoCtx μ r (R.us+j*m3ctxW R.L) (R.nf j) (R.hf j) R.L
      (fun d => (R.μ0 (R.us+j*m3ctxW R.L+11+d)).toNat) :=
  have hW : m3ctxW R.L = 14+3*R.L := rfl
  ⟨by rw [hμ _ le_rfl (by omega)]; exact (Int.toNat_of_nonneg (hc.nn_n j hj)).symm,
   by rw [hμ _ (by omega) (by omega)]; exact (Int.toNat_of_nonneg (hc.nn_h j hj)).symm,
   by rw [hμ _ (by omega) (by omega)]; exact hc.L_ j hj,
   fun d hd' => by
     rw [hμ _ (by omega) (by omega)]; exact (Int.toNat_of_nonneg (hc.nn_ρ j hj d hd')).symm,
   fun z h1 h2 => hr (hc.live j hj z h1 (by omega))⟩


/-- The clock of one round. -/
def mrpDimsT (n L : ℕ) : ℕ := 40*(L+1)+60*((n+1)*(n+2))+20*n+700

set_option maxHeartbeats 4000000 in
/-- One round of `dims`, from the invariant. -/
theorem mrp_dims_round {lim : Limits} {P : Program} {d : ℕ} (A : H2Q3MAddr) (hS : Std lim)
    (hd : d+1 < lim.depth) (hRho : P[A.run+2]? = some h2q3m3Rho)
    (hNt : P[A.run+3]? = some (h2q3m3Ntab (A.run+4))) (hZ : P[A.run+4]? = some h2q3m3Zero)
    {F rr sm kt : ℕ} {σ σ0 : State} {r : Set ℤ}
    (hc : M3PaCtx R live F) (hcnn : ∀ f < F, 0 ≤ R.μ0 (R.us+f*m3ctxW R.L+5))
    (hDle : ∀ f < F, R.Df f ≤ 5^(R.nf f)) (hsm : sm+8*F ≤ kt) (hus : R.us+F*m3ctxW R.L ≤ sm)
    (hwsum : kt+∑ f ∈ Finset.range F, (mrpC R f*(5^(R.nf f)+R.Df f)+mrpSc R f) ≤ lim.space)
    (hS5 : ((5^((∑ f ∈ Finset.range F, R.nf f)+1) : ℕ) : ℤ) ≤ lim.word)
    (hj : j < F) (hI : MrpInv R live F rr sm kt σ0 j σ r) (g40 : σ.loc 40 = j) :
    IEnds lim P d (mrpDimsBody A) σ r (mrpDimsT (R.nf j) R.L) fun σ' r' =>
      σ'.loc 40 = j ∧ MrpInv R live F rr sm kt σ0 (j+1)
        { σ' with loc := Function.update σ'.loc 40 ((j : ℤ)+1) } r' := by
  obtain ⟨Z, D, hz, hd', hz01, hzi, hdb, hdp⟩ := hI.fl
  have hspw := hS.space_le
  have hW : m3ctxW R.L = 14+3*R.L := rfl
  have hjF : (j+1)*m3ctxW R.L ≤ F*m3ctxW R.L := Nat.mul_le_mul_right _ hj
  have hjF' : (j+1)*m3ctxW R.L = j*m3ctxW R.L+m3ctxW R.L := by ring
  have hu : R.us+j*m3ctxW R.L+(14+3*R.L) ≤ kt := by omega
  set Wt := ∑ f ∈ Finset.range F, (mrpC R f*(5^(R.nf f)+R.Df f)+mrpSc R f) with hWt
  have hterm : ∀ g : ℕ → ℕ, (∀ f, g f ≤ mrpC R f*(5^(R.nf f)+R.Df f)+mrpSc R f) →
      ∑ f ∈ Finset.range (j+1), g f ≤ Wt := fun g hg => mrp_partial g _ hg (by omega)
  have hA := hterm (fun f => mrpC R f*5^(R.nf f)) (fun f => by nlinarith [Nat.zero_le (mrpSc R f), Nat.zero_le (mrpC R f*R.Df f)])
  have hB := hterm (fun f => R.Df f*mrpC R f) (fun f => by nlinarith [Nat.zero_le (mrpSc R f), Nat.zero_le (mrpC R f*5^(R.nf f))])
  have hC := hterm (fun f => mrpSc R f) (fun f => by nlinarith [Nat.zero_le (mrpC R f*(5^(R.nf f)+R.Df f))])
  rw [Finset.sum_range_succ] at hA hB hC
  have hnt := mrp_ntSize_le (R.nf j) R.L
  have hscj : mrpSc R j ≤ Wt := by simp only [mrpSc] at hC ⊢; omega
  have hD5 : ∏ f ∈ Finset.range j, 5^(R.nf f) ≤ 5^(∑ f ∈ Finset.range F, R.nf f) := mrp_prod_le _ (by omega)
  have hD5' : (∏ f ∈ Finset.range j, 5^(R.nf f))*5^(R.nf j) ≤ 5^(∑ f ∈ Finset.range F, R.nf f) := by
    rw [← Finset.prod_range_succ]; exact mrp_prod_le _ (by omega)
  have hpw : ((5^(∑ f ∈ Finset.range F, R.nf f) : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)) hS5
  have hnle : R.nf j ≤ ∑ f ∈ Finset.range F, R.nf f :=
    Finset.single_le_sum (f := R.nf) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hj)
  have hw5 : ((5^(R.nf j+1) : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega : R.nf j+1 ≤ (∑ f ∈ Finset.range F, R.nf f)+1)) hS5
  have hdinj := mrp_din_eq hc hj
  have hDj := hDle j hj
  have hnn : 1 ≤ 5^(R.nf j) := Nat.one_le_pow _ _ (by norm_num)
  have nat_le : ∀ k : ℕ, k ≤ lim.space → (k : ℤ) ≤ lim.word := fun k hk => le_trans (by exact_mod_cast hk) hspw
  have hc1 : mrpC R j ≤ mrpC R j*5^(R.nf j) := Nat.le_mul_of_pos_right _ hnn
  have hscdef : mrpSc R j = (R.nf j+2)^2+4*(R.nf j+R.L+4)+16 := rfl
  have hDD := Nat.mul_le_mul hdb hDj
  have hst := mrp_dims_step A hS hd hRho hNt hZ (σ := σ) (r := r) (F := F) (L := R.L) (sm := sm) (kt := kt)
    (u := R.us+j*m3ctxW R.L) (j := j) (n := R.nf j) (h := R.hf j) (cat := mrpC R j)
    (A0 := ∑ f ∈ Finset.range j, mrpC R f*5^(R.nf f)) (B0 := ∑ f ∈ Finset.range j, R.Df f*mrpC R f)
    (C0 := ∑ f ∈ Finset.range j, mrpSc R f) (D0 := D) (Z0 := Z) (Dn := R.Df j) (T := mrpDimsT (R.nf j) R.L)
    (ρv := fun d => (R.μ0 (R.us+j*m3ctxW R.L+11+d)).toNat)
    (by beta_reduce; exact hdinj)
    hI.g16 hI.g24 hI.g29 hI.g30 g40 hI.g41 hI.g48 hI.g49 hI.g50 hd' hz hz01
    (mrp_rhoCtx hc hj hI.lv (fun z h1 h2 => hI.m1 z (Or.inl (by omega)) (Or.inl (by omega))))
    (by rw [hI.m1 _ (Or.inl (by omega)) (Or.inl (by omega))]; exact (Int.toNat_of_nonneg (hcnn j hj)).symm)
    hj hsm (by have := hnt; have := hscj; unfold mrpSc at this; omega) hu (hc.hn j hj)
    (fun d hd => hc.ρn j hj d hd) hw5 hDj (nat_le _ (by omega)) (nat_le _ (by omega))
    (nat_le _ (by omega)) (nat_le _ (by omega))
    (le_trans (by exact_mod_cast le_trans hDD hD5') hpw)
    (le_trans (by exact_mod_cast le_trans hdb hD5) hpw) le_rfl
  refine hst.mono le_rfl ?_
  rintro σ' r' ⟨l, p41, p48, p49, p50, p52, p51, pmem, hr, c1, c2, c3, c4⟩
  refine ⟨by rw [l 40 (by omega), g40], MrpInv.step hI hj hsm hz01 hzi hdb hdp hDj l p41 p48 p49 p50 p52 p51 pmem hr c1 c2 c3 c4⟩

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunP5Dims` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: block `dims`, the loop and the epilogue (register form)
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

theorem mrp_dimsT_le (n L : ℕ) : mrpDimsT n L+8 ≤ 60*h2Q3MScr n L := by
  unfold mrpDimsT h2Q3MScr; nlinarith

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
/-- The block `dims`, in terms of the context reader `R`. -/
theorem mrp_dims_R (A : H2Q3MAddr) (hS : Std lim)
    (hd : d+1 < lim.depth) (hRho : P[A.run+2]? = some h2q3m3Rho)
    (hNt : P[A.run+3]? = some (h2q3m3Ntab (A.run+4))) (hZ : P[A.run+4]? = some h2q3m3Zero)
    {R : PaP} {live : Set ℤ} {F rr sm kt : ℕ} {σ : State}
    (hc : M3PaCtx R live F) (hcnn : ∀ f < F, 0 ≤ R.μ0 (R.us+f*m3ctxW R.L+5))
    (hDle : ∀ f < F, R.Df f ≤ 5^(R.nf f)) (hrr : rr+3 ≤ sm) (hsm : sm+8*F ≤ kt)
    (hus : R.us+F*m3ctxW R.L ≤ rr)
    (hwsum : kt+∑ f ∈ Finset.range F, (mrpC R f*(5^(R.nf f)+R.Df f)+mrpSc R f) ≤ lim.space)
    (hS5 : ((5^((∑ f ∈ Finset.range F, R.nf f)+1) : ℕ) : ℤ) ≤ lim.word)
    (hσm : σ.mem = R.μ0) (g3 : σ.loc 3 = R.us) (g16 : σ.loc 16 = F) (g24 : σ.loc 24 = R.L)
    (g26 : σ.loc 26 = rr) (g29 : σ.loc 29 = sm) (g30 : σ.loc 30 = kt) :
    IEnds lim P d (h2q3mrDims A) σ live (60*(∑ f ∈ Finset.range F, mrpSc R f)+100) fun σ' r' =>
      (∀ i, (i < 31 ∨ (31 < i ∧ i < 39) ∨ 52 < i) → σ'.loc i = σ.loc i) ∧
      σ'.loc 31 = ((∏ f ∈ Finset.range F, R.Df f : ℕ) : ℤ) ∧
      σ'.mem rr = ((∑ f ∈ Finset.range F, mrpC R f*5^(R.nf f) : ℕ) : ℤ) ∧
      σ'.mem (rr+1) = ((∑ f ∈ Finset.range F, R.Df f*mrpC R f : ℕ) : ℤ) ∧
      σ'.mem (rr+2) = ((∑ f ∈ Finset.range F, mrpSc R f : ℕ) : ℤ) ∧
      (∀ y, (y < rr ∨ rr+3 ≤ y) → (y < sm ∨ sm+8*F ≤ y) →
        (y < kt ∨ kt+∑ f ∈ Finset.range F, mrpSc R f ≤ y) → σ'.mem y = R.μ0 y) ∧
      (∀ f < F, σ'.mem (sm+f) = (R.Df f : ℕ) ∧ σ'.mem (sm+2*F+f) = (R.Df f : ℕ) ∧
        σ'.mem (sm+3*F+3*f+1) = (mrpC R f : ℕ) ∧ σ'.mem (sm+6*F+2*f+1) = ((5^(R.nf f) : ℕ) : ℤ)) ∧
      live ⊆ r' ∧ ((rr : ℕ) : ℤ) ∈ r' ∧ ((rr+1 : ℕ) : ℤ) ∈ r' ∧ ((rr+2 : ℕ) : ℤ) ∈ r' ∧
      (∀ f < F, ((sm+f : ℕ) : ℤ) ∈ r' ∧ ((sm+2*F+f : ℕ) : ℤ) ∈ r' ∧
        ((sm+3*F+3*f+1 : ℕ) : ℤ) ∈ r' ∧ ((sm+6*F+2*f+1 : ℕ) : ℤ) ∈ r') := by
  have hspw := hS.space_le
  have hc100 := hS.const_le
  have hFw : (F : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : F ≤ lim.space)) hspw
  rw [mrp_dims_eq]
  refine IEnds.ngkSetV (0 : ℤ) (by simp [Expr.val]) (by simp [Expr.Safe]; omega) trivial (by simp [Expr.cost] <;> omega) ?_
  refine IEnds.ngkSetV (0 : ℤ) (by simp [Expr.val]) (by simp [Expr.Safe]; omega) trivial (by simp [Expr.cost] <;> omega) ?_
  refine IEnds.ngkSetV (0 : ℤ) (by simp [Expr.val]) (by simp [Expr.Safe]; omega) trivial (by simp [Expr.cost] <;> omega) ?_
  refine IEnds.ngkSetV (1 : ℤ) (by simp [Expr.val]) (by simp [Expr.Safe]; omega) trivial (by simp [Expr.cost] <;> omega) ?_
  refine IEnds.ngkSetV (0 : ℤ) (by simp [Expr.val]) (by simp [Expr.Safe]; omega) trivial (by simp [Expr.cost] <;> omega) ?_
  refine IEnds.ngkSetV (R.us : ℤ) (by simp [Expr.val, g3]) (by simp [Expr.Safe, g3, abs_le] <;> omega)
    (reads_reg (by simp [oracleNativeRegisterExpr])) (by simp [Expr.cost] <;> omega) ?_
  have hsumb : ∑ j ∈ Finset.range F, ((v 16).cost+mrpDimsT (R.nf j) R.L+7)+(v 16).cost+5 ≤
      60*(∑ f ∈ Finset.range F, mrpSc R f)+6 := by
    simp only [Expr.cost, Finset.mul_sum]
    have := Finset.sum_le_sum (s := Finset.range F) (f := fun j => 1+mrpDimsT (R.nf j) R.L+7)
      (g := fun j => 60*mrpSc R j) (fun j _ => by have := mrp_dimsT_le (R.nf j) R.L; unfold mrpSc; omega)
    omega
  obtain ⟨T1, hT1⟩ : ∃ T1, T1 = ∑ j ∈ Finset.range F, ((v 16).cost+mrpDimsT (R.nf j) R.L+7)+(v 16).cost+5 :=
    ⟨_, rfl⟩
  have hsumb' : T1 ≤ 60*(∑ f ∈ Finset.range F, mrpSc R f)+6 := hT1 ▸ hsumb
  refine IEnds.seq (Q₁ := fun σ' r' => MrpInv R live F rr sm kt σ F σ' r') T1
    (H2QS.IEnds.forSum (lim := lim) (P := P) (d := d) (fun j σ' r' => MrpInv R live F rr sm kt σ j σ' r') F
      (fun j => mrpDimsT (R.nf j) R.L) ?_ ?_ ?_ ?_ hFw hT1.ge) ?_ (by simp [Expr.cost]; omega)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      simp [Function.update_apply, show i ≠ 48 by omega, show i ≠ 49 by omega, show i ≠ 50 by omega,
        show i ≠ 51 by omega, show i ≠ 52 by omega, show i ≠ 41 by omega, show i ≠ 40 by omega]
    · simp [Function.update_apply, g3]
    · simp [Function.update_apply, g16]
    · simp [Function.update_apply, g24]
    · simp [Function.update_apply, g26]
    · simp [Function.update_apply, g29]
    · simp [Function.update_apply, g30]
    · simp [Function.update_apply, g3]
    · simp [Function.update_apply]
    · simp [Function.update_apply]
    · simp [Function.update_apply]
    · exact ⟨0, 1, by simp [Function.update_apply], by simp [Function.update_apply], Or.inl rfl,
        by simp, by simp, by simp⟩
    · intro y _ _; simp [hσm]
    · intro f hf; omega
    · exact Set.Subset.rfl
    · intro f hf; omega
  · intro j σ1 r1 hj hl hI
    exact mrp_dims_round A hS hd hRho hNt hZ hc hcnn hDle (by omega) (by omega) hwsum hS5 hj hI hl
  · intro σ1 r1 _ hI; exact hI
  · intro j σ1 r1 hj hl hI
    refine ⟨?_, ?_, reads_reg (by simp [oracleNativeRegisterExpr])⟩
    · simp [Expr.Safe, hI.g16, abs_le]
    · simp [Expr.val, hI.g16]
  intro σ1 r1 hI
  obtain ⟨Z, D, hz, hd', hz01, hzi, hdb, hdp⟩ := hI.fl
  have nat_le : ∀ k : ℕ, k ≤ lim.space → (k : ℤ) ≤ lim.word := fun k hk => le_trans (by exact_mod_cast hk) hspw
  set Wt := ∑ f ∈ Finset.range F, (mrpC R f*(5^(R.nf f)+R.Df f)+mrpSc R f) with hWt
  have hterm : ∀ g : ℕ → ℕ, (∀ f, g f ≤ mrpC R f*(5^(R.nf f)+R.Df f)+mrpSc R f) →
      ∑ f ∈ Finset.range F, g f ≤ Wt := fun g hg => mrp_partial g _ hg le_rfl
  have hA := hterm (fun f => mrpC R f*5^(R.nf f)) (fun f => by nlinarith [Nat.zero_le (mrpSc R f), Nat.zero_le (mrpC R f*R.Df f)])
  have hB := hterm (fun f => R.Df f*mrpC R f) (fun f => by nlinarith [Nat.zero_le (mrpSc R f), Nat.zero_le (mrpC R f*5^(R.nf f))])
  have hC := hterm (fun f => mrpSc R f) (fun f => by nlinarith [Nat.zero_le (mrpC R f*(5^(R.nf f)+R.Df f))])
  have hrrsp : rr+3 ≤ lim.space := by omega
  have hsub := hI.lv
  have hAw := nat_le _ (by omega : ∑ f ∈ Finset.range F, mrpC R f*5^(R.nf f) ≤ lim.space)
  have hBw := nat_le _ (by omega : ∑ f ∈ Finset.range F, R.Df f*mrpC R f ≤ lim.space)
  have hCw := nat_le _ (by omega : ∑ f ∈ Finset.range F, mrpSc R f ≤ lim.space)
  refine IEnds.ngkStoreV rr (((∑ f ∈ Finset.range F, mrpC R f*5^(R.nf f) : ℕ)) : ℤ)
    (by simp [Expr.val, hI.g26]) (by simp [Expr.val, hI.g48]) (by simp [Expr.Safe, hI.g26, abs_le] <;> omega)
    (by simp [Expr.Safe]) (by omega) (reads_reg (by simp [oracleNativeRegisterExpr]))
    (reads_reg (by simp [oracleNativeRegisterExpr])) (by simp [Expr.cost] <;> omega) ?_
  refine IEnds.ngkStoreV (rr+1) (((∑ f ∈ Finset.range F, R.Df f*mrpC R f : ℕ)) : ℤ)
    (by simp [Expr.val, hI.g26, Function.update_apply]) (by simp [Expr.val, hI.g49])
    (by simp [Expr.Safe, hI.g26, abs_le] <;> omega) (by simp [Expr.Safe]) (by omega)
    (reads_reg (by simp [oracleNativeRegisterExpr])) (reads_reg (by simp [oracleNativeRegisterExpr]))
    (by simp [Expr.cost] <;> omega) ?_
  refine IEnds.ngkStoreV (rr+2) (((∑ f ∈ Finset.range F, mrpSc R f : ℕ)) : ℤ)
    (by simp [Expr.val, hI.g26, Function.update_apply]) (by simp [Expr.val, hI.g50])
    (by simp [Expr.Safe, hI.g26, abs_le] <;> omega) (by simp [Expr.Safe]) (by omega)
    (reads_reg (by simp [oracleNativeRegisterExpr])) (reads_reg (by simp [oracleNativeRegisterExpr]))
    (by simp [Expr.cost] <;> omega) ?_
  refine IEnds.mono (mrp_ite31 (F := F) (Df := R.Df) (Z := Z) (D := D) hS (by simpa using hz)
    (by simpa using hd') hz01 hzi hdp (le_refl 60)) ?_ ?_
  · simp [Expr.cost, Cond.cost]; omega
  rintro σ' r' ⟨rfl, rfl⟩
  have hs : ∀ y, y ≠ rr → y ≠ rr+1 → y ≠ rr+2 → (Function.update (Function.update (Function.update σ1.mem rr
      ((∑ f ∈ Finset.range F, mrpC R f*5^(R.nf f) : ℕ) : ℤ)) (rr+1) ((∑ f ∈ Finset.range F, R.Df f*mrpC R f : ℕ) : ℤ))
      (rr+2) ((∑ f ∈ Finset.range F, mrpSc R f : ℕ) : ℤ)) y = σ1.mem y := by
    intro y h1 h2 h3; simp [Function.update_apply, h1, h2, h3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp [Function.update_apply, show i ≠ 31 by omega, hI.o i hi]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · intro y h1 h2 h3
    simp only []
    rw [hs y (by omega) (by omega) (by omega)]
    exact hI.m1 y h2 h3
  · intro f hf
    obtain ⟨e1, e2, e3, e4⟩ := hI.m2 f hf
    simp only []
    rw [hs _ (by omega) (by omega) (by omega), hs _ (by omega) (by omega) (by omega),
      hs _ (by omega) (by omega) (by omega), hs _ (by omega) (by omega) (by omega)]
    exact ⟨e1, e2, e3, e4⟩
  · exact hI.lv.trans (fun z hz => by simp [hz])
  · simp
  · simp
  · simp
  · intro f hf
    obtain ⟨e1, e2, e3, e4⟩ := hI.lv2 f hf
    have up : ∀ {z : ℤ}, z ∈ r1 → z ∈ insert (((rr+2 : ℕ)) : ℤ) (insert (((rr+1 : ℕ)) : ℤ) (insert ((rr : ℕ) : ℤ) r1)) :=
      fun h => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ h))
    exact ⟨up e1, up e2, up e3, up e4⟩

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunP5Fam` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: block `dims`, the family form

POST SHAPE of `dims` (`mrp_dims`): from registers `3 us, 16 F, 24 L, 26 rr, 29 sm, 30 kt` and
`σ.mem = mem`, `live ⊆ r`:
* registers `< 31`, `31 < i < 39` and `> 52` unchanged, `loc 31 = ∏ f, din f` (`h2Q3MDin`);
* memory: `rr = Σ cat·5^n`, `rr+1 = Σ din·cat`, `rr+2 = Σ h2Q3MScr n L`
  (`cat f = |catalog (uact f).j|`); per unit `f`: `sm+f` and `sm+2F+f` hold `din f`, `sm+3F+3f+1`
  holds `cat f`, `sm+6F+2f+1` holds `5^n f`; everything outside `[rr,rr+3) ∪ [sm,sm+8F) ∪
  [kt, kt+Σ scr)` is unchanged; live: `live ⊆ r'`, and the cells above are live.
Cost `60·Σ_f h2Q3MScr n_f L + 100`.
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

variable {F : ℕ} {fam : Mix.UnitFam F} {pol : fam.Policy} {cl : fam.Cls} {mem : ℕ → ℤ}
  {live : Set ℤ} {us top : ℕ}

/-- The catalog size of a unit. -/
def mrpCat (fam : Mix.UnitFam F) (pol : fam.Policy) (cl : fam.Cls) (f : Fin F) : ℕ :=
  ((fam.U f).catalog (fam.uact pol cl f).j).length

theorem mrp_cat_cell (hU : H2Q3MUnits fam pol cl mem live us top) (f : Fin F) :
    mem (us+f.val*m3ctxW fam.L+5) = ((mrpCat fam pol cl f : ℕ) : ℤ) := by
  obtain ⟨catJ, catL, hcseg, hcin, -⟩ := (hU f).1
  have := hcseg 5 (by simp [h2Q3SCtxWords])
  rw [← m3ctxW_eq]
  simpa [h2Q3SCtxWords, mrpCat] using this

theorem mrp_din_le (cl : fam.Cls) (f : Fin F) : h2Q3MDin fam cl f ≤ 5^((fam.U f).n) := by
  unfold h2Q3MDin h2Q3MProf
  calc _ ≤ (allWords (fam.U f).n).length := List.length_filter_le _ _
    _ = _ := length_allWords _

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
/-- **dims**: the block `h2q3mrDims`, from the unit contexts. -/
theorem mrp_dims (A : H2Q3MAddr) (hS : Std lim) (hd : d+1 < lim.depth)
    (hRho : P[A.run+2]? = some h2q3m3Rho) (hNt : P[A.run+3]? = some (h2q3m3Ntab (A.run+4)))
    (hZ : P[A.run+4]? = some h2q3m3Zero) {rr sm kt : ℕ} {σ : State}
    (hU : H2Q3MUnits fam pol cl mem live us top) (hF : 1 ≤ F) (htop : top ≤ rr)
    (hrr : rr+3 ≤ sm) (hsm : sm+8*F ≤ kt)
    (hwsum : kt+∑ f, (mrpCat fam pol cl f*(5^((fam.U f).n)+h2Q3MDin fam cl f)+
      h2Q3MScr (fam.U f).n fam.L) ≤ lim.space)
    (hS5 : ((5^((∑ f, (fam.U f).n)+1) : ℕ) : ℤ) ≤ lim.word)
    (hσm : σ.mem = mem) (g3 : σ.loc 3 = us) (g16 : σ.loc 16 = F) (g24 : σ.loc 24 = fam.L)
    (g26 : σ.loc 26 = rr) (g29 : σ.loc 29 = sm) (g30 : σ.loc 30 = kt) :
    IEnds lim P d (h2q3mrDims A) σ live (60*(∑ f, h2Q3MScr (fam.U f).n fam.L)+100) fun σ' r' =>
      (∀ i, (i < 31 ∨ (31 < i ∧ i < 39) ∨ 52 < i) → σ'.loc i = σ.loc i) ∧
      σ'.loc 31 = ((∏ f, h2Q3MDin fam cl f : ℕ) : ℤ) ∧
      σ'.mem rr = ((∑ f, mrpCat fam pol cl f*5^((fam.U f).n) : ℕ) : ℤ) ∧
      σ'.mem (rr+1) = ((∑ f, h2Q3MDin fam cl f*mrpCat fam pol cl f : ℕ) : ℤ) ∧
      σ'.mem (rr+2) = ((∑ f, h2Q3MScr (fam.U f).n fam.L : ℕ) : ℤ) ∧
      (∀ y, (y < rr ∨ rr+3 ≤ y) → (y < sm ∨ sm+8*F ≤ y) →
        (y < kt ∨ kt+∑ f, h2Q3MScr (fam.U f).n fam.L ≤ y) → σ'.mem y = mem y) ∧
      (∀ f : Fin F, σ'.mem (sm+f.val) = (h2Q3MDin fam cl f : ℕ) ∧
        σ'.mem (sm+2*F+f.val) = (h2Q3MDin fam cl f : ℕ) ∧
        σ'.mem (sm+3*F+3*f.val+1) = (mrpCat fam pol cl f : ℕ) ∧
        σ'.mem (sm+6*F+2*f.val+1) = ((5^((fam.U f).n) : ℕ) : ℤ)) ∧
      live ⊆ r' ∧ ((rr : ℕ) : ℤ) ∈ r' ∧ ((rr+1 : ℕ) : ℤ) ∈ r' ∧ ((rr+2 : ℕ) : ℤ) ∈ r' ∧
      (∀ f : Fin F, ((sm+f.val : ℕ) : ℤ) ∈ r' ∧ ((sm+2*F+f.val : ℕ) : ℤ) ∈ r' ∧
        ((sm+3*F+3*f.val+1 : ℕ) : ℤ) ∈ r' ∧ ((sm+6*F+2*f.val+1 : ℕ) : ℤ) ∈ r') := by
  have hcx := m3fam_ctx hU (ws := kt) (by omega)
  have hn : ∀ f : Fin F, (m3R fam mem us kt).nf f.val = (fam.U f).n := fun f => m3fam_nf hU f.val f.isLt
  have hD : ∀ f : Fin F, (m3R fam mem us kt).Df f.val = h2Q3MDin fam cl f := fun f => m3fam_Df hU f.val f.isLt
  have hC : ∀ f : Fin F, mrpC (m3R fam mem us kt) f.val = mrpCat fam pol cl f := fun f => by
    unfold mrpC; simp only [m3R]; rw [mrp_cat_cell hU f]; simp
  have hSc : ∀ f : Fin F, mrpSc (m3R fam mem us kt) f.val = h2Q3MScr (fam.U f).n fam.L := fun f => by
    unfold mrpSc; rw [hn f]; rfl
  have hlast : us+F*m3ctxW fam.L ≤ rr := by
    have hF' : F-1 < F := by omega
    have := (m3fam_rd hU (F-1) hF').top_
    have hLL : (fam.U ⟨F-1, hF'⟩).L = fam.L := fam.hL _
    rw [hLL, m3ctxW_eq] at this
    have e : F*m3ctxW fam.L = (F-1)*m3ctxW fam.L+m3ctxW fam.L := by
      rw [← Nat.succ_mul]; congr 1; omega
    omega
  have hst := mrp_dims_R A hS hd hRho hNt hZ (R := m3R fam mem us kt) (rr := rr) (sm := sm) (kt := kt)
    hcx (fun f hf => by
      have := mrp_cat_cell hU ⟨f, hf⟩
      show 0 ≤ mem (us+f*m3ctxW fam.L+5)
      rw [this]; positivity)
    (fun f hf => by
      have := mrp_din_le cl ⟨f, hf⟩
      rw [← hD ⟨f, hf⟩, ← hn ⟨f, hf⟩] at this; exact this)
    hrr hsm hlast (by
      rw [Finset.sum_range]
      convert hwsum using 3 with f
      rw [hC f, hn f, hD f, hSc f]) (by
      rw [Finset.sum_range]; simpa [hn] using hS5) (σ := σ) (by rw [hσm]; rfl) g3 g16 g24 g26 g29 g30
  have eA : ∑ f ∈ Finset.range F, mrpC (m3R fam mem us kt) f*5^((m3R fam mem us kt).nf f) =
      ∑ f, mrpCat fam pol cl f*5^((fam.U f).n) := by
    rw [Finset.sum_range]; exact Finset.sum_congr rfl (fun f _ => by rw [hC f, hn f])
  have eB : ∑ f ∈ Finset.range F, (m3R fam mem us kt).Df f*mrpC (m3R fam mem us kt) f =
      ∑ f, h2Q3MDin fam cl f*mrpCat fam pol cl f := by
    rw [Finset.sum_range]; exact Finset.sum_congr rfl (fun f _ => by rw [hC f, hD f])
  have eC : ∑ f ∈ Finset.range F, mrpSc (m3R fam mem us kt) f = ∑ f, h2Q3MScr (fam.U f).n fam.L := by
    rw [Finset.sum_range]; exact Finset.sum_congr rfl (fun f _ => by rw [hSc f])
  have eP : ∏ f ∈ Finset.range F, (m3R fam mem us kt).Df f = ∏ f, h2Q3MDin fam cl f := by
    rw [Finset.prod_range]; exact Finset.prod_congr rfl (fun f _ => by rw [hD f])
  rw [eC] at hst
  refine hst.mono le_rfl ?_
  rintro σ' r' ⟨l, p31, pA, pB, pC, pm, p2, lv, c0, c1, c2, c3⟩
  rw [eA] at pA
  rw [eB] at pB
  rw [eP] at p31
  refine ⟨l, p31, pA, pB, pC, ?_, ?_, lv, c0, c1, c2, ?_⟩
  · intro y h1 h2 h3; rw [pm y h1 h2 h3]; exact hσm ▸ rfl
  · intro f
    obtain ⟨e1, e2, e3, e4⟩ := p2 f.val f.isLt
    rw [hD f] at e1 e2; rw [hC f] at e3; rw [hn f] at e4
    exact ⟨e1, e2, e3, e4⟩
  · intro f; exact c3 f.val f.isLt

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunU1Defs` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: block `units` (corrected product), definitions and frame lemmas

Spec problem found (reported to main): the original `h2q3mrUnits` multiplies `OUT` inside the loop,
so a partial product `∏_{f<j} dout_f` (later zeroed by `dout_z = 0`) can exceed `lim.word`.
The block `mrpUnits` here computes the product after the loop, only when no `dout` is `0`.
Replacement text for `h2q3mrUnits` in MargRunFmt (the loop line `.ite (.lt (v 44) (k 1)) ...`
becomes `.ite (.lt (v 44) (k 1)) (.set 46 (k 1)) .skip`, and the epilogue is the `.ite` below):
see `mrpUnits`.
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

/-- The round of the `units` loop (the body of `for 40`). -/
def mrpUnitsBody (A : H2Q3MAddr) : Stmt :=
    .set 47 (M (v 29 +' k 3 *' v 16 +' k 3 *' v 40 +' k 1)) ;;
    .set 48 (M (v 29 +' k 6 *' v 16 +' k 2 *' v 40 +' k 1)) ;;
    .set 49 (M (v 29 +' v 40)) ;; .set 50 (M (v 25 +' v 40)) ;;
    .call A.keyTab [v 41, v 50, v 42, v 33] 44 ;;
    .store (v 29 +' v 16 +' v 40) (v 44) ;;
    .store (v 29 +' k 3 *' v 16 +' k 3 *' v 40) (v 43) ;;
    .store (v 29 +' k 3 *' v 16 +' k 3 *' v 40 +' k 2) (v 44) ;;
    .store (v 29 +' k 6 *' v 16 +' k 2 *' v 40) (v 42) ;;
    .call A.umap [v 41, v 42, v 43, v 33] 39 ;;
    .ite (.lt (v 44) (k 1)) (.set 46 (k 1)) .skip ;;
    .set 42 (v 42 +' v 47 *' v 48) ;; .set 43 (v 43 +' v 49 *' v 47) ;;
    .set 41 (v 41 +' (k 14 +' k 3 *' v 24))

/-- UNITS, corrected: `OUT = ∏ dout` is formed after the loop, only if no `dout` is `0`. -/
def mrpUnits (A : H2Q3MAddr) : Stmt :=
  .set 41 (v 3) ;; .set 42 (v 30) ;; .set 43 (v 32) ;; .set 45 (k 1) ;; .set 46 (k 0) ;;
  Stmt.for 40 (v 16) (mrpUnitsBody A) ;;
  .ite (.lt (k 0) (v 46)) (.set 34 (k 0))
    (.set 34 (k 1) ;; Stmt.for 40 (v 16) (.set 34 (v 34 *' M (v 29 +' v 16 +' v 40))))

section

variable {U : UnitSpec}

theorem mru_slots_len (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : Ac.Sample) :
    (h2Q3MSlots U Ac ρ S).length ≤ (U.catalog Ac.j).length*5^U.n := by
  classical
  unfold h2Q3MSlots
  rw [List.length_flatMap]
  have h1 : ∀ p : Fin (U.catalog Ac.j).length,
      ((((allWords U.n).filter fun γ => ∃ ω ∈ S p, Ac.KeyFits ρ p ω (γ, Ac.canonKey ρ)).map
        fun γ => (p.val, h2Q3WordCode γ))).length ≤ 5^U.n := fun p => by
    rw [List.length_map]
    exact le_trans (List.length_filter_le _ _) (by rw [length_allWords])
  calc _ ≤ ((List.finRange (U.catalog Ac.j).length).map fun _ => 5^U.n).sum := by
        apply List.sum_le_sum
        intro p hp
        exact h1 p
    _ = _ := by simp

theorem mru_pw_le (n L : ℕ) : 5^n ≤ h2Q3SUnitWord n L := by
  unfold h2Q3SUnitWord
  have h1 : 5^n ≤ 2^(14*n) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) n
  have h2 : 2^(14*n) ≤ 2^(14*n+10) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 1 ≤ (n+2)^(L+8) := Nat.one_le_pow _ _ (by omega)
  calc 5^n ≤ 2^(14*n+10) := le_trans h1 h2
    _ = 1*2^(14*n+10) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h3

theorem mru_prof_le (U : UnitSpec) (ρ : Fin (U.L+1) → ℕ) : (h2Q3MProf U ρ).length ≤ 5^U.n := by
  unfold h2Q3MProf
  calc _ ≤ (allWords U.n).length := List.length_filter_le _ _
    _ = _ := length_allWords _

/-- The tables of one unit: slot table at `kt`, map table at `um`, in memory `μ`, live in `r`. -/
def MruTabs (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : Ac.Sample) (μ : ℕ → ℤ)
    (r : Set ℤ) (kt um : ℕ) : Prop :=
  H2Q3MKeyTab U Ac ρ S μ kt ∧
  H2Q3SIn r 0 (kt+(U.catalog Ac.j).length*5^U.n) kt ((U.catalog Ac.j).length*5^U.n) ∧
  (∀ (i : Fin (h2Q3MProf U ρ).length) (p : Ac.Pre),
    μ (um+i.val*(U.catalog Ac.j).length+p.val) = h2Q3MMap U Ac ρ S ((h2Q3MProf U ρ).get i) p) ∧
  H2Q3SIn r 0 (um+(h2Q3MProf U ρ).length*(U.catalog Ac.j).length) um
    ((h2Q3MProf U ρ).length*(U.catalog Ac.j).length)

theorem mru_kt_frame {Ac : UnitAct U} {ρ : Fin (U.L+1) → ℕ} {S : Ac.Sample} {μ μ' : ℕ → ℤ} {kt : ℕ}
    (h : H2Q3MKeyTab U Ac ρ S μ kt)
    (hk : ∀ y, kt ≤ y → y < kt+(U.catalog Ac.j).length*5^U.n → μ' y = μ y) :
    H2Q3MKeyTab U Ac ρ S μ' kt := by
  intro p γ
  have hc := h2q3m5_code_lt γ
  have hp : p.val < (U.catalog Ac.j).length := p.isLt
  have : p.val*5^U.n+h2Q3WordCode γ < (U.catalog Ac.j).length*5^U.n := by nlinarith
  rw [hk _ (by omega) (by omega)]; exact h p γ

theorem MruTabs.frame {Ac : UnitAct U} {ρ : Fin (U.L+1) → ℕ} {S : Ac.Sample} {μ μ' : ℕ → ℤ}
    {r r' : Set ℤ} {kt um : ℕ} (h : MruTabs U Ac ρ S μ r kt um) (hr : r ⊆ r')
    (hk : ∀ y, kt ≤ y → y < kt+(U.catalog Ac.j).length*5^U.n → μ' y = μ y)
    (hu : ∀ y, um ≤ y → y < um+(h2Q3MProf U ρ).length*(U.catalog Ac.j).length → μ' y = μ y) :
    MruTabs U Ac ρ S μ' r' kt um := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun p γ => ?_, h2q3s7c_in_mono h2 hr le_rfl, fun i p => ?_, h2q3s7c_in_mono h4 hr le_rfl⟩
  · have hc := h2q3m5_code_lt γ
    have hp : p.val < (U.catalog Ac.j).length := p.isLt
    have : p.val*5^U.n+h2Q3WordCode γ < (U.catalog Ac.j).length*5^U.n := by nlinarith
    rw [hk _ (by omega) (by omega)]; exact h1 p γ
  · have hi := i.isLt
    have hp : p.val < (U.catalog Ac.j).length := p.isLt
    have : i.val*(U.catalog Ac.j).length+p.val < (h2Q3MProf U ρ).length*(U.catalog Ac.j).length := by
      nlinarith
    rw [hu _ (by omega) (by omega)]; exact h3 i p

/-- The sample data of a unit persists when memory below `top` is unchanged. -/
theorem mru_smpAt_frame {Ac : UnitAct U} {S : Ac.Sample} {μ μ' : ℕ → ℤ} {r r' : Set ℤ} {sb top top' : ℕ}
    (h : H2Q3MSmpAt U Ac S μ r sb top) (hSame : ∀ z < top, μ' z = μ z) (hr : r ⊆ r')
    (ht : top ≤ top') : H2Q3MSmpAt U Ac S μ' r' sb top' := by
  obtain ⟨i1, i2⟩ := h
  refine ⟨h2q3s7c_in_mono i1 hr ht, fun p => ?_⟩
  obtain ⟨ptr, s1, s2, i3⟩ := i2 p
  have b1 := i1.2.1
  have b3 := i3.2.1
  have hp : p.val < (U.catalog Ac.j).length := p.isLt
  refine ⟨ptr, s1.congr fun i hi => hSame _ ?_, s2.congr fun i hi => hSame _ ?_,
    h2q3s7c_in_mono i3 hr ht⟩
  · simp at hi; omega
  · simp at hi; omega

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunU2Ite` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: block `units`, the zero flag and the product loop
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

/-- The load of a register-computed address. -/
theorem mru_ld {σ : State} {e : Expr} {a : ℕ} (h : e.val σ = (a : ℤ)) : (M e).val σ = σ.mem a := by
  simp only [Expr.val, h]; rw [Int.toNat_natCast]

/-- The zero flag of a round. -/
theorem mru_ite46 {σ : State} {r : Set ℤ} {T Z0 x : ℕ} (hS : Std lim)
    (g44 : σ.loc 44 = x) (g46 : σ.loc 46 = Z0) (hZ01 : Z0 = 0 ∨ Z0 = 1) (hx : (x : ℤ) ≤ lim.word)
    (hT : 20 ≤ T) :
    IEnds lim P d (.ite (.lt (v 44) (k 1)) (.set 46 (k 1)) .skip) σ r T fun σ' r' =>
      σ' = ⟨Function.update σ.loc 46 (((if x = 0 then 1 else Z0 : ℕ)) : ℤ), σ.mem⟩ ∧ r' = r := by
  have hspw := hS.space_le
  have hc100 := hS.const_le
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, g44, abs_le]; omega)
    (condReads_reg (a := v 44) (b := k 1) (by simp [oracleNativeRegisterExpr])
      (by simp [oracleNativeRegisterExpr])).1 ?_ ?_ (by simp [Cond.cost, Expr.cost]; omega)
  · intro hc
    have hc' : x = 0 := by simp [Cond.Holds, Expr.val, Op.eval, g44] at hc; omega
    refine IEnds.ngkSetLV (1 : ℤ) (by simp [Expr.val]) (by simp [Expr.Safe]; omega) trivial
      (by simp [Expr.cost]; omega) ⟨?_, rfl⟩
    simp [hc']
  · intro hc
    have hc' : x ≠ 0 := by simp [Cond.Holds, Expr.val, Op.eval, g44] at hc; omega
    refine IEnds.skip ⟨?_, rfl⟩
    simp only [hc', ite_false]
    rcases σ with ⟨l, m⟩
    simp only at g46 ⊢
    congr 1
    funext i
    by_cases h : i = 46
    · subst h; simp [g46]
    · simp [Function.update_apply, h]

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunU3Round` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: block `units`, one round (unit `j`)

Round shape (`mru_round`): registers `16 F, 24 L, 25 sbt, 29 sm, 33 sc, 40 j, 41 u, 42 kt_j, 43 um_j,
46 Z`; loads `sm+3F+3j+1 = cat`, `sm+6F+2j+1 = 5^n`, `sm+j = din`, `sbt+j = sb`. Writes the slot table
at `[kt_j, kt_j+cat·5^n)`, the map at `[um_j, um_j+din·cat)`, scratch `[sc, sc+scr)`, and
`sm+F+j = dout`, `sm+3F+3j = um_j`, `sm+3F+3j+2 = dout`, `sm+6F+2j = kt_j`.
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
/-- One round of the `units` loop. -/
theorem mru_round (A : H2Q3MAddr) {c4 c5 : ℕ} (hKT : H2Q3MKeyTabSpec c4 A P)
    (hUM : H2Q3MUmapSpec c5 A P) (hS : Std lim) (hd : d+3 ≤ lim.depth)
    {U : UnitSpec} {Ac : UnitAct U} {ρ : Fin (U.L+1) → ℕ} {S : Ac.Sample} {σ : State} {r : Set ℤ}
    {F j sm sbt sc u top ktj umj Z sb T : ℕ}
    (hword : ((h2Q3SUnitWord U.n U.L : ℕ) : ℤ) ≤ lim.word)
    (g16 : σ.loc 16 = F) (g24 : σ.loc 24 = U.L) (g25 : σ.loc 25 = sbt) (g29 : σ.loc 29 = sm)
    (g33 : σ.loc 33 = sc) (g40 : σ.loc 40 = j) (g41 : σ.loc 41 = u) (g42 : σ.loc 42 = ktj)
    (g43 : σ.loc 43 = umj) (g46 : σ.loc 46 = Z) (hZ01 : Z = 0 ∨ Z = 1)
    (m47 : σ.mem (sm+3*F+3*j+1) = ((U.catalog Ac.j).length : ℕ))
    (m48 : σ.mem (sm+6*F+2*j+1) = ((5^U.n : ℕ) : ℤ))
    (m49 : σ.mem (sm+j) = ((h2Q3MProf U ρ).length : ℕ))
    (m50 : σ.mem (sbt+j) = (sb : ℤ))
    (L47 : ((sm+3*F+3*j+1 : ℕ) : ℤ) ∈ r) (L48 : ((sm+6*F+2*j+1 : ℕ) : ℤ) ∈ r)
    (L49 : ((sm+j : ℕ) : ℤ) ∈ r) (L50 : ((sbt+j : ℕ) : ℤ) ∈ r)
    (hctx : H2Q3SCtxAt U Ac ρ σ.mem r u top) (hbnd : H2Q3SBnd U Ac ρ)
    (hsmp : H2Q3MSmpAt U Ac S σ.mem r sb top)
    (hj : j < F) (htop : top ≤ sm) (hsm : sm+8*F ≤ ktj)
    (hk : ktj+(U.catalog Ac.j).length*5^U.n ≤ umj)
    (hu : umj+(h2Q3MProf U ρ).length*(U.catalog Ac.j).length ≤ sc)
    (hws : sc+h2Q3MScr U.n U.L ≤ lim.space) (hsbt : sbt+j < lim.space)
    (hT : c4*((U.n+1)*(U.L+2)*(((U.catalog Ac.j).length+1)*5^U.n+(∑ p : Ac.Pre, (S p).length)*2^U.n))+
      c5*((U.n+1)*(U.L+2)*(5^U.n+((h2Q3MProf U ρ).length+1)*((U.catalog Ac.j).length+1)))+600 ≤ T) :
    IEnds lim P d (mrpUnitsBody A) σ r T fun σ' r' =>
      (∀ i, i ≠ 39 → i ≠ 41 → i ≠ 42 → i ≠ 43 → i ≠ 44 → i ≠ 46 → i ≠ 47 → i ≠ 48 → i ≠ 49 →
        i ≠ 50 → σ'.loc i = σ.loc i) ∧
      σ'.loc 41 = ((u+(14+3*U.L) : ℕ) : ℤ) ∧
      σ'.loc 42 = ((ktj+(U.catalog Ac.j).length*5^U.n : ℕ) : ℤ) ∧
      σ'.loc 43 = ((umj+(h2Q3MProf U ρ).length*(U.catalog Ac.j).length : ℕ) : ℤ) ∧
      σ'.loc 46 = ((if (h2Q3MSlots U Ac ρ S).length = 0 then 1 else Z : ℕ) : ℤ) ∧
      SameOn (fun y => (y < ktj ∨ ktj+(U.catalog Ac.j).length*5^U.n ≤ y) ∧
        (y < umj ∨ umj+(h2Q3MProf U ρ).length*(U.catalog Ac.j).length ≤ y) ∧
        (y < sc ∨ sc+h2Q3MScr U.n U.L ≤ y) ∧ y ≠ sm+F+j ∧ y ≠ sm+3*F+3*j ∧
        y ≠ sm+3*F+3*j+2 ∧ y ≠ sm+6*F+2*j) σ.mem σ'.mem ∧
      σ'.mem (sm+F+j) = ((h2Q3MSlots U Ac ρ S).length : ℕ) ∧ σ'.mem (sm+3*F+3*j) = (umj : ℤ) ∧
      σ'.mem (sm+3*F+3*j+2) = ((h2Q3MSlots U Ac ρ S).length : ℕ) ∧
      σ'.mem (sm+6*F+2*j) = (ktj : ℤ) ∧ r ⊆ r' ∧
      ((sm+F+j : ℕ) : ℤ) ∈ r' ∧ ((sm+3*F+3*j : ℕ) : ℤ) ∈ r' ∧ ((sm+3*F+3*j+2 : ℕ) : ℤ) ∈ r' ∧
      ((sm+6*F+2*j : ℕ) : ℤ) ∈ r' ∧ MruTabs U Ac ρ S σ'.mem r' ktj umj := by
  have hspw := hS.space_le
  have hc100 := hS.const_le
  have hlim : H2Q3SUnitLim U lim (d+1) 2 := ⟨hS, by omega, hword⟩
  have hsbw : sb+2*(U.catalog Ac.j).length ≤ top := hsmp.1.2.1
  have hscr : 0 ≤ h2Q3MScr U.n U.L := Nat.zero_le _
  have hu41 : u+(14+3*U.L) ≤ top := by
    obtain ⟨cJ, cL, -, hin, -⟩ := hctx
    have := hin.2.1
    rw [m3ctxW_eq] at this; exact this
  generalize hK : c4*((U.n+1)*(U.L+2)*(((U.catalog Ac.j).length+1)*5^U.n+
    (∑ p : Ac.Pre, (S p).length)*2^U.n)) = K at hT
  generalize hK' : c5*((U.n+1)*(U.L+2)*(5^U.n+((h2Q3MProf U ρ).length+1)*
    ((U.catalog Ac.j).length+1))) = K' at hT
  unfold mrpUnitsBody
  have hcat1 : ((U.catalog Ac.j).length : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : (U.catalog Ac.j).length ≤ lim.space)) hspw
  have hkw : ((ktj+(U.catalog Ac.j).length*5^U.n : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by omega : ktj+(U.catalog Ac.j).length*5^U.n ≤ lim.space)) hspw
  have huw : ((umj+(h2Q3MProf U ρ).length*(U.catalog Ac.j).length : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by omega : umj+(h2Q3MProf U ρ).length*(U.catalog Ac.j).length ≤ lim.space)) hspw
  have hew : ∀ k : ℕ, k ≤ lim.space → (k : ℤ) ≤ lim.word := fun k hk => le_trans (by exact_mod_cast hk) hspw
  have e47 : ((sm : ℤ)+3*F+3*j+1) = ((sm+3*F+3*j+1 : ℕ) : ℤ) := by push_cast; ring
  refine IEnds.ngkSetV (((U.catalog Ac.j).length : ℕ) : ℤ)
    (by rw [mru_ld (a := sm+3*F+3*j+1) (by simp [Expr.val, Op.eval, g29, g16, g40]; try (push_cast; ring))]; exact m47)
    (by ngk_side [g29, g16, g40]) (by ngk_side [g29, g16, g40, L47]) (by simp [Expr.cost]; omega) ?_
  refine IEnds.ngkSetV (((5^U.n : ℕ)) : ℤ)
    (by rw [mru_ld (a := sm+6*F+2*j+1) (by simp [Expr.val, Op.eval, g29, g16, g40, Function.update_apply]; try (push_cast; ring))]; exact m48)
    (by ngk_side [g29, g16, g40]) (by ngk_side [g29, g16, g40, L48]) (by simp [Expr.cost]; omega) ?_
  refine IEnds.ngkSetV (((h2Q3MProf U ρ).length : ℕ) : ℤ)
    (by rw [mru_ld (a := sm+j) (by simp [Expr.val, Op.eval, g29, g16, g40, Function.update_apply]; try (push_cast; ring))]; exact m49)
    (by ngk_side [g29, g16, g40]) (by ngk_side [g29, g16, g40, L49]) (by simp [Expr.cost]; omega) ?_
  refine IEnds.ngkSetV (sb : ℤ)
    (by rw [mru_ld (a := sbt+j) (by simp [Expr.val, Op.eval, g25, g40, Function.update_apply]; try (push_cast; ring))]; exact m50)
    (by ngk_side [g25, g40]) (by ngk_side [g25, g40, L50]) (by simp [Expr.cost]; omega) ?_
  have hkt0 : top ≤ ktj := by omega
  have hkc : ktj+(U.catalog Ac.j).length*5^U.n ≤ sc := by omega
  refine IEnds.mrpCallThen (r := r) (p := A.keyTab) (x := 44)
    (hp := (hKT lim (d+1) U Ac ρ S σ.mem r u top sb ktj sc hlim hctx hbnd hsmp hkt0 hkc hws).mono
      (T' := K) (le_of_eq hK) (fun _ _ _ h => h)) ?_ ?_ ?_ (by omega)
    (by simp [Expr.cost]; omega) ?_
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> ngk_side [g41, g42, g33, g16, g24, g25, g29, g40]
  · simp [Expr.val, g41, g42, g33, Function.update_apply]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> exact reads_reg (by simp [oracleNativeRegisterExpr])
  rintro ret μ1 r1 ⟨hret, hS1, hr1, hin1, hkt1⟩
  subst hret
  have hdo := mru_slots_len U Ac ρ S
  have hdow : (((h2Q3MSlots U Ac ρ S).length : ℕ) : ℤ) ≤ lim.word :=
    hew _ (by have := Nat.mul_le_mul_left ((U.catalog Ac.j).length) (Nat.one_le_pow U.n 5 (by norm_num)); omega)
  have hsmF : sm+6*F+2*j+1 < lim.space := by omega
  refine IEnds.ngkStoreV (sm+F+j) (((h2Q3MSlots U Ac ρ S).length : ℕ) : ℤ)
    (by simp [Expr.val, Op.eval, g29, g16, g40, Function.update_apply])
    (by simp [Expr.val, Function.update_apply]) (by ngk_side [g29, g16, g40]) (by ngk_side [])
    (by omega) (reads_reg (by simp [oracleNativeRegisterExpr])) (reads_reg (by simp [oracleNativeRegisterExpr]))
    (by simp [Expr.cost]; omega) ?_
  refine IEnds.ngkStoreV (sm+3*F+3*j) (umj : ℤ)
    (by simp [Expr.val, Op.eval, g29, g16, g40, Function.update_apply])
    (by simp [Expr.val, Function.update_apply, g43]) (by ngk_side [g29, g16, g40]) (by ngk_side [g43])
    (by omega) (reads_reg (by simp [oracleNativeRegisterExpr])) (reads_reg (by simp [oracleNativeRegisterExpr]))
    (by simp [Expr.cost]; omega) ?_
  refine IEnds.ngkStoreV (sm+3*F+3*j+2) (((h2Q3MSlots U Ac ρ S).length : ℕ) : ℤ)
    (by simp [Expr.val, Op.eval, g29, g16, g40, Function.update_apply])
    (by simp [Expr.val, Function.update_apply]) (by ngk_side [g29, g16, g40]) (by ngk_side [])
    (by omega) (reads_reg (by simp [oracleNativeRegisterExpr])) (reads_reg (by simp [oracleNativeRegisterExpr]))
    (by simp [Expr.cost]; omega) ?_
  refine IEnds.ngkStoreV (sm+6*F+2*j) (ktj : ℤ)
    (by simp [Expr.val, Op.eval, g29, g16, g40, Function.update_apply])
    (by simp [Expr.val, Function.update_apply, g42]) (by ngk_side [g29, g16, g40]) (by ngk_side [g42])
    (by omega) (reads_reg (by simp [oracleNativeRegisterExpr])) (reads_reg (by simp [oracleNativeRegisterExpr]))
    (by simp [Expr.cost]; omega) ?_
  set μ4 : ℕ → ℤ := Function.update (Function.update (Function.update (Function.update μ1 (sm+F+j)
    (((h2Q3MSlots U Ac ρ S).length : ℕ) : ℤ)) (sm+3*F+3*j) (umj : ℤ)) (sm+3*F+3*j+2)
    (((h2Q3MSlots U Ac ρ S).length : ℕ) : ℤ)) (sm+6*F+2*j) (ktj : ℤ) with hμ4
  set r4 : Set ℤ := insert ((sm+6*F+2*j : ℕ) : ℤ) (insert ((sm+3*F+3*j+2 : ℕ) : ℤ)
    (insert ((sm+3*F+3*j : ℕ) : ℤ) (insert ((sm+F+j : ℕ) : ℤ) r1))) with hr4
  have hμ4y : ∀ y, y ≠ sm+F+j → y ≠ sm+3*F+3*j → y ≠ sm+3*F+3*j+2 → y ≠ sm+6*F+2*j →
      μ4 y = μ1 y := by
    intro y h1 h2 h3 h4
    simp [hμ4, Function.update_apply, h1, h2, h3, h4]
  have hr14 : r1 ⊆ r4 := fun z hz => by simp [hr4, hz]
  have hlow : ∀ z, z < top → μ4 z = σ.mem z := by
    intro z hz
    rw [hμ4y z (by omega) (by omega) (by omega) (by omega)]
    exact hS1 z ⟨Or.inl (by omega), Or.inl (by omega)⟩
  have hctx4 : H2Q3SCtxAt U Ac ρ μ4 r4 u (ktj+(U.catalog Ac.j).length*5^U.n) :=
    nsr_ctxAt_frame hctx hlow (hr1.trans hr14) (by omega)
  have hkt4 : H2Q3MKeyTab U Ac ρ S μ4 ktj :=
    mru_kt_frame hkt1 (fun y h1 h2 => hμ4y y (by omega) (by omega) (by omega) (by omega))
  refine IEnds.mrpCallThen (r := r4) (p := A.umap) (x := 39)
    (hp := (hUM lim (d+1) U Ac ρ S μ4 r4 u (ktj+(U.catalog Ac.j).length*5^U.n) ktj umj sc hlim
      hctx4 hbnd hkt4 (h2q3s7c_in_mono hin1 hr14 le_rfl) (by omega) hu hws).mono
      (T' := K') (le_of_eq hK') (fun _ _ _ h => h)) ?_ ?_ ?_ (by omega)
    (by simp [Expr.cost]; omega) ?_
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> ngk_side [g41, g42, g43, g33, g16, g24, g25, g29, g40]
  · simp [Expr.val, g41, g42, g43, g33, Function.update_apply]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> exact reads_reg (by simp [oracleNativeRegisterExpr])
  rintro ret2 μ5 r5 ⟨hS5, hr5, hin5, hmap5⟩
  have hμ5y : ∀ y, (y < umj ∨ umj+(h2Q3MProf U ρ).length*(U.catalog Ac.j).length ≤ y) →
      (y < sc ∨ sc+h2Q3MScr U.n U.L ≤ y) → μ5 y = μ4 y := fun y h1 h2 => hS5 y ⟨h1, h2⟩
  have hr45 : r4 ⊆ r5 := hr5
  refine IEnds.seq 20 (mru_ite46 (x := (h2Q3MSlots U Ac ρ S).length) hS
    (by simp [Function.update_apply]) (by simp [Function.update_apply, g46]) hZ01 hdow le_rfl) ?_ (by simp [Expr.cost]; omega)
  rintro σ6 r6 ⟨rfl, rfl⟩
  have hpw : ((5^U.n : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast mru_pw_le U.n U.L) hword
  have hcw : (((U.catalog Ac.j).length : ℕ) : ℤ) ≤ lim.word := hcat1
  have hdw : (((h2Q3MProf U ρ).length : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast mru_prof_le U ρ) hpw
  have eA2 : (((U.catalog Ac.j).length : ℤ) * (5:ℤ)^U.n) = (((U.catalog Ac.j).length*5^U.n : ℕ) : ℤ) := by push_cast; ring
  have eB2 : (((h2Q3MProf U ρ).length : ℤ) * (((U.catalog Ac.j).length : ℕ) : ℤ)) = (((h2Q3MProf U ρ).length*(U.catalog Ac.j).length : ℕ) : ℤ) := by push_cast; ring
  have eA : (((U.catalog Ac.j).length : ℤ) * ((5^U.n : ℕ) : ℤ)) =
      (((U.catalog Ac.j).length*5^U.n : ℕ) : ℤ) := by push_cast; ring
  have eB : (((h2Q3MProf U ρ).length : ℤ) * (((U.catalog Ac.j).length : ℕ) : ℤ)) =
      (((h2Q3MProf U ρ).length*(U.catalog Ac.j).length : ℕ) : ℤ) := by push_cast; ring
  refine IEnds.ngkSetV ((ktj+(U.catalog Ac.j).length*5^U.n : ℕ) : ℤ)
    (by simp [Expr.val, Op.eval, g42, Function.update_apply]; try (push_cast; ring))
    (by simp [Expr.Safe, Expr.val, Op.eval, abs_le, -abs_mul, g42, Function.update_apply]; rw [eA2]; omega)
    (reads_reg (by simp [oracleNativeRegisterExpr])) (by simp [Expr.cost]; omega) ?_
  refine IEnds.ngkSetV ((umj+(h2Q3MProf U ρ).length*(U.catalog Ac.j).length : ℕ) : ℤ)
    (by simp [Expr.val, Op.eval, g43, Function.update_apply]; try (push_cast; ring))
    (by simp [Expr.Safe, Expr.val, Op.eval, abs_le, -abs_mul, g43, Function.update_apply]; rw [eB2]; omega)
    (reads_reg (by simp [oracleNativeRegisterExpr])) (by simp [Expr.cost]; omega) ?_
  refine IEnds.ngkSetLV ((u+(14+3*U.L) : ℕ) : ℤ)
    (by simp [Expr.val, Op.eval, g41, g24, Function.update_apply])
    (by simp [Expr.Safe, Expr.val, Op.eval, abs_le, -abs_mul, g41, g24, Function.update_apply]; omega)
    (reads_reg (by simp [oracleNativeRegisterExpr])) (by simp [Expr.cost]; omega) ?_
  have hcell : ∀ y, (y < umj ∨ umj+(h2Q3MProf U ρ).length*(U.catalog Ac.j).length ≤ y) →
      (y < sc ∨ sc+h2Q3MScr U.n U.L ≤ y) → μ5 y = μ4 y := hμ5y
  have n12 : sm+F+j ≠ sm+3*F+3*j := by omega
  have n13 : sm+F+j ≠ sm+3*F+3*j+2 := by omega
  have n14 : sm+F+j ≠ sm+6*F+2*j := by omega
  have n23 : sm+3*F+3*j ≠ sm+3*F+3*j+2 := by omega
  have n24 : sm+3*F+3*j ≠ sm+6*F+2*j := by omega
  have n34 : sm+3*F+3*j+2 ≠ sm+6*F+2*j := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i h39 h41 h42 h43 h44 h46 h47 h48 h49 h50
    simp [Function.update_apply, h39, h41, h42, h43, h44, h46, h47, h48, h49, h50]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · intro y hy
    obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := hy
    show μ5 y = σ.mem y
    rw [hμ5y y k2 k3, hμ4y y k4 k5 k6 k7]
    exact hS1 y ⟨k1, k3⟩
  · show μ5 (sm+F+j) = _
    rw [hμ5y _ (Or.inl (by omega)) (Or.inl (by omega)), hμ4]
    simp [Function.update_apply, n12, n13, n14]
  · show μ5 (sm+3*F+3*j) = _
    rw [hμ5y _ (Or.inl (by omega)) (Or.inl (by omega)), hμ4]
    simp [Function.update_apply, n12.symm, n23, n24]
  · show μ5 (sm+3*F+3*j+2) = _
    rw [hμ5y _ (Or.inl (by omega)) (Or.inl (by omega)), hμ4]
    simp [Function.update_apply, n13.symm, n23.symm, n34]
  · show μ5 (sm+6*F+2*j) = _
    rw [hμ5y _ (Or.inl (by omega)) (Or.inl (by omega)), hμ4]
    simp [Function.update_apply]
  · exact hr1.trans (hr14.trans hr45)
  · exact hr45 (by simp [hr4])
  · exact hr45 (by simp [hr4])
  · exact hr45 (by simp [hr4])
  · exact hr45 (by simp [hr4])
  · refine ⟨mru_kt_frame hkt1 (fun y h1 h2 => ?_), h2q3s7c_in_mono hin1 (hr14.trans hr45) le_rfl,
      hmap5, hin5⟩
    show μ5 y = μ1 y
    rw [hμ5y y (Or.inl (by omega)) (Or.inl (by omega)), hμ4y y (by omega) (by omega) (by omega) (by omega)]

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunU4Inv` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: block `units`, family-level data and the loop invariant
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

variable {F : ℕ} (fam : Mix.UnitFam F) (pol : fam.Policy) (cl : fam.Cls) (smp : fam.Smp pol)

/-- `ℕ`-indexed per-unit quantities (`0` out of range). -/
def mruCat (j : ℕ) : ℕ := if h : j < F then mrpCat fam pol cl ⟨j, h⟩ else 0
def mruPw (j : ℕ) : ℕ := if h : j < F then 5^(fam.U ⟨j, h⟩).n else 0
def mruDin (j : ℕ) : ℕ := if h : j < F then h2Q3MDin fam cl ⟨j, h⟩ else 0
def mruDout (j : ℕ) : ℕ := if h : j < F then h2Q3MDout fam pol smp cl ⟨j, h⟩ else 0
def mruScr (j : ℕ) : ℕ := if h : j < F then h2Q3MScr (fam.U ⟨j, h⟩).n fam.L else 0

def mruOff (g : ℕ → ℕ) (b j : ℕ) : ℕ := b+∑ i ∈ Finset.range j, g i

/-- The slot table of unit `j`: `kt₀ + Σ_{i<j} cat·5^n`. -/
def mruKt (kt₀ j : ℕ) : ℕ := mruOff (fun i => mruCat fam pol cl i*mruPw fam i) kt₀ j
/-- The map table of unit `j`: `um₀ + Σ_{i<j} din·cat`. -/
def mruUm (um₀ j : ℕ) : ℕ := mruOff (fun i => mruDin fam cl i*mruCat fam pol cl i) um₀ j

theorem mruCat_fin (f : Fin F) : mruCat fam pol cl f.val = mrpCat fam pol cl f := by
  simp [mruCat, f.isLt]
theorem mruPw_fin (f : Fin F) : mruPw fam f.val = 5^(fam.U f).n := by simp [mruPw, f.isLt]
theorem mruDin_fin (f : Fin F) : mruDin fam cl f.val = h2Q3MDin fam cl f := by simp [mruDin, f.isLt]
theorem mruDout_fin (f : Fin F) : mruDout fam pol cl smp f.val = h2Q3MDout fam pol smp cl f := by
  simp [mruDout, f.isLt]
theorem mruScr_fin (f : Fin F) : mruScr fam f.val = h2Q3MScr (fam.U f).n fam.L := by
  simp [mruScr, f.isLt]

end

theorem mruOff_succ (g : ℕ → ℕ) (b j : ℕ) : mruOff g b (j+1) = mruOff g b j+g j := by
  simp [mruOff, Finset.sum_range_succ]; ring

theorem mruOff_mono (g : ℕ → ℕ) (b : ℕ) {j k : ℕ} (h : j ≤ k) : mruOff g b j ≤ mruOff g b k := by
  unfold mruOff
  have := Finset.sum_le_sum_of_subset (f := g) (Finset.range_mono h)
  omega

/-- The static parameters of the block. -/
structure MruP where
  us : ℕ
  top : ℕ
  sbt : ℕ
  sm : ℕ
  kt0 : ℕ
  um0 : ℕ
  sc : ℕ
  SC : ℕ

section

variable {F : ℕ} (lim : Limits) (fam : Mix.UnitFam F) (pol : fam.Policy) (cl : fam.Cls)
  (smp : fam.Smp pol) (X : MruP) (mem : ℕ → ℤ) (live : Set ℤ)

/-- The static hypotheses of the block. -/
structure MruCfg : Prop where
  hU : H2Q3MUnits fam pol cl mem live X.us X.top
  hSmp : ∀ f : Fin F, ∃ sb : ℕ, mem (X.sbt+f.val) = (sb : ℤ) ∧ ((X.sbt+f.val : ℕ) : ℤ) ∈ live ∧
    H2Q3MSmpAt (fam.U f) (fam.uact pol cl f) (smp cl f) mem live sb X.top
  hword : ∀ f, ((h2Q3SUnitWord (fam.U f).n (fam.U f).L : ℕ) : ℤ) ≤ lim.word
  hcat : ∀ f : Fin F, mem (X.sm+3*F+3*f.val+1) = (mrpCat fam pol cl f : ℕ) ∧
    ((X.sm+3*F+3*f.val+1 : ℕ) : ℤ) ∈ live
  hpw : ∀ f : Fin F, mem (X.sm+6*F+2*f.val+1) = ((5^(fam.U f).n : ℕ) : ℤ) ∧
    ((X.sm+6*F+2*f.val+1 : ℕ) : ℤ) ∈ live
  hdin : ∀ f : Fin F, mem (X.sm+f.val) = (h2Q3MDin fam cl f : ℕ) ∧ ((X.sm+f.val : ℕ) : ℤ) ∈ live
  top_sm : X.top ≤ X.sm
  us_top : X.us ≤ X.top
  sm_kt : X.sm+8*F ≤ X.kt0
  um_eq : X.um0 = mruKt fam pol cl X.kt0 F
  sc_eq : X.sc = mruUm fam pol cl X.um0 F
  SC_eq : X.SC = ∑ i ∈ Finset.range F, mruScr fam i
  sp : X.sc+X.SC ≤ lim.space
  sbt_top : X.sbt+F ≤ X.top

/-- The loop invariant of `units` after `j` rounds. -/
structure MruInv (σ0 : State) (j : ℕ) (σ : State) (r : Set ℤ) : Prop where
  o : ∀ i, i ≠ 34 → i ≠ 39 → i ≠ 40 → i ≠ 41 → i ≠ 42 → i ≠ 43 → i ≠ 44 → i ≠ 45 → i ≠ 46 →
    i ≠ 47 → i ≠ 48 → i ≠ 49 → i ≠ 50 → σ.loc i = σ0.loc i
  g41 : σ.loc 41 = ((X.us+j*(14+3*fam.L) : ℕ) : ℤ)
  g42 : σ.loc 42 = ((mruKt fam pol cl X.kt0 j : ℕ) : ℤ)
  g43 : σ.loc 43 = ((mruUm fam pol cl X.um0 j : ℕ) : ℤ)
  fl : ∃ Z : ℕ, σ.loc 46 = Z ∧ (Z = 0 ∨ Z = 1) ∧ (Z = 0 ↔ ∀ f < j, 1 ≤ mruDout fam pol cl smp f)
  m1 : ∀ y, (y < X.kt0 ∨ mruKt fam pol cl X.kt0 j ≤ y) → (y < X.um0 ∨ mruUm fam pol cl X.um0 j ≤ y) →
    (y < X.sc ∨ X.sc+X.SC ≤ y) →
    (∀ f < j, y ≠ X.sm+F+f ∧ y ≠ X.sm+3*F+3*f ∧ y ≠ X.sm+3*F+3*f+2 ∧ y ≠ X.sm+6*F+2*f) →
    σ.mem y = mem y
  tb : ∀ f : Fin F, f.val < j →
    MruTabs (fam.U f) (fam.uact pol cl f) (fam.clsρ cl f) (smp cl f) σ.mem r
      (mruKt fam pol cl X.kt0 f.val) (mruUm fam pol cl X.um0 f.val) ∧
    σ.mem (X.sm+F+f.val) = (mruDout fam pol cl smp f.val : ℕ) ∧
    σ.mem (X.sm+3*F+3*f.val) = (mruUm fam pol cl X.um0 f.val : ℕ) ∧
    σ.mem (X.sm+3*F+3*f.val+2) = (mruDout fam pol cl smp f.val : ℕ) ∧
    σ.mem (X.sm+6*F+2*f.val) = (mruKt fam pol cl X.kt0 f.val : ℕ) ∧
    ((X.sm+F+f.val : ℕ) : ℤ) ∈ r ∧ ((X.sm+3*F+3*f.val : ℕ) : ℤ) ∈ r ∧
    ((X.sm+3*F+3*f.val+2 : ℕ) : ℤ) ∈ r ∧ ((X.sm+6*F+2*f.val : ℕ) : ℤ) ∈ r
  lv : live ⊆ r

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunU5Step` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: block `units`, the loop step in family form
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

/-- The clock of one round of `units`. -/
def mruRoundT (c4 c5 : ℕ) (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : Ac.Sample) : ℕ :=
  c4*((U.n+1)*(U.L+2)*(((U.catalog Ac.j).length+1)*5^U.n+(∑ p : Ac.Pre, (S p).length)*2^U.n))+
  c5*((U.n+1)*(U.L+2)*(5^U.n+((h2Q3MProf U ρ).length+1)*((U.catalog Ac.j).length+1)))+600

section

variable {lim : Limits} {P : Program} {d : ℕ} {F : ℕ} {fam : Mix.UnitFam F} {pol : fam.Policy}
  {cl : fam.Cls} {smp : fam.Smp pol} {X : MruP} {mem : ℕ → ℤ} {live : Set ℤ}

theorem mru_le_off (g : ℕ → ℕ) (b j : ℕ) : b ≤ mruOff g b j := by unfold mruOff; omega

set_option maxHeartbeats 8000000 in
/-- One round of `units`, in family form. -/
theorem mru_step (A : H2Q3MAddr) {c4 c5 : ℕ} (hKT : H2Q3MKeyTabSpec c4 A P)
    (hUM : H2Q3MUmapSpec c5 A P) (hS : Std lim) (hd : d+3 ≤ lim.depth)
    (cfg : MruCfg lim fam pol cl smp X mem live) {σ0 σ : State} {r : Set ℤ} {j : ℕ} (hj : j < F)
    (g16 : σ0.loc 16 = F) (g24 : σ0.loc 24 = fam.L) (g25 : σ0.loc 25 = X.sbt)
    (g29 : σ0.loc 29 = X.sm) (g33 : σ0.loc 33 = X.sc) (g40 : σ.loc 40 = j)
    (hI : MruInv fam pol cl smp X mem live σ0 j σ r) :
    IEnds lim P d (mrpUnitsBody A) σ r
      (mruRoundT c4 c5 (fam.U ⟨j, hj⟩) (fam.uact pol cl ⟨j, hj⟩) (fam.clsρ cl ⟨j, hj⟩) (smp cl ⟨j, hj⟩))
      fun σ' r' => σ'.loc 40 = j ∧
        MruInv fam pol cl smp X mem live σ0 (j+1)
          { σ' with loc := Function.update σ'.loc 40 ((j : ℤ)+1) } r' := by
  have hspw := hS.space_le
  set f : Fin F := ⟨j, hj⟩ with hf
  obtain ⟨sb, m50', L50', hsmp0⟩ := cfg.hSmp f
  obtain ⟨Z, hZ, hZ01, hZi⟩ := hI.fl
  have hkt0um : X.kt0 ≤ X.um0 := by rw [cfg.um_eq]; exact mru_le_off _ _ _
  have hum0sc : X.um0 ≤ X.sc := by rw [cfg.sc_eq]; exact mru_le_off _ _ _
  have hktj0 : X.kt0 ≤ mruKt fam pol cl X.kt0 j := mru_le_off _ _ _
  have hktS : mruKt fam pol cl X.kt0 (j+1) =
      mruKt fam pol cl X.kt0 j+mruCat fam pol cl j*mruPw fam j := mruOff_succ _ _ _
  have humS : mruUm fam pol cl X.um0 (j+1) =
      mruUm fam pol cl X.um0 j+mruDin fam cl j*mruCat fam pol cl j := mruOff_succ _ _ _
  have hktF : mruKt fam pol cl X.kt0 (j+1) ≤ X.um0 := by
    rw [cfg.um_eq]; exact mruOff_mono _ _ (by omega)
  have humF : mruUm fam pol cl X.um0 (j+1) ≤ X.sc := by
    rw [cfg.sc_eq]; exact mruOff_mono _ _ (by omega)
  have humj0 : X.um0 ≤ mruUm fam pol cl X.um0 j := mru_le_off _ _ _
  have hscr : mruScr fam j ≤ X.SC := by
    rw [cfg.SC_eq]
    exact Finset.single_le_sum (f := fun i => mruScr fam i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 hj)
  have eCat : mruCat fam pol cl j = ((fam.U f).catalog (fam.uact pol cl f).j).length :=
    mruCat_fin fam pol cl f
  have ePw : mruPw fam j = 5^(fam.U f).n := mruPw_fin fam f
  have eDin : mruDin fam cl j = (h2Q3MProf (fam.U f) (fam.clsρ cl f)).length := mruDin_fin fam cl f
  have eDout : mruDout fam pol cl smp j = (h2Q3MSlots (fam.U f) (fam.uact pol cl f)
      (fam.clsρ cl f) (smp cl f)).length := mruDout_fin fam pol cl smp f
  have eScr : mruScr fam j = h2Q3MScr (fam.U f).n (fam.U f).L := by
    rw [show j = f.val from rfl, mruScr_fin, fam.hL f]
  have eL : (fam.U f).L = fam.L := fam.hL f
  have hlow : ∀ y, y < X.kt0 → (∀ f' < j, y ≠ X.sm+F+f' ∧ y ≠ X.sm+3*F+3*f' ∧
      y ≠ X.sm+3*F+3*f'+2 ∧ y ≠ X.sm+6*F+2*f') → σ.mem y = mem y := fun y h1 h2 =>
    hI.m1 y (Or.inl h1) (Or.inl (by omega)) (Or.inl (by omega)) h2
  have hsame : ∀ z, z < X.top → σ.mem z = mem z := fun z hz =>
    hlow z (by have := cfg.top_sm; have := cfg.sm_kt; omega)
      (fun f' hf' => ⟨by have := cfg.top_sm; omega, by have := cfg.top_sm; omega,
        by have := cfg.top_sm; omega, by have := cfg.top_sm; omega⟩)
  have hctx : H2Q3SCtxAt (fam.U f) (fam.uact pol cl f) (fam.clsρ cl f) σ.mem r
      (X.us+j*(14+3*fam.L)) X.top := by
    have h0 := (cfg.hU f).1
    rw [show X.us+f.val*h2Q3SCtxW fam.L = X.us+j*(14+3*fam.L) by rw [m3ctxW_eq]; rfl] at h0
    exact nsr_ctxAt_frame h0 hsame hI.lv le_rfl
  have hsmp : H2Q3MSmpAt (fam.U f) (fam.uact pol cl f) (smp cl f) σ.mem r sb X.top :=
    mru_smpAt_frame hsmp0 hsame hI.lv le_rfl
  have hm : ∀ y, y < X.kt0 → (∀ f' < j, y ≠ X.sm+F+f' ∧ y ≠ X.sm+3*F+3*f' ∧
      y ≠ X.sm+3*F+3*f'+2 ∧ y ≠ X.sm+6*F+2*f') → σ.mem y = mem y := hlow
  have hbt := cfg.sbt_top
  have hst := mru_round A hKT hUM hS hd (σ := σ) (r := r) (F := F) (j := j) (sm := X.sm)
    (sbt := X.sbt) (sc := X.sc) (u := X.us+j*(14+3*fam.L)) (top := X.top)
    (ktj := mruKt fam pol cl X.kt0 j) (umj := mruUm fam pol cl X.um0 j) (Z := Z) (sb := sb)
    (T := mruRoundT c4 c5 (fam.U f) (fam.uact pol cl f) (fam.clsρ cl f) (smp cl f))
    (cfg.hword f) (by rw [hI.o 16 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact g16)
    (by rw [hI.o 24 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), g24, eL])
    (by rw [hI.o 25 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact g25)
    (by rw [hI.o 29 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact g29)
    (by rw [hI.o 33 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact g33)
    g40 hI.g41 hI.g42 hI.g43 hZ hZ01
    (by rw [hm _ (by have := cfg.sm_kt; omega) (fun f' hf' => ⟨by omega, by omega, by omega, by omega⟩)]
        exact (cfg.hcat f).1)
    (by rw [hm _ (by have := cfg.sm_kt; omega) (fun f' hf' => ⟨by omega, by omega, by omega, by omega⟩)]
        exact (cfg.hpw f).1)
    (by rw [hm _ (by have := cfg.sm_kt; omega) (fun f' hf' => ⟨by omega, by omega, by omega, by omega⟩)]
        exact (cfg.hdin f).1)
    (by rw [hm _ (by have := cfg.sm_kt; have := cfg.top_sm; omega) (fun f' hf' => ⟨by have := cfg.top_sm; omega, by have := cfg.top_sm; omega, by have := cfg.top_sm; omega, by have := cfg.top_sm; omega⟩)]
        exact m50')
    (hI.lv (cfg.hcat f).2) (hI.lv (cfg.hpw f).2) (hI.lv (cfg.hdin f).2) (hI.lv L50')
    hctx (cfg.hU f).2 hsmp hj cfg.top_sm (by have := cfg.sm_kt; omega)
    (by have := hktS; rw [eCat, ePw] at this; omega)
    (by have := humS; rw [eCat, eDin] at this; omega)
    (by have := cfg.sp; rw [eScr] at hscr; omega) (by have := cfg.top_sm; have := cfg.sm_kt; have := cfg.sp; omega) le_rfl
  refine hst.mono le_rfl ?_
  rintro σ' r' ⟨l, p41, p42, p43, p46, pm, c1, c2, c3, c4', hr, k1, k2, k3, k4, tabs⟩
  have l40 : σ'.loc 40 = j := by
    rw [l 40 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)]; exact g40
  refine ⟨l40, ?_⟩
  have hdw : (mruDout fam pol cl smp j) = (h2Q3MSlots (fam.U f) (fam.uact pol cl f)
      (fam.clsρ cl f) (smp cl f)).length := eDout
  have hr' : r ⊆ r' := hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i h34 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48 h49 h50
    simp only [Function.update_apply, if_neg h40]
    rw [l i h39 h41 h42 h43 h44 h46 h47 h48 h49 h50]
    exact hI.o i h34 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48 h49 h50
  · simp only [Function.update_apply, if_neg (show (41:ℕ) ≠ 40 by decide)]
    rw [p41, eL]; congr 1; ring
  · simp only [Function.update_apply, if_neg (show (42:ℕ) ≠ 40 by decide)]
    rw [p42, hktS, eCat, ePw]
  · simp only [Function.update_apply, if_neg (show (43:ℕ) ≠ 40 by decide)]
    rw [p43, humS, eCat, eDin]
  · refine ⟨if (h2Q3MSlots (fam.U f) (fam.uact pol cl f) (fam.clsρ cl f) (smp cl f)).length = 0
      then 1 else Z, ?_, ?_, ?_⟩
    · simp only [Function.update_apply, if_neg (show (46:ℕ) ≠ 40 by decide)]
      exact p46
    · split_ifs <;> omega
    · rw [Nat.forall_lt_succ_right, ← hdw]
      by_cases h0 : mruDout fam pol cl smp j = 0
      · simp only [h0, if_true]; constructor
        · intro h; omega
        · intro h; have := h.2; omega
      · simp only [h0, if_false]; rw [hZi]; constructor
        · intro h; exact ⟨h, by omega⟩
        · intro h; exact h.1
  · intro y h1 h2 h3 h4
    have hc := h4 j (by omega)
    have t1 := hktS
    rw [eCat, ePw] at t1
    have t2 := humS
    rw [eCat, eDin] at t2
    rw [eScr] at hscr
    rw [pm y ⟨by omega, by omega, by omega, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩]
    exact hI.m1 y (by omega) (by omega) h3 (fun f' hf' => h4 f' (by omega))
  · intro f' hf'
    have hf1 : f'.val < j+1 := hf'
    have t1 := hktS
    rw [eCat, ePw] at t1
    have t2 := humS
    rw [eCat, eDin] at t2
    rw [eScr] at hscr
    have hKs : ∀ y, (y < mruKt fam pol cl X.kt0 j ∨ mruKt fam pol cl X.kt0 j +
        ((fam.U f).catalog (fam.uact pol cl f).j).length*5^(fam.U f).n ≤ y) →
        (y < mruUm fam pol cl X.um0 j ∨ mruUm fam pol cl X.um0 j +
        (h2Q3MProf (fam.U f) (fam.clsρ cl f)).length*((fam.U f).catalog (fam.uact pol cl f).j).length ≤ y) →
        (y < X.sc ∨ X.sc+h2Q3MScr (fam.U f).n (fam.U f).L ≤ y) → y ≠ X.sm+F+j →
        y ≠ X.sm+3*F+3*j → y ≠ X.sm+3*F+3*j+2 → y ≠ X.sm+6*F+2*j → σ'.mem y = σ.mem y :=
      fun y a b c d e g h => pm y ⟨a, b, c, d, e, g, h⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hf1 with hlt | heq
    · obtain ⟨tb1, e1, e2, e3, e4, q1, q2, q3, q4⟩ := hI.tb f' hlt
      have a1 : mruKt fam pol cl X.kt0 (f'.val+1) = mruKt fam pol cl X.kt0 f'.val +
          ((fam.U f').catalog (fam.uact pol cl f').j).length*5^(fam.U f').n := by
        unfold mruKt; rw [mruOff_succ, mruCat_fin, mruPw_fin]; rfl
      have a2 : mruUm fam pol cl X.um0 (f'.val+1) = mruUm fam pol cl X.um0 f'.val +
          (h2Q3MProf (fam.U f') (fam.clsρ cl f')).length*
            ((fam.U f').catalog (fam.uact pol cl f').j).length := by
        unfold mruUm; rw [mruOff_succ, mruDin_fin, mruCat_fin]; rfl
      have b1 : mruKt fam pol cl X.kt0 (f'.val+1) ≤ mruKt fam pol cl X.kt0 j := by
        unfold mruKt; exact mruOff_mono _ _ (by omega)
      have b2 : mruUm fam pol cl X.um0 (f'.val+1) ≤ mruUm fam pol cl X.um0 j := by
        unfold mruUm; exact mruOff_mono _ _ (by omega)
      have c1' : X.kt0 ≤ mruKt fam pol cl X.kt0 f'.val := mru_le_off _ _ _
      have c2' : X.um0 ≤ mruUm fam pol cl X.um0 f'.val := mru_le_off _ _ _
      have hsk := cfg.sm_kt
      have hf'F := f'.isLt
      refine ⟨tb1.frame hr' (fun y y1 y2 => ?_) (fun y y1 y2 => ?_), ?_, ?_, ?_, ?_,
        hr' q1, hr' q2, hr' q3, hr' q4⟩
      · exact hKs y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact hKs y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · rw [hKs _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact e1
      · rw [hKs _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact e2
      · rw [hKs _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact e3
      · rw [hKs _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact e4
    · have hff : f' = f := Fin.ext heq
      subst hff
      refine ⟨tabs, ?_, c2, ?_, c4', k1, k2, k3, k4⟩
      · show σ'.mem (X.sm+F+j) = ((mruDout fam pol cl smp j : ℕ) : ℤ)
        rw [eDout]; exact c1
      · show σ'.mem (X.sm+3*F+3*j+2) = ((mruDout fam pol cl smp j : ℕ) : ℤ)
        rw [eDout]; exact c3
  · exact hI.lv.trans hr

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunU6Loop` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: block `units`, the loop over units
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

variable {lim : Limits} {P : Program} {d : ℕ} {F : ℕ} {fam : Mix.UnitFam F} {pol : fam.Policy}
  {cl : fam.Cls} {smp : fam.Smp pol} {X : MruP} {mem : ℕ → ℤ} {live : Set ℤ}

/-- The clock of round `j` (`0` out of range). -/
def mruRT (fam : Mix.UnitFam F) (pol : fam.Policy) (cl : fam.Cls) (smp : fam.Smp pol) (c4 c5 : ℕ)
    (j : ℕ) : ℕ :=
  if h : j < F then mruRoundT c4 c5 (fam.U ⟨j, h⟩) (fam.uact pol cl ⟨j, h⟩) (fam.clsρ cl ⟨j, h⟩)
    (smp cl ⟨j, h⟩) else 0

set_option maxHeartbeats 4000000 in
/-- The `for 40` loop of `units`. -/
theorem mru_loop (A : H2Q3MAddr) {c4 c5 : ℕ} (hKT : H2Q3MKeyTabSpec c4 A P)
    (hUM : H2Q3MUmapSpec c5 A P) (hS : Std lim) (hd : d+3 ≤ lim.depth)
    (cfg : MruCfg lim fam pol cl smp X mem live) {σ : State}
    (g3 : σ.loc 3 = X.us) (g16 : σ.loc 16 = F) (g24 : σ.loc 24 = fam.L) (g25 : σ.loc 25 = X.sbt)
    (g29 : σ.loc 29 = X.sm) (g33 : σ.loc 33 = X.sc) (g41 : σ.loc 41 = X.us)
    (g42 : σ.loc 42 = X.kt0) (g43 : σ.loc 43 = X.um0) (g46 : σ.loc 46 = 0) (hσm : σ.mem = mem) :
    IEnds lim P d (Stmt.for 40 (v 16) (mrpUnitsBody A)) σ live
      (∑ j ∈ Finset.range F, (mruRT fam pol cl smp c4 c5 j+8)+6) fun σ' r' =>
        σ'.loc 40 = F ∧ MruInv fam pol cl smp X mem live σ F σ' r' := by
  have hspw := hS.space_le
  have hc100 := hS.const_le
  have hkt0um : X.kt0 ≤ X.um0 := by rw [cfg.um_eq]; exact mru_le_off _ _ _
  have hum0sc : X.um0 ≤ X.sc := by rw [cfg.sc_eq]; exact mru_le_off _ _ _
  have hFw : (F : ℤ) ≤ lim.word := le_trans (by exact_mod_cast
    (by have := cfg.sm_kt; have := cfg.sp; omega : F ≤ lim.space)) hspw
  have heq : ∀ j, (v 16).cost+mruRT fam pol cl smp c4 c5 j+7 = mruRT fam pol cl smp c4 c5 j+8 := by
    intro j; simp [Expr.cost]; omega
  have g16' : ∀ σ1 : State, (∀ i, i ≠ 34 → i ≠ 39 → i ≠ 40 → i ≠ 41 → i ≠ 42 → i ≠ 43 → i ≠ 44 → i ≠ 45 →
      i ≠ 46 → i ≠ 47 → i ≠ 48 → i ≠ 49 → i ≠ 50 → σ1.loc i = σ.loc i) → σ1.loc 16 = F := fun σ1 h => by
    rw [h 16 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)]; exact g16
  refine H2QS.IEnds.forSum (lim := lim) (P := P) (d := d)
    (fun j σ' r' => MruInv fam pol cl smp X mem live σ j σ' r') F
    (fun j => mruRT fam pol cl smp c4 c5 j) ?_ ?_ ?_ ?_ hFw
    (by rw [Finset.sum_congr rfl (fun j _ => heq j)]; simp [Expr.cost]) 
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i h34 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48 h49 h50
      simp [Function.update_apply, h40]
    · simp [Function.update_apply, g41]
    · simp [Function.update_apply, g42, mruKt, mruOff]
    · simp [Function.update_apply, g43, mruUm, mruOff]
    · exact ⟨0, by simp [Function.update_apply, g46], Or.inl rfl, by simp⟩
    · intro y _ _ _ _; simp [hσm]
    · intro f hf; simp at hf
    · exact Set.Subset.rfl
  · intro j σ1 r1 hj hl hI
    refine (mru_step A hKT hUM hS hd cfg hj (σ0 := σ) g16 g24 g25 g29 g33 hl hI).mono
      (le_of_eq (by simp [mruRT, hj])) (fun _ _ h => h)
  · intro σ1 r1 hl hI; exact ⟨hl, hI⟩
  · intro j σ1 r1 hj hl hI
    have h16 := g16' σ1 hI.o
    refine ⟨?_, ?_, reads_reg (by simp [oracleNativeRegisterExpr])⟩
    · simp [Expr.Safe, h16, abs_le]; try omega
    · simp [Expr.val, h16]

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunU7Epi` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: block `units`, the epilogue (`OUT = ∏ dout`, `0` if some `dout = 0`)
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

variable {lim : Limits} {P : Program} {d : ℕ} {F : ℕ} {fam : Mix.UnitFam F} {pol : fam.Policy}
  {cl : fam.Cls} {smp : fam.Smp pol} {X : MruP} {mem : ℕ → ℤ} {live : Set ℤ}

theorem mru_prod_fin (fam : Mix.UnitFam F) (pol : fam.Policy) (cl : fam.Cls) (smp : fam.Smp pol) :
    ∏ f ∈ Finset.range F, mruDout fam pol cl smp f = ∏ f, h2Q3MDout fam pol smp cl f := by
  rw [Finset.prod_range]
  exact Finset.prod_congr rfl (fun f _ => mruDout_fin fam pol cl smp f)

set_option maxHeartbeats 4000000 in
/-- The epilogue of `units`. -/
theorem mru_epi (hS : Std lim) (cfg : MruCfg lim fam pol cl smp X mem live) {σ0 σ1 : State}
    {r1 : Set ℤ} (hI : MruInv fam pol cl smp X mem live σ0 F σ1 r1) (g16 : σ1.loc 16 = F)
    (g29 : σ1.loc 29 = X.sm)
    (hout : ((∏ f, h2Q3MDout fam pol smp cl f : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (.ite (.lt (k 0) (v 46)) (.set 34 (k 0))
      (.set 34 (k 1) ;; Stmt.for 40 (v 16) (.set 34 (v 34 *' M (v 29 +' v 16 +' v 40))))) σ1 r1
      (F*40+100) fun σ' r' =>
        (∀ i, i ≠ 34 → i ≠ 40 → σ'.loc i = σ1.loc i) ∧
        σ'.loc 34 = ((∏ f, h2Q3MDout fam pol smp cl f : ℕ) : ℤ) ∧ σ'.mem = σ1.mem ∧ r' = r1 := by
  have hspw := hS.space_le
  have hc100 := hS.const_le
  obtain ⟨Z, hZ, hZ01, hZi⟩ := hI.fl
  have hkt0um : X.kt0 ≤ X.um0 := by rw [cfg.um_eq]; exact mru_le_off _ _ _
  have hum0sc : X.um0 ≤ X.sc := by rw [cfg.sc_eq]; exact mru_le_off _ _ _
  have hFw : (F : ℤ) ≤ lim.word := le_trans (by exact_mod_cast
    (by have := cfg.sm_kt; have := cfg.sp; omega : F ≤ lim.space)) hspw
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, hZ, abs_le]; try omega)
    (condReads_reg (a := k 0) (b := v 46) (by simp [oracleNativeRegisterExpr])
      (by simp [oracleNativeRegisterExpr])).1 ?_ ?_ (by simp [Cond.cost, Expr.cost]; try omega)
  · intro hc
    have hc' : Z ≠ 0 := by simp [Cond.Holds, Expr.val, Op.eval, hZ] at hc; omega
    have hnz : ¬ ∀ f < F, 1 ≤ mruDout fam pol cl smp f := fun h => hc' (hZi.2 (by
      intro f hf; exact h f (by omega)))
    push_neg at hnz
    obtain ⟨f0, hf0, hf0z⟩ := hnz
    have hp0 : (∏ f, h2Q3MDout fam pol smp cl f) = 0 :=
      Finset.prod_eq_zero (i := ⟨f0, hf0⟩) (Finset.mem_univ _) (by
        have := mruDout_fin fam pol cl smp ⟨f0, hf0⟩; simp at this; omega)
    refine IEnds.ngkSetLV (0 : ℤ) (by simp [Expr.val]) (by simp [Expr.Safe]; try omega) trivial
      (by simp [Expr.cost]; try omega) ⟨?_, ?_, rfl, rfl⟩
    · intro i h34 h40; simp [Function.update_apply, h34]
    · simp [hp0]
  · intro hc
    have hZ0 : Z = 0 := by simp [Cond.Holds, Expr.val, Op.eval, hZ] at hc; omega
    have hall : ∀ f < F, 1 ≤ mruDout fam pol cl smp f := fun f hf => (hZi.1 hZ0) f (by omega)
    have hPF : ∏ f ∈ Finset.range F, mruDout fam pol cl smp f ≤ lim.word.toNat := by
      rw [mru_prod_fin]; exact (Int.le_toNat (by omega)).2 hout
    refine IEnds.ngkSetV (1 : ℤ) (by simp [Expr.val]) (by simp [Expr.Safe]; try omega) trivial
      (by simp [Expr.cost]; try omega) ?_
    refine H2QS.IEnds.forSum (lim := lim) (P := P) (d := d)
      (fun j σ' r' => σ'.loc 34 = ((∏ f ∈ Finset.range j, mruDout fam pol cl smp f : ℕ) : ℤ) ∧
        σ'.loc 29 = X.sm ∧ σ'.loc 16 = F ∧ σ'.mem = σ1.mem ∧ r' = r1 ∧
        ∀ i, i ≠ 34 → i ≠ 40 → σ'.loc i = σ1.loc i) F (fun _ => 30) ?_ ?_ ?_ ?_ hFw
      (by simp [Expr.cost]; nlinarith)
    · refine ⟨by simp [Function.update_apply], by simp [Function.update_apply, g29],
        by simp [Function.update_apply, g16], rfl, rfl, ?_⟩
      intro i h34 h40; simp [Function.update_apply, h34, h40]
    · intro j σ2 r2 hj hl ⟨i34, i29, i16, im, ir, io⟩
      subst ir
      have hcell := (hI.tb ⟨j, hj⟩ hj)
      have hmj : σ2.mem (X.sm+F+j) = ((mruDout fam pol cl smp j : ℕ) : ℤ) := by rw [im]; exact hcell.2.1
      have hrj : ((X.sm+F+j : ℕ) : ℤ) ∈ r2 := hcell.2.2.2.2.2.1
      have hmono : ∏ f ∈ Finset.range (j+1), mruDout fam pol cl smp f ≤
          ∏ f ∈ Finset.range F, mruDout fam pol cl smp f :=
        Finset.prod_le_prod_of_subset_of_one_le' (Finset.range_mono (by omega))
          (fun i hi _ => hall i (Finset.mem_range.1 hi))
      have hsm : X.sm+F+j < lim.space := by have := cfg.sm_kt; have := cfg.sp; omega
      have ePm : ((∏ f ∈ Finset.range j, mruDout fam pol cl smp f : ℕ) : ℤ) *
          ((mruDout fam pol cl smp j : ℕ) : ℤ) =
          ((∏ f ∈ Finset.range (j+1), mruDout fam pol cl smp f : ℕ) : ℤ) := by
        rw [Finset.prod_range_succ]; push_cast; ring
      have hPFz : ((∏ f ∈ Finset.range F, mruDout fam pol cl smp f : ℕ) : ℤ) ≤ lim.word := by
        rw [mru_prod_fin]; exact hout
      have hPW : ((∏ f ∈ Finset.range (j+1), mruDout fam pol cl smp f : ℕ) : ℤ) ≤ lim.word :=
        le_trans (by exact_mod_cast hmono) hPFz
      have hv : σ2.mem (((X.sm : ℤ)+(F : ℤ)+(j : ℤ)).toNat) = σ2.mem (X.sm+F+j) := by
        congr 1; try omega
      refine IEnds.ngkSetLV ((∏ f ∈ Finset.range (j+1), mruDout fam pol cl smp f : ℕ) : ℤ)
        (by rw [← ePm]; simp only [Expr.val, Op.eval, i34, i29, i16, hl]; rw [hv, hmj])
        (by simp only [Expr.Safe, Expr.val, Op.eval, i34, i29, i16, hl, hv, hmj, abs_le, Limits.Addr]
            simp only [true_and]; rw [ePm]; omega)
        (by simp only [OracleNativeExpressionReads, Expr.val, Op.eval, i29, i16, hl, i34]
            simp only [true_and]; exact_mod_cast hrj) (by simp [Expr.cost]; try omega) ?_
      refine ⟨by simp [Function.update_apply, hl], by simp [Function.update_apply], by simp [Function.update_apply, i29], by simp [Function.update_apply, i16], im, rfl, ?_⟩
      intro i h34 h40; simp [Function.update_apply, h34, h40, io i h34 h40]
    · intro σ2 r2 hl ⟨i34, i29, i16, im, ir, io⟩
      exact ⟨io, by rw [i34, mru_prod_fin], im, ir⟩
    · intro j σ2 r2 hj hl ⟨i34, i29, i16, im, ir, io⟩
      refine ⟨?_, ?_, reads_reg (by simp [oracleNativeRegisterExpr])⟩
      · simp [Expr.Safe, i16, abs_le]; try omega
      · simp [Expr.val, i16]

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunU8Units` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: block `units` (family form), `mru_units`

PRE shape (registers; frame `3 us, 16 F, 24 L, 25 sbt, 29 sm, 30 kt₀, 32 um₀, 33 sc`; `σ.mem = mem`;
live set `live`; static data `MruCfg`, in MargRunU4Inv): see `mru_units`.
POST shape: registers other than `34, 39..50` unchanged; `loc 34 = ∏ dout` (so `OUT = 0` iff some
`dout = 0`); memory unchanged outside `[kt₀, sc+SC)` and the four cell families
`sm+F+f` (dout), `sm+3F+3f` (um_f), `sm+3F+3f+2` (dout), `sm+6F+2f` (kt_f); per unit `f`:
`MruTabs` (slot table at `mruKt kt₀ f`, map table at `mruUm um₀ f`), the four cell values and
liveness. `kt_f = kt₀ + Σ_{i<f} cat_i 5^{n_i}`, `um_f = um₀ + Σ_{i<f} din_i cat_i`.
Clock: `mruUnitsT` (`Σ_f (c4·keyTab_f + c5·umap_f + 648) + 150`).
Corrected block: `mrpUnits` (MargRunU1Defs) replaces `h2q3mrUnits` of MargRunFmt.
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

variable {lim : Limits} {P : Program} {d : ℕ} {F : ℕ} {fam : Mix.UnitFam F} {pol : fam.Policy}
  {cl : fam.Cls} {smp : fam.Smp pol} {X : MruP} {mem : ℕ → ℤ} {live : Set ℤ}

/-- The clock of `units`. -/
def mruUnitsT (fam : Mix.UnitFam F) (pol : fam.Policy) (cl : fam.Cls) (smp : fam.Smp pol)
    (c4 c5 : ℕ) : ℕ :=
  ∑ j ∈ Finset.range F, (mruRT fam pol cl smp c4 c5 j+48)+150

set_option maxHeartbeats 4000000 in
/-- The loop and the epilogue, after the prologue. -/
theorem mru_rest (A : H2Q3MAddr) {c4 c5 : ℕ} (hKT : H2Q3MKeyTabSpec c4 A P)
    (hUM : H2Q3MUmapSpec c5 A P) (hS : Std lim) (hd : d+3 ≤ lim.depth)
    (cfg : MruCfg lim fam pol cl smp X mem live) {σ1 : State}
    (g3 : σ1.loc 3 = X.us) (g16 : σ1.loc 16 = F) (g24 : σ1.loc 24 = fam.L) (g25 : σ1.loc 25 = X.sbt)
    (g29 : σ1.loc 29 = X.sm) (g33 : σ1.loc 33 = X.sc) (g41 : σ1.loc 41 = X.us)
    (g42 : σ1.loc 42 = X.kt0) (g43 : σ1.loc 43 = X.um0) (g46 : σ1.loc 46 = 0) (hσm : σ1.mem = mem)
    (hout : ((∏ f, h2Q3MDout fam pol smp cl f : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 40 (v 16) (mrpUnitsBody A) ;;
      .ite (.lt (k 0) (v 46)) (.set 34 (k 0))
        (.set 34 (k 1) ;; Stmt.for 40 (v 16) (.set 34 (v 34 *' M (v 29 +' v 16 +' v 40)))))
      σ1 live (∑ j ∈ Finset.range F, (mruRT fam pol cl smp c4 c5 j+8)+6+(F*40+100))
      (fun σ' r' =>
      (∀ i, i ≠ 34 → i ≠ 39 → i ≠ 40 → i ≠ 41 → i ≠ 42 → i ≠ 43 → i ≠ 44 → i ≠ 45 → i ≠ 46 →
        i ≠ 47 → i ≠ 48 → i ≠ 49 → i ≠ 50 → σ'.loc i = σ1.loc i) ∧
      σ'.loc 34 = ((∏ f, h2Q3MDout fam pol smp cl f : ℕ) : ℤ) ∧
      (∀ y, (y < X.kt0 ∨ X.sc+X.SC ≤ y) → (∀ f : Fin F, y ≠ X.sm+F+f.val ∧
        y ≠ X.sm+3*F+3*f.val ∧ y ≠ X.sm+3*F+3*f.val+2 ∧ y ≠ X.sm+6*F+2*f.val) →
        σ'.mem y = mem y) ∧ live ⊆ r' ∧
      ∀ f : Fin F,
        MruTabs (fam.U f) (fam.uact pol cl f) (fam.clsρ cl f) (smp cl f) σ'.mem r'
          (mruKt fam pol cl X.kt0 f.val) (mruUm fam pol cl X.um0 f.val) ∧
        σ'.mem (X.sm+F+f.val) = (mruDout fam pol cl smp f.val : ℕ) ∧
        σ'.mem (X.sm+3*F+3*f.val) = (mruUm fam pol cl X.um0 f.val : ℕ) ∧
        σ'.mem (X.sm+3*F+3*f.val+2) = (mruDout fam pol cl smp f.val : ℕ) ∧
        σ'.mem (X.sm+6*F+2*f.val) = (mruKt fam pol cl X.kt0 f.val : ℕ) ∧
        ((X.sm+F+f.val : ℕ) : ℤ) ∈ r' ∧ ((X.sm+3*F+3*f.val : ℕ) : ℤ) ∈ r' ∧
        ((X.sm+3*F+3*f.val+2 : ℕ) : ℤ) ∈ r' ∧ ((X.sm+6*F+2*f.val : ℕ) : ℤ) ∈ r') := by
  refine IEnds.seq (Q₁ := fun σ' r' => σ'.loc 40 = F ∧ MruInv fam pol cl smp X mem live σ1 F σ' r')
    _ (mru_loop A hKT hUM hS hd cfg g3 g16 g24 g25 g29 g33 g41 g42 g43 g46 hσm) ?_ (Nat.le_add_right _ _)
  rintro σ2 r2 ⟨-, hI⟩
  have hl16 : σ2.loc 16 = F := by
    rw [hI.o 16 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact g16
  have hl29 : σ2.loc 29 = X.sm := by
    rw [hI.o 29 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact g29
  refine (mru_epi hS cfg hI hl16 hl29 hout).mono (by omega) ?_
  rintro σ' r' ⟨io, h34, hm, hr⟩
  subst hr
  refine ⟨?_, h34, ?_, hI.lv, ?_⟩
  · intro i a34 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50
    rw [io i a34 a40]; exact hI.o i a34 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50
  · intro y hy hc
    rw [hm]
    have hkt0um : X.kt0 ≤ X.um0 := by rw [cfg.um_eq]; exact mru_le_off _ _ _
    have hum0sc : X.um0 ≤ X.sc := by rw [cfg.sc_eq]; exact mru_le_off _ _ _
    have e1 : mruKt fam pol cl X.kt0 F = X.um0 := cfg.um_eq.symm
    have e2 : mruUm fam pol cl X.um0 F = X.sc := cfg.sc_eq.symm
    exact hI.m1 y (by omega) (by omega) (by omega) (fun f hf => hc ⟨f, hf⟩)
  · intro f
    obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9⟩ := hI.tb f f.isLt
    rw [hm]
    exact ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9⟩

set_option maxHeartbeats 4000000 in
/-- **units** (family form). -/
theorem mru_units (A : H2Q3MAddr) {c4 c5 : ℕ} (hKT : H2Q3MKeyTabSpec c4 A P)
    (hUM : H2Q3MUmapSpec c5 A P) (hS : Std lim) (hd : d+3 ≤ lim.depth)
    (cfg : MruCfg lim fam pol cl smp X mem live) {σ : State}
    (g3 : σ.loc 3 = X.us) (g16 : σ.loc 16 = F) (g24 : σ.loc 24 = fam.L) (g25 : σ.loc 25 = X.sbt)
    (g29 : σ.loc 29 = X.sm) (g30 : σ.loc 30 = X.kt0) (g32 : σ.loc 32 = X.um0)
    (g33 : σ.loc 33 = X.sc) (hσm : σ.mem = mem)
    (hout : ((∏ f, h2Q3MDout fam pol smp cl f : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (mrpUnits A) σ live (mruUnitsT fam pol cl smp c4 c5) fun σ' r' =>
      (∀ i, i ≠ 34 → i ≠ 39 → i ≠ 40 → i ≠ 41 → i ≠ 42 → i ≠ 43 → i ≠ 44 → i ≠ 45 → i ≠ 46 →
        i ≠ 47 → i ≠ 48 → i ≠ 49 → i ≠ 50 → σ'.loc i = σ.loc i) ∧
      σ'.loc 34 = ((∏ f, h2Q3MDout fam pol smp cl f : ℕ) : ℤ) ∧
      (∀ y, (y < X.kt0 ∨ X.sc+X.SC ≤ y) → (∀ f : Fin F, y ≠ X.sm+F+f.val ∧
        y ≠ X.sm+3*F+3*f.val ∧ y ≠ X.sm+3*F+3*f.val+2 ∧ y ≠ X.sm+6*F+2*f.val) →
        σ'.mem y = mem y) ∧ live ⊆ r' ∧
      ∀ f : Fin F,
        MruTabs (fam.U f) (fam.uact pol cl f) (fam.clsρ cl f) (smp cl f) σ'.mem r'
          (mruKt fam pol cl X.kt0 f.val) (mruUm fam pol cl X.um0 f.val) ∧
        σ'.mem (X.sm+F+f.val) = (mruDout fam pol cl smp f.val : ℕ) ∧
        σ'.mem (X.sm+3*F+3*f.val) = (mruUm fam pol cl X.um0 f.val : ℕ) ∧
        σ'.mem (X.sm+3*F+3*f.val+2) = (mruDout fam pol cl smp f.val : ℕ) ∧
        σ'.mem (X.sm+6*F+2*f.val) = (mruKt fam pol cl X.kt0 f.val : ℕ) ∧
        ((X.sm+F+f.val : ℕ) : ℤ) ∈ r' ∧ ((X.sm+3*F+3*f.val : ℕ) : ℤ) ∈ r' ∧
        ((X.sm+3*F+3*f.val+2 : ℕ) : ℤ) ∈ r' ∧ ((X.sm+6*F+2*f.val : ℕ) : ℤ) ∈ r' := by
  have hspw := hS.space_le
  have hc100 := hS.const_le
  have hkt0um : X.kt0 ≤ X.um0 := by rw [cfg.um_eq]; exact mru_le_off _ _ _
  have hum0sc : X.um0 ≤ X.sc := by rw [cfg.sc_eq]; exact mru_le_off _ _ _
  have hkw : ((X.kt0 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast
    (by have := cfg.sp; omega : X.kt0 ≤ lim.space)) hspw
  have huw : ((X.um0 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast
    (by have := cfg.sp; omega : X.um0 ≤ lim.space)) hspw
  have hsw : ((X.us : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast
    (by have := cfg.sp; have := cfg.top_sm; have := cfg.sm_kt; have := cfg.us_top
        omega : X.us ≤ lim.space)) hspw
  have hT150 : 150 ≤ mruUnitsT fam pol cl smp c4 c5 := Nat.le_add_left _ _
  unfold mrpUnits
  refine IEnds.ngkSetV (X.us : ℤ) (by simp [Expr.val, g3]) (by simp [Expr.Safe, g3, abs_le]; try omega)
    (reads_reg (by simp [oracleNativeRegisterExpr])) (by simp [Expr.cost]; try omega) ?_
  refine IEnds.ngkSetV (X.kt0 : ℤ) (by simp [Expr.val, g30, Function.update_apply])
    (by simp [Expr.Safe, g30, abs_le, Function.update_apply]; try omega)
    (reads_reg (by simp [oracleNativeRegisterExpr])) (by simp [Expr.cost]; try omega) ?_
  refine IEnds.ngkSetV (X.um0 : ℤ) (by simp [Expr.val, g32, Function.update_apply])
    (by simp [Expr.Safe, g32, abs_le, Function.update_apply]; try omega)
    (reads_reg (by simp [oracleNativeRegisterExpr])) (by simp [Expr.cost]; try omega) ?_
  refine IEnds.ngkSetV (1 : ℤ) (by simp [Expr.val]) (by simp [Expr.Safe]; try omega) trivial
    (by simp [Expr.cost]; try omega) ?_
  refine IEnds.ngkSetV (0 : ℤ) (by simp [Expr.val]) (by simp [Expr.Safe]; try omega) trivial
    (by simp [Expr.cost]; try omega) ?_
  have hsum : ∑ j ∈ Finset.range F, (mruRT fam pol cl smp c4 c5 j+8)+6+(F*40+100)+20 ≤
      mruUnitsT fam pol cl smp c4 c5 := by
    unfold mruUnitsT
    have : ∑ j ∈ Finset.range F, (mruRT fam pol cl smp c4 c5 j+48) =
        ∑ j ∈ Finset.range F, (mruRT fam pol cl smp c4 c5 j+8)+F*40 := by
      rw [show F*40 = ∑ j ∈ Finset.range F, 40 by simp, ← Finset.sum_add_distrib]
    omega
  refine (mru_rest A hKT hUM hS hd cfg (σ1 := _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hout).mono
    (by simp [Expr.cost]; omega) ?_
  · simp [Function.update_apply, g3]
  · simp [Function.update_apply, g16]
  · simp [Function.update_apply, g24]
  · simp [Function.update_apply, g25]
  · simp [Function.update_apply, g29]
  · simp [Function.update_apply, g33]
  · simp [Function.update_apply, g3]
  · simp [Function.update_apply, g30]
  · simp [Function.update_apply, g32]
  · simp [Function.update_apply]
  · simp [hσm]
  · rintro σ' r' ⟨io, h34, hm, hl, tb⟩
    refine ⟨fun i a34 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50 => ?_, h34, hm, hl, tb⟩
    rw [io i a34 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50]
    simp [Function.update_apply, a41, a42, a43, a45, a46]

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunS1Tail` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: block `setup`, the tail (`V`, the buffers, ZERO)

`mrs_tail`: the last five statements of `h2q3mrSetup`:
`35 := IN; if IN < OUT then 35 := OUT; 36 := sc + M[rr+2]; 37 := 36 + 35; ZERO(36, 2·35)`.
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

/-- `35 := max IN OUT`. -/
theorem mrs_ite35 {σ : State} {r : Set ℤ} {T IN OUT : ℕ} (hS : Std lim)
    (g31 : σ.loc 31 = IN) (g34 : σ.loc 34 = OUT) (g35 : σ.loc 35 = IN)
    (hIN : (IN : ℤ) ≤ lim.word) (hOUT : (OUT : ℤ) ≤ lim.word) (hT : 20 ≤ T) :
    IEnds lim P d (.ite (.lt (v 31) (v 34)) (.set 35 (v 34)) .skip) σ r T fun σ' r' =>
      σ' = ⟨Function.update σ.loc 35 ((max IN OUT : ℕ) : ℤ), σ.mem⟩ ∧ r' = r := by
  have hspw := hS.space_le
  have hc100 := hS.const_le
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, g31, g34, abs_le]; try omega)
    (condReads_reg (a := v 31) (b := v 34) (by simp [oracleNativeRegisterExpr])
      (by simp [oracleNativeRegisterExpr])).1 ?_ ?_ (by simp [Cond.cost, Expr.cost]; try omega)
  · intro hc
    have hc' : IN < OUT := by simp [Cond.Holds, Expr.val, g31, g34] at hc; omega
    refine IEnds.ngkSetLV (OUT : ℤ) (by simp [Expr.val, g34]) (by simp [Expr.Safe, g34, abs_le]; try omega)
      (reads_reg (by simp [oracleNativeRegisterExpr])) (by simp [Expr.cost]; try omega) ⟨?_, rfl⟩
    rw [max_eq_right hc'.le]
  · intro hc
    have hc' : OUT ≤ IN := by simp [Cond.Holds, Expr.val, g31, g34] at hc; omega
    refine IEnds.skip ⟨?_, rfl⟩
    rcases σ with ⟨l, m⟩
    simp only at g35 ⊢
    congr 1
    funext i
    by_cases h : i = 35
    · subst h; simp [g35, max_eq_left hc']
    · simp [Function.update_apply, h]

set_option maxHeartbeats 4000000 in
/-- The tail of `setup`. -/
theorem mrs_tail (A : H2Q3MAddr) (hS : Std lim) (hd : d < lim.depth)
    (hZ : P[A.run+4]? = some h2q3m3Zero) {σ : State} {r : Set ℤ} {rr sc SC IN OUT T : ℕ}
    (g26 : σ.loc 26 = rr) (g31 : σ.loc 31 = IN) (g33 : σ.loc 33 = sc) (g34 : σ.loc 34 = OUT)
    (hm : σ.mem (rr+2) = (SC : ℤ)) (hL : ((rr+2 : ℕ) : ℤ) ∈ r)
    (hrr : rr+3 ≤ lim.space) (hsp : sc+SC+2*max IN OUT ≤ lim.space)
    (hT : 13*(2*max IN OUT)+6+100 ≤ T) :
    IEnds lim P d (.set 35 (v 31) ;; .ite (.lt (v 31) (v 34)) (.set 35 (v 34)) .skip ;;
      .set 36 (v 33 +' M (v 26 +' k 2)) ;; .set 37 (v 36 +' v 35) ;;
      .call (A.run+4) [v 36, v 35 +' v 35] 39) σ r T fun σ' r' =>
      (∀ i, i ≠ 35 → i ≠ 36 → i ≠ 37 → i ≠ 39 → σ'.loc i = σ.loc i) ∧
      σ'.loc 35 = ((max IN OUT : ℕ) : ℤ) ∧ σ'.loc 36 = ((sc+SC : ℕ) : ℤ) ∧
      σ'.loc 37 = ((sc+SC+max IN OUT : ℕ) : ℤ) ∧
      σ'.mem = m3zeroMem σ.mem (sc+SC) (2*max IN OUT) ∧ r ⊆ r' ∧
      ∀ z : ℕ, sc+SC ≤ z → z < sc+SC+2*max IN OUT → (z : ℤ) ∈ r' := by
  have hspw := hS.space_le
  have hc100 := hS.const_le
  have hw : ∀ k : ℕ, k ≤ lim.space → (k : ℤ) ≤ lim.word := fun k hk => le_trans (by exact_mod_cast hk) hspw
  have hIN : (IN : ℤ) ≤ lim.word := hw _ (by have := le_max_left IN OUT; omega)
  have hOUT : (OUT : ℤ) ≤ lim.word := hw _ (by have := le_max_right IN OUT; omega)
  refine IEnds.ngkSetV (IN : ℤ) (by simp [Expr.val, g31]) (by simp [Expr.Safe, g31, abs_le]; try omega)
    (reads_reg (by simp [oracleNativeRegisterExpr])) (by simp [Expr.cost]; try omega) ?_
  refine IEnds.seq 20 (mrs_ite35 (IN := IN) (OUT := OUT) hS (by simp [Function.update_apply, g31])
    (by simp [Function.update_apply, g34]) (by simp [Function.update_apply]) hIN hOUT le_rfl) ?_
    (by simp [Expr.cost]; try omega)
  rintro σ1 r1 ⟨rfl, rfl⟩
  have hV := le_max_left IN OUT
  have e36 : ((sc : ℤ)+(SC : ℤ)) = ((sc+SC : ℕ) : ℤ) := by push_cast; ring
  have hmt : σ.mem (((rr : ℤ)+2).toNat) = (SC : ℤ) := by
    rw [show ((rr : ℤ)+2).toNat = rr+2 by omega]; exact hm
  have hSC : (SC : ℤ) ≤ lim.word := hw _ (by omega)
  have hscw : ((sc+SC : ℕ) : ℤ) ≤ lim.word := hw _ (by omega)
  refine IEnds.ngkSetV ((sc+SC : ℕ) : ℤ)
    (by simp [Expr.val, Op.eval, Function.update_apply, g33, g26]; rw [hmt])
    (by simp [Limits.Addr, abs_le, -abs_mul, Expr.Safe, Expr.val, Op.eval, Function.update_apply, g33, g26]
        rw [hmt]; omega)
    (by simp [OracleNativeExpressionReads, Expr.val, Op.eval, Function.update_apply, g33, g26]
        exact_mod_cast hL) (by simp [Expr.cost]; try omega) ?_
  have hmx : (max IN OUT : ℕ) ≤ lim.space := by omega
  refine IEnds.ngkSetV ((sc+SC+max IN OUT : ℕ) : ℤ)
    (by simp [Expr.val, Op.eval, Function.update_apply]; try (push_cast; ring))
    (by simp [Expr.Safe, Expr.val, Op.eval, abs_le, -abs_mul, Function.update_apply]; omega)
    (reads_reg (by simp [oracleNativeRegisterExpr])) (by simp [Expr.cost]; try omega) ?_
  have hB : ((lim.word.toNat : ℕ) : ℤ) ≤ lim.word := by rw [Int.toNat_of_nonneg (by omega)]
  have hsB : lim.space ≤ lim.word.toNat := by omega
  have h2V : ((2*max IN OUT : ℕ) : ℤ) ≤ lim.word := hw _ (by omega)
  refine IEnds.mrpCallL (r := r1) (vals := [((sc+SC : ℕ) : ℤ), ((2*max IN OUT : ℕ) : ℤ)])
    (T' := 13*(2*max IN OUT)+6)
    (R := fun ret μ' r' => ret = ((sc+SC : ℕ) : ℤ) ∧ μ' = m3zeroMem σ.mem (sc+SC) (2*max IN OUT) ∧
      r1 ⊆ r' ∧ m3cells (sc+SC) (2*max IN OUT) ⊆ r') ?_ ?_ ?_ ?_ (by omega)
    (by simp [Expr.cost]; try omega) ?_
  · exact h2q3m3Zero_imeets m3EZ (P := P) (lim := lim) (d := d+1) hB hZ (sc+SC) (2*max IN OUT) σ.mem r1
      hsp hsB h2V
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · simp [Expr.Safe, Function.update_apply]; try omega
    · simp [Expr.Safe, Function.update_apply, abs_le]; omega
  · simp [Expr.val, Function.update_apply]; try (push_cast; ring)
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> exact reads_reg (by simp [oracleNativeRegisterExpr])
  · rintro ret μ' r' ⟨rfl, rfl, hr, hc⟩
    refine ⟨?_, ?_, ?_, ?_, rfl, hr, ?_⟩
    · intro i h35 h36 h37 h39
      simp [Function.update_apply, h35, h36, h37, h39]
    · simp [Function.update_apply]
    · simp [Function.update_apply]
    · simp [Function.update_apply]
    · intro z hz1 hz2
      apply hc
      simp only [m3cells, Set.mem_setOf_eq]
      push_cast; constructor <;> omega

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunS2Bidx` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: block `setup`, `bidx` (the two address sets and the call)

`mrs_bidx`: `32 := kt₀ + M[rr]; 33 := 32 + M[rr+1]; bidx(us, F, bw, bi, count, 33)`.
Pre: unit contexts at `top₀` (frame: memory below `top₀` unchanged, live grows), the word table at
`bw` (`H2Q3SIn r 0 top bw (count·F)`, rows `W r`), `top ≤ bi`, `bi+count ≤ sc`, `sc = kt₀+K+Mq`.
Post: registers `32 = kt₀+K = um₀`, `33 = sc`; memory changed only in `[bi, bi+count) ∪ [sc, sc+Σscr)`;
`bi[r] = h2Q3MBIdx fam cl (W r)`, live.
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

variable {lim : Limits} {P : Program} {d : ℕ} {F : ℕ} {fam : Mix.UnitFam F} {pol : fam.Policy}
  {cl : fam.Cls}

set_option maxHeartbeats 4000000 in
/-- `bidx`, with its two address sets. -/
theorem mrs_bidx (A : H2Q3MAddr) {c3 : ℕ} (hBi : H2Q3MBidxSpec c3 A P) (hS : Std lim)
    (hd : d+3 ≤ lim.depth) {mem0 : ℕ → ℤ} {live0 r : Set ℤ}
    {us top0 top bw bi count rr kt0 K Mq sc T : ℕ} (W : Fin count → fam.UW) {σ : State}
    (hU : H2Q3MUnits fam pol cl mem0 live0 us top0) (hsame : ∀ z < top0, σ.mem z = mem0 z)
    (hr : live0 ⊆ r) (htop : top0 ≤ top)
    (g3 : σ.loc 3 = us) (g16 : σ.loc 16 = F) (g26 : σ.loc 26 = rr) (g27 : σ.loc 27 = bw)
    (g28 : σ.loc 28 = bi) (g11 : σ.loc 11 = count) (g30 : σ.loc 30 = kt0)
    (mK : σ.mem rr = (K : ℤ)) (mM : σ.mem (rr+1) = (Mq : ℤ))
    (LK : ((rr : ℕ) : ℤ) ∈ r) (LM : ((rr+1 : ℕ) : ℤ) ∈ r)
    (hW : ∀ (r : Fin count) (f : Fin F), σ.mem (bw+r.val*F+f.val) = (h2Q3WordCode (W r f) : ℤ))
    (hbwIn : H2Q3SIn r 0 top bw (count*F)) (htb : top ≤ bi) (hbi : bi+count ≤ sc)
    (hrr : rr+2 ≤ lim.space) (hus : us ≤ lim.space) (hF : F ≤ lim.space) (hsc : sc = kt0+K+Mq) (hws : sc+(∑ f, h2Q3MScr (fam.U f).n fam.L) ≤ lim.space)
    (h5 : ∀ f, ((5^((fam.U f).n+1) : ℕ) : ℤ) ≤ lim.word)
    (hprod : (((∏ f, h2Q3MDin fam cl f : ℕ)) : ℤ) ≤ lim.word)
    (hT : c3*((count+1)*(∑ f, ((fam.U f).n+2)+1)+∑ f, ((fam.U f).n+2)^2+F*(fam.L+1))+100 ≤ T) :
    IEnds lim P d (.set 32 (v 30 +' M (v 26)) ;; .set 33 (v 32 +' M (v 26 +' k 1)) ;;
      .call A.bidx [v 3, v 16, v 27, v 28, v 11, v 33] 39) σ r T fun σ' r' =>
      (∀ i, i ≠ 32 → i ≠ 33 → i ≠ 39 → σ'.loc i = σ.loc i) ∧
      σ'.loc 32 = ((kt0+K : ℕ) : ℤ) ∧ σ'.loc 33 = (sc : ℤ) ∧
      SameOn (fun y => (y < bi ∨ bi+count ≤ y) ∧
        (y < sc ∨ sc+(∑ f, h2Q3MScr (fam.U f).n fam.L) ≤ y)) σ.mem σ'.mem ∧ r ⊆ r' ∧
      H2Q3SIn r' 0 (bi+count) bi count ∧
      ∀ r : Fin count, σ'.mem (bi+r.val) = h2Q3MBIdx fam cl (W r) := by
  have hspw := hS.space_le
  have hc100 := hS.const_le
  have hw : ∀ k : ℕ, k ≤ lim.space → (k : ℤ) ≤ lim.word := fun k hk => le_trans (by exact_mod_cast hk) hspw
  have hmt1 : σ.mem (((rr : ℤ)).toNat) = (K : ℤ) := by rw [show (rr : ℤ).toNat = rr by omega]; exact mK
  have hmt2 : σ.mem (((rr : ℤ)+1).toNat) = (Mq : ℤ) := by
    rw [show ((rr : ℤ)+1).toNat = rr+1 by omega]; exact mM
  have hsp : sc ≤ lim.space := by omega
  refine IEnds.ngkSetV ((kt0+K : ℕ) : ℤ)
    (by simp [Expr.val, Op.eval, g30, g26]; rw [mK]; try (push_cast; ring))
    (by simp [Limits.Addr, abs_le, -abs_mul, Expr.Safe, Expr.val, Op.eval, g30, g26]; rw [mK]; omega)
    (by simp [OracleNativeExpressionReads, Expr.val, Op.eval, g30, g26]; exact_mod_cast LK)
    (by simp [Expr.cost]; try omega) ?_
  have e1 : ((kt0 : ℤ)+(K : ℤ)) = ((kt0+K : ℕ) : ℤ) := by push_cast; ring
  refine IEnds.ngkSetV (sc : ℤ)
    (by simp [Expr.val, Op.eval, Function.update_apply, g26]; rw [mM]; subst hsc; push_cast; ring)
    (by simp [Limits.Addr, abs_le, -abs_mul, Expr.Safe, Expr.val, Op.eval, Function.update_apply, g26]
        rw [mM]; omega)
    (by simp [OracleNativeExpressionReads, Expr.val, Op.eval, Function.update_apply, g26]
        exact_mod_cast LM)
    (by simp [Expr.cost]; try omega) ?_
  have hU' : H2Q3MUnits fam pol cl σ.mem r us top := fun f =>
    ⟨nsr_ctxAt_frame (hU f).1 hsame hr htop, (hU f).2⟩
  refine IEnds.mrpCallL (r := r) (p := A.bidx) (x := 39)
    (hp := (hBi lim (d+1) fam pol cl σ.mem r us top bw bi count sc W hS (by omega) hU' hW hbwIn htb
      hbi hws h5 hprod).mono le_rfl (fun _ _ _ h => h)) ?_ ?_ ?_ (by omega)
    (by simp [Expr.cost]; try omega) ?_
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> ngk_side [g3, g16, g27, g28, g11]
  · simp [Expr.val, Function.update_apply, g3, g16, g27, g28, g11]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact reads_reg (by simp [oracleNativeRegisterExpr])
  · rintro ret μ' r' ⟨hs, hrr, hin, hb⟩
    refine ⟨?_, ?_, ?_, hs, hrr, hin, hb⟩
    · intro i h32 h33 h39
      simp [Function.update_apply, h32, h33, h39]
    · simp [Function.update_apply]
    · simp [Function.update_apply]

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunS3Bases` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: block `setup`, `bases` (the call)

`mrs_bases`: `bases(r₀, τ, bw)` from registers `0, 22, 27` (cost `c2·((count+1)(sites+1)²)+50`).
Post: registers other than `39` unchanged; memory changed only in `[bw, bw+count·F+sites)`
(`SameOutside`); `live ⊆ r'`; `bw` table in `[0, bw+count·F)` live; row `rank β` holds the word codes
of `o.G.bw τ β`.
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

variable {lim : Limits} {P : Program} {d : ℕ} {C : MixCert} {Q : H2MDictReq} {Nb : ℕ}
  {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}

set_option maxHeartbeats 4000000 in
theorem mrs_bases (A : H2Q3MAddr) {c2 : ℕ} (hB : H2Q3MBasesSpec C Q Nb Mn ε ps c2 A P)
    (hS : Std lim) (hd : d+3 ≤ lim.depth) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3MObj C x hp) {live : Set ℤ} (τ : Fin o.T) {bw T : ℕ} {σ : State}
    (hEnv : H2Q3MEnv C Q Nb Mn ε ps lim o σ.mem live) (g0 : σ.loc 0 = o.r₀)
    (g22 : σ.loc 22 = τ.val) (g27 : σ.loc 27 = bw) (hbw : o.fr₀ ≤ bw)
    (hsp : bw+o.D.count*o.F+h2QSites x hp ≤ lim.space)
    (h5 : (((5^(h2QSites x hp+1) : ℕ)) : ℤ) ≤ lim.word) (hr0 : (o.r₀ : ℤ) ≤ lim.word)
    (hτ : (τ.val : ℤ) ≤ lim.word)
    (hT : c2*((o.D.count+1)*(h2QSites x hp+1)^2)+50 ≤ T) :
    IEnds lim P d (.call A.bases [v 0, v 22, v 27] 39) σ live T fun σ' r' =>
      (∀ i, i ≠ 39 → σ'.loc i = σ.loc i) ∧
      SameOutside σ.mem σ'.mem bw (o.D.count*o.F+h2QSites x hp) ∧ live ⊆ r' ∧
      H2Q3SIn r' 0 (bw+o.D.count*o.F) bw (o.D.count*o.F) ∧
      ∀ (β : o.D.Base) (f : Fin o.F),
        σ'.mem (bw+(o.D.rank β).val*o.F+f.val) = (h2Q3WordCode (o.G.bw τ β f) : ℤ) := by
  have hspw := hS.space_le
  have hc100 := hS.const_le
  refine IEnds.mrpCallL (r := live) (p := A.bases) (x := 39)
    (T' := c2*((o.D.count+1)*(h2QSites x hp+1)^2)) (hp := (hB lim (d+1) o σ.mem live τ bw hEnv hS (by omega) hbw hsp h5).mono le_rfl
      (fun _ _ _ h => h)) ?_ ?_ ?_ (by omega) (by simp [Expr.cost]; try omega) ?_
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · simp [Expr.Safe, g0, abs_le]; try omega
    · simp [Expr.Safe, g22, abs_le]; try omega
    · simp [Expr.Safe, g27, abs_le]; try omega
  · simp [Expr.val, g0, g22, g27]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> exact reads_reg (by simp [oracleNativeRegisterExpr])
  · rintro ret μ' r' ⟨hs, hr, hin, hb⟩
    refine ⟨?_, hs, hr, hin, hb⟩
    intro i hi; simp [Function.update_apply, hi]

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunPreA` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: helpers of the chain (`mrc_`)

`mrc_smp`: the sample tables of the class from the environment (`MruCfg.hSmp`).
`mrc_units_frame`: the unit contexts persist when the memory below `top` is unchanged.
`mrc_mruKt`/`mrc_mruUm`: `mruKt`/`mruUm` at `F` as sums over `Fin F`.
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

theorem mrc_units_eq (A : H2Q3MAddr) : h2q3mrUnits A = mrpUnits A := rfl

section

theorem mrc_units_frame {F : ℕ} {fam : Mix.UnitFam F} {pol : fam.Policy} {cl : fam.Cls}
    {μ μ' : ℕ → ℤ} {live r : Set ℤ} {us top top' : ℕ}
    (h : H2Q3MUnits fam pol cl μ live us top) (hSame : ∀ z < top, μ' z = μ z) (hr : live ⊆ r)
    (ht : top ≤ top') : H2Q3MUnits fam pol cl μ' r us top' :=
  fun f => ⟨nsr_ctxAt_frame (h f).1 hSame hr ht, (h f).2⟩

theorem mrc_smp (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (Mn : H2MMenu) (ε : ℝ) (ps : PlanStage)
    {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3MObj C x hp)
    (mem : ℕ → ℤ) (live : Set ℤ) (hE : H2Q3MEnv C Q Nb Mn ε ps lim o mem live) (τ : Fin o.T)
    (cl : (o.G.fam τ).Cls) (hv : (o.G.fam τ).ValidCls o.D.anchor cl) {top : ℕ} (htop : o.r₀ ≤ top) :
    o.smpT+(τ.val*o.NC+h2Q3ClsCode (o.G.fam τ) cl)*o.F+o.F ≤ top ∧
    ∀ f : Fin o.F, ∃ sb : ℕ,
      mem (o.smpT+(τ.val*o.NC+h2Q3ClsCode (o.G.fam τ) cl)*o.F+f.val) = (sb : ℤ) ∧
      ((o.smpT+(τ.val*o.NC+h2Q3ClsCode (o.G.fam τ) cl)*o.F+f.val : ℕ) : ℤ) ∈ live ∧
      H2Q3MSmpAt ((o.G.fam τ).U f) ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f) (o.smp τ cl f)
        mem live sb top := by
  obtain ⟨hn, source, plan, bb, hb, hrec⟩ := hE
  obtain ⟨hseg0, hd11, hf11, hbase, hpolAt, -, hsmpAt, -, hR, hNC⟩ := hrec
  obtain ⟨hfrd, hDict, hLn, -⟩ := hbase
  obtain ⟨hsmf, hsmd, hsm3⟩ := hsmpAt
  have hcode : h2Q3ClsCode (o.G.fam τ) cl < o.NC := by
    have := h2q3s7c_clsCode_lt (o.G.fam τ) cl
    rw [hNC]
    have e1 := (hLn τ).1
    have e2 := (hLn τ).2
    rw [e1, e2] at this
    exact this
  have hsb0 := mrp_smp_bound τ.val (h2Q3ClsCode (o.G.fam τ) cl) o.NC o.T o.F τ.isLt hcode
  refine ⟨by omega, fun f => ?_⟩
  obtain ⟨base, e1, e2, e3, e4⟩ := hsm3 τ cl hv f
  refine ⟨base, e1, ?_, ?_, ?_⟩
  · have := m2_dense_mem hsmd (i := (τ.val*o.NC+h2Q3ClsCode (o.G.fam τ) cl)*o.F+f.val)
      (by have := f.isLt; omega)
    simpa [add_assoc] using this
  · exact ⟨Nat.zero_le _, by omega, e3⟩
  · intro p
    obtain ⟨ptr, t1, t2, t3, t4⟩ := e4 p
    exact ⟨ptr, t1, t2, ⟨Nat.zero_le _, by omega, t4⟩⟩

/-- Append `t` to the right spine of `s` (re-association of `;;`). -/
def Stmt.cat : Stmt → Stmt → Stmt
  | .seq a b, t => .seq a (Stmt.cat b t)
  | s, t => .seq s t

theorem mrc_exec_cat {lim : Limits} {P : Program} {d : ℕ} : ∀ (s t : Stmt) {σ σ' : State} {c : ℕ}
    {r r' : Set ℤ}, OracleNativeInitializedExec lim P d (s ;; t) σ σ' c r r' →
    OracleNativeInitializedExec lim P d (Stmt.cat s t) σ σ' c r r' := by
  intro s
  induction s with
  | seq a b iha ihb =>
    intro t σ σ' c r r' h
    cases h with
    | seq e1 e2 =>
      cases e1 with
      | seq ea eb =>
        have := ihb t (.seq eb e2)
        have h3 := OracleNativeInitializedExec.seq ea this
        simpa [Stmt.cat, add_assoc] using h3
  | _ => intro t σ σ' c r r' h; exact h

theorem IEnds.seqC {lim : Limits} {P : Program} {d : ℕ} {σ : State} {r : Set ℤ} {T : ℕ}
    {s₁ s₂ : Stmt} {Q : State → Set ℤ → Prop} (T₁ : ℕ) {Q₁ : State → Set ℤ → Prop}
    (h₁ : IEnds lim P d s₁ σ r T₁ Q₁)
    (h₂ : ∀ σ' r', Q₁ σ' r' → IEnds lim P d s₂ σ' r' (T-T₁) Q) (hT : T₁ ≤ T) :
    IEnds lim P d (Stmt.cat s₁ s₂) σ r T Q := by
  obtain ⟨σ', c, r', he, hc, hq⟩ := IEnds.seq T₁ h₁ h₂ hT
  exact ⟨σ', c, r', mrc_exec_cat _ _ he, hc, hq⟩

theorem mrc_exec_uncat {lim : Limits} {P : Program} {d : ℕ} : ∀ (s t : Stmt) {σ σ' : State} {c : ℕ}
    {r r' : Set ℤ}, OracleNativeInitializedExec lim P d (Stmt.cat s t) σ σ' c r r' →
    OracleNativeInitializedExec lim P d (s ;; t) σ σ' c r r' := by
  intro s
  induction s with
  | seq a b iha ihb =>
    intro t σ σ' c r r' h
    cases h with
    | seq e1 e2 =>
      have := ihb t e2
      cases this with
      | seq eb ec =>
        have := OracleNativeInitializedExec.seq (OracleNativeInitializedExec.seq e1 eb) ec
        simpa [add_assoc] using this
  | _ => intro t σ σ' c r r' h; exact h

theorem mrc_exec_seq_mono {lim : Limits} {P : Program} {d : ℕ} {a X Y : Stmt}
    (hXY : ∀ {σ σ' : State} {c : ℕ} {r r' : Set ℤ}, OracleNativeInitializedExec lim P d X σ σ' c r r' →
      OracleNativeInitializedExec lim P d Y σ σ' c r r')
    {σ σ' : State} {c : ℕ} {r r' : Set ℤ} (h : OracleNativeInitializedExec lim P d (a ;; X) σ σ' c r r') :
    OracleNativeInitializedExec lim P d (a ;; Y) σ σ' c r r' := by
  cases h with
  | seq e1 e2 => exact .seq e1 (hXY e2)

theorem IEnds.seqA {lim : Limits} {P : Program} {d : ℕ} {σ : State} {r : Set ℤ} {T : ℕ}
    {a b c : Stmt} {Q : State → Set ℤ → Prop} (T₁ : ℕ) {Q₁ : State → Set ℤ → Prop}
    (h₁ : IEnds lim P d (a ;; b) σ r T₁ Q₁)
    (h₂ : ∀ σ' r', Q₁ σ' r' → IEnds lim P d c σ' r' (T-T₁) Q) (hT : T₁ ≤ T) :
    IEnds lim P d (a ;; (b ;; c)) σ r T Q := by
  obtain ⟨σ', n, r', he, hc, hq⟩ := IEnds.seq T₁ h₁ h₂ hT
  refine ⟨σ', n, r', ?_, hc, hq⟩
  cases he with
  | seq e1 e3 =>
    cases e1 with
    | seq ea eb =>
      have := OracleNativeInitializedExec.seq ea (OracleNativeInitializedExec.seq eb e3)
      simpa [add_assoc] using this

theorem IEnds.ofCat {lim : Limits} {P : Program} {d : ℕ} {σ : State} {r : Set ℤ} {T : ℕ}
    {s t : Stmt} {Q : State → Set ℤ → Prop} (h : IEnds lim P d (Stmt.cat s t) σ r T Q) :
    IEnds lim P d (s ;; t) σ r T Q := by
  obtain ⟨σ', n, r', he, hc, hq⟩ := h
  exact ⟨σ', n, r', mrc_exec_uncat _ _ he, hc, hq⟩

/-- `h2q3mrSetup` from the flattened form proved in `mrc_setup`. -/
theorem IEnds.setup_of_cat {lim : Limits} {P : Program} {d : ℕ} {σ : State} {r : Set ℤ} {T : ℕ}
    {Q : State → Set ℤ → Prop} (A : H2Q3MAddr)
    (h : IEnds lim P d (Stmt.cat (Stmt.cat (.call A.bases [v 0, v 22, v 27] 39)
      (.set 32 (v 30 +' M (v 26)) ;; .set 33 (v 32 +' M (v 26 +' k 1)) ;;
      .call A.bidx [v 3, v 16, v 27, v 28, v 11, v 33] 39))
      (Stmt.cat (mrpUnits A)
      (.set 35 (v 31) ;; .ite (.lt (v 31) (v 34)) (.set 35 (v 34)) .skip ;;
      .set 36 (v 33 +' M (v 26 +' k 2)) ;; .set 37 (v 36 +' v 35) ;;
      .call (A.run+4) [v 36, v 35 +' v 35] 39))) σ r T Q) :
    IEnds lim P d (h2q3mrSetup A) σ r T Q := by
  obtain ⟨σ', n, r', he, hc, hq⟩ := h
  refine ⟨σ', n, r', ?_, hc, hq⟩
  have hU : ∀ {σ σ' : State} {c : ℕ} {r r' : Set ℤ},
      OracleNativeInitializedExec lim P d (Stmt.cat (mrpUnits A) (.set 35 (v 31) ;; .ite (.lt (v 31) (v 34)) (.set 35 (v 34)) .skip ;;
      .set 36 (v 33 +' M (v 26 +' k 2)) ;; .set 37 (v 36 +' v 35) ;;
      .call (A.run+4) [v 36, v 35 +' v 35] 39)) σ σ' c r r' →
      OracleNativeInitializedExec lim P d (h2q3mrUnits A ;; (.set 35 (v 31) ;; .ite (.lt (v 31) (v 34)) (.set 35 (v 34)) .skip ;;
      .set 36 (v 33 +' M (v 26 +' k 2)) ;; .set 37 (v 36 +' v 35) ;;
      .call (A.run+4) [v 36, v 35 +' v 35] 39)) σ σ' c r r' := fun h => mrc_exec_uncat _ _ h
  exact mrc_exec_seq_mono (a := .call A.bases [v 0, v 22, v 27] 39) (X := _) (Y := _)
    (fun h1 => mrc_exec_seq_mono (fun h2 => mrc_exec_seq_mono (fun h3 => mrc_exec_seq_mono hU h3) h2) h1) he

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunPreB` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: setup, `bases` then `bidx` (`mrc_ab`)

Pre: the state after `dims` (memory `σ.mem` agrees with `mem` outside `[rr,rr+3) ∪ [sm,sm+8F) ∪
[kt,kt+SC)`, the three sums at `rr`). Layout `bw = rr+4`, `bi = bw+count·F+sites`, `sm = bi+count`,
`kt = sm+8F`, `sc = kt+K+Mq`. Post: registers `32 = kt+K`, `33 = sc`; memory changed only in
`[bw, sm) ∪ [sc, sc+SC)`; the word table at `bw` (rows `W r := o.G.bw τ (rank⁻¹ r)`), `bi[r] = h2Q3MBIdx`.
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

open Classical in
/-- `D.rank` as an equivalence. -/
def mrcRankE {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp) : D.Base ≃ Fin D.count :=
  letI := D.fin
  letI := D.ord
  alignedCappedBaseOffsetRank D.sites D.cap (alignedBlockOffsets _) rfl

theorem mrcRankE_apply {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp) (β : D.Base) :
    mrcRankE D β = D.rank β := rfl

section

variable {lim : Limits} {P : Program} {d : ℕ} {C : MixCert} {Q : H2MDictReq} {Nb : ℕ}
  {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}

set_option maxHeartbeats 4000000 in
theorem mrc_ab (A : H2Q3MAddr) {c2 c3 : ℕ} (hB : H2Q3MBasesSpec C Q Nb Mn ε ps c2 A P)
    (hBi : H2Q3MBidxSpec c3 A P) (hS : Std lim) (hd : d+3 ≤ lim.depth)
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3MObj C x hp) (τ : Fin o.T)
    {cl : (o.G.fam τ).Cls} {mem : ℕ → ℤ} {live r : Set ℤ} {us top rr bw bi sm kt K Mq sc T1 T2 T : ℕ}
    {σ : State}
    (hE : H2Q3MEnv C Q Nb Mn ε ps lim o mem live)
    (hU : H2Q3MUnits (o.G.fam τ) (selPolicy C (o.sel τ)) cl mem live us top)
    (htop : top ≤ rr) (hfr : o.fr₀ ≤ top) (hbw : bw = rr+4)
    (hbi : bi = bw+o.D.count*o.F+h2QSites x hp) (hsm : sm = bi+o.D.count) (hkt : kt = sm+8*o.F)
    (hsc : sc = kt+K+Mq)
    (hus : us ≤ lim.space) (hws : sc+(∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L) ≤ lim.space)
    (hsame : ∀ y, (y < rr ∨ rr+3 ≤ y) → (y < sm ∨ sm+8*o.F ≤ y) →
      (y < kt ∨ kt+(∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L) ≤ y) → σ.mem y = mem y)
    (hr : live ⊆ r) (mK : σ.mem rr = (K : ℤ)) (mM : σ.mem (rr+1) = (Mq : ℤ))
    (LK : ((rr : ℕ) : ℤ) ∈ r) (LM : ((rr+1 : ℕ) : ℤ) ∈ r)
    (g0 : σ.loc 0 = o.r₀) (g3 : σ.loc 3 = us) (g11 : σ.loc 11 = o.D.count) (g16 : σ.loc 16 = o.F)
    (g22 : σ.loc 22 = τ.val) (g26 : σ.loc 26 = rr) (g27 : σ.loc 27 = bw) (g28 : σ.loc 28 = bi)
    (g30 : σ.loc 30 = kt)
    (h5 : (((5^(h2QSites x hp+1) : ℕ)) : ℤ) ≤ lim.word) (hτ : (τ.val : ℤ) ≤ lim.word)
    (hprod : (((∏ f, h2Q3MDin (o.G.fam τ) cl f : ℕ)) : ℤ) ≤ lim.word)
    (hT1 : c2*((o.D.count+1)*(h2QSites x hp+1)^2)+50 ≤ T1)
    (hT2 : c3*((o.D.count+1)*(∑ f, (((o.G.fam τ).U f).n+2)+1)+∑ f, (((o.G.fam τ).U f).n+2)^2+
      o.F*((o.G.fam τ).L+1))+100 ≤ T2) (hT : T1+T2 ≤ T) :
    IEnds lim P d (Stmt.cat (.call A.bases [v 0, v 22, v 27] 39)
      (.set 32 (v 30 +' M (v 26)) ;; .set 33 (v 32 +' M (v 26 +' k 1)) ;;
      .call A.bidx [v 3, v 16, v 27, v 28, v 11, v 33] 39)) σ r T fun σ' r' =>
      (∀ i, i ≠ 32 → i ≠ 33 → i ≠ 39 → σ'.loc i = σ.loc i) ∧
      σ'.loc 32 = ((kt+K : ℕ) : ℤ) ∧ σ'.loc 33 = (sc : ℤ) ∧
      SameOn (fun y => (y < bw ∨ sm ≤ y) ∧
        (y < sc ∨ sc+(∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L) ≤ y)) σ.mem σ'.mem ∧
      r ⊆ r' ∧ H2Q3SIn r' 0 (bw+o.D.count*o.F) bw (o.D.count*o.F) ∧
      (∀ (β : o.D.Base) (f : Fin o.F),
        σ'.mem (bw+(o.D.rank β).val*o.F+f.val) = (h2Q3WordCode (o.G.bw τ β f) : ℤ)) ∧
      H2Q3SIn r' 0 (bi+o.D.count) bi o.D.count ∧
      ∀ r : Fin o.D.count, σ'.mem (bi+r.val) =
        h2Q3MBIdx (o.G.fam τ) cl (fun f => o.G.bw τ ((mrcRankE o.D).symm r) f) := by
  have hspw := hS.space_le
  have hc100 := hS.const_le
  have hr11 : o.r₀+11 ≤ o.fr₀ := by
    obtain ⟨hn, source, plan, bb, hb, hrec⟩ := hE
    exact hrec.2.2.1
  have hlay : bw+o.D.count*o.F+h2QSites x hp ≤ lim.space := by omega
  have hr0 : (o.r₀ : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : o.r₀ ≤ lim.space)) hspw
  have hbelow : ∀ y < o.fr₀, σ.mem y = mem y := fun y hy => hsame y (Or.inl (by omega))
    (Or.inl (by omega)) (Or.inl (by omega))
  have hE1 := h2Q3MR_env_frame_done C Q Nb Mn ε ps lim o mem σ.mem live r hE hbelow hr
  have hsum := mrp_sum_n C Q Nb Mn ε ps o mem live hE τ
  refine IEnds.seqC T1 (mrs_bases A hB hS hd o τ (σ := σ) hE1 g0 g22 g27 (by omega) hlay h5 hr0 hτ hT1) ?_
    (by omega)
  rintro σ2 r2 ⟨hl2, hso, hr2, hin, hb2⟩
  have hbelow2 : ∀ z, z < top → σ2.mem z = mem z := fun z hz => by
    rw [hso z (Or.inl (by omega))]; exact hsame z (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
  have hr2' : live ⊆ r2 := hr.trans hr2
  have hn5 : ∀ f, (((5^(((o.G.fam τ).U f).n+1) : ℕ)) : ℤ) ≤ lim.word := fun f => by
    refine le_trans ?_ h5
    have : ((o.G.fam τ).U f).n ≤ h2QSites x hp := by
      rw [← hsum]; exact Finset.single_le_sum (f := fun f => ((o.G.fam τ).U f).n) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ f)
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)
  have hW : ∀ (r : Fin o.D.count) (f : Fin o.F), σ2.mem (bw+r.val*o.F+f.val) =
      (h2Q3WordCode (o.G.bw τ ((mrcRankE o.D).symm r) f) : ℤ) := fun r f => by
    have := hb2 ((mrcRankE o.D).symm r) f
    rwa [← mrcRankE_apply, Equiv.apply_symm_apply] at this
  have hmk : σ2.mem rr = (K : ℤ) := by rw [hso rr (Or.inl (by omega))]; exact mK
  have hmm : σ2.mem (rr+1) = (Mq : ℤ) := by rw [hso (rr+1) (Or.inl (by omega))]; exact mM
  refine (mrs_bidx A hBi hS hd (fam := o.G.fam τ) (pol := selPolicy C (o.sel τ)) (cl := cl)
    (mem0 := mem) (live0 := live) (r := r2) (us := us) (top0 := top) (top := bw+o.D.count*o.F) (bw := bw)
    (bi := bi) (count := o.D.count) (rr := rr) (kt0 := kt) (K := K) (Mq := Mq) (sc := sc)
    (fun r => fun f => o.G.bw τ ((mrcRankE o.D).symm r) f) (σ := σ2) hU hbelow2 hr2' (by omega)
    (by rw [hl2 3 (by omega)]; exact g3) (by rw [hl2 16 (by omega)]; exact g16)
    (by rw [hl2 26 (by omega)]; exact g26) (by rw [hl2 27 (by omega)]; exact g27)
    (by rw [hl2 28 (by omega)]; exact g28) (by rw [hl2 11 (by omega)]; exact g11)
    (by rw [hl2 30 (by omega)]; exact g30) hmk hmm (hr2 LK) (hr2 LM) hW hin (by omega) (by omega)
    (by omega) hus (by omega) hsc hws hn5 hprod (T := T-T1) (by omega)).mono (le_refl _) ?_
  rintro σ3 r3 ⟨hl3, hk32, hk33, hs3, hr3, hin3, hbv⟩
  refine ⟨fun i h32 h33 h39 => by rw [hl3 i h32 h33 h39, hl2 i h39], hk32, hk33, fun y hy => ?_,
    hr2.trans hr3, ?_, fun β f => ?_, hin3, hbv⟩
  · rw [hs3 y ⟨by omega, hy.2⟩]
    exact hso y (by omega)
  · exact h2q3s7c_in_mono hin hr3 le_rfl
  · have hlt : (o.D.rank β).val*o.F+f.val < o.D.count*o.F := by
      have h1 := Nat.mul_le_mul_right o.F (show (o.D.rank β).val+1 ≤ o.D.count from (o.D.rank β).isLt)
      have h2 := f.isLt
      linarith only [h1, h2]
    rw [hs3 _ ⟨Or.inl (by omega), Or.inl (by omega)⟩]
    exact hb2 β f

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunPreC` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: setup, the `units` configuration (`mrc_cfg`)

`mrc_cfg`: the static hypotheses `MruCfg` of `mru_units` in the memory `μ` after `bases`/`bidx`
(which changed only `[bw, sm) ∪ [sc, ..)`), from the environment and the `dims` cells.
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

variable {F : ℕ} {fam : Mix.UnitFam F} {pol : fam.Policy} {cl : fam.Cls}

theorem mrc_mruKt {kt : ℕ} : mruKt fam pol cl kt F = kt+∑ f : Fin F, mrpCat fam pol cl f*5^(fam.U f).n := by
  unfold mruKt mruOff
  rw [← Fin.sum_univ_eq_sum_range (fun i => mruCat fam pol cl i*mruPw fam i) F]
  simp [mruCat_fin, mruPw_fin]

theorem mrc_mruUm {um : ℕ} : mruUm fam pol cl um F = um+∑ f : Fin F, h2Q3MDin fam cl f*mrpCat fam pol cl f := by
  unfold mruUm mruOff
  rw [← Fin.sum_univ_eq_sum_range (fun i => mruDin fam cl i*mruCat fam pol cl i) F]
  simp [mruCat_fin, mruDin_fin]

theorem mrc_scr : ∑ i ∈ Finset.range F, mruScr fam i = ∑ f : Fin F, h2Q3MScr (fam.U f).n fam.L := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => mruScr fam i) F]
  simp [mruScr_fin]

variable {lim : Limits} {smp : fam.Smp pol} {X : MruP}

/-- `MruCfg` in a memory `μ` that agrees with `mem` below `top`, from the pieces. -/
theorem mrc_cfg {mem μ : ℕ → ℤ} {live r : Set ℤ} {us top sbt sm kt K Mq SC : ℕ}
    (hU : H2Q3MUnits fam pol cl mem live us top) (hSame : ∀ z < top, μ z = mem z) (hr : live ⊆ r)
    (hSmp : ∀ f : Fin F, ∃ sb : ℕ, mem (sbt+f.val) = (sb : ℤ) ∧ ((sbt+f.val : ℕ) : ℤ) ∈ live ∧
      H2Q3MSmpAt (fam.U f) (fam.uact pol cl f) (smp cl f) mem live sb top)
    (hsbt : sbt+F ≤ top)
    (hword : ∀ f, ((h2Q3SUnitWord (fam.U f).n (fam.U f).L : ℕ) : ℤ) ≤ lim.word)
    (hcat : ∀ f : Fin F, μ (sm+3*F+3*f.val+1) = (mrpCat fam pol cl f : ℕ) ∧
      ((sm+3*F+3*f.val+1 : ℕ) : ℤ) ∈ r)
    (hpw : ∀ f : Fin F, μ (sm+6*F+2*f.val+1) = ((5^(fam.U f).n : ℕ) : ℤ) ∧
      ((sm+6*F+2*f.val+1 : ℕ) : ℤ) ∈ r)
    (hdin : ∀ f : Fin F, μ (sm+f.val) = (h2Q3MDin fam cl f : ℕ) ∧ ((sm+f.val : ℕ) : ℤ) ∈ r)
    (htsm : top ≤ sm) (hus : us ≤ top) (hkt : sm+8*F ≤ kt)
    (hK : K = ∑ f : Fin F, mrpCat fam pol cl f*5^(fam.U f).n)
    (hMq : Mq = ∑ f : Fin F, h2Q3MDin fam cl f*mrpCat fam pol cl f)
    (hSC : SC = ∑ f : Fin F, h2Q3MScr (fam.U f).n fam.L)
    (hsp : kt+K+Mq+SC ≤ lim.space) :
    MruCfg lim fam pol cl smp ⟨us, top, sbt, sm, kt, kt+K, kt+K+Mq, SC⟩ μ r where
  hU := mrc_units_frame hU hSame hr le_rfl
  hSmp := fun f => by
    obtain ⟨sb, e1, e2, e3⟩ := hSmp f
    exact ⟨sb, by show μ (sbt+f.val) = _; rw [hSame _ (by have := f.isLt; omega)]; exact e1, hr e2,
      mru_smpAt_frame e3 hSame hr le_rfl⟩
  hword := hword
  hcat := hcat
  hpw := hpw
  hdin := hdin
  top_sm := htsm
  us_top := hus
  sm_kt := hkt
  um_eq := by show kt+K = _; rw [mrc_mruKt, hK]
  sc_eq := by show kt+K+Mq = _; rw [mrc_mruUm]; show kt+K+Mq = kt+K+_; rw [hMq]
  SC_eq := by show SC = _; rw [mrc_scr, hSC]
  sp := by simpa using hsp
  sbt_top := hsbt

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunPreD` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: block `setup` (`mrc_setup`)

`mrc_setup`: `bases ;; (32,33 := ..) ;; bidx ;; units ;; tail`, the whole of `h2q3mrSetup` (with the
corrected `mrpUnits`), from the state after `dims`. Post: registers `32 = kt+K`, `33 = sc`,
`34 = ∏ dout`, `35 = V = max IN OUT`, `36 = sc+SC`, `37 = sc+SC+V`, all others except `39..50` kept;
memory changed only in `[bw, sm) ∪ [kt, sc+SC+2V)` and the four `units` cell families; the word table
and `bi`; the unit tables (`MruTabs`); the buffers `[sc+SC, sc+SC+2V)` are `0` and live.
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

variable {lim : Limits} {P : Program} {d : ℕ} {C : MixCert} {Q : H2MDictReq} {Nb : ℕ}
  {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}

set_option maxHeartbeats 8000000 in
/-- The `units` and `tail` part of `setup`, after `ab`. -/
theorem mrc_ut (A : H2Q3MAddr) {c4 c5 : ℕ} (hKT : H2Q3MKeyTabSpec c4 A P)
    (hUM : H2Q3MUmapSpec c5 A P) (hS : Std lim) (hd : d+3 ≤ lim.depth)
    (hZ : P[A.run+4]? = some h2q3m3Zero)
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3MObj C x hp) (τ : Fin o.T)
    {cl : (o.G.fam τ).Cls} {μ : ℕ → ℤ} {r : Set ℤ} {us top sbt rr sm kt K Mq T4 T : ℕ} {σ : State}
    (cfg : MruCfg lim (o.G.fam τ) (selPolicy C (o.sel τ)) cl (o.smp τ)
      ⟨us, top, sbt, sm, kt, kt+K, kt+K+Mq, ∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L⟩ μ r)
    (hσm : σ.mem = μ)
    (g3 : σ.loc 3 = us) (g16 : σ.loc 16 = o.F) (g24 : σ.loc 24 = (o.G.fam τ).L) (g25 : σ.loc 25 = sbt)
    (g26 : σ.loc 26 = rr) (g29 : σ.loc 29 = sm) (g30 : σ.loc 30 = kt) (g31 : σ.loc 31 = ((∏ f, h2Q3MDin (o.G.fam τ) cl f : ℕ) : ℤ))
    (g32 : σ.loc 32 = ((kt+K : ℕ) : ℤ)) (g33 : σ.loc 33 = (kt+K+Mq : ℕ))
    (hmS : μ (rr+2) = ((∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L : ℕ) : ℤ))
    (hLS : ((rr+2 : ℕ) : ℤ) ∈ r) (hrr : rr+3 ≤ lim.space) (hrs : rr+3 ≤ sm)
    (hsp2 : kt+K+Mq+(∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L)+
      2*max (∏ f, h2Q3MDin (o.G.fam τ) cl f) (∏ f, h2Q3MDout (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl f)
      ≤ lim.space)
    (hT4 : 13*(2*max (∏ f, h2Q3MDin (o.G.fam τ) cl f)
      (∏ f, h2Q3MDout (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl f))+6+100 ≤ T4)
    (hT : mruUnitsT (o.G.fam τ) (selPolicy C (o.sel τ)) cl (o.smp τ) c4 c5+T4 ≤ T) :
    IEnds lim P d (Stmt.cat (mrpUnits A)
      (.set 35 (v 31) ;; .ite (.lt (v 31) (v 34)) (.set 35 (v 34)) .skip ;;
      .set 36 (v 33 +' M (v 26 +' k 2)) ;; .set 37 (v 36 +' v 35) ;;
      .call (A.run+4) [v 36, v 35 +' v 35] 39)) σ r T fun σ' r' =>
      (∀ i, i ≠ 34 → i ≠ 35 → i ≠ 36 → i ≠ 37 → i ≠ 39 → i ≠ 40 → i ≠ 41 → i ≠ 42 → i ≠ 43 → i ≠ 44 →
        i ≠ 45 → i ≠ 46 → i ≠ 47 → i ≠ 48 → i ≠ 49 → i ≠ 50 → σ'.loc i = σ.loc i) ∧
      σ'.loc 34 = ((∏ f, h2Q3MDout (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl f : ℕ) : ℤ) ∧
      σ'.loc 35 = ((max (∏ f, h2Q3MDin (o.G.fam τ) cl f)
        (∏ f, h2Q3MDout (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl f) : ℕ) : ℤ) ∧
      σ'.loc 36 = ((kt+K+Mq+(∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L) : ℕ) : ℤ) ∧
      σ'.loc 37 = ((kt+K+Mq+(∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L)+
        max (∏ f, h2Q3MDin (o.G.fam τ) cl f)
        (∏ f, h2Q3MDout (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl f) : ℕ) : ℤ) ∧
      (∀ y, (y < kt ∨ kt+K+Mq+(∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L)+
        2*max (∏ f, h2Q3MDin (o.G.fam τ) cl f)
        (∏ f, h2Q3MDout (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl f) ≤ y) →
        (∀ f : Fin o.F, y ≠ sm+o.F+f.val ∧ y ≠ sm+3*o.F+3*f.val ∧ y ≠ sm+3*o.F+3*f.val+2 ∧
          y ≠ sm+6*o.F+2*f.val) → σ'.mem y = μ y) ∧
      (∀ z, kt+K+Mq+(∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L) ≤ z →
        z < kt+K+Mq+(∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L)+
          2*max (∏ f, h2Q3MDin (o.G.fam τ) cl f)
          (∏ f, h2Q3MDout (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl f) →
        σ'.mem z = 0 ∧ (z : ℤ) ∈ r') ∧ r ⊆ r' ∧
      ∀ f : Fin o.F,
        MruTabs ((o.G.fam τ).U f) ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f)
          ((o.G.fam τ).clsρ cl f) (o.smp τ cl f) σ'.mem r'
          (mruKt (o.G.fam τ) (selPolicy C (o.sel τ)) cl kt f.val)
          (mruUm (o.G.fam τ) (selPolicy C (o.sel τ)) cl (kt+K) f.val) ∧
        σ'.mem (sm+o.F+f.val) = (mruDout (o.G.fam τ) (selPolicy C (o.sel τ)) cl (o.smp τ) f.val : ℕ) ∧
        σ'.mem (sm+3*o.F+3*f.val) = (mruUm (o.G.fam τ) (selPolicy C (o.sel τ)) cl (kt+K) f.val : ℕ) ∧
        σ'.mem (sm+3*o.F+3*f.val+2) = (mruDout (o.G.fam τ) (selPolicy C (o.sel τ)) cl (o.smp τ) f.val : ℕ) ∧
        σ'.mem (sm+6*o.F+2*f.val) = (mruKt (o.G.fam τ) (selPolicy C (o.sel τ)) cl kt f.val : ℕ) ∧
        ((sm+o.F+f.val : ℕ) : ℤ) ∈ r' ∧ ((sm+3*o.F+3*f.val : ℕ) : ℤ) ∈ r' ∧
        ((sm+3*o.F+3*f.val+2 : ℕ) : ℤ) ∈ r' ∧ ((sm+6*o.F+2*f.val : ℕ) : ℤ) ∈ r' := by
  have hspw := hS.space_le
  have hc100 := hS.const_le
  set SC := ∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L with hSCdef
  set IN := ∏ f, h2Q3MDin (o.G.fam τ) cl f with hINdef
  set OUT := ∏ f, h2Q3MDout (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl f with hOUTdef
  have hout : ((OUT : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by have := le_max_right IN OUT; omega : OUT ≤ lim.space)) hspw
  have hsmkt : sm+8*o.F ≤ kt := cfg.sm_kt
  refine IEnds.seqC (mruUnitsT (o.G.fam τ) (selPolicy C (o.sel τ)) cl (o.smp τ) c4 c5)
    (mru_units A hKT hUM hS hd cfg g3 g16 g24 g25 g29 g30 g32 g33 hσm hout) ?_ (by omega)
  rintro σ4 r4 ⟨hl4, h34, hm4, hr4, htb⟩
  have hm4' : ∀ y, (y < kt ∨ kt+K+Mq+SC ≤ y) → (∀ f : Fin o.F, y ≠ sm+o.F+f.val ∧
      y ≠ sm+3*o.F+3*f.val ∧ y ≠ sm+3*o.F+3*f.val+2 ∧ y ≠ sm+6*o.F+2*f.val) → σ4.mem y = μ y := hm4
  have hmS4 : σ4.mem (rr+2) = (SC : ℤ) := by
    rw [hm4' (rr+2) (Or.inl (by omega)) (fun f => ⟨by omega, by omega, by omega, by omega⟩)]; exact hmS
  have hl4' : ∀ i, 26 ≠ i → True := fun _ _ => trivial
  refine (mrs_tail A hS (by omega) hZ (σ := σ4) (r := r4) (rr := rr) (sc := kt+K+Mq) (SC := SC)
    (IN := IN) (OUT := OUT) (T := T-mruUnitsT (o.G.fam τ) (selPolicy C (o.sel τ)) cl (o.smp τ) c4 c5)
    (by rw [hl4 26 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)]; exact g26)
    (by rw [hl4 31 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)]; exact g31)
    (by rw [hl4 33 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)]; exact g33)
    h34 hmS4 (hr4 hLS) hrr (by omega) (by omega)).mono (le_refl _) ?_
  rintro σ5 r5 ⟨hl5, h35, h36, h37, hm5, hr5, hz5⟩
  refine ⟨fun i a34 a35 a36 a37 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50 => ?_, ?_, h35, h36, h37,
    ?_, fun z hz1 hz2 => ?_, hr4.trans hr5, fun f => ?_⟩
  · rw [hl5 i a35 a36 a37 a39]; exact hl4 i a34 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50
  · rw [hl5 34 (by omega) (by omega) (by omega) (by omega)]; exact h34
  · intro y hy hf
    rw [hm5]
    simp only [m3zeroMem]
    rw [if_neg (by omega)]
    exact hm4' y (by omega) hf
  · refine ⟨?_, hz5 z hz1 (by omega)⟩
    rw [hm5]; simp only [m3zeroMem]; rw [if_pos ⟨hz1, by omega⟩]
  · obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9⟩ := htb f
    have fl := f.isLt
    have hscF : kt+K+Mq = mruUm (o.G.fam τ) (selPolicy C (o.sel τ)) cl (kt+K) o.F := cfg.sc_eq
    have hkF : kt+K = mruKt (o.G.fam τ) (selPolicy C (o.sel τ)) cl kt o.F := cfg.um_eq
    have hk1 := mruOff_mono (fun i => mruCat (o.G.fam τ) (selPolicy C (o.sel τ)) cl i*mruPw (o.G.fam τ) i)
      kt (show f.val+1 ≤ o.F by omega)
    have hk2 := mruOff_succ (fun i => mruCat (o.G.fam τ) (selPolicy C (o.sel τ)) cl i*mruPw (o.G.fam τ) i)
      kt f.val
    have hu1 := mruOff_mono (fun i => mruDin (o.G.fam τ) cl i*mruCat (o.G.fam τ) (selPolicy C (o.sel τ)) cl i)
      (kt+K) (show f.val+1 ≤ o.F by omega)
    have hu2 := mruOff_succ (fun i => mruDin (o.G.fam τ) cl i*mruCat (o.G.fam τ) (selPolicy C (o.sel τ)) cl i)
      (kt+K) f.val
    simp only [mruCat_fin, mruPw_fin, mruDin_fin] at hk2 hu2
    have hsame5 : ∀ y, y < kt+K+Mq+SC → σ5.mem y = σ4.mem y := fun y hy => by
      rw [hm5]; simp only [m3zeroMem]; rw [if_neg (by omega)]
    have hkr : mruKt (o.G.fam τ) (selPolicy C (o.sel τ)) cl kt f.val +
        (((o.G.fam τ).U f).catalog ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f).j).length*5^((o.G.fam τ).U f).n
        ≤ kt+K := by
      have e1 : mrpCat (o.G.fam τ) (selPolicy C (o.sel τ)) cl f =
        (((o.G.fam τ).U f).catalog ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f).j).length := rfl
      rw [e1] at hk2
      unfold mruKt at hkF ⊢
      omega
    have hur : mruUm (o.G.fam τ) (selPolicy C (o.sel τ)) cl (kt+K) f.val +
        (h2Q3MProf ((o.G.fam τ).U f) ((o.G.fam τ).clsρ cl f)).length*
          (((o.G.fam τ).U f).catalog ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f).j).length
        ≤ kt+K+Mq := by
      have e1 : mrpCat (o.G.fam τ) (selPolicy C (o.sel τ)) cl f =
        (((o.G.fam τ).U f).catalog ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f).j).length := rfl
      have e2 : h2Q3MDin (o.G.fam τ) cl f =
        (h2Q3MProf ((o.G.fam τ).U f) ((o.G.fam τ).clsρ cl f)).length := rfl
      rw [e1, e2] at hu2
      unfold mruUm at hscF ⊢
      omega
    refine ⟨t1.frame hr5 (fun y a b => hsame5 y (lt_of_lt_of_le b (le_trans hkr (by omega))))
        (fun y a b => hsame5 y (lt_of_lt_of_le b (le_trans hur (by omega)))),
      ?_, ?_, ?_, ?_, hr5 t6, hr5 t7, hr5 t8, hr5 t9⟩
    · rw [hsame5 _ (by omega)]; exact t2
    · rw [hsame5 _ (by omega)]; exact t3
    · rw [hsame5 _ (by omega)]; exact t4
    · rw [hsame5 _ (by omega)]; exact t5

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunPreE` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: block `setup` composed (`mrc_setup`)

`mrc_setup`: `bases ;; (32,33 := ..) ;; bidx ;; units ;; tail` from the state after `dims`
(`mrc_ab` then `mrc_ut`). Layout: `bw = rr+4`, `bi = bw+count·F+sites`, `sm = bi+count`, `kt = sm+8F`,
`sc = kt+K+Mq` (`K, Mq, SC` the three sums at `rr, rr+1, rr+2`). Post: registers `32 = kt+K`,
`33 = sc`, `34 = ∏ dout`, `35 = V`, `36 = sc+SC`, `37 = sc+SC+V`, others except `39..50` kept; memory
changed only in `[bw, sm) ∪ [kt, sc+SC+2V)` and the four `units` cell families; the word table, `bi`
(`bi[r] = h2Q3MBIdx (W r)`, `W r = o.G.bw τ (rank⁻¹ r)`), the unit tables `MruTabs`; buffers zero and live.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open OmegaLite
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ} {C : MixCert} {Q : H2MDictReq} {Nb : ℕ}
  {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}

set_option maxHeartbeats 8000000 in
theorem mrc_setup (A : H2Q3MAddr) {c2 c3 c4 c5 : ℕ} (hB : H2Q3MBasesSpec C Q Nb Mn ε ps c2 A P)
    (hBi : H2Q3MBidxSpec c3 A P) (hKT : H2Q3MKeyTabSpec c4 A P)
    (hUM : H2Q3MUmapSpec c5 A P) (hZ : P[A.run+4]? = some h2q3m3Zero) (hS : Std lim) (hd : d+3 ≤ lim.depth)
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3MObj C x hp) (τ : Fin o.T)
    {cl : (o.G.fam τ).Cls} {mem : ℕ → ℤ} {live r : Set ℤ} {us top sbt rr bw bi sm kt K Mq sc T1 T2 T4 T : ℕ}
    {σ : State}
    (hE : H2Q3MEnv C Q Nb Mn ε ps lim o mem live)
    (hU : H2Q3MUnits (o.G.fam τ) (selPolicy C (o.sel τ)) cl mem live us top)
    (htop : top ≤ rr) (hfr : o.fr₀ ≤ top) (hbw : bw = rr+4)
    (hbi : bi = bw+o.D.count*o.F+h2QSites x hp) (hsm : sm = bi+o.D.count) (hkt : kt = sm+8*o.F)
    (hsc : sc = kt+K+Mq)
    (hus : us ≤ top) (hws : sc+(∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L) ≤ lim.space)
    (hsame : ∀ y, (y < rr ∨ rr+3 ≤ y) → (y < sm ∨ sm+8*o.F ≤ y) →
      (y < kt ∨ kt+(∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L) ≤ y) → σ.mem y = mem y)
    (hr : live ⊆ r) (mK : σ.mem rr = (K : ℤ)) (mM : σ.mem (rr+1) = (Mq : ℤ))
    (LK : ((rr : ℕ) : ℤ) ∈ r) (LM : ((rr+1 : ℕ) : ℤ) ∈ r)
    (g0 : σ.loc 0 = o.r₀) (g3 : σ.loc 3 = us) (g11 : σ.loc 11 = o.D.count) (g16 : σ.loc 16 = o.F)
    (g22 : σ.loc 22 = τ.val) (g26 : σ.loc 26 = rr) (g27 : σ.loc 27 = bw) (g28 : σ.loc 28 = bi)
    (g30 : σ.loc 30 = kt)
    (h5 : (((5^(h2QSites x hp+1) : ℕ)) : ℤ) ≤ lim.word) (hτ : (τ.val : ℤ) ≤ lim.word)
    (hprod : (((∏ f, h2Q3MDin (o.G.fam τ) cl f : ℕ)) : ℤ) ≤ lim.word)
    (g24 : σ.loc 24 = (o.G.fam τ).L) (g25 : σ.loc 25 = sbt) (g29 : σ.loc 29 = sm)
    (g31 : σ.loc 31 = ((∏ f, h2Q3MDin (o.G.fam τ) cl f : ℕ) : ℤ))
    (hsbt : sbt+o.F ≤ top)
    (hSmp : ∀ f : Fin o.F, ∃ sb : ℕ, mem (sbt+f.val) = (sb : ℤ) ∧ ((sbt+f.val : ℕ) : ℤ) ∈ live ∧
      H2Q3MSmpAt ((o.G.fam τ).U f) ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f) (o.smp τ cl f) mem live sb top)
    (hword : ∀ f, ((h2Q3SUnitWord ((o.G.fam τ).U f).n ((o.G.fam τ).U f).L : ℕ) : ℤ) ≤ lim.word)
    (hcat : ∀ f : Fin o.F, σ.mem (sm+3*o.F+3*f.val+1) = (mrpCat (o.G.fam τ) (selPolicy C (o.sel τ)) cl f : ℕ) ∧
      ((sm+3*o.F+3*f.val+1 : ℕ) : ℤ) ∈ r)
    (hpw : ∀ f : Fin o.F, σ.mem (sm+6*o.F+2*f.val+1) = ((5^((o.G.fam τ).U f).n : ℕ) : ℤ) ∧
      ((sm+6*o.F+2*f.val+1 : ℕ) : ℤ) ∈ r)
    (hdin : ∀ f : Fin o.F, σ.mem (sm+f.val) = (h2Q3MDin (o.G.fam τ) cl f : ℕ) ∧ ((sm+f.val : ℕ) : ℤ) ∈ r)
    (hK : K = ∑ f : Fin o.F, mrpCat (o.G.fam τ) (selPolicy C (o.sel τ)) cl f*5^((o.G.fam τ).U f).n)
    (hMq : Mq = ∑ f : Fin o.F, h2Q3MDin (o.G.fam τ) cl f*mrpCat (o.G.fam τ) (selPolicy C (o.sel τ)) cl f)
    (hmS : σ.mem (rr+2) = ((∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L : ℕ) : ℤ))
    (hLS : ((rr+2 : ℕ) : ℤ) ∈ r) (hrr : rr+3 ≤ lim.space)
    (hsp2 : sc+(∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L)+
      2*max (∏ f, h2Q3MDin (o.G.fam τ) cl f) (∏ f, h2Q3MDout (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl f)
      ≤ lim.space)
    (hT4 : 13*(2*max (∏ f, h2Q3MDin (o.G.fam τ) cl f)
      (∏ f, h2Q3MDout (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl f))+6+100 ≤ T4)
    (hT1 : c2*((o.D.count+1)*(h2QSites x hp+1)^2)+50 ≤ T1)
    (hT2 : c3*((o.D.count+1)*(∑ f, (((o.G.fam τ).U f).n+2)+1)+∑ f, (((o.G.fam τ).U f).n+2)^2+
      o.F*((o.G.fam τ).L+1))+100 ≤ T2) (hT : T1+T2+mruUnitsT (o.G.fam τ) (selPolicy C (o.sel τ)) cl (o.smp τ) c4 c5+T4 ≤ T) :
    IEnds lim P d (Stmt.cat (Stmt.cat (.call A.bases [v 0, v 22, v 27] 39)
      (.set 32 (v 30 +' M (v 26)) ;; .set 33 (v 32 +' M (v 26 +' k 1)) ;;
      .call A.bidx [v 3, v 16, v 27, v 28, v 11, v 33] 39))
      (Stmt.cat (mrpUnits A)
      (.set 35 (v 31) ;; .ite (.lt (v 31) (v 34)) (.set 35 (v 34)) .skip ;;
      .set 36 (v 33 +' M (v 26 +' k 2)) ;; .set 37 (v 36 +' v 35) ;;
      .call (A.run+4) [v 36, v 35 +' v 35] 39))) σ r T fun σ' r' =>
      (∀ i, i ≠ 32 → i ≠ 33 → i ≠ 34 → i ≠ 35 → i ≠ 36 → i ≠ 37 → i ≠ 39 → i ≠ 40 → i ≠ 41 → i ≠ 42 →
        i ≠ 43 → i ≠ 44 → i ≠ 45 → i ≠ 46 → i ≠ 47 → i ≠ 48 → i ≠ 49 → i ≠ 50 → σ'.loc i = σ.loc i) ∧
      σ'.loc 32 = ((kt+K : ℕ) : ℤ) ∧ σ'.loc 33 = (sc : ℤ) ∧
          σ'.loc 34 = ((∏ f, h2Q3MDout (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl f : ℕ) : ℤ) ∧
      σ'.loc 35 = ((max (∏ f, h2Q3MDin (o.G.fam τ) cl f)
        (∏ f, h2Q3MDout (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl f) : ℕ) : ℤ) ∧
      σ'.loc 36 = ((kt+K+Mq+(∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L) : ℕ) : ℤ) ∧
      σ'.loc 37 = ((kt+K+Mq+(∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L)+
        max (∏ f, h2Q3MDin (o.G.fam τ) cl f)
        (∏ f, h2Q3MDout (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl f) : ℕ) : ℤ) ∧
      (∀ y, (y < bw ∨ sm ≤ y) → (y < kt ∨ kt+K+Mq+(∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L)+
        2*max (∏ f, h2Q3MDin (o.G.fam τ) cl f)
        (∏ f, h2Q3MDout (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl f) ≤ y) →
        (∀ f : Fin o.F, y ≠ sm+o.F+f.val ∧ y ≠ sm+3*o.F+3*f.val ∧ y ≠ sm+3*o.F+3*f.val+2 ∧
          y ≠ sm+6*o.F+2*f.val) → σ'.mem y = σ.mem y) ∧
      (∀ z, kt+K+Mq+(∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L) ≤ z →
        z < kt+K+Mq+(∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L)+
          2*max (∏ f, h2Q3MDin (o.G.fam τ) cl f)
          (∏ f, h2Q3MDout (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl f) →
        σ'.mem z = 0 ∧ (z : ℤ) ∈ r') ∧ r ⊆ r' ∧
      H2Q3SIn r' 0 (bw+o.D.count*o.F) bw (o.D.count*o.F) ∧
      (∀ (β : o.D.Base) (f : Fin o.F),
        σ'.mem (bw+(o.D.rank β).val*o.F+f.val) = (h2Q3WordCode (o.G.bw τ β f) : ℤ)) ∧
      H2Q3SIn r' 0 (bi+o.D.count) bi o.D.count ∧
      (∀ r : Fin o.D.count, σ'.mem (bi+r.val) =
        h2Q3MBIdx (o.G.fam τ) cl (fun f => o.G.bw τ ((mrcRankE o.D).symm r) f)) ∧
      ∀ f : Fin o.F,
        MruTabs ((o.G.fam τ).U f) ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f)
          ((o.G.fam τ).clsρ cl f) (o.smp τ cl f) σ'.mem r'
          (mruKt (o.G.fam τ) (selPolicy C (o.sel τ)) cl kt f.val)
          (mruUm (o.G.fam τ) (selPolicy C (o.sel τ)) cl (kt+K) f.val) ∧
        σ'.mem (sm+o.F+f.val) = (mruDout (o.G.fam τ) (selPolicy C (o.sel τ)) cl (o.smp τ) f.val : ℕ) ∧
        σ'.mem (sm+3*o.F+3*f.val) = (mruUm (o.G.fam τ) (selPolicy C (o.sel τ)) cl (kt+K) f.val : ℕ) ∧
        σ'.mem (sm+3*o.F+3*f.val+2) = (mruDout (o.G.fam τ) (selPolicy C (o.sel τ)) cl (o.smp τ) f.val : ℕ) ∧
        σ'.mem (sm+6*o.F+2*f.val) = (mruKt (o.G.fam τ) (selPolicy C (o.sel τ)) cl kt f.val : ℕ) ∧
        ((sm+o.F+f.val : ℕ) : ℤ) ∈ r' ∧ ((sm+3*o.F+3*f.val : ℕ) : ℤ) ∈ r' ∧
        ((sm+3*o.F+3*f.val+2 : ℕ) : ℤ) ∈ r' ∧ ((sm+6*o.F+2*f.val : ℕ) : ℤ) ∈ r' := by
  have hspw := hS.space_le
  have hsmkt : sm = bi+o.D.count := hsm
  refine IEnds.seqC (T1+T2) (mrc_ab A hB hBi hS hd o τ (T1 := T1) (T2 := T2) (T := T1+T2) hE hU htop hfr
    hbw hbi hsm hkt hsc (by omega) hws hsame hr mK mM LK LM g0 g3 g11 g16 g22 g26 g27 g28 g30 h5 hτ hprod
    hT1 hT2 le_rfl) ?_ (by omega)
  rintro σ3 r3 ⟨hl3, hk32, hk33, hs3, hr3, hin3, hbw3, hin3', hbv3⟩
  have hs3' : ∀ y, (y < bw ∨ sm ≤ y) → (y < sc ∨ sc+(∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L) ≤ y) →
      σ3.mem y = σ.mem y := fun y h1 h2 => hs3 y ⟨h1, h2⟩
  have hSame3 : ∀ z < top, σ3.mem z = mem z := fun z hz => by
    rw [hs3' z (Or.inl (by omega)) (Or.inl (by omega))]
    exact hsame z (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
  have hlive3 : live ⊆ r3 := hr.trans hr3
  have hsmkt' : sm+8*o.F ≤ kt := by omega
  have cfg := mrc_cfg (smp := o.smp τ) (sbt := sbt) (sm := sm) (kt := kt) (K := K)
    (Mq := Mq) (SC := ∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L) hU hSame3 hlive3 hSmp hsbt hword
    (fun f => ⟨by rw [hs3' _ (Or.inr (by have := f.isLt; omega)) (Or.inl (by have := f.isLt; omega))]; exact (hcat f).1,
      hr3 (hcat f).2⟩)
    (fun f => ⟨by rw [hs3' _ (Or.inr (by have := f.isLt; omega)) (Or.inl (by have := f.isLt; omega))]; exact (hpw f).1,
      hr3 (hpw f).2⟩)
    (fun f => ⟨by rw [hs3' _ (Or.inr (by have := f.isLt; omega)) (Or.inl (by have := f.isLt; omega))]; exact (hdin f).1,
      hr3 (hdin f).2⟩)
    (by omega) hus hsmkt' hK hMq rfl (by omega)
  refine (mrc_ut A hKT hUM hS hd hZ o τ (σ := σ3) (r := r3) (μ := σ3.mem) (T := T-(T1+T2)) (T4 := T4)
    cfg rfl (by rw [hl3 3 (by omega) (by omega) (by omega)]; exact g3)
    (by rw [hl3 16 (by omega) (by omega) (by omega)]; exact g16)
    (by rw [hl3 24 (by omega) (by omega) (by omega)]; exact g24)
    (by rw [hl3 25 (by omega) (by omega) (by omega)]; exact g25)
    (by rw [hl3 26 (by omega) (by omega) (by omega)]; exact g26)
    (by rw [hl3 29 (by omega) (by omega) (by omega)]; exact g29)
    (by rw [hl3 30 (by omega) (by omega) (by omega)]; exact g30)
    (by rw [hl3 31 (by omega) (by omega) (by omega)]; exact g31) hk32 (by rw [hk33, hsc])
    (by rw [hs3' _ (Or.inl (by omega)) (Or.inl (by omega))]; exact hmS) (hr3 hLS) hrr (by omega) (by rw [hsc] at hsp2; exact hsp2) hT4
    (by omega)).mono (le_refl _) ?_
  rintro σ' r' ⟨hl, h34, h35, h36, h37, hm, hz, hr', htb⟩
  have hmf : ∀ y, (y < kt) → (∀ f : Fin o.F, y ≠ sm+o.F+f.val ∧ y ≠ sm+3*o.F+3*f.val ∧
      y ≠ sm+3*o.F+3*f.val+2 ∧ y ≠ sm+6*o.F+2*f.val) → σ'.mem y = σ3.mem y := fun y hy hf => hm y (Or.inl hy) hf
  have hlow : ∀ y, y < sm → σ'.mem y = σ3.mem y := fun y hy => hmf y (by omega)
    (fun f => ⟨by omega, by omega, by omega, by omega⟩)
  refine ⟨fun i a32 a33 a34 a35 a36 a37 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50 => ?_,
    ?_, ?_, h34, h35, h36, h37, fun y hy1 hy2 hf => ?_, hz, hr3.trans hr', ?_, fun β f => ?_, ?_,
    fun r => ?_, htb⟩
  · rw [hl i a34 a35 a36 a37 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50]
    exact hl3 i a32 a33 a39
  · rw [hl 32 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hk32
  · rw [hl 33 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hk33
  · rw [hm y hy2 hf]
    refine hs3' y hy1 ?_
    rcases hy2 with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · exact h2q3s7c_in_mono hin3 hr' le_rfl
  · have hlt : (o.D.rank β).val*o.F+f.val < o.D.count*o.F := by
      have := (o.D.rank β).isLt; have := f.isLt; nl_lite
    rw [hlow _ (by omega)]
    exact hbw3 β f
  · exact h2q3s7c_in_mono hin3' hr' le_rfl
  · rw [hlow _ (by have := r.isLt; omega)]
    exact hbv3 r


end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunPreF` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: arithmetic of the layout (`mrc_ws_le`, `mrc_unitword_mono`)

`mrc_ws_le`: the layout of `setup` (`rr = w`, `bw = w+4`, ..., `sc = kt+K+Mq`, `+SC`, the two buffers
`2·max IN OUT`) fits `w + h2Q3MWs`.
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

theorem mrc_unitword_mono {n m : ℕ} (L : ℕ) (h : n ≤ m) : h2Q3SUnitWord n L ≤ h2Q3SUnitWord m L := by
  unfold h2Q3SUnitWord
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by norm_num) (by omega))

section

variable {F : ℕ} {fam : Mix.UnitFam F} {pol : fam.Policy} {smp : fam.Smp pol} {cl : fam.Cls}

/-- The layout of `setup` fits the workspace bound `h2Q3MWs`. -/
theorem mrc_ws_le {count sites w : ℕ} (hsum : ∑ f, (fam.U f).n = sites) :
    w+4+count*F+sites+count+8*F+(∑ f : Fin F, mrpCat fam pol cl f*5^(fam.U f).n)+
      (∑ f : Fin F, h2Q3MDin fam cl f*mrpCat fam pol cl f)+(∑ f : Fin F, h2Q3MScr (fam.U f).n fam.L)+
      2*max (∏ f, h2Q3MDin fam cl f) (∏ f, h2Q3MDout fam pol smp cl f) ≤
    w+h2Q3MWs fam pol smp cl count := by
  unfold h2Q3MWs
  have h8 : ∑ f : Fin F, (mrpCat fam pol cl f*5^(fam.U f).n+h2Q3MDin fam cl f*mrpCat fam pol cl f+
      h2Q3MScr (fam.U f).n fam.L+8) ≤ ∑ f : Fin F, (h2Q3SCtxW fam.L+((fam.U f).n+(fam.U f).L+8)+8+
        ((fam.U f).catalog (fam.uact pol cl f).j).length*(5^(fam.U f).n+h2Q3MDin fam cl f)+
        h2Q3MScr (fam.U f).n fam.L) := by
    refine Finset.sum_le_sum fun f _ => ?_
    have e : mrpCat fam pol cl f = ((fam.U f).catalog (fam.uact pol cl f).j).length := rfl
    rw [e]
    have : ((fam.U f).catalog (fam.uact pol cl f).j).length*(5^(fam.U f).n+h2Q3MDin fam cl f) =
      ((fam.U f).catalog (fam.uact pol cl f).j).length*5^(fam.U f).n+
      h2Q3MDin fam cl f*((fam.U f).catalog (fam.uact pol cl f).j).length := by ring
    omega
  have hl : ∑ f : Fin F, (mrpCat fam pol cl f*5^(fam.U f).n+h2Q3MDin fam cl f*mrpCat fam pol cl f+
      h2Q3MScr (fam.U f).n fam.L+8) = (∑ f : Fin F, mrpCat fam pol cl f*5^(fam.U f).n)+
      (∑ f : Fin F, h2Q3MDin fam cl f*mrpCat fam pol cl f)+(∑ f : Fin F, h2Q3MScr (fam.U f).n fam.L)+8*F := by
    simp only [Finset.sum_add_distrib]; simp [mul_comm]
  have e : count*(F+1) = count*F+count := by ring
  omega

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunPreG` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: the input bundle and the state after `dims` (`MrcS1`)

`MrcIn`: the hypotheses of `h2Q3MR_pre` (after `intro`) as one structure.
`MrcRegs`: registers of MAIN after HDR, CLS, LAY. `MrcS1`: registers and memory after DIMS.
`mrc_dims_stage`: `h2q3mrDims` from `MrcRegs` (cost `60·ΣScr+100`).
Layout from `w`: `rr = w`, `bw = w+4`, `bi = bw+count·F+sites`, `sm = bi+count`, `kt = sm+8F`.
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

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- The layout addresses. -/
def mrcBi (o : H2Q3MObj C x hp) (w : ℕ) : ℕ := w+4+o.D.count*o.F+h2QSites x hp
def mrcSm (o : H2Q3MObj C x hp) (w : ℕ) : ℕ := mrcBi o w+o.D.count
def mrcKt (o : H2Q3MObj C x hp) (w : ℕ) : ℕ := mrcSm o w+8*o.F

/-- The sample-table address of the class. -/
def mrcSbt (o : H2Q3MObj C x hp) (τ : Fin o.T) (cl : (o.G.fam τ).Cls) : ℕ :=
  o.smpT+(τ.val*o.NC+h2Q3ClsCode (o.G.fam τ) cl)*o.F

/-- Registers after HDR, CLS, LAY. -/
structure MrcRegs (o : H2Q3MObj C x hp) (τ : Fin o.T) (cl : (o.G.fam τ).Cls)
    (s₀ s₁ us grp' a w : ℕ) (σ : State) : Prop where
  fr : ∀ i < 7, σ.loc i = (h2q3mrFrame o s₀ s₁ us grp' a w).getD i 0
  g11 : σ.loc 11 = o.D.count
  g12 : σ.loc 12 = o.D.cols
  g13 : σ.loc 13 = o.D.tags
  g14 : σ.loc 14 = o.D.bank
  g16 : σ.loc 16 = o.F
  g17 : σ.loc 17 = o.grp
  g22 : σ.loc 22 = τ.val
  g24 : σ.loc 24 = (o.G.fam τ).L
  g25 : σ.loc 25 = mrcSbt o τ cl
  g26 : σ.loc 26 = w
  g27 : σ.loc 27 = (w+4 : ℕ)
  g28 : σ.loc 28 = mrcBi o w
  g29 : σ.loc 29 = mrcSm o w
  g30 : σ.loc 30 = mrcKt o w

/-- The input bundle: the hypotheses of `h2Q3MR_pre`. -/
structure MrcIn (Q : H2MDictReq) (Nb : ℕ) (Mn : H2MMenu) (ε : ℝ) (ps : PlanStage) (lim : Limits) (d : ℕ)
    (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ) (τ : Fin o.T) (cl : (o.G.fam τ).Cls)
    (s₀ s₁ us top grp' a w : ℕ) : Prop where
  hE : H2Q3MEnv C Q Nb Mn ε ps lim o mem live
  hS : Std lim
  hd : d+4 ≤ lim.depth
  hC : H2Q3MRCls o τ cl mem s₀ s₁
  hU : H2Q3MUnits (o.G.fam τ) (selPolicy C (o.sel τ)) cl mem live us top
  hgf : o.fr₀ ≤ grp'
  hgt : grp'+4*o.ng ≤ top
  hta : top ≤ a
  haw : a+h2q3mrTot o s₀ s₁ ≤ w
  hws : w+h2Q3MWs (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl o.D.count ≤ lim.space
  h5w : (((5^(h2QSites x hp+1) : ℕ) : ℤ) ≤ lim.word)
  hBW : H2Q3MBankWord o.D mem lim
  hUW : ((h2Q3SUnitWord (h2QSites x hp) o.L : ℕ) : ℤ) ≤ lim.word
  hfix : H2Q3MROwnFix o mem

/-- State after DIMS. -/
structure MrcS1 (o : H2Q3MObj C x hp) (τ : Fin o.T) (cl : (o.G.fam τ).Cls) (mem : ℕ → ℤ)
    (live : Set ℤ) (s₀ s₁ us grp' a w : ℕ) (σ : State) (r : Set ℤ) : Prop where
  regs : MrcRegs o τ cl s₀ s₁ us grp' a w σ
  g31 : σ.loc 31 = ((∏ f, h2Q3MDin (o.G.fam τ) cl f : ℕ) : ℤ)
  mK : σ.mem w = ((∑ f, mrpCat (o.G.fam τ) (selPolicy C (o.sel τ)) cl f*5^((o.G.fam τ).U f).n : ℕ) : ℤ)
  mM : σ.mem (w+1) = ((∑ f, h2Q3MDin (o.G.fam τ) cl f*mrpCat (o.G.fam τ) (selPolicy C (o.sel τ)) cl f : ℕ) : ℤ)
  mS : σ.mem (w+2) = ((∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L : ℕ) : ℤ)
  same : ∀ y, (y < w ∨ w+3 ≤ y) → (y < mrcSm o w ∨ mrcSm o w+8*o.F ≤ y) →
    (y < mrcKt o w ∨ mrcKt o w+(∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L) ≤ y) → σ.mem y = mem y
  hdin : ∀ f : Fin o.F, σ.mem (mrcSm o w+f.val) = (h2Q3MDin (o.G.fam τ) cl f : ℕ) ∧
    σ.mem (mrcSm o w+2*o.F+f.val) = (h2Q3MDin (o.G.fam τ) cl f : ℕ) ∧
    σ.mem (mrcSm o w+3*o.F+3*f.val+1) = (mrpCat (o.G.fam τ) (selPolicy C (o.sel τ)) cl f : ℕ) ∧
    σ.mem (mrcSm o w+6*o.F+2*f.val+1) = ((5^((o.G.fam τ).U f).n : ℕ) : ℤ)
  live : live ⊆ r
  LK : ((w : ℕ) : ℤ) ∈ r
  LM : ((w+1 : ℕ) : ℤ) ∈ r
  LS : ((w+2 : ℕ) : ℤ) ∈ r
  hlive : ∀ f : Fin o.F, ((mrcSm o w+f.val : ℕ) : ℤ) ∈ r ∧ ((mrcSm o w+2*o.F+f.val : ℕ) : ℤ) ∈ r ∧
    ((mrcSm o w+3*o.F+3*f.val+1 : ℕ) : ℤ) ∈ r ∧ ((mrcSm o w+6*o.F+2*f.val+1 : ℕ) : ℤ) ∈ r

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunPreH` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: the `dims` stage (`mrc_dims_stage`)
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

variable {lim : Limits} {P : Program} {d : ℕ} {C : MixCert} {Q : H2MDictReq} {Nb : ℕ}
  {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

theorem MrcIn.hfr {o : H2Q3MObj C x hp} {mem : ℕ → ℤ} {live : Set ℤ} {τ : Fin o.T}
    {cl : (o.G.fam τ).Cls} {s₀ s₁ us top grp' a w : ℕ}
    (I : MrcIn Q Nb Mn ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w) :
    o.fr₀ ≤ lim.space := by
  have h1 := I.hws
  have h2 : 0 ≤ h2Q3MWs (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl o.D.count := Nat.zero_le _
  have := I.hgf; have := I.hgt; have := I.hta; have := I.haw
  omega

theorem MrcIn.hF {o : H2Q3MObj C x hp} {mem : ℕ → ℤ} {live : Set ℤ} {τ : Fin o.T}
    {cl : (o.G.fam τ).Cls} {s₀ s₁ us top grp' a w : ℕ}
    (I : MrcIn Q Nb Mn ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w) : 1 ≤ o.F := by
  obtain ⟨hn, source, plan, bb, hb, hrec⟩ := I.hE
  obtain ⟨hseg0, hd11, hf11, hbase, -⟩ := hrec
  obtain ⟨hfrd, hDict, -⟩ := hbase
  obtain ⟨hF0, -⟩ := hDict
  exact hF0

/-- The layout of `dims`: the memory it needs. -/
theorem mrc_dims_wsum {o : H2Q3MObj C x hp} {mem : ℕ → ℤ} {live : Set ℤ} {τ : Fin o.T}
    {cl : (o.G.fam τ).Cls} {s₀ s₁ us top grp' a w : ℕ}
    (I : MrcIn Q Nb Mn ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w) :
    mrcKt o w+∑ f, (mrpCat (o.G.fam τ) (selPolicy C (o.sel τ)) cl f*(5^((o.G.fam τ).U f).n+
      h2Q3MDin (o.G.fam τ) cl f)+h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L) ≤ lim.space := by
  have hsum := mrp_sum_n C Q Nb Mn ε ps o mem live I.hE τ
  have h := mrc_ws_le (fam := o.G.fam τ) (pol := selPolicy C (o.sel τ)) (smp := o.smp τ) (cl := cl)
    (count := o.D.count) (w := w) hsum
  have h2 : ∑ f, (mrpCat (o.G.fam τ) (selPolicy C (o.sel τ)) cl f*(5^((o.G.fam τ).U f).n+
      h2Q3MDin (o.G.fam τ) cl f)+h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L) =
      (∑ f, mrpCat (o.G.fam τ) (selPolicy C (o.sel τ)) cl f*5^((o.G.fam τ).U f).n)+
      (∑ f, h2Q3MDin (o.G.fam τ) cl f*mrpCat (o.G.fam τ) (selPolicy C (o.sel τ)) cl f)+
      (∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L) := by
    simp only [Finset.sum_add_distrib, mul_add]
    rw [add_assoc, add_comm (∑ f, mrpCat _ _ cl f * h2Q3MDin _ cl f)]
    simp only [mul_comm]
    ring
  have := I.hws
  unfold mrcKt mrcSm mrcBi
  omega

set_option maxHeartbeats 4000000 in
theorem mrc_dims_stage (A : H2Q3MAddr) {o : H2Q3MObj C x hp} {mem : ℕ → ℤ} {live : Set ℤ}
    {τ : Fin o.T} {cl : (o.G.fam τ).Cls} {s₀ s₁ us top grp' a w : ℕ}
    (I : MrcIn Q Nb Mn ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w)
    (hRho : P[A.run+2]? = some h2q3m3Rho) (hNt : P[A.run+3]? = some (h2q3m3Ntab (A.run+4)))
    (hZ : P[A.run+4]? = some h2q3m3Zero) {σ : State}
    (hσm : σ.mem = mem) (R : MrcRegs o τ cl s₀ s₁ us grp' a w σ) :
    IEnds lim P d (h2q3mrDims A) σ live (60*(∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L)+100)
      fun σ' r' => MrcS1 o τ cl mem live s₀ s₁ us grp' a w σ' r' := by
  have hsum := mrp_sum_n C Q Nb Mn ε ps o mem live I.hE τ
  have hS5 : ((5^((∑ f, ((o.G.fam τ).U f).n)+1) : ℕ) : ℤ) ≤ lim.word := by rw [hsum]; exact I.h5w
  have hg3 : σ.loc 3 = us := by rw [R.fr 3 (by norm_num)]; rfl
  refine (mrp_dims A I.hS (by have := I.hd; omega) hRho hNt hZ (rr := w) (sm := mrcSm o w)
    (kt := mrcKt o w) (σ := σ) I.hU I.hF (by have := I.hta; have := I.hgt; have := I.haw; omega)
    (by unfold mrcSm mrcBi; omega) (by unfold mrcKt; omega) (mrc_dims_wsum I) hS5 hσm hg3 R.g16
    R.g24 R.g26 R.g29 R.g30).mono le_rfl ?_
  rintro σ' r' ⟨hl, h31, mK, mM, mS, hm, hdd, lv, c0, c1, c2, c3⟩
  have hk : ∀ i, i < 31 → σ'.loc i = σ.loc i := fun i hi => hl i (Or.inl hi)
  refine ⟨⟨fun i hi => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, h31, mK, mM, mS, hm,
    fun f => ?_, lv, c0, c1, c2, fun f => ?_⟩
  · rw [hk i (by omega)]; exact R.fr i hi
  · rw [hk 11 (by omega)]; exact R.g11
  · rw [hk 12 (by omega)]; exact R.g12
  · rw [hk 13 (by omega)]; exact R.g13
  · rw [hk 14 (by omega)]; exact R.g14
  · rw [hk 16 (by omega)]; exact R.g16
  · rw [hk 17 (by omega)]; exact R.g17
  · rw [hk 22 (by omega)]; exact R.g22
  · rw [hk 24 (by omega)]; exact R.g24
  · rw [hk 25 (by omega)]; exact R.g25
  · rw [hk 26 (by omega)]; exact R.g26
  · rw [hk 27 (by omega)]; exact R.g27
  · rw [hk 28 (by omega)]; exact R.g28
  · rw [hk 29 (by omega)]; exact R.g29
  · rw [hk 30 (by omega)]; exact R.g30
  · obtain ⟨e1, e2, e3, e4⟩ := hdd f
    exact ⟨e1, e2, e3, e4⟩
  · obtain ⟨e1, e2, e3, e4⟩ := c3 f
    exact ⟨e1, e2, e3, e4⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunPreI` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: the `setup` stage (`mrc_setup_stage`) and the state `MrcS2`

`MrcS2`: registers and memory after SETUP (`kt₀ = mrcKt`, `um₀ = kt₀+K`, `sc = um₀+Mq`, `a₁ = sc+ΣScr`,
`a₂ = a₁+V`). Memory is `mem` below `w` and from `w+Ws` on.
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

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- The sums of the layout. -/
def mrcK (o : H2Q3MObj C x hp) (τ : Fin o.T) (cl : (o.G.fam τ).Cls) : ℕ :=
  ∑ f, mrpCat (o.G.fam τ) (selPolicy C (o.sel τ)) cl f*5^((o.G.fam τ).U f).n
def mrcMq (o : H2Q3MObj C x hp) (τ : Fin o.T) (cl : (o.G.fam τ).Cls) : ℕ :=
  ∑ f, h2Q3MDin (o.G.fam τ) cl f*mrpCat (o.G.fam τ) (selPolicy C (o.sel τ)) cl f
def mrcSC (o : H2Q3MObj C x hp) (τ : Fin o.T) : ℕ := ∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L
def mrcIN (o : H2Q3MObj C x hp) (τ : Fin o.T) (cl : (o.G.fam τ).Cls) : ℕ := ∏ f, h2Q3MDin (o.G.fam τ) cl f
def mrcOUT (o : H2Q3MObj C x hp) (τ : Fin o.T) (cl : (o.G.fam τ).Cls) : ℕ :=
  ∏ f, h2Q3MDout (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl f
def mrcV (o : H2Q3MObj C x hp) (τ : Fin o.T) (cl : (o.G.fam τ).Cls) : ℕ := max (mrcIN o τ cl) (mrcOUT o τ cl)
/-- `a₁ = sc+ΣScr`. -/
def mrcA1 (o : H2Q3MObj C x hp) (τ : Fin o.T) (cl : (o.G.fam τ).Cls) (w : ℕ) : ℕ :=
  mrcKt o w+mrcK o τ cl+mrcMq o τ cl+mrcSC o τ

/-- State after SETUP. -/
structure MrcS2 (o : H2Q3MObj C x hp) (τ : Fin o.T) (cl : (o.G.fam τ).Cls) (mem : ℕ → ℤ)
    (live : Set ℤ) (s₀ s₁ us grp' a w : ℕ) (σ : State) (r : Set ℤ) : Prop where
  regs : MrcRegs o τ cl s₀ s₁ us grp' a w σ
  g31 : σ.loc 31 = mrcIN o τ cl
  g34 : σ.loc 34 = mrcOUT o τ cl
  g35 : σ.loc 35 = mrcV o τ cl
  g36 : σ.loc 36 = mrcA1 o τ cl w
  g37 : σ.loc 37 = mrcA1 o τ cl w+mrcV o τ cl
  low : ∀ y, y < w → σ.mem y = mem y
  high : ∀ y, w+h2Q3MWs (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl o.D.count ≤ y → σ.mem y = mem y
  live : live ⊆ r
  buf : ∀ z, mrcA1 o τ cl w ≤ z → z < mrcA1 o τ cl w+2*mrcV o τ cl → σ.mem z = 0 ∧ (z : ℤ) ∈ r
  bw_in : H2Q3SIn r 0 (w+4+o.D.count*o.F) (w+4) (o.D.count*o.F)
  bw_val : ∀ (β : o.D.Base) (f : Fin o.F),
    σ.mem (w+4+(o.D.rank β).val*o.F+f.val) = (h2Q3WordCode (o.G.bw τ β f) : ℤ)
  bi_in : H2Q3SIn r 0 (mrcBi o w+o.D.count) (mrcBi o w) o.D.count
  bi_val : ∀ r' : Fin o.D.count, σ.mem (mrcBi o w+r'.val) =
    h2Q3MBIdx (o.G.fam τ) cl (fun f => o.G.bw τ ((mrcRankE o.D).symm r') f)
  tabs : ∀ f : Fin o.F,
    MruTabs ((o.G.fam τ).U f) ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f)
      ((o.G.fam τ).clsρ cl f) (o.smp τ cl f) σ.mem r
      (mruKt (o.G.fam τ) (selPolicy C (o.sel τ)) cl (mrcKt o w) f.val)
      (mruUm (o.G.fam τ) (selPolicy C (o.sel τ)) cl (mrcKt o w+mrcK o τ cl) f.val)
  cells : ∀ f : Fin o.F,
    σ.mem (mrcSm o w+f.val) = (h2Q3MDin (o.G.fam τ) cl f : ℕ) ∧
    σ.mem (mrcSm o w+o.F+f.val) = (mruDout (o.G.fam τ) (selPolicy C (o.sel τ)) cl (o.smp τ) f.val : ℕ) ∧
    σ.mem (mrcSm o w+2*o.F+f.val) = (h2Q3MDin (o.G.fam τ) cl f : ℕ) ∧
    σ.mem (mrcSm o w+3*o.F+3*f.val) = (mruUm (o.G.fam τ) (selPolicy C (o.sel τ)) cl (mrcKt o w+mrcK o τ cl) f.val : ℕ) ∧
    σ.mem (mrcSm o w+3*o.F+3*f.val+1) = (mrpCat (o.G.fam τ) (selPolicy C (o.sel τ)) cl f : ℕ) ∧
    σ.mem (mrcSm o w+3*o.F+3*f.val+2) = (mruDout (o.G.fam τ) (selPolicy C (o.sel τ)) cl (o.smp τ) f.val : ℕ) ∧
    σ.mem (mrcSm o w+6*o.F+2*f.val) = (mruKt (o.G.fam τ) (selPolicy C (o.sel τ)) cl (mrcKt o w) f.val : ℕ) ∧
    σ.mem (mrcSm o w+6*o.F+2*f.val+1) = ((5^((o.G.fam τ).U f).n : ℕ) : ℤ)
  clive : ∀ f : Fin o.F,
    ((mrcSm o w+f.val : ℕ) : ℤ) ∈ r ∧ ((mrcSm o w+o.F+f.val : ℕ) : ℤ) ∈ r ∧
    ((mrcSm o w+2*o.F+f.val : ℕ) : ℤ) ∈ r ∧ ((mrcSm o w+3*o.F+3*f.val : ℕ) : ℤ) ∈ r ∧
    ((mrcSm o w+3*o.F+3*f.val+1 : ℕ) : ℤ) ∈ r ∧ ((mrcSm o w+3*o.F+3*f.val+2 : ℕ) : ℤ) ∈ r ∧
    ((mrcSm o w+6*o.F+2*f.val : ℕ) : ℤ) ∈ r ∧ ((mrcSm o w+6*o.F+2*f.val+1 : ℕ) : ℤ) ∈ r

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunPreJ` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: facts from the environment used by `setup` (`mrc_env_*`)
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

variable {lim : Limits} {C : MixCert} {Q : H2MDictReq} {Nb : ℕ}
  {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

theorem mrc_famL (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (hE : H2Q3MEnv C Q Nb Mn ε ps lim o mem live) (τ : Fin o.T) : (o.G.fam τ).L = o.L := by
  obtain ⟨hn, source, plan, bb, hb, hrec⟩ := hE
  obtain ⟨hseg0, hd11, hf11, hbase, -⟩ := hrec
  obtain ⟨hfrd, hDict, hLn, -⟩ := hbase
  exact (hLn τ).1

theorem mrc_r0_fr (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (hE : H2Q3MEnv C Q Nb Mn ε ps lim o mem live) : o.r₀+11 ≤ o.fr₀ := by
  obtain ⟨hn, source, plan, bb, hb, hrec⟩ := hE
  obtain ⟨hseg0, hd11, hf11, -⟩ := hrec
  exact hf11

/-- `τ` is below `r₀` (the sample table has `T·NC·F ≥ T` cells below `r₀`). -/
theorem mrc_tau_lt (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (hE : H2Q3MEnv C Q Nb Mn ε ps lim o mem live) (τ : Fin o.T) : τ.val < o.r₀ := by
  obtain ⟨hn, source, plan, bb, hb, hrec⟩ := hE
  obtain ⟨hseg0, hd11, hf11, hbase, hpolAt, -, hsmpAt, -, hR, hNC⟩ := hrec
  obtain ⟨hfrd, hDict, hLn, -⟩ := hbase
  obtain ⟨hF0, -⟩ := hDict
  obtain ⟨hsmf, -, -⟩ := hsmpAt
  have hNC1 : 1 ≤ o.NC := by rw [hNC]; exact Nat.one_le_pow _ _ (by omega)
  have h1 : o.T*1*1 ≤ o.T*o.NC*o.F := Nat.mul_le_mul (Nat.mul_le_mul le_rfl hNC1) hF0
  have := τ.isLt
  omega

theorem mrc_prod_din {F : ℕ} (fam : Mix.UnitFam F) (cl : fam.Cls) {sites : ℕ}
    (hsum : ∑ f, (fam.U f).n = sites) : ∏ f, h2Q3MDin fam cl f ≤ 5^sites := by
  rw [← hsum, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod' fun f _ => mrp_din_le cl f

theorem mrc_unit_word {F : ℕ} (fam : Mix.UnitFam F) {sites L : ℕ} (hL : fam.L = L)
    (hsum : ∑ f, (fam.U f).n = sites) (f : Fin F) :
    h2Q3SUnitWord (fam.U f).n (fam.U f).L ≤ h2Q3SUnitWord sites L := by
  have h1 : (fam.U f).n ≤ sites := by
    rw [← hsum]; exact Finset.single_le_sum (f := fun f => (fam.U f).n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ f)
  have h2 : (fam.U f).L = L := by rw [← hL]; exact (fam.hL f)
  rw [h2]
  exact mrc_unitword_mono L h1

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunPreK` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: the `setup` stage (`mrc_setup_stage`)

From `MrcS1` (after DIMS) to `MrcS2` (after SETUP). Clock `mrcSetupT`.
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

variable {lim : Limits} {P : Program} {d : ℕ} {C : MixCert} {Q : H2MDictReq} {Nb : ℕ}
  {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- The clock of `setup`. -/
def mrcSetupT (o : H2Q3MObj C x hp) (τ : Fin o.T) (cl : (o.G.fam τ).Cls) (c2 c3 c4 c5 : ℕ) : ℕ :=
  (c2*((o.D.count+1)*(h2QSites x hp+1)^2)+50)+
  (c3*((o.D.count+1)*(∑ f, (((o.G.fam τ).U f).n+2)+1)+∑ f, (((o.G.fam τ).U f).n+2)^2+
      o.F*((o.G.fam τ).L+1))+100)+
  mruUnitsT (o.G.fam τ) (selPolicy C (o.sel τ)) cl (o.smp τ) c4 c5+
  (13*(2*max (mrcIN o τ cl) (mrcOUT o τ cl))+6+100)

set_option maxHeartbeats 8000000 in
theorem mrc_setup_stage (A : H2Q3MAddr) {c2 c3 c4 c5 : ℕ} (hB : H2Q3MBasesSpec C Q Nb Mn ε ps c2 A P)
    (hBi : H2Q3MBidxSpec c3 A P) (hKT : H2Q3MKeyTabSpec c4 A P)
    (hUM : H2Q3MUmapSpec c5 A P) (hZ : P[A.run+4]? = some h2q3m3Zero)
    {o : H2Q3MObj C x hp} {mem : ℕ → ℤ} {live : Set ℤ}
    {τ : Fin o.T} {cl : (o.G.fam τ).Cls} {s₀ s₁ us top grp' a w : ℕ}
    (I : MrcIn Q Nb Mn ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w) {σ : State} {r : Set ℤ}
    (S : MrcS1 o τ cl mem live s₀ s₁ us grp' a w σ r) :
    IEnds lim P d (h2q3mrSetup A) σ r (mrcSetupT o τ cl c2 c3 c4 c5)
      fun σ' r' => MrcS2 o τ cl mem live s₀ s₁ us grp' a w σ' r' := by
  have hS := I.hS
  have hsum := mrp_sum_n C Q Nb Mn ε ps o mem live I.hE τ
  have hws2 := mrc_ws_le (fam := o.G.fam τ) (pol := selPolicy C (o.sel τ)) (smp := o.smp τ) (cl := cl)
    (count := o.D.count) (w := w) hsum
  have hwsI := I.hws
  have htop : top ≤ w := by have := I.hta; have := I.haw; omega
  have hr0 := mrc_r0_fr o mem live I.hE
  have hsmp := mrc_smp C Q Nb Mn ε ps o mem live I.hE τ cl I.hC.1 (top := top) (by have := I.hgf; have := I.hgt; omega)
  have hus : us ≤ top := by
    have h := (I.hU ⟨0, I.hF⟩).1
    obtain ⟨catJ, catL, hcseg, hcin, -⟩ := h
    have := hcin.2.1
    omega
  have hspw := hS.space_le
  have hτ : (τ.val : ℤ) ≤ lim.word := by
    have := mrc_tau_lt o mem live I.hE τ
    have : τ.val ≤ lim.space := by have := I.hfr; omega
    exact le_trans (by exact_mod_cast this) hspw
  have hprod : (((∏ f, h2Q3MDin (o.G.fam τ) cl f : ℕ)) : ℤ) ≤ lim.word := by
    refine le_trans ?_ I.h5w
    have h1 := mrc_prod_din (o.G.fam τ) cl hsum
    have h2 : 5^(h2QSites x hp) ≤ 5^(h2QSites x hp+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast le_trans h1 h2
  have hword : ∀ f, ((h2Q3SUnitWord ((o.G.fam τ).U f).n ((o.G.fam τ).U f).L : ℕ) : ℤ) ≤ lim.word :=
    fun f => le_trans (by exact_mod_cast mrc_unit_word (o.G.fam τ) (mrc_famL o mem live I.hE τ) hsum f) I.hUW
  have hg0 : σ.loc 0 = o.r₀ := by rw [S.regs.fr 0 (by norm_num)]; rfl
  have hg3 : σ.loc 3 = us := by rw [S.regs.fr 3 (by norm_num)]; rfl
  have hsmkt : mrcSm o w+8*o.F = mrcKt o w := rfl
  have key := mrc_setup (d := d) A hB hBi hKT hUM hZ hS (by have := I.hd; omega) o τ (cl := cl) (mem := mem)
    (live := live) (r := r) (us := us) (top := top) (sbt := mrcSbt o τ cl) (rr := w) (bw := w+4)
    (bi := mrcBi o w) (sm := mrcSm o w) (kt := mrcKt o w) (K := mrcK o τ cl) (Mq := mrcMq o τ cl)
    (sc := mrcKt o w+mrcK o τ cl+mrcMq o τ cl) (T1 := c2*((o.D.count+1)*(h2QSites x hp+1)^2)+50)
    (T2 := c3*((o.D.count+1)*(∑ f, (((o.G.fam τ).U f).n+2)+1)+∑ f, (((o.G.fam τ).U f).n+2)^2+
      o.F*((o.G.fam τ).L+1))+100)
    (T4 := 13*(2*max (mrcIN o τ cl) (mrcOUT o τ cl))+6+100)
    (T := mrcSetupT o τ cl c2 c3 c4 c5) (σ := σ) I.hE I.hU htop (by have := I.hgf; have := I.hgt; omega)
    rfl rfl rfl rfl rfl hus
    (by unfold mrcKt mrcSm mrcBi mrcK mrcMq; omega) S.same S.live S.mK S.mM S.LK S.LM
    hg0 hg3 S.regs.g11 S.regs.g16 S.regs.g22 S.regs.g26 S.regs.g27 S.regs.g28 S.regs.g30
    I.h5w hτ hprod S.regs.g24 S.regs.g25 S.regs.g29 S.g31
    (by have := hsmp.1; unfold mrcSbt; omega) hsmp.2 hword
    (fun f => ⟨(S.hdin f).2.2.1, S.hlive f |>.2.2.1⟩) (fun f => ⟨(S.hdin f).2.2.2, S.hlive f |>.2.2.2⟩)
    (fun f => ⟨(S.hdin f).1, S.hlive f |>.1⟩) rfl rfl S.mS S.LS
    (by have := I.hws; omega) (by unfold mrcKt mrcSm mrcBi mrcK mrcMq; omega)
    le_rfl le_rfl le_rfl le_rfl
  refine IEnds.setup_of_cat A (key.mono le_rfl ?_)
  rintro σ' r' ⟨hl, h32, h33, h34, h35, h36, h37, hm, hz, hr', hin1, hbw, hin2, hbi, htab⟩
  have hlk : ∀ i, i < 32 → σ'.loc i = σ.loc i := fun i hi =>
    hl i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
  have hlo : ∀ y, y < w → σ'.mem y = mem y := fun y hy => by
    rw [hm y (Or.inl (by omega)) (Or.inl (by unfold mrcKt mrcSm mrcBi; omega))
      (fun f => ⟨by unfold mrcSm mrcBi; omega, by unfold mrcSm mrcBi; omega, by unfold mrcSm mrcBi; omega,
        by unfold mrcSm mrcBi; omega⟩)]
    exact S.same y (Or.inl hy) (Or.inl (by unfold mrcSm mrcBi; omega)) (Or.inl (by unfold mrcKt mrcSm mrcBi; omega))
  have hkeep : ∀ y, mrcSm o w ≤ y → y < mrcSm o w+8*o.F → (∀ f' : Fin o.F, y ≠ mrcSm o w+o.F+f'.val ∧
      y ≠ mrcSm o w+3*o.F+3*f'.val ∧ y ≠ mrcSm o w+3*o.F+3*f'.val+2 ∧ y ≠ mrcSm o w+6*o.F+2*f'.val) →
      σ'.mem y = σ.mem y := fun y h1 h2 h3 =>
    hm y (Or.inr h1) (Or.inl (by unfold mrcKt; omega)) h3
  refine ⟨⟨fun i hi => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, h34, h35, h36, h37,
    hlo, fun y hy => ?_, S.live.trans hr', fun z h1 h2 => hz z h1 h2, hin1, hbw, hin2, hbi,
    fun f => (htab f).1, fun f => ?_, fun f => ?_⟩
  · rw [hlk i (by omega)]; exact S.regs.fr i hi
  · rw [hlk 11 (by omega)]; exact S.regs.g11
  · rw [hlk 12 (by omega)]; exact S.regs.g12
  · rw [hlk 13 (by omega)]; exact S.regs.g13
  · rw [hlk 14 (by omega)]; exact S.regs.g14
  · rw [hlk 16 (by omega)]; exact S.regs.g16
  · rw [hlk 17 (by omega)]; exact S.regs.g17
  · rw [hlk 22 (by omega)]; exact S.regs.g22
  · rw [hlk 24 (by omega)]; exact S.regs.g24
  · rw [hlk 25 (by omega)]; exact S.regs.g25
  · rw [hlk 26 (by omega)]; exact S.regs.g26
  · rw [hlk 27 (by omega)]; exact S.regs.g27
  · rw [hlk 28 (by omega)]; exact S.regs.g28
  · rw [hlk 29 (by omega)]; exact S.regs.g29
  · rw [hlk 30 (by omega)]; exact S.regs.g30
  · rw [hlk 31 (by omega)]; exact S.g31
  · have hend : mrcA1 o τ cl w+2*mrcV o τ cl ≤
        w+h2Q3MWs (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl o.D.count := by
      unfold mrcA1 mrcV mrcIN mrcOUT mrcSC mrcK mrcMq mrcKt mrcSm mrcBi; omega
    have hsmy : mrcKt o w+mrcK o τ cl+mrcMq o τ cl+mrcSC o τ+2*mrcV o τ cl ≤ y := hend.trans hy
    have e1 := hm y (Or.inr (by unfold mrcKt mrcSm mrcBi at *; omega))
      (Or.inr hsmy)
      (fun f => ⟨by unfold mrcKt mrcSm mrcBi at *; omega, by unfold mrcKt mrcSm mrcBi at *; omega,
        by unfold mrcKt mrcSm mrcBi at *; omega, by unfold mrcKt mrcSm mrcBi at *; omega⟩)
    rw [e1]
    exact S.same y (Or.inr (by unfold mrcKt mrcSm mrcBi at *; omega))
      (Or.inr (by unfold mrcKt mrcSm mrcBi at *; omega)) (Or.inr (by unfold mrcKt mrcSm mrcBi at *; omega))
  · have fl := f.isLt
    obtain ⟨t1, t2, t3, t4, t5, l1, l2, l3, l4⟩ := htab f
    have hk : ∀ y, mrcSm o w ≤ y → y < mrcSm o w+8*o.F → (∀ f' : Fin o.F, y ≠ mrcSm o w+o.F+f'.val ∧
        y ≠ mrcSm o w+3*o.F+3*f'.val ∧ y ≠ mrcSm o w+3*o.F+3*f'.val+2 ∧ y ≠ mrcSm o w+6*o.F+2*f'.val) →
        σ'.mem y = σ.mem y := hkeep
    refine ⟨?_, t2, ?_, t3, ?_, t4, t5, ?_⟩
    · rw [hk _ (by omega) (by omega) (fun f' => ⟨by have := f'.isLt; omega, by have := f'.isLt; omega,
        by have := f'.isLt; omega, by have := f'.isLt; omega⟩)]
      exact (S.hdin f).1
    · rw [hk _ (by omega) (by omega) (fun f' => ⟨by have := f'.isLt; omega, by have := f'.isLt; omega,
        by have := f'.isLt; omega, by have := f'.isLt; omega⟩)]
      exact (S.hdin f).2.1
    · rw [hk _ (by omega) (by omega) (fun f' => ⟨by have := f'.isLt; omega, by have := f'.isLt; omega,
        by have := f'.isLt; omega, by have := f'.isLt; omega⟩)]
      exact (S.hdin f).2.2.1
    · rw [hk _ (by omega) (by omega) (fun f' => ⟨by have := f'.isLt; omega, by have := f'.isLt; omega,
        by have := f'.isLt; omega, by have := f'.isLt; omega⟩)]
      exact (S.hdin f).2.2.2
  · obtain ⟨t1, t2, t3, t4, t5, l1, l2, l3, l4⟩ := htab f
    exact ⟨hr' (S.hlive f).1, l1, hr' (S.hlive f).2.1, l2, hr' (S.hlive f).2.2.1, l3, l4,
      hr' (S.hlive f).2.2.2⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunPreTa` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: the dimension facts behind the volume bounds

`∏ din ≤ MargIn`, `∏ dout ≤ MargOut`, and `MargCat = Σ_f |catalog|`.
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

/-- A filter of `allWords` has the length of the card of its subtype. -/
theorem mrc_len_filter (n : ℕ) (P : Word n → Prop) [DecidablePred P] :
    ((allWords n).filter fun w => P w).length = Fintype.card {w : Word n // P w} := by
  rw [Fintype.card_subtype, ← List.toFinset_card_of_nodup ((nodup_allWords n).filter _)]
  congr 1
  ext w
  simp [mem_allWords]

theorem mrc_in_le {F : ℕ} (fam : UnitFam F) (c : fam.Cls) :
    ∏ f, h2Q3MDin fam c f ≤ h2Q3MargIn fam c := by
  refine le_of_eq ?_
  unfold h2Q3MDin h2Q3MProf h2Q3MargIn
  simp_rw [mrc_len_filter]
  rw [← Fintype.card_pi]
  exact Fintype.card_congr Equiv.subtypePiEquivPi.symm

open Classical in
theorem mrc_slots_le (U : UnitSpec) (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : A.Sample) :
    (h2Q3MSlots U A ρ S).length ≤
      ∑ g : A.Grp S, Fintype.card {κ : UnitAct.RawKey U // A.FitsG ρ S g κ} := by
  unfold h2Q3MSlots
  rw [List.length_flatMap, Fintype.sum_option]
  refine le_add_left ?_
  rw [Fintype.sum_sigma]
  simp only [List.length_map]
  rw [← Fin.sum_univ_def]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [mrc_len_filter, ← Fintype.card_sigma]
  refine Fintype.card_le_of_injective
    (fun γ => ⟨⟨γ.2.choose, List.mem_toFinset.2 γ.2.choose_spec.1⟩,
      ⟨(γ.1, A.canonKey ρ), γ.2.choose_spec.2⟩⟩) ?_
  intro a b h
  have h2 := congrArg (fun x => x.2.1.1) h
  exact Subtype.ext h2

theorem mrc_out_le {F : ℕ} (fam : UnitFam F) (pol : fam.Policy) (smp : fam.Smp pol) (c : fam.Cls) :
    ∏ f, h2Q3MDout fam pol smp c f ≤ h2Q3MargOut fam pol smp c := by
  unfold h2Q3MDout h2Q3MargOut
  exact Finset.prod_le_prod' fun f _ => mrc_slots_le _ _ _ _

theorem mrc_cat_eq {F : ℕ} (fam : UnitFam F) (pol : fam.Policy) (c : fam.Cls) :
    h2Q3MargCat fam pol c = ∑ f, mrpCat fam pol c f := by
  unfold h2Q3MargCat mrpCat
  simp only [UnitAct.Pre, Fintype.card_fin]

theorem mrc_cat_le {F : ℕ} (fam : UnitFam F) (pol : fam.Policy) (c : fam.Cls) (f : Fin F) :
    mrpCat fam pol c f ≤ h2Q3MargCat fam pol c := by
  rw [mrc_cat_eq]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ f)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunPreTb` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: the `keyTab` list-length bound (`h2q3mrKT ≤ 3·Σ h2Q3SUW`)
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

variable {lim : Limits} {C : MixCert} {Q : H2MDictReq} {Nb : ℕ}
  {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

theorem mrc_kt_le {F : ℕ} (fam : UnitFam F) (pol : fam.Policy) (smp : fam.Smp pol) (cl : fam.Cls)
    (hS : ∀ f p, (smp cl f p).length ≤ 5^(fam.U f).n+5^(fam.U f).n*5^(fam.U f).n) :
    ∑ f, ((fam.U f).n+1)*(fam.L+2)*(∑ p : (fam.uact pol cl f).Pre, (smp cl f p).length)*2^(fam.U f).n ≤
      3*∑ f, h2Q3SUW (fam.U f) := by
  have key : ∀ f, ((fam.U f).n+1)*(fam.L+2)*(∑ p : (fam.uact pol cl f).Pre, (smp cl f p).length)*
      2^(fam.U f).n ≤ 3*h2Q3SUW (fam.U f) := by
    intro f
    set U := fam.U f with hU
    set A := fam.uact pol cl f with hA
    have hLf : fam.L = U.L := (fam.hL f).symm
    have hcat : (U.catalog A.j).length ≤ h2Q3SCatS U :=
      Finset.single_le_sum (f := fun t => (U.catalog t).length) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le A.hj))
    have h5 : 5^U.n ≤ 25^U.n := Nat.pow_le_pow_left (by norm_num) _
    have h55 : 5^U.n*5^U.n = 25^U.n := by rw [← mul_pow] ; norm_num
    have hB : 5^U.n+5^U.n*5^U.n ≤ 2*25^U.n := by omega
    have hsum : (∑ p : A.Pre, (smp cl f p).length) ≤ (U.catalog A.j).length*(2*25^U.n) := by
      calc _ ≤ ∑ _p : A.Pre, (2*25^U.n) := Finset.sum_le_sum (fun p _ => (hS f p).trans hB)
        _ = _ := by simp [UnitAct.Pre]; rfl
    have h50 : 25^U.n*2^U.n = 50^U.n := by rw [← mul_pow]; norm_num
    have h625 : 50^U.n ≤ 625^U.n := Nat.pow_le_pow_left (by norm_num) _
    have hn1 : U.n+1 ≤ (U.n+1)^2 := by nlinarith
    set c := (U.catalog A.j).length
    set K := h2Q3SCatS U
    have hcK : c ≤ K+1 := by omega
    calc (U.n+1)*(fam.L+2)*(∑ p : A.Pre, (smp cl f p).length)*2^U.n
        ≤ (U.n+1)*(U.L+2)*(c*(2*25^U.n))*2^U.n := by
          rw [hLf]; gcongr
      _ = (U.n+1)*(U.L+2)*(2*c)*(25^U.n*2^U.n) := by ring
      _ ≤ (U.n+1)^2*(U.L+2)*(2*(K+1))*625^U.n := by
          rw [h50]; gcongr
      _ ≤ 3*h2Q3SUW U := by
          unfold h2Q3SUW
          have : 0 ≤ (K+1)*(U.n+1)^2*(U.L+2)*625^U.n := Nat.zero_le _
          nlinarith
  calc _ ≤ ∑ f, 3*h2Q3SUW (fam.U f) := Finset.sum_le_sum (fun f _ => key f)
    _ = _ := by rw [Finset.mul_sum]

theorem mrc_kt_le' (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (hE : H2Q3MEnv C Q Nb Mn ε ps lim o mem live) (τ : Fin o.T) (cl : (o.G.fam τ).Cls)
    (hS : ∀ f p, (o.smp τ cl f p).length ≤
      5^((o.G.fam τ).U f).n+5^((o.G.fam τ).U f).n*5^((o.G.fam τ).U f).n) :
    h2q3mrKT o τ cl ≤ 3*∑ f, h2Q3SUW ((o.G.fam τ).U f) := by
  have := mrc_kt_le (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl hS
  rw [mrc_famL o mem live hE τ] at this
  exact this

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankTabsRepDone` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `rep`: the core of the stage spec
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem kt_idx_inj {t t' c c' n : ℕ} (hc : c < n) (hc' : c' < n) (h : t*n+c = t'*n+c') :
    t = t' ∧ c = c' := by
  have h1 : t = t' := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h2 | h2
    · have : (t+1)*n ≤ t'*n := Nat.mul_le_mul_right _ h2
      nlinarith
    · have : (t'+1)*n ≤ t*n := Nat.mul_le_mul_right _ h2
      nlinarith
  subst h1
  exact ⟨rfl, by omega⟩

open Classical in
theorem h2q3kt_rep_core {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ}
    {r fr rw frw r₁ fr₁ dsc powT : ℕ} {D : H2ADict x hp} {e : D.I ≃ Fin (h2QSites x hp)}
    {P : Program} {d : ℕ} (hS : Std lim)
    (hSeg : Seg mem r [(fr : ℤ),(rw : ℤ),(powT : ℤ),(mid x hp : ℤ),
      (selectorLowFullFoldCutoff (mid x hp) : ℤ),(h2QReqs x hp : ℤ)])
    (hSpan : oracleLightDenseSpan live r 6) (hfrw : frw ≤ r) (hrfr : r+6 ≤ fr)
    (hW : H2Q3KWordsAt Q ps lim x hp hn source plan b hb mem live D e r₁ fr₁ dsc rw frw)
    (hPow : H2Q3KPowAt x hp mem live powT r) (hsp : fr+D.tags*D.cols+6 ≤ lim.space) :
    ∃ (out : State) (t : ℕ) (live' : Set ℤ) (r' fr' : ℕ),
      t ≤ 108*(D.tags*D.cols)+120*h2QReqs x hp+1400 ∧
      OracleNativeInitializedExec lim P d h2q3ktRepBody ⟨frame [(b : ℤ),(r : ℤ),(fr : ℤ)],mem⟩
        out t live live' ∧
      out.loc 0 = (r' : ℤ) ∧ fr ≤ r' ∧ r' < fr' ∧ fr' ≤ fr+D.tags*D.cols+6 ∧
      out.mem r' = (fr' : ℤ) ∧ ((r' : ℕ) : ℤ) ∈ live' ∧ (∀ z < fr, out.mem z = mem z) ∧
      H2Q3KTabR Q ps lim x hp hn source plan b hb out.mem live' r' fr' := by
  have hW0 := hW
  obtain ⟨hSegW, hSpanW, hfr1, hrw5, hRed, hNat, hFacts, hCol, hvol, hPack⟩ := hW0
  have hNat0 := hNat
  obtain ⟨nG, siteTab, capTab, reqTab, jobTab, qwTab, widTab, eG, hSegD, hSpD, hdf, hmono, hpos,
    hsite, hcap, hreq, hqw, hwid, b1, d1, b2, d2, b3, d3, b4, d4, b5, d5, b6, d6, hnG⟩ := hNat0
  obtain ⟨hDt, -⟩ := hFacts
  let tf : ℕ → ℕ := fun z => if h : z < h2QReqs x hp then D.request ⟨z, h⟩ else 0
  let cf : ℕ → ℕ := fun z => if h : z < h2QReqs x hp then D.job ⟨z, h⟩ else 0
  have gs := fun i (hi : i < 6) => h2q3m1_seg_get hSeg i (by simpa using hi)
  have gm := fun i (hi : i < 6) => h2q3m6_span_mem hSpan i hi
  have hrun := h2q3kt_rep_run (lim := lim) (P := P) (d := d) (b := b) (r := r) (fr := fr) (rw := rw)
    (powT := powT) (mid := mid x hp) (cut := selectorLowFullFoldCutoff (mid x hp))
    (reqs := h2QReqs x hp) (dsc := dsc) (tags := D.tags) (cols := D.cols) (reqTab := reqTab)
    (jobTab := jobTab) (mem := mem) (live := live) tf cf hS hsp hrfr (by omega) (by omega)
    (by simpa using gs 1 (by norm_num)) (by simpa using gs 2 (by norm_num))
    (by simpa using gs 3 (by norm_num)) (by simpa using gs 4 (by norm_num))
    (by simpa using gs 5 (by norm_num))
    (gm 1 (by norm_num)) (gm 2 (by norm_num)) (gm 3 (by norm_num)) (gm 4 (by norm_num))
    (gm 5 (by norm_num))
    (by simpa using h2q3m1_seg_get hSegW 2 (by simp)) (by simpa using h2q3m1_seg_get hSegW 3 (by simp))
    (by simpa using h2q3m1_seg_get hSegW 4 (by simp))
    (h2q3m6_span_mem hSpanW 2 (by norm_num)) (h2q3m6_span_mem hSpanW 3 (by norm_num))
    (h2q3m6_span_mem hSpanW 4 (by norm_num))
    (by simpa using h2q3m1_seg_get hSegD 5 (by simp)) (by simpa using h2q3m1_seg_get hSegD 6 (by simp))
    (h2q3m6_span_mem hSpD 5 (by norm_num)) (h2q3m6_span_mem hSpD 6 (by norm_num))
    (fun z hz => by simp only [tf, dif_pos hz]; exact (hreq ⟨z, hz⟩).1)
    (fun z hz => by simp only [cf, dif_pos hz]; exact (hreq ⟨z, hz⟩).2.2)
    (fun z hz => ⟨by omega, by omega⟩)
    (fun z hz => ⟨h2q3m6_span_mem d3 z hz, h2q3m6_span_mem d4 z hz⟩)
    (fun z hz => by
      simp only [tf, cf, dif_pos hz]
      have h1 := (hDt ⟨z, hz⟩).1
      have h2 := (hDt ⟨z, hz⟩).2
      nlinarith)
  obtain ⟨σ', t, r', hex, ht, sF, rfl, hr', p0, p1, p2, p3, p4, p5, p6⟩ := hrun
  have hSame : ∀ z < fr, sF.σ.mem z = mem z := fun z hz => p2 z (Or.inl hz)
  refine ⟨sF.σ, t, r', fr+D.tags*D.cols, fr+D.tags*D.cols+6, ht, hex, ?_, by omega, by omega,
    by omega, ?_, hr' (by simpa using p3 0 (by norm_num)), hSame, ?_⟩
  · show (sF.ρ 0 : ℤ) = _
    rw [p0]
  · show sF.μ (fr+D.tags*D.cols) = ((fr+D.tags*D.cols+6 : ℕ) : ℤ)
    simpa using h2q3m1_seg_get p5 0 (by simp)
  have hSw : ∀ z < frw, sF.σ.mem z = mem z := fun z hz => hSame z (by omega)
  have hSp : ∀ z < r, sF.σ.mem z = mem z := fun z hz => hSame z (by omega)
  have hLv : live ⊆ r' := p1.trans hr'
  refine ⟨rw, frw, r₁, fr₁, dsc, powT, fr, D, e, ⟨p5, h2q3m6_span_of fun i hi => hr' (p3 i hi),
    by omega, by simp only [List.length_cons, List.length_nil]; omega, hW.frame hSw hLv⟩, hPow.frame (fr' := fr+D.tags*D.cols) hSp hLv (by omega),
    by omega, h2q3m6_span_of fun i hi => hr' (p4 i hi), ?_⟩
  intro t0 ht0 c hc
  have hq : t0*D.cols+c < D.tags*D.cols := by nlinarith
  have hq0 : D.tags*D.cols ≤ D.tags*D.cols := le_rfl
  by_cases hexz : ∃ z < h2QReqs x hp, tf z*D.cols+cf z = t0*D.cols+c
  · right
    obtain ⟨z', hz', hzq', hv⟩ := (p6 _ hq).1 hexz
    simp only [tf, cf, dif_pos hz'] at hzq'
    obtain ⟨e1, e2⟩ := kt_idx_inj hc ((hDt ⟨z', hz'⟩).2) hzq'.symm
    refine ⟨⟨z', hz'⟩, ?_, e1.symm, e2.symm⟩
    show sF.μ (fr+t0*D.cols+c) = _
    rw [Nat.add_assoc, hv]
  · left
    refine ⟨?_, fun z ⟨h1, h2⟩ => hexz ⟨z.val, z.2, ?_⟩⟩
    · show sF.μ (fr+t0*D.cols+c) = _
      rw [Nat.add_assoc]
      exact (p6 _ hq).2 fun z hz hzq => hexz ⟨z, hz, hzq⟩
    · simp only [tf, cf, dif_pos z.2, h1, h2]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankTabsRepStage` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `rep`: the stage `frontierH2Q3KT_rep_done`

Status: proved. Code `FrontierH2_Q3_DictBankTabsRepCode`, loops `...RepLoops`, blocks
`...RepBlock`, run `...RepRun`, core `...RepDone`, caps `...RepFacts`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 6000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The clock of `rep` on every input is at most `K·(env+1)` plus an envelope term. -/
theorem h2q3kt_rep_clock {Q : H2MDictReq} {K₀ N₀ : ℕ}
    (hK : ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (D : H2ADict x hp),
      h2Regular (max N₀ Q.N) (foldedScratchOracleTask.pars x) →
      H2MDictPack Q.U Q.Cp Q.Cs Q.η D → @Fintype.card D.I D.fin = h2QSites x hp →
      h2Q3KFillWork D+2^h2QSites x hp*(h2QSites x hp+1)^2+h2QReqs x hp ≤
        K₀*(h2Env (foldedScratchOracleTask.pars x)+1))
    (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (D : H2ADict x hp) {e : D.I ≃ Fin (h2QSites x hp)}
    (hvol : D.tags*(D.cols*D.count) ≤ polyBound h2Q3ValK h2Q3ValK [x.n])
    (hPack : h2Regular Q.N (foldedScratchOracleTask.pars x) → H2MDictPack Q.U Q.Cp Q.Cs Q.η D) :
    108*(D.tags*D.cols)+120*h2QReqs x hp+1400 ≤
      h2Clock (120*K₀+1400) (max N₀ Q.N) (fun pars => 228*polyBound 5000 5000 pars+1400)
        (foldedScratchOracleTask.pars x) := by
  classical
  unfold h2Clock
  by_cases hR : h2Regular (max N₀ Q.N) (foldedScratchOracleTask.pars x)
  · rw [if_pos hR]
    have hcard : @Fintype.card D.I D.fin = h2QSites x hp := by
      letI := D.fin
      simpa using Fintype.card_congr e
    have h := hK x hp D hR (hPack (h2Regular_mono (le_max_right N₀ Q.N) hR)) hcard
    have hY : 1 ≤ h2Q3KY D := by unfold h2Q3KY; omega
    have h1 : D.tags*D.cols ≤ (D.tags*D.cols+1)*h2Q3KY D :=
      le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hY)
    unfold h2Q3KFillWork at h
    have h3 : 1 ≤ h2Env (foldedScratchOracleTask.pars x)+1 := by omega
    have h4 : (120*K₀+1400)*(h2Env (foldedScratchOracleTask.pars x)+1) =
        120*(K₀*(h2Env (foldedScratchOracleTask.pars x)+1)) +
          1400*(h2Env (foldedScratchOracleTask.pars x)+1) := by ring
    have h5 : 1400 ≤ 1400*(h2Env (foldedScratchOracleTask.pars x)+1) :=
      Nat.le_mul_of_pos_right _ h3
    omega
  · rw [if_neg hR]
    have h1 := h2q3kt_N_le x D hvol
    have h2 := h2q3kt_reqs_le x hp
    beta_reduce
    omega

def h2q3ktRepNeed (pars : List ℕ) : Need :=
  ⟨polyBound 5000 5000 pars, polyBound 5000 5000 pars, 1⟩

/-- (rep, native S) -/
theorem frontierH2Q3KT_rep_done : type_of% @frontierH2Q3KT_rep := fun Q ps hη hηM => by
  obtain ⟨K₀, N₀, hK⟩ := h2Q3K_fillCost_done Q hη hηM
  refine ⟨H2QStage.mk (fun _ => [h2q3ktRepBody]) 0 (120*K₀+1400) (max N₀ Q.N)
    (fun pars => 228*polyBound 5000 5000 pars+1400) h2q3ktRepNeed
    ⟨5000, 5000, fun pars => ⟨le_rfl, le_rfl, h2Q_polyBound_pos _ _ _⟩⟩ ?_⟩
  intro base P hInst lim d x _ hp hn source plan b hb mem live r fr hPre hNeed
  obtain ⟨rw, frw, r₁, fr₁, dsc, powT, D, e, ⟨hSeg, hSpan, hfrw, hrfr, hW⟩, hPow⟩ := hPre
  have hbody : P[base+0]? = some h2q3ktRepBody := by
    rw [hInst 0 (by simp)]; simp
  have hvol := hW.2.2.2.2.2.2.2.2.1
  have hN := h2q3kt_N_le x D hvol
  have hwd : (100 : ℤ) ≤ lim.word := by
    have h1 := hNeed.word
    have h2 := h2Q_polyBound_ge 5000 5000 (foldedScratchOracleTask.pars x)
    simp only [h2q3ktRepNeed] at h1
    omega
  have hS : Std lim := ⟨hNeed.space, hwd⟩
  have hc := hNeed.cells
  simp only [h2q3ktRepNeed] at hc
  obtain ⟨out, t, live', r', fr', ht, hex, hl0, hr1, hr2, hr3, hm, hlv, hsame, hpost⟩ :=
    h2q3kt_rep_core (P := P) (d := d) hS hSeg hSpan hfrw hrfr hW hPow (by omega)
  refine ⟨_, hbody, out, t, live', r', fr', ?_, hex, hl0, hr1, hr2, ?_, hm, hlv, hsame, hpost⟩
  · exact ht.trans (h2q3kt_rep_clock hK x hp D (e := e) hvol hW.2.2.2.2.2.2.2.2.2)
  · simp only [h2q3ktRepNeed]; omega

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierH2Q3KT_rep_done

end

/-! ### merged from `FrontierH2_Q3_DictBankTabsPowDone` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `pow`: the core of the stage spec
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 6000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The clock bound of `pow`. -/
def ktPowT (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) : ℕ :=
  12*mid x hp+108*x.n+108*(mid x hp*20+3)+108*mid x hp+1300

open Classical in
theorem h2q3kt_pow_core {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ}
    {r fr : ℕ} {P : Program} {d pc : ℕ} (hS : Std lim) (hD : d < lim.depth)
    (hpc : P[pc]? = some pcClog4Body)
    (hPre : H2Q3DWords Q ps lim x hp hn source plan b hb mem live r fr)
    (hc : fr+polyBound 5000 5000 (foldedScratchOracleTask.pars x) ≤ lim.space) :
    ∃ (out : State) (t : ℕ) (live' : Set ℤ) (r' fr' : ℕ),
      t ≤ ktPowT x hp ∧
      OracleNativeInitializedExec lim P d (h2q3ktPowBody pc) ⟨frame [(b : ℤ),(r : ℤ),(fr : ℤ)],mem⟩
        out t live live' ∧
      out.loc 0 = (r' : ℤ) ∧ fr ≤ r' ∧ r' < fr' ∧
      fr' ≤ fr+polyBound 5000 5000 (foldedScratchOracleTask.pars x) ∧
      out.mem r' = (fr' : ℤ) ∧ ((r' : ℕ) : ℤ) ∈ live' ∧ (∀ z < fr, out.mem z = mem z) ∧
      H2Q3KTabP Q ps lim x hp hn source plan b hb out.mem live' r' fr' := by
  have hW := h2Q3K_words_iff.mp hPre
  obtain ⟨r₁, fr₁, dsc, D, e, hWd⟩ := hW
  have hW0 := hWd
  obtain ⟨hSeg, hSpan, hfr1, hrfr, hRed, hNat, hFacts, hCol, hvol, hPack⟩ := hW0
  obtain ⟨ctx, red, hSegR, hSpanR, hctx, hr₁, hCtxOk, -⟩ := hRed
  obtain ⟨c0, c5, c6, lc0, lc5, lc6⟩ := kt_ctx_cells hCtxOk
  obtain ⟨hs1, hpn, hsp4⟩ := h2q3kw_ctx_facts hCtxOk
  obtain ⟨nG, siteTab, capTab, reqTab, jobTab, qwTab, widTab, eG, hSegD, hSpD, hdf, hmono, hpos,
    hsite, hcap, hreq, hqw, hwid, b1, d1, b2, d2, b3, d3, b4, d4, b5, d5, b6, d6, hnG⟩ := hNat
  set pb := polyBound 5000 5000 (foldedScratchOracleTask.pars x) with hpb
  have hpb1 : 1 ≤ pb := h2Q_polyBound_pos _ _ _
  obtain ⟨hsn, hnn, hlen, hreq', hL, hsit, h23, hpw, hcc, hA, hMC, hB4, hB1⟩ :=
    kt_pow_nums x hp hn hs1 hpn hsp4 (sp := lim.space) (by omega)
  obtain ⟨-, -, -, -, hL9, -⟩ := kt_pow_nums x hp hn hs1 hpn hsp4 (sp := pb) le_rfl
  have hM : Nat.clog 4 (x.s*x.p) = mid x hp := rfl
  have gs := fun i (hi : i < 5) => h2q3m1_seg_get hSeg i (by simpa using hi)
  have gm := fun i (hi : i < 5) => h2q3m6_span_mem hSpan i hi
  have m1 : mem (r+1) = r₁ := by simpa using gs 1 (by norm_num)
  have m2 : mem (r+2) = dsc := by simpa using gs 2 (by norm_num)
  have f1 : mem (r₁+1) = ctx := by simpa using h2q3m1_seg_get hSegR 1 (by simp)
  have e0 : mem dsc = (h2QSites x hp : ℤ) := by simpa using h2q3m1_seg_get hSegD 0 (by simp)
  have hrun := kt_pow_run (lim := lim) (P := P) (d := d) (pc := pc) (b := b) (r := r) (fr := fr)
    (r₁ := r₁) (ctx := ctx) (dsc := dsc) (n := x.n) (s := x.s) (p := x.p) (sites := h2QSites x hp)
    (mem := mem) (live := live) hS hpc hD (by omega) (by omega) (by omega) (by omega) hB4 hB1
    m1 f1 c0 c5 c6 m2 e0 (by simpa using gm 1 (by norm_num))
    (by simpa using h2q3m6_span_mem hSpanR 1 (by norm_num))
    lc0 lc5 lc6 (by simpa using gm 2 (by norm_num))
    (by simpa using h2q3m6_span_mem hSpD 0 (by norm_num)) hs1 hsn hnn hlen hreq' (by omega) hsit h23
    (by omega) hpw hcc hA hMC
  obtain ⟨σ', t, r', hex, ht, sF, rfl, hr', p0, p1, p2, p3, p4, p5, p6⟩ := hrun
  have hcut : Nat.clog 4 (x.s*x.p)*16049728942921248/100000000000000000+1 =
      selectorLowFullFoldCutoff (mid x hp) := by
    unfold selectorLowFullFoldCutoff
    rw [← hM, show 2*Nat.clog 4 (x.s*x.p)*8024864471460624 = Nat.clog 4 (x.s*x.p)*16049728942921248
      by ring]
    rw [show (10:ℕ)^17 = 100000000000000000 by norm_num]
  have hreqe : (x.n+x.s-1)/x.s*(x.n*x.n)*(h2QSites x hp+1) = h2QReqs x hp := by
    have h1 : h2QSites x hp+1 = runs x hp := by simp only [runs, h2QSites]; omega
    show x.len*(h2QSites x hp+1) = x.len*runs x hp
    rw [h1]
  have hWb : walshRedistributionWeightBits (2*mid x hp) = Nat.clog 4 (x.s*x.p)*20+3 := by
    simp only [walshRedistributionWeightBits]; rw [hM]; ring
  rw [hcut, hreqe] at p5
  have hSame : ∀ z < fr, sF.σ.mem z = mem z := fun z hz => p2 z (Or.inl hz)
  have hLv : live ⊆ r' := p1.trans hr'
  refine ⟨sF.σ, t, r', fr+(Nat.clog 4 (x.s*x.p)*20+3), fr+(Nat.clog 4 (x.s*x.p)*20+3)+6, ht, hex,
    ?_, by omega, by omega, by omega, ?_, hr' (by simpa using p3 0 (by norm_num)), hSame, ?_⟩
  · show (sF.ρ 0 : ℤ) = _
    rw [p0]
  · show sF.μ (fr+(Nat.clog 4 (x.s*x.p)*20+3)) = _
    simpa using h2q3m1_seg_get p5 0 (by simp)
  refine ⟨r, fr, r₁, fr₁, dsc, fr, D, e, ⟨p5, h2q3m6_span_of fun i hi => hr' (p3 i hi), by omega,
    by simp only [List.length_cons, List.length_nil]; omega, hWd.frame hSame hLv⟩, ?_⟩
  refine ⟨by rw [hWb], ?_, ?_⟩
  · rw [hWb]; exact h2q3m6_span_of fun i hi => hr' (p4 i hi)
  · rw [hWb]; exact p6

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankTabsPowStage` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `pow`: the stage `frontierH2Q3KT_pow_done`

Status: proved. Code `FrontierH2_Q3_DictBankTabsPowCode` (+ loops `...PowLoops`), blocks
`...PowPre`, `...PowSeg1/2/3`, run `...PowRun`, caps `...PowFacts`, `...PowCtx`, core `...PowDone`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 6000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem kt_pow_T_le (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn0 : 0 < x.n) (hs1 : 1 ≤ x.s)
    (hsp4 : (x.s*x.p)^4 ≤ x.n) : ktPowT x hp ≤ 2400*(h2QReqs x hp+1) := by
  have hpos : 1 ≤ x.p := hp
  obtain ⟨-, hc2⟩ := kt_clog_pow x.s x.p hs1 hpos
  have hspn : x.s*x.p ≤ x.n := le_trans (Nat.le_self_pow (by norm_num) _) hsp4
  have hM : mid x hp ≤ x.n := hc2.trans hspn
  have hr := kt_n_le_reqs x hp hn0 hs1
  unfold ktPowT
  omega

/-- The clock of `pow` on every input. -/
theorem h2q3kt_pow_clock {Q : H2MDictReq} {K₀ N₀ : ℕ}
    (hK : ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (D : H2ADict x hp),
      h2Regular (max N₀ Q.N) (foldedScratchOracleTask.pars x) →
      H2MDictPack Q.U Q.Cp Q.Cs Q.η D → @Fintype.card D.I D.fin = h2QSites x hp →
      h2Q3KFillWork D+2^h2QSites x hp*(h2QSites x hp+1)^2+h2QReqs x hp ≤
        K₀*(h2Env (foldedScratchOracleTask.pars x)+1))
    (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn0 : 0 < x.n) (hs1 : 1 ≤ x.s)
    (hsp4 : (x.s*x.p)^4 ≤ x.n) (D : H2ADict x hp) {e : D.I ≃ Fin (h2QSites x hp)}
    (hPack : h2Regular Q.N (foldedScratchOracleTask.pars x) → H2MDictPack Q.U Q.Cp Q.Cs Q.η D) :
    ktPowT x hp ≤ h2Clock (2400*K₀+2400) (max N₀ Q.N)
      (fun pars => 2400*polyBound 5000 5000 pars+2400) (foldedScratchOracleTask.pars x) := by
  classical
  have hT := kt_pow_T_le x hp hn0 hs1 hsp4
  unfold h2Clock
  by_cases hReg : h2Regular (max N₀ Q.N) (foldedScratchOracleTask.pars x)
  · rw [if_pos hReg]
    have hcard : @Fintype.card D.I D.fin = h2QSites x hp := by
      letI := D.fin
      simpa using Fintype.card_congr e
    have h := hK x hp D hReg (hPack (h2Regular_mono (le_max_right N₀ Q.N) hReg)) hcard
    have hR : h2QReqs x hp ≤ K₀*(h2Env (foldedScratchOracleTask.pars x)+1) :=
      le_trans (Nat.le_add_left _ _) h
    clear h hcard hPack hK hsp4 hReg
    generalize h2QReqs x hp = R at *
    generalize ktPowT x hp = T at *
    generalize h2Env (foldedScratchOracleTask.pars x) = E at *
    have h3 : 1 ≤ E+1 := by omega
    have h4 : (2400*K₀+2400)*(E+1) =
        2400*(K₀*(E+1)) + 2400*(E+1) := by ring
    have h5 : 2400 ≤ 2400*(E+1) := Nat.le_mul_of_pos_right _ h3
    linarith
  · rw [if_neg hReg]
    have h2 := h2q3kt_reqs_le x hp
    beta_reduce
    have h0 := Nat.zero_le ((2400*K₀+2400)*(h2Env (foldedScratchOracleTask.pars x)+1))
    clear hsp4 hPack hK hReg
    generalize polyBound 5000 5000 (foldedScratchOracleTask.pars x) = PB at *
    generalize h2QReqs x hp = R at *
    generalize ktPowT x hp = T at *
    linarith

def h2q3ktPowNeed (pars : List ℕ) : Need :=
  ⟨polyBound 5000 5000 pars, polyBound 5000 5000 pars, 1⟩

/-- (pow, native M) -/
theorem frontierH2Q3KT_pow_done : type_of% @frontierH2Q3KT_pow := fun Q ps hη hηM => by
  obtain ⟨K₀, N₀, hK⟩ := h2Q3K_fillCost_done Q hη hηM
  refine ⟨H2QStage.mk (fun base => [h2q3ktPowBody (base+1), pcClog4Body]) 0 (2400*K₀+2400)
    (max N₀ Q.N) (fun pars => 2400*polyBound 5000 5000 pars+2400) h2q3ktPowNeed
    ⟨5000, 5000, fun pars => ⟨le_rfl, le_rfl, h2Q_polyBound_pos _ _ _⟩⟩ ?_⟩
  intro base P hInst lim d x _ hp hn source plan b hb mem live r fr hPre hNeed
  have hbody : P[base+0]? = some (h2q3ktPowBody (base+1)) := by
    rw [hInst 0 (by simp)]; simp
  have hpc : P[base+1]? = some pcClog4Body := by
    rw [hInst 1 (by simp)]; simp
  obtain ⟨r₁, fr₁, dsc, D, e, hWd⟩ := h2Q3K_words_iff.mp hPre
  obtain ⟨ctx, red, -, -, -, -, hCtxOk, -⟩ := hWd.2.2.2.2.1
  obtain ⟨hs1, hpn, hsp4⟩ := h2q3kw_ctx_facts hCtxOk
  have hwd : (100 : ℤ) ≤ lim.word := by
    have h1 := hNeed.word
    have h2 := h2Q_polyBound_ge 5000 5000 (foldedScratchOracleTask.pars x)
    simp only [h2q3ktPowNeed] at h1
    omega
  have hS : Std lim := ⟨hNeed.space, hwd⟩
  have hc := hNeed.cells
  simp only [h2q3ktPowNeed] at hc
  have hD : d < lim.depth := by
    have := hNeed.depth
    simp only [h2q3ktPowNeed] at this
    omega
  obtain ⟨out, t, live', r', fr', ht, hex, hl0, hr1, hr2, hr3, hm, hlv, hsame, hpost⟩ :=
    h2q3kt_pow_core (P := P) (d := d) (pc := base+1) hS hD hpc hPre hc
  refine ⟨_, hbody, out, t, live', r', fr', ?_, hex, hl0, hr1, hr2, ?_, hm, hlv, hsame, hpost⟩
  · exact ht.trans (h2q3kt_pow_clock hK x hp hn hs1 hsp4 D (e := e) hWd.2.2.2.2.2.2.2.2.2)
  · simp only [h2q3ktPowNeed]; omega

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierH2Q3KT_pow_done

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aBandTopRunFacts` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: the driver `bTop` (the plan facts with the shift count `R`)

The facts of `h2q3k1ag_facts` together with `R = mem[fb+1] = |shiftsR|` (a copy of its proof).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

noncomputable section

theorem h2q3k1atr_facts {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem₀ mem : ℕ → ℤ} {live₀ live : Set ℤ}
    {o : H2Q3KObj x hp} {oc : ℕ}
    (h : H2Q3K1a2Pre Q ps lim hn source plan b hb mem₀ mem live₀ live o oc) :
    ∃ F : H2G1Rec ps plan mem live o.r₀ oc, mem (F.fb+1) = (plan.shiftsR.length : ℤ) ∧
      ((F.fb+1 : ℕ) : ℤ) ∈ live := by
  obtain ⟨hRec, hStd, hfr, hsp, hW, hbel, hlv⟩ := h
  have hrf := h2q3k1bl_rec_facts hRec
  obtain ⟨hSeg, hSp, hfrw, hr09, hWords, hRep, hStat⟩ := hRec
  obtain ⟨hSegW, hSpW, hfr₁, hrw5, hRed, hDN, -⟩ := hWords
  obtain ⟨ctx, red, hSegR, hSpR, hc14, hr3, hCtx, -⟩ := hRed
  obtain ⟨fr0, stop, hPI⟩ := hCtx
  obtain ⟨hSI, -, hstopctx, hSegC, hSpC, -⟩ := hPI
  obtain ⟨-, hPS, hPG, -⟩ := hSI
  obtain ⟨lp, rpp, rc, rp, hSegP, hL1, hR1, hreg, hSegReg, p1, p2, p3, p4, hSpP⟩ := hPS
  have hfbv : mem₀ (ctx+12) = ((freeBase x hp fr0 : ℕ) : ℤ) := by
    have := hSegC 12 (by simp [passContext, slabArgVals, foldedScratchOracleTask])
    simpa [passContext, slabArgVals, foldedScratchOracleTask] using this
  have hpc : plan.regions.card ≤ ps.pairC := hPG.2.2.2.2.2.1
  have hrcle : rc ≤ ps.pairC := by rw [hreg, Finset.card_range] at hpc; exact hpc
  have tr : ∀ z < oc, ∀ v : ℤ, mem₀ z = v → ((z : ℕ) : ℤ) ∈ live₀ → mem z = v ∧ ((z : ℕ) : ℤ) ∈ live :=
    fun z hz v h1 h2 => ⟨by rw [hbel z hz]; exact h1, hlv h2⟩
  have hlz : ∀ z, freeBase x hp fr0 ≤ z → z < stop → ((z : ℕ) : ℤ) ∈ live₀ := fun z h1 h2 => by
    have := hSpP ((z - freeBase x hp fr0 : ℕ) : ℤ) (by positivity) (by omega)
    rwa [show (freeBase x hp fr0 : ℤ) + ((z - freeBase x hp fr0 : ℕ) : ℤ) = ((z : ℕ) : ℤ) by
      push_cast [Nat.cast_sub h1]; ring] at this
  have bo : ctx+14 ≤ oc := by omega
  have sg : ∀ i, (hi : i < 6) → mem₀ (freeBase x hp fr0 + i) =
      (([plan.shiftsL.length,plan.shiftsR.length,lp,rpp,rc,rp] : List ℕ).getD i 0 : ℕ) := by
    intro i hi
    have := hSegP i (by simpa using hi)
    rw [this]; interval_cases i <;> simp
  have hsc : ∀ i < 6, ((freeBase x hp fr0 + i : ℕ) : ℤ) ∈ live₀ := fun i hi => hlz _ (by omega) (by omega)
  refine ⟨⟨o.rw, o.r₁, ctx, freeBase x hp fr0, stop, lp, rpp, rc, rp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hreg, hrcle, ?_, ?_, ?_, ?_, ?_, by omega, by omega, by omega, by omega, bo, hstopctx, by omega, hPG.1, hPG.2.1⟩, ?_, ?_⟩
  · exact tr _ (by omega) _ hrf.1 (by simpa using hSp 1 (by norm_num) (by norm_num))
  · refine tr _ (by omega) _ (by simpa using hSegW 1 (by simp)) ?_
    simpa using hSpW 1 (by norm_num) (by norm_num)
  · refine tr _ (by omega) _ (by simpa using hSegR 1 (by simp)) ?_
    simpa using hSpR 1 (by norm_num) (by norm_num)
  · exact tr _ (by omega) _ hfbv (by simpa using hSpC 12 (by norm_num) (by norm_num))
  · refine tr _ (by omega) _ (by simpa using hSeg 7 (by simp)) ?_
    simpa using hSp 7 (by norm_num) (by norm_num)
  · exact tr _ (by omega) _ (by simpa using sg 4 (by norm_num)) (hsc 4 (by norm_num))
  · exact tr _ (by omega) _ (by simpa using sg 5 (by norm_num)) (hsc 5 (by norm_num))
  · exact tr _ (by omega) _ (by simpa using sg 2 (by norm_num)) (hsc 2 (by norm_num))
  · exact tr _ (by omega) _ (by simpa using sg 3 (by norm_num)) (hsc 3 (by norm_num))
  · intro q hq
    have := hSegReg q (by simpa [hreg] using hq) 0 (by simp)
    exact tr _ (by omega) _ (by simpa using this) (hlz _ (by omega) (by omega))
  · intro q hq
    have := hSegReg q (by simpa [hreg] using hq) 1 (by simp)
    exact tr _ (by omega) _ (by simpa using this) (hlz _ (by omega) (by omega))
  · intro q hq
    have := hSegReg q (by simpa [hreg] using hq) 2 (by simp)
    exact tr _ (by omega) _ (by simpa using this) (hlz _ (by omega) (by omega))
  · intro t ht
    have := hL1 ⟨t,ht⟩
    exact tr _ (by omega) _ (by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht] using this)
      (hlz _ (by omega) (by omega))
  · intro t ht
    have := hR1 ⟨t,ht⟩
    exact tr _ (by omega) _ (by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht] using this)
      (hlz _ (by omega) (by omega))
  · exact (tr _ (by omega) _ (by simpa using sg 1 (by norm_num)) (hsc 1 (by norm_num))).1
  · exact (tr _ (by omega) _ (by simpa using sg 1 (by norm_num)) (hsc 1 (by norm_num))).2

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX1Math` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X1: the list math of `ssub` (table by prefix doubling, filter by popcount)

STATUS: X1 `h2q3os_x1_ssub_done` is proved (FrontierH2_Q3_OwnerShellsX1Done; files X1Pow, Copy, Cmp,
Tab, Main, Step, Iter, Pre, Run, Arith, Post, Cost, Fin). This file is the list layer.
Design for the native code (word RAM has only + - *, so no bit ops):
* `pow2(n)` loop gives `N = 2^n`; `half` = `h2q3k1l_half_imeets` (arg `2L`, returns `L`) gives the
  descending powers `pw = 2^{n-1-i}`;
* main loop `i < n`: `bit := [rem >= pw]`, `rem -= bit*pw`; if `bit = 0` (site not in `par`) call
  `copy(out, cur, qe = pw+N)`: `out[cur+i'] := out[i'] + qe` (`i' < cur`), `cur += cur`; this is
  `osxTab` (head recursion = `enumerateMaskSublists` order, site 0 most significant);
* `cmp`: single pass `i < cur`, `e := out[i]`, hit iff `N*kc <= e < N*kc+N` (`kc = min k (n+1)`),
  `st out[cnt] := e - N*kc`, `cnt += hit` (garbage write at `out+cnt <= out+i` is harmless).
`osx_final` below is the list correctness; remaining: the machine proofs (copy, cmp, main loop).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

set_option maxHeartbeats 100000
noncomputable section

/-- All sublists in the `enumerateMaskSublists` order (skip the head first). -/
def osxAll {S : Type} : List S → List (List S)
  | [] => [[]]
  | a :: l => osxAll l ++ (osxAll l).map (List.cons a)

theorem osx_cands_cons {S : Type} [DecidableEq S] (a : S) (l : List S) (d : ℕ) :
    maskCandidates (a :: l) (d+1) = maskCandidates l (d+1) ++ (maskCandidates l d).map (insert a) := by
  unfold maskCandidates
  show List.map List.toFinset (_ ++ List.map (List.cons a) _) = _
  simp [List.map_map, Function.comp_def, List.toFinset_cons]

theorem osx_cands_zero {S : Type} [DecidableEq S] (l : List S) : maskCandidates l 0 = [∅] := by
  cases l <;> rfl

theorem osx_cands_nil {S : Type} [DecidableEq S] (d : ℕ) : maskCandidates ([] : List S) (d+1) = [] := rfl

theorem osx_mem {S : Type} : ∀ (l : List S) (e : List S), e ∈ osxAll l → ∀ x ∈ e, x ∈ l
  | [], e, he, x, hx => by simp [osxAll] at he; subst he; simp at hx
  | a :: l, e, he, x, hx => by
      simp only [osxAll, List.mem_append, List.mem_map] at he
      rcases he with he | ⟨e', he', rfl⟩
      · exact List.mem_cons_of_mem _ (osx_mem l e he x hx)
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (osx_mem l e' he' x hx)

/-- The encoding of a sublist: mask plus `2^n` times its length. -/
def osxEnc (n : ℕ) (e : List (Fin n)) : ℕ := h2Q3Mask e.toFinset + 2^n*e.length

/-- The table the native code builds: prefix doubling over the sites, last site first. -/
def osxTab (n : ℕ) : List (Fin n) → List ℕ
  | [] => [0]
  | a :: l => osxTab n l ++ (osxTab n l).map (· + (2^a.val+2^n))

theorem osx_tab_eq (n : ℕ) : ∀ l : List (Fin n), l.Nodup → osxTab n l = (osxAll l).map (osxEnc n)
  | [], _ => by simp [osxTab, osxAll, osxEnc, h2Q3Mask]
  | a :: l, h => by
      have ih := osx_tab_eq n l (List.nodup_cons.mp h).2
      have ha : a ∉ l := (List.nodup_cons.mp h).1
      simp only [osxTab, osxAll, List.map_append, List.map_map, ih]
      congr 1
      refine List.map_congr_left fun e he => ?_
      have hae : a ∉ e := fun hh => ha (osx_mem l e he a hh)
      simp only [Function.comp, osxEnc, List.toFinset_cons, List.length_cons]
      rw [h2Q3Mask, h2Q3Mask, Finset.sum_insert (by simpa using hae)]
      ring

theorem osx_enc_lt (n : ℕ) (e : List (Fin n)) : h2Q3Mask e.toFinset < 2^n := h2q3s2a_mask_lt _

/-- The masks of `maskCandidates` from the table: the entries in `[2^n d, 2^n (d+1))`. -/
theorem osx_cands (n : ℕ) : ∀ (l : List (Fin n)) (d : ℕ), l.Nodup →
    (maskCandidates l d).map (fun s => h2Q3Mask s) =
      ((osxAll l).filter (fun e => e.length = d)).map (fun e => h2Q3Mask e.toFinset) := by
  intro l
  induction l with
  | nil =>
    intro d _
    cases d with
    | zero => simp [osx_cands_zero, osxAll]
    | succ d => simp [osx_cands_nil, osxAll]
  | cons a l ih =>
    intro d h
    have ha : a ∉ l := (List.nodup_cons.mp h).1
    have h2 := (List.nodup_cons.mp h).2
    cases d with
    | zero =>
      have := ih 0 h2
      rw [osx_cands_zero] at this ⊢
      simp only [osxAll, List.filter_append, List.filter_map, List.map_append, List.map_map]
      rw [← this]
      have : List.filter ((fun e => decide (e.length = 0)) ∘ List.cons a) (osxAll l) = [] := by
        rw [List.filter_eq_nil_iff]; intro e _; simp
      rw [this]; simp
    | succ d =>
      rw [osx_cands_cons, List.map_append, ih (d+1) h2]
      simp only [osxAll, List.filter_append, List.filter_map, List.map_append, List.map_map]
      congr 1
      have hf : List.filter ((fun e => decide (e.length = d+1)) ∘ List.cons a) (osxAll l) =
          List.filter (fun e => decide (e.length = d)) (osxAll l) := by
        refine List.filter_congr fun e _ => ?_
        simp
      rw [hf]
      have hC : ∀ s ∈ maskCandidates l d, h2Q3Mask (insert a s) = h2Q3Mask s + 2^a.val := by
        intro s hs
        have := (mem_maskCandidates l h2 d s).mp hs
        have hsub := (Finset.mem_powersetCard.mp this).1
        have has : a ∉ s := fun hh => ha (by simpa using hsub hh)
        simp only [h2Q3Mask]
        rw [Finset.sum_insert has]; ring
      have hF : ∀ e ∈ List.filter (fun e => decide (e.length = d)) (osxAll l),
          h2Q3Mask (a :: e).toFinset = h2Q3Mask e.toFinset + 2^a.val := by
        intro e he
        have hae : a ∉ e := fun hh => ha (osx_mem l e (List.mem_filter.mp he).1 a hh)
        simp only [h2Q3Mask, List.toFinset_cons]
        rw [Finset.sum_insert (by simpa using hae)]; ring
      have e1 : List.map ((fun s => h2Q3Mask s) ∘ insert a) (maskCandidates l d) =
          (List.map (fun s => h2Q3Mask s) (maskCandidates l d)).map (· + 2^a.val) := by
        rw [List.map_map]; exact List.map_congr_left fun s hs => hC s hs
      have e2 : List.map ((fun e => h2Q3Mask e.toFinset) ∘ List.cons a)
          (List.filter (fun e => decide (e.length = d)) (osxAll l)) =
          (List.map (fun e => h2Q3Mask e.toFinset)
            (List.filter (fun e => decide (e.length = d)) (osxAll l))).map (· + 2^a.val) := by
        rw [List.map_map]; exact List.map_congr_left fun s hs => hF s hs
      rw [e1, e2, ih d h2]

/-- **The `ssub` list.** The masks of `maskCandidates l d` are the table entries in
`[2^n d, 2^n d+2^n)`, shifted down. -/
theorem osx_final (n : ℕ) (l : List (Fin n)) (d : ℕ) (hl : l.Nodup) :
    (maskCandidates l d).map (fun s => h2Q3Mask s) =
      ((osxTab n l).filter (fun e => 2^n*d ≤ e ∧ e < 2^n*d+2^n)).map (· - 2^n*d) := by
  rw [osx_cands n l d hl, osx_tab_eq n l hl, List.filter_map, List.map_map]
  have hf : List.filter (fun e => decide (e.length = d)) (osxAll l) =
      List.filter ((fun e => decide (2^n*d ≤ e ∧ e < 2^n*d+2^n)) ∘ osxEnc n) (osxAll l) := by
    refine List.filter_congr fun e _ => ?_
    have := osx_enc_lt n e
    show decide _ = decide (2^n*d ≤ osxEnc n e ∧ osxEnc n e < 2^n*d+2^n)
    rw [decide_eq_decide]
    unfold osxEnc
    constructor
    · intro h; subst h; constructor <;> nlinarith
    · rintro ⟨h1, h2⟩
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have : e.length + 1 ≤ d := h
        nlinarith
      · have : d + 1 ≤ e.length := h
        nlinarith
  rw [← hf]
  refine List.map_congr_left fun e he => ?_
  have := (List.mem_filter.mp he).2
  have hd : e.length = d := of_decide_eq_true this
  show h2Q3Mask e.toFinset = osxEnc n e - 2^n*d
  unfold osxEnc
  rw [hd]
  omega

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aBandTopRoom` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `bTop`, the work area fits
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

theorem h2q3k1at_pows (M k : ℕ) :
    2^M ≤ 2^(M+k) ∧ 4^(M+k) ≤ 8^(M+k) ∧ 2^(M+k)*2^(M+k) ≤ 8^(M+k) ∧
    2^(M+k)*4^(M+k) = 8^(M+k) ∧ 2^(M+k) ≤ 8^(M+k) ∧ 4^M ≤ 4^(M+k) ∧ 1 ≤ 2^(M+k) := by
  have e4 : (4:ℕ)^(M+k) = 2^(M+k)*2^(M+k) := by rw [← mul_pow]; norm_num
  have e8 : (8:ℕ)^(M+k) = 2^(M+k)*4^(M+k) := by rw [← mul_pow]; norm_num
  have h1 : 1 ≤ 2^(M+k) := Nat.one_le_two_pow
  refine ⟨Nat.pow_le_pow_right (by norm_num) (by omega), Nat.pow_le_pow_left (by norm_num) _, ?_, e8.symm,
    ?_, Nat.pow_le_pow_right (by norm_num) (by omega), h1⟩
  · rw [← e4, e8]; nlinarith [Nat.zero_le (4^(M+k))]
  · rw [e8, e4]; nlinarith [Nat.zero_le (2^(M+k)*2^(M+k))]

/-- The driver's work area fits in the octx frame. -/
theorem h2q3k1at_room (oc M k cnt : ℕ) (hc : 8^(M+k) ≤ cnt) :
    h2q3k1atEnd (h2q3k1aWk oc (2*(M+k)) cnt) (M+k) M ≤
      oc+(64*(cnt+1)*(2*(M+k)+8)^2+4096*(2*(M+k)+8)^2) := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := h2q3k1at_pows M k
  unfold h2q3k1atEnd h2q3k1atScrP h2q3k1atGateP h2q3k1atSrcP h2q3k1atCatP h2q3k1a2CatLen
    h2q3k1atSrcMax h2q3k1atGateMax h2q3k1aWk h2q3k1aTab h2q3k1aTb h2q3k1aLc planPairC
  have hT : 64 ≤ (2*(M+k)+8)^2 := by
    have := Nat.pow_le_pow_left (by omega : 8 ≤ 2*(M+k)+8) 2
    simpa using this
  have hL : (M+k)+2 ≤ (2*(M+k)+8)^2 := by nlinarith
  have hS : (2*(M+k))*(2*(M+k)) ≤ (2*(M+k)+8)^2 := by nlinarith
  have hML : M ≤ M+k := by omega
  generalize (2*(M+k)+8)^2 = T at *
  generalize 8^(M+k) = X at *
  generalize 4^(M+k) = Y at *
  generalize 2^(M+k) = Z at *
  generalize 2^M = W at *
  generalize 4^M = V at *
  generalize M+k = L at *
  have hcT : cnt*64 ≤ cnt*T := Nat.mul_le_mul_left _ hT
  have hLT : 332*(L+2) ≤ 332*T := by omega
  norm_num
  nlinarith [Nat.zero_le (cnt*T), Nat.zero_le (T*T), Nat.mul_le_mul_left 3 hML]

theorem h2q3k1at_srcLen_le (M k B : ℕ) (hB : B ≤ 2^(M+k)) :
    h2q3k1a2SrcLen M k B ≤ h2q3k1atSrcMax (M+k) := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := h2q3k1at_pows M k
  unfold h2q3k1a2SrcLen h2q3k1atSrcMax
  have := Nat.mul_le_mul_right (4^(M+k)) hB
  omega

theorem h2q3k1at_gateLen_le (L B pairC : ℕ) (hB : B ≤ 2^L) (hp : pairC ≤ planPairC) :
    h2q3k1a2GateLen L B pairC ≤ h2q3k1atGateMax L := by
  unfold h2q3k1a2GateLen h2q3k1atGateMax
  have h1 := Nat.mul_le_mul_right (2^L) hB
  have h2 := Nat.mul_le_mul_right (L+2) (Nat.add_le_add_right hp 8)
  omega

theorem h2q3k1at_sorted_le (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) :
    (h2q3k1a2Sorted (mid x hp) (outer x hp)).length ≤ 2^(mid x hp+outer x hp) := by
  rw [h2q3k1ab_sorted_len]; exact l2wbv_pcB_le x hp

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aBandTopRunCode` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: the driver `bTop` (code)

Locals `0 r₀, 1 z, 2 side, 3 oc`, then `4 M, 5 L, 6 k, 7 S, 8 S+8, 9 (S+8)², 10 lc, 11 cnt, 12 tb,
13 pw, 14 rw, 15 r₁, 16 ctx, 17 fb, 18 R, 19 lp, 20 rpp, 21 b, 22 i, 23 j, 24 s, 25 t, 26 slab,
27 bandNo, 28 ti, 29 L+1, 30 two`, after the powers `31 2^L, 32 cat, 33 g, 34 4^L, 35 SrcMax,
36 gt, 37 GateMax, 38 scr, 39 lc+L², 40 cat+1, 41 rk, 42 g+3`, after the catalog `43 B` (a single load); `50` is the
result register of the calls.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

noncomputable section

/-- Block A: sizes, the plan chain, the shift pair and the shift ranks. -/
def h2q3k1atrA (b : ℕ) : List Sm :=
  [.ld 4 (v 0 +' k 7), .call (b+1) [v 4] 5, .set 6 (v 5 -' v 4), .set 7 (v 5 +' v 5),
   .set 8 (v 7 +' k 8), .set 9 (v 8 *' v 8), .set 10 (v 3 +' k 16 *' v 9), .ld 11 (v 0 +' k 6),
   .set 12 (v 10 +' v 7 *' v 7 +' v 11), .set 13 (v 12 +' v 11 +' v 11),
   .ld 14 (v 0 +' k 1), .ld 15 (v 14 +' k 1), .ld 16 (v 15 +' k 1), .ld 17 (v 16 +' k 12),
   .ld 18 (v 17 +' k 1), .ld 19 (v 17 +' k 2), .ld 20 (v 17 +' k 3), .ld 21 (v 3 +' k 7),
   .call (b+2) [v 21, v 18, v 4] 22, .set 23 (v 21 -' v 22 *' v 18),
   .ld 24 (v 19 +' v 22), .ld 25 (v 20 +' v 23), .ld 26 (v 3 +' k 5), .ld 27 (v 3 +' k 6),
   .set 28 (v 22), .cset (.eq (v 2) (k 1)) 28 (v 23), .set 29 (v 5 +' k 1), .set 30 (k 2)]

/-- Block B: the addresses of the work area (after the powers are written). -/
def h2q3k1atrB : List Sm :=
  [.ld 31 (v 13 +' v 5), .set 32 (v 13 +' v 29), .set 33 (v 32 +' k 1 +' v 31 +' v 31),
   .set 34 (v 31 *' v 31), .set 35 (k 3 +' k 2 *' (v 31 *' v 34) +' k 8 *' v 34 +' k 64),
   .set 36 (v 33 +' v 35), .set 37 (v 34 +' v 31 +' k 332 *' (v 5 +' k 2) +' k 64),
   .set 38 (v 36 +' v 37), .set 39 (v 10 +' v 5 *' v 5), .set 40 (v 32 +' k 1),
   .set 41 (v 40 +' v 31), .set 42 (v 33 +' k 3)]

def h2q3k1atrBody (b e a1 a2 a3 a4 : ℕ) : Stmt :=
  smStmt (h2q3k1atrA b) ;;
  (.call (b+3) ([13, 29, 30].map v) 50 ;;
  (.set 50 (k 0) ;; (smStmt h2q3k1atrB ;;
  (.call a1 ([4, 6, 39, 13, 32].map v) 50 ;;
  (.set 43 (M (v 32)) ;;
  (.call a4 ([0, 2, 28, 10, 40, 36].map v) 50 ;;
  (.call a2 ([0, 2, 26, 27, 43, 33].map v) 50 ;;
  (.call a3 ([4, 6, 43, 42].map v) 50 ;;
  (.call e ([4, 6, 12, 41, 42, 36, 24, 25, 13, 38, 2].map v) 50 ;; .skip)))))))))

/-- The library at `b`: the driver, `ceil`, `div`, `pow`, then `cells`'s library. -/
def h2q3k1atrLib (b e a1 a2 a3 a4 : ℕ) (X : Program) : Program :=
  [h2q3k1atrBody b e a1 a2 a3 a4, pcCeilBody, h2q3sDivBody, powTableBody] ++ X

theorem h2q3k1atrLib_installed {P : Program} {b e a1 a2 a3 a4 : ℕ} {X : Program}
    (h : Installed P b (h2q3k1atrLib b e a1 a2 a3 a4 X)) :
    P[b]? = some (h2q3k1atrBody b e a1 a2 a3 a4) ∧ P[b+1]? = some pcCeilBody ∧
    P[b+2]? = some h2q3sDivBody ∧ P[b+3]? = some powTableBody ∧ Installed P (b+4) X := by
  have h' := h2Q3K_installed_append h
  obtain ⟨h1, h2⟩ := h'
  have g : ∀ i < 4, P[b+i]? = ([h2q3k1atrBody b e a1 a2 a3 a4, pcCeilBody, h2q3sDivBody,
      powTableBody] : Program)[i]? := fun i hi => h1 i hi
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using g 0 (by norm_num)
  · simpa using g 1 (by norm_num)
  · simpa using g 2 (by norm_num)
  · simpa using g 3 (by norm_num)
  · simpa using h2

/-- The oracles of the register calls (`ceil`, `div`). -/
def h2q3k1atrE (b : ℕ) : SmEnv where
  O p vals _ := if p = b+1 then h2q3k1ltCeil (vals.getD 0 0) else vals.getD 0 0 / vals.getD 1 0
  Mf _ _ μ := μ
  Rf _ _ r := r
  Tc p vals := if p = b+1 then 10*h2q3k1ltCeil (vals.getD 0 0)+20 else 40*(vals.getD 2 0+1)

theorem h2q3k1atrE_O (b p : ℕ) (vals : List ℕ) (μ : ℕ → ℤ) :
    (h2q3k1atrE b).O p vals μ = if p = b+1 then h2q3k1ltCeil (vals.getD 0 0) else
      vals.getD 0 0 / vals.getD 1 0 := rfl
theorem h2q3k1atrE_Mf (b p : ℕ) (vals : List ℕ) (μ : ℕ → ℤ) : (h2q3k1atrE b).Mf p vals μ = μ := rfl
theorem h2q3k1atrE_Rf (b p : ℕ) (vals : List ℕ) (r : Set ℤ) : (h2q3k1atrE b).Rf p vals r = r := rfl
theorem h2q3k1atrE_Tc (b p : ℕ) (vals : List ℕ) :
    (h2q3k1atrE b).Tc p vals = if p = b+1 then 10*h2q3k1ltCeil (vals.getD 0 0)+20 else
      40*(vals.getD 2 0+1) := rfl

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aBandTopRunRegs` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: the driver `bTop` (registers after the blocks)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

noncomputable section

/-- The facts of the memory read by block A. -/
structure H2Q3K1atrRd (μ : ℕ → ℤ) (r₀ oc M cnt rw r1 ctx fb R lp rpp bb s t slab bn : ℕ) : Prop where
  hM : μ (r₀+7) = (M : ℤ)
  hc : μ (r₀+6) = (cnt : ℤ)
  h14 : μ (r₀+1) = (rw : ℤ)
  h15 : μ (rw+1) = (r1 : ℤ)
  h16 : μ (r1+1) = (ctx : ℤ)
  h17 : μ (ctx+12) = (fb : ℤ)
  h18 : μ (fb+1) = (R : ℤ)
  h19 : μ (fb+2) = (lp : ℤ)
  h20 : μ (fb+3) = (rpp : ℤ)
  h21 : μ (oc+7) = (bb : ℤ)
  h24 : μ (lp+bb/R) = (s : ℤ)
  h25 : μ (rpp+(bb-bb/R*R)) = (t : ℤ)
  h26 : μ (oc+5) = (slab : ℤ)
  h27 : μ (oc+6) = (bn : ℤ)

/-- The registers after block A. -/
theorem h2q3k1atr_A_run (b r₀ z side oc M cnt rw r1 ctx fb R lp rpp bb s t slab bn : ℕ)
    (μ : ℕ → ℤ) (r : Set ℤ) (hR : H2Q3K1atrRd μ r₀ oc M cnt rw r1 ctx fb R lp rpp bb s t slab bn) :
    let L := h2q3k1ltCeil M
    let s0 := smRun (h2q3k1atrE b) (h2q3k1atrA b) (m3init [r₀, z, side, oc] μ r)
    s0.ρ 0 = r₀ ∧ s0.ρ 2 = side ∧ s0.ρ 3 = oc ∧ s0.ρ 4 = M ∧ s0.ρ 5 = L ∧ s0.ρ 6 = L-M ∧
    s0.ρ 7 = L+L ∧ s0.ρ 8 = L+L+8 ∧ s0.ρ 9 = (L+L+8)*(L+L+8) ∧
    s0.ρ 10 = oc+16*((L+L+8)*(L+L+8)) ∧ s0.ρ 11 = cnt ∧
    s0.ρ 12 = oc+16*((L+L+8)*(L+L+8))+(L+L)*(L+L)+cnt ∧
    s0.ρ 13 = oc+16*((L+L+8)*(L+L+8))+(L+L)*(L+L)+cnt+cnt+cnt ∧
    s0.ρ 14 = rw ∧ s0.ρ 15 = r1 ∧ s0.ρ 16 = ctx ∧ s0.ρ 17 = fb ∧ s0.ρ 18 = R ∧ s0.ρ 19 = lp ∧
    s0.ρ 20 = rpp ∧ s0.ρ 21 = bb ∧ s0.ρ 22 = bb/R ∧ s0.ρ 23 = bb-bb/R*R ∧ s0.ρ 24 = s ∧
    s0.ρ 25 = t ∧ s0.ρ 26 = slab ∧ s0.ρ 27 = bn ∧
    s0.ρ 28 = (if side = 1 then bb-bb/R*R else bb/R) ∧ s0.ρ 29 = L+1 ∧ s0.ρ 30 = 2 ∧
    s0.ρ 50 = 0 ∧ s0.μ = μ ∧ s0.r = r := by
  intro L s0
  obtain ⟨hM, hc, h14, h15, h16, h17, h18, h19, h20, h21, h24, h25, h26, h27⟩ := hR
  by_cases hs1 : side = 1 <;>
  simp [hs1, s0, L, h2q3k1atrA, smRun, Sm.step, slEv, m3init, h2q3k1atrE_O, h2q3k1atrE_Mf,
    h2q3k1atrE_Rf, hM, hc, h14, h15, h16, h17, h18, h19, h20, h21, h24, h25, h26, h27,
    Function.update_apply, Cn.b]

theorem h2q3k1atr_pw4 (L : ℕ) : 2^L*2^L = 4^L := by
  rw [← mul_pow]; norm_num

/-- The registers after block B. -/
theorem h2q3k1atr_B_run (b : ℕ) (s : SlSt) (L pw lc : ℕ) (h5 : s.ρ 5 = L) (h13 : s.ρ 13 = pw)
    (h29 : s.ρ 29 = L+1) (h10 : s.ρ 10 = lc) (P : ℕ) (hP : P = 2^L) (hμ : s.μ (pw+L) = (P : ℤ)) :
    let s1 := smRun (h2q3k1atrE b) h2q3k1atrB s
    (∀ x, x < 31 → s1.ρ x = s.ρ x) ∧ s1.ρ 31 = 2^L ∧ s1.ρ 32 = h2q3k1atCatP pw L ∧
    s1.ρ 33 = h2q3k1atSrcP pw L ∧ s1.ρ 34 = 4^L ∧ s1.ρ 35 = h2q3k1atSrcMax L ∧
    s1.ρ 36 = h2q3k1atGateP pw L ∧ s1.ρ 37 = h2q3k1atGateMax L ∧ s1.ρ 38 = h2q3k1atScrP pw L ∧
    s1.ρ 39 = lc+L*L ∧ s1.ρ 40 = h2q3k1atCatP pw L+1 ∧
    s1.ρ 41 = h2q3k1atCatP pw L+1+2^L ∧ s1.ρ 42 = h2q3k1atSrcP pw L+3 ∧
    s1.μ = s.μ ∧ s1.r = s.r := by
  intro s1
  have e4 := h2q3k1atr_pw4 L
  refine ⟨fun x hx => ?_, ?_⟩
  · refine smRun_ρ_ne _ _ _ (fun a ha => ?_)
    simp only [h2q3k1atrB, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Sm.dest] <;> omega
  · simp [s1, h2q3k1atrB, smRun, Sm.step, slEv, h5, h13, h29, h10, hμ, h2q3k1atrE_Mf, h2q3k1atrE_Rf,
      h2q3k1atCatP, h2q3k1atSrcP, h2q3k1atGateP, h2q3k1atScrP, h2q3k1atSrcMax, h2q3k1atGateMax,
      h2q3k1a2CatLen, Function.update_apply, ← e4, planPairC]
    subst hP
    and_intros <;> first | exact True.intro | ring


end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aBandTopRunEnv` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: the driver `bTop` (the environment of the run)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

noncomputable section

/-- The fixed hypotheses of the run. -/
structure H2Q3K1atEnv (Q : H2MDictReq) (ps : PlanStage) (lim : Limits) (P : Program) (d : ℕ)
    (A : H2Q3K1a2Addr) (c0 c1 c2 c3 c4 e : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem₀ mem : ℕ → ℤ) (live₀ live : Set ℤ)
    (o : H2Q3KObj x hp) (z : Fin (h2QReqs x hp)) (right : Bool) (oc : ℕ) : Prop where
  pre : H2Q3K1a2Pre Q ps lim hn source plan b hb mem₀ mem live₀ live o oc
  dep : d+20 ≤ lim.depth
  hpc : ps.pairC ≤ planPairC
  loc : H2Q3K1aLocAt mem live (mid x hp) (outer x hp) (h2q3k1aLc oc (h2QSites x hp))
  key : H2Q3K1aKeyAt mem live oc (h2q3k1aSlab z) (h2q3k1aBandNo hn source z right) b
  pow : P[A.top+3]? = some powTableBody
  cat : H2Q3K1a2CatSpec c1 A P
  src : H2Q3K1a2SrcSpec Q ps c2 A P
  fwht : H2Q3K1a2FwhtSpec c3 A P
  gate : H2Q3K1a2GateSpec Q ps c4 A P
  cells : H2Q3K1atCellsSpec c0 e P
  slabW : ((h2q3k1aSlab z : ℕ) : ℤ) ≤ lim.word
  bnW : ((h2q3k1aBandNo hn source z right : ℕ) : ℤ) ≤ lim.word

section Env

variable {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {P : Program} {d : ℕ}
  {A : H2Q3K1a2Addr} {c0 c1 c2 c3 c4 e : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem₀ mem : ℕ → ℤ} {live₀ live : Set ℤ}
  {o : H2Q3KObj x hp} {z : Fin (h2QReqs x hp)} {right : Bool} {oc : ℕ}
  (hE : H2Q3K1atEnv Q ps lim P d A c0 c1 c2 c3 c4 e hn source plan b hb mem₀ mem live₀ live o z
    right oc)
include hE

theorem H2Q3K1atEnv.std : Std lim := hE.pre.2.1

theorem H2Q3K1atEnv.cnt : 12^(mid x hp+outer x hp) ≤ o.D.count := h2Q3KT_twelve_le_done hE.pre.1

theorem H2Q3K1atEnv.sites : h2QSites x hp = 2*(mid x hp+outer x hp) := by
  obtain ⟨-, hpn, hsp⟩ := h2q3kw_of_rec hE.pre.1
  simp only [h2QSites]; omega

theorem H2Q3K1atEnv.word : ((2^(20*(mid x hp+outer x hp)+16) : ℕ) : ℤ) ≤ lim.word := by
  obtain ⟨-, hpn, hsp⟩ := h2q3kw_of_rec hE.pre.1
  have h1 := h2q3km_pow_le_W x hp hpn hsp 10 16 (by norm_num) (by norm_num)
  have e : 10*h2QSites x hp+16 = 20*(mid x hp+outer x hp)+16 := by rw [hE.sites]; ring
  rw [e] at h1
  exact le_trans (by exact_mod_cast h1) hE.pre.2.2.2.2.1

theorem H2Q3K1atEnv.space : oc+h2Q3KColWs o.D ≤ lim.space := hE.pre.2.2.2.1

theorem H2Q3K1atEnv.below : ∀ y < oc, mem y = mem₀ y := hE.pre.2.2.2.2.2.1

theorem H2Q3K1atEnv.sub0 : live₀ ⊆ live := hE.pre.2.2.2.2.2.2

end Env

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aBandTopRunInv` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: the driver `bTop` (the invariants between the calls)

After the powers, the catalog, the gate table, the source table and its transform: the memory `m`
agrees with the original outside the work area `[w, E)`, and the tables written so far are intact.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

noncomputable section

/-- After the powers. -/
structure H2Q3K1atI1 (mem m : ℕ → ℤ) (live : Set ℤ) (r : Set ℤ) (w E L : ℕ) : Prop where
  ag : ∀ y, (y < w ∨ E ≤ y) → m y = mem y
  sub : live ⊆ r
  seg : Seg m w (powList 2 (L+1))
  dn : oracleLightDenseSpan r (w : ℤ) ((L+1 : ℕ) : ℤ)

/-- After the catalog. -/
structure H2Q3K1atI2 (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (mem m : ℕ → ℤ)
    (live : Set ℤ) (r : Set ℤ) (w E : ℕ) : Prop where
  base : H2Q3K1atI1 mem m live r w E (mid x hp+outer x hp)
  cat : H2Q3K1a2CatAt m r (mid x hp) (outer x hp) (h2q3k1atCatP w (mid x hp+outer x hp))

/-- The gate table at `gt`. -/
def H2Q3K1atGateAt {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (plan : Plan x hp) (right : Bool)
    (ti : ℕ) (m : ℕ → ℤ) (r : Set ℤ) (gt : ℕ) : Prop :=
  (∀ Q ∈ selectorPhysicalGoodCatalog (mid x hp) (outer x hp), ∀ ρ,
    (h2q3k1a2Sorted (mid x hp) (outer x hp))[ρ]? = some (h2q3k1aMask Q.1) →
    ∀ h : Fin (mid x hp) → Bool,
      m (gt+ρ*2^mid x hp+h2q3k1aBits h) =
        if h2q3k1a2Gate (APSP.PriceCertificate.deterministicBinaryLocatorMatrices (mid x hp)
            (outer x hp) Finset.univ).1 plan.regions plan.sites
            (if right then plan.capR else plan.capL)
            (if right then plan.shiftsR else plan.shiftsL) ti Q h
        then 1 else 0) ∧
  oracleLightDenseSpan r gt ((h2q3k1a2Sorted (mid x hp) (outer x hp)).length*2^mid x hp)

/-- After the gate table. -/
structure H2Q3K1atI3 (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (plan : Plan x hp) (right : Bool)
    (ti : ℕ) (mem m : ℕ → ℤ) (live : Set ℤ) (r : Set ℤ) (w E : ℕ) : Prop where
  base : H2Q3K1atI2 x hp mem m live r w E
  gate : H2Q3K1atGateAt plan right ti m r (h2q3k1atGateP w (mid x hp+outer x hp))

/-- After the source table (`ν` is the table: the source, then its transform). -/
structure H2Q3K1atI4 (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (plan : Plan x hp) (right : Bool)
    (ti : ℕ) (mem m : ℕ → ℤ) (live : Set ℤ) (r : Set ℤ) (w E : ℕ)
    (v : WalshBandTransform ℤ (mid x hp) (outer x hp)) (bd : ℕ) : Prop where
  base : H2Q3K1atI3 x hp plan right ti mem m live r w E
  src : H2Q3K1a2RTabAt m r (mid x hp) (outer x hp)
    (h2q3k1a2Sorted (mid x hp) (outer x hp)).length v bd
    (h2q3k1atSrcP w (mid x hp+outer x hp)+3)

/-! ## Transfers across a helper's frame -/

theorem h2q3k1atr_ag {mem m m' : ℕ → ℤ} {w E o n : ℕ}
    (hag : ∀ y, (y < w ∨ E ≤ y) → m y = mem y) (hf : ∀ y, Outside o n y → m' y = m y)
    (h1 : w ≤ o) (h2 : o+n ≤ E) : ∀ y, (y < w ∨ E ≤ y) → m' y = mem y := by
  intro y hy
  rw [hf y (by rcases hy with hy | hy <;> [left; right] <;> omega), hag y hy]

theorem h2q3k1atr_seg {m m' : ℕ → ℤ} {a o n : ℕ} {l : List ℤ} (hs : Seg m a l)
    (hf : ∀ y, Outside o n y → m' y = m y) (h1 : a+l.length ≤ o) : Seg m' a l := by
  intro i hi
  rw [hf (a+i) (by left; omega)]
  exact hs i hi

theorem h2q3k1atr_dn {r r' : Set ℤ} {a n : ℤ} (h : oracleLightDenseSpan r a n) (hr : r ⊆ r') :
    oracleLightDenseSpan r' a n := fun i h0 h1 => hr (h i h0 h1)

theorem h2q3k1atr_cat {m m' : ℕ → ℤ} {r r' : Set ℤ} {M k out o : ℕ}
    (hc : H2Q3K1a2CatAt m r M k out) (hr : r ⊆ r') (hf : ∀ y, y < o → m' y = m y)
    (h1 : out+h2q3k1a2CatLen (M+k) ≤ o) (hl : (h2q3k1a2Sorted M k).length ≤ 2^(M+k)) :
    H2Q3K1a2CatAt m' r' M k out := by
  obtain ⟨c1, c2, c3, c4⟩ := hc
  unfold h2q3k1a2CatLen at h1
  refine ⟨?_, fun ρ hρ => ?_, fun j hj => ?_, h2q3k1atr_dn c4 hr⟩
  · rw [hf out (by omega), c1]
  · rw [hf _ (by omega), c2 ρ hρ]
  · rw [hf _ (by omega), c3 j hj]

theorem h2q3k1atr_gate {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {plan : Plan x hp} {right : Bool}
    {ti : ℕ} {m m' : ℕ → ℤ} {r r' : Set ℤ} {gt o n : ℕ} (hg : H2Q3K1atGateAt plan right ti m r gt)
    (hr : r ⊆ r') (hf : ∀ y, Outside o n y → m' y = m y) (h1 : o+n ≤ gt) :
    H2Q3K1atGateAt plan right ti m' r' gt := by
  refine ⟨fun Q hQ ρ hρ h => ?_, h2q3k1atr_dn hg.2 hr⟩
  rw [hf _ (by right; omega)]
  exact hg.1 Q hQ ρ hρ h

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aBandTopRunLay` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: the driver `bTop` (the layout numbers)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

noncomputable section

theorem h2q3k1atr_pow_len (L : ℕ) : (powList 2 L).length = L := by simp [powList]

theorem h2q3k1atr_idx_lt {i n j L : ℕ} (hi : i < n) (hj : j < L) : i*L+j < n*L := by
  have : (i+1)*L ≤ n*L := Nat.mul_le_mul_right _ hi
  nlinarith

theorem h2q3k1atr_fwht_word (M k B : ℕ) (hB : B ≤ 2^(M+k)) :
    2^k*(B*4^(M+k)+1) ≤ 2^(20*(M+k)+16) := by
  have h1 : B*4^(M+k) ≤ 2^(M+k)*4^(M+k) := Nat.mul_le_mul_right _ hB
  have e : 2^(M+k)*4^(M+k) = 2^(3*(M+k)) := by
    rw [pow_mul, ← mul_pow]; norm_num [pow_succ]
  have h2 : 1 ≤ 2^(3*(M+k)) := Nat.one_le_two_pow
  have h3 : B*4^(M+k)+1 ≤ 2^(3*(M+k)+1) := by rw [pow_succ]; omega
  have h4 : 2^k*2^(3*(M+k)+1) ≤ 2^(20*(M+k)+16) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  exact le_trans (Nat.mul_le_mul_left _ h3) h4

/-- The facts on the layout numbers (`L = M+k`). -/
theorem h2q3k1atr_lay (oc M k cnt L : ℕ) (hL : L = M+k) (hc : 8^(M+k) ≤ cnt) :
    oc ≤ h2q3k1aLc oc (2*L) ∧
    h2q3k1aLc oc (2*L)+L*L+2^L ≤ h2q3k1aTb oc (2*L) cnt ∧
    h2q3k1aTb oc (2*L) cnt+8^L ≤ h2q3k1aWk oc (2*L) cnt ∧
    h2q3k1aTb oc (2*L) cnt+cnt ≤ h2q3k1aWk oc (2*L) cnt ∧
    h2q3k1aWk oc (2*L) cnt+(L+1) = h2q3k1atCatP (h2q3k1aWk oc (2*L) cnt) L ∧
    h2q3k1atCatP (h2q3k1aWk oc (2*L) cnt) L+h2q3k1a2CatLen L =
      h2q3k1atSrcP (h2q3k1aWk oc (2*L) cnt) L ∧
    h2q3k1atSrcP (h2q3k1aWk oc (2*L) cnt) L+h2q3k1atSrcMax L =
      h2q3k1atGateP (h2q3k1aWk oc (2*L) cnt) L ∧
    h2q3k1atGateP (h2q3k1aWk oc (2*L) cnt) L+h2q3k1atGateMax L =
      h2q3k1atScrP (h2q3k1aWk oc (2*L) cnt) L ∧
    h2q3k1atScrP (h2q3k1aWk oc (2*L) cnt) L+2*(2^M+3*M) =
      h2q3k1atEnd (h2q3k1aWk oc (2*L) cnt) L M ∧
    h2q3k1atEnd (h2q3k1aWk oc (2*L) cnt) L M ≤
      oc+(64*(cnt+1)*(2*L+8)^2+4096*(2*L+8)^2) := by
  subst hL
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := h2q3k1at_pows M k
  have h8 : 2^(M+k) ≤ 8^(M+k) := p5
  have hLL : (M+k)*(M+k) ≤ (2*(M+k))*(2*(M+k)) := by nlinarith
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, h2q3k1at_room oc M k cnt hc⟩
  · unfold h2q3k1aLc; exact Nat.le_add_right _ _
  · unfold h2q3k1aTb; omega
  · unfold h2q3k1aWk h2q3k1aTab; omega
  · unfold h2q3k1aWk h2q3k1aTab; omega

section Env

variable {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {P : Program} {d : ℕ}
  {A : H2Q3K1a2Addr} {c0 c1 c2 c3 c4 e : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem₀ mem : ℕ → ℤ} {live₀ live : Set ℤ}
  {o : H2Q3KObj x hp} {z : Fin (h2QReqs x hp)} {right : Bool} {oc : ℕ}
  (hE : H2Q3K1atEnv Q ps lim P d A c0 c1 c2 c3 c4 e hn source plan b hb mem₀ mem live₀ live o z
    right oc)
include hE

/-- The work area of the driver. -/
abbrev h2q3k1atrW (o : H2Q3KObj x hp) (oc : ℕ) : ℕ :=
  h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count

theorem H2Q3K1atEnv.lay : oc ≤ h2q3k1aLc oc (2*(mid x hp+outer x hp)) ∧
    h2q3k1aLc oc (2*(mid x hp+outer x hp))+(mid x hp+outer x hp)*(mid x hp+outer x hp)+
      2^(mid x hp+outer x hp) ≤ h2q3k1aTb oc (2*(mid x hp+outer x hp)) o.D.count ∧
    h2q3k1aTb oc (2*(mid x hp+outer x hp)) o.D.count+8^(mid x hp+outer x hp) ≤ h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count ∧
    h2q3k1aTb oc (2*(mid x hp+outer x hp)) o.D.count+o.D.count ≤ h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count ∧
    h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count+(mid x hp+outer x hp+1) = h2q3k1atCatP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp) ∧
    h2q3k1atCatP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp)+h2q3k1a2CatLen (mid x hp+outer x hp) =
      h2q3k1atSrcP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp) ∧
    h2q3k1atSrcP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp)+h2q3k1atSrcMax (mid x hp+outer x hp) =
      h2q3k1atGateP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp) ∧
    h2q3k1atGateP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp)+h2q3k1atGateMax (mid x hp+outer x hp) =
      h2q3k1atScrP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp) ∧
    h2q3k1atScrP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp)+2*(2^mid x hp+3*mid x hp) =
      h2q3k1atEnd (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp) (mid x hp) ∧
    h2q3k1atEnd (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp) (mid x hp) ≤ oc+h2Q3KColWs o.D ∧
    h2q3k1atEnd (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp) (mid x hp) ≤ lim.space := by
  have h8 : 8^(mid x hp+outer x hp) ≤ o.D.count :=
    le_trans (Nat.pow_le_pow_left (by norm_num) _) hE.cnt
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10⟩ :=
    h2q3k1atr_lay oc (mid x hp) (outer x hp) o.D.count _ rfl h8
  have hCW : h2Q3KColWs o.D = 64*(o.D.count+1)*(mid x hp+outer x hp+(mid x hp+outer x hp)+8)^2+
      4096*(mid x hp+outer x hp+(mid x hp+outer x hp)+8)^2 := rfl
  have e2 : 2*(mid x hp+outer x hp)+8 = mid x hp+outer x hp+(mid x hp+outer x hp)+8 := by omega
  rw [e2] at l10
  refine ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, ?_, ?_⟩
  · rw [hCW]; exact l10
  · have := hE.space
    rw [hCW] at this
    exact le_trans l10 this

theorem H2Q3K1atEnv.bnd : mid x hp ≤ lim.space ∧ outer x hp ≤ lim.space ∧
    h2q3k1aTb oc (2*(mid x hp+outer x hp)) o.D.count ≤ lim.space ∧
    h2q3k1aLc oc (2*(mid x hp+outer x hp)) ≤ lim.space ∧
    h2q3k1aLc oc (2*(mid x hp+outer x hp))+(mid x hp+outer x hp)*(mid x hp+outer x hp) ≤ lim.space ∧
    h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count ≤ lim.space ∧ mid x hp+outer x hp+1 ≤ lim.space ∧
    h2q3k1atCatP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp) ≤ lim.space ∧
    h2q3k1atCatP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp)+1 ≤ lim.space ∧
    h2q3k1atCatP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp)+1+2^(mid x hp+outer x hp) ≤ lim.space ∧
    h2q3k1atSrcP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp) ≤ lim.space ∧
    h2q3k1atSrcP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp)+3 ≤ lim.space ∧
    h2q3k1atGateP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp) ≤ lim.space ∧
    h2q3k1atScrP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp) ≤ lim.space ∧
    2^mid x hp ≤ lim.space ∧ o.r₀ ≤ lim.space ∧ oc ≤ lim.space := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11⟩ := hE.lay
  have hL : mid x hp+outer x hp < 2^(mid x hp+outer x hp) := Nat.lt_two_pow_self
  have hM : 2^mid x hp ≤ 2^(mid x hp+outer x hp) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hr0 : o.r₀+10 ≤ oc := by
    obtain ⟨F⟩ := h2q3k1ag_facts hE.pre
    exact F.b9.1
  unfold h2q3k1a2CatLen at l6
  unfold h2q3k1atSrcMax at l7
  unfold h2q3k1atGateMax at l8
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem H2Q3K1atEnv.tiW : (if right then (finProdFinEquiv.symm ⟨b,hb⟩).2.val else
    (finProdFinEquiv.symm ⟨b,hb⟩).1.val) ≤ lim.space := by
  obtain ⟨F, -, -⟩ := h2q3k1atr_facts hE.pre
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, b15, -, -⟩ := hE.bnd
  have h1 := F.b10.1
  have h2 := F.b10.2
  have := (finProdFinEquiv.symm ⟨b,hb⟩).1.isLt
  have := (finProdFinEquiv.symm ⟨b,hb⟩).2.isLt
  cases right <;> simp only [Bool.false_eq_true, ite_true, ite_false, if_true, if_false] <;> omega

theorem H2Q3K1atEnv.loc' : H2Q3K1aLocAt mem live (mid x hp) (outer x hp)
    (h2q3k1aLc oc (2*(mid x hp+outer x hp))) := by
  have := hE.loc
  rwa [hE.sites] at this

theorem H2Q3K1atEnv.pre2 {m : ℕ → ℤ} {r : Set ℤ} {w E : ℕ} (hag : ∀ y, (y < w ∨ E ≤ y) → m y = mem y)
    (hsub : live ⊆ r) (hoc : oc ≤ w) : H2Q3K1a2Pre Q ps lim hn source plan b hb mem₀ m live₀ r o oc := by
  obtain ⟨h1, h2, h3, h4, h5, -, -⟩ := hE.pre
  exact ⟨h1, h2, h3, h4, h5, fun y hy => by rw [hag y (Or.inl (by omega))]; exact hE.below y hy,
    hE.sub0.trans hsub⟩

end Env

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aBandTopRunPost` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: the driver `bTop` (registers and postcondition between the calls)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

noncomputable section

section Defs

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- The shift ranks and the shift index of the side. -/
def h2q3k1atrS (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length) : ℕ :=
  shiftRank (mid x hp) (plan.shiftsL.get (finProdFinEquiv.symm ⟨b,hb⟩).1)
def h2q3k1atrT (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length) : ℕ :=
  shiftRank (mid x hp) (plan.shiftsR.get (finProdFinEquiv.symm ⟨b,hb⟩).2)
def h2q3k1atrTi (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (right : Bool) : ℕ :=
  if right then (finProdFinEquiv.symm ⟨b,hb⟩).2.val else (finProdFinEquiv.symm ⟨b,hb⟩).1.val

/-- The registers (but the catalog count) at the calls. -/
def H2Q3K1atrRegs (r₀ side M k lc tb w s t slab bn ti L : ℕ) (σ : State) : Prop :=
  σ.loc 0 = (r₀ : ℤ) ∧ σ.loc 2 = (side : ℤ) ∧ σ.loc 4 = (M : ℤ) ∧ σ.loc 6 = (k : ℤ) ∧
  σ.loc 10 = (lc : ℤ) ∧ σ.loc 12 = (tb : ℤ) ∧ σ.loc 13 = (w : ℤ) ∧ σ.loc 24 = (s : ℤ) ∧
  σ.loc 25 = (t : ℤ) ∧ σ.loc 26 = (slab : ℤ) ∧ σ.loc 27 = (bn : ℤ) ∧ σ.loc 28 = (ti : ℤ) ∧
  σ.loc 29 = ((L+1 : ℕ) : ℤ) ∧ σ.loc 30 = 2 ∧ σ.loc 32 = ((h2q3k1atCatP w L : ℕ) : ℤ) ∧
  σ.loc 33 = ((h2q3k1atSrcP w L : ℕ) : ℤ) ∧ σ.loc 36 = ((h2q3k1atGateP w L : ℕ) : ℤ) ∧
  σ.loc 38 = ((h2q3k1atScrP w L : ℕ) : ℤ) ∧ σ.loc 39 = ((lc+L*L : ℕ) : ℤ) ∧
  σ.loc 40 = ((h2q3k1atCatP w L+1 : ℕ) : ℤ) ∧
  σ.loc 41 = ((h2q3k1atCatP w L+1+2^L : ℕ) : ℤ) ∧ σ.loc 42 = ((h2q3k1atSrcP w L+3 : ℕ) : ℤ)

theorem H2Q3K1atrRegs.of_eq {r₀ side M k lc tb w s t slab bn ti L : ℕ} {σ σ' : State}
    (h : H2Q3K1atrRegs r₀ side M k lc tb w s t slab bn ti L σ)
    (hy : ∀ y, y ≠ 50 → σ'.loc y = σ.loc y) :
    H2Q3K1atrRegs r₀ side M k lc tb w s t slab bn ti L σ' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20,
    a21, a22⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first | (rw [hy _ (by norm_num)]; assumption)

/-- The postcondition of the run (`S` is the number of sites). -/
def H2Q3K1atrPost (S : ℕ) (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
    (o : H2Q3KObj x hp) (z : Fin (h2QReqs x hp)) (right : Bool) (oc : ℕ) (μ' : ℕ → ℤ)
    (r' : Set ℤ) : Prop :=
  H2Q3K1aFrame mem μ' oc S o.D.count (oc+h2Q3KColWs o.D) (h2q3k1aTb oc S o.D.count) o.D.count ∧
    live ⊆ r' ∧ H2Q3K1aBandAt μ' r'
      (h2q3k1atGated plan b hb right (h2q3k1a2Phys hp source (h2q3k1aSlab z)
        (h2q3k1aBandNo hn source z right) right)) (h2q3k1aTb oc S o.D.count)

/-- The end of the work area. -/
abbrev h2q3k1atrEnd (o : H2Q3KObj x hp) (oc : ℕ) : ℕ :=
  h2q3k1atEnd (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp) (mid x hp)

/-- The physical band of the request. -/
abbrev h2q3k1atrPhys (hn : 0 < x.n) (source : ℕ → ℤ) (z : Fin (h2QReqs x hp)) (right : Bool) :
    WalshBandTransform ℤ (mid x hp) (outer x hp) :=
  h2q3k1a2Phys hp source (h2q3k1aSlab z) (h2q3k1aBandNo hn source z right) right

/-- The registers at the calls, for the run's objects. -/
abbrev H2Q3K1atrRegsE (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (o : H2Q3KObj x hp)
    (z : Fin (h2QReqs x hp)) (right : Bool) (oc : ℕ) (σ : State) : Prop :=
  H2Q3K1atrRegs o.r₀ (if right then 1 else 0) (mid x hp) (outer x hp)
    (h2q3k1aLc oc (2*(mid x hp+outer x hp))) (h2q3k1aTb oc (2*(mid x hp+outer x hp)) o.D.count)
    (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (h2q3k1atrS plan b hb) (h2q3k1atrT plan b hb)
    (h2q3k1aSlab z) (h2q3k1aBandNo hn source z right) (h2q3k1atrTi plan b hb right)
    (mid x hp+outer x hp) σ

end Defs

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aBandTopRunCells` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: the driver `bTop` (the last call: `cells`, then the glue)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

noncomputable section

/-- The rank of a mask code. -/
def h2q3k1atrRk (M k : ℕ) (m : ℕ) : ℤ :=
  if m ∈ h2q3k1a2Sorted M k then ((h2q3k1a2Sorted M k).idxOf m : ℤ) else -1

theorem h2q3k1atr_rk_lt (M k m : ℕ) : h2q3k1atrRk M k m < ((h2q3k1a2Sorted M k).length : ℤ) := by
  unfold h2q3k1atrRk
  split_ifs with h
  · exact_mod_cast List.idxOf_lt_length_of_mem h
  · have := Nat.zero_le (h2q3k1a2Sorted M k).length
    omega

/-- The gate table is `0/1`-valued (every cell is the `if` of some rank and middle word). -/
theorem h2q3k1atr_gate_bin {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {plan : Plan x hp}
    {right : Bool} {ti : ℕ} {m : ℕ → ℤ} {r : Set ℤ} {gt : ℕ}
    (hg : H2Q3K1atGateAt plan right ti m r gt) :
    ∀ i < (h2q3k1a2Sorted (mid x hp) (outer x hp)).length*2^mid x hp,
      m (gt+i) = 0 ∨ m (gt+i) = 1 := by
  intro i hi
  have hM : 0 < 2^mid x hp := by positivity
  have hρ : i/2^mid x hp < (h2q3k1a2Sorted (mid x hp) (outer x hp)).length :=
    Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hi)
  have hs := List.getElem?_eq_getElem hρ
  have hmem := List.getElem_mem hρ
  have hmem' := hmem
  unfold h2q3k1a2Sorted at hmem'
  rw [Finset.mem_sort, Finset.mem_map] at hmem'
  obtain ⟨R, hR, hRe⟩ := hmem'
  have hRe' : h2q3k1aMask R.1 = (h2q3k1a2Sorted (mid x hp) (outer x hp))[i/2^mid x hp] := by
    rw [← h2q3k1at_mask_eq R]; exact hRe
  set h := (walshWordIndex (mid x hp)).symm ⟨i % 2^mid x hp, Nat.mod_lt _ hM⟩ with hh
  have hbits : h2q3k1aBits h = i % 2^mid x hp := by
    rw [h2q3k1ab_bits_eq]
    have := (walshWordIndex (mid x hp)).apply_symm_apply ⟨i % 2^mid x hp, Nat.mod_lt _ hM⟩
    rw [← hh] at this
    rw [this]
  have e := hg.1 R hR (i/2^mid x hp) (by rw [hs, hRe']) h
  have hi' : gt+(i/2^mid x hp)*2^mid x hp+h2q3k1aBits h = gt+i := by
    rw [hbits]; have := Nat.div_add_mod i (2^mid x hp); nlinarith
  rw [hi'] at e
  rw [e]
  split_ifs <;> simp

section Tails

variable {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {P : Program} {d : ℕ}
  {A : H2Q3K1a2Addr} {c0 c1 c2 c3 c4 e : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem₀ mem : ℕ → ℤ} {live₀ live : Set ℤ}
  {o : H2Q3KObj x hp} {z : Fin (h2QReqs x hp)} {right : Bool} {oc : ℕ}
  (hE : H2Q3K1atEnv Q ps lim P d A c0 c1 c2 c3 c4 e hn source plan b hb mem₀ mem live₀ live o z
    right oc)
include hE

theorem h2q3k1atr_tailCells {σ : State} {r : Set ℤ} {T : ℕ}
    (hreg : H2Q3K1atrRegsE hn source plan b hb o z right oc σ)
    (hI : H2Q3K1atI4 x hp plan right (h2q3k1atrTi plan b hb right) mem σ.mem live r
      (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (h2q3k1atrEnd o oc)
      (walshTransformBand (h2q3k1atrPhys hn source z right)) (2^outer x hp))
    (hT : 11+2+c0*((mid x hp+outer x hp+1)*8^(mid x hp+outer x hp)) ≤ T) :
    IEnds lim P d (.call e ([4, 6, 12, 41, 42, 36, 24, 25, 13, 38, 2].map v) 50 ;; .skip) σ r T
      (fun σ' r' => H2Q3K1atrPost (2*(mid x hp+outer x hp)) hn source plan b hb mem live o z right
        oc σ'.mem r') := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11⟩ := hE.lay
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17⟩ := hE.bnd
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20,
    a21, a22⟩ := hreg
  have hB := h2q3k1at_sorted_le x hp
  have hc8 : 8^(mid x hp+outer x hp) ≤ o.D.count :=
    le_trans (Nat.pow_le_pow_left (by norm_num) _) hE.cnt
  have hM2 : 2^mid x hp ≤ 2^(mid x hp+outer x hp) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hB4 : (h2q3k1a2Sorted (mid x hp) (outer x hp)).length*4^(mid x hp+outer x hp) ≤
      2^(mid x hp+outer x hp)*4^(mid x hp+outer x hp) := Nat.mul_le_mul_right _ hB
  have hB2 : (h2q3k1a2Sorted (mid x hp) (outer x hp)).length*2^mid x hp ≤
      2^(mid x hp+outer x hp)*2^(mid x hp+outer x hp) :=
    Nat.mul_le_mul hB hM2
  unfold h2q3k1a2CatLen at l6
  unfold h2q3k1atSrcMax at l7
  unfold h2q3k1atGateMax at l8
  have hs : h2q3k1atrS plan b hb < 2^mid x hp := shiftRank_lt _
  have ht : h2q3k1atrT plan b hb < 2^mid x hp := shiftRank_lt _
  have hside : (if right then 1 else 0 : ℕ) ≤ 1 := by cases right <;> simp
  have hword : ((2^(3*(mid x hp+outer x hp)+3) : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)) hE.word
  have hI3 := hI.base
  have hI2 := hI3.base
  have hI1 := hI2.base
  have hdnpw : oracleLightDenseSpan r (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count)
      (mid x hp+outer x hp+1) := by simpa using hI1.dn
  have hrk : ∀ m < 2^(mid x hp+outer x hp),
      σ.mem (h2q3k1atCatP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count)
        (mid x hp+outer x hp)+1+2^(mid x hp+outer x hp)+m) =
        h2q3k1atrRk (mid x hp) (outer x hp) m ∧
      h2q3k1atrRk (mid x hp) (outer x hp) m <
        ((h2q3k1a2Sorted (mid x hp) (outer x hp)).length : ℤ) :=
    fun m hm => ⟨hI2.cat.2.2.1 m hm, h2q3k1atr_rk_lt _ _ _⟩
  have hrkdn : oracleLightDenseSpan r
      (h2q3k1atCatP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp)+1+
        2^(mid x hp+outer x hp)) (2^(mid x hp+outer x hp)) := by
    have := pcDenseSpan_sub (base' := h2q3k1atCatP (h2q3k1aWk oc (2*(mid x hp+outer x hp))
        o.D.count) (mid x hp+outer x hp)+1+2^(mid x hp+outer x hp)) (len' := 2^(mid x hp+outer x hp))
      hI2.cat.2.2.2 (by omega) (by unfold h2q3k1a2CatLen; omega)
    simpa using this
  have n1 : h2q3k1aTb oc (2*(mid x hp+outer x hp)) o.D.count+8^(mid x hp+outer x hp) ≤
      h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count := l3
  have n2 : h2q3k1aTb oc (2*(mid x hp+outer x hp)) o.D.count+8^(mid x hp+outer x hp) ≤
      h2q3k1atCatP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp)+1+
      2^(mid x hp+outer x hp) := by omega
  have n3 : h2q3k1aTb oc (2*(mid x hp+outer x hp)) o.D.count+8^(mid x hp+outer x hp) ≤
      h2q3k1atSrcP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp)+3 := by
    omega
  have n4 : h2q3k1aTb oc (2*(mid x hp+outer x hp)) o.D.count+8^(mid x hp+outer x hp) ≤
      h2q3k1atGateP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp) := by
    omega
  have n5 : h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count+(mid x hp+outer x hp+1) ≤
      h2q3k1atScrP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp) := by
    omega
  have n6 : h2q3k1atCatP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp)+1+
      2^(mid x hp+outer x hp)+2^(mid x hp+outer x hp) ≤
      h2q3k1atScrP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp) := by
    omega
  have n7 : h2q3k1atSrcP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp)+3+
      (h2q3k1a2Sorted (mid x hp) (outer x hp)).length*4^(mid x hp+outer x hp) ≤
      h2q3k1atScrP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp) := by
    omega
  have n8 : h2q3k1atGateP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp)+
      (h2q3k1a2Sorted (mid x hp) (outer x hp)).length*2^mid x hp ≤
      h2q3k1atScrP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp) := by
    omega
  have n9 : h2q3k1atScrP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp)+
      2*(2^mid x hp+3*mid x hp) ≤ lim.space := by omega
  have n10 : h2q3k1aTb oc (2*(mid x hp+outer x hp)) o.D.count+8^(mid x hp+outer x hp) ≤
      lim.space := by omega
  have hc := hE.cells lim (d+1) (mid x hp) (outer x hp)
    (h2q3k1aTb oc (2*(mid x hp+outer x hp)) o.D.count)
    (h2q3k1atCatP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp)+1+
      2^(mid x hp+outer x hp))
    (h2q3k1atSrcP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp)+3)
    (h2q3k1atGateP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp))
    (h2q3k1atrS plan b hb) (h2q3k1atrT plan b hb) (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count)
    (h2q3k1atScrP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp))
    (if right then 1 else 0) (h2q3k1a2Sorted (mid x hp) (outer x hp)).length
    (h2q3k1atrRk (mid x hp) (outer x hp)) σ.mem r hE.std (by have := hE.dep; omega) hword hs ht hside
    hI1.seg hdnpw hrk hrkdn hI.src.2.2 hI3.gate.2 (h2q3k1atr_gate_bin hI3.gate) n1 n2 n3 n4 n5 n6 n7 n8 n9 n10
  refine IEnds.callVP2b (regs := [4, 6, 12, 41, 42, 36, 24, 25, 13, 38, 2]) hc ?_ ?_
    (by have := hE.dep; omega) (by simp only [List.length_cons, List.length_nil]; omega) ?_
  · simp only [List.map_cons, List.map_nil, a3, a4, a6, a21, a22, a17, a8, a9, a7, a18, a2]
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    have hss : h2q3k1atrS plan b hb ≤ lim.space := by omega
    have htt : h2q3k1atrT plan b hb ≤ lim.space := by omega
    have h1s : 1 ≤ lim.space := by omega
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact h2q3k1lt_abs hE.std (by omega)
  · intro ret μ' r' hR σ' _ hy hmem
    refine IEnds.skip ?_
    obtain ⟨g1, g2, g3, g4⟩ := hR
    rw [hmem]
    refine ⟨?_, hI1.sub.trans g2, ?_, g3⟩
    · intro y hy1 hy2
      have hy1' : Outside (h2q3k1aTb oc (2*(mid x hp+outer x hp)) o.D.count)
          (8^(mid x hp+outer x hp)) y := by
        rcases hy1 with h | h
        · exact Or.inl h
        · exact Or.inr (by omega)
      have hy2' : y < h2q3k1atScrP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count)
          (mid x hp+outer x hp) ∨ h2q3k1atScrP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count)
          (mid x hp+outer x hp)+2*(2^mid x hp+3*mid x hp) ≤ y := by omega
      rw [g1 y hy1' hy2']
      refine hI1.ag y ?_
      unfold h2q3k1atrEnd
      omega
    · refine fun Q nb a h => ?_
      have hgl := h2q3k1at_glue source plan b hb right (h2q3k1aSlab z)
        (h2q3k1aBandNo hn source z right) σ.mem μ' r
        (h2q3k1aTb oc (2*(mid x hp+outer x hp)) o.D.count)
        (h2q3k1atCatP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp)+1+
          2^(mid x hp+outer x hp))
        (h2q3k1atSrcP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp)+3)
        (h2q3k1atGateP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp))
        (h2q3k1atrS plan b hb) (h2q3k1atrT plan b hb) (fun m hm => hI2.cat.2.2.1 m hm) hI.src
        hI3.gate.1 rfl rfl g4
      exact hgl Q nb a h

end Tails

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aBandTopRunFwht` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: the driver `bTop` (the transform, then `cells`)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

noncomputable section

section Tails

variable {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {P : Program} {d : ℕ}
  {A : H2Q3K1a2Addr} {c0 c1 c2 c3 c4 e : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem₀ mem : ℕ → ℤ} {live₀ live : Set ℤ}
  {o : H2Q3KObj x hp} {z : Fin (h2QReqs x hp)} {right : Bool} {oc : ℕ}
  (hE : H2Q3K1atEnv Q ps lim P d A c0 c1 c2 c3 c4 e hn source plan b hb mem₀ mem live₀ live o z
    right oc)
include hE

set_option maxHeartbeats 2000000 in
theorem h2q3k1atr_tailFwht {σ : State} {r : Set ℤ} {T : ℕ}
    (hreg : H2Q3K1atrRegsE hn source plan b hb o z right oc σ)
    (h43 : σ.loc 43 = ((h2q3k1a2Sorted (mid x hp) (outer x hp)).length : ℤ))
    (hI : H2Q3K1atI4 x hp plan right (h2q3k1atrTi plan b hb right) mem σ.mem live r
      (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (h2q3k1atrEnd o oc)
      (h2q3k1atrPhys hn source z right) 1)
    (hT : (4+2+c3*((outer x hp+1)*(2^(mid x hp+outer x hp)*4^(mid x hp+outer x hp)+1))) +
      (11+2+c0*((mid x hp+outer x hp+1)*8^(mid x hp+outer x hp))) ≤ T) :
    IEnds lim P d (.call A.a3 ([4, 6, 43, 42].map v) 50 ;;
      (.call e ([4, 6, 12, 41, 42, 36, 24, 25, 13, 38, 2].map v) 50 ;; .skip)) σ r T
      (fun σ' r' => H2Q3K1atrPost (2*(mid x hp+outer x hp)) hn source plan b hb mem live o z right
        oc σ'.mem r') := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11⟩ := hE.lay
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17⟩ := hE.bnd
  have hreg0 := hreg
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20,
    a21, a22⟩ := hreg
  have hB := h2q3k1at_sorted_le x hp
  have hB4 : (h2q3k1a2Sorted (mid x hp) (outer x hp)).length*4^(mid x hp+outer x hp) ≤
      2^(mid x hp+outer x hp)*4^(mid x hp+outer x hp) := Nat.mul_le_mul_right _ hB
  have hI3 := hI.base
  have hI2 := hI3.base
  have hI1 := hI2.base
  unfold h2q3k1a2CatLen at l6
  unfold h2q3k1atSrcMax at l7
  have hword : ((2^outer x hp*((h2q3k1a2Sorted (mid x hp) (outer x hp)).length*
      4^(mid x hp+outer x hp)+1) : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast h2q3k1atr_fwht_word _ _ _ hB) hE.word
  have n1 : h2q3k1atSrcP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp)+3+
      (h2q3k1a2Sorted (mid x hp) (outer x hp)).length*4^(mid x hp+outer x hp) ≤
      h2q3k1atGateP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp) := by
    omega
  have n2 : h2q3k1atSrcP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp)+3+
      (h2q3k1a2Sorted (mid x hp) (outer x hp)).length*4^(mid x hp+outer x hp) ≤ lim.space := by
    omega
  have hc := hE.fwht lim (d+1) (mid x hp) (outer x hp)
    (h2q3k1a2Sorted (mid x hp) (outer x hp)).length
    (h2q3k1atSrcP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp)+3)
    (h2q3k1atrPhys hn source z right) σ.mem r hE.std (by have := hE.dep; omega) hword rfl hI.src n2
  have hT' : c3*((outer x hp+1)*((h2q3k1a2Sorted (mid x hp) (outer x hp)).length*
      4^(mid x hp+outer x hp)+1)) ≤ c3*((outer x hp+1)*(2^(mid x hp+outer x hp)*
      4^(mid x hp+outer x hp)+1)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  refine IEnds.callVP2b (regs := [4, 6, 43, 42]) hc ?_ ?_ (by have := hE.dep; omega)
    (by simp only [List.length_cons, List.length_nil]; omega) ?_
  · simp only [List.map_cons, List.map_nil, a3, a4, h43, a22]
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | exact h2q3k1lt_abs hE.std (by omega) |
      exact h2q3k1lt_abs hE.std (by omega) 
  · intro ret μ' r' hR σ' _ hy hmem
    obtain ⟨g1, g2, g3⟩ := hR
    subst hmem
    refine h2q3k1atr_tailCells hE (hreg0.of_eq hy) ?_
      (by simp only [List.length_cons, List.length_nil]; omega)
    refine ⟨⟨⟨⟨?_, hI1.sub.trans g2, ?_, h2q3k1atr_dn hI1.dn g2⟩, ?_⟩, ?_⟩, g3⟩
    · have h1 : h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count ≤ h2q3k1atSrcP
          (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp)+3 := by omega
      have h2 : h2q3k1atSrcP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count)
          (mid x hp+outer x hp)+3+(h2q3k1a2Sorted (mid x hp) (outer x hp)).length*
          4^(mid x hp+outer x hp) ≤ h2q3k1atrEnd o oc := by unfold h2q3k1atrEnd; omega
      exact h2q3k1atr_ag hI1.ag g1 h1 h2
    · exact h2q3k1atr_seg hI1.seg g1 (by rw [h2q3k1atr_pow_len]; omega)
    · exact h2q3k1atr_cat (o := h2q3k1atSrcP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count)
        (mid x hp+outer x hp)+3) hI2.cat g2 (fun y hy => g1 y (Or.inl hy)) (by unfold h2q3k1a2CatLen; omega) hB
    · exact h2q3k1atr_gate hI3.gate g2 g1 n1

end Tails

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aBandTopRunSrc` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: the driver `bTop` (the source table, then the transform)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

noncomputable section

section Tails

variable {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {P : Program} {d : ℕ}
  {A : H2Q3K1a2Addr} {c0 c1 c2 c3 c4 e : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem₀ mem : ℕ → ℤ} {live₀ live : Set ℤ}
  {o : H2Q3KObj x hp} {z : Fin (h2QReqs x hp)} {right : Bool} {oc : ℕ}
  (hE : H2Q3K1atEnv Q ps lim P d A c0 c1 c2 c3 c4 e hn source plan b hb mem₀ mem live₀ live o z
    right oc)
include hE

set_option maxHeartbeats 4000000 in
theorem h2q3k1atr_tailSrc {σ : State} {r : Set ℤ} {T : ℕ}
    (hreg : H2Q3K1atrRegsE hn source plan b hb o z right oc σ)
    (h43 : σ.loc 43 = ((h2q3k1a2Sorted (mid x hp) (outer x hp)).length : ℤ))
    (hI : H2Q3K1atI3 x hp plan right (h2q3k1atrTi plan b hb right) mem σ.mem live r
      (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (h2q3k1atrEnd o oc))
    (hT : (6+2+c2*((o.D.count+1)*(h2QSites x hp+1)^4)) +
      (4+2+c3*((outer x hp+1)*(2^(mid x hp+outer x hp)*4^(mid x hp+outer x hp)+1))) +
      (11+2+c0*((mid x hp+outer x hp+1)*8^(mid x hp+outer x hp))) ≤ T) :
    IEnds lim P d (.call A.a2 ([0, 2, 26, 27, 43, 33].map v) 50 ;;
      (.call A.a3 ([4, 6, 43, 42].map v) 50 ;;
      (.call e ([4, 6, 12, 41, 42, 36, 24, 25, 13, 38, 2].map v) 50 ;; .skip))) σ r T
      (fun σ' r' => H2Q3K1atrPost (2*(mid x hp+outer x hp)) hn source plan b hb mem live o z right
        oc σ'.mem r') := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11⟩ := hE.lay
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17⟩ := hE.bnd
  have hreg0 := hreg
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20,
    a21, a22⟩ := hreg
  have hB := h2q3k1at_sorted_le x hp
  have hI2 := hI.base
  have hI1 := hI2.base
  have hSL := h2q3k1at_srcLen_le (mid x hp) (outer x hp)
    (h2q3k1a2Sorted (mid x hp) (outer x hp)).length hB
  unfold h2q3k1a2CatLen at l6
  unfold h2q3k1atSrcMax at l7 hSL
  have hPre := hE.pre2 hI1.ag hI1.sub (by omega)
  have hWk : h2q3k1aWk oc (h2QSites x hp) o.D.count ≤
      h2q3k1atSrcP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp) := by
    rw [hE.sites]; omega
  have hSrc : h2q3k1atSrcP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count)
      (mid x hp+outer x hp)+h2q3k1a2SrcLen (mid x hp) (outer x hp)
      (h2q3k1a2Sorted (mid x hp) (outer x hp)).length ≤ oc+h2Q3KColWs o.D := by
    unfold h2q3k1atrEnd at *
    omega
  have hc := hE.src lim (d+1) hn source plan b hb mem₀ σ.mem live₀ r o oc right z (h2q3k1aSlab z)
    (h2q3k1aBandNo hn source z right)
    (h2q3k1atSrcP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp)) hPre
    (by have := hE.dep; omega) rfl rfl hWk hSrc
  have n1 : h2q3k1atSrcP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp)+
      h2q3k1a2SrcLen (mid x hp) (outer x hp) (h2q3k1a2Sorted (mid x hp) (outer x hp)).length ≤
      h2q3k1atGateP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp) := by
    omega
  refine IEnds.callVP2b (regs := [0, 2, 26, 27, 43, 33]) hc ?_ ?_ (by have := hE.dep; omega)
    (by simp only [List.length_cons, List.length_nil]; omega) ?_
  · simp [a1, a2, a10, a11, h43, a16]
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    have h1s : 1 ≤ lim.space := by omega
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h2q3k1lt_abs hE.std (by omega)
    · cases right <;> simp <;> exact le_trans (by norm_num) hE.std.const_le
    · rw [abs_of_nonneg (by positivity)]; exact hE.slabW
    · rw [abs_of_nonneg (by positivity)]; exact hE.bnW
    · exact h2q3k1lt_abs hE.std (by omega)
    · exact h2q3k1lt_abs hE.std (by omega)
  · intro ret μ' r' hR σ' _ hy hmem
    obtain ⟨g1, g2, g3⟩ := hR
    subst hmem
    refine h2q3k1atr_tailFwht hE (hreg0.of_eq hy) (by rw [hy 43 (by norm_num)]; exact h43) ?_
      (by simp only [List.length_cons, List.length_nil]; omega)
    refine ⟨⟨⟨⟨?_, hI1.sub.trans g2, ?_, h2q3k1atr_dn hI1.dn g2⟩, ?_⟩, ?_⟩, g3⟩
    · have h1 : h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count ≤ h2q3k1atSrcP
          (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp) := by omega
      have h2 : h2q3k1atSrcP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count)
          (mid x hp+outer x hp)+h2q3k1a2SrcLen (mid x hp) (outer x hp)
          (h2q3k1a2Sorted (mid x hp) (outer x hp)).length ≤ h2q3k1atrEnd o oc := by
        unfold h2q3k1atrEnd; omega
      exact h2q3k1atr_ag hI1.ag g1 h1 h2
    · exact h2q3k1atr_seg hI1.seg g1 (by rw [h2q3k1atr_pow_len]; omega)
    · exact h2q3k1atr_cat (o := h2q3k1atSrcP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count)
        (mid x hp+outer x hp)) hI2.cat g2 (fun y hy => g1 y (Or.inl hy))
        (by unfold h2q3k1a2CatLen; omega) hB
    · exact h2q3k1atr_gate hI.gate g2 g1 n1

end Tails

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aBandTopRunGate` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: the driver `bTop` (the gate table, then the source)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

noncomputable section

section Tails

variable {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {P : Program} {d : ℕ}
  {A : H2Q3K1a2Addr} {c0 c1 c2 c3 c4 e : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem₀ mem : ℕ → ℤ} {live₀ live : Set ℤ}
  {o : H2Q3KObj x hp} {z : Fin (h2QReqs x hp)} {right : Bool} {oc : ℕ}
  (hE : H2Q3K1atEnv Q ps lim P d A c0 c1 c2 c3 c4 e hn source plan b hb mem₀ mem live₀ live o z
    right oc)
include hE

/-- `Γ` at `lc`, from the locator record. -/
theorem H2Q3K1atEnv.gamma {m : ℕ → ℤ} {r : Set ℤ}
    (hag : ∀ y, (y < h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count ∨ h2q3k1atrEnd o oc ≤ y) →
      m y = mem y) (hsub : live ⊆ r) :
    H2Q3K1a2GammaAt m r (mid x hp) (outer x hp) (h2q3k1aLc oc (h2QSites x hp)) := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11⟩ := hE.lay
  obtain ⟨g1, g2, -, g4⟩ := hE.loc
  have hlc : h2q3k1aLc oc (h2QSites x hp) = h2q3k1aLc oc (2*(mid x hp+outer x hp)) := by
    rw [hE.sites]
  have hMM : mid x hp*(mid x hp+outer x hp) ≤ (mid x hp+outer x hp)*(mid x hp+outer x hp) :=
    Nat.mul_le_mul_right _ (by omega)
  have hlt : ∀ q : ℕ, q < (mid x hp+outer x hp)*(mid x hp+outer x hp) →
      h2q3k1aLc oc (h2QSites x hp)+q < h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count := by
    intro q hq
    rw [hlc]
    exact lt_of_lt_of_le (Nat.add_lt_add_left hq _) (le_trans (le_trans (Nat.le_add_right _ _) l2)
      (le_trans (Nat.le_add_right _ _) l3))
  refine ⟨fun i j => ?_, fun i j => ?_, ?_⟩
  · have := h2q3k1atr_idx_lt i.isLt j.isLt
    rw [hag (h2q3k1aLc oc (h2QSites x hp)+i.val*(mid x hp+outer x hp)+j.val)
      (Or.inl (by have := hlt (i.val*(mid x hp+outer x hp)+j.val) (by omega); omega))]
    exact g1 i j
  · have := h2q3k1atr_idx_lt (i := mid x hp+i.val) (n := mid x hp+outer x hp) (j := j.val)
      (L := mid x hp+outer x hp) (by have := i.isLt; omega) j.isLt
    rw [hag (h2q3k1aLc oc (h2QSites x hp)+(mid x hp+i.val)*(mid x hp+outer x hp)+j.val)
      (Or.inl (by have := hlt ((mid x hp+i.val)*(mid x hp+outer x hp)+j.val) (by omega); omega))]
    exact g2 i j
  · have h' : oracleLightDenseSpan live (h2q3k1aLc oc (h2QSites x hp))
        (((mid x hp+outer x hp)*(mid x hp+outer x hp)+2^(mid x hp+outer x hp) : ℕ)) := by
      push_cast; exact g4
    have := pcDenseSpan_sub (base' := h2q3k1aLc oc (h2QSites x hp))
      (len' := (mid x hp+outer x hp)*(mid x hp+outer x hp)) h' le_rfl (Nat.add_le_add_left (Nat.le_add_right _ _) _)
    exact h2q3k1atr_dn (by push_cast at this; exact this) hsub

end Tails

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aBandTopRunGateT` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: the driver `bTop` (the gate table call)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

noncomputable section

section Tails

variable {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {P : Program} {d : ℕ}
  {A : H2Q3K1a2Addr} {c0 c1 c2 c3 c4 e : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem₀ mem : ℕ → ℤ} {live₀ live : Set ℤ}
  {o : H2Q3KObj x hp} {z : Fin (h2QReqs x hp)} {right : Bool} {oc : ℕ}
  (hE : H2Q3K1atEnv Q ps lim P d A c0 c1 c2 c3 c4 e hn source plan b hb mem₀ mem live₀ live o z
    right oc)
include hE

set_option maxHeartbeats 4000000 in
theorem h2q3k1atr_tailGate {σ : State} {r : Set ℤ} {T : ℕ}
    (hreg : H2Q3K1atrRegsE hn source plan b hb o z right oc σ)
    (h43 : σ.loc 43 = ((h2q3k1a2Sorted (mid x hp) (outer x hp)).length : ℤ))
    (hI : H2Q3K1atI2 x hp mem σ.mem live r
      (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (h2q3k1atrEnd o oc))
    (hT : (6+2+c4*((o.D.count+1)*(h2QSites x hp+1)^4)) +
      ((6+2+c2*((o.D.count+1)*(h2QSites x hp+1)^4)) +
      (4+2+c3*((outer x hp+1)*(2^(mid x hp+outer x hp)*4^(mid x hp+outer x hp)+1))) +
      (11+2+c0*((mid x hp+outer x hp+1)*8^(mid x hp+outer x hp)))) ≤ T) :
    IEnds lim P d (.call A.a4 ([0, 2, 28, 10, 40, 36].map v) 50 ;;
      (.call A.a2 ([0, 2, 26, 27, 43, 33].map v) 50 ;;
      (.call A.a3 ([4, 6, 43, 42].map v) 50 ;;
      (.call e ([4, 6, 12, 41, 42, 36, 24, 25, 13, 38, 2].map v) 50 ;; .skip)))) σ r T
      (fun σ' r' => H2Q3K1atrPost (2*(mid x hp+outer x hp)) hn source plan b hb mem live o z right
        oc σ'.mem r') := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11⟩ := hE.lay
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17⟩ := hE.bnd
  have hreg0 := hreg
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20,
    a21, a22⟩ := hreg
  have hB := h2q3k1at_sorted_le x hp
  have hI1 := hI.base
  have hGL := h2q3k1at_gateLen_le (mid x hp+outer x hp)
    (h2q3k1a2Sorted (mid x hp) (outer x hp)).length ps.pairC hB hE.hpc
  unfold h2q3k1a2CatLen at l6
  unfold h2q3k1atGateMax at l8 hGL
  have hPre := hE.pre2 hI1.ag hI1.sub (by omega)
  have hGam := hE.gamma hI1.ag hI1.sub
  have hcl : (h2q3k1a2Sorted (mid x hp) (outer x hp)).length ≤ 2^(mid x hp+outer x hp) := hB
  have hsd : oracleLightDenseSpan r
      ((h2q3k1atCatP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp)+1 : ℕ))
      ((h2q3k1a2Sorted (mid x hp) (outer x hp)).length : ℕ) := by
    have := pcDenseSpan_sub (base' := h2q3k1atCatP (h2q3k1aWk oc (2*(mid x hp+outer x hp))
        o.D.count) (mid x hp+outer x hp)+1) (len' := (h2q3k1a2Sorted (mid x hp) (outer x hp)).length)
      hI.cat.2.2.2 (by omega) (by unfold h2q3k1a2CatLen; omega)
    simpa using this
  have hfst : ((h2q3k1atCatP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count)
      (mid x hp+outer x hp)+1-1 : ℕ) : ℤ) ∈ r := by
    have := pcDenseSpan_sub (base' := h2q3k1atCatP (h2q3k1aWk oc (2*(mid x hp+outer x hp))
        o.D.count) (mid x hp+outer x hp)) (len' := 1) hI.cat.2.2.2 le_rfl
      (by unfold h2q3k1a2CatLen; omega)
    have h0 := this 0 le_rfl (by norm_num)
    simpa using h0
  have hc := hE.gate lim (d+1) hn source plan b hb mem₀ σ.mem live₀ r o oc right
    (h2q3k1atrTi plan b hb right)
    (h2q3k1atCatP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp)+1)
    (h2q3k1atGateP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp))
    hPre (by have := hE.dep; omega) hGam
    (fun ρ hρ => hI.cat.2.1 ρ hρ) hsd (by omega) (by omega)
    (by simpa using hI.cat.1) hfst
    (by unfold h2q3k1atrTi; cases right <;> exact Fin.is_lt _)
    (by rw [hE.sites]; omega) (by omega) (Or.inl (by omega))
  refine IEnds.callVP2b (regs := [0, 2, 28, 10, 40, 36]) hc ?_ ?_ (by have := hE.dep; omega)
    (by simp only [List.length_cons, List.length_nil]; omega) ?_
  · simp only [List.map_cons, List.map_nil, a1, a2, a12, a5, a20, a17, hE.sites]
    cases right <;> simp
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    have h1s : 1 ≤ lim.space := by omega
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h2q3k1lt_abs hE.std (by omega)
    · cases right <;> simp <;> exact le_trans (by norm_num) hE.std.const_le
    · have := hE.tiW
      have h2 : h2q3k1atrTi plan b hb right ≤ lim.space := by
        unfold h2q3k1atrTi; cases right <;> simpa using this
      exact h2q3k1lt_abs hE.std (by omega)
    · rw [hE.sites]; exact h2q3k1lt_abs hE.std (by omega)
    · exact h2q3k1lt_abs hE.std (by omega)
    · exact h2q3k1lt_abs hE.std (by omega)
  · intro ret μ' r' hR σ' _ hy hmem
    obtain ⟨g1, g2, g3, g4⟩ := hR
    subst hmem
    refine h2q3k1atr_tailSrc hE (hreg0.of_eq hy) (by rw [hy 43 (by norm_num)]; exact h43) ?_
      (by simp only [List.length_cons, List.length_nil]; omega)
    refine ⟨⟨⟨?_, hI1.sub.trans g2, ?_, h2q3k1atr_dn hI1.dn g2⟩, ?_⟩, ⟨g3, g4⟩⟩
    · have h1 : h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count ≤ h2q3k1atGateP
          (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp) := by omega
      have h2 : h2q3k1atGateP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count)
          (mid x hp+outer x hp)+h2q3k1a2GateLen (mid x hp+outer x hp)
          (h2q3k1a2Sorted (mid x hp) (outer x hp)).length ps.pairC ≤ h2q3k1atrEnd o oc := by
        unfold h2q3k1atrEnd; omega
      exact h2q3k1atr_ag hI1.ag g1 h1 h2
    · exact h2q3k1atr_seg hI1.seg g1 (by rw [h2q3k1atr_pow_len]; omega)
    · exact h2q3k1atr_cat (o := h2q3k1atGateP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count)
        (mid x hp+outer x hp)) hI.cat g2 (fun y hy => g1 y (Or.inl hy))
        (by unfold h2q3k1a2CatLen; omega) hB

end Tails

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aBandTopRunCat` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: the driver `bTop` (the catalog call, then the count load)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

noncomputable section

theorem H2Q3K1atrRegs.of_eq2 {r₀ side M k lc tb w s t slab bn ti L : ℕ} {σ σ' : State}
    (h : H2Q3K1atrRegs r₀ side M k lc tb w s t slab bn ti L σ)
    (hy : ∀ y, y ≠ 50 → y ≠ 43 → σ'.loc y = σ.loc y) :
    H2Q3K1atrRegs r₀ side M k lc tb w s t slab bn ti L σ' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20,
    a21, a22⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first | (rw [hy _ (by norm_num) (by norm_num)]; assumption)

section Tails

variable {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {P : Program} {d : ℕ}
  {A : H2Q3K1a2Addr} {c0 c1 c2 c3 c4 e : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem₀ mem : ℕ → ℤ} {live₀ live : Set ℤ}
  {o : H2Q3KObj x hp} {z : Fin (h2QReqs x hp)} {right : Bool} {oc : ℕ}
  (hE : H2Q3K1atEnv Q ps lim P d A c0 c1 c2 c3 c4 e hn source plan b hb mem₀ mem live₀ live o z
    right oc)
include hE

set_option maxHeartbeats 4000000 in
theorem h2q3k1atr_tailCat {σ : State} {r : Set ℤ} {T : ℕ}
    (hreg : H2Q3K1atrRegsE hn source plan b hb o z right oc σ)
    (hI : H2Q3K1atI1 mem σ.mem live r
      (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (h2q3k1atrEnd o oc)
      (mid x hp+outer x hp))
    (hT : (5+2+c1*((mid x hp+outer x hp+1)*2^(mid x hp+outer x hp))) + 8 +
      ((6+2+c4*((o.D.count+1)*(h2QSites x hp+1)^4)) +
      ((6+2+c2*((o.D.count+1)*(h2QSites x hp+1)^4)) +
      (4+2+c3*((outer x hp+1)*(2^(mid x hp+outer x hp)*4^(mid x hp+outer x hp)+1))) +
      (11+2+c0*((mid x hp+outer x hp+1)*8^(mid x hp+outer x hp))))) ≤ T) :
    IEnds lim P d (.call A.a1 ([4, 6, 39, 13, 32].map v) 50 ;; (.set 43 (M (v 32)) ;;
      (.call A.a4 ([0, 2, 28, 10, 40, 36].map v) 50 ;;
      (.call A.a2 ([0, 2, 26, 27, 43, 33].map v) 50 ;;
      (.call A.a3 ([4, 6, 43, 42].map v) 50 ;;
      (.call e ([4, 6, 12, 41, 42, 36, 24, 25, 13, 38, 2].map v) 50 ;; .skip)))))) σ r T
      (fun σ' r' => H2Q3K1atrPost (2*(mid x hp+outer x hp)) hn source plan b hb mem live o z right
        oc σ'.mem r') := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11⟩ := hE.lay
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17⟩ := hE.bnd
  have hreg0 := hreg
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20,
    a21, a22⟩ := hreg
  have hB := h2q3k1at_sorted_le x hp
  unfold h2q3k1a2CatLen at l6
  obtain ⟨lg1, lg2, lg3, lg4⟩ := hE.loc'
  have hgood : ∀ Q : WalshBandBlock (mid x hp) (outer x hp),
      σ.mem (h2q3k1aLc oc (2*(mid x hp+outer x hp))+(mid x hp+outer x hp)*(mid x hp+outer x hp)+
        h2q3k1aMask Q.1) = if Q ∈ selectorPhysicalGoodCatalog (mid x hp) (outer x hp) then 1 else 0 := by
    intro Q
    have hm := h2q3k1ab_mask_lt Q.1
    rw [hI.ag _ (Or.inl (by omega))]
    exact lg3 Q
  have hdg : oracleLightDenseSpan r
      ((h2q3k1aLc oc (2*(mid x hp+outer x hp))+(mid x hp+outer x hp)*(mid x hp+outer x hp) : ℕ))
      ((2^(mid x hp+outer x hp) : ℕ)) := by
    have h' : oracleLightDenseSpan live (h2q3k1aLc oc (2*(mid x hp+outer x hp)))
        (((mid x hp+outer x hp)*(mid x hp+outer x hp)+2^(mid x hp+outer x hp) : ℕ)) := by
      push_cast; exact lg4
    have := pcDenseSpan_sub (base' := h2q3k1aLc oc (2*(mid x hp+outer x hp))+
      (mid x hp+outer x hp)*(mid x hp+outer x hp)) (len' := 2^(mid x hp+outer x hp)) h' (by omega)
      (by omega)
    exact h2q3k1atr_dn (by push_cast at this ⊢; exact this) hI.sub
  have hpw : oracleLightDenseSpan r (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count)
      (mid x hp+outer x hp+1) := by simpa using hI.dn
  have hword : ((2^(mid x hp+outer x hp+1) : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)) hE.word
  have hc := hE.cat lim (d+1) (mid x hp) (outer x hp)
    (h2q3k1aLc oc (2*(mid x hp+outer x hp))+(mid x hp+outer x hp)*(mid x hp+outer x hp))
    (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count)
    (h2q3k1atCatP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp))
    σ.mem r hE.std (by have := hE.dep; omega) hword hgood hdg hI.seg hpw (by omega) (by omega)
    (by unfold h2q3k1a2CatLen; omega)
  refine IEnds.callVP2b (regs := [4, 6, 39, 13, 32]) hc ?_ ?_ (by have := hE.dep; omega)
    (by simp only [List.length_cons, List.length_nil]; omega) ?_
  · simp only [List.map_cons, List.map_nil, a3, a4, a19, a7, a15]
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    have h1s : 1 ≤ lim.space := by omega
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> exact h2q3k1lt_abs hE.std (by omega)
  · intro ret μ' r' hR σ' _ hy hmem
    obtain ⟨g1, g2, g3⟩ := hR
    subst hmem
    have hreg' := hreg0.of_eq hy
    have h32 : σ'.loc 32 = ((h2q3k1atCatP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count)
        (mid x hp+outer x hp) : ℕ) : ℤ) := by rw [hy 32 (by norm_num)]; exact a15
    have hcl : ((h2q3k1atCatP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count)
        (mid x hp+outer x hp) : ℕ) : ℤ) ∈ r' := by
      have := g3.2.2.2 0 le_rfl (by unfold h2q3k1a2CatLen; push_cast; positivity)
      simpa using this
    have hE32 := ESR.load (lim := lim) (σ := σ') (r := r') (ESR.var h32)
      (z := h2q3k1atCatP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp))
      (by omega) g3.1 hcl
    obtain ⟨es, ev, er⟩ := hE32
    refine IEnds.seq (4 : ℕ) (Q₁ := fun σ'' r'' => σ'' = ({ σ' with
        loc := Function.update σ'.loc 43 ((M (v 32)).val σ') } : State) ∧ r'' = r')
      (IEnds.set (x := 43) es er (by simp [Expr.cost]) ⟨rfl, rfl⟩) ?_
      (by simp only [List.length_cons, List.length_nil]; omega)
    rintro σ'' r'' ⟨rfl, rfl⟩
    refine h2q3k1atr_tailGate hE (hreg'.of_eq2 ?_) ?_ ?_
      (by simp only [List.length_cons, List.length_nil]; omega)
    · intro y hy1 hy2; simp [Function.update_of_ne hy2]
    · show Function.update σ'.loc 43 ((M (v 32)).val σ') 43 = _
      rw [Function.update_self, ev]
    · refine ⟨⟨?_, hI.sub.trans g2, ?_, h2q3k1atr_dn hI.dn g2⟩, g3⟩
      · have h2 : h2q3k1atCatP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count)
            (mid x hp+outer x hp)+h2q3k1a2CatLen (mid x hp+outer x hp) ≤ h2q3k1atrEnd o oc := by
          unfold h2q3k1atrEnd h2q3k1a2CatLen; omega
        exact h2q3k1atr_ag hI.ag g1 (by omega) h2
      · exact h2q3k1atr_seg hI.seg g1 (by rw [h2q3k1atr_pow_len]; omega)

end Tails

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aBandTopRunOk` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: the driver `bTop` (block A is well-formed and cheap)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

noncomputable section

theorem h2q3k1atr_ceilCall {lim : Limits} {P : Program} {d b M : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    (hP1 : P[b+1]? = some pcCeilBody) (hceilW : ((20000*(h2q3k1ltCeil M+1) : ℕ) : ℤ) ≤ lim.word) :
    ∀ r0 : Set ℤ, r ⊆ r0 → IMeets lim P (b+1) (d+1) [(M : ℤ)] μ r0 ((h2q3k1atrE b).Tc (b+1) [M])
      fun ret μ' r' => ret = ((h2q3k1ltCeil M : ℕ) : ℤ) ∧ μ' = μ ∧ r ⊆ r' := by
  intro r0 hr0
  refine (h2q3k1lt_ceil hP1 M μ r0 hceilW).mono (by simp [h2q3k1atrE_Tc]) ?_
  rintro ret μ' r' ⟨h1, h2, h3⟩
  exact ⟨h1, h2, hr0.trans h3⟩

theorem h2q3k1atr_divCall {lim : Limits} {P : Program} {d b M bb R : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    (hStd : Std lim) (hP2 : P[b+2]? = some h2q3sDivBody) (hR1 : 1 ≤ R) (hbb : bb < R*2^M)
    (hw2 : ((2*(R*2^M) : ℕ) : ℤ) ≤ lim.word) (hMw : (M : ℤ) ≤ lim.word) :
    ∀ r0 : Set ℤ, r ⊆ r0 → IMeets lim P (b+2) (d+1) [(bb : ℤ), (R : ℤ), (M : ℤ)] μ r0
      ((h2q3k1atrE b).Tc (b+2) [bb, R, M])
      fun ret μ' r' => ret = (bb : ℤ) / (R : ℤ) ∧ μ' = μ ∧ r ⊆ r' := by
  intro r0 hr0
  refine (h2q3bDiv_imeets (d := d) hStd hR1 hP2 hbb hw2 hMw).mono (by simp [h2q3k1atrE_Tc]) ?_
  rintro ret μ' r' ⟨h1, h2, h3⟩
  exact ⟨by rw [h1]; push_cast; rfl, h2, h3 ▸ hr0⟩

theorem h2q3k1atr_A_ok {lim : Limits} {P : Program} {d : ℕ} (b r₀ z side oc M cnt rw r1 ctx fb R lp rpp bb s t slab bn : ℕ)
    (μ : ℕ → ℤ) (r : Set ℤ) (hR : H2Q3K1atrRd μ r₀ oc M cnt rw r1 ctx fb R lp rpp bb s t slab bn)
    (hStd : Std lim) (hd : d < lim.depth) (hP1 : P[b+1]? = some pcCeilBody)
    (hP2 : P[b+2]? = some h2q3sDivBody) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hceilW : ((20000*(h2q3k1ltCeil M+1) : ℕ) : ℤ) ≤ lim.word)
    (hR1 : 1 ≤ R) (hbb : bb < R*2^M) (hw2 : ((2*(R*2^M) : ℕ) : ℤ) ≤ lim.word)
    (hMw : (M : ℤ) ≤ lim.word) (hML : M ≤ h2q3k1ltCeil M)
    (hW : oc+16*((h2q3k1ltCeil M+h2q3k1ltCeil M+8)*(h2q3k1ltCeil M+h2q3k1ltCeil M+8))+
      (h2q3k1ltCeil M+h2q3k1ltCeil M)*(h2q3k1ltCeil M+h2q3k1ltCeil M)+cnt+cnt+cnt ≤ lim.space)
    (hLs : h2q3k1ltCeil M+h2q3k1ltCeil M+8 ≤ lim.space) (h16 : 16 ≤ lim.space) (hbbs : bb ≤ lim.space) (hRs : R ≤ lim.space)
    (a1 : r₀+7 < lim.space) (a2 : r₀+6 < lim.space) (a3 : r₀+1 < lim.space) (a4 : rw+1 < lim.space)
    (a5 : r1+1 < lim.space) (a6 : ctx+12 < lim.space) (a7 : fb+1 < lim.space) (a8 : fb+2 < lim.space)
    (a9 : fb+3 < lim.space) (a10 : oc+7 < lim.space) (a11 : lp+bb/R < lim.space)
    (a12 : rpp+(bb-bb/R*R) < lim.space) (a13 : oc+5 < lim.space) (a14 : oc+6 < lim.space)
    (l1 : ((r₀+7 : ℕ) : ℤ) ∈ r) (l2 : ((r₀+6 : ℕ) : ℤ) ∈ r) (l3 : ((r₀+1 : ℕ) : ℤ) ∈ r)
    (l4 : ((rw+1 : ℕ) : ℤ) ∈ r) (l5 : ((r1+1 : ℕ) : ℤ) ∈ r) (l6 : ((ctx+12 : ℕ) : ℤ) ∈ r)
    (l7 : ((fb+1 : ℕ) : ℤ) ∈ r) (l8 : ((fb+2 : ℕ) : ℤ) ∈ r) (l9 : ((fb+3 : ℕ) : ℤ) ∈ r)
    (l10 : ((oc+7 : ℕ) : ℤ) ∈ r) (l11 : ((lp+bb/R : ℕ) : ℤ) ∈ r)
    (l12 : ((rpp+(bb-bb/R*R) : ℕ) : ℤ) ∈ r) (l13 : ((oc+5 : ℕ) : ℤ) ∈ r) (l14 : ((oc+6 : ℕ) : ℤ) ∈ r) :
    smOk (h2q3k1atrE b) lim P d lim.space (h2q3k1atrA b) (m3init [r₀, z, side, oc] μ r) := by
  obtain ⟨hM, hc, h14, h15, h16', h17, h18, h19, h20, h21, h24, h25, h26, h27⟩ := hR
  by_cases hs1 : side = 1 <;>
  simp [hs1, h2q3k1atrA, smOk, Sm.ok, slRok, Cn.ok, Sm.step, slEv, m3init, h2q3k1atrE_O, h2q3k1atrE_Mf,
    h2q3k1atrE_Rf, hM, hc, h14, h15, h16', h17, h18, h19, h20, h21, h24, h25, h26, h27, Function.update_apply, Cn.b]
  all_goals (and_intros)
  all_goals first
    | omega
    | (push_cast at *; assumption)
    | exact h2q3k1atr_ceilCall hP1 hceilW
    | exact h2q3k1atr_divCall hStd hP2 hR1 hbb hw2 hMw
    | exact Nat.div_mul_le_self _ _
    | exact le_trans (Nat.div_mul_le_self _ _) hbbs

theorem h2q3k1atr_A_cost (b r₀ z side oc M cnt rw r1 ctx fb R lp rpp bb s t slab bn : ℕ)
    (μ : ℕ → ℤ) (r : Set ℤ) (hR : H2Q3K1atrRd μ r₀ oc M cnt rw r1 ctx fb R lp rpp bb s t slab bn) :
    smCost (h2q3k1atrE b) (h2q3k1atrA b) (m3init [r₀, z, side, oc] μ r) ≤
      300+10*h2q3k1ltCeil M+40*(M+1) := by
  obtain ⟨hM, hc, h14, h15, h16', h17, h18, h19, h20, h21, h24, h25, h26, h27⟩ := hR
  by_cases hs1 : side = 1 <;>
  simp [hs1, h2q3k1atrA, smCost, Sm.cost, Sm.step, slEv, m3init, h2q3k1atrE_O, h2q3k1atrE_Mf,
    h2q3k1atrE_Rf, h2q3k1atrE_Tc, hM, hc, h14, h15, h16', h17, h18, h19, h20, h21, h24, h25, h26, h27,
    Function.update_apply, Cn.b, Cn.cost, Expr.cost]
  all_goals omega

set_option maxRecDepth 100000 in
theorem h2q3k1atr_B_ok {lim : Limits} {P : Program} {d b : ℕ} (s : SlSt) (L pw lc P2 : ℕ)
    (h5 : s.ρ 5 = L) (h13 : s.ρ 13 = pw) (h29 : s.ρ 29 = L+1) (h10 : s.ρ 10 = lc)
    (hP : P2 = 2^L) (hμ : s.μ (pw+L) = (P2 : ℤ)) (hr : ((pw+L : ℕ) : ℤ) ∈ s.r)
    (hs : pw+L < lim.space) (h64 : 64 ≤ lim.space) (h332 : 332 ≤ lim.space)
    (hE : h2q3k1atScrP pw L ≤ lim.space) (hLL : lc + L*L ≤ lim.space) :
    smOk (h2q3k1atrE b) lim P d lim.space h2q3k1atrB s := by
  have e4 := h2q3k1atr_pw4 L
  subst hP
  have ht : ((2:ℤ)^L).toNat = 2^L := by simpa using Int.toNat_natCast (2^L)
  have e3 : 2^L*(2^L*2^L) = 2^L*4^L := by rw [e4]
  simp [h2q3k1atrB, smOk, Sm.ok, slRok, Sm.step, slEv, h5, h13, h29, h10, hμ, h2q3k1atrE_Mf,
    h2q3k1atrE_Rf, h2q3k1atCatP, h2q3k1atSrcP, h2q3k1atGateP, h2q3k1atScrP, h2q3k1atSrcMax, h2q3k1atGateMax,
    h2q3k1a2CatLen, Function.update_apply, ← e4, planPairC, hs, hr, ht]
  all_goals unfold h2q3k1atScrP h2q3k1atGateP h2q3k1atSrcP h2q3k1atCatP h2q3k1atSrcMax h2q3k1atGateMax h2q3k1a2CatLen planPairC at hE
  all_goals norm_num at hE
  all_goals and_intros
  all_goals first | omega | (push_cast at hr; exact hr)

theorem h2q3k1atr_B_cost {b : ℕ} (s : SlSt) :
    smCost (h2q3k1atrE b) h2q3k1atrB s ≤ 200 := by
  simp [h2q3k1atrB, smCost, Sm.cost, Sm.step, Expr.cost, Function.update_apply]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aBandTopRunPow` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: the driver `bTop` (the powers, then block B)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

noncomputable section

section Tails

variable {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {P : Program} {d : ℕ}
  {A : H2Q3K1a2Addr} {c0 c1 c2 c3 c4 e : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem₀ mem : ℕ → ℤ} {live₀ live : Set ℤ}
  {o : H2Q3KObj x hp} {z : Fin (h2QReqs x hp)} {right : Bool} {oc : ℕ}
  (hE : H2Q3K1atEnv Q ps lim P d A c0 c1 c2 c3 c4 e hn source plan b hb mem₀ mem live₀ live o z
    right oc)
include hE

set_option maxHeartbeats 4000000 in
theorem h2q3k1atr_tailPow {ρ : ℕ → ℕ} {r : Set ℤ} {T : ℕ}
    (hsub : live ⊆ r)
    (f0 : ρ 0 = o.r₀) (f2 : ρ 2 = (if right then 1 else 0)) (f4 : ρ 4 = mid x hp)
    (f5 : ρ 5 = mid x hp+outer x hp) (f6 : ρ 6 = outer x hp)
    (f10 : ρ 10 = h2q3k1aLc oc (2*(mid x hp+outer x hp)))
    (f12 : ρ 12 = h2q3k1aTb oc (2*(mid x hp+outer x hp)) o.D.count)
    (f13 : ρ 13 = h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count)
    (f24 : ρ 24 = h2q3k1atrS plan b hb) (f25 : ρ 25 = h2q3k1atrT plan b hb)
    (f26 : ρ 26 = h2q3k1aSlab z) (f27 : ρ 27 = h2q3k1aBandNo hn source z right)
    (f28 : ρ 28 = h2q3k1atrTi plan b hb right) (f29 : ρ 29 = mid x hp+outer x hp+1)
    (f30 : ρ 30 = 2) (f50 : ρ 50 = 0)
    (hT : (3+2+(17*(mid x hp+outer x hp+1)+8)) + 4 + 200 +
      ((5+2+c1*((mid x hp+outer x hp+1)*2^(mid x hp+outer x hp))) + 8 +
      ((6+2+c4*((o.D.count+1)*(h2QSites x hp+1)^4)) +
      ((6+2+c2*((o.D.count+1)*(h2QSites x hp+1)^4)) +
      (4+2+c3*((outer x hp+1)*(2^(mid x hp+outer x hp)*4^(mid x hp+outer x hp)+1))) +
      (11+2+c0*((mid x hp+outer x hp+1)*8^(mid x hp+outer x hp)))))) ≤ T) :
    IEnds lim P d (.call (A.top+3) ([13, 29, 30].map v) 50 ;; (.set 50 (k 0) ;;
      (smStmt h2q3k1atrB ;; (.call A.a1 ([4, 6, 39, 13, 32].map v) 50 ;; (.set 43 (M (v 32)) ;;
      (.call A.a4 ([0, 2, 28, 10, 40, 36].map v) 50 ;;
      (.call A.a2 ([0, 2, 26, 27, 43, 33].map v) 50 ;;
      (.call A.a3 ([4, 6, 43, 42].map v) 50 ;;
      (.call e ([4, 6, 12, 41, 42, 36, 24, 25, 13, 38, 2].map v) 50 ;; .skip)))))))))
      ⟨fun x => (ρ x : ℤ), mem⟩ r T
      (fun σ' r' => H2Q3K1atrPost (2*(mid x hp+outer x hp)) hn source plan b hb mem live o z right
        oc σ'.mem r') := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11⟩ := hE.lay
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17⟩ := hE.bnd
  have hp8 : planPairC + 8 = 332 := by norm_num [planPairC]
  unfold h2q3k1a2CatLen at l6
  unfold h2q3k1atSrcMax at l7
  unfold h2q3k1atGateMax at l8
  rw [hp8] at l8
  have hsw : (lim.space : ℤ) ≤ lim.word := hE.std.space_le
  have hword : ∀ j ≤ mid x hp+outer x hp+1, (((2:ℕ)^j : ℕ) : ℤ) ≤ lim.word := fun j hj =>
    le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)) hE.word
  have hdst : h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count+(mid x hp+outer x hp+1) ≤ lim.space := by
    omega
  have hc := h2q3k2l_pow_imeets (p := A.top+3) (d := d+1)
    (dst := h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (L := mid x hp+outer x hp+1) (b := 2)
    (μ := mem) (r := r) hE.pow hsw hdst hword
  refine IEnds.callVP2b (regs := [13, 29, 30]) hc ?_ ?_ (by have := hE.dep; omega)
    (by simp only [List.length_cons, List.length_nil, powTableTime]; omega) ?_
  · simp [f13, f29, f30]
  · intro z' hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact h2q3k1lt_abs hE.std (by omega)
    · exact h2q3k1lt_abs hE.std (by omega)
    · have := hword 1 (by omega)
      simpa using (abs_of_nonneg (by norm_num : (0:ℤ) ≤ 2)).le.trans (by simpa using this)
  · intro ret μ' r' hR σ' _ hy hmem
    obtain ⟨⟨g1, g2⟩, g3, g4⟩ := hR
    subst hmem
    have hμ : σ'.mem (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count+(mid x hp+outer x hp)) =
        ((2^(mid x hp+outer x hp) : ℕ) : ℤ) := by
      have := g1 (mid x hp+outer x hp) (by rw [h2q3k1atr_pow_len]; omega)
      simpa [powList] using this
    have hrw : (((h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count+(mid x hp+outer x hp) : ℕ) : ℤ)) ∈ r' := by
      have := g4 ((mid x hp+outer x hp : ℕ) : ℤ) (by positivity) (by push_cast; omega)
      push_cast at this ⊢
      exact this
    obtain ⟨es, ev, er⟩ := ESR.const (lim := lim) (σ := σ') (r := r') (n := 0)
      (by have := hE.std.const_le; simpa using le_trans (by norm_num) this)
    refine IEnds.seq (2 : ℕ) (Q₁ := fun σ'' r'' => σ'' = ({ σ' with
        loc := Function.update σ'.loc 50 ((k 0).val σ') } : State) ∧ r'' = r')
      (IEnds.set (x := 50) es er (by simp [Expr.cost]) ⟨rfl, rfl⟩) ?_
      (by simp only [List.length_cons, List.length_nil, powTableTime] at *; omega)
    rintro σ'' r'' ⟨rfl, hrr⟩
    rw [hrr]
    have hσ1 : ({ σ' with loc := Function.update σ'.loc 50 ((k 0).val σ') } : State) =
        (⟨ρ, σ'.mem, r'⟩ : SlSt).σ := by
      have hy' : ∀ y, y ≠ 50 → σ'.loc y = (ρ y : ℤ) := hy
      have hv0 : (k 0).val σ' = 0 := by simpa using ev
      obtain ⟨l', m'⟩ := σ'
      simp only [SlSt.σ, State.mk.injEq, and_true]
      funext y
      by_cases h : y = 50
      · subst h; simp [hv0, f50]
      · rw [Function.update_of_ne h]; exact hy' y h
    rw [hσ1]
    have h64 : 64 ≤ lim.space := by
      omega
    have h332 : 332 ≤ lim.space := by
      omega
    have hok : smOk (h2q3k1atrE A.top) lim P d lim.space h2q3k1atrB (⟨ρ, σ'.mem, r'⟩ : SlSt) :=
      h2q3k1atr_B_ok (b := A.top) (d := d) (P := P) ⟨ρ, σ'.mem, r'⟩ (mid x hp+outer x hp)
        (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (h2q3k1aLc oc (2*(mid x hp+outer x hp)))
        (2^(mid x hp+outer x hp)) f5 f13 f29 f10 rfl hμ hrw (by omega) h64 h332
        (by omega) b5
    have hBc := h2q3k1atr_B_cost (b := A.top) (⟨ρ, σ'.mem, r'⟩ : SlSt)
    refine IEnds.seq (smCost (h2q3k1atrE A.top) h2q3k1atrB (⟨ρ, σ'.mem, r'⟩ : SlSt))
      (smIEnds (h2q3k1atrE A.top) hsw h2q3k1atrB ⟨ρ, σ'.mem, r'⟩ r' (le_refl _) hok) ?_
      (by simp only [List.length_cons, List.length_nil, powTableTime] at *; omega)
    rintro σ2 r2 ⟨rfl, hr2⟩
    obtain ⟨hB0, b31', b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, hBμ, hBr⟩ :=
      h2q3k1atr_B_run A.top (⟨ρ, σ'.mem, r'⟩ : SlSt) (mid x hp+outer x hp)
        (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (h2q3k1aLc oc (2*(mid x hp+outer x hp)))
        f5 f13 f29 f10 (2^(mid x hp+outer x hp)) rfl hμ
    have key : ∀ x < 31, ((smRun (h2q3k1atrE A.top) h2q3k1atrB (⟨ρ, σ'.mem, r'⟩ : SlSt)).σ).loc x =
        (ρ x : ℤ) := fun x hx => by
      show (((smRun (h2q3k1atrE A.top) h2q3k1atrB (⟨ρ, σ'.mem, r'⟩ : SlSt)).ρ x : ℕ) : ℤ) = _
      rw [hB0 x hx]
    refine h2q3k1atr_tailCat hE ?_ ?_ ?_
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [key 0 (by norm_num), f0]
      · rw [key 2 (by norm_num), f2]
      · rw [key 4 (by norm_num), f4]
      · rw [key 6 (by norm_num), f6]
      · rw [key 10 (by norm_num), f10]
      · rw [key 12 (by norm_num), f12]
      · rw [key 13 (by norm_num), f13]
      · rw [key 24 (by norm_num), f24]
      · rw [key 25 (by norm_num), f25]
      · rw [key 26 (by norm_num), f26]
      · rw [key 27 (by norm_num), f27]
      · rw [key 28 (by norm_num), f28]
      · rw [key 29 (by norm_num), f29]
      · rw [key 30 (by norm_num), f30]; norm_num
      · exact congrArg _ b32
      · exact congrArg _ b33
      · exact congrArg _ b36
      · exact congrArg _ b38
      · exact congrArg _ b39
      · exact congrArg _ b40
      · exact congrArg _ b41
      · exact congrArg _ b42
    · have hm2 : ((smRun (h2q3k1atrE A.top) h2q3k1atrB (⟨ρ, σ'.mem, r'⟩ : SlSt)).σ).mem = σ'.mem :=
        hBμ
      have hr2' : r' ⊆ r2 := by have := hr2; rw [hBr] at this; exact this
      refine ⟨fun y hy => ?_, hsub.trans (g3.trans hr2'), ?_, ?_⟩
      · rw [hm2]
        refine g2 y ?_
        unfold h2q3k1atrEnd h2q3k1atEnd at hy
        rcases hy with hy | hy
        · exact Or.inl hy
        · right; unfold h2q3k1atScrP at hy; omega
      · rw [hm2]; exact g1
      · exact h2q3k1atr_dn (by push_cast at g4 ⊢; exact g4) hr2'
    · simp only [List.length_cons, List.length_nil, powTableTime] at *; omega

end Tails

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aBandTopRunRd` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: the driver `bTop` (the memory reads of block A)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

noncomputable section

theorem h2q3k1atr_fin_val {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {plan : Plan x hp} {b : ℕ}
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) :
    ((finProdFinEquiv.symm ⟨b,hb⟩).1.val = b/plan.shiftsR.length ∧
      (finProdFinEquiv.symm ⟨b,hb⟩).2.val = b % plan.shiftsR.length) := by
  simp [finProdFinEquiv, Fin.divNat, Fin.modNat]

section Rd

variable {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {P : Program} {d : ℕ}
  {A : H2Q3K1a2Addr} {c0 c1 c2 c3 c4 e : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem₀ mem : ℕ → ℤ} {live₀ live : Set ℤ}
  {o : H2Q3KObj x hp} {z : Fin (h2QReqs x hp)} {right : Bool} {oc : ℕ}
  (hE : H2Q3K1atEnv Q ps lim P d A c0 c1 c2 c3 c4 e hn source plan b hb mem₀ mem live₀ live o z
    right oc)
include hE

/-- The reads of block A, as a record. -/
theorem h2q3k1atr_rd : ∃ rw r1 ctx fb lp rpp : ℕ,
    H2Q3K1atrRd mem o.r₀ oc (mid x hp) o.D.count rw r1 ctx fb plan.shiftsR.length lp rpp b
      (h2q3k1atrS plan b hb) (h2q3k1atrT plan b hb) (h2q3k1aSlab z)
      (h2q3k1aBandNo hn source z right) ∧
    (o.r₀+7 < oc ∧ o.r₀+6 < oc ∧ o.r₀+1 < oc ∧ rw+1 < oc ∧ r1+1 < oc ∧ ctx+12 < oc ∧
      fb+1 < oc ∧ fb+2 < oc ∧ fb+3 < oc ∧
      lp+b/plan.shiftsR.length < oc ∧ rpp+(b-b/plan.shiftsR.length*plan.shiftsR.length) < oc) ∧
    (((o.r₀+7 : ℕ) : ℤ) ∈ live ∧ ((o.r₀+6 : ℕ) : ℤ) ∈ live ∧ ((o.r₀+1 : ℕ) : ℤ) ∈ live ∧
      ((rw+1 : ℕ) : ℤ) ∈ live ∧ ((r1+1 : ℕ) : ℤ) ∈ live ∧ ((ctx+12 : ℕ) : ℤ) ∈ live ∧
      ((fb+1 : ℕ) : ℤ) ∈ live ∧ ((fb+2 : ℕ) : ℤ) ∈ live ∧ ((fb+3 : ℕ) : ℤ) ∈ live ∧
      ((oc+7 : ℕ) : ℤ) ∈ live ∧ ((lp+b/plan.shiftsR.length : ℕ) : ℤ) ∈ live ∧
      ((rpp+(b-b/plan.shiftsR.length*plan.shiftsR.length) : ℕ) : ℤ) ∈ live ∧
      ((oc+5 : ℕ) : ℤ) ∈ live ∧ ((oc+6 : ℕ) : ℤ) ∈ live) ∧
    plan.shiftsL.length ≤ 2^mid x hp ∧ plan.shiftsR.length ≤ 2^mid x hp := by
  obtain ⟨F, hRm, hRl⟩ := h2q3k1atr_facts hE.pre
  obtain ⟨hRec, hStd, hfr, hsp, hW, hbel, hlv⟩ := hE.pre
  have hseg := hRec.1
  have hden := hRec.2.1
  have hbR : 0 < plan.shiftsR.length := by
    rcases Nat.eq_zero_or_pos plan.shiftsR.length with h | h
    · rw [h] at hb; omega
    · exact h
  have hbL : 0 < plan.shiftsL.length := by
    rcases Nat.eq_zero_or_pos plan.shiftsL.length with h | h
    · rw [h] at hb; omega
    · exact h
  have hdiv : b/plan.shiftsR.length < plan.shiftsL.length :=
    Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hb)
  have hmod : b % plan.shiftsR.length < plan.shiftsR.length := Nat.mod_lt _ hbR
  have hsub : b - b/plan.shiftsR.length*plan.shiftsR.length = b % plan.shiftsR.length := by
    have := Nat.mod_add_div b plan.shiftsR.length
    rw [mul_comm (b/plan.shiftsR.length)]
    omega
  obtain ⟨hv1, hv2⟩ := h2q3k1atr_fin_val hb
  have hfb6 := F.b3
  have hb7 := F.b7
  have hb8 := F.b8
  have hb4 := F.b4
  have hb5 := F.b5
  obtain ⟨hb91, hb92, hb93⟩ := F.b9
  have hk := hE.key
  have hk0 : mem (oc+5) = (h2q3k1aSlab z : ℤ) := by simpa using hk.1 0 (by simp)
  have hk1 : mem (oc+6) = (h2q3k1aBandNo hn source z right : ℤ) := by simpa using hk.1 1 (by simp)
  have hk2 : mem (oc+7) = (b : ℤ) := by simpa using hk.1 2 (by simp)
  have hl5 : ((oc+5 : ℕ) : ℤ) ∈ live := by simpa using hk.2 0 (by norm_num) (by norm_num)
  have hl6 : ((oc+6 : ℕ) : ℤ) ∈ live := by have := hk.2 1 (by norm_num) (by norm_num); push_cast at this ⊢; rwa [add_assoc, show ((5:ℤ)+1) = 6 by norm_num] at this
  have hl7 : ((oc+7 : ℕ) : ℤ) ∈ live := by have := hk.2 2 (by norm_num) (by norm_num); push_cast at this ⊢; rwa [add_assoc, show ((5:ℤ)+2) = 7 by norm_num] at this
  have hM : mem (o.r₀+7) = (mid x hp : ℤ) := by
    rw [hbel _ (by omega)]
    simpa using hseg 7 (by simp)
  have hc : mem (o.r₀+6) = (o.D.count : ℤ) := by
    rw [hbel _ (by omega)]
    simpa using hseg 6 (by simp)
  have hr7 : ((o.r₀+7 : ℕ) : ℤ) ∈ live := by
    have := hlv (hden 7 (by norm_num) (by norm_num)); simpa using this
  have hr6 : ((o.r₀+6 : ℕ) : ℤ) ∈ live := by
    have := hlv (hden 6 (by norm_num) (by norm_num)); simpa using this
  have hsL := (F.hSL (b/plan.shiftsR.length) hdiv)
  have hsR := (F.hSR (b % plan.shiftsR.length) hmod)
  refine ⟨F.rw, F.r1, F.ctx, F.fb, F.lp, F.rpp, ?_, ?_, ?_, F.b10.1, F.b10.2⟩
  · refine ⟨hM, hc, F.hrw.1, F.hr1.1, F.hctx.1, F.hfb.1, hRm, F.hlp.1, F.hrpp.1, hk2, ?_, ?_, hk0, hk1⟩
    · rw [hsL.1]
      simp [h2q3k1atrS, List.getD_eq_getElem?_getD, hv1, List.getElem?_eq_getElem hdiv]
    · rw [hsub, hsR.1]
      simp [h2q3k1atrT, List.getD_eq_getElem?_getD, hv2, List.getElem?_eq_getElem hmod]
  · refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega⟩
  · refine ⟨hr7, hr6, F.hrw.2, F.hr1.2, F.hctx.2, F.hfb.2, hRl, F.hlp.2, F.hrpp.2, hl7, hsL.2, ?_,
      hl5, hl6⟩
    rw [hsub]; exact hsR.2

end Rd

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aBandTopRunMain` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: the driver `bTop` (block A, then the tails)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

noncomputable section

section Main

variable {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {P : Program} {d : ℕ}
  {A : H2Q3K1a2Addr} {c0 c1 c2 c3 c4 e : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem₀ mem : ℕ → ℤ} {live₀ live : Set ℤ}
  {o : H2Q3KObj x hp} {z : Fin (h2QReqs x hp)} {right : Bool} {oc : ℕ}
  (hE : H2Q3K1atEnv Q ps lim P d A c0 c1 c2 c3 c4 e hn source plan b hb mem₀ mem live₀ live o z
    right oc)
include hE

theorem H2Q3K1atEnv.ceil : mid x hp+outer x hp = h2q3k1ltCeil (mid x hp) :=
  h2q3k1lt_uniq (pcCeil_facts (mid x hp) _ (pcW_eq x hp)).1

theorem H2Q3K1atEnv.wordN {n : ℕ} (h : n ≤ 2^(20*(mid x hp+outer x hp)+16)) :
    (n : ℤ) ≤ lim.word :=
  le_trans (by exact_mod_cast h) hE.word

theorem H2Q3K1atEnv.wordN'' {L : ℕ} (hL : mid x hp+outer x hp = L) {n : ℕ} (h : n ≤ 2^(20*L+16)) :
    (n : ℤ) ≤ lim.word := by
  subst hL; exact hE.wordN h

set_option maxHeartbeats 8000000 in
theorem h2q3k1atr_main {T : ℕ}
    (hb0 : P[A.top]? = some (h2q3k1atrBody A.top e A.a1 A.a2 A.a3 A.a4))
    (hP1 : P[A.top+1]? = some pcCeilBody) (hP2 : P[A.top+2]? = some h2q3sDivBody)
    (hT : (300+10*((mid x hp)+outer x hp)+40*((mid x hp)+1)) +
      ((3+2+(17*((mid x hp)+outer x hp+1)+8)) + 4 + 200 +
      ((5+2+c1*(((mid x hp)+outer x hp+1)*2^((mid x hp)+outer x hp))) + 8 +
      ((6+2+c4*((o.D.count+1)*(h2QSites x hp+1)^4)) +
      ((6+2+c2*((o.D.count+1)*(h2QSites x hp+1)^4)) +
      (4+2+c3*((outer x hp+1)*(2^((mid x hp)+outer x hp)*4^((mid x hp)+outer x hp)+1))) +
      (11+2+c0*(((mid x hp)+outer x hp+1)*8^((mid x hp)+outer x hp))))))) ≤ T) :
    IMeets lim P A.top d [(o.r₀ : ℤ),(z.val : ℤ),(if right then 1 else 0),(oc : ℤ)] mem live T
      (fun _ μ' r' => H2Q3K1atrPost (2*((mid x hp)+outer x hp)) hn source plan b hb mem live o z right
        oc μ' r') := by
  obtain ⟨rw, r1, ctx, fb, lp, rpp, hRd, hlt, hliv, hL10, hR10⟩ := h2q3k1atr_rd hE
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11⟩ := hE.lay
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17⟩ := hE.bnd
  have hL := hE.ceil
  have hcnt := hE.cnt
  have hsw : (lim.space : ℤ) ≤ lim.word := hE.std.space_le
  set L := (mid x hp)+outer x hp with hLdef
  set R := plan.shiftsR.length with hRdef
  have hM2 : 2^(mid x hp) ≤ 2^L := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hL12 : L+1 ≤ 2^L := Nat.lt_two_pow_self
  have hp16 : 2^(20*L+16) = 2^(20*L)*65536 := by rw [pow_add]; norm_num
  have hLP : 2^L ≤ 2^(20*L) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h12 : 4^L ≤ 12^L := Nat.pow_le_pow_left (by norm_num) _
  have h4 : 2^L*2^L = 4^L := h2q3k1atr_pw4 L
  have hbR : 1 ≤ R := by
    rcases Nat.eq_zero_or_pos R with h | h
    · rw [h] at hb; omega
    · exact h
  have hbb : b < R*2^(mid x hp) := by
    have := Nat.mul_le_mul_right R hL10
    rw [Nat.mul_comm R]
    exact lt_of_lt_of_le hb this
  have hbbL : b < 4^L := by
    have h1 : R*2^(mid x hp) ≤ 2^L*2^L := Nat.mul_le_mul (le_trans hR10 hM2) hM2
    omega
  have hlc : 64 ≤ (2*L+8)^2 := by
    have h8 : 8 ≤ 2*L+8 := by omega
    rw [sq]; exact Nat.mul_le_mul h8 h8
  have hlc2 : 2*L+8 ≤ (2*L+8)^2 := Nat.le_self_pow (by norm_num) _
  have hW6 := b6
  have hb4' := b4
  unfold h2q3k1aWk h2q3k1aTab h2q3k1aTb h2q3k1aLc at hW6
  unfold h2q3k1aLc at hb4'
  have e1 : (L+L+8)*(L+L+8) = (2*L+8)^2 := by ring
  have e2 : (L+L)*(L+L) = (2*L)*(2*L) := by ring
  have hspW : ∀ n, n ≤ lim.space → n ≤ lim.space := fun n h => h
  have h2L12 : 2^L ≤ 12^L := Nat.pow_le_pow_left (by norm_num) _
  have hRs : R ≤ lim.space := by omega
  have hbbs : b ≤ lim.space := by omega
  have hceilW : ((20000*(h2q3k1ltCeil (mid x hp)+1) : ℕ) : ℤ) ≤ lim.word := by
    rw [← hL]; exact hE.wordN'' hLdef.symm (by omega)
  have hw2 : ((2*(R*2^(mid x hp)) : ℕ) : ℤ) ≤ lim.word := by
    have h1 : R*2^(mid x hp) ≤ 2^L*2^L := Nat.mul_le_mul (le_trans hR10 hM2) hM2
    have h2 : 4^L ≤ 2^(20*L) := by
      rw [← h4, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact hE.wordN'' hLdef.symm (by omega)
  have hMw : ((mid x hp) : ℤ) ≤ lim.word := hE.wordN'' hLdef.symm (by omega)
  have hok := h2q3k1atr_A_ok (lim := lim) (P := P) (d := d) A.top o.r₀ z.val (if right then 1 else 0)
    oc (mid x hp) o.D.count rw r1 ctx fb R lp rpp b (h2q3k1atrS plan b hb) (h2q3k1atrT plan b hb)
    (h2q3k1aSlab z) (h2q3k1aBandNo hn source z right) mem live hRd hE.std (by have := hE.dep; omega)
    hP1 hP2 hsw hceilW (by omega) hbb hw2 hMw (by rw [← hL]; omega)
    (by rw [← hL]; omega) (by rw [← hL]; omega) (by omega) hbbs hRs
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    hliv.1 hliv.2.1 hliv.2.2.1 hliv.2.2.2.1 hliv.2.2.2.2.1 hliv.2.2.2.2.2.1 hliv.2.2.2.2.2.2.1
    hliv.2.2.2.2.2.2.2.1 hliv.2.2.2.2.2.2.2.2.1 hliv.2.2.2.2.2.2.2.2.2.1
    hliv.2.2.2.2.2.2.2.2.2.2.1 hliv.2.2.2.2.2.2.2.2.2.2.2.1 hliv.2.2.2.2.2.2.2.2.2.2.2.2.1
    hliv.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsub : b - b/R*R = b % R := by
    have := Nat.mod_add_div b R
    rw [mul_comm (b/R)]
    omega
  obtain ⟨hv1, hv2⟩ := h2q3k1atr_fin_val hb
  have hcost := h2q3k1atr_A_cost A.top o.r₀ z.val (if right then 1 else 0) oc (mid x hp) o.D.count
    rw r1 ctx fb R lp rpp b (h2q3k1atrS plan b hb) (h2q3k1atrT plan b hb) (h2q3k1aSlab z)
    (h2q3k1aBandNo hn source z right) mem live hRd
  have hrun := h2q3k1atr_A_run A.top o.r₀ z.val (if right then 1 else 0) oc (mid x hp) o.D.count
    rw r1 ctx fb R lp rpp b (h2q3k1atrS plan b hb) (h2q3k1atrT plan b hb) (h2q3k1aSlab z)
    (h2q3k1aBandNo hn source z right) mem live hRd
  dsimp only at hrun
  rw [← hL] at hcost
  obtain ⟨h0, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
    h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h50, hμ, hr⟩ := hrun
  refine IMeets.of_body hb0 ?_
  unfold h2q3k1atrBody
  have hσ0 : (⟨frame [(o.r₀ : ℤ),(z.val : ℤ),(if right then 1 else 0),(oc : ℤ)], mem⟩ : State) =
      (m3init [o.r₀, z.val, (if right then 1 else 0), oc] mem live).σ := by
    rw [m3init_σ]; cases right <;> rfl
  rw [hσ0]
  refine IEnds.seq _ (smIEnds (h2q3k1atrE A.top) hsw (h2q3k1atrA A.top)
    (m3init [o.r₀, z.val, (if right then 1 else 0), oc] mem live) live (le_refl _) hok) ?_
    (by omega)
  rintro σ1 r1' ⟨rfl, hr1⟩
  have hst : (smRun (h2q3k1atrE A.top) (h2q3k1atrA A.top)
      (m3init [o.r₀, z.val, (if right then 1 else 0), oc] mem live)).σ =
      (⟨fun y => ((smRun (h2q3k1atrE A.top) (h2q3k1atrA A.top)
        (m3init [o.r₀, z.val, (if right then 1 else 0), oc] mem live)).ρ y : ℤ), mem⟩ : State) := by
    show (⟨_, (smRun (h2q3k1atrE A.top) (h2q3k1atrA A.top)
      (m3init [o.r₀, z.val, (if right then 1 else 0), oc] mem live)).μ⟩ : State) = _
    rw [hμ]
  rw [hst]
  refine h2q3k1atr_tailPow hE (hr1.trans' (by rw [hr])) h0 h2 h4 (h5.trans hL.symm) ?_ ?_ ?_ ?_ h24 h25 h26 h27
    ?_ ?_ h30 h50 ?_
  · rw [h6, ← hL]; omega
  · rw [h10, ← hL]; unfold h2q3k1aLc; ring
  · rw [h12, ← hL]; unfold h2q3k1aTb h2q3k1aLc; ring
  · rw [h13, ← hL]; unfold h2q3k1aWk h2q3k1aTab h2q3k1aTb h2q3k1aLc; ring
  · rw [h28]; cases right <;> simp [h2q3k1atrTi, hv1, hv2, hsub] <;> rfl
  · rw [h29, ← hL]
  · have key : (3+2+(17*(L+1)+8)) + 4 + 200 +
      ((5+2+c1*((L+1)*2^L)) + 8 +
      ((6+2+c4*((o.D.count+1)*(h2QSites x hp+1)^4)) +
      ((6+2+c2*((o.D.count+1)*(h2QSites x hp+1)^4)) +
      (4+2+c3*((outer x hp+1)*(2^L*4^L+1))) +
      (11+2+c0*((L+1)*8^L))))) ≤ T - smCost (h2q3k1atrE A.top) (h2q3k1atrA A.top)
        (m3init [o.r₀, z.val, (if right then 1 else 0), oc] mem live) := by omega
    exact key

end Main

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aBandTopRunTime` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: the driver `bTop` (the time bound)
-/

namespace APSPResearch
namespace Frontier

set_option autoImplicit false

theorem h2q3k1atr_time (c0 c1 c2 c3 c4 M outer cnt S : ℕ) (hS : S = 2*(M+outer))
    (hcnt : 12^(M+outer) ≤ cnt) :
    (300+10*(M+outer)+40*(M+1)) +
      ((3+2+(17*(M+outer+1)+8)) + 4 + 200 +
      ((5+2+c1*((M+outer+1)*2^(M+outer))) + 8 +
      ((6+2+c4*((cnt+1)*(S+1)^4)) +
      ((6+2+c2*((cnt+1)*(S+1)^4)) +
      (4+2+c3*((outer+1)*(2^(M+outer)*4^(M+outer)+1))) +
      (11+2+c0*((M+outer+1)*8^(M+outer))))))) ≤
      (1000*(c0+c1+c2+c3+c4+1))*((cnt+1)*(S+1)^4) := by
  set L := M+outer with hL
  have h2 : 2^L ≤ 12^L := Nat.pow_le_pow_left (by norm_num) _
  have h8 : 8^L ≤ 12^L := Nat.pow_le_pow_left (by norm_num) _
  have h28 : 2^L*4^L = 8^L := by rw [← mul_pow]; norm_num
  set Y := (cnt+1)*(S+1)^4 with hY
  set Z := (S+1)*(cnt+1) with hZ
  have hS1 : S+1 ≤ (S+1)^4 := Nat.le_self_pow (by norm_num) _
  have hZY : Z ≤ Y := by rw [hZ, mul_comm]; exact Nat.mul_le_mul_left _ hS1
  have hZ1 : S+1 ≤ Z := Nat.le_mul_of_pos_right _ (by omega)
  have t1 : (L+1)*2^L ≤ Z := Nat.mul_le_mul (by omega) (by omega)
  have t3 : (outer+1)*(2^L*4^L+1) ≤ Z := Nat.mul_le_mul (by omega) (by omega)
  have t4 : (L+1)*8^L ≤ Z := Nat.mul_le_mul (by omega) (by omega)
  have b1 : c1*((L+1)*2^L) ≤ c1*Y := Nat.mul_le_mul_left _ (t1.trans hZY)
  have b3 : c3*((outer+1)*(2^L*4^L+1)) ≤ c3*Y := Nat.mul_le_mul_left _ (t3.trans hZY)
  have b4 : c0*((L+1)*8^L) ≤ c0*Y := Nat.mul_le_mul_left _ (t4.trans hZY)
  have hc : 300+10*L+40*(M+1)+(3+2+(17*(L+1)+8)+4+200+(5+2+8+(6+2)+(6+2)+(4+2)+(11+2))) ≤ 1000*Y := by
    omega
  nlinarith [b1, b3, b4, hc]

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aBandTopRunDone` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: the driver `bTop` (the word bounds of the key, and the assembly)

`h2q3k1at_run_done : type_of% @h2q3k1at_run` is proved here. It depends on the (unproved) glue
of `BandTopGlue` only through `h2q3k1atr_tailCells`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

noncomputable section

theorem h2q3k1atr_slab_le {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (hs : 1 ≤ x.s) (hpn : x.p ≤ x.n) (hsp : (x.s*x.p)^4 ≤ x.n) {lim : Limits}
    (hW : ((h2Q3KW x : ℕ) : ℤ) ≤ lim.word) (z : Fin (h2QReqs x hp)) :
    ((h2q3k1aSlab z : ℕ) : ℤ) ≤ lim.word := by
  refine le_trans ?_ hW
  have h1 := h2q3k1tp_pow_mul_le x hp hpn hsp 0 3 (by norm_num) (by norm_num)
  have h2 := h2q3wr_len_le hn hs
  have h3 : (finProdFinEquiv.symm z).1.val < x.len := (finProdFinEquiv.symm z).1.isLt
  have h4 : h2q3k1aSlab z ≤ (finProdFinEquiv.symm z).1.val := Nat.div_le_self _ _
  have h5 : x.n^3 ≤ (x.n+1)^3 := Nat.pow_le_pow_left (by omega) _
  simp only [zero_mul, pow_zero, one_mul] at h1
  exact_mod_cast (by omega : h2q3k1aSlab z ≤ h2Q3KW x)

theorem h2q3k1atr_bn_le {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (hpn : x.p ≤ x.n) (hsp : (x.s*x.p)^4 ≤ x.n) {lim : Limits}
    (hW : ((h2Q3KW x : ℕ) : ℤ) ≤ lim.word) (source : ℕ → ℤ) (z : Fin (h2QReqs x hp))
    (right : Bool) : ((h2q3k1aBandNo hn source z right : ℕ) : ℤ) ≤ lim.word := by
  refine le_trans ?_ hW
  have h1 := h2q3k1tp_pow_mul_le x hp hpn hsp 0 2 (by norm_num) (by norm_num)
  simp only [zero_mul, pow_zero, one_mul] at h1
  have hside : (oracleUnitPackedLayout x (finProdFinEquiv.symm z).1.val hp).side ≤ x.n :=
    le_trans (oracleUnitSide_bounds hp).2.1 hpn
  have hb : ∀ q : Fin x.n × Fin (oracleUnitPackedLayout x (finProdFinEquiv.symm z).1.val hp).side,
      (finProdFinEquiv q).val < x.n*x.n := fun q =>
    lt_of_lt_of_le (finProdFinEquiv q).isLt (Nat.mul_le_mul_left _ hside)
  have h5 : x.n*x.n ≤ (x.n+1)^2 := by nlinarith
  unfold h2q3k1aBandNo
  simp only []
  have key : ∀ (v w : ℕ), v < x.n*x.n → v/w ≤ h2Q3KW x := fun v w hv =>
    le_trans (Nat.div_le_self _ _) (by omega)
  split_ifs
  · exact_mod_cast key _ _ (hb _)
  · exact_mod_cast key _ _ (hb _)

set_option maxHeartbeats 4000000 in
/-- (run) The driver, with `cells` installed after it. -/
theorem h2q3k1at_run_done : type_of% @h2q3k1at_run := by
  intro Q ps c0 c1 c2 c3 c4 X
  refine ⟨1000*(c0+c1+c2+c3+c4+1), ⟨{
    lib := fun A => h2q3k1atrLib A.top (A.top+4+X.ent 0) A.a1 A.a2 A.a3 A.a4 (X.lib (A.top+4+X.ent 0))
    len := 4+X.len
    hlen := fun A => by simp [h2q3k1atrLib, X.hlen]; omega
    ent := ![0]
    spec := ?_ }⟩⟩
  intro A P base hown hinst hNeed A' hA'
  have hA : A.top = base := by simpa using hown 0
  subst hA
  obtain ⟨hCat, hSrc, hFwht, hGate⟩ := hNeed
  obtain ⟨hb0, hP1, hP2, hP3, hX⟩ := h2q3k1atrLib_installed (P := P) hinst
  have hcells := X.spec (A.top+4+X.ent 0) P (A.top+4) (fun i => by
    have : i = 0 := Subsingleton.elim _ _
    subst this; rfl) hX trivial
  intro hpc lim d x _ hp hn source plan b hb mem₀ mem live₀ live o z right oc hPre hLoc hKey
  rw [hA']
  obtain ⟨hPre2, hdep⟩ := h2q3k1a2_pre hPre
  obtain ⟨hs1, hpn, hsp⟩ := h2q3kw_of_rec hPre2.1
  have hE : H2Q3K1atEnv Q ps lim P d A c0 c1 c2 c3 c4 (A.top+4+X.ent 0) hn source plan b hb mem₀ mem
      live₀ live o z right oc :=
    { pre := hPre2, dep := hdep, hpc := hpc, loc := hLoc, key := hKey, pow := hP3, cat := hCat,
      src := hSrc, fwht := hFwht, gate := hGate, cells := hcells
      slabW := h2q3k1atr_slab_le hn hs1 hpn hsp hPre2.2.2.2.2.1 z
      bnW := h2q3k1atr_bn_le hn hpn hsp hPre2.2.2.2.2.1 source z right }
  have hT := h2q3k1atr_time c0 c1 c2 c3 c4 (mid x hp) (outer x hp) o.D.count (h2QSites x hp)
    hE.sites hE.cnt
  have hm := h2q3k1atr_main hE hb0 hP1 hP2 hT
  refine hm.mono le_rfl ?_
  rintro _ μ' r' h
  rw [hE.sites]
  exact h


end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_EmitLabelsWrapRun` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 emit, labels: the wrapper run
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem l2wl_wrap_iends {ps : PlanStage} {P : Program} {pQ pC b : ℕ} {lim : Limits} {d : ℕ}
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
    {plan : Plan x hp} {gh : L2Ghost} {mem : ℕ → ℤ} {live : Set ℤ}
    {r fr pr bt tab Tq scr : ℕ} {D : List (L2WJob (mid x hp) (outer x hp))}
    (hCp : P[pC]? = some copyBody) (hInstL : Installed P b (l2wlLib b)) (hd : d+1 < lim.depth)
    (hLaid : L2LaidAt ps lim x hp source plan gh mem live gh.lay) (hlay : gh.lay+11 ≤ r)
    (hRec : Seg mem r [(fr : ℤ),(pr : ℤ),(bt : ℤ),(gh.lay : ℤ),
      ((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card : ℤ)])
    (hRecL : oracleLightDenseSpan live r 5) (hrfr : r+5 ≤ fr) (hprl : gh.lay+11 ≤ pr) (hpr : pr < r)
    (hSegP : Seg mem pr [(r : ℤ),(tab : ℤ),(D.length : ℤ),(gh.lay : ℤ),
      ((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card : ℤ)])
    (hSpP : oracleLightDenseSpan live pr 5) (hpt : pr+5 ≤ tab) (htr : tab+8*D.length ≤ r)
    (hSpT : oracleLightDenseSpan live tab (8*D.length))
    (hQ : IMeets lim P pQ (d+1) [(gh.lay : ℤ),(fr : ℤ)] mem live Tq
      (fun ret μ' live' => ∃ pg f : ℕ, ret = (pg : ℤ) ∧ fr ≤ pg ∧ fr ≤ f ∧ f ≤ fr+scr ∧
        live ⊆ live' ∧ (∀ z < fr, μ' z = mem z) ∧ L2WBVPreAt x hp μ' live' pg f))
    (hOkE : ∀ f, fr ≤ f → f ≤ fr+scr →
      (l2wpNeed (foldedScratchOracleTask.pars x)).Ok lim (f+12+8*D.length) (d+1))
    (hfit : ∀ f, f ≤ fr+scr → f+12+8*D.length ≤ lim.space)
    (hsp : (lim.space : ℤ) ≤ lim.word) (hW : (100 : ℤ) ≤ lim.word) :
    IEnds lim P d (l2wlWrapBody pQ pC (b+14)) ⟨frame [0,(r : ℤ),(fr : ℤ)],mem⟩ live
      (Tq+copyTime 5+copyTime (8*D.length)+l2wlEntryTime x hp+600)
      (fun σ' r' => ∃ f srt xi : ℕ, fr ≤ f ∧ f ≤ fr+scr ∧
        L2wlWrapPost x hp hn source gh.lay bt fr D.length tab mem live f srt xi σ' r') := by
  have hfr0 := hfit fr (by omega)
  have hw : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsp
  have hc : ∀ n : ℕ, n ≤ 100 → (n : ℤ) ≤ lim.word := fun n hn => le_trans (by exact_mod_cast hn) hW
  have m1 : mem (r+1) = (pr : ℤ) := by simpa using hRec 1 (by simp)
  have m2 : mem (r+2) = (bt : ℤ) := by simpa using hRec 2 (by simp)
  have m3 : mem (r+3) = (gh.lay : ℤ) := by simpa using hRec 3 (by simp)
  have m4 : mem (r+4) = ((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card : ℤ) := by
    simpa using hRec 4 (by simp)
  have lr : ∀ i < 5, ((r+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := hRecL i (by positivity) (by exact_mod_cast hi); push_cast; exact this
  have mt1 : mem (pr+1) = (tab : ℤ) := by simpa using hSegP 1 (by simp)
  have mt2 : mem (pr+2) = (D.length : ℤ) := by simpa using hSegP 2 (by simp)
  have lp : ∀ i < 5, ((pr+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := hSpP i (by positivity) (by exact_mod_cast hi); push_cast; exact this
  set card := (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card with hcard
  let vals1 : List ℕ := [0,r,fr,pr,gh.lay,card,bt]
  have R0 : L2wpRegsAt vals1 3 (frame [0,(r : ℤ),(fr : ℤ)]) := by
    intro y h1 h2; interval_cases y <;> rfl
  refine l2wp_setR (w := pr) R0 (IPR.load (IPR.addN (R0.ipr 1 (by decide) (by decide) (w := r) rfl)
    (IPR.const (hc 1 (by norm_num))) (hw _ (by omega))) (by omega) m1 (lr 1 (by norm_num))) rfl
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ3 R3 n3 => ?_
  refine l2wp_setR (w := gh.lay) R3 (IPR.load (IPR.addN (R3.ipr 1 (by decide) (by decide) (w := r) rfl)
    (IPR.const (hc 3 (by norm_num))) (hw _ (by omega))) (by omega) (by rw [n3]; exact m3)
    (lr 3 (by norm_num))) rfl (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ4 R4 n4 => ?_
  refine l2wp_setR (w := card) R4 (IPR.load (IPR.addN (R4.ipr 1 (by decide) (by decide) (w := r) rfl)
    (IPR.const (hc 4 (by norm_num))) (hw _ (by omega))) (by omega) (by rw [n4,n3]; exact m4)
    (lr 4 (by norm_num))) rfl (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ5 R5 n5 => ?_
  refine l2wp_setR (w := bt) R5 (IPR.load (IPR.addN (R5.ipr 1 (by decide) (by decide) (w := r) rfl)
    (IPR.const (hc 2 (by norm_num))) (hw _ (by omega))) (by omega) (by rw [n5,n4,n3]; exact m2)
    (lr 2 (by norm_num))) rfl (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ6 R6 n6 => ?_
  have n6' : σ6.mem = mem := by rw [n6,n5,n4,n3]
  have hQ6 := hQ
  rw [← n6'] at hQ6
  refine IEnds.callI hQ6 (.cons (R6.ipr 4 (by decide) (by decide) (w := gh.lay) rfl)
    (.cons (R6.ipr 2 (by decide) (by decide) (w := fr) rfl) .nil)) (by omega) (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega)
    ?_
  rintro ret μ1 r1 ⟨pg,f,hret,hpg,hf1,hf2,hlv,hsm,hPre⟩ σ7 a7 o7 n7
  subst hret
  obtain ⟨g1,g2,sc,hSeg,hSp,hle,hG1,hG,hS⟩ := hPre
  have hfs := hfit f hf2
  have hμ1 : σ7.mem = μ1 := n7
  have mg0 : μ1 pg = (f : ℤ) := by simpa using hSeg 0 (by simp)
  have mg2 : μ1 (pg+2) = (g2 : ℤ) := by simpa using hSeg 2 (by simp)
  have mg3 : μ1 (pg+3) = (sc : ℤ) := by simpa using hSeg 3 (by simp)
  have lg : ∀ i < 4, ((pg+i : ℕ) : ℤ) ∈ r1 := fun i hi => by
    have := hSp i (by positivity) (by exact_mod_cast hi); push_cast; exact this
  have mt1' : μ1 (pr+1) = (tab : ℤ) := by rw [hsm _ (by omega),n6']; exact mt1
  have mt2' : μ1 (pr+2) = (D.length : ℤ) := by rw [hsm _ (by omega),n6']; exact mt2
  have lp1 : ∀ i < 5, ((pr+i : ℕ) : ℤ) ∈ r1 := fun i hi => hlv (lp i hi)
  let vals2 : List ℕ := [0,r,fr,pr,gh.lay,card,bt,pg,f,g2,sc,tab,D.length,f+7,f+12,f+12+8*D.length]
  have R7 : L2wpRegsAt vals2 8 σ7.loc := by
    intro y h1 h2
    by_cases hy : y = 7
    · subst hy; rw [a7]; rfl
    · rw [o7 y hy]; rw [R6 y h1 (by omega)]
      interval_cases y <;> first | rfl | omega
  have T1 := hfit f hf2
  have hs7 : pg+4 ≤ lim.space := by omega
  refine l2wp_setR (w := f) R7 (IPR.load (R7.ipr 7 (by decide) (by decide) (w := pg) rfl)
    (by omega) (by rw [hμ1]; exact mg0) (by simpa using lg 0 (by norm_num))) rfl
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ8 R8 n8 => ?_
  refine l2wp_setR (w := g2) R8 (IPR.load (IPR.addN (R8.ipr 7 (by decide) (by decide) (w := pg) rfl)
    (IPR.const (hc 2 (by norm_num))) (hw _ (by omega))) (by omega) (by rw [n8,hμ1]; exact mg2)
    (by simpa using lg 2 (by norm_num))) rfl
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ9 R9 n9 => ?_
  refine l2wp_setR (w := sc) R9 (IPR.load (IPR.addN (R9.ipr 7 (by decide) (by decide) (w := pg) rfl)
    (IPR.const (hc 3 (by norm_num))) (hw _ (by omega))) (by omega) (by rw [n9,n8,hμ1]; exact mg3)
    (by simpa using lg 3 (by norm_num))) rfl
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ10 R10 n10 => ?_
  have n10' : σ10.mem = μ1 := by rw [n10,n9,n8,hμ1]
  refine l2wp_setR (w := tab) R10 (IPR.load (IPR.addN (R10.ipr 3 (by decide) (by decide) (w := pr) rfl)
    (IPR.const (hc 1 (by norm_num))) (hw _ (by omega))) (by omega) (by rw [n10']; exact mt1')
    (lp1 1 (by norm_num))) rfl
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ11 R11 n11 => ?_
  refine l2wp_setR (w := D.length) R11 (IPR.load (IPR.addN (R11.ipr 3 (by decide) (by decide) (w := pr) rfl)
    (IPR.const (hc 2 (by norm_num))) (hw _ (by omega))) (by omega) (by rw [n11,n10']; exact mt2')
    (lp1 2 (by norm_num))) rfl
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ12 R12 n12 => ?_
  refine l2wp_setR (w := f+7) R12 (IPR.addN (R12.ipr 8 (by decide) (by decide) (w := f) rfl)
    (IPR.const (hc 7 (by norm_num))) (hw _ (by omega))) rfl
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ13 R13 n13 => ?_
  refine l2wp_setR (w := f+12) R13 (IPR.addN (R13.ipr 8 (by decide) (by decide) (w := f) rfl)
    (IPR.const (hc 12 (by norm_num))) (hw _ (by omega))) rfl
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ14 R14 n14 => ?_
  refine l2wp_setR (w := f+12+8*D.length) R14 (IPR.addN (R14.ipr 14 (by decide) (by decide) (w := f+12) rfl)
    (IPR.mulN (IPR.const (n := 8) (hc 8 (by norm_num))) (R14.ipr 12 (by decide) (by decide) (w := D.length) rfl)
      (hw _ (by omega))) (hw _ (by omega))) rfl
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ15 R15 n15 => ?_
  have n15' : σ15.mem = μ1 := by rw [n15,n14,n13,n12,n11,n10']
  have hs5 : pr+5 ≤ lim.space := by omega
  have hcpy1 := copy_imeets (P := P) (lim := lim) (d := d+1) (p := pC) (src := pr) (dst := f+7) (n := 5)
    (μ := σ15.mem) (r := r1) hCp hsp (by omega) (by omega) (Or.inl (by omega))
    (fun i h1 h2 => hlv (hSpP i h1 (by exact_mod_cast h2)))
  have hargs1 : List.Forall₂ (IPR lim σ15 r1) [v 3,v 13,k 5] [(pr : ℤ),((f+7 : ℕ) : ℤ),(5 : ℕ)] :=
    .cons (R15.ipr 3 (by decide) (by decide) (w := pr) rfl)
      (.cons (R15.ipr 13 (by decide) (by decide) (w := f+7) rfl)
        (.cons (IPR.const (n := 5) (hc 5 (by norm_num))) .nil))
  refine IEnds.callI hcpy1 hargs1 (by omega)
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,copyTime]; omega) ?_
  rintro ret μ2 r2 ⟨hc1,hso1,hsub1,hdn1⟩ σ16 a16 o16 n16
  have R16 : L2wpRegsAt vals2 16 σ16.loc := fun y h1 h2 => by rw [o16 y (by omega)]; exact R15 y h1 h2
  have R16' : ∀ σ' : State, σ'.loc = σ16.loc → L2wpRegsAt vals2 16 σ'.loc := fun σ' h => by
    rw [h]; exact R16
  refine IEnds.storeI (b := f+7+1) (IPR.addN (R16.ipr 13 (by decide) (by decide) (w := f+7) rfl)
    (IPR.const (n := 1) (hc 1 (by norm_num))) (hw _ (by omega)))
    (R16.ipr 14 (by decide) (by decide) (w := f+12) rfl) (by omega)
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ17 l17 m17 f17 => ?_
  have R17 := R16' σ17 l17
  have hdisj : ∀ i < 8*D.length, ((tab+i : ℕ) : ℤ) ∈ r2 := fun i hi =>
    hsub1 (hlv (hSpT i (by positivity) (by exact_mod_cast hi)))
  have hs8 : tab+8*D.length ≤ r := by omega
  have hcpy2 := copy_imeets (P := P) (lim := lim) (d := d+1) (p := pC) (src := tab) (dst := f+12)
    (n := 8*D.length) (μ := σ17.mem) (r := insert ((f+7+1 : ℕ) : ℤ) r2) hCp hsp (by omega) (by omega)
    (Or.inl (by omega))
    (fun i h1 h2 => Set.mem_insert_of_mem _ (hsub1 (hlv (hSpT i h1 (by exact_mod_cast h2)))))
  have hargs2 : List.Forall₂ (IPR lim σ17 (insert ((f+7+1 : ℕ) : ℤ) r2)) [v 11,v 14,k 8 *' v 12]
      [(tab : ℤ),((f+12 : ℕ) : ℤ),((8*D.length : ℕ) : ℤ)] :=
    .cons (R17.ipr 11 (by decide) (by decide) (w := tab) rfl)
      (.cons (R17.ipr 14 (by decide) (by decide) (w := f+12) rfl)
        (.cons (IPR.mulN (IPR.const (n := 8) (hc 8 (by norm_num)))
          (R17.ipr 12 (by decide) (by decide) (w := D.length) rfl) (hw _ (by omega))) .nil))
  refine IEnds.callI hcpy2 hargs2 (by omega)
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,copyTime]; omega) ?_
  rintro ret' μ3 r3 ⟨hc2,hso2,hsub2,hdn2⟩ σ18 a18 o18 n18
  have R18 : L2wpRegsAt vals2 16 σ18.loc := fun y h1 h2 => by rw [o18 y (by omega)]; exact R17 y h1 h2
  refine IEnds.storeI (b := f) (R18.ipr 8 (by decide) (by decide) (w := f) rfl)
    (R18.ipr 15 (by decide) (by decide) (w := f+12+8*D.length) rfl) (by omega)
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ19 l19 m19 f19 => ?_
  have R19 : L2wpRegsAt vals2 16 σ19.loc := by rw [l19]; exact R18
  refine IEnds.storeI (b := f+1) (IPR.addN (R19.ipr 8 (by decide) (by decide) (w := f) rfl) (IPR.const (n := 1) (hc 1 (by norm_num))) (hw _ (by omega)))
    (R19.ipr 10 (by decide) (by decide) (w := sc) rfl) (by omega)
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ20 l20 m20 f20 => ?_
  have R20 : L2wpRegsAt vals2 16 σ20.loc := by rw [l20]; exact R19
  refine IEnds.storeI (b := f+2) (IPR.addN (R20.ipr 8 (by decide) (by decide) (w := f) rfl) (IPR.const (n := 2) (hc 2 (by norm_num))) (hw _ (by omega)))
    (R20.ipr 9 (by decide) (by decide) (w := g2) rfl) (by omega)
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ21 l21 m21 f21 => ?_
  have R21 : L2wpRegsAt vals2 16 σ21.loc := by rw [l21]; exact R20
  refine IEnds.storeI (b := f+3) (IPR.addN (R21.ipr 8 (by decide) (by decide) (w := f) rfl) (IPR.const (n := 3) (hc 3 (by norm_num))) (hw _ (by omega)))
    (R21.ipr 4 (by decide) (by decide) (w := gh.lay) rfl) (by omega)
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ22 l22 m22 f22 => ?_
  have R22 : L2wpRegsAt vals2 16 σ22.loc := by rw [l22]; exact R21
  refine IEnds.storeI (b := f+4) (IPR.addN (R22.ipr 8 (by decide) (by decide) (w := f) rfl) (IPR.const (n := 4) (hc 4 (by norm_num))) (hw _ (by omega)))
    (R22.ipr 5 (by decide) (by decide) (w := card) rfl) (by omega)
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ23 l23 m23 f23 => ?_
  have R23 : L2wpRegsAt vals2 16 σ23.loc := by rw [l23]; exact R22
  refine IEnds.storeI (b := f+5) (IPR.addN (R23.ipr 8 (by decide) (by decide) (w := f) rfl) (IPR.const (n := 5) (hc 5 (by norm_num))) (hw _ (by omega)))
    (R23.ipr 13 (by decide) (by decide) (w := f+7) rfl) (by omega)
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ24 l24 m24 f24 => ?_
  have R24 : L2wpRegsAt vals2 16 σ24.loc := by rw [l24]; exact R23
  refine IEnds.storeI (b := f+6) (IPR.addN (R24.ipr 8 (by decide) (by decide) (w := f) rfl) (IPR.const (n := 6) (hc 6 (by norm_num))) (hw _ (by omega)))
    (R24.ipr 6 (by decide) (by decide) (w := bt) rfl) (by omega)
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ25 l25 m25 f25 => ?_
  have R25 : L2wpRegsAt vals2 16 σ25.loc := by rw [l25]; exact R24
  generalize hR25 : (insert ((f+6 : ℕ) : ℤ) (insert ((f+5 : ℕ) : ℤ) (insert ((f+4 : ℕ) : ℤ)
    (insert ((f+3 : ℕ) : ℤ) (insert ((f+2 : ℕ) : ℤ) (insert ((f+1 : ℕ) : ℤ) (insert ((f : ℕ) : ℤ) r3))))))) = r25
  have hsub25 : r3 ⊆ r25 := by
    rw [← hR25]; intro z hz; simp [hz]
  have hlive25 : ∀ i < 7, ((f+i : ℕ) : ℤ) ∈ r25 := by
    intro i hi; rw [← hR25]; interval_cases i <;> simp
  have hout : ∀ y, (y < f ∨ f+7 ≤ y) → σ25.mem y = σ18.mem y := by
    intro y hy
    rw [f25 _ (by omega),f24 _ (by omega),f23 _ (by omega),f22 _ (by omega),f21 _ (by omega),
      f20 _ (by omega),f19 _ (by omega)]
  have hrec : ∀ i < 7, σ25.mem (f+i) = ((([f+12+8*D.length,sc,g2,gh.lay,card,f+7,bt] : List ℕ).getD i 0 : ℕ) : ℤ) := by
    intro i hi
    interval_cases i
    · show σ25.mem (f+0) = _; rw [f25 _ (by omega),f24 _ (by omega),f23 _ (by omega),f22 _ (by omega),f21 _ (by omega),f20 _ (by omega)]; simpa using m19
    · rw [f25 _ (by omega),f24 _ (by omega),f23 _ (by omega),f22 _ (by omega),f21 _ (by omega)]; simpa using m20
    · rw [f25 _ (by omega),f24 _ (by omega),f23 _ (by omega),f22 _ (by omega)]; simpa using m21
    · rw [f25 _ (by omega),f24 _ (by omega),f23 _ (by omega)]; simpa using m22
    · rw [f25 _ (by omega),f24 _ (by omega)]; simpa using m23
    · rw [f25 _ (by omega)]; simpa using m24
    · simpa using m25
  have hbelow : ∀ z < f, σ25.mem z = μ1 z := by
    intro z hz
    rw [hout z (Or.inl hz),n18]
    rw [hso2 z (Or.inl (by omega))]
    rw [f17 z (by omega),n16,hso1 z (Or.inl (by omega))]; exact congrFun n15' z
  have hfr1 : f+12+8*D.length ≤ lim.space := hfit f hf2
  have hSame25 : ∀ z < fr, σ25.mem z = mem z := fun z hz => by rw [hbelow z (by omega),hsm z hz,n6']
  have hr1r25 : r1 ⊆ r25 := hsub1.trans ((Set.subset_insert _ _).trans (hsub2.trans hsub25))
  have hlr25 : live ⊆ r25 := hlv.trans hr1r25
  obtain ⟨g1',g2',sc',hSeg',hSp',hle',hG1',hG',hS'⟩ := l2wbvPreAt_transport
    (x := x) (hp := hp) ⟨g1,g2,sc,hSeg,hSp,hle,hG1,hG,hS⟩ hbelow hr1r25
  have e3 : sc' = sc := by
    have h1 : σ25.mem (pg+3) = (sc' : ℤ) := by simpa using hSeg' 3 (by simp)
    rw [hbelow _ (by omega),mg3] at h1; exact_mod_cast h1.symm
  have e2 : g2' = g2 := by
    have h1 : σ25.mem (pg+2) = (g2' : ℤ) := by simpa using hSeg' 2 (by simp)
    rw [hbelow _ (by omega),mg2] at h1; exact_mod_cast h1.symm
  rw [e3] at hS'
  rw [e2] at hG'
  have hLaid' := frontierL2Bd_laidTransport hLaid (fun z hz => hSame25 z (by omega)) hlr25
  have hRecW : Seg σ25.mem f [((f+12+8*D.length : ℕ) : ℤ),(sc : ℤ),(g2 : ℤ),(gh.lay : ℤ),
      (pcB x hp : ℤ),((f+7 : ℕ) : ℤ),(bt : ℤ)] := by
    intro t ht
    simp only [List.length_cons,List.length_nil] at ht
    have h := hrec t (by omega)
    interval_cases t <;> simpa [pcB,hcard] using h
  have hRecLW : oracleLightDenseSpan r25 (f : ℤ) 7 := fun i h1 h2 => by
    have := hlive25 i.toNat (by omega)
    rwa [show ((f+i.toNat : ℕ) : ℤ) = f+i by push_cast; omega] at this
  have hEnt := l2wl_entry_iends (ps := ps) (base := b) (P := P) hInstL (lim := lim) (d := d+1)
    (x := x) (hp := hp) (hn := hn) (source := source) (plan := plan) (gh := gh) (mem := σ25.mem)
    (live := r25) (r := f) (fr := f+12+8*D.length) (srt := sc) (xi := g2) (pr := f+7) (bt := bt)
    hLaid' (by omega) hRecW hRecLW (by omega) hS' hG' (hOkE f hf1 hf2)
  have hEL1 : f+12+8*D.length ≤ (l2wpCfgOf x hp (f+12+8*D.length) sc g2).E := by
    simp only [L2wpCfg.E,L2wpCfg.rc,L2wpCfg.pt,L2wpCfg.CB,L2wpCfg.MB,L2wpCfg.B2,L2wpCfg.A2,
      L2wpCfg.A1,l2wpCfgOf]; omega
  have hEntM : IMeets lim P (b+14) (d+1) [0,(f : ℤ),((f+12+8*D.length : ℕ) : ℤ)] σ25.mem r25
      (l2wlEntryTime x hp)
      (fun ret μ' r' => ret = ((l2wpCfgOf x hp (f+12+8*D.length) sc g2).EL : ℤ) ∧
        (∀ z < f+12+8*D.length, μ' z = σ25.mem z) ∧ r25 ⊆ r' ∧
        Seg μ' (l2wpCfgOf x hp (f+12+8*D.length) sc g2).EL
          [(((l2wpCfgOf x hp (f+12+8*D.length) sc g2).EL+6 : ℕ) : ℤ),((f+7 : ℕ) : ℤ),(bt : ℤ),
            (gh.lay : ℤ),(pcB x hp : ℤ),((l2wpCfgOf x hp (f+12+8*D.length) sc g2).E : ℤ)] ∧
        oracleLightDenseSpan r' (l2wpCfgOf x hp (f+12+8*D.length) sc g2).EL 6 ∧
        (∀ q < x.n*x.n, ∀ sdd : Bool,
          μ' ((l2wpCfgOf x hp (f+12+8*D.length) sc g2).E+2*q+(if sdd then 1 else 0)) =
            (l2weLab x hp hn source q sdd : ℤ)) ∧
        ∀ q < x.n*x.n, ∀ t < 2,
          ((((l2wpCfgOf x hp (f+12+8*D.length) sc g2).E+2*q+t : ℕ)) : ℤ) ∈ r') :=
    IMeets.of_body (l2wlLib_get hInstL).1 hEnt
  have hargs3 : List.Forall₂ (IPR lim σ25 r25) [k 0,v 8,v 15]
      [0,(f : ℤ),((f+12+8*D.length : ℕ) : ℤ)] :=
    .cons (IPR.const (n := 0) (hc 0 (by norm_num)))
      (.cons (R25.ipr 8 (by decide) (by decide) (w := f) rfl)
        (.cons (R25.ipr 15 (by decide) (by decide) (w := f+12+8*D.length) rfl) .nil))
  refine IEnds.callI hEntM hargs3 (by omega)
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  rintro ret4 μ4 r4 ⟨hret4,hlow4,hsub4,hseg4,hdn4,hlab4,hcl4⟩ σ26 a26 o26 n26
  have R26 : L2wpRegsAt vals2 16 σ26.loc := fun y h1 h2 => by rw [o26 y (by omega)]; exact R25 y h1 h2
  refine IEnds.storeI (b := f+7) (R26.ipr 13 (by decide) (by decide) (w := f+7) rfl) (IPR.var a26)
    (by omega) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ27 l27 m27 f27 => ?_
  refine IEnds.setLP (IPR.var (by simpa [l27] using a26))
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ28 a28 o28 n28 => ?_
  refine ⟨f,sc,g2,hf1,hf2,?_⟩
  unfold L2wlWrapPost; dsimp only
  have hmem : ∀ y, y ≠ f+7 → σ28.mem y = μ4 y := fun y hy => by rw [n28,f27 y hy,n26]
  have hELge : (l2wpCfgOf x hp (f+12+8*D.length) sc g2).E ≤
      (l2wpCfgOf x hp (f+12+8*D.length) sc g2).EL := Nat.le_add_right _ _
  have hA : ∀ y, (y < f ∨ f+7 < y) → y < f+12+8*D.length → σ28.mem y = μ3 y := fun y hy hy2 => by
    rw [hmem y (by omega),hlow4 y hy2,hout y (by omega),n18]
  have hB : ∀ y, (y < f+12 ∨ f+12+8*D.length ≤ y) → μ3 y = σ17.mem y := fun y hy => hso2 y hy
  have hC : ∀ y, y ≠ f+7+1 → σ17.mem y = μ2 y := fun y hy => by rw [f17 y hy,n16]
  refine ⟨by rw [a28,hret4],fun z hz => ?_,hlr25.trans (hsub4.trans (Set.subset_insert _ _)),
    fun t ht => ?_,fun i h1 h2 => Set.mem_insert_of_mem _ (hdn4 i h1 h2),fun q hq sdd => ?_,
    fun q hq t ht => Set.mem_insert_of_mem _ (hcl4 q hq t ht),fun t ht => ?_,fun i hi => ?_,
    fun i h1 h2 => ?_,fun i h1 h2 => ?_,by omega⟩
  · rw [hmem z (by omega),hlow4 z (by omega),hbelow z (by omega),hsm z hz,n6']
  · rw [hmem _ (by omega)]; exact hseg4 t ht
  · rw [hmem _ (by cases sdd <;> simp <;> omega)]; exact hlab4 q hq sdd
  · simp only [List.length_cons,List.length_nil] at ht
    have hmid : ∀ y, f+7 < y → y < f+12 → y ≠ f+7+1 → σ28.mem y = σ15.mem (pr+(y-(f+7))) := by
      intro y h1 h2 h3
      rw [hA y (Or.inr h1) (by omega),hB y (Or.inl h2),hC y h3]
      have := hc1 (y-(f+7)) (by omega)
      rw [show f+7+(y-(f+7)) = y by omega] at this
      exact this
    interval_cases t
    · show σ28.mem (f+7+0) = _
      rw [n28]; simpa [hret4] using m27
    · show σ28.mem (f+7+1) = _
      rw [hA _ (Or.inr (by omega)) (by omega),hB _ (Or.inl (by omega))]
      simpa using m17
    · show σ28.mem (f+7+2) = _
      rw [hmid _ (by omega) (by omega) (by omega),n15']
      rw [show f+7+2-(f+7) = 2 by omega,hsm _ (by omega),n6']; simpa using mt2
    · show σ28.mem (f+7+3) = _
      rw [hmid _ (by omega) (by omega) (by omega),n15']
      rw [show f+7+3-(f+7) = 3 by omega,hsm _ (by omega),n6']; simpa using hSegP 3 (by simp)
    · show σ28.mem (f+7+4) = _
      rw [hmid _ (by omega) (by omega) (by omega),n15']
      rw [show f+7+4-(f+7) = 4 by omega,hsm _ (by omega),n6']; simpa [pcB,hcard] using hSegP 4 (by simp)
  · rw [hA _ (Or.inr (by omega)) (by omega),hc2 i hi,hC _ (by omega),
      hso1 _ (Or.inl (by omega)),n15',hsm _ (by omega),n6']
  · exact Set.mem_insert_of_mem _ (hsub4 (hsub25 (hsub2 (Set.mem_insert_of_mem _
      (hdn1 i h1 (by exact_mod_cast h2))))))
  · exact Set.mem_insert_of_mem _ (hsub4 (hsub25 (hdn2 i h1 (by exact_mod_cast h2))))

end

end Frontier
end APSPResearch

end

-- ported by pkg/scripts/port.py

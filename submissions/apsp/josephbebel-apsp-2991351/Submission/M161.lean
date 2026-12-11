import Submission.M128
import Submission.M131
import Submission.M136
import Submission.M142
import Submission.M144
import Submission.M145
import Submission.M146
import Submission.M147
import Submission.M148
import Submission.M149
import Submission.M154
import Submission.M155
import Submission.M157
import Submission.M158
import Submission.M160
import Submission.M163
import Submission.M164
import Submission.M4
import Submission.M73
import Submission.M92
import Submission.M93
import Submission.M96
import Submission.M97
import Submission.M99

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `FrontierH2_Q3_MargRunPreT` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: bank facts, the context `mrcAll : MRQAll`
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

variable {lim : Limits} {d : ℕ} {C : MixCert} {Q : H2MDictReq} {Nb : ℕ}
  {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {o : H2Q3MObj C x hp} {mem : ℕ → ℤ} {live : Set ℤ} {τ : Fin o.T}
  {cl : (o.G.fam τ).Cls} {s₀ s₁ us top grp' a w : ℕ} {σ : State} {r : Set ℤ}

theorem mrc_f_bank (I : MrcIn Q Nb Mn ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w)
    (S : MrcS2 o τ cl mem live s₀ s₁ us grp' a w σ r) {t : ℕ} (ht : t < o.D.tags) {r' cc : ℕ}
    (hr' : r' < o.D.count) (hcc : cc < o.D.cols) :
    o.D.bank+t*(o.D.cols*o.D.count)+cc+o.D.cols*r' < a ∧
      ((o.D.bank+t*(o.D.cols*o.D.count)+cc+o.D.cols*r' : ℕ) : ℤ) ∈ r := by
  obtain ⟨hb, hd⟩ := mrc_envBank o mem live I.hE
  have h1 := mrc_cell_lt o ht hr' hcc hb
  have h2 := I.hr0
  have h3 := mrc_r0_fr o mem live I.hE
  refine ⟨by omega, S.live ?_⟩
  have hh : (o.D.bank+t*(o.D.cols*o.D.count)+cc+o.D.cols*r') - o.D.bank <
      o.D.tags*(o.D.cols*o.D.count) := by omega
  have := m2_dense_mem hd (i := t*(o.D.cols*o.D.count)+cc+o.D.cols*r') (by omega)
  simpa [add_assoc] using this

theorem mrc_f_base_le (I : MrcIn Q Nb Mn ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w)
    (h01 : s₀ < s₁) {t : ℕ} (ht : t < o.D.tags) :
    o.D.bank+t*(o.D.cols*o.D.count)+o.D.cols ≤ lim.space := by
  obtain ⟨hb, hd⟩ := mrc_envBank o mem live I.hE
  have h2 := I.hr0
  have h3 := mrc_r0_fr o mem live I.hE
  have h4 := mrc_f_cols_tot I h01
  have e1 : t*(o.D.cols*o.D.count) ≤ o.D.tags*(o.D.cols*o.D.count) := Nat.mul_le_mul_right _ ht.le
  omega

theorem mrc_f_cc_le (I : MrcIn Q Nb Mn ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w)
    (h01 : s₀ < s₁) : o.D.cols*o.D.count ≤ lim.space := by
  obtain ⟨hb, hd⟩ := mrc_envBank o mem live I.hE
  have h2 := I.hr0
  have h3 := mrc_r0_fr o mem live I.hE
  have h5 := mrc_f_tags I h01
  have e1 : 1*(o.D.cols*o.D.count) ≤ o.D.tags*(o.D.cols*o.D.count) := Nat.mul_le_mul_right _ h5
  omega

theorem mrc_f_ARslot (I : MrcIn Q Nb Mn ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w)
    (S : MrcS2 o τ cl mem live s₀ s₁ us grp' a w σ r) :
    ∀ s', s₀ ≤ s' → s' < s₁ → MRQCpApR (mrcVp o s₀ a s₀) (mrcVp o s₀ a s₁) σ.mem
      (mrcKtF o τ cl w) (mrcPwF o τ) (mrcDesc o s') (mrcKp o s') (mrcKeys o s') := by
  intro s' h0 h1
  have hr := I.hr0
  have hs : s' < o.ng := by omega
  have hdk := mrc_f_hdk I s' h0 h1
  have hv : a ≤ mrcVp o s₀ a s₀ := by unfold mrcVp; omega
  have hve : mrcVp o s₀ a s₁ ≤ w := by unfold mrcVp; omega
  refine ⟨Or.inl (by omega), Or.inl (by omega), fun t ht f hnn => Or.inr ?_⟩
  rw [mrcKeys_eq o hs] at ht
  rw [mrcKp_eq o hs] at hnn
  rw [mrcDesc_eq o hs, mrcKp_eq o hs]
  have := (mrc_f_slotpos I S ⟨s', hs⟩ h0 h1 t ht f hnn).1
  have := (mrc_f_ktK I).2
  omega

theorem mrc_f_hslV (I : MrcIn Q Nb Mn ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w)
    (S : MrcS2 o τ cl mem live s₀ s₁ us grp' a w σ r) :
    ∀ s', s₀ ≤ s' → s' < s₁ → ∀ t < mrcKeys o s', ∀ f : Fin o.F,
      0 ≤ σ.mem (mrcKp o s'+t*(2*o.F)+2*f.val) →
      mrqSlot σ.mem (mrcKtF o τ cl w) (mrcPwF o τ) (mrcDesc o s') (mrcKp o s') t f < a ∨
        mrcVp o s₀ a s₁ ≤ mrqSlot σ.mem (mrcKtF o τ cl w) (mrcPwF o τ) (mrcDesc o s') (mrcKp o s') t f := by
  intro s' h0 h1 t ht f hnn
  have hr := I.hr0
  have hs : s' < o.ng := by omega
  have hve : mrcVp o s₀ a s₁ ≤ w := by unfold mrcVp; omega
  rw [mrcKeys_eq o hs] at ht
  rw [mrcKp_eq o hs] at hnn
  rw [mrcDesc_eq o hs, mrcKp_eq o hs]
  have := (mrc_f_slotpos I S ⟨s', hs⟩ h0 h1 t ht f hnn).1
  have := (mrc_f_ktK I).2
  right; omega

theorem mrc_f_hslK (I : MrcIn Q Nb Mn ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w)
    (S : MrcS2 o τ cl mem live s₀ s₁ us grp' a w σ r) :
    ∀ s', s₀ ≤ s' → s' < s₁ → ∀ t < mrcKeys o s', ∀ f : Fin o.F,
      0 ≤ σ.mem (mrcKp o s'+t*(2*o.F)+2*f.val) →
      (mrqSlot σ.mem (mrcKtF o τ cl w) (mrcPwF o τ) (mrcDesc o s') (mrcKp o s') t f < mrcSm o w ∨
        mrcSm o w+o.F ≤ mrqSlot σ.mem (mrcKtF o τ cl w) (mrcPwF o τ) (mrcDesc o s') (mrcKp o s') t f) ∧
      (mrqSlot σ.mem (mrcKtF o τ cl w) (mrcPwF o τ) (mrcDesc o s') (mrcKp o s') t f < mrcA1 o τ cl w ∨
        mrcA1 o τ cl w+mrcV o τ cl+mrcV o τ cl ≤
          mrqSlot σ.mem (mrcKtF o τ cl w) (mrcPwF o τ) (mrcDesc o s') (mrcKp o s') t f) := by
  intro s' h0 h1 t ht f hnn
  have hr := I.hr0
  have hs : s' < o.ng := by omega
  rw [mrcKeys_eq o hs] at ht
  rw [mrcKp_eq o hs] at hnn
  rw [mrcDesc_eq o hs, mrcKp_eq o hs]
  obtain ⟨b1, b2⟩ := mrc_f_slotpos I S ⟨s', hs⟩ h0 h1 t ht f hnn
  have hf := f.isLt
  refine ⟨Or.inr ?_, Or.inl ?_⟩
  · have := (mrc_f_ktK I).2
    unfold mrcKt mrcSm mrcBi at *; omega
  · unfold mrcA1 mrcMq; omega

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunPreU` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: the context of the blocks loop, `mrcAll : MRQAll`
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

variable {lim : Limits} {d : ℕ} {C : MixCert} {Q : H2MDictReq} {Nb : ℕ}
  {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {o : H2Q3MObj C x hp} {mem : ℕ → ℤ} {live : Set ℤ} {τ : Fin o.T}
  {cl : (o.G.fam τ).Cls} {s₀ s₁ us top grp' a w : ℕ} {σ : State} {r : Set ℤ}

/-- The whole range of the run as an `MRQBlk` (with the base of tag `0`; `MRQAll.blk` rebases). -/
def mrcBlk (I : MrcIn Q Nb Mn ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w)
    (S : MrcS2 o τ cl mem live s₀ s₁ us grp' a w σ r) (h01 : s₀ < s₁) (hIN : 0 < mrcIN o τ cl) :
    MRQBlk lim σ.mem r where
  F := o.F
  count := o.D.count
  cols := o.D.cols
  bi := mrcBi o w
  sm := mrcSm o w
  a1 := mrcA1 o τ cl w
  a2 := mrcA1 o τ cl w+mrcV o τ cl
  V := mrcV o τ cl
  IN := mrcIN o τ cl
  base := o.D.bank+0*(o.D.cols*o.D.count)
  grp := o.grp
  s := s₀
  e := s₁
  v0 := a
  din := mrcDinF o τ cl
  dout := mrcDoutF o τ cl
  um := mrcUmF o τ cl w
  cat := mrcCatF o τ cl
  kt := mrcKtF o τ cl w
  pw := mrcPwF o τ
  keys := mrcKeys o
  desc := mrcDesc o
  kp := mrcKp o
  vp := mrcVp o s₀ a
  tabs := mrc_tabs I S hIN
  hIN := rfl
  base_le := mrc_f_base_le I h01 (t := 0) (mrc_f_tags I h01)
  cc_le := mrc_f_cc_le I h01
  bi_in := ⟨Nat.zero_le _, by
    have := (mrc_f_ktK I).1
    unfold mrcA1 mrcKt mrcSm mrcBi at *; omega, S.bi_in.2.2⟩
  bi_val := mrc_f_bi_val I S
  bi_K := ⟨by
    have := I.hr0; unfold mrcVp mrcBi; omega, by unfold mrcSm; omega⟩
  bank_lt := fun r' hr' cc hcc => (mrc_f_bank I S (mrc_f_tags I h01) hr' hcc).1
  bank_live := fun r' hr' cc hcc => (mrc_f_bank I S (mrc_f_tags I h01) hr' hcc).2
  bank_w := fun cc hcc => by
    have := mrc_bank_w I.hS I.hBW (fun y hy => S.low y (by
      have := I.hr0; have := mrc_r0_fr o mem live I.hE; omega))
      (mrc_envBank o mem live I.hE).1 (mrc_f_tags I h01) hcc
    simpa [add_comm, add_left_comm, add_assoc] using this
  hse := h01.le
  hv0 := by unfold mrcVp; omega
  hvp := mrc_f_hvp o s₀ a s₁ I.hr0.2.2.2.2
  hvend := by have := I.hr0; unfold mrcVp mrcSm mrcBi; omega
  hgrp := mrc_f_hgrp I
  hrec := mrc_f_hrec I S
  hdk := mrc_f_hdk I
  HR := mrc_f_HR I S
  AR := mrc_f_ARslot I S
  hslV := mrc_f_hslV I S
  hslK := mrc_f_hslK I S

/-- The context of the blocks loop. -/
def mrcAll (I : MrcIn Q Nb Mn ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w)
    (S : MrcS2 o τ cl mem live s₀ s₁ us grp' a w σ r) (h01 : s₀ < s₁) (hIN : 0 < mrcIN o τ cl) :
    MRQAll lim σ.mem r where
  C := mrcBlk I S h01 hIN
  bank := o.D.bank
  tags := o.D.tags
  tag := mrcTag o
  hv0 := by show a = mrcVp o s₀ a s₀; unfold mrcVp; rw [mrc_tot_self]; rfl
  htag := mrc_f_tag I S
  hmono := mrc_f_hmono I
  hbase_le := fun t ht => mrc_f_base_le I h01 ht
  hbl := fun t ht r' hr' cc hcc => (mrc_f_bank I S ht hr' hcc).1
  hblive := fun t ht r' hr' cc hcc => (mrc_f_bank I S ht hr' hcc).2
  hbw := fun t ht cc hcc =>
    mrc_bank_w I.hS I.hBW (fun y hy => S.low y (by
      have := I.hr0; have := mrc_r0_fr o mem live I.hE; omega))
      (mrc_envBank o mem live I.hE).1 ht hcc

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunPreV` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: the `blocks` stage (`mrc_blocks_stage`)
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
  {o : H2Q3MObj C x hp} {mem : ℕ → ℤ} {live : Set ℤ} {τ : Fin o.T}
  {cl : (o.G.fam τ).Cls} {s₀ s₁ us top grp' a w : ℕ} {σ : State} {r : Set ℤ}

theorem mrc_regs0 (I : MrcIn Q Nb Mn ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w)
    (S : MrcS2 o τ cl mem live s₀ s₁ us grp' a w σ r) (h01 : s₀ < s₁) (hIN : 0 < mrcIN o τ cl) :
    MRQRegs0 (mrcAll I S h01 hIN) σ :=
  { g2 := by have := S.regs.fr 2 (by norm_num); simp [h2q3mrFrame] at this; exact this
    g11 := S.regs.g11
    g12 := S.regs.g12
    g14 := S.regs.g14
    g16 := S.regs.g16
    g17 := S.regs.g17
    g28 := S.regs.g28
    g29 := S.regs.g29
    g31 := S.g31
    g35 := S.g35
    g36 := S.g36
    g37 := S.g37 }

theorem mrc_g1 (S : MrcS2 o τ cl mem live s₀ s₁ us grp' a w σ r) : σ.loc 1 = ((s₀ : ℕ) : ℤ) := by
  have := S.regs.fr 1 (by norm_num); simpa [h2q3mrFrame] using this

theorem mrc_g5 (S : MrcS2 o τ cl mem live s₀ s₁ us grp' a w σ r) : σ.loc 5 = ((a : ℕ) : ℤ) := by
  have := S.regs.fr 5 (by norm_num); simpa [h2q3mrFrame] using this

set_option maxHeartbeats 4000000 in
theorem mrc_blocks_stage (A : H2Q3MAddr) {c6 c8 : ℕ} (hAgg : H2Q3MAggSpec c6 A P)
    (hKron : MRQKronSpec c8 A P) (hC : P[A.run+1]? = some h2q3m9Body)
    (I : MrcIn Q Nb Mn ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w)
    (S : MrcS2 o τ cl mem live s₀ s₁ us grp' a w σ r) (h01 : s₀ < s₁) (hIN : 0 < mrcIN o τ cl) :
    IEnds lim P d (h2q3mrBlocks A) σ r ((mrcAll I S h01 hIN).T c6 c8)
      fun σ' r' => MRQInv (mrcAll I S h01 hIN) σ r s₁ σ' r' :=
  mrq_blocks A hAgg hKron hC I.hS I.hd (mrcAll I S h01 hIN) (mrc_regs0 I S h01 hIN) (mrc_g1 S)
    (by rw [mrc_g5 S]; show _ = ((mrcVp o s₀ a s₀ : ℕ) : ℤ); unfold mrcVp; rw [mrc_tot_self]; rfl)
    (fun y _ _ => rfl) (fun z hz => hz)

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunPreW` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: the aggregated array is `h2q3mrX` (`mrc_X_eq`), and the count matrices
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

variable {lim : Limits} {d : ℕ} {C : MixCert} {Q : H2MDictReq} {Nb : ℕ}
  {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {o : H2Q3MObj C x hp} {mem : ℕ → ℤ} {live : Set ℤ} {τ : Fin o.T}
  {cl : (o.G.fam τ).Cls} {s₀ s₁ us top grp' a w : ℕ} {σ : State} {r : Set ℤ}

open Classical in
theorem mrc_X_eq (I : MrcIn Q Nb Mn ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w)
    (S : MrcS2 o τ cl mem live s₀ s₁ us grp' a w σ r) {t : ℕ} (ht : t < o.D.tags) {cc : ℕ}
    (hcc : cc < o.D.cols) (k : ℕ) :
    mrqXk σ.mem (mrcBi o w) o.D.count (o.D.bank+t*(o.D.cols*o.D.count)+cc) o.D.cols k =
      ∑ β ∈ Finset.univ.filter (fun β : o.D.Base =>
        h2Q3MBIdx (o.G.fam τ) cl (o.G.bw τ β) = (k : ℤ)), mem (o.D.cell t (o.D.rank β).val cc) := by
  obtain ⟨hb, hd⟩ := mrc_envBank o mem live I.hE
  have h2 := I.hr0
  have h3 := mrc_r0_fr o mem live I.hE
  unfold mrqXk
  rw [← Fin.sum_univ_eq_sum_range (fun r' => if σ.mem (mrcBi o w+r') = (k : ℤ) then
    σ.mem (o.D.bank+t*(o.D.cols*o.D.count)+cc+o.D.cols*r') else 0) o.D.count]
  rw [← Equiv.sum_comp (mrcRankE o.D)]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun β _ => ?_
  have hbv := S.bi_val (mrcRankE o.D β)
  rw [Equiv.symm_apply_apply] at hbv
  have hcell : σ.mem (o.D.bank+t*(o.D.cols*o.D.count)+cc+o.D.cols*(mrcRankE o.D β).val) =
      mem (o.D.cell t (o.D.rank β).val cc) := by
    have hlt := mrc_cell_lt o ht (mrcRankE o.D β).isLt hcc hb
    rw [S.low _ (by omega)]
    congr 1
    unfold H2ADict.cell
    rw [mrcRankE_apply]; ring
  rw [hbv, hcell]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunPreX` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: the slot words of a record (`mrc_slotv`)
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

variable {lim : Limits} {d : ℕ} {C : MixCert} {Q : H2MDictReq} {Nb : ℕ}
  {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

set_option maxHeartbeats 4000000 in
theorem mrc_slotv {o : H2Q3MObj C x hp} {mem : ℕ → ℤ} {live : Set ℤ} {τ : Fin o.T}
    {cl : (o.G.fam τ).Cls} {s₀ s₁ us top grp' a w : ℕ} {σ : State} {r : Set ℤ}
    (I : MrcIn Q Nb Mn ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w)
    (S : MrcS2 o τ cl mem live s₀ s₁ us grp' a w σ r) (s : Fin o.ng) (hs : s₀ ≤ s.val)
    (hs' : s.val < s₁) (t : ℕ) (ht : t < o.O.keys (o.gs s)) (f : Fin o.F)
    (hnn : 0 ≤ σ.mem (o.keyPtr s+t*(2*o.F)+2*f.val)) :
    ∃ pn kn : ℕ, mem (o.descPtr s+2+2*f.val) = (pn : ℤ) ∧ mem (o.keyPtr s+t*(2*o.F)+2*f.val) = (kn : ℤ) ∧
      σ.mem (o.descPtr s+2+2*f.val) = (pn : ℤ) ∧ σ.mem (o.keyPtr s+t*(2*o.F)+2*f.val) = (kn : ℤ) ∧
      (pn, kn) ∈ h2Q3MSlots ((o.G.fam τ).U f) ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f)
        ((o.G.fam τ).clsρ cl f) (o.smp τ cl f) ∧
      σ.mem (mrqSlot σ.mem (mrcKtF o τ cl w) (mrcPwF o τ) (o.descPtr s) (o.keyPtr s) t f) =
        (((h2Q3MSlots ((o.G.fam τ).U f) ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f)
          ((o.G.fam τ).clsρ cl f) (o.smp τ cl f)).idxOf (pn, kn) : ℕ) : ℤ) := by
  obtain ⟨p, ω, hseg, h1, -, -, -, -, h6⟩ := h2q3mr_decode Q Nb Mn ε ps o mem live τ cl s₀ s₁ I.hE I.hC s hs hs'
  obtain ⟨-, -, hrec⟩ := mrc_envR o mem live I.hE
  obtain ⟨-, hdb, -, hkb, -⟩ := hrec s
  have hfa : o.r₀ ≤ w := by
    have := I.hgf; have := I.hgt; have := I.hta; have := I.haw; have := mrc_r0_fr o mem live I.hE; omega
  have hkey : ∀ i, i < 2*o.F → o.keyPtr s+t*(2*o.F)+i < o.r₀ := fun i hi => by
    have : (t+1)*(2*o.F) ≤ o.O.keys (o.gs s)*(2*o.F) := Nat.mul_le_mul_right _ ht
    nlinarith
  have hlow : ∀ y, y < o.r₀ → σ.mem y = mem y := fun y hy => S.low y (by omega)
  have hseg2 : Seg mem (o.descPtr s+2) ((List.finRange o.F).flatMap fun f =>
      [((p f).val : ℤ),(h2Q3WordCode (ω f) : ℤ)]) := fun i hi => by
    have := hseg (2+i) (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    rw [← add_assoc, List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; omega)] at this
    simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel_left] at this
    exact this
  have d0 : mem (o.descPtr s+2+2*f.val) = ((p f).val : ℤ) := by
    have := h2q3mr_seg_flat (L := fun f => [((p f).val : ℤ),(h2Q3WordCode (ω f) : ℤ)])
      (fun f => rfl) hseg2 f 0 (by omega)
    simpa using this
  have hnn' : 0 ≤ mem (o.keyPtr s+t*(2*o.F)+2*f.val) := by
    rw [← hlow _ (hkey _ (by have := f.isLt; omega))]; exact hnn
  obtain ⟨κ, hκ, hκs⟩ := h6 t ht f hnn'
  have w0 : mem (o.keyPtr s+t*(2*o.F)+2*f.val) = ((h2Q3WordCode κ.1 : ℕ) : ℤ) := by
    have := hκs 0 (by simp [h2Q3RawKeyWords])
    simpa [h2Q3RawKeyWords] using this
  have hdl : σ.mem (o.descPtr s+2+2*f.val) = ((p f).val : ℤ) := by
    rw [hlow _ (by have := f.isLt; omega)]; exact d0
  have hkl : σ.mem (o.keyPtr s+t*(2*o.F)+2*f.val) = ((h2Q3WordCode κ.1 : ℕ) : ℤ) := by
    rw [hlow _ (hkey _ (by have := f.isLt; omega))]; exact w0
  have hsl : mrqSlot σ.mem (mrcKtF o τ cl w) (mrcPwF o τ) (o.descPtr s) (o.keyPtr s) t f =
      mrcKtF o τ cl w f+(p f).val*5^((o.G.fam τ).U f).n+h2Q3WordCode κ.1 := by
    unfold mrqSlot
    rw [hdl, hkl]
    simp [mrcPwF]
  have htab := S.tabs f
  have hm := h2q3mm_slot_mem ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f) ((o.G.fam τ).clsρ cl f)
    (o.smp τ cl f) (p f) (ω f) (h1 f) κ hκ
  have hk := htab.1 (p f) κ.1
  rw [if_pos hm] at hk
  refine ⟨(p f).val, h2Q3WordCode κ.1, d0, w0, hdl, hkl, hm, ?_⟩
  rw [hsl]
  exact hk

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunPreY` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: the count matrices of the map tables are `h2Q3MMat` (`mrc_cnt_eq`)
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

open Classical in
theorem mrc_cnt_eq {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : A.Sample) {μ : ℕ → ℤ}
    {um : ℕ} (htab : ∀ (i : Fin (h2Q3MProf U ρ).length) (p : A.Pre),
      μ (um+i.val*(U.catalog A.j).length+p.val) = h2Q3MMap U A ρ S ((h2Q3MProf U ρ).get i) p)
    (j i : ℕ) (hi : i < (h2Q3MProf U ρ).length) :
    h2Q3MCnt μ um (U.catalog A.j).length j i = h2Q3MMat U A ρ S j i := by
  unfold h2Q3MCnt h2Q3MMat
  have e : List.range (U.catalog A.j).length = (List.finRange (U.catalog A.j).length).map Fin.val :=
    by first | exact (List.finRange_map_get _ ).symm | simp
  rw [e, List.filter_map, List.length_map]
  refine congrArg List.length (List.filter_congr fun p _ => ?_)
  have h1 := htab ⟨i, hi⟩ p
  have h2 : (h2Q3MProf U ρ).getD i (fun _ => none) = (h2Q3MProf U ρ).get ⟨i, hi⟩ := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  simp only [Function.comp, h2, ← h1]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunPreZ` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: the blocks' value is `h2q3mrCV` (`mrc_val_eq`)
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

variable {lim : Limits} {d : ℕ} {C : MixCert} {Q : H2MDictReq} {Nb : ℕ}
  {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {o : H2Q3MObj C x hp} {mem : ℕ → ℤ} {live : Set ℤ} {τ : Fin o.T}
  {cl : (o.G.fam τ).Cls} {s₀ s₁ us top grp' a w : ℕ} {σ : State} {r : Set ℤ}

set_option maxHeartbeats 4000000 in
open Classical in
theorem mrc_val_eq (I : MrcIn Q Nb Mn ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w)
    (S : MrcS2 o τ cl mem live s₀ s₁ us grp' a w σ r) (h01 : s₀ < s₁) (hIN : 0 < mrcIN o τ cl)
    (s : Fin o.ng) (hs : s₀ ≤ s.val) (hs' : s.val < s₁) {cc : ℕ} (hcc : cc < o.D.cols)
    {tt : ℕ} (htt : tt < o.O.keys (o.gs s)) :
    (mrcAll I S h01 hIN).Val s.val cc tt = h2q3mrCV o τ cl mem s tt cc := by
  obtain ⟨-, -, hrec⟩ := mrc_envR o mem live I.hE
  obtain ⟨-, hdb, -, hkb, -⟩ := hrec s
  have hr0 := mrc_r0_fr o mem live I.hE
  have hkey : ∀ f : Fin o.F, o.keyPtr s+tt*(2*o.F)+2*f.val < o.r₀ := fun f => by
    have : (tt+1)*(2*o.F) ≤ o.O.keys (o.gs s)*(2*o.F) := Nat.mul_le_mul_right _ htt
    have := f.isLt
    nlinarith
  have hfa : o.r₀ ≤ w := by
    have := I.hgf; have := I.hgt; have := I.hta; have := I.haw; omega
  have hlow : ∀ y, y < o.r₀ → σ.mem y = mem y := fun y hy => S.low y (by omega)
  have e1 : mrcDesc o s.val = o.descPtr s := by rw [mrcDesc_eq o s.isLt]
  have e2 : mrcKp o s.val = o.keyPtr s := by rw [mrcKp_eq o s.isLt]
  have e3 : mrcTag o s.val = o.O.tag (o.gs s) := by rw [mrcTag_eq o s.isLt]
  unfold MRQAll.Val h2q3mrCV mrqCVal
  simp only [mrcAll, mrcBlk]
  simp only [e1, e2, e3]
  have hcond : (∀ f : Fin o.F, 0 ≤ σ.mem (o.keyPtr s+tt*(2*o.F)+2*f.val)) ↔
      (∀ f : Fin o.F, 0 ≤ mem (o.keyPtr s+tt*(2*o.F)+2*f.val)) :=
    forall_congr' fun f => by rw [hlow _ (hkey f)]
  by_cases hc : ∀ f : Fin o.F, 0 ≤ mem (o.keyPtr s+tt*(2*o.F)+2*f.val)
  · have hc' := hcond.2 hc
    rw [if_pos hc', if_pos hc]
    have hv := fun f : Fin o.F => mrc_slotv I S s hs hs' tt htt f (hc' f)
    rw [if_pos (fun f => by
        obtain ⟨pn, kn, -, -, -, -, -, h⟩ := hv f
        rw [h]; exact Int.natCast_nonneg _),
      if_pos (fun f => by
        obtain ⟨pn, kn, e1, e2, -, -, hm, -⟩ := hv f
        rw [e1, e2]; simpa using hm)]
    unfold h2Q3MKr
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : ∀ f, i f < mrcDinF o τ cl f := fun f => by
      have := Fintype.mem_piFinset.mp hi f; simpa [mrcDinF] using this
    have hk : (fun f : Fin o.F => (σ.mem (mrqSlot σ.mem (mrcKtF o τ cl w) (mrcPwF o τ) (o.descPtr s)
        (o.keyPtr s) tt f)).toNat) = fun f => (h2Q3MSlots ((o.G.fam τ).U f)
          ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f) ((o.G.fam τ).clsρ cl f) (o.smp τ cl f)).idxOf
          ((mem (o.descPtr s+2+2*f.val)).toNat, (mem (o.keyPtr s+tt*(2*o.F)+2*f.val)).toNat) := by
      funext f
      obtain ⟨pn, kn, e1, e2, -, -, -, h⟩ := hv f
      rw [h, e1, e2]; simp
    rw [hk]
    have hx : (fun i : Fin o.F → ℕ => mrqXk σ.mem (mrcBi o w) o.D.count
        (o.D.bank+o.O.tag (o.gs s)*(o.D.cols*o.D.count)+cc) o.D.cols (h2Q3MRad (mrcDinF o τ cl) i)) =
        h2q3mrX o τ cl mem (o.O.tag (o.gs s)) cc := by
      funext i
      exact mrc_X_eq I S (h2q3mr_tag_lt o s) hcc _
    rw [hx]
    have hcnt : ∀ f j, h2Q3MCnt σ.mem (mrcUmF o τ cl w f) (mrcCatF o τ cl f) j (i f) =
        h2Q3MMats (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl f j (i f) := fun f j =>
      mrc_cnt_eq ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f) ((o.G.fam τ).clsρ cl f)
        (o.smp τ cl f) (um := mrcUmF o τ cl w f) (S.tabs f).2.2.1 j (i f) (hi' f)
    simp only [hcnt]
    congr
  · rw [if_neg (fun h => hc (hcond.1 h)), if_neg hc]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunPreAa` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: the post of the flag-`0` branch with values (`mrc_post0`)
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

variable {lim : Limits} {d : ℕ} {C : MixCert} {Q : H2MDictReq} {Nb : ℕ}
  {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {o : H2Q3MObj C x hp} {mem : ℕ → ℤ} {live : Set ℤ} {τ : Fin o.T}
  {cl : (o.G.fam τ).Cls} {s₀ s₁ us top grp' a w : ℕ} {σ : State} {r : Set ℤ}

theorem mrc_a1_le (I : MrcIn Q Nb Mn ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w) :
    mrcA1 o τ cl w+2*mrcV o τ cl ≤ w+h2Q3MWs (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl o.D.count := by
  have hsum := mrp_sum_n C Q Nb Mn ε ps o mem live I.hE τ
  have hws2 := mrc_ws_le (fam := o.G.fam τ) (pol := selPolicy C (o.sel τ)) (smp := o.smp τ) (cl := cl)
    (count := o.D.count) (w := w) hsum
  unfold mrcA1 mrcV mrcIN mrcOUT mrcSC mrcK mrcMq mrcKt mrcSm mrcBi
  omega

set_option maxHeartbeats 4000000 in
theorem mrc_post0 (I : MrcIn Q Nb Mn ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w)
    (S : MrcS2 o τ cl mem live s₀ s₁ us grp' a w σ r) (h01 : s₀ < s₁) (hIN : 0 < mrcIN o τ cl)
    {σ' : State} {r' : Set ℤ} (inv : MRQInv (mrcAll I S h01 hIN) σ r s₁ σ' r') :
    H2Q3MRPrePost o τ cl mem live s₀ s₁ us grp' a w
      ⟨Function.update σ'.loc 38 0, σ'.mem⟩ r' := by
  have hreg : ∀ i, i < 39 → i ≠ 38 → σ'.loc i = σ.loc i := fun i hi h38 =>
    inv.regs i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (Or.inl (by omega))
  have hr0 := I.hr0
  have hf := mrc_a1_le I
  refine ⟨fun i hi => ?_, Or.inl (by simp), ?_, ?_, ?_, ?_, ?_, fun h => ?_⟩
  · simp only [Function.update_apply]
    rw [if_neg (by omega), hreg i (by omega) (by omega)]; exact S.regs.fr i hi
  · simp only [Function.update_apply]
    rw [if_neg (by omega), hreg 12 (by omega) (by omega)]; exact S.regs.g12
  · simp only [Function.update_apply]
    rw [if_neg (by omega), hreg 17 (by omega) (by omega)]; exact S.regs.g17
  · intro y hy
    show σ'.mem y = mem y
    have hw := (mrc_f_ktK I).2
    have hlow : y < w ∨ w+h2Q3MWs (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl o.D.count ≤ y := by
      rcases hy with hy | hy
      · left; omega
      · right; exact hy
    have hK : (mrcAll I S h01 hIN).KBp s₁ y := by
      have e1 : (mrcAll I S h01 hIN).C.sm = mrcSm o w := rfl
      have e2 : (mrcAll I S h01 hIN).C.a1 = mrcA1 o τ cl w := rfl
      have e3 : (mrcAll I S h01 hIN).C.a2 = mrcA1 o τ cl w+mrcV o τ cl := rfl
      have e4 : (mrcAll I S h01 hIN).C.V = mrcV o τ cl := rfl
      have e5 : (mrcAll I S h01 hIN).C.vp (mrcAll I S h01 hIN).C.s = a := by
        show mrcVp o s₀ a s₀ = a; unfold mrcVp; rw [mrc_tot_self]; rfl
      have e6 : (mrcAll I S h01 hIN).C.F = o.F := rfl
      unfold MRQAll.KBp
      rw [e1, e2, e3, e4, e5, e6]
      have := (mrc_f_ktK I).1
      have := (mrc_f_ktK I).2
      have hvp : (mrcAll I S h01 hIN).C.vp s₁ ≤ w := by
        show mrcVp o s₀ a s₁ ≤ w; unfold mrcVp; omega
      unfold mrcA1 mrcKt mrcSm mrcBi at *
      rcases hy with hy | hy
      · refine ⟨Or.inl (by omega), Or.inl (by omega), Or.inl hy⟩
      · refine ⟨Or.inr (by omega), Or.inr (by omega), Or.inr (by omega)⟩
    rw [← inv.mem y hK]
    rcases hlow with h | h
    · exact S.low y h
    · exact S.high y h
  · exact S.live.trans inv.live
  · intro _ s hs tt htt cc hcc
    simp only [h2q3mrIn, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    have hc := inv.cells s.val hs.1 hs.2 cc hcc tt (by show tt < mrcKeys o s.val; rw [mrcKeys_eq o s.isLt]; exact htt)
    refine ⟨?_, ?_⟩
    · show σ'.mem (h2q3mrVP o s₀ a s+tt*o.D.cols+cc) = _
      rw [← mrc_val_eq I S h01 hIN s hs.1 hs.2 hcc htt]
      exact hc.2
    · exact hc.1
  · exact absurd h (by simp)

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunPreAb` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: register conditions (`mrc_ite_vv`, `mrc_ite_kv`)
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

theorem mrc_ite_vv {σ : State} {r : Set ℤ} {T i j : ℕ} {s₁ s₂ : Stmt} {Q : State → Set ℤ → Prop}
    (hT : 4 ≤ T) (hA : σ.loc i < σ.loc j → IEnds lim P d s₁ σ r (T-4) Q)
    (hB : ¬ σ.loc i < σ.loc j → IEnds lim P d s₂ σ r (T-4) Q) :
    IEnds lim P d (.ite (.lt (v i) (v j)) s₁ s₂) σ r T Q := by
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe])
    (condReads_reg (by simp [oracleNativeRegisterExpr]) (by simp [oracleNativeRegisterExpr])).1 ?_ ?_
    (by simp [Cond.cost, Expr.cost]; omega)
  · intro h
    have h' : σ.loc i < σ.loc j := by simpa [Cond.Holds, Expr.val, Op.eval] using h
    have := hA h'
    simpa [Cond.cost, Expr.cost] using this
  · intro h
    have h' : ¬ σ.loc i < σ.loc j := by simpa [Cond.Holds, Expr.val, Op.eval] using h
    have := hB h'
    simpa [Cond.cost, Expr.cost] using this

theorem mrc_ite_kv {σ : State} {r : Set ℤ} {T j : ℕ} {s₁ s₂ : Stmt} {Q : State → Set ℤ → Prop}
    (hS : Std lim) (hT : 4 ≤ T) (hA : 0 < σ.loc j → IEnds lim P d s₁ σ r (T-4) Q)
    (hB : ¬ 0 < σ.loc j → IEnds lim P d s₂ σ r (T-4) Q) :
    IEnds lim P d (.ite (.lt (k 0) (v j)) s₁ s₂) σ r T Q := by
  have hc := hS.const_le
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]; omega)
    (condReads_reg (by simp [oracleNativeRegisterExpr]) (by simp [oracleNativeRegisterExpr])).1 ?_ ?_
    (by simp [Cond.cost, Expr.cost]; omega)
  · intro h
    have h' : 0 < σ.loc j := by simpa [Cond.Holds, Expr.val, Op.eval] using h
    have := hA h'
    simpa [Cond.cost, Expr.cost] using this
  · intro h
    have h' : ¬ 0 < σ.loc j := by simpa [Cond.Holds, Expr.val, Op.eval] using h
    have := hB h'
    simpa [Cond.cost, Expr.cost] using this

/-- `set 38 c`. -/
theorem mrc_set38 {σ : State} {r : Set ℤ} {T : ℕ} {c : ℕ} {Q : State → Set ℤ → Prop}
    (hS : Std lim) (hT : 3 ≤ T) (hc : c ≤ 1)
    (h : Q ⟨Function.update σ.loc 38 (c : ℤ), σ.mem⟩ r) :
    IEnds lim P d (.set 38 (k c)) σ r T Q := by
  have hc1 := hS.const_le
  refine IEnds.ngkSetLV (c : ℤ) (by simp [Expr.val]) (by simp [Expr.Safe]; omega) trivial
    (by simp [Expr.cost]; omega) h

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunPreAc` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: the full branch of `pre` (`mrc_stage_full`)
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
  {o : H2Q3MObj C x hp} {mem : ℕ → ℤ} {live : Set ℤ} {τ : Fin o.T}
  {cl : (o.G.fam τ).Cls} {s₀ s₁ us top grp' a w : ℕ}

theorem mrc_blkT_eq (I : MrcIn Q Nb Mn ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w)
    {σ : State} {r : Set ℤ} (S : MrcS2 o τ cl mem live s₀ s₁ us grp' a w σ r) (h01 : s₀ < s₁)
    (hIN : 0 < mrcIN o τ cl) (c6 c8 : ℕ) :
    (mrcAll I S h01 hIN).T c6 c8 = mrcBlkT o τ cl s₀ s₁ c6 c8 := by
  unfold MRQAll.T MRQAll.K0 MRQAll.G MRQAll.u MRQAll.w mrcBlkT
  rfl

/-- The registers after HDR, CLS, LAY. -/
theorem mrc_regs_of (I : MrcIn Q Nb Mn ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w)
    {σ0 σ1 σ2 : State}
    (h0 : ∀ i < 7, σ0.loc i = (h2q3mrFrame o s₀ s₁ us grp' a w).getD i 0)
    (hk1 : ∀ i, (i < 7 ∨ 20 < i) → σ1.loc i = σ0.loc i)
    (h11 : σ1.loc 11 = o.D.count) (h12 : σ1.loc 12 = o.D.cols) (h13 : σ1.loc 13 = o.D.tags)
    (h14 : σ1.loc 14 = o.D.bank) (h16 : σ1.loc 16 = o.F) (h17 : σ1.loc 17 = o.grp)
    (hk2 : ∀ i, (i < 21 ∨ 30 < i) → σ2.loc i = σ1.loc i)
    (e22 : σ2.loc 22 = τ.val) (e24 : σ2.loc 24 = o.L)
    (e25 : σ2.loc 25 = ((o.smpT+(τ.val*o.NC+h2Q3ClsCode (o.G.fam τ) cl)*o.F : ℕ) : ℤ))
    (e26 : σ2.loc 26 = w) (e27 : σ2.loc 27 = ((w+4 : ℕ) : ℤ))
    (e28 : σ2.loc 28 = ((w+4+o.D.count*o.F+h2QSites x hp : ℕ) : ℤ))
    (e29 : σ2.loc 29 = ((w+4+o.D.count*o.F+h2QSites x hp+o.D.count : ℕ) : ℤ))
    (e30 : σ2.loc 30 = ((w+4+o.D.count*o.F+h2QSites x hp+o.D.count+8*o.F : ℕ) : ℤ)) :
    MrcRegs o τ cl s₀ s₁ us grp' a w σ2 := by
  have hL : (o.G.fam τ).L = o.L := mrc_famL o mem live I.hE τ
  refine ⟨fun i hi => ?_, ?_, ?_, ?_, ?_, ?_, ?_, e22, ?_, ?_, e26, e27, e28, e29, e30⟩
  · rw [hk2 i (by omega), hk1 i (by omega)]; exact h0 i hi
  · rw [hk2 11 (by omega)]; exact h11
  · rw [hk2 12 (by omega)]; exact h12
  · rw [hk2 13 (by omega)]; exact h13
  · rw [hk2 14 (by omega)]; exact h14
  · rw [hk2 16 (by omega)]; exact h16
  · rw [hk2 17 (by omega)]; exact h17
  · rw [e24, hL]
  · exact e25

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunPreAd` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: the fill chain after DIMS (`mrc_fill_tail`)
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
  {o : H2Q3MObj C x hp} {mem : ℕ → ℤ} {live : Set ℤ} {τ : Fin o.T}
  {cl : (o.G.fam τ).Cls} {s₀ s₁ us top grp' a w : ℕ}

/-- After DIMS: the `IN = 0` branch (flag `1`). -/
theorem mrc_post1 (I : MrcIn Q Nb Mn ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w)
    {σ : State} {r : Set ℤ} (S : MrcS1 o τ cl mem live s₀ s₁ us grp' a w σ r)
    (h01 : s₀ < s₁) (hcols : 0 < o.D.cols) (hIN : ∏ f, h2Q3MDin (o.G.fam τ) cl f = 0) :
    H2Q3MRPrePost o τ cl mem live s₀ s₁ us grp' a w ⟨Function.update σ.loc 38 1, σ.mem⟩ r := by
  have hsum := mrp_sum_n C Q Nb Mn ε ps o mem live I.hE τ
  have hws2 := mrc_ws_le (fam := o.G.fam τ) (pol := selPolicy C (o.sel τ)) (smp := o.smp τ) (cl := cl)
    (count := o.D.count) (w := w) hsum
  have hr0 := I.hr0
  refine ⟨fun i hi => ?_, Or.inr (by simp), ?_, ?_, ?_, S.live, fun h => ?_, fun _ => ⟨hcols, h01, hIN⟩⟩
  · simp only [Function.update_apply]
    rw [if_neg (by omega)]; exact S.regs.fr i hi
  · simp only [Function.update_apply]
    rw [if_neg (by omega)]; exact S.regs.g12
  · simp only [Function.update_apply]
    rw [if_neg (by omega)]; exact S.regs.g17
  · intro y hy
    show σ.mem y = mem y
    refine S.same y ?_ ?_ ?_
    · rcases hy with hy | hy <;> omega
    · rcases hy with hy | hy <;> (unfold mrcSm mrcBi; omega)
    · rcases hy with hy | hy <;> (unfold mrcKt mrcSm mrcBi; omega)
  · simp at h

/-- After HDR: the other branches (flag `0`, no records or no columns). -/
theorem mrc_post_empty (I : MrcIn Q Nb Mn ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w)
    {σ : State} (hm : σ.mem = mem)
    (h0 : ∀ i < 7, σ.loc i = (h2q3mrFrame o s₀ s₁ us grp' a w).getD i 0)
    (h12 : σ.loc 12 = o.D.cols) (h17 : σ.loc 17 = o.grp) (hc : ¬ (s₀ < s₁ ∧ 0 < o.D.cols)) :
    H2Q3MRPrePost o τ cl mem live s₀ s₁ us grp' a w ⟨Function.update σ.loc 38 0, σ.mem⟩ live := by
  refine ⟨fun i hi => ?_, Or.inl (by simp), ?_, ?_, ?_, subset_rfl, fun _ => ?_, fun h => ?_⟩
  · simp only [Function.update_apply]
    rw [if_neg (by omega)]; exact h0 i hi
  · simp only [Function.update_apply]
    rw [if_neg (by omega)]; exact h12
  · simp only [Function.update_apply]
    rw [if_neg (by omega)]; exact h17
  · intro y _; show σ.mem y = mem y; rw [hm]
  · intro s hs tt htt cc hcc
    exfalso
    simp only [h2q3mrIn, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    exact hc ⟨by omega, by omega⟩
  · simp at h

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunPreAe` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: the fill chain after DIMS (`mrc_fill_tail`)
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
  {o : H2Q3MObj C x hp} {mem : ℕ → ℤ} {live : Set ℤ} {τ : Fin o.T}
  {cl : (o.G.fam τ).Cls} {s₀ s₁ us top grp' a w : ℕ}

set_option maxHeartbeats 8000000 in
/-- `ite (0 < IN) (setup ;; blocks ;; set 38 0) (set 38 1)`, after DIMS. -/
theorem mrc_tail (A : H2Q3MAddr) {c2 c3 c4 c5 c6 c8 : ℕ}
    (hB : H2Q3MBasesSpec C Q Nb Mn ε ps c2 A P) (hBi : H2Q3MBidxSpec c3 A P)
    (hKT : H2Q3MKeyTabSpec c4 A P) (hUM : H2Q3MUmapSpec c5 A P) (hAgg : H2Q3MAggSpec c6 A P)
    (hKron : MRQKronSpec c8 A P) (hC : P[A.run+1]? = some h2q3m9Body)
    (hZ : P[A.run+4]? = some h2q3m3Zero)
    (I : MrcIn Q Nb Mn ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w)
    (h01 : s₀ < s₁) (hcols : 0 < o.D.cols) {σ : State} {r : Set ℤ}
    (S : MrcS1 o τ cl mem live s₀ s₁ us grp' a w σ r) {T : ℕ}
    (hT : 10 ≤ T ∧ (0 < mrcIN o τ cl → mrcSetupT o τ cl c2 c3 c4 c5+mrcBlkT o τ cl s₀ s₁ c6 c8+10 ≤ T)) :
    IEnds lim P d (.ite (.lt (k 0) (v 31)) (h2q3mrSetup A ;; h2q3mrBlocks A ;; .set 38 (k 0)) (.set 38 (k 1)))
      σ r T (fun σ' r' => H2Q3MRPrePost o τ cl mem live s₀ s₁ us grp' a w σ' r') := by
  have hS := I.hS
  have hc1 := hS.const_le
  refine mrc_ite_kv hS (by omega) (fun hpos => ?_) (fun hneg => ?_)
  · have hIN : 0 < mrcIN o τ cl := by
      have := S.g31
      unfold mrcIN
      have h' : (0 : ℤ) < ((∏ f, h2Q3MDin (o.G.fam τ) cl f : ℕ) : ℤ) := by rw [← S.g31]; exact hpos
      exact_mod_cast h'
    have hT := hT.2 hIN
    refine IEnds.seq (mrcSetupT o τ cl c2 c3 c4 c5) (mrc_setup_stage A hB hBi hKT hUM hZ I S) ?_ (by omega)
    intro σ2 r2 S2
    refine IEnds.seq ((mrcAll I S2 h01 hIN).T c6 c8)
      (mrc_blocks_stage A hAgg hKron hC I S2 h01 hIN) ?_ (by have := mrc_blkT_eq I S2 h01 hIN c6 c8; omega)
    intro σ3 r3 inv
    refine IEnds.mono (mrc_set38 hS (T := 3) le_rfl (c := 0) (by omega) ?_) (by have := mrc_blkT_eq I S2 h01 hIN c6 c8; omega) (fun _ _ h => h)
    exact mrc_post0 I S2 h01 hIN inv
  · have h0 : ∏ f, h2Q3MDin (o.G.fam τ) cl f = 0 := by
      have h' := S.g31
      have : ((∏ f, h2Q3MDin (o.G.fam τ) cl f : ℕ) : ℤ) ≤ 0 := by rw [← h']; omega
      exact_mod_cast le_antisymm this (Int.natCast_nonneg _)
    refine IEnds.mono (mrc_set38 hS (T := 3) le_rfl (c := 1) le_rfl ?_) (by omega) (fun _ _ h => h)
    exact mrc_post1 I S h01 hcols h0

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunPreAf` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: the whole of `h2q3mrPre` (`mrc_pre_stage`)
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
  {o : H2Q3MObj C x hp} {mem : ℕ → ℤ} {live : Set ℤ} {τ : Fin o.T}
  {cl : (o.G.fam τ).Cls} {s₀ s₁ us top grp' a w : ℕ}

set_option maxHeartbeats 8000000 in
theorem mrc_pre_stage (A : H2Q3MAddr) {c2 c3 c4 c5 c6 c8 : ℕ}
    (hB : H2Q3MBasesSpec C Q Nb Mn ε ps c2 A P) (hBi : H2Q3MBidxSpec c3 A P)
    (hKT : H2Q3MKeyTabSpec c4 A P) (hUM : H2Q3MUmapSpec c5 A P) (hAgg : H2Q3MAggSpec c6 A P)
    (hKron : MRQKronSpec c8 A P) (hL : Installed P A.run (h2q3mrLib A))
    (I : MrcIn Q Nb Mn ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w) {T : ℕ}
    (hT0 : 220 ≤ T)
    (hT1 : s₀ < s₁ → 0 < o.D.cols →
      200+8+400+(60*(∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L)+100)+10 ≤ T)
    (hT2 : s₀ < s₁ → 0 < o.D.cols → 0 < mrcIN o τ cl →
      200+8+400+(60*(∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L)+100)+
        (mrcSetupT o τ cl c2 c3 c4 c5+mrcBlkT o τ cl s₀ s₁ c6 c8+10) ≤ T) :
    IEnds lim P d (h2q3mrPre A) ⟨frame (h2q3mrFrame o s₀ s₁ us grp' a w), mem⟩ live T
      (H2Q3MRPrePost o τ cl mem live s₀ s₁ us grp' a w) := by
  have hS := I.hS
  have hr := I.hr0
  have hC1 : P[A.run+1]? = some h2q3m9Body := by
    have := hL 1 (by simp [h2q3mrLib]); simpa [h2q3mrLib] using this
  have hRho : P[A.run+2]? = some h2q3m3Rho := by
    have := hL 2 (by simp [h2q3mrLib]); simpa [h2q3mrLib] using this
  have hNt : P[A.run+3]? = some (h2q3m3Ntab (A.run+4)) := by
    have := hL 3 (by simp [h2q3mrLib]); simpa [h2q3mrLib] using this
  have hZ : P[A.run+4]? = some h2q3m3Zero := by
    have := hL 4 (by simp [h2q3mrLib]); simpa [h2q3mrLib] using this
  have hfr : o.fr₀ ≤ lim.space := by omega
  have hσ0 : ∀ i, (⟨frame (h2q3mrFrame o s₀ s₁ us grp' a w), mem⟩ : State).loc i =
      (h2q3mrFrame o s₀ s₁ us grp' a w).getD i 0 := fun i => rfl
  refine IEnds.seq 200 (mrp_hdr_env C Q Nb Mn ε ps o mem live I.hE hS hfr (σ := ⟨frame (h2q3mrFrame o s₀ s₁ us grp' a w), mem⟩)
    rfl rfl) ?_ (by omega)
  rintro σ1 r1 ⟨hm1, hr1, hk1, h7, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩
  subst r1
  have h0 : ∀ i < 7, σ1.loc i = (h2q3mrFrame o s₀ s₁ us grp' a w).getD i 0 := fun i hi => by
    rw [hk1 i (Or.inl hi), hσ0]
  have g1 : σ1.loc 1 = s₀ := by rw [h0 1 (by norm_num)]; rfl
  have g2 : σ1.loc 2 = s₁ := by rw [h0 2 (by norm_num)]; rfl
  have g3 : σ1.loc 3 = us := by rw [h0 3 (by norm_num)]; rfl
  have g6 : σ1.loc 6 = w := by rw [h0 6 (by norm_num)]; rfl
  refine mrc_ite_vv (by omega) (fun hlt => ?_) (fun hnlt => ?_)
  · have hlt' : s₀ < s₁ := by rw [g1, g2] at hlt; exact_mod_cast hlt
    refine mrc_ite_kv hS (by omega) (fun hcp => ?_) (fun hcn => ?_)
    · have hcols : 0 < o.D.cols := by rw [h12] at hcp; exact_mod_cast hcp
      have hT1' := hT1 hlt' hcols
      refine IEnds.seqA 400 (mrp_cls_env C Q Nb Mn ε ps o mem live τ cl s₀ s₁ us top w I.hE hS hfr I.hC I.hU hlt'
        (by have := I.hta; have := I.haw; omega) (by have := I.hws; omega) hm1 g1 g3 g6 h11 h15 h16 h17 h19 h20) ?_ (by omega)
      rintro σ2 r2 ⟨hm2, hr2, hk2, -, e22, -, e24, e25, e26, e27, e28, e29, e30⟩
      subst r2
      have R := mrc_regs_of I (σ0 := ⟨frame (h2q3mrFrame o s₀ s₁ us grp' a w), mem⟩) (fun i _ => rfl) hk1 h11 h12 h13 h14 h16 h17 hk2 e22 e24 e25 e26 e27 e28 e29 e30
      refine IEnds.seq (60*(∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L)+100)
        (mrc_dims_stage A I hRho hNt hZ hm2 R) ?_ (by omega)
      intro σ3 r3 S1
      refine mrc_tail A hB hBi hKT hUM hAgg hKron hC1 hZ I hlt' hcols S1 ⟨by omega, fun hIN => ?_⟩
      have := hT2 hlt' hcols hIN
      omega
    · have hc : ¬ (s₀ < s₁ ∧ 0 < o.D.cols) := fun h => hcn (by rw [h12]; exact_mod_cast h.2)
      have hp := mrc_post_empty I hm1 h0 h12 h17 hc
      refine mrc_set38 (c := 0) hS (by omega) (by omega) ?_
      rw [Nat.cast_zero]; exact hp
  · have hc : ¬ (s₀ < s₁ ∧ 0 < o.D.cols) := fun h => hnlt (by rw [g1, g2]; exact_mod_cast h.1)
    have hp := mrc_post_empty I hm1 h0 h12 h17 hc
    refine mrc_set38 (c := 0) hS (by omega) (by omega) ?_
    rw [Nat.cast_zero]; exact hp

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunPreAg` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: the scratch sums are bounded by the unit work (`mrc_scr_le`)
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


theorem mrc_scr_le {F : ℕ} (fam : UnitFam F) :
    ∑ f, h2Q3MScr (fam.U f).n fam.L ≤ 28*∑ f, h2Q3SUW (fam.U f) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun f _ => ?_
  have hLf : fam.L = (fam.U f).L := (fam.hL f).symm
  rw [hLf]
  unfold h2Q3MScr h2Q3SUW
  set n := (fam.U f).n
  set L := (fam.U f).L
  have h6 : 1 ≤ 625^n := Nat.one_le_pow _ _ (by norm_num)
  have h1 : 1 ≤ h2Q3SCatS (fam.U f)+1 := by omega
  have key : (n+2)^2+4*(n+L+4)+16 ≤ 28*((n+1)^2*(L+2)) := by nlinarith [Nat.zero_le (n*L), Nat.zero_le n, Nat.zero_le L, Nat.zero_le (n*n), Nat.zero_le (n*n*L)]
  calc _ ≤ 28*((n+1)^2*(L+2)) := key
    _ ≤ 28*((h2Q3SCatS (fam.U f)+1)*(n+1)^2*(L+2)*625^n) := by
      refine Nat.mul_le_mul_left _ ?_
      calc (n+1)^2*(L+2) = 1*((n+1)^2*(L+2))*1 := by ring
        _ ≤ (h2Q3SCatS (fam.U f)+1)*((n+1)^2*(L+2))*625^n := Nat.mul_le_mul (Nat.mul_le_mul h1 le_rfl) h6
        _ = _ := by ring

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunPreTd` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: the class-work facts behind `mrc_time`

`mrtCW` is `h2Q3MClassW` in family form. Under `F ≥ 1`, `IN > 0` and nonempty catalogs, the per-class
pieces of the clock of `pre` (scratch, bank index, unit contexts, the volume `V`, the blocks
factors) are at most a constant times `(L+2)·mrtCW`.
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

theorem mrt_n1 (n : ℕ) : n+1 ≤ 5^n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ]; omega

theorem mrt_sq (n : ℕ) : (n+2)^2 ≤ 4*5^n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have := mrt_n1 k
    rw [pow_succ 5 k]; nlinarith

section

variable {F : ℕ} (fam : Mix.UnitFam F) (pol : fam.Policy) (smp : fam.Smp pol) (cl : fam.Cls)

/-- `h2Q3MClassW` in family form. -/
def mrtCW (count sites : ℕ) : ℕ :=
  ((h2Q3MargCat fam pol cl+1)*max (h2Q3MargIn fam cl) (h2Q3MargOut fam pol smp cl)+count)*
    h2Q3MargW fam sites

theorem mrt_din_le (hIN : 0 < ∏ f, h2Q3MDin fam cl f) (f : Fin F) :
    1 ≤ h2Q3MDin fam cl f ∧ h2Q3MDin fam cl f ≤ max (h2Q3MargIn fam cl) (h2Q3MargOut fam pol smp cl) := by
  have hd : h2Q3MDin fam cl f ∣ ∏ f, h2Q3MDin fam cl f := Finset.dvd_prod_of_mem _ (Finset.mem_univ f)
  have h1 := Nat.le_of_dvd hIN hd
  have h2 := mrc_in_le fam cl
  refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, le_trans h1 (le_trans h2 (le_max_left _ _))⟩
  rw [h0] at hd
  have := Nat.eq_zero_of_zero_dvd hd
  omega

theorem mrt_V_le :
    max (∏ f, h2Q3MDin fam cl f) (∏ f, h2Q3MDout fam pol smp cl f) ≤
      max (h2Q3MargIn fam cl) (h2Q3MargOut fam pol smp cl) :=
  max_le_max (mrc_in_le fam cl) (mrc_out_le fam pol smp cl)

theorem mrt_F_cat (hcat : ∀ f, 1 ≤ mrpCat fam pol cl f) : F ≤ h2Q3MargCat fam pol cl := by
  rw [mrc_cat_eq]
  calc F = ∑ _f : Fin F, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun f _ => hcat f

theorem mrt_S5 (sites : ℕ) (hF : 1 ≤ F) (hsum : ∑ f, (fam.U f).n = sites) :
    sites+F ≤ ∑ f, 5^(fam.U f).n := by
  calc sites+F = ∑ f, ((fam.U f).n+1) := by rw [Finset.sum_add_distrib, hsum]; simp
    _ ≤ _ := Finset.sum_le_sum fun f _ => mrt_n1 _

/-- The basic facts: with `X = max(MargIn, MargOut)`, `S5 = Σ 5^n`, `MW = (sites+2)·S5`. -/
theorem mrt_base (count sites : ℕ) (hF : 1 ≤ F) (hsum : ∑ f, (fam.U f).n = sites)
    (hIN : 0 < ∏ f, h2Q3MDin fam cl f) :
    1 ≤ max (h2Q3MargIn fam cl) (h2Q3MargOut fam pol smp cl) ∧
    sites+F ≤ ∑ f, 5^(fam.U f).n ∧
    h2Q3MargW fam sites = (sites+2)*∑ f, 5^(fam.U f).n ∧
    (h2Q3MargCat fam pol cl+1)*max (h2Q3MargIn fam cl) (h2Q3MargOut fam pol smp cl)*h2Q3MargW fam sites ≤
      mrtCW fam pol smp cl count sites ∧
    count*h2Q3MargW fam sites ≤ mrtCW fam pol smp cl count sites ∧
    h2Q3MargW fam sites ≤ mrtCW fam pol smp cl count sites := by
  have hX : 1 ≤ max (h2Q3MargIn fam cl) (h2Q3MargOut fam pol smp cl) :=
    le_trans hIN (le_trans (mrc_in_le fam cl) (le_max_left _ _))
  refine ⟨hX, mrt_S5 fam sites hF hsum, rfl, ?_, ?_, ?_⟩ <;> unfold mrtCW
  · generalize h2Q3MargW fam sites = W
    nlinarith
  · exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  · generalize h2Q3MargW fam sites = W
    generalize max (h2Q3MargIn fam cl) (h2Q3MargOut fam pol smp cl) = X at hX ⊢
    generalize h2Q3MargCat fam pol cl = Cat
    exact Nat.le_mul_of_pos_left _ (by nlinarith)

/-- The scratch of the units. -/
theorem mrt_scr (count sites L : ℕ) (hF : 1 ≤ F) (hsum : ∑ f, (fam.U f).n = sites)
    (hIN : 0 < ∏ f, h2Q3MDin fam cl f) :
    ∑ f, h2Q3MScr (fam.U f).n L ≤ 20*(L+2)*mrtCW fam pol smp cl count sites := by
  obtain ⟨hX, hS5, hW, h1, h2, h3⟩ := mrt_base fam pol smp cl count sites hF hsum hIN
  have hs : ∑ f, h2Q3MScr (fam.U f).n L ≤ ∑ f, 40*(L+2)*5^(fam.U f).n := by
    refine Finset.sum_le_sum fun f _ => ?_
    unfold h2Q3MScr
    have a := mrt_sq (fam.U f).n
    have b := mrt_n1 (fam.U f).n
    generalize (fam.U f).n = n at a b
    generalize 5^n = P at a b
    nlinarith
  rw [← Finset.mul_sum] at hs
  rw [hW] at h3
  generalize ∑ f, 5^(fam.U f).n = S at hs h3
  generalize mrtCW fam pol smp cl count sites = CW at h3 ⊢
  have : 2*S ≤ CW := le_trans (Nat.mul_le_mul_right _ (by omega)) h3
  nlinarith

/-- The bank-index part of `setup` (`c2`). -/
theorem mrt_c2 (count sites : ℕ) (hF : 1 ≤ F) (hsum : ∑ f, (fam.U f).n = sites)
    (hIN : 0 < ∏ f, h2Q3MDin fam cl f) :
    (count+1)*(sites+1)^2 ≤ 2*mrtCW fam pol smp cl count sites := by
  obtain ⟨hX, hS5, hW, h1, h2, h3⟩ := mrt_base fam pol smp cl count sites hF hsum hIN
  have hsq : (sites+1)^2 ≤ h2Q3MargW fam sites := by
    rw [hW]; nlinarith
  generalize h2Q3MargW fam sites = W at hsq h2 h3
  generalize mrtCW fam pol smp cl count sites = CW at h2 h3 ⊢
  nlinarith

/-- The contexts part of `setup` (`c3`). -/
theorem mrt_c3 (count sites L : ℕ) (hF : 1 ≤ F) (hsum : ∑ f, (fam.U f).n = sites)
    (hIN : 0 < ∏ f, h2Q3MDin fam cl f) :
    (count+1)*(∑ f, ((fam.U f).n+2)+1)+∑ f, ((fam.U f).n+2)^2+F*(L+1) ≤
      6*(L+2)*mrtCW fam pol smp cl count sites := by
  obtain ⟨hX, hS5, hW, h1, h2, h3⟩ := mrt_base fam pol smp cl count sites hF hsum hIN
  have e1 : ∑ f, ((fam.U f).n+2) = sites+2*F := by rw [Finset.sum_add_distrib, hsum]; simp; ring
  have e2 : ∑ f, ((fam.U f).n+2)^2 ≤ 4*∑ f, 5^(fam.U f).n := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun f _ => mrt_sq _
  rw [e1]
  rw [hW] at h2 h3
  generalize ∑ f, 5^(fam.U f).n = S at hS5 e2 h2 h3
  generalize ∑ f, ((fam.U f).n+2)^2 = Q at e2
  generalize mrtCW fam pol smp cl count sites = CW at h2 h3 ⊢
  have a1 : 2*S ≤ CW := le_trans (Nat.mul_le_mul_right _ (by omega)) h3
  have a2 : count*(2*S) ≤ CW := by
    have : 2*S ≤ (sites+2)*S := Nat.mul_le_mul_right S (by omega)
    exact le_trans (Nat.mul_le_mul_left count this) h2
  have a3 : F*(L+1) ≤ S*(L+2) := Nat.mul_le_mul (by omega) (by omega)
  have a4 : S*(L+2) ≤ CW*(L+2) := Nat.mul_le_mul_right _ (by omega)
  have a5 : (count+1)*(sites+2*F+1) ≤ (count+1)*(3*S) := Nat.mul_le_mul_left _ (by omega)
  nlinarith

/-- The blocks factors (`c6`, `c8` and the rest). -/
theorem mrt_blk (count sites : ℕ) (hF : 1 ≤ F) (hsum : ∑ f, (fam.U f).n = sites)
    (hIN : 0 < ∏ f, h2Q3MDin fam cl f) (hcat : ∀ f, 1 ≤ mrpCat fam pol cl f) :
    count+∏ f, h2Q3MDin fam cl f+1 ≤ 3*mrtCW fam pol smp cl count sites ∧
    40*F+240 ≤ 280*mrtCW fam pol smp cl count sites ∧
    (∑ f, mrpCat fam pol cl f+F+1)*max (∏ f, h2Q3MDin fam cl f) (∏ f, h2Q3MDout fam pol smp cl f)+
      (F+1)^2 ≤ 3*mrtCW fam pol smp cl count sites ∧
    max (∏ f, h2Q3MDin fam cl f) (∏ f, h2Q3MDout fam pol smp cl f) ≤ mrtCW fam pol smp cl count sites := by
  obtain ⟨hX, hS5, hW, h1, h2, h3⟩ := mrt_base fam pol smp cl count sites hF hsum hIN
  have hV := mrt_V_le fam pol smp cl
  have hI : ∏ f, h2Q3MDin fam cl f ≤ max (∏ f, h2Q3MDin fam cl f) (∏ f, h2Q3MDout fam pol smp cl f) :=
    le_max_left _ _
  have hFC := mrt_F_cat fam pol cl hcat
  rw [← mrc_cat_eq]
  have hMW : 2*F ≤ h2Q3MargW fam sites := by rw [hW]; nlinarith
  generalize max (∏ f, h2Q3MDin fam cl f) (∏ f, h2Q3MDout fam pol smp cl f) = V at hV hI ⊢
  generalize ∏ f, h2Q3MDin fam cl f = IN at hI ⊢
  generalize max (h2Q3MargIn fam cl) (h2Q3MargOut fam pol smp cl) = X at hX hV h1
  generalize h2Q3MargCat fam pol cl = Cat at hFC h1 ⊢
  generalize h2Q3MargW fam sites = W at hMW h1 h2 h3
  generalize mrtCW fam pol smp cl count sites = CW at h1 h2 h3 ⊢
  have a1 : (Cat+1)*X ≤ (Cat+1)*X*W := Nat.le_mul_of_pos_right _ (by omega)
  have a2 : count ≤ count*W := Nat.le_mul_of_pos_right _ (by omega)
  have a3 : X ≤ (Cat+1)*X := Nat.le_mul_of_pos_left _ (by omega)
  have a4 : (Cat+F+1)*V ≤ (2*(Cat+1))*X := Nat.mul_le_mul (by omega) hV
  have a5 : (F+1)^2 ≤ (Cat+1)*X*W := by
    have : (F+1)*(F+1) ≤ (Cat+1)*(2*F) := Nat.mul_le_mul (by omega) (by omega)
    have : (Cat+1)*(2*F) ≤ (Cat+1)*W := Nat.mul_le_mul_left _ hMW
    have : (Cat+1)*W ≤ (Cat+1)*X*W := by
      rw [mul_comm (Cat+1) X, mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
    nlinarith
  refine ⟨by omega, by omega, by nlinarith, by omega⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunPreTe` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: the clock of `units` against the class work

`mruUnitsT ≤ c4·(KT + (L+2)·CW) + c5·3(L+2)·CW + 648·CW + 150`, where `KT` is the list-length part of
`keyTab` (`h2q3mrKT`).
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

variable {F : ℕ} (fam : Mix.UnitFam F) (pol : fam.Policy) (smp : fam.Smp pol) (cl : fam.Cls)

/-- One round of `units`. -/
theorem mrt_round (sites L c4 c5 : ℕ) (hL : fam.L = L) (hsum : ∑ f, (fam.U f).n = sites)
    (hIN : 0 < ∏ f, h2Q3MDin fam cl f) (f : Fin F) :
    mruRoundT c4 c5 (fam.U f) (fam.uact pol cl f) (fam.clsρ cl f) (smp cl f)+48 ≤
      c4*(((fam.U f).n+1)*(L+2)*(∑ p : (fam.uact pol cl f).Pre, (smp cl f p).length)*2^(fam.U f).n)+
      (c4*((L+2)*(h2Q3MargCat fam pol cl+1)*(sites+1))+
        c5*((L+2)*((sites+1)+2*max (h2Q3MargIn fam cl) (h2Q3MargOut fam pol smp cl)*
          (h2Q3MargCat fam pol cl+1)))+648)*5^(fam.U f).n := by
  unfold mruRoundT
  have hUL : (fam.U f).L = L := (fam.hL f).trans hL
  rw [hUL]
  have hn : (fam.U f).n ≤ sites := by
    rw [← hsum]; exact Finset.single_le_sum (f := fun f => (fam.U f).n) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ f)
  have hc : mrpCat fam pol cl f ≤ h2Q3MargCat fam pol cl := mrc_cat_le fam pol cl f
  have hd := mrt_din_le fam pol smp cl hIN f
  have hP := mrt_n1 (fam.U f).n
  unfold mrpCat at hc
  unfold h2Q3MDin at hd
  generalize (∑ p : (fam.uact pol cl f).Pre, (smp cl f p).length) = K
  generalize ((fam.U f).catalog (fam.uact pol cl f).j).length = c at hc ⊢
  generalize (h2Q3MProf (fam.U f) (fam.clsρ cl f)).length = dn at hd ⊢
  generalize max (h2Q3MargIn fam cl) (h2Q3MargOut fam pol smp cl) = X at hd ⊢
  generalize h2Q3MargCat fam pol cl = Cat at hc ⊢
  generalize 5^(fam.U f).n = P at hP ⊢
  generalize (fam.U f).n = n at hn hP ⊢
  obtain ⟨hd1, hd2⟩ := hd
  have b1 : (n+1)*(c+1) ≤ (sites+1)*(Cat+1) := Nat.mul_le_mul (by omega) (by omega)
  have b2 : (n+1)*((dn+1)*(c+1)) ≤ P*(2*X*(Cat+1)) :=
    Nat.mul_le_mul hP (Nat.mul_le_mul (by omega) (by omega))
  have m1 : c4*(L+2)*P*((n+1)*(c+1)) ≤ c4*(L+2)*P*((sites+1)*(Cat+1)) := Nat.mul_le_mul_left _ b1
  have m2 : c5*(L+2)*((n+1)*((dn+1)*(c+1))) ≤ c5*(L+2)*(P*(2*X*(Cat+1))) := Nat.mul_le_mul_left _ b2
  have m3 : c5*(L+2)*P*(n+1) ≤ c5*(L+2)*P*(sites+1) := Nat.mul_le_mul_left _ (by omega)
  have m4 : 648 ≤ 648*P := by omega
  nlinarith

/-- The whole of `units`. -/
theorem mrt_units (count sites L c4 c5 : ℕ) (hL : fam.L = L) (hF : 1 ≤ F)
    (hsum : ∑ f, (fam.U f).n = sites) (hIN : 0 < ∏ f, h2Q3MDin fam cl f) :
    mruUnitsT fam pol cl smp c4 c5 ≤
      c4*(∑ f, ((fam.U f).n+1)*(L+2)*(∑ p : (fam.uact pol cl f).Pre, (smp cl f p).length)*2^(fam.U f).n+
        (L+2)*mrtCW fam pol smp cl count sites)+
      c5*(3*(L+2)*mrtCW fam pol smp cl count sites)+648*mrtCW fam pol smp cl count sites+150 := by
  unfold mruUnitsT
  rw [← Fin.sum_univ_eq_sum_range (fun j => mruRT fam pol cl smp c4 c5 j+48)]
  have e : ∀ f : Fin F, mruRT fam pol cl smp c4 c5 f.val =
      mruRoundT c4 c5 (fam.U f) (fam.uact pol cl f) (fam.clsρ cl f) (smp cl f) := fun f => by
    unfold mruRT; rw [dite_cond_eq_true (eq_true f.isLt)]
  simp only [e]
  have hs := Finset.sum_le_sum fun f (_ : f ∈ Finset.univ) => mrt_round fam pol smp cl sites L c4 c5 hL hsum hIN f
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs ⊢
  obtain ⟨hX, hS5, hW, h1, h2, h3⟩ := mrt_base fam pol smp cl count sites hF hsum hIN
  rw [hW] at h1 h3
  generalize ∑ f, ((fam.U f).n+1)*(L+2)*(∑ p : (fam.uact pol cl f).Pre, (smp cl f p).length)*
    2^(fam.U f).n = KT at hs ⊢
  generalize ∑ f, mruRoundT c4 c5 (fam.U f) (fam.uact pol cl f) (fam.clsρ cl f) (smp cl f) = T at hs ⊢
  generalize ∑ _f : Fin F, 48 = T' at hs ⊢
  generalize max (h2Q3MargIn fam cl) (h2Q3MargOut fam pol smp cl) = X at hX hs h1
  generalize h2Q3MargCat fam pol cl = Cat at hs h1
  generalize ∑ f, 5^(fam.U f).n = S at hS5 hs h1 h3
  generalize mrtCW fam pol smp cl count sites = CW at h1 h3 ⊢
  -- `(Cat+1)·X·(sites+2)·S ≤ CW`
  have a1 : (Cat+1)*(sites+1)*S ≤ CW := by
    calc (Cat+1)*(sites+1)*S = (Cat+1)*1*((sites+1)*S) := by ring
      _ ≤ (Cat+1)*X*((sites+2)*S) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hX) (Nat.mul_le_mul_right _ (by omega))
      _ ≤ CW := h1
  have a2 : 2*X*(Cat+1)*S ≤ 2*CW := by
    calc 2*X*(Cat+1)*S = 2*((Cat+1)*X*(1*S)) := by ring
      _ ≤ 2*((Cat+1)*X*((sites+2)*S)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega)))
      _ ≤ 2*CW := Nat.mul_le_mul_left _ h1
  have a3 : (sites+1)*S ≤ CW := le_trans (Nat.mul_le_mul_right _ (by omega)) h3
  have a4 : S ≤ CW := le_trans (Nat.le_mul_of_pos_left _ (by omega)) h3
  have m1 : c4*(L+2)*((Cat+1)*(sites+1)*S) ≤ c4*(L+2)*CW := Nat.mul_le_mul_left _ a1
  have m2 : c5*(L+2)*((sites+1)*S) ≤ c5*(L+2)*CW := Nat.mul_le_mul_left _ a3
  have m3 : c5*(L+2)*(2*X*(Cat+1)*S) ≤ c5*(L+2)*(2*CW) := Nat.mul_le_mul_left _ a2
  nlinarith

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunPreTf` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: the total clock is `O(h2q3mrBudget)` (`mrc_time`)

`mrcTotT ≤ 3000·(c2+c3+c4+c5+c6+c8+1)·h2q3mrBudget`.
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

/-- The arithmetic of `mrc_time`, on atoms. -/
theorem mrt_arith (c2 c3 c4 c5 c6 c8 Scr A2 A3 Un KT V G6 F G8 tags cols Rj R SU CW L : ℕ)
    (hscr : Scr ≤ 20*(L+2)*CW) (h2 : A2 ≤ 2*CW) (h3 : A3 ≤ 6*(L+2)*CW)
    (hu : Un ≤ c4*(KT+(L+2)*CW)+c5*(3*(L+2)*CW)+648*CW+150) (hkt : KT ≤ 3*SU)
    (hV : V ≤ CW) (h6 : G6 ≤ 3*CW) (hF : 40*F+240 ≤ 280*CW) (h8 : G8 ≤ 3*CW) (hR : Rj ≤ 1000*R)
    (ht : 1 ≤ tags) (hc : 1 ≤ cols) (hCW : 1 ≤ CW) :
    200+400+100+(60*Scr+100)+((c2*A2+50)+(c3*A3+100)+Un+(13*(2*V)+6+100))+
      (tags*((cols*((c6*G6+(40*F+20)+c8*G8+200)+20)+300)+10)+Rj+60) ≤
    3000*(c2+c3+c4+c5+c6+c8+1)*((L+2)^3*CW*(tags*cols)+R+1+SU) := by
  obtain ⟨tc, htc⟩ : ∃ tc, tc = tags*cols := ⟨_, rfl⟩
  have htc1 : 1 ≤ tc := by rw [htc]; exact Nat.mul_le_mul ht hc
  have htg : tags ≤ tc := by rw [htc]; exact Nat.le_mul_of_pos_right _ hc
  have eB : tags*((cols*((c6*G6+(40*F+20)+c8*G8+200)+20)+300)+10) =
      c6*(tc*G6)+c8*(tc*G8)+tc*(40*F+240)+310*tags := by rw [htc]; ring
  rw [eB, ← htc]
  obtain ⟨P, hP⟩ : ∃ P, P = (L+2)^3 := ⟨_, rfl⟩
  have hLP : L+2 ≤ P := by
    rw [hP]; exact Nat.le_self_pow (by norm_num) _
  rw [← hP]
  obtain ⟨W, hW⟩ : ∃ W, W = P*CW*tc := ⟨_, rfl⟩
  rw [← hW]
  have w1 : (L+2)*CW ≤ W := by
    rw [hW]
    calc (L+2)*CW = (L+2)*CW*1 := by ring
      _ ≤ P*CW*tc := Nat.mul_le_mul (Nat.mul_le_mul_right _ hLP) htc1
  have w2 : CW*tc ≤ W := by
    rw [hW, mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
  have w0 : CW ≤ (L+2)*CW := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨B, hB⟩ : ∃ B, B = W+R+1+SU := ⟨_, rfl⟩
  rw [← hB]
  have b2 : c2*A2 ≤ c2*(2*B) := Nat.mul_le_mul_left _ (by linarith)
  have b3 : c3*A3 ≤ c3*(6*B) := Nat.mul_le_mul_left _ (by linarith)
  have b4 : c4*(KT+(L+2)*CW) ≤ c4*(4*B) := Nat.mul_le_mul_left _ (by linarith)
  have b5 : c5*(3*(L+2)*CW) ≤ c5*(3*B) := Nat.mul_le_mul_left _ (by linarith)
  have g6 : tc*G6 ≤ 3*B := by
    have : tc*G6 ≤ tc*(3*CW) := Nat.mul_le_mul_left _ h6
    linarith
  have g8 : tc*G8 ≤ 3*B := by
    have : tc*G8 ≤ tc*(3*CW) := Nat.mul_le_mul_left _ h8
    linarith
  have b6 : c6*(tc*G6) ≤ c6*(3*B) := Nat.mul_le_mul_left _ g6
  have b8 : c8*(tc*G8) ≤ c8*(3*B) := Nat.mul_le_mul_left _ g8
  have bF : tc*(40*F+240) ≤ 280*W := by
    have : tc*(40*F+240) ≤ tc*(280*CW) := Nat.mul_le_mul_left _ hF
    linarith
  have bS : 60*Scr ≤ 1200*W := by
    have : Scr ≤ 20*((L+2)*CW) := by rw [← mul_assoc]; exact hscr
    omega
  have bt : 310*tags ≤ 310*W := by
    have : tc ≤ W := le_trans (Nat.le_mul_of_pos_left _ (by omega)) w2
    omega
  have bV : 26*V ≤ 26*W := by omega
  have bW : 648*CW ≤ 648*W := by omega
  have z2 := Nat.zero_le (c2*B); have z3 := Nat.zero_le (c3*B); have z4 := Nat.zero_le (c4*B)
  have z5 := Nat.zero_le (c5*B); have z6 := Nat.zero_le (c6*B); have z8 := Nat.zero_le (c8*B)
  linarith

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunPreTg` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: `mrc_time`

The total clock of `pre` is at most `3000·(c2+c3+c4+c5+c6+c8+1)·h2q3mrBudget`.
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

/-- The records part of the blocks clock. -/
theorem mrt_recs (o : H2Q3MObj C x hp) (s₀ s₁ : ℕ) (hs1 : s₁ ≤ o.ng) :
    ∑ j ∈ Finset.Ico s₀ s₁, (o.D.cols*(400*((mrcKeys o j+1)*(o.F+1))+100)+90) ≤
      1000*∑ s ∈ h2q3mrIn o s₀ s₁, ((o.F+1)*o.O.keys (o.gs s)*o.D.cols+1) := by
  rw [Finset.mul_sum]
  calc ∑ j ∈ Finset.Ico s₀ s₁, (o.D.cols*(400*((mrcKeys o j+1)*(o.F+1))+100)+90)
      = ∑ s ∈ h2q3mrIn o s₀ s₁, (o.D.cols*(400*((o.O.keys (o.gs s)+1)*(o.F+1))+100)+90) := by
        symm
        refine Finset.sum_bij (fun s _ => s.val) ?_ ?_ ?_ ?_
        · intro s hs
          simp only [h2q3mrIn, Finset.mem_filter, Finset.mem_univ, true_and] at hs
          exact Finset.mem_Ico.2 hs
        · intro a _ b _ h; exact Fin.ext h
        · intro j hj
          have hj' := Finset.mem_Ico.1 hj
          exact ⟨⟨j, by omega⟩, by simp [h2q3mrIn, hj'.1, hj'.2], rfl⟩
        · intro s hs; simp [mrcKeys, s.isLt]
    _ ≤ _ := Finset.sum_le_sum fun s _ => by
        have hk := h2Q3Owner_keys_pos C o.G o.sel o.smp o.hreq o.entC (o.gs s)
        generalize o.O.keys (o.gs s) = k at hk ⊢
        generalize o.D.cols = c
        generalize o.F = F
        have : c*(k+1) ≤ c*(2*k) := Nat.mul_le_mul_left _ (by omega)
        have : c ≤ c*(k*(F+1)) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hk (by omega))
        nlinarith

end

theorem mrc_time (c2 c3 c4 c5 c6 c8 : ℕ) : ∃ K : ℕ, ∀ {lim : Limits} {d : ℕ} {C : MixCert} {Q : H2MDictReq} {Nb : ℕ}
    {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {o : H2Q3MObj C x hp} {mem : ℕ → ℤ} {live : Set ℤ} {τ : Fin o.T} {cl : (o.G.fam τ).Cls}
    {s₀ s₁ us top grp' a w : ℕ}
    (I : MrcIn Q Nb Mn ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w) (h01 : s₀ < s₁)
    (hcols : 0 < o.D.cols) (hIN : 0 < mrcIN o τ cl),
    mrcTotT o τ cl s₀ s₁ c2 c3 c4 c5 c6 c8 ≤ K*h2q3mrBudget o τ cl s₀ s₁ := by
  refine ⟨3000*(c2+c3+c4+c5+c6+c8+1), ?_⟩
  intro lim d C Q Nb Mn ε ps x _ hp o mem live τ cl s₀ s₁ us top grp' a w I h01 hcols hIN
  have hF : 1 ≤ o.F := I.hF
  have hsum := mrp_sum_n C Q Nb Mn ε ps o mem live I.hE τ
  have hL := mrc_famL o mem live I.hE τ
  have hng := (MrcIn.hr0 I).2.2.2.2
  have ht := mrc_f_tags I h01
  have hS : ∀ f p, (o.smp τ cl f p).length ≤
      5^((o.G.fam τ).U f).n+5^((o.G.fam τ).U f).n*5^((o.G.fam τ).U f).n := by
    have hG : H2Q3OSmpGood C Nb o.G o.sel o.smp := by
      obtain ⟨hn, source, plan, b, hb, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩ := I.hE
      exact r8
    exact fun f p => hG.2.1 τ cl f p
  have hkt := mrc_kt_le' o mem live I.hE τ cl hS
  have hcat : ∀ f, 1 ≤ mrpCat (o.G.fam τ) (selPolicy C (o.sel τ)) cl f := by
    obtain ⟨p, -⟩ := h2q3mr_decode Q Nb Mn ε ps o mem live τ cl s₀ s₁ I.hE I.hC ⟨s₀, by omega⟩ le_rfl h01
    intro f
    exact Fin.pos (p f)
  have hIN' : 0 < ∏ f, h2Q3MDin (o.G.fam τ) cl f := hIN
  have hscr := mrt_scr (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl o.D.count (h2QSites x hp)
    (o.G.fam τ).L hF hsum hIN'
  have hc2 := mrt_c2 (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl o.D.count (h2QSites x hp) hF hsum hIN'
  have hc3 := mrt_c3 (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl o.D.count (h2QSites x hp)
    (o.G.fam τ).L hF hsum hIN'
  have hu := mrt_units (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl o.D.count (h2QSites x hp) o.L c4 c5
    hL hF hsum hIN'
  obtain ⟨hb1, hb2, hb3, hb4⟩ := mrt_blk (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl o.D.count
    (h2QSites x hp) hF hsum hIN' hcat
  have hR := mrt_recs o s₀ s₁ hng
  have hCW : h2Q3MClassW C o.G o.sel o.smp τ cl =
      mrtCW (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl o.D.count (h2QSites x hp) := rfl
  rw [hL] at hscr hc3
  have hKT : ∑ f, (((o.G.fam τ).U f).n+1)*(o.L+2)*
      (∑ p : ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f).Pre, (o.smp τ cl f p).length)*
      2^((o.G.fam τ).U f).n ≤ 3*∑ f, h2Q3SUW ((o.G.fam τ).U f) := hkt
  have hV1 : 1 ≤ max (∏ f, h2Q3MDin (o.G.fam τ) cl f)
      (∏ f, h2Q3MDout (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl f) := le_trans hIN' (le_max_left _ _)
  unfold mrcTotT mrcBlkT mrcSetupT h2q3mrBudget
  unfold mrcV mrcIN mrcOUT mrcCatF
  rw [hCW, hL]
  exact mrt_arith c2 c3 c4 c5 c6 c8 _ _ _ _ _ _ _ o.F _ o.D.tags o.D.cols _ _ _ _ o.L hscr hc2 hc3 hu hKT
    hb4 hb1 hb2 hb3 hR ht hcols (le_trans hV1 hb4)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunPreAh` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: `h2Q3MR_pre_done`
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

variable (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)

set_option maxHeartbeats 8000000 in
theorem h2Q3MR_pre_done : type_of% @h2Q3MR_pre := by
  intro C Q Nb M ε ps c2 c3 c4 c5 c6 c8
  obtain ⟨K, hK⟩ := mrc_time c2 c3 c4 c5 c6 c8
  refine ⟨K+2500, ?_⟩
  intro A P hL hB hBi hKT hUM hAgg hKron lim d x _ hp o mem live τ cl s₀ s₁ us top grp' a w hE hS hd hC hU
    hgf hgt hta haw hws h5w hBW hUW hfix
  have I : MrcIn Q Nb M ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w :=
    ⟨hE, hS, hd, hC, hU, hgf, hgt, hta, haw, hws, h5w, hBW, hUW, hfix⟩
  have hB1 : 1 ≤ h2q3mrBudget o τ cl s₀ s₁ := by unfold h2q3mrBudget; omega
  have hB2 : ∑ f, h2Q3SUW ((o.G.fam τ).U f) ≤ h2q3mrBudget o τ cl s₀ s₁ := by
    unfold h2q3mrBudget; omega
  by_cases hA : s₀ < s₁ ∧ 0 < o.D.cols ∧ 0 < mrcIN o τ cl
  · obtain ⟨h01, hcols, hIN⟩ := hA
    refine IEnds.mono (mrc_pre_stage A hB hBi hKT hUM hAgg hKron hL I (T := mrcTotT o τ cl s₀ s₁ c2 c3 c4 c5 c6 c8)
      ?_ ?_ ?_) ?_ (fun _ _ h => h)
    · unfold mrcTotT; omega
    · intro _ _; unfold mrcTotT; omega
    · intro _ _ _; unfold mrcTotT; omega
    · have := hK I h01 hcols hIN
      nlinarith
  · have hscr := mrc_scr_le (o.G.fam τ)
    refine IEnds.mono (mrc_pre_stage A hB hBi hKT hUM hAgg hKron hL I
      (T := 700+(60*(∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L)+100)) ?_ ?_ ?_) ?_ (fun _ _ h => h)
    · omega
    · intro _ _; omega
    · intro h1 h2 h3; exact absurd ⟨h1, h2, h3⟩ hA
    · nlinarith
end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aTopKeyDoneA` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a `top`, `key`: the semantic equalities (slab, band number, `b`)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3k1ak_symm1 (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (z : Fin (h2QReqs x hp)) :
    ((finProdFinEquiv.symm z).1.val : ℕ) = z.val/(h2QSites x hp+1) := by
  simp [finProdFinEquiv, Fin.divNat, runs, h2q3k1tp_sites_eq x hp]

theorem h2q3k1ak_slab_eq (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (z : Fin (h2QReqs x hp)) :
    h2q3k1aSlab z = z.val/(h2QSites x hp+1)/(x.n*x.n) := by
  unfold h2q3k1aSlab; rw [h2q3k1ak_symm1]

theorem h2q3k1ak_bandNo_eq (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) (z : Fin (h2QReqs x hp)) (right : Bool)
    (q slab t res rq rr tq tr sd idx f w : ℕ)
    (hq : q = z.val/(h2QSites x hp+1)) (hslab : slab = q/(x.n*x.n)) (ht : t = q-slab*(x.n*x.n))
    (hres : res = h2q3wpRes x source t) (hsd : sd = oracleUnitSide x.p) (hrq : rq = res/sd)
    (hrr : rr = res-rq*sd) (htq : tq = t/x.n) (htr : tr = t-tq*x.n)
    (hidx : idx = if f = 1 then rq+sd*tq else rr+sd*tr) (hf : f = if right then 1 else 0)
    (hw : w = (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card*4^(outer x hp)) :
    h2q3k1aBandNo hn source z right = idx/w := by
  have hnn : 0 < x.n*x.n := Nat.mul_pos hn hn
  have hside : 0 < sd := by rw [hsd]; exact (oracleUnitSide_bounds hp).1
  have ht' : t = q%(x.n*x.n) := by rw [ht, hslab, Nat.mod_def]; ring_nf
  have htq' : tq = q/x.n%x.n := by rw [htq, ht', Nat.mod_mul_right_div_self]
  have htr' : tr = q%x.n := by
    rw [htr, htq, ht']
    have h1 : q%(x.n*x.n)%x.n = q%x.n := Nat.mod_mod_of_dvd q (Dvd.intro _ rfl)
    have h2 := Nat.mod_add_div (q%(x.n*x.n)) x.n
    have h3 : x.n*(q%(x.n*x.n)/x.n) = q%(x.n*x.n)/x.n*x.n := Nat.mul_comm _ _
    omega
  have hrr' : rr = res%sd := by
    rw [hrr, hrq]
    have h2 := Nat.mod_add_div res sd
    have h3 : sd*(res/sd) = res/sd*sd := Nat.mul_comm _ _
    omega
  have hpos := h2q3wpos_val x hp source hn q
  have hq1 : (finProdFinEquiv.symm z).1.val = q := by rw [h2q3k1ak_symm1, hq]
  have hpos2 : h2q3wPos x hp source hn q = (res%sd+sd*tr, res/sd+sd*tq) := by
    rw [hpos, hres, hsd, ← ht', htq', htr']
  unfold h2q3wPos at hpos2
  unfold h2q3k1aBandNo
  rw [hq1]
  simp only [Prod.mk.injEq] at hpos2
  obtain ⟨e1, e2⟩ := hpos2
  have hmid : (oracleUnitPackedLayout x q hp).middleBits = mid x hp := rfl
  dsimp only
  rw [hmid]
  unfold selectorPhysicalBandWidth
  rw [← hw]
  cases right
  · have : f ≠ 1 := by simp [hf]
    rw [if_neg this] at hidx
    simp only [Bool.false_eq_true, if_false]
    rw [hidx, e1, hrr']
  · have : f = 1 := by simp [hf]
    rw [if_pos this] at hidx
    simp only [if_true]
    rw [hidx, e2, hrq]

theorem h2q3k1ak_b_lt {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {d : ℕ} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem₀ mem : ℕ → ℤ} {live₀ live : Set ℤ}
    {o : H2Q3KObj x hp} {oc : ℕ}
    (h : H2Q3K1aPre Q ps lim d hn source plan b hb mem₀ mem live₀ live o oc) :
    b < 4^(mid x hp) := by
  obtain ⟨F, -, -⟩ := h2q3k1atr_facts (h2q3k1a2_pre h).1
  have h1 := F.b10.1
  have h2 := F.b10.2
  calc b < plan.shiftsL.length*plan.shiftsR.length := hb
    _ ≤ 2^mid x hp*2^mid x hp := Nat.mul_le_mul h1 h2
    _ = 4^mid x hp := by rw [← mul_pow]; norm_num

theorem h2q3k1ak_r0 {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {d : ℕ} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem₀ mem : ℕ → ℤ} {live₀ live : Set ℤ}
    {o : H2Q3KObj x hp} {oc : ℕ}
    (h : H2Q3K1aPre Q ps lim d hn source plan b hb mem₀ mem live₀ live o oc) :
    (o.r₀ : ℤ) ∈ live ∧ 0 ≤ mem o.r₀ ∧ o.r₀ < oc := by
  obtain ⟨hRec, hStd, hd, hfr, hsp, hW, hlow, hlive⟩ := h
  have hSeg := hRec.1
  have hSp := hRec.2.1
  have hr10 := hRec.2.2.2.1
  refine ⟨hlive (by simpa using hSp 0 (by norm_num) (by norm_num)), ?_, by omega⟩
  rw [hlow _ (by omega)]
  have := hSeg 0 (by simp)
  simp only [List.getElem_cons_zero, Nat.add_zero] at this
  rw [this]; positivity

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aTopKeyDoneD` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a `top`, `key`: the facts the core needs (part 1: words and the reads)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 6000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The word and space facts of the key, in plain naturals (`W = h2Q3KW x`). -/
theorem h2q3k1ak_words (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (S L cnt W : ℕ)
    (hs1 : 1 ≤ x.s) (hpn : x.p ≤ x.n) (hS : S = 2*L)
    (hP : ∀ i j, i ≤ 50 → j ≤ 3000 → 2^(i*S)*(x.n+1)^j ≤ W) (hcnt : 12^L ≤ cnt) :
    x.n*x.n ≤ W ∧ S+1 ≤ W ∧ x.n+1 ≤ W ∧ 8*x.n ≤ W ∧ 4*(x.n*x.n) ≤ W ∧ 2^L ≤ cnt ∧ 4^L ≤ cnt ∧
      8^L ≤ cnt := by
  have hn1 : 1 ≤ x.n := by omega
  obtain ⟨h8, h4⟩ := h2q3k1ak_n8 hn1
  have e0 := hP 0 2 (by norm_num) (by norm_num)
  have e1 := hP 1 0 (by norm_num) (by norm_num)
  have e2 := hP 0 1 (by norm_num) (by norm_num)
  have e3 := hP 0 4 (by norm_num) (by norm_num)
  simp only [zero_mul, pow_zero, one_mul, one_mul, pow_one, mul_one] at e0 e1 e2 e3
  have hSS : S+1 ≤ 2^S := Nat.lt_two_pow_self
  have hnn : x.n*x.n ≤ (x.n+1)^2 := by nlinarith
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
  · exact le_trans (Nat.pow_le_pow_left (by norm_num) L) hcnt
  · exact le_trans (Nat.pow_le_pow_left (by norm_num) L) hcnt
  · exact le_trans (Nat.pow_le_pow_left (by norm_num) L) hcnt

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aTopKeyDoneE` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a `top`, `key`: the specification from the core
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3k1ak_spec (Q : H2MDictReq) (ps : PlanStage) (a : ℕ) (P : Program)
    (hinst : Installed P a (h2q3k1akLib a)) : H2Q3K1aTpKeySpec Q ps 2000 a P := by
  obtain ⟨hB0, hPc, hPd, hPp, hPh, hPg, hPq⟩ := h2q3k1akLib_get hinst
  intro lim d x _ hp hn source plan b hb mem₀ mem live₀ live o z right oc hPre hLoc
  obtain ⟨ctx, red, m3, m4, m2, m5, m6, l2, l3, l4, l5, l6, s2, s4, s6, hres⟩ := h2q3k1ak_reads hPre
  obtain ⟨m1, m7, m8, -, m9, mb, l1, l7, l8, -, l9, lb, hr10, s7, s8⟩ := h2q3k1tp_reads hPre
  obtain ⟨hr0l, hr0n, hr0o⟩ := h2q3k1ak_r0 hPre
  have hblt := h2q3k1ak_b_lt hPre
  obtain ⟨hRec, hStd, hd, hfr, hsp, hW, hlow, hlive⟩ := hPre
  obtain ⟨hs1, hpn, hsp4⟩ := h2q3kw_of_rec hRec
  have hcnt12 := h2Q3KT_twelve_le_done hRec
  have hS : h2QSites x hp = 2*(mid x hp+outer x hp) := h2q3k1tp_sites_eq x hp
  have hdiv := h2q3k1tp_div_word x hp hn hs1 hpn hsp4 z
  have hzle := h2q3k1tp_z_le x hp hn hs1 z
  have hclog := h2q3k1tp_clog_le x hp hn hs1 z
  have hP := fun i j (hi : i ≤ 50) (hj : j ≤ 3000) => h2q3k1tp_pow_mul_le x hp hpn hsp4 i j hi hj
  have hsw := hStd.space_le
  have hWB : ∀ m : ℕ, m ≤ h2Q3KW x → (m : ℤ) ≤ lim.word := fun m hm =>
    le_trans (by exact_mod_cast hm) (show ((h2Q3KW x : ℕ) : ℤ) ≤ lim.word from hW)
  have hCW : h2Q3KColWs o.D = 64*(o.D.count+1)*(h2QSites x hp+8)^2+4096*(h2QSites x hp+8)^2 := rfl
  have hY : h2Q3KY o.D = (o.D.count+1)*(h2QSites x hp+1)^4+(Nat.log 2 x.n+1) := rfl
  have hLc : h2q3k1aLc oc (h2QSites x hp) = oc+16*((h2QSites x hp+8)*(h2QSites x hp+8)) := by
    unfold h2q3k1aLc; ring
  have hsl := h2q3k1ak_slab_eq x hp z
  have hsd0 := oracleUnitSide_bounds hp
  have hlg := h2q3k1tp_n_lt x.n hn
  rw [hLc] at hLoc
  have hgeq := h2q3k1ak_g_eq hLoc.2.2.1
  have hgle := h2q3k1ak_g_le (mid x hp) (outer x hp) (oc+16*((h2QSites x hp+8)*(h2QSites x hp+8))
    +(mid x hp+outer x hp)*(mid x hp+outer x hp)) mem
  have hdens := selectorPhysicalGoodCatalog_density (mid x hp) (outer x hp)
  have hcard1 : 1 ≤ (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card := by
    have h1 : (1 : ℝ) ≤ (((mid x hp+outer x hp).choose (mid x hp) : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have h2 : (0 : ℝ) < ((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card : ℝ) := by
      linarith
    exact_mod_cast h2
  have hbN := h2q3k1ak_bandNo_eq x hp hn source z right
  have hwd := h2q3k1ak_words x hp hn (h2QSites x hp) (mid x hp+outer x hp) o.D.count (h2Q3KW x) hs1 hpn
    hS hP hcnt12
  generalize hSd : h2QSites x hp = S at *
  set L := mid x hp + outer x hp with hLd
  obtain ⟨c, hc⟩ : ∃ c, c = Nat.clog 4 (z.val+1) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = z.val/(S+1) := ⟨_, rfl⟩
  obtain ⟨slab, hslab⟩ : ∃ slab, slab = q/(x.n*x.n) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = q-slab*(x.n*x.n) := ⟨_, rfl⟩
  obtain ⟨aa, haa⟩ : ∃ aa, aa = Nat.clog 4 x.p := ⟨_, rfl⟩
  obtain ⟨sd, hsd⟩ : ∃ sd, sd = 2^aa := ⟨_, rfl⟩
  obtain ⟨res, hresd⟩ : ∃ res, res = (mem (red+t)).toNat := ⟨_, rfl⟩
  obtain ⟨rq, hrq⟩ : ∃ rq, rq = res/sd := ⟨_, rfl⟩
  obtain ⟨rr, hrr⟩ : ∃ rr, rr = res-rq*sd := ⟨_, rfl⟩
  obtain ⟨tq, htq⟩ : ∃ tq, tq = t/x.n := ⟨_, rfl⟩
  obtain ⟨tr, htr⟩ : ∃ tr, tr = t-tq*x.n := ⟨_, rfl⟩
  obtain ⟨gt, hgt⟩ : ∃ gt, gt = oc+16*((S+8)*(S+8))+L*L := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = (h2q3k1abSg (mid x hp) mem gt (2^L)).length := ⟨_, rfl⟩
  obtain ⟨p4, hp4⟩ : ∃ p4, p4 = 4^(outer x hp) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = g*p4 := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = if right then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨idx, hidx⟩ : ∃ idx, idx = if f = 1 then rq+sd*tq else rr+sd*tr := ⟨_, rfl⟩
  obtain ⟨cb, hcb⟩ : ∃ cb, cb = Nat.clog 4 (idx+1) := ⟨_, rfl⟩
  obtain ⟨bn, hbn⟩ : ∃ bn, bn = idx/w := ⟨_, rfl⟩
  have hnn : 0 < x.n*x.n := Nat.mul_pos hn hn
  have ht' : t = q%(x.n*x.n) := by rw [ht, hslab, Nat.mod_def]; ring_nf
  have htlt : t < x.n*x.n := by rw [ht']; exact Nat.mod_lt _ hnn
  obtain ⟨hm1, hlr, hoc1, hres2⟩ := hres t htlt
  have hsdd : sd = oracleUnitSide x.p := by rw [hsd, haa]; rfl
  have hresE : res = h2q3wpRes x source t := by
    rw [hresd, hm1]; simp
  have hresl : res < sd*sd := by rw [hresE, hsdd]; exact hres2
  have hgw : g = (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card := by
    rw [hg, hgt]; exact hgeq
  have hwc : w = (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card*4^(outer x hp) := by
    rw [hw, hgw, hp4]
  have hw1 : 1 ≤ w := by
    rw [hwc]; exact Nat.mul_pos (by omega) (by positivity)
  have hbnE := hbN q slab t res rq rr tq tr sd idx f w hq hslab ht hresE hsdd hrq hrr htq htr hidx hf hwc
  have hslE : h2q3k1aSlab z = slab := by rw [hsl, hslab, hq]
  obtain ⟨hnnW, hSW, hn1W, h8nW, h4nnW, h2Lc, h4Lc, h8Lc⟩ := hwd
  have hw0 : (0 : ℤ) ≤ lim.word := by have := hStd.const_le; omega
  obtain ⟨B, hBd⟩ : ∃ B, B = lim.word.toNat := ⟨_, rfl⟩
  have hBB : (B : ℤ) = lim.word := by rw [hBd]; exact Int.toNat_of_nonneg hw0
  have hWB' : ∀ m : ℕ, m ≤ h2Q3KW x → m ≤ B := fun m hm => by have := hWB m hm; omega
  have hsB : lim.space ≤ B := by omega
  have hn1 : 1 ≤ x.n := hn
  obtain ⟨hU64, hU4, hSS, hS8⟩ := h2q3k1ak_U S
  have hLS : L ≤ S := by omega
  have hLL : L*L ≤ S*S := Nat.mul_le_mul hLS hLS
  have hspc := h2q3k1ak_spc oc S o.D.count lim.space (by rw [hCW] at hsp; exact hsp)
  have hcntB : o.D.count ≤ B := by omega
  have hz1 : z.val+1 ≤ B := by
    have h1 : x.n^3 ≤ (x.n+1)^3 := Nat.pow_le_pow_left (by omega) 3
    have h2 : S+1 ≤ 2^S := Nat.lt_two_pow_self
    have h3 := hP 1 3 (by norm_num) (by norm_num)
    apply hWB'
    calc z.val+1 ≤ x.n^3*(S+1) := hzle
      _ ≤ (x.n+1)^3*2^S := Nat.mul_le_mul h1 h2
      _ = 2^(1*S)*(x.n+1)^3 := by ring
      _ ≤ _ := h3
  have hc' : Nat.clog 4 (z.val+1) = c := hc.symm
  rw [hc'] at hdiv
  have h4c : 4^c = 2^(c+c) := by rw [← two_mul, pow_mul]; norm_num
  have hzm : z.val < 2^(c+c) := by
    have := Nat.le_pow_clog (b := 4) (by norm_num) (z.val+1)
    rw [← hc, h4c] at this; omega
  have h2c : 2^(c+c) ≤ (S+1)*2^(c+c) := Nat.le_mul_of_pos_left _ (by omega)
  have hcc : c+c < 2^(c+c) := Nat.lt_two_pow_self
  have hXc : 2^(c+c) < 4*(z.val+1) := by
    have := h2q3k1ak_pow_clog_lt (z.val+1) (by omega)
    rw [← hc, h4c] at this; exact this
  have hdw23 := fun m (hm : m ≤ x.n*x.n) => h2q3k1ak_dw2 hn1 hm hXc hzle (Nat.lt_two_pow_self)
    (hP 1 8 (by norm_num) (by norm_num))
  have hside' : sd*sd < 4*x.p := by rw [hsdd]; exact hsd0.2.2.2
  have hsdp : sd ≤ x.p := by rw [hsdd]; exact hsd0.2.1
  have h4aa : 4^aa = sd*sd := by rw [hsd, ← mul_pow]; norm_num
  have hpsd : x.p ≤ sd*sd := by rw [hsdd]; exact hsd0.2.2.1
  have hsdpos : 1 ≤ sd := by rw [hsdd]; exact hsd0.1
  have haasd : aa < sd := by rw [hsd]; exact Nat.lt_two_pow_self
  have hpowj : ∀ j ≤ aa, 2^j ≤ B := fun j hj => hWB' _ (by
    have : 2^j ≤ 2^aa := Nat.pow_le_pow_right (by norm_num) hj
    omega)
  have hidxle := h2q3k1ak_idx_le hn1 hsdpos hresl htlt hrq hrr htq htr hidx
  have hsdn : sd ≤ x.n := le_trans hsdp hpn
  have hsn : sd*x.n ≤ x.n*x.n := Nat.mul_le_mul_right _ hsdn
  have hcbX : 2^(cb+cb) < 4*(x.n*x.n) := by
    have := h2q3k1ak_pow_clog_lt (idx+1) (by omega)
    rw [← hcb, show 4^cb = 2^(cb+cb) by rw [← two_mul, pow_mul]; norm_num] at this
    omega
  have hgk : g ≤ 2^L := by rw [hg]; exact h2q3k1ak_g_le _ _ _ _
  have hwle := h2q3k1ak_w_le hS hgk (show outer x hp ≤ L by omega) hp4 hw
  have hw8 : w ≤ o.D.count := by
    have h1 : 4^(outer x hp) ≤ 4^L := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : w ≤ 2^L*4^L := by rw [hw, hp4]; exact Nat.mul_le_mul hgk h1
    have h3 : 2^L*4^L = 8^L := by rw [← mul_pow]; norm_num
    omega
  have hB100 : 100 ≤ B := by have := hStd.const_le; omega
  have hocsp : oc+16 ≤ lim.space := by omega
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18⟩ :=
    h2q3k1ak_addr hr10 s2 s4 s6 s7 s8 hocsp hsB
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ :=
    h2q3k1ak_s3 hspc hgt hLS hS h2Lc hsB hU4 hS8 hLL
  have hH : ∀ r0' : Set ℤ, live ⊆ r0' → H2q3k1akGHyp (mid x hp) L gt o.r₀ mem r0' lim.space := by
    intro r0' hsub
    rw [hgt]
    exact h2q3k1ak_ghyp hLoc hsub (show oc+16*((S+8)*(S+8))+L*L+2^L ≤ lim.space by omega)
      hr0l hr0n (by omega)
  have h4cb : 4^cb = 2^(cb+cb) := by rw [← two_mul, pow_mul]; norm_num
  have hidxm : idx < 2^(cb+cb) := by
    have := Nat.le_pow_clog (b := 4) (by norm_num) (idx+1)
    rw [← hcb, h4cb] at this
    omega
  have hbB : b ≤ B := by
    have h1 : 4^(mid x hp) ≤ 4^L := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hslB : slab ≤ B := by
    have h1 := Nat.div_le_self q (x.n*x.n)
    have h2 := Nat.div_le_self z.val (S+1)
    omega
  have hbnB : bn ≤ B := by
    have h1 := Nat.div_le_self idx w
    have : idx+1 ≤ B := hWB' _ (by omega)
    omega
  have hbody := h2q3k1akKey_core (lim := lim) (P := P) (d := d) (a := a) (B := B) hStd hBB.le
    (by omega) hPc hPd hPp hPh hPg hPq
    o.r₀ z.val f oc o.rw o.r₁ ctx red x.n x.p o.dsc S (mid x hp) mem live
    c q slab t aa sd res rq rr tq tr L gt g (outer x hp) p4 w idx cb bn b
    m1 m2 m3 m4 m5 m6 m7 m8 m9 mb
    hc hq hslab ht haa hsd hresd.symm hrq hrr htq htr (by omega) hS hgt hg (by omega) hp4 hw hidx
    hcb hbn
    (by exact_mod_cast l1) (by exact_mod_cast l2) (by exact_mod_cast l3) (by exact_mod_cast l4)
    (by exact_mod_cast l5) (by exact_mod_cast l6) (by exact_mod_cast l7) (by exact_mod_cast l8)
    (by exact_mod_cast l9)
    a1 a2 a3 a4 a5 a6 a7 a8 a9
    (by omega) a10 a11 a12 a13 a14 (hWB' _ hnnW) (hWB' _ hSW)
    hn1 hz1 (by omega)
    (by rw [h4c]; exact hWB' _ (by omega))
    (hWB' _ (by omega)) hzm (by omega)
    (hWB _ hdiv) (hWB _ (hdw23 _ le_rfl)) (hWB _ (hdw23 x.n (Nat.le_mul_self _)))
    (hWB _ (by rw [← hsd]; omega))
    (fun _ => ⟨hoc1.trans_le (Nat.le_trans (Nat.le_add_right _ _) hocsp), hlr,
      hoc1.le.trans (Nat.le_trans (Nat.le_add_right _ _) (hocsp.trans hsB))⟩) (fun _ => by rw [hm1]; exact Int.natCast_nonneg _) hresl
    (by rw [h4aa]; exact hWB' _ (by omega)) hsdn (hWB' _ (by omega)) hpowj (hWB _ (by omega))
    (by omega) (by omega) c1 (by omega) c2 c3 c4 c5 c6 c7 c8
    (fun j hj => le_trans (Nat.pow_le_pow_right (by norm_num) (show j ≤ L by omega))
      (by omega)) (by rw [← hBB]; exact_mod_cast (show outer x hp ≤ B by omega))
    (by rw [← hw]; omega) hH
    (hWB' _ (by omega)) (by rw [h4cb]; exact hWB' _ (by omega))
    (hWB' _ (by have := Nat.lt_two_pow_self (n := cb+cb); omega)) hw1 hidxm
    (hWB _ (h2q3k1ak_dw hn1 hwle hcbX (hP 2 5 (by norm_num) (by norm_num))))
    (by exact_mod_cast lb) a16 a15 hbB hslB a17 a18 hbnB
  have hclog' := hclog
  rw [hc'] at hclog'
  have hcbl : cb ≤ Nat.log 2 x.n+1 := by
    rw [hcb]; exact h2q3k1ak_clog_lg hlg (by omega)
  have haal : aa ≤ Nat.log 2 x.n+1 := by
    rw [haa]; exact h2q3k1ak_clog_lg' hlg hpn
  have hcost := h2q3k1ak_cost hcbl haal hclog' h2Lc hLS
  refine IMeets.of_body hB0 ?_
  have hσ : (⟨frame [(o.r₀ : ℤ), (z.val : ℤ), (if right then 1 else 0), (oc : ℤ)], mem⟩ : State) =
      (m3init [o.r₀, z.val, f, oc] mem live).σ := by
    rw [m3init_σ]; subst hf; cases right <;> simp
  rw [hσ]
  have hYb : 100+(500+300*c+100*aa)+(2^L*(60*(L+1)^2+70)+100*L+400)+(200+100*cb) ≤
      2000*h2Q3KY o.D := by rw [hY]; exact hcost
  refine IEnds.mono hbody hYb ?_
  rintro σ' r' ⟨hm', hr'⟩
  rw [hslE, hbnE, ← hbn]
  exact h2q3k1ak_post hm' hr'


end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aTopKey` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a `top`: the leaf `key`

Status: proved (`h2q3k1atp_key_done`). Procedures `TopKeyPow`, `TopKeyPcm`, `TopKeyGsum`,
`TopKeyGsumRun`, reads `TopKeyReads`, code `TopKeyCode`, runs `TopKeyRun`, `TopKeyOk2`, `TopKeyOkB`,
`TopKeyOkA`, `TopKeyOk3`, `TopKeyQt1`, body `TopKeyCore`, assembly `TopKeyDoneA` (slab, band number),
`TopKeyDoneB` (good-table sum, post), `TopKeyDoneC`, `TopKeyDoneC2` (arithmetic), `TopKeyDoneD`
(word facts), spec `TopKeyDoneE`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3k1atp_key_done : type_of% @h2q3k1atp_key := by
  intro Q ps
  refine ⟨2000, ⟨{
    lib := fun a => h2q3k1akLib a
    len := 7
    hlen := fun a => by simp [h2q3k1akLib]
    ent := ![0]
    spec := fun a P base hown hinst _ => ?_ }⟩⟩
  have hA : a = base := by simpa using hown 0
  subst hA
  exact h2q3k1ak_spec Q ps a P hinst

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2q3k1atp_key_done

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX1Pow` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X1: the procedure `pow2(n) = 2^n`

Locals `0 n, 1 N, 2 i`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def h2q3osx1PowPre : List Sm := [.set 1 (k 1)]
def h2q3osx1PowBody : List Sm := [.set 1 (v 1 +' v 1)]
def h2q3osx1PowPost : List Sm := [.set 0 (v 1)]

def h2q3osx1Pow : Stmt :=
  smStmt h2q3osx1PowPre ;; (Stmt.for 2 (v 0) (smStmt h2q3osx1PowBody) ;; smStmt h2q3osx1PowPost)

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3osx1_pow_iter (E : SmEnv) (n : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) :
    ∀ j ≤ n, ∀ s, s = smIter E h2q3osx1PowBody 2 (smRun E h2q3osx1PowPre (m3init [n] μ r0)) j →
      s.ρ 0 = n ∧ s.ρ 1 = 2^j ∧ s.ρ 2 = j ∧ s.μ = μ ∧ s.r = r0 := by
  intro j
  induction j with
  | zero =>
    intro _ s hs
    subst hs
    simp [smIter, smRun, h2q3osx1PowPre, Sm.step, m3init, slEv]
  | succ j ih =>
    intro hj s hs
    obtain ⟨h0, h1, h2, hm, hr⟩ := ih (by omega) _ rfl
    subst hs
    simp only [smIter]
    generalize smIter E h2q3osx1PowBody 2 (smRun E h2q3osx1PowPre (m3init [n] μ r0)) j = s' at *
    simp only [smRun, h2q3osx1PowBody, Sm.step, slEv, h0, h1, h2]
    simp [Function.update_apply, h0, h1, hm, hr, pow_succ]
    omega

theorem h2q3osx1_pow_imeets (E : SmEnv) {p : ℕ} {B : ℕ} (hB : (B : ℤ) ≤ lim.word)
    (hp : P[p]? = some h2q3osx1Pow) (n : ℕ) (hnB : 2^n ≤ B) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hn : (n : ℤ) ≤ lim.word) :
    IMeets lim P p d [(n : ℤ)] μ r0 (13*n+14)
      fun ret μ' r' => ret = ((2^n : ℕ) : ℤ) ∧ μ' = μ ∧ r0 ⊆ r' := by
  have hit := h2q3osx1_pow_iter E n μ r0
  have hrun := fun j (hj : j ≤ n) => hit j hj _ rfl
  have h := m3proc3_imeets (lim := lim) (P := P) (d := d) E hB h2q3osx1PowPre h2q3osx1PowPost
    h2q3osx1PowBody 2 (v 0) n [n] μ r0 hp ?_ ?_ ?_ ?_ ?_ hn
  · refine (by simpa using h : IMeets lim P p d [(n : ℤ)] μ r0 _ _).mono ?_ ?_
    · unfold m3cost
      simp only [smCost, Sm.cost, Expr.cost, h2q3osx1PowPre, h2q3osx1PowPost, h2q3osx1PowBody,
        Finset.sum_const, Finset.card_range, smul_eq_mul]
      omega
    · rintro ret μ' r' ⟨h1, h2, h3⟩
      obtain ⟨a0, a1, a2, am, ar⟩ := hrun n le_rfl
      unfold m3fin at h1 h2 h3
      simp only [smRun, h2q3osx1PowPost, Sm.step, slEv, Function.update_apply, a1, am, ar,
        ite_true] at h1 h2 h3
      exact ⟨h1, h2, h3⟩
  · simp [h2q3osx1PowPre, smOk, Sm.ok, slRok]; exact le_trans Nat.one_le_two_pow hnB
  · simp [h2q3osx1PowBody, Sm.dest]
  · intro j hj
    obtain ⟨a0, -, -, -, -⟩ := hrun j hj
    exact ⟨by trivial, a0⟩
  · intro j hj
    obtain ⟨a0, a1, a2, am, ar⟩ := hrun j (by omega)
    generalize smIter E h2q3osx1PowBody 2 (smRun E h2q3osx1PowPre (m3init [n] μ r0)) j = s' at *
    have : 2^j+2^j ≤ B := by
      calc 2^j+2^j = 2^(j+1) := by ring
        _ ≤ 2^n := Nat.pow_le_pow_right (by norm_num) hj
        _ ≤ B := hnB
    simp only [smOk, h2q3osx1PowBody, Sm.ok, slRok, slEv, a1, and_true]
    exact ⟨trivial, trivial, this⟩
  · simp [h2q3osx1PowPost, smOk, Sm.ok, slRok]

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX1Copy` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X1: the procedure `copy(a, off, m, qe)`: `mem[a+off+i] := mem[a+i] + qe` for `i < m ≤ off`

Locals `0 a, 1 off, 2 m, 3 qe, 4 i, 5 t`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def h2q3osx1CopyBody : List Sm :=
  [.ld 5 (v 0 +' v 4), .st ((v 0 +' v 1) +' v 4) (v 5 +' v 3)]

def h2q3osx1Copy : Stmt :=
  smStmt [] ;; (Stmt.for 4 (v 2) (smStmt h2q3osx1CopyBody) ;; smStmt [])

/-- The memory after copying the first `j` cells. -/
def h2q3osx1CopyMem (μ : ℕ → ℤ) (a off j qe : ℕ) : ℕ → ℤ :=
  fun z => if a+off ≤ z ∧ z < a+off+j then (((μ (z-off)).toNat + qe : ℕ) : ℤ) else μ z

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3osx1_copy_iter (E : SmEnv) (a off m qe : ℕ) (hm : m ≤ off) (μ : ℕ → ℤ) (r0 : Set ℤ) :
    ∀ j ≤ m, ∀ s, s = smIter E h2q3osx1CopyBody 4 (smRun E [] (m3init [a, off, m, qe] μ r0)) j →
      s.ρ 0 = a ∧ s.ρ 1 = off ∧ s.ρ 2 = m ∧ s.ρ 3 = qe ∧ s.ρ 4 = j ∧
      s.μ = h2q3osx1CopyMem μ a off j qe ∧ r0 ⊆ s.r ∧ m3cells (a+off) j ⊆ s.r := by
  intro j
  induction j with
  | zero =>
    intro _ s hs
    subst hs
    refine ⟨by simp [smIter, smRun, m3init], by simp [smIter, smRun, m3init],
      by simp [smIter, smRun, m3init], by simp [smIter, smRun, m3init],
      by simp [smIter, smRun, m3init], ?_, by simp [smIter, smRun, m3init], ?_⟩
    · funext z; simp [smIter, smRun, m3init, h2q3osx1CopyMem]
    · intro z hz; simp only [m3cells, Set.mem_ofPred_eq] at hz; omega
  | succ j ih =>
    intro hj s hs
    obtain ⟨h0, h1, h2, h3, h4, hm', hr, hc⟩ := ih (by omega) _ rfl
    subst hs
    simp only [smIter]
    generalize smIter E h2q3osx1CopyBody 4 (smRun E [] (m3init [a, off, m, qe] μ r0)) j = s' at *
    simp only [smRun, h2q3osx1CopyBody, Sm.step, slEv, Function.update_apply, h0, h1, h3, h4]
    refine ⟨by simp, by simp, by simp [h2], by simp, by simp, ?_, ?_, ?_⟩
    · have hrd : s'.μ (a+j) = μ (a+j) := by
        rw [hm']; simp only [h2q3osx1CopyMem]; rw [if_neg (by omega)]
      funext z
      simp only [Function.update_apply, hrd, hm', h2q3osx1CopyMem, ite_true]
      simp only [show ¬ ((0:ℕ) = 5) by omega, show ¬ ((1:ℕ) = 5) by omega,
        show ¬ ((4:ℕ) = 5) by omega, show ¬ ((3:ℕ) = 5) by omega, ite_false, ite_true]
      by_cases hz : z = a+off+j
      · subst hz
        have : a+off+j-off = a+j := by omega
        simp [this, hrd]
      · rw [if_neg hz]
        by_cases h : a+off ≤ z ∧ z < a+off+j
        · rw [if_pos h, if_pos ⟨h.1, by omega⟩]
        · rw [if_neg h, if_neg (by omega)]
    · intro z hz; exact Set.mem_insert_of_mem _ (hr hz)
    · intro z hz
      simp only [m3cells, Set.mem_ofPred_eq] at hz
      by_cases h : z = ((a+off+j : ℕ) : ℤ)
      · subst h; simp only [show ¬ ((0:ℕ) = 5) by omega, show ¬ ((1:ℕ) = 5) by omega,
          show ¬ ((4:ℕ) = 5) by omega, ite_false, h0, h1, h4]
        exact Set.mem_insert _ _
      · refine Set.mem_insert_of_mem _ (hc ?_)
        simp only [m3cells, Set.mem_ofPred_eq]; push_cast at h hz ⊢; omega

theorem h2q3osx1_copy_cost (E : SmEnv) (s0 : SlSt) (n : ℕ) :
    m3cost E [] h2q3osx1CopyBody [] 4 (v 2) n s0 = 22*n+6 := by
  unfold m3cost
  simp [smCost, Sm.cost, Expr.cost, h2q3osx1CopyBody, Finset.sum_const]
  ring

theorem h2q3osx1_copy_imeets (E : SmEnv) {p : ℕ} {B : ℕ} (hB : (B : ℤ) ≤ lim.word)
    (hp : P[p]? = some h2q3osx1Copy) (a off m qe : ℕ) (hm : m ≤ off) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hsp : a+off+m ≤ lim.space) (hsB : lim.space ≤ B) (hnn : ∀ i < m, 0 ≤ μ (a+i))
    (hv : ∀ i < m, (μ (a+i)).toNat + qe ≤ B) (hin : m3cells a m ⊆ r0)
    (hn : (m : ℤ) ≤ lim.word) :
    IMeets lim P p d [(a : ℤ),(off : ℤ),(m : ℤ),(qe : ℤ)] μ r0 (22*m+6)
      fun ret μ' r' => ret = (a : ℤ) ∧ μ' = h2q3osx1CopyMem μ a off m qe ∧ r0 ⊆ r' ∧
        m3cells (a+off) m ⊆ r' := by
  have hit := h2q3osx1_copy_iter E a off m qe hm μ r0
  refine (m3proc3_imeets (d := d) E hB [] [] h2q3osx1CopyBody 4 (v 2) m [a, off, m, qe] μ r0 hp
    ?_ ?_ ?_ ?_ ?_ hn).mono (by rw [h2q3osx1_copy_cost]) ?_
  · trivial
  · simp [h2q3osx1CopyBody, Sm.dest]
  · intro j hj
    obtain ⟨h0, h1, h2, h3, h4, -⟩ := hit j hj _ rfl
    exact ⟨trivial, by simp only [slEv]; exact h2⟩
  · intro j hj
    obtain ⟨h0, h1, h2, h3, h4, hm', hr, hc⟩ := hit j hj.le _ rfl
    generalize smIter E h2q3osx1CopyBody 4 (smRun E [] (m3init [a, off, m, qe] μ r0)) j = s at *
    have hrd : s.μ (a+j) = μ (a+j) := by
      rw [hm']; simp only [h2q3osx1CopyMem]; rw [if_neg (by omega)]
    simp only [smOk, h2q3osx1CopyBody, Sm.ok, Sm.step, slRok, slEv, h0, h1, h3, h4, and_true,
      Function.update_apply, show ¬ ((0:ℕ) = 5) by omega, show ¬ ((1:ℕ) = 5) by omega,
      show ¬ ((4:ℕ) = 5) by omega, show ¬ ((3:ℕ) = 5) by omega, ite_false, ite_true, true_and]
    have hmem : ((a+j : ℕ) : ℤ) ∈ s.r := hr (hin (by simp only [m3cells, Set.mem_ofPred_eq]; push_cast; omega))
    rw [hrd]
    exact ⟨⟨by omega, by omega, hmem, hnn j hj⟩, ⟨by omega, by omega⟩, hv j hj, by omega⟩
  · trivial
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨h0, -, -, -, -, hm', hr, hc⟩ := hit m le_rfl _ rfl
    simp only [m3fin, smRun] at h1 h2 h3 h0 hm' hr hc
    rw [h0] at h1 ; rw [hm'] at h2
    exact ⟨h1, h2, hr.trans h3, hc.trans h3⟩

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX1Cmp` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X1: the procedure `cmp(out, cur, N, Nk)`

Keeps the entries `e` of `[out, out+cur)` with `Nk ≤ e < Nk+N`, packed to the front as `e - Nk`;
returns their number. Locals `0 out, 1 cur, 2 N, 3 Nk, 4 i, 5 e, 6 d, 7 cnt, 8 wa, 9 wv`. A miss
rewrites cell `out+i` with its own value (so the memory is a closed form).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def h2q3osx1CmpPre : List Sm := [.set 7 (k 0)]
def h2q3osx1CmpBody : List Sm :=
  [.ld 5 (v 0 +' v 4), .set 6 (v 2), .cset (.lt (v 3) (v 5 +' k 1)) 6 (v 5 -' v 3),
   .set 8 (v 0 +' v 4), .set 9 (v 5),
   .cset (.lt (v 6) (v 2)) 8 (v 0 +' v 7), .cset (.lt (v 6) (v 2)) 9 (v 6),
   .st (v 8) (v 9), .cset (.lt (v 6) (v 2)) 7 (v 7 +' k 1)]
def h2q3osx1CmpPost : List Sm := [.set 0 (v 7)]

def h2q3osx1Cmp : Stmt :=
  smStmt h2q3osx1CmpPre ;; (Stmt.for 4 (v 1) (smStmt h2q3osx1CmpBody) ;; smStmt h2q3osx1CmpPost)

/-- The kept entries among the first `j` cells. -/
def h2q3osx1CmpLs (μ : ℕ → ℤ) (out j N Nk : ℕ) : List ℕ :=
  ((((List.range j).map fun i => (μ (out+i)).toNat).filter fun e => decide (Nk ≤ e ∧ e < Nk+N)).map
    (· - Nk))

/-- The memory after the pass: the list at the front. -/
def h2q3osx1CmpMem (μ : ℕ → ℤ) (out : ℕ) (L : List ℕ) : ℕ → ℤ :=
  fun z => if out ≤ z ∧ z < out+L.length then ((L.getD (z-out) 0 : ℕ) : ℤ) else μ z

theorem h2q3osx1_cmpLs_succ (μ : ℕ → ℤ) (out j N Nk : ℕ) :
    h2q3osx1CmpLs μ out (j+1) N Nk = h2q3osx1CmpLs μ out j N Nk ++
      (if Nk ≤ (μ (out+j)).toNat ∧ (μ (out+j)).toNat < Nk+N then [(μ (out+j)).toNat - Nk] else []) := by
  unfold h2q3osx1CmpLs
  rw [List.range_succ, List.map_append, List.filter_append, List.map_append]
  by_cases h : Nk ≤ (μ (out+j)).toNat ∧ (μ (out+j)).toNat < Nk+N <;> simp [h]

theorem h2q3osx1_cmpLs_len (μ : ℕ → ℤ) (out j N Nk : ℕ) : (h2q3osx1CmpLs μ out j N Nk).length ≤ j := by
  unfold h2q3osx1CmpLs
  simp only [List.length_map]
  refine le_trans (List.length_filter_le _ _) (by simp)

theorem h2q3osx1_cmpMem_snoc (μ : ℕ → ℤ) (out : ℕ) (L : List ℕ) (x : ℕ) :
    h2q3osx1CmpMem μ out (L ++ [x]) = Function.update (h2q3osx1CmpMem μ out L) (out+L.length) (x : ℤ) := by
  funext z
  simp only [h2q3osx1CmpMem, Function.update_apply, List.length_append, List.length_singleton]
  by_cases h1 : z = out+L.length
  · subst h1
    simp [List.getD_eq_getElem?_getD]
  · rw [if_neg h1]
    by_cases h2 : out ≤ z ∧ z < out+L.length
    · rw [if_pos h2, if_pos ⟨h2.1, by omega⟩]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (show z-out < L.length by omega)]
    · rw [if_neg h2, if_neg (by omega)]

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3osx1_cmp_iter (E : SmEnv) (out cur N Nk : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hnn : ∀ i < cur, 0 ≤ μ (out+i)) :
    ∀ j ≤ cur, ∀ s, s = smIter E h2q3osx1CmpBody 4 (smRun E h2q3osx1CmpPre
        (m3init [out, cur, N, Nk] μ r0)) j →
      s.ρ 0 = out ∧ s.ρ 1 = cur ∧ s.ρ 2 = N ∧ s.ρ 3 = Nk ∧ s.ρ 4 = j ∧
      s.ρ 7 = (h2q3osx1CmpLs μ out j N Nk).length ∧
      s.μ = h2q3osx1CmpMem μ out (h2q3osx1CmpLs μ out j N Nk) ∧ r0 ⊆ s.r ∧
      m3cells out (h2q3osx1CmpLs μ out j N Nk).length ⊆ s.r := by
  intro j
  induction j with
  | zero =>
    intro _ s hs
    subst hs
    refine ⟨by simp [smIter, smRun, m3init, h2q3osx1CmpPre, Sm.step], by simp [smIter, smRun, m3init, h2q3osx1CmpPre, Sm.step],
      by simp [smIter, smRun, m3init, h2q3osx1CmpPre, Sm.step], by simp [smIter, smRun, m3init, h2q3osx1CmpPre, Sm.step],
      by simp [smIter, smRun, m3init, h2q3osx1CmpPre, Sm.step], by simp [smIter, smRun, m3init, h2q3osx1CmpPre, Sm.step, slEv, h2q3osx1CmpLs], ?_, by simp [smIter, smRun, m3init, h2q3osx1CmpPre, Sm.step], ?_⟩
    · funext z; simp [smIter, smRun, m3init, h2q3osx1CmpPre, Sm.step, h2q3osx1CmpMem, h2q3osx1CmpLs]
    · intro z hz; simp only [m3cells, Set.mem_ofPred_eq, h2q3osx1CmpLs] at hz; simp at hz; omega
  | succ j ih =>
    intro hj s hs
    obtain ⟨h0, h1, h2, h3, h4, h7, hm', hr, hc⟩ := ih (by omega) _ rfl
    subst hs
    simp only [smIter]
    generalize smIter E h2q3osx1CmpBody 4 (smRun E h2q3osx1CmpPre (m3init [out, cur, N, Nk] μ r0)) j = s' at *
    have hlen := h2q3osx1_cmpLs_len μ out j N Nk
    have hrd : s'.μ (out+j) = μ (out+j) := by
      rw [hm']; simp only [h2q3osx1CmpMem]; rw [if_neg (by omega)]
    have hnj := hnn j (by omega)
    rw [h2q3osx1_cmpLs_succ]
    have hrd' : (s'.μ (out+j)).toNat = (μ (out+j)).toNat := by rw [hrd]
    generalize he : (μ (out+j)).toNat = e at *
    by_cases hA : Nk ≤ e ∧ e < Nk+N
    · have hA1 : Nk < e+1 := by omega
      have hA2 : e - Nk < N := by omega
      rw [if_pos hA]
      simp [smRun, h2q3osx1CmpBody, Sm.step, slEv, Cn.b, Function.update_apply, h0, h1, h2, h3, h4, h7, hrd', hA1, hA2]
      refine ⟨by rw [h2q3osx1_cmpMem_snoc, hm'], fun z hz => Set.mem_insert_of_mem _ (hr hz), ?_⟩
      intro z hz
      simp only [m3cells, Set.mem_ofPred_eq] at hz
      by_cases h : z = ((out + (h2q3osx1CmpLs μ out j N Nk).length : ℕ) : ℤ)
      · subst h; push_cast; exact Set.mem_insert _ _
      · refine Set.mem_insert_of_mem _ (hc ?_)
        simp only [m3cells, Set.mem_ofPred_eq]; push_cast at h hz ⊢; omega
    · rw [if_neg hA]
      have hmem : Function.update s'.μ (out+j) (e : ℤ) = s'.μ := by
        have hv : μ (out+j) = (e : ℤ) := by omega
        funext z
        by_cases hz : z = out+j
        · subst hz; simp [hrd, hv]
        · simp [Function.update_apply, hz]
      by_cases hge : Nk ≤ e
      · have hA1 : Nk < e+1 := by omega
        have hA2 : ¬ e - Nk < N := by omega
        simp [smRun, h2q3osx1CmpBody, Sm.step, slEv, Cn.b, Function.update_apply, h0, h1, h2, h3, h4, h7, hrd', hA1, hA2]
        rw [hmem]
        exact ⟨hm', fun z hz => Set.mem_insert_of_mem _ (hr hz), fun z hz => Set.mem_insert_of_mem _ (hc hz)⟩
      · have hA1 : ¬ Nk < e+1 := by omega
        simp [smRun, h2q3osx1CmpBody, Sm.step, slEv, Cn.b, Function.update_apply, h0, h1, h2, h3, h4, h7, hrd', hA1]
        rw [hmem]
        exact ⟨hm', fun z hz => Set.mem_insert_of_mem _ (hr hz), fun z hz => Set.mem_insert_of_mem _ (hc hz)⟩

theorem h2q3osx1_cmp_ok (E : SmEnv) (lim : Limits) (P : Program) (d B out cur N Nk j : ℕ)
    (μ : ℕ → ℤ) (r0 : Set ℤ) (s' : SlSt) (hj : j < cur)
    (hsp : out+cur ≤ lim.space) (hsB : lim.space ≤ B) (hB1 : 1 ≤ B)
    (hv : ∀ i < cur, (μ (out+i)).toNat + 1 ≤ B) (hnn : ∀ i < cur, 0 ≤ μ (out+i))
    (hin : m3cells out cur ⊆ r0)
    (h0 : s'.ρ 0 = out) (h1 : s'.ρ 1 = cur) (h2 : s'.ρ 2 = N) (h3 : s'.ρ 3 = Nk) (h4 : s'.ρ 4 = j)
    (h7 : s'.ρ 7 = (h2q3osx1CmpLs μ out j N Nk).length)
    (hm' : s'.μ = h2q3osx1CmpMem μ out (h2q3osx1CmpLs μ out j N Nk)) (hr : r0 ⊆ s'.r) :
    smOk E lim P d B h2q3osx1CmpBody s' := by
  have hlen := h2q3osx1_cmpLs_len μ out j N Nk
  have hrd : s'.μ (out+j) = μ (out+j) := by
    rw [hm']; simp only [h2q3osx1CmpMem]; rw [if_neg (by omega)]
  have hrd' : (s'.μ (out+j)).toNat = (μ (out+j)).toNat := by rw [hrd]
  have hmem : ((out+j : ℕ) : ℤ) ∈ s'.r := hr (hin (by simp only [m3cells, Set.mem_ofPred_eq]; push_cast; omega))
  have hnj := hnn j hj
  have hvj := hv j hj
  generalize he : (μ (out+j)).toNat = e at *
  by_cases hA : Nk ≤ e ∧ e < Nk+N
  · have hA1 : Nk < e+1 := by omega
    have hA2 : e - Nk < N := by omega
    simp [smOk, h2q3osx1CmpBody, Sm.ok, Sm.step, slRok, slEv, Cn.ok, Cn.b, Function.update_apply, h0, h1, h2, h3, h4, h7, hrd', hA1, hA2]
    refine ⟨⟨by omega, by omega, by exact_mod_cast hmem, by rw [hrd]; exact hnj⟩, ?_⟩
    omega
  · by_cases hge : Nk ≤ e
    · have hA1 : Nk < e+1 := by omega
      have hA2 : ¬ e - Nk < N := by omega
      simp [smOk, h2q3osx1CmpBody, Sm.ok, Sm.step, slRok, slEv, Cn.ok, Cn.b, Function.update_apply, h0, h1, h2, h3, h4, h7, hrd', hA1, hA2]
      refine ⟨⟨by omega, by omega, by exact_mod_cast hmem, by rw [hrd]; exact hnj⟩, ?_⟩
      omega
    · have hA1 : ¬ Nk < e+1 := by omega
      simp [smOk, h2q3osx1CmpBody, Sm.ok, Sm.step, slRok, slEv, Cn.ok, Cn.b, Function.update_apply, h0, h1, h2, h3, h4, h7, hrd', hA1]
      refine ⟨⟨by omega, by omega, by exact_mod_cast hmem, by rw [hrd]; exact hnj⟩, ?_⟩
      omega

theorem h2q3osx1_cmp_cost (E : SmEnv) (out cur N Nk : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) :
    m3cost E h2q3osx1CmpPre h2q3osx1CmpBody h2q3osx1CmpPost 4 (v 1) cur
      (m3init [out, cur, N, Nk] μ r0) = 56*cur+10 := by
  unfold m3cost
  simp [smCost, Sm.cost, Expr.cost, Cn.cost, h2q3osx1CmpBody, h2q3osx1CmpPre, h2q3osx1CmpPost,
    Finset.sum_const]
  ring

theorem h2q3osx1_cmp_imeets (E : SmEnv) {p : ℕ} {B : ℕ} (hB : (B : ℤ) ≤ lim.word)
    (hp : P[p]? = some h2q3osx1Cmp) (out cur N Nk : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hsp : out+cur ≤ lim.space) (hsB : lim.space ≤ B) (hB1 : 1 ≤ B)
    (hv : ∀ i < cur, (μ (out+i)).toNat + 1 ≤ B) (hnn : ∀ i < cur, 0 ≤ μ (out+i))
    (hin : m3cells out cur ⊆ r0) (hn : (cur : ℤ) ≤ lim.word) :
    IMeets lim P p d [(out : ℤ),(cur : ℤ),(N : ℤ),(Nk : ℤ)] μ r0 (56*cur+10)
      fun ret μ' r' => ret = ((h2q3osx1CmpLs μ out cur N Nk).length : ℤ) ∧
        μ' = h2q3osx1CmpMem μ out (h2q3osx1CmpLs μ out cur N Nk) ∧ r0 ⊆ r' ∧
        m3cells out (h2q3osx1CmpLs μ out cur N Nk).length ⊆ r' := by
  have hit := h2q3osx1_cmp_iter E out cur N Nk μ r0 hnn
  refine (m3proc3_imeets (d := d) E hB h2q3osx1CmpPre h2q3osx1CmpPost h2q3osx1CmpBody 4 (v 1) cur
    [out, cur, N, Nk] μ r0 hp ?_ ?_ ?_ ?_ ?_ hn).mono (by rw [h2q3osx1_cmp_cost]) ?_
  · simp [h2q3osx1CmpPre, smOk, Sm.ok, slRok]; try exact hB1
  · simp [h2q3osx1CmpBody, Sm.dest]
  · intro j hj
    obtain ⟨h0, h1, h2, h3, h4, -⟩ := hit j hj _ rfl
    exact ⟨trivial, by simp only [slEv]; exact h1⟩
  · intro j hj
    obtain ⟨h0, h1, h2, h3, h4, h7, hm', hr, hc⟩ := hit j hj.le _ rfl
    exact h2q3osx1_cmp_ok E lim P d B out cur N Nk j μ r0 _ hj hsp hsB hB1 hv hnn hin h0 h1 h2 h3 h4
      h7 hm' hr
  · simp [h2q3osx1CmpPost, smOk, Sm.ok, slRok]
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨h0, -, -, -, -, h7, hm', hr, hc⟩ := hit cur le_rfl _ rfl
    simp only [m3fin, smRun, h2q3osx1CmpPost, Sm.step, slEv, Function.update_apply,
      ite_true] at h1 h2 h3
    rw [h7] at h1; rw [hm'] at h2
    exact ⟨h1, h2, hr.trans h3, hc.trans h3⟩

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX1Tab` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X1: the table by suffixes of the sites, and the final filter

`osxTb par t` is `osxTab` over the non-`par` sites `≥ t`; the machine holds `osxTb par (n-j)`
after `j` rounds.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

def osxSuf {n : ℕ} (par : Finset (Fin n)) (t : ℕ) : List (Fin n) :=
  ((List.finRange n).drop t).filter (· ∉ par)

def osxTb {n : ℕ} (par : Finset (Fin n)) (t : ℕ) : List ℕ := osxTab n (osxSuf par t)

theorem osxSuf_zero {n : ℕ} (par : Finset (Fin n)) : osxSuf par 0 = h2Q3OSRest par := by
  simp [osxSuf, h2Q3OSRest]

theorem osxSuf_n {n : ℕ} (par : Finset (Fin n)) : osxSuf par n = [] := by
  simp [osxSuf, List.drop_eq_nil_of_le]

theorem osxSuf_succ {n : ℕ} (par : Finset (Fin n)) (t : ℕ) (ht : t < n) :
    osxSuf par t = if (⟨t, ht⟩ : Fin n) ∈ par then osxSuf par (t+1) else ⟨t, ht⟩ :: osxSuf par (t+1) := by
  have h : (List.finRange n).drop t = ⟨t, ht⟩ :: (List.finRange n).drop (t+1) := by
    rw [List.drop_eq_getElem_cons (by simpa using ht)]
    simp
  unfold osxSuf
  rw [h]
  by_cases hp : (⟨t, ht⟩ : Fin n) ∈ par <;> simp [List.filter_cons, hp]

theorem osxTb_succ {n : ℕ} (par : Finset (Fin n)) (t : ℕ) (ht : t < n) :
    osxTb par t = if (⟨t, ht⟩ : Fin n) ∈ par then osxTb par (t+1) else
      osxTb par (t+1) ++ (osxTb par (t+1)).map (· + (2^t+2^n)) := by
  unfold osxTb
  rw [osxSuf_succ par t ht]
  by_cases hp : (⟨t, ht⟩ : Fin n) ∈ par <;> simp [hp, osxTab]

theorem osxTb_n {n : ℕ} (par : Finset (Fin n)) : osxTb par n = [0] := by
  simp [osxTb, osxSuf_n, osxTab]

theorem osxTab_len (n : ℕ) : ∀ l : List (Fin n), (osxTab n l).length = 2^l.length
  | [] => rfl
  | a :: l => by simp [osxTab, osxTab_len n l]; ring

theorem osxSuf_len {n : ℕ} (par : Finset (Fin n)) (t : ℕ) : (osxSuf par t).length ≤ n - t := by
  unfold osxSuf
  refine le_trans (List.length_filter_le _ _) ?_
  simp

theorem osxTb_len_le {n : ℕ} (par : Finset (Fin n)) (t : ℕ) : (osxTb par t).length ≤ 2^(n-t) := by
  unfold osxTb
  rw [osxTab_len]
  exact Nat.pow_le_pow_right (by norm_num) (osxSuf_len par t)

theorem osxSuf_nodup {n : ℕ} (par : Finset (Fin n)) (t : ℕ) : (osxSuf par t).Nodup :=
  (List.nodup_finRange n |>.sublist (List.drop_sublist _ _)).filter _

theorem osxAll_len {S : Type} : ∀ (l : List S) (e : List S), e ∈ osxAll l → e.length ≤ l.length
  | [], e, he => by simp [osxAll] at he; simp [he]
  | a :: l, e, he => by
      simp only [osxAll, List.mem_append, List.mem_map] at he
      rcases he with he | ⟨e', he', rfl⟩
      · have := osxAll_len l e he; simp; omega
      · have := osxAll_len l e' he'; simp; omega

theorem osxTab_lt (n : ℕ) (l : List (Fin n)) (hl : l.Nodup) :
    ∀ e ∈ osxTab n l, e < 2^n*(l.length+1) := by
  intro e he
  rw [osx_tab_eq n l hl, List.mem_map] at he
  obtain ⟨s, hs, rfl⟩ := he
  have h1 := osx_enc_lt n s
  have h2 := osxAll_len l s hs
  unfold osxEnc
  nlinarith

theorem osxTb_lt {n : ℕ} (par : Finset (Fin n)) (t : ℕ) : ∀ e ∈ osxTb par t, e < 2^n*(n+1) := by
  intro e he
  have := osxTab_lt n _ (osxSuf_nodup par t) e he
  have h2 : (osxSuf par t).length ≤ n := le_trans (osxSuf_len par t) (by omega)
  calc e < 2^n*((osxSuf par t).length+1) := this
    _ ≤ 2^n*(n+1) := Nat.mul_le_mul_left _ (by omega)

theorem osx_cands_empty {S : Type} [DecidableEq S] : ∀ (l : List S) (d : ℕ), l.length < d →
    maskCandidates l d = []
  | [], d+1, _ => rfl
  | [], 0, h => absurd h (by simp)
  | a :: l, 0, h => absurd h (by simp)
  | a :: l, d+1, h => by
      rw [osx_cands_cons, osx_cands_empty l (d+1) (by simp at h; omega),
        osx_cands_empty l d (by simp at h; omega)]
      rfl

/-- The `ssub` list with the clamped count `kc`. -/
theorem osx_final_clamp (n k : ℕ) (par : Finset (Fin n)) :
    (maskCandidates (h2Q3OSRest par) k).map (fun s => h2Q3Mask s) =
      (((osxTb par 0).filter (fun e => decide (2^n*(min k (n+1)) ≤ e ∧
        e < 2^n*(min k (n+1))+2^n))).map (· - 2^n*(min k (n+1)))) := by
  have hnd : (h2Q3OSRest par).Nodup := by
    rw [← osxSuf_zero]; exact osxSuf_nodup par 0
  have hlen : (h2Q3OSRest par).length ≤ n := by
    rw [← osxSuf_zero]; simpa using osxSuf_len par 0
  by_cases hk : k ≤ n+1
  · rw [min_eq_left hk, osxTb, osxSuf_zero, osx_final n _ k hnd]
  · have h1 : maskCandidates (h2Q3OSRest par) k = [] := osx_cands_empty _ _ (by omega)
    rw [h1, min_eq_right (by omega)]
    simp only [List.map_nil]
    symm
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro e he
    have := osxTb_lt par 0 e he
    simp only [osxTb_lt, decide_eq_true_eq, not_and, not_lt]
    intro h; omega

theorem osx_rem {n : ℕ} (par : Finset (Fin n)) (t : ℕ) (ht : t < n) :
    (2^t < h2Q3Mask par % 2^(t+1) + 1 ↔ (⟨t, ht⟩ : Fin n) ∈ par) ∧
      h2Q3Mask par % 2^(t+1) - (if (⟨t, ht⟩ : Fin n) ∈ par then 2^t else 0) =
        h2Q3Mask par % 2^t := by
  have hb := h2q3s2a_mask_bit par t ht
  have hs : h2Q3Mask par % 2^(t+1) = h2Q3Mask par % 2^t + 2^t * (h2Q3Mask par / 2^t % 2) :=
    Nat.mod_pow_succ
  have hlt : h2Q3Mask par % 2^t < 2^t := Nat.mod_lt _ (by positivity)
  by_cases hp : (⟨t, ht⟩ : Fin n) ∈ par
  · rw [if_pos hp] at hb ⊢
    rw [hb] at hs
    simp only [hp, iff_true, if_true]
    constructor <;> omega
  · rw [if_neg hp] at hb ⊢
    rw [hb] at hs
    simp only [hp, iff_false, if_false]
    constructor <;> omega

theorem h2q3osx1_copy_zero (μ : ℕ → ℤ) (a off qe : ℕ) : h2q3osx1CopyMem μ a off 0 qe = μ := by
  funext z; simp [h2q3osx1CopyMem]

theorem h2q3osx1_copy_cmpMem (μ : ℕ → ℤ) (out qe : ℕ) (L : List ℕ) :
    h2q3osx1CopyMem (h2q3osx1CmpMem μ out L) out L.length L.length qe =
      h2q3osx1CmpMem μ out (L ++ L.map (· + qe)) := by
  funext z
  simp only [h2q3osx1CopyMem, h2q3osx1CmpMem, List.length_append, List.length_map]
  by_cases h1 : out+L.length ≤ z ∧ z < out+L.length+L.length
  · rw [if_pos h1, if_pos ⟨by omega, by omega⟩, if_pos ⟨by omega, by omega⟩]
    have : z - L.length - out < L.length := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (show L.length ≤ z-out by omega),
      show z - L.length - out = z - out - L.length by omega, this,
      List.getElem?_eq_getElem (show z-out-L.length < L.length by omega)]
  · rw [if_neg h1]
    by_cases h2 : out ≤ z ∧ z < out+L.length
    · rw [if_pos h2, if_pos ⟨h2.1, by omega⟩]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (show z-out < L.length by omega)]
    · rw [if_neg h2, if_neg (by omega)]

theorem h2q3osx1_cmpLs_cmpMem (μ : ℕ → ℤ) (out N Nk : ℕ) (T : List ℕ) :
    h2q3osx1CmpLs (h2q3osx1CmpMem μ out T) out T.length N Nk =
      ((T.filter fun e => decide (Nk ≤ e ∧ e < Nk+N)).map (· - Nk)) := by
  unfold h2q3osx1CmpLs
  have : ((List.range T.length).map fun i => ((h2q3osx1CmpMem μ out T) (out+i)).toNat) = T := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [List.getElem_map, List.getElem_range] at h2 ⊢
    simp only [h2q3osx1CmpMem]
    rw [if_pos ⟨by omega, by simp at h1; omega⟩]
    simp [List.getD_eq_getElem?_getD, show out+i-out = i by omega, List.getElem?_eq_getElem h2]
  rw [this]

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX1Main` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X1: the library, the main procedure and the call adapters

Library at `b`: `b` main (`ssub`), `b+1` pow2, `b+2` half, `b+3` copy, `b+4` cmp. Main locals:
`0 n, 1 par mask, 2 k, 3 out, 4 N, 5 2·pw, 6 pw, 7 rem, 8 bit, 9 cur, 10 qe, 11 m, 12 kc,
13 N·kc, 14 i, 15 (call result)`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

def h2q3osx1MainPre (b : ℕ) : List Sm :=
  [.call (b+1) [v 0] 4, .set 5 (v 4), .set 7 (v 1), .set 9 (k 1), .st (v 3) (k 0),
   .set 12 (v 2), .cset (.lt (v 0 +' k 1) (v 2)) 12 (v 0 +' k 1), .set 13 (v 4 *' v 12)]

def h2q3osx1MainBody (b : ℕ) : List Sm :=
  [.call (b+2) [v 5] 6, .set 8 (k 0), .cset (.lt (v 6) (v 7 +' k 1)) 8 (k 1),
   .set 7 (v 7 -' (v 8 *' v 6)), .set 10 (v 6 +' v 4), .set 11 (v 9 *' (k 1 -' v 8)),
   .call (b+3) [v 3, v 9, v 11, v 10] 15, .set 9 (v 9 +' v 11), .set 5 (v 6)]

def h2q3osx1MainPost (b : ℕ) : List Sm := [.call (b+4) [v 3, v 9, v 4, v 13] 15, .set 0 (v 15)]

def h2q3osx1Main (b : ℕ) : Stmt :=
  smStmt (h2q3osx1MainPre b) ;; (Stmt.for 14 (v 0) (smStmt (h2q3osx1MainBody b)) ;;
    smStmt (h2q3osx1MainPost b))

def h2q3osx1Lib (b : ℕ) : Program :=
  [h2q3osx1Main b, h2q3osx1Pow, h2q3k1lHalf, h2q3osx1Copy, h2q3osx1Cmp]

def h2q3osx1E (b : ℕ) : SmEnv where
  O p vals μ := if p = b+1 then 2^(vals.getD 0 0) else if p = b+2 then vals.getD 0 0 / 2
    else if p = b+3 then vals.getD 0 0 else
      (h2q3osx1CmpLs μ (vals.getD 0 0) (vals.getD 1 0) (vals.getD 2 0) (vals.getD 3 0)).length
  Mf p vals μ := if p = b+1 ∨ p = b+2 then μ else if p = b+3 then
      h2q3osx1CopyMem μ (vals.getD 0 0) (vals.getD 1 0) (vals.getD 2 0) (vals.getD 3 0)
    else h2q3osx1CmpMem μ (vals.getD 0 0)
      (h2q3osx1CmpLs μ (vals.getD 0 0) (vals.getD 1 0) (vals.getD 2 0) (vals.getD 3 0))
  Rf p vals r := if p = b+3 then r ∪ m3cells (vals.getD 0 0 + vals.getD 1 0) (vals.getD 2 0) else r
  Tc p vals := if p = b+1 then 13*vals.getD 0 0+14 else if p = b+2 then 60*(vals.getD 0 0/2)+40
    else if p = b+3 then 22*vals.getD 2 0+6 else 56*vals.getD 1 0+10

section

variable {lim : Limits} {P : Program} {d : ℕ} {b B : ℕ}

theorem h2q3osx1_ad_pow (hB : (B : ℤ) ≤ lim.word) (hp : P[b+1]? = some h2q3osx1Pow) (n : ℕ)
    (hnB : 2^n ≤ B) (μ : ℕ → ℤ) (r r0 : Set ℤ) (hr : r ⊆ r0) (hn : (n : ℤ) ≤ lim.word) :
    IMeets lim P (b+1) d [(n : ℤ)] μ r0 ((h2q3osx1E b).Tc (b+1) [n])
      fun ret μ' r' => ret = (((h2q3osx1E b).O (b+1) [n] μ : ℕ) : ℤ) ∧
        μ' = (h2q3osx1E b).Mf (b+1) [n] μ ∧ (h2q3osx1E b).Rf (b+1) [n] r ⊆ r' := by
  refine (h2q3osx1_pow_imeets (h2q3osx1E b) hB hp n hnB μ r0 hn).mono (by simp [h2q3osx1E]) ?_
  rintro ret μ' r' ⟨h1, h2, h3⟩
  refine ⟨by simpa [h2q3osx1E] using h1, by simpa [h2q3osx1E] using h2, ?_⟩
  simp only [h2q3osx1E, List.getD_cons_zero]
  simpa using hr.trans h3

theorem h2q3osx1_ad_half (hB : (B : ℤ) ≤ lim.word) (hp : P[b+2]? = some h2q3k1lHalf) (L : ℕ)
    (hBL : 4*L+4 ≤ B) (μ : ℕ → ℤ) (r r0 : Set ℤ) (hr : r ⊆ r0) (hn : ((2*L : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P (b+2) d [((2*L : ℕ) : ℤ)] μ r0 ((h2q3osx1E b).Tc (b+2) [2*L])
      fun ret μ' r' => ret = (((h2q3osx1E b).O (b+2) [2*L] μ : ℕ) : ℤ) ∧
        μ' = (h2q3osx1E b).Mf (b+2) [2*L] μ ∧ (h2q3osx1E b).Rf (b+2) [2*L] r ⊆ r' := by
  refine (h2q3k1l_half_imeets (h2q3osx1E b) hB hp L hBL μ r0 hn).mono
    (by simp [h2q3osx1E, Nat.mul_div_cancel_left]) ?_
  rintro ret μ' r' ⟨h1, h2, h3⟩
  refine ⟨by simpa [h2q3osx1E] using h1, by simpa [h2q3osx1E] using h2, ?_⟩
  simpa [h2q3osx1E] using hr.trans h3

theorem h2q3osx1_ad_copy (hB : (B : ℤ) ≤ lim.word) (hp : P[b+3]? = some h2q3osx1Copy)
    (a off m qe : ℕ) (hm : m ≤ off) (μ : ℕ → ℤ) (r r0 : Set ℤ) (hr : r ⊆ r0)
    (hsp : a+off+m ≤ lim.space) (hsB : lim.space ≤ B) (hnn : ∀ i < m, 0 ≤ μ (a+i))
    (hv : ∀ i < m, (μ (a+i)).toNat + qe ≤ B) (hin : m3cells a m ⊆ r) (hn : (m : ℤ) ≤ lim.word) :
    IMeets lim P (b+3) d [(a : ℤ),(off : ℤ),(m : ℤ),(qe : ℤ)] μ r0
      ((h2q3osx1E b).Tc (b+3) [a, off, m, qe])
      fun ret μ' r' => ret = (((h2q3osx1E b).O (b+3) [a, off, m, qe] μ : ℕ) : ℤ) ∧
        μ' = (h2q3osx1E b).Mf (b+3) [a, off, m, qe] μ ∧
        (h2q3osx1E b).Rf (b+3) [a, off, m, qe] r ⊆ r' := by
  refine (h2q3osx1_copy_imeets (h2q3osx1E b) hB hp a off m qe hm μ r0 hsp hsB hnn hv
    (hin.trans hr) hn).mono (by simp [h2q3osx1E]) ?_
  rintro ret μ' r' ⟨h1, h2, h3, h4⟩
  refine ⟨by simpa [h2q3osx1E] using h1, by simpa [h2q3osx1E] using h2, ?_⟩
  simp only [h2q3osx1E, List.getD_cons_zero, List.getD_cons_succ, if_true]
  exact Set.union_subset (hr.trans h3) h4

theorem h2q3osx1_ad_cmp (hB : (B : ℤ) ≤ lim.word) (hp : P[b+4]? = some h2q3osx1Cmp)
    (out cur N Nk : ℕ) (μ : ℕ → ℤ) (r r0 : Set ℤ) (hr : r ⊆ r0)
    (hsp : out+cur ≤ lim.space) (hsB : lim.space ≤ B) (hB1 : 1 ≤ B)
    (hv : ∀ i < cur, (μ (out+i)).toNat + 1 ≤ B) (hnn : ∀ i < cur, 0 ≤ μ (out+i))
    (hin : m3cells out cur ⊆ r) (hn : (cur : ℤ) ≤ lim.word) :
    IMeets lim P (b+4) d [(out : ℤ),(cur : ℤ),(N : ℤ),(Nk : ℤ)] μ r0
      ((h2q3osx1E b).Tc (b+4) [out, cur, N, Nk])
      fun ret μ' r' => ret = (((h2q3osx1E b).O (b+4) [out, cur, N, Nk] μ : ℕ) : ℤ) ∧
        μ' = (h2q3osx1E b).Mf (b+4) [out, cur, N, Nk] μ ∧
        (h2q3osx1E b).Rf (b+4) [out, cur, N, Nk] r ⊆ r' := by
  refine (h2q3osx1_cmp_imeets (h2q3osx1E b) hB hp out cur N Nk μ r0 hsp hsB hB1 hv hnn
    (hin.trans hr) hn).mono (by simp [h2q3osx1E]) ?_
  rintro ret μ' r' ⟨h1, h2, h3, h4⟩
  refine ⟨by simpa [h2q3osx1E] using h1, by simpa [h2q3osx1E] using h2, ?_⟩
  simpa [h2q3osx1E] using hr.trans h3

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX1Step` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X1: the call steps (`Sm.step`, `Sm.ok`) of the main procedure
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ} {b B : ℕ}

theorem h2q3osx1_step_pow (s : SlSt) :
    Sm.step (h2q3osx1E b) (.call (b+1) [v 0] 4) s =
      ⟨Function.update s.ρ 4 (2^(s.ρ 0)), s.μ, s.r⟩ := by
  simp [Sm.step, slEv, h2q3osx1E]

theorem h2q3osx1_step_half (s : SlSt) :
    Sm.step (h2q3osx1E b) (.call (b+2) [v 5] 6) s =
      ⟨Function.update s.ρ 6 (s.ρ 5 / 2), s.μ, s.r⟩ := by
  simp [Sm.step, slEv, h2q3osx1E]

theorem h2q3osx1_step_copy (s : SlSt) :
    Sm.step (h2q3osx1E b) (.call (b+3) [v 3, v 9, v 11, v 10] 15) s =
      ⟨Function.update s.ρ 15 (s.ρ 3), h2q3osx1CopyMem s.μ (s.ρ 3) (s.ρ 9) (s.ρ 11) (s.ρ 10),
        s.r ∪ m3cells (s.ρ 3 + s.ρ 9) (s.ρ 11)⟩ := by
  simp [Sm.step, slEv, h2q3osx1E]

theorem h2q3osx1_step_cmp (s : SlSt) :
    Sm.step (h2q3osx1E b) (.call (b+4) [v 3, v 9, v 4, v 13] 15) s =
      ⟨Function.update s.ρ 15 (h2q3osx1CmpLs s.μ (s.ρ 3) (s.ρ 9) (s.ρ 4) (s.ρ 13)).length,
        h2q3osx1CmpMem s.μ (s.ρ 3) (h2q3osx1CmpLs s.μ (s.ρ 3) (s.ρ 9) (s.ρ 4) (s.ρ 13)), s.r⟩ := by
  simp [Sm.step, slEv, h2q3osx1E]

theorem h2q3osx1_ok_pow (s : SlSt) (hB : (B : ℤ) ≤ lim.word) (hdep : d < lim.depth)
    (hp : P[b+1]? = some h2q3osx1Pow) (hnB : 2^(s.ρ 0) ≤ B) (hn : ((s.ρ 0 : ℕ) : ℤ) ≤ lim.word) :
    Sm.ok (h2q3osx1E b) lim P d B (.call (b+1) [v 0] 4) s := by
  refine ⟨by simp [slRok], hdep, by simp [h2q3osx1E], fun r0 hr0 => ?_⟩
  have := h2q3osx1_ad_pow (d := d+1) hB hp (s.ρ 0) hnB s.μ s.r r0 hr0 hn
  simpa only [List.map_cons, List.map_nil, slEv] using this

theorem h2q3osx1_ok_half (s : SlSt) (L : ℕ) (hB : (B : ℤ) ≤ lim.word) (hdep : d < lim.depth)
    (hp : P[b+2]? = some h2q3k1lHalf) (h5 : s.ρ 5 = 2*L) (hBL : 4*L+4 ≤ B)
    (hn : ((2*L : ℕ) : ℤ) ≤ lim.word) :
    Sm.ok (h2q3osx1E b) lim P d B (.call (b+2) [v 5] 6) s := by
  refine ⟨by simp [slRok], hdep, by simp [h2q3osx1E], fun r0 hr0 => ?_⟩
  have := h2q3osx1_ad_half (d := d+1) hB hp L hBL s.μ s.r r0 hr0 hn
  simpa only [List.map_cons, List.map_nil, slEv, h5] using this

theorem h2q3osx1_ok_copy (s : SlSt) (hB : (B : ℤ) ≤ lim.word) (hdep : d < lim.depth)
    (hp : P[b+3]? = some h2q3osx1Copy) (hm : s.ρ 11 ≤ s.ρ 9)
    (hsp : s.ρ 3 + s.ρ 9 + s.ρ 11 ≤ lim.space) (hsB : lim.space ≤ B)
    (hnn : ∀ i < s.ρ 11, 0 ≤ s.μ (s.ρ 3 + i))
    (hv : ∀ i < s.ρ 11, (s.μ (s.ρ 3 + i)).toNat + s.ρ 10 ≤ B) (hin : m3cells (s.ρ 3) (s.ρ 11) ⊆ s.r)
    (hn : ((s.ρ 11 : ℕ) : ℤ) ≤ lim.word) (hr3 : s.ρ 3 ≤ B) (hr9 : s.ρ 9 ≤ B) (hr11 : s.ρ 11 ≤ B)
    (hr10 : s.ρ 10 ≤ B) :
    Sm.ok (h2q3osx1E b) lim P d B (.call (b+3) [v 3, v 9, v 11, v 10] 15) s := by
  refine ⟨by simp [slRok], hdep, by simp [h2q3osx1E], fun r0 hr0 => ?_⟩
  have := h2q3osx1_ad_copy (d := d+1) hB hp (s.ρ 3) (s.ρ 9) (s.ρ 11) (s.ρ 10) hm s.μ s.r r0 hr0
    hsp hsB hnn hv hin hn
  simpa only [List.map_cons, List.map_nil, slEv] using this

theorem h2q3osx1_ok_cmp (s : SlSt) (hB : (B : ℤ) ≤ lim.word) (hdep : d < lim.depth)
    (hp : P[b+4]? = some h2q3osx1Cmp)
    (hsp : s.ρ 3 + s.ρ 9 ≤ lim.space) (hsB : lim.space ≤ B) (hB1 : 1 ≤ B)
    (hv : ∀ i < s.ρ 9, (s.μ (s.ρ 3 + i)).toNat + 1 ≤ B) (hnn : ∀ i < s.ρ 9, 0 ≤ s.μ (s.ρ 3 + i))
    (hin : m3cells (s.ρ 3) (s.ρ 9) ⊆ s.r) (hn : ((s.ρ 9 : ℕ) : ℤ) ≤ lim.word)
    (hr3 : s.ρ 3 ≤ B) (hr9 : s.ρ 9 ≤ B) (hr4 : s.ρ 4 ≤ B) (hr13 : s.ρ 13 ≤ B) :
    Sm.ok (h2q3osx1E b) lim P d B (.call (b+4) [v 3, v 9, v 4, v 13] 15) s := by
  refine ⟨by simp [slRok], hdep, by simp [h2q3osx1E], fun r0 hr0 => ?_⟩
  have := h2q3osx1_ad_cmp (d := d+1) hB hp (s.ρ 3) (s.ρ 9) (s.ρ 4) (s.ρ 13) s.μ s.r r0 hr0
    hsp hsB hB1 hv hnn hin hn
  simpa only [List.map_cons, List.map_nil, slEv] using this

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX1Iter` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X1: the invariant and one round of the main loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The state with the table of the sites `≥ t` built. -/
def h2q3osx1Inv (n k out : ℕ) (par : Finset (Fin n)) (μ : ℕ → ℤ) (r0 : Set ℤ) (t : ℕ)
    (s : SlSt) : Prop :=
  s.ρ 0 = n ∧ s.ρ 1 = h2Q3Mask par ∧ s.ρ 2 = k ∧ s.ρ 3 = out ∧ s.ρ 4 = 2^n ∧ s.ρ 5 = 2^t ∧
  s.ρ 7 = h2Q3Mask par % 2^t ∧ s.ρ 9 = (osxTb par t).length ∧ s.ρ 12 = min k (n+1) ∧
  s.ρ 13 = 2^n * min k (n+1) ∧ s.μ = h2q3osx1CmpMem μ out (osxTb par t) ∧ r0 ⊆ s.r ∧
  m3cells out (osxTb par t).length ⊆ s.r

theorem m3cells_double (out L : ℕ) (r : Set ℤ) (h : m3cells out L ⊆ r) :
    m3cells out (L+L) ⊆ r ∪ m3cells (out+L) L := by
  intro z hz
  simp only [m3cells, Set.mem_ofPred_eq, Set.mem_union] at hz ⊢
  by_cases h' : z < out + L
  · left; exact h (by simp only [m3cells, Set.mem_ofPred_eq]; exact ⟨hz.1, by omega⟩)
  · right; push_cast; constructor <;> omega

theorem m3cells_zero_sub (x : ℕ) (r : Set ℤ) : m3cells x 0 ⊆ r := by
  intro z hz
  simp only [m3cells, Set.mem_ofPred_eq] at hz
  omega

section

variable {lim : Limits} {P : Program} {d : ℕ} {b B : ℕ}

theorem h2q3osx1_tab_val (μ : ℕ → ℤ) (out : ℕ) (T : List ℕ) (i : ℕ) (hi : i < T.length) :
    h2q3osx1CmpMem μ out T (out+i) = ((T.getD i 0 : ℕ) : ℤ) := by
  simp [h2q3osx1CmpMem, hi]

theorem h2q3osx1_step_bit0 (n k out : ℕ) (par : Finset (Fin n)) (μ : ℕ → ℤ) (r0 : Set ℤ) (t : ℕ)
    (ht : t < n) (s : SlSt) (hI : h2q3osx1Inv n k out par μ r0 (t+1) s)
    (hB : (B : ℤ) ≤ lim.word) (hdep : d < lim.depth)
    (hp2 : P[b+2]? = some h2q3k1lHalf) (hp3 : P[b+3]? = some h2q3osx1Copy)
    (hsp : out+2^n ≤ lim.space) (hsB : lim.space ≤ B) (hBig : 2^n*(n+1)+5*2^n+4 ≤ B)
    (hp : (⟨t, ht⟩ : Fin n) ∉ par) :
    smOk (h2q3osx1E b) lim P d B (h2q3osx1MainBody b) s ∧
      h2q3osx1Inv n k out par μ r0 t (smRun (h2q3osx1E b) (h2q3osx1MainBody b) s) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h7, h9, h12, h13, hm, hr, hc⟩ := hI
  have hdiv : 2^(t+1)/2 = 2^t := by rw [pow_succ]; omega
  obtain ⟨hb1, hb2⟩ := osx_rem par t ht
  have hlen := osxTb_len_le par (t+1)
  have h2n : 2^t * 2 ≤ 2^n := by
    rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hL2 : 2 * (osxTb par (t+1)).length ≤ 2^n := by
    have : 2^(n-(t+1)) * 2 ≤ 2^n := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hremlt : h2Q3Mask par % 2^(t+1) < 2^(t+1) := Nat.mod_lt _ (by positivity)
  have hpt : 2^(t+1) = 2^t * 2 := pow_succ _ _
  have hval : ∀ i < (osxTb par (t+1)).length, s.μ (out+i) = (((osxTb par (t+1)).getD i 0 : ℕ) : ℤ) := by
    intro i hi; rw [hm]; exact h2q3osx1_tab_val μ out _ i hi
  have hlt : ∀ i < (osxTb par (t+1)).length, (osxTb par (t+1)).getD i 0 < 2^n*(n+1) := by
    intro i hi
    rw [List.getD_eq_getElem _ _ hi]
    exact osxTb_lt par (t+1) _ (List.getElem_mem hi)
  simp only [hp, iff_false] at hb1
  have hT := osxTb_succ par t ht
  rw [if_neg hp] at hT hb2
  refine ⟨?_, ?_⟩
  swap
  · rw [h2q3osx1Inv, hT]
    simp [smRun, h2q3osx1MainBody, h2q3osx1_step_half, h2q3osx1_step_copy, Sm.step.eq_1, Sm.step.eq_5,
      slEv, Cn.b, Function.update_apply, h5, h7, h4, h9, h3, hdiv, hb1, h0, h1, h2, h12, h13]
    exact ⟨by simpa using hb2, by rw [hm]; exact h2q3osx1_copy_cmpMem μ out _ _,
      fun z hz => Set.mem_union_left _ (hr hz), m3cells_double out _ _ hc⟩
  simp [smOk, h2q3osx1MainBody, h2q3osx1_step_half, h2q3osx1_step_copy, Sm.step.eq_1, Sm.step.eq_5,
    slEv, Cn.b, Function.update_apply, h5, h7, h4, h9, h3, hdiv, hb1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine h2q3osx1_ok_half s (2^t) hB hdep hp2 (by rw [h5, hpt]; ring) ?_ ?_
    · omega
    · omega
  · simp [Sm.ok, slRok]
  · simp [Sm.ok, slRok, slEv, Cn.ok, Cn.b, Function.update_apply, hb1]
    omega
  · simp [Sm.ok, slRok, slEv, Function.update_apply]
    omega
  · simp [Sm.ok, slRok, slEv, Function.update_apply, h4]
    omega
  · simp [Sm.ok, slRok, slEv, Function.update_apply, h9]
    omega
  · refine h2q3osx1_ok_copy _ hB hdep hp3 ?_ ?_ hsB ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp [slEv, Function.update_apply, h9, h3, h4]
    · omega
    · intro i hi; rw [hval i hi]; positivity
    · intro i hi; rw [hval i hi, Int.toNat_natCast]; have := hlt i hi; omega
    · exact hc
    · have : (osxTb par (t+1)).length ≤ B := by omega
      omega
    · omega
    · omega
    · omega
    · omega
  · simp [Sm.ok, slRok, slEv, Function.update_apply, h9]
    omega
  · simp [Sm.ok, slRok]


theorem h2q3osx1_step_bit1 (n k out : ℕ) (par : Finset (Fin n)) (μ : ℕ → ℤ) (r0 : Set ℤ) (t : ℕ)
    (ht : t < n) (s : SlSt) (hI : h2q3osx1Inv n k out par μ r0 (t+1) s)
    (hB : (B : ℤ) ≤ lim.word) (hdep : d < lim.depth)
    (hp2 : P[b+2]? = some h2q3k1lHalf) (hp3 : P[b+3]? = some h2q3osx1Copy)
    (hsp : out+2^n ≤ lim.space) (hsB : lim.space ≤ B) (hBig : 2^n*(n+1)+5*2^n+4 ≤ B)
    (hp : (⟨t, ht⟩ : Fin n) ∈ par) :
    smOk (h2q3osx1E b) lim P d B (h2q3osx1MainBody b) s ∧
      h2q3osx1Inv n k out par μ r0 t (smRun (h2q3osx1E b) (h2q3osx1MainBody b) s) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h7, h9, h12, h13, hm, hr, hc⟩ := hI
  have hdiv : 2^(t+1)/2 = 2^t := by rw [pow_succ]; omega
  obtain ⟨hb1, hb2⟩ := osx_rem par t ht
  have hlen := osxTb_len_le par (t+1)
  have h2n : 2^t * 2 ≤ 2^n := by
    rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hL2 : 2 * (osxTb par (t+1)).length ≤ 2^n := by
    have : 2^(n-(t+1)) * 2 ≤ 2^n := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hremlt : h2Q3Mask par % 2^(t+1) < 2^(t+1) := Nat.mod_lt _ (by positivity)
  have hpt : 2^(t+1) = 2^t * 2 := pow_succ _ _
  have hval : ∀ i < (osxTb par (t+1)).length, s.μ (out+i) = (((osxTb par (t+1)).getD i 0 : ℕ) : ℤ) := by
    intro i hi; rw [hm]; exact h2q3osx1_tab_val μ out _ i hi
  have hlt : ∀ i < (osxTb par (t+1)).length, (osxTb par (t+1)).getD i 0 < 2^n*(n+1) := by
    intro i hi
    rw [List.getD_eq_getElem _ _ hi]
    exact osxTb_lt par (t+1) _ (List.getElem_mem hi)
  simp only [hp, iff_true] at hb1
  have hT := osxTb_succ par t ht
  rw [if_pos hp] at hT hb2
  refine ⟨?_, ?_⟩
  swap
  · rw [h2q3osx1Inv, hT]
    simp [smRun, h2q3osx1MainBody, h2q3osx1_step_half, h2q3osx1_step_copy, Sm.step.eq_1, Sm.step.eq_5,
      slEv, Cn.b, Function.update_apply, h5, h7, h4, h9, h3, hdiv, hb1, h0, h1, h2, h12, h13,
      h2q3osx1_copy_zero]
    exact ⟨hb2, hm, fun z hz => Set.mem_union_left _ (hr hz),
      fun z hz => Set.mem_union_left _ (hc hz)⟩
  simp [smOk, h2q3osx1MainBody, h2q3osx1_step_half, h2q3osx1_step_copy, Sm.step.eq_1, Sm.step.eq_5,
    slEv, Cn.b, Function.update_apply, h5, h7, h4, h9, h3, hdiv, hb1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine h2q3osx1_ok_half s (2^t) hB hdep hp2 (by rw [h5, hpt]; ring) ?_ ?_
    · omega
    · omega
  · simp [Sm.ok, slRok]
  · simp [Sm.ok, slRok, slEv, Cn.ok, Cn.b, Function.update_apply, hb1]
    omega
  · simp [Sm.ok, slRok, slEv, Function.update_apply]
    omega
  · simp [Sm.ok, slRok, slEv, Function.update_apply, h4]
    omega
  · simp [Sm.ok, slRok, slEv, Function.update_apply, h9]
    omega
  · refine h2q3osx1_ok_copy _ hB hdep hp3 ?_ ?_ hsB ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp [slEv, Function.update_apply, h9, h3, h4]
    · omega
    · exact m3cells_zero_sub _ _
    · exact le_trans (Int.natCast_nonneg B) hB
    · omega
    · omega
    · omega
  · simp [Sm.ok, slRok, slEv, Function.update_apply, h9]
    omega
  · simp [Sm.ok, slRok]

theorem h2q3osx1_Tc_half (b : ℕ) (vals : List ℕ) :
    (h2q3osx1E b).Tc (b+2) vals = 60*(vals.getD 0 0/2)+40 := by simp [h2q3osx1E]

theorem h2q3osx1_Tc_copy (b : ℕ) (vals : List ℕ) :
    (h2q3osx1E b).Tc (b+3) vals = 22*vals.getD 2 0+6 := by simp [h2q3osx1E]

theorem h2q3osx1_step_cost (n k out : ℕ) (par : Finset (Fin n)) (μ : ℕ → ℤ) (r0 : Set ℤ) (t : ℕ)
    (ht : t < n) (s : SlSt) (hI : h2q3osx1Inv n k out par μ r0 (t+1) s) :
    smCost (h2q3osx1E b) (h2q3osx1MainBody b) s ≤
      200 + 60*2^t + 22*(osxTb par (t+1)).length := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h7, h9, h12, h13, hm, hr, hc⟩ := hI
  have hdiv : 2^(t+1)/2 = 2^t := by rw [pow_succ]; omega
  obtain ⟨hb1, hb2⟩ := osx_rem par t ht
  by_cases hp : (⟨t, ht⟩ : Fin n) ∈ par
  · simp only [hp, iff_true] at hb1
    simp [smCost, h2q3osx1MainBody, h2q3osx1_step_half, h2q3osx1_step_copy, Sm.step.eq_1, Sm.step.eq_5,
      Sm.cost, Expr.cost, Cn.cost, slEv, Cn.b, Function.update_apply, h5, h7, h4, h9, h3, hdiv, hb1,
      h2q3osx1_Tc_half, h2q3osx1_Tc_copy]
    omega
  · simp only [hp, iff_false] at hb1
    simp [smCost, h2q3osx1MainBody, h2q3osx1_step_half, h2q3osx1_step_copy, Sm.step.eq_1, Sm.step.eq_5,
      Sm.cost, Expr.cost, Cn.cost, slEv, Cn.b, Function.update_apply, h5, h7, h4, h9, h3, hdiv, hb1,
      h2q3osx1_Tc_half, h2q3osx1_Tc_copy]
    omega

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX1Pre` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X1: the prefix of the main procedure (power, registers, first cell)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ} {b B : ℕ}

theorem h2q3osx1_pre (n k out : ℕ) (par : Finset (Fin n)) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hB : (B : ℤ) ≤ lim.word) (hdep : d < lim.depth) (hp1 : P[b+1]? = some h2q3osx1Pow)
    (hsp : out+2^n ≤ lim.space) (hsB : lim.space ≤ B) (hBig : 2^n*(n+1)+5*2^n+4 ≤ B) :
    smOk (h2q3osx1E b) lim P d B (h2q3osx1MainPre b)
        (m3init [n, h2Q3Mask par, k, out] μ r0) ∧
      h2q3osx1Inv n k out par μ r0 n
        (smRun (h2q3osx1E b) (h2q3osx1MainPre b) (m3init [n, h2Q3Mask par, k, out] μ r0)) := by
  have hpm := h2q3s2a_mask_lt par
  have h2n : n < 2^n := Nat.lt_two_pow_self
  have hN1 : 1 ≤ 2^n := Nat.one_le_two_pow
  have hmk : min k (n+1) ≤ n+1 := min_le_right _ _
  have hNk : 2^n * min k (n+1) ≤ 2^n*(n+1) := Nat.mul_le_mul_left _ hmk
  have hwB : (2^n : ℕ) ≤ B := by omega
  have hnB : ((n : ℕ) : ℤ) ≤ lim.word := by
    have : n ≤ B := by omega
    exact le_trans (by exact_mod_cast this) hB
  have hcase : (n+1 < k ∧ min k (n+1) = n+1) ∨ (¬ n+1 < k ∧ min k (n+1) = k) := by omega
  rcases hcase with ⟨hk, hmin⟩ | ⟨hk, hmin⟩ <;> rw [hmin] at hNk <;> constructor
  all_goals first
    | (simp only [smOk, h2q3osx1MainPre]
       refine ⟨?_, ?_⟩
       · refine h2q3osx1_ok_pow _ hB hdep hp1 ?_ ?_ <;> simp [m3init]
         · omega
         · exact hnB
       · simp [h2q3osx1_step_pow, Sm.step.eq_1, Sm.step.eq_3, Sm.step.eq_5, Sm.ok, slRok, slEv, Cn.ok,
           Cn.b, m3init, Function.update_apply, hk, hmin]
         omega)
    | (simp [h2q3osx1Inv, smRun, h2q3osx1MainPre, h2q3osx1_step_pow, Sm.step.eq_1, Sm.step.eq_3,
        Sm.step.eq_5, slEv, Cn.b, m3init, Function.update_apply, hk, hmin]
       rw [osxTb_n]
       refine ⟨(Nat.mod_eq_of_lt hpm).symm, rfl, ?_, ?_⟩
       · funext z
         by_cases hz : z = out
         · subst hz; simp [h2q3osx1CmpMem]
         · simp [h2q3osx1CmpMem, Function.update_apply, hz]
           intro h1 h2; omega
       · intro z hz
         simp only [m3cells, Set.mem_ofPred_eq, List.length_singleton] at hz
         have : z = (out : ℤ) := by omega
         rw [this]; exact Set.mem_insert _ _)

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX1Run` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X1: the main loop and the final call
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ} {b B : ℕ}

theorem h2q3osx1_stepAll (n k out : ℕ) (par : Finset (Fin n)) (μ : ℕ → ℤ) (r0 : Set ℤ) (t : ℕ)
    (ht : t < n) (s : SlSt) (hI : h2q3osx1Inv n k out par μ r0 (t+1) s)
    (hB : (B : ℤ) ≤ lim.word) (hdep : d < lim.depth)
    (hp2 : P[b+2]? = some h2q3k1lHalf) (hp3 : P[b+3]? = some h2q3osx1Copy)
    (hsp : out+2^n ≤ lim.space) (hsB : lim.space ≤ B) (hBig : 2^n*(n+1)+5*2^n+4 ≤ B) :
    smOk (h2q3osx1E b) lim P d B (h2q3osx1MainBody b) s ∧
      h2q3osx1Inv n k out par μ r0 t (smRun (h2q3osx1E b) (h2q3osx1MainBody b) s) ∧
      smCost (h2q3osx1E b) (h2q3osx1MainBody b) s ≤ 200 + 60*2^t + 22*(osxTb par (t+1)).length := by
  refine ⟨?_, ?_, h2q3osx1_step_cost n k out par μ r0 t ht s hI⟩
  · by_cases hp : (⟨t, ht⟩ : Fin n) ∈ par
    · exact (h2q3osx1_step_bit1 n k out par μ r0 t ht s hI hB hdep hp2 hp3 hsp hsB hBig hp).1
    · exact (h2q3osx1_step_bit0 n k out par μ r0 t ht s hI hB hdep hp2 hp3 hsp hsB hBig hp).1
  · by_cases hp : (⟨t, ht⟩ : Fin n) ∈ par
    · exact (h2q3osx1_step_bit1 n k out par μ r0 t ht s hI hB hdep hp2 hp3 hsp hsB hBig hp).2
    · exact (h2q3osx1_step_bit0 n k out par μ r0 t ht s hI hB hdep hp2 hp3 hsp hsB hBig hp).2

theorem h2q3osx1_inv_upd (n k out : ℕ) (par : Finset (Fin n)) (μ : ℕ → ℤ) (r0 : Set ℤ) (t : ℕ)
    (s : SlSt) (x v : ℕ) (hx : x = 14) (hI : h2q3osx1Inv n k out par μ r0 t s) :
    h2q3osx1Inv n k out par μ r0 t { s with ρ := Function.update s.ρ x v } := by
  subst hx
  obtain ⟨h0, h1, h2, h3, h4, h5, h7, h9, h12, h13, hm, hr, hc⟩ := hI
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hm, hr, hc⟩ <;>
    simpa [Function.update_apply]

theorem h2q3osx1_loop (n k out : ℕ) (par : Finset (Fin n)) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hB : (B : ℤ) ≤ lim.word) (hdep : d < lim.depth) (hp1 : P[b+1]? = some h2q3osx1Pow)
    (hp2 : P[b+2]? = some h2q3k1lHalf) (hp3 : P[b+3]? = some h2q3osx1Copy)
    (hsp : out+2^n ≤ lim.space) (hsB : lim.space ≤ B) (hBig : 2^n*(n+1)+5*2^n+4 ≤ B) :
    ∀ j ≤ n, h2q3osx1Inv n k out par μ r0 (n-j)
      (smIter (h2q3osx1E b) (h2q3osx1MainBody b) 14
        (smRun (h2q3osx1E b) (h2q3osx1MainPre b) (m3init [n, h2Q3Mask par, k, out] μ r0)) j) := by
  have hpre := (h2q3osx1_pre (b := b) (B := B) (lim := lim) (P := P) (d := d) n k out par μ r0
    hB hdep hp1 hsp hsB hBig).2
  intro j
  induction j with
  | zero =>
    intro _
    simp only [smIter, Nat.sub_zero]
    exact h2q3osx1_inv_upd n k out par μ r0 n _ 14 0 rfl hpre
  | succ j ih =>
    intro hj
    have hI := ih (by omega)
    have hn : n - j = (n-(j+1)) + 1 := by omega
    rw [hn] at hI
    have := (h2q3osx1_stepAll (b := b) (B := B) (lim := lim) (P := P) (d := d) n k out par μ r0
      (n-(j+1)) (by omega) _ hI hB hdep hp2 hp3 hsp hsB hBig).2.1
    simp only [smIter]
    exact h2q3osx1_inv_upd n k out par μ r0 _ _ 14 (j+1) rfl this

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX1Arith` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X1: word bounds and the geometric sums of the clock
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

noncomputable section

theorem h2q3osx1_big (n W : ℕ) (h16 : 16^n ≤ W) (h100 : 100 ≤ W) :
    2^n*(n+1)+5*2^n+4 ≤ W := by
  by_cases hn : n ≤ 3
  · interval_cases n <;> omega
  · have h1' : n-1 < 8^(n-1) := Nat.lt_pow_self (show 1 < 8 by norm_num)
    have h1 : n ≤ 8^(n-1) := by omega
    have h8 : 8*8^(n-1) = 8^n := by
      rw [← pow_succ']; congr 1; omega
    have h2 : n+7 ≤ 8^n := by omega
    have h3 : 16^n = 2^n*8^n := by
      rw [← mul_pow]; norm_num
    have h4 : 4 ≤ 2^n := by
      calc 4 = 2^2 := by norm_num
        _ ≤ 2^n := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 2^n*(n+1)+5*2^n+4 ≤ 2^n*(n+7) := by nlinarith
      _ ≤ 2^n*8^n := Nat.mul_le_mul_left _ (by omega)
      _ = 16^n := h3.symm
      _ ≤ W := h16

theorem h2q3osx1_geo (n : ℕ) : (∑ j ∈ Finset.range n, 2^j) + 1 = 2^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega

theorem h2q3osx1_geo' (n : ℕ) : (∑ j ∈ Finset.range n, 2^(n-1-j)) + 1 = 2^n := by
  have := h2q3osx1_geo n
  rw [← this]
  congr 1
  exact (Finset.sum_range_reflect (fun j => 2^j) n)

/-- The clock of the loop. -/
theorem h2q3osx1_sum (n C : ℕ) (f : ℕ → ℕ) (hf : ∀ j < n, f j ≤ C + 60*2^(n-1-j) + 22*2^j) :
    (∑ j ∈ Finset.range n, f j) ≤ C*n + 82*2^n := by
  calc (∑ j ∈ Finset.range n, f j) ≤ ∑ j ∈ Finset.range n, (C + 60*2^(n-1-j) + 22*2^j) :=
        Finset.sum_le_sum fun j hj => hf j (Finset.mem_range.mp hj)
    _ = C*n + 60*(∑ j ∈ Finset.range n, 2^(n-1-j)) + 22*(∑ j ∈ Finset.range n, 2^j) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        simp [mul_comm]
    _ ≤ C*n + 82*2^n := by
        have h1 := h2q3osx1_geo n
        have h2 := h2q3osx1_geo' n
        omega

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX1Post` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X1: the final `cmp` call
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The kept list at the end. -/
def h2q3osx1Fin {n : ℕ} (par : Finset (Fin n)) (k : ℕ) : List ℕ :=
  (((osxTb par 0).filter fun e => decide (2^n*(min k (n+1)) ≤ e ∧
    e < 2^n*(min k (n+1))+2^n)).map (· - 2^n*(min k (n+1))))

section

variable {lim : Limits} {P : Program} {d : ℕ} {b B : ℕ}

theorem h2q3osx1_post (n k out : ℕ) (par : Finset (Fin n)) (μ : ℕ → ℤ) (r0 : Set ℤ) (s : SlSt)
    (hI : h2q3osx1Inv n k out par μ r0 0 s)
    (hB : (B : ℤ) ≤ lim.word) (hdep : d < lim.depth) (hp4 : P[b+4]? = some h2q3osx1Cmp)
    (hsp : out+2^n ≤ lim.space) (hsB : lim.space ≤ B) (hBig : 2^n*(n+1)+5*2^n+4 ≤ B) :
    smOk (h2q3osx1E b) lim P d B (h2q3osx1MainPost b) s ∧
      (smRun (h2q3osx1E b) (h2q3osx1MainPost b) s).ρ 0 = (h2q3osx1Fin par k).length ∧
      (smRun (h2q3osx1E b) (h2q3osx1MainPost b) s).μ =
        h2q3osx1CmpMem (h2q3osx1CmpMem μ out (osxTb par 0)) out (h2q3osx1Fin par k) ∧
      (smRun (h2q3osx1E b) (h2q3osx1MainPost b) s).r = s.r := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h7, h9, h12, h13, hm, hr, hc⟩ := hI
  have hlen := osxTb_len_le par 0
  rw [Nat.sub_zero] at hlen
  have hmk : min k (n+1) ≤ n+1 := min_le_right _ _
  have hNk : 2^n * min k (n+1) ≤ 2^n*(n+1) := Nat.mul_le_mul_left _ hmk
  have hN1 : 1 ≤ 2^n := Nat.one_le_two_pow
  have hval : ∀ i < (osxTb par 0).length, s.μ (out+i) = (((osxTb par 0).getD i 0 : ℕ) : ℤ) := by
    intro i hi; rw [hm]; exact h2q3osx1_tab_val μ out _ i hi
  have hlt : ∀ i < (osxTb par 0).length, (osxTb par 0).getD i 0 < 2^n*(n+1) := by
    intro i hi
    rw [List.getD_eq_getElem _ _ hi]
    exact osxTb_lt par 0 _ (List.getElem_mem hi)
  have hsL : h2q3osx1CmpLs s.μ out (osxTb par 0).length (2^n) (2^n * min k (n+1)) =
      h2q3osx1Fin par k := by
    rw [hm]; exact h2q3osx1_cmpLs_cmpMem μ out _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [smOk, h2q3osx1MainPost]
    refine ⟨h2q3osx1_ok_cmp s hB hdep hp4 ?_ hsB ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, by simp [Sm.ok, slRok], trivial⟩
    all_goals try simp only [h3, h9, h4, h13]
    · omega
    · omega
    · intro i hi; rw [hval i hi, Int.toNat_natCast]; have := hlt i hi; omega
    · intro i hi; rw [hval i hi]; positivity
    · exact hc
    · have : (osxTb par 0).length ≤ B := by omega
      exact le_trans (by exact_mod_cast this) hB
    all_goals omega
  · simp [smRun, h2q3osx1MainPost, h2q3osx1_step_cmp, Sm.step.eq_1, slEv, h3, h9, h4, h13, hsL]
  · simp [smRun, h2q3osx1MainPost, h2q3osx1_step_cmp, Sm.step.eq_1, slEv, h3, h9, h4, h13, hsL]
    rw [hm]
  · simp [smRun, h2q3osx1MainPost, h2q3osx1_step_cmp, Sm.step.eq_1]

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX1Cost` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X1: the clock of the main procedure
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3osx1_Tc_pow (b : ℕ) (vals : List ℕ) :
    (h2q3osx1E b).Tc (b+1) vals = 13*vals.getD 0 0+14 := by simp [h2q3osx1E]

theorem h2q3osx1_Tc_cmp (b : ℕ) (vals : List ℕ) :
    (h2q3osx1E b).Tc (b+4) vals = 56*vals.getD 1 0+10 := by simp [h2q3osx1E]

section

variable {lim : Limits} {P : Program} {d : ℕ} {b B : ℕ}

theorem h2q3osx1_cost (n k out : ℕ) (par : Finset (Fin n)) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hB : (B : ℤ) ≤ lim.word) (hdep : d < lim.depth) (hp1 : P[b+1]? = some h2q3osx1Pow)
    (hp2 : P[b+2]? = some h2q3k1lHalf) (hp3 : P[b+3]? = some h2q3osx1Copy)
    (hp4 : P[b+4]? = some h2q3osx1Cmp)
    (hsp : out+2^n ≤ lim.space) (hsB : lim.space ≤ B) (hBig : 2^n*(n+1)+5*2^n+4 ≤ B) :
    m3cost (h2q3osx1E b) (h2q3osx1MainPre b) (h2q3osx1MainBody b) (h2q3osx1MainPost b) 14 (v 0) n
        (m3init [n, h2Q3Mask par, k, out] μ r0) ≤ 1000*((n+1)*2^n+1) := by
  have hloop := h2q3osx1_loop (b := b) (B := B) (lim := lim) (P := P) (d := d) n k out par μ r0
    hB hdep hp1 hp2 hp3 hsp hsB hBig
  have hcpre : smCost (h2q3osx1E b) (h2q3osx1MainPre b) (m3init [n, h2Q3Mask par, k, out] μ r0) ≤
      100 + 13*n := by
    simp [smCost, h2q3osx1MainPre, h2q3osx1_step_pow, Sm.step.eq_1, Sm.step.eq_3, Sm.step.eq_5,
      Sm.cost, Expr.cost, Cn.cost, slEv, Cn.b, m3init, Function.update_apply, h2q3osx1_Tc_pow]
    omega
  have hsum : (∑ j ∈ Finset.range n, (Expr.cost (v 0) + smCost (h2q3osx1E b) (h2q3osx1MainBody b)
      (smIter (h2q3osx1E b) (h2q3osx1MainBody b) 14
        (smRun (h2q3osx1E b) (h2q3osx1MainPre b) (m3init [n, h2Q3Mask par, k, out] μ r0)) j) + 7))
      ≤ (208+Expr.cost (v 0))*n + 82*2^n := by
    refine le_trans (h2q3osx1_sum n (208 + Expr.cost (v 0)) _ ?_) le_rfl
    intro j hj
    have hI := hloop j hj.le
    have hn : n - j = (n-(j+1)) + 1 := by omega
    rw [hn] at hI
    have := (h2q3osx1_stepAll (b := b) (B := B) (lim := lim) (P := P) (d := d) n k out par μ r0
      (n-(j+1)) (by omega) _ hI hB hdep hp2 hp3 hsp hsB hBig).2.2
    have hl := osxTb_len_le par (n-(j+1)+1)
    have e1 : n - (n-(j+1)+1) = j := by omega
    rw [e1] at hl
    rw [show n-1-j = n-(j+1) by omega]
    omega
  have hI0 := hloop n le_rfl
  rw [Nat.sub_self] at hI0
  obtain ⟨-, hpost1, -, -⟩ := h2q3osx1_post (b := b) (B := B) (lim := lim) (P := P) (d := d) n k out par μ r0 _
    hI0 hB hdep hp4 hsp hsB hBig
  have hcpost : smCost (h2q3osx1E b) (h2q3osx1MainPost b) (smIter (h2q3osx1E b)
      (h2q3osx1MainBody b) 14 (smRun (h2q3osx1E b) (h2q3osx1MainPre b)
        (m3init [n, h2Q3Mask par, k, out] μ r0)) n) ≤ 100 + 56*2^n := by
    obtain ⟨h0, h1, h2, h3, h4, h5, h7, h9, h12, h13, hm, hr, hc⟩ := hI0
    have hlen := osxTb_len_le par 0
    rw [Nat.sub_zero] at hlen
    simp [smCost, h2q3osx1MainPost, h2q3osx1_step_cmp, Sm.step.eq_1, Sm.cost, Expr.cost, slEv,
      h2q3osx1_Tc_cmp, h9, Function.update_apply]
    omega
  unfold m3cost
  have hX : 1 ≤ 2^n := Nat.one_le_two_pow
  have hn2 : n ≤ n*2^n := Nat.le_mul_of_pos_right _ hX
  have hexp : (n+1)*2^n = n*2^n+2^n := by ring
  have hc0 : Expr.cost (v 0) ≤ 1 := by simp [Expr.cost]
  have hcn : (208+Expr.cost (v 0))*n ≤ 209*n := by nlinarith
  rw [hexp]
  omega

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX1Fin` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X1: `ssub` as an `IMeets`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ} {b : ℕ}

theorem h2q3osx1_imeets (hp0 : P[b]? = some (h2q3osx1Main b)) (hp1 : P[b+1]? = some h2q3osx1Pow)
    (hp2 : P[b+2]? = some h2q3k1lHalf) (hp3 : P[b+3]? = some h2q3osx1Copy)
    (hp4 : P[b+4]? = some h2q3osx1Cmp) (n k out : ℕ) (par : Finset (Fin n)) (μ : ℕ → ℤ)
    (r : Set ℤ) (hsp : out+2^n ≤ lim.space) (hstd : Std lim) (hd : d+2 ≤ lim.depth)
    (hw : ((16^n : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P b d [(n : ℤ),(h2Q3Mask par : ℤ),(k : ℤ),(out : ℤ)] μ r
      (1000*((n+1)*2^n+1))
      (fun ret μ' r' => ret = ((maskCandidates (h2Q3OSRest par) k).length : ℤ) ∧
        SameOutside μ μ' out (2^n) ∧ r ⊆ r' ∧
        oracleLightDenseSpan r' out (maskCandidates (h2Q3OSRest par) k).length ∧
        Seg μ' out (h2Q3OSMasks (maskCandidates (h2Q3OSRest par) k))) := by
  obtain ⟨hs1, hs2⟩ := hstd
  have hBw : ((lim.word.toNat : ℕ) : ℤ) ≤ lim.word := by omega
  have hsB : lim.space ≤ lim.word.toNat := by omega
  have h16 : 16^n ≤ lim.word.toNat := by omega
  have hBig := h2q3osx1_big n _ h16 (by omega)
  have hdep : d < lim.depth := by omega
  set B := lim.word.toNat with hBdef
  have hloop := h2q3osx1_loop (b := b) (B := B) (lim := lim) (P := P) (d := d) n k out par μ r
    hBw hdep hp1 hp2 hp3 hsp hsB hBig
  have hpre := h2q3osx1_pre (b := b) (B := B) (lim := lim) (P := P) (d := d) n k out par μ r
    hBw hdep hp1 hsp hsB hBig
  have hI0 := hloop n le_rfl
  rw [Nat.sub_self] at hI0
  obtain ⟨hpo, hpo0, hpoμ, hpor⟩ := h2q3osx1_post (b := b) (B := B) (lim := lim) (P := P) (d := d)
    n k out par μ r _ hI0 hBw hdep hp4 hsp hsB hBig
  have hnB : (n : ℤ) ≤ lim.word := by
    have : n < 2^n := Nat.lt_two_pow_self
    have : n ≤ B := by omega
    exact le_trans (by exact_mod_cast this) hBw
  have hmain := m3proc3_imeets (d := d) (h2q3osx1E b) hBw (h2q3osx1MainPre b) (h2q3osx1MainPost b)
    (h2q3osx1MainBody b) 14 (v 0) n [n, h2Q3Mask par, k, out] μ r hp0 hpre.1
    (by simp [h2q3osx1MainBody, Sm.dest]) ?_ ?_ hpo hnB
  rotate_left
  · intro j hj
    obtain ⟨h0, -⟩ := hloop j hj
    exact ⟨trivial, h0⟩
  · intro j hj
    have hI := hloop j hj.le
    have hn : n - j = (n-(j+1)) + 1 := by omega
    rw [hn] at hI
    exact (h2q3osx1_stepAll (b := b) (B := B) (lim := lim) (P := P) (d := d) n k out par μ r
      (n-(j+1)) (by omega) _ hI hBw hdep hp2 hp3 hsp hsB hBig).1
  have hcost := h2q3osx1_cost (b := b) (B := B) (lim := lim) (P := P) (d := d) n k out par μ r
    hBw hdep hp1 hp2 hp3 hp4 hsp hsB hBig
  refine (by simpa using hmain : IMeets lim P b d _ μ r _ _).mono hcost ?_
  rintro ret μ' r' ⟨h1, h2, h3⟩
  unfold m3fin at h1 h2 h3
  have hmasks := osx_final_clamp n k par
  have hlenF : (maskCandidates (h2Q3OSRest par) k).length = (h2q3osx1Fin par k).length := by
    rw [← List.length_map (f := fun s => h2Q3Mask s), hmasks]; rfl
  have hTlen := osxTb_len_le par 0
  rw [Nat.sub_zero] at hTlen
  have hFle : (h2q3osx1Fin par k).length ≤ (osxTb par 0).length := by
    unfold h2q3osx1Fin
    simp only [List.length_map]
    exact List.length_filter_le _ _
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hmI, hrI, hcI⟩ := hI0
  rw [hpo0] at h1; rw [hpoμ] at h2; rw [hpor] at h3
  refine ⟨by rw [h1, hlenF], ?_, hrI.trans h3, ?_, ?_⟩
  · intro z hz
    simp only [Outside] at hz
    rw [h2]
    simp only [h2q3osx1CmpMem]
    rw [if_neg (by omega), if_neg (by omega)]
  · intro i hi0 hi
    rw [hlenF] at hi
    have := hcI (show ((out : ℤ) + i) ∈ m3cells out (osxTb par 0).length from by
      simp only [m3cells, Set.mem_ofPred_eq]; push_cast; omega)
    exact h3 this
  · intro i hi
    rw [h2]
    have hi' : i < (h2q3osx1Fin par k).length := by rw [← hlenF]; simpa [h2Q3OSMasks] using hi
    simp only [h2q3osx1CmpMem]
    rw [if_pos ⟨by omega, by omega⟩]
    have hmm : h2Q3OSMasks (maskCandidates (h2Q3OSRest par) k) =
        (h2q3osx1Fin par k).map (fun x : ℕ => (x : ℤ)) := by
      unfold h2Q3OSMasks
      have hF : (maskCandidates (h2Q3OSRest par) k).map (fun s => h2Q3Mask s) =
          h2q3osx1Fin par k := hmasks
      rw [← hF, List.map_map]
      rfl
    simp only [hmm, List.getElem_map, show out + i - out = i by omega]
    rw [List.getD_eq_getElem _ _ hi']

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX1Done` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X1: `h2q3os_x1_ssub_done`

The library `[ssub, pow2, half, copy, cmp]` at `A.ssub = base`; clock `1000·((n+1)·2^n+1)`.
Facts: the word floor `100 ≤ lim.word` (`Std`) covers `n = 0`; no extra hypothesis needed.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3os_x1_ssub_done : type_of% @h2q3os_x1_ssub := by
  refine ⟨1000, ⟨⟨fun A => h2q3osx1Lib A.ssub, 5, fun A => rfl, fun _ => 0, ?_⟩⟩⟩
  intro A P base hown hinst _
  have hA : A.ssub = base := by simpa using hown 0
  intro lim d n k par μ r out hsp hstd hd hw
  have h0 := hinst 0 (by simp [h2q3osx1Lib])
  have h1 := hinst 1 (by simp [h2q3osx1Lib])
  have h2 := hinst 2 (by simp [h2q3osx1Lib])
  have h3 := hinst 3 (by simp [h2q3osx1Lib])
  have h4 := hinst 4 (by simp [h2q3osx1Lib])
  rw [hA] at h0 ⊢
  simp only [h2q3osx1Lib, List.getElem?_cons_zero, List.getElem?_cons_succ, add_zero] at h0 h1 h2 h3 h4
  exact h2q3osx1_imeets h0 h1 h2 h3 h4 n k out par μ r hsp hstd hd hw

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsCostMain` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells cost: `h2q3os_cost_done`

On the regular set every term of `h2Q3OSWork` is `≤ coef·reqs·Y^e·D` (`Y = sites+1`,
`D = h2q3nicD`), by `h2q3nsc_unit'` (`25^{n_f} ≤ Xc·Y^4·D`) and `h2Q3_T_le`; then
`h2q3nic_absorb`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3osc_work_real {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3OSObj C x hp) (ℓ e : ℕ) (Y Γ D Xc : ℝ) (hY : Y = (h2QSites x hp : ℝ)+1)
    (hY1 : 1 ≤ Y) (hD1 : 1 ≤ D) (hΓ : 0 ≤ Γ) (hFS : o.F ≤ h2QSites x hp) (hL : o.L+1 ≤ ℓ)
    (hnm : (o.nmax : ℝ)+2 ≤ 11*Y)
    (hT : (o.T : ℝ) ≤ (24*Y)^o.F) (he : o.F+ℓ+8 ≤ e) (hR1 : 1 ≤ h2QReqs x hp)
    (hcat : ∀ τ f, ((h2Q3OSCatW (o.U τ f).n o.L : ℕ) : ℝ) ≤ Γ*(Y^(ℓ+5)*D))
    (hreq : ∀ τ f, ((h2Q3OSReqW (o.U τ f).n o.L : ℕ) : ℝ) ≤ Γ*(Y^(ℓ+5)*D)) :
    (h2Q3OSWork o : ℝ) ≤ (24^o.F*Γ+Γ+(ℓ+1)*24^o.F+2+2*(11+ℓ)+1)*
      (((h2QReqs x hp : ℕ) : ℝ)*(Y^e*D)) := by
  set R : ℝ := ((h2QReqs x hp : ℕ) : ℝ) with hR
  have hR1' : (1 : ℝ) ≤ R := by rw [hR]; exact_mod_cast hR1
  set W : ℝ := Y^e*D with hW
  have hF0 : (0 : ℝ) ≤ o.F := Nat.cast_nonneg _
  have hFY : (o.F : ℝ) ≤ Y := by
    have : (o.F : ℝ) ≤ h2QSites x hp := by exact_mod_cast hFS
    rw [hY]; linarith
  have hY0 : 0 < Y := by linarith
  have hℓ0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  have hW1 : 1 ≤ W := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hY1) hD1
  have hRW : W ≤ R*W := by nlinarith
  have hYe : ∀ i, i ≤ e → Y^i*D ≤ W := fun i hi =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hY1 hi) (by linarith)
  have hLℓ : (o.L : ℝ)+2 ≤ ℓ+1 := by
    have : (o.L : ℝ)+1 ≤ ℓ := by exact_mod_cast hL
    linarith
  have hS1 : ((h2QSites x hp : ℕ) : ℝ)+1 = Y := hY.symm
  have h24F : (0 : ℝ) ≤ 24^o.F := by positivity
  -- A
  have hA : ((∑ τ, ∑ f, h2Q3OSCatW (o.U τ f).n o.L : ℕ) : ℝ) ≤ (24^o.F*Γ)*(R*W) := by
    push_cast
    calc ∑ τ : Fin o.T, ∑ f : Fin o.F, ((h2Q3OSCatW (o.U τ f).n o.L : ℕ) : ℝ)
        ≤ ∑ τ : Fin o.T, ∑ f : Fin o.F, Γ*(Y^(ℓ+5)*D) :=
          Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun f _ => hcat τ f
      _ = (o.T : ℝ)*(o.F*(Γ*(Y^(ℓ+5)*D))) := by simp
      _ ≤ (24*Y)^o.F*(Y*(Γ*(Y^(ℓ+5)*D))) :=
          mul_le_mul hT (mul_le_mul_of_nonneg_right hFY (by positivity)) (by positivity)
            (by positivity)
      _ = (24^o.F*Γ)*(Y^(o.F+ℓ+6)*D) := by rw [mul_pow]; ring
      _ ≤ (24^o.F*Γ)*W := mul_le_mul_of_nonneg_left (hYe _ (by omega)) (by positivity)
      _ ≤ (24^o.F*Γ)*(R*W) := mul_le_mul_of_nonneg_left hRW (by positivity)
  -- B
  have hY2 : Y^2*D ≤ W := hYe 2 (by omega)
  have hB : ((∑ z, h2Q3OSReqWz o z : ℕ) : ℝ) ≤ (Γ+2)*(R*W) := by
    push_cast
    have hz : ∀ z : Fin (h2QReqs x hp), ((h2Q3OSReqWz o z : ℕ) : ℝ) ≤ o.F*(Γ*(Y^(ℓ+5)*D))+Y*(o.F+1) := by
      intro z
      unfold h2Q3OSReqWz
      rw [Nat.cast_add, Nat.cast_sum, Nat.cast_mul, Nat.cast_succ, Nat.cast_succ, ← hY]
      refine add_le_add ?_ le_rfl
      calc ∑ f : Fin o.F, ((h2Q3OSReqW (o.U (o.tau z) f).n o.L : ℕ) : ℝ)
          ≤ ∑ f : Fin o.F, Γ*(Y^(ℓ+5)*D) := Finset.sum_le_sum fun f _ => hreq _ f
        _ = _ := by simp
    calc ∑ z : Fin (h2QReqs x hp), ((h2Q3OSReqWz o z : ℕ) : ℝ)
        ≤ ∑ z : Fin (h2QReqs x hp), ((o.F : ℝ)*(Γ*(Y^(ℓ+5)*D))+Y*(o.F+1)) :=
          Finset.sum_le_sum fun z _ => hz z
      _ = R*((o.F : ℝ)*(Γ*(Y^(ℓ+5)*D))+Y*(o.F+1)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rfl
      _ ≤ R*(Γ*(Y^(ℓ+6)*D)+2*(Y^2*D)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h1 : (o.F : ℝ)*(Γ*(Y^(ℓ+5)*D)) ≤ Y*(Γ*(Y^(ℓ+5)*D)) :=
            mul_le_mul_of_nonneg_right hFY (by positivity)
          have h2 : Y*((o.F : ℝ)+1) ≤ 2*(Y^2*D) := by
            have : (o.F : ℝ)+1 ≤ 2*Y := by linarith
            have h3 : Y*((o.F : ℝ)+1) ≤ Y*(2*Y) := mul_le_mul_of_nonneg_left this hY0.le
            have h4 : 2*Y^2 ≤ 2*(Y^2*D) := by
              have : Y^2 ≤ Y^2*D := le_mul_of_one_le_right (by positivity) hD1
              linarith
            nlinarith
          have h5 : Y*(Γ*(Y^(ℓ+5)*D)) = Γ*(Y^(ℓ+6)*D) := by ring
          linarith
      _ ≤ R*(Γ*W+2*W) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have := hYe (ℓ+6) (by omega)
          nlinarith [mul_le_mul_of_nonneg_left this hΓ]
      _ = (Γ+2)*(R*W) := by ring
  -- C
  have hC : (((o.T*o.F*(o.L+2) : ℕ)) : ℝ) ≤ ((ℓ+1)*24^o.F)*(R*W) := by
    push_cast
    have h1 : (o.T : ℝ)*o.F*((o.L : ℝ)+2) ≤ (24*Y)^o.F*Y*(ℓ+1) :=
      mul_le_mul (mul_le_mul hT hFY hF0 (by positivity)) hLℓ (by positivity) (by positivity)
    have h2 : (24*Y)^o.F*Y*(ℓ+1) = ((ℓ+1)*24^o.F)*Y^(o.F+1) := by rw [mul_pow]; ring
    have h3 : Y^(o.F+1) ≤ W := by
      refine le_trans ?_ (hYe (o.F+1) (by omega))
      exact le_mul_of_one_le_right (by positivity) hD1
    calc _ ≤ _ := h1
      _ = _ := h2
      _ ≤ ((ℓ+1)*24^o.F)*W := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hRW (by positivity)
  -- E
  have hE : ((h2QReqs x hp*(o.F+1)*(o.nmax+o.L+2) : ℕ) : ℝ) ≤ (2*(11+ℓ))*(R*W) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_succ, Nat.cast_add, Nat.cast_add, Nat.cast_ofNat]
    have h1 : (o.F : ℝ)+1 ≤ 2*Y := by linarith
    have h2 : (o.nmax : ℝ)+o.L+2 ≤ (11+ℓ)*Y := by
      have : (o.L : ℝ) ≤ ℓ := by
        have : (o.L : ℝ)+1 ≤ ℓ := by exact_mod_cast hL
        linarith
      nlinarith
    have h3 : R*((o.F : ℝ)+1)*((o.nmax : ℝ)+o.L+2) ≤ R*(2*Y)*((11+ℓ)*Y) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (by positivity) (by positivity)
    have h4 : R*(2*Y)*((11+ℓ)*Y) = (2*(11+ℓ))*(R*Y^2) := by ring
    have h5 : R*Y^2 ≤ R*W := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact le_trans (le_mul_of_one_le_right (by positivity) hD1) hY2
    calc _ ≤ _ := h3
      _ = _ := h4
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by positivity)
  unfold h2Q3OSWork
  push_cast
  have h1 : (1 : ℝ) ≤ R*W := le_trans hW1 hRW
  push_cast at hA hB hC hE
  nlinarith [hA, hB, hC, hE, h1]

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsCostDone` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells cost: `h2q3os_cost_done`
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3os_cost_done : type_of% @h2q3os_cost := by
  intro C Q ps ε hε hε1 hFε
  obtain ⟨Kabs, Nabs, habs⟩ := h2q3nic_absorb (Q.F+C.g.sizes.length+8+1)
  set ℓ : ℕ := C.g.sizes.length with hℓ
  set Xc : ℝ := 676*((2 : ℝ)^(3*(|(C.g.c : ℝ)|+2)))^2 with hXc
  set Γ : ℝ := ((ℓ : ℝ)+2)^3*2^(ℓ+1)*Xc with hΓ
  set Mc : ℝ := 24^Q.F*Γ+Γ+(ℓ+1)*24^Q.F+2+2*(11+ℓ)+1 with hMc
  refine ⟨⌈Mc*Kabs⌉₊, max Nabs (max Q.N 2), ?_⟩
  intro lim x _ hp hn source plan b hb mem live o hRec hreg
  have hregA : h2Regular Nabs (foldedScratchOracleTask.pars x) := h2Regular_mono (by omega) hreg
  have hregQ : h2Regular Q.N (foldedScratchOracleTask.pars x) := h2Regular_mono (by omega) hreg
  have hreg2 : h2Regular (max 0 2) (foldedScratchOracleTask.pars x) :=
    h2Regular_mono (by omega) hreg
  have hR1 := h2q3nsc_reqs_pos x hp 0 hreg2
  obtain ⟨hF0, hFS, hT0, hLℓ, -, -, hnS⟩ := h2q3osx_atoms o hRec
  obtain ⟨⟨-, hNat, -, -, hRegf⟩, hLn⟩ := hRec
  obtain ⟨hFQ, hSz, -, hUM, -⟩ := hRegf hregQ
  have hcard : @Fintype.card o.D.I o.D.fin ≤ h2QSites x hp := by
    obtain ⟨ra, fra, dsc, geo, eq, -⟩ := hNat
    have := @Fintype.card_congr _ _ o.D.fin _ eq
    simp only [Fintype.card_fin] at this
    omega
  have hm2 := h2q3nsc_two_m_le x hp
  have hτ0 : Fin o.T := ⟨0, hT0⟩
  have hnmax : o.nmax+2 ≤ 11*(h2QSites x hp+1) := by
    have h1 := hSz.2.2.2 hτ0
    have h2 := hSz.2.1 hτ0
    rw [h2] at h1
    have := (hLn hτ0).2
    omega
  set Y : ℝ := (h2QSites x hp : ℝ)+1 with hY
  set D : ℝ := h2q3nicD x hp with hD
  have hY1 : 1 ≤ Y := by
    have : (0 : ℝ) ≤ h2QSites x hp := Nat.cast_nonneg _
    linarith
  have hD1 : 1 ≤ D := Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by positivity)
  have hXc0 : 0 ≤ Xc := by positivity
  have hm1 : ((mid x hp : ℝ)+1) ≤ Y := by
    have : (mid x hp : ℝ) ≤ h2QSites x hp := by exact_mod_cast (by omega : mid x hp ≤ h2QSites x hp)
    linarith
  have hFY : (o.F : ℝ) ≤ Y := by
    have : (o.F : ℝ) ≤ h2QSites x hp := by exact_mod_cast hFS
    linarith
  have hFε' : h2Q3MargConst C ≤ ε*o.F := by rw [hFQ]; exact hFε
  have hunit : ∀ τ f, (25 : ℝ)^((o.G.fam τ).U f).n ≤ Xc*Y^4*D := fun τ f =>
    h2q3nsc_unit' o.G hSz hUM hε1 hFε' Y hm1 hFY τ f
  have hnm : (o.nmax : ℝ)+2 ≤ 11*Y := h2q3nic_cast1 _ _ hnmax
  have hTb := h2Q3_T_le o.G hSz hcard
  have hT24 : (o.T : ℝ) ≤ (24*Y)^o.F :=
    hTb.trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
  have hw := h2q3osc_work_real o ℓ (Q.F+ℓ+8) Y Γ D Xc hY hY1 hD1 (by positivity) hFS hLℓ hnm hT24
    (by omega) hR1 (fun τ f => (h2q3osc_unit _ _ ℓ _ (hnS τ f) hLℓ Xc D hXc0 (hunit τ f)).1)
    (fun τ f => (h2q3osc_unit _ _ ℓ _ (hnS τ f) hLℓ Xc D hXc0 (hunit τ f)).2)
  rw [hFQ] at hw
  have hR : h2QReqs x hp = x.len*(h2QSites x hp+1) := by
    unfold h2QReqs h2QSites runs
    congr 1
    omega
  have hRr : ((h2QReqs x hp : ℕ) : ℝ) = (x.len : ℝ)*Y := by
    rw [hR, Nat.cast_mul, Nat.cast_succ, hY]
  have habs' := habs x hp hregA
  set E : ℝ := (h2Env (foldedScratchOracleTask.pars x) : ℝ) with hE
  have hE0 : 0 ≤ E := Nat.cast_nonneg _
  have hZc : ((h2QReqs x hp : ℕ) : ℝ)*(Y^(Q.F+ℓ+8)*D) ≤ Kabs*(E+1) := by
    have e : ((h2QReqs x hp : ℕ) : ℝ)*(Y^(Q.F+ℓ+8)*D) =
        (x.len : ℝ)*(Y^(Q.F+ℓ+8+1)*D) := by rw [hRr]; ring
    rw [e]
    exact habs'
  have hMc0 : 0 ≤ Mc := by positivity
  have hK : Mc*Kabs ≤ (⌈Mc*Kabs⌉₊ : ℝ) := Nat.le_ceil _
  refine (Nat.cast_le (α := ℝ)).mp ?_
  have h1 : Mc*(((h2QReqs x hp : ℕ) : ℝ)*(Y^(Q.F+ℓ+8)*D)) ≤ Mc*(Kabs*(E+1)) :=
    mul_le_mul_of_nonneg_left hZc hMc0
  have h3 : Mc*Kabs*(E+1) ≤ (⌈Mc*Kabs⌉₊ : ℝ)*(E+1) :=
    mul_le_mul_of_nonneg_right hK (by linarith)
  have hcast : ((⌈Mc*Kabs⌉₊*(h2Env (foldedScratchOracleTask.pars x)+1) : ℕ) : ℝ) =
      (⌈Mc*Kabs⌉₊ : ℝ)*(E+1) := by rw [hE]; push_cast; ring
  rw [hcast]
  nlinarith [hw, h1, h3]

end
end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2q3os_cost_done

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsCaps` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells: `h2q3os_caps` (every-input caps)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3osx_sum2 (T F B : ℕ) (g : Fin T → Fin F → ℕ) (h : ∀ τ f, g τ f ≤ B) :
    ∑ τ, ∑ f, g τ f ≤ T*F*B := by
  calc ∑ τ, ∑ f, g τ f ≤ ∑ _τ : Fin T, F*B := Finset.sum_le_sum fun τ _ => by
        calc ∑ f, g τ f ≤ ∑ _f : Fin F, B := Finset.sum_le_sum fun f _ => h τ f
          _ = F*B := by simp
    _ = T*F*B := by simp; ring

set_option maxHeartbeats 1600000 in
theorem h2q3os_caps_done : type_of% @h2q3os_caps := by
  intro C Q ps
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = C.g.sizes.length := ⟨_, rfl⟩
  refine ⟨300+(ℓ+56)*(ℓ+23), 300+12*ℓ, ?_⟩
  intro lim x _ hp hn source plan b hb mem live o hRec
  obtain ⟨hF0, hFS, hT0, hL, hT1, hnm, hnS⟩ := h2q3osx_atoms o hRec
  rw [← hℓ] at hL
  have hLn := hRec.2
  obtain ⟨W, hWd⟩ : ∃ W, W = h2Q3SW ℓ (h2QSites x hp) := ⟨_, rfl⟩
  have hWe : W = 128*(ℓ+2)*2^(h2QSites x hp) := hWd
  have hW1 : 128 ≤ W := by rw [hWd]; exact h2Q3SW_ge _ _
  have hS1 : h2QSites x hp+1 ≤ W := by
    have h1 : h2QSites x hp < 2^(h2QSites x hp) := Nat.lt_two_pow_self
    have h2 : 2^(h2QSites x hp) ≤ 128*(ℓ+2)*2^(h2QSites x hp) :=
      Nat.le_mul_of_pos_left _ (by omega : 0 < 128*(ℓ+2))
    rw [hWe]; omega
  have hl : ℓ+2 ≤ W := by
    have h1 : 1 ≤ 2^(h2QSites x hp) := Nat.one_le_two_pow
    rw [hWe]
    calc ℓ+2 ≤ 128*(ℓ+2) := by omega
      _ = 128*(ℓ+2)*1 := (mul_one _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ h1
  have h2 : 2^(h2QSites x hp) ≤ W := by
    rw [hWe]; exact Nat.le_mul_of_pos_left _ (by omega : 0 < 128*(ℓ+2))
  obtain ⟨A, hAd⟩ : ∃ A, A = (x.n+2)*W := ⟨_, rfl⟩
  have hnx : x.n+h2QSites x hp+1 ≤ A := by
    rw [hAd]
    calc x.n+h2QSites x hp+1 ≤ (x.n+2)*(h2QSites x hp+1) := by
          have e : (x.n+2)*(h2QSites x hp+1) = x.n*h2QSites x hp + x.n + 2*h2QSites x hp + 2 := by ring
          rw [e]; omega
      _ ≤ _ := Nat.mul_le_mul_left _ hS1
  have hWA : W ≤ A := by rw [hAd]; exact Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨B, hBd⟩ : ∃ B, B = W^(ℓ+7) := ⟨_, rfl⟩
  have hWB : W^2 ≤ B := by rw [hBd]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have hW2 : W ≤ W^2 := by rw [sq]; exact Nat.le_mul_self _
  have hW4 : W^4 ≤ B := by rw [hBd]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have hB1 : 1 ≤ B := by omega
  obtain ⟨P, hPd⟩ : ∃ P, P = A*W*B := ⟨_, rfl⟩
  have hPW : W*W ≤ P := by
    rw [hPd]
    calc W*W ≤ 1*W*B := by rw [one_mul]; exact Nat.mul_le_mul_left W (hW2.trans hWB)
      _ ≤ A*W*B := Nat.mul_le_mul (Nat.mul_le_mul (by omega) le_rfl) le_rfl
  have hAP : A*W*W ≤ P := by
    rw [hPd]; exact Nat.mul_le_mul_left _ (hW2.trans hWB)
  have hP1 : 1 ≤ P := by rw [hPd]; exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hB1
  have hunit : ∀ τ f, ((o.G.fam τ).U f).n ≤ h2QSites x hp ∧
      ((o.G.fam τ).U f).L+1 ≤ ℓ := fun τ f =>
    ⟨hnS τ f, by rw [(o.G.fam τ).hL f, (hLn τ).1]; exact hL⟩
  have hcat : ∀ τ f, h2Q3OSCatW ((o.U τ f).n) o.L ≤ B := fun τ f => by
    have := h2q3osx_catW ((o.G.fam τ).U f) ℓ _ (hunit τ f).1 (hunit τ f).2
    rw [(o.G.fam τ).hL f, (hLn τ).1] at this
    rw [hBd, hWd]; exact this
  have hreq : ∀ τ f, h2Q3OSReqW ((o.U τ f).n) o.L ≤ B := fun τ f => by
    have := h2q3osx_reqW ((o.G.fam τ).U f) ℓ _ (hunit τ f).1 (hunit τ f).2
    rw [(o.G.fam τ).hL f, (hLn τ).1] at this
    rw [hBd, hWd]; exact this
  have hcel : ∀ τ f, h2Q3OSCatCellsU (o.U τ f) ≤ B := fun τ f => by
    have := h2q3osx_cellsU ((o.G.fam τ).U f) ℓ _ (hunit τ f).1 (hunit τ f).2
    rw [hBd, hWd]; exact this
  set R := h2QReqs x hp with hRd
  have hT : o.T ≤ A := hT1.trans hnx
  have hF : o.F+1 ≤ W := by omega
  have hWB' : W ≤ B := hW2.trans hWB
  have hAWP : A*W ≤ P := by
    rw [hPd]; exact Nat.le_mul_of_pos_right _ hB1
  have hWBP : W*B ≤ P := by
    rw [hPd]
    calc W*B ≤ A*(W*B) := Nat.le_mul_of_pos_left _ (by omega)
      _ = _ := by ring
  have hTFB : o.T*o.F*B ≤ P := by
    rw [hPd]; exact Nat.mul_le_mul (Nat.mul_le_mul hT (by omega)) le_rfl
  have hTFW : o.T*o.F*(o.L+2) ≤ P := by
    calc o.T*o.F*(o.L+2) ≤ A*W*W := Nat.mul_le_mul (Nat.mul_le_mul hT (by omega)) (by omega)
      _ ≤ P := hAP
  have hnmL : o.nmax+o.L+2 ≤ 2*A := by omega
  have hRP : ∀ y, y ≤ P → R*y ≤ R*P := fun y hy => Nat.mul_le_mul_left _ hy
  have hRz : ∀ z, h2Q3OSReqWz o z ≤ 2*P := fun z => by
    unfold h2Q3OSReqWz
    have e1 : ∑ f, h2Q3OSReqW (o.U (o.tau z) f).n o.L ≤ o.F*B :=
      (Finset.sum_le_sum fun f _ => hreq (o.tau z) f).trans (by simp)
    have e2 : (h2QSites x hp+1)*(o.F+1) ≤ W*W := Nat.mul_le_mul hS1 hF
    have e3 : o.F*B ≤ W*B := Nat.mul_le_mul_right _ (by omega)
    have e4 : W*W ≤ W*B := Nat.mul_le_mul_left _ hWB'
    omega
  have hRsum : ∑ z, h2Q3OSReqWz o z ≤ R*(2*P) := by
    calc _ ≤ ∑ _z : Fin (h2QReqs x hp), 2*P := Finset.sum_le_sum fun z _ => hRz z
      _ = R*(2*P) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hRnm : R*(o.F+1)*(o.nmax+o.L+2) ≤ R*(2*P) := by
    calc R*(o.F+1)*(o.nmax+o.L+2) ≤ R*W*(2*A) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hF) hnmL
      _ = R*(2*(A*W)) := by ring
      _ ≤ R*(2*P) := Nat.mul_le_mul_left _ (by omega)
  have hwork : h2Q3OSWork o ≤ 5*((R+1)*P) := by
    unfold h2Q3OSWork
    have e1 : ∑ τ, ∑ f, h2Q3OSCatW (o.U τ f).n o.L ≤ o.T*o.F*B := h2q3osx_sum2 _ _ _ _ hcat
    have hRnm2 : h2QReqs x hp*(o.F+1)*(o.nmax+o.L+2) ≤ R*(2*P) := hRnm
    have e5 : 5*((R+1)*P) = 5*(R*P)+5*P := by ring
    have e6 : 0 ≤ R*P := Nat.zero_le _
    linarith only [e1, hRsum, hRnm2, hTFB, hTFW, hP1, e5, e6]
  have hcells : h2Q3OSCells o ≤ 64*((R+1)*P) := by
    unfold h2Q3OSCells
    have e1 : ∑ τ, ∑ f, h2Q3OSCatCellsU (o.U τ f) ≤ o.T*o.F*B := h2q3osx_sum2 _ _ _ _ hcel
    have hRnm2 : h2QReqs x hp*o.F*(o.nmax+o.L+1) ≤ R*(2*P) :=
      le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_succ _)) (Nat.le_succ _)) hRnm
    have hws : h2Q3OSWs (h2QSites x hp) ≤ 32*P := by
      unfold h2Q3OSWs
      have a1 : 4^(h2QSites x hp) ≤ W^2 := by
        calc 4^(h2QSites x hp) ≤ (2^(h2QSites x hp))^2 := by
              rw [← pow_mul, mul_comm, pow_mul]; exact Nat.pow_le_pow_left (by norm_num) _
          _ ≤ W^2 := Nat.pow_le_pow_left h2 2
      have a2 : 16*(h2QSites x hp+2)*4^(h2QSites x hp) ≤ 32*(W*W^2) :=
        calc _ ≤ (32*W)*W^2 := Nat.mul_le_mul (by omega) a1
          _ = _ := by ring
      have a3 : W*W^2 ≤ P := (Nat.mul_le_mul_left _ hWB).trans hWBP
      omega
    have hrs : h2Q3OSReqWs o ≤ 8*P := by
      unfold h2Q3OSReqWs
      have : W ≤ W*W := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hsc : (h2QSites x hp+2)*2^(h2QSites x hp) ≤ 2*P := by
      have b1 : (h2QSites x hp+2)*2^(h2QSites x hp) ≤ (2*W)*W :=
        Nat.mul_le_mul (by omega) h2
      have b2 : W*W ≤ W*B := Nat.mul_le_mul_left _ hWB'
      have e : 2*W*W = 2*(W*W) := by ring
      rw [e] at b1
      clear * - b1 b2 hWBP; omega
    have hT2 : o.T*o.F*(o.L+1)*2 ≤ 2*P := by
      have : o.T*o.F*(o.L+1) ≤ o.T*o.F*(o.L+2) := Nat.mul_le_mul_left _ (by omega)
      omega
    have e5 : 64*((R+1)*P) = 64*(R*P)+64*P := by ring
    have e6 : 0 ≤ R*P := Nat.zero_le _
    have e7 : 16 ≤ 16*P := by omega
    linarith only [e1, hRnm2, hTFB, hws, hrs, hsc, hT2, hP1, e5, e6, e7]
  have hwordB : h2Q3OSWord x hp ≤ B+A^2 := by
    unfold h2Q3OSWord
    have a1 : 16^(h2QSites x hp) ≤ W^4 := by
      calc 16^(h2QSites x hp) = (2^(h2QSites x hp))^4 := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
        _ ≤ W^4 := Nat.pow_le_pow_left h2 4
    have hA2 : x.n+h2QSites x hp+2 ≤ A := by
      rw [hAd]
      calc x.n+h2QSites x hp+2 ≤ (x.n+2)*(h2QSites x hp+1) := by
              have e : (x.n+2)*(h2QSites x hp+1) = x.n*h2QSites x hp + x.n + 2*h2QSites x hp + 2 := by ring
              rw [e]; omega
        _ ≤ _ := Nat.mul_le_mul_left _ hS1
    have a2 : (x.n+h2QSites x hp+2)^2 ≤ A^2 := Nat.pow_le_pow_left hA2 2
    omega
  have hQ := h2q3nsm_Q_pos (foldedScratchOracleTask.pars x)
  have pbn := h2q3nsm_pb_n x
  have pbR := h2q3nsm_pb_reqs x hp
  have pbW : h2q3nsmPB ((foldedScratchOracleTask.pars x).map (·+1)).prod (ℓ+56) 12 W := by
    rw [hWd]; exact h2q3nsm_pb_W x hp ℓ
  have pbP : h2q3nsmPB ((foldedScratchOracleTask.pars x).map (·+1)).prod
      (1+(ℓ+56)*(ℓ+9)) (1+12*(ℓ+9)) P := by
    have : P = (x.n+2)*W^(ℓ+9) := by rw [hPd, hAd, hBd]; ring
    rw [this]
    exact h2q3nsmPB_mul pbn (h2q3nsmPB_pow (ℓ+9) pbW)
  have c64 : h2q3nsmPB ((foldedScratchOracleTask.pars x).map (·+1)).prod 6 0 64 :=
    h2q3nsmPB_const (by norm_num) hQ
  have pbAll := h2q3nsmPB_mul c64 (h2q3nsmPB_mul pbR pbP)
  have hs1 : 6+(9+(1+(ℓ+56)*(ℓ+9))) ≤ 300+(ℓ+56)*(ℓ+23) := by
    nlinarith only [Nat.zero_le ℓ, Nat.zero_le (ℓ*ℓ)]
  have hk1 : 0+(5+(1+12*(ℓ+9))) ≤ 300+12*ℓ := by omega
  refine ⟨?_, ?_, ?_⟩
  · refine h2q3nsmPB_poly _ _ _ _ (h2q3nsmPB_mono hQ hs1 hk1 (h2q3nsmPB_le ?_ pbAll))
    calc _ ≤ 5*((R+1)*P) := hwork
      _ ≤ 64*((R+1)*P) := Nat.mul_le_mul_right _ (by norm_num : 5 ≤ 64)
      _ = _ := by rw [hRd]
  · refine h2q3nsmPB_poly _ _ _ _ (h2q3nsmPB_mono hQ hs1 hk1 (h2q3nsmPB_le ?_ pbAll))
    exact hcells
  · have pbA := h2q3nsmPB_pow 2 (h2q3nsmPB_mul pbn pbW)
    rw [← hAd] at pbA
    have pbB : h2q3nsmPB ((foldedScratchOracleTask.pars x).map (·+1)).prod
        ((ℓ+56)*(ℓ+7)) (12*(ℓ+7)) B := by
      rw [hBd]; exact h2q3nsmPB_pow (ℓ+7) pbW
    have := h2q3nsmPB_add (h2q3nsmPB_mono hQ (le_refl _) (by omega : 12*(ℓ+7) ≤ 12*(ℓ+7)) pbB)
      (h2q3nsmPB_mono hQ (by nlinarith only [Nat.zero_le (ℓ*ℓ)] :
        (1+(ℓ+56))*2 ≤ (ℓ+56)*(ℓ+7)) (by omega : (12+1)*2 ≤ 12*(ℓ+7)) pbA)
    refine h2q3nsmPB_poly _ _ _ _ (h2q3nsmPB_mono hQ ?_ ?_ (h2q3nsmPB_le hwordB this))
    · nlinarith only [Nat.zero_le ℓ, Nat.zero_le (ℓ*ℓ)]
    · omega

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2q3os_caps_done

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX3Math` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X3: the math of `schild`

Lengths and nodup of `maskCandidates`, the greedy list is short and inside the candidates, the
children list as a map of the greedy list, masks of a disjoint union.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem osx3_len {S : Type} [DecidableEq S] : ∀ (l : List S) (d : ℕ),
    (maskCandidates l d).length = l.length.choose d
  | [], 0 => by simp [osx_cands_zero]
  | [], d+1 => by simp [osx_cands_nil]
  | a :: l, 0 => by simp [osx_cands_zero]
  | a :: l, d+1 => by
      rw [osx_cands_cons, List.length_append, List.length_map, osx3_len l, osx3_len l]
      simp [Nat.choose_succ_succ, add_comm]

theorem osx3_nodup {S : Type} [DecidableEq S] (l : List S) (hl : l.Nodup) (d : ℕ) :
    (maskCandidates l d).Nodup := by
  have h1 : (maskCandidates l d).toFinset = l.toFinset.powersetCard d := by
    ext q; rw [List.mem_toFinset, mem_maskCandidates l hl]
  have h2 : (maskCandidates l d).toFinset.card = (maskCandidates l d).length := by
    rw [h1, Finset.card_powersetCard, osx3_len, List.toFinset_card_of_nodup hl]
  exact Multiset.coe_nodup.mp (Multiset.toFinset_card_eq_card_iff_nodup.mp (by simpa using h2))

theorem osx3_greedy_len {S : Type} [DecidableEq S] (cs : List (Finset S)) :
    ∀ (R : ℕ) (qs : Finset (Finset S)), (runGreedyMasks cs R qs).length ≤ R
  | 0, qs => by simp [runGreedyMasks]
  | R+1, qs => by
      unfold runGreedyMasks
      cases hm : cs.argmax (fun mask => (coveredQueries qs mask).card) with
      | none => simp
      | some m => simpa using osx3_greedy_len cs R _

theorem osx3_greedy_mem {S : Type} [DecidableEq S] (cs : List (Finset S)) :
    ∀ (R : ℕ) (qs : Finset (Finset S)) (x : Finset S), x ∈ runGreedyMasks cs R qs → x ∈ cs
  | 0, qs, x, h => by simp [runGreedyMasks] at h
  | R+1, qs, x, h => by
      unfold runGreedyMasks at h
      cases hm : cs.argmax (fun mask => (coveredQueries qs mask).card) with
      | none => simp [hm] at h
      | some m =>
        simp only [hm, List.mem_cons] at h
        rcases h with rfl | h
        · exact List.argmax_mem hm
        · exact osx3_greedy_mem cs R _ x h

theorem osx3_rest_nodup {n : ℕ} (par : Finset (Fin n)) : (h2Q3OSRest par).Nodup :=
  (List.nodup_finRange n).filter _

theorem osx3_rest_len {n : ℕ} (par : Finset (Fin n)) :
    (h2Q3OSRest par).length = n - par.card := by
  have : (h2Q3OSRest par).toFinset = Finset.univ \ par := by
    ext x; simp [h2Q3OSRest]
  have h2 := List.toFinset_card_of_nodup (osx3_rest_nodup par)
  rw [this, Finset.card_sdiff_of_subset (Finset.subset_univ _)] at h2
  simp at h2; omega

/-- The greedy list of `schild`. -/
def osx3Greedy {n : ℕ} (par : Finset (Fin n)) (h b : ℕ) : List (Finset (Fin n)) :=
  runGreedyMasks (maskCandidates (h2Q3OSRest par) (b - par.card))
    (localMaskRounds (h2Q3OSRest par).length (h - par.card) (b - par.card))
    (maskCandidates (h2Q3OSRest par) (h - par.card)).toFinset

theorem osx3_children {n : ℕ} (par : Finset (Fin n)) (h b : ℕ) :
    buildMaskChildren (List.finRange n) par h b = (osx3Greedy par h b).map (fun s => par ∪ s) := rfl

theorem osx3_mask_union {n : ℕ} (par s : Finset (Fin n)) (h : Disjoint par s) :
    h2Q3Mask (par ∪ s) = h2Q3Mask par + h2Q3Mask s := by
  unfold h2Q3Mask; rw [Finset.sum_union h]

theorem osx3_greedy_disj {n : ℕ} (par : Finset (Fin n)) (h b : ℕ) :
    ∀ s ∈ osx3Greedy par h b, Disjoint par s := by
  intro s hs
  have h1 := osx3_greedy_mem _ _ _ s hs
  rw [mem_maskCandidates _ (osx3_rest_nodup par)] at h1
  have h2 := (Finset.mem_powersetCard.mp h1).1
  rw [Finset.disjoint_left]
  intro x hx hxs
  have := h2 hxs
  simp [h2Q3OSRest] at this
  exact this hx

theorem osx3_masks {n : ℕ} (par : Finset (Fin n)) (h b : ℕ) :
    h2Q3OSMasks (buildMaskChildren (List.finRange n) par h b) =
      (h2Q3OSMasks (osx3Greedy par h b)).map (fun z => z + (h2Q3Mask par : ℤ)) := by
  rw [osx3_children]
  unfold h2Q3OSMasks
  simp only [List.map_map]
  refine List.map_congr_left fun s hs => ?_
  simp only [Function.comp]
  rw [osx3_mask_union par s (osx3_greedy_disj par h b s hs)]
  push_cast; ring

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX3Div` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X3: the procedure `qdiv(X, D)`, `X / D` by repeated subtraction (`X` rounds)

Locals `0 X, 1 D, 2 rem, 3 cnt, 4 i, 5 bit`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def osx3DivPre : List Sm := [.set 2 (v 0), .set 3 (k 0)]

def osx3DivBody : List Sm :=
  [.set 5 (k 0), .cset (.lt (v 1) (v 2 +' k 1)) 5 (k 1), .set 2 (v 2 -' (v 5 *' v 1)),
   .set 3 (v 3 +' v 5)]

def osx3DivPost : List Sm := [.set 0 (v 3)]

def osx3Div : Stmt :=
  smStmt osx3DivPre ;; (Stmt.for 4 (v 0) (smStmt osx3DivBody) ;; smStmt osx3DivPost)

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem osx3_div_iter (E : SmEnv) (X D : ℕ) (hD : 0 < D) (μ : ℕ → ℤ) (r0 : Set ℤ) :
    ∀ j ≤ X, ∀ s, s = smIter E osx3DivBody 4 (smRun E osx3DivPre (m3init [X, D] μ r0)) j →
      s.ρ 0 = X ∧ s.ρ 1 = D ∧ s.ρ 4 = j ∧ s.ρ 3 = min j (X/D) ∧
      s.ρ 2 = X - D * min j (X/D) ∧ s.μ = μ ∧ s.r = r0 := by
  intro j
  induction j with
  | zero =>
    intro _ s hs
    subst hs
    simp [smIter, smRun, osx3DivPre, m3init, Sm.step, slEv, Function.update_apply]
  | succ j ih =>
    intro hj s hs
    obtain ⟨h0, h1, h4, h3, h2, hm, hr⟩ := ih (by omega) _ rfl
    subst hs
    simp only [smIter]
    generalize smIter E osx3DivBody 4 (smRun E osx3DivPre (m3init [X, D] μ r0)) j = s' at *
    have hdm := Nat.div_add_mod X D
    have hml := Nat.mod_lt X hD
    by_cases hq : j < X / D
    · have hmin : min j (X/D) = j := by omega
      have hle : (j+1) * D ≤ X := (Nat.le_div_iff_mul_le hD).mp hq
      have hle2 : D * j + D ≤ X := by
        have := hle; rw [Nat.add_mul, one_mul, Nat.mul_comm] at this; exact this
      have hmin' : min (j+1) (X/D) = j+1 := by omega
      rw [hmin] at h3 h2
      rw [hmin']
      simp only [smRun, osx3DivBody, Sm.step, slEv, Function.update_apply, Cn.b, h1, h2, h3, h0,
        h4, hm, hr]
      have hc : decide (D < X - D * j + 1) = true := by
        simp only [decide_eq_true_eq]; omega
      have hd2 : D ≤ X - D * j := by omega
      have e1 : X - D * j - D = X - D * (j+1) := by rw [Nat.mul_succ]; omega
      simp [hc, hm, hr, h0, h1, h2, h3, h4, hd2, e1]
    · have hmin : min j (X/D) = X/D := by omega
      have hmin' : min (j+1) (X/D) = X/D := by omega
      rw [hmin] at h3 h2
      rw [hmin']
      have hc : decide (D < X - D * (X/D) + 1) = false := by
        simp only [decide_eq_false_iff_not]; omega
      simp only [smRun, osx3DivBody, Sm.step, slEv, Function.update_apply, Cn.b, h1, h2, h3, h0,
        h4, hm, hr, hc]
      have hnd : ¬ D ≤ X - D * (X/D) := by omega
      simp [hm, hr, h0, h1, h2, h3, hnd]

theorem osx3_div_cost (E : SmEnv) (s0 : SlSt) (n : ℕ) :
    m3cost E osx3DivPre osx3DivBody osx3DivPost 4 (v 0) n s0 = 28*n+12 := by
  unfold m3cost
  simp [smCost, Sm.cost, Cn.cost, Expr.cost, osx3DivPre, osx3DivBody, osx3DivPost, Finset.sum_const]
  ring

theorem osx3_div_imeets (E : SmEnv) {p : ℕ} {B : ℕ} (hB : (B : ℤ) ≤ lim.word)
    (hp : P[p]? = some osx3Div) (X D : ℕ) (hD : 0 < D) (hDB : D ≤ B) (hXB : X+2 ≤ B)
    (μ : ℕ → ℤ) (r0 : Set ℤ) (hn : (X : ℤ) ≤ lim.word) :
    IMeets lim P p d [(X : ℤ),(D : ℤ)] μ r0 (28*X+12)
      fun ret μ' r' => ret = ((X / D : ℕ) : ℤ) ∧ μ' = μ ∧ r0 ⊆ r' := by
  have hit := osx3_div_iter E X D hD μ r0
  have hle : X / D ≤ X := Nat.div_le_self _ _
  have hmin : ∀ j ≤ X, min j (X/D) ≤ X := fun j _ => (min_le_right _ _).trans hle
  refine (m3proc3_imeets (d := d) E hB osx3DivPre osx3DivPost osx3DivBody 4 (v 0) X [X, D] μ r0 hp
    ?_ ?_ ?_ ?_ ?_ hn).mono (by rw [osx3_div_cost]) ?_
  · simp only [smOk, osx3DivPre, Sm.ok, Sm.step, slRok, slEv, m3init, and_true, trivial]
    exact ⟨trivial, Nat.zero_le _⟩
  · simp [osx3DivBody, Sm.dest]
  · intro j hj
    obtain ⟨h0, -⟩ := hit j hj _ rfl
    refine ⟨trivial, ?_⟩
    simp only [slEv]; exact h0
  · intro j hj
    obtain ⟨h0, h1, h4, h3, h2, hm, hr⟩ := hit j hj.le _ rfl
    generalize smIter E osx3DivBody 4 (smRun E osx3DivPre (m3init [X, D] μ r0)) j = s at *
    have hdm := Nat.div_add_mod X D
    have hml := Nat.mod_lt X hD
    have hmj := hmin j hj.le
    have hmD : D * min j (X/D) ≤ X := by
      rcases le_total j (X/D) with h | h
      · rw [min_eq_left h]; exact le_trans (Nat.mul_le_mul_left _ h) (Nat.mul_div_le X D)
      · rw [min_eq_right h]; exact Nat.mul_div_le X D
    by_cases hq : j < X / D
    · have hmin' : min j (X/D) = j := by omega
      rw [hmin'] at h3 h2 hmD
      have hle' : (j+1) * D ≤ X := (Nat.le_div_iff_mul_le hD).mp hq
      have hle2 : D * j + D ≤ X := by
        have := hle'; rw [Nat.add_mul, one_mul, Nat.mul_comm] at this; exact this
      have hd2 : D ≤ X - D * j := by omega
      simp only [smOk, osx3DivBody, Sm.ok, Sm.step, slRok, slEv, Cn.ok, Cn.b, h0, h1, h2, h3, h4,
        Function.update_apply]
      simp [hd2, h0, h1, h2, h3, h4]
      omega
    · have hmin' : min j (X/D) = X/D := by omega
      rw [hmin'] at h3 h2 hmD
      have hc : decide (D < X - D * (X/D) + 1) = false := by
        simp only [decide_eq_false_iff_not]; omega
      simp only [smOk, osx3DivBody, Sm.ok, Sm.step, slRok, slEv, Cn.ok, Cn.b, h0, h1, h2, h3, h4,
        Function.update_apply]
      have hnd : ¬ D ≤ X - D * (X/D) := by omega
      simp [hnd, h0, h1, h2, h3, h4]
      omega
  · have hj := hit X le_rfl _ rfl
    obtain ⟨h0, h1, h4, h3, h2, hm, hr⟩ := hj
    simp only [smOk, osx3DivPost, Sm.ok, slRok, and_true, trivial]
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨h0, h1', h4, h3', h2', hm, hr⟩ := hit X le_rfl _ rfl
    simp only [m3fin, smRun, osx3DivPost, Sm.step, slEv, Function.update_apply] at h1 h2 h3
    simp only [ite_true, h3', hm, hr] at h1 h2 h3
    refine ⟨?_, h2, h3⟩
    rw [h1, min_eq_right (by omega)]

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX3Call` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X3: block and call steps for a body with relational calls

The state is a `SlSt` whose `μ` and `r` are the current memory and live set. `osx3_blk` runs a
register-only block (`set`/`cset`), `osx3_call` a call given by an `IMeets` (the result must be a
natural, the memory and live set are the callee's).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The (empty) environment of the register-only blocks. -/
def osx3E : SmEnv := ⟨fun _ _ _ => 0, fun _ _ μ => μ, fun _ _ r => r, fun _ _ => 0⟩

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem osx3_blk (hB : (B : ℤ) ≤ lim.word) (l : List Sm) (s : SlSt) {rest : Stmt} {T : ℕ}
    {Q : State → Set ℤ → Prop} (hok : smOk osx3E lim P d B l s) (hr : (smRun osx3E l s).r = s.r) (hT : smCost osx3E l s ≤ T)
    (h : ∀ r', s.r ⊆ r' → IEnds lim P d rest (smRun osx3E l s).σ r' (T - smCost osx3E l s) Q) :
    IEnds lim P d (smStmt l ;; rest) s.σ s.r T Q := by
  refine IEnds.seq _ (smIEnds osx3E hB l s s.r (Set.Subset.refl _) hok) ?_ hT
  rintro σ' r' ⟨rfl, hr'⟩
  exact h r' (hr ▸ hr')

theorem osx3_call (hB : (B : ℤ) ≤ lim.word) (s : SlSt) (p x : ℕ) (args : List Expr)
    {T' T : ℕ} {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} {rest : Stmt} {Q : State → Set ℤ → Prop}
    (hargs : ∀ e ∈ args, slRok s.ρ B e) (hd : d < lim.depth)
    (vals : List ℤ) (hv : (args.map (slEv s.ρ)).map (fun z : ℕ => (z : ℤ)) = vals)
    (hp : IMeets lim P p (d+1) vals s.μ s.r T' R)
    (hT : (args.map Expr.cost).sum+2+T' ≤ T)
    (h : ∀ ret μ' r', R ret μ' r' → ∃ c : ℕ, ret = (c : ℤ) ∧
      IEnds lim P d rest (⟨Function.update s.ρ x c, μ', r'⟩ : SlSt).σ r'
        (T-((args.map Expr.cost).sum+2+T')) Q) :
    IEnds lim P d (.call p args x ;; rest) s.σ s.r T Q := by
  have hσ : ∀ x, s.σ.loc x = (s.ρ x : ℤ) := fun x => rfl
  refine IEnds.seq _ (IEnds.call (x := x) (args := args)
    (vals := vals) (T' := T') (R := R)
    (Q := fun σ' r' => ∃ ret μ', R ret μ' r' ∧ σ' = ⟨Function.update s.σ.loc x ret, μ'⟩)
    hp (fun e he => (slEsr (r := s.r) hσ hB e (hargs e he)).1) ?_
    (fun e he => (slEsr (r := s.r) hσ hB e (hargs e he)).2.2) hd le_rfl
    (fun ret μ' r' hR => ⟨ret, μ', hR, rfl⟩)) ?_ hT
  · rw [← hv, List.map_map]
    refine List.map_congr_left fun e he => ?_
    simp only [Function.comp]
    exact (slEsr (r := s.r) hσ hB e (hargs e he)).2.1
  · rintro σ' r' ⟨ret, μ', hR, rfl⟩
    obtain ⟨c, rfl, hc⟩ := h ret μ' r' hR
    have e := update_σ_loc s x c
    simp only [SlSt.σ] at hc ⊢
    rw [show (fun y => ((s.ρ y : ℕ) : ℤ)) = s.σ.loc from rfl, e]
    exact hc

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX3Code` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X3: the code of `schild`, the result predicate, the context

Registers of `schild`: `0 n, 1 h, 2 b, 3 par, 4 ws, 5 out, 6 n', 7 |par|, 8 q, 9 d, 10 |cands|,
11 pool addr, 12 |pool|, 13 greedy ws, 14 greedy out, 15 C(q,d), 16 -, 17 X, 18 X/C(q,d),
19 rounds, 20 |greedy|, 21 offset, 22 (copy result)`.
Library: `schild` at `A.schild`, `qdiv` at `+1`, `copy` at `+2`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

def osx3T7 : Stmt := smStmt [.set 0 (v 20)]

def osx3T6 (A : H2Q3OSAddr) : Stmt :=
  smStmt [.set 21 (v 5 -' v 14)] ;; (.call (A.schild+2) [v 14, v 21, v 20, v 3] 22 ;; osx3T7)

def osx3T5 (A : H2Q3OSAddr) : Stmt :=
  smStmt [.set 19 (v 18 +' k 1)] ;;
    (.call A.sgreedy [v 0, v 4, v 10, v 11, v 12, v 19, v 13, v 14] 20 ;; osx3T6 A)

def osx3T4 (A : H2Q3OSAddr) : Stmt :=
  smStmt [.set 17 (v 10 *' (v 6 +' k 1))] ;; (.call (A.schild+1) [v 17, v 15] 18 ;; osx3T5 A)

def osx3T3 (A : H2Q3OSAddr) : Stmt :=
  smStmt [.set 13 (v 11 +' v 12), .set 14 (v 13 +' v 12)] ;;
    (.call A.ssub [v 8, k 0, v 9, v 14] 15 ;; osx3T4 A)

def osx3T2 (A : H2Q3OSAddr) : Stmt :=
  smStmt [.set 11 (v 4 +' v 10)] ;; (.call A.ssub [v 0, v 3, v 8, v 11] 12 ;; osx3T3 A)

def osx3T1 (A : H2Q3OSAddr) : Stmt :=
  smStmt [.set 7 (v 0 -' v 6), .set 8 (v 1 -' v 7), .set 9 (v 2 -' v 7)] ;;
    (.call A.ssub [v 0, v 3, v 9, v 4] 10 ;; osx3T2 A)

def osx3Main (A : H2Q3OSAddr) : Stmt := .call A.ssub [v 0, v 3, k 1, v 4] 6 ;; osx3T1 A

/-- The library of `schild` (entry `0`). -/
def osx3Lib (A : H2Q3OSAddr) : Program := [osx3Main A, osx3Div, h2q3osx1Copy]

/-- The result of `schild`. -/
def osx3R (n h b : ℕ) (par : Finset (Fin n)) (ws out : ℕ) (μ0 : ℕ → ℤ) (r0 : Set ℤ)
    (ret : ℤ) (μ' : ℕ → ℤ) (r' : Set ℤ) : Prop :=
  ret = ((buildMaskChildren (List.finRange n) par h b).length : ℤ) ∧
    SameOn (fun y => (y < ws ∨ ws+h2Q3OSWs n ≤ y) ∧ (y < out ∨ out+(n+2)*2^n ≤ y)) μ0 μ' ∧
    r0 ⊆ r' ∧ oracleLightDenseSpan r' out (buildMaskChildren (List.finRange n) par h b).length ∧
    Seg μ' out (h2Q3OSMasks (buildMaskChildren (List.finRange n) par h b))

/-- The hypotheses of `schild`. -/
structure Osx3Ctx where
  lim : Limits
  d : ℕ
  n : ℕ
  h : ℕ
  b : ℕ
  par : Finset (Fin n)
  ws : ℕ
  out : ℕ
  hpar : par.card ≤ b
  hbh : b ≤ h
  hhn : h ≤ n
  hws : ws + h2Q3OSWs n ≤ out
  hout : out + (n+2)*2^n ≤ lim.space
  hstd : Std lim
  hd : d+4 ≤ lim.depth
  hw : ((16^n : ℕ) : ℤ) ≤ lim.word

namespace Osx3Ctx

variable (C : Osx3Ctx)

/-- The word bound as a natural. -/
def B : ℕ := C.lim.word.toNat

theorem hB : ((C.B : ℕ) : ℤ) ≤ C.lim.word := by
  have := C.hstd.const_le; unfold B; omega

theorem Ws_ge : 16*((C.n+2)*2^C.n) ≤ h2Q3OSWs C.n := by
  unfold h2Q3OSWs
  have : 2^C.n ≤ 4^C.n := Nat.pow_le_pow_left (by norm_num) _
  calc 16*((C.n+2)*2^C.n) = 16*(C.n+2)*2^C.n := by ring
    _ ≤ 16*(C.n+2)*4^C.n := Nat.mul_le_mul_left _ this

theorem space_B : C.lim.space ≤ C.B := by
  have := C.hstd.space_le; have := C.hstd.const_le; unfold B; omega

theorem pow_B : 16^C.n ≤ C.B := by
  have := C.hw; have := C.hstd.const_le; unfold B; omega

theorem const_B : 100 ≤ C.B := by
  have := C.hstd.const_le; unfold B; omega

end Osx3Ctx

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX3Facts` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X3: the derived quantities of `schild` and their bounds
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

namespace Osx3Ctx

variable (C : Osx3Ctx)

def rest : List (Fin C.n) := h2Q3OSRest C.par
def np : ℕ := C.n - C.par.card
def q : ℕ := C.h - C.par.card
def kd : ℕ := C.b - C.par.card
def cn : ℕ := C.np.choose C.kd
def cp : ℕ := C.np.choose C.q
def cqd : ℕ := C.q.choose C.kd
def X : ℕ := C.cn * (C.np + 1)
def R : ℕ := C.X / C.cqd + 1
def cs : List (Finset (Fin C.n)) := maskCandidates C.rest C.kd
def qs : List (Finset (Fin C.n)) := maskCandidates C.rest C.q
def gl : List (Finset (Fin C.n)) := osx3Greedy C.par C.h C.b

theorem rest_len : C.rest.length = C.np := osx3_rest_len C.par

theorem card_le : C.par.card ≤ C.n := C.hpar.trans (C.hbh.trans C.hhn)

theorem k_le_q : C.kd ≤ C.q := by unfold kd q; have := C.hbh; omega
theorem q_le_np : C.q ≤ C.np := by unfold q np; have := C.hhn; omega
theorem np_le : C.np ≤ C.n := Nat.sub_le _ _

theorem cs_len : C.cs.length = C.cn := by unfold cs cn kd; rw [osx3_len, rest_len]
theorem qs_len : C.qs.length = C.cp := by unfold qs cp; rw [osx3_len, rest_len]

theorem qs_nodup : C.qs.Nodup := osx3_nodup _ (osx3_rest_nodup C.par) _

theorem choose_le (m j : ℕ) (h : m ≤ C.n) : m.choose j ≤ 2^C.n :=
  (Nat.choose_le_two_pow m j).trans (Nat.pow_le_pow_right (by norm_num) h)

theorem cn_le : C.cn ≤ 2^C.n := C.choose_le _ _ C.np_le
theorem cp_le : C.cp ≤ 2^C.n := C.choose_le _ _ C.np_le
theorem cqd_le : C.cqd ≤ 2^C.n := C.choose_le _ _ (C.q_le_np.trans C.np_le)
theorem cqd_pos : 0 < C.cqd := Nat.choose_pos C.k_le_q

theorem R_eq : localMaskRounds C.rest.length C.q C.kd = C.R := by
  unfold localMaskRounds R X cn cqd; rw [rest_len]

theorem R_le : C.R ≤ (C.n+2)*2^C.n := by
  rw [← R_eq, rest_len]
  refine (localMaskRounds_le _ _ _).trans ?_
  exact Nat.mul_le_mul (by have := C.np_le; omega) (Nat.pow_le_pow_right (by norm_num) C.np_le)

theorem gl_len_le : C.gl.length ≤ C.R := by
  unfold gl osx3Greedy
  refine (osx3_greedy_len _ _ _).trans ?_
  exact (R_eq C).le

theorem X_le : C.X ≤ (C.n+1)*2^C.n := by
  unfold X
  have := C.np_le
  have h2 := C.cn_le
  calc C.cn * (C.np + 1) ≤ 2^C.n * (C.n + 1) := Nat.mul_le_mul h2 (by omega)
    _ = _ := Nat.mul_comm _ _

theorem X_B : C.X + 2 ≤ C.B := by
  have h1 := C.X_le
  have h2 := C.pow_B
  have h3 := C.const_B
  rcases Nat.eq_zero_or_pos C.n with h | h
  · rw [h] at h1; simp at h1; omega
  · have e1 : C.n + 1 ≤ 2^C.n := Nat.lt_two_pow_self
    have e2 : (C.n+1)*2^C.n ≤ 4^C.n := by
      calc (C.n+1)*2^C.n ≤ 2^C.n*2^C.n := Nat.mul_le_mul_right _ e1
        _ = 4^C.n := by rw [← mul_pow]; norm_num
    have e3 : 4 ≤ 4^C.n := by
      calc 4 = 4^1 := by norm_num
        _ ≤ 4^C.n := Nat.pow_le_pow_right (by norm_num) h
    have e4 : 16^C.n = 4^C.n*4^C.n := by rw [← mul_pow]; norm_num
    nlinarith

theorem pow_pos' : 1 ≤ 2^C.n := Nat.one_le_two_pow

theorem two_B : 2^C.n ≤ C.B := by
  have := C.pow_B
  have : 2^C.n ≤ 16^C.n := Nat.pow_le_pow_left (by norm_num) _
  omega

theorem two2_B : 2*2^C.n ≤ C.B := by
  have h2 := C.pow_B
  have h3 := C.const_B
  rcases Nat.eq_zero_or_pos C.n with h | h
  · rw [h]; simp; omega
  · have : 2*2^C.n ≤ 16^C.n := by
      calc 2*2^C.n ≤ 2^C.n*2^C.n := Nat.mul_le_mul_right _ (by
            calc 2 = 2^1 := by norm_num
              _ ≤ 2^C.n := Nat.pow_le_pow_right (by norm_num) h)
        _ = 4^C.n := by rw [← mul_pow]; norm_num
        _ ≤ 16^C.n := Nat.pow_le_pow_left (by norm_num) _
    omega

theorem gl_eq : C.gl = runGreedyMasks C.cs C.R C.qs.toFinset :=
  congrArg (fun r => runGreedyMasks C.cs r C.qs.toFinset) (R_eq C)

theorem Ws_ge2 : 4*2^C.n + (C.n+2)*2^C.n ≤ h2Q3OSWs C.n := by
  have h1 := C.Ws_ge
  have h2 : 2*2^C.n ≤ (C.n+2)*2^C.n := Nat.mul_le_mul_right _ (by omega)
  have h3 : 1 ≤ 2^C.n := Nat.one_le_two_pow
  nlinarith

theorem q_term : (C.q+1)*2^C.q+1 ≤ (C.n+1)*2^C.n+1 := by
  have h1 : C.q ≤ C.n := C.q_le_np.trans C.np_le
  have : (C.q+1)*2^C.q ≤ (C.n+1)*2^C.n :=
    Nat.mul_le_mul (Nat.succ_le_succ h1) (Nat.pow_le_pow_right (show 0 < 2 by norm_num) h1)
  omega

theorem w_q : ((16^C.q : ℕ) : ℤ) ≤ C.lim.word := by
  have : 16^C.q ≤ 16^C.n :=
    Nat.pow_le_pow_right (show 0 < 16 by norm_num) (C.q_le_np.trans C.np_le)
  exact le_trans (by exact_mod_cast this) C.hw

theorem mask_empty (m : ℕ) : h2Q3Mask (∅ : Finset (Fin m)) = 0 := by simp [h2Q3Mask]

theorem cqd_len : (maskCandidates (h2Q3OSRest (∅ : Finset (Fin C.q))) C.kd).length = C.cqd := by
  have : h2Q3OSRest (∅ : Finset (Fin C.q)) = List.finRange C.q := by simp [h2Q3OSRest]
  rw [this, osx3_len]; simp [cqd]

end Osx3Ctx

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX3Fin` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X3: the last two stages (copy with `+ par`, return)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

namespace Osx3Ctx

variable (C : Osx3Ctx)

/-- The result predicate as a postcondition. -/
def Q (μ0 : ℕ → ℤ) (r0 : Set ℤ) : State → Set ℤ → Prop :=
  fun σ r => osx3R C.n C.h C.b C.par C.ws C.out μ0 r0 (σ.loc 0) σ.mem r

theorem bmc_len : (buildMaskChildren (List.finRange C.n) C.par C.h C.b).length = C.gl.length := by
  rw [osx3_children, List.length_map]; rfl

theorem R_mono {μ0 : ℕ → ℤ} {r0 r r' : Set ℤ} {ret : ℤ} {μ : ℕ → ℤ} (hr : r ⊆ r')
    (h : osx3R C.n C.h C.b C.par C.ws C.out μ0 r0 ret μ r) :
    osx3R C.n C.h C.b C.par C.ws C.out μ0 r0 ret μ r' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, h2, h3.trans hr, fun i hi hl => hr (h4 i hi hl), h5⟩

variable {P : Program} {μ0 : ℕ → ℤ} {r0 : Set ℤ}

theorem t7 (s : SlSt) (hρ : s.ρ 20 = C.gl.length)
    (hR : osx3R C.n C.h C.b C.par C.ws C.out μ0 r0 ((C.gl.length : ℕ) : ℤ) s.μ s.r) {T : ℕ}
    (hT : 5 ≤ T) : IEnds C.lim P C.d osx3T7 s.σ s.r T (C.Q μ0 r0) := by
  have hok : smOk osx3E C.lim P C.d C.B [.set 0 (v 20)] s := by
    simp [smOk, Sm.ok, slRok]
  refine (smIEnds osx3E C.hB [.set 0 (v 20)] s s.r (Set.Subset.refl _) hok).mono
    (by simp [smCost, Sm.cost, Expr.cost]; omega) ?_
  rintro σ' r' ⟨rfl, hr'⟩
  refine C.R_mono (hr'.trans (le_refl _)) ?_
  simpa [Q, smRun, Sm.step, slEv, SlSt.σ, hρ] using hR

theorem t6 (A : H2Q3OSAddr) (hPc : P[A.schild+2]? = some h2q3osx1Copy) (s : SlSt) (og : ℕ)
    (h3 : s.ρ 3 = h2Q3Mask C.par) (h5 : s.ρ 5 = C.out) (h14 : s.ρ 14 = og)
    (h20 : s.ρ 20 = C.gl.length)
    (hM0 : SameOn (fun y => y < C.ws ∨ C.ws + h2Q3OSWs C.n ≤ y) μ0 s.μ) (hr0 : r0 ⊆ s.r)
    (hseg : Seg s.μ og (h2Q3OSMasks C.gl)) (hspan : oracleLightDenseSpan s.r og C.gl.length)
    (hog : C.ws ≤ og) (hog2 : og + C.R ≤ C.ws + h2Q3OSWs C.n) {T : ℕ} (hT : 50 + 22*C.gl.length ≤ T) :
    IEnds C.lim P C.d (osx3T6 A) s.σ s.r T (C.Q μ0 r0) := by
  have hgl := C.gl_len_le
  have hRle := C.R_le
  have hws := C.hws
  have hout := C.hout
  have hspB := C.space_B
  have hmasks : ∀ i (hi : i < C.gl.length), s.μ (og+i) = ((h2Q3Mask C.gl[i] : ℕ) : ℤ) := by
    intro i hi
    have := hseg i (by simpa [h2Q3OSMasks] using hi)
    simpa [h2Q3OSMasks] using this
  have hlt : ∀ i (hi : i < C.gl.length), h2Q3Mask C.gl[i] < 2^C.n := fun i hi => h2q3s2a_mask_lt _
  have hpar := h2q3s2a_mask_lt C.par
  refine osx3_blk C.hB [.set 21 (v 5 -' v 14)] s (by
      simp [smOk, Sm.ok, slRok, slEv, h5, h14]; omega) (by simp [smRun, Sm.step]) (by
      simp [smCost, Sm.cost, Expr.cost]; omega) ?_
  intro r1 hr1
  have hsc : smCost osx3E [.set 21 (v 5 -' v 14)] s ≤ 10 := by
    simp [smCost, Sm.cost, Expr.cost]
  set s1 : SlSt := smRun osx3E [.set 21 (v 5 -' v 14)] s with hs1
  have e3 : s1.ρ 3 = s.ρ 3 := by simp [hs1, smRun, Sm.step]
  have e14 : s1.ρ 14 = og := by simp [hs1, smRun, Sm.step, h14]
  have e20 : s1.ρ 20 = s.ρ 20 := by simp [hs1, smRun, Sm.step]
  have e21 : s1.ρ 21 = C.out - og := by simp [hs1, smRun, Sm.step, slEv, h5, h14]
  have eμ : s1.μ = s.μ := by simp [hs1, smRun, Sm.step]
  have hcp := h2q3osx1_copy_imeets (d := C.d+1) (lim := C.lim) (P := P) osx3E C.hB hPc og (C.out - og)
    C.gl.length (h2Q3Mask C.par) (by omega) s.μ r1 (by omega) C.space_B
    (fun i hi => by rw [hmasks i hi]; positivity)
    (fun i hi => by
      rw [hmasks i hi]; simp only [Int.toNat_natCast]
      have := hlt i hi; have := C.two2_B; omega)
    (fun z hz => by
      simp only [m3cells, Set.mem_ofPred_eq] at hz
      have h1 := hspan (z - og) (by omega) (by omega)
      have e : (og : ℤ) + (z - og) = z := by ring
      rw [e] at h1
      exact hr1 h1)
    (by have := C.space_B; have := C.hB; omega)
  have hσ : s1.σ = (⟨s1.ρ, s.μ, r1⟩ : SlSt).σ := by simp [SlSt.σ, eμ]
  rw [hσ]
  refine osx3_call C.hB (⟨s1.ρ, s.μ, r1⟩ : SlSt) (A.schild+2) 22 [v 14, v 21, v 20, v 3]
    (by simp [slRok]) (by have := C.hd; omega) [(og : ℤ), ((C.out - og : ℕ) : ℤ),
      ((C.gl.length : ℕ) : ℤ), ((h2Q3Mask C.par : ℕ) : ℤ)]
    (by simp [slEv, e3, e14, e20, e21, h3, h20]) hcp (by simp [Expr.cost]; omega) ?_
  rintro ret μ' r' ⟨rfl, rfl, hr0', hcell⟩
  refine ⟨og, rfl, ?_⟩
  refine C.t7 (P := P) (μ0 := μ0) (r0 := r0)
    (⟨Function.update s1.ρ 22 og, h2q3osx1CopyMem s.μ og (C.out - og) C.gl.length
      (h2Q3Mask C.par), r'⟩ : SlSt) (by simp [e20, h20]) ?_ (by simp [Expr.cost]; omega)
  have hre : og + (C.out - og) = C.out := by omega
  have hmem : ∀ i (hi : i < C.gl.length), h2q3osx1CopyMem s.μ og (C.out - og) C.gl.length
      (h2Q3Mask C.par) (C.out + i) = ((h2Q3Mask C.gl[i] + h2Q3Mask C.par : ℕ) : ℤ) := by
    intro i hi
    simp only [h2q3osx1CopyMem]
    rw [if_pos (And.intro (by omega) (by omega))]
    have e : C.out + i - (C.out - og) = og + i := by omega
    rw [e, hmasks i hi]
    simp
  refine ⟨by simp [C.bmc_len], ?_, hr0.trans (hr1.trans hr0'), ?_, ?_⟩
  · rintro y ⟨hy1, hy2⟩
    simp only [h2q3osx1CopyMem]
    rw [if_neg (by omega)]
    exact hM0 y hy1
  · intro i hi0 hi
    simp only [C.bmc_len] at hi
    have := hcell (show ((C.out : ℤ) + i) ∈ m3cells (og + (C.out - og)) C.gl.length from by
      simp only [m3cells, Set.mem_ofPred_eq]; rw [hre]; push_cast at hi ⊢; omega)
    simpa using this
  · intro i hi
    have hi' : i < C.gl.length := by simpa [h2Q3OSMasks, C.bmc_len] using hi
    show h2q3osx1CopyMem s.μ og (C.out - og) C.gl.length (h2Q3Mask C.par) (C.out + i) = _
    rw [hmem i hi']
    simp only [osx3_children, h2Q3OSMasks, List.getElem_map]
    have hd : Disjoint C.par C.gl[i] := osx3_greedy_disj C.par C.h C.b C.gl[i] (List.getElem_mem hi')
    show (((h2Q3Mask C.gl[i] + h2Q3Mask C.par : ℕ)) : ℤ) = ((h2Q3Mask (C.par ∪ C.gl[i]) : ℕ) : ℤ)
    rw [osx3_mask_union C.par _ hd, Nat.add_comm]

end Osx3Ctx

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX3Mid` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X3: the greedy call stage
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

namespace Osx3Ctx

variable (C : Osx3Ctx)

/-- The memory facts once the candidates and the pool are written. -/
def G (μ0 : ℕ → ℤ) (r0 : Set ℤ) (μ : ℕ → ℤ) (r : Set ℤ) : Prop :=
  SameOn (fun y => y < C.ws ∨ C.ws + h2Q3OSWs C.n ≤ y) μ0 μ ∧ r0 ⊆ r ∧
    Seg μ C.ws (h2Q3OSMasks C.cs) ∧ Seg μ (C.ws + C.cn) (h2Q3OSMasks C.qs) ∧
    oracleLightDenseSpan r C.ws C.cn ∧ oracleLightDenseSpan r (C.ws + C.cn) C.cp

variable {P : Program} {μ0 : ℕ → ℤ} {r0 : Set ℤ}

theorem t5 {c2 : ℕ} (A : H2Q3OSAddr) (hG : H2Q3OSGreedySpec c2 A P)
    (hPc : P[A.schild+2]? = some h2q3osx1Copy) (s : SlSt)
    (h0 : s.ρ 0 = C.n) (h3 : s.ρ 3 = h2Q3Mask C.par) (h4 : s.ρ 4 = C.ws) (h5 : s.ρ 5 = C.out)
    (h10 : s.ρ 10 = C.cn) (h11 : s.ρ 11 = C.ws + C.cn) (h12 : s.ρ 12 = C.cp)
    (h13 : s.ρ 13 = C.ws + C.cn + C.cp) (h14 : s.ρ 14 = C.ws + C.cn + C.cp + C.cp)
    (h18 : s.ρ 18 = C.X / C.cqd) (hM : C.G μ0 r0 s.μ s.r) {T : ℕ}
    (hT : 200 + c2*((C.n+1)*(C.R+1)*(C.cn+1)*(C.cp+1)) + 22*C.R ≤ T) :
    IEnds C.lim P C.d (osx3T5 A) s.σ s.r T (C.Q μ0 r0) := by
  obtain ⟨hM0, hr0, hs1, hs2, hsp1, hsp2⟩ := hM
  have hcn := C.cn_le
  have hcp := C.cp_le
  have hRle := C.R_le
  have hgl := C.gl_len_le
  have hWs := C.Ws_ge2
  have hws := C.hws
  have hout := C.hout
  have hspB := C.space_B
  have hXB := C.X_B
  have hdiv : C.X / C.cqd ≤ C.X := Nat.div_le_self _ _
  refine osx3_blk C.hB [.set 19 (v 18 +' k 1)] s (by
      simp [smOk, Sm.ok, slRok, slEv, h18]; omega) (by simp [smRun, Sm.step]) (by
      simp [smCost, Sm.cost, Expr.cost]; omega) ?_
  intro r1 hr1
  have hsc : smCost osx3E [.set 19 (v 18 +' k 1)] s ≤ 10 := by
    simp [smCost, Sm.cost, Expr.cost]
  set s1 : SlSt := smRun osx3E [.set 19 (v 18 +' k 1)] s with hs1'
  have e19 : s1.ρ 19 = C.R := by simp [hs1', smRun, Sm.step, slEv, h18, Osx3Ctx.R]
  have ek : ∀ i, i ≠ 19 → s1.ρ i = s.ρ i := by
    intro i hi; simp [hs1', smRun, Sm.step, Function.update_apply, hi]
  have eμ : s1.μ = s.μ := by simp [hs1', smRun, Sm.step]
  have hσ : s1.σ = (⟨s1.ρ, s.μ, r1⟩ : SlSt).σ := by simp [SlSt.σ, eμ]
  rw [hσ]
  have hg := hG C.lim (C.d+1) C.n C.R C.cs C.qs s.μ r1 C.ws (C.ws + C.cn) (C.ws + C.cn + C.cp)
    (C.ws + C.cn + C.cp + C.cp) C.qs_nodup hs1 hs2
    (by rw [C.cs_len]; exact hr1.trans (le_refl _) |> fun _ => fun i hi hl => hr1 (hsp1 i hi (by simpa using hl)))
    (by rw [C.qs_len]; exact fun i hi hl => hr1 (hsp2 i hi (by simpa using hl)))
    (by rw [C.cs_len] <;> omega) (by rw [C.qs_len] <;> omega) (by rw [C.qs_len] <;> omega)
    (by omega) C.hstd (by have := C.hd; omega) C.hw
  simp only [C.cs_len, C.qs_len, ← C.gl_eq] at hg
  refine osx3_call C.hB (⟨s1.ρ, s.μ, r1⟩ : SlSt) A.sgreedy 20 [v 0, v 4, v 10, v 11, v 12, v 19, v 13, v 14]
    (by simp [slRok]) (by have := C.hd; omega)
    [(C.n : ℤ), (C.ws : ℤ), (C.cn : ℤ), ((C.ws + C.cn : ℕ) : ℤ), (C.cp : ℤ), (C.R : ℤ),
      ((C.ws + C.cn + C.cp : ℕ) : ℤ), ((C.ws + C.cn + C.cp + C.cp : ℕ) : ℤ)]
    (by simp [slEv, ek, e19, h0, h4, h10, h11, h12, h13, h14]) hg (by simp [Expr.cost]; omega) ?_
  rintro ret μ' r' ⟨rfl, hsame, hr1', hspan, hseg⟩
  refine ⟨C.gl.length, rfl, ?_⟩
  refine C.t6 (P := P) (μ0 := μ0) (r0 := r0) A hPc
    (⟨Function.update s1.ρ 20 C.gl.length, μ', r'⟩ : SlSt) (C.ws + C.cn + C.cp + C.cp)
    (by simp [ek, h3]) (by simp [ek, h5]) (by simp [ek, h14]) (by simp) ?_ (hr0.trans (hr1.trans hr1'))
    hseg hspan (by omega) (by omega) (by simp [Expr.cost]; omega)
  intro y hy
  exact (hsame y (by omega)).trans (hM0 y hy)

theorem t4 {c2 : ℕ} (A : H2Q3OSAddr) (hG : H2Q3OSGreedySpec c2 A P)
    (hPc : P[A.schild+2]? = some h2q3osx1Copy) (hPd : P[A.schild+1]? = some osx3Div) (s : SlSt)
    (h0 : s.ρ 0 = C.n) (h3 : s.ρ 3 = h2Q3Mask C.par) (h4 : s.ρ 4 = C.ws) (h5 : s.ρ 5 = C.out)
    (h6 : s.ρ 6 = C.np) (h10 : s.ρ 10 = C.cn) (h11 : s.ρ 11 = C.ws + C.cn) (h12 : s.ρ 12 = C.cp)
    (h13 : s.ρ 13 = C.ws + C.cn + C.cp) (h14 : s.ρ 14 = C.ws + C.cn + C.cp + C.cp)
    (h15 : s.ρ 15 = C.cqd) (hM : C.G μ0 r0 s.μ s.r) {T : ℕ}
    (hT : 400 + (28*C.X+12) + c2*((C.n+1)*(C.R+1)*(C.cn+1)*(C.cp+1)) + 22*C.R ≤ T) :
    IEnds C.lim P C.d (osx3T4 A) s.σ s.r T (C.Q μ0 r0) := by
  have hXB := C.X_B
  have hnp := C.np_le
  have hB1 := C.const_B
  have hpos := C.cqd_pos
  have hcqd := C.cqd_le
  have h2B := C.two_B
  have hXn : C.X = s.ρ 10 * (s.ρ 6 + 1) := by rw [h10, h6]; rfl
  have hnB : C.n + 1 ≤ C.B := by
    have : C.n < 2^C.n := Nat.lt_two_pow_self
    omega
  refine osx3_blk C.hB [.set 17 (v 10 *' (v 6 +' k 1))] s (by
      simp [smOk, Sm.ok, slRok, slEv, h10, h6]; refine ⟨by omega, ?_⟩; exact (show C.X ≤ C.B by omega))
      (by simp [smRun, Sm.step]) (by simp [smCost, Sm.cost, Expr.cost]; omega) ?_
  intro r1 hr1
  have hsc : smCost osx3E [.set 17 (v 10 *' (v 6 +' k 1))] s ≤ 20 := by
    simp [smCost, Sm.cost, Expr.cost]
  set s1 : SlSt := smRun osx3E [.set 17 (v 10 *' (v 6 +' k 1))] s with hs1'
  have e17 : s1.ρ 17 = C.X := by simp [hs1', smRun, Sm.step, slEv, h6, h10, Osx3Ctx.X]
  have ek : ∀ i, i ≠ 17 → s1.ρ i = s.ρ i := by
    intro i hi; simp [hs1', smRun, Sm.step, Function.update_apply, hi]
  have eμ : s1.μ = s.μ := by simp [hs1', smRun, Sm.step]
  have hσ : s1.σ = (⟨s1.ρ, s.μ, r1⟩ : SlSt).σ := by simp [SlSt.σ, eμ]
  rw [hσ]
  have hdv := osx3_div_imeets (d := C.d+1) (lim := C.lim) (P := P) osx3E C.hB hPd C.X C.cqd hpos
    (hcqd.trans C.two_B) hXB s.μ r1 (by have := C.hB; omega)
  refine osx3_call C.hB (⟨s1.ρ, s.μ, r1⟩ : SlSt) (A.schild+1) 18 [v 17, v 15]
    (by simp [slRok]) (by have := C.hd; omega) [(C.X : ℤ), (C.cqd : ℤ)]
    (by simp [slEv, ek, e17, h15]) hdv (by simp [Expr.cost]; omega) ?_
  rintro ret μ' r' ⟨rfl, rfl, hr1'⟩
  refine ⟨_, rfl, ?_⟩
  refine C.t5 (P := P) (μ0 := μ0) (r0 := r0) A hG hPc
    (⟨Function.update s1.ρ 18 (C.X / C.cqd), s.μ, r'⟩ : SlSt) (by simp [ek, h0]) (by simp [ek, h3])
    (by simp [ek, h4]) (by simp [ek, h5]) (by simp [ek, h10]) (by simp [ek, h11]) (by simp [ek, h12])
    (by simp [ek, h13]) (by simp [ek, h14]) (by simp) ?_ (by simp [Expr.cost]; omega)
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hM
  exact ⟨a1, a2.trans (hr1.trans hr1'), a3, a4, fun i hi hl => hr1' (hr1 (a5 i hi hl)),
    fun i hi hl => hr1' (hr1 (a6 i hi hl))⟩

end Osx3Ctx

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX3Top` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X3: the `C(q, d)` call stage and the first three calls
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

namespace Osx3Ctx

variable (C : Osx3Ctx) {P : Program} {μ0 : ℕ → ℤ} {r0 : Set ℤ}

theorem t3 {c1 c2 : ℕ} (A : H2Q3OSAddr) (hS : H2Q3OSSubSpec c1 A P)
    (hG : H2Q3OSGreedySpec c2 A P)
    (hPc : P[A.schild+2]? = some h2q3osx1Copy) (hPd : P[A.schild+1]? = some osx3Div) (s : SlSt)
    (h0 : s.ρ 0 = C.n) (h3 : s.ρ 3 = h2Q3Mask C.par) (h4 : s.ρ 4 = C.ws) (h5 : s.ρ 5 = C.out)
    (h6 : s.ρ 6 = C.np) (h8 : s.ρ 8 = C.q) (h9 : s.ρ 9 = C.kd) (h10 : s.ρ 10 = C.cn)
    (h11 : s.ρ 11 = C.ws + C.cn) (h12 : s.ρ 12 = C.cp) (hM : C.G μ0 r0 s.μ s.r) {T : ℕ}
    (hT : 500 + c1*((C.n+1)*2^C.n+1) + (28*C.X+12) +
      c2*((C.n+1)*(C.R+1)*(C.cn+1)*(C.cp+1)) + 22*C.R ≤ T) :
    IEnds C.lim P C.d (osx3T3 A) s.σ s.r T (C.Q μ0 r0) := by
  have hcn := C.cn_le
  have hcp := C.cp_le
  have hWs := C.Ws_ge2
  have hws := C.hws
  have hout := C.hout
  have hspB := C.space_B
  have h2B := C.two_B
  have hqt := C.q_term
  have hqn : C.q ≤ C.n := C.q_le_np.trans C.np_le
  have h2q : 2^C.q ≤ 2^C.n := Nat.pow_le_pow_right (by norm_num) hqn
  have hmono : c1*((C.q+1)*2^C.q+1) ≤ c1*((C.n+1)*2^C.n+1) := Nat.mul_le_mul_left _ hqt
  refine osx3_blk C.hB [.set 13 (v 11 +' v 12), .set 14 (v 13 +' v 12)] s (by
      simp [smOk, Sm.ok, slRok, slEv, smRun, Sm.step, h11, h12]; omega)
      (by simp [smRun, Sm.step]) (by simp [smCost, Sm.cost, Expr.cost]; omega) ?_
  intro r1 hr1
  have hsc : smCost osx3E [.set 13 (v 11 +' v 12), .set 14 (v 13 +' v 12)] s ≤ 40 := by
    simp [smCost, Sm.cost, Expr.cost, smRun, Sm.step]
  set s1 : SlSt := smRun osx3E [.set 13 (v 11 +' v 12), .set 14 (v 13 +' v 12)] s with hs1'
  have e13 : s1.ρ 13 = C.ws + C.cn + C.cp := by
    simp [hs1', smRun, Sm.step, slEv, h11, h12]
  have e14 : s1.ρ 14 = C.ws + C.cn + C.cp + C.cp := by
    simp [hs1', smRun, Sm.step, slEv, h11, h12]
  have ek : ∀ i, i ≠ 13 → i ≠ 14 → s1.ρ i = s.ρ i := by
    intro i hi hi'; simp [hs1', smRun, Sm.step, Function.update_apply, hi, hi']
  have eμ : s1.μ = s.μ := by simp [hs1', smRun, Sm.step]
  have hσ : s1.σ = (⟨s1.ρ, s.μ, r1⟩ : SlSt).σ := by simp [SlSt.σ, eμ]
  rw [hσ]
  have hsub := hS C.lim (C.d+1) C.q C.kd (∅ : Finset (Fin C.q)) s.μ r1 (C.ws + C.cn + C.cp + C.cp)
    (by omega) C.hstd (by have := C.hd; omega) C.w_q
  rw [Osx3Ctx.mask_empty] at hsub
  refine osx3_call C.hB (⟨s1.ρ, s.μ, r1⟩ : SlSt) A.ssub 15 [v 8, k 0, v 9, v 14]
    (by simp [slRok]) (by have := C.hd; omega) [(C.q : ℤ), ((0 : ℕ) : ℤ), (C.kd : ℤ),
      ((C.ws + C.cn + C.cp + C.cp : ℕ) : ℤ)]
    (by simp [slEv, ek, e14, h8, h9]) hsub (by simp [Expr.cost]; omega) ?_
  rintro ret μ' r' ⟨hret, hsame, hr1', -, -⟩
  rw [C.cqd_len] at hret
  refine ⟨_, hret, ?_⟩
  refine C.t4 (P := P) (μ0 := μ0) (r0 := r0) A hG hPc hPd
    (⟨Function.update s1.ρ 15 C.cqd, μ', r'⟩ : SlSt) (by simp [ek, h0]) (by simp [ek, h3])
    (by simp [ek, h4]) (by simp [ek, h5]) (by simp [ek, h6]) (by simp [ek, h10]) (by simp [ek, h11])
    (by simp [ek, h12]) (by simp [e13]) (by simp [e14]) (by simp) ?_ (by simp [Expr.cost]; omega)
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hM
  have hlt : ∀ y, y < C.ws + C.cn + C.cp + C.cp → μ' y = s.μ y := fun y hy =>
    hsame y (Or.inl hy)
  refine ⟨fun y hy => (hsame y (by omega)).trans (a1 y hy), a2.trans (hr1.trans hr1'),
    fun i hi => ?_, fun i hi => ?_, fun i hi hl => hr1' (hr1 (a5 i hi hl)),
    fun i hi hl => hr1' (hr1 (a6 i hi hl))⟩
  · have := a3 i hi
    simp only [h2Q3OSMasks, List.length_map, C.cs_len] at hi
    show μ' (C.ws + i) = _
    rw [hlt _ (by omega)]; exact this
  · have := a4 i hi
    simp only [h2Q3OSMasks, List.length_map, C.qs_len] at hi
    show μ' (C.ws + C.cn + i) = _
    rw [hlt _ (by omega)]; exact this

/-- The memory facts once the candidates are written. -/
def G2 (μ0 : ℕ → ℤ) (r0 : Set ℤ) (μ : ℕ → ℤ) (r : Set ℤ) : Prop :=
  SameOn (fun y => y < C.ws ∨ C.ws + h2Q3OSWs C.n ≤ y) μ0 μ ∧ r0 ⊆ r ∧
    Seg μ C.ws (h2Q3OSMasks C.cs) ∧ oracleLightDenseSpan r C.ws C.cn

theorem t2 {c1 c2 : ℕ} (A : H2Q3OSAddr) (hS : H2Q3OSSubSpec c1 A P)
    (hG : H2Q3OSGreedySpec c2 A P)
    (hPc : P[A.schild+2]? = some h2q3osx1Copy) (hPd : P[A.schild+1]? = some osx3Div) (s : SlSt)
    (h0 : s.ρ 0 = C.n) (h3 : s.ρ 3 = h2Q3Mask C.par) (h4 : s.ρ 4 = C.ws) (h5 : s.ρ 5 = C.out)
    (h6 : s.ρ 6 = C.np) (h8 : s.ρ 8 = C.q) (h9 : s.ρ 9 = C.kd) (h10 : s.ρ 10 = C.cn)
    (hM : C.G2 μ0 r0 s.μ s.r) {T : ℕ}
    (hT : 600 + c1*((C.n+1)*2^C.n+1) + c1*((C.n+1)*2^C.n+1) + (28*C.X+12) +
      c2*((C.n+1)*(C.R+1)*(C.cn+1)*(C.cp+1)) + 22*C.R ≤ T) :
    IEnds C.lim P C.d (osx3T2 A) s.σ s.r T (C.Q μ0 r0) := by
  have hcn := C.cn_le
  have hcp := C.cp_le
  have hWs := C.Ws_ge2
  have hws := C.hws
  have hout := C.hout
  have hspB := C.space_B
  have h2B := C.two_B
  refine osx3_blk C.hB [.set 11 (v 4 +' v 10)] s (by
      simp [smOk, Sm.ok, slRok, slEv, smRun, Sm.step, h4, h10]; omega)
      (by simp [smRun, Sm.step]) (by simp [smCost, Sm.cost, Expr.cost]; omega) ?_
  intro r1 hr1
  have hsc : smCost osx3E [.set 11 (v 4 +' v 10)] s ≤ 20 := by
    simp [smCost, Sm.cost, Expr.cost, smRun, Sm.step]
  set s1 : SlSt := smRun osx3E [.set 11 (v 4 +' v 10)] s with hs1'
  have e11 : s1.ρ 11 = C.ws + C.cn := by simp [hs1', smRun, Sm.step, slEv, h4, h10]
  have ek : ∀ i, i ≠ 11 → s1.ρ i = s.ρ i := by
    intro i hi; simp [hs1', smRun, Sm.step, Function.update_apply, hi]
  have eμ : s1.μ = s.μ := by simp [hs1', smRun, Sm.step]
  have hσ : s1.σ = (⟨s1.ρ, s.μ, r1⟩ : SlSt).σ := by simp [SlSt.σ, eμ]
  rw [hσ]
  have hsub := hS C.lim (C.d+1) C.n C.q C.par s.μ r1 (C.ws + C.cn) (by omega) C.hstd
    (by have := C.hd; omega) C.hw
  refine osx3_call C.hB (⟨s1.ρ, s.μ, r1⟩ : SlSt) A.ssub 12 [v 0, v 3, v 8, v 11]
    (by simp [slRok]) (by have := C.hd; omega) [(C.n : ℤ), ((h2Q3Mask C.par : ℕ) : ℤ), (C.q : ℤ),
      ((C.ws + C.cn : ℕ) : ℤ)]
    (by simp [slEv, ek, e11, h0, h3, h8]) hsub (by simp [Expr.cost]; omega) ?_
  rintro ret μ' r' ⟨hret, hsame, hr1', hspan, hseg⟩
  have hret' : ret = ((C.cp : ℕ) : ℤ) := by rw [hret, ← C.qs_len]; rfl
  refine ⟨_, hret', ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := hM
  refine C.t3 (P := P) (μ0 := μ0) (r0 := r0) A hS hG hPc hPd
    (⟨Function.update s1.ρ 12 C.cp, μ', r'⟩ : SlSt) (by simp [ek, h0]) (by simp [ek, h3])
    (by simp [ek, h4]) (by simp [ek, h5]) (by simp [ek, h6]) (by simp [ek, h8]) (by simp [ek, h9])
    (by simp [ek, h10]) (by simp [e11]) (by simp) ?_ (by simp [Expr.cost]; omega)
  refine ⟨fun y hy => (hsame y (by omega)).trans (a1 y hy), a2.trans (hr1.trans hr1'),
    fun i hi => ?_, hseg, fun i hi hl => hr1' (hr1 (a4 i hi hl)),
    by have hl : (maskCandidates (h2Q3OSRest C.par) C.q).length = C.cp := C.qs_len
       rw [hl] at hspan; exact hspan⟩
  · have := a3 i hi
    simp only [h2Q3OSMasks, List.length_map, C.cs_len] at hi
    show μ' (C.ws + i) = _
    rw [hsame _ (Or.inl (by omega))]; exact this

end Osx3Ctx

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX3Main` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X3: the first two calls and the body as an `IEnds`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

namespace Osx3Ctx

variable (C : Osx3Ctx) {P : Program} {μ0 : ℕ → ℤ} {r0 : Set ℤ}

theorem t1 {c1 c2 : ℕ} (A : H2Q3OSAddr) (hS : H2Q3OSSubSpec c1 A P)
    (hG : H2Q3OSGreedySpec c2 A P)
    (hPc : P[A.schild+2]? = some h2q3osx1Copy) (hPd : P[A.schild+1]? = some osx3Div) (s : SlSt)
    (h0 : s.ρ 0 = C.n) (h1 : s.ρ 1 = C.h) (h2 : s.ρ 2 = C.b) (h3 : s.ρ 3 = h2Q3Mask C.par)
    (h4 : s.ρ 4 = C.ws) (h5 : s.ρ 5 = C.out) (h6 : s.ρ 6 = C.np)
    (hM : SameOn (fun y => y < C.ws ∨ C.ws + h2Q3OSWs C.n ≤ y) μ0 s.μ ∧ r0 ⊆ s.r) {T : ℕ}
    (hT : 700 + c1*((C.n+1)*2^C.n+1) + c1*((C.n+1)*2^C.n+1) + c1*((C.n+1)*2^C.n+1) +
      (28*C.X+12) + c2*((C.n+1)*(C.R+1)*(C.cn+1)*(C.cp+1)) + 22*C.R ≤ T) :
    IEnds C.lim P C.d (osx3T1 A) s.σ s.r T (C.Q μ0 r0) := by
  have hWs := C.Ws_ge2
  have hws := C.hws
  have hout := C.hout
  have hspB := C.space_B
  have h2B := C.two_B
  have hnp := C.np_le
  have hcard := C.card_le
  have hbh := C.hbh
  have hpar := C.hpar
  have hhn := C.hhn
  have hnB : C.n < 2^C.n := Nat.lt_two_pow_self
  have e7 : C.n - C.np = C.par.card := by unfold np; omega
  refine osx3_blk C.hB [.set 7 (v 0 -' v 6), .set 8 (v 1 -' v 7), .set 9 (v 2 -' v 7)] s (by
      simp [smOk, Sm.ok, slRok, slEv, smRun, Sm.step, h0, h1, h2, h6, e7]; omega)
      (by simp [smRun, Sm.step]) (by simp [smCost, Sm.cost, Expr.cost]; omega) ?_
  intro r1 hr1
  have hsc : smCost osx3E [.set 7 (v 0 -' v 6), .set 8 (v 1 -' v 7), .set 9 (v 2 -' v 7)] s ≤ 60 := by
    simp [smCost, Sm.cost, Expr.cost, smRun, Sm.step]
  set s1 : SlSt := smRun osx3E [.set 7 (v 0 -' v 6), .set 8 (v 1 -' v 7), .set 9 (v 2 -' v 7)] s
    with hs1'
  have e8 : s1.ρ 8 = C.q := by
    simp [hs1', smRun, Sm.step, slEv, h0, h1, h6, e7, Osx3Ctx.q]
  have e9 : s1.ρ 9 = C.kd := by
    simp [hs1', smRun, Sm.step, slEv, h0, h2, h6, e7, Osx3Ctx.kd]
  have ek : ∀ i, i ≠ 7 → i ≠ 8 → i ≠ 9 → s1.ρ i = s.ρ i := by
    intro i hi hi' hi''; simp [hs1', smRun, Sm.step, Function.update_apply, hi, hi', hi'']
  have eμ : s1.μ = s.μ := by simp [hs1', smRun, Sm.step]
  have hσ : s1.σ = (⟨s1.ρ, s.μ, r1⟩ : SlSt).σ := by simp [SlSt.σ, eμ]
  rw [hσ]
  have hsub := hS C.lim (C.d+1) C.n C.kd C.par s.μ r1 C.ws (by omega) C.hstd
    (by have := C.hd; omega) C.hw
  refine osx3_call C.hB (⟨s1.ρ, s.μ, r1⟩ : SlSt) A.ssub 10 [v 0, v 3, v 9, v 4]
    (by simp [slRok]) (by have := C.hd; omega) [(C.n : ℤ), ((h2Q3Mask C.par : ℕ) : ℤ), (C.kd : ℤ),
      (C.ws : ℤ)]
    (by simp [slEv, ek, e9, h0, h3, h4]) hsub (by simp [Expr.cost]; omega) ?_
  rintro ret μ' r' ⟨hret, hsame, hr1', hspan, hseg⟩
  have hret' : ret = ((C.cn : ℕ) : ℤ) := by rw [hret, ← C.cs_len]; rfl
  refine ⟨_, hret', ?_⟩
  obtain ⟨a1, a2⟩ := hM
  refine C.t2 (P := P) (μ0 := μ0) (r0 := r0) A hS hG hPc hPd
    (⟨Function.update s1.ρ 10 C.cn, μ', r'⟩ : SlSt) (by simp [ek, h0]) (by simp [ek, h3])
    (by simp [ek, h4]) (by simp [ek, h5]) (by simp [ek, h6]) (by simp [e8]) (by simp [e9]) (by simp)
    ?_ (by simp [Expr.cost]; omega)
  refine ⟨fun y hy => (hsame y (by omega)).trans (a1 y hy), a2.trans (hr1.trans hr1'), hseg, ?_⟩
  have hl : (maskCandidates (h2Q3OSRest C.par) C.kd).length = C.cn := C.cs_len
  rw [hl] at hspan; exact hspan

theorem t0 {c1 c2 : ℕ} (A : H2Q3OSAddr) (hS : H2Q3OSSubSpec c1 A P)
    (hG : H2Q3OSGreedySpec c2 A P)
    (hPc : P[A.schild+2]? = some h2q3osx1Copy) (hPd : P[A.schild+1]? = some osx3Div) (s : SlSt)
    (h0 : s.ρ 0 = C.n) (h1 : s.ρ 1 = C.h) (h2 : s.ρ 2 = C.b) (h3 : s.ρ 3 = h2Q3Mask C.par)
    (h4 : s.ρ 4 = C.ws) (h5 : s.ρ 5 = C.out) (hM : s.μ = μ0 ∧ s.r = r0) {T : ℕ}
    (hT : 800 + c1*((C.n+1)*2^C.n+1) + c1*((C.n+1)*2^C.n+1) + c1*((C.n+1)*2^C.n+1) +
      c1*((C.n+1)*2^C.n+1) + (28*C.X+12) + c2*((C.n+1)*(C.R+1)*(C.cn+1)*(C.cp+1)) +
      22*C.R ≤ T) :
    IEnds C.lim P C.d (osx3Main A) s.σ s.r T (C.Q μ0 r0) := by
  have hWs := C.Ws_ge2
  have hws := C.hws
  have hout := C.hout
  have hspB := C.space_B
  have h2B := C.two_B
  obtain ⟨hμ, hr⟩ := hM
  have hsub := hS C.lim (C.d+1) C.n 1 C.par s.μ s.r C.ws (by omega) C.hstd
    (by have := C.hd; omega) C.hw
  refine osx3_call C.hB s A.ssub 6 [v 0, v 3, k 1, v 4]
    (by simp [slRok]; have := C.const_B; omega) (by have := C.hd; omega)
    [(C.n : ℤ), ((h2Q3Mask C.par : ℕ) : ℤ), ((1 : ℕ) : ℤ), (C.ws : ℤ)]
    (by simp [slEv, h0, h3, h4]) hsub (by simp [Expr.cost]; omega) ?_
  rintro ret μ' r' ⟨hret, hsame, hr1', hspan, hseg⟩
  have hret' : ret = ((C.np : ℕ) : ℤ) := by
    rw [hret, osx3_len, osx3_rest_len]; simp [np]
  refine ⟨_, hret', ?_⟩
  refine C.t1 (P := P) (μ0 := μ0) (r0 := r0) A hS hG hPc hPd
    (⟨Function.update s.ρ 6 C.np, μ', r'⟩ : SlSt) (by simp [h0]) (by simp [h1]) (by simp [h2])
    (by simp [h3]) (by simp [h4]) (by simp [h5]) (by simp) ?_ (by simp [Expr.cost]; omega)
  refine ⟨fun y hy => ?_, hr ▸ hr1'⟩
  show μ' y = μ0 y
  rw [hsame y (by omega), hμ]
  
end Osx3Ctx

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX3Done` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X3: `h2q3os_x3_schild_done`

The library `[schild, qdiv, copy]` at `A.schild = base`; clock `(c1+c2+60)·ChildW`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem osx3_childW (n : ℕ) : h2Q3OSChildW n = 16*((n+2)*(n+2)*2^n*2^n*2^n) := by
  unfold h2Q3OSChildW
  have : (8:ℕ)^n = 2^n*2^n*2^n := by
    rw [show (8:ℕ) = 2*2*2 by norm_num, mul_pow, mul_pow]
  rw [this]; ring

theorem Osx3Ctx.cost_le (C : Osx3Ctx) (c1 c2 : ℕ) :
    800 + c1*((C.n+1)*2^C.n+1) + c1*((C.n+1)*2^C.n+1) + c1*((C.n+1)*2^C.n+1) +
      c1*((C.n+1)*2^C.n+1) + (28*C.X+12) + c2*((C.n+1)*(C.R+1)*(C.cn+1)*(C.cp+1)) + 22*C.R ≤
      (c1+c2+60)*h2Q3OSChildW C.n := by
  rw [osx3_childW]
  have hE : 1 ≤ 2^C.n := Nat.one_le_two_pow
  have hX := C.X_le
  have hR := C.R_le
  have hcn := C.cn_le
  have hcp := C.cp_le
  generalize 2^C.n = E at *
  generalize C.X = X at *
  generalize C.R = R at *
  generalize C.cn = cn at *
  generalize C.cp = cp at *
  generalize C.n = n at *
  set W := (n+2)*(n+2)*E*E*E with hW
  have hW1 : 1 ≤ W := by
    have : 1 ≤ (n+2)*(n+2)*E*E*E := Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact this
  have hNE : (n+2)*E ≤ W := by
    have h1 : 1 ≤ (n+2)*E*E := Nat.one_le_iff_ne_zero.mpr (by positivity)
    calc (n+2)*E = (n+2)*E*1 := by ring
      _ ≤ (n+2)*E*((n+2)*E*E) := Nat.mul_le_mul_left _ h1
      _ = W := by rw [hW]; ring
  have hS : (n+1)*E+1 ≤ W := by nlinarith
  have hP : (n+1)*(R+1)*(cn+1)*(cp+1) ≤ 8*W := by
    have h1 : R + 1 ≤ 2*((n+2)*E) := by nlinarith
    have h2 : cn + 1 ≤ 2*E := by omega
    have h3 : cp + 1 ≤ 2*E := by omega
    have h4 : n + 1 ≤ n + 2 := by omega
    calc (n+1)*(R+1)*(cn+1)*(cp+1) ≤ (n+2)*(2*((n+2)*E))*(2*E)*(2*E) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h4 h1) h2) h3
      _ = 8*W := by rw [hW]; ring
  have hA : c1*((n+1)*E+1) ≤ c1*W := Nat.mul_le_mul_left _ hS
  have hB : c2*((n+1)*(R+1)*(cn+1)*(cp+1)) ≤ c2*(8*W) := Nat.mul_le_mul_left _ hP
  have hX' : 28*X+12 ≤ 40*W := by nlinarith
  have hR' : 22*R ≤ 22*W := by nlinarith
  nlinarith

theorem h2q3os_x3_schild_done : type_of% @h2q3os_x3_schild := by
  intro c1 c2
  refine ⟨c1+c2+60, ⟨⟨fun A => osx3Lib A, 3, fun A => rfl, fun _ => 0, ?_⟩⟩⟩
  intro A P base hown hinst hneed
  obtain ⟨hS, hG⟩ := hneed
  have hA : A.schild = base := by simpa using hown 0
  have h0 := hinst 0 (by simp [osx3Lib])
  have h1 := hinst 1 (by simp [osx3Lib])
  have h2 := hinst 2 (by simp [osx3Lib])
  have h0' : P[A.schild]? = some (osx3Main A) := by
    rw [hA]; simpa [osx3Lib] using h0
  have h1' : P[A.schild+1]? = some osx3Div := by
    rw [hA]; simpa [osx3Lib] using h1
  have h2' : P[A.schild+2]? = some h2q3osx1Copy := by
    rw [hA]; simpa [osx3Lib] using h2
  intro lim d n h b par μ r ws out hpar hbh hhn hws hout hstd hd hw
  let C : Osx3Ctx := ⟨lim, d, n, h, b, par, ws, out, hpar, hbh, hhn, hws, hout, hstd, hd, hw⟩
  refine IMeets.of_body h0' ?_
  have hm := m3init_σ [n, h, b, h2Q3Mask par, ws, out] μ r
  have hv : (([n, h, b, h2Q3Mask par, ws, out] : List ℕ).map (fun z : ℕ => (z : ℤ))) =
      [(n : ℤ), (h : ℤ), (b : ℤ), (h2Q3Mask par : ℤ), (ws : ℤ), (out : ℤ)] := rfl
  rw [hv] at hm
  rw [← hm]
  refine (C.t0 (P := P) (μ0 := μ) (r0 := r) A hS hG h2' h1' (m3init [n, h, b, h2Q3Mask par, ws, out] μ r)
    rfl rfl rfl rfl rfl rfl ⟨rfl, rfl⟩ (T := (c1+c2+60)*h2Q3OSChildW n) ?_).mono le_rfl ?_
  · exact (C.cost_le c1 c2)
  · exact fun _ _ h => h

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankTabsOrdSeg3` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `ord`: the third segment (the fill loop and the record)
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

theorem ord_c_ok (s0 : SlSt) (S Of Tb Ot tw Pw N : ℕ) (offs pcv val : ℕ → ℕ)
    (hval : ∀ c, (if tw < S - pcv c + 1 then S - pcv c - tw else 0) = val c)
    (hpcS : ∀ m < Pw, pcv m ≤ S)
    (h5 : s0.ρ 5 = S) (h10 : s0.ρ 10 = Of) (h13 : s0.ρ 13 = Tb) (h14 : s0.ρ 14 = Ot)
    (h16 : s0.ρ 16 = tw) (h28 : s0.ρ 28 = 0) (h29 : s0.ρ 29 = 0)
    (hoff : ∀ m ≤ Pw, s0.μ (Of+m) = offs m) (hpc : ∀ m < Pw, s0.μ (Tb+m) = pcv m)
    (hmono : ∀ m < Pw, offs m ≤ offs (m+1)) (h0 : offs 0 = 0) (hP : offs Pw = N)
    (hbd : ∀ m ≤ Pw, offs m ≤ N)
    (hOf : Of+Pw < Ot) (hTb : Tb+Pw ≤ Ot) (hP1 : 0 < Pw)
    (lo : ∀ m ≤ Pw, ((Of+m : ℕ) : ℤ) ∈ s0.r) (lp : ∀ m < Pw, ((Tb+m : ℕ) : ℤ) ∈ s0.r)
    (hsp : Ot+N < lim.space) (hS : S < lim.space) :
    ∀ t < N+Pw, smOk ktE lim P d lim.space ordCBody (smIter ktE ordCBody 20 s0 t) := by
  intro t ht
  obtain ⟨c, jj, g0, g1, g2, g3, g4, ⟨i1, i2, i3, i4, i5, i6⟩, hr, hc⟩ :=
    ord_c_iter ktE s0 S Of Tb Ot tw Pw N offs pcv val hval h5 h10 h13 h14 h16 h28 h29 hoff hpc hmono h0 hP hbd
    hOf hTb hP1 t ht.le
  generalize smIter ktE ordCBody 20 s0 t = s at *
  have hcP : c < Pw := by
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
  have hl1 : ((Of+(c+1) : ℕ) : ℤ) ∈ s.r := hr (lo _ (by omega))
  have hl2 : ((Tb+c : ℕ) : ℤ) ∈ s.r := hr (lp _ hcP)
  have hb1 := hbd (c+1) (by omega)
  have hS1 : jj + 1 ≤ lim.space := by omega
  have hc1 : c + 1 ≤ lim.space := by omega
  have hpcS' := hpcS c hcP
  have hlt2 : jj < offs (c+1) ↔ ¬ offs (c+1) < jj+1 := by omega
  by_cases htw : tw < S - pcv c + 1 <;> by_cases hadv : offs (c+1) < jj+1 <;>
  · simp +decide only [smOk, ordCBody, Sm.ok, Sm.step, slEv, slRok, Cn.ok, Cn.b, Function.update_apply,
      g1, g2, g3, e5, e10, e13, e14, e16, add_assoc, m1, m2, Int.toNat_natCast, ite_true, ite_false,
      if_true, if_false, htw, hadv, hlt2, decide_true, decide_false, decide_eq_true_eq]
    and_intros <;> first | trivial | assumption | omega | exact Int.natCast_nonneg _ |
      (intro h; first | exact h.elim | (and_intros <;> first | trivial | omega))

/-- The record `[R+10, rw, repT, ordT, offT, powT, count, mid, cut, b]` at `R = ordT+count+1`. -/
theorem ord_post {B b rw powT mid cut repT Of N Ot R : ℕ} (sB : SlSt) (hsp : R+10 ≤ lim.space)
    (hBs : lim.space ≤ B) (e0 : sB.ρ 0 = b) (e3 : sB.ρ 3 = rw) (e6 : sB.ρ 6 = powT)
    (e7 : sB.ρ 7 = mid) (e8 : sB.ρ 8 = cut) (e9 : sB.ρ 9 = repT) (e10 : sB.ρ 10 = Of)
    (e11 : sB.ρ 11 = N) (e14 : sB.ρ 14 = Ot) (e27 : sB.ρ 27 = R) (e34 : sB.ρ 34 = R+10) :
    smOk ktE lim P d B ordPostC sB ∧ (smRun ktE ordPostC sB).ρ 0 = R ∧
    (∀ z, (z < R ∨ R+10 ≤ z) → (smRun ktE ordPostC sB).μ z = sB.μ z) ∧
    Seg (smRun ktE ordPostC sB).μ R
      [((R+10 : ℕ) : ℤ), (rw : ℤ), (repT : ℤ), (Ot : ℤ), (Of : ℤ), (powT : ℤ), (N : ℤ), (mid : ℤ),
        (cut : ℤ), (b : ℤ)] ∧
    sB.r ⊆ (smRun ktE ordPostC sB).r ∧
    (∀ i < 10, ((R+i : ℕ) : ℤ) ∈ (smRun ktE ordPostC sB).r) := by
  have hok : smOk ktE lim P d B ordPostC sB := by
    simp +decide only [smOk, ordPostC, Sm.ok, Sm.step, slEv, slRok,
      Function.update_apply, e0, e3, e6, e7, e8, e9, e10, e11, e14, e27, e34, ite_true, ite_false]
    and_intros <;> first | trivial | omega
  have hρ : (smRun ktE ordPostC sB).ρ 0 = R := by
    simp +decide only [smRun, ordPostC, Sm.step, slEv, Function.update_apply, e27, ite_true, ite_false]
  have hr : (smRun ktE ordPostC sB).r = insert ((R+9 : ℕ) : ℤ) (insert ((R+8 : ℕ) : ℤ)
      (insert ((R+7 : ℕ) : ℤ) (insert ((R+6 : ℕ) : ℤ) (insert ((R+5 : ℕ) : ℤ)
      (insert ((R+4 : ℕ) : ℤ) (insert ((R+3 : ℕ) : ℤ) (insert ((R+2 : ℕ) : ℤ)
      (insert ((R+1 : ℕ) : ℤ) (insert (R : ℤ) sB.r))))))))) := by
    simp only [smRun, ordPostC, Sm.step, slEv, e27, Nat.add_zero]
  have hμ : (smRun ktE ordPostC sB).μ = Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update sB.μ R ((R+10 : ℕ) : ℤ)) (R+1) (rw : ℤ)) (R+2) (repT : ℤ))
      (R+3) (Ot : ℤ)) (R+4) (Of : ℤ)) (R+5) (powT : ℤ)) (R+6) (N : ℤ)) (R+7) (mid : ℤ))
      (R+8) (cut : ℤ)) (R+9) (b : ℤ) := by
    simp only [smRun, ordPostC, Sm.step, slEv, e0, e3, e6, e7, e8, e9, e10, e11, e14, e27, e34,
      Nat.add_zero]
  refine ⟨hok, hρ, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rw [hμ]
    simp only [Function.update_apply]
    repeat' rw [if_neg (by omega)]
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    rw [hμ]
    interval_cases i <;> simp [Function.update_apply]
  · rw [hr]
    intro z hz
    simp only [Set.mem_insert_iff]
    right; right; right; right; right; right; right; right; right; right
    exact hz
  · intro i hi
    rw [hr]
    simp only [Set.mem_insert_iff]
    interval_cases i <;> simp

theorem ord_seg3 {b rw powT mid cut repT S Of Tb Ot tw Pw N R : ℕ} {r0 : Set ℤ}
    (hS : Std lim) (s : SlSt) (offs pcv val : ℕ → ℕ) (hr0 : s.r ⊆ r0)
    (hval : ∀ c, (if tw < S - pcv c + 1 then S - pcv c - tw else 0) = val c)
    (hpcS : ∀ m < Pw, pcv m ≤ S)
    (e0 : s.ρ 0 = b) (e3 : s.ρ 3 = rw) (h5 : s.ρ 5 = S) (e6 : s.ρ 6 = powT) (e7 : s.ρ 7 = mid)
    (e8 : s.ρ 8 = cut) (e9 : s.ρ 9 = repT) (h10 : s.ρ 10 = Of) (e11 : s.ρ 11 = N)
    (e12 : s.ρ 12 = Pw) (h13 : s.ρ 13 = Tb) (h14 : s.ρ 14 = Ot) (h16 : s.ρ 16 = tw)
    (h28 : s.ρ 28 = 0) (h29 : s.ρ 29 = 0) (e27 : s.ρ 27 = R) (e34 : s.ρ 34 = R+10)
    (hR : R = Ot+N+1) (hoff : ∀ m ≤ Pw, s.μ (Of+m) = offs m) (hpc : ∀ m < Pw, s.μ (Tb+m) = pcv m)
    (hmono : ∀ m < Pw, offs m ≤ offs (m+1)) (h0 : offs 0 = 0) (hP : offs Pw = N)
    (hbd : ∀ m ≤ Pw, offs m ≤ N) (hOf : Of+Pw < Ot) (hTb : Tb+Pw ≤ Ot) (hP1 : 0 < Pw)
    (lo : ∀ m ≤ Pw, ((Of+m : ℕ) : ℤ) ∈ s.r) (lp : ∀ m < Pw, ((Tb+m : ℕ) : ℤ) ∈ s.r)
    (hsp : R+10 ≤ lim.space) (hSl : S < lim.space) :
    ∃ sF : SlSt, IEnds lim P d (smStmt [] ;; (Stmt.for 20 (v 11 +' v 12) (smStmt ordCBody) ;;
        smStmt ordPostC)) s.σ r0 (150*(N+Pw)+500) (fun σ' r' => σ' = sF.σ ∧ sF.r ⊆ r') ∧
      sF.ρ 0 = R ∧ (∀ z, (z < Ot ∨ R+10 ≤ z) → sF.μ z = s.μ z) ∧
      Seg sF.μ R [((R+10 : ℕ) : ℤ), (rw : ℤ), (repT : ℤ), (Ot : ℤ), (Of : ℤ), (powT : ℤ), (N : ℤ),
        (mid : ℤ), (cut : ℤ), (b : ℤ)] ∧
      s.r ⊆ sF.r ∧ m3cells Ot N ⊆ sF.r ∧ (∀ i < 10, ((R+i : ℕ) : ℤ) ∈ sF.r) ∧
      (∀ j' < N, ∃ c' < Pw, offs c' ≤ j' ∧ j' < offs (c'+1) ∧ sF.μ (Ot+j') = ((val c' : ℕ) : ℤ)) := by
  have hB : (lim.space : ℤ) ≤ lim.word := hS.space_le
  have hit := ord_c_iter ktE s S Of Tb Ot tw Pw N offs pcv val hval h5 h10 h13 h14 h16 h28 h29 hoff hpc
    hmono h0 hP hbd hOf hTb hP1
  have hbody : ∀ a ∈ ordCBody, a.dest ≠ some 20 := by simp [ordCBody, Sm.dest]
  have hNP : N+Pw ≤ lim.space := by omega
  have hhi : ∀ j ≤ N+Pw, slRok (smIter ktE ordCBody 20 s j).ρ lim.space (v 11 +' v 12) ∧
      slEv (smIter ktE ordCBody 20 s j).ρ (v 11 +' v 12) = N+Pw := fun j hj => by
    obtain ⟨c, jj, g0, -⟩ := hit j hj
    have a11 : (smIter ktE ordCBody 20 s j).ρ 11 = N := by
      rw [g0 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num), e11]
    have a12 : (smIter ktE ordCBody 20 s j).ρ 12 = Pw := by
      rw [g0 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num), e12]
    exact ⟨by simp only [slRok, slEv, a11, a12]; exact ⟨trivial, trivial, hNP⟩,
      by simp only [slEv, a11, a12]⟩
  have hok := ord_c_ok (lim := lim) (P := P) (d := d) s S Of Tb Ot tw Pw N offs pcv val hval hpcS h5
    h10 h13 h14 h16 h28 h29 hoff hpc hmono h0 hP hbd hOf hTb hP1 lo lp (by omega) hSl
  obtain ⟨c, jj, g0, g1, g2, g3, g4, ⟨i1, i2, i3, i4, i5, i6⟩, gr, gc⟩ := hit (N+Pw) le_rfl
  have hcP : c = Pw := by
    by_contra hh
    obtain ⟨-, h2⟩ := i3 (by omega)
    have := hbd (c+1) (by omega)
    omega
  have hjN : jj = N := i4 hcP
  set sN := smIter ktE ordCBody 20 s (N+Pw) with hsN
  have n : ∀ x, x ≠ 20 → x ≠ 28 → x ≠ 29 → x ≠ 30 → x ≠ 31 → x ≠ 32 → x ≠ 33 → sN.ρ x = s.ρ x :=
    g0
  obtain ⟨hpost, p0, pμ, pSeg, pr, pc⟩ := ord_post (lim := lim) (P := P) (d := d) (B := lim.space)
    (b := b) (rw := rw) (powT := powT) (mid := mid) (cut := cut) (repT := repT) (Of := Of) (N := N)
    (Ot := Ot) (R := R) sN hsp le_rfl (by rw [n 0 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num), e0])
    (by rw [n 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num), e3])
    (by rw [n 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num), e6])
    (by rw [n 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num), e7])
    (by rw [n 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num), e8])
    (by rw [n 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num), e9])
    (by rw [n 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num), h10])
    (by rw [n 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num), e11])
    (by rw [n 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num), h14])
    (by rw [n 27 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num), e27])
    (by rw [n 34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num), e34])
  have key := smProc3_iends (lim := lim) (P := P) (d := d) (B := lim.space) ktE hB [] ordPostC
    ordCBody 20 (v 11 +' v 12) (N+Pw) s r0 hr0 trivial hbody hhi hok hpost
    (le_trans (by exact_mod_cast hNP) hB)
  have hcb : ∀ st, smCost ktE ordCBody st ≤ 120 := by
    intro st; simp [smCost, ordCBody, Sm.cost, Cn.cost, Expr.cost]
  have hpc2 : smCost ktE ordPostC sN ≤ 300 := by
    simp [smCost, ordPostC, Sm.cost, Expr.cost]
  refine ⟨smRun ktE ordPostC sN, key.mono ?_ (fun σ r h => h), p0, ?_, pSeg, ?_, ?_, pc, ?_⟩
  · have h1 : ∑ j ∈ Finset.range (N+Pw), ((v 11 +' v 12).cost + smCost ktE ordCBody
        (smIter ktE ordCBody 20 (smRun ktE [] s) j) + 7) ≤ (N+Pw)*150 := by
      have := Finset.sum_le_card_nsmul (Finset.range (N+Pw)) (fun j => (v 11 +' v 12).cost + smCost ktE
        ordCBody (smIter ktE ordCBody 20 (smRun ktE [] s) j) + 7) 150 (fun j _ => by
          have := hcb (smIter ktE ordCBody 20 (smRun ktE [] s) j)
          simp [Expr.cost]; omega)
      simpa using this
    have h0 : smCost ktE [] s = 0 := rfl
    refine le_trans (Nat.add_le_add (le_of_eq h0) (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add h1 le_rfl) le_rfl) hpc2)) ?_
    simp only [Expr.cost]
    omega
  · intro z hz
    rw [pμ z (by omega)]
    exact i6 z (by omega)
  · exact gr.trans pr
  · rw [← hjN]; exact gc.trans pr
  · intro j' hj'
    obtain ⟨c', hc', k1, k2, k3⟩ := i5 j' (by omega)
    exact ⟨c', hc', k1, k2, by rw [pμ _ (by omega)]; exact k3⟩

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankTabsOrdRun` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `ord`: the run of the whole body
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

theorem ord_run {b r fr rw dsc S powT mid cut repT offT N : ℕ} {mem : ℕ → ℤ} {live : Set ℤ}
    (offs : ℕ → ℕ) (hS : Std lim) (hr : r+7 < lim.space) (hrw : rw+2 < lim.space)
    (hds : dsc < lim.space) (hmid : mid+mid ≤ S) (hsp : fr+2^S+N+11 ≤ lim.space)
    (hOf : offT+2^S < fr)
    (m1 : mem (r+1) = rw) (m2 : mem (rw+2) = dsc) (m3 : mem dsc = S) (m4 : mem (r+2) = powT)
    (m5 : mem (r+3) = mid) (m6 : mem (r+4) = cut) (m7 : mem (r+5) = repT) (m8 : mem (r+6) = offT)
    (m9 : mem (r+7) = N) (l1 : ((r+1 : ℕ) : ℤ) ∈ live) (l2 : ((rw+2 : ℕ) : ℤ) ∈ live)
    (l3 : ((dsc : ℕ) : ℤ) ∈ live) (l4 : ((r+2 : ℕ) : ℤ) ∈ live) (l5 : ((r+3 : ℕ) : ℤ) ∈ live)
    (l6 : ((r+4 : ℕ) : ℤ) ∈ live) (l7 : ((r+5 : ℕ) : ℤ) ∈ live) (l8 : ((r+6 : ℕ) : ℤ) ∈ live)
    (l9 : ((r+7 : ℕ) : ℤ) ∈ live)
    (hoffm : ∀ m ≤ 2^S, mem (offT+m) = (offs m : ℤ)) (lo : ∀ m ≤ 2^S, ((offT+m : ℕ) : ℤ) ∈ live)
    (hmono : ∀ m < 2^S, offs m ≤ offs (m+1)) (h0 : offs 0 = 0) (hP : offs (2^S) = N) :
    IEnds lim P d h2q3ktOrdBody ⟨frame [(b : ℤ),(r : ℤ),(fr : ℤ)], mem⟩ live
      (108*S+258*2^S+150*N+1500) fun σ' r' => ∃ sF : SlSt, σ' = sF.σ ∧ sF.r ⊆ r' ∧
      sF.ρ 0 = fr+2^S+N+1 ∧ live ⊆ sF.r ∧
      (∀ z, (z < fr ∨ fr+2^S+N+11 ≤ z) → sF.μ z = mem z) ∧
      Seg sF.μ (fr+2^S+N+1) [((fr+2^S+N+11 : ℕ) : ℤ), (rw : ℤ), (repT : ℤ), ((fr+2^S : ℕ) : ℤ),
        (offT : ℤ), (powT : ℤ), (N : ℤ), (mid : ℤ), (cut : ℤ), (b : ℤ)] ∧
      (∀ i < 10, ((fr+2^S+N+1+i : ℕ) : ℤ) ∈ sF.r) ∧ m3cells (fr+2^S) N ⊆ sF.r ∧
      (∀ j' < N, ∃ c' < 2^S, offs c' ≤ j' ∧ j' < offs (c'+1) ∧
        sF.μ (fr+2^S+j') = (((if S-(mid+mid) < S - ordPc c' + 1 then S - ordPc c' - (S-(mid+mid))
          else 0 : ℕ)) : ℤ)) := by
  have e : (m3init [b,r,fr] mem live).σ = ⟨frame [(b : ℤ),(r : ℤ),(fr : ℤ)], mem⟩ := by
    rw [m3init_σ]; rfl
  rw [← e]
  have hB : (lim.space : ℤ) ≤ lim.word := hS.space_le
  have hPs : 2^S ≤ lim.space := by omega
  have hSl : S < lim.space := lt_of_lt_of_le Nat.lt_two_pow_self hPs
  have hP1 : 0 < 2^S := Nat.two_pow_pos S
  obtain ⟨sF1, I1, μ1, hl1, hf1, a0, a1, a2, a3, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a16,
      a21, a22⟩ := ord_seg1 (lim := lim) (P := P) (d := d) (b := b) (r := r) (fr := fr) (rw := rw)
    (dsc := dsc) (S := S) (powT := powT) (mid := mid) (cut := cut) (repT := repT) (offT := offT)
    (N := N) (mem := mem) (live := live) (r0 := live) hS (Set.Subset.refl _) hr hrw hds
    (by omega) hPs (by omega) hmid m1 m2 m3 m4 m5 m6 m7 m8 m9 l1 l2 l3 l4 l5 l6 l7 l8 l9
  unfold h2q3ktOrdBody
  refine IEnds.seq (108*S+700) I1 ?_ (by omega)
  rintro σ1 r1 ⟨rfl, hr1⟩
  obtain ⟨sF2, I2, μ2, s2a, s2b, f2, g28, g29, g27, g34⟩ := ord_seg2 (lim := lim) (P := P) (d := d)
    (r0 := r1) hS sF1 (fr) (2^S) hr1 a12 a13 a21 a22 (by rw [μ1]; simp) hf1
    (by omega) hP1 (fr+2^S) N a14 a11 (by omega)
  refine IEnds.seq (108*2^S+300) I2 ?_ (by omega)
  rintro σ2 r2 ⟨rfl, hr2⟩
  have hρ : ∀ x, x ≤ 19 → sF2.ρ x = sF1.ρ x := f2
  have hoff1 : ∀ m ≤ 2^S, sF2.μ (offT+m) = offs m := by
    intro m hm
    rw [μ2]; simp only [ordBMem]; rw [if_neg (by omega), μ1, Function.update_of_ne (by omega)]
    exact hoffm m hm
  have hpc1 : ∀ m < 2^S, sF2.μ (fr+m) = ordPc m := by
    intro m hm
    rw [μ2]; simp only [ordBMem]; rw [if_pos ⟨by omega, by omega⟩]
    simp
  obtain ⟨sF3, I3, p0, pμ, pSeg, pr, pm3, pc3, pord⟩ := ord_seg3 (lim := lim) (P := P) (d := d)
    (b := b) (rw := rw) (powT := powT) (mid := mid) (cut := cut) (repT := repT) (S := S) (Of := offT)
    (Tb := fr) (Ot := fr+2^S) (tw := S-(mid+mid)) (Pw := 2^S) (N := N) (R := fr+2^S+N+1) (r0 := r2)
    hS sF2 offs ordPc (fun c => if S-(mid+mid) < S - ordPc c + 1 then S - ordPc c - (S-(mid+mid))
      else 0) hr2 (fun c => rfl) (fun m hm => ordPc_le_log S m hm)
    (by rw [hρ 0 (by norm_num), a0]) (by rw [hρ 3 (by norm_num), a3]) (by rw [hρ 5 (by norm_num), a5])
    (by rw [hρ 6 (by norm_num), a6]) (by rw [hρ 7 (by norm_num), a7]) (by rw [hρ 8 (by norm_num), a8])
    (by rw [hρ 9 (by norm_num), a9]) (by rw [hρ 10 (by norm_num), a10])
    (by rw [hρ 11 (by norm_num), a11]) (by rw [hρ 12 (by norm_num), a12])
    (by rw [hρ 13 (by norm_num), a13]) (by rw [hρ 14 (by norm_num), a14])
    (by rw [hρ 16 (by norm_num), a16]) g28 g29 g27 (by rw [g34]) rfl hoff1 hpc1 hmono h0 hP
    (fun m hm => (ord_mono_le hmono m hm).trans hP.le) (by omega) (by omega) hP1
    (fun m hm => s2a (hl1 (lo m hm))) (fun m hm => s2b (by
      simp only [m3cells, Set.mem_ofPred_eq]
      have h1 : fr ≤ fr+m := Nat.le_add_right _ _
      have h2 : fr+m < fr+2^S := Nat.add_lt_add_left hm fr
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩))
    (by omega) hSl
  refine I3.mono (by omega) ?_
  rintro σ3 r3 ⟨rfl, hr3⟩
  refine ⟨sF3, rfl, hr3, p0, ?_, ?_, pSeg, pc3, pm3, ?_⟩
  · exact hl1.trans (s2a.trans pr)
  · intro z hz
    rw [pμ z (by omega), μ2]; simp only [ordBMem]
    split_ifs with h
    · exfalso; omega
    · rw [μ1, Function.update_of_ne (by omega)]
  · intro j' hj'
    obtain ⟨c', hc', k1, k2, k3⟩ := pord j' hj'
    exact ⟨c', hc', k1, k2, k3⟩

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankTabsOrdFacts` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `ord`: the offsets, the leaf values, the frames and the size facts
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 6000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem ord_getD {n : ℕ} (v : Vector ℕ (n+1)) (m : ℕ) (hm : m < n+1) :
    v.toList.getD m 0 = v.get ⟨m, hm⟩ := by
  simp [Vector.get, List.getD_eq_getElem?_getD, hm]

/-- The offsets array as a function. -/
def ordOffs {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp) (m : ℕ) : ℕ :=
  open Classical in
  letI := D.fin
  letI := D.ord
  (alignedBlockOffsets (alignedMaskBlockSize D.sites D.cap)).toList.getD m 0

open Classical in
theorem ord_offs_facts {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp) :
    letI := D.fin
    (∀ m < 2^Fintype.card D.I, ordOffs D m ≤ ordOffs D (m+1)) ∧ ordOffs D 0 = 0 ∧
      ordOffs D (2^Fintype.card D.I) = D.count := by
  letI := D.fin
  letI := D.ord
  refine ⟨fun m hm => ?_, ?_, ?_⟩
  · unfold ordOffs
    rw [ord_getD _ m (by omega), ord_getD _ (m+1) (by omega)]
    have : (alignedBlockOffsets (alignedMaskBlockSize D.sites D.cap)).get ⟨m+1, by omega⟩ =
        (alignedBlockOffsets (alignedMaskBlockSize D.sites D.cap)).get ⟨m, by omega⟩ +
          alignedMaskBlockSize D.sites D.cap ⟨m, hm⟩ :=
      alignedBlockOffsets_succ (alignedMaskBlockSize D.sites D.cap) ⟨m, hm⟩
    omega
  · unfold ordOffs
    rw [ord_getD _ 0 (Nat.succ_pos _)]
    exact alignedBlockOffsets_zero _
  · unfold ordOffs
    rw [ord_getD _ _ (by omega)]
    exact alignedBlockOffsets_last _

open Classical in
theorem ord_leaf_val {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp) (j : Fin D.count)
    (c : ℕ) (hc : c < 2^(@Fintype.card D.I D.fin)) (h1 : ordOffs D c ≤ j.val)
    (h2 : j.val < ordOffs D (c+1)) :
    letI := D.fin
    (ordinaryLeafSites (h2Q3KLeaf D j)).card = Fintype.card D.I - ordPc c := by
  letI := D.fin
  letI := D.ord
  have h := ord_leaf_block D.sites D.cap j ⟨c, hc⟩ (by
    unfold ordOffs at h1; rw [ord_getD _ c (by omega)] at h1; exact h1) (by
    unfold ordOffs at h2; rw [ord_getD _ (c+1) (by omega)] at h2; exact h2)
  show (ordinaryLeafSites
    ((alignedCappedBaseOffsetRank D.sites D.cap (alignedBlockOffsets _) rfl).symm j).val).card = _
  rw [h, ordPc_mask_card]

theorem H2Q3KRepAt.frame' {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {mem mem' : ℕ → ℤ} {live live' : Set ℤ} {repT fr fr' : ℕ}
    (h : H2Q3KRepAt D mem live repT fr) (hSame : ∀ z < fr, mem' z = mem z) (hLive : live ⊆ live')
    (hf : fr ≤ fr') : H2Q3KRepAt D mem' live' repT fr' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by omega, h2q3_dense_mono hLive h2, fun t ht c hc => ?_⟩
  have hq : t*D.cols+c < D.tags*D.cols := by nlinarith
  have e : mem' (repT+t*D.cols+c) = mem (repT+t*D.cols+c) := hSame _ (by omega)
  rw [e]
  exact h3 t ht c hc

open Classical in
theorem H2Q3KOffAt.frame' {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {mem mem' : ℕ → ℤ} {live live' : Set ℤ} {offT fr fr' : ℕ}
    (h : H2Q3KOffAt D mem live offT fr) (hSame : ∀ z < fr, mem' z = mem z) (hLive : live ⊆ live')
    (hf : fr ≤ fr') : H2Q3KOffAt D mem' live' offT fr' := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by omega, h2q3_dense_mono hLive h2, fun m hm => by rw [hSame _ (by omega)]; exact h3 m hm⟩

/-- The work of `ord` fits the polynomial bound. -/
theorem ord_size_le (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn0 : 0 < x.n) (hs1 : 1 ≤ x.s)
    (hpn : x.p ≤ x.n) (hsp4 : (x.s*x.p)^4 ≤ x.n) (cnt : ℕ) (hcnt : cnt ≤ 5^(h2QSites x hp)) :
    2^(h2QSites x hp)+cnt+11 ≤ polyBound 5000 5000 (foldedScratchOracleTask.pars x) := by
  have hbig := kt_pb_ge x
  have hW := h2q3km_pow_le_W x hp hpn hsp4 10 3 (by norm_num) (by norm_num)
  have hW2 := kt_W_le x
  set S := h2QSites x hp
  have hn1 : 1 ≤ (x.n+1)^3 := Nat.one_le_pow _ _ (by omega)
  have h18 : 10^18 ≤ polyBound 5000 5000 (foldedScratchOracleTask.pars x) :=
    le_trans (Nat.le_mul_of_pos_right _ hn1) hbig
  rcases Nat.eq_zero_or_pos S with h0 | h0
  · rw [h0] at hcnt ⊢; simp at hcnt ⊢; omega
  · have h5 : 5^S ≤ 2^(3*S) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) _
    have h2 : 2^S ≤ 2^(3*S) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 : 2^(3*S)+2^(3*S)+11 ≤ 2^(10*S+3) := by
      have e : 2^(10*S+3) = 2^(3*S)*2^(7*S+3) := by rw [← pow_add]; congr 1; omega
      have h8 : 2^10 ≤ 2^(7*S+3) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h16 : 8 ≤ 2^(3*S) := by
        calc 8 = 2^3 := by norm_num
          _ ≤ 2^(3*S) := Nat.pow_le_pow_right (by norm_num) (by omega)
      nlinarith
    omega

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankTabsOrdDone` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `ord`: the core of the stage spec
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

/-- The clock bound of `ord`. -/
def ktOrdT (S N : ℕ) : ℕ := 108*S+258*2^S+150*N+1500

open Classical in
theorem h2q3kt_ord_core {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ}
    {r fr : ℕ} {P : Program} {d : ℕ} (hS : Std lim)
    (hPre : H2Q3KTabO Q ps lim x hp hn source plan b hb mem live r fr)
    (hc : fr+polyBound 5000 5000 (foldedScratchOracleTask.pars x) ≤ lim.space) :
    ∃ (out : State) (t : ℕ) (live' : Set ℤ) (r' fr' : ℕ) (D : H2ADict x hp)
      (e : D.I ≃ Fin (h2QSites x hp)),
      (1 ≤ x.s ∧ x.p ≤ x.n ∧ (x.s*x.p)^4 ≤ x.n ∧
        (h2Regular Q.N (foldedScratchOracleTask.pars x) → H2MDictPack Q.U Q.Cp Q.Cs Q.η D)) ∧
      t ≤ ktOrdT (h2QSites x hp) D.count ∧
      OracleNativeInitializedExec lim P d h2q3ktOrdBody ⟨frame [(b : ℤ),(r : ℤ),(fr : ℤ)],mem⟩
        out t live live' ∧
      out.loc 0 = (r' : ℤ) ∧ fr ≤ r' ∧ r' < fr' ∧
      fr' ≤ fr+polyBound 5000 5000 (foldedScratchOracleTask.pars x) ∧
      out.mem r' = (fr' : ℤ) ∧ ((r' : ℕ) : ℤ) ∈ live' ∧ (∀ z < fr, out.mem z = mem z) ∧
      H2Q3KTabs Q ps lim x hp hn source plan b hb out.mem live' r' fr' := by
  obtain ⟨rw, frw, r₁, fr₁, dsc, powT, repT, offT, D, e, ⟨hSeg, hSpan, hfrw, hrfr, hW⟩, hPow, hRep,
    hOff⟩ := hPre
  have hW0 := hW
  obtain ⟨hSegW, hSpanW, hfr1, hrw5, hRed, hNat, hFacts, hCol, hvol, hPack⟩ := hW0
  obtain ⟨ctx, red, -, -, -, -, hCtxOk, -⟩ := hRed
  obtain ⟨hs1, hpn, hsp4⟩ := h2q3kw_ctx_facts hCtxOk
  obtain ⟨nG, siteTab, capTab, reqTab, jobTab, qwTab, widTab, eG, hSegD, hSpD, hdf, hmono, hpos,
    hsite, hcap, hreq, hqw, hwid, b1, d1, b2, d2, b3, d3, b4, d4, b5, d5, b6, d6, hnG⟩ := hNat
  have hcard : @Fintype.card D.I D.fin = h2QSites x hp := by
    letI := D.fin
    simpa using Fintype.card_congr e
  have hcnt : D.count ≤ 5^(h2QSites x hp) := hcard ▸ h2q3kc_count_le D
  have hn0 : 0 < x.n := hn
  have hsz := ord_size_le x hp hn0 hs1 hpn hsp4 D.count hcnt
  have hbl : 1 ≤ polyBound 5000 5000 (foldedScratchOracleTask.pars x) := h2Q_polyBound_pos _ _ _
  have hmidS : mid x hp + mid x hp ≤ h2QSites x hp := by simp only [h2QSites]; omega
  have gs := fun i (hi : i < 8) => h2q3m1_seg_get hSeg i (by simpa using hi)
  have gm := fun i (hi : i < 8) => h2q3m6_span_mem hSpan i hi
  have hOff0 := hOff
  obtain ⟨hOff1, hOff2, hOff3⟩ := hOff0
  have hF := ord_offs_facts D
  simp only [hcard] at hF
  obtain ⟨hFm, hF0, hFP⟩ := hF
  simp only [List.length_cons, List.length_nil] at hrfr
  have hrun := ord_run (lim := lim) (P := P) (d := d) (b := b) (r := r) (fr := fr) (rw := rw)
    (dsc := dsc) (S := h2QSites x hp) (powT := powT) (mid := mid x hp) (cut := selectorLowFullFoldCutoff (mid x hp))
    (repT := repT) (offT := offT) (N := D.count) (mem := mem) (live := live) (ordOffs D) hS
    (by omega) (by omega) (by omega) hmidS (by linarith) (by linarith)
    (by simpa using gs 1 (by norm_num)) (by simpa using h2q3m1_seg_get hSegW 2 (by simp))
    (by simpa using h2q3m1_seg_get hSegD 0 (by simp)) (by simpa using gs 2 (by norm_num))
    (by simpa using gs 3 (by norm_num)) (by simpa using gs 4 (by norm_num))
    (by simpa using gs 5 (by norm_num)) (by simpa using gs 6 (by norm_num))
    (by simpa using gs 7 (by norm_num))
    (gm 1 (by norm_num)) (h2q3m6_span_mem hSpanW 2 (by norm_num)) (h2q3m6_span_mem hSpD 0 (by norm_num))
    (gm 2 (by norm_num)) (gm 3 (by norm_num)) (gm 4 (by norm_num)) (gm 5 (by norm_num))
    (gm 6 (by norm_num)) (gm 7 (by norm_num))
    (fun m hm => by rw [hOff3 m (Nat.lt_succ_of_le hm)]; rfl)
    (fun m hm => h2q3m6_span_mem hOff2 m (Nat.lt_succ_of_le hm)) hFm hF0 hFP
  obtain ⟨σ', t, r', hex, ht, sF, rfl, hr', p0, p1, p2, p3, p4, p5, p6⟩ := hrun
  have hSame : ∀ z < fr, sF.σ.mem z = mem z := fun z hz => p2 z (Or.inl hz)
  have hLv : live ⊆ r' := p1.trans hr'
  have hP0 := Nat.two_pow_pos (h2QSites x hp)
  refine ⟨sF.σ, t, r', fr+2^h2QSites x hp+D.count+1, fr+2^h2QSites x hp+D.count+11, D, e,
    ⟨hs1, hpn, hsp4, hPack⟩, ht, hex, ?_, by omega, by omega,
    by linarith, ?_, hr' (by simpa using p4 0 (by norm_num)), hSame, ?_⟩
  · show (sF.ρ 0 : ℤ) = _
    rw [p0]
  · show sF.μ (fr+2^h2QSites x hp+D.count+1) = ((fr+2^h2QSites x hp+D.count+11 : ℕ) : ℤ)
    simpa using h2q3m1_seg_get p3 0 (by simp)
  refine ⟨rw, frw, r₁, fr₁, dsc, repT, fr+2^h2QSites x hp, offT, powT, D, e, p3,
    h2q3m6_span_of fun i hi => hr' (p4 i hi), by omega, by omega, hW.frame (fun z hz => hSame z (by omega)) hLv,
    hRep.frame' (fun z hz => hSame z (by omega)) hLv (by omega), ?_⟩
  refine (H2Q3KStaticAt_iff D sF.σ.mem r' (fr+2^h2QSites x hp) offT powT (fr+2^h2QSites x hp+D.count+1)).mpr ⟨?_, ?_, ?_⟩
  · refine ⟨by omega, h2q3m6_span_of fun i hi => hr' (p5 (by
      simp only [m3cells, Set.mem_ofPred_eq]; push_cast; omega)), fun j => ?_⟩
    obtain ⟨c', hc', k1, k2, k3⟩ := p6 j.val j.2
    have hl := ord_leaf_val D j c' (hcard ▸ hc') k1 k2
    simp only [hcard] at hl
    rw [hl]
    have hou : h2QSites x hp - (mid x hp+mid x hp) = 2*outer x hp := by simp only [h2QSites]; omega
    show sF.μ (fr+2^h2QSites x hp+j.val) = _
    rw [k3, hou]
    congr 1
    split_ifs <;> omega
  · exact hOff.frame' (fun z hz => hSame z (by omega)) hLv (by omega)
  · exact hPow.frame (fr' := fr+2^h2QSites x hp+D.count+1) (fun z hz => hSame z (by omega)) hLv (by omega)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankTabsOrdStage` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `ord`: the stage `frontierH2Q3KT_ord_done`

Status: proved. Code `FrontierH2_Q3_DictBankTabsOrdCode` (loops `...OrdLoopsAB`, `...OrdLoopsC`),
blocks `...OrdSeg1/2/3`, run `...OrdRun`, math `...OrdMath`, `...OrdPop`, facts `...OrdFacts`,
core `...OrdDone`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 6000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The clock of `ord` on every input. -/
theorem h2q3kt_ord_clock {Q : H2MDictReq} {K₀ N₀ : ℕ}
    (hK : ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (D : H2ADict x hp),
      h2Regular (max N₀ Q.N) (foldedScratchOracleTask.pars x) →
      H2MDictPack Q.U Q.Cp Q.Cs Q.η D → @Fintype.card D.I D.fin = h2QSites x hp →
      h2Q3KFillWork D+2^h2QSites x hp*(h2QSites x hp+1)^2+h2QReqs x hp ≤
        K₀*(h2Env (foldedScratchOracleTask.pars x)+1))
    (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn0 : 0 < x.n) (hs1 : 1 ≤ x.s) (hpn : x.p ≤ x.n)
    (hsp4 : (x.s*x.p)^4 ≤ x.n) (D : H2ADict x hp) {e : D.I ≃ Fin (h2QSites x hp)}
    (hPack : h2Regular Q.N (foldedScratchOracleTask.pars x) → H2MDictPack Q.U Q.Cp Q.Cs Q.η D) :
    ktOrdT (h2QSites x hp) D.count ≤ h2Clock (1500*K₀+1500) (max N₀ Q.N)
      (fun pars => 2400*polyBound 5000 5000 pars+2400) (foldedScratchOracleTask.pars x) := by
  classical
  have hcard : @Fintype.card D.I D.fin = h2QSites x hp := by
    letI := D.fin
    simpa using Fintype.card_congr e
  have hcnt : D.count ≤ 5^h2QSites x hp := hcard ▸ h2q3kc_count_le D
  have hsz := ord_size_le x hp hn0 hs1 hpn hsp4 D.count hcnt
  have hSP : h2QSites x hp ≤ 2^h2QSites x hp := Nat.lt_two_pow_self.le
  unfold h2Clock ktOrdT
  by_cases hReg : h2Regular (max N₀ Q.N) (foldedScratchOracleTask.pars x)
  · rw [if_pos hReg]
    have h := hK x hp D hReg (hPack (h2Regular_mono (le_max_right N₀ Q.N) hReg)) hcard
    have hY : D.count ≤ h2Q3KFillWork D := by
      unfold h2Q3KFillWork h2Q3KY
      have h1 : D.count ≤ (D.count+1)*(h2QSites x hp+1)^4 :=
        le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) _))
      generalize (D.count+1)*(h2QSites x hp+1)^4 = Y at *
      generalize D.tags*D.cols = TC at *
      generalize Nat.log 2 x.n+1 = L at *
      have h2 : Y ≤ (TC+1)*(Y+L) := by
        calc Y ≤ 1*(Y+L) := by omega
          _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
      omega
    have hA : h2QSites x hp ≤ 2^h2QSites x hp*(h2QSites x hp+1)^2 := by
      have h1 : h2QSites x hp < 2^h2QSites x hp := Nat.lt_two_pow_self
      have h2 : 1 ≤ (h2QSites x hp+1)^2 := Nat.one_le_pow _ _ (by omega)
      calc _ ≤ 2^h2QSites x hp := h1.le
        _ = 2^h2QSites x hp*1 := (Nat.mul_one _).symm
        _ ≤ _ := Nat.mul_le_mul_left _ h2
    have hA2 : 2^h2QSites x hp ≤ 2^h2QSites x hp*(h2QSites x hp+1)^2 :=
      Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) _)
    generalize 2^h2QSites x hp*(h2QSites x hp+1)^2 = A at *
    generalize 2^h2QSites x hp = P2 at *
    generalize h2Env (foldedScratchOracleTask.pars x) = E at *
    generalize h2QReqs x hp = R at *
    generalize h2Q3KFillWork D = FW at *
    generalize D.count = N at *
    generalize h2QSites x hp = S at *
    have h3 : 1 ≤ E+1 := by omega
    have h4 : (1500*K₀+1500)*(E+1) = 1500*(K₀*(E+1)) + 1500*(E+1) := by ring
    have h5 : 1500 ≤ 1500*(E+1) := Nat.le_mul_of_pos_right _ h3
    nlinarith
  · rw [if_neg hReg]
    beta_reduce
    generalize polyBound 5000 5000 (foldedScratchOracleTask.pars x) = PB at *
    generalize 2^h2QSites x hp = P2 at *
    generalize D.count = N at *
    generalize h2QSites x hp = S at *
    omega

/-- (ord, native M) -/
theorem frontierH2Q3KT_ord_done : type_of% @frontierH2Q3KT_ord := fun Q ps hη hηM => by
  obtain ⟨K₀, N₀, hK⟩ := h2Q3K_fillCost_done Q hη hηM
  refine ⟨H2QStage.mk (fun base => [h2q3ktOrdBody]) 0 (1500*K₀+1500)
    (max N₀ Q.N) (fun pars => 2400*polyBound 5000 5000 pars+2400) h2q3ktPowNeed
    ⟨5000, 5000, fun pars => ⟨le_rfl, le_rfl, h2Q_polyBound_pos _ _ _⟩⟩ ?_⟩
  intro base P hInst lim d x _ hp hn source plan b hb mem live r fr hPre hNeed
  have hbody : P[base+0]? = some h2q3ktOrdBody := by
    rw [hInst 0 (by simp)]; simp
  have hwd : (100 : ℤ) ≤ lim.word := by
    have h1 := hNeed.word
    have h2 := h2Q_polyBound_ge 5000 5000 (foldedScratchOracleTask.pars x)
    simp only [h2q3ktPowNeed] at h1
    omega
  have hS : Std lim := ⟨hNeed.space, hwd⟩
  have hc := hNeed.cells
  simp only [h2q3ktPowNeed] at hc
  obtain ⟨out, t, live', r', fr', D, e, ⟨hs1, hpn, hsp4, hPack⟩, ht, hex, hl0, hr1, hr2, hr3, hm, hlv,
    hsame, hpost⟩ := h2q3kt_ord_core (P := P) (d := d) hS hPre hc
  refine ⟨_, hbody, out, t, live', r', fr', ?_, hex, hl0, hr1, hr2, ?_, hm, hlv, hsame, hpost⟩
  · exact ht.trans (h2q3kt_ord_clock hK x hp hn hs1 hpn hsp4 D (e := e) hPack)
  · simp only [h2q3ktPowNeed]; omega

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierH2Q3KT_ord_done

end

/-! ### merged from `FrontierH2_Q3_OwnerPolicyDone` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, `policy`: the stage from the proved parts (`frontierH2Q3O_policy_done`)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-- The kit from the proved native parts. -/
theorem h2q3op_kit_done (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) {F₀ L₀ : ℕ}
    (R : H2Q3OPRule C F₀ L₀) : Nonempty (H2Q3OPKit C Q ps R) := by
  obtain ⟨c1, h1⟩ := h2q3op_y1_lits_done
  obtain ⟨X1⟩ := h1 (h2Q3OPLits R)
  obtain ⟨c2, ⟨X2⟩⟩ := h2q3op_y2_pcls_done C Q ps R
  obtain ⟨c3, ⟨X3⟩⟩ := h2q3op_y3_driver_done C Q ps R c1 c2
  exact ⟨⟨c1,c2,c3,X1,X2,X3⟩⟩

/-- (policy, proved from the proved parts) -/
theorem frontierH2Q3O_policy_done : type_of% @frontierH2Q3O_policy :=
  fun C ps M ε F Nh _Cp _Cs _hCost hDomR hPolE hε => by
  obtain ⟨R, hR⟩ := h2q3op_rule_done C M ε F Nh hDomR hPolE hε
  refine ⟨0, fun Q Nb hQF hQh _ hQN => ?_⟩
  obtain ⟨K₁, N, hcost⟩ := h2q3op_cost_done C Q ps R
  obtain ⟨s, k, hcap⟩ := h2q3op_caps_done C Q ps R
  obtain ⟨K⟩ := h2q3op_kit_done C Q ps R
  exact ⟨h2q3opStage C Q Nb M ε ps R K K₁ N s k hcost hcap
    (fun _ _ _ _ _ _ _ _ _ _ _ _ hRec => h2q3op_good hR hQF hQh hQN hRec)⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierH2Q3O_policy_done

end

/-! ### merged from `FrontierL2_Build_EmitLabelsClock` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 emit, labels: the clock
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem l2wl_time_le {x : OracleInst} (hp : 0 < x.p) (hn : 0 < x.n) (hs : 1 ≤ x.s)
    (hFit : oracleLightPhysicalTrialFits 4 x.n x.s x.p) :
    l2wlEntryTime x hp ≤ l2wpTime (foldedScratchOracleTask.pars x) := by
  obtain ⟨-,hWM,hMW,-,-,-,-,-⟩ := pcLayout_size x hp hn hs hFit
  have hA : l2wpA x ≤ mid x hp := by
    show Nat.clog 4 x.p ≤ Nat.clog 4 (x.s*x.p)
    exact Nat.clog_mono_right 4 (Nat.le_mul_of_pos_left _ (by omega))
  have hMid : h2Mid (foldedScratchOracleTask.pars x) = mid x hp := rfl
  have hN : parN (foldedScratchOracleTask.pars x) = x.n := rfl
  have hU : parU (foldedScratchOracleTask.pars x) = x.U := rfl
  have hk : outer x hp ≤ pcW x hp := by simp only [pcW]; omega
  have hLP : l2wpLP x hp = pcW x hp+l2wpA x+(Nat.log 2 x.n+1) := rfl
  unfold l2wlEntryTime l2wpTime h2EnvU l2Lg
  rw [hMid,hN,hU]
  set M := mid x hp
  set W := pcW x hp
  set kk := outer x hp
  set LP := l2wpLP x hp
  set L := Nat.log 2 x.n+M+1 with hL
  set u := Nat.log 2 (x.U+1)+1 with hu
  set n := x.n
  have hL1 : 1 ≤ L := by omega
  have hLP' : LP ≤ 12*L := by omega
  have hkL : kk ≤ 11*L := by omega
  have hLL : L ≤ L^2 := by simpa using Nat.pow_le_pow_right hL1 (show 1 ≤ 2 by norm_num)
  have hk2 : (kk+1)^2 ≤ 144*L^2 := by
    calc (kk+1)^2 ≤ (12*L)^2 := Nat.pow_le_pow_left (by omega) 2
      _ = 144*L^2 := by ring
  have hkk : kk*kk ≤ 121*L^2 := by
    calc kk*kk ≤ (11*L)*(11*L) := Nat.mul_le_mul hkL hkL
      _ = 121*L^2 := by ring
  have hPT : l2wlPairTime x.U LP kk+40 ≤ 43*u+2^20*L^2 := by
    unfold l2wlPairTime l2wpDivTime l2wpDecTime l2wpSignsTime l2wpKeyTime
    have e : 2*(40*(kk+1)^2) = 80*(kk*kk)+160*kk+80 := by ring
    omega
  have hZ1 : n^2*L^2 ≤ (n+1)^2*(L+1)^2 :=
    Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_left (by omega) 2)
  have hZ2 : n ≤ (n+1)^2*(L+1)^2 := by
    have h1 : n ≤ (n+1)^2 := by nlinarith
    exact h1.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hZ3 : L ≤ (n+1)^2*(L+1)^2 := by
    have h1 : L ≤ (L+1)^2 := by nlinarith
    exact h1.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hA : 2000*(W+LP+10)+n*(n*(l2wlPairTime x.U LP kk+40)+20) ≤
      2000*(W+LP+10)+n*(n*(43*u+2^20*L^2)+20) := by
    have h1 := Nat.mul_le_mul_left n hPT
    have h2 := Nat.mul_le_mul_left n (Nat.add_le_add_right h1 20)
    omega
  have hB : 2000*(W+LP+10)+n*(n*(43*u+2^20*L^2)+20) =
      43*(n^2*u)+2^20*(n^2*L^2)+20*n+2000*(W+LP+10) := by ring
  have hC : (n+1)^2*(L+1)^2 ≤ 2^40*(n+1)^2*(L+1)^2 → True := fun _ => trivial
  clear hC
  generalize hZ : (n+1)^2*(L+1)^2 = Z at hZ1 hZ2 hZ3
  rw [Nat.mul_assoc (2^40),hZ]
  omega


set_option maxHeartbeats 4000000 in
/-- The clock of the labels stage. -/
theorem l2wl_clock (ps : PlanStage) (C : ℕ) : ∃ (K N : ℕ) (g : List ℕ → ℕ),
    ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
    (plan : Plan x hp) (D : List (L2WJob (mid x hp) (outer x hp))) (hs : 1 ≤ x.s)
    (hFit : oracleLightPhysicalTrialFits 4 x.n x.s x.p) (hG : PlanGood x hp plan ps.pairC)
    (hOut : (outer x hp = 0 ∧ D = []) ∨ ∃ (_ : NeZero (outer x hp)) (hW : l2Win x hp ≤ outer x hp),
      L2WPlanGood x hp hn source plan hW D),
    C*(l2wbvPreWork x hp+x.n^2*(Nat.log 2 x.n+1)^2+1)+copyTime 5+copyTime (8*D.length)+
      l2wlEntryTime x hp+600 ≤ h2Clock K N g (foldedScratchOracleTask.pars x) := by
  obtain ⟨CP,hCP⟩ := frontierL2WBV_preFits_done ps
  obtain ⟨KB,NB,gB,hB⟩ := frontierL2W_bankFits_done ps.pairC
  obtain ⟨K3,N3,g3,h3⟩ := l2w_entriesFits_done ps.pairC
  obtain ⟨CE,NE,hE⟩ := l2wp_time_env
  refine ⟨(C*CP+C+1000)*((KB+(K3+CE))+1+1),max (max NB (max N3 NE)) 0,
    fun p => (C*CP+C+1000)*((gB p+(g3 p+l2wpTime p))+0+1),?_⟩
  intro x _ hp hn source plan D hs hFit hG hOut
  set pars := foldedScratchOracleTask.pars x with hpars
  have hc1 : l2wBankWork x hp plan ≤ h2Clock KB NB gB pars := hB x hp plan hG
  have hc2 : D.length ≤ h2Clock K3 N3 g3 pars := by
    rcases hOut with ⟨-,hD⟩|⟨inst,hW,hGood⟩
    · subst hD; simp
    · have hL := l2wb_len_le_entries D (fun J hJ => by
        obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hJ
        have := (hGood.2.2.1 ⟨j,hj⟩)
        exact ⟨this.2.1,this.2.2.2.1⟩)
      exact hL.trans ((l2w_entries_le_done hGood).trans (h3 x hp plan hG))
  have hLt : l2wpTime pars ≤ h2Clock CE NE l2wpTime pars := by
    unfold h2Clock; split_ifs with hr
    · have := hE _ hr; omega
    · omega
  have hET : l2wlEntryTime x hp ≤ l2wpTime pars := l2wl_time_le hp hn hs hFit
  have hNp : parN pars = x.n := rfl
  have hnl : x.n^2*(Nat.log 2 x.n+1)^2 ≤ l2wpTime pars := by
    unfold l2wpTime l2Lg
    have h1 : x.n^2 ≤ (parN pars+1)^2 := Nat.pow_le_pow_left (by rw [hNp]; omega) 2
    have h2 : (Nat.log 2 x.n+1)^2 ≤ (Nat.log 2 (parN pars)+h2Mid pars+1+1)^2 :=
      Nat.pow_le_pow_left (by rw [hNp]; omega) 2
    have := Nat.mul_le_mul h1 h2
    have h40 : 1 ≤ 2^40 := Nat.one_le_two_pow
    nlinarith [Nat.zero_le (43*h2EnvU pars)]
  have hEU : h2EnvU pars+1 ≤ h2Clock 1 0 (fun _ => 0) pars := by
    unfold h2Clock; have := h2EnvU_le pars; simp; omega
  have hPW : l2wbvPreWork x hp ≤ CP*(l2wBankWork x hp plan+h2EnvU pars+1) := hCP x hp hn plan hG
  have hadd1 := l2wb_clock_add K3 N3 CE NE g3 l2wpTime pars
  have hadd2 := l2wb_clock_add KB NB (K3+CE) (max N3 NE) gB (fun p => g3 p+l2wpTime p) pars
  have hcomb := l2wb_clock_combine (C*CP+C+1000) (KB+(K3+CE)) (max NB (max N3 NE)) 1 0 
    (fun p => gB p+(g3 p+l2wpTime p)) (fun _ => 0) pars
  refine le_trans ?_ hcomb
  simp only [copyTime]
  generalize h2Clock KB NB gB pars = c1 at *
  generalize h2Clock K3 N3 g3 pars = c2 at *
  generalize h2Clock CE NE l2wpTime pars = c3 at *
  generalize h2Clock 1 0 (fun _ => 0) pars = c4 at *
  generalize h2Clock (KB+(K3+CE)) (max NB (max N3 NE)) (fun p => gB p+(g3 p+l2wpTime p)) pars = H at *
  have hsum : c1+c2+c3 ≤ H := by
    have := hadd2; have := hadd1; omega
  have hPW' : l2wbvPreWork x hp ≤ CP*(c1+c4) :=
    hPW.trans (Nat.mul_le_mul_left _ (by omega))
  have e1 : C*(l2wbvPreWork x hp+x.n^2*(Nat.log 2 x.n+1)^2+1) ≤ C*(CP*(c1+c4)+c3+1) :=
    Nat.mul_le_mul_left _ (by omega)
  have q1 : C*CP*c1 ≤ C*CP*H := Nat.mul_le_mul_left _ (by omega)
  have q2 : C*c3 ≤ C*H := Nat.mul_le_mul_left _ (by omega)
  have q3 : (C*CP+C+1000)*(c4+1) ≥ C*CP*c4+C*c4+1000*c4+(C*CP+C+1000) := by nlinarith
  have q4 : 1 ≤ c4 := by omega
  have hbig : C*(CP*(c1+c4)+c3+1) = C*CP*c1+C*CP*c4+C*c3+C := by ring
  have hR : (C*CP+C+1000)*(H+c4+1) = C*CP*H+C*H+1000*H+(C*CP+C+1000)*(c4+1) := by ring
  rw [hR]
  have h128 : 128*D.length ≤ 128*H := by omega
  nlinarith

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_EmitLabelsStage` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 emit, labels: the stage
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The panels of the plan are monotone in the top. -/
theorem l2wlPanelsAt_mono {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {D : List (L2WJob (mid x hp) (outer x hp))}
    {mem mem' : ℕ → ℤ} {live live' : Set ℤ} {bt top top' : ℕ}
    (h : L2WPanelsAt x hp hn source plan D mem live bt top) (hSame : ∀ z < top, mem' z = mem z)
    (hLive : live ⊆ live') (ht : top ≤ top') : L2WPanelsAt x hp hn source plan D mem' live' bt top' := by
  rcases h with h0|⟨inst,hW,hG,hb,hsp,hJ⟩
  · exact Or.inl h0
  · refine Or.inr ⟨inst,hW,hG,by omega,fun i h1 h2 => hLive (hsp i h1 h2),fun j => ?_⟩
    obtain ⟨b,hb1,hb2,hb3,hb4⟩ := hJ j
    have hj := j.isLt
    refine ⟨b,by rw [hSame _ (by omega)]; exact hb1,by omega,fun i h1 h2 => hLive (hb3 i h1 h2),
      fun c w => ?_⟩
    have := h2QDenseIndex_lt' c w
    rw [hSame _ (by omega)]; exact hb4 c w

/-- The need of the labels stage. -/
def l2wlNeed {ps : PlanStage} (Q : L2WBVPre ps) (sC kC : ℕ) (pars : List ℕ) : Need :=
  ⟨Q.word pars+(l2wpNeed pars).word+100,
    Q.scratch pars+8*polyBound sC kC pars+12+(l2wpNeed pars).cells,Q.depth pars+7⟩

theorem l2wlNeed_poly {ps : PlanStage} (Q : L2WBVPre ps) (sC kC : ℕ) :
    PolyNeedN (l2wlNeed Q sC kC) := by
  obtain ⟨s₁,k₁,h₁⟩ := Q.word_poly
  obtain ⟨s₂,k₂,h₂⟩ := Q.scratch_poly
  obtain ⟨s₃,k₃,h₃⟩ := Q.depth_poly
  obtain ⟨s₄,k₄,h₄⟩ := l2wpNeed_poly
  set S := max (max (max s₁ s₂) (max s₃ s₄)) sC with hS
  set K := max (max (max k₁ k₂) (max k₃ k₄)) kC with hK
  refine ⟨S+7,K,fun pars => ?_⟩
  have m1 := polyBound_mono (show s₁ ≤ S by omega) (show k₁ ≤ K by omega) pars
  have m2 := polyBound_mono (show s₂ ≤ S by omega) (show k₂ ≤ K by omega) pars
  have m3 := polyBound_mono (show s₃ ≤ S by omega) (show k₃ ≤ K by omega) pars
  have m4 := polyBound_mono (show s₄ ≤ S by omega) (show k₄ ≤ K by omega) pars
  have m5 := polyBound_mono (show sC ≤ S by omega) (show kC ≤ K by omega) pars
  have e1 := h2Q_polyBound_succ S K pars
  have e2 : polyBound (S+2) K pars = 2*polyBound (S+1) K pars := h2Q_polyBound_succ (S+1) K pars
  have e3 : polyBound (S+3) K pars = 2*polyBound (S+2) K pars := h2Q_polyBound_succ (S+2) K pars
  have e4 : polyBound (S+4) K pars = 2*polyBound (S+3) K pars := h2Q_polyBound_succ (S+3) K pars
  have e5 : polyBound (S+5) K pars = 2*polyBound (S+4) K pars := h2Q_polyBound_succ (S+4) K pars
  have e6 : polyBound (S+6) K pars = 2*polyBound (S+5) K pars := h2Q_polyBound_succ (S+5) K pars
  have e7 : polyBound (S+7) K pars = 2*polyBound (S+6) K pars := h2Q_polyBound_succ (S+6) K pars
  have hp1 := h2Q_polyBound_pos S K pars
  have := h₁ pars; have := h₂ pars; have := h₃ pars
  obtain ⟨b₁,b₂,b₃⟩ := h₄ pars
  refine ⟨?_,?_,?_⟩ <;> simp only [l2wlNeed] <;> omega

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_EmitLabelsDone` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 emit, labels: `frontierL2WE_labels_done`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem frontierL2WE_labels_done : type_of% @APSPResearch.Frontier.frontierL2WE_labels := by
  intro ps
  obtain ⟨Q⟩ := frontierL2WBV_prelude_done ps
  obtain ⟨sC,kC,hCells⟩ := l2wep_cells ps.pairC
  obtain ⟨K,N,g,hClock⟩ := l2wl_clock ps Q.C
  refine ⟨{
    lib := l2wlWLib Q
    entry := 0
    K := K
    N := N
    g := g
    need := l2wlNeed Q sC kC
    need_poly := l2wlNeed_poly Q sC kC
    spec := ?_ }⟩
  intro base P hInst lim d x _ hp hn source plan gh mem live r fr hPre hOk
  obtain ⟨hLaid,hlay,pr,bt,D,hRec,hRecL,hrfr,hprl,hpr,hPlan,hPan⟩ := hPre
  obtain ⟨hBody,hCp,hInstQ,hInstL⟩ := l2wlWLib_installed Q hInst
  have hPG : PlanGood x hp plan ps.pairC := hLaid.1.2.2.1
  have hOut : (outer x hp = 0 ∧ D = []) ∨ ∃ (_ : NeZero (outer x hp)) (hW : l2Win x hp ≤ outer x hp),
      L2WPlanGood x hp hn source plan hW D := by
    rcases hPan with h|⟨i,hW,hG,-⟩
    · exact Or.inl h
    · exact Or.inr ⟨i,hW,hG⟩
  have hDc := hCells x hp hn source plan D hPG hOut
  obtain ⟨⟨hIn,-,-,hFree⟩,-,-,hStop,-⟩ := id hLaid
  have hs : 1 ≤ x.s := hIn.pre.2.1
  have hFit := hIn.guard.2
  set pars := foldedScratchOracleTask.pars x with hpars
  have hW := hOk.word
  have hC := hOk.cells
  have hSp := hOk.space
  have hDp := hOk.depth
  simp only [l2wlNeed] at hW hC hDp
  have hDlen : D.length ≤ polyBound sC kC pars := by omega
  have hlayfr : gh.lay+11 ≤ fr := by omega
  have hQ := Q.spec (base+2) P hInstQ lim (d+1) x hp source plan gh mem live fr hLaid hlayfr
    (show d+1+Q.depth pars ≤ lim.depth by omega) (show fr+Q.scratch pars ≤ lim.space by omega) hSp
    (show ((Q.word pars : ℕ) : ℤ) ≤ lim.word by have := hW; push_cast at this; omega)
  obtain ⟨tab,hSegP,hSpP,hpt,htr,hSpT,hJ⟩ := hPlan
  have hEd : (l2wpNeed pars).depth = 5 := rfl
  have hOkE : ∀ f, fr ≤ f → f ≤ fr+Q.scratch pars →
      (l2wpNeed pars).Ok lim (f+12+8*D.length) (d+1) := fun f h1 h2 =>
    ⟨by have := hW; push_cast at this; omega,by omega,hSp,by omega⟩
  have hfit : ∀ f, f ≤ fr+Q.scratch pars → f+12+8*D.length ≤ lim.space := fun f h2 => by omega
  have hwrap := l2wl_wrap_iends (ps := ps) (P := P) (pQ := base+2+Q.entry) (pC := base+1)
    (b := base+2+(Q.lib (base+2)).length) (lim := lim) (d := d) (x := x) (hp := hp) (hn := hn)
    (source := source) (plan := plan) (gh := gh) (mem := mem) (live := live) (r := r) (fr := fr)
    (pr := pr) (bt := bt) (tab := tab) (Tq := Q.C*(l2wbvPreWork x hp+x.n^2*(Nat.log 2 x.n+1)^2+1))
    (scr := Q.scratch pars) (D := D) hCp hInstL (by omega) hLaid hlay hRec hRecL hrfr hprl hpr
    hSegP hSpP hpt htr hSpT hQ
    hOkE hfit hSp (by have := hW; push_cast at this; omega)
  obtain ⟨σ',t,r',hExec,ht,f,srt,xi,hf1,hf2,post⟩ := hwrap
  unfold L2wlWrapPost at post
  dsimp only at post
  obtain ⟨hl0,hlow,hsub,hseg,hdn,hlab,hcl,hseg2,htab,hd5,hdT,hELge⟩ := post
  have hroom : (l2wpCfgOf x hp (f+12+8*D.length) srt xi).EL+(Nat.log 2 (x.U+1)+2)+6 ≤
      (f+12+8*D.length)+(l2wpNeed pars).cells :=
    l2wl_room (hn := hn) hIn (srt := srt) (xi := xi) (hOkE f hf1 hf2)
  have hlr : gh.lay+11 ≤ r := hlay
  refine ⟨_,by simpa using hBody,σ',t,r',(l2wpCfgOf x hp (f+12+8*D.length) srt xi).EL,
    (l2wpCfgOf x hp (f+12+8*D.length) srt xi).EL+6,
    ht.trans (hClock x hp hn source plan D hs hFit hPG hOut),hExec,hl0,by omega,by omega,
    ?_,?_,?_,hlow,?_⟩
  · show _ ≤ fr+(Q.scratch pars+8*polyBound sC kC pars+12+(l2wpNeed pars).cells)
    omega
  · simpa using hseg 0 (by simp)
  · simpa using hdn 0 (le_refl _) (by norm_num)
  have hrE : r ≤ (l2wpCfgOf x hp (f+12+8*D.length) srt xi).EL := by omega
  refine ⟨frontierL2Bd_laidTransport hLaid (fun z hz => hlow z (by omega)) hsub,by omega,
    f+7,bt,(l2wpCfgOf x hp (f+12+8*D.length) srt xi).E,D,hseg,hdn,le_rfl,?_⟩
  refine ⟨by omega,by omega,?_,?_,?_⟩
  · -- the plan copy
    refine ⟨f+12,hseg2,hd5,by omega,by omega,hdT,fun j => ?_⟩
    obtain ⟨rp,cp,gp,hS,hR,hC,hG,b1,b2,b3,s1,s2,s3⟩ := hJ j
    have hj := j.isLt
    have hG10 : (l2wGroupWords D[j].grp).length = 10 := by simp [l2wGroupWords]
    refine ⟨rp,cp,gp,fun t ht => ?_,fun a => ?_,fun b => ?_,fun t ht => ?_,by omega,by omega,by omega,
      fun i h1 h2 => hsub (s1 i h1 h2),fun i h1 h2 => hsub (s2 i h1 h2),fun i h1 h2 => hsub (s3 i h1 h2)⟩
    · simp only [List.length_cons,List.length_nil] at ht
      have := hS t (by simp; omega)
      rw [show f+12+8*j.val+t = f+12+(8*j.val+t) by ring,htab _ (by omega),
        show tab+(8*j.val+t) = tab+8*j.val+t by ring]
      exact this
    · rw [hlow _ (by have := a.isLt; omega)]; exact hR a
    · intro t ht
      have hb := b.isLt
      rw [hlow _ (by simp only [List.length_cons,List.length_nil] at ht; omega)]
      exact hC b t ht
    · rw [hlow _ (by rw [hG10] at ht; omega)]
      exact hG t ht
  · exact l2wlPanelsAt_mono hPan (fun z hz => hlow z (by omega)) (fun z hz => hsub hz) hrE
  · refine ⟨hlab,le_rfl,fun i h1 h2 => ?_⟩
    have h2' : i.toNat < 2*(x.n*x.n) := by
      have : ((2*(x.n*x.n) : ℕ) : ℤ) = 2*((x.n*x.n : ℕ) : ℤ) := by push_cast; ring
      have h3 : i < ((2*(x.n*x.n) : ℕ) : ℤ) := by push_cast at h2 ⊢; exact h2
      omega
    have := hcl (i.toNat/2) (by omega) (i.toNat%2) (by omega)
    rwa [show ((((l2wpCfgOf x hp (f+12+8*D.length) srt xi).E+2*(i.toNat/2)+i.toNat%2 : ℕ)) : ℤ) =
      ((l2wpCfgOf x hp (f+12+8*D.length) srt xi).E : ℤ)+i by push_cast; omega] at this

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierL2WE_labels_done

end

/-! ### merged from `FrontierL2_Build_EmitLabels` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 emit, labels (native M): STATUS NOTE

`frontierL2WE_labels_done : type_of% @frontierL2WE_labels` is proved in `EmitLabelsDone`.

Structure: the wrapper `l2wlWrapBody` (`EmitLabelsWrapCode`, `EmitLabelsWrapRun`) runs the proved
prelude `L2WBVPre` (recomputes `srt`, `xi`), copies the plan header and job table above its scratch
(`copy_imeets`; the new plan record has first word the new record), writes the record
`[fr1, srt, xi, lay, B, pr', bt]`, runs the label entry `l2wl_entry_iends` (the IPairs library with a
label pair body: `EmitLabelsCode`, `Math`, `Tail`, `Pair`, `Loops`, `Emit`, `Room`, `Entry`), and
sets the header word. `EmitLabelsClock` is the clock, `EmitLabelsStage` the need and the
monotonicity of the panels.
-/

end

/-! ### merged from `FrontierH2_Q3_MargM11Fmt` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg M11 `driver`: the program (sub-skeleton, `m11d_`/`h2q3m11` prefixes)

STATUS: program only (compiles); proofs of the blocks are not yet written. Plan:

Registers: frame `0 b, 1 r₀, 2 fr₀`. Loaded `3 rd, 4 ra, 5 geo, 6 pol, 7 F, 8 T, 9 L, 10 NC,`
`11 ng, 12 grp, 13 cols, 15 nmax`. Computed `21 dg = fr₀+10+T·F, 35 K = F(L+1), 16 grp' = dg+K,`
`17 us = grp'+4ng, 18 a₀ = us+F·ctxW, 22 Σkeys, 19 w = a₀+cols·Σkeys`. Loop state
`36 τ, 37 code, 38 s, 39 a`; temps `28 i, 30 carry, 40 s₁, 41 f, 42 u, 43 tmp, 44 go, 45 ret`.
(`15 nmax, 21 dg, 35 K, 28, 30` are the registers of the reused odometer lemma `h2q3s7c_odo`.)

Layout from `fr₀`: globals `[fr₀, dg)`, digits `[dg, grp')` (G5), group records `[grp', us)`, unit
contexts `[us, a₀)`, values `[a₀, w)`, then the run workspace at `w` (also the `ctx` scratch).
`valid` is never called: a record's class is valid by `H2Q3ODescOK`.
The invariant of the (τ, code) loop: `s = #{s' | key s' < τ·NC+code}` (records sorted),
digits `= h2Q3ClsOf code` (at `code = NC` the digits are again `0`, so no reset per `τ`),
`a = a₀ + Σ_{s'<s} keys·cols`, the group records and values of `s' < s` are done.
-/

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

/-- The loads and the computed addresses. -/
def h2q3m11Load : Stmt :=
  .set 3 (M (v 1 +' k 1)) ;; .set 4 (M (v 3 +' k 1)) ;; .set 5 (M (v 3 +' k 3)) ;;
  .set 6 (M (v 1 +' k 5)) ;; .set 7 (M (v 5)) ;; .set 8 (M (v 5 +' k 1)) ;;
  .set 9 (M (v 5 +' k 2)) ;; .set 15 (M (v 5 +' k 3)) ;; .set 10 (M (v 6)) ;;
  .set 11 (M (v 1 +' k 7)) ;; .set 12 (M (v 1 +' k 8)) ;; .set 13 (M (v 4 +' k 4)) ;;
  .set 21 ((v 2 +' k 10) +' (v 8 *' v 7)) ;; .set 35 ((v 7 *' v 9) +' v 7) ;;
  .set 16 (v 21 +' v 35) ;; .set 17 (v 16 +' (k 4 *' v 11)) ;;
  .set 18 (v 17 +' (v 7 *' ((v 9 *' k 3) +' k 14)))

/-- The record `[fr', r₀, grp']` at `r'` (register `0`). -/
def h2q3m11Rec : Stmt :=
  .store (v 0) (v 0 +' k 3) ;; .store (v 0 +' k 1) (v 1) ;; .store (v 0 +' k 2) (v 16)

/-- `Σ keys·cols` over the records (register `22`; each partial sum is at most the cells), then
`w = a₀+Σ keys·cols`; the digits are zeroed. -/
def h2q3m11Sum : Stmt :=
  .set 22 (k 0) ;;
  Stmt.for 28 (v 11) (.set 43 (M ((v 12 +' (k 5 *' v 28)) +' k 2)) ;; .set 22 (v 22 +' (v 43 *' v 13))) ;;
  .set 19 (v 18 +' v 22) ;;
  Stmt.for 28 (v 35) (.store (v 21 +' v 28) (k 0)) ;;
  .set 38 (k 0) ;; .set 39 (v 18)

/-- The run end: records `s₁ > s` with the same descriptor `(τ, code)`. -/
def h2q3m11Scan : Stmt :=
  .set 40 (v 38 +' k 1) ;; .set 44 (k 1) ;;
  .while (v 44 =' k 1)
    (.ite (v 40 <' v 11)
      (.set 43 (M ((v 12 +' (k 5 *' v 40)) +' k 3)) ;;
        .ite (M (v 43) =' v 36)
          (.ite (M (v 43 +' k 1) =' v 37) (.set 40 (v 40 +' k 1)) (.set 44 (k 0)))
          (.set 44 (k 0)))
      (.set 44 (k 0)))

/-- A class with records: contexts of every unit, the run end, `run`. -/
def h2q3m11Match (ctx run : ℕ) : Stmt :=
  Stmt.for 41 (v 7) (.set 42 (v 17 +' (v 41 *' ((v 9 *' k 3) +' k 14))) ;;
    .call ctx [v 2, v 36, v 37, v 41, v 42, v 19, v 21] 45) ;;
  h2q3m11Scan ;;
  .call run [v 1, v 38, v 40, v 17, v 16, v 39, v 19] 39 ;;
  .set 38 (v 40)

/-- One class code: the match test, then the odometer step. -/
def h2q3m11Step (ctx run : ℕ) : Stmt :=
  .ite (v 38 <' v 11)
    (.set 43 (M ((v 12 +' (k 5 *' v 38)) +' k 3)) ;;
      .ite (M (v 43) =' v 36)
        (.ite (M (v 43 +' k 1) =' v 37) (h2q3m11Match ctx run) .skip)
        .skip)
    .skip ;;
  .set 30 (k 1) ;; Stmt.for 28 (v 35) h2q3s7cOdoStep

/-- The main part (`T > 0`). -/
def h2q3m11Main (glob ctx run : ℕ) : Stmt :=
  h2q3m11Load ;; .call glob [v 1, v 2] 29 ;; h2q3m11Sum ;;
  Stmt.for 36 (v 8) (Stmt.for 37 (v 10) (h2q3m11Step ctx run)) ;;
  .set 0 (v 19) ;; h2q3m11Rec

/-- The stage body. `T = 0`: the record at `fr₀` (no groups). -/
def h2q3m11Body (glob ctx run : ℕ) : Stmt :=
  .set 1 (v 1) ;; .set 8 (M (M (M (v 1 +' k 1) +' k 3) +' k 1)) ;;
  .ite (v 8 =' k 0)
    (.set 0 (v 2) ;; .set 16 (v 2) ;; h2q3m11Rec)
    (h2q3m11Main glob ctx run)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM11Parts` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg M11 `driver`: leaves and the proved composition (`m11d_`/`h2q3m11` prefixes)

`h2Q3M_m11_driver_of_parts : type_of% @h2Q3M_m11_driver` is proved below from the leaves
(the program is `h2q3m11Body`, FrontierH2_Q3_MargM11Fmt).

The state between the blocks: `H2q3m11Regs` (the fixed registers after LOAD), `H2q3m11St j dc`
(the loop state: cursor `38 = S j`, value pointer `39 = a₀+Tot j`, digits of `dc` at `dg`, the
records `s` with `key s < j` done). `key s = desc₀·NC+desc₁` read in the initial memory `mem`
(records are sorted by key, `m11d_keys`). The memory below `fr₀` never changes; the bank cells of
the values are read in `mem`.

Leaves (each self-contained):
* `m11d_head` (S): the `T` read before the `ite`.
* `m11d_load` (M): LOAD and the `glob` call.
* `m11d_sum` (M): `Σ keys·cols`, `w`, digit zeroing → `St 0 0`.
* `m11d_scan` (S): the run-end scan (abstract descriptor pointers).
* `m11d_match` (M): `ctx` loop, scan, `run` → `St (j+1) code`.
* `m11d_step` (M): match test, `match`, odometer (`h2q3s7c_odo`) → `St (j+1) (code+1)`.
* `m11d_loops` (M): the two `for` loops (`IEnds.forSum`) → `St (T·NC) 0`.
* `m11d_rec` (M): the record `[rr+3, r₀, gp]` and `H2Q3MVals`.
* `m11d_keys` (M, math): keys `< T·NC`, sortedness (`key s < j ↔ s < S j`), decoding.
* `m11d_frame` (S): `o.Rec`, `BankWord` and the bank cells persist.
* `m11d_lay` (S, arith): `w+3`, `w+Ws ≤ fr₀+FillCells`.
* `m11d_time` (M, arith): the clock sum.

STATUS: composition proved; all leaves open.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-! ## Layout, keys, states -/

section Defs

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3MObj C x hp)

/-- The digits `dg = fr₀+10+T·F` (after the globals). -/
def h2q3m11DG : ℕ := o.fr₀+10+o.T*o.F
/-- The digit count `K = F(L+1)`. -/
def h2q3m11K : ℕ := o.F*(o.L+1)
/-- The group records `grp' = dg+K`. -/
def h2q3m11Gp : ℕ := h2q3m11DG o+h2q3m11K o
/-- The unit contexts `us = grp'+4ng`. -/
def h2q3m11Us : ℕ := h2q3m11Gp o+4*o.ng
/-- The values `a₀ = us+F·ctxW`. -/
def h2q3m11A0 : ℕ := h2q3m11Us o+o.F*h2Q3SCtxW o.L
/-- The workspace `w = a₀+Σ keys·cols`. -/
def h2q3m11W : ℕ := h2q3m11A0 o+∑ s, o.O.keys (o.gs s)*o.D.cols

/-- The key `τ·NC+code` of record `s` (its descriptor in `mem`). -/
def h2q3m11Key (mem : ℕ → ℤ) (s : Fin o.ng) : ℕ :=
  (mem (o.descPtr s)).toNat*o.NC+(mem (o.descPtr s+1)).toNat

/-- The records of key `< j`. -/
def h2q3m11Lo (mem : ℕ → ℤ) (j : ℕ) : Finset (Fin o.ng) :=
  Finset.univ.filter fun s => h2q3m11Key o mem s < j

/-- The cursor: the number of records of key `< j`. -/
def h2q3m11S (mem : ℕ → ℤ) (j : ℕ) : ℕ := (h2q3m11Lo o mem j).card

/-- The values of the records of key `< j`. -/
def h2q3m11Tot (mem : ℕ → ℤ) (j : ℕ) : ℕ :=
  ∑ s ∈ h2q3m11Lo o mem j, o.O.keys (o.gs s)*o.D.cols

/-- The fixed registers after LOAD. -/
def H2q3m11Regs (σ : State) : Prop :=
  σ.loc 1 = (o.r₀ : ℤ) ∧ σ.loc 2 = (o.fr₀ : ℤ) ∧ σ.loc 7 = (o.F : ℤ) ∧ σ.loc 8 = (o.T : ℤ) ∧
  σ.loc 9 = (o.L : ℤ) ∧ σ.loc 10 = (o.NC : ℤ) ∧ σ.loc 11 = (o.ng : ℤ) ∧ σ.loc 12 = (o.grp : ℤ) ∧
  σ.loc 13 = (o.D.cols : ℤ) ∧ σ.loc 15 = (o.nmax : ℤ) ∧ σ.loc 16 = (h2q3m11Gp o : ℤ) ∧
  σ.loc 17 = (h2q3m11Us o : ℤ) ∧ σ.loc 18 = (h2q3m11A0 o : ℤ) ∧ σ.loc 21 = (h2q3m11DG o : ℤ) ∧
  σ.loc 35 = (h2q3m11K o : ℤ)

open Classical in
/-- Record `s` is done (values in `[a₀, hi)`, bank cells read in `mem`). -/
def H2q3m11Done (mem μ : ℕ → ℤ) (r : Set ℤ) (hi : ℕ) (vp : Fin o.ng → ℕ) (s : Fin o.ng) : Prop :=
  Seg μ (h2q3m11Gp o+4*s.val) [(o.O.tag (o.gs s) : ℤ),(o.O.entry (o.gs s) : ℤ),
    (o.O.keys (o.gs s) : ℤ),(vp s : ℤ)] ∧ oracleLightDenseSpan r (h2q3m11Gp o+4*s.val) 4 ∧
  H2Q3SIn r (h2q3m11A0 o) hi (vp s) (o.O.keys (o.gs s)*o.D.cols) ∧
  ∀ (k : o.O.K (o.gs s)) (cc : Fin o.D.cols),
    μ (vp s+(o.slot (o.gs s) k).val*o.D.cols+cc.val) =
      alignedCompressedOwnerValue o.O.copied o.O.key
        (fun β => mem (o.D.cell (o.O.tag (o.gs s)) (o.D.rank β).val cc.val)) (o.gs s) k

/-- The memory of the loop state: below `fr₀` as `mem`, the globals, the digits of `dc`, and the
records of key `< j` done. -/
def H2q3m11Mem (mem : ℕ → ℤ) (live : Set ℤ) (j dc : ℕ) (μ : ℕ → ℤ) (r : Set ℤ) : Prop :=
  (∀ y < o.fr₀, μ y = mem y) ∧ live ⊆ r ∧
  H2Q3SGlobAt C o.G o.sel o.NC μ r o.fr₀ (h2q3m11DG o) ∧
  (∀ e < h2q3m11K o, μ (h2q3m11DG o+e) = ((dc/(o.nmax+1)^e % (o.nmax+1) : ℕ) : ℤ) ∧
    ((h2q3m11DG o+e : ℕ) : ℤ) ∈ r) ∧
  ∃ vp : Fin o.ng → ℕ, ∀ s ∈ h2q3m11Lo o mem j,
    H2q3m11Done o mem μ r (h2q3m11A0 o+h2q3m11Tot o mem j) vp s

/-- The loop state at key bound `j` with digits of `dc`. -/
def H2q3m11St (mem : ℕ → ℤ) (live : Set ℤ) (j dc : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  H2q3m11Regs o σ ∧ σ.loc 19 = (h2q3m11W o : ℤ) ∧ σ.loc 38 = (h2q3m11S o mem j : ℤ) ∧
  σ.loc 39 = ((h2q3m11A0 o+h2q3m11Tot o mem j : ℕ) : ℤ) ∧ H2q3m11Mem o mem live j dc σ.mem r

/-! ### Clocks -/

/-- LOAD and `glob`. -/
def h2q3m11LoadT (c1 : ℕ) : ℕ := 300+c1*(o.T*(h2QSites x hp+o.F+1)+1)

/-- SUM. -/
def h2q3m11SumT : ℕ := 40*o.ng+40*h2q3m11K o+60

/-- One `ctx` call (the `H2Q3SClassSpec` clock without `c`). -/
def h2q3m11CtxC (τ : Fin o.T) (f : Fin o.F) : ℕ :=
  (o.F+1)*((o.G.fam τ).L+2)+(((o.G.fam τ).U f).n+((o.G.fam τ).U f).L+2)^3

/-- The run of key `τ·NC+code` (the `H2Q3MRunSpec` clock without `c`). -/
def h2q3m11RunB (mem : ℕ → ℤ) (τ : Fin o.T) (code : ℕ) : ℕ :=
  (o.L+2)^3*h2Q3MClassW C o.G o.sel o.smp τ (h2Q3ClsOf (o.G.fam τ) code)*(o.D.tags*o.D.cols)+
    ∑ s ∈ Finset.univ.filter (fun s : Fin o.ng => h2q3m11S o mem (τ.val*o.NC+code) ≤ s.val ∧
      s.val < h2q3m11S o mem (τ.val*o.NC+code+1)), ((o.F+1)*o.O.keys (o.gs s)*o.D.cols+1)+1+
    ∑ f, h2Q3SUW ((o.G.fam τ).U f)

/-- MATCH. -/
def h2q3m11MatchT (mem : ℕ → ℤ) (c7a c10 : ℕ) (τ : Fin o.T) (code : ℕ) : ℕ :=
  ∑ f, (c7a*h2q3m11CtxC o τ f+40)+
    50*(h2q3m11S o mem (τ.val*o.NC+code+1)-h2q3m11S o mem (τ.val*o.NC+code))+
    c10*h2q3m11RunB o mem τ code+100

/-- One class code (STEP). -/
def h2q3m11StepT (mem : ℕ → ℤ) (c7a c10 : ℕ) (τ : Fin o.T) (code : ℕ) : ℕ :=
  40*h2q3m11K o+60+(if h2q3m11S o mem (τ.val*o.NC+code) < h2q3m11S o mem (τ.val*o.NC+code+1)
    then h2q3m11MatchT o mem c7a c10 τ code else 0)

/-- The two loops. -/
def h2q3m11LoopT (mem : ℕ → ℤ) (c7a c10 : ℕ) : ℕ :=
  ∑ τ : Fin o.T, (∑ code ∈ Finset.range o.NC, (h2q3m11StepT o mem c7a c10 τ code+10)+20)+20

end Defs

/-! ## The static hypotheses of the driver -/

/-- The hypotheses of `H2Q3MDriverSpec` (other than the depth). -/
def H2q3m11Hyp (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (Mn : H2MMenu) (ε : ℝ) (ps : PlanStage)
    (lim : Limits) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3MObj C x hp)
    (mem : ℕ → ℤ) (live : Set ℤ) : Prop :=
  H2Q3MEnv C Q Nb Mn ε ps lim o mem live ∧ Std lim ∧
  o.fr₀+h2Q3MFillCells o.G C o.sel o.smp o.O o.ng ≤ lim.space ∧
  (((5^(h2QSites x hp+1) : ℕ) : ℤ) ≤ lim.word) ∧ H2Q3MBankWord o.D mem lim ∧
  (0 < o.T → ((h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) o.L : ℕ) : ℤ) ≤ lim.word)

/-! ## Leaves -/

section Leaves

variable (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (Mn : H2MMenu) (ε : ℝ) (ps : PlanStage)

/-- (S) **HEAD**: `.set 1 (v 1) ; .set 8 T` (the path `r₀+1 → rd → rd+3 → geo → geo+1`), then `s`. -/
theorem m11d_head : ∀ (lim : Limits) (P : Program) (d : ℕ) {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ) (b : ℕ) (s : Stmt) (T : ℕ)
    (Qd : State → Set ℤ → Prop), H2q3m11Hyp C Q Nb Mn ε ps lim o mem live → 30 ≤ T →
    (∀ σ' : State, σ'.loc 0 = (b : ℤ) → σ'.loc 1 = (o.r₀ : ℤ) → σ'.loc 2 = (o.fr₀ : ℤ) →
      σ'.loc 8 = (o.T : ℤ) → σ'.mem = mem → IEnds lim P d s σ' live (T-30) Qd) →
    IEnds lim P d (.set 1 (v 1) ;; .set 8 (M (M (M (v 1 +' k 1) +' k 3) +' k 1)) ;; s)
      ⟨frame [(b : ℤ),(o.r₀ : ℤ),(o.fr₀ : ℤ)], mem⟩ live T Qd := by
  sorry

/-- (M) **LOAD** and the `glob` call (`T > 0`), then `s`. -/
theorem m11d_load : ∀ (A : H2Q3MAddr) (P : Program) (c1 : ℕ) (lim : Limits) (d : ℕ)
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3MObj C x hp) (mem : ℕ → ℤ)
    (live : Set ℤ) (σ : State) (s : Stmt) (T : ℕ) (Qd : State → Set ℤ → Prop),
    H2Q3MGlobSpec C Q Nb Mn ε ps c1 A P → H2q3m11Hyp C Q Nb Mn ε ps lim o mem live →
    d+6 ≤ lim.depth → 0 < o.T → σ.loc 1 = (o.r₀ : ℤ) → σ.loc 2 = (o.fr₀ : ℤ) → σ.mem = mem →
    h2q3m11LoadT o c1 ≤ T →
    (∀ σ' r', H2q3m11Regs o σ' → live ⊆ r' →
      (∀ y, (y < o.fr₀ ∨ h2q3m11DG o ≤ y) → σ'.mem y = mem y) →
      H2Q3SGlobAt C o.G o.sel o.NC σ'.mem r' o.fr₀ (h2q3m11DG o) →
      IEnds lim P d s σ' r' (T-h2q3m11LoadT o c1) Qd) →
    IEnds lim P d (h2q3m11Load ;; .call A.glob [v 1, v 2] 29 ;; s) σ live T Qd := by
  sorry

/-- (M) **SUM**: `22 := Σ keys·cols` (records `grp+5t+2`), `19 := a₀+22`, digits `[dg, dg+K) := 0`,
`38 := 0`, `39 := a₀`. -/
theorem m11d_sum : ∀ (lim : Limits) (P : Program) (d : ℕ) {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ) (σ : State) (r : Set ℤ),
    H2q3m11Hyp C Q Nb Mn ε ps lim o mem live → 0 < o.T → H2q3m11Regs o σ → live ⊆ r →
    (∀ y < o.fr₀, σ.mem y = mem y) → H2Q3SGlobAt C o.G o.sel o.NC σ.mem r o.fr₀ (h2q3m11DG o) →
    IEnds lim P d h2q3m11Sum σ r (h2q3m11SumT o) (H2q3m11St o mem live 0 0) := by
  sorry

/-- (S) **SCAN**: from `38 = s`, the first `t > s` whose descriptor (pointer `dp t` at `grp+5t+3`)
is not `(36, 37)`, or `ng`. -/
theorem m11d_scan : ∀ (lim : Limits) (P : Program) (d : ℕ) (σ : State) (r : Set ℤ)
    (ng grp s s₁ : ℕ) (τ code : ℤ) (dp : ℕ → ℕ), Std lim →
    σ.loc 11 = (ng : ℤ) → σ.loc 12 = (grp : ℤ) → σ.loc 36 = τ → σ.loc 37 = code →
    σ.loc 38 = (s : ℤ) → grp+5*ng ≤ lim.space →
    (∀ t < ng, σ.mem (grp+5*t+3) = (dp t : ℤ) ∧ ((grp+5*t+3 : ℕ) : ℤ) ∈ r ∧ dp t+1 < lim.space ∧
      ((dp t : ℕ) : ℤ) ∈ r ∧ ((dp t+1 : ℕ) : ℤ) ∈ r) →
    s < s₁ → s₁ ≤ ng →
    (∀ t, s < t → t < ng → ((σ.mem (dp t) = τ ∧ σ.mem (dp t+1) = code) ↔ t < s₁)) →
    IEnds lim P d h2q3m11Scan σ r (50*(s₁-s)+30) fun σ' r' =>
      σ'.mem = σ.mem ∧ r' = r ∧ σ'.loc 40 = (s₁ : ℤ) ∧
      ∀ y, y ≠ 40 → y ≠ 43 → y ≠ 44 → σ'.loc y = σ.loc y := by
  sorry

/-- (M) **MATCH**: key `j = τ·NC+code` has records `[S j, S (j+1))`: `ctx` for every unit
(`u = us+f·ctxW`, scratch `w`, the units' contexts framed to `top = a₀`), SCAN, `run`
(`[r₀, S j, S (j+1), us, grp', a, w]`), `38 := S (j+1)`. -/
theorem m11d_match : ∀ (A : H2Q3MAddr) (P : Program) (c7a c10 : ℕ) (lim : Limits) (d : ℕ)
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3MObj C x hp) (mem : ℕ → ℤ)
    (live : Set ℤ) (τ : Fin o.T) (code : ℕ) (σ : State) (r : Set ℤ),
    H2Q3SClassSpec C c7a A.toS P → H2Q3MRunSpec C Q Nb Mn ε ps c10 A P →
    H2q3m11Hyp C Q Nb Mn ε ps lim o mem live → d+6 ≤ lim.depth → code < o.NC →
    σ.loc 36 = (τ.val : ℤ) → σ.loc 37 = (code : ℤ) →
    H2q3m11St o mem live (τ.val*o.NC+code) code σ r →
    h2q3m11S o mem (τ.val*o.NC+code) < h2q3m11S o mem (τ.val*o.NC+code+1) →
    IEnds lim P d (h2q3m11Match A.ctx A.run) σ r (h2q3m11MatchT o mem c7a c10 τ code)
      fun σ' r' => σ'.loc 36 = (τ.val : ℤ) ∧ σ'.loc 37 = (code : ℤ) ∧
        H2q3m11St o mem live (τ.val*o.NC+code+1) code σ' r' := by
  sorry

/-- (M) **STEP**: one class code: the match test on record `38`, MATCH (`m11d_match`) if the key
`τ·NC+code` has records, then the odometer (`h2q3s7c_odo`). -/
theorem m11d_step : ∀ (A : H2Q3MAddr) (P : Program) (c7a c10 : ℕ) (lim : Limits) (d : ℕ)
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3MObj C x hp) (mem : ℕ → ℤ)
    (live : Set ℤ) (τ : Fin o.T) (code : ℕ) (σ : State) (r : Set ℤ),
    H2Q3SClassSpec C c7a A.toS P → H2Q3MRunSpec C Q Nb Mn ε ps c10 A P →
    H2q3m11Hyp C Q Nb Mn ε ps lim o mem live → d+6 ≤ lim.depth → code < o.NC →
    σ.loc 36 = (τ.val : ℤ) → σ.loc 37 = (code : ℤ) →
    H2q3m11St o mem live (τ.val*o.NC+code) code σ r →
    IEnds lim P d (h2q3m11Step A.ctx A.run) σ r (h2q3m11StepT o mem c7a c10 τ code)
      fun σ' r' => σ'.loc 36 = (τ.val : ℤ) ∧ σ'.loc 37 = (code : ℤ) ∧
        H2q3m11St o mem live (τ.val*o.NC+code+1) (code+1) σ' r' := by
  sorry

/-- (M) **LOOPS**: `for τ < T, for code < NC, STEP` (`IEnds.forSum` twice; between `τ`s the
digits of `NC = (nmax+1)^K` are those of `0`). -/
theorem m11d_loops : ∀ (A : H2Q3MAddr) (P : Program) (c7a c10 : ℕ) (lim : Limits) (d : ℕ)
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3MObj C x hp) (mem : ℕ → ℤ)
    (live : Set ℤ) (σ : State) (r : Set ℤ),
    H2Q3SClassSpec C c7a A.toS P → H2Q3MRunSpec C Q Nb Mn ε ps c10 A P →
    H2q3m11Hyp C Q Nb Mn ε ps lim o mem live → d+6 ≤ lim.depth → 0 < o.T →
    H2q3m11St o mem live 0 0 σ r →
    IEnds lim P d (Stmt.for 36 (v 8) (Stmt.for 37 (v 10) (h2q3m11Step A.ctx A.run))) σ r
      (h2q3m11LoopT o mem c7a c10) (H2q3m11St o mem live (o.T*o.NC) 0) := by
  sorry

open Classical in
/-- (M) **REC**: the record `[rr+3, r₀, gp]` at `rr = loc 0` and `H2Q3MVals`, from the records
at `gp` (values below `rr`, bank cells read in `mem`). -/
theorem m11d_rec : ∀ (lim : Limits) (P : Program) (d : ℕ) (x : OracleInst) [NeZero x.p]
    (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (o : H2Q3MObj C x hp) (mem : ℕ → ℤ)
    (live : Set ℤ) (σ : State) (r : Set ℤ) (rr gp : ℕ),
    o.Rec Q Nb Mn ε ps lim hn source plan b hb mem live → Std lim →
    σ.loc 0 = (rr : ℤ) → σ.loc 1 = (o.r₀ : ℤ) → σ.loc 16 = (gp : ℤ) →
    (∀ y < o.fr₀, σ.mem y = mem y) → live ⊆ r → o.fr₀ ≤ gp → gp+4*o.ng ≤ rr →
    rr+3 ≤ lim.space → (∑ s, o.O.keys (o.gs s)*o.D.cols) ≤ polyBound h2Q3VolK h2Q3VolK [x.n] →
    (∃ vp : Fin o.ng → ℕ, ∀ s, Seg σ.mem (gp+4*s.val) [(o.O.tag (o.gs s) : ℤ),
        (o.O.entry (o.gs s) : ℤ),(o.O.keys (o.gs s) : ℤ),(vp s : ℤ)] ∧
      oracleLightDenseSpan r (gp+4*s.val) 4 ∧ H2Q3SIn r 0 rr (vp s) (o.O.keys (o.gs s)*o.D.cols) ∧
      ∀ (k : o.O.K (o.gs s)) (cc : Fin o.D.cols),
        σ.mem (vp s+(o.slot (o.gs s) k).val*o.D.cols+cc.val) =
          alignedCompressedOwnerValue o.O.copied o.O.key
            (fun β => mem (o.D.cell (o.O.tag (o.gs s)) (o.D.rank β).val cc.val)) (o.gs s) k) →
    IEnds lim P d h2q3m11Rec σ r 40 fun σ' r' =>
      σ'.loc 0 = (rr : ℤ) ∧ σ'.mem rr = ((rr+3 : ℕ) : ℤ) ∧ ((rr : ℕ) : ℤ) ∈ r' ∧
      (∀ z < o.fr₀, σ'.mem z = mem z) ∧
      H2Q3MVals C Q Nb Mn ε ps lim x hp hn source plan b hb σ'.mem r' rr (rr+3) := by
  sorry

/-- (M, math) **KEYS**: every key is `< T·NC`; the records are sorted by key (`H2Q3ORoutesAt'`
order, codes `< NC`), so `key s < j ↔ s < S j`; a key `τ·NC+code` (`code < NC`) decodes to the
descriptor `(τ, code)` of a valid class `ClsOf code` with `ClsCode (ClsOf code) = code`. -/
theorem m11d_keys : ∀ (lim : Limits) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ), H2Q3MEnv C Q Nb Mn ε ps lim o mem live →
    (∀ s, h2q3m11Key o mem s < o.T*o.NC) ∧
    (∀ (j : ℕ) (s : Fin o.ng), s ∈ h2q3m11Lo o mem j ↔ s.val < h2q3m11S o mem j) ∧
    (∀ (τ : Fin o.T) (code : ℕ) (s : Fin o.ng), code < o.NC →
      (h2q3m11Key o mem s = τ.val*o.NC+code ↔
        mem (o.descPtr s) = (τ.val : ℤ) ∧ mem (o.descPtr s+1) = (code : ℤ))) ∧
    ∀ (τ : Fin o.T) (code : ℕ) (s : Fin o.ng), code < o.NC →
      h2q3m11Key o mem s = τ.val*o.NC+code →
      (o.G.fam τ).ValidCls o.D.anchor (h2Q3ClsOf (o.G.fam τ) code) ∧
      h2Q3ClsCode (o.G.fam τ) (h2Q3ClsOf (o.G.fam τ) code) = code := by
  sorry

/-- (S) **FRAME**: the routes record, the bank word bound and the bank cells persist when the
memory below `fr₀` is kept and the live set grows. -/
theorem m11d_frame : ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (o : H2Q3MObj C x hp) (mem μ : ℕ → ℤ) (live r : Set ℤ),
    o.Rec Q Nb Mn ε ps lim hn source plan b hb mem live → (∀ y < o.fr₀, μ y = mem y) →
    live ⊆ r →
    o.Rec Q Nb Mn ε ps lim hn source plan b hb μ r ∧
    (H2Q3MBankWord o.D mem lim → H2Q3MBankWord o.D μ lim) ∧
    ∀ (s : Fin o.ng) (β : o.D.Base) (cc : Fin o.D.cols),
      μ (o.D.cell (o.O.tag (o.gs s)) (o.D.rank β).val cc.val) =
        mem (o.D.cell (o.O.tag (o.gs s)) (o.D.rank β).val cc.val) := by
  sorry

/-- (S, arith) **LAY**: for `T > 0` the record at `w` and every class workspace at `w` fit the
cells (`Σ_s keys ≤ Σ_g keys` by injectivity of `gs`; `L = (fam τ).L`; the sup at `τ`, `c`). -/
theorem m11d_lay : ∀ (lim : Limits) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ), H2Q3MEnv C Q Nb Mn ε ps lim o mem live →
    0 < o.T →
    h2q3m11W o+3 ≤ o.fr₀+h2Q3MFillCells o.G C o.sel o.smp o.O o.ng ∧
    ∀ (τ : Fin o.T) (cl : (o.G.fam τ).Cls),
      h2q3m11W o+h2Q3MWs (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl o.D.count ≤
        o.fr₀+h2Q3MFillCells o.G C o.sel o.smp o.O o.ng := by
  sorry

/-- (M, arith) **TIME**: the clocks of the blocks fit `c·(FillWork+1)` (`T > 0`). Classes with
records are valid and distinct (`m11d_keys`, `ClsOf` injective on them), so the run clocks sum to
at most `(L+2)^3·MargWork + ng + T·NC`; the `ctx` and `SUW` terms to `NC·Σ_τ Σ_f …` of
`h2Q3SmpWork`; the scans to `50·ng`; the odometer to `T·NC·(40K+…)`. -/
theorem m11d_time (c1 c7a c10 : ℕ) : ∃ c : ℕ, ∀ (lim : Limits) {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ),
    H2Q3MEnv C Q Nb Mn ε ps lim o mem live → 0 < o.T →
    h2q3m11LoadT o c1+h2q3m11SumT o+h2q3m11LoopT o mem c7a c10 ≤
      c*(h2Q3MFillWork C o.G o.sel o.smp o.O o.L o.ng o.NC+1) := by
  sorry

end Leaves

/-! ## The composition -/

set_option maxHeartbeats 1000000 in
/-- (M11) **The composition.** -/
theorem h2Q3M_m11_driver_of_parts : type_of% @h2Q3M_m11_driver := by
  intro C Q Nb Mn ε ps c1 c7a c10
  obtain ⟨cT, hT⟩ := m11d_time C Q Nb Mn ε ps c1 c7a c10
  refine ⟨cT+100, ⟨⟨fun A => [h2q3m11Body A.glob A.ctx A.run], 1, fun _ => rfl, ![0], ?_⟩⟩⟩
  intro A P base hown hinst hNeed
  have hA : A.driver = base := by simpa using hown 0
  have hP : P[A.driver]? = some (h2q3m11Body A.glob A.ctx A.run) := by
    rw [hA]; simpa using hinst 0 (by simp)
  obtain ⟨hG, hCl, hR⟩ := hNeed
  intro lim d x _ hp hn source plan b hb mem live o hRec hS hd hcells h5 hBW hOW hvol
  have hE : H2Q3MEnv C Q Nb Mn ε ps lim o mem live := ⟨hn, source, plan, b, hb, hRec⟩
  have hH : H2q3m11Hyp C Q Nb Mn ε ps lim o mem live := ⟨hE, hS, hcells, h5, hBW, hOW⟩
  obtain ⟨kLt, -, -, -⟩ := m11d_keys C Q Nb Mn ε ps lim o mem live hE
  set FW := h2Q3MFillWork C o.G o.sel o.smp o.O o.L o.ng o.NC
  set FC := h2Q3MFillCells o.G C o.sel o.smp o.O o.ng
  have hFC3 : 3 ≤ FC := by simp only [FC, h2Q3MFillCells]; omega
  have hsp := hS.space_le
  have hc := hS.const_le
  suffices key : IEnds lim P d (h2q3m11Body A.glob A.ctx A.run)
      ⟨frame [(b : ℤ),(o.r₀ : ℤ),(o.fr₀ : ℤ)], mem⟩ live ((cT+100)*(FW+1)) fun σ' r' =>
        ∃ rr : ℕ, σ'.loc 0 = (rr : ℤ) ∧ o.fr₀ ≤ rr ∧ rr+3 ≤ o.fr₀+FC ∧
          σ'.mem rr = ((rr+3 : ℕ) : ℤ) ∧ ((rr : ℕ) : ℤ) ∈ r' ∧ (∀ z < o.fr₀, σ'.mem z = mem z) ∧
          H2Q3MVals C Q Nb Mn ε ps lim x hp hn source plan b hb σ'.mem r' rr (rr+3) by
    obtain ⟨σ', t, r', hex, ht, rr, h0, h1, h2, h3, h4, h5', h6⟩ := key
    exact ⟨_, hP, σ', t, r', rr, ht, hex, h0, h1, h2, h3, h4, h5', h6⟩
  have hB : 100 ≤ (cT+100)*(FW+1) := by nlinarith
  unfold h2q3m11Body
  refine m11d_head C Q Nb Mn ε ps lim P d o mem live b _ _ _ hH (le_trans (by norm_num) hB) ?_
  intro σ1 g0 g1 g2 g8 gm
  refine H2q3s5.IEnds.iteL (H2q3s5.ICR.eq (H2q3s5.IPR.var g8) (H2q3s5.IPR.const (n := 0) (by omega)))
    (fun hT0 => ?_) (fun hT0 => ?_) (by simp [Cond.cost, Expr.cost]; omega)
  · -- `T = 0`: no records, the record at `fr₀`
    have hT0' : o.T = 0 := by exact_mod_cast hT0
    have hng : o.ng = 0 := by
      rcases Nat.eq_zero_or_pos o.ng with h | h
      · exact h
      · exfalso; have := kLt ⟨0, h⟩; rw [hT0', zero_mul] at this; omega
    refine H2q3s5.IEnds.setI (H2q3s5.IPR.var g2) (by simp [Expr.cost] <;> omega)
      fun σ2 a2 o2 m2 => ?_
    refine H2q3s5.IEnds.setI (z := (o.fr₀ : ℤ)) (H2q3s5.IPR.var (by rw [o2 2 (by decide)]; exact g2))
      (by simp [Expr.cost] <;> omega) fun σ3 a3 o3 m3 => ?_
    refine (m11d_rec C Q Nb Mn ε ps lim P d x hp hn source plan b hb o mem live σ3 live o.fr₀ o.fr₀
      hRec hS (by rw [o3 0 (by decide)]; exact a2)
      (by rw [o3 1 (by decide), o2 1 (by decide)]; exact g1) a3
      (fun y _ => by rw [m3, m2, gm]) subset_rfl le_rfl (by rw [hng]; omega)
      (by simp only [FC, h2Q3MFillCells] at hcells; omega) hvol
      ⟨fun _ => 0, fun s => absurd s.isLt (by omega)⟩).mono (by simp only [Cond.cost, Expr.cost]; omega) ?_
    rintro σ' r' ⟨h0, h1, h2, h3, h4⟩
    exact ⟨o.fr₀, h0, le_rfl, by omega, h1, h2, h3, h4⟩
  · -- `T > 0`
    have hTp : 0 < o.T := by
      rcases Nat.eq_zero_or_pos o.T with h | h
      · exfalso; apply hT0; simp [h]
      · exact h
    obtain ⟨hlay, -⟩ := m11d_lay C Q Nb Mn ε ps lim o mem live hE hTp
    have hTm := hT lim o mem live hE hTp
    set LT := h2q3m11LoadT o c1
    set ST := h2q3m11SumT o
    set PT := h2q3m11LoopT o mem c7a c10
    have hBud : LT+ST+PT+100 ≤ (cT+100)*(FW+1) := by nlinarith
    unfold h2q3m11Main
    refine m11d_load C Q Nb Mn ε ps A P c1 lim d o mem live σ1 _ _ _ hG hH hd hTp g1 g2 gm
      (by simp only [Cond.cost, Expr.cost]; omega) ?_
    intro σ2 r2 hReg2 hl2 hm2 hglob2
    refine IEnds.seq ST (m11d_sum C Q Nb Mn ε ps lim P d o mem live σ2 r2 hH hTp hReg2 hl2
      (fun y hy => hm2 y (Or.inl hy)) hglob2) ?_ (by simp only [Cond.cost, Expr.cost]; omega)
    intro σ3 r3 hSt3
    refine IEnds.seq PT (m11d_loops C Q Nb Mn ε ps A P c7a c10 lim d o mem live σ3 r3 hCl hR hH hd
      hTp hSt3) ?_ (by simp only [Cond.cost, Expr.cost]; omega)
    rintro σ4 r4 ⟨hReg4, h19, -, -, hb4, hl4, -, -, vp, hvp⟩
    refine H2q3s5.IEnds.setI (H2q3s5.IPR.var h19) (by simp [Expr.cost] <;> omega)
      fun σ5 a5 o5 m5 => ?_
    have hLo : ∀ s, s ∈ h2q3m11Lo o mem (o.T*o.NC) := fun s => by
      simp only [h2q3m11Lo, Finset.mem_filter, Finset.mem_univ, true_and]; exact kLt s
    have hTot : h2q3m11A0 o+h2q3m11Tot o mem (o.T*o.NC) = h2q3m11W o := by
      have e : h2q3m11Lo o mem (o.T*o.NC) = Finset.univ := Finset.eq_univ_of_forall hLo
      unfold h2q3m11Tot h2q3m11W
      rw [e]
    have hWU : h2q3m11Us o ≤ h2q3m11W o := by
      unfold h2q3m11W h2q3m11A0; omega
    refine (m11d_rec C Q Nb Mn ε ps lim P d x hp hn source plan b hb o mem live σ5 r4
      (h2q3m11W o) (h2q3m11Gp o) hRec hS a5 (by rw [o5 1 (by decide)]; exact hReg4.1)
      (by rw [o5 16 (by decide)]; exact hReg4.2.2.2.2.2.2.2.2.2.2.1)
      (fun y hy => by rw [m5]; exact hb4 y hy) hl4
      (by unfold h2q3m11Gp h2q3m11DG; omega) (by unfold h2q3m11Us at hWU; omega)
      (by omega) hvol ⟨vp, fun s => ?_⟩).mono
      (by simp only [Cond.cost, Expr.cost]; omega) ?_
    · obtain ⟨d1, d2, ⟨d3, d4, d5⟩, d6⟩ := hvp s (hLo s)
      rw [hTot] at d4
      exact ⟨by rw [m5]; exact d1, d2, ⟨Nat.zero_le _, d4, d5⟩, fun k cc => by rw [m5]; exact d6 k cc⟩
    · rintro σ' r' ⟨h0, h1, h2, h3, h4⟩
      exact ⟨h2q3m11W o, h0, by unfold h2q3m11W h2q3m11A0 h2q3m11Us h2q3m11Gp h2q3m11DG; omega,
        by omega, h1, h2, h3, h4⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM11Head` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg M11 `driver`: leaf `m11d_head` (proved)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

theorem m11d_head_done : type_of% @m11d_head := by
  intro C Q Nb Mn ε ps lim P d x _ hp o mem live b s T Qd hH hT hk
  obtain ⟨hE, hS, hcells, -, -, -⟩ := hH
  obtain ⟨hn, source, plan, bb, hb, hrec⟩ := hE
  obtain ⟨hseg0, hd11, hf11, hbase, -⟩ := hrec
  obtain ⟨hfrd, hDict, -⟩ := hbase
  obtain ⟨hF0, hDN0, -⟩ := hDict
  obtain ⟨ra, fra, dsc, geo, e, hsegr, hdr4, hfra, hf4, hDA, hDN, hGM⟩ := hDN0
  obtain ⟨L, nmax, partTab, pickTab, unitTab, hgseg, hd7, hf7, -⟩ := hGM
  have c1 : mem (o.r₀+1) = (o.rd : ℤ) := by simpa using hseg0 1 (by simp)
  have c4 : mem (o.rd+3) = (geo : ℤ) := by simpa using hsegr 3 (by simp)
  have cT : mem (geo+1) = (o.T : ℤ) := by simpa using hgseg 1 (by simp)
  have d1 := m2_dense_mem hd11 (i := 1) (by norm_num)
  have d3 := m2_dense_mem hdr4 (i := 3) (by norm_num)
  have d7 := m2_dense_mem hd7 (i := 1) (by norm_num)
  have hsp := hS.space_le
  have hw := hS.const_le
  have hFC : 0 ≤ h2Q3MFillCells o.G C o.sel o.smp o.O o.ng := Nat.zero_le _
  have cS : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsp
  refine H2q3s5.IEnds.setI (z := (o.r₀ : ℤ)) (H2q3s5.IPR.var (by simp [frame]))
    (by simp [Expr.cost] <;> omega) fun σ1 a1 o1 m1 => ?_
  have A1 := H2q3s5.IPR.addN (r := live) (H2q3s5.IPR.var a1) (H2q3s5.IPR.const (n := 1) (by omega))
    (cS (o.r₀+1) (by omega))
  have L1 := H2q3s5.IPR.load (w := (o.rd : ℤ)) A1 (by omega) (by rw [m1]; exact c1) d1
  have A2 := H2q3s5.IPR.addN L1 (H2q3s5.IPR.const (n := 3) (by omega)) (cS (o.rd+3) (by omega))
  have L2 := H2q3s5.IPR.load (w := (geo : ℤ)) A2 (by omega) (by rw [m1]; exact c4) d3
  have A3 := H2q3s5.IPR.addN L2 (H2q3s5.IPR.const (n := 1) (by omega)) (cS (geo+1) (by omega))
  have L3 := H2q3s5.IPR.load (w := (o.T : ℤ)) A3 (by omega) (by rw [m1]; exact cT) d7
  refine H2q3s5.IEnds.setI L3 (by simp [Expr.cost] <;> omega) fun σ2 a2 o2 m2 => ?_
  refine (hk σ2 ?_ ?_ ?_ a2 (by rw [m2, m1])).mono (by simp [Expr.cost] <;> omega) (fun _ _ h => h)
  · rw [o2 0 (by decide), o1 0 (by decide)]; simp [frame]
  · rw [o2 1 (by decide)]; exact a1
  · rw [o2 2 (by decide), o1 2 (by decide)]; simp [frame]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM11Frame` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg M11 `driver`: leaf `m11d_frame` (proved)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

theorem m11d_frame_done : type_of% @m11d_frame := by
  intro C Q Nb Mn ε ps lim x _ hp hn source plan b hb o mem μ live r h hμ hr
  have hE : H2Q3MEnv C Q Nb Mn ε ps lim o mem live := ⟨hn, source, plan, b, hb, h⟩
  have hNC : ∀ τ, h2Q3NC (o.G.fam τ) ≤ o.NC := by
    obtain ⟨-, -, -, -, r5, -⟩ := h
    obtain ⟨polTab, entTab, -, -, -, p4, -⟩ := r5
    exact p4
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩ := h
  obtain ⟨hbk, -⟩ := mrc_envBank o mem live hE
  refine ⟨⟨r1.congr fun i hi => hμ _ (by simp at hi; omega),
    h2q3_dense_mono hr r2, r3,
    h2q3s7c_base_frame r4 (fun z hz => hμ z (by omega)) hr le_rfl,
    h2q3s7c_polAt_frame C r5 (fun z hz => hμ z (by omega)) hr le_rfl, r6,
    h2q3ngk_smpAt_frame C hNC r7 (fun z hz => hμ z (by omega)) hr, r8,
    h2q3mr_routes_frame r9 (fun z hz => hμ z (by omega)) hr, r10⟩, fun hBW => ?_,
    fun s β cc => hμ _ (h2q3mr_cell_lt Q Nb Mn ε ps o mem live hE s β cc.val cc.isLt)⟩
  intro t ht rr hrr k hk
  have hlt := mrc_cell_lt o ht hrr hk hbk
  have e : o.D.cell t rr k = o.D.bank+t*(o.D.cols*o.D.count)+k+o.D.cols*rr := by
    unfold H2ADict.cell; ring
  rw [e, hμ _ (by omega), ← e]
  exact hBW t ht rr hrr k hk

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM11Lay` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg M11 `driver`: leaf `m11d_lay` (proved)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

theorem m11d_keys_le {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3MObj C x hp) (hinj : Function.Injective o.gs) :
    ∑ s, o.O.keys (o.gs s)*o.D.cols ≤ (∑ g, o.O.keys g)*o.D.cols := by
  rw [Finset.sum_mul]
  have e : ∑ s, o.O.keys (o.gs s)*o.D.cols =
      ∑ g ∈ Finset.univ.image o.gs, o.O.keys g*o.D.cols :=
    (Finset.sum_image (s := Finset.univ) (g := o.gs) (f := fun g => o.O.keys g*o.D.cols)
      (fun a _ b _ h => hinj h)).symm
  rw [e]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem m11d_lay_done : type_of% @m11d_lay := by
  intro C Q Nb Mn ε ps lim x _ hp o mem live hE hT
  obtain ⟨hn, source, plan, b, hb, hRec⟩ := hE
  obtain ⟨-, -, -, hbase, -, -, -, -, hR, -⟩ := hRec
  obtain ⟨-, -, hLn, -⟩ := hbase
  have hinj : Function.Injective o.gs := hR.1
  have hk := m11d_keys_le o hinj
  have hsup : ∀ (τ : Fin o.T) (cl : (o.G.fam τ).Cls),
      h2Q3MWs (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl o.D.count+o.F*h2Q3SCtxW o.L+
        o.F*(o.L+1) ≤ h2Q3MFillCells o.G C o.sel o.smp o.O o.ng-
          (3+4*o.ng+(∑ g, o.O.keys g)*o.D.cols+(10+o.T*o.F)) := by
    intro τ cl
    have h1 := Finset.le_sup (f := fun c : (o.G.fam τ).Cls =>
      h2Q3MWs (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) c o.D.count+
        o.F*h2Q3SCtxW (o.G.fam τ).L+o.F*((o.G.fam τ).L+1)) (Finset.mem_univ cl)
    have h2 := Finset.le_sup (f := fun τ : Fin o.T => Finset.univ.sup fun c : (o.G.fam τ).Cls =>
      h2Q3MWs (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) c o.D.count+
        o.F*h2Q3SCtxW (o.G.fam τ).L+o.F*((o.G.fam τ).L+1)) (Finset.mem_univ τ)
    have h3 := le_trans h1 h2
    try simp only at h3
    have e3 : o.F*h2Q3SCtxW (o.G.fam τ).L+o.F*((o.G.fam τ).L+1) = o.F*h2Q3SCtxW o.L+o.F*(o.L+1) := by
      rw [(hLn τ).1]
    unfold h2Q3MFillCells
    generalize (Finset.univ.sup fun τ : Fin o.T => Finset.univ.sup fun c : (o.G.fam τ).Cls =>
      h2Q3MWs (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) c o.D.count+
        o.F*h2Q3SCtxW (o.G.fam τ).L+o.F*((o.G.fam τ).L+1)) = SU at h3 ⊢
    generalize o.F*h2Q3SCtxW (o.G.fam τ).L = A1 at h3 e3
    generalize o.F*((o.G.fam τ).L+1) = A2 at h3 e3
    omega
  have hFC : 3+4*o.ng+(∑ g, o.O.keys g)*o.D.cols+(10+o.T*o.F) ≤
      h2Q3MFillCells o.G C o.sel o.smp o.O o.ng := by
    unfold h2Q3MFillCells; omega
  have hW : h2q3m11W o = o.fr₀+10+o.T*o.F+o.F*(o.L+1)+4*o.ng+o.F*h2Q3SCtxW o.L+
      ∑ s, o.O.keys (o.gs s)*o.D.cols := by
    unfold h2q3m11W h2q3m11A0 h2q3m11Us h2q3m11Gp h2q3m11DG h2q3m11K; ring
  refine ⟨?_, fun τ cl => ?_⟩
  · have := hsup ⟨0, hT⟩ (fun _ _ => 0)
    omega
  · have := hsup τ cl
    omega

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM11Keys` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg M11 `driver`: leaf `m11d_keys` (proved)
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

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- The descriptor of every record. -/
theorem m11d_desc (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (hE : H2Q3MEnv C Q Nb Mn ε ps lim o mem live) (s : Fin o.ng) :
    ∃ (τ : Fin o.T) (c : (o.G.fam τ).Cls), (o.G.fam τ).ValidCls o.D.anchor c ∧
      mem (o.descPtr s) = (τ.val : ℤ) ∧ mem (o.descPtr s+1) = (h2Q3ClsCode (o.G.fam τ) c : ℤ) ∧
      h2Q3ClsCode (o.G.fam τ) c < o.NC := by
  obtain ⟨hn, source, plan, b, hb, hRec⟩ := hE
  obtain ⟨-, -, -, hbase, -, -, -, -, hR, hNC⟩ := hRec
  obtain ⟨-, -, hLn, -⟩ := hbase
  obtain ⟨-, -, -, -, -, -, -, hrec, -⟩ := hR
  obtain ⟨τ, c, hv, p, ω, hseg, -⟩ := (hrec s).2.2.2.2.2
  refine ⟨τ, c, hv, by simpa using hseg 0 (by simp), by simpa using hseg 1 (by simp), ?_⟩
  have := h2q3s7c_clsCode_lt (o.G.fam τ) c
  rw [(hLn τ).1, (hLn τ).2, ← hNC] at this
  exact this

theorem m11d_key_eq (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (s : Fin o.ng) {τ c : ℕ}
    (h0 : mem (o.descPtr s) = (τ : ℤ)) (h1 : mem (o.descPtr s+1) = (c : ℤ)) :
    h2q3m11Key o mem s = τ*o.NC+c := by
  unfold h2q3m11Key; rw [h0, h1]; simp

/-- The records are sorted by key. -/
theorem m11d_key_mono (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (hE : H2Q3MEnv C Q Nb Mn ε ps lim o mem live) (s s' : Fin o.ng) (h : s ≤ s') :
    h2q3m11Key o mem s ≤ h2q3m11Key o mem s' := by
  obtain ⟨τ, c, -, a0, a1, a2⟩ := m11d_desc o mem live hE s
  obtain ⟨τ', c', -, b0, b1, b2⟩ := m11d_desc o mem live hE s'
  rw [m11d_key_eq o mem s a0 a1, m11d_key_eq o mem s' b0 b1]
  have hord : ∀ s s' : Fin o.ng, s ≤ s' → mem (o.descPtr s) < mem (o.descPtr s') ∨
      (mem (o.descPtr s) = mem (o.descPtr s') ∧ (mem (o.descPtr s+1) < mem (o.descPtr s'+1) ∨
        (mem (o.descPtr s+1) = mem (o.descPtr s'+1) ∧ o.O.tag (o.gs s) ≤ o.O.tag (o.gs s')))) := by
    obtain ⟨hn, source, plan, b, hb, hRec⟩ := hE
    obtain ⟨-, -, -, -, -, -, -, -, hR, -⟩ := hRec
    exact hR.2.2.2.2.2.2.2.2.2.2.2.1
  rcases hord s s' h with h1 | ⟨h1, h2 | ⟨h2, -⟩⟩
  · rw [a0, b0] at h1
    have h1' : τ.val+1 ≤ τ'.val := by exact_mod_cast h1
    have := Nat.mul_le_mul_right o.NC h1'
    rw [Nat.add_mul, one_mul] at this
    omega
  · rw [a0, b0] at h1; rw [a1, b1] at h2
    have e : τ.val = τ'.val := by exact_mod_cast h1
    have : h2Q3ClsCode (o.G.fam τ) c < h2Q3ClsCode (o.G.fam τ') c' := by exact_mod_cast h2
    rw [e]; omega
  · rw [a0, b0] at h1; rw [a1, b1] at h2
    have e : τ.val = τ'.val := by exact_mod_cast h1
    have : h2Q3ClsCode (o.G.fam τ) c = h2Q3ClsCode (o.G.fam τ') c' := by exact_mod_cast h2
    rw [e, this]

end

theorem m11d_keys_done : type_of% @m11d_keys := by
  intro C Q Nb Mn ε ps lim x _ hp o mem live hE
  refine ⟨fun s => ?_, fun j s => ?_, fun τ code s hc => ?_, fun τ code s hc hk => ?_⟩
  · obtain ⟨τ, c, -, a0, a1, a2⟩ := m11d_desc o mem live hE s
    rw [m11d_key_eq o mem s a0 a1]
    have h1 : τ.val+1 ≤ o.T := τ.isLt
    have := Nat.mul_le_mul_right o.NC h1
    rw [Nat.add_mul, one_mul] at this
    omega
  · simp only [h2q3m11S, h2q3m11Lo, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      have hsub : Finset.Iic s ⊆ Finset.univ.filter fun t => h2q3m11Key o mem t < j := by
        intro t ht
        simp only [Finset.mem_Iic] at ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact lt_of_le_of_lt (m11d_key_mono o mem live hE t s ht) h
      have := Finset.card_le_card hsub
      rw [Fin.card_Iic] at this
      omega
    · intro h
      by_contra hn
      have hsub : (Finset.univ.filter fun t => h2q3m11Key o mem t < j) ⊆ Finset.Iio s := by
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        simp only [Finset.mem_Iio]
        by_contra ht'
        have := m11d_key_mono o mem live hE s t (not_lt.mp ht')
        omega
      have := Finset.card_le_card hsub
      rw [Fin.card_Iio] at this
      omega
  · obtain ⟨τ', c, -, a0, a1, a2⟩ := m11d_desc o mem live hE s
    rw [m11d_key_eq o mem s a0 a1, a0, a1]
    constructor
    · intro h
      obtain ⟨e1, e2⟩ := h2q3s7c_idx_inj a2 hc h
      exact ⟨by rw [e1], by rw [e2]⟩
    · rintro ⟨e1, e2⟩
      have e1' : τ'.val = τ.val := by exact_mod_cast e1
      have e2' : h2Q3ClsCode (o.G.fam τ') c = code := by exact_mod_cast e2
      rw [e1', e2']
  · obtain ⟨τ', c, hv, a0, a1, a2⟩ := m11d_desc o mem live hE s
    rw [m11d_key_eq o mem s a0 a1] at hk
    obtain ⟨e1, e2⟩ := h2q3s7c_idx_inj a2 hc hk
    have : τ' = τ := Fin.ext e1
    subst this
    rw [← e2, h2Q3S_clsOf_code_done]
    exact ⟨hv, rfl⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM11Rec` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg M11 `driver`: leaf `m11d_rec` (proved)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

set_option maxHeartbeats 1000000 in
theorem m11d_rec_done : type_of% @m11d_rec := by
  intro C Q Nb Mn ε ps lim P d x _ hp hn source plan b hb o mem live σ r rr gp hRec hS g0 g1 g16
    hlow hlr hgp hrr hsp hvol ⟨vp, hvp⟩
  have hw := hS.const_le
  have hspw := hS.space_le
  have cS : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hspw
  have hr₀ : o.r₀+11 ≤ o.fr₀ := hRec.2.2.1
  unfold h2q3m11Rec
  have A0 := H2q3s5.IPR.var (lim := lim) (r := r) g0
  refine H2q3s5.IEnds.storeI (b := rr) A0
    (H2q3s5.IPR.addN A0 (H2q3s5.IPR.const (n := 3) (by omega)) (cS _ (by omega)))
    (by omega) (by simp [Expr.cost] <;> omega) fun σ1 l1 m1 o1 => ?_
  have B0 : σ1.loc 0 = (rr : ℤ) := by rw [l1]; exact g0
  refine H2q3s5.IEnds.storeI (b := rr+1)
    (H2q3s5.IPR.addN (H2q3s5.IPR.var B0) (H2q3s5.IPR.const (n := 1) (by omega)) (cS _ (by omega)))
    (H2q3s5.IPR.var (z := (o.r₀ : ℤ)) (by rw [l1]; exact g1)) (by omega) (by simp [Expr.cost] <;> omega)
    fun σ2 l2 m2 o2 => ?_
  have C0 : σ2.loc 0 = (rr : ℤ) := by rw [l2]; exact B0
  refine H2q3s5.IEnds.storeL (b := rr+2)
    (H2q3s5.IPR.addN (H2q3s5.IPR.var C0) (H2q3s5.IPR.const (n := 2) (by omega)) (cS _ (by omega)))
    (H2q3s5.IPR.var (z := (gp : ℤ)) (by rw [l2, l1]; exact g16)) (by omega) (by simp [Expr.cost] <;> omega)
    fun σ3 l3 m3 o3 => ?_
  have hlow3 : ∀ y, y < rr → σ3.mem y = σ.mem y := fun y hy => by
    rw [o3 y (by omega), o2 y (by omega), o1 y (by omega)]
  have hfr : ∀ y < o.fr₀, σ3.mem y = mem y := fun y hy => by
    rw [hlow3 y (by omega)]; exact hlow y hy
  have hr3 : r ⊆ insert ((rr+2 : ℕ) : ℤ) (insert ((rr+1 : ℕ) : ℤ) (insert (rr : ℤ) r)) :=
    fun z hz => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hz))
  obtain ⟨hRec3, -, hcell⟩ := m11d_frame_done C Q Nb Mn ε ps lim x hp hn source plan b hb o mem
    σ3.mem live _ hRec hfr (hlr.trans hr3)
  have e0 : σ3.mem rr = ((rr+3 : ℕ) : ℤ) := by
    rw [o3 rr (by omega), o2 rr (by omega), m1]
  have e1 : σ3.mem (rr+1) = (o.r₀ : ℤ) := by rw [o3 (rr+1) (by omega), m2]
  have e2 : σ3.mem (rr+2) = (gp : ℤ) := m3
  refine ⟨by rw [l3, l2, l1]; exact g0, e0, ?_, fun z hz => hfr z hz, o, gp, vp, hRec3,
    by omega, ?_, ?_, le_rfl, ?_, hvol, fun s => ?_⟩
  · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · simpa using e0
    · simpa using e1
    · simpa using e2
  · intro i h0 hi
    have hi3 : i < 3 := by exact_mod_cast hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · simp
    · rw [show (rr : ℤ)+1 = ((rr+1 : ℕ) : ℤ) by push_cast; rfl]
      exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · rw [show (rr : ℤ)+2 = ((rr+2 : ℕ) : ℤ) by push_cast; rfl]
      exact Set.mem_insert _ _
  · refine ⟨Nat.zero_le _, hrr, fun i h0 hi => ?_⟩
    have hi' : i < 4*(o.ng : ℤ) := by exact_mod_cast hi
    have hs : i.toNat/4 < o.ng := by omega
    have hd := (hvp ⟨i.toNat/4, hs⟩).2.1 ((i.toNat%4 : ℕ) : ℤ) (Int.natCast_nonneg _) (by push_cast; omega)
    have e : (gp : ℤ)+4*((⟨i.toNat/4, hs⟩ : Fin o.ng).val : ℤ)+((i.toNat%4 : ℕ) : ℤ) = (gp : ℤ)+i := by
      simp only; omega
    rw [e] at hd
    exact hr3 hd
  · obtain ⟨h1, h2, ⟨h3, h4, h5⟩, h6⟩ := hvp s
    refine ⟨h1.congr fun i hi => hlow3 _ ?_, ⟨h3, h4, h2q3_dense_mono hr3 h5⟩,
      fun k cc => ?_⟩
    · simp only [List.length_cons, List.length_nil] at hi
      have := s.isLt
      omega
    · have hk := (o.slot (o.gs s) k).isLt
      have hc := cc.isLt
      have hlt : (o.slot (o.gs s) k).val*o.D.cols+cc.val < o.O.keys (o.gs s)*o.D.cols := by
        have : ((o.slot (o.gs s) k).val+1)*o.D.cols ≤ o.O.keys (o.gs s)*o.D.cols :=
          Nat.mul_le_mul_right _ hk
        nlinarith
      rw [hlow3 _ (by omega), h6 k cc]
      congr 1
      funext β
      exact (hcell s β cc).symm

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM11Scan` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg M11 `driver`: leaf `m11d_scan` (proved)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-- The scan invariant after round `i` (of `n = s₁-s`). -/
def M11ScanI (σ : State) (r : Set ℤ) (s s₁ : ℕ) (i : ℕ) (σ' : State) (r' : Set ℤ) : Prop :=
  σ'.mem = σ.mem ∧ r' = r ∧ (∀ y, y ≠ 40 → y ≠ 43 → y ≠ 44 → σ'.loc y = σ.loc y) ∧
  (i < s₁-s → σ'.loc 40 = ((s+1+i : ℕ) : ℤ) ∧ σ'.loc 44 = 1) ∧
  (i = s₁-s → σ'.loc 40 = (s₁ : ℤ) ∧ σ'.loc 44 = 0)

set_option maxHeartbeats 2000000 in
theorem m11d_scan_done : type_of% @m11d_scan := by
  intro lim P d σ r ng grp s s₁ τ code dp hS g11 g12 g36 g37 g38 hsp hrec hs hs₁ hrun
  have hw := hS.const_le
  have hspw := hS.space_le
  have cS : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hspw
  unfold h2q3m11Scan
  refine H2q3s5.IEnds.setI (H2q3s5.IPR.addN (H2q3s5.IPR.var g38) (H2q3s5.IPR.const (n := 1)
    (by omega)) (cS (s+1) (by omega))) (by simp [Expr.cost]) fun σ1 a1 o1 m1 => ?_
  refine H2q3s5.IEnds.setI (H2q3s5.IPR.const (n := 1) (by omega)) (by simp [Expr.cost])
    fun σ2 a2 o2 m2 => ?_
  have hW := H2QS.IEnds.whileSum (lim := lim) (P := P) (d := d) (σ := σ2) (r := r) (c := v 44 =' k 1)
    (s := (.ite (v 40 <' v 11)
      (.set 43 (M ((v 12 +' (k 5 *' v 40)) +' k 3)) ;;
        .ite (M (v 43) =' v 36)
          (.ite (M (v 43 +' k 1) =' v 37) (.set 40 (v 40 +' k 1)) (.set 44 (k 0)))
          (.set 44 (k 0)))
      (.set 44 (k 0))))
    (Q := fun σ' r' => σ'.mem = σ.mem ∧ r' = r ∧ σ'.loc 40 = (s₁ : ℤ) ∧
      ∀ y, y ≠ 40 → y ≠ 43 → y ≠ 44 → σ'.loc y = σ.loc y)
    (M11ScanI σ r s s₁) (s₁-s) (fun _ => 40) ?_ ?_ ?_
  · refine (hW.mono ?_ (fun _ _ h => h))
    simp [Cond.cost, Expr.cost]
    omega
  · refine ⟨by rw [m2, m1], rfl, fun y h1 h2 h3 => by rw [o2 y h3, o1 y h1], fun _ => ⟨?_, ?_⟩,
      fun h => by omega⟩
    · rw [o2 40 (by decide), a1] <;> push_cast <;> omega
    · rw [a2]; rfl
  · rintro i σ' r' hi ⟨hm, hr, hl, hlt, -⟩
    subst r'
    obtain ⟨h40, h44⟩ := hlt hi
    have c44 := H2q3s5.ICR.eq (lim := lim) (r := r) (H2q3s5.IPR.var h44)
      (H2q3s5.IPR.const (n := 1) (by omega))
    refine ⟨c44.1, c44.2.1.mpr (by simp), c44.2.2, ?_⟩
    have l11 : σ'.loc 11 = (ng : ℤ) := by rw [hl 11 (by decide) (by decide) (by decide)]; exact g11
    have l12 : σ'.loc 12 = (grp : ℤ) := by rw [hl 12 (by decide) (by decide) (by decide)]; exact g12
    have l36 : σ'.loc 36 = τ := by rw [hl 36 (by decide) (by decide) (by decide)]; exact g36
    have l37 : σ'.loc 37 = code := by rw [hl 37 (by decide) (by decide) (by decide)]; exact g37
    set t := s+1+i with ht
    -- the stop: `44 := 0`
    have stop : ∀ σ0 : State, σ0 = σ' → (i+1 = s₁-s) →
        IEnds lim P d (.set 44 (k 0)) σ0 r 30 (M11ScanI σ r s s₁ (i+1)) := by
      rintro σ0 rfl hlast
      refine H2q3s5.IEnds.setL (H2q3s5.IPR.const (n := 0) (by omega)) (by simp [Expr.cost])
        fun σ3 a3 o3 m3 => ⟨by rw [m3, hm], rfl, fun y h1 h2 h3 => by rw [o3 y h3]; exact hl y h1 h2 h3,
          fun h => by omega, fun _ => ⟨?_, by rw [a3]; rfl⟩⟩
      rw [o3 40 (by decide), h40]; congr 1; omega
    refine H2q3s5.IEnds.iteL (H2q3s5.ICR.lt (H2q3s5.IPR.var h40) (H2q3s5.IPR.var l11))
      (fun htn => ?_) (fun htn => ?_) (by simp [Cond.cost, Expr.cost])
    · have htn' : t < ng := by exact_mod_cast htn
      obtain ⟨r1, r2, r3, r4, r5⟩ := hrec t htn'
      have A := H2q3s5.IPR.addN (H2q3s5.IPR.addN (H2q3s5.IPR.var (lim := lim) (r := r) l12)
        (H2q3s5.IPR.mulN (H2q3s5.IPR.const (n := 5) (by omega)) (H2q3s5.IPR.var h40)
          (cS _ (by omega))) (cS _ (by omega))) (H2q3s5.IPR.const (n := 3) (by omega))
          (cS _ (by omega))
      have Ld := H2q3s5.IPR.load (w := (dp t : ℤ)) A (by omega) (by rw [hm]; exact r1) r2
      refine H2q3s5.IEnds.setI Ld (by simp [Expr.cost]) fun σ3 a3 o3 m3 => ?_
      have L0 := H2q3s5.IPR.load (w := σ.mem (dp t)) (H2q3s5.IPR.var (lim := lim) (r := r) a3)
        (by omega) (by rw [m3, hm]) r4
      have L1 := H2q3s5.IPR.load (w := σ.mem (dp t+1)) (H2q3s5.IPR.addN (H2q3s5.IPR.var a3)
        (H2q3s5.IPR.const (n := 1) (by omega)) (cS _ (by omega))) (by omega) (by rw [m3, hm]) r5
      have k36 : σ3.loc 36 = τ := by rw [o3 36 (by decide)]; exact l36
      have k37 : σ3.loc 37 = code := by rw [o3 37 (by decide)]; exact l37
      have hl3 : ∀ y, y ≠ 40 → y ≠ 43 → y ≠ 44 → σ3.loc y = σ.loc y := fun y h1 h2 h3 => by
        rw [o3 y h2]; exact hl y h1 h2 h3
      have hiff := hrun t (by omega) htn'
      refine H2q3s5.IEnds.iteL (H2q3s5.ICR.eq L0 (H2q3s5.IPR.var k36)) (fun e0 => ?_)
        (fun e0 => ?_) (by simp [Cond.cost, Expr.cost] <;> omega)
      · refine H2q3s5.IEnds.iteL (H2q3s5.ICR.eq L1 (H2q3s5.IPR.var k37)) (fun e1 => ?_)
          (fun e1 => ?_) (by simp [Cond.cost, Expr.cost] <;> omega)
        · have hts : t < s₁ := hiff.mp ⟨e0, e1⟩
          have h40' : σ3.loc 40 = ((s+1+i : ℕ) : ℤ) := by rw [o3 40 (by decide)]; exact h40
          refine H2q3s5.IEnds.setL (H2q3s5.IPR.addN (H2q3s5.IPR.var h40')
            (H2q3s5.IPR.const (n := 1) (by omega)) (cS _ (by omega))) (by simp [Expr.cost] <;> omega)
            fun σ4 a4 o4 m4 => ⟨by rw [m4, m3, hm], rfl, fun y h1 h2 h3 => by rw [o4 y h1]; exact hl3 y h1 h2 h3,
              fun h => ⟨by rw [a4]; push_cast; ring, by rw [o4 44 (by decide), o3 44 (by decide)]; exact h44⟩,
              fun h => ⟨by rw [a4]; congr 1; omega, by rw [o4 44 (by decide), o3 44 (by decide), h44]; omega⟩⟩
        · have hlast : i+1 = s₁-s := by
            by_contra hc
            exact e1 (hiff.mpr (by omega)).2
          refine H2q3s5.IEnds.setL (H2q3s5.IPR.const (n := 0) (by omega)) (by simp [Expr.cost] <;> omega)
            fun σ4 a4 o4 m4 => ⟨by rw [m4, m3, hm], rfl, fun y h1 h2 h3 => by rw [o4 y h3]; exact hl3 y h1 h2 h3,
              fun h => by omega, fun _ => ⟨?_, by rw [a4]; rfl⟩⟩
          rw [o4 40 (by decide), o3 40 (by decide), h40]; congr 1; omega
      · have hlast : i+1 = s₁-s := by
          by_contra hc
          exact e0 (hiff.mpr (by omega)).1
        refine H2q3s5.IEnds.setL (H2q3s5.IPR.const (n := 0) (by omega)) (by simp [Expr.cost] <;> omega)
          fun σ4 a4 o4 m4 => ⟨by rw [m4, m3, hm], rfl, fun y h1 h2 h3 => by rw [o4 y h3]; exact hl3 y h1 h2 h3,
            fun h => by omega, fun _ => ⟨?_, by rw [a4]; rfl⟩⟩
        rw [o4 40 (by decide), o3 40 (by decide), h40]; congr 1; omega
    · have hlast : i+1 = s₁-s := by
        have : ¬ t < ng := fun h => htn (by exact_mod_cast h)
        omega
      exact (stop σ' rfl hlast).mono (by simp [Cond.cost, Expr.cost]) (fun _ _ h => h)
  · rintro σ' r' ⟨hm, hr, hl, -, hend⟩
    subst r'
    obtain ⟨h40, h44⟩ := hend rfl
    have c44 := H2q3s5.ICR.eq (lim := lim) (r := r) (H2q3s5.IPR.var h44)
      (H2q3s5.IPR.const (n := 1) (by omega))
    exact ⟨c44.1, fun h => by have := c44.2.1.mp h; norm_num at this, c44.2.2, hm, rfl, h40, hl⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM11Loops` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg M11 `driver`: leaf `m11d_loops` (proved from `m11d_step`)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

theorem m11_st_upd {o : H2Q3MObj C x hp} {mem : ℕ → ℤ} {live : Set ℤ} {j dc : ℕ} {σ : State}
    {r : Set ℤ} (h : H2q3m11St o mem live j dc σ r) (y : ℕ) (hy : y = 36 ∨ y = 37) (z : ℤ) :
    H2q3m11St o mem live j dc { σ with loc := Function.update σ.loc y z } r := by
  rcases hy with rfl | rfl <;> simpa [H2q3m11St, H2q3m11Regs, Function.update_apply] using h

theorem m11_st_eq {o : H2Q3MObj C x hp} {mem : ℕ → ℤ} {live : Set ℤ} {j j' dc : ℕ} {σ : State}
    {r : Set ℤ} (h : H2q3m11St o mem live j dc σ r) (e : j = j') : H2q3m11St o mem live j' dc σ r :=
  e ▸ h

/-- The digits of `(nmax+1)^K` below `K` are those of `0`. -/
theorem m11_digits_NC (B K e : ℕ) (hB : 0 < B) (he : e < K) : B^K/B^e % B = 0/B^e % B := by
  rw [Nat.zero_div, Nat.zero_mod, Nat.pow_div he.le hB]
  obtain ⟨m, hm⟩ : ∃ m, K-e = m+1 := ⟨K-e-1, by omega⟩
  rw [hm, pow_succ, Nat.mul_mod_left]

theorem m11_st_NC {o : H2Q3MObj C x hp} {mem : ℕ → ℤ} {live : Set ℤ} {j : ℕ} {σ : State}
    {r : Set ℤ} (hNC : o.NC = (o.nmax+1)^(o.F*(o.L+1))) (h : H2q3m11St o mem live j o.NC σ r) :
    H2q3m11St o mem live j 0 σ r := by
  obtain ⟨a, b, c, e, f1, f2, f3, f4, f5⟩ := h
  refine ⟨a, b, c, e, f1, f2, f3, fun e' he' => ?_, f5⟩
  obtain ⟨g1, g2⟩ := f4 e' he'
  refine ⟨?_, g2⟩
  rw [g1, hNC, m11_digits_NC (o.nmax+1) (o.F*(o.L+1)) e' (by omega) he']

end

set_option maxHeartbeats 2000000 in
theorem m11d_loops_done : type_of% @m11d_loops := by
  intro C Q Nb Mn ε ps A P c7a c10 lim d x _ hp o mem live σ r hCl hR hH hd hT hSt
  obtain ⟨hE, hS, hcells, h5, hBW, hOW⟩ := id hH
  have hspw := hS.space_le
  have hNC : o.NC = (o.nmax+1)^(o.F*(o.L+1)) := by
    obtain ⟨hn, source, plan, b, hb, hRec⟩ := hE
    exact hRec.2.2.2.2.2.2.2.2.2
  have hF0 : 0 < o.F := by
    obtain ⟨hn, source, plan, b, hb, hRec⟩ := hE
    obtain ⟨-, -, -, hbase, -⟩ := hRec
    obtain ⟨-, hDict, -⟩ := hbase
    exact hDict.1
  have hFC : 10+o.T*o.F ≤ h2Q3MFillCells o.G C o.sel o.smp o.O o.ng := by
    unfold h2Q3MFillCells; omega
  have hTw : (o.T : ℤ) ≤ lim.word := by
    have : o.T ≤ o.T*o.F := Nat.le_mul_of_pos_right _ hF0
    exact le_trans (by exact_mod_cast (show o.T ≤ lim.space by omega)) hspw
  -- `NC ≤ space`: the policy table of the globals has `T·NC·F·2` cells below `dg`
  have hNCw : (o.NC : ℤ) ≤ lim.word := by
    obtain ⟨-, -, -, -, -, -, hG, -⟩ := hSt
    obtain ⟨L, nmax, unitTab, nTab, cat, polTab, -, hgIn, -, -, -, -, -, -, -, -, hpolIn⟩ := hG
    have h1 : o.NC ≤ o.T*o.NC*o.F*2 := by
      have : 1 ≤ o.T*o.F*2 := by have := Nat.mul_pos hT hF0; omega
      calc o.NC = o.NC*1 := (mul_one _).symm
        _ ≤ o.NC*(o.T*o.F*2) := Nat.mul_le_mul_left _ this
        _ = o.T*o.NC*o.F*2 := by ring
    have h2 := hpolIn.2.1
    have h3 : h2q3m11DG o ≤ lim.space := by unfold h2q3m11DG; omega
    exact le_trans (by exact_mod_cast (show o.NC ≤ lim.space by omega)) hspw
  have hstep := m11d_step C Q Nb Mn ε ps A P c7a c10 lim d o mem live
  let inner : ℕ → ℕ := fun j => if h : j < o.T then
    (∑ code ∈ Finset.range o.NC, (h2q3m11StepT o mem c7a c10 ⟨j, h⟩ code+10))+8 else 0
  have hLT : h2q3m11LoopT o mem c7a c10 = (∑ j ∈ Finset.range o.T, (inner j+12))+20 := by
    unfold h2q3m11LoopT
    rw [← Fin.sum_univ_eq_sum_range (fun j => inner j+12)]
    refine congrArg (· + 20) (Finset.sum_congr rfl fun τ _ => ?_)
    simp only [inner, τ.isLt, dite_true, Fin.eta]
  refine H2QS.IEnds.forSum (lim := lim) (P := P) (d := d)
    (fun j σ' r' => H2q3m11St o mem live (j*o.NC) 0 σ' r') o.T inner
    (m11_st_eq (m11_st_upd hSt 36 (Or.inl rfl) 0) (by simp)) ?_ (fun σ' r' _ h => h) ?_ hTw ?_
  · intro j σ' r' hj hl hI
    have ej : inner j = (∑ code ∈ Finset.range o.NC,
        (h2q3m11StepT o mem c7a c10 ⟨j, hj⟩ code+10))+8 := by simp only [inner, hj, dite_true]
    rw [ej]
    refine H2QS.IEnds.forSum (lim := lim) (P := P) (d := d)
      (fun code σ'' r'' => σ''.loc 36 = (j : ℤ) ∧
        H2q3m11St o mem live (j*o.NC+code) code σ'' r'') o.NC
      (fun code => h2q3m11StepT o mem c7a c10 ⟨j, hj⟩ code)
      ⟨by simp [Function.update_apply, hl],
        m11_st_upd (m11_st_eq hI (by simp)) 37 (Or.inr rfl) 0⟩ ?_ ?_ ?_ hNCw ?_
    · rintro code σ3 r3 hc hl37 ⟨h36, hI3⟩
      refine (hstep ⟨j, hj⟩ code σ3 r3 hCl hR hH hd hc h36 hl37 hI3).mono le_rfl ?_
      rintro σ4 r4 ⟨a36, a37, aSt⟩
      exact ⟨a37, by simp [Function.update_apply, a36],
        m11_st_upd (m11_st_eq aSt (by ring)) 37 (Or.inr rfl) _⟩
    · rintro σ4 r4 h37 ⟨h36, hI4⟩
      exact ⟨h36, m11_st_upd (m11_st_NC hNC (m11_st_eq hI4 (by ring))) 36 (Or.inl rfl) _⟩
    · rintro code σ4 r4 - - ⟨-, hI4⟩
      exact ⟨trivial, hI4.1.2.2.2.2.2.1, H2QS.reads_reg (by simp [oracleNativeRegisterExpr])⟩
    · simp only [Expr.cost]
      have := Finset.sum_le_sum (s := Finset.range o.NC)
        (f := fun code => 1+h2q3m11StepT o mem c7a c10 ⟨j, hj⟩ code+7)
        (g := fun code => h2q3m11StepT o mem c7a c10 ⟨j, hj⟩ code+10) (fun _ _ => by omega)
      omega
  · rintro j σ4 r4 - - hI4
    exact ⟨trivial, hI4.1.2.2.2.1, H2QS.reads_reg (by simp [oracleNativeRegisterExpr])⟩
  · rw [hLT]
    simp only [Expr.cost]
    have := Finset.sum_le_sum (s := Finset.range o.T) (f := fun j => 1+inner j+7)
      (g := fun j => inner j+12) (fun _ _ => by omega)
    omega

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM11TimeA` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg M11 `driver`: clock helpers (telescoping over keys, classes with records)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-- Telescoping over `(τ, code)`, `j = τ·NC+code`. -/
theorem m11t_tele (T NC : ℕ) (f : ℕ → ℕ) (hf : Monotone f) :
    ∑ τ : Fin T, ∑ code ∈ Finset.range NC, (f (τ.val*NC+code+1)-f (τ.val*NC+code)) =
      f (T*NC)-f 0 := by
  have e1 : ∀ τ : ℕ, ∑ code ∈ Finset.range NC, (f (τ*NC+code+1)-f (τ*NC+code)) =
      f ((τ+1)*NC)-f (τ*NC) := by
    intro τ
    have := Finset.sum_range_tsub (f := fun code => f (τ*NC+code))
      (fun a b h => hf (by omega)) NC
    simp only [add_zero] at this
    rw [show (τ+1)*NC = τ*NC+NC by ring]; exact this
  rw [Fin.sum_univ_eq_sum_range (fun τ => ∑ code ∈ Finset.range NC,
    (f (τ*NC+code+1)-f (τ*NC+code))) T]
  simp only [e1]
  have := Finset.sum_range_tsub (f := fun τ => f (τ*NC))
    (fun a b h => hf (Nat.mul_le_mul_right _ h)) T
  simp only [zero_mul] at this
  exact this

section

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

theorem m11t_S_mono (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) : Monotone (h2q3m11S o mem) := by
  intro a b h
  unfold h2q3m11S h2q3m11Lo
  exact Finset.card_le_card fun s hs => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; omega

theorem m11t_S_le (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (j : ℕ) : h2q3m11S o mem j ≤ o.ng := by
  unfold h2q3m11S
  exact (Finset.card_le_univ _).trans (by simp)

/-- Prefix sums over records. -/
def m11tH (o : H2Q3MObj C x hp) (h : Fin o.ng → ℕ) (m : ℕ) : ℕ :=
  ∑ s ∈ Finset.univ.filter (fun s : Fin o.ng => s.val < m), h s

theorem m11t_H_mono (o : H2Q3MObj C x hp) (h : Fin o.ng → ℕ) : Monotone (m11tH o h) := by
  intro a b hab
  exact Finset.sum_le_sum_of_subset fun s hs => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; omega

theorem m11t_H_le (o : H2Q3MObj C x hp) (h : Fin o.ng → ℕ) (m : ℕ) : m11tH o h m ≤ ∑ s, h s :=
  Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem m11t_range (o : H2Q3MObj C x hp) (h : Fin o.ng → ℕ) (a b : ℕ) (hab : a ≤ b) :
    ∑ s ∈ Finset.univ.filter (fun s : Fin o.ng => a ≤ s.val ∧ s.val < b), h s =
      m11tH o h b-m11tH o h a := by
  unfold m11tH
  have hsub : Finset.univ.filter (fun s : Fin o.ng => s.val < a) ⊆
      Finset.univ.filter (fun s : Fin o.ng => s.val < b) := fun s hs => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; omega
  have e : Finset.univ.filter (fun s : Fin o.ng => a ≤ s.val ∧ s.val < b) =
      Finset.univ.filter (fun s : Fin o.ng => s.val < b) \
        Finset.univ.filter (fun s : Fin o.ng => s.val < a) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]; omega
  have := Finset.sum_sdiff (f := h) hsub
  rw [e]; omega

variable {Q : H2MDictReq} {Nb : ℕ} {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage} {lim : Limits}

/-- A key with records decodes to a valid class, and `ClsOf` is injective on such codes. -/
theorem m11t_rec_cls (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (hE : H2Q3MEnv C Q Nb Mn ε ps lim o mem live) (τ : Fin o.T) (code : ℕ) (hc : code < o.NC)
    (h : h2q3m11S o mem (τ.val*o.NC+code) < h2q3m11S o mem (τ.val*o.NC+code+1)) :
    (o.G.fam τ).ValidCls o.D.anchor (h2Q3ClsOf (o.G.fam τ) code) ∧
      h2Q3ClsCode (o.G.fam τ) (h2Q3ClsOf (o.G.fam τ) code) = code := by
  obtain ⟨-, hLo, -, hdec⟩ := m11d_keys_done C Q Nb Mn ε ps lim o mem live hE
  have hlt : h2q3m11S o mem (τ.val*o.NC+code) < o.ng :=
    lt_of_lt_of_le h (m11t_S_le o mem _)
  set s : Fin o.ng := ⟨_, hlt⟩
  have h1 : s ∈ h2q3m11Lo o mem (τ.val*o.NC+code+1) := (hLo _ s).mpr h
  have h2 : s ∉ h2q3m11Lo o mem (τ.val*o.NC+code) := fun hm => by
    have := (hLo _ s).mp hm; simp [s] at this
  simp only [h2q3m11Lo, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  exact hdec τ code s hc (by omega)

open Classical in
/-- The class terms of the keys with records are at most the sum over valid classes. -/
theorem m11t_cls_sum (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (hE : H2Q3MEnv C Q Nb Mn ε ps lim o mem live) (τ : Fin o.T) (g : (o.G.fam τ).Cls → ℕ) :
    ∑ code ∈ Finset.range o.NC,
        (if h2q3m11S o mem (τ.val*o.NC+code) < h2q3m11S o mem (τ.val*o.NC+code+1) then
          g (h2Q3ClsOf (o.G.fam τ) code) else 0) ≤
      ∑ c ∈ Finset.univ.filter (fun c => (o.G.fam τ).ValidCls o.D.anchor c), g c := by
  rw [← Finset.sum_filter]
  set A := (Finset.range o.NC).filter fun code =>
    h2q3m11S o mem (τ.val*o.NC+code) < h2q3m11S o mem (τ.val*o.NC+code+1)
  have hA : ∀ code ∈ A, (o.G.fam τ).ValidCls o.D.anchor (h2Q3ClsOf (o.G.fam τ) code) ∧
      h2Q3ClsCode (o.G.fam τ) (h2Q3ClsOf (o.G.fam τ) code) = code := fun code hc => by
    simp only [A, Finset.mem_filter, Finset.mem_range] at hc
    exact m11t_rec_cls o mem live hE τ code hc.1 hc.2
  rw [← Finset.sum_image (f := g) (s := A) (g := h2Q3ClsOf (o.G.fam τ)) (fun a ha b hb e => by
    rw [← (hA a ha).2, ← (hA b hb).2, e])]
  refine Finset.sum_le_sum_of_subset fun c hc => ?_
  obtain ⟨code, hcode, rfl⟩ := Finset.mem_image.mp hc
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (hA code hcode).1

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM11MatchA` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg M11 `driver`: leaves `m11d_match`, `m11d_step` (prefix `m11m_`)

Part A: the static facts (word bounds, scan hypotheses, `Ws` bound).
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

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- The word and size facts of a unit family of a marg object. -/
theorem m11m_static (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (hH : H2q3m11Hyp C Q Nb Mn ε ps lim o mem live) (τ : Fin o.T) :
    (o.G.fam τ).L = o.L ∧ (o.G.fam τ).nmax = o.nmax ∧
    ((h2Q3SUnitWord (h2QSites x hp) (o.G.fam τ).L : ℕ) : ℤ) ≤ lim.word ∧
    ((h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) (o.G.fam τ).L : ℕ) : ℤ) ≤ lim.word ∧
    (∀ f, ((o.G.fam τ).U f).n ≤ h2QSites x hp) ∧
    ((∑ f : Fin o.F, (((o.G.fam τ).U f).n+1) : ℕ) : ℤ) ≤ lim.word := by
  obtain ⟨hE, hS, hcells, h5, hBW, hOW⟩ := hH
  have hT : 0 < o.T := by have := τ.isLt; omega
  have hsum := mrp_sum_n C Q Nb Mn ε ps o mem live hE τ
  obtain ⟨hn, source, plan, b, hb, hRec⟩ := hE
  obtain ⟨hF0, hcap, hT', hLn⟩ := h2q3mmF0_base_facts o hRec
  have hw := hOW hT
  have hOp := h2Q3SOwnW_pos C
  have hnS : ∀ f, ((o.G.fam τ).U f).n ≤ h2QSites x hp := fun f => by
    rw [← hsum]; exact Finset.single_le_sum (f := fun f => ((o.G.fam τ).U f).n)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ f)
  have hL := (hLn τ).1
  have hFs : o.F ≤ h2QSites x hp := hcap.1
  rw [← hL] at hw
  have hw1 : ((h2Q3SUnitWord (h2QSites x hp) (o.G.fam τ).L : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast Nat.le_mul_of_pos_left _ hOp) hw
  refine ⟨hL, (hLn τ).2, hw1, hw, hnS, ?_⟩
  have hs3 : ∑ f : Fin o.F, (((o.G.fam τ).U f).n+1) = h2QSites x hp+o.F := by
    rw [Finset.sum_add_distrib, hsum]; simp
  rw [hs3]
  refine le_trans ?_ h5
  have : h2QSites x hp+o.F ≤ 5^(h2QSites x hp+1) := by
    have h1 : h2QSites x hp < 5^h2QSites x hp := Nat.lt_pow_self (by norm_num)
    rw [pow_succ]; omega
  exact_mod_cast this

end

end

end Frontier
end APSPResearch

end

-- ported by pkg/scripts/port.py

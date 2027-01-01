module

public import Submission.M138
public import Submission.M143
public import Submission.M153
public import Submission.M159
public import Submission.M174
public import Submission.M175
public import Submission.M176
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-! The edge array occupies the high end of the caller allocation. Charge
that array and the whole tuple region together before subtracting bE. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
namespace APSPResearch.Modular.SharedRows.Sr2lnkrtTuAsASMCase
open Light
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}

def B0 (I : Sr2lnkrtTuAsASMCase A) : ℕ := I.TUP + 1 + 16 * I.label.nT

variable {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}


theorem Ok.gap (H : I.Ok) :
    I.TUP + 400 * I.Ywide + 400 < I.EDG := by
  have hs : I.Ywide ≤ polyBound (sr2lnkrtTuAsWP4eSY L nc η + 2)
      (sr2lnkrtTuAsWP4eKY L nc η + 3 * sr2lnkrtTuAsTSK L nc om η) I.ps := le_rfl
  have hd := (max_le_iff.mp H.hd).1
  have hb : I.bE + (400 * I.Ywide + 400) + 1 ≤ I.bT :=
    sr2lnkrtTuAsWP4_budget H.hNall.2.2.2 (sr2lnkrtTuAsWP4d_layout_bnd hs) H.hc hd H.hdWide
  unfold EDG PB
  omega

theorem Tight.placement (T : I.Tight nE) (H : I.Ok) (U : EdgeData I μ' CLS nE nT)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hnc : 0 < nc) (hη : 0 < η)
    (done0 : List Sr2lnkrtTuChATab)
    (hdone : ∀ t ∈ done0, t.1 + t.2.1 ≤ sr2lnkrtTuChAE I.B0 (I.shape nE))
    {Tot : ℕ} (ht : Tot ≤ 82 * I.Ztail) :
    I.B0 + sr2lnkrtTuLayK ≤ sr2lnkrtTuAsPL1S0 I.B0 (I.shape nE) done0 ∧
    sr2lnkrtTuAsPL1S0 I.B0 (I.shape nE) done0 + Tot + 1 < I.EDG := by
  have hz := I.tail_le (H.hZb hset hF hη)
  have hx := I.count_le_tail.trans hz
  have C := T.counts H U hset hF hnc hη
  unfold Tight at T
  obtain ⟨_,_,_,_,cnW,_,_,_,_,_,_,_,_,_,_,_,_,cnWI,cnWW,cnNW,cnTJ,_⟩ :=
    sr2lnkrtTuAsTP5_counts H.hNall.2.2.2 (sr2lnkrtTuAsWP4e_E_bounds hset hF hη H.pre.dom).1
      (by positivity) (by positivity) (by positivity) T
  refine ⟨(sr2lnkrtTuAsASMT4_lay_le I.B0 (I.shape nE)).2.2.2.trans
    ((Nat.le_add_right _ _).trans (le_max_left _ _)), ?_⟩
  refine lt_of_le_of_lt (sr2lnkrtTuAsWP4d_layout I.B0 I.TUP I.Ywide (I.shape nE) done0 Tot hdone rfl
    (U.nT_eq.le.trans (C.nT_le.trans hx)) ((Nat.le_of_succ_le (cnW nE le_rfl)).trans hx)
    ?_ ?_ ((Nat.le_of_succ_le C.nMk_le).trans hx) ?_ ((Nat.le_of_succ_le C.nInv_le).trans hx)
    ((Nat.le_of_succ_le cnTJ).trans hx) (C.nTg_le.trans hx) (ht.trans (Nat.mul_le_mul_left 82 hz))) H.gap
  · rw [Nat.mul_comm]; exact (Nat.le_of_succ_le cnWW).trans hx
  · rw [Nat.mul_comm]; exact (Nat.le_of_succ_le cnNW).trans hx
  · rw [Nat.mul_comm]; exact (Nat.le_of_succ_le cnWI).trans hx

theorem Tight.early (T : I.Tight nE) (H : I.Ok) (U : EdgeData I μ' CLS nE nT)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hnc : 0 < nc) (hη : 0 < η) :
    sr2lnkrtTuChAE I.B0 (I.shape nE) < I.EDG := by
  have hp := (T.placement H U hset hF hnc hη [] (by simp) (Nat.zero_le _)).2
  unfold sr2lnkrtTuAsPL1S0 at hp
  omega

theorem Loaded.numerics (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : EdgeData I μ' CLS nE nT)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hnc : 0 < nc) (hη : 0 < η)
    (T : I.Tight nE) {Ds : List Sr2lnkrexE}
    (hd : ∀ e ∈ Ds, 3 + sr2lnkrexDep e ≤ I.D) :
    Sr2lnkrtTuFNum I.lim.word I.lim.space I.Zfront I.B0 I.PB I.steps I.geo.Kc I.FR
      (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) I.PA
      (I.numJ / I.nP + 1) 2 I.PA I.EDG I.POOL I.numR I.PB I.D (I.shape nE) Ds :=
  B.frontNum H U hnc hη ((T.early H U hset hF hnc hη).le.trans B.i_hEDGPB) hd


end
end APSPResearch.Modular.SharedRows.Sr2lnkrtTuAsASMCase

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-! Concrete addresses and space for the new early tables. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace APSPResearch.Modular.SharedRows
open Light Sr2lnkrtTuAsPrefill
noncomputable section


namespace Sr2lnkrtTuAsASMCase
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}

def liveEnd (I : Sr2lnkrtTuAsASMCase A) := I.EDG - 1

theorem liveEnd_le (I : Sr2lnkrtTuAsASMCase A) : I.liveEnd ≤ I.PB :=
  (Nat.sub_le _ _).trans (Nat.sub_le _ _)

theorem Tight.ibFits (T : I.Tight nE) (H : I.Ok) (U : EdgeData I μ' CLS nE nT)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hnc : 0 < nc) (hη : 0 < η)
    {q : Sr2lnkrtTuAsTDQTIn} (he : q.End = sr2lnkrtTuLayEnd I.B0 (I.shape nE))
    (ht : q.nT = (I.shape nE).nT) (hτ : q.nTg = (I.shape nE).nTg) (hn : q.nE = nE) :
    q.nlA + q.nT + 1 = q.ibA ∧ q.ibA + (q.nT + 1) ≤ I.liveEnd ∧ I.liveEnd < I.EDG := by
  have C := T.counts H U hset hF hnc hη
  have h0 := C.c200
  have h1 := C.nE_le
  have h2 := C.nT_le
  have h3 : q.nT = nT := ht.trans U.nT_eq
  have h4 := I.count_le_tail
  have hu : nE + 2 * nT + 15 ≤ 82 * I.Ztail := by omega
  have hp := (T.placement H U hset hF hnc hη [] (by simp) hu).2
  have h5 : q.lamB = sr2lnkrtTuChAE I.B0 (I.shape nE) := by
    change q.End + (5 * q.nT + 2) = _
    rw [he, ht, sr2lnkrtTuChAE_eq]
  have h6 : q.nlA = q.lamB + q.nTg + 12 + (q.nE + 1) := rfl
  have h7 : q.ibA = q.nlA + q.nT + 1 := rfl
  unfold sr2lnkrtTuAsPL1S0 at hp
  unfold liveEnd
  omega

theorem wideD (I : Sr2lnkrtTuAsASMCase A) : I.Ywide ≤ I.D := by
  have h1 := sr2lnkrtTuAsWP4e_hs L nc η
  have h2 := sr2lnkrtTuAsWP4e_hk L nc η
  have hh : I.Ywide ≤ polyBound (sr2lnkrtTuAsWP4eS L nc η + 6)
      (sr2lnkrtTuAsASMWideK L nc om η) I.ps :=
    sr2lnkrtTuAsWP4b_pb_mono I.ps (by omega) (by unfold sr2lnkrtTuAsASMWideK; omega)
  unfold D sr2lnkrtTuAsASMSpaceD sr2lnkrtTuAsWP4Need sr2lnkraAdd sr2lnkrtTuAsWP4Own
  exact hh.trans ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))

/-- Include each fixed helper depth in the uniform threshold Ne'. -/
theorem staticDepth {e : Sr2lnkrexE} (ht : 3 + sr2lnkrexDep e ≤ I.N) :
    3 + sr2lnkrexDep e ≤ I.D := by
  have h : I.N ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η := Nat.le_self_pow
    (by unfold sr2lnkrtTuAsTSK; omega) _
  have h3 := Nat.le_self_pow (by decide : 3 ≠ 0) (I.N ^ sr2lnkrtTuAsTSK L nc om η)
  exact ht.trans (h.trans (h3.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans
    (I.front_le.trans I.wideD))))

theorem Loaded.band (B : I.Loaded r μ' CLS nE nT) (H : I.Ok)
    (hnc : 0 < nc) (hη : 0 < η) (hN : 2 ≤ I.N) :
    16 * (8 * nE + 10) ≤ I.Ztail := by
  let M := I.N ^ sr2lnkrtTuAsTSK L nc om η
  have hK : 4 ≤ sr2lnkrtTuAsTSK L nc om η := by unfold sr2lnkrtTuAsTSK sr2lnkrtTuAsB4K; omega
  have h0 : 16 ≤ M := (show 16 ≤ 2 ^ 4 by decide).trans ((Nat.pow_le_pow_left hN _).trans
    (Nat.pow_le_pow_right H.hNall.2.2.2 hK))
  have hm : nE ≤ M := B.nE_le H hnc hη
  have h1 : 16 ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left h0 _
  have h2 := Nat.mul_le_mul_right M h1
  apply le_trans _ (le_max_left I.Zfront (4 * I.Zb))
  change _ ≤ 4 * M ^ 3
  rw [pow_succ M 2]
  omega

end Sr2lnkrtTuAsASMCase
end
end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-! Fix Q and U from the actual instance. Their shape and input fields
do not depend on a choice of representatives for the edge list. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
namespace APSPResearch.Modular.SharedRows.Sr2lnkrtTuAsASMCase
open Light
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}

def fullQ (I : Sr2lnkrtTuAsASMCase A) (nE : ℕ) :=
  sr2lnkrtTuAsTP17q I.B0 (I.shape nE) I.numR I.numJ (I.split.nFam I.steps)
    I.geo.Kc I.PA (I.split.nTag I.steps) I.csr.T_TAB I.csr.E_OFF I.csr.E_I I.csr.E_D
    I.csr.L_OFF I.csr.L_VAL I.PH (I.csr.eOff I.numR) (I.csr.lOff (I.numR * I.numJ))
    L.nb (sr2lnkreDn18WnC L nc) I.numI

def items (I : Sr2lnkrtTuAsASMCase A) := sr2lnkrtTuFiIB I.label I.label.nT

def fullU (I : Sr2lnkrtTuAsASMCase A) (nE : ℕ) :=
  sr2lnkrtTuAsTP17u (I.fullQ nE) I.items

theorem fullQ_ok (I : Sr2lnkrtTuAsASMCase A) (nE : ℕ) :
    sr2lnkrtTuAsWP2Qc I.csr I.PH (I.fullQ nE) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem Ok.small (H : I.Ok) : I.N ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η ∧
    I.N ^ sr2lnkrtTuAsTSK L nc om η ≤ I.Ywide := by
  have hn : 1 ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η := Nat.one_le_pow _ _ H.hNall.2.2.2
  exact ⟨Nat.le_self_pow (by unfold sr2lnkrtTuAsTSK; omega) _,
    (sr2lnkrtTuAsB4_le hn le_rfl).trans I.front_le⟩

theorem wide_parameters (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) :
    (sr2lnkrtTuAsWP4eSY L nc η + 2) * 3 + 10 ≤ sr2lnkrtTuAsWP4eS L nc η + 6 ∧
    (sr2lnkrtTuAsWP4eKY L nc η + 3 * sr2lnkrtTuAsTSK L nc om η) * 3 ≤ sr2lnkrtTuAsASMWideK L nc om η ∧
    L.np ≤ sr2lnkrtTuAsWP4eS L nc η + 6 := by
  have := sr2lnkrtTuAsWP4e_hs L nc η
  have := sr2lnkrtTuAsWP4e_hk L nc η
  have := sr2lnkrtTuAsWP4e_np_le L nc η
  unfold sr2lnkrtTuAsASMWideK
  omega

theorem Ok.yAddr (H : I.Ok) {x : ℕ} (hx : x ≤ I.PB + 500 * I.Ywide) :
    ((x : ℤ) + 16 ≤ I.lim.word) ∧ x < I.lim.space := by
  obtain ⟨h1,h2,_⟩ := wide_parameters L nc om η
  have hy := H.hNall.2.2.2.trans (H.small.1.trans H.small.2)
  exact sr2lnkrtTuAsASMP_addr H.hokWide
    (sY := sr2lnkrtTuAsWP4eSY L nc η + 2)
    (kY := sr2lnkrtTuAsWP4eKY L nc η + 3 * sr2lnkrtTuAsTSK L nc om η)
    le_rfl (by omega) (by omega) hy hx

theorem Tight.sc (T : I.Tight nE) (H : I.Ok) (U : EdgeData I μ' CLS nE nT)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hnc : 0 < nc) (hη : 0 < η) :
    Sr2lnkrtTuAsASMPSc I.steps I.geo.Kc (I.split.nTag I.steps) (I.split.nFam I.steps)
      (I.split.nBlk I.steps) I.PA I.numJ I.nP I.Ywide := by
  have C := T.counts H U hset hF hnc hη
  have h := I.count_le_tail.trans (I.tail_le (H.hZb hset hF hη))
  have F := H.frontAt (nE := nE) (B0 := I.B0) (FTl := []) (OTl := []) hnc hη
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  exact ⟨F.one.trans H.small.2, F.zt.trans H.small.2, F.zKc.trans H.small.2,
    C.nTg_le.trans h, C.nF_le.trans h, F.znB.trans H.small.2, C.nPA_le.trans h, C.nJ_le.trans h,
    C.nP_le.trans h, (Nat.le_of_succ_le C.nInv_le).trans h⟩

/-- Counts needed only at the layout boundary. -/
structure AddressCounts (I : Sr2lnkrtTuAsASMCase A) (nE : ℕ) : Prop where
  e : I.csr.eOff I.numR ≤ I.Zb
  l : I.csr.lOff (I.numR * I.numJ) ≤ I.Zb
  c : I.PA * I.numR ≤ I.Zb
  rj : I.numR * I.numJ ≤ I.Zb
  ji : (I.numJ + 1) * I.numI ≤ I.Zb
  gt : L.nb * (I.shape nE).nT ≤ I.Zb
  wi : (I.shape nE).nI * (I.shape nE).totW ≤ I.Zb
  ei : (I.shape nE).nI * nE ≤ I.Zb
  u : I.items ≤ I.Zb

theorem Tight.addressCounts (T : I.Tight nE) (H : I.Ok)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hη : 0 < η) : I.AddressCounts nE := by
  unfold Tight at T
  obtain ⟨_,_,_,_,_,hE,hL,hC,_,hRJ,_,hJI,_,_,_,hGT,_,hWI,_,_,_,_,_,hU,_,_,_,hEI⟩ :=
    sr2lnkrtTuAsTP5_counts H.hNall.2.2.2 (sr2lnkrtTuAsWP4e_E_bounds hset hF hη H.pre.dom).1
      (by positivity) (by positivity) (by positivity) T
  refine ⟨Nat.le_of_succ_le (hE _ le_rfl), Nat.le_of_succ_le (hL _ le_rfl),
    Nat.le_of_succ_le (Nat.le_of_succ_le hC), (Nat.le_add_right _ 3).trans (Nat.le_of_succ_le hRJ),
    Nat.le_of_succ_le hJI, ?_, ?_, ?_, ?_⟩
  · have hg := Nat.le_of_succ_le (hGT _ 0 le_rfl (Nat.zero_le _))
    rw [zero_add, mul_one] at hg
    exact hg
  · rw [Nat.mul_comm]
    exact Nat.le_of_succ_le hWI
  · rw [Nat.mul_comm]
    exact Nat.le_of_succ_le (hEI _ _ le_rfl le_rfl)
  · exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans (Nat.le_of_succ_le hU)

end
end APSPResearch.Modular.SharedRows.Sr2lnkrtTuAsASMCase

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-! Construct both spatial parts of FRes3 for the actual loaded instance. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
namespace APSPResearch.Modular.SharedRows.Sr2lnkrtTuAsASMCase
open Light
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}

/-- The extra threshold is fixed before the input is chosen. -/
def addressThreshold (L : Sr2LaySpec) (nc : ℕ) :=
  max L.nb (max (sr2lnkreDn18WnC L nc) (sr2lnkrmNp L.nb 0))

theorem Tight.ad (T : I.Tight nE) (H : I.Ok) (U : EdgeData I μ' CLS nE nT)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hnc : 0 < nc) (hη : 0 < η)
    (ht : addressThreshold L nc ≤ I.N) :
    Sr2lnkrtTuAsASMPAd (I.fullQ nE) (I.fullU nE) I.Ywide := by
  have sc := T.sc H U hset hF hnc hη
  have C := T.counts H U hset hF hnc hη
  have X := T.addressCounts H hset hF hη
  have hz := I.count_le_tail.trans (I.tail_le (H.hZb hset hF hη))
  obtain ⟨hg,hw,_⟩ := show L.nb ≤ I.N ∧ sr2lnkreDn18WnC L nc ≤ I.N ∧ sr2lnkrmNp L.nb 0 ≤ I.N by
    simpa only [addressThreshold, max_le_iff] using ht
  have hy := H.small.1.trans H.small.2
  have hi := (Nat.le_mul_of_pos_left I.numI (Nat.succ_pos I.numJ)).trans X.ji
  have hT := U.nT_eq.le.trans (C.nT_le.trans hz)
  exact ⟨hT, C.nE_le.trans hz, sc.hTg, X.e.trans hz, C.nR_le.trans hz, X.ji.trans hz,
    X.c.trans hz, X.rj.trans hz, X.l.trans hz, sc.hKc, sc.hPA, sc.hJ, C.nI_le.trans hz,
    hi.trans hz, hw.trans hy, hg.trans hy, hT, C.nE_le.trans hz, X.gt.trans hz, X.u.trans hz,
    rfl, rfl, rfl, sc.hTg, C.nI_le.trans hz⟩

theorem Tight.p2 (T : I.Tight nE) (H : I.Ok) (U : EdgeData I μ' CLS nE nT)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hnc : 0 < nc) (hη : 0 < η) :
    Sr2lnkrtTuAsASMFResP2 I.PB I.Ywide (I.shape nE) := by
  have C := T.counts H U hset hF hnc hη
  have hz := I.count_le_tail.trans (I.tail_le (H.hZb hset hF hη))
  have F := H.frontAt (nE := nE) (B0 := I.B0) (FTl := []) (OTl := []) hnc hη
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  have h : I.Ywide ≤ I.PB + 500 * I.Ywide := by omega
  have h3 : I.N ^ sr2lnkrtTuAsTSK L nc om η ≤ I.PB + 500 * I.Ywide := H.small.2.trans h
  have hw : (I.shape nE).nW ≤ I.PB + 500 * I.Ywide := by
    change 3 * (I.split.nBlk I.steps) ≤ _
    have hb : I.split.nBlk I.steps ≤ I.Ywide := F.znB.trans H.small.2
    omega
  exact ⟨F.zW.trans h3, F.zN.trans h3, F.znT.trans h3, C.nE_le.trans (hz.trans h), hw,
    (Nat.le_of_succ_le C.nInv_le).trans (hz.trans h), F.znI.trans h3,
    (Nat.le_of_succ_le C.nMk_le).trans (hz.trans h), fun _ a => a.trans (Nat.le_add_right _ _), F.zJ.trans h3⟩

def Loaded.p (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : EdgeData I μ' CLS nE nT)
    (T : I.Tight nE) (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hnc : 0 < nc) (hη : 0 < η)
    (ht : addressThreshold L nc ≤ I.N) :
    Sr2lnkrtTuAsASMFResP I.lim I.PB I.Ywide I.steps I.geo.Kc (I.split.nTag I.steps)
      (I.split.nFam I.steps) (I.split.nBlk I.steps) I.PA I.numJ I.nP I.N nE I.EDG CLS
      ((I.shape nE).nI) I.B0 I.TUP I.PB (I.PB + sr2lnkrmNp L.nb 0)
      (I.geo.PV I.steps) (I.shape nE) (I.fullQ nE) (I.fullU nE) := by
  have sc := T.sc H U hset hF hnc hη
  have ad := T.ad H U hset hF hnc hη ht
  have p2 := T.p2 H U hset hF hnc hη
  have hz := I.count_le_tail.trans (I.tail_le (H.hZb hset hF hη))
  have X := T.addressCounts H hset hF hη
  have F := H.frontAt (nE := nE) (B0 := I.B0) (FTl := []) (OTl := []) hnc hη
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  have hch := (T.early H U hset hF hnc hη).le.trans B.i_hEDGPB
  have hEnd : sr2lnkrtTuLayEnd I.B0 (I.shape nE) ≤ I.PB := (Nat.le_add_right _ _).trans hch
  have qb := sr2lnkrtTuAsASMP_qb ad sc.hY hEnd
  obtain ⟨hb0,_,_,hoj,_,_,_,_,_,_,_,_,_,_,_,_,hrcl,hvof,_,hjof⟩ :=
    sr2lnkrtTuAsASMP_lay_le I.B0 (I.shape nE)
  have hy := H.small.1.trans H.small.2
  have htu : I.TUP ≤ I.PB := Nat.le_add_right _ _
  have hEO : I.csr.E_OFF + I.numR ≤ I.PB := by
    have hh := H.hblw.2.2.2.1
    omega
  have hLO : I.csr.L_OFF + I.numR * I.numJ ≤ I.PB := H.hblw.1.le.trans htu
  have hPH : I.PH ≤ I.PB := (Nat.le_add_right _ _).trans (H.hpb.trans htu)
  have hLV : I.csr.L_VAL ≤ I.PB := (Nat.le_add_right _ _).trans (H.hblw.2.1.trans htu)
  have hLo : I.csr.L_OFF ≤ I.PB := (Nat.le_add_right _ _).trans hLO
  have hEo : I.csr.E_OFF ≤ I.PB := (Nat.le_add_right _ _).trans hEO
  have hp : I.PB ≤ I.PB + 500 * I.Ywide := Nat.le_add_right _ _
  have hY : I.Ywide ≤ I.PB + 500 * I.Ywide := by omega
  have he : ∀ {x : ℕ}, x ≤ I.PB + 500 * I.Ywide →
      0 ≤ (x : ℤ) ∧ (x : ℤ) + 16 ≤ I.lim.word :=
    fun hx => ⟨Int.natCast_nonneg _, (H.yAddr hx).1⟩
  have hw := (max_le_iff.mp (max_le_iff.mp ht).2).1
  have hn := (max_le_iff.mp (max_le_iff.mp ht).2).2
  have hdd : (I.fullQ nE).DD ≤ I.PB + 500 * I.Ywide := by
    change 3 * sr2lnkreDn18WnC L nc * I.geo.Kc ≤ _
    rw [Nat.mul_comm _ I.geo.Kc]
    exact (sr2lnkrtTuAsB4_mul3c F.one F.zKc (hw.trans H.small.1)).trans (I.front_le.trans hY)
  have hA : I.PB + sr2lnkrmNp L.nb 0 ≤ I.PB + 500 * I.Ywide := by omega
  have hJ : (I.shape nE).totJ ≤ I.Ywide := F.zJ.trans H.small.2
  exact ⟨sc, ad, qb, ad.hFi, sc.hB, ad.hGc, ad.huGT, X.ei.trans hz, X.wi.trans hz, hJ, hEnd,
    hch, B.i_hEDGPB, U.hCLS.trans U.i_hEND, htu, hy, hEO, hLO, hoj.trans hEnd, ad.hnE, ad.hI,
    sc.hP, hjof.trans hEnd, hvof.trans hEnd, hrcl.trans hEnd, hEnd, hPH, hLV, hLo, sc.hJ,
    ad.hCz, ad.hRJ, ad.hR, ad.hGc, hdd, he (hEo.trans hp), he (hLo.trans hp),
    he (hLV.trans hp), he (hPH.trans hp), he hdd, hoj.trans hEnd,
    ⟨p2.hnW,p2.hnInv,p2.hnI,p2.hnMK⟩, ⟨(hb0.trans hEnd).trans hp,p2.hnT,p2.hnE⟩,
    ⟨hp,hA,F.zPV.trans (H.small.2.trans hY),p2.hnW,F.zSL.trans (H.small.2.trans hY)⟩,
    (by have := sc.hY; omega)⟩
end
end APSPResearch.Modular.SharedRows.Sr2lnkrtTuAsASMCase

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-! Extract the locals and the PV evaluator from the actual loader post. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
namespace APSPResearch.Modular.SharedRows.Sr2lnkrtTuAsASMCase
open Light
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}

theorem Loaded.locals (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (har : Sr2Arity S m) :
    Sr2lnkrtTuAsWP7bLoc (sr2lnkrtTuAsWP1c m) 4 (I.loc r) I.EDG I.TUP I.numI I.w := by
  have he : I.es.length = m := by simpa using har _ H.pre.dom
  have hd := B.header (I.fullQ nE) (I.fullQ_ok nE)
  unfold Hdr at hd
  have hpb : frame I.args (17 + m) = I.PB := by
    let a := sr2lcArgs I.csr I.N I.nP I.POOL I.SLOTS ++ [(I.FR : ℤ), I.PH, I.TUP] ++
      I.es.map (fun e : ℕ => (e : ℤ))
    have hl : a.length = 17 + m := by
      simp [a, sr2lcArgs, sr2stCsrArgs, he] <;> omega
    change (a ++ [(I.PB : ℤ)]).getD (17+m) 0 = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hl.le, hl, Nat.sub_self]
    rfl
  apply sr2lnkrtTuAsWP7b_loader
  · unfold sr2lnkrtTuAsWP1c
    omega
  · unfold sr2lnkrtTuAsWP1sb
    omega
  · rfl
  · rfl
  · rfl
  · rw [hpb]
    have := hd.hEDGe
    omega

def scr (I : Sr2lnkrtTuAsASMCase A) := I.PB + sr2lnkrmNp L.nb 0

def pvTime (I : Sr2lnkrtTuAsASMCase A) :=
  sr2lnkrtTuAsWP3Tpv L nc I.steps I.geo.Kc (sr2lnkreWm L nc)

/-- For a fixed family the word-width threshold is uniform. -/
theorem Loaded.pv (B : I.Loaded r μ' CLS nE nT) (H : I.Ok)
    (hnc : 0 < nc) (hη : 0 < η)
    (hb : L.nb ≤ I.N) (hw : 2 ^ sr2lnkreWm L nc ≤ I.N) :
    ∀ μ'' : ℕ → ℤ, (∀ a < I.scr, μ'' a = I.mem μ' a) →
      Sr2lnkrexG I.lim.word I.lim.space I.scr sr2lnkrtTuAsWP3Dpv
        (sr2lnkrtEdIn I.scr [(I.PB : ℤ), I.steps, I.scr] μ'') (sr2lnkrtTuAsWP3E L nc)
        [I.PB, I.steps, I.scr] (I.geo.PV I.steps) I.pvTime := by
  have hd := B.header (I.fullQ nE) (I.fullQ_ok nE)
  unfold Hdr at hd
  have F := H.frontAt (nE := nE) (B0 := I.B0) (FTl := []) (OTl := []) hnc hη
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  have hs : I.PB + (sr2lnkrmM L.nb + 32) + L.nb ≤ I.scr := by
    unfold scr sr2lnkrmNp sr2lnkrmM sr2lnkrmX
    omega
  have hsp : I.scr ≤ I.lim.space := (Nat.le_add_right _ 23).trans H.g0.hspP
  refine sr2lnkrtTuAsASMP_hG hk hL nc om hd.h3 hd.hks hd.hksle hd.hKc0 hs hsp H.g0.hsw ?_
  have hy := H.small.1.trans H.small.2
  obtain ⟨h1,h2,_⟩ := wide_parameters L nc om η
  exact sr2lnkrtTuAsASMP_pvB hk hL nc om (Y := I.Ywide)
    (sY := sr2lnkrtTuAsWP4eSY L nc η + 2)
    (kY := sr2lnkrtTuAsWP4eKY L nc η + 3 * sr2lnkrtTuAsTSK L nc om η)
    H.hokWide le_rfl (by omega) h2 (H.hNall.2.2.2.trans hy)
    (F.zt.trans H.small.2) (F.zKc.trans H.small.2) (hb.trans hy) (hw.trans hy) (F.zPV.trans H.small.2)

end
end APSPResearch.Modular.SharedRows.Sr2lnkrtTuAsASMCase

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# BLDA: the uniform program (first checkpoint)

FINDINGS.
* `design L nc om : Sr2lnkrtTuAsASMDesign` depends only on `L nc om` (N-free). `sp nl := TP15Spec nl 0 fx bx tailShs`,
  `fx = HFxOf ..`, `bx` = TP14j-matching rcl/vof/jof (`bx_shapes` is `rfl`), tail `WP1dShs (parC .. 0 (L.np-1))`.
* `Neu Ne = max Ne (max addressThreshold (max 2^Wm depAll))`: `Neu_ge/addr/pow/dep`, `neu_depth`, `hDall_tail/front/bucket`.
* `D.good` is generic: `design_good` (needs `0 <= Ce` and the T-bound at `Ne`).
* `build_of_run : RunObl -> Sr2lnkrtTuAsASMBuild` reduces Build to the run obligation at `planB`.
* (a) `sp_tail_sh`, `sp_tail_sz`, `sp_tail_run` (hsh of ASMT3_prog given `CfgTie`), `cfgTie_run`, `helpers_lookup`, `helpers_prefix`.
* (b) `bx_shapes`, `fx_cr/cn/cj/bd` (rfl); `WF_len/WO_len/WF_get/WO_get`; `tables_le` (entries <= Wm).
* (c) `rest_eq`: ASMEZRest SY = planB.rest under pins (producer: the record builder, later checkpoint).
RESIDUALS: `RunObl`; the pins of `rest_eq`; use of `tables_le`; design sizes are exact lengths (time bound later).
-/
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
namespace APSPResearch.Modular.SharedRows
open Light

namespace Sr2lnkrtTuAsBldA
variable (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc)

/-- Width tables `nktWd g k`. -/
def wr (k : ℕ) : List ℕ := (List.range L.nb).map fun g =>
  if k = 0 then sr2lnksFT L nc g + sr2lnksFS L nc g
  else if k = 1 then sr2lnksOT L nc g + sr2lnksOS L nc g else sr2lnksUS L nc g

def Wn : ℕ := sr2lnkreDn18WnC L nc

/-- Numeric record of the sig tables (only `Wn` enters code). -/
def nu : Sr2lnkrtTuAsWP5dNum where
  J := 0
  Wm := sr2lnkreWm L nc
  Rm := 0
  M := sr2lnkrmM L.nb
  X := 0
  wm := sr2lnkreWm L nc
  wm0 := sr2lnkreWm L nc
  wm1 := sr2lnkreWm L nc
  wy := sr2lnkreWm L nc
  Wn := Wn L nc

def sg : Sr2lnkrtTuAsWP5aFree := sr2lnkrtTuAsWP5dSig L nc om (nu L nc)

def eT := sr2lnkrtTuAsWP5d_eT (sg L nc om) (sr2lnkrtTuAsASMΛt L)
def eE := sr2lnkrtTuAsWP5d_eE (sg L nc om) (sr2lnkrtTuAsASMΛt L)
def eP := sr2lnkrtTuAsWP5d_eP (sg L nc om) (sr2lnkrtTuAsASMΛt L)
def eR : ℕ → ℕ → Sr2lnkrexE := sr2lnkrtTuNxRlB (wr L nc 0) (wr L nc 1) (wr L nc 2) (sr2lnkrtTuAsASMΛt L) (Wn L nc)

def fx0 : Sr2lnkrtTuAsHFx :=
  sr2lnkrtTuAsHFxOf (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc) (sr2lnkreHY L nc)
    (sr2lnkreFV L nc) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkreFF L nc) (sr2lnkrpdFI L nc) (sr2lnkrtTuAsASMΛt L)
    (sr2lnkrmM L.nb) sr2lnkrtTuSlnW sr2lnkrtTuSlEDGE sr2lnkrtTuSlPOOL sr2lnkrtTuSlFR (Wn L nc) 0
    (eT L nc om) (eE L nc om) (eP L nc om) (eR L nc) (eT L nc om) (eE L nc om) (eP L nc om)

/-- BLDRK fix: the family-index bodies `bk bb bk1` use the `rF`-radix family code `FF` (`Z.famIx` is the `rF` encoding; `EdSvFx FF`),
not `FT` as in `sr2lnkrtTuAsHFxOf`. -/
def fx : Sr2lnkrtTuAsHFx :=
  { fx0 L nc om with
    bk := sr2lnkrtEdStFxE (sr2lnkreFF L nc) (sr2lnkreFA L nc) (sr2lnkreHY L nc) (sr2lnkrtTuAsASMΛt L) (3 + sr2lnkrtTuLayK + 4) (3 + sr2lnkrtTuLayK + 2)
    bb := .eq (sr2lnkrtEdStFxE (sr2lnkreFF L nc) (sr2lnkreFA L nc) (sr2lnkreHY L nc) (sr2lnkrtTuAsASMΛt L) (3 + sr2lnkrtTuLayK + 4) (3 + sr2lnkrtTuLayK + 2))
      (sr2lnkrtEdStFxE (sr2lnkreFF L nc) (sr2lnkreFA L nc) (sr2lnkreHY L nc) (sr2lnkrtTuAsASMΛt L) (3 + sr2lnkrtTuLayK + 4) (3 + sr2lnkrtTuLayK + 3)) (.c 0) (.c 1)
    bk1 := sr2lnkrtEdStFxE (sr2lnkreFF L nc) (sr2lnkreFA L nc) (sr2lnkreHY L nc) (sr2lnkrtTuAsASMΛt L) (3 + sr2lnkrtTuLayK + 4) (3 + sr2lnkrtTuLayK + 3) }

def bx : Sr2lnkrtTuAsHBx where
  rcl := sr2lnkrtTuAsGLRclE (sr2lnkrtTuAsENB9Row (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc)
    (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc))
  vof := sr2lnkrtTuChBVofE (sr2lnkrtTuAsENB9Row (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc)
    (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc))
  jof := sr2lnkrtTuAsTPChBJofE (sr2lnkrtTuAsENDpIE (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreFA L nc)
    (sr2lnkreFT L nc) (sr2lnkrtTuAsASMΛt L) (sr2lnkreWF L nc) (sr2lnkreWO L nc) sr2lnkrtTuLayK sr2lnkrtTuSlFR sr2lnkrtTuSlnT
    sr2lnkrtTuSlnF sr2lnkrtTuSlnB sr2lnkrtTuSlNB sr2lnkrtTuSlNO sr2lnkrtTuSlnW sr2lnkrtTuSlPA sr2lnkrtTuSlSL
    sr2lnkrtTuSlAO)


/-! ### Canonical N-free radix families -/
def faC : Sr2lnkrexrF := sr2lnkrtTuAsNU11_famOf L.nb 5 fun g q =>
  if q = 0 then sr2lnksTG L nc g else if q = 1 then sr2lnksCH L nc g else if q = 2 then sr2lnksFS L nc g else
    if q = 3 then sr2lnksOS L nc g else sr2lnksUS L nc g
def ecFTC : Sr2lnkrexrF := sr2lnkrtTuAsNU11_famOf L.nb 2 fun g q => if q = 0 then sr2lnksTG L nc g else sr2lnksCH L nc g
def egFTC : Sr2lnkrexrF := sr2lnkrtTuAsNU11_famOf L.nb 2 fun g q =>
  if q = 0 then (sr2lnksPos L nc g).h - (sr2lnksPos L nc g).yi else (sr2lnksPos L nc g).yi

def frC : Sr2lnkrtTuAsWP5aFree :=
  sr2lnkrtTuAsWP5dFr (sg L nc om) (sr2lnkrtTuAsASMΛt L) 0 0 0 0 0 0 0 0 0 (wr L nc 0) (wr L nc 1) (wr L nc 2)

def dC : Sr2lnkrtTuAsNU11CfgD where
  hb := 0
  Zb := 0
  phSrc := 0
  ec_FT := ecFTC L nc
  ec_FA := faC L nc
  ec_wm := 0
  ec_X := 0
  eg_FT := egFTC L nc
  eg_FA := faC L nc
  eg_wm := 0
  eg_X := 0
  eg_HY := (egFTC L nc).wl
  er_X := 0
  er_N8 := 0
  er_Cb8 := 0
  er_Y8 := 0
  er_sPV8 := (frC L nc om).er_sPV8
  er_sN8 := (frC L nc om).er_sN8
  er_tS8 := 0
  er_tF8 := 0
  er_eS8 := (frC L nc om).er_eS8
  er_eF8 := (frC L nc om).er_eF8
  en_X := 0
  en_N8 := 0
  en_Y8 := 0
  en_sPOOL8 := (frC L nc om).en_sPOOL8
  en_sPA8 := (frC L nc om).en_sPA8
  en_snPv8 := (frC L nc om).en_snPv8
  en_sN8 := (frC L nc om).en_sN8
  en_snP8 := (frC L nc om).en_snP8
  en_snJ8 := (frC L nc om).en_snJ8
  en_tS8 := 0
  en_tF8 := 0
  en_eS8 := (frC L nc om).en_eS8
  en_eF8 := (frC L nc om).en_eF8

def sdC : Sr2lnkrtTuAsNU11SigD where
  sig_FT := (sg L nc om).sig_FT
  sig_TabT := (sg L nc om).sig_TabT
  sig_MetaT := (sg L nc om).sig_MetaT
  sig_WM0T := (sg L nc om).sig_WM0T
  sig_WM1T := (sg L nc om).sig_WM1T
  sig_WmT := 0
  sig_RmT := 0
  sig_WnT := (sg L nc om).sig_WnT
  sig_mkT := 0
  sig_XT := 0
  sig_wmT := 0
  sig_wm0T := 0
  sig_wm1T := 0
  sig_FP := (sg L nc om).sig_FP
  sig_TabP := (sg L nc om).sig_TabP
  sig_MetaP := (sg L nc om).sig_MetaP
  sig_WM0P := (sg L nc om).sig_WM0P
  sig_WM1P := (sg L nc om).sig_WM1P
  sig_WmP := 0
  sig_RmP := 0
  sig_WnP := (sg L nc om).sig_WnP
  sig_mkP := 0
  sig_XP := 0
  sig_wmP := 0
  sig_wm0P := 0
  sig_wm1P := 0
  sig_FE := (sg L nc om).sig_FE
  sig_TabE := (sg L nc om).sig_TabE
  sig_MetaE := (sg L nc om).sig_MetaE
  sig_WM0E := (sg L nc om).sig_WM0E
  sig_WM1E := (sg L nc om).sig_WM1E
  sig_WmE := 0
  sig_RmE := 0
  sig_WnE := (sg L nc om).sig_WnE
  sig_mkE := 0
  sig_XE := 0
  sig_wmE := 0
  sig_wm0E := 0
  sig_wm1E := 0
  sig_HYE := (sg L nc om).sig_HYE
  sig_wyE := 0

/-- The family-constant record of the tail (`WP1d`), N-free. -/
def parC (pIn pOut : ℕ) : Sr2lnkrtTuAsWP1dPar :=
  let d := dC L nc om
  let sd := sdC L nc om
  let Λ := sr2lnkrtTuAsASMΛt L
  ⟨pIn, pOut, L.nb,
   sr2lnkrtTuNxTB sd.sig_TabT sd.sig_MetaT sd.sig_WM0T sd.sig_WM1T sd.sig_FT Λ sd.sig_WnT (3 + sr2lnkrtTuSlFR) (3 + sr2lnkrtTuSlnT) (3 + sr2lnkrtTuSlnF) (3 + sr2lnkrtTuSlnB) (7 + sr2lnkrtTuLayK) (8 + sr2lnkrtTuLayK),
   sr2lnkrtTuNxEB sd.sig_TabE sd.sig_MetaE sd.sig_WM0E sd.sig_WM1E sd.sig_HYE sd.sig_FE Λ sd.sig_WnE (3 + sr2lnkrtTuSlFR) (3 + sr2lnkrtTuSlnT) (3 + sr2lnkrtTuSlnF) (3 + sr2lnkrtTuSlnB) (8 + sr2lnkrtTuLayK),
   sr2lnkrtTuNxTB sd.sig_TabP sd.sig_MetaP sd.sig_WM0P sd.sig_WM1P sd.sig_FP Λ sd.sig_WnP (3 + sr2lnkrtTuSlFR) (3 + sr2lnkrtTuSlnT) (3 + sr2lnkrtTuSlnF) (3 + sr2lnkrtTuSlnB) (10 + sr2lnkrtTuLayK) (12 + sr2lnkrtTuLayK),
   8,
   sr2lnkrtTuAsTWEgB sr2lnkrtTuLayK sr2lnkrtTuSlEDGE d.eg_FT d.eg_FA d.eg_HY Λ,
   sr2lnkrtTuTlErB sr2lnkrtTuLayK sr2lnkrtTuSlEDGE d.er_sPV8 d.er_sN8 d.er_eS8 d.er_eF8,
   sr2lnkrtTuTlEnB sr2lnkrtTuLayK sr2lnkrtTuSlEDGE d.en_sPOOL8 d.en_sPA8 d.en_snPv8 d.en_sN8 d.en_snP8 d.en_snJ8 d.en_eS8 d.en_eF8,
   sr2lnkrtTuAsNU8ClB sr2lnkrtTuLayK sr2lnkrtTuSlEDGE sr2lnkrtTuSlPA d.ec_FT d.ec_FA Λ⟩

/-- Which fields of a run cfg data record the program reads. -/
structure CfgTie (d : Sr2lnkrtTuAsNU11CfgD) (sd : Sr2lnkrtTuAsNU11SigD) : Prop where
  ec_FT : d.ec_FT = (dC L nc om).ec_FT
  ec_FA : d.ec_FA = (dC L nc om).ec_FA
  eg_FT : d.eg_FT = (dC L nc om).eg_FT
  eg_FA : d.eg_FA = (dC L nc om).eg_FA
  eg_HY : d.eg_HY = (dC L nc om).eg_HY
  er_sPV8 : d.er_sPV8 = (dC L nc om).er_sPV8
  er_sN8 : d.er_sN8 = (dC L nc om).er_sN8
  er_eS8 : d.er_eS8 = (dC L nc om).er_eS8
  er_eF8 : d.er_eF8 = (dC L nc om).er_eF8
  en_sPOOL8 : d.en_sPOOL8 = (dC L nc om).en_sPOOL8
  en_sPA8 : d.en_sPA8 = (dC L nc om).en_sPA8
  en_snPv8 : d.en_snPv8 = (dC L nc om).en_snPv8
  en_sN8 : d.en_sN8 = (dC L nc om).en_sN8
  en_snP8 : d.en_snP8 = (dC L nc om).en_snP8
  en_snJ8 : d.en_snJ8 = (dC L nc om).en_snJ8
  en_eS8 : d.en_eS8 = (dC L nc om).en_eS8
  en_eF8 : d.en_eF8 = (dC L nc om).en_eF8
  sd : sd.sig_FT = (sdC L nc om).sig_FT ∧ sd.sig_TabT = (sdC L nc om).sig_TabT ∧ sd.sig_MetaT = (sdC L nc om).sig_MetaT ∧
    sd.sig_WM0T = (sdC L nc om).sig_WM0T ∧ sd.sig_WM1T = (sdC L nc om).sig_WM1T ∧ sd.sig_WnT = (sdC L nc om).sig_WnT ∧
    sd.sig_FP = (sdC L nc om).sig_FP ∧ sd.sig_TabP = (sdC L nc om).sig_TabP ∧ sd.sig_MetaP = (sdC L nc om).sig_MetaP ∧
    sd.sig_WM0P = (sdC L nc om).sig_WM0P ∧ sd.sig_WM1P = (sdC L nc om).sig_WM1P ∧ sd.sig_WnP = (sdC L nc om).sig_WnP ∧
    sd.sig_FE = (sdC L nc om).sig_FE ∧ sd.sig_TabE = (sdC L nc om).sig_TabE ∧ sd.sig_MetaE = (sdC L nc om).sig_MetaE ∧
    sd.sig_WM0E = (sdC L nc om).sig_WM0E ∧ sd.sig_WM1E = (sdC L nc om).sig_WM1E ∧ sd.sig_WnE = (sdC L nc om).sig_WnE ∧
    sd.sig_HYE = (sdC L nc om).sig_HYE

theorem par_tie (d : Sr2lnkrtTuAsNU11CfgD) (sd : Sr2lnkrtTuAsNU11SigD) (Dm : ℕ) (h : Sr2lnkrtTuHv) (ks : ℕ → ℕ)
    (pIn pOut : ℕ) (H : CfgTie L nc om d sd) :
    (⟨pIn, pOut, L.nb, (sr2lnkrtTuAsNU11_cfg d sd Dm h (sr2lnkrtTuAsASMΛt L) ks).eT, (sr2lnkrtTuAsNU11_cfg d sd Dm h (sr2lnkrtTuAsASMΛt L) ks).eE,
      (sr2lnkrtTuAsNU11_cfg d sd Dm h (sr2lnkrtTuAsASMΛt L) ks).eP, 8, (sr2lnkrtTuAsNU11_cfg d sd Dm h (sr2lnkrtTuAsASMΛt L) ks).bEg,
      (sr2lnkrtTuAsNU11_cfg d sd Dm h (sr2lnkrtTuAsASMΛt L) ks).bEr, (sr2lnkrtTuAsNU11_cfg d sd Dm h (sr2lnkrtTuAsASMΛt L) ks).bEn,
      (sr2lnkrtTuAsNU11_cfg d sd Dm h (sr2lnkrtTuAsASMΛt L) ks).bEc⟩ : Sr2lnkrtTuAsWP1dPar) = parC L nc om pIn pOut := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, b⟩ := H
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19⟩ := b
  simp only [parC, sr2lnkrtTuAsNU11_cfg, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
    s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]


section Inst
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (N : ℕ) (es : List ℕ)

theorem wr_eq (k : ℕ) : sr2lnkrtTuAsASMT6_wr (sr2lnkreΓ hk hL nc om η N es) k = wr L nc k := by
  unfold sr2lnkrtTuAsASMT6_wr wr
  rw [sr2lnks_G]
  rfl

theorem faC_eq : sr2lnkrtTuAsNU11_FA (sr2lnkreΓ hk hL nc om η N es) = faC L nc := by
  unfold sr2lnkrtTuAsNU11_FA faC
  rw [sr2lnks_G]
  rfl

theorem ecFT_eq : sr2lnkrtTuAsNU11_ecFT (sr2lnkreΓ hk hL nc om η N es) = ecFTC L nc := by
  unfold sr2lnkrtTuAsNU11_ecFT ecFTC
  rw [sr2lnks_G]
  rfl

theorem egFT_eq : sr2lnkrtTuAsNU11_egFT (sr2lnkreΓ hk hL nc om η N es) (sr2lnkreZ hk hL nc om η N es) = egFTC L nc := by
  unfold sr2lnkrtTuAsNU11_egFT egFTC
  rw [sr2lnks_G]
  rfl

theorem HY_eq : sr2lnkrtTuAsNU11_HY (sr2lnkreΓ hk hL nc om η N es) (sr2lnkreZ hk hL nc om η N es) = (egFTC L nc).wl := by
  unfold sr2lnkrtTuAsNU11_HY
  rw [egFT_eq]

theorem Wn_eq : (sr2lnkreΓ hk hL nc om η N es).nktW = Wn L nc := sr2lnkreDn18_nktW_eq hk hL nc om η N es

end Inst

/-! ### The uniform program -/

def tailShs : List Sr2lnkrtTuAsHSh := sr2lnkrtTuAsWP1dShs (parC L nc om 0 (L.np - 1))

/-- The helper specification. Only `nl`, `fx`, `bx` and the tail shapes are read (`TP15Spec`). -/
def sp (nl : ℕ) : Sr2lnkrtTuAsHSpec :=
  sr2lnkrtTuAsTP15Spec nl 0 (fx L nc om) (bx L nc om) (tailShs L nc om)

/-- Every static expression of the program (front, bucket, tail, `PV`, `lam`). -/
def staticExprs : List Sr2lnkrexE :=
  ((sr2lnkrtTuAsHFrontShs (fx L nc om) ++ sr2lnkrtTuAsHBShs (bx L nc om) ++ tailShs L nc om).flatMap
    sr2lnkrtTuAsWP1dExprs) ++ [sr2lnkrtTuAsWP3E L nc, Sr2lnkrtTuAsPrefill.lamE L nc]

def depAll : ℕ := (staticExprs L nc om).foldr (fun e a => max (3 + sr2lnkrexDep e) a) 0

theorem dep_le {e : Sr2lnkrexE} (he : e ∈ staticExprs L nc om) : 3 + sr2lnkrexDep e ≤ depAll L nc om := by
  unfold depAll
  generalize staticExprs L nc om = l at he
  induction l with
  | nil => simp at he
  | cons x l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 he with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

/-- **The design.** Table sizes are the exact lengths of the embedded tables; width bounds are `Wm`. -/
noncomputable def design : Sr2lnkrtTuAsASMDesign where
  sp := sp L nc om
  lW0 := (sr2lnkreWF L nc).length
  wm0 := sr2lnkreWm L nc
  lW1 := (sr2lnkreWO L nc).length
  wm1 := sr2lnkreWm L nc
  lTabS := (sr2lnkrfTab L nc om).length
  lMetaS := (sr2lnkrfMeta L nc).length
  lFS := (sr2lnkreFT L nc).wl.length
  wms := sr2lnkreWm L nc
  lHY := (sr2lnkreHY L nc).length
  wy := sr2lnkreWm L nc
  Wn := Wn L nc
  lR0 := (wr L nc 0).length
  wr0 := sr2lnkreWm L nc
  lR1 := (wr L nc 1).length
  wr1 := sr2lnkreWm L nc
  lR2 := (wr L nc 2).length
  wr2 := sr2lnkreWm L nc
  Kk := sr2lnkrtTuLayK

/-- The uniform threshold. -/
noncomputable def Neu (Ne : ℕ) : ℕ :=
  max Ne (max (Sr2lnkrtTuAsASMCase.addressThreshold L nc) (max (2 ^ sr2lnkreWm L nc) (depAll L nc om)))

theorem Neu_ge (Ne : ℕ) : Ne ≤ Neu L nc om Ne := le_max_left _ _
theorem Neu_addr (Ne : ℕ) : Sr2lnkrtTuAsASMCase.addressThreshold L nc ≤ Neu L nc om Ne := (le_max_left _ _).trans (le_max_right _ _)
theorem Neu_pow (Ne : ℕ) : 2 ^ sr2lnkreWm L nc ≤ Neu L nc om Ne :=
  ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
theorem Neu_dep (Ne : ℕ) {e : Sr2lnkrexE} (he : e ∈ staticExprs L nc om) : 3 + sr2lnkrexDep e ≤ Neu L nc om Ne :=
  (dep_le L nc om he).trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))


/-! ### Checks (a): tail shapes and helper lookup -/

theorem sp_nl (nl : ℕ) : (sp L nc om nl).nl = nl := rfl

theorem sp_tail_sh (nl : ℕ) : (sp L nc om nl).tail.map (·.sh) = tailShs L nc om := by
  simp [sp, sr2lnkrtTuAsTP15Spec, List.map_map, Function.comp_def]


/-- The tail shapes against the loader/`T3` consumer (`hsh` of `ASMT3_prog`), for every run cfg whose data match. -/
theorem sp_tail_run (nl pIn pOut : ℕ) (hIn : pIn = 0) (hOut : pOut = L.np - 1)
    (d : Sr2lnkrtTuAsNU11CfgD) (sd : Sr2lnkrtTuAsNU11SigD) (Dm : ℕ) (h : Sr2lnkrtTuHv) (ks : ℕ → ℕ)
    (H : CfgTie L nc om d sd) {G : ℕ} (hG : G = L.nb) :
    (sp L nc om nl).tail.map (·.sh) = sr2lnkrtTuAsWP1dShs
      ⟨pIn, pOut, G, (sr2lnkrtTuAsNU11_cfg d sd Dm h (sr2lnkrtTuAsASMΛt L) ks).eT,
        (sr2lnkrtTuAsNU11_cfg d sd Dm h (sr2lnkrtTuAsASMΛt L) ks).eE, (sr2lnkrtTuAsNU11_cfg d sd Dm h (sr2lnkrtTuAsASMΛt L) ks).eP, 8,
        (sr2lnkrtTuAsNU11_cfg d sd Dm h (sr2lnkrtTuAsASMΛt L) ks).bEg, (sr2lnkrtTuAsNU11_cfg d sd Dm h (sr2lnkrtTuAsASMΛt L) ks).bEr,
        (sr2lnkrtTuAsNU11_cfg d sd Dm h (sr2lnkrtTuAsASMΛt L) ks).bEn, (sr2lnkrtTuAsNU11_cfg d sd Dm h (sr2lnkrtTuAsASMΛt L) ks).bEc⟩ := by
  subst hIn hOut hG
  rw [sp_tail_sh, par_tie L nc om d sd Dm h ks 0 (L.np - 1) H]
  rfl

theorem mem_static_tail {sh : Sr2lnkrtTuAsHSh} {e : Sr2lnkrexE} (hs : sh ∈ tailShs L nc om)
    (he : e ∈ sr2lnkrtTuAsWP1dExprs sh) : e ∈ staticExprs L nc om := by
  unfold staticExprs
  refine List.mem_append_left _ (List.mem_flatMap.2 ⟨sh, ?_, he⟩)
  exact List.mem_append_right _ hs

theorem mem_static_front {sh : Sr2lnkrtTuAsHSh} {e : Sr2lnkrexE} (hs : sh ∈ sr2lnkrtTuAsHFrontShs (fx L nc om))
    (he : e ∈ sr2lnkrtTuAsWP1dExprs sh) : e ∈ staticExprs L nc om := by
  unfold staticExprs
  refine List.mem_append_left _ (List.mem_flatMap.2 ⟨sh, ?_, he⟩)
  exact List.mem_append_left _ (List.mem_append_left _ hs)

theorem mem_static_bucket {sh : Sr2lnkrtTuAsHSh} {e : Sr2lnkrexE} (hs : sh ∈ sr2lnkrtTuAsHBShs (bx L nc om))
    (he : e ∈ sr2lnkrtTuAsWP1dExprs sh) : e ∈ staticExprs L nc om := by
  unfold staticExprs
  refine List.mem_append_left _ (List.mem_flatMap.2 ⟨sh, ?_, he⟩)
  exact List.mem_append_left _ (List.mem_append_right _ hs)

theorem mem_static_pv : sr2lnkrtTuAsWP3E L nc ∈ staticExprs L nc om := by
  unfold staticExprs; simp

theorem mem_static_lam : Sr2lnkrtTuAsPrefill.lamE L nc ∈ staticExprs L nc om := by
  unfold staticExprs; simp

section PlanChecks
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested} {hL : Sr2LaySpecOK S L} {nc : ℕ}
  {om : Sr2lnkxOm L nc} {m : ℕ} {η : ℚ}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)}
  (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hnc : 0 < nc) (hη : 0 < η) (Ce : ℝ) (Ke Ne : ℕ)

/-- The plan of the design at the raised threshold. -/
noncomputable abbrev planB : Sr2lnkrtTuAsASMPlan QE m η :=
  (design L nc om).plan QE m hset hF hnc hη Ce Ke (Neu L nc om Ne)


/-- Helper lookup: the four appended helpers (`Prefill.lookup`) and the original prefix (`Prefill.prefix_at`). -/
theorem helpers_lookup (I : Sr2lnkrtTuAsASMCase (planB (QE := QE) (m := m) (η := η) hset hF hnc hη Ce Ke Ne))
    (H : I.Ok) :
    let hT := I.hb + 1 + (QE.H η I.nl (I.hb + 1) (sr2lnkrmNp L.nb 0)).length
    let tsz := sr2lnkrtTuAsHTailSz (sp L nc om I.nl).tail
    I.P[Sr2lnkrtTuAsPrefill.first hT tsz]? = some (sr2lake3sStBody (Sr2lnkrtTuAsPrefill.first hT tsz + 1) sr2lnkrtTuLayK) ∧
    I.P[Sr2lnkrtTuAsPrefill.first hT tsz + 1]? = some (sr2lake3FillBody (Sr2lnkrtTuAsPrefill.first hT tsz + 2)) ∧
    I.P[Sr2lnkrtTuAsPrefill.first hT tsz + 2]? = some
      (sr2lnkrexBody 3 1 (I.nl + 1) (I.nl + 2) I.nl (Sr2lnkrtTuAsPrefill.lamE L nc)) ∧
    I.P[Sr2lnkrtTuAsPrefill.entry hT tsz]? = some (Sr2lnkrtTuAsPrefill.body hT (Sr2lnkrtTuAsPrefill.first hT tsz)) :=
  (fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) (sr2lnkrtTuAsASMRP_lookup (L := L) (nc := nc) (sp := sp L nc om I.nl) H.hin rfl rfl)

theorem helpers_prefix (I : Sr2lnkrtTuAsASMCase (planB (QE := QE) (m := m) (η := η) hset hF hnc hη Ce Ke Ne))
    (H : I.Ok) :
    Sr2lnkraAt I.P I.nl I.i I.hb (planB (QE := QE) (m := m) (η := η) hset hF hnc hη Ce Ke Ne |>.body I.nl I.hb (sr2lnkrmNp L.nb 0))
      (sr2lnkrtTuAsTP17H (QE.body η I.nl (I.hb + 1) (sr2lnkrmNp L.nb 0)) (QE.H η I.nl (I.hb + 1) (sr2lnkrmNp L.nb 0))
        (sp L nc om I.nl) I.hb (sr2lnkrtTuAsTDPDivBody (I.nl + 1) (I.nl + 2) I.nl)
        (sr2lnkrexBody 3 2 (I.nl + 1) (I.nl + 2) I.nl (sr2lnkrtTuAsWP3E L nc))) :=
  Sr2lnkrtTuAsPrefill.prefix_at H.hin


theorem neu_le (I : Sr2lnkrtTuAsASMCase (planB (QE := QE) (m := m) (η := η) hset hF hnc hη Ce Ke Ne))
    (H : I.Ok) : Neu L nc om Ne ≤ I.N := (le_max_right _ _).trans H.hN

/-- Thresholds feed `Tight.ad`, `B.pv`, and every static depth. -/
theorem neu_addr (I : Sr2lnkrtTuAsASMCase (planB (QE := QE) (m := m) (η := η) hset hF hnc hη Ce Ke Ne))
    (H : I.Ok) : Sr2lnkrtTuAsASMCase.addressThreshold L nc ≤ I.N := (Neu_addr L nc om Ne).trans (neu_le hset hF hnc hη Ce Ke Ne I H)







end PlanChecks

/-! ### Checks (b): bucket and front expressions -/

section Bucket
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (N : ℕ) (es : List ℕ)

/-- The five bucket block shapes are the three `hq*` bodies of `TP14BRes`/ASMR1a (RCL, VOF, JOF at the table
lists `FTl = WF`, `OTl = WO`). -/
theorem bx_shapes :
    sr2lnkrtTuAsHBShs (bx L nc om) =
      [.s3 sr2lnkrtTuLayK (sr2lnkrtTuBqE sr2lnkrtTuLayK
        (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk)
          (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
          (sr2lnkrtTuAsGLRclE (sr2lnkrtTuAsENB9Row (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc)
            (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc))))),
       .s3 sr2lnkrtTuLayK (sr2lnkrtTuBqE sr2lnkrtTuLayK
        (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk)
          (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
          (sr2lnkrtTuChBVofE (sr2lnkrtTuAsENB9Row (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc)
            (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc))))),
       .s3 4 (.c 0), .sv3 sr2lnkrtTuJiAdE sr2lnkrtTuJiValE,
       .s3 sr2lnkrtTuLayK (sr2lnkrtTuBqE sr2lnkrtTuLayK
        (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk1)
          (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
          (sr2lnkrtTuAsTPChBJofE (sr2lnkrtTuAsENDpIE (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreFA L nc)
            (sr2lnkreFT L nc) (sr2lnkrtTuAsASMΛt L) (sr2lnkreWF L nc) (sr2lnkreWO L nc) sr2lnkrtTuLayK sr2lnkrtTuSlFR sr2lnkrtTuSlnT
            sr2lnkrtTuSlnF sr2lnkrtTuSlnB sr2lnkrtTuSlNB sr2lnkrtTuSlNO sr2lnkrtTuSlnW sr2lnkrtTuSlPA sr2lnkrtTuSlSL
            sr2lnkrtTuSlAO))))] := rfl

theorem WF_len : (sr2lnkreWF L nc).length = L.nb := by simp [sr2lnkreWF]
theorem WO_len : (sr2lnkreWO L nc).length = L.nb := by simp [sr2lnkreWO]
theorem WF_get {g : ℕ} (hg : g < L.nb) :
    (sr2lnkreWF L nc).getD g 0 = (sr2lnkreΓ hk hL nc om η N es).fT g := by
  simp [sr2lnkreWF, List.getD_eq_getElem?_getD, hg]
  rfl
theorem WO_get {g : ℕ} (hg : g < L.nb) :
    (sr2lnkreWO L nc).getD g 0 = (sr2lnkreΓ hk hL nc om η N es).oT g := by
  simp [sr2lnkreWO, List.getD_eq_getElem?_getD, hg]
  rfl

theorem fx_bd : (fx L nc om).bd = sr2lnkrtTuPtDE sr2lnkrtTuSlDWE sr2lnkrtTuSlnW (3 + sr2lnkrtTuLayK) := rfl


/-! Width bounds: every embedded table entry is `<= Wm` (the design's `wm*`, `wms`, `wy`, `wr*`). -/


end Bucket



/-- The `good` field of the design (generic `D.good`) at the raised threshold. -/
theorem design_good {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested} {hL : Sr2LaySpecOK S L} {nc : ℕ}
    {om : Sr2lnkxOm L nc} {m : ℕ} {η : ℚ} {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)}
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hnc : 0 < nc) (hη : 0 < η) (Ce : ℝ) (Ke Ne : ℕ)
    (hCe : 0 ≤ Ce) (hTed : ∀ N es, Ne ≤ N → S.dom (es.map (srExchRate N)) →
      (QE.T η N es : ℝ) ≤ sr2lcPow Ce Ke N (sr2lnkraE S L η N es)) :
    (planB (QE := QE) (m := m) (η := η) hset hF hnc hη Ce Ke Ne).Good :=
  (design L nc om).good QE m hset hF hnc hη Ce Ke (Neu L nc om Ne) hCe
    (fun N es hN hd => hTed N es ((Neu_ge L nc om Ne).trans hN) hd)


section RunTie
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (N : ℕ) (es : List ℕ)

/-- The cfg data of `ASMT2a.hcfg` at the instance fit the canonical record (`CfgTie`), once `Fr` is the canonical
`WP5dFr` over `Bld.sg` and the `wr` lists are the canonical ones. -/
theorem cfgTie_run (nu' : Sr2lnkrtTuAsWP5dNum) (hnu : nu'.Wn = Wn L nc) (Fr : Sr2lnkrtTuAsWP5aFree) (hb phSrc Nn Wm tT tE tP tR tF Zb nP : ℕ) (wr0 wr1 wr2 : List ℕ)
    (hFr : Fr = sr2lnkrtTuAsWP5dFr (sr2lnkrtTuAsWP5dSig L nc om nu') (sr2lnkrtTuAsASMΛt L) hb phSrc Nn Wm tT tE tP tR tF wr0 wr1 wr2)
    (h0 : wr0 = sr2lnkrtTuAsASMT6_wr (sr2lnkreΓ hk hL nc om η N es) 0)
    (h1 : wr1 = sr2lnkrtTuAsASMT6_wr (sr2lnkreΓ hk hL nc om η N es) 1)
    (h2 : wr2 = sr2lnkrtTuAsASMT6_wr (sr2lnkreΓ hk hL nc om η N es) 2) :
    CfgTie L nc om { hb := Fr.cfg_hb, Zb := Zb, phSrc := Fr.cfg_phSrc, ec_FT := (sr2lnkrtTuAsNU11_ecFT (sr2lnkreΓ hk hL nc om η N es)), ec_FA := (sr2lnkrtTuAsNU11_FA (sr2lnkreΓ hk hL nc om η N es)), ec_wm := (sr2lnkrtTuAsNU11_wm (sr2lnkreΓ hk hL nc om η N es) (sr2lnkreZ hk hL nc om η N es)), ec_X := Zb, eg_FT := (sr2lnkrtTuAsNU11_egFT (sr2lnkreΓ hk hL nc om η N es) (sr2lnkreZ hk hL nc om η N es)), eg_FA := (sr2lnkrtTuAsNU11_FA (sr2lnkreΓ hk hL nc om η N es)), eg_wm := (sr2lnkrtTuAsNU11_wm (sr2lnkreΓ hk hL nc om η N es) (sr2lnkreZ hk hL nc om η N es)), eg_X := Zb, eg_HY := (sr2lnkrtTuAsNU11_HY (sr2lnkreΓ hk hL nc om η N es) (sr2lnkreZ hk hL nc om η N es)), er_X := Zb, er_N8 := ((sr2lnkreΓ hk hL nc om η N es).nktNPos (sr2lnksT L nc η N es)), er_Cb8 := ((sr2lnkreΓ hk hL nc om η N es).nktNPos (sr2lnksT L nc η N es)), er_Y8 := ((sr2lnkreΓ hk hL nc om η N es).PV (sr2lnksT L nc η N es)), er_sPV8 := Fr.er_sPV8, er_sN8 := Fr.er_sN8, er_tS8 := Fr.er_tS8, er_tF8 := Fr.er_tF8, er_eS8 := Fr.er_eS8, er_eF8 := Fr.er_eF8, en_X := Zb, en_N8 := ((sr2lnkreΓ hk hL nc om η N es).nktNPos (sr2lnksT L nc η N es)), en_Y8 := (max nP ((sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es))), en_sPOOL8 := Fr.en_sPOOL8, en_sPA8 := Fr.en_sPA8, en_snPv8 := Fr.en_snPv8, en_sN8 := Fr.en_sN8, en_snP8 := Fr.en_snP8, en_snJ8 := Fr.en_snJ8, en_tS8 := Fr.en_tS8, en_tF8 := Fr.en_tF8, en_eS8 := Fr.en_eS8, en_eF8 := Fr.en_eF8 } { sig_FT := Fr.sig_FT, sig_TabT := Fr.sig_TabT, sig_MetaT := Fr.sig_MetaT, sig_WM0T := Fr.sig_WM0T, sig_WM1T := Fr.sig_WM1T, sig_WmT := Fr.sig_WmT, sig_RmT := Fr.sig_RmT, sig_WnT := Fr.sig_WnT, sig_mkT := ((sr2lnkreΓ hk hL nc om η N es).nktNPos (sr2lnksT L nc η N es)), sig_XT := Fr.sig_XT, sig_wmT := Fr.sig_wmT, sig_wm0T := Fr.sig_wm0T, sig_wm1T := Fr.sig_wm1T, sig_FP := Fr.sig_FP, sig_TabP := Fr.sig_TabP, sig_MetaP := Fr.sig_MetaP, sig_WM0P := Fr.sig_WM0P, sig_WM1P := Fr.sig_WM1P, sig_WmP := Fr.sig_WmP, sig_RmP := Fr.sig_RmP, sig_WnP := Fr.sig_WnP, sig_mkP := ((sr2lnkreΓ hk hL nc om η N es).nktNPos (sr2lnksT L nc η N es)), sig_XP := Fr.sig_XP, sig_wmP := Fr.sig_wmP, sig_wm0P := Fr.sig_wm0P, sig_wm1P := Fr.sig_wm1P, sig_FE := Fr.sig_FE, sig_TabE := Fr.sig_TabE, sig_MetaE := Fr.sig_MetaE, sig_WM0E := Fr.sig_WM0E, sig_WM1E := Fr.sig_WM1E, sig_WmE := Fr.sig_WmE, sig_RmE := Fr.sig_RmE, sig_WnE := Fr.sig_WnE, sig_mkE := ((sr2lnkreΓ hk hL nc om η N es).nktNPos (sr2lnksT L nc η N es)), sig_XE := Fr.sig_XE, sig_wmE := Fr.sig_wmE, sig_wm0E := Fr.sig_wm0E, sig_wm1E := Fr.sig_wm1E, sig_HYE := Fr.sig_HYE, sig_wyE := Fr.sig_wyE } := by
  subst hFr h0 h1 h2
  obtain ⟨J', Wm', Rm', M', X', wm', wm0', wm1', wy', Wn'⟩ := nu'
  simp only at hnu
  subst hnu
  simp only [wr_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | exact ecFT_eq hk hL nc om η N es
    | exact faC_eq hk hL nc om η N es
    | exact egFT_eq hk hL nc om η N es
    | exact HY_eq hk hL nc om η N es
    | rfl
    | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end RunTie

end Sr2lnkrtTuAsBldA
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDSGN: the sig record with producer-chosen numerics

| item | statement | status |
|---|---|---|
| `bldSgN L nc om nu` | `WP5dSig L nc om {nu with Wn := BldA.Wn L nc}`: the canonical tables and the N-free `Wn`; `J Wm Rm M X wm wm0 wm1 wy` are the producer's `nu` | DEF |
| `bldSgN_WnT` | `(bldSgN L nc om nu).sig_WnT = BldA.Wn L nc` | `rfl` |

The numerics enter only the Props `ChAMkT/E` and the times `ASMT6_t*`, never the program (the programs read tables and `sig_WnT` only).
The RA tail (`cfg`, `d_sig_*`) and `BldRYRec` use ONE and the same `nu`: `BldRYRec.nu`.
-/
set_option autoImplicit false
namespace APSPResearch.Modular.SharedRows

def bldSgN (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc) (nu : Sr2lnkrtTuAsWP5dNum) : Sr2lnkrtTuAsWP5aFree :=
  sr2lnkrtTuAsWP5dSig L nc om { nu with Wn := Sr2lnkrtTuAsBldA.Wn L nc }


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDMJ2: the canonical N-dependent sig record `bldMJ_sg L nc om S` (`S := I.lim.space`)

`bldMJ_sg` = `bldSgN` with the numerics `J = 6 nb`, `Rm = TbR`, `Wm = TbW + 2^wm + 1`, `M = S`, `X = Xz` (`Xz := I.Zfront`), `wm = wm0 = wm1 = wy = sr2lnkreWm`.
Tables and `Wn` (hence all program text) are those of `BldA.sg`.
-/

namespace APSPResearch.Modular.SharedRows

/-- The canonical numerics (`Wn` is overwritten by `bldSgN`). -/
def bldMJ_numW (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc) (S Xz : ℕ) : Sr2lnkrtTuAsWP5dNum where
  J := 6 * L.nb
  Wm := sr2lnkreTbW L nc om + 2 ^ sr2lnkreWm L nc + 1
  Rm := sr2lnkreTbR L nc
  M := S
  X := Xz
  wm := sr2lnkreWm L nc
  wm0 := sr2lnkreWm L nc
  wm1 := sr2lnkreWm L nc
  wy := sr2lnkreWm L nc
  Wn := 0

def bldMJ_sg (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc) (S Xz : ℕ) : Sr2lnkrtTuAsWP5aFree :=
  bldSgN L nc om (bldMJ_numW L nc om S Xz)


end APSPResearch.Modular.SharedRows

end
end

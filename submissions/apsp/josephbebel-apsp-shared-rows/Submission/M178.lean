module

public import Submission.M153
public import Submission.M156
public import Submission.M157
public import Submission.M158
public import Submission.M159
public import Submission.M174
public import Submission.M176
public import Submission.M177
public meta import Submission.M3
public import Submission.M50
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


/-! # BLDB b: the Design-dependent facts and the produced part of the positive record.
See the TABLE in `ModSr2LayNestedKindRamTuAsASMBldBa`. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
namespace APSPResearch.Modular.SharedRows

open Light

/-- What the design (BLDA) must supply, nothing instance dependent. `Ne'` is the uniform threshold. -/
structure Sr2lnkrtTuAsASMBldBDes (L : Sr2LaySpec) (nc : ℕ) (D : Sr2lnkrtTuAsASMDesign) (Ne' : ℕ) : Prop where
  /-- `sp.nl` is the library offset (`ASML_B2.hnl`) -/
  hnl : ∀ nl, (D.sp nl).nl = nl
  /-- the tail shapes of the design are the `WP1d` shapes of the fixed parameter record `par` (`ASML_B2.hsh`) -/
  hthr : max (Sr2lnkrtTuAsASMCase.addressThreshold L nc) (2 ^ sr2lnkreWm L nc) ≤ Ne'

/-- The uniform tail-shape record: part of the design (a function of nothing but `D`). -/
structure Sr2lnkrtTuAsASMBldBTail (D : Sr2lnkrtTuAsASMDesign) (Ne' : ℕ) where
  par : Sr2lnkrtTuAsWP1dPar
  hsh : ∀ nl, (D.sp nl).tail.map (·.sh) = sr2lnkrtTuAsWP1dShs par
  Ds : List Sr2lnkrexE
  hDs : ∀ e ∈ Ds, 3 + sr2lnkrexDep e ≤ Ne'
  hDall : ∀ sh ∈ sr2lnkrtTuAsWP1dShs par, ∀ e ∈ sr2lnkrtTuAsWP1dExprs sh, 3 + sr2lnkrexDep e ≤ Ne'
  h2 : 2 ≤ Ne'


namespace Sr2lnkrtTuAsASMCase
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}

/-- Everything of the positive record that is produced from the loaded run (no bucket or tail run). -/
structure BldBStart (I : Sr2lnkrtTuAsASMCase A) (r : ℤ) (μ' : ℕ → ℤ) (CLS nE nT : ℕ) where
  U : EdgeData I μ' CLS nE nT
  tight : I.Tight nE
  counts : I.Counts nE nT
  addr : I.AddressCounts nE
  hdr : I.Hdr r μ' CLS nE nT (I.fullQ nE)
  hnE0 : 0 < nE
  hlab : I.label.nT = nT
  hD : 3 + sr2lnkrexDep (sr2lnkrtTuAsWP3E L nc) ≤ sr2lnkrtTuAsWP3Dpv
  hDpv : sr2lnkrmNp L.nb 0 + sr2lnkrtTuAsWP3Dpv ≤ I.D
  hEge : sr2lnkrtTuChAE I.B0 (I.shape nE) ≤ I.liveEnd
  hIB : (I.fullQ nE).ibA + (nT + 1) ≤ I.liveEnd
  hlay : (I.fullQ nE).nlA + (I.fullQ nE).nT + 1 = (I.fullQ nE).ibA ∧ I.liveEnd < I.EDG
  hLoc0 : Sr2lnkrtTuAsWP7bLoc (sr2lnkrtTuAsWP1c m) 4 (I.loc r) I.EDG I.TUP I.numI I.w
  p : Sr2lnkrtTuAsASMFResP I.lim I.PB I.Ywide I.steps I.geo.Kc (I.split.nTag I.steps)
    (I.split.nFam I.steps) (I.split.nBlk I.steps) I.PA I.numJ I.nP I.N nE I.EDG CLS
    (I.split.nTag I.steps / I.split.nFam I.steps) I.B0 I.TUP I.PB I.scr
    (I.geo.PV I.steps) (I.shape nE) (I.fullQ nE) (I.fullU nE)
  p2 : Sr2lnkrtTuAsASMFResP2 I.PB I.Ywide (I.shape nE)
  hG : ∀ μ'' : ℕ → ℤ, (∀ a < I.scr, μ'' a = I.mem μ' a) →
      Sr2lnkrexG I.lim.word I.lim.space I.scr sr2lnkrtTuAsWP3Dpv
        (sr2lnkrtEdIn I.scr [(I.PB : ℤ), I.steps, I.scr] μ'') (sr2lnkrtTuAsWP3E L nc)
        [I.PB, I.steps, I.scr] (I.geo.PV I.steps) I.pvTime
  /-- ties `u` for the live record -/
  hqu : (I.fullQ nE).ibA = (I.fullU nE).ibA
  hnTu : (I.fullU nE).nT = nT
  eEO : I.mem μ' ((I.fullQ nE).EO + (I.fullQ nE).numR) = (I.fullQ nE).psEIc
  eLO : I.mem μ' ((I.fullQ nE).LO + (I.fullQ nE).numRJ) = (I.fullQ nE).lvN
  hEOlt : (I.fullQ nE).EO + (I.fullQ nE).numR < I.TUP ∧ (I.fullQ nE).LO + (I.fullQ nE).numRJ < I.TUP
  hB0 : I.TUP ≤ I.B0

theorem bldB_start (H : I.Ok) (B : I.Loaded r μ' CLS nE nT) (hpos : 0 < nE)
    (hset : Sr2StepSetup S L) (har : Sr2Arity S m) (hF : Sr2StepFBound S) (hnc : 0 < nc)
    (hom : Sr2lnkxOmOK L nc om) (hη : 0 < η) (he : η ≤ sr2lnkEmax L)
    (ht : max (addressThreshold L nc) (2 ^ sr2lnkreWm L nc) ≤ A.Ne) :
    Nonempty (BldBStart I r μ' CLS nE nT) := by
  obtain ⟨U⟩ := B.edgeData hpos
  have T := B.tight H hset hnc hη he hom
  have hN : A.Ne ≤ I.N := (le_max_right _ _).trans H.hN
  obtain ⟨ha,hw⟩ := max_le_iff.mp (ht.trans hN)
  have hb : L.nb ≤ I.N := (le_max_left _ _).trans ha
  have hl := T.early H U hset hF hnc hη
  have hi := T.ibFits H U hset hF hnc hη (q := I.fullQ nE) rfl rfl rfl rfl
  have hd := B.header _ (I.fullQ_ok nE)
  unfold Hdr at hd
  refine ⟨⟨U, T, T.counts H U hset hF hnc hη, T.addressCounts H hset hF hη, B.header _ (I.fullQ_ok nE), hpos,
    U.nT_eq, sr2lnkrtTuAsWP3_hD L nc, H.hDpv, ?_, ?_, ⟨hi.1, hi.2.2⟩, B.locals H har, B.p H U T hset hF hnc hη ha,
    T.p2 H U hset hF hnc hη, B.pv H hnc hη hb hw, rfl, ?_, ?_, ?_, ?_, ?_⟩⟩
  · unfold liveEnd
    omega
  · rw [← U.nT_eq]
    exact hi.2.1
  · exact U.nT_eq
  · exact hd.hMt1.1
  · exact hd.hMt1.2
  · exact hd.hEO
  · unfold B0
    omega

/-- The tail base: first index after the front-end helper block. -/
def hT (I : Sr2lnkrtTuAsASMCase A) : ℕ :=
  I.hb + 1 + (QE.H η I.nl (I.hb + 1) (sr2lnkrmNp L.nb 0)).length

/-- The tail size of the design at the library offset. -/
def tsz (I : Sr2lnkrtTuAsASMCase A) : ℕ := sr2lnkrtTuAsHTailSz (A.sp I.nl).tail

/-- Helper lookups (rows `hpd hpp hdiv hpow hlog`, body at `i`, and the four additions of the wrapper): from `H.hin` alone. -/
theorem Ok.lookups (H : I.Ok) :
    I.P[I.nl + 1]? = some srDivNatBody ∧ I.P[I.nl + 2]? = some paPow2Body ∧ I.P[I.nl]? = some srLog2Body ∧
    I.P[sr2lnkrtTuAsWP1pdiv I.hT I.tsz]? = some (sr2lnkrtTuAsTDPDivBody (I.nl + 1) (I.nl + 2) I.nl) ∧
    I.P[sr2lnkrtTuAsWP1ppv I.hT I.tsz]? =
      some (sr2lnkrexBody 3 2 (I.nl + 1) (I.nl + 2) I.nl (sr2lnkrtTuAsWP3E L nc)) ∧
    I.P[I.i]? = some (A.body I.nl I.hb (sr2lnkrmNp L.nb 0)) := by
  have h1 := Sr2lnkrtTuAsPrefill.prefix_at H.hin
  exact sr2lnkrtTuAsASML_place (ePV := sr2lnkrtTuAsWP3E L nc) h1


variable {D : Sr2lnkrtTuAsASMDesign} {Ne' : ℕ}

/-- The numerical facts that need the design's static expression list `Ds` and the shape record `par`. -/
structure BldBTailFacts (I : Sr2lnkrtTuAsASMCase A) (Tl : Sr2lnkrtTuAsASMBldBTail D Ne')
    (r : ℤ) (μ' : ℕ → ℤ) (CLS nE nT : ℕ) : Type where
  hDall : ∀ sh ∈ sr2lnkrtTuAsWP1dShs Tl.par, ∀ e ∈ sr2lnkrtTuAsWP1dExprs sh, 3 + sr2lnkrexDep e ≤ I.D
  hDs : ∀ e ∈ Tl.Ds, 3 + sr2lnkrexDep e ≤ I.D
  num : Sr2lnkrtTuFNum I.lim.word I.lim.space I.Zfront I.B0 I.PB I.steps I.geo.Kc I.FR
    (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) I.PA (I.numJ / I.nP + 1) 2 I.PA
    I.EDG I.POOL I.numR I.PB I.D (I.shape nE) Tl.Ds
  sc : Sr2lnkrtTuAsASMPSc I.steps I.geo.Kc (I.split.nTag I.steps) (I.split.nFam I.steps)
    (I.split.nBlk I.steps) I.PA I.numJ I.nP I.Ywide
  p2 : Sr2lnkrtTuAsASMFResP2 I.PB I.Ywide (I.shape nE)
  place : ∀ done0 : List Sr2lnkrtTuChATab, (∀ t ∈ done0, t.1 + t.2.1 ≤ sr2lnkrtTuChAE I.B0 (I.shape nE)) →
    ∀ {Tot : ℕ}, Tot ≤ 82 * I.Ztail →
      I.B0 + sr2lnkrtTuLayK ≤ sr2lnkrtTuAsPL1S0 I.B0 (I.shape nE) done0 ∧
        sr2lnkrtTuAsPL1S0 I.B0 (I.shape nE) done0 + Tot + 1 < I.EDG
  band : 16 * (8 * nE + 10) ≤ I.Ztail

theorem bldB_tailFacts (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (H : I.Ok) (B : I.Loaded r μ' CLS nE nT)
    (U : I.EdgeData μ' CLS nE nT) (T : I.Tight nE)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hnc : 0 < nc) (hη : 0 < η)
    (hNe : Ne' ≤ I.N) : Nonempty (BldBTailFacts I Tl r μ' CLS nE nT) := by
  have hDs : ∀ e ∈ Tl.Ds, 3 + sr2lnkrexDep e ≤ I.D := fun e he => I.staticDepth ((Tl.hDs e he).trans hNe)
  refine ⟨⟨fun sh hsh e he => I.staticDepth ((Tl.hDall sh hsh e he).trans hNe), hDs,
    B.numerics H U hset hF hnc hη T hDs, T.sc H U hset hF hnc hη, T.p2 H U hset hF hnc hη,
    fun done0 hd _ hT => T.placement H U hset hF hnc hη done0 hd hT, B.band H hnc hη (Tl.h2.trans hNe)⟩⟩

end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-! # BLDB c: the chosen data (`q u h pl done0 doneIB`, one choice) and the type of the `FRes3` record. -/
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows

open Light

/-- Data that no producer determines yet: bucket/tail run data (times, counts, table lists, free numerals). -/
structure Sr2lnkrtTuAsASMBldBData where
  cfg : Sr2lnkrtTuAsNU1Cfg
  vofB : ℕ → ℕ → ℕ → ℕ
  rclB : ℕ → ℕ → ℕ → ℕ
  a1q : ℕ → ℕ
  w8 : ℕ → ℕ → ℕ
  done0 : List Sr2lnkrtTuChATab
  doneIB : List Sr2lnkrtTuChATab
  Tfr : ℕ
  Tb : ℕ
  Tib : ℕ
  Tfin : ℕ
  cP : ℕ
  cF : ℕ
  Zc : ℕ
  Y1 : ℕ
  Q0 : ℕ
  nU : ℕ
  mE : ℕ
  nSE : ℕ
  nE2 : ℕ
  mL : ℕ
  nSL : ℕ
  nI : ℕ
  nT2 : ℕ
  cR : ℕ → ℕ
  cJ : ℕ → ℕ
  Q0d : Sr2lnkrtTuAsTLFDat
  Λ : Sr2lnkrexrL
  ks : ℕ → ℕ
  dg : ℕ → ℕ
  Dm : ℕ
  Bud : ℕ
  cj : ℕ → ℕ
  rclv : ℕ → ℕ → ℕ → ℕ
  vofv : ℕ → ℕ → ℕ → ℕ
  inv0 : ℕ → ℕ
  jofv : ℕ → ℕ → ℕ

namespace Sr2lnkrtTuAsASMCase
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}

/-- The header record at the layout ID; `ASMGLh ... pl = bldBh ... pl.ID` is `rfl`. -/
def bldBh (I : Sr2lnkrtTuAsASMCase A) (nE CLS ID : ℕ) : Sr2lnkrtTuHv :=
  { sr2lnkrtTuLayHv I.B0 (I.shape nE) I.PB I.steps I.geo.Kc I.FR (I.split.nFam I.steps) (I.split.nBlk I.steps)
      (I.geo.PV I.steps) I.PA (I.numJ / I.nP + 1) 2 I.PA I.EDG I.POOL (I.fullQ nE).numR with
    ex := sr2lnkrtTuAsWP1cEx (sr2lnkreDn18WnC L nc) ID (I.shape nE) I.N nE I.EDG CLS
      (I.split.nTag I.steps / I.split.nFam I.steps) I.nP (L.np - 1) (I.fullQ nE) (I.fullU nE) }

def bldBoff (I : Sr2lnkrtTuAsASMCase A) (τ : ℕ) : ℕ := ∑ i ∈ Finset.range τ, I.label.cR i
def bldBpj (I : Sr2lnkrtTuAsASMCase A) (τ : ℕ) : ℕ := ∑ i ∈ Finset.range τ, I.label.cJ i
def bldBER (I : Sr2lnkrtTuAsASMCase A) (nE : ℕ) (xq : ℕ → Sr2lcEdge I.numR I.numJ I.fam.nPv) :
    List (Sr2lcEdge I.numR I.numJ I.fam.nPv) :=
  sr2lnkrtTuAsNU4ER I.label (I.fam.pv I.π) (I.fam.frame I.φ) I.nP xq (I.shape nE).nE

/-- The one placement plan (`NU5Pl`), at the data `Dt` and the transported CSR. -/
def bldBpl (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Dt : Sr2lnkrtTuAsASMBldBData) : Sr2lnkrtTuTLPl I.numR I.numJ I.fam.nPv :=
  sr2lnkrtTuAsNU5Pl I.split I.steps (I.split.fp I.steps I.φ) I.inst (I.fam.pv I.π) (I.fam.frame I.φ)
    Dt.cfg (I.bldBh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) (I.shape nE) (B.csr1 H) I.ξ I.B0 0 (L.np - 1) I.nP
    U.lst U.qf I.bldBoff I.bldBpj (I.bldBER nE U.xq)
    U.xq Dt.a1q (I.fullQ nE).phA Dt.vofB Dt.rclB (sr2lnkrtTuAsPL1S0 I.B0 (I.shape nE) Dt.done0)

variable {D : Sr2lnkrtTuAsASMDesign} {Ne' : ℕ}

/-- The record `FRes3` at the single choice of data. -/
abbrev BldBF3 (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type :=
  Sr2lnkrtTuAsASMFRes3 I.lim I.P I.dp I.μ I.args I.post (A.T 0 I.N I.es) I.i I.Ywide Tl.par (sr2lnkreDn18WnC L nc) (I.loc r) (I.mem μ') (sr2lnkrtTuAsWP1c m) (sr2lnkrmM L.nb) I.PB I.numJ I.nP (L.np - 1) I.scr I.steps I.geo.Kc (I.split.nTag I.steps) (I.split.nFam I.steps) (I.split.nBlk I.steps) I.PA (I.geo.PV I.steps) (sr2lnkrtTuAsWP1pdiv I.hT I.tsz) (sr2lnkrtTuAsWP1ppv I.hT I.tsz) (I.nl + 1) (I.nl + 2) I.nl sr2lnkrtTuAsWP3Dpv I.pvTime (sr2lnkrtTuAsWP3E L nc) I.EDG nE CLS nT I.TUP I.N I.B0 (I.shape nE) (I.hT + 61) (Sr2lnkrtTuAsPrefill.entry I.hT I.tsz) (sr2lnkrtTuAsWP1pIB I.hT) Dt.Tfr Dt.Tb Dt.Tib (sr2lnkrtTuAsWP1cMfrDef (I.mem μ') I.scr sr2lnkrtTuAsWP3Dpv) (sr2lnkrtTuAsASMR1Mb (sr2lnkrtTuAsWP1cMfrDef (I.mem μ') I.scr sr2lnkrtTuAsWP3Dpv) I.PB I.D I.B0 (sr2lnkrtTuChAE I.B0 (I.shape nE)) (I.shape nE) (sr2lnkrtTuLayHv I.B0 (I.shape nE) I.PB I.steps I.geo.Kc I.FR (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) I.PA (I.numJ / I.nP + 1) 2 I.PA I.EDG I.POOL (I.fullQ nE).numR) U.tau Dt.Q0d) (sr2lnkrtTuAsWP8Mt (sr2lnkrtTuAsWP1cMfrDef (I.mem μ') I.scr sr2lnkrtTuAsWP3Dpv) I.PB I.D I.B0 I.liveEnd Dt.doneIB) (sr2lnkrtTuAsWP8Mu I.PB I.D I.B0 I.liveEnd (I.mem μ') Dt.done0 ((I.fullU nE).ibA + (I.fullU nE).nT) (I.fullU nE).FiIB) (I.fullQ nE) (I.fullU nE).FiIB (I.fullU nE) I.PB I.D I.liveEnd Dt.done0 I.numR I.numJ I.fam.nPv sr2lnkrtTuAsWP1jFR sr2lnkrtTuAsWP1jPOOL (sr2lnkrtTuAsWP1jPB m) (sr2lnkrtTuAsWP1K m) I.FR I.POOL (I.bldBh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) (bldBpl B H U Dt) (sr2lnkrtTuAsWP1K2 m) (sr2lnkrtTuAsWP1K3 m) I.hT Dt.Q0d U.qf I.Ztail Dt.Λ Dt.ks Dt.dg Dt.Dm (sr2lnkrtTuAsWP1pS I.hT) (sr2lnkrtTuAsWP1pG I.hT) (sr2lnkrtTuAsTP6Fin (sr2lnkrtTuAsWP7Fl (sr2lnkrtTuAsWP1c m) (sr2lnkrtTuAsWP1K m + 528) 4) (I.hT + 78 + I.tsz) (sr2lnkrtTuAsWP7Js (sr2lnkrtTuAsWP1K m + 528))) (I.Tld + 5) Dt.Tfin Dt.cP Dt.cF Dt.Zc Dt.Y1 Dt.Q0 Dt.nU Dt.mE Dt.nSE Dt.nE2 Dt.mL Dt.nSL Dt.nI Dt.nT2 Dt.cR Dt.cJ I.hb m (sr2lnkrmNp L.nb 0) (sr2lnkrtTuAsASMEdC QE.c0 η) (sr2lnkrtTuAsASMEdD L nc om QE.d0 η) (sr2lnkrtTuAsWP1sb m) I.EDG I.numI I.w Dt.doneIB (sr2lnkrtTuAsWP1Lp1 I.hT) (sr2lnkrtTuAsWP1Lp2 I.hT) (sr2lnkrtTuAsWP1J1 (sr2lnkrtTuAsWP1c m) sr2lnkrtTuAsWP1jFR sr2lnkrtTuAsWP1jPOOL (sr2lnkrtTuAsWP1jPB m) (sr2lnkrtTuAsWP1K m) (I.bldBh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) (bldBpl B H U Dt)) S L hk hL nc om η I.es hnc hη.le Tl.Ds U.tau I.label I.cn I.numR I.csr.T_TAB I.csr.E_OFF I.csr.E_I I.csr.E_D I.csr.L_OFF I.csr.L_VAL I.PH (I.csr.eOff I.numR) (I.csr.lOff (I.numR * I.numJ)) L.nb I.numI


/-- THE ONE RESIDUAL STRUCTURE: everything of `FRes3` and the extra hypotheses of `F_res3` that no finished lemma
produces for a loaded run (see the TABLE in `ModSr2LayNestedKindRamTuAsASMBldBa`). -/
structure BldBRes (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type where
  hdn : ∀ t ∈ Dt.done0, t.1 + t.2.1 ≤ sr2lnkrtTuChAE I.B0 (I.shape nE)
  hcfgHb : Dt.cfg.hb = I.hT
  hAr : ∀ s ∈ sr2lnkrtTuTLSlots (I.bldBh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) (bldBpl B H U Dt),
    I.B0 + sr2lnkrtTuLayK ≤ s.1 ∧ s.1 + s.2 ≤ I.liveEnd
  s7 : Sr2lnkrtTuAsASMLive (W := I.lim.word) (S := I.lim.space) (Zb := I.Zfront) (Ds := Tl.Ds) I.lim I.P I.dp (Sr2lnkrtTuAsPrefill.entry I.hT I.tsz) I.PB I.D I.B0 I.liveEnd (I.shape nE) I.PB I.steps I.geo.Kc I.FR (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) I.PA I.EDG I.POOL I.numJ I.nP I.N nE CLS (I.split.nTag I.steps) (L.np - 1) U.tau Dt.Q0d I.hT (I.mem μ') I.scr sr2lnkrtTuAsWP3Dpv (I.fullQ nE) (I.fullU nE) Dt.doneIB Dt.done0 nT (sr2lnkrtTuAsWP1pIB I.hT) Dt.Tfr Dt.Tb Dt.Tib (bldBpl B H U Dt).CRa S L hk hL nc om η I.N I.es hnc hη.le I.numI I.w I.inst
  BC : Sr2lnkrtTuAsTP15BeCount Dt.nU Dt.mE Dt.nSE Dt.nE2 Dt.mL Dt.nSL Dt.nI Dt.nT2 (Dt.Zc * Dt.Y1) Dt.Q0 Dt.cR Dt.cJ
  hY1 : 1 ≤ Dt.Y1
  TM : Sr2lnkrtTuAsTP15Time ((I.Tld + 5) + sr2lnkrtTuAsTP4Tpro (I.split.nTag I.steps) (I.split.nFam I.steps) I.numJ I.nP I.pvTime + 3180) ((sr2lnkrtTuAsTP15JsFr (sr2lnkrtTuAsWP1c m) sr2lnkrtTuAsWP1jFR sr2lnkrtTuAsWP1jPOOL (sr2lnkrtTuAsWP1jPB m) (sr2lnkrtTuAsWP1K2 m) I.B0 I.PB I.steps I.geo.Kc I.FR (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) I.PA I.numJ I.nP I.EDG I.POOL I.N nE CLS (I.split.nTag I.steps) (L.np - 1) (I.shape nE) (I.fullQ nE)).length + 2 + Dt.Tfr) (((sr2lnkrtTuAsTP15JsB (sr2lnkrtTuAsWP1c m) sr2lnkrtTuAsWP1jFR sr2lnkrtTuAsWP1jPOOL (sr2lnkrtTuAsWP1jPB m) (sr2lnkrtTuAsWP1K3 m) I.B0 I.PB I.steps I.geo.Kc I.FR (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) I.PA I.numJ I.nP I.EDG I.POOL I.N nE CLS (I.split.nTag I.steps) (L.np - 1) (I.shape nE) (I.fullQ nE)).length + 2 + Dt.Tb) + ((sr2lnkrtTuAsWP1cJsIB (sr2lnkrtTuAsWP1c m) (sr2lnkrtTuAsWP1K3 m) (sr2lnkrtTuAsWP1jPB m)).length + 2 + Dt.Tib)) (sr2lnkrtTuAsTMT I.PB (I.bldBh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) (I.shape nE) I.B0 (bldBpl B H U Dt) Dt.Tfin) Dt.Tfin (sr2lnkrtTuBeT Dt.nU Dt.mE Dt.nSE Dt.nE2 Dt.mL Dt.nSL Dt.nI Dt.cR Dt.cJ Dt.nT2) ((Dt.Zc + 1) * (Dt.Y1 * Dt.Q0)) Dt.cP Dt.cF
  habs : (Dt.cP + Dt.cF + 102648) * ((Dt.Zc + 1) * (Dt.Y1 * Dt.Q0)) ≤ (A.T 0 I.N I.es)
  TLR : Sr2lnkrtTuAsASMTLBRes I.split I.steps (I.split.fp I.steps I.φ) I.inst (I.fam.pv I.π) (I.fam.frame I.φ) Dt.cfg
    (I.bldBh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) (I.shape nE) (B.csr1 H) I.ξ I.B0 0 (L.np - 1) I.nP U.lst U.qf
    I.bldBoff I.bldBpj (I.bldBER nE U.xq) U.xq Dt.a1q (I.fullQ nE).phA Dt.vofB Dt.rclB I.lim I.P I.dp I.PB I.D I.liveEnd I.Ztail
    Dt.done0 Dt.Λ Dt.ks Dt.dg Dt.Dm (sr2lnkrtTuAsWP1pS I.hT) (sr2lnkrtTuAsWP1pG I.hT) (bldBpl B H U Dt) Dt.w8
  ein : Sr2lnkrtTuAsASMEIn I.lim I.P I.dp (B.csr1 H) I.ξ (I.bldBh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE)))
    (I.shape nE) I.B0 I.PB I.D I.liveEnd I.EDG I.TUP I.EDG (sr2lnkrtTuAsWP1c m) (sr2lnkrtTuAsWP1K m + 528) (I.hT + 78 + I.tsz)
    Dt.Bud (bldBpl B H U Dt) Dt.done0 (I.mem μ') (I.mem μ') I.bldBoff I.bldBpj Dt.cj Dt.rclv Dt.vofv Dt.inv0 Dt.jofv I.post
  hTfin : sr2lnkrtTuAsTDPCost (sr2lnkrtTuAsWP7Fl (sr2lnkrtTuAsWP1c m) (sr2lnkrtTuAsWP1K m + 528) 4) +
    ((sr2lnkrtTuAsWP7Js (sr2lnkrtTuAsWP1K m + 528)).length + 2 +
      sr2lnkrtTuAsWP7Tbe (B.csr1 H) (bldBpl B H U Dt).π (bldBpl B H U Dt).F (Sr2lcRd.ofCsr (B.csr1 H)) I.ξ
        (sr2lnkrtTuAsWP7cPsi I.ξ (bldBpl B H U Dt).F.nCls) (bldBpl B H U Dt).lab
        (sr2lnkrtTuFiIB (bldBpl B H U Dt).lab (bldBpl B H U Dt).lab.nT) (sr2lnkrtTuFeRB (bldBpl B H U Dt).lab (bldBpl B H U Dt).lab.nT)
        (bldBpl B H U Dt).nE (sr2lnkrtTuFeSB (bldBpl B H U Dt).lab (bldBpl B H U Dt).lab.nT)
        (sr2lnkrtTuFiIt (bldBpl B H U Dt).lab (bldBpl B H U Dt).sh (bldBpl B H U Dt).lab.nT)
        (sr2lnkrtTuFeEnt (bldBpl B H U Dt).lab (sr2lnkrtTuAsWP7eXs (bldBpl B H U Dt)) (bldBpl B H U Dt).nE
          (bldBpl B H U Dt).R0 (bldBpl B H U Dt).nLm (bldBpl B H U Dt).cZ)) ≤ Dt.Tfin

end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-! # BLDE b: the generic split of `WP6cHyp` into DERIVED fields (`BldEDer`) and RESIDUAL atoms (`BldEAt`).
See the TABLE in `ModSr2LayNestedKindRamTuAsASMBldEa`. Both structures are generated verbatim from `Sr2lnkrtTuAsWP6cHyp`. -/
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light

/-- Fields of `Sr2lnkrtTuAsWP6cHyp` produced by finished lemmas / by choice (numerics, loader, constants, back end). -/
structure Sr2lnkrtTuAsBldEDer (N Eb Cn Ke : ℕ) (E Ee : ℚ) (C1 C3 C4 : ℝ) (sz : sr2lnkrtTuAsWP6cSz)
    (Tld Ted c ne np cE dE sb nTg nF numJ nP Tpv Lfr Tfr Lb Tb Lib Tib PB B0 : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv)
    {numR' numJ' nPv' : ℕ} (pl : Sr2lnkrtTuTLPl numR' numJ' nPv') (Tfin : ℕ)
    (nU nSE nSL numR numI nEd nEr nLv nCls nPos nGb nUb capA eRec : ℕ) (cF : ℕ)
    (mE nE2 mL nI nT2 : ℕ) (cR cJ : ℕ → ℕ)  (D : Sr2lnkrtTuAsTLFDat) (Λ : Sr2lnkrexrL) (ks : ℕ → ℕ) (Dm : ℕ) (off pj : ℕ → ℕ) (nPJ nPv : ℕ) : Type where
  hN : 1 ≤ N
  hE0 : 0 ≤ E
  hEb : E ≤ (Eb : ℚ)
  hC1 : 0 ≤ C1
  hC3 : 0 ≤ C3
  hC4 : 0 ≤ C4
  hCn : 9 * (C1 + C3 + C4) + 102 ≤ (Cn : ℝ)
  T : Sr2lnkrtTuSzTightAll N E Ee z C1 C3 C4 nU nSE nSL numR numJ numI nEd nEr nLv nCls nPos nGb nUb capA eRec
  Ce : ℝ
  hCe : 0 ≤ Ce
  hTed : (Ted : ℝ) ≤ sr2lcPow Ce Ke N E
  hTld : Tld ≤ sr2lnkrtTuAsTP16Time c ne np cE dE sb Ted
  hne : ne ≤ sz.ne
  hnp : np ≤ sz.np
  hpe : (sr2lkrwPolyE cE dE).cost ≤ sz.pe
  hTpv : Tpv ≤ sz.Tpv
  hnTg : nTg ≤ 4 * sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E
  hnF : nF ≤ 4 * sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E
  hnP : nP ≤ 4 * sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E
  hLfr : Lfr ≤ sz.Lfr
  hLb : Lb ≤ sz.Lb
  hLib : Lib ≤ sz.Lib
  hnT : h.nT = z.nT
  hzE : z.nE ≤ nEd
  hnPJ : nPJ ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E
  hcR : h.nI * off h.nT ≤ z.totW * z.nI
  hcZ : (numJ / nPJ + 1) * nPv ≤ max ((numJ + 1) * numI) z.nInv
  hcO : 1 * pj h.nT ≤ z.totJ
  hplE : pl.nE ≤ nEd
  hplLm : pl.nLm ≤ z.nI
  hplG : pl.sig.nG ≤ nGb
  hplN : pl.sig.N ≤ nPos
  hFiIB : sr2lnkrtTuFiIB pl.lab h.nT ≤ nU
  fl : List (ℕ × Expr)
  jsBe : List ℕ
  Tbe : ℕ
  eTfin : Tfin = sr2lnkrtTuAsTDPCost fl + (jsBe.length + 2 + Tbe)
  hfl : sr2lnkrtTuAsTDPCost fl ≤ 100
  hjs : jsBe.length ≤ 21
  hcF : 125 ≤ cF
  hnE2 : nE2 ≤ nEd
  hnT2 : nT2 ≤ z.nT
  hb8 : nI * ∑ τ ∈ Finset.range nT2, cJ τ ≤ numI * z.totJ
  hb9 : nI * nT2 ≤ numI * z.nT
  hb10 : ∑ τ ∈ Finset.range nT2, cR τ ≤ z.totW * z.nI

/-- The residual atoms: the rest of `Sr2lnkrtTuAsWP6cHyp` (front / chain B / IB / tail run data and bounds). -/
structure Sr2lnkrtTuAsBldEAt (N Eb Cn Ke : ℕ) (E Ee : ℚ) (C1 C3 C4 : ℝ) (sz : sr2lnkrtTuAsWP6cSz)
    (Tld Ted c ne np cE dE sb nTg nF numJ nP Tpv Lfr Tfr Lb Tb Lib Tib PB B0 : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv)
    {numR' numJ' nPv' : ℕ} (pl : Sr2lnkrtTuTLPl numR' numJ' nPv') (Tfin : ℕ)
    (nU nSE nSL numR numI nEd nEr nLv nCls nPos nGb nUb capA eRec : ℕ) (cF : ℕ)
    (mE nE2 mL nI nT2 : ℕ) (cR cJ : ℕ → ℕ)  (D : Sr2lnkrtTuAsTLFDat) (Λ : Sr2lnkrexrL) (ks : ℕ → ℕ) (Dm : ℕ) (off pj : ℕ → ℕ) (nPJ nPv : ℕ) : Type where
  hb : ℕ
  REP : ℕ
  EDGE : ℕ
  eTfr : Tfr ≤ sr2lnkrtTuAsWP6cTfrE PB B0 z h hb REP EDGE D
  hnbW : D.nbW ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E
  hnbN : D.nbN ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E
  htX : D.tX ≤ sz.tX
  htK : D.tK ≤ sz.tK
  htB : D.tB ≤ sz.tB
  htL : D.tL ≤ sz.tL
  htK1 : D.tK1 ≤ sz.tK1
  htDw : D.tDw ≤ sz.tDw
  htMkx : D.tMkx ≤ sz.tMkx
  htMkt : D.tMkt ≤ sz.tMkt
  htR : D.tR ≤ sz.tR
  htN : D.tN ≤ sz.tN
  htJ : D.tJ ≤ sz.tJ
  htWb : D.tWb ≤ sz.tWb
  htNb : D.tNb ≤ sz.tNb
  FV : Sr2lnkrexrF
  FT : Sr2lnkrexrF
  Tab : List ℕ
  Meta : List ℕ
  Rm : ℕ
  Wm : ℕ
  wm : ℕ
  wmV : ℕ
  nb : ℕ
  BR : ℕ
  FA : Sr2lnkrexrF
  FTl : List ℕ
  OTl : List ℕ
  wf : ℕ
  BQ : ℕ
  nbO : ℕ
  AR : ℕ
  AV : ℕ
  AZ : ℕ
  AO : ℕ
  HR : ℕ
  HV : ℕ
  HZ : ℕ
  HO : ℕ
  POOL : ℕ
  hvR : List ℕ
  hvV : List ℕ
  hvO : List ℕ
  hlR : hvR.length = 99
  hlV : hvV.length = 99
  hlO : hvO.length = 99
  eTb : Tb ≤ sr2lnkrtTuAsWP6cTbE Λ FV FT Tab Meta h ks Dm Rm Wm wm wmV nb BR FA FTl OTl wf BQ nbO off pj AR AV AZ AO HR HV HZ HO PB B0
    numJ nPJ nPv POOL hvR hvV hvO +
      2 * ((sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E + 1) *
        sr2lnkrtTuAsTP5Q0 (sr2lnkrtTuAsWP6c_Ysz Cn Eb Ke N sz))
  hB7 : sr2lnkrtTuAsENB7Tw Λ FV FT Tab Meta h ks Dm Rm Wm wm wmV BR ≤
    60000 * (sr2lnkrtTuAsWP6c_Ysz Cn Eb Ke N sz + 1) ^ 3
  hB12 : sr2lnkrtTuAsENB12Td Λ FA FT Tab Meta FTl OTl h ks Dm Rm Wm wm wmV wf BQ ≤
    70000 * (sr2lnkrtTuAsWP6c_Ysz Cn Eb Ke N sz + 1) ^ 3
  hnb : nb ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E
  hnbO : nbO ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E
  hBQ : BQ ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E + 1
  eTib : Tib ≤ sr2lnkrtTuXfT (z.nT + 1) 500 + 10 * 3 + 20
  Ne : ℕ
  hNe : Ne ≤ nPos
  hnl : pl.nlNb ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E
  hei : pl.ei.nb ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E
  hed : pl.ed.nb ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E
  hph : pl.ph.nb ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E
  hlo : pl.lo.nb ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E
  hlv : pl.lv'.nb ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E
  hox : pl.ox.nb ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E
  hst : pl.st.nb ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E
  htt : pl.tt.nb ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E
  hsig : pl.sig.nG * h.nT ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E
  hitmk : pl.itm.hv.length ≤ 100
  hdSr : pl.hdSrL.length ≤ 37
  hZI1 : pl.psEI.c ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E
  hZI2 : pl.psPH.c ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E
  hZI3 : pl.psLO.c ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E
  hZI4 : pl.psLV.c ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E
  hZox : (pl.ox.nJ + 1) * 1 ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E
  hZst : (pl.st.nJ + 1) * pl.psST.c ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E
  hsg : sr2lnkrtTuTlSgMT2 pl.sig.Q pl.sig.tT pl.sig.tE pl.sig.tP ≤ sz.sg
  hEg : pl.eg.tb ≤ (Ne + 1) * sz.qe
  hEr : pl.er.tb ≤ (Ne + 1) * sz.qe
  hEn : pl.en.tb ≤ (Ne + 1) * sz.qe
  hEc : pl.ec.tb ≤ (Ne + 1) * sz.qe
  hmE : mE ≤ nUb * capA
  hmL : mL ≤ nLv
  hb11 : ∑ τ ∈ Finset.range nT2, cR τ * cJ τ ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-! # BLDE d: the generic split of `Sr2lnkrtTuAsASMEIn` (`ein`): residual backend atoms `BldEInAt` and the builder `BldEInAt.toEIn`.
Generated verbatim from `Sr2lnkrtTuAsASMEIn` (ASMEc). The produced fields are passed as hypotheses of the builder. -/
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light

variable {numR numI numJ w nPv : ℕ}

/-- The residual backend facts of `ein`. -/
structure Sr2lnkrtTuAsBldEInAt (lim : Limits) (P' : Program) (d : ℕ) {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ}
    (csr : SrListCsr inst μ0) (ξ : ℕ → ZMod (2 ^ w)) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz)
    (B0 PB D E RECE TUP EDG c kb pBe Bud : ℕ) (pl : Sr2lnkrtTuTLPl numR numJ nPv) (done0 : List Sr2lnkrtTuChATab)
    (μ μinit : ℕ → ℤ) (off pj cj : ℕ → ℕ) (rclv vofv : ℕ → ℕ → ℕ → ℕ) (inv0 : ℕ → ℕ) (jofv : ℕ → ℕ → ℕ)
    (R : ℤ → (ℕ → ℤ) → Prop) : Prop where
  hat : ∀ k < 22, P'[pBe + k]? = (sr2lnkrtTuAsPBeBlk pBe)[k]?
  hd4 : d + 1 + 4 < lim.depth
  hS : Std lim
  hsp : sr2lnkrtTuAsWP7Tend csr pl.π pl.F (Sr2lcRd.ofCsr csr) ξ (sr2lnkrtTuAsWP7cPsi ξ pl.F.nCls) pl.lab
      (sr2lnkrtTuFiIB pl.lab pl.lab.nT) RECE (sr2lnkrtTuFeRB pl.lab pl.lab.nT) (sr2lnkrtTuFeSB pl.lab pl.lab.nT)
      (sr2lnkrtTuFiIt pl.lab pl.sh pl.lab.nT)
      (sr2lnkrtTuFeEnt pl.lab (sr2lnkrtTuAsWP7eXs pl) pl.nE pl.R0 pl.nLm pl.cZ) ≤ lim.space
  hkb : c + 170 ≤ kb
  hB : sr2lnkrtTuAsWP7Tend csr pl.π pl.F (Sr2lcRd.ofCsr csr) ξ (sr2lnkrtTuAsWP7cPsi ξ pl.F.nCls) pl.lab
      (sr2lnkrtTuFiIB pl.lab pl.lab.nT) RECE (sr2lnkrtTuFeRB pl.lab pl.lab.nT) (sr2lnkrtTuFeSB pl.lab pl.lab.nT)
      (sr2lnkrtTuFiIt pl.lab pl.sh pl.lab.nT)
      (sr2lnkrtTuFeEnt pl.lab (sr2lnkrtTuAsWP7eXs pl) pl.nE pl.R0 pl.nLm pl.cZ) ≤ Bud
  PW : Sr2lnkrtTuAsWP7cWord lim pl numI w
  hOK : Sr2ltmLabOK inst pl.π pl.F pl.lab
  hXall : ∀ x ∈ sr2lcEdges inst pl.π pl.F, ∃ q < pl.nE, pl.xq q = x
  hXdep : ∀ x ∈ sr2lcEdges inst pl.π pl.F, ∀ y ∈ sr2lcEdges inst pl.π pl.F, pl.lab.etup x = pl.lab.etup y →
    x.1 = y.1 → x.2.1 = y.2.1 → pl.lab.erow x = pl.lab.erow y ∧ pl.lab.ename x = pl.lab.ename y
  DI : Sr2lnkrtTuAsASMEDoneIB B0 E z h done0 off pj rclv vofv inv0 jofv
  hpjMono : Monotone pj
  hpjS : ∀ τ < h.nT, pj (τ + 1) = pj τ + cj τ
  hpjE : pj h.nT = z.totJ
  hoj : ∀ τ ≤ h.nT, pl.oj τ = pj τ
  hcj : ∀ τ < h.nT, pl.lab.cJ τ = cj τ
  hjof : ∀ τ < h.nT, ∀ j < pl.lab.cJ τ, jofv τ j = (pl.lab.jOf τ j).elim 0 fun j => j.val + 1
  hmOW : (pl.OWa, pl.nOW, pl.ow) ∈ done0
  hnOW : pl.nOW = h.nT + 1
  howT : pl.ow pl.lab.nT = sr2lnkrtTuFeRB pl.lab pl.lab.nT

/-- Builder: the produced fields + the residual atoms. -/
theorem Sr2lnkrtTuAsBldEInAt.toEIn {lim : Limits} {P' : Program} {d : ℕ} {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ}
    {csr : SrListCsr inst μ0} {ξ : ℕ → ZMod (2 ^ w)} {h : Sr2lnkrtTuHv} {z : Sr2lnkrtTuSz}
    {B0 PB D E RECE TUP EDG c kb pBe Bud : ℕ} {pl : Sr2lnkrtTuTLPl numR numJ nPv} {done0 : List Sr2lnkrtTuChATab}
    {μ μinit : ℕ → ℤ} {off pj cj : ℕ → ℕ} {rclv vofv : ℕ → ℕ → ℕ → ℕ} {inv0 : ℕ → ℕ} {jofv : ℕ → ℕ → ℕ}
    {R : ℤ → (ℕ → ℤ) → Prop}
    (a : Sr2lnkrtTuAsBldEInAt lim P' d csr ξ h z B0 PB D E RECE TUP EDG c kb pBe Bud pl done0 μ μinit off pj cj rclv vofv inv0 jofv R)
    (hRp : ∀ (r : ℤ) (μ'' : ℕ → ℤ), (∃ TEND : ℕ, r = (TEND : ℤ) ∧ TUP ≤ TEND ∧ TEND ≤ Bud ∧
          Sr2TupMemLoc μ'' TUP TEND (sr2ltmTups inst pl.π pl.F (Sr2lcRd.ofCsr csr) ξ pl.lab pl.nP) ∧
          ∀ a < TUP, μ'' a = μinit a) → R r μ'')
    (hμlow : ∀ a < TUP, μ a = μinit a)
    (hB0PB : B0 ≤ PB)
    (hEDG : E + 1 = EDG)
    (hRECE : RECE = EDG)
    (hE : sr2lnkrtTuLayEnd B0 z ≤ E)
    (hlr : Sr2lkrtLR csr)
    (hB0 : B0 = TUP + 1 + 16 * pl.lab.nT)
    (hzlab : z.nT = pl.lab.nT)
    (hzT : z.nT = h.nT)
    : Sr2lnkrtTuAsASMEIn lim P' d csr ξ h z B0 PB D E RECE TUP EDG c kb pBe Bud pl done0 μ μinit off pj cj rclv vofv inv0 jofv R where
  hat := a.hat
  hd4 := a.hd4
  hS := a.hS
  hsp := a.hsp
  hkb := a.hkb
  hB := a.hB
  hRp := hRp
  hμlow := hμlow
  hB0PB := hB0PB
  hEDG := hEDG
  hRECE := hRECE
  hE := hE
  PW := a.PW
  hlr := hlr
  hB0 := hB0
  hzlab := hzlab
  hOK := a.hOK
  hXall := a.hXall
  hXdep := a.hXdep
  DI := a.DI
  hpjMono := a.hpjMono
  hpjS := a.hpjS
  hpjE := a.hpjE
  hoj := a.hoj
  hcj := a.hcj
  hjof := a.hjof
  hmOW := a.hmOW
  hnOW := a.hnOW
  howT := a.howT
  hzT := hzT

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-! # BLDE c: the concrete instance of the split and the first checks (see the TABLE in `ModSr2LayNestedKindRamTuAsASMBldEa`). -/
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
namespace APSPResearch.Modular.SharedRows
open Light
namespace Sr2lnkrtTuAsASMCase
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}
  {D : Sr2lnkrtTuAsASMDesign} {Ne' : ℕ}

abbrev BldEAtC (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type :=
  Sr2lnkrtTuAsBldEAt I.N (sr2lnkrtTuAsWP4bEb L η) (sr2lnkrtTuAsWP4bCn L nc η) A.Ke (sr2lnkraE S L η I.N I.es)
    (sr2lnkraE S L η I.N I.es - (S.st (I.es.map (srExchRate I.N))).A - η)
    (24 * (sr2lnkrtTuAsSZM L nc η : ℝ)^6) (24 * (sr2lnkrtTuAsSZHM L nc η : ℝ)^6) (24 * (sr2lnkrtTuAsSZIM L nc η : ℝ)^7)
    (A.sz I.N I.es) I.Tld (QE.T η I.N I.es) (sr2lnkrtTuAsWP1c m) m (sr2lnkrmNp L.nb 0) (sr2lnkrtTuAsASMEdC QE.c0 η) (sr2lnkrtTuAsASMEdD L nc om QE.d0 η) (sr2lnkrtTuAsWP1sb m)
    (I.split.nTag I.steps) (I.split.nFam I.steps) I.numJ I.nP I.pvTime
    ((sr2lnkrtTuAsTP15JsFr (sr2lnkrtTuAsWP1c m) sr2lnkrtTuAsWP1jFR sr2lnkrtTuAsWP1jPOOL (sr2lnkrtTuAsWP1jPB m) (sr2lnkrtTuAsWP1K2 m) I.B0 I.PB I.steps I.geo.Kc I.FR (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) I.PA I.numJ I.nP I.EDG I.POOL I.N nE CLS (I.split.nTag I.steps) (L.np - 1) (I.shape nE) (I.fullQ nE)).length) Dt.Tfr
    ((sr2lnkrtTuAsTP15JsB (sr2lnkrtTuAsWP1c m) sr2lnkrtTuAsWP1jFR sr2lnkrtTuAsWP1jPOOL (sr2lnkrtTuAsWP1jPB m) (sr2lnkrtTuAsWP1K3 m) I.B0 I.PB I.steps I.geo.Kc I.FR (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) I.PA I.numJ I.nP I.EDG I.POOL I.N nE CLS (I.split.nTag I.steps) (L.np - 1) (I.shape nE) (I.fullQ nE)).length) Dt.Tb
    ((sr2lnkrtTuAsWP1cJsIB (sr2lnkrtTuAsWP1c m) (sr2lnkrtTuAsWP1K3 m) (sr2lnkrtTuAsWP1jPB m)).length) Dt.Tib
    I.PB I.B0 (I.shape nE) (I.bldBh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) (bldBpl B H U Dt) Dt.Tfin
    Dt.nU Dt.nSE Dt.nSL
    I.numR I.numI nE (I.csr.eOff I.numR) (I.csr.lOff (I.numR * I.numJ)) (I.PA * I.numR) (I.geo.nktNPos I.steps) L.nb
    (sr2lnkrtTuFiIB I.label I.label.nT) I.inst.capA (sr2lnkrtTuFiIB I.label I.label.nT)
    Dt.cF Dt.mE Dt.nE2 Dt.mL Dt.nI Dt.nT2 Dt.cR Dt.cJ Dt.Q0d Dt.Λ Dt.ks Dt.Dm I.bldBoff I.bldBpj I.nP I.PA

abbrev BldEDerC (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type :=
  Sr2lnkrtTuAsBldEDer I.N (sr2lnkrtTuAsWP4bEb L η) (sr2lnkrtTuAsWP4bCn L nc η) A.Ke (sr2lnkraE S L η I.N I.es)
    (sr2lnkraE S L η I.N I.es - (S.st (I.es.map (srExchRate I.N))).A - η)
    (24 * (sr2lnkrtTuAsSZM L nc η : ℝ)^6) (24 * (sr2lnkrtTuAsSZHM L nc η : ℝ)^6) (24 * (sr2lnkrtTuAsSZIM L nc η : ℝ)^7)
    (A.sz I.N I.es) I.Tld (QE.T η I.N I.es) (sr2lnkrtTuAsWP1c m) m (sr2lnkrmNp L.nb 0) (sr2lnkrtTuAsASMEdC QE.c0 η) (sr2lnkrtTuAsASMEdD L nc om QE.d0 η) (sr2lnkrtTuAsWP1sb m)
    (I.split.nTag I.steps) (I.split.nFam I.steps) I.numJ I.nP I.pvTime
    ((sr2lnkrtTuAsTP15JsFr (sr2lnkrtTuAsWP1c m) sr2lnkrtTuAsWP1jFR sr2lnkrtTuAsWP1jPOOL (sr2lnkrtTuAsWP1jPB m) (sr2lnkrtTuAsWP1K2 m) I.B0 I.PB I.steps I.geo.Kc I.FR (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) I.PA I.numJ I.nP I.EDG I.POOL I.N nE CLS (I.split.nTag I.steps) (L.np - 1) (I.shape nE) (I.fullQ nE)).length) Dt.Tfr
    ((sr2lnkrtTuAsTP15JsB (sr2lnkrtTuAsWP1c m) sr2lnkrtTuAsWP1jFR sr2lnkrtTuAsWP1jPOOL (sr2lnkrtTuAsWP1jPB m) (sr2lnkrtTuAsWP1K3 m) I.B0 I.PB I.steps I.geo.Kc I.FR (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) I.PA I.numJ I.nP I.EDG I.POOL I.N nE CLS (I.split.nTag I.steps) (L.np - 1) (I.shape nE) (I.fullQ nE)).length) Dt.Tb
    ((sr2lnkrtTuAsWP1cJsIB (sr2lnkrtTuAsWP1c m) (sr2lnkrtTuAsWP1K3 m) (sr2lnkrtTuAsWP1jPB m)).length) Dt.Tib
    I.PB I.B0 (I.shape nE) (I.bldBh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) (bldBpl B H U Dt) Dt.Tfin
    Dt.nU Dt.nSE Dt.nSL
    I.numR I.numI nE (I.csr.eOff I.numR) (I.csr.lOff (I.numR * I.numJ)) (I.PA * I.numR) (I.geo.nktNPos I.steps) L.nb
    (sr2lnkrtTuFiIB I.label I.label.nT) I.inst.capA (sr2lnkrtTuFiIB I.label I.label.nT)
    Dt.cF Dt.mE Dt.nE2 Dt.mL Dt.nI Dt.nT2 Dt.cR Dt.cJ Dt.Q0d Dt.Λ Dt.ks Dt.Dm I.bldBoff I.bldBpj I.nP I.PA

abbrev BldEHypC (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type :=
  Sr2lnkrtTuAsWP6cHyp I.N (sr2lnkrtTuAsWP4bEb L η) (sr2lnkrtTuAsWP4bCn L nc η) A.Ke (sr2lnkraE S L η I.N I.es)
    (sr2lnkraE S L η I.N I.es - (S.st (I.es.map (srExchRate I.N))).A - η)
    (24 * (sr2lnkrtTuAsSZM L nc η : ℝ)^6) (24 * (sr2lnkrtTuAsSZHM L nc η : ℝ)^6) (24 * (sr2lnkrtTuAsSZIM L nc η : ℝ)^7)
    (A.sz I.N I.es) I.Tld (QE.T η I.N I.es) (sr2lnkrtTuAsWP1c m) m (sr2lnkrmNp L.nb 0) (sr2lnkrtTuAsASMEdC QE.c0 η) (sr2lnkrtTuAsASMEdD L nc om QE.d0 η) (sr2lnkrtTuAsWP1sb m)
    (I.split.nTag I.steps) (I.split.nFam I.steps) I.numJ I.nP I.pvTime
    ((sr2lnkrtTuAsTP15JsFr (sr2lnkrtTuAsWP1c m) sr2lnkrtTuAsWP1jFR sr2lnkrtTuAsWP1jPOOL (sr2lnkrtTuAsWP1jPB m) (sr2lnkrtTuAsWP1K2 m) I.B0 I.PB I.steps I.geo.Kc I.FR (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) I.PA I.numJ I.nP I.EDG I.POOL I.N nE CLS (I.split.nTag I.steps) (L.np - 1) (I.shape nE) (I.fullQ nE)).length) Dt.Tfr
    ((sr2lnkrtTuAsTP15JsB (sr2lnkrtTuAsWP1c m) sr2lnkrtTuAsWP1jFR sr2lnkrtTuAsWP1jPOOL (sr2lnkrtTuAsWP1jPB m) (sr2lnkrtTuAsWP1K3 m) I.B0 I.PB I.steps I.geo.Kc I.FR (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) I.PA I.numJ I.nP I.EDG I.POOL I.N nE CLS (I.split.nTag I.steps) (L.np - 1) (I.shape nE) (I.fullQ nE)).length) Dt.Tb
    ((sr2lnkrtTuAsWP1cJsIB (sr2lnkrtTuAsWP1c m) (sr2lnkrtTuAsWP1K3 m) (sr2lnkrtTuAsWP1jPB m)).length) Dt.Tib
    I.PB I.B0 (I.shape nE) (I.bldBh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) (bldBpl B H U Dt) Dt.Tfin
    Dt.nU Dt.nSE Dt.nSL
    I.numR I.numI nE (I.csr.eOff I.numR) (I.csr.lOff (I.numR * I.numJ)) (I.PA * I.numR) (I.geo.nktNPos I.steps) L.nb
    (sr2lnkrtTuFiIB I.label I.label.nT) I.inst.capA (sr2lnkrtTuFiIB I.label I.label.nT)
    Dt.cF Dt.mE Dt.nE2 Dt.mL Dt.nI Dt.nT2 Dt.cR Dt.cJ


/-- The ONE pin structure: the data fields of `BldBData` that are fixed by CHOICE (all by `rfl`/definition at the consumer). -/
structure BldEPin (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Prop where
  cP : Dt.cP = ⌈A.Ce⌉₊ + 21 + sr2lnkrtTuAsASMCpyC L nc om η
  cF : Dt.cF = 125
  Zc : Dt.Zc = sr2lnkrtTuAsTP5Zc (sr2lnkrtTuAsWP4bC L nc η) I.N (sr2lnkraE S L η I.N I.es)
  Y1 : Dt.Y1 = sr2lnkrtTuAsTP5Y I.N
  Q0 : Dt.Q0 = sr2lnkrtTuAsWP6Q0 (A.Ysz I.N I.es)
  nU : Dt.nU = sr2lnkrtTuFiIB I.label I.label.nT
  nSE : Dt.nSE = sr2lnkrtTuFeRB I.label I.label.nT
  nSL : Dt.nSL = sr2lnkrtTuFeSB I.label I.label.nT
  nE2 : Dt.nE2 = (bldBpl B H U Dt).nE
  mE : Dt.mE = (sr2lnkrtTuElList (Sr2lcRd.ofCsr (B.csr1 H))
    (sr2lnkrtTuFiIt (bldBpl B H U Dt).lab (bldBpl B H U Dt).sh (bldBpl B H U Dt).lab.nT)
    (sr2lnkrtTuFiIB (bldBpl B H U Dt).lab (bldBpl B H U Dt).lab.nT)).length
  mL : Dt.mL = (sr2lnkrtTuLlList (B.csr1 H) (bldBpl B H U Dt).π (bldBpl B H U Dt).F I.ξ
    (sr2lnkrtTuAsWP7cPsi I.ξ (bldBpl B H U Dt).F.nCls)
    (sr2lnkrtTuFeEnt (bldBpl B H U Dt).lab (sr2lnkrtTuAsWP7eXs (bldBpl B H U Dt)) (bldBpl B H U Dt).nE
      (bldBpl B H U Dt).R0 (bldBpl B H U Dt).nLm (bldBpl B H U Dt).cZ)).length
  nI : Dt.nI = I.numI
  cR : Dt.cR = I.label.cR
  cJ : Dt.cJ = I.label.cJ
  nT2 : Dt.nT2 = I.label.nT
  Tfin : Dt.Tfin = sr2lnkrtTuAsTDPCost (sr2lnkrtTuAsWP7Fl (sr2lnkrtTuAsWP1c m) (sr2lnkrtTuAsWP1K m + 528) 4) +
    ((sr2lnkrtTuAsWP7Js (sr2lnkrtTuAsWP1K m + 528)).length + 2 +
      sr2lnkrtTuAsWP7Tbe (B.csr1 H) (bldBpl B H U Dt).π (bldBpl B H U Dt).F (Sr2lcRd.ofCsr (B.csr1 H)) I.ξ
        (sr2lnkrtTuAsWP7cPsi I.ξ (bldBpl B H U Dt).F.nCls) (bldBpl B H U Dt).lab
        (sr2lnkrtTuFiIB (bldBpl B H U Dt).lab (bldBpl B H U Dt).lab.nT) (sr2lnkrtTuFeRB (bldBpl B H U Dt).lab (bldBpl B H U Dt).lab.nT)
        (bldBpl B H U Dt).nE (sr2lnkrtTuFeSB (bldBpl B H U Dt).lab (bldBpl B H U Dt).lab.nT)
        (sr2lnkrtTuFiIt (bldBpl B H U Dt).lab (bldBpl B H U Dt).sh (bldBpl B H U Dt).lab.nT)
        (sr2lnkrtTuFeEnt (bldBpl B H U Dt).lab (sr2lnkrtTuAsWP7eXs (bldBpl B H U Dt)) (bldBpl B H U Dt).nE
          (bldBpl B H U Dt).R0 (bldBpl B H U Dt).nLm (bldBpl B H U Dt).cZ))

/-- The sizes of the plan (`sz = D.sizes`, contract of `ASMZ`): these are `rfl`/`ASMG_len_*` for `A = D.plan`. -/
structure BldESz (A : Sr2lnkrtTuAsASMPlan QE m η) (I : Sr2lnkrtTuAsASMCase A) : Prop where
  Tpv : I.pvTime ≤ (A.sz I.N I.es).Tpv
  Lfr : (sr2lnkrtTuAsASMGJsFr 0 0 0 0 0).length ≤ (A.sz I.N I.es).Lfr
  Lb : (sr2lnkrtTuAsASMGJsB 0 0 0 0 0).length ≤ (A.sz I.N I.es).Lb
  Lib : 7 ≤ (A.sz I.N I.es).Lib










end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-! # BLDE e: the concrete `ein` (see the TABLE in `ModSr2LayNestedKindRamTuAsASMBldEa`) and the single exported record `BldEOut`. -/
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
namespace APSPResearch.Modular.SharedRows
open Light
namespace Sr2lnkrtTuAsASMCase
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}
  {D : Sr2lnkrtTuAsASMDesign} {Ne' : ℕ}

/-- The residual backend atoms of `BldBRes.ein` (the 17 fields not produced here), at the concrete data. -/
abbrev BldEInAtC (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Dt : Sr2lnkrtTuAsASMBldBData) : Prop :=
  Sr2lnkrtTuAsBldEInAt I.lim I.P I.dp (B.csr1 H) I.ξ (I.bldBh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE)))
    (I.shape nE) I.B0 I.PB I.D I.liveEnd I.EDG I.TUP I.EDG (sr2lnkrtTuAsWP1c m) (sr2lnkrtTuAsWP1K m + 528) (I.hT + 78 + I.tsz)
    Dt.Bud (bldBpl B H U Dt) Dt.done0 (I.mem μ') (I.mem μ') I.bldBoff I.bldBpj Dt.cj Dt.rclv Dt.vofv Dt.inv0 Dt.jofv I.post


end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-! # BLDC a: the live record (`ASMLive`) from the front record, the bucket record and the IB record.

`sr2lnkrtTuAsASMBldC_Mt_mono`: `WP8Mt` is monotone in `E` (`Ext` at `E1 ≤ E2` gives `Ext` at `E2`), so the bucket run at `E = ChAE B0 z`
(`ASMR1Res`, `ASMC_hB`) gives the `hB` field of `ASMLive` at any `E ≥ ChAE`.
`sr2lnkrtTuAsASMBldC_live`: `ASMLive` from `R0 : S7R0Res`, `R1 : ASMR1Res` (at `ChAE`), `ib`, `hsub` and the eight live facts (`BldBStart`).
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000
namespace APSPResearch.Modular.SharedRows
open Light


/-- The residual of the live record: the front record, the bucket record (at `E = ChAE`) and the IB record, and `done0 ⊆ doneIB`. -/
structure Sr2lnkrtTuAsASMBldCGen {W : ℤ} {S Zb : ℕ} {Ds : List Sr2lnkrexE} (lim : Limits) (P' : Program)
    (d pB PB D B0 E : ℕ) (z : Sr2lnkrtTuSz) (P t Kc FR nF nB PV PA EDG POOL numJ nP N nE CLS nTg pO : ℕ) (tau : ℕ → ℕ)
    (Q0 : Sr2lnkrtTuAsTLFDat) (hb : ℕ) (μ : ℕ → ℤ) (Scr Dpv : ℕ) (q : Sr2lnkrtTuAsTDQTIn)
    (u : Sr2lnkrtTuAsTDQUIn) (doneIB done0 : List Sr2lnkrtTuChATab) (nT pIB Tfr Tb Tib CRa : ℕ)
    (S0 : Sr2NodeSpec) (L : Sr2LaySpec) (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L) (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (Nr : ℕ) (es : List ℕ) (hnc : 0 < nc) (hη : 0 ≤ η) (numI w : ℕ) (inst : SrListInst q.numR numI numJ w) : Type where
  R0 : Sr2lnkrtTuAsASMS7R0Res W S Zb Ds lim P' d pB PB D B0 (sr2lnkrtTuChAE B0 z) z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR numJ nP
      (sr2lnkrtTuAsTP13Ex0 N nE EDG CLS (nTg / nF) nP pO) tau Q0 hb Tfr (sr2lnkrtTuAsWP1cMfrDef μ Scr Dpv) (sr2lnkrtTuAsASMR1Mb (sr2lnkrtTuAsWP1cMfrDef μ Scr Dpv) PB D B0 (sr2lnkrtTuChAE B0 z) z (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR) tau Q0)
  R1 : Sr2lnkrtTuAsASMR1Res W S Zb Ds lim P' d pB PB D B0 (sr2lnkrtTuChAE B0 z) z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR numJ nP
      (sr2lnkrtTuAsTP13ExB N nE EDG CLS (nTg / nF) nP pO (sr2lnkrtTuChAE B0 z)) tau Q0 hb (sr2lnkrtTuAsWP1cMfrDef μ Scr Dpv) Tfr Tb S0 L hk hL nc om η Nr es hnc hη numI w inst (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR) z.totW z.totN z.totJ ((sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR).nI * z.totW + (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR).nI) (z.totJ + 1) doneIB
  ib : ∃ s : Sr2lnkrtTuChAStg, Sr2lnkrtTuChAStuff lim P' d PB D B0 E μ s doneIB ∧
      s.A = q.ibA ∧ s.n = nT + 1 ∧ s.H = B0 ∧ s.hv = [q.ibA, CRa, q.nlA] ∧ s.p = pIB ∧ s.T ≤ Tib ∧
      (∃ i < s.n, s.A + i = q.ibA + nT ∧ (s.val i : ℤ) = (u.FiIB : ℤ))
  hsub : ∀ t ∈ done0, t ∈ doneIB


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-! # BLDC b: `BldBRes.s7` and `BldBRes.hdn` from `BldBStart` and ONE residual `BldCResid`.

`BldCResid` = `G : ASMBldCGen` (front record `R0 : ASMS7R0Res`, bucket record `R1 : ASMR1Res` at `E = ChAE`, IB record `ib`, `done0 ⊆ doneIB`)
+ the `ChAC_ok` front chain `Lc` with `done0 = Lc.map ChACTab` (gives `hdn`).
Produced here: the eight live facts (`BldBStart.hqu hnTu eEO eLO`; `xEO xLO` from `EO+numR < TUP ≤ B0 ≤ PB` (`S0.p.hLay`); `yEO yLO` from `< TUP ≤ B0`),
`hB` from `R1` (`ASMC_hB` + `Mt` monotone in `E`, `ChAE ≤ liveEnd` is `S0.hEge`), `hd0 := hsub`, `hdn`. -/
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light
namespace Sr2lnkrtTuAsASMCase
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}
  {D : Sr2lnkrtTuAsASMDesign} {Ne' : ℕ}

structure BldCResid (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type where
  G : Sr2lnkrtTuAsASMBldCGen (W := I.lim.word) (S := I.lim.space) (Zb := I.Zfront) (Ds := Tl.Ds) I.lim I.P I.dp (Sr2lnkrtTuAsPrefill.entry I.hT I.tsz) I.PB I.D I.B0 I.liveEnd (I.shape nE) I.PB I.steps I.geo.Kc I.FR (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) I.PA I.EDG I.POOL I.numJ I.nP I.N nE CLS (I.split.nTag I.steps) (L.np - 1) U.tau Dt.Q0d I.hT (I.mem μ') I.scr sr2lnkrtTuAsWP3Dpv (I.fullQ nE) (I.fullU nE) Dt.doneIB Dt.done0 nT (sr2lnkrtTuAsWP1pIB I.hT) Dt.Tfr Dt.Tb Dt.Tib (bldBpl B H U Dt).CRa S L hk hL nc om η I.N I.es hnc hη.le I.numI I.w I.inst
  Lc : List Sr2lnkrtTuChAStg
  μc : ℕ → ℤ
  dn : List Sr2lnkrtTuChATab
  hOk : Sr2lnkrtTuChAC_ok I.lim I.P I.dp I.PB I.D I.B0 (sr2lnkrtTuChAE I.B0 (I.shape nE)) μc Lc dn
  hdone0 : Dt.done0 = Lc.map sr2lnkrtTuChACTab



end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink + linreal)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true


@[expose] public section


/-! # BLDG 0: `hd4 : I.dp + 4 < I.lim.depth` from `I.Ok.hok` (`Need.Ok`: `dp + polyBound S K ps <= depth`, `polyBound S K ps >= 2^S >= 8`). -/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000
namespace APSPResearch.Modular.SharedRows
open Light
namespace Sr2lnkrtTuAsASMCase
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A}

theorem bldG_hd4 (H : I.Ok) : I.dp + 4 < I.lim.depth := by
  have h := sr2lnkrtTuAsWP4_ok_own (needE := QE.need η) (s := sr2lnkrtTuAsWP4eS L nc η)
    (k := sr2lnkrtTuAsWP4eK L nc η) (ps := I.ps) H.hok
  have hy := sr2lnkrtTuAsWP4e_sY_ge' L nc η
  have hs3 : 3 ≤ sr2lnkrtTuAsWP4eS L nc η := by
    unfold sr2lnkrtTuAsWP4eS; omega
  have h1 := Light.one_le_polyBound 0 (sr2lnkrtTuAsWP4eK L nc η) I.ps
  have h2 : polyBound (sr2lnkrtTuAsWP4eS L nc η) (sr2lnkrtTuAsWP4eK L nc η) I.ps =
      2 ^ (sr2lnkrtTuAsWP4eS L nc η) * polyBound 0 (sr2lnkrtTuAsWP4eK L nc η) I.ps := by
    simp [polyBound]
  have h3 : 8 ≤ 2 ^ (sr2lnkrtTuAsWP4eS L nc η) :=
    (by norm_num : 8 = 2 ^ 3).le.trans (Nat.pow_le_pow_right two_pos hs3)
  have h4 : 8 ≤ polyBound (sr2lnkrtTuAsWP4eS L nc η) (sr2lnkrtTuAsWP4eK L nc η) I.ps := by
    rw [h2]; nlinarith
  omega

end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-! # BLDG a: the FRONT RUN record `G.R0 : ASMS7R0Res` of `BldCResid` (`hd4`, `rem` = 46 `ASMR0Rem` fields, `mbIn`).

Prefix `sr2lnkrtTuAsASMBldG`. TABLE (field of `ASMR0Rem` at `ex := TP13Ex0 N nE EDG CLS (nTg/nF) nP pO`, `Mfr := WP1cMfrDef (I.mem μ') I.scr WP3Dpv`,
`E := ChAE B0 z`, `z := I.shape nE`, `Zb := I.Zfront`, `Ds := Tl.Ds`, `Q := Dt.Q0d`, `tau := U.tau`; `μ1` any memory with `Mfr μ1`):
| field | producer | status |
|---|---|---|
| `hd4 : I.dp + 4 < lim.depth` | `H.hok` (`Need.Ok`: `dp + polyBound S K ps <= depth`) + `polyBound >= 2^S >= 8` (`bldG_hd4`, BldG0) | PRODUCED |
| `N : FNum ..` (46 atoms: `znT..zFI <= Zb`, `hW : S+4000 Zb <= W`, `hPD`, `hEPB aE aP aFR aEDGE aPOOL`, `hD..` depths) | `BldBTailFacts.num` (`B.numerics` = SZ9 tight + WP4d/e) | PRODUCED |
| `hE : ChAE B0 z = ChAE B0 z` | budget choice | PRODUCED (`rfl`) |
| `hhas` | `EdgeData.hhas` + `U.nT_eq` | PRODUCED |
| `hed` (edge cells at `μ1`) | `EdgeData.hed` (`Edges`), `ChAE <= liveEnd < EDG` (`BldBStart.hEge hlay`), `PB <= scr` | PRODUCED |
| `hnW hMK` | `PSz_nW`, `PSz_MK` (`rfl`) | PRODUCED |
| `Λ ks dg Dm` | `Dt.Λ Dt.ks Dt.dg Dt.Dm` (data of `BldBData`; `C` is tied to them) | PRODUCED (choice) |
| `mbIn` | `ASMR1Mb` is `∃ μ1, Mfr μ1 ∧ R1Post ..`: `⟨μ1, hm, post⟩` | PRODUCED |
| `sp nl hnl hlib Bb hP` | `gap_sp` / `A.sp I.nl` (`BldBDes.hnl`), `HLib` from `Sr2lnkraAt` (`WP1_place`, `Ok.lookups`), `hP` = `H`-locator `TP17 _loc` | RESIDUAL `BldGMu` (consumer `ASMR0Rem.sp..hP`; producer WP1d_program / TP17 / BLDD) |
| `hnE : z.nE <= lim.space` | `num.znE <= Zb`, `Zb <= S` or `ChAE >= nE` layout | RESIDUAL `BldGMu.hnE` |
| `hW hN hJ` | `PSz_W/_N/_J` (`rfl`) once `Dt.Q0d.cr = I.label.cR`, `.cn = I.cn`, `.cj = I.label.cJ` (Q0d ties, `BldBData` has no tie) | RESIDUAL `BldGMu.hW hN hJ` |
| `C : Sr2lnkrtTuCtx` | WP5b (`WP5b_ties`, `WP5b_atoms`, loader memory `μ1 = TP16Mem`) at `Dt.Λ ks dg Dm` | RESIDUAL `BldGMu.C` (producer WP5b/B8) |
| `hDs hfxbd` | choice of `Ds := .s3 bodies of HFrontShs sp.fx`; `sp.fx.bd` in `gap_sp` | RESIDUAL `BldGMu` (TF.hDs gives only depths) |
| `R0 R1 : TP14Stg` | TT1a `front_total` + `WP5dFr` mask data (`WP5d_toPar/_rs/_ns/_db/_pfq_app`) + `C`; `hxZ..<= Zb` from SZ9; `VR..hbJ` | RESIDUAL `BldGMu.R0 R1` (BLDD/TLR chain) |
| `h15..h19` | `TT1a _stage` / TP14d from `R0.CD`, `hcx..`, `TLFIPre` | RESIDUAL |
| `hprov` | TP11/TP12 `FrOk` frame lemmas, TP14b `_okAt` (pure combinatorics) | RESIDUAL |
| `hT : .. <= Tfr` | time `Tfr := Dt.Tfr`; WP6c `TT1a _front_total` (BLDE) | RESIDUAL `BldGMu.hT` |
`BldGRes` = `mu : ∀ μ1, Mfr μ1 → BldGMu ..`. Theorem `sr2lnkrtTuAsASMBldG_R0` (statement as in `BldCResid.G.R0`). -/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light

/-- Residual fields of `ASMR0Rem` not produced from `BldBStart/BldBTailFacts/EdgeData` (verbatim types of `ASMR0a`; `Λ ks dg Dm` are parameters). -/
structure Sr2lnkrtTuAsASMBldGMu (W : ℤ) (S : ℕ) (Zb : ℕ) (Ds : List Sr2lnkrexE) (lim : Limits) (P : Program) (d : ℕ) (pB : ℕ) (PB : ℕ) (D : ℕ) (B0 : ℕ) (E : ℕ) (z : Sr2lnkrtTuSz) (P0 : ℕ) (t : ℕ) (Kc : ℕ) (FR : ℕ) (nF : ℕ) (nB : ℕ) (PV : ℕ) (PA : ℕ) (SL : ℕ) (AO : ℕ) (nPv : ℕ) (EDGE : ℕ) (POOL : ℕ) (numR : ℕ) (numJ : ℕ) (nP : ℕ) (ex : ℕ → ℕ) (tau : ℕ → ℕ) (Q : Sr2lnkrtTuAsTLFDat) (hb : ℕ) (μ0 : ℕ → ℤ) (Tfr : ℕ) (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ) : Type where
  sp : Sr2lnkrtTuAsHSpec
  nl : ℕ
  hnl : nl = sp.nl
  hlib : Sr2lnkrtTuAsHLib P nl
  Bb : Stmt
  hP : ∀ j < (sr2lnkrtTuAsTP14H sp hb (sr2lnkrtTuAsTP14FBody PB B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q) Bb).length, P[hb + j]? = (sr2lnkrtTuAsTP14H sp hb (sr2lnkrtTuAsTP14FBody PB B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q) Bb)[j]?
  hnE : z.nE ≤ lim.space
  hW : sr2lnkrtTuXpV Q.cr (fun _ => 1) z.nT = z.totW
  hN : sr2lnkrtTuXpV Q.cn (fun _ => 1) z.nT = z.totN
  hJ : sr2lnkrtTuXpV Q.cj (fun _ => 1) z.nT = z.totJ
  C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ks dg Dm
  hDs : ∀ (i : ℕ) (hi : i < 19) {hl : ℕ} {e : Sr2lnkrexE},
      (sr2lnkrtTuAsHFrontShs sp.fx)[i]'(by rw [sr2lnkrtTuAsHFrontShs_len]; exact hi) = .s3 hl e → e ∈ Ds
  hfxbd : sp.fx.bd = sr2lnkrtTuPtDE sr2lnkrtTuSlDWE sr2lnkrtTuSlnW (3 + sr2lnkrtTuLayK)
  R0 : Sr2lnkrtTuAsTP14Stg lim S Zb PB D B0 (sr2lnkrtTuChAE B0 (sr2lnkrtTuAsTP10z0 z)) μ0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex tau Q sp Λ ks
  R1 : Sr2lnkrtTuAsTP14Stg lim S Zb PB D B0 E μ0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex tau Q sp Λ ks
  h15 : ∀ qf (hv : sr2lnkrtTuAsTFBV z tau qf), Sr2lnkrtTuChAIG lim P (d + 1) PB D B0 E μ0
      (sr2lnkrtTuAsTLFsDwe B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (hb + 4 + 3 * 14) (Q.dweV qf) Q.tDw) (sr2lnkrtTuAsTLFIPre B0 z Q qf 15)
  h16 : ∀ qf (hv : sr2lnkrtTuAsTFBV z tau qf), Sr2lnkrtTuChAIG lim P (d + 1) PB D B0 E μ0
      (sr2lnkrtTuAsTLFsWb B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (hb + 4 + 3 * 15) Q.cr (Q.wV qf) Q.nbW Q.tWb) (sr2lnkrtTuAsTLFIPre B0 z Q qf 16)
  h17 : ∀ qf (hv : sr2lnkrtTuAsTFBV z tau qf), Sr2lnkrtTuChAIG lim P (d + 1) PB D B0 E μ0
      (sr2lnkrtTuAsTLFsNb B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (hb + 4 + 3 * 16) Q.cn (Q.nV qf) Q.nbN Q.tNb) (sr2lnkrtTuAsTLFIPre B0 z Q qf 17)
  h18 : ∀ qf (hv : sr2lnkrtTuAsTFBV z tau qf), Sr2lnkrtTuChAIG lim P (d + 1) PB D B0 E μ0
      (sr2lnkrtTuAsTLFsMkx B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (hb + 4 + 3 * 17) (Q.mkX qf) Q.tMkx) (sr2lnkrtTuAsTLFIPre B0 z Q qf 18)
  h19 : ∀ qf (hv : sr2lnkrtTuAsTFBV z tau qf), Sr2lnkrtTuChAIG lim P (d + 1) PB D B0 E μ0
      (sr2lnkrtTuAsTLFsMkt B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (hb + 4 + 3 * 18) (Q.mkT qf) Q.tMkt) (sr2lnkrtTuAsTLFIPre B0 z Q qf 19)
  hprov : ∀ (qf0 : ℕ → ℕ) (args : List ℤ), Sr2lnkrtTuAsTP12FrOk PB B0 EDGE (sr2lnkrtTuAsTP10z0 z) (sr2lnkrtTuAsTLFL B0 (sr2lnkrtTuAsTP10z0 z) (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q qf0) args →
    ∀ qf, ∀ i < 515, sr2lnkrtTuAsTP14b2 PB B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q + i ∉
        (sr2lnkrtTuAsTP11fl (sr2lnkrtTuAsTP14b2 PB B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q)).map Prod.fst →
      frame args (sr2lnkrtTuAsTP14b2 PB B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q + i) =
        (sr2lnkrtTuAsTP11Flat PB (List.drop 14 (sr2lnkrtTuAsTLFL B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q qf))).getD i 0
  hT : ((sr2lake3sStArgs (sr2lnkrtTuLayREP B0 z) z.nE B0 PB [EDGE]).length + 2 + sr2lnkrtTuQrT z.nE +
        sr2lnkrtTuAsTLT PB (sr2lnkrtTuAsTDPCost (sr2lnkrtTuAsTP11fl (sr2lnkrtTuAsTP14b2 PB B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q)) +
          sr2lnkrtTuAsTLT PB 2 (sr2lnkrtTuAsTP14Lp2 B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q)) (sr2lnkrtTuAsTP14Lp1 B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q)) ≤ Tfr

namespace Sr2lnkrtTuAsASMCase
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}
  {D : Sr2lnkrtTuAsASMDesign} {Ne' : ℕ}

structure BldGRes (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type where
  mu : ∀ μ1 : ℕ → ℤ, (sr2lnkrtTuAsWP1cMfrDef ((I.mem μ')) (I.scr) (sr2lnkrtTuAsWP3Dpv)) μ1 → Sr2lnkrtTuAsASMBldGMu (I.lim.word) (I.lim.space) (I.Zfront) (Tl.Ds) (I.lim) (I.P) (I.dp) ((Sr2lnkrtTuAsPrefill.entry I.hT I.tsz)) (I.PB) (I.D) (I.B0) (sr2lnkrtTuChAE (I.B0) ((I.shape nE))) ((I.shape nE)) (I.PB) (I.steps) (I.geo.Kc) (I.FR) ((I.split.nFam I.steps)) ((I.split.nBlk I.steps)) ((I.geo.PV I.steps)) (I.PA) (((I.numJ) / (I.nP)) + 1) 2 (I.PA) (I.EDG) (I.POOL) ((I.fullQ nE)).numR (I.numJ) (I.nP) (sr2lnkrtTuAsTP13Ex0 (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1))) (U.tau) (Dt.Q0d) (I.hT) μ1 (Dt.Tfr) (Dt.Λ) (Dt.ks) (Dt.dg) (Dt.Dm)


end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-! # BLDG b: shrink of `BldGMu` (`BldGMu2`): placement (`sp nl hnl hlib Bb hP`), `hnE`, `hW hN hJ`, `hDs hfxbd` are now derived.

Prefix `sr2lnkrtTuAsASMBldG`. Derived here (replacing the residual fields of `BldGMu`):
| field | producer | status |
|---|---|---|
| `sp nl` | `sp := A.sp I.nl`, `nl := I.nl` | choice |
| `hnl : nl = sp.nl` | `BldBDes.hnl` + `hAD : A.sp = D.sp` (new hypothesis: the plan's spec IS the design's, true for `planB`: `BldA.planB_sp` is `rfl`) | PRODUCED |
| `hlib` | `H.hin` first three conjuncts (`Prefill.prefix_at`, `WP1_place`) | PRODUCED (`bldG_place`) |
| `Bb` | `TP15BBody I.hT` | choice |
| `hP` | `WP1_place` locator of `TP15H` + `TP14_FBody_eq` (`TP14FBody = TP15FBody hb`) | PRODUCED |
| `hnE : z.nE <= lim.space` | `EdgeData.i_Loc`: `EDG+1+5(nE-1)+4 < fin <= PB`, `PB <= lim.space` (`H.hlim`) | PRODUCED (`bldG_hnE`) |
| `hW hN hJ` | `PSz_W/_N/_J` + `BldGQTie` (`Q0d.cr/cn/cj = label.cR/cn/cJ`), `bldG_Q0d` satisfies it by `rfl` | PRODUCED (given `hQ`) |
| `hDs hfxbd` | `BldGDes` (design facts; `BldA.fx_bd` is `rfl`, `BldA.mem_static_front` with `Ds := staticExprs`) | design hypothesis `GDes` |
CANONICAL `Q0d`: `bldG_Q0d I base sz` = `base` with `cr cn cj := label.cR/cn/cJ`, `t* := sz.t*` (BLDE: `Dt.Q0d.t* <= sz.t*` become `le_rfl`); decoder fields `xv κv bv lv k1 dweV wV nV mkT mkX nbW nbN` come from `base` (BLDH).
Remaining residual `BldGMu2`: `C`, `R0 R1`, `h15..h19`, `hprov`, `hT`. -/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light

structure Sr2lnkrtTuAsASMBldGMu2 (W : ℤ) (S : ℕ) (Zb : ℕ) (Ds : List Sr2lnkrexE) (lim : Limits) (P : Program) (d : ℕ) (pB : ℕ) (PB : ℕ) (D : ℕ) (B0 : ℕ) (E : ℕ) (z : Sr2lnkrtTuSz) (P0 : ℕ) (t : ℕ) (Kc : ℕ) (FR : ℕ) (nF : ℕ) (nB : ℕ) (PV : ℕ) (PA : ℕ) (SL : ℕ) (AO : ℕ) (nPv : ℕ) (EDGE : ℕ) (POOL : ℕ) (numR : ℕ) (numJ : ℕ) (nP : ℕ) (ex : ℕ → ℕ) (tau : ℕ → ℕ) (Q : Sr2lnkrtTuAsTLFDat) (hb : ℕ) (μ0 : ℕ → ℤ) (Tfr : ℕ) (sp : Sr2lnkrtTuAsHSpec) (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ) : Type where
  C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ks dg Dm
  R0 : Sr2lnkrtTuAsTP14Stg lim S Zb PB D B0 (sr2lnkrtTuChAE B0 (sr2lnkrtTuAsTP10z0 z)) μ0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex tau Q sp Λ ks
  R1 : Sr2lnkrtTuAsTP14Stg lim S Zb PB D B0 E μ0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex tau Q sp Λ ks
  h15 : ∀ qf (hv : sr2lnkrtTuAsTFBV z tau qf), Sr2lnkrtTuChAIG lim P (d + 1) PB D B0 E μ0
      (sr2lnkrtTuAsTLFsDwe B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (hb + 4 + 3 * 14) (Q.dweV qf) Q.tDw) (sr2lnkrtTuAsTLFIPre B0 z Q qf 15)
  h16 : ∀ qf (hv : sr2lnkrtTuAsTFBV z tau qf), Sr2lnkrtTuChAIG lim P (d + 1) PB D B0 E μ0
      (sr2lnkrtTuAsTLFsWb B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (hb + 4 + 3 * 15) Q.cr (Q.wV qf) Q.nbW Q.tWb) (sr2lnkrtTuAsTLFIPre B0 z Q qf 16)
  h17 : ∀ qf (hv : sr2lnkrtTuAsTFBV z tau qf), Sr2lnkrtTuChAIG lim P (d + 1) PB D B0 E μ0
      (sr2lnkrtTuAsTLFsNb B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (hb + 4 + 3 * 16) Q.cn (Q.nV qf) Q.nbN Q.tNb) (sr2lnkrtTuAsTLFIPre B0 z Q qf 17)
  h18 : ∀ qf (hv : sr2lnkrtTuAsTFBV z tau qf), Sr2lnkrtTuChAIG lim P (d + 1) PB D B0 E μ0
      (sr2lnkrtTuAsTLFsMkx B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (hb + 4 + 3 * 17) (Q.mkX qf) Q.tMkx) (sr2lnkrtTuAsTLFIPre B0 z Q qf 18)
  h19 : ∀ qf (hv : sr2lnkrtTuAsTFBV z tau qf), Sr2lnkrtTuChAIG lim P (d + 1) PB D B0 E μ0
      (sr2lnkrtTuAsTLFsMkt B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (hb + 4 + 3 * 18) (Q.mkT qf) Q.tMkt) (sr2lnkrtTuAsTLFIPre B0 z Q qf 19)
  hprov : ∀ (qf0 : ℕ → ℕ) (args : List ℤ), Sr2lnkrtTuAsTP12FrOk PB B0 EDGE (sr2lnkrtTuAsTP10z0 z) (sr2lnkrtTuAsTLFL B0 (sr2lnkrtTuAsTP10z0 z) (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q qf0) args →
    ∀ qf, ∀ i < 515, sr2lnkrtTuAsTP14b2 PB B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q + i ∉
        (sr2lnkrtTuAsTP11fl (sr2lnkrtTuAsTP14b2 PB B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q)).map Prod.fst →
      frame args (sr2lnkrtTuAsTP14b2 PB B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q + i) =
        (sr2lnkrtTuAsTP11Flat PB (List.drop 14 (sr2lnkrtTuAsTLFL B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q qf))).getD i 0
  hT : ((sr2lake3sStArgs (sr2lnkrtTuLayREP B0 z) z.nE B0 PB [EDGE]).length + 2 + sr2lnkrtTuQrT z.nE +
        sr2lnkrtTuAsTLT PB (sr2lnkrtTuAsTDPCost (sr2lnkrtTuAsTP11fl (sr2lnkrtTuAsTP14b2 PB B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q)) +
          sr2lnkrtTuAsTLT PB 2 (sr2lnkrtTuAsTP14Lp2 B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q)) (sr2lnkrtTuAsTP14Lp1 B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q)) ≤ Tfr

/-- Design facts about the front shapes (producers `BldA.fx_bd`, `BldA.mem_static_front`; `Ds := BldA.staticExprs`). -/
structure Sr2lnkrtTuAsASMBldGDes (D : Sr2lnkrtTuAsASMDesign) (Ds : List Sr2lnkrexE) : Prop where
  hDs : ∀ nl (i : ℕ) (hi : i < 19) {hl : ℕ} {e : Sr2lnkrexE},
    (sr2lnkrtTuAsHFrontShs (D.sp nl).fx)[i]'(by rw [sr2lnkrtTuAsHFrontShs_len]; exact hi) = .s3 hl e → e ∈ Ds
  hfxbd : ∀ nl, (D.sp nl).fx.bd = sr2lnkrtTuPtDE sr2lnkrtTuSlDWE sr2lnkrtTuSlnW (3 + sr2lnkrtTuLayK)

namespace Sr2lnkrtTuAsASMCase
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}
  {D : Sr2lnkrtTuAsASMDesign} {Ne' : ℕ}

/-- The ties of the decoder record to the labels. -/
structure BldGQTie (I : Sr2lnkrtTuAsASMCase A) (Q : Sr2lnkrtTuAsTLFDat) : Prop where
  cr : Q.cr = I.label.cR
  cn : Q.cn = I.cn
  cj : Q.cj = I.label.cJ

/-- **The canonical `Q0d`** (BLDH decoder fields from `base`; BLDE times `= sz`). -/
def bldG_Q0d (I : Sr2lnkrtTuAsASMCase A) (base : Sr2lnkrtTuAsTLFDat) (sz : sr2lnkrtTuAsWP6cSz) : Sr2lnkrtTuAsTLFDat :=
  { base with
    cr := I.label.cR
    cn := I.cn
    cj := I.label.cJ
    tX := sz.tX
    tK := sz.tK
    tB := sz.tB
    tL := sz.tL
    tK1 := sz.tK1
    tR := sz.tR
    tN := sz.tN
    tJ := sz.tJ
    tDw := sz.tDw
    tWb := sz.tWb
    tNb := sz.tNb
    tMkx := sz.tMkx
    tMkt := sz.tMkt }

theorem bldG_Q0d_tie (I : Sr2lnkrtTuAsASMCase A) (base : Sr2lnkrtTuAsTLFDat) (sz : sr2lnkrtTuAsWP6cSz) :
    BldGQTie I (bldG_Q0d I base sz) := ⟨rfl, rfl, rfl⟩

theorem bldG_place (H : I.Ok) :
    Sr2lnkrtTuAsHLib I.P I.nl ∧ ∀ j < (sr2lnkrtTuAsTP15H (A.sp I.nl) I.hT).length,
      I.P[I.hT + j]? = (sr2lnkrtTuAsTP15H (A.sp I.nl) I.hT)[j]? := by
  have h1 := sr2lnkrtTuAsWP1_place (Sr2lnkrtTuAsPrefill.prefix_at H.hin)
  exact ⟨⟨h1.1, h1.2.1, h1.2.2.1⟩, h1.2.2.2.2.2.1⟩

theorem bldG_hnE (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hpos : 0 < nE) : nE ≤ I.lim.space := by
  have h := sr2lnkrtTuAsASMT5_cell_lt U.i_Loc U.i_hLst (nE - 1) (by rw [U.hlen]; omega)
  have h2 := H.hlim
  have h3 := U.i_hEND
  omega

structure BldGRes2 (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type where
  mu : ∀ μ1 : ℕ → ℤ, (sr2lnkrtTuAsWP1cMfrDef ((I.mem μ')) (I.scr) (sr2lnkrtTuAsWP3Dpv)) μ1 → Sr2lnkrtTuAsASMBldGMu2 (I.lim.word) (I.lim.space) (I.Zfront) (Tl.Ds) (I.lim) (I.P) (I.dp) ((Sr2lnkrtTuAsPrefill.entry I.hT I.tsz)) (I.PB) (I.D) (I.B0) (sr2lnkrtTuChAE (I.B0) ((I.shape nE))) ((I.shape nE)) (I.PB) (I.steps) (I.geo.Kc) (I.FR) ((I.split.nFam I.steps)) ((I.split.nBlk I.steps)) ((I.geo.PV I.steps)) (I.PA) (((I.numJ) / (I.nP)) + 1) 2 (I.PA) (I.EDG) (I.POOL) ((I.fullQ nE)).numR (I.numJ) (I.nP) (sr2lnkrtTuAsTP13Ex0 (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1))) (U.tau) (Dt.Q0d) (I.hT) μ1 (Dt.Tfr) (A.sp I.nl) (Dt.Λ) (Dt.ks) (Dt.dg) (Dt.Dm)


end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink + linreal)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true


@[expose] public section


/-!
# BLDCPY a: the parameter-block COPY stage (`ModSr2LayNestedKindRamTuAsASMBldCpya`)

Prefix `sr2lnkrtTuAsASMCpy`. Agent BLDCPY, 2026-12-24. New definitions only; no existing file edited.

## ADAPTER TABLE (old statement -> new statement). `Q := polyBound (WP4eS L nc η + 6) (WideK L nc om η) I.ps` (call it `I.Dq`), `Ph := I.PB + Q`, `np = sr2lnkrmNp L.nb 0`
| old | new |
|---|---|
| program: `Rest = QPro ;; rest1` (WP1cRest) | `Rest' = QPro ;; (CpyStage c pSh jX jD jN jB c0 K np ;; rest1)` with `c0 = 2^(WP4eS+6)`, `K = WideK`, `pSh` = NEW helper `sr2lkrtShiftBody` (add to `A.helpers`; `helpers_lookup/prefix` in BldA), `jX..jB = K'+3000..3003` (`K' = WP1K m`) |
| `EZ` wrapper `Body Ld c Rest = Ld ;; ite (nE=0) Empty Rest` | unchanged; instantiate `Rest := Rest'` (the EZ files are generic in `Rest`); `ASMGuard.rest_core` / BldA `rest_eq`: re-prove the pin `ASMEZRest SY = planB.rest` for `Rest'` (one extra `Stmt` node; pins `pFr pB ..` unchanged, `JsFr/JsB` get `Ph` for `P`) |
| `Pro.P` (one field) | TWO fields `P` (= `I.PB`, original block) and `Ph` (= `Ph` above). `P` stays in: `h2 h3 h9 h11 h14 hpa hs hw0 hin hbA hG` (PV run, stage-A values: all UNCHANGED). `Ph` replaces `P` in: `hhdef` (`LayHv B0 z Ph ..`), `hFr`/`hB` (`TP13h0/TP13hB .. Ph ..`), and in `Res.hcode` (`JsFr/JsB .. Ph ..`). `hTie` follows from `hhdef` |
| `Pro.hMfr : ∀ μ1, (∀ a, (a<Scr ∨ Scr+Dpv ≤ a) → μ1 a = μ a) → Mfr μ1` | `∀ μ1, CpyMfr μ1 → Mfr μ1`, `CpyMfr μ1 := (∀ a, (a<Scr ∨ Scr+Dpv ≤ a) ∧ ¬(Ph ≤ a ∧ a < Ph+np) → μ1 a = μ a) ∧ (∀ j<np, μ1 (Ph+j) = μ (PB+j))` (new def `WP1cMfrDef'`); the second conjunct is what gives `FmR.hks` at `Ph` |
| `Pro.hMu : Ext PB D B0 E μ μ4` | unchanged in shape (copy region `[Ph,Ph+np) ⊂ [PB,PB+D)`); chain gives `Ext PB Dq B0 E μ1 μ4`; lemma `cpy_ext_mono` + `Ph+np ≤ PB+D` (`cpy_top`) transfers to `μ` |
| `EZRes` (= WP1cRes minus hcode, plus hnE0) | same new fields `Ph`; time `TM` first arg gets `+ sr2lnkrtTuAsASMCpyT K np` (= `20 K + 28 + 30 np + 10`); depth: no change (the call is at `d+1`, `hd : d+1 < depth` exists) |
| `ASMGLh .. P ..` (`LayHv B0 z P`) | `P := Ph` (`GLa._hhdef` stays `rfl`); `GLa._hs/_hw0/_hEs/_hCs` stay about `P = PB` |
| `BldGMu2 / BldHRes / BldKRes` types: `C R0 R1 h15..h19 hprov`, args `PB D P0` | `D := Dq` in every `Sr2lnkrtTuCtx/FmR/NxFr/TuXz` instance; `P0 := Ph`; the `Mfr` argument `WP1cMfrDef (I.mem μ') I.scr Dpv` := `CpyMfr`; `Ext PB D` outputs weakened by `cpy_ext_mono` |
| `ASMT4_ctx hP : h.P = PB + D'` | `hP : h.P = PB + Dq` (`rfl` for `Ph`), `kB : PB + Dq ≤ h.P` is `le_rfl`, `kS : h.P + kOff + G ≤ S` is `cpy_kS`, `extR : E ≤ h.P + kOff` from `E ≤ PB ≤ Ph` |
| facts about `D` used by stages (`D ≥ np + polyBound s k`, `Ok.spaceD`, `hDpv`) | `Dq ≥ polyBound s0 k0` for every need `polyBound s0 k0` with `s0 ≤ WP4eS+6`, `k0 ≤ WideK` (`cpy_Q_ge`); the extra `np +` slack is gone: re-check consumers of `np + .. ≤ D` that run AFTER the copy (`Ok.hDpv` is only used by the PV run before the copy: unchanged) |
| time constants `cT` | add `sr2lnkrtTuAsASMCpyT WideK np` once (`Tld + 5 + (Tcpy + ..)`) |
| depth | none |

## FINDING 0 (decides the design): the program cannot know `D`
`Case.D = np + (WP4Need (QE.need η) (WP4eS+6) WideK ps).cells` contains `(QE.need η ps).cells`, an ABSTRACT function (only `PolyNeedN`).
A uniform program cannot compute `P' = PB + (D - np)`. It CAN compute `PB + Q` with `Q := polyBound s k ps = 2^s * ∏(p_i+1)^k`
(`s = WP4eS+6`, `k = WideK`), an explicit polynomial of the five frame locals `ps = [N,numR,numI,numJ,2^w]`
(`ps_0 = N` is saved at local `c+24` by the loader; locals `1..4` are preserved; local `0` holds the Ed result, restored by the stage).
NOTE `P' + np = lim.space` does NOT hold
(only `≤`: the slack is `(needE ps).cells`); nothing needs equality.

## Why the stage is placed AFTER `QPro`
Copying first would put the PV window `[Scr,Scr+Dpv)` and `hG` (quantifier `∀ μ'', (∀ a<Scr, μ'' a = μ a)`) in conflict with a base `P' ≥ Scr`, forcing a re-proof of
`TD5c/WP1e_s1/WP1c_meets` with `P'` as PV base. After `QPro` nothing before the stage changes; it reads the original block (below `Scr`), writes `[Ph, Ph+np)`
and sets local `c+0 := Ph` (the header slot).

```
cpyStage c pSh jX jD jN jB c0 K np :=
  set 0 (v (c+24));            -- restore ps_0 = N in local 0 (calls clobber local 0)
  set jX (CpyPoly c0 K);       -- Q = c0 * ∏(ps_i+1)^K
  set jD (v c +' v jX);        -- Ph = PB + Q
  set jN (k np); set jB (k 0);
  call pSh [v jN, v jD, v c, v jB] 0;   -- sr2lkrtShiftBody: DST[j] := SRC[j] - 0
  set c (v jD)                 -- c+0 := Ph
```
`sr2lnkrtTuAsASMCpy_ends`: post `loc c = loc jD = PB+Q`, `loc jX = Q`, `loc jN = np`, `loc jB = loc 0 = 0`, every other local unchanged, `mem (Ph+j) = μ(PB+j)` (`j<np`),
`mem` unchanged outside `[Ph, Ph+np)`. Time `sr2lnkrtTuAsASMCpyT K np = 20 K + 28 + sr2lkrtLoopT np`. Hypotheses to supply: `hpl/h24` (locals `1..4`, `c+24` after `QPro`, from `hS1.hF`),
`hsh` (helper placed), `hw : Q ≤ word` (`hwide`), `htop` (`cpy_top`), `hnpQ`, `hv : ∀ j<np, 0 ≤ μ(PB+j) ≤ word` (RESIDUAL atom: the `Seg`-block cells `sr2lnkraPar` are ≤ word).

## RESIDUAL
`WP1c_meets'` (copy of `WP1ca` `_meets`, lines 428-656): insert `sr2lnkrtTuAsASMCpy_ends` between `WP1e_s1` and `TP13_s2a`; `hS1` must be re-stated for `loc2'` (`hA` index 0 gets `Ph`; `hF`'s exception set gains `{0, c, jX..jB}`), `P -> Ph` in `hhdef hFr hB hbA(0th)`; then `WP1cb Pro/_pro_ends`, `WP1cc Res/_meets_all` primed. Then `Rest'` pins (BldA `rest_eq`, ASMGuard). Not started.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxHeartbeats 8000000

namespace APSPResearch.Modular.SharedRows

open Light

/-! ### The product polynomial `∏ (ps_i + 1)` -/

def sr2lnkrtTuAsASMCpyPi5 (ps : List ℕ) : ℕ :=
  (ps.getD 0 0 + 1) * (ps.getD 1 0 + 1) * (ps.getD 2 0 + 1) * (ps.getD 3 0 + 1) * (ps.getD 4 0 + 1)

theorem sr2lnkrtTuAsASMCpy_prod {ps : List ℕ} (h : ps.length = 5) :
    (ps.map (· + 1)).prod = sr2lnkrtTuAsASMCpyPi5 ps := by
  match ps, h with
  | [a, b, c, d, e], _ => simp [sr2lnkrtTuAsASMCpyPi5]; ring

theorem sr2lnkrtTuAsASMCpy_polyBound {ps : List ℕ} (h : ps.length = 5) (s k : ℕ) :
    polyBound s k ps = 2 ^ s * sr2lnkrtTuAsASMCpyPi5 ps ^ k := by
  unfold polyBound; rw [sr2lnkrtTuAsASMCpy_prod h]

/-- `∏ (loc_i + 1)` over the five frame locals. -/
def sr2lnkrtTuAsASMCpyPi : Expr :=
  (((v 0 +' k 1) *' (v 1 +' k 1)) *' (v 2 +' k 1) *' (v 3 +' k 1)) *' (v 4 +' k 1)

/-- `c * Pi^d`. -/
def sr2lnkrtTuAsASMCpyPoly (c : ℕ) : ℕ → Expr
  | 0 => k c
  | d + 1 => sr2lnkrtTuAsASMCpyPi *' sr2lnkrtTuAsASMCpyPoly c d

def sr2lnkrtTuAsASMCpyBnd (c d : ℕ) (ps : List ℕ) : ℕ := c * sr2lnkrtTuAsASMCpyPi5 ps ^ d

theorem sr2lnkrtTuAsASMCpyPoly_cost (c d : ℕ) :
    (sr2lnkrtTuAsASMCpyPoly c d).cost = 20 * d + 1 := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [sr2lnkrtTuAsASMCpyPoly, sr2lnkrtTuAsASMCpyPi, Expr.cost, ih]; ring

theorem sr2lnkrtTuAsASMCpyPi_val {σ : State} {ps : List ℕ} (h : ∀ i < 5, σ.loc i = (ps.getD i 0 : ℤ)) :
    sr2lnkrtTuAsASMCpyPi.val σ = (sr2lnkrtTuAsASMCpyPi5 ps : ℤ) := by
  simp only [sr2lnkrtTuAsASMCpyPi, Expr.val, Op.eval, h 0 (by norm_num), h 1 (by norm_num),
    h 2 (by norm_num), h 3 (by norm_num), h 4 (by norm_num), sr2lnkrtTuAsASMCpyPi5]
  push_cast; ring

theorem sr2lnkrtTuAsASMCpyPoly_val {σ : State} {ps : List ℕ} (h : ∀ i < 5, σ.loc i = (ps.getD i 0 : ℤ))
    (c d : ℕ) : (sr2lnkrtTuAsASMCpyPoly c d).val σ = (sr2lnkrtTuAsASMCpyBnd c d ps : ℤ) := by
  induction d with
  | zero => simp [sr2lnkrtTuAsASMCpyPoly, Expr.val, sr2lnkrtTuAsASMCpyBnd]
  | succ d ih =>
    simp only [sr2lnkrtTuAsASMCpyPoly, Expr.val, Op.eval, ih, sr2lnkrtTuAsASMCpyPi_val h, sr2lnkrtTuAsASMCpyBnd]
    push_cast; ring

theorem sr2lnkrtTuAsASMCpyPi5_pos (ps : List ℕ) : 1 ≤ sr2lnkrtTuAsASMCpyPi5 ps := by
  unfold sr2lnkrtTuAsASMCpyPi5
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)) (by omega)

theorem sr2lnkrtTuAsASMCpyPi_safe {lim : Limits} {σ : State} {ps : List ℕ}
    (h : ∀ i < 5, σ.loc i = (ps.getD i 0 : ℤ)) (hw : (sr2lnkrtTuAsASMCpyPi5 ps : ℤ) ≤ lim.word) :
    sr2lnkrtTuAsASMCpyPi.Safe lim σ := by
  have e0 := h 0 (by norm_num); have e1 := h 1 (by norm_num); have e2 := h 2 (by norm_num)
  have e3 := h 3 (by norm_num); have e4 := h 4 (by norm_num)
  have hpos := sr2lnkrtTuAsASMCpyPi5_pos ps
  unfold sr2lnkrtTuAsASMCpyPi5 at hw hpos
  generalize ps.getD 0 0 = a at *
  generalize ps.getD 1 0 = b at *
  generalize ps.getD 2 0 = c at *
  generalize ps.getD 3 0 = d at *
  generalize ps.getD 4 0 = e at *
  have dv : ∀ x y : ℕ, x * y = (a + 1) * (b + 1) * (c + 1) * (d + 1) * (e + 1) → ((x : ℕ) : ℤ) ≤ lim.word := by
    intro x y hxy
    refine le_trans ?_ hw
    exact_mod_cast Nat.le_of_dvd hpos ⟨y, hxy.symm⟩
  have f0 := dv (a + 1) ((b + 1) * (c + 1) * (d + 1) * (e + 1)) (by ring)
  have f1 := dv (b + 1) ((a + 1) * (c + 1) * (d + 1) * (e + 1)) (by ring)
  have f2 := dv (c + 1) ((a + 1) * (b + 1) * (d + 1) * (e + 1)) (by ring)
  have f3 := dv (d + 1) ((a + 1) * (b + 1) * (c + 1) * (e + 1)) (by ring)
  have f4 := dv (e + 1) ((a + 1) * (b + 1) * (c + 1) * (d + 1)) (by ring)
  have g2 := dv ((a + 1) * (b + 1)) ((c + 1) * (d + 1) * (e + 1)) (by ring)
  have g3 := dv ((a + 1) * (b + 1) * (c + 1)) ((d + 1) * (e + 1)) (by ring)
  have g4 := dv ((a + 1) * (b + 1) * (c + 1) * (d + 1)) (e + 1) (by ring)
  have g5 := dv ((a + 1) * (b + 1) * (c + 1) * (d + 1) * (e + 1)) 1 (by ring)
  have f1' := dv 1 ((a + 1) * (b + 1) * (c + 1) * (d + 1) * (e + 1)) (by ring)
  push_cast at f0 f1 f2 f3 f4 g2 g3 g4 g5 f1'
  simp only [sr2lnkrtTuAsASMCpyPi, Expr.Safe, Expr.val, Op.eval, e0, e1, e2, e3, e4]
  have np : ∀ x : ℤ, 0 ≤ x → x ≤ lim.word → |x| ≤ lim.word := fun x h0 h1 => by rw [abs_of_nonneg h0]; exact h1
  repeat' apply And.intro
  all_goals first
    | trivial
    | (apply np <;> first | positivity | assumption)
    | assumption

theorem sr2lnkrtTuAsASMCpyPoly_safe {lim : Limits} {σ : State} {ps : List ℕ}
    (h : ∀ i < 5, σ.loc i = (ps.getD i 0 : ℤ)) (c d : ℕ) (hc : 1 ≤ c)
    (hw : (sr2lnkrtTuAsASMCpyBnd c d ps : ℤ) ≤ lim.word) :
    (sr2lnkrtTuAsASMCpyPoly c d).Safe lim σ := by
  have hpos := sr2lnkrtTuAsASMCpyPi5_pos ps
  induction d with
  | zero => simpa [sr2lnkrtTuAsASMCpyPoly, sr2lnkrtTuAsASMCpyBnd, Expr.Safe] using hw
  | succ d ih =>
    have hm : sr2lnkrtTuAsASMCpyBnd c d ps ≤ sr2lnkrtTuAsASMCpyBnd c (d + 1) ps := by
      unfold sr2lnkrtTuAsASMCpyBnd
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hpos (by omega))
    have hp1 : sr2lnkrtTuAsASMCpyPi5 ps ≤ sr2lnkrtTuAsASMCpyBnd c (d + 1) ps := by
      unfold sr2lnkrtTuAsASMCpyBnd
      calc sr2lnkrtTuAsASMCpyPi5 ps = 1 * sr2lnkrtTuAsASMCpyPi5 ps ^ 1 := by ring
        _ ≤ c * sr2lnkrtTuAsASMCpyPi5 ps ^ (d + 1) := Nat.mul_le_mul hc (Nat.pow_le_pow_right hpos (by omega))
    have hw' : (sr2lnkrtTuAsASMCpyBnd c d ps : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hm) hw
    refine ⟨sr2lnkrtTuAsASMCpyPi_safe h (le_trans (by exact_mod_cast hp1) hw), ih hw', ?_⟩
    show |sr2lnkrtTuAsASMCpyPi.val σ * (sr2lnkrtTuAsASMCpyPoly c d).val σ| ≤ lim.word
    rw [sr2lnkrtTuAsASMCpyPi_val h, sr2lnkrtTuAsASMCpyPoly_val h, abs_of_nonneg (by positivity)]
    refine le_trans (le_of_eq ?_) hw
    unfold sr2lnkrtTuAsASMCpyBnd; push_cast; ring

/-! ### Arithmetic facts (item 4) -/

/-- `kOff + G = np` for the block of `nb` levels (`kOff = sr2lnkrmM nb + 32`, `G = nb`, `np = sr2lnkrmNp nb 0`). -/
theorem sr2lnkrtTuAsASMCpy_kOff_G (nb : ℕ) : sr2lnkrmM nb + 32 + nb = sr2lnkrmNp nb 0 := by
  unfold sr2lnkrmNp sr2lnkrmX sr2lnkrmM; omega

/-- `Q := polyBound s k ps` is at most the cells of the Tu need, so `PB + Q + np ≤ PB + D`. -/
theorem sr2lnkrtTuAsASMCpy_Q_le_cells (needE : List ℕ → Need) (s k : ℕ) (ps : List ℕ) :
    polyBound s k ps ≤ (sr2lnkrtTuAsWP4Need needE s k ps).cells := by
  simp [sr2lnkrtTuAsWP4Need, sr2lnkraAdd, sr2lnkrtTuAsWP4Own]

theorem sr2lnkrtTuAsASMCpy_top (needE : List ℕ → Need) (s k : ℕ) (ps : List ℕ) (PB np D : ℕ)
    (hD : D = sr2lnkrtTuAsASMSpaceD needE s k ps np) :
    PB + polyBound s k ps + np ≤ PB + D := by
  have := sr2lnkrtTuAsASMCpy_Q_le_cells needE s k ps
  unfold sr2lnkrtTuAsASMSpaceD at hD
  omega

/-- `P' + kOff + G ≤ lim.space` (kS of `Sr2lnkrtTuFmR`) and `PB + Q ≤ P'` (kB) at `P' = PB + Q`. -/
theorem sr2lnkrtTuAsASMCpy_kS (needE : List ℕ → Need) (s k : ℕ) (ps : List ℕ) (PB nb D S : ℕ)
    (hD : D = sr2lnkrtTuAsASMSpaceD needE s k ps (sr2lnkrmNp nb 0)) (hS : S = PB + D) :
    (PB + polyBound s k ps) + (sr2lnkrmM nb + 32) + nb ≤ S ∧ PB + polyBound s k ps ≤ PB + polyBound s k ps := by
  have := sr2lnkrtTuAsASMCpy_top needE s k ps PB (sr2lnkrmNp nb 0) D hD
  have h2 := sr2lnkrtTuAsASMCpy_kOff_G nb
  exact ⟨by omega, le_rfl⟩

/-- `np ≤ Q`: the block fits below `P'` (`SRC + np ≤ DST`). -/
theorem sr2lnkrtTuAsASMCpy_np_le_Q {ps : List ℕ} (h5 : ps.length = 5) {np : ℕ} (hN : np ≤ ps.getD 0 0)
    (s k : ℕ) (hk : 1 ≤ k) : np ≤ polyBound s k ps := by
  rw [sr2lnkrtTuAsASMCpy_polyBound h5]
  have hpos := sr2lnkrtTuAsASMCpyPi5_pos ps
  have h0 : ps.getD 0 0 + 1 ≤ sr2lnkrtTuAsASMCpyPi5 ps := by
    unfold sr2lnkrtTuAsASMCpyPi5
    exact Nat.le_of_dvd (by unfold sr2lnkrtTuAsASMCpyPi5 at hpos; omega)
      ⟨(ps.getD 1 0 + 1) * (ps.getD 2 0 + 1) * (ps.getD 3 0 + 1) * (ps.getD 4 0 + 1), by ring⟩
  have h1 : sr2lnkrtTuAsASMCpyPi5 ps ≤ sr2lnkrtTuAsASMCpyPi5 ps ^ k := by
    calc sr2lnkrtTuAsASMCpyPi5 ps = sr2lnkrtTuAsASMCpyPi5 ps ^ 1 := by ring
      _ ≤ _ := Nat.pow_le_pow_right hpos hk
  have h2 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  calc np ≤ sr2lnkrtTuAsASMCpyPi5 ps ^ k := by omega
    _ = 1 * sr2lnkrtTuAsASMCpyPi5 ps ^ k := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h2



/-! ### The stage -/

def sr2lnkrtTuAsASMCpyStage (c pSh jX jD jN jB c0 K np : ℕ) : Stmt :=
  Stmt.set 0 (v (c + 24)) ;; (Stmt.set jX (sr2lnkrtTuAsASMCpyPoly c0 K) ;; (Stmt.set jD (v c +' v jX) ;;
    (Stmt.set jN (k np) ;; (Stmt.set jB (k 0) ;;
      (Stmt.call pSh [v jN, v jD, v c, v jB] 0 ;; (Stmt.set c (v jD) ;; (Stmt.set jX (k 0) ;; (Stmt.set jD (k 0) ;;
        (Stmt.set jN (k 0) ;; Stmt.set jB (k 0))))))))))

/-- Time of the stage (the exact count is `20 K + 18 + sr2lkrtLoopT np`). -/
def sr2lnkrtTuAsASMCpyT (K np : ℕ) : ℕ := 20 * K + 36 + sr2lkrtLoopT np

theorem sr2lnkrtTuAsASMCpy_ends {lim : Limits} {P : Program} {d c pSh jX jD jN jB c0 K np PB : ℕ}
    {loc μ : ℕ → ℤ} {ps : List ℕ}
    (hps5 : ps.length = 5) (hpl : ∀ i, 1 ≤ i → i < 5 → loc i = (ps.getD i 0 : ℤ))
    (h24 : loc (c + 24) = (ps.getD 0 0 : ℤ)) (hP : loc c = (PB : ℤ)) (hc : 5 ≤ c)
    (hjX : 5 ≤ jX ∧ jX ≠ c ∧ jX ≠ c + 24) (hjD : 5 ≤ jD ∧ jD ≠ c ∧ jD ≠ c + 24)
    (hjN : 5 ≤ jN ∧ jN ≠ c ∧ jN ≠ c + 24) (hjB : 5 ≤ jB ∧ jB ≠ c ∧ jB ≠ c + 24)
    (hXD : jX ≠ jD) (hXN : jX ≠ jN) (hXB : jX ≠ jB) (hDN : jD ≠ jN) (hDB : jD ≠ jB) (hNB : jN ≠ jB)
    (hsh : P[pSh]? = some sr2lkrtShiftBody) (hd : d < lim.depth)
    (hc1 : 1 ≤ c0) (hw : ((sr2lnkrtTuAsASMCpyBnd c0 K ps : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hnpQ : np ≤ sr2lnkrtTuAsASMCpyBnd c0 K ps)
    (htop : PB + sr2lnkrtTuAsASMCpyBnd c0 K ps + np ≤ lim.space)
    (hv : ∀ j < np, 0 ≤ μ (PB + j) ∧ μ (PB + j) ≤ lim.word)
    (hz : loc jX = 0 ∧ loc jD = 0 ∧ loc jN = 0 ∧ loc jB = 0) :
    Ends lim P d (sr2lnkrtTuAsASMCpyStage c pSh jX jD jN jB c0 K np) ⟨loc, μ⟩ (sr2lnkrtTuAsASMCpyT K np)
      (fun σ => σ.loc c = ((PB + sr2lnkrtTuAsASMCpyBnd c0 K ps : ℕ) : ℤ) ∧ σ.loc 0 = 0 ∧
        (∀ x, x ≠ 0 → x ≠ c → σ.loc x = loc x) ∧
        (∀ j < np, σ.mem (PB + sr2lnkrtTuAsASMCpyBnd c0 K ps + j) = μ (PB + j)) ∧
        (∀ x, x < PB + sr2lnkrtTuAsASMCpyBnd c0 K ps ∨ PB + sr2lnkrtTuAsASMCpyBnd c0 K ps + np ≤ x → σ.mem x = μ x)) := by
  set Q := sr2lnkrtTuAsASMCpyBnd c0 K ps with hQ
  have hw0 : (0 : ℤ) ≤ lim.word := le_trans (by positivity) hsw
  have hsp : ((PB + Q + np : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast htop) hsw
  obtain ⟨hX5, hXc, hXc24⟩ := hjX
  obtain ⟨hD5, hDc, hDc24⟩ := hjD
  obtain ⟨hN5, hNc, hNc24⟩ := hjN
  obtain ⟨hB5, hBc, hBc24⟩ := hjB
  have e1 : c ≠ jX := Ne.symm hXc
  have e2 : c ≠ jD := Ne.symm hDc
  have e3 : c ≠ jN := Ne.symm hNc
  have e4 : c ≠ jB := Ne.symm hBc
  have e5 : c ≠ 0 := by omega
  have e6 : jD ≠ 0 := by omega
  have e7 : jX ≠ 0 := by omega
  have e8 : jN ≠ 0 := by omega
  have e9 : jB ≠ 0 := by omega
  have f1 : jD ≠ jX := Ne.symm hXD
  have f2 : jN ≠ jX := Ne.symm hXN
  have f3 : jB ≠ jX := Ne.symm hXB
  have f4 : jN ≠ jD := Ne.symm hDN
  have f5 : jB ≠ jD := Ne.symm hDB
  have f6 : jB ≠ jN := Ne.symm hNB
  unfold sr2lnkrtTuAsASMCpyStage sr2lnkrtTuAsASMCpyT
  -- set 0 := N
  refine Ends.seq 2 (20 * K + 28 + sr2lkrtLoopT np - 2) (Ends.set (by simp [Expr.Safe]) (by simp [Expr.cost]) ?_) (by omega)
  have hl1 : ∀ i < 5, (Function.update loc 0 ((v (c + 24)).val (⟨loc, μ⟩ : State)) : ℕ → ℤ) i = (ps.getD i 0 : ℤ) := by
    intro i hi
    by_cases h0 : i = 0
    · subst h0; simp [Expr.val, h24]
    · rw [Function.update_of_ne h0]; exact hpl i (by omega) hi
  -- set jX := Q
  refine Ends.seq (20 * K + 2) (20 * K + 28 + sr2lkrtLoopT np - 2 - (20 * K + 2))
    (Ends.set (σ := ⟨Function.update loc 0 ((v (c + 24)).val (⟨loc, μ⟩ : State)), μ⟩)
      (sr2lnkrtTuAsASMCpyPoly_safe (σ := ⟨Function.update loc 0 ((v (c + 24)).val (⟨loc, μ⟩ : State)), μ⟩) hl1 c0 K hc1 hw)
      (by simp [sr2lnkrtTuAsASMCpyPoly_cost]) ?_) (by omega)
  rw [sr2lnkrtTuAsASMCpyPoly_val (σ := ⟨Function.update loc 0 ((v (c + 24)).val (⟨loc, μ⟩ : State)), μ⟩) hl1]
  -- set jD := PB + Q
  refine Ends.seq 4 (20 * K + 28 + sr2lkrtLoopT np - 2 - (20 * K + 2) - 4) (Ends.set ?_ (by simp [Expr.cost]) ?_) (by omega)
  · simp only [Expr.Safe, Expr.val, Op.eval]
    simp only [Function.update_of_ne e1, Function.update_of_ne (show c ≠ 0 by omega),
      Function.update_self, hP, true_and, trivial]
    rw [abs_of_nonneg (by positivity)]; push_cast at hsp ⊢; linarith [Int.natCast_nonneg Q, Int.natCast_nonneg np]
  refine Ends.mono (T := 2 + 2 + (sr2lkrtLoopT np + 16)) ?_ (by omega) (fun _ h => h)
  have hnw : (np : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : np ≤ lim.space)) hsw
  refine Ends.seq 2 (2 + (sr2lkrtLoopT np + 16)) (Ends.set (by simpa [Expr.Safe] using hnw) (by simp [Expr.cost]) ?_) (by omega)
  refine Ends.seq 2 (sr2lkrtLoopT np + 16) (Ends.set (by simpa [Expr.Safe] using hw0) (by simp [Expr.cost]) ?_) (by omega)
  have hsh' := sr2lkrtShift_meets (lim := lim) (P := P) (p := pSh) (d := d + 1) hsh (μ := μ) (n := np)
    (DST := PB + Q) (SRC := PB) (b := 0) (by omega) hsw (by omega) ⟨le_rfl, hw0⟩ (by simpa using hv)
  refine Ends.callThen (vals := [(np : ℤ), ((PB + Q : ℕ) : ℤ), (PB : ℤ), 0]) hsh' ?_ ⟨?_, ?_⟩ hd (by simp [Expr.cost]; omega)
  · rintro r μ' ⟨hr, hμ1, hμ2⟩
    refine Ends.seq 2 8 (Ends.set (by simp [Expr.Safe]) (by simp [Expr.cost]) ?_) (by simp [Expr.cost]; omega)
    refine Ends.seq 2 6 (Ends.set (by simpa [Expr.Safe] using hw0) (by simp [Expr.cost]) ?_) (by omega)
    refine Ends.seq 2 4 (Ends.set (by simpa [Expr.Safe] using hw0) (by simp [Expr.cost]) ?_) (by omega)
    refine Ends.seq 2 2 (Ends.set (by simpa [Expr.Safe] using hw0) (by simp [Expr.cost]) ?_) (by omega)
    refine Ends.set (by simpa [Expr.Safe] using hw0) (by simp [Expr.cost]) ?_
    simp only [Expr.val]
    obtain ⟨hz1, hz2, hz3, hz4⟩ := hz
    simp only [Function.update_apply, Op.eval, e1, e2, e3, e4, e5, e6, e7, e8, e9, f1, f2, f3, f4, f5, f6, hXc, hDc, hNc, hBc,
      hXD, hXN, hXB, hDN, hDB, hNB, ← hQ, if_false, if_true, hP, hr, eq_self_iff_true, Nat.cast_add, ne_eq, not_false_eq_true,
      ite_true, ite_false]
    refine ⟨by simp [Ne.symm hXc, Ne.symm hDc, Ne.symm hNc, Ne.symm hBc], by simp [Ne.symm e5, Ne.symm e6, Ne.symm e7, Ne.symm e8, Ne.symm e9], ?_, ?_, hμ2⟩
    · intro x h0 hxc
      by_cases a1 : x = jX
      · subst a1; simp [hz1]
      by_cases a2 : x = jD
      · subst a2; simp [hz2]
      by_cases a3 : x = jN
      · subst a3; simp [hz3]
      by_cases a4 : x = jB
      · subst a4; simp [hz4]
      simp [a1, a2, a3, a4, h0, hxc]
    · exact fun j hj => by simpa using hμ1 j hj
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> trivial
  · simp only [List.map_cons, List.map_nil, Expr.val, Function.update_apply, Op.eval, e1, e2, e3, e4, e5, e6, e7, e8, e9, f1, f2, f3, f4, f5, f6,
      hXc, hDc, hNc, hBc, hXD, hXN, hXB, hDN, hDB, hNB, ← hQ, if_false, if_true, hP]
    simp

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (CSE: depth-sharing compression of theorem proofs)
set_option cse true
set_option cse.minSize 8

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# BLDCPY b: `WP1e_s1` with the copy stage inserted (`ModSr2LayNestedKindRamTuAsASMBldCpyb`)

Prefix `sr2lnkrtTuAsASMCpy`. `sr2lnkrtTuAsASMCpy_s1` = `sr2lnkrtTuAsWP1e_s1` with program `QPro ;; (CpyStage ;; (Sets ;; Call ;; QP2 ;; rest))`:
`P` (orig block) stays in `h2..hin hG hs hw0`; `Ph = P + Bnd` replaces `P` in `hFr`, the front-call locals `TP12FrJs .. TP13h0 .. Ph ..` and in the
post state `TP13S1 .. Ph ..`; `hMfr` takes the copy-aware memory class (`outside window and outside [Ph,Ph+np)`, plus `μ1 (Ph+j) = μ (P+j)`).
Time: original + `sr2lnkrtTuAsASMCpyT K0 np`.
-/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Light

set_option maxHeartbeats 16000000 in
theorem sr2lnkrtTuAsASMCpy_s1 {lim : Limits} {P' : Program} {d : ℕ} {μ loc : ℕ → ℤ}
    (c M P numJ nP pO Scr t Kc nTg nF nB PA PV pdiv ppv iDiv iPow iLog Dpv Tpv : ℕ) (Ph pSh jX jD jN jB c0' K0 np : ℕ) (ps : List ℕ) {ePV : Sr2lnkrexE}
    (hpd : P'[pdiv]? = some (sr2lnkrtTuAsTDPDivBody iDiv iPow iLog))
    (hpp : P'[ppv]? = some (sr2lnkrexBody 3 2 iDiv iPow iLog ePV))
    (hdiv : P'[iDiv]? = some srDivNatBody) (hpow : P'[iPow]? = some paPow2Body)
    (hlog : P'[iLog]? = some srLog2Body)
    (h2 : μ (P + (M + 2)) = t) (h3 : μ (P + (M + 3)) = Kc) (h9 : μ (P + (M + 9)) = nTg)
    (h11 : μ (P + (M + 11)) = nF) (h14 : μ (P + (M + 14)) = nB) (hpa : μ (P + 3) = PA)
    (hs : P + (M + 14) < lim.space) (hw0 : ((P + (M + 14) : ℕ) : ℤ) ≤ lim.word)
    (hwt : (t : ℤ) ≤ lim.word) (hwK : (Kc : ℤ) ≤ lim.word) (hwT : (nTg : ℤ) ≤ lim.word)
    (hwF : (nF : ℤ) ≤ lim.word) (hwB : ((3 * nB : ℕ) : ℤ) ≤ lim.word) (hwA : (PA : ℤ) ≤ lim.word)
    (hnF : 1 ≤ nF) (hnP : 1 ≤ nP) (hPA : 1 ≤ PA) (hnJ : (numJ : ℤ) ≤ lim.word) (hnPw : (nP : ℤ) ≤ lim.word) (hpO : (pO : ℤ) ≤ lim.word)
    (hScr : (Scr : ℤ) ≤ lim.word)
    (hW1 : ((16 * (nTg + nF + 2) : ℕ) : ℤ) ≤ lim.word) (hW2 : ((16 * (numJ + nP + 2) : ℕ) : ℤ) ≤ lim.word)
    (hw1 : (((numJ / nP + 1) * PA : ℕ) : ℤ) ≤ lim.word) (hw2 : ((nF * (nTg / nF) : ℕ) : ℤ) ≤ lim.word)
    (hw3 : ((numJ / nP + 1 : ℕ) : ℤ) ≤ lim.word) (hw4 : (2 : ℤ) ≤ lim.word)
    (hsp : Scr + (3 + sr2lnkrtTuAsTDPDivD) ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hd : d + 1 < lim.depth)
    (hG : ∀ μ'' : ℕ → ℤ, (∀ a < Scr, μ'' a = μ a) →
      Sr2lnkrexG lim.word lim.space Scr Dpv (sr2lnkrtEdIn Scr [(P : ℤ), t, Scr] μ'') ePV [P, t, Scr] PV Tpv)
    (hD : 3 + sr2lnkrexDep ePV ≤ Dpv) (hDdiv : 3 + sr2lnkrtTuAsTDPDivD ≤ Dpv) (hspP : Scr + Dpv ≤ lim.space)
    (hin : ∀ i < 4, loc (c + i) = (sr2lnkrtTuAsTDPRdVals P numJ nP Scr t Kc nTg nF nB PA).getD i 0)
    (EDG nE CLS nT TUP N B0 : ℕ) (z : Sr2lnkrtTuSz)
    (hz1 : z.nT = nT) (hz2 : z.nE = nE) (hz3 : z.nW = 3 * nB) (hz7 : z.nInv = (numJ / nP + 1) * PA) (hz8 : z.nI = nTg / nF)
    (hz9 : z.nMK = nF * (nTg / nF))
    (hB0 : B0 = TUP + 1 + 16 * nT) (hwL : (sr2lnkrtTuLayEnd B0 z : ℤ) ≤ lim.word)
    (h16 : (16 : ℤ) ≤ lim.word)
    (hlE : loc (c + 19) = EDG) (hlU : loc (c + 23) = TUP) (hlN : loc (c + 24) = N)
    (h1 : 1 ≤ EDG) (hEs : EDG < lim.space) (hCs : CLS < lim.space) (hw1' : (1 : ℤ) ≤ lim.word)
    (hwE : (EDG : ℤ) ≤ lim.word) (hE : μ EDG = nE) (hC : μ (EDG - 1) = CLS) (hT : μ CLS = nT)
    (hwnE : (nE : ℤ) ≤ lim.word) (hwC : (CLS : ℤ) ≤ lim.word) (hwT' : (nT : ℤ) ≤ lim.word)
    (hEDs : EDG < Scr) (hCLSs : CLS < Scr)
    (hspO : sr2lnkrtTuLayOJ B0 z + z.nT < lim.space)
    (c0 : 0 < c) (pFr : ℕ) (Tfr : ℕ) (Mfr Mb : (ℕ → ℤ) → Prop)
    (jFR jPOOL jPB K2 PB FR POOL numR hb : ℕ) (Q0 : Sr2lnkrtTuAsTLFDat) (qf : ℕ → ℕ)
    (hjF : 0 < jFR ∧ (jFR < c ∨ c + 170 ≤ jFR)) (hjO : 0 < jPOOL ∧ (jPOOL < c ∨ c + 170 ≤ jPOOL))
    (hjB : 0 < jPB ∧ (jPB < c ∨ c + 170 ≤ jPB)) (hK2 : c + 170 ≤ K2) (hFK : jFR < K2) (hOK : jPOOL < K2) (hBK : jPB < K2)
    (hFRv : loc jFR = FR) (hPOv : loc jPOOL = POOL) (hPBv : loc jPB = PB) (hR : loc (c + 125) = numR)
    (hzg : z.nTg = nTg)
    (hzI0 : ∀ x, c + 85 ≤ x → x < c + 170 → (∀ k ∈ [125, 126, 127, 128, 129, 130, 131, 132, 162], x ≠ c + k) → loc x = 0)
    (hzS : ∀ i < 30, i ∉ sr2lnkrtTuAsTDQKnown → loc (c + 55 + i) = 0)
    (hbL0 : ∀ i < 30, 0 ≤ (sr2lnkrtTuAsTDPLayVals B0 (sr2lnkrtTuAsTP13z0 z)).getD i 0 ∧
      (sr2lnkrtTuAsTDPLayVals B0 (sr2lnkrtTuAsTP13z0 z)).getD i 0 + 16 ≤ lim.word)
    (hMfr : ∀ μ1 : ℕ → ℤ, (∀ a, (a < Scr ∨ Scr + Dpv ≤ a) → ¬(Ph ≤ a ∧ a < Ph + np) → μ1 a = μ a) →
      (∀ j < np, μ1 (Ph + j) = μ (P + j)) → Mfr μ1)
    (hFr : ∀ μ1, Mfr μ1 → ∀ args : List ℤ,
      Sr2lnkrtTuAsTP12FrOk PB B0 EDG (sr2lnkrtTuAsTP13z0 z)
        (sr2lnkrtTuAsTLFL B0 (sr2lnkrtTuAsTP13z0 z)
          (sr2lnkrtTuAsTP13h0 B0 z Ph t Kc FR nF nB PV PA numJ nP EDG POOL numR (sr2lnkrtTuAsTP13Ex0 N nE EDG CLS (nTg / nF) nP pO))
          hb Q0 qf) args →
      Meets lim P' pFr (d + 1) args μ1 Tfr (fun r μ2 => r = 0 ∧ Mb μ2))
    (hMb : ∀ μ2, Mb μ2 → μ2 (sr2lnkrtTuLayOW B0 + z.nT) = z.totW ∧ μ2 (sr2lnkrtTuLayON B0 z + z.nT) = z.totN ∧
      μ2 (sr2lnkrtTuLayOJ B0 z + z.nT) = z.totJ)
    (hc5 : 5 ≤ c) (hps5 : ps.length = 5) (hpl : ∀ i, 1 ≤ i → i < 5 → loc i = (ps.getD i 0 : ℤ)) (hNps : N = ps.getD 0 0)
    (hScrE : Scr = P + np) (hPh : Ph = P + sr2lnkrtTuAsASMCpyBnd c0' K0 ps)
    (hjX : c + 85 ≤ jX ∧ (jX < K2 ∨ K2 + 304 ≤ jX) ∧ loc jX = 0) (hjD : c + 85 ≤ jD ∧ (jD < K2 ∨ K2 + 304 ≤ jD) ∧ loc jD = 0)
    (hjN : c + 85 ≤ jN ∧ (jN < K2 ∨ K2 + 304 ≤ jN) ∧ loc jN = 0) (hjB' : c + 85 ≤ jB ∧ (jB < K2 ∨ K2 + 304 ≤ jB) ∧ loc jB = 0)
    (hXD : jX ≠ jD) (hXN : jX ≠ jN) (hXB : jX ≠ jB) (hDN : jD ≠ jN) (hDB : jD ≠ jB) (hNB : jN ≠ jB)
    (hsh : P'[pSh]? = some sr2lkrtShiftBody) (hc1 : 1 ≤ c0')
    (hwBnd : ((sr2lnkrtTuAsASMCpyBnd c0' K0 ps : ℕ) : ℤ) ≤ lim.word)
    (hnpQ : np ≤ sr2lnkrtTuAsASMCpyBnd c0' K0 ps)
    (htop : P + sr2lnkrtTuAsASMCpyBnd c0' K0 ps + np ≤ lim.space)
    (hv : ∀ j < np, 0 ≤ μ (P + j) ∧ μ (P + j) ≤ lim.word)
    {rest : Stmt} {T2 : ℕ} {Q : State → Prop}
    (ht : ∀ (loc2 μ2 : ℕ → ℤ), Sr2lnkrtTuAsTP13S1 c K2 Ph numJ nP Scr t Kc nTg nF nB PA PV nE CLS nT EDG N pO B0 z loc loc2 →
      Mb μ2 → Ends lim P' d rest ⟨loc2, μ2⟩ T2 Q) :
    Ends lim P' d (sr2lnkrtTuAsTDQPro c M pdiv ppv pO ;; (sr2lnkrtTuAsASMCpyStage c pSh jX jD jN jB c0' K0 np ;; (sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsTP12Sets c K2) ;;
      (sr2lnkrtTuAsTDCall pFr (sr2lnkrtTuAsTP12FrJs c jFR jPOOL jPB K2 B0 (sr2lnkrtTuAsTP13z0 z)
        (sr2lnkrtTuAsTP13h0 B0 z Ph t Kc FR nF nB PV PA numJ nP EDG POOL numR (sr2lnkrtTuAsTP13Ex0 N nE EDG CLS (nTg / nF) nP pO))) ;;
      (sr2lnkrtTuAsTDQP2 (c + 25) ;; rest))))) ⟨loc, μ⟩
      (((60 + (75 + sr2lnkrexmLdT nTg nF) + (75 + sr2lnkrexmLdT numJ nP) + 30 + (45 + Tpv)) + 371) + sr2lnkrtTuAsASMCpyT K0 np + 1500 +
        ((sr2lnkrtTuAsTP12FrJs c jFR jPOOL jPB K2 B0 (sr2lnkrtTuAsTP13z0 z)
        (sr2lnkrtTuAsTP13h0 B0 z Ph t Kc FR nF nB PV PA numJ nP EDG POOL numR (sr2lnkrtTuAsTP13Ex0 N nE EDG CLS (nTg / nF) nP pO))).length + 2 + Tfr) + 280 + T2) Q := by

  have hmono : sr2lnkrtTuLayEnd B0 (sr2lnkrtTuAsTP13z0 z) ≤ sr2lnkrtTuLayEnd B0 z := by
    simp only [sr2lnkrtTuLayEnd, sr2lnkrtTuLayJOF, sr2lnkrtTuLayINV, sr2lnkrtTuLayVOF, sr2lnkrtTuLayRCL, sr2lnkrtTuLayMKX,
      sr2lnkrtTuLayMKT, sr2lnkrtTuLayNB, sr2lnkrtTuLayWB, sr2lnkrtTuLayDWE, sr2lnkrtTuLayCk1, sr2lnkrtTuLayCd, sr2lnkrtTuLayCl,
      sr2lnkrtTuLayCb, sr2lnkrtTuLayCk, sr2lnkrtTuLayCx, sr2lnkrtTuLayREP, sr2lnkrtTuLayOJ, sr2lnkrtTuLayON, sr2lnkrtTuLayOW,
      sr2lnkrtTuAsTP13z0]
    have := Nat.zero_le z.totW
    have := Nat.zero_le z.totN
    have := Nat.zero_le z.totJ
    have a1 : z.nW * 0 ≤ z.nW * z.totW := Nat.mul_le_mul_left _ (Nat.zero_le _)
    have a2 : z.nW * 0 ≤ z.nW * z.totN := Nat.mul_le_mul_left _ (Nat.zero_le _)
    have a3 : z.nI * 0 ≤ z.nI * z.totW := Nat.mul_le_mul_left _ (Nat.zero_le _)
    generalize z.nW * z.totW = p2 at *
    generalize z.nW * z.totN = p3 at *
    generalize z.nI * z.totW = p4 at *
    omega
  have hwL0 : (sr2lnkrtTuLayEnd B0 (sr2lnkrtTuAsTP13z0 z) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hmono) hwL
  refine Ends.mono (T := ((60 + (75 + sr2lnkrexmLdT nTg nF) + (75 + sr2lnkrexmLdT numJ nP) + 30 + (45 + Tpv)) + 371) +
        (sr2lnkrtTuAsASMCpyT K0 np + (1500 + (((sr2lnkrtTuAsTP12FrJs c jFR jPOOL jPB K2 B0 (sr2lnkrtTuAsTP13z0 z)
        (sr2lnkrtTuAsTP13h0 B0 z Ph t Kc FR nF nB PV PA numJ nP EDG POOL numR (sr2lnkrtTuAsTP13Ex0 N nE EDG CLS (nTg / nF) nP pO))).length + 2 + Tfr) + (280 + T2))))) ?_ (by omega) fun _ h => h
  refine sr2lnkrtTuAsTD15_seq ?_
  refine sr2lnkrtTuAsWP1e_pro c M P numJ nP pO Scr t Kc nTg nF nB PA PV pdiv ppv iDiv iPow iLog Dpv Tpv hpd hpp hdiv hpow hlog
    h2 h3 h9 h11 h14 hpa hs hw0 hwt hwK hwT hwF hwB hwA hnF hnP hPA hnJ hnPw hpO hScr hW1 hW2 hw1 hw2 hw3 hw4 hsp hsw hd
    hG hD hDdiv hspP hin EDG nE CLS nT TUP N B0 (sr2lnkrtTuAsTP13z0 z) hz1 hz2 hz3 rfl rfl rfl hz7 hz8 hz9 hB0 hwL0 h16 hlE hlU hlN h1 hEs hCs hw1' hwE
    hE hC hT hwnE hwC hwT' hEDs hCLSs ?_
  intro loc1o μ1o hAo h20o h21o h22o hLo hKo hμo hFo
  have hPe : loc1o c = (P : ℤ) := by
    simpa [sr2lnkrtTuAsTDPA19, sr2lnkrtTuAsTDPAVals, sr2lnkrtTuAsTDPRdVals] using hAo 0 (by norm_num)
  have hF1 : ∀ i, 1 ≤ i → i < 5 → loc1o i = (ps.getD i 0 : ℤ) := fun i h1 h5 => by
    rw [hFo i (Or.inl (by omega))]; exact hpl i h1 h5
  have hN1 : loc1o (c + 24) = (ps.getD 0 0 : ℤ) := by
    rw [hFo _ (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))), hlN, hNps]
  have hzj : ∀ j, c + 85 ≤ j → loc j = 0 → loc1o j = 0 := fun j hj h0 => by
    rw [hFo j (Or.inr (Or.inr (Or.inr (Or.inl hj))))]; exact h0
  have hμP : ∀ j < np, μ1o (P + j) = μ (P + j) := fun j hj => hμo _ (Or.inl (by omega))
  refine sr2lnkrtTuAsTD15_seq ?_
  refine Ends.mono (sr2lnkrtTuAsASMCpy_ends (lim := lim) (P := P') (d := d) (c := c) (pSh := pSh) (jX := jX) (jD := jD) (jN := jN)
    (jB := jB) (c0 := c0') (K := K0) (np := np) (PB := P) (loc := loc1o) (μ := μ1o) (ps := ps) hps5 hF1 hN1 hPe (by omega)
    ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
    hXD hXN hXB hDN hDB hNB hsh (by omega) hc1 hwBnd hsw hnpQ htop
    (fun j hj => by rw [hμP j hj]; exact hv j hj) ⟨hzj _ hjX.1 hjX.2.2, hzj _ hjD.1 hjD.2.2, hzj _ hjN.1 hjN.2.2, hzj _ hjB'.1 hjB'.2.2⟩)
    le_rfl ?_
  rintro ⟨loc1, μ1⟩ ⟨hc', h0', hloc', hm1, hm2⟩
  simp only at hc' h0' hloc' hm1 hm2
  have hA : ∀ i < 19, loc1 (c + i) = (sr2lnkrtTuAsTDPA19 Ph numJ nP Scr t Kc nTg nF nB PA PV).getD i 0 := by
    intro i hi
    by_cases h0 : i = 0
    · subst h0; simp only [Nat.add_zero, sr2lnkrtTuAsTDPA19, sr2lnkrtTuAsTDPAVals, sr2lnkrtTuAsTDPRdVals, List.cons_append, List.getD_cons_zero]
      rw [hc', hPh]
    · rw [hloc' (c + i) (by omega) (by omega), hAo i hi]
      interval_cases i <;> simp [sr2lnkrtTuAsTDPA19, sr2lnkrtTuAsTDPAVals, sr2lnkrtTuAsTDPRdVals] at h0 ⊢
  have h20 : loc1 (c + 20) = nE := by rw [hloc' _ (by omega) (by omega)]; exact h20o
  have h21 : loc1 (c + 21) = CLS := by rw [hloc' _ (by omega) (by omega)]; exact h21o
  have h22 : loc1 (c + 22) = nT := by rw [hloc' _ (by omega) (by omega)]; exact h22o
  have hL : ∀ i < 30, loc1 (c + 25 + i) = (sr2lnkrtTuAsTDPLayVals B0 (sr2lnkrtTuAsTP13z0 z)).getD i 0 := fun i hi => by
    rw [hloc' _ (by omega) (by omega)]; exact hLo i hi
  have hK : ∀ i ∈ sr2lnkrtTuAsTDQKnown, loc1 (c + 55 + i) = sr2lnkrtTuAsTDQSlot N nE EDG CLS (nTg / nF) nP pO i := fun i hi => by
    have hi' := hi
    simp only [sr2lnkrtTuAsTDQKnown, List.mem_cons, List.not_mem_nil, or_false] at hi'
    rw [hloc' _ (by omega) (by omega)]; exact hKo i hi
  have hFq : ∀ i, i ≠ 0 → Sr2lnkrtTuAsTP13Fr c i → loc1 i = loc i := fun i h0 hi => by
    have hic : i ≠ c := by unfold Sr2lnkrtTuAsTP13Fr at hi; omega
    rw [hloc' i h0 hic]; exact hFo i hi
  have hMμ : Mfr μ1 := by
    refine hMfr μ1 (fun a ha hb => ?_) (fun j hj => ?_)
    · rw [hm2 a (by rw [hPh] at hb; omega), hμo a ha]
    · rw [hPh, hm1 j hj, hμP j hj]
  have hslots : ∀ i < 64, loc1 (c + 55 + i) = ((sr2lnkrtTuAsTP13Ex0 N nE EDG CLS (nTg / nF) nP pO i : ℕ) : ℤ) := by
    intro i hi
    by_cases hk : i ∈ sr2lnkrtTuAsTDQKnown
    · rw [hK i hk]
      simp only [sr2lnkrtTuAsTDQKnown, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [sr2lnkrtTuAsTDQSlot, sr2lnkrtTuAsTP13Ex0]
    · have e0 : sr2lnkrtTuAsTP13Ex0 N nE EDG CLS (nTg / nF) nP pO i = 0 := by
        simp only [sr2lnkrtTuAsTDQKnown, List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
        unfold sr2lnkrtTuAsTP13Ex0
        split_ifs <;> first | rfl | omega
      rw [e0]
      have hk' := hk
      simp only [sr2lnkrtTuAsTDQKnown, List.mem_cons, List.not_mem_nil, or_false, not_or] at hk'
      by_cases h30 : i < 30
      · rw [hFq (c + 55 + i) (by omega) (by unfold Sr2lnkrtTuAsTP13Fr; omega)]
        have := hzS i h30 hk
        simpa using this
      · rw [hFq (c + 55 + i) (by omega) (by unfold Sr2lnkrtTuAsTP13Fr; omega)]
        rw [hzI0 _ (by omega) (by omega) (fun k hk' => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'; omega)]
        simp
  have hh : Sr2lnkrtTuAsTD8Hdr c jFR jPOOL loc1 (sr2lnkrtTuAsTP13h0 B0 z Ph t Kc FR nF nB PV PA numJ nP EDG POOL numR
      (sr2lnkrtTuAsTP13Ex0 N nE EDG CLS (nTg / nF) nP pO)) :=
    sr2lnkrtTuAsTD9_hdr c jFR jPOOL loc1 B0 (sr2lnkrtTuAsTP13z0 z) Ph numJ nP Scr t Kc nTg nF nB PA PV FR POOL numR EDG
      (sr2lnkrtTuAsTP13Ex0 N nE EDG CLS (nTg / nF) nP pO) hz3 hz8 hzg hA hL hslots
      (by rw [hFq jFR (by omega) (by unfold Sr2lnkrtTuAsTP13Fr; omega)]; exact hFRv)
      (by rw [hFq jPOOL (by omega) (by unfold Sr2lnkrtTuAsTP13Fr; omega)]; exact hPOv)
      (by rw [hFq (c + 125) (by omega) (by unfold Sr2lnkrtTuAsTP13Fr; omega)]; exact hR)
      (by rw [hFq (c + 19) (by omega) (by unfold Sr2lnkrtTuAsTP13Fr; omega)]; exact hlE)
  have hPB1 : loc1 jPB = PB := by
    rw [hFq jPB (by omega) (by unfold Sr2lnkrtTuAsTP13Fr; omega)]; exact hPBv
  have hpre := sr2lnkrtTuAsTP13_pre0 (c := c) (loc := loc1) (B0 := B0) (z := sr2lnkrtTuAsTP13z0 z)
    (h := sr2lnkrtTuAsTP13h0 B0 z Ph t Kc FR nF nB PV PA numJ nP EDG POOL numR (sr2lnkrtTuAsTP13Ex0 N nE EDG CLS (nTg / nF) nP pO))
    hL rfl rfl rfl rfl rfl rfl rfl rfl
  have hsrc := sr2lnkrtTuAsTP13_hsrc0 hL hbL0
  obtain ⟨hprod, hbd⟩ := sr2lnkrtTuAsTP13_hbd0 hL hbL0
  refine sr2lnkrtTuAsTD15_seq ?_
  refine sr2lnkrtTuAsTP12_meets (c := c) (K := K2) (jFR := jFR) (jPOOL := jPOOL) (jPB := jPB) (PB := PB) (B0 := B0)
    (z := sr2lnkrtTuAsTP13z0 z) (hb := hb) (Q0 := Q0) (qf := qf) (by omega) (by omega) (by omega) (by omega) hK2 hFK hOK hBK hh hPB1 hpre
    h16 hsrc hprod hbd _ ?_
  intro loc' hgy hh' hfr
  have hL' : ∀ i < 30, loc' (c + 25 + i) = (sr2lnkrtTuAsTDPLayVals B0 (sr2lnkrtTuAsTP13z0 z)).getD i 0 := by
    intro i hi; rw [hfr _ (Or.inl (by omega))]; exact hL i hi
  have hrep : Sr2lnkrtTuAsTDLocs loc' [c + 38, c + 27, c + 25, jPB, c + 19]
      (sr2lake3sStArgs (sr2lnkrtTuLayREP B0 (sr2lnkrtTuAsTP13z0 z)) (sr2lnkrtTuAsTP13z0 z).nE B0 PB [EDG]) := by
    have e38 := hL' 13 (by norm_num)
    have e27 := hL' 2 (by norm_num)
    have e25 := hL' 0 (by norm_num)
    have e19 : loc' (c + 19) = EDG := by
      rw [hfr (c + 19) (Or.inl (by omega)), hFq (c + 19) (by omega) (by unfold Sr2lnkrtTuAsTP13Fr; omega)]; exact hlE
    have ePB : loc' jPB = PB := by rw [hfr _ (Or.inl hBK)]; exact hPB1
    unfold Sr2lnkrtTuAsTDLocs sr2lake3sStArgs
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    simp only [sr2lnkrtTuAsTDPLayVals, List.getD_cons_succ, List.getD_cons_zero] at e38 e27 e25
    rw [show c + 38 = c + 25 + 13 from rfl, e38, show c + 27 = c + 25 + 2 from rfl, e27, show c + 25 = c + 25 + 0 from rfl, e25, ePB, e19]
  refine sr2lnkrtTuAsTP12_call (fun args hok => hFr μ1 hMμ args hok) (by omega) _ loc'
    (sr2lnkrtTuAsTP12_frok hrep hgy) ?_
  intro r μ2 ⟨hr, hM⟩
  have hup : ∀ i, i ≠ 0 → Function.update loc' 0 r i = loc' i := fun i hi => Function.update_of_ne hi _ _
  obtain ⟨hW, hN, hJ⟩ := hMb μ2 hM
  refine sr2lnkrtTuAsTD15_seq ?_
  refine sr2lnkrtTuAsTDQ_p2 (c + 25) B0 z hwL hspO hW hN hJ ?_ ?_ ?_ ?_ ?_
  · intro i hi hi2
    rw [hup _ (by omega), hfr _ (Or.inl (by omega)), hL i (by omega)]
    have e : ∀ i < 10, (i < 4 ∨ 7 ≤ i) → (sr2lnkrtTuAsTDPLayVals B0 (sr2lnkrtTuAsTP13z0 z)).getD i 0 = (sr2lnkrtTuAsTDPLayVals B0 z).getD i 0 := by
      intro i hi hi2
      interval_cases i <;> first | rfl | omega
    exact e i hi hi2
  · rw [hup _ (by omega), hfr _ (Or.inl (by omega))]; exact hL 10 (by omega)
  · rw [hup _ (by omega), hfr _ (Or.inl (by omega))]; exact hL 11 (by omega)
  · rw [hup _ (by omega), hfr _ (Or.inl (by omega))]; exact hL 12 (by omega)
  · intro loc2 hL2 hF2
    refine ht loc2 μ2 ⟨?_, ?_, ?_, ?_, hL2, ?_, ?_⟩ hM
    · intro i hi; rw [hF2 (c + i) (by omega), hup _ (by omega), hfr _ (Or.inl (by omega))]; exact hA i hi
    · rw [hF2 _ (by omega), hup _ (by omega), hfr _ (Or.inl (by omega))]; exact h20
    · rw [hF2 _ (by omega), hup _ (by omega), hfr _ (Or.inl (by omega))]; exact h21
    · rw [hF2 _ (by omega), hup _ (by omega), hfr _ (Or.inl (by omega))]; exact h22
    · intro i hi
      have hi' := hi
      simp only [sr2lnkrtTuAsTDQKnown, List.mem_cons, List.not_mem_nil, or_false] at hi'
      rw [hF2 (c + 55 + i) (by omega), hup _ (by omega), hfr (c + 55 + i) (Or.inl (by omega))]; exact hK i hi
    · intro i hi0 hi hK2i
      rw [hF2 i (by unfold Sr2lnkrtTuAsTP13Fr at hi; omega), hup _ hi0, hfr i hK2i]; exact hFq i hi0 hi


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDCPY d: primed `Rest`/`Pro`/`pro_ends`/`Res`/`meets_all` (`ModSr2LayNestedKindRamTuAsASMBldCpyd`)

ADAPTER (old -> new), all with the 9 extra data `Ph pSh jX jD jN jB c0' K0 : N`, `ps : List N` (and the loader `np`):
* `sr2lnkrtTuAsWP1cRest` -> `sr2lnkrtTuAsASMCpyRest` (extra args `pSh jX jD jN jB c0' K0 np` after `pO`): `QPro ;; (CpyStage ;; Rest)`.
* `Sr2lnkrtTuAsWP1cPro` -> `Sr2lnkrtTuAsASMCpyPro` (params after `Tpv`: `Ph pSh jX jD jN jB c0' K0 np ps`); fields `hhdef hFr hB hbA` use `Ph` for `P`;
  `hMfr` is the copy-aware form; 21 new fields `hps5 .. hv`.
* `sr2lnkrtTuAsWP1c_pro_ends` -> `sr2lnkrtTuAsASMCpy_pro_ends` (time + `sr2lnkrtTuAsASMCpyT K0 np`).
* `Sr2lnkrtTuAsWP1cRes` -> `Sr2lnkrtTuAsASMCpyRes` (new fields `Ph pSh jX jD jN jB c0' K0 ps`; `hcode` uses `ASMCpyRest` and `JsFr/JsB .. Ph ..`;
  `TM` first arg gains `+ CpyT K0 np`). `sr2lnkrtTuAsWP1c_meets_all` -> `sr2lnkrtTuAsASMCpy_meets_all`.
-/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Light

/-- TP15's `Rest` with the IB `nT+1` set (`K3`) before the IB call; the IB call locals are `WP1cJsIB c K3 jPB`. -/
def sr2lnkrtTuAsASMCpyRest (Wc c M pdiv ppv pO pSh jX jD jN jB c0' K0 np pFr pB pIB K K2 K3 jPB jPOOL : ℕ) (jsFr jsB : List ℕ)
    (q : Sr2lnkrtTuAsTDQTIn) (u : Sr2lnkrtTuAsTDQUIn) (tailS : Stmt) : Stmt :=
  sr2lnkrtTuAsTDQPro c M pdiv ppv pO ;; (sr2lnkrtTuAsASMCpyStage c pSh jX jD jN jB c0' K0 np ;; (sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsTP12Sets c K2) ;;
      (sr2lnkrtTuAsTDCall pFr jsFr ;;
      (sr2lnkrtTuAsTDQP2 (c + 25) ;; (sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsTP13BSets c jPOOL K3) ;;
      (sr2lnkrtTuAsTDCall pB jsB ;; (sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsTDQTSets c q.nGc q.Wc) ;;
      (sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsWP1cIBSet c K3 Wc) ;;
      (sr2lnkrtTuAsTDCall pIB (sr2lnkrtTuAsWP1cJsIB c K3 jPB) ;; (sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsTDQUSets c u.nGc) ;;
      (sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsTD12Sets c K) ;; tailS)))))))))))

/-- **The prologue bundle** (all hypotheses of `sr2lnkrtTuAsWP1c_meets`). -/
structure Sr2lnkrtTuAsASMCpyPro
    (lim : Limits)
    (P' : Program)
    (d : ℕ)
    (μ loc : ℕ → ℤ)
    (Wc c M P numJ nP pO Scr t Kc nTg nF nB PA PV pdiv ppv iDiv iPow iLog Dpv Tpv : ℕ)
    (Ph pSh jX jD jN jB c0' K0 np : ℕ) (ps : List ℕ)
    (ePV : Sr2lnkrexE)
    (EDG nE CLS nT TUP N B0 : ℕ)
    (z : Sr2lnkrtTuSz)
    (pFr pB pIB : ℕ)
    (Tfr Tb Tib : ℕ)
    (Mfr Mb Mt Mu : (ℕ → ℤ) → Prop)
    (q : Sr2lnkrtTuAsTDQTIn)
    (FiIB : ℕ)
    (u : Sr2lnkrtTuAsTDQUIn)
    (PB D E : ℕ)
    (done0 : List Sr2lnkrtTuChATab)
    (numR' numJ' nPv' : ℕ)
    (jFR jPOOL jPB K FR POOL : ℕ)
    (h : Sr2lnkrtTuHv)
    (pl : Sr2lnkrtTuTLPl numR' numJ' nPv')
    (K2 K3 hb : ℕ)
    (Q0 : Sr2lnkrtTuAsTLFDat)
    (qf : ℕ → ℕ)
    : Prop where
  hpd : P'[pdiv]? = some (sr2lnkrtTuAsTDPDivBody iDiv iPow iLog)
  hpp : P'[ppv]? = some (sr2lnkrexBody 3 2 iDiv iPow iLog ePV)
  hdiv : P'[iDiv]? = some srDivNatBody
  hpow : P'[iPow]? = some paPow2Body
  hlog : P'[iLog]? = some srLog2Body
  h2 : μ (P + (M + 2)) = t
  h3 : μ (P + (M + 3)) = Kc
  h9 : μ (P + (M + 9)) = nTg
  h11 : μ (P + (M + 11)) = nF
  h14 : μ (P + (M + 14)) = nB
  hpa : μ (P + 3) = PA
  hs : P + (M + 14) < lim.space
  hw0 : ((P + (M + 14) : ℕ) : ℤ) ≤ lim.word
  hwt : (t : ℤ) ≤ lim.word
  hwK : (Kc : ℤ) ≤ lim.word
  hwT : (nTg : ℤ) ≤ lim.word
  hwF : (nF : ℤ) ≤ lim.word
  hwB : ((3 * nB : ℕ) : ℤ) ≤ lim.word
  hwA : (PA : ℤ) ≤ lim.word
  hnF : 1 ≤ nF
  hnP : 1 ≤ nP
  hPA : 1 ≤ PA
  hnJ : (numJ : ℤ) ≤ lim.word
  hnPw : (nP : ℤ) ≤ lim.word
  hpO : (pO : ℤ) ≤ lim.word
  hScr : (Scr : ℤ) ≤ lim.word
  hW1 : ((16 * (nTg + nF + 2) : ℕ) : ℤ) ≤ lim.word
  hW2 : ((16 * (numJ + nP + 2) : ℕ) : ℤ) ≤ lim.word
  hw1 : (((numJ / nP + 1) * PA : ℕ) : ℤ) ≤ lim.word
  hw2 : ((nF * (nTg / nF) : ℕ) : ℤ) ≤ lim.word
  hw3 : ((numJ / nP + 1 : ℕ) : ℤ) ≤ lim.word
  hw4 : (2 : ℤ) ≤ lim.word
  hsp : Scr + (3 + sr2lnkrtTuAsTDPDivD) ≤ lim.space
  hsw : (lim.space : ℤ) ≤ lim.word
  hd : d + 1 < lim.depth
  hG : ∀ μ'' : ℕ → ℤ, (∀ a < Scr, μ'' a = μ a) → Sr2lnkrexG lim.word lim.space Scr Dpv (sr2lnkrtEdIn Scr [(P : ℤ), t, Scr] μ'') ePV [P, t, Scr] PV Tpv
  hD : 3 + sr2lnkrexDep ePV ≤ Dpv
  /-- WP1e: the division window lies in the PV window -/
  hDdiv : 3 + sr2lnkrtTuAsTDPDivD ≤ Dpv
  hspP : Scr + Dpv ≤ lim.space
  hin : ∀ i < 4, loc (c + i) = (sr2lnkrtTuAsTDPRdVals P numJ nP Scr t Kc nTg nF nB PA).getD i 0
  hz1 : z.nT = nT
  hz2 : z.nE = nE
  hz3 : z.nW = 3 * nB
  hz7 : z.nInv = (numJ / nP + 1) * PA
  hz8 : z.nI = nTg / nF
  hz9 : z.nMK = nF * (nTg / nF)
  hB0 : B0 = TUP + 1 + 16 * nT
  hwL : (sr2lnkrtTuLayEnd B0 z : ℤ) ≤ lim.word
  h16 : (16 : ℤ) ≤ lim.word
  hlE : loc (c + 19) = EDG
  hlU : loc (c + 23) = TUP
  hlN : loc (c + 24) = N
  h1 : 1 ≤ EDG
  hEs : EDG < lim.space
  hCs : CLS < lim.space
  hw1' : (1 : ℤ) ≤ lim.word
  hwE : (EDG : ℤ) ≤ lim.word
  hE : μ EDG = nE
  hC : μ (EDG - 1) = CLS
  hT : μ CLS = nT
  hwnE : (nE : ℤ) ≤ lim.word
  hwC : (CLS : ℤ) ≤ lim.word
  hwT' : (nT : ℤ) ≤ lim.word
  hEDs : EDG < Scr
  hCLSs : CLS < Scr
  c0 : 0 < c
  /-- WP1e: needed for `hkeep` (local 4 lies below the base `c`) -/
  hc4 : 4 < c
  hMfr : ∀ μ1 : ℕ → ℤ, (∀ a, (a < Scr ∨ Scr + Dpv ≤ a) → ¬(Ph ≤ a ∧ a < Ph + np) → μ1 a = μ a) →
    (∀ j < np, μ1 (Ph + j) = μ (P + j)) → Mfr μ1
  hMb : ∀ μ2, Mb μ2 → μ2 (sr2lnkrtTuLayOW B0 + z.nT) = z.totW ∧ μ2 (sr2lnkrtTuLayON B0 z + z.nT) = z.totN ∧ μ2 (sr2lnkrtTuLayOJ B0 z + z.nT) = z.totJ
  hspO : sr2lnkrtTuLayOJ B0 z + z.nT < lim.space
  hIB : ∀ μ3, Mt μ3 → ∀ args : List ℤ, Sr2lnkrtTuAsWP8IBArgs q.ibA (nT + 1) B0 PB [q.ibA, pl.CRa, q.nlA] args →
    Meets lim P' pIB (d + 1) args μ3 Tib (fun r μ4 => r = 0 ∧ Mu μ4)
  hqJ : q.numJ = numJ
  hqK : q.Kc = Kc
  hqG : q.nTg = nTg
  hqP : q.PA = PA
  hqI : q.nI = nTg / nF
  hqT : q.nT = z.nT
  hqE : q.nE = z.nE
  hqOJ : q.OJ = sr2lnkrtTuLayOJ B0 z
  hqJO : q.JOF = sr2lnkrtTuLayJOF B0 z
  hqV : q.VOF = sr2lnkrtTuLayVOF B0 z
  hqR : q.RCL = sr2lnkrtTuLayRCL B0 z
  hqEnd : q.End = sr2lnkrtTuLayEnd B0 z
  hin0 : ∀ k ∈ [125, 126, 127, 128, 129, 130, 131, 132, 162], loc (c + k) = sr2lnkrtTuAsTDQTVals q k
  hzI : ∀ x, c + 85 ≤ x → x < c + 170 → (∀ k ∈ [125, 126, 127, 128, 129, 130, 131, 132, 162], x ≠ c + k) → loc x = 0
  hwT0 : (q.sigA : ℤ) ≤ lim.word
  hwT1 : ((q.EO + q.numR : ℕ) : ℤ) ≤ lim.word
  hwT2 : ((q.LO + q.numRJ : ℕ) : ℤ) ≤ lim.word
  hwD : (q.DD : ℤ) ≤ lim.word
  hnGq0 : (q.nGc : ℤ) ≤ lim.word
  hW3 : ((3 * q.Wc : ℕ) : ℤ) ≤ lim.word
  hnI : (q.numJ : ℤ) + 1 ≤ lim.word
  hs1 : q.EO + q.numR < lim.space
  hs2 : q.LO + q.numRJ < lim.space
  hMt : ∀ μ3, Mt μ3 → μ3 (q.EO + q.numR) = q.psEIc ∧ μ3 (q.LO + q.numRJ) = q.lvN
  hu : u = ⟨q.nTg, q.nI, q.nT, q.nE, q.nGc, q.sigA, q.ibA, FiIB, q.lamB⟩
  hwu : ((u.rzA + (u.nI * u.nE + 1) : ℕ) : ℤ) ≤ lim.word
  hnGu : (u.nGc : ℤ) ≤ lim.word
  hsu : u.ibA + u.nT < lim.space
  hwau : ((u.ibA + u.nT : ℕ) : ℤ) ≤ lim.word
  hibu : u.ibA + u.nT ≤ u.sigA
  hMu : ∀ μ4, Mu μ4 → μ4 (u.ibA + u.nT) = u.FiIB ∧ Sr2lnkrtTuExt PB D B0 E μ μ4 ∧ Sr2lnkrtTuChACHolds μ4 done0
  hhdef : h = { sr2lnkrtTuLayHv B0 z Ph t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR with ex := sr2lnkrtTuAsWP1cEx Wc pl.ID z N nE EDG CLS (nTg / nF) nP pO q u }
  hzg : z.nTg = nTg
  hFRv : loc jFR = FR
  hPOv : loc jPOOL = POOL
  hPBv : loc jPB = PB
  hjF : 0 < jFR ∧ (jFR < c ∨ c + 170 ≤ jFR)
  hjO : 0 < jPOOL ∧ (jPOOL < c ∨ c + 170 ≤ jPOOL)
  hjB : 0 < jPB ∧ (jPB < c ∨ c + 170 ≤ jPB)
  hK : c + 170 ≤ K
  hFK : jFR < K
  hOK : jPOOL < K
  hBK : jPB < K
  hTie : Sr2lnkrtTuAsTD12Pre c (sr2lnkrtTuAsASMIIdeal c q u B0 (sr2lnkrtTuLayOW B0) pl.ID pl.CRa pl.CJa) h B0 pl
  hK2 : c + 170 ≤ K2
  hK3 : c + 170 ≤ K3
  hjK2 : jFR < K2 ∧ jPOOL < K2 ∧ jPB < K2
  hjK3 : jFR < K3 ∧ jPOOL < K3 ∧ jPB < K3
  hzS : ∀ i < 30, i ∉ sr2lnkrtTuAsTDQKnown → loc (c + 55 + i) = 0
  hbL0 : ∀ i < 30, 0 ≤ (sr2lnkrtTuAsTDPLayVals B0 (sr2lnkrtTuAsTP13z0 z)).getD i 0 ∧ (sr2lnkrtTuAsTDPLayVals B0 (sr2lnkrtTuAsTP13z0 z)).getD i 0 + 16 ≤ lim.word
  hbCh : ((sr2lnkrtTuChAE B0 z : ℕ) : ℤ) ≤ lim.word
  hbIW : ((z.nI * z.totW : ℕ) : ℤ) ≤ lim.word
  hbJ : (z.totJ : ℤ) ≤ lim.word
  hFr : ∀ μ1, Mfr μ1 → ∀ args : List ℤ, Sr2lnkrtTuAsTP12FrOk PB B0 EDG (sr2lnkrtTuAsTP13z0 z) (sr2lnkrtTuAsTLFL B0 (sr2lnkrtTuAsTP13z0 z) (sr2lnkrtTuAsTP13h0 B0 z Ph t Kc FR nF nB PV PA numJ nP EDG POOL q.numR (sr2lnkrtTuAsTP13Ex0 N nE EDG CLS (nTg / nF) nP pO)) hb Q0 qf) args → Meets lim P' pFr (d + 1) args μ1 Tfr (fun r μ2 => r = 0 ∧ Mb μ2)
  hB : ∀ μ2, Mb μ2 → ∀ args : List ℤ, Sr2lnkrtTuAsTP12BOk PB B0 z (sr2lnkrtTuAsTP13hB B0 z Ph t Kc FR nF nB PV PA numJ nP EDG POOL q.numR (sr2lnkrtTuAsTP13ExB N nE EDG CLS (nTg / nF) nP pO (sr2lnkrtTuChAE B0 z))) numJ nP PA POOL args → Meets lim P' pB (d + 1) args μ2 Tb (fun r μ3 => r = 0 ∧ Mt μ3)
  hbA : ∀ i < 19, 0 ≤ (sr2lnkrtTuAsTDPA19 Ph numJ nP Scr t Kc nTg nF nB PA PV).getD i 0 ∧ (sr2lnkrtTuAsTDPA19 Ph numJ nP Scr t Kc nTg nF nB PA PV).getD i 0 + 16 ≤ lim.word
  hbX : (EDG : ℤ) + 16 ≤ lim.word ∧ (nE : ℤ) + 16 ≤ lim.word ∧ (CLS : ℤ) + 16 ≤ lim.word ∧ (nT : ℤ) + 16 ≤ lim.word ∧ (TUP : ℤ) + 16 ≤ lim.word ∧ (N : ℤ) + 16 ≤ lim.word
  hwWc : (Wc : ℤ) ≤ lim.word
  hbNW : ((z.nW * Wc : ℕ) : ℤ) + 16 ≤ lim.word
  /-- ASM-I: the ID address `DWE + nE*nW` and the CRa/CJa relations (c+54, c+61, c+62 overwrite in the IB set block) -/
  hID : (pl.ID : ℤ) = (sr2lnkrtTuAsTDPLayVals B0 z).getD 20 0 + (sr2lnkrtTuAsTDPLayVals B0 z).getD 2 0 * (sr2lnkrtTuAsTDPLayVals B0 z).getD 3 0
  hCR : pl.CRa = pl.ID + (nT + 1)
  hCJ : pl.CJa = pl.ID + (3 * nT + 1)
  hbID : (pl.ID : ℤ) + (5 * (nT : ℤ) + 2) + 16 ≤ lim.word
  hbL : ∀ i < 30, 0 ≤ (sr2lnkrtTuAsTDPLayVals B0 z).getD i 0 ∧ (sr2lnkrtTuAsTDPLayVals B0 z).getD i 0 + 16 ≤ lim.word
  hbEx : ∀ i, i ≠ 13 → i ≠ 14 → i ≠ 16 → i ≠ 17 → ((sr2lnkrtTuAsTDQEx N nE EDG CLS (nTg / nF) nP pO q u i : ℕ) : ℤ) + 16 ≤ lim.word
  hbT : ∀ k, k ≠ 126 → k ≠ 128 → k ≠ 129 → k ≠ 69 → k ≠ 71 → k ≠ 72 → 0 ≤ sr2lnkrtTuAsTDQTVals q k ∧ sr2lnkrtTuAsTDQTVals q k + 16 ≤ lim.word
  hbU : ∀ k, 0 ≤ sr2lnkrtTuAsTDQUVals u k ∧ sr2lnkrtTuAsTDQUVals u k + 16 ≤ lim.word
  p1 : ((q.nGc * q.nT : ℕ) : ℤ) ≤ lim.word
  p2 : ((8 * q.nT : ℕ) : ℤ) ≤ lim.word
  p3 : ((4 * u.FiIB : ℕ) : ℤ) ≤ lim.word
  p4 : ((8 * q.nE : ℕ) : ℤ) ≤ lim.word
  p5 : ((9 * q.nE : ℕ) : ℤ) ≤ lim.word
  p6 : ((q.nI * q.nE + 1 : ℕ) : ℤ) ≤ lim.word
  hps5 : ps.length = 5
  hpl : ∀ i, 1 ≤ i → i < 5 → loc i = (ps.getD i 0 : ℤ)
  hNps : N = ps.getD 0 0
  hScrE : Scr = P + np
  hPh : Ph = P + sr2lnkrtTuAsASMCpyBnd c0' K0 ps
  hjX : c + 85 ≤ jX ∧ (jX < K2 ∨ K2 + 304 ≤ jX) ∧ loc jX = 0
  hjD : c + 85 ≤ jD ∧ (jD < K2 ∨ K2 + 304 ≤ jD) ∧ loc jD = 0
  hjN : c + 85 ≤ jN ∧ (jN < K2 ∨ K2 + 304 ≤ jN) ∧ loc jN = 0
  hjB' : c + 85 ≤ jB ∧ (jB < K2 ∨ K2 + 304 ≤ jB) ∧ loc jB = 0
  hXD : jX ≠ jD
  hXN : jX ≠ jN
  hXB : jX ≠ jB
  hDN : jD ≠ jN
  hDB : jD ≠ jB
  hNB : jN ≠ jB
  hsh : P'[pSh]? = some sr2lkrtShiftBody
  hc1 : 1 ≤ c0'
  hwBnd : ((sr2lnkrtTuAsASMCpyBnd c0' K0 ps : ℕ) : ℤ) ≤ lim.word
  hnpQ : np ≤ sr2lnkrtTuAsASMCpyBnd c0' K0 ps
  htop : P + sr2lnkrtTuAsASMCpyBnd c0' K0 ps + np ≤ lim.space
  hv : ∀ j < np, 0 ≤ μ (P + j) ∧ μ (P + j) ≤ lim.word


/-- **ALL residuals of one run of the wTups body** (TP4's `Sys` adapted to the TP13 prologue and the concrete loader).
`Ld` is concrete (`TP15Ld`); `hld` is its correctness statement (TP16). -/
structure Sr2lnkrtTuAsASMCpyRes (lim : Limits) (P' : Program) (d : ℕ) (μ0 : ℕ → ℤ) (args : List ℤ)
    (R : ℤ → (ℕ → ℤ) → Prop) (T0 i : ℕ) : Type where
  /-- `Γ.nktW`, the program numeral of the `ex 54` set -/
  Wc : ℕ
  loc : ℕ → ℤ
  μ1 : ℕ → ℤ
  c : ℕ
  M : ℕ
  P : ℕ
  Ph : ℕ
  pSh : ℕ
  jX : ℕ
  jD : ℕ
  jN : ℕ
  jB : ℕ
  c0' : ℕ
  K0 : ℕ
  ps : List ℕ
  numJ : ℕ
  nP : ℕ
  pO : ℕ
  Scr : ℕ
  t : ℕ
  Kc : ℕ
  nTg : ℕ
  nF : ℕ
  nB : ℕ
  PA : ℕ
  PV : ℕ
  pdiv : ℕ
  ppv : ℕ
  iDiv : ℕ
  iPow : ℕ
  iLog : ℕ
  Dpv : ℕ
  Tpv : ℕ
  ePV : Sr2lnkrexE
  EDG : ℕ
  nE : ℕ
  CLS : ℕ
  nT : ℕ
  TUP : ℕ
  N : ℕ
  B0 : ℕ
  z : Sr2lnkrtTuSz
  pFr : ℕ
  pB : ℕ
  pIB : ℕ
  Tfr : ℕ
  Tb : ℕ
  Tib : ℕ
  Mfr : (ℕ → ℤ) → Prop
  Mb : (ℕ → ℤ) → Prop
  Mt : (ℕ → ℤ) → Prop
  Mu : (ℕ → ℤ) → Prop
  q : Sr2lnkrtTuAsTDQTIn
  FiIB : ℕ
  u : Sr2lnkrtTuAsTDQUIn
  PB : ℕ
  D : ℕ
  E : ℕ
  done0 : List Sr2lnkrtTuChATab
  numR' : ℕ
  numJ' : ℕ
  nPv' : ℕ
  jFR : ℕ
  jPOOL : ℕ
  jPB : ℕ
  K : ℕ
  FR : ℕ
  POOL : ℕ
  h : Sr2lnkrtTuHv
  pl : Sr2lnkrtTuTLPl numR' numJ' nPv'
  K2 : ℕ
  K3 : ℕ
  hb : ℕ
  Q0d : Sr2lnkrtTuAsTLFDat
  qf : ℕ → ℕ
  Zb : ℕ
  Λ : Sr2lnkrexrL
  ks : ℕ → ℕ
  dg : ℕ → ℕ
  Dm : ℕ
  pS : ℕ
  pG : ℕ
  fin : Stmt
  Tld : ℕ
  Tfin : ℕ
  cP : ℕ
  cF : ℕ
  Zc : ℕ
  Y1 : ℕ
  Q0 : ℕ
  nU : ℕ
  mE : ℕ
  nSE : ℕ
  nE2 : ℕ
  mL : ℕ
  nSL : ℕ
  nI : ℕ
  nT2 : ℕ
  cR : ℕ → ℕ
  cJ : ℕ → ℕ
  /-- loader parameters (`ne = es.length`, `np`, wEdges bound constants) -/
  iE : ℕ
  ne : ℕ
  np : ℕ
  cE : ℕ
  dE : ℕ
  sb : ℕ
  /-- WP7b back-end data: `RECE` (Ed out base, local `c+19`), `numI` (`c+162`), `w` (`lw = 4` holds `2^w`) -/
  RECE : ℕ
  numI : ℕ
  w : ℕ
  /-- the IB-stage input tables (`Mt` carries `ChACHolds μ3 doneIB`) -/
  doneIB : List Sr2lnkrtTuChATab
  /-- dummy placed lists and tail index lists of the uniform tail statement -/
  Lp1 : List Sr2lnkrtTuChAStg
  Lp2 : List Sr2lnkrtTuChAStg
  J1 : List (List ℕ)
  /-- **loader correctness** (TP16): see the TP15a docstring -/
  hld : Ends lim P' d (sr2lnkrtTuAsWP1cLd c iE ne np cE dE sb) ⟨Light.frame args, μ0⟩ Tld (fun σ => σ = ⟨loc, μ1⟩)
  hcode : P'[i]? = some (sr2lnkrtTuAsWP1cLd c iE ne np cE dE sb ;; sr2lnkrtTuAsASMCpyRest Wc c M pdiv ppv pO pSh jX jD jN jB c0' K0 np pFr pB pIB K K2 K3 jPB jPOOL
    (sr2lnkrtTuAsTP15JsFr c jFR jPOOL jPB K2 B0 Ph t Kc FR nF nB PV PA numJ nP EDG POOL N nE CLS nTg pO z q)
    (sr2lnkrtTuAsTP15JsB c jFR jPOOL jPB K3 B0 Ph t Kc FR nF nB PV PA numJ nP EDG POOL N nE CLS nTg pO z q) q u
    (sr2lnkrtTuAsTP15TailS pS pG Lp1 Lp2 J1 (sr2lnkrtTuAsTD12JS K)
      (sr2lnkrtTuAsTD11J c jFR jPOOL jPB K sr2lnkrtTuAsTD11KdL2 26) (sr2lnkrtTuAsTD12JG c jFR jPOOL jPB K) fin))
  /-- the tail equation (`TP15_tail_eq` hypotheses) -/
  hp1 : (sr2lnkrtTuTLL1 h z B0 pl).map Sr2lnkrtTuChAStg.p = Lp1.map Sr2lnkrtTuChAStg.p
  hp2 : (sr2lnkrtTuTLL2 B0 pl).map Sr2lnkrtTuChAStg.p = Lp2.map Sr2lnkrtTuChAStg.p
  hJ1 : J1 = sr2lnkrtTuAsTD11J c jFR jPOOL jPB K (sr2lnkrtTuAsTD11KdL1 h pl) 0
  PR : Sr2lnkrtTuAsASMCpyPro lim P' d μ1 loc Wc c M P numJ nP pO Scr t Kc nTg nF nB PA PV pdiv ppv iDiv iPow iLog Dpv Tpv Ph pSh jX jD jN jB c0' K0 np ps ePV EDG nE CLS nT TUP N B0 z pFr pB pIB Tfr Tb Tib Mfr Mb Mt Mu q FiIB u PB D E done0 numR' numJ' nPv' jFR jPOOL jPB K FR POOL h pl K2 K3 hb Q0d qf
  TL : Sr2lnkrtTuAsTP15Tail lim P' d h z PB D B0 E Zb μ1 done0 Λ ks dg Dm pl pS pG
  BE : Sr2lnkrtTuAsWP7bBackEnd lim P' d μ1 c jFR jPOOL jPB K PB D B0 E 4 RECE TUP numI w h z pl done0 fin Tfin
    (fun σ => R (σ.loc 0) σ.mem)
  /-- `Mt` carries the IB input tables -/
  mtIn : ∀ μ3, Mt μ3 → Sr2lnkrtTuChACHolds μ3 doneIB
  /-- scratch window `[Scr, Scr+Dpv)` lies in `[PB, PB+D)` (`Scr = PB + np`); WP4 supplies (used by WP8's `hFo`) -/
  hDpv : np + Dpv ≤ D
  /-- `TP14`'s depth premise `hd4` -/
  hd4 : d + 4 < lim.depth
  /-- the tail-end locals of the loader post (`WP7b_loader` instance) -/
  hLoc0 : Sr2lnkrtTuAsWP7bLoc c 4 loc RECE TUP numI w
  BC : Sr2lnkrtTuAsTP15BeCount nU mE nSE nE2 mL nSL nI nT2 (Zc * Y1) Q0 cR cJ
  hY1 : 1 ≤ Y1
  TM : Sr2lnkrtTuAsTP15Time (Tld + sr2lnkrtTuAsTP4Tpro nTg nF numJ nP Tpv + sr2lnkrtTuAsASMCpyT K0 np + 3180)
    ((sr2lnkrtTuAsTP15JsFr c jFR jPOOL jPB K2 B0 Ph t Kc FR nF nB PV PA numJ nP EDG POOL N nE CLS nTg pO z q).length + 2 + Tfr)
    (((sr2lnkrtTuAsTP15JsB c jFR jPOOL jPB K3 B0 Ph t Kc FR nF nB PV PA numJ nP EDG POOL N nE CLS nTg pO z q).length + 2 + Tb) +
      ((sr2lnkrtTuAsWP1cJsIB c K3 jPB).length + 2 + Tib)) (sr2lnkrtTuAsTMT PB h z B0 pl Tfin) Tfin
    (sr2lnkrtTuBeT nU mE nSE nE2 mL nSL nI cR cJ nT2) ((Zc + 1) * (Y1 * Q0)) cP cF
  habs : (cP + cF + 102648) * ((Zc + 1) * (Y1 * Q0)) ≤ T0


end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (CSE: depth-sharing compression of theorem proofs)
set_option cse true
set_option cse.minSize 8

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink + linreal)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true


@[expose] public section


/-!
# BLDRI a: `ASMCpy_meets` with the class-form `hMu` (`ModSr2LayNestedKindRamTuAsASMBldRIa`)
Copy of `sr2lnkrtTuAsASMCpy_meets` (BldCpyc), name `..._meetsI`. ONLY changes: `hMu : .. ∧ (∃ μ1', Mfr μ1' ∧ Ext PB D B0 E μ1' μ4) ∧ ..`
and `htail`'s `Ext` hypothesis is the same `∃ μ1', Mfr μ1' ∧ Ext ..`. Proof text unchanged (the `obtain` passes `hExt` through).
-/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option autoImplicit false

namespace APSPResearch.Modular.SharedRows

open Light

private theorem whTRel (c nGc Wc x : ℕ)
    (hx : x ∈ (sr2lnkrtTuAsTDQTSets c nGc Wc).map Prod.fst ++ sr2lnkrtTuAsTDQTKnown c) :
    ∃ k ∈ (sr2lnkrtTuAsTDQTSets 0 0 0).map Prod.fst ++ sr2lnkrtTuAsTDQTKnown 0, x = c + k := by
  have e : (sr2lnkrtTuAsTDQTSets c nGc Wc).map Prod.fst ++ sr2lnkrtTuAsTDQTKnown c =
      ((sr2lnkrtTuAsTDQTSets 0 0 0).map Prod.fst ++ sr2lnkrtTuAsTDQTKnown 0).map (fun k => c + k) := by
    simp only [sr2lnkrtTuAsTDQTSets, sr2lnkrtTuAsTDQTKnown, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, Nat.zero_add]
  rw [e] at hx
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
  exact ⟨k, hk, rfl⟩

private theorem whTKeys : ∀ k ∈ (sr2lnkrtTuAsTDQTSets 0 0 0).map Prod.fst ++ sr2lnkrtTuAsTDQTKnown 0,
    1 ≤ k ∧ k ≤ 162 ∧ k ≠ 109 := by
  decide +kernel

private theorem whHi9 : ∀ k ∈ [125, 126, 127, 128, 129, 130, 131, 132, 162], 125 ≤ k := by
  decide +kernel

private theorem whTBnd {c nGc Wc x : ℕ}
    (hx : x ∈ (sr2lnkrtTuAsTDQTSets c nGc Wc).map Prod.fst ++ sr2lnkrtTuAsTDQTKnown c) :
    c + 1 ≤ x ∧ x ≤ c + 162 ∧ x ≠ c + 109 := by
  obtain ⟨k, hk, rfl⟩ := whTRel c nGc Wc x hx
  have := whTKeys k hk
  omega

set_option maxHeartbeats 16000000 in
theorem sr2lnkrtTuAsASMCpy_meetsI {lim : Limits} {P' : Program} {d : ℕ} {μ loc : ℕ → ℤ}
    (Wc c M P numJ nP pO Scr t Kc nTg nF nB PA PV pdiv ppv iDiv iPow iLog Dpv Tpv : ℕ) (Ph pSh jX jD jN jB c0' K0 np : ℕ) (ps : List ℕ) {ePV : Sr2lnkrexE}
    (hpd : P'[pdiv]? = some (sr2lnkrtTuAsTDPDivBody iDiv iPow iLog))
    (hpp : P'[ppv]? = some (sr2lnkrexBody 3 2 iDiv iPow iLog ePV))
    (hdiv : P'[iDiv]? = some srDivNatBody) (hpow : P'[iPow]? = some paPow2Body)
    (hlog : P'[iLog]? = some srLog2Body)
    (h2 : μ (P + (M + 2)) = t) (h3 : μ (P + (M + 3)) = Kc) (h9 : μ (P + (M + 9)) = nTg)
    (h11 : μ (P + (M + 11)) = nF) (h14 : μ (P + (M + 14)) = nB) (hpa : μ (P + 3) = PA)
    (hs : P + (M + 14) < lim.space) (hw0 : ((P + (M + 14) : ℕ) : ℤ) ≤ lim.word)
    (hwt : (t : ℤ) ≤ lim.word) (hwK : (Kc : ℤ) ≤ lim.word) (hwT : (nTg : ℤ) ≤ lim.word)
    (hwF : (nF : ℤ) ≤ lim.word) (hwB : ((3 * nB : ℕ) : ℤ) ≤ lim.word) (hwA : (PA : ℤ) ≤ lim.word)
    (hnF : 1 ≤ nF) (hnP : 1 ≤ nP) (hPA : 1 ≤ PA) (hnJ : (numJ : ℤ) ≤ lim.word) (hnPw : (nP : ℤ) ≤ lim.word) (hpO : (pO : ℤ) ≤ lim.word)
    (hScr : (Scr : ℤ) ≤ lim.word)
    (hW1 : ((16 * (nTg + nF + 2) : ℕ) : ℤ) ≤ lim.word) (hW2 : ((16 * (numJ + nP + 2) : ℕ) : ℤ) ≤ lim.word)
    (hw1 : (((numJ / nP + 1) * PA : ℕ) : ℤ) ≤ lim.word) (hw2 : ((nF * (nTg / nF) : ℕ) : ℤ) ≤ lim.word)
    (hw3 : ((numJ / nP + 1 : ℕ) : ℤ) ≤ lim.word) (hw4 : (2 : ℤ) ≤ lim.word)
    (hsp : Scr + (3 + sr2lnkrtTuAsTDPDivD) ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hd : d + 1 < lim.depth)
    (hG : ∀ μ'' : ℕ → ℤ, (∀ a < Scr, μ'' a = μ a) →
      Sr2lnkrexG lim.word lim.space Scr Dpv (sr2lnkrtEdIn Scr [(P : ℤ), t, Scr] μ'') ePV [P, t, Scr] PV Tpv)
    (hD : 3 + sr2lnkrexDep ePV ≤ Dpv) (hDdiv : 3 + sr2lnkrtTuAsTDPDivD ≤ Dpv) (hspP : Scr + Dpv ≤ lim.space)
    (hin : ∀ i < 4, loc (c + i) = (sr2lnkrtTuAsTDPRdVals P numJ nP Scr t Kc nTg nF nB PA).getD i 0)
    (EDG nE CLS nT TUP N B0 : ℕ) (z : Sr2lnkrtTuSz)
    (hz1 : z.nT = nT) (hz2 : z.nE = nE) (hz3 : z.nW = 3 * nB) (hz7 : z.nInv = (numJ / nP + 1) * PA) (hz8 : z.nI = nTg / nF)
    (hz9 : z.nMK = nF * (nTg / nF))
    (hB0 : B0 = TUP + 1 + 16 * nT) (hwL : (sr2lnkrtTuLayEnd B0 z : ℤ) ≤ lim.word)
    (h16 : (16 : ℤ) ≤ lim.word)
    (hlE : loc (c + 19) = EDG) (hlU : loc (c + 23) = TUP) (hlN : loc (c + 24) = N)
    (h1 : 1 ≤ EDG) (hEs : EDG < lim.space) (hCs : CLS < lim.space) (hw1' : (1 : ℤ) ≤ lim.word)
    (hwE : (EDG : ℤ) ≤ lim.word) (hE : μ EDG = nE) (hC : μ (EDG - 1) = CLS) (hT : μ CLS = nT)
    (hwnE : (nE : ℤ) ≤ lim.word) (hwC : (CLS : ℤ) ≤ lim.word) (hwT' : (nT : ℤ) ≤ lim.word)
    (hEDs : EDG < Scr) (hCLSs : CLS < Scr)

    (c0 : 0 < c) (hc4 : 4 < c)
    -- front, chain B, IB stage: `Meets` with free args, memory-predicate interface
    (pFr pB pIB : ℕ) (Tfr Tb Tib : ℕ) (Mfr Mb Mt Mu : (ℕ → ℤ) → Prop)
    (hMfr : ∀ μ1 : ℕ → ℤ, (∀ a, (a < Scr ∨ Scr + Dpv ≤ a) → ¬(Ph ≤ a ∧ a < Ph + np) → μ1 a = μ a) →
      (∀ j < np, μ1 (Ph + j) = μ (P + j)) → Mfr μ1)
    (hMb : ∀ μ2, Mb μ2 → μ2 (sr2lnkrtTuLayOW B0 + z.nT) = z.totW ∧ μ2 (sr2lnkrtTuLayON B0 z + z.nT) = z.totN ∧
      μ2 (sr2lnkrtTuLayOJ B0 z + z.nT) = z.totJ)
    (hspO : sr2lnkrtTuLayOJ B0 z + z.nT < lim.space)
    -- tail-block inputs
    (q : Sr2lnkrtTuAsTDQTIn) (FiIB : ℕ)
    (hqJ : q.numJ = numJ) (hqK : q.Kc = Kc) (hqG : q.nTg = nTg) (hqP : q.PA = PA) (hqI : q.nI = nTg / nF)
    (hqT : q.nT = z.nT) (hqE : q.nE = z.nE) (hqOJ : q.OJ = sr2lnkrtTuLayOJ B0 z) (hqJO : q.JOF = sr2lnkrtTuLayJOF B0 z)
    (hqV : q.VOF = sr2lnkrtTuLayVOF B0 z) (hqR : q.RCL = sr2lnkrtTuLayRCL B0 z) (hqEnd : q.End = sr2lnkrtTuLayEnd B0 z)
    (hin0 : ∀ k ∈ [125, 126, 127, 128, 129, 130, 131, 132, 162], loc (c + k) = sr2lnkrtTuAsTDQTVals q k)
    (hzI : ∀ x, c + 85 ≤ x → x < c + 170 → (∀ k ∈ [125, 126, 127, 128, 129, 130, 131, 132, 162], x ≠ c + k) → loc x = 0)
    (hwT0 : (q.sigA : ℤ) ≤ lim.word) (hwT1 : ((q.EO + q.numR : ℕ) : ℤ) ≤ lim.word)
    (hwT2 : ((q.LO + q.numRJ : ℕ) : ℤ) ≤ lim.word) (hwD : (q.DD : ℤ) ≤ lim.word)
    (hnGq0 : (q.nGc : ℤ) ≤ lim.word) (hW3 : ((3 * q.Wc : ℕ) : ℤ) ≤ lim.word)
    (hnI : (q.numJ : ℤ) + 1 ≤ lim.word) (hs1 : q.EO + q.numR < lim.space) (hs2 : q.LO + q.numRJ < lim.space)
    (hMt : ∀ μ3, Mt μ3 → μ3 (q.EO + q.numR) = q.psEIc ∧ μ3 (q.LO + q.numRJ) = q.lvN)
    -- second block
    (u : Sr2lnkrtTuAsTDQUIn)
    (hu : u = ⟨q.nTg, q.nI, q.nT, q.nE, q.nGc, q.sigA, q.ibA, FiIB, q.lamB⟩)
    (hwu : ((u.rzA + (u.nI * u.nE + 1) : ℕ) : ℤ) ≤ lim.word) (hnGu : (u.nGc : ℤ) ≤ lim.word) (hsu : u.ibA + u.nT < lim.space)
    (hwau : ((u.ibA + u.nT : ℕ) : ℤ) ≤ lim.word) (hibu : u.ibA + u.nT ≤ u.sigA)
    (PB D E : ℕ) (done0 : List Sr2lnkrtTuChATab)
    {numR' numJ' nPv' : ℕ} {pl : Sr2lnkrtTuTLPl numR' numJ' nPv'}
    (hID : (pl.ID : ℤ) = (sr2lnkrtTuAsTDPLayVals B0 z).getD 20 0 + (sr2lnkrtTuAsTDPLayVals B0 z).getD 2 0 *
      (sr2lnkrtTuAsTDPLayVals B0 z).getD 3 0)
    (hCR : pl.CRa = pl.ID + (nT + 1)) (hCJ : pl.CJa = pl.ID + (3 * nT + 1))
    (hbID : (pl.ID : ℤ) + (5 * (nT : ℤ) + 2) + 16 ≤ lim.word)
    (hIB : ∀ μ3, Mt μ3 → ∀ args : List ℤ, Sr2lnkrtTuAsWP8IBArgs q.ibA (nT + 1) B0 PB [q.ibA, pl.CRa, q.nlA] args →
      Meets lim P' pIB (d + 1) args μ3 Tib (fun r μ4 => r = 0 ∧ Mu μ4))
    (hMu : ∀ μ4, Mu μ4 → μ4 (u.ibA + u.nT) = u.FiIB ∧ (∃ μ1' : ℕ → ℤ, Mfr μ1' ∧ Sr2lnkrtTuExt PB D B0 E μ1' μ4) ∧ Sr2lnkrtTuChACHolds μ4 done0)
    -- constants set block and header
    {jFR jPOOL jPB K FR POOL : ℕ} {h : Sr2lnkrtTuHv}
    (hhdef : h = { sr2lnkrtTuLayHv B0 z Ph t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR with
      ex := sr2lnkrtTuAsWP1cEx Wc pl.ID z N nE EDG CLS (nTg / nF) nP pO q u })
    (hzg : z.nTg = nTg)
    (hFRv : loc jFR = FR) (hPOv : loc jPOOL = POOL) (hPBv : loc jPB = PB)
    (hjF : 0 < jFR ∧ (jFR < c ∨ c + 170 ≤ jFR)) (hjO : 0 < jPOOL ∧ (jPOOL < c ∨ c + 170 ≤ jPOOL))
    (hjB : 0 < jPB ∧ (jPB < c ∨ c + 170 ≤ jPB)) (hK : c + 170 ≤ K) (hFK : jFR < K) (hOK : jPOOL < K) (hBK : jPB < K)
    (hTie : Sr2lnkrtTuAsTD12Pre c (sr2lnkrtTuAsASMIIdeal c q u B0 (sr2lnkrtTuLayOW B0) pl.ID pl.CRa pl.CJa) h B0 pl)
    -- primed prologue: front/B set blocks (TP12), header slots, K2/K3 regions
    (K2 K3 hb : ℕ) (Q0 : Sr2lnkrtTuAsTLFDat) (qf : ℕ → ℕ)
    (hK2 : c + 170 ≤ K2) (hK3 : c + 170 ≤ K3) (hjK2 : jFR < K2 ∧ jPOOL < K2 ∧ jPB < K2) (hjK3 : jFR < K3 ∧ jPOOL < K3 ∧ jPB < K3)
    (hzS : ∀ i < 30, i ∉ sr2lnkrtTuAsTDQKnown → loc (c + 55 + i) = 0)
    (hbL0 : ∀ i < 30, 0 ≤ (sr2lnkrtTuAsTDPLayVals B0 (sr2lnkrtTuAsTP13z0 z)).getD i 0 ∧
      (sr2lnkrtTuAsTDPLayVals B0 (sr2lnkrtTuAsTP13z0 z)).getD i 0 + 16 ≤ lim.word)
    (hbCh : ((sr2lnkrtTuChAE B0 z : ℕ) : ℤ) ≤ lim.word) (hbIW : ((z.nI * z.totW : ℕ) : ℤ) ≤ lim.word) (hbJ : (z.totJ : ℤ) ≤ lim.word)
    (hFr : ∀ μ1, Mfr μ1 → ∀ args : List ℤ,
      Sr2lnkrtTuAsTP12FrOk PB B0 EDG (sr2lnkrtTuAsTP13z0 z)
        (sr2lnkrtTuAsTLFL B0 (sr2lnkrtTuAsTP13z0 z)
          (sr2lnkrtTuAsTP13h0 B0 z Ph t Kc FR nF nB PV PA numJ nP EDG POOL q.numR (sr2lnkrtTuAsTP13Ex0 N nE EDG CLS (nTg / nF) nP pO))
          hb Q0 qf) args →
      Meets lim P' pFr (d + 1) args μ1 Tfr (fun r μ2 => r = 0 ∧ Mb μ2))
    (hB : ∀ μ2, Mb μ2 → ∀ args : List ℤ,
      Sr2lnkrtTuAsTP12BOk PB B0 z
        (sr2lnkrtTuAsTP13hB B0 z Ph t Kc FR nF nB PV PA numJ nP EDG POOL q.numR
          (sr2lnkrtTuAsTP13ExB N nE EDG CLS (nTg / nF) nP pO (sr2lnkrtTuChAE B0 z))) numJ nP PA POOL args →
      Meets lim P' pB (d + 1) args μ2 Tb (fun r μ3 => r = 0 ∧ Mt μ3))
    -- word bounds
    (hbA : ∀ i < 19, 0 ≤ (sr2lnkrtTuAsTDPA19 Ph numJ nP Scr t Kc nTg nF nB PA PV).getD i 0 ∧
      (sr2lnkrtTuAsTDPA19 Ph numJ nP Scr t Kc nTg nF nB PA PV).getD i 0 + 16 ≤ lim.word)
    (hbX : (EDG : ℤ) + 16 ≤ lim.word ∧ (nE : ℤ) + 16 ≤ lim.word ∧ (CLS : ℤ) + 16 ≤ lim.word ∧ (nT : ℤ) + 16 ≤ lim.word ∧
      (TUP : ℤ) + 16 ≤ lim.word ∧ (N : ℤ) + 16 ≤ lim.word)
    (hwWc : (Wc : ℤ) ≤ lim.word) (hbNW : ((z.nW * Wc : ℕ) : ℤ) + 16 ≤ lim.word)
    (hbL : ∀ i < 30, 0 ≤ (sr2lnkrtTuAsTDPLayVals B0 z).getD i 0 ∧ (sr2lnkrtTuAsTDPLayVals B0 z).getD i 0 + 16 ≤ lim.word)
    (hbEx : ∀ i, i ≠ 13 → i ≠ 14 → i ≠ 16 → i ≠ 17 → ((sr2lnkrtTuAsTDQEx N nE EDG CLS (nTg / nF) nP pO q u i : ℕ) : ℤ) + 16 ≤ lim.word)
    (hbT : ∀ k, k ≠ 126 → k ≠ 128 → k ≠ 129 → k ≠ 69 → k ≠ 71 → k ≠ 72 → 0 ≤ sr2lnkrtTuAsTDQTVals q k ∧ sr2lnkrtTuAsTDQTVals q k + 16 ≤ lim.word)
    (hbU : ∀ k, 0 ≤ sr2lnkrtTuAsTDQUVals u k ∧ sr2lnkrtTuAsTDQUVals u k + 16 ≤ lim.word)
    (p1 : ((q.nGc * q.nT : ℕ) : ℤ) ≤ lim.word) (p2 : ((8 * q.nT : ℕ) : ℤ) ≤ lim.word)
    (p3 : ((4 * u.FiIB : ℕ) : ℤ) ≤ lim.word) (p4 : ((8 * q.nE : ℕ) : ℤ) ≤ lim.word) (p5 : ((9 * q.nE : ℕ) : ℤ) ≤ lim.word)
    (p6 : ((q.nI * q.nE + 1 : ℕ) : ℤ) ≤ lim.word)
    (hps5 : ps.length = 5) (hpl : ∀ i, 1 ≤ i → i < 5 → loc i = (ps.getD i 0 : ℤ)) (hNps : N = ps.getD 0 0)
    (hScrE : Scr = P + np) (hPh : Ph = P + sr2lnkrtTuAsASMCpyBnd c0' K0 ps)
    (hjX : c + 85 ≤ jX ∧ (jX < K2 ∨ K2 + 304 ≤ jX) ∧ loc jX = 0) (hjD : c + 85 ≤ jD ∧ (jD < K2 ∨ K2 + 304 ≤ jD) ∧ loc jD = 0)
    (hjN : c + 85 ≤ jN ∧ (jN < K2 ∨ K2 + 304 ≤ jN) ∧ loc jN = 0) (hjB' : c + 85 ≤ jB ∧ (jB < K2 ∨ K2 + 304 ≤ jB) ∧ loc jB = 0)
    (hXD : jX ≠ jD) (hXN : jX ≠ jN) (hXB : jX ≠ jB) (hDN : jD ≠ jN) (hDB : jD ≠ jB) (hNB : jN ≠ jB)
    (hsh : P'[pSh]? = some sr2lkrtShiftBody) (hc1 : 1 ≤ c0')
    (hwBnd : ((sr2lnkrtTuAsASMCpyBnd c0' K0 ps : ℕ) : ℤ) ≤ lim.word)
    (hnpQ : np ≤ sr2lnkrtTuAsASMCpyBnd c0' K0 ps)
    (htop : P + sr2lnkrtTuAsASMCpyBnd c0' K0 ps + np ≤ lim.space)
    (hv : ∀ j < np, 0 ≤ μ (P + j) ∧ μ (P + j) ≤ lim.word)
    {tailS : Stmt} {Tt : ℕ} {Q : State → Prop}
    (htail : ∀ loc' : ℕ → ℤ, ∀ μ4 : ℕ → ℤ, Sr2lnkrtTuAsTD12Out c jFR jPOOL jPB K PB loc' h z B0 pl →
      Sr2lnkrtTuAsTD8Hdr c jFR jPOOL loc' h → Sr2lnkrtTuAsTD12Pre c loc' h B0 pl → sr2lnkrtTuAsWP1eKeep c loc loc' →
      (∃ μ1' : ℕ → ℤ, Mfr μ1' ∧ Sr2lnkrtTuExt PB D B0 E μ1' μ4) → Sr2lnkrtTuChACHolds μ4 done0 → Ends lim P' d tailS ⟨loc', μ4⟩ Tt Q) :
    Ends lim P' d (sr2lnkrtTuAsTDQPro c M pdiv ppv pO ;; (sr2lnkrtTuAsASMCpyStage c pSh jX jD jN jB c0' K0 np ;; (sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsTP12Sets c K2) ;;
      (sr2lnkrtTuAsTDCall pFr (sr2lnkrtTuAsTP12FrJs c jFR jPOOL jPB K2 B0 (sr2lnkrtTuAsTP13z0 z) (sr2lnkrtTuAsTP13h0 B0 z Ph t Kc FR nF nB PV PA numJ nP EDG POOL q.numR (sr2lnkrtTuAsTP13Ex0 N nE EDG CLS (nTg / nF) nP pO))) ;;
      (sr2lnkrtTuAsTDQP2 (c + 25) ;; (sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsTP13BSets c jPOOL K3) ;;
      (sr2lnkrtTuAsTDCall pB (sr2lnkrtTuAsTP12BJs c jFR jPOOL jPB K3 B0 z (sr2lnkrtTuAsTP13hB B0 z Ph t Kc FR nF nB PV PA numJ nP EDG POOL q.numR (sr2lnkrtTuAsTP13ExB N nE EDG CLS (nTg / nF) nP pO (sr2lnkrtTuChAE B0 z))) numJ nP PA POOL) ;; (sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsTDQTSets c q.nGc q.Wc) ;;
      (sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsWP1cIBSet c K3 Wc) ;; (sr2lnkrtTuAsTDCall pIB (sr2lnkrtTuAsWP1cJsIB c K3 jPB) ;; (sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsTDQUSets c u.nGc) ;;
      (sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsTD12Sets c K) ;; tailS)))))))))))) ⟨loc, μ⟩
      ((((60 + (75 + sr2lnkrexmLdT nTg nF) + (75 + sr2lnkrexmLdT numJ nP) + 30 + (45 + Tpv)) + 371) + sr2lnkrtTuAsASMCpyT K0 np + 1500 +
        ((sr2lnkrtTuAsTP12FrJs c jFR jPOOL jPB K2 B0 (sr2lnkrtTuAsTP13z0 z) (sr2lnkrtTuAsTP13h0 B0 z Ph t Kc FR nF nB PV PA numJ nP EDG POOL q.numR (sr2lnkrtTuAsTP13Ex0 N nE EDG CLS (nTg / nF) nP pO))).length + 2 + Tfr) + 280 + 1520 + ((sr2lnkrtTuAsTP12BJs c jFR jPOOL jPB K3 B0 z (sr2lnkrtTuAsTP13hB B0 z Ph t Kc FR nF nB PV PA numJ nP EDG POOL q.numR (sr2lnkrtTuAsTP13ExB N nE EDG CLS (nTg / nF) nP pO (sr2lnkrtTuChAE B0 z))) numJ nP PA POOL).length + 2 + Tb) + 500 + ((sr2lnkrtTuAsWP1cJsIB c K3 jPB).length + 2 + Tib) + 460 + 1500) + Tt) Q := by
  refine Ends.mono (T := ((60 + (75 + sr2lnkrexmLdT nTg nF) + (75 + sr2lnkrexmLdT numJ nP) + 30 + (45 + Tpv)) + 371) + sr2lnkrtTuAsASMCpyT K0 np + 1500 +
        ((sr2lnkrtTuAsTP12FrJs c jFR jPOOL jPB K2 B0 (sr2lnkrtTuAsTP13z0 z) (sr2lnkrtTuAsTP13h0 B0 z Ph t Kc FR nF nB PV PA numJ nP EDG POOL q.numR (sr2lnkrtTuAsTP13Ex0 N nE EDG CLS (nTg / nF) nP pO))).length + 2 + Tfr) + 280 + (1520 + (((sr2lnkrtTuAsTP12BJs c jFR jPOOL jPB K3 B0 z (sr2lnkrtTuAsTP13hB B0 z Ph t Kc FR nF nB PV PA numJ nP EDG POOL q.numR (sr2lnkrtTuAsTP13ExB N nE EDG CLS (nTg / nF) nP pO (sr2lnkrtTuChAE B0 z))) numJ nP PA POOL).length + 2 + Tb) + (500 + (160 + (((sr2lnkrtTuAsWP1cJsIB c K3 jPB).length + 2 + Tib) + (300 + (1500 + Tt)))))))) ?_
    (by omega) fun _ h => h
  have hRq : loc (c + 125) = q.numR := by
    have := hin0 125 (by simp)
    simpa [sr2lnkrtTuAsTDQTVals] using this
  refine sr2lnkrtTuAsASMCpy_s1 c M P numJ nP pO Scr t Kc nTg nF nB PA PV pdiv ppv iDiv iPow iLog Dpv Tpv Ph pSh jX jD jN jB c0' K0 np ps hpd hpp hdiv hpow hlog
    h2 h3 h9 h11 h14 hpa hs hw0 hwt hwK hwT hwF hwB hwA hnF hnP hPA hnJ hnPw hpO hScr hW1 hW2 hw1 hw2 hw3 hw4 hsp hsw hd
    hG hD hDdiv hspP hin EDG nE CLS nT TUP N B0 z hz1 hz2 hz3 hz7 hz8 hz9 hB0 hwL h16 hlE hlU hlN h1 hEs hCs hw1' hwE
    hE hC hT hwnE hwC hwT' hEDs hCLSs hspO c0 pFr Tfr Mfr Mb jFR jPOOL jPB K2 PB FR POOL q.numR hb Q0 qf hjF hjO hjB hK2
    hjK2.1 hjK2.2.1 hjK2.2.2 hFRv hPOv hPBv hRq hzg hzI hzS hbL0 hMfr hFr hMb (by omega) hps5 hpl hNps hScrE hPh hjX hjD hjN hjB' hXD hXN hXB hDN hDB hNB hsh hc1 hwBnd hnpQ htop hv ?_
  intro loc2 μ2 hS1 hM2
  refine sr2lnkrtTuAsTP13_s2a (d := d) c Ph numJ nP Scr t Kc nTg nF nB PA PV nE CLS nT EDG N pO B0 K2 K3 jFR jPOOL jPB PB FR POOL q.numR z c0
    hS1 hz3 hz8 hzg hjF hjO hjB hK2 hjK2.1 hjK2.2.1 hjK2.2.2 hK3 hjK3.1 hjK3.2.1 hjK3.2.2 hFRv hPOv hPBv hRq hlE hzI hzS hbL h16
    hbCh hbIW hbJ q pB Tb Mb Mt hM2 hB (by omega) hwT0 hwT1 hwT2 hwD hnGq0 hW3 hnI hs1 hs2 hMt
    (sr2lnkrtTuAsTP13_tailin c K2 Ph numJ nP Scr t Kc nTg nF nB PA PV nE CLS nT EDG N pO B0 z loc loc2 q hS1 hin0 c0 hK2 hqJ hqK hqG hqP hqI
      hqT hqE hqOJ hqJO hqV hqR hqEnd) ?_
  intro loc3 μ3 hMt3 hT3 hTf3
  have hub : ∀ x ∈ (sr2lnkrtTuAsTDQTSets c q.nGc q.Wc).map Prod.fst ++ sr2lnkrtTuAsTDQTKnown c, x < K3 := by
    intro x hx
    have := whTBnd hx
    omega
  have hub109 : ∀ x ∈ (sr2lnkrtTuAsTDQTSets c q.nGc q.Wc).map Prod.fst ++ sr2lnkrtTuAsTDQTKnown c, x ≠ c + 55 + 54 := by
    intro x hx
    have := whTBnd hx
    omega
  have hqn : q.nT = nT := hqT.trans hz1
  have hvq : ∀ k, c + k ∈ (sr2lnkrtTuAsTDQTSets c q.nGc q.Wc).map Prod.fst ++ sr2lnkrtTuAsTDQTKnown c → k < 170 → k ≠ 109 → k ≠ 54 → k ≠ 61 → k ≠ 62 →
      ∀ loc3' : ℕ → ℤ, (∀ x, x ≠ K3 → x ≠ c + 55 + 54 → x ≠ c + 54 → x ≠ c + 61 → x ≠ c + 62 → loc3' x = loc3 x) →
      loc3' (c + k) = sr2lnkrtTuAsTDQTVals q k := by
    intro k hk hk170 hk109 hk54 hk61 hk62 loc3' hf
    rw [hf _ (by omega) (by omega) (by omega) (by omega) (by omega), hT3 _ hk, sr2lnkrtTuAsTDQT_key]
  have h10 : loc3 (c + 10) = ((3 * nB : ℕ) : ℤ) := by
    obtain ⟨hA', _⟩ := hS1
    rw [hTf3 _ (by omega) (fun hh => by
      have := sr2lnkrtTuAsTD15_Tdest c q.nGc q.Wc _ hh; omega) (Or.inl (by omega))]
    have := hA' 10 (by norm_num)
    simpa [sr2lnkrtTuAsTDPA19, sr2lnkrtTuAsTDPAVals, sr2lnkrtTuAsTDPRdVals] using this
  have h26 : loc3 (c + 26) = (nT : ℤ) := by
    have hm : c + 26 ∈ (sr2lnkrtTuAsTDQTSets c q.nGc q.Wc).map Prod.fst ++ sr2lnkrtTuAsTDQTKnown c := by
      simp [sr2lnkrtTuAsTDQTSets, sr2lnkrtTuAsTDQTKnown]
    rw [hT3 _ hm, sr2lnkrtTuAsTDQT_key]
    simp [sr2lnkrtTuAsTDQTVals, hqn]
  obtain ⟨hA, h20, h21, h22, hL, hKn, hF⟩ := hS1
  have h25 : loc3 (c + 25) = (B0 : ℤ) := by
    rw [hTf3 _ (by omega) (fun hh => by
      have := sr2lnkrtTuAsTD15_Tdest c q.nGc q.Wc _ hh; omega) (Or.inl (by omega))]
    have := hL 0 (by norm_num)
    rw [Nat.add_zero] at this
    rw [this]; rfl
  have hPB3 : loc3 jPB = (PB : ℤ) := by
    rw [hTf3 _ (by omega) (fun hh => by
      have := sr2lnkrtTuAsTD15_Tdest c q.nGc q.Wc _ hh; omega) (Or.inl hjK3.2.2)]
    rw [hF jPB (by omega) (by unfold Sr2lnkrtTuAsTP13Fr; omega) (Or.inl hjK2.2.2)]
    exact hPBv
  have hL3 : ∀ i, i < 30 → loc3 (c + 25 + i) = (sr2lnkrtTuAsTDPLayVals B0 z).getD i 0 := fun i hi => by
    rw [hTf3 _ (by omega) (fun hh => by
      have := sr2lnkrtTuAsTD15_Tdest c q.nGc q.Wc _ hh; omega) (Or.inl (by omega))]
    exact hL i hi
  have hA20 : loc3 (c + 45) = (sr2lnkrtTuAsTDPLayVals B0 z).getD 20 0 := hL3 20 (by norm_num)
  have hA2 : loc3 (c + 27) = (sr2lnkrtTuAsTDPLayVals B0 z).getD 2 0 := hL3 2 (by norm_num)
  have hA3 : loc3 (c + 28) = (sr2lnkrtTuAsTDPLayVals B0 z).getD 3 0 := hL3 3 (by norm_num)
  have h54q : loc2 (c + 54) = sr2lnkrtTuAsTDQTTgt c q (c + 54) := by
    have hm : c + 54 ∈ (sr2lnkrtTuAsTDQTSets c q.nGc q.Wc).map Prod.fst ++ sr2lnkrtTuAsTDQTKnown c := by
      simp [sr2lnkrtTuAsTDQTSets, sr2lnkrtTuAsTDQTKnown]
    rw [← hT3 _ hm, hTf3 _ (by omega) (fun hh => by
      have := sr2lnkrtTuAsTD15_Tdest c q.nGc q.Wc _ hh; omega) (Or.inl (by omega))]
  refine sr2lnkrtTuAsWP1c_s2b (d := d) c c0 u pIB K3 jPB Wc hK3 Tib Mt Mu hMt3 q.ibA (nT + 1) B0 PB [q.ibA, pl.CRa, q.nlA] hIB
    (by omega) hwu hnGu hsu hwau hibu (fun μ4 hm => (hMu μ4 hm).1) ?_ (by rw [h26]; exact hbX.2.2.2.1)
    (by rw [h26]; positivity) h16 (3 * nB) h10 (by have := hbA 10 (by norm_num); simpa [sr2lnkrtTuAsTDPA19, sr2lnkrtTuAsTDPAVals, sr2lnkrtTuAsTDPRdVals] using this.2) hwWc
    (by have := hbNW; rw [hz3] at this; linarith)
    _ _ _ pl.ID hA20 hA2 hA3 (hbL 20 (by norm_num)).1 (hbL 2 (by norm_num)).1 (hbL 3 (by norm_num)).1 hID.symm
    (by rw [h26]; exact hbID) ?_ ?_
  · intro k hk
    have hmem : c + k ∈ (sr2lnkrtTuAsTDQTSets c q.nGc q.Wc).map Prod.fst ++ sr2lnkrtTuAsTDQTKnown c := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [sr2lnkrtTuAsTDQTSets, sr2lnkrtTuAsTDQTKnown]
    rw [hT3 _ hmem, sr2lnkrtTuAsTDQT_key]
    subst hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [sr2lnkrtTuAsTDQTVals, sr2lnkrtTuAsTDQUVals]
  · intro loc3' hK3v hK61 hf
    have e140 := hvq 140 (by simp [sr2lnkrtTuAsTDQTSets]) (by omega) (by omega) (by omega) (by omega) (by omega) loc3' hf
    have e139 := hvq 139 (by simp [sr2lnkrtTuAsTDQTSets]) (by omega) (by omega) (by omega) (by omega) (by omega) loc3' hf
    have e25 : loc3' (c + 25) = (B0 : ℤ) := by rw [hf _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h25
    have ePB : loc3' jPB = (PB : ℤ) := by rw [hf _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hPB3
    unfold Sr2lnkrtTuAsWP8IBArgs sr2lake3sStArgs sr2lnkrtTuAsWP1cJsIB
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    rw [e140, hK61, e139, e25, ePB, hK3v, h26, hCR]
    simp [sr2lnkrtTuAsTDQTVals, Sr2lnkrtTuAsTDQTIn.ibA, Sr2lnkrtTuAsTDQTIn.nlA]
  · intro loc3' loc4 μ4 hK3v h109v h54v h61v h62v hf hMu4 hU4 hUf4
    obtain ⟨_, hExt, hCh⟩ := hMu μ4 hMu4
    have hnGq : u.nGc = q.nGc := by subst hu; rfl
    have hz0 : ∀ i < 64, ((30 ≤ i ∧ i ≤ 36) ∨ (38 ≤ i ∧ i ≤ 40) ∨ 54 ≤ i) → loc (c + 55 + i) = 0 := by
      intro i hi hz
      refine hzI _ (by omega) (by omega) (fun k hk => ?_)
      have := whHi9 k hk
      omega
    refine sr2lnkrtTuAsWP1c_s3 (d := d) Wc c K2 K3 Ph numJ nP Scr t Kc nTg nF nB PA PV nE CLS nT EDG N pO B0 z q u c0 hc4 hK2 hK3 hhdef hz3 hz1 hz8 hzg ⟨hA, h20, h21, h22, hL, hKn, hF⟩ hlE
      hFRv hPOv hPBv hz0 hjF hjO hjB hjK2 hjK3 hK hFK hOK hBK
      (fun x hx h1 h2 h3 => by rw [hf x (by have := hub x hx; omega) (hub109 x hx) h1 h2 h3]; exact hT3 x hx)
      (fun x h0 hn hw h109 h54' => by
        rw [hf x (by omega) h109 h54' (fun h => hn (by subst h; simp [sr2lnkrtTuAsTDQTSets])) (fun h => hn (by subst h; simp [sr2lnkrtTuAsTDQTSets]))]
        exact hTf3 x h0 hn hw)
      (by rw [h109v, hz3]) hbNW (by rw [h54v]) (by rw [h61v, h26]) (by rw [h62v, h26]) h54q hCR hCJ hbID hU4 hUf4 hnGq hTie TUP hlU hlN hzI hbA hbX hbL hbEx hbT hbU h16 p1 p2 p3 p4 p5 p6 ?_
    intro loc' hOut hHdr hPre hkp
    exact htail loc' μ4 hOut hHdr hPre hkp hExt hCh


end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (CSE: depth-sharing compression of theorem proofs)
set_option cse true
set_option cse.minSize 8

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# BLDRI b: `CpyPro` / `Cpy_pro_ends` with class-form `hMu` (`ModSr2LayNestedKindRamTuAsASMBldRIb`)
STATEMENT table (old -> new): `Sr2lnkrtTuAsASMCpyPro.hMu : .. Ext PB D B0 E μ μ4 ..` -> `.. (∃ μ1', Mfr μ1' ∧ Ext PB D B0 E μ1' μ4) ..` (= `BldROOut.hMu`);
`CpyPro.hMfr` is kept in the curried form (`RPGMfr` split into its two conjuncts; `RPF_PR` curries `O.hMfr`, as before).
`..Cpy_pro_ends` -> `..Cpy_pro_endsI`: `htail`'s `Ext` hypothesis is the `∃ μ1'` form. Names: `Sr2lnkrtTuAsASMCpyProI`, `sr2lnkrtTuAsASMCpy_pro_endsI`.
-/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option autoImplicit false

namespace APSPResearch.Modular.SharedRows

open Light

/-- **The prologue bundle** (all hypotheses of `sr2lnkrtTuAsWP1c_meets`). -/
structure Sr2lnkrtTuAsASMCpyProI
    (lim : Limits)
    (P' : Program)
    (d : ℕ)
    (μ loc : ℕ → ℤ)
    (Wc c M P numJ nP pO Scr t Kc nTg nF nB PA PV pdiv ppv iDiv iPow iLog Dpv Tpv : ℕ)
    (Ph pSh jX jD jN jB c0' K0 np : ℕ) (ps : List ℕ)
    (ePV : Sr2lnkrexE)
    (EDG nE CLS nT TUP N B0 : ℕ)
    (z : Sr2lnkrtTuSz)
    (pFr pB pIB : ℕ)
    (Tfr Tb Tib : ℕ)
    (Mfr Mb Mt Mu : (ℕ → ℤ) → Prop)
    (q : Sr2lnkrtTuAsTDQTIn)
    (FiIB : ℕ)
    (u : Sr2lnkrtTuAsTDQUIn)
    (PB D E : ℕ)
    (done0 : List Sr2lnkrtTuChATab)
    (numR' numJ' nPv' : ℕ)
    (jFR jPOOL jPB K FR POOL : ℕ)
    (h : Sr2lnkrtTuHv)
    (pl : Sr2lnkrtTuTLPl numR' numJ' nPv')
    (K2 K3 hb : ℕ)
    (Q0 : Sr2lnkrtTuAsTLFDat)
    (qf : ℕ → ℕ)
    : Prop where
  hpd : P'[pdiv]? = some (sr2lnkrtTuAsTDPDivBody iDiv iPow iLog)
  hpp : P'[ppv]? = some (sr2lnkrexBody 3 2 iDiv iPow iLog ePV)
  hdiv : P'[iDiv]? = some srDivNatBody
  hpow : P'[iPow]? = some paPow2Body
  hlog : P'[iLog]? = some srLog2Body
  h2 : μ (P + (M + 2)) = t
  h3 : μ (P + (M + 3)) = Kc
  h9 : μ (P + (M + 9)) = nTg
  h11 : μ (P + (M + 11)) = nF
  h14 : μ (P + (M + 14)) = nB
  hpa : μ (P + 3) = PA
  hs : P + (M + 14) < lim.space
  hw0 : ((P + (M + 14) : ℕ) : ℤ) ≤ lim.word
  hwt : (t : ℤ) ≤ lim.word
  hwK : (Kc : ℤ) ≤ lim.word
  hwT : (nTg : ℤ) ≤ lim.word
  hwF : (nF : ℤ) ≤ lim.word
  hwB : ((3 * nB : ℕ) : ℤ) ≤ lim.word
  hwA : (PA : ℤ) ≤ lim.word
  hnF : 1 ≤ nF
  hnP : 1 ≤ nP
  hPA : 1 ≤ PA
  hnJ : (numJ : ℤ) ≤ lim.word
  hnPw : (nP : ℤ) ≤ lim.word
  hpO : (pO : ℤ) ≤ lim.word
  hScr : (Scr : ℤ) ≤ lim.word
  hW1 : ((16 * (nTg + nF + 2) : ℕ) : ℤ) ≤ lim.word
  hW2 : ((16 * (numJ + nP + 2) : ℕ) : ℤ) ≤ lim.word
  hw1 : (((numJ / nP + 1) * PA : ℕ) : ℤ) ≤ lim.word
  hw2 : ((nF * (nTg / nF) : ℕ) : ℤ) ≤ lim.word
  hw3 : ((numJ / nP + 1 : ℕ) : ℤ) ≤ lim.word
  hw4 : (2 : ℤ) ≤ lim.word
  hsp : Scr + (3 + sr2lnkrtTuAsTDPDivD) ≤ lim.space
  hsw : (lim.space : ℤ) ≤ lim.word
  hd : d + 1 < lim.depth
  hG : ∀ μ'' : ℕ → ℤ, (∀ a < Scr, μ'' a = μ a) → Sr2lnkrexG lim.word lim.space Scr Dpv (sr2lnkrtEdIn Scr [(P : ℤ), t, Scr] μ'') ePV [P, t, Scr] PV Tpv
  hD : 3 + sr2lnkrexDep ePV ≤ Dpv
  /-- WP1e: the division window lies in the PV window -/
  hDdiv : 3 + sr2lnkrtTuAsTDPDivD ≤ Dpv
  hspP : Scr + Dpv ≤ lim.space
  hin : ∀ i < 4, loc (c + i) = (sr2lnkrtTuAsTDPRdVals P numJ nP Scr t Kc nTg nF nB PA).getD i 0
  hz1 : z.nT = nT
  hz2 : z.nE = nE
  hz3 : z.nW = 3 * nB
  hz7 : z.nInv = (numJ / nP + 1) * PA
  hz8 : z.nI = nTg / nF
  hz9 : z.nMK = nF * (nTg / nF)
  hB0 : B0 = TUP + 1 + 16 * nT
  hwL : (sr2lnkrtTuLayEnd B0 z : ℤ) ≤ lim.word
  h16 : (16 : ℤ) ≤ lim.word
  hlE : loc (c + 19) = EDG
  hlU : loc (c + 23) = TUP
  hlN : loc (c + 24) = N
  h1 : 1 ≤ EDG
  hEs : EDG < lim.space
  hCs : CLS < lim.space
  hw1' : (1 : ℤ) ≤ lim.word
  hwE : (EDG : ℤ) ≤ lim.word
  hE : μ EDG = nE
  hC : μ (EDG - 1) = CLS
  hT : μ CLS = nT
  hwnE : (nE : ℤ) ≤ lim.word
  hwC : (CLS : ℤ) ≤ lim.word
  hwT' : (nT : ℤ) ≤ lim.word
  hEDs : EDG < Scr
  hCLSs : CLS < Scr
  c0 : 0 < c
  /-- WP1e: needed for `hkeep` (local 4 lies below the base `c`) -/
  hc4 : 4 < c
  hMfr : ∀ μ1 : ℕ → ℤ, (∀ a, (a < Scr ∨ Scr + Dpv ≤ a) → ¬(Ph ≤ a ∧ a < Ph + np) → μ1 a = μ a) →
    (∀ j < np, μ1 (Ph + j) = μ (P + j)) → Mfr μ1
  hMb : ∀ μ2, Mb μ2 → μ2 (sr2lnkrtTuLayOW B0 + z.nT) = z.totW ∧ μ2 (sr2lnkrtTuLayON B0 z + z.nT) = z.totN ∧ μ2 (sr2lnkrtTuLayOJ B0 z + z.nT) = z.totJ
  hspO : sr2lnkrtTuLayOJ B0 z + z.nT < lim.space
  hIB : ∀ μ3, Mt μ3 → ∀ args : List ℤ, Sr2lnkrtTuAsWP8IBArgs q.ibA (nT + 1) B0 PB [q.ibA, pl.CRa, q.nlA] args →
    Meets lim P' pIB (d + 1) args μ3 Tib (fun r μ4 => r = 0 ∧ Mu μ4)
  hqJ : q.numJ = numJ
  hqK : q.Kc = Kc
  hqG : q.nTg = nTg
  hqP : q.PA = PA
  hqI : q.nI = nTg / nF
  hqT : q.nT = z.nT
  hqE : q.nE = z.nE
  hqOJ : q.OJ = sr2lnkrtTuLayOJ B0 z
  hqJO : q.JOF = sr2lnkrtTuLayJOF B0 z
  hqV : q.VOF = sr2lnkrtTuLayVOF B0 z
  hqR : q.RCL = sr2lnkrtTuLayRCL B0 z
  hqEnd : q.End = sr2lnkrtTuLayEnd B0 z
  hin0 : ∀ k ∈ [125, 126, 127, 128, 129, 130, 131, 132, 162], loc (c + k) = sr2lnkrtTuAsTDQTVals q k
  hzI : ∀ x, c + 85 ≤ x → x < c + 170 → (∀ k ∈ [125, 126, 127, 128, 129, 130, 131, 132, 162], x ≠ c + k) → loc x = 0
  hwT0 : (q.sigA : ℤ) ≤ lim.word
  hwT1 : ((q.EO + q.numR : ℕ) : ℤ) ≤ lim.word
  hwT2 : ((q.LO + q.numRJ : ℕ) : ℤ) ≤ lim.word
  hwD : (q.DD : ℤ) ≤ lim.word
  hnGq0 : (q.nGc : ℤ) ≤ lim.word
  hW3 : ((3 * q.Wc : ℕ) : ℤ) ≤ lim.word
  hnI : (q.numJ : ℤ) + 1 ≤ lim.word
  hs1 : q.EO + q.numR < lim.space
  hs2 : q.LO + q.numRJ < lim.space
  hMt : ∀ μ3, Mt μ3 → μ3 (q.EO + q.numR) = q.psEIc ∧ μ3 (q.LO + q.numRJ) = q.lvN
  hu : u = ⟨q.nTg, q.nI, q.nT, q.nE, q.nGc, q.sigA, q.ibA, FiIB, q.lamB⟩
  hwu : ((u.rzA + (u.nI * u.nE + 1) : ℕ) : ℤ) ≤ lim.word
  hnGu : (u.nGc : ℤ) ≤ lim.word
  hsu : u.ibA + u.nT < lim.space
  hwau : ((u.ibA + u.nT : ℕ) : ℤ) ≤ lim.word
  hibu : u.ibA + u.nT ≤ u.sigA
  hMu : ∀ μ4, Mu μ4 → μ4 (u.ibA + u.nT) = u.FiIB ∧ (∃ μ1' : ℕ → ℤ, Mfr μ1' ∧ Sr2lnkrtTuExt PB D B0 E μ1' μ4) ∧ Sr2lnkrtTuChACHolds μ4 done0
  hhdef : h = { sr2lnkrtTuLayHv B0 z Ph t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR with ex := sr2lnkrtTuAsWP1cEx Wc pl.ID z N nE EDG CLS (nTg / nF) nP pO q u }
  hzg : z.nTg = nTg
  hFRv : loc jFR = FR
  hPOv : loc jPOOL = POOL
  hPBv : loc jPB = PB
  hjF : 0 < jFR ∧ (jFR < c ∨ c + 170 ≤ jFR)
  hjO : 0 < jPOOL ∧ (jPOOL < c ∨ c + 170 ≤ jPOOL)
  hjB : 0 < jPB ∧ (jPB < c ∨ c + 170 ≤ jPB)
  hK : c + 170 ≤ K
  hFK : jFR < K
  hOK : jPOOL < K
  hBK : jPB < K
  hTie : Sr2lnkrtTuAsTD12Pre c (sr2lnkrtTuAsASMIIdeal c q u B0 (sr2lnkrtTuLayOW B0) pl.ID pl.CRa pl.CJa) h B0 pl
  hK2 : c + 170 ≤ K2
  hK3 : c + 170 ≤ K3
  hjK2 : jFR < K2 ∧ jPOOL < K2 ∧ jPB < K2
  hjK3 : jFR < K3 ∧ jPOOL < K3 ∧ jPB < K3
  hzS : ∀ i < 30, i ∉ sr2lnkrtTuAsTDQKnown → loc (c + 55 + i) = 0
  hbL0 : ∀ i < 30, 0 ≤ (sr2lnkrtTuAsTDPLayVals B0 (sr2lnkrtTuAsTP13z0 z)).getD i 0 ∧ (sr2lnkrtTuAsTDPLayVals B0 (sr2lnkrtTuAsTP13z0 z)).getD i 0 + 16 ≤ lim.word
  hbCh : ((sr2lnkrtTuChAE B0 z : ℕ) : ℤ) ≤ lim.word
  hbIW : ((z.nI * z.totW : ℕ) : ℤ) ≤ lim.word
  hbJ : (z.totJ : ℤ) ≤ lim.word
  hFr : ∀ μ1, Mfr μ1 → ∀ args : List ℤ, Sr2lnkrtTuAsTP12FrOk PB B0 EDG (sr2lnkrtTuAsTP13z0 z) (sr2lnkrtTuAsTLFL B0 (sr2lnkrtTuAsTP13z0 z) (sr2lnkrtTuAsTP13h0 B0 z Ph t Kc FR nF nB PV PA numJ nP EDG POOL q.numR (sr2lnkrtTuAsTP13Ex0 N nE EDG CLS (nTg / nF) nP pO)) hb Q0 qf) args → Meets lim P' pFr (d + 1) args μ1 Tfr (fun r μ2 => r = 0 ∧ Mb μ2)
  hB : ∀ μ2, Mb μ2 → ∀ args : List ℤ, Sr2lnkrtTuAsTP12BOk PB B0 z (sr2lnkrtTuAsTP13hB B0 z Ph t Kc FR nF nB PV PA numJ nP EDG POOL q.numR (sr2lnkrtTuAsTP13ExB N nE EDG CLS (nTg / nF) nP pO (sr2lnkrtTuChAE B0 z))) numJ nP PA POOL args → Meets lim P' pB (d + 1) args μ2 Tb (fun r μ3 => r = 0 ∧ Mt μ3)
  hbA : ∀ i < 19, 0 ≤ (sr2lnkrtTuAsTDPA19 Ph numJ nP Scr t Kc nTg nF nB PA PV).getD i 0 ∧ (sr2lnkrtTuAsTDPA19 Ph numJ nP Scr t Kc nTg nF nB PA PV).getD i 0 + 16 ≤ lim.word
  hbX : (EDG : ℤ) + 16 ≤ lim.word ∧ (nE : ℤ) + 16 ≤ lim.word ∧ (CLS : ℤ) + 16 ≤ lim.word ∧ (nT : ℤ) + 16 ≤ lim.word ∧ (TUP : ℤ) + 16 ≤ lim.word ∧ (N : ℤ) + 16 ≤ lim.word
  hwWc : (Wc : ℤ) ≤ lim.word
  hbNW : ((z.nW * Wc : ℕ) : ℤ) + 16 ≤ lim.word
  /-- ASM-I: the ID address `DWE + nE*nW` and the CRa/CJa relations (c+54, c+61, c+62 overwrite in the IB set block) -/
  hID : (pl.ID : ℤ) = (sr2lnkrtTuAsTDPLayVals B0 z).getD 20 0 + (sr2lnkrtTuAsTDPLayVals B0 z).getD 2 0 * (sr2lnkrtTuAsTDPLayVals B0 z).getD 3 0
  hCR : pl.CRa = pl.ID + (nT + 1)
  hCJ : pl.CJa = pl.ID + (3 * nT + 1)
  hbID : (pl.ID : ℤ) + (5 * (nT : ℤ) + 2) + 16 ≤ lim.word
  hbL : ∀ i < 30, 0 ≤ (sr2lnkrtTuAsTDPLayVals B0 z).getD i 0 ∧ (sr2lnkrtTuAsTDPLayVals B0 z).getD i 0 + 16 ≤ lim.word
  hbEx : ∀ i, i ≠ 13 → i ≠ 14 → i ≠ 16 → i ≠ 17 → ((sr2lnkrtTuAsTDQEx N nE EDG CLS (nTg / nF) nP pO q u i : ℕ) : ℤ) + 16 ≤ lim.word
  hbT : ∀ k, k ≠ 126 → k ≠ 128 → k ≠ 129 → k ≠ 69 → k ≠ 71 → k ≠ 72 → 0 ≤ sr2lnkrtTuAsTDQTVals q k ∧ sr2lnkrtTuAsTDQTVals q k + 16 ≤ lim.word
  hbU : ∀ k, 0 ≤ sr2lnkrtTuAsTDQUVals u k ∧ sr2lnkrtTuAsTDQUVals u k + 16 ≤ lim.word
  p1 : ((q.nGc * q.nT : ℕ) : ℤ) ≤ lim.word
  p2 : ((8 * q.nT : ℕ) : ℤ) ≤ lim.word
  p3 : ((4 * u.FiIB : ℕ) : ℤ) ≤ lim.word
  p4 : ((8 * q.nE : ℕ) : ℤ) ≤ lim.word
  p5 : ((9 * q.nE : ℕ) : ℤ) ≤ lim.word
  p6 : ((q.nI * q.nE + 1 : ℕ) : ℤ) ≤ lim.word
  hps5 : ps.length = 5
  hpl : ∀ i, 1 ≤ i → i < 5 → loc i = (ps.getD i 0 : ℤ)
  hNps : N = ps.getD 0 0
  hScrE : Scr = P + np
  hPh : Ph = P + sr2lnkrtTuAsASMCpyBnd c0' K0 ps
  hjX : c + 85 ≤ jX ∧ (jX < K2 ∨ K2 + 304 ≤ jX) ∧ loc jX = 0
  hjD : c + 85 ≤ jD ∧ (jD < K2 ∨ K2 + 304 ≤ jD) ∧ loc jD = 0
  hjN : c + 85 ≤ jN ∧ (jN < K2 ∨ K2 + 304 ≤ jN) ∧ loc jN = 0
  hjB' : c + 85 ≤ jB ∧ (jB < K2 ∨ K2 + 304 ≤ jB) ∧ loc jB = 0
  hXD : jX ≠ jD
  hXN : jX ≠ jN
  hXB : jX ≠ jB
  hDN : jD ≠ jN
  hDB : jD ≠ jB
  hNB : jN ≠ jB
  hsh : P'[pSh]? = some sr2lkrtShiftBody
  hc1 : 1 ≤ c0'
  hwBnd : ((sr2lnkrtTuAsASMCpyBnd c0' K0 ps : ℕ) : ℤ) ≤ lim.word
  hnpQ : np ≤ sr2lnkrtTuAsASMCpyBnd c0' K0 ps
  htop : P + sr2lnkrtTuAsASMCpyBnd c0' K0 ps + np ≤ lim.space
  hv : ∀ j < np, 0 ≤ μ (P + j) ∧ μ (P + j) ≤ lim.word

set_option maxHeartbeats 16000000 in
theorem sr2lnkrtTuAsASMCpy_pro_endsI
    {lim : Limits} {P' : Program} {d : ℕ} {μ loc : ℕ → ℤ}
    {Wc c M P numJ nP pO Scr t Kc nTg nF nB PA PV pdiv ppv iDiv iPow iLog Dpv Tpv : ℕ}
    {Ph pSh jX jD jN jB c0' K0 np : ℕ} {ps : List ℕ}
    {ePV : Sr2lnkrexE} {EDG nE CLS nT TUP N B0 : ℕ} {z : Sr2lnkrtTuSz} {pFr pB pIB : ℕ}
    {Tfr Tb Tib : ℕ} {Mfr Mb Mt Mu : (ℕ → ℤ) → Prop} {q : Sr2lnkrtTuAsTDQTIn} {FiIB : ℕ} {u : Sr2lnkrtTuAsTDQUIn}
    {PB D E : ℕ} {done0 : List Sr2lnkrtTuChATab} {numR' numJ' nPv' : ℕ} {jFR jPOOL jPB K FR POOL : ℕ}
    {h : Sr2lnkrtTuHv} {pl : Sr2lnkrtTuTLPl numR' numJ' nPv'} {K2 K3 hb : ℕ} {Q0 : Sr2lnkrtTuAsTLFDat} {qf : ℕ → ℕ}
    {tailS : Stmt} {Tt : ℕ} {Q : State → Prop}
    (PR : Sr2lnkrtTuAsASMCpyProI lim P' d μ loc Wc c M P numJ nP pO Scr t Kc nTg nF nB PA PV pdiv ppv iDiv iPow iLog Dpv Tpv Ph pSh jX jD jN jB c0' K0 np ps ePV EDG nE CLS nT TUP N B0 z pFr pB pIB Tfr Tb Tib Mfr Mb Mt Mu q FiIB u PB D E done0 numR' numJ' nPv' jFR jPOOL jPB K FR POOL h pl K2 K3 hb Q0 qf)
    (htail : ∀ loc' : ℕ → ℤ, ∀ μ4 : ℕ → ℤ, Sr2lnkrtTuAsTD12Out c jFR jPOOL jPB K PB loc' h z B0 pl →
      Sr2lnkrtTuAsTD8Hdr c jFR jPOOL loc' h → Sr2lnkrtTuAsTD12Pre c loc' h B0 pl → sr2lnkrtTuAsWP1eKeep c loc loc' →
      (∃ μ1' : ℕ → ℤ, Mfr μ1' ∧ Sr2lnkrtTuExt PB D B0 E μ1' μ4) → Sr2lnkrtTuChACHolds μ4 done0 → Ends lim P' d tailS ⟨loc', μ4⟩ Tt Q) :
    Ends lim P' d (sr2lnkrtTuAsASMCpyRest Wc c M pdiv ppv pO pSh jX jD jN jB c0' K0 np pFr pB pIB K K2 K3 jPB jPOOL
      (sr2lnkrtTuAsTP15JsFr c jFR jPOOL jPB K2 B0 Ph t Kc FR nF nB PV PA numJ nP EDG POOL N nE CLS nTg pO z q)
      (sr2lnkrtTuAsTP15JsB c jFR jPOOL jPB K3 B0 Ph t Kc FR nF nB PV PA numJ nP EDG POOL N nE CLS nTg pO z q) q u tailS) ⟨loc, μ⟩
      (sr2lnkrtTuAsTP4Tpro nTg nF numJ nP Tpv + sr2lnkrtTuAsASMCpyT K0 np + 3180 +
        ((sr2lnkrtTuAsTP15JsFr c jFR jPOOL jPB K2 B0 Ph t Kc FR nF nB PV PA numJ nP EDG POOL N nE CLS nTg pO z q).length + 2 + Tfr) +
        (280 + (((sr2lnkrtTuAsTP15JsB c jFR jPOOL jPB K3 B0 Ph t Kc FR nF nB PV PA numJ nP EDG POOL N nE CLS nTg pO z q).length + 2 + Tb) + 500 + ((sr2lnkrtTuAsWP1cJsIB c K3 jPB).length + 2 + Tib) + 300 + 1500)) + Tt) Q := by
  refine Ends.mono (T := (sr2lnkrtTuAsTP4Tpro nTg nF numJ nP Tpv + sr2lnkrtTuAsASMCpyT K0 np + 1500 +
        ((sr2lnkrtTuAsTP15JsFr c jFR jPOOL jPB K2 B0 Ph t Kc FR nF nB PV PA numJ nP EDG POOL N nE CLS nTg pO z q).length + 2 + Tfr) + 280 + 1520 +
        ((sr2lnkrtTuAsTP15JsB c jFR jPOOL jPB K3 B0 Ph t Kc FR nF nB PV PA numJ nP EDG POOL N nE CLS nTg pO z q).length + 2 + Tb) + 500 + ((sr2lnkrtTuAsWP1cJsIB c K3 jPB).length + 2 + Tib) + 460 + 1500) + Tt) ?_ (by omega) fun _ h => h
  exact sr2lnkrtTuAsASMCpy_meetsI (lim := lim) (P' := P') (d := d) (μ := μ) (loc := loc) (Wc := Wc) (c := c) (M := M) (P := P) (numJ := numJ) (nP := nP) (pO := pO) (Scr := Scr) (t := t) (Kc := Kc) (nTg := nTg) (nF := nF) (nB := nB) (PA := PA) (PV := PV) (pdiv := pdiv) (ppv := ppv) (iDiv := iDiv) (iPow := iPow) (iLog := iLog) (Dpv := Dpv) (Tpv := Tpv) (Ph := Ph) (pSh := pSh) (jX := jX) (jD := jD) (jN := jN) (jB := jB) (c0' := c0') (K0 := K0) (np := np) (ps := ps) (ePV := ePV) (hpd := PR.hpd) (hpp := PR.hpp) (hdiv := PR.hdiv) (hpow := PR.hpow) (hlog := PR.hlog) (h2 := PR.h2) (h3 := PR.h3) (h9 := PR.h9) (h11 := PR.h11) (h14 := PR.h14) (hpa := PR.hpa) (hs := PR.hs) (hw0 := PR.hw0) (hwt := PR.hwt) (hwK := PR.hwK) (hwT := PR.hwT) (hwF := PR.hwF) (hwB := PR.hwB) (hwA := PR.hwA) (hnF := PR.hnF) (hnP := PR.hnP) (hPA := PR.hPA) (hnJ := PR.hnJ) (hnPw := PR.hnPw) (hpO := PR.hpO) (hScr := PR.hScr) (hW1 := PR.hW1) (hW2 := PR.hW2) (hw1 := PR.hw1) (hw2 := PR.hw2) (hw3 := PR.hw3) (hw4 := PR.hw4) (hsp := PR.hsp) (hsw := PR.hsw) (hd := PR.hd) (hG := PR.hG) (hD := PR.hD) (hDdiv := PR.hDdiv) (hspP := PR.hspP) (hin := PR.hin) (EDG := EDG) (nE := nE) (CLS := CLS) (nT := nT) (TUP := TUP) (N := N) (B0 := B0) (z := z) (hz1 := PR.hz1) (hz2 := PR.hz2) (hz3 := PR.hz3) (hz7 := PR.hz7) (hz8 := PR.hz8) (hz9 := PR.hz9) (hB0 := PR.hB0) (hwL := PR.hwL) (h16 := PR.h16) (hlE := PR.hlE) (hlU := PR.hlU) (hlN := PR.hlN) (h1 := PR.h1) (hEs := PR.hEs) (hCs := PR.hCs) (hw1' := PR.hw1') (hwE := PR.hwE) (hE := PR.hE) (hC := PR.hC) (hT := PR.hT) (hwnE := PR.hwnE) (hwC := PR.hwC) (hwT' := PR.hwT') (hEDs := PR.hEDs) (hCLSs := PR.hCLSs) (c0 := PR.c0) (hc4 := PR.hc4) (pFr := pFr) (pB := pB) (pIB := pIB) (Tfr := Tfr) (Tb := Tb) (Tib := Tib) (Mfr := Mfr) (Mb := Mb) (Mt := Mt) (Mu := Mu) (hMfr := PR.hMfr) (hMb := PR.hMb) (hspO := PR.hspO) (hIB := PR.hIB) (q := q) (FiIB := FiIB) (hqJ := PR.hqJ) (hqK := PR.hqK) (hqG := PR.hqG) (hqP := PR.hqP) (hqI := PR.hqI) (hqT := PR.hqT) (hqE := PR.hqE) (hqOJ := PR.hqOJ) (hqJO := PR.hqJO) (hqV := PR.hqV) (hqR := PR.hqR) (hqEnd := PR.hqEnd) (hin0 := PR.hin0) (hzI := PR.hzI) (hwT0 := PR.hwT0) (hwT1 := PR.hwT1) (hwT2 := PR.hwT2) (hwD := PR.hwD) (hnGq0 := PR.hnGq0) (hW3 := PR.hW3) (hnI := PR.hnI) (hs1 := PR.hs1) (hs2 := PR.hs2) (hMt := PR.hMt) (u := u) (hu := PR.hu) (hwu := PR.hwu) (hnGu := PR.hnGu) (hsu := PR.hsu) (hwau := PR.hwau) (hibu := PR.hibu) (PB := PB) (D := D) (E := E) (done0 := done0) (hMu := PR.hMu) (numR' := numR') (numJ' := numJ') (nPv' := nPv') (jFR := jFR) (jPOOL := jPOOL) (jPB := jPB) (K := K) (FR := FR) (POOL := POOL) (h := h) (pl := pl) (hhdef := PR.hhdef) (hzg := PR.hzg) (hFRv := PR.hFRv) (hPOv := PR.hPOv) (hPBv := PR.hPBv) (hjF := PR.hjF) (hjO := PR.hjO) (hjB := PR.hjB) (hK := PR.hK) (hFK := PR.hFK) (hOK := PR.hOK) (hBK := PR.hBK) (hTie := PR.hTie) (K2 := K2) (K3 := K3) (hb := hb) (Q0 := Q0) (qf := qf) (hK2 := PR.hK2) (hK3 := PR.hK3) (hjK2 := PR.hjK2) (hjK3 := PR.hjK3) (hzS := PR.hzS) (hbL0 := PR.hbL0) (hbCh := PR.hbCh) (hbIW := PR.hbIW) (hbJ := PR.hbJ) (hFr := PR.hFr) (hB := PR.hB) (hbA := PR.hbA) (hbX := PR.hbX) (hwWc := PR.hwWc) (hbNW := PR.hbNW) (hID := PR.hID) (hCR := PR.hCR) (hCJ := PR.hCJ) (hbID := PR.hbID) (hbL := PR.hbL) (hbEx := PR.hbEx) (hbT := PR.hbT) (hbU := PR.hbU) (p1 := PR.p1) (p2 := PR.p2) (p3 := PR.p3) (p4 := PR.p4) (p5 := PR.p5) (p6 := PR.p6) (hps5 := PR.hps5) (hpl := PR.hpl) (hNps := PR.hNps) (hScrE := PR.hScrE) (hPh := PR.hPh) (hjX := PR.hjX) (hjD := PR.hjD) (hjN := PR.hjN) (hjB' := PR.hjB') (hXD := PR.hXD) (hXN := PR.hXN) (hXB := PR.hXB) (hDN := PR.hDN) (hDB := PR.hDB) (hNB := PR.hNB) (hsh := PR.hsh) (hc1 := PR.hc1) (hwBnd := PR.hwBnd) (hnpQ := PR.hnpQ) (htop := PR.htop) (hv := PR.hv) (htail := htail)

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDCPY e: primed EZ record (`ModSr2LayNestedKindRamTuAsASMBldCpye`)

ADAPTER: `Sr2lnkrtTuAsASMEZRes` -> `Sr2lnkrtTuAsASMCpyEZRes` (new fields `Ph pSh jX jD jN jB c0' K0 ps` after `P`; `PR` is `ASMCpyPro`;
`TM` first arg gains `+ CpyT K0 np`); `sr2lnkrtTuAsASMEZRest` -> `sr2lnkrtTuAsASMCpyEZRest` (= `ASMCpyRest ..` with `JsFr/JsB .. Ph ..`);
`sr2lnkrtTuAsASMEZ_rest_ends` -> `sr2lnkrtTuAsASMCpyEZ_rest_ends`. `ASMEZ_meets` (EZa) is generic in `Rest`, unchanged.
-/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Light

/-- `Sr2lnkrtTuAsWP1cRes` without `hcode`, with `hnE0`. -/
structure Sr2lnkrtTuAsASMCpyEZRes (lim : Limits) (P' : Program) (d : ℕ) (μ0 : ℕ → ℤ) (args : List ℤ)
    (R : ℤ → (ℕ → ℤ) → Prop) (T0 i : ℕ) : Type where
  /-- `Γ.nktW`, the program numeral of the `ex 54` set -/
  Wc : ℕ
  loc : ℕ → ℤ
  μ1 : ℕ → ℤ
  c : ℕ
  M : ℕ
  P : ℕ
  Ph : ℕ
  pSh : ℕ
  jX : ℕ
  jD : ℕ
  jN : ℕ
  jB : ℕ
  c0' : ℕ
  K0 : ℕ
  ps : List ℕ
  numJ : ℕ
  nP : ℕ
  pO : ℕ
  Scr : ℕ
  t : ℕ
  Kc : ℕ
  nTg : ℕ
  nF : ℕ
  nB : ℕ
  PA : ℕ
  PV : ℕ
  pdiv : ℕ
  ppv : ℕ
  iDiv : ℕ
  iPow : ℕ
  iLog : ℕ
  Dpv : ℕ
  Tpv : ℕ
  ePV : Sr2lnkrexE
  EDG : ℕ
  nE : ℕ
  CLS : ℕ
  nT : ℕ
  TUP : ℕ
  N : ℕ
  B0 : ℕ
  z : Sr2lnkrtTuSz
  pFr : ℕ
  pB : ℕ
  pIB : ℕ
  Tfr : ℕ
  Tb : ℕ
  Tib : ℕ
  Mfr : (ℕ → ℤ) → Prop
  Mb : (ℕ → ℤ) → Prop
  Mt : (ℕ → ℤ) → Prop
  Mu : (ℕ → ℤ) → Prop
  q : Sr2lnkrtTuAsTDQTIn
  FiIB : ℕ
  u : Sr2lnkrtTuAsTDQUIn
  PB : ℕ
  D : ℕ
  E : ℕ
  done0 : List Sr2lnkrtTuChATab
  numR' : ℕ
  numJ' : ℕ
  nPv' : ℕ
  jFR : ℕ
  jPOOL : ℕ
  jPB : ℕ
  K : ℕ
  FR : ℕ
  POOL : ℕ
  h : Sr2lnkrtTuHv
  pl : Sr2lnkrtTuTLPl numR' numJ' nPv'
  K2 : ℕ
  K3 : ℕ
  hb : ℕ
  Q0d : Sr2lnkrtTuAsTLFDat
  qf : ℕ → ℕ
  Zb : ℕ
  Λ : Sr2lnkrexrL
  ks : ℕ → ℕ
  dg : ℕ → ℕ
  Dm : ℕ
  pS : ℕ
  pG : ℕ
  fin : Stmt
  Tld : ℕ
  Tfin : ℕ
  cP : ℕ
  cF : ℕ
  Zc : ℕ
  Y1 : ℕ
  Q0 : ℕ
  nU : ℕ
  mE : ℕ
  nSE : ℕ
  nE2 : ℕ
  mL : ℕ
  nSL : ℕ
  nI : ℕ
  nT2 : ℕ
  cR : ℕ → ℕ
  cJ : ℕ → ℕ
  /-- loader parameters (`ne = es.length`, `np`, wEdges bound constants) -/
  iE : ℕ
  ne : ℕ
  np : ℕ
  cE : ℕ
  dE : ℕ
  sb : ℕ
  /-- WP7b back-end data: `RECE` (Ed out base, local `c+19`), `numI` (`c+162`), `w` (`lw = 4` holds `2^w`) -/
  RECE : ℕ
  numI : ℕ
  w : ℕ
  /-- the IB-stage input tables (`Mt` carries `ChACHolds μ3 doneIB`) -/
  doneIB : List Sr2lnkrtTuChATab
  /-- dummy placed lists and tail index lists of the uniform tail statement -/
  Lp1 : List Sr2lnkrtTuChAStg
  Lp2 : List Sr2lnkrtTuChAStg
  J1 : List (List ℕ)
  /-- **loader correctness** (TP16): see the TP15a docstring -/
  hld : Ends lim P' d (sr2lnkrtTuAsWP1cLd c iE ne np cE dE sb) ⟨Light.frame args, μ0⟩ Tld (fun σ => σ = ⟨loc, μ1⟩)
  /-- **the bypass guard**: this record describes the NONEMPTY branch -/
  hnE0 : 0 < nE
  /-- the tail equation (`TP15_tail_eq` hypotheses) -/
  hp1 : (sr2lnkrtTuTLL1 h z B0 pl).map Sr2lnkrtTuChAStg.p = Lp1.map Sr2lnkrtTuChAStg.p
  hp2 : (sr2lnkrtTuTLL2 B0 pl).map Sr2lnkrtTuChAStg.p = Lp2.map Sr2lnkrtTuChAStg.p
  hJ1 : J1 = sr2lnkrtTuAsTD11J c jFR jPOOL jPB K (sr2lnkrtTuAsTD11KdL1 h pl) 0
  PR : Sr2lnkrtTuAsASMCpyPro lim P' d μ1 loc Wc c M P numJ nP pO Scr t Kc nTg nF nB PA PV pdiv ppv iDiv iPow iLog Dpv Tpv Ph pSh jX jD jN jB c0' K0 np ps ePV EDG nE CLS nT TUP N B0 z pFr pB pIB Tfr Tb Tib Mfr Mb Mt Mu q FiIB u PB D E done0 numR' numJ' nPv' jFR jPOOL jPB K FR POOL h pl K2 K3 hb Q0d qf
  TL : Sr2lnkrtTuAsTP15Tail lim P' d h z PB D B0 E Zb μ1 done0 Λ ks dg Dm pl pS pG
  BE : Sr2lnkrtTuAsWP7bBackEnd lim P' d μ1 c jFR jPOOL jPB K PB D B0 E 4 RECE TUP numI w h z pl done0 fin Tfin
    (fun σ => R (σ.loc 0) σ.mem)
  /-- `Mt` carries the IB input tables -/
  mtIn : ∀ μ3, Mt μ3 → Sr2lnkrtTuChACHolds μ3 doneIB
  /-- scratch window `[Scr, Scr+Dpv)` lies in `[PB, PB+D)` (`Scr = PB + np`); WP4 supplies (used by WP8's `hFo`) -/
  hDpv : np + Dpv ≤ D
  /-- `TP14`'s depth premise `hd4` -/
  hd4 : d + 4 < lim.depth
  /-- the tail-end locals of the loader post (`WP7b_loader` instance) -/
  hLoc0 : Sr2lnkrtTuAsWP7bLoc c 4 loc RECE TUP numI w
  BC : Sr2lnkrtTuAsTP15BeCount nU mE nSE nE2 mL nSL nI nT2 (Zc * Y1) Q0 cR cJ
  hY1 : 1 ≤ Y1
  TM : Sr2lnkrtTuAsTP15Time (Tld + sr2lnkrtTuAsTP4Tpro nTg nF numJ nP Tpv + sr2lnkrtTuAsASMCpyT K0 np + 3180)
    ((sr2lnkrtTuAsTP15JsFr c jFR jPOOL jPB K2 B0 Ph t Kc FR nF nB PV PA numJ nP EDG POOL N nE CLS nTg pO z q).length + 2 + Tfr)
    (((sr2lnkrtTuAsTP15JsB c jFR jPOOL jPB K3 B0 Ph t Kc FR nF nB PV PA numJ nP EDG POOL N nE CLS nTg pO z q).length + 2 + Tb) +
      ((sr2lnkrtTuAsWP1cJsIB c K3 jPB).length + 2 + Tib)) (sr2lnkrtTuAsTMT PB h z B0 pl Tfin) Tfin
    (sr2lnkrtTuBeT nU mE nSE nE2 mL nSL nI cR cJ nT2) ((Zc + 1) * (Y1 * Q0)) cP cF
  habs : (cP + cF + 102648) * ((Zc + 1) * (Y1 * Q0)) ≤ T0


/-- The `Rest` statement of an `EZRes` (verbatim from the old `hcode`). -/
def sr2lnkrtTuAsASMCpyEZRest {lim : Limits} {P' : Program} {d : ℕ} {μ0 : ℕ → ℤ} {args : List ℤ}
    {R : ℤ → (ℕ → ℤ) → Prop} {T0 i : ℕ} (SY : Sr2lnkrtTuAsASMCpyEZRes lim P' d μ0 args R T0 i) : Stmt :=
  sr2lnkrtTuAsASMCpyRest SY.Wc SY.c SY.M SY.pdiv SY.ppv SY.pO SY.pSh SY.jX SY.jD SY.jN SY.jB SY.c0' SY.K0 SY.np SY.pFr SY.pB SY.pIB SY.K SY.K2 SY.K3 SY.jPB SY.jPOOL
    (sr2lnkrtTuAsTP15JsFr SY.c SY.jFR SY.jPOOL SY.jPB SY.K2 SY.B0 SY.Ph SY.t SY.Kc SY.FR SY.nF SY.nB SY.PV SY.PA SY.numJ SY.nP SY.EDG SY.POOL SY.N SY.nE SY.CLS SY.nTg SY.pO SY.z SY.q)
    (sr2lnkrtTuAsTP15JsB SY.c SY.jFR SY.jPOOL SY.jPB SY.K3 SY.B0 SY.Ph SY.t SY.Kc SY.FR SY.nF SY.nB SY.PV SY.PA SY.numJ SY.nP SY.EDG SY.POOL SY.N SY.nE SY.CLS SY.nTg SY.pO SY.z SY.q) SY.q SY.u
    (sr2lnkrtTuAsTP15TailS SY.pS SY.pG SY.Lp1 SY.Lp2 SY.J1 (sr2lnkrtTuAsTD12JS SY.K)
      (sr2lnkrtTuAsTD11J SY.c SY.jFR SY.jPOOL SY.jPB SY.K sr2lnkrtTuAsTD11KdL2 26) (sr2lnkrtTuAsTD12JG SY.c SY.jFR SY.jPOOL SY.jPB SY.K) SY.fin)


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


/-!
# BLDCPY f: canonical `Rest'`, `rest_core'`, the `pSh` helper and the fresh copy locals (`ModSr2LayNestedKindRamTuAsASMBldCpyf`)

ADAPTER (old -> new)
* `sr2lnkrtTuAsASMGRestC W0 G0 m nb hT tsz pO0 pB`          -> `sr2lnkrtTuAsASMCpyRestC W0 G0 m nb hT tsz pO0 pSh K0 np pB`
  (`ASMCpyRest` with `jX..jB = CpyJX..CpyJB m = WP1K m + 3000..3003`, `c0' = 1`; `JsFr/JsB` stay the P-free canonical lists).
* `sr2lnkrtTuAsASMGuard_rest_core` (EZRes pins) -> `sr2lnkrtTuAsASMCpy_rest_core` (`ASMCpyEZRes`; extra pins `pSh jX jD jN jB c0' K0 np`).
  BldA `rest_eq` -> re-point by `ASMCpy_rest_core`; the design field `Input.rest nl hb` must become
  `ASMCpyRestC (sr2lnkreDn18WnC L nc) L.nb m L.nb hT tsz (L.np-1) pSh K0 np (entry hT tsz)` with
  `pSh = ASMCpyPSh hT tsz = Prefill.entry hT tsz + 1`, `K0 = WideK`, `np = sr2lnkrmNp L.nb 0`.
* helpers: `Prefill.extra L nc nl hT tsz` -> `ASMCpyExtra L nc nl hT tsz` (= extra ++ [sr2lkrtShiftBody]);
  `Prefill.lookup` -> `ASMCpy_lookup` (four old facts and `P[CpyPSh hT tsz]? = some sr2lkrtShiftBody`);
  `Prefill.prefix_at` -> `ASMCpy_prefix_at` (drop the whole extra). `A.helpers` : replace `Prefill.extra` by `ASMCpyExtra`.
* fresh locals: `ASMCpy_fresh` (indices `>= c+85`, above the `K2` window `[K2, K2+304)`, pairwise distinct, for every `m`).
  Grep evidence: static expressions use local numerals only up to `K+528` (and `c+700`, `K+2000` once); `K+3000..3003` do not occur.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Light

def sr2lnkrtTuAsASMCpyJX (m : ℕ) : ℕ := sr2lnkrtTuAsWP1K m + 3000
def sr2lnkrtTuAsASMCpyJD (m : ℕ) : ℕ := sr2lnkrtTuAsWP1K m + 3001
def sr2lnkrtTuAsASMCpyJN (m : ℕ) : ℕ := sr2lnkrtTuAsWP1K m + 3002
def sr2lnkrtTuAsASMCpyJB (m : ℕ) : ℕ := sr2lnkrtTuAsWP1K m + 3003

theorem sr2lnkrtTuAsASMCpy_fresh (m : ℕ) :
    (∀ j ∈ [sr2lnkrtTuAsASMCpyJX m, sr2lnkrtTuAsASMCpyJD m, sr2lnkrtTuAsASMCpyJN m, sr2lnkrtTuAsASMCpyJB m],
      sr2lnkrtTuAsWP1c m + 85 ≤ j ∧ sr2lnkrtTuAsWP1K2 m + 304 ≤ j ∧ sr2lnkrtTuAsWP1K m + 2000 < j) ∧
    sr2lnkrtTuAsASMCpyJX m ≠ sr2lnkrtTuAsASMCpyJD m ∧ sr2lnkrtTuAsASMCpyJX m ≠ sr2lnkrtTuAsASMCpyJN m ∧
    sr2lnkrtTuAsASMCpyJX m ≠ sr2lnkrtTuAsASMCpyJB m ∧ sr2lnkrtTuAsASMCpyJD m ≠ sr2lnkrtTuAsASMCpyJN m ∧
    sr2lnkrtTuAsASMCpyJD m ≠ sr2lnkrtTuAsASMCpyJB m ∧ sr2lnkrtTuAsASMCpyJN m ≠ sr2lnkrtTuAsASMCpyJB m := by
  simp only [sr2lnkrtTuAsASMCpyJX, sr2lnkrtTuAsASMCpyJD, sr2lnkrtTuAsASMCpyJN, sr2lnkrtTuAsASMCpyJB,
    sr2lnkrtTuAsWP1c, sr2lnkrtTuAsWP1K, sr2lnkrtTuAsWP1K2, List.mem_cons, List.not_mem_nil, or_false]
  refine ⟨?_, by omega, by omega, by omega, by omega, by omega, by omega⟩
  intro j hj
  rcases hj with rfl | rfl | rfl | rfl <;> omega







end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDCPY g: the producer of `hv` (`ModSr2LayNestedKindRamTuAsASMBldCpyg`)

`hv : ∀ j < np, 0 ≤ μ (PB + j) ∧ μ (PB + j) ≤ lim.word` of `ASMCpy_ends/_s1/_meets/Pro` comes from `Ok.hseg : Seg I.μ I.PB (sr2lnkraPar L nc η 0 [] I.N I.es)`
(which gives `μ (PB+j) = (sr2lnkraPar ..)[j]`, length `np = sr2lnkrmNp L.nb 0` by `sr2lnkrqPar_length`) plus the NAMED ATOM
`sr2lnkrtTuAsASMCpyParBound`: every entry of the param list is a word (`0 ≤ x ≤ lim.word`). No existing lemma bounds the entries of
`sr2lkriRun`; `Ok.hword` bounds only `PB + D + polyBound`, not the entries. The atom is discharged by the param-procedure run (entries are
naturals: `N`, `es`, linear-form values, all `<= polyBound`-sized, hence `<= PB + D + polyBound <= word` by `hword`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- NAMED ATOM: the entries of the param block are words. -/
def sr2lnkrtTuAsASMCpyParBound (l : List ℤ) (word : ℤ) : Prop := ∀ x ∈ l, 0 ≤ x ∧ x ≤ word

theorem sr2lnkrtTuAsASMCpy_hv_of_seg {μ : ℕ → ℤ} {PB np : ℕ} {l : List ℤ} {word : ℤ}
    (hseg : Seg μ PB l) (hlen : np ≤ l.length) (hb : sr2lnkrtTuAsASMCpyParBound l word) :
    ∀ j < np, 0 ≤ μ (PB + j) ∧ μ (PB + j) ≤ word := by
  intro j hj
  have h := hseg j (by omega)
  rw [h]
  exact hb _ (List.getElem_mem _)

theorem sr2lnkrtTuAsASMCpy_hv_par {L : Sr2LaySpec} {nc : ℕ} {η : ℚ} {N : ℕ} {es : List ℕ} {μ : ℕ → ℤ} {PB : ℕ} {word : ℤ}
    (hseg : Seg μ PB (sr2lnkraPar L nc η 0 [] N es))
    (hb : sr2lnkrtTuAsASMCpyParBound (sr2lnkraPar L nc η 0 [] N es) word) :
    ∀ j < sr2lnkrmNp L.nb 0, 0 ≤ μ (PB + j) ∧ μ (PB + j) ≤ word :=
  sr2lnkrtTuAsASMCpy_hv_of_seg hseg
    (by simp [sr2lnkraPar, sr2lnkrqPar_length]) hb

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-! # BLDK a: the stage records `R0 R1 : TP14Stg` of the front run (`BldGMu2.R0 R1`), residual shrunk to exact atoms.

Prefix `sr2lnkrtTuAsASMBldK`. Generic in the `TP14Stg` parameters (so BLDG plugs `Q := Dt.Q0d`, `tau := U.tau`, `z := I.shape nE`, `E := ChAE B0 z`, `Zb := I.Zfront`).
TP14Stg has 26 fields. TABLE (`KStg` = residual at `(z, E)`, `KStg0` = residual at `(z0 = TP10z0 z, E0 = ChAE B0 z0)`):
| TP14Stg field | derived / residual | producer (name) | consumer |
|---|---|---|---|
| `VR VN VJ hVR hVN hVJ` | DERIVED: `VR := fun _ i _ _ => Q.cr i` etc., `rfl` | choice | `TP14Stg.hbR..` |
| R0 `CD` | DERIVED from R1 `CD` (`ColD.mono`: `E0 <= E` by `TP10_ChAE_le`; `h.nT/EDGE/POOL` agree at `z0` by `rfl`) | -- | `R0.hcx..` |
| R0 `hxZ hκZ hbZ hlZ h1Z hcrZ hcnZ hcjZ hsR hsN hsJ` | DERIVED from R1's (props only mention `nT nE` (via `TFBV`) and `Q`) | -- | |
| R1 `CD` (`jf af a1f` + `≤ Zb` + `ColSrc`) | RESIDUAL `KStg.CD` | `EdgeData.i_Loc/hed` at `μ1` (`Mfr` agreement), `TT1a`/`TLF_okAt` column data | `TLF_col` (`hcol`), `TLF_okAt` |
| R1 `hcx hck hcb hcl hc1` (`TLFHcol`) | RESIDUAL `KStg.hcx..` | WP5dFr mask data (`WP5d_toPar`, `_pfq_app`), `ASMT2_Dd`, T6 rules / `ASMTLBFr`, `C` (`PtRdW`, `Sr2lnkrexG`) | `TLF_col` |
| R1 `hxZ hκZ hbZ hlZ h1Z` (`Q.xv.. qf τ ≤ Zb`) | RESIDUAL | SZ9 counts (`Tight.counts`, `B.tight`) + `Q0d` decoder ties (BLDH) | `TLF_col`, `okAt` |
| R1 `hbR hbN hbJ` (`PfQ`) | RESIDUAL | WP5c/WP5d `_Fr` slots + `en/er` mask rules (`WP5a_dec`, `ASMT2_Dd`) | `TLF_okAt` |
| R1 `hcrZ hcnZ hcjZ hsR hsN hsJ` | RESIDUAL | `B4_lab_cR/cn/cJ`, `B4_lab_totW/N/J` (`TS_at`) at `Zfront` | `TLF_six/_wb/_nb` |
| R0 `hcx..hc1`, `hbR hbN hbJ` | RESIDUAL `KStg0` (headers at `z0`: totals `0`) | same producers, at header `LayHv B0 z0` | `R0` of `TP14_front` |
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light

/-- Residual of `TP14Stg` at `(zz, EE)`: all fields except `VR VN VJ hVR hVN hVJ`. -/
structure Sr2lnkrtTuAsASMBldKStg (lim : Limits) (S Zb PB D B0 EE : ℕ) (μ0 : ℕ → ℤ) (zz : Sr2lnkrtTuSz)
    (P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR : ℕ) (ex : ℕ → ℕ) (tau : ℕ → ℕ) (Q : Sr2lnkrtTuAsTLFDat)
    (sp : Sr2lnkrtTuAsHSpec) (Λ : Sr2lnkrexrL) (ks : ℕ → ℕ) : Type where
  CD : ∀ qf, sr2lnkrtTuAsTFBV zz tau qf → Sr2lnkrtTuAsTLFColD PB B0 EE μ0 (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 zz P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) Zb zz.nT zz.nE qf
  hcx : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), Sr2lnkrtTuAsTLFHcol lim PB D B0 S Zb (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 zz P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) zz.nT Λ ks
      sp.fx.bx (Q.xv qf) Q.tX (CD qf hv).af (CD qf hv).a1f
  hck : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), Sr2lnkrtTuAsTLFHcol lim PB D B0 S Zb (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 zz P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) zz.nT Λ ks
      sp.fx.bk (Q.κv qf) Q.tK (CD qf hv).af (CD qf hv).a1f
  hcb : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), Sr2lnkrtTuAsTLFHcol lim PB D B0 S Zb (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 zz P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) zz.nT Λ ks
      sp.fx.bb (Q.bv qf) Q.tB (CD qf hv).af (CD qf hv).a1f
  hcl : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), Sr2lnkrtTuAsTLFHcol lim PB D B0 S Zb (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 zz P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) zz.nT Λ ks
      sp.fx.bl (Q.lv qf) Q.tL (CD qf hv).af (CD qf hv).a1f
  hc1 : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), Sr2lnkrtTuAsTLFHcol lim PB D B0 S Zb (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 zz P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) zz.nT Λ ks
      sp.fx.bk1 (Q.k1 qf) Q.tK1 (CD qf hv).af (CD qf hv).a1f
  hxZ : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), ∀ τ, Q.xv qf τ ≤ Zb
  hκZ : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), ∀ τ, Q.κv qf τ ≤ Zb
  hbZ : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), ∀ τ, Q.bv qf τ ≤ Zb
  hlZ : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), ∀ τ, Q.lv qf τ ≤ Zb
  h1Z : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), ∀ τ, Q.k1 qf τ ≤ Zb
  hbR : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), ∀ μ, Sr2lnkrtTuExt PB D B0 EE μ0 μ → ∀ done, (∀ t ∈ (sr2lnkrtTuAsTLFIPre B0 zz Q qf 9), t ∈ done) →
      Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuPfQ PB D (sr2lnkrtTuChACR B0 zz) zz.nT B0 sr2lnkrtTuLayK
        (sr2lnkrtTuHvf (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 zz P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (sr2lnkrtTuChAID B0 zz) zz.nT 1) μ zz.nT 1
        (fun c => c) (fun τ => [Q.xv qf τ, Q.κv qf τ, Q.bv qf τ, Q.lv qf τ, sr2lnkrtTuLayDWE B0 zz + qf τ * zz.nW, Q.k1 qf τ])
        fun ν τ ρ f env => Sr2lnkrexG lim.word lim.space PB D ν sp.fx.cr env (Q.cr τ) Q.tR
  hbN : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), ∀ μ, Sr2lnkrtTuExt PB D B0 EE μ0 μ → ∀ done, (∀ t ∈ (sr2lnkrtTuAsTLFIPre B0 zz Q qf 10), t ∈ done) →
      Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuPfQ PB D (sr2lnkrtTuChACN B0 zz) zz.nT B0 sr2lnkrtTuLayK
        (sr2lnkrtTuHvf (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 zz P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (sr2lnkrtTuChAID B0 zz) zz.nT 1) μ zz.nT 1
        (fun c => c) (fun τ => [Q.xv qf τ, Q.κv qf τ, Q.bv qf τ, Q.lv qf τ, sr2lnkrtTuLayDWE B0 zz + qf τ * zz.nW, Q.k1 qf τ])
        fun ν τ ρ f env => Sr2lnkrexG lim.word lim.space PB D ν sp.fx.cn env (Q.cn τ) Q.tN
  hbJ : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), ∀ μ, Sr2lnkrtTuExt PB D B0 EE μ0 μ → ∀ done, (∀ t ∈ (sr2lnkrtTuAsTLFIPre B0 zz Q qf 11), t ∈ done) →
      Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuPfQ PB D (sr2lnkrtTuChACJ B0 zz) zz.nT B0 sr2lnkrtTuLayK
        (sr2lnkrtTuHvf (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 zz P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (sr2lnkrtTuChAID B0 zz) zz.nT 1) μ zz.nT 1
        (fun c => c) (fun τ => [Q.xv qf τ, Q.κv qf τ, Q.bv qf τ, Q.lv qf τ, sr2lnkrtTuLayDWE B0 zz + qf τ * zz.nW, Q.k1 qf τ])
        fun ν τ ρ f env => Sr2lnkrexG lim.word lim.space PB D ν sp.fx.cj env (Q.cj τ) Q.tJ
  hcrZ : ∀ j, Q.cr j ≤ Zb
  hcnZ : ∀ j, Q.cn j ≤ Zb
  hcjZ : ∀ j, Q.cj j ≤ Zb
  hsR : sr2lnkrtTuXpV Q.cr (fun _ => 1) (zz.nT + 1) ≤ Zb
  hsN : sr2lnkrtTuXpV Q.cn (fun _ => 1) (zz.nT + 1) ≤ Zb
  hsJ : sr2lnkrtTuXpV Q.cj (fun _ => 1) (zz.nT + 1) ≤ Zb


/-- Residual of the `z0` record: `CD` and the `≤ Zb` bounds are inherited from the `z` record. -/
structure Sr2lnkrtTuAsASMBldKStg0 (lim : Limits) (S Zb PB D B0 EE : ℕ) (μ0 : ℕ → ℤ) (zz : Sr2lnkrtTuSz)
    (P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR : ℕ) (ex : ℕ → ℕ) (tau : ℕ → ℕ) (Q : Sr2lnkrtTuAsTLFDat)
    (sp : Sr2lnkrtTuAsHSpec) (Λ : Sr2lnkrexrL) (ks : ℕ → ℕ)
    (CD : ∀ qf, sr2lnkrtTuAsTFBV zz tau qf → Sr2lnkrtTuAsTLFColD PB B0 EE μ0 (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 zz P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) Zb zz.nT zz.nE qf) : Type where
  hcx : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), Sr2lnkrtTuAsTLFHcol lim PB D B0 S Zb (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 zz P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) zz.nT Λ ks
      sp.fx.bx (Q.xv qf) Q.tX (CD qf hv).af (CD qf hv).a1f
  hck : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), Sr2lnkrtTuAsTLFHcol lim PB D B0 S Zb (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 zz P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) zz.nT Λ ks
      sp.fx.bk (Q.κv qf) Q.tK (CD qf hv).af (CD qf hv).a1f
  hcb : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), Sr2lnkrtTuAsTLFHcol lim PB D B0 S Zb (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 zz P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) zz.nT Λ ks
      sp.fx.bb (Q.bv qf) Q.tB (CD qf hv).af (CD qf hv).a1f
  hcl : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), Sr2lnkrtTuAsTLFHcol lim PB D B0 S Zb (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 zz P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) zz.nT Λ ks
      sp.fx.bl (Q.lv qf) Q.tL (CD qf hv).af (CD qf hv).a1f
  hc1 : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), Sr2lnkrtTuAsTLFHcol lim PB D B0 S Zb (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 zz P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) zz.nT Λ ks
      sp.fx.bk1 (Q.k1 qf) Q.tK1 (CD qf hv).af (CD qf hv).a1f
  hbR : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), ∀ μ, Sr2lnkrtTuExt PB D B0 EE μ0 μ → ∀ done, (∀ t ∈ (sr2lnkrtTuAsTLFIPre B0 zz Q qf 9), t ∈ done) →
      Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuPfQ PB D (sr2lnkrtTuChACR B0 zz) zz.nT B0 sr2lnkrtTuLayK
        (sr2lnkrtTuHvf (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 zz P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (sr2lnkrtTuChAID B0 zz) zz.nT 1) μ zz.nT 1
        (fun c => c) (fun τ => [Q.xv qf τ, Q.κv qf τ, Q.bv qf τ, Q.lv qf τ, sr2lnkrtTuLayDWE B0 zz + qf τ * zz.nW, Q.k1 qf τ])
        fun ν τ ρ f env => Sr2lnkrexG lim.word lim.space PB D ν sp.fx.cr env (Q.cr τ) Q.tR
  hbN : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), ∀ μ, Sr2lnkrtTuExt PB D B0 EE μ0 μ → ∀ done, (∀ t ∈ (sr2lnkrtTuAsTLFIPre B0 zz Q qf 10), t ∈ done) →
      Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuPfQ PB D (sr2lnkrtTuChACN B0 zz) zz.nT B0 sr2lnkrtTuLayK
        (sr2lnkrtTuHvf (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 zz P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (sr2lnkrtTuChAID B0 zz) zz.nT 1) μ zz.nT 1
        (fun c => c) (fun τ => [Q.xv qf τ, Q.κv qf τ, Q.bv qf τ, Q.lv qf τ, sr2lnkrtTuLayDWE B0 zz + qf τ * zz.nW, Q.k1 qf τ])
        fun ν τ ρ f env => Sr2lnkrexG lim.word lim.space PB D ν sp.fx.cn env (Q.cn τ) Q.tN
  hbJ : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), ∀ μ, Sr2lnkrtTuExt PB D B0 EE μ0 μ → ∀ done, (∀ t ∈ (sr2lnkrtTuAsTLFIPre B0 zz Q qf 11), t ∈ done) →
      Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuPfQ PB D (sr2lnkrtTuChACJ B0 zz) zz.nT B0 sr2lnkrtTuLayK
        (sr2lnkrtTuHvf (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 zz P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (sr2lnkrtTuChAID B0 zz) zz.nT 1) μ zz.nT 1
        (fun c => c) (fun τ => [Q.xv qf τ, Q.κv qf τ, Q.bv qf τ, Q.lv qf τ, sr2lnkrtTuLayDWE B0 zz + qf τ * zz.nW, Q.k1 qf τ])
        fun ν τ ρ f env => Sr2lnkrexG lim.word lim.space PB D ν sp.fx.cj env (Q.cj τ) Q.tJ

/-- `ColD` is monotone in the layout end `E` (smaller `E` is weaker), for headers agreeing on `nT EDGE POOL`. -/
def sr2lnkrtTuAsASMBldK_colD_mono {PB B0 E E0 : ℕ} {μ0 : ℕ → ℤ} {h h0 : Sr2lnkrtTuHv} {Zb nT nE : ℕ} {qf : ℕ → ℕ}
    (hE : E0 ≤ E) (h1 : h0.nT = h.nT) (h2 : h0.EDGE = h.EDGE) (h3 : h0.POOL = h.POOL)
    (C : Sr2lnkrtTuAsTLFColD PB B0 E μ0 h Zb nT nE qf) : Sr2lnkrtTuAsTLFColD PB B0 E0 μ0 h0 Zb nT nE qf where
  jf := C.jf
  af := C.af
  a1f := C.a1f
  hjf := C.hjf
  haf := C.haf
  ha1 := C.ha1
  src := by
    obtain ⟨ej, ea, e1, xj, xa, x1⟩ := C.src
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · rw [h1] at hi; rw [h2]; exact ej i hi
    · rw [h1] at hi; rw [h2]; exact ea i hi
    · rw [h1] at hi; rw [h3]; exact e1 i hi
    · rw [h1] at hi; rw [h2]
      obtain ⟨a, b⟩ := xj i hi
      exact ⟨a.imp id (fun x => hE.trans x), b⟩
    · rw [h1] at hi; rw [h2]
      obtain ⟨a, b⟩ := xa i hi
      exact ⟨a.imp id (fun x => hE.trans x), b⟩
    · rw [h1] at hi; rw [h3]
      obtain ⟨a, b⟩ := x1 i hi
      exact ⟨a.imp id (fun x => hE.trans x), b⟩

section build
variable {lim : Limits} {S Zb PB D B0 EE : ℕ} {μ0 : ℕ → ℤ} {zz : Sr2lnkrtTuSz}
  {P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR : ℕ} {ex : ℕ → ℕ} {tau : ℕ → ℕ} {Q : Sr2lnkrtTuAsTLFDat}
  {sp : Sr2lnkrtTuAsHSpec} {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ}

/-- `TP14Stg` from the residual (`VR VN VJ` are the label columns). -/
def Sr2lnkrtTuAsASMBldKStg.toStg (K : Sr2lnkrtTuAsASMBldKStg lim S Zb PB D B0 EE μ0 zz P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex tau Q sp Λ ks) :
    Sr2lnkrtTuAsTP14Stg lim S Zb PB D B0 EE μ0 zz P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex tau Q sp Λ ks where
  CD := K.CD
  hcx := K.hcx
  hck := K.hck
  hcb := K.hcb
  hcl := K.hcl
  hc1 := K.hc1
  hxZ := K.hxZ
  hκZ := K.hκZ
  hbZ := K.hbZ
  hlZ := K.hlZ
  h1Z := K.h1Z
  VR := fun _ i _ _ => Q.cr i
  VN := fun _ i _ _ => Q.cn i
  VJ := fun _ i _ _ => Q.cj i
  hVR := fun _ _ _ _ => rfl
  hVN := fun _ _ _ _ => rfl
  hVJ := fun _ _ _ _ => rfl
  hbR := K.hbR
  hbN := K.hbN
  hbJ := K.hbJ
  hcrZ := K.hcrZ
  hcnZ := K.hcnZ
  hcjZ := K.hcjZ
  hsR := K.hsR
  hsN := K.hsN
  hsJ := K.hsJ

/-- The inherited column data of the `z0` record. -/
def sr2lnkrtTuAsASMBldK_CD0 {z : Sr2lnkrtTuSz} {E : ℕ}
    (hE : sr2lnkrtTuChAE B0 (sr2lnkrtTuAsTP10z0 z) ≤ E)
    (K1 : Sr2lnkrtTuAsASMBldKStg lim S Zb PB D B0 E μ0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex tau Q sp Λ ks) :
    ∀ qf, sr2lnkrtTuAsTFBV (sr2lnkrtTuAsTP10z0 z) tau qf → Sr2lnkrtTuAsTLFColD PB B0 (sr2lnkrtTuChAE B0 (sr2lnkrtTuAsTP10z0 z)) μ0
      (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) Zb
      (sr2lnkrtTuAsTP10z0 z).nT (sr2lnkrtTuAsTP10z0 z).nE qf :=
  fun qf hv => sr2lnkrtTuAsASMBldK_colD_mono (h := sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hE rfl rfl rfl (K1.CD qf hv)

/-- **`R0`**: the `z0` stage record from its residual `K0` and the `z` residual `K1` (`E0 ≤ E`). -/
def sr2lnkrtTuAsASMBldK_R0 {z : Sr2lnkrtTuSz} {E : ℕ}
    (hE : sr2lnkrtTuChAE B0 (sr2lnkrtTuAsTP10z0 z) ≤ E)
    (K1 : Sr2lnkrtTuAsASMBldKStg lim S Zb PB D B0 E μ0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex tau Q sp Λ ks)
    (K0 : Sr2lnkrtTuAsASMBldKStg0 lim S Zb PB D B0 (sr2lnkrtTuChAE B0 (sr2lnkrtTuAsTP10z0 z)) μ0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex tau Q sp Λ ks
      (sr2lnkrtTuAsASMBldK_CD0 hE K1)) :
    Sr2lnkrtTuAsTP14Stg lim S Zb PB D B0 (sr2lnkrtTuChAE B0 (sr2lnkrtTuAsTP10z0 z)) μ0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex tau Q sp Λ ks where
  CD := sr2lnkrtTuAsASMBldK_CD0 hE K1
  hcx := K0.hcx
  hck := K0.hck
  hcb := K0.hcb
  hcl := K0.hcl
  hc1 := K0.hc1
  hxZ := fun qf hv => K1.hxZ qf hv
  hκZ := fun qf hv => K1.hκZ qf hv
  hbZ := fun qf hv => K1.hbZ qf hv
  hlZ := fun qf hv => K1.hlZ qf hv
  h1Z := fun qf hv => K1.h1Z qf hv
  VR := fun _ i _ _ => Q.cr i
  VN := fun _ i _ _ => Q.cn i
  VJ := fun _ i _ _ => Q.cj i
  hVR := fun _ _ _ _ => rfl
  hVN := fun _ _ _ _ => rfl
  hVJ := fun _ _ _ _ => rfl
  hbR := K0.hbR
  hbN := K0.hbN
  hbJ := K0.hbJ
  hcrZ := K1.hcrZ
  hcnZ := K1.hcnZ
  hcjZ := K1.hcjZ
  hsR := K1.hsR
  hsN := K1.hsN
  hsJ := K1.hsJ

end build

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (CSE: depth-sharing compression of theorem proofs)
set_option cse true
set_option cse.minSize 8

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-! # BLDK b: `h15 .. h19` (the five column-stage `Meets` at `hb + 4 + 3*(14..18)`), residual shrunk to the stage-lemma atoms.

Generated from the signatures of `GXTLF_dwe/_wbS/_nbS/_mkx/_mkt` (GX7/GX8); each `KDwe/KWb/KNb/KMkx/KMkt` is the list of lemma hypotheses that are NOT supplied by the
BldB inputs, per `qf` with `TFBV z tau qf`.
SUPPLIED (theorem arguments, consumers `GXTLF_*`): `N` (`BldBTailFacts.num`), `hlim hword` (`H.hlim H.hword`), `hE` (`E = ChAE`), `hd` (`d+4 < depth`, `H`/`hd4`), `hnW hnMK` (`PSz_nW/_MK`), `C` (BLDJ `Sr2lnkrtTuCtx` at `GXHx`, `GX_ctx_ex`).
DERIVED here: `hh : h = GXHx ..` (`rfl`); `hqf` (`TFBV`), `hdw` (`rfl`, `dw := DWE + qf*nW`), the 8 table memberships `hmOW hmx hmk hmb hml hmd hm1 hmDWE hmX ∈ TLFIPre` (`simp` on `ChAFinTabs`), the substitutions `val := Q.dweV qf`, `cr := Q.cr`, `nb := Q.nbW/nbN`, `xv κv lv k1 := Q.xv.. qf`, `mkX mkT := Q.mkX/mkT qf`, `p := hb+4+3*i`, `pre := TLFIPre .. (15..19)`.
RESIDUAL (per stage, `KStage` fields): DWE `Pr hlP vf jf a1f ov oj o1 hvfZ hjfZ ha1Z hX hcells hmem hval` + data `Tab Meta WF WO HY FV FA FT FF Λ mo nT' ks dg X wm Dm Wm Rm M N2`;
WB/NB `N2 hMd1 hoff hp hfp hq hdiv hpow hlog hbe hxZ hκZ hlZ hdZ h1Z hwdv hT0 hE0 hP6 (hR0) hTv hEv hPv (hRv) hwm hCb hρ` + data `Wn Nn Cb R M tT tE tP Wm eT eE eP bb wd T E' Pm vT vE vP`; MKX `Y hZ HF hKc hp hfp hq hdiv hpow hlog hbe N2 hmkX`; MKT `Y hbA hbT hT hA hwA hwT hmk hxX hp.. N2 hmkT hmkX`.
TIES (producer: canonical `Q0d`, BLDE/BLDH): `htie_i : Q.<field> = <lemma time/vf expression>` (times `Q.tDw Q.tWb Q.tNb Q.tMkx Q.tMkt`, tables `Q.wV qf Q.nV qf`) and `hbb : (fun τ => if bb τ then 1 else 0) = Q.bv qf`.
Producers: stage program placement `hp hfp hq ..` = `TP14H` locators / WP1d program (BLDD/BLDG `hP`), masks `hT0 hE0 hP6 hR0` = WP5dFr (`WP5d_toPar`, `_pfq_app`), `ASMT2_Dd`, T6 rules/`ASMTLBFr`; counts `hwm hCb hρ N2` = SZ9 (`Tight.counts`, `B4_lab_*`).
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light

/-- Residual atoms of the stage `sr2lnkrtTuAsGXTLF_dwe` (lemma hypotheses minus the derived ones; h15). -/
structure Sr2lnkrtTuAsASMBldKDwe (W : ℤ) (S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D : ℕ) (z : Sr2lnkrtTuSz) (Ds : List Sr2lnkrexE) (ex : ℕ → ℕ) (lim : Limits) (Pg : Program) (d E : ℕ) (μ0 : ℕ → ℤ) (hb p : ℕ) (Q : Sr2lnkrtTuAsTLFDat) (tau : ℕ → ℕ) (qf : ℕ → ℕ) : Type where
  M : ℕ
  N2 : Sr2lnkrtTuFNumD W S Zb M nB
  Tab : List ℕ
  Meta : List ℕ
  WF : List ℕ
  WO : List ℕ
  HY : List ℕ
  FV : Sr2lnkrexrF
  FA : Sr2lnkrexrF
  FT : Sr2lnkrexrF
  FF : Sr2lnkrexrF
  Λ : Sr2lnkrexrL
  mo : ℕ
  nT' : ℕ
  ks : ℕ → ℕ
  dg : ℕ → ℕ
  X : ℕ
  wm : ℕ
  Dm : ℕ
  Wm : ℕ
  Rm : ℕ
  Pr : ∃ fp q iDiv iPow iLog, Pg[p]? = some (sr2lake3sStBody fp (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length) ∧ Pg[fp]? = some (sr2lake3FillBody q) ∧ Pg[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuKPhE 0 (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length (sr2lnkrtTuAsQFB Tab Meta WF WO HY FV FA FT FF Λ mo (3 + (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length) (3 + sr2lnkrtTuSlnW) (3 + sr2lnkrtTuSlEDGE) (3 + sr2lnkrtTuSlPOOL) (3 + sr2lnkrtTuSlFR)))) ∧ Pg[iDiv]? = some srDivNatBody ∧ Pg[iPow]? = some paPow2Body ∧ Pg[iLog]? = some srLog2Body ∧ 3 + sr2lnkrexDep (sr2lnkrtTuKPhE 0 (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length (sr2lnkrtTuAsQFB Tab Meta WF WO HY FV FA FT FF Λ mo (3 + (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length) (3 + sr2lnkrtTuSlnW) (3 + sr2lnkrtTuSlEDGE) (3 + sr2lnkrtTuSlPOOL) (3 + sr2lnkrtTuSlFR))) ≤ D
  hlP : Λ.lP = 3 + sr2lnkrtTuSlP
  vf : ℕ → ℕ
  jf : ℕ → ℕ
  a1f : ℕ → ℕ
  ov : ∀ i < z.nE * z.nW, Sr2lnkrtTuPtOk PB B0 sr2lnkrtTuLayK (sr2lnkrtTuLayDWE B0 z) (z.nE * z.nW) (EDGE + (i / z.nW * 5 + 1))
  oj : ∀ i < z.nE * z.nW, Sr2lnkrtTuPtOk PB B0 sr2lnkrtTuLayK (sr2lnkrtTuLayDWE B0 z) (z.nE * z.nW) (EDGE + (i / z.nW * 5 + 2))
  o1 : ∀ i < z.nE * z.nW, Sr2lnkrtTuPtOk PB B0 sr2lnkrtTuLayK (sr2lnkrtTuLayDWE B0 z) (z.nE * z.nW) (POOL + jf i)
  hvfZ : ∀ i < z.nE * z.nW, vf i ≤ Zb
  hjfZ : ∀ i < z.nE * z.nW, jf i ≤ Zb
  ha1Z : ∀ i < z.nE * z.nW, a1f i ≤ Zb
  hX : ∀ i < z.nE * z.nW, vf i ≤ X ∧ a1f i ≤ X
  hcells : ∀ x, Sr2lnkrtTuChADwCells P0 mo Λ.kOff Λ.G FR (nB * (nT' + nF)) x → sr2lnkrtTuXzO PB D x ∧ (x < B0 ∨ B0 + sr2lnkrtTuLayK ≤ x) ∧ (x < sr2lnkrtTuLayDWE B0 z ∨ sr2lnkrtTuLayDWE B0 z + z.nE * z.nW ≤ x)
  hmem : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → (∀ i < z.nE * z.nW, μ (EDGE + (i / z.nW * 5 + 1)) = vf i) ∧ (∀ i < z.nE * z.nW, μ (EDGE + (i / z.nW * 5 + 2)) = jf i) ∧ (∀ i < z.nE * z.nW, μ (POOL + jf i) = a1f i) ∧ Sr2lnkrtTuNxDwH lim.word lim.space PB D μ Tab Meta WF WO HY FV FA FT FF (sr2lnkrtTuChADwΛ Λ (3 + (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length + 5)) mo P0 t Kc FR nT' nF nB ks dg X wm M Dm Wm Rm
  hval : ∀ i < z.nE * z.nW, (Q.dweV qf) i = sr2lnkrtTuNxDwV Tab Meta WF WO HY FV FA FT FF (sr2lnkrtTuChADwΛ Λ (3 + (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length + 5)) t Kc ks dg nT' nF nB (vf i) (a1f i) (i % z.nW)
  htie0 : Q.tDw = ((sr2lnkrtTuChADwTD FV FA FT FF (sr2lnkrtTuChADwΛ Λ (3 + (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length + 5)) Tab Meta WF WO HY t Kc ks X wm Dm Rm nB + 2 * sr2lnkrexmLdT (z.nE * z.nW) z.nW + 2000))

/-- Residual atoms of the stage `sr2lnkrtTuAsGXTLF_wbS` (lemma hypotheses minus the derived ones; h16). -/
structure Sr2lnkrtTuAsASMBldKWb (W : ℤ) (S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D : ℕ) (z : Sr2lnkrtTuSz) (Ds : List Sr2lnkrexE) (ex : ℕ → ℕ) (lim : Limits) (Pg : Program) (d E : ℕ) (μ0 : ℕ → ℤ) (hb p : ℕ) (Q : Sr2lnkrtTuAsTLFDat) (tau : ℕ → ℕ) (qf : ℕ → ℕ) (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ) : Type where
  fp : ℕ
  q : ℕ
  iDiv : ℕ
  iPow : ℕ
  iLog : ℕ
  Wn : ℕ
  Nn : ℕ
  Cb : ℕ
  R : ℕ
  M : ℕ
  tT : ℕ
  tE : ℕ
  tP : ℕ
  Wm : ℕ
  N2 : Sr2lnkrtTuFNumM W S Zb z.nW z.totW Q.nbW Wn Nn Cb R M Wm
  hMd1 : 16 * (Wm + 2 ^ Wn + Nn + 4) + Wn + S + z.nW + 2 ≤ M
  eT : ℕ → ℕ → Sr2lnkrexE
  eE : ℕ → ℕ → Sr2lnkrexE
  eP : ℕ → ℕ → Sr2lnkrexE
  hoff : sr2lnkrtTuXpV Q.cr (fun _ => 1) z.nT = z.totW
  hp : Pg[p]? = some (sr2lake3sStBody fp (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).O (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nT (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nW).length)
  hfp : Pg[fp]? = some (sr2lake3FillBody q)
  hq : Pg[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuP6E (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCd) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk1) (sr2lnkrtTuWb6Body sr2lnkrtTuLayK Wn eT eE eP))))
  hdiv : Pg[iDiv]? = some srDivNatBody
  hpow : Pg[iPow]? = some paPow2Body
  hlog : Pg[iLog]? = some srLog2Body
  hbe : (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuP6E (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCd) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk1) (sr2lnkrtTuWb6Body sr2lnkrtTuLayK Wn eT eE eP))) ∈ Ds
  bb : ℕ → Bool
  wd : ℕ → ℕ → ℕ
  T : ℕ → ℕ → Bool
  E' : ℕ → ℕ → Bool
  Pm : ℕ → ℕ → Bool
  vT : ℕ → ℕ → ℕ
  vE : ℕ → ℕ → ℕ
  vP : ℕ → ℕ → ℕ
  hxZ : ∀ τ, (Q.xv qf) τ ≤ Zb
  hκZ : ∀ τ, (Q.κv qf) τ ≤ Zb
  hlZ : ∀ τ, (Q.lv qf) τ ≤ Zb
  hdZ : ∀ τ, (fun τ => sr2lnkrtTuLayDWE B0 z + qf τ * z.nW) τ ≤ S
  h1Z : ∀ τ, (Q.k1 qf) τ ≤ Zb
  hwdv : ∀ τ < z.nT, ∀ i < z.nW, wd τ i = (Q.dweV qf) (qf τ * z.nW + i)
  hT0 : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → ∀ done, (∀ t ∈ (sr2lnkrtTuAsTLFIPre B0 z Q qf 16), t ∈ done) → Sr2lnkrtTuChACHolds μ done → Sr2lnkrtTuPfQ PB D (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).WB (z.nW * z.totW) B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).O (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nT (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nW) μ (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nT (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nW (sr2lnkrtTuXpV Q.cr fun _ => 1) (fun τ => [(Q.xv qf) τ, (Q.κv qf) τ, if bb τ then 1 else 0, (Q.lv qf) τ]) fun ν τ _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν eT env Nn (vT τ) tT
  hE0 : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → ∀ done, (∀ t ∈ (sr2lnkrtTuAsTLFIPre B0 z Q qf 16), t ∈ done) → Sr2lnkrtTuChACHolds μ done → Sr2lnkrtTuPfQ PB D (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).WB (z.nW * z.totW) B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).O (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nT (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nW) μ (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nT (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nW (sr2lnkrtTuXpV Q.cr fun _ => 1) (fun τ => [(Q.xv qf) τ, (Q.κv qf) τ, if bb τ then 1 else 0, (Q.lv qf) τ]) fun ν τ _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν eE env Nn (vE τ) tE
  hP6 : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → ∀ done, (∀ t ∈ (sr2lnkrtTuAsTLFIPre B0 z Q qf 16), t ∈ done) → Sr2lnkrtTuChACHolds μ done → Sr2lnkrtTuPfQ PB D (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).WB (z.nW * z.totW) B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).O (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nT (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nW) μ (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nT (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nW (sr2lnkrtTuXpV Q.cr fun _ => 1) (fun τ => [(Q.xv qf) τ, (Q.κv qf) τ, if bb τ then 1 else 0, (Q.lv qf) τ, (fun τ => sr2lnkrtTuLayDWE B0 z + qf τ * z.nW) τ, (Q.k1 qf) τ]) fun ν τ _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν eP env Nn (vP τ) tP
  hTv : ∀ τ < z.nT, ∀ p < Nn, vT τ p = if T τ p then 1 else 0
  hEv : ∀ τ < z.nT, ∀ p < Nn, vE τ p = if E' τ p then 1 else 0
  hPv : ∀ τ < z.nT, ∀ p < Nn, vP τ p = if Pm τ p then 1 else 0
  hwm : ∀ τ < z.nT, ∀ i < z.nW, wd τ i ≤ Wm
  hCb : ∀ τ < z.nT, ((Finset.range Nn).filter fun q => sr2lnkrtTuWbIR (bb τ) (T τ q) (E' τ q) (Pm τ q) = true).card ≤ Cb
  hρ : ∀ τ < z.nT, ∀ ρ < (sr2lnkrtTuXpV Q.cr fun _ => 1) (τ + 1) - (sr2lnkrtTuXpV Q.cr fun _ => 1) τ, ρ ≤ R
  hbb : (fun τ => if bb τ then 1 else 0) = Q.bv qf
  htie0 : ∀ τ < z.nT, ∀ ρ, ∀ j < z.nW, Q.wV qf τ ρ j = sr2lnkrtTuWbVf Wn bb T E' Pm wd τ ρ j
  htie1 : Q.tWb = (sr2lnkrtTuWbTf Wn Nn Wm Cb R tT tE tP)

/-- Residual atoms of the stage `sr2lnkrtTuAsGXTLF_nbS` (lemma hypotheses minus the derived ones; h17). -/
structure Sr2lnkrtTuAsASMBldKNb (W : ℤ) (S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D : ℕ) (z : Sr2lnkrtTuSz) (Ds : List Sr2lnkrexE) (ex : ℕ → ℕ) (lim : Limits) (Pg : Program) (d E : ℕ) (μ0 : ℕ → ℤ) (hb p : ℕ) (Q : Sr2lnkrtTuAsTLFDat) (tau : ℕ → ℕ) (qf : ℕ → ℕ) (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ) : Type where
  fp : ℕ
  q : ℕ
  iDiv : ℕ
  iPow : ℕ
  iLog : ℕ
  Wn : ℕ
  Nn : ℕ
  Cb : ℕ
  R : ℕ
  M : ℕ
  tT : ℕ
  tE : ℕ
  tP : ℕ
  tR : ℕ
  Wm : ℕ
  N2 : Sr2lnkrtTuFNumM W S Zb z.nW z.totN Q.nbN Wn Nn Cb R M Wm
  hMd1 : 16 * (Wm + 2 ^ Wn + Nn + 4) + Wn + S + z.nW + 2 ≤ M
  eT : ℕ → ℕ → Sr2lnkrexE
  eE : ℕ → ℕ → Sr2lnkrexE
  eP : ℕ → ℕ → Sr2lnkrexE
  eR : ℕ → ℕ → Sr2lnkrexE
  hoff : sr2lnkrtTuXpV Q.cn (fun _ => 1) z.nT = z.totN
  hp : Pg[p]? = some (sr2lake3sStBody fp (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).NO (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nT (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nW).length)
  hfp : Pg[fp]? = some (sr2lake3FillBody q)
  hq : Pg[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuP6E (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCd) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk1) (sr2lnkrtTuNb6Body sr2lnkrtTuLayK Wn eT eE eP eR))))
  hdiv : Pg[iDiv]? = some srDivNatBody
  hpow : Pg[iPow]? = some paPow2Body
  hlog : Pg[iLog]? = some srLog2Body
  hbe : (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuP6E (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCd) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk1) (sr2lnkrtTuNb6Body sr2lnkrtTuLayK Wn eT eE eP eR))) ∈ Ds
  bb : ℕ → Bool
  wd : ℕ → ℕ → ℕ
  T : ℕ → ℕ → Bool
  E' : ℕ → ℕ → Bool
  Pm : ℕ → ℕ → Bool
  Rm : ℕ → ℕ → Bool
  vT : ℕ → ℕ → ℕ
  vE : ℕ → ℕ → ℕ
  vP : ℕ → ℕ → ℕ
  vR : ℕ → ℕ → ℕ
  hxZ : ∀ τ, (Q.xv qf) τ ≤ Zb
  hκZ : ∀ τ, (Q.κv qf) τ ≤ Zb
  hlZ : ∀ τ, (Q.lv qf) τ ≤ Zb
  hdZ : ∀ τ, (fun τ => sr2lnkrtTuLayDWE B0 z + qf τ * z.nW) τ ≤ S
  h1Z : ∀ τ, (Q.k1 qf) τ ≤ Zb
  hwdv : ∀ τ < z.nT, ∀ i < z.nW, wd τ i = (Q.dweV qf) (qf τ * z.nW + i)
  hT0 : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → ∀ done, (∀ t ∈ (sr2lnkrtTuAsTLFIPre B0 z Q qf 17), t ∈ done) → Sr2lnkrtTuChACHolds μ done → Sr2lnkrtTuPfQ PB D (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).NB (z.nW * z.totN) B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).NO (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nT (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nW) μ (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nT (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nW (sr2lnkrtTuXpV Q.cn fun _ => 1) (fun τ => [(Q.xv qf) τ, (Q.κv qf) τ, if bb τ then 1 else 0, (Q.lv qf) τ]) fun ν τ _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν eT env Nn (vT τ) tT
  hE0 : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → ∀ done, (∀ t ∈ (sr2lnkrtTuAsTLFIPre B0 z Q qf 17), t ∈ done) → Sr2lnkrtTuChACHolds μ done → Sr2lnkrtTuPfQ PB D (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).NB (z.nW * z.totN) B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).NO (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nT (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nW) μ (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nT (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nW (sr2lnkrtTuXpV Q.cn fun _ => 1) (fun τ => [(Q.xv qf) τ, (Q.κv qf) τ, if bb τ then 1 else 0, (Q.lv qf) τ]) fun ν τ _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν eE env Nn (vE τ) tE
  hP6 : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → ∀ done, (∀ t ∈ (sr2lnkrtTuAsTLFIPre B0 z Q qf 17), t ∈ done) → Sr2lnkrtTuChACHolds μ done → Sr2lnkrtTuPfQ PB D (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).NB (z.nW * z.totN) B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).NO (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nT (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nW) μ (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nT (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nW (sr2lnkrtTuXpV Q.cn fun _ => 1) (fun τ => [(Q.xv qf) τ, (Q.κv qf) τ, if bb τ then 1 else 0, (Q.lv qf) τ, (fun τ => sr2lnkrtTuLayDWE B0 z + qf τ * z.nW) τ, (Q.k1 qf) τ]) fun ν τ _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν eP env Nn (vP τ) tP
  hR0 : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → ∀ done, (∀ t ∈ (sr2lnkrtTuAsTLFIPre B0 z Q qf 17), t ∈ done) → Sr2lnkrtTuChACHolds μ done → Sr2lnkrtTuPfQ PB D (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).NB (z.nW * z.totN) B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).NO (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nT (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nW) μ (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nT (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nW (sr2lnkrtTuXpV Q.cn fun _ => 1) (fun τ => [(Q.xv qf) τ, (Q.κv qf) τ, if bb τ then 1 else 0, (Q.lv qf) τ]) fun ν τ _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν eR env Nn (vR τ) tR
  hTv : ∀ τ < z.nT, ∀ p < Nn, vT τ p = if T τ p then 1 else 0
  hEv : ∀ τ < z.nT, ∀ p < Nn, vE τ p = if E' τ p then 1 else 0
  hPv : ∀ τ < z.nT, ∀ p < Nn, vP τ p = if Pm τ p then 1 else 0
  hRv : ∀ τ < z.nT, ∀ p < Nn, vR τ p = if Rm τ p then 1 else 0
  hwm : ∀ τ < z.nT, ∀ i < z.nW, wd τ i ≤ Wm
  hCb : ∀ τ < z.nT, ((Finset.range Nn).filter fun q => sr2lnkrtTuNbIR (bb τ) (T τ q) (E' τ q) (Pm τ q) (Rm τ q) = true).card ≤ Cb
  hρ : ∀ τ < z.nT, ∀ ρ < (sr2lnkrtTuXpV Q.cn fun _ => 1) (τ + 1) - (sr2lnkrtTuXpV Q.cn fun _ => 1) τ, ρ ≤ R
  hbb : (fun τ => if bb τ then 1 else 0) = Q.bv qf
  htie0 : ∀ τ < z.nT, ∀ ρ, ∀ j < z.nW, Q.nV qf τ ρ j = sr2lnkrtTuNbVf Wn bb T E' Pm Rm wd τ ρ j
  htie1 : Q.tNb = (sr2lnkrtTuNbTf Wn Nn Wm Cb R tT tE tP tR)

/-- Residual atoms of the stage `sr2lnkrtTuAsGXTLF_mkx` (lemma hypotheses minus the derived ones; h18). -/
structure Sr2lnkrtTuAsASMBldKMkx (W : ℤ) (S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D : ℕ) (z : Sr2lnkrtTuSz) (Ds : List Sr2lnkrexE) (ex : ℕ → ℕ) (lim : Limits) (Pg : Program) (d E : ℕ) (μ0 : ℕ → ℤ) (hb p : ℕ) (Q : Sr2lnkrtTuAsTLFDat) (tau : ℕ → ℕ) (qf : ℕ → ℕ) (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ) : Type where
  fp : ℕ
  q : ℕ
  iDiv : ℕ
  iPow : ℕ
  iLog : ℕ
  ent : List IncFactor × ℕ
  Γ : Sr2lnklGeo ent
  Y : Sr2lnkdSplit Γ
  hZ : ∀ g, Y.hi g ≤ Γ.tg g ∧ Y.yi g ≤ Γ.ch g
  FT : Sr2lnkrexrF
  FF : Sr2lnkrexrF
  FI : Sr2lnkrexrF
  wm : ℕ
  X : ℕ
  HF : Sr2lnkretxH Y FT FF FI Λ ks wm
  hKc : (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).Kc = Γ.Kc
  hp : Pg[p]? = some (sr2lake3sStBody fp (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length)
  hfp : Pg[fp]? = some (sr2lake3FillBody q)
  hq : Pg[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuKPhE 0 (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length (sr2lnkrtTuChAMkxB FT FF FI Λ (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length)))
  hdiv : Pg[iDiv]? = some srDivNatBody
  hpow : Pg[iPow]? = some paPow2Body
  hlog : Pg[iLog]? = some srLog2Body
  hbe : sr2lnkrtTuKPhE 0 (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length (sr2lnkrtTuChAMkxB FT FF FI Λ (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length) ∈ Ds
  N2 : Sr2lnkrtTuFNumX W S Zb nF z.nI X (sr2lnkretxM ((sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t * Λ.G * Γ.Kc * 2) Γ.Kc Λ.G (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t FT.wl.length FF.wl.length FI.wl.length wm (sr2lnkretxBT Y (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t).prod (sr2lnkretxBF Y (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t).prod (sr2lnkretxBI Y (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t).prod X)
  hmkX : ∀ κ g, (Q.mkX qf) κ g = Y.tagIx (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t (sr2lnktMk Y (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t κ g)
  htie0 : Q.tMkx = (sr2lnkrtTuChAMkxT X (sr2lnkretxT ((sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t * Λ.G * Γ.Kc * 2) FT.wl.length FF.wl.length FI.wl.length wm (sr2lnkretxBF Y (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t).prod (sr2lnkretxBI Y (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t).prod X))

/-- Residual atoms of the stage `sr2lnkrtTuAsGXTLF_mkt` (lemma hypotheses minus the derived ones; h19). -/
structure Sr2lnkrtTuAsASMBldKMkt (W : ℤ) (S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D : ℕ) (z : Sr2lnkrtTuSz) (Ds : List Sr2lnkrexE) (ex : ℕ → ℕ) (lim : Limits) (Pg : Program) (d E : ℕ) (μ0 : ℕ → ℤ) (hb p : ℕ) (Q : Sr2lnkrtTuAsTLFDat) (tau : ℕ → ℕ) (qf : ℕ → ℕ) (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ) : Type where
  fp : ℕ
  q : ℕ
  iDiv : ℕ
  iPow : ℕ
  iLog : ℕ
  ent : List IncFactor × ℕ
  Γ : Sr2lnklGeo ent
  Y : Sr2lnkdSplit Γ
  FT : Sr2lnkrexrF
  FA : Sr2lnkrexrF
  wm : ℕ
  X : ℕ
  hbA : FA.bs Λ (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).Kc ks = sr2lnkrtEdStBA (Γ := Γ) (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t
  hbT : FT.bs Λ (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).Kc ks = sr2lnklBs (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t (sr2lnklG ent) Γ.Kc 2 Y.rT
  hT : FT.nk = 2
  hA : FA.nk = 5
  hwA : ∀ y ∈ FA.wl, y ≤ wm
  hwT : ∀ y ∈ FT.wl, y ≤ wm
  hmk : ∀ i < (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nF * (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nI, Γ.tag (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t (sr2lnktMk Y (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t (i / (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nI) (i % (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nI)) = sr2lnktMk Y (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t (i / (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nI) (i % (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nI)
  hxX : ∀ i < (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nF * (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nI, Y.tagIx (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t (sr2lnktMk Y (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t (i / (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nI) (i % (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).nI)) ≤ X
  hp : Pg[p]? = some (sr2lake3sStBody fp (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length)
  hfp : Pg[fp]? = some (sr2lake3FillBody q)
  hq : Pg[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuKPhE 0 (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length (sr2lnkrtTuChAMktB FT FA Λ (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length)))
  hdiv : Pg[iDiv]? = some srDivNatBody
  hpow : Pg[iPow]? = some paPow2Body
  hlog : Pg[iLog]? = some srLog2Body
  hbe : sr2lnkrtTuKPhE 0 (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length (sr2lnkrtTuChAMktB FT FA Λ (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length) ∈ Ds
  N2 : Sr2lnkrtTuFNumT W S Zb X (sr2lnkrtEdStM ((sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t * Λ.G * (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).Kc * 5) ((sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t * Λ.G * (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).Kc * 2) (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).Kc Λ.G (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t FA.wl.length FT.wl.length wm (FA.bs Λ (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).Kc ks).prod (FT.bs Λ (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).Kc ks).prod X)
  hmkT : ∀ κ g, (Q.mkT qf) κ g = sr2lnktMk Y (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t κ g
  hmkX : ∀ κ g, (Q.mkX qf) κ g = Y.tagIx (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t (sr2lnktMk Y (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t κ g)
  htie0 : Q.tMkt = (200 + sr2lnkrtEdTtLT ((sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t * Λ.G * (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).Kc * 5) ((sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t * Λ.G * (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).Kc * 2) FA.wl.length FT.wl.length wm X (FA.bs Λ (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).Kc ks).prod (FT.bs Λ (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).Kc ks).prod)

/-! ### In-range congruence of the WB/NB stage value (BLDPS 2026-12-25: `htie0` weakened to `∀ τ < nT, ∀ ρ, ∀ j < nW`) -/

theorem bldK_KPost_congr {PB D A n H : ℕ} {hv : List ℕ} {val val' : ℕ → ℕ} (μ : ℕ → ℤ)
    (h : ∀ i < n, val i = val' i) :
    sr2lnkrtTuKPost PB D A n H hv val μ = sr2lnkrtTuKPost PB D A n H hv val' μ := by
  funext r μ''
  unfold sr2lnkrtTuKPost
  apply propext
  constructor
  · rintro ⟨a, b, c, d⟩; exact ⟨a, fun i hi => by rw [b i hi, h i hi], c, d⟩
  · rintro ⟨a, b, c, d⟩; exact ⟨a, fun i hi => by rw [b i hi, h i hi], c, d⟩

/-- `ChAIG` reads the stage value only on `[0, n)`. -/
theorem bldK_IG_val_congr {lim : Limits} {P : Program} {d PB D B0 E : ℕ} {μ0 : ℕ → ℤ} {pre : List Sr2lnkrtTuChATab}
    (p A n H : ℕ) (hv : List ℕ) (val val' : ℕ → ℕ) (T : ℕ) (h : ∀ i < n, val i = val' i)
    (hG : Sr2lnkrtTuChAIG lim P d PB D B0 E μ0 ⟨p, A, n, H, hv, val', T⟩ pre) :
    Sr2lnkrtTuChAIG lim P d PB D B0 E μ0 ⟨p, A, n, H, hv, val, T⟩ pre := by
  intro done hpre hgood
  have := hG done hpre hgood
  unfold Sr2lnkrtTuChAStuff at this ⊢
  obtain ⟨h1, h2, h3, h4, h5⟩ := this
  refine ⟨fun μ hE hH => ?_, h2, h3, h4, h5⟩
  have hm := h1 μ hE hH
  dsimp only at hm ⊢
  rw [bldK_KPost_congr μ h]
  exact hm

/-- In-range congruence of the staged block value. -/
theorem bldK_bqs_congr {cr : ℕ → ℕ} {nT nW totW : ℕ} {V V' : ℕ → ℕ → ℕ → ℕ}
    (htot : totW ≤ sr2lnkrtTuXpV cr (fun _ => 1) nT)
    (hV : ∀ τ < nT, ∀ ρ < sr2lnkrtTuXpV cr (fun _ => 1) (τ + 1) - sr2lnkrtTuXpV cr (fun _ => 1) τ, ∀ f < nW,
      V τ ρ f = V' τ ρ f) :
    ∀ i < nW * totW, sr2lnkrtTuBqSVal (sr2lnkrtTuXpV cr fun _ => 1) nT nW V i =
      sr2lnkrtTuBqSVal (sr2lnkrtTuXpV cr fun _ => 1) nT nW V' i := by
  intro i hi
  have hW : 0 < nW := by
    rcases Nat.eq_zero_or_pos nW with h | h
    · rw [h] at hi; simp at hi
    · exact h
  have hg : i / nW < sr2lnkrtTuXpV cr (fun _ => 1) nT :=
    lt_of_lt_of_le (Nat.div_lt_of_lt_mul hi) htot
  have h0 : sr2lnkrtTuXpV cr (fun _ => 1) 0 = 0 := by simp [sr2lnkrtTuXpV]
  obtain ⟨a, b, c⟩ := sr2lnkrtTuDc_spec h0 hg
  unfold sr2lnkrtTuBqSVal
  exact hV _ a _ (by omega) _ (Nat.mod_lt _ hW)

/-- **Weak WB tie**: the WB stage `ChAIG` for `wV` from the one for `wV'` when they agree in range. -/
theorem bldK_wb_weak {B0 : ℕ} {z : Sr2lnkrtTuSz} {h : Sr2lnkrtTuHv} {lim : Limits} {P : Program} {d PB D E : ℕ}
    {μ0 : ℕ → ℤ} {pre : List Sr2lnkrtTuChATab} {p : ℕ} {cr : ℕ → ℕ} {wV wV' : ℕ → ℕ → ℕ → ℕ} {nb tWb : ℕ}
    (hnW : h.nW = z.nW) (htot : z.totW ≤ sr2lnkrtTuXpV cr (fun _ => 1) h.nT)
    (hV : ∀ τ < h.nT, ∀ ρ < sr2lnkrtTuXpV cr (fun _ => 1) (τ + 1) - sr2lnkrtTuXpV cr (fun _ => 1) τ, ∀ f < h.nW,
      wV τ ρ f = wV' τ ρ f)
    (hG : Sr2lnkrtTuChAIG lim P d PB D B0 E μ0 (sr2lnkrtTuAsTLFsWb B0 z h p cr wV' nb tWb) pre) :
    Sr2lnkrtTuChAIG lim P d PB D B0 E μ0 (sr2lnkrtTuAsTLFsWb B0 z h p cr wV nb tWb) pre := by
  unfold sr2lnkrtTuAsTLFsWb at hG ⊢
  refine bldK_IG_val_congr _ _ _ _ _ _ _ _ (fun i hi => ?_) hG
  rw [← hnW] at hi
  exact bldK_bqs_congr htot hV i (by rw [hnW] at hi ⊢; exact hi)

/-- **Weak NB tie**. -/
theorem bldK_nb_weak {B0 : ℕ} {z : Sr2lnkrtTuSz} {h : Sr2lnkrtTuHv} {lim : Limits} {P : Program} {d PB D E : ℕ}
    {μ0 : ℕ → ℤ} {pre : List Sr2lnkrtTuChATab} {p : ℕ} {cn : ℕ → ℕ} {nV nV' : ℕ → ℕ → ℕ → ℕ} {nb tNb : ℕ}
    (hnW : h.nW = z.nW) (htot : z.totN ≤ sr2lnkrtTuXpV cn (fun _ => 1) h.nT)
    (hV : ∀ τ < h.nT, ∀ ρ < sr2lnkrtTuXpV cn (fun _ => 1) (τ + 1) - sr2lnkrtTuXpV cn (fun _ => 1) τ, ∀ f < h.nW,
      nV τ ρ f = nV' τ ρ f)
    (hG : Sr2lnkrtTuChAIG lim P d PB D B0 E μ0 (sr2lnkrtTuAsTLFsNb B0 z h p cn nV' nb tNb) pre) :
    Sr2lnkrtTuChAIG lim P d PB D B0 E μ0 (sr2lnkrtTuAsTLFsNb B0 z h p cn nV nb tNb) pre := by
  unfold sr2lnkrtTuAsTLFsNb at hG ⊢
  refine bldK_IG_val_congr _ _ _ _ _ _ _ _ (fun i hi => ?_) hG
  exact bldK_bqs_congr htot hV i (by rw [hnW]; exact hi)

theorem sr2lnkrtTuAsASMBldK_h15 {W : ℤ} {S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D : ℕ} {z : Sr2lnkrtTuSz} {Ds : List Sr2lnkrexE} (ex : ℕ → ℕ) (hex : ∀ i < 64, ((ex i : ℕ) : ℤ) ≤ W)
    {lim : Limits} {Pg : Program} {d E : ℕ} {μ0 : ℕ → ℤ} {hb : ℕ} {Q : Sr2lnkrtTuAsTLFDat} {tau : ℕ → ℕ}
    (N : Sr2lnkrtTuFNum W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds) (hlim : lim.space = S) (hword : lim.word = W) (hE : E = sr2lnkrtTuChAE B0 z) (hd : d + 1 + 3 < lim.depth) (hnW : z.nW = 3 * nB)
    (Ks : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Sr2lnkrtTuAsASMBldKDwe W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds ex lim Pg (d + 1) E μ0 hb (hb + 4 + 3 * 14) Q tau qf) :
    ∀ qf (hv : sr2lnkrtTuAsTFBV z tau qf), Sr2lnkrtTuChAIG lim Pg (d + 1) PB D B0 E μ0 (sr2lnkrtTuAsTLFsDwe B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (hb + 4 + 3 * 14) (Q.dweV qf) Q.tDw) (sr2lnkrtTuAsTLFIPre B0 z Q qf 15) := by
  intro qf hv
  have K := Ks qf hv
  have key := sr2lnkrtTuAsGXTLF_dwe ex hex N K.N2 hlim hword hE hd K.Pr K.hlP hnW K.vf K.jf K.a1f K.ov K.oj K.o1 K.hvfZ K.hjfZ K.ha1Z K.hX K.hcells K.hmem (Q.dweV qf) K.hval (sr2lnkrtTuAsTLFIPre B0 z Q qf 15)
  have e : sr2lnkrtTuAsTLFsDwe B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (hb + 4 + 3 * 14) (Q.dweV qf) Q.tDw = sr2lnkrtTuAsTLFsDwe B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (hb + 4 + 3 * 14) (Q.dweV qf) ((sr2lnkrtTuChADwTD K.FV K.FA K.FT K.FF (sr2lnkrtTuChADwΛ K.Λ (3 + (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length + 5)) K.Tab K.Meta K.WF K.WO K.HY t Kc K.ks K.X K.wm K.Dm K.Rm nB + 2 * sr2lnkrexmLdT (z.nE * z.nW) z.nW + 2000)) := by
    rw [K.htie0]
  rw [e]
  exact key

theorem sr2lnkrtTuAsASMBldK_h16 {W : ℤ} {S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D : ℕ} {z : Sr2lnkrtTuSz} {Ds : List Sr2lnkrexE} (ex : ℕ → ℕ) (hex : ∀ i < 64, ((ex i : ℕ) : ℤ) ≤ W)
    {lim : Limits} {Pg : Program} {d E : ℕ} {μ0 : ℕ → ℤ} {hb : ℕ} {Q : Sr2lnkrtTuAsTLFDat} {tau : ℕ → ℕ}
    (N : Sr2lnkrtTuFNum W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds) (hlim : lim.space = S) (hword : lim.word = W) (hE : E = sr2lnkrtTuChAE B0 z) (hd : d + 1 + 3 < lim.depth) {Λ : Sr2lnkrexrL} {ks dg : ℕ → ℕ} {Dm : ℕ} (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) ks dg Dm)
    (Ks : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Sr2lnkrtTuAsASMBldKWb W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds ex lim Pg (d + 1) E μ0 hb (hb + 4 + 3 * 15) Q tau qf Λ ks dg Dm) :
    ∀ qf (hv : sr2lnkrtTuAsTFBV z tau qf), Sr2lnkrtTuChAIG lim Pg (d + 1) PB D B0 E μ0 (sr2lnkrtTuAsTLFsWb B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (hb + 4 + 3 * 15) Q.cr (Q.wV qf) Q.nbW Q.tWb) (sr2lnkrtTuAsTLFIPre B0 z Q qf 16) := by
  intro qf hv
  have K := Ks qf hv
  have key := sr2lnkrtTuAsGXTLF_wbS ex hex N rfl C hlim hword hE hd K.N2 K.hMd1 K.hoff K.hp K.hfp K.hq K.hdiv K.hpow K.hlog K.hbe K.hxZ K.hκZ K.hlZ K.hdZ K.h1Z (sr2lnkrtTuAsTLFIPre B0 z Q qf 16) (by simp [sr2lnkrtTuAsTLFIPre, sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (by simp [sr2lnkrtTuAsTLFIPre, sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (by simp [sr2lnkrtTuAsTLFIPre, sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (by rw [K.hbb]; simp [sr2lnkrtTuAsTLFIPre, sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (by simp [sr2lnkrtTuAsTLFIPre, sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (by simp [sr2lnkrtTuAsTLFIPre, sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (by simp [sr2lnkrtTuAsTLFIPre, sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (by simp [sr2lnkrtTuAsTLFIPre, sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (fun τ hτ => (hv.1 τ hτ).1) (fun τ hτ => rfl) K.hwdv K.hT0 K.hE0 K.hP6 K.hTv K.hEv K.hPv K.hwm K.hCb K.hρ
  rw [K.htie1]
  exact bldK_wb_weak rfl (le_of_eq K.hoff.symm) (fun τ hτ ρ _ f hf => K.htie0 τ hτ ρ f hf) key

theorem sr2lnkrtTuAsASMBldK_h17 {W : ℤ} {S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D : ℕ} {z : Sr2lnkrtTuSz} {Ds : List Sr2lnkrexE} (ex : ℕ → ℕ) (hex : ∀ i < 64, ((ex i : ℕ) : ℤ) ≤ W)
    {lim : Limits} {Pg : Program} {d E : ℕ} {μ0 : ℕ → ℤ} {hb : ℕ} {Q : Sr2lnkrtTuAsTLFDat} {tau : ℕ → ℕ}
    (N : Sr2lnkrtTuFNum W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds) (hlim : lim.space = S) (hword : lim.word = W) (hE : E = sr2lnkrtTuChAE B0 z) (hd : d + 1 + 3 < lim.depth) {Λ : Sr2lnkrexrL} {ks dg : ℕ → ℕ} {Dm : ℕ} (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) ks dg Dm)
    (Ks : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Sr2lnkrtTuAsASMBldKNb W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds ex lim Pg (d + 1) E μ0 hb (hb + 4 + 3 * 16) Q tau qf Λ ks dg Dm) :
    ∀ qf (hv : sr2lnkrtTuAsTFBV z tau qf), Sr2lnkrtTuChAIG lim Pg (d + 1) PB D B0 E μ0 (sr2lnkrtTuAsTLFsNb B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (hb + 4 + 3 * 16) Q.cn (Q.nV qf) Q.nbN Q.tNb) (sr2lnkrtTuAsTLFIPre B0 z Q qf 17) := by
  intro qf hv
  have K := Ks qf hv
  have key := sr2lnkrtTuAsGXTLF_nbS ex hex N rfl C hlim hword hE hd K.N2 K.hMd1 K.hoff K.hp K.hfp K.hq K.hdiv K.hpow K.hlog K.hbe K.hxZ K.hκZ K.hlZ K.hdZ K.h1Z (sr2lnkrtTuAsTLFIPre B0 z Q qf 17) (by simp [sr2lnkrtTuAsTLFIPre, sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (by simp [sr2lnkrtTuAsTLFIPre, sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (by simp [sr2lnkrtTuAsTLFIPre, sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (by rw [K.hbb]; simp [sr2lnkrtTuAsTLFIPre, sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (by simp [sr2lnkrtTuAsTLFIPre, sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (by simp [sr2lnkrtTuAsTLFIPre, sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (by simp [sr2lnkrtTuAsTLFIPre, sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (by simp [sr2lnkrtTuAsTLFIPre, sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (fun τ hτ => (hv.1 τ hτ).1) (fun τ hτ => rfl) K.hwdv K.hT0 K.hE0 K.hP6 K.hR0 K.hTv K.hEv K.hPv K.hRv K.hwm K.hCb K.hρ
  rw [K.htie1]
  exact bldK_nb_weak rfl (le_of_eq K.hoff.symm) (fun τ hτ ρ _ f hf => K.htie0 τ hτ ρ f hf) key

theorem sr2lnkrtTuAsASMBldK_h18 {W : ℤ} {S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D : ℕ} {z : Sr2lnkrtTuSz} {Ds : List Sr2lnkrexE} (ex : ℕ → ℕ) (hex : ∀ i < 64, ((ex i : ℕ) : ℤ) ≤ W)
    {lim : Limits} {Pg : Program} {d E : ℕ} {μ0 : ℕ → ℤ} {hb : ℕ} {Q : Sr2lnkrtTuAsTLFDat} {tau : ℕ → ℕ}
    (N : Sr2lnkrtTuFNum W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds) (hlim : lim.space = S) (hword : lim.word = W) (hE : E = sr2lnkrtTuChAE B0 z) (hd : d + 1 + 3 < lim.depth) (hnMK : z.nMK = nF * z.nI) {Λ : Sr2lnkrexrL} {ks dg : ℕ → ℕ} {Dm : ℕ} (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) ks dg Dm)
    (Ks : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Sr2lnkrtTuAsASMBldKMkx W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds ex lim Pg (d + 1) E μ0 hb (hb + 4 + 3 * 17) Q tau qf Λ ks dg Dm) :
    ∀ qf (hv : sr2lnkrtTuAsTFBV z tau qf), Sr2lnkrtTuChAIG lim Pg (d + 1) PB D B0 E μ0 (sr2lnkrtTuAsTLFsMkx B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (hb + 4 + 3 * 17) (Q.mkX qf) Q.tMkx) (sr2lnkrtTuAsTLFIPre B0 z Q qf 18) := by
  intro qf hv
  have K := Ks qf hv
  have key := sr2lnkrtTuAsGXTLF_mkx ex hex N rfl C hlim hword hE hd hnMK K.Y K.hZ K.HF K.hKc K.hp K.hfp K.hq K.hdiv K.hpow K.hlog K.hbe K.N2 K.hmkX (sr2lnkrtTuAsTLFIPre B0 z Q qf 18)
  have e : sr2lnkrtTuAsTLFsMkx B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (hb + 4 + 3 * 17) (Q.mkX qf) Q.tMkx = sr2lnkrtTuAsTLFsMkx B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (hb + 4 + 3 * 17) (Q.mkX qf) (sr2lnkrtTuChAMkxT K.X (sr2lnkretxT ((sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t * Λ.G * K.Γ.Kc * 2) K.FT.wl.length K.FF.wl.length K.FI.wl.length K.wm (sr2lnkretxBF K.Y (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t).prod (sr2lnkretxBI K.Y (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t).prod K.X)) := by
    rw [K.htie0]
  rw [e]
  exact key

theorem sr2lnkrtTuAsASMBldK_h19 {W : ℤ} {S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D : ℕ} {z : Sr2lnkrtTuSz} {Ds : List Sr2lnkrexE} (ex : ℕ → ℕ) (hex : ∀ i < 64, ((ex i : ℕ) : ℤ) ≤ W)
    {lim : Limits} {Pg : Program} {d E : ℕ} {μ0 : ℕ → ℤ} {hb : ℕ} {Q : Sr2lnkrtTuAsTLFDat} {tau : ℕ → ℕ}
    (N : Sr2lnkrtTuFNum W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds) (hlim : lim.space = S) (hword : lim.word = W) (hE : E = sr2lnkrtTuChAE B0 z) (hd : d + 1 + 3 < lim.depth) (hnMK : z.nMK = nF * z.nI) {Λ : Sr2lnkrexrL} {ks dg : ℕ → ℕ} {Dm : ℕ} (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) ks dg Dm)
    (Ks : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Sr2lnkrtTuAsASMBldKMkt W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds ex lim Pg (d + 1) E μ0 hb (hb + 4 + 3 * 18) Q tau qf Λ ks dg Dm) :
    ∀ qf (hv : sr2lnkrtTuAsTFBV z tau qf), Sr2lnkrtTuChAIG lim Pg (d + 1) PB D B0 E μ0 (sr2lnkrtTuAsTLFsMkt B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (hb + 4 + 3 * 18) (Q.mkT qf) Q.tMkt) (sr2lnkrtTuAsTLFIPre B0 z Q qf 19) := by
  intro qf hv
  have K := Ks qf hv
  have key := sr2lnkrtTuAsGXTLF_mkt ex hex N rfl C hlim hword hE hd hnMK K.Y K.hbA K.hbT K.hT K.hA K.hwA K.hwT K.hmk K.hxX K.hp K.hfp K.hq K.hdiv K.hpow K.hlog K.hbe K.N2 K.hmkT K.hmkX (sr2lnkrtTuAsTLFIPre B0 z Q qf 19) (by show (sr2lnkrtTuLayMKX B0 z, z.nMK, fun i => Q.mkX qf (i / z.nI) (i % z.nI)) ∈ sr2lnkrtTuAsTLFIPre B0 z Q qf 19; simp [sr2lnkrtTuAsTLFIPre, sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs])
  have e : sr2lnkrtTuAsTLFsMkt B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (hb + 4 + 3 * 18) (Q.mkT qf) Q.tMkt = sr2lnkrtTuAsTLFsMkt B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (hb + 4 + 3 * 18) (Q.mkT qf) (200 + sr2lnkrtEdTtLT ((sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t * Λ.G * (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).Kc * 5) ((sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t * Λ.G * (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).Kc * 2) K.FA.wl.length K.FT.wl.length K.wm K.X (K.FA.bs Λ (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).Kc ks).prod (K.FT.bs Λ (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).t (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex).Kc ks).prod) := by
    rw [K.htie0]
  rw [e]
  exact key

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-! # BLDK c: `sr2lnkrtTuAsASMBldK_R0R1` and `_h15_19` over the BldB inputs, ONE residual structure `Sr2lnkrtTuAsASMBldKRes`.

TABLE (the 7 fields of `BldGMu2`: `R0 R1 h15 h16 h17 h18 h19`). Residual `KMu` (per `μ1` with `Mfr μ1`) = `R1 : KStg` (22 fields, BldKa), `R0 : KStg0` (8 fields), `k15 .. k19 : ∀ qf, TFBV z tau qf → KDwe/KWb/KNb/KMkx/KMkt` (BldKb).
DERIVED (this layer): `VR VN VJ hVR hVN hVJ` (rfl), R0's `CD` (from R1, `E0 ≤ E`) and its 11 `≤ Zb` bounds (from R1), `hh`, `hqf hdw`, the 9 `∈ TLFIPre` memberships, all substitutions `Q.* qf` (see BldKb docstring).
INPUTS (not residual; consumer, producer): `hex` (`sr2lnkrtTuAsASMR0_hex`, word bounds `N nE EDG CLS nI nP pO ≤ W`), `N := TF.num` (`BldBTailFacts`), `hlim hword := H.hlim H.hword`, `hE := rfl`, `hd4 := bldG_hd4 H`, `hnW hnMK := rfl`, `C` (BLDJ `BldGMu2.C`, converted by `GX_ctx_ex`).
PLUG into `bldG_R0'` (BldGb): `R0 := (bldK_R0R1 ..).1`, `R1 := (..).2`, `h15 .. h19 := bldK_h15_19 ..` (conjunction `h15 ∧ h16 ∧ h17 ∧ h18 ∧ h19`).
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light

/-- The outputs: exactly the `R0 R1 h15..h19` fields of `BldGMu2`. -/
structure Sr2lnkrtTuAsASMBldKOut (W : ℤ) (S : ℕ) (Zb : ℕ) (Ds : List Sr2lnkrexE) (lim : Limits) (P : Program) (d : ℕ) (pB : ℕ) (PB : ℕ) (D : ℕ) (B0 : ℕ) (E : ℕ) (z : Sr2lnkrtTuSz) (P0 : ℕ) (t : ℕ) (Kc : ℕ) (FR : ℕ) (nF : ℕ) (nB : ℕ) (PV : ℕ) (PA : ℕ) (SL : ℕ) (AO : ℕ) (nPv : ℕ) (EDGE : ℕ) (POOL : ℕ) (numR : ℕ) (numJ : ℕ) (nP : ℕ) (ex : ℕ → ℕ) (tau : ℕ → ℕ) (Q : Sr2lnkrtTuAsTLFDat) (hb : ℕ) (μ0 : ℕ → ℤ) (Tfr : ℕ) (sp : Sr2lnkrtTuAsHSpec) (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ) : Type where
  R0 : Sr2lnkrtTuAsTP14Stg lim S Zb PB D B0 (sr2lnkrtTuChAE B0 (sr2lnkrtTuAsTP10z0 z)) μ0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex tau Q sp Λ ks
  R1 : Sr2lnkrtTuAsTP14Stg lim S Zb PB D B0 E μ0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex tau Q sp Λ ks
  h15 : ∀ qf (hv : sr2lnkrtTuAsTFBV z tau qf), Sr2lnkrtTuChAIG lim P (d + 1) PB D B0 E μ0
      (sr2lnkrtTuAsTLFsDwe B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (hb + 4 + 3 * 14) (Q.dweV qf) Q.tDw) (sr2lnkrtTuAsTLFIPre B0 z Q qf 15)
  h16 : ∀ qf (hv : sr2lnkrtTuAsTFBV z tau qf), Sr2lnkrtTuChAIG lim P (d + 1) PB D B0 E μ0
      (sr2lnkrtTuAsTLFsWb B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (hb + 4 + 3 * 15) Q.cr (Q.wV qf) Q.nbW Q.tWb) (sr2lnkrtTuAsTLFIPre B0 z Q qf 16)
  h17 : ∀ qf (hv : sr2lnkrtTuAsTFBV z tau qf), Sr2lnkrtTuChAIG lim P (d + 1) PB D B0 E μ0
      (sr2lnkrtTuAsTLFsNb B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (hb + 4 + 3 * 16) Q.cn (Q.nV qf) Q.nbN Q.tNb) (sr2lnkrtTuAsTLFIPre B0 z Q qf 17)
  h18 : ∀ qf (hv : sr2lnkrtTuAsTFBV z tau qf), Sr2lnkrtTuChAIG lim P (d + 1) PB D B0 E μ0
      (sr2lnkrtTuAsTLFsMkx B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (hb + 4 + 3 * 17) (Q.mkX qf) Q.tMkx) (sr2lnkrtTuAsTLFIPre B0 z Q qf 18)
  h19 : ∀ qf (hv : sr2lnkrtTuAsTFBV z tau qf), Sr2lnkrtTuChAIG lim P (d + 1) PB D B0 E μ0
      (sr2lnkrtTuAsTLFsMkt B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (hb + 4 + 3 * 18) (Q.mkT qf) Q.tMkt) (sr2lnkrtTuAsTLFIPre B0 z Q qf 19)

/-- **THE ONE RESIDUAL (per start memory)** of `R0 R1 h15..h19`. -/
structure Sr2lnkrtTuAsASMBldKMu (W : ℤ) (S : ℕ) (Zb : ℕ) (Ds : List Sr2lnkrexE) (lim : Limits) (P : Program) (d : ℕ) (pB : ℕ) (PB : ℕ) (D : ℕ) (B0 : ℕ) (E : ℕ) (z : Sr2lnkrtTuSz) (P0 : ℕ) (t : ℕ) (Kc : ℕ) (FR : ℕ) (nF : ℕ) (nB : ℕ) (PV : ℕ) (PA : ℕ) (SL : ℕ) (AO : ℕ) (nPv : ℕ) (EDGE : ℕ) (POOL : ℕ) (numR : ℕ) (numJ : ℕ) (nP : ℕ) (ex : ℕ → ℕ) (tau : ℕ → ℕ) (Q : Sr2lnkrtTuAsTLFDat) (hb : ℕ) (μ0 : ℕ → ℤ) (Tfr : ℕ) (sp : Sr2lnkrtTuAsHSpec) (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ)
    (hE0 : sr2lnkrtTuChAE B0 (sr2lnkrtTuAsTP10z0 z) ≤ E) : Type where
  R1 : Sr2lnkrtTuAsASMBldKStg lim S Zb PB D B0 E μ0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex tau Q sp Λ ks
  R0 : Sr2lnkrtTuAsASMBldKStg0 lim S Zb PB D B0 (sr2lnkrtTuChAE B0 (sr2lnkrtTuAsTP10z0 z)) μ0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex tau Q sp Λ ks (sr2lnkrtTuAsASMBldK_CD0 hE0 R1)
  k15 : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Sr2lnkrtTuAsASMBldKDwe W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds ex lim P (d + 1) E μ0 hb (hb + 4 + 3 * 14) Q tau qf
  k16 : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Sr2lnkrtTuAsASMBldKWb W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds ex lim P (d + 1) E μ0 hb (hb + 4 + 3 * 15) Q tau qf Λ ks dg Dm
  k17 : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Sr2lnkrtTuAsASMBldKNb W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds ex lim P (d + 1) E μ0 hb (hb + 4 + 3 * 16) Q tau qf Λ ks dg Dm
  k18 : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Sr2lnkrtTuAsASMBldKMkx W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds ex lim P (d + 1) E μ0 hb (hb + 4 + 3 * 17) Q tau qf Λ ks dg Dm
  k19 : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Sr2lnkrtTuAsASMBldKMkt W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds ex lim P (d + 1) E μ0 hb (hb + 4 + 3 * 18) Q tau qf Λ ks dg Dm

section out
variable {W : ℤ} {S : ℕ} {Zb : ℕ} {Ds : List Sr2lnkrexE} {lim : Limits} {P : Program} {d : ℕ} {pB : ℕ} {PB : ℕ} {D : ℕ} {B0 : ℕ} {E : ℕ} {z : Sr2lnkrtTuSz} {P0 : ℕ} {t : ℕ} {Kc : ℕ} {FR : ℕ} {nF : ℕ} {nB : ℕ} {PV : ℕ} {PA : ℕ} {SL : ℕ} {AO : ℕ} {nPv : ℕ} {EDGE : ℕ} {POOL : ℕ} {numR : ℕ} {numJ : ℕ} {nP : ℕ} {ex : ℕ → ℕ} {tau : ℕ → ℕ} {Q : Sr2lnkrtTuAsTLFDat} {hb : ℕ} {μ0 : ℕ → ℤ} {Tfr : ℕ} {sp : Sr2lnkrtTuAsHSpec} {Λ : Sr2lnkrexrL} {ks dg : ℕ → ℕ} {Dm : ℕ}

/-- `R0 R1` from the residual. -/
def sr2lnkrtTuAsASMBldK_R0R1_gen (hE : E = sr2lnkrtTuChAE B0 z)
    (K : Sr2lnkrtTuAsASMBldKMu W S Zb Ds lim P d pB PB D B0 E z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR numJ nP ex tau Q hb μ0 Tfr sp Λ ks dg Dm (hE ▸ sr2lnkrtTuAsTP10_ChAE_le B0 z)) :
    Sr2lnkrtTuAsTP14Stg lim S Zb PB D B0 (sr2lnkrtTuChAE B0 (sr2lnkrtTuAsTP10z0 z)) μ0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex tau Q sp Λ ks × Sr2lnkrtTuAsTP14Stg lim S Zb PB D B0 E μ0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex tau Q sp Λ ks :=
  (sr2lnkrtTuAsASMBldK_R0 (hE ▸ sr2lnkrtTuAsTP10_ChAE_le B0 z) K.R1 K.R0, K.R1.toStg)

/-- `h15 .. h19` from the residual. -/
theorem sr2lnkrtTuAsASMBldK_h15_19_gen (hex : ∀ i < 64, ((ex i : ℕ) : ℤ) ≤ W)
    (N : Sr2lnkrtTuFNum W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds)
    (hlim : lim.space = S) (hword : lim.word = W) (hE : E = sr2lnkrtTuChAE B0 z) (hd4 : d + 4 < lim.depth)
    (hnW : z.nW = 3 * nB) (hnMK : z.nMK = nF * z.nI)
    (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ks dg Dm)
    (K : Sr2lnkrtTuAsASMBldKMu W S Zb Ds lim P d pB PB D B0 E z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR numJ nP ex tau Q hb μ0 Tfr sp Λ ks dg Dm (hE ▸ sr2lnkrtTuAsTP10_ChAE_le B0 z)) :
    (∀ qf (hv : sr2lnkrtTuAsTFBV z tau qf), Sr2lnkrtTuChAIG lim P (d + 1) PB D B0 E μ0
      (sr2lnkrtTuAsTLFsDwe B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (hb + 4 + 3 * 14) (Q.dweV qf) Q.tDw) (sr2lnkrtTuAsTLFIPre B0 z Q qf 15)) ∧
    (∀ qf (hv : sr2lnkrtTuAsTFBV z tau qf), Sr2lnkrtTuChAIG lim P (d + 1) PB D B0 E μ0
      (sr2lnkrtTuAsTLFsWb B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (hb + 4 + 3 * 15) Q.cr (Q.wV qf) Q.nbW Q.tWb) (sr2lnkrtTuAsTLFIPre B0 z Q qf 16)) ∧
    (∀ qf (hv : sr2lnkrtTuAsTFBV z tau qf), Sr2lnkrtTuChAIG lim P (d + 1) PB D B0 E μ0
      (sr2lnkrtTuAsTLFsNb B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (hb + 4 + 3 * 16) Q.cn (Q.nV qf) Q.nbN Q.tNb) (sr2lnkrtTuAsTLFIPre B0 z Q qf 17)) ∧
    (∀ qf (hv : sr2lnkrtTuAsTFBV z tau qf), Sr2lnkrtTuChAIG lim P (d + 1) PB D B0 E μ0
      (sr2lnkrtTuAsTLFsMkx B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (hb + 4 + 3 * 17) (Q.mkX qf) Q.tMkx) (sr2lnkrtTuAsTLFIPre B0 z Q qf 18)) ∧
    (∀ qf (hv : sr2lnkrtTuAsTFBV z tau qf), Sr2lnkrtTuChAIG lim P (d + 1) PB D B0 E μ0
      (sr2lnkrtTuAsTLFsMkt B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (hb + 4 + 3 * 18) (Q.mkT qf) Q.tMkt) (sr2lnkrtTuAsTLFIPre B0 z Q qf 19)) := by
  have hd : d + 1 + 3 < lim.depth := by omega
  have C' := sr2lnkrtTuAsGX_ctx_ex C ex
  exact ⟨sr2lnkrtTuAsASMBldK_h15 ex hex N hlim hword hE hd hnW K.k15,
    sr2lnkrtTuAsASMBldK_h16 ex hex N hlim hword hE hd C' K.k16,
    sr2lnkrtTuAsASMBldK_h17 ex hex N hlim hword hE hd C' K.k17,
    sr2lnkrtTuAsASMBldK_h18 ex hex N hlim hword hE hd hnMK C' K.k18,
    sr2lnkrtTuAsASMBldK_h19 ex hex N hlim hword hE hd hnMK C' K.k19⟩

end out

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


/-!
# BLDRT c0: `NU5Pl` depends on the memory only through the guarded `lv'.y` (`ModSr2LayNestedKindRamTuAsASMBldRTc0`)

`sr2lnkrtTuAsASMBldRT_NU5Pl_congr`: two csrs (at memories `μ0`, `μ1`) with the same data fields (addresses, offsets, `eI`, `eD`) and the same
values `μ (L_VAL + p)` for `p < lOff (numR*numJ)` give the same `sr2lnkrtTuAsNU5Pl`.
-/
set_option maxHeartbeats 8000000
namespace APSPResearch.Modular.SharedRows
open Light
section
variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
  {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
  (F : Sr2lcFrame numR numJ nPv)
  {μ0 μ1 : ℕ → ℤ} (cfg : Sr2lnkrtTuAsNU1Cfg) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz)
  (csr : SrListCsr inst μ0) (csr' : SrListCsr inst μ1) (ξ : ℕ → ZMod (2 ^ w)) (B0 pIn pOut nP : ℕ)
  (lst : List (Sr2lcEdge numR numJ nPv)) (qf off pj : ℕ → ℕ)
  (ER : List (Sr2lcEdge numR numJ nPv)) (xq : ℕ → Sr2lcEdge numR numJ nPv) (a1q : ℕ → ℕ) (PHa : ℕ)
  (vofB rclB : ℕ → ℕ → ℕ → ℕ) (S0 : ℕ)

theorem sr2lnkrtTuAsASMBldRT_stage_y (pl : Sr2lnkrtTuTLPl numR numJ nPv) (g : ℕ → ℕ) :
    sr2lnkrtTuAsNU1Fix h nP (sr2lnkrtTuAsNU2Pl1 h (sr2lnkrtTuAsPL1Pl0 Z t fp inst π F h z B0 pIn pOut nP lst qf off pj ER xq a1q PHa
      { pl with lv' := { pl.lv' with y := g } }) S0) =
    (let S := sr2lnkrtTuAsNU1Fix h nP (sr2lnkrtTuAsNU2Pl1 h (sr2lnkrtTuAsPL1Pl0 Z t fp inst π F h z B0 pIn pOut nP lst qf off pj ER xq a1q PHa pl) S0)
     { S with lv' := { S.lv' with y := g } }) := rfl

theorem sr2lnkrtTuAsASMBldRT_Pl00_y
    (h1 : csr'.T_TAB = csr.T_TAB) (h2 : csr'.E_OFF = csr.E_OFF) (h3 : csr'.E_I = csr.E_I) (h4 : csr'.E_D = csr.E_D)
    (h5 : csr'.L_OFF = csr.L_OFF) (h6 : csr'.L_VAL = csr.L_VAL) (h7 : csr'.eOff = csr.eOff) (h8 : csr'.eI = csr.eI)
    (h9 : csr'.eD = csr.eD) (h10 : csr'.lOff = csr.lOff) :
    sr2lnkrtTuAsNU1Pl00 Z t fp inst π F cfg h z csr' ξ pIn pOut nP ER xq a1q vofB rclB =
    (let q := sr2lnkrtTuAsNU1Pl00 Z t fp inst π F cfg h z csr ξ pIn pOut nP ER xq a1q vofB rclB
     { q with lv' := { q.lv' with y := fun p => (μ1 (csr.L_VAL + p)).toNat } }) := by
  unfold sr2lnkrtTuAsNU1Pl00
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

theorem sr2lnkrtTuAsASMBldRT_NU5Pl_congr
    (h1 : csr'.T_TAB = csr.T_TAB) (h2 : csr'.E_OFF = csr.E_OFF) (h3 : csr'.E_I = csr.E_I) (h4 : csr'.E_D = csr.E_D)
    (h5 : csr'.L_OFF = csr.L_OFF) (h6 : csr'.L_VAL = csr.L_VAL) (h7 : csr'.eOff = csr.eOff) (h8 : csr'.eI = csr.eI)
    (h9 : csr'.eD = csr.eD) (h10 : csr'.lOff = csr.lOff)
    (hy : ∀ p < csr.lOff (numR * numJ), μ1 (csr.L_VAL + p) = μ0 (csr.L_VAL + p)) :
    sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr' ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0 =
    sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0 := by
  have hyg : (fun p => if p < csr'.lOff (numR * numJ) then (μ1 (csr'.L_VAL + p)).toNat else 0) =
      (fun p => if p < csr.lOff (numR * numJ) then (μ0 (csr.L_VAL + p)).toNat else 0) := by
    funext p
    rw [h10, h6]
    by_cases hp : p < csr.lOff (numR * numJ)
    · simp only [hp, if_true]; rw [hy p hp]
    · simp only [hp, if_false]
  have hyg2 : (fun p => if p < csr.lOff (numR * numJ) then (μ1 (csr.L_VAL + p)).toNat else 0) =
      (fun p => if p < csr.lOff (numR * numJ) then (μ0 (csr.L_VAL + p)).toNat else 0) := by
    funext p
    by_cases hp : p < csr.lOff (numR * numJ)
    · simp only [hp, ite_true]; rw [hy p hp]
    · simp only [hp, ite_false]
  have e := sr2lnkrtTuAsASMBldRT_Pl00_y Z t fp inst π F cfg h z csr csr' ξ pIn pOut nP ER xq a1q vofB rclB h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  unfold sr2lnkrtTuAsNU5Pl sr2lnkrtTuAsNU2Pl
  rw [e]
  rw [sr2lnkrtTuAsASMBldRT_stage_y Z t fp inst π F h z B0 pIn pOut nP lst qf off pj ER xq a1q PHa S0]
  try rw [h1]
  try rw [h2]
  try rw [h3]
  try rw [h4]
  try rw [h5]
  try rw [h6]
  try rw [h7]
  try rw [h8]
  try rw [h9]
  try rw [h10]
  try rw [hyg2]

end
end APSPResearch.Modular.SharedRows

end
end

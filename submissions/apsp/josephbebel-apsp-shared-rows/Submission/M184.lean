module

public import Submission.M126
public import Submission.M129
public import Submission.M13
public import Submission.M15
public import Submission.M153
public import Submission.M155
public import Submission.M158
public import Submission.M159
public import Submission.M174
public import Submission.M175
public import Submission.M176
public import Submission.M179
public import Submission.M180
public import Submission.M181
public import Submission.M182
public import Submission.M183
public import Submission.M195
import all Submission.M195
public meta import Submission.M3
public import Submission.M35
public import Submission.M72
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


section

@[expose] public section


/-!
# BLDR1S f: port of KDa's `k15` shrink to the LOC saved-class chain (`ModSr2LayNestedKindRamTuAsASMBldR1Sf`)

## TABLE
| item | statement | status |
|---|---|---|
| `BldLOCKDXRes Mf hMf pB ..` | `BldLOCXRes` with `BldRXMu` replaced by `BldKDMu` (so `k15 : BldKDDweR`, 23 atoms instead of the 28 of `BldRQDweR`) | structure |
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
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

structure BldLOCKDXRes (Mf : (ℕ → ℤ) → Prop) (hMf : BldLOCMf I μ' nE Mf) (pB : ℕ) (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (S0 : BldBStart I r μ' CLS nE nT) (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) (Wn : ℕ) : Type where
  hb : BldRQHb I.lim (A.sp I.nl) (rkHB I nE CLS) (I.shape nE) U.tau Dt.Q0d Dt.Λ Dt.ks Dt.dg Dt.Dm
  mu : ∀ (μ1 : ℕ → ℤ) (hm : Mf μ1), Sr2lnkrtTuAsASMBldKDMu (I.lim.word) (I.lim.space) (I.Zfront) (Tl.Ds) (I.lim) (I.P) (I.dp) pB (I.PB) (I.RPGBnd) (I.B0) (sr2lnkrtTuChAE (I.B0) ((I.shape nE))) ((I.shape nE)) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) ((I.split.nFam I.steps)) ((I.split.nBlk I.steps)) ((I.geo.PV I.steps)) (I.PA) (((I.numJ) / (I.nP)) + 1) 2 (I.PA) (I.EDG) (I.POOL) ((I.fullQ nE)).numR (I.numJ) (I.nP) (sr2lnkrtTuAsTP13ExB (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1)) (sr2lnkrtTuChAE (I.B0) ((I.shape nE)))) (U.tau) (Dt.Q0d) (I.hT) μ1 (Dt.Tfr) (A.sp I.nl) (Dt.Λ) (Dt.ks) (Dt.dg) (Dt.Dm) (sr2lnksEnt L (sr2lnkpN L nc) nc η I.N I.es) I.geo I.split (sr2lnkreFT L nc) (sr2lnkreFA L nc) (fun qf hv => bldLOC_CD B H S0 U hnc hη μ1 hm hMf qf hv rfl rfl rfl) (sr2lnkrtTuAsTP10_ChAE_le I.B0 (I.shape nE)) (fun i => rqVf U (i / (I.shape nE).nW)) (fun i => rqJf U (i / (I.shape nE).nW)) (fun i => rqA1 U (i / (I.shape nE).nW)) hb.Rc Wn

def BldLOCKDXRes.toX {Mf : (ℕ → ℤ) → Prop} {hMf : BldLOCMf I μ' nE Mf} {pB : ℕ} {B : I.Loaded r μ' CLS nE nT} {H : I.Ok}
    {U : I.EdgeData μ' CLS nE nT} {S0 : BldBStart I r μ' CLS nE nT} {Tl : Sr2lnkrtTuAsASMBldBTail D Ne'}
    {Dt : Sr2lnkrtTuAsASMBldBData} {hnc : 0 < nc} {hη : 0 < η} {Wn : ℕ}
    (R : BldLOCKDXRes Mf hMf pB B H U S0 Tl Dt hnc hη Wn) (hΛ : Dt.Λ = sr2lnkrtTuAsASMΛt L) :
    BldLOCXRes Mf hMf pB B H U S0 Tl Dt hnc hη Wn where
  hb := R.hb
  mu := fun μ1 hm => (R.mu μ1 hm).toRX (by rw [hΛ]; rfl)

end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDNX3 b: the primed shared stage record `BldNXHb` and the primed KD/LOC residual records (`ModSr2LayNestedKindRamTuAsASMBldNX3b`)

## TABLE
| item | statement |
|---|---|
| `BldNXHb` | `R : BldRYHb'` (`Nn := I.geo.nktNPos I.steps`, NO `hNx hnWW hWnW hNn`) + the three exact mask times `tR tN tJ` (the rest of `BldRKTimes'` is the existing `tt`) |
| `BldNXHb.toQ` | `BldNXHb -> BldRQHb (rkH ..)` via `bldRY_toQ` with `hNn := rfl`, `hNx := bldNX_hNx`, `hnWW hWnW` derived from `hNW`; needs `tt : BldRKTimes`, `T : BldRYTies`, `hQc`, `hΛ`, `hfx` (all hypotheses, discharged in NX3c at `planB`/`bldWM_Dt`) |
| `bldNX_hbB` | transport `BldRQHb (rkH) -> BldRQHb (rkHB)` (field copy, as `bldLOC_hb0`): ONE `hb` serves both `X` (front call) and `XB` (B call) |
| `BldKDXRes'` | `BldKDXRes` with `hb : BldNXHb` |
| `BldLOCKDXRes'` | `BldLOCKDXRes` WITHOUT `hb` (shared with `X.hb`) |
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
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

structure BldNXHb (I : Sr2lnkrtTuAsASMCase A) (nE CLS : ℕ) (U : I.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData) : Type where
  R : BldRYHb' om (I.geo.nktNPos I.steps) I.lim (rkH I nE CLS) (I.shape nE) U.tau Dt.Q0d Dt.Λ Dt.ks Dt.dg Dt.Dm
  tR : Dt.Q0d.tR = 15 + sr2lnkrtTuNxCT (I.geo.nktNPos I.steps) (40 + sr2lnkrtTuAsASMT6_tT R.Rc.toRc.sg Dt.Λ Dt.ks Dt.Dm (rkH I nE CLS) (I.geo.nktNPos I.steps) +
      sr2lnkrtTuAsASMT6_tE R.Rc.toRc.sg Dt.Λ Dt.ks Dt.Dm (rkH I nE CLS) (I.geo.nktNPos I.steps) + sr2lnkrtTuAsASMT6_tP R.Rc.toRc.sg Dt.Λ Dt.ks Dt.Dm (rkH I nE CLS) (I.geo.nktNPos I.steps) + 20) (I.geo.nktNPos I.steps) (rkH I nE CLS).nR (rkH I nE CLS).PV + 45
  tN : Dt.Q0d.tN = 15 + sr2lnkrtTuChACnT (I.geo.nktNPos I.steps) (bldRM_tNS R.Rc.toRc) (I.geo.nktNPos I.steps) + 45
  tJ : Dt.Q0d.tJ = 15 + (sr2lnkrtTuChACnT (I.geo.nktNPos I.steps) (bldRM_tNS R.Rc.toRc) (I.geo.nktNPos I.steps) + 100) + 45

def BldNXHb.toQ {U : I.EdgeData μ' CLS nE nT} {Dt : Sr2lnkrtTuAsASMBldBData} {tm : Sr2lnkrtTuAsASMBldHTimes} {sz : sr2lnkrtTuAsWP6cSz}
    {e : I.fam.nPv = I.PA}
    (K : BldNXHb I nE CLS U Dt) (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) (S0 : BldBStart I r μ' CLS nE nT)
    (tt : BldRKTimes I Dt.Λ Dt.ks Dt.Q0d) (T : BldRYTies I Dt) (hQc : Dt.Q0d = bldG_Q0d I (bldH_canon I U e tm) sz)
    (hΛ : Dt.Λ = sr2lnkrtTuAsASMΛt L) (hfx : (A.sp I.nl).fx = Sr2lnkrtTuAsBldA.fx L nc om) :
    BldRQHb I.lim (A.sp I.nl) (rkH I nE CLS) (I.shape nE) U.tau Dt.Q0d Dt.Λ Dt.ks Dt.dg Dt.Dm :=
  bldRY_toQ (om := om) (K.R.toYHb (I.geo.PV_pos I.steps) (bldNX_hNx (nE := nE) CLS H hnc hη) (bldNX_hnWW (nE := nE) CLS H hnc hη K.R.hNW) (bldNX_hWnW (nE := nE) CLS H hnc hη S0 K.R.hNW))
    T hQc rfl hΛ hfx (⟨tt, K.tR, K.tN, K.tJ⟩ : BldRKTimes' I Dt.Λ Dt.ks Dt.dg Dt.Dm Dt.Q0d K.R.Rc)


/-- The mask record transported from the `rkH` header to the `rkHB` header (`bldNX_hbB` on `Rc`; defeq on the used projections). -/
def BldNXHb.RcB {U : I.EdgeData μ' CLS nE nT} {Dt : Sr2lnkrtTuAsASMBldBData} (K : BldNXHb I nE CLS U Dt) :
    Sr2lnkrtTuAsASMBldRMRec I.lim (rkHB I nE CLS) (I.shape nE) U.tau Dt.Q0d Dt.Λ Dt.ks Dt.dg Dt.Dm :=
  { sg := K.R.Rc.toRc.sg, wr0 := K.R.Rc.toRc.wr0, wr1 := K.R.Rc.toRc.wr1, wr2 := K.R.Rc.toRc.wr2, Wm := K.R.Rc.toRc.Wm, w0 := K.R.Rc.toRc.w0,
    w1 := K.R.Rc.toRc.w1, w2 := K.R.Rc.toRc.w2, M := K.R.Rc.toRc.M, Nn := K.R.Rc.toRc.Nn, NT := K.R.Rc.toRc.NT, NE := K.R.Rc.toRc.NE,
    NP := K.R.Rc.toRc.NP, NR := K.R.Rc.toRc.NR }

/-- Transport of the shared record from the `rkH` header to the `rkHB` header (defeq on the used projections; the two differ only in `ex`). -/
def bldNX_hbB {I : Sr2lnkrtTuAsASMCase A} {nE CLS : ℕ} {U : I.EdgeData μ' CLS nE nT} {Dt : Sr2lnkrtTuAsASMBldBData}
    (K : BldRQHb I.lim (A.sp I.nl) (rkH I nE CLS) (I.shape nE) U.tau Dt.Q0d Dt.Λ Dt.ks Dt.dg Dt.Dm) :
    BldRQHb I.lim (A.sp I.nl) (rkHB I nE CLS) (I.shape nE) U.tau Dt.Q0d Dt.Λ Dt.ks Dt.dg Dt.Dm where
  Rc := { sg := K.Rc.sg, wr0 := K.Rc.wr0, wr1 := K.Rc.wr1, wr2 := K.Rc.wr2, Wm := K.Rc.Wm, w0 := K.Rc.w0, w1 := K.Rc.w1, w2 := K.Rc.w2, M := K.Rc.M, Nn := K.Rc.Nn, NT := K.Rc.NT, NE := K.Rc.NE, NP := K.Rc.NP, NR := K.Rc.NR }
  des := K.des
  numR := K.numR
  PV := K.PV
  CbR := K.CbR
  X := K.X
  Y := K.Y
  CbN := K.CbN
  CbJ := K.CbJ
  SL := K.SL
  AO := K.AO
  hnR := K.hnR
  hPV := K.hPV
  hSL := K.hSL
  hAO := K.hAO
  hcr := K.hcr
  htR := K.htR
  hCbR := K.hCbR
  hX := K.hX
  hP1 := K.hP1
  hY := K.hY
  hW := K.hW
  hNW := K.hNW
  hNx := K.hNx
  hnWW := K.hnWW
  hWnW := K.hWnW
  hcn := K.hcn
  htN := K.htN
  hCbN := K.hCbN
  hWN := K.hWN
  hcj := K.hcj
  htJ := K.htJ
  hCbJ := K.hCbJ
  hWJ := K.hWJ


structure BldKDXRes' (pB : ℕ) (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (S0 : BldBStart I r μ' CLS nE nT) (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) (Wn : ℕ) : Type where
  hb : BldNXHb I nE CLS U Dt
  mu : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), Sr2lnkrtTuAsASMBldKDMu (I.lim.word) (I.lim.space) (I.Zfront) (Tl.Ds) (I.lim) (I.P) (I.dp) pB (I.PB) (I.RPGBnd) (I.B0) (sr2lnkrtTuChAE (I.B0) ((I.shape nE))) ((I.shape nE)) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) ((I.split.nFam I.steps)) ((I.split.nBlk I.steps)) ((I.geo.PV I.steps)) (I.PA) (((I.numJ) / (I.nP)) + 1) 2 (I.PA) (I.EDG) (I.POOL) ((I.fullQ nE)).numR (I.numJ) (I.nP) (sr2lnkrtTuAsTP13Ex0 (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1))) (U.tau) (Dt.Q0d) (I.hT) μ1 (Dt.Tfr) (A.sp I.nl) (Dt.Λ) (Dt.ks) (Dt.dg) (Dt.Dm) (sr2lnksEnt L (sr2lnkpN L nc) nc η I.N I.es) I.geo I.split (sr2lnkreFT L nc) (sr2lnkreFA L nc) (fun qf hv => bldRK_CD B H S0 U hnc hη μ1 hm qf hv rfl rfl rfl) (sr2lnkrtTuAsTP10_ChAE_le I.B0 (I.shape nE)) (fun i => rqVf U (i / (I.shape nE).nW)) (fun i => rqJf U (i / (I.shape nE).nW)) (fun i => rqA1 U (i / (I.shape nE).nW)) hb.R.Rc.toRc Wn

structure BldLOCKDXRes' (Mf : (ℕ → ℤ) → Prop) (hMf : BldLOCMf I μ' nE Mf) (pB : ℕ) (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (S0 : BldBStart I r μ' CLS nE nT) (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) (Wn : ℕ) (hb : BldNXHb I nE CLS U Dt) : Type where
  mu : ∀ (μ1 : ℕ → ℤ) (hm : Mf μ1), Sr2lnkrtTuAsASMBldKDMu (I.lim.word) (I.lim.space) (I.Zfront) (Tl.Ds) (I.lim) (I.P) (I.dp) pB (I.PB) (I.RPGBnd) (I.B0) (sr2lnkrtTuChAE (I.B0) ((I.shape nE))) ((I.shape nE)) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) ((I.split.nFam I.steps)) ((I.split.nBlk I.steps)) ((I.geo.PV I.steps)) (I.PA) (((I.numJ) / (I.nP)) + 1) 2 (I.PA) (I.EDG) (I.POOL) ((I.fullQ nE)).numR (I.numJ) (I.nP) (sr2lnkrtTuAsTP13ExB (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1)) (sr2lnkrtTuChAE (I.B0) ((I.shape nE)))) (U.tau) (Dt.Q0d) (I.hT) μ1 (Dt.Tfr) (A.sp I.nl) (Dt.Λ) (Dt.ks) (Dt.dg) (Dt.Dm) (sr2lnksEnt L (sr2lnkpN L nc) nc η I.N I.es) I.geo I.split (sr2lnkreFT L nc) (sr2lnkreFA L nc) (fun qf hv => bldLOC_CD B H S0 U hnc hη μ1 hm hMf qf hv rfl rfl rfl) (sr2lnkrtTuAsTP10_ChAE_le I.B0 (I.shape nE)) (fun i => rqVf U (i / (I.shape nE).nW)) (fun i => rqJf U (i / (I.shape nE).nW)) (fun i => rqA1 U (i / (I.shape nE).nW)) hb.RcB Wn

end
end Sr2lnkrtTuAsASMCase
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
# BLDMW f: `BldMWFin` (+ `.toRT`), `BldMWRes'`, `bldMW_sy'` (copies of the WM versions at the MW pins/atoms)

Agent BLDMW, 2026-12-24. Backups `/tmp/asmBLDMWbak/`.
## TABLE
| item | change vs WM | status |
|---|---|---|
| `BldMWFin B H U hnc hη tm sz F` | `RA : BldMWAtI` (no `x4_hsub`), `hd0 : done0 = roDoneP` | structure |
| `BldMWFin.toRT` | `RA := bldMW_toRT` | def |
| `BldMWRes'` | `RO' : BldMWORes'` (R1 at `roDoneP`), `RA : BldWMTAtI` derived by `BldMWFin.toRT` | structure |
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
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

/-- **The residual of the WM-primed TL'/BE'** over the canonical `Dt := bldWM_Dt` (replaces `BldRA2Fin`; `m_hWmd` is derived). -/
structure BldMWFin (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData) : Type where
  hdn : ∀ t ∈ (bldWM_Dt B H U hnc hη tm sz F).done0, t.1 + t.2.1 ≤ sr2lnkrtTuChAE I.B0 (I.shape nE)
  hpos : 0 < nE
  hNth : bldWM_Nth L nc om η ≤ I.N
  hAsp : ∀ nl, A.sp nl = Sr2lnkrtTuAsBldA.sp L nc om nl
  htmD : tm.dweV (sr2lnkrtTuAsASMBldI_qfc U.tau (I.shape nE).nE (I.shape nE).nT) = fun idx =>
    sr2lnkrtTuAsTQwe I.split I.steps (I.split.fp I.steps I.φ) (I.fam.pv I.π) U.lst (idx / (3 * I.split.nBlk I.steps))
      (idx % (3 * I.split.nBlk I.steps))
  hd0 : (bldWM_Dt B H U hnc hη tm sz F).done0 = I.roDoneP B H U (bldWM_Dt B H U hnc hη tm sz F)
  RA : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), BldMWAtI B H U (bldWM_Dt B H U hnc hη tm sz F) μ1 hm
  EA : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), RTEInAt B H U (bldWM_Dt B H U hnc hη tm sz F) μ1 hm
  hTfin : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), RTTfin B H U (bldWM_Dt B H U hnc hη tm sz F) μ1 hm

/-- `BldWMTFin` (the `RTd` residual at `bldWM_Dt`) from `BldMWFin`: `.toRAi`-style conversion. -/
def BldMWFin.toRT {B : I.Loaded r μ' CLS nE nT} {H : I.Ok} {U : I.EdgeData μ' CLS nE nT} {hnc : 0 < nc} {hη : 0 < η}
    {tm : Sr2lnkrtTuAsASMBldHTimes} {sz : sr2lnkrtTuAsWP6cSz} {F : Sr2lnkrtTuAsASMBldBData}
    (S0 : BldBStart I r μ' CLS nE nT) (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (X : BldMWFin B H U hnc hη tm sz F) :
    BldWMTFin B H U (bldWM_Dt B H U hnc hη tm sz F) where
  hdn := X.hdn
  hpos := X.hpos
  hΛ := rfl
  hksT := fun g hg => by
    show ((I.geo.ks g : ℕ) : ℤ) = _
    exact bldRB_hksT B H g hg
  hBud := rfl
  RA := fun μ1 hm => bldMW_toRT B H U (bldWM_Dt B H U hnc hη tm sz F) μ1 hm S0 hnc hη hset hF X.hdn
    X.hNth X.hAsp X.htmD
    rfl (fun g hg => by
      show ((I.geo.ks g : ℕ) : ℤ) = _
      exact bldRB_hksT B H g hg)
    (fun i _ => rfl) (fun i _ => bldRD_hDm B H U hnc hη tm sz F i)
    rfl (bldRD_hvB B H U hnc hη tm sz F) (bldRD_hrB B H U hnc hη tm sz F) rfl X.hd0 rfl rfl
    (X.RA μ1 hm)
  EA := X.EA
  hTfin := X.hTfin


/-- **THE ONE RESIDUAL** of the integrated run. See the TABLE in the file docstring. -/
structure BldMWRes' (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type where
  RO' : BldMWORes' B H U Tl Dt hnc hη
  hpos : 0 < nE
  hΛ : Dt.Λ = sr2lnkrtTuAsASMΛt L
  hksT : ∀ g < L.nb, (Dt.ks g : ℤ) = (sr2lnkraPar L nc η 0 [] I.N I.es).getD (sr2lnkrmM L.nb + 32 + g) 0
  hBud : Dt.Bud = I.PB
  hNc : sr2lnkrtTuAsWP4eS L nc η + 6 ≤ I.N
  RA : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), BldWMTAtI B H U Dt μ1 hm
  EA : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), RTEInAt B H U Dt μ1 hm
  hTfin : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), RTTfin B H U Dt μ1 hm
  hcfgHb : Dt.cfg.hb = I.hT
  BC : Sr2lnkrtTuAsTP15BeCount Dt.nU Dt.mE Dt.nSE Dt.nE2 Dt.mL Dt.nSL Dt.nI Dt.nT2 (Dt.Zc * Dt.Y1) Dt.Q0 Dt.cR Dt.cJ
  hY1 : 1 ≤ Dt.Y1
  TM : Sr2lnkrtTuAsTP15Time ((I.Tld + 5) + sr2lnkrtTuAsTP4Tpro (I.split.nTag I.steps) (I.split.nFam I.steps) I.numJ I.nP I.pvTime + sr2lnkrtTuAsASMCpyT (sr2lnkrtTuAsASMWideK L nc om η) (sr2lnkrmNp L.nb 0) + 3180) ((sr2lnkrtTuAsTP15JsFr (sr2lnkrtTuAsWP1c m) sr2lnkrtTuAsWP1jFR sr2lnkrtTuAsWP1jPOOL (sr2lnkrtTuAsWP1jPB m) (sr2lnkrtTuAsWP1K2 m) I.B0 I.RPGPh I.steps I.geo.Kc I.FR (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) I.PA I.numJ I.nP I.EDG I.POOL I.N nE CLS (I.split.nTag I.steps) (L.np - 1) (I.shape nE) (I.fullQ nE)).length + 2 + Dt.Tfr) (((sr2lnkrtTuAsTP15JsB (sr2lnkrtTuAsWP1c m) sr2lnkrtTuAsWP1jFR sr2lnkrtTuAsWP1jPOOL (sr2lnkrtTuAsWP1jPB m) (sr2lnkrtTuAsWP1K3 m) I.B0 I.RPGPh I.steps I.geo.Kc I.FR (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) I.PA I.numJ I.nP I.EDG I.POOL I.N nE CLS (I.split.nTag I.steps) (L.np - 1) (I.shape nE) (I.fullQ nE)).length + 2 + Dt.Tb) + ((sr2lnkrtTuAsWP1cJsIB (sr2lnkrtTuAsWP1c m) (sr2lnkrtTuAsWP1K3 m) (sr2lnkrtTuAsWP1jPB m)).length + 2 + Dt.Tib)) (sr2lnkrtTuAsTMT I.PB (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) (I.shape nE) I.B0 (bldRPpl B H U Dt) Dt.Tfin) Dt.Tfin (sr2lnkrtTuBeT Dt.nU Dt.mE Dt.nSE Dt.nE2 Dt.mL Dt.nSL Dt.nI Dt.cR Dt.cJ Dt.nT2) ((Dt.Zc + 1) * (Dt.Y1 * Dt.Q0)) Dt.cP Dt.cF
  habs : (Dt.cP + Dt.cF + 102648) * ((Dt.Zc + 1) * (Dt.Y1 * Dt.Q0)) ≤ (A.T 0 I.N I.es)

/-- The `BldWMTFin` of the residual (`hdn` from `RO`). -/
def BldMWRes'.fin {B : I.Loaded r μ' CLS nE nT} {H : I.Ok} {U : I.EdgeData μ' CLS nE nT}
    {Tl : Sr2lnkrtTuAsASMBldBTail D Ne'} {Dt : Sr2lnkrtTuAsASMBldBData} {hnc : 0 < nc} {hη : 0 < η}
    (R : BldMWRes' B H U Tl Dt hnc hη) : BldWMTFin B H U Dt :=
  ⟨bldMW_hdn' R.RO', R.hpos, R.hΛ, R.hksT, R.hBud, R.RA, R.EA, R.hTfin⟩

/-- **The `CpyEZResI` of a loaded nonempty run** from the residual. -/
theorem bldMW_sy' (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) (har : Sr2Arity S m)
    (S0 : BldBStart I r μ' CLS nE nT) (TF : BldBTailFacts I Tl r μ' CLS nE nT)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (ht : Sr2lnkrtTuAsASMCase.addressThreshold L nc ≤ I.N) (R : BldMWRes' B H U Tl Dt hnc hη) :
    ∃ sy : Sr2lnkrtTuAsASMCpyEZResI I.lim I.P I.dp I.μ I.args I.post (A.T 0 I.N I.es) I.i,
      sy.Tld = I.Tld + 5 ∧ sy.loc = I.loc r ∧ sy.μ1 = I.mem μ' ∧
        sr2lnkrtTuAsASMCpyEZRestI sy = A.rest I.nl I.hb := by
  have hl := H.lookups
  obtain ⟨hdiv, hpow, hlog, hpd, hpp, -⟩ := hl
  have hld : Ends I.lim I.P I.dp (sr2lnkrtTuAsWP1cLd (sr2lnkrtTuAsWP1c m) I.hb m (sr2lnkrmNp L.nb 0) (sr2lnkrtTuAsASMEdC QE.c0 η) (sr2lnkrtTuAsASMEdD L nc om QE.d0 η) (sr2lnkrtTuAsWP1sb m))
      ⟨Light.frame I.args, I.μ⟩ (I.Tld + 5) (fun σ => σ = ⟨I.loc r, I.mem μ'⟩) :=
    B.ld.mono (Nat.le_add_right _ _) (fun _ h => h)
  have hw3 := wide_parameters L nc om η
  have he : I.es.length = m := by simpa using har _ H.pre.dom
  have hAr := H.cpy_arith ht
  obtain ⟨hlocA, hlocB⟩ := Loaded.cpy_loc (r := r) H har
  obtain ⟨hf1, hXD, hXN, hXB, hDN, hDB, hNB⟩ := sr2lnkrtTuAsASMCpy_fresh m
  have hfJ := fun j (hj : j ∈ [sr2lnkrtTuAsASMCpyJX m, sr2lnkrtTuAsASMCpyJD m, sr2lnkrtTuAsASMCpyJN m, sr2lnkrtTuAsASMCpyJB m]) => hf1 j hj
  have hjf : ∀ j, j ∈ [sr2lnkrtTuAsASMCpyJX m, sr2lnkrtTuAsASMCpyJD m, sr2lnkrtTuAsASMCpyJN m, sr2lnkrtTuAsASMCpyJB m] →
      sr2lnkrtTuAsWP1c m + 85 ≤ j ∧ (j < sr2lnkrtTuAsWP1K2 m ∨ sr2lnkrtTuAsWP1K2 m + 304 ≤ j) ∧ I.loc r j = 0 := by
    intro j hj
    obtain ⟨a, b, c⟩ := hf1 j hj
    refine ⟨a, Or.inr b, hlocB j ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl <;>
      simp only [sr2lnkrtTuAsASMCpyJX, sr2lnkrtTuAsASMCpyJD, sr2lnkrtTuAsASMCpyJN, sr2lnkrtTuAsASMCpyJB,
        sr2lnkrtTuAsWP1K, sr2lnkrtTuAsWP1c] <;> omega
  have hseg := H.hseg
  have hv : ∀ j < sr2lnkrmNp L.nb 0, 0 ≤ I.mem μ' (I.PB + j) ∧ I.mem μ' (I.PB + j) ≤ I.lim.word := by
    intro j hj
    have e : I.mem μ' (I.PB + j) = I.μ (I.PB + j) := by
      unfold Sr2lnkrtTuAsASMCase.mem sr2lnkrtTuAsTP16Mem
      rw [if_pos ⟨by omega, by omega⟩]
    rw [e]
    exact sr2lnkrtTuAsASMCpy_hv_par hseg (H.parBound hη) j hj
  have CF : Sr2lnkrtTuAsASMRPFCpy I.lim I.P (I.mem μ') (I.loc r) (sr2lnkrtTuAsWP1c m) I.PB I.RPGPh I.N (sr2lnkrmNp L.nb 0)
      (sr2lnkrtTuAsASMRPPSh I.hT I.tsz) (sr2lnkrtTuAsASMCpyJX m) (sr2lnkrtTuAsASMCpyJD m) (sr2lnkrtTuAsASMCpyJN m)
      (sr2lnkrtTuAsASMCpyJB m) (2 ^ (sr2lnkrtTuAsWP4eS L nc η + 6)) (sr2lnkrtTuAsASMWideK L nc om η) (sr2lnkrtTuAsWP1K2 m) I.ps :=
    { hps5 := hAr.1, hpl := hlocA, hNps := rfl
      hPh := by unfold RPGPh RPGBnd; rw [hAr.2.1]
      hjX := hjf _ (by simp), hjD := hjf _ (by simp), hjN := hjf _ (by simp), hjB' := hjf _ (by simp)
      hXD := hXD, hXN := hXN, hXB := hXB, hDN := hDN, hDB := hDB, hNB := hNB
      hsh := H.shift, hc1 := Nat.one_le_two_pow, hwBnd := hAr.2.2.1, hnpQ := hAr.2.2.2.1, htop := hAr.2.2.2.2.1, hv := hv }
  let rr : BldRSPF2I B H U Tl Dt hnc hη :=
    { hnE0 := S0.hnE0
      hD := S0.hD
      hG := S0.hG
      hTie := sr2lnkrtTuAsASMS3_hTie I.split I.steps (I.split.fp I.steps I.φ) I.inst (I.fam.pv I.π) (I.fam.frame I.φ) Dt.cfg
        (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) (I.shape nE) (B.csr1 H) I.ξ I.B0 0 (L.np - 1) I.nP U.lst U.qf
        I.bldBoff I.bldBpj (I.bldBER nE U.xq) U.xq Dt.a1q (I.fullQ nE).phA Dt.vofB Dt.rclB rfl (bldMW_hdn' R.RO') rfl rfl rfl rfl rfl rfl rfl
        rfl (I.fullQ_ok nE) (sr2lnks_G _ _ _ _ _ _).symm rfl rfl rfl rfl
      hlab := S0.hlab
      pt := sr2lnkrtTuAsWP1d_pties_of I.split I.steps (I.split.fp I.steps I.φ) I.inst (I.fam.pv I.π) (I.fam.frame I.φ) Dt.cfg
        (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) (I.shape nE) (B.csr1 H) I.ξ I.B0 0 (L.np - 1) I.nP U.lst U.qf
        I.bldBoff I.bldBpj (I.bldBER nE U.xq) U.xq Dt.a1q (I.fullQ nE).phA Dt.vofB Dt.rclB _ R.hcfgHb
      hIDt := rfl
      hCRt := rfl
      hCJt := rfl
      hDpv := H.cpy_dpv ht
      p := S0.p
      p2 := S0.p2
      O := bldMW_O' S0 R.RO' S0.tight hset hF
      CF := CF
      TL := fun μ1 hm => bldWM_TL' B H U Dt S0 hset hF hη hnc R.fin μ1 hm
      BE := fun μ1 hm => bldWM_BE' B H U Dt S0 hset hF hη hnc R.fin μ1 hm
      hLoc0 := S0.hLoc0
      BC := R.BC
      hY1 := R.hY1
      TM := R.TM
      habs := R.habs }
  let F := sr2lnkrtTuAsASMRPF_res2I hk hL (Rr := rr) (nX := 0) (PH := I.PH) (bT := I.bT) (bE := I.bE)
    (np0 := L.np) hld S0.hdr (by rw [he]) rfl rfl (by rw [he]) (by rw [he]) (by rw [he]) (by rw [he]) hpd hpp hdiv hpow hlog rfl rfl rfl
    H.hokWide le_rfl hw3.1 hw3.2.1 hw3.2.2 rfl rfl rfl rfl (by unfold B0; rw [U.nT_eq]) rfl rfl rfl
  refine ⟨F, rfl, rfl, rfl, ?_⟩
  exact rest_eqI F rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl



end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDMW g: `BldFinalResAtMW`, `.toRO`, `.toRI`, `bldMW_pins_fix2`, `BldFinalResMW`, `sr2_final_buildKe2MW`

Agent BLDMW, 2026-12-24. Backups `/tmp/asmBLDMWbak/`. Copies of RZh at `Dt := bldWM_Dt`, `done0⁺` pins, `RA : BldMWAtI`; `htmD` (pin on `tm`) added; the size threshold is `max (bldWM_Nth) (bldRZ_NthKe)`.
## RENAME TABLE for BLDRZ (WM/RZ name -> MW name)
| old | new |
|---|---|
| `BldFinalResAt''` | `BldFinalResAtMW` (adds field `htmD`; `RA : BldMWAtI` (13 atoms, no `x4_hsub`); pins `hd0 : done0 = roDoneP`, `hdIB' : doneIB = roDoneIBP`) |
| `BldFinalResAt''.toRO` / `.toRI` | `BldFinalResAtMW.toRO` / `.toRI` (`toRI : BldMWRes'`, uses `X : BldMWFin`) |
| `BldRZR1Res` | `BldMWR1Res` (R1 at `doneIB := roDoneP`) |
| `bldRP2_R1W` | `bldMW_R1W` |
| `BldFinalRes''` | `BldFinalResMW` (`Dt := bldWM_Dt`; threshold `max (bldWM_Nth) (bldRZ_NthKe) <= Ne`) |
| `sr2_final_buildKe2` | `sr2_final_buildKe2MW` |
| `bldRZ_pins_fix2` / `bldEA2_pins_fix` | `bldMW_pins_fix2` / `bldMW_pins_fix` |
| `BldRORes'` / `bldRO_hdn'` / `bldRO_O'` | `BldMWORes'` / `bldMW_hdn'` / `bldMW_O'` |
| `BldWMFin` / `.toRT` / `BldWMRes'` / `bldWM_sy'` / `bldWM_toRT` | `BldMWFin` / `.toRT` / `BldMWRes'` / `bldMW_sy'` / `bldMW_toRT` |
| `BldEA2Rem.toEA` | `BldEA2Rem.toEAMW` |
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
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

structure BldFinalResAtMW (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (S0 : BldBStart I r μ' CLS nE nT) (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (lam : ℕ → ℕ) (TBr : ℕ) : Type where
  hex : ∀ i < 64, ((sr2lnkrtTuAsTP13Ex0 (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1)) i : ℕ) : ℤ) ≤ I.lim.word
  LN : BldRLnRes I nE CLS U Dt
  Rg : BldRP2GRes (sr2lnkrtTuAsWP1pB I.hT) B H U Tl Dt hnc hη
  Wn : ℕ
  X : BldRP2XRes (sr2lnkrtTuAsWP1pB I.hT) B H U S0 Tl Dt hnc hη Wn
  des : BldRKDes L nc Dt.Λ (A.sp I.nl).fx
  tt : BldRKTimes I Dt.Λ Dt.ks Dt.Q0d
  hwbE : (A.sp I.nl).fx.wb = sr2lnkrtTuWb6Body sr2lnkrtTuLayK Wn (sr2lnkrtTuAsWP5d_eT X.hb.Rc.sg Dt.Λ)
      (sr2lnkrtTuAsWP5d_eE X.hb.Rc.sg Dt.Λ) (sr2lnkrtTuAsWP5d_eP X.hb.Rc.sg Dt.Λ)
  hnbE : (A.sp I.nl).fx.nb = sr2lnkrtTuNb6Body sr2lnkrtTuLayK Wn (sr2lnkrtTuAsWP5d_eT X.hb.Rc.sg Dt.Λ)
      (sr2lnkrtTuAsWP5d_eE X.hb.Rc.sg Dt.Λ) (sr2lnkrtTuAsWP5d_eP X.hb.Rc.sg Dt.Λ)
      (sr2lnkrtTuNxRlB X.hb.Rc.wr0 X.hb.Rc.wr1 X.hb.Rc.wr2 Dt.Λ X.hb.Rc.sg.sig_WnT)
  htmT : ∀ qf κ g, tm.mkT qf κ g = sr2lnktMk I.split I.steps κ g
  hd0 : Dt.done0 = I.roDoneP B H U Dt
  hdIB' : Dt.doneIB = I.roDoneIBP B H U Dt (bldRL_nl (I.roG nE CLS) U.tau (I.shape nE) Dt.Q0d)
  IB : Sr2lnkrtTuAsASMBldIIb I.lim I.P I.dp I.PB I.RPGBnd I.B0 I.liveEnd (I.shape nE) (sr2lnkrtTuAsWP1pIB I.hT)
    (I.fullQ nE).ibA (sr2lnkrtTuChACR I.B0 (I.shape nE)) (I.fullQ nE).nlA nT Dt.Q0d.cr (bldRL_nl (I.roG nE CLS) U.tau (I.shape nE) Dt.Q0d) Dt.doneIB (I.fullU nE).FiIB
  TL : ℕ
  Xhl : ℕ
  HL : BldRZHlRes I μ' nE CLS Dt lam Xhl TL
  ht : 240 + TL + (sr2lnkrtTuKT sr2lnkrtTuLayK (I.roG nE CLS).nT (sr2lnkrtTuBqT sr2lnkrtTuLayK LN.nb (I.roG nE CLS).nT 200)) + TBr ≤ Dt.Tb
  RA : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), BldMWAtI B H U Dt μ1 hm
  RemA : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), BldEA2Rem B H U Dt μ1 hm
  Pin : BldEA2Pin B H U Dt
  htmD : tm.dweV (sr2lnkrtTuAsASMBldI_qfc U.tau (I.shape nE).nE (I.shape nE).nT) = fun idx =>
    sr2lnkrtTuAsTQwe I.split I.steps (I.split.fp I.steps I.φ) (I.fam.pv I.π) U.lst (idx / (3 * I.split.nBlk I.steps))
      (idx % (3 * I.split.nBlk I.steps))
  RE : BldRE3AtP B H U Tl Dt hnc hη



/-- The `BldMWORes'` of the primed final record. -/
def BldFinalResAtMW.toRO {B : I.Loaded r μ' CLS nE nT} {H : I.Ok} {U : I.EdgeData μ' CLS nE nT}
    {S0 : BldBStart I r μ' CLS nE nT} {Tl : Sr2lnkrtTuAsASMBldBTail D Ne'} {Dt : Sr2lnkrtTuAsASMBldBData} {hnc : 0 < nc} {hη : 0 < η}
    {tm : Sr2lnkrtTuAsASMBldHTimes} (sz : sr2lnkrtTuAsWP6cSz)
    (TF : BldBTailFacts I Tl r μ' CLS nE nT) (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (Des : Sr2lnkrtTuAsASMBldBDes L nc D Ne') (hAD : ∀ nl, A.sp nl = D.sp nl) (GDes : Sr2lnkrtTuAsASMBldGDes D Tl.Ds)
    (hNe : Ne' ≤ I.N)
    (hQc : Dt.Q0d = bldG_Q0d I (bldH_canon I U (H.nPv_eq hnc hη.le) tm) sz)
    (hΛ : Dt.Λ = sr2lnkrtTuAsASMΛt L)
    (hksT : ∀ g < L.nb, (Dt.ks g : ℤ) = (sr2lnkraPar L nc η 0 [] I.N I.es).getD (sr2lnkrmM L.nb + 32 + g) 0)
    (hdgT : ∀ i < I.split.nBlk I.steps * (I.split.nTag I.steps + I.split.nFam I.steps), Dt.dg i = (sr2lcDigits I.φ).getD i 0)
    (hDm : ∀ i < I.split.nBlk I.steps * (I.split.nTag I.steps + I.split.nFam I.steps), Dt.dg i ≤ Dt.Dm)
    (hks : Dt.ks = I.geo.ks)
    (hplace : BldRZPlace I)
    {lam : ℕ → ℕ} {TBr : ℕ} (RR1 : BldMWR1Res (I.roG nE CLS) lam (bldRL_nl (I.roG nE CLS) U.tau (I.shape nE) Dt.Q0d) TBr B H U Tl Dt hnc hη)
    (R : BldFinalResAtMW B H U S0 Tl Dt hnc hη tm lam TBr) : BldMWORes' B H U Tl Dt hnc hη :=
  let hQ : BldGQTie I Dt.Q0d := by rw [hQc]; exact bldG_Q0d_tie _ _ _
  let hlab := (bldRO_ha' S0.tight H U hset hF hnc hη (bldRL_nl (I.roG nE CLS) U.tau (I.shape nE) Dt.Q0d)).2
  let ch := bldRL_cheap R.LN.G R.LN.hID S0.hEge hlab
  { R with
    R0 := bldRP2_R0W B H U Tl Dt hnc hη S0 TF Des hAD GDes hQ hNe R.hex hΛ hksT R.Rg
      (bldRP2_toRPK tm sz hQc hΛ hksT hdgT hDm hks R.htmT R.des R.tt Des hAD GDes TF hNe R.X R.hwbE R.hnbE)
    lam := lam, TBr := TBr
    R1 := bldMW_R1W (B := B) (H := H) (hnc := hnc) (hη := hη) S0 TF Des hAD GDes tm sz hQc hNe RR1
    nl := bldRL_nl (I.roG nE CLS) U.tau (I.shape nE) Dt.Q0d
    TN := sr2lnkrtTuKT sr2lnkrtTuLayK (I.roG nE CLS).nT (sr2lnkrtTuBqT sr2lnkrtTuLayK R.LN.nb (I.roG nE CLS).nT 200)
    hn := bldRS_hn U Dt S0.hEge R.LN
    hbE := ch.1, hdl := ch.2.1, hw0 := ch.2.2.1, hw1 := ch.2.2.2.1, hw2 := ch.2.2.2.2
    hTib := le_of_eq R.RE.P3.Tib.symm
    hmk := rfl, hnw := rfl, hlabY := bldRZ_hlabY nE CLS, hgnT := rfl
    pLam := Sr2lnkrtTuAsPrefill.first I.hT I.tsz, hp := hplace.entry, hbare := hplace.pB
    hl := bldRZ_hl Dt R.LN.G hlab hΛ hplace R.HL
    hdnT := bldRZ_hdnT U Dt }


/-- **The `BldMWRes'` of the double-primed final record** at `Dt := bldWM_Dt`. -/
def BldFinalResAtMW.toRI {B : I.Loaded r μ' CLS nE nT} {H : I.Ok} {U : I.EdgeData μ' CLS nE nT}
    {S0 : BldBStart I r μ' CLS nE nT} {Tl : Sr2lnkrtTuAsASMBldBTail D Ne'} {hnc : 0 < nc} {hη : 0 < η}
    {tm : Sr2lnkrtTuAsASMBldHTimes} {sz : sr2lnkrtTuAsWP6cSz} {F : Sr2lnkrtTuAsASMBldBData} {lam : ℕ → ℕ} {TBr : ℕ}
    (hpos : 0 < nE)
    (TF : BldBTailFacts I Tl r μ' CLS nE nT) (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hA : A.Good)
    (hKe : 2 ≤ A.Ke) (hN : max (bldWM_Nth L nc om η) (bldRZ_NthKe L nc om η) ≤ I.N)
    (Des : Sr2lnkrtTuAsASMBldBDes L nc D Ne') (hAD : ∀ nl, A.sp nl = D.sp nl) (GDes : Sr2lnkrtTuAsASMBldGDes D Tl.Ds)
    (hNe : Ne' ≤ I.N)
    (hAsp : ∀ nl, A.sp nl = Sr2lnkrtTuAsBldA.sp L nc om nl)
    (hplace : BldRZPlace I)
    (RR1 : BldMWR1Res (I.roG nE CLS) lam (bldRL_nl (I.roG nE CLS) U.tau (I.shape nE) (bldWM_Dt B H U hnc hη tm sz F).Q0d) TBr B H U Tl
      (bldWM_Dt B H U hnc hη tm sz F) hnc hη)
    (R : BldFinalResAtMW B H U S0 Tl (bldWM_Dt B H U hnc hη tm sz F) hnc hη tm lam TBr) :
    BldMWRes' B H U Tl (bldWM_Dt B H U hnc hη tm sz F) hnc hη :=
  let hksT : ∀ g < L.nb, (((bldWM_Dt B H U hnc hη tm sz F).ks g : ℕ) : ℤ) =
      (sr2lnkraPar L nc η 0 [] I.N I.es).getD (sr2lnkrmM L.nb + 32 + g) 0 := fun g hg => by
    show ((I.geo.ks g : ℕ) : ℤ) = _
    exact bldRB_hksT B H g hg
  let RO := R.toRO sz TF hset hF Des hAD GDes hNe rfl rfl hksT (fun i _ => rfl) (fun i _ => bldRD_hDm B H U hnc hη tm sz F i) rfl hplace RR1
  let hNth : bldWM_Nth L nc om η ≤ I.N := (le_max_left _ _).trans hN
  let EA : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), RTEInAt B H U (bldWM_Dt B H U hnc hη tm sz F) μ1 hm := fun μ1 hm =>
    (R.RemA μ1 hm).toEAMW R.Pin S0 hnc hη R.hd0
  let hTfin : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), RTTfin B H U (bldWM_Dt B H U hnc hη tm sz F) μ1 hm :=
    fun μ1 hm => R.Pin.toTfin μ1 hm
  let X : BldMWFin B H U hnc hη tm sz F :=
    { hdn := bldMW_hdn' RO, hpos := hpos, hNth := hNth, hAsp := hAsp, htmD := R.htmD, hd0 := R.hd0, RA := R.RA, EA := EA, hTfin := hTfin }
  let fin := X.toRT S0 hset hF
  { RO' := RO
    hpos := hpos
    hΛ := rfl
    hksT := fin.hksT
    hBud := rfl
    hNc := bldRA2_Nth_Nc hNth
    RA := fin.RA
    EA := EA
    hTfin := hTfin
    hcfgHb := rfl
    BC := bldRE3_BCP B H U Tl _ hnc hη hset hF hA S0 R.RE hKe ((le_max_right _ _).trans hN)
    hY1 := bldRE3_hY1P B H U Tl _ hnc hη R.RE
    TM := bldRE3_TM'P B H U Tl _ hnc hη hset hF hA S0 R.RE hKe ((le_max_right _ _).trans hN)
    habs := bldRE3_habsP B H U Tl _ hnc hη R.RE }




end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

namespace APSPResearch.Modular.SharedRows
namespace Sr2lnkrtTuAsBldA
open Sr2lnkrtTuAsASMCase





end Sr2lnkrtTuAsBldA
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
# BLDR1S a: the 43 program-placement / depth fields of `BldHBk2` DERIVED (`ModSr2LayNestedKindRamTuAsASMBldR1Sa`)

Agent BLDR1S, 2026-12-24. Backups `/tmp/asmBLDR1Sbak/`. New names only.
## TABLE
| item | statement | status |
|---|---|---|
| `Sr2lnkrtTuAsBldR1SProg` | the Bk2 fields `pR..iLog` (18 data), `hpR..hbody` (25 props incl. the 6 depth bounds `hDR hDV hDZ hDJ1 hDJ2 hDO <= D`) as a Type record (copied verbatim from `BldHBk2`) | def |
| `FTl OTl hFTn hOTn hFTg hOTg` | `WF/WO`, `WF_len/WO_len`, `WF_get/WO_get` (existing, `BldA`) | existing |
Inputs of `bldR1S_prog`: `H : I.Ok`, `Neu L nc om Ne <= I.N` (`neu_le`). Nothing residual.
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light

structure Sr2lnkrtTuAsBldR1SProg (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc) (P : Program) (D pB : ℕ)
    (h : Sr2lnkrtTuHv) (ex : ℕ → ℕ) (B0 : ℕ) (z : Sr2lnkrtTuSz) (FTl OTl : List ℕ) : Type where
  pR : ℕ
  fpR : ℕ
  qR : ℕ
  pV : ℕ
  fpV : ℕ
  qV : ℕ
  pZ : ℕ
  fpZ : ℕ
  qZ : ℕ
  pJ : ℕ
  q1 : ℕ
  q2 : ℕ
  pO : ℕ
  fpO : ℕ
  qO : ℕ
  iDiv : ℕ
  iPow : ℕ
  iLog : ℕ
  hpR : P[pR]? = some (sr2lake3sStBody fpR (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx h ex) h.O h.nT h.nI).length)
  hfpR : P[fpR]? = some (sr2lake3FillBody qR)
  hqR : P[qR]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
        (sr2lnkrtTuAsGLRclE (sr2lnkrtTuAsENB9Row (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc))))))
  hpV : P[pV]? = some (sr2lake3sStBody fpV (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx h ex) h.O h.nT h.nI).length)
  hfpV : P[fpV]? = some (sr2lake3FillBody qV)
  hqV : P[qV]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
        (sr2lnkrtTuChBVofE (sr2lnkrtTuAsENB9Row (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc))))))
  hdiv : P[iDiv]? = some srDivNatBody
  hpow : P[iPow]? = some paPow2Body
  hlog : P[iLog]? = some srLog2Body
  hDR : 3 + sr2lnkrexDep (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
        (sr2lnkrtTuAsGLRclE (sr2lnkrtTuAsENB9Row (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc))))) ≤ D
  hDV : 3 + sr2lnkrexDep (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
        (sr2lnkrtTuChBVofE (sr2lnkrtTuAsENB9Row (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc))))) ≤ D
  hpZ : P[pZ]? = some (sr2lake3sStBody fpZ 4)
  hfpZ : P[fpZ]? = some (sr2lake3FillBody qZ)
  hqZ : P[qZ]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (.c 0))
  hDZ : 3 + sr2lnkrexDep (.c 0) ≤ D
  hpJ : P[pJ]? = some (sr2lnkrtTuSvBody q1 q2)
  hq1 : P[q1]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog sr2lnkrtTuJiAdE)
  hq2 : P[q2]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog sr2lnkrtTuJiValE)
  hDJ1 : 3 + sr2lnkrexDep sr2lnkrtTuJiAdE ≤ D
  hDJ2 : 3 + sr2lnkrexDep sr2lnkrtTuJiValE ≤ D
  hpO : P[pO]? = some (sr2lake3sStBody fpO (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx h ex) (sr2lnkrtTuLayOJ B0 z) h.nT 1).length)
  hfpO : P[fpO]? = some (sr2lake3FillBody qO)
  hqO : P[qO]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk1)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
        (sr2lnkrtTuAsTPChBJofE (sr2lnkrtTuAsENDpIE (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkrtTuAsASMΛt L) FTl OTl sr2lnkrtTuLayK sr2lnkrtTuSlFR sr2lnkrtTuSlnT
          sr2lnkrtTuSlnF sr2lnkrtTuSlnB sr2lnkrtTuSlNB sr2lnkrtTuSlNO sr2lnkrtTuSlnW sr2lnkrtTuSlPA sr2lnkrtTuSlSL
          sr2lnkrtTuSlAO)))))
  hDO : 3 + sr2lnkrexDep (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk1)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
        (sr2lnkrtTuAsTPChBJofE (sr2lnkrtTuAsENDpIE (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkrtTuAsASMΛt L) FTl OTl sr2lnkrtTuLayK sr2lnkrtTuSlFR sr2lnkrtTuSlnT
          sr2lnkrtTuSlnF sr2lnkrtTuSlnB sr2lnkrtTuSlNB sr2lnkrtTuSlNO sr2lnkrtTuSlnW sr2lnkrtTuSlPA sr2lnkrtTuSlSL
          sr2lnkrtTuSlAO)))) ≤ D
  hbody : P[pB]? = some (sr2lnkrtTuAsTP14BBody pR pV pZ pJ pO)

namespace Sr2lnkrtTuAsBldA
noncomputable section
section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested} {hL : Sr2LaySpecOK S L} {nc : ℕ}
  {om : Sr2lnkxOm L nc} {m : ℕ} {η : ℚ}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)}
  (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hnc : 0 < nc) (hη : 0 < η) (Ce : ℝ) (Ke Ne : ℕ)

theorem bldR1S_prog (I : Sr2lnkrtTuAsASMCase (planB (QE := QE) (m := m) (η := η) hset hF hnc hη Ce Ke Ne))
    (H : I.Ok) (h : Sr2lnkrtTuHv) (ex : ℕ → ℕ) (B0 : ℕ) (z : Sr2lnkrtTuSz) :
    Nonempty (Sr2lnkrtTuAsBldR1SProg L nc om I.P I.RPGBnd (sr2lnkrtTuAsWP1pB I.hT) h ex B0 z (sr2lnkreWF L nc) (sr2lnkreWO L nc)) := by
  have hpre := helpers_prefix hset hF hnc hη Ce Ke Ne I H
  have pl := sr2lnkrtTuAsWP1_place hpre
  obtain ⟨hlog, hdiv, hpow, -, -, hP, -, hpB, -, -⟩ := pl
  have hNe : Neu L nc om Ne ≤ I.N := neu_le hset hF hnc hη Ce Ke Ne I H
  have hdep : ∀ sh ∈ sr2lnkrtTuAsHBShs (bx L nc om), ∀ e ∈ sr2lnkrtTuAsWP1dExprs sh, 3 + sr2lnkrexDep e ≤ I.RPGBnd :=
    fun sh hs e he => Sr2lnkrtTuAsASMCase.bldRPG_staticDepth I
      ((Neu_dep L nc om Ne (mem_static_bucket L nc om hs he)).trans hNe)
  have hb := bx_shapes (L := L) nc om
  rw [hb] at hdep
  simp only [List.mem_cons, forall_eq_or_imp, List.not_mem_nil, false_imp_iff, implies_true, and_true, sr2lnkrtTuAsWP1dExprs, List.mem_singleton, forall_eq, List.forall_mem_cons, List.forall_mem_nil] at hdep
  obtain ⟨d0, d1, d2, d3, d4⟩ := hdep
  have hl0 := sr2lnkrtTuAsTP14_loc_b (sp L nc om I.nl) I.hT hP 0 (by norm_num)
  have hl1 := sr2lnkrtTuAsTP14_loc_b (sp L nc om I.nl) I.hT hP 1 (by norm_num)
  have hl2 := sr2lnkrtTuAsTP14_loc_b (sp L nc om I.nl) I.hT hP 2 (by norm_num)
  have hl3 := sr2lnkrtTuAsTP14_loc_b (sp L nc om I.nl) I.hT hP 3 (by norm_num)
  have hl4 := sr2lnkrtTuAsTP14_loc_b (sp L nc om I.nl) I.hT hP 4 (by norm_num)
  have L0 := fun k hk' => hl0 k hk'
  refine ⟨{
    pR := I.hT + 62, fpR := I.hT + 62 + 1, qR := I.hT + 62 + 2,
    pV := I.hT + 65, fpV := I.hT + 65 + 1, qV := I.hT + 65 + 2,
    pZ := I.hT + 68, fpZ := I.hT + 68 + 1, qZ := I.hT + 68 + 2,
    pJ := I.hT + 71, q1 := I.hT + 71 + 1, q2 := I.hT + 71 + 2,
    pO := I.hT + 74, fpO := I.hT + 74 + 1, qO := I.hT + 74 + 2,
    iDiv := I.nl + 1, iPow := I.nl + 2, iLog := I.nl,
    hpR := ?_, hfpR := ?_, hqR := ?_, hpV := ?_, hfpV := ?_, hqV := ?_, hdiv := hdiv, hpow := hpow, hlog := hlog,
    hDR := ?_, hDV := ?_, hpZ := ?_, hfpZ := ?_, hqZ := ?_, hDZ := ?_, hpJ := ?_, hq1 := ?_, hq2 := ?_,
    hDJ1 := ?_, hDJ2 := ?_, hpO := ?_, hfpO := ?_, hqO := ?_, hDO := ?_, hbody := hpB }⟩
  · rw [sr2lnkrtTuHvL_len]; exact hl0 0 (by norm_num)
  · exact hl0 1 (by norm_num)
  · exact hl0 2 (by norm_num)
  · rw [sr2lnkrtTuHvL_len]; exact hl1 0 (by norm_num)
  · exact hl1 1 (by norm_num)
  · exact hl1 2 (by norm_num)
  · exact d0
  · exact d1
  · exact hl2 0 (by norm_num)
  · exact hl2 1 (by norm_num)
  · exact hl2 2 (by norm_num)
  · exact d2
  · exact hl3 0 (by norm_num)
  · exact hl3 1 (by norm_num)
  · exact hl3 2 (by norm_num)
  · exact d3.1
  · exact d3.2
  · rw [sr2lnkrtTuHvL_len]; exact hl4 0 (by norm_num)
  · exact hl4 1 (by norm_num)
  · exact hl4 2 (by norm_num)
  · exact d4

end
end
end Sr2lnkrtTuAsBldA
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
# BLDR1S b: `HL : BldRZHlRes` (9 atoms) shrunk to 2 (`ModSr2LayNestedKindRamTuAsASMBldR1Sb`)

Agent BLDR1S, 2026-12-24. Backups `/tmp/asmBLDR1Sbak/`.
## TABLE (atom of `BldRZHlRes` -> status in `bldR1S_hl`)
| atom | status |
|---|---|
| `lam` | CHOSEN `lam := EnLamOf Γ g.t Z` (so `hlam := rfl`) |
| `TL` | CHOSEN `TL := KT .. (200 + EdTtLT .. + 80 * ..)` (so `hTL := rfl`) |
| `Xhl` | CHOSEN `Xhl := (I.roG nE CLS).nTg` (so `hxX := le_refl`) |
| `hXW` | DERIVED from `hW` (`X <= StM <= 16 * StM`) |
| `hD` | DERIVED (`mem_static_lam`, `Neu_dep`, `neu_le`, `bldRPG_staticDepth`) |
| `hC`, `hW` | RESIDUAL (`BldR1SHl`) |
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light

theorem bldR1S_hin (B0 : ℕ) (z : Sr2lnkrtTuSz) (bv : ℕ → ℕ) :
    ∀ t ∈ Sr2lnkrtTuAsPrefill.inputs B0 z bv, B0 + sr2lnkrtTuLayK ≤ t.1 ∧ t.1 + t.2.1 ≤ sr2lnkrtTuChAE B0 z := by
  intro t ht
  simp only [Sr2lnkrtTuAsPrefill.inputs, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl <;> simp only <;>
  simp only [sr2lnkrtTuChAE, sr2lnkrtTuChAONES, sr2lnkrtTuChACJ, sr2lnkrtTuChACN, sr2lnkrtTuChACR,
    sr2lnkrtTuChAID, sr2lnkrtTuLayEnd, sr2lnkrtTuLayJOF, sr2lnkrtTuLayINV, sr2lnkrtTuLayVOF,
    sr2lnkrtTuLayRCL, sr2lnkrtTuLayMKX, sr2lnkrtTuLayMKT, sr2lnkrtTuLayNB, sr2lnkrtTuLayWB, sr2lnkrtTuLayDWE,
    sr2lnkrtTuLayCk1, sr2lnkrtTuLayCd, sr2lnkrtTuLayCl, sr2lnkrtTuLayCb, sr2lnkrtTuLayCk, sr2lnkrtTuLayCx,
    sr2lnkrtTuLayREP, sr2lnkrtTuLayOJ, sr2lnkrtTuLayON, sr2lnkrtTuLayOW, sr2lnkrtTuLayH, sr2lnkrtTuLayK]
  all_goals generalize z.nE * z.nW = a
  all_goals generalize z.nW * z.totW = b
  all_goals generalize z.nW * z.totN = c
  all_goals generalize z.nI * z.totW = d
  all_goals omega

namespace Sr2lnkrtTuAsASMCase
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {μ' : ℕ → ℤ} {CLS nE nT : ℕ} {Dt : Sr2lnkrtTuAsASMBldBData}

/-- The two residual atoms of the lam call (`hC` per `μ1`, the word bound at `X := nTg`). -/
structure BldR1SHl (I : Sr2lnkrtTuAsASMCase A) (μ' : ℕ → ℤ) (nE CLS : ℕ) (Dt : Sr2lnkrtTuAsASMBldBData) : Prop where
  hC : ∀ μ1, I.rpfMfr μ' μ1 → Sr2lnkrtTuCtx (sr2lnkrtTuAsASMΛt L) I.lim.word I.lim.space I.PB I.RPGBnd I.B0 I.liveEnd μ1 (I.roG nE CLS) Dt.ks Dt.dg Dt.Dm
  hW : ((16 * sr2lnkrtEdStM ((I.roG nE CLS).t * (sr2lnkrtTuAsASMΛt L).G * (I.roG nE CLS).Kc * 5) ((I.roG nE CLS).t * (sr2lnkrtTuAsASMΛt L).G * (I.roG nE CLS).Kc * 2) (I.roG nE CLS).Kc
      (sr2lnkrtTuAsASMΛt L).G (I.roG nE CLS).t (sr2lnkreFA L nc).wl.length (sr2lnkreFT L nc).wl.length (sr2lnkreWm L nc)
      ((sr2lnkreFA L nc).bs (sr2lnkrtTuAsASMΛt L) (I.roG nE CLS).t (I.roG nE CLS).Kc Dt.ks).prod ((sr2lnkreFT L nc).bs (sr2lnkrtTuAsASMΛt L) (I.roG nE CLS).t (I.roG nE CLS).Kc Dt.ks).prod (I.roG nE CLS).nTg : ℕ) : ℤ) ≤ I.lim.word



/-- The 4 residual atoms of `BldRLnRes` (`hID hCb hin` are derived). -/
structure BldR1SLn (I : Sr2lnkrtTuAsASMCase A) (nE CLS : ℕ) (U : I.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData) : Type where
  nb : ℕ
  G : Sr2lnkrtTuTLG I.lim (I.roG nE CLS) (I.shape nE) (I.dp + 1) I.PB I.RPGBnd I.B0 I.liveEnd I.Zfront
  hC : ∀ μ1, I.rpfMfr μ' μ1 → Sr2lnkrtTuCtx Dt.Λ I.lim.word I.lim.space I.PB I.RPGBnd I.B0 I.liveEnd μ1 (I.roG nE CLS) Dt.ks Dt.dg Dt.Dm
  N : Sr2lnkrtTuTLNl I.lim I.P (I.roG nE CLS) I.RPGBnd I.B0 I.liveEnd I.Zfront (sr2lnkrtTuAsNU1P I.hT 7)
    (Sr2lnkrtTuAsPrefill.labelA (I.roG nE CLS)) nb ((I.roG nE CLS).ex 4) (I.roG nE CLS).Cb (I.shape nE).nT
    sr2lnkrtTuSlCb (sr2lnkrtTuSlEx 4) ((Dt.Q0d).bv (bldRL_qf0 U.tau (I.shape nE)))

def BldR1SLn.toLn {U : I.EdgeData μ' CLS nE nT} (R : BldR1SLn I nE CLS U Dt) : BldRLnRes I nE CLS U Dt :=
  { nb := R.nb, G := R.G, hC := R.hC, N := R.N, hID := rfl, hCb := rfl,
    hin := bldR1S_hin I.B0 (I.shape nE) _ }

theorem bldR1S_hXW_aux (g : Sr2lnkrtTuHv) (ks : ℕ → ℕ) : g.nTg ≤ 16 * sr2lnkrtEdStM (g.t * (sr2lnkrtTuAsASMΛt L).G * g.Kc * 5) (g.t * (sr2lnkrtTuAsASMΛt L).G * g.Kc * 2) g.Kc
      (sr2lnkrtTuAsASMΛt L).G g.t (sr2lnkreFA L nc).wl.length (sr2lnkreFT L nc).wl.length (sr2lnkreWm L nc)
      ((sr2lnkreFA L nc).bs (sr2lnkrtTuAsASMΛt L) g.t g.Kc ks).prod ((sr2lnkreFT L nc).bs (sr2lnkrtTuAsASMΛt L) g.t g.Kc ks).prod g.nTg := by
  unfold sr2lnkrtEdStM; omega

theorem BldR1SHl.toHl (R : BldR1SHl (L := L) (nc := nc) I μ' nE CLS Dt)
    (hks0 : Dt.ks = I.geo.ks)
    (hD : 3 + sr2lnkrexDep (Sr2lnkrtTuAsPrefill.lamE L nc) ≤ I.RPGBnd) :
    BldRZHlRes (hk := hk) (hL := hL) (om := om) (η := η) I μ' nE CLS Dt
      (fun i => sr2lnkrtEdEnLamOf (sr2lnkreΓ hk hL nc om η I.N I.es) (I.roG nE CLS).t (sr2lnkreZ hk hL nc om η I.N I.es) i)
      (I.roG nE CLS).nTg
      (sr2lnkrtTuKT (sr2lnkrtTuHvL (I.roG nE CLS) 0 0 0).length (I.roG nE CLS).nTg
        (200 + sr2lnkrtEdTtLT ((I.roG nE CLS).t * (sr2lnkrtTuAsASMΛt L).G * (I.roG nE CLS).Kc * 5) ((I.roG nE CLS).t * (sr2lnkrtTuAsASMΛt L).G * (I.roG nE CLS).Kc * 2)
          (sr2lnkreFA L nc).wl.length (sr2lnkreFT L nc).wl.length (sr2lnkreWm L nc) (I.roG nE CLS).nTg
          ((sr2lnkreFA L nc).bs (sr2lnkrtTuAsASMΛt L) (I.roG nE CLS).t (I.roG nE CLS).Kc Dt.ks).prod ((sr2lnkreFT L nc).bs (sr2lnkrtTuAsASMΛt L) (I.roG nE CLS).t (I.roG nE CLS).Kc Dt.ks).prod +
          80 * (sr2lnkrtTuHvL (I.roG nE CLS) 0 0 0).length)) where
  hC := R.hC
  hKc := rfl
  hks := hks0
  hlam := rfl
  hxX := le_refl _
  hXW := le_trans (Int.ofNat_le.2 (bldR1S_hXW_aux (I.roG nE CLS) Dt.ks)) R.hW
  hW := R.hW
  hD := hD
  hTL := rfl

end
end Sr2lnkrtTuAsASMCase


namespace Sr2lnkrtTuAsBldA
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested} {hL : Sr2LaySpecOK S L} {nc : ℕ}
  {om : Sr2lnkxOm L nc} {m : ℕ} {η : ℚ}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)}
  (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hnc : 0 < nc) (hη : 0 < η) (Ce : ℝ) (Ke Ne : ℕ)

/-- `hD` of the lam call (and of every static expression) at `D := RPGBnd`. -/
theorem bldR1S_hD (I : Sr2lnkrtTuAsASMCase (planB (QE := QE) (m := m) (η := η) hset hF hnc hη Ce Ke Ne)) (H : I.Ok) :
    3 + sr2lnkrexDep (Sr2lnkrtTuAsPrefill.lamE L nc) ≤ I.RPGBnd :=
  Sr2lnkrtTuAsASMCase.bldRPG_staticDepth I
    ((Neu_dep L nc om Ne (mem_static_lam L nc om)).trans (neu_le hset hF hnc hη Ce Ke Ne I H))

end
end Sr2lnkrtTuAsBldA
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDR1S c: `BldFinalResAtMX` / `BldFinalResMX` (MW record with `HL`->`BldR1SHl`, `LN`->`BldR1SLn`, `lam TL Xhl` chosen)

Agent BLDR1S, 2026-12-24. Backups `/tmp/asmBLDR1Sbak/`.
## TABLE
| item | change vs `BldFinalResAtMW` |
|---|---|
| `bldR1S_lam`, `bldR1S_TL` | the chosen `lam` (`EnLamOf Gamma ..`) and `TL` (`KT .. (200 + EdTtLT ..)` at `X := nTg`) |
| `BldFinalResAtMX` | param `lam` replaced by `nb` (chosen BEFORE `F`); `LN : BldR1SLn` (4 atoms: `nb G hC N`) with `hnb : LN.nb = nb`; `Xhl TL` removed; `HL : BldR1SHl` (2 atoms `hC hW`); `ht` is a field over `bldR1S_TL` and the parameter `nb` (satisfiable: `bldMW_pins_fix2'` with `T0 <= Dt.Tb`) |
| `BldFinalResAtMX.toAt` | `BldFinalResAtMW .. (bldR1S_lam I) TBr` (hyps: `hD` (`bldR1S_hD`), `hks0 : Dt.ks = I.geo.ks`) |
| `BldFinalResAtMX.toRO / .toRI` | the MW converters, via `toAt` |
| `bldMW_pins_fix2'` | `bldMW_pins_fix2` plus `T0 <= Dt.Tb` (choose `F0.Tb := T0`) |
| `BldFinalResMX`, `sr2_final_buildKe2MX`, `sr2_final_positiveMX` | final residual (exists order `nb TBr tm sz F RR1`), `Ke >= 2` half, Hom |
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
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

/-- The chosen `lam`. -/
def bldR1S_lam (I : Sr2lnkrtTuAsASMCase A) (nE CLS : ℕ) : ℕ → ℕ :=
  fun i => sr2lnkrtEdEnLamOf (sr2lnkreΓ hk hL nc om η I.N I.es) (I.roG nE CLS).t (sr2lnkreZ hk hL nc om η I.N I.es) i

/-- The chosen `TL` (at `X := nTg`). -/
def bldR1S_TL (I : Sr2lnkrtTuAsASMCase A) (nE : ℕ) (Dt : Sr2lnkrtTuAsASMBldBData) (CLS : ℕ) : ℕ :=
  sr2lnkrtTuKT (sr2lnkrtTuHvL (I.roG nE CLS) 0 0 0).length (I.roG nE CLS).nTg
    (200 + sr2lnkrtEdTtLT ((I.roG nE CLS).t * (sr2lnkrtTuAsASMΛt L).G * (I.roG nE CLS).Kc * 5) ((I.roG nE CLS).t * (sr2lnkrtTuAsASMΛt L).G * (I.roG nE CLS).Kc * 2)
      (sr2lnkreFA L nc).wl.length (sr2lnkreFT L nc).wl.length (sr2lnkreWm L nc) (I.roG nE CLS).nTg
      ((sr2lnkreFA L nc).bs (sr2lnkrtTuAsASMΛt L) (I.roG nE CLS).t (I.roG nE CLS).Kc Dt.ks).prod ((sr2lnkreFT L nc).bs (sr2lnkrtTuAsASMΛt L) (I.roG nE CLS).t (I.roG nE CLS).Kc Dt.ks).prod +
      80 * (sr2lnkrtTuHvL (I.roG nE CLS) 0 0 0).length)

structure BldFinalResAtMX (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (S0 : BldBStart I r μ' CLS nE nT) (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (nb : ℕ) (TBr : ℕ) : Type where
  hex : ∀ i < 64, ((sr2lnkrtTuAsTP13Ex0 (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1)) i : ℕ) : ℤ) ≤ I.lim.word
  LN : BldR1SLn I nE CLS U Dt
  hnb : LN.nb = nb
  Rg : BldRP2GRes (sr2lnkrtTuAsWP1pB I.hT) B H U Tl Dt hnc hη
  Wn : ℕ
  X : BldRP2XRes (sr2lnkrtTuAsWP1pB I.hT) B H U S0 Tl Dt hnc hη Wn
  des : BldRKDes L nc Dt.Λ (A.sp I.nl).fx
  tt : BldRKTimes I Dt.Λ Dt.ks Dt.Q0d
  hwbE : (A.sp I.nl).fx.wb = sr2lnkrtTuWb6Body sr2lnkrtTuLayK Wn (sr2lnkrtTuAsWP5d_eT X.hb.Rc.sg Dt.Λ)
      (sr2lnkrtTuAsWP5d_eE X.hb.Rc.sg Dt.Λ) (sr2lnkrtTuAsWP5d_eP X.hb.Rc.sg Dt.Λ)
  hnbE : (A.sp I.nl).fx.nb = sr2lnkrtTuNb6Body sr2lnkrtTuLayK Wn (sr2lnkrtTuAsWP5d_eT X.hb.Rc.sg Dt.Λ)
      (sr2lnkrtTuAsWP5d_eE X.hb.Rc.sg Dt.Λ) (sr2lnkrtTuAsWP5d_eP X.hb.Rc.sg Dt.Λ)
      (sr2lnkrtTuNxRlB X.hb.Rc.wr0 X.hb.Rc.wr1 X.hb.Rc.wr2 Dt.Λ X.hb.Rc.sg.sig_WnT)
  htmT : ∀ qf κ g, tm.mkT qf κ g = sr2lnktMk I.split I.steps κ g
  hd0 : Dt.done0 = I.roDoneP B H U Dt
  hdIB' : Dt.doneIB = I.roDoneIBP B H U Dt (bldRL_nl (I.roG nE CLS) U.tau (I.shape nE) Dt.Q0d)
  IB : Sr2lnkrtTuAsASMBldIIb I.lim I.P I.dp I.PB I.RPGBnd I.B0 I.liveEnd (I.shape nE) (sr2lnkrtTuAsWP1pIB I.hT)
    (I.fullQ nE).ibA (sr2lnkrtTuChACR I.B0 (I.shape nE)) (I.fullQ nE).nlA nT Dt.Q0d.cr (bldRL_nl (I.roG nE CLS) U.tau (I.shape nE) Dt.Q0d) Dt.doneIB (I.fullU nE).FiIB
  HL : BldR1SHl I μ' nE CLS Dt
  ht : 240 + bldR1S_TL I nE Dt CLS + (sr2lnkrtTuKT sr2lnkrtTuLayK (I.roG nE CLS).nT (sr2lnkrtTuBqT sr2lnkrtTuLayK nb (I.roG nE CLS).nT 200)) + TBr ≤ Dt.Tb
  RA : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), BldMWAtI B H U Dt μ1 hm
  RemA : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), BldEA2Rem B H U Dt μ1 hm
  Pin : BldEA2Pin B H U Dt
  htmD : tm.dweV (sr2lnkrtTuAsASMBldI_qfc U.tau (I.shape nE).nE (I.shape nE).nT) = fun idx =>
    sr2lnkrtTuAsTQwe I.split I.steps (I.split.fp I.steps I.φ) (I.fam.pv I.π) U.lst (idx / (3 * I.split.nBlk I.steps))
      (idx % (3 * I.split.nBlk I.steps))
  RE : BldRE3AtP B H U Tl Dt hnc hη




def BldFinalResAtMX.toAt {B : I.Loaded r μ' CLS nE nT} {H : I.Ok} {U : I.EdgeData μ' CLS nE nT}
    {S0 : BldBStart I r μ' CLS nE nT} {Tl : Sr2lnkrtTuAsASMBldBTail D Ne'} {Dt : Sr2lnkrtTuAsASMBldBData} {hnc : 0 < nc} {hη : 0 < η}
    {tm : Sr2lnkrtTuAsASMBldHTimes} {nb TBr : ℕ}
    (R : BldFinalResAtMX B H U S0 Tl Dt hnc hη tm nb TBr)
    (hD : 3 + sr2lnkrexDep (Sr2lnkrtTuAsPrefill.lamE L nc) ≤ I.RPGBnd) (hks0 : Dt.ks = I.geo.ks) :
    BldFinalResAtMW B H U S0 Tl Dt hnc hη tm (bldR1S_lam (hk := hk) (hL := hL) (om := om) (η := η) I nE CLS) TBr :=
  { hex := R.hex, LN := R.LN.toLn, Rg := R.Rg, Wn := R.Wn, X := R.X, des := R.des, tt := R.tt,
    hwbE := R.hwbE, hnbE := R.hnbE, htmT := R.htmT, hd0 := R.hd0, hdIB' := R.hdIB', IB := R.IB,
    TL := bldR1S_TL I nE Dt CLS, Xhl := (I.roG nE CLS).nTg,
    HL := R.HL.toHl (hk := hk) (hL := hL) (om := om) (η := η) hks0 hD,
    ht := by have h := R.ht; rw [← R.hnb] at h; exact h,
    RA := R.RA, RemA := R.RemA, Pin := R.Pin, htmD := R.htmD, RE := R.RE }


end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDR1S d: `BldFinalResMX`, `sr2_final_buildKe2MX`, `sr2_final_positiveMX`

Agent BLDR1S, 2026-12-24. TABLE: see `BldR1Sc` (copy of `BldMWg` final theorems at `BldFinalResAtMX`; `lam` is `bldR1S_lam`, `nb TBr` are chosen before `tm sz F`).
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
namespace Sr2lnkrtTuAsBldA
open Sr2lnkrtTuAsASMCase
open Light

/-- **The final residual hypothesis** (MW-primed). -/
def BldFinalResMX : Prop :=
  ∀ {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) {m : ℕ} (_har : Sr2Arity S m) (hF : Sr2StepFBound S)
    (_hlam : Sr2LamImpl S L m) (_hbd : Sr2DomBd S) (nc : ℕ) (hnc : 0 < nc)
    (om : Sr2lnkxOm L nc) (_hom : Sr2lnkxOmOK L nc om)
    (QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om))
    (η : ℚ) (hη : 0 < η) (_he : η ≤ sr2lnkEmax L) (Ce : ℝ) (Ke Ne : ℕ),
    max (bldWM_Nth L nc om η) (bldRZ_NthKe L nc om η) ≤ Ne → 2 ≤ Ke →
    0 ≤ Ce → (∀ N es, Ne ≤ N → S.dom (es.map (srExchRate N)) →
      (QE.T η N es : ℝ) ≤ sr2lcPow Ce Ke N (sr2lnkraE S L η N es)) →
    ∀ (I : Sr2lnkrtTuAsASMCase (planB (QE := QE) (m := m) (η := η) hset hF hnc hη Ce Ke Ne)) (H : I.Ok)
      (r : ℤ) (μ' : ℕ → ℤ) (CLS nE nT : ℕ) (B : I.Loaded r μ' CLS nE nT)
      (S0 : BldBStart I r μ' CLS nE nT) (TF : BldBTailFacts I (tlC L nc om Ne) r μ' CLS nE nT), 0 < nE →
      ∃ (nb TBr : ℕ) (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData)
        (RR1 : BldMWR1Res (I.roG nE CLS) (bldR1S_lam (hk := hk) (hL := hL) (om := om) (η := η) I nE CLS) (bldRL_nl (I.roG nE CLS) S0.U.tau (I.shape nE) (bldWM_Dt B H S0.U hnc hη tm sz F).Q0d) TBr B H S0.U
          (tlC L nc om Ne) (bldWM_Dt B H S0.U hnc hη tm sz F) hnc hη),
        Nonempty (BldFinalResAtMX B H S0.U S0 (tlC L nc om Ne) (bldWM_Dt B H S0.U hnc hη tm sz F) hnc hη tm nb TBr)


/-- The `Ke >= 2` half of the build, from `BldFinalRes''`. -/
theorem sr2_final_buildKe2MX (R : BldFinalResMX) : BuildKe (2 ≤ ·) := by
  intro S L hk hL hset m har hF hlam hbd nc hnc om hom QE η hη he Ce Ke Ne hKe hCe hTed
  have hTed2 : ∀ N es, max Ne (max (bldWM_Nth L nc om η) (bldRZ_NthKe L nc om η)) ≤ N → S.dom (es.map (srExchRate N)) →
      (QE.T η N es : ℝ) ≤ sr2lcPow Ce Ke N (sr2lnkraE S L η N es) :=
    fun N es h hd => hTed N es ((le_max_left _ _).trans h) hd
  refine ⟨design L nc om, Neu L nc om (max Ne (max (bldWM_Nth L nc om η) (bldRZ_NthKe L nc om η))),
    (le_max_left _ _).trans (Neu_ge L nc om _), ?_⟩
  intro I H r μ' CLS nE nT B hpos
  have hN : Neu L nc om (max Ne (max (bldWM_Nth L nc om η) (bldRZ_NthKe L nc om η))) ≤ I.N :=
    neu_le hset hF hnc hη Ce Ke (max Ne (max (bldWM_Nth L nc om η) (bldRZ_NthKe L nc om η))) I H
  have hNth : max (bldWM_Nth L nc om η) (bldRZ_NthKe L nc om η) ≤ I.N :=
    (le_max_right _ _).trans ((Neu_ge L nc om _).trans hN)
  have hlk := helpers_lookup hset hF hnc hη Ce Ke (max Ne (max (bldWM_Nth L nc om η) (bldRZ_NthKe L nc om η))) I H
  have hlk2 := H.lookups
  have hplace : BldRZPlace I :=
    ⟨hlk.2.2.2, (sr2lnkrtTuAsWP1_place (Sr2lnkrtTuAsPrefill.prefix_at H.hin)).2.2.2.2.2.2.2.1,
      hlk.1, hlk.2.1, hlk.2.2.1, hlk2.1, hlk2.2.1, hlk2.2.2.1⟩
  obtain ⟨S0⟩ := bldB_start H B hpos hset har hF hnc hom hη he (desC L nc om _).hthr
  obtain ⟨TF⟩ := bldB_tailFacts (tlC L nc om _) H B S0.U S0.tight hset hF hnc hη hN
  obtain ⟨nb, TBr, tm, sz, F, RR1, ⟨X⟩⟩ := R hk hL hset har hF hlam hbd nc hnc om hom QE η hη he Ce Ke
    (max Ne (max (bldWM_Nth L nc om η) (bldRZ_NthKe L nc om η))) (le_max_right _ _) hKe hCe hTed2
    I H r μ' CLS nE nT B S0 TF hpos
  have hA := design_good (m := m) hset hF hnc hη Ce Ke (max Ne (max (bldWM_Nth L nc om η) (bldRZ_NthKe L nc om η))) hCe hTed2
  obtain ⟨sy, h1, h2, h3, h4⟩ := bldMW_sy' B H S0.U (tlC L nc om _) (bldWM_Dt B H S0.U hnc hη tm sz F) hnc hη har S0 TF hset hF
    (neu_addr hset hF hnc hη Ce Ke _ I H)
    ((X.toAt (bldR1S_hD hset hF hnc hη Ce Ke _ I H) rfl).toRI hpos TF hset hF hA hKe hNth (desC L nc om _) (fun _ => rfl) (bldRZ_gdes L nc om) hN (fun _ => rfl) hplace RR1)
  exact Sr2lnkrtTuAsASMCase.positive_of_cpyI sy h1 h2 h3 h4





end Sr2lnkrtTuAsBldA
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDR1S e: `BldMWR1Res.b` shrunk (`ModSr2LayNestedKindRamTuAsASMBldR1Se`)

Agent BLDR1S, 2026-12-24. Backups `/tmp/asmBLDR1Sbak/`.
## TABLE (fields of `BldHBk2` per `(mu1, mu2)`)
| field(s) | status in `BldR1SRes.toMW` |
|---|---|
| `pR..iLog` (18), `hpR..hbody` (25 incl. 6 depth bounds) | DERIVED (`bldR1S_prog`, argument `Pg`) |
| `FTl OTl hFTn hOTn hFTg hOTg` | DERIVED (`FTl := WF`, `OTl := WO`, `WF_len WO_len WF_get WO_get`) |
| `lamx` | `:= lam` (parameter of `BldR1SBk`) |
| `dg` | `:= pdg` (the decoder `Dt.dg`; parameter of `BldR1SBk`) |
| `hLmu` | DERIVED (`bldRM_tags_holds`, `hp.ext`, `liveEnd_le`; input `hte : ChAE + nTg <= liveEnd`) |
| `hN C B A hPV1 hnP T1 hLamT hT1Z hexS hLS hLK hmkTq hpool0 hT Tf hsub hf` (18) | RESIDUAL: fields of `BldR1SBk` |
`Tf/hsub/hf` stay residual: with `doneIB = roDoneP = roDone ++ NU1Tabs`, `hsub` needs the `done0` tables and the `REP` table in `Tf` (or in `S2B4Tabs`); `Tf := NU1Tabs ++ [labels]` does not cover them.
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light

structure Sr2lnkrtTuAsBldR1SBk (W : ℤ) (S : ℕ) (Zb : ℕ) (Ds : List Sr2lnkrexE) (lim : Limits) (P : Program) (d : ℕ) (pB : ℕ) (PB : ℕ) (D : ℕ) (B0 : ℕ) (E : ℕ) (z : Sr2lnkrtTuSz) (P0 : ℕ) (t : ℕ) (Kc : ℕ) (FR : ℕ) (nF : ℕ) (nB : ℕ) (PV : ℕ) (PA : ℕ) (SL : ℕ) (AO : ℕ) (nPv : ℕ) (EDGE : ℕ) (POOL : ℕ) (numR : ℕ) (numJ : ℕ) (nP : ℕ) (ex : ℕ → ℕ) (tau : ℕ → ℕ) (Q : Sr2lnkrtTuAsTLFDat) (hb : ℕ) (Tb : ℕ) (μ1 μ2 : ℕ → ℤ) (S0 : Sr2NodeSpec) (L : Sr2LaySpec) (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L) (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (N : ℕ) (es : List ℕ) (hnc : 0 < nc) (hη : 0 ≤ η) (numI : ℕ) (w : ℕ) (inst : SrListInst numR numI numJ w) (h : Sr2lnkrtTuHv) (totW : ℕ) (totN : ℕ) (totJ : ℕ) (nb : ℕ) (nbO : ℕ) (doneIB : List Sr2lnkrtTuChATab) (π : Fin numJ → Fin nPv) (F : Sr2lcFrame numR numJ nPv) (lst : List (Sr2lcEdge numR numJ nPv)) (φ : Fin (sr2lnkdNd L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es) → Fin (sr2lnkdRadOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es)) (nE : ℕ) (nI : ℕ) (lamx : ℕ → ℕ) (dg : ℕ → ℕ) (FTl OTl : List ℕ) : Type where
  hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N
  C : Sr2lnkrtTuCtx (sr2lnkrtTuAsASMΛt L) lim.word lim.space PB D B0 E μ1 h (sr2lnkreΓ hk hL nc om η N es).ks dg (sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := N) (es := es))
  B : Sr2lnkrtTuBNum W S Zb (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkreFA L nc) h (sr2lnkreΓ hk hL nc om η N es).ks (sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkrtTuAsTSWm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) FTl OTl totW totN totJ numJ nP nPv
  A : Sr2lnkrtTuAsB4At (N ^ sr2lnkrtTuAsTSK L nc om η) (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkreFA L nc) h (sr2lnkreΓ hk hL nc om η N es).ks (sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkrtTuAsTSWm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) FTl OTl totW totN totJ numJ nP nPv
  hPV1 : 1 ≤ h.PV
  hnP : 1 ≤ nP
  T1 : ℕ
  hLamT : ∀ i, lamx i ≤ T1
  hT1Z : T1 ≤ Zb
  hexS : ∀ i < 64, ex i ≤ S
  hLS : ex 37 + h.nTg ≤ lim.space
  hLK : Sr2lnkrtTuKeep PB D (sr2lnkrtTuLayRCL B0 z) (h.nI * sr2lnkrtTuXpV Q.cr (fun _ => 1) h.nT) B0 sr2lnkrtTuLayK (ex 37) h.nTg
  hmkTq : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → ∀ i < h.nF * h.nI, sr2lnkrtTuChB8Fl h.nI (Q.mkT qf) i ≤ T1
  hpool0 : ∀ j < numJ, μ1 (POOL + j) = (sr2lnkrtTuJiPv π j : ℤ) ∧ POOL + j < PB ∧
      (POOL + j < B0 ∨ E ≤ POOL + j)
  hT : ((sr2lake3sStArgs (sr2lnkrtTuLayRCL B0 z) (h.nI * (sr2lnkrtTuXpV Q.cr fun _ => 1) h.nT) B0 PB (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx h ex) h.O h.nT h.nI)).length + 2 +
        sr2lnkrtTuAsENGTR (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) h (sr2lnkreΓ hk hL nc om η N es).ks (sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkreTbR L nc) (sr2lnkrtTuAsTSWm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkreWm L nc) (sr2lnkreWm L nc) nb Zb (sr2lnkrtTuXpV Q.cr fun _ => 1) +
      ((sr2lake3sStArgs (sr2lnkrtTuLayVOF B0 z) (h.nI * (sr2lnkrtTuXpV Q.cr fun _ => 1) h.nT) B0 PB (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx h ex) h.O h.nT h.nI)).length + 2 +
        sr2lnkrtTuAsENBFrTV (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) h (sr2lnkreΓ hk hL nc om η N es).ks (sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkreTbR L nc) (sr2lnkrtTuAsTSWm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkreWm L nc) (sr2lnkreWm L nc) nb Zb (sr2lnkrtTuXpV Q.cr fun _ => 1) +
      ((sr2lake3sStArgs (sr2lnkrtTuLayINV B0 z) ((numJ / nP + 1) * nPv) B0 PB [POOL, numJ, nP, nPv]).length + 2 +
        sr2lnkrtTuChBInvZT ((numJ / nP + 1) * nPv) +
      (([(sr2lnkrtTuLayINV B0 z : ℤ), (numJ : ℤ), (B0 : ℤ), (PB : ℤ)] : List ℤ).length + 2 +
        sr2lnkrtTuXsT numJ (sr2lnkrtTuJiAdT numJ nP) +
      ((sr2lake3sStArgs (sr2lnkrtTuLayJOF B0 z) (1 * (sr2lnkrtTuXpV Q.cj fun _ => 1) h.nT) B0 PB (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx h ex) (sr2lnkrtTuLayOJ B0 z) h.nT 1)).length
        + 2 + sr2lnkrtTuAsENBFrTO (sr2lnkrtTuAsASMΛt L) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) FTl OTl h (sr2lnkreΓ hk hL nc om η N es).ks (sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkreTbR L nc) (sr2lnkrtTuAsTSWm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) nbO Zb (sr2lnkrtTuXpV Q.cj fun _ => 1) + 2))))) ≤ Tb
  Tf : List Sr2lnkrtTuChATab
  hsub : ∀ qf : ℕ → ℕ, ∀ t ∈ doneIB, t ∈ Tf ∨ t ∈ sr2lnkrtTuAsASMS2B4Tabs B0 z h (sr2lnkrtTuXpV Q.cr fun _ => 1) (sr2lnkrtTuXpV Q.cj fun _ => 1) (sr2lnkrtTuAsGL4RclV (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) h (sr2lnkreΓ hk hL nc om η N es).ks dg (Q.mkT qf) (Q.mkX qf) (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf) (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf) (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) (fun τ ρ β k => sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ) τ ρ (3 * β + k)) (fun τ => 2 ^ (sr2lnktRS (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.2.1).card) (sr2lnkrtTuXpV Q.cr fun _ => 1) lamx) (sr2lnkrtTuChBFrVofV (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) h (sr2lnkreΓ hk hL nc om η N es).ks dg (Q.mkX qf) (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf) (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf) (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) (fun τ ρ β k => sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ) τ ρ (3 * β + k)) (fun τ => 2 ^ (sr2lnktRS (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.2.1).card) (sr2lnkrtTuXpV Q.cr fun _ => 1)) (sr2lnkrtTuChBFrInv π nP) (sr2lnkrtTuChBFrJofV (sr2lnkrtTuChBFrInv π nP) (sr2lnkrtTuAsASMΛt L) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) FTl OTl h (sr2lnkreΓ hk hL nc om η N es).ks dg (sr2lnkrtTuAsTLBLv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) (sr2lnkrtTuAsTLBK1 (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) (fun τ ρ β k => sr2lnkrtTuAsTLDnr (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ) τ ρ (3 * β + k)))
  hf : ∀ (μ3 : ℕ → ℤ), (∃ qf : ℕ → ℕ, (∀ τ < z.nT, qf τ < z.nE ∧ tau (qf τ) = τ) ∧ (∀ τ, z.nT ≤ τ → qf τ = 0) ∧ Sr2lnkrtTuChBPost PB D B0 E μ1 μ3 h z (sr2lnkrtTuXpV Q.cr fun _ => 1) (sr2lnkrtTuXpV Q.cn fun _ => 1) (sr2lnkrtTuXpV Q.cj fun _ => 1) qf (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf) (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf) (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) (sr2lnkrtTuAsTLBLv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) (fun τ => sr2lnkrtTuLayDWE B0 z + qf τ * z.nW) (sr2lnkrtTuAsTLBK1 (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) (Q.mkT qf) (Q.mkX qf) (fun τ ρ β k => sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ) τ ρ (3 * β + k)) (fun τ ρ β k => sr2lnkrtTuAsTLDnr (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ) τ ρ (3 * β + k)) Q.cr Q.cn Q.cj
        (sr2lnkrtTuAsGL4RclV (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) h (sr2lnkreΓ hk hL nc om η N es).ks dg (Q.mkT qf) (Q.mkX qf) (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf) (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf) (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) (fun τ ρ β k => sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ) τ ρ (3 * β + k)) (fun τ => 2 ^ (sr2lnktRS (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.2.1).card) (sr2lnkrtTuXpV Q.cr fun _ => 1) lamx)
        (sr2lnkrtTuChBFrVofV (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) h (sr2lnkreΓ hk hL nc om η N es).ks dg (Q.mkX qf) (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf) (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf) (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) (fun τ ρ β k => sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ) τ ρ (3 * β + k)) (fun τ => 2 ^ (sr2lnktRS (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.2.1).card) (sr2lnkrtTuXpV Q.cr fun _ => 1))
        (sr2lnkrtTuChBFrInv π nP)
        (sr2lnkrtTuChBFrJofV (sr2lnkrtTuChBFrInv π nP) (sr2lnkrtTuAsASMΛt L) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) FTl OTl h (sr2lnkreΓ hk hL nc om η N es).ks dg (sr2lnkrtTuAsTLBLv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) (sr2lnkrtTuAsTLBK1 (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) (fun τ ρ β k => sr2lnkrtTuAsTLDnr (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ) τ ρ (3 * β + k))) ∧ sr2lnkrtTuAsASMCFr PB B0 z μ2 μ3 ∧ (∀ τ < h.nT, μ2 (h.REP + τ) = (qf τ : ℤ))) → Sr2lnkrtTuChACHolds μ3 Tf


structure Sr2lnkrtTuAsASMBldR1SRes (g : Sr2lnkrtTuHv) (lam nl : ℕ → ℕ) {W : ℤ} {S Zb : ℕ} {Ds : List Sr2lnkrexE} (lim : Limits) (P' : Program) (d pB PB D B0 E : ℕ) (z : Sr2lnkrtTuSz) (P t Kc FR nF nB PV PA EDG POOL numJ nP N nE CLS nTg pO : ℕ) (tau : ℕ → ℕ) (Q0 : Sr2lnkrtTuAsTLFDat) (hb : ℕ) (μ : ℕ → ℤ) (Scr Dpv : ℕ) (q : Sr2lnkrtTuAsTDQTIn) (u : Sr2lnkrtTuAsTDQUIn) (doneIB done0 : List Sr2lnkrtTuChATab) (nT pIB Tfr Tb Tib CRa : ℕ) (S0 : Sr2NodeSpec) (L : Sr2LaySpec) (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L) (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (Nr : ℕ) (es : List ℕ) (hnc : 0 < nc) (hη : 0 ≤ η) (numI w : ℕ) (inst : SrListInst q.numR numI numJ w) (pπ : Fin numJ → Fin PA) (pF : Sr2lcFrame q.numR numJ PA) (plst : List (Sr2lcEdge q.numR numJ PA)) (pφ : Fin (sr2lnkdNd L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η Nr es) → Fin (sr2lnkdRadOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η Nr es)) (pnE : ℕ) (pnI : ℕ) (psp : Sr2lnkrtTuAsHSpec) (pΛ : Sr2lnkrexrL) (pks : ℕ → ℕ) (pdg : ℕ → ℕ) (pDm : ℕ) : Type where
  fr : ∀ μ1, (bldRM_Mfr' μ Scr Dpv PB P (sr2lnkrmNp L.nb 0) B0 z E g lam nl) μ1 → Sr2lnkrtTuAsASMBldHFr2 W S Zb Ds lim P' d pB PB D B0 (sr2lnkrtTuChAE B0 z) z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR numJ nP (sr2lnkrtTuAsTP13ExB N nE EDG CLS (nTg / nF) nP pO (sr2lnkrtTuChAE B0 z)) tau Q0 hb μ1 Tfr psp pΛ pks pdg pDm
  b : ∀ μ1 μ2, (bldRM_Mfr' μ Scr Dpv PB P (sr2lnkrmNp L.nb 0) B0 z E g lam nl) μ1 → sr2lnkrtTuAsASMR1Post PB D B0 (sr2lnkrtTuChAE B0 z) z (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR) tau Q0 μ1 μ2 → Sr2lnkrtTuAsBldR1SBk W S Zb Ds lim P' d pB PB D B0 (sr2lnkrtTuChAE B0 z) z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR numJ nP (sr2lnkrtTuAsTP13ExB N nE EDG CLS (nTg / nF) nP pO (sr2lnkrtTuChAE B0 z)) tau Q0 hb Tb μ1 μ2 S0 L hk hL nc om η Nr es hnc hη numI w inst (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR) z.totW z.totN z.totJ ((sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR).nI * z.totW + (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR).nI) (z.totJ + 1) doneIB pπ pF plst pφ pnE pnI lam pdg (sr2lnkreWF L nc) (sr2lnkreWO L nc)


namespace Sr2lnkrtTuAsASMCase
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}
  {D : Sr2lnkrtTuAsASMDesign} {Ne' : ℕ}




/-- `hte` of `toMW` from the label placement `later` (`bldRO_ha'`). -/
theorem bldR1S_hte {g : Sr2lnkrtTuHv} {nl : ℕ → ℕ} {B0 : ℕ} {z : Sr2lnkrtTuSz} {E : ℕ} (hg : g.ex 37 = sr2lnkrtTuChAE B0 z)
    (ha : Sr2lnkrtTuAsPrefill.later (sr2lnkrtTuChAE B0 z) E (Sr2lnkrtTuAsPrefill.labels g nl)) :
    sr2lnkrtTuChAE B0 z + g.nTg ≤ E := by
  obtain ⟨-, h2⟩ := ha
  simp only [Sr2lnkrtTuAsPrefill.labels, Sr2lnkrtTuAsPrefill.labelA] at h2
  omega

end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDR1S g: `BldR1SMWResNF` (`BldR1SMWRes` WITHOUT raw `fr`) and `.toMW` with `fr` from the LOC chain (`ModSr2LayNestedKindRamTuAsASMBldR1Sg`)

## TABLE
| item | statement |
|---|---|
| `Sr2lnkrtTuAsASMBldR1SResNF` / `BldR1SMWResNF` | `BldR1SRes` / `BldR1SMWRes` with the field `fr` removed (`b` unchanged: 18 residual fields per `(mu1, mu2)`) |
| `BldR1SMWResNF.toMW R Pg hte S0 TF hNe hex hΛ hksT Rg Rk` | `BldMWR1Res` whose `b` is as in `BldR1SMWRes.toMW` and whose `fr` is the one of `bldLOC_withFr` (from `bldLOC2_mu2` at the saved class `bldLOCMs`), `hex` being the `ExB` bound |
So the raw `fr` fields (11, incl. big records `C R0 R1`) are replaced by the residual records `Rg : BldLOCGRes`, `Rk : BldLOCKRes` (the latter from `bldLOC2_toRPK` / `BldLOCKDXRes`).
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light

structure Sr2lnkrtTuAsASMBldR1SResNF (g : Sr2lnkrtTuHv) (lam nl : ℕ → ℕ) {W : ℤ} {S Zb : ℕ} {Ds : List Sr2lnkrexE} (lim : Limits) (P' : Program) (d pB PB D B0 E : ℕ) (z : Sr2lnkrtTuSz) (P t Kc FR nF nB PV PA EDG POOL numJ nP N nE CLS nTg pO : ℕ) (tau : ℕ → ℕ) (Q0 : Sr2lnkrtTuAsTLFDat) (hb : ℕ) (μ : ℕ → ℤ) (Scr Dpv : ℕ) (q : Sr2lnkrtTuAsTDQTIn) (u : Sr2lnkrtTuAsTDQUIn) (doneIB done0 : List Sr2lnkrtTuChATab) (nT pIB Tfr Tb Tib CRa : ℕ) (S0 : Sr2NodeSpec) (L : Sr2LaySpec) (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L) (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (Nr : ℕ) (es : List ℕ) (hnc : 0 < nc) (hη : 0 ≤ η) (numI w : ℕ) (inst : SrListInst q.numR numI numJ w) (pπ : Fin numJ → Fin PA) (pF : Sr2lcFrame q.numR numJ PA) (plst : List (Sr2lcEdge q.numR numJ PA)) (pφ : Fin (sr2lnkdNd L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η Nr es) → Fin (sr2lnkdRadOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η Nr es)) (pnE : ℕ) (pnI : ℕ) (psp : Sr2lnkrtTuAsHSpec) (pΛ : Sr2lnkrexrL) (pks : ℕ → ℕ) (pdg : ℕ → ℕ) (pDm : ℕ) : Type where
  b : ∀ μ1 μ2, (bldRM_Mfr' μ Scr Dpv PB P (sr2lnkrmNp L.nb 0) B0 z E g lam nl) μ1 → sr2lnkrtTuAsASMR1Post PB D B0 (sr2lnkrtTuChAE B0 z) z (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR) tau Q0 μ1 μ2 → Sr2lnkrtTuAsBldR1SBk W S Zb Ds lim P' d pB PB D B0 (sr2lnkrtTuChAE B0 z) z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR numJ nP (sr2lnkrtTuAsTP13ExB N nE EDG CLS (nTg / nF) nP pO (sr2lnkrtTuChAE B0 z)) tau Q0 hb Tb μ1 μ2 S0 L hk hL nc om η Nr es hnc hη numI w inst (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR) z.totW z.totN z.totJ ((sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR).nI * z.totW + (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR).nI) (z.totJ + 1) doneIB pπ pF plst pφ pnE pnI lam pdg (sr2lnkreWF L nc) (sr2lnkreWO L nc)

namespace Sr2lnkrtTuAsASMCase
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}
  {D : Sr2lnkrtTuAsASMDesign} {Ne' : ℕ}

/-- Shrunk residual without `fr`. -/
def BldR1SMWResNF (g : Sr2lnkrtTuHv) (lam nl : ℕ → ℕ) (TBr : ℕ) (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type :=
  Sr2lnkrtTuAsASMBldR1SResNF (g := g) (lam := lam) (nl := nl) (W := I.lim.word) (S := I.lim.space) (Zb := I.Zfront) (Ds := Tl.Ds) I.lim I.P I.dp (sr2lnkrtTuAsWP1pB I.hT) I.PB I.RPGBnd I.B0 I.liveEnd (I.shape nE) I.RPGPh I.steps I.geo.Kc I.FR (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) I.PA I.EDG I.POOL I.numJ I.nP I.N nE CLS (I.split.nTag I.steps) (L.np - 1) U.tau Dt.Q0d I.hT (I.mem μ') I.scr sr2lnkrtTuAsWP3Dpv (I.fullQ nE) (I.fullU nE) (I.roDoneP B H U Dt) Dt.done0 nT (sr2lnkrtTuAsWP1pIB I.hT) Dt.Tfr TBr Dt.Tib (bldBpl B H U Dt).CRa S L hk hL nc om η I.N I.es hnc hη.le I.numI I.w I.inst (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) (bldH_lst I U (H.nPv_eq hnc hη.le)) I.φ nE (I.split.nTag I.steps / I.split.nFam I.steps) (A.sp I.nl) Dt.Λ Dt.ks Dt.dg Dt.Dm

/-- `b` shrunk and `fr` from the LOC chain. -/
def BldR1SMWResNF.toMW {lam nl : ℕ → ℕ} {TBr : ℕ} {B : I.Loaded r μ' CLS nE nT} {H : I.Ok} {U : I.EdgeData μ' CLS nE nT}
    {Tl : Sr2lnkrtTuAsASMBldBTail D Ne'} {Dt : Sr2lnkrtTuAsASMBldBData} {hnc : 0 < nc} {hη : 0 < η}
    (R : BldR1SMWResNF (I := I) (I.roG nE CLS) lam nl TBr B H U Tl Dt hnc hη)
    (Pg : ∀ (h : Sr2lnkrtTuHv) (ex : ℕ → ℕ) (B0 : ℕ) (z : Sr2lnkrtTuSz),
      Sr2lnkrtTuAsBldR1SProg L nc om I.P I.RPGBnd (sr2lnkrtTuAsWP1pB I.hT) h ex B0 z (sr2lnkreWF L nc) (sr2lnkreWO L nc))
    (hte : sr2lnkrtTuChAE I.B0 (I.shape nE) + (I.roG nE CLS).nTg ≤ I.liveEnd)
    (S0 : BldBStart I r μ' CLS nE nT) (TF : BldBTailFacts I Tl r μ' CLS nE nT) (hNe : Ne' ≤ I.N)
    (hex : ∀ i < 64, ((sr2lnkrtTuAsTP13ExB I.N nE I.EDG CLS (I.split.nTag I.steps / I.split.nFam I.steps) I.nP (L.np - 1)
      (sr2lnkrtTuChAE I.B0 (I.shape nE)) i : ℕ) : ℤ) ≤ I.lim.word)
    (hΛ : Dt.Λ = sr2lnkrtTuAsASMΛt L)
    (hksT : ∀ g < L.nb, (Dt.ks g : ℤ) = (sr2lnkraPar L nc η 0 [] I.N I.es).getD (sr2lnkrmM L.nb + 32 + g) 0)
    (Rg : BldLOCGRes (bldLOCMs I μ' nE (I.roG nE CLS) lam nl) (bldLOC_hMf B (I.roG nE CLS) lam nl) (sr2lnkrtTuAsWP1pB I.hT) B H U Tl Dt hnc hη)
    (Rk : BldLOCKRes (bldLOCMs I μ' nE (I.roG nE CLS) lam nl) (bldLOC_hMf B (I.roG nE CLS) lam nl) (sr2lnkrtTuAsWP1pB I.hT) B H U Tl Dt hnc hη) :
    BldMWR1Res (I.roG nE CLS) lam nl TBr B H U Tl Dt hnc hη :=
  { fr := fun μ1 hm =>
      let M := bldLOC2_mu2 (hMf := bldLOC_hMf B (I.roG nE CLS) lam nl) H S0 TF hNe hex hΛ hksT Rg Rk μ1 hm
      { hex := hex, C := M.C, R0 := M.R0, R1 := M.R1, h15 := M.h15, h16 := M.h16, h17 := M.h17, h18 := M.h18,
        h19 := M.h19, hprov := M.hprov, hT := M.hT }
    b := fun μ1 μ2 hm hp =>
    let Q := Pg (sr2lnkrtTuLayHv I.B0 (I.shape nE) I.RPGPh I.steps I.geo.Kc I.FR (I.split.nFam I.steps) (I.split.nBlk I.steps)
      (I.geo.PV I.steps) I.PA (I.numJ / I.nP + 1) 2 I.PA I.EDG I.POOL (I.fullQ nE).numR)
      (sr2lnkrtTuAsTP13ExB I.N nE I.EDG CLS (I.split.nTag I.steps / I.split.nFam I.steps) I.nP (L.np - 1) (sr2lnkrtTuChAE I.B0 (I.shape nE)))
      I.B0 (I.shape nE)
    { pR := Q.pR,
      fpR := Q.fpR,
      qR := Q.qR,
      pV := Q.pV,
      fpV := Q.fpV,
      qV := Q.qV,
      pZ := Q.pZ,
      fpZ := Q.fpZ,
      qZ := Q.qZ,
      pJ := Q.pJ,
      q1 := Q.q1,
      q2 := Q.q2,
      pO := Q.pO,
      fpO := Q.fpO,
      qO := Q.qO,
      iDiv := Q.iDiv,
      iPow := Q.iPow,
      iLog := Q.iLog,
      hpR := Q.hpR,
      hfpR := Q.hfpR,
      hqR := Q.hqR,
      hpV := Q.hpV,
      hfpV := Q.hfpV,
      hqV := Q.hqV,
      hdiv := Q.hdiv,
      hpow := Q.hpow,
      hlog := Q.hlog,
      hDR := Q.hDR,
      hDV := Q.hDV,
      hpZ := Q.hpZ,
      hfpZ := Q.hfpZ,
      hqZ := Q.hqZ,
      hDZ := Q.hDZ,
      hpJ := Q.hpJ,
      hq1 := Q.hq1,
      hq2 := Q.hq2,
      hDJ1 := Q.hDJ1,
      hDJ2 := Q.hDJ2,
      hpO := Q.hpO,
      hfpO := Q.hfpO,
      hqO := Q.hqO,
      hDO := Q.hDO,
      hbody := Q.hbody,
      hN := (R.b μ1 μ2 hm hp).hN,
      C := (R.b μ1 μ2 hm hp).C,
      B := (R.b μ1 μ2 hm hp).B,
      A := (R.b μ1 μ2 hm hp).A,
      hPV1 := (R.b μ1 μ2 hm hp).hPV1,
      hnP := (R.b μ1 μ2 hm hp).hnP,
      T1 := (R.b μ1 μ2 hm hp).T1,
      hLamT := (R.b μ1 μ2 hm hp).hLamT,
      hT1Z := (R.b μ1 μ2 hm hp).hT1Z,
      hexS := (R.b μ1 μ2 hm hp).hexS,
      hLS := (R.b μ1 μ2 hm hp).hLS,
      hLK := (R.b μ1 μ2 hm hp).hLK,
      hmkTq := (R.b μ1 μ2 hm hp).hmkTq,
      hpool0 := (R.b μ1 μ2 hm hp).hpool0,
      hT := (R.b μ1 μ2 hm hp).hT,
      Tf := (R.b μ1 μ2 hm hp).Tf,
      hsub := (R.b μ1 μ2 hm hp).hsub,
      hf := (R.b μ1 μ2 hm hp).hf,
      FTl := sr2lnkreWF L nc, OTl := sr2lnkreWO L nc,
      hFTn := Sr2lnkrtTuAsBldA.WF_len (L := L) (nc := nc), hOTn := Sr2lnkrtTuAsBldA.WO_len (L := L) (nc := nc),
      hFTg := fun g hg => Sr2lnkrtTuAsBldA.WF_get hk hL nc om η I.N I.es hg,
      hOTg := fun g hg => Sr2lnkrtTuAsBldA.WO_get hk hL nc om η I.N I.es hg,
      lamx := lam, dg := Dt.dg,
      hLμ := by
        obtain ⟨qf, -, -, -, hA, -⟩ := hp
        exact fun i hi => bldRM_tags_holds (g := I.roG nE CLS) (lam := lam) (nl := nl) I.liveEnd_le rfl hte hm hA.ext i hi } }


end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDR1S h: `BldFinalResAtMY` / `BldFinalResMY` and the final theorems (`ModSr2LayNestedKindRamTuAsASMBldR1Sh`)

See the FINAL TABLE in the docstring of `ModSr2LayNestedKindRamTuAsASMBldR1Si` (residual counts).
## TABLE
| item | statement |
|---|---|
| `BldFinalResAtMY` | `BldFinalResAtMX` with `X : BldKDXRes` (k15 = `BldKDDweR`, 23 atoms) and new fields `hexB RgB XB hwbB hnbB` (saved-class `ExB` chain for `fr`) |
| `BldFinalResAtMY.toMX hΛ` | back to `BldFinalResAtMX` (`X.toRP2 hΛ`) |
| `BldFinalResMY` | `RR1 : BldR1SMWResNF` (no `fr`, 18 `b` fields), then `Nonempty BldFinalResAtMY` |
| `bldR1S_MY_toMX` | `BldFinalResMY -> BldFinalResMX` (builds `BldMWR1Res` by `BldR1SMWResNF.toMW` with `Pg := bldR1S_prog`, `hte := bldR1S_hte`, `Rg := RgB`, `Rk := bldLOC2_toRPK .. (XB.toX)`) |
| `sr2_final_buildKe2MY`, `sr2_final_positiveMY` | via `bldR1S_MY_toMX` and `sr2_final_buildKe2MX` |
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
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

structure BldFinalResAtMY (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (S0 : BldBStart I r μ' CLS nE nT) (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (nb : ℕ) (TBr : ℕ) : Type where
  hex : ∀ i < 64, ((sr2lnkrtTuAsTP13Ex0 (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1)) i : ℕ) : ℤ) ≤ I.lim.word
  LN : BldR1SLn I nE CLS U Dt
  hnb : LN.nb = nb
  Rg : BldRP2GRes (sr2lnkrtTuAsWP1pB I.hT) B H U Tl Dt hnc hη
  Wn : ℕ
  X : BldKDXRes (sr2lnkrtTuAsWP1pB I.hT) B H U S0 Tl Dt hnc hη Wn
  des : BldRKDes L nc Dt.Λ (A.sp I.nl).fx
  tt : BldRKTimes I Dt.Λ Dt.ks Dt.Q0d
  hwbE : (A.sp I.nl).fx.wb = sr2lnkrtTuWb6Body sr2lnkrtTuLayK Wn (sr2lnkrtTuAsWP5d_eT X.hb.Rc.sg Dt.Λ)
      (sr2lnkrtTuAsWP5d_eE X.hb.Rc.sg Dt.Λ) (sr2lnkrtTuAsWP5d_eP X.hb.Rc.sg Dt.Λ)
  hnbE : (A.sp I.nl).fx.nb = sr2lnkrtTuNb6Body sr2lnkrtTuLayK Wn (sr2lnkrtTuAsWP5d_eT X.hb.Rc.sg Dt.Λ)
      (sr2lnkrtTuAsWP5d_eE X.hb.Rc.sg Dt.Λ) (sr2lnkrtTuAsWP5d_eP X.hb.Rc.sg Dt.Λ)
      (sr2lnkrtTuNxRlB X.hb.Rc.wr0 X.hb.Rc.wr1 X.hb.Rc.wr2 Dt.Λ X.hb.Rc.sg.sig_WnT)
  htmT : ∀ qf κ g, tm.mkT qf κ g = sr2lnktMk I.split I.steps κ g
  hd0 : Dt.done0 = I.roDoneP B H U Dt
  hdIB' : Dt.doneIB = I.roDoneIBP B H U Dt (bldRL_nl (I.roG nE CLS) U.tau (I.shape nE) Dt.Q0d)
  IB : Sr2lnkrtTuAsASMBldIIb I.lim I.P I.dp I.PB I.RPGBnd I.B0 I.liveEnd (I.shape nE) (sr2lnkrtTuAsWP1pIB I.hT)
    (I.fullQ nE).ibA (sr2lnkrtTuChACR I.B0 (I.shape nE)) (I.fullQ nE).nlA nT Dt.Q0d.cr (bldRL_nl (I.roG nE CLS) U.tau (I.shape nE) Dt.Q0d) Dt.doneIB (I.fullU nE).FiIB
  HL : BldR1SHl I μ' nE CLS Dt
  ht : 240 + bldR1S_TL I nE Dt CLS + (sr2lnkrtTuKT sr2lnkrtTuLayK (I.roG nE CLS).nT (sr2lnkrtTuBqT sr2lnkrtTuLayK nb (I.roG nE CLS).nT 200)) + TBr ≤ Dt.Tb
  RA : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), BldMWAtI B H U Dt μ1 hm
  RemA : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), BldEA2Rem B H U Dt μ1 hm
  Pin : BldEA2Pin B H U Dt
  htmD : tm.dweV (sr2lnkrtTuAsASMBldI_qfc U.tau (I.shape nE).nE (I.shape nE).nT) = fun idx =>
    sr2lnkrtTuAsTQwe I.split I.steps (I.split.fp I.steps I.φ) (I.fam.pv I.π) U.lst (idx / (3 * I.split.nBlk I.steps))
      (idx % (3 * I.split.nBlk I.steps))
  RE : BldRE3AtP B H U Tl Dt hnc hη
  hexB : ∀ i < 64, ((sr2lnkrtTuAsTP13ExB (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1)) (sr2lnkrtTuChAE I.B0 (I.shape nE)) i : ℕ) : ℤ) ≤ I.lim.word
  RgB : BldLOCGRes (bldLOCMs I μ' nE (I.roG nE CLS) (bldR1S_lam (hk := hk) (hL := hL) (om := om) (η := η) I nE CLS) (bldRL_nl (I.roG nE CLS) U.tau (I.shape nE) Dt.Q0d)) (bldLOC_hMf B (I.roG nE CLS) (bldR1S_lam (hk := hk) (hL := hL) (om := om) (η := η) I nE CLS) (bldRL_nl (I.roG nE CLS) U.tau (I.shape nE) Dt.Q0d)) (sr2lnkrtTuAsWP1pB I.hT) B H U Tl Dt hnc hη
  XB : BldLOCKDXRes (bldLOCMs I μ' nE (I.roG nE CLS) (bldR1S_lam (hk := hk) (hL := hL) (om := om) (η := η) I nE CLS) (bldRL_nl (I.roG nE CLS) U.tau (I.shape nE) Dt.Q0d)) (bldLOC_hMf B (I.roG nE CLS) (bldR1S_lam (hk := hk) (hL := hL) (om := om) (η := η) I nE CLS) (bldRL_nl (I.roG nE CLS) U.tau (I.shape nE) Dt.Q0d)) (sr2lnkrtTuAsWP1pB I.hT) B H U S0 Tl Dt hnc hη Wn
  hwbB : (A.sp I.nl).fx.wb = sr2lnkrtTuWb6Body sr2lnkrtTuLayK Wn (sr2lnkrtTuAsWP5d_eT XB.hb.Rc.sg Dt.Λ)
      (sr2lnkrtTuAsWP5d_eE XB.hb.Rc.sg Dt.Λ) (sr2lnkrtTuAsWP5d_eP XB.hb.Rc.sg Dt.Λ)
  hnbB : (A.sp I.nl).fx.nb = sr2lnkrtTuNb6Body sr2lnkrtTuLayK Wn (sr2lnkrtTuAsWP5d_eT XB.hb.Rc.sg Dt.Λ)
      (sr2lnkrtTuAsWP5d_eE XB.hb.Rc.sg Dt.Λ) (sr2lnkrtTuAsWP5d_eP XB.hb.Rc.sg Dt.Λ)
      (sr2lnkrtTuNxRlB XB.hb.Rc.wr0 XB.hb.Rc.wr1 XB.hb.Rc.wr2 Dt.Λ XB.hb.Rc.sg.sig_WnT)

def BldFinalResAtMY.toMX {B : I.Loaded r μ' CLS nE nT} {H : I.Ok} {U : I.EdgeData μ' CLS nE nT}
    {S0 : BldBStart I r μ' CLS nE nT} {Tl : Sr2lnkrtTuAsASMBldBTail D Ne'} {Dt : Sr2lnkrtTuAsASMBldBData} {hnc : 0 < nc} {hη : 0 < η}
    {tm : Sr2lnkrtTuAsASMBldHTimes} {nb TBr : ℕ}
    (R : BldFinalResAtMY B H U S0 Tl Dt hnc hη tm nb TBr) (hΛ : Dt.Λ = sr2lnkrtTuAsASMΛt L) :
    BldFinalResAtMX B H U S0 Tl Dt hnc hη tm nb TBr :=
  { hex := R.hex,
    LN := R.LN,
    hnb := R.hnb,
    Rg := R.Rg,
    Wn := R.Wn,
    X := R.X.toRP2 hΛ,
    des := R.des,
    tt := R.tt,
    hwbE := R.hwbE,
    hnbE := R.hnbE,
    htmT := R.htmT,
    hd0 := R.hd0,
    hdIB' := R.hdIB',
    IB := R.IB,
    HL := R.HL,
    ht := R.ht,
    RA := R.RA,
    RemA := R.RemA,
    Pin := R.Pin,
    htmD := R.htmD,
    RE := R.RE }

end
end Sr2lnkrtTuAsASMCase

namespace Sr2lnkrtTuAsBldA
open Sr2lnkrtTuAsASMCase

/-- The final residual hypothesis (MY: LOC saved-class `fr`, KD-shrunk `k15`, `b` with 18 fields). -/
def BldFinalResMY : Prop :=
  ∀ {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) {m : ℕ} (_har : Sr2Arity S m) (hF : Sr2StepFBound S)
    (_hlam : Sr2LamImpl S L m) (_hbd : Sr2DomBd S) (nc : ℕ) (hnc : 0 < nc)
    (om : Sr2lnkxOm L nc) (_hom : Sr2lnkxOmOK L nc om)
    (QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om))
    (η : ℚ) (hη : 0 < η) (_he : η ≤ sr2lnkEmax L) (Ce : ℝ) (Ke Ne : ℕ),
    max (bldWM_Nth L nc om η) (bldRZ_NthKe L nc om η) ≤ Ne → 2 ≤ Ke →
    0 ≤ Ce → (∀ N es, Ne ≤ N → S.dom (es.map (srExchRate N)) →
      (QE.T η N es : ℝ) ≤ sr2lcPow Ce Ke N (sr2lnkraE S L η N es)) →
    ∀ (I : Sr2lnkrtTuAsASMCase (planB (QE := QE) (m := m) (η := η) hset hF hnc hη Ce Ke Ne)) (H : I.Ok)
      (r : ℤ) (μ' : ℕ → ℤ) (CLS nE nT : ℕ) (B : I.Loaded r μ' CLS nE nT)
      (S0 : BldBStart I r μ' CLS nE nT) (TF : BldBTailFacts I (tlC L nc om Ne) r μ' CLS nE nT), 0 < nE →
      ∃ (nb TBr : ℕ) (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData)
        (RR1 : Sr2lnkrtTuAsASMCase.BldR1SMWResNF (I := I) (I.roG nE CLS) (bldR1S_lam (hk := hk) (hL := hL) (om := om) (η := η) I nE CLS) (bldRL_nl (I.roG nE CLS) S0.U.tau (I.shape nE) (bldWM_Dt B H S0.U hnc hη tm sz F).Q0d) TBr B H S0.U
          (tlC L nc om Ne) (bldWM_Dt B H S0.U hnc hη tm sz F) hnc hη),
        Nonempty (BldFinalResAtMY B H S0.U S0 (tlC L nc om Ne) (bldWM_Dt B H S0.U hnc hη tm sz F) hnc hη tm nb TBr)



theorem bldR1S_MY_toMX : BldFinalResMY → BldFinalResMX := by
  intro R S L hk hL hset m har hF hlam hbd nc hnc om hom QE η hη he Ce Ke Ne hNth hKe hCe hTed
    I H r μ' CLS nE nT B S0 TF hpos
  obtain ⟨nb, TBr, tm, sz, F, RR, ⟨X⟩⟩ := R hk hL hset har hF hlam hbd nc hnc om hom QE η hη he Ce Ke Ne hNth hKe hCe hTed
    I H r μ' CLS nE nT B S0 TF hpos
  have hNe : Neu L nc om Ne ≤ I.N := neu_le hset hF hnc hη Ce Ke Ne I H
  have hksT : ∀ g < L.nb, (((bldWM_Dt B H S0.U hnc hη tm sz F).ks g : ℕ) : ℤ) =
      (sr2lnkraPar L nc η 0 [] I.N I.es).getD (sr2lnkrmM L.nb + 32 + g) 0 := fun g hg => by
    show ((I.geo.ks g : ℕ) : ℤ) = _
    exact bldRB_hksT B H g hg
  have hte := bldR1S_hte (g := I.roG nE CLS) (nl := bldRL_nl (I.roG nE CLS) S0.U.tau (I.shape nE) (bldWM_Dt B H S0.U hnc hη tm sz F).Q0d)
    (B0 := I.B0) (z := I.shape nE) (E := I.liveEnd) rfl
    (bldRO_ha' S0.tight H S0.U hset hF hnc hη (bldRL_nl (I.roG nE CLS) S0.U.tau (I.shape nE) (bldWM_Dt B H S0.U hnc hη tm sz F).Q0d))
  refine ⟨nb, TBr, tm, sz, F, RR.toMW (fun h ex B0 z => Classical.choice (bldR1S_prog hset hF hnc hη Ce Ke Ne I H h ex B0 z)) hte
    S0 TF hNe X.hexB rfl hksT X.RgB
    (bldLOC2_toRPK tm sz rfl rfl hksT (fun i _ => rfl) (fun i _ => bldRD_hDm B H S0.U hnc hη tm sz F i) rfl X.htmT X.des X.tt
      (desC L nc om _) (fun _ => rfl) (bldRZ_gdes L nc om) TF hNe (X.XB.toX rfl) X.hwbB X.hnbB), ⟨X.toMX rfl⟩⟩

theorem sr2_final_buildKe2MY (R : BldFinalResMY) : BuildKe (2 ≤ ·) :=
  sr2_final_buildKe2MX (bldR1S_MY_toMX R)

theorem sr2_final_positiveMY : BldFinalResMY → Sr2lnkraTuHom :=
  fun R => sr2lnkrtTuAsASM_of_positive2 (sr2_final_buildKe2MY R)


end Sr2lnkrtTuAsBldA
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDNX3 c: `BldFinalResAtMY'` / `BldFinalResMY'` and `sr2_final_positiveMY'` (`ModSr2LayNestedKindRamTuAsASMBldNX3c`)

## TABLE
| item | statement |
|---|---|
| `BldFinalResAtMY'` | `BldFinalResAtMY` with `X : BldKDXRes'` (`hb : BldNXHb`), `XB : BldLOCKDXRes'` (no own `hb`; shares `X.hb` via the `rkH -> rkHB` transport), `hwbE hnbE hwbB hnbB` at `BldA.sg/wr` (what `X.hb.Rc.sg/wr*` reduce to) |
| `BldFinalResAtMY'.toMY` | back to `BldFinalResAtMY` from `T : BldRYTies`, `hQc`, `hΛ`, `hfx` (all `rfl` at `planB`/`bldWM_Dt`) |
| `BldFinalResMY'` | as `BldFinalResMY` with `BldFinalResAtMY'` |
| `bldNX_MY'_toMY` | `BldFinalResMY' -> BldFinalResMY` |
| `sr2_final_positiveMY'` | `BldFinalResMY' -> Sr2lnkraTuHom` |
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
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

structure BldFinalResAtMY' (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (S0 : BldBStart I r μ' CLS nE nT) (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (nb : ℕ) (TBr : ℕ) : Type where
  hex : ∀ i < 64, ((sr2lnkrtTuAsTP13Ex0 (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1)) i : ℕ) : ℤ) ≤ I.lim.word
  LN : BldR1SLn I nE CLS U Dt
  hnb : LN.nb = nb
  Rg : BldRP2GRes (sr2lnkrtTuAsWP1pB I.hT) B H U Tl Dt hnc hη
  Wn : ℕ
  X : BldKDXRes' (sr2lnkrtTuAsWP1pB I.hT) B H U S0 Tl Dt hnc hη Wn
  des : BldRKDes L nc Dt.Λ (A.sp I.nl).fx
  tt : BldRKTimes I Dt.Λ Dt.ks Dt.Q0d
  hwbE : (A.sp I.nl).fx.wb = sr2lnkrtTuWb6Body sr2lnkrtTuLayK Wn (sr2lnkrtTuAsWP5d_eT (Sr2lnkrtTuAsBldA.sg L nc om) Dt.Λ)
      (sr2lnkrtTuAsWP5d_eE (Sr2lnkrtTuAsBldA.sg L nc om) Dt.Λ) (sr2lnkrtTuAsWP5d_eP (Sr2lnkrtTuAsBldA.sg L nc om) Dt.Λ)
  hnbE : (A.sp I.nl).fx.nb = sr2lnkrtTuNb6Body sr2lnkrtTuLayK Wn (sr2lnkrtTuAsWP5d_eT (Sr2lnkrtTuAsBldA.sg L nc om) Dt.Λ)
      (sr2lnkrtTuAsWP5d_eE (Sr2lnkrtTuAsBldA.sg L nc om) Dt.Λ) (sr2lnkrtTuAsWP5d_eP (Sr2lnkrtTuAsBldA.sg L nc om) Dt.Λ)
      (sr2lnkrtTuNxRlB (Sr2lnkrtTuAsBldA.wr L nc 0) (Sr2lnkrtTuAsBldA.wr L nc 1) (Sr2lnkrtTuAsBldA.wr L nc 2) Dt.Λ (Sr2lnkrtTuAsBldA.sg L nc om).sig_WnT)
  htmT : ∀ qf κ g, tm.mkT qf κ g = sr2lnktMk I.split I.steps κ g
  hd0 : Dt.done0 = I.roDoneP B H U Dt
  hdIB' : Dt.doneIB = I.roDoneIBP B H U Dt (bldRL_nl (I.roG nE CLS) U.tau (I.shape nE) Dt.Q0d)
  IB : Sr2lnkrtTuAsASMBldIIb I.lim I.P I.dp I.PB I.RPGBnd I.B0 I.liveEnd (I.shape nE) (sr2lnkrtTuAsWP1pIB I.hT)
    (I.fullQ nE).ibA (sr2lnkrtTuChACR I.B0 (I.shape nE)) (I.fullQ nE).nlA nT Dt.Q0d.cr (bldRL_nl (I.roG nE CLS) U.tau (I.shape nE) Dt.Q0d) Dt.doneIB (I.fullU nE).FiIB
  HL : BldR1SHl I μ' nE CLS Dt
  ht : 240 + bldR1S_TL I nE Dt CLS + (sr2lnkrtTuKT sr2lnkrtTuLayK (I.roG nE CLS).nT (sr2lnkrtTuBqT sr2lnkrtTuLayK nb (I.roG nE CLS).nT 200)) + TBr ≤ Dt.Tb
  RA : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), BldMWAtI B H U Dt μ1 hm
  RemA : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), BldEA2Rem B H U Dt μ1 hm
  Pin : BldEA2Pin B H U Dt
  htmD : tm.dweV (sr2lnkrtTuAsASMBldI_qfc U.tau (I.shape nE).nE (I.shape nE).nT) = fun idx =>
    sr2lnkrtTuAsTQwe I.split I.steps (I.split.fp I.steps I.φ) (I.fam.pv I.π) U.lst (idx / (3 * I.split.nBlk I.steps))
      (idx % (3 * I.split.nBlk I.steps))
  RE : BldRE3AtP B H U Tl Dt hnc hη
  hexB : ∀ i < 64, ((sr2lnkrtTuAsTP13ExB (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1)) (sr2lnkrtTuChAE I.B0 (I.shape nE)) i : ℕ) : ℤ) ≤ I.lim.word
  RgB : BldLOCGRes (bldLOCMs I μ' nE (I.roG nE CLS) (bldR1S_lam (hk := hk) (hL := hL) (om := om) (η := η) I nE CLS) (bldRL_nl (I.roG nE CLS) U.tau (I.shape nE) Dt.Q0d)) (bldLOC_hMf B (I.roG nE CLS) (bldR1S_lam (hk := hk) (hL := hL) (om := om) (η := η) I nE CLS) (bldRL_nl (I.roG nE CLS) U.tau (I.shape nE) Dt.Q0d)) (sr2lnkrtTuAsWP1pB I.hT) B H U Tl Dt hnc hη
  XB : BldLOCKDXRes' (bldLOCMs I μ' nE (I.roG nE CLS) (bldR1S_lam (hk := hk) (hL := hL) (om := om) (η := η) I nE CLS) (bldRL_nl (I.roG nE CLS) U.tau (I.shape nE) Dt.Q0d)) (bldLOC_hMf B (I.roG nE CLS) (bldR1S_lam (hk := hk) (hL := hL) (om := om) (η := η) I nE CLS) (bldRL_nl (I.roG nE CLS) U.tau (I.shape nE) Dt.Q0d)) (sr2lnkrtTuAsWP1pB I.hT) B H U S0 Tl Dt hnc hη Wn X.hb
  hwbB : (A.sp I.nl).fx.wb = sr2lnkrtTuWb6Body sr2lnkrtTuLayK Wn (sr2lnkrtTuAsWP5d_eT (Sr2lnkrtTuAsBldA.sg L nc om) Dt.Λ)
      (sr2lnkrtTuAsWP5d_eE (Sr2lnkrtTuAsBldA.sg L nc om) Dt.Λ) (sr2lnkrtTuAsWP5d_eP (Sr2lnkrtTuAsBldA.sg L nc om) Dt.Λ)
  hnbB : (A.sp I.nl).fx.nb = sr2lnkrtTuNb6Body sr2lnkrtTuLayK Wn (sr2lnkrtTuAsWP5d_eT (Sr2lnkrtTuAsBldA.sg L nc om) Dt.Λ)
      (sr2lnkrtTuAsWP5d_eE (Sr2lnkrtTuAsBldA.sg L nc om) Dt.Λ) (sr2lnkrtTuAsWP5d_eP (Sr2lnkrtTuAsBldA.sg L nc om) Dt.Λ)
      (sr2lnkrtTuNxRlB (Sr2lnkrtTuAsBldA.wr L nc 0) (Sr2lnkrtTuAsBldA.wr L nc 1) (Sr2lnkrtTuAsBldA.wr L nc 2) Dt.Λ (Sr2lnkrtTuAsBldA.sg L nc om).sig_WnT)

def BldFinalResAtMY'.toMY {B : I.Loaded r μ' CLS nE nT} {H : I.Ok} {U : I.EdgeData μ' CLS nE nT}
    {S0 : BldBStart I r μ' CLS nE nT} {Tl : Sr2lnkrtTuAsASMBldBTail D Ne'} {Dt : Sr2lnkrtTuAsASMBldBData} {hnc : 0 < nc} {hη : 0 < η}
    {tm : Sr2lnkrtTuAsASMBldHTimes} {nb TBr : ℕ} {tm0 : Sr2lnkrtTuAsASMBldHTimes} {sz : sr2lnkrtTuAsWP6cSz}
    (R : BldFinalResAtMY' B H U S0 Tl Dt hnc hη tm nb TBr) (T : BldRYTies I Dt)
    (hQc : Dt.Q0d = bldG_Q0d I (bldH_canon I U (H.nPv_eq hnc hη.le) tm0) sz)
    (hΛ : Dt.Λ = sr2lnkrtTuAsASMΛt L) (hfx : (A.sp I.nl).fx = Sr2lnkrtTuAsBldA.fx L nc om) :
    BldFinalResAtMY B H U S0 Tl Dt hnc hη tm nb TBr :=
  { hex := R.hex, LN := R.LN, hnb := R.hnb, Rg := R.Rg, Wn := R.Wn,
    X := ⟨R.X.hb.toQ (tm := tm0) (sz := sz) H hnc hη S0 R.tt T hQc hΛ hfx, R.X.mu⟩,
    des := R.des, tt := R.tt, hwbE := R.hwbE, hnbE := R.hnbE, htmT := R.htmT, hd0 := R.hd0, hdIB' := R.hdIB',
    IB := R.IB, HL := R.HL, ht := R.ht, RA := R.RA, RemA := R.RemA, Pin := R.Pin, htmD := R.htmD, RE := R.RE,
    hexB := R.hexB, RgB := R.RgB,
    XB := ⟨bldNX_hbB (R.X.hb.toQ (tm := tm0) (sz := sz) H hnc hη S0 R.tt T hQc hΛ hfx), R.XB.mu⟩,
    hwbB := R.hwbB, hnbB := R.hnbB }

end
end Sr2lnkrtTuAsASMCase

namespace Sr2lnkrtTuAsBldA
open Sr2lnkrtTuAsASMCase

/-- The primed final residual hypothesis (`hNx`, `hNn`, `Rc.Nn`, `hnWW`, `hWnW`, and all label/time/count ties of the shared `hb` are derived or removed). -/
def BldFinalResMY' : Prop :=
  ∀ {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) {m : ℕ} (_har : Sr2Arity S m) (hF : Sr2StepFBound S)
    (_hlam : Sr2LamImpl S L m) (_hbd : Sr2DomBd S) (nc : ℕ) (hnc : 0 < nc)
    (om : Sr2lnkxOm L nc) (_hom : Sr2lnkxOmOK L nc om)
    (QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om))
    (η : ℚ) (hη : 0 < η) (_he : η ≤ sr2lnkEmax L) (Ce : ℝ) (Ke Ne : ℕ),
    max (bldWM_Nth L nc om η) (bldRZ_NthKe L nc om η) ≤ Ne → 2 ≤ Ke →
    0 ≤ Ce → (∀ N es, Ne ≤ N → S.dom (es.map (srExchRate N)) →
      (QE.T η N es : ℝ) ≤ sr2lcPow Ce Ke N (sr2lnkraE S L η N es)) →
    ∀ (I : Sr2lnkrtTuAsASMCase (planB (QE := QE) (m := m) (η := η) hset hF hnc hη Ce Ke Ne)) (H : I.Ok)
      (r : ℤ) (μ' : ℕ → ℤ) (CLS nE nT : ℕ) (B : I.Loaded r μ' CLS nE nT)
      (S0 : BldBStart I r μ' CLS nE nT) (TF : BldBTailFacts I (tlC L nc om Ne) r μ' CLS nE nT), 0 < nE →
      ∃ (nb TBr : ℕ) (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData)
        (RR1 : Sr2lnkrtTuAsASMCase.BldR1SMWResNF (I := I) (I.roG nE CLS) (bldR1S_lam (hk := hk) (hL := hL) (om := om) (η := η) I nE CLS) (bldRL_nl (I.roG nE CLS) S0.U.tau (I.shape nE) (bldWM_Dt B H S0.U hnc hη tm sz F).Q0d) TBr B H S0.U
          (tlC L nc om Ne) (bldWM_Dt B H S0.U hnc hη tm sz F) hnc hη),
        Nonempty (BldFinalResAtMY' B H S0.U S0 (tlC L nc om Ne) (bldWM_Dt B H S0.U hnc hη tm sz F) hnc hη tm nb TBr)


theorem bldNX_MY'_toMY : BldFinalResMY' → BldFinalResMY := by
  intro R S L hk hL hset m har hF hlam hbd nc hnc om hom QE η hη he Ce Ke Ne hNth hKe hCe hTed
    I H r μ' CLS nE nT B S0 TF hpos
  obtain ⟨nb, TBr, tm, sz, F, RR, ⟨X⟩⟩ := R hk hL hset har hF hlam hbd nc hnc om hom QE η hη he Ce Ke Ne hNth hKe hCe hTed
    I H r μ' CLS nE nT B S0 TF hpos
  exact ⟨nb, TBr, tm, sz, F, RR, ⟨X.toMY (tm0 := tm) (sz := sz) ⟨rfl, rfl, fun i _ => rfl, hom⟩ rfl rfl rfl⟩⟩

theorem sr2_final_positiveMY' : BldFinalResMY' → Sr2lnkraTuHom :=
  fun R => sr2_final_positiveMY (bldNX_MY'_toMY R)


end Sr2lnkrtTuAsBldA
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

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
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

theorem finish_words_generic {m x y s a M : ℕ} {w : ℤ}
    (hp : 2 ^ m ≤ M) (hx : x ≤ M) (hy : y ≤ M) (hs : s ≤ M) (ha : a ≤ M)
    (hw : ((4000 * (4 * M ^ 3) : ℕ) : ℤ) ≤ w) :
    (sr2lnkrtTuNxCB m m x y : ℤ) ≤ w ∧ (m : ℤ) ≤ w ∧
    ((2 ^ m + m + m + 4 : ℕ) : ℤ) ≤ w ∧
    ((2 ^ m + m + m + 4 + s + a + a * 2 ^ m + s * (a * 2 ^ m) : ℕ) : ℤ) ≤ w := by
  have hm := (Nat.lt_two_pow_self (n := m)).le.trans hp
  have h1 : 1 ≤ M := (Nat.one_le_pow m 2 (by decide)).trans hp
  have h2 : M ≤ M^2 := Nat.le_self_pow (by decide) _
  have h3 : M^2 ≤ M^3 := Nat.pow_le_pow_right h1 (by decide)
  have h4 : (x+1)*((x+1)*2^m) ≤ (M+1)*((M+1)*M) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) hp)
  have h5 : a*2^m ≤ M^2 := by rw [sq]; exact Nat.mul_le_mul ha hp
  have h6 : s*(a*2^m) ≤ M^3 := by rw [pow_succ' M 2]; exact Nat.mul_le_mul hs h5
  unfold sr2lnkrtTuNxCB
  refine ⟨?_,?_,?_,?_⟩ <;> apply le_trans _ hw <;> apply Int.ofNat_le.mpr <;> linarith only [hm,hp,hx,hy,hs,ha,h1,h2,h3,h4,h5,h6]

theorem Ok.finish_words (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) (nE CLS : ℕ) :
    let m := I.geo.nktNPos I.steps
    let h := rkH I nE CLS
    (sr2lnkrtTuNxCB m m h.nR h.PV : ℤ) ≤ I.lim.word ∧ (m : ℤ) ≤ I.lim.word ∧
    ((2 ^ m + m + m + 4 : ℕ) : ℤ) ≤ I.lim.word ∧
    ((2 ^ m + m + m + 4 + h.SL + h.AO + h.AO * 2 ^ m + h.SL * (h.AO * 2 ^ m) : ℕ) : ℤ) ≤ I.lim.word := by
  have F := H.frontAt (nE := nE) (B0 := I.B0) (FTl := []) (OTl := []) hnc hη
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  have hp : 2 ^ I.geo.nktNPos I.steps ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η :=
    (sr2lnkrtTuAsB4_pow_npos hk hL nc om hnc hη.le H.hNall.2.1 H.pre.dom).trans
      (Nat.pow_le_pow_right H.hNall.2.2.2 (by unfold sr2lnkrtTuAsTSK sr2lnkrtTuAsB4K; omega))
  exact finish_words_generic hp F.znR F.zPV F.zSL F.zAO
    ((Int.ofNat_le.mpr (Nat.le_add_left _ _)).trans H.front_word)

theorem Loaded.finish_ex (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (T : I.Tight nE) (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hnc : 0 < nc) (hη : 0 < η) :
    (∀ i < 64, ((sr2lnkrtTuAsTP13Ex0 (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1)) i : ℕ) : ℤ) ≤ I.lim.word) ∧
    (∀ i < 64, ((sr2lnkrtTuAsTP13ExB (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1)) (sr2lnkrtTuChAE I.B0 (I.shape nE)) i : ℕ) : ℤ) ≤ I.lim.word) := by
  have F := H.frontAt (nE := nE) (B0 := I.B0) (FTl := []) (OTl := []) hnc hη
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  let M := I.N ^ sr2lnkrtTuAsTSK L nc om η
  have hM : (M : ℤ) ≤ I.lim.word := by
    apply le_trans _ H.front_word
    apply Int.ofNat_le.mpr
    change M ≤ I.lim.space + 4000 * (4 * M^3)
    have : M ≤ M^3 := Nat.le_self_pow (by decide) _
    omega
  have hP : (I.PB : ℤ) ≤ I.lim.word := by
    apply le_trans _ H.front_word
    exact Int.ofNat_le.mpr (H.i_hPBsp.trans (Nat.le_add_right _ _))
  have hO : ((L.np - 1 : ℕ) : ℤ) ≤ I.lim.word := by
    apply le_trans _ H.hwide
    apply Int.ofNat_le.mpr
    apply le_trans _ (Nat.le_add_left _ _)
    apply le_trans _ (sr2lnkrtTuAsWP4_pb_ge _ _ _)
    exact (Nat.sub_le _ _).trans ((wide_parameters L nc om η).2.2.trans (Nat.lt_two_pow_self.le))
  have hE := (T.early H U hset hF hnc hη).le.trans B.i_hEDGPB
  have hc := U.hCLS.trans U.i_hEND
  have hn : I.split.nTag I.steps / I.split.nFam I.steps ≤ M := F.znI
  have hp : I.nP ≤ M := F.znPJ
  have he := B.i_hEDGPB
  have hd := B.nE_le H hnc hη
  have ht := H.small.1
  have h0 : ∀ i, ((sr2lnkrtTuAsTP13Ex0 I.N nE I.EDG CLS (I.split.nTag I.steps / I.split.nFam I.steps)
      I.nP (L.np - 1) i : ℕ) : ℤ) ≤ I.lim.word := by
    intro i
    unfold sr2lnkrtTuAsTP13Ex0
    split_ifs <;> omega
  refine ⟨fun i _ => h0 i, ?_⟩
  intro i _
  unfold sr2lnkrtTuAsTP13ExB
  split
  · exact (Int.ofNat_le.mpr hE).trans hP
  · exact h0 i


open Sr2lnkrtTuAsBldA

theorem finish_design (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc) :
    BldRKDes L nc (sr2lnkrtTuAsASMΛt L) (fx L nc om) ∧
    (fx L nc om).wb = sr2lnkrtTuWb6Body sr2lnkrtTuLayK (Wn L nc) (eT L nc om) (eE L nc om) (eP L nc om) ∧
    (fx L nc om).nb = sr2lnkrtTuNb6Body sr2lnkrtTuLayK (Wn L nc) (eT L nc om) (eE L nc om) (eP L nc om)
      (sr2lnkrtTuNxRlB (wr L nc 0) (wr L nc 1) (wr L nc 2) (sr2lnkrtTuAsASMΛt L) (sg L nc om).sig_WnT) :=
  ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

section
variable (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
  (hnc : 0 < nc) (hη : 0 < η) (tm : Sr2lnkrtTuAsASMBldHTimes)
  (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData)

abbrev FinishMask (U : I.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData) :=
  BldRYRec om (I.geo.nktNPos I.steps) I.lim (rkH I nE CLS) (I.shape nE) U.tau Dt.Q0d Dt.Λ Dt.ks Dt.dg Dt.Dm

/-- The four residual mask proofs can use a provisional size record.
They read values, not the timing fields being set here. -/
def finishSize (U : I.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData)
    (sz : sr2lnkrtTuAsWP6cSz) (R : FinishMask U Dt) : sr2lnkrtTuAsWP6cSz :=
  let Λ := Dt.Λ
  let ks := Dt.ks
  let x := I.steps * Λ.G * I.geo.Kc
  let p := ((sr2lnkreFA L nc).bs Λ I.steps I.geo.Kc ks).prod
  let tx := sr2lnkrtEdStTxT (x * 2) (x * 5) (sr2lnkreFA L nc).wl.length (sr2lnkreFT L nc).wl.length
    (sr2lnkreWm L nc) I.PA p
  let tk := sr2lnkrtEdStFxT (x * 2) (x * 5) (sr2lnkreFA L nc).wl.length (sr2lnkreFF L nc).wl.length
    (sr2lnkreWm L nc) I.PA p (sr2lnkreHY L nc).length
  let n := I.geo.nktNPos I.steps
  let g := R.toRc.sg
  let h := rkH I nE CLS
  let t := 40 + sr2lnkrtTuAsASMT6_tT g Λ ks Dt.Dm h n + sr2lnkrtTuAsASMT6_tE g Λ ks Dt.Dm h n +
    sr2lnkrtTuAsASMT6_tP g Λ ks Dt.Dm h n + 20
  let tn := sr2lnkrtTuChACnT n (bldRM_tNS R.toRc) n
  { sz with tX := tx + 600, tL := tx + 600, tK := tk + 600, tK1 := tk + 600, tB := 2 * tk + 700
            tR := 15 + sr2lnkrtTuNxCT n t n h.nR h.PV + 45, tN := 15 + tn + 45, tJ := 15 + (tn + 100) + 45 }

def finishHb (R : FinishMask U (bldWM_Dt B H U hnc hη tm sz F)) :
    let sz' := finishSize U (bldWM_Dt B H U hnc hη tm sz F) sz R
    let Dt := bldWM_Dt B H U hnc hη tm sz' F
    BldNXHb I nE CLS U Dt ×' BldRKTimes I Dt.Λ Dt.ks Dt.Q0d := by
  have w := H.finish_words hnc hη nE CLS
  exact ⟨⟨⟨⟨R.nu,R.Xz,R.hnu,R.Wm,R.w0,R.w1,R.w2,R.M,R.NT,R.NE,R.NP,R.NR⟩,w.1,w.2.1,w.2.2.1,w.2.2.2⟩,
    rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl⟩⟩

end
end
end Sr2lnkrtTuAsASMCase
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

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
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

open Sr2lnkrtTuAsBldA

theorem finish_hy (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc) :
    (sr2lnkreHY L nc).length ≤ (sr2lnkrfTab L nc om).length := by
  have ht (j : ℕ) : 0 < sr2lnkrfTL L nc j := by
    unfold sr2lnkrfTL
    apply Nat.mul_pos _ (by positivity)
    unfold sr2lnkrfTR
    split_ifs <;> first | exact Nat.factorial_pos _ | positivity
  have h (l : List ℕ) : l.length ≤ (l.flatMap fun j => List.ofFn fun i : Fin (sr2lnkrfTL L nc j) =>
      sr2lnkrfTS L nc om j i).length := by
    induction l with
    | nil => exact le_rfl
    | cons j l ih =>
      rw [List.length_cons, List.flatMap_cons, List.length_append, List.length_ofFn]
      have := ht j
      omega
  simpa only [sr2lnkreHY, List.length_map, List.length_range] using
    (show 2 * L.nb ≤ (sr2lnkrfTab L nc om).length from
      le_trans (show 2 * L.nb ≤ (List.range (6 * L.nb)).length by rw [List.length_range]; omega) (h _))

theorem finish_tdl {x y : ℕ} (h : x ≤ y) (p n l w : ℕ) :
    sr2lnkrexeTDL x p n l w ≤ sr2lnkrexeTDL y p n l w := by
  have hlog : Nat.log2 x ≤ Nat.log2 y := by
    by_cases hx : x = 0
    · subst x; exact Nat.zero_le _
    by_contra! hn
    have := (Nat.log2_lt (n := y) (by omega)).mp hn
    exact (not_lt_of_ge ((Nat.log2_self_le hx).trans h)) this
  have hm : (Nat.log2 x + 2) * (30 * Nat.log2 x + 700) ≤ (Nat.log2 y + 2) * (30 * Nat.log2 y + 700) :=
    Nat.mul_le_mul (by omega) (by omega)
  unfold sr2lnkrexeTDL sr2lnkrexmLdT srLog2Steps
  omega

theorem finish_first_five {x y hy tab : ℕ} (h : x ≤ y) (hl : hy ≤ tab) (n m a t f w p : ℕ) :
    let budget := 2 * sr2lnkrtEdStTxT n m a t w y p + 2 * sr2lnkrtEdStFxT n m a f w y p tab +
      2 * sr2lnkrtEdStTgT m a w y p + 1000
    sr2lnkrtEdStTxT n m a t w x p + 600 ≤ budget ∧
    sr2lnkrtEdStFxT n m a f w x p hy + 600 ≤ budget ∧
    2 * sr2lnkrtEdStFxT n m a f w x p hy + 700 ≤ budget := by
  have hd := finish_tdl h p m a w
  have ht : sr2lnkrtEdStTxT n m a t w x p ≤ sr2lnkrtEdStTxT n m a t w y p := by
    unfold sr2lnkrtEdStTxT sr2lnkrexeTE
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
  have hf : sr2lnkrtEdStFxT n m a f w x p hy ≤ sr2lnkrtEdStFxT n m a f w y p tab := by
    unfold sr2lnkrtEdStFxT sr2lnkrexeTE sr2lnkrtEdStFvT
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
  dsimp only
  omega

theorem finish_first_plan (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hnc : 0 < nc)
    (hη : 0 < η) (Ce : ℝ) (Ke Ne : ℕ)
    (J : Sr2lnkrtTuAsASMCase (planB (QE := QE) (m := m) (η := η) hset hF hnc hη Ce Ke Ne))
    (H : J.Ok) (Q : Sr2lnkrtTuAsTLFDat)
    (tt : BldRKTimes J (sr2lnkrtTuAsASMΛt L) J.geo.ks Q) :
    let sz := (planB (QE := QE) (m := m) (η := η) hset hF hnc hη Ce Ke Ne).sz J.N J.es
    Q.tX ≤ sz.tX ∧ Q.tK ≤ sz.tK ∧ Q.tB ≤ sz.tB ∧ Q.tL ≤ sz.tL ∧ Q.tK1 ≤ sz.tK1 := by
  have hx : J.PA ≤ sr2lnkrfdPkX L nc η J.N * J.N ^ sr2lnkreK0 L nc η :=
    (sr2lnkrfd_pk_sz hk hL nc om hnc hη.le H.hNall.2.1 H.pre rfl).hPA.trans
      (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ H.hNall.2.2.2))
  let Λ := sr2lnkrtTuAsASMΛt L
  have h := finish_first_five hx (finish_hy L nc om) (J.steps * Λ.G * J.geo.Kc * 2)
    (J.steps * Λ.G * J.geo.Kc * 5) (sr2lnkreFA L nc).wl.length (sr2lnkreFT L nc).wl.length
    (sr2lnkreFF L nc).wl.length (sr2lnkreWm L nc) ((sr2lnkreFA L nc).bs Λ J.steps J.geo.Kc J.geo.ks).prod
  exact ⟨tt.tX.le.trans h.1, tt.tK.le.trans h.2.1, tt.tB.le.trans h.2.2, tt.tL.le.trans h.1,
    tt.tK1.le.trans h.2.1⟩


structure FinishSeven (Q : Sr2lnkrtTuAsTLFDat) (sz : sr2lnkrtTuAsWP6cSz) : Prop where
  dw : Q.tDw ≤ sz.tDw
  mkx : Q.tMkx ≤ sz.tMkx
  mkt : Q.tMkt ≤ sz.tMkt
  cr : Q.tR ≤ sz.tR
  cj : Q.tJ ≤ sz.tJ
  wb : Q.tWb ≤ sz.tWb
  nb : Q.tNb ≤ sz.tNb

theorem finish_pin (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hnc : 0 < nc)
    (hη : 0 < η) (Ce : ℝ) (Ke Ne : ℕ)
    (J : Sr2lnkrtTuAsASMCase (planB (QE := QE) (m := m) (η := η) hset hF hnc hη Ce Ke Ne))
    (H : J.Ok) (U : J.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData)
    (tt : BldRKTimes J (sr2lnkrtTuAsASMΛt L) J.geo.ks Dt.Q0d)
    (hb : BldNXHb J nE CLS U Dt)
    (seven : FinishSeven Dt.Q0d ((planB (QE := QE) (m := m) (η := η) hset hF hnc hη Ce Ke Ne).sz J.N J.es))
    (ti : Dt.Tib = sr2lnkrtTuAsASMBldI_Tib (J.shape nE).nT) (zb : Dt.cfg.Zb = J.Ztail) :
    BldRE3Pin J nE Dt ∧ BldESz (planB (QE := QE) (m := m) (η := η) hset hF hnc hη Ce Ke Ne) J := by
  obtain ⟨hx,hk',hb',hl,hk1⟩ := finish_first_plan hset hF hnc hη Ce Ke Ne J H Dt.Q0d tt
  have hn : Dt.Q0d.tN ≤ Dt.Q0d.tJ := by rw [hb.tN,hb.tJ]; omega
  exact ⟨⟨hx,hk',hb',hl,hk1,seven.dw,seven.mkx,seven.mkt,seven.cr,hn.trans seven.cj,
    seven.cj,seven.wb,seven.nb,ti,zb⟩,⟨le_rfl,le_rfl,le_rfl,le_rfl⟩⟩

end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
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

def finishTm (U : I.EdgeData μ' CLS nE nT) (nw nn : ℕ) : Sr2lnkrtTuAsASMBldHTimes where
  mkT := fun _ => sr2lnktMk I.split I.steps
  dweV := fun _ idx =>
    sr2lnkrtTuAsTQwe I.split I.steps (I.split.fp I.steps I.φ) (I.fam.pv I.π) U.lst (idx / (3 * I.split.nBlk I.steps))
      (idx % (3 * I.split.nBlk I.steps))
  nbW := nw
  nbN := nn

variable (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (hnc : 0 < nc) (hη : 0 < η) (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz)
    (F0 : Sr2lnkrtTuAsASMBldBData) (T0 : ℕ)

def finishData : Sr2lnkrtTuAsASMBldBData :=
  let F00 : Sr2lnkrtTuAsASMBldBData := { F0 with Tb := T0 }
  let F1 : Sr2lnkrtTuAsASMBldBData :=
    { F00 with cj := fun τ => I.label.cJ τ
               rclv := (bldWM_Dt B H U hnc hη tm sz F00).rclB
               vofv := (bldWM_Dt B H U hnc hη tm sz F00).vofB
               jofv := fun τ j => ((I.label.jOf τ j).elim 0 fun j => j.val + 1) }
  let F2 : Sr2lnkrtTuAsASMBldBData :=
    { F1 with done0 := I.roDoneP B H U (bldWM_Dt B H U hnc hη tm sz F1)
              doneIB := I.roDoneIBP B H U (bldWM_Dt B H U hnc hη tm sz F1)
                (bldRL_nl (I.roG nE CLS) U.tau (I.shape nE) (bldWM_Dt B H U hnc hη tm sz F1).Q0d) }
  let F3 : Sr2lnkrtTuAsASMBldBData :=
    { F2 with Tfin := bldEA2_Tfin B H U (bldWM_Dt B H U hnc hη tm sz F2) }
  let Dt := bldWM_Dt B H U hnc hη tm sz F3
  { F3 with
    Tib := sr2lnkrtTuAsASMBldI_Tib (I.shape nE).nT
    cP := ⌈A.Ce⌉₊ + 21 + sr2lnkrtTuAsASMCpyC L nc om η
    cF := 125
    Zc := sr2lnkrtTuAsTP5Zc (sr2lnkrtTuAsWP4bC L nc η) I.N (sr2lnkraE S L η I.N I.es)
    Y1 := sr2lnkrtTuAsTP5Y I.N
    Q0 := sr2lnkrtTuAsWP6Q0 (A.Ysz I.N I.es)
    nU := sr2lnkrtTuFiIB I.label I.label.nT
    nSE := sr2lnkrtTuFeRB I.label I.label.nT
    nSL := sr2lnkrtTuFeSB I.label I.label.nT
    nE2 := (bldRPpl B H U Dt).nE
    mE := (sr2lnkrtTuElList (Sr2lcRd.ofCsr (B.csr1 H))
      (sr2lnkrtTuFiIt (bldRPpl B H U Dt).lab (bldRPpl B H U Dt).sh (bldRPpl B H U Dt).lab.nT)
      (sr2lnkrtTuFiIB (bldRPpl B H U Dt).lab (bldRPpl B H U Dt).lab.nT)).length
    mL := (sr2lnkrtTuLlList (B.csr1 H) (bldRPpl B H U Dt).π (bldRPpl B H U Dt).F I.ξ
      (sr2lnkrtTuAsWP7cPsi I.ξ (bldRPpl B H U Dt).F.nCls)
      (sr2lnkrtTuFeEnt (bldRPpl B H U Dt).lab (sr2lnkrtTuAsWP7eXs (bldRPpl B H U Dt)) (bldRPpl B H U Dt).nE
        (bldRPpl B H U Dt).R0 (bldRPpl B H U Dt).nLm (bldRPpl B H U Dt).cZ)).length
    nI := I.numI
    cR := I.label.cR
    cJ := I.label.cJ
    nT2 := I.label.nT
  }

theorem finishData_ok (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') :
    let Dt := bldWM_Dt B H U hnc hη tm sz (finishData B H U hnc hη tm sz F0 T0)
    Dt.done0 = I.roDoneP B H U Dt ∧
    Dt.doneIB = I.roDoneIBP B H U Dt (bldRL_nl (I.roG nE CLS) U.tau (I.shape nE) Dt.Q0d) ∧
    BldEA2Pin B H U Dt ∧ Dt.cfg.Zb = I.Ztail ∧ Dt.Tb = T0 ∧
    Dt.Tib = sr2lnkrtTuAsASMBldI_Tib (I.shape nE).nT ∧ BldREPin B H U Tl Dt hnc hη := by
  exact ⟨rfl, rfl, ⟨fun _ => rfl, rfl, rfl, fun _ _ => rfl, rfl⟩, rfl, rfl, rfl,
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

def finishJoint (R : FinishMask U (bldWM_Dt B H U hnc hη tm sz F0)) :
    let sz' := finishSize U (bldWM_Dt B H U hnc hη tm sz F0) sz R
    let F := finishData B H U hnc hη tm sz' F0 T0
    let Dt := bldWM_Dt B H U hnc hη tm sz' F
    BldNXHb I nE CLS U Dt ×' BldRKTimes I Dt.Λ Dt.ks Dt.Q0d := by
  have w := H.finish_words hnc hη nE CLS
  exact ⟨⟨⟨⟨R.nu,R.Xz,R.hnu,R.Wm,R.w0,R.w1,R.w2,R.M,R.NT,R.NE,R.NP,R.NR⟩,w.1,w.2.1,w.2.2.1,w.2.2.2⟩,
    rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl⟩⟩

open Sr2lnkrtTuAsBldA
def finishRE (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hnc : 0 < nc)
    (hη : 0 < η) (Ce : ℝ) (Ke Ne : ℕ)
    (J : Sr2lnkrtTuAsASMCase (planB (QE := QE) (m := m) (η := η) hset hF hnc hη Ce Ke Ne))
    (B : J.Loaded r μ' CLS nE nT) (H : J.Ok) (U : J.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (tm : Sr2lnkrtTuAsASMBldHTimes)
    (sz : sr2lnkrtTuAsWP6cSz) (F0 : Sr2lnkrtTuAsASMBldBData) (T0 : ℕ)
    (R : FinishMask U (bldWM_Dt B H U hnc hη tm sz F0)) :
    let sz' := finishSize U (bldWM_Dt B H U hnc hη tm sz F0) sz R
    let F := finishData B H U hnc hη tm sz' F0 T0
    let Dt := bldWM_Dt B H U hnc hη tm sz' F
    FinishSeven Dt.Q0d ((planB (QE := QE) (m := m) (η := η) hset hF hnc hη Ce Ke Ne).sz J.N J.es) →
    BldRE3AtCP B H U Tl Dt hnc hη → BldRE3AtP B H U Tl Dt hnc hη := by
  intro sz' F Dt seven a
  have pin := finishData_ok B H U hnc hη tm sz' F0 T0 Tl
  let z := finishJoint B H U hnc hη tm sz F0 T0 R
  have p := finish_pin hset hF hnc hη Ce Ke Ne J H U Dt z.2 z.1 seven
    pin.2.2.2.2.2.1 pin.2.2.2.1
  exact ⟨p.2, pin.2.2.2.2.2.2, p.1, a⟩

end
end Sr2lnkrtTuAsASMCase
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
# BLDFIN a: constructed shared choices (steps 1-2, `NR` of step 3) for the single complete run

Agent BLDFIN, 2026-12-25. No existing file edited. Companion obstruction: `ModSr2LayNestedKindRamTuAsASMBldFinB`.

## TABLE
| item | status | note |
|---|---|---|
| `finishNw z`, `finishNn z` | CONSTRUCTED | `nbW`, `nbN` of `tm := finishTm U (finishNw z) (finishNn z)`, `z := I.shape nE`: max of the three lower bounds of `FNumM` (`nW*tot`, `nW`, `tot`); `finishNw_ge`, `finishNn_ge` |
| `FinishDwNum`, `finishTDw` | CONSTRUCTED | the exact `tDw` demanded by `BldKDDweR.htie0` at the real design tables, `Lt`, the Dw-stage `Dm := Dm_pl = PkX N^K0 2^reWm` (2026-12-25: was the digit sum, which fails `W5B.fdD`); free numerals `X wm Rm` (their `FNumD`, `hX`, `hmem` constraints stay with the Dw producer) |
| `finishInv0 I` | CONSTRUCTED | `inv0 k` = 1-based index of the `j` with `pv (pi j) = k % nPv`, `j / nP = k / nPv` (the `hinv` of `ChBJofSV_eq`) for `F0.inv0` |
| `finishMw I` | CONSTRUCTED | `M := 4000*(4*(N^TSK)^3)`, `<= lim.word` by `front_word` |
| `NT NE NP` | OBSTRUCTION | `BldFinB.finishMask_empty` |
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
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
/-- `nb` of the WB stage: the max of the three lower bounds of `FNumM` (`nW*totW`, `nW`, `totW`). -/
def finishNw (z : Sr2lnkrtTuSz) : ℕ := max (z.nW * z.totW) (max z.nW z.totW)
def finishNn (z : Sr2lnkrtTuSz) : ℕ := max (z.nW * z.totN) (max z.nW z.totN)

theorem finishNw_ge (z : Sr2lnkrtTuSz) : z.nW * z.totW ≤ finishNw z ∧ z.nW ≤ finishNw z ∧ z.totW ≤ finishNw z := by
  unfold finishNw; omega
theorem finishNn_ge (z : Sr2lnkrtTuSz) : z.nW * z.totN ≤ finishNn z ∧ z.nW ≤ finishNn z ∧ z.totN ≤ finishNn z := by
  unfold finishNn; omega

theorem finish_nbs_le (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (hnc : 0 < nc) (hη : 0 < η) :
    finishNw (I.shape nE) ≤ I.Zfront ∧ finishNn (I.shape nE) ≤ I.Zfront := by
  have F := H.frontAt (nE := nE) (B0 := I.B0) (FTl := []) (OTl := []) hnc hη
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  have h3 : ∀ {x}, x ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η → x ≤ I.Zfront :=
    fun hx => sr2lnkrtTuAsB4_le F.one hx
  have hm : ∀ {x}, x ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η → x * (I.shape nE).nW ≤ I.Zfront :=
    fun hx => sr2lnkrtTuAsB4_mul3c F.one hx F.znB
  have hnW : (I.shape nE).nW ≤ I.Zfront := by simpa only [one_mul] using hm F.one
  refine ⟨?_, ?_⟩
  · unfold finishNw
    refine max_le ?_ (max_le hnW (h3 F.zW))
    rw [Nat.mul_comm]; exact hm F.zW
  · unfold finishNn
    refine max_le ?_ (max_le hnW (h3 F.zN))
    rw [Nat.mul_comm]; exact hm F.zN

/-- Free numerals of the Dw (donor-word) stage record. -/
structure FinishDwNum where
  X : ℕ
  wm : ℕ
  Rm : ℕ

/-- The exact `tDw` the Dw producer demands (`BldKDDweR.htie0`) at the real design tables, `Λt`, the real digit sum `Dm`
and the numerals `n`. -/
def finishTDw (I : Sr2lnkrtTuAsASMCase A) (nE CLS : ℕ) (n : FinishDwNum) : ℕ :=
  sr2lnkrtTuChADwTD (sr2lnkreFV L nc) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkreFF L nc)
    (sr2lnkrtTuChADwΛ (sr2lnkrtTuAsASMΛt L) (3 + (sr2lnkrtTuHvL (rkH I nE CLS) 0 0 0).length + 5))
    (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc) (sr2lnkreHY L nc)
    I.steps I.geo.Kc (fun g => I.geo.ks g) n.X n.wm
    (sr2lnkrfdPkX L nc η I.N * I.N ^ sr2lnkreK0 L nc η * 2 ^ sr2lnkreWm L nc) n.Rm (I.split.nBlk I.steps)
  + 2 * sr2lnkrexmLdT ((I.shape nE).nE * (I.shape nE).nW) (I.shape nE).nW + 2000

/-- `inv0` : the INV table (`INV + s * nPv + a` holds the 1-based index of the unique `j` with `π j = a` in slot `s`). -/
def finishInv0 (I : Sr2lnkrtTuAsASMCase A) : ℕ → ℕ := fun k =>
  ((List.finRange I.numJ).find? fun j => decide ((I.fam.pv I.π j).val = k % I.fam.nPv ∧ j.val / I.nP = k / I.fam.nPv)).elim 0
    fun j => j.val + 1

theorem finish_wr_le (I : Sr2lnkrtTuAsASMCase A) (k : ℕ) (hk3 : k < 3) : ∀ y ∈ Sr2lnkrtTuAsBldA.wr L nc k, y ≤ sr2lnkrfdWm L nc := by
  intro y hy
  rw [← Sr2lnkrtTuAsBldA.wr_eq hk hL nc om η I.N I.es k] at hy
  unfold sr2lnkrtTuAsASMT6_wr at hy
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hy
  have hg' : g < L.nb := by
    have := List.mem_range.1 hg
    rwa [sr2lnks_G] at this
  exact sr2lnkrfd_nktWd_le (η := η) (N := I.N) (es := I.es) hk hL nc om g k hg' hk3

theorem finish_wr_len (L : Sr2LaySpec) (nc k : ℕ) : (Sr2lnkrtTuAsBldA.wr L nc k).length = L.nb := by
  unfold Sr2lnkrtTuAsBldA.wr; simp

/-- The size of the mask words: `M0 = N ^ TSK`. The one numeral `Mw = 4000 * (4 * M0^3)` of the NR record. -/
def finishMw (I : Sr2lnkrtTuAsASMCase A) : ℕ := 4000 * (4 * (I.N ^ sr2lnkrtTuAsTSK L nc om η) ^ 3)

theorem finish_NR (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η)
    (S0 : BldBStart I r μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData) (hΛ : Dt.Λ = sr2lnkrtTuAsASMΛt L) :
    Sr2lnkrtTuChAMkR I.lim.word Dt.Λ (rkH I nE CLS).t (rkH I nE CLS).Kc (rkH I nE CLS).nB
      (Sr2lnkrtTuAsBldA.wr L nc 0) (Sr2lnkrtTuAsBldA.wr L nc 1) (Sr2lnkrtTuAsBldA.wr L nc 2)
      (finishMw I) (Sr2lnkrtTuAsBldA.sg L nc om).sig_WnT (I.geo.nktNPos I.steps) (bldWM_Wm L nc)
      (sr2lnkrfdWm L nc) (sr2lnkrfdWm L nc) (sr2lnkrfdWm L nc) := by
  have F := H.frontAt (nE := nE) (B0 := I.B0) (FTl := []) (OTl := []) hnc hη
    (le_refl (sr2lnkrfdWm L nc)) (le_refl (sr2lnkrfdWm L nc)) (le_refl (sr2lnkrfdWm L nc)) (Nat.zero_le _) (Nat.zero_le _)
  set M0 := I.N ^ sr2lnkrtTuAsTSK L nc om η with hM0def
  have hp : 2 ^ I.geo.nktNPos I.steps ≤ M0 :=
    (sr2lnkrtTuAsB4_pow_npos hk hL nc om hnc hη.le H.hNall.2.1 H.pre.dom).trans
      (Nat.pow_le_pow_right H.hNall.2.2.2 (by unfold sr2lnkrtTuAsTSK sr2lnkrtTuAsB4K; omega))
  have hNn : I.geo.nktNPos I.steps ≤ M0 := (Nat.lt_two_pow_self (n := I.geo.nktNPos I.steps)).le.trans hp
  have hWn1 := bldNX_Wn1 (om := om) nE CLS H hnc hη
  have hnW1 := bldNX_nW1 (om := om) H hnc hη S0
  have hNx := bldNX_hNx (nE := nE) (om := om) CLS H hnc hη
  have hWnN : (Sr2lnkrtTuAsBldA.sg L nc om).sig_WnT ≤ I.geo.nktNPos I.steps := by
    rw [← hNx]; exact Nat.le_mul_of_pos_left _ hnW1
  have hG : Dt.Λ.G = L.nb := by
    have := bldRB_hG (I := I) (nc := nc) (η := η) Dt hΛ
    rw [this]; exact sr2lnks_G L (sr2lnkpN L nc) nc η I.N I.es
  have hGM : Dt.Λ.G ≤ M0 := by rw [hΛ]; exact F.zG
  have hG1 : 1 ≤ Dt.Λ.G := by rw [hG]; exact hL.nb_pos
  have hM3 : M0 ≤ M0 ^ 3 := Nat.le_self_pow (by decide) _
  have hM1 : 1 ≤ M0 := F.one
  have hWm : bldWM_Wm L nc ≤ M0 := by
    have := F.z2wm
    unfold bldWM_Wm; exact this
  have hpW : 2 ^ (Sr2lnkrtTuAsBldA.sg L nc om).sig_WnT ≤ M0 :=
    (Nat.pow_le_pow_right (by decide) hWnN).trans hp
  have hfd : sr2lnkrfdWm L nc ≤ M0 := (Nat.lt_two_pow_self (n := sr2lnkrfdWm L nc)).le.trans F.z2wm
  have hKc : (rkH I nE CLS).Kc ≤ M0 := F.zKc
  have hw : ((finishMw I : ℕ) : ℤ) ≤ I.lim.word :=
    (Int.ofNat_le.mpr (Nat.le_add_left _ _)).trans H.front_word
  have hnB : (rkH I nE CLS).nB = (rkH I nE CLS).t * Dt.Λ.G * (rkH I nE CLS).Kc := by
    rw [hG]
    show I.split.nBlk I.steps = I.steps * L.nb * I.geo.Kc
    have : I.split.nBlk I.steps = I.steps * sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η I.N I.es) * I.geo.Kc := rfl
    rw [this, sr2lnks_G]
  have hMw : finishMw I = 4000 * (4 * M0 ^ 3) := by unfold finishMw; rw [hM0def]
  have hmW : ∀ x, x ≤ M0 → x ≤ finishMw I := fun x hx => by
    rw [hMw]; omega
  have hlen : ∀ k, (Sr2lnkrtTuAsBldA.wr L nc k).length ≤ M0 := fun k => by
    rw [finish_wr_len]; omega
  have h2w : 2 ^ sr2lnkrfdWm L nc ≤ M0 := F.z2wm
  refine ⟨hnB, hw, hG1, hWn1, hmW _ hNn, ?_, finish_wr_le I 0 (by decide), finish_wr_le I 1 (by decide),
    finish_wr_le I 2 (by decide), le_rfl, le_rfl, le_rfl, ?_, ?_, ?_⟩
  · rw [hMw]; unfold bldWM_Wm at *; have := hlen 0; omega
  · rw [hMw]; have := hlen 0; omega
  · rw [hMw]; have := hlen 1; omega
  · rw [hMw]; have := hlen 2; omega
end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDFIN b: OBSTRUCTION: `BldRYRec` (hence `BldNXHb`, `BldFinalResAtMY'`, `BldFinalResMY'`) is uninhabited

Agent BLDFIN, 2026-12-25. No existing file edited. Cause: `BldRYRec.NT/NE/NP` state `ChAMkT/ChAMkE` at the CANONICAL sig record
`Sr2lnkrtTuAsBldA.sg L nc om = WP5dSig L nc om (BldA.nu L nc)`, whose numerics are the constants of `BldA.nu`:
`J = 0`, `Rm = 0`, `X = 0`, `M = sr2lnkrmM L.nb`, `Wm = wm = wm0 = wm1 = wy = sr2lnkreWm L nc` (`sg_numerics`, all `rfl`).
(`BldA.nu` doc: "only `Wn` enters code"; that is true for the code `eT/eE/eP`, but NOT for the Props `ChAMkT/E`, nor for the
times `ASMT6_tT/tE/tP`, which read the numerics.)

## TABLE (first unsatisfied inequality of each mask record, canonical numerics, any `qf` with `TFBV`, e.g. `U.qf` (`tfbv_qf`))
| field | actual left | actual right | status |
|---|---|---|---|
| `NT.hJ` | `6 * Lam.G + 4` | `sig_JT = 0` | FALSE outright (`finishMask_empty`, omega) |
| `NE.hJ` | `6 * Lam.G + 4` | `sig_JE = 0` | FALSE outright |
| `NP.hJ` | `6 * Lam.G + 4` | `sig_JP = 0` | FALSE outright |
| `NT.hxX` | `xv tau` (class values, `<= nW*..`) | `sig_XT = 0` | false unless all `xv = 0` |
| `NT.hM0` | `2^wm0 + wm0 + |WM0| + 6G + 12 + FR + nB*(nT+nF) + Dm + nT + nF + nB` | `sig_MT = sr2lnkrmM L.nb` (N-free constant) | false for large `N` (`FR`, `nB*(nT+nF)` grow with `N`) |
| `NT.hM1` | `2^wm1 + wm1 + |WM1| + 6G + 12 + 2*nB + 1` | `sig_MT` | false for large `N` |
| `NT.HT` | `EdXTB Tab Meta J Dm Wm Rm M` at `J = Rm = 0` | | not provable (`J = 0`) |
`NR` is NOT affected (`finish_NR`, `ModSr2LayNestedKindRamTuAsASMBldFinA`): its numerics `M Wm w0 w1 w2` are fields of `BldRYRec`.

## REPAIR (needs main; in-place fix of a provably false statement, consumers: RYc, NX3a, NX3b, NX3c, Finish, Budget(no), Joint)
Make the sig numerics fields chosen by the producer: add to `BldRYRec` a record `nu : Sr2lnkrtTuAsWP5dNum` with `nu.Wn = Wn L nc`
(or the 8 numerics `J Rm X wm wm0 wm1 wy Ms Wms`), define `Rc.sg := WP5dSig L nc om nu`; then
(1) `NT/NE/NP` mention `Rc.sg` (not `BldA.sg`) numerics (J, M, Rm, X, wm.. now free: choose `J := 6G+4`, `X, Ms, Rm, wm* := ` word-size bounds);
(2) `BldRKTimes'.tR`, `BldNXHb.tR`, `finishSize.tR` use `ASMT6_tT/tE/tP (R.toRc.sg)` instead of `(BldA.sg L nc om)` (they read the numerics);
(3) `hwbE/hnbE/hwbB/hnbB`, `eT eE eP` are unchanged up to `rfl` (they read only the tables and `sig_WnT = Wn`).
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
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

theorem shape_nT (U : I.EdgeData μ' CLS nE nT) : (I.shape nE).nT = nT := U.nT_eq
theorem shape_nE : (I.shape nE).nE = nE := rfl

/-- The representative `U.qf` is a legal `TFBV` argument (so the quantified mask statements cannot be vacuous). -/
theorem tfbv_qf (U : I.EdgeData μ' CLS nE nT) : sr2lnkrtTuAsTFBV (I.shape nE) U.tau U.qf := by
  rw [sr2lnkrtTuAsTFBV, shape_nT U, shape_nE]
  exact ⟨fun τ hτ => ⟨(U.last_write τ hτ).1, (U.last_write τ hτ).2.1⟩, fun τ hτ => U.qf_zero τ hτ⟩

-- BLDMJ: `canonicalNT_false` removed (`ChAMkT.hJ` is now `6 * Λ.G ≤ J`).
end
end Sr2lnkrtTuAsASMCase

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
# BLDFIN2 a: the mask record `FinishMask` (step 3 of finish_1225): all numeric atoms, and the one obstruction (`hdD` at `Dm`)

Agent BLDFIN2, 2026-12-25. `M0 := N^TSK`; records generic in the value bound `X` (`nTag, nFam <= X <= Zfront`); real run
`nu := bldMJ_nu L nc om lim.space Xm`, `Xz := Xm := N^Ka` (`fin2_Xm`; `Xm <= PkX * N^K0` = the plan's mask `X`, so the plan's
`tTs/tEs/tPs` dominate the real mask times; `Xz := Zfront` would exceed them).

## OBSTRUCTION (found and REPAIRED in place, BLDFIN2 resume; backups `/tmp/asmBLDFIN2bak/`)
`BldRYRec.NT.hdD` at `Dt := bldWM_Dt ..`, `qf := U.qf` (`tfbv_qf`), `τ < nT`, all `j`:
LEFT  `incSplitDigit ((sr2lnkreFT L nc).bs (Λt L) I.steps I.geo.Kc (fun g => I.geo.ks g)) (I.split.tagIx I.steps (rkAf U U.qf τ)) j`
(= the `j`-th `(tg,ch)` field of the representative's pool word, `< 2^w`), RIGHT `Dt.Dm = (sr2lcDigits I.φ).sum` (`bldRD_Dt1`).
Same for `NE.hdD` (family digits times `2^yi`) and `NP.hdD` (`lv`).
REPAIR (APPLIED, approved by main): `bldRD_Dt1.Dm := (sr2lcDigits I.φ).sum + 2 ^ sr2lnkreWm L nc * 2 ^ sr2lnkreWm L nc`
(`bldRD_hDm`: `le_add_right`; `finishTDw` argument likewise). Then `fin2_mask .. rfl rfl rfl (Nat.le_add_left _ _) hhi` with
`hhi` from `fin2_digits_le` + `(2^wm)^2 <= M0^2` closes `FinishMask` with no residual (`fin2_hdT/hdE` prove `hdD` for every value).
Times read `Dm` only through `LdT Dm Rm` (logarithmic).
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
namespace APSPResearch.Modular.SharedRows
open Light
namespace Sr2lnkrtTuAsASMCase
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}

/-- The cell part of the space: `c * N^K <= D` for `c <= 2^(S+6)`, `K <= WideK`. -/
theorem fin2_pbD (H : I.Ok) {c x K : ℕ} (hx : x ≤ I.N ^ K) (hc : c ≤ 2 ^ (sr2lnkrtTuAsWP4eS L nc η + 6))
    (hK : K ≤ sr2lnkrtTuAsASMWideK L nc om η) : c * x ≤ I.D := by
  have h := sr2lnkre_pb_ge_mul (numR := I.numR) (numI := I.numI) (numJ := I.numJ) (w := I.w) hx hc hK
  unfold D sr2lnkrtTuAsASMSpaceD sr2lnkrtTuAsWP4Need sr2lnkraAdd sr2lnkrtTuAsWP4Own
  exact h.trans ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))

theorem fin2_N2 (H : I.Ok) (hnc : 0 < nc) : 2 ≤ I.N := by
  have hN := H.hNall.2.1
  have hbp : 0 < sr2lnkBp L nc := Nat.mul_pos hnc (Nat.mul_pos (sr2lnkM_pos L) (sr2lnkQ_pos L))
  exact le_trans (by
    have : 1 ≤ sr2lnkK L * sr2lnkBp L nc := Nat.mul_pos (sr2lnkK_pos L) hbp
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right two_pos this) hN

/-- `64 * M0^9 <= D` (`M0 = N^TSK`). -/
theorem fin2_D9 (H : I.Ok) : 64 * (I.N ^ sr2lnkrtTuAsTSK L nc om η) ^ 9 ≤ I.D := by
  rw [← pow_mul]
  apply fin2_pbD H le_rfl
  · exact (show 64 ≤ 2 ^ 6 by decide).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  · unfold sr2lnkrtTuAsASMWideK; omega

theorem fin2_TbK0 (H : I.Ok) (hnc : 0 < nc) :
    sr2lnkreTbK L nc om 0 + sr2lnkreTbW L nc om ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η := by
  have h2 := fin2_N2 H hnc
  have : sr2lnkreTbK L nc om 0 + sr2lnkreTbW L nc om ≤ sr2lnkrtTuAsTSK L nc om η := by
    unfold sr2lnkrtTuAsTSK; omega
  exact this.trans (sr2lnkrtTuAsTS_pow_ge h2)

theorem fin2_space (H : I.Ok) : I.lim.space = I.PB + I.D := H.hlim

theorem fin2_FR (H : I.Ok) : I.FR ≤ I.PB := by
  have := H.hfr
  unfold PB; omega

theorem fin2_sw (H : I.Ok) : (I.lim.space : ℤ) ≤ I.lim.word :=
  le_trans (by exact_mod_cast Nat.le_add_right _ _) H.front_word


/-- All atoms `<= M0`, in the concrete names of the mask records. -/
structure Fin2At (I : Sr2lnkrtTuAsASMCase A) (M : ℕ) : Prop where
  M2 : 2 ≤ M
  G : L.nb ≤ M
  t : I.steps ≤ M
  Kc : I.geo.Kc ≤ M
  nTg : I.split.nTag I.steps ≤ M
  nF : I.split.nFam I.steps ≤ M
  nB : I.split.nBlk I.steps ≤ M
  p2w : 2 ^ sr2lnkreWm L nc ≤ M
  lT : (sr2lnkreFT L nc).wl.length ≤ M
  pT : ((sr2lnkreFT L nc).bs (sr2lnkrtTuAsASMΛt L) I.steps I.geo.Kc (fun g => I.geo.ks g)).prod ≤ M
  pF : ((sr2lnkreFF L nc).bs (sr2lnkrtTuAsASMΛt L) I.steps I.geo.Kc (fun g => I.geo.ks g)).prod ≤ M
  Nn : I.geo.nktNPos I.steps ≤ M
  p2Wn : 2 ^ Sr2lnkrtTuAsBldA.Wn L nc ≤ M
  Wn : Sr2lnkrtTuAsBldA.Wn L nc ≤ I.geo.nktNPos I.steps
  Tb : sr2lnkreTbK L nc om 0 + sr2lnkreTbW L nc om ≤ M

theorem fin2_at (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) (S0 : BldBStart I r μ' CLS nE nT) :
    Fin2At (L := L) (om := om) I (I.N ^ sr2lnkrtTuAsTSK L nc om η) := by
  have F := H.frontAt (nE := nE) (B0 := I.B0) (FTl := []) (OTl := []) hnc hη
    (wm := sr2lnkreWm L nc) (wmV := 0) (wf := 0)
    (Nat.le_add_right _ _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  have hp : 2 ^ I.geo.nktNPos I.steps ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η :=
    (sr2lnkrtTuAsB4_pow_npos hk hL nc om hnc hη.le H.hNall.2.1 H.pre.dom).trans
      (Nat.pow_le_pow_right H.hNall.2.2.2 (by unfold sr2lnkrtTuAsTSK sr2lnkrtTuAsB4K; omega))
  have hNn : I.geo.nktNPos I.steps ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η :=
    (Nat.lt_two_pow_self (n := I.geo.nktNPos I.steps)).le.trans hp
  have hnW1 := bldNX_nW1 (om := om) H hnc hη S0
  have hNx := bldNX_hNx (nE := nE) (om := om) CLS H hnc hη
  have hWnN : Sr2lnkrtTuAsBldA.Wn L nc ≤ I.geo.nktNPos I.steps := by
    rw [← hNx]; exact Nat.le_mul_of_pos_left _ hnW1
  exact ⟨bldRK_M2 H hnc, F.zG, F.zt, F.zKc, F.znTg, F.znF, F.znB, F.z2wm, F.zlT, F.zpT,
    bldRQ_hpF H hnc hη rfl rfl, hNn, (Nat.pow_le_pow_right (by decide) hWnN).trans hp, hWnN, fin2_TbK0 H hnc⟩


theorem fin2_pows {M : ℕ} (h : 2 ≤ M) :
    M ≤ M ^ 2 ∧ M ^ 2 ≤ M ^ 3 ∧ M ^ 3 ≤ M ^ 8 ∧ M ^ 8 ≤ M ^ 9 ∧ 16 * M ≤ M ^ 9 ∧ 1 ≤ M := by
  have h1 : 1 ≤ M := by omega
  have a : ∀ k, M ^ k ≤ M ^ (k+1) := fun k => Nat.pow_le_pow_right h1 (by omega)
  refine ⟨by simpa using a 1, a 2, Nat.pow_le_pow_right h1 (by omega), a 8, ?_, h1⟩
  have : 16 ≤ M ^ 8 := ((show 16 = 2 ^ 4 by rfl) ▸ Nat.pow_le_pow_left h 4).trans (Nat.pow_le_pow_right h1 (by omega))
  calc 16 * M ≤ M ^ 8 * M := Nat.mul_le_mul_right _ this
    _ = M ^ 9 := by ring

/-- The cell facts of the mask records (`M0 = N^TSK`, any `Dm <= M0^4`). -/
theorem fin2_cells (H : I.Ok) (P : Fin2At (L := L) (om := om) I (I.N ^ sr2lnkrtTuAsTSK L nc om η)) {Dm : ℕ}
    (hDm : Dm ≤ (I.N ^ sr2lnkrtTuAsTSK L nc om η) ^ 8) {l : ℕ} (hl : l ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η) :
    sr2lnkreTbK L nc om Dm + (sr2lnkreTbW L nc om + 2 ^ sr2lnkreWm L nc + 1) ≤ I.lim.space ∧
    2 ^ sr2lnkreWm L nc + sr2lnkreWm L nc + l + 6 * L.nb + 12 + I.FR +
      I.split.nBlk I.steps * (I.split.nTag I.steps + I.split.nFam I.steps) + Dm +
      I.split.nTag I.steps + I.split.nFam I.steps + I.split.nBlk I.steps ≤ I.lim.space ∧
    2 ^ sr2lnkreWm L nc + sr2lnkreWm L nc + l + 6 * L.nb + 12 + 2 * I.split.nBlk I.steps + 1 ≤ I.lim.space ∧
    I.geo.nktNPos I.steps + Sr2lnkrtTuAsBldA.Wn L nc + I.geo.Kc + 3 * L.nb +
      16 * (sr2lnkreTbW L nc om + 2 ^ sr2lnkreWm L nc + 1 + 2 ^ Sr2lnkrtTuAsBldA.Wn L nc + 4) +
      Sr2lnkrtTuAsBldA.Wn L nc + 8 ≤ I.lim.space ∧
    2 ^ sr2lnkreWm L nc + sr2lnkreWm L nc + 1 ≤ I.lim.space ∧
    2 * L.nb + 2 ≤ I.lim.space ∧ Dm ≤ I.lim.space ∧ l ≤ I.lim.space ∧ l ≤ I.Zfront := by
  set M := I.N ^ sr2lnkrtTuAsTSK L nc om η with hM
  obtain ⟨p2, p3, p4, p5, p16, p1⟩ := fin2_pows P.M2
  have hD := fin2_D9 (L := L) (om := om) H
  rw [← hM] at hD
  have hsp := fin2_space H
  have hFR := fin2_FR H
  have hTbK := sr2lnkrfdPc_tbK_le L nc om Dm
  have hwm : sr2lnkreWm L nc ≤ M := (Nat.lt_two_pow_self).le.trans P.p2w
  have hb1 : I.split.nBlk I.steps * (I.split.nTag I.steps + I.split.nFam I.steps) ≤ M * (M + M) :=
    Nat.mul_le_mul P.nB (Nat.add_le_add P.nTg P.nF)
  have hb2 : (Dm + 1) * sr2lnkreTbK L nc om 0 ≤ (M ^ 8 + 1) * M :=
    Nat.mul_le_mul (by omega) (by have := P.Tb; omega)
  have e1 : M * (M + M) = 2 * M ^ 2 := by ring
  have e2 : (M ^ 8 + 1) * M = M ^ 9 + M := by ring
  have hZ : I.Zfront = 4 * M ^ 3 := rfl
  rw [e1] at hb1; rw [e2] at hb2
  have := P.Tb; have := P.G; have := P.Kc; have := P.nTg; have := P.nF; have := P.nB; have := P.p2w
  have := P.Nn; have := P.p2Wn; have := P.Wn
  rw [hsp, hZ]
  generalize I.split.nBlk I.steps * (I.split.nTag I.steps + I.split.nFam I.steps) = b at *
  generalize (Dm + 1) * sr2lnkreTbK L nc om 0 = c at *
  generalize M ^ 9 = Q5 at *
  generalize M ^ 8 = Q4 at *
  generalize M ^ 3 = Q3 at *
  generalize M ^ 2 = Q2 at *
  generalize 2 ^ sr2lnkreWm L nc = w at *
  generalize 2 ^ Sr2lnkrtTuAsBldA.Wn L nc = w2 at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega


/-- `hWD` of the mask records (`X := Zfront`), any radix family `F` with `nk = 2`, `|wl| <= M0`, `prod <= M0`. -/
theorem fin2_hWD (H : I.Ok) (P : Fin2At (L := L) (om := om) I (I.N ^ sr2lnkrtTuAsTSK L nc om η)) {F : Sr2lnkrexrF}
    (hnk : F.nk = 2) (hl : F.wl.length ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η)
    (hp : (F.bs (sr2lnkrtTuAsASMΛt L) I.steps I.geo.Kc (fun g => I.geo.ks g)).prod ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η) :
    ((16 * (sr2lnkrexrB (I.steps * (sr2lnkrtTuAsASMΛt L).G * I.geo.Kc * F.nk) I.geo.Kc (sr2lnkrtTuAsASMΛt L).G F.nk
      F.wl.length (sr2lnkreWm L nc) + I.steps * (sr2lnkrtTuAsASMΛt L).G * I.geo.Kc * F.nk +
      I.steps * (sr2lnkrtTuAsASMΛt L).G * I.geo.Kc + I.steps * (sr2lnkrtTuAsASMΛt L).G + I.steps +
      (F.bs (sr2lnkrtTuAsASMΛt L) I.steps I.geo.Kc (fun g => I.geo.ks g)).prod + I.Zfront + 4) : ℕ) : ℤ) ≤ I.lim.word := by
  set M := I.N ^ sr2lnkrtTuAsTSK L nc om η with hM
  obtain ⟨p2, p3, p4, p5, p16, p1⟩ := fin2_pows P.M2
  have hw := H.front_word
  have hwm : sr2lnkreWm L nc ≤ M := (Nat.lt_two_pow_self).le.trans P.p2w
  have hG : (sr2lnkrtTuAsASMΛt L).G = L.nb := rfl
  rw [hnk, hG]
  have h2 : I.steps * L.nb ≤ M ^ 2 := by rw [sq]; exact Nat.mul_le_mul P.t P.G
  have h3 : I.steps * L.nb * I.geo.Kc ≤ M ^ 3 := by
    rw [pow_succ]; exact Nat.mul_le_mul h2 P.Kc
  have hZ : I.Zfront = 4 * M ^ 3 := rfl
  apply le_trans _ hw
  apply Int.ofNat_le.mpr
  rw [hZ]
  unfold sr2lnkrexrB
  have := P.G; have := P.Kc; have := P.t; have := P.p2w
  generalize I.steps * L.nb * I.geo.Kc = u at *
  generalize I.steps * L.nb = v at *
  generalize M ^ 3 = Q3 at *
  generalize M ^ 2 = Q2 at *
  generalize 2 ^ sr2lnkreWm L nc = w at *
  omega


/-- `hWD` at any `X <= Zfront` (monotone in `X`, from `fin2_hWD`). -/
theorem fin2_hWDX (H : I.Ok) (P : Fin2At (L := L) (om := om) I (I.N ^ sr2lnkrtTuAsTSK L nc om η)) {F : Sr2lnkrexrF}
    (hnk : F.nk = 2) (hl : F.wl.length ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η)
    (hp : (F.bs (sr2lnkrtTuAsASMΛt L) I.steps I.geo.Kc (fun g => I.geo.ks g)).prod ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η)
    {X : ℕ} (hX : X ≤ I.Zfront) :
    ((16 * (sr2lnkrexrB (I.steps * (sr2lnkrtTuAsASMΛt L).G * I.geo.Kc * F.nk) I.geo.Kc (sr2lnkrtTuAsASMΛt L).G F.nk
      F.wl.length (sr2lnkreWm L nc) + I.steps * (sr2lnkrtTuAsASMΛt L).G * I.geo.Kc * F.nk +
      I.steps * (sr2lnkrtTuAsASMΛt L).G * I.geo.Kc + I.steps * (sr2lnkrtTuAsASMΛt L).G + I.steps +
      (F.bs (sr2lnkrtTuAsASMΛt L) I.steps I.geo.Kc (fun g => I.geo.ks g)).prod + X + 4) : ℕ) : ℤ) ≤ I.lim.word := by
  refine le_trans ?_ (fin2_hWD H P hnk hl hp)
  exact_mod_cast Nat.mul_le_mul_left 16 (by omega)

section masks

/-- The common fields of the three builders. -/
theorem fin2_hnB : I.split.nBlk I.steps = I.steps * (sr2lnkrtTuAsASMΛt L).G * I.geo.Kc := by
  show I.split.nBlk I.steps = I.steps * L.nb * I.geo.Kc
  have : I.split.nBlk I.steps = I.steps * sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η I.N I.es) * I.geo.Kc := rfl
  rw [this, sr2lnks_G]

theorem fin2_hm (nE CLS : ℕ) (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) :
    I.geo.nktNPos I.steps ≤ I.split.nBlk I.steps * (3 * Sr2lnkrtTuAsBldA.Wn L nc) := by
  have hNx := bldNX_hNx (nE := nE) (om := om) CLS H hnc hη
  have e : (I.shape nE).nW = 3 * I.split.nBlk I.steps := rfl
  rw [← hNx, e]
  show 3 * I.split.nBlk I.steps * Sr2lnkrtTuAsBldA.Wn L nc ≤ _
  rw [Nat.mul_comm 3, Nat.mul_assoc]

theorem fin2_NT (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (dg : ℕ → ℕ) (Dm : ℕ) (S0 : BldBStart I r μ' CLS nE nT)
    (X : ℕ) (hXT : I.split.nTag I.steps ≤ X) (hXF : I.split.nFam I.steps ≤ X) (hXZ : X ≤ I.Zfront) (hDm : Dm ≤ (I.N ^ sr2lnkrtTuAsTSK L nc om η) ^ 8) (qf : ℕ → ℕ)
    (hv : sr2lnkrtTuAsTFBV (I.shape nE) U.tau qf)
    (hdD : ∀ τ < (I.shape nE).nT, ∀ j, incSplitDigit ((sr2lnkreFT L nc).bs (sr2lnkrtTuAsASMΛt L) I.steps I.geo.Kc (fun g => I.geo.ks g))
      ((bldG_Q0d I (bldH_canon I U (H.nPv_eq hnc hη.le) tm) sz).xv qf τ) j ≤ Dm) :
    Sr2lnkrtTuChAMkT I.lim.word (sr2lnkrtTuAsASMΛt L) (sr2lnkreFT L nc) (rkH I nE CLS).t (rkH I nE CLS).Kc (fun g => I.geo.ks g)
      (rkH I nE CLS).FR (rkH I nE CLS).nTg (rkH I nE CLS).nF (rkH I nE CLS).nB dg Dm (I.shape nE).nT
      ((bldG_Q0d I (bldH_canon I U (H.nPv_eq hnc hη.le) tm) sz).xv qf) ((bldG_Q0d I (bldH_canon I U (H.nPv_eq hnc hη.le) tm) sz).κv qf)
      (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc) (6 * L.nb)
      (sr2lnkreTbW L nc om + 2 ^ sr2lnkreWm L nc + 1) (sr2lnkreTbR L nc) I.lim.space (Sr2lnkrtTuAsBldA.Wn L nc)
      (I.geo.nktNPos I.steps) X (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) := by
  have P := fin2_at (om := om) H hnc hη S0
  have C := fin2_cells H P hDm (l := L.nb) P.G
  have xv : ∀ τ < (I.shape nE).nT, (bldG_Q0d I (bldH_canon I U (H.nPv_eq hnc hη.le) tm) sz).xv qf τ < I.split.nTag I.steps := by
    intro τ hτ
    rw [(rk_vals H U hnc hη tm sz rfl qf τ (hv.1 τ hτ).1).1]; exact sr2lnkec_tagIx_lt _ _ _
  have kv : ∀ τ < (I.shape nE).nT, (bldG_Q0d I (bldH_canon I U (H.nPv_eq hnc hη.le) tm) sz).κv qf τ < I.split.nFam I.steps := by
    intro τ hτ
    rw [(rk_vals H U hnc hη tm sz rfl qf τ (hv.1 τ hτ).1).2.1]; exact sr2lnkec_famIx_lt _ _ _
  have xM : ∀ τ < (I.shape nE).nT, (bldG_Q0d I (bldH_canon I U (H.nPv_eq hnc hη.le) tm) sz).xv qf τ ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η :=
    fun τ hτ => (xv τ hτ).le.trans P.nTg
  refine ⟨bldMJ_HT L nc om I.lim.space X Dm C.1, fin2_sw H, hL.nb_pos, bldNX_Wn1 nE CLS H hnc hη, rfl,
    fin2_hnB, fin2_hm nE CLS H hnc hη, xv, kv,
    fun τ hτ => (xv τ hτ).le.trans hXT,
    fun τ hτ => (fin2_cells H P hDm (xM τ hτ)).2.2.2.2.2.2.2.1,
    le_of_eq (by rfl), fun y hy => sr2lnkreFT_le nc hy,
    fin2_hWDX H P rfl P.lT P.pT hXZ, fun y hy => sr2lnkreWF_le nc hy, fun y hy => sr2lnkreWO_le nc hy,
    bldMJ_hWm0 L nc om I.lim.space X, bldMJ_hWm1 L nc om I.lim.space X, hdD, ?_, ?_, C.2.2.2.1, ?_⟩
  · have := C.2.1; rwa [sr2lnkreWF_length]
  · have := C.2.2.1; rwa [sr2lnkreWO_length]
  · exact P.Nn.trans (fin2_cells H P hDm le_rfl).2.2.2.2.2.2.2.1

theorem fin2_NE (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (dg : ℕ → ℕ) (Dm : ℕ) (S0 : BldBStart I r μ' CLS nE nT)
    (X : ℕ) (hXT : I.split.nTag I.steps ≤ X) (hXF : I.split.nFam I.steps ≤ X) (hXZ : X ≤ I.Zfront)
    (hDm : Dm ≤ (I.N ^ sr2lnkrtTuAsTSK L nc om η) ^ 8) (qf : ℕ → ℕ)
    (hv : sr2lnkrtTuAsTFBV (I.shape nE) U.tau qf)
    (hdD : ∀ τ < (I.shape nE).nT, ∀ j g, incSplitDigit ((sr2lnkreFF L nc).bs (sr2lnkrtTuAsASMΛt L) I.steps I.geo.Kc (fun g => I.geo.ks g))
      ((bldG_Q0d I (bldH_canon I U (H.nPv_eq hnc hη.le) tm) sz).κv qf τ) j * 2 ^ (sr2lnkreHY L nc).getD (g * 2 + 1) 0 ≤ Dm) :
    Sr2lnkrtTuChAMkE I.lim.word (sr2lnkrtTuAsASMΛt L) (sr2lnkreFF L nc) (rkH I nE CLS).t (rkH I nE CLS).Kc (fun g => I.geo.ks g)
      (rkH I nE CLS).FR (rkH I nE CLS).nTg (rkH I nE CLS).nF (rkH I nE CLS).nB dg Dm (I.shape nE).nT
      ((bldG_Q0d I (bldH_canon I U (H.nPv_eq hnc hη.le) tm) sz).κv qf)
      (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWE0 L nc) (sr2lnkreWE1 L nc) (sr2lnkreHY L nc) (6 * L.nb)
      (sr2lnkreTbW L nc om + 2 ^ sr2lnkreWm L nc + 1) (sr2lnkreTbR L nc) I.lim.space (Sr2lnkrtTuAsBldA.Wn L nc)
      (I.geo.nktNPos I.steps) X (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) := by
  have P := fin2_at (om := om) H hnc hη S0
  have C := fin2_cells H P hDm (l := L.nb) P.G
  have eF : (sr2lnkreFF L nc).wl.length = (sr2lnkreFT L nc).wl.length := by simp [sr2lnkreFF, sr2lnkreFT]
  have eH : (sr2lnkreHY L nc).length = (sr2lnkreFT L nc).wl.length := by simp [sr2lnkreHY, sr2lnkreFT]
  have kv : ∀ τ < (I.shape nE).nT, (bldG_Q0d I (bldH_canon I U (H.nPv_eq hnc hη.le) tm) sz).κv qf τ < I.split.nFam I.steps := by
    intro τ hτ
    rw [(rk_vals H U hnc hη tm sz rfl qf τ (hv.1 τ hτ).1).2.1]; exact sr2lnkec_famIx_lt _ _ _
  have kM : ∀ τ < (I.shape nE).nT, (bldG_Q0d I (bldH_canon I U (H.nPv_eq hnc hη.le) tm) sz).κv qf τ ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η :=
    fun τ hτ => (kv τ hτ).le.trans P.nF
  have hY : (sr2lnkreHY L nc).length ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η := by rw [eH]; exact P.lT
  refine ⟨bldMJ_HT L nc om I.lim.space X Dm C.1, fin2_sw H, hL.nb_pos, bldNX_Wn1 nE CLS H hnc hη, rfl,
    fin2_hnB, fin2_hm nE CLS H hnc hη, kv,
    fun τ hτ => (kv τ hτ).le.trans hXF,
    fun τ hτ => (fin2_cells H P hDm (kM τ hτ)).2.2.2.2.2.2.2.1,
    le_of_eq (by rfl), fun y hy => sr2lnkreFF_le nc hy,
    fin2_hWDX H P rfl (by rw [eF]; exact P.lT) P.pF hXZ, fun y hy => sr2lnkreWE0_le L nc hy, fun y hy => sr2lnkreWE1_le L nc hy,
    bldMJ_hWm0 L nc om I.lim.space X, bldMJ_hWm1 L nc om I.lim.space X,
    fun y hy => sr2lnkreHY_le nc hy, C.2.2.2.2.1, (fin2_cells H P hDm hY).2.2.2.2.2.2.2.1, C.2.2.2.2.2.1,
    hdD, C.2.2.2.2.2.2.1, ?_, ?_, C.2.2.2.1, ?_⟩
  · have := C.2.1; rwa [sr2lnkreWE0_length]
  · have := C.2.2.1; rwa [sr2lnkreWE1_length]
  · exact P.Nn.trans (fin2_cells H P hDm le_rfl).2.2.2.2.2.2.2.1

theorem fin2_NP (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (dg : ℕ → ℕ) (Dm : ℕ) (S0 : BldBStart I r μ' CLS nE nT)
    (X : ℕ) (hXT : I.split.nTag I.steps ≤ X) (hXF : I.split.nFam I.steps ≤ X) (hXZ : X ≤ I.Zfront)
    (hDm : Dm ≤ (I.N ^ sr2lnkrtTuAsTSK L nc om η) ^ 8) (qf : ℕ → ℕ)
    (hv : sr2lnkrtTuAsTFBV (I.shape nE) U.tau qf)
    (hdD : ∀ τ < (I.shape nE).nT, ∀ j, incSplitDigit ((sr2lnkreFT L nc).bs (sr2lnkrtTuAsASMΛt L) I.steps I.geo.Kc (fun g => I.geo.ks g))
      ((bldG_Q0d I (bldH_canon I U (H.nPv_eq hnc hη.le) tm) sz).lv qf τ) j ≤ Dm) :
    Sr2lnkrtTuChAMkT I.lim.word (sr2lnkrtTuAsASMΛt L) (sr2lnkreFT L nc) (rkH I nE CLS).t (rkH I nE CLS).Kc (fun g => I.geo.ks g)
      (rkH I nE CLS).FR (rkH I nE CLS).nTg (rkH I nE CLS).nF (rkH I nE CLS).nB dg Dm (I.shape nE).nT
      ((bldG_Q0d I (bldH_canon I U (H.nPv_eq hnc hη.le) tm) sz).lv qf) ((bldG_Q0d I (bldH_canon I U (H.nPv_eq hnc hη.le) tm) sz).k1 qf)
      (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc) (6 * L.nb)
      (sr2lnkreTbW L nc om + 2 ^ sr2lnkreWm L nc + 1) (sr2lnkreTbR L nc) I.lim.space (Sr2lnkrtTuAsBldA.Wn L nc)
      (I.geo.nktNPos I.steps) X (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) := by
  have P := fin2_at (om := om) H hnc hη S0
  have C := fin2_cells H P hDm (l := L.nb) P.G
  have xv : ∀ τ < (I.shape nE).nT, (bldG_Q0d I (bldH_canon I U (H.nPv_eq hnc hη.le) tm) sz).lv qf τ < I.split.nTag I.steps := by
    intro τ hτ
    rw [(rk_vals H U hnc hη tm sz rfl qf τ (hv.1 τ hτ).1).2.2.1]; exact sr2lnkec_tagIx_lt _ _ _
  have kv : ∀ τ < (I.shape nE).nT, (bldG_Q0d I (bldH_canon I U (H.nPv_eq hnc hη.le) tm) sz).k1 qf τ < I.split.nFam I.steps := by
    intro τ hτ
    rw [(rk_vals H U hnc hη tm sz rfl qf τ (hv.1 τ hτ).1).2.2.2.1]; exact sr2lnkec_famIx_lt _ _ _
  have xM : ∀ τ < (I.shape nE).nT, (bldG_Q0d I (bldH_canon I U (H.nPv_eq hnc hη.le) tm) sz).lv qf τ ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η :=
    fun τ hτ => (xv τ hτ).le.trans P.nTg
  refine ⟨bldMJ_HT L nc om I.lim.space X Dm C.1, fin2_sw H, hL.nb_pos, bldNX_Wn1 nE CLS H hnc hη, rfl,
    fin2_hnB, fin2_hm nE CLS H hnc hη, xv, kv,
    fun τ hτ => (xv τ hτ).le.trans hXT,
    fun τ hτ => (fin2_cells H P hDm (xM τ hτ)).2.2.2.2.2.2.2.1,
    le_of_eq (by rfl), fun y hy => sr2lnkreFT_le nc hy,
    fin2_hWDX H P rfl P.lT P.pT hXZ, fun y hy => sr2lnkreWF_le nc hy, fun y hy => sr2lnkreWO_le nc hy,
    bldMJ_hWm0 L nc om I.lim.space X, bldMJ_hWm1 L nc om I.lim.space X, hdD, ?_, ?_, C.2.2.2.1, ?_⟩
  · have := C.2.1; rwa [sr2lnkreWF_length]
  · have := C.2.2.1; rwa [sr2lnkreWO_length]
  · exact P.Nn.trans (fin2_cells H P hDm le_rfl).2.2.2.2.2.2.2.1

/-- Every split digit of a radix family with widths `<= wm` is `< 2^wm` (any value `x`, any position `j`). -/
theorem fin2_digit_lt {F : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {t Kc wm : ℕ} {ks : ℕ → ℕ} (hF : ∀ y ∈ F.wl, y ≤ wm) (x j : ℕ) :
    incSplitDigit (F.bs Λ t Kc ks) x j < 2 ^ wm := by
  unfold incSplitDigit
  have hpos : ∀ g c q, 0 < sr2lnklR ks F.w g c q := sr2lnklR_pos _ _
  have hle : (F.bs Λ t Kc ks).getD j 1 ≤ 2 ^ wm := by
    unfold Sr2lnkrexrF.bs
    by_cases hj : j < t * Λ.G * Kc * F.nk
    · rw [sr2lnkl_bs_getD_pos _ hj]
      unfold sr2lnklR
      split
      · apply Nat.pow_le_pow_right (by decide)
        unfold Sr2lnkrexrF.w
        by_cases hi : j / F.nk / Kc % Λ.G * F.nk + j % F.nk < F.wl.length
        · rw [List.getD_eq_getElem _ _ hi]; exact hF _ (List.getElem_mem hi)
        · rw [List.getD_eq_default _ _ (not_lt.mp hi)]; exact Nat.zero_le _
      · exact Nat.one_le_two_pow
    · rw [List.getD_eq_default _ _ (by rw [sr2lnkl_bs_len]; omega)]; exact Nat.one_le_two_pow
  have h0 : 0 < (F.bs Λ t Kc ks).getD j 1 := by
    unfold Sr2lnkrexrF.bs
    by_cases hj : j < t * Λ.G * Kc * F.nk
    · rw [sr2lnkl_bs_getD_pos _ hj]; exact hpos _ _ _
    · rw [List.getD_eq_default _ _ (by rw [sr2lnkl_bs_len]; omega)]; exact Nat.one_pos
  exact (Nat.mod_lt _ h0).trans_le hle

theorem fin2_HY_le (g : ℕ) : (sr2lnkreHY L nc).getD (g * 2 + 1) 0 ≤ sr2lnkreWm L nc := by
  by_cases hi : g * 2 + 1 < (sr2lnkreHY L nc).length
  · rw [List.getD_eq_getElem _ _ hi]; exact sr2lnkreHY_le nc (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (not_lt.mp hi)]; exact Nat.zero_le _

/-- `hdD` of the T/P records from the lower bound `2^wm * 2^wm <= Dm` (for every value). -/
theorem fin2_hdT {Dm : ℕ} (hlo : 2 ^ sr2lnkreWm L nc * 2 ^ sr2lnkreWm L nc ≤ Dm) {t Kc : ℕ} {ks : ℕ → ℕ} (x j : ℕ) :
    incSplitDigit ((sr2lnkreFT L nc).bs (sr2lnkrtTuAsASMΛt L) t Kc ks) x j ≤ Dm := by
  have := fin2_digit_lt (Λ := sr2lnkrtTuAsASMΛt L) (t := t) (Kc := Kc) (ks := ks) (F := sr2lnkreFT L nc) (fun y hy => sr2lnkreFT_le nc hy) x j
  have h1 : 2 ^ sr2lnkreWm L nc ≤ 2 ^ sr2lnkreWm L nc * 2 ^ sr2lnkreWm L nc :=
    Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  omega

theorem fin2_hdE {Dm : ℕ} (hlo : 2 ^ sr2lnkreWm L nc * 2 ^ sr2lnkreWm L nc ≤ Dm) {t Kc : ℕ} {ks : ℕ → ℕ} (x j g : ℕ) :
    incSplitDigit ((sr2lnkreFF L nc).bs (sr2lnkrtTuAsASMΛt L) t Kc ks) x j * 2 ^ (sr2lnkreHY L nc).getD (g * 2 + 1) 0 ≤ Dm := by
  have := fin2_digit_lt (Λ := sr2lnkrtTuAsASMΛt L) (t := t) (Kc := Kc) (ks := ks) (F := sr2lnkreFF L nc) (fun y hy => sr2lnkreFF_le nc hy) x j
  have h2 : 2 ^ (sr2lnkreHY L nc).getD (g * 2 + 1) 0 ≤ 2 ^ sr2lnkreWm L nc :=
    Nat.pow_le_pow_right (by decide) (fin2_HY_le g)
  exact (Nat.mul_le_mul this.le h2).trans hlo

/-- **The mask record** for any `Dt` with the canonical `Λ`, `ks`, `Q0d` and a digit bound `Dm` in `[4^wm, M0^8]`.
`NT NE NP` by `fin2_NT/NE/NP`, `NR` by `finish_NR`. -/
def fin2_mask (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (S0 : BldBStart I r μ' CLS nE nT)
    (Dt : Sr2lnkrtTuAsASMBldBData) (hΛ : Dt.Λ = sr2lnkrtTuAsASMΛt L) (hks : Dt.ks = fun g => I.geo.ks g)
    (hQ : Dt.Q0d = bldG_Q0d I (bldH_canon I U (H.nPv_eq hnc hη.le) tm) sz)
    (hlo : 2 ^ sr2lnkreWm L nc * 2 ^ sr2lnkreWm L nc ≤ Dt.Dm) (hhi : Dt.Dm ≤ (I.N ^ sr2lnkrtTuAsTSK L nc om η) ^ 8)
    (X : ℕ) (hXT : I.split.nTag I.steps ≤ X) (hXF : I.split.nFam I.steps ≤ X) (hXZ : X ≤ I.Zfront) :
    FinishMask U Dt where
  nu := bldMJ_nu L nc om I.lim.space X
  Xz := X
  hnu := rfl
  Wm := bldWM_Wm L nc
  w0 := sr2lnkrfdWm L nc
  w1 := sr2lnkrfdWm L nc
  w2 := sr2lnkrfdWm L nc
  M := finishMw I
  NT := fun qf hv => by
    rw [hΛ, hks, hQ]
    exact fin2_NT H U hnc hη tm sz Dt.dg Dt.Dm S0 X hXT hXF hXZ hhi qf hv fun _ _ j => fin2_hdT hlo _ j
  NE := fun qf hv => by
    rw [hΛ, hks, hQ]
    exact fin2_NE H U hnc hη tm sz Dt.dg Dt.Dm S0 X hXT hXF hXZ hhi qf hv fun _ _ j g => fin2_hdE hlo _ j g
  NP := fun qf hv => by
    rw [hΛ, hks, hQ]
    exact fin2_NP H U hnc hη tm sz Dt.dg Dt.Dm S0 X hXT hXF hXZ hhi qf hv fun _ _ j => fin2_hdT hlo _ j
  NR := fun qf hv => finish_NR B H hnc hη S0 Dt hΛ

/-- The frame digit sum is `<= 2 M0^3` (`nd = nB (nTg + nF)` digits, each `< rad <= PkX <= M0`). -/
theorem fin2_digits_le (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) (S0 : BldBStart I r μ' CLS nE nT) :
    (sr2lcDigits I.φ).sum ≤ 2 * (I.N ^ sr2lnkrtTuAsTSK L nc om η) ^ 3 := by
  have P := fin2_at (om := om) H hnc hη S0
  have hN := H.hNall.2.1
  have hN1 : 1 ≤ I.N := le_trans Nat.one_le_two_pow hN
  have hs := sr2lnkrfd_pk_sz hk hL nc om hnc hη.le H.hNall.2.1 H.pre (nPv := I.fam.nPv) rfl
  have hX : sr2lnkrfdPkX L nc η I.N ≤ I.N ^ sr2lnkrtTuAsB4E0 L nc η := by
    unfold sr2lnkrfdPkX sr2lnkrtTuAsB4E0; rw [← pow_mul]; exact Nat.pow_le_pow_right hN1 (by omega)
  have h1 : I.N ^ sr2lnkrtTuAsB4E0 L nc η ≤ I.N ^ (sr2lnkrtTuAsTSK L nc om η) :=
    Nat.pow_le_pow_right hN1 (by unfold sr2lnkrtTuAsTSK sr2lnkrtTuAsB4K; omega)
  have hrad : I.fam.rad ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η := hs.hrad.trans (hX.trans h1)
  have hl : (sr2lcDigits I.φ).length = I.split.nBlk I.steps * (I.split.nTag I.steps + I.split.nFam I.steps) := by
    unfold sr2lcDigits; rw [List.length_ofFn]; rfl
  have hs1 := List.sum_le_card_nsmul (sr2lcDigits I.φ) I.fam.rad (by
    intro x hx
    unfold sr2lcDigits at hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact (I.φ i).isLt.le)
  rw [hl, smul_eq_mul] at hs1
  set M := I.N ^ sr2lnkrtTuAsTSK L nc om η
  have hb : I.split.nBlk I.steps * (I.split.nTag I.steps + I.split.nFam I.steps) * I.fam.rad ≤ M * (M + M) * M :=
    Nat.mul_le_mul (Nat.mul_le_mul P.nB (Nat.add_le_add P.nTg P.nF)) hrad
  have e : M * (M + M) * M = 2 * M ^ 3 := by ring
  omega

/-- The mask value bound `Xm := N^Ka` (`PkAt`): `nTag, nFam <= Xm`, `Xm <= PkX * N^K0` (the plan's mask `X`, so the
plan's `tTs/tEs/tPs` dominate the real mask times), `Xm <= M0 <= Zfront`. -/
theorem fin2_Xm (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) :
    I.split.nTag I.steps ≤ I.N ^ sr2lnkrfdPkKa L nc η ∧ I.split.nFam I.steps ≤ I.N ^ sr2lnkrfdPkKa L nc η ∧
    I.N ^ sr2lnkrfdPkKa L nc η ≤ sr2lnkrfdPkX L nc η I.N * I.N ^ sr2lnkreK0 L nc η ∧
    I.N ^ sr2lnkrfdPkKa L nc η ≤ I.Zfront := by
  have K := sr2lnkrfd_pk_at hk hL nc om hnc hη.le H.hNall.2.1 H.pre.dom
  have hN1 : 1 ≤ I.N := le_trans Nat.one_le_two_pow H.hNall.2.1
  have h1 : 1 ≤ I.N ^ sr2lnkrfdPkKa L nc η := Nat.one_le_pow _ _ hN1
  refine ⟨K.hnT, K.hnF, ?_, ?_⟩
  · unfold sr2lnkrfdPkX
    exact (Nat.le_self_pow (by decide) _).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hN1))
  · have h2 : I.N ^ sr2lnkrfdPkKa L nc η ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η :=
      Nat.pow_le_pow_right hN1 (by unfold sr2lnkrtTuAsTSK sr2lnkrtTuAsB4K sr2lnkrtTuAsB4E0; omega)
    have h3 : I.N ^ sr2lnkrtTuAsTSK L nc om η ≤ (I.N ^ sr2lnkrtTuAsTSK L nc om η) ^ 3 :=
      Nat.le_self_pow (by decide) _
    show _ ≤ 4 * (I.N ^ sr2lnkrtTuAsTSK L nc om η) ^ 3
    omega

/-- **The mask record of the real run** `Dt := bldWM_Dt B H U hnc hη tm sz F0` (after the BLDFIN2 repair
`Dm := (sr2lcDigits φ).sum + 2^wm * 2^wm` of `bldRD_Dt1`), at `Xz := N^Ka`: NO residual. -/
def fin2_maskR (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F0 : Sr2lnkrtTuAsASMBldBData) (S0 : BldBStart I r μ' CLS nE nT) :
    FinishMask U (bldWM_Dt B H U hnc hη tm sz F0) :=
  fin2_mask B H U hnc hη tm sz S0 _ rfl rfl rfl (Nat.le_add_left _ _) (by
    show (sr2lcDigits I.φ).sum + 2 ^ sr2lnkreWm L nc * 2 ^ sr2lnkreWm L nc ≤ (I.N ^ sr2lnkrtTuAsTSK L nc om η) ^ 8
    have P := fin2_at (om := om) H hnc hη S0
    have hs := fin2_digits_le H hnc hη S0
    obtain ⟨p2, p3, p8, -, -, p1⟩ := fin2_pows P.M2
    have hw : 2 ^ sr2lnkreWm L nc * 2 ^ sr2lnkreWm L nc ≤ (I.N ^ sr2lnkrtTuAsTSK L nc om η) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul P.p2w P.p2w
    have h3 : 3 * (I.N ^ sr2lnkrtTuAsTSK L nc om η) ^ 3 ≤ (I.N ^ sr2lnkrtTuAsTSK L nc om η) ^ 2 * (I.N ^ sr2lnkrtTuAsTSK L nc om η) ^ 3 :=
      Nat.mul_le_mul_right _ (by nlinarith [P.M2])
    have e : (I.N ^ sr2lnkrtTuAsTSK L nc om η) ^ 2 * (I.N ^ sr2lnkrtTuAsTSK L nc om η) ^ 3 = (I.N ^ sr2lnkrtTuAsTSK L nc om η) ^ 5 := by ring
    have h5 : (I.N ^ sr2lnkrtTuAsTSK L nc om η) ^ 5 ≤ (I.N ^ sr2lnkrtTuAsTSK L nc om η) ^ 8 := Nat.pow_le_pow_right p1 (by omega)
    omega)
    (I.N ^ sr2lnkrfdPkKa L nc η) (fin2_Xm H hnc hη).1 (fin2_Xm H hnc hη).2.1 (fin2_Xm H hnc hη).2.2.2

end masks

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


-- ===== merged from ModSr2LayNestedKindRamTuAsASMBldFin2b =====

@[expose] public section

/-!
# BLDFIN2 b: the real mask parameters against the plan's mask parameters (accounting inputs of `FinishSeven`)

Agent BLDFIN2, 2026-12-25. New file. The plan's mask times `tTs/tEs/tPs` (`sr2lnkrtTuAsASMZ_inst`) are `ASMZ_msk` at
`X_pl := PkX * N^K0`, `Dm_pl := X_pl * 2^wm`, `Rm := TbR`, `Wm_pl := TbW + 2 PkX`, `pF := N^Ka`; the real ones
(`ASMT6_tT/tE/tP R.toRc.sg Λt ks Dt.Dm (rkH ..) Nn`, `fin2_maskR`) are at `Xz = N^Ka`, `Dt.Dm = digit sum + 4^wm`,
`Rm = TbR`, `Wm = TbW + 2^wm + 1`, `pF = FT.prod`. All times are monotone in these (`LdT`, `srLog2Steps`).

## WB/NB (RESOLVED 2026-12-25, hybrid)
The former WB/NB mismatch is closed by the hybrid choice: records `Cb := Nn = Qs` (BLDRX `RXb/RXc`, `hCb` immediate),
`R := Zb = I.Zfront` kept; plan `ASMZ_wb/_nb` take the row slot `Rw`, the design passes `wbR = 4 (N^TSK)^3 = Zfront`.
All seven `FinishSeven` comparisons are proved in `Fin2c`/`Fin2d`/`Fin2e` (`fin2_seven`; cj and nb use the
`90 rfdWm` slack of the T mask time, `fin2_tT_slack`).
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
namespace APSPResearch.Modular.SharedRows
open Light
namespace Sr2lnkrtTuAsASMCase

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A}

/-- **The repaired digit bound is below the plan's mask `Dm`.** -/
theorem fin2_Dm_plan (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) :
    (sr2lcDigits I.φ).sum + 2 ^ sr2lnkreWm L nc * 2 ^ sr2lnkreWm L nc ≤
      sr2lnkrfdPkX L nc η I.N * I.N ^ sr2lnkreK0 L nc η * 2 ^ sr2lnkreWm L nc := by
  have K := sr2lnkrfd_pk_at hk hL nc om hnc hη.le H.hNall.2.1 H.pre.dom
  have hN2 : 2 ≤ I.N := fin2_N2 H hnc
  have hN1 : 1 ≤ I.N := by omega
  set a := I.N ^ sr2lnkrfdPkKa L nc η with ha
  have hKa : 2 ≤ sr2lnkrfdPkKa L nc η := by unfold sr2lnkrfdPkKa; omega
  have a4 : 4 ≤ a := (show 4 = 2 ^ 2 by rfl) ▸ (Nat.pow_le_pow_left hN2 2).trans (Nat.pow_le_pow_right hN1 hKa)
  have hl : (sr2lcDigits I.φ).length = I.split.nBlk I.steps * (I.split.nTag I.steps + I.split.nFam I.steps) := by
    unfold sr2lcDigits; rw [List.length_ofFn]; rfl
  have hs1 := List.sum_le_card_nsmul (sr2lcDigits I.φ) I.fam.rad (by
    intro x hx
    unfold sr2lcDigits at hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact (I.φ i).isLt.le)
  rw [hl, smul_eq_mul] at hs1
  have hrad : I.fam.rad ≤ a := K.hrad
  have hb : I.split.nBlk I.steps * (I.split.nTag I.steps + I.split.nFam I.steps) * I.fam.rad ≤ a * (a + a) * a :=
    Nat.mul_le_mul (Nat.mul_le_mul K.hnB (Nat.add_le_add K.hnT K.hnF)) hrad
  have hw1 : 2 ^ sr2lnkreWm L nc ≤ a :=
    (Nat.pow_le_pow_right (by decide) (by unfold sr2lnkrfdWm; omega)).trans K.hwm
  have hw : 2 ^ sr2lnkreWm L nc * 2 ^ sr2lnkreWm L nc ≤ a * a := Nat.mul_le_mul hw1 hw1
  have h8 : a * a * a * 4 ≤ sr2lnkrfdPkX L nc η I.N := by
    have e : sr2lnkrfdPkX L nc η I.N = a * a * a * a * a * a * a * a := by
      unfold sr2lnkrfdPkX; rw [← ha]; ring
    rw [e]
    have p1 : 1 ≤ a * a * a * a := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have : 4 ≤ a * a * a * a * a := by
      calc 4 ≤ a := a4
        _ ≤ a * a * a * a * a := by
          calc a = 1 * a := (one_mul a).symm
            _ ≤ a * a * a * a * a := Nat.mul_le_mul_right _ p1
    calc a * a * a * 4 ≤ a * a * a * (a * a * a * a * a) := Nat.mul_le_mul_left _ this
      _ = a * a * a * a * a * a * a * a := by ring
  have h1 : 1 ≤ I.N ^ sr2lnkreK0 L nc η * 2 ^ sr2lnkreWm L nc :=
    Nat.mul_pos (Nat.one_le_pow _ _ hN1) (Nat.two_pow_pos _)
  have hX : sr2lnkrfdPkX L nc η I.N ≤ sr2lnkrfdPkX L nc η I.N * I.N ^ sr2lnkreK0 L nc η * 2 ^ sr2lnkreWm L nc := by
    rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ h1
  have e2 : a * (a + a) * a = 2 * (a * a * a) := by ring
  have h3 : a * a ≤ a * a * a := Nat.le_mul_of_pos_right _ (by omega)
  omega

/-- The real mask word bound is below the plan's `Wm_pl = TbW + 2 PkX`. -/
theorem fin2_Wm_plan (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) :
    sr2lnkreTbW L nc om + 2 ^ sr2lnkreWm L nc + 1 ≤ sr2lnkreTbW L nc om + 2 * sr2lnkrfdPkX L nc η I.N := by
  have K := sr2lnkrfd_pk_at hk hL nc om hnc hη.le H.hNall.2.1 H.pre.dom
  have hN1 : 1 ≤ I.N := by have := fin2_N2 H hnc; omega
  have hw1 : 2 ^ sr2lnkreWm L nc ≤ I.N ^ sr2lnkrfdPkKa L nc η :=
    (Nat.pow_le_pow_right (by decide) (by unfold sr2lnkrfdWm; omega)).trans K.hwm
  have hX : I.N ^ sr2lnkrfdPkKa L nc η ≤ sr2lnkrfdPkX L nc η I.N := by
    unfold sr2lnkrfdPkX; exact Nat.le_self_pow (by decide) _
  have h1 : 1 ≤ sr2lnkrfdPkX L nc η I.N := (Nat.one_le_pow _ _ hN1).trans hX
  omega


end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

-- ===== merged from ModSr2LayNestedKindRamTuAsASMBldFin2c =====
/-!
# BLDFIN2 c: monotonicity of the stage-time formulas, and the real mask times against the plan's `tTs/tEs/tPs`

Agent BLDFIN2, 2026-12-25. New file.

## TABLE
| lemma | statement |
|---|---|
| `fin2_LdT_mono` | `LdT x y` monotone in both (`Nat.log2` monotone) |
| `fin2_TDL_mono`, `fin2_XTET_mono`, `fin2_MkT_mono` | `TDL X P ..` in `X P`; `XTET .. d R` in `d`; `NxMkT t0 t1 Wm ..` in `t0 t1 Wm` |
| `fin2_mskT_le` / `fin2_mskE_le` | the T/P (resp. E) mask time at `X P Dm Wm` `<=` `ASMZ_msk` at `X' >= X`, `P' >= P`, `Dm' >= Dm`, `Wm' >= Wm` |
| `fin2_log2_mul_two_pow`, `fin2_LdT_slack`, `fin2_mskT_slack` | `log2 (x 2^k) = log2 x + k`; `LdT x y + 30 k <= LdT x' y'` if `x 2^k <= x'`; the T/P mask time with `30 k` spare |
| `fin2_tMs` | the plan's mask time (`ASMZ_inst.tTs = tEs = tPs`, X slot `Xm = wbR = Zfront`) at the instance |
| `fin2_tTEP_le` | the real T/E/P mask times (`fin2_maskR`'s `sg`: `Xz = N^Ka`, `Dm = sum + 4^wm`) `<= fin2_tMs` |
| `fin2_PV_nR`, `fin2_cr_arith`, `fin2_cr_le` | `PV, numR <= X_pl`; **`FinishSeven.cr`** in closed form |
| `fin2_X_slack`, `fin2_tT_slack` | `N^Ka 2^(3 rfdWm) <= Zfront`; the real T mask time `+ 90 rfdWm <= fin2_tMs` |
| `fin2_cj_arith` | **`FinishSeven.cj`**: the `90 sum SL` deficit (`rfdWm` vs `reWm` in `MkT3`) paid by `fin2_tT_slack` |
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
namespace APSPResearch.Modular.SharedRows
open Light

@[gcongr] theorem fin2_LdT_mono {x y x' y' : ℕ} (hx : x ≤ x') (hy : y ≤ y') :
    sr2lnkrexmLdT x y ≤ sr2lnkrexmLdT x' y' := by
  unfold sr2lnkrexmLdT srLog2Steps; gcongr

@[gcongr] theorem fin2_TDL_mono {X P X' P' : ℕ} (hX : X ≤ X') (hP : P ≤ P') (n l w : ℕ) :
    sr2lnkrexeTDL X P n l w ≤ sr2lnkrexeTDL X' P' n l w := by
  unfold sr2lnkrexeTDL; gcongr

theorem fin2_XTET_mono (lT lM : ℕ) {d d' : ℕ} (hd : d ≤ d') (R : ℕ) :
    sr2lnkrtEdXTET lT lM d R ≤ sr2lnkrtEdXTET lT lM d' R := by
  unfold sr2lnkrtEdXTET; gcongr

theorem fin2_MkT_mono {t0 t1 Wm t0' t1' Wm' : ℕ} (h0 : t0 ≤ t0') (h1 : t1 ≤ t1') (hW : Wm ≤ Wm') (Wn m : ℕ) :
    sr2lnkrtTuNxMkT t0 t1 Wm Wn m ≤ sr2lnkrtTuNxMkT t0' t1' Wm' Wn m := by
  unfold sr2lnkrtTuNxMkT; gcongr

/-- The T/P form of the real mask time against `ASMZ_msk`. -/
theorem fin2_mskT_le (lW0 wm0 lW1 wm1 lTab lMeta lFS wms lHY wy Wn : ℕ) {X P Dm Rm Wm X' P' Dm' Wm' : ℕ} (n m : ℕ)
    (hX : X ≤ X') (hP : P ≤ P') (hD : Dm ≤ Dm') (hW : Wm ≤ Wm') :
    sr2lnkrtTuNxMkT (Sr2lnkrexG.sr2lnkrtTuNxT0T lW0 wm0 (sr2lnkrtEdXTET lTab lMeta Dm Rm))
      (Sr2lnkrexG.sr2lnkrtTuNxT1T lW1 wm1 (sr2lnkrtEdXTET lTab lMeta Dm Rm) (15 + 80 + sr2lnkrexeTDL X P n lFS wms)) Wm Wn m ≤
    sr2lnkrtTuAsASMZ_msk lW0 wm0 lW1 wm1 lTab lMeta lFS wms lHY wy Wn X' P' n Dm' Rm Wm' m := by
  unfold sr2lnkrtTuAsASMZ_msk
  have e := fin2_XTET_mono lTab lMeta hD Rm
  have t := fin2_TDL_mono hX hP n lFS wms
  apply fin2_MkT_mono _ _ hW
  · unfold Sr2lnkrexG.sr2lnkrtTuNxT0T; omega
  · unfold Sr2lnkrexG.sr2lnkrtTuNxT1T; omega

/-- The E form (`E0T <= T0T`, the extra `15 lHY + 30 wy + 600`). -/
theorem fin2_mskE_le (lW0 lW0' wm0 lW1 lW1' wm1 lTab lMeta lFS lFS' wms lHY wy Wn : ℕ) {X P Dm Rm Wm X' P' Dm' Wm' : ℕ} (n m : ℕ)
    (e0 : lW0 = lW0') (e1 : lW1 = lW1') (eF : lFS = lFS')
    (hX : X ≤ X') (hP : P ≤ P') (hD : Dm ≤ Dm') (hW : Wm ≤ Wm') :
    sr2lnkrtTuNxMkT (Sr2lnkrexG.sr2lnkrtTuNxE0T lW0 wm0 (sr2lnkrtEdXTET lTab lMeta Dm Rm))
      (Sr2lnkrexG.sr2lnkrtTuNxT1T lW1 wm1 (sr2lnkrtEdXTET lTab lMeta Dm Rm)
        (15 + 80 + sr2lnkrexeTDL X P n lFS wms + 15 * lHY + 30 * wy + 600)) Wm Wn m ≤
    sr2lnkrtTuAsASMZ_msk lW0' wm0 lW1' wm1 lTab lMeta lFS' wms lHY wy Wn X' P' n Dm' Rm Wm' m := by
  subst e0 e1 eF
  unfold sr2lnkrtTuAsASMZ_msk
  have e := fin2_XTET_mono lTab lMeta hD Rm
  have t := fin2_TDL_mono hX hP n lFS wms
  apply fin2_MkT_mono _ _ hW
  · unfold Sr2lnkrexG.sr2lnkrtTuNxE0T Sr2lnkrexG.sr2lnkrtTuNxT0T; omega
  · unfold Sr2lnkrexG.sr2lnkrtTuNxT1T; omega


theorem fin2_log2_mul_two_pow (x : ℕ) (hx : x ≠ 0) : ∀ k, Nat.log2 (x * 2 ^ k) = Nat.log2 x + k :=
  ModLib.log2_mul_two_pow hx

theorem fin2_LdT_slack {x x' y y' k : ℕ} (hx0 : x ≠ 0) (hx : x * 2 ^ k ≤ x') (hy : y ≤ y') :
    sr2lnkrexmLdT x y + 30 * k ≤ sr2lnkrexmLdT x' y' := by
  have a : Nat.log2 x + k ≤ Nat.log2 x' := by
    rw [← fin2_log2_mul_two_pow x hx0 k]; exact sr2lnkrtTuAsASMZ_log2_mono hx
  have b := sr2lnkrtTuAsASMZ_log2_mono hy
  unfold sr2lnkrexmLdT srLog2Steps
  have a' : Nat.log2 x ≤ Nat.log2 x' := by omega
  have := Nat.mul_le_mul (Nat.add_le_add_right a' 2) (Nat.add_le_add_right (Nat.mul_le_mul_left 30 a') 700)
  omega

/-- The T/P mask time with `30 k` to spare when `X * 2^k <= X'`. -/
theorem fin2_mskT_slack (lW0 wm0 lW1 wm1 lTab lMeta lFS wms lHY wy Wn : ℕ) {X P Dm Rm Wm X' P' Dm' Wm' k : ℕ} (n m : ℕ)
    (hX0 : X ≠ 0) (hX : X * 2 ^ k ≤ X') (hP : P ≤ P') (hD : Dm ≤ Dm') (hW : Wm ≤ Wm') :
    sr2lnkrtTuNxMkT (Sr2lnkrexG.sr2lnkrtTuNxT0T lW0 wm0 (sr2lnkrtEdXTET lTab lMeta Dm Rm))
      (Sr2lnkrexG.sr2lnkrtTuNxT1T lW1 wm1 (sr2lnkrtEdXTET lTab lMeta Dm Rm) (15 + 80 + sr2lnkrexeTDL X P n lFS wms)) Wm Wn m
      + 30 * k ≤
    sr2lnkrtTuAsASMZ_msk lW0 wm0 lW1 wm1 lTab lMeta lFS wms lHY wy Wn X' P' n Dm' Rm Wm' m := by
  unfold sr2lnkrtTuAsASMZ_msk
  have e := fin2_XTET_mono lTab lMeta hD Rm
  have hXX : X ≤ X' := le_trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos k)) hX
  have t1 := fin2_LdT_slack hX0 hX hP
  have t2 := fin2_LdT_mono hXX (le_refl (2 ^ wms))
  have t : sr2lnkrexeTDL X P n lFS wms + 30 * k ≤ sr2lnkrexeTDL X' P' n lFS wms := by
    unfold sr2lnkrexeTDL; omega
  have hW1 := fin2_LdT_mono hW (le_refl (2 ^ Wn))
  have hW2 := fin2_LdT_mono hW (le_refl 2)
  unfold sr2lnkrtTuNxMkT Sr2lnkrexG.sr2lnkrtTuNxT0T Sr2lnkrexG.sr2lnkrtTuNxT1T
  omega

namespace Sr2lnkrtTuAsASMCase

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A}

/-- The plan's mask time (`ASMZ_inst.tTs = tEs = tPs`) at the instance, with the design's table constants. -/
noncomputable def fin2_tMs (I : Sr2lnkrtTuAsASMCase A) : ℕ :=
  sr2lnkrtTuAsASMZ_msk (sr2lnkreWF L nc).length (sr2lnkreWm L nc) (sr2lnkreWO L nc).length (sr2lnkreWm L nc)
    (sr2lnkrfTab L nc om).length (sr2lnkrfMeta L nc).length (sr2lnkreFT L nc).wl.length (sr2lnkreWm L nc)
    (sr2lnkreHY L nc).length (sr2lnkreWm L nc) (Sr2lnkrtTuAsBldA.Wn L nc)
    I.Zfront (I.N ^ sr2lnkrfdPkKa L nc η)
    (I.steps * (sr2lnkrtTuAsASMΛt L).G * I.geo.Kc * 2)
    (sr2lnkrfdPkX L nc η I.N * I.N ^ sr2lnkreK0 L nc η * 2 ^ sr2lnkreWm L nc) (sr2lnkreTbR L nc)
    (sr2lnkreTbW L nc om + 2 * sr2lnkrfdPkX L nc η I.N) (I.geo.nktNPos I.steps)

/-- **The real T, E, P mask times are `<=` the plan's** (real `sg` of `fin2_maskR`: `Xz = N^Ka`, `Dm = sum + 4^wm`). -/
theorem fin2_tTEP_le (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) (nE CLS : ℕ) :
    let g := bldRY_sg L nc om (bldMJ_nu L nc om I.lim.space (I.N ^ sr2lnkrfdPkKa L nc η))
    let Dm := (sr2lcDigits I.φ).sum + 2 ^ sr2lnkreWm L nc * 2 ^ sr2lnkreWm L nc
    sr2lnkrtTuAsASMT6_tT g (sr2lnkrtTuAsASMΛt L) (fun g => I.geo.ks g) Dm (rkH I nE CLS) (I.geo.nktNPos I.steps) ≤ fin2_tMs I ∧
    sr2lnkrtTuAsASMT6_tE g (sr2lnkrtTuAsASMΛt L) (fun g => I.geo.ks g) Dm (rkH I nE CLS) (I.geo.nktNPos I.steps) ≤ fin2_tMs I ∧
    sr2lnkrtTuAsASMT6_tP g (sr2lnkrtTuAsASMΛt L) (fun g => I.geo.ks g) Dm (rkH I nE CLS) (I.geo.nktNPos I.steps) ≤ fin2_tMs I := by
  intro g Dm
  have K := sr2lnkrfd_pk_at hk hL nc om hnc hη.le H.hNall.2.1 H.pre.dom
  have hX := (fin2_Xm (om := om) H hnc hη).2.2.2
  have hD := fin2_Dm_plan (om := om) H hnc hη
  have hW := fin2_Wm_plan (om := om) H hnc hη
  have eF : (sr2lnkreFF L nc).wl.length = (sr2lnkreFT L nc).wl.length := by simp [sr2lnkreFF, sr2lnkreFT]
  have eH : (sr2lnkreFF L nc).nk = 2 := rfl
  refine ⟨?_, ?_, ?_⟩
  · exact fin2_mskT_le _ _ _ _ _ _ _ _ _ _ _ _ _ hX K.fT hD hW
  · have e0 : (sr2lnkreWE0 L nc).length = (sr2lnkreWF L nc).length := by rw [sr2lnkreWE0_length, sr2lnkreWF_length]
    have e1 : (sr2lnkreWE1 L nc).length = (sr2lnkreWO L nc).length := by rw [sr2lnkreWE1_length, sr2lnkreWO_length]
    exact fin2_mskE_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e0 e1 eF hX K.fF hD hW
  · exact fin2_mskT_le _ _ _ _ _ _ _ _ _ _ _ _ _ hX K.fT hD hW


/-- `PV, numR <= X_pl` (the `LdT nR PV` term of `cr` against the plan's `LdT X X`). -/
theorem fin2_PV_nR (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) :
    I.geo.PV I.steps ≤ sr2lnkrfdPkX L nc η I.N * I.N ^ sr2lnkreK0 L nc η ∧
    I.numR ≤ sr2lnkrfdPkX L nc η I.N * I.N ^ sr2lnkreK0 L nc η := by
  have hN := H.hNall.2.1
  have hN2 : 2 ≤ I.N := fin2_N2 H hnc
  have hN1 : 1 ≤ I.N := by omega
  have hdom := H.pre.dom
  have hLr := sr2lnkq_Lr hk hL nc hη.le hN
  have hks := (sr2lnks_group hL hnc hdom hLr).2.1
  have ht := (sr2lnkre_inst_bds hk hL (om := om) hnc hη.le hN hdom).1
  have hs := sr2lnkrfd_pk_sz hk hL nc om hnc hη.le hN H.pre (nPv := I.fam.nPv) rfl
  have h1 : 1 ≤ sr2lnkrfdPkX L nc η I.N := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ hN1)
  have hPV : I.geo.PV I.steps ≤ I.N ^ (2 * sr2lnkvKt L η * sr2lnkwC L nc) :=
    (sr2lnkw_PV_le (hcap := sr2lnkp_caps hk hL nc) (om := om) hks _).trans (sr2lnkw_two_pow_le hN2 ht _)
  have hK : I.N ^ (2 * sr2lnkvKt L η * sr2lnkwC L nc) ≤ I.N ^ sr2lnkreK0 L nc η :=
    Nat.pow_le_pow_right hN1 (by unfold sr2lnkreK0; omega)
  refine ⟨hPV.trans (hK.trans (Nat.le_mul_of_pos_left _ h1)), hs.hR.trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hN1))⟩

theorem fin2_cr_arith {tT tE tP tM nR PV X n : ℕ} (a : tT ≤ tM) (b : tE ≤ tM) (c : tP ≤ tM)
    (l : sr2lnkrexmLdT nR PV ≤ sr2lnkrexmLdT X X) :
    15 + sr2lnkrtTuNxCT n (40 + tT + tE + tP + 20) n nR PV + 45 ≤
      sr2lnkrtTuNxCT n (sr2lnkrtTuAsASMZ_erS tM tM tM) n X X + 130 := by
  unfold sr2lnkrtTuNxCT sr2lnkrtTuNxCtT sr2lnkrtTuAsASMZ_erS
  have := Nat.mul_le_mul_left n (show 40 + tT + tE + tP + 20 + 120 ≤ 40 + tM + tM + tM + 20 + 120 by omega)
  omega

/-- **`FinishSeven.cr` in closed form**: the `finishSize` value of `tR` at the real `sg` is `<=` the plan's `ASMZ_cr`. -/
theorem fin2_cr_le (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) (nE CLS : ℕ)
    (hnR : (rkH I nE CLS).nR = I.numR) (hPV : (rkH I nE CLS).PV = I.geo.PV I.steps) :
    let g := bldRY_sg L nc om (bldMJ_nu L nc om I.lim.space (I.N ^ sr2lnkrfdPkKa L nc η))
    let Dm := (sr2lcDigits I.φ).sum + 2 ^ sr2lnkreWm L nc * 2 ^ sr2lnkreWm L nc
    let n := I.geo.nktNPos I.steps
    15 + sr2lnkrtTuNxCT n (40 + sr2lnkrtTuAsASMT6_tT g (sr2lnkrtTuAsASMΛt L) (fun g => I.geo.ks g) Dm (rkH I nE CLS) n +
      sr2lnkrtTuAsASMT6_tE g (sr2lnkrtTuAsASMΛt L) (fun g => I.geo.ks g) Dm (rkH I nE CLS) n +
      sr2lnkrtTuAsASMT6_tP g (sr2lnkrtTuAsASMΛt L) (fun g => I.geo.ks g) Dm (rkH I nE CLS) n + 20) n
      (rkH I nE CLS).nR (rkH I nE CLS).PV + 45 ≤
    sr2lnkrtTuNxCT n (sr2lnkrtTuAsASMZ_erS (fin2_tMs I) (fin2_tMs I) (fin2_tMs I)) n
      (sr2lnkrfdPkX L nc η I.N * I.N ^ sr2lnkreK0 L nc η) (sr2lnkrfdPkX L nc η I.N * I.N ^ sr2lnkreK0 L nc η) + 130 := by
  intro g Dm n
  obtain ⟨a, b, c⟩ := fin2_tTEP_le (om := om) H hnc hη nE CLS
  obtain ⟨p, q⟩ := fin2_PV_nR (om := om) H hnc hη
  rw [hnR, hPV]
  exact fin2_cr_arith a b c (fin2_LdT_mono q p)


/-- `Xz * 2^(3 rfdWm) <= Zfront` (the slack that pays the `30 w_k` deficit of `cj`; `4 Ka <= TSK`). -/
theorem fin2_X_slack (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) :
    I.N ^ sr2lnkrfdPkKa L nc η * 2 ^ (3 * sr2lnkrfdWm L nc) ≤ I.Zfront := by
  have hN2 : 2 ≤ I.N := fin2_N2 H hnc
  have hN1 : 1 ≤ I.N := by omega
  set a := I.N ^ sr2lnkrfdPkKa L nc η with ha
  have h2 : 2 ^ sr2lnkrfdWm L nc ≤ a :=
    (Nat.pow_le_pow_left hN2 _).trans (Nat.pow_le_pow_right hN1 (by unfold sr2lnkrfdPkKa; omega))
  have h3 : 2 ^ (3 * sr2lnkrfdWm L nc) ≤ a * a * a := by
    rw [show 3 * sr2lnkrfdWm L nc = sr2lnkrfdWm L nc + sr2lnkrfdWm L nc + sr2lnkrfdWm L nc by ring, pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul h2 h2) h2
  have hK : 4 * sr2lnkrfdPkKa L nc η ≤ sr2lnkrtTuAsTSK L nc om η := by
    unfold sr2lnkrtTuAsTSK sr2lnkrtTuAsB4K sr2lnkrtTuAsB4E0; omega
  have e4 : a * (a * a * a) = I.N ^ (4 * sr2lnkrfdPkKa L nc η) := by rw [ha, pow_mul']; ring
  have hM : 1 ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η := Nat.one_le_pow _ _ hN1
  calc a * 2 ^ (3 * sr2lnkrfdWm L nc) ≤ a * (a * a * a) := Nat.mul_le_mul_left _ h3
    _ = I.N ^ (4 * sr2lnkrfdPkKa L nc η) := e4
    _ ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η := Nat.pow_le_pow_right hN1 hK
    _ ≤ 4 * (I.N ^ sr2lnkrtTuAsTSK L nc om η) ^ 3 := by nlinarith [Nat.mul_le_mul hM hM]

/-- The real T mask time with `90 rfdWm` to spare. -/
theorem fin2_tT_slack (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) (nE CLS : ℕ) :
    sr2lnkrtTuAsASMT6_tT (bldRY_sg L nc om (bldMJ_nu L nc om I.lim.space (I.N ^ sr2lnkrfdPkKa L nc η)))
      (sr2lnkrtTuAsASMΛt L) (fun g => I.geo.ks g) ((sr2lcDigits I.φ).sum + 2 ^ sr2lnkreWm L nc * 2 ^ sr2lnkreWm L nc)
      (rkH I nE CLS) (I.geo.nktNPos I.steps) + 30 * (3 * sr2lnkrfdWm L nc) ≤ fin2_tMs I := by
  have K := sr2lnkrfd_pk_at hk hL nc om hnc hη.le H.hNall.2.1 H.pre.dom
  have hN1 : 1 ≤ I.N := by have := fin2_N2 H hnc; omega
  exact fin2_mskT_slack _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.pos_iff_ne_zero.mp (Nat.one_le_pow _ _ hN1))
    (fin2_X_slack (om := om) H hnc hη) K.fT (fin2_Dm_plan (om := om) H hnc hη) (fin2_Wm_plan (om := om) H hnc hη)

theorem fin2_cj_arith {tT tE tP tM l0 l1 l2 w W W' Wn n reW : ℕ} (a : tT + 30 * (3 * w) ≤ tM) (b : tE ≤ tM) (c : tP ≤ tM)
    (hW : W ≤ W') (hw : reW ≤ w) :
    15 + (sr2lnkrtTuChACnT n (sr2lnkrtTuNxMkT3 (15 * l0 + 30 * w + 200) (15 * l1 + 30 * w + 200) (15 * l2 + 30 * w + 200)
      W Wn n + tP + (40 + tT + tE) + 120) n + 100) + 45 ≤
    sr2lnkrtTuChACnT n (sr2lnkrtTuAsASMZ_enS tM tM tM (sr2lnkrtTuNxMkT3 (15 * l0 + 30 * reW + 200) (15 * l1 + 30 * reW + 200)
      (15 * l2 + 30 * reW + 200) W' Wn n)) n + 230 := by
  have h1 := fin2_LdT_mono hW (le_refl (2 ^ Wn))
  have h2 := fin2_LdT_mono hW (le_refl 2)
  have hs : sr2lnkrtTuNxMkT3 (15 * l0 + 30 * w + 200) (15 * l1 + 30 * w + 200) (15 * l2 + 30 * w + 200) W Wn n +
      tP + (40 + tT + tE) + 120 ≤ sr2lnkrtTuAsASMZ_enS tM tM tM (sr2lnkrtTuNxMkT3 (15 * l0 + 30 * reW + 200)
        (15 * l1 + 30 * reW + 200) (15 * l2 + 30 * reW + 200) W' Wn n) := by
    unfold sr2lnkrtTuNxMkT3 sr2lnkrtTuAsASMZ_enS; omega
  unfold sr2lnkrtTuChACnT sr2lnkrtTuNxCtT
  have := Nat.mul_le_mul_left n (Nat.add_le_add_right hs 120)
  omega


end Sr2lnkrtTuAsASMCase

end APSPResearch.Modular.SharedRows

-- ===== merged from ModSr2LayNestedKindRamTuAsASMBldFin2d =====
/-!
# BLDFIN2 d: the remaining `FinishSeven` comparisons (Dw, Mkt, Wb, Nb) in closed form

Agent BLDFIN2, 2026-12-25. New file.

## TABLE
| lemma | statement |
|---|---|
| `fin2_dw_arith` | `NxDwT (W5T a b .. XT β) TTx TFx β + 2 L + 2000` monotone in `XT`, `L` |
| `fin2_TtLT_mono` | `TtLT nA nT lA lT wm X _ PT` monotone in `X` |
| `fin2_wb_arith` | `WbTf Wn N Wm Cb R tT tE tP` monotone in `Wm tT tE tP` |
| `fin2_nb_arith` | the real NB time (`MkT3` at `w >= reWm`, mask `Wm`) `<=` the plan's (`tRdec` at `reWm`, `Wm'`) when the T time has `90 w` to spare |
| `fin2_dw_le` | the seed `tDw` (`finishTDw` at `X := X_pl`, `wm := reWm`, `Rm := TbR`) `<=` the plan's `tDw` (`nE <= edgeBound`) |
| `fin2_mkt_le` | the seed `tMkt` (`X := nTag`) `<=` the plan's `tMkt` |
| `fin2_wb_le`, `fin2_nb_le` | the seed `tWb`, `tNb` (`Wm <= TbW + 2 PkX`, the real `sg`, `Cb = N = nktNPos`, `R = Zfront`) `<=` the plan's |
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
namespace APSPResearch.Modular.SharedRows
open Light

@[gcongr] theorem fin2_TE_mono (n len wm V : ℕ) {tv tv' : ℕ} (h : tv ≤ tv') :
    sr2lnkrexeTE n len wm V tv ≤ sr2lnkrexeTE n len wm V tv' := by
  unfold sr2lnkrexeTE; gcongr

theorem fin2_StFxT_mono (nT nA lA lT wm X PA : ℕ) {lH lH' : ℕ} (h : lH ≤ lH') :
    sr2lnkrtEdStFxT nT nA lA lT wm X PA lH ≤ sr2lnkrtEdStFxT nT nA lA lT wm X PA lH' := by
  unfold sr2lnkrtEdStFxT sr2lnkrtEdStFvT; gcongr

theorem fin2_flatMap_len (g : ℕ → List ℕ) (hg : ∀ j, 1 ≤ (g j).length) :
    ∀ m, m ≤ ((List.range m).flatMap g).length
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append]
    have := fin2_flatMap_len g hg m
    have := hg m
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    omega

/-- `|HY| = 2 nb <= 6 nb <= |Tab|` (every table section is nonempty). -/
theorem fin2_HY_le_Tab (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc) :
    (sr2lnkreHY L nc).length ≤ (sr2lnkrfTab L nc om).length := by
  rw [sr2lnkreHY_length']
  have := fin2_flatMap_len (fun j => List.ofFn fun i : Fin (sr2lnkrfTL L nc j) => sr2lnkrfTS L nc om j i)
    (fun j => by
      simp only [List.length_ofFn]
      exact Nat.mul_pos (sr2lnkrtEdX_TR_pos L nc _ _) (Nat.two_pow_pos _)) (6 * L.nb)
  unfold sr2lnkrfTab sr2lnkrfCat
  omega

theorem fin2_dw_arith {a b lF lO wm XT XT' β TTx TFx TFx' L L' : ℕ} (h1 : XT ≤ XT') (h3 : TFx ≤ TFx') (h2 : L ≤ L') :
    sr2lnkrtTuNxDwT (sr2lnkrtEdW5T a b lF lO wm XT β) TTx TFx β + 2 * L + 2000 ≤
      sr2lnkrtTuNxDwT (sr2lnkrtEdW5T a b lF lO wm XT' β) TTx TFx' β + 2 * L' + 2000 := by
  unfold sr2lnkrtTuNxDwT sr2lnkrtEdW5T; omega

theorem fin2_TtLT_mono (nA nT lA lT wm : ℕ) {X X' : ℕ} (hX : X ≤ X') (p p' PT : ℕ) :
    sr2lnkrtEdTtLT nA nT lA lT wm X p PT ≤ sr2lnkrtEdTtLT nA nT lA lT wm X' p' PT := by
  unfold sr2lnkrtEdTtLT; gcongr

theorem fin2_WbT_mono (Wn N : ℕ) {tR tZ tD tR' tZ' tD' : ℕ} (a : tR ≤ tR') (b : tZ ≤ tZ') (c : tD ≤ tD') (Cb R : ℕ) :
    sr2lnkrtTuNxWbT Wn N tR tZ tD Cb R ≤ sr2lnkrtTuNxWbT Wn N tR' tZ' tD' Cb R := by
  unfold sr2lnkrtTuNxWbT sr2lnkrtTuNxWbFT sr2lnkrtTuNxCtT; gcongr

theorem fin2_QTDbT_mono (Wn N : ℕ) {Wm Wm' : ℕ} (h : Wm ≤ Wm') :
    sr2lnkrtTuAsQTDbT Wn N Wm ≤ sr2lnkrtTuAsQTDbT Wn N Wm' := by
  unfold sr2lnkrtTuAsQTDbT; gcongr

theorem fin2_wb_arith (Wn N Cb R : ℕ) {Wm Wm' tT tE tP tM : ℕ} (hW : Wm ≤ Wm') (a : tT ≤ tM) (b : tE ≤ tM) (c : tP ≤ tM) :
    sr2lnkrtTuWbTf Wn N Wm Cb R tT tE tP ≤ sr2lnkrtTuWbTf Wn N Wm' Cb R tM tM tM := by
  unfold sr2lnkrtTuWbTf
  exact fin2_WbT_mono _ _ (by omega) (by omega) (fin2_QTDbT_mono _ _ hW) _ _

theorem fin2_nb_arith (Wn N Cb R l0 l1 l2 : ℕ) {Wm Wm' W W' w reW tT tE tP tM : ℕ} (hW : Wm ≤ Wm') (hW2 : W ≤ W')
    (hw : reW ≤ w) (a : tT + 30 * (3 * w) ≤ tM) (b : tE ≤ tM) (c : tP ≤ tM) :
    sr2lnkrtTuNbTf Wn N Wm Cb R tT tE tP
      (sr2lnkrtTuNxMkT3 (15 * l0 + 30 * w + 200) (15 * l1 + 30 * w + 200) (15 * l2 + 30 * w + 200) W Wn N) ≤
    sr2lnkrtTuNbTf Wn N Wm' Cb R tM tM tM
      (sr2lnkrtTuNxMkT3 (15 * l0 + 30 * reW + 200) (15 * l1 + 30 * reW + 200) (15 * l2 + 30 * reW + 200) W' Wn N) := by
  unfold sr2lnkrtTuNbTf
  have h1 := fin2_LdT_mono hW2 (le_refl (2 ^ Wn))
  have h2 := fin2_LdT_mono hW2 (le_refl 2)
  refine fin2_WbT_mono _ _ ?_ (by omega) (fin2_QTDbT_mono _ _ hW) _ _
  unfold sr2lnkrtTuNxMkT3; omega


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
# BLDFIN2 e: the seed size record and `FinishSeven` on the real run (step 2 and the accounting of step 6)

Agent BLDFIN2, 2026-12-25. New file.

## TABLE
| item | definition / statement |
|---|---|
| `fin2_sg`, `fin2_Dm`, `fin2_tT/tE/tP` | the real mask signature (`Xz = N^Ka`, `fin2_maskR`), `Dm = sum + 4^wm`, the three real mask times at `Λt`, `rkH`, `nktNPos` |
| `fin2_tDw` | `finishTDw` at `X := X_pl`, `wm := reWm`, `Rm := TbR` (choice for the Dw producer: `hX : vf, a1f <= X_pl`) |
| `fin2_tMkx` | the plan's `ASMZ_mkx` itself (choice for the Mkx producer: `X := nFam * nI`) |
| `fin2_tMkt` | `200 + TtLT .. nTag ..` (the `RYa` tie at `X := nTag`) |
| `fin2_tWb WmW`, `fin2_tNb WmW` | `WbTf / NbTf Wn n WmW n Zfront tT tE tP (MkT3 .. rfdWm .. 2^rfdWm ..)` (`RXb/RXc` ties: `Cb = N = Nn = nktNPos`, `R = Zb = Zfront`, WB/NB `Wm := WmW`) |
| `fin2_seed sz0 nE CLS WmW` | `sz0` with exactly these five times (the other eight are overwritten by `finishSize`) |
| `fin2_Tfr`, `fin2_F0`, `fin2_Tfr_eq` | the left side of `Rg.mu.hT` (`BldRPGMuR.hT`, header args of `RQa.mu`); `F0'` with `Tfr :=` it; on the real run `Dt.Tfr = fin2_Tfr .. Dt.Q0d` (via `fin2_size_indep`, `fin2_Q0d_indep`: `finishSize` at `fin2_maskR` and `Q0d` do not read `F`) |
| `fin2_RE` | `finishRE` + `fin2_seven`: `BldRE3AtCP .. Dt -> BldRE3AtP .. Dt` on the real run |
| `fin2_seven` | **`FinishSeven Dt.Q0d (planB.sz N es)`** on `Dt = bldWM_Dt .. (finishSize .. (fin2_seed ..) (fin2_maskR ..)) (finishData ..)`, from `nE <= Zb` and `WmW <= TbW + 2 PkX` |

## `BldRE3AtCP.hsg` (RESOLVED 2026-12-25, option (B))
The cfg sig is at `bldMJ_sg S Zfront`; the plan's mask X slot is now `Xm := wbR = Zfront` (ASMZe/Design), and `qe` covers the
four E-stage evaluator times at `Xe := qeX = Ztail`. Proofs: `fin2f_tTEP_le`, `fin2h_ec/eg/er/en`, `fin2i_hsg`, `fin2i_hE`.
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
namespace APSPResearch.Modular.SharedRows
namespace Sr2lnkrtTuAsASMCase
open Sr2lnkrtTuAsBldA
noncomputable section

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}

def fin2_sg (I : Sr2lnkrtTuAsASMCase A) : Sr2lnkrtTuAsWP5aFree :=
  bldRY_sg L nc om (bldMJ_nu L nc om I.lim.space (I.N ^ sr2lnkrfdPkKa L nc η))

def fin2_Dm (I : Sr2lnkrtTuAsASMCase A) : ℕ := (sr2lcDigits I.φ).sum + 2 ^ sr2lnkreWm L nc * 2 ^ sr2lnkreWm L nc

def fin2_tT (I : Sr2lnkrtTuAsASMCase A) (nE CLS : ℕ) : ℕ :=
  sr2lnkrtTuAsASMT6_tT (fin2_sg I) (sr2lnkrtTuAsASMΛt L) (fun g => I.geo.ks g) (fin2_Dm I) (rkH I nE CLS) (I.geo.nktNPos I.steps)
def fin2_tE (I : Sr2lnkrtTuAsASMCase A) (nE CLS : ℕ) : ℕ :=
  sr2lnkrtTuAsASMT6_tE (fin2_sg I) (sr2lnkrtTuAsASMΛt L) (fun g => I.geo.ks g) (fin2_Dm I) (rkH I nE CLS) (I.geo.nktNPos I.steps)
def fin2_tP (I : Sr2lnkrtTuAsASMCase A) (nE CLS : ℕ) : ℕ :=
  sr2lnkrtTuAsASMT6_tP (fin2_sg I) (sr2lnkrtTuAsASMΛt L) (fun g => I.geo.ks g) (fin2_Dm I) (rkH I nE CLS) (I.geo.nktNPos I.steps)

/-- The Dw-stage `Dm` (`finishTDw`): `Dm_pl = PkX N^K0 2^reWm` (not `fin2_Dm`; `W5B.fdD` needs `FA.prod <= Dm`). -/
def fin2_DmDw (I : Sr2lnkrtTuAsASMCase A) : ℕ := sr2lnkrfdPkX L nc η I.N * I.N ^ sr2lnkreK0 L nc η * 2 ^ sr2lnkreWm L nc

def fin2_tDw (I : Sr2lnkrtTuAsASMCase A) (nE CLS : ℕ) : ℕ :=
  finishTDw I nE CLS ⟨sr2lnkrfdPkX L nc η I.N * I.N ^ sr2lnkreK0 L nc η, sr2lnkreWm L nc, sr2lnkreTbR L nc⟩

def fin2_tMkx (I : Sr2lnkrtTuAsASMCase A) : ℕ := sr2lnkrtTuAsASMZ_mkx hk hL nc om η I.N I.es

def fin2_tMkt (I : Sr2lnkrtTuAsASMCase A) : ℕ :=
  200 + sr2lnkrtEdTtLT (I.steps * (sr2lnkrtTuAsASMΛt L).G * I.geo.Kc * 5) (I.steps * (sr2lnkrtTuAsASMΛt L).G * I.geo.Kc * 2)
    (sr2lnkreFA L nc).wl.length (sr2lnkreFT L nc).wl.length (sr2lnkreWm L nc) (I.split.nTag I.steps)
    ((sr2lnkreFA L nc).bs (sr2lnkrtTuAsASMΛt L) I.steps I.geo.Kc (fun g => I.geo.ks g)).prod
    ((sr2lnkreFT L nc).bs (sr2lnkrtTuAsASMΛt L) I.steps I.geo.Kc (fun g => I.geo.ks g)).prod

def fin2_tWb (I : Sr2lnkrtTuAsASMCase A) (nE CLS WmW : ℕ) : ℕ :=
  sr2lnkrtTuWbTf (Wn L nc) (I.geo.nktNPos I.steps) WmW (I.geo.nktNPos I.steps) I.Zfront
    (fin2_tT I nE CLS) (fin2_tE I nE CLS) (fin2_tP I nE CLS)

def fin2_tNb (I : Sr2lnkrtTuAsASMCase A) (nE CLS WmW : ℕ) : ℕ :=
  sr2lnkrtTuNbTf (Wn L nc) (I.geo.nktNPos I.steps) WmW (I.geo.nktNPos I.steps) I.Zfront
    (fin2_tT I nE CLS) (fin2_tE I nE CLS) (fin2_tP I nE CLS)
    (sr2lnkrtTuNxMkT3 (15 * (wr L nc 0).length + 30 * sr2lnkrfdWm L nc + 200)
      (15 * (wr L nc 1).length + 30 * sr2lnkrfdWm L nc + 200) (15 * (wr L nc 2).length + 30 * sr2lnkrfdWm L nc + 200)
      (bldWM_Wm L nc) (Wn L nc) (I.geo.nktNPos I.steps))

/-- **The seed size record**: `sz0` with the five actual stage times. -/
def fin2_seed (I : Sr2lnkrtTuAsASMCase A) (sz0 : sr2lnkrtTuAsWP6cSz) (nE CLS WmW : ℕ) : sr2lnkrtTuAsWP6cSz :=
  { sz0 with tDw := fin2_tDw I nE CLS, tMkx := fin2_tMkx (hk := hk) (hL := hL) (om := om) I, tMkt := fin2_tMkt I,
             tWb := fin2_tWb I nE CLS WmW, tNb := fin2_tNb I nE CLS WmW }

variable {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}

theorem fin2_W_le (J : Sr2lnkrtTuAsASMCase A) (H : J.Ok) (hnc : 0 < nc) (hη : 0 < η) :
    bldWM_Wm L nc ≤ sr2lnkreTbW L nc om + 2 * sr2lnkrfdPkX L nc η J.N := by
  have K := sr2lnkrfd_pk_sz hk hL nc om hnc hη.le H.hNall.2.1 H.pre (nPv := J.fam.nPv) rfl
  have := K.hwm; unfold bldWM_Wm; omega

/-- **`FinishSeven` on the real run** (seed `fin2_seed`, mask `fin2_maskR`, `finishSize`, `finishData`). -/
theorem fin2_seven (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hnc : 0 < nc)
    (hη : 0 < η) (Ce : ℝ) (Ke Ne : ℕ)
    (J : Sr2lnkrtTuAsASMCase (planB (QE := QE) (m := m) (η := η) hset hF hnc hη Ce Ke Ne))
    (B : J.Loaded r μ' CLS nE nT) (H : J.Ok) (U : J.EdgeData μ' CLS nE nT)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz0 : sr2lnkrtTuAsWP6cSz) (F0 : Sr2lnkrtTuAsASMBldBData) (T0 : ℕ)
    (S0 : BldBStart J r μ' CLS nE nT) (WmW : ℕ)
    (hnE : nE ≤ J.Zb) (hWmW : WmW ≤ sr2lnkreTbW L nc om + 2 * sr2lnkrfdPkX L nc η J.N) :
    let sz := fin2_seed (hk := hk) (hL := hL) (om := om) J sz0 nE CLS WmW
    let R := fin2_maskR B H U hnc hη tm sz F0 S0
    let sz' := finishSize U (bldWM_Dt B H U hnc hη tm sz F0) sz R
    let F := finishData B H U hnc hη tm sz' F0 T0
    let Dt := bldWM_Dt B H U hnc hη tm sz' F
    FinishSeven Dt.Q0d ((planB (QE := QE) (m := m) (η := η) hset hF hnc hη Ce Ke Ne).sz J.N J.es) := by
  intro sz R sz' F Dt
  have T := fin2_tTEP_le (om := om) H hnc hη nE CLS
  have hD := fin2_Dm_plan (om := om) H hnc hη
  have hX := fin2_Xm (om := om) H hnc hη
  have W := fin2_W_le (om := om) J H hnc hη
  have hw : sr2lnkreWm L nc ≤ sr2lnkrfdWm L nc := by unfold sr2lnkrfdWm; omega
  have Tsl := fin2_tT_slack (om := om) H hnc hη nE CLS
  refine ⟨?_, le_rfl, ?_, fin2_cr_le (om := om) H hnc hη nE CLS rfl rfl, ?_, ?_, ?_⟩
  · obtain ⟨-, e1, e2, -⟩ := sr2lnkrtTuAsTP17_zties J.label J.cn nE (J.split.nBlk J.steps) (J.split.nFam J.steps)
      J.numJ J.nP J.PA (J.split.nTag J.steps)
    change finishTDw J nE CLS _ ≤ _
    unfold finishTDw sr2lnkrtTuChADwTD
    change _ + 2 * sr2lnkrexmLdT ((J.shape nE).nE * (J.shape nE).nW) (J.shape nE).nW + 2000 ≤ _
    unfold shape
    rw [e1, e2]
    exact fin2_dw_arith (fin2_XTET_mono _ _ le_rfl _) (fin2_StFxT_mono _ _ _ _ _ _ _ (fin2_HY_le_Tab L nc om))
      (fin2_LdT_mono (Nat.mul_le_mul_right _ hnE) le_rfl)
  · exact Nat.add_le_add_left (fin2_TtLT_mono _ _ _ _ _ (hX.1.trans hX.2.2.1) _ _ _) 200
  · exact fin2_cj_arith Tsl T.2.1 T.2.2 W hw
  · exact fin2_wb_arith _ _ _ _ hWmW T.1 T.2.1 T.2.2
  · exact fin2_nb_arith _ _ _ _ _ _ _ hWmW W hw Tsl T.2.1 T.2.2


/-- The left side of `Rg.mu.hT` (`BldRPGMuR.hT`) at the instance header (`RQa.mu`: `P0 = RPGPh`, `SL = numJ/nP + 1`,
`AO = 2`, `nPv = PA`, `ex = TP13Ex0 ..`, `hb = I.hT`) and the decoder record `Q`. -/
def fin2_Tfr (I : Sr2lnkrtTuAsASMCase A) (nE CLS : ℕ) (Q : Sr2lnkrtTuAsTLFDat) : ℕ :=
  let z := I.shape nE
  let ex := sr2lnkrtTuAsTP13Ex0 I.N nE I.EDG CLS (I.split.nTag I.steps / I.split.nFam I.steps) I.nP (L.np - 1)
  let hv := fun z' => sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv I.B0 z' I.RPGPh I.steps I.geo.Kc I.FR (I.split.nFam I.steps)
    (I.split.nBlk I.steps) (I.geo.PV I.steps) I.PA (I.numJ / I.nP + 1) 2 I.PA I.EDG I.POOL (I.fullQ nE).numR) ex
  (sr2lake3sStArgs (sr2lnkrtTuLayREP I.B0 z) z.nE I.B0 I.PB [I.EDG]).length + 2 + sr2lnkrtTuQrT z.nE +
    sr2lnkrtTuAsTLT I.PB (sr2lnkrtTuAsTDPCost (sr2lnkrtTuAsTP11fl (sr2lnkrtTuAsTP14b2 I.PB I.B0 z (hv (sr2lnkrtTuAsTP10z0 z)) I.hT Q)) +
      sr2lnkrtTuAsTLT I.PB 2 (sr2lnkrtTuAsTP14Lp2 I.B0 z (hv z) I.hT Q)) (sr2lnkrtTuAsTP14Lp1 I.B0 z (hv (sr2lnkrtTuAsTP10z0 z)) I.hT Q)

variable {I : Sr2lnkrtTuAsASMCase A}

/-- **`F0` with the correct `Tfr`** (step 2): `F0'` with `Tfr := fin2_Tfr` at the `Q0d` of the real run.
`Q0d` does not read `F` (`rfl`), so it is computed at `F0'`. -/
def fin2_F0 (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F0' : Sr2lnkrtTuAsASMBldBData) (S0 : BldBStart I r μ' CLS nE nT) :
    Sr2lnkrtTuAsASMBldBData :=
  let R := fin2_maskR B H U hnc hη tm sz F0' S0
  let sz' := finishSize U (bldWM_Dt B H U hnc hη tm sz F0') sz R
  { F0' with Tfr := fin2_Tfr I nE CLS (bldWM_Dt B H U hnc hη tm sz' F0').Q0d }



/-- `finishSize` at `fin2_maskR` does not read `F`. -/
theorem fin2_size_indep (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F F' : Sr2lnkrtTuAsASMBldBData) (S0 : BldBStart I r μ' CLS nE nT) :
    finishSize U (bldWM_Dt B H U hnc hη tm sz F) sz (fin2_maskR B H U hnc hη tm sz F S0) =
    finishSize U (bldWM_Dt B H U hnc hη tm sz F') sz (fin2_maskR B H U hnc hη tm sz F' S0) := by
  unfold finishSize
  rfl

/-- `Q0d` does not read `F`. -/
theorem fin2_Q0d_indep (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F F' : Sr2lnkrtTuAsASMBldBData) :
    (bldWM_Dt B H U hnc hη tm sz F).Q0d = (bldWM_Dt B H U hnc hη tm sz F').Q0d := rfl

/-- On the real run built from `fin2_F0`, `Dt.Tfr` is exactly the left side of `Rg.mu.hT` at `Dt.Q0d`. -/
theorem fin2_Tfr_eq (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F0' : Sr2lnkrtTuAsASMBldBData) (T0 : ℕ)
    (S0 : BldBStart I r μ' CLS nE nT) :
    let F0 := fin2_F0 B H U hnc hη tm sz F0' S0
    let R := fin2_maskR B H U hnc hη tm sz F0 S0
    let sz' := finishSize U (bldWM_Dt B H U hnc hη tm sz F0) sz R
    let F := finishData B H U hnc hη tm sz' F0 T0
    let Dt := bldWM_Dt B H U hnc hη tm sz' F
    Dt.Tfr = fin2_Tfr I nE CLS Dt.Q0d := by
  intro F0 R sz' F Dt
  have e1 : Dt.Tfr = F0.Tfr := rfl
  have e2 := fin2_size_indep B H U hnc hη tm sz F0' F0 S0
  rw [e1]
  change fin2_Tfr I nE CLS (bldWM_Dt B H U hnc hη tm
    (finishSize U (bldWM_Dt B H U hnc hη tm sz F0') sz (fin2_maskR B H U hnc hη tm sz F0' S0)) F0').Q0d = _
  rw [e2, fin2_Q0d_indep B H U hnc hη tm _ F0' F]


/-- **Step 6 on the real run**: `finishRE` with `fin2_seven`; what remains is the 51-field `BldRE3AtCP` on `Dt`. -/
def fin2_RE {D : Sr2lnkrtTuAsASMDesign} {Ne' : ℕ} (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hnc : 0 < nc)
    (hη : 0 < η) (Ce : ℝ) (Ke Ne : ℕ)
    (J : Sr2lnkrtTuAsASMCase (planB (QE := QE) (m := m) (η := η) hset hF hnc hη Ce Ke Ne))
    (B : J.Loaded r μ' CLS nE nT) (H : J.Ok) (U : J.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (tm : Sr2lnkrtTuAsASMBldHTimes) (sz0 : sr2lnkrtTuAsWP6cSz)
    (F0 : Sr2lnkrtTuAsASMBldBData) (T0 : ℕ) (S0 : BldBStart J r μ' CLS nE nT) (WmW : ℕ)
    (hnE : nE ≤ J.Zb) (hWmW : WmW ≤ sr2lnkreTbW L nc om + 2 * sr2lnkrfdPkX L nc η J.N) :
    let sz := fin2_seed (hk := hk) (hL := hL) (om := om) J sz0 nE CLS WmW
    let R := fin2_maskR B H U hnc hη tm sz F0 S0
    let sz' := finishSize U (bldWM_Dt B H U hnc hη tm sz F0) sz R
    let F := finishData B H U hnc hη tm sz' F0 T0
    let Dt := bldWM_Dt B H U hnc hη tm sz' F
    BldRE3AtCP B H U Tl Dt hnc hη → BldRE3AtP B H U Tl Dt hnc hη :=
  finishRE hset hF hnc hη Ce Ke Ne J B H U Tl tm _ F0 T0 _
    (fin2_seven hset hF hnc hη Ce Ke Ne J B H U tm sz0 F0 T0 S0 WmW hnE hWmW)


end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDFIN2 f: `hsg` on the real run (`ModSr2LayNestedKindRamTuAsASMBldFin2f`)

| name | content |
|---|---|
| `fin2f_tTEP_le` | the cfg's three sig mask times (`bldMJ_sg S Zfront`, `Dt1.Dm`, `bldRPh`) `<= fin2_tMs` (X slot `Zfront`) |
| `fin2f_hsg` | `BldRE3AtCP.hsg` for `Dt := bldWM_Dt ..` against `planB.sz` |
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
namespace APSPResearch.Modular.SharedRows
namespace Sr2lnkrtTuAsASMCase
open Sr2lnkrtTuAsBldA
noncomputable section

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}

/-- The cfg's mask times at the cfg's own signature (`Xz = Zfront`), `<=` the plan's mask time. -/
theorem fin2f_tTEP_le (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) (nE CLS ID : ℕ) :
    let g := bldMJ_sg L nc om I.lim.space I.Zfront
    let Dm := (sr2lcDigits I.φ).sum + 2 ^ sr2lnkreWm L nc * 2 ^ sr2lnkreWm L nc
    sr2lnkrtTuAsASMT6_tT g (sr2lnkrtTuAsASMΛt L) (fun g => I.geo.ks g) Dm (I.bldRPh nE CLS ID) (I.geo.nktNPos I.steps) ≤ fin2_tMs I ∧
    sr2lnkrtTuAsASMT6_tE g (sr2lnkrtTuAsASMΛt L) (fun g => I.geo.ks g) Dm (I.bldRPh nE CLS ID) (I.geo.nktNPos I.steps) ≤ fin2_tMs I ∧
    sr2lnkrtTuAsASMT6_tP g (sr2lnkrtTuAsASMΛt L) (fun g => I.geo.ks g) Dm (I.bldRPh nE CLS ID) (I.geo.nktNPos I.steps) ≤ fin2_tMs I := by
  intro g Dm
  have K := sr2lnkrfd_pk_at hk hL nc om hnc hη.le H.hNall.2.1 H.pre.dom
  have hD := fin2_Dm_plan (om := om) H hnc hη
  have hW := fin2_Wm_plan (om := om) H hnc hη
  have eF : (sr2lnkreFF L nc).wl.length = (sr2lnkreFT L nc).wl.length := by simp [sr2lnkreFF, sr2lnkreFT]
  have eH : (sr2lnkreFF L nc).nk = 2 := rfl
  refine ⟨?_, ?_, ?_⟩
  · exact fin2_mskT_le _ _ _ _ _ _ _ _ _ _ _ _ _ (le_refl I.Zfront) K.fT hD hW
  · have e0 : (sr2lnkreWE0 L nc).length = (sr2lnkreWF L nc).length := by rw [sr2lnkreWE0_length, sr2lnkreWF_length]
    have e1 : (sr2lnkreWE1 L nc).length = (sr2lnkreWO L nc).length := by rw [sr2lnkreWE1_length, sr2lnkreWO_length]
    exact fin2_mskE_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e0 e1 eF (le_refl I.Zfront) K.fF hD hW
  · exact fin2_mskT_le _ _ _ _ _ _ _ _ _ _ _ _ _ (le_refl I.Zfront) K.fT hD hW


end
end Sr2lnkrtTuAsASMCase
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
# BLDFIN2 g: monotonicity of the E-stage time forms (`ModSr2LayNestedKindRamTuAsASMBldFin2g`)

| name | content |
|---|---|
| `fin2g_TR_le`, `_TS_le`, `_TE_le`, `_TEL_le`, `_TDL_le` | the table-walk forms, monotone in every argument (incl. `wm`) |
| `fin2g_TtLT_le`, `_IvT_le`, `_TWInT_le` | the EC/EG evaluator times, monotone |
| `fin2g_ErT_le`, `_EnT_le`, `_MkT3_le` | the ER/EN evaluator times and the decoder mask time, monotone |
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
namespace APSPResearch.Modular.SharedRows

theorem fin2g_TR_le {n len wm n' len' wm' : ℕ} (a : n ≤ n') (b : len ≤ len') (c : wm ≤ wm') :
    sr2lnkrexrTR n len wm ≤ sr2lnkrexrTR n' len' wm' := by
  unfold sr2lnkrexrTR; omega

theorem fin2g_TS_le {n len wm n' len' wm' : ℕ} (a : n ≤ n') (b : len ≤ len') (c : wm ≤ wm') :
    Sr2lnkrexG.sr2lnkrexrTS n len wm ≤ Sr2lnkrexG.sr2lnkrexrTS n' len' wm' := by
  unfold Sr2lnkrexG.sr2lnkrexrTS
  have := Nat.mul_le_mul a (Nat.add_le_add_right (fin2g_TR_le a b c) 200); omega

theorem fin2g_TE_le {n len wm V tv n' len' wm' V' tv' : ℕ} (a : n ≤ n') (b : len ≤ len') (c : wm ≤ wm') (d : V ≤ V')
    (e : tv ≤ tv') : sr2lnkrexeTE n len wm V tv ≤ sr2lnkrexeTE n' len' wm' V' tv' := by
  unfold sr2lnkrexeTE
  have := fin2g_TR_le a b c; have := fin2g_TS_le a b c
  have := Nat.mul_le_mul a (show tv + sr2lnkrexrTR n len wm + Sr2lnkrexG.sr2lnkrexrTS n len wm + 30 * V + 450 ≤
    tv' + sr2lnkrexrTR n' len' wm' + Sr2lnkrexG.sr2lnkrexrTS n' len' wm' + 30 * V' + 450 by omega)
  omega

theorem fin2g_pow_le {w w' : ℕ} (c : w ≤ w') : 2 ^ w ≤ 2 ^ w' := Nat.pow_le_pow_right two_pos c

theorem fin2g_TEL_le {n len wm V tv n' len' wm' V' tv' : ℕ} (a : n ≤ n') (b : len ≤ len') (c : wm ≤ wm') (d : V ≤ V')
    (e : tv ≤ tv') : sr2lnkrexeTEL n len wm V tv ≤ sr2lnkrexeTEL n' len' wm' V' tv' := by
  unfold sr2lnkrexeTEL
  have := fin2g_TR_le a b c; have := fin2g_TS_le a b c
  have := fin2_LdT_mono d (fin2g_pow_le c)
  have := Nat.mul_le_mul a (show tv + sr2lnkrexrTR n len wm + Sr2lnkrexG.sr2lnkrexrTS n len wm + sr2lnkrexmLdT V (2 ^ wm) + 450 ≤
    tv' + sr2lnkrexrTR n' len' wm' + Sr2lnkrexG.sr2lnkrexrTS n' len' wm' + sr2lnkrexmLdT V' (2 ^ wm') + 450 by omega)
  omega

theorem fin2g_TDL_le {X P n len wm X' P' n' len' wm' : ℕ} (hX : X ≤ X') (hP : P ≤ P') (a : n ≤ n') (b : len ≤ len')
    (c : wm ≤ wm') : sr2lnkrexeTDL X P n len wm ≤ sr2lnkrexeTDL X' P' n' len' wm' := by
  unfold sr2lnkrexeTDL
  have := fin2g_TR_le a b c; have := fin2g_TS_le a b c
  have := fin2_LdT_mono hX hP; have := fin2_LdT_mono hX (fin2g_pow_le c)
  omega

theorem fin2g_TtLT_le {nA nT lA lT wm X p PT nA' nT' lA' lT' wm' X' p' PT' : ℕ} (a : nA ≤ nA') (b : nT ≤ nT')
    (c : lA ≤ lA') (d : lT ≤ lT') (e : wm ≤ wm') (hX : X ≤ X') (hP : PT ≤ PT') :
    sr2lnkrtEdTtLT nA nT lA lT wm X p PT ≤ sr2lnkrtEdTtLT nA' nT' lA' lT' wm' X' p' PT' := by
  unfold sr2lnkrtEdTtLT
  exact fin2g_TE_le a c e (fin2g_pow_le e) (by have := fin2g_TDL_le hX hP b d e; omega)

theorem fin2g_IvT_le {nT X PA nA lA wm lH nT' X' PA' nA' lA' wm' lH' : ℕ} (a : nT ≤ nT') (hX : X ≤ X') (hP : PA ≤ PA')
    (b : nA ≤ nA') (c : lA ≤ lA') (e : wm ≤ wm') (f : lH ≤ lH') :
    sr2lnkrtTuNxIvT nT X PA nA lA wm lH ≤ sr2lnkrtTuNxIvT nT' X' PA' nA' lA' wm' lH' := by
  unfold sr2lnkrtTuNxIvT
  have := fin2g_TDL_le hX hP b c e; have := fin2_LdT_mono hP (fin2g_pow_le e)
  omega

theorem fin2g_TWInT_le {nT nA lA lT wm X PA lH nT' nA' lA' lT' wm' X' PA' lH' : ℕ} (a : nT ≤ nT') (b : nA ≤ nA')
    (c : lA ≤ lA') (d : lT ≤ lT') (e : wm ≤ wm') (hX : X ≤ X') (hP : PA ≤ PA') (f : lH ≤ lH') :
    sr2lnkrtTuAsTWInT nT nA lA lT wm X PA lH ≤ sr2lnkrtTuAsTWInT nT' nA' lA' lT' wm' X' PA' lH' := by
  unfold sr2lnkrtTuAsTWInT
  exact fin2g_TEL_le a d e hP (fin2g_IvT_le a hX hP b c e f)

theorem fin2g_PkT_le {m tS tF m' tS' tF' : ℕ} (a : m ≤ m') (b : tS ≤ tS') (c : tF ≤ tF') :
    sr2lnkrtTuNxPkT m tS tF ≤ sr2lnkrtTuNxPkT m' tS' tF' := by
  unfold sr2lnkrtTuNxPkT
  have := Nat.mul_le_mul a (show tS + tF + 260 ≤ tS' + tF' + 260 by omega); omega

theorem fin2g_ErT_le {m tS tF Cb X Y m' tS' tF' Cb' X' Y' : ℕ} (a : m ≤ m') (b : tS ≤ tS') (c : tF ≤ tF')
    (d : Cb ≤ Cb') (hX : X ≤ X') (hY : Y ≤ Y') :
    sr2lnkrtTuNxErT m tS tF Cb X Y ≤ sr2lnkrtTuNxErT m' tS' tF' Cb' X' Y' := by
  unfold sr2lnkrtTuNxErT sr2lnkrtTuNxCtT
  have := fin2g_PkT_le a b c; have := fin2_LdT_mono hX hY
  have := Nat.mul_le_mul a (show tS + 120 ≤ tS' + 120 by omega); omega

theorem fin2g_EnT_le {m tS tF X Y m' tS' tF' X' Y' : ℕ} (a : m ≤ m') (b : tS ≤ tS') (c : tF ≤ tF')
    (hX : X ≤ X') (hY : Y ≤ Y') :
    sr2lnkrtTuNxEnT m tS tF X Y ≤ sr2lnkrtTuNxEnT m' tS' tF' X' Y' := by
  unfold sr2lnkrtTuNxEnT
  have := fin2g_PkT_le a b c; have := fin2_LdT_mono hX hY; omega

theorem fin2g_MkT3_le (t0 t1 t2 Wn n : ℕ) {Wm Wm' : ℕ} (h : Wm ≤ Wm') :
    sr2lnkrtTuNxMkT3 t0 t1 t2 Wm Wn n ≤ sr2lnkrtTuNxMkT3 t0 t1 t2 Wm' Wn n := by
  unfold sr2lnkrtTuNxMkT3
  have := fin2_LdT_mono h (le_refl (2 ^ Wn)); have := fin2_LdT_mono h (le_refl 2); omega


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
# BLDFIN2 h: the four E-stage evaluator times of the real cfg against `qe` (`ModSr2LayNestedKindRamTuAsASMBldFin2h`)

| name | content |
|---|---|
| `fin2h_cfg` | the real cfg (`bldWM_Dt.cfg`, `Dm` = the RDa digit bound, `h = bldRPh`) |
| `fin2h_qC/qG/qR/qN` | the four summands of `ASMZ_qe` at the instance (`Xe = Ztail`) |
| `fin2h_ec/eg/er/en` | `cfg.tbE* <= fin2h_q*` |
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
namespace APSPResearch.Modular.SharedRows
namespace Sr2lnkrtTuAsASMCase
open Sr2lnkrtTuAsBldA
noncomputable section

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}

def fin2h_cfg (I : Sr2lnkrtTuAsASMCase A) (nE CLS ID : ℕ) : Sr2lnkrtTuAsNU1Cfg :=
  bldRB_cfgE I.split I.steps (bldMJ_sg L nc om I.lim.space I.Zfront) (sr2lnkrtTuAsASMΛt L) (fun g => I.geo.ks g)
    ((sr2lcDigits I.φ).sum + 2 ^ sr2lnkreWm L nc * 2 ^ sr2lnkreWm L nc) (I.bldRPh nE CLS ID) I.hT I.PH (bldWM_Wm L nc)
    (sr2lnkrtTuAsQTDbT (Sr2lnkrtTuAsBldA.sg L nc om).sig_WnT (I.geo.nktNPos I.steps) (bldWM_Wm L nc))
    (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) I.Ztail I.nP

def fin2h_X (I : Sr2lnkrtTuAsASMCase A) : ℕ := sr2lnkrfdPkX L nc η I.N * I.N ^ sr2lnkreK0 L nc η
def fin2h_Wm (I : Sr2lnkrtTuAsASMCase A) : ℕ := sr2lnkreTbW L nc om + 2 * sr2lnkrfdPkX L nc η I.N
def fin2h_tF (I : Sr2lnkrtTuAsASMCase A) : ℕ :=
  sr2lnkrtTuAsQTDbT (Wn L nc) (I.geo.nktNPos I.steps) (fin2h_Wm (om := om) I)

def fin2h_qC (I : Sr2lnkrtTuAsASMCase A) : ℕ :=
  sr2lnkrtEdTtLT (I.steps * (sr2lnkreΛ L).G * I.geo.Kc * 5) (I.steps * (sr2lnkreΛ L).G * I.geo.Kc * 2)
    (sr2lnkreFA L nc).wl.length (sr2lnkreFT L nc).wl.length (sr2lnkreWm L nc) I.Ztail 0
    ((sr2lnkreFT L nc).bs (sr2lnkreΛ L) I.steps I.geo.Kc I.geo.ks).prod + 500

def fin2h_qG (I : Sr2lnkrtTuAsASMCase A) : ℕ :=
  sr2lnkrtTuAsTWInT (I.steps * (sr2lnkreΛ L).G * I.geo.Kc * 2) (I.steps * (sr2lnkreΛ L).G * I.geo.Kc * 5)
    (sr2lnkreFA L nc).wl.length (sr2lnkreFT L nc).wl.length (sr2lnkreWm L nc) I.Ztail
    ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) I.steps I.geo.Kc I.geo.ks).prod (sr2lnkreFT L nc).wl.length + 400

def fin2h_qR (I : Sr2lnkrtTuAsASMCase A) : ℕ :=
  sr2lnkrtTuNxErT (I.geo.nktNPos I.steps) (sr2lnkrtTuAsASMZ_erS (fin2_tMs I) (fin2_tMs I) (fin2_tMs I))
    (fin2h_tF (om := om) I) (I.geo.nktNPos I.steps) I.Ztail (fin2h_X I) + 405

def fin2h_qN (I : Sr2lnkrtTuAsASMCase A) : ℕ :=
  sr2lnkrtTuNxEnT (I.geo.nktNPos I.steps) (sr2lnkrtTuAsASMZ_enS (fin2_tMs I) (fin2_tMs I) (fin2_tMs I)
    (sr2lnkrtTuNxMkT3 (15 * (wr L nc 0).length + 30 * sr2lnkreWm L nc + 200) (15 * (wr L nc 1).length + 30 * sr2lnkreWm L nc + 200)
      (15 * (wr L nc 2).length + 30 * sr2lnkreWm L nc + 200) (fin2h_Wm (om := om) I) (Wn L nc) (I.geo.nktNPos I.steps)))
    (fin2h_tF (om := om) I) I.Ztail (fin2h_X I) + 815

variable {I : Sr2lnkrtTuAsASMCase A}

theorem fin2h_G : sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η I.N I.es) = L.nb := (sr2lnkre_G nc η I.N I.es).symm

theorem fin2h_lFA : (sr2lnkrtTuAsNU11_FA I.geo).wl.length = (sr2lnkreFA L nc).wl.length := by
  have hG := fin2h_G (I := I)
  simp [sr2lnkrtTuAsNU11_FA, sr2lnkrtTuAsNU11_famOf, sr2lnkreFA, geo, hG, Nat.mul_comm]

theorem fin2h_lecT : (sr2lnkrtTuAsNU11_ecFT I.geo).wl.length = (sr2lnkreFT L nc).wl.length := by
  have hG := fin2h_G (I := I)
  simp [sr2lnkrtTuAsNU11_ecFT, sr2lnkrtTuAsNU11_famOf, sr2lnkreFT, geo, hG, Nat.mul_comm]

theorem fin2h_legT : (sr2lnkrtTuAsNU11_egFT I.geo I.split).wl.length = (sr2lnkreFT L nc).wl.length := by
  have hG := fin2h_G (I := I)
  simp [sr2lnkrtTuAsNU11_egFT, sr2lnkrtTuAsNU11_famOf, sr2lnkreFT, geo, hG, Nat.mul_comm]

theorem fin2h_pA : ((sr2lnkrtTuAsNU11_FA I.geo).bs (sr2lnkrtTuAsASMΛt L) I.steps I.geo.Kc (fun g => I.geo.ks g)).prod =
    ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) I.steps I.geo.Kc I.geo.ks).prod :=
  congrArg List.prod ((sr2lnkrtTuAsNU11_hbA I.geo I.steps _ (sr2lnkrtTuAsASMΛt L) _ (sr2lnkre_G nc η I.N I.es) rfl rfl).trans
    (sr2lnkre_FA_bs hk hL nc om η I.N I.es _).symm)

theorem fin2h_pT : ((sr2lnkrtTuAsNU11_ecFT I.geo).bs (sr2lnkrtTuAsASMΛt L) I.steps I.geo.Kc (fun g => I.geo.ks g)).prod =
    ((sr2lnkreFT L nc).bs (sr2lnkreΛ L) I.steps I.geo.Kc I.geo.ks).prod :=
  congrArg List.prod ((sr2lnkrtTuAsNU11_hbT I.geo I.split I.steps _ (sr2lnkrtTuAsASMΛt L) _ (sr2lnkre_G nc η I.N I.es) rfl rfl).trans
    (sr2lnkre_FT_bs hk hL nc om η I.N I.es _).symm)

theorem fin2h_wm : sr2lnkrtTuAsNU11_wm I.geo I.split ≤ sr2lnkreWm L nc := sr2lnkrtTuAsWP4e_wm_le hk hL nc om

theorem fin2h_ec (nE CLS ID : ℕ) : (fin2h_cfg I nE CLS ID).tbEc ≤ fin2h_qC I := by
  show sr2lnkrtTuAsNU8ClT I.steps (sr2lnkrtTuAsASMΛt L) I.geo.Kc (sr2lnkrtTuAsNU11_ecFT I.geo) (sr2lnkrtTuAsNU11_FA I.geo)
    (sr2lnkrtTuAsNU11_wm I.geo I.split) I.Ztail (fun g => I.geo.ks g) ≤ _
  unfold sr2lnkrtTuAsNU8ClT fin2h_qC
  rw [fin2h_lFA, fin2h_lecT, fin2h_pT (hk := hk) (om := om)]
  exact Nat.add_le_add_right (fin2g_TtLT_le le_rfl le_rfl le_rfl le_rfl (fin2h_wm (om := om)) le_rfl le_rfl) 500


theorem fin2h_eg (nE CLS ID : ℕ) : (fin2h_cfg I nE CLS ID).tbEg ≤ fin2h_qG I := by
  show sr2lnkrtTuAsTWInT (I.steps * (sr2lnkrtTuAsASMΛt L).G * I.geo.Kc * 2) (I.steps * (sr2lnkrtTuAsASMΛt L).G * I.geo.Kc * 5)
    (sr2lnkrtTuAsNU11_FA I.geo).wl.length (sr2lnkrtTuAsNU11_egFT I.geo I.split).wl.length (sr2lnkrtTuAsNU11_wm I.geo I.split)
    I.Ztail ((sr2lnkrtTuAsNU11_FA I.geo).bs (sr2lnkrtTuAsASMΛt L) I.steps I.geo.Kc (fun g => I.geo.ks g)).prod
    (sr2lnkrtTuAsNU11_HY I.geo I.split).length + 400 ≤ _
  unfold sr2lnkrtTuAsNU11_HY fin2h_qG
  rw [fin2h_lFA, fin2h_legT, fin2h_pA (hk := hk) (om := om)]
  exact Nat.add_le_add_right (fin2g_TWInT_le le_rfl le_rfl le_rfl le_rfl (fin2h_wm (om := om)) le_rfl le_rfl le_rfl) 400


theorem fin2h_er (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) (nE CLS ID : ℕ) :
    (fin2h_cfg I nE CLS ID).tbEr ≤ fin2h_qR (om := om) I := by
  have T := fin2f_tTEP_le (om := om) H hnc hη nE CLS ID
  show sr2lnkrtTuNxErT (I.geo.nktNPos I.steps)
    (40 + sr2lnkrtTuAsASMT6_tT (bldMJ_sg L nc om I.lim.space I.Zfront) (sr2lnkrtTuAsASMΛt L) (fun g => I.geo.ks g)
        ((sr2lcDigits I.φ).sum + 2 ^ sr2lnkreWm L nc * 2 ^ sr2lnkreWm L nc) (I.bldRPh nE CLS ID) (I.geo.nktNPos I.steps) +
      sr2lnkrtTuAsASMT6_tE (bldMJ_sg L nc om I.lim.space I.Zfront) (sr2lnkrtTuAsASMΛt L) (fun g => I.geo.ks g)
        ((sr2lcDigits I.φ).sum + 2 ^ sr2lnkreWm L nc * 2 ^ sr2lnkreWm L nc) (I.bldRPh nE CLS ID) (I.geo.nktNPos I.steps) +
      sr2lnkrtTuAsASMT6_tP (bldMJ_sg L nc om I.lim.space I.Zfront) (sr2lnkrtTuAsASMΛt L) (fun g => I.geo.ks g)
        ((sr2lcDigits I.φ).sum + 2 ^ sr2lnkreWm L nc * 2 ^ sr2lnkreWm L nc) (I.bldRPh nE CLS ID) (I.geo.nktNPos I.steps) + 20)
    (sr2lnkrtTuAsQTDbT (Wn L nc) (I.geo.nktNPos I.steps) (bldWM_Wm L nc)) (I.geo.nktNPos I.steps) I.Ztail
    (I.geo.PV I.steps) + 405 ≤ _
  unfold fin2h_qR fin2h_tF fin2h_Wm fin2h_X sr2lnkrtTuAsASMZ_erS
  exact Nat.add_le_add_right (fin2g_ErT_le le_rfl (by omega) (fin2_QTDbT_mono _ _ (fin2_W_le I H hnc hη)) le_rfl le_rfl
    (fin2_PV_nR (om := om) H hnc hη).1) 405


theorem fin2h_en (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) (nE CLS ID : ℕ) :
    (fin2h_cfg I nE CLS ID).tbEn ≤ fin2h_qN (om := om) I := by
  have T := fin2f_tTEP_le (om := om) H hnc hη nE CLS ID
  have hs := sr2lnkrfd_pk_sz hk hL nc om hnc hη.le H.hNall.2.1 H.pre (nPv := I.fam.nPv) rfl
  have hN1 : 1 ≤ I.N := by have := fin2_N2 (om := om) H hnc; omega
  have hX : sr2lnkrfdPkX L nc η I.N ≤ fin2h_X I := Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hN1)
  have hY : max I.nP (I.geo.PA I.steps) ≤ fin2h_X I := max_le (hs.hP.trans hX) (hs.hPA.trans hX)
  have e0 : sr2lnkrtTuAsASMT6_wr I.geo 0 = wr L nc 0 := wr_eq hk hL nc om η I.N I.es 0
  have e1 : sr2lnkrtTuAsASMT6_wr I.geo 1 = wr L nc 1 := wr_eq hk hL nc om η I.N I.es 1
  have e2 : sr2lnkrtTuAsASMT6_wr I.geo 2 = wr L nc 2 := wr_eq hk hL nc om η I.N I.es 2
  show sr2lnkrtTuNxEnT (I.geo.nktNPos I.steps)
    (sr2lnkrtTuNxMkT3 (15 * (sr2lnkrtTuAsASMT6_wr I.geo 0).length + 30 * sr2lnkreWm L nc + 200)
        (15 * (sr2lnkrtTuAsASMT6_wr I.geo 1).length + 30 * sr2lnkreWm L nc + 200)
        (15 * (sr2lnkrtTuAsASMT6_wr I.geo 2).length + 30 * sr2lnkreWm L nc + 200) (bldWM_Wm L nc) (Wn L nc)
        (I.geo.nktNPos I.steps) +
      sr2lnkrtTuAsASMT6_tP (bldMJ_sg L nc om I.lim.space I.Zfront) (sr2lnkrtTuAsASMΛt L) (fun g => I.geo.ks g)
        ((sr2lcDigits I.φ).sum + 2 ^ sr2lnkreWm L nc * 2 ^ sr2lnkreWm L nc) (I.bldRPh nE CLS ID) (I.geo.nktNPos I.steps) +
      (40 + sr2lnkrtTuAsASMT6_tT (bldMJ_sg L nc om I.lim.space I.Zfront) (sr2lnkrtTuAsASMΛt L) (fun g => I.geo.ks g)
        ((sr2lcDigits I.φ).sum + 2 ^ sr2lnkreWm L nc * 2 ^ sr2lnkreWm L nc) (I.bldRPh nE CLS ID) (I.geo.nktNPos I.steps) +
      sr2lnkrtTuAsASMT6_tE (bldMJ_sg L nc om I.lim.space I.Zfront) (sr2lnkrtTuAsASMΛt L) (fun g => I.geo.ks g)
        ((sr2lcDigits I.φ).sum + 2 ^ sr2lnkreWm L nc * 2 ^ sr2lnkreWm L nc) (I.bldRPh nE CLS ID) (I.geo.nktNPos I.steps)) + 120)
    (sr2lnkrtTuAsQTDbT (Wn L nc) (I.geo.nktNPos I.steps) (bldWM_Wm L nc)) I.Ztail
    (max I.nP (I.geo.PA I.steps)) + 815 ≤ _
  unfold fin2h_qN fin2h_tF sr2lnkrtTuAsASMZ_enS
  rw [e0, e1, e2]
  have hR := fin2g_MkT3_le (15 * (wr L nc 0).length + 30 * sr2lnkreWm L nc + 200) (15 * (wr L nc 1).length + 30 * sr2lnkreWm L nc + 200)
    (15 * (wr L nc 2).length + 30 * sr2lnkreWm L nc + 200) (Wn L nc) (I.geo.nktNPos I.steps) (fin2_W_le I H hnc hη)
  exact Nat.add_le_add_right (fin2g_EnT_le le_rfl (by unfold fin2h_Wm; omega)
    (fin2_QTDbT_mono _ _ (fin2_W_le I H hnc hη)) le_rfl hY) 815


end
end Sr2lnkrtTuAsASMCase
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
# BLDFIN2 i: `hsg`, `hEg hEr hEn hEc` of `BldRE3AtCP` on the real run (`ModSr2LayNestedKindRamTuAsASMBldFin2i`)

| name | content |
|---|---|
| `fin2i_hsg` | `SgMT2 pl.sig.Q pl.sig.tT pl.sig.tE pl.sig.tP <= (planB.sz N es).sg` (`Q <= nktNPos`, the three cfg mask times `<= fin2_tMs`) |
| `fin2i_qe` | `qC + qG + qR + qN <= (nPos + 1) * sz.qe` (`sz.qe` is that sum, `ASMZ_qe` at `Xe = qeX = Ztail`) |
| `fin2i_hEc/hEg/hEr/hEn` | `pl.e*.tb <= (nPos + 1) * sz.qe` |
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace APSPResearch.Modular.SharedRows
namespace Sr2lnkrtTuAsASMCase
open Sr2lnkrtTuAsBldA
noncomputable section

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}

theorem fin2i_SgMT2_le {Q tT tE tP Q' tT' tE' tP' : ℕ} (q : Q ≤ Q') (a : tT ≤ tT') (b : tE ≤ tE') (c : tP ≤ tP') :
    sr2lnkrtTuTlSgMT2 Q tT tE tP ≤ sr2lnkrtTuTlSgMT2 Q' tT' tE' tP' := by
  unfold sr2lnkrtTuTlSgMT2; omega

variable (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hnc : 0 < nc) (hη : 0 < η) (Ce : ℝ) (Ke Ne : ℕ)
  {J : Sr2lnkrtTuAsASMCase (planB (QE := QE) (m := m) (η := η) hset hF hnc hη Ce Ke Ne)}

theorem fin2i_hsg (B : J.Loaded r μ' CLS nE nT) (H : J.Ok) (U : J.EdgeData μ' CLS nE nT)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData) :
    let pl := bldRPpl B H U (bldWM_Dt B H U hnc hη tm sz F)
    sr2lnkrtTuTlSgMT2 pl.sig.Q pl.sig.tT pl.sig.tE pl.sig.tP ≤
      ((planB (QE := QE) (m := m) (η := η) hset hF hnc hη Ce Ke Ne).sz J.N J.es).sg := by
  intro pl
  have T := fin2f_tTEP_le (om := om) H hnc hη nE CLS (sr2lnkrtTuChAID J.B0 (J.shape nE))
  have hQ : J.geo.nktNPos J.steps / (J.geo.nktW * 3 * J.geo.Kc) ≤ J.geo.nktNPos J.steps := Nat.div_le_self _ _
  change sr2lnkrtTuTlSgMT2 (J.geo.nktNPos J.steps / (J.geo.nktW * 3 * J.geo.Kc))
      (fin2h_cfg J nE CLS (sr2lnkrtTuChAID J.B0 (J.shape nE))).tT
      (fin2h_cfg J nE CLS (sr2lnkrtTuChAID J.B0 (J.shape nE))).tE
      (fin2h_cfg J nE CLS (sr2lnkrtTuChAID J.B0 (J.shape nE))).tP ≤
    sr2lnkrtTuTlSgMT2 (J.geo.nktNPos J.steps) (fin2_tMs J) (fin2_tMs J) (fin2_tMs J)
  obtain ⟨a, b, c⟩ := T
  exact fin2i_SgMT2_le hQ a b c


theorem fin2i_qe (B : J.Loaded r μ' CLS nE nT) :
    fin2h_qC J + fin2h_qG J + fin2h_qR (om := om) J + fin2h_qN (om := om) J ≤
      (J.geo.nktNPos J.steps + 1) * ((planB (QE := QE) (m := m) (η := η) hset hF hnc hη Ce Ke Ne).sz J.N J.es).qe := by
  change _ ≤ (J.geo.nktNPos J.steps + 1) * (fin2h_qC J + fin2h_qG J + fin2h_qR (om := om) J + fin2h_qN (om := om) J)
  exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)


/-- **The four E-stage fields** of `BldRE3AtCP` on the real run. -/
theorem fin2i_hE (B : J.Loaded r μ' CLS nE nT) (H : J.Ok) (U : J.EdgeData μ' CLS nE nT)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData) :
    let pl := bldRPpl B H U (bldWM_Dt B H U hnc hη tm sz F)
    let Y := (J.geo.nktNPos J.steps + 1) * ((planB (QE := QE) (m := m) (η := η) hset hF hnc hη Ce Ke Ne).sz J.N J.es).qe
    pl.eg.tb ≤ Y ∧ pl.er.tb ≤ Y ∧ pl.en.tb ≤ Y ∧ pl.ec.tb ≤ Y := by
  intro pl Y
  have q := fin2i_qe hset hF hnc hη Ce Ke Ne (om := om) B
  have c := fin2h_ec (hk := hk) (om := om) (I := J) nE CLS (sr2lnkrtTuChAID J.B0 (J.shape nE))
  have g := fin2h_eg (hk := hk) (om := om) (I := J) nE CLS (sr2lnkrtTuChAID J.B0 (J.shape nE))
  have e := fin2h_er (hk := hk) (om := om) H hnc hη nE CLS (sr2lnkrtTuChAID J.B0 (J.shape nE))
  have n := fin2h_en (hk := hk) (om := om) H hnc hη nE CLS (sr2lnkrtTuChAID J.B0 (J.shape nE))
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (fin2h_cfg J nE CLS (sr2lnkrtTuChAID J.B0 (J.shape nE))).tbEg ≤ Y; omega
  · change (fin2h_cfg J nE CLS (sr2lnkrtTuChAID J.B0 (J.shape nE))).tbEr ≤ Y; omega
  · change (fin2h_cfg J nE CLS (sr2lnkrtTuChAID J.B0 (J.shape nE))).tbEn ≤ Y; omega
  · change (fin2h_cfg J nE CLS (sr2lnkrtTuChAID J.B0 (J.shape nE))).tbEc ≤ Y; omega


end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDFIN2 j: `eTfr` of `BldRE3AtCP` on the real run (`ModSr2LayNestedKindRamTuAsASMBldFin2j`)

| name | content |
|---|---|
| `fin2j_tfr_le` | the `Rg.mu.hT` left side `<= WP6cTfrE .. (REP := LayREP B0 z) + 500` (`TP11_time`, `aud_front14`, `TP11_cost`) |
| `fin2j_eTfr` | `Dt.Tfr <= WP6cTfrE PB B0 z (bldRPh ..) I.hT (LayREP B0 z) I.EDG Dt.Q0d + 500` on the real run (`fin2_Tfr_eq`) |
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace APSPResearch.Modular.SharedRows

theorem fin2j_tfr_le (PB B0 hb EDGE : ℕ) (z : Sr2lnkrtTuSz) (h0 h h' : Sr2lnkrtTuHv) (Q : Sr2lnkrtTuAsTLFDat)
    (hnT : h.nT = h'.nT) :
    (sr2lake3sStArgs (sr2lnkrtTuLayREP B0 z) z.nE B0 PB [EDGE]).length + 2 + sr2lnkrtTuQrT z.nE +
        sr2lnkrtTuAsTLT PB (sr2lnkrtTuAsTDPCost (sr2lnkrtTuAsTP11fl (sr2lnkrtTuAsTP14b2 PB B0 z h0 hb Q)) +
          sr2lnkrtTuAsTLT PB 2 (sr2lnkrtTuAsTP14Lp2 B0 z h hb Q)) (sr2lnkrtTuAsTP14Lp1 B0 z h0 hb Q) ≤
      sr2lnkrtTuAsWP6cTfrE PB B0 z h' hb (sr2lnkrtTuLayREP B0 z) EDGE Q + 500 := by
  rw [sr2lnkrtTuAsTP11_time, aud_tlt_eq_chact, aud_front14 PB B0 hb z h0 h h' Q hnT]
  have := sr2lnkrtTuAsTP11_cost (sr2lnkrtTuAsTP14b2 PB B0 z h0 hb Q)
  unfold sr2lnkrtTuAsWP6cTfrE
  omega

namespace Sr2lnkrtTuAsASMCase
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}

theorem fin2j_Tfr_le (Q : Sr2lnkrtTuAsTLFDat) (ID : ℕ) :
    fin2_Tfr I nE CLS Q ≤ sr2lnkrtTuAsWP6cTfrE I.PB I.B0 (I.shape nE) (I.bldRPh nE CLS ID) I.hT
      (sr2lnkrtTuLayREP I.B0 (I.shape nE)) I.EDG Q + 500 :=
  fin2j_tfr_le _ _ _ _ _ _ _ _ _ rfl

/-- **`eTfr` on the real run** (`F0 := fin2_F0`, `hb := I.hT`, `REP := LayREP B0 z`, `EDGE := I.EDG`). -/
theorem fin2j_eTfr (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F0' : Sr2lnkrtTuAsASMBldBData) (T0 : ℕ)
    (S0 : BldBStart I r μ' CLS nE nT) :
    let F0 := fin2_F0 B H U hnc hη tm sz F0' S0
    let R := fin2_maskR B H U hnc hη tm sz F0 S0
    let sz' := finishSize U (bldWM_Dt B H U hnc hη tm sz F0) sz R
    let F := finishData B H U hnc hη tm sz' F0 T0
    let Dt := bldWM_Dt B H U hnc hη tm sz' F
    Dt.Tfr ≤ sr2lnkrtTuAsWP6cTfrE I.PB I.B0 (I.shape nE) (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) I.hT
      (sr2lnkrtTuLayREP I.B0 (I.shape nE)) I.EDG Dt.Q0d + 500 := by
  intro F0 R sz' F Dt
  rw [fin2_Tfr_eq B H U hnc hη tm sz F0' T0 S0]
  exact fin2j_Tfr_le _ _


end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDFIN2 k: step 4 (`T0`, the bare bucket time `TBr`) and the `BldRE3AtCP` data on the real run (`ModSr2LayNestedKindRamTuAsASMBldFin2k`)

| name | content |
|---|---|
| `fin2k_TBr` | the left side of `R1BRes.hT` (the bare bucket time, generic in its data) |
| `fin2k_TBrI` | `fin2k_TBr` at the instance (`h = LayHv ..`, `ex = TP13ExB ..`, `nb = nI totW + nI`, `nbO = totJ + 1`, `Zb = Zfront`) |
| `fin2k_T0` | `240 + bldR1S_TL + KT (BqT nbL ..) + TBrI` (= the left side of `BldFinalResAtMY'.ht`; `ht` holds by `le_rfl`) |
| `fin2k_FTl/OTl/hv` | canonical `FTl OTl` (`fT/oT` over `L.nb`), `hv* := replicate 99 0` |
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace APSPResearch.Modular.SharedRows
namespace Sr2lnkrtTuAsASMCase
open Sr2lnkrtTuAsBldA
noncomputable section

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}

/-- The bare bucket time (`R1BRes.hT`'s left side, verbatim). -/
def fin2k_TBr (I : Sr2lnkrtTuAsASMCase A) (B0 PB numJ nP nPv POOL nb nbO Zb : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv)
    (ex : ℕ → ℕ) (Q : Sr2lnkrtTuAsTLFDat) (FTl OTl : List ℕ) : ℕ :=
  ((sr2lake3sStArgs (sr2lnkrtTuLayRCL B0 z) (h.nI * (sr2lnkrtTuXpV Q.cr fun _ => 1) h.nT) B0 PB (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx h ex) h.O h.nT h.nI)).length + 2 +
        sr2lnkrtTuAsENGTR (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) h I.geo.ks (sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := I.N) (es := I.es)) (sr2lnkreTbR L nc) (sr2lnkrtTuAsTSWm hk hL nc om (η := η) (N := I.N) (es := I.es)) (sr2lnkreWm L nc) (sr2lnkreWm L nc) nb Zb (sr2lnkrtTuXpV Q.cr fun _ => 1) +
      ((sr2lake3sStArgs (sr2lnkrtTuLayVOF B0 z) (h.nI * (sr2lnkrtTuXpV Q.cr fun _ => 1) h.nT) B0 PB (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx h ex) h.O h.nT h.nI)).length + 2 +
        sr2lnkrtTuAsENBFrTV (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) h I.geo.ks (sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := I.N) (es := I.es)) (sr2lnkreTbR L nc) (sr2lnkrtTuAsTSWm hk hL nc om (η := η) (N := I.N) (es := I.es)) (sr2lnkreWm L nc) (sr2lnkreWm L nc) nb Zb (sr2lnkrtTuXpV Q.cr fun _ => 1) +
      ((sr2lake3sStArgs (sr2lnkrtTuLayINV B0 z) ((numJ / nP + 1) * nPv) B0 PB [POOL, numJ, nP, nPv]).length + 2 +
        sr2lnkrtTuChBInvZT ((numJ / nP + 1) * nPv) +
      (([(sr2lnkrtTuLayINV B0 z : ℤ), (numJ : ℤ), (B0 : ℤ), (PB : ℤ)] : List ℤ).length + 2 +
        sr2lnkrtTuXsT numJ (sr2lnkrtTuJiAdT numJ nP) +
      ((sr2lake3sStArgs (sr2lnkrtTuLayJOF B0 z) (1 * (sr2lnkrtTuXpV Q.cj fun _ => 1) h.nT) B0 PB (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx h ex) (sr2lnkrtTuLayOJ B0 z) h.nT 1)).length
        + 2 + sr2lnkrtTuAsENBFrTO (sr2lnkrtTuAsASMΛt L) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) FTl OTl h I.geo.ks (sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := I.N) (es := I.es)) (sr2lnkreTbR L nc) (sr2lnkrtTuAsTSWm hk hL nc om (η := η) (N := I.N) (es := I.es)) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) nbO Zb (sr2lnkrtTuXpV Q.cj fun _ => 1) + 2)))))

def fin2k_FTl (I : Sr2lnkrtTuAsASMCase A) : List ℕ := (List.range L.nb).map fun g => I.geo.fT g
def fin2k_OTl (I : Sr2lnkrtTuAsASMCase A) : List ℕ := (List.range L.nb).map fun g => I.geo.oT g
def fin2k_hv : List ℕ := List.replicate 99 0

/-- The R1 header of the instance (`RPHTyM`: `P0 = RPGPh`, `SL = numJ/nP + 1`, `AO = 2`, `nPv = PA`). -/
def fin2k_h (I : Sr2lnkrtTuAsASMCase A) (nE : ℕ) : Sr2lnkrtTuHv :=
  sr2lnkrtTuLayHv I.B0 (I.shape nE) I.RPGPh I.steps I.geo.Kc I.FR (I.split.nFam I.steps) (I.split.nBlk I.steps)
    (I.geo.PV I.steps) I.PA (I.numJ / I.nP + 1) 2 I.PA I.EDG I.POOL (I.fullQ nE).numR

def fin2k_ex (I : Sr2lnkrtTuAsASMCase A) (nE CLS : ℕ) : ℕ → ℕ :=
  sr2lnkrtTuAsTP13ExB I.N nE I.EDG CLS (I.split.nTag I.steps / I.split.nFam I.steps) I.nP (L.np - 1)
    (sr2lnkrtTuChAE I.B0 (I.shape nE))

def fin2k_nb (I : Sr2lnkrtTuAsASMCase A) (nE : ℕ) : ℕ := (fin2k_h I nE).nI * (I.shape nE).totW + (fin2k_h I nE).nI
def fin2k_nbO (I : Sr2lnkrtTuAsASMCase A) (nE : ℕ) : ℕ := (I.shape nE).totJ + 1

def fin2k_TBrI (I : Sr2lnkrtTuAsASMCase A) (nE CLS : ℕ) (Q : Sr2lnkrtTuAsTLFDat) : ℕ :=
  fin2k_TBr (hk := hk) (hL := hL) (om := om) I I.B0 I.PB I.numJ I.nP I.PA I.POOL (fin2k_nb I nE) (fin2k_nbO I nE) I.Zfront
    (I.shape nE) (fin2k_h I nE) (fin2k_ex I nE CLS) Q (fin2k_FTl I) (fin2k_OTl I)

/-- **Step 4**: `T0` := the left side of `BldFinalResAtMY'.ht` (`nbL` = `LN.nb`), `Q := Dt.Q0d` (independent of `F`). -/
def fin2k_T0 {I : Sr2lnkrtTuAsASMCase A} (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (hnc : 0 < nc) (hη : 0 < η) (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F0 : Sr2lnkrtTuAsASMBldBData)
    (nbL : ℕ) : ℕ :=
  240 + bldR1S_TL I nE (bldWM_Dt B H U hnc hη tm sz F0) CLS +
    sr2lnkrtTuKT sr2lnkrtTuLayK (I.roG nE CLS).nT (sr2lnkrtTuBqT sr2lnkrtTuLayK nbL (I.roG nE CLS).nT 200) +
    fin2k_TBrI (hk := hk) (hL := hL) (om := om) I nE CLS (bldWM_Dt B H U hnc hη tm sz F0).Q0d

/-- `MY'.ht` on the real `Dt` (`Dt.Tb = T0`, `ks` and `Q0d` do not read `F`). -/
theorem fin2k_ht {I : Sr2lnkrtTuAsASMCase A} (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (hnc : 0 < nc) (hη : 0 < η) (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F0 : Sr2lnkrtTuAsASMBldBData)
    (nbL : ℕ) :
    let T0 := fin2k_T0 (hk := hk) (hL := hL) (om := om) B H U hnc hη tm sz F0 nbL
    let Dt := bldWM_Dt B H U hnc hη tm sz (finishData B H U hnc hη tm sz F0 T0)
    240 + bldR1S_TL I nE Dt CLS + (sr2lnkrtTuKT sr2lnkrtTuLayK (I.roG nE CLS).nT
      (sr2lnkrtTuBqT sr2lnkrtTuLayK nbL (I.roG nE CLS).nT 200)) +
      fin2k_TBrI (hk := hk) (hL := hL) (om := om) I nE CLS Dt.Q0d ≤ Dt.Tb :=
  le_rfl


end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDFIN2 l: the residual of `BldE3AtP` with fixed data, and its assembler (`ModSr2LayNestedKindRamTuAsASMBldFin2l`)

| name | content |
|---|---|
| `Fin2E3Res` | the 9 proof fields `hnbW hnbN eTb hB7 hB12 hnb hmE hmL hb11` of `Sr2lnkrtTuAsBldE3AtP`, data as parameters |
| `Fin2E3Res5`, `.toRes` | `Fin2E3Res` minus `hnbW hnbN hnb hb11` (proved from `Tight` in Fin2m): `eTb hB7 hB12 hmE hmL` |
| `Fin2E3Res.toE3` | `BldE3AtP` from the 31 data, the 11 proved fields (`eTfr hl* hnbO hBQ hsg hE*`) and `Fin2E3Res` |
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 8000000
namespace APSPResearch.Modular.SharedRows
open Light

/-- The residual of `BldE3AtP` with all data fixed (proof fields only). -/
structure Fin2E3Res (N Eb Cn Ke : ℕ) (E Ee : ℚ) (C1 C3 C4 : ℝ) (sz : sr2lnkrtTuAsWP6cSz)
    (Tld Ted c ne np cE dE sb nTg nF numJ nP Tpv Lfr Tfr Lb Tb Lib Tib PB B0 : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv)
    {numR' numJ' nPv' : ℕ} (pl : Sr2lnkrtTuTLPl numR' numJ' nPv') (Tfin : ℕ)
    (nU nSE nSL numR numI nEd nEr nLv nCls nPos nGb nUb capA eRec : ℕ) (cF : ℕ)
    (mE nE2 mL nI nT2 : ℕ) (cR cJ : ℕ → ℕ)  (D : Sr2lnkrtTuAsTLFDat) (Λ : Sr2lnkrexrL) (ks : ℕ → ℕ) (Dm : ℕ) (off pj : ℕ → ℕ) (nPJ nPv : ℕ)
    (hb : ℕ) (REP : ℕ) (EDGE : ℕ) (FV : Sr2lnkrexrF) (FT : Sr2lnkrexrF) (Tab : List ℕ) (Meta : List ℕ) (Rm : ℕ) (Wm : ℕ) (wm : ℕ) (wmV : ℕ) (nb : ℕ) (BR : ℕ) (FA : Sr2lnkrexrF) (FTl : List ℕ) (OTl : List ℕ) (wf : ℕ) (BQ : ℕ) (nbO : ℕ) (AR : ℕ) (AV : ℕ) (AZ : ℕ) (AO : ℕ) (HR : ℕ) (HV : ℕ) (HZ : ℕ) (HO : ℕ) (POOL : ℕ) (hvR : List ℕ) (hvV : List ℕ) (hvO : List ℕ) : Prop where
  hnbW : D.nbW ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E
  hnbN : D.nbN ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E
  eTb : Tb ≤ sr2lnkrtTuAsWP6cTbE Λ FV FT Tab Meta h ks Dm Rm Wm wm wmV nb BR FA FTl OTl wf BQ nbO off pj AR AV AZ AO HR HV HZ HO PB B0
    numJ nPJ nPv POOL hvR hvV hvO +
      2 * ((sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E + 1) *
        sr2lnkrtTuAsTP5Q0 (sr2lnkrtTuAsWP6c_Ysz Cn Eb Ke N sz))
  hB7 : sr2lnkrtTuAsENB7Tw Λ FV FT Tab Meta h ks Dm Rm Wm wm wmV BR ≤
    60000 * (sr2lnkrtTuAsWP6c_Ysz Cn Eb Ke N sz + 1) ^ 3
  hB12 : sr2lnkrtTuAsENB12Td Λ FA FT Tab Meta FTl OTl h ks Dm Rm Wm wm wmV wf BQ ≤
    70000 * (sr2lnkrtTuAsWP6c_Ysz Cn Eb Ke N sz + 1) ^ 3
  hnb : nb ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E
  hmE : mE ≤ nUb * capA
  hmL : mL ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E
  hb11 : ∑ τ ∈ Finset.range nT2, cR τ * cJ τ ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E

/-- Assemble `BldE3AtP` from the data, the proved fields and the residual. -/
def Fin2E3Res.toE3 {N Eb Cn Ke : ℕ} {E Ee : ℚ} {C1 C3 C4 : ℝ} {sz : sr2lnkrtTuAsWP6cSz}
    {Tld Ted c ne np cE dE sb nTg nF numJ nP Tpv Lfr Tfr Lb Tb Lib Tib PB B0 : ℕ} {z : Sr2lnkrtTuSz} {h : Sr2lnkrtTuHv}
    {numR' numJ' nPv' : ℕ} {pl : Sr2lnkrtTuTLPl numR' numJ' nPv'} {Tfin : ℕ}
    {nU nSE nSL numR numI nEd nEr nLv nCls nPos nGb nUb capA eRec : ℕ} {cF : ℕ}
    {mE nE2 mL nI nT2 : ℕ} {cR cJ : ℕ → ℕ}  {D : Sr2lnkrtTuAsTLFDat} {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ} {Dm : ℕ} {off pj : ℕ → ℕ} {nPJ nPv : ℕ}
    (hb : ℕ) (REP : ℕ) (EDGE : ℕ) (FV : Sr2lnkrexrF) (FT : Sr2lnkrexrF) (Tab : List ℕ) (Meta : List ℕ) (Rm : ℕ) (Wm : ℕ) (wm : ℕ) (wmV : ℕ) (nb : ℕ) (BR : ℕ) (FA : Sr2lnkrexrF) (FTl : List ℕ) (OTl : List ℕ) (wf : ℕ) (BQ : ℕ) (nbO : ℕ) (AR : ℕ) (AV : ℕ) (AZ : ℕ) (AO : ℕ) (HR : ℕ) (HV : ℕ) (HZ : ℕ) (HO : ℕ) (POOL : ℕ) (hvR : List ℕ) (hvV : List ℕ) (hvO : List ℕ)
    (eTfr : Tfr ≤ sr2lnkrtTuAsWP6cTfrE PB B0 z h hb REP EDGE D + 500)
    (hlR : hvR.length = 99)
    (hlV : hvV.length = 99)
    (hlO : hvO.length = 99)
    (hnbO : nbO ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E)
    (hBQ : BQ ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E + 1)
    (hsg : sr2lnkrtTuTlSgMT2 pl.sig.Q pl.sig.tT pl.sig.tE pl.sig.tP ≤ sz.sg)
    (hEg : pl.eg.tb ≤ (nPos + 1) * sz.qe)
    (hEr : pl.er.tb ≤ (nPos + 1) * sz.qe)
    (hEn : pl.en.tb ≤ (nPos + 1) * sz.qe)
    (hEc : pl.ec.tb ≤ (nPos + 1) * sz.qe)
    (R : Fin2E3Res N Eb Cn Ke E Ee C1 C3 C4 sz Tld Ted c ne np cE dE sb nTg nF numJ nP Tpv Lfr Tfr Lb Tb Lib Tib PB B0 z h pl Tfin nU nSE nSL numR numI nEd nEr nLv nCls nPos nGb nUb capA eRec cF mE nE2 mL nI nT2 cR cJ D Λ ks Dm off pj nPJ nPv hb REP EDGE FV FT Tab Meta Rm Wm wm wmV nb BR FA FTl OTl wf BQ nbO AR AV AZ AO HR HV HZ HO POOL hvR hvV hvO) :
    Sr2lnkrtTuAsBldE3AtP N Eb Cn Ke E Ee C1 C3 C4 sz Tld Ted c ne np cE dE sb nTg nF numJ nP Tpv Lfr Tfr Lb Tb Lib Tib PB B0 z h pl Tfin nU nSE nSL numR numI nEd nEr nLv nCls nPos nGb nUb capA eRec cF mE nE2 mL nI nT2 cR cJ D Λ ks Dm off pj nPJ nPv where
  hb := hb
  REP := REP
  EDGE := EDGE
  eTfr := eTfr
  hnbW := R.hnbW
  hnbN := R.hnbN
  FV := FV
  FT := FT
  Tab := Tab
  Meta := Meta
  Rm := Rm
  Wm := Wm
  wm := wm
  wmV := wmV
  nb := nb
  BR := BR
  FA := FA
  FTl := FTl
  OTl := OTl
  wf := wf
  BQ := BQ
  nbO := nbO
  AR := AR
  AV := AV
  AZ := AZ
  AO := AO
  HR := HR
  HV := HV
  HZ := HZ
  HO := HO
  POOL := POOL
  hvR := hvR
  hvV := hvV
  hvO := hvO
  hlR := hlR
  hlV := hlV
  hlO := hlO
  eTb := R.eTb
  hB7 := R.hB7
  hB12 := R.hB12
  hnb := R.hnb
  hnbO := hnbO
  hBQ := hBQ
  hsg := hsg
  hEg := hEg
  hEr := hEr
  hEn := hEn
  hEc := hEc
  hmE := R.hmE
  hmL := R.hmL
  hb11 := R.hb11

/-- `Fin2E3Res` without `hnbW hnbN hnb hb11` (those are proved from `Tight`, Fin2m). -/
structure Fin2E3Res5 (N Eb Cn Ke : ℕ) (E Ee : ℚ) (C1 C3 C4 : ℝ) (sz : sr2lnkrtTuAsWP6cSz)
    (Tld Ted c ne np cE dE sb nTg nF numJ nP Tpv Lfr Tfr Lb Tb Lib Tib PB B0 : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv)
    {numR' numJ' nPv' : ℕ} (pl : Sr2lnkrtTuTLPl numR' numJ' nPv') (Tfin : ℕ)
    (nU nSE nSL numR numI nEd nEr nLv nCls nPos nGb nUb capA eRec : ℕ) (cF : ℕ)
    (mE nE2 mL nI nT2 : ℕ) (cR cJ : ℕ → ℕ)  (D : Sr2lnkrtTuAsTLFDat) (Λ : Sr2lnkrexrL) (ks : ℕ → ℕ) (Dm : ℕ) (off pj : ℕ → ℕ) (nPJ nPv : ℕ)
    (hb : ℕ) (REP : ℕ) (EDGE : ℕ) (FV : Sr2lnkrexrF) (FT : Sr2lnkrexrF) (Tab : List ℕ) (Meta : List ℕ) (Rm : ℕ) (Wm : ℕ) (wm : ℕ) (wmV : ℕ) (nb : ℕ) (BR : ℕ) (FA : Sr2lnkrexrF) (FTl : List ℕ) (OTl : List ℕ) (wf : ℕ) (BQ : ℕ) (nbO : ℕ) (AR : ℕ) (AV : ℕ) (AZ : ℕ) (AO : ℕ) (HR : ℕ) (HV : ℕ) (HZ : ℕ) (HO : ℕ) (POOL : ℕ) (hvR : List ℕ) (hvV : List ℕ) (hvO : List ℕ) : Prop where
  eTb : Tb ≤ sr2lnkrtTuAsWP6cTbE Λ FV FT Tab Meta h ks Dm Rm Wm wm wmV nb BR FA FTl OTl wf BQ nbO off pj AR AV AZ AO HR HV HZ HO PB B0
    numJ nPJ nPv POOL hvR hvV hvO +
      2 * ((sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E + 1) *
        sr2lnkrtTuAsTP5Q0 (sr2lnkrtTuAsWP6c_Ysz Cn Eb Ke N sz))
  hB7 : sr2lnkrtTuAsENB7Tw Λ FV FT Tab Meta h ks Dm Rm Wm wm wmV BR ≤
    60000 * (sr2lnkrtTuAsWP6c_Ysz Cn Eb Ke N sz + 1) ^ 3
  hB12 : sr2lnkrtTuAsENB12Td Λ FA FT Tab Meta FTl OTl h ks Dm Rm Wm wm wmV wf BQ ≤
    70000 * (sr2lnkrtTuAsWP6c_Ysz Cn Eb Ke N sz + 1) ^ 3
  hmE : mE ≤ nUb * capA
  hmL : mL ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E

/-- Add `hnbW hnbN hnb hb11`. -/
theorem Fin2E3Res5.toRes {N Eb Cn Ke : ℕ} {E Ee : ℚ} {C1 C3 C4 : ℝ} {sz : sr2lnkrtTuAsWP6cSz}
    {Tld Ted c ne np cE dE sb nTg nF numJ nP Tpv Lfr Tfr Lb Tb Lib Tib PB B0 : ℕ} {z : Sr2lnkrtTuSz} {h : Sr2lnkrtTuHv}
    {numR' numJ' nPv' : ℕ} {pl : Sr2lnkrtTuTLPl numR' numJ' nPv'} {Tfin : ℕ}
    {nU nSE nSL numR numI nEd nEr nLv nCls nPos nGb nUb capA eRec : ℕ} {cF : ℕ}
    {mE nE2 mL nI nT2 : ℕ} {cR cJ : ℕ → ℕ}  {D : Sr2lnkrtTuAsTLFDat} {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ} {Dm : ℕ} {off pj : ℕ → ℕ} {nPJ nPv : ℕ}
    {hb : ℕ} {REP : ℕ} {EDGE : ℕ} {FV : Sr2lnkrexrF} {FT : Sr2lnkrexrF} {Tab : List ℕ} {Meta : List ℕ} {Rm : ℕ} {Wm : ℕ} {wm : ℕ} {wmV : ℕ} {nb : ℕ} {BR : ℕ} {FA : Sr2lnkrexrF} {FTl : List ℕ} {OTl : List ℕ} {wf : ℕ} {BQ : ℕ} {nbO : ℕ} {AR : ℕ} {AV : ℕ} {AZ : ℕ} {AO : ℕ} {HR : ℕ} {HV : ℕ} {HZ : ℕ} {HO : ℕ} {POOL : ℕ} {hvR : List ℕ} {hvV : List ℕ} {hvO : List ℕ}
    (R : Fin2E3Res5 N Eb Cn Ke E Ee C1 C3 C4 sz Tld Ted c ne np cE dE sb nTg nF numJ nP Tpv Lfr Tfr Lb Tb Lib Tib PB B0 z h pl Tfin nU nSE nSL numR numI nEd nEr nLv nCls nPos nGb nUb capA eRec cF mE nE2 mL nI nT2 cR cJ D Λ ks Dm off pj nPJ nPv hb REP EDGE FV FT Tab Meta Rm Wm wm wmV nb BR FA FTl OTl wf BQ nbO AR AV AZ AO HR HV HZ HO POOL hvR hvV hvO)
    (hnb : nb ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E)
    (hb11 : ∑ τ ∈ Finset.range nT2, cR τ * cJ τ ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E)
    (hnbW : D.nbW ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E)
    (hnbN : D.nbN ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E) :
    Fin2E3Res N Eb Cn Ke E Ee C1 C3 C4 sz Tld Ted c ne np cE dE sb nTg nF numJ nP Tpv Lfr Tfr Lb Tb Lib Tib PB B0 z h pl Tfin nU nSE nSL numR numI nEd nEr nLv nCls nPos nGb nUb capA eRec cF mE nE2 mL nI nT2 cR cJ D Λ ks Dm off pj nPJ nPv hb REP EDGE FV FT Tab Meta Rm Wm wm wmV nb BR FA FTl OTl wf BQ nbO AR AV AZ AO HR HV HZ HO POOL hvR hvV hvO :=
  ⟨hnbW, hnbN, R.eTb, R.hB7, R.hB12, hnb, R.hmE, R.hmL, hb11⟩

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
# BLDFIN2 m: `BldRE3AtCP` and `BldRE3AtP` on the real run, modulo `Fin2E3Res` (`ModSr2LayNestedKindRamTuAsASMBldFin2m`)

| name | content |
|---|---|
| `fin2m_Zb` | the WP6c count envelope `WP6cZb (C1 + C3 + C4) N E` at the instance |
| `fin2m_Res` | `Fin2E3Res` at the real run with the data: `hb = I.hT`, `REP = LayREP B0 z`, `EDGE = I.EDG`, the R1 tables, `Rm = TbR`, `Wm = TSWm`, `wm = wmV = wf = reWm`, `nb = nI totW + nI`, `BR = Zfront`, `BQ = fin2m_Zb`, `nbO = totJ + 1`, `A* = Lay*`, `H* = B0`, `hv* = replicate 99 0` |
| `fin2m_nb`, `fin2m_b11`, `fin2m_nbO` | `hnb hb11 hnbO` from `Tight` (`TP5_cnt`, `TP5_counts`) |
| `fin2m_nbWN` | `hnbW hnbN` at `tm.nbW = finishNw z`, `tm.nbN = finishNn z` (BLDPS's `finishTm`; `1 <= nW`, `1 <= totW`) |
| `fin2m_Res5` | the remaining 5 fields `eTb hB7 hB12 hmE hmL` |
| `fin2m_RE3AtCP` | `BldRE3AtCP` on the real `Dt` (`F0 = fin2_F0`, `T0 = fin2k_T0`) from `Tight` and `fin2m_Res` |
| `fin2m_REP` | `BldRE3AtP` through `fin2_RE` |
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace APSPResearch.Modular.SharedRows
open Light
namespace Sr2lnkrtTuAsASMCase
open Sr2lnkrtTuAsBldA
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}
  {D : Sr2lnkrtTuAsASMDesign} {Ne' : ℕ}

def fin2m_Zb (I : Sr2lnkrtTuAsASMCase A) : ℕ :=
  sr2lnkrtTuAsWP6cZb (24 * (sr2lnkrtTuAsSZM L nc η : ℝ)^6 + 24 * (sr2lnkrtTuAsSZHM L nc η : ℝ)^6 +
    24 * (sr2lnkrtTuAsSZIM L nc η : ℝ)^7) I.N (sr2lnkraE S L η I.N I.es)

/-- The residual (9 proof fields) at the real data. -/
abbrev fin2m_Res (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Prop :=
  Fin2E3Res I.N (sr2lnkrtTuAsWP4bEb L η) (sr2lnkrtTuAsWP4bCn L nc η) A.Ke (sr2lnkraE S L η I.N I.es)
    (sr2lnkraE S L η I.N I.es - (S.st (I.es.map (srExchRate I.N))).A - η)
    (24 * (sr2lnkrtTuAsSZM L nc η : ℝ)^6) (24 * (sr2lnkrtTuAsSZHM L nc η : ℝ)^6) (24 * (sr2lnkrtTuAsSZIM L nc η : ℝ)^7)
    (A.sz I.N I.es) I.Tld (QE.T η I.N I.es) (sr2lnkrtTuAsWP1c m) m (sr2lnkrmNp L.nb 0) (sr2lnkrtTuAsASMEdC QE.c0 η) (sr2lnkrtTuAsASMEdD L nc om QE.d0 η) (sr2lnkrtTuAsWP1sb m)
    (I.split.nTag I.steps) (I.split.nFam I.steps) I.numJ I.nP I.pvTime
    ((sr2lnkrtTuAsTP15JsFr (sr2lnkrtTuAsWP1c m) sr2lnkrtTuAsWP1jFR sr2lnkrtTuAsWP1jPOOL (sr2lnkrtTuAsWP1jPB m) (sr2lnkrtTuAsWP1K2 m) I.B0 I.RPGPh I.steps I.geo.Kc I.FR (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) I.PA I.numJ I.nP I.EDG I.POOL I.N nE CLS (I.split.nTag I.steps) (L.np - 1) (I.shape nE) (I.fullQ nE)).length) Dt.Tfr
    ((sr2lnkrtTuAsTP15JsB (sr2lnkrtTuAsWP1c m) sr2lnkrtTuAsWP1jFR sr2lnkrtTuAsWP1jPOOL (sr2lnkrtTuAsWP1jPB m) (sr2lnkrtTuAsWP1K3 m) I.B0 I.RPGPh I.steps I.geo.Kc I.FR (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) I.PA I.numJ I.nP I.EDG I.POOL I.N nE CLS (I.split.nTag I.steps) (L.np - 1) (I.shape nE) (I.fullQ nE)).length) Dt.Tb
    ((sr2lnkrtTuAsWP1cJsIB (sr2lnkrtTuAsWP1c m) (sr2lnkrtTuAsWP1K3 m) (sr2lnkrtTuAsWP1jPB m)).length) Dt.Tib
    I.PB I.B0 (I.shape nE) (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) (bldRPpl B H U Dt) Dt.Tfin
    Dt.nU Dt.nSE Dt.nSL
    I.numR I.numI nE (I.csr.eOff I.numR) (I.csr.lOff (I.numR * I.numJ)) (I.PA * I.numR) (I.geo.nktNPos I.steps) L.nb
    (sr2lnkrtTuFiIB I.label I.label.nT) I.inst.capA (sr2lnkrtTuFiIB I.label I.label.nT)
    Dt.cF Dt.mE Dt.nE2 Dt.mL Dt.nI Dt.nT2 Dt.cR Dt.cJ Dt.Q0d Dt.Λ Dt.ks Dt.Dm I.bldBoff I.bldBpj I.nP I.PA
    I.hT (sr2lnkrtTuLayREP I.B0 (I.shape nE)) I.EDG
    (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreTbR L nc)
    (sr2lnkrtTuAsTSWm hk hL nc om (η := η) (N := I.N) (es := I.es)) (sr2lnkreWm L nc) (sr2lnkreWm L nc)
    (fin2k_nb I nE) I.Zfront (sr2lnkreFA L nc) (fin2k_FTl I) (fin2k_OTl I) (sr2lnkreWm L nc) (fin2m_Zb I) (fin2k_nbO I nE)
    (sr2lnkrtTuLayRCL I.B0 (I.shape nE)) (sr2lnkrtTuLayVOF I.B0 (I.shape nE)) (sr2lnkrtTuLayINV I.B0 (I.shape nE))
    (sr2lnkrtTuLayJOF I.B0 (I.shape nE)) I.B0 I.B0 I.B0 I.B0 I.POOL fin2k_hv fin2k_hv fin2k_hv

/-- The residual (5 proof fields `eTb hB7 hB12 hmE hmL`) at the real data. -/
abbrev fin2m_Res5 (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Prop :=
  Fin2E3Res5 I.N (sr2lnkrtTuAsWP4bEb L η) (sr2lnkrtTuAsWP4bCn L nc η) A.Ke (sr2lnkraE S L η I.N I.es)
    (sr2lnkraE S L η I.N I.es - (S.st (I.es.map (srExchRate I.N))).A - η)
    (24 * (sr2lnkrtTuAsSZM L nc η : ℝ)^6) (24 * (sr2lnkrtTuAsSZHM L nc η : ℝ)^6) (24 * (sr2lnkrtTuAsSZIM L nc η : ℝ)^7)
    (A.sz I.N I.es) I.Tld (QE.T η I.N I.es) (sr2lnkrtTuAsWP1c m) m (sr2lnkrmNp L.nb 0) (sr2lnkrtTuAsASMEdC QE.c0 η) (sr2lnkrtTuAsASMEdD L nc om QE.d0 η) (sr2lnkrtTuAsWP1sb m)
    (I.split.nTag I.steps) (I.split.nFam I.steps) I.numJ I.nP I.pvTime
    ((sr2lnkrtTuAsTP15JsFr (sr2lnkrtTuAsWP1c m) sr2lnkrtTuAsWP1jFR sr2lnkrtTuAsWP1jPOOL (sr2lnkrtTuAsWP1jPB m) (sr2lnkrtTuAsWP1K2 m) I.B0 I.RPGPh I.steps I.geo.Kc I.FR (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) I.PA I.numJ I.nP I.EDG I.POOL I.N nE CLS (I.split.nTag I.steps) (L.np - 1) (I.shape nE) (I.fullQ nE)).length) Dt.Tfr
    ((sr2lnkrtTuAsTP15JsB (sr2lnkrtTuAsWP1c m) sr2lnkrtTuAsWP1jFR sr2lnkrtTuAsWP1jPOOL (sr2lnkrtTuAsWP1jPB m) (sr2lnkrtTuAsWP1K3 m) I.B0 I.RPGPh I.steps I.geo.Kc I.FR (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) I.PA I.numJ I.nP I.EDG I.POOL I.N nE CLS (I.split.nTag I.steps) (L.np - 1) (I.shape nE) (I.fullQ nE)).length) Dt.Tb
    ((sr2lnkrtTuAsWP1cJsIB (sr2lnkrtTuAsWP1c m) (sr2lnkrtTuAsWP1K3 m) (sr2lnkrtTuAsWP1jPB m)).length) Dt.Tib
    I.PB I.B0 (I.shape nE) (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) (bldRPpl B H U Dt) Dt.Tfin
    Dt.nU Dt.nSE Dt.nSL
    I.numR I.numI nE (I.csr.eOff I.numR) (I.csr.lOff (I.numR * I.numJ)) (I.PA * I.numR) (I.geo.nktNPos I.steps) L.nb
    (sr2lnkrtTuFiIB I.label I.label.nT) I.inst.capA (sr2lnkrtTuFiIB I.label I.label.nT)
    Dt.cF Dt.mE Dt.nE2 Dt.mL Dt.nI Dt.nT2 Dt.cR Dt.cJ Dt.Q0d Dt.Λ Dt.ks Dt.Dm I.bldBoff I.bldBpj I.nP I.PA
    I.hT (sr2lnkrtTuLayREP I.B0 (I.shape nE)) I.EDG
    (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreTbR L nc)
    (sr2lnkrtTuAsTSWm hk hL nc om (η := η) (N := I.N) (es := I.es)) (sr2lnkreWm L nc) (sr2lnkreWm L nc)
    (fin2k_nb I nE) I.Zfront (sr2lnkreFA L nc) (fin2k_FTl I) (fin2k_OTl I) (sr2lnkreWm L nc) (fin2m_Zb I) (fin2k_nbO I nE)
    (sr2lnkrtTuLayRCL I.B0 (I.shape nE)) (sr2lnkrtTuLayVOF I.B0 (I.shape nE)) (sr2lnkrtTuLayINV I.B0 (I.shape nE))
    (sr2lnkrtTuLayJOF I.B0 (I.shape nE)) I.B0 I.B0 I.B0 I.B0 I.POOL fin2k_hv fin2k_hv fin2k_hv

theorem fin2m_hv : fin2k_hv.length = 99 := by simp [fin2k_hv]

/-- `nbO = totJ + 1 <= Zb` from the `Tight` bundle (`TP5_counts`). -/
theorem fin2m_nbO (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hη : 0 < η) (H : I.Ok) (T : I.Tight nE) :
    fin2k_nbO I nE ≤ fin2m_Zb I := by
  unfold Tight at T
  have K := sr2lnkrtTuAsTP5_counts H.hNall.2.2.2 (sr2lnkrtTuAsWP4e_E_bounds hset hF hη H.pre.dom).1
      (by positivity) (by positivity) (by positivity) T
  exact K.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- `nb = nI totW + nI <= Zb` (`2 (totW nI) + 1 <= Zb`, `1 <= totW`). -/
theorem fin2m_nb (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hη : 0 < η) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (T : I.Tight nE) : fin2k_nb I nE ≤ fin2m_Zb I := by
  unfold Tight at T
  have hE := (sr2lnkrtTuAsWP4e_E_bounds hset hF hη H.pre.dom).1
  have hC : (0 : ℝ) ≤ 24 * (sr2lnkrtTuAsSZM L nc η : ℝ)^6 + 24 * (sr2lnkrtTuAsSZHM L nc η : ℝ)^6 +
    24 * (sr2lnkrtTuAsSZIM L nc η : ℝ)^7 := by positivity
  have hC1 : 24 * (sr2lnkrtTuAsSZM L nc η : ℝ)^6 ≤ 24 * (sr2lnkrtTuAsSZM L nc η : ℝ)^6 +
    24 * (sr2lnkrtTuAsSZHM L nc η : ℝ)^6 + 24 * (sr2lnkrtTuAsSZIM L nc η : ℝ)^7 := by
    have : (0 : ℝ) ≤ 24 * (sr2lnkrtTuAsSZHM L nc η : ℝ)^6 := by positivity
    have : (0 : ℝ) ≤ 24 * (sr2lnkrtTuAsSZIM L nc η : ℝ)^7 := by positivity
    linarith
  have K := sr2lnkrtTuAsTP5_cnt (c := 2) hC H.hNall.2.2.2 hE (by norm_num) (by norm_num)
    (T.tight.totW_nI.trans (sr2lnkrtTuAsTP5_powmono hC1 H.hNall.2.2.2))
  have hw := U.totW_pos
  have h1 : (I.shape nE).nI ≤ (I.shape nE).totW * (I.shape nE).nI := Nat.le_mul_of_pos_left _ hw
  show (I.shape nE).nI * (I.shape nE).totW + (I.shape nE).nI ≤ fin2m_Zb I
  unfold fin2m_Zb sr2lnkrtTuAsWP6cZb
  rw [Nat.mul_comm (I.shape nE).nI]
  omega

/-- `hb11`: `sum cR cJ = FeSB label nT = nSL`, `nSL + 1 <= Zb`. -/
theorem fin2m_b11 (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hη : 0 < η) (H : I.Ok) (T : I.Tight nE) :
    ∑ τ ∈ Finset.range I.label.nT, I.label.cR τ * I.label.cJ τ ≤ fin2m_Zb I := by
  unfold Tight at T
  have K := sr2lnkrtTuAsTP5_counts H.hNall.2.2.2 (sr2lnkrtTuAsWP4e_E_bounds hset hF hη H.pre.dom).1
      (by positivity) (by positivity) (by positivity) T
  have k := K.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact Nat.le_of_succ_le k

/-- `hnbW hnbN` at the canonical `finishNw/finishNn` (`totW nW + 1`, `totN nW + 1 <= Zb`). -/
theorem fin2m_nbWN (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hnc : 0 < nc) (hη : 0 < η) (H : I.Ok)
    (U : I.EdgeData μ' CLS nE nT) (S0 : BldBStart I r μ' CLS nE nT) (T : I.Tight nE) :
    finishNw (I.shape nE) ≤ fin2m_Zb I ∧ finishNn (I.shape nE) ≤ fin2m_Zb I := by
  unfold Tight at T
  have K := sr2lnkrtTuAsTP5_counts H.hNall.2.2.2 (sr2lnkrtTuAsWP4e_E_bounds hset hF hη H.pre.dom).1
      (by positivity) (by positivity) (by positivity) T
  have kW := K.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have kN := K.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hw := U.totW_pos
  have hn := bldNX_nW1 (om := om) H hnc hη S0
  have a1 : (I.shape nE).nW ≤ (I.shape nE).totW * (I.shape nE).nW := Nat.le_mul_of_pos_left _ hw
  have a2 : (I.shape nE).totW ≤ (I.shape nE).totW * (I.shape nE).nW := Nat.le_mul_of_pos_right _ hn
  have a3 : (I.shape nE).totN ≤ (I.shape nE).totN * (I.shape nE).nW := Nat.le_mul_of_pos_right _ hn
  have e1 : (I.shape nE).nW * (I.shape nE).totW = (I.shape nE).totW * (I.shape nE).nW := Nat.mul_comm _ _
  have e2 : (I.shape nE).nW * (I.shape nE).totN = (I.shape nE).totN * (I.shape nE).nW := Nat.mul_comm _ _
  unfold finishNw finishNn fin2m_Zb sr2lnkrtTuAsWP6cZb
  omega

variable (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hnc : 0 < nc) (hη : 0 < η) (Ce : ℝ) (Ke Ne : ℕ)

/-- **`BldRE3AtCP` on the real run** (`F0 := fin2_F0 .. F0'`, `T0 := fin2k_T0 .. nbL`), from `Tight` and the residual. -/
def fin2m_RE3AtCP
    {J : Sr2lnkrtTuAsASMCase (planB (QE := QE) (m := m) (η := η) hset hF hnc hη Ce Ke Ne)}
    (B : J.Loaded r μ' CLS nE nT) (H : J.Ok) (U : J.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (tm : Sr2lnkrtTuAsASMBldHTimes) (sz0 : sr2lnkrtTuAsWP6cSz)
    (F0' : Sr2lnkrtTuAsASMBldBData) (S0 : BldBStart J r μ' CLS nE nT) (WmW nbL : ℕ) (Tt : J.Tight nE)
    (htW : tm.nbW = finishNw (J.shape nE)) (htN : tm.nbN = finishNn (J.shape nE)) :
    let sz := fin2_seed (hk := hk) (hL := hL) (om := om) J sz0 nE CLS WmW
    let F0 := fin2_F0 B H U hnc hη tm sz F0' S0
    let R := fin2_maskR B H U hnc hη tm sz F0 S0
    let sz' := finishSize U (bldWM_Dt B H U hnc hη tm sz F0) sz R
    let T0 := fin2k_T0 (hk := hk) (hL := hL) (om := om) B H U hnc hη tm sz' F0 nbL
    let F := finishData B H U hnc hη tm sz' F0 T0
    let Dt := bldWM_Dt B H U hnc hη tm sz' F
    fin2m_Res5 B H U Tl Dt hnc hη → BldRE3AtCP B H U Tl Dt hnc hη := by
  intro sz F0 R sz' T0 F Dt Rs7
  have Rs : fin2m_Res B H U Tl Dt hnc hη := Fin2E3Res5.toRes Rs7 (fin2m_nb hset hF hη H U Tt) (fin2m_b11 hset hF hη H Tt)
    (by show tm.nbW ≤ _; rw [htW]; exact (fin2m_nbWN hset hF hnc hη H U S0 Tt).1)
    (by show tm.nbN ≤ _; rw [htN]; exact (fin2m_nbWN hset hF hnc hη H U S0 Tt).2)
  have eT := fin2j_eTfr (I := J) B H U hnc hη tm sz F0' T0 S0
  have hs := fin2i_hsg hset hF hnc hη Ce Ke Ne (om := om) B H U tm sz' F
  obtain ⟨hEg, hEr, hEn, hEc⟩ := fin2i_hE hset hF hnc hη Ce Ke Ne (om := om) B H U tm sz' F
  exact Fin2E3Res.toE3 (eTfr := eT) (hlR := fin2m_hv) (hlV := fin2m_hv) (hlO := fin2m_hv)
    (hnbO := fin2m_nbO hset hF hη H Tt) (hBQ := Nat.le_succ _) (hsg := hs) (hEg := hEg) (hEr := hEr) (hEn := hEn)
    (hEc := hEc) (R := Rs)

/-- **`BldRE3AtP` on the real run** through `fin2_RE` (`FinishSeven` from `fin2_seven`). -/
def fin2m_REP
    {J : Sr2lnkrtTuAsASMCase (planB (QE := QE) (m := m) (η := η) hset hF hnc hη Ce Ke Ne)}
    (B : J.Loaded r μ' CLS nE nT) (H : J.Ok) (U : J.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (tm : Sr2lnkrtTuAsASMBldHTimes) (sz0 : sr2lnkrtTuAsWP6cSz)
    (F0' : Sr2lnkrtTuAsASMBldBData) (S0 : BldBStart J r μ' CLS nE nT) (WmW nbL : ℕ) (Tt : J.Tight nE)
    (htW : tm.nbW = finishNw (J.shape nE)) (htN : tm.nbN = finishNn (J.shape nE))
    (hnE : nE ≤ J.Zb) (hWmW : WmW ≤ sr2lnkreTbW L nc om + 2 * sr2lnkrfdPkX L nc η J.N) :
    let sz := fin2_seed (hk := hk) (hL := hL) (om := om) J sz0 nE CLS WmW
    let F0 := fin2_F0 B H U hnc hη tm sz F0' S0
    let R := fin2_maskR B H U hnc hη tm sz F0 S0
    let sz' := finishSize U (bldWM_Dt B H U hnc hη tm sz F0) sz R
    let T0 := fin2k_T0 (hk := hk) (hL := hL) (om := om) B H U hnc hη tm sz' F0 nbL
    let F := finishData B H U hnc hη tm sz' F0 T0
    let Dt := bldWM_Dt B H U hnc hη tm sz' F
    fin2m_Res5 B H U Tl Dt hnc hη → BldRE3AtP B H U Tl Dt hnc hη := fun Rs =>
  fin2_RE hset hF hnc hη Ce Ke Ne J B H U Tl tm sz0 _ _ S0 WmW hnE hWmW
    (fin2m_RE3AtCP hset hF hnc hη Ce Ke Ne B H U Tl tm sz0 F0' S0 WmW nbL Tt htW htN Rs)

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
# BLDFIN2 n: the Dw-stage `Dm` and the mask record on the FINAL run (`ModSr2LayNestedKindRamTuAsASMBldFin2n`)

| name | content |
|---|---|
| `fin2n_fdD` | `W5B.fdD` at the Dw `Dm := fin2_DmDw I = PkX N^K0 2^reWm`: `(FA.bs Λt steps Kc ks).prod <= fin2_DmDw I` (`PkSz.hpA`) |
| `fin2n_hdD` | `NxDwH.hdD`: every digit of `φ` is `<= fin2_DmDw I` (`x <= sum <= fin2_Dm I <= Dm_pl`, `fin2_Dm_plan`) |
| `fin2n_DmDw_le` | `fin2_DmDw I <= M0 = N^TSK` (exponent `8 Ka + K0 + reWm <= TSK`), so `16 (Dm + ..) <= S + 4000 Zf` is easy |
| `fin2n_Hb` | **the mask record on the FINAL `Dt`** (built at `sz' = finishSize ..`, `F = finishData .. sz' F0 T0`): `BldNXHb .. Dt x' BldRKTimes ..`, from `finishHb` at `F` (`fin2_maskR` is generic in its `F`; `finishSize` reads no `F`, `fin2_size_indep`) |

`fin2_DmDw` replaces the digit sum as the Dw-stage `Dm` (`finishTDw`, FinA, edited in place 2026-12-25): the digit sum has no lower
bound (`φ = 0`), while `FA.prod = 2^(steps * sum ks * sum wA)` grows. `Dt.Dm` (the mask/WB/NB `Dm`) stays `fin2_Dm I`.
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace APSPResearch.Modular.SharedRows
namespace Sr2lnkrtTuAsASMCase
open Sr2lnkrtTuAsBldA
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}

theorem fin2n_one_le (H : I.Ok) (hnc : 0 < nc) :
    sr2lnkrfdPkX L nc η I.N ≤ fin2_DmDw I := by
  have hN1 : 1 ≤ I.N := by have := fin2_N2 H hnc; omega
  have a : 1 ≤ I.N ^ sr2lnkreK0 L nc η := Nat.one_le_pow _ _ hN1
  have b : 1 ≤ 2 ^ sr2lnkreWm L nc := Nat.one_le_two_pow
  unfold fin2_DmDw
  calc sr2lnkrfdPkX L nc η I.N = sr2lnkrfdPkX L nc η I.N * 1 * 1 := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ a) b

theorem fin2n_fdD (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) :
    ((sr2lnkreFA L nc).bs (sr2lnkrtTuAsASMΛt L) I.steps I.geo.Kc (fun g => I.geo.ks g)).prod ≤ fin2_DmDw I := by
  have K := sr2lnkrfd_pk_sz hk hL nc om hnc hη.le H.hNall.2.1 H.pre (nPv := I.fam.nPv) rfl
  exact le_trans K.hpA (fin2n_one_le H hnc)

theorem fin2n_hdD (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) :
    ∀ x ∈ sr2lcDigits I.φ, x ≤ fin2_DmDw I := by
  intro x hx
  have h1 : x ≤ (sr2lcDigits I.φ).sum := List.le_sum_of_mem hx
  have h2 := fin2_Dm_plan (om := om) H hnc hη
  unfold fin2_DmDw; omega

theorem fin2n_DmDw_le (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) :
    fin2_DmDw I ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η := by
  have hN1 : 1 ≤ I.N := by have := fin2_N2 H hnc; omega
  have h2 : 2 ^ sr2lnkreWm L nc ≤ I.N ^ sr2lnkreWm L nc := Nat.pow_le_pow_left (fin2_N2 H hnc) _
  have e : fin2_DmDw I ≤ I.N ^ (8 * sr2lnkrfdPkKa L nc η + sr2lnkreK0 L nc η + sr2lnkreWm L nc) := by
    unfold fin2_DmDw sr2lnkrfdPkX
    rw [pow_add, pow_add, ← pow_mul, Nat.mul_comm (sr2lnkrfdPkKa L nc η) 8]
    exact Nat.mul_le_mul_left _ h2
  refine e.trans (Nat.pow_le_pow_right hN1 ?_)
  have k1 : sr2lnkvKt L η * sr2lnkwC L nc ≤ sr2lnkvKt L η * sr2lnkrfdPkCC L nc :=
    Nat.mul_le_mul_left _ (by unfold sr2lnkrfdPkCC; omega)
  have k2 : sr2lnkvKt L η * (L.nb * (L.nb * sr2lnkB L)) ≤ sr2lnkvKt L η * sr2lnkrtTuAsB4C1 L nc := by
    apply Nat.mul_le_mul_left
    unfold sr2lnkrtTuAsB4C1
    calc L.nb * (L.nb * sr2lnkB L) = L.nb * (L.nb * sr2lnkB L) * 1 * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by norm_num)) (by omega)
  have hw : sr2lnkreWm L nc ≤ sr2lnkrfdPkKa L nc η := by unfold sr2lnkrfdPkKa sr2lnkrfdWm; omega
  have e1 : 2 * sr2lnkvKt L η * sr2lnkrfdPkCC L nc = 2 * (sr2lnkvKt L η * sr2lnkrfdPkCC L nc) := by ring
  have e2 : 2 * sr2lnkvKt L η * sr2lnkrtTuAsB4C1 L nc = 2 * (sr2lnkvKt L η * sr2lnkrtTuAsB4C1 L nc) := by ring
  have e3 : 2 * sr2lnkvKt L η * sr2lnkwC L nc = 2 * (sr2lnkvKt L η * sr2lnkwC L nc) := by ring
  have e4 : 2 * sr2lnkvKt L η * (L.nb * (L.nb * sr2lnkB L)) = 2 * (sr2lnkvKt L η * (L.nb * (L.nb * sr2lnkB L))) := by ring
  have hKa : 2 * sr2lnkvKt L η * sr2lnkrfdPkCC L nc ≤ sr2lnkrfdPkKa L nc η := by unfold sr2lnkrfdPkKa; omega
  unfold sr2lnkrtTuAsTSK sr2lnkrtTuAsB4K sr2lnkrtTuAsB4E0
  unfold sr2lnkreK0
  omega

variable (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)

/-- **The mask record on the FINAL `Dt`** (`hb.Rc` over the final `Dt.Q0d`, at `sz'`), via `finishHb` at the final `F`. -/
def fin2n_Hb (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F0 : Sr2lnkrtTuAsASMBldBData)
    (S0 : BldBStart I r μ' CLS nE nT) (T0 : ℕ) :
    let R := fin2_maskR B H U hnc hη tm sz F0 S0
    let sz' := finishSize U (bldWM_Dt B H U hnc hη tm sz F0) sz R
    let F := finishData B H U hnc hη tm sz' F0 T0
    let Dt := bldWM_Dt B H U hnc hη tm sz' F
    BldNXHb I nE CLS U Dt ×' BldRKTimes I Dt.Λ Dt.ks Dt.Q0d :=
  finishHb B H U hnc hη tm sz _ (fin2_maskR B H U hnc hη tm sz
    (finishData B H U hnc hη tm (finishSize U (bldWM_Dt B H U hnc hη tm sz F0) sz (fin2_maskR B H U hnc hη tm sz F0 S0)) F0 T0) S0)


end
end Sr2lnkrtTuAsASMCase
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
# BLDFIN2 o: the `s7 / s12` atoms of the real run against the plan (`ModSr2LayNestedKindRamTuAsASMBldFin2o`)

| name | content |
|---|---|
| `fin2o_TSDm_le`, `fin2o_Dm_le`, `fin2o_TSWm_le` | `TSDm <= Dm_pl`, `fin2_Dm <= Dm_pl` (`Dm_pl = fin2_DmDw`), `TSWm <= TbW + 2 PkX = Wm_pl` |
| `fin2o_s7` | `s7Of (Lt, R1 tables, h, geo.ks, Dm, TbR, Wm, reWm, reWm, BB) <= plan.s7 + b` for `Dm <= Dm_pl`, `Wm <= Wm_pl`, `log2 BB <= b` |
| `fin2o_s12` | the same for `s12Of` (`|FTl|, |OTl| <= nb`) against `plan.s12` |
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace APSPResearch.Modular.SharedRows
namespace Sr2lnkrtTuAsASMCase
open Sr2lnkrtTuAsBldA
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}

section Gen
variable {A : Sr2lnkrtTuAsASMPlan QE m η} {I : Sr2lnkrtTuAsASMCase A}

theorem fin2o_TSDm_le (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) :
    sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := I.N) (es := I.es) ≤ fin2_DmDw I :=
  (sr2lnkrfd_pk_sz hk hL nc om hnc hη.le H.hNall.2.1 H.pre (nPv := I.fam.nPv) rfl).hXT.trans (fin2n_one_le H hnc)

theorem fin2o_Dm_le (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) : fin2_Dm I ≤ fin2_DmDw I :=
  fin2_Dm_plan (om := om) H hnc hη

theorem fin2o_TSWm_le (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) :
    sr2lnkrtTuAsTSWm hk hL nc om (η := η) (N := I.N) (es := I.es) ≤
      sr2lnkreTbW L nc om + 2 * sr2lnkrfdPkX L nc η I.N := by
  have K := sr2lnkrfd_pk_sz hk hL nc om hnc hη.le H.hNall.2.1 H.pre (nPv := I.fam.nPv) rfl
  have P := sr2lnkrfd_pk_at hk hL nc om hnc hη.le H.hNall.2.1 H.pre.dom
  have h8 : I.N ^ sr2lnkrfdPkKa L nc η ≤ sr2lnkrfdPkX L nc η I.N := by
    unfold sr2lnkrfdPkX; exact Nat.le_self_pow (by norm_num) _
  have a := P.fV
  have b := K.hXA
  unfold sr2lnkrtTuAsTSWm
  omega

end Gen

theorem fin2o_cube_mono {x y : ℕ} (h : x ≤ y) (c : ℕ) : c * (x + 1) ^ 3 ≤ c * (y + 1) ^ 3 :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)

variable (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hnc : 0 < nc) (hη : 0 < η) (Ce : ℝ) (Ke Ne : ℕ)
  {J : Sr2lnkrtTuAsASMCase (planB (QE := QE) (m := m) (η := η) hset hF hnc hη Ce Ke Ne)}

theorem fin2o_s7 {h : Sr2lnkrtTuHv} (ht : h.t = J.steps) (hK : h.Kc = J.geo.Kc)
    (hB : h.nB = J.split.nBlk J.steps) (hg : h.nTg = J.split.nTag J.steps) {Dm Wm BB b : ℕ}
    (hD : Dm ≤ fin2_DmDw J) (hW : Wm ≤ sr2lnkreTbW L nc om + 2 * sr2lnkrfdPkX L nc η J.N) (hb : Nat.log2 BB ≤ b) :
    sr2lnkrtTuAsASMZs7Of (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc)
      h (fun g => J.geo.ks g) Dm (sr2lnkreTbR L nc) Wm (sr2lnkreWm L nc) (sr2lnkreWm L nc) BB ≤
      ((planB (QE := QE) (m := m) (η := η) hset hF hnc hη Ce Ke Ne).sz J.N J.es).s7 + b := by
  have a := sr2lnkrtTuAsASMZ_log2_mono hD
  have c := sr2lnkrtTuAsASMZ_log2_mono hW
  unfold sr2lnkrtTuAsASMZs7Of
  rw [ht, hK, hB, hg]
  change _ ≤ sr2lnkrtTuAsASMZs7Sum (J.steps * (sr2lnkreΛ L).G * J.geo.Kc * (sr2lnkreFV L nc).nk)
    (sr2lnkreFV L nc).wl.length (sr2lnkreWm L nc) (Nat.log2 (sr2lnkreTbW L nc om + 2 * sr2lnkrfdPkX L nc η J.N)) _
    (J.split.nBlk J.steps * 2) (sr2lnkrfTab L nc om).length (sr2lnkrfMeta L nc).length (Nat.log2 (fin2_DmDw J))
    (Nat.log2 (sr2lnkreTbR L nc)) (Nat.log2 (J.split.nTag J.steps))
    (Nat.log2 ((sr2lnkreFT L nc).bs (sr2lnkrtTuAsASMΛt L) J.steps J.geo.Kc (fun g => J.geo.ks g)).prod)
    (J.steps * (sr2lnkrtTuAsASMΛt L).G * J.geo.Kc * 2) (sr2lnkreFT L nc).wl.length (sr2lnkreWm L nc) + b
  have eG : (sr2lnkrtTuAsASMΛt L).G = (sr2lnkreΛ L).G := rfl
  have eT : (sr2lnkreFT L nc).nk = 2 := rfl
  unfold sr2lnkrtTuAsASMZs7Sum
  rw [eG, eT]
  omega

theorem fin2o_s12 {h : Sr2lnkrtTuHv} (ht : h.t = J.steps) (hK : h.Kc = J.geo.Kc)
    (hB : h.nB = J.split.nBlk J.steps) (hg : h.nTg = J.split.nTag J.steps) {Dm Wm BB b : ℕ} {FTl OTl : List ℕ}
    (hD : Dm ≤ fin2_DmDw J) (hW : Wm ≤ sr2lnkreTbW L nc om + 2 * sr2lnkrfdPkX L nc η J.N) (hb : Nat.log2 BB ≤ b)
    (hFT : FTl.length ≤ L.nb) (hOT : OTl.length ≤ L.nb) :
    sr2lnkrtTuAsASMZs12Of (sr2lnkrtTuAsASMΛt L) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc)
      FTl OTl h (fun g => J.geo.ks g) Dm (sr2lnkreTbR L nc) Wm (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) BB ≤
      ((planB (QE := QE) (m := m) (η := η) hset hF hnc hη Ce Ke Ne).sz J.N J.es).s12 + b := by
  have a := sr2lnkrtTuAsASMZ_log2_mono hD
  have c := sr2lnkrtTuAsASMZ_log2_mono hW
  have d := sr2lnkrtTuAsASMZ_log2_mono (Nat.add_le_add hW hD)
  unfold sr2lnkrtTuAsASMZs12Of
  rw [ht, hK, hB, hg]
  change _ ≤ sr2lnkrtTuAsASMZs12Sum (J.steps * (sr2lnkreΛ L).G * J.geo.Kc * 5)
    (sr2lnkreFA L nc).wl.length (sr2lnkreWm L nc)
    (Nat.log2 (sr2lnkreTbW L nc om + 2 * sr2lnkrfdPkX L nc η J.N + fin2_DmDw J))
    (Nat.log2 (sr2lnkreTbW L nc om + 2 * sr2lnkrfdPkX L nc η J.N)) (sr2lnkreWm L nc) _
    (J.split.nBlk J.steps * 5) (sr2lnkrfTab L nc om).length (sr2lnkrfMeta L nc).length (Nat.log2 (fin2_DmDw J))
    (Nat.log2 (sr2lnkreTbR L nc)) (Nat.log2 (J.split.nTag J.steps))
    (Nat.log2 ((sr2lnkreFT L nc).bs (sr2lnkrtTuAsASMΛt L) J.steps J.geo.Kc (fun g => J.geo.ks g)).prod)
    (J.steps * (sr2lnkrtTuAsASMΛt L).G * J.geo.Kc * 2) (sr2lnkreFT L nc).wl.length (sr2lnkreWm L nc) (2 * L.nb) + b
  have eG : (sr2lnkrtTuAsASMΛt L).G = (sr2lnkreΛ L).G := rfl
  have eT : (sr2lnkreFT L nc).nk = 2 := rfl
  have eA : (sr2lnkreFA L nc).nk = 5 := rfl
  unfold sr2lnkrtTuAsASMZs12Sum
  rw [eG, eT, eA]
  omega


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
# BLDFIN2 p: `eTb hB7 hB12` of `BldRE3AtCP` on the real run (`ModSr2LayNestedKindRamTuAsASMBldFin2p`)

| name | content |
|---|---|
| `fin2p_TbE_le` | sharp `TbE` envelope: the R/V/O Xp stages at `(Z+1) (17500 (Y+2)^2 + 320000 (Y+1)^3 + 35000)` plus the middle (INV/Xs) part |
| `fin2p_pre` | sharp prefill: `KT 99 nTg (t + 7920) + KT 99 nT (BqT 99 nbL nT 200) <= (Z+1)(Y+9010) + (Z+1)(4500 (Y+2)^2 + 9510)` (`WP6c_prefill` spends `2 (Z+1) Q0`) |
| `fin2p_arith` | `240 + pre + TBr <= TbE + 2 (Z+1) Q0` when `TBr <= env + mid + 2`, `mid <= TbE` |
| `fin2p_log_wb`, `fin2p_TdM` | `log2 R <= NxWbT .. R` (`Wn >= 1`); `TPTdM x <= 1000 (Y+2)^2` for `log2 x <= Y` |
| `fin2p_Y` | `s7 + tWb`, `s12 + tWb`, `s12 + LZ + 1`, `tMkt`, `LZ + 1` are `<= Ysz` |
| (instance) | see `Fin2q` |
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace APSPResearch.Modular.SharedRows

/-- The (sharp) TbE envelope: the three Xp stages at `Q_R + Q_V + Q_O` per item (not `6 Q0`), the middle part exact. -/
theorem fin2p_TbE_le (Λ : Sr2lnkrexrL) (FV FT : Sr2lnkrexrF) (Tab Meta : List ℕ) (h : Sr2lnkrtTuHv)
    (ks : ℕ → ℕ) (Dm Rm Wm wm wmV nb BR : ℕ) (FA : Sr2lnkrexrF) (FTl OTl : List ℕ) (wf BQ nbO : ℕ) (off pj : ℕ → ℕ)
    (AR AV AZ AO HR HV HZ HO PB B0 numJ nPJ nPv POOL : ℕ) (hvR hvV hvO : List ℕ)
    (hlR : hvR.length = 99) (hlV : hvV.length = 99) (hlO : hvO.length = 99) {Z Y : ℕ}
    (hlog : Nat.log2 (Z + 1) ≤ Y)
    (hB7 : sr2lnkrtTuAsENB7Tw Λ FV FT Tab Meta h ks Dm Rm Wm wm wmV BR ≤ 60000 * (Y + 1) ^ 3)
    (hB12 : sr2lnkrtTuAsENB12Td Λ FA FT Tab Meta FTl OTl h ks Dm Rm Wm wm wmV wf BQ ≤ 70000 * (Y + 1) ^ 3)
    (hTd : sr2lnkrtTuAsTPTdM BQ ≤ 1000 * (Y + 2) ^ 2)
    (hnb : nb ≤ Z) (hnbO : nbO ≤ Z) (hnT : h.nT ≤ Z) (hcR : h.nI * off h.nT ≤ Z) (hcO : 1 * pj h.nT ≤ Z) :
    sr2lnkrtTuAsWP6cTbE Λ FV FT Tab Meta h ks Dm Rm Wm wm wmV nb BR FA FTl OTl wf BQ nbO off pj AR AV AZ AO HR HV HZ HO PB B0
        numJ nPJ nPv POOL hvR hvV hvO ≤
      (Z + 1) * (17500 * (Y + 2) ^ 2 + 320000 * (Y + 1) ^ 3 + 35000) +
      ((sr2lake3sStArgs AZ ((numJ / nPJ + 1) * nPv) HZ PB [POOL, numJ, nPJ, nPv]).length + 2 +
        sr2lnkrtTuChBInvZT ((numJ / nPJ + 1) * nPv) +
      (([(AZ : ℤ), (numJ : ℤ), (B0 : ℤ), (PB : ℤ)] : List ℤ).length + 2 +
        sr2lnkrtTuXsT numJ (sr2lnkrtTuJiAdT numJ nPJ))) + 2 := by
  have hq := sr2lnkrtTuAsTWQb_le Z
  have h4 : (Nat.log2 (Z + 1) + 1) ^ 2 ≤ (Y + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hQ : sr2lnkrtTuAsTWQb Z ≤ 4500 * (Y + 2) ^ 2 := hq.trans (Nat.mul_le_mul_left _ h4)
  have r := sr2lnkrtTuAsTT_rcl Λ FV FT Tab Meta h ks Dm Rm Wm wm wmV nb BR off (A := AR) (H := HR) (PB := PB) hlR
    (B := Z) (Z := Z) (Q := 4500 * (Y + 2) ^ 2 + 60000 * (Y + 1) ^ 3 + 11000) hnb hnT hcR (by omega)
  have v := sr2lnkrtTuAsTT_vof Λ FV FT Tab Meta h ks Dm Rm Wm wm wmV nb BR off (A := AV) (H := HV) (PB := PB) hlV
    (B := Z) (Z := Z) (Q := 4500 * (Y + 2) ^ 2 + 120000 * (Y + 1) ^ 3 + 12000) hnb hnT hcR (by omega)
  have o := sr2lnkrtTuAsTT_jof (Λ := Λ) (FT := FT) (Tab := Tab) (Meta := Meta) (h := h) (ks := ks) (Dm := Dm) (Rm := Rm)
    (Wm := Wm) (wm := wm) (wmV := wmV) (nb := nbO) FA FTl OTl wf BQ pj (A := AO) (H := HO) (PB := PB) hlO
    (B := Z) (Z := Z) (Q := 5500 * (Y + 2) ^ 2 + 140000 * (Y + 1) ^ 3 + 12000) hnbO hnT hcO (by omega)
  have e : (Z + 1) * (4500 * (Y + 2) ^ 2 + 60000 * (Y + 1) ^ 3 + 11000) +
      (Z + 1) * (4500 * (Y + 2) ^ 2 + 120000 * (Y + 1) ^ 3 + 12000) +
      (Z + 1) * (5500 * (Y + 2) ^ 2 + 140000 * (Y + 1) ^ 3 + 12000) ≤
      (Z + 1) * (17500 * (Y + 2) ^ 2 + 320000 * (Y + 1) ^ 3 + 35000) := by
    rw [← Nat.mul_add, ← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  unfold sr2lnkrtTuAsWP6cTbE
  omega

/-- The prefix `240 + TL + KTb` (sharp, `(Z+1) * small`). -/
theorem fin2p_pre {Y Z t nTg nT nbL : ℕ} (hlog : Nat.log2 (Z + 1) ≤ Y) (ht : t ≤ Y) (hg : nTg ≤ Z) (hn : nT ≤ Z)
    (hnb : nbL ≤ Z) :
    sr2lnkrtTuKT 99 nTg (t + 80 * 99) + sr2lnkrtTuKT 99 nT (sr2lnkrtTuBqT 99 nbL nT 200) ≤
      (Z + 1) * (Y + 9010) + (Z + 1) * (4500 * (Y + 2) ^ 2 + 9510) := by
  have hq := sr2lnkrtTuAsTWQb_le Z
  have h4 : (Nat.log2 (Z + 1) + 1) ^ 2 ≤ (Y + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hQ : sr2lnkrtTuAsTWQb Z ≤ 4500 * (Y + 2) ^ 2 := hq.trans (Nat.mul_le_mul_left _ h4)
  have a := sr2lnkrtTuAsTT_ktZ (K' := 0) (K := 99) (n := nTg) (tq := t + 80 * 99) (q1 := Y + 80 * 99) (q := Y + 9010)
    (Z := Z) (Q := Y + 9010) (by omega) (by omega) hg le_rfl
  have b := sr2lnkrtTuAsTT_bqZ (K' := 0) (K := 99) (n := nT) (nb := nbL) (m := nT) (t := 200) (B := Z) (tm := 200)
    (Z := Z) (Q := 4500 * (Y + 2) ^ 2 + 9510) hnb hn le_rfl hn (by omega)
  omega

/-- The final arithmetic of `eTb`. -/
theorem fin2p_arith {Y Z A C M T : ℕ} (hA : A ≤ (Z + 1) * (Y + 9010) + (Z + 1) * (4500 * (Y + 2) ^ 2 + 9510))
    (hC : C ≤ (Z + 1) * (17500 * (Y + 2) ^ 2 + 320000 * (Y + 1) ^ 3 + 35000) + M + 2) (hM : M ≤ T) :
    240 + A + C ≤ T + 2 * ((Z + 1) * sr2lnkrtTuAsTP5Q0 Y) := by
  have w1 : (Y + 2) ^ 2 ≤ (Y + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have w2 : (Y + 1) ^ 3 ≤ (Y + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have w3 : Y + 2 ≤ (Y + 2) ^ 3 := by
    calc Y + 2 = (Y + 2) ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have w4 : 8 ≤ (Y + 2) ^ 3 := (show 8 = 2 ^ 3 by rfl) ▸ Nat.pow_le_pow_left (by omega) 3
  have key : (Y + 9010) + (4500 * (Y + 2) ^ 2 + 9510) + (17500 * (Y + 2) ^ 2 + 320000 * (Y + 1) ^ 3 + 35000) + 242 ≤
      2 * (400000 * (Y + 2) ^ 3) := by omega
  have e := Nat.mul_le_mul_left (Z + 1) key
  have e2 : 242 ≤ (Z + 1) * 242 := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  unfold sr2lnkrtTuAsTP5Q0
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add] at e
  have e3 : (Z + 1) * (2 * (400000 * (Y + 2) ^ 3)) = 2 * ((Z + 1) * (400000 * (Y + 2) ^ 3)) := by ring
  omega


/-- The middle (INV / Xs) part of `TbE`. -/
theorem fin2p_mid_le (Λ : Sr2lnkrexrL) (FV FT : Sr2lnkrexrF) (Tab Meta : List ℕ) (h : Sr2lnkrtTuHv)
    (ks : ℕ → ℕ) (Dm Rm Wm wm wmV nb BR : ℕ) (FA : Sr2lnkrexrF) (FTl OTl : List ℕ) (wf BQ nbO : ℕ) (off pj : ℕ → ℕ)
    (AR AV AZ AO HR HV HZ HO PB B0 numJ nPJ nPv POOL : ℕ) (hvR hvV hvO : List ℕ) :
    ((sr2lake3sStArgs AZ ((numJ / nPJ + 1) * nPv) HZ PB [POOL, numJ, nPJ, nPv]).length + 2 +
        sr2lnkrtTuChBInvZT ((numJ / nPJ + 1) * nPv) +
      (([(AZ : ℤ), (numJ : ℤ), (B0 : ℤ), (PB : ℤ)] : List ℤ).length + 2 +
        sr2lnkrtTuXsT numJ (sr2lnkrtTuJiAdT numJ nPJ))) ≤
    sr2lnkrtTuAsWP6cTbE Λ FV FT Tab Meta h ks Dm Rm Wm wm wmV nb BR FA FTl OTl wf BQ nbO off pj AR AV AZ AO HR HV HZ HO PB B0
        numJ nPJ nPv POOL hvR hvV hvO := by
  unfold sr2lnkrtTuAsWP6cTbE; omega

theorem fin2p_log_wb {Wn N tR tZ tD Cb R : ℕ} (hW : 1 ≤ Wn) : Nat.log2 R ≤ sr2lnkrtTuNxWbT Wn N tR tZ tD Cb R := by
  have h1 : Nat.log2 R ≤ sr2lnkrexmLdT R 2 := by unfold sr2lnkrexmLdT; nlinarith
  have h2 : sr2lnkrexmLdT R 2 ≤ sr2lnkrtTuNxWbFT N tR tZ tD Cb R + 30 * Wn + 400 := by unfold sr2lnkrtTuNxWbFT; omega
  have h3 := Nat.le_mul_of_pos_left (sr2lnkrtTuNxWbFT N tR tZ tD Cb R + 30 * Wn + 400) hW
  unfold sr2lnkrtTuNxWbT; omega

theorem fin2p_TdM {x Y : ℕ} (h : Nat.log2 x ≤ Y) : sr2lnkrtTuAsTPTdM x ≤ 1000 * (Y + 2) ^ 2 := by
  unfold sr2lnkrtTuAsTPTdM sr2lnkrexmLdT srLog2Steps
  have : (Nat.log2 x + 2) * (30 * Nat.log2 x + 700) ≤ (Y + 2) * (30 * Y + 700) := Nat.mul_le_mul (by omega) (by omega)
  nlinarith

theorem fin2p_Y {Cn Eb Ke N : ℕ} {sz : sr2lnkrtTuAsWP6cSz} :
    sz.s7 + sz.tWb ≤ sr2lnkrtTuAsWP6c_Ysz Cn Eb Ke N sz ∧ sz.s12 + sz.tWb ≤ sr2lnkrtTuAsWP6c_Ysz Cn Eb Ke N sz ∧
    sz.s12 + (sr2lnkrtTuAsWP6c_LZ Cn Eb N + 1) ≤ sr2lnkrtTuAsWP6c_Ysz Cn Eb Ke N sz ∧
    sz.tMkt ≤ sr2lnkrtTuAsWP6c_Ysz Cn Eb Ke N sz ∧ sr2lnkrtTuAsWP6c_LZ Cn Eb N + 1 ≤ sr2lnkrtTuAsWP6c_Ysz Cn Eb Ke N sz := by
  unfold sr2lnkrtTuAsWP6c_Ysz sr2lnkrtTuAsWP6c_LZ
  omega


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
# BLDRT h: `RemA` (`BldEA2Rem`) on the real run (`ModSr2LayNestedKindRamTuAsASMBldRTh`)

Agent BLDRT (fork G4), 2026-12-25. New file. `Dt := bldWM_Dt B H U hnc hη tm sz F` (`F` arbitrary; `Dt.Bud = I.PB` by `rfl`).

Hypothesis `hdn : ∀ t ∈ Dt.done0, t.1 + t.2.1 <= ChAE I.B0 (shape nE)` (front tables end `<= ChAE`) is the same atom
`bldRH_hE`/`Tight.placement` consume (lemmas with this conclusion: `bldRG_hdn_extra` (RAg), `bldMW`, `bldRO`, `bldRS`, `bldCb` record lemmas).

## THE OBSTRUCTION `hB`
LEFT `sr2lnkrtTuAsWP7Tend (rtCsr ..) .. I.EDG ..` = `TlFr (LpEnd (EpEnd I.EDG mE nSE) mL nSL) numI cR cJ nT`
`= I.EDG + 28 mE + 22 mL + 3 (FeRB + FeSB) + 16 + Σ_{τ<nT} (numI cJ τ + cR τ + cR τ cJ τ + 2)`, RIGHT `Dt.Bud = I.PB = I.TUP + I.bT`.
Since `I.EDG = I.PB - I.bE`, `hB` says the back-end scratch `[EDG, Tend)` fits in the Ed band `I.bE = cEd * sr2lkrwSum I.ps ^ dEd`
(Option B, `BldRTed`: the loader calls Ed with `cEd = QE.c0 η + 32`, `dEd = max (QE.d0 η) (5 (KY + 3 TSK) + SY + 2)`;
the Ed contract holds for all `c >= c0`, `d >= d0`). `BldRTl` proves `64 Zb + 16 <= bE` and closes `hB` (`bldRTl_hB`).
The length bounds are in `BldRTj` / `BldRTk` (`mE`) and `BldRTo` (`mL <= nTag * (numR * capB)`).
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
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

/-! ### numerics -/

theorem bldRTh_pb_mul (s1 k1 s2 k2 : ℕ) (ps : List ℕ) :
    polyBound s1 k1 ps * polyBound s2 k2 ps = polyBound (s1 + s2) (k1 + k2) ps := by
  unfold polyBound; rw [pow_add, pow_add]; ring

/-- `Ywide^2 <= pb(S+6, WideK)`. -/
theorem bldRTh_sq (I : Sr2lnkrtTuAsASMCase A) :
    I.Ywide * I.Ywide ≤ polyBound (sr2lnkrtTuAsWP4eS L nc η + 6) (sr2lnkrtTuAsASMWideK L nc om η) I.ps := by
  unfold Ywide
  rw [bldRTh_pb_mul]
  apply sr2lnkrtTuAsWP4b_pb_mono
  · unfold sr2lnkrtTuAsWP4eS; omega
  · unfold sr2lnkrtTuAsASMWideK sr2lnkrtTuAsWP4eK; omega


/-- Word bound for anything below `PB + D + Ywide^2`. -/
theorem bldRTh_wsq (H : I.Ok) {x : ℕ} (hx : x ≤ I.PB + I.D + I.Ywide * I.Ywide) : (x : ℤ) ≤ I.lim.word := by
  have h1 := bldRTh_sq (om := om) I
  have h2 : x ≤ I.PB + I.D + polyBound (sr2lnkrtTuAsWP4eS L nc η + 6) (sr2lnkrtTuAsASMWideK L nc om η) I.ps := by omega
  exact (Int.ofNat_le.mpr h2).trans H.hwide

theorem bldRTh_zt (H : I.Ok) (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hη : 0 < η) :
    I.Zb ≤ I.Ztail ∧ I.Ztail ≤ I.Ywide :=
  ⟨I.count_le_tail, I.tail_le (H.hZb hset hF hη)⟩

/-- Word bound for anything below `PB + D + 4000 Ztail`. -/
theorem bldRTh_wt (S0 : BldBStart I r μ' CLS nE nT) (H : I.Ok) (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (hη : 0 < η) {x : ℕ} (hx : x ≤ I.PB + I.D + 4000 * I.Ztail) : (x : ℤ) ≤ I.lim.word := by
  have C := S0.counts
  have h := (H.tail_word (nT := 0) (H.hZb hset hF hη) (Nat.zero_le _) C.nR_le C.nJ_le).1
  exact (Int.ofNat_le.mpr hx).trans h

theorem bldRTh_numI_le (S0 : BldBStart I r μ' CLS nE nT) : I.numI ≤ I.Zb := by
  have h := S0.addr.ji
  exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans h

/-! ### the three instance atoms -/

theorem bldRTh_hnI (S0 : BldBStart I r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hnc : 0 < nc) (hη : 0 < η) :
    (I.numI : ℤ) ≤ I.lim.word :=
  bldEA2_wd S0 H U hset hF hnc hη ((bldRTh_numI_le S0).trans I.count_le_tail)

theorem bldRTh_h2W (S0 : BldBStart I r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hη : 0 < η) :
    2 * ((2 ^ I.w : ℕ) : ℤ) ≤ I.lim.word := by
  have h := bldRA2_hw2Z H U hset hF hη
  have := bldRTh_wt S0 H hset hF hη (x := 2 * 2 ^ I.w) (by omega)
  exact_mod_cast this

theorem bldRTh_hIW (S0 : BldBStart I r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hη : 0 < η) :
    ((I.numI * 2 ^ I.w : ℕ) : ℤ) ≤ I.lim.word := by
  have h := bldRA2_hw2Z H U hset hF hη
  have z := bldRTh_zt H hset hF hη
  have hn := bldRTh_numI_le S0
  apply bldRTh_wsq (om := om) H
  have : I.numI * 2 ^ I.w ≤ I.Ywide * I.Ywide := Nat.mul_le_mul (by omega) (by omega)
  omega

/-! ### `hnGW`, `hA7` -/

theorem bldRTh_hnGW (B : I.Loaded r μ' CLS nE nT) (S0 : BldBStart I r μ' CLS nE nT) (H : I.Ok)
    (U : I.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hnc : 0 < nc) (hη : 0 < η) :
    ((bldRPpl B H U Dt).sig.nG : ℤ) ≤ I.lim.word := by
  have P := fin2_at (om := om) H hnc hη S0
  have hG := bldRA_nGb B H U Dt
  have h1 : I.N ^ sr2lnkrtTuAsTSK L nc om η ≤ I.Zfront := by
    unfold Zfront
    have := P.M2
    have : I.N ^ sr2lnkrtTuAsTSK L nc om η ≤ (I.N ^ sr2lnkrtTuAsTSK L nc om η) ^ 3 :=
      Nat.le_self_pow (by norm_num) _
    omega
  have h2 : I.Zfront ≤ I.Ztail := le_max_left _ _
  exact bldEA2_wd S0 H U hset hF hnc hη (hG.trans (P.G.trans (h1.trans h2)))

theorem bldRTh_EDG_PB : I.EDG ≤ I.PB := Nat.sub_le _ _

theorem bldRTh_PB_sp (H : I.Ok) : I.PB ≤ I.lim.space := by rw [H.hlim]; exact Nat.le_add_right _ _

/-- Any address `x < liveEnd` is a word-bounded address. -/
theorem bldRTh_addr (H : I.Ok) {x : ℕ} (hx : x < I.liveEnd) :
    |(x : ℤ)| ≤ I.lim.word ∧ I.lim.Addr (x : ℤ) := by
  have h1 : I.liveEnd ≤ I.EDG := by unfold liveEnd; omega
  have h2 := (bldRTh_EDG_PB (I := I)).trans (bldRTh_PB_sp H)
  have hs := fin2_sw H
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_of_nonneg (by positivity)]
    exact le_trans (by exact_mod_cast (show x ≤ I.lim.space by omega)) hs
  · positivity
  · exact_mod_cast (show x < I.lim.space by omega)

theorem bldRTh_hA7 (B : I.Loaded r μ' CLS nE nT) (S0 : BldBStart I r μ' CLS nE nT) (H : I.Ok)
    (U : I.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData) :
    |((bldRPpl B H U Dt).OWa : ℤ) + ((bldRPpl B H U Dt).lab.nT : ℤ)| ≤ I.lim.word ∧
    I.lim.Addr (((bldRPpl B H U Dt).OWa : ℤ) + ((bldRPpl B H U Dt).lab.nT : ℤ)) := by
  have hE := S0.hEge
  have hO : (bldRPpl B H U Dt).OWa = sr2lnkrtTuLayOW I.B0 := rfl
  have hT : (bldRPpl B H U Dt).lab.nT = (I.shape nE).nT := rfl
  have hlt : sr2lnkrtTuLayOW I.B0 + (I.shape nE).nT < I.liveEnd := by
    have : sr2lnkrtTuLayOW I.B0 + (I.shape nE).nT < sr2lnkrtTuChAE I.B0 (I.shape nE) := by
      simp only [sr2lnkrtTuChAE, sr2lnkrtTuLayEnd, sr2lnkrtTuLayJOF, sr2lnkrtTuLayINV, sr2lnkrtTuLayVOF,
        sr2lnkrtTuLayRCL, sr2lnkrtTuLayMKX, sr2lnkrtTuLayMKT, sr2lnkrtTuLayNB, sr2lnkrtTuLayWB, sr2lnkrtTuLayDWE,
        sr2lnkrtTuLayCk1, sr2lnkrtTuLayCd, sr2lnkrtTuLayCl, sr2lnkrtTuLayCb, sr2lnkrtTuLayCk, sr2lnkrtTuLayCx,
        sr2lnkrtTuLayREP, sr2lnkrtTuLayOJ, sr2lnkrtTuLayON]
      omega
    omega
  have := bldRTh_addr H hlt
  rw [hO, hT]; push_cast at this ⊢; exact this

/-! ### the layout of the real plan (`hA14`, `hR0W`): needs the front tables `hdn` -/

/-- The plan's slots lie in `[B0 + LayK, liveEnd)`. -/
theorem bldRTh_lay (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Dt : Sr2lnkrtTuAsASMBldBData) (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1)
    (S0 : BldBStart I r μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (hdn : ∀ t ∈ Dt.done0, t.1 + t.2.1 ≤ sr2lnkrtTuChAE I.B0 (I.shape nE)) :
    Sr2lnkrtTuTLLay (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) I.B0 I.liveEnd (bldRPpl B H U Dt) := by
  rw [rt_pl_eq B H U Dt μ1 hm]
  have hp := (S0.tight.placement H U hset hF hnc hη Dt.done0 hdn (Tot := 0) (Nat.zero_le _)).1
  exact sr2lnkrtTuAsNU5_lay _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp
    (bldRH_hE B H U Dt μ1 hm S0 hnc hη hset hF hdn)

theorem bldRTh_hA14 (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Dt : Sr2lnkrtTuAsASMBldBData) (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1)
    (S0 : BldBStart I r μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (hdn : ∀ t ∈ Dt.done0, t.1 + t.2.1 ≤ sr2lnkrtTuChAE I.B0 (I.shape nE)) :
    |((bldRPpl B H U Dt).sbA : ℤ) + ((bldRPpl B H U Dt).lab.nT : ℤ)| ≤ I.lim.word ∧
    I.lim.Addr (((bldRPpl B H U Dt).sbA : ℤ) + ((bldRPpl B H U Dt).lab.nT : ℤ)) := by
  have hl := (bldRTh_lay B H U Dt μ1 hm S0 hnc hη hset hF hdn).2 ((bldRPpl B H U Dt).sbA,
    (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))).nT + 1) (by simp [sr2lnkrtTuTLSlots])
  have hT : (bldRPpl B H U Dt).lab.nT = (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))).nT := rfl
  have hlt : (bldRPpl B H U Dt).sbA + (bldRPpl B H U Dt).lab.nT < I.liveEnd := by
    rw [hT]; simp only at hl; omega
  have := bldRTh_addr H hlt
  push_cast at this; exact this

theorem bldRTh_hR0W (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Dt : Sr2lnkrtTuAsASMBldBData) (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1)
    (S0 : BldBStart I r μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (hdn : ∀ t ∈ Dt.done0, t.1 + t.2.1 ≤ sr2lnkrtTuChAE I.B0 (I.shape nE)) :
    ∀ q < (bldRPpl B H U Dt).nE, (bldRPpl B H U Dt).R0 + (bldRPpl B H U Dt).nLm * q < I.liveEnd := by
  intro q hq
  have hl := (bldRTh_lay B H U Dt μ1 hm S0 hnc hη hset hF hdn).2 ((bldRPpl B H U Dt).rz.A,
    (bldRPpl B H U Dt).nLm * (bldRPpl B H U Dt).nE + 1) (by simp [sr2lnkrtTuTLSlots])
  have hR : (bldRPpl B H U Dt).R0 = (bldRPpl B H U Dt).rz.A := rfl
  have : (bldRPpl B H U Dt).nLm * q ≤ (bldRPpl B H U Dt).nLm * (bldRPpl B H U Dt).nE :=
    Nat.mul_le_mul_left _ hq.le
  simp only at hl; omega

theorem bldRTh_hR0W' (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Dt : Sr2lnkrtTuAsASMBldBData) (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1)
    (S0 : BldBStart I r μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (hdn : ∀ t ∈ Dt.done0, t.1 + t.2.1 ≤ sr2lnkrtTuChAE I.B0 (I.shape nE)) :
    ∀ q < (bldRPpl B H U Dt).nE, (((bldRPpl B H U Dt).R0 + (bldRPpl B H U Dt).nLm * q : ℕ) : ℤ) ≤ I.lim.word := by
  intro q hq
  have := (bldRTh_addr H (bldRTh_hR0W B H U Dt μ1 hm S0 hnc hη hset hF hdn q hq)).1
  rwa [abs_of_nonneg (by positivity)] at this

/-! ### `hItW` -/

theorem bldRTh_hItW (B : I.Loaded r μ' CLS nE nT) (S0 : BldBStart I r μ' CLS nE nT) (H : I.Ok)
    (U : I.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hη : 0 < η) :
    ∀ u < sr2lnkrtTuFiIB (bldRPpl B H U Dt).lab (bldRPpl B H U Dt).lab.nT, ∀ f < 4,
    (sr2lnkrtTuFiIt (bldRPpl B H U Dt).lab (bldRPpl B H U Dt).sh (bldRPpl B H U Dt).lab.nT u f : ℤ) ≤ I.lim.word := by
  intro u hu f hf
  have C := S0.counts
  have Ad := S0.addr
  have hw := bldRA2_hw2Z H U hset hF hη
  have z := bldRTh_zt H hset hF hη
  have h4 : 4 * I.Zb ≤ I.Ztail := le_max_right _ _
  have hlab : (bldRPpl B H U Dt).lab = I.label := rfl
  have hsh : (bldRPpl B H U Dt).sh = fun τ ρ g =>
      if (I.label.vOf τ ρ g).isSome then (sr2ltmShR I.ξ I.label τ ρ g).val else 0 := rfl
  rw [hsh]; rw [hlab] at hu ⊢
  have hu' : u < I.Zb := by have := Ad.u; unfold items at this; omega
  have hR := C.row_cells
  have hNR := C.nR_le
  have : NeZero (2 ^ I.w) := ⟨by positivity⟩
  apply bldRTh_wt S0 H hset hF hη
  unfold sr2lnkrtTuFiIt
  set T := sr2lnkrtTuFiT I.label I.label.nT u with hTdef
  have hTle : T ≤ I.label.nT := Nat.findGreatest_le _
  have hIB : sr2lnkrtTuFiIB I.label T ≤ u :=
    Nat.findGreatest_spec (P := fun τ => sr2lnkrtTuFiIB I.label τ ≤ u) (Nat.zero_le _) (by simp [sr2lnkrtTuFiIB])
  have hRB : sr2lnkrtTuFeRB I.label T ≤ sr2lnkrtTuFeRB I.label I.label.nT :=
    Finset.sum_le_sum_of_subset (Finset.range_mono hTle)
  have hv : ∀ o : Option (Fin I.numR), o.elim 0 (fun v => v.val + 1) ≤ I.numR := by
    intro o; cases o with
    | none => simp
    | some v => simp only [Option.elim]; exact v.isLt
  have hs : ∀ a b, (if (I.label.vOf T a b).isSome then (sr2ltmShR I.ξ I.label T a b).val else 0) ≤ 2 ^ I.w := by
    intro a b; split_ifs
    · exact (ZMod.val_lt _).le
    · exact Nat.zero_le _
  split_ifs
  · have := Nat.div_le_self (u - sr2lnkrtTuFiIB I.label T) (I.label.nLab T); omega
  · have := Nat.mod_le (u - sr2lnkrtTuFiIB I.label T) (I.label.nLab T); omega
  · have := hv (I.label.vOf T ((u - sr2lnkrtTuFiIB I.label T) / I.label.nLab T)
      ((u - sr2lnkrtTuFiIB I.label T) % I.label.nLab T)); omega
  · have := hs ((u - sr2lnkrtTuFiIB I.label T) / I.label.nLab T) ((u - sr2lnkrtTuFiIB I.label T) % I.label.nLab T)
    simp only at this ⊢; omega

/-! ### `hedW` -/

/-- The entry words are bounded by the row values they copy. -/
theorem bldRTh_etv (row : ℕ → ℕ → ℕ) (R0 nLm cZ DUMJ q X : ℕ) (h4 : row q 4 ≤ X) (h5 : row q 5 ≤ X)
    (h6 : row q 6 - 1 ≤ X) (h7 : row q 7 ≤ X) (hR : R0 + nLm * q ≤ X) (hZ : cZ ≤ X) (hD : DUMJ ≤ X) :
    ∀ f < 9, sr2lnkrtTuEtV row R0 nLm cZ DUMJ (9 * q + f) ≤ X := by
  intro f hf
  have hd := sr2lnkrtTuEw_div (q := q) hf
  unfold sr2lnkrtTuEtV
  have e2 : 9 * q + f - 9 * q = f := by omega
  rw [hd.1, e2]
  unfold sr2lnkrtTuEtRwv sr2lnkrtTuEtDwv
  split_ifs <;> omega

theorem bldRTh_s1 {numR numJ nPv : ℕ} (lab : Sr2ltmLab numR numJ nPv) (e : Sr2lcEdge numR numJ nPv)
    (hT : lab.etup e < lab.nT) : sr2lnkrtTuEwS1 lab e - 1 ≤ sr2lnkrtTuFeSB lab lab.nT := by
  unfold sr2lnkrtTuEwS1
  split_ifs with hc
  · have h1 : (lab.erow e + 1) * lab.cJ (lab.etup e) ≤ lab.cR (lab.etup e) * lab.cJ (lab.etup e) :=
      Nat.mul_le_mul_right _ hc.1
    rw [Nat.succ_mul] at h1
    have h2 : sr2lnkrtTuFeSB lab (lab.etup e + 1) ≤ sr2lnkrtTuFeSB lab lab.nT :=
      Finset.sum_le_sum_of_subset (Finset.range_mono hT)
    have h3 : sr2lnkrtTuFeSB lab (lab.etup e + 1) =
        sr2lnkrtTuFeSB lab (lab.etup e) + lab.cR (lab.etup e) * lab.cJ (lab.etup e) := by
      unfold sr2lnkrtTuFeSB; rw [Finset.sum_range_succ]
    unfold sr2lnkrtTuFeSl
    have := hc.2
    omega
  · exact Nat.zero_le _

theorem bldRTh_ER (S0 : BldBStart I r μ' CLS nE nT) (U : I.EdgeData μ' CLS nE nT) :
    ∀ e ∈ I.bldBER nE U.xq, I.label.etup e < I.label.nT := by
  intro e he
  unfold bldBER sr2lnkrtTuAsNU4ER at he
  have he' := (List.perm_insertionSort _ _).mem_iff.mp he
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp he'
  have hx : U.xq i ∈ sr2lcEdges I.inst (I.fam.pv I.π) (I.fam.frame I.φ) := by
    rw [← U.i_hLst.2.1]; exact List.mem_toFinset.mpr (U.i_hxqmem i)
  rw [S0.hlab]; exact U.i_hLab _ hx

theorem bldRTh_hedW (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Dt : Sr2lnkrtTuAsASMBldBData) (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1)
    (S0 : BldBStart I r μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (hdn : ∀ t ∈ Dt.done0, t.1 + t.2.1 ≤ sr2lnkrtTuChAE I.B0 (I.shape nE)) :
    ∀ q < (bldRPpl B H U Dt).nE, ∀ f < 9, ((sr2lnkrtTuAsBIed (bldRPpl B H U Dt) q f : ℕ) : ℤ) ≤ I.lim.word := by
  intro q hq f hf
  have C := S0.counts
  have Ad := S0.addr
  have z := bldRTh_zt H hset hF hη
  have h4 : 4 * I.Zb ≤ I.Ztail := le_max_right _ _
  have hCl := bldRF_nCls S0
  have hR0 := bldRTh_hR0W B H U Dt μ1 hm S0 hnc hη hset hF hdn q hq
  have hLE : I.liveEnd ≤ I.PB := by
    have := bldRTh_EDG_PB (I := I); unfold liveEnd; omega
  have hSB := C.col_cells
  have hrj := Ad.rj
  apply bldRTh_wt S0 H hset hF hη
  -- row bounds
  have key : ∀ c, sr2lnkrtTuAsTLRowOf (bldRPpl B H U Dt) q c = 0 ∨
      ∃ e ∈ I.bldBER nE U.xq, sr2lnkrtTuAsTLRowOf (bldRPpl B H U Dt) q c =
        (sr2lnkrtTuEwRow (bldRPpl B H U Dt).lab (bldRPpl B H U Dt).π (bldRPpl B H U Dt).F (bldRPpl B H U Dt).nP e).getD c 0 := by
    intro c
    unfold sr2lnkrtTuAsTLRowOf sr2lnkrtTuAsTLRow
    have hER : (bldRPpl B H U Dt).ER = I.bldBER nE U.xq := rfl
    rw [hER]
    cases h : (I.bldBER nE U.xq)[q]? with
    | none => left; rfl
    | some e => right; exact ⟨e, List.mem_of_getElem? h, rfl⟩
  have b4 : sr2lnkrtTuAsTLRowOf (bldRPpl B H U Dt) q 4 ≤ I.Zb := by
    rcases key 4 with h | ⟨e, -, h⟩ <;> rw [h]
    · exact Nat.zero_le _
    · exact (show e.1.val ≤ I.Zb from e.1.isLt.le.trans C.nR_le)
  have b5 : sr2lnkrtTuAsTLRowOf (bldRPpl B H U Dt) q 5 ≤ I.Zb := by
    rcases key 5 with h | ⟨e, -, h⟩ <;> rw [h]
    · exact Nat.zero_le _
    · exact (show e.2.1.val ≤ I.Zb from e.2.1.isLt.le.trans C.nJ_le)
  have b7 : sr2lnkrtTuAsTLRowOf (bldRPpl B H U Dt) q 7 ≤ I.Ztail := by
    rcases key 7 with h | ⟨e, -, h⟩ <;> rw [h]
    · exact Nat.zero_le _
    · exact (show ((I.fam.frame I.φ).cls (e.1, (bldRPpl B H U Dt).π e.2.1)).val ≤ I.Ztail from
        (Fin.isLt _).le.trans hCl)
  have b6 : sr2lnkrtTuAsTLRowOf (bldRPpl B H U Dt) q 6 - 1 ≤ I.Zb := by
    rcases key 6 with h | ⟨e, he, h⟩ <;> rw [h]
    · exact Nat.zero_le _
    · have := bldRTh_s1 I.label e (bldRTh_ER S0 U e he)
      exact (show sr2lnkrtTuEwS1 I.label e - 1 ≤ I.Zb by omega)
  have hcZ : (bldRPpl B H U Dt).cZ = (I.fam.frame I.φ).nCls := rfl
  have hDJ : (bldRPpl B H U Dt).DUMJ = I.numR * I.numJ + 1 := rfl
  refine bldRTh_etv _ _ _ _ _ q _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) f hf

/-! ### `hB` (the obstruction), `hsp` -/

/-- The back end ends at least `16` cells above its record base `RECE`. -/
theorem bldRTh_Tend_ge {numR numI numJ w nPv : ℕ} {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ}
    (csr : SrListCsr inst μ0) (π : Fin numJ → Fin nPv) (F : Sr2lcFrame numR numJ nPv) (rd : Sr2lcRd numI w)
    (ξ ψ : ℕ → ZMod (2 ^ w)) (lab : Sr2ltmLab numR numJ nPv) (nU RECE nSE nSL : ℕ) (it : ℕ → ℕ → ℕ)
    (ent : List (Sr2lcEdge numR numJ nPv × ℕ × ℕ × ℕ)) :
    RECE + 16 ≤ sr2lnkrtTuAsWP7Tend csr π F rd ξ ψ lab nU RECE nSE nSL it ent := by
  unfold sr2lnkrtTuAsWP7Tend
  have h := sr2lnkrtTuTlFr_mono (sr2lnkrtTuBeF0 RECE (sr2lnkrtTuElList rd it nU).length nSE
    (sr2lnkrtTuLlList csr π F ξ ψ ent).length nSL) numI lab.cR lab.cJ (Nat.zero_le lab.nT)
  simp only [sr2lnkrtTuTlFr] at h
  unfold sr2lnkrtTuBeF0 sr2lnkrtTuLpEnd sr2lnkrtTuEpEnd at h ⊢
  omega

/-- The back-end end of the real run (the left side of `hB` and `hsp`). -/
abbrev bldRTh_Tend (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData)
    (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1) : ℕ :=
  sr2lnkrtTuAsWP7Tend (I.rtCsr B H μ1 hm) (bldRPpl B H U Dt).π (bldRPpl B H U Dt).F (Sr2lcRd.ofCsr (I.rtCsr B H μ1 hm)) I.ξ
      (sr2lnkrtTuAsWP7cPsi I.ξ (bldRPpl B H U Dt).F.nCls) (bldRPpl B H U Dt).lab
      (sr2lnkrtTuFiIB (bldRPpl B H U Dt).lab (bldRPpl B H U Dt).lab.nT) I.EDG
      (sr2lnkrtTuFeRB (bldRPpl B H U Dt).lab (bldRPpl B H U Dt).lab.nT) (sr2lnkrtTuFeSB (bldRPpl B H U Dt).lab (bldRPpl B H U Dt).lab.nT)
      (sr2lnkrtTuFiIt (bldRPpl B H U Dt).lab (bldRPpl B H U Dt).sh (bldRPpl B H U Dt).lab.nT)
      (sr2lnkrtTuFeEnt (bldRPpl B H U Dt).lab (sr2lnkrtTuAsWP7eXs (bldRPpl B H U Dt)) (bldRPpl B H U Dt).nE
        (bldRPpl B H U Dt).R0 (bldRPpl B H U Dt).nLm (bldRPpl B H U Dt).cZ)

theorem bldRTh_Tend_ge' (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Dt : Sr2lnkrtTuAsASMBldBData) (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1) :
    I.EDG + 16 ≤ bldRTh_Tend B H U Dt μ1 hm :=
  bldRTh_Tend_ge ..

/-- `Dt.Bud = I.PB` on the real run (`bldRD_Dt1`). -/
theorem bldRTh_Bud (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (hnc : 0 < nc) (hη : 0 < η) (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData) :
    (bldWM_Dt B H U hnc hη tm sz F).Bud = I.PB := rfl

/-- `bE < PB` (the live layout is nonempty below `EDG`). -/
theorem bldRTh_bE_lt (S0 : BldBStart I r μ' CLS nE nT) : I.bE < I.PB ∧ I.EDG = I.PB - I.bE := by
  have := S0.hlay.2
  have h : I.EDG = I.PB - I.bE := rfl
  omega

/-- **The obstruction, exact shape.** On the real run `hB` says that the back-end scratch `[EDG, Tend)`
fits in the Ed band `bE = cEd * sr2lkrwSum ps ^ dEd` (Option B constants, `BldRTed`). -/
theorem bldRTh_hB_iff (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (hnc : 0 < nc) (hη : 0 < η) (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData)
    (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1) (S0 : BldBStart I r μ' CLS nE nT) :
    bldRTh_Tend B H U (bldWM_Dt B H U hnc hη tm sz F) μ1 hm ≤ (bldWM_Dt B H U hnc hη tm sz F).Bud ↔
      bldRTh_Tend B H U (bldWM_Dt B H U hnc hη tm sz F) μ1 hm - I.EDG ≤ I.bE := by
  rw [bldRTh_Bud]
  have h1 := bldRTh_bE_lt S0
  have h2 := bldRTh_Tend_ge' B H U (bldWM_Dt B H U hnc hη tm sz F) μ1 hm
  constructor <;> intro h <;> omega


/-- `hsp` from `hB` (`Bud = PB <= PB + D = space`). -/
theorem bldRTh_hsp (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (hnc : 0 < nc) (hη : 0 < η) (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData)
    (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1)
    (hB : bldRTh_Tend B H U (bldWM_Dt B H U hnc hη tm sz F) μ1 hm ≤ (bldWM_Dt B H U hnc hη tm sz F).Bud) :
    bldRTh_Tend B H U (bldWM_Dt B H U hnc hη tm sz F) μ1 hm ≤ I.lim.space :=
  hB.trans ((bldRTh_Bud B H U hnc hη tm sz F).symm ▸ bldRTh_PB_sp H)

/-! ### the bundles -/

/-- **`PW`: all 9 atoms of `BldEA2PW`** (for any `Dt` whose front tables end `<= ChAE`). -/
theorem bldRTh_PW (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Dt : Sr2lnkrtTuAsASMBldBData) (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1)
    (S0 : BldBStart I r μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (hdn : ∀ t ∈ Dt.done0, t.1 + t.2.1 ≤ sr2lnkrtTuChAE I.B0 (I.shape nE)) :
    BldEA2PW B H U Dt where
  hIW := bldRTh_hIW (om := om) S0 H U hset hF hη
  h2W := bldRTh_h2W S0 H U hset hF hη
  hnI := bldRTh_hnI S0 H U hset hF hnc hη
  hItW := bldRTh_hItW B S0 H U Dt hset hF hη
  hR0W := bldRTh_hR0W' B H U Dt μ1 hm S0 hnc hη hset hF hdn
  hedW := bldRTh_hedW B H U Dt μ1 hm S0 hnc hη hset hF hdn
  hnGW := bldRTh_hnGW B S0 H U Dt hset hF hnc hη
  hA7 := bldRTh_hA7 B S0 H U Dt
  hA14 := bldRTh_hA14 B H U Dt μ1 hm S0 hnc hη hset hF hdn

/-- `WP7cWord` (the `PW` field of `BldEA2Rem`); `hNc` from the ONE size threshold. -/
theorem bldRTh_word (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Dt : Sr2lnkrtTuAsASMBldBData) (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1)
    (S0 : BldBStart I r μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (hdn : ∀ t ∈ Dt.done0, t.1 + t.2.1 ≤ sr2lnkrtTuChAE I.B0 (I.shape nE))
    (hNth : bldWM_Nth L nc om η ≤ I.N) :
    Sr2lnkrtTuAsWP7cWord I.lim (bldRPpl B H U Dt) I.numI I.w :=
  (bldRTh_PW B H U Dt μ1 hm S0 hnc hη hset hF hdn).toWord S0 hset hF hnc hη (bldRA2_Nth_Nc hNth)

/-- **`RemA` on the real run from the ONE residual atom `hB`** (see `bldRTh_hB_iff`). -/
theorem bldRTh_rem (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (hnc : 0 < nc) (hη : 0 < η) (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData)
    (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1) (S0 : BldBStart I r μ' CLS nE nT)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (hdn : ∀ t ∈ (bldWM_Dt B H U hnc hη tm sz F).done0, t.1 + t.2.1 ≤ sr2lnkrtTuChAE I.B0 (I.shape nE))
    (hNth : bldWM_Nth L nc om η ≤ I.N)
    (hB : bldRTh_Tend B H U (bldWM_Dt B H U hnc hη tm sz F) μ1 hm ≤ (bldWM_Dt B H U hnc hη tm sz F).Bud) :
    BldEA2Rem B H U (bldWM_Dt B H U hnc hη tm sz F) μ1 hm where
  hsp := bldRTh_hsp B H U hnc hη tm sz F μ1 hm hB
  hB := hB
  PW := bldRTh_word B H U (bldWM_Dt B H U hnc hη tm sz F) μ1 hm S0 hnc hη hset hF hdn hNth

/-- The 5 pins on the real run (`finishData_ok`, all `rfl`). -/
theorem bldRTh_pin (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (hnc : 0 < nc) (hη : 0 < η) (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz)
    (F0 : Sr2lnkrtTuAsASMBldBData) (T0 : ℕ) :
    BldEA2Pin B H U (bldWM_Dt B H U hnc hη tm sz (finishData B H U hnc hη tm sz F0 T0)) :=
  ⟨fun _ => rfl, rfl, rfl, fun _ _ => rfl, rfl⟩

end
end Sr2lnkrtTuAsASMCase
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
# BLDRT k: `hmE`, `mL` and `hB` on the real run (`ModSr2LayNestedKindRamTuAsASMBldRTk`)

Agent BLDRT, 2026-12-25. New file.
## TABLE
| name | statement | status |
|---|---|---|
| `bldRTk_Tend_le` | from the back-end count bundle `BC : TP15BeCount Dt.nU Dt.mE .. (Dt.Zc * Dt.Y1)
-/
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
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}
  {D : Sr2lnkrtTuAsASMDesign} {Ne' : ℕ}

theorem bldRTk_mE (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData) :
    (sr2lnkrtTuElList (Sr2lcRd.ofCsr (B.csr1 H))
      (sr2lnkrtTuFiIt (bldRPpl B H U Dt).lab (bldRPpl B H U Dt).sh (bldRPpl B H U Dt).lab.nT)
      (sr2lnkrtTuFiIB (bldRPpl B H U Dt).lab (bldRPpl B H U Dt).lab.nT)).length ≤
      sr2lnkrtTuFiIB I.label I.label.nT * I.inst.capA :=
  bldRTj_ElList_len (B.csr1 H) _ _ _ _

/-- **`BldRE3AtCP.hmE`** at the pinned `Dt.mE`. -/
theorem bldRTk_hmE (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η)
    (P : BldREPin B H U Tl Dt hnc hη) :
    Dt.mE ≤ sr2lnkrtTuFiIB I.label I.label.nT * I.inst.capA := by
  rw [P.mE]; exact bldRTk_mE B H U Dt



/-- The transported CSR has the same E/L read lengths. -/
theorem bldRTk_rt_len (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData)
    (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1) :
    (sr2lnkrtTuElList (Sr2lcRd.ofCsr (I.rtCsr B H μ1 hm))
      (sr2lnkrtTuFiIt (bldRPpl B H U Dt).lab (bldRPpl B H U Dt).sh (bldRPpl B H U Dt).lab.nT)
      (sr2lnkrtTuFiIB (bldRPpl B H U Dt).lab (bldRPpl B H U Dt).lab.nT)).length =
    (sr2lnkrtTuElList (Sr2lcRd.ofCsr (B.csr1 H))
      (sr2lnkrtTuFiIt (bldRPpl B H U Dt).lab (bldRPpl B H U Dt).sh (bldRPpl B H U Dt).lab.nT)
      (sr2lnkrtTuFiIB (bldRPpl B H U Dt).lab (bldRPpl B H U Dt).lab.nT)).length ∧
    (sr2lnkrtTuLlList (I.rtCsr B H μ1 hm) (bldRPpl B H U Dt).π (bldRPpl B H U Dt).F I.ξ
      (sr2lnkrtTuAsWP7cPsi I.ξ (bldRPpl B H U Dt).F.nCls)
      (sr2lnkrtTuFeEnt (bldRPpl B H U Dt).lab (sr2lnkrtTuAsWP7eXs (bldRPpl B H U Dt)) (bldRPpl B H U Dt).nE
        (bldRPpl B H U Dt).R0 (bldRPpl B H U Dt).nLm (bldRPpl B H U Dt).cZ)).length =
    (sr2lnkrtTuLlList (B.csr1 H) (bldRPpl B H U Dt).π (bldRPpl B H U Dt).F I.ξ
      (sr2lnkrtTuAsWP7cPsi I.ξ (bldRPpl B H U Dt).F.nCls)
      (sr2lnkrtTuFeEnt (bldRPpl B H U Dt).lab (sr2lnkrtTuAsWP7eXs (bldRPpl B H U Dt)) (bldRPpl B H U Dt).nE
        (bldRPpl B H U Dt).R0 (bldRPpl B H U Dt).nLm (bldRPpl B H U Dt).cZ)).length := by
  refine ⟨rfl, ?_⟩
  simp only [sr2lnkrtTuLlList, sr2lnkrtTuLlQ, List.length_map, List.length_flatMap, List.length_range]
  rfl

/-- **The `Tend` envelope on the real run** from the count bundle `BC` (`bldRE3_BCP`) and the pins. -/
theorem bldRTk_Tend_le (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η)
    (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1) (P : BldREPin B H U Tl Dt hnc hη)
    (BC : Sr2lnkrtTuAsTP15BeCount Dt.nU Dt.mE Dt.nSE Dt.nE2 Dt.mL Dt.nSL Dt.nI Dt.nT2 (Dt.Zc * Dt.Y1) Dt.Q0 Dt.cR Dt.cJ) :
    bldRTh_Tend B H U Dt μ1 hm ≤ I.EDG + 64 * I.Zb + 16 := by
  have hZ : Dt.Zc * Dt.Y1 = I.Zb := by rw [P.Zc, P.Y1]; rfl
  have hl := bldRTk_rt_len B H U Dt μ1 hm
  rw [P.nU, P.mE, P.nSE, P.nE2, P.mL, P.nSL, P.nI, P.nT2, P.cR, P.cJ, hZ, ← hl.1, ← hl.2] at BC
  exact bldRTj_Tend_le (I.rtCsr B H μ1 hm) _ _ _ _ _ _ _ _ _ _ _ _ BC

/-- **`hB` on the real run** from `BC`, the pins and the budget inequality `64 Zb + 16 ≤ bE`. -/
theorem bldRTk_hB (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData)
    (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1) (S0 : BldBStart I r μ' CLS nE nT)
    (P : BldREPin B H U Tl (bldWM_Dt B H U hnc hη tm sz F) hnc hη)
    (BC : Sr2lnkrtTuAsTP15BeCount (bldWM_Dt B H U hnc hη tm sz F).nU (bldWM_Dt B H U hnc hη tm sz F).mE
      (bldWM_Dt B H U hnc hη tm sz F).nSE (bldWM_Dt B H U hnc hη tm sz F).nE2 (bldWM_Dt B H U hnc hη tm sz F).mL
      (bldWM_Dt B H U hnc hη tm sz F).nSL (bldWM_Dt B H U hnc hη tm sz F).nI (bldWM_Dt B H U hnc hη tm sz F).nT2
      ((bldWM_Dt B H U hnc hη tm sz F).Zc * (bldWM_Dt B H U hnc hη tm sz F).Y1) (bldWM_Dt B H U hnc hη tm sz F).Q0
      (bldWM_Dt B H U hnc hη tm sz F).cR (bldWM_Dt B H U hnc hη tm sz F).cJ)
    (hbud : 64 * I.Zb + 16 ≤ I.bE) :
    bldRTh_Tend B H U (bldWM_Dt B H U hnc hη tm sz F) μ1 hm ≤ (bldWM_Dt B H U hnc hη tm sz F).Bud := by
  rw [bldRTh_hB_iff B H U hnc hη tm sz F μ1 hm S0]
  have := bldRTk_Tend_le B H U Tl _ hnc hη μ1 hm P BC
  omega


end
end Sr2lnkrtTuAsASMCase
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
# BLDFIN2 q: `eTb hB7 hB12` on the real run (`ModSr2LayNestedKindRamTuAsASMBldFin2q`)

| name | content |
|---|---|
| `fin2q_Zf` | `log2 Zfront <= plan.tWb` (`fin2_tWb >= LdT Zfront 2`, `FinishSeven.wb`) |
| `fin2q_Res5` | on the real run (`T0 = fin2k_T0 .. nbL`): `mL <= Zb -> fin2m_Res5` (`hmE` = `bldRTk_mE`; `hmL` (restated `mL <= Zb`) is the hypothesis, proved on the real run by `fin2t_hmL` (BldRTo envelope)) (`eTb` via `fin2p_TbE_le` at the `TBr` data + `fin2p_pre` + `fin2p_arith`; `hB7 hB12` via `ASMZ_B7/B12` + `fin2o_s7/s12`) |
| `fin2q_REP` | `BldRE3AtP` on the real run from `mL <= Zb` and `nbL <= Zb` (+ `htW htN hWmW`) |
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 32000000
set_option maxRecDepth 20000
namespace APSPResearch.Modular.SharedRows
namespace Sr2lnkrtTuAsASMCase
open Sr2lnkrtTuAsBldA
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ} {D : Sr2lnkrtTuAsASMDesign} {Ne' : ℕ}

variable (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hnc : 0 < nc) (hη : 0 < η) (Ce : ℝ) (Ke Ne : ℕ)
  {J : Sr2lnkrtTuAsASMCase (planB (QE := QE) (m := m) (η := η) hset hF hnc hη Ce Ke Ne)}

theorem fin2q_Zf (H : J.Ok) (WmW : ℕ) {Q : Sr2lnkrtTuAsTLFDat}
    (hQ : Q.tWb = fin2_tWb J nE CLS WmW)
    (S7 : FinishSeven Q ((planB (QE := QE) (m := m) (η := η) hset hF hnc hη Ce Ke Ne).sz J.N J.es)) :
    Nat.log2 J.Zfront ≤ ((planB (QE := QE) (m := m) (η := η) hset hF hnc hη Ce Ke Ne).sz J.N J.es).tWb := by
  have hW : 1 ≤ Wn L nc := bldNX_Wn1 (om := om) nE CLS H hnc hη
  have a : Nat.log2 J.Zfront ≤ fin2_tWb J nE CLS WmW := by
    unfold fin2_tWb sr2lnkrtTuWbTf
    exact fin2p_log_wb hW
  have b := S7.wb
  omega


/-- **`eTb hB7 hB12 hmE hmL` on the real run**: the residual reduces to `mL <= Zb` (`fin2t_hmL`) (and `nbL <= Zb` for the `MY'.ht` bucket). -/
theorem fin2q_Res5 (B : J.Loaded r μ' CLS nE nT) (H : J.Ok) (U : J.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (tm : Sr2lnkrtTuAsASMBldHTimes) (sz0 : sr2lnkrtTuAsWP6cSz)
    (F0' : Sr2lnkrtTuAsASMBldBData) (S0 : BldBStart J r μ' CLS nE nT) (WmW nbL : ℕ)
    (hnE : nE ≤ J.Zb) (hWmW : WmW ≤ sr2lnkreTbW L nc om + 2 * sr2lnkrfdPkX L nc η J.N) (hnbL : nbL ≤ fin2m_Zb J) :
    let sz := fin2_seed (hk := hk) (hL := hL) (om := om) J sz0 nE CLS WmW
    let F0 := fin2_F0 B H U hnc hη tm sz F0' S0
    let R := fin2_maskR B H U hnc hη tm sz F0 S0
    let sz' := finishSize U (bldWM_Dt B H U hnc hη tm sz F0) sz R
    let T0 := fin2k_T0 (hk := hk) (hL := hL) (om := om) B H U hnc hη tm sz' F0 nbL
    let F := finishData B H U hnc hη tm sz' F0 T0
    let Dt := bldWM_Dt B H U hnc hη tm sz' F
    Dt.mL ≤ fin2m_Zb J → fin2m_Res5 B H U Tl Dt hnc hη := by
  intro sz F0 R sz' T0 F Dt hmL
  have P : BldREPin B H U Tl Dt hnc hη := (finishData_ok B H U hnc hη tm sz' F0 T0 Tl).2.2.2.2.2.2
  have hmE : Dt.mE ≤ sr2lnkrtTuFiIB J.label J.label.nT * J.inst.capA := bldRTk_hmE B H U Tl Dt hnc hη P
  have S7 : FinishSeven Dt.Q0d ((planB (QE := QE) (m := m) (η := η) hset hF hnc hη Ce Ke Ne).sz J.N J.es) :=
    fin2_seven hset hF hnc hη Ce Ke Ne J B H U tm sz0 F0 T0 S0 WmW hnE hWmW
  have hZf := fin2q_Zf hset hF hnc hη Ce Ke Ne (nE := nE) (CLS := CLS) H WmW rfl S7
  have hYs := fin2p_Y (Cn := sr2lnkrtTuAsWP4bCn L nc η) (Eb := sr2lnkrtTuAsWP4bEb L η)
    (Ke := (planB (QE := QE) (m := m) (η := η) hset hF hnc hη Ce Ke Ne).Ke) (N := J.N)
    (sz := (planB (QE := QE) (m := m) (η := η) hset hF hnc hη Ce Ke Ne).sz J.N J.es)
  have Tt := S0.tight
  have Tt' := S0.tight
  unfold Tight at Tt
  have hE := sr2lnkrtTuAsWP4e_E_bounds hset hF hη H.pre.dom
  have K := sr2lnkrtTuAsTP5_counts H.hNall.2.2.2 hE.1 (by positivity) (by positivity) (by positivity) Tt
  have c200 : 200 ≤ fin2m_Zb J := K.1
  have cnT : (J.shape nE).nT + 1 ≤ fin2m_Zb J := K.2.1
  have cWI : (J.shape nE).totW * (J.shape nE).nI + 1 ≤ fin2m_Zb J := K.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have cJ : (J.shape nE).totJ + 1 ≤ fin2m_Zb J := K.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hLZ : Nat.log 2 (fin2m_Zb J) + 1 ≤ sr2lnkrtTuAsWP6c_LZ (sr2lnkrtTuAsWP4bCn L nc η) (sr2lnkrtTuAsWP4bEb L η) J.N :=
    sr2lnkrtTuAsTP5_logZ (C := sr2lnkrtTuAsWP4bC L nc η) (by unfold sr2lnkrtTuAsWP4bC; positivity) H.hNall.2.2.2 hE.1 hE.2
      (Nat.le_ceil _)
  have hlZ1 : Nat.log2 (fin2m_Zb J + 1) ≤ _ := sr2lnkrtTuAsWP6c_log2_le (by omega) (by omega) hLZ
  have hlZ0 : Nat.log2 (fin2m_Zb J) ≤ _ := sr2lnkrtTuAsWP6c_log2_le (by omega) (by omega) hLZ
  have hlogY := hlZ1.trans hYs.2.2.2.2
  have hFT : (fin2k_FTl J).length ≤ L.nb := by simp [fin2k_FTl]
  have hOT : (fin2k_OTl J).length ≤ L.nb := by simp [fin2k_OTl]
  refine ⟨?_, ?_, ?_, hmE, hmL⟩
  · -- eTb
    have hTg : (J.split.nTag J.steps) ≤ fin2m_Zb J := S0.counts.nTg_le
    have hTL : ∃ t, bldR1S_TL J nE (bldWM_Dt B H U hnc hη tm sz' F0) CLS =
        sr2lnkrtTuKT 99 (J.roG nE CLS).nTg (t + 80 * 99) ∧ t ≤ ((planB (QE := QE) (m := m) (η := η) hset hF hnc hη Ce Ke Ne).sz J.N J.es).tMkt :=
      ⟨_, by unfold bldR1S_TL; rw [sr2lnkrtTuHvL_len, sr2lnkrtTuAsTW_layK] <;> rfl, S7.mkt⟩
    obtain ⟨t, et, ht⟩ := hTL
    have hpre := fin2p_pre (t := t) (nTg := (J.roG nE CLS).nTg) (nT := (J.roG nE CLS).nT) (nbL := nbL)
      hlogY (ht.trans hYs.2.2.2.1) hTg (by change (J.shape nE).nT ≤ _; omega) hnbL
    have hl : (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (fin2k_h J nE) (fin2k_ex J nE CLS)) (fin2k_h J nE).O (fin2k_h J nE).nT
        (fin2k_h J nE).nI).length = 99 := (sr2lnkrtTuHvL_len _ _ _ _).trans sr2lnkrtTuAsTW_layK
    have hlO : (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (fin2k_h J nE) (fin2k_ex J nE CLS)) (sr2lnkrtTuLayOJ J.B0 (J.shape nE))
        (fin2k_h J nE).nT 1).length = 99 := (sr2lnkrtTuHvL_len _ _ _ _).trans sr2lnkrtTuAsTW_layK
    have hB7' := le_trans (sr2lnkrtTuAsASMZ_B7 (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om)
        (sr2lnkrfMeta L nc) (fin2k_h J nE) (fun g => J.geo.ks g) (sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := J.N) (es := J.es))
        (sr2lnkreTbR L nc) (sr2lnkrtTuAsTSWm hk hL nc om (η := η) (N := J.N) (es := J.es)) (sr2lnkreWm L nc) (sr2lnkreWm L nc) J.Zfront)
      (fin2o_cube_mono (le_trans (fin2o_s7 hset hF hnc hη Ce Ke Ne (J := J) (h := fin2k_h J nE) rfl rfl rfl rfl
        (fin2o_TSDm_le H hnc hη) (fin2o_TSWm_le H hnc hη) hZf) hYs.1) 60000)
    have hB12' := le_trans (sr2lnkrtTuAsASMZ_B12 (sr2lnkrtTuAsASMΛt L) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om)
        (sr2lnkrfMeta L nc) (fin2k_FTl J) (fin2k_OTl J) (fin2k_h J nE) (fun g => J.geo.ks g)
        (sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := J.N) (es := J.es))
        (sr2lnkreTbR L nc) (sr2lnkrtTuAsTSWm hk hL nc om (η := η) (N := J.N) (es := J.es)) (sr2lnkreWm L nc) (sr2lnkreWm L nc)
        (sr2lnkreWm L nc) J.Zfront)
      (fin2o_cube_mono (le_trans (fin2o_s12 hset hF hnc hη Ce Ke Ne (J := J) (h := fin2k_h J nE) rfl rfl rfl rfl
        (fin2o_TSDm_le H hnc hη) (fin2o_TSWm_le H hnc hη) hZf hFT hOT) hYs.2.1) 70000)
    have hTd := fin2p_TdM (x := J.Zfront) (hZf.trans (le_trans (Nat.le_add_left _ _) hYs.1))
    have hcR : (fin2k_h J nE).nI * sr2lnkrtTuXpV (bldWM_Dt B H U hnc hη tm sz' F0).Q0d.cr (fun _ => 1) (fin2k_h J nE).nT ≤
        fin2m_Zb J := by
      have e : (fin2k_h J nE).nI * sr2lnkrtTuXpV (bldWM_Dt B H U hnc hη tm sz' F0).Q0d.cr (fun _ => 1) (fin2k_h J nE).nT ≤
          (J.shape nE).totW * (J.shape nE).nI := by
        show (fin2k_h J nE).nI * ∑ i ∈ Finset.range _, J.label.cR i * 1 ≤ _
        simp [shape, sr2lnkrtTuAsTP17z, sr2lnkrtTuAsPSz, sr2lnkrtTuXpV, fin2k_h, sr2lnkrtTuLayHv, Nat.mul_comm]
      omega
    have hcO : 1 * sr2lnkrtTuXpV (bldWM_Dt B H U hnc hη tm sz' F0).Q0d.cj (fun _ => 1) (fin2k_h J nE).nT ≤ fin2m_Zb J := by
      have e : 1 * sr2lnkrtTuXpV (bldWM_Dt B H U hnc hη tm sz' F0).Q0d.cj (fun _ => 1) (fin2k_h J nE).nT ≤ (J.shape nE).totJ := by
        show 1 * ∑ i ∈ Finset.range _, J.label.cJ i * 1 ≤ _
        simp [shape, sr2lnkrtTuAsTP17z, sr2lnkrtTuAsPSz, sr2lnkrtTuXpV, fin2k_h, sr2lnkrtTuLayHv]
      omega
    have hTBr : fin2k_TBrI (hk := hk) (hL := hL) (om := om) J nE CLS (bldWM_Dt B H U hnc hη tm sz' F0).Q0d ≤ _ :=
      fin2p_TbE_le (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc)
        (fin2k_h J nE) (fun g => J.geo.ks g) (sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := J.N) (es := J.es)) (sr2lnkreTbR L nc)
        (sr2lnkrtTuAsTSWm hk hL nc om (η := η) (N := J.N) (es := J.es)) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (fin2k_nb J nE)
        J.Zfront (sr2lnkreFA L nc) (fin2k_FTl J) (fin2k_OTl J) (sr2lnkreWm L nc) J.Zfront (fin2k_nbO J nE)
        (sr2lnkrtTuXpV (bldWM_Dt B H U hnc hη tm sz' F0).Q0d.cr fun _ => 1)
        (sr2lnkrtTuXpV (bldWM_Dt B H U hnc hη tm sz' F0).Q0d.cj fun _ => 1)
        (sr2lnkrtTuLayRCL J.B0 (J.shape nE)) (sr2lnkrtTuLayVOF J.B0 (J.shape nE)) (sr2lnkrtTuLayINV J.B0 (J.shape nE))
        (sr2lnkrtTuLayJOF J.B0 (J.shape nE)) J.B0 J.B0 J.B0 J.B0 J.PB J.B0 J.numJ J.nP J.PA J.POOL
        _ _ _ hl hl hlO hlogY hB7' hB12' hTd (fin2m_nb hset hF hη H U Tt') (fin2m_nbO hset hF hη H Tt')
        (by change (J.shape nE).nT ≤ _; omega) hcR hcO
    have fin := fin2p_arith (A := bldR1S_TL J nE (bldWM_Dt B H U hnc hη tm sz' F0) CLS +
        sr2lnkrtTuKT 99 (J.roG nE CLS).nT (sr2lnkrtTuBqT 99 nbL (J.roG nE CLS).nT 200)) (by rw [et]; exact hpre) hTBr le_rfl
    refine le_trans ?_ (Nat.add_le_add_right (fin2p_mid_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) _)
    show 240 + bldR1S_TL J nE (bldWM_Dt B H U hnc hη tm sz' F0) CLS +
        sr2lnkrtTuKT 99 (J.roG nE CLS).nT (sr2lnkrtTuBqT 99 nbL (J.roG nE CLS).nT 200) +
        fin2k_TBrI (hk := hk) (hL := hL) (om := om) J nE CLS (bldWM_Dt B H U hnc hη tm sz' F0).Q0d ≤ _
    rw [Nat.add_assoc 240]
    exact fin
  · -- hB7
    exact le_trans (sr2lnkrtTuAsASMZ_B7 _ _ _ _ _ _ _ _ _ _ _ _ _)
      (fin2o_cube_mono (le_trans (fin2o_s7 hset hF hnc hη Ce Ke Ne (J := J)
        (h := J.bldRPh nE CLS (sr2lnkrtTuChAID J.B0 (J.shape nE))) rfl rfl rfl rfl
        (fin2o_Dm_le H hnc hη) (fin2o_TSWm_le H hnc hη) hZf) hYs.1) 60000)
  · -- hB12
    exact le_trans (sr2lnkrtTuAsASMZ_B12 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
      (fin2o_cube_mono (le_trans (fin2o_s12 hset hF hnc hη Ce Ke Ne (J := J)
        (h := J.bldRPh nE CLS (sr2lnkrtTuChAID J.B0 (J.shape nE))) rfl rfl rfl rfl
        (fin2o_Dm_le H hnc hη) (fin2o_TSWm_le H hnc hη) hlZ0 hFT hOT) hYs.2.2.1) 70000)


/-- **`BldRE3AtP` on the real run** from `mL <= Zb` only (plus `htW htN hWmW` and `nbL <= Zb`; `Tight`, `nE <= Zb` from `S0`). -/
def fin2q_REP (B : J.Loaded r μ' CLS nE nT) (H : J.Ok) (U : J.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (tm : Sr2lnkrtTuAsASMBldHTimes) (sz0 : sr2lnkrtTuAsWP6cSz)
    (F0' : Sr2lnkrtTuAsASMBldBData) (S0 : BldBStart J r μ' CLS nE nT) (WmW nbL : ℕ)
    (htW : tm.nbW = finishNw (J.shape nE)) (htN : tm.nbN = finishNn (J.shape nE))
    (hWmW : WmW ≤ sr2lnkreTbW L nc om + 2 * sr2lnkrfdPkX L nc η J.N) (hnbL : nbL ≤ fin2m_Zb J) :
    let sz := fin2_seed (hk := hk) (hL := hL) (om := om) J sz0 nE CLS WmW
    let F0 := fin2_F0 B H U hnc hη tm sz F0' S0
    let R := fin2_maskR B H U hnc hη tm sz F0 S0
    let sz' := finishSize U (bldWM_Dt B H U hnc hη tm sz F0) sz R
    let T0 := fin2k_T0 (hk := hk) (hL := hL) (om := om) B H U hnc hη tm sz' F0 nbL
    let F := finishData B H U hnc hη tm sz' F0 T0
    let Dt := bldWM_Dt B H U hnc hη tm sz' F
    Dt.mL ≤ fin2m_Zb J → BldRE3AtP B H U Tl Dt hnc hη := fun hmL =>
  fin2m_REP hset hF hnc hη Ce Ke Ne B H U Tl tm sz0 F0' S0 WmW nbL S0.tight htW htN S0.counts.nE_le hWmW
    (fin2q_Res5 hset hF hnc hη Ce Ke Ne B H U Tl tm sz0 F0' S0 WmW nbL S0.counts.nE_le hWmW hnbL hmL)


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
# BLDRT e: the mask atoms `d_sig_NT/NP/NE`, `d_hvT/hvP/hvE`, `m_NR` of `BldMWAtI` on the real run (`ModSr2LayNestedKindRamTuAsASMBldRTe`)

Agent BLDRT (2nd pass), 2026-12-25. Real run: `Dt := bldWM_Dt B H U hnc hη tm sz F` for EVERY `F` (none of these fields reads a free field of `F`).
`h := bldRTe_h = bldRPh .. (ChAID ..)`, `Fr := bldRTe_Fr` (the `TLBFr` of `BldMWAtI`, sig `bldMJ_sg L nc om space Zfront`), `pl := bldRPpl B H U Dt`.
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
namespace APSPResearch.Modular.SharedRows
open Light
namespace Sr2lnkrtTuAsASMCase
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}

/-- The header of `BldMWAtI`. -/
abbrev bldRTe_h (I : Sr2lnkrtTuAsASMCase A) (nE CLS : ℕ) : Sr2lnkrtTuHv := I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))

/-- The free record `Fr` of `BldMWAtI` at the data `Dt`. -/
abbrev bldRTe_Fr (I : Sr2lnkrtTuAsASMCase A) (nE CLS : ℕ) (Dt : Sr2lnkrtTuAsASMBldBData) : Sr2lnkrtTuAsWP5aFree :=
  sr2lnkrtTuAsASMTLBFr I.geo I.steps (bldMJ_sg L nc om I.lim.space I.Zfront) Dt.Λ Dt.ks Dt.Dm (bldRTe_h I nE CLS) I.hT I.PH
    (bldWM_Wm L nc) (sr2lnkrtTuAsQTDbT (Sr2lnkrtTuAsBldA.sg L nc om).sig_WnT (I.geo.nktNPos I.steps) (bldWM_Wm L nc))
    (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc)

/-- `Dm <= M0^8` at the real `Dm`. -/
theorem bldRTe_Dm_le (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData) (S0 : BldBStart I r μ' CLS nE nT) :
    (bldWM_Dt B H U hnc hη tm sz F).Dm ≤ (I.N ^ sr2lnkrtTuAsTSK L nc om η) ^ 8 := by
  show (sr2lcDigits I.φ).sum + 2 ^ sr2lnkreWm L nc * 2 ^ sr2lnkreWm L nc ≤ (I.N ^ sr2lnkrtTuAsTSK L nc om η) ^ 8
  have P := fin2_at (om := om) H hnc hη S0
  have hs := fin2_digits_le H hnc hη S0
  obtain ⟨p2, p3, p8, -, -, p1⟩ := fin2_pows P.M2
  have hw : 2 ^ sr2lnkreWm L nc * 2 ^ sr2lnkreWm L nc ≤ (I.N ^ sr2lnkrtTuAsTSK L nc om η) ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul P.p2w P.p2w
  have h3 : 3 * (I.N ^ sr2lnkrtTuAsTSK L nc om η) ^ 3 ≤ (I.N ^ sr2lnkrtTuAsTSK L nc om η) ^ 2 * (I.N ^ sr2lnkrtTuAsTSK L nc om η) ^ 3 :=
    Nat.mul_le_mul_right _ (by nlinarith [P.M2])
  have e : (I.N ^ sr2lnkrtTuAsTSK L nc om η) ^ 2 * (I.N ^ sr2lnkrtTuAsTSK L nc om η) ^ 3 = (I.N ^ sr2lnkrtTuAsTSK L nc om η) ^ 5 := by ring
  have h5 : (I.N ^ sr2lnkrtTuAsTSK L nc om η) ^ 5 ≤ (I.N ^ sr2lnkrtTuAsTSK L nc om η) ^ 8 := Nat.pow_le_pow_right p1 (by omega)
  omega

theorem bldRTe_XZ (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) :
    I.split.nTag I.steps ≤ I.Zfront ∧ I.split.nFam I.steps ≤ I.Zfront := by
  have X := fin2_Xm (om := om) H hnc hη
  exact ⟨X.1.trans X.2.2.2, X.2.1.trans X.2.2.2⟩

theorem bldRTe_xv (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData) :
    (bldRPpl B H U (bldWM_Dt B H U hnc hη tm sz F)).xv = (bldWM_Dt B H U hnc hη tm sz F).Q0d.xv U.qf ∧
    (bldRPpl B H U (bldWM_Dt B H U hnc hη tm sz F)).κv = (bldWM_Dt B H U hnc hη tm sz F).Q0d.κv U.qf ∧
    (bldRPpl B H U (bldWM_Dt B H U hnc hη tm sz F)).lv = (bldWM_Dt B H U hnc hη tm sz F).Q0d.lv U.qf ∧
    (bldRPpl B H U (bldWM_Dt B H U hnc hη tm sz F)).k1 = (bldWM_Dt B H U hnc hη tm sz F).Q0d.k1 U.qf := by
  have d := fun τ => bldRY_dec (U := U) (tm := tm) (sz := sz) (e := H.nPv_eq hnc hη.le)
    (Q := (bldWM_Dt B H U hnc hη tm sz F).Q0d) rfl U.qf τ
  refine ⟨funext fun τ => (d τ).1.symm, funext fun τ => (d τ).2.1.symm, funext fun τ => (d τ).2.2.2.1.symm,
    funext fun τ => (d τ).2.2.2.2.symm⟩

theorem bldRTe_NT (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData) (S0 : BldBStart I r μ' CLS nE nT) :
    let Dt := bldWM_Dt B H U hnc hη tm sz F
    let h := bldRTe_h I nE CLS
    let Fr := bldRTe_Fr (om := om) I nE CLS Dt
    let pl := bldRPpl B H U Dt
    Sr2lnkrtTuChAMkT I.lim.word Dt.Λ Fr.sig_FT h.t h.Kc Dt.ks h.FR h.nTg h.nF h.nB Dt.dg Dt.Dm h.nT pl.xv pl.κv Fr.sig_TabT Fr.sig_MetaT Fr.sig_WM0T Fr.sig_WM1T Fr.sig_JT Fr.sig_WmT Fr.sig_RmT Fr.sig_MT Fr.sig_WnT (I.geo.nktNPos I.steps) Fr.sig_XT Fr.sig_wmT Fr.sig_wm0T Fr.sig_wm1T := by
  intro Dt h Fr pl
  obtain ⟨e1, e2, -, -⟩ := bldRTe_xv B H U hnc hη tm sz F
  have X := bldRTe_XZ (om := om) H hnc hη
  have R := fin2_NT H U hnc hη tm sz Dt.dg Dt.Dm S0 I.Zfront X.1 X.2 le_rfl (bldRTe_Dm_le B H U hnc hη tm sz F S0) U.qf (tfbv_qf U)
    (fun _ _ j => fin2_hdT (le_refl _ |>.trans (Nat.le_add_left _ _)) _ j)
  show Sr2lnkrtTuChAMkT _ _ _ _ _ _ _ _ _ _ _ _ _ pl.xv pl.κv _ _ _ _ _ _ _ _ _ _ _ _ _ _
  rw [e1, e2]
  exact R

theorem bldRTe_NP (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData) (S0 : BldBStart I r μ' CLS nE nT) :
    let Dt := bldWM_Dt B H U hnc hη tm sz F
    let h := bldRTe_h I nE CLS
    let Fr := bldRTe_Fr (om := om) I nE CLS Dt
    let pl := bldRPpl B H U Dt
    Sr2lnkrtTuChAMkT I.lim.word Dt.Λ Fr.sig_FP h.t h.Kc Dt.ks h.FR h.nTg h.nF h.nB Dt.dg Dt.Dm h.nT pl.lv pl.k1 Fr.sig_TabP Fr.sig_MetaP Fr.sig_WM0P Fr.sig_WM1P Fr.sig_JP Fr.sig_WmP Fr.sig_RmP Fr.sig_MP Fr.sig_WnP (I.geo.nktNPos I.steps) Fr.sig_XP Fr.sig_wmP Fr.sig_wm0P Fr.sig_wm1P := by
  intro Dt h Fr pl
  obtain ⟨-, -, e1, e2⟩ := bldRTe_xv B H U hnc hη tm sz F
  have X := bldRTe_XZ (om := om) H hnc hη
  have R := fin2_NP H U hnc hη tm sz Dt.dg Dt.Dm S0 I.Zfront X.1 X.2 le_rfl (bldRTe_Dm_le B H U hnc hη tm sz F S0) U.qf (tfbv_qf U)
    (fun _ _ j => fin2_hdT (le_refl _ |>.trans (Nat.le_add_left _ _)) _ j)
  show Sr2lnkrtTuChAMkT _ _ _ _ _ _ _ _ _ _ _ _ _ pl.lv pl.k1 _ _ _ _ _ _ _ _ _ _ _ _ _ _
  rw [e1, e2]
  exact R

theorem bldRTe_NE (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData) (S0 : BldBStart I r μ' CLS nE nT) :
    let Dt := bldWM_Dt B H U hnc hη tm sz F
    let h := bldRTe_h I nE CLS
    let Fr := bldRTe_Fr (om := om) I nE CLS Dt
    let pl := bldRPpl B H U Dt
    Sr2lnkrtTuChAMkE I.lim.word Dt.Λ Fr.sig_FE h.t h.Kc Dt.ks h.FR h.nTg h.nF h.nB Dt.dg Dt.Dm h.nT pl.κv Fr.sig_TabE Fr.sig_MetaE Fr.sig_WM0E Fr.sig_WM1E Fr.sig_HYE Fr.sig_JE Fr.sig_WmE Fr.sig_RmE Fr.sig_ME Fr.sig_WnE (I.geo.nktNPos I.steps) Fr.sig_XE Fr.sig_wmE Fr.sig_wm0E Fr.sig_wm1E Fr.sig_wyE := by
  intro Dt h Fr pl
  obtain ⟨-, e2, -, -⟩ := bldRTe_xv B H U hnc hη tm sz F
  have X := bldRTe_XZ (om := om) H hnc hη
  have R := fin2_NE H U hnc hη tm sz Dt.dg Dt.Dm S0 I.Zfront X.1 X.2 le_rfl (bldRTe_Dm_le B H U hnc hη tm sz F S0) U.qf (tfbv_qf U)
    (fun _ _ j g => fin2_hdE (le_refl _ |>.trans (Nat.le_add_left _ _)) _ j g)
  show Sr2lnkrtTuChAMkE _ _ _ _ _ _ _ _ _ _ _ _ _ pl.κv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  rw [e2]
  exact R

/-- Anything `<= 1024 * M0` fits in the space. -/
theorem bldRTe_sp (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) (S0 : BldBStart I r μ' CLS nE nT) {x : ℕ}
    (hx : x ≤ 1024 * I.N ^ sr2lnkrtTuAsTSK L nc om η) : x ≤ I.lim.space := by
  have P := fin2_at (om := om) H hnc hη S0
  obtain ⟨-, -, -, -, p16, -⟩ := fin2_pows P.M2
  have hD := fin2_D9 (L := L) (om := om) H
  have hsp := fin2_space H
  omega

theorem bldRTe_wd_le (k : ℕ) : ∀ y ∈ sr2lnkrtTuAsASMT6_wr I.geo k, y ≤ sr2lnkreWm L nc := by
  intro y hy
  unfold sr2lnkrtTuAsASMT6_wr at hy
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hy
  have hg' : g < L.nb := by
    have := List.mem_range.1 hg
    rwa [sr2lnks_G] at this
  have h3 := Finset.single_le_sum (f := fun g => sr2lnksFT L nc g + sr2lnksFS L nc g +
      sr2lnksOT L nc g + sr2lnksOS L nc g + sr2lnksTG L nc g + sr2lnksCH L nc g +
      sr2lnksUS L nc g + sr2lnkreHi L nc g + sr2lnkreYi L nc g)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hg')
  unfold Sr2lnklGeo.nktWd sr2lnkreWm
  show (if k = 0 then sr2lnksFT L nc g + sr2lnksFS L nc g else if k = 1 then
    sr2lnksOT L nc g + sr2lnksOS L nc g else sr2lnksUS L nc g) ≤ _

  split_ifs <;> omega

theorem bldRTe_wr_len (k : ℕ) : (sr2lnkrtTuAsASMT6_wr I.geo k).length = L.nb := by
  unfold sr2lnkrtTuAsASMT6_wr; simp [sr2lnks_G]

theorem bldRTe_NR (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData) (S0 : BldBStart I r μ' CLS nE nT) :
    let Dt := bldWM_Dt B H U hnc hη tm sz F
    let h := bldRTe_h I nE CLS
    Sr2lnkrtTuChAMkR I.lim.word Dt.Λ h.t h.Kc h.nB (sr2lnkrtTuAsASMT6_wr I.geo 0) (sr2lnkrtTuAsASMT6_wr I.geo 1)
      (sr2lnkrtTuAsASMT6_wr I.geo 2) I.lim.space (bldMJ_sg L nc om I.lim.space I.Zfront).sig_WnT (I.geo.nktNPos I.steps)
      (bldWM_Wm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) := by
  intro Dt h
  have P := fin2_at (om := om) H hnc hη S0
  have Fa := H.frontAt (nE := nE) (B0 := I.B0) (FTl := []) (OTl := []) hnc hη
    (le_refl (sr2lnkrfdWm L nc)) (le_refl (sr2lnkrfdWm L nc)) (le_refl (sr2lnkrfdWm L nc)) (Nat.zero_le _) (Nat.zero_le _)
  set M0 := I.N ^ sr2lnkrtTuAsTSK L nc om η with hM0
  have hWn1 := bldNX_Wn1 (om := om) nE CLS H hnc hη
  have hG : Dt.Λ.G = L.nb := rfl
  have h2f : 2 ^ sr2lnkrfdWm L nc ≤ M0 := Fa.z2wm
  have hwf : sr2lnkreWm L nc ≤ sr2lnkrfdWm L nc := by unfold sr2lnkrfdWm; omega
  have h2w : 2 ^ sr2lnkreWm L nc ≤ 2 ^ sr2lnkrfdWm L nc := Nat.pow_le_pow_right (by decide) hwf
  have hw : sr2lnkreWm L nc ≤ 2 ^ sr2lnkreWm L nc := (Nat.lt_two_pow_self).le
  have hKc : h.Kc ≤ M0 := P.Kc
  have hWnT : (bldMJ_sg L nc om I.lim.space I.Zfront).sig_WnT = Sr2lnkrtTuAsBldA.Wn L nc := rfl
  have hl := fun k => bldRTe_wr_len (I := I) k
  have := P.G; have := P.Nn; have := P.Wn; have := P.p2Wn; have := P.M2
  refine ⟨fin2_hnB, fin2_sw H, hL.nb_pos, hWnT ▸ hWn1, bldRTe_sp H hnc hη S0 (by omega), bldRTe_sp H hnc hη S0 ?_,
    bldRTe_wd_le 0, bldRTe_wd_le 1, bldRTe_wd_le 2, h2w, h2w, h2w, bldRTe_sp H hnc hη S0 ?_,
    bldRTe_sp H hnc hη S0 ?_, bldRTe_sp H hnc hη S0 ?_⟩
  · rw [hWnT, hG]; unfold bldWM_Wm; omega
  all_goals rw [hl, hG]; omega

theorem bldRTe_ties (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData) (hom : Sr2lnkxOmOK L nc om) :
    BldRYTies I (bldWM_Dt B H U hnc hη tm sz F) :=
  ⟨rfl, rfl, fun _ _ => rfl, hom⟩

theorem bldRTe_hvT (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData) (hom : Sr2lnkxOmOK L nc om) :
    let Dt := bldWM_Dt B H U hnc hη tm sz F
    let h := bldRTe_h I nE CLS
    let Fr := bldRTe_Fr (om := om) I nE CLS Dt
    let pl := bldRPpl B H U Dt
    ∀ τ < h.nT, ∀ p < (I.geo.nktNPos I.steps), pl.sig.vT τ p = sr2lnkrtTuNxMkV Dt.ks Fr.sig_WnT Dt.Λ.G h.Kc p (sr2lnkrtTuNxTW0 Fr.sig_TabT Fr.sig_MetaT Fr.sig_WM0T Fr.sig_WnT Dt.Λ.G h.Kc h.nTg h.nF h.nB (pl.xv τ) (pl.κv τ) Dt.dg p) (sr2lnkrtTuNxTW1 Fr.sig_TabT Fr.sig_MetaT Fr.sig_WM1T Fr.sig_FT Dt.Λ h.t h.Kc Dt.ks Fr.sig_WnT (pl.xv τ) p) := by
  intro Dt h Fr pl τ hτ p hp
  have S := bldRY_semI (hk := hk) (hL := hL) (om := om) (η := η) (bldRTe_ties B H U hnc hη tm sz F hom) U (tfbv_qf U)
  exact bldRY_vT S hτ hp

theorem bldRTe_hvP (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData) (hom : Sr2lnkxOmOK L nc om) :
    let Dt := bldWM_Dt B H U hnc hη tm sz F
    let h := bldRTe_h I nE CLS
    let Fr := bldRTe_Fr (om := om) I nE CLS Dt
    let pl := bldRPpl B H U Dt
    ∀ τ < h.nT, ∀ p < (I.geo.nktNPos I.steps), pl.sig.vP τ p = sr2lnkrtTuNxMkV Dt.ks Fr.sig_WnP Dt.Λ.G h.Kc p (sr2lnkrtTuNxTW0 Fr.sig_TabP Fr.sig_MetaP Fr.sig_WM0P Fr.sig_WnP Dt.Λ.G h.Kc h.nTg h.nF h.nB (pl.lv τ) (pl.k1 τ) Dt.dg p) (sr2lnkrtTuNxTW1 Fr.sig_TabP Fr.sig_MetaP Fr.sig_WM1P Fr.sig_FP Dt.Λ h.t h.Kc Dt.ks Fr.sig_WnP (pl.lv τ) p) := by
  intro Dt h Fr pl τ hτ p hp
  have S := bldRY_semI (hk := hk) (hL := hL) (om := om) (η := η) (bldRTe_ties B H U hnc hη tm sz F hom) U (tfbv_qf U)
  exact bldRY_vP S hτ hp

theorem bldRTe_hvE (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData) (hom : Sr2lnkxOmOK L nc om) :
    let Dt := bldWM_Dt B H U hnc hη tm sz F
    let h := bldRTe_h I nE CLS
    let Fr := bldRTe_Fr (om := om) I nE CLS Dt
    let pl := bldRPpl B H U Dt
    ∀ τ < h.nT, ∀ p < (I.geo.nktNPos I.steps), pl.sig.vE τ p = sr2lnkrtTuNxMkV Dt.ks Fr.sig_WnE Dt.Λ.G h.Kc p (sr2lnkrtTuNxEW0 Fr.sig_TabE Fr.sig_MetaE Fr.sig_WM0E Fr.sig_WnE Dt.Λ.G h.Kc h.nTg h.nF h.nB (pl.κv τ) Dt.dg p) (sr2lnkrtTuNxEW1 Fr.sig_TabE Fr.sig_MetaE Fr.sig_WM1E Fr.sig_HYE Fr.sig_FE Dt.Λ h.t h.Kc Dt.ks Fr.sig_WnE (pl.κv τ) p) := by
  intro Dt h Fr pl τ hτ p hp
  have S := bldRY_semI (hk := hk) (hL := hL) (om := om) (η := η) (bldRTe_ties B H U hnc hη tm sz F hom) U (tfbv_qf U)
  exact bldRY_vE S hτ hp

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
# BLDRT fork G2: five `BldMWAtI` fields on the real run

`Dt := bldWM_Dt B H U hnc hη tm sz F`, `pl := bldRPpl B H U Dt`, `h := I.bldRPh nE CLS (ChAID ..)`.

`Dt := bldWM_Dt B H U hnc hη tm sz F` (F arbitrary); `hNth`, `hAsp` not needed. `0 < nE` is used only
through `S0` (`bldRF_nW`, `bldNX_nW1`).
-/

set_option autoImplicit false

namespace APSPResearch.Modular.SharedRows

open Light

/-- Generic: every live receiving class of the nested labelling is `< PA * numR`. -/
theorem bldRTf_rcl_gen {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) (t : ℕ)
    (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (Y : Sr2lnktFS Γ)
    {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nPv) (F : Sr2lcFrame numR numJ nPv) (pIn pOut nP : ℕ)
    (hmk : ∀ a, ∀ g < Y.nInd, Y.mkT (Y.fam (Γ.tag t a)) g < Γ.PA t) :
    ∀ τ < (sr2lnktLab Γ t fp Y inst π F pIn pOut nP).nT, ∀ ρ g,
      g < (sr2lnktLab Γ t fp Y inst π F pIn pOut nP).nLab τ →
      ((sr2lnktLab Γ t fp Y inst π F pIn pOut nP).vOf τ ρ g).isSome = true →
      (sr2lnktLab Γ t fp Y inst π F pIn pOut nP).rcl τ ρ g < Γ.PA t * numR := by
  intro τ hτ ρ g hg hv
  simp only [sr2lnktLab] at hτ hg hv ⊢
  have hmem : sr2lnktTr Γ t fp Y inst π F τ ∈ sr2lnktTrips Γ t fp Y inst π F := by
    unfold sr2lnktTr; rw [List.getD_eq_getElem _ _ hτ]; exact List.getElem_mem _
  obtain ⟨x, -, hx⟩ := (sr2lnkt_trips_mem_iff Γ t fp Y inst π F).1 hmem
  have hRT : sr2lnktRT Γ Y (sr2lnktTr Γ t fp Y inst π F τ).1 (sr2lnktTr Γ t fp Y inst π F τ).2.2.1 g
      < Γ.PA t := by
    rw [← hx] at hg ⊢
    unfold sr2lnktEdgeT sr2lnktTupOf at hg ⊢
    unfold sr2lnktRT sr2lnktK
    dsimp only at hg ⊢
    split_ifs at hg ⊢ with hb
    · exact hmk _ g hg
    · exact Γ.tag_lt t _
  have hRow : sr2lnktRow Γ t fp Y (sr2lnktTr Γ t fp Y inst π F τ).1 (sr2lnktTr Γ t fp Y inst π F τ).2.1
      (sr2lnktTr Γ t fp Y inst π F τ).2.2.1 (sr2lnktTr Γ t fp Y inst π F τ).2.2.2 ρ g < numR := by
    by_contra hc
    simp [hc] at hv
  calc _ < Γ.PA t + Γ.PA t * sr2lnktRow Γ t fp Y (sr2lnktTr Γ t fp Y inst π F τ).1
        (sr2lnktTr Γ t fp Y inst π F τ).2.1 (sr2lnktTr Γ t fp Y inst π F τ).2.2.1
        (sr2lnktTr Γ t fp Y inst π F τ).2.2.2 ρ g := by omega
    _ = Γ.PA t * (sr2lnktRow Γ t fp Y (sr2lnktTr Γ t fp Y inst π F τ).1
        (sr2lnktTr Γ t fp Y inst π F τ).2.1 (sr2lnktTr Γ t fp Y inst π F τ).2.2.1
        (sr2lnktTr Γ t fp Y inst π F τ).2.2.2 ρ g + 1) := by ring
    _ ≤ Γ.PA t * numR := Nat.mul_le_mul_left _ hRow

namespace Sr2lnkrtTuAsASMCase

noncomputable section

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}

/-- **`r5_hmP`** (needs the standard `done0` bound `hdn`, e.g. `bldMW_hdn'`). -/
theorem bldRTf_r5_hmP (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc)
    (hη : 0 < η) (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData)
    (hdn : ∀ t ∈ (bldWM_Dt B H U hnc hη tm sz F).done0, t.1 + t.2.1 ≤ sr2lnkrtTuChAE I.B0 (I.shape nE)) :
    (bldRPpl B H U (bldWM_Dt B H U hnc hη tm sz F)).itm.PH =
      (bldRPpl B H U (bldWM_Dt B H U hnc hη tm sz F)).ph.A := by
  have hA := sr2lnkrtTuAsASMS3_fld I.split I.steps (I.split.fp I.steps I.φ) I.inst (I.fam.pv I.π) (I.fam.frame I.φ)
    (bldWM_Dt B H U hnc hη tm sz F).cfg (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) (I.shape nE)
    (B.csr1 H) I.ξ I.B0 0 (L.np - 1) I.nP U.lst U.qf I.bldBoff I.bldBpj (I.bldBER nE U.xq) U.xq
    (bldWM_Dt B H U hnc hη tm sz F).a1q (I.fullQ nE).phA
    (bldWM_Dt B H U hnc hη tm sz F).vofB (bldWM_Dt B H U hnc hη tm sz F).rclB
    (sr2lnkrtTuAsPL1S0 I.B0 (I.shape nE) (bldWM_Dt B H U hnc hη tm sz F).done0)
  have hS0 : sr2lnkrtTuAsPL1S0 I.B0 (I.shape nE) (bldWM_Dt B H U hnc hη tm sz F).done0 =
      (I.fullQ nE).lamB + (I.fullQ nE).nTg := by
    rw [sr2lnkrtTuAsASMS3_S0 I.B0 (I.shape nE) _ hdn]
    rfl
  have N := sr2lnkrtTuAsASMS3_nat (q := I.fullQ nE) (u := I.fullU nE) (FiIB := I.items) hA hS0 rfl rfl rfl rfl
    rfl rfl rfl (by show L.nb = _; exact (fin2h_G (I := I)).symm) rfl rfl rfl
  have e1 : (bldRPpl B H U (bldWM_Dt B H U hnc hη tm sz F)).itm.PH = (I.fullQ nE).phA := rfl
  rw [e1]
  exact N.e147

/-- **`r5_hrclLt`** (no extra hypothesis). -/
theorem bldRTf_r5_hrclLt (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc)
    (hη : 0 < η) (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData) :
    ∀ τ < (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))).nT,
      ∀ ρ < (bldRPpl B H U (bldWM_Dt B H U hnc hη tm sz F)).lab.cR τ,
      ∀ g < (bldRPpl B H U (bldWM_Dt B H U hnc hη tm sz F)).lab.nLab τ,
      ((bldRPpl B H U (bldWM_Dt B H U hnc hη tm sz F)).lab.vOf τ ρ g).isSome = true →
      (bldRPpl B H U (bldWM_Dt B H U hnc hη tm sz F)).lab.rcl τ ρ g < (I.fam.frame I.φ).nCls := by
  intro τ hτ ρ _ g hg hv
  exact bldRTf_rcl_gen I.geo I.steps (I.split.fp I.steps I.φ) (sr2lnkreY hk hL nc om η I.N I.es I.φ) I.inst
    (I.fam.pv I.π) (I.fam.frame I.φ) 0 (L.np - 1) I.nP
    (fun a g hg => sr2lnkrtTuAsTQ_mk_lt (Z := I.split) (I.split.fp I.steps I.φ) I.split_ok hg ⟨a, rfl⟩)
    τ hτ ρ g hg hv

/-- **`r4_hbv`** from the start data `S0` (`Counts`, `AddressCounts`) and `bldRF_nW`. -/
theorem bldRTf_r4_hbv (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc)
    (hη : 0 < η) (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData)
    (S0 : BldBStart I r μ' CLS nE nT) (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) :
    ∀ q < (bldRPpl B H U (bldWM_Dt B H U hnc hη tm sz F)).nE,
      (bldRPpl B H U (bldWM_Dt B H U hnc hη tm sz F)).lab.eg ((bldRPpl B H U (bldWM_Dt B H U hnc hη tm sz F)).xq q) ≤ (bldRPpl B H U (bldWM_Dt B H U hnc hη tm sz F)).Bd ∧
      ((bldRPpl B H U (bldWM_Dt B H U hnc hη tm sz F)).F.cls (((bldRPpl B H U (bldWM_Dt B H U hnc hη tm sz F)).xq q).1, (bldRPpl B H U (bldWM_Dt B H U hnc hη tm sz F)).π ((bldRPpl B H U (bldWM_Dt B H U hnc hη tm sz F)).xq q).2.1)).val ≤ (bldRPpl B H U (bldWM_Dt B H U hnc hη tm sz F)).Bd ∧
      (bldRPpl B H U (bldWM_Dt B H U hnc hη tm sz F)).lab.erow ((bldRPpl B H U (bldWM_Dt B H U hnc hη tm sz F)).xq q) ≤ (bldRPpl B H U (bldWM_Dt B H U hnc hη tm sz F)).Bd ∧
      (bldRPpl B H U (bldWM_Dt B H U hnc hη tm sz F)).lab.ename ((bldRPpl B H U (bldWM_Dt B H U hnc hη tm sz F)).xq q) ≤ (bldRPpl B H U (bldWM_Dt B H U hnc hη tm sz F)).Bd ∧
      (bldRPpl B H U (bldWM_Dt B H U hnc hη tm sz F)).a1q q ≤ (bldRPpl B H U (bldWM_Dt B H U hnc hη tm sz F)).Bd ∧
      (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))).DWE + q * (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))).nW ≤ I.lim.space ∧
      (bldRPpl B H U (bldWM_Dt B H U hnc hη tm sz F)).lab.cR ((bldRPpl B H U (bldWM_Dt B H U hnc hη tm sz F)).lab.etup ((bldRPpl B H U (bldWM_Dt B H U hnc hη tm sz F)).xq q)) ≤ (bldRPpl B H U (bldWM_Dt B H U hnc hη tm sz F)).Bd ∧
      (bldRPpl B H U (bldWM_Dt B H U hnc hη tm sz F)).lab.cJ ((bldRPpl B H U (bldWM_Dt B H U hnc hη tm sz F)).lab.etup ((bldRPpl B H U (bldWM_Dt B H U hnc hη tm sz F)).xq q)) ≤ (bldRPpl B H U (bldWM_Dt B H U hnc hη tm sz F)).Bd ∧
      I.numR ≤ (bldRPpl B H U (bldWM_Dt B H U hnc hη tm sz F)).Bd ∧ (bldRPpl B H U (bldWM_Dt B H U hnc hη tm sz F)).nP ≤ (bldRPpl B H U (bldWM_Dt B H U hnc hη tm sz F)).Bd ∧
      I.numJ ≤ (bldRPpl B H U (bldWM_Dt B H U hnc hη tm sz F)).Bd ∧ I.fam.nPv ≤ (bldRPpl B H U (bldWM_Dt B H U hnc hη tm sz F)).Bd ∧
      (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))).nW ≤ (bldRPpl B H U (bldWM_Dt B H U hnc hη tm sz F)).Bd := by
  intro q hq
  have C := S0.counts
  have hZt : I.Zb ≤ I.Ztail := I.count_le_tail
  have hBd : I.Ztail ≤ (bldRPpl B H U (bldWM_Dt B H U hnc hη tm sz F)).Bd := Nat.le_add_right _ _
  have hq' : q < nE := hq
  have hx : U.xq q ∈ sr2lcEdges I.inst (I.fam.pv I.π) (I.fam.frame I.φ) := by
    rw [← U.i_hLst.2.1]; exact List.mem_toFinset.2 (U.i_hxqmem q)
  obtain ⟨h1, h2, h3, h4⟩ := (H.hOK hnc hη.le).lt _ hx
  have hsum : ∀ τ < I.label.nT, I.label.cR τ ≤ I.Zb ∧ I.label.cJ τ ≤ I.Zb := by
    intro τ hτ
    have r1 := C.row_cells
    have r2 := C.col_cells
    unfold sr2lnkrtTuFeRB at r1
    unfold sr2lnkrtTuFeSB at r2
    have s1 := Finset.single_le_sum (f := I.label.cR) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hτ)
    have s2 := Finset.single_le_sum (f := fun τ' => I.label.cR τ' * I.label.cJ τ') (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 hτ)
    have hpos : 0 < I.label.cR τ := by
      show 0 < 2 ^ _ * _
      positivity
    have s3 : I.label.cJ τ ≤ I.label.cR τ * I.label.cJ τ := Nat.le_mul_of_pos_left _ hpos
    constructor <;> omega
  obtain ⟨hcR, hcJ⟩ := hsum _ h1
  have hnPv : I.fam.nPv = I.PA := H.nPv_eq hnc hη.le
  have hnLab : I.label.nLab (I.label.etup (U.xq q)) ≤ (I.shape nE).nI + 1 := by
    show (if _ then (sr2lnkreY hk hL nc om η I.N I.es I.φ).nInd else 1) ≤ _
    have e : (sr2lnkreY hk hL nc om η I.N I.es I.φ).nInd = (I.shape nE).nI := I.nI_eq.symm
    split_ifs <;> omega
  have hcls : ((I.fam.frame I.φ).cls ((U.xq q).1, I.fam.pv I.π (U.xq q).2.1)).val ≤ I.Ztail :=
    (Fin.isLt _).le.trans (bldRF_nCls S0)
  have ha1 : sr2lnkrtTuJiPv (I.fam.pv I.π) (U.xq q).2.1.val ≤ I.Zb := by
    unfold sr2lnkrtTuJiPv
    split_ifs
    · exact (Fin.isLt _).le.trans (hnPv ▸ C.nPA_le)
    · exact Nat.zero_le _
  have hDWE : (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))).DWE +
      q * (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))).nW ≤ I.lim.space := by
    have l1 := (sr2lnkrtTuAsASMT4_lay_le I.B0 (I.shape nE)).1
    have l2 := S0.hEge.trans (I.liveEnd_le.trans H.i_hPBsp)
    have l3 : q * (I.shape nE).nW ≤ (I.shape nE).nE * (I.shape nE).nW := Nat.mul_le_mul_right _ hq'.le
    show sr2lnkrtTuLayDWE I.B0 (I.shape nE) + q * (I.shape nE).nW ≤ _
    omega
  have hnW := bldRF_nW H S0 hset hF hη
  have hPv : I.fam.nPv ≤ I.Zb := hnPv ▸ C.nPA_le
  refine ⟨?_, ?_, ?_, ?_, ?_, hDWE, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := C.nI_le; show I.label.eg (U.xq q) ≤ _; omega
  · exact hcls.trans hBd
  · show I.label.erow (U.xq q) ≤ _; omega
  · show I.label.ename (U.xq q) ≤ _; omega
  · show sr2lnkrtTuJiPv (I.fam.pv I.π) (U.xq q).2.1.val ≤ _; omega
  · show I.label.cR (I.label.etup (U.xq q)) ≤ _; omega
  · show I.label.cJ (I.label.etup (U.xq q)) ≤ _; omega
  · have := C.nR_le; omega
  · have := C.nP_le; show I.nP ≤ _; omega
  · have := C.nJ_le; omega
  · omega
  · omega

/-- Common `M0`-bounds (`M0 = N^TSK`) used by `m_hSp` and `d_Wd`. -/
theorem bldRTf_M0 (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) (S0 : BldBStart I r μ' CLS nE nT) :
    2 ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η ∧
    bldWM_Wm L nc ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η ∧
    2 ^ (Sr2lnkrtTuAsBldA.sg L nc om).sig_WnT ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η ∧
    (Sr2lnkrtTuAsBldA.sg L nc om).sig_WnT ≤ I.geo.nktNPos I.steps ∧
    2 ^ I.geo.nktNPos I.steps ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η ∧
    I.geo.nktNPos I.steps ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η := by
  have P := fin2_at H hnc hη S0
  have F := H.frontAt (nE := nE) (B0 := I.B0) (FTl := []) (OTl := []) hnc hη
    (le_refl (sr2lnkrfdWm L nc)) (le_refl (sr2lnkrfdWm L nc)) (le_refl (sr2lnkrfdWm L nc)) (Nat.zero_le _)
    (Nat.zero_le _)
  have hp : 2 ^ I.geo.nktNPos I.steps ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η :=
    (sr2lnkrtTuAsB4_pow_npos hk hL nc om hnc hη.le H.hNall.2.1 H.pre.dom).trans
      (Nat.pow_le_pow_right H.hNall.2.2.2 (by unfold sr2lnkrtTuAsTSK sr2lnkrtTuAsB4K; omega))
  have hnW1 := bldNX_nW1 (om := om) H hnc hη S0
  have hNx := bldNX_hNx (nE := nE) (om := om) CLS H hnc hη
  have hWnN : (Sr2lnkrtTuAsBldA.sg L nc om).sig_WnT ≤ I.geo.nktNPos I.steps := by
    rw [← hNx]; exact Nat.le_mul_of_pos_left _ hnW1
  exact ⟨P.M2, F.z2wm, (Nat.pow_le_pow_right (by decide) hWnN).trans hp, hWnN, hp, P.Nn⟩

/-- **`m_hSp`** (from `S0`; via `bldWM_hSp` and `64 M0^9 <= D`). -/
theorem bldRTf_m_hSp (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc)
    (hη : 0 < η) (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData)
    (S0 : BldBStart I r μ' CLS nE nT) :
    16 * (bldWM_Wm L nc + 2 ^ (bldMJ_sg L nc om I.lim.space I.Zfront).sig_WnT + I.geo.nktNPos I.steps + 4)
      + (bldMJ_sg L nc om I.lim.space I.Zfront).sig_WnT
      + ((I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))).DWE
        + (bldRPpl B H U (bldWM_Dt B H U hnc hη tm sz F)).nE
          * (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))).nW) + 2 ≤ I.lim.space := by
  obtain ⟨hM2, hWm, hpW, hWnN, -, hNn⟩ := bldRTf_M0 (om := om) H hnc hη S0
  have hD := fin2_D9 (om := om) H
  have hpw := (fin2_pows hM2).2.2.2.2.1
  refine bldWM_hSp B H U (bldWM_Dt B H U hnc hη tm sz F) S0 ?_
  generalize I.N ^ sr2lnkrtTuAsTSK L nc om η = M0 at *
  generalize M0 ^ 9 = M9 at *
  omega

/-- **`d_Wd`** (from `S0 hset hF`; all ten word fields via `sr2lnkrtTuAsWP4d_word` at `Y = Ywide`, `hokWide`). -/
theorem bldRTf_d_Wd (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc)
    (hη : 0 < η) (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData)
    (S0 : BldBStart I r μ' CLS nE nT) (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) :
    Sr2lnkrtTuAsASMTWord I.split I.steps (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) I.nP I.lim I.Ztail
      (bldWM_Dt B H U hnc hη tm sz F).Λ (bldWM_Dt B H U hnc hη tm sz F).ks
      (bldRPpl B H U (bldWM_Dt B H U hnc hη tm sz F)) (bldWM_Dt B H U hnc hη tm sz F).w8
      (sr2lnkrtTuAsASMTLBFr (sr2lnksGeo L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η I.N I.es om) I.steps
        (bldMJ_sg L nc om I.lim.space I.Zfront) (bldWM_Dt B H U hnc hη tm sz F).Λ
        (bldWM_Dt B H U hnc hη tm sz F).ks (bldWM_Dt B H U hnc hη tm sz F).Dm
        (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) I.hT I.PH (bldWM_Wm L nc)
        (sr2lnkrtTuAsQTDbT (Sr2lnkrtTuAsBldA.sg L nc om).sig_WnT (I.geo.nktNPos I.steps) (bldWM_Wm L nc))
        (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc)) := by
  have C := S0.counts
  have P := fin2_at H hnc hη S0
  have Fr := H.frontAt (nE := nE) (B0 := I.B0) (FTl := []) (OTl := []) hnc hη
    (le_refl (sr2lnkrfdWm L nc)) (le_refl (sr2lnkrfdWm L nc)) (le_refl (sr2lnkrfdWm L nc)) (Nat.zero_le _)
    (Nat.zero_le _)
  obtain ⟨hM2, -, -, -, hp, -⟩ := bldRTf_M0 (om := om) H hnc hη S0
  have hZY : I.Ztail ≤ I.Ywide := I.tail_le (H.hZb hset hF hη)
  have hZbY : I.Zb ≤ I.Ywide := I.count_le_tail.trans hZY
  have hMY : I.N ^ sr2lnkrtTuAsTSK L nc om η ≤ I.Ywide := by
    refine le_trans ?_ I.front_le
    unfold Zfront
    have := (fin2_pows hM2).2.2.2.2.2
    have h3 : I.N ^ sr2lnkrtTuAsTSK L nc om η ≤ (I.N ^ sr2lnkrtTuAsTSK L nc om η) ^ 3 :=
      Nat.le_self_pow (by decide) _
    omega
  have hM : ∀ x, x ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η → x ≤ I.Ywide := fun x hx => hx.trans hMY
  have hZ : ∀ x, x ≤ I.Zb → x ≤ I.Ywide := fun x hx => hx.trans hZbY
  have hG : (sr2lnkrtTuAsASMΛt L).G = sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η I.N I.es) :=
    (sr2lnkre_G nc η I.N I.es)
  have hwm : sr2lnkrtTuAsNU11_wm I.geo I.split ≤ sr2lnkreWm L nc := fin2h_wm (om := om)
  have h2wm : 2 ^ sr2lnkrtTuAsNU11_wm I.geo I.split ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η :=
    (Nat.pow_le_pow_right (by decide) hwm).trans P.p2w
  have hpT : ((sr2lnkrtTuAsNU11_ecFT I.geo).bs (sr2lnkrtTuAsASMΛt L) I.steps I.geo.Kc
      (fun g => I.geo.ks g)).prod ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η := by
    rw [fin2h_pT (hk := hk) (om := om)]; exact P.pT
  have At : Sr2lnkrtTuAsWP4dAtoms I.split I.steps (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) I.nP
      I.Ztail (sr2lnkrtTuAsASMΛt L) (fun g => I.geo.ks g) (bldRPpl B H U (bldWM_Dt B H U hnc hη tm sz F))
      I.Ywide := by
    refine ⟨hM _ (by have := Fr.one; omega), hM _ P.t, hM _ Fr.zG, hM _ P.Kc, ?_, ?_, ?_, ?_,
      hM _ (hwm.trans ((Nat.lt_two_pow_self).le.trans P.p2w)), hM _ h2wm, ?_, hM _ hpT, ?_, hZY,
      hZ _ C.nPA_le, hZ _ C.nPA_le, hM _ Fr.zPV, hM _ hp, hZ _ C.nP_le, hZ _ C.nJ_le, hZ _ C.nE_le⟩
    · exact (le_of_eq (fin2h_lFA (I := I))).trans (hM _ Fr.zlA)
    · exact (le_of_eq (fin2h_lecT (I := I))).trans (hM _ P.lT)
    · exact (le_of_eq (fin2h_legT (I := I))).trans (hM _ P.lT)
    · exact (le_of_eq (fin2h_legT (I := I))).trans (hM _ P.lT)
    · exact (le_of_eq (fin2h_pA (hk := hk) (om := om) (I := I))).trans (hM _ Fr.zpA)
    · exact hM _ ((sr2lnkrtTuAsWP4e_prodE_le I.geo I.split I.split_ok (sr2lnkrtTuAsASMΛt L) I.steps I.geo.Kc
        (fun g => I.geo.ks g) hG).trans hpT)
  have hwb : ∀ q < (bldRPpl B H U (bldWM_Dt B H U hnc hη tm sz F)).nE,
      (bldWM_Dt B H U hnc hη tm sz F).w8 q 1 ≤ I.Ztail := fun q _ =>
    ((U.xq q).1.isLt.le.trans C.nR_le).trans I.count_le_tail
  have h1 := sr2lnkrtTuAsWP4e_hs L nc η
  have h2 := sr2lnkrtTuAsWP4e_hk L nc η
  exact sr2lnkrtTuAsWP4d_word (sY := sr2lnkrtTuAsWP4eSY L nc η + 2)
    (kY := sr2lnkrtTuAsWP4eKY L nc η + 3 * sr2lnkrtTuAsTSK L nc om η) (Y := I.Ywide)
    I.split I.steps _ I.nP I.lim I.Ztail (sr2lnkrtTuAsASMΛt L) (fun g => I.geo.ks g) _ _ H.hokWide le_rfl
    (by omega) (by unfold sr2lnkrtTuAsASMWideK; omega) At hwb _

end

end Sr2lnkrtTuAsASMCase

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section

/-!
# BLDRT g: the prologue ties `o_O : WP5bOut` of `BldMWAtI` on the real run (`ModSr2LayNestedKindRamTuAsASMBldRTg`)

Agent BLDRT (fork G3), 2026-12-25; restated 2026-12-25 (sig stage reads extra slot 54, see below).
## TABLE
| item | statement | status |
|---|---|---|
| `bldRTg_slot0` | `(bldRPh ..).ex 0 = I.N`, `(bldRPpl ..).sig.N = I.geo.nktNPos I.steps` | `rfl` |
RESIDUAL: `hdn : ∀ t ∈ Dt.done0, t.1 + t.2.1 ≤ ChAE B0 (shape nE)` (same atom as in `bldMW_toRT`; only used for `PL1S0 = ChAE + nTg`).
-/
set_option autoImplicit false
set_option maxHeartbeats 16000000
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

theorem bldRTg_tie (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData)
    (hdn : ∀ t ∈ Dt.done0, t.1 + t.2.1 ≤ sr2lnkrtTuChAE I.B0 (I.shape nE))
    (hPHs : I.PH = Dt.cfg.phSrc) :
    Sr2lnkrtTuAsASMLMTie (I.geo.nktNPos I.steps) nE (I.split.nTag I.steps / I.split.nFam I.steps) I.nP I.B0 (I.fullQ nE) (I.fullU nE)
      (bldRPpl B H U Dt) := by
  refine sr2lnkrtTuAsASMLM_tie I.split I.steps (I.split.fp I.steps I.φ) I.inst (I.fam.pv I.π) (I.fam.frame I.φ) Dt.cfg
    (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) (I.shape nE) (B.csr1 H) I.ξ I.B0 0 (L.np - 1) I.nP
    U.lst U.qf I.bldBoff I.bldBpj (I.bldBER nE U.xq) U.xq Dt.a1q (I.fullQ nE).phA Dt.vofB Dt.rclB
    (PH := I.PH) (done0 := Dt.done0) (FiIB := I.items) rfl hdn rfl rfl rfl rfl rfl rfl rfl rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ ?_ rfl rfl rfl rfl rfl rfl rfl ?_ rfl hPHs rfl rfl
  · exact (sr2lnks_G L (sr2lnkpN L nc) nc η I.N I.es).symm
  · exact (sr2lnkreDn18_nktW_eq hk hL nc om η I.N I.es).symm

/-- The slot-54 tie `sigv.1` on the real header: `ex 54 = nW * Dn18WnC = nktNPos steps = pl.sig.N`. -/
theorem bldRTg_h54 (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData)
    (hnc : 0 < nc) (hη : 0 < η) :
    (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))).ex 54 = (bldRPpl B H U Dt).sig.N :=
  sr2lnkrtTuAsWP5d_ex54 (bldRB_G (nE := nE) (CLS := CLS) H hnc hη)

theorem bldRTg_oO_gen (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData)
    (hnc : 0 < nc) (hη : 0 < η)
    (hdn : ∀ t ∈ Dt.done0, t.1 + t.2.1 ≤ sr2lnkrtTuChAE I.B0 (I.shape nE))
    (hPHs : I.PH = Dt.cfg.phSrc) :
    Sr2lnkrtTuAsWP5bOut (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) I.numR I.numJ (bldRPpl B H U Dt) := by
  have hLy := sr2lnkrtTuAsASMLM_layout I.split I.steps (I.split.fp I.steps I.φ) I.inst (I.fam.pv I.π) (I.fam.frame I.φ) Dt.cfg
    (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) (I.shape nE) (B.csr1 H) I.ξ I.B0 0 (L.np - 1) I.nP
    U.lst U.qf I.bldBoff I.bldBpj (I.bldBER nE U.xq) U.xq Dt.a1q (I.fullQ nE).phA Dt.vofB Dt.rclB
    (done0 := Dt.done0) (pl := bldRPpl B H U Dt) rfl rfl
  exact sr2lnkrtTuAsASMLM_ties (Wc := sr2lnkreDn18WnC L nc) rfl (bldRTg_tie B H U Dt hdn hPHs)
    (bldRTg_h54 B H U Dt hnc hη) hLy.1 hLy.2

/-- **`o_O` on the real run** `Dt := bldWM_Dt B H U hnc hη tm sz F`. -/
theorem bldRTg_oO (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData)
    (hdn : ∀ t ∈ (bldWM_Dt B H U hnc hη tm sz F).done0, t.1 + t.2.1 ≤ sr2lnkrtTuChAE I.B0 (I.shape nE)) :
    Sr2lnkrtTuAsWP5bOut (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) I.numR I.numJ
      (bldRPpl B H U (bldWM_Dt B H U hnc hη tm sz F)) :=
  bldRTg_oO_gen B H U _ hnc hη hdn rfl



end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDRT i: `RA : BldMWAtI` and `RemA : BldEA2Rem`, `Pin : BldEA2Pin` on the real run (`ModSr2LayNestedKindRamTuAsASMBldRTi`)

Agent BLDRT (2nd pass), 2026-12-25. Real run `Dt := bldWM_Dt B H U hnc hη tm sz F` (any `F`; pins at `F := finishData ..`).

## TABLE
| object | status | inputs beyond the run data |
|---|---|---|

## OBSTRUCTIONS (for main)
1.
2. RESOLVED (Option B): `BldEA2Rem.hB : Tend <= Dt.Bud (= I.PB)` is `bldRTl_hB` (`BldRTl`, from the pins and `bldRE3_BCP`'s count bundle);
   the Ed call uses `cEd dEd` (`BldRTed`) so `bE >= 32 Ywide >= 64 Zb + 16`.
3. RESOLVED: `hdn` on the real run is `bldRTn_hdn` (`BldRTn`, layout arithmetic).
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
namespace APSPResearch.Modular.SharedRows
open Light
namespace Sr2lnkrtTuAsASMCase
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}

def bldRTi_RA (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData) (S0 : BldBStart I r μ' CLS nE nT)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hom : Sr2lnkxOmOK L nc om)
    (hdn : ∀ t ∈ (bldWM_Dt B H U hnc hη tm sz F).done0, t.1 + t.2.1 ≤ sr2lnkrtTuChAE I.B0 (I.shape nE))
    (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1) :
    BldMWAtI B H U (bldWM_Dt B H U hnc hη tm sz F) μ1 hm :=
  { d_Wd := bldRTf_d_Wd B H U hnc hη tm sz F S0 hset hF
    d_sig_NT := bldRTe_NT B H U hnc hη tm sz F S0
    d_sig_NP := bldRTe_NP B H U hnc hη tm sz F S0
    d_sig_NE := bldRTe_NE B H U hnc hη tm sz F S0
    d_hvT := bldRTe_hvT B H U hnc hη tm sz F hom
    d_hvP := bldRTe_hvP B H U hnc hη tm sz F hom
    d_hvE := bldRTe_hvE B H U hnc hη tm sz F hom
    m_hSp := bldRTf_m_hSp B H U hnc hη tm sz F S0
    m_NR := bldRTe_NR B H U hnc hη tm sz F S0
    r5_hmP := bldRTf_r5_hmP B H U hnc hη tm sz F hdn
    r5_hrclLt := bldRTf_r5_hrclLt B H U hnc hη tm sz F
    r4_hbv := bldRTf_r4_hbv B H U hnc hη tm sz F S0 hset hF
    o_O := bldRTg_oO B H U hnc hη tm sz F hdn }

theorem bldRTi_RemA (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData) (S0 : BldBStart I r μ' CLS nE nT)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (hdn : ∀ t ∈ (bldWM_Dt B H U hnc hη tm sz F).done0, t.1 + t.2.1 ≤ sr2lnkrtTuChAE I.B0 (I.shape nE))
    (hNth : bldWM_Nth L nc om η ≤ I.N) (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1)
    (hB : bldRTh_Tend B H U (bldWM_Dt B H U hnc hη tm sz F) μ1 hm ≤ (bldWM_Dt B H U hnc hη tm sz F).Bud) :
    BldEA2Rem B H U (bldWM_Dt B H U hnc hη tm sz F) μ1 hm :=
  bldRTh_rem B H U hnc hη tm sz F μ1 hm S0 hset hF hdn hNth hB

theorem bldRTi_Pin (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F0 : Sr2lnkrtTuAsASMBldBData) (T0 : ℕ) :
    BldEA2Pin B H U (bldWM_Dt B H U hnc hη tm sz (finishData B H U hnc hη tm sz F0 T0)) :=
  bldRTh_pin B H U hnc hη tm sz F0 T0

end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDFIN2 r: the top assembly `Fin2TopIn -> BldFinalResMY'` (`ModSr2LayNestedKindRamTuAsASMBldFin2r`)

| name | content |
|---|---|
| `Fin2TopRes` | the 11 fields of `BldFinalResAtMY'` NOT produced here (verbatim types; `Wn := Wn L nc`, `hb` a parameter := `(fin2n_Hb ..).1`): `hex` `LN` `hnb` `Rg` `mu` (= `X.mu`) `des` `IB` `HL` `hexB` `RgB` `XB` |
| `Fin2TopIn` | per real run (`tm := finishTm U nw nn`, `sz := fin2_seed .. sz0 .. WmW`, `T0 := fin2k_T0 .. nb`, `F := finishData ..`): `WmW <= TbW + 2 PkX`, `nb <= Zb`, `mL <= Zb` (`hmL`; `fin2t_hmL`), `hdn`, `hB` (BLDRT), `RR1`, `Fin2TopRes` |
| `fin2r_At` | the `Fin2TopIn` data -> `BldFinalResAtMY'` (`RE` = `fin2q_REP`, `ht` = `fin2k_ht`, `RA RemA Pin` = `bldRTi_*`, `hd0 hdIB'` = `finishData_ok`, `X.hb tt` = `fin2n_Hb`, `htmT htmD hwb* hnb*` = `rfl`) |
| `fin2r_top`, `fin2r_final` | `(forall real run, Fin2TopIn) -> BldFinalResMY'` and `-> Sr2lnkraTuHom` |
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 32000000
set_option maxRecDepth 20000
namespace APSPResearch.Modular.SharedRows
open Light
namespace Sr2lnkrtTuAsASMCase
open Sr2lnkrtTuAsBldA
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}
  {D : Sr2lnkrtTuAsASMDesign} {Ne' : ℕ}

/-- The residual fields of `BldFinalResAtMY'` (all except `ht RA RemA Pin RE`, the `rfl` ties `htmT htmD hwbE hnbE hwbB hnbB` (`tm := finishTm`, `Wn := Wn L nc`), `hd0 hdIB'` (`finishData_ok`), `X.hb tt` (`fin2n_Hb`)). -/
structure Fin2TopRes (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (S0 : BldBStart I r μ' CLS nE nT) (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (nb : ℕ) (hb : BldNXHb I nE CLS U Dt) : Type where
  hex : ∀ i < 64, ((sr2lnkrtTuAsTP13Ex0 (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1)) i : ℕ) : ℤ) ≤ I.lim.word
  LN : BldR1SLn I nE CLS U Dt
  hnb : LN.nb = nb
  Rg : BldRP2GRes (sr2lnkrtTuAsWP1pB I.hT) B H U Tl Dt hnc hη
  mu : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), Sr2lnkrtTuAsASMBldKDMu (I.lim.word) (I.lim.space) (I.Zfront) (Tl.Ds) (I.lim) (I.P) (I.dp) (sr2lnkrtTuAsWP1pB I.hT) (I.PB) (I.RPGBnd) (I.B0) (sr2lnkrtTuChAE (I.B0) ((I.shape nE))) ((I.shape nE)) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) ((I.split.nFam I.steps)) ((I.split.nBlk I.steps)) ((I.geo.PV I.steps)) (I.PA) (((I.numJ) / (I.nP)) + 1) 2 (I.PA) (I.EDG) (I.POOL) ((I.fullQ nE)).numR (I.numJ) (I.nP) (sr2lnkrtTuAsTP13Ex0 (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1))) (U.tau) (Dt.Q0d) (I.hT) μ1 (Dt.Tfr) (A.sp I.nl) (Dt.Λ) (Dt.ks) (Dt.dg) (Dt.Dm) (sr2lnksEnt L (sr2lnkpN L nc) nc η I.N I.es) I.geo I.split (sr2lnkreFT L nc) (sr2lnkreFA L nc) (fun qf hv => bldRK_CD B H S0 U hnc hη μ1 hm qf hv rfl rfl rfl) (sr2lnkrtTuAsTP10_ChAE_le I.B0 (I.shape nE)) (fun i => rqVf U (i / (I.shape nE).nW)) (fun i => rqJf U (i / (I.shape nE).nW)) (fun i => rqA1 U (i / (I.shape nE).nW)) hb.R.Rc.toRc (Wn L nc)
  des : BldRKDes L nc Dt.Λ (A.sp I.nl).fx
  IB : Sr2lnkrtTuAsASMBldIIb I.lim I.P I.dp I.PB I.RPGBnd I.B0 I.liveEnd (I.shape nE) (sr2lnkrtTuAsWP1pIB I.hT)
    (I.fullQ nE).ibA (sr2lnkrtTuChACR I.B0 (I.shape nE)) (I.fullQ nE).nlA nT Dt.Q0d.cr (bldRL_nl (I.roG nE CLS) U.tau (I.shape nE) Dt.Q0d) Dt.doneIB (I.fullU nE).FiIB
  HL : BldR1SHl I μ' nE CLS Dt
  hexB : ∀ i < 64, ((sr2lnkrtTuAsTP13ExB (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1)) (sr2lnkrtTuChAE I.B0 (I.shape nE)) i : ℕ) : ℤ) ≤ I.lim.word
  RgB : BldLOCGRes (bldLOCMs I μ' nE (I.roG nE CLS) (bldR1S_lam (hk := hk) (hL := hL) (om := om) (η := η) I nE CLS) (bldRL_nl (I.roG nE CLS) U.tau (I.shape nE) Dt.Q0d)) (bldLOC_hMf B (I.roG nE CLS) (bldR1S_lam (hk := hk) (hL := hL) (om := om) (η := η) I nE CLS) (bldRL_nl (I.roG nE CLS) U.tau (I.shape nE) Dt.Q0d)) (sr2lnkrtTuAsWP1pB I.hT) B H U Tl Dt hnc hη
  XB : BldLOCKDXRes' (bldLOCMs I μ' nE (I.roG nE CLS) (bldR1S_lam (hk := hk) (hL := hL) (om := om) (η := η) I nE CLS) (bldRL_nl (I.roG nE CLS) U.tau (I.shape nE) Dt.Q0d)) (bldLOC_hMf B (I.roG nE CLS) (bldR1S_lam (hk := hk) (hL := hL) (om := om) (η := η) I nE CLS) (bldRL_nl (I.roG nE CLS) U.tau (I.shape nE) Dt.Q0d)) (sr2lnkrtTuAsWP1pB I.hT) B H U S0 Tl Dt hnc hη (Wn L nc) hb

variable (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hnc : 0 < nc) (hη : 0 < η) (Ce : ℝ) (Ke Ne : ℕ)
  {J : Sr2lnkrtTuAsASMCase (planB (QE := QE) (m := m) (η := η) hset hF hnc hη Ce Ke Ne)}

/-- **The real run's `BldFinalResAtMY'`** from the residual (`RE ht RA RemA Pin htmT htmD` produced). -/
def fin2r_At (B : J.Loaded r μ' CLS nE nT) (H : J.Ok) (S0 : BldBStart J r μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (hom : Sr2lnkxOmOK L nc om) (hNth : bldWM_Nth L nc om η ≤ J.N)
    (sz0 : sr2lnkrtTuAsWP6cSz) (F0' : Sr2lnkrtTuAsASMBldBData) (WmW nb : ℕ) :
    let U := S0.U
    let tm := finishTm U (finishNw (J.shape nE)) (finishNn (J.shape nE))
    let sz := fin2_seed (hk := hk) (hL := hL) (om := om) J sz0 nE CLS WmW
    let F0 := fin2_F0 B H U hnc hη tm sz F0' S0
    let R := fin2_maskR B H U hnc hη tm sz F0 S0
    let sz' := finishSize U (bldWM_Dt B H U hnc hη tm sz F0) sz R
    let T0 := fin2k_T0 (hk := hk) (hL := hL) (om := om) B H U hnc hη tm sz' F0 nb
    let F := finishData B H U hnc hη tm sz' F0 T0
    let Dt := bldWM_Dt B H U hnc hη tm sz' F
    WmW ≤ sr2lnkreTbW L nc om + 2 * sr2lnkrfdPkX L nc η J.N → nb ≤ fin2m_Zb J →
    Dt.mL ≤ fin2m_Zb J →
    (∀ t ∈ Dt.done0, t.1 + t.2.1 ≤ sr2lnkrtTuChAE J.B0 (J.shape nE)) →
    (∀ (μ1 : ℕ → ℤ) (hm : J.RPGMfr μ' μ1), bldRTh_Tend B H U Dt μ1 hm ≤ Dt.Bud) →
    Fin2TopRes B H U S0 Tl Dt hnc hη tm nb (fin2n_Hb B H U hnc hη tm sz F0 S0 T0).1 →
    BldFinalResAtMY' B H U S0 Tl Dt hnc hη tm nb (fin2k_TBrI (hk := hk) (hL := hL) (om := om) J nE CLS Dt.Q0d) :=
  fun hWmW hnb hgap hdn hB X =>
  { hex := X.hex, LN := X.LN, hnb := X.hnb, Rg := X.Rg, Wn := Wn L nc, X := ⟨(fin2n_Hb B H S0.U hnc hη _ _ _ S0 _).1, X.mu⟩, des := X.des, tt := (fin2n_Hb B H S0.U hnc hη _ _ _ S0 _).2, hwbE := rfl, hnbE := rfl,
    hd0 := (finishData_ok B H S0.U hnc hη _ _ _ _ Tl).1, hdIB' := (finishData_ok B H S0.U hnc hη _ _ _ _ Tl).2.1,
    IB := X.IB, HL := X.HL, hexB := X.hexB, RgB := X.RgB, XB := X.XB, hwbB := rfl, hnbB := rfl,
    htmT := fun _ _ _ => rfl, htmD := rfl,
    ht := fin2k_ht (hk := hk) (hL := hL) (om := om) B H S0.U hnc hη _ _ _ nb,
    RA := fun μ1 hm => bldRTi_RA B H S0.U hnc hη _ _ _ S0 hset hF hom hdn μ1 hm,
    RemA := fun μ1 hm => bldRTi_RemA B H S0.U hnc hη _ _ _ S0 hset hF hdn hNth μ1 hm (hB μ1 hm),
    Pin := bldRTi_Pin B H S0.U hnc hη _ _ _ _,
    RE := fin2q_REP hset hF hnc hη Ce Ke Ne B H S0.U Tl _ sz0 F0' S0 WmW nb rfl rfl hWmW hnb hgap }

/-- The per-run residual (a `Prop`): what remains for `BldFinalResMY'` at one real run. -/
def Fin2TopIn (B : J.Loaded r μ' CLS nE nT) (H : J.Ok) (S0 : BldBStart J r μ' CLS nE nT) : Prop :=
  ∃ (sz0 : sr2lnkrtTuAsWP6cSz) (F0' : Sr2lnkrtTuAsASMBldBData) (WmW nb : ℕ),
      let U := S0.U
      let tm := finishTm U (finishNw (J.shape nE)) (finishNn (J.shape nE))
      let sz := fin2_seed (hk := hk) (hL := hL) (om := om) J sz0 nE CLS WmW
      let F0 := fin2_F0 B H U hnc hη tm sz F0' S0
      let R := fin2_maskR B H U hnc hη tm sz F0 S0
      let sz' := finishSize U (bldWM_Dt B H U hnc hη tm sz F0) sz R
      let T0 := fin2k_T0 (hk := hk) (hL := hL) (om := om) B H U hnc hη tm sz' F0 nb
      let F := finishData B H U hnc hη tm sz' F0 T0
      let Dt := bldWM_Dt B H U hnc hη tm sz' F
      WmW ≤ sr2lnkreTbW L nc om + 2 * sr2lnkrfdPkX L nc η J.N ∧ nb ≤ fin2m_Zb J ∧
      Dt.mL ≤ fin2m_Zb J ∧
      (∀ t ∈ Dt.done0, t.1 + t.2.1 ≤ sr2lnkrtTuChAE J.B0 (J.shape nE)) ∧
      (∀ (μ1 : ℕ → ℤ) (hm : J.RPGMfr μ' μ1), bldRTh_Tend B H U Dt μ1 hm ≤ Dt.Bud) ∧
      Nonempty (Sr2lnkrtTuAsASMCase.BldR1SMWResNF (I := J) (J.roG nE CLS)
        (bldR1S_lam (hk := hk) (hL := hL) (om := om) (η := η) J nE CLS) (bldRL_nl (J.roG nE CLS) U.tau (J.shape nE) Dt.Q0d)
        (fin2k_TBrI (hk := hk) (hL := hL) (om := om) J nE CLS Dt.Q0d) B H U (tlC L nc om Ne) Dt hnc hη) ∧
      Nonempty (Fin2TopRes B H U S0 (tlC L nc om Ne) Dt hnc hη tm nb (fin2n_Hb B H U hnc hη tm sz F0 S0 T0).1)

end
end Sr2lnkrtTuAsASMCase

namespace Sr2lnkrtTuAsBldA
open Sr2lnkrtTuAsASMCase

/-- The hypothesis of `fin2r_top`: `BldFinalResMY'`'s binders, conclusion `Fin2TopIn`. -/
def Fin2TopAll : Prop :=
  ∀ {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) {m : ℕ} (_har : Sr2Arity S m) (hF : Sr2StepFBound S)
    (_hlam : Sr2LamImpl S L m) (_hbd : Sr2DomBd S) (nc : ℕ) (hnc : 0 < nc)
    (om : Sr2lnkxOm L nc) (_hom : Sr2lnkxOmOK L nc om)
    (QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om))
    (η : ℚ) (hη : 0 < η) (_he : η ≤ sr2lnkEmax L) (Ce : ℝ) (Ke Ne : ℕ),
    max (bldWM_Nth L nc om η) (bldRZ_NthKe L nc om η) ≤ Ne → 2 ≤ Ke →
    0 ≤ Ce → (∀ N es, Ne ≤ N → S.dom (es.map (srExchRate N)) →
      (QE.T η N es : ℝ) ≤ sr2lcPow Ce Ke N (sr2lnkraE S L η N es)) →
    ∀ (I : Sr2lnkrtTuAsASMCase (planB (QE := QE) (m := m) (η := η) hset hF hnc hη Ce Ke Ne)) (H : I.Ok)
      (r : ℤ) (μ' : ℕ → ℤ) (CLS nE nT : ℕ) (B : I.Loaded r μ' CLS nE nT)
      (S0 : BldBStart I r μ' CLS nE nT) (TF : BldBTailFacts I (tlC L nc om Ne) r μ' CLS nE nT), 0 < nE →
      Fin2TopIn (hk := hk) (hL := hL) (om := om) hset hF hnc hη Ce Ke Ne B H S0

theorem fin2r_top : Fin2TopAll → BldFinalResMY' := by
  intro R S L hk hL hset m har hF hlam hbd nc hnc om hom QE η hη he Ce Ke Ne hNth hKe hCe hTed
    I H r μ' CLS nE nT B S0 TF hpos
  obtain ⟨sz0, F0', WmW, nb, hWmW, hnb, hgap, hdn, hB, ⟨RR⟩, ⟨X⟩⟩ :=
    R hk hL hset har hF hlam hbd nc hnc om hom QE η hη he Ce Ke Ne hNth hKe hCe hTed I H r μ' CLS nE nT B S0 TF hpos
  exact ⟨nb, _, _, _, _, RR, ⟨fin2r_At hset hF hnc hη Ce Ke Ne B H S0 _ hom
    ((le_max_left _ _).trans (hNth.trans ((Neu_ge L nc om Ne).trans (neu_le hset hF hnc hη Ce Ke Ne I H)))) sz0 F0' WmW nb hWmW hnb hgap hdn hB X⟩⟩

theorem fin2r_final : Fin2TopAll → Sr2lnkraTuHom := fun R => sr2_final_positiveMY' (fin2r_top R)


end Sr2lnkrtTuAsBldA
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
# BLDFIN2 s: `Rg : BldRP2GRes` and `RgB : BldLOCGRes` on the real run (`ModSr2LayNestedKindRamTuAsASMBldFin2s`)

| name | content |
|---|---|
| `fin2s_b2`, `fin2s_tfr_hdr` | `TP14b2` and the `RPGMuR.hT` left side do not depend on the headers (only `h.nT`): so the `ExB` time equals the `Ex0` time `fin2_Tfr` |
| `fin2s_Rg` | `Rg` at `Dt := bldWM_Dt .. (finishData ..)`: per `μ1 ∈ RPGMfr`, `CA` = `bldLOC_CA` (`bldLOC_Mf_rpg`; ties `bldRD_hΛ/hdgT/hDm`, `bldRB_hksT` (`ks := geo.ks`)), `hprov` = `bldRM_hprov`, `hT` = `fin2_Tfr_eq` |
| `fin2s_RgB` | `RgB` (saved class `bldLOCMs`, `ExB`): `CA` = `bldLOC_CA` (`bldLOC_hMf`), `hprov` = `bldRM_hprov`, `hT` = `fin2s_tfr_hdr` + `fin2_Tfr_eq` |
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 32000000
set_option maxRecDepth 20000
namespace APSPResearch.Modular.SharedRows
open Light

theorem fin2s_b2 (PB B0 hb : ℕ) (z : Sr2lnkrtTuSz) (h0 h0' : Sr2lnkrtTuHv) (Q : Sr2lnkrtTuAsTLFDat) :
    sr2lnkrtTuAsTP14b2 PB B0 z h0 hb Q = sr2lnkrtTuAsTP14b2 PB B0 z h0' hb Q := by
  simp [sr2lnkrtTuAsTP14b2, sr2lnkrtTuAsTP10lens, sr2lnkrtTuAsTP14Lp1, sr2lnkrtTuAsTP10L1, sr2lnkrtTuAsTP10z0, sr2lnkrtTuAsTLFL,
    sr2lnkrtTuAsTLFsId, sr2lnkrtTuAsTLFsOnes, sr2lnkrtTuAsTLFsCol, sr2lnkrtTuAsTLFsCd, sr2lnkrtTuAsTLFsSix,
    sr2lnkrtTuAsTLFsPk, sr2lnkrtTuAsTLFsDwe, sr2lnkrtTuAsTLFsWb, sr2lnkrtTuAsTLFsNb, sr2lnkrtTuAsTLFsMkx, sr2lnkrtTuAsTLFsMkt,
    sr2lake3sStArgs, sr2lnkrtTuHvL_len]

/-- The `RPGMuR.hT` left side does not depend on the two headers (beyond `h.nT`). -/
theorem fin2s_tfr_hdr (PB B0 hb EDGE : ℕ) (z : Sr2lnkrtTuSz) (h0 h h0' h' : Sr2lnkrtTuHv) (Q : Sr2lnkrtTuAsTLFDat)
    (hnT : h.nT = h'.nT) :
    (sr2lake3sStArgs (sr2lnkrtTuLayREP B0 z) z.nE B0 PB [EDGE]).length + 2 + sr2lnkrtTuQrT z.nE +
        sr2lnkrtTuAsTLT PB (sr2lnkrtTuAsTDPCost (sr2lnkrtTuAsTP11fl (sr2lnkrtTuAsTP14b2 PB B0 z h0 hb Q)) +
          sr2lnkrtTuAsTLT PB 2 (sr2lnkrtTuAsTP14Lp2 B0 z h hb Q)) (sr2lnkrtTuAsTP14Lp1 B0 z h0 hb Q) =
    (sr2lake3sStArgs (sr2lnkrtTuLayREP B0 z) z.nE B0 PB [EDGE]).length + 2 + sr2lnkrtTuQrT z.nE +
        sr2lnkrtTuAsTLT PB (sr2lnkrtTuAsTDPCost (sr2lnkrtTuAsTP11fl (sr2lnkrtTuAsTP14b2 PB B0 z h0' hb Q)) +
          sr2lnkrtTuAsTLT PB 2 (sr2lnkrtTuAsTP14Lp2 B0 z h' hb Q)) (sr2lnkrtTuAsTP14Lp1 B0 z h0' hb Q) := by
  rw [sr2lnkrtTuAsTP11_time, sr2lnkrtTuAsTP11_time, aud_tlt_eq_chact, aud_tlt_eq_chact,
    aud_front14 PB B0 hb z h0 h h Q rfl, aud_front14 PB B0 hb z h0' h' h Q hnT.symm, fin2s_b2 PB B0 hb z h0 h0' Q]


namespace Sr2lnkrtTuAsASMCase
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}
  {D : Sr2lnkrtTuAsASMDesign} {Ne' : ℕ}

def fin2s_Rg (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz)
    (F0' : Sr2lnkrtTuAsASMBldBData) (T0 : ℕ) (S0 : BldBStart I r μ' CLS nE nT) :
    let F0 := fin2_F0 B H U hnc hη tm sz F0' S0
    let R := fin2_maskR B H U hnc hη tm sz F0 S0
    let sz' := finishSize U (bldWM_Dt B H U hnc hη tm sz F0) sz R
    let F := finishData B H U hnc hη tm sz' F0 T0
    let Dt := bldWM_Dt B H U hnc hη tm sz' F
    BldRP2GRes (sr2lnkrtTuAsWP1pB I.hT) B H U Tl Dt hnc hη := by
  intro F0 R sz' F Dt
  exact { mu := fun μ1 hm =>
      { CA := bldLOC_CA B H Dt (bldRD_hΛ B H U hnc hη tm sz' F) (bldRB_hksT B H)
          (fun i _ => bldRD_hdgT B H U hnc hη tm sz' F i) (fun i _ => bldRD_hDm B H U hnc hη tm sz' F i) μ1 hm (bldLOC_Mf_rpg nE)
        hprov := bldRM_hprov _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        hT := le_of_eq (fin2_Tfr_eq B H U hnc hη tm sz F0' T0 S0).symm } }

def fin2s_RgB (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz)
    (F0' : Sr2lnkrtTuAsASMBldBData) (T0 : ℕ) (S0 : BldBStart I r μ' CLS nE nT) :
    let F0 := fin2_F0 B H U hnc hη tm sz F0' S0
    let R := fin2_maskR B H U hnc hη tm sz F0 S0
    let sz' := finishSize U (bldWM_Dt B H U hnc hη tm sz F0) sz R
    let F := finishData B H U hnc hη tm sz' F0 T0
    let Dt := bldWM_Dt B H U hnc hη tm sz' F
    BldLOCGRes (bldLOCMs I μ' nE (I.roG nE CLS) (bldR1S_lam (hk := hk) (hL := hL) (om := om) (η := η) I nE CLS) (bldRL_nl (I.roG nE CLS) U.tau (I.shape nE) Dt.Q0d)) (bldLOC_hMf B (I.roG nE CLS) (bldR1S_lam (hk := hk) (hL := hL) (om := om) (η := η) I nE CLS) (bldRL_nl (I.roG nE CLS) U.tau (I.shape nE) Dt.Q0d)) (sr2lnkrtTuAsWP1pB I.hT) B H U Tl Dt hnc hη := by
  intro F0 R sz' F Dt
  exact { mu := fun μ1 hm =>
      { CA := bldLOC_CA B H Dt (bldRD_hΛ B H U hnc hη tm sz' F) (bldRB_hksT B H)
          (fun i _ => bldRD_hdgT B H U hnc hη tm sz' F i) (fun i _ => bldRD_hDm B H U hnc hη tm sz' F i) μ1 hm
          (bldLOC_hMf B _ _ _)
        hprov := bldRM_hprov _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        hT := le_trans (le_of_eq (fin2s_tfr_hdr _ _ _ _ _ _ _ _ _ _ rfl))
          (le_of_eq (fin2_Tfr_eq B H U hnc hη tm sz F0' T0 S0).symm) } }


end
end Sr2lnkrtTuAsASMCase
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
# BLDRT Option B: the back-end band and `hB` (`ModSr2LayNestedKindRamTuAsASMBldRTl`)

`bE := Bnd cEd dEd ps` with `cEd = QE.c0 η + 32`, `dEd = max (QE.d0 η) (5 (KY + 3 TSK) + SY + 2)`
(`ModSr2LayNestedKindRamTuAsASMBldRTed`). The Ed package is called at `EDG = PB - bE` with these
constants (its contract holds for all `c >= c0`, `d >= d0`), so the band `[EDG, PB)` has length `bE`.
-/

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
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}
  {D : Sr2lnkrtTuAsASMDesign} {Ne' : ℕ}

theorem bldRTl_sum_ge (H : I.Ok) : 2 ≤ sr2lkrwSum I.ps := by
  have hN : 1 ≤ I.N := H.hNall.2.2.2
  show 2 ≤ sr2lkrwSum (sr2lkrwPs I.N I.numR I.numI I.numJ I.w)
  unfold sr2lkrwSum
  simp only [sr2lkrwPs, List.getD_cons_zero]
  omega

theorem bldRTl_Ywide_le (H : I.Ok) :
    I.Ywide ≤ sr2lkrwSum I.ps ^ sr2lnkrtTuAsASMEdD L nc om QE.d0 η := by
  have hS := bldRTl_sum_ge H
  have hY : I.Ywide ≤ 2 ^ (sr2lnkrtTuAsWP4eSY L nc η + 2) *
      sr2lkrwSum I.ps ^ (5 * (sr2lnkrtTuAsWP4eKY L nc η + 3 * sr2lnkrtTuAsTSK L nc om η)) :=
    sr2lnkrtTuAsWP4_pb_le_S _ _ I.N I.numR I.numI I.numJ I.w
  have h2 : 2 ^ (sr2lnkrtTuAsWP4eSY L nc η + 2) ≤ sr2lkrwSum I.ps ^ (sr2lnkrtTuAsWP4eSY L nc η + 2) :=
    Nat.pow_le_pow_left hS _
  have h3 : sr2lkrwSum I.ps ^ (sr2lnkrtTuAsWP4eSY L nc η + 2) *
      sr2lkrwSum I.ps ^ (5 * (sr2lnkrtTuAsWP4eKY L nc η + 3 * sr2lnkrtTuAsTSK L nc om η)) ≤
      sr2lkrwSum I.ps ^ sr2lnkrtTuAsASMEdD L nc om QE.d0 η := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by
      have := sr2lnkrtTuAsASMEdD_wide L nc om QE.d0 η
      omega)
  exact hY.trans ((Nat.mul_le_mul_right _ h2).trans h3)

/-- **The band inequality** `64 Zb + 16 <= bE` on `I.Ok`. -/
theorem bldRTl_bE (H : I.Ok) (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hη : 0 < η) :
    64 * I.Zb + 16 ≤ I.bE := by
  have h4 : 4 * I.Zb ≤ I.Ywide :=
    (show 4 * I.Zb ≤ I.Ztail from le_max_right _ _).trans (I.tail_le (H.hZb hset hF hη))
  have hY := bldRTl_Ywide_le H
  have hS := bldRTl_sum_ge H
  have hP : 1 ≤ sr2lkrwSum I.ps ^ sr2lnkrtTuAsASMEdD L nc om QE.d0 η := Nat.one_le_pow _ _ (by omega)
  have hc := sr2lnkrtTuAsASMEdC_32 QE.c0 η
  show 64 * I.Zb + 16 ≤ sr2lnkrtTuAsASMEdC QE.c0 η * sr2lkrwSum I.ps ^ sr2lnkrtTuAsASMEdD L nc om QE.d0 η
  calc 64 * I.Zb + 16 ≤ 32 * sr2lkrwSum I.ps ^ sr2lnkrtTuAsASMEdD L nc om QE.d0 η := by omega
    _ ≤ _ := Nat.mul_le_mul_right _ hc

/-- **`hB` on the real run** (`Tend <= Dt.Bud = PB`), from the pins `P` and the count bundle `BC`. -/
theorem bldRTl_hB (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData)
    (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1) (S0 : BldBStart I r μ' CLS nE nT)
    (P : BldREPin B H U Tl (bldWM_Dt B H U hnc hη tm sz F) hnc hη)
    (BC : Sr2lnkrtTuAsTP15BeCount (bldWM_Dt B H U hnc hη tm sz F).nU (bldWM_Dt B H U hnc hη tm sz F).mE
      (bldWM_Dt B H U hnc hη tm sz F).nSE (bldWM_Dt B H U hnc hη tm sz F).nE2 (bldWM_Dt B H U hnc hη tm sz F).mL
      (bldWM_Dt B H U hnc hη tm sz F).nSL (bldWM_Dt B H U hnc hη tm sz F).nI (bldWM_Dt B H U hnc hη tm sz F).nT2
      ((bldWM_Dt B H U hnc hη tm sz F).Zc * (bldWM_Dt B H U hnc hη tm sz F).Y1) (bldWM_Dt B H U hnc hη tm sz F).Q0
      (bldWM_Dt B H U hnc hη tm sz F).cR (bldWM_Dt B H U hnc hη tm sz F).cJ) :
    bldRTh_Tend B H U (bldWM_Dt B H U hnc hη tm sz F) μ1 hm ≤ (bldWM_Dt B H U hnc hη tm sz F).Bud :=
  bldRTk_hB B H U Tl hnc hη tm sz F μ1 hm S0 P BC (bldRTl_bE H hset hF hη)


end
end Sr2lnkrtTuAsASMCase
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
# BLDRT (a): the `done0` end bound on the real run (`ModSr2LayNestedKindRamTuAsASMBldRTn`)

No run fact is used: all addresses are the bump layout `sr2lnkrtTuLay*` / `sr2lnkrtTuChA*` of `(B0, z)`.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
namespace APSPResearch.Modular.SharedRows
open Light

theorem bldRTn_TLFL (B0 : ℕ) (z : Sr2lnkrtTuSz) (P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR : ℕ)
    (ex : ℕ → ℕ) (hb : ℕ) (Q : Sr2lnkrtTuAsTLFDat) (qf : ℕ → ℕ) :
    ∀ s ∈ sr2lnkrtTuAsTLFL B0 z
      (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q qf,
      s.A + s.n ≤ sr2lnkrtTuChAE B0 z := by
  simp only [sr2lnkrtTuAsTLFL, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  simp only [sr2lnkrtTuAsTLFsId, sr2lnkrtTuAsTLFsOnes, sr2lnkrtTuAsTLFsCol, sr2lnkrtTuAsTLFsCd,
    sr2lnkrtTuAsTLFsSix, sr2lnkrtTuAsTLFsPk, sr2lnkrtTuAsTLFsDwe, sr2lnkrtTuAsTLFsWb, sr2lnkrtTuAsTLFsNb,
    sr2lnkrtTuAsTLFsMkx, sr2lnkrtTuAsTLFsMkt, sr2lnkrtTuAsGXHx, sr2lnkrtTuLayHv,
    sr2lnkrtTuChAE, sr2lnkrtTuChAID, sr2lnkrtTuChACR, sr2lnkrtTuChACN, sr2lnkrtTuChACJ, sr2lnkrtTuChAONES,
    sr2lnkrtTuLayEnd, sr2lnkrtTuLayJOF, sr2lnkrtTuLayINV, sr2lnkrtTuLayVOF, sr2lnkrtTuLayRCL, sr2lnkrtTuLayMKX,
    sr2lnkrtTuLayMKT, sr2lnkrtTuLayNB, sr2lnkrtTuLayWB, sr2lnkrtTuLayDWE, sr2lnkrtTuLayCk1, sr2lnkrtTuLayCd,
    sr2lnkrtTuLayCl, sr2lnkrtTuLayCb, sr2lnkrtTuLayCk, sr2lnkrtTuLayCx, sr2lnkrtTuLayREP, sr2lnkrtTuLayOJ,
    sr2lnkrtTuLayON, sr2lnkrtTuLayOW, sr2lnkrtTuLayH]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Every table of the R1-level `done` list ends below `ChAE`. -/
theorem bldRTn_done (B0 : ℕ) (z : Sr2lnkrtTuSz) (P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR : ℕ)
    (ex : ℕ → ℕ) (hb : ℕ) (Q : Sr2lnkrtTuAsTLFDat) (qf : ℕ → ℕ) (off pj : ℕ → ℕ)
    (rclv vofv : ℕ → ℕ → ℕ → ℕ) (inv0 : ℕ → ℕ) (jofv : ℕ → ℕ → ℕ) :
    ∀ x ∈ bldRM_done B0 z
      (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q qf
      off pj rclv vofv inv0 jofv,
      x.1 + x.2.1 ≤ sr2lnkrtTuChAE B0 z := by
  intro x hx
  simp only [bldRM_done, sr2lnkrtTuAsASMBldI_done0, List.mem_append, List.mem_map,
    List.mem_singleton] at hx
  rcases hx with (⟨s, hs, rfl⟩ | rfl) | hx
  · exact bldRTn_TLFL B0 z P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex hb Q qf s hs
  · simp only [sr2lnkrtTuChAE, sr2lnkrtTuChAID, sr2lnkrtTuChACR, sr2lnkrtTuChACN, sr2lnkrtTuChACJ, sr2lnkrtTuChAONES,
    sr2lnkrtTuLayEnd, sr2lnkrtTuLayJOF, sr2lnkrtTuLayINV, sr2lnkrtTuLayVOF, sr2lnkrtTuLayRCL, sr2lnkrtTuLayMKX,
    sr2lnkrtTuLayMKT, sr2lnkrtTuLayNB, sr2lnkrtTuLayWB, sr2lnkrtTuLayDWE, sr2lnkrtTuLayCk1, sr2lnkrtTuLayCd,
    sr2lnkrtTuLayCl, sr2lnkrtTuLayCb, sr2lnkrtTuLayCk, sr2lnkrtTuLayCx, sr2lnkrtTuLayREP, sr2lnkrtTuLayOJ,
    sr2lnkrtTuLayON, sr2lnkrtTuLayOW, sr2lnkrtTuLayH]
    omega
  · simp only [sr2lnkrtTuAsASMS2B4Tabs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp only [sr2lnkrtTuChAE, sr2lnkrtTuChAID, sr2lnkrtTuChACR, sr2lnkrtTuChACN, sr2lnkrtTuChACJ, sr2lnkrtTuChAONES,
    sr2lnkrtTuLayEnd, sr2lnkrtTuLayJOF, sr2lnkrtTuLayINV, sr2lnkrtTuLayVOF, sr2lnkrtTuLayRCL, sr2lnkrtTuLayMKX,
    sr2lnkrtTuLayMKT, sr2lnkrtTuLayNB, sr2lnkrtTuLayWB, sr2lnkrtTuLayDWE, sr2lnkrtTuLayCk1, sr2lnkrtTuLayCd,
    sr2lnkrtTuLayCl, sr2lnkrtTuLayCb, sr2lnkrtTuLayCk, sr2lnkrtTuLayCx, sr2lnkrtTuLayREP, sr2lnkrtTuLayOJ,
    sr2lnkrtTuLayON, sr2lnkrtTuLayOW, sr2lnkrtTuLayH] <;> omega

namespace Sr2lnkrtTuAsASMCase
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}

/-- The primed `done0` list ends below `ChAE` (any `Dt`). -/
theorem bldRTn_roDoneP (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Dt : Sr2lnkrtTuAsASMBldBData) :
    ∀ t ∈ I.roDoneP B H U Dt, t.1 + t.2.1 ≤ sr2lnkrtTuChAE I.B0 (I.shape nE) := by
  intro t ht
  unfold roDoneP at ht
  rcases List.mem_append.mp ht with h0 | hN
  · exact bldRTn_done I.B0 (I.shape nE) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t h0
  · exact (bldMW_N_bd B H U Dt t hN).2

/-- **`hdn` on the real run** (`Dt := bldWM_Dt .. (finishData ..)`, as in `Fin2TopIn`). -/
theorem bldRTn_hdn (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (hnc : 0 < nc) (hη : 0 < η) (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz)
    (F0 : Sr2lnkrtTuAsASMBldBData) (T0 : ℕ) :
    ∀ t ∈ (bldWM_Dt B H U hnc hη tm sz (finishData B H U hnc hη tm sz F0 T0)).done0,
      t.1 + t.2.1 ≤ sr2lnkrtTuChAE I.B0 (I.shape nE) :=
  bldRTn_roDoneP B H U _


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
# BLDRT (b): the `Sr2lnkrtTuSzTightD` bundle at the edge-L envelope (`ModSr2LayNestedKindRamTuAsASMBldRTm`)

| name | statement | status |
|---|---|---|

Use: the back-end L list has `mL = Σ_{entries} |L(v', j)| <= Σ_{x ∈ edges} |L x| <= nTag * (numR * capB)`
(`sr2lnkw_edges_le` with `sr2lnkw_keycls`), the same envelope as the edge count, with the same exponent
margin `a + r + b <= E` (`e4` of `sr2lnkrtTuAsSZI_tightD_of_atoms`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Inst
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  (hset : Sr2StepSetup S L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) (hnc : 0 < nc) {η : ℚ} (hη : 0 < η) (hηm : η ≤ sr2lnkEmax L) {N : ℕ}
  (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N) {es : List ℕ}
  {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
  {csr : SrListCsr inst μ} {lim : Light.Limits} {π : Fin numJ → Fin nP} {POOL SLOTS BASE : ℕ}
  (hpre : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE)
  (rd : Sr2lcRd numI w)
  (φ : Fin (sr2lnkdNd L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es) →
    Fin (sr2lnkdRadOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es))
  (hom : Sr2lnkxOmOK L nc om)

include hk hL hset om hnc hη hηm hN hpre hom


set_option maxHeartbeats 16000000 in
/-- **`Sr2lnkrtTuSzTightD` at the edge-L envelope** (`nEd := nTag * (numR * capB)`). -/
theorem bldRTm_tightD_L {z : Sr2lnkrtTuSz}
    (hzI : z.nI = sr2lnktNI (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es))
    (hzJ : z.totJ = sr2lnkrtTuXpV (sr2lnkiLab hk hL nc om η N es inst π rd φ).cJ (fun _ => 1)
      (sr2lnkiLab hk hL nc om η N es inst π rd φ).nT)
    (hzT : z.nT = (sr2lnkiLab hk hL nc om η N es inst π rd φ).nT)
    (hzW : z.nW ≤ 3 * (sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) :
    Sr2lnkrtTuSzTightD N (sr2lnkraE S L η N es) (24 * (sr2lnkrtTuAsSZIM L nc η : ℝ) ^ 7) z numR numJ numI
      ((sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).nTag (sr2lnksT L nc η N es) *
        (numR * inst.capB))
      (csr.eOff numR) (csr.lOff (numR * numJ))
      ((sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es) * numR)
      ((sr2lnkreΓ hk hL nc om η N es).nktNPos (sr2lnksT L nc η N es)) L.nb
      (sr2lnkrtTuFiIB (sr2lnkiLab hk hL nc om η N es inst π rd φ)
        (sr2lnkiLab hk hL nc om η N es inst π rd φ).nT) inst.capA := by
  have hdom := hpre.dom
  have hη0 : 0 ≤ η := hη.le
  have hN1 : 1 ≤ N := le_trans Nat.one_le_two_pow hN
  have hcap := sr2lnkp_caps hk hL nc
  obtain ⟨parent, tt, htt, hinv⟩ := hset _ hdom
  have hC := sr2lnkrtTuAsSZH_tightC hk hL hset nc om hnc hη hηm hN hpre rd φ hom hzI hzJ
  obtain ⟨hnT1, hJ1⟩ := sr2lnkrtTuAsSZI_nat hk hL nc om hnc hη0 hN hpre rd φ hom
  set M := sr2lnkrtTuAsSZIM L nc η with hMdef
  have hM : 1 ≤ M := by unfold sr2lnkrtTuAsSZIM at hMdef; omega
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) ≤ M := by linarith
  have hHM : sr2lnkrtTuAsSZHM L nc η ≤ M := by unfold sr2lnkrtTuAsSZIM at hMdef; omega
  have hcM : ∀ c : ℝ, ∀ n : ℕ, c ≤ n → n ≤ M → c ≤ M := fun c n h1 h2 => h1.trans (by exact_mod_cast h2)
  have hHM' : ∀ c : ℝ, ∀ n : ℕ, c ≤ n → n ≤ sr2lnkrtTuAsSZHM L nc η → c ≤ M :=
    fun c n h1 h2 => hcM c n h1 (h2.trans hHM)
  have hCk : sr2lnkwCk L nc η ≤ M := hHM' _ _ (Nat.le_ceil _) (by unfold sr2lnkrtTuAsSZHM; omega)
  have hCh : sr2lnkwCg (sr2lnktsHc L) nc η ≤ M := hHM' _ _ (Nat.le_ceil _) (by unfold sr2lnkrtTuAsSZHM; omega)
  have hCo : sr2lnkwCg (sr2lnkrtTuAsSZGOr L) nc η ≤ M :=
    hHM' _ _ (Nat.le_ceil _) (by unfold sr2lnkrtTuAsSZHM; omega)
  have hCp : sr2lnkwCg (sr2lnkwPr L) nc η ≤ M :=
    hcM _ _ (Nat.le_ceil _) (by unfold sr2lnkrtTuAsSZIM at hMdef; omega)
  have aT := sr2lnkrtTuAsSZH_ofle hN1 (sr2lnkw_nTag_bound hk hL hcap hnc hη0 hN om hdom) hCk hM0
  have aI := sr2lnkrtTuAsSZH_ofle hN1 (sr2lnkrtTuAsSZG_nInd_bound hk hL hcap hnc hη0 hN om hdom) hCh hM0
  have aOM := sr2lnkrtTuAsSZH_ofle hN1 (sr2lnkrtTuAsSZG_OM_bound hk hL hnc hη0 hN hdom) hCo hM0
  have aPA := sr2lnkrtTuAsSZH_ofle hN1 (sr2lnkw_PA_bound hk hL hcap hnc hη0 hN om hdom) hCp hM0
  obtain ⟨-, -, -, -, -, -, hS0, hSz⟩ := hpre.pool
  have hs0 : (0 : ℚ) ≤ S.w (es.map (srExchRate N)) - (S.st (es.map (srExchRate N))).G + η := by
    have := hinv.G_lt; linarith
  have aSL : SZB N SLOTS M 0 (S.w (es.map (srExchRate N)) - (S.st (es.map (srExchRate N))).G + η) := by
    refine sr2lnkrtTuAsSZH_ofle hN1 (C := 1) ?_ hMr hM0
    unfold sr2lcPow
    simp only [pow_zero, one_mul, mul_one]
    exact (by exact_mod_cast hSz : (SLOTS : ℝ) ≤ (srExpSizeExact N _ : ℝ)).trans
      (srExpSizeExact_le_rpow hN1 hs0)
  -- instance sizes
  have hσ0 := sr2LSlack_pos
  have hR0 : (0 : ℚ) ≤ (S.st (es.map (srExchRate N))).R + η := by
    have := hinv.RG; have := hinv.G_lt; have := hinv.w_lt; linarith
  have hB0 : (0 : ℚ) ≤ (S.st (es.map (srExchRate N))).B + η := by have := hinv.B_gt; linarith
  have hA0 : (0 : ℚ) ≤ (S.st (es.map (srExchRate N))).A + η := by have := hinv.A_gt; linarith
  have hI0 : (0 : ℚ) ≤ (S.st (es.map (srExchRate N))).A - (S.st (es.map (srExchRate N))).X + η := by
    have := hinv.A_gt; have := hinv.X_le; have := hinv.w_lt; linarith
  have hJ0 : (0 : ℚ) ≤ (S.st (es.map (srExchRate N))).B - (S.st (es.map (srExchRate N))).G + η := by
    have := hinv.B_gt; have := hinv.G_lt; have := hinv.w_lt; linarith
  have inst1 : ∀ {x : ℕ} {e : ℚ}, 0 ≤ e → x ≤ srExpSizeExact N e → SZB N x M 0 e := fun {x e} he hx => by
    refine sr2lnkrtTuAsSZH_ofle hN1 (C := 1) ?_ hMr hM0
    unfold sr2lcPow
    simp only [pow_zero, one_mul, mul_one]
    exact (Nat.cast_le.2 hx).trans (srExpSizeExact_le_rpow hN1 he)
  have aNR := inst1 hR0 hpre.size.1
  have aNI := inst1 hI0 hpre.size.2.1
  have aNJ := inst1 hJ0 hpre.size.2.2.1
  have aCA := inst1 hA0 hpre.size.2.2.2.1
  have aCB := inst1 hB0 hpre.size.2.2.2.2
  -- the polylog atoms
  have hKc := sr2lnkrpa_Kc hk hL nc om hnc hη0 hN hpre
  have hnBle := sr2lnkre_nBlk_le hk hL nc om η N es hKc
  have htl := sr2lnkrpa_t hk hL nc om hnc hη0 hN hpre
  set nB := (sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es) with hnB
  have hnB1 : nB ≤ (sr2lnkvKt L η * (Nat.log2 N + 1)) * (L.nb * (L.nb * sr2lnkB L)) :=
    hnBle.trans (Nat.mul_le_mul_right _ htl)
  have hpos1 := sr2lnkre_npos_le hk hL nc om η N es
  have hl2 := sr2lcPh_log2_le hN1
  have hlogN : (0 : ℝ) ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
  have hX0 : (0 : ℝ) ≤ (sr2lnkvKt L η : ℝ) * ((L.nb : ℝ) * ((L.nb : ℝ) * (sr2lnkB L : ℝ))) := by positivity
  have anB : SZB N nB M 1 0 := by
    refine sr2lnkrtTuAsSZH_ofle hN1 (C := ((2 * sr2lnkvKt L η * (L.nb * (L.nb * sr2lnkB L)) : ℕ) : ℝ)) ?_ ?_ hM0
    · unfold sr2lcPow
      have h2 : (nB : ℝ) ≤ ((sr2lnkvKt L η * (Nat.log2 N + 1)) * (L.nb * (L.nb * sr2lnkB L)) : ℕ) := by
        exact_mod_cast hnB1
      push_cast at h2 ⊢
      simp only [Rat.cast_zero, Real.rpow_zero, mul_one, pow_one]
      nlinarith
    · have hW1 : 1 ≤ sr2lnkreWn3 L nc := by unfold sr2lnkreWn3; omega
      have h1 : 2 * sr2lnkvKt L η * (L.nb * (L.nb * sr2lnkB L)) ≤
          sr2lnkreWn3 L nc * (2 * sr2lnkvKt L η * (L.nb * (L.nb * sr2lnkB L))) := Nat.le_mul_of_pos_left _ hW1
      have h2 : sr2lnkreWn3 L nc * (2 * sr2lnkvKt L η * (L.nb * (L.nb * sr2lnkB L))) ≤ M := by
        rw [hMdef]; unfold sr2lnkrtTuAsSZIM; omega
      exact_mod_cast h1.trans h2
  have aPos : SZB N ((sr2lnkreΓ hk hL nc om η N es).nktNPos (sr2lnksT L nc η N es)) M 1 0 := by
    refine sr2lnkrtTuAsSZH_ofle hN1 (C := ((sr2lnkreWn3 L nc * (2 * sr2lnkvKt L η * (L.nb * (L.nb * sr2lnkB L))) : ℕ) : ℝ)) ?_ ?_ hM0
    · unfold sr2lcPow
      have h2 : ((sr2lnkreΓ hk hL nc om η N es).nktNPos (sr2lnksT L nc η N es) : ℝ) ≤
          ((sr2lnkreWn3 L nc * ((sr2lnkvKt L η * (Nat.log2 N + 1)) * (L.nb * (L.nb * sr2lnkB L))) : ℕ) : ℝ) := by
        exact_mod_cast hpos1.trans (Nat.mul_le_mul_left _ hnB1)
      push_cast at h2 ⊢
      simp only [Rat.cast_zero, Real.rpow_zero, mul_one, pow_one]
      have hW : (0 : ℝ) ≤ (sr2lnkreWn3 L nc : ℝ) := Nat.cast_nonneg _
      nlinarith [mul_nonneg hW hX0]
    · exact_mod_cast (by unfold sr2lnkrtTuAsSZIM at hMdef; omega :
        sr2lnkreWn3 L nc * (2 * sr2lnkvKt L η * (L.nb * (L.nb * sr2lnkB L))) ≤ M)
  -- exponent arithmetic (as SZ8f)
  obtain ⟨hKk, hηδ, hKv⟩ := sr2lnkrtTuAsSZ_eta_small hk hL hη hηm
  have hSlt := sr2lnkrtTuAsSZG_mix_S_lt hk hL hnc hdom
  have hmixO := sr2lnkrtTuAsSZG_mixO hL hdom
  have hhc := fun j => sr2lnkts_h_cnt hk hL nc j
  have hrates := sr2lnkrtTuAsSZG_rates hk hL hnc
  have hm0 : 0 ≤ L.mix (es.map (srExchRate N)) (sr2lnktsHc L) :=
    sr2lnkrtTuAsSZH_mix_nonneg hL hdom fun j => (hhc j).1
  have hmk : L.mix (es.map (srExchRate N)) (sr2lnktsHc L) ≤ L.k (es.map (srExchRate N)) :=
    sr2lnkrtTuAsSZH_mix_mono hL hdom (c' := fun j => sr2stBlockK (L.blk j)) fun j => (hhc j).2.1
  have hKgI : sr2lnkwKg (sr2lnktsHc L) ≤ sr2lnkwKk L :=
    sr2lnkrtTuAsSZG_Kg_le (sr2lnktsHc L) (fun j => sr2stBlockK (L.blk j)) (fun j => (hhc j).1)
      (fun j => (hhc j).2.1) (sr2lnksDel_pos hk hL).le
  have hKgO := sr2lnkrtTuAsSZG_Kg_O_le hk hL hnc
  have hσ1 : sr2LSlack ≤ 1 / 100 := by sr2_slack
  have hq : ∀ K : ℕ, 0 ≤ (K : ℚ) * η := fun K => mul_nonneg (Nat.cast_nonneg _) hη0
  have hmulle : ∀ K K' : ℕ, K ≤ K' → (K : ℚ) * η ≤ (K' : ℚ) * η := fun K K' h =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast h) hη0
  have key := sr2lnkrtTuAsSZI_arith (S.st (es.map (srExchRate N))).A (S.st (es.map (srExchRate N))).B
    (S.st (es.map (srExchRate N))).R (S.st (es.map (srExchRate N))).G (S.st (es.map (srExchRate N))).X
    (S.d (es.map (srExchRate N))) (S.w (es.map (srExchRate N))) (L.k (es.map (srExchRate N)))
    (L.mix (es.map (srExchRate N)) (sr2lnktsHc L)) tt η sr2LSlack ((sr2lnkzKq L : ℚ) * η)
    ((sr2lnkwKk L : ℚ) * η) ((sr2lnkwKg (sr2lnkwPr L) : ℚ) * η) ((sr2lnkwKr L : ℚ) * η)
    ((sr2lnkwKg (sr2lnktsHc L) : ℚ) * η) ((sr2lnkwKg (sr2lnkrtTuAsSZGOr L) : ℚ) * η) hσ0 hσ1 hinv.dk hinv.k_pos
    hinv.d_pos hinv.w_lt hinv.A_gt hinv.B_gt hinv.RG htt hinv.G_nonneg hinv.G_lt hinv.X_nonneg hinv.X_le
    (by have := hinv.RXG; linarith) hη (hq _) (hq _) (hq _) (hq _) (hq _) (hq _)
    hKk (by have := hmulle _ _ hKgI; linarith) (hmulle _ _ hKgO) hm0 hmk
  have hE : sr2lnkraE S L η N es = (S.st (es.map (srExchRate N))).R + (S.st (es.map (srExchRate N))).A +
      (S.st (es.map (srExchRate N))).B - S.d (es.map (srExchRate N)) +
      (((sr2lnkzKq L : ℚ) * η) + ((sr2lnkwKk L : ℚ) * η) + ((sr2lnkwKg (sr2lnkwPr L) : ℚ) * η) + 9 * η +
        ((sr2lnkwKr L : ℚ) * η)) := by
    unfold sr2lnkraE sr2lnkwKeta
    push_cast
    simp only [sr2fsF]
    ring
  obtain ⟨e0, e1a, e1b, e2a, e2b, e4, e5, e6, e7, e8, e9, e10, e11, e12, ha0, hr0, hb0, hnj0, hni0, hpa0⟩ := key
  -- nat facts
  have hEr : csr.eOff numR ≤ numR * inst.capA := csr.eOff_le numR le_rfl
  have hLv : csr.lOff (numR * numJ) ≤ numR * inst.capB := sr2cpd_lOff_le_capB csr hpre.room.lrange
  have hGb : L.nb ≤ M := by unfold sr2lnkrtTuAsSZIM at hMdef; omega
  have hU : ((sr2lnkrtTuFiIB (sr2lnkiLab hk hL nc om η N es inst π rd φ)
        (sr2lnkiLab hk hL nc om η N es inst π rd φ).nT : ℕ) : ℝ) ≤
      sr2lcPow (24 * (M : ℝ) ^ 6) 0 N (sr2lnkraE S L η N es - (S.st (es.map (srExchRate N))).A - η) := by
    refine hC.eRec.trans (sr2lnkrtTuAsSZI_pow_mono hN1 ?_ 0 _)
    have : (sr2lnkrtTuAsSZHM L nc η : ℝ) ≤ M := by exact_mod_cast hHM
    have h1 : (1 : ℝ) ≤ sr2lnkrtTuAsSZHM L nc η := by
      have : 1 ≤ sr2lnkrtTuAsSZHM L nc η := by unfold sr2lnkrtTuAsSZHM; omega
      exact_mod_cast this
    have := pow_le_pow_left₀ (by linarith) this 6
    linarith
  refine sr2lnkrtTuAsSZI_tightD_of_atoms hN1 hM aT aI aSL aNR aCB aCA aNI aNJ aPA aOM anB (z := z)
    aPos hGb (by rw [hzT, hzJ]; exact hnT1) (by rw [hzJ]; exact hJ1) hzW le_rfl hEr hLv le_rfl le_rfl le_rfl le_rfl
    hU le_rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first
    | (rw [hE]; linarith [hmixO]) | (rw [hE]; nlinarith [hmixO])
    | linarith [hq (sr2lnkwKk L), hq (sr2lnkwKg (sr2lnkwPr L)), hq (sr2lnkzKq L), hq (sr2lnkwKr L),
        hq (sr2lnkwKg (sr2lnktsHc L)), hq (sr2lnkwKg (sr2lnkrtTuAsSZGOr L)), hinv.k_pos, hinv.dk, hinv.w_lt]


/-- The `nE` field of `bldRTm_tightD_L`: anything below the edge-L envelope fits. -/
theorem bldRTm_L_le {z : Sr2lnkrtTuSz}
    (hzI : z.nI = sr2lnktNI (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es))
    (hzJ : z.totJ = sr2lnkrtTuXpV (sr2lnkiLab hk hL nc om η N es inst π rd φ).cJ (fun _ => 1)
      (sr2lnkiLab hk hL nc om η N es inst π rd φ).nT)
    (hzT : z.nT = (sr2lnkiLab hk hL nc om η N es inst π rd φ).nT)
    (hzW : z.nW ≤ 3 * (sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (n : ℕ)
    (hn : n ≤ (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).nTag (sr2lnksT L nc η N es) *
        (numR * inst.capB)) :
    (n : ℝ) ≤ sr2lcPow (24 * (sr2lnkrtTuAsSZIM L nc η : ℝ) ^ 7) 0 N (sr2lnkraE S L η N es) :=
  (bldRTm_tightD_L hk hL hset nc om hnc hη hηm hN hpre rd φ hom hzI hzJ hzT hzW).nE n hn

end Inst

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
# BLDRT (b): the L-list length on the real run (`ModSr2LayNestedKindRamTuAsASMBldRTo`)

The per-donor bound `|L(v', j)| <= z.nI` asked for is NOT derivable: `L(v', j)` is instance data
(only `<= capB`, `<= 2^w`), while `z.nI = nTg / nF` is a frame count. The sound bound is the edge-L envelope
`mL <= Σ_{x ∈ edges} |L x| <= nTag * (numR * capB)`, the same envelope (and exponent `a + r + b <= E`)
as the edge count `|edges|` in `sr2lnkrtTuAsSZI_tightD`.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000
namespace APSPResearch.Modular.SharedRows
open Light Finset

section gen
variable {numR numI numJ w nPv : ℕ}

theorem bldRTo_Ll_len {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ} (csr : SrListCsr inst μ0)
    (π : Fin numJ → Fin nPv) (F : Sr2lcFrame numR numJ nPv) (ξ ψ : ℕ → ZMod (2 ^ w))
    (ent : List (Sr2lcEdge numR numJ nPv × ℕ × ℕ × ℕ)) :
    (sr2lnkrtTuLlList csr π F ξ ψ ent).length =
      ((ent.map Prod.fst).map fun x => sr2lkrtHi csr x - sr2lkrtLo csr x).sum := by
  unfold sr2lnkrtTuLlList sr2lnkrtTuLlQ
  rw [List.length_map]
  induction ent with
  | nil => simp
  | cons e es ih =>
    rw [List.flatMap_cons, List.length_append, List.length_map, List.length_range, ih]
    simp

theorem bldRTo_Ll_le_edges {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ} (csr : SrListCsr inst μ0)
    (hlr : Sr2lkrtLR csr) (π : Fin numJ → Fin nPv) (F : Sr2lcFrame numR numJ nPv) (ξ ψ : ℕ → ZMod (2 ^ w))
    (ent : List (Sr2lcEdge numR numJ nPv × ℕ × ℕ × ℕ))
    (hnd : (ent.map Prod.fst).Nodup) (hmem : ∀ e ∈ ent, e.1 ∈ sr2lcEdges inst π F) :
    (sr2lnkrtTuLlList csr π F ξ ψ ent).length ≤ ∑ x ∈ sr2lcEdges inst π F, (inst.L x.1 x.2.1).card := by
  rw [bldRTo_Ll_len, ← List.sum_toFinset _ hnd]
  calc ∑ x ∈ (ent.map Prod.fst).toFinset, (sr2lkrtHi csr x - sr2lkrtLo csr x)
      ≤ ∑ x ∈ (ent.map Prod.fst).toFinset, (inst.L x.1 x.2.1).card :=
        Finset.sum_le_sum fun x _ => sr2cpd_slice_le csr hlr x.1 x.2.1
    _ ≤ _ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
        intro x hx
        rw [List.mem_toFinset, List.mem_map] at hx
        obtain ⟨e, he, rfl⟩ := hx
        exact hmem e he

theorem bldRTo_FeEnt_nodup (lab : Sr2ltmLab numR numJ nPv) (X : ℕ → Sr2lcEdge numR numJ nPv) (n R0 nLm cZ : ℕ) :
    ((sr2lnkrtTuFeEnt lab X n R0 nLm cZ).map Prod.fst).Nodup := by
  unfold sr2lnkrtTuFeEnt
  rw [List.map_map]
  have hf : (Prod.fst ∘ sr2lnkrtTuFeE lab X R0 nLm cZ) = X := rfl
  rw [hf]
  refine List.Nodup.map_on ?_ (List.Nodup.filter _ List.nodup_range)
  intro q hq q' hq' hX
  simp only [sr2lnkrtTuFeIx, List.mem_filter, List.mem_range, decide_eq_true_eq] at hq hq'
  rcases lt_trichotomy q q' with h | h | h
  · exact absurd (congrArg (sr2lnkrtTuFeK lab) hX) (hq'.2.1 q h)
  · exact h
  · exact absurd (congrArg (sr2lnkrtTuFeK lab) hX.symm) (hq.2.1 q' h)

theorem bldRTo_FeEnt_mem (lab : Sr2ltmLab numR numJ nPv) (X : ℕ → Sr2lcEdge numR numJ nPv) (n R0 nLm cZ : ℕ)
    (E : Finset (Sr2lcEdge numR numJ nPv)) (hX : ∀ q < n, X q ∈ E) :
    ∀ e ∈ sr2lnkrtTuFeEnt lab X n R0 nLm cZ, e.1 ∈ E := by
  intro e he
  unfold sr2lnkrtTuFeEnt at he
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
  simp only [sr2lnkrtTuFeIx, List.mem_filter, List.mem_range] at hq
  exact hX q hq.1

end gen

namespace Sr2lnkrtTuAsASMCase
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}
  {D : Sr2lnkrtTuAsASMDesign} {Ne' : ℕ}

theorem bldRTo_xq_mem (U : I.EdgeData μ' CLS nE nT) (q : ℕ) :
    U.xq q ∈ sr2lcEdges I.inst (I.fam.pv I.π) (I.fam.frame I.φ) := by
  have h := U.i_hxqmem q
  rw [← List.mem_toFinset, U.i_hLst.2.1] at h
  exact h

theorem bldRTo_Xs_mem (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Dt : Sr2lnkrtTuAsASMBldBData) (q : ℕ) :
    sr2lnkrtTuAsWP7eXs (bldRPpl B H U Dt) q ∈ sr2lcEdges I.inst (I.fam.pv I.π) (I.fam.frame I.φ) := by
  unfold sr2lnkrtTuAsWP7eXs
  split
  · rename_i hq
    have hm := List.getElem_mem hq
    change _ ∈ sr2lnkrtTuAsNU4ER I.label (I.fam.pv I.π) (I.fam.frame I.φ) I.nP U.xq (I.shape nE).nE at hm
    unfold sr2lnkrtTuAsNU4ER at hm
    rw [(List.perm_insertionSort _ _).mem_iff, List.mem_map] at hm
    obtain ⟨q', -, hq'⟩ := hm
    rw [← hq']
    exact bldRTo_xq_mem U q'
  · exact bldRTo_xq_mem U q

/-- **`mL <= nTag * (numR * capB)`** on any `Dt` (the edge-L envelope). -/
theorem bldRTo_mL (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Dt : Sr2lnkrtTuAsASMBldBData) :
    (sr2lnkrtTuLlList (B.csr1 H) (bldRPpl B H U Dt).π (bldRPpl B H U Dt).F I.ξ
      (sr2lnkrtTuAsWP7cPsi I.ξ (bldRPpl B H U Dt).F.nCls)
      (sr2lnkrtTuFeEnt (bldRPpl B H U Dt).lab (sr2lnkrtTuAsWP7eXs (bldRPpl B H U Dt)) (bldRPpl B H U Dt).nE
        (bldRPpl B H U Dt).R0 (bldRPpl B H U Dt).nLm (bldRPpl B H U Dt).cZ)).length ≤
      (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η I.N I.es om).nTag
        (sr2lnksT L nc η I.N I.es) * (I.numR * I.inst.capB) := by
  have h1 := bldRTo_Ll_le_edges (B.csr1 H) (B.hlr H) (I.fam.pv I.π) (I.fam.frame I.φ) I.ξ
    (sr2lnkrtTuAsWP7cPsi I.ξ (bldRPpl B H U Dt).F.nCls)
    (sr2lnkrtTuFeEnt (bldRPpl B H U Dt).lab (sr2lnkrtTuAsWP7eXs (bldRPpl B H U Dt)) (bldRPpl B H U Dt).nE
        (bldRPpl B H U Dt).R0 (bldRPpl B H U Dt).nLm (bldRPpl B H U Dt).cZ)
    (bldRTo_FeEnt_nodup _ _ _ _ _ _)
    (bldRTo_FeEnt_mem _ _ _ _ _ _ _ fun q _ => bldRTo_Xs_mem B H U Dt q)
  refine h1.trans ?_
  exact sr2lnkw_edges_le I.inst _ _ _
    (sr2lnkw_keycls L (sr2lnkp_caps hk hL nc) η I.N I.es om (numR := I.numR) I.π I.φ)


/-- **The real-number `mL` count** (TightD constant `24 * SZIM^7`, exponent `E`), for the owner's `hmL`. -/
theorem bldRTo_mL_pow (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Dt : Sr2lnkrtTuAsASMBldBData) (hset : Sr2StepSetup S L) (hnc : 0 < nc) (hη : 0 < η)
    (he : η ≤ sr2lnkEmax L) (hom : Sr2lnkxOmOK L nc om) :
    ((sr2lnkrtTuLlList (B.csr1 H) (bldRPpl B H U Dt).π (bldRPpl B H U Dt).F I.ξ
      (sr2lnkrtTuAsWP7cPsi I.ξ (bldRPpl B H U Dt).F.nCls)
      (sr2lnkrtTuFeEnt (bldRPpl B H U Dt).lab (sr2lnkrtTuAsWP7eXs (bldRPpl B H U Dt)) (bldRPpl B H U Dt).nE
        (bldRPpl B H U Dt).R0 (bldRPpl B H U Dt).nLm (bldRPpl B H U Dt).cZ)).length : ℝ) ≤
      sr2lcPow (24 * (sr2lnkrtTuAsSZIM L nc η : ℝ) ^ 7) 0 I.N (sr2lnkraE S L η I.N I.es) :=
  bldRTm_L_le hk hL hset nc om hnc hη he H.hNall.2.1 H.pre (Sr2lcRd.ofCsr I.csr) I.φ hom
    (z := I.shape nE) I.nI_eq rfl rfl le_rfl _ (bldRTo_mL B H U Dt)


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
# BLDFIN2 t: `hmL hdn hB` closed on the real run; the smaller top `Fin2TopIn2 -> BldFinalResMY'` (`ModSr2LayNestedKindRamTuAsASMBldFin2t`)

| name | content |
|---|---|
| `fin2t_le_Zb` | `(x : ℝ) <= sr2lcPow (24 SZIM^7) 0 N E -> x <= fin2m_Zb` (`Zb = ⌈(9C+100) N^E⌉ (log2 N + 2)`, `C >= 24 SZIM^7`) |
| `fin2t_hmL` | real run: `Dt.mL <= fin2m_Zb` (`BldREPin.mL` of `finishData_ok`, `bldRTo_mL_pow`, `fin2t_le_Zb`) |
| `Fin2TopIn2` | `Fin2TopIn` minus `hmL` (`fin2t_hmL`), `hdn` (`bldRTn_hdn`), `hB` (`bldRTl_hB` with `P` = `finishData_ok` pins, `BC` = `bldRE3_BCP (fin2q_REP ..)`) |
| `fin2t_all`, `fin2t_top`, `fin2t_final` | `Fin2TopAll2 -> Fin2TopAll -> BldFinalResMY' -> Sr2lnkraTuHom` |
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 32000000
set_option maxRecDepth 20000
namespace APSPResearch.Modular.SharedRows
open Light
namespace Sr2lnkrtTuAsASMCase
open Sr2lnkrtTuAsBldA
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}
  {D : Sr2lnkrtTuAsASMDesign} {Ne' : ℕ}

/-- The TightD envelope `24 SZIM^7 N^E` is below `fin2m_Zb`. -/
theorem fin2t_le_Zb (I : Sr2lnkrtTuAsASMCase A) {x : ℕ}
    (hx : (x : ℝ) ≤ sr2lcPow (24 * (sr2lnkrtTuAsSZIM L nc η : ℝ) ^ 7) 0 I.N (sr2lnkraE S L η I.N I.es)) :
    x ≤ fin2m_Zb I := by
  unfold fin2m_Zb sr2lnkrtTuAsWP6cZb sr2lnkrtTuAsTP5Zc sr2lnkrtTuAsTP5Y
  refine le_trans ?_ (Nat.le_mul_of_pos_right _ (by omega))
  have hP : (0 : ℝ) ≤ (I.N : ℝ) ^ (((sr2lnkraE S L η I.N I.es : ℚ)) : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h1 : (0 : ℝ) ≤ 24 * (sr2lnkrtTuAsSZM L nc η : ℝ) ^ 6 := by positivity
  have h2 : (0 : ℝ) ≤ 24 * (sr2lnkrtTuAsSZHM L nc η : ℝ) ^ 6 := by positivity
  have h3 : (0 : ℝ) ≤ 24 * (sr2lnkrtTuAsSZIM L nc η : ℝ) ^ 7 := by positivity
  unfold sr2lcPow at hx
  simp only [pow_zero, mul_one] at hx
  have : (x : ℝ) ≤ (9 * (24 * (sr2lnkrtTuAsSZM L nc η : ℝ) ^ 6 + 24 * (sr2lnkrtTuAsSZHM L nc η : ℝ) ^ 6 +
      24 * (sr2lnkrtTuAsSZIM L nc η : ℝ) ^ 7) + 100) * (I.N : ℝ) ^ (((sr2lnkraE S L η I.N I.es : ℚ)) : ℝ) := by
    nlinarith
  exact_mod_cast this.trans (Nat.le_ceil _)

/-- **`hmL` on the real run**: `Dt.mL <= fin2m_Zb` (BldRTo edge-L envelope). -/
theorem fin2t_hmL (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F0 : Sr2lnkrtTuAsASMBldBData) (T0 : ℕ)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (hset : Sr2StepSetup S L) (he : η ≤ sr2lnkEmax L) (hom : Sr2lnkxOmOK L nc om) :
    (bldWM_Dt B H U hnc hη tm sz (finishData B H U hnc hη tm sz F0 T0)).mL ≤ fin2m_Zb I := by
  rw [((finishData_ok B H U hnc hη tm sz F0 T0 Tl).2.2.2.2.2.2).mL]
  exact fin2t_le_Zb I (bldRTo_mL_pow B H U _ hset hnc hη he hom)


variable (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hnc : 0 < nc) (hη : 0 < η) (Ce : ℝ) (Ke Ne : ℕ)
  {J : Sr2lnkrtTuAsASMCase (planB (QE := QE) (m := m) (η := η) hset hF hnc hη Ce Ke Ne)}

/-- The per-run residual after `hmL hdn hB` (a `Prop`). -/
def Fin2TopIn2 (B : J.Loaded r μ' CLS nE nT) (H : J.Ok) (S0 : BldBStart J r μ' CLS nE nT) : Prop :=
  ∃ (sz0 : sr2lnkrtTuAsWP6cSz) (F0' : Sr2lnkrtTuAsASMBldBData) (WmW nb : ℕ),
      let U := S0.U
      let tm := finishTm U (finishNw (J.shape nE)) (finishNn (J.shape nE))
      let sz := fin2_seed (hk := hk) (hL := hL) (om := om) J sz0 nE CLS WmW
      let F0 := fin2_F0 B H U hnc hη tm sz F0' S0
      let R := fin2_maskR B H U hnc hη tm sz F0 S0
      let sz' := finishSize U (bldWM_Dt B H U hnc hη tm sz F0) sz R
      let T0 := fin2k_T0 (hk := hk) (hL := hL) (om := om) B H U hnc hη tm sz' F0 nb
      let F := finishData B H U hnc hη tm sz' F0 T0
      let Dt := bldWM_Dt B H U hnc hη tm sz' F
      WmW ≤ sr2lnkreTbW L nc om + 2 * sr2lnkrfdPkX L nc η J.N ∧ nb ≤ fin2m_Zb J ∧
      Nonempty (Sr2lnkrtTuAsASMCase.BldR1SMWResNF (I := J) (J.roG nE CLS)
        (bldR1S_lam (hk := hk) (hL := hL) (om := om) (η := η) J nE CLS) (bldRL_nl (J.roG nE CLS) U.tau (J.shape nE) Dt.Q0d)
        (fin2k_TBrI (hk := hk) (hL := hL) (om := om) J nE CLS Dt.Q0d) B H U (tlC L nc om Ne) Dt hnc hη) ∧
      Nonempty (Fin2TopRes B H U S0 (tlC L nc om Ne) Dt hnc hη tm nb (fin2n_Hb B H U hnc hη tm sz F0 S0 T0).1)

/-- `Fin2TopIn2 -> Fin2TopIn` at one run (`hmL hdn hB` produced). -/
theorem fin2t_in (hCe : 0 ≤ Ce) (hTed : ∀ N es, Ne ≤ N → S.dom (es.map (srExchRate N)) →
      (QE.T η N es : ℝ) ≤ sr2lcPow Ce Ke N (sr2lnkraE S L η N es)) (hKe : 2 ≤ Ke)
    (he : η ≤ sr2lnkEmax L) (hom : Sr2lnkxOmOK L nc om) (hNk : bldRZ_NthKe L nc om η ≤ J.N)
    (B : J.Loaded r μ' CLS nE nT) (H : J.Ok) (S0 : BldBStart J r μ' CLS nE nT) :
    Fin2TopIn2 (hk := hk) (hL := hL) (om := om) hset hF hnc hη Ce Ke Ne B H S0 →
    Fin2TopIn (hk := hk) (hL := hL) (om := om) hset hF hnc hη Ce Ke Ne B H S0 := by
  rintro ⟨sz0, F0', WmW, nb, hWmW, hnb, RR, X⟩
  refine ⟨sz0, F0', WmW, nb, ?_⟩
  intro U tm sz F0 R sz' T0 F Dt
  have hmL : Dt.mL ≤ fin2m_Zb J := fin2t_hmL B H U hnc hη tm sz' F0 T0 (tlC L nc om Ne) hset he hom
  have P := (finishData_ok B H U hnc hη tm sz' F0 T0 (tlC L nc om Ne)).2.2.2.2.2.2
  have RE := fin2q_REP hset hF hnc hη Ce Ke Ne B H U (tlC L nc om Ne) tm sz0 F0' S0 WmW nb rfl rfl hWmW hnb hmL
  have BC := bldRE3_BCP B H U (tlC L nc om Ne) Dt hnc hη hset hF (design_good hset hF hnc hη Ce Ke Ne hCe hTed) S0 RE hKe hNk
  exact ⟨hWmW, hnb, hmL, bldRTn_hdn B H U hnc hη tm sz' F0 T0,
    fun μ1 hm => bldRTl_hB B H U (tlC L nc om Ne) hset hF hnc hη tm sz' F μ1 hm S0 P BC, RR, X⟩

end
end Sr2lnkrtTuAsASMCase

namespace Sr2lnkrtTuAsBldA
open Sr2lnkrtTuAsASMCase

/-- The hypothesis of `fin2t_top`: `Fin2TopAll` with conclusion `Fin2TopIn2`. -/
def Fin2TopAll2 : Prop :=
  ∀ {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) {m : ℕ} (_har : Sr2Arity S m) (hF : Sr2StepFBound S)
    (_hlam : Sr2LamImpl S L m) (_hbd : Sr2DomBd S) (nc : ℕ) (hnc : 0 < nc)
    (om : Sr2lnkxOm L nc) (_hom : Sr2lnkxOmOK L nc om)
    (QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om))
    (η : ℚ) (hη : 0 < η) (_he : η ≤ sr2lnkEmax L) (Ce : ℝ) (Ke Ne : ℕ),
    max (bldWM_Nth L nc om η) (bldRZ_NthKe L nc om η) ≤ Ne → 2 ≤ Ke →
    0 ≤ Ce → (∀ N es, Ne ≤ N → S.dom (es.map (srExchRate N)) →
      (QE.T η N es : ℝ) ≤ sr2lcPow Ce Ke N (sr2lnkraE S L η N es)) →
    ∀ (I : Sr2lnkrtTuAsASMCase (planB (QE := QE) (m := m) (η := η) hset hF hnc hη Ce Ke Ne)) (H : I.Ok)
      (r : ℤ) (μ' : ℕ → ℤ) (CLS nE nT : ℕ) (B : I.Loaded r μ' CLS nE nT)
      (S0 : BldBStart I r μ' CLS nE nT) (TF : BldBTailFacts I (tlC L nc om Ne) r μ' CLS nE nT), 0 < nE →
      Fin2TopIn2 (hk := hk) (hL := hL) (om := om) hset hF hnc hη Ce Ke Ne B H S0

theorem fin2t_all : Fin2TopAll2 → Fin2TopAll := by
  intro R S L hk hL hset m har hF hlam hbd nc hnc om hom QE η hη he Ce Ke Ne hNth hKe hCe hTed
    I H r μ' CLS nE nT B S0 TF hpos
  exact fin2t_in hset hF hnc hη Ce Ke Ne hCe hTed hKe he hom
    ((le_max_right _ _).trans (hNth.trans ((Neu_ge L nc om Ne).trans (neu_le hset hF hnc hη Ce Ke Ne I H)))) B H S0
    (R hk hL hset har hF hlam hbd nc hnc om hom QE η hη he Ce Ke Ne hNth hKe hCe hTed I H r μ' CLS nE nT B S0 TF hpos)

theorem fin2t_top : Fin2TopAll2 → BldFinalResMY' := fun R => fin2r_top (fin2t_all R)

theorem fin2t_final : Fin2TopAll2 → Sr2lnkraTuHom := fun R => fin2r_final (fin2t_all R)


end Sr2lnkrtTuAsBldA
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
# BLDLN a: `hex hexB des HL LN` of `Fin2TopRes` on the real run (`ModSr2LayNestedKindRamTuAsASMBldLNa`)

Agent BLDLN, 2026-12-25. Backups `/tmp/asmBLDLNbak/`.

## TABLE (field of `Fin2TopRes` -> producer here / status)
| field | lemma | inputs |
|---|---|---|
| `hex`, `hexB` | `bldLN_hex`, `bldLN_hexB` (= `Loaded.finish_ex`) | `S0.tight` |
| `des` | `(finish_design L nc om).1` inline in `bldLN_res` (LNc; `rfl` at `planB`/`bldWM_Dt`) | none |
| `HL.hC`, `LN.hC` | `bldLN_C` (`bldRT_C` + `bldLN_CA`: `RPGCAt` at `E := liveEnd`, header `roG`) | ties `hΛ hks hdgT hDm` (all `rfl`/`bldRD_hDm` at `bldWM_Dt`) |
| `HL.hW` | `bldLN_hW` (`Ok.frontAt` + `bldRQ_EdStM_le` at `X := (shape nE).nTg`, `front_word`) | `hks` |
| `HL` | `bldLN_HL` | as above |
| `LN.G` | `bldLN_G` (`B.numerics`, layout, `T4_hHv`; ex slots: `N nI nP <= M`, `np - 1 <= N`, `EDG CLS ChAE <= PB`) | `hO : L.np - 1 <= I.N` (from `bldWM_Nth <= N`: `bldLN_hO`) |
| `LN.N` | `bldLN_N` (`Pr` from `helpers_prefix`/`WP1_place`/`WP1d_blk_at` slot 7; `hAr` from `Tight.ibFits`) | `hbv : bv <= 1` (`bldRK_bb`), the `nb` bounds `nT <= nb`, `1 <= nb`, `nb <= Zfront` |
| `LN`, `hnb` | built in `bldLN_res` (LNc) with `LN.nb := (shape nE).nT` (`hnb := rfl`) | CHOICE `nb := (I.shape nE).nT`: `FNum.hnT1`, `FNum.znT` discharge the bounds |
| real run | `bldLN_res` (LNc: all of the above at `Dt := bldWM_Dt B H S0.U hnc hη tm sz (finishData ..)`) | `hNth : bldWM_Nth <= J.N` |
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace APSPResearch.Modular.SharedRows
open Light
namespace Sr2lnkrtTuAsASMCase
open Sr2lnkrtTuAsBldA
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}

theorem bldLN_hex (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (S0 : BldBStart I r μ' CLS nE nT)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hnc : 0 < nc) (hη : 0 < η) :
    ∀ i < 64, ((sr2lnkrtTuAsTP13Ex0 (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1)) i : ℕ) : ℤ) ≤ I.lim.word :=
  (B.finish_ex H S0.U S0.tight hset hF hnc hη).1

theorem bldLN_hexB (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (S0 : BldBStart I r μ' CLS nE nT)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hnc : 0 < nc) (hη : 0 < η) :
    ∀ i < 64, ((sr2lnkrtTuAsTP13ExB (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1)) (sr2lnkrtTuChAE I.B0 (I.shape nE)) i : ℕ) : ℤ) ≤ I.lim.word :=
  (B.finish_ex H S0.U S0.tight hset hF hnc hη).2

/-- The context atoms at `E := liveEnd` for the B-call header `roG` (`extF` is the `inr` side, independent of `E`). -/
theorem bldLN_CA (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (Dt : Sr2lnkrtTuAsASMBldBData)
    (hΛ : Dt.Λ = sr2lnkrtTuAsASMΛt L)
    (hksT : ∀ g < L.nb, (Dt.ks g : ℤ) = (sr2lnkraPar L nc η 0 [] I.N I.es).getD (sr2lnkrmM L.nb + 32 + g) 0)
    (hdgT : ∀ i < I.split.nBlk I.steps * (I.split.nTag I.steps + I.split.nFam I.steps),
      Dt.dg i = (sr2lcDigits I.φ).getD i 0)
    (hDm : ∀ i < I.split.nBlk I.steps * (I.split.nTag I.steps + I.split.nFam I.steps), Dt.dg i ≤ Dt.Dm)
    (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1) :
    Sr2lnkrtTuAsASMRPGCAt I.lim.space I.PB I.RPGBnd I.B0 I.liveEnd μ1 (I.roG nE CLS) Dt.Λ Dt.ks Dt.dg Dt.Dm := by
  have X := bldRM_CA B H Dt hΛ hksT hdgT hDm μ1 hm nE
  have hfr := H.hfr
  rw [bldRM_nd (I := I)] at hfr
  have hB0 : I.TUP ≤ I.B0 := by unfold B0; omega
  exact ⟨X.F, X.hnB, Or.inr (by
    change I.FR + I.split.nBlk I.steps * (I.split.nTag I.steps + I.split.nFam I.steps) ≤ I.B0
    omega), X.Kc0, X.ksle⟩

/-- **`hC`** (both `HL.hC` and `LN.hC`): the context at any `μ1` of the copy class, header `roG`, `E := liveEnd`. -/
theorem bldLN_C (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (S0 : BldBStart I r μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData)
    (hΛ : Dt.Λ = sr2lnkrtTuAsASMΛt L)
    (hksT : ∀ g < L.nb, (Dt.ks g : ℤ) = (sr2lnkraPar L nc η 0 [] I.N I.es).getD (sr2lnkrmM L.nb + 32 + g) 0)
    (hdgT : ∀ i < I.split.nBlk I.steps * (I.split.nTag I.steps + I.split.nFam I.steps),
      Dt.dg i = (sr2lcDigits I.φ).getD i 0)
    (hDm : ∀ i < I.split.nBlk I.steps * (I.split.nTag I.steps + I.split.nFam I.steps), Dt.dg i ≤ Dt.Dm)
    (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1) :
    Sr2lnkrtTuCtx Dt.Λ I.lim.word I.lim.space I.PB I.RPGBnd I.B0 I.liveEnd μ1 (I.roG nE CLS) Dt.ks Dt.dg Dt.Dm :=
  bldRT_C (h := I.roG nE CLS) H S0 Dt hΛ hksT μ1 hm rfl (bldLN_CA B H Dt hΛ hksT hdgT hDm μ1 hm)

/-- **`HL.hW`**: `16 * EdStM .. (X := nTg) <= word` (all atoms `<= M := N^TSK`, `EdStM <= 100 M^3`, `front_word`). -/
theorem bldLN_hW (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) (ks : ℕ → ℕ) (hks : ks = I.geo.ks) :
    ((16 * sr2lnkrtEdStM ((I.roG nE CLS).t * (sr2lnkrtTuAsASMΛt L).G * (I.roG nE CLS).Kc * 5) ((I.roG nE CLS).t * (sr2lnkrtTuAsASMΛt L).G * (I.roG nE CLS).Kc * 2) (I.roG nE CLS).Kc
      (sr2lnkrtTuAsASMΛt L).G (I.roG nE CLS).t (sr2lnkreFA L nc).wl.length (sr2lnkreFT L nc).wl.length (sr2lnkreWm L nc)
      ((sr2lnkreFA L nc).bs (sr2lnkrtTuAsASMΛt L) (I.roG nE CLS).t (I.roG nE CLS).Kc ks).prod ((sr2lnkreFT L nc).bs (sr2lnkrtTuAsASMΛt L) (I.roG nE CLS).t (I.roG nE CLS).Kc ks).prod (I.roG nE CLS).nTg : ℕ) : ℤ) ≤ I.lim.word := by
  subst hks
  have F := H.frontAt (B0 := I.B0) (nE := nE) hnc hη (wm := sr2lnkreWm L nc) (wmV := 0) (wf := 0) (FTl := []) (OTl := [])
    (Nat.le_add_right _ _) (Nat.zero_le _) (Nat.zero_le _) (by simp) (by simp)
  have hfw := H.front_word
  have e1 := bldRQ_EdStM_le (M := I.N ^ sr2lnkrtTuAsTSK L nc om η) (t := I.steps) (G := (sr2lnkrtTuAsASMΛt L).G)
    (Kc := I.geo.Kc) (lA := (sr2lnkreFA L nc).wl.length) (lT := (sr2lnkreFT L nc).wl.length) (wm := sr2lnkreWm L nc)
    (pA := ((sr2lnkreFA L nc).bs (sr2lnkrtTuAsASMΛt L) I.steps I.geo.Kc I.geo.ks).prod)
    (pT := ((sr2lnkreFT L nc).bs (sr2lnkrtTuAsASMΛt L) I.steps I.geo.Kc I.geo.ks).prod) (X := (I.shape nE).nTg)
    F.one F.zt F.zG F.zKc F.zlA F.zlT F.z2wm F.zpA F.zpT F.znTg
  have hZ : I.Zfront = 4 * (I.N ^ sr2lnkrtTuAsTSK L nc om η) ^ 3 := rfl
  have : 16 * sr2lnkrtEdStM (I.steps * (sr2lnkrtTuAsASMΛt L).G * I.geo.Kc * 5) (I.steps * (sr2lnkrtTuAsASMΛt L).G * I.geo.Kc * 2) I.geo.Kc
      (sr2lnkrtTuAsASMΛt L).G I.steps (sr2lnkreFA L nc).wl.length (sr2lnkreFT L nc).wl.length (sr2lnkreWm L nc)
      ((sr2lnkreFA L nc).bs (sr2lnkrtTuAsASMΛt L) I.steps I.geo.Kc I.geo.ks).prod ((sr2lnkreFT L nc).bs (sr2lnkrtTuAsASMΛt L) I.steps I.geo.Kc I.geo.ks).prod (I.shape nE).nTg
      ≤ I.lim.space + 4000 * I.Zfront := by
    rw [hZ]
    generalize (I.N ^ sr2lnkrtTuAsTSK L nc om η) ^ 3 = Q at *
    omega
  exact le_trans (by exact_mod_cast this) hfw

theorem bldLN_HL (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (S0 : BldBStart I r μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (Dt : Sr2lnkrtTuAsASMBldBData) (hΛ : Dt.Λ = sr2lnkrtTuAsASMΛt L) (hks : Dt.ks = I.geo.ks)
    (hdgT : ∀ i < I.split.nBlk I.steps * (I.split.nTag I.steps + I.split.nFam I.steps),
      Dt.dg i = (sr2lcDigits I.φ).getD i 0)
    (hDm : ∀ i < I.split.nBlk I.steps * (I.split.nTag I.steps + I.split.nFam I.steps), Dt.dg i ≤ Dt.Dm) :
    BldR1SHl (L := L) (nc := nc) I μ' nE CLS Dt where
  hC := fun μ1 hm => by
    have X := bldLN_C B H S0 Dt hΛ (fun g hg => by rw [hks]; exact bldRB_hksT B H g hg) hdgT hDm μ1 hm
    rw [hΛ] at X
    exact X
  hW := bldLN_hW H hnc hη Dt.ks hks

/-- `np - 1 <= N` from the WM threshold (`np <= WP4eS + 6 <= N`). -/
theorem bldLN_hO (hNth : bldWM_Nth L nc om η ≤ I.N) : L.np - 1 ≤ I.N := by
  have h1 := (wide_parameters L nc om η).2.2
  have h2 := bldRA2_Nth_Nc hNth
  omega

/-- **`LN.G`** (the global numeric bundle at the B-call header `roG`, `Zb := Zfront`). -/
theorem bldLN_G (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (S0 : BldBStart I r μ' CLS nE nT)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hnc : 0 < nc) (hη : 0 < η) (hO : L.np - 1 ≤ I.N) :
    Sr2lnkrtTuTLG I.lim (I.roG nE CLS) (I.shape nE) (I.dp + 1) I.PB I.RPGBnd I.B0 I.liveEnd I.Zfront := by
  have N := B.numerics H S0.U hset hF hnc hη S0.tight (Ds := []) (by simp)
  obtain ⟨one, hW, hPD, hEPB, aE, aP, aFR, aEDGE, aPOOL, znT, znTg, znE, znW, zW, zN, zJ, znI, znMK, znInv, zt, zKc, znF, znB, zPV, zPA, zSL, zAO, znPv, znR, zEW, zWW, zWN, zFI, hnT1, hD, hD1, hD2⟩ := N
  have F := H.frontAt (nE := nE) (B0 := I.B0) (FTl := []) (OTl := []) hnc hη
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  have hMZ : I.N ^ sr2lnkrtTuAsTSK L nc om η ≤ I.Zfront := by
    change _ ≤ 4 * (I.N ^ sr2lnkrtTuAsTSK L nc om η) ^ 3
    have : I.N ^ sr2lnkrtTuAsTSK L nc om η ≤ (I.N ^ sr2lnkrtTuAsTSK L nc om η) ^ 3 :=
      Nat.le_self_pow (by decide) _
    omega
  have hNM := H.small.1
  have hnI : I.split.nTag I.steps / I.split.nFam I.steps ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η := F.znI
  have hnP : I.nP ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η := F.znPJ
  have hsp := bldRT_hsp H
  have hd4 := bldG_hd4 H
  have hEge := S0.hEge
  have hLE := I.liveEnd_le
  have hc := S0.U.hCLS.trans S0.U.i_hEND
  have hEDG := B.i_hEDGPB
  have hPS := H.i_hPBsp
  have hl := sr2lnkrtTuAsF_lay_le I.B0 (I.shape nE)
  obtain ⟨l1,l2,l3,l4,l5,l6,l7,l8,l9,l10,l11,l12,l13,l14,l15,l16,l17⟩ := hl
  have hPh : I.RPGPh = I.PB + I.RPGBnd := rfl
  have hzE : (I.shape nE).nE = nE := rfl
  have hOW : sr2lnkrtTuLayOW I.B0 = I.B0 + sr2lnkrtTuLayK := rfl
  refine ⟨one, hW, hsp, by omega, by omega, hLE, rfl, znT, znI, ?_⟩
  refine sr2lnkrtTuAsASMT4_hHv _ ?P ?t ?Kc ?FR ?nTg ?nF ?nB ?WB ?O ?nW ?PV ?NB ?NO ?PA ?SL ?AO ?INV ?nPv ?REP ?EDGE ?POOL ?DWE ?Cx ?Ck ?Cb ?Cl ?Cd ?Ck1 ?MKT ?MKX ?nI ?nR ?ex
  all_goals (try simp only [bldRM_gB, sr2lnkrtTuAsTP13hB, sr2lnkrtTuLayHv])
  case P => omega
  case nR => show I.numR ≤ _; omega
  case ex =>
    intro i
    unfold sr2lnkrtTuAsTP13ExB sr2lnkrtTuAsTP13Ex0
    split_ifs <;> omega
  all_goals (first | omega | skip)

/-- `labelA roG = (fullQ nE).nlA` and the placement of the NL table / IB slot (from `Tight.ibFits`). -/
theorem bldLN_lab (T : I.Tight nE) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hnc : 0 < nc) (hη : 0 < η) :
    Sr2lnkrtTuAsPrefill.labelA (I.roG nE CLS) = (I.fullQ nE).nlA ∧
    (I.fullQ nE).nlA + (I.shape nE).nT + 1 = (I.fullQ nE).ibA ∧
    (I.fullQ nE).ibA + ((I.shape nE).nT + 1) ≤ I.liveEnd ∧
    sr2lnkrtTuChAE I.B0 (I.shape nE) + (I.shape nE).nTg + 12 + (nE + 1) = (I.fullQ nE).nlA := by
  have hi := T.ibFits H U hset hF hnc hη (q := I.fullQ nE) rfl rfl rfl rfl
  have h5 : (I.fullQ nE).lamB = sr2lnkrtTuChAE I.B0 (I.shape nE) := by
    change (I.fullQ nE).End + (5 * (I.fullQ nE).nT + 2) = _
    rw [sr2lnkrtTuChAE_eq]; rfl
  have h6 : (I.fullQ nE).nlA = (I.fullQ nE).lamB + (I.fullQ nE).nTg + 12 + ((I.fullQ nE).nE + 1) := rfl
  have e37 : (I.roG nE CLS).ex 37 = sr2lnkrtTuChAE I.B0 (I.shape nE) := rfl
  have e1 : (I.roG nE CLS).ex 1 = nE := rfl
  have eg : (I.roG nE CLS).nTg = (I.shape nE).nTg := rfl
  have eg' : (I.fullQ nE).nTg = (I.shape nE).nTg := rfl
  have en : (I.fullQ nE).nT = (I.shape nE).nT := rfl
  have hnE : (I.fullQ nE).nE = nE := rfl
  rw [en] at hi
  refine ⟨?_, hi.1, hi.2.1, ?_⟩
  · unfold Sr2lnkrtTuAsPrefill.labelA
    rw [e37, e1, eg, h6, h5, eg', hnE]; omega
  · rw [h6, h5, eg', hnE]

section PB
variable (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hnc : 0 < nc) (hη : 0 < η) (Ce : ℝ) (Ke Ne : ℕ)
  {J : Sr2lnkrtTuAsASMCase (planB (QE := QE) (m := m) (η := η) hset hF hnc hη Ce Ke Ne)}

/-- Program placement of tail slot `j` (an `.s3 hl e` shape) at `NU1P hT j`, with its depth `<= RPGBnd`. -/
theorem bldLN_Pr (H : J.Ok) (j hl : ℕ) (e : Sr2lnkrexE)
    (hj : (tailShs L nc om)[j]? = some (.s3 hl e)) :
    sr2lnkrtTuAsG2Pr J.P J.RPGBnd hl (sr2lnkrtTuAsNU1P J.hT j) e := by
  have hpre := helpers_prefix hset hF hnc hη Ce Ke Ne J H
  obtain ⟨hl1, hl2, hl3, -, -, hP, -⟩ := sr2lnkrtTuAsWP1_place hpre
  have hlib : Sr2lnkrtTuAsHLib J.P (sp L nc om J.nl).nl := ⟨hl1, hl2, hl3⟩
  have hb := sr2lnkrtTuAsWP1d_blk_at hP (sp_tail_sh L nc om J.nl)
    (sr2lnkrtTuAsWP1dShs_sz (parC L nc om 0 (L.np - 1))) j hj
  have hd : 3 + sr2lnkrexDep e ≤ J.RPGBnd :=
    bldRPG_staticDepth J ((Neu_dep L nc om Ne (mem_static_tail L nc om (List.mem_of_getElem? hj)
      (List.mem_singleton_self _))).trans (neu_le hset hF hnc hη Ce Ke Ne J H))
  exact sr2lnkrtTuAsH_pr_s3 hlib hb hd

/-- **`LN.N`** (the NL column bundle) for any `nb` with `nT <= nb`, `1 <= nb`, `nb <= Zfront`. -/
theorem bldLN_N (B : J.Loaded r μ' CLS nE nT) (H : J.Ok) (S0 : BldBStart J r μ' CLS nE nT)
    (Q : Sr2lnkrtTuAsTLFDat) (hbv : ∀ qf τ, Q.bv qf τ ≤ 1) (nb : ℕ)
    (h1 : (J.shape nE).nT ≤ nb) (h2 : 1 ≤ nb) (h3 : nb ≤ J.Zfront) :
    Sr2lnkrtTuTLNl J.lim J.P (J.roG nE CLS) J.RPGBnd J.B0 J.liveEnd J.Zfront (sr2lnkrtTuAsNU1P J.hT 7)
      (Sr2lnkrtTuAsPrefill.labelA (J.roG nE CLS)) nb ((J.roG nE CLS).ex 4) (J.roG nE CLS).Cb (J.shape nE).nT
      sr2lnkrtTuSlCb (sr2lnkrtTuSlEx 4) (Q.bv (bldRL_qf0 S0.U.tau (J.shape nE))) := by
  have N := B.numerics H S0.U hset hF hnc hη S0.tight (Ds := []) (by simp)
  have F := H.frontAt (nE := nE) (B0 := J.B0) (FTl := []) (OTl := []) hnc hη
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  have hMZ : J.N ^ sr2lnkrtTuAsTSK L nc om η ≤ J.Zfront := by
    change _ ≤ 4 * (J.N ^ sr2lnkrtTuAsTSK L nc om η) ^ 3
    have : J.N ^ sr2lnkrtTuAsTSK L nc om η ≤ (J.N ^ sr2lnkrtTuAsTSK L nc om η) ^ 3 :=
      Nat.le_self_pow (by decide) _
    omega
  have hnI : J.split.nTag J.steps / J.split.nFam J.steps ≤ J.N ^ sr2lnkrtTuAsTSK L nc om η := F.znI
  obtain ⟨la, l1, l2, l4⟩ := bldLN_lab S0.tight H S0.U hset hF hnc hη (CLS := CLS)
  have hOW := (sr2lnkrtTuAsF_lay_le J.B0 (J.shape nE)).1
  have hOW' : sr2lnkrtTuLayOW J.B0 = J.B0 + sr2lnkrtTuLayK := rfl
  refine ⟨bldLN_Pr hset hF hnc hη Ce Ke Ne H 7 _ _ rfl, ⟨?_, ?_⟩, h1, h2, h3, ?_, le_rfl, fun τ => (hbv _ τ).trans N.one⟩
  · rw [la]; omega
  · rw [la]; change (J.fullQ nE).nlA + (J.shape nE).nT ≤ _; omega
  · change J.split.nTag J.steps / J.split.nFam J.steps ≤ J.Zfront; omega

end PB

end
end Sr2lnkrtTuAsASMCase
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
# BLDLN b: `IB : BldIIb` on the real run (`ModSr2LayNestedKindRamTuAsASMBldLNb`)

Agent BLDLN, 2026-12-25. Backups `/tmp/asmBLDLNbak/`.

## TABLE (fields of `Sr2lnkrtTuAsASMBldIIb` at `p = WP1pIB hT`, `A = ibA`, `X = ChACR`, `Y = nlA`, `xs = Q0d.cr`, `ys = bldRL_nl roG ..`, `done = Dt.doneIB`)
| field | producer | status |
|---|---|---|
| `hPr` | `bldLN_Pr` slot 8 (`.s3 3 XpE`) | DERIVED |
| `hEPB hBE hsp hsw hd` | `liveEnd_le`, layout + `S0.hEge`, `bldRT_hsp`, `front_word`, `bldG_hd4` | DERIVED |
| `hAr hHA hXr hYr hXH hYH` | `bldLN_lab` (`Tight.ibFits`), `ChACR` layout | DERIVED |
| `hdone` | `hdIB : Dt.doneIB = roDoneIBP ..` (`finishData_ok`), lower bounds `bldLN_low` (T4_hlow, layout, `bldMW_N_bd`), upper bounds from `hdn` (the `Fin2TopIn` conjunct) | DERIVED from `hdn` |
| `hxW hyW hb` | `bldRK_cols/colsM` (`cR j <= M(M+1)`), `nl j <= M`, `XpV cr nl (nT+1) <= M (totW + cR nT) <= 3 M^3 <= Zfront` | DERIVED (`BldGQTie`) |
| `hnT` | `S0.hlab` | DERIVED |
| `hFi` | `XpV cr nl nT = items` from `hnl : forall tau < nT, bldRL_nl .. tau = label.nLab tau`, proved as `bldLN_hnl` at the canonical `Q0d` (`qf0 = U.qf`, `NU1_bv`, `ASMT5_rep`, `cast_cols`, `nI_eq`) | DERIVED |
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace APSPResearch.Modular.SharedRows
open Light
namespace Sr2lnkrtTuAsASMCase
open Sr2lnkrtTuAsBldA
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}

/-- Every table of `done0⁺ = roDoneP` starts at `>= B0 + LayK`. -/
theorem bldLN_low (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData) :
    ∀ t ∈ I.roDoneP B H U Dt, I.B0 + sr2lnkrtTuLayK ≤ t.1 := by
  have hWB : I.B0 + sr2lnkrtTuLayK ≤ (I.roHx nE CLS).WB := by
    show I.B0 + sr2lnkrtTuLayK ≤ sr2lnkrtTuLayWB I.B0 (I.shape nE)
    simp only [sr2lnkrtTuLayNB, sr2lnkrtTuLayWB, sr2lnkrtTuLayDWE,
      sr2lnkrtTuLayCk1, sr2lnkrtTuLayCd, sr2lnkrtTuLayCl, sr2lnkrtTuLayCb, sr2lnkrtTuLayCk, sr2lnkrtTuLayCx,
      sr2lnkrtTuLayREP, sr2lnkrtTuLayOJ, sr2lnkrtTuLayON, sr2lnkrtTuLayOW, sr2lnkrtTuLayH]
    omega
  have hNB : I.B0 + sr2lnkrtTuLayK ≤ (I.roHx nE CLS).NB := by
    show I.B0 + sr2lnkrtTuLayK ≤ sr2lnkrtTuLayNB I.B0 (I.shape nE)
    simp only [sr2lnkrtTuLayNB, sr2lnkrtTuLayWB, sr2lnkrtTuLayDWE,
      sr2lnkrtTuLayCk1, sr2lnkrtTuLayCd, sr2lnkrtTuLayCl, sr2lnkrtTuLayCb, sr2lnkrtTuLayCk, sr2lnkrtTuLayCx,
      sr2lnkrtTuLayREP, sr2lnkrtTuLayOJ, sr2lnkrtTuLayON, sr2lnkrtTuLayOW, sr2lnkrtTuLayH]
    omega
  intro t ht
  unfold roDoneP at ht
  rcases List.mem_append.mp ht with h0 | hN
  · unfold roDone bldRM_done at h0
    rcases List.mem_append.mp h0 with h1 | h2
    · rcases List.mem_append.mp h1 with h3 | h4
      · exact sr2lnkrtTuAsASMT4_hlow I.B0 (I.shape nE) (I.roHx nE CLS) I.hT Dt.Q0d _ hWB hNB t h3
      · simp only [List.mem_singleton] at h4
        subst h4
        show I.B0 + sr2lnkrtTuLayK ≤ sr2lnkrtTuLayREP I.B0 (I.shape nE)
        simp only [sr2lnkrtTuLayREP, sr2lnkrtTuLayOJ, sr2lnkrtTuLayON, sr2lnkrtTuLayOW, sr2lnkrtTuLayH]
        omega
    · unfold sr2lnkrtTuAsASMS2B4Tabs at h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl | rfl | rfl <;> simp only <;>
      simp only [sr2lnkrtTuLayEnd, sr2lnkrtTuLayJOF, sr2lnkrtTuLayINV, sr2lnkrtTuLayVOF,
        sr2lnkrtTuLayRCL, sr2lnkrtTuLayMKX, sr2lnkrtTuLayMKT, sr2lnkrtTuLayNB, sr2lnkrtTuLayWB, sr2lnkrtTuLayDWE,
        sr2lnkrtTuLayCk1, sr2lnkrtTuLayCd, sr2lnkrtTuLayCl, sr2lnkrtTuLayCb, sr2lnkrtTuLayCk, sr2lnkrtTuLayCx,
        sr2lnkrtTuLayREP, sr2lnkrtTuLayOJ, sr2lnkrtTuLayON, sr2lnkrtTuLayOW, sr2lnkrtTuLayH] <;> omega
  · exact (bldMW_N_bd B H U Dt t hN).1

/-- `nl j <= M` for every `j` (`TlNlV` is `1` or `roG.ex 4 = nTag / nFam`). -/
theorem bldLN_nlM (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) (U : I.EdgeData μ' CLS nE nT) (Q : Sr2lnkrtTuAsTLFDat) :
    ∀ j, bldRL_nl (I.roG nE CLS) U.tau (I.shape nE) Q j ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η := by
  have F := H.frontAt (nE := nE) (B0 := I.B0) (FTl := []) (OTl := []) hnc hη
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  have hnI : I.split.nTag I.steps / I.split.nFam I.steps ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η := F.znI
  have e4 : (I.roG nE CLS).ex 4 = I.split.nTag I.steps / I.split.nFam I.steps := rfl
  intro j
  simp only [bldRL_nl, sr2lnkrtTuBqSVal, sr2lnkrtTuTlNlV]
  rw [e4]
  split
  · exact F.one
  · exact hnI

theorem bldLN_xpM {x y : ℕ → ℕ} {M n : ℕ} (hy : ∀ j, y j ≤ M) :
    sr2lnkrtTuXpV x y n ≤ sr2lnkrtTuXpV x (fun _ => 1) n * M := by
  unfold sr2lnkrtTuXpV
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [Nat.mul_one]
  exact Nat.mul_le_mul_left _ (hy j)

/-- `hb`: `XpV cr nl (nT + 1) <= word`. -/
theorem bldLN_hb (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) (U : I.EdgeData μ' CLS nE nT) (Q : Sr2lnkrtTuAsTLFDat)
    (hQ : BldGQTie I Q) :
    (sr2lnkrtTuXpV Q.cr (bldRL_nl (I.roG nE CLS) U.tau (I.shape nE) Q) ((I.shape nE).nT + 1) : ℤ) ≤ I.lim.word := by
  have h1 := bldLN_xpM (x := Q.cr) (n := (I.shape nE).nT + 1) (bldLN_nlM H hnc hη U Q)
  obtain ⟨c1, -, -⟩ := bldRK_colsM H hnc hη nE
  have F := H.frontAt (nE := nE) (B0 := I.B0) (FTl := []) (OTl := []) hnc hη
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  have eW : sr2lnkrtTuXpV Q.cr (fun _ => 1) ((I.shape nE).nT + 1) =
      (I.shape nE).totW + I.label.cR I.label.nT := by
    rw [hQ.cr]; change ∑ j ∈ Finset.range (I.label.nT + 1), I.label.cR j * 1 = _
    rw [Finset.sum_range_succ, Nat.mul_one]; rfl
  have hW := F.zW
  have a1 := c1 I.label.nT
  have hM1 := F.one
  have hfw := H.front_word
  rw [eW] at h1
  have hZ : I.Zfront = 4 * (I.N ^ sr2lnkrtTuAsTSK L nc om η) ^ 3 := rfl
  have : sr2lnkrtTuXpV Q.cr (bldRL_nl (I.roG nE CLS) U.tau (I.shape nE) Q) ((I.shape nE).nT + 1) ≤
      I.lim.space + 4000 * I.Zfront := by
    rw [hZ]
    generalize I.N ^ sr2lnkrtTuAsTSK L nc om η = M at *
    have h2 : ((I.shape nE).totW + I.label.cR I.label.nT) * M ≤ (M + M * (M + 1)) * M :=
      Nat.mul_le_mul_right _ (by omega)
    have h3 : M * M ≤ M * M * M := Nat.le_mul_of_pos_right _ hM1
    have e : (M + M * (M + 1)) * M = M * M * M + 2 * (M * M) := by ring
    have e3 : M ^ 3 = M * M * M := by ring
    rw [e3]
    omega
  exact le_trans (by exact_mod_cast this) hfw

/-- `DcT id m τ = τ` for `τ < m`. -/
theorem bldLN_dcT_id {m τ : ℕ} (h : τ < m) : sr2lnkrtTuDcT (fun c => c) m τ = τ := by
  unfold sr2lnkrtTuDcT
  rw [Nat.findGreatest_eq_iff]
  refine ⟨h.le, fun _ => le_rfl, fun k hk _ hP => by dsimp only at hP; omega⟩

/-- **`hnl`** (the NL count equals the label count) at the canonical `Q0d`:
`TlNlV (nTag/nFam) (bv qf0) τ = if Tr(τ).1 then nInd else 1` via `qf0 = U.qf`, `NU1_bv` + `ASMT5_rep`, `cast_cols`. -/
theorem bldLN_hnl (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) (U : I.EdgeData μ' CLS nE nT)
    (hlab : (I.shape nE).nT = nT) (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz)
    (Q : Sr2lnkrtTuAsTLFDat) (hQ : Q = bldG_Q0d I (bldH_canon I U (H.nPv_eq hnc hη.le) tm) sz) :
    ∀ τ < nT, bldRL_nl (I.roG nE CLS) U.tau (I.shape nE) Q τ = I.label.nLab τ := by
  subst hQ
  intro τ hτ
  have e0 : bldRL_qf0 U.tau (I.shape nE) = U.qf := by
    funext i
    unfold bldRL_qf0 EdgeData.qf
    rw [hlab]
    rfl
  have hr := sr2lnkrtTuAsASMT5_rep I.split I.steps (I.split.fp I.steps I.φ) I.inst (I.fam.pv I.π) (I.fam.frame I.φ)
    U.lst 0 (L.np - 1) I.nP U.qf U.i_hLst.2.1 (fun τ hτ => U.i_hqf τ hτ) hτ
  have hb := sr2lnkrtTuAsNU1_bv I.split I.steps (I.split.fp I.steps I.φ) I.inst (I.fam.pv I.π) (I.fam.frame I.φ) hr
  have hc := (bldRM_cast_cols I.split I.steps (H.nPv_eq hnc hη.le) U.lst (I.fam.pv I.π) U.qf τ).2.2.2.2
  have eT : (I.roG nE CLS).nT = nT := hlab
  have eD : sr2lnkrtTuDcT (fun c => c) (I.roG nE CLS).nT τ = τ := bldLN_dcT_id (by rw [eT]; exact hτ)
  have eV : bldRL_nl (I.roG nE CLS) U.tau (I.shape nE) (bldG_Q0d I (bldH_canon I U (H.nPv_eq hnc hη.le) tm) sz) τ =
      sr2lnkrtTuTlNlV ((I.roG nE CLS).ex 4)
        (sr2lnkrtTuAsTLBBv I.split I.steps (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_lst I U (H.nPv_eq hnc hη.le)) U.qf) τ := by
    unfold bldRL_nl sr2lnkrtTuBqSVal
    rw [Nat.div_one, eD, ← e0]
    rfl
  rw [eV]
  unfold sr2lnkrtTuTlNlV
  have hc' : sr2lnkrtTuAsTLBBv I.split I.steps (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_lst I U (H.nPv_eq hnc hη.le)) U.qf τ =
      if sr2lnkrtTuAsTQbb I.split I.steps (I.split.fp I.steps I.φ) I.inst (I.fam.pv I.π) (I.fam.frame I.φ) τ then 1 else 0 :=
    hc.trans hb
  rw [hc']
  have e4 : (I.roG nE CLS).ex 4 = sr2lnktNI I.split I.steps := I.nI_eq
  rw [e4]
  show _ = if (sr2lnktTr (sr2lnkreΓ hk hL nc om η I.N I.es) I.steps (I.split.fp I.steps I.φ) (sr2lnktYOf I.split I.steps (I.split.fp I.steps I.φ))
    I.inst (I.fam.pv I.π) (I.fam.frame I.φ) τ).1 then (sr2lnktYOf I.split I.steps (I.split.fp I.steps I.φ)).nInd else 1
  unfold sr2lnkrtTuAsTQbb
  split <;> simp_all
  · rfl

section PB
variable (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hnc : 0 < nc) (hη : 0 < η) (Ce : ℝ) (Ke Ne : ℕ)
  {J : Sr2lnkrtTuAsASMCase (planB (QE := QE) (m := m) (η := η) hset hF hnc hη Ce Ke Ne)}

/-- **`IB`** for any `Dt` with `doneIB = roDoneIBP`, `BldGQTie`, `bv <= 1`, the `done0⁺` upper bound `hdn`, and the
label-count atom `hnl`. -/
theorem bldLN_IB (B : J.Loaded r μ' CLS nE nT) (H : J.Ok) (S0 : BldBStart J r μ' CLS nE nT)
    (Dt : Sr2lnkrtTuAsASMBldBData) (hQ : BldGQTie J Dt.Q0d)
    (hdIB : Dt.doneIB = J.roDoneIBP B H S0.U Dt (bldRL_nl (J.roG nE CLS) S0.U.tau (J.shape nE) Dt.Q0d))
    (hdn : ∀ t ∈ J.roDoneP B H S0.U Dt, t.1 + t.2.1 ≤ sr2lnkrtTuChAE J.B0 (J.shape nE))
    (hnl : ∀ τ < nT, bldRL_nl (J.roG nE CLS) S0.U.tau (J.shape nE) Dt.Q0d τ = J.label.nLab τ) :
    Sr2lnkrtTuAsASMBldIIb J.lim J.P J.dp J.PB J.RPGBnd J.B0 J.liveEnd (J.shape nE) (sr2lnkrtTuAsWP1pIB J.hT)
      (J.fullQ nE).ibA (sr2lnkrtTuChACR J.B0 (J.shape nE)) (J.fullQ nE).nlA nT Dt.Q0d.cr
      (bldRL_nl (J.roG nE CLS) S0.U.tau (J.shape nE) Dt.Q0d) Dt.doneIB (J.fullU nE).FiIB := by
  obtain ⟨la, l1, l2, l4⟩ := bldLN_lab S0.tight H S0.U hset hF hnc hη (CLS := CLS)
  have hEge := S0.hEge
  have hLE := J.liveEnd_le
  have hl := sr2lnkrtTuAsF_lay_le J.B0 (J.shape nE)
  have hOW : sr2lnkrtTuLayOW J.B0 = J.B0 + sr2lnkrtTuLayK := rfl
  have hK : sr2lnkrtTuLayK = 99 := rfl
  have e9 : sr2lnkrtTuLayWB J.B0 (J.shape nE) = sr2lnkrtTuLayDWE J.B0 (J.shape nE) + (J.shape nE).nE * (J.shape nE).nW + (5 * (J.shape nE).nT + 2) := rfl
  have eCR : sr2lnkrtTuChACR J.B0 (J.shape nE) = sr2lnkrtTuLayDWE J.B0 (J.shape nE) + (J.shape nE).nE * (J.shape nE).nW + ((J.shape nE).nT + 1) := rfl
  have l12 := hl.2.2.2.2.2.2.2.2.2.2.2.1
  have l11 := hl.2.2.2.2.2.2.2.2.2.2.1
  have hDWE : J.B0 + sr2lnkrtTuLayK ≤ sr2lnkrtTuLayDWE J.B0 (J.shape nE) := by
    simp only [sr2lnkrtTuLayDWE, sr2lnkrtTuLayCk1, sr2lnkrtTuLayCd, sr2lnkrtTuLayCl, sr2lnkrtTuLayCb, sr2lnkrtTuLayCk,
      sr2lnkrtTuLayCx, sr2lnkrtTuLayREP, sr2lnkrtTuLayOJ, sr2lnkrtTuLayON, sr2lnkrtTuLayOW, sr2lnkrtTuLayH]
    omega
  have hnTz : nT = (J.shape nE).nT := S0.hlab.symm
  have hfw := H.front_word
  have hsw : (J.lim.space : ℤ) ≤ J.lim.word := le_trans (by exact_mod_cast Nat.le_add_right _ _) hfw
  have hW : ∀ x : ℕ, x ≤ J.lim.space + 4000 * J.Zfront → (x : ℤ) ≤ J.lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hfw
  have hMZ : J.N ^ sr2lnkrtTuAsTSK L nc om η ≤ J.Zfront := by
    change _ ≤ 4 * (J.N ^ sr2lnkrtTuAsTSK L nc om η) ^ 3
    have : J.N ^ sr2lnkrtTuAsTSK L nc om η ≤ (J.N ^ sr2lnkrtTuAsTSK L nc om η) ^ 3 :=
      Nat.le_self_pow (by decide) _
    omega
  have hlow := bldLN_low B H S0.U Dt
  refine ⟨?hPr, hLE, by omega, bldRT_hsp H, hsw, by have := bldG_hd4 H; omega, ⟨by omega, by omega⟩, by omega,
    ⟨by omega, Or.inl (by omega)⟩, ⟨by omega, Or.inl (by omega)⟩, by omega, by omega, ?hdone, ?hxW, ?hyW,
    bldLN_hb H hnc hη S0.U Dt.Q0d hQ, hnTz, ?hFi⟩
  case hPr => exact bldLN_Pr hset hF hnc hη Ce Ke Ne H 8 3 sr2lnkrtTuXpE rfl
  case hdone =>
    rw [hdIB]
    intro t ht
    unfold roDoneIBP at ht
    rcases List.mem_cons.mp ht with rfl | h
    · refine ⟨?_, ?_, Or.inl ?_⟩ <;>
        simp only [Sr2lnkrtTuAsPrefill.labels] <;> rw [la] <;> change _ ≤ _ <;>
        (try change (J.fullQ nE).nlA + (J.shape nE).nT ≤ _) <;> omega
    · have := hdn t h
      exact ⟨hlow t h, by omega, Or.inl (by omega)⟩
  case hxW =>
    intro j
    rw [hQ.cr]
    exact hW _ (by have := (bldRK_cols H hnc hη nE).1 j; omega)
  case hyW =>
    intro j
    exact hW _ (by have := bldLN_nlM H hnc hη S0.U Dt.Q0d j; omega)
  case hFi =>
    show sr2lnkrtTuXpV Dt.Q0d.cr _ nT = sr2lnkrtTuFiIB J.label J.label.nT
    rw [hQ.cr, S0.hlab]
    unfold sr2lnkrtTuXpV sr2lnkrtTuFiIB
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hnl j (Finset.mem_range.1 hj)]

end PB

end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDLN c: `Fin2TopRes` on the real run from the 4 integration-owned fields + 2 inputs (`ModSr2LayNestedKindRamTuAsASMBldLNc`)

Agent BLDLN, 2026-12-25. Backups `/tmp/asmBLDLNbak/`.

## TABLE
| item | content |
|---|---|
| `BldLNRest` | the 4 fields of `Fin2TopRes` owned by integration: `Rg mu RgB XB` (verbatim types) |
| `bldLN_Dt` | the real `Dt := bldWM_Dt B H S0.U hnc hη tm sz (finishData B H S0.U hnc hη tm sz F0 T0)` |
| `bldLN_res` | `Fin2TopRes .. (nb := (J.shape nE).nT) hb` from `BldLNRest`, `hNth : bldWM_Nth <= N`, `hdn` (the `Fin2TopIn` conjunct) |
| fields built | `hex hexB` (`finish_ex`), `LN` (`G hC N`, `nb := nT`), `hnb := rfl`, `des` (`finish_design`), `IB` (`bldLN_IB`), `HL` (`bldLN_HL`) |
| residual | none beyond the two inputs `hNth`, `hdn` (both available in `Fin2TopIn`) |
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 32000000
set_option maxRecDepth 20000
namespace APSPResearch.Modular.SharedRows
open Light
namespace Sr2lnkrtTuAsASMCase
open Sr2lnkrtTuAsBldA
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}
  {D : Sr2lnkrtTuAsASMDesign} {Ne' : ℕ}

/-- The four integration-owned fields of `Fin2TopRes` (verbatim). -/
structure BldLNRest (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (S0 : BldBStart I r μ' CLS nE nT) (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (nb : ℕ) (hb : BldNXHb I nE CLS U Dt) : Type where
  Rg : BldRP2GRes (sr2lnkrtTuAsWP1pB I.hT) B H U Tl Dt hnc hη
  mu : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), Sr2lnkrtTuAsASMBldKDMu (I.lim.word) (I.lim.space) (I.Zfront) (Tl.Ds) (I.lim) (I.P) (I.dp) (sr2lnkrtTuAsWP1pB I.hT) (I.PB) (I.RPGBnd) (I.B0) (sr2lnkrtTuChAE (I.B0) ((I.shape nE))) ((I.shape nE)) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) ((I.split.nFam I.steps)) ((I.split.nBlk I.steps)) ((I.geo.PV I.steps)) (I.PA) (((I.numJ) / (I.nP)) + 1) 2 (I.PA) (I.EDG) (I.POOL) ((I.fullQ nE)).numR (I.numJ) (I.nP) (sr2lnkrtTuAsTP13Ex0 (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1))) (U.tau) (Dt.Q0d) (I.hT) μ1 (Dt.Tfr) (A.sp I.nl) (Dt.Λ) (Dt.ks) (Dt.dg) (Dt.Dm) (sr2lnksEnt L (sr2lnkpN L nc) nc η I.N I.es) I.geo I.split (sr2lnkreFT L nc) (sr2lnkreFA L nc) (fun qf hv => bldRK_CD B H S0 U hnc hη μ1 hm qf hv rfl rfl rfl) (sr2lnkrtTuAsTP10_ChAE_le I.B0 (I.shape nE)) (fun i => rqVf U (i / (I.shape nE).nW)) (fun i => rqJf U (i / (I.shape nE).nW)) (fun i => rqA1 U (i / (I.shape nE).nW)) hb.R.Rc.toRc (Wn L nc)
  RgB : BldLOCGRes (bldLOCMs I μ' nE (I.roG nE CLS) (bldR1S_lam (hk := hk) (hL := hL) (om := om) (η := η) I nE CLS) (bldRL_nl (I.roG nE CLS) U.tau (I.shape nE) Dt.Q0d)) (bldLOC_hMf B (I.roG nE CLS) (bldR1S_lam (hk := hk) (hL := hL) (om := om) (η := η) I nE CLS) (bldRL_nl (I.roG nE CLS) U.tau (I.shape nE) Dt.Q0d)) (sr2lnkrtTuAsWP1pB I.hT) B H U Tl Dt hnc hη
  XB : BldLOCKDXRes' (bldLOCMs I μ' nE (I.roG nE CLS) (bldR1S_lam (hk := hk) (hL := hL) (om := om) (η := η) I nE CLS) (bldRL_nl (I.roG nE CLS) U.tau (I.shape nE) Dt.Q0d)) (bldLOC_hMf B (I.roG nE CLS) (bldR1S_lam (hk := hk) (hL := hL) (om := om) (η := η) I nE CLS) (bldRL_nl (I.roG nE CLS) U.tau (I.shape nE) Dt.Q0d)) (sr2lnkrtTuAsWP1pB I.hT) B H U S0 Tl Dt hnc hη (Wn L nc) hb

/-- The real `Dt` of `Fin2TopIn`. -/
abbrev bldLN_Dt (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (S0 : BldBStart I r μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F0 : Sr2lnkrtTuAsASMBldBData) (T0 : ℕ) : Sr2lnkrtTuAsASMBldBData :=
  bldWM_Dt B H S0.U hnc hη tm sz (finishData B H S0.U hnc hη tm sz F0 T0)

section PB
variable (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hnc : 0 < nc) (hη : 0 < η) (Ce : ℝ) (Ke Ne : ℕ)
  {J : Sr2lnkrtTuAsASMCase (planB (QE := QE) (m := m) (η := η) hset hF hnc hη Ce Ke Ne)}

/-- **`Fin2TopRes` on the real run** (`nb := (J.shape nE).nT`). -/
def bldLN_res (B : J.Loaded r μ' CLS nE nT) (H : J.Ok) (S0 : BldBStart J r μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz)
    (F0 : Sr2lnkrtTuAsASMBldBData) (T0 : ℕ)
    (hb : BldNXHb J nE CLS S0.U (bldLN_Dt B H S0 hnc hη tm sz F0 T0))
    (hNth : bldWM_Nth L nc om η ≤ J.N)
    (hdn : ∀ t ∈ (bldLN_Dt B H S0 hnc hη tm sz F0 T0).done0, t.1 + t.2.1 ≤ sr2lnkrtTuChAE J.B0 (J.shape nE))
    (R : BldLNRest B H S0.U S0 Tl (bldLN_Dt B H S0 hnc hη tm sz F0 T0) hnc hη tm (J.shape nE).nT hb) :
    Fin2TopRes B H S0.U S0 Tl (bldLN_Dt B H S0 hnc hη tm sz F0 T0) hnc hη tm (J.shape nE).nT hb :=
  have Nm := B.numerics H S0.U hset hF hnc hη S0.tight (Ds := []) (by simp)
  have hDm : ∀ i < J.split.nBlk J.steps * (J.split.nTag J.steps + J.split.nFam J.steps),
      (bldLN_Dt B H S0 hnc hη tm sz F0 T0).dg i ≤ (bldLN_Dt B H S0 hnc hη tm sz F0 T0).Dm :=
    fun i _ => bldRD_hDm B H S0.U hnc hη tm sz (finishData B H S0.U hnc hη tm sz F0 T0) i
  { hex := bldLN_hex B H S0 hset hF hnc hη
    LN := { nb := (J.shape nE).nT
            G := bldLN_G B H S0 hset hF hnc hη (bldLN_hO hNth)
            hC := fun μ1 hm => bldLN_C B H S0 _ rfl (fun g hg => bldRB_hksT B H g hg) (fun i _ => rfl) hDm μ1 hm
            N := bldLN_N hset hF hnc hη Ce Ke Ne B H S0 _ (bldRK_bb H hnc hη S0.U tm sz _ rfl) _ le_rfl Nm.hnT1 Nm.znT }
    hnb := rfl
    Rg := R.Rg
    mu := R.mu
    des := (finish_design L nc om).1
    IB := bldLN_IB hset hF hnc hη Ce Ke Ne B H S0 _ ⟨rfl, rfl, rfl⟩ rfl hdn (bldLN_hnl H hnc hη S0.U S0.hlab tm sz _ rfl)
    HL := bldLN_HL B H S0 hnc hη _ rfl rfl (fun i _ => rfl) hDm
    hexB := bldLN_hexB B H S0 hset hF hnc hη
    RgB := R.RgB
    XB := R.XB }

end PB

end
end Sr2lnkrtTuAsASMCase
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
# BLDR1 N a: layout facts around the ONES table (`ModSr2LayNestedKindRamTuAsASMBldR1Na`)

Agent BLDR1, 2026-12-25. Backups `/tmp/asmBLDR1bak/`.

## TABLE
| name | statement | status |
|---|---|---|
| `bldR1N_dom f` | for `f : α → β` (Props), the premise `α` (abbrev; `bldR1N_dom ((R.b μ1 μ2 hm hp).hf μ3)` = the premise of `hf` at `μ3`) | def |
| (retired) `bldR1N_post_upd`, `bldR1N_absurd`, `bldR1N_RR1_absurd` | the old `RR1` unsatisfiability: removed once `ASMR1Post` was strengthened with `Holds μ2 FinTabs` (it now reads the ONES cell) | RETIRED |

## History (the mismatch that led to the `ASMR1Post` strengthening)
`hsub` forces every table of `doneIB = I.roDoneP` into `Tf` or `S2B4Tabs`; the ONES table `(ChAONES B0 z, nT + 1, fun _ => 1)` (stage
`TLFsOnes` of `BldI_done0 = TLFL .. map ChACTab`) is not in `S2B4Tabs`, so it is in `Tf`, and `hf` must give `μ3 (ChAONES B0 z) = 1`.
But NO hypothesis of `b`/`hf` mentions that cell: `ASMR1Post μ1 μ2` = `ChAPost` + the ID cells (the front chain's `Holds FinTabs`
is dropped in `ASMCfront0`), `ChAPost.ext` only frames cells outside `[B0, ChAE)`, `ChBPost` adds RCL/VOF/INV/JOF, `ASMCFr` copies the
cell from `μ2`. Updating the cell in `μ2` and `μ3` keeps all hypotheses (`bldR1N_*_upd`) and breaks the conclusion. So `RR1` exists
only if chain B NEVER reaches its post from such a `μ2` (false for the real run: the consumer `R1a` applies `hf` to the chain-B end state).
The same holds for the DWE table `(LayDWE B0 z, nE * nW, Q.dweV qfc)` when `nE * nW > 0` (not formalised; ONES needs no positivity).
FIX (APPLIED, approved by main): `sr2lnkrtTuAsASMR1Post` now ends with `Sr2lnkrtTuChACHolds μ2 (sr2lnkrtTuChAFinTabs ..)` (the
full front table list, `hH` of `ASMCfront0`); the absurdity lemmas were removed.
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light

/-- The premise of an implication (as a `Prop`). -/
abbrev bldR1N_dom {α β : Prop} (_ : α → β) : Prop := α

section Lay
variable (B0 : ℕ) (z : Sr2lnkrtTuSz)

theorem bldR1N_lay :
    B0 ≤ sr2lnkrtTuChAONES B0 z ∧ sr2lnkrtTuChAONES B0 z < sr2lnkrtTuChAE B0 z ∧
    sr2lnkrtTuChAONES B0 z < sr2lnkrtTuLayWB B0 z ∧ sr2lnkrtTuLayWB B0 z ≤ sr2lnkrtTuLayNB B0 z ∧
    sr2lnkrtTuLayNB B0 z ≤ sr2lnkrtTuLayMKT B0 z ∧ sr2lnkrtTuLayMKT B0 z ≤ sr2lnkrtTuLayMKX B0 z ∧
    sr2lnkrtTuLayMKX B0 z ≤ sr2lnkrtTuLayRCL B0 z ∧ sr2lnkrtTuLayRCL B0 z ≤ sr2lnkrtTuLayVOF B0 z ∧
    sr2lnkrtTuLayVOF B0 z ≤ sr2lnkrtTuLayINV B0 z ∧ sr2lnkrtTuLayINV B0 z ≤ sr2lnkrtTuLayJOF B0 z ∧
    sr2lnkrtTuLayOW B0 ≤ sr2lnkrtTuChAONES B0 z ∧
    sr2lnkrtTuLayOW B0 + (z.nT + 1) ≤ sr2lnkrtTuChAONES B0 z ∧
    sr2lnkrtTuLayON B0 z + (z.nT + 1) ≤ sr2lnkrtTuChAONES B0 z ∧
    sr2lnkrtTuLayOJ B0 z + (z.nT + 1) ≤ sr2lnkrtTuChAONES B0 z ∧
    sr2lnkrtTuLayREP B0 z + z.nT ≤ sr2lnkrtTuChAONES B0 z ∧
    sr2lnkrtTuLayCx B0 z + z.nT ≤ sr2lnkrtTuChAONES B0 z ∧ sr2lnkrtTuLayCk B0 z + z.nT ≤ sr2lnkrtTuChAONES B0 z ∧
    sr2lnkrtTuLayCb B0 z + z.nT ≤ sr2lnkrtTuChAONES B0 z ∧ sr2lnkrtTuLayCl B0 z + z.nT ≤ sr2lnkrtTuChAONES B0 z ∧
    sr2lnkrtTuLayCd B0 z + z.nT ≤ sr2lnkrtTuChAONES B0 z ∧ sr2lnkrtTuLayCk1 B0 z + z.nT ≤ sr2lnkrtTuChAONES B0 z ∧
    sr2lnkrtTuChAID B0 z + (z.nT + 1) ≤ sr2lnkrtTuChAONES B0 z ∧
    sr2lnkrtTuChACR B0 z + z.nT ≤ sr2lnkrtTuChAONES B0 z ∧ sr2lnkrtTuChACN B0 z + z.nT ≤ sr2lnkrtTuChAONES B0 z ∧
    sr2lnkrtTuChACJ B0 z + z.nT ≤ sr2lnkrtTuChAONES B0 z ∧
    sr2lnkrtTuChAONES B0 z < sr2lnkrtTuLayRCL B0 z ∧ sr2lnkrtTuLayJOF B0 z ≤ sr2lnkrtTuLayEnd B0 z := by
  simp only [sr2lnkrtTuChAONES, sr2lnkrtTuChACJ, sr2lnkrtTuChACN, sr2lnkrtTuChACR, sr2lnkrtTuChAID, sr2lnkrtTuChAE,
    sr2lnkrtTuLayEnd, sr2lnkrtTuLayJOF, sr2lnkrtTuLayINV, sr2lnkrtTuLayVOF, sr2lnkrtTuLayRCL, sr2lnkrtTuLayMKX,
    sr2lnkrtTuLayMKT, sr2lnkrtTuLayNB, sr2lnkrtTuLayWB, sr2lnkrtTuLayDWE, sr2lnkrtTuLayCk1, sr2lnkrtTuLayCd,
    sr2lnkrtTuLayCl, sr2lnkrtTuLayCb, sr2lnkrtTuLayCk, sr2lnkrtTuLayCx, sr2lnkrtTuLayREP, sr2lnkrtTuLayOJ,
    sr2lnkrtTuLayON, sr2lnkrtTuLayOW, sr2lnkrtTuLayH, sr2lnkrtTuLayK]
  generalize z.nE * z.nW = a
  generalize z.nW * z.totW = b
  generalize z.nW * z.totN = c
  generalize z.nI * z.totW = e
  omega

end Lay



section Upd
variable {PB D B0 E : ℕ} {μ0 μ : ℕ → ℤ} {z : Sr2lnkrtTuSz}
    {P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR : ℕ}
    {off noff pj : ℕ → ℕ} {qf xv κv bv lv dw k1 : ℕ → ℕ} {mkT mkX : ℕ → ℕ → ℕ}
    {wd nd : ℕ → ℕ → ℕ → ℕ → ℕ} {cr cn cj : ℕ → ℕ}


variable {rclv vofv : ℕ → ℕ → ℕ → ℕ} {inv0 : ℕ → ℕ} {jofv : ℕ → ℕ → ℕ}


end Upd




namespace Sr2lnkrtTuAsASMCase
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}
  {D : Sr2lnkrtTuAsASMDesign} {Ne' : ℕ}

/-- The ONES table is in the R1-level done list `roDoneP`. -/
theorem bldR1N_mem_roDoneP (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData) :
    ((sr2lnkrtTuChAONES I.B0 (I.shape nE), (I.shape nE).nT + 1, fun _ => 1) : Sr2lnkrtTuChATab) ∈ I.roDoneP B H U Dt := by
  unfold roDoneP
  apply List.mem_append_left
  unfold roDone bldRM_done
  apply List.mem_append_left
  apply List.mem_append_left
  unfold sr2lnkrtTuAsASMBldI_done0
  exact List.mem_map.2 ⟨sr2lnkrtTuAsTLFsOnes I.B0 (I.shape nE) (I.roHx nE CLS) (I.hT + 4 + 3 * 1),
    by simp [sr2lnkrtTuAsTLFL], rfl⟩

end
end Sr2lnkrtTuAsASMCase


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
# BLDR1 N b: the atom `nb ≤ Zb` and the cheap `RR1.b` fields `hnP hpool0` on the real run (`ModSr2LayNestedKindRamTuAsASMBldR1Nb`)

Agent BLDR1, 2026-12-25. Backups `/tmp/asmBLDR1bak/`.

## TABLE
| name | statement | from |
|---|---|---|
| `bldR1N_nT1` | `(I.shape nE).nT + 1 ≤ fin2m_Zb I` | `Tight` (`TP5_counts`, 2nd component), `S0.tight` |
| `bldR1N_nbZ` | `max 1 (I.shape nE).nT ≤ fin2m_Zb I` (the `nb ≤ Zb` atom of `Fin2TopIn` at the CHOICE `nb := LN.nb := max 1 nT`) | `bldR1N_nT1` |
| `bldR1N_LNnb` | at `nb := max 1 (roG).nT`: the `Sr2lnkrtTuTLNl` fields `hnb : nT ≤ nb`, `hnb1 : 1 ≤ nb`, `hnbZ : nb ≤ Zfront` from `G : Sr2lnkrtTuTLG .. Zfront` (`G.znT`, `G.one`) | `LN.G` |
| `bldR1N_hnP` | `RR1.b.hnP : 1 ≤ I.nP` | `bldRB_nP1` |
| `bldR1N_hpool0` | `RR1.b.hpool0` at the saved class `μ1` (`π := bldH_pi I (H.nPv_eq ..)`, `E := ChAE`) | `bldLOC_hMf.ag`, `Loaded.virtual_pool`, `pool_below`, `TUP ≤ B0`, `hEge` |
So with `LN.nb := max 1 nT` the `Fin2TopIn` atom `nb ≤ fin2m_Zb J` is `bldR1N_nbZ hset hF hη H S0.tight` (CLOSED), and `Fin2TopRes.hnb` is `rfl`.
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light
namespace Sr2lnkrtTuAsASMCase
open Sr2lnkrtTuAsBldA
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}
  {D : Sr2lnkrtTuAsASMDesign} {Ne' : ℕ}

/-- `nT + 1 ≤ Zb` from `Tight`. -/
theorem bldR1N_nT1 (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hη : 0 < η) (H : I.Ok) (T : I.Tight nE) :
    (I.shape nE).nT + 1 ≤ fin2m_Zb I := by
  unfold Tight at T
  have K := sr2lnkrtTuAsTP5_counts H.hNall.2.2.2 (sr2lnkrtTuAsWP4e_E_bounds hset hF hη H.pre.dom).1
      (by positivity) (by positivity) (by positivity) T
  exact K.2.1



/-- `RR1.b.hnP`. -/
theorem bldR1N_hnP (U : I.EdgeData μ' CLS nE nT) : 1 ≤ I.nP := bldRB_nP1 U

/-- `RR1.b.hpool0` at the saved class. -/
theorem bldR1N_hpool0 (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (hnc : 0 < nc) (hη : 0 ≤ η) (g : Sr2lnkrtTuHv) (lam nl : ℕ → ℕ)
    (hEge : sr2lnkrtTuChAE I.B0 (I.shape nE) ≤ I.liveEnd) (μ1 : ℕ → ℤ) (hm : bldLOCMs I μ' nE g lam nl μ1) :
    ∀ j < I.numJ, μ1 (I.POOL + j) = (sr2lnkrtTuJiPv (bldH_pi I (H.nPv_eq hnc hη)) j : ℤ) ∧ I.POOL + j < I.PB ∧
      (I.POOL + j < I.B0 ∨ sr2lnkrtTuChAE I.B0 (I.shape nE) ≤ I.POOL + j) := by
  intro j hj
  have hpb := H.pre.pool_below
  have hB0 : I.TUP ≤ I.B0 := by unfold B0; omega
  obtain ⟨l0, l1, -⟩ := bldR1N_lay I.B0 (I.shape nE)
  have hLE := I.liveEnd_le
  have hlt : I.POOL + j < I.TUP := by omega
  refine ⟨?_, by omega, Or.inl (by omega)⟩
  rw [(bldLOC_hMf B g lam nl).ag μ1 hm _ (by omega) (Or.inl (by omega)), B.virtual_pool H ⟨j, hj⟩]
  simp [sr2lnkrtTuJiPv, hj, bldH_pi, bH_castPi]

end
end Sr2lnkrtTuAsASMCase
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
# BLDPS a: the PRODUCER side of the seed-time choices, WB/NB stage records (`ModSr2LayNestedKindRamTuAsASMBldPSa`)

Agent BLDPS, 2026-12-25. New file. Backups `/tmp/asmBLDPSbak/`. `M0 := N^TSK`, `Zf := I.Zfront = 4 M0^3`, `S := lim.space`.
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
namespace APSPResearch.Modular.SharedRows

/-- The four numerals of the WB/NB stage at `M := S + 4000 Zb`. -/
theorem bldPS_arith {S Zb M0 Wm Wn Nn nW : ℕ} (hM0 : 2 ≤ M0) (hZb : Zb = 4 * M0 ^ 3) (hWm : Wm ≤ M0)
    (hpWn : 2 ^ Wn ≤ M0) (hpNn : 2 ^ Nn ≤ M0) (hWnN : Wn ≤ Nn) (hnWN : nW ≤ Nn) :
    S + 2 * Zb + 2 ≤ S + 4000 * Zb ∧
    16 * (Wm + 2 ^ Wn + Nn + 4) + Wn + Zb + nW + 2 ≤ S + 4000 * Zb ∧
    16 * (Zb + 2 ^ Nn + 4) + Nn + Nn + 2 ^ Wn + Wn + 2 ≤ S + 4000 * Zb ∧
    16 * (Wm + 2 ^ Wn + Nn + 4) + Wn + S + nW + 2 ≤ S + 4000 * Zb := by
  have hN : Nn < 2 ^ Nn := Nat.lt_two_pow_self
  have h3 : M0 ≤ M0 ^ 3 := Nat.le_self_pow (by decide) _
  generalize 2 ^ Wn = a at *
  generalize 2 ^ Nn = b at *
  generalize M0 ^ 3 = c at *
  subst hZb
  omega

namespace Sr2lnkrtTuAsASMCase
open Sr2lnkrtTuAsBldA
noncomputable section

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}

/-- **The WB/NB mask-value bound** (`WmW`): `2 ^ fdWm`. -/
def bldPS_WmW (L : Sr2LaySpec) (nc : ℕ) : ℕ := bldWM_Wm L nc

theorem bldPS_WmW_le (J : Sr2lnkrtTuAsASMCase A) (H : J.Ok) (hnc : 0 < nc) (hη : 0 < η) :
    bldPS_WmW L nc ≤ sr2lnkreTbW L nc om + 2 * sr2lnkrfdPkX L nc η J.N :=
  fin2_W_le (om := om) J H hnc hη

/-- The base facts at `Nn = nktNPos`. -/
theorem bldPS_base (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) (S0 : BldBStart I r μ' CLS nE nT) :
    2 ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η ∧
    2 ^ I.geo.nktNPos I.steps ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η ∧
    bldPS_WmW L nc ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η ∧
    Wn L nc ≤ I.geo.nktNPos I.steps ∧ (I.shape nE).nW ≤ I.geo.nktNPos I.steps ∧
    2 ^ Wn L nc ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η ∧
    (I.shape nE).nW * Wn L nc = I.geo.nktNPos I.steps ∧ 1 ≤ Wn L nc ∧ 1 ≤ (I.shape nE).nW := by
  have hM2 := bldRK_M2 (I := I) (om := om) (η := η) H hnc
  have hR := bldRK_R (om := om) H hnc hη
  have F := H.frontAt (nE := nE) (B0 := I.B0) (FTl := []) (OTl := []) hnc hη
    (le_refl (sr2lnkrfdWm L nc)) (le_refl (sr2lnkrfdWm L nc)) (le_refl (sr2lnkrfdWm L nc)) (Nat.zero_le _) (Nat.zero_le _)
  have hNx : (I.shape nE).nW * Wn L nc = I.geo.nktNPos I.steps := bldNX_hNx (nE := nE) (om := om) CLS H hnc hη
  have hW1 : 1 ≤ Wn L nc := bldNX_Wn1 (om := om) nE CLS H hnc hη
  have hnW1 : 1 ≤ (I.shape nE).nW := bldNX_nW1 (om := om) H hnc hη S0
  have hWnN : Wn L nc ≤ I.geo.nktNPos I.steps := by rw [← hNx]; exact Nat.le_mul_of_pos_left _ hnW1
  have hnWN : (I.shape nE).nW ≤ I.geo.nktNPos I.steps := by rw [← hNx]; exact Nat.le_mul_of_pos_right _ hW1
  refine ⟨hM2, hR, F.z2wm, hWnN, hnWN, (Nat.pow_le_pow_right (by decide) hWnN).trans hR, hNx, hW1, hnW1⟩

/-- **`FNumM`** of the WB/NB stage at `Cb = N = Nn := nktNPos`, `R := Zfront`, `M := S + 4000 Zfront`, `Wm := WmW`. -/
theorem bldPS_N2 (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) (S0 : BldBStart I r μ' CLS nE nT) {tot nb : ℕ}
    (hnb : (I.shape nE).nW * tot ≤ nb) (hdvn : (I.shape nE).nW ≤ nb) (hm : tot ≤ nb) (hnbZ : nb ≤ I.Zfront) :
    Sr2lnkrtTuFNumM I.lim.word I.lim.space I.Zfront (I.shape nE).nW tot nb (Wn L nc) (I.geo.nktNPos I.steps)
      (I.geo.nktNPos I.steps) I.Zfront (I.lim.space + 4000 * I.Zfront) (bldPS_WmW L nc) := by
  obtain ⟨hM2, hR, hWm, hWnN, hnWN, hpWn, hNx, hW1, hnW1⟩ := bldPS_base (om := om) H hnc hη S0
  have Ar := bldPS_arith (S := I.lim.space) hM2 rfl hWm hpWn hR hWnN hnWN
  exact ⟨hnW1, hnb, hdvn, hm, hnbZ, hNx.ge, hNx.le, hW1, le_rfl, Ar.1, Ar.2.1, Ar.2.2.1⟩

theorem bldPS_N2W (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (S0 : BldBStart I r μ' CLS nE nT) :
    Sr2lnkrtTuFNumM I.lim.word I.lim.space I.Zfront (I.shape nE).nW (I.shape nE).totW (finishNw (I.shape nE)) (Wn L nc)
      (I.geo.nktNPos I.steps) (I.geo.nktNPos I.steps) I.Zfront (I.lim.space + 4000 * I.Zfront) (bldPS_WmW L nc) :=
  have g := finishNw_ge (I.shape nE)
  bldPS_N2 (om := om) H hnc hη S0 g.1 g.2.1 g.2.2 (finish_nbs_le B H U hnc hη).1

theorem bldPS_N2N (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (S0 : BldBStart I r μ' CLS nE nT) :
    Sr2lnkrtTuFNumM I.lim.word I.lim.space I.Zfront (I.shape nE).nW (I.shape nE).totN (finishNn (I.shape nE)) (Wn L nc)
      (I.geo.nktNPos I.steps) (I.geo.nktNPos I.steps) I.Zfront (I.lim.space + 4000 * I.Zfront) (bldPS_WmW L nc) :=
  have g := finishNn_ge (I.shape nE)
  bldPS_N2 (om := om) H hnc hη S0 g.1 g.2.1 g.2.2 (finish_nbs_le B H U hnc hη).2

theorem bldPS_hMd1 (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) (S0 : BldBStart I r μ' CLS nE nT) :
    16 * (bldPS_WmW L nc + 2 ^ Wn L nc + I.geo.nktNPos I.steps + 4) + Wn L nc + I.lim.space + (I.shape nE).nW + 2 ≤
      I.lim.space + 4000 * I.Zfront := by
  obtain ⟨hM2, hR, hWm, hWnN, hnWN, hpWn, hNx, hW1, hnW1⟩ := bldPS_base (om := om) H hnc hη S0
  exact (bldPS_arith (S := I.lim.space) hM2 rfl hWm hpWn hR hWnN hnWN).2.2.2

/-- Every `dweV` value of the canonical decoder is `<= WmW`. -/
theorem bldPS_dwe_le (U : I.EdgeData μ' CLS nE nT) (nw nn : ℕ) :
    ∀ qf idx, (finishTm U nw nn).dweV qf idx ≤ bldPS_WmW L nc := by
  intro qf idx
  have hG : 0 < sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η I.N I.es) := by
    rw [sr2lnks_G]; exact hL.nb_pos
  exact sr2lnkrtTuAsASMT6_hwm (I.split.fp I.steps I.φ) (I.fam.pv I.π) U.lst hG
    (fun g hg k hk3 => bldWM_hWmd (I := I) g k hg hk3) _ _





/-- `htie1` of WB from the seed time and the record ties. -/
theorem bldPS_tieWb {Q : Sr2lnkrtTuAsTLFDat} {sg : Sr2lnkrtTuAsWP5aFree} {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ} {Dm : ℕ}
    {h : Sr2lnkrtTuHv} {Nn WmW : ℕ} (hQ : Q.tWb = fin2_tWb I nE CLS WmW) (hsg : sg = fin2_sg I)
    (hΛ : Λ = sr2lnkrtTuAsASMΛt L) (hks : ks = fun g => I.geo.ks g) (hDm : Dm = fin2_Dm I) (hh : h = rkH I nE CLS)
    (hNn : Nn = I.geo.nktNPos I.steps) :
    Q.tWb = sr2lnkrtTuWbTf (Wn L nc) Nn WmW Nn I.Zfront (sr2lnkrtTuAsASMT6_tT sg Λ ks Dm h Nn)
      (sr2lnkrtTuAsASMT6_tE sg Λ ks Dm h Nn) (sr2lnkrtTuAsASMT6_tP sg Λ ks Dm h Nn) := by
  subst hsg hΛ hks hDm hh hNn; exact hQ

/-- `htie1` of NB from the seed time and the record ties. -/
theorem bldPS_tieNb {Q : Sr2lnkrtTuAsTLFDat} {sg : Sr2lnkrtTuAsWP5aFree} {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ} {Dm : ℕ}
    {h : Sr2lnkrtTuHv} {Nn WmW Wm' w0 w1 w2 : ℕ} {wr0 wr1 wr2 : List ℕ} (hQ : Q.tNb = fin2_tNb I nE CLS WmW)
    (hsg : sg = fin2_sg I) (hΛ : Λ = sr2lnkrtTuAsASMΛt L) (hks : ks = fun g => I.geo.ks g) (hDm : Dm = fin2_Dm I)
    (hh : h = rkH I nE CLS) (hNn : Nn = I.geo.nktNPos I.steps)
    (hw0 : wr0 = wr L nc 0) (hw1 : wr1 = wr L nc 1) (hw2 : wr2 = wr L nc 2)
    (he0 : w0 = sr2lnkrfdWm L nc) (he1 : w1 = sr2lnkrfdWm L nc) (he2 : w2 = sr2lnkrfdWm L nc)
    (hWm' : Wm' = bldWM_Wm L nc) (hWn : sg.sig_WnT = Wn L nc) :
    Q.tNb = sr2lnkrtTuNbTf (Wn L nc) Nn WmW Nn I.Zfront (sr2lnkrtTuAsASMT6_tT sg Λ ks Dm h Nn)
      (sr2lnkrtTuAsASMT6_tE sg Λ ks Dm h Nn) (sr2lnkrtTuAsASMT6_tP sg Λ ks Dm h Nn)
      (sr2lnkrtTuNxMkT3 (15 * wr0.length + 30 * w0 + 200) (15 * wr1.length + 30 * w1 + 200)
        (15 * wr2.length + 30 * w2 + 200) Wm' sg.sig_WnT Nn) := by
  rw [hWn]; subst hsg hΛ hks hDm hh hNn hw0 hw1 hw2 he0 he1 he2 hWm'; exact hQ

variable {B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR : ℕ} {ex : ℕ → ℕ} {Q : Sr2lnkrtTuAsTLFDat}
  {tau qf : ℕ → ℕ} {Λ : Sr2lnkrexrL} {ks dg : ℕ → ℕ} {Dm : ℕ}

/-- **The WB stage record** at `Wn := Wn L nc`, `Wm := WmW` (`N2 hMd1 hwm` constructed). -/
def bldPS_KWb (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (S0 : BldBStart I r μ' CLS nE nT)
    (Rc : Sr2lnkrtTuAsASMBldRMRec I.lim (bldRX_H B0 (I.shape nE) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex)
      (I.shape nE) tau Q Λ ks dg Dm)
    (hNn : Rc.Nn = I.geo.nktNPos I.steps) (hnb : Q.nbW = finishNw (I.shape nE))
    (hdw : ∀ qf' idx, Q.dweV qf' idx ≤ bldPS_WmW L nc)
    (htie0 : ∀ τ < (I.shape nE).nT, ∀ ρ, ∀ j < (I.shape nE).nW, Q.wV qf τ ρ j = sr2lnkrtTuWbVf (Wn L nc) (fun τ => decide (Q.bv qf τ = 1))
      (bldRX_mT Rc.sg Λ ks dg (bldRX_H B0 (I.shape nE) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) (Q.xv qf) (Q.κv qf))
      (bldRX_mE Rc.sg Λ ks dg (bldRX_H B0 (I.shape nE) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) (Q.κv qf))
      (bldRX_mP Rc.sg Λ ks dg (bldRX_H B0 (I.shape nE) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) (Q.lv qf) (Q.k1 qf))
      (fun τ i => (Q.dweV qf) (qf τ * (I.shape nE).nW + i)) τ ρ j)
    (htie1 : Q.tWb = sr2lnkrtTuWbTf (Wn L nc) Rc.Nn (bldPS_WmW L nc) Rc.Nn I.Zfront
      (sr2lnkrtTuAsASMT6_tT Rc.sg Λ ks Dm (bldRX_H B0 (I.shape nE) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) Rc.Nn)
      (sr2lnkrtTuAsASMT6_tE Rc.sg Λ ks Dm (bldRX_H B0 (I.shape nE) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) Rc.Nn)
      (sr2lnkrtTuAsASMT6_tP Rc.sg Λ ks Dm (bldRX_H B0 (I.shape nE) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) Rc.Nn)) :
    Sr2lnkrtTuAsASMBldRXKWbR I.lim.word I.lim.space I.Zfront B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR
      (I.shape nE) ex I.lim Q tau qf Λ ks dg Dm Rc (Wn L nc) where
  Wm := bldPS_WmW L nc
  N2 := by rw [hNn, hnb]; exact bldPS_N2W (om := om) B H U hnc hη S0
  hMd1 := by rw [hNn]; exact bldPS_hMd1 (om := om) H hnc hη S0
  hwm := fun τ _ i _ => hdw qf _
  htie0 := htie0
  htie1 := htie1

/-- **The NB stage record** at `Wn := Wn L nc`, `Wm := WmW` (`N2 hMd1 hwm` constructed). -/
def bldPS_KNb (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (S0 : BldBStart I r μ' CLS nE nT)
    (Rc : Sr2lnkrtTuAsASMBldRMRec I.lim (bldRX_H B0 (I.shape nE) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex)
      (I.shape nE) tau Q Λ ks dg Dm)
    (hNn : Rc.Nn = I.geo.nktNPos I.steps) (hnb : Q.nbN = finishNn (I.shape nE))
    (hdw : ∀ qf' idx, Q.dweV qf' idx ≤ bldPS_WmW L nc)
    (htie0 : ∀ τ < (I.shape nE).nT, ∀ ρ, ∀ j < (I.shape nE).nW, Q.nV qf τ ρ j = sr2lnkrtTuNbVf (Wn L nc) (fun τ => decide (Q.bv qf τ = 1))
      (bldRX_mT Rc.sg Λ ks dg (bldRX_H B0 (I.shape nE) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) (Q.xv qf) (Q.κv qf))
      (bldRX_mE Rc.sg Λ ks dg (bldRX_H B0 (I.shape nE) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) (Q.κv qf))
      (bldRX_mP Rc.sg Λ ks dg (bldRX_H B0 (I.shape nE) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) (Q.lv qf) (Q.k1 qf))
      (bldRX_mR Rc.sg Λ ks (bldRX_H B0 (I.shape nE) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) Rc.wr0 Rc.wr1 Rc.wr2)
      (fun τ i => (Q.dweV qf) (qf τ * (I.shape nE).nW + i)) τ ρ j)
    (htie1 : Q.tNb = sr2lnkrtTuNbTf (Wn L nc) Rc.Nn (bldPS_WmW L nc) Rc.Nn I.Zfront
      (sr2lnkrtTuAsASMT6_tT Rc.sg Λ ks Dm (bldRX_H B0 (I.shape nE) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) Rc.Nn)
      (sr2lnkrtTuAsASMT6_tE Rc.sg Λ ks Dm (bldRX_H B0 (I.shape nE) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) Rc.Nn)
      (sr2lnkrtTuAsASMT6_tP Rc.sg Λ ks Dm (bldRX_H B0 (I.shape nE) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) Rc.Nn)
      (sr2lnkrtTuNxMkT3 (15 * Rc.wr0.length + 30 * Rc.w0 + 200) (15 * Rc.wr1.length + 30 * Rc.w1 + 200)
        (15 * Rc.wr2.length + 30 * Rc.w2 + 200) Rc.Wm Rc.sg.sig_WnT Rc.Nn)) :
    Sr2lnkrtTuAsASMBldRXKNbR I.lim.word I.lim.space I.Zfront B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR
      (I.shape nE) ex I.lim Q tau qf Λ ks dg Dm Rc (Wn L nc) where
  Wm := bldPS_WmW L nc
  N2 := by rw [hNn, hnb]; exact bldPS_N2N (om := om) B H U hnc hη S0
  hMd1 := by rw [hNn]; exact bldPS_hMd1 (om := om) H hnc hη S0
  hwm := fun τ _ i _ => hdw qf _
  htie0 := htie0
  htie1 := htie1


end
end Sr2lnkrtTuAsASMCase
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
# R5 piece callee: the final accumulation step (`ModSr2HubPieceCallAcc`)

Part of `sr2hb_pieceLib_done` (task (d)). Shared by both modes: once the masked full child
solutions `Lf` (duplicate-free, exactly `srListSolsMasked pc.child pc.childMask`) lie as five-word
records at `OUT ≥ SCR`, and memory below `SCR` is the piece call's entry memory `μp`,
`call iAcc […] ;; ret 0` adds `pc.val` to `ACC_*` (`sr2pcS4_ends`), so the tally memory is
`Sr2PlanMem … raw (acc + pc.val)`.

* `sr2pc_frozen_addr`: a cell that `InMem` reads (for every frozen memory) is not in the
  accumulator region `[tallyLo, NPIECES_CELL)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- A field of the `c`-th record (`0` out of range). -/
def sr2pcAt {α : Type*} (L : List α) (f : α → ℕ) (c : ℕ) : ℕ := (L[c]?.map f).getD 0

lemma sr2pcAt_of_lt {α : Type*} {L : List α} {f : α → ℕ} {c : ℕ} (h : c < L.length) :
    sr2pcAt L f c = f L[c] := by
  simp [sr2pcAt, List.getElem?_eq_getElem h]

/-- A cell whose value is fixed in every frozen memory lies outside the free tally region. -/
lemma sr2pc_frozen_addr {E : Sr2PlanEnv} {AUX_END : ℕ} {img : ℕ → ℤ} {a : ℕ} {c : ℤ}
    (hcell : ∀ μ, sr2hbFrozen E AUX_END img μ → μ a = c) :
    a < E.ctx.RAW_OUT - 3 * (E.x.n * E.x.n * 2 ^ E.B) ∨ E.ctx.NPIECES_CELL ≤ a ∨ AUX_END ≤ a := by
  by_contra hne
  simp only [not_or, not_lt, not_le] at hne
  have h1 := hcell img fun _ _ _ => rfl
  have h2 := hcell (Function.update img a (img a + 1)) fun b hb hb' => by
    have : b ≠ a := by rintro rfl; omega
    rw [Function.update_of_ne this]
  rw [Function.update_self] at h2
  omega

namespace Sr2HubPiece

variable {E : Sr2PlanEnv} {nPools : ℕ} {p : ℕ → Fin nPools} (pc : Sr2HubPiece E nPools p)


end Sr2HubPiece

end APSPResearch.Modular.SharedRows

end
end

section

set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
@[expose] public section
namespace APSPResearch.Modular.SharedRows
open Light
/-- **The wEdges package.** -/
theorem sr2lvkpa_ed_done : stub_pi% @sr2lvkpa_ed.stmt := by
  intro S L hL hset m har hF hlam hbd W hW hcap hproj
  obtain ⟨need, T, c0, d0, N0, hneed, hfit, hcost⟩ :=
    sr2lvkpa_edfit_done S L hL hset har hF hlam hbd W hW hcap hproj
  exact ⟨{ code := fun _ base => sr2lvkpaeCode L W m base
           c0 := c0, d0 := d0, T := T, need := need, hneed := hneed, cost := hcost, N0 := N0
           meets := fun η P base hη hηm hP c d hc hd =>
             sr2lvkpa_ed_meets hW har (hfit η hη hηm) P base hP c d hc hd }⟩
end APSPResearch.Modular.SharedRows

end
end

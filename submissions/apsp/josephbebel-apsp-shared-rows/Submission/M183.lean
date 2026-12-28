module

public import Submission.M144
public import Submission.M153
public import Submission.M174
public import Submission.M177
public import Submission.M178
public import Submission.M179
public import Submission.M180
public import Submission.M181
public import Submission.M182
public meta import Submission.M3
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


/-!
# BLDRA g: seventh shrink (done0 := bldRM_done; drops `r5_hmV` `r5_hmR`)

Agent BLDRA, 2026-12-24. `Sr2lnkrtTuAsASMBldRAgAt` = `BldRTAt` minus 25 derived = 26 residual. The tail's `done0` is the R1-level list
`bldRM_done` = `BldI_done0 ++ [REP] ++ S2B4Tabs` (no NL entry), NOT the 19 front stages: so the pin is now
`hd0 : Dt.done0 = bldRM_done I.B0 (I.shape nE) (I.roHx nE CLS) I.hT Dt.Q0d (BldI_qfc ..) I.bldBoff I.bldBpj Dt.rclB Dt.vofB Dt.inv0 Dt.jofv`.
## TABLE (delta to BldRAf)
| field | status | producer |
|---|---|---|
| `r5_hmV` `r5_hmR` | D | `bldRG_hmV/hmR`: the `S2B4Tabs` VOF/RCL entries (`rfl` after the pin) |
| `r4_hlow` | D | `bldRG_hlow` for `bldRM_done` (front via `ASMT4_hlow`, REP/B4 tables by unfolding Lay) |
| `hdn` (Fin) | R | now about `bldRM_done`; extra tables end `<= LayEnd <= ChAE` (`bldRG_hdn_extra`) |
| others | as BldRAf | |
-/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.defProp false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000

namespace APSPResearch.Modular.SharedRows

open Light Sr2lnkrexG

/-- Residual structure of the primed record (Ad): `BldRTAt` minus the derived fields. -/
structure Sr2lnkrtTuAsASMBldRAgAt
    {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
    (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv)
    {μ0 : ℕ → ℤ} (cfg : Sr2lnkrtTuAsNU1Cfg) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz)
    (csr : SrListCsr inst μ0) (ξ : ℕ → ZMod (2 ^ w)) (B0 pIn pOut nP : ℕ)
    (lst : List (Sr2lcEdge numR numJ nPv)) (qf off pj : ℕ → ℕ)
    (ER : List (Sr2lcEdge numR numJ nPv)) (xq : ℕ → Sr2lcEdge numR numJ nPv) (a1q : ℕ → ℕ) (PHa : ℕ)
    (vofB rclB : ℕ → ℕ → ℕ → ℕ)
    (lim : Limits) (P : Program) (d PB D E Zb : ℕ) (done0 : List Sr2lnkrtTuChATab)
    (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ) (pS pG : ℕ)
    (pl : Sr2lnkrtTuTLPl numR numJ nPv) (w8 : ℕ → ℕ → ℕ)
    (sg : Sr2lnkrtTuAsWP5aFree)
    (hb : ℕ)
    (phSrc : ℕ)
    (Wm : ℕ)
    (tF : ℕ)
    (w0 : ℕ)
    (w1 : ℕ)
    (w2 : ℕ)
    (Wc : ℕ)
    (φs : ℕ → ℕ → ℕ → ℕ → ℤ)
    (TUP : ℕ)
    (PH : ℕ)
    (POOL : ℕ)
    (EDG : ℕ)
    (CLS : ℕ)
    (nbc : ℕ)
    (END : ℕ)
    (cls : List (ℕ × List ℕ))
    (body : Stmt)
    (Eb : Stmt)
    (pdivB : Stmt)
    (ppvB : Stmt)
    (HE : List Stmt)
    (sp : Sr2lnkrtTuAsHSpec)
    (nl : ℕ)
    (ip : ℕ)
    (hbP : ℕ)
    (cn : ℕ → ℕ)
    (nE : ℕ)
    (nB : ℕ)
    (nI : ℕ)
    (nF : ℕ)
    (numJ2 : ℕ)
    (nPJ : ℕ)
    (nPv2 : ℕ)
    (nTg : ℕ)
    (m_dweV : ℕ → ℕ)
    (SZN : ℕ)
    (SZE : ℚ)
    (SZEe : ℚ)
    (SZC1 : ℝ)
    (SZC3 : ℝ)
    (SZC4 : ℝ)
    (SZnU : ℕ)
    (SZnSE : ℕ)
    (SZnSL : ℕ)
    (SZnEd : ℕ)
    (SZnPos : ℕ)
    (SZnGb : ℕ)
    (SZnUb : ℕ)
    (SZcapA : ℕ)
    (SZeRec : ℕ)
    : Type where
  d_Wd : Sr2lnkrtTuAsASMTWord Z t h nP lim Zb Λ ks pl w8 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2)
  d_sig_NT : Sr2lnkrtTuChAMkT lim.word Λ (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FT h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm h.nT pl.xv pl.κv (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0T (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1T (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_JT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WmT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_RmT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnT (Γ.nktNPos t) (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_XT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wmT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm0T (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm1T
  d_sig_NP : Sr2lnkrtTuChAMkT lim.word Λ (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FP h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm h.nT pl.lv pl.k1 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0P (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1P (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_JP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WmP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_RmP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnP (Γ.nktNPos t) (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_XP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wmP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm0P (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm1P
  d_sig_NE : Sr2lnkrtTuChAMkE lim.word Λ (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FE h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm h.nT pl.κv (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0E (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1E (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_HYE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_JE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WmE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_RmE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_ME (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnE (Γ.nktNPos t) (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_XE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wmE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm0E (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm1E (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wyE
  d_hvT : ∀ τ < h.nT, ∀ p < (Γ.nktNPos t), pl.sig.vT τ p = sr2lnkrtTuNxMkV ks (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnT Λ.G h.Kc p (sr2lnkrtTuNxTW0 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0T (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnT Λ.G h.Kc h.nTg h.nF h.nB (pl.xv τ) (pl.κv τ) dg p) (sr2lnkrtTuNxTW1 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1T (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FT Λ h.t h.Kc ks (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnT (pl.xv τ) p)
  d_hvP : ∀ τ < h.nT, ∀ p < (Γ.nktNPos t), pl.sig.vP τ p = sr2lnkrtTuNxMkV ks (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnP Λ.G h.Kc p (sr2lnkrtTuNxTW0 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0P (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnP Λ.G h.Kc h.nTg h.nF h.nB (pl.lv τ) (pl.k1 τ) dg p) (sr2lnkrtTuNxTW1 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1P (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FP Λ h.t h.Kc ks (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnP (pl.lv τ) p)
  d_hvE : ∀ τ < h.nT, ∀ p < (Γ.nktNPos t), pl.sig.vE τ p = sr2lnkrtTuNxMkV ks (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnE Λ.G h.Kc p (sr2lnkrtTuNxEW0 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0E (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnE Λ.G h.Kc h.nTg h.nF h.nB (pl.κv τ) dg p) (sr2lnkrtTuNxEW1 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1E (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_HYE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FE Λ h.t h.Kc ks (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnE (pl.κv τ) p)
  m_hmem : (sr2lnkrtTuLayDWE B0 z, z.nE * z.nW, m_dweV) ∈ done0
  m_hnW3 : z.nW = 3 * Z.nBlk t
  m_hAer : sr2lnkrtTuChAE B0 z ≤ pl.er.A
  m_hAen : sr2lnkrtTuChAE B0 z ≤ pl.en.A
  m_hWmd : ∀ g < sr2lnklG ent, ∀ k < 3, 2 ^ Γ.nktWd g k ≤ Wm + 1
  m_hSp : 16 * (Wm + 2 ^ sg.sig_WnT + Γ.nktNPos t + 4) + sg.sig_WnT + (h.DWE + pl.nE * h.nW) + 2 ≤ lim.space
  m_NR : Sr2lnkrtTuChAMkR lim.word Λ h.t h.Kc h.nB (sr2lnkrtTuAsASMT6_wr Γ 0) (sr2lnkrtTuAsASMT6_wr Γ 1) (sr2lnkrtTuAsASMT6_wr Γ 2) lim.space sg.sig_WnT (Γ.nktNPos t) Wm w0 w1 w2
  i_hw2Z : 2 ^ w ≤ Zb
  r5_hmP : pl.itm.PH = pl.ph.A
  r5_hrclLt : ∀ τ < h.nT, ∀ ρ < pl.lab.cR τ, ∀ g < pl.lab.nLab τ, (pl.lab.vOf τ ρ g).isSome → pl.lab.rcl τ ρ g < F.nCls
  r4_hHv : ∀ s, 3 ≤ s → s < sr2lnkrtTuLayK → sr2lnkrtTuHvf h 0 0 0 s ≤ lim.space + 4000 * Zb
  r4_hbv : ∀ q < pl.nE, pl.lab.eg (pl.xq q) ≤ pl.Bd ∧ (pl.F.cls ((pl.xq q).1, pl.π (pl.xq q).2.1)).val ≤ pl.Bd ∧ pl.lab.erow (pl.xq q) ≤ pl.Bd ∧ pl.lab.ename (pl.xq q) ≤ pl.Bd ∧ pl.a1q q ≤ pl.Bd ∧ h.DWE + q * h.nW ≤ lim.space ∧ pl.lab.cR (pl.lab.etup (pl.xq q)) ≤ pl.Bd ∧ pl.lab.cJ (pl.lab.etup (pl.xq q)) ≤ pl.Bd ∧ numR ≤ pl.Bd ∧ pl.nP ≤ pl.Bd ∧ numJ ≤ pl.Bd ∧ nPv ≤ pl.Bd ∧ h.nW ≤ pl.Bd
  r4_hnB : 16 * (8 * pl.nE + 10) ≤ pl.Bd
  x4_hsub : ∀ t' ∈ sr2lnkrtTuAsNU1Tabs h pl, t' ∈ done0
  x4_hE : sr2lnkrtTuAsPL1S0 B0 z done0 + sr2lnkrtTuAsTP2Total h (sr2lnkrtTuAsASMT4Pl0 Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB) + 1 ≤ E
  p_hnl : sp.nl = nl
  p_hsh : sp.tail.map (·.sh) = sr2lnkrtTuAsWP1dShs (sr2lnkrtTuAsASMTLBPar ent cfg pIn pOut)
  p_hDall : ∀ sh ∈ sr2lnkrtTuAsWP1dShs (sr2lnkrtTuAsASMTLBPar ent cfg pIn pOut), ∀ e ∈ sr2lnkrtTuAsWP1dExprs sh, 3 + sr2lnkrexDep e ≤ D
  o_O : Sr2lnkrtTuAsWP5bOut h numR numJ pl

namespace Sr2lnkrtTuAsASMCase
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}


variable (B0 : ℕ) (z : Sr2lnkrtTuSz) in
theorem bldRG_extra_ge :
    B0 + sr2lnkrtTuLayK ≤ sr2lnkrtTuLayREP B0 z ∧ B0 + sr2lnkrtTuLayK ≤ sr2lnkrtTuLayRCL B0 z ∧
    B0 + sr2lnkrtTuLayK ≤ sr2lnkrtTuLayVOF B0 z ∧ B0 + sr2lnkrtTuLayK ≤ sr2lnkrtTuLayINV B0 z ∧
    B0 + sr2lnkrtTuLayK ≤ sr2lnkrtTuLayJOF B0 z := by
  unfold sr2lnkrtTuLayJOF sr2lnkrtTuLayINV sr2lnkrtTuLayVOF sr2lnkrtTuLayRCL sr2lnkrtTuLayMKX sr2lnkrtTuLayMKT
    sr2lnkrtTuLayNB sr2lnkrtTuLayWB sr2lnkrtTuLayDWE sr2lnkrtTuLayCk1
    sr2lnkrtTuLayCd sr2lnkrtTuLayCl sr2lnkrtTuLayCb sr2lnkrtTuLayCk sr2lnkrtTuLayCx sr2lnkrtTuLayREP
    sr2lnkrtTuLayOJ sr2lnkrtTuLayON sr2lnkrtTuLayOW sr2lnkrtTuLayH
  generalize z.nE * z.nW = a
  generalize z.nW * z.totW = b
  generalize z.nI * z.totW = c
  generalize z.nW * z.totN = d
  omega

theorem bldRG_extra_end (B0 : ℕ) (z : Sr2lnkrtTuSz) :
    sr2lnkrtTuLayREP B0 z + (z.nT + 1) ≤ sr2lnkrtTuChAE B0 z ∧ sr2lnkrtTuLayRCL B0 z + z.nI * z.totW ≤ sr2lnkrtTuChAE B0 z ∧
    sr2lnkrtTuLayVOF B0 z + z.nI * z.totW ≤ sr2lnkrtTuChAE B0 z ∧ sr2lnkrtTuLayINV B0 z + z.nInv ≤ sr2lnkrtTuChAE B0 z ∧
    sr2lnkrtTuLayJOF B0 z + z.totJ ≤ sr2lnkrtTuChAE B0 z := by
  unfold sr2lnkrtTuChAE sr2lnkrtTuLayEnd sr2lnkrtTuLayJOF sr2lnkrtTuLayINV sr2lnkrtTuLayVOF sr2lnkrtTuLayRCL sr2lnkrtTuLayMKX sr2lnkrtTuLayMKT
    sr2lnkrtTuLayNB sr2lnkrtTuLayWB sr2lnkrtTuLayDWE sr2lnkrtTuLayCk1
    sr2lnkrtTuLayCd sr2lnkrtTuLayCl sr2lnkrtTuLayCb sr2lnkrtTuLayCk sr2lnkrtTuLayCx sr2lnkrtTuLayREP
    sr2lnkrtTuLayOJ sr2lnkrtTuLayON sr2lnkrtTuLayOW sr2lnkrtTuLayH
  generalize z.nE * z.nW = a
  generalize z.nW * z.totW = b
  generalize z.nI * z.totW = c
  generalize z.nW * z.totN = d
  omega

/-- The pin: the tail's `done0` is the R1-level list `bldRM_done`. -/
def bldRG_pin (Dt : Sr2lnkrtTuAsASMBldBData) (U : I.EdgeData μ' CLS nE nT) : Prop :=
  Dt.done0 = bldRM_done I.B0 (I.shape nE) (I.roHx nE CLS) I.hT Dt.Q0d
    (sr2lnkrtTuAsASMBldI_qfc U.tau (I.shape nE).nE (I.shape nE).nT) I.bldBoff I.bldBpj Dt.rclB Dt.vofB Dt.inv0 Dt.jofv

theorem bldRG_hlow (Dt : Sr2lnkrtTuAsASMBldBData) (U : I.EdgeData μ' CLS nE nT) (hd0 : bldRG_pin Dt U) :
    ∀ t' ∈ Dt.done0, I.B0 + sr2lnkrtTuLayK ≤ t'.1 := by
  intro t ht
  rw [hd0] at ht
  unfold bldRM_done sr2lnkrtTuAsASMS2B4Tabs at ht
  have hx := bldRG_extra_ge I.B0 (I.shape nE)
  have hw := bldRA_hlowWB I.B0 (I.shape nE)
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with (ht | rfl) | rfl | rfl | rfl | rfl
  · exact sr2lnkrtTuAsASMT4_hlow I.B0 (I.shape nE) (I.roHx nE CLS) I.hT Dt.Q0d _ hw.1 hw.2 t ht
  · exact hx.1
  · exact hx.2.1
  · exact hx.2.2.1
  · exact hx.2.2.2.1
  · exact hx.2.2.2.2


theorem bldRG_hmV (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData)
    (hd0 : bldRG_pin Dt U) :
    ((bldRPpl B H U Dt).itm.VOF, (bldRPpl B H U Dt).itm.nV, (bldRPpl B H U Dt).itm.vofv) ∈ Dt.done0 := by
  rw [hd0]
  unfold bldRM_done sr2lnkrtTuAsASMS2B4Tabs
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  right; right
  left
  rfl

theorem bldRG_hmR (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData)
    (hd0 : bldRG_pin Dt U) :
    ((bldRPpl B H U Dt).itm.RCL, (bldRPpl B H U Dt).itm.nR, (bldRPpl B H U Dt).itm.rclv) ∈ Dt.done0 := by
  rw [hd0]
  unfold bldRM_done sr2lnkrtTuAsASMS2B4Tabs
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  right; left
  rfl

/-- The residual at the single choice of data. -/
abbrev BldRAgAtI (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Dt : Sr2lnkrtTuAsASMBldBData) (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1) : Type :=
  Sr2lnkrtTuAsASMBldRAgAt I.split I.steps (I.split.fp I.steps I.φ) I.inst (I.fam.pv I.π) (I.fam.frame I.φ) Dt.cfg
    (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) (I.shape nE) (I.rtCsr B H μ1 hm) I.ξ I.B0 0 (L.np - 1) I.nP U.lst U.qf
    I.bldBoff I.bldBpj (I.bldBER nE U.xq) U.xq Dt.a1q (I.fullQ nE).phA Dt.vofB Dt.rclB I.lim I.P I.dp I.PB I.RPGBnd I.liveEnd I.Ztail
    Dt.done0 Dt.Λ Dt.ks Dt.dg Dt.Dm (sr2lnkrtTuAsWP1pS I.hT) (sr2lnkrtTuAsWP1pG I.hT) (bldRPpl B H U Dt) Dt.w8
    (bldMJ_sg L nc om I.lim.space I.Zfront) (I.hT) (I.PH) (sr2lnkreWm L nc) (sr2lnkrtTuAsQTDbT (Sr2lnkrtTuAsBldA.sg L nc om).sig_WnT (I.geo.nktNPos I.steps) (sr2lnkreWm L nc)) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreDn18WnC L nc) (I.geo.phis) (I.TUP) (I.PH) (I.POOL) (I.EDG) (CLS) (L.nb) (U.fin) ((I.fam.tups I.φ sr2lcξ0).map fun c => (c.pop, c.sig)) (A.body I.nl I.hb (sr2lnkrmNp L.nb 0)) (QE.body η I.nl (I.hb + 1) (sr2lnkrmNp L.nb 0)) (sr2lnkrtTuAsTDPDivBody (I.nl + 1) (I.nl + 2) I.nl) (sr2lnkrexBody 3 2 (I.nl + 1) (I.nl + 2) I.nl (sr2lnkrtTuAsWP3E L nc)) (QE.H η I.nl (I.hb + 1) (sr2lnkrmNp L.nb 0)) (A.sp I.nl) (I.nl) (I.i) (I.hb) (I.cn) (nE) (I.split.nBlk I.steps) (I.split.nTag I.steps / I.split.nFam I.steps) (I.split.nFam I.steps) (I.numJ) (I.nP) (I.PA) (I.split.nTag I.steps) (fun idx => sr2lnkrtTuAsTQwe I.split I.steps (I.split.fp I.steps I.φ) (I.fam.pv I.π) U.lst (idx / (3 * I.split.nBlk I.steps)) (idx % (3 * I.split.nBlk I.steps))) (I.N) (sr2lnkraE S L η I.N I.es) (sr2lnkraE S L η I.N I.es - (S.st (I.es.map (srExchRate I.N))).A - η) (24 * (sr2lnkrtTuAsSZM L nc η : ℝ)^6) (24 * (sr2lnkrtTuAsSZHM L nc η : ℝ)^6) (24 * (sr2lnkrtTuAsSZIM L nc η : ℝ)^7) (sr2lnkrtTuFiIB I.label I.label.nT) (sr2lnkrtTuFeRB I.label I.label.nT) (sr2lnkrtTuFeSB I.label I.label.nT) (nE) (I.geo.nktNPos I.steps) (L.nb) (sr2lnkrtTuFiIB I.label I.label.nT) (I.inst.capA) (sr2lnkrtTuFiIB I.label I.label.nT)



/-- **The residual of the primed TL'/BE'** over the canonical `Dt := bldRB_Dt`. -/
structure BldRAgFin (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData) : Type where
  hdn : ∀ t ∈ (bldRB_Dt B H U hnc hη tm sz F).done0, t.1 + t.2.1 ≤ sr2lnkrtTuChAE I.B0 (I.shape nE)
  hpos : 0 < nE
  hNc : sr2lnkrtTuAsWP4eS L nc η + 6 ≤ I.N
  hd0 : bldRG_pin (bldRB_Dt B H U hnc hη tm sz F) U
  RA : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), BldRAgAtI B H U (bldRB_Dt B H U hnc hη tm sz F) μ1 hm
  EA : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), RTEInAt B H U (bldRB_Dt B H U hnc hη tm sz F) μ1 hm
  hTfin : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), RTTfin B H U (bldRB_Dt B H U hnc hη tm sz F) μ1 hm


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
# BLDRA h: eighth shrink (derives `x4_hE`)

Agent BLDRA, 2026-12-24. `Sr2lnkrtTuAsASMBldRAhAt` = `BldRTAt` minus 26 derived = 25 residual (over `BldRAg`).
`x4_hE` = `Tight.placement` with `Tot := TP2Total` (`<= 82 Ztail` by `ASMT4_hTot`: the three real bounds `hZ0 hZ1 hZ0c` follow from `TP5Zc >= (9C+100) N^E`, `Y >= 2` (`bldRH_hZ`); the 13 ties on `T4Pl0` are `rfl`/simp, `hnG` is `sr2lnks_G`, `hitm` is `4 nU + 1 <= Zb` from `TP5_counts`).
The pin is still `bldRG_pin` (`done0 = bldRM_done ..`); `hdn` is still a field of the Fin.
## TABLE (delta to BldRAg)
| field | status | producer |
|---|---|---|
| `x4_hE` | D | `bldRH_hE` |
| others | as BldRAg | |
-/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.defProp false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000

namespace APSPResearch.Modular.SharedRows

open Light Sr2lnkrexG

/-- Residual structure of the primed record (Ad): `BldRTAt` minus the derived fields. -/
structure Sr2lnkrtTuAsASMBldRAhAt
    {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
    (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv)
    {μ0 : ℕ → ℤ} (cfg : Sr2lnkrtTuAsNU1Cfg) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz)
    (csr : SrListCsr inst μ0) (ξ : ℕ → ZMod (2 ^ w)) (B0 pIn pOut nP : ℕ)
    (lst : List (Sr2lcEdge numR numJ nPv)) (qf off pj : ℕ → ℕ)
    (ER : List (Sr2lcEdge numR numJ nPv)) (xq : ℕ → Sr2lcEdge numR numJ nPv) (a1q : ℕ → ℕ) (PHa : ℕ)
    (vofB rclB : ℕ → ℕ → ℕ → ℕ)
    (lim : Limits) (P : Program) (d PB D E Zb : ℕ) (done0 : List Sr2lnkrtTuChATab)
    (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ) (pS pG : ℕ)
    (pl : Sr2lnkrtTuTLPl numR numJ nPv) (w8 : ℕ → ℕ → ℕ)
    (sg : Sr2lnkrtTuAsWP5aFree)
    (hb : ℕ)
    (phSrc : ℕ)
    (Wm : ℕ)
    (tF : ℕ)
    (w0 : ℕ)
    (w1 : ℕ)
    (w2 : ℕ)
    (Wc : ℕ)
    (φs : ℕ → ℕ → ℕ → ℕ → ℤ)
    (TUP : ℕ)
    (PH : ℕ)
    (POOL : ℕ)
    (EDG : ℕ)
    (CLS : ℕ)
    (nbc : ℕ)
    (END : ℕ)
    (cls : List (ℕ × List ℕ))
    (body : Stmt)
    (Eb : Stmt)
    (pdivB : Stmt)
    (ppvB : Stmt)
    (HE : List Stmt)
    (sp : Sr2lnkrtTuAsHSpec)
    (nl : ℕ)
    (ip : ℕ)
    (hbP : ℕ)
    (cn : ℕ → ℕ)
    (nE : ℕ)
    (nB : ℕ)
    (nI : ℕ)
    (nF : ℕ)
    (numJ2 : ℕ)
    (nPJ : ℕ)
    (nPv2 : ℕ)
    (nTg : ℕ)
    (m_dweV : ℕ → ℕ)
    (SZN : ℕ)
    (SZE : ℚ)
    (SZEe : ℚ)
    (SZC1 : ℝ)
    (SZC3 : ℝ)
    (SZC4 : ℝ)
    (SZnU : ℕ)
    (SZnSE : ℕ)
    (SZnSL : ℕ)
    (SZnEd : ℕ)
    (SZnPos : ℕ)
    (SZnGb : ℕ)
    (SZnUb : ℕ)
    (SZcapA : ℕ)
    (SZeRec : ℕ)
    : Type where
  d_Wd : Sr2lnkrtTuAsASMTWord Z t h nP lim Zb Λ ks pl w8 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2)
  d_sig_NT : Sr2lnkrtTuChAMkT lim.word Λ (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FT h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm h.nT pl.xv pl.κv (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0T (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1T (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_JT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WmT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_RmT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnT (Γ.nktNPos t) (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_XT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wmT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm0T (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm1T
  d_sig_NP : Sr2lnkrtTuChAMkT lim.word Λ (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FP h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm h.nT pl.lv pl.k1 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0P (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1P (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_JP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WmP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_RmP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnP (Γ.nktNPos t) (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_XP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wmP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm0P (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm1P
  d_sig_NE : Sr2lnkrtTuChAMkE lim.word Λ (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FE h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm h.nT pl.κv (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0E (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1E (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_HYE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_JE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WmE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_RmE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_ME (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnE (Γ.nktNPos t) (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_XE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wmE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm0E (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm1E (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wyE
  d_hvT : ∀ τ < h.nT, ∀ p < (Γ.nktNPos t), pl.sig.vT τ p = sr2lnkrtTuNxMkV ks (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnT Λ.G h.Kc p (sr2lnkrtTuNxTW0 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0T (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnT Λ.G h.Kc h.nTg h.nF h.nB (pl.xv τ) (pl.κv τ) dg p) (sr2lnkrtTuNxTW1 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1T (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FT Λ h.t h.Kc ks (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnT (pl.xv τ) p)
  d_hvP : ∀ τ < h.nT, ∀ p < (Γ.nktNPos t), pl.sig.vP τ p = sr2lnkrtTuNxMkV ks (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnP Λ.G h.Kc p (sr2lnkrtTuNxTW0 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0P (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnP Λ.G h.Kc h.nTg h.nF h.nB (pl.lv τ) (pl.k1 τ) dg p) (sr2lnkrtTuNxTW1 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1P (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FP Λ h.t h.Kc ks (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnP (pl.lv τ) p)
  d_hvE : ∀ τ < h.nT, ∀ p < (Γ.nktNPos t), pl.sig.vE τ p = sr2lnkrtTuNxMkV ks (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnE Λ.G h.Kc p (sr2lnkrtTuNxEW0 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0E (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnE Λ.G h.Kc h.nTg h.nF h.nB (pl.κv τ) dg p) (sr2lnkrtTuNxEW1 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1E (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_HYE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FE Λ h.t h.Kc ks (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnE (pl.κv τ) p)
  m_hmem : (sr2lnkrtTuLayDWE B0 z, z.nE * z.nW, m_dweV) ∈ done0
  m_hnW3 : z.nW = 3 * Z.nBlk t
  m_hAer : sr2lnkrtTuChAE B0 z ≤ pl.er.A
  m_hAen : sr2lnkrtTuChAE B0 z ≤ pl.en.A
  m_hWmd : ∀ g < sr2lnklG ent, ∀ k < 3, 2 ^ Γ.nktWd g k ≤ Wm + 1
  m_hSp : 16 * (Wm + 2 ^ sg.sig_WnT + Γ.nktNPos t + 4) + sg.sig_WnT + (h.DWE + pl.nE * h.nW) + 2 ≤ lim.space
  m_NR : Sr2lnkrtTuChAMkR lim.word Λ h.t h.Kc h.nB (sr2lnkrtTuAsASMT6_wr Γ 0) (sr2lnkrtTuAsASMT6_wr Γ 1) (sr2lnkrtTuAsASMT6_wr Γ 2) lim.space sg.sig_WnT (Γ.nktNPos t) Wm w0 w1 w2
  i_hw2Z : 2 ^ w ≤ Zb
  r5_hmP : pl.itm.PH = pl.ph.A
  r5_hrclLt : ∀ τ < h.nT, ∀ ρ < pl.lab.cR τ, ∀ g < pl.lab.nLab τ, (pl.lab.vOf τ ρ g).isSome → pl.lab.rcl τ ρ g < F.nCls
  r4_hHv : ∀ s, 3 ≤ s → s < sr2lnkrtTuLayK → sr2lnkrtTuHvf h 0 0 0 s ≤ lim.space + 4000 * Zb
  r4_hbv : ∀ q < pl.nE, pl.lab.eg (pl.xq q) ≤ pl.Bd ∧ (pl.F.cls ((pl.xq q).1, pl.π (pl.xq q).2.1)).val ≤ pl.Bd ∧ pl.lab.erow (pl.xq q) ≤ pl.Bd ∧ pl.lab.ename (pl.xq q) ≤ pl.Bd ∧ pl.a1q q ≤ pl.Bd ∧ h.DWE + q * h.nW ≤ lim.space ∧ pl.lab.cR (pl.lab.etup (pl.xq q)) ≤ pl.Bd ∧ pl.lab.cJ (pl.lab.etup (pl.xq q)) ≤ pl.Bd ∧ numR ≤ pl.Bd ∧ pl.nP ≤ pl.Bd ∧ numJ ≤ pl.Bd ∧ nPv ≤ pl.Bd ∧ h.nW ≤ pl.Bd
  r4_hnB : 16 * (8 * pl.nE + 10) ≤ pl.Bd
  x4_hsub : ∀ t' ∈ sr2lnkrtTuAsNU1Tabs h pl, t' ∈ done0
  p_hnl : sp.nl = nl
  p_hsh : sp.tail.map (·.sh) = sr2lnkrtTuAsWP1dShs (sr2lnkrtTuAsASMTLBPar ent cfg pIn pOut)
  p_hDall : ∀ sh ∈ sr2lnkrtTuAsWP1dShs (sr2lnkrtTuAsASMTLBPar ent cfg pIn pOut), ∀ e ∈ sr2lnkrtTuAsWP1dExprs sh, 3 + sr2lnkrexDep e ≤ D
  o_O : Sr2lnkrtTuAsWP5bOut h numR numJ pl

theorem bldRH_hZ {C1 C3 C4 : ℝ} {N : ℕ} {E : ℚ} (h1 : 0 ≤ C1) (h3 : 0 ≤ C3) (h4 : 0 ≤ C4) (hN : 1 ≤ N) (hE : 0 ≤ E) :
    16 * sr2lcPow C4 0 N E ≤ ((sr2lnkrtTuAsTP5Zc (C1 + C3 + C4) N E * sr2lnkrtTuAsTP5Y N : ℕ) : ℝ) ∧
    sr2lcPow C4 1 N E ≤ ((sr2lnkrtTuAsTP5Zc (C1 + C3 + C4) N E * sr2lnkrtTuAsTP5Y N : ℕ) : ℝ) ∧
    sr2lcPow C3 0 N E ≤ ((sr2lnkrtTuAsTP5Zc (C1 + C3 + C4) N E * sr2lnkrtTuAsTP5Y N : ℕ) : ℝ) := by
  have hp : (1 : ℝ) ≤ (N : ℝ) ^ ((E : ℚ) : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hN) (by exact_mod_cast hE)
  have hL : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hY := (sr2lnkrtTuAsTP5_logY hN).1
  have hY2 : (2 : ℝ) ≤ (sr2lnkrtTuAsTP5Y N : ℝ) := by
    have : 2 ≤ sr2lnkrtTuAsTP5Y N := by unfold sr2lnkrtTuAsTP5Y; omega
    exact_mod_cast this
  have hZ : (9 * (C1 + C3 + C4) + 100) * (N : ℝ) ^ ((E : ℚ) : ℝ) ≤ (sr2lnkrtTuAsTP5Zc (C1 + C3 + C4) N E : ℝ) := Nat.le_ceil _
  push_cast
  unfold sr2lcPow
  generalize (N : ℝ) ^ ((E : ℚ) : ℝ) = p at hp hZ ⊢
  generalize (sr2lnkrtTuAsTP5Zc (C1 + C3 + C4) N E : ℝ) = Z at hZ ⊢
  generalize (sr2lnkrtTuAsTP5Y N : ℝ) = Y at hY hY2 ⊢
  have hZp : 0 ≤ Z := by nlinarith
  have hZY : 2 * Z ≤ Z * Y := by nlinarith
  have a : C4 * p ≤ Z := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · simp; nlinarith
  · simp; nlinarith
  · simp; nlinarith


namespace Sr2lnkrtTuAsASMCase
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}


theorem bldRH_hE (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Dt : Sr2lnkrtTuAsASMBldBData) (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1)
    (S0 : BldBStart I r μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (hdn : ∀ t ∈ Dt.done0, t.1 + t.2.1 ≤ sr2lnkrtTuChAE I.B0 (I.shape nE)) :
    sr2lnkrtTuAsPL1S0 I.B0 (I.shape nE) Dt.done0 + sr2lnkrtTuAsTP2Total (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE)))
      (sr2lnkrtTuAsASMT4Pl0 I.split I.steps (I.split.fp I.steps I.φ) I.inst (I.fam.pv I.π) (I.fam.frame I.φ) Dt.cfg
        (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) (I.shape nE) (I.rtCsr B H μ1 hm) I.ξ I.B0 0 (L.np - 1) I.nP U.lst U.qf
        I.bldBoff I.bldBpj (I.bldBER nE U.xq) U.xq Dt.a1q (I.fullQ nE).phA Dt.vofB Dt.rclB) + 1 ≤ I.liveEnd := by
  have hZ := bldRH_hZ (C1 := 24 * (sr2lnkrtTuAsSZM L nc η : ℝ)^6) (C3 := 24 * (sr2lnkrtTuAsSZHM L nc η : ℝ)^6)
    (C4 := 24 * (sr2lnkrtTuAsSZIM L nc η : ℝ)^7) (N := I.N) (E := sr2lnkraE S L η I.N I.es) (by positivity) (by positivity)
    (by positivity) H.hNall.2.2.2 (sr2lnkrtTuAsWP4e_E_bounds hset hF hη H.pre.dom).1
  have hz : (I.Zb : ℝ) ≤ I.Ztail := by exact_mod_cast I.count_le_tail
  have hT := sr2lnkrtTuAsASMT4_hTot (N := I.N) (Zb := I.Ztail) (h := I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE)))
    (pl0 := sr2lnkrtTuAsASMT4Pl0 I.split I.steps (I.split.fp I.steps I.φ) I.inst (I.fam.pv I.π) (I.fam.frame I.φ) Dt.cfg
        (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) (I.shape nE) (I.rtCsr B H μ1 hm) I.ξ I.B0 0 (L.np - 1) I.nP U.lst U.qf
        I.bldBoff I.bldBpj (I.bldBER nE U.xq) U.xq Dt.a1q (I.fullQ nE).phA Dt.vofB Dt.rclB)
    (z := I.shape nE) S0.tight (hZ.1.trans hz) (hZ.2.1.trans hz) (hZ.2.2.trans hz) ?hz ?hnE ?hnG ?hnLm ?hcEI ?hcLV ?hcPH ?hcLO ?hox ?hst ?hhd ?hitm
  on_goal 1 =>
    have hp := (S0.tight.placement H U hset hF hnc hη Dt.done0 hdn hT).2
    have he : I.liveEnd = I.EDG - 1 := rfl
    omega
  all_goals (try simp only [sr2lnkrtTuAsASMT4Pl0, sr2lnkrtTuAsPL1Pl0, sr2lnkrtTuAsNU1Pl00, sr2lnkrtTuAsPL1Pl, sr2lnkrtTuAsTP2Place])
  case hz => first | rfl | (simp [Sr2lnkrtTuAsASMCase.bldRPh, sr2lnkrtTuLayHv]; done) | skip
  case hnE => exact le_rfl
  case hnG => first | exact (sr2lnks_G ..).le | skip
  case hnLm => first | exact le_rfl | exact I.nI_eq.le | (simp [Sr2lnkrtTuAsASMCase.bldRPh, Sr2lnkrtTuAsASMCase.shape, sr2lnkrtTuAsTP17z, sr2lnkrtTuLayHv]; done) | skip
  case hcEI => first | exact le_rfl | skip
  case hcLV => first | exact le_rfl | skip
  case hcPH => first | rfl | skip
  case hhd => first | (simp [sr2lnkrtTuSrHd]; done) | skip
  case hitm =>
    have T := S0.tight
    unfold Tight at T
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cnU,_⟩ :=
      sr2lnkrtTuAsTP5_counts H.hNall.2.2.2 (sr2lnkrtTuAsWP4e_E_bounds hset hF hη H.pre.dom).1
        (by positivity) (by positivity) (by positivity) T
    have h1 : 4 * sr2lnkrtTuFiIB I.label I.label.nT + 1 ≤ I.Zb := cnU
    exact (show sr2lnkrtTuFiIB I.label I.label.nT ≤ I.Zb by omega).trans I.count_le_tail


/-- The residual at the single choice of data. -/
abbrev BldRAhAtI (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Dt : Sr2lnkrtTuAsASMBldBData) (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1) : Type :=
  Sr2lnkrtTuAsASMBldRAhAt I.split I.steps (I.split.fp I.steps I.φ) I.inst (I.fam.pv I.π) (I.fam.frame I.φ) Dt.cfg
    (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) (I.shape nE) (I.rtCsr B H μ1 hm) I.ξ I.B0 0 (L.np - 1) I.nP U.lst U.qf
    I.bldBoff I.bldBpj (I.bldBER nE U.xq) U.xq Dt.a1q (I.fullQ nE).phA Dt.vofB Dt.rclB I.lim I.P I.dp I.PB I.RPGBnd I.liveEnd I.Ztail
    Dt.done0 Dt.Λ Dt.ks Dt.dg Dt.Dm (sr2lnkrtTuAsWP1pS I.hT) (sr2lnkrtTuAsWP1pG I.hT) (bldRPpl B H U Dt) Dt.w8
    (bldMJ_sg L nc om I.lim.space I.Zfront) (I.hT) (I.PH) (sr2lnkreWm L nc) (sr2lnkrtTuAsQTDbT (Sr2lnkrtTuAsBldA.sg L nc om).sig_WnT (I.geo.nktNPos I.steps) (sr2lnkreWm L nc)) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreDn18WnC L nc) (I.geo.phis) (I.TUP) (I.PH) (I.POOL) (I.EDG) (CLS) (L.nb) (U.fin) ((I.fam.tups I.φ sr2lcξ0).map fun c => (c.pop, c.sig)) (A.body I.nl I.hb (sr2lnkrmNp L.nb 0)) (QE.body η I.nl (I.hb + 1) (sr2lnkrmNp L.nb 0)) (sr2lnkrtTuAsTDPDivBody (I.nl + 1) (I.nl + 2) I.nl) (sr2lnkrexBody 3 2 (I.nl + 1) (I.nl + 2) I.nl (sr2lnkrtTuAsWP3E L nc)) (QE.H η I.nl (I.hb + 1) (sr2lnkrmNp L.nb 0)) (A.sp I.nl) (I.nl) (I.i) (I.hb) (I.cn) (nE) (I.split.nBlk I.steps) (I.split.nTag I.steps / I.split.nFam I.steps) (I.split.nFam I.steps) (I.numJ) (I.nP) (I.PA) (I.split.nTag I.steps) (fun idx => sr2lnkrtTuAsTQwe I.split I.steps (I.split.fp I.steps I.φ) (I.fam.pv I.π) U.lst (idx / (3 * I.split.nBlk I.steps)) (idx % (3 * I.split.nBlk I.steps))) (I.N) (sr2lnkraE S L η I.N I.es) (sr2lnkraE S L η I.N I.es - (S.st (I.es.map (srExchRate I.N))).A - η) (24 * (sr2lnkrtTuAsSZM L nc η : ℝ)^6) (24 * (sr2lnkrtTuAsSZHM L nc η : ℝ)^6) (24 * (sr2lnkrtTuAsSZIM L nc η : ℝ)^7) (sr2lnkrtTuFiIB I.label I.label.nT) (sr2lnkrtTuFeRB I.label I.label.nT) (sr2lnkrtTuFeSB I.label I.label.nT) (nE) (I.geo.nktNPos I.steps) (L.nb) (sr2lnkrtTuFiIB I.label I.label.nT) (I.inst.capA) (sr2lnkrtTuFiIB I.label I.label.nT)



/-- **The residual of the primed TL'/BE'** over the canonical `Dt := bldRB_Dt`. -/
structure BldRAhFin (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData) : Type where
  hdn : ∀ t ∈ (bldRB_Dt B H U hnc hη tm sz F).done0, t.1 + t.2.1 ≤ sr2lnkrtTuChAE I.B0 (I.shape nE)
  hpos : 0 < nE
  hNc : sr2lnkrtTuAsWP4eS L nc η + 6 ≤ I.N
  hd0 : bldRG_pin (bldRB_Dt B H U hnc hη tm sz F) U
  RA : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), BldRAhAtI B H U (bldRB_Dt B H U hnc hη tm sz F) μ1 hm
  EA : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), RTEInAt B H U (bldRB_Dt B H U hnc hη tm sz F) μ1 hm
  hTfin : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), RTTfin B H U (bldRB_Dt B H U hnc hη tm sz F) μ1 hm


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
# BLDRA i: ninth shrink (derives `r4_hHv`)

Agent BLDRA, 2026-12-24. `r4_hHv` = `ASMT4_hHv` with `S := lim.space + 4000 Ztail`: the 32 named header fields come from
`Loaded.numerics` (`FNum`, front counts `<= Zfront <= Ztail`, addresses `<= space`), `bldRPG_top` (`RPGPh`), `ASMF_lay_le`; the 64 `ex` slots from
`bldRI_exle` (a bound-version of `ASMP_hbEx`: every `TDQEx` slot `<= PB + 500 Y < space`; slots 6, 7, 54 of `WP1cEx` direct;
slots 13 14 16 17 = `pO TS EI ED` from `hNc`, `H.hblw`) and `Loaded.p` (`FResP`: `A B` and the address facts).
New hypothesis for the Fin: `hAd : addressThreshold L nc <= I.N` (`Neu` contains `addressThreshold`).
-/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000

namespace APSPResearch.Modular.SharedRows
open Light Sr2lnkrexG

theorem bldRI_exle {PB Y N nE EDG CLS nI nP pO : ℕ} {q : Sr2lnkrtTuAsTDQTIn}
    {u : Sr2lnkrtTuAsTDQUIn}
    (A : Sr2lnkrtTuAsASMPAd q u Y) (B : Sr2lnkrtTuAsASMPQB q u PB Y) (hY : 1 ≤ Y)
    (hN : N ≤ Y) (hnE : nE ≤ Y) (hEDG : EDG ≤ PB) (hCLS : CLS ≤ PB) (hnI : nI ≤ Y) (hnP : nP ≤ Y)
    (hOJ : q.OJ ≤ PB) (hJOF : q.JOF ≤ PB) (hVOF : q.VOF ≤ PB) (hRCL : q.RCL ≤ PB) (hEnd : q.End ≤ PB)
    (hEO : q.EO + q.numR ≤ PB) (hPH : q.PH ≤ PB) (hLO : q.LO ≤ PB) (hLV : q.LV ≤ PB)
    (hDD : q.DD ≤ PB + 500 * Y) (hnJ : q.numJ ≤ Y) (hcZ : q.cZ ≤ Y) (hRJ : q.numRJ ≤ Y) (hR : q.numR ≤ Y)
    (hnGc : q.nGc ≤ Y) (hpO : pO ≤ PB + 500 * Y) (hTS : q.TS ≤ PB) (hEI : q.EI ≤ PB) (hED : q.ED ≤ PB) :
    ∀ i, sr2lnkrtTuAsTDQEx N nE EDG CLS nI nP pO q u i ≤ PB + 500 * Y := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25⟩ := A
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30⟩ := B
  intro i
  unfold sr2lnkrtTuAsTDQEx
  by_cases c0 : i = 0
  · rw [if_pos c0]; omega
  rw [if_neg c0]
  by_cases c1 : i = 1
  · rw [if_pos c1]; omega
  rw [if_neg c1]
  by_cases c2 : i = 2
  · rw [if_pos c2]; omega
  rw [if_neg c2]
  by_cases c3 : i = 3
  · rw [if_pos c3]; omega
  rw [if_neg c3]
  by_cases c4 : i = 4
  · rw [if_pos c4]; omega
  rw [if_neg c4]
  by_cases c5 : i = 13
  · rw [if_pos c5]; omega
  rw [if_neg c5]
  by_cases c6 : i = 29
  · rw [if_pos c6]; omega
  rw [if_neg c6]
  by_cases c7 : i = 5
  · rw [if_pos c7]; omega
  rw [if_neg c7]
  by_cases c8 : i = 6
  · rw [if_pos c8]; omega
  rw [if_neg c8]
  by_cases c9 : i = 7
  · rw [if_pos c9]; omega
  rw [if_neg c9]
  by_cases c10 : i = 8
  · rw [if_pos c10]; omega
  rw [if_neg c10]
  by_cases c11 : i = 9
  · rw [if_pos c11]; omega
  rw [if_neg c11]
  by_cases c12 : i = 10
  · rw [if_pos c12]; omega
  rw [if_neg c12]
  by_cases c13 : i = 11
  · rw [if_pos c13]; omega
  rw [if_neg c13]
  by_cases c14 : i = 14
  · rw [if_pos c14]; omega
  rw [if_neg c14]
  by_cases c15 : i = 15
  · rw [if_pos c15]; omega
  rw [if_neg c15]
  by_cases c16 : i = 16
  · rw [if_pos c16]; omega
  rw [if_neg c16]
  by_cases c17 : i = 17
  · rw [if_pos c17]; omega
  rw [if_neg c17]
  by_cases c18 : i = 18
  · rw [if_pos c18]; omega
  rw [if_neg c18]
  by_cases c19 : i = 19
  · rw [if_pos c19]; omega
  rw [if_neg c19]
  by_cases c20 : i = 20
  · rw [if_pos c20]; omega
  rw [if_neg c20]
  by_cases c21 : i = 21
  · rw [if_pos c21]; omega
  rw [if_neg c21]
  by_cases c22 : i = 22
  · rw [if_pos c22]; omega
  rw [if_neg c22]
  by_cases c23 : i = 23
  · rw [if_pos c23]; omega
  rw [if_neg c23]
  by_cases c24 : i = 24
  · rw [if_pos c24]; omega
  rw [if_neg c24]
  by_cases c25 : i = 25
  · rw [if_pos c25]; omega
  rw [if_neg c25]
  by_cases c26 : i = 26
  · rw [if_pos c26]; omega
  rw [if_neg c26]
  by_cases c27 : i = 27
  · rw [if_pos c27]; omega
  rw [if_neg c27]
  by_cases c28 : i = 28
  · rw [if_pos c28]; omega
  rw [if_neg c28]
  by_cases c29 : i = 41
  · rw [if_pos c29]; omega
  rw [if_neg c29]
  by_cases c30 : i = 42
  · rw [if_pos c30]; omega
  rw [if_neg c30]
  by_cases c31 : i = 43
  · rw [if_pos c31]; omega
  rw [if_neg c31]
  by_cases c32 : i = 44
  · rw [if_pos c32]; omega
  rw [if_neg c32]
  by_cases c33 : i = 45
  · rw [if_pos c33]; omega
  rw [if_neg c33]
  by_cases c34 : i = 46
  · rw [if_pos c34]; omega
  rw [if_neg c34]
  by_cases c35 : i = 37
  · rw [if_pos c35]; omega
  rw [if_neg c35]
  by_cases c36 : i = 47
  · rw [if_pos c36]; omega
  rw [if_neg c36]
  by_cases c37 : i = 48
  · rw [if_pos c37]; omega
  rw [if_neg c37]
  by_cases c38 : i = 49
  · rw [if_pos c38]; omega
  rw [if_neg c38]
  by_cases c39 : i = 50
  · rw [if_pos c39]; omega
  rw [if_neg c39]
  by_cases c40 : i = 51
  · rw [if_pos c40]; omega
  rw [if_neg c40]
  by_cases c41 : i = 52
  · rw [if_pos c41]; omega
  rw [if_neg c41]
  by_cases c42 : i = 53
  · rw [if_pos c42]; omega
  rw [if_neg c42]
  omega



/-- Residual structure of the primed record (Ad): `BldRTAt` minus the derived fields. -/
structure Sr2lnkrtTuAsASMBldRAiAt
    {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
    (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv)
    {μ0 : ℕ → ℤ} (cfg : Sr2lnkrtTuAsNU1Cfg) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz)
    (csr : SrListCsr inst μ0) (ξ : ℕ → ZMod (2 ^ w)) (B0 pIn pOut nP : ℕ)
    (lst : List (Sr2lcEdge numR numJ nPv)) (qf off pj : ℕ → ℕ)
    (ER : List (Sr2lcEdge numR numJ nPv)) (xq : ℕ → Sr2lcEdge numR numJ nPv) (a1q : ℕ → ℕ) (PHa : ℕ)
    (vofB rclB : ℕ → ℕ → ℕ → ℕ)
    (lim : Limits) (P : Program) (d PB D E Zb : ℕ) (done0 : List Sr2lnkrtTuChATab)
    (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ) (pS pG : ℕ)
    (pl : Sr2lnkrtTuTLPl numR numJ nPv) (w8 : ℕ → ℕ → ℕ)
    (sg : Sr2lnkrtTuAsWP5aFree)
    (hb : ℕ)
    (phSrc : ℕ)
    (Wm : ℕ)
    (tF : ℕ)
    (w0 : ℕ)
    (w1 : ℕ)
    (w2 : ℕ)
    (Wc : ℕ)
    (φs : ℕ → ℕ → ℕ → ℕ → ℤ)
    (TUP : ℕ)
    (PH : ℕ)
    (POOL : ℕ)
    (EDG : ℕ)
    (CLS : ℕ)
    (nbc : ℕ)
    (END : ℕ)
    (cls : List (ℕ × List ℕ))
    (body : Stmt)
    (Eb : Stmt)
    (pdivB : Stmt)
    (ppvB : Stmt)
    (HE : List Stmt)
    (sp : Sr2lnkrtTuAsHSpec)
    (nl : ℕ)
    (ip : ℕ)
    (hbP : ℕ)
    (cn : ℕ → ℕ)
    (nE : ℕ)
    (nB : ℕ)
    (nI : ℕ)
    (nF : ℕ)
    (numJ2 : ℕ)
    (nPJ : ℕ)
    (nPv2 : ℕ)
    (nTg : ℕ)
    (m_dweV : ℕ → ℕ)
    (SZN : ℕ)
    (SZE : ℚ)
    (SZEe : ℚ)
    (SZC1 : ℝ)
    (SZC3 : ℝ)
    (SZC4 : ℝ)
    (SZnU : ℕ)
    (SZnSE : ℕ)
    (SZnSL : ℕ)
    (SZnEd : ℕ)
    (SZnPos : ℕ)
    (SZnGb : ℕ)
    (SZnUb : ℕ)
    (SZcapA : ℕ)
    (SZeRec : ℕ)
    : Type where
  d_Wd : Sr2lnkrtTuAsASMTWord Z t h nP lim Zb Λ ks pl w8 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2)
  d_sig_NT : Sr2lnkrtTuChAMkT lim.word Λ (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FT h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm h.nT pl.xv pl.κv (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0T (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1T (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_JT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WmT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_RmT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnT (Γ.nktNPos t) (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_XT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wmT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm0T (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm1T
  d_sig_NP : Sr2lnkrtTuChAMkT lim.word Λ (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FP h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm h.nT pl.lv pl.k1 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0P (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1P (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_JP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WmP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_RmP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnP (Γ.nktNPos t) (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_XP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wmP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm0P (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm1P
  d_sig_NE : Sr2lnkrtTuChAMkE lim.word Λ (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FE h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm h.nT pl.κv (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0E (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1E (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_HYE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_JE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WmE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_RmE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_ME (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnE (Γ.nktNPos t) (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_XE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wmE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm0E (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm1E (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wyE
  d_hvT : ∀ τ < h.nT, ∀ p < (Γ.nktNPos t), pl.sig.vT τ p = sr2lnkrtTuNxMkV ks (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnT Λ.G h.Kc p (sr2lnkrtTuNxTW0 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0T (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnT Λ.G h.Kc h.nTg h.nF h.nB (pl.xv τ) (pl.κv τ) dg p) (sr2lnkrtTuNxTW1 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1T (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FT Λ h.t h.Kc ks (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnT (pl.xv τ) p)
  d_hvP : ∀ τ < h.nT, ∀ p < (Γ.nktNPos t), pl.sig.vP τ p = sr2lnkrtTuNxMkV ks (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnP Λ.G h.Kc p (sr2lnkrtTuNxTW0 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0P (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnP Λ.G h.Kc h.nTg h.nF h.nB (pl.lv τ) (pl.k1 τ) dg p) (sr2lnkrtTuNxTW1 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1P (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FP Λ h.t h.Kc ks (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnP (pl.lv τ) p)
  d_hvE : ∀ τ < h.nT, ∀ p < (Γ.nktNPos t), pl.sig.vE τ p = sr2lnkrtTuNxMkV ks (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnE Λ.G h.Kc p (sr2lnkrtTuNxEW0 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0E (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnE Λ.G h.Kc h.nTg h.nF h.nB (pl.κv τ) dg p) (sr2lnkrtTuNxEW1 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1E (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_HYE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FE Λ h.t h.Kc ks (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnE (pl.κv τ) p)
  m_hmem : (sr2lnkrtTuLayDWE B0 z, z.nE * z.nW, m_dweV) ∈ done0
  m_hnW3 : z.nW = 3 * Z.nBlk t
  m_hAer : sr2lnkrtTuChAE B0 z ≤ pl.er.A
  m_hAen : sr2lnkrtTuChAE B0 z ≤ pl.en.A
  m_hWmd : ∀ g < sr2lnklG ent, ∀ k < 3, 2 ^ Γ.nktWd g k ≤ Wm + 1
  m_hSp : 16 * (Wm + 2 ^ sg.sig_WnT + Γ.nktNPos t + 4) + sg.sig_WnT + (h.DWE + pl.nE * h.nW) + 2 ≤ lim.space
  m_NR : Sr2lnkrtTuChAMkR lim.word Λ h.t h.Kc h.nB (sr2lnkrtTuAsASMT6_wr Γ 0) (sr2lnkrtTuAsASMT6_wr Γ 1) (sr2lnkrtTuAsASMT6_wr Γ 2) lim.space sg.sig_WnT (Γ.nktNPos t) Wm w0 w1 w2
  i_hw2Z : 2 ^ w ≤ Zb
  r5_hmP : pl.itm.PH = pl.ph.A
  r5_hrclLt : ∀ τ < h.nT, ∀ ρ < pl.lab.cR τ, ∀ g < pl.lab.nLab τ, (pl.lab.vOf τ ρ g).isSome → pl.lab.rcl τ ρ g < F.nCls
  r4_hbv : ∀ q < pl.nE, pl.lab.eg (pl.xq q) ≤ pl.Bd ∧ (pl.F.cls ((pl.xq q).1, pl.π (pl.xq q).2.1)).val ≤ pl.Bd ∧ pl.lab.erow (pl.xq q) ≤ pl.Bd ∧ pl.lab.ename (pl.xq q) ≤ pl.Bd ∧ pl.a1q q ≤ pl.Bd ∧ h.DWE + q * h.nW ≤ lim.space ∧ pl.lab.cR (pl.lab.etup (pl.xq q)) ≤ pl.Bd ∧ pl.lab.cJ (pl.lab.etup (pl.xq q)) ≤ pl.Bd ∧ numR ≤ pl.Bd ∧ pl.nP ≤ pl.Bd ∧ numJ ≤ pl.Bd ∧ nPv ≤ pl.Bd ∧ h.nW ≤ pl.Bd
  r4_hnB : 16 * (8 * pl.nE + 10) ≤ pl.Bd
  x4_hsub : ∀ t' ∈ sr2lnkrtTuAsNU1Tabs h pl, t' ∈ done0
  p_hnl : sp.nl = nl
  p_hsh : sp.tail.map (·.sh) = sr2lnkrtTuAsWP1dShs (sr2lnkrtTuAsASMTLBPar ent cfg pIn pOut)
  p_hDall : ∀ sh ∈ sr2lnkrtTuAsWP1dShs (sr2lnkrtTuAsASMTLBPar ent cfg pIn pOut), ∀ e ∈ sr2lnkrtTuAsWP1dExprs sh, 3 + sr2lnkrexDep e ≤ D
  o_O : Sr2lnkrtTuAsWP5bOut h numR numJ pl


namespace Sr2lnkrtTuAsASMCase
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}

theorem bldRI_hHv (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (S0 : BldBStart I r μ' CLS nE nT)
    (hnc : 0 < nc) (hη : 0 < η) (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (hNc : sr2lnkrtTuAsWP4eS L nc η + 6 ≤ I.N) (hAd : addressThreshold L nc ≤ I.N) :
    ∀ s, 3 ≤ s → s < sr2lnkrtTuLayK → sr2lnkrtTuHvf (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) 0 0 0 s ≤ I.lim.space + 4000 * I.Ztail := by
  have N := B.numerics H U hset hF hnc hη S0.tight (Ds := []) (by simp)
  obtain ⟨one, hW, hPD, hEPB, aE, aP, aFR, aEDGE, aPOOL, znT, znTg, znE, znW, zW, zN, zJ, znI, znMK, znInv, zt, zKc, znF, znB, zPV, zPA, zSL, zAO, znPv, znR, zEW, zWW, zWN, zFI, hnT1, hD, hD1, hD2⟩ := N
  have hz : I.Zfront ≤ I.Ztail := le_max_left _ _
  have ht := bldRPG_top H
  have hl := sr2lnkrtTuAsF_lay_le I.B0 (I.shape nE)
  obtain ⟨l1,l2,l3,l4,l5,l6,l7,l8,l9,l10,l11,l12,l13,l14,l15,l16,l17⟩ := hl
  have Rp := B.p H U S0.tight hset hF hnc hη hAd
  have hY1 : 1 ≤ I.Ywide := Rp.Sc.hY
  have hpOz := bldRF_pOut H hNc
  have hZY : I.Ztail ≤ I.Ywide := I.tail_le (H.hZb hset hF hη)
  have hblw := H.hblw
  have hTUPPB : I.TUP ≤ I.PB := Rp.hTUP
  refine sr2lnkrtTuAsASMT4_hHv _ ?P ?t ?Kc ?FR ?nTg ?nF ?nB ?WB ?O ?nW ?PV ?NB ?NO ?PA ?SL ?AO ?INV ?nPv ?REP ?EDGE ?POOL ?DWE ?Cx ?Ck ?Cb ?Cl ?Cd ?Ck1 ?MKT ?MKX ?nI ?nR ?ex
  all_goals (try simp only [Sr2lnkrtTuAsASMCase.bldRPh, sr2lnkrtTuLayHv])
  case P => unfold Sr2lnkrtTuAsASMCase.RPGPh; omega
  case nR => show I.numR ≤ _; omega
  case ex =>
    intro i
    have hbd : ∀ x, x ≤ I.PB + 500 * I.Ywide → x ≤ I.lim.space + 4000 * I.Ztail := fun x hx => by
      have := (H.yAddr hx).2; omega
    unfold sr2lnkrtTuAsWP1cEx
    split_ifs with h54 h6 h7
    · apply hbd
      have hw := (max_le_iff.mp (max_le_iff.mp hAd).2).1
      have F := H.frontAt (nE := nE) (B0 := I.B0) (FTl := []) (OTl := []) hnc hη
        (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      have hm := sr2lnkrtTuAsB4_mul3c F.one (hw.trans H.small.1) F.znB
      have hf : 4 * (I.N ^ sr2lnkrtTuAsTSK L nc om η) ^ 3 ≤ I.Ywide := I.front_le
      have e : (I.shape nE).nW * sr2lnkreDn18WnC L nc = sr2lnkreDn18WnC L nc * (3 * I.split.nBlk I.steps) := by
        change 3 * I.split.nBlk I.steps * sr2lnkreDn18WnC L nc = _
        ring
      calc _ = _ := e
        _ ≤ _ := hm
        _ ≤ I.Ywide := hf
        _ ≤ I.PB + 500 * I.Ywide := by omega
    · apply hbd
      have := hEPB
      have h12 := l12
      unfold sr2lnkrtTuLayWB at h12
      unfold sr2lnkrtTuChAID
      omega
    · apply hbd
      have := hEPB
      have h12 := l12
      unfold sr2lnkrtTuLayWB at h12
      unfold sr2lnkrtTuChAID
      omega
    · apply hbd
      exact bldRI_exle Rp.A Rp.B hY1 Rp.hNY Rp.hnE' Rp.hEDG Rp.hCLS Rp.hnI Rp.hnP Rp.hOJ' Rp.hJOF Rp.hVOF Rp.hRCL Rp.hEnd
        (Rp.hEO) Rp.hPH Rp.hLO' Rp.hLV Rp.hDDle Rp.hnJ Rp.hcZ Rp.hRJ Rp.hR Rp.hnGc (by omega)
        (by show I.csr.T_TAB ≤ I.PB; have := hblw.2.2.1; omega)
        (by show I.csr.E_I ≤ I.PB; have := hblw.2.2.2.2.1; omega)
        (by show I.csr.E_D ≤ I.PB; have := hblw.2.2.2.2.2; omega) i
  all_goals (first | omega | skip)

/-- The residual at the single choice of data. -/
abbrev BldRAiAtI (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Dt : Sr2lnkrtTuAsASMBldBData) (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1) : Type :=
  Sr2lnkrtTuAsASMBldRAiAt I.split I.steps (I.split.fp I.steps I.φ) I.inst (I.fam.pv I.π) (I.fam.frame I.φ) Dt.cfg
    (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) (I.shape nE) (I.rtCsr B H μ1 hm) I.ξ I.B0 0 (L.np - 1) I.nP U.lst U.qf
    I.bldBoff I.bldBpj (I.bldBER nE U.xq) U.xq Dt.a1q (I.fullQ nE).phA Dt.vofB Dt.rclB I.lim I.P I.dp I.PB I.RPGBnd I.liveEnd I.Ztail
    Dt.done0 Dt.Λ Dt.ks Dt.dg Dt.Dm (sr2lnkrtTuAsWP1pS I.hT) (sr2lnkrtTuAsWP1pG I.hT) (bldRPpl B H U Dt) Dt.w8
    (bldMJ_sg L nc om I.lim.space I.Zfront) (I.hT) (I.PH) (sr2lnkreWm L nc) (sr2lnkrtTuAsQTDbT (Sr2lnkrtTuAsBldA.sg L nc om).sig_WnT (I.geo.nktNPos I.steps) (sr2lnkreWm L nc)) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreDn18WnC L nc) (I.geo.phis) (I.TUP) (I.PH) (I.POOL) (I.EDG) (CLS) (L.nb) (U.fin) ((I.fam.tups I.φ sr2lcξ0).map fun c => (c.pop, c.sig)) (A.body I.nl I.hb (sr2lnkrmNp L.nb 0)) (QE.body η I.nl (I.hb + 1) (sr2lnkrmNp L.nb 0)) (sr2lnkrtTuAsTDPDivBody (I.nl + 1) (I.nl + 2) I.nl) (sr2lnkrexBody 3 2 (I.nl + 1) (I.nl + 2) I.nl (sr2lnkrtTuAsWP3E L nc)) (QE.H η I.nl (I.hb + 1) (sr2lnkrmNp L.nb 0)) (A.sp I.nl) (I.nl) (I.i) (I.hb) (I.cn) (nE) (I.split.nBlk I.steps) (I.split.nTag I.steps / I.split.nFam I.steps) (I.split.nFam I.steps) (I.numJ) (I.nP) (I.PA) (I.split.nTag I.steps) (fun idx => sr2lnkrtTuAsTQwe I.split I.steps (I.split.fp I.steps I.φ) (I.fam.pv I.π) U.lst (idx / (3 * I.split.nBlk I.steps)) (idx % (3 * I.split.nBlk I.steps))) (I.N) (sr2lnkraE S L η I.N I.es) (sr2lnkraE S L η I.N I.es - (S.st (I.es.map (srExchRate I.N))).A - η) (24 * (sr2lnkrtTuAsSZM L nc η : ℝ)^6) (24 * (sr2lnkrtTuAsSZHM L nc η : ℝ)^6) (24 * (sr2lnkrtTuAsSZIM L nc η : ℝ)^7) (sr2lnkrtTuFiIB I.label I.label.nT) (sr2lnkrtTuFeRB I.label I.label.nT) (sr2lnkrtTuFeSB I.label I.label.nT) (nE) (I.geo.nktNPos I.steps) (L.nb) (sr2lnkrtTuFiIB I.label I.label.nT) (I.inst.capA) (sr2lnkrtTuFiIB I.label I.label.nT)



/-- **The residual of the primed TL'/BE'** over the canonical `Dt := bldRB_Dt`. -/
structure BldRAiFin (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData) : Type where
  hdn : ∀ t ∈ (bldRB_Dt B H U hnc hη tm sz F).done0, t.1 + t.2.1 ≤ sr2lnkrtTuChAE I.B0 (I.shape nE)
  hpos : 0 < nE
  hNc : sr2lnkrtTuAsWP4eS L nc η + 6 ≤ I.N
  hAd : addressThreshold L nc ≤ I.N
  hd0 : bldRG_pin (bldRB_Dt B H U hnc hη tm sz F) U
  RA : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), BldRAiAtI B H U (bldRB_Dt B H U hnc hη tm sz F) μ1 hm
  EA : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), RTEInAt B H U (bldRB_Dt B H U hnc hη tm sz F) μ1 hm
  hTfin : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), RTTfin B H U (bldRB_Dt B H U hnc hη tm sz F) μ1 hm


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
# BLDRZ a: the FINAL residual record `BldFinalResAt` (`ModSr2LayNestedKindRamTuAsASMBldRZa`)

Agent BLDRZ, 2026-12-24. Backups `/tmp/asmBLDRZbak/`. ONE flat structure over the canonical `Dt := bldRB_Dt B H U hnc hη tm sz F` (RAd/RAg), converted to
`BldRIRes'` (RSb) by `BldFinalResAt.toRI`.

## TABLE of `BldFinalResAt` (every field; owner = file whose docstring explains the producer/atom)
| field(s) | owner | status |
|---|---|---|
| `hex` | RPGa/RPGc (`bldRPG_R0'` `hex`) | R (word bound of the 64 exponents `TP13Ex0`) |
| `R0` | RPGc/RPGb (`bldRPG_R0'`), RXe/RQe (`bldRX_toRPK`, `bldRQ_toRPK`), RPGa (`BldRPGRes`) | R (raw; SEAM 1 OPEN: producers are stated at `pB := Prefill.entry`, field needs `pB := WP1pB hT`) |
| `R1` `lam` `TBr` | RMf (`BldRPHResM`, `bldRPH_R1bM`) | R (raw; SEAM 1 OPEN, same reason; also free slots `doneIB := roDone`, `Tb := TBr`) |
| `hd0` | RAg (`bldRG_pin`) = RSa (`hd0`) | R (choice of `F.done0`, ONE field serves RSa and RAg pins) |
| `hdIB'` `IB` `hTib` | RSa/RMh/RDb | R (choice `F.doneIB`, `BldIIb` record, `Tight`) |
| `TL` `hl ht` | RLa (`bldRL_*`) / RSd | R (raw; see SEAM 3) |
| `LN : BldRLnRes` (`nb G hC N hID hCb hin`) | RSd/RLa (`bldRS_hn`, `bldRL_hn`, TL1 suppliers) | R (replaces `nl TN hn`; `nl := bldRL_nl ..`, `TN := KT ..`; `hbE hdl hw0 hw1 hw2` DERIVED by `bldRL_cheap` from `LN.G LN.hID`) |
| `hpos` | RTd (`Tight` positivity) | R |
| `RA` (`BldRAiAtI`, RAi shrink of RAg's 26; `x4_hE r4_hHv` derived) | RAi | R |
| `EA` (`RTEInAt`, 19 atoms per `mu1`) | RTd | R |
| `hTfin` | RTd (pin of `Dt.Tfin`) | R |
| `RE : BldREAt` (`hz`, `P : BldREPin` (17 pins of `F`), `a : BldREAtC`) | REa | R (replaces `BC hY1 TM habs`) |
COUNT: 19 top-level fields; by owner: RAg 27 (`RA` 26 atoms, `hd0` shared with RSa), RTd 21 (`EA` 19, `hpos`, `hTfin`), REa (`hz`, 17 `F` pins, `BldREAtC` = 85 atoms of `BldEAt`), RSd/RLa (`LN` 7 sub-fields, `TL hl ht`), RSa/RMf/RPG* (`hex R0 R1 lam TBr hdIB' IB hTib`, with R0/R1 raw records).
OPEN seams: (1) R0/R1 at `pB := WP1pB hT` (all producers `bldRPG_R0'`, `bldRPH_R1bM`, `BldRPGRes/BldRPKRes/BldRPHRes`, RQa..e, RKa..d, RXa..e are stated at `pB := entry`, where `R1.b.hbody : P[entry] = TP14BBody` is FALSE; the generalisation is a copy of those files with `entry` replaced by a variable `pB`, semantic plumbing of ~15 files); (3) `hl`: `bldRL_hl` instantiation needs `hC`, `hKc`, `hks`, `hxX hXW hW` (numerics), `hD` (depth of `lamE <= RPGBnd`) and forces `lam := EnLamOf ..`, which rewrites the R1 slots; it hit whnf timeouts (RSd note).
NOTE `hNx hNn` (BLDRY: `h.ex 0 = Rc.Nn` false as stated) live INSIDE the raw `R0`/`R1` (`BldRQHb` of `bldRQ_toRPK`), so they stay residual there.
DERIVED here (no longer fields): `hlabY` (`bldRZ_hlabY`, layout arithmetic), `hgnT` (`rfl`), `hmk hnw` (`rfl`), `pLam := first hT tsz`, `hp hbare` (argument `hplace` of `toRO`, discharged in RZc by `bldRL_place H.hin` at `A = planB`), `hdnT` (`bldRZ_hdnT`, SEAM 4 closed, from `bldRG_extra_end`), `hΛ hksT hBud hcfgHb` (pins of `bldRB_Dt`), `hNc` (argument of `toRI`; SEAM 5 closed in RZb), `BC hY1 TM habs` (`bldRE_*'`), `RA` of `BldRIRes'` (`bldRAg_toRT`).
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

/-- The ONE list of size thresholds `N >= c` used by the final assembly (extend here). `Ne >= Nth` gives `Nth <= Neu <= I.N`.
Members: `WP4eS+6` (`hNc`), `8` (`r4_hnB`), `addressThreshold` (`hAd`, `Neu` contains it). -/
def bldRZ_Nth (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) : ℕ :=
  max (sr2lnkrtTuAsWP4eS L nc η + 6) (max 8 (addressThreshold L nc))

/-- SEAM 4: the REP and `S2B4Tabs` tables end `<= ChAE`. -/
theorem bldRZ_hdnT (U : I.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData) :
    ∀ t ∈ [(sr2lnkrtTuLayREP I.B0 (I.shape nE), (I.shape nE).nT, sr2lnkrtTuAsASMBldI_qfc U.tau (I.shape nE).nE (I.shape nE).nT)] ++
      sr2lnkrtTuAsASMS2B4Tabs I.B0 (I.shape nE) (I.roHx nE CLS) I.bldBoff I.bldBpj Dt.rclB Dt.vofB Dt.inv0 Dt.jofv,
    t.1 + t.2.1 ≤ sr2lnkrtTuChAE I.B0 (I.shape nE) := by
  intro t ht
  have hx := bldRG_extra_end I.B0 (I.shape nE)
  unfold sr2lnkrtTuAsASMS2B4Tabs at ht
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · show _ + _ ≤ _
    have := hx.1
    simp only at this ⊢
    omega
  · exact hx.2.1
  · exact hx.2.2.1
  · exact hx.2.2.2.1
  · exact hx.2.2.2.2

/-- `hlabY`: the label table of the B-call header sits at `nlA` (layout arithmetic). -/
theorem bldRZ_hlabY (nE CLS : ℕ) :
    Sr2lnkrtTuAsPrefill.labelA (I.roG nE CLS) = (I.fullQ nE).nlA := by
  have h5 : (I.fullQ nE).lamB = sr2lnkrtTuChAE I.B0 (I.shape nE) := by
    change (I.fullQ nE).End + (5 * (I.fullQ nE).nT + 2) = _
    rw [sr2lnkrtTuChAE_eq]; rfl
  have h6 : (I.fullQ nE).nlA = (I.fullQ nE).lamB + (I.fullQ nE).nTg + 12 + ((I.fullQ nE).nE + 1) := rfl
  have t1 : (I.roG nE CLS).ex 37 = sr2lnkrtTuChAE I.B0 (I.shape nE) := rfl
  have t2 : (I.roG nE CLS).ex 1 = nE := rfl
  have t3 : (I.roG nE CLS).nTg = (I.fullQ nE).nTg := rfl
  have hnE : (I.fullQ nE).nE = nE := rfl
  unfold Sr2lnkrtTuAsPrefill.labelA
  rw [t1, t2, t3, h6, hnE, h5]
  omega

/-- **THE FINAL RESIDUAL** (per loaded nonempty run). See the TABLE. -/
structure BldFinalResAt (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type where
  hex : ∀ i < 64, ((sr2lnkrtTuAsTP13Ex0 (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1)) i : ℕ) : ℤ) ≤ I.lim.word
  LN : BldRLnRes I nE CLS U Dt
  R0 : Sr2lnkrtTuAsASMS7R0Res (I.lim.word) (I.lim.space) (I.Zfront) (Tl.Ds) (I.lim) (I.P) (I.dp) (sr2lnkrtTuAsWP1pB I.hT) (I.PB) (I.RPGBnd) (I.B0) (sr2lnkrtTuChAE (I.B0) ((I.shape nE))) ((I.shape nE)) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) ((I.split.nFam I.steps)) ((I.split.nBlk I.steps)) ((I.geo.PV I.steps)) (I.PA) (((I.numJ) / (I.nP)) + 1) 2 (I.PA) (I.EDG) (I.POOL) ((I.fullQ nE)).numR (I.numJ) (I.nP) (sr2lnkrtTuAsTP13Ex0 (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1))) (U.tau) (Dt.Q0d) (I.hT) (Dt.Tfr) (I.RPGMfr μ') (sr2lnkrtTuAsASMR1Mb (I.RPGMfr μ') (I.PB) (I.RPGBnd) (I.B0) (sr2lnkrtTuChAE (I.B0) ((I.shape nE))) ((I.shape nE)) (sr2lnkrtTuLayHv (I.B0) ((I.shape nE)) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) ((I.split.nFam I.steps)) ((I.split.nBlk I.steps)) ((I.geo.PV I.steps)) (I.PA) (((I.numJ) / (I.nP)) + 1) 2 (I.PA) (I.EDG) (I.POOL) ((I.fullQ nE)).numR) (U.tau) (Dt.Q0d))
  lam : ℕ → ℕ
  TBr : ℕ
  R1 : Sr2lnkrtTuAsASMBldRPHTyM (g := I.roG nE CLS) (lam := lam) (nl := (bldRL_nl (I.roG nE CLS) U.tau (I.shape nE) Dt.Q0d)) (W := I.lim.word) (S := I.lim.space) (Zb := I.Zfront) (Ds := Tl.Ds) I.lim I.P I.dp (sr2lnkrtTuAsWP1pB I.hT) I.PB I.RPGBnd I.B0 I.liveEnd (I.shape nE) I.RPGPh I.steps I.geo.Kc I.FR (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) I.PA I.EDG I.POOL I.numJ I.nP I.N nE CLS (I.split.nTag I.steps) (L.np - 1) U.tau Dt.Q0d I.hT (I.mem μ') I.scr sr2lnkrtTuAsWP3Dpv (I.fullQ nE) (I.fullU nE) (I.roDone nE CLS U Dt) Dt.done0 nT (sr2lnkrtTuAsWP1pIB I.hT) Dt.Tfr TBr Dt.Tib (bldBpl B H U Dt).CRa S L hk hL nc om η I.N I.es hnc hη.le I.numI I.w I.inst
  hd0 : Dt.done0 = I.roDone nE CLS U Dt
  hdIB' : Dt.doneIB = I.roDoneIB nE CLS U Dt (bldRL_nl (I.roG nE CLS) U.tau (I.shape nE) Dt.Q0d)
  IB : Sr2lnkrtTuAsASMBldIIb I.lim I.P I.dp I.PB I.RPGBnd I.B0 I.liveEnd (I.shape nE) (sr2lnkrtTuAsWP1pIB I.hT)
    (I.fullQ nE).ibA (sr2lnkrtTuChACR I.B0 (I.shape nE)) (I.fullQ nE).nlA nT Dt.Q0d.cr (bldRL_nl (I.roG nE CLS) U.tau (I.shape nE) Dt.Q0d) Dt.doneIB (I.fullU nE).FiIB
  hTib : sr2lnkrtTuAsASMBldI_Tib (I.shape nE).nT ≤ Dt.Tib
  TL : ℕ
  hl : ∀ μ₁, I.rpfMfr μ' μ₁ → ∀ μ₂, Sr2lnkrtTuExt I.PB I.RPGBnd I.B0 I.liveEnd μ₁ μ₂ →
      Meets I.lim I.P (Sr2lnkrtTuAsPrefill.first I.hT I.tsz) (I.dp + 1 + 1) (Sr2lnkrtTuAsPrefill.lamVals (I.roG nE CLS) I.B0 I.PB) μ₂ TL
        (sr2lnkrtTuKPost I.PB I.RPGBnd ((I.roG nE CLS).ex 37) (I.roG nE CLS).nTg I.B0 (sr2lnkrtTuHvL (I.roG nE CLS) 0 0 0) lam μ₂)
  ht : 240 + TL + (sr2lnkrtTuKT sr2lnkrtTuLayK (I.roG nE CLS).nT (sr2lnkrtTuBqT sr2lnkrtTuLayK LN.nb (I.roG nE CLS).nT 200)) + TBr ≤ Dt.Tb
  hpos : 0 < nE
  RA : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), BldRAiAtI B H U Dt μ1 hm
  EA : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), RTEInAt B H U Dt μ1 hm
  hTfin : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), RTTfin B H U Dt μ1 hm
  RE : BldREAt B H U Tl Dt hnc hη


end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDRZ c: `BldFinalRes` and `sr2_final_build` (`ModSr2LayNestedKindRamTuAsASMBldRZc`)

Agent BLDRZ. TABLE of the residual fields: `ModSr2LayNestedKindRamTuAsASMBldRZa` (per-run record `BldFinalResAt`).
`BldFinalRes.run` quantifies the run binders of `sr2_concrete_build''''` and returns the data `tm sz F` of the canonical `Dt := bldRB_Dt`
and the record. SEAM 5 closed here: the builder takes `Ne2 := max Ne (WP4eS+6)` (hypothesis `hNe6` of `run` holds for it), so `hNc` is
`WP4eS+6 <= Ne2 <= Neu Ne2 <= I.N` (no field).
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
namespace Sr2lnkrtTuAsBldA
open Sr2lnkrtTuAsASMCase

structure BldFinalRes : Prop where
  run : ∀ {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) {m : ℕ} (_har : Sr2Arity S m) (hF : Sr2StepFBound S)
    (_hlam : Sr2LamImpl S L m) (_hbd : Sr2DomBd S) (nc : ℕ) (hnc : 0 < nc)
    (om : Sr2lnkxOm L nc) (_hom : Sr2lnkxOmOK L nc om)
    (QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om))
    (η : ℚ) (hη : 0 < η) (_he : η ≤ sr2lnkEmax L) (Ce : ℝ) (Ke Ne : ℕ),
    bldRZ_Nth L nc η ≤ Ne →
    0 ≤ Ce → (∀ N es, Ne ≤ N → S.dom (es.map (srExchRate N)) →
      (QE.T η N es : ℝ) ≤ sr2lcPow Ce Ke N (sr2lnkraE S L η N es)) →
    ∀ (I : Sr2lnkrtTuAsASMCase (planB (QE := QE) (m := m) (η := η) hset hF hnc hη Ce Ke Ne)) (H : I.Ok)
      (r : ℤ) (μ' : ℕ → ℤ) (CLS nE nT : ℕ) (B : I.Loaded r μ' CLS nE nT)
      (S0 : BldBStart I r μ' CLS nE nT) (TF : BldBTailFacts I (tlC L nc om Ne) r μ' CLS nE nT), 0 < nE →
      ∃ (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData),
        Nonempty (BldFinalResAt B H S0.U (tlC L nc om Ne) (bldRB_Dt B H S0.U hnc hη tm sz F) hnc hη)


end Sr2lnkrtTuAsBldA
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDRZ g: seam 3, the `hl` field via `bldRL_hl` (`ModSr2LayNestedKindRamTuAsASMBldRZg`)

Agent BLDRZ. `bldRZ_hl` instantiates `bldRL_hl` with EVERY implicit argument named (`g := roG`, `Mfr := rpfMfr`, `lam`, `Dt.ks/dg/Dm`, `I.lim ..`); this elaborates in seconds (the earlier whnf timeouts came from leaving implicits to unification).
## TABLE
| item | status | owner |
|---|---|---|
| `BldRZHlRes.hC` | R | `Ctx` at `Dt.Λ -> Λt L` for `liveEnd` (`bldRPG_C` + `bldRL_ctxE`, atom `extF`) |
| `hKc hks hlam` | R | design ties `g.Kc = Γ.Kc`, `Dt.ks = Γ.ks` (`d_hks`), `lam = EnLamOf Γ g.t Z` (forces the free `lam`) |
| `hxX hXW hW hD hTL` | R | numerics: `X`, word bounds, `3 + dep lamE <= RPGBnd` (`bldRPG_staticDepth`), time equation of `TL` |
| `BldRZPlace` (8 lookups) | DERIVED at `A = planB` | `helpers_lookup` (4) + `Ok.lookups` (div pow log) + `WP1_place` |
| `hc37 hlab` | DERIVED | `rfl`, `bldRO_ha'.2` |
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

/-- Lookups of the lam call, the entry and the bare B body (all derived at `A = planB`). -/
structure BldRZPlace (I : Sr2lnkrtTuAsASMCase A) : Prop where
  entry : I.P[Sr2lnkrtTuAsPrefill.entry I.hT I.tsz]? = some (Sr2lnkrtTuAsPrefill.body I.hT (Sr2lnkrtTuAsPrefill.first I.hT I.tsz))
  pB : I.P[sr2lnkrtTuAsWP1pB I.hT]? = some (sr2lnkrtTuAsTP15BBody I.hT)
  first0 : I.P[Sr2lnkrtTuAsPrefill.first I.hT I.tsz]? = some (sr2lake3sStBody (Sr2lnkrtTuAsPrefill.first I.hT I.tsz + 1) sr2lnkrtTuLayK)
  first1 : I.P[Sr2lnkrtTuAsPrefill.first I.hT I.tsz + 1]? = some (sr2lake3FillBody (Sr2lnkrtTuAsPrefill.first I.hT I.tsz + 2))
  first2 : I.P[Sr2lnkrtTuAsPrefill.first I.hT I.tsz + 2]? = some
    (sr2lnkrexBody 3 1 (I.nl + 1) (I.nl + 2) I.nl (Sr2lnkrtTuAsPrefill.lamE L nc))
  hdiv : I.P[I.nl + 1]? = some srDivNatBody
  hpow : I.P[I.nl + 2]? = some paPow2Body
  hlog : I.P[I.nl]? = some srLog2Body

/-- Residual atoms of the lam call. -/
structure BldRZHlRes (I : Sr2lnkrtTuAsASMCase A) (μ' : ℕ → ℤ) (nE CLS : ℕ) (Dt : Sr2lnkrtTuAsASMBldBData) (lam : ℕ → ℕ) (X TL : ℕ) : Prop where
  hC : ∀ μ1, I.rpfMfr μ' μ1 → Sr2lnkrtTuCtx (sr2lnkrtTuAsASMΛt L) I.lim.word I.lim.space I.PB I.RPGBnd I.B0 I.liveEnd μ1 (I.roG nE CLS) Dt.ks Dt.dg Dt.Dm
  hKc : (I.roG nE CLS).Kc = (sr2lnkreΓ hk hL nc om η I.N I.es).Kc
  hks : Dt.ks = (sr2lnkreΓ hk hL nc om η I.N I.es).ks
  hlam : lam = fun i => sr2lnkrtEdEnLamOf (sr2lnkreΓ hk hL nc om η I.N I.es) (I.roG nE CLS).t (sr2lnkreZ hk hL nc om η I.N I.es) i
  hxX : (I.roG nE CLS).nTg ≤ X
  hXW : (X : ℤ) ≤ I.lim.word
  hW : ((16 * sr2lnkrtEdStM ((I.roG nE CLS).t * (sr2lnkrtTuAsASMΛt L).G * (I.roG nE CLS).Kc * 5) ((I.roG nE CLS).t * (sr2lnkrtTuAsASMΛt L).G * (I.roG nE CLS).Kc * 2) (I.roG nE CLS).Kc
      (sr2lnkrtTuAsASMΛt L).G (I.roG nE CLS).t (sr2lnkreFA L nc).wl.length (sr2lnkreFT L nc).wl.length (sr2lnkreWm L nc)
      ((sr2lnkreFA L nc).bs (sr2lnkrtTuAsASMΛt L) (I.roG nE CLS).t (I.roG nE CLS).Kc Dt.ks).prod ((sr2lnkreFT L nc).bs (sr2lnkrtTuAsASMΛt L) (I.roG nE CLS).t (I.roG nE CLS).Kc Dt.ks).prod X : ℕ) : ℤ) ≤ I.lim.word
  hD : 3 + sr2lnkrexDep (Sr2lnkrtTuAsPrefill.lamE L nc) ≤ I.RPGBnd
  hTL : TL = sr2lnkrtTuKT (sr2lnkrtTuHvL (I.roG nE CLS) 0 0 0).length (I.roG nE CLS).nTg
        (200 + sr2lnkrtEdTtLT ((I.roG nE CLS).t * (sr2lnkrtTuAsASMΛt L).G * (I.roG nE CLS).Kc * 5) ((I.roG nE CLS).t * (sr2lnkrtTuAsASMΛt L).G * (I.roG nE CLS).Kc * 2)
          (sr2lnkreFA L nc).wl.length (sr2lnkreFT L nc).wl.length (sr2lnkreWm L nc) X
          ((sr2lnkreFA L nc).bs (sr2lnkrtTuAsASMΛt L) (I.roG nE CLS).t (I.roG nE CLS).Kc Dt.ks).prod ((sr2lnkreFT L nc).bs (sr2lnkrtTuAsASMΛt L) (I.roG nE CLS).t (I.roG nE CLS).Kc Dt.ks).prod +
          80 * (sr2lnkrtTuHvL (I.roG nE CLS) 0 0 0).length)

theorem bldRZ_hl (Dt : Sr2lnkrtTuAsASMBldBData) {lam : ℕ → ℕ} {X TL : ℕ}
    (G : Sr2lnkrtTuTLG I.lim (I.roG nE CLS) (I.shape nE) (I.dp + 1) I.PB I.RPGBnd I.B0 I.liveEnd I.Zfront)
    (hlab : Sr2lnkrtTuAsPrefill.labelA (I.roG nE CLS) + (I.roG nE CLS).nT ≤ I.liveEnd)
    (hΛ : Dt.Λ = sr2lnkrtTuAsASMΛt L) (pl : BldRZPlace I)
    (HL : BldRZHlRes I μ' nE CLS Dt lam X TL) :
    ∀ μ₁, I.rpfMfr μ' μ₁ → ∀ μ₂, Sr2lnkrtTuExt I.PB I.RPGBnd I.B0 I.liveEnd μ₁ μ₂ →
      Meets I.lim I.P (Sr2lnkrtTuAsPrefill.first I.hT I.tsz) (I.dp + 1 + 1) (Sr2lnkrtTuAsPrefill.lamVals (I.roG nE CLS) I.B0 I.PB) μ₂ TL
        (sr2lnkrtTuKPost I.PB I.RPGBnd ((I.roG nE CLS).ex 37) (I.roG nE CLS).nTg I.B0 (sr2lnkrtTuHvL (I.roG nE CLS) 0 0 0) lam μ₂) :=
  have hlen := sr2lnkrtTuHvL_len (I.roG nE CLS) 0 0 0
  bldRL_hl (hk := hk) (hL := hL) (om := om) (η := η) (N := I.N) (es := I.es) (lim := I.lim) (P' := I.P) (d := I.dp)
    (PB := I.PB) (D := I.RPGBnd) (B0 := I.B0) (E := I.liveEnd) (Zb := I.Zfront) (TL := TL) (X := X)
    (fp := Sr2lnkrtTuAsPrefill.first I.hT I.tsz + 1) (q := Sr2lnkrtTuAsPrefill.first I.hT I.tsz + 2)
    (iDiv := I.nl + 1) (iPow := I.nl + 2) (iLog := I.nl) (pLam := Sr2lnkrtTuAsPrefill.first I.hT I.tsz) (z := I.shape nE)
    (g := I.roG nE CLS) (Mfr := I.rpfMfr μ') (ks := Dt.ks) (dg := Dt.dg) (Dm := Dt.Dm) (lam := lam)
    G (fun μ1 hm => hΛ ▸ HL.hC μ1 hm) rfl hlab HL.hKc HL.hks HL.hlam HL.hxX HL.hXW HL.hW
    (by rw [hlen]; exact pl.first0) pl.first1 pl.first2 pl.hdiv pl.hpow pl.hlog HL.hD HL.hTL

end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDRZ d: `BldFinalResAt'` (R0/R1 replaced by the pB-generic residuals of BLDRP2) (`ModSr2LayNestedKindRamTuAsASMBldRZd`)

Agent BLDRZ. SEAM 1 CLOSED: `R0 := bldRP2_R0W .. Rg (bldRP2_toRPK .. X ..)`, `R1 := bldRP2_R1W .. RR1`, both at `pB := WP1pB I.hT`. Same TABLE as `BldRZa` except:
| replaces | new fields | owner |
|---|---|---|
| `R0` | `Rg : BldRP2GRes` (`BldRPGMuR` per mu1: `CA` 5 atoms, `hprov`, `hT`), `Wn`, `X : BldRP2XRes` (K chain: `hb : BldRQHb`, `mu.k15 (28) k16 k17 (6 each) k18 k19`), `des : BldRKDes`, `tt : BldRKTimes`, `hwbE hnbE` (design equations), `htmT` (tie of `tm.mkT`) | RP2a/d (RPGa, RQb, RXb-e, RKd) |
| `R1` | `RR1 : BldRPHResM` (NOT a field/parameter of `BldFinalResAt'`: any structure mentioning its type timed out at `whnf`; it is a separate `∃ RR1` in `BldFinalRes'.run` and an argument of `toRO`) at `pB := WP1pB`, `doneIB := roDone`, `Tb := TBr` (`fr`, `b` per mu1) | RP2a/e (RMf) |
| `hl` | `Xhl : ℕ`, `HL : BldRZHlRes` (`hC hKc hks hlam hxX hXW hW hD hTL`; SEAM 3 CLOSED to these 9 atoms via `bldRZ_hl`/`bldRL_hl`, RZg) | RLa/RZg |
`hp hbare` and the 6 lam-call lookups: `BldRZPlace` argument (derived at `A = planB`, RZe). Remaining fields as in `BldRZa`. `hNx hNn` (BLDRY) are inside `X.hb : BldRQHb`.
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


structure BldFinalResAt' (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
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
  hd0 : Dt.done0 = I.roDone nE CLS U Dt
  hdIB' : Dt.doneIB = I.roDoneIB nE CLS U Dt (bldRL_nl (I.roG nE CLS) U.tau (I.shape nE) Dt.Q0d)
  IB : Sr2lnkrtTuAsASMBldIIb I.lim I.P I.dp I.PB I.RPGBnd I.B0 I.liveEnd (I.shape nE) (sr2lnkrtTuAsWP1pIB I.hT)
    (I.fullQ nE).ibA (sr2lnkrtTuChACR I.B0 (I.shape nE)) (I.fullQ nE).nlA nT Dt.Q0d.cr (bldRL_nl (I.roG nE CLS) U.tau (I.shape nE) Dt.Q0d) Dt.doneIB (I.fullU nE).FiIB
  hTib : sr2lnkrtTuAsASMBldI_Tib (I.shape nE).nT ≤ Dt.Tib
  TL : ℕ
  Xhl : ℕ
  HL : BldRZHlRes I μ' nE CLS Dt lam Xhl TL
  ht : 240 + TL + (sr2lnkrtTuKT sr2lnkrtTuLayK (I.roG nE CLS).nT (sr2lnkrtTuBqT sr2lnkrtTuLayK LN.nb (I.roG nE CLS).nT 200)) + TBr ≤ Dt.Tb
  hpos : 0 < nE
  RA : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), BldRAiAtI B H U Dt μ1 hm
  EA : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), RTEInAt B H U Dt μ1 hm
  hTfin : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), RTTfin B H U Dt μ1 hm
  RE : BldREAt B H U Tl Dt hnc hη


end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDRZ e: `BldFinalRes'` / `sr2_final_build'` (R0/R1 at `pB := WP1pB` via BLDRP2) (`ModSr2LayNestedKindRamTuAsASMBldRZe`)

Agent BLDRZ. TABLE: `BldRZd` (record `BldFinalResAt'`) and `BldRZa`. Extra residuals of `run` beyond the record: `tm sz F lam TBr` (data) and `RR1 : BldRZR1Res` (= `BldRPHResM` at `pB := WP1pB`, `doneIB := roDone`, `Tb := TBr`; kept out of the structure because any structure whose binders mention its type timed out at `whnf`).
Pins `hd0 hdIB'` of `F` are satisfiable: `bldRZ_pins_fix` (BldRZf; `lab` of `bldRPpl` is independent of `done0 vofB rclB`, by `rfl`).
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light

theorem bldRZ_gdes (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc) :
    Sr2lnkrtTuAsASMBldGDes (Sr2lnkrtTuAsBldA.design L nc om) (Sr2lnkrtTuAsBldA.staticExprs L nc om) where
  hDs := fun nl i hi hl e h => by
    have hm : (sr2lnkrtTuAsHFrontShs ((Sr2lnkrtTuAsBldA.design L nc om).sp nl).fx)[i]'(by rw [sr2lnkrtTuAsHFrontShs_len]; exact hi) ∈
        sr2lnkrtTuAsHFrontShs (Sr2lnkrtTuAsBldA.fx L nc om) := List.getElem_mem _
    rw [h] at hm
    exact Sr2lnkrtTuAsBldA.mem_static_front L nc om hm (by simp [sr2lnkrtTuAsWP1dExprs])
  hfxbd := fun nl => Sr2lnkrtTuAsBldA.fx_bd nc om

namespace Sr2lnkrtTuAsASMCase
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}
  {D : Sr2lnkrtTuAsASMDesign} {Ne' : ℕ}


end
end Sr2lnkrtTuAsASMCase

namespace Sr2lnkrtTuAsBldA
open Sr2lnkrtTuAsASMCase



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


/-!
# BLDEA2 a: derived back-end atoms `hat hd4 hS hOK hXall hXdep` of `RTEInAt` (`ModSr2LayNestedKindRamTuAsASMBldEA2a`)

Agent BLDEA2, 2026-12-24. Backups `/tmp/asmBLDEA2bak/`.
## TABLE (atoms of `RTEInAt`, 19)
| atom | status | producer |
|---|---|---|
| `hat` | DERIVED (`bldEA2_hat`) | `H.hin` -> `WP1_place` (TP15H list at `hT`) -> `bldEA2_loc_be` (be locator for `TP14H`) |
| `hd4` | DERIVED (`bldEA2_hd4`) | `Need.Ok` own depth + `polyBound >= 8` (as `bldG_hd4`, one more step) |
| `hS` | DERIVED | `Ok.p_hStd` |
| `hOK` | DERIVED | `Ok.hOK` |
| `hXall` | DERIVED | `EdgeData.hXall` |
| `hXdep` | DERIVED | `hXdep I` |
others: see later files.
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light

section
variable (sp : Sr2lnkrtTuAsHSpec) (hb : ℕ) {P : Program} {F B : Stmt}

def bldEA2_Pre (sp : Sr2lnkrtTuAsHSpec) (F B : Stmt) : List Sr2lnkrtTuAsHSh :=
  .sv4 sr2lnkrtTuRpAE (.v 2) :: (sr2lnkrtTuAsHFrontShs sp.fx ++ (.proc F :: (sr2lnkrtTuAsHBShs sp.bx ++ [.proc B])))

theorem bldEA2_Pre_sum (sp : Sr2lnkrtTuAsHSpec) (F B : Stmt) : ((bldEA2_Pre sp F B).map sr2lnkrtTuAsHSz).sum = 78 := by
  simp [bldEA2_Pre, sr2lnkrtTuAsHFrontShs_sz, sr2lnkrtTuAsHBShs_sz, sr2lnkrtTuAsHSz, List.sum_replicate]

theorem bldEA2_loc_be
    (hP : ∀ j < (sr2lnkrtTuAsTP14H sp hb F B).length, P[hb + j]? = (sr2lnkrtTuAsTP14H sp hb F B)[j]?) :
    ∀ k < 22, P[sp.pBe hb + k]? = (sr2lnkrtTuAsPBeBlk (sp.pBe hb))[k]? := by
  have hs : sr2lnkrtTuAsTP14Sh sp F B = (bldEA2_Pre sp F B ++ sp.tail.map (·.sh)) ++ .be :: [] := by
    unfold sr2lnkrtTuAsTP14Sh bldEA2_Pre; simp
  have hsum : (((bldEA2_Pre sp F B) ++ sp.tail.map (·.sh)).map sr2lnkrtTuAsHSz).sum =
      78 + sr2lnkrtTuAsHTailSz sp.tail := by
    rw [List.map_append, List.sum_append, bldEA2_Pre_sum, sr2lnkrtTuAsHTailSz, List.map_map]
    rfl
  have := sr2lnkrtTuAsH_split_loc hs hP
  rw [hsum] at this
  intro k hk
  have h2 := this k (by simpa [sr2lnkrtTuAsHSz] using hk)
  rw [← Nat.add_assoc] at h2
  simpa [Sr2lnkrtTuAsHSpec.pBe, sr2lnkrtTuAsHBlk, Nat.add_assoc] using h2
end

namespace Sr2lnkrtTuAsASMCase
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}

/-- `hat`: the 22 back-end procedures sit at `pBe = hT + 78 + tsz`. -/
theorem bldEA2_hat (H : I.Ok) :
    ∀ k < 22, I.P[(I.hT + 78 + I.tsz) + k]? = (sr2lnkrtTuAsPBeBlk (I.hT + 78 + I.tsz))[k]? := by
  have h6 := (sr2lnkrtTuAsWP1_place (Sr2lnkrtTuAsPrefill.prefix_at H.hin)).2.2.2.2.2.1
  exact bldEA2_loc_be (A.sp I.nl) I.hT (F := sr2lnkrtTuAsTP15FBody I.hT) (B := sr2lnkrtTuAsTP15BBody I.hT) h6

/-- `hd4`. -/
theorem bldEA2_hd4 (H : I.Ok) : I.dp + 1 + 4 < I.lim.depth := by
  have h := sr2lnkrtTuAsWP4_ok_own (needE := QE.need η) (s := sr2lnkrtTuAsWP4eS L nc η)
    (k := sr2lnkrtTuAsWP4eK L nc η) (ps := I.ps) H.hok
  have hs3 : 3 ≤ sr2lnkrtTuAsWP4eS L nc η := by
    have hy := sr2lnkrtTuAsWP4e_sY_ge' L nc η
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

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# BLDEA2 b: the residual `RTEInAt` shrunk from 19 atoms to 3 (`hsp hB PW`) plus 5 pins and 1 RA field (`ModSr2LayNestedKindRamTuAsASMBldEA2b`)

Agent BLDEA2, 2026-12-24. Backups `/tmp/asmBLDEA2bak/`.
## TABLE (the 19 atoms of `RTEInAt`; owner = this file unless noted)
| atom | status | producer |
|---|---|---|
| `hat` | DERIVED | `bldEA2_hat` (EA2a): `H.hin` -> `WP1_place` -> be locator for `TP14H` |
| `hd4` | DERIVED | `bldEA2_hd4` (EA2a): `Need.Ok` + `polyBound >= 8` |
| `hS` | DERIVED | `Ok.p_hStd` |
| `hkb` | DERIVED | `WP1c m + 170 <= WP1K m + 528` (`omega`) |
| `hOK` | DERIVED | `Ok.hOK` |
| `hXall` | DERIVED | `EdgeData.hXall` |
| `hXdep` | DERIVED | `hXdep I` |
| `hpjMono` | DERIVED | `bldEA2_pjMono` (prefix sums) |
| `hpjE` | DERIVED | `bldEA2_hpjE` (`totJ = XpV cJ 1 nT` is definitional) |
| `hoj` `hnOW` `howT` | DERIVED | `NU5Pl` unfolds (`bldEA2_hoj/hnOW/howT`) |
| `hcj` `hpjS` | DERIVED from PIN `hcj : Dt.cj = label.cJ` | `bldEA2_*` |
| `hjof` | DERIVED from PIN `hj : Dt.jofv = jOf-decoder` | |
| `DI` | DERIVED from PINS `hr : Dt.rclv = Dt.rclB`, `hv : Dt.vofv = Dt.vofB`, the existing `hd0 : Dt.done0 = roDone`, `S0.hEge` | `bldEA2_DI` (memberships in `roDone = done0 ++ [REP] ++ S2B4Tabs`; `d0b` from `bldRG_extra_end/ge`) |
| `hmOW` | DERIVED from the existing `RA` field `x4_hsub` | `sr2lnkrtTuAsNU1_mOW` |
| `hsp` `hB` | RESIDUAL (`BldEA2Rem`) | `Tend <= lim.space`, `Tend <= Dt.Bud = PB` (list lengths `ElList`/`LlList` vs `Tight`; `H.hword`-style size bound) |
| `PW` (13 sub-facts of `WP7cWord`) | RESIDUAL (`BldEA2Rem`), see EA2c for the split | word bounds |
`hTfin` (the other RTd residual): DERIVED from PIN `hT : Dt.Tfin = bldEA2_Tfin ..` (`bldEA2_hTfin`; `WP7Tbe` of the transported csr equals that of `csr1`: only `lOff` and `ofCsr` are read, `bldEA2_Tbe_congr`).
PINS (`BldEA2Pin`, 5 equations on the FREE fields of `F`, all satisfiable by `{F0 with cj := .., rclv := .., ..}`: `bldEA2_pins_fix`).
NOTE: `toEA` needs `(RA mu1 hm).x4_hsub` (existing field of `BldRAiAtI`).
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


theorem bldEA2_pjMono : Monotone I.bldBpj := by
  intro a b hab
  unfold bldBpj
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hab)

theorem bldEA2_hpjE : I.bldBpj (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))).nT = (I.shape nE).totJ := by
  unfold bldBpj
  show _ = sr2lnkrtTuXpV I.label.cJ (fun _ => 1) I.label.nT
  simp [sr2lnkrtTuXpV]
  rfl

theorem bldEA2_hoj (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData) :
   ∀ τ ≤ (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))).nT, (bldRPpl B H U Dt).oj τ = I.bldBpj τ := by
  intro τ hτ
  simp [bldRPpl, sr2lnkrtTuAsNU5Pl, hτ]
  rfl

theorem bldEA2_hnOW (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData) :
   (bldRPpl B H U Dt).nOW = (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))).nT + 1 := by
  simp [bldRPpl, sr2lnkrtTuAsNU5Pl]
  rfl

theorem bldEA2_howT (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData) :
   (bldRPpl B H U Dt).ow (bldRPpl B H U Dt).lab.nT = sr2lnkrtTuFeRB (bldRPpl B H U Dt).lab (bldRPpl B H U Dt).lab.nT := by
  simp only [bldRPpl, sr2lnkrtTuAsNU5Pl]
  split_ifs with hh
  · rfl
  · exact absurd (le_refl _) hh

theorem bldEA2_hcj (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData)
  (hcj : ∀ τ, Dt.cj τ = I.label.cJ τ) :
   ∀ τ < (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))).nT, (bldRPpl B H U Dt).lab.cJ τ = Dt.cj τ := fun τ _ => (hcj τ).symm
theorem bldEA2_hpjS (Dt : Sr2lnkrtTuAsASMBldBData)
  (hcj : ∀ τ, Dt.cj τ = I.label.cJ τ) :
   ∀ τ < (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))).nT, I.bldBpj (τ+1) = I.bldBpj τ + Dt.cj τ := by
  intro τ _
  rw [hcj]; unfold bldBpj; rw [Finset.sum_range_succ]
theorem bldEA2_hjof (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData)
  (hj : ∀ τ j, Dt.jofv τ j = ((I.label.jOf τ j).elim 0 fun j => j.val + 1)) :
   ∀ τ < (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))).nT, ∀ j < (bldRPpl B H U Dt).lab.cJ τ, Dt.jofv τ j = ((bldRPpl B H U Dt).lab.jOf τ j).elim 0 fun j => j.val + 1 :=
  fun τ _ j _ => hj τ j
theorem bldEA2_hkb : sr2lnkrtTuAsWP1c m + 170 ≤ sr2lnkrtTuAsWP1K m + 528 := by
  unfold sr2lnkrtTuAsWP1K; omega


/-- The Tfin pin at the loader csr. -/
def bldEA2_Tfin (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData) : ℕ :=
  sr2lnkrtTuAsTDPCost (sr2lnkrtTuAsWP7Fl (sr2lnkrtTuAsWP1c m) (sr2lnkrtTuAsWP1K m + 528) 4) +
    ((sr2lnkrtTuAsWP7Js (sr2lnkrtTuAsWP1K m + 528)).length + 2 +
      sr2lnkrtTuAsWP7Tbe (B.csr1 H) (bldRPpl B H U Dt).π (bldRPpl B H U Dt).F (Sr2lcRd.ofCsr (B.csr1 H)) I.ξ
        (sr2lnkrtTuAsWP7cPsi I.ξ (bldRPpl B H U Dt).F.nCls) (bldRPpl B H U Dt).lab
        (sr2lnkrtTuFiIB (bldRPpl B H U Dt).lab (bldRPpl B H U Dt).lab.nT) (sr2lnkrtTuFeRB (bldRPpl B H U Dt).lab (bldRPpl B H U Dt).lab.nT)
        (bldRPpl B H U Dt).nE (sr2lnkrtTuFeSB (bldRPpl B H U Dt).lab (bldRPpl B H U Dt).lab.nT)
        (sr2lnkrtTuFiIt (bldRPpl B H U Dt).lab (bldRPpl B H U Dt).sh (bldRPpl B H U Dt).lab.nT)
        (sr2lnkrtTuFeEnt (bldRPpl B H U Dt).lab (sr2lnkrtTuAsWP7eXs (bldRPpl B H U Dt)) (bldRPpl B H U Dt).nE
          (bldRPpl B H U Dt).R0 (bldRPpl B H U Dt).nLm (bldRPpl B H U Dt).cZ))

theorem bldEA2_Tbe_congr {numR numI numJ w nPv : ℕ} {inst : SrListInst numR numI numJ w} {μ0 μ1 : ℕ → ℤ}
    (c : SrListCsr inst μ0) (c' : SrListCsr inst μ1) (hl : c'.lOff = c.lOff)
    (π : Fin numJ → Fin nPv) (F : Sr2lcFrame numR numJ nPv) (rd : Sr2lcRd numI w) (ξ ψ : ℕ → ZMod (2 ^ w))
    (lab : Sr2ltmLab numR numJ nPv) (nU nSE nE nSL : ℕ) (it : ℕ → ℕ → ℕ)
    (ent : List (Sr2lcEdge numR numJ nPv × ℕ × ℕ × ℕ)) :
    sr2lnkrtTuAsWP7Tbe c' π F rd ξ ψ lab nU nSE nE nSL it ent = sr2lnkrtTuAsWP7Tbe c π F rd ξ ψ lab nU nSE nE nSL it ent := by
  unfold sr2lnkrtTuAsWP7Tbe
  have : (sr2lnkrtTuLlList c' π F ξ ψ ent).length = (sr2lnkrtTuLlList c π F ξ ψ ent).length := by
    simp [sr2lnkrtTuLlList, sr2lnkrtTuLlQ, sr2lkrtHi, sr2lkrtLo, hl]
  rw [this]

theorem bldEA2_hTfin (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData)
    (hT : Dt.Tfin = bldEA2_Tfin B H U Dt) (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1) : RTTfin B H U Dt μ1 hm := by
  have hr : Sr2lcRd.ofCsr (I.rtCsr B H μ1 hm) = Sr2lcRd.ofCsr (B.csr1 H) := rfl
  have e := bldEA2_Tbe_congr (B.csr1 H) (I.rtCsr B H μ1 hm) rfl (bldRPpl B H U Dt).π (bldRPpl B H U Dt).F
    (Sr2lcRd.ofCsr (B.csr1 H)) I.ξ (sr2lnkrtTuAsWP7cPsi I.ξ (bldRPpl B H U Dt).F.nCls) (bldRPpl B H U Dt).lab
    (sr2lnkrtTuFiIB (bldRPpl B H U Dt).lab (bldRPpl B H U Dt).lab.nT) (sr2lnkrtTuFeRB (bldRPpl B H U Dt).lab (bldRPpl B H U Dt).lab.nT)
    (bldRPpl B H U Dt).nE (sr2lnkrtTuFeSB (bldRPpl B H U Dt).lab (bldRPpl B H U Dt).lab.nT)
    (sr2lnkrtTuFiIt (bldRPpl B H U Dt).lab (bldRPpl B H U Dt).sh (bldRPpl B H U Dt).lab.nT)
    (sr2lnkrtTuFeEnt (bldRPpl B H U Dt).lab (sr2lnkrtTuAsWP7eXs (bldRPpl B H U Dt)) (bldRPpl B H U Dt).nE
          (bldRPpl B H U Dt).R0 (bldRPpl B H U Dt).nLm (bldRPpl B H U Dt).cZ)
  unfold RTTfin
  rw [hr, e, hT]
  exact le_rfl

/-- The 5 PINS on the free fields of `F` (all satisfiable, `bldEA2_pins_fix`). -/
structure BldEA2Pin (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData) : Prop where
  hcj : ∀ τ, Dt.cj τ = I.label.cJ τ
  hr : Dt.rclv = Dt.rclB
  hv : Dt.vofv = Dt.vofB
  hj : ∀ τ j, Dt.jofv τ j = ((I.label.jOf τ j).elim 0 fun j => j.val + 1)
  hT : Dt.Tfin = bldEA2_Tfin B H U Dt

/-- The RESIDUAL back-end atoms left after the derivations (3 atoms; `PW` has 13 sub-facts). -/
structure BldEA2Rem (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData)
    (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1) : Prop where
  hsp : sr2lnkrtTuAsWP7Tend (I.rtCsr B H μ1 hm) (bldRPpl B H U Dt).π (bldRPpl B H U Dt).F (Sr2lcRd.ofCsr (I.rtCsr B H μ1 hm)) I.ξ
      (sr2lnkrtTuAsWP7cPsi I.ξ (bldRPpl B H U Dt).F.nCls) (bldRPpl B H U Dt).lab
      (sr2lnkrtTuFiIB (bldRPpl B H U Dt).lab (bldRPpl B H U Dt).lab.nT) I.EDG
      (sr2lnkrtTuFeRB (bldRPpl B H U Dt).lab (bldRPpl B H U Dt).lab.nT) (sr2lnkrtTuFeSB (bldRPpl B H U Dt).lab (bldRPpl B H U Dt).lab.nT)
      (sr2lnkrtTuFiIt (bldRPpl B H U Dt).lab (bldRPpl B H U Dt).sh (bldRPpl B H U Dt).lab.nT)
      (sr2lnkrtTuFeEnt (bldRPpl B H U Dt).lab (sr2lnkrtTuAsWP7eXs (bldRPpl B H U Dt)) (bldRPpl B H U Dt).nE
        (bldRPpl B H U Dt).R0 (bldRPpl B H U Dt).nLm (bldRPpl B H U Dt).cZ) ≤ I.lim.space
  hB : sr2lnkrtTuAsWP7Tend (I.rtCsr B H μ1 hm) (bldRPpl B H U Dt).π (bldRPpl B H U Dt).F (Sr2lcRd.ofCsr (I.rtCsr B H μ1 hm)) I.ξ
      (sr2lnkrtTuAsWP7cPsi I.ξ (bldRPpl B H U Dt).F.nCls) (bldRPpl B H U Dt).lab
      (sr2lnkrtTuFiIB (bldRPpl B H U Dt).lab (bldRPpl B H U Dt).lab.nT) I.EDG
      (sr2lnkrtTuFeRB (bldRPpl B H U Dt).lab (bldRPpl B H U Dt).lab.nT) (sr2lnkrtTuFeSB (bldRPpl B H U Dt).lab (bldRPpl B H U Dt).lab.nT)
      (sr2lnkrtTuFiIt (bldRPpl B H U Dt).lab (bldRPpl B H U Dt).sh (bldRPpl B H U Dt).lab.nT)
      (sr2lnkrtTuFeEnt (bldRPpl B H U Dt).lab (sr2lnkrtTuAsWP7eXs (bldRPpl B H U Dt)) (bldRPpl B H U Dt).nE
        (bldRPpl B H U Dt).R0 (bldRPpl B H U Dt).nLm (bldRPpl B H U Dt).cZ) ≤ Dt.Bud
  PW : Sr2lnkrtTuAsWP7cWord I.lim (bldRPpl B H U Dt) I.numI I.w


/-- `hTfin` from the pin. -/
theorem BldEA2Pin.toTfin {B : I.Loaded r μ' CLS nE nT} {H : I.Ok} {U : I.EdgeData μ' CLS nE nT} {Dt : Sr2lnkrtTuAsASMBldBData}
    (P : BldEA2Pin B H U Dt) (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1) : RTTfin B H U Dt μ1 hm :=
  bldEA2_hTfin B H U Dt P.hT μ1 hm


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
# BLDEA2 c: `PW` (`Sr2lnkrtTuAsWP7cWord`, 13 sub-facts) shrunk to 9 (`ModSr2LayNestedKindRamTuAsASMBldEA2c`)

Agent BLDEA2, 2026-12-24. Backups `/tmp/asmBLDEA2bak/`.
## TABLE (fields of `WP7cWord`)
| field | status | producer |
|---|---|---|
| `hRw` (`numR <= word`, `numJ <= word`) | DERIVED `bldEA2_hRw` | `Tight.counts` (`nR_le nJ_le`), `Ok.wide_word` (`bldEA2_wd`: any `x <= Ztail` is `<= word`) |
| `hw19` (`1 <= word`, `|numJ+1| <= word`) | DERIVED `bldEA2_hw19` | same |
| `hpInW` | DERIVED (`pl.tt.pIn = 0` by `rfl`) | `bldEA2_wd` |
| `hpOutW` | DERIVED (`pl.tt.pOut = L.np - 1` by `rfl`), needs `hNc : WP4eS+6 <= N` (already `bldRZ_Nth`) | `bldRF_pOut` |
| `hIW` `h2W` `hnI` | RESIDUAL | need `numI <= Ztail`, `2^w <= Ztail` (`i_hw2Z` is an RA atom; `numI <= Zb` is not exported by `Tight.counts`, only `(numJ+1) numI <= pow` inside `Tight.tightD.stIJ`) |
| `hItW` `hR0W` `hedW` | RESIDUAL | item/edge record values (`FiIt`, `R0 + nLm q`, `BIed`): `<= Zb`-type facts on `lab`, `pl.R0 = rz.A` |
| `hnGW` | RESIDUAL | `pl.sig.nG <= L.nb` (`bldRA_nGb`) and `L.nb <= word` (constant vs `4000 Zfront`, needs N threshold) |
| `hA7` `hA14` | RESIDUAL | `OWa + nT`, `sbA + nT` `<= word` and `lim.Addr`: layout (`OWa = LayOW`?, `sbA` assigned in NU2c) |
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

theorem bldEA2_wd (S0 : BldBStart I r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hnc : 0 < nc) (hη : 0 < η) {x : ℕ} (hx : x ≤ I.Ztail) :
    (x : ℤ) ≤ I.lim.word := by
  have C := S0.tight.counts H U hset hF hnc hη
  have hT := I.tail_le (H.hZb hset hF hη)
  have hc := I.count_le_tail
  have hx' : x ≤ I.Ywide := hx.trans hT
  have := (H.wide_word (Z := x) (nT := 0) hx' (Nat.zero_le _) ((C.nR_le.trans hc).trans hT) ((C.nJ_le.trans hc).trans hT)).1
  have h2 : x ≤ I.PB + I.D + 4000 * x := by omega
  exact (Int.ofNat_le.mpr h2).trans this

theorem bldEA2_hRw (S0 : BldBStart I r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hnc : 0 < nc) (hη : 0 < η) :
    (I.numR : ℤ) ≤ I.lim.word ∧ (I.numJ : ℤ) ≤ I.lim.word := by
  have C := S0.tight.counts H U hset hF hnc hη
  exact ⟨bldEA2_wd S0 H U hset hF hnc hη (C.nR_le.trans I.count_le_tail), bldEA2_wd S0 H U hset hF hnc hη (C.nJ_le.trans I.count_le_tail)⟩

theorem bldEA2_hw19 (S0 : BldBStart I r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hnc : 0 < nc) (hη : 0 < η) :
    1 ≤ I.lim.word ∧ |(I.numJ : ℤ) + 1| ≤ I.lim.word := by
  have C := S0.tight.counts H U hset hF hnc hη
  have h1 : I.Zb ≤ I.Ztail := I.count_le_tail
  have h4 : 4 * I.Zb ≤ I.Ztail := le_max_right _ _
  have h := bldEA2_wd S0 H U hset hF hnc hη (x := I.numJ + 1) (by have := C.nJ_le; have := C.c200; omega)
  refine ⟨?_, ?_⟩
  · have := bldEA2_wd S0 H U hset hF hnc hη (x := 1) (by have := C.c200; omega); simpa using this
  · rw [abs_of_nonneg (by positivity)]; exact_mod_cast h

/-- The 9 residual word facts of `PW`. -/
structure BldEA2PW (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData) : Prop where
  hIW : ((I.numI * 2 ^ I.w : ℕ) : ℤ) ≤ I.lim.word
  h2W : 2 * ((2 ^ I.w : ℕ) : ℤ) ≤ I.lim.word
  hnI : (I.numI : ℤ) ≤ I.lim.word
  hItW : ∀ u < sr2lnkrtTuFiIB (bldRPpl B H U Dt).lab (bldRPpl B H U Dt).lab.nT, ∀ f < 4,
    (sr2lnkrtTuFiIt (bldRPpl B H U Dt).lab (bldRPpl B H U Dt).sh (bldRPpl B H U Dt).lab.nT u f : ℤ) ≤ I.lim.word
  hR0W : ∀ q < (bldRPpl B H U Dt).nE, (((bldRPpl B H U Dt).R0 + (bldRPpl B H U Dt).nLm * q : ℕ) : ℤ) ≤ I.lim.word
  hedW : ∀ q < (bldRPpl B H U Dt).nE, ∀ f < 9, ((sr2lnkrtTuAsBIed (bldRPpl B H U Dt) q f : ℕ) : ℤ) ≤ I.lim.word
  hnGW : ((bldRPpl B H U Dt).sig.nG : ℤ) ≤ I.lim.word
  hA7 : |((bldRPpl B H U Dt).OWa : ℤ) + ((bldRPpl B H U Dt).lab.nT : ℤ)| ≤ I.lim.word ∧
    I.lim.Addr (((bldRPpl B H U Dt).OWa : ℤ) + ((bldRPpl B H U Dt).lab.nT : ℤ))
  hA14 : |((bldRPpl B H U Dt).sbA : ℤ) + ((bldRPpl B H U Dt).lab.nT : ℤ)| ≤ I.lim.word ∧
    I.lim.Addr (((bldRPpl B H U Dt).sbA : ℤ) + ((bldRPpl B H U Dt).lab.nT : ℤ))

theorem BldEA2PW.toWord {B : I.Loaded r μ' CLS nE nT} {H : I.Ok} {U : I.EdgeData μ' CLS nE nT} {Dt : Sr2lnkrtTuAsASMBldBData}
    (R : BldEA2PW B H U Dt) (S0 : BldBStart I r μ' CLS nE nT) (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (hnc : 0 < nc) (hη : 0 < η) (hNc : sr2lnkrtTuAsWP4eS L nc η + 6 ≤ I.N) :
    Sr2lnkrtTuAsWP7cWord I.lim (bldRPpl B H U Dt) I.numI I.w :=
  { hIW := R.hIW, h2W := R.h2W
    hRw := bldEA2_hRw S0 H U hset hF hnc hη
    hnI := R.hnI, hItW := R.hItW, hR0W := R.hR0W, hedW := R.hedW
    hpInW := by
      have := bldEA2_wd S0 H U hset hF hnc hη (x := 0) (Nat.zero_le _)
      exact this
    hpOutW := bldEA2_wd S0 H U hset hF hnc hη (x := L.np - 1) (bldRF_pOut H hNc)
    hnGW := R.hnGW, hA7 := R.hA7, hA14 := R.hA14
    hw19 := bldEA2_hw19 S0 H U hset hF hnc hη }

end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDRZ h: `BldFinalResAt''` (RE3 + BLDEA2 records) (`ModSr2LayNestedKindRamTuAsASMBldRZh`)

Agent BLDRZ. As `BldRZd` except: `RE : BldRE3AtP` (replaces `BldREAt`); `hTib` dropped (from `RE.P3.Tib`); `hpos` dropped (it is the run hypothesis, passed to `toRI`);
`EA hTfin` replaced by `RemA : forall mu1 hm, BldEA2Rem` (hsp hB PW) and `Pin : BldEA2Pin` (5 pins), old fields rebuilt by `BldEA2Rem.toEA` / `BldEA2Pin.toTfin`.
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

structure BldFinalResAt'' (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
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
  hd0 : Dt.done0 = I.roDone nE CLS U Dt
  hdIB' : Dt.doneIB = I.roDoneIB nE CLS U Dt (bldRL_nl (I.roG nE CLS) U.tau (I.shape nE) Dt.Q0d)
  IB : Sr2lnkrtTuAsASMBldIIb I.lim I.P I.dp I.PB I.RPGBnd I.B0 I.liveEnd (I.shape nE) (sr2lnkrtTuAsWP1pIB I.hT)
    (I.fullQ nE).ibA (sr2lnkrtTuChACR I.B0 (I.shape nE)) (I.fullQ nE).nlA nT Dt.Q0d.cr (bldRL_nl (I.roG nE CLS) U.tau (I.shape nE) Dt.Q0d) Dt.doneIB (I.fullU nE).FiIB
  TL : ℕ
  Xhl : ℕ
  HL : BldRZHlRes I μ' nE CLS Dt lam Xhl TL
  ht : 240 + TL + (sr2lnkrtTuKT sr2lnkrtTuLayK (I.roG nE CLS).nT (sr2lnkrtTuBqT sr2lnkrtTuLayK LN.nb (I.roG nE CLS).nT 200)) + TBr ≤ Dt.Tb
  RA : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), BldRAiAtI B H U Dt μ1 hm
  RemA : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), BldEA2Rem B H U Dt μ1 hm
  Pin : BldEA2Pin B H U Dt
  RE : BldRE3AtP B H U Tl Dt hnc hη




end
end Sr2lnkrtTuAsASMCase

namespace Sr2lnkrtTuAsBldA
open Sr2lnkrtTuAsASMCase


/-- The `Build` statement restricted to the `Ke` satisfying `P`. -/
def BuildKe (P : ℕ → Prop) : Prop :=
  ∀ {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) {m : ℕ} (_har : Sr2Arity S m) (hF : Sr2StepFBound S)
    (_hlam : Sr2LamImpl S L m) (_hbd : Sr2DomBd S) (nc : ℕ) (hnc : 0 < nc)
    (om : Sr2lnkxOm L nc) (_hom : Sr2lnkxOmOK L nc om)
    (QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om))
    (η : ℚ) (hη : 0 < η) (_he : η ≤ sr2lnkEmax L) (Ce : ℝ) (Ke Ne : ℕ), P Ke →
    0 ≤ Ce → (∀ N es, Ne ≤ N → S.dom (es.map (srExchRate N)) →
      (QE.T η N es : ℝ) ≤ sr2lcPow Ce Ke N (sr2lnkraE S L η N es)) →
    ∃ (D : Sr2lnkrtTuAsASMDesign) (Ne' : ℕ), Ne ≤ Ne' ∧
      ∀ I : Sr2lnkrtTuAsASMCase (D.plan QE m hset hF hnc hη Ce Ke Ne'), I.Ok → I.Positive




end Sr2lnkrtTuAsBldA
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
# BLDRA2 a: tenth shrink of the primed residual (derived atoms of `BldRAiAtI`)

Agent BLDRA2, 2026-12-24. Backups `/tmp/asmBLDRA2bak/`. The 24 residual atoms of `BldRAiAtI` (docstring of `BldRAi`) minus 9 derived here.
## TABLE (atom -> producer; D = derived here, R = stays residual in `BldRA2At`)
| atom | status | producer / new hypothesis |
|---|---|---|
| `m_hnW3` | D | `rfl` (`bldRA2_nW3`) |
| `m_hAer` `m_hAen` | D | `pl.er.A, pl.en.A >= S0 = PL1S0 >= ChAE` (`simp` through `NU5Pl/NU2Pl/PL1Pl/TP2Place/TP2Ad`; `bldRA2_Aer/Aen`) |
| `r4_hnB` | D | `Loaded.band` (`16(8nE+10) <= Ztail`, needs `2 <= N`) + `Dt.cfg.Zb = Ztail` (`hcfg` rfl) (`bldRA2_hnB`) |
| `i_hw2Z` | D | `EdgeData.atoms` (`hex`, `hbig`) + `WP5b_atoms` + `WP5b_hw` (`bldRA2_hw2Z`) |
| `m_hmem` | D, RENAMED | membership of the `DWE` table in `bldRM_done` (`bldRA2_hmem`) given the PIN `hdwe : Dt.Q0d.dweV (qfc ..) = fun idx => TQwe ..` (a pin on the chosen `tm.dweV`, new Fin field `htmD`) |
| `p_hnl` | D | `BldA.sp_nl` given NEW `hAsp : forall nl, A.sp nl = BldA.sp L nc om nl` (`rfl` for `planB`) |
| `p_hsh` | D | `BldA.sp_tail_run` + `BldA.cfgTie_run` (`CfgTie` of `bldRB_cfgE`) given `hAsp`, `hcfg`, `hΛ` (`bldRA2_hsh`) |
| `p_hDall` | D | `p_hsh` + `BldA.mem_static_tail` + `dep_le` + `bldRPG_staticDepth`, NEW `hdep : depAll L nc om <= I.N` |
| `d_*` (7) `m_hWmd m_hSp m_NR r5_hmP r5_hrclLt r4_hbv x4_hsub o_O` | R | see `BldRA2b` |
New threshold `bldRA2_Nth L nc om eta := max (bldRZ_Nth L nc eta) (depAll L nc om)` (covers `hNc hAd 8 hdep`).
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light Sr2lnkrexG

namespace Sr2lnkrtTuAsASMCase
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}

/-- The size threshold of the RA2 shrink: `bldRZ_Nth` (`WP4eS+6`, `8`, `addressThreshold`) and `depAll`. -/
def bldRA2_Nth (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) : ℕ :=
  max (bldRZ_Nth L nc η) (Sr2lnkrtTuAsBldA.depAll L nc om)

theorem bldRA2_Nth_Nc {N : ℕ} (h : bldRA2_Nth L nc om η ≤ N) : sr2lnkrtTuAsWP4eS L nc η + 6 ≤ N :=
  (le_max_left _ _).trans ((le_max_left _ _).trans h)
theorem bldRA2_Nth_8 {N : ℕ} (h : bldRA2_Nth L nc om η ≤ N) : 8 ≤ N :=
  ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans h)))
theorem bldRA2_Nth_Ad {N : ℕ} (h : bldRA2_Nth L nc om η ≤ N) : addressThreshold L nc ≤ N :=
  ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans h)))
theorem bldRA2_Nth_dep {N : ℕ} (h : bldRA2_Nth L nc om η ≤ N) : Sr2lnkrtTuAsBldA.depAll L nc om ≤ N :=
  (le_max_right _ _).trans h

theorem bldRA2_nW3 : (I.shape nE).nW = 3 * I.split.nBlk I.steps := rfl

theorem bldRA2_hnB (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) (hN : 2 ≤ I.N)
    (hZ : Dt.cfg.Zb = I.Ztail) :
    16 * (8 * (bldRPpl B H U Dt).nE + 10) ≤ (bldRPpl B H U Dt).Bd := by
  have hb := B.band H hnc hη hN
  have e2 : (I.shape nE).nE = nE := rfl
  change 16 * (8 * (I.shape nE).nE + 10) ≤ Dt.cfg.Zb + _
  rw [hZ, e2]
  exact le_trans hb (Nat.le_add_right _ _)

theorem bldRA2_Aer (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Dt : Sr2lnkrtTuAsASMBldBData) : sr2lnkrtTuChAE I.B0 (I.shape nE) ≤ (bldRPpl B H U Dt).er.A := by
  have h0 : sr2lnkrtTuChAE I.B0 (I.shape nE) ≤ sr2lnkrtTuAsPL1S0 I.B0 (I.shape nE) Dt.done0 :=
    le_trans (Nat.le_add_right _ _) (le_max_left _ _)
  simp [bldRPpl, sr2lnkrtTuAsNU5Pl, sr2lnkrtTuAsNU2Pl, sr2lnkrtTuAsNU2Pl1, sr2lnkrtTuAsPL1Pl, sr2lnkrtTuAsPL1Pl0,
    sr2lnkrtTuAsTP2Place, sr2lnkrtTuAsNU1Fix, sr2lnkrtTuAsNU1Pl00, sr2lnkrtTuAsNU2Shift, sr2lnkrtTuAsTP2Ad]
  omega

theorem bldRA2_Aen (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Dt : Sr2lnkrtTuAsASMBldBData) : sr2lnkrtTuChAE I.B0 (I.shape nE) ≤ (bldRPpl B H U Dt).en.A := by
  have h0 : sr2lnkrtTuChAE I.B0 (I.shape nE) ≤ sr2lnkrtTuAsPL1S0 I.B0 (I.shape nE) Dt.done0 :=
    le_trans (Nat.le_add_right _ _) (le_max_left _ _)
  simp [bldRPpl, sr2lnkrtTuAsNU5Pl, sr2lnkrtTuAsNU2Pl, sr2lnkrtTuAsNU2Pl1, sr2lnkrtTuAsPL1Pl, sr2lnkrtTuAsPL1Pl0,
    sr2lnkrtTuAsTP2Place, sr2lnkrtTuAsNU1Fix, sr2lnkrtTuAsNU1Pl00, sr2lnkrtTuAsNU2Shift, sr2lnkrtTuAsTP2Ad]
  omega

theorem bldRA2_hw2Z (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (hη : 0 < η) : 2 ^ I.w ≤ I.Ztail := by
  have A := U.atoms H hset hF hη
  obtain ⟨wo, hwo, hwE, hord⟩ := A.hex
  have at4 := sr2lnkrtTuAsWP5b_atoms A.hN A.h1 A.h3 A.hC1 A.hC3 A.hbig
  have hp : (0 : ℝ) ≤ sr2lcPow (24 * (sr2lnkrtTuAsSZIM L nc η : ℝ)^7) 0 I.N (sr2lnkraE S L η I.N I.es) := by
    have hN1 : (1 : ℝ) ≤ I.N := by exact_mod_cast A.hN
    have : (0 : ℝ) ≤ (I.N : ℝ) ^ (((sr2lnkraE S L η I.N I.es : ℚ)) : ℝ) := by positivity
    have hC4 : (0 : ℝ) ≤ 24 * (sr2lnkrtTuAsSZIM L nc η : ℝ)^7 := by linarith [A.hC4]
    simp only [sr2lcPow]; positivity
  have hZ8 : 8 * sr2lcPow (24 * (sr2lnkrtTuAsSZIM L nc η : ℝ)^7) 0 I.N (sr2lnkraE S L η I.N I.es) ≤ (I.Ztail : ℝ) := by
    linarith [at4.1]
  exact sr2lnkrtTuAsWP5b_hw A.hN hord hwo hwE A.hC4 hZ8

theorem bldRA2_hmem (U : I.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData) (hd0 : bldRG_pin Dt U)
    (hdwe : Dt.Q0d.dweV (sr2lnkrtTuAsASMBldI_qfc U.tau (I.shape nE).nE (I.shape nE).nT) = fun idx =>
      sr2lnkrtTuAsTQwe I.split I.steps (I.split.fp I.steps I.φ) (I.fam.pv I.π) U.lst (idx / (3 * I.split.nBlk I.steps))
        (idx % (3 * I.split.nBlk I.steps))) :
    (sr2lnkrtTuLayDWE I.B0 (I.shape nE), (I.shape nE).nE * (I.shape nE).nW, fun idx =>
      sr2lnkrtTuAsTQwe I.split I.steps (I.split.fp I.steps I.φ) (I.fam.pv I.π) U.lst (idx / (3 * I.split.nBlk I.steps))
        (idx % (3 * I.split.nBlk I.steps))) ∈ Dt.done0 := by
  rw [hd0]
  unfold bldRM_done sr2lnkrtTuAsASMBldI_done0
  refine List.mem_append_left _ (List.mem_append_left _ ?_)
  rw [List.mem_map]
  refine ⟨sr2lnkrtTuAsTLFsDwe I.B0 (I.shape nE) (I.roHx nE CLS) (I.hT + 4 + 3 * 14)
    (Dt.Q0d.dweV (sr2lnkrtTuAsASMBldI_qfc U.tau (I.shape nE).nE (I.shape nE).nT)) Dt.Q0d.tDw, ?_, ?_⟩
  · unfold sr2lnkrtTuAsTLFL
    simp
  · unfold sr2lnkrtTuChACTab sr2lnkrtTuAsTLFsDwe
    simp only
    rw [hdwe]



theorem bldRA2_hnl (hAsp : ∀ nl, A.sp nl = Sr2lnkrtTuAsBldA.sp L nc om nl) : (A.sp I.nl).nl = I.nl := by
  rw [hAsp]; exact Sr2lnkrtTuAsBldA.sp_nl L nc om _

end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDRA2 b: the shrunk residual `BldRA2At` / `BldRA2Fin` (15 atoms + 3 hypotheses)

Agent BLDRA2, 2026-12-24. See `BldRA2a` for the TABLE of the 9 derived atoms.
RESIDUAL (15 atoms of `BldRA2At`): T2 `d_Wd d_sig_NT d_sig_NP d_sig_NE d_hvT d_hvP d_hvE` (7); `m_hWmd m_hSp m_NR` (3); `r5_hmP r5_hrclLt` (2); `r4_hbv` (1); `x4_hsub` (1); `o_O` (1).
NEW Fin hypotheses (all satisfiable by choice): `hNth : bldRA2_Nth L nc om eta <= I.N` (replaces `hNc hAd`, adds `8 <= N` and `depAll <= N`),
`hAsp : forall nl, A.sp nl = BldA.sp L nc om nl` (`rfl` for `planB`), `htmD : tm.dweV (qfc ..) = fun idx => TQwe ..` (pin on the chosen decoder-time record `tm`).
`BldRA2Fin.toRAi : BldRAiFin` (so everything downstream of `BldRAiFin`, `BldRAiFin.toRT`, is unchanged).
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light Sr2lnkrexG

/-- Residual structure of the RA2 shrink: `BldRAiAt` minus 9 derived atoms (see `BldRA2a`). -/
structure Sr2lnkrtTuAsASMBldRA2At
    {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
    (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv)
    {μ0 : ℕ → ℤ} (cfg : Sr2lnkrtTuAsNU1Cfg) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz)
    (csr : SrListCsr inst μ0) (ξ : ℕ → ZMod (2 ^ w)) (B0 pIn pOut nP : ℕ)
    (lst : List (Sr2lcEdge numR numJ nPv)) (qf off pj : ℕ → ℕ)
    (ER : List (Sr2lcEdge numR numJ nPv)) (xq : ℕ → Sr2lcEdge numR numJ nPv) (a1q : ℕ → ℕ) (PHa : ℕ)
    (vofB rclB : ℕ → ℕ → ℕ → ℕ)
    (lim : Limits) (P : Program) (d PB D E Zb : ℕ) (done0 : List Sr2lnkrtTuChATab)
    (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ) (pS pG : ℕ)
    (pl : Sr2lnkrtTuTLPl numR numJ nPv) (w8 : ℕ → ℕ → ℕ)
    (sg : Sr2lnkrtTuAsWP5aFree)
    (hb : ℕ)
    (phSrc : ℕ)
    (Wm : ℕ)
    (tF : ℕ)
    (w0 : ℕ)
    (w1 : ℕ)
    (w2 : ℕ)
    (Wc : ℕ)
    (φs : ℕ → ℕ → ℕ → ℕ → ℤ)
    (TUP : ℕ)
    (PH : ℕ)
    (POOL : ℕ)
    (EDG : ℕ)
    (CLS : ℕ)
    (nbc : ℕ)
    (END : ℕ)
    (cls : List (ℕ × List ℕ))
    (body : Stmt)
    (Eb : Stmt)
    (pdivB : Stmt)
    (ppvB : Stmt)
    (HE : List Stmt)
    (sp : Sr2lnkrtTuAsHSpec)
    (nl : ℕ)
    (ip : ℕ)
    (hbP : ℕ)
    (cn : ℕ → ℕ)
    (nE : ℕ)
    (nB : ℕ)
    (nI : ℕ)
    (nF : ℕ)
    (numJ2 : ℕ)
    (nPJ : ℕ)
    (nPv2 : ℕ)
    (nTg : ℕ)
    (m_dweV : ℕ → ℕ)
    (SZN : ℕ)
    (SZE : ℚ)
    (SZEe : ℚ)
    (SZC1 : ℝ)
    (SZC3 : ℝ)
    (SZC4 : ℝ)
    (SZnU : ℕ)
    (SZnSE : ℕ)
    (SZnSL : ℕ)
    (SZnEd : ℕ)
    (SZnPos : ℕ)
    (SZnGb : ℕ)
    (SZnUb : ℕ)
    (SZcapA : ℕ)
    (SZeRec : ℕ)
    : Type where
  d_Wd : Sr2lnkrtTuAsASMTWord Z t h nP lim Zb Λ ks pl w8 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2)
  d_sig_NT : Sr2lnkrtTuChAMkT lim.word Λ (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FT h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm h.nT pl.xv pl.κv (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0T (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1T (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_JT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WmT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_RmT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnT (Γ.nktNPos t) (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_XT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wmT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm0T (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm1T
  d_sig_NP : Sr2lnkrtTuChAMkT lim.word Λ (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FP h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm h.nT pl.lv pl.k1 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0P (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1P (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_JP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WmP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_RmP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnP (Γ.nktNPos t) (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_XP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wmP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm0P (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm1P
  d_sig_NE : Sr2lnkrtTuChAMkE lim.word Λ (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FE h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm h.nT pl.κv (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0E (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1E (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_HYE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_JE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WmE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_RmE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_ME (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnE (Γ.nktNPos t) (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_XE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wmE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm0E (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm1E (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wyE
  d_hvT : ∀ τ < h.nT, ∀ p < (Γ.nktNPos t), pl.sig.vT τ p = sr2lnkrtTuNxMkV ks (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnT Λ.G h.Kc p (sr2lnkrtTuNxTW0 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0T (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnT Λ.G h.Kc h.nTg h.nF h.nB (pl.xv τ) (pl.κv τ) dg p) (sr2lnkrtTuNxTW1 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1T (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FT Λ h.t h.Kc ks (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnT (pl.xv τ) p)
  d_hvP : ∀ τ < h.nT, ∀ p < (Γ.nktNPos t), pl.sig.vP τ p = sr2lnkrtTuNxMkV ks (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnP Λ.G h.Kc p (sr2lnkrtTuNxTW0 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0P (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnP Λ.G h.Kc h.nTg h.nF h.nB (pl.lv τ) (pl.k1 τ) dg p) (sr2lnkrtTuNxTW1 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1P (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FP Λ h.t h.Kc ks (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnP (pl.lv τ) p)
  d_hvE : ∀ τ < h.nT, ∀ p < (Γ.nktNPos t), pl.sig.vE τ p = sr2lnkrtTuNxMkV ks (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnE Λ.G h.Kc p (sr2lnkrtTuNxEW0 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0E (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnE Λ.G h.Kc h.nTg h.nF h.nB (pl.κv τ) dg p) (sr2lnkrtTuNxEW1 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1E (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_HYE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FE Λ h.t h.Kc ks (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnE (pl.κv τ) p)
  m_hWmd : ∀ g < sr2lnklG ent, ∀ k < 3, 2 ^ Γ.nktWd g k ≤ Wm + 1
  m_hSp : 16 * (Wm + 2 ^ sg.sig_WnT + Γ.nktNPos t + 4) + sg.sig_WnT + (h.DWE + pl.nE * h.nW) + 2 ≤ lim.space
  m_NR : Sr2lnkrtTuChAMkR lim.word Λ h.t h.Kc h.nB (sr2lnkrtTuAsASMT6_wr Γ 0) (sr2lnkrtTuAsASMT6_wr Γ 1) (sr2lnkrtTuAsASMT6_wr Γ 2) lim.space sg.sig_WnT (Γ.nktNPos t) Wm w0 w1 w2
  r5_hmP : pl.itm.PH = pl.ph.A
  r5_hrclLt : ∀ τ < h.nT, ∀ ρ < pl.lab.cR τ, ∀ g < pl.lab.nLab τ, (pl.lab.vOf τ ρ g).isSome → pl.lab.rcl τ ρ g < F.nCls
  r4_hbv : ∀ q < pl.nE, pl.lab.eg (pl.xq q) ≤ pl.Bd ∧ (pl.F.cls ((pl.xq q).1, pl.π (pl.xq q).2.1)).val ≤ pl.Bd ∧ pl.lab.erow (pl.xq q) ≤ pl.Bd ∧ pl.lab.ename (pl.xq q) ≤ pl.Bd ∧ pl.a1q q ≤ pl.Bd ∧ h.DWE + q * h.nW ≤ lim.space ∧ pl.lab.cR (pl.lab.etup (pl.xq q)) ≤ pl.Bd ∧ pl.lab.cJ (pl.lab.etup (pl.xq q)) ≤ pl.Bd ∧ numR ≤ pl.Bd ∧ pl.nP ≤ pl.Bd ∧ numJ ≤ pl.Bd ∧ nPv ≤ pl.Bd ∧ h.nW ≤ pl.Bd
  x4_hsub : ∀ t' ∈ sr2lnkrtTuAsNU1Tabs h pl, t' ∈ done0
  o_O : Sr2lnkrtTuAsWP5bOut h numR numJ pl




namespace Sr2lnkrtTuAsASMCase
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}

/-- The residual at the single choice of data. -/
abbrev BldRA2AtI (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Dt : Sr2lnkrtTuAsASMBldBData) (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1) : Type :=
  Sr2lnkrtTuAsASMBldRA2At I.split I.steps (I.split.fp I.steps I.φ) I.inst (I.fam.pv I.π) (I.fam.frame I.φ) Dt.cfg
    (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) (I.shape nE) (I.rtCsr B H μ1 hm) I.ξ I.B0 0 (L.np - 1) I.nP U.lst U.qf
    I.bldBoff I.bldBpj (I.bldBER nE U.xq) U.xq Dt.a1q (I.fullQ nE).phA Dt.vofB Dt.rclB I.lim I.P I.dp I.PB I.RPGBnd I.liveEnd I.Ztail
    Dt.done0 Dt.Λ Dt.ks Dt.dg Dt.Dm (sr2lnkrtTuAsWP1pS I.hT) (sr2lnkrtTuAsWP1pG I.hT) (bldRPpl B H U Dt) Dt.w8
    (bldMJ_sg L nc om I.lim.space I.Zfront) (I.hT) (I.PH) (sr2lnkreWm L nc) (sr2lnkrtTuAsQTDbT (Sr2lnkrtTuAsBldA.sg L nc om).sig_WnT (I.geo.nktNPos I.steps) (sr2lnkreWm L nc)) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreDn18WnC L nc) (I.geo.phis) (I.TUP) (I.PH) (I.POOL) (I.EDG) (CLS) (L.nb) (U.fin) ((I.fam.tups I.φ sr2lcξ0).map fun c => (c.pop, c.sig)) (A.body I.nl I.hb (sr2lnkrmNp L.nb 0)) (QE.body η I.nl (I.hb + 1) (sr2lnkrmNp L.nb 0)) (sr2lnkrtTuAsTDPDivBody (I.nl + 1) (I.nl + 2) I.nl) (sr2lnkrexBody 3 2 (I.nl + 1) (I.nl + 2) I.nl (sr2lnkrtTuAsWP3E L nc)) (QE.H η I.nl (I.hb + 1) (sr2lnkrmNp L.nb 0)) (A.sp I.nl) (I.nl) (I.i) (I.hb) (I.cn) (nE) (I.split.nBlk I.steps) (I.split.nTag I.steps / I.split.nFam I.steps) (I.split.nFam I.steps) (I.numJ) (I.nP) (I.PA) (I.split.nTag I.steps) (fun idx => sr2lnkrtTuAsTQwe I.split I.steps (I.split.fp I.steps I.φ) (I.fam.pv I.π) U.lst (idx / (3 * I.split.nBlk I.steps)) (idx % (3 * I.split.nBlk I.steps))) (I.N) (sr2lnkraE S L η I.N I.es) (sr2lnkraE S L η I.N I.es - (S.st (I.es.map (srExchRate I.N))).A - η) (24 * (sr2lnkrtTuAsSZM L nc η : ℝ)^6) (24 * (sr2lnkrtTuAsSZHM L nc η : ℝ)^6) (24 * (sr2lnkrtTuAsSZIM L nc η : ℝ)^7) (sr2lnkrtTuFiIB I.label I.label.nT) (sr2lnkrtTuFeRB I.label I.label.nT) (sr2lnkrtTuFeSB I.label I.label.nT) (nE) (I.geo.nktNPos I.steps) (L.nb) (sr2lnkrtTuFiIB I.label I.label.nT) (I.inst.capA) (sr2lnkrtTuFiIB I.label I.label.nT)




/-- **The residual of the primed TL'/BE'** (RA2 shrink) over the canonical `Dt := bldRB_Dt`. -/
structure BldRA2Fin (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData) : Type where
  hdn : ∀ t ∈ (bldRB_Dt B H U hnc hη tm sz F).done0, t.1 + t.2.1 ≤ sr2lnkrtTuChAE I.B0 (I.shape nE)
  hpos : 0 < nE
  hNth : bldRA2_Nth L nc om η ≤ I.N
  hAsp : ∀ nl, A.sp nl = Sr2lnkrtTuAsBldA.sp L nc om nl
  htmD : tm.dweV (sr2lnkrtTuAsASMBldI_qfc U.tau (I.shape nE).nE (I.shape nE).nT) = fun idx =>
    sr2lnkrtTuAsTQwe I.split I.steps (I.split.fp I.steps I.φ) (I.fam.pv I.π) U.lst (idx / (3 * I.split.nBlk I.steps))
      (idx % (3 * I.split.nBlk I.steps))
  hd0 : bldRG_pin (bldRB_Dt B H U hnc hη tm sz F) U
  RA : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), BldRA2AtI B H U (bldRB_Dt B H U hnc hη tm sz F) μ1 hm
  EA : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), RTEInAt B H U (bldRB_Dt B H U hnc hη tm sz F) μ1 hm
  hTfin : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), RTTfin B H U (bldRB_Dt B H U hnc hη tm sz F) μ1 hm


end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDWM a: the value bound `Wm' := 2 ^ sr2lnkrfdWm L nc`, the primed canonical `bldWM_Dt`, derived `m_hWmd`

Agent BLDWM, 2026-12-24. Backups `/tmp/asmBLDWMbak/`. Fixes `BldRA3`: `m_hWmd` is false for `Wm = sr2lnkreWm L nc` (a SUM of widths).
## TABLE
| item | status | producer |
|---|---|---|
| `bldWM_Wm L nc := 2 ^ sr2lnkrfdWm L nc` | def | value bound (`Wm' + 1 >= 2^nktWd`) |
| `bldWM_Dt` | def | `bldRB_Dt` with `cfg := bldRB_cfgE .. Wm' ..` (only `Wm` changes; `tF w0 w1 w2` keep `sr2lnkreWm`) |
| `m_hWmd` (at `Wm'`) | D | `sr2lnkrfd_nktWd_le` + `Nat.pow_le_pow_right` (`bldWM_hWmd`) |
| `hsh hDall` (primed `bldRA2_hsh/hDall`) | D | `cfgTie_run` is generic in `Wm` (`bldWM_hsh`, `bldWM_hDall`) |
| `m_hSp` (at `Wm'`) | R / see `BldWMb` | term `16*(2^fdWm + 2^WnT + NPos + 4) + WnT + (DWE + pl.nE*nW) + 2 <= lim.space` |
| `hdn_pin` `bldWM_Dt` = `bldRB_Dt` except `cfg` | rfl lemmas | `bldWM_Dt_*` |
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light Sr2lnkrexG

/-- The value bound of every width: `2 ^ sr2lnkrfdWm` (replaces the sum `sr2lnkreWm` as `Wm`). -/
def bldWM_Wm (L : Sr2LaySpec) (nc : ℕ) : ℕ := 2 ^ sr2lnkrfdWm L nc

namespace Sr2lnkrtTuAsASMCase
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}

/-- The primed canonical `Dt`: `bldRB_Dt` with the value bound `bldWM_Wm` in the `TLBFr`-argument `Wm` of `cfg`. -/
def bldWM_Dt (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData) :
    Sr2lnkrtTuAsASMBldBData :=
  { bldRB_Dt B H U hnc hη tm sz F with
    cfg := bldRB_cfgE I.split I.steps (bldMJ_sg L nc om I.lim.space I.Zfront) (sr2lnkrtTuAsASMΛt L) (fun g => I.geo.ks g)
      (bldRB_Dt1 B H U hnc hη tm sz F).Dm (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) I.hT I.PH (bldWM_Wm L nc)
      (sr2lnkrtTuAsQTDbT (Sr2lnkrtTuAsBldA.sg L nc om).sig_WnT (I.geo.nktNPos I.steps) (bldWM_Wm L nc))
      (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) I.Ztail I.nP }

/-- The size threshold of the WM shrink: `bldRA2_Nth` (the new space term is constant in `(L,nc)`, see `BldWMb`). -/
abbrev bldWM_Nth (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) : ℕ := bldRA2_Nth L nc om η

/-- `m_hWmd` at `Wm := bldWM_Wm L nc` (derived). -/
theorem bldWM_hWmd (g k : ℕ) (hg : g < sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η I.N I.es)) (hk3 : k < 3) :
    2 ^ I.geo.nktWd g k ≤ bldWM_Wm L nc + 1 := by
  have hg' : g < L.nb := by rw [sr2lnks_G] at hg; exact hg
  have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (sr2lnkrfd_nktWd_le (η := η) (N := I.N) (es := I.es) hk hL nc om g k hg' hk3)
  unfold bldWM_Wm
  exact this.trans (Nat.le_succ _)

theorem bldWM_hsh (Dt : Sr2lnkrtTuAsASMBldBData)
    (hAsp : ∀ nl, A.sp nl = Sr2lnkrtTuAsBldA.sp L nc om nl) (hΛ : Dt.Λ = sr2lnkrtTuAsASMΛt L)
    (hcfg : Dt.cfg = bldRB_cfgE I.split I.steps (bldMJ_sg L nc om I.lim.space I.Zfront) Dt.Λ Dt.ks Dt.Dm
      (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) I.hT I.PH (bldWM_Wm L nc)
      (sr2lnkrtTuAsQTDbT (Sr2lnkrtTuAsBldA.sg L nc om).sig_WnT (I.geo.nktNPos I.steps) (bldWM_Wm L nc))
      (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) I.Ztail I.nP) :
    (A.sp I.nl).tail.map (·.sh) = sr2lnkrtTuAsWP1dShs (sr2lnkrtTuAsASMTLBPar (sr2lnksEnt L (sr2lnkpN L nc) nc η I.N I.es)
      Dt.cfg 0 (L.np - 1)) := by
  rw [hAsp, hcfg, hΛ]
  have T := Sr2lnkrtTuAsBldA.cfgTie_run hk hL nc om η I.N I.es { bldMJ_numW L nc om I.lim.space I.Zfront with Wn := Sr2lnkrtTuAsBldA.Wn L nc } rfl
    (sr2lnkrtTuAsASMTLBFr _ I.steps (bldMJ_sg L nc om I.lim.space I.Zfront) (sr2lnkrtTuAsASMΛt L) Dt.ks Dt.Dm
      (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) I.hT I.PH (bldWM_Wm L nc)
      (sr2lnkrtTuAsQTDbT (Sr2lnkrtTuAsBldA.sg L nc om).sig_WnT (I.geo.nktNPos I.steps) (bldWM_Wm L nc))
      (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc))
    I.hT I.PH _ (bldWM_Wm L nc) _ _ _ _ _ I.Ztail I.nP _ _ _ rfl rfl rfl rfl
  have hG := sr2lnks_G L (sr2lnkpN L nc) nc η I.N I.es
  exact Sr2lnkrtTuAsBldA.sp_tail_run L nc om I.nl 0 (L.np - 1) rfl rfl _ _ Dt.Dm
    (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) Dt.ks T hG

theorem bldWM_hDall (Dt : Sr2lnkrtTuAsASMBldBData)
    (hAsp : ∀ nl, A.sp nl = Sr2lnkrtTuAsBldA.sp L nc om nl) (hΛ : Dt.Λ = sr2lnkrtTuAsASMΛt L)
    (hcfg : Dt.cfg = bldRB_cfgE I.split I.steps (bldMJ_sg L nc om I.lim.space I.Zfront) Dt.Λ Dt.ks Dt.Dm
      (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) I.hT I.PH (bldWM_Wm L nc)
      (sr2lnkrtTuAsQTDbT (Sr2lnkrtTuAsBldA.sg L nc om).sig_WnT (I.geo.nktNPos I.steps) (bldWM_Wm L nc))
      (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) I.Ztail I.nP)
    (hdep : Sr2lnkrtTuAsBldA.depAll L nc om ≤ I.N) :
    ∀ sh ∈ sr2lnkrtTuAsWP1dShs (sr2lnkrtTuAsASMTLBPar (sr2lnksEnt L (sr2lnkpN L nc) nc η I.N I.es) Dt.cfg 0 (L.np - 1)),
      ∀ e ∈ sr2lnkrtTuAsWP1dExprs sh, 3 + sr2lnkrexDep e ≤ I.RPGBnd := by
  have hsh := bldWM_hsh (nE := nE) (I := I) Dt hAsp hΛ hcfg
  intro sh hs e he
  rw [← hsh, hAsp, Sr2lnkrtTuAsBldA.sp_tail_sh] at hs
  exact bldRPG_staticDepth I ((Sr2lnkrtTuAsBldA.dep_le L nc om
    (Sr2lnkrtTuAsBldA.mem_static_tail L nc om hs he)).trans hdep)

end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDWM b: the residual `BldWMAt` (= `BldRA2At` minus `m_hWmd`) at `Wm' = bldWM_Wm L nc`, and the `m_hSp` reduction

Agent BLDWM, 2026-12-24. Backups `/tmp/asmBLDWMbak/`.
## TABLE
| item | status | note |
|---|---|---|
| `BldWMAt` / `BldWMAtI` | structure/abbrev | `BldRA2At` with the field `m_hWmd` removed; `Wm := bldWM_Wm L nc` (and `tF w0 w1 w2` unchanged) |
| `m_hSp` (14 fields remain: 7 `d_*`, `m_hSp m_NR`, `r5_hmP r5_hrclLt`, `r4_hbv`, `x4_hsub`, `o_O`) | R | at `Wm'`: `16*(2^fdWm + 2^WnT + NPos + 4) + WnT + (DWE + nE*nW) + 2 <= lim.space` |
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light Sr2lnkrexG

/-- Residual structure of the WM shrink: `BldRA2At` minus `m_hWmd` (derived in `BldWMa`); instantiate with `Wm := bldWM_Wm L nc`. -/
structure Sr2lnkrtTuAsASMBldWMAt
    {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
    (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv)
    {μ0 : ℕ → ℤ} (cfg : Sr2lnkrtTuAsNU1Cfg) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz)
    (csr : SrListCsr inst μ0) (ξ : ℕ → ZMod (2 ^ w)) (B0 pIn pOut nP : ℕ)
    (lst : List (Sr2lcEdge numR numJ nPv)) (qf off pj : ℕ → ℕ)
    (ER : List (Sr2lcEdge numR numJ nPv)) (xq : ℕ → Sr2lcEdge numR numJ nPv) (a1q : ℕ → ℕ) (PHa : ℕ)
    (vofB rclB : ℕ → ℕ → ℕ → ℕ)
    (lim : Limits) (P : Program) (d PB D E Zb : ℕ) (done0 : List Sr2lnkrtTuChATab)
    (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ) (pS pG : ℕ)
    (pl : Sr2lnkrtTuTLPl numR numJ nPv) (w8 : ℕ → ℕ → ℕ)
    (sg : Sr2lnkrtTuAsWP5aFree)
    (hb : ℕ)
    (phSrc : ℕ)
    (Wm : ℕ)
    (tF : ℕ)
    (w0 : ℕ)
    (w1 : ℕ)
    (w2 : ℕ)
    (Wc : ℕ)
    (φs : ℕ → ℕ → ℕ → ℕ → ℤ)
    (TUP : ℕ)
    (PH : ℕ)
    (POOL : ℕ)
    (EDG : ℕ)
    (CLS : ℕ)
    (nbc : ℕ)
    (END : ℕ)
    (cls : List (ℕ × List ℕ))
    (body : Stmt)
    (Eb : Stmt)
    (pdivB : Stmt)
    (ppvB : Stmt)
    (HE : List Stmt)
    (sp : Sr2lnkrtTuAsHSpec)
    (nl : ℕ)
    (ip : ℕ)
    (hbP : ℕ)
    (cn : ℕ → ℕ)
    (nE : ℕ)
    (nB : ℕ)
    (nI : ℕ)
    (nF : ℕ)
    (numJ2 : ℕ)
    (nPJ : ℕ)
    (nPv2 : ℕ)
    (nTg : ℕ)
    (m_dweV : ℕ → ℕ)
    (SZN : ℕ)
    (SZE : ℚ)
    (SZEe : ℚ)
    (SZC1 : ℝ)
    (SZC3 : ℝ)
    (SZC4 : ℝ)
    (SZnU : ℕ)
    (SZnSE : ℕ)
    (SZnSL : ℕ)
    (SZnEd : ℕ)
    (SZnPos : ℕ)
    (SZnGb : ℕ)
    (SZnUb : ℕ)
    (SZcapA : ℕ)
    (SZeRec : ℕ)
    : Type where
  d_Wd : Sr2lnkrtTuAsASMTWord Z t h nP lim Zb Λ ks pl w8 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2)
  d_sig_NT : Sr2lnkrtTuChAMkT lim.word Λ (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FT h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm h.nT pl.xv pl.κv (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0T (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1T (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_JT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WmT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_RmT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnT (Γ.nktNPos t) (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_XT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wmT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm0T (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm1T
  d_sig_NP : Sr2lnkrtTuChAMkT lim.word Λ (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FP h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm h.nT pl.lv pl.k1 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0P (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1P (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_JP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WmP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_RmP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnP (Γ.nktNPos t) (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_XP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wmP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm0P (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm1P
  d_sig_NE : Sr2lnkrtTuChAMkE lim.word Λ (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FE h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm h.nT pl.κv (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0E (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1E (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_HYE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_JE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WmE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_RmE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_ME (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnE (Γ.nktNPos t) (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_XE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wmE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm0E (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm1E (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wyE
  d_hvT : ∀ τ < h.nT, ∀ p < (Γ.nktNPos t), pl.sig.vT τ p = sr2lnkrtTuNxMkV ks (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnT Λ.G h.Kc p (sr2lnkrtTuNxTW0 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0T (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnT Λ.G h.Kc h.nTg h.nF h.nB (pl.xv τ) (pl.κv τ) dg p) (sr2lnkrtTuNxTW1 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1T (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FT Λ h.t h.Kc ks (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnT (pl.xv τ) p)
  d_hvP : ∀ τ < h.nT, ∀ p < (Γ.nktNPos t), pl.sig.vP τ p = sr2lnkrtTuNxMkV ks (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnP Λ.G h.Kc p (sr2lnkrtTuNxTW0 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0P (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnP Λ.G h.Kc h.nTg h.nF h.nB (pl.lv τ) (pl.k1 τ) dg p) (sr2lnkrtTuNxTW1 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1P (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FP Λ h.t h.Kc ks (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnP (pl.lv τ) p)
  d_hvE : ∀ τ < h.nT, ∀ p < (Γ.nktNPos t), pl.sig.vE τ p = sr2lnkrtTuNxMkV ks (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnE Λ.G h.Kc p (sr2lnkrtTuNxEW0 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0E (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnE Λ.G h.Kc h.nTg h.nF h.nB (pl.κv τ) dg p) (sr2lnkrtTuNxEW1 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1E (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_HYE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FE Λ h.t h.Kc ks (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnE (pl.κv τ) p)
  m_hSp : 16 * (Wm + 2 ^ sg.sig_WnT + Γ.nktNPos t + 4) + sg.sig_WnT + (h.DWE + pl.nE * h.nW) + 2 ≤ lim.space
  m_NR : Sr2lnkrtTuChAMkR lim.word Λ h.t h.Kc h.nB (sr2lnkrtTuAsASMT6_wr Γ 0) (sr2lnkrtTuAsASMT6_wr Γ 1) (sr2lnkrtTuAsASMT6_wr Γ 2) lim.space sg.sig_WnT (Γ.nktNPos t) Wm w0 w1 w2
  r5_hmP : pl.itm.PH = pl.ph.A
  r5_hrclLt : ∀ τ < h.nT, ∀ ρ < pl.lab.cR τ, ∀ g < pl.lab.nLab τ, (pl.lab.vOf τ ρ g).isSome → pl.lab.rcl τ ρ g < F.nCls
  r4_hbv : ∀ q < pl.nE, pl.lab.eg (pl.xq q) ≤ pl.Bd ∧ (pl.F.cls ((pl.xq q).1, pl.π (pl.xq q).2.1)).val ≤ pl.Bd ∧ pl.lab.erow (pl.xq q) ≤ pl.Bd ∧ pl.lab.ename (pl.xq q) ≤ pl.Bd ∧ pl.a1q q ≤ pl.Bd ∧ h.DWE + q * h.nW ≤ lim.space ∧ pl.lab.cR (pl.lab.etup (pl.xq q)) ≤ pl.Bd ∧ pl.lab.cJ (pl.lab.etup (pl.xq q)) ≤ pl.Bd ∧ numR ≤ pl.Bd ∧ pl.nP ≤ pl.Bd ∧ numJ ≤ pl.Bd ∧ nPv ≤ pl.Bd ∧ h.nW ≤ pl.Bd
  x4_hsub : ∀ t' ∈ sr2lnkrtTuAsNU1Tabs h pl, t' ∈ done0
  o_O : Sr2lnkrtTuAsWP5bOut h numR numJ pl


namespace Sr2lnkrtTuAsASMCase
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}

/-- The residual at the single choice of data. -/
abbrev BldWMAtI (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Dt : Sr2lnkrtTuAsASMBldBData) (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1) : Type :=
  Sr2lnkrtTuAsASMBldWMAt I.split I.steps (I.split.fp I.steps I.φ) I.inst (I.fam.pv I.π) (I.fam.frame I.φ) Dt.cfg
    (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) (I.shape nE) (I.rtCsr B H μ1 hm) I.ξ I.B0 0 (L.np - 1) I.nP U.lst U.qf
    I.bldBoff I.bldBpj (I.bldBER nE U.xq) U.xq Dt.a1q (I.fullQ nE).phA Dt.vofB Dt.rclB I.lim I.P I.dp I.PB I.RPGBnd I.liveEnd I.Ztail
    Dt.done0 Dt.Λ Dt.ks Dt.dg Dt.Dm (sr2lnkrtTuAsWP1pS I.hT) (sr2lnkrtTuAsWP1pG I.hT) (bldRPpl B H U Dt) Dt.w8
    (bldMJ_sg L nc om I.lim.space I.Zfront) (I.hT) (I.PH) (bldWM_Wm L nc) (sr2lnkrtTuAsQTDbT (Sr2lnkrtTuAsBldA.sg L nc om).sig_WnT (I.geo.nktNPos I.steps) (bldWM_Wm L nc)) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreDn18WnC L nc) (I.geo.phis) (I.TUP) (I.PH) (I.POOL) (I.EDG) (CLS) (L.nb) (U.fin) ((I.fam.tups I.φ sr2lcξ0).map fun c => (c.pop, c.sig)) (A.body I.nl I.hb (sr2lnkrmNp L.nb 0)) (QE.body η I.nl (I.hb + 1) (sr2lnkrmNp L.nb 0)) (sr2lnkrtTuAsTDPDivBody (I.nl + 1) (I.nl + 2) I.nl) (sr2lnkrexBody 3 2 (I.nl + 1) (I.nl + 2) I.nl (sr2lnkrtTuAsWP3E L nc)) (QE.H η I.nl (I.hb + 1) (sr2lnkrmNp L.nb 0)) (A.sp I.nl) (I.nl) (I.i) (I.hb) (I.cn) (nE) (I.split.nBlk I.steps) (I.split.nTag I.steps / I.split.nFam I.steps) (I.split.nFam I.steps) (I.numJ) (I.nP) (I.PA) (I.split.nTag I.steps) (fun idx => sr2lnkrtTuAsTQwe I.split I.steps (I.split.fp I.steps I.φ) (I.fam.pv I.π) U.lst (idx / (3 * I.split.nBlk I.steps)) (idx % (3 * I.split.nBlk I.steps))) (I.N) (sr2lnkraE S L η I.N I.es) (sr2lnkraE S L η I.N I.es - (S.st (I.es.map (srExchRate I.N))).A - η) (24 * (sr2lnkrtTuAsSZM L nc η : ℝ)^6) (24 * (sr2lnkrtTuAsSZHM L nc η : ℝ)^6) (24 * (sr2lnkrtTuAsSZIM L nc η : ℝ)^7) (sr2lnkrtTuFiIB I.label I.label.nT) (sr2lnkrtTuFeRB I.label I.label.nT) (sr2lnkrtTuFeSB I.label I.label.nT) (nE) (I.geo.nktNPos I.steps) (L.nb) (sr2lnkrtTuFiIB I.label I.label.nT) (I.inst.capA) (sr2lnkrtTuFiIB I.label I.label.nT)

/-- `m_hSp` at `Wm' = bldWM_Wm` from the one numeric atom `hC` (the DWE table end is below `PB`, `lim.space = PB + D`). -/
theorem bldWM_hSp (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Dt : Sr2lnkrtTuAsASMBldBData) (S0 : BldBStart I r μ' CLS nE nT)
    (hC : 16 * (bldWM_Wm L nc + 2 ^ (Sr2lnkrtTuAsBldA.sg L nc om).sig_WnT + I.geo.nktNPos I.steps + 4)
      + (Sr2lnkrtTuAsBldA.sg L nc om).sig_WnT + 2 ≤ I.D) :
    16 * (bldWM_Wm L nc + 2 ^ (Sr2lnkrtTuAsBldA.sg L nc om).sig_WnT + I.geo.nktNPos I.steps + 4)
      + (Sr2lnkrtTuAsBldA.sg L nc om).sig_WnT
      + ((I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))).DWE
        + (bldRPpl B H U Dt).nE * (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))).nW) + 2 ≤ I.lim.space := by
  have h1 := (sr2lnkrtTuAsASMT4_lay_le I.B0 (I.shape nE)).1
  have h2 := S0.hEge
  have h3 := I.liveEnd_le
  have h4 := H.hlim
  change 16 * _ + _ + (sr2lnkrtTuLayDWE I.B0 (I.shape nE) + (I.shape nE).nE * (I.shape nE).nW) + 2 ≤ _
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
# BLDWM c: primed `BldRTAtI` / `BldRT_rec` at `Wm := bldWM_Wm L nc`

Agent BLDWM, 2026-12-24. Backups `/tmp/asmBLDWMbak/`. Verbatim copy of the tail of `BldRTc` (`BldRTAtI`, `sr2lnkrtTuAsASMBldRT_rec`) with `Wm := bldWM_Wm L nc`
(`tF w0 w1 w2` keep `sr2lnkreWm`; `d_htF` is still `rfl`).
## TABLE
| item | status |
|---|---|
| `BldWMTAtI` | abbrev: `BldRTAt` at `Wm := bldWM_Wm L nc` (field `m_hWmd` is `2^nktWd <= Wm' + 1`, derived in `BldWMd`) |
-/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.defProp false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light Sr2lnkrexG

namespace Sr2lnkrtTuAsASMCase
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}

/-- The residual at the single choice of data. -/
abbrev BldWMTAtI (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Dt : Sr2lnkrtTuAsASMBldBData) (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1) : Type :=
  Sr2lnkrtTuAsASMBldRTAt I.split I.steps (I.split.fp I.steps I.φ) I.inst (I.fam.pv I.π) (I.fam.frame I.φ) Dt.cfg
    (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) (I.shape nE) (I.rtCsr B H μ1 hm) I.ξ I.B0 0 (L.np - 1) I.nP U.lst U.qf
    I.bldBoff I.bldBpj (I.bldBER nE U.xq) U.xq Dt.a1q (I.fullQ nE).phA Dt.vofB Dt.rclB I.lim I.P I.dp I.PB I.RPGBnd I.liveEnd I.Ztail
    Dt.done0 Dt.Λ Dt.ks Dt.dg Dt.Dm (sr2lnkrtTuAsWP1pS I.hT) (sr2lnkrtTuAsWP1pG I.hT) (bldRPpl B H U Dt) Dt.w8
    (bldMJ_sg L nc om I.lim.space I.Zfront) (I.hT) (I.PH) (bldWM_Wm L nc) (sr2lnkrtTuAsQTDbT (Sr2lnkrtTuAsBldA.sg L nc om).sig_WnT (I.geo.nktNPos I.steps) (bldWM_Wm L nc)) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreDn18WnC L nc) (I.geo.phis) (I.TUP) (I.PH) (I.POOL) (I.EDG) (CLS) (L.nb) (U.fin) ((I.fam.tups I.φ sr2lcξ0).map fun c => (c.pop, c.sig)) (A.body I.nl I.hb (sr2lnkrmNp L.nb 0)) (QE.body η I.nl (I.hb + 1) (sr2lnkrmNp L.nb 0)) (sr2lnkrtTuAsTDPDivBody (I.nl + 1) (I.nl + 2) I.nl) (sr2lnkrexBody 3 2 (I.nl + 1) (I.nl + 2) I.nl (sr2lnkrtTuAsWP3E L nc)) (QE.H η I.nl (I.hb + 1) (sr2lnkrmNp L.nb 0)) (A.sp I.nl) (I.nl) (I.i) (I.hb) (I.cn) (nE) (I.split.nBlk I.steps) (I.split.nTag I.steps / I.split.nFam I.steps) (I.split.nFam I.steps) (I.numJ) (I.nP) (I.PA) (I.split.nTag I.steps) (fun idx => sr2lnkrtTuAsTQwe I.split I.steps (I.split.fp I.steps I.φ) (I.fam.pv I.π) U.lst (idx / (3 * I.split.nBlk I.steps)) (idx % (3 * I.split.nBlk I.steps))) (I.N) (sr2lnkraE S L η I.N I.es) (sr2lnkraE S L η I.N I.es - (S.st (I.es.map (srExchRate I.N))).A - η) (24 * (sr2lnkrtTuAsSZM L nc η : ℝ)^6) (24 * (sr2lnkrtTuAsSZHM L nc η : ℝ)^6) (24 * (sr2lnkrtTuAsSZIM L nc η : ℝ)^7) (sr2lnkrtTuFiIB I.label I.label.nT) (sr2lnkrtTuFeRB I.label I.label.nT) (sr2lnkrtTuFeSB I.label I.label.nT) (nE) (I.geo.nktNPos I.steps) (L.nb) (sr2lnkrtTuFiIB I.label I.label.nT) (I.inst.capA) (sr2lnkrtTuFiIB I.label I.label.nT)

set_option maxHeartbeats 6000000 in
def bldWM_rec (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Dt : Sr2lnkrtTuAsASMBldBData) (S0 : BldBStart I r μ' CLS nE nT) (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hη : 0 < η) (hnc : 0 < nc)
    (hdn : ∀ t ∈ Dt.done0, t.1 + t.2.1 ≤ sr2lnkrtTuChAE I.B0 (I.shape nE))
    (hpos : 0 < nE) (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1)
    (hΛ : Dt.Λ = sr2lnkrtTuAsASMΛt L)
    (hksT : ∀ g < L.nb, (Dt.ks g : ℤ) = (sr2lnkraPar L nc η 0 [] I.N I.es).getD (sr2lnkrmM L.nb + 32 + g) 0)
    (R : BldWMTAtI B H U Dt μ1 hm) :
    Sr2lnkrtTuAsASMBldRTRes I.split I.steps (I.split.fp I.steps I.φ) I.inst (I.fam.pv I.π) (I.fam.frame I.φ) Dt.cfg
    (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) (I.shape nE) (I.rtCsr B H μ1 hm) I.ξ I.B0 0 (L.np - 1) I.nP U.lst U.qf
    I.bldBoff I.bldBpj (I.bldBER nE U.xq) U.xq Dt.a1q (I.fullQ nE).phA Dt.vofB Dt.rclB I.lim I.P I.dp I.PB I.RPGBnd I.liveEnd I.Ztail
    Dt.done0 Dt.Λ Dt.ks Dt.dg Dt.Dm (sr2lnkrtTuAsWP1pS I.hT) (sr2lnkrtTuAsWP1pG I.hT) (bldRPpl B H U Dt) Dt.w8 := by
  refine
  { 
sg := bldMJ_sg L nc om I.lim.space I.Zfront,
    hb := I.hT,
    phSrc := I.PH,
    Wm := bldWM_Wm L nc,
    tF := sr2lnkrtTuAsQTDbT (Sr2lnkrtTuAsBldA.sg L nc om).sig_WnT (I.geo.nktNPos I.steps) (bldWM_Wm L nc),
    w0 := sr2lnkreWm L nc,
    w1 := sr2lnkreWm L nc,
    w2 := sr2lnkreWm L nc,
    Wc := sr2lnkreDn18WnC L nc,
    φs := I.geo.phis,
    TUP := I.TUP,
    PH := I.PH,
    POOL := I.POOL,
    EDG := I.EDG,
    CLS := CLS,
    nbc := L.nb,
    END := U.fin,
    cls := (I.fam.tups I.φ sr2lcξ0).map fun c => (c.pop, c.sig),
    body := A.body I.nl I.hb (sr2lnkrmNp L.nb 0),
    Eb := QE.body η I.nl (I.hb + 1) (sr2lnkrmNp L.nb 0),
    pdivB := sr2lnkrtTuAsTDPDivBody (I.nl + 1) (I.nl + 2) I.nl,
    ppvB := sr2lnkrexBody 3 2 (I.nl + 1) (I.nl + 2) I.nl (sr2lnkrtTuAsWP3E L nc),
    HE := QE.H η I.nl (I.hb + 1) (sr2lnkrmNp L.nb 0),
    sp := A.sp I.nl,
    nl := I.nl,
    ip := I.i,
    hbP := I.hb,
    cn := I.cn,
    nE := nE,
    nB := I.split.nBlk I.steps,
    nI := I.split.nTag I.steps / I.split.nFam I.steps,
    nF := I.split.nFam I.steps,
    numJ2 := I.numJ,
    nPJ := I.nP,
    nPv2 := I.PA,
    nTg := I.split.nTag I.steps,
    geo := bldRT_geo B H U Dt μ1 hm,
    hsp := bldRT_hsp H,
    hphSrcPH := rfl,
    hcfgPH := by rw [R.d_hcfg]; rfl,
    hcfgZb := by rw [R.d_hcfg]; rfl,
    hzdef := rfl,
    d_Wb := R.d_Wb,
    d_Wd := R.d_Wd,
    d_hFrame := rfl,
    d_hex := ⟨rfl, rfl⟩,
    d_G := R.d_G,
    d_hWnT := (Sr2lnkrtTuAsBldA.Wn_eq hk hL nc om η I.N I.es).symm,
    d_hNW := R.d_hNW,
    d_htF := rfl,
    d_hks := R.d_hks,
    d_hcfg := R.d_hcfg,
    d_hPA := rfl,
    d_hth := rfl,
    d_eg_hKc := rfl,
    d_hG := R.d_hG,
    d_hnP1 := R.d_hnP1,
    d_htG := R.d_htG,
    d_hKc := bldD_hKc S0,
    d_sig_NT := R.d_sig_NT,
    d_sig_NP := R.d_sig_NP,
    d_sig_NE := R.d_sig_NE,
    d_hvT := R.d_hvT,
    d_hvP := R.d_hvP,
    d_hvE := R.d_hvE,
    d_hPVh := rfl,
    m_dweV := fun idx => sr2lnkrtTuAsTQwe I.split I.steps (I.split.fp I.steps I.φ) (I.fam.pv I.π) U.lst (idx / (3 * I.split.nBlk I.steps)) (idx % (3 * I.split.nBlk I.steps)),
    m_hmem := R.m_hmem,
    m_hdv := fun _ => rfl,
    m_hnW3 := R.m_hnW3,
    m_hAer := R.m_hAer,
    m_hAen := R.m_hAen,
    m_hWmd := R.m_hWmd,
    m_hSp := R.m_hSp,
    m_NR := R.m_NR,
    i_Room := bldRT_room B H μ1 hm,
    i_hTB := S0.hB0,
    i_hB0PB := by have h1 := (sr2lnkrtTuAsASMT4_lay_le I.B0 (I.shape nE)).2.2.2; have h2 := S0.hEge; have h3 := I.liveEnd_le; omega,
    i_hEE := Nat.sub_le _ _,
    i_hEND := U.i_hEND,
    i_hEDGPB := B.i_hEDGPB,
    i_hPBsp := H.i_hPBsp,
    i_hPHle := H.hpb,
    i_hPH := bldRT_hPH B H μ1 hm,
    i_hw2Z := R.i_hw2Z,
    i_hPoolIn := bldRT_hPool B H μ1 hm,
    i_hPoolB := H.pre.pool_below,
    i_Loc := bldRT_loc B H U μ1 hm,
    i_hLst := bldRT_lst B H U hpos μ1 hm,
    i_hxq := U.i_hxq,
    i_hxqmem := U.i_hxqmem,
    i_hLab := fun x hx => by have := U.i_hLab x hx; rw [← U.nT_eq] at this; exact this,
    i_hqf := fun τ hτ => U.i_hqf τ (by rw [← U.nT_eq]; exact hτ),
    i_hnR := S0.counts.nR_le.trans I.count_le_tail,
    i_hnJ := S0.counts.nJ_le.trans I.count_le_tail,
    i_hnPv := by rw [H.nPv_eq hnc hη.le]; exact S0.counts.nPA_le.trans I.count_le_tail,
    i_hnW := R.i_hnW,
    i_hnPz := S0.counts.nP_le.trans I.count_le_tail,
    i_hnCls := R.i_hnCls,
    i_hw8 := R.i_hw8,
    i_ha1def := R.i_ha1def,
    i_hvB := R.i_hvB,
    i_hrB := R.i_hrB,
    i_hdLe := rfl,
    i_hAr := R.i_hAr,
    i_hEsp := I.liveEnd_le.trans H.i_hPBsp,
    i_hdoneE := fun t ht => (hdn t ht).trans S0.hEge,
    i_hDWEsp := R.i_hDWEsp,
    r5_hEI0 := (B.empty_starts H S0.hB0).1,
    r5_hLV0 := (B.empty_starts H S0.hB0).2.1,
    r5_hST0 := (B.empty_starts H S0.hB0).2.2,
    r5_hmV := R.r5_hmV,
    r5_hmR := R.r5_hmR,
    r5_hmP := R.r5_hmP,
    r5_hrclLt := R.r5_hrclLt,
    r4_hlow := R.r4_hlow,
    r4_hqf := U.r4_hqf,
    r4_hHv := R.r4_hHv,
    C := bldRT_C (h := I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) H S0 Dt hΛ hksT μ1 hm (by unfold bldRPh; rfl) R.CA,
    r4_hTag := S0.counts.nTg_le.trans I.count_le_tail,
    r4_hFam := S0.counts.nF_le.trans I.count_le_tail,
    r4_hnI0 := I.nI_pos,
    r4_hnIdef := R.r4_hnIdef,
    r4_h1J := U.r4_h1J,
    r4_hbv := R.r4_hbv,
    r4_hnB := R.r4_hnB,
    r4_hpInZ := Nat.zero_le _,
    r4_hpOutZ := R.r4_hpOutZ,
    x4_hsub := R.x4_hsub,
    x4_hS := (S0.tight.placement H U hset hF hnc hη Dt.done0 hdn (Tot := 0) (Nat.zero_le _)).1,
    x4_hE := R.x4_hE,
    x4_hEPB := I.liveEnd_le,
    x4_hZsp := (Nat.mul_le_mul_left 2 (I.tail_le (H.hZb hset hF hη))).trans H.wide_cells,
    x4_hd := R.x4_hd,
    x4_hChAE := S0.hEge,
    x4_hnPle := by rw [H.nPv_eq hnc hη.le]; exact (H.nP_lt_PA hnc hη.le).le,
    x4_hnPvInv := R.x4_hnPvInv,
    SZN := I.N,
    SZE := sr2lnkraE S L η I.N I.es,
    SZEe := sr2lnkraE S L η I.N I.es - (S.st (I.es.map (srExchRate I.N))).A - η,
    SZC1 := 24 * (sr2lnkrtTuAsSZM L nc η : ℝ)^6,
    SZC3 := 24 * (sr2lnkrtTuAsSZHM L nc η : ℝ)^6,
    SZC4 := 24 * (sr2lnkrtTuAsSZIM L nc η : ℝ)^7,
    SZnU := sr2lnkrtTuFiIB I.label I.label.nT,
    SZnSE := sr2lnkrtTuFeRB I.label I.label.nT,
    SZnSL := sr2lnkrtTuFeSB I.label I.label.nT,
    SZnEd := nE,
    SZnPos := I.geo.nktNPos I.steps,
    SZnGb := L.nb,
    SZnUb := sr2lnkrtTuFiIB I.label I.label.nT,
    SZcapA := I.inst.capA,
    SZeRec := sr2lnkrtTuFiIB I.label I.label.nT,
    SZ := S0.tight,
    hnEd := le_rfl,
    hnGb := R.hnGb,
    hNpos := le_rfl,
    x4_hU := le_rfl,
    x4_hEz := le_rfl,
    x4_hL := le_rfl,
    a_ := U.atoms H hset hF hη,
    p_hAt := Sr2lnkrtTuAsPrefill.prefix_at H.hin,
    p_hnl := R.p_hnl,
    p_hsh := R.p_hsh,
    p_hhb := by rw [R.d_hcfg]; rfl,
    p_hpS := rfl,
    p_hpG := rfl,
    p_hStd := H.p_hStd,
    p_hDall := R.p_hDall,
    pb_hWb := by rw [H.hlim]; exact (H.tail_word (nT := I.label.nT) (H.hZb hset hF hη) (by rw [U.nT_eq]; exact S0.counts.nT_le) S0.counts.nR_le S0.counts.nJ_le).1,
    pb_hBW := by rw [H.hlim]; exact (H.tail_word (nT := I.label.nT) (H.hZb hset hF hη) (by rw [U.nT_eq]; exact S0.counts.nT_le) S0.counts.nR_le S0.counts.nJ_le).2,
    o_O := R.o_O }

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
# BLDWM d: `BldWMAtI -> BldWMTAtI`, the primed `BldWMTFin`/TL'/BE', and the final record `BldWMFin` (replaces `BldRA2Fin`)

Agent BLDWM, 2026-12-24. Backups `/tmp/asmBLDWMbak/`.
## TABLE
| item | status |
|---|---|
| `bldWM_toAt` | `BldRA2At`-style conversion of the 14 residual atoms + derived ones to `BldWMAtI` (copy of `bldRA2_toRAi` minus `m_hWmd`, with `Wm'`) |
| `bldWM_toRT` | copy of `bldRAi_toRT` with `m_hWmd := bldWM_hWmd` (DERIVED) |
| `BldWMTFin`, `bldWM_TL'`, `bldWM_ein`, `bldWM_BE'` | copies of `RTd` at `BldWMTAtI`, `bldWM_rec` |
| `BldWMFin`, `BldWMFin.toRT` | final record (fields of `BldRA2Fin` with `Dt := bldWM_Dt`, `RA : BldWMAtI`) and conversion to `BldWMTFin` |
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light Sr2lnkrexG

namespace Sr2lnkrtTuAsASMCase
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}


/-- **THE ONE RESIDUAL of TL'/BE'.** See the TABLE in the file docstring. -/
structure BldWMTFin (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData) : Type where
  hdn : ∀ t ∈ Dt.done0, t.1 + t.2.1 ≤ sr2lnkrtTuChAE I.B0 (I.shape nE)
  hpos : 0 < nE
  hΛ : Dt.Λ = sr2lnkrtTuAsASMΛt L
  hksT : ∀ g < L.nb, (Dt.ks g : ℤ) = (sr2lnkraPar L nc η 0 [] I.N I.es).getD (sr2lnkrmM L.nb + 32 + g) 0
  hBud : Dt.Bud = I.PB
  RA : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), BldWMTAtI B H U Dt μ1 hm
  EA : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), RTEInAt B H U Dt μ1 hm
  hTfin : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), RTTfin B H U Dt μ1 hm

/-- **TL'**. -/
theorem bldWM_TL' (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData)
    (S0 : BldBStart I r μ' CLS nE nT) (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hη : 0 < η) (hnc : 0 < nc)
    (X : BldWMTFin B H U Dt) (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1) : RTTLTy B H U Dt μ1 :=
  sr2lnkrtTuAsASMBldRT_TL (R := bldWM_rec B H U Dt S0 hset hF hη hnc X.hdn X.hpos μ1 hm X.hΛ X.hksT (X.RA μ1 hm))

/-- The `EIn` of the back end at the primed data. -/
theorem bldWM_ein (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData)
    (S0 : BldBStart I r μ' CLS nE nT) (X : BldWMTFin B H U Dt) (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1) :
    Sr2lnkrtTuAsASMEIn I.lim I.P I.dp (I.rtCsr B H μ1 hm) I.ξ (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE)))
    (I.shape nE) I.B0 I.PB I.RPGBnd I.liveEnd I.EDG I.TUP I.EDG (sr2lnkrtTuAsWP1c m) (sr2lnkrtTuAsWP1K m + 528) (I.hT + 78 + I.tsz)
    Dt.Bud (bldRPpl B H U Dt) Dt.done0 μ1 (I.mem μ') I.bldBoff I.bldBpj Dt.cj Dt.rclv Dt.vofv Dt.inv0 Dt.jofv I.post := by
  refine Sr2lnkrtTuAsBldEInAt.toEIn (X.EA μ1 hm) (hRp := ?_) (hμlow := fun a ha => rt_ag hm a (by have := B.hTE; have := B.i_hEDGPB; omega))
    (hB0PB := ?_) (hEDG := ?_) (hRECE := rfl) (hE := ?_) (hlr := rt_hlr B H μ1 hm) (hB0 := rfl) (hzlab := rfl) (hzT := rfl)
  · rw [X.hBud]; exact B.hRp H
  · exact (((Nat.le_add_right _ _).trans (sr2lnkrtTuAsASMT4_lay_le I.B0 (I.shape nE)).2.2.2).trans S0.hEge).trans I.liveEnd_le
  · have := S0.hlay.2
    unfold liveEnd at *
    omega
  · exact (Nat.le_add_right _ _).trans S0.hEge

/-- **BE'**. -/
theorem bldWM_BE' (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData)
    (S0 : BldBStart I r μ' CLS nE nT) (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hη : 0 < η) (hnc : 0 < nc)
    (X : BldWMTFin B H U Dt) (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1) : RTBETy B H U Dt μ1 :=
  sr2lnkrtTuAsASMBldRT_BE (R := bldWM_rec B H U Dt S0 hset hF hη hnc X.hdn X.hpos μ1 hm X.hΛ X.hksT (X.RA μ1 hm))
    (I := bldWM_ein B H U Dt S0 X μ1 hm) (hT := X.hTfin μ1 hm)

/-- **The residual of the WM-primed TL'/BE'** over the canonical `Dt := bldWM_Dt` (replaces `BldRA2Fin`; `m_hWmd` is derived). -/
structure BldWMFin (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData) : Type where
  hdn : ∀ t ∈ (bldWM_Dt B H U hnc hη tm sz F).done0, t.1 + t.2.1 ≤ sr2lnkrtTuChAE I.B0 (I.shape nE)
  hpos : 0 < nE
  hNth : bldWM_Nth L nc om η ≤ I.N
  hAsp : ∀ nl, A.sp nl = Sr2lnkrtTuAsBldA.sp L nc om nl
  htmD : tm.dweV (sr2lnkrtTuAsASMBldI_qfc U.tau (I.shape nE).nE (I.shape nE).nT) = fun idx =>
    sr2lnkrtTuAsTQwe I.split I.steps (I.split.fp I.steps I.φ) (I.fam.pv I.π) U.lst (idx / (3 * I.split.nBlk I.steps))
      (idx % (3 * I.split.nBlk I.steps))
  hd0 : bldRG_pin (bldWM_Dt B H U hnc hη tm sz F) U
  RA : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), BldWMAtI B H U (bldWM_Dt B H U hnc hη tm sz F) μ1 hm
  EA : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), RTEInAt B H U (bldWM_Dt B H U hnc hη tm sz F) μ1 hm
  hTfin : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), RTTfin B H U (bldWM_Dt B H U hnc hη tm sz F) μ1 hm


end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDWM e: `BldWMRes'` and `bldWM_sy'` (copies of `BldRIRes'` / `bldRIF_sy'` of `RSb` at the `Wm'`-primed TL'/BE')

Agent BLDWM, 2026-12-24. Backups `/tmp/asmBLDWMbak/`. Verbatim copy of `RSb` with `RA : BldWMTAtI`, `fin : BldWMTFin`, `TL/BE := bldWM_TL'/bldWM_BE'`.
## TABLE
| item | status |
|---|---|
| `BldWMRes'` | structure (fields of `BldRIRes'`, `RA : BldWMTAtI B H U Dt`) |
| `BldWMRes'.fin` | `BldWMTFin` |
-/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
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

/-- **THE ONE RESIDUAL** of the integrated run. See the TABLE in the file docstring. -/
structure BldWMRes' (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type where
  RO' : BldRORes' B H U Tl Dt hnc hη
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
# BLDMW a: layout bounds of the 11 `NU1Tabs` tables (for `done0⁺ := roDone ++ NU1Tabs`)

Agent BLDMW, 2026-12-24. Backups `/tmp/asmBLDMWbak/`. Pure layout facts; generic in `h pl` via the ties (`rfl` at `bldRPpl`).
## TABLE (why `done0⁺`)
`Sr2lnkrtTuNum` (the `num` field of `TP15Tail`, contract field `FRes2.TL`) has the EXACT fields `mCR mCJ mOJ mOW mID mCx mCk mCb mCl mCd mCk1 : (pl.. , .., pl.f) ∈ done0`. With
the front tables only these are false (`pl.cr/cj` zero-extended, `pl.oj/ow` too; front tables hold `Q.cr`, `XpV Q.cr 1` with `cR ≥ 1`). FIX: `done0⁺ := roDone ++ NU1Tabs h pl_old`.
| item | statement | status |
|---|---|---|
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light

section
variable {numR numJ nPv : ℕ}

theorem bldMW_NU1_bd (B0 : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv) (pl : Sr2lnkrtTuTLPl numR numJ nPv)
    (eID : pl.ID = sr2lnkrtTuChAID B0 z) (eCR : pl.CRa = sr2lnkrtTuChACR B0 z ∧ pl.nCR = z.nT)
    (eCJ : pl.CJa = sr2lnkrtTuChACJ B0 z ∧ pl.nCJ = z.nT)
    (eOJ : pl.OJa = sr2lnkrtTuLayOJ B0 z ∧ pl.nOJ = z.nT + 1) (eOW : pl.OWa = sr2lnkrtTuLayOW B0 ∧ pl.nOW = z.nT + 1)
    (hnT : h.nT = z.nT) (hCx : h.Cx = sr2lnkrtTuLayCx B0 z) (hCk : h.Ck = sr2lnkrtTuLayCk B0 z)
    (hCb : h.Cb = sr2lnkrtTuLayCb B0 z) (hCl : h.Cl = sr2lnkrtTuLayCl B0 z) (hCd : h.Cd = sr2lnkrtTuLayCd B0 z)
    (hCk1 : h.Ck1 = sr2lnkrtTuLayCk1 B0 z) :
    ∀ t ∈ sr2lnkrtTuAsNU1Tabs h pl, B0 + sr2lnkrtTuLayK ≤ t.1 ∧ t.1 + t.2.1 ≤ sr2lnkrtTuChAE B0 z := by
  obtain ⟨eCR1, eCR2⟩ := eCR
  obtain ⟨eCJ1, eCJ2⟩ := eCJ
  obtain ⟨eOJ1, eOJ2⟩ := eOJ
  obtain ⟨eOW1, eOW2⟩ := eOW
  intro t ht
  simp only [sr2lnkrtTuAsNU1Tabs, List.mem_cons, List.not_mem_nil, or_false] at ht
  have key : B0 + sr2lnkrtTuLayK ≤ sr2lnkrtTuLayCx B0 z ∧ B0 + sr2lnkrtTuLayK ≤ sr2lnkrtTuLayCk B0 z ∧
      B0 + sr2lnkrtTuLayK ≤ sr2lnkrtTuLayCb B0 z ∧ B0 + sr2lnkrtTuLayK ≤ sr2lnkrtTuLayCl B0 z ∧
      B0 + sr2lnkrtTuLayK ≤ sr2lnkrtTuLayCd B0 z ∧ B0 + sr2lnkrtTuLayK ≤ sr2lnkrtTuLayCk1 B0 z ∧
      B0 + sr2lnkrtTuLayK ≤ sr2lnkrtTuLayOJ B0 z ∧ B0 + sr2lnkrtTuLayK ≤ sr2lnkrtTuChAID B0 z ∧
      B0 + sr2lnkrtTuLayK ≤ sr2lnkrtTuChACR B0 z ∧ B0 + sr2lnkrtTuLayK ≤ sr2lnkrtTuChACJ B0 z ∧
      sr2lnkrtTuChAID B0 z + (z.nT + 1) ≤ sr2lnkrtTuChAE B0 z ∧ sr2lnkrtTuChACR B0 z + z.nT ≤ sr2lnkrtTuChAE B0 z ∧
      sr2lnkrtTuChACJ B0 z + z.nT ≤ sr2lnkrtTuChAE B0 z ∧ sr2lnkrtTuLayOJ B0 z + (z.nT + 1) ≤ sr2lnkrtTuChAE B0 z ∧
      sr2lnkrtTuLayOW B0 + (z.nT + 1) ≤ sr2lnkrtTuChAE B0 z ∧
      sr2lnkrtTuLayCx B0 z + z.nT ≤ sr2lnkrtTuChAE B0 z ∧ sr2lnkrtTuLayCk B0 z + z.nT ≤ sr2lnkrtTuChAE B0 z ∧
      sr2lnkrtTuLayCb B0 z + z.nT ≤ sr2lnkrtTuChAE B0 z ∧ sr2lnkrtTuLayCl B0 z + z.nT ≤ sr2lnkrtTuChAE B0 z ∧
      sr2lnkrtTuLayCd B0 z + z.nT ≤ sr2lnkrtTuChAE B0 z ∧ sr2lnkrtTuLayCk1 B0 z + z.nT ≤ sr2lnkrtTuChAE B0 z := by
    simp only [sr2lnkrtTuChAE, sr2lnkrtTuLayEnd, sr2lnkrtTuChAID, sr2lnkrtTuChACR, sr2lnkrtTuChACN, sr2lnkrtTuChACJ,
      sr2lnkrtTuLayJOF, sr2lnkrtTuLayINV, sr2lnkrtTuLayVOF, sr2lnkrtTuLayRCL, sr2lnkrtTuLayMKX, sr2lnkrtTuLayMKT,
      sr2lnkrtTuLayNB, sr2lnkrtTuLayWB, sr2lnkrtTuLayDWE, sr2lnkrtTuLayCk1,
      sr2lnkrtTuLayCd, sr2lnkrtTuLayCl, sr2lnkrtTuLayCb, sr2lnkrtTuLayCk, sr2lnkrtTuLayCx, sr2lnkrtTuLayREP,
      sr2lnkrtTuLayOJ, sr2lnkrtTuLayON, sr2lnkrtTuLayOW, sr2lnkrtTuLayH]
    generalize z.nE * z.nW = a
    generalize z.nW * z.totW = b
    generalize z.nI * z.totW = c
    generalize z.nW * z.totN = d
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := key
  have hOW : B0 + sr2lnkrtTuLayK ≤ sr2lnkrtTuLayOW B0 := by
    unfold sr2lnkrtTuLayOW sr2lnkrtTuLayH; omega
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;>
    first
    | (rw [eID, hnT]; exact ⟨k8, e1⟩)
    | (rw [eCR1, eCR2]; exact ⟨k9, e2⟩)
    | (rw [eCJ1, eCJ2]; exact ⟨k10, e3⟩)
    | (rw [eOJ1, eOJ2]; exact ⟨k7, e4⟩)
    | (rw [eOW1, eOW2]; exact ⟨hOW, e5⟩)
    | (rw [hCx, hnT]; exact ⟨k1, e6⟩)
    | (rw [hCk, hnT]; exact ⟨k2, e7⟩)
    | (rw [hCb, hnT]; exact ⟨k3, e8⟩)
    | (rw [hCl, hnT]; exact ⟨k4, e9⟩)
    | (rw [hCd, hnT]; exact ⟨k5, e10⟩)
    | (rw [hCk1, hnT]; exact ⟨k6, e11⟩)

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


/-!
# BLDMW b: `done0⁺ := roDone ++ NU1Tabs` (`roDoneP`, `roDoneIBP`), its bounds, and `pl' = pl_old`

Agent BLDMW, 2026-12-24. Backups `/tmp/asmBLDMWbak/`. Prefix `bldMW_`.
## TABLE
| item | statement | status |
|---|---|---|
| `bldMW_Dt0 U Dt` | `Dt` with `done0 := roDone` (the pre-image used to build `pl_old`) | def |
| `bldMW_N B H U Dt` | `NU1Tabs h (bldRPpl B H U (bldMW_Dt0 U Dt))` (11 tables of `pl_old`) | def |
| `roDoneP`, `roDoneIBP` | `roDone ++ bldMW_N`, `labels g nl :: roDoneP` (the primed R1-level and IB-level lists) | defs |
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light

theorem bldMW_fold_gen (c : ℕ) (l : List Sr2lnkrtTuChATab) :
    l.foldr (fun t m => max (t.1 + t.2.1) m) c = max c (l.foldr (fun t m => max (t.1 + t.2.1) m) 0) := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.foldr_cons, ih]; omega

theorem bldMW_fold_le (N : List Sr2lnkrtTuChATab) (b : ℕ) (hN : ∀ t ∈ N, t.1 + t.2.1 ≤ b) :
    N.foldr (fun t m => max (t.1 + t.2.1) m) 0 ≤ b := by
  induction N with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons]
    have h1 := hN a (by simp)
    have h2 := ih (fun t ht => hN t (by simp [ht]))
    omega

theorem bldMW_S0_append (B0 : ℕ) (z : Sr2lnkrtTuSz) (l N : List Sr2lnkrtTuChATab)
    (hN : ∀ t ∈ N, t.1 + t.2.1 ≤ sr2lnkrtTuChAE B0 z) :
    sr2lnkrtTuAsPL1S0 B0 z (l ++ N) = sr2lnkrtTuAsPL1S0 B0 z l := by
  have h1 := bldMW_fold_le N _ hN
  have hz : sr2lnkrtTuChAE B0 z ≤ sr2lnkrtTuChAE B0 z + z.nTg := Nat.le_add_right _ _
  unfold sr2lnkrtTuAsPL1S0
  rw [List.foldr_append, bldMW_fold_gen _ l]
  omega

namespace Sr2lnkrtTuAsASMCase
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}

/-- `Dt` with `done0 := roDone` (builds `pl_old`). -/
def bldMW_Dt0 (U : I.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData) : Sr2lnkrtTuAsASMBldBData :=
  { Dt with done0 := I.roDone nE CLS U Dt }

/-- The 11 `NU1Tabs` of `pl_old`. -/
def bldMW_N (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData) :
    List Sr2lnkrtTuChATab :=
  sr2lnkrtTuAsNU1Tabs (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) (bldRPpl B H U (bldMW_Dt0 U Dt))

/-- The primed R1-level done list `done0⁺`. -/
def roDoneP (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData) :
    List Sr2lnkrtTuChATab :=
  I.roDone nE CLS U Dt ++ bldMW_N B H U Dt

/-- The primed IB-level done list `labels g nl :: done0⁺`. -/
def roDoneIBP (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData)
    (nl : ℕ → ℕ) : List Sr2lnkrtTuChATab :=
  Sr2lnkrtTuAsPrefill.labels (I.roG nE CLS) nl :: I.roDoneP B H U Dt

theorem bldMW_N_bd (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData) :
    ∀ t ∈ bldMW_N B H U Dt, I.B0 + sr2lnkrtTuLayK ≤ t.1 ∧ t.1 + t.2.1 ≤ sr2lnkrtTuChAE I.B0 (I.shape nE) :=
  bldMW_NU1_bd I.B0 (I.shape nE) _ _ rfl ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl

theorem bldMW_pl_eq (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData)
    (hd : Dt.done0 = I.roDoneP B H U Dt) : bldRPpl B H U Dt = bldRPpl B H U (bldMW_Dt0 U Dt) := by
  unfold bldRPpl
  have e : sr2lnkrtTuAsPL1S0 I.B0 (I.shape nE) Dt.done0 = sr2lnkrtTuAsPL1S0 I.B0 (I.shape nE) (bldMW_Dt0 U Dt).done0 := by
    rw [hd]
    exact bldMW_S0_append _ _ _ _ (fun t ht => (bldMW_N_bd B H U Dt t ht).2)
  rw [e]
  rfl

theorem bldMW_hsub (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData)
    (hd : Dt.done0 = I.roDoneP B H U Dt) :
    ∀ t' ∈ sr2lnkrtTuAsNU1Tabs (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) (bldRPpl B H U Dt), t' ∈ Dt.done0 := by
  intro t ht
  rw [bldMW_pl_eq B H U Dt hd] at ht
  rw [hd]
  exact List.mem_append_right _ ht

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
# BLDMW c: `BldMWORes'` (primed `BldRORes'`: R1 at `done := roDoneP`, pins `hd0 : done0 = roDoneP`, `hdIB' : doneIB = roDoneIBP`)

Agent BLDMW, 2026-12-24. Backups `/tmp/asmBLDMWbak/`. Copy of `RSa` (`BldRORes'`, `bldRO_hdn'`, `bldRO_O'`); `bldRO_ha'` is reused unchanged.
## TABLE
| item | change vs `RSa` | status |
|---|---|---|
| `BldMWORes'` | `R1` at `done := roDoneP` (`B6M` is generic in `done`); `hd0 : Dt.done0 = roDoneP`; `hdIB' : Dt.doneIB = roDoneIBP`; `hdnT` unchanged | structure |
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

/-- **THE ONE RESIDUAL of `O` at the saved-tables types.** See the TABLE. -/
structure BldMWORes' (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type where
  hex : ∀ i < 64, ((sr2lnkrtTuAsTP13Ex0 (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1)) i : ℕ) : ℤ) ≤ I.lim.word
  R0 : Sr2lnkrtTuAsASMS7R0Res (I.lim.word) (I.lim.space) (I.Zfront) (Tl.Ds) (I.lim) (I.P) (I.dp) (sr2lnkrtTuAsWP1pB I.hT) (I.PB) (I.RPGBnd) (I.B0) (sr2lnkrtTuChAE (I.B0) ((I.shape nE))) ((I.shape nE)) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) ((I.split.nFam I.steps)) ((I.split.nBlk I.steps)) ((I.geo.PV I.steps)) (I.PA) (((I.numJ) / (I.nP)) + 1) 2 (I.PA) (I.EDG) (I.POOL) ((I.fullQ nE)).numR (I.numJ) (I.nP) (sr2lnkrtTuAsTP13Ex0 (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1))) (U.tau) (Dt.Q0d) (I.hT) (Dt.Tfr) (I.RPGMfr μ') (sr2lnkrtTuAsASMR1Mb (I.RPGMfr μ') (I.PB) (I.RPGBnd) (I.B0) (sr2lnkrtTuChAE (I.B0) ((I.shape nE))) ((I.shape nE)) (sr2lnkrtTuLayHv (I.B0) ((I.shape nE)) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) ((I.split.nFam I.steps)) ((I.split.nBlk I.steps)) ((I.geo.PV I.steps)) (I.PA) (((I.numJ) / (I.nP)) + 1) 2 (I.PA) (I.EDG) (I.POOL) ((I.fullQ nE)).numR) (U.tau) (Dt.Q0d))
  lam : ℕ → ℕ
  nl : ℕ → ℕ
  TBr : ℕ
  R1 : Sr2lnkrtTuAsASMBldRPHTyM (g := I.roG nE CLS) (lam := lam) (nl := nl) (W := I.lim.word) (S := I.lim.space) (Zb := I.Zfront) (Ds := Tl.Ds) I.lim I.P I.dp (sr2lnkrtTuAsWP1pB I.hT) I.PB I.RPGBnd I.B0 I.liveEnd (I.shape nE) I.RPGPh I.steps I.geo.Kc I.FR (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) I.PA I.EDG I.POOL I.numJ I.nP I.N nE CLS (I.split.nTag I.steps) (L.np - 1) U.tau Dt.Q0d I.hT (I.mem μ') I.scr sr2lnkrtTuAsWP3Dpv (I.fullQ nE) (I.fullU nE) (I.roDoneP B H U Dt) Dt.done0 nT (sr2lnkrtTuAsWP1pIB I.hT) Dt.Tfr TBr Dt.Tib (bldBpl B H U Dt).CRa S L hk hL nc om η I.N I.es hnc hη.le I.numI I.w I.inst
  hd0 : Dt.done0 = I.roDoneP B H U Dt
  hdnT : ∀ t ∈ [(sr2lnkrtTuLayREP I.B0 (I.shape nE), (I.shape nE).nT, sr2lnkrtTuAsASMBldI_qfc U.tau (I.shape nE).nE (I.shape nE).nT)] ++
      sr2lnkrtTuAsASMS2B4Tabs I.B0 (I.shape nE) (I.roHx nE CLS) I.bldBoff I.bldBpj Dt.rclB Dt.vofB Dt.inv0 Dt.jofv,
    t.1 + t.2.1 ≤ sr2lnkrtTuChAE I.B0 (I.shape nE)
  hdIB' : Dt.doneIB = I.roDoneIBP B H U Dt nl
  IB : Sr2lnkrtTuAsASMBldIIb I.lim I.P I.dp I.PB I.RPGBnd I.B0 I.liveEnd (I.shape nE) (sr2lnkrtTuAsWP1pIB I.hT)
    (I.fullQ nE).ibA (sr2lnkrtTuChACR I.B0 (I.shape nE)) (I.fullQ nE).nlA nT Dt.Q0d.cr nl Dt.doneIB (I.fullU nE).FiIB
  hlabY : Sr2lnkrtTuAsPrefill.labelA (I.roG nE CLS) = (I.fullQ nE).nlA
  hgnT : (I.roG nE CLS).nT = (I.shape nE).nT
  hTib : sr2lnkrtTuAsASMBldI_Tib (I.shape nE).nT ≤ Dt.Tib
  pLam : ℕ
  TL : ℕ
  TN : ℕ
  hmk : (I.shape nE).nMK = I.split.nFam I.steps * (I.shape nE).nI
  hnw : (I.shape nE).nW = 3 * I.split.nBlk I.steps
  hbE : I.liveEnd ≤ I.PB
  hdl : I.dp + 1 < I.lim.depth
  hw0 : 13 ≤ I.lim.word
  hw1 : ((Sr2lnkrtTuAsPrefill.labelA (I.roG nE CLS) : ℕ) : ℤ) ≤ I.lim.word
  hw2 : ((Sr2lnkrtTuAsPrefill.idA (I.roG nE CLS) : ℕ) : ℤ) ≤ I.lim.word
  hp : I.P[Sr2lnkrtTuAsPrefill.entry I.hT I.tsz]? = some (Sr2lnkrtTuAsPrefill.body I.hT pLam)
  hbare : I.P[sr2lnkrtTuAsWP1pB I.hT]? = some (sr2lnkrtTuAsTP15BBody I.hT)
  hl : ∀ μ₁, I.rpfMfr μ' μ₁ → ∀ μ₂, Sr2lnkrtTuExt I.PB I.RPGBnd I.B0 I.liveEnd μ₁ μ₂ →
      Meets I.lim I.P pLam (I.dp + 1 + 1) (Sr2lnkrtTuAsPrefill.lamVals (I.roG nE CLS) I.B0 I.PB) μ₂ TL
        (sr2lnkrtTuKPost I.PB I.RPGBnd ((I.roG nE CLS).ex 37) (I.roG nE CLS).nTg I.B0 (sr2lnkrtTuHvL (I.roG nE CLS) 0 0 0) lam μ₂)
  hn : ∀ μ₁, I.rpfMfr μ' μ₁ → ∀ qf : ℕ → ℕ,
      (∀ i < (I.shape nE).nT, qf i < (I.shape nE).nE ∧ U.tau (qf i) = i) → (∀ i, (I.shape nE).nT ≤ i → qf i = 0) →
      (∀ i < (I.shape nE).nT, (qf i : ℤ) = sr2lnkrtTuAsASMCQf0 U.tau (I.shape nE).nE i) →
      Sr2lnkrtTuChAStuff I.lim I.P (I.dp + 1) I.PB I.RPGBnd I.B0 I.liveEnd μ₁
        ⟨sr2lnkrtTuAsNU1P I.hT 7, Sr2lnkrtTuAsPrefill.labelA (I.roG nE CLS), (I.roG nE CLS).nT, I.B0,
          sr2lnkrtTuHvL (I.roG nE CLS) (Sr2lnkrtTuAsPrefill.idA (I.roG nE CLS)) (I.roG nE CLS).nT 1, nl, TN⟩
        (Sr2lnkrtTuAsPrefill.inputs I.B0 (I.shape nE) (Dt.Q0d.bv qf))
  ht : 240 + TL + TN + TBr ≤ Dt.Tb


theorem bldMW_hdn' {B : I.Loaded r μ' CLS nE nT} {H : I.Ok} {U : I.EdgeData μ' CLS nE nT}
    {Tl : Sr2lnkrtTuAsASMBldBTail D Ne'} {Dt : Sr2lnkrtTuAsASMBldBData} {hnc : 0 < nc} {hη : 0 < η}
    (R : BldMWORes' B H U Tl Dt hnc hη) : ∀ t ∈ Dt.done0, t.1 + t.2.1 ≤ sr2lnkrtTuChAE I.B0 (I.shape nE) := by
  obtain ⟨μ1, hm⟩ := sr2lnkrtTuAsASMBldRO_Mfr_ne (I.mem μ') I.scr sr2lnkrtTuAsWP3Dpv I.PB I.RPGPh (sr2lnkrmNp L.nb 0)
  have hOk := sr2lnkrtTuAsASMBldI_chain R.R0 rfl rfl R.hex (μ1 := μ1) hm
  intro t ht
  rw [R.hd0] at ht
  unfold roDoneP at ht
  rcases List.mem_append.mp ht with h0 | hN
  · unfold roDone bldRM_done at h0
    rcases List.mem_append.mp h0 with h1 | h2
    · rcases List.mem_append.mp h1 with h3 | h4
      · exact sr2lnkrtTuAsASMBldRO_hdn_of_chain (I.shape nE) _ _ hOk rfl t h3
      · exact R.hdnT t (List.mem_append.mpr (Or.inl h4))
    · exact R.hdnT t (List.mem_append.mpr (Or.inr h2))
  · exact (bldMW_N_bd B H U Dt t hN).2

/-- **`O`** from `S0` and the residual (via `B6M`). -/

theorem bldMW_O' {B : I.Loaded r μ' CLS nE nT} {H : I.Ok} {U : I.EdgeData μ' CLS nE nT}
    {Tl : Sr2lnkrtTuAsASMBldBTail D Ne'} {Dt : Sr2lnkrtTuAsASMBldBData} {hnc : 0 < nc} {hη : 0 < η}
    (S0 : BldBStart I r μ' CLS nE nT) (R : BldMWORes' B H U Tl Dt hnc hη)
    (T : I.Tight nE) (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) : BldROOutTy B H U Dt := by
  have ha := bldRO_ha' T H U hset hF hnc hη R.nl
  have hB0PB : I.B0 ≤ I.PB := le_trans (sr2lnkrtTuAsASMP_lay_le I.B0 (I.shape nE)).1 S0.p.hLay
  obtain ⟨hl1, hl2⟩ := S0.hEOlt
  have hb0 := S0.hB0
  have hlive : I.liveEnd ≤ I.PB := by
    show I.EDG - 1 ≤ I.PB
    have : I.EDG ≤ I.PB := Nat.sub_le _ _
    omega
  have htop := bldRPG_top (I := I) H
  have hEge := S0.hEge
  have hsub : ∀ t ∈ Dt.done0, t ∈ I.roDoneP B H U Dt := by
    intro t ht
    rw [R.hd0] at ht
    exact ht
  have hmx : (sr2lnkrtTuChACR I.B0 (I.shape nE), (I.shape nE).nT, Dt.Q0d.cr) ∈ Dt.doneIB := by
    rw [R.hdIB']
    unfold roDoneIBP roDoneP
    have h := bldRM_mem_cr (I.roG nE CLS) R.nl I.B0 (I.shape nE) (I.roHx nE CLS) I.hT Dt.Q0d
      (sr2lnkrtTuAsASMBldI_qfc U.tau (I.shape nE).nE (I.shape nE).nT) I.bldBoff I.bldBpj Dt.rclB Dt.vofB Dt.inv0 Dt.jofv
    unfold bldRM_doneIB at h
    rcases List.mem_cons.mp h with h | h
    · exact List.mem_cons.2 (Or.inl h)
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ h)
  have hmy : ((I.fullQ nE).nlA, (I.shape nE).nT, R.nl) ∈ Dt.doneIB := by
    rw [R.hdIB']
    unfold roDoneIBP roDoneP
    have h := bldRM_mem_nl' (I.roG nE CLS) R.nl I.B0 (I.shape nE) (I.roHx nE CLS) I.hT Dt.Q0d
      (sr2lnkrtTuAsASMBldI_qfc U.tau (I.shape nE).nE (I.shape nE).nT) I.bldBoff I.bldBpj Dt.rclB Dt.vofB Dt.inv0 Dt.jofv
      R.hlabY R.hgnT
    unfold bldRM_doneIB at h
    rcases List.mem_cons.mp h with h | h
    · exact List.mem_cons.2 (Or.inl h)
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ h)
  have ib : ∀ μ1 : ℕ → ℤ, I.rpfMfr μ' μ1 → ∃ s : Sr2lnkrtTuChAStg,
      Sr2lnkrtTuChAStuff I.lim I.P I.dp I.PB I.RPGBnd I.B0 I.liveEnd μ1 s
        (Sr2lnkrtTuAsPrefill.labels (I.roG nE CLS) R.nl :: I.roDoneP B H U Dt) ∧
      s.A = (I.fullQ nE).ibA ∧ s.n = nT + 1 ∧ s.H = I.B0 ∧ s.hv = [(I.fullQ nE).ibA, (bldRPpl B H U Dt).CRa, (I.fullQ nE).nlA] ∧
      s.p = sr2lnkrtTuAsWP1pIB I.hT ∧ s.T ≤ Dt.Tib ∧
      (∃ i < s.n, s.A + i = (I.fullU nE).ibA + (I.fullU nE).nT ∧ (s.val i : ℤ) = ((I.fullU nE).FiIB : ℤ)) := by
    intro μ1 _
    obtain ⟨s, h1, h2, h3, h4, h5, h6, h7, h8⟩ := sr2lnkrtTuAsASMBldI_ib (μ0 := μ1) R.IB hmx hmy R.hTib
    rw [R.hdIB'] at h1
    refine ⟨s, h1, h2, h3, h4, h5, h6, h7, ?_⟩
    obtain ⟨i, hi, e1, e2⟩ := h8
    exact ⟨i, hi, by rw [e1, S0.hqu, S0.hnTu], e2⟩
  have hFo0 : ∀ μ1, I.rpfMfr μ' μ1 → ∀ x, x < I.PB → μ1 x = I.mem μ' x := by
    intro μ1 hm x hx
    have hm' : sr2lnkrtTuAsASMRPGMfr (I.mem μ') I.scr sr2lnkrtTuAsWP3Dpv I.PB I.RPGPh (sr2lnkrmNp L.nb 0) μ1 := hm
    refine hm'.1 x (Or.inl ?_) (fun hh => ?_)
    · show x < I.PB + sr2lnkrmNp L.nb 0
      omega
    · have : I.RPGPh = I.PB + I.RPGBnd := rfl
      omega
  have O := sr2lnkrtTuAsASMBldRO_B6M (qf := U.qf) (Mfr := I.rpfMfr μ') (Ph := I.RPGPh) (P := I.PB) S0.hEge
    (by omega) rfl rfl rfl R.hex (fun _ h => h) hFo0 R.R0 R.R1 ib (fun t ht => hsub t ht) rfl
    R.hmk R.hnw R.hbE R.hdl R.hw0 R.hw1 R.hw2 ha.2 R.hp R.hbare R.hl R.hn R.ht
    S0.eEO (by omega) (Or.inl (by omega)) S0.eLO (by omega) (Or.inl (by omega))
  unfold BldROOutTy Sr2lnkrtTuAsASMCase.rpfMt
  rw [R.hdIB']
  exact O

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
# BLDMW d: `BldMWAt` (`BldWMAt` minus `x4_hsub`), the primed pins (`hlow hmV hmR hmem`) and `bldMW_toRT`

Agent BLDMW, 2026-12-24. Backups `/tmp/asmBLDMWbak/`.
## TABLE
| item | change vs WM | status |
|---|---|---|
| `Sr2lnkrtTuAsASMBldMWAt`, `BldMWAtI` | `BldWMAt` with `x4_hsub` DROPPED (13 atoms) | structure/abbrev |
| `bldMW_toRT` | copy of `bldWM_toRT`: `hd0 : Dt.done0 = roDoneP`, `x4_hsub := bldMW_hsub` | def |
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light Sr2lnkrexG

/-- Residual structure of the MW shrink: `BldWMAt` minus `x4_hsub` (derived by `bldMW_hsub`); instantiate with `Wm := bldWM_Wm L nc`. -/
structure Sr2lnkrtTuAsASMBldMWAt
    {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
    (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv)
    {μ0 : ℕ → ℤ} (cfg : Sr2lnkrtTuAsNU1Cfg) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz)
    (csr : SrListCsr inst μ0) (ξ : ℕ → ZMod (2 ^ w)) (B0 pIn pOut nP : ℕ)
    (lst : List (Sr2lcEdge numR numJ nPv)) (qf off pj : ℕ → ℕ)
    (ER : List (Sr2lcEdge numR numJ nPv)) (xq : ℕ → Sr2lcEdge numR numJ nPv) (a1q : ℕ → ℕ) (PHa : ℕ)
    (vofB rclB : ℕ → ℕ → ℕ → ℕ)
    (lim : Limits) (P : Program) (d PB D E Zb : ℕ) (done0 : List Sr2lnkrtTuChATab)
    (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ) (pS pG : ℕ)
    (pl : Sr2lnkrtTuTLPl numR numJ nPv) (w8 : ℕ → ℕ → ℕ)
    (sg : Sr2lnkrtTuAsWP5aFree)
    (hb : ℕ)
    (phSrc : ℕ)
    (Wm : ℕ)
    (tF : ℕ)
    (w0 : ℕ)
    (w1 : ℕ)
    (w2 : ℕ)
    (Wc : ℕ)
    (φs : ℕ → ℕ → ℕ → ℕ → ℤ)
    (TUP : ℕ)
    (PH : ℕ)
    (POOL : ℕ)
    (EDG : ℕ)
    (CLS : ℕ)
    (nbc : ℕ)
    (END : ℕ)
    (cls : List (ℕ × List ℕ))
    (body : Stmt)
    (Eb : Stmt)
    (pdivB : Stmt)
    (ppvB : Stmt)
    (HE : List Stmt)
    (sp : Sr2lnkrtTuAsHSpec)
    (nl : ℕ)
    (ip : ℕ)
    (hbP : ℕ)
    (cn : ℕ → ℕ)
    (nE : ℕ)
    (nB : ℕ)
    (nI : ℕ)
    (nF : ℕ)
    (numJ2 : ℕ)
    (nPJ : ℕ)
    (nPv2 : ℕ)
    (nTg : ℕ)
    (m_dweV : ℕ → ℕ)
    (SZN : ℕ)
    (SZE : ℚ)
    (SZEe : ℚ)
    (SZC1 : ℝ)
    (SZC3 : ℝ)
    (SZC4 : ℝ)
    (SZnU : ℕ)
    (SZnSE : ℕ)
    (SZnSL : ℕ)
    (SZnEd : ℕ)
    (SZnPos : ℕ)
    (SZnGb : ℕ)
    (SZnUb : ℕ)
    (SZcapA : ℕ)
    (SZeRec : ℕ)
    : Type where
  d_Wd : Sr2lnkrtTuAsASMTWord Z t h nP lim Zb Λ ks pl w8 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2)
  d_sig_NT : Sr2lnkrtTuChAMkT lim.word Λ (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FT h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm h.nT pl.xv pl.κv (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0T (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1T (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_JT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WmT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_RmT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnT (Γ.nktNPos t) (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_XT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wmT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm0T (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm1T
  d_sig_NP : Sr2lnkrtTuChAMkT lim.word Λ (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FP h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm h.nT pl.lv pl.k1 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0P (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1P (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_JP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WmP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_RmP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnP (Γ.nktNPos t) (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_XP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wmP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm0P (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm1P
  d_sig_NE : Sr2lnkrtTuChAMkE lim.word Λ (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FE h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm h.nT pl.κv (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0E (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1E (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_HYE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_JE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WmE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_RmE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_ME (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnE (Γ.nktNPos t) (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_XE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wmE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm0E (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm1E (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wyE
  d_hvT : ∀ τ < h.nT, ∀ p < (Γ.nktNPos t), pl.sig.vT τ p = sr2lnkrtTuNxMkV ks (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnT Λ.G h.Kc p (sr2lnkrtTuNxTW0 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0T (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnT Λ.G h.Kc h.nTg h.nF h.nB (pl.xv τ) (pl.κv τ) dg p) (sr2lnkrtTuNxTW1 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1T (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FT Λ h.t h.Kc ks (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnT (pl.xv τ) p)
  d_hvP : ∀ τ < h.nT, ∀ p < (Γ.nktNPos t), pl.sig.vP τ p = sr2lnkrtTuNxMkV ks (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnP Λ.G h.Kc p (sr2lnkrtTuNxTW0 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0P (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnP Λ.G h.Kc h.nTg h.nF h.nB (pl.lv τ) (pl.k1 τ) dg p) (sr2lnkrtTuNxTW1 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1P (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FP Λ h.t h.Kc ks (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnP (pl.lv τ) p)
  d_hvE : ∀ τ < h.nT, ∀ p < (Γ.nktNPos t), pl.sig.vE τ p = sr2lnkrtTuNxMkV ks (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnE Λ.G h.Kc p (sr2lnkrtTuNxEW0 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0E (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnE Λ.G h.Kc h.nTg h.nF h.nB (pl.κv τ) dg p) (sr2lnkrtTuNxEW1 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1E (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_HYE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FE Λ h.t h.Kc ks (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnE (pl.κv τ) p)
  m_hSp : 16 * (Wm + 2 ^ sg.sig_WnT + Γ.nktNPos t + 4) + sg.sig_WnT + (h.DWE + pl.nE * h.nW) + 2 ≤ lim.space
  m_NR : Sr2lnkrtTuChAMkR lim.word Λ h.t h.Kc h.nB (sr2lnkrtTuAsASMT6_wr Γ 0) (sr2lnkrtTuAsASMT6_wr Γ 1) (sr2lnkrtTuAsASMT6_wr Γ 2) lim.space sg.sig_WnT (Γ.nktNPos t) Wm w0 w1 w2
  r5_hmP : pl.itm.PH = pl.ph.A
  r5_hrclLt : ∀ τ < h.nT, ∀ ρ < pl.lab.cR τ, ∀ g < pl.lab.nLab τ, (pl.lab.vOf τ ρ g).isSome → pl.lab.rcl τ ρ g < F.nCls
  r4_hbv : ∀ q < pl.nE, pl.lab.eg (pl.xq q) ≤ pl.Bd ∧ (pl.F.cls ((pl.xq q).1, pl.π (pl.xq q).2.1)).val ≤ pl.Bd ∧ pl.lab.erow (pl.xq q) ≤ pl.Bd ∧ pl.lab.ename (pl.xq q) ≤ pl.Bd ∧ pl.a1q q ≤ pl.Bd ∧ h.DWE + q * h.nW ≤ lim.space ∧ pl.lab.cR (pl.lab.etup (pl.xq q)) ≤ pl.Bd ∧ pl.lab.cJ (pl.lab.etup (pl.xq q)) ≤ pl.Bd ∧ numR ≤ pl.Bd ∧ pl.nP ≤ pl.Bd ∧ numJ ≤ pl.Bd ∧ nPv ≤ pl.Bd ∧ h.nW ≤ pl.Bd
  o_O : Sr2lnkrtTuAsWP5bOut h numR numJ pl



namespace Sr2lnkrtTuAsASMCase
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}

/-- The residual at the single choice of data. -/
abbrev BldMWAtI (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Dt : Sr2lnkrtTuAsASMBldBData) (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1) : Type :=
  Sr2lnkrtTuAsASMBldMWAt I.split I.steps (I.split.fp I.steps I.φ) I.inst (I.fam.pv I.π) (I.fam.frame I.φ) Dt.cfg
    (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) (I.shape nE) (I.rtCsr B H μ1 hm) I.ξ I.B0 0 (L.np - 1) I.nP U.lst U.qf
    I.bldBoff I.bldBpj (I.bldBER nE U.xq) U.xq Dt.a1q (I.fullQ nE).phA Dt.vofB Dt.rclB I.lim I.P I.dp I.PB I.RPGBnd I.liveEnd I.Ztail
    Dt.done0 Dt.Λ Dt.ks Dt.dg Dt.Dm (sr2lnkrtTuAsWP1pS I.hT) (sr2lnkrtTuAsWP1pG I.hT) (bldRPpl B H U Dt) Dt.w8
    (bldMJ_sg L nc om I.lim.space I.Zfront) (I.hT) (I.PH) (bldWM_Wm L nc) (sr2lnkrtTuAsQTDbT (Sr2lnkrtTuAsBldA.sg L nc om).sig_WnT (I.geo.nktNPos I.steps) (bldWM_Wm L nc)) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreDn18WnC L nc) (I.geo.phis) (I.TUP) (I.PH) (I.POOL) (I.EDG) (CLS) (L.nb) (U.fin) ((I.fam.tups I.φ sr2lcξ0).map fun c => (c.pop, c.sig)) (A.body I.nl I.hb (sr2lnkrmNp L.nb 0)) (QE.body η I.nl (I.hb + 1) (sr2lnkrmNp L.nb 0)) (sr2lnkrtTuAsTDPDivBody (I.nl + 1) (I.nl + 2) I.nl) (sr2lnkrexBody 3 2 (I.nl + 1) (I.nl + 2) I.nl (sr2lnkrtTuAsWP3E L nc)) (QE.H η I.nl (I.hb + 1) (sr2lnkrmNp L.nb 0)) (A.sp I.nl) (I.nl) (I.i) (I.hb) (I.cn) (nE) (I.split.nBlk I.steps) (I.split.nTag I.steps / I.split.nFam I.steps) (I.split.nFam I.steps) (I.numJ) (I.nP) (I.PA) (I.split.nTag I.steps) (fun idx => sr2lnkrtTuAsTQwe I.split I.steps (I.split.fp I.steps I.φ) (I.fam.pv I.π) U.lst (idx / (3 * I.split.nBlk I.steps)) (idx % (3 * I.split.nBlk I.steps))) (I.N) (sr2lnkraE S L η I.N I.es) (sr2lnkraE S L η I.N I.es - (S.st (I.es.map (srExchRate I.N))).A - η) (24 * (sr2lnkrtTuAsSZM L nc η : ℝ)^6) (24 * (sr2lnkrtTuAsSZHM L nc η : ℝ)^6) (24 * (sr2lnkrtTuAsSZIM L nc η : ℝ)^7) (sr2lnkrtTuFiIB I.label I.label.nT) (sr2lnkrtTuFeRB I.label I.label.nT) (sr2lnkrtTuFeSB I.label I.label.nT) (nE) (I.geo.nktNPos I.steps) (L.nb) (sr2lnkrtTuFiIB I.label I.label.nT) (I.inst.capA) (sr2lnkrtTuFiIB I.label I.label.nT)

theorem bldMW_hlow (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData)
    (hd0 : Dt.done0 = I.roDoneP B H U Dt) : ∀ t' ∈ Dt.done0, I.B0 + sr2lnkrtTuLayK ≤ t'.1 := by
  intro t ht
  rw [hd0] at ht
  rcases List.mem_append.mp ht with h0 | hN
  · exact bldRG_hlow (bldMW_Dt0 U Dt) U rfl t h0
  · exact (bldMW_N_bd B H U Dt t hN).1

theorem bldMW_hmV (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData)
    (hd0 : Dt.done0 = I.roDoneP B H U Dt) :
    ((bldRPpl B H U Dt).itm.VOF, (bldRPpl B H U Dt).itm.nV, (bldRPpl B H U Dt).itm.vofv) ∈ Dt.done0 := by
  rw [bldMW_pl_eq B H U Dt hd0, hd0]
  exact List.mem_append_left _ (bldRG_hmV B H U (bldMW_Dt0 U Dt) rfl)

theorem bldMW_hmR (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData)
    (hd0 : Dt.done0 = I.roDoneP B H U Dt) :
    ((bldRPpl B H U Dt).itm.RCL, (bldRPpl B H U Dt).itm.nR, (bldRPpl B H U Dt).itm.rclv) ∈ Dt.done0 := by
  rw [bldMW_pl_eq B H U Dt hd0, hd0]
  exact List.mem_append_left _ (bldRG_hmR B H U (bldMW_Dt0 U Dt) rfl)

theorem bldMW_hmem (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData)
    (hd0 : Dt.done0 = I.roDoneP B H U Dt)
    (hdwe : Dt.Q0d.dweV (sr2lnkrtTuAsASMBldI_qfc U.tau (I.shape nE).nE (I.shape nE).nT) = fun idx =>
      sr2lnkrtTuAsTQwe I.split I.steps (I.split.fp I.steps I.φ) (I.fam.pv I.π) U.lst (idx / (3 * I.split.nBlk I.steps))
        (idx % (3 * I.split.nBlk I.steps))) :
    (sr2lnkrtTuLayDWE I.B0 (I.shape nE), (I.shape nE).nE * (I.shape nE).nW, fun idx =>
      sr2lnkrtTuAsTQwe I.split I.steps (I.split.fp I.steps I.φ) (I.fam.pv I.π) U.lst (idx / (3 * I.split.nBlk I.steps))
        (idx % (3 * I.split.nBlk I.steps))) ∈ Dt.done0 := by
  rw [hd0]
  exact List.mem_append_left _ (bldRA2_hmem U (bldMW_Dt0 U Dt) rfl hdwe)

set_option maxHeartbeats 16000000 in
def bldMW_toRT (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Dt : Sr2lnkrtTuAsASMBldBData) (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1)
    (S0 : BldBStart I r μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (hdn : ∀ t ∈ Dt.done0, t.1 + t.2.1 ≤ sr2lnkrtTuChAE I.B0 (I.shape nE))
    (hNth : bldRA2_Nth L nc om η ≤ I.N)
    (hAsp : ∀ nl, A.sp nl = Sr2lnkrtTuAsBldA.sp L nc om nl)
    (hdwe : Dt.Q0d.dweV (sr2lnkrtTuAsASMBldI_qfc U.tau (I.shape nE).nE (I.shape nE).nT) = fun idx =>
      sr2lnkrtTuAsTQwe I.split I.steps (I.split.fp I.steps I.φ) (I.fam.pv I.π) U.lst (idx / (3 * I.split.nBlk I.steps))
        (idx % (3 * I.split.nBlk I.steps)))
    (hΛ : Dt.Λ = sr2lnkrtTuAsASMΛt L)
    (hksT : ∀ g < L.nb, (Dt.ks g : ℤ) = (sr2lnkraPar L nc η 0 [] I.N I.es).getD (sr2lnkrmM L.nb + 32 + g) 0)
    (hdgT : ∀ i < I.split.nBlk I.steps * (I.split.nTag I.steps + I.split.nFam I.steps),
      Dt.dg i = (sr2lcDigits I.φ).getD i 0)
    (hDm : ∀ i < I.split.nBlk I.steps * (I.split.nTag I.steps + I.split.nFam I.steps), Dt.dg i ≤ Dt.Dm)
    (ha1 : Dt.a1q = fun q => sr2lnkrtTuJiPv (I.fam.pv I.π) (U.xq q).2.1.val)
    (hvB : sr2lnkrtTuAsASMVofOK (bldRPpl B H U Dt).lab (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))).nT Dt.vofB)
    (hrB : sr2lnkrtTuAsASMRclOK (bldRPpl B H U Dt).lab (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))).nT I.Ztail Dt.rclB)
    (hw8 : Dt.w8 = sr2lnkrtTuAsASMT5w (sr2lnktLab I.geo I.steps (I.split.fp I.steps I.φ) (sr2lnktYOf I.split I.steps (I.split.fp I.steps I.φ))
      I.inst (I.fam.pv I.π) (I.fam.frame I.φ) 0 (L.np - 1) I.nP).etup U.xq)
    (hd0 : Dt.done0 = I.roDoneP B H U Dt)
    (hks : Dt.ks = I.geo.ks)
    (hcfg : Dt.cfg = bldRB_cfgE I.split I.steps (bldMJ_sg L nc om I.lim.space I.Zfront) Dt.Λ Dt.ks Dt.Dm (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) I.hT I.PH (bldWM_Wm L nc)
      (sr2lnkrtTuAsQTDbT (Sr2lnkrtTuAsBldA.sg L nc om).sig_WnT (I.geo.nktNPos I.steps) (bldWM_Wm L nc))
      (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) I.Ztail I.nP)
    (R : BldMWAtI B H U Dt μ1 hm) : BldWMTAtI B H U Dt μ1 hm :=
  {
    d_Wb := bldRB_Wb H,
    d_Wd := R.d_Wd,
    d_G := bldRB_G H hnc hη,
    d_hNW := bldRB_NW H hnc hη,
    d_hks := hks,
    d_hcfg := hcfg,
    d_hG := bldRB_hG Dt hΛ,
    d_hnP1 := bldRB_nP1 U,
    d_htG := bldRB_htG H hnc hη,
    d_sig_NT := R.d_sig_NT,
    d_sig_NP := R.d_sig_NP,
    d_sig_NE := R.d_sig_NE,
    d_hvT := R.d_hvT,
    d_hvP := R.d_hvP,
    d_hvE := R.d_hvE,
    m_hmem := bldMW_hmem B H U Dt hd0 hdwe,
    m_hnW3 := bldRA2_nW3,
    m_hAer := bldRA2_Aer B H U Dt,
    m_hAen := bldRA2_Aen B H U Dt,
    m_hWmd := fun g hg k hk3 => bldWM_hWmd g k hg hk3,
    m_hSp := R.m_hSp,
    m_NR := R.m_NR,
    i_hw2Z := bldRA2_hw2Z H U hset hF hη,
    i_hnW := bldRF_nW H S0 hset hF hη,
    i_hnCls := bldRF_nCls S0,
    i_hw8 := hw8,
    i_ha1def := ha1,
    i_hvB := hvB,
    i_hrB := hrB,
    i_hAr := by
      rw [rt_pl_eq B H U Dt μ1 hm]
      exact (sr2lnkrtTuAsNU5_lay (S0 := sr2lnkrtTuAsPL1S0 I.B0 (I.shape nE) Dt.done0)
        (hS := (S0.tight.placement H U hset hF hnc hη Dt.done0 hdn (Tot := 0) (Nat.zero_le _)).1) (hE := bldRH_hE B H U Dt μ1 hm S0 hnc hη hset hF hdn) ..).2,
    i_hDWEsp := bldRA_DWEsp H S0,
    r5_hmV := bldMW_hmV B H U Dt hd0,
    r5_hmR := bldMW_hmR B H U Dt hd0,
    r5_hmP := R.r5_hmP,
    r5_hrclLt := R.r5_hrclLt,
    r4_hlow := bldMW_hlow B H U Dt hd0,
    r4_hHv := bldRI_hHv B H U S0 hnc hη hset hF (bldRA2_Nth_Nc hNth) (bldRA2_Nth_Ad hNth),
    CA := bldRAb_CA B H Dt hΛ hksT hdgT hDm μ1 hm,
    r4_hnIdef := I.nI_eq,
    r4_hbv := R.r4_hbv,
    r4_hnB := bldRA2_hnB B H U Dt hnc hη (by have := bldRA2_Nth_8 hNth; omega) (by rw [hcfg]; rfl),
    r4_hpOutZ := bldRF_pOut H (bldRA2_Nth_Nc hNth),
    x4_hsub := bldMW_hsub B H U Dt hd0,
    x4_hE := bldRH_hE B H U Dt μ1 hm S0 hnc hη hset hF hdn,
    x4_hd := by have := bldG_hd4 H; omega,
    x4_hnPvInv := bldRA_nPvInv H hnc hη,
    hnGb := bldRA_nGb B H U Dt,
    p_hnl := bldRA2_hnl hAsp,
    p_hsh := bldWM_hsh Dt hAsp hΛ hcfg,
    p_hDall := bldWM_hDall Dt hAsp hΛ hcfg (bldRA2_Nth_dep hNth),
    o_O := R.o_O }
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
# BLDMW e: primed back-end/R1 interface (`bldMW_DI`, `BldEA2Rem.toEAMW`, `bldMW_R1W`, `BldMWR1Res`, `bldMW_pins_fix`)

Agent BLDMW, 2026-12-24. Backups `/tmp/asmBLDMWbak/`.
## TABLE
| item | change | status |
|---|---|---|
| `bldMW_R1W` | `bldRP2_R1W` at `doneIB := roDoneP` | def |
| `BldMWR1Res` | `BldRZR1Res` at `doneIB := roDoneP` | def |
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

theorem bldMW_DI (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (S0 : BldBStart I r μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData)
    (hd0 : Dt.done0 = I.roDoneP B H U Dt) (hr : Dt.rclv = Dt.rclB) (hv : Dt.vofv = Dt.vofB) :
    Sr2lnkrtTuAsASMEDoneIB I.B0 I.liveEnd (I.shape nE) (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) Dt.done0
      I.bldBoff I.bldBpj Dt.rclv Dt.vofv Dt.inv0 Dt.jofv := by
  have h1 := bldRG_extra_end I.B0 (I.shape nE)
  have h2 := bldRG_extra_ge I.B0 (I.shape nE)
  have h3 := S0.hEge
  have hm : ∀ t ∈ sr2lnkrtTuAsASMS2B4Tabs I.B0 (I.shape nE) (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) I.bldBoff I.bldBpj Dt.rclB Dt.vofB Dt.inv0 Dt.jofv, t ∈ Dt.done0 := by
    intro t ht
    rw [hd0]
    exact List.mem_append_left _ (List.mem_append_right _ ht)
  rw [← hr, ← hv] at hm
  refine ⟨hm _ (by simp [sr2lnkrtTuAsASMS2B4Tabs]), hm _ (by simp [sr2lnkrtTuAsASMS2B4Tabs]),
    hm _ (by simp [sr2lnkrtTuAsASMS2B4Tabs]), hm _ (by simp [sr2lnkrtTuAsASMS2B4Tabs]), ?_⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨h2.2.1, by have := h1.2.1; have := h3; simp only; omega⟩
  · exact ⟨h2.2.2.1, by have := h1.2.2.1; have := h3; simp only; omega⟩
  · exact ⟨h2.2.2.2.1, by have := h1.2.2.2.1; have := h3; simp only; omega⟩
  · exact ⟨h2.2.2.2.2, by have := h1.2.2.2.2; have := h3; simp only; omega⟩

/-- **`RTEInAt` from the 3 residual atoms, the 5 pins and the derived `bldMW_hsub`.** -/
theorem BldEA2Rem.toEAMW {B : I.Loaded r μ' CLS nE nT} {H : I.Ok} {U : I.EdgeData μ' CLS nE nT} {Dt : Sr2lnkrtTuAsASMBldBData}
    {μ1 : ℕ → ℤ} {hm : I.RPGMfr μ' μ1} (R : BldEA2Rem B H U Dt μ1 hm) (P : BldEA2Pin B H U Dt)
    (S0 : BldBStart I r μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (hd0 : Dt.done0 = I.roDoneP B H U Dt) :
    RTEInAt B H U Dt μ1 hm :=
  { hat := bldEA2_hat H
    hd4 := bldEA2_hd4 H
    hS := H.p_hStd
    hsp := R.hsp
    hkb := bldEA2_hkb
    hB := R.hB
    PW := R.PW
    hOK := H.hOK hnc hη.le
    hXall := U.hXall
    hXdep := hXdep I
    DI := bldMW_DI B H U S0 Dt hd0 P.hr P.hv
    hpjMono := bldEA2_pjMono
    hpjS := bldEA2_hpjS Dt P.hcj
    hpjE := bldEA2_hpjE
    hoj := bldEA2_hoj B H U Dt
    hcj := bldEA2_hcj B H U Dt P.hcj
    hjof := bldEA2_hjof B H U Dt P.hj
    hmOW := sr2lnkrtTuAsNU1_mOW _ _ (bldMW_hsub B H U Dt hd0)
    hnOW := bldEA2_hnOW B H U Dt
    howT := bldEA2_howT B H U Dt }

def bldMW_R1W {TBr : ℕ} {g : Sr2lnkrtTuHv} {lam nl : ℕ → ℕ} {B : I.Loaded r μ' CLS nE nT} {H : I.Ok} {U : I.EdgeData μ' CLS nE nT}
    {Tl : Sr2lnkrtTuAsASMBldBTail D Ne'} {Dt : Sr2lnkrtTuAsASMBldBData} {hnc : 0 < nc} {hη : 0 < η}
    (S0 : BldBStart I r μ' CLS nE nT) (TF : BldBTailFacts I Tl r μ' CLS nE nT)
    (Des : Sr2lnkrtTuAsASMBldBDes L nc D Ne') (hAD : ∀ nl, A.sp nl = D.sp nl)
    (GDes : Sr2lnkrtTuAsASMBldGDes D Tl.Ds) (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz)
    (hQ : Dt.Q0d = bldG_Q0d I (bldH_canon I U (H.nPv_eq hnc hη.le) tm) sz) (hNe : Ne' ≤ I.N)
    (R : Sr2lnkrtTuAsASMBldRPHResM (g := g) (lam := lam) (nl := nl) (W := I.lim.word) (S := I.lim.space) (Zb := I.Zfront) (Ds := Tl.Ds) I.lim I.P I.dp (sr2lnkrtTuAsWP1pB I.hT) I.PB I.RPGBnd I.B0 I.liveEnd (I.shape nE) I.RPGPh I.steps I.geo.Kc I.FR (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) I.PA I.EDG I.POOL I.numJ I.nP I.N nE CLS (I.split.nTag I.steps) (L.np - 1) U.tau Dt.Q0d I.hT (I.mem μ') I.scr sr2lnkrtTuAsWP3Dpv (I.fullQ nE) (I.fullU nE) (I.roDoneP B H U Dt) Dt.done0 nT (sr2lnkrtTuAsWP1pIB I.hT) Dt.Tfr TBr Dt.Tib (bldBpl B H U Dt).CRa S L hk hL nc om η I.N I.es hnc hη.le I.numI I.w I.inst (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) (bldH_lst I U (H.nPv_eq hnc hη.le)) I.φ nE (I.split.nTag I.steps / I.split.nFam I.steps) (A.sp I.nl) Dt.Λ Dt.ks Dt.dg Dt.Dm) :
    Sr2lnkrtTuAsASMBldRPHTyM (g := g) (lam := lam) (nl := nl) (W := I.lim.word) (S := I.lim.space) (Zb := I.Zfront) (Ds := Tl.Ds) I.lim I.P I.dp (sr2lnkrtTuAsWP1pB I.hT) I.PB I.RPGBnd I.B0 I.liveEnd (I.shape nE) I.RPGPh I.steps I.geo.Kc I.FR (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) I.PA I.EDG I.POOL I.numJ I.nP I.N nE CLS (I.split.nTag I.steps) (L.np - 1) U.tau Dt.Q0d I.hT (I.mem μ') I.scr sr2lnkrtTuAsWP3Dpv (I.fullQ nE) (I.fullU nE) (I.roDoneP B H U Dt) Dt.done0 nT (sr2lnkrtTuAsWP1pIB I.hT) Dt.Tfr TBr Dt.Tib (bldBpl B H U Dt).CRa S L hk hL nc om η I.N I.es hnc hη.le I.numI I.w I.inst :=
  bldRP2_R1bM (B := B) (H := H) (hnc := hnc) (hη := hη) S0 TF Des hAD GDes tm sz hQ hNe R

/-- The residual `BldRPHResM` of `R1` at `pB := WP1pB`, `doneIB := roDone`, `Tb := TBr` (generic in `g lam nl` to keep elaboration cheap). -/
def BldMWR1Res (g : Sr2lnkrtTuHv) (lam nl : ℕ → ℕ) (TBr : ℕ) (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type :=
  Sr2lnkrtTuAsASMBldRPHResM (g := g) (lam := lam) (nl := nl) (W := I.lim.word) (S := I.lim.space) (Zb := I.Zfront) (Ds := Tl.Ds) I.lim I.P I.dp (sr2lnkrtTuAsWP1pB I.hT) I.PB I.RPGBnd I.B0 I.liveEnd (I.shape nE) I.RPGPh I.steps I.geo.Kc I.FR (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) I.PA I.EDG I.POOL I.numJ I.nP I.N nE CLS (I.split.nTag I.steps) (L.np - 1) U.tau Dt.Q0d I.hT (I.mem μ') I.scr sr2lnkrtTuAsWP3Dpv (I.fullQ nE) (I.fullU nE) (I.roDoneP B H U Dt) Dt.done0 nT (sr2lnkrtTuAsWP1pIB I.hT) Dt.Tfr TBr Dt.Tib (bldBpl B H U Dt).CRa S L hk hL nc om η I.N I.es hnc hη.le I.numI I.w I.inst (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) (bldH_lst I U (H.nPv_eq hnc hη.le)) I.φ nE (I.split.nTag I.steps / I.split.nFam I.steps) (A.sp I.nl) Dt.Λ Dt.ks Dt.dg Dt.Dm


end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDLOC h: `RR1.fr` at the saved memory class, with no footprint hypotheses (`ModSr2LayNestedKindRamTuAsASMBldLOCh`)

Agent BLDLOC, 2026-12-24. Backups `/tmp/asmBLDLOCbak/`.
## TABLE
| item | statement |
|---|---|
| `bldLOCMs I μ' nE g lam nl` | the saved class `bldRM_Mfr' (I.mem μ') I.scr Dpv I.PB I.RPGPh np I.B0 (I.shape nE) I.liveEnd g lam nl` |
| `bldLOC_hMf` | `BldLOCMf I μ' nE (bldLOCMs ..)` (`bldLOC_Mf_saved`, hyp `liveEnd <= PB` = `B.i_hEDGPB`) |
| `bldLOC_withFr` | `R : BldMWR1Res g lam nl TBr ..` + residuals `Rg : BldLOCGRes Mf hMf pB ..`, `Rk : BldLOCKRes Mf hMf pB ..` (class `Mf := bldLOCMs`) + `hex` -> `R` with `fr` REPLACED by the one built from `bldLOC2_mu2` at `saved μ1` (fields `hex C R0 R1 h15..h19 hprov hT`); `Rk` itself comes from `bldLOC2_toRPK` (file g) from `BldLOCXRes`. |
No `BldLOCIns`/footprint hypothesis occurs. The proved producers used at the saved class: `bldLOC_C`, `bldLOC_CA`, `bldLOC_CD` (`colSrc`), `bldLOC_dweFacts`, `bldRM_hed'` (existing); all need only `BldLOCMf.ag/cp`.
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

abbrev bldLOCMs (I : Sr2lnkrtTuAsASMCase A) (μ' : ℕ → ℤ) (nE : ℕ) (g : Sr2lnkrtTuHv) (lam nl : ℕ → ℕ) : (ℕ → ℤ) → Prop :=
  bldRM_Mfr' (I.mem μ') I.scr sr2lnkrtTuAsWP3Dpv I.PB I.RPGPh (sr2lnkrmNp L.nb 0) I.B0 (I.shape nE) I.liveEnd g lam nl

theorem bldLOC_hMf (B : I.Loaded r μ' CLS nE nT) (g : Sr2lnkrtTuHv) (lam nl : ℕ → ℕ) :
    BldLOCMf I μ' nE (bldLOCMs I μ' nE g lam nl) :=
  bldLOC_Mf_saved nE (by have := B.i_hEDGPB; unfold liveEnd; omega)


end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDKD a: `KDwe` 28 -> 23 atoms (`ModSr2LayNestedKindRamTuAsASMBldKDa`)

Agent BLDKD, 2026-12-24. Backups `/tmp/asmBLDKDbak/`.

## TABLE (`Sr2lnkrtTuAsASMBldKDDweR`, 23 fields; `Λ ks dg Dm` are now PARAMETERS)
| atom of `BldRQDweR` (28) | status |
|---|---|
| `Λ ks dg Dm` | DERIVED: the same data as the stage records `Rc`, `hb`, `k16..k19` (`Dt.Λ Dt.ks Dt.dg Dt.Dm`), passed as parameters of `BldKDMu`; consistent (all stages share them) |
| `hlP : Λ.lP = 3 + SlP` | DERIVED in `toRX` from `hΛ : Dt.Λ = Λt L` (`sr2lnkrtTuAsASMΛt_lP`, `rfl`) |
| `M N2 Tab Meta WF WO HY FV FA FT FF mo nT' X wm Wm Rm` (17) | RESIDUAL (data / numerics of the NxDwH tables; NOT the `Rc` ones: `Rc.M/Wm` belong to the NR stage and `N2 : FNumD` is a different numeric record) |
| `Pr hX hcells hmem4 hval htie0` | RESIDUAL (`hmem4` depends on `hNx/hNn`: kept as named field, per instruction) |
COUNT: `KDwe`-residual 28 -> 23 (`Λ ks dg Dm hlP` removed).
EDIT (BLDFIN2, 2026-12-25, owner-approved; backup `/tmp/asmBLDFIN2bak/KDa.pre-k15`): `BldKDMu.k15` is now the RX-level `BldRQDweR` (own `Dm` field: the Dw stage needs `Dm := fin2_DmDw I`, not the shared `Dt.Dm = fin2_Dm I`; filled by `bldPS_k15R`), so `toRX.k15 := R.k15`; `BldKDDweR`/`.toR` stay as standalone records.
CHAIN: `BldKDDweR.toR` -> `BldKDMu.toRX` (`hlP`) -> `BldKDXRes.toRP2` (`hΛ`) -> `BldKDFinal.toOld` (`hΛ`) gives the `BldFinalResAt''` of `BldRZh` (so `.toRO/.toRI` unchanged).
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light Sr2lnkrexG

structure Sr2lnkrtTuAsASMBldKDDweR (W : ℤ) (S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D : ℕ) (z : Sr2lnkrtTuSz) (Ds : List Sr2lnkrexE) (ex : ℕ → ℕ) (lim : Limits) (Pg : Program) (d E : ℕ) (μ0 : ℕ → ℤ) (hb p : ℕ) (Q : Sr2lnkrtTuAsTLFDat) (tau : ℕ → ℕ) (qf : ℕ → ℕ) (vf jf a1f : ℕ → ℕ) (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ) : Type where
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
  mo : ℕ
  nT' : ℕ
  X : ℕ
  wm : ℕ
  Wm : ℕ
  Rm : ℕ
  Pr : ∃ fp q iDiv iPow iLog, Pg[p]? = some (sr2lake3sStBody fp (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length) ∧ Pg[fp]? = some (sr2lake3FillBody q) ∧ Pg[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuKPhE 0 (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length (sr2lnkrtTuAsQFB Tab Meta WF WO HY FV FA FT FF Λ mo (3 + (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length) (3 + sr2lnkrtTuSlnW) (3 + sr2lnkrtTuSlEDGE) (3 + sr2lnkrtTuSlPOOL) (3 + sr2lnkrtTuSlFR)))) ∧ Pg[iDiv]? = some srDivNatBody ∧ Pg[iPow]? = some paPow2Body ∧ Pg[iLog]? = some srLog2Body ∧ 3 + sr2lnkrexDep (sr2lnkrtTuKPhE 0 (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length (sr2lnkrtTuAsQFB Tab Meta WF WO HY FV FA FT FF Λ mo (3 + (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length) (3 + sr2lnkrtTuSlnW) (3 + sr2lnkrtTuSlEDGE) (3 + sr2lnkrtTuSlPOOL) (3 + sr2lnkrtTuSlFR))) ≤ D
  hX : ∀ i < z.nE * z.nW, vf i ≤ X ∧ a1f i ≤ X
  hcells : ∀ x, Sr2lnkrtTuChADwCells P0 mo Λ.kOff Λ.G FR (nB * (nT' + nF)) x → sr2lnkrtTuXzO PB D x ∧ (x < B0 ∨ B0 + sr2lnkrtTuLayK ≤ x) ∧ (x < sr2lnkrtTuLayDWE B0 z ∨ sr2lnkrtTuLayDWE B0 z + z.nE * z.nW ≤ x)
  hmem4 : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuNxDwH lim.word lim.space PB D μ Tab Meta WF WO HY FV FA FT FF (sr2lnkrtTuChADwΛ Λ (3 + (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length + 5)) mo P0 t Kc FR nT' nF nB ks dg X wm M Dm Wm Rm
  hval : ∀ i < z.nE * z.nW, (Q.dweV qf) i = sr2lnkrtTuNxDwV Tab Meta WF WO HY FV FA FT FF (sr2lnkrtTuChADwΛ Λ (3 + (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length + 5)) t Kc ks dg nT' nF nB (vf i) (a1f i) (i % z.nW)
  htie0 : Q.tDw = ((sr2lnkrtTuChADwTD FV FA FT FF (sr2lnkrtTuChADwΛ Λ (3 + (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length + 5)) Tab Meta WF WO HY t Kc ks X wm Dm Rm nB + 2 * sr2lnkrexmLdT (z.nE * z.nW) z.nW + 2000))


structure Sr2lnkrtTuAsASMBldKDMu (W : ℤ) (S : ℕ) (Zb : ℕ) (Ds : List Sr2lnkrexE) (lim : Limits) (P : Program) (d : ℕ) (pB : ℕ) (PB : ℕ) (D : ℕ) (B0 : ℕ) (E : ℕ) (z : Sr2lnkrtTuSz) (P0 : ℕ) (t : ℕ) (Kc : ℕ) (FR : ℕ) (nF : ℕ) (nB : ℕ) (PV : ℕ) (PA : ℕ) (SL : ℕ) (AO : ℕ) (nPv : ℕ) (EDGE : ℕ) (POOL : ℕ) (numR : ℕ) (numJ : ℕ) (nP : ℕ) (ex : ℕ → ℕ) (tau : ℕ → ℕ) (Q : Sr2lnkrtTuAsTLFDat) (hb : ℕ) (μ0 : ℕ → ℤ) (Tfr : ℕ) (sp : Sr2lnkrtTuAsHSpec) (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ)
    (ent : List IncFactor × ℕ) (Γ : Sr2lnklGeo ent) (Y : Sr2lnkdSplit Γ) (FTa FAa : Sr2lnkrexrF)
    (CD : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Sr2lnkrtTuAsTLFColD PB B0 E μ0 (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) Zb z.nT z.nE qf)
    (hE0 : sr2lnkrtTuChAE B0 (sr2lnkrtTuAsTP10z0 z) ≤ E) (vf jf a1f : ℕ → ℕ)
    (Rc : Sr2lnkrtTuAsASMBldRMRec lim (bldRX_H B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) z tau Q Λ ks dg Dm) (Wn : ℕ) : Type where
  k15 : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Sr2lnkrtTuAsASMBldRQDweR W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds ex lim P (d + 1) E μ0 hb (hb + 4 + 3 * 14) Q tau qf vf jf a1f
  k16 : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Sr2lnkrtTuAsASMBldRXKWbR W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR z ex lim Q tau qf Λ ks dg Dm Rc Wn
  k17 : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Sr2lnkrtTuAsASMBldRXKNbR W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR z ex lim Q tau qf Λ ks dg Dm Rc Wn
  k18 : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Sr2lnkrtTuAsASMBldRKMkxR W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds ex lim P (d + 1) E μ0 hb (hb + 4 + 3 * 17) Q tau qf Λ ks dg Dm ent Γ Y
  k19 : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Sr2lnkrtTuAsASMBldRKMktR W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds ex lim P (d + 1) E μ0 hb (hb + 4 + 3 * 18) Q tau qf Λ ks dg Dm ent Γ Y FTa FAa

def Sr2lnkrtTuAsASMBldKDMu.toRX {W S Zb Ds lim P d pB PB D B0 E z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR numJ nP ex tau Q hb μ0 Tfr sp Λ ks dg Dm ent Γ Y FTa FAa CD hE0 vf jf a1f Rc Wn}
    (R : Sr2lnkrtTuAsASMBldKDMu W S Zb Ds lim P d pB PB D B0 E z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR numJ nP ex tau Q hb μ0 Tfr sp Λ ks dg Dm ent Γ Y FTa FAa CD hE0 vf jf a1f Rc Wn) (hlP : Λ.lP = 3 + sr2lnkrtTuSlP) :
    Sr2lnkrtTuAsASMBldRXMu W S Zb Ds lim P d pB PB D B0 E z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR numJ nP ex tau Q hb μ0 Tfr sp Λ ks dg Dm ent Γ Y FTa FAa CD hE0 vf jf a1f Rc Wn where
  k15 := R.k15
  k16 := R.k16
  k17 := R.k17
  k18 := R.k18
  k19 := R.k19

namespace Sr2lnkrtTuAsASMCase
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}
  {D : Sr2lnkrtTuAsASMDesign} {Ne' : ℕ}

structure BldKDXRes (pB : ℕ) (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (S0 : BldBStart I r μ' CLS nE nT) (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) (Wn : ℕ) : Type where
  hb : BldRQHb I.lim (A.sp I.nl) (rkH I nE CLS) (I.shape nE) U.tau Dt.Q0d Dt.Λ Dt.ks Dt.dg Dt.Dm
  mu : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), Sr2lnkrtTuAsASMBldKDMu (I.lim.word) (I.lim.space) (I.Zfront) (Tl.Ds) (I.lim) (I.P) (I.dp) pB (I.PB) (I.RPGBnd) (I.B0) (sr2lnkrtTuChAE (I.B0) ((I.shape nE))) ((I.shape nE)) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) ((I.split.nFam I.steps)) ((I.split.nBlk I.steps)) ((I.geo.PV I.steps)) (I.PA) (((I.numJ) / (I.nP)) + 1) 2 (I.PA) (I.EDG) (I.POOL) ((I.fullQ nE)).numR (I.numJ) (I.nP) (sr2lnkrtTuAsTP13Ex0 (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1))) (U.tau) (Dt.Q0d) (I.hT) μ1 (Dt.Tfr) (A.sp I.nl) (Dt.Λ) (Dt.ks) (Dt.dg) (Dt.Dm) (sr2lnksEnt L (sr2lnkpN L nc) nc η I.N I.es) I.geo I.split (sr2lnkreFT L nc) (sr2lnkreFA L nc) (fun qf hv => bldRK_CD B H S0 U hnc hη μ1 hm qf hv rfl rfl rfl) (sr2lnkrtTuAsTP10_ChAE_le I.B0 (I.shape nE)) (fun i => rqVf U (i / (I.shape nE).nW)) (fun i => rqJf U (i / (I.shape nE).nW)) (fun i => rqA1 U (i / (I.shape nE).nW)) hb.Rc Wn

def BldKDXRes.toRP2 {pB : ℕ} {B : I.Loaded r μ' CLS nE nT} {H : I.Ok} {U : I.EdgeData μ' CLS nE nT}
    {S0 : BldBStart I r μ' CLS nE nT} {Tl : Sr2lnkrtTuAsASMBldBTail D Ne'} {Dt : Sr2lnkrtTuAsASMBldBData} {hnc : 0 < nc} {hη : 0 < η} {Wn : ℕ}
    (R : BldKDXRes pB B H U S0 Tl Dt hnc hη Wn) (hΛ : Dt.Λ = sr2lnkrtTuAsASMΛt L) :
    BldRP2XRes pB B H U S0 Tl Dt hnc hη Wn where
  hb := R.hb
  mu := fun μ1 hm => (R.mu μ1 hm).toRX (by rw [hΛ]; rfl)

structure BldKDFinal (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (S0 : BldBStart I r μ' CLS nE nT) (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (lam : ℕ → ℕ) (TBr : ℕ) : Type where
  hex : ∀ i < 64, ((sr2lnkrtTuAsTP13Ex0 (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1)) i : ℕ) : ℤ) ≤ I.lim.word
  LN : BldRLnRes I nE CLS U Dt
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
  hd0 : Dt.done0 = I.roDone nE CLS U Dt
  hdIB' : Dt.doneIB = I.roDoneIB nE CLS U Dt (bldRL_nl (I.roG nE CLS) U.tau (I.shape nE) Dt.Q0d)
  IB : Sr2lnkrtTuAsASMBldIIb I.lim I.P I.dp I.PB I.RPGBnd I.B0 I.liveEnd (I.shape nE) (sr2lnkrtTuAsWP1pIB I.hT)
    (I.fullQ nE).ibA (sr2lnkrtTuChACR I.B0 (I.shape nE)) (I.fullQ nE).nlA nT Dt.Q0d.cr (bldRL_nl (I.roG nE CLS) U.tau (I.shape nE) Dt.Q0d) Dt.doneIB (I.fullU nE).FiIB
  TL : ℕ
  Xhl : ℕ
  HL : BldRZHlRes I μ' nE CLS Dt lam Xhl TL
  ht : 240 + TL + (sr2lnkrtTuKT sr2lnkrtTuLayK (I.roG nE CLS).nT (sr2lnkrtTuBqT sr2lnkrtTuLayK LN.nb (I.roG nE CLS).nT 200)) + TBr ≤ Dt.Tb
  RA : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), BldRAiAtI B H U Dt μ1 hm
  RemA : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), BldEA2Rem B H U Dt μ1 hm
  Pin : BldEA2Pin B H U Dt
  RE : BldRE3AtP B H U Tl Dt hnc hη

end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDKE: dropping `Ke < 2` (`ModSr2LayNestedKindRamTuAsASMBldKE`)

`Ke` comes from `QE.cost`; raise it to `max Ke 2` (the cost bound only weakens).
-/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace APSPResearch.Modular.SharedRows
open Sr2lnkrtTuAsBldA

theorem sr2lnkrtTuAsASM_of_positive2 (build : BuildKe (2 ≤ ·)) : Sr2lnkraTuHom := by
  classical
  intro S L hk hL hset m har hF hlam hbd nc hnc om hom QE
  have valid : ∀ η : ℚ, 0 < η → η ≤ sr2lnkEmax L →
      ∃ A : Sr2lnkrtTuAsASMPlan QE m η, A.Good ∧ ∀ I : Sr2lnkrtTuAsASMCase A, I.Ok → I.Positive := by
    intro η hη he
    obtain ⟨Ne, Ce, Ke, hCe, hTed⟩ := QE.cost η hη he
    have hT2 : ∀ N es, max Ne 1 ≤ N → S.dom (es.map (srExchRate N)) →
        (QE.T η N es : ℝ) ≤ sr2lcPow Ce (max Ke 2) N (sr2lnkraE S L η N es) :=
      fun N es hN hd => (hTed N es ((le_max_left _ _).trans hN) hd).trans
        (sr2lcPow_mono_K hCe ((le_max_right _ _).trans hN) (le_max_left _ _))
    obtain ⟨D, Ne', hle, hrun⟩ := build hk hL hset har hF hlam hbd nc hnc om hom QE η hη he Ce
      (max Ke 2) (max Ne 1) (le_max_right _ _) hCe hT2
    exact ⟨D.plan QE m hset hF hnc hη Ce (max Ke 2) Ne', D.good QE m hset hF hnc hη Ce (max Ke 2) Ne' hCe
      (fun N es hN hd => hT2 N es (hle.trans hN) hd), hrun⟩
  have allη : ∀ η : ℚ, ∃ A : Sr2lnkrtTuAsASMPlan QE m η, 0 < η → η ≤ sr2lnkEmax L →
      A.Good ∧ ∀ I : Sr2lnkrtTuAsASMCase A, I.Ok → I.Positive := by
    intro η
    by_cases hv : 0 < η ∧ η ≤ sr2lnkEmax L
    · obtain ⟨A, hg⟩ := valid η hv.1 hv.2
      exact ⟨A, fun _ _ => hg⟩
    · obtain ⟨A, _⟩ := valid _ (sr2lnkEmax_pos hk hL) le_rfl
      exact ⟨⟨A.sp, A.sz, A.Ce, A.Ke, A.Ne⟩, fun h1 h2 => (hv ⟨h1, h2⟩).elim⟩
  choose plans hplans using allη
  exact sr2lnkrtTuAsASM_package hset hF hnc har plans
    (fun η a b => (hplans η a b).1) (fun η a b => (hplans η a b).2)



end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, stage B top: polynomial bounds (`ModSr2Hub2PlanQCoreBTopPoly`)

Prefix `sr2h2qcbd`. Small facts for packaging the stage need and extent as one `polyBound`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qcbd_pbn (S K n q K0 j : ℕ) (hj : j ≤ K) :
    (n + 1) ^ j ≤ polyBound S K [n, q, K0] := by
  unfold polyBound
  rw [sr2h2qcbd_pbX]
  have h1 : n + 1 ≤ (n + 1) * ((q + 1) * (K0 + 1)) :=
    Nat.le_mul_of_pos_right _ (by positivity)
  have h2 : 1 ≤ (n + 1) * ((q + 1) * (K0 + 1)) := Nat.one_le_iff_ne_zero.2 (by positivity)
  calc (n + 1) ^ j ≤ ((n + 1) * ((q + 1) * (K0 + 1))) ^ j := Nat.pow_le_pow_left h1 _
    _ ≤ ((n + 1) * ((q + 1) * (K0 + 1))) ^ K := Nat.pow_le_pow_right h2 hj
    _ ≤ 2 ^ S * ((n + 1) * ((q + 1) * (K0 + 1))) ^ K :=
        Nat.le_mul_of_pos_left _ (by positivity)

theorem sr2h2qcbd_pbc (S K n q K0 c : ℕ) (hc : c ≤ 2 ^ S) : c ≤ polyBound S K [n, q, K0] := by
  have h1 : 1 ≤ polyBound 0 K [n, q, K0] := by
    have := sr2h2qc_pb_one 0 K [n, q, K0]; exact this
  have := sr2h2qc_pb_mono (s := 0) (s' := S) (k := K) (k' := K) (Nat.zero_le _) le_rfl [n, q, K0]
  have h2 : 2 ^ S ≤ polyBound S K [n, q, K0] := by
    have := sr2h2qc_pb_add 0 S K [n, q, K0]
    rw [Nat.zero_add] at this; rw [this]; exact Nat.le_mul_of_pos_right _ h1
  omega

theorem sr2h2qcbd_log_le (n : ℕ) : Nat.log2 n + 1 ≤ n + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h1 : Nat.log2 n < n := by
      rw [Nat.log2_lt hn.ne']; exact Nat.lt_two_pow_self
    omega

theorem sr2h2qcbd_nSub_le (n : ℕ) (x : ℕ) (hx : x ≤ Nat.log2 n * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98) :
    64 * 2 ^ x ≤ 64 * n ∨ n = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Or.inr rfl
  left
  have h1 : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le hn.ne'
  have h2 : x ≤ Nat.log2 n := by omega
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by norm_num) h2).trans h1)

theorem sr2h2qcbd_up2 {s k S K n q K0 nSub : ℕ} (h : nSub ≤ 64 * n) (hs : s + 7 * k ≤ S)
    (hk : 6 * k ≤ K) : polyBound s k [n, nSub] ≤ polyBound S K [n, q, K0] :=
  (sr2h2qcbd_pb2 s k n q K0 nSub h).trans (sr2h2qc_pb_mono hs hk _)

theorem sr2h2qcbd_up6 {s k S K n q K0 nSub : ℕ} (h : nSub ≤ 64 * n) (hs : s + 7 * k ≤ S)
    (hk : 6 * k ≤ K) : polyBound s k [n, nSub, n, n, n, q] ≤ polyBound S K [n, q, K0] :=
  (sr2h2qcbd_pb6 s k n q K0 nSub h).trans (sr2h2qc_pb_mono hs hk _)

end APSPResearch.Modular.SharedRows

end
end

module

public import Submission.M120
public import Submission.M126
public import Submission.M129
public import Submission.M13
public import Submission.M153
public import Submission.M155
public import Submission.M159
public import Submission.M161
public import Submission.M162
public import Submission.M164
public import Submission.M167
public import Submission.M173
public import Submission.M177
public import Submission.M178
public import Submission.M179
public import Submission.M180
public import Submission.M181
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
# BLDRA d: fourth shrink of `BldRTAt` (primed; supersedes `BldRAc`)

Agent BLDRA, 2026-12-24. `Sr2lnkrtTuAsASMBldRAdAt` = `BldRTAt` minus 18 derived = 33 residual. New canonical `Dt := bldRB_Dt` (= `bldRD_Dt` with `ks := geo.ks`, `w8 := T5w ..`, `cfg := bldRB_cfgE ..`).
`ks := geo.ks` (not `par.toNat`): `Γ.ks` is `0` beyond `nb`, so `d_hks : ks = Γ.ks` (function equality) was FALSE for `bldRD_Dt.ks` (`par.getD (kOff+g)` for `g >= nb`); `hksT` is now proved from the header (`B.header ..hks`, as in `bldRM_CA`).
## TABLE (delta to BldRAc)
| field | status | producer |
|---|---|---|
| `d_hks` `d_hcfg` | D | choice of `Dt.ks`, `Dt.cfg` (rfl) |
| `d_hG` | D | `Λt L .G = L.nb = sr2lnklG ent` (`sr2lnks_G`) |
| `d_htG` | D | `0 < steps` (`sr2lnkv_T_ge`, `H.hNall`, `H.pre.dom`) times `L.nb >= 1` |
| `d_hnP1` | D | `π : Fin numJ -> Fin nP`, `1 <= numJ` (`U.r4_h1J`): `Fin.pos` |
| `d_Wb` | D | `space <= word` from `H.hwide, H.hlim`; `1 <= space` from `H.gap` |
| `d_G` | D | `WP5dGap`: `hex54` (WP1cEx slot 54), `hWc` (`Dn18_nktW_eq`), `hnW rfl`, `hnB rfl`, `hnPv` (`Ok.nPv_eq`) |
| `d_hNW` | D | `WP5d_ex54` |
| others | as BldRAc | |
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
structure Sr2lnkrtTuAsASMBldRAdAt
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
  i_hnW : h.nW ≤ Zb
  i_hnCls : F.nCls ≤ Zb
  i_hAr : ∀ s ∈ sr2lnkrtTuTLSlots h pl, B0 + sr2lnkrtTuLayK ≤ s.1 ∧ s.1 + s.2 ≤ E
  r5_hmV : (pl.itm.VOF, pl.itm.nV, pl.itm.vofv) ∈ done0
  r5_hmR : (pl.itm.RCL, pl.itm.nR, pl.itm.rclv) ∈ done0
  r5_hmP : pl.itm.PH = pl.ph.A
  r5_hrclLt : ∀ τ < h.nT, ∀ ρ < pl.lab.cR τ, ∀ g < pl.lab.nLab τ, (pl.lab.vOf τ ρ g).isSome → pl.lab.rcl τ ρ g < F.nCls
  r4_hHv : ∀ s, 3 ≤ s → s < sr2lnkrtTuLayK → sr2lnkrtTuHvf h 0 0 0 s ≤ lim.space + 4000 * Zb
  r4_hbv : ∀ q < pl.nE, pl.lab.eg (pl.xq q) ≤ pl.Bd ∧ (pl.F.cls ((pl.xq q).1, pl.π (pl.xq q).2.1)).val ≤ pl.Bd ∧ pl.lab.erow (pl.xq q) ≤ pl.Bd ∧ pl.lab.ename (pl.xq q) ≤ pl.Bd ∧ pl.a1q q ≤ pl.Bd ∧ h.DWE + q * h.nW ≤ lim.space ∧ pl.lab.cR (pl.lab.etup (pl.xq q)) ≤ pl.Bd ∧ pl.lab.cJ (pl.lab.etup (pl.xq q)) ≤ pl.Bd ∧ numR ≤ pl.Bd ∧ pl.nP ≤ pl.Bd ∧ numJ ≤ pl.Bd ∧ nPv ≤ pl.Bd ∧ h.nW ≤ pl.Bd
  r4_hnB : 16 * (8 * pl.nE + 10) ≤ pl.Bd
  r4_hpOutZ : pOut ≤ Zb
  x4_hsub : ∀ t' ∈ sr2lnkrtTuAsNU1Tabs h pl, t' ∈ done0
  x4_hE : sr2lnkrtTuAsPL1S0 B0 z done0 + sr2lnkrtTuAsTP2Total h (sr2lnkrtTuAsASMT4Pl0 Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB) + 1 ≤ E
  x4_hd : d + 3 < lim.depth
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

def bldRB_cfgE {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ) (sg : Sr2lnkrtTuAsWP5aFree)
    (Λ : Sr2lnkrexrL) (ks : ℕ → ℕ) (Dm : ℕ) (h : Sr2lnkrtTuHv) (hb phSrc Wm tF w0 w1 w2 Zb nP : ℕ) : Sr2lnkrtTuAsNU1Cfg :=
  sr2lnkrtTuAsNU11_cfg { hb := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).cfg_hb, Zb := Zb, phSrc := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).cfg_phSrc, ec_FT := (sr2lnkrtTuAsNU11_ecFT Γ), ec_FA := (sr2lnkrtTuAsNU11_FA Γ), ec_wm := (sr2lnkrtTuAsNU11_wm Γ Z), ec_X := Zb, eg_FT := (sr2lnkrtTuAsNU11_egFT Γ Z), eg_FA := (sr2lnkrtTuAsNU11_FA Γ), eg_wm := (sr2lnkrtTuAsNU11_wm Γ Z), eg_X := Zb, eg_HY := (sr2lnkrtTuAsNU11_HY Γ Z), er_X := Zb, er_N8 := (Γ.nktNPos t), er_Cb8 := (Γ.nktNPos t), er_Y8 := (Γ.PV t), er_sPV8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).er_sPV8, er_sN8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).er_sN8, er_tS8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).er_tS8, er_tF8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).er_tF8, er_eS8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).er_eS8, er_eF8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).er_eF8, en_X := Zb, en_N8 := (Γ.nktNPos t), en_Y8 := (max nP (Γ.PA t)), en_sPOOL8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).en_sPOOL8, en_sPA8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).en_sPA8, en_snPv8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).en_snPv8, en_sN8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).en_sN8, en_snP8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).en_snP8, en_snJ8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).en_snJ8, en_tS8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).en_tS8, en_tF8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).en_tF8, en_eS8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).en_eS8, en_eF8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).en_eF8 } { sig_FT := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FT, sig_TabT := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabT, sig_MetaT := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaT, sig_WM0T := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0T, sig_WM1T := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1T, sig_WmT := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WmT, sig_RmT := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_RmT, sig_WnT := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnT, sig_mkT := (Γ.nktNPos t), sig_XT := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_XT, sig_wmT := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wmT, sig_wm0T := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm0T, sig_wm1T := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm1T, sig_FP := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FP, sig_TabP := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabP, sig_MetaP := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaP, sig_WM0P := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0P, sig_WM1P := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1P, sig_WmP := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WmP, sig_RmP := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_RmP, sig_WnP := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnP, sig_mkP := (Γ.nktNPos t), sig_XP := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_XP, sig_wmP := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wmP, sig_wm0P := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm0P, sig_wm1P := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm1P, sig_FE := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FE, sig_TabE := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabE, sig_MetaE := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaE, sig_WM0E := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0E, sig_WM1E := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1E, sig_WmE := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WmE, sig_RmE := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_RmE, sig_WnE := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnE, sig_mkE := (Γ.nktNPos t), sig_XE := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_XE, sig_wmE := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wmE, sig_wm0E := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm0E, sig_wm1E := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm1E, sig_HYE := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_HYE, sig_wyE := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wyE } Dm h Λ ks

def bldRB_Dt1 (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData) :
    Sr2lnkrtTuAsASMBldBData :=
  { bldRA_Dt B H U hnc hη tm sz F with ks := fun g => I.geo.ks g }

/-- The canonical `Dt` of BldRAd. -/
def bldRB_Dt (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData) :
    Sr2lnkrtTuAsASMBldBData :=
  { bldRB_Dt1 B H U hnc hη tm sz F with
    cfg := bldRB_cfgE I.split I.steps (bldMJ_sg L nc om I.lim.space I.Zfront) (sr2lnkrtTuAsASMΛt L) (fun g => I.geo.ks g)
      (bldRB_Dt1 B H U hnc hη tm sz F).Dm (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) I.hT I.PH (sr2lnkreWm L nc)
      (sr2lnkrtTuAsQTDbT (Sr2lnkrtTuAsBldA.sg L nc om).sig_WnT (I.geo.nktNPos I.steps) (sr2lnkreWm L nc))
      (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) I.Ztail I.nP }

theorem bldRB_hksT (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) :
    ∀ g < L.nb, ((I.geo.ks g : ℕ) : ℤ) = (sr2lnkraPar L nc η 0 [] I.N I.es).getD (sr2lnkrmM L.nb + 32 + g) 0 := by
  intro g hg
  have hd := B.header I.q0 I.q0_ok
  unfold Hdr at hd
  have hnp := sr2lnkrtTuAsASMCpy_kOff_G L.nb
  have e2 : I.mem μ' (I.PB + (sr2lnkrmM L.nb + 32 + g)) = I.μ (I.PB + (sr2lnkrmM L.nb + 32 + g)) := by
    unfold mem sr2lnkrtTuAsTP16Mem
    rw [if_pos ⟨Nat.le_add_right _ _, by omega⟩]
  have e3 := hd.hks g hg
  rw [← sr2lnkrf_seg_get H.hseg (i := sr2lnkrmM L.nb + 32 + g) (by simp [sr2lnkraPar, sr2lnkrqPar_length]; omega), ← e2]
  exact e3.symm

theorem bldRB_hG (Dt : Sr2lnkrtTuAsASMBldBData) (hΛ : Dt.Λ = sr2lnkrtTuAsASMΛt L) :
    Dt.Λ.G = sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η I.N I.es) := by
  rw [hΛ]; exact (sr2lnks_G L (sr2lnkpN L nc) nc η I.N I.es).symm

theorem bldRB_nP1 (U : I.EdgeData μ' CLS nE nT) : 1 ≤ I.nP :=
  Nat.succ_le_of_lt (I.π ⟨0, U.r4_h1J⟩).pos

theorem bldRB_Wb (H : I.Ok) : Sr2lnkrtTuAsASMT2Wb I.lim I.lim.space := by
  have hw := H.hwide
  have hl := H.hlim
  have g := H.gap
  have e : I.EDG ≤ I.PB := Nat.sub_le _ _
  have hSW : (I.lim.space : ℤ) ≤ I.lim.word := by
    rw [hl]; exact le_trans (by exact_mod_cast Nat.le_add_right _ _) hw
  refine ⟨?_, hSW, hSW⟩
  have : 1 ≤ I.lim.space := by rw [hl]; omega
  exact le_trans (by exact_mod_cast this) hSW

theorem bldRB_htG (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) :
    1 ≤ I.steps * sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η I.N I.es) := by
  rw [sr2lnks_G]
  have h1 := (sr2lnkv_T_ge hk hL nc hnc hη.le H.pre.dom H.hNall.2.1).1
  exact Nat.mul_pos h1 hL.nb_pos

theorem bldRB_G (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) :
    Sr2lnkrtTuAsWP5dGap I.geo I.steps I.fam.nPv (sr2lnkreDn18WnC L nc) (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [bldRPh, sr2lnkrtTuAsWP1cEx]; exact Or.inl rfl
  · exact (sr2lnkreDn18_nktW_eq hk hL nc om η I.N I.es).symm
  · rfl
  · have hG := sr2lnks_G L (sr2lnkpN L nc) nc η I.N I.es
    change I.split.nBlk I.steps = I.steps * sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η I.N I.es) * I.geo.Kc
    rfl
  · exact (H.nPv_eq hnc hη.le).symm

theorem bldRB_NW (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) :
    I.geo.nktNPos I.steps ≤ (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))).nW * (Sr2lnkrtTuAsBldA.sg L nc om).sig_WnT := by
  have G := bldRB_G (nE := nE) (CLS := CLS) H hnc hη
  have e := sr2lnkrtTuAsWP5d_ex54 G
  rw [← e, G.hex54]
  exact Nat.le_of_eq rfl

/-- The residual at the single choice of data. -/
abbrev BldRAdAtI (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Dt : Sr2lnkrtTuAsASMBldBData) (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1) : Type :=
  Sr2lnkrtTuAsASMBldRAdAt I.split I.steps (I.split.fp I.steps I.φ) I.inst (I.fam.pv I.π) (I.fam.frame I.φ) Dt.cfg
    (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) (I.shape nE) (I.rtCsr B H μ1 hm) I.ξ I.B0 0 (L.np - 1) I.nP U.lst U.qf
    I.bldBoff I.bldBpj (I.bldBER nE U.xq) U.xq Dt.a1q (I.fullQ nE).phA Dt.vofB Dt.rclB I.lim I.P I.dp I.PB I.RPGBnd I.liveEnd I.Ztail
    Dt.done0 Dt.Λ Dt.ks Dt.dg Dt.Dm (sr2lnkrtTuAsWP1pS I.hT) (sr2lnkrtTuAsWP1pG I.hT) (bldRPpl B H U Dt) Dt.w8
    (bldMJ_sg L nc om I.lim.space I.Zfront) (I.hT) (I.PH) (sr2lnkreWm L nc) (sr2lnkrtTuAsQTDbT (Sr2lnkrtTuAsBldA.sg L nc om).sig_WnT (I.geo.nktNPos I.steps) (sr2lnkreWm L nc)) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreDn18WnC L nc) (I.geo.phis) (I.TUP) (I.PH) (I.POOL) (I.EDG) (CLS) (L.nb) (U.fin) ((I.fam.tups I.φ sr2lcξ0).map fun c => (c.pop, c.sig)) (A.body I.nl I.hb (sr2lnkrmNp L.nb 0)) (QE.body η I.nl (I.hb + 1) (sr2lnkrmNp L.nb 0)) (sr2lnkrtTuAsTDPDivBody (I.nl + 1) (I.nl + 2) I.nl) (sr2lnkrexBody 3 2 (I.nl + 1) (I.nl + 2) I.nl (sr2lnkrtTuAsWP3E L nc)) (QE.H η I.nl (I.hb + 1) (sr2lnkrmNp L.nb 0)) (A.sp I.nl) (I.nl) (I.i) (I.hb) (I.cn) (nE) (I.split.nBlk I.steps) (I.split.nTag I.steps / I.split.nFam I.steps) (I.split.nFam I.steps) (I.numJ) (I.nP) (I.PA) (I.split.nTag I.steps) (fun idx => sr2lnkrtTuAsTQwe I.split I.steps (I.split.fp I.steps I.φ) (I.fam.pv I.π) U.lst (idx / (3 * I.split.nBlk I.steps)) (idx % (3 * I.split.nBlk I.steps))) (I.N) (sr2lnkraE S L η I.N I.es) (sr2lnkraE S L η I.N I.es - (S.st (I.es.map (srExchRate I.N))).A - η) (24 * (sr2lnkrtTuAsSZM L nc η : ℝ)^6) (24 * (sr2lnkrtTuAsSZHM L nc η : ℝ)^6) (24 * (sr2lnkrtTuAsSZIM L nc η : ℝ)^7) (sr2lnkrtTuFiIB I.label I.label.nT) (sr2lnkrtTuFeRB I.label I.label.nT) (sr2lnkrtTuFeSB I.label I.label.nT) (nE) (I.geo.nktNPos I.steps) (L.nb) (sr2lnkrtTuFiIB I.label I.label.nT) (I.inst.capA) (sr2lnkrtTuFiIB I.label I.label.nT)



/-- **The residual of the primed TL'/BE'** over the canonical `Dt := bldRB_Dt`. -/
structure BldRAdFin (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData) : Type where
  hdn : ∀ t ∈ (bldRB_Dt B H U hnc hη tm sz F).done0, t.1 + t.2.1 ≤ sr2lnkrtTuChAE I.B0 (I.shape nE)
  hpos : 0 < nE
  hd0 : (bldRB_Dt B H U hnc hη tm sz F).done0 = sr2lnkrtTuAsASMBldI_done0 I.B0 (I.shape nE) (I.roHx nE CLS) I.hT
    (bldRB_Dt B H U hnc hη tm sz F).Q0d (sr2lnkrtTuAsASMBldI_qfc U.tau (I.shape nE).nE (I.shape nE).nT)
  RA : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), BldRAdAtI B H U (bldRB_Dt B H U hnc hη tm sz F) μ1 hm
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
# BLDNX3 a: the derived position-count facts and the primed `BldRYHb'` (`ModSr2LayNestedKindRamTuAsASMBldNX3a`)

## TABLE
| item | statement | status |
|---|---|---|
| `bldNX_hNx` | `(I.shape nE).nW * (BldA.sg L nc om).sig_WnT = I.geo.nktNPos I.steps` | DERIVED (`bldRB_G`: `hex54`, `hnW rfl`, `hnB rfl`, `hWc = Dn18_nktW_eq`; `WP5d_ex54`) |
| `bldNX_hnWW` | `(nW : ℤ) ≤ w` from `hNW : (nktNPos : ℤ) ≤ w` (`nW ≤ nW * Wn`, `1 ≤ Wn = nktW`) | DERIVED |
| `bldNX_hWnW` | `(Wn : ℤ) ≤ w` from `hNW` (`1 ≤ nW = 3*steps*G*Kc`: `bldRB_htG`, `bldD_hKc`) | DERIVED |
| `BldRYHb'` | `BldRYHb` WITHOUT `hNx hnWW hWnW` and `hP1` (`PV_pos`), all derived | primed record |
| `BldRYHb'.toYHb` | back to `BldRYHb` (needs `hNn`-style `hNx` data from the three lemmas) | converter |
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light

/-- `BldRYHb` without the three derived fields. -/
structure BldRYHb' {L : Sr2LaySpec} {nc : ℕ} (om : Sr2lnkxOm L nc) (Nn : ℕ) (lim : Limits) (h : Sr2lnkrtTuHv) (zz : Sr2lnkrtTuSz) (tau : ℕ → ℕ)
    (Q : Sr2lnkrtTuAsTLFDat) (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ) : Type where
  Rc : BldRYRec om Nn lim h zz tau Q Λ ks dg Dm
  hW : (sr2lnkrtTuNxCB Nn Nn h.nR h.PV : ℤ) ≤ lim.word
  hNW : (Nn : ℤ) ≤ lim.word
  hWN : ((2 ^ Nn + Nn + Nn + 4 : ℕ) : ℤ) ≤ lim.word
  hWJ : ((2 ^ Nn + Nn + Nn + 4 + h.SL + h.AO + h.AO * 2 ^ Nn + h.SL * (h.AO * 2 ^ Nn) : ℕ) : ℤ) ≤ lim.word

def BldRYHb'.toYHb {L : Sr2LaySpec} {nc : ℕ} {om : Sr2lnkxOm L nc} {Nn : ℕ} {lim : Limits} {h : Sr2lnkrtTuHv} {zz : Sr2lnkrtTuSz} {tau : ℕ → ℕ}
    {Q : Sr2lnkrtTuAsTLFDat} {Λ : Sr2lnkrexrL} {ks dg : ℕ → ℕ} {Dm : ℕ} (R : BldRYHb' om Nn lim h zz tau Q Λ ks dg Dm)
    (hP1 : 1 ≤ h.PV) (hNx : h.nW * (Sr2lnkrtTuAsBldA.sg L nc om).sig_WnT = Nn) (hnWW : (h.nW : ℤ) ≤ lim.word)
    (hWnW : ((Sr2lnkrtTuAsBldA.sg L nc om).sig_WnT : ℤ) ≤ lim.word) : BldRYHb om Nn lim h zz tau Q Λ ks dg Dm :=
  ⟨R.Rc, hP1, R.hW, R.hNW, hNx, hnWW, hWnW, R.hWN, R.hWJ⟩

namespace Sr2lnkrtTuAsASMCase
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}

theorem bldNX_hNx (CLS : ℕ) (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) :
    (I.shape nE).nW * (Sr2lnkrtTuAsBldA.sg L nc om).sig_WnT = I.geo.nktNPos I.steps := by
  have G := bldRB_G (nE := nE) (CLS := CLS) H hnc hη
  exact G.hex54.symm.trans (sr2lnkrtTuAsWP5d_ex54 G)

theorem bldNX_Wn1 (nE CLS : ℕ) (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) : 1 ≤ (Sr2lnkrtTuAsBldA.sg L nc om).sig_WnT := by
  have G := bldRB_G (nE := nE) (CLS := CLS) H hnc hη
  have h1 : (Sr2lnkrtTuAsBldA.sg L nc om).sig_WnT = I.geo.nktW := G.hWc
  rw [h1]; unfold Sr2lnklGeo.nktW; omega

theorem bldNX_nW1 (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) (S0 : BldBStart I r μ' CLS nE nT) : 1 ≤ (I.shape nE).nW := by
  have h1 := bldRB_htG (hk := hk) (hL := hL) (om := om) (I := I) H hnc hη
  have h2 := bldD_hKc S0
  show 1 ≤ 3 * I.split.nBlk I.steps
  have : I.split.nBlk I.steps = I.steps * sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η I.N I.es) * I.geo.Kc := rfl
  rw [this]
  have := Nat.mul_pos h1 h2
  omega

theorem bldNX_hnWW (CLS : ℕ) (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) {w : ℤ} (hNW : ((I.geo.nktNPos I.steps : ℕ) : ℤ) ≤ w) :
    (((I.shape nE).nW : ℕ) : ℤ) ≤ w := by
  have e := bldNX_hNx (nE := nE) CLS (om := om) H hnc hη
  have h1 := bldNX_Wn1 (om := om) nE CLS H hnc hη
  refine le_trans ?_ hNW
  rw [← e]; exact_mod_cast Nat.le_mul_of_pos_right _ h1

theorem bldNX_hWnW (CLS : ℕ) (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) (S0 : BldBStart I r μ' CLS nE nT) {w : ℤ}
    (hNW : ((I.geo.nktNPos I.steps : ℕ) : ℤ) ≤ w) :
    (((Sr2lnkrtTuAsBldA.sg L nc om).sig_WnT : ℕ) : ℤ) ≤ w := by
  have e := bldNX_hNx (nE := nE) CLS (om := om) H hnc hη
  have h1 := bldNX_nW1 (om := om) H hnc hη S0
  refine le_trans ?_ hNW
  rw [← e]; exact_mod_cast Nat.le_mul_of_pos_left _ h1

end
end Sr2lnkrtTuAsASMCase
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
# BLDRP2 a: pB-generic copies (`ModSr2LayNestedKindRamTuAsASMBldRP2a`)

Agent BLDRP2 (a). Generated by script from the listed decls with `Prefill.entry I.hT I.tsz` turned into the variable `pB`; see `ModSr2LayNestedKindRamTuAsASMBldRP2a` for the TABLE.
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

abbrev BldRP2GMu2 (pB : ℕ) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (μ1 : ℕ → ℤ) : Type :=
  Sr2lnkrtTuAsASMBldGMu2 (I.lim.word) (I.lim.space) (I.Zfront) (Tl.Ds) (I.lim) (I.P) (I.dp) pB (I.PB) (I.RPGBnd) (I.B0) (sr2lnkrtTuChAE (I.B0) ((I.shape nE))) ((I.shape nE)) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) ((I.split.nFam I.steps)) ((I.split.nBlk I.steps)) ((I.geo.PV I.steps)) (I.PA) (((I.numJ) / (I.nP)) + 1) 2 (I.PA) (I.EDG) (I.POOL) ((I.fullQ nE)).numR (I.numJ) (I.nP) (sr2lnkrtTuAsTP13Ex0 (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1))) (U.tau) (Dt.Q0d) (I.hT) μ1 (Dt.Tfr) (A.sp I.nl) (Dt.Λ) (Dt.ks) (Dt.dg) (Dt.Dm)

structure BldRP2GRes (pB : ℕ) (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type where
  mu : ∀ μ1 : ℕ → ℤ, I.RPGMfr μ' μ1 → Sr2lnkrtTuAsASMBldRPGMuR (I.lim.word) (I.lim.space) (I.Zfront) (Tl.Ds) (I.lim) (I.P) (I.dp) pB (I.PB) (I.RPGBnd) (I.B0) (sr2lnkrtTuChAE (I.B0) ((I.shape nE))) ((I.shape nE)) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) ((I.split.nFam I.steps)) ((I.split.nBlk I.steps)) ((I.geo.PV I.steps)) (I.PA) (((I.numJ) / (I.nP)) + 1) 2 (I.PA) (I.EDG) (I.POOL) ((I.fullQ nE)).numR (I.numJ) (I.nP) (sr2lnkrtTuAsTP13Ex0 (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1))) (U.tau) (Dt.Q0d) (I.hT) μ1 (Dt.Tfr) (A.sp I.nl) (Dt.Λ) (Dt.ks) (Dt.dg) (Dt.Dm)

structure BldRP2KRes (pB : ℕ) (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type where
  mu : ∀ μ1 : ℕ → ℤ, I.RPGMfr μ' μ1 → Sr2lnkrtTuAsASMBldKMu (I.lim.word) (I.lim.space) (I.Zfront) (Tl.Ds) (I.lim) (I.P) (I.dp) pB (I.PB) (I.RPGBnd) (I.B0) (sr2lnkrtTuChAE (I.B0) ((I.shape nE))) ((I.shape nE)) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) ((I.split.nFam I.steps)) ((I.split.nBlk I.steps)) ((I.geo.PV I.steps)) (I.PA) (((I.numJ) / (I.nP)) + 1) 2 (I.PA) (I.EDG) (I.POOL) ((I.fullQ nE)).numR (I.numJ) (I.nP) (sr2lnkrtTuAsTP13Ex0 (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1))) (U.tau) (Dt.Q0d) (I.hT) μ1 (Dt.Tfr) (A.sp I.nl) (Dt.Λ) (Dt.ks) (Dt.dg) (Dt.Dm) (sr2lnkrtTuAsTP10_ChAE_le I.B0 (I.shape nE))

def bldRP2_mu2 {pB : ℕ} {B : I.Loaded r μ' CLS nE nT} {H : I.Ok} {U : I.EdgeData μ' CLS nE nT}
    {Tl : Sr2lnkrtTuAsASMBldBTail D Ne'} {Dt : Sr2lnkrtTuAsASMBldBData} {hnc : 0 < nc} {hη : 0 < η}
    (H' : I.Ok) (S0 : BldBStart I r μ' CLS nE nT) (TF : BldBTailFacts I Tl r μ' CLS nE nT) (hNe : Ne' ≤ I.N)
    (hex : ∀ i < 64, ((sr2lnkrtTuAsTP13Ex0 (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1)) i : ℕ) : ℤ) ≤ I.lim.word)
    (hΛ : Dt.Λ = sr2lnkrtTuAsASMΛt L)
    (hksT : ∀ g < L.nb, (Dt.ks g : ℤ) = (sr2lnkraPar L nc η 0 [] I.N I.es).getD (sr2lnkrmM L.nb + 32 + g) 0)
    (Rg : BldRP2GRes pB B H U Tl Dt hnc hη) (Rk : BldRP2KRes pB B H U Tl Dt hnc hη)
    (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1) : BldRP2GMu2 pB U Tl Dt μ1 :=
  let M := Rg.mu μ1 hm
  let C := bldRPG_C H' S0 Dt hΛ hksT μ1 hm (by rfl) M.CA
  let K := Rk.mu μ1 hm
  let r01 := sr2lnkrtTuAsASMBldK_R0R1_gen rfl K
  let h := sr2lnkrtTuAsASMBldK_h15_19_gen hex (bldRPG_num H' Tl hNe TF) rfl rfl rfl (bldG_hd4 H') rfl rfl C K
  { C := C, R0 := r01.1, R1 := r01.2, h15 := h.1, h16 := h.2.1, h17 := h.2.2.1, h18 := h.2.2.2.1, h19 := h.2.2.2.2,
    hprov := M.hprov, hT := M.hT }

def bldRP2_R0' {pB : ℕ} (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η)
    (S0 : BldBStart I r μ' CLS nE nT) (TF : BldBTailFacts I Tl r μ' CLS nE nT)
    (Des : Sr2lnkrtTuAsASMBldBDes L nc D Ne') (hAD : ∀ nl, A.sp nl = D.sp nl)
    (GDes : Sr2lnkrtTuAsASMBldGDes D Tl.Ds) (hQ : BldGQTie I Dt.Q0d)
    (hNe : Ne' ≤ I.N)
    (hex : ∀ i < 64, ((sr2lnkrtTuAsTP13Ex0 (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1)) i : ℕ) : ℤ) ≤ I.lim.word)
    (hΛ : Dt.Λ = sr2lnkrtTuAsASMΛt L)
    (hksT : ∀ g < L.nb, (Dt.ks g : ℤ) = (sr2lnkraPar L nc η 0 [] I.N I.es).getD (sr2lnkrmM L.nb + 32 + g) 0)
    (Rg : BldRP2GRes pB B H U Tl Dt hnc hη) (Rk : BldRP2KRes pB B H U Tl Dt hnc hη) :
    Sr2lnkrtTuAsASMS7R0Res (I.lim.word) (I.lim.space) (I.Zfront) (Tl.Ds) (I.lim) (I.P) (I.dp) pB (I.PB) (I.RPGBnd) (I.B0) (sr2lnkrtTuChAE (I.B0) ((I.shape nE))) ((I.shape nE)) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) ((I.split.nFam I.steps)) ((I.split.nBlk I.steps)) ((I.geo.PV I.steps)) (I.PA) (((I.numJ) / (I.nP)) + 1) 2 (I.PA) (I.EDG) (I.POOL) ((I.fullQ nE)).numR (I.numJ) (I.nP) (sr2lnkrtTuAsTP13Ex0 (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1))) (U.tau) (Dt.Q0d) (I.hT) (Dt.Tfr) (I.RPGMfr μ') (sr2lnkrtTuAsASMR1Mb (I.RPGMfr μ') (I.PB) (I.RPGBnd) (I.B0) (sr2lnkrtTuChAE (I.B0) ((I.shape nE))) ((I.shape nE)) (sr2lnkrtTuLayHv (I.B0) ((I.shape nE)) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) ((I.split.nFam I.steps)) ((I.split.nBlk I.steps)) ((I.geo.PV I.steps)) (I.PA) (((I.numJ) / (I.nP)) + 1) 2 (I.PA) (I.EDG) (I.POOL) ((I.fullQ nE)).numR) (U.tau) (Dt.Q0d)) where
  hd4 := bldG_hd4 H
  rem := fun μ1 hm => by
    have M := bldRP2_mu2 H S0 TF hNe hex hΛ hksT Rg Rk μ1 hm
    have hpl := bldG_place H
    exact {
      N := bldRPG_num H Tl hNe TF
      hE := rfl
      hhas := fun τ hτ => by
        have h1 := U.nT_eq
        exact U.hhas τ (by change τ < I.label.nT at hτ; omega)
      sp := A.sp I.nl, nl := I.nl
      hnl := by have := Des.hnl I.nl; rw [← hAD I.nl] at this; exact this.symm
      hlib := hpl.1, Bb := sr2lnkrtTuAsTP15BBody I.hT
      hP := fun j hj => by
        rw [sr2lnkrtTuAsTP14_FBody_eq] at hj ⊢
        exact hpl.2 j hj
      hnE := bldG_hnE H U S0.hnE0
      hed := fun i hi => by
        have h1 := U.nT_eq
        obtain ⟨a, b, c, d⟩ := bldRPG_hed U (E := sr2lnkrtTuChAE I.B0 (I.shape nE)) (B0 := I.B0)
          (S0.hEge.trans S0.hlay.2.le) μ1 hm i hi
        refine ⟨a, b, c, ?_⟩
        change _ < I.label.nT
        omega
      hW := by change sr2lnkrtTuXpV Dt.Q0d.cr (fun _ => 1) I.label.nT = _; rw [hQ.cr]; rfl
      hN := by change sr2lnkrtTuXpV Dt.Q0d.cn (fun _ => 1) I.label.nT = _; rw [hQ.cn]; rfl
      hJ := by change sr2lnkrtTuXpV Dt.Q0d.cj (fun _ => 1) I.label.nT = _; rw [hQ.cj]; rfl
      hnW := rfl, hMK := rfl
      Λ := Dt.Λ, ks := Dt.ks, dg := Dt.dg, Dm := Dt.Dm
      C := M.C
      hDs := fun i hi hl e h => GDes.hDs I.nl i hi (hl := hl) (e := e) (by rw [← hAD I.nl]; exact h)
      hfxbd := by rw [hAD I.nl]; exact GDes.hfxbd I.nl
      R0 := M.R0, R1 := M.R1
      h15 := M.h15, h16 := M.h16, h17 := M.h17, h18 := M.h18, h19 := M.h19, hprov := M.hprov, hT := M.hT }
  mbIn := fun μ1 μ2 hm h => ⟨μ1, hm, h⟩

def bldRP2_R1bM {pB : ℕ} {doneIB : List Sr2lnkrtTuChATab} {Tb : ℕ} {g : Sr2lnkrtTuHv} {lam nl : ℕ → ℕ} {B : I.Loaded r μ' CLS nE nT} {H : I.Ok} {U : I.EdgeData μ' CLS nE nT}
    {Tl : Sr2lnkrtTuAsASMBldBTail D Ne'} {Dt : Sr2lnkrtTuAsASMBldBData} {hnc : 0 < nc} {hη : 0 < η}
    (S0 : BldBStart I r μ' CLS nE nT) (TF : BldBTailFacts I Tl r μ' CLS nE nT)
    (Des : Sr2lnkrtTuAsASMBldBDes L nc D Ne') (hAD : ∀ nl, A.sp nl = D.sp nl)
    (GDes : Sr2lnkrtTuAsASMBldGDes D Tl.Ds) (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz)
    (hQ : Dt.Q0d = bldG_Q0d I (bldH_canon I U (H.nPv_eq hnc hη.le) tm) sz) (hNe : Ne' ≤ I.N)
    (R : Sr2lnkrtTuAsASMBldRPHResM (g := g) (lam := lam) (nl := nl) (W := I.lim.word) (S := I.lim.space) (Zb := I.Zfront) (Ds := Tl.Ds) I.lim I.P I.dp pB I.PB I.RPGBnd I.B0 I.liveEnd (I.shape nE) I.RPGPh I.steps I.geo.Kc I.FR (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) I.PA I.EDG I.POOL I.numJ I.nP I.N nE CLS (I.split.nTag I.steps) (L.np - 1) U.tau Dt.Q0d I.hT (I.mem μ') I.scr sr2lnkrtTuAsWP3Dpv (I.fullQ nE) (I.fullU nE) doneIB Dt.done0 nT (sr2lnkrtTuAsWP1pIB I.hT) Dt.Tfr Tb Dt.Tib (bldBpl B H U Dt).CRa S L hk hL nc om η I.N I.es hnc hη.le I.numI I.w I.inst (bldH_pi I (H.nPv_eq hnc hη.le)) (bldH_F I (H.nPv_eq hnc hη.le)) (bldH_lst I U (H.nPv_eq hnc hη.le)) I.φ nE (I.split.nTag I.steps / I.split.nFam I.steps) (A.sp I.nl) Dt.Λ Dt.ks Dt.dg Dt.Dm) :
    Sr2lnkrtTuAsASMBldRPHTyM (g := g) (lam := lam) (nl := nl) (W := I.lim.word) (S := I.lim.space) (Zb := I.Zfront) (Ds := Tl.Ds) I.lim I.P I.dp pB I.PB I.RPGBnd I.B0 I.liveEnd (I.shape nE) I.RPGPh I.steps I.geo.Kc I.FR (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) I.PA I.EDG I.POOL I.numJ I.nP I.N nE CLS (I.split.nTag I.steps) (L.np - 1) U.tau Dt.Q0d I.hT (I.mem μ') I.scr sr2lnkrtTuAsWP3Dpv (I.fullQ nE) (I.fullU nE) doneIB Dt.done0 nT (sr2lnkrtTuAsWP1pIB I.hT) Dt.Tfr Tb Dt.Tib (bldBpl B H U Dt).CRa S L hk hL nc om η I.N I.es hnc hη.le I.numI I.w I.inst where
  fr := fun μ1 hm => by
    have f := R.fr μ1 hm
    have hpl := bldG_place H
    have hT : BldGQTie I Dt.Q0d := by rw [hQ]; exact bldG_Q0d_tie _ _ _
    exact {
      hE := rfl, hhas := fun τ hτ => (by have h := U.hhas τ (by rw [← U.nT_eq]; exact hτ); exact h),
      sp := A.sp I.nl, nl := I.nl,
      hnl := by have := Des.hnl I.nl; rw [← hAD I.nl] at this; exact this.symm,
      hlib := hpl.1, Bb := sr2lnkrtTuAsTP15BBody I.hT,
      hP := fun j hj => by
        rw [sr2lnkrtTuAsTP14_FBody_eq] at hj ⊢
        exact hpl.2 j hj,
      hnE := bldG_hnE H U S0.hnE0,
      hed := fun i hi => by
        have h1 := U.nT_eq
        obtain ⟨a, b, c, d⟩ := bldRM_hed' U (E := sr2lnkrtTuChAE I.B0 (I.shape nE)) (B0 := I.B0) (Es := I.liveEnd) (by unfold liveEnd; omega)
          (S0.hEge.trans S0.hlay.2.le) μ1 hm i hi
        refine ⟨a, b, c, ?_⟩
        change _ < I.label.nT
        omega,
      hW := by change sr2lnkrtTuXpV Dt.Q0d.cr (fun _ => 1) I.label.nT = _; rw [hT.cr]; rfl,
      hN := by change sr2lnkrtTuXpV Dt.Q0d.cn (fun _ => 1) I.label.nT = _; rw [hT.cn]; rfl,
      hJ := by change sr2lnkrtTuXpV Dt.Q0d.cj (fun _ => 1) I.label.nT = _; rw [hT.cj]; rfl,
      N := bldRPG_num H Tl hNe TF, hnW := rfl, hMK := rfl, Λ := Dt.Λ, ks := Dt.ks, dg := Dt.dg, Dm := Dt.Dm,
      hDs := fun i hi hl e h => GDes.hDs I.nl i hi (hl := hl) (e := e) (by rw [← hAD I.nl]; exact h),
      hfxbd := by rw [hAD I.nl]; exact GDes.hfxbd I.nl, hex := f.hex, C := f.C, R0 := f.R0, R1 := f.R1, h15 := f.h15, h16 := f.h16, h17 := f.h17, h18 := f.h18, h19 := f.h19, hprov := f.hprov, hT := f.hT,  }
  b := fun μ1 μ2 hm hp => by
    have b := R.b μ1 μ2 hm hp
    have hPA : 0 < I.PA := lt_of_le_of_lt (Nat.zero_le _) (H.nP_lt_PA hnc hη.le)
    have hT : BldGQTie I Dt.Q0d := by rw [hQ]; exact bldG_Q0d_tie _ _ _
    have c := sr2lnkrtTuAsASMBldH_cast (hk := hk) (hL := hL) (nc := nc) (om := om) (η := η) (N := I.N) (es := I.es) (H.nPv_eq hnc hη.le) I.φ I.inst (I.fam.pv I.π) (I.fam.frame I.φ) I.nP
    exact {
      π := bldH_pi I (H.nPv_eq hnc hη.le), F := bldH_F I (H.nPv_eq hnc hη.le), lst := bldH_lst I U (H.nPv_eq hnc hη.le), φ := I.φ, nE := nE,
      nI := I.split.nTag I.steps / I.split.nFam I.steps,
      hz := by rw [hT.cn]; exact bldH_shape I (H.nPv_eq hnc hη.le),
      hcrL := by rw [hT.cr]; exact c.1.symm,
      hcjL := by rw [hT.cj]; exact c.2.1.symm,
      hcnL := fun τ _ => by rw [hT.cn]; exact bldH_hcnL I (H.nPv_eq hnc hη.le) τ,
      hQx := fun qf _ => by rw [hQ]; rfl, hQk := fun qf _ => by rw [hQ]; rfl, hQb := fun qf _ => by rw [hQ]; rfl,
      hQl := fun qf _ => by rw [hQ]; rfl, hQ1 := fun qf _ => by rw [hQ]; rfl,
      hQw := fun qf _ τ _ ρ _ β _ k _ => by rw [hQ]; rfl, hQn := fun qf _ τ _ ρ _ β _ k _ => by rw [hQ]; rfl,
      hQmk := fun qf _ κ g => by rw [hQ]; rfl,
      hPV := rfl, hAO := by show 2 = I.PA / I.PA + 1; rw [Nat.div_self hPA], hnInv := rfl, hZb := rfl, ht := rfl, hKc := rfl, hnF := rfl,
      hdom := H.pre.dom, hsp := by have := bldRPG_top H; have e : I.RPGPh = I.PB + I.RPGBnd := rfl; omega, hsw := by have h := H.hword; rw [H.hlim]; exact le_trans (by exact_mod_cast Nat.le_add_right _ _) h, hN := b.hN, pR := b.pR, fpR := b.fpR, qR := b.qR, pV := b.pV, fpV := b.fpV, qV := b.qV, pZ := b.pZ, fpZ := b.fpZ, qZ := b.qZ, pJ := b.pJ, q1 := b.q1, q2 := b.q2, pO := b.pO, fpO := b.fpO, qO := b.qO, iDiv := b.iDiv, iPow := b.iPow, iLog := b.iLog, dg := b.dg, C := b.C, FTl := b.FTl, OTl := b.OTl, hFTn := b.hFTn, hOTn := b.hOTn, hFTg := b.hFTg, hOTg := b.hOTg, B := b.B, A := b.A, hPV1 := b.hPV1, lamx := b.lamx, T1 := b.T1, hLamT := b.hLamT, hT1Z := b.hT1Z, hexS := b.hexS, hLS := b.hLS, hLK := b.hLK, hmkTq := b.hmkTq, hpR := b.hpR, hfpR := b.hfpR, hqR := b.hqR, hpV := b.hpV, hfpV := b.hfpV, hqV := b.hqV, hdiv := b.hdiv, hpow := b.hpow, hlog := b.hlog, hDR := b.hDR, hDV := b.hDV, hpZ := b.hpZ, hfpZ := b.hfpZ, hqZ := b.hqZ, hDZ := b.hDZ, hpJ := b.hpJ, hq1 := b.hq1, hq2 := b.hq2, hDJ1 := b.hDJ1, hDJ2 := b.hDJ2, hnP := b.hnP, hpool0 := b.hpool0, hpO := b.hpO, hfpO := b.hfpO, hqO := b.hqO, hDO := b.hDO, hbody := b.hbody, hLμ := b.hLμ, hT := b.hT, Tf := b.Tf, hsub := b.hsub, hf := b.hf,  }

end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDRP2 b: pB-generic copies (`ModSr2LayNestedKindRamTuAsASMBldRP2b`)

Agent BLDRP2 (b). Generated by script from the listed decls with `Prefill.entry I.hT I.tsz` turned into the variable `pB`; see `ModSr2LayNestedKindRamTuAsASMBldRP2a` for the TABLE.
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

structure BldRP2RKRes (pB : ℕ) (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type where
  mu : ∀ μ1 : ℕ → ℤ, I.RPGMfr μ' μ1 → Sr2lnkrtTuAsASMBldRKMu (I.lim.word) (I.lim.space) (I.Zfront) (Tl.Ds) (I.lim) (I.P) (I.dp) pB (I.PB) (I.RPGBnd) (I.B0) (sr2lnkrtTuChAE (I.B0) ((I.shape nE))) ((I.shape nE)) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) ((I.split.nFam I.steps)) ((I.split.nBlk I.steps)) ((I.geo.PV I.steps)) (I.PA) (((I.numJ) / (I.nP)) + 1) 2 (I.PA) (I.EDG) (I.POOL) ((I.fullQ nE)).numR (I.numJ) (I.nP) (sr2lnkrtTuAsTP13Ex0 (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1))) (U.tau) (Dt.Q0d) (I.hT) μ1 (Dt.Tfr) (A.sp I.nl) (Dt.Λ) (Dt.ks) (Dt.dg) (Dt.Dm) (sr2lnkrtTuAsTP10_ChAE_le I.B0 (I.shape nE))

def bldRP2_RK_toRPK {pB : ℕ} {B : I.Loaded r μ' CLS nE nT} {H : I.Ok} {U : I.EdgeData μ' CLS nE nT}
    {Tl : Sr2lnkrtTuAsASMBldBTail D Ne'} {Dt : Sr2lnkrtTuAsASMBldBData} {hnc : 0 < nc} {hη : 0 < η}
    (S0 : BldBStart I r μ' CLS nE nT) (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz)
    (hQc : Dt.Q0d = bldG_Q0d I (bldH_canon I U (H.nPv_eq hnc hη.le) tm) sz)
    (R : BldRP2RKRes pB B H U Tl Dt hnc hη) : BldRP2KRes pB B H U Tl Dt hnc hη where
  mu := fun μ1 hm =>
    have hT : BldGQTie I Dt.Q0d := by rw [hQc]; exact bldG_Q0d_tie _ _ _
    have c := bldRK_cols H hnc hη nE
    have s := bldRK_sums H hnc hη nE Dt.Q0d hT
    have d := bldRK_dec H hnc hη U tm sz Dt.Q0d hQc
    (R.mu μ1 hm).toKMu d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2
      (fun j => by rw [hT.cr]; exact c.1 j) (fun j => by rw [hT.cn]; exact c.2.1 j) (fun j => by rw [hT.cj]; exact c.2.2 j)
      s.1 s.2.1 s.2.2 (by rw [hT.cr]; rfl) (by rw [hT.cn]; rfl) (bldRK_hdZ H S0 U) (bldRK_bb H hnc hη U tm sz Dt.Q0d hQc)

structure BldRP2RKRes2 (pB : ℕ) (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (S0 : BldBStart I r μ' CLS nE nT) (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type where
  mu : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), Sr2lnkrtTuAsASMBldRKMu2 (I.lim.word) (I.lim.space) (I.Zfront) (Tl.Ds) (I.lim) (I.P) (I.dp) pB (I.PB) (I.RPGBnd) (I.B0) (sr2lnkrtTuChAE (I.B0) ((I.shape nE))) ((I.shape nE)) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) ((I.split.nFam I.steps)) ((I.split.nBlk I.steps)) ((I.geo.PV I.steps)) (I.PA) (((I.numJ) / (I.nP)) + 1) 2 (I.PA) (I.EDG) (I.POOL) ((I.fullQ nE)).numR (I.numJ) (I.nP) (sr2lnkrtTuAsTP13Ex0 (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1))) (U.tau) (Dt.Q0d) (I.hT) μ1 (Dt.Tfr) (A.sp I.nl) (Dt.Λ) (Dt.ks) (Dt.dg) (Dt.Dm) (fun qf hv => bldRK_CD B H S0 U hnc hη μ1 hm qf hv rfl rfl rfl) (sr2lnkrtTuAsTP10_ChAE_le I.B0 (I.shape nE))

def bldRP2_RK_toRK {pB : ℕ} {B : I.Loaded r μ' CLS nE nT} {H : I.Ok} {S0 : BldBStart I r μ' CLS nE nT} {U : I.EdgeData μ' CLS nE nT}
    {Tl : Sr2lnkrtTuAsASMBldBTail D Ne'} {Dt : Sr2lnkrtTuAsASMBldBData} {hnc : 0 < nc} {hη : 0 < η}
    (R : BldRP2RKRes2 pB B H U S0 Tl Dt hnc hη) : BldRP2RKRes pB B H U Tl Dt hnc hη where
  mu := fun μ1 hm => (R.mu μ1 hm).toMu

structure BldRP2RKRes3 (pB : ℕ) (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (S0 : BldBStart I r μ' CLS nE nT) (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type where
  mu : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), Sr2lnkrtTuAsASMBldRKMu3 (I.lim.word) (I.lim.space) (I.Zfront) (Tl.Ds) (I.lim) (I.P) (I.dp) pB (I.PB) (I.RPGBnd) (I.B0) (sr2lnkrtTuChAE (I.B0) ((I.shape nE))) ((I.shape nE)) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) ((I.split.nFam I.steps)) ((I.split.nBlk I.steps)) ((I.geo.PV I.steps)) (I.PA) (((I.numJ) / (I.nP)) + 1) 2 (I.PA) (I.EDG) (I.POOL) ((I.fullQ nE)).numR (I.numJ) (I.nP) (sr2lnkrtTuAsTP13Ex0 (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1))) (U.tau) (Dt.Q0d) (I.hT) μ1 (Dt.Tfr) (A.sp I.nl) (Dt.Λ) (Dt.ks) (Dt.dg) (Dt.Dm) (sr2lnksEnt L (sr2lnkpN L nc) nc η I.N I.es) I.geo I.split (sr2lnkreFT L nc) (sr2lnkreFA L nc) (fun qf hv => bldRK_CD B H S0 U hnc hη μ1 hm qf hv rfl rfl rfl) (sr2lnkrtTuAsTP10_ChAE_le I.B0 (I.shape nE))

def bldRP2_RK_toRK2 {pB : ℕ} {B : I.Loaded r μ' CLS nE nT} {H : I.Ok} {S0 : BldBStart I r μ' CLS nE nT} {U : I.EdgeData μ' CLS nE nT}
    {Tl : Sr2lnkrtTuAsASMBldBTail D Ne'} {Dt : Sr2lnkrtTuAsASMBldBData} {hnc : 0 < nc} {hη : 0 < η}
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz)
    (hQc : Dt.Q0d = bldG_Q0d I (bldH_canon I U (H.nPv_eq hnc hη.le) tm) sz)
    (htmT : ∀ qf κ g, tm.mkT qf κ g = sr2lnktMk I.split I.steps κ g)
    (hG : Dt.Λ.G = (sr2lnkreΛ L).G) (hks : Dt.ks = I.geo.ks)
    (R : BldRP2RKRes3 pB B H U S0 Tl Dt hnc hη) : BldRP2RKRes2 pB B H U S0 Tl Dt hnc hη where
  mu := fun μ1 hm => (R.mu μ1 hm).toMu2
    (rk_hbA hk hL nc om η I.N I.es Dt.Λ hG I.steps I.geo.Kc Dt.ks rfl hks)
    (rk_hbT hk hL nc om η I.N I.es Dt.Λ hG I.steps I.geo.Kc Dt.ks rfl hks) rfl rfl
    (fun qf κ g => by rw [hQc]; exact htmT qf κ g) (fun qf κ g => by rw [hQc]; rfl)

structure BldRP2RKRes4 (pB : ℕ) (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (S0 : BldBStart I r μ' CLS nE nT) (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type where
  mu : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), Sr2lnkrtTuAsASMBldRKMu4 (I.lim.word) (I.lim.space) (I.Zfront) (Tl.Ds) (I.lim) (I.P) (I.dp) pB (I.PB) (I.RPGBnd) (I.B0) (sr2lnkrtTuChAE (I.B0) ((I.shape nE))) ((I.shape nE)) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) ((I.split.nFam I.steps)) ((I.split.nBlk I.steps)) ((I.geo.PV I.steps)) (I.PA) (((I.numJ) / (I.nP)) + 1) 2 (I.PA) (I.EDG) (I.POOL) ((I.fullQ nE)).numR (I.numJ) (I.nP) (sr2lnkrtTuAsTP13Ex0 (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1))) (U.tau) (Dt.Q0d) (I.hT) μ1 (Dt.Tfr) (A.sp I.nl) (Dt.Λ) (Dt.ks) (Dt.dg) (Dt.Dm) (sr2lnksEnt L (sr2lnkpN L nc) nc η I.N I.es) I.geo I.split (sr2lnkreFT L nc) (sr2lnkreFA L nc) (fun qf hv => bldRK_CD B H S0 U hnc hη μ1 hm qf hv rfl rfl rfl) (sr2lnkrtTuAsTP10_ChAE_le I.B0 (I.shape nE))

def bldRP2_RK_toRK3 {pB : ℕ} {B : I.Loaded r μ' CLS nE nT} {H : I.Ok} {S0 : BldBStart I r μ' CLS nE nT} {U : I.EdgeData μ' CLS nE nT}
    {Tl : Sr2lnkrtTuAsASMBldBTail D Ne'} {Dt : Sr2lnkrtTuAsASMBldBData} {hnc : 0 < nc} {hη : 0 < η}
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz)
    (hQc : Dt.Q0d = bldG_Q0d I (bldH_canon I U (H.nPv_eq hnc hη.le) tm) sz)
    (hG : Dt.Λ.G = (sr2lnkreΛ L).G) (hks : Dt.ks = I.geo.ks)
    (des : BldRKDes L nc Dt.Λ (A.sp I.nl).fx) (tt : BldRKTimes I Dt.Λ Dt.ks Dt.Q0d) (nu : BldRKNum I Dt.Λ Dt.ks)
    (R : BldRP2RKRes4 pB B H U S0 Tl Dt hnc hη) : BldRP2RKRes3 pB B H U S0 Tl Dt hnc hη where
  mu := fun μ1 hm =>
    (R.mu μ1 hm).toMu3
      (fun qf hv => bldRK_hcx (lim := I.lim) (PB := I.PB) (D := I.RPGBnd) (B0 := I.B0) (Sp := I.lim.space) (Zb := I.Zfront) (h := rkH I nE CLS) (Λ := Dt.Λ) (ks := Dt.ks) (Q := Dt.Q0d) H U hnc hη tm sz hQc ⟨rfl, rfl, hG, hks⟩ des _ U.nT_eq
        (fun qf hv i hi => (hv.1 i hi).1) (fun y hy => sr2lnkreFA_le (L := L) (nc := nc) hy) nu.hW nu.hWf nu.hW1
        (bldRK_hxPA H U hnc hη) qf hv tt.tX)
      (fun qf hv => bldRK_hck (lim := I.lim) (PB := I.PB) (D := I.RPGBnd) (B0 := I.B0) (Sp := I.lim.space) (Zb := I.Zfront) (h := rkH I nE CLS) (Λ := Dt.Λ) (ks := Dt.ks) (Q := Dt.Q0d) H U hnc hη tm sz hQc ⟨rfl, rfl, hG, hks⟩ des _ U.nT_eq
        (fun qf hv i hi => (hv.1 i hi).1) (fun y hy => sr2lnkreFA_le (L := L) (nc := nc) hy) nu.hW nu.hWf nu.hW1
        (bldRK_hxPA H U hnc hη) qf hv tt.tK)
      (fun qf hv => bldRK_hcb (lim := I.lim) (PB := I.PB) (D := I.RPGBnd) (B0 := I.B0) (Sp := I.lim.space) (Zb := I.Zfront) (h := rkH I nE CLS) (Λ := Dt.Λ) (ks := Dt.ks) (Q := Dt.Q0d) H U hnc hη tm sz hQc ⟨rfl, rfl, hG, hks⟩ des _ U.nT_eq
        (fun qf hv i hi => (hv.1 i hi).1) (fun y hy => sr2lnkreFA_le (L := L) (nc := nc) hy) nu.hW nu.hWf nu.hW1
        (bldRK_hxPA H U hnc hη) qf hv tt.tB)
      (fun qf hv => bldRK_hcl (lim := I.lim) (PB := I.PB) (D := I.RPGBnd) (B0 := I.B0) (Sp := I.lim.space) (Zb := I.Zfront) (h := rkH I nE CLS) (Λ := Dt.Λ) (ks := Dt.ks) (Q := Dt.Q0d) H U hnc hη tm sz hQc ⟨rfl, rfl, hG, hks⟩ des _ U.nT_eq
        (fun qf hv i hi => (hv.1 i hi).1) (fun y hy => sr2lnkreFA_le (L := L) (nc := nc) hy) nu.hW nu.hWf nu.hW1
        (bldRK_hxPA H U hnc hη) qf hv tt.tL)
      (fun qf hv => bldRK_hc1 (lim := I.lim) (PB := I.PB) (D := I.RPGBnd) (B0 := I.B0) (Sp := I.lim.space) (Zb := I.Zfront) (h := rkH I nE CLS) (Λ := Dt.Λ) (ks := Dt.ks) (Q := Dt.Q0d) H U hnc hη tm sz hQc ⟨rfl, rfl, hG, hks⟩ des _ U.nT_eq
        (fun qf hv i hi => (hv.1 i hi).1) (fun y hy => sr2lnkreFA_le (L := L) (nc := nc) hy) nu.hW nu.hWf nu.hW1
        (bldRK_hxPA H U hnc hη) qf hv tt.tK1)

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


/-! # BLDRQ c: `BldRKNum` (`hW hWf hW1`) from `H.front_word` + `Ok.frontAt` (`B4At`): 3 atoms -> 0

Prefix `bldRQ_` / `rq`. Agent BLDRQ, 2026-12-24. Backups `/tmp/asmBLDRQbak/`.

## TABLE (derived vs residual)
| item | status |
|---|---|
| `bldRQ_EdStM_le` : `EdStM (t G Kc 5) (t G Kc 2) Kc G t lA lT wm pA pT X <= 100 * M^3` from `t G Kc lA lT pA pT X <= M`, `2^wm <= M` | DERIVED (arithmetic) |
| `hW1 : 1 <= lim.word` | DERIVED (`front_word`, `Zfront >= 4*M^3 >= 4`, `M >= 2`) |
| `hW` (FT/FA) | DERIVED: `Ok.frontAt` (`B4At` at `wm := Wm`, `zt zKc zG zlA zlT z2wm zpA zpT`), `bldRQ_EdStM_le`, `front_word : space + 4000*Zfront <= word`, `Zfront = 4 * M^3` |
| `hWf` (FF/HY) | DERIVED from the SAME `B4At` except `(FF.bs ..).prod <= M` (`B4At` has `FT FV FA` only) |
| `hpF : ((sr2lnkreFF L nc).bs Λ steps Kc ks).prod <= N^TSK` | DERIVED (`bldRQ_hpF`: `sr2lnkrfd_pk_sz.hXF <= PkX <= N^B4E0 <= N^TSK`, `FF.bs` reads `Λ` only through `Λ.G`) |
RESULT: `bldRQ_num H hnc hη (hΛ : Λ = Λt) (hks : ks = geo.ks) : BldRKNum I Λ ks`, NO residual atoms (3 -> 0). Needs only `H` and the ties `Dt.Λ = Λt`, `Dt.ks = geo.ks`.
`BldRQNum` (1 field) -> `BldRKNum`: `bldRQ_num`.
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light

theorem bldRQ_EdStM_le {M t G Kc lA lT wm pA pT X : ℕ} (hM : 1 ≤ M) (ht : t ≤ M) (hG : G ≤ M) (hKc : Kc ≤ M)
    (hlA : lA ≤ M) (hlT : lT ≤ M) (hw : 2 ^ wm ≤ M) (hpA : pA ≤ M) (hpT : pT ≤ M) (hX : X ≤ M) :
    sr2lnkrtEdStM (t * G * Kc * 5) (t * G * Kc * 2) Kc G t lA lT wm pA pT X ≤ 100 * M ^ 3 := by
  have hw' : wm < 2 ^ wm := Nat.lt_two_pow_self
  have a : t * G * Kc ≤ M ^ 3 := by
    calc t * G * Kc ≤ M * M * M := Nat.mul_le_mul (Nat.mul_le_mul ht hG) hKc
      _ = M ^ 3 := by ring
  have b : t * G ≤ M ^ 3 := by
    calc t * G ≤ M * M := Nat.mul_le_mul ht hG
      _ ≤ M * M * M := Nat.le_mul_of_pos_right _ hM
      _ = M ^ 3 := by ring
  have c : M ≤ M ^ 3 := by
    calc M = M * 1 * 1 := by ring
      _ ≤ M * M * M := Nat.mul_le_mul (Nat.mul_le_mul le_rfl hM) hM
      _ = M ^ 3 := by ring
  unfold sr2lnkrtEdStM sr2lnkrexrB
  generalize M ^ 3 = Q at *
  generalize t * G * Kc = u at *
  generalize t * G = v at *
  generalize 2 ^ wm = w at *
  omega


namespace Sr2lnkrtTuAsASMCase
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A}

/-- The one residual numeric atom (now derived by `bldRQ_hpF`). -/
def BldRQNumF (I : Sr2lnkrtTuAsASMCase A) (Λ : Sr2lnkrexrL) (ks : ℕ → ℕ) : Prop :=
  ((sr2lnkreFF L nc).bs Λ I.steps I.geo.Kc ks).prod ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η

/-- The FF-radix product is `<= N^TSK`: `PkSz.hXF <= PkX <= N^B4E0 <= N^TSK` (as `TS_Wm_le`). -/
theorem bldRQ_hpF (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ}
    (hΛ : Λ = sr2lnkrtTuAsASMΛt L) (hks : ks = I.geo.ks) : BldRQNumF I Λ ks := by
  subst hΛ hks
  have hN := H.hNall.2.1
  have hbp : 0 < sr2lnkBp L nc := Nat.mul_pos hnc (Nat.mul_pos (sr2lnkM_pos L) (sr2lnkQ_pos L))
  have hN1 : 1 ≤ I.N := le_trans Nat.one_le_two_pow hN
  have hs := sr2lnkrfd_pk_sz hk hL nc om hnc hη.le H.hNall.2.1 H.pre (nPv := I.fam.nPv) rfl
  have hX : sr2lnkrfdPkX L nc η I.N ≤ I.N ^ sr2lnkrtTuAsB4E0 L nc η := by
    unfold sr2lnkrfdPkX sr2lnkrtTuAsB4E0; rw [← pow_mul]; exact Nat.pow_le_pow_right hN1 (by omega)
  have h1 : I.N ^ sr2lnkrtTuAsB4E0 L nc η ≤ I.N ^ (sr2lnkrtTuAsTSK L nc om η) :=
    Nat.pow_le_pow_right hN1 (by unfold sr2lnkrtTuAsTSK sr2lnkrtTuAsB4K; omega)
  have hG : (sr2lnkrtTuAsASMΛt L).G = (sr2lnkreΛ L).G := rfl
  have e : ((sr2lnkreFF L nc).bs (sr2lnkrtTuAsASMΛt L) I.steps I.geo.Kc I.geo.ks).prod =
      ((sr2lnkreFF L nc).bs (sr2lnkreΛ L) I.steps I.geo.Kc I.geo.ks).prod := by
    unfold Sr2lnkrexrF.bs; rw [hG]
  unfold BldRQNumF
  rw [e]
  exact hs.hXF.trans (hX.trans h1)

theorem bldRQ_num (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ}
    (hΛ : Λ = sr2lnkrtTuAsASMΛt L) (hks : ks = I.geo.ks) : BldRKNum I Λ ks := by
  have hf := bldRQ_hpF H hnc hη hΛ hks
  subst hΛ hks
  have B := H.frontAt (B0 := 0) (nE := 0) hnc hη (wm := sr2lnkreWm L nc) (wmV := 0) (wf := 0) (FTl := []) (OTl := [])
    (Nat.le_add_right _ _) (Nat.zero_le _) (Nat.zero_le _) (by simp) (by simp)
  have hM2 := bldRK_M2 H hnc (om := om) (η := η)
  have hfw := H.front_word
  have eF : (sr2lnkreFF L nc).wl.length = (sr2lnkreFT L nc).wl.length := by simp [sr2lnkreFF, sr2lnkreFT]
  have eH : (sr2lnkreHY L nc).length = (sr2lnkreFT L nc).wl.length := by simp [sr2lnkreHY, sr2lnkreFT]
  have hXPA : I.PA ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η := B.zPA
  have e1 := bldRQ_EdStM_le (M := I.N ^ sr2lnkrtTuAsTSK L nc om η) (t := I.steps) (G := (sr2lnkrtTuAsASMΛt L).G)
    (Kc := I.geo.Kc) (lA := (sr2lnkreFA L nc).wl.length) (lT := (sr2lnkreFT L nc).wl.length) (wm := sr2lnkreWm L nc)
    (pA := ((sr2lnkreFA L nc).bs (sr2lnkrtTuAsASMΛt L) I.steps I.geo.Kc I.geo.ks).prod)
    (pT := ((sr2lnkreFT L nc).bs (sr2lnkrtTuAsASMΛt L) I.steps I.geo.Kc I.geo.ks).prod) (X := I.PA)
    (by omega) B.zt B.zG B.zKc B.zlA B.zlT B.z2wm B.zpA B.zpT hXPA
  have e2 := bldRQ_EdStM_le (M := I.N ^ sr2lnkrtTuAsTSK L nc om η) (t := I.steps) (G := (sr2lnkrtTuAsASMΛt L).G)
    (Kc := I.geo.Kc) (lA := (sr2lnkreFA L nc).wl.length) (lT := (sr2lnkreFF L nc).wl.length) (wm := sr2lnkreWm L nc)
    (pA := ((sr2lnkreFA L nc).bs (sr2lnkrtTuAsASMΛt L) I.steps I.geo.Kc I.geo.ks).prod)
    (pT := ((sr2lnkreFF L nc).bs (sr2lnkrtTuAsASMΛt L) I.steps I.geo.Kc I.geo.ks).prod) (X := I.PA)
    (by omega) B.zt B.zG B.zKc B.zlA (by rw [eF]; exact B.zlT) B.z2wm B.zpA hf hXPA
  have hl : (sr2lnkreHY L nc).length ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η := by rw [eH]; exact B.zlT
  have hc : I.N ^ sr2lnkrtTuAsTSK L nc om η ≤ (I.N ^ sr2lnkrtTuAsTSK L nc om η) ^ 3 := by
    have h1 : 1 ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η := by omega
    calc I.N ^ sr2lnkrtTuAsTSK L nc om η = (I.N ^ sr2lnkrtTuAsTSK L nc om η) * 1 * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul le_rfl h1) h1
      _ = _ := by ring
  have hZ : I.Zfront = 4 * (I.N ^ sr2lnkrtTuAsTSK L nc om η) ^ 3 := rfl
  refine ⟨?_, ?_, ?_⟩
  · have : 16 * sr2lnkrtEdStM (I.steps * (sr2lnkrtTuAsASMΛt L).G * I.geo.Kc * 5) (I.steps * (sr2lnkrtTuAsASMΛt L).G * I.geo.Kc * 2) I.geo.Kc
        (sr2lnkrtTuAsASMΛt L).G I.steps (sr2lnkreFA L nc).wl.length (sr2lnkreFT L nc).wl.length (sr2lnkreWm L nc)
        ((sr2lnkreFA L nc).bs (sr2lnkrtTuAsASMΛt L) I.steps I.geo.Kc I.geo.ks).prod ((sr2lnkreFT L nc).bs (sr2lnkrtTuAsASMΛt L) I.steps I.geo.Kc I.geo.ks).prod I.PA
        ≤ I.lim.space + 4000 * I.Zfront := by
      generalize (I.N ^ sr2lnkrtTuAsTSK L nc om η) ^ 3 = Q at *
      omega
    exact le_trans (by exact_mod_cast this) hfw
  · have : 16 * (sr2lnkrtEdStM (I.steps * (sr2lnkrtTuAsASMΛt L).G * I.geo.Kc * 5) (I.steps * (sr2lnkrtTuAsASMΛt L).G * I.geo.Kc * 2) I.geo.Kc
        (sr2lnkrtTuAsASMΛt L).G I.steps (sr2lnkreFA L nc).wl.length (sr2lnkreFF L nc).wl.length (sr2lnkreWm L nc)
        ((sr2lnkreFA L nc).bs (sr2lnkrtTuAsASMΛt L) I.steps I.geo.Kc I.geo.ks).prod ((sr2lnkreFF L nc).bs (sr2lnkrtTuAsASMΛt L) I.steps I.geo.Kc I.geo.ks).prod I.PA
        + (sr2lnkreHY L nc).length) ≤ I.lim.space + 4000 * I.Zfront := by
      generalize (I.N ^ sr2lnkrtTuAsTSK L nc om η) ^ 3 = Q at *
      omega
    exact le_trans (by exact_mod_cast this) hfw
  · have : 1 ≤ I.lim.space + 4000 * I.Zfront := by
      generalize (I.N ^ sr2lnkrtTuAsTSK L nc om η) ^ 3 = Q at *
      omega
    exact le_trans (by exact_mod_cast this) hfw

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


/-! # BLDRQ d: `KDwe` (37 fields) shrunk: `vf jf a1f ov oj o1 hvfZ hjfZ ha1Z` and the three edge conjuncts of `hmem` DERIVED

Prefix `bldRQ_` / `rq`. Agent BLDRQ, 2026-12-24. Backups `/tmp/asmBLDRQbak/`.

## TABLE (derived vs residual) of the new `Sr2lnkrtTuAsASMBldRQDweR` (28 fields; `vf jf a1f` are PARAMETERS, canonical `rqVf rqJf rqA1`)
| field of `KDwe` | status |
|---|---|
| `vf jf a1f` | CHOICE: `vf i := lst[i/nW].1`, `jf i := lst[i/nW].2.1`, `a1f i := π (lst[i/nW].2.1)` (`rqVf rqJf rqA1`), the edge-table entries (`Sr2lcEdgesLoc`: cells `EDG+1+5e+{0,1}`; `POOL + j = π j`) |
| `hvfZ hjfZ ha1Z` | DERIVED: `Fin` bounds, `numR numJ nP <= M <= 4 M^3 = Zfront` (`Ok.frontAt`, `bldRK_arith`) |
| `ov oj o1` (`PtOk`) | DERIVED: edge cells `< PB`, `ChAE <= EDG <=` cell, `DWE + nE*nW <= ChAE`; pool cells `< TUP <= B0` |
| `hmem` conjuncts 1-3 (edge/pool cells under `Ext`) | DERIVED (`bldRK_ag`: cells `< PB` agree with `mem`; the cell equations from `U.i_hLst`, `B.i_hPoolIn`) |
| `hmem` conjunct 4 (`NxDwH`, the NL tables) = `hmem4` | RESIDUAL |
| `M N2 Tab Meta WF WO HY FV FA FT FF Λ mo nT' ks dg X wm Dm Wm Rm` | RESIDUAL (data / numerics) |
| `Pr hlP hX hcells hmem4 hval htie0` | RESIDUAL (`hlP`: TRUE for `Λt L` but `Λ` is a data field here; `hX : vf i <= X ∧ a1f i <= X`; `hval`, `htie0`: decoder/time ties) |
Count: `KDwe` 37 -> 28 (`vf jf a1f ov oj o1 hvfZ hjfZ ha1Z` removed, `hmem` -> `hmem4`).
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light

structure Sr2lnkrtTuAsASMBldRQDweR (W : ℤ) (S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D : ℕ) (z : Sr2lnkrtTuSz) (Ds : List Sr2lnkrexE) (ex : ℕ → ℕ) (lim : Limits) (Pg : Program) (d E : ℕ) (μ0 : ℕ → ℤ) (hb p : ℕ) (Q : Sr2lnkrtTuAsTLFDat) (tau : ℕ → ℕ) (qf : ℕ → ℕ) (vf jf a1f : ℕ → ℕ) : Type where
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
  hX : ∀ i < z.nE * z.nW, vf i ≤ X ∧ a1f i ≤ X
  hcells : ∀ x, Sr2lnkrtTuChADwCells P0 mo Λ.kOff Λ.G FR (nB * (nT' + nF)) x → sr2lnkrtTuXzO PB D x ∧ (x < B0 ∨ B0 + sr2lnkrtTuLayK ≤ x) ∧ (x < sr2lnkrtTuLayDWE B0 z ∨ sr2lnkrtTuLayDWE B0 z + z.nE * z.nW ≤ x)
  hmem4 : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuNxDwH lim.word lim.space PB D μ Tab Meta WF WO HY FV FA FT FF (sr2lnkrtTuChADwΛ Λ (3 + (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length + 5)) mo P0 t Kc FR nT' nF nB ks dg X wm M Dm Wm Rm
  hval : ∀ i < z.nE * z.nW, (Q.dweV qf) i = sr2lnkrtTuNxDwV Tab Meta WF WO HY FV FA FT FF (sr2lnkrtTuChADwΛ Λ (3 + (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length + 5)) t Kc ks dg nT' nF nB (vf i) (a1f i) (i % z.nW)
  htie0 : Q.tDw = ((sr2lnkrtTuChADwTD FV FA FT FF (sr2lnkrtTuChADwΛ Λ (3 + (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length + 5)) Tab Meta WF WO HY t Kc ks X wm Dm Rm nB + 2 * sr2lnkrexmLdT (z.nE * z.nW) z.nW + 2000))

structure BldRQDweFacts (PB D B0 E : ℕ) (μ0 : ℕ → ℤ) (Zb EDGE POOL : ℕ) (z : Sr2lnkrtTuSz) (vf jf a1f : ℕ → ℕ) : Prop where
  ov : ∀ i < z.nE * z.nW, Sr2lnkrtTuPtOk PB B0 sr2lnkrtTuLayK (sr2lnkrtTuLayDWE B0 z) (z.nE * z.nW) (EDGE + (i / z.nW * 5 + 1))
  oj : ∀ i < z.nE * z.nW, Sr2lnkrtTuPtOk PB B0 sr2lnkrtTuLayK (sr2lnkrtTuLayDWE B0 z) (z.nE * z.nW) (EDGE + (i / z.nW * 5 + 2))
  o1 : ∀ i < z.nE * z.nW, Sr2lnkrtTuPtOk PB B0 sr2lnkrtTuLayK (sr2lnkrtTuLayDWE B0 z) (z.nE * z.nW) (POOL + jf i)
  hvfZ : ∀ i < z.nE * z.nW, vf i ≤ Zb
  hjfZ : ∀ i < z.nE * z.nW, jf i ≤ Zb
  ha1Z : ∀ i < z.nE * z.nW, a1f i ≤ Zb
  hm3 : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → (∀ i < z.nE * z.nW, μ (EDGE + (i / z.nW * 5 + 1)) = vf i) ∧ (∀ i < z.nE * z.nW, μ (EDGE + (i / z.nW * 5 + 2)) = jf i) ∧ (∀ i < z.nE * z.nW, μ (POOL + jf i) = a1f i)


def Sr2lnkrtTuAsASMBldRQDweR.toK {W : ℤ} {S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D : ℕ} {z : Sr2lnkrtTuSz} {Ds : List Sr2lnkrexE} {ex : ℕ → ℕ} {lim : Limits} {Pg : Program} {d E : ℕ} {μ0 : ℕ → ℤ} {hb p : ℕ} {Q : Sr2lnkrtTuAsTLFDat} {tau : ℕ → ℕ} {qf : ℕ → ℕ} {vf jf a1f : ℕ → ℕ}
    (R : Sr2lnkrtTuAsASMBldRQDweR W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds ex lim Pg d E μ0 hb p Q tau qf vf jf a1f)
    (F : BldRQDweFacts PB D B0 E μ0 Zb EDGE POOL z vf jf a1f) :
    Sr2lnkrtTuAsASMBldKDwe W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds ex lim Pg d E μ0 hb p Q tau qf where
  M := R.M
  N2 := R.N2
  Tab := R.Tab
  Meta := R.Meta
  WF := R.WF
  WO := R.WO
  HY := R.HY
  FV := R.FV
  FA := R.FA
  FT := R.FT
  FF := R.FF
  Λ := R.Λ
  mo := R.mo
  nT' := R.nT'
  ks := R.ks
  dg := R.dg
  X := R.X
  wm := R.wm
  Dm := R.Dm
  Wm := R.Wm
  Rm := R.Rm
  Pr := R.Pr
  hlP := R.hlP
  hX := R.hX
  hcells := R.hcells
  hval := R.hval
  htie0 := R.htie0
  vf := vf
  jf := jf
  a1f := a1f
  ov := F.ov
  oj := F.oj
  o1 := F.o1
  hvfZ := F.hvfZ
  hjfZ := F.hjfZ
  ha1Z := F.ha1Z
  hmem := fun μ hx => ⟨(F.hm3 μ hx).1, (F.hm3 μ hx).2.1, (F.hm3 μ hx).2.2, R.hmem4 μ hx⟩

namespace Sr2lnkrtTuAsASMCase
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}

def rqVf (U : I.EdgeData μ' CLS nE nT) (e : ℕ) : ℕ := ((U.lst[e]?).map fun x => x.1.val).getD 0
def rqJf (U : I.EdgeData μ' CLS nE nT) (e : ℕ) : ℕ := ((U.lst[e]?).map fun x => x.2.1.val).getD 0
def rqA1 (U : I.EdgeData μ' CLS nE nT) (e : ℕ) : ℕ := ((U.lst[e]?).map fun x => (I.π x.2.1).val).getD 0

theorem rqVf_eq (U : I.EdgeData μ' CLS nE nT) {e : ℕ} (he : e < U.lst.length) : rqVf U e = (U.lst[e]).1.val := by
  simp [rqVf, List.getElem?_eq_getElem he]
theorem rqJf_eq (U : I.EdgeData μ' CLS nE nT) {e : ℕ} (he : e < U.lst.length) : rqJf U e = (U.lst[e]).2.1.val := by
  simp [rqJf, List.getElem?_eq_getElem he]
theorem rqA1_eq (U : I.EdgeData μ' CLS nE nT) {e : ℕ} (he : e < U.lst.length) : rqA1 U e = (I.π (U.lst[e]).2.1).val := by
  simp [rqA1, List.getElem?_eq_getElem he]

theorem bldRQ_dweFacts (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (S0 : BldBStart I r μ' CLS nE nT)
    (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η) (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1) :
    BldRQDweFacts I.PB I.RPGBnd I.B0 (sr2lnkrtTuChAE I.B0 (I.shape nE)) μ1 I.Zfront I.EDG I.POOL (I.shape nE)
      (fun i => rqVf U (i / (I.shape nE).nW)) (fun i => rqJf U (i / (I.shape nE).nW)) (fun i => rqA1 U (i / (I.shape nE).nW)) := by
  have hEPB := B.i_hEDGPB
  have hTE := B.hTE
  have hE : sr2lnkrtTuChAE I.B0 (I.shape nE) ≤ I.EDG := S0.hEge.trans (S0.hlay.2.le)
  have hB0 : I.TUP ≤ I.B0 := by unfold B0; omega
  have F := H.frontAt (nE := nE) (B0 := I.B0) (FTl := []) (OTl := []) hnc hη
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  have hA := bldRK_arith (bldRK_M2 (I := I) (om := om) H hnc (η := η))
  have hPA := (H.nP_lt_PA hnc hη.le)
  have hPv : I.PA ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η := F.znPv
  have hnE : (I.shape nE).nE = nE := rfl
  have hlay : sr2lnkrtTuLayDWE I.B0 (I.shape nE) + (I.shape nE).nE * (I.shape nE).nW ≤ sr2lnkrtTuChAE I.B0 (I.shape nE) ∧
      I.B0 + sr2lnkrtTuLayK ≤ sr2lnkrtTuChAE I.B0 (I.shape nE) ∧ I.B0 ≤ sr2lnkrtTuLayDWE I.B0 (I.shape nE) := by
    have := (bldRM_lay I.B0 (I.shape nE)).2.2.2
    refine ⟨?_, this, ?_⟩
    · simp only [sr2lnkrtTuChAE, sr2lnkrtTuChAONES, sr2lnkrtTuChACJ, sr2lnkrtTuChACN, sr2lnkrtTuChACR,
        sr2lnkrtTuChAID, sr2lnkrtTuLayEnd, sr2lnkrtTuLayJOF, sr2lnkrtTuLayINV, sr2lnkrtTuLayVOF,
        sr2lnkrtTuLayRCL, sr2lnkrtTuLayMKX, sr2lnkrtTuLayMKT, sr2lnkrtTuLayNB, sr2lnkrtTuLayWB, sr2lnkrtTuLayDWE,
        sr2lnkrtTuLayCk1, sr2lnkrtTuLayCd, sr2lnkrtTuLayCl, sr2lnkrtTuLayCb, sr2lnkrtTuLayCk, sr2lnkrtTuLayCx,
        sr2lnkrtTuLayREP, sr2lnkrtTuLayOJ, sr2lnkrtTuLayON, sr2lnkrtTuLayOW, sr2lnkrtTuLayH, sr2lnkrtTuLayK]
      generalize (I.shape nE).nE * (I.shape nE).nW = a
      generalize (I.shape nE).nW * (I.shape nE).totW = b
      generalize (I.shape nE).nW * (I.shape nE).totN = c
      generalize (I.shape nE).nI * (I.shape nE).totW = d
      omega
    · simp only [sr2lnkrtTuLayDWE, sr2lnkrtTuLayCk1, sr2lnkrtTuLayCd, sr2lnkrtTuLayCl, sr2lnkrtTuLayCb, sr2lnkrtTuLayCk, sr2lnkrtTuLayCx,
        sr2lnkrtTuLayREP, sr2lnkrtTuLayOJ, sr2lnkrtTuLayON, sr2lnkrtTuLayOW, sr2lnkrtTuLayH, sr2lnkrtTuLayK]
      omega
  -- per-edge facts
  have hed : ∀ i < (I.shape nE).nE * (I.shape nE).nW, i / (I.shape nE).nW < U.lst.length := by
    intro i hi
    rw [U.hlen]
    exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hi)
  have hcell : ∀ e (he : e < U.lst.length), ∀ k, k ≤ 3 → I.EDG + 1 + 5 * e + k < I.PB := by
    intro e he k hk
    have := (sr2lnkrtTuAsASMT5_cell_lt U.i_Loc U.i_hLst e he).trans_le U.i_hEND
    omega
  have hpool : ∀ e (he : e < U.lst.length), I.POOL + (U.lst[e]).2.1.val < I.TUP := by
    intro e he
    have := H.pre.pool_below
    have := (U.lst[e]).2.1.isLt
    omega
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun μ hx => ?_⟩
  · have he := hed i hi
    have := hcell _ he 0 (by omega)
    refine ⟨by omega, Or.inr (by omega), Or.inr (by omega)⟩
  · have he := hed i hi
    have := hcell _ he 1 (by omega)
    refine ⟨by omega, Or.inr (by omega), Or.inr (by omega)⟩
  · have he := hed i hi
    have := hpool _ he
    rw [rqJf_eq U he]
    refine ⟨by omega, Or.inl (by omega), Or.inl (by omega)⟩
  · have he := hed i hi
    show rqVf U _ ≤ _
    rw [rqVf_eq U he]
    have := (U.lst[i / (I.shape nE).nW]).1.isLt
    have hR : I.numR ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η := F.znR
    unfold Zfront
    generalize I.N ^ sr2lnkrtTuAsTSK L nc om η = M at *
    omega
  · have he := hed i hi
    show rqJf U _ ≤ _
    rw [rqJf_eq U he]
    have := (U.lst[i / (I.shape nE).nW]).2.1.isLt
    have hJ := F.znJ
    unfold Zfront
    generalize I.N ^ sr2lnkrtTuAsTSK L nc om η = M at *
    omega
  · have he := hed i hi
    show rqA1 U _ ≤ _
    rw [rqA1_eq U he]
    have := (I.π (U.lst[i / (I.shape nE).nW]).2.1).isLt
    unfold Zfront
    generalize I.N ^ sr2lnkrtTuAsTSK L nc om η = M at *
    omega
  · have key : ∀ x, x < I.PB → (x < I.B0 ∨ sr2lnkrtTuChAE I.B0 (I.shape nE) ≤ x) → μ x = I.mem μ' x := by
      intro x h1 h2
      rw [hx x (Or.inl h1) h2]
      exact bldRK_ag hm x h1
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · have he := hed i hi
      have hc := hcell _ he 0 (by omega)
      have e : I.EDG + (i / (I.shape nE).nW * 5 + 1) = I.EDG + 1 + 5 * (i / (I.shape nE).nW) := by omega
      show μ (I.EDG + _) = ((rqVf U _ : ℕ) : ℤ)
      rw [e, key _ (by omega) (Or.inr (by omega)), rqVf_eq U he]
      have := (U.i_hLst.2.2.2 _ he).1
      rw [this]
    · have he := hed i hi
      have hc := hcell _ he 1 (by omega)
      have e : I.EDG + (i / (I.shape nE).nW * 5 + 2) = I.EDG + 1 + 5 * (i / (I.shape nE).nW) + 1 := by omega
      show μ (I.EDG + _) = ((rqJf U _ : ℕ) : ℤ)
      rw [e, key _ (by omega) (Or.inr (by omega)), rqJf_eq U he]
      have := (U.i_hLst.2.2.2 _ he).2.1
      rw [this]
    · have he := hed i hi
      have hp := hpool _ he
      show μ (I.POOL + rqJf U _) = ((rqA1 U _ : ℕ) : ℤ)
      rw [rqJf_eq U he, key _ (by omega) (Or.inl (by omega)), rqA1_eq U he]
      have := B.i_hPoolIn H (U.lst[i / (I.shape nE).nW]).2.1
      rw [this]

end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-! # BLDRQ e: end-to-end composition `BldRQFin (= BldRQRes7) -> BldRPKRes`

Prefix `bldRQ_`. Agent BLDRQ. Backups `/tmp/asmBLDRQbak/`.

## TABLE (derived vs residual) of `BldRQFin`
| part | status |
|---|---|
| `hb : BldRQHb` (R0 and R1 `hbR hbN hbJ`: `Rc`, label ties `hcr hcn hcj`, time ties `htR htN htJ`, counts/numerics) | RESIDUAL (BldRQb) |
| `mu.k15 : BldRQDweR` (28 fields: data `M N2 Tab .. Rm`, `Pr hlP hX hcells hmem4 hval htie0`) | RESIDUAL (BldRQd); `vf jf a1f ov oj o1 hvf/jf/a1Z`, edge `hmem` DERIVED |
| `mu.k16 k17` (`BldRKWbR`/`NbR`, 45/51) | RESIDUAL |
| `mu.k18 k19` (`BldRKMkxR`/`MktR`, 22/20) | RESIDUAL |
| R1/R0 `hcx..hc1`, `CD`, `hrcZ..`, `bb`, `hoff`, `hdZ`, `hxZ..` | DERIVED (BldRK, BldRQa) |
| `BldRKNum` | DERIVED (`bldRQ_num`) |
EXTRA INPUTS of `bldRQ_toRPK`: `hQc`, `hΛ hksT hdgT hDm hks`, `htmT`, design `des : BldRKDes`, times `tt : BldRKTimes` (only R `tX..tB`).
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light

structure Sr2lnkrtTuAsASMBldRQMu7 (W : ℤ) (S : ℕ) (Zb : ℕ) (Ds : List Sr2lnkrexE) (lim : Limits) (P : Program) (d : ℕ) (pB : ℕ) (PB : ℕ) (D : ℕ) (B0 : ℕ) (E : ℕ) (z : Sr2lnkrtTuSz) (P0 : ℕ) (t : ℕ) (Kc : ℕ) (FR : ℕ) (nF : ℕ) (nB : ℕ) (PV : ℕ) (PA : ℕ) (SL : ℕ) (AO : ℕ) (nPv : ℕ) (EDGE : ℕ) (POOL : ℕ) (numR : ℕ) (numJ : ℕ) (nP : ℕ) (ex : ℕ → ℕ) (tau : ℕ → ℕ) (Q : Sr2lnkrtTuAsTLFDat) (hb : ℕ) (μ0 : ℕ → ℤ) (Tfr : ℕ) (sp : Sr2lnkrtTuAsHSpec) (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ)
    (ent : List IncFactor × ℕ) (Γ : Sr2lnklGeo ent) (Y : Sr2lnkdSplit Γ) (FTa FAa : Sr2lnkrexrF)
    (CD : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Sr2lnkrtTuAsTLFColD PB B0 E μ0 (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) Zb z.nT z.nE qf)
    (hE0 : sr2lnkrtTuChAE B0 (sr2lnkrtTuAsTP10z0 z) ≤ E) (vf jf a1f : ℕ → ℕ) : Type where
  k15 : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Sr2lnkrtTuAsASMBldRQDweR W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds ex lim P (d + 1) E μ0 hb (hb + 4 + 3 * 14) Q tau qf vf jf a1f
  k16 : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Sr2lnkrtTuAsASMBldRKWbR W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds ex lim P (d + 1) E μ0 hb (hb + 4 + 3 * 15) Q tau qf Λ ks dg Dm
  k17 : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Sr2lnkrtTuAsASMBldRKNbR W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds ex lim P (d + 1) E μ0 hb (hb + 4 + 3 * 16) Q tau qf Λ ks dg Dm
  k18 : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Sr2lnkrtTuAsASMBldRKMkxR W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds ex lim P (d + 1) E μ0 hb (hb + 4 + 3 * 17) Q tau qf Λ ks dg Dm ent Γ Y
  k19 : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Sr2lnkrtTuAsASMBldRKMktR W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds ex lim P (d + 1) E μ0 hb (hb + 4 + 3 * 18) Q tau qf Λ ks dg Dm ent Γ Y FTa FAa

namespace Sr2lnkrtTuAsASMCase
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}
  {D : Sr2lnkrtTuAsASMDesign} {Ne' : ℕ}

structure BldRQRes7 (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (S0 : BldBStart I r μ' CLS nE nT) (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type where
  hb : BldRQHb I.lim (A.sp I.nl) (rkH I nE CLS) (I.shape nE) U.tau Dt.Q0d Dt.Λ Dt.ks Dt.dg Dt.Dm
  mu : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), Sr2lnkrtTuAsASMBldRQMu7 (I.lim.word) (I.lim.space) (I.Zfront) (Tl.Ds) (I.lim) (I.P) (I.dp) ((Sr2lnkrtTuAsPrefill.entry I.hT I.tsz)) (I.PB) (I.RPGBnd) (I.B0) (sr2lnkrtTuChAE (I.B0) ((I.shape nE))) ((I.shape nE)) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) ((I.split.nFam I.steps)) ((I.split.nBlk I.steps)) ((I.geo.PV I.steps)) (I.PA) (((I.numJ) / (I.nP)) + 1) 2 (I.PA) (I.EDG) (I.POOL) ((I.fullQ nE)).numR (I.numJ) (I.nP) (sr2lnkrtTuAsTP13Ex0 (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1))) (U.tau) (Dt.Q0d) (I.hT) μ1 (Dt.Tfr) (A.sp I.nl) (Dt.Λ) (Dt.ks) (Dt.dg) (Dt.Dm) (sr2lnksEnt L (sr2lnkpN L nc) nc η I.N I.es) I.geo I.split (sr2lnkreFT L nc) (sr2lnkreFA L nc) (fun qf hv => bldRK_CD B H S0 U hnc hη μ1 hm qf hv rfl rfl rfl) (sr2lnkrtTuAsTP10_ChAE_le I.B0 (I.shape nE)) (fun i => rqVf U (i / (I.shape nE).nW)) (fun i => rqJf U (i / (I.shape nE).nW)) (fun i => rqA1 U (i / (I.shape nE).nW))



end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDRP2 c: pB-generic copies (`ModSr2LayNestedKindRamTuAsASMBldRP2c`)

Agent BLDRP2 (c). Generated by script from the listed decls with `Prefill.entry I.hT I.tsz` turned into the variable `pB`; see `ModSr2LayNestedKindRamTuAsASMBldRP2a` for the TABLE.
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

structure BldRP2QRes5 (pB : ℕ) (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (S0 : BldBStart I r μ' CLS nE nT) (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type where
  mu : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), Sr2lnkrtTuAsASMBldRQMu5 (I.lim.word) (I.lim.space) (I.Zfront) (Tl.Ds) (I.lim) (I.P) (I.dp) pB (I.PB) (I.RPGBnd) (I.B0) (sr2lnkrtTuChAE (I.B0) ((I.shape nE))) ((I.shape nE)) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) ((I.split.nFam I.steps)) ((I.split.nBlk I.steps)) ((I.geo.PV I.steps)) (I.PA) (((I.numJ) / (I.nP)) + 1) 2 (I.PA) (I.EDG) (I.POOL) ((I.fullQ nE)).numR (I.numJ) (I.nP) (sr2lnkrtTuAsTP13Ex0 (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1))) (U.tau) (Dt.Q0d) (I.hT) μ1 (Dt.Tfr) (A.sp I.nl) (Dt.Λ) (Dt.ks) (Dt.dg) (Dt.Dm) (sr2lnksEnt L (sr2lnkpN L nc) nc η I.N I.es) I.geo I.split (sr2lnkreFT L nc) (sr2lnkreFA L nc) (fun qf hv => bldRK_CD B H S0 U hnc hη μ1 hm qf hv rfl rfl rfl) (sr2lnkrtTuAsTP10_ChAE_le I.B0 (I.shape nE))

def bldRP2_RQ_toRK4 {pB : ℕ} {B : I.Loaded r μ' CLS nE nT} {H : I.Ok} {S0 : BldBStart I r μ' CLS nE nT} {U : I.EdgeData μ' CLS nE nT}
    {Tl : Sr2lnkrtTuAsASMBldBTail D Ne'} {Dt : Sr2lnkrtTuAsASMBldBData} {hnc : 0 < nc} {hη : 0 < η}
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz)
    (hQc : Dt.Q0d = bldG_Q0d I (bldH_canon I U (H.nPv_eq hnc hη.le) tm) sz)
    (hG : Dt.Λ.G = (sr2lnkreΛ L).G) (hks : Dt.ks = I.geo.ks)
    (des : BldRKDes L nc Dt.Λ (A.sp I.nl).fx) (tt : BldRKTimes I Dt.Λ Dt.ks Dt.Q0d) (nu : BldRKNum I Dt.Λ Dt.ks)
    (R : BldRP2QRes5 pB B H U S0 Tl Dt hnc hη) : BldRP2RKRes4 pB B H U S0 Tl Dt hnc hη where
  mu := fun μ1 hm =>
    { R1 := (R.mu μ1 hm).R1
      R0 := {
        hcx :=
      (fun qf hv => bldRK_hcx (lim := I.lim) (PB := I.PB) (D := I.RPGBnd) (B0 := I.B0) (Sp := I.lim.space) (Zb := I.Zfront) (h := rkH0 I nE CLS) (Λ := Dt.Λ) (ks := Dt.ks) (Q := Dt.Q0d) H U hnc hη tm sz hQc ⟨rfl, rfl, hG, hks⟩ des _ U.nT_eq
        (fun qf hv i hi => (hv.1 i hi).1) (fun y hy => sr2lnkreFA_le (L := L) (nc := nc) hy) nu.hW nu.hWf nu.hW1
        (bldRK_hxPA H U hnc hη) qf hv tt.tX)
        hck :=
      (fun qf hv => bldRK_hck (lim := I.lim) (PB := I.PB) (D := I.RPGBnd) (B0 := I.B0) (Sp := I.lim.space) (Zb := I.Zfront) (h := rkH0 I nE CLS) (Λ := Dt.Λ) (ks := Dt.ks) (Q := Dt.Q0d) H U hnc hη tm sz hQc ⟨rfl, rfl, hG, hks⟩ des _ U.nT_eq
        (fun qf hv i hi => (hv.1 i hi).1) (fun y hy => sr2lnkreFA_le (L := L) (nc := nc) hy) nu.hW nu.hWf nu.hW1
        (bldRK_hxPA H U hnc hη) qf hv tt.tK)
        hcb :=
      (fun qf hv => bldRK_hcb (lim := I.lim) (PB := I.PB) (D := I.RPGBnd) (B0 := I.B0) (Sp := I.lim.space) (Zb := I.Zfront) (h := rkH0 I nE CLS) (Λ := Dt.Λ) (ks := Dt.ks) (Q := Dt.Q0d) H U hnc hη tm sz hQc ⟨rfl, rfl, hG, hks⟩ des _ U.nT_eq
        (fun qf hv i hi => (hv.1 i hi).1) (fun y hy => sr2lnkreFA_le (L := L) (nc := nc) hy) nu.hW nu.hWf nu.hW1
        (bldRK_hxPA H U hnc hη) qf hv tt.tB)
        hcl :=
      (fun qf hv => bldRK_hcl (lim := I.lim) (PB := I.PB) (D := I.RPGBnd) (B0 := I.B0) (Sp := I.lim.space) (Zb := I.Zfront) (h := rkH0 I nE CLS) (Λ := Dt.Λ) (ks := Dt.ks) (Q := Dt.Q0d) H U hnc hη tm sz hQc ⟨rfl, rfl, hG, hks⟩ des _ U.nT_eq
        (fun qf hv i hi => (hv.1 i hi).1) (fun y hy => sr2lnkreFA_le (L := L) (nc := nc) hy) nu.hW nu.hWf nu.hW1
        (bldRK_hxPA H U hnc hη) qf hv tt.tL)
        hc1 :=
      (fun qf hv => bldRK_hc1 (lim := I.lim) (PB := I.PB) (D := I.RPGBnd) (B0 := I.B0) (Sp := I.lim.space) (Zb := I.Zfront) (h := rkH0 I nE CLS) (Λ := Dt.Λ) (ks := Dt.ks) (Q := Dt.Q0d) H U hnc hη tm sz hQc ⟨rfl, rfl, hG, hks⟩ des _ U.nT_eq
        (fun qf hv i hi => (hv.1 i hi).1) (fun y hy => sr2lnkreFA_le (L := L) (nc := nc) hy) nu.hW nu.hWf nu.hW1
        (bldRK_hxPA H U hnc hη) qf hv tt.tK1)
        hbR := (R.mu μ1 hm).R0.hbR
        hbN := (R.mu μ1 hm).R0.hbN
        hbJ := (R.mu μ1 hm).R0.hbJ }
      k15 := (R.mu μ1 hm).k15
      k16 := (R.mu μ1 hm).k16
      k17 := (R.mu μ1 hm).k17
      k18 := (R.mu μ1 hm).k18
      k19 := (R.mu μ1 hm).k19 }

structure BldRP2QRes6 (pB : ℕ) (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (S0 : BldBStart I r μ' CLS nE nT) (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type where
  hb : BldRQHb I.lim (A.sp I.nl) (rkH I nE CLS) (I.shape nE) U.tau Dt.Q0d Dt.Λ Dt.ks Dt.dg Dt.Dm
  mu : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), Sr2lnkrtTuAsASMBldRQMu6 (I.lim.word) (I.lim.space) (I.Zfront) (Tl.Ds) (I.lim) (I.P) (I.dp) pB (I.PB) (I.RPGBnd) (I.B0) (sr2lnkrtTuChAE (I.B0) ((I.shape nE))) ((I.shape nE)) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) ((I.split.nFam I.steps)) ((I.split.nBlk I.steps)) ((I.geo.PV I.steps)) (I.PA) (((I.numJ) / (I.nP)) + 1) 2 (I.PA) (I.EDG) (I.POOL) ((I.fullQ nE)).numR (I.numJ) (I.nP) (sr2lnkrtTuAsTP13Ex0 (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1))) (U.tau) (Dt.Q0d) (I.hT) μ1 (Dt.Tfr) (A.sp I.nl) (Dt.Λ) (Dt.ks) (Dt.dg) (Dt.Dm) (sr2lnksEnt L (sr2lnkpN L nc) nc η I.N I.es) I.geo I.split (sr2lnkreFT L nc) (sr2lnkreFA L nc) (fun qf hv => bldRK_CD B H S0 U hnc hη μ1 hm qf hv rfl rfl rfl) (sr2lnkrtTuAsTP10_ChAE_le I.B0 (I.shape nE))

def bldRP2_RQ_toRQ5 {pB : ℕ} {B : I.Loaded r μ' CLS nE nT} {H : I.Ok} {S0 : BldBStart I r μ' CLS nE nT} {U : I.EdgeData μ' CLS nE nT}
    {Tl : Sr2lnkrtTuAsASMBldBTail D Ne'} {Dt : Sr2lnkrtTuAsASMBldBData} {hnc : 0 < nc} {hη : 0 < η}
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz)
    (hQc : Dt.Q0d = bldG_Q0d I (bldH_canon I U (H.nPv_eq hnc hη.le) tm) sz)
    (hΛ : Dt.Λ = sr2lnkrtTuAsASMΛt L)
    (hksT : ∀ g < L.nb, (Dt.ks g : ℤ) = (sr2lnkraPar L nc η 0 [] I.N I.es).getD (sr2lnkrmM L.nb + 32 + g) 0)
    (hdgT : ∀ i < I.split.nBlk I.steps * (I.split.nTag I.steps + I.split.nFam I.steps), Dt.dg i = (sr2lcDigits I.φ).getD i 0)
    (hDm : ∀ i < I.split.nBlk I.steps * (I.split.nTag I.steps + I.split.nFam I.steps), Dt.dg i ≤ Dt.Dm)
    (nu : BldRKNum I Dt.Λ Dt.ks)
    (R : BldRP2QRes6 pB B H U S0 Tl Dt hnc hη) : BldRP2QRes5 pB B H U S0 Tl Dt hnc hη where
  mu := fun μ1 hm =>
    let K := R.hb
    let K0 := bldRQ_hb0 K
    let hbv := bldRK_bb H hnc hη U tm sz Dt.Q0d hQc
    let hW1 := nu.hW1
    let C1 := sr2lnkrtTuAsGX_ctx_ex (bldRPG_C H S0 Dt hΛ hksT μ1 hm (h := sr2lnkrtTuLayHv I.B0 (I.shape nE) I.RPGPh I.steps I.geo.Kc I.FR (I.split.nFam I.steps) (I.split.nBlk I.steps)
        (I.geo.PV I.steps) I.PA (I.numJ / I.nP + 1) 2 I.PA I.EDG I.POOL (I.fullQ nE).numR) rfl
        (bldRM_CA B H Dt hΛ hksT hdgT hDm μ1 hm nE))
      (sr2lnkrtTuAsTP13Ex0 (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1)))
    let lay0 := bldRM_lay I.B0 (sr2lnkrtTuAsTP10z0 (I.shape nE))
    let C0 := sr2lnkrtTuAsTP10_ctx (sr2lnkrtTuAsTP13Ex0 (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1)))
      (sr2lnkrtTuAsTP10_ChAE_le I.B0 (I.shape nE)) (by have := lay0.2.2.2; omega) C1
    { R1 := ⟨ bldRM_hbR (sp := A.sp I.nl) (K.Rc) C1 (hEE := le_rfl) hbv hW1 K.des.cr K.hnR K.hPV K.hcr K.htR K.hCbR K.hX K.hP1 K.hY K.hW K.hNW K.hNx K.hnWW K.hWnW,
         bldRM_hbN (sp := A.sp I.nl) (K.Rc) C1 (hEE := le_rfl) hbv hW1 K.des.cn K.hcn K.htN K.hCbN K.hWN K.hNW K.hNx K.hnWW K.hWnW,
         bldRM_hbJ (sp := A.sp I.nl) (K.Rc) C1 (hEE := le_rfl) hbv hW1 K.des.cj K.hSL K.hAO K.hcj K.htJ K.hCbJ K.hWJ K.hNW K.hNx K.hnWW K.hWnW⟩
      R0 := ⟨ bldRM_hbR (sp := A.sp I.nl) (K0.Rc) C0 (hEE := le_rfl) hbv hW1 K0.des.cr K0.hnR K0.hPV K0.hcr K0.htR K0.hCbR K0.hX K0.hP1 K0.hY K0.hW K0.hNW K0.hNx K0.hnWW K0.hWnW,
         bldRM_hbN (sp := A.sp I.nl) (K0.Rc) C0 (hEE := le_rfl) hbv hW1 K0.des.cn K0.hcn K0.htN K0.hCbN K0.hWN K0.hNW K0.hNx K0.hnWW K0.hWnW,
         bldRM_hbJ (sp := A.sp I.nl) (K0.Rc) C0 (hEE := le_rfl) hbv hW1 K0.des.cj K0.hSL K0.hAO K0.hcj K0.htJ K0.hCbJ K0.hWJ K0.hNW K0.hNx K0.hnWW K0.hWnW⟩
      k15 := (R.mu μ1 hm).k15
      k16 := (R.mu μ1 hm).k16
      k17 := (R.mu μ1 hm).k17
      k18 := (R.mu μ1 hm).k18
      k19 := (R.mu μ1 hm).k19 }

structure BldRP2QRes7 (pB : ℕ) (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (S0 : BldBStart I r μ' CLS nE nT) (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type where
  hb : BldRQHb I.lim (A.sp I.nl) (rkH I nE CLS) (I.shape nE) U.tau Dt.Q0d Dt.Λ Dt.ks Dt.dg Dt.Dm
  mu : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), Sr2lnkrtTuAsASMBldRQMu7 (I.lim.word) (I.lim.space) (I.Zfront) (Tl.Ds) (I.lim) (I.P) (I.dp) pB (I.PB) (I.RPGBnd) (I.B0) (sr2lnkrtTuChAE (I.B0) ((I.shape nE))) ((I.shape nE)) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) ((I.split.nFam I.steps)) ((I.split.nBlk I.steps)) ((I.geo.PV I.steps)) (I.PA) (((I.numJ) / (I.nP)) + 1) 2 (I.PA) (I.EDG) (I.POOL) ((I.fullQ nE)).numR (I.numJ) (I.nP) (sr2lnkrtTuAsTP13Ex0 (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1))) (U.tau) (Dt.Q0d) (I.hT) μ1 (Dt.Tfr) (A.sp I.nl) (Dt.Λ) (Dt.ks) (Dt.dg) (Dt.Dm) (sr2lnksEnt L (sr2lnkpN L nc) nc η I.N I.es) I.geo I.split (sr2lnkreFT L nc) (sr2lnkreFA L nc) (fun qf hv => bldRK_CD B H S0 U hnc hη μ1 hm qf hv rfl rfl rfl) (sr2lnkrtTuAsTP10_ChAE_le I.B0 (I.shape nE)) (fun i => rqVf U (i / (I.shape nE).nW)) (fun i => rqJf U (i / (I.shape nE).nW)) (fun i => rqA1 U (i / (I.shape nE).nW))

def bldRP2_RQ_toRQ6 {pB : ℕ} {B : I.Loaded r μ' CLS nE nT} {H : I.Ok} {S0 : BldBStart I r μ' CLS nE nT} {U : I.EdgeData μ' CLS nE nT}
    {Tl : Sr2lnkrtTuAsASMBldBTail D Ne'} {Dt : Sr2lnkrtTuAsASMBldBData} {hnc : 0 < nc} {hη : 0 < η}
    (R : BldRP2QRes7 pB B H U S0 Tl Dt hnc hη) : BldRP2QRes6 pB B H U S0 Tl Dt hnc hη where
  hb := R.hb
  mu := fun μ1 hm =>
    { k15 := fun qf hv => ((R.mu μ1 hm).k15 qf hv).toK (bldRQ_dweFacts B H S0 U hnc hη μ1 hm)
      k16 := (R.mu μ1 hm).k16
      k17 := (R.mu μ1 hm).k17
      k18 := (R.mu μ1 hm).k18
      k19 := (R.mu μ1 hm).k19 }

def bldRP2_RQ_toRPK {pB : ℕ} {B : I.Loaded r μ' CLS nE nT} {H : I.Ok} {S0 : BldBStart I r μ' CLS nE nT} {U : I.EdgeData μ' CLS nE nT}
    {Tl : Sr2lnkrtTuAsASMBldBTail D Ne'} {Dt : Sr2lnkrtTuAsASMBldBData} {hnc : 0 < nc} {hη : 0 < η}
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz)
    (hQc : Dt.Q0d = bldG_Q0d I (bldH_canon I U (H.nPv_eq hnc hη.le) tm) sz)
    (hΛ : Dt.Λ = sr2lnkrtTuAsASMΛt L)
    (hksT : ∀ g < L.nb, (Dt.ks g : ℤ) = (sr2lnkraPar L nc η 0 [] I.N I.es).getD (sr2lnkrmM L.nb + 32 + g) 0)
    (hdgT : ∀ i < I.split.nBlk I.steps * (I.split.nTag I.steps + I.split.nFam I.steps), Dt.dg i = (sr2lcDigits I.φ).getD i 0)
    (hDm : ∀ i < I.split.nBlk I.steps * (I.split.nTag I.steps + I.split.nFam I.steps), Dt.dg i ≤ Dt.Dm)
    (hks : Dt.ks = I.geo.ks)
    (htmT : ∀ qf κ g, tm.mkT qf κ g = sr2lnktMk I.split I.steps κ g)
    (des : BldRKDes L nc Dt.Λ (A.sp I.nl).fx) (tt : BldRKTimes I Dt.Λ Dt.ks Dt.Q0d)
    (R : BldRP2QRes7 pB B H U S0 Tl Dt hnc hη) : BldRP2KRes pB B H U Tl Dt hnc hη :=
  have hG : Dt.Λ.G = (sr2lnkreΛ L).G := by rw [hΛ]; rfl
  have nu : BldRKNum I Dt.Λ Dt.ks := bldRQ_num H hnc hη hΛ hks
  bldRP2_RK_toRPK S0 tm sz hQc
    (bldRP2_RK_toRK
      (bldRP2_RK_toRK2 tm sz hQc htmT hG hks
        (bldRP2_RK_toRK3 tm sz hQc hG hks des tt nu
          (bldRP2_RQ_toRK4 tm sz hQc hG hks des tt nu
            (bldRP2_RQ_toRQ5 tm sz hQc hΛ hksT hdgT hDm nu (bldRP2_RQ_toRQ6 R))))))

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


/-! # BLDRX a: building blocks for the shrink of `KWb` (45) / `KNb` (51): program placement, layout facts, mask rules at the WB/NB table

Prefix `bldRX_`. Agent BLDRX, 2026-12-24. Backups `/tmp/asmBLDRXbak/`.

## TABLE (derived vs residual) of the stage records `BldRXKWbR` / `BldRXKNbR` (files RXb / RXc); building blocks here
| field of `KWb`/`KNb` | status | producer |
|---|---|---|
| `fp q iDiv iPow iLog hp hfp hq hdiv hpow hlog` | DERIVED (`bldRX_pl`) | `sr2lnkrtTuAsTP14_pr` at index `15` (WB) / `16` (NB) of `HFrontShs sp.fx` (`= .s3 K (HSixE fx.wb/nb)`), inputs `hnl hlib hP` = `bldG_place H` (`H.hin`, `Prefill.lookup`/`WP1_place`) and `hDs` (`BldGDes.hDs`) |
| `hbe : BqE .. ∈ Ds` | DERIVED | `hDs 15/16` |
| `Wn eT eE eP (eR)` | DERIVED/PARAMETER | `Wn` parameter with design equation `fx.wb = Wb6Body K Wn eT eE eP` (`eT eE eP := WP5d_eT/eE/eP Rc.sg Λ`, `eR := NxRlB wr0 wr1 wr2 Λ sg.sig_WnT`): `rfl` for `BldA.fx` |
| `T E' Pm Rm vT vE vP vR` | DERIVED | `T τ p := decide (ASMT6_vT .. = 1)` etc. (`hTv hEv hPv hRv` are `rfl`) |
| `tT tE tP (tR)` | DERIVED | `ASMT6_tT/tE/tP`, `NxMkT3 ..` |
| `Nn` | DERIVED | `Rc.Nn` (mask record numeric) |
| `hT0 hE0 hP6 (hR0)` | DERIVED | `bldRX_hT0/hE0/hP6/hR0`: `NT/NE/NP/NR.rule4/rule6` (records of `BldRQHb.Rc`) at `Ctx.frame`, layout `bldRX_layWB/NB` |
| table facts in this file | `bldRX_layWB`, `bldRX_layNB`: `B0 <= LayWB, LayWB + nW*totW <= ChAE` (idem NB) | omega |
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light Sr2lnkrexG

/-- Program placement of one front stage (the six lookups of `TP14_pr`). -/
def BldRXPlP (Pg : Program) (p hl : ℕ) (e : Sr2lnkrexE) (fp q iDiv iPow iLog : ℕ) : Prop :=
  Pg[p]? = some (sr2lake3sStBody fp hl) ∧ Pg[fp]? = some (sr2lake3FillBody q) ∧
    Pg[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog e) ∧ Pg[iDiv]? = some srDivNatBody ∧
    Pg[iPow]? = some paPow2Body ∧ Pg[iLog]? = some srLog2Body

/-- Data + proof of a stage placement. -/
structure BldRXPl (Pg : Program) (p hl : ℕ) (e : Sr2lnkrexE) : Type where
  fp : ℕ
  q : ℕ
  iDiv : ℕ
  iPow : ℕ
  iLog : ℕ
  h : BldRXPlP Pg p hl e fp q iDiv iPow iLog

/-- Choose the placement out of the `TP14_pr` existential. -/
noncomputable def bldRX_pl {Pg : Program} {p hl : ℕ} {e : Sr2lnkrexE}
    (h : ∃ fp q iDiv iPow iLog, BldRXPlP Pg p hl e fp q iDiv iPow iLog) : BldRXPl Pg p hl e :=
  ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose, h.choose_spec.choose_spec.choose_spec.choose,
    h.choose_spec.choose_spec.choose_spec.choose_spec.choose,
    h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec⟩

/-- The placement at front index `i` from the TP14 locator `hP` and `hDs` (`Ds` membership). -/
theorem bldRX_place {W : ℤ} {S Zb B0 P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D : ℕ} {z : Sr2lnkrtTuSz}
    {Ds : List Sr2lnkrexE}
    (N : Sr2lnkrtTuFNum W S Zb B0 P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds)
    (sp : Sr2lnkrtTuAsHSpec) (hb : ℕ) {Pg : Program} {nl : ℕ} (hnl : nl = sp.nl)
    (hlib : Sr2lnkrtTuAsHLib Pg nl) {F B : Stmt}
    (hP : ∀ j < (sr2lnkrtTuAsTP14H sp hb F B).length, Pg[hb + j]? = (sr2lnkrtTuAsTP14H sp hb F B)[j]?)
    (i : ℕ) (hi : i < 19) {hl : ℕ} {e : Sr2lnkrexE}
    (hs : (sr2lnkrtTuAsHFrontShs sp.fx)[i]'(by rw [sr2lnkrtTuAsHFrontShs_len]; exact hi) = .s3 hl e)
    (he : e ∈ Ds) :
    ∃ fp q iDiv iPow iLog, BldRXPlP Pg (hb + 4 + 3 * i) hl e fp q iDiv iPow iLog := by
  obtain ⟨fp, q, iDiv, iPow, iLog, a, b, c, d, e', f, _⟩ := sr2lnkrtTuAsTP14_pr N sp hb hnl hlib hP i hi hs he
  exact ⟨fp, q, iDiv, iPow, iLog, a, b, c, d, e', f⟩

theorem bldRX_layWB (B0 : ℕ) (z : Sr2lnkrtTuSz) :
    B0 ≤ sr2lnkrtTuLayWB B0 z ∧ sr2lnkrtTuLayWB B0 z + z.nW * z.totW ≤ sr2lnkrtTuChAE B0 z := by
  simp only [sr2lnkrtTuChAE, sr2lnkrtTuChAONES, sr2lnkrtTuChACJ, sr2lnkrtTuChACN, sr2lnkrtTuChACR,
    sr2lnkrtTuChAID, sr2lnkrtTuLayEnd, sr2lnkrtTuLayJOF, sr2lnkrtTuLayINV, sr2lnkrtTuLayVOF,
    sr2lnkrtTuLayRCL, sr2lnkrtTuLayMKX, sr2lnkrtTuLayMKT, sr2lnkrtTuLayNB, sr2lnkrtTuLayWB, sr2lnkrtTuLayDWE,
    sr2lnkrtTuLayCk1, sr2lnkrtTuLayCd, sr2lnkrtTuLayCl, sr2lnkrtTuLayCb, sr2lnkrtTuLayCk, sr2lnkrtTuLayCx,
    sr2lnkrtTuLayREP, sr2lnkrtTuLayOJ, sr2lnkrtTuLayON, sr2lnkrtTuLayOW, sr2lnkrtTuLayH, sr2lnkrtTuLayK]
  generalize z.nE * z.nW = a
  generalize z.nW * z.totW = b
  generalize z.nW * z.totN = c
  generalize z.nI * z.totW = d
  omega

theorem bldRX_layNB (B0 : ℕ) (z : Sr2lnkrtTuSz) :
    B0 ≤ sr2lnkrtTuLayNB B0 z ∧ sr2lnkrtTuLayNB B0 z + z.nW * z.totN ≤ sr2lnkrtTuChAE B0 z := by
  simp only [sr2lnkrtTuChAE, sr2lnkrtTuChAONES, sr2lnkrtTuChACJ, sr2lnkrtTuChACN, sr2lnkrtTuChACR,
    sr2lnkrtTuChAID, sr2lnkrtTuLayEnd, sr2lnkrtTuLayJOF, sr2lnkrtTuLayINV, sr2lnkrtTuLayVOF,
    sr2lnkrtTuLayRCL, sr2lnkrtTuLayMKX, sr2lnkrtTuLayMKT, sr2lnkrtTuLayNB, sr2lnkrtTuLayWB, sr2lnkrtTuLayDWE,
    sr2lnkrtTuLayCk1, sr2lnkrtTuLayCd, sr2lnkrtTuLayCl, sr2lnkrtTuLayCb, sr2lnkrtTuLayCk, sr2lnkrtTuLayCx,
    sr2lnkrtTuLayREP, sr2lnkrtTuLayOJ, sr2lnkrtTuLayON, sr2lnkrtTuLayOW, sr2lnkrtTuLayH, sr2lnkrtTuLayK]
  generalize z.nE * z.nW = a
  generalize z.nW * z.totW = b
  generalize z.nW * z.totN = c
  generalize z.nI * z.totW = d
  omega

section Masks
variable (sg : Sr2lnkrtTuAsWP5aFree) (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ) (h : Sr2lnkrtTuHv)
  {lim : Limits} {PB D B0 E : ℕ} {μ0 : ℕ → ℤ} (o0 mb dv : ℕ) (off : ℕ → ℕ)
  (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm)
  (A n : ℕ) (hA : B0 ≤ A ∧ A + n ≤ E) (hH : B0 + sr2lnkrtTuLayK ≤ E)
  (xv κv bv lv dw k1 : ℕ → ℕ)

include C hA hH

theorem bldRX_hT0 {mk : ℕ}
    (NT : Sr2lnkrtTuChAMkT lim.word Λ sg.sig_FT h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm mb xv κv sg.sig_TabT
      sg.sig_MetaT sg.sig_WM0T sg.sig_WM1T sg.sig_JT sg.sig_WmT sg.sig_RmT sg.sig_MT sg.sig_WnT mk sg.sig_XT sg.sig_wmT
      sg.sig_wm0T sg.sig_wm1T) :
    ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ →
    Sr2lnkrtTuPfQ PB D A n B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h o0 mb dv) μ mb dv off (fun τ => [xv τ, κv τ, bv τ, lv τ])
      fun ν τ _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν (sr2lnkrtTuAsWP5d_eT sg Λ) env mk
        (fun p => if decide (sr2lnkrtTuAsASMT6_vT sg Λ ks dg h xv κv τ p = 1) then 1 else 0)
        (sr2lnkrtTuAsASMT6_tT sg Λ ks Dm h mk) := by
  intro μ hx
  have Fm := C.frame hx hA ⟨le_rfl, hH⟩ o0 mb dv
  have R := NT.rule4 (dv := dv) (off := off) Fm bv lv
  refine sr2lnkrtTuAsNU5_pfq_congr R ?_
  intro q _ p _
  exact (sr2lnkrtTuAsASMT6_ind (sr2lnkrtTuAsASMT6_mkV_le _ _ _ _ _ _ _)).symm

theorem bldRX_hE0 {mk : ℕ}
    (NE : Sr2lnkrtTuChAMkE lim.word Λ sg.sig_FE h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm mb κv sg.sig_TabE
      sg.sig_MetaE sg.sig_WM0E sg.sig_WM1E sg.sig_HYE sg.sig_JE sg.sig_WmE sg.sig_RmE sg.sig_ME sg.sig_WnE mk sg.sig_XE
      sg.sig_wmE sg.sig_wm0E sg.sig_wm1E sg.sig_wyE) :
    ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ →
    Sr2lnkrtTuPfQ PB D A n B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h o0 mb dv) μ mb dv off (fun τ => [xv τ, κv τ, bv τ, lv τ])
      fun ν τ _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν (sr2lnkrtTuAsWP5d_eE sg Λ) env mk
        (fun p => if decide (sr2lnkrtTuAsASMT6_vE sg Λ ks dg h κv τ p = 1) then 1 else 0)
        (sr2lnkrtTuAsASMT6_tE sg Λ ks Dm h mk) := by
  intro μ hx
  have Fm := C.frame hx hA ⟨le_rfl, hH⟩ o0 mb dv
  have R := NE.rule4 (dv := dv) (off := off) Fm xv bv lv
  refine sr2lnkrtTuAsNU5_pfq_congr R ?_
  intro q _ p _
  exact (sr2lnkrtTuAsASMT6_ind (sr2lnkrtTuAsASMT6_mkV_le _ _ _ _ _ _ _)).symm

theorem bldRX_hP6 {mk : ℕ}
    (NP : Sr2lnkrtTuChAMkT lim.word Λ sg.sig_FP h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm mb lv k1 sg.sig_TabP
      sg.sig_MetaP sg.sig_WM0P sg.sig_WM1P sg.sig_JP sg.sig_WmP sg.sig_RmP sg.sig_MP sg.sig_WnP mk sg.sig_XP sg.sig_wmP
      sg.sig_wm0P sg.sig_wm1P) :
    ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ →
    Sr2lnkrtTuPfQ PB D A n B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h o0 mb dv) μ mb dv off (fun τ => [xv τ, κv τ, bv τ, lv τ, dw τ, k1 τ])
      fun ν τ _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν (sr2lnkrtTuAsWP5d_eP sg Λ) env mk
        (fun p => if decide (sr2lnkrtTuAsASMT6_vP sg Λ ks dg h lv k1 τ p = 1) then 1 else 0)
        (sr2lnkrtTuAsASMT6_tP sg Λ ks Dm h mk) := by
  intro μ hx
  have Fm := C.frame hx hA ⟨le_rfl, hH⟩ o0 mb dv
  have R := NP.rule6 (dv := dv) (off := off) Fm xv κv bv dw
  refine sr2lnkrtTuAsNU5_pfq_congr R ?_
  intro q _ p _
  exact (sr2lnkrtTuAsASMT6_ind (sr2lnkrtTuAsASMT6_mkV_le _ _ _ _ _ _ _)).symm

theorem bldRX_hR0 {Wm w0 w1 w2 M mk : ℕ} (wr0 wr1 wr2 : List ℕ)
    (NR : Sr2lnkrtTuChAMkR lim.word Λ h.t h.Kc h.nB wr0 wr1 wr2 M sg.sig_WnT mk Wm w0 w1 w2) :
    ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ →
    Sr2lnkrtTuPfQ PB D A n B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h o0 mb dv) μ mb dv off (fun τ => [xv τ, κv τ, bv τ, lv τ])
      fun ν τ _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν (sr2lnkrtTuNxRlB wr0 wr1 wr2 Λ sg.sig_WnT) env mk
        (fun p => if decide (bldRM_Rv sg Λ ks h.Kc wr0 wr1 wr2 p = 1) then 1 else 0)
        (sr2lnkrtTuNxMkT3 (15 * wr0.length + 30 * w0 + 200) (15 * wr1.length + 30 * w1 + 200)
          (15 * wr2.length + 30 * w2 + 200) Wm sg.sig_WnT mk) := by
  intro μ hx
  have Fm := C.frame hx hA ⟨le_rfl, hH⟩ o0 mb dv
  have R := NR.rule4 (mb := mb) (dv := dv) (off := off) Fm xv κv bv lv
  refine sr2lnkrtTuAsNU5_pfq_congr R ?_
  intro q _ p _
  exact (sr2lnkrtTuAsASMT6_ind (bldRM_mkV3_le _ _ _ _ _ _ _ _)).symm

end Masks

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


/-! # BLDRX b: `KWb` (45 fields) -> `BldRXKWbR` (6 fields + parameters `Rc Wn`), with `toRK` / `toK`

Prefix `bldRX_`. Agent BLDRX, 2026-12-24. Backups `/tmp/asmBLDRXbak/`.

## TABLE (derived vs residual) of `Sr2lnkrtTuAsASMBldRXKWbR` (replaces `BldRKWbR`, 45 fields; PARAMETERS: `Rc : BldRMRec` (shared with the six-column stages, `BldRQHb.Rc`), `Wn`)
| field of `BldRKWbR` | status |
|---|---|
| `fp q iDiv iPow iLog hp hfp hq hdiv hpow hlog` (11) | DERIVED from the placement `pl : BldRXPl Pg (hb+4+3*15) K (HSixE (Wb6Body K Wn eT eE eP))` (`bldRX_place` with `hnl hlib hP` = `bldG_place H`, `hDs 15`; helper `bldRX_placeWb` given the design equation `sp.fx.wb = Wb6Body K Wn eT eE eP`) |
| `hbe` | DERIVED (`hDs 15`; a plain argument `hbe` of `toRK`) |
| `eT eE eP` | DERIVED: `WP5d_eT/eE/eP Rc.sg Λ` (same as the CR/CN/CJ stage bodies, `BldRQDesC`) |
| `Nn` | DERIVED: `Rc.Nn` |
| `tT tE tP` | DERIVED: `ASMT6_tT/tE/tP Rc.sg Λ ks Dm h Rc.Nn` |
| `T E' Pm vT vE vP hTv hEv hPv` | DERIVED: `T τ p := decide (ASMT6_vT .. = 1)` etc., `v := if T then 1 else 0` (`rfl`) |
| `wd hwdv` | DERIVED: `wd τ i := dweV (qf τ * nW + i)` (`rfl`) |
| `hT0 hE0 hP6` | DERIVED: `bldRX_hT0/hE0/hP6` (records `Rc.NT/NE/NP`, `Ctx.frame`, layout `bldRX_layWB`) + `bldRM_prefix4/prefix` (`bv <= 1`) |
| `Cb := Nn` (BLDFIN2 2026-12-25, was `Nat.log 2 Zb`; matches the plan's `ASMZ_wb/_nb` slot `Cb := Qs`), `R := Zb`, `M := S + 4000 * Zb` | CHOICE (canonical; in `htie1` below) |
| `hCb` | DERIVED: `card (filter (range Nn)) <= Nn` (`hcrc` now unused, kept for the callers) |
| `hρ` | DERIVED from `hcrZ : Q.cr j <= Zb` (`bldRX_rho`) |
| `Wm` | RESIDUAL (data) |
| `N2 : FNumM .. Wn Nn Nn Zb (S+4000 Zb) Wm`, `hMd1` | RESIDUAL (numerics at the canonical `Cb R M`: `1 <= nW`, `nW*totW <= nbW <= Zb`, `Nn = nW*Wn`, `1 <= Wn`, `S + 2 Zb + 2 <= M`, `16 (Wm + 2^Wn + Nn + 4) + Wn + Zb + nW + 2 <= M`, `16 (Zb + 2^Cb + 4) + Cb + Nn + 2^Wn + Wn + 2 <= M`) |
| `hwm : dweV (qf τ * nW + i) <= Wm` | RESIDUAL |
| `htie0 : ∀ τ < nT, ∀ ρ, ∀ j < nW, Q.wV qf τ ρ j = WbVf Wn (decide (bv = 1)) T E' Pm wd τ ρ j` | RESIDUAL (in-range decoder tie; 2026-12-25 weakened from the underivable function equality, producer `bldPS_wb_real`) |
| `htie1 : Q.tWb = WbTf Wn Nn Wm Nn Zb tT tE tP` | RESIDUAL (exact expression = the `sz.tWb` choice) |
Count: 45 -> 6 fields (`Wm N2 hMd1 hwm htie0 htie1`) + the two parameters `Rc Wn` (`Rc` already residual in `BldRQHb`; `Wn` a design constant).
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light Sr2lnkrexG


/-- The front header `GXHx (LayHv ..) ex`. -/
abbrev bldRX_H (B0 : ℕ) (z : Sr2lnkrtTuSz) (P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR : ℕ) (ex : ℕ → ℕ) : Sr2lnkrtTuHv :=
  sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex

abbrev bldRX_mT (sg : Sr2lnkrtTuAsWP5aFree) (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (h : Sr2lnkrtTuHv) (xv κv : ℕ → ℕ) : ℕ → ℕ → Bool :=
  fun τ p => decide (sr2lnkrtTuAsASMT6_vT sg Λ ks dg h xv κv τ p = 1)
abbrev bldRX_mE (sg : Sr2lnkrtTuAsWP5aFree) (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (h : Sr2lnkrtTuHv) (κv : ℕ → ℕ) : ℕ → ℕ → Bool :=
  fun τ p => decide (sr2lnkrtTuAsASMT6_vE sg Λ ks dg h κv τ p = 1)
abbrev bldRX_mP (sg : Sr2lnkrtTuAsWP5aFree) (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (h : Sr2lnkrtTuHv) (lv k1 : ℕ → ℕ) : ℕ → ℕ → Bool :=
  fun τ p => decide (sr2lnkrtTuAsASMT6_vP sg Λ ks dg h lv k1 τ p = 1)
abbrev bldRX_ind (b : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ := fun τ p => if b τ p then 1 else 0

theorem bldRX_pow_le {c n k Zb : ℕ} (h : c = 2 ^ n * (k + 1)) (hz : c ≤ Zb) : 2 ^ n ≤ Zb := by
  have : 2 ^ n ≤ 2 ^ n * (k + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
  omega

theorem bldRX_rho {c : ℕ → ℕ} {Zb : ℕ} (hc : ∀ j, c j ≤ Zb) (τ ρ : ℕ)
    (h : ρ < sr2lnkrtTuXpV c (fun _ => 1) (τ + 1) - sr2lnkrtTuXpV c (fun _ => 1) τ) : ρ ≤ Zb := by
  unfold sr2lnkrtTuXpV at h
  rw [Finset.sum_range_succ] at h
  simp only [Nat.mul_one] at h
  have := hc τ
  omega

/-- The placement of the WB stage (front index `15`). -/
theorem bldRX_placeWb {W : ℤ} {S Zb B0 P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D : ℕ} {z : Sr2lnkrtTuSz}
    {Ds : List Sr2lnkrexE}
    (N : Sr2lnkrtTuFNum W S Zb B0 P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds)
    (sp : Sr2lnkrtTuAsHSpec) (hb : ℕ) {Pg : Program} {nl : ℕ} (hnl : nl = sp.nl)
    (hlib : Sr2lnkrtTuAsHLib Pg nl) {F B : Stmt}
    (hP : ∀ j < (sr2lnkrtTuAsTP14H sp hb F B).length, Pg[hb + j]? = (sr2lnkrtTuAsTP14H sp hb F B)[j]?)
    {Wn : ℕ} {eT eE eP : ℕ → ℕ → Sr2lnkrexE}
    (hwb : sp.fx.wb = sr2lnkrtTuWb6Body sr2lnkrtTuLayK Wn eT eE eP)
    (he : sr2lnkrtTuAsHSixE (sr2lnkrtTuWb6Body sr2lnkrtTuLayK Wn eT eE eP) ∈ Ds) :
    ∃ fp q iDiv iPow iLog, BldRXPlP Pg (hb + 4 + 3 * 15) sr2lnkrtTuLayK
      (sr2lnkrtTuAsHSixE (sr2lnkrtTuWb6Body sr2lnkrtTuLayK Wn eT eE eP)) fp q iDiv iPow iLog :=
  bldRX_place N sp hb hnl hlib hP 15 (by norm_num) (hl := sr2lnkrtTuLayK)
    (e := sr2lnkrtTuAsHSixE (sr2lnkrtTuWb6Body sr2lnkrtTuLayK Wn eT eE eP)) (by rw [← hwb]; rfl) he

/-- **The shrunk WB stage residual** (6 fields). Parameters: the mask record `Rc` and the stride `Wn`. -/
structure Sr2lnkrtTuAsASMBldRXKWbR (W : ℤ) (S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR : ℕ) (z : Sr2lnkrtTuSz)
    (ex : ℕ → ℕ) (lim : Limits) (Q : Sr2lnkrtTuAsTLFDat) (tau qf : ℕ → ℕ) (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ)
    (Rc : Sr2lnkrtTuAsASMBldRMRec lim (bldRX_H B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) z tau Q Λ ks dg Dm)
    (Wn : ℕ) : Type where
  Wm : ℕ
  N2 : Sr2lnkrtTuFNumM W S Zb z.nW z.totW Q.nbW Wn Rc.Nn Rc.Nn Zb (S + 4000 * Zb) Wm
  hMd1 : 16 * (Wm + 2 ^ Wn + Rc.Nn + 4) + Wn + S + z.nW + 2 ≤ S + 4000 * Zb
  hwm : ∀ τ < z.nT, ∀ i < z.nW, (Q.dweV qf) (qf τ * z.nW + i) ≤ Wm
  htie0 : ∀ τ < z.nT, ∀ ρ, ∀ j < z.nW, Q.wV qf τ ρ j = sr2lnkrtTuWbVf Wn (fun τ => decide (Q.bv qf τ = 1))
    (bldRX_mT Rc.sg Λ ks dg (bldRX_H B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) (Q.xv qf) (Q.κv qf))
    (bldRX_mE Rc.sg Λ ks dg (bldRX_H B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) (Q.κv qf))
    (bldRX_mP Rc.sg Λ ks dg (bldRX_H B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) (Q.lv qf) (Q.k1 qf))
    (fun τ i => (Q.dweV qf) (qf τ * z.nW + i)) τ ρ j
  htie1 : Q.tWb = sr2lnkrtTuWbTf Wn Rc.Nn Wm Rc.Nn Zb
    (sr2lnkrtTuAsASMT6_tT Rc.sg Λ ks Dm (bldRX_H B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) Rc.Nn)
    (sr2lnkrtTuAsASMT6_tE Rc.sg Λ ks Dm (bldRX_H B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) Rc.Nn)
    (sr2lnkrtTuAsASMT6_tP Rc.sg Λ ks Dm (bldRX_H B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) Rc.Nn)

/-- `BldRKWbR` from the shrunk record. -/
noncomputable def Sr2lnkrtTuAsASMBldRXKWbR.toRK {W : ℤ} {S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D : ℕ}
    {z : Sr2lnkrtTuSz} {Ds : List Sr2lnkrexE} {ex : ℕ → ℕ} {lim : Limits} {Pg : Program} {d E : ℕ} {μ0 : ℕ → ℤ} {hb p : ℕ}
    {Q : Sr2lnkrtTuAsTLFDat} {tau qf : ℕ → ℕ} {Λ : Sr2lnkrexrL} {ks dg : ℕ → ℕ} {Dm : ℕ}
    {Rc : Sr2lnkrtTuAsASMBldRMRec lim (bldRX_H B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) z tau Q Λ ks dg Dm} {Wn : ℕ}
    (R : Sr2lnkrtTuAsASMBldRXKWbR W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR z ex lim Q tau qf Λ ks dg Dm Rc Wn)
    (hv : sr2lnkrtTuAsTFBV z tau qf)
    (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 (bldRX_H B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) ks dg Dm)
    (hE : E = sr2lnkrtTuChAE B0 z) (hbv : ∀ τ, Q.bv qf τ ≤ 1)
    (pl : BldRXPl Pg p sr2lnkrtTuLayK (sr2lnkrtTuAsHSixE (sr2lnkrtTuWb6Body sr2lnkrtTuLayK Wn
      (sr2lnkrtTuAsWP5d_eT Rc.sg Λ) (sr2lnkrtTuAsWP5d_eE Rc.sg Λ) (sr2lnkrtTuAsWP5d_eP Rc.sg Λ))))
    (hbe : sr2lnkrtTuAsHSixE (sr2lnkrtTuWb6Body sr2lnkrtTuLayK Wn
      (sr2lnkrtTuAsWP5d_eT Rc.sg Λ) (sr2lnkrtTuAsWP5d_eE Rc.sg Λ) (sr2lnkrtTuAsWP5d_eP Rc.sg Λ)) ∈ Ds)
    (hcrc : ∀ τ < z.nT, 2 ^ ((Finset.range Rc.Nn).filter fun q =>
      ((if decide (Q.bv qf τ = 1) = true then bldRX_mE Rc.sg Λ ks dg (bldRX_H B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) (Q.κv qf) τ q
        else bldRX_mT Rc.sg Λ ks dg (bldRX_H B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) (Q.xv qf) (Q.κv qf) τ q) &&
        bldRX_mP Rc.sg Λ ks dg (bldRX_H B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) (Q.lv qf) (Q.k1 qf) τ q) = true).card ≤ Zb)
    (hcrZ : ∀ j, Q.cr j ≤ Zb) :
    Sr2lnkrtTuAsASMBldRKWbR W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds ex lim Pg d E μ0 hb p Q tau qf Λ ks dg Dm where
  fp := pl.fp
  q := pl.q
  iDiv := pl.iDiv
  iPow := pl.iPow
  iLog := pl.iLog
  Wn := Wn
  Nn := Rc.Nn
  Cb := Rc.Nn
  R := Zb
  M := S + 4000 * Zb
  tT := sr2lnkrtTuAsASMT6_tT Rc.sg Λ ks Dm (bldRX_H B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) Rc.Nn
  tE := sr2lnkrtTuAsASMT6_tE Rc.sg Λ ks Dm (bldRX_H B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) Rc.Nn
  tP := sr2lnkrtTuAsASMT6_tP Rc.sg Λ ks Dm (bldRX_H B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) Rc.Nn
  Wm := R.Wm
  N2 := R.N2
  hMd1 := R.hMd1
  eT := sr2lnkrtTuAsWP5d_eT Rc.sg Λ
  eE := sr2lnkrtTuAsWP5d_eE Rc.sg Λ
  eP := sr2lnkrtTuAsWP5d_eP Rc.sg Λ
  hp := by rw [sr2lnkrtTuHvL_len]; exact pl.h.1
  hfp := pl.h.2.1
  hq := pl.h.2.2.1
  hdiv := pl.h.2.2.2.1
  hpow := pl.h.2.2.2.2.1
  hlog := pl.h.2.2.2.2.2
  hbe := hbe
  wd := fun τ i => (Q.dweV qf) (qf τ * z.nW + i)
  T := bldRX_mT Rc.sg Λ ks dg (bldRX_H B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) (Q.xv qf) (Q.κv qf)
  E' := bldRX_mE Rc.sg Λ ks dg (bldRX_H B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) (Q.κv qf)
  Pm := bldRX_mP Rc.sg Λ ks dg (bldRX_H B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) (Q.lv qf) (Q.k1 qf)
  vT := bldRX_ind (bldRX_mT Rc.sg Λ ks dg (bldRX_H B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) (Q.xv qf) (Q.κv qf))
  vE := bldRX_ind (bldRX_mE Rc.sg Λ ks dg (bldRX_H B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) (Q.κv qf))
  vP := bldRX_ind (bldRX_mP Rc.sg Λ ks dg (bldRX_H B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) (Q.lv qf) (Q.k1 qf))
  hwdv := fun _ _ _ _ => rfl
  hT0 := fun μ hx _ _ _ => by
    have hlay := bldRX_layWB B0 z
    have hK := (bldRM_lay B0 z).2.2.2
    have m := bldRX_hT0 Rc.sg Λ ks dg Dm (bldRX_H B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex)
      (bldRX_H B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex).O z.nT z.nW (sr2lnkrtTuXpV Q.cr fun _ => 1) C
      (sr2lnkrtTuLayWB B0 z) (z.nW * z.totW) (by rw [hE]; exact hlay) (by rw [hE]; exact hK)
      (Q.xv qf) (Q.κv qf) (Q.bv qf) (Q.lv qf) (Rc.NT qf hv) μ hx
    rw [bldRM_prefix4 (Q.bv qf) hbv (Q.xv qf) (Q.κv qf) (Q.lv qf)] at m
    exact m
  hE0 := fun μ hx _ _ _ => by
    have hlay := bldRX_layWB B0 z
    have hK := (bldRM_lay B0 z).2.2.2
    have m := bldRX_hE0 Rc.sg Λ ks dg Dm (bldRX_H B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex)
      (bldRX_H B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex).O z.nT z.nW (sr2lnkrtTuXpV Q.cr fun _ => 1) C
      (sr2lnkrtTuLayWB B0 z) (z.nW * z.totW) (by rw [hE]; exact hlay) (by rw [hE]; exact hK)
      (Q.xv qf) (Q.κv qf) (Q.bv qf) (Q.lv qf) (Rc.NE qf hv) μ hx
    rw [bldRM_prefix4 (Q.bv qf) hbv (Q.xv qf) (Q.κv qf) (Q.lv qf)] at m
    exact m
  hP6 := fun μ hx _ _ _ => by
    have hlay := bldRX_layWB B0 z
    have hK := (bldRM_lay B0 z).2.2.2
    have m := bldRX_hP6 Rc.sg Λ ks dg Dm (bldRX_H B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex)
      (bldRX_H B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex).O z.nT z.nW (sr2lnkrtTuXpV Q.cr fun _ => 1) C
      (sr2lnkrtTuLayWB B0 z) (z.nW * z.totW) (by rw [hE]; exact hlay) (by rw [hE]; exact hK)
      (Q.xv qf) (Q.κv qf) (Q.bv qf) (Q.lv qf) (fun τ => sr2lnkrtTuLayDWE B0 z + qf τ * z.nW) (Q.k1 qf) (Rc.NP qf hv) μ hx
    rw [bldRM_prefix (Q.bv qf) hbv (Q.xv qf) (Q.κv qf) (Q.lv qf) (fun τ => sr2lnkrtTuLayDWE B0 z + qf τ * z.nW) (Q.k1 qf)] at m
    exact m
  hTv := fun _ _ _ _ => rfl
  hEv := fun _ _ _ _ => rfl
  hPv := fun _ _ _ _ => rfl
  hwm := R.hwm
  hCb := fun τ hτ => (Finset.card_filter_le _ _).trans (Finset.card_range _).le
  hρ := fun τ _ ρ hρ => bldRX_rho hcrZ τ ρ hρ
  htie0 := R.htie0
  htie1 := R.htie1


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


/-! # BLDRX c: `KNb` (51 fields) -> `BldRXKNbR` (6 fields + parameters `Rc Wn`), with `toRK` / `toK`

Prefix `bldRX_`. Agent BLDRX, 2026-12-24. Backups `/tmp/asmBLDRXbak/`.

## TABLE (derived vs residual) of `Sr2lnkrtTuAsASMBldRXKNbR` (replaces `BldRKNbR`, 51 fields); same as `BldRXKWbR` (RXb) at front index `16`, table `NB` (`LayNB`, `nW * totN`, offsets `XpV Q.cn`)
| field | status |
|---|---|
| `fp q iDiv iPow iLog hp hfp hq hdiv hpow hlog hbe` | DERIVED (`bldRX_placeNb`: `pl`, `hDs 16`; design equation `sp.fx.nb = Nb6Body K Wn eT eE eP eR`) |
| `eT eE eP` | DERIVED `WP5d_eT/eE/eP Rc.sg Λ`; `eR := NxRlB Rc.wr0 Rc.wr1 Rc.wr2 Λ Rc.sg.sig_WnT` (as the CN/CJ bodies, `BldRQDesC`) |
| `Nn tT tE tP T E' Pm vT vE vP hTv hEv hPv wd hwdv` | DERIVED (as WB) |
| `Rm vR hRv` | DERIVED: `Rm τ p := decide (bldRM_Rv .. p = 1)`, `vR := if Rm then 1 else 0` |
| `tR` | DERIVED: `NxMkT3 (15 |wr0| + 30 w0 + 200) (15 |wr1| + 30 w1 + 200) (15 |wr2| + 30 w2 + 200) Rc.Wm Rc.sg.sig_WnT Rc.Nn` |
| `hT0 hE0 hP6 hR0` | DERIVED (`bldRX_hT0/hE0/hP6/hR0` at `LayNB`, `NR := Rc.NR`) |
| `Cb := Nn` (BLDFIN2 2026-12-25, was `Nat.log 2 Zb`; matches the plan's `ASMZ_wb/_nb` slot `Cb := Qs`), `R := Zb`, `M := S + 4000 * Zb` | CHOICE |
| `hCb` | DERIVED: `card (filter (range Nn)) <= Nn` (`hcrc` now unused) |
| `hρ` | DERIVED from `hcnZ : Q.cn j <= Zb` |
| `Wm`, `N2`, `hMd1`, `hwm`, `htie0 : ∀ τ < nT, ∀ ρ, ∀ j < nW, Q.nV qf τ ρ j = NbVf Wn (decide (bv = 1)) T E' Pm Rm wd τ ρ j` (in-range; producer `bldPS_nb_real`), `htie1 : Q.tNb = NbTf Wn Nn Wm Nn Zb tT tE tP tR` | RESIDUAL (6 fields; `htie1` is the `sz.tNb` choice) |
Count: 51 -> 6 fields + parameters `Rc Wn`.
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light Sr2lnkrexG

abbrev bldRX_mR (sg : Sr2lnkrtTuAsWP5aFree) (Λ : Sr2lnkrexrL) (ks : ℕ → ℕ) (h : Sr2lnkrtTuHv) (wr0 wr1 wr2 : List ℕ) : ℕ → ℕ → Bool :=
  fun _ p => decide (bldRM_Rv sg Λ ks h.Kc wr0 wr1 wr2 p = 1)

/-- The placement of the NB stage (front index `16`). -/
theorem bldRX_placeNb {W : ℤ} {S Zb B0 P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D : ℕ} {z : Sr2lnkrtTuSz}
    {Ds : List Sr2lnkrexE}
    (N : Sr2lnkrtTuFNum W S Zb B0 P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds)
    (sp : Sr2lnkrtTuAsHSpec) (hb : ℕ) {Pg : Program} {nl : ℕ} (hnl : nl = sp.nl)
    (hlib : Sr2lnkrtTuAsHLib Pg nl) {F B : Stmt}
    (hP : ∀ j < (sr2lnkrtTuAsTP14H sp hb F B).length, Pg[hb + j]? = (sr2lnkrtTuAsTP14H sp hb F B)[j]?)
    {Wn : ℕ} {eT eE eP eR : ℕ → ℕ → Sr2lnkrexE}
    (hwb : sp.fx.nb = sr2lnkrtTuNb6Body sr2lnkrtTuLayK Wn eT eE eP eR)
    (he : sr2lnkrtTuAsHSixE (sr2lnkrtTuNb6Body sr2lnkrtTuLayK Wn eT eE eP eR) ∈ Ds) :
    ∃ fp q iDiv iPow iLog, BldRXPlP Pg (hb + 4 + 3 * 16) sr2lnkrtTuLayK
      (sr2lnkrtTuAsHSixE (sr2lnkrtTuNb6Body sr2lnkrtTuLayK Wn eT eE eP eR)) fp q iDiv iPow iLog :=
  bldRX_place N sp hb hnl hlib hP 16 (by norm_num) (hl := sr2lnkrtTuLayK)
    (e := sr2lnkrtTuAsHSixE (sr2lnkrtTuNb6Body sr2lnkrtTuLayK Wn eT eE eP eR)) (by rw [← hwb]; rfl) he

/-- The cardinality bound at `NSm`. -/
theorem bldRX_pow_le' {c n Zb : ℕ} (h : c = 2 ^ n) (hz : c ≤ Zb) : 2 ^ n ≤ Zb := by omega

/-- **The shrunk NB stage residual** (6 fields). -/
structure Sr2lnkrtTuAsASMBldRXKNbR (W : ℤ) (S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR : ℕ) (z : Sr2lnkrtTuSz)
    (ex : ℕ → ℕ) (lim : Limits) (Q : Sr2lnkrtTuAsTLFDat) (tau qf : ℕ → ℕ) (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ)
    (Rc : Sr2lnkrtTuAsASMBldRMRec lim (bldRX_H B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) z tau Q Λ ks dg Dm)
    (Wn : ℕ) : Type where
  Wm : ℕ
  N2 : Sr2lnkrtTuFNumM W S Zb z.nW z.totN Q.nbN Wn Rc.Nn Rc.Nn Zb (S + 4000 * Zb) Wm
  hMd1 : 16 * (Wm + 2 ^ Wn + Rc.Nn + 4) + Wn + S + z.nW + 2 ≤ S + 4000 * Zb
  hwm : ∀ τ < z.nT, ∀ i < z.nW, (Q.dweV qf) (qf τ * z.nW + i) ≤ Wm
  htie0 : ∀ τ < z.nT, ∀ ρ, ∀ j < z.nW, Q.nV qf τ ρ j = sr2lnkrtTuNbVf Wn (fun τ => decide (Q.bv qf τ = 1))
    (bldRX_mT Rc.sg Λ ks dg (bldRX_H B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) (Q.xv qf) (Q.κv qf))
    (bldRX_mE Rc.sg Λ ks dg (bldRX_H B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) (Q.κv qf))
    (bldRX_mP Rc.sg Λ ks dg (bldRX_H B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) (Q.lv qf) (Q.k1 qf))
    (bldRX_mR Rc.sg Λ ks (bldRX_H B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) Rc.wr0 Rc.wr1 Rc.wr2)
    (fun τ i => (Q.dweV qf) (qf τ * z.nW + i)) τ ρ j
  htie1 : Q.tNb = sr2lnkrtTuNbTf Wn Rc.Nn Wm Rc.Nn Zb
    (sr2lnkrtTuAsASMT6_tT Rc.sg Λ ks Dm (bldRX_H B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) Rc.Nn)
    (sr2lnkrtTuAsASMT6_tE Rc.sg Λ ks Dm (bldRX_H B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) Rc.Nn)
    (sr2lnkrtTuAsASMT6_tP Rc.sg Λ ks Dm (bldRX_H B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) Rc.Nn)
    (sr2lnkrtTuNxMkT3 (15 * Rc.wr0.length + 30 * Rc.w0 + 200) (15 * Rc.wr1.length + 30 * Rc.w1 + 200)
      (15 * Rc.wr2.length + 30 * Rc.w2 + 200) Rc.Wm Rc.sg.sig_WnT Rc.Nn)

/-- The cardinality hypothesis of `toRK` (the `NSm` filter). -/
abbrev bldRX_cardNb (sg : Sr2lnkrtTuAsWP5aFree) (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (h : Sr2lnkrtTuHv) (wr0 wr1 wr2 : List ℕ)
    (Nn : ℕ) (xv κv bv lv k1 : ℕ → ℕ) (τ : ℕ) : ℕ :=
  ((Finset.range Nn).filter fun p => bldRM_NSm sg Λ ks dg h wr0 wr1 wr2 xv κv bv lv k1 τ p = true).card

/-- `BldRKNbR` from the shrunk record. -/
noncomputable def Sr2lnkrtTuAsASMBldRXKNbR.toRK
    {W : ℤ} {S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D : ℕ}
    {z : Sr2lnkrtTuSz} {Ds : List Sr2lnkrexE} {ex : ℕ → ℕ} {lim : Limits} {Pg : Program} {d E : ℕ} {μ0 : ℕ → ℤ} {hb p : ℕ}
    {Q : Sr2lnkrtTuAsTLFDat} {tau qf : ℕ → ℕ} {Λ : Sr2lnkrexrL} {ks dg : ℕ → ℕ} {Dm : ℕ}
    {Rc : Sr2lnkrtTuAsASMBldRMRec lim (bldRX_H B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) z tau Q Λ ks dg Dm} {Wn : ℕ}
    (R : Sr2lnkrtTuAsASMBldRXKNbR W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR z ex lim Q tau qf Λ ks dg Dm Rc Wn)
    (hv : sr2lnkrtTuAsTFBV z tau qf)
    (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 (bldRX_H B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) ks dg Dm)
    (hE : E = sr2lnkrtTuChAE B0 z) (hbv : ∀ τ, Q.bv qf τ ≤ 1)
    (pl : BldRXPl Pg p sr2lnkrtTuLayK (sr2lnkrtTuAsHSixE (sr2lnkrtTuNb6Body sr2lnkrtTuLayK Wn (sr2lnkrtTuAsWP5d_eT Rc.sg Λ) (sr2lnkrtTuAsWP5d_eE Rc.sg Λ) (sr2lnkrtTuAsWP5d_eP Rc.sg Λ) (sr2lnkrtTuNxRlB Rc.wr0 Rc.wr1 Rc.wr2 Λ Rc.sg.sig_WnT))))
    (hbe : sr2lnkrtTuAsHSixE (sr2lnkrtTuNb6Body sr2lnkrtTuLayK Wn (sr2lnkrtTuAsWP5d_eT Rc.sg Λ) (sr2lnkrtTuAsWP5d_eE Rc.sg Λ) (sr2lnkrtTuAsWP5d_eP Rc.sg Λ) (sr2lnkrtTuNxRlB Rc.wr0 Rc.wr1 Rc.wr2 Λ Rc.sg.sig_WnT)) ∈ Ds)
    (hcrc : ∀ τ < z.nT, 2 ^ bldRX_cardNb Rc.sg Λ ks dg (bldRX_H B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) Rc.wr0 Rc.wr1 Rc.wr2 Rc.Nn (Q.xv qf) (Q.κv qf) (Q.bv qf) (Q.lv qf) (Q.k1 qf) τ ≤ Zb)
    (hcnZ : ∀ j, Q.cn j ≤ Zb) :
    Sr2lnkrtTuAsASMBldRKNbR W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds ex lim Pg d E μ0 hb p Q tau qf Λ ks dg Dm where
  fp := pl.fp
  q := pl.q
  iDiv := pl.iDiv
  iPow := pl.iPow
  iLog := pl.iLog
  Wn := Wn
  Nn := Rc.Nn
  Cb := Rc.Nn
  R := Zb
  M := S + 4000 * Zb
  tT := sr2lnkrtTuAsASMT6_tT Rc.sg Λ ks Dm (bldRX_H B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) Rc.Nn
  tE := sr2lnkrtTuAsASMT6_tE Rc.sg Λ ks Dm (bldRX_H B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) Rc.Nn
  tP := sr2lnkrtTuAsASMT6_tP Rc.sg Λ ks Dm (bldRX_H B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) Rc.Nn
  tR := sr2lnkrtTuNxMkT3 (15 * Rc.wr0.length + 30 * Rc.w0 + 200) (15 * Rc.wr1.length + 30 * Rc.w1 + 200)
      (15 * Rc.wr2.length + 30 * Rc.w2 + 200) Rc.Wm Rc.sg.sig_WnT Rc.Nn
  Wm := R.Wm
  N2 := R.N2
  hMd1 := R.hMd1
  eT := sr2lnkrtTuAsWP5d_eT Rc.sg Λ
  eE := sr2lnkrtTuAsWP5d_eE Rc.sg Λ
  eP := sr2lnkrtTuAsWP5d_eP Rc.sg Λ
  eR := sr2lnkrtTuNxRlB Rc.wr0 Rc.wr1 Rc.wr2 Λ Rc.sg.sig_WnT
  hp := by rw [sr2lnkrtTuHvL_len]; exact pl.h.1
  hfp := pl.h.2.1
  hq := pl.h.2.2.1
  hdiv := pl.h.2.2.2.1
  hpow := pl.h.2.2.2.2.1
  hlog := pl.h.2.2.2.2.2
  hbe := hbe
  wd := fun τ i => (Q.dweV qf) (qf τ * z.nW + i)
  T := bldRX_mT Rc.sg Λ ks dg (bldRX_H B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) (Q.xv qf) (Q.κv qf)
  E' := bldRX_mE Rc.sg Λ ks dg (bldRX_H B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) (Q.κv qf)
  Pm := bldRX_mP Rc.sg Λ ks dg (bldRX_H B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) (Q.lv qf) (Q.k1 qf)
  Rm := bldRX_mR Rc.sg Λ ks (bldRX_H B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) Rc.wr0 Rc.wr1 Rc.wr2
  vT := bldRX_ind (bldRX_mT Rc.sg Λ ks dg (bldRX_H B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) (Q.xv qf) (Q.κv qf))
  vE := bldRX_ind (bldRX_mE Rc.sg Λ ks dg (bldRX_H B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) (Q.κv qf))
  vP := bldRX_ind (bldRX_mP Rc.sg Λ ks dg (bldRX_H B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) (Q.lv qf) (Q.k1 qf))
  vR := bldRX_ind (bldRX_mR Rc.sg Λ ks (bldRX_H B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) Rc.wr0 Rc.wr1 Rc.wr2)
  hwdv := fun _ _ _ _ => rfl
  hT0 := fun μ hx _ _ _ => by
    have hlay := bldRX_layNB B0 z
    have hK := (bldRM_lay B0 z).2.2.2
    have m := bldRX_hT0 Rc.sg Λ ks dg Dm (bldRX_H B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) (bldRX_H B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex).NO z.nT z.nW (sr2lnkrtTuXpV Q.cn fun _ => 1) C
      (sr2lnkrtTuLayNB B0 z) (z.nW * z.totN) (by rw [hE]; exact hlay) (by rw [hE]; exact hK)
      (Q.xv qf) (Q.κv qf) (Q.bv qf) (Q.lv qf) (Rc.NT qf hv) μ hx
    rw [bldRM_prefix4 (Q.bv qf) hbv (Q.xv qf) (Q.κv qf) (Q.lv qf)] at m
    exact m
  hE0 := fun μ hx _ _ _ => by
    have hlay := bldRX_layNB B0 z
    have hK := (bldRM_lay B0 z).2.2.2
    have m := bldRX_hE0 Rc.sg Λ ks dg Dm (bldRX_H B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) (bldRX_H B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex).NO z.nT z.nW (sr2lnkrtTuXpV Q.cn fun _ => 1) C
      (sr2lnkrtTuLayNB B0 z) (z.nW * z.totN) (by rw [hE]; exact hlay) (by rw [hE]; exact hK)
      (Q.xv qf) (Q.κv qf) (Q.bv qf) (Q.lv qf) (Rc.NE qf hv) μ hx
    rw [bldRM_prefix4 (Q.bv qf) hbv (Q.xv qf) (Q.κv qf) (Q.lv qf)] at m
    exact m
  hP6 := fun μ hx _ _ _ => by
    have hlay := bldRX_layNB B0 z
    have hK := (bldRM_lay B0 z).2.2.2
    have m := bldRX_hP6 Rc.sg Λ ks dg Dm (bldRX_H B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) (bldRX_H B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex).NO z.nT z.nW (sr2lnkrtTuXpV Q.cn fun _ => 1) C
      (sr2lnkrtTuLayNB B0 z) (z.nW * z.totN) (by rw [hE]; exact hlay) (by rw [hE]; exact hK)
      (Q.xv qf) (Q.κv qf) (Q.bv qf) (Q.lv qf) (fun τ => sr2lnkrtTuLayDWE B0 z + qf τ * z.nW) (Q.k1 qf) (Rc.NP qf hv) μ hx
    rw [bldRM_prefix (Q.bv qf) hbv (Q.xv qf) (Q.κv qf) (Q.lv qf) (fun τ => sr2lnkrtTuLayDWE B0 z + qf τ * z.nW) (Q.k1 qf)] at m
    exact m
  hR0 := fun μ hx _ _ _ => by
    have hlay := bldRX_layNB B0 z
    have hK := (bldRM_lay B0 z).2.2.2
    have m := bldRX_hR0 Rc.sg Λ ks dg Dm (bldRX_H B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) (bldRX_H B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex).NO z.nT z.nW (sr2lnkrtTuXpV Q.cn fun _ => 1) C
      (sr2lnkrtTuLayNB B0 z) (z.nW * z.totN) (by rw [hE]; exact hlay) (by rw [hE]; exact hK)
      (Q.xv qf) (Q.κv qf) (Q.bv qf) (Q.lv qf) Rc.wr0 Rc.wr1 Rc.wr2 (Rc.NR qf hv) μ hx
    rw [bldRM_prefix4 (Q.bv qf) hbv (Q.xv qf) (Q.κv qf) (Q.lv qf)] at m
    exact m
  hTv := fun _ _ _ _ => rfl
  hEv := fun _ _ _ _ => rfl
  hPv := fun _ _ _ _ => rfl
  hRv := fun _ _ _ _ => rfl
  hwm := R.hwm
  hCb := fun τ hτ => (Finset.card_filter_le _ _).trans (Finset.card_range _).le
  hρ := fun τ _ ρ hρ => bldRX_rho hcnZ τ ρ hρ
  htie0 := R.htie0
  htie1 := R.htie1


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-! # BLDRX d: the replacement residual `BldRXMu` / `BldRXRes` (= `BldRXFin`) for `BldRQMu7` / `BldRQRes7` and the composition `bldRX_toRQ7`

Prefix `bldRX_`. Agent BLDRX, 2026-12-24. Backups `/tmp/asmBLDRXbak/`.

`BldRXMu` = `BldRQMu7` with `k16 : BldRKWbR (45)` -> `BldRXKWbR` (6) and `k17 : BldRKNbR (51)` -> `BldRXKNbR` (6); extra parameters `Rc` (= `hb.Rc`) and `Wn` (design constant `sr2lnkreDn18WnC L nc`).
`BldRXRes` (same shape as `BldRQRes7`, extra parameter `Wn`): `hb : BldRQHb`, `mu`.
`bldRX_toRQ7 : BldRXRes -> BldRQRes7` (then `bldRQ_toRPK` as before).

## TABLE of the composition `bldRX_toRQ7` (inputs; all already in the BLDRPG/H context of `bldRPG_R0'`)
| input | source |
|---|---|
| `N : FNum` | `bldRPG_num H Tl hNe TF` |
| `hnl hlib hP` (placement) | `Des.hnl`/`hAD`, `bldG_place H` (`H.hin`, `Prefill.lookup`; `TP15H = TP14H .. (TP15FBody hb) (TP15BBody hb)` by `rfl`) |
| `he : HSixE (wb/nb) ∈ Tl.Ds` | `GDes.hDs I.nl 15/16` + `hAD` + design equations `hwbE hnbE` |
| `C` at the front header, `E = ChAE` | `GX_ctx_ex (bldRPG_C ..)` as in `bldRQ_toRQ5` |
| `hbv` | `bldRK_bb` |
| `hcrZ hcnZ` | `bldRK_cols` + `BldGQTie` (`bldG_Q0d_tie`) |
| `hcrc hcn-card` | `hb.hcr` / `hb.hcn` with `bldRX_pow_le` / `bldRX_pow_le'` |
DESIGN equations (stated for the `Rc` of `hb`, `rfl` for `BldA.fx` once `hb.Rc.sg = BldA.sg`, `wr_i = BldA.wr i`, `Dt.Λ = Λt`): `hwbE : fx.wb = Wb6Body K Wn (WP5d_eT sg Λ) (WP5d_eE sg Λ) (WP5d_eP sg Λ)`, `hnbE : fx.nb = Nb6Body K Wn .. (NxRlB wr0 wr1 wr2 Λ sg.sig_WnT)`.
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light Sr2lnkrexG

structure Sr2lnkrtTuAsASMBldRXMu (W : ℤ) (S : ℕ) (Zb : ℕ) (Ds : List Sr2lnkrexE) (lim : Limits) (P : Program) (d : ℕ) (pB : ℕ) (PB : ℕ) (D : ℕ) (B0 : ℕ) (E : ℕ) (z : Sr2lnkrtTuSz) (P0 : ℕ) (t : ℕ) (Kc : ℕ) (FR : ℕ) (nF : ℕ) (nB : ℕ) (PV : ℕ) (PA : ℕ) (SL : ℕ) (AO : ℕ) (nPv : ℕ) (EDGE : ℕ) (POOL : ℕ) (numR : ℕ) (numJ : ℕ) (nP : ℕ) (ex : ℕ → ℕ) (tau : ℕ → ℕ) (Q : Sr2lnkrtTuAsTLFDat) (hb : ℕ) (μ0 : ℕ → ℤ) (Tfr : ℕ) (sp : Sr2lnkrtTuAsHSpec) (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ)
    (ent : List IncFactor × ℕ) (Γ : Sr2lnklGeo ent) (Y : Sr2lnkdSplit Γ) (FTa FAa : Sr2lnkrexrF)
    (CD : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Sr2lnkrtTuAsTLFColD PB B0 E μ0 (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) Zb z.nT z.nE qf)
    (hE0 : sr2lnkrtTuChAE B0 (sr2lnkrtTuAsTP10z0 z) ≤ E) (vf jf a1f : ℕ → ℕ)
    (Rc : Sr2lnkrtTuAsASMBldRMRec lim (bldRX_H B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex) z tau Q Λ ks dg Dm) (Wn : ℕ) : Type where
  k15 : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Sr2lnkrtTuAsASMBldRQDweR W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds ex lim P (d + 1) E μ0 hb (hb + 4 + 3 * 14) Q tau qf vf jf a1f
  k16 : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Sr2lnkrtTuAsASMBldRXKWbR W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR z ex lim Q tau qf Λ ks dg Dm Rc Wn
  k17 : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Sr2lnkrtTuAsASMBldRXKNbR W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR z ex lim Q tau qf Λ ks dg Dm Rc Wn
  k18 : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Sr2lnkrtTuAsASMBldRKMkxR W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds ex lim P (d + 1) E μ0 hb (hb + 4 + 3 * 17) Q tau qf Λ ks dg Dm ent Γ Y
  k19 : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Sr2lnkrtTuAsASMBldRKMktR W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds ex lim P (d + 1) E μ0 hb (hb + 4 + 3 * 18) Q tau qf Λ ks dg Dm ent Γ Y FTa FAa


namespace Sr2lnkrtTuAsASMCase
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}
  {D : Sr2lnkrtTuAsASMDesign} {Ne' : ℕ}

structure BldRXRes (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (S0 : BldBStart I r μ' CLS nE nT) (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) (Wn : ℕ) : Type where
  hb : BldRQHb I.lim (A.sp I.nl) (rkH I nE CLS) (I.shape nE) U.tau Dt.Q0d Dt.Λ Dt.ks Dt.dg Dt.Dm
  mu : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), Sr2lnkrtTuAsASMBldRXMu (I.lim.word) (I.lim.space) (I.Zfront) (Tl.Ds) (I.lim) (I.P) (I.dp) ((Sr2lnkrtTuAsPrefill.entry I.hT I.tsz)) (I.PB) (I.RPGBnd) (I.B0) (sr2lnkrtTuChAE (I.B0) ((I.shape nE))) ((I.shape nE)) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) ((I.split.nFam I.steps)) ((I.split.nBlk I.steps)) ((I.geo.PV I.steps)) (I.PA) (((I.numJ) / (I.nP)) + 1) 2 (I.PA) (I.EDG) (I.POOL) ((I.fullQ nE)).numR (I.numJ) (I.nP) (sr2lnkrtTuAsTP13Ex0 (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1))) (U.tau) (Dt.Q0d) (I.hT) μ1 (Dt.Tfr) (A.sp I.nl) (Dt.Λ) (Dt.ks) (Dt.dg) (Dt.Dm) (sr2lnksEnt L (sr2lnkpN L nc) nc η I.N I.es) I.geo I.split (sr2lnkreFT L nc) (sr2lnkreFA L nc) (fun qf hv => bldRK_CD B H S0 U hnc hη μ1 hm qf hv rfl rfl rfl) (sr2lnkrtTuAsTP10_ChAE_le I.B0 (I.shape nE)) (fun i => rqVf U (i / (I.shape nE).nW)) (fun i => rqJf U (i / (I.shape nE).nW)) (fun i => rqA1 U (i / (I.shape nE).nW)) hb.Rc Wn



end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDRP2 d: pB-generic copies (`ModSr2LayNestedKindRamTuAsASMBldRP2d`)

Agent BLDRP2 (d). Generated by script from the listed decls with `Prefill.entry I.hT I.tsz` turned into the variable `pB`; see `ModSr2LayNestedKindRamTuAsASMBldRP2a` for the TABLE.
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

structure BldRP2XRes (pB : ℕ) (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (S0 : BldBStart I r μ' CLS nE nT) (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) (Wn : ℕ) : Type where
  hb : BldRQHb I.lim (A.sp I.nl) (rkH I nE CLS) (I.shape nE) U.tau Dt.Q0d Dt.Λ Dt.ks Dt.dg Dt.Dm
  mu : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), Sr2lnkrtTuAsASMBldRXMu (I.lim.word) (I.lim.space) (I.Zfront) (Tl.Ds) (I.lim) (I.P) (I.dp) pB (I.PB) (I.RPGBnd) (I.B0) (sr2lnkrtTuChAE (I.B0) ((I.shape nE))) ((I.shape nE)) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) ((I.split.nFam I.steps)) ((I.split.nBlk I.steps)) ((I.geo.PV I.steps)) (I.PA) (((I.numJ) / (I.nP)) + 1) 2 (I.PA) (I.EDG) (I.POOL) ((I.fullQ nE)).numR (I.numJ) (I.nP) (sr2lnkrtTuAsTP13Ex0 (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1))) (U.tau) (Dt.Q0d) (I.hT) μ1 (Dt.Tfr) (A.sp I.nl) (Dt.Λ) (Dt.ks) (Dt.dg) (Dt.Dm) (sr2lnksEnt L (sr2lnkpN L nc) nc η I.N I.es) I.geo I.split (sr2lnkreFT L nc) (sr2lnkreFA L nc) (fun qf hv => bldRK_CD B H S0 U hnc hη μ1 hm qf hv rfl rfl rfl) (sr2lnkrtTuAsTP10_ChAE_le I.B0 (I.shape nE)) (fun i => rqVf U (i / (I.shape nE).nW)) (fun i => rqJf U (i / (I.shape nE).nW)) (fun i => rqA1 U (i / (I.shape nE).nW)) hb.Rc Wn

def bldRP2_RX_toRQ7 {pB : ℕ} {B : I.Loaded r μ' CLS nE nT} {H : I.Ok} {S0 : BldBStart I r μ' CLS nE nT} {U : I.EdgeData μ' CLS nE nT}
    {Tl : Sr2lnkrtTuAsASMBldBTail D Ne'} {Dt : Sr2lnkrtTuAsASMBldBData} {hnc : 0 < nc} {hη : 0 < η} {Wn : ℕ}
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz)
    (hQc : Dt.Q0d = bldG_Q0d I (bldH_canon I U (H.nPv_eq hnc hη.le) tm) sz)
    (hΛ : Dt.Λ = sr2lnkrtTuAsASMΛt L)
    (hksT : ∀ g < L.nb, (Dt.ks g : ℤ) = (sr2lnkraPar L nc η 0 [] I.N I.es).getD (sr2lnkrmM L.nb + 32 + g) 0)
    (hdgT : ∀ i < I.split.nBlk I.steps * (I.split.nTag I.steps + I.split.nFam I.steps), Dt.dg i = (sr2lcDigits I.φ).getD i 0)
    (hDm : ∀ i < I.split.nBlk I.steps * (I.split.nTag I.steps + I.split.nFam I.steps), Dt.dg i ≤ Dt.Dm)
    (Des : Sr2lnkrtTuAsASMBldBDes L nc D Ne') (hAD : ∀ nl, A.sp nl = D.sp nl) (GDes : Sr2lnkrtTuAsASMBldGDes D Tl.Ds)
    (TF : BldBTailFacts I Tl r μ' CLS nE nT) (hNe : Ne' ≤ I.N)
    (R : BldRP2XRes pB B H U S0 Tl Dt hnc hη Wn)
    (hwbE : (A.sp I.nl).fx.wb = sr2lnkrtTuWb6Body sr2lnkrtTuLayK Wn (sr2lnkrtTuAsWP5d_eT R.hb.Rc.sg Dt.Λ)
      (sr2lnkrtTuAsWP5d_eE R.hb.Rc.sg Dt.Λ) (sr2lnkrtTuAsWP5d_eP R.hb.Rc.sg Dt.Λ))
    (hnbE : (A.sp I.nl).fx.nb = sr2lnkrtTuNb6Body sr2lnkrtTuLayK Wn (sr2lnkrtTuAsWP5d_eT R.hb.Rc.sg Dt.Λ)
      (sr2lnkrtTuAsWP5d_eE R.hb.Rc.sg Dt.Λ) (sr2lnkrtTuAsWP5d_eP R.hb.Rc.sg Dt.Λ)
      (sr2lnkrtTuNxRlB R.hb.Rc.wr0 R.hb.Rc.wr1 R.hb.Rc.wr2 Dt.Λ R.hb.Rc.sg.sig_WnT)) :
    BldRP2QRes7 pB B H U S0 Tl Dt hnc hη where
  hb := R.hb
  mu := fun μ1 hm => by
    let K := R.hb
    have hbv := bldRK_bb H hnc hη U tm sz Dt.Q0d hQc
    have hQ : BldGQTie I Dt.Q0d := by rw [hQc]; exact bldG_Q0d_tie _ _ _
    have cols := bldRK_cols H hnc hη nE
    have hcrZ : ∀ j, Dt.Q0d.cr j ≤ I.Zfront := fun j => by rw [hQ.cr]; exact cols.1 j
    have hcnZ : ∀ j, Dt.Q0d.cn j ≤ I.Zfront := fun j => by rw [hQ.cn]; exact cols.2.1 j
    have C1 := sr2lnkrtTuAsGX_ctx_ex (bldRPG_C H S0 Dt hΛ hksT μ1 hm (h := sr2lnkrtTuLayHv I.B0 (I.shape nE) I.RPGPh I.steps I.geo.Kc I.FR (I.split.nFam I.steps) (I.split.nBlk I.steps)
        (I.geo.PV I.steps) I.PA (I.numJ / I.nP + 1) 2 I.PA I.EDG I.POOL (I.fullQ nE).numR) rfl
        (bldRM_CA B H Dt hΛ hksT hdgT hDm μ1 hm nE))
      (sr2lnkrtTuAsTP13Ex0 (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1)))
    have hpl := bldG_place H
    have hnl : I.nl = (A.sp I.nl).nl := by
      have := Des.hnl I.nl; rw [← hAD I.nl] at this; exact this.symm
    have N := bldRPG_num H Tl hNe TF
    have heW : sr2lnkrtTuAsHSixE (sr2lnkrtTuWb6Body sr2lnkrtTuLayK Wn (sr2lnkrtTuAsWP5d_eT R.hb.Rc.sg Dt.Λ)
        (sr2lnkrtTuAsWP5d_eE R.hb.Rc.sg Dt.Λ) (sr2lnkrtTuAsWP5d_eP R.hb.Rc.sg Dt.Λ)) ∈ Tl.Ds := by
      have := GDes.hDs I.nl 15 (by norm_num) (hl := sr2lnkrtTuLayK) (e := sr2lnkrtTuAsHSixE (D.sp I.nl).fx.wb) rfl
      rw [← hAD I.nl, hwbE] at this; exact this
    have heN : sr2lnkrtTuAsHSixE (sr2lnkrtTuNb6Body sr2lnkrtTuLayK Wn (sr2lnkrtTuAsWP5d_eT R.hb.Rc.sg Dt.Λ)
        (sr2lnkrtTuAsWP5d_eE R.hb.Rc.sg Dt.Λ) (sr2lnkrtTuAsWP5d_eP R.hb.Rc.sg Dt.Λ)
        (sr2lnkrtTuNxRlB R.hb.Rc.wr0 R.hb.Rc.wr1 R.hb.Rc.wr2 Dt.Λ R.hb.Rc.sg.sig_WnT)) ∈ Tl.Ds := by
      have := GDes.hDs I.nl 16 (by norm_num) (hl := sr2lnkrtTuLayK) (e := sr2lnkrtTuAsHSixE (D.sp I.nl).fx.nb) rfl
      rw [← hAD I.nl, hnbE] at this; exact this
    have plW := bldRX_pl (bldRX_placeWb N (A.sp I.nl) I.hT hnl hpl.1 (F := sr2lnkrtTuAsTP15FBody I.hT)
      (B := sr2lnkrtTuAsTP15BBody I.hT) (fun j hj => hpl.2 j hj) hwbE heW)
    have plN := bldRX_pl (bldRX_placeNb N (A.sp I.nl) I.hT hnl hpl.1 (F := sr2lnkrtTuAsTP15FBody I.hT)
      (B := sr2lnkrtTuAsTP15BBody I.hT) (fun j hj => hpl.2 j hj) hnbE heN)
    exact
      { k15 := (R.mu μ1 hm).k15
        k16 := fun qf hv => ((R.mu μ1 hm).k16 qf hv).toRK hv C1 rfl (hbv qf) plW heW
          (fun τ hτ => bldRX_pow_le (K.hcr qf hv τ hτ) (hcrZ τ)) hcrZ
        k17 := fun qf hv => ((R.mu μ1 hm).k17 qf hv).toRK hv C1 rfl (hbv qf) plN heN
          (fun τ hτ => bldRX_pow_le' (K.hcn qf hv τ hτ) (hcnZ τ)) hcnZ
        k18 := (R.mu μ1 hm).k18
        k19 := (R.mu μ1 hm).k19 }

def bldRP2_toRPK {pB : ℕ} {B : I.Loaded r μ' CLS nE nT} {H : I.Ok} {S0 : BldBStart I r μ' CLS nE nT} {U : I.EdgeData μ' CLS nE nT}
    {Tl : Sr2lnkrtTuAsASMBldBTail D Ne'} {Dt : Sr2lnkrtTuAsASMBldBData} {hnc : 0 < nc} {hη : 0 < η} {Wn : ℕ}
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz)
    (hQc : Dt.Q0d = bldG_Q0d I (bldH_canon I U (H.nPv_eq hnc hη.le) tm) sz)
    (hΛ : Dt.Λ = sr2lnkrtTuAsASMΛt L)
    (hksT : ∀ g < L.nb, (Dt.ks g : ℤ) = (sr2lnkraPar L nc η 0 [] I.N I.es).getD (sr2lnkrmM L.nb + 32 + g) 0)
    (hdgT : ∀ i < I.split.nBlk I.steps * (I.split.nTag I.steps + I.split.nFam I.steps), Dt.dg i = (sr2lcDigits I.φ).getD i 0)
    (hDm : ∀ i < I.split.nBlk I.steps * (I.split.nTag I.steps + I.split.nFam I.steps), Dt.dg i ≤ Dt.Dm)
    (hks : Dt.ks = I.geo.ks)
    (htmT : ∀ qf κ g, tm.mkT qf κ g = sr2lnktMk I.split I.steps κ g)
    (des : BldRKDes L nc Dt.Λ (A.sp I.nl).fx) (tt : BldRKTimes I Dt.Λ Dt.ks Dt.Q0d)
    (Des : Sr2lnkrtTuAsASMBldBDes L nc D Ne') (hAD : ∀ nl, A.sp nl = D.sp nl) (GDes : Sr2lnkrtTuAsASMBldGDes D Tl.Ds)
    (TF : BldBTailFacts I Tl r μ' CLS nE nT) (hNe : Ne' ≤ I.N)
    (R : BldRP2XRes pB B H U S0 Tl Dt hnc hη Wn)
    (hwbE : (A.sp I.nl).fx.wb = sr2lnkrtTuWb6Body sr2lnkrtTuLayK Wn (sr2lnkrtTuAsWP5d_eT R.hb.Rc.sg Dt.Λ)
      (sr2lnkrtTuAsWP5d_eE R.hb.Rc.sg Dt.Λ) (sr2lnkrtTuAsWP5d_eP R.hb.Rc.sg Dt.Λ))
    (hnbE : (A.sp I.nl).fx.nb = sr2lnkrtTuNb6Body sr2lnkrtTuLayK Wn (sr2lnkrtTuAsWP5d_eT R.hb.Rc.sg Dt.Λ)
      (sr2lnkrtTuAsWP5d_eE R.hb.Rc.sg Dt.Λ) (sr2lnkrtTuAsWP5d_eP R.hb.Rc.sg Dt.Λ)
      (sr2lnkrtTuNxRlB R.hb.Rc.wr0 R.hb.Rc.wr1 R.hb.Rc.wr2 Dt.Λ R.hb.Rc.sg.sig_WnT)) :
    BldRP2KRes pB B H U Tl Dt hnc hη :=
  bldRP2_RQ_toRPK tm sz hQc hΛ hksT hdgT hDm hks htmT des tt
    (bldRP2_RX_toRQ7 tm sz hQc hΛ hksT hdgT hDm Des hAD GDes TF hNe R hwbE hnbE)

end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDRS a: `BldRORes'` (saved-tables `B6M`) and `bldRO_O'`/`bldRO_hdn'` (`ModSr2LayNestedKindRamTuAsASMBldRSa`)

Agent BLDRS, 2026-12-24. New names only (`roG roDone roDoneIB BldRORes' bldRO_O' bldRO_hdn'`). Backups `/tmp/asmBLDRSbak/`. Wires `sr2lnkrtTuAsASMBldRO_B6M` (RMg) into the Case-level record.

## TABLE of `BldRORes'` (field -> B6M hypothesis / producer / what changed vs `BldRORes`)
| field | B6M hyp | producer / status |
|---|---|---|
| `hex` | `hex` | as before (`bldRPG_R0'` `hex`) |
| `R0` | `R0` | as `BldRORes.R0` but the program slot `pB1 := WP1pB I.hT` (NOT `entry`: B6M forces `pB1 = WP1pB hT` by `hpB1`, because `R0/R1` carry `hbody : P[pB1] = TP14BBody` and `P[entry] = Prefill.body`); `bldRPG_R0'` is stated at `entry`, so a copy at `WP1pB` is needed (only the type argument changes) |
| `R1` | `R1` | `Sr2lnkrtTuAsASMBldRPHTyM` (RMf, saved `Mfr'`) with THREE changed slots: `pB := WP1pB I.hT`, `doneIB := roDone` (= `bldRM_done`, the list WITHOUT the NL table), `Tb := TBr` (own time field); `bldRPH_R1bM` fixes `pB := entry`, `doneIB := Dt.doneIB`, `Tb := Dt.Tb`, so it needs a copy at these slots (proof is parametric in them) |
| `lam nl` | (data of `R1`, `hl`, `hn`) | CHOICE: tag/NL table values; `nl` is also the NL table `ys` of `IB` |
| `hd0` | `hsub` | CHANGED (BLDRA; = `bldRG_pin`, with `Dt.rclB Dt.vofB` as in RAg; canonical `Dt := bldRB_Dt`): `Dt.done0 = roDone` = `bldRM_done` = `BldI_done0 ++ [REP] ++ B4Tabs` (no NL); `hsub` is then trivial |
| `hdnT` | (for `hdn`) | NEW: the REP and `S2B4Tabs` tables end `≤ ChAE` (the chain `bldRO_hdn_of_chain` covers only the 19 front stages); producer: layout (BLDRA) |
| `hdIB'` | -- | CHOICE `Dt.doneIB := roDoneIB` = `bldRM_doneIB g nl ..` (`labels g nl :: bldRM_done`); replaces `hdIB` (`ys` is now `nl`) |
| `IB` | `ib` | `BldIIb` at `done := Dt.doneIB`, `ys := nl`; `hmx` from `bldRM_mem_cr`, `hmy` from `bldRM_mem_nl'` with `hlabY hgnT` |
| `hlabY hgnT` | (for `hmy`) | `labelA g = (fullQ nE).nlA` (`hlab` of `bldRL_*`), `g.nT = (shape nE).nT` (`rfl`/BLDRL) |
| `hTib` | `ib` | as before |
| `pLam TL TN TBr` | data | `pLam := Prefill.first hT tsz`, `TL := KT ..` (RLa `hTL`), `TN := KT ..`, `TBr` = time of the B call (R1's `Tb`) |
| `hl` `hn` | `hl hn` | `bldRL_hl`, `bldRL_hn` (RLa) |
| `ha`, `hlE` | NOT fields | derived from `bldRD_ha` (BldRDb, `Tight.ibFits`) in `bldRO_O'` (extra args `T hset hF`); `ha` is also the `BldRWRes.ha` for `bldRW_hf`: `bldRO_ha'` |
| `ht` | `ht` | `240 + TL + TN + TBr ≤ Dt.Tb` (the stage time `Dt.Tb` is the OUT's `T`) |
`hpB1` is `rfl` (not a field). `hp` is at `pB := entry`.
DERIVED: `O` (`bldRO_O'`, `BldROOutTy` exactly: `Mt := WP8Mt (rpfMfr) PB Bnd B0 liveEnd Dt.doneIB` after `rw hdIB'`) and `hdn` (`bldRO_hdn'`).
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

/-- The B-call header `g` of the run. -/
abbrev roG (I : Sr2lnkrtTuAsASMCase A) (nE CLS : ℕ) : Sr2lnkrtTuHv :=
  bldRM_gB I.B0 (I.shape nE) I.RPGPh I.steps I.geo.Kc I.FR (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) I.PA
    I.numJ I.nP I.EDG I.POOL (I.fullQ nE).numR I.N nE CLS (I.split.nTag I.steps) (L.np - 1)

/-- The R1-level done list (no NL table). -/
abbrev roDone (I : Sr2lnkrtTuAsASMCase A) (nE CLS : ℕ) (U : I.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData) : List Sr2lnkrtTuChATab :=
  bldRM_done I.B0 (I.shape nE) (I.roHx nE CLS) I.hT Dt.Q0d
    (sr2lnkrtTuAsASMBldI_qfc U.tau (I.shape nE).nE (I.shape nE).nT) I.bldBoff I.bldBpj Dt.rclB Dt.vofB Dt.inv0 Dt.jofv

/-- The IB-level done list `labels g nl :: done`. -/
abbrev roDoneIB (I : Sr2lnkrtTuAsASMCase A) (nE CLS : ℕ) (U : I.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData) (nl : ℕ → ℕ) : List Sr2lnkrtTuChATab :=
  bldRM_doneIB (I.roG nE CLS) nl I.B0 (I.shape nE) (I.roHx nE CLS) I.hT Dt.Q0d
    (sr2lnkrtTuAsASMBldI_qfc U.tau (I.shape nE).nE (I.shape nE).nT) I.bldBoff I.bldBpj Dt.rclB Dt.vofB Dt.inv0 Dt.jofv

/-- **THE ONE RESIDUAL of `O` at the saved-tables types.** See the TABLE. -/
structure BldRORes' (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type where
  hex : ∀ i < 64, ((sr2lnkrtTuAsTP13Ex0 (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1)) i : ℕ) : ℤ) ≤ I.lim.word
  R0 : Sr2lnkrtTuAsASMS7R0Res (I.lim.word) (I.lim.space) (I.Zfront) (Tl.Ds) (I.lim) (I.P) (I.dp) (sr2lnkrtTuAsWP1pB I.hT) (I.PB) (I.RPGBnd) (I.B0) (sr2lnkrtTuChAE (I.B0) ((I.shape nE))) ((I.shape nE)) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) ((I.split.nFam I.steps)) ((I.split.nBlk I.steps)) ((I.geo.PV I.steps)) (I.PA) (((I.numJ) / (I.nP)) + 1) 2 (I.PA) (I.EDG) (I.POOL) ((I.fullQ nE)).numR (I.numJ) (I.nP) (sr2lnkrtTuAsTP13Ex0 (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1))) (U.tau) (Dt.Q0d) (I.hT) (Dt.Tfr) (I.RPGMfr μ') (sr2lnkrtTuAsASMR1Mb (I.RPGMfr μ') (I.PB) (I.RPGBnd) (I.B0) (sr2lnkrtTuChAE (I.B0) ((I.shape nE))) ((I.shape nE)) (sr2lnkrtTuLayHv (I.B0) ((I.shape nE)) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) ((I.split.nFam I.steps)) ((I.split.nBlk I.steps)) ((I.geo.PV I.steps)) (I.PA) (((I.numJ) / (I.nP)) + 1) 2 (I.PA) (I.EDG) (I.POOL) ((I.fullQ nE)).numR) (U.tau) (Dt.Q0d))
  lam : ℕ → ℕ
  nl : ℕ → ℕ
  TBr : ℕ
  R1 : Sr2lnkrtTuAsASMBldRPHTyM (g := I.roG nE CLS) (lam := lam) (nl := nl) (W := I.lim.word) (S := I.lim.space) (Zb := I.Zfront) (Ds := Tl.Ds) I.lim I.P I.dp (sr2lnkrtTuAsWP1pB I.hT) I.PB I.RPGBnd I.B0 I.liveEnd (I.shape nE) I.RPGPh I.steps I.geo.Kc I.FR (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) I.PA I.EDG I.POOL I.numJ I.nP I.N nE CLS (I.split.nTag I.steps) (L.np - 1) U.tau Dt.Q0d I.hT (I.mem μ') I.scr sr2lnkrtTuAsWP3Dpv (I.fullQ nE) (I.fullU nE) (I.roDone nE CLS U Dt) Dt.done0 nT (sr2lnkrtTuAsWP1pIB I.hT) Dt.Tfr TBr Dt.Tib (bldBpl B H U Dt).CRa S L hk hL nc om η I.N I.es hnc hη.le I.numI I.w I.inst
  hd0 : Dt.done0 = I.roDone nE CLS U Dt
  hdnT : ∀ t ∈ [(sr2lnkrtTuLayREP I.B0 (I.shape nE), (I.shape nE).nT, sr2lnkrtTuAsASMBldI_qfc U.tau (I.shape nE).nE (I.shape nE).nT)] ++
      sr2lnkrtTuAsASMS2B4Tabs I.B0 (I.shape nE) (I.roHx nE CLS) I.bldBoff I.bldBpj Dt.rclB Dt.vofB Dt.inv0 Dt.jofv,
    t.1 + t.2.1 ≤ sr2lnkrtTuChAE I.B0 (I.shape nE)
  hdIB' : Dt.doneIB = I.roDoneIB nE CLS U Dt nl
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

/-- `ha` at the B-call header `roG` (from `bldRD_ha` at `bldBh`; `ex 37` goes through `lamB = ChAE`). -/
theorem bldRO_ha' (T : I.Tight nE) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hnc : 0 < nc) (hη : 0 < η) (nl : ℕ → ℕ) :
    Sr2lnkrtTuAsPrefill.later (sr2lnkrtTuChAE I.B0 (I.shape nE)) I.liveEnd
      (Sr2lnkrtTuAsPrefill.labels (I.roG nE CLS) nl) := by
  have h := bldRD_ha T H U hset hF hnc hη (sr2lnkrtTuChAID I.B0 (I.shape nE)) nl (CLS := CLS)
  have h5 : (I.fullQ nE).lamB = sr2lnkrtTuChAE I.B0 (I.shape nE) := by
    change (I.fullQ nE).End + (5 * (I.fullQ nE).nT + 2) = _
    rw [sr2lnkrtTuChAE_eq]; rfl
  have e37 : (I.bldBh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))).ex 37 = (I.fullQ nE).lamB := rfl
  have e1 : (I.bldBh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))).ex 1 = nE := rfl
  have eg : (I.bldBh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))).nTg = (I.fullQ nE).nTg := rfl
  have en : (I.bldBh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))).nT = (I.fullQ nE).nT := rfl
  have t1 : (I.roG nE CLS).ex 37 = sr2lnkrtTuChAE I.B0 (I.shape nE) := rfl
  have t2 : (I.roG nE CLS).ex 1 = nE := rfl
  have t3 : (I.roG nE CLS).nTg = (I.fullQ nE).nTg := rfl
  have t4 : (I.roG nE CLS).nT = (I.fullQ nE).nT := rfl
  unfold Sr2lnkrtTuAsPrefill.later Sr2lnkrtTuAsPrefill.labels Sr2lnkrtTuAsPrefill.labelA at h ⊢
  simp only [e37, e1, eg, en] at h
  simp only [t1, t2, t3, t4]
  rw [h5] at h
  exact h



end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDRP2 e: R0/R1 at `pB := WP1pB I.hT` for `BldRORes'` (`ModSr2LayNestedKindRamTuAsASMBldRP2e`)

Agent BLDRP2 (e). TABLE (all in `Sr2lnkrtTuAsASMCase`, generic copy names; `pB` is a variable everywhere, nothing in the chain uses `P[pB]` semantically):
| name | file | original | change |
|---|---|---|---|
| `BldRP2GMu2 BldRP2GRes BldRP2KRes bldRP2_mu2 bldRP2_R0' bldRP2_R1bM` | RP2a | `BldRPGMu2 BldRPGRes BldRPKRes bldRPG_mu2 bldRPG_R0' bldRPH_R1bM` (RPGa/b/c, RMf) | `entry` -> variable `pB`; `bldRP2_R1bM` also `doneIB Tb` variables (were `Dt.doneIB Dt.Tb`) |
| `BldRP2RKRes..4 bldRP2_RK_toRPK/toRK/toRK2/toRK3` | RP2b | `BldRKRes..4 bldRK_toRPK..` (RKa-d) | same |
| `BldRP2QRes5..7 bldRP2_RQ_toRK4/toRQ5/toRQ6/toRPK` | RP2c | RQa, RQb, RQe | same |
| `BldRP2XRes bldRP2_RX_toRQ7 bldRP2_toRPK` | RP2d | RXd, RXe (`bldRX_toRPK`) | same: `bldRP2_toRPK : BldRP2XRes pB .. -> BldRP2KRes pB ..` |
| `bldRP2_R0W` | here | `bldRPG_R0'` | `pB := WP1pB I.hT`: exactly the `R0` field of `BldRORes'` (checked by `bldRP2_chk0`) |
| `bldRP2_R1W` | here | `bldRPH_R1bM` | `pB := WP1pB I.hT`, `doneIB := roDone`, `Tb := TBr`: exactly the `R1` field of `BldRORes'` (`bldRP2_chk1`) |
`BldRP2XRes WP1pB ..` is the residual: it replaces `BldRXRes` (all other residual inputs unchanged).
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

def bldRP2_R0W (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η)
    (S0 : BldBStart I r μ' CLS nE nT) (TF : BldBTailFacts I Tl r μ' CLS nE nT)
    (Des : Sr2lnkrtTuAsASMBldBDes L nc D Ne') (hAD : ∀ nl, A.sp nl = D.sp nl)
    (GDes : Sr2lnkrtTuAsASMBldGDes D Tl.Ds) (hQ : BldGQTie I Dt.Q0d)
    (hNe : Ne' ≤ I.N)
    (hex : ∀ i < 64, ((sr2lnkrtTuAsTP13Ex0 (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1)) i : ℕ) : ℤ) ≤ I.lim.word)
    (hΛ : Dt.Λ = sr2lnkrtTuAsASMΛt L)
    (hksT : ∀ g < L.nb, (Dt.ks g : ℤ) = (sr2lnkraPar L nc η 0 [] I.N I.es).getD (sr2lnkrmM L.nb + 32 + g) 0)
    (Rg : BldRP2GRes (sr2lnkrtTuAsWP1pB I.hT) B H U Tl Dt hnc hη) (Rk : BldRP2KRes (sr2lnkrtTuAsWP1pB I.hT) B H U Tl Dt hnc hη) :
    Sr2lnkrtTuAsASMS7R0Res (I.lim.word) (I.lim.space) (I.Zfront) (Tl.Ds) (I.lim) (I.P) (I.dp) (sr2lnkrtTuAsWP1pB I.hT) (I.PB) (I.RPGBnd) (I.B0) (sr2lnkrtTuChAE (I.B0) ((I.shape nE))) ((I.shape nE)) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) ((I.split.nFam I.steps)) ((I.split.nBlk I.steps)) ((I.geo.PV I.steps)) (I.PA) (((I.numJ) / (I.nP)) + 1) 2 (I.PA) (I.EDG) (I.POOL) ((I.fullQ nE)).numR (I.numJ) (I.nP) (sr2lnkrtTuAsTP13Ex0 (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1))) (U.tau) (Dt.Q0d) (I.hT) (Dt.Tfr) (I.RPGMfr μ') (sr2lnkrtTuAsASMR1Mb (I.RPGMfr μ') (I.PB) (I.RPGBnd) (I.B0) (sr2lnkrtTuChAE (I.B0) ((I.shape nE))) ((I.shape nE)) (sr2lnkrtTuLayHv (I.B0) ((I.shape nE)) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) ((I.split.nFam I.steps)) ((I.split.nBlk I.steps)) ((I.geo.PV I.steps)) (I.PA) (((I.numJ) / (I.nP)) + 1) 2 (I.PA) (I.EDG) (I.POOL) ((I.fullQ nE)).numR) (U.tau) (Dt.Q0d)) :=
  bldRP2_R0' (pB := (sr2lnkrtTuAsWP1pB I.hT)) B H U Tl Dt hnc hη S0 TF Des hAD GDes hQ hNe hex hΛ hksT Rg Rk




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
# BLDLOC d: memory-class interface `BldLOCMf` and primed `C`, `CA` (`ModSr2LayNestedKindRamTuAsASMBldLOCd`)

Agent BLDLOC, 2026-12-24.  Backups `/tmp/asmBLDLOCbak/`.
## TABLE
| item | statement | status |
|---|---|---|
| `BldLOCMf I μ' nE Mf` | the two cell facts every proved producer uses from `RPGMfr`: `ag` (cells `< PB` off `[ChAE, liveEnd)` equal `I.mem μ'`) and `cp` (copy block `Ph + j = mem (PB + j)`) | structure (Prop) |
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

structure BldLOCMf (I : Sr2lnkrtTuAsASMCase A) (μ' : ℕ → ℤ) (nE : ℕ) (Mf : (ℕ → ℤ) → Prop) : Prop where
  ag : ∀ μ1, Mf μ1 → ∀ a, a < I.PB → (a < sr2lnkrtTuChAE I.B0 (I.shape nE) ∨ I.liveEnd ≤ a) → μ1 a = I.mem μ' a
  cp : ∀ μ1, Mf μ1 → ∀ j < sr2lnkrmNp L.nb 0, μ1 (I.RPGPh + j) = I.mem μ' (I.PB + j)

theorem bldLOC_Mf_rpg (nE : ℕ) : BldLOCMf I μ' nE (I.RPGMfr μ') where
  ag := fun μ1 hm a ha _ => by
    have hS : I.PB ≤ I.scr := Nat.le_add_right _ _
    have hPh : I.RPGPh = I.PB + I.RPGBnd := rfl
    exact hm.1 a (.inl (ha.trans_le hS)) (fun h => by have := h.1; omega)
  cp := fun μ1 hm j hj => hm.2 j hj

theorem bldLOC_Mf_saved (nE : ℕ) (hLE : I.liveEnd ≤ I.PB) {g : Sr2lnkrtTuHv} {lam nl : ℕ → ℕ} :
    BldLOCMf I μ' nE (Sr2lnkrtTuAsPrefill.saved (I.RPGMfr μ') (sr2lnkrtTuChAE I.B0 (I.shape nE)) I.liveEnd
      (Sr2lnkrtTuAsPrefill.tags g lam) (Sr2lnkrtTuAsPrefill.labels g nl)) where
  ag := fun μ1 hm a ha h2 => by
    obtain ⟨μ1', hm', hag⟩ := hm.1
    rw [hag a (by omega)]
    exact (bldLOC_Mf_rpg nE).ag μ1' hm' a ha h2
  cp := fun μ1 hm j hj => by
    obtain ⟨μ1', hm', hag⟩ := hm.1
    have hPh : I.RPGPh = I.PB + I.RPGBnd := rfl
    rw [hag _ (Or.inr (by omega))]
    exact hm'.2 j hj

theorem bldLOC_C (H : I.Ok) (S0 : BldBStart I r μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData)
    (hΛ : Dt.Λ = sr2lnkrtTuAsASMΛt L)
    (hksT : ∀ g < L.nb, (Dt.ks g : ℤ) = (sr2lnkraPar L nc η 0 [] I.N I.es).getD (sr2lnkrmM L.nb + 32 + g) 0)
    {Mf : (ℕ → ℤ) → Prop} (μ1 : ℕ → ℤ) (hm : Mf μ1) (hMf : BldLOCMf I μ' nE Mf) {h : Sr2lnkrtTuHv} (hP : h.P = I.RPGPh)
    (CA : Sr2lnkrtTuAsASMRPGCAt I.lim.space I.PB I.RPGBnd I.B0 (sr2lnkrtTuChAE I.B0 (I.shape nE)) μ1 h Dt.Λ Dt.ks Dt.dg Dt.Dm) :
    Sr2lnkrtTuCtx Dt.Λ I.lim.word I.lim.space I.PB I.RPGBnd I.B0 (sr2lnkrtTuChAE I.B0 (I.shape nE)) μ1 h Dt.ks Dt.dg Dt.Dm := by
  have hnp := sr2lnkrtTuAsASMCpy_kOff_G L.nb
  have hPh : I.RPGPh = I.PB + I.RPGBnd := rfl
  have hks : ∀ g < Dt.Λ.G, μ1 (h.P + (Dt.Λ.kOff + g)) = Dt.ks g := by
    intro g hg
    rw [hΛ] at hg ⊢
    change g < L.nb at hg
    have hj : sr2lnkrmM L.nb + 32 + g < sr2lnkrmNp L.nb 0 := by omega
    rw [hP]
    have e1 := hMf.cp μ1 hm (sr2lnkrmM L.nb + 32 + g) hj
    change μ1 (I.RPGPh + (sr2lnkrmM L.nb + 32 + g)) = _
    rw [e1]
    have e2 : I.mem μ' (I.PB + (sr2lnkrmM L.nb + 32 + g)) = I.μ (I.PB + (sr2lnkrmM L.nb + 32 + g)) := by
      unfold mem sr2lnkrtTuAsTP16Mem
      rw [if_pos ⟨Nat.le_add_right _ _, by omega⟩]
    rw [e2, sr2lnkrf_seg_get H.hseg (i := sr2lnkrmM L.nb + 32 + g) (by simp [sr2lnkraPar, sr2lnkrqPar_length]; omega)]
    exact (hksT g hg).symm
  have hks' := hks
  have hkS := (sr2lnkrtTuAsASMCpy_kS (QE.need η) (sr2lnkrtTuAsWP4eS L nc η + 6) (sr2lnkrtTuAsASMWideK L nc om η)
    I.ps I.PB L.nb I.D I.lim.space rfl H.hlim)
  have hSW : (I.lim.space : ℤ) ≤ I.lim.word := by
    have := H.hwide
    rw [H.hlim]
    exact le_trans (by exact_mod_cast Nat.le_add_right _ _) this
  have hEPB : sr2lnkrtTuChAE I.B0 (I.shape nE) ≤ I.PB :=
    S0.hEge.trans (S0.hlay.2.le.trans (by unfold EDG; omega))
  have hBE : I.B0 ≤ sr2lnkrtTuChAE I.B0 (I.shape nE) := by have := sr2lnkrtTuAsF_lay_le I.B0 (I.shape nE); omega
  have hR : Sr2lnkrtTuFmR Dt.Λ I.lim.word I.lim.space I.PB I.RPGBnd μ1 h.P h.Kc Dt.ks := by
    refine ⟨hks, ?_, ?_, CA.Kc0, CA.ksle, hSW⟩
    · rw [hP, hΛ]; exact hkS.1
    · rw [hP, hPh]
  refine ⟨hR, CA.F, CA.hnB, Or.inl (by rw [hP, hPh]; omega), CA.extF, ?_, ?_, ?_, hBE, hEPB⟩
  · rw [hΛ]; rfl
  · rw [hΛ]; rfl
  · rw [hΛ]; rfl


theorem bldLOC_CA (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (Dt : Sr2lnkrtTuAsASMBldBData)
    (hΛ : Dt.Λ = sr2lnkrtTuAsASMΛt L)
    (hksT : ∀ g < L.nb, (Dt.ks g : ℤ) = (sr2lnkraPar L nc η 0 [] I.N I.es).getD (sr2lnkrmM L.nb + 32 + g) 0)
    (hdgT : ∀ i < I.split.nBlk I.steps * (I.split.nTag I.steps + I.split.nFam I.steps),
      Dt.dg i = (sr2lcDigits I.φ).getD i 0)
    (hDm : ∀ i < I.split.nBlk I.steps * (I.split.nTag I.steps + I.split.nFam I.steps), Dt.dg i ≤ Dt.Dm)
    {Mf : (ℕ → ℤ) → Prop} (μ1 : ℕ → ℤ) (hm : Mf μ1) (hMf : BldLOCMf I μ' nE Mf) :
    Sr2lnkrtTuAsASMRPGCAt I.lim.space I.PB I.RPGBnd I.B0 (sr2lnkrtTuChAE I.B0 (I.shape nE)) μ1
      (sr2lnkrtTuLayHv I.B0 (I.shape nE) I.RPGPh I.steps I.geo.Kc I.FR (I.split.nFam I.steps) (I.split.nBlk I.steps)
        (I.geo.PV I.steps) I.PA (I.numJ / I.nP + 1) 2 I.PA I.EDG I.POOL (I.fullQ nE).numR) Dt.Λ Dt.ks Dt.dg Dt.Dm := by
  have hd := B.header I.q0 I.q0_ok
  unfold Hdr at hd
  have hnd := bldRM_nd (I := I)
  have hfr := H.hfr
  rw [hnd] at hfr
  refine ⟨?_, ?_, ?_, hd.hKc0, ?_⟩
  · show Sr2lnkrtTuNxFr I.lim.space I.PB I.RPGBnd μ1 I.FR (I.split.nTag I.steps) (I.split.nFam I.steps) (I.split.nBlk I.steps) Dt.dg Dt.Dm
    have hPBt := hd.hPBt
    have hbE := hd.hbE
    have hEDG := hd.hEDGe
    have hlim := H.hlim
    have hlen : (sr2lcDigits I.φ).length = I.split.nBlk I.steps * (I.split.nTag I.steps + I.split.nFam I.steps) := by
      rw [← hnd]; exact List.length_ofFn
    refine ⟨Or.inl (by omega), by omega, ?_, fun i hi => hDm i hi⟩
    intro i hi
    have hi' : i < (sr2lcDigits I.φ).length := by omega
    have hS : I.PB ≤ I.scr := Nat.le_add_right _ _
    have hPh : I.RPGPh = I.PB + I.RPGBnd := rfl
    have hlt : I.FR + i < I.PB := by omega
    have hB0' : I.TUP ≤ I.B0 := by unfold B0; omega
    have hLay := sr2lnkrtTuAsF_lay_le I.B0 (I.shape nE)
    have hFRC : I.FR + i < sr2lnkrtTuChAE I.B0 (I.shape nE) := by omega
    rw [hMf.ag μ1 hm _ hlt (Or.inl hFRC)]
    have e1 := hd.hmem (I.FR + i) (by omega) (by omega)
    rw [e1, H.hdig i hi', hdgT i hi]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
  · rw [hΛ]
    show I.split.nBlk I.steps = I.steps * L.nb * I.geo.Kc
    have hG := sr2lnks_G L (sr2lnkpN L nc) nc η I.N I.es
    change I.steps * sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η I.N I.es) * I.geo.Kc = _
    rw [hG]
  · refine Or.inr ?_
    have hB0 : I.TUP ≤ I.B0 := by unfold B0; omega
    change I.FR + I.split.nBlk I.steps * (I.split.nTag I.steps + I.split.nFam I.steps) ≤ I.B0
    omega
  · intro g hg
    rw [hΛ] at hg
    change g < L.nb at hg
    have hnp := sr2lnkrtTuAsASMCpy_kOff_G L.nb
    have hj : sr2lnkrmM L.nb + 32 + g < sr2lnkrmNp L.nb 0 := by omega
    have e2 : I.mem μ' (I.PB + (sr2lnkrmM L.nb + 32 + g)) = I.μ (I.PB + (sr2lnkrmM L.nb + 32 + g)) := by
      unfold mem sr2lnkrtTuAsTP16Mem
      rw [if_pos ⟨Nat.le_add_right _ _, by omega⟩]
    have e3 := hd.hks g hg
    have e4 : (Dt.ks g : ℤ) = ((I.geo.ks g : ℕ) : ℤ) := by
      rw [hksT g hg, ← sr2lnkrf_seg_get H.hseg (i := sr2lnkrmM L.nb + 32 + g) (by simp [sr2lnkraPar, sr2lnkrqPar_length]; omega)]
      rw [← e2]
      have := e3
      rw [show I.PB + (sr2lnkrmM L.nb + 32 + g) = I.PB + (sr2lnkrmM L.nb + 32 + g) from rfl] at this
      exact this
    have e5 : Dt.ks g = I.geo.ks g := by exact_mod_cast e4
    rw [e5]
    exact hd.hksle g hg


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
# BLDLOC e: primed `colSrc`, `CD`, `dweFacts` (`ModSr2LayNestedKindRamTuAsASMBldLOCe`)

Agent BLDLOC, 2026-12-24.  Backups `/tmp/asmBLDLOCbak/`.
## TABLE (copies; the class `Mf` is a parameter, cell facts via `BldLOCMf`)
| item | original | change |
|---|---|---|
| `bldLOC_liveE` | (new) `ChAE <= liveEnd` | from `S0.hEge` |
| `bldLOC_colSrc` | `bldRK_colSrc` | `bldRK_ag hm` -> `hMf.ag` with explicit `Or`: edge cells `>= EDG > liveEnd`, pool cells `< TUP <= B0 <= ChAE` |
| `bldLOC_CD` | `bldRK_CD` | calls `bldLOC_colSrc` |
| `bldLOC_dweFacts` | `bldRQ_dweFacts` | `key` hypothesis `x < B0 ∨ liveEnd <= x` (all uses are edge/pool cells) |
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

theorem bldLOC_liveE (I : Sr2lnkrtTuAsASMCase A) (nE : ℕ) (S0 : BldBStart I r μ' CLS nE nT) :
    sr2lnkrtTuChAE I.B0 (I.shape nE) ≤ I.liveEnd := by
  have := S0.hEge
  have := S0.hlay.2
  unfold liveEnd; omega

theorem bldLOC_colSrc (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (S0 : BldBStart I r μ' CLS nE nT)
    (U : I.EdgeData μ' CLS nE nT) {Mf : (ℕ → ℤ) → Prop} (μ1 : ℕ → ℤ) (hm : Mf μ1) (hMf : BldLOCMf I μ' nE Mf) (qf : ℕ → ℕ)
    (hv : sr2lnkrtTuAsTFBV (I.shape nE) U.tau qf) {h : Sr2lnkrtTuHv}
    (h1 : h.nT = (I.shape nE).nT) (h2 : h.EDGE = I.EDG) (h3 : h.POOL = I.POOL) :
    Sr2lnkrtTuColSrc I.PB I.B0 (sr2lnkrtTuChAE I.B0 (I.shape nE)) μ1 h qf (rkJf U qf) (rkAf U qf) (rkA1 U qf) := by
  have hEPB := B.i_hEDGPB
  have hTE := B.hTE
  have hE : sr2lnkrtTuChAE I.B0 (I.shape nE) ≤ I.EDG := S0.hEge.trans (S0.hlay.2.le)
  have hB0 : I.TUP ≤ I.B0 := by unfold B0; omega
  have hq : ∀ i < h.nT, qf i < nE := fun i hi => (hv.1 i (h1 ▸ hi)).1
  have hq' : ∀ i < h.nT, qf i < U.lst.length := fun i hi => (hq i hi).trans_le U.hlen.symm.le
  have hx : ∀ i (hi : i < h.nT), U.lst[qf i]'(hq' i hi) = U.xq (qf i) := by
    intro i hi
    exact Option.some.inj ((List.getElem?_eq_getElem (hq' i hi)).symm.trans (U.i_hxq _ (hq' i hi)))
  have hcell : ∀ i < h.nT, ∀ k, k ≤ 3 → I.EDG + 1 + 5 * qf i + k < I.PB := by
    intro i hi k hk
    have := (sr2lnkrtTuAsASMT5_cell_lt U.i_Loc U.i_hLst (qf i) (hq' i hi)).trans_le U.i_hEND
    omega
  have hpool : ∀ i < h.nT, I.POOL + rkJf U qf i < I.TUP := by
    intro i hi
    have := H.pre.pool_below
    have := (U.xq (qf i)).2.1.isLt
    unfold rkJf; omega
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · have e : h.EDGE + (qf i * 5 + 2) = I.EDG + 1 + 5 * qf i + 1 := by rw [h2]; omega
    rw [e, hMf.ag μ1 hm _ (by have := hcell i hi 1 (by omega); omega) (Or.inr (by unfold liveEnd; omega))]
    have := (U.i_hLst.2.2.2 (qf i) (hq' i hi)).2.1
    rw [this, hx i hi]; rfl
  · have e : h.EDGE + (qf i * 5 + 4) = I.EDG + 1 + 5 * qf i + 3 := by rw [h2]; omega
    rw [e, hMf.ag μ1 hm _ (by have := hcell i hi 3 (by omega); omega) (Or.inr (by unfold liveEnd; omega))]
    have := (U.i_hLst.2.2.2 (qf i) (hq' i hi)).2.2.2.1
    rw [this, hx i hi]; rfl
  · rw [h3, hMf.ag μ1 hm _ (by have := hpool i hi; omega) (Or.inl (by have := hpool i hi; have := sr2lnkrtTuAsF_lay_le I.B0 (I.shape nE); omega))]
    have := B.i_hPoolIn H (U.xq (qf i)).2.1
    rw [show I.POOL + rkJf U qf i = I.POOL + (U.xq (qf i)).2.1.val from rfl, this]; rfl
  · have e : h.EDGE + (qf i * 5 + 2) = I.EDG + 1 + 5 * qf i + 1 := by rw [h2]; omega
    have := hcell i hi 1 (by omega)
    exact ⟨Or.inr (by rw [e]; omega), by rw [e]; omega⟩
  · have e : h.EDGE + (qf i * 5 + 4) = I.EDG + 1 + 5 * qf i + 3 := by rw [h2]; omega
    have := hcell i hi 3 (by omega)
    exact ⟨Or.inr (by rw [e]; omega), by rw [e]; omega⟩
  · have := hpool i hi
    rw [h3]; exact ⟨Or.inl (by omega), by omega⟩


def bldLOC_CD (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (S0 : BldBStart I r μ' CLS nE nT)
    (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η) {Mf : (ℕ → ℤ) → Prop} (μ1 : ℕ → ℤ) (hm : Mf μ1) (hMf : BldLOCMf I μ' nE Mf) (qf : ℕ → ℕ)
    (hv : sr2lnkrtTuAsTFBV (I.shape nE) U.tau qf) {h : Sr2lnkrtTuHv}
    (h1 : h.nT = (I.shape nE).nT) (h2 : h.EDGE = I.EDG) (h3 : h.POOL = I.POOL) :
    Sr2lnkrtTuAsTLFColD I.PB I.B0 (sr2lnkrtTuChAE I.B0 (I.shape nE)) μ1 h I.Zfront (I.shape nE).nT (I.shape nE).nE qf where
  jf := rkJf U qf
  af := rkAf U qf
  a1f := rkA1 U qf
  hjf := fun i _ => by
    have F := H.frontAt (nE := nE) (B0 := I.B0) (FTl := []) (OTl := []) hnc hη
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    have := (U.xq (qf i)).2.1.isLt
    have hA := bldRK_arith (bldRK_M2 (I := I) (om := om) H hnc (η := η))
    unfold rkJf Zfront
    have hj := F.znJ
    generalize I.N ^ sr2lnkrtTuAsTSK L nc om η = M at *
    omega
  haf := fun i _ => by
    have F := H.frontAt (nE := nE) (B0 := I.B0) (FTl := []) (OTl := []) hnc hη
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    have := (U.xq (qf i)).2.2.2.isLt
    have hPv : I.fam.nPv ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η := (H.nPv_eq hnc hη.le).trans_le F.znPv
    have hA := bldRK_arith (bldRK_M2 (I := I) (om := om) H hnc (η := η))
    unfold rkAf Zfront
    generalize I.N ^ sr2lnkrtTuAsTSK L nc om η = M at *
    omega
  ha1 := fun i _ => by
    have F := H.frontAt (nE := nE) (B0 := I.B0) (FTl := []) (OTl := []) hnc hη
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    have := (I.π (U.xq (qf i)).2.1).isLt
    have hPA := (H.nP_lt_PA hnc hη.le)
    have hA := bldRK_arith (bldRK_M2 (I := I) (om := om) H hnc (η := η))
    have hPv := F.znPv
    unfold rkA1 Zfront
    generalize I.N ^ sr2lnkrtTuAsTSK L nc om η = M at *
    omega
  src := bldLOC_colSrc B H S0 U μ1 hm hMf qf hv h1 h2 h3


theorem bldLOC_dweFacts (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (S0 : BldBStart I r μ' CLS nE nT)
    (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η) {Mf : (ℕ → ℤ) → Prop} (μ1 : ℕ → ℤ) (hm : Mf μ1) (hMf : BldLOCMf I μ' nE Mf) :
    BldRQDweFacts I.PB I.RPGBnd I.B0 (sr2lnkrtTuChAE I.B0 (I.shape nE)) μ1 I.Zfront I.EDG I.POOL (I.shape nE)
      (fun i => rqVf U (i / (I.shape nE).nW)) (fun i => rqJf U (i / (I.shape nE).nW)) (fun i => rqA1 U (i / (I.shape nE).nW)) := by
  have hEPB := B.i_hEDGPB
  have hTE := B.hTE
  have hE : sr2lnkrtTuChAE I.B0 (I.shape nE) ≤ I.EDG := S0.hEge.trans (S0.hlay.2.le)
  have hB0 : I.TUP ≤ I.B0 := by unfold B0; omega
  have F := H.frontAt (nE := nE) (B0 := I.B0) (FTl := []) (OTl := []) hnc hη
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  have hA := bldRK_arith (bldRK_M2 (I := I) (om := om) H hnc (η := η))
  have hPA := (H.nP_lt_PA hnc hη.le)
  have hPv : I.PA ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η := F.znPv
  have hnE : (I.shape nE).nE = nE := rfl
  have hlay : sr2lnkrtTuLayDWE I.B0 (I.shape nE) + (I.shape nE).nE * (I.shape nE).nW ≤ sr2lnkrtTuChAE I.B0 (I.shape nE) ∧
      I.B0 + sr2lnkrtTuLayK ≤ sr2lnkrtTuChAE I.B0 (I.shape nE) ∧ I.B0 ≤ sr2lnkrtTuLayDWE I.B0 (I.shape nE) := by
    have := (bldRM_lay I.B0 (I.shape nE)).2.2.2
    refine ⟨?_, this, ?_⟩
    · simp only [sr2lnkrtTuChAE, sr2lnkrtTuChAONES, sr2lnkrtTuChACJ, sr2lnkrtTuChACN, sr2lnkrtTuChACR,
        sr2lnkrtTuChAID, sr2lnkrtTuLayEnd, sr2lnkrtTuLayJOF, sr2lnkrtTuLayINV, sr2lnkrtTuLayVOF,
        sr2lnkrtTuLayRCL, sr2lnkrtTuLayMKX, sr2lnkrtTuLayMKT, sr2lnkrtTuLayNB, sr2lnkrtTuLayWB, sr2lnkrtTuLayDWE,
        sr2lnkrtTuLayCk1, sr2lnkrtTuLayCd, sr2lnkrtTuLayCl, sr2lnkrtTuLayCb, sr2lnkrtTuLayCk, sr2lnkrtTuLayCx,
        sr2lnkrtTuLayREP, sr2lnkrtTuLayOJ, sr2lnkrtTuLayON, sr2lnkrtTuLayOW, sr2lnkrtTuLayH, sr2lnkrtTuLayK]
      generalize (I.shape nE).nE * (I.shape nE).nW = a
      generalize (I.shape nE).nW * (I.shape nE).totW = b
      generalize (I.shape nE).nW * (I.shape nE).totN = c
      generalize (I.shape nE).nI * (I.shape nE).totW = d
      omega
    · simp only [sr2lnkrtTuLayDWE, sr2lnkrtTuLayCk1, sr2lnkrtTuLayCd, sr2lnkrtTuLayCl, sr2lnkrtTuLayCb, sr2lnkrtTuLayCk, sr2lnkrtTuLayCx,
        sr2lnkrtTuLayREP, sr2lnkrtTuLayOJ, sr2lnkrtTuLayON, sr2lnkrtTuLayOW, sr2lnkrtTuLayH, sr2lnkrtTuLayK]
      omega
  -- per-edge facts
  have hed : ∀ i < (I.shape nE).nE * (I.shape nE).nW, i / (I.shape nE).nW < U.lst.length := by
    intro i hi
    rw [U.hlen]
    exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hi)
  have hcell : ∀ e (he : e < U.lst.length), ∀ k, k ≤ 3 → I.EDG + 1 + 5 * e + k < I.PB := by
    intro e he k hk
    have := (sr2lnkrtTuAsASMT5_cell_lt U.i_Loc U.i_hLst e he).trans_le U.i_hEND
    omega
  have hpool : ∀ e (he : e < U.lst.length), I.POOL + (U.lst[e]).2.1.val < I.TUP := by
    intro e he
    have := H.pre.pool_below
    have := (U.lst[e]).2.1.isLt
    omega
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun μ hx => ?_⟩
  · have he := hed i hi
    have := hcell _ he 0 (by omega)
    refine ⟨by omega, Or.inr (by omega), Or.inr (by omega)⟩
  · have he := hed i hi
    have := hcell _ he 1 (by omega)
    refine ⟨by omega, Or.inr (by omega), Or.inr (by omega)⟩
  · have he := hed i hi
    have := hpool _ he
    rw [rqJf_eq U he]
    refine ⟨by omega, Or.inl (by omega), Or.inl (by omega)⟩
  · have he := hed i hi
    show rqVf U _ ≤ _
    rw [rqVf_eq U he]
    have := (U.lst[i / (I.shape nE).nW]).1.isLt
    have hR : I.numR ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η := F.znR
    unfold Zfront
    generalize I.N ^ sr2lnkrtTuAsTSK L nc om η = M at *
    omega
  · have he := hed i hi
    show rqJf U _ ≤ _
    rw [rqJf_eq U he]
    have := (U.lst[i / (I.shape nE).nW]).2.1.isLt
    have hJ := F.znJ
    unfold Zfront
    generalize I.N ^ sr2lnkrtTuAsTSK L nc om η = M at *
    omega
  · have he := hed i hi
    show rqA1 U _ ≤ _
    rw [rqA1_eq U he]
    have := (I.π (U.lst[i / (I.shape nE).nW]).2.1).isLt
    unfold Zfront
    generalize I.N ^ sr2lnkrtTuAsTSK L nc om η = M at *
    omega
  · have key : ∀ x, x < I.PB → (x < I.B0 ∨ I.liveEnd ≤ x) → μ x = I.mem μ' x := by
      intro x h1 h2
      rw [hx x (Or.inl h1) (by rcases h2 with h2 | h2
                               · exact Or.inl h2
                               · exact Or.inr (by have := hE; have := (bldLOC_liveE I nE S0); omega))]
      exact hMf.ag μ1 hm x h1 (by rcases h2 with h2 | h2
                                  · exact Or.inl (by have := sr2lnkrtTuAsF_lay_le I.B0 (I.shape nE); omega)
                                  · exact Or.inr h2)
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · have he := hed i hi
      have hc := hcell _ he 0 (by omega)
      have e : I.EDG + (i / (I.shape nE).nW * 5 + 1) = I.EDG + 1 + 5 * (i / (I.shape nE).nW) := by omega
      show μ (I.EDG + _) = ((rqVf U _ : ℕ) : ℤ)
      rw [e, key _ (by omega) (Or.inr (by unfold liveEnd; omega)), rqVf_eq U he]
      have := (U.i_hLst.2.2.2 _ he).1
      rw [this]
    · have he := hed i hi
      have hc := hcell _ he 1 (by omega)
      have e : I.EDG + (i / (I.shape nE).nW * 5 + 2) = I.EDG + 1 + 5 * (i / (I.shape nE).nW) + 1 := by omega
      show μ (I.EDG + _) = ((rqJf U _ : ℕ) : ℤ)
      rw [e, key _ (by omega) (Or.inr (by unfold liveEnd; omega)), rqJf_eq U he]
      have := (U.i_hLst.2.2.2 _ he).2.1
      rw [this]
    · have he := hed i hi
      have hp := hpool _ he
      show μ (I.POOL + rqJf U _) = ((rqA1 U _ : ℕ) : ℤ)
      rw [rqJf_eq U he, key _ (by omega) (Or.inl (by omega)), rqA1_eq U he]
      have := B.i_hPoolIn H (U.lst[i / (I.shape nE).nW]).2.1
      rw [this]


end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDLOC f: chain copy 1 at ex := ExB: `GRes KRes mu2` and the RK plumbing (`ModSr2LayNestedKindRamTuAsASMBldLOCf`)

Agent BLDLOC, 2026-12-24.
Substitution: `I.RPGMfr μ' μ1 -> Mf μ1`; `BldRP2*Res pB -> BldLOC*Res Mf hMf pB`; `bldRP2_* -> bldLOC2_*`; `bldRPG_C/bldRM_CA/bldRK_CD/bldRQ_dweFacts` -> `bldLOC_C/_CA/_CD/_dweFacts` (+ `hMf` after `hm`).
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


def rkHB (I : Sr2lnkrtTuAsASMCase A) (nE CLS : ℕ) : Sr2lnkrtTuHv :=
  sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv (I.B0) ((I.shape nE)) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) ((I.split.nFam I.steps)) ((I.split.nBlk I.steps)) ((I.geo.PV I.steps)) (I.PA) (((I.numJ) / (I.nP)) + 1) 2 (I.PA) (I.EDG) (I.POOL) ((I.fullQ nE)).numR)
    (sr2lnkrtTuAsTP13ExB (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1)) (sr2lnkrtTuChAE (I.B0) ((I.shape nE))))

def rkH0B (I : Sr2lnkrtTuAsASMCase A) (nE CLS : ℕ) : Sr2lnkrtTuHv :=
  sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv (I.B0) (sr2lnkrtTuAsTP10z0 (I.shape nE)) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) ((I.split.nFam I.steps)) ((I.split.nBlk I.steps)) ((I.geo.PV I.steps)) (I.PA) (((I.numJ) / (I.nP)) + 1) 2 (I.PA) (I.EDG) (I.POOL) ((I.fullQ nE)).numR)
    (sr2lnkrtTuAsTP13ExB (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1)) (sr2lnkrtTuChAE (I.B0) ((I.shape nE))))
abbrev BldLOCGMu2 (pB : ℕ) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (μ1 : ℕ → ℤ) : Type :=
  Sr2lnkrtTuAsASMBldGMu2 (I.lim.word) (I.lim.space) (I.Zfront) (Tl.Ds) (I.lim) (I.P) (I.dp) pB (I.PB) (I.RPGBnd) (I.B0) (sr2lnkrtTuChAE (I.B0) ((I.shape nE))) ((I.shape nE)) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) ((I.split.nFam I.steps)) ((I.split.nBlk I.steps)) ((I.geo.PV I.steps)) (I.PA) (((I.numJ) / (I.nP)) + 1) 2 (I.PA) (I.EDG) (I.POOL) ((I.fullQ nE)).numR (I.numJ) (I.nP) (sr2lnkrtTuAsTP13ExB (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1)) (sr2lnkrtTuChAE (I.B0) ((I.shape nE)))) (U.tau) (Dt.Q0d) (I.hT) μ1 (Dt.Tfr) (A.sp I.nl) (Dt.Λ) (Dt.ks) (Dt.dg) (Dt.Dm)

structure BldLOCGRes (Mf : (ℕ → ℤ) → Prop) (hMf : BldLOCMf I μ' nE Mf) (pB : ℕ) (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type where
  mu : ∀ μ1 : ℕ → ℤ, Mf μ1 → Sr2lnkrtTuAsASMBldRPGMuR (I.lim.word) (I.lim.space) (I.Zfront) (Tl.Ds) (I.lim) (I.P) (I.dp) pB (I.PB) (I.RPGBnd) (I.B0) (sr2lnkrtTuChAE (I.B0) ((I.shape nE))) ((I.shape nE)) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) ((I.split.nFam I.steps)) ((I.split.nBlk I.steps)) ((I.geo.PV I.steps)) (I.PA) (((I.numJ) / (I.nP)) + 1) 2 (I.PA) (I.EDG) (I.POOL) ((I.fullQ nE)).numR (I.numJ) (I.nP) (sr2lnkrtTuAsTP13ExB (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1)) (sr2lnkrtTuChAE (I.B0) ((I.shape nE)))) (U.tau) (Dt.Q0d) (I.hT) μ1 (Dt.Tfr) (A.sp I.nl) (Dt.Λ) (Dt.ks) (Dt.dg) (Dt.Dm)

structure BldLOCKRes (Mf : (ℕ → ℤ) → Prop) (hMf : BldLOCMf I μ' nE Mf) (pB : ℕ) (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type where
  mu : ∀ μ1 : ℕ → ℤ, Mf μ1 → Sr2lnkrtTuAsASMBldKMu (I.lim.word) (I.lim.space) (I.Zfront) (Tl.Ds) (I.lim) (I.P) (I.dp) pB (I.PB) (I.RPGBnd) (I.B0) (sr2lnkrtTuChAE (I.B0) ((I.shape nE))) ((I.shape nE)) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) ((I.split.nFam I.steps)) ((I.split.nBlk I.steps)) ((I.geo.PV I.steps)) (I.PA) (((I.numJ) / (I.nP)) + 1) 2 (I.PA) (I.EDG) (I.POOL) ((I.fullQ nE)).numR (I.numJ) (I.nP) (sr2lnkrtTuAsTP13ExB (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1)) (sr2lnkrtTuChAE (I.B0) ((I.shape nE)))) (U.tau) (Dt.Q0d) (I.hT) μ1 (Dt.Tfr) (A.sp I.nl) (Dt.Λ) (Dt.ks) (Dt.dg) (Dt.Dm) (sr2lnkrtTuAsTP10_ChAE_le I.B0 (I.shape nE))

def bldLOC2_mu2 {Mf : (ℕ → ℤ) → Prop} {hMf : BldLOCMf I μ' nE Mf} {pB : ℕ} {B : I.Loaded r μ' CLS nE nT} {H : I.Ok} {U : I.EdgeData μ' CLS nE nT}
    {Tl : Sr2lnkrtTuAsASMBldBTail D Ne'} {Dt : Sr2lnkrtTuAsASMBldBData} {hnc : 0 < nc} {hη : 0 < η}
    (H' : I.Ok) (S0 : BldBStart I r μ' CLS nE nT) (TF : BldBTailFacts I Tl r μ' CLS nE nT) (hNe : Ne' ≤ I.N)
    (hex : ∀ i < 64, ((sr2lnkrtTuAsTP13ExB (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1)) (sr2lnkrtTuChAE (I.B0) ((I.shape nE))) i : ℕ) : ℤ) ≤ I.lim.word)
    (hΛ : Dt.Λ = sr2lnkrtTuAsASMΛt L)
    (hksT : ∀ g < L.nb, (Dt.ks g : ℤ) = (sr2lnkraPar L nc η 0 [] I.N I.es).getD (sr2lnkrmM L.nb + 32 + g) 0)
    (Rg : BldLOCGRes Mf hMf pB B H U Tl Dt hnc hη) (Rk : BldLOCKRes Mf hMf pB B H U Tl Dt hnc hη)
    (μ1 : ℕ → ℤ) (hm : Mf μ1) : BldLOCGMu2 pB U Tl Dt μ1 :=
  let M := Rg.mu μ1 hm
  let C := bldLOC_C H' S0 Dt hΛ hksT μ1 hm hMf (by rfl) M.CA
  let K := Rk.mu μ1 hm
  let r01 := sr2lnkrtTuAsASMBldK_R0R1_gen rfl K
  let h := sr2lnkrtTuAsASMBldK_h15_19_gen hex (bldRPG_num H' Tl hNe TF) rfl rfl rfl (bldG_hd4 H') rfl rfl C K
  { C := C, R0 := r01.1, R1 := r01.2, h15 := h.1, h16 := h.2.1, h17 := h.2.2.1, h18 := h.2.2.2.1, h19 := h.2.2.2.2,
    hprov := M.hprov, hT := M.hT }


structure BldLOCRKRes (Mf : (ℕ → ℤ) → Prop) (hMf : BldLOCMf I μ' nE Mf) (pB : ℕ) (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type where
  mu : ∀ μ1 : ℕ → ℤ, Mf μ1 → Sr2lnkrtTuAsASMBldRKMu (I.lim.word) (I.lim.space) (I.Zfront) (Tl.Ds) (I.lim) (I.P) (I.dp) pB (I.PB) (I.RPGBnd) (I.B0) (sr2lnkrtTuChAE (I.B0) ((I.shape nE))) ((I.shape nE)) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) ((I.split.nFam I.steps)) ((I.split.nBlk I.steps)) ((I.geo.PV I.steps)) (I.PA) (((I.numJ) / (I.nP)) + 1) 2 (I.PA) (I.EDG) (I.POOL) ((I.fullQ nE)).numR (I.numJ) (I.nP) (sr2lnkrtTuAsTP13ExB (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1)) (sr2lnkrtTuChAE (I.B0) ((I.shape nE)))) (U.tau) (Dt.Q0d) (I.hT) μ1 (Dt.Tfr) (A.sp I.nl) (Dt.Λ) (Dt.ks) (Dt.dg) (Dt.Dm) (sr2lnkrtTuAsTP10_ChAE_le I.B0 (I.shape nE))

def bldLOC2_RK_toRPK {Mf : (ℕ → ℤ) → Prop} {hMf : BldLOCMf I μ' nE Mf} {pB : ℕ} {B : I.Loaded r μ' CLS nE nT} {H : I.Ok} {U : I.EdgeData μ' CLS nE nT}
    {Tl : Sr2lnkrtTuAsASMBldBTail D Ne'} {Dt : Sr2lnkrtTuAsASMBldBData} {hnc : 0 < nc} {hη : 0 < η}
    (S0 : BldBStart I r μ' CLS nE nT) (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz)
    (hQc : Dt.Q0d = bldG_Q0d I (bldH_canon I U (H.nPv_eq hnc hη.le) tm) sz)
    (R : BldLOCRKRes Mf hMf pB B H U Tl Dt hnc hη) : BldLOCKRes Mf hMf pB B H U Tl Dt hnc hη where
  mu := fun μ1 hm =>
    have hT : BldGQTie I Dt.Q0d := by rw [hQc]; exact bldG_Q0d_tie _ _ _
    have c := bldRK_cols H hnc hη nE
    have s := bldRK_sums H hnc hη nE Dt.Q0d hT
    have d := bldRK_dec H hnc hη U tm sz Dt.Q0d hQc
    (R.mu μ1 hm).toKMu d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2
      (fun j => by rw [hT.cr]; exact c.1 j) (fun j => by rw [hT.cn]; exact c.2.1 j) (fun j => by rw [hT.cj]; exact c.2.2 j)
      s.1 s.2.1 s.2.2 (by rw [hT.cr]; rfl) (by rw [hT.cn]; rfl) (bldRK_hdZ H S0 U) (bldRK_bb H hnc hη U tm sz Dt.Q0d hQc)

structure BldLOCRKRes2 (Mf : (ℕ → ℤ) → Prop) (hMf : BldLOCMf I μ' nE Mf) (pB : ℕ) (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (S0 : BldBStart I r μ' CLS nE nT) (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type where
  mu : ∀ (μ1 : ℕ → ℤ) (hm : Mf μ1), Sr2lnkrtTuAsASMBldRKMu2 (I.lim.word) (I.lim.space) (I.Zfront) (Tl.Ds) (I.lim) (I.P) (I.dp) pB (I.PB) (I.RPGBnd) (I.B0) (sr2lnkrtTuChAE (I.B0) ((I.shape nE))) ((I.shape nE)) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) ((I.split.nFam I.steps)) ((I.split.nBlk I.steps)) ((I.geo.PV I.steps)) (I.PA) (((I.numJ) / (I.nP)) + 1) 2 (I.PA) (I.EDG) (I.POOL) ((I.fullQ nE)).numR (I.numJ) (I.nP) (sr2lnkrtTuAsTP13ExB (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1)) (sr2lnkrtTuChAE (I.B0) ((I.shape nE)))) (U.tau) (Dt.Q0d) (I.hT) μ1 (Dt.Tfr) (A.sp I.nl) (Dt.Λ) (Dt.ks) (Dt.dg) (Dt.Dm) (fun qf hv => bldLOC_CD B H S0 U hnc hη μ1 hm hMf qf hv rfl rfl rfl) (sr2lnkrtTuAsTP10_ChAE_le I.B0 (I.shape nE))

def bldLOC2_RK_toRK {Mf : (ℕ → ℤ) → Prop} {hMf : BldLOCMf I μ' nE Mf} {pB : ℕ} {B : I.Loaded r μ' CLS nE nT} {H : I.Ok} {S0 : BldBStart I r μ' CLS nE nT} {U : I.EdgeData μ' CLS nE nT}
    {Tl : Sr2lnkrtTuAsASMBldBTail D Ne'} {Dt : Sr2lnkrtTuAsASMBldBData} {hnc : 0 < nc} {hη : 0 < η}
    (R : BldLOCRKRes2 Mf hMf pB B H U S0 Tl Dt hnc hη) : BldLOCRKRes Mf hMf pB B H U Tl Dt hnc hη where
  mu := fun μ1 hm => (R.mu μ1 hm).toMu

structure BldLOCRKRes3 (Mf : (ℕ → ℤ) → Prop) (hMf : BldLOCMf I μ' nE Mf) (pB : ℕ) (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (S0 : BldBStart I r μ' CLS nE nT) (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type where
  mu : ∀ (μ1 : ℕ → ℤ) (hm : Mf μ1), Sr2lnkrtTuAsASMBldRKMu3 (I.lim.word) (I.lim.space) (I.Zfront) (Tl.Ds) (I.lim) (I.P) (I.dp) pB (I.PB) (I.RPGBnd) (I.B0) (sr2lnkrtTuChAE (I.B0) ((I.shape nE))) ((I.shape nE)) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) ((I.split.nFam I.steps)) ((I.split.nBlk I.steps)) ((I.geo.PV I.steps)) (I.PA) (((I.numJ) / (I.nP)) + 1) 2 (I.PA) (I.EDG) (I.POOL) ((I.fullQ nE)).numR (I.numJ) (I.nP) (sr2lnkrtTuAsTP13ExB (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1)) (sr2lnkrtTuChAE (I.B0) ((I.shape nE)))) (U.tau) (Dt.Q0d) (I.hT) μ1 (Dt.Tfr) (A.sp I.nl) (Dt.Λ) (Dt.ks) (Dt.dg) (Dt.Dm) (sr2lnksEnt L (sr2lnkpN L nc) nc η I.N I.es) I.geo I.split (sr2lnkreFT L nc) (sr2lnkreFA L nc) (fun qf hv => bldLOC_CD B H S0 U hnc hη μ1 hm hMf qf hv rfl rfl rfl) (sr2lnkrtTuAsTP10_ChAE_le I.B0 (I.shape nE))

def bldLOC2_RK_toRK2 {Mf : (ℕ → ℤ) → Prop} {hMf : BldLOCMf I μ' nE Mf} {pB : ℕ} {B : I.Loaded r μ' CLS nE nT} {H : I.Ok} {S0 : BldBStart I r μ' CLS nE nT} {U : I.EdgeData μ' CLS nE nT}
    {Tl : Sr2lnkrtTuAsASMBldBTail D Ne'} {Dt : Sr2lnkrtTuAsASMBldBData} {hnc : 0 < nc} {hη : 0 < η}
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz)
    (hQc : Dt.Q0d = bldG_Q0d I (bldH_canon I U (H.nPv_eq hnc hη.le) tm) sz)
    (htmT : ∀ qf κ g, tm.mkT qf κ g = sr2lnktMk I.split I.steps κ g)
    (hG : Dt.Λ.G = (sr2lnkreΛ L).G) (hks : Dt.ks = I.geo.ks)
    (R : BldLOCRKRes3 Mf hMf pB B H U S0 Tl Dt hnc hη) : BldLOCRKRes2 Mf hMf pB B H U S0 Tl Dt hnc hη where
  mu := fun μ1 hm => (R.mu μ1 hm).toMu2
    (rk_hbA hk hL nc om η I.N I.es Dt.Λ hG I.steps I.geo.Kc Dt.ks rfl hks)
    (rk_hbT hk hL nc om η I.N I.es Dt.Λ hG I.steps I.geo.Kc Dt.ks rfl hks) rfl rfl
    (fun qf κ g => by rw [hQc]; exact htmT qf κ g) (fun qf κ g => by rw [hQc]; rfl)

structure BldLOCRKRes4 (Mf : (ℕ → ℤ) → Prop) (hMf : BldLOCMf I μ' nE Mf) (pB : ℕ) (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (S0 : BldBStart I r μ' CLS nE nT) (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type where
  mu : ∀ (μ1 : ℕ → ℤ) (hm : Mf μ1), Sr2lnkrtTuAsASMBldRKMu4 (I.lim.word) (I.lim.space) (I.Zfront) (Tl.Ds) (I.lim) (I.P) (I.dp) pB (I.PB) (I.RPGBnd) (I.B0) (sr2lnkrtTuChAE (I.B0) ((I.shape nE))) ((I.shape nE)) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) ((I.split.nFam I.steps)) ((I.split.nBlk I.steps)) ((I.geo.PV I.steps)) (I.PA) (((I.numJ) / (I.nP)) + 1) 2 (I.PA) (I.EDG) (I.POOL) ((I.fullQ nE)).numR (I.numJ) (I.nP) (sr2lnkrtTuAsTP13ExB (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1)) (sr2lnkrtTuChAE (I.B0) ((I.shape nE)))) (U.tau) (Dt.Q0d) (I.hT) μ1 (Dt.Tfr) (A.sp I.nl) (Dt.Λ) (Dt.ks) (Dt.dg) (Dt.Dm) (sr2lnksEnt L (sr2lnkpN L nc) nc η I.N I.es) I.geo I.split (sr2lnkreFT L nc) (sr2lnkreFA L nc) (fun qf hv => bldLOC_CD B H S0 U hnc hη μ1 hm hMf qf hv rfl rfl rfl) (sr2lnkrtTuAsTP10_ChAE_le I.B0 (I.shape nE))

def bldLOC2_RK_toRK3 {Mf : (ℕ → ℤ) → Prop} {hMf : BldLOCMf I μ' nE Mf} {pB : ℕ} {B : I.Loaded r μ' CLS nE nT} {H : I.Ok} {S0 : BldBStart I r μ' CLS nE nT} {U : I.EdgeData μ' CLS nE nT}
    {Tl : Sr2lnkrtTuAsASMBldBTail D Ne'} {Dt : Sr2lnkrtTuAsASMBldBData} {hnc : 0 < nc} {hη : 0 < η}
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz)
    (hQc : Dt.Q0d = bldG_Q0d I (bldH_canon I U (H.nPv_eq hnc hη.le) tm) sz)
    (hG : Dt.Λ.G = (sr2lnkreΛ L).G) (hks : Dt.ks = I.geo.ks)
    (des : BldRKDes L nc Dt.Λ (A.sp I.nl).fx) (tt : BldRKTimes I Dt.Λ Dt.ks Dt.Q0d) (nu : BldRKNum I Dt.Λ Dt.ks)
    (R : BldLOCRKRes4 Mf hMf pB B H U S0 Tl Dt hnc hη) : BldLOCRKRes3 Mf hMf pB B H U S0 Tl Dt hnc hη where
  mu := fun μ1 hm =>
    (R.mu μ1 hm).toMu3
      (fun qf hv => bldRK_hcx (lim := I.lim) (PB := I.PB) (D := I.RPGBnd) (B0 := I.B0) (Sp := I.lim.space) (Zb := I.Zfront) (h := rkHB I nE CLS) (Λ := Dt.Λ) (ks := Dt.ks) (Q := Dt.Q0d) H U hnc hη tm sz hQc ⟨rfl, rfl, hG, hks⟩ des _ U.nT_eq
        (fun qf hv i hi => (hv.1 i hi).1) (fun y hy => sr2lnkreFA_le (L := L) (nc := nc) hy) nu.hW nu.hWf nu.hW1
        (bldRK_hxPA H U hnc hη) qf hv tt.tX)
      (fun qf hv => bldRK_hck (lim := I.lim) (PB := I.PB) (D := I.RPGBnd) (B0 := I.B0) (Sp := I.lim.space) (Zb := I.Zfront) (h := rkHB I nE CLS) (Λ := Dt.Λ) (ks := Dt.ks) (Q := Dt.Q0d) H U hnc hη tm sz hQc ⟨rfl, rfl, hG, hks⟩ des _ U.nT_eq
        (fun qf hv i hi => (hv.1 i hi).1) (fun y hy => sr2lnkreFA_le (L := L) (nc := nc) hy) nu.hW nu.hWf nu.hW1
        (bldRK_hxPA H U hnc hη) qf hv tt.tK)
      (fun qf hv => bldRK_hcb (lim := I.lim) (PB := I.PB) (D := I.RPGBnd) (B0 := I.B0) (Sp := I.lim.space) (Zb := I.Zfront) (h := rkHB I nE CLS) (Λ := Dt.Λ) (ks := Dt.ks) (Q := Dt.Q0d) H U hnc hη tm sz hQc ⟨rfl, rfl, hG, hks⟩ des _ U.nT_eq
        (fun qf hv i hi => (hv.1 i hi).1) (fun y hy => sr2lnkreFA_le (L := L) (nc := nc) hy) nu.hW nu.hWf nu.hW1
        (bldRK_hxPA H U hnc hη) qf hv tt.tB)
      (fun qf hv => bldRK_hcl (lim := I.lim) (PB := I.PB) (D := I.RPGBnd) (B0 := I.B0) (Sp := I.lim.space) (Zb := I.Zfront) (h := rkHB I nE CLS) (Λ := Dt.Λ) (ks := Dt.ks) (Q := Dt.Q0d) H U hnc hη tm sz hQc ⟨rfl, rfl, hG, hks⟩ des _ U.nT_eq
        (fun qf hv i hi => (hv.1 i hi).1) (fun y hy => sr2lnkreFA_le (L := L) (nc := nc) hy) nu.hW nu.hWf nu.hW1
        (bldRK_hxPA H U hnc hη) qf hv tt.tL)
      (fun qf hv => bldRK_hc1 (lim := I.lim) (PB := I.PB) (D := I.RPGBnd) (B0 := I.B0) (Sp := I.lim.space) (Zb := I.Zfront) (h := rkHB I nE CLS) (Λ := Dt.Λ) (ks := Dt.ks) (Q := Dt.Q0d) H U hnc hη tm sz hQc ⟨rfl, rfl, hG, hks⟩ des _ U.nT_eq
        (fun qf hv i hi => (hv.1 i hi).1) (fun y hy => sr2lnkreFA_le (L := L) (nc := nc) hy) nu.hW nu.hWf nu.hW1
        (bldRK_hxPA H U hnc hη) qf hv tt.tK1)

end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (CSE: depth-sharing compression of theorem proofs)
set_option cse true
set_option cse.minSize 8

@[expose] public section


/-!
# BLDLOC g: chain copy 2: the RQ plumbing, `XRes` and `bldLOC2_toRPK` (`ModSr2LayNestedKindRamTuAsASMBldLOCg`)

Agent BLDLOC, 2026-12-24.
Substitution: `I.RPGMfr μ' μ1 -> Mf μ1`; `BldRP2*Res pB -> BldLOC*Res Mf hMf pB`; `bldRP2_* -> bldLOC2_*`; `bldRPG_C/bldRM_CA/bldRK_CD/bldRQ_dweFacts` -> `bldLOC_C/_CA/_CD/_dweFacts` (+ `hMf` after `hm`).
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

/-- Copy of `bldRQ_hb0` at the `ExB` headers: transport of the shared record from the `z` header to the `z0` header (defeq on the used projections `t Kc FR nTg nF nB nR PV SL AO ex`). -/
def bldLOC_hb0 {I : Sr2lnkrtTuAsASMCase A} {nE CLS : ℕ} {U : I.EdgeData μ' CLS nE nT} {Dt : Sr2lnkrtTuAsASMBldBData}
    (K : BldRQHb I.lim (A.sp I.nl) (rkHB I nE CLS) (I.shape nE) U.tau Dt.Q0d Dt.Λ Dt.ks Dt.dg Dt.Dm) :
    BldRQHb I.lim (A.sp I.nl) (rkH0B I nE CLS) (sr2lnkrtTuAsTP10z0 (I.shape nE)) U.tau Dt.Q0d Dt.Λ Dt.ks Dt.dg Dt.Dm where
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

structure BldLOCQRes5 (Mf : (ℕ → ℤ) → Prop) (hMf : BldLOCMf I μ' nE Mf) (pB : ℕ) (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (S0 : BldBStart I r μ' CLS nE nT) (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type where
  mu : ∀ (μ1 : ℕ → ℤ) (hm : Mf μ1), Sr2lnkrtTuAsASMBldRQMu5 (I.lim.word) (I.lim.space) (I.Zfront) (Tl.Ds) (I.lim) (I.P) (I.dp) pB (I.PB) (I.RPGBnd) (I.B0) (sr2lnkrtTuChAE (I.B0) ((I.shape nE))) ((I.shape nE)) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) ((I.split.nFam I.steps)) ((I.split.nBlk I.steps)) ((I.geo.PV I.steps)) (I.PA) (((I.numJ) / (I.nP)) + 1) 2 (I.PA) (I.EDG) (I.POOL) ((I.fullQ nE)).numR (I.numJ) (I.nP) (sr2lnkrtTuAsTP13ExB (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1)) (sr2lnkrtTuChAE (I.B0) ((I.shape nE)))) (U.tau) (Dt.Q0d) (I.hT) μ1 (Dt.Tfr) (A.sp I.nl) (Dt.Λ) (Dt.ks) (Dt.dg) (Dt.Dm) (sr2lnksEnt L (sr2lnkpN L nc) nc η I.N I.es) I.geo I.split (sr2lnkreFT L nc) (sr2lnkreFA L nc) (fun qf hv => bldLOC_CD B H S0 U hnc hη μ1 hm hMf qf hv rfl rfl rfl) (sr2lnkrtTuAsTP10_ChAE_le I.B0 (I.shape nE))

def bldLOC2_RQ_toRK4 {Mf : (ℕ → ℤ) → Prop} {hMf : BldLOCMf I μ' nE Mf} {pB : ℕ} {B : I.Loaded r μ' CLS nE nT} {H : I.Ok} {S0 : BldBStart I r μ' CLS nE nT} {U : I.EdgeData μ' CLS nE nT}
    {Tl : Sr2lnkrtTuAsASMBldBTail D Ne'} {Dt : Sr2lnkrtTuAsASMBldBData} {hnc : 0 < nc} {hη : 0 < η}
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz)
    (hQc : Dt.Q0d = bldG_Q0d I (bldH_canon I U (H.nPv_eq hnc hη.le) tm) sz)
    (hG : Dt.Λ.G = (sr2lnkreΛ L).G) (hks : Dt.ks = I.geo.ks)
    (des : BldRKDes L nc Dt.Λ (A.sp I.nl).fx) (tt : BldRKTimes I Dt.Λ Dt.ks Dt.Q0d) (nu : BldRKNum I Dt.Λ Dt.ks)
    (R : BldLOCQRes5 Mf hMf pB B H U S0 Tl Dt hnc hη) : BldLOCRKRes4 Mf hMf pB B H U S0 Tl Dt hnc hη where
  mu := fun μ1 hm =>
    { R1 := (R.mu μ1 hm).R1
      R0 := {
        hcx :=
      (fun qf hv => bldRK_hcx (lim := I.lim) (PB := I.PB) (D := I.RPGBnd) (B0 := I.B0) (Sp := I.lim.space) (Zb := I.Zfront) (h := rkH0B I nE CLS) (Λ := Dt.Λ) (ks := Dt.ks) (Q := Dt.Q0d) H U hnc hη tm sz hQc ⟨rfl, rfl, hG, hks⟩ des _ U.nT_eq
        (fun qf hv i hi => (hv.1 i hi).1) (fun y hy => sr2lnkreFA_le (L := L) (nc := nc) hy) nu.hW nu.hWf nu.hW1
        (bldRK_hxPA H U hnc hη) qf hv tt.tX)
        hck :=
      (fun qf hv => bldRK_hck (lim := I.lim) (PB := I.PB) (D := I.RPGBnd) (B0 := I.B0) (Sp := I.lim.space) (Zb := I.Zfront) (h := rkH0B I nE CLS) (Λ := Dt.Λ) (ks := Dt.ks) (Q := Dt.Q0d) H U hnc hη tm sz hQc ⟨rfl, rfl, hG, hks⟩ des _ U.nT_eq
        (fun qf hv i hi => (hv.1 i hi).1) (fun y hy => sr2lnkreFA_le (L := L) (nc := nc) hy) nu.hW nu.hWf nu.hW1
        (bldRK_hxPA H U hnc hη) qf hv tt.tK)
        hcb :=
      (fun qf hv => bldRK_hcb (lim := I.lim) (PB := I.PB) (D := I.RPGBnd) (B0 := I.B0) (Sp := I.lim.space) (Zb := I.Zfront) (h := rkH0B I nE CLS) (Λ := Dt.Λ) (ks := Dt.ks) (Q := Dt.Q0d) H U hnc hη tm sz hQc ⟨rfl, rfl, hG, hks⟩ des _ U.nT_eq
        (fun qf hv i hi => (hv.1 i hi).1) (fun y hy => sr2lnkreFA_le (L := L) (nc := nc) hy) nu.hW nu.hWf nu.hW1
        (bldRK_hxPA H U hnc hη) qf hv tt.tB)
        hcl :=
      (fun qf hv => bldRK_hcl (lim := I.lim) (PB := I.PB) (D := I.RPGBnd) (B0 := I.B0) (Sp := I.lim.space) (Zb := I.Zfront) (h := rkH0B I nE CLS) (Λ := Dt.Λ) (ks := Dt.ks) (Q := Dt.Q0d) H U hnc hη tm sz hQc ⟨rfl, rfl, hG, hks⟩ des _ U.nT_eq
        (fun qf hv i hi => (hv.1 i hi).1) (fun y hy => sr2lnkreFA_le (L := L) (nc := nc) hy) nu.hW nu.hWf nu.hW1
        (bldRK_hxPA H U hnc hη) qf hv tt.tL)
        hc1 :=
      (fun qf hv => bldRK_hc1 (lim := I.lim) (PB := I.PB) (D := I.RPGBnd) (B0 := I.B0) (Sp := I.lim.space) (Zb := I.Zfront) (h := rkH0B I nE CLS) (Λ := Dt.Λ) (ks := Dt.ks) (Q := Dt.Q0d) H U hnc hη tm sz hQc ⟨rfl, rfl, hG, hks⟩ des _ U.nT_eq
        (fun qf hv i hi => (hv.1 i hi).1) (fun y hy => sr2lnkreFA_le (L := L) (nc := nc) hy) nu.hW nu.hWf nu.hW1
        (bldRK_hxPA H U hnc hη) qf hv tt.tK1)
        hbR := (R.mu μ1 hm).R0.hbR
        hbN := (R.mu μ1 hm).R0.hbN
        hbJ := (R.mu μ1 hm).R0.hbJ }
      k15 := (R.mu μ1 hm).k15
      k16 := (R.mu μ1 hm).k16
      k17 := (R.mu μ1 hm).k17
      k18 := (R.mu μ1 hm).k18
      k19 := (R.mu μ1 hm).k19 }

structure BldLOCQRes6 (Mf : (ℕ → ℤ) → Prop) (hMf : BldLOCMf I μ' nE Mf) (pB : ℕ) (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (S0 : BldBStart I r μ' CLS nE nT) (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type where
  hb : BldRQHb I.lim (A.sp I.nl) (rkHB I nE CLS) (I.shape nE) U.tau Dt.Q0d Dt.Λ Dt.ks Dt.dg Dt.Dm
  mu : ∀ (μ1 : ℕ → ℤ) (hm : Mf μ1), Sr2lnkrtTuAsASMBldRQMu6 (I.lim.word) (I.lim.space) (I.Zfront) (Tl.Ds) (I.lim) (I.P) (I.dp) pB (I.PB) (I.RPGBnd) (I.B0) (sr2lnkrtTuChAE (I.B0) ((I.shape nE))) ((I.shape nE)) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) ((I.split.nFam I.steps)) ((I.split.nBlk I.steps)) ((I.geo.PV I.steps)) (I.PA) (((I.numJ) / (I.nP)) + 1) 2 (I.PA) (I.EDG) (I.POOL) ((I.fullQ nE)).numR (I.numJ) (I.nP) (sr2lnkrtTuAsTP13ExB (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1)) (sr2lnkrtTuChAE (I.B0) ((I.shape nE)))) (U.tau) (Dt.Q0d) (I.hT) μ1 (Dt.Tfr) (A.sp I.nl) (Dt.Λ) (Dt.ks) (Dt.dg) (Dt.Dm) (sr2lnksEnt L (sr2lnkpN L nc) nc η I.N I.es) I.geo I.split (sr2lnkreFT L nc) (sr2lnkreFA L nc) (fun qf hv => bldLOC_CD B H S0 U hnc hη μ1 hm hMf qf hv rfl rfl rfl) (sr2lnkrtTuAsTP10_ChAE_le I.B0 (I.shape nE))

def bldLOC2_RQ_toRQ5 {Mf : (ℕ → ℤ) → Prop} {hMf : BldLOCMf I μ' nE Mf} {pB : ℕ} {B : I.Loaded r μ' CLS nE nT} {H : I.Ok} {S0 : BldBStart I r μ' CLS nE nT} {U : I.EdgeData μ' CLS nE nT}
    {Tl : Sr2lnkrtTuAsASMBldBTail D Ne'} {Dt : Sr2lnkrtTuAsASMBldBData} {hnc : 0 < nc} {hη : 0 < η}
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz)
    (hQc : Dt.Q0d = bldG_Q0d I (bldH_canon I U (H.nPv_eq hnc hη.le) tm) sz)
    (hΛ : Dt.Λ = sr2lnkrtTuAsASMΛt L)
    (hksT : ∀ g < L.nb, (Dt.ks g : ℤ) = (sr2lnkraPar L nc η 0 [] I.N I.es).getD (sr2lnkrmM L.nb + 32 + g) 0)
    (hdgT : ∀ i < I.split.nBlk I.steps * (I.split.nTag I.steps + I.split.nFam I.steps), Dt.dg i = (sr2lcDigits I.φ).getD i 0)
    (hDm : ∀ i < I.split.nBlk I.steps * (I.split.nTag I.steps + I.split.nFam I.steps), Dt.dg i ≤ Dt.Dm)
    (nu : BldRKNum I Dt.Λ Dt.ks)
    (R : BldLOCQRes6 Mf hMf pB B H U S0 Tl Dt hnc hη) : BldLOCQRes5 Mf hMf pB B H U S0 Tl Dt hnc hη where
  mu := fun μ1 hm =>
    let K := R.hb
    let K0 := bldLOC_hb0 K
    let hbv := bldRK_bb H hnc hη U tm sz Dt.Q0d hQc
    let hW1 := nu.hW1
    let C1 := sr2lnkrtTuAsGX_ctx_ex (bldLOC_C H S0 Dt hΛ hksT μ1 hm hMf (h := sr2lnkrtTuLayHv I.B0 (I.shape nE) I.RPGPh I.steps I.geo.Kc I.FR (I.split.nFam I.steps) (I.split.nBlk I.steps)
        (I.geo.PV I.steps) I.PA (I.numJ / I.nP + 1) 2 I.PA I.EDG I.POOL (I.fullQ nE).numR) rfl
        (bldLOC_CA B H Dt hΛ hksT hdgT hDm μ1 hm hMf))
      (sr2lnkrtTuAsTP13ExB (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1)) (sr2lnkrtTuChAE (I.B0) ((I.shape nE))))
    let lay0 := bldRM_lay I.B0 (sr2lnkrtTuAsTP10z0 (I.shape nE))
    let C0 := sr2lnkrtTuAsTP10_ctx (sr2lnkrtTuAsTP13ExB (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1)) (sr2lnkrtTuChAE (I.B0) ((I.shape nE))))
      (sr2lnkrtTuAsTP10_ChAE_le I.B0 (I.shape nE)) (by have := lay0.2.2.2; omega) C1
    { R1 := ⟨ bldRM_hbR (sp := A.sp I.nl) (K.Rc) C1 (hEE := le_rfl) hbv hW1 K.des.cr K.hnR K.hPV K.hcr K.htR K.hCbR K.hX K.hP1 K.hY K.hW K.hNW K.hNx K.hnWW K.hWnW,
         bldRM_hbN (sp := A.sp I.nl) (K.Rc) C1 (hEE := le_rfl) hbv hW1 K.des.cn K.hcn K.htN K.hCbN K.hWN K.hNW K.hNx K.hnWW K.hWnW,
         bldRM_hbJ (sp := A.sp I.nl) (K.Rc) C1 (hEE := le_rfl) hbv hW1 K.des.cj K.hSL K.hAO K.hcj K.htJ K.hCbJ K.hWJ K.hNW K.hNx K.hnWW K.hWnW⟩
      R0 := ⟨ bldRM_hbR (sp := A.sp I.nl) (K0.Rc) C0 (hEE := le_rfl) hbv hW1 K0.des.cr K0.hnR K0.hPV K0.hcr K0.htR K0.hCbR K0.hX K0.hP1 K0.hY K0.hW K0.hNW K0.hNx K0.hnWW K0.hWnW,
         bldRM_hbN (sp := A.sp I.nl) (K0.Rc) C0 (hEE := le_rfl) hbv hW1 K0.des.cn K0.hcn K0.htN K0.hCbN K0.hWN K0.hNW K0.hNx K0.hnWW K0.hWnW,
         bldRM_hbJ (sp := A.sp I.nl) (K0.Rc) C0 (hEE := le_rfl) hbv hW1 K0.des.cj K0.hSL K0.hAO K0.hcj K0.htJ K0.hCbJ K0.hWJ K0.hNW K0.hNx K0.hnWW K0.hWnW⟩
      k15 := (R.mu μ1 hm).k15
      k16 := (R.mu μ1 hm).k16
      k17 := (R.mu μ1 hm).k17
      k18 := (R.mu μ1 hm).k18
      k19 := (R.mu μ1 hm).k19 }

structure BldLOCQRes7 (Mf : (ℕ → ℤ) → Prop) (hMf : BldLOCMf I μ' nE Mf) (pB : ℕ) (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (S0 : BldBStart I r μ' CLS nE nT) (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type where
  hb : BldRQHb I.lim (A.sp I.nl) (rkHB I nE CLS) (I.shape nE) U.tau Dt.Q0d Dt.Λ Dt.ks Dt.dg Dt.Dm
  mu : ∀ (μ1 : ℕ → ℤ) (hm : Mf μ1), Sr2lnkrtTuAsASMBldRQMu7 (I.lim.word) (I.lim.space) (I.Zfront) (Tl.Ds) (I.lim) (I.P) (I.dp) pB (I.PB) (I.RPGBnd) (I.B0) (sr2lnkrtTuChAE (I.B0) ((I.shape nE))) ((I.shape nE)) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) ((I.split.nFam I.steps)) ((I.split.nBlk I.steps)) ((I.geo.PV I.steps)) (I.PA) (((I.numJ) / (I.nP)) + 1) 2 (I.PA) (I.EDG) (I.POOL) ((I.fullQ nE)).numR (I.numJ) (I.nP) (sr2lnkrtTuAsTP13ExB (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1)) (sr2lnkrtTuChAE (I.B0) ((I.shape nE)))) (U.tau) (Dt.Q0d) (I.hT) μ1 (Dt.Tfr) (A.sp I.nl) (Dt.Λ) (Dt.ks) (Dt.dg) (Dt.Dm) (sr2lnksEnt L (sr2lnkpN L nc) nc η I.N I.es) I.geo I.split (sr2lnkreFT L nc) (sr2lnkreFA L nc) (fun qf hv => bldLOC_CD B H S0 U hnc hη μ1 hm hMf qf hv rfl rfl rfl) (sr2lnkrtTuAsTP10_ChAE_le I.B0 (I.shape nE)) (fun i => rqVf U (i / (I.shape nE).nW)) (fun i => rqJf U (i / (I.shape nE).nW)) (fun i => rqA1 U (i / (I.shape nE).nW))

def bldLOC2_RQ_toRQ6 {Mf : (ℕ → ℤ) → Prop} {hMf : BldLOCMf I μ' nE Mf} {pB : ℕ} {B : I.Loaded r μ' CLS nE nT} {H : I.Ok} {S0 : BldBStart I r μ' CLS nE nT} {U : I.EdgeData μ' CLS nE nT}
    {Tl : Sr2lnkrtTuAsASMBldBTail D Ne'} {Dt : Sr2lnkrtTuAsASMBldBData} {hnc : 0 < nc} {hη : 0 < η}
    (R : BldLOCQRes7 Mf hMf pB B H U S0 Tl Dt hnc hη) : BldLOCQRes6 Mf hMf pB B H U S0 Tl Dt hnc hη where
  hb := R.hb
  mu := fun μ1 hm =>
    { k15 := fun qf hv => ((R.mu μ1 hm).k15 qf hv).toK (bldLOC_dweFacts B H S0 U hnc hη μ1 hm hMf)
      k16 := (R.mu μ1 hm).k16
      k17 := (R.mu μ1 hm).k17
      k18 := (R.mu μ1 hm).k18
      k19 := (R.mu μ1 hm).k19 }

def bldLOC2_RQ_toRPK {Mf : (ℕ → ℤ) → Prop} {hMf : BldLOCMf I μ' nE Mf} {pB : ℕ} {B : I.Loaded r μ' CLS nE nT} {H : I.Ok} {S0 : BldBStart I r μ' CLS nE nT} {U : I.EdgeData μ' CLS nE nT}
    {Tl : Sr2lnkrtTuAsASMBldBTail D Ne'} {Dt : Sr2lnkrtTuAsASMBldBData} {hnc : 0 < nc} {hη : 0 < η}
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz)
    (hQc : Dt.Q0d = bldG_Q0d I (bldH_canon I U (H.nPv_eq hnc hη.le) tm) sz)
    (hΛ : Dt.Λ = sr2lnkrtTuAsASMΛt L)
    (hksT : ∀ g < L.nb, (Dt.ks g : ℤ) = (sr2lnkraPar L nc η 0 [] I.N I.es).getD (sr2lnkrmM L.nb + 32 + g) 0)
    (hdgT : ∀ i < I.split.nBlk I.steps * (I.split.nTag I.steps + I.split.nFam I.steps), Dt.dg i = (sr2lcDigits I.φ).getD i 0)
    (hDm : ∀ i < I.split.nBlk I.steps * (I.split.nTag I.steps + I.split.nFam I.steps), Dt.dg i ≤ Dt.Dm)
    (hks : Dt.ks = I.geo.ks)
    (htmT : ∀ qf κ g, tm.mkT qf κ g = sr2lnktMk I.split I.steps κ g)
    (des : BldRKDes L nc Dt.Λ (A.sp I.nl).fx) (tt : BldRKTimes I Dt.Λ Dt.ks Dt.Q0d)
    (R : BldLOCQRes7 Mf hMf pB B H U S0 Tl Dt hnc hη) : BldLOCKRes Mf hMf pB B H U Tl Dt hnc hη :=
  have hG : Dt.Λ.G = (sr2lnkreΛ L).G := by rw [hΛ]; rfl
  have nu : BldRKNum I Dt.Λ Dt.ks := bldRQ_num H hnc hη hΛ hks
  bldLOC2_RK_toRPK S0 tm sz hQc
    (bldLOC2_RK_toRK
      (bldLOC2_RK_toRK2 tm sz hQc htmT hG hks
        (bldLOC2_RK_toRK3 tm sz hQc hG hks des tt nu
          (bldLOC2_RQ_toRK4 tm sz hQc hG hks des tt nu
            (bldLOC2_RQ_toRQ5 tm sz hQc hΛ hksT hdgT hDm nu (bldLOC2_RQ_toRQ6 R))))))


structure BldLOCXRes (Mf : (ℕ → ℤ) → Prop) (hMf : BldLOCMf I μ' nE Mf) (pB : ℕ) (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (S0 : BldBStart I r μ' CLS nE nT) (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) (Wn : ℕ) : Type where
  hb : BldRQHb I.lim (A.sp I.nl) (rkHB I nE CLS) (I.shape nE) U.tau Dt.Q0d Dt.Λ Dt.ks Dt.dg Dt.Dm
  mu : ∀ (μ1 : ℕ → ℤ) (hm : Mf μ1), Sr2lnkrtTuAsASMBldRXMu (I.lim.word) (I.lim.space) (I.Zfront) (Tl.Ds) (I.lim) (I.P) (I.dp) pB (I.PB) (I.RPGBnd) (I.B0) (sr2lnkrtTuChAE (I.B0) ((I.shape nE))) ((I.shape nE)) (I.RPGPh) (I.steps) (I.geo.Kc) (I.FR) ((I.split.nFam I.steps)) ((I.split.nBlk I.steps)) ((I.geo.PV I.steps)) (I.PA) (((I.numJ) / (I.nP)) + 1) 2 (I.PA) (I.EDG) (I.POOL) ((I.fullQ nE)).numR (I.numJ) (I.nP) (sr2lnkrtTuAsTP13ExB (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1)) (sr2lnkrtTuChAE (I.B0) ((I.shape nE)))) (U.tau) (Dt.Q0d) (I.hT) μ1 (Dt.Tfr) (A.sp I.nl) (Dt.Λ) (Dt.ks) (Dt.dg) (Dt.Dm) (sr2lnksEnt L (sr2lnkpN L nc) nc η I.N I.es) I.geo I.split (sr2lnkreFT L nc) (sr2lnkreFA L nc) (fun qf hv => bldLOC_CD B H S0 U hnc hη μ1 hm hMf qf hv rfl rfl rfl) (sr2lnkrtTuAsTP10_ChAE_le I.B0 (I.shape nE)) (fun i => rqVf U (i / (I.shape nE).nW)) (fun i => rqJf U (i / (I.shape nE).nW)) (fun i => rqA1 U (i / (I.shape nE).nW)) hb.Rc Wn

def bldLOC2_RX_toRQ7 {Mf : (ℕ → ℤ) → Prop} {hMf : BldLOCMf I μ' nE Mf} {pB : ℕ} {B : I.Loaded r μ' CLS nE nT} {H : I.Ok} {S0 : BldBStart I r μ' CLS nE nT} {U : I.EdgeData μ' CLS nE nT}
    {Tl : Sr2lnkrtTuAsASMBldBTail D Ne'} {Dt : Sr2lnkrtTuAsASMBldBData} {hnc : 0 < nc} {hη : 0 < η} {Wn : ℕ}
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz)
    (hQc : Dt.Q0d = bldG_Q0d I (bldH_canon I U (H.nPv_eq hnc hη.le) tm) sz)
    (hΛ : Dt.Λ = sr2lnkrtTuAsASMΛt L)
    (hksT : ∀ g < L.nb, (Dt.ks g : ℤ) = (sr2lnkraPar L nc η 0 [] I.N I.es).getD (sr2lnkrmM L.nb + 32 + g) 0)
    (hdgT : ∀ i < I.split.nBlk I.steps * (I.split.nTag I.steps + I.split.nFam I.steps), Dt.dg i = (sr2lcDigits I.φ).getD i 0)
    (hDm : ∀ i < I.split.nBlk I.steps * (I.split.nTag I.steps + I.split.nFam I.steps), Dt.dg i ≤ Dt.Dm)
    (Des : Sr2lnkrtTuAsASMBldBDes L nc D Ne') (hAD : ∀ nl, A.sp nl = D.sp nl) (GDes : Sr2lnkrtTuAsASMBldGDes D Tl.Ds)
    (TF : BldBTailFacts I Tl r μ' CLS nE nT) (hNe : Ne' ≤ I.N)
    (R : BldLOCXRes Mf hMf pB B H U S0 Tl Dt hnc hη Wn)
    (hwbE : (A.sp I.nl).fx.wb = sr2lnkrtTuWb6Body sr2lnkrtTuLayK Wn (sr2lnkrtTuAsWP5d_eT R.hb.Rc.sg Dt.Λ)
      (sr2lnkrtTuAsWP5d_eE R.hb.Rc.sg Dt.Λ) (sr2lnkrtTuAsWP5d_eP R.hb.Rc.sg Dt.Λ))
    (hnbE : (A.sp I.nl).fx.nb = sr2lnkrtTuNb6Body sr2lnkrtTuLayK Wn (sr2lnkrtTuAsWP5d_eT R.hb.Rc.sg Dt.Λ)
      (sr2lnkrtTuAsWP5d_eE R.hb.Rc.sg Dt.Λ) (sr2lnkrtTuAsWP5d_eP R.hb.Rc.sg Dt.Λ)
      (sr2lnkrtTuNxRlB R.hb.Rc.wr0 R.hb.Rc.wr1 R.hb.Rc.wr2 Dt.Λ R.hb.Rc.sg.sig_WnT)) :
    BldLOCQRes7 Mf hMf pB B H U S0 Tl Dt hnc hη where
  hb := R.hb
  mu := fun μ1 hm => by
    let K := R.hb
    have hbv := bldRK_bb H hnc hη U tm sz Dt.Q0d hQc
    have hQ : BldGQTie I Dt.Q0d := by rw [hQc]; exact bldG_Q0d_tie _ _ _
    have cols := bldRK_cols H hnc hη nE
    have hcrZ : ∀ j, Dt.Q0d.cr j ≤ I.Zfront := fun j => by rw [hQ.cr]; exact cols.1 j
    have hcnZ : ∀ j, Dt.Q0d.cn j ≤ I.Zfront := fun j => by rw [hQ.cn]; exact cols.2.1 j
    have C1 := sr2lnkrtTuAsGX_ctx_ex (bldLOC_C H S0 Dt hΛ hksT μ1 hm hMf (h := sr2lnkrtTuLayHv I.B0 (I.shape nE) I.RPGPh I.steps I.geo.Kc I.FR (I.split.nFam I.steps) (I.split.nBlk I.steps)
        (I.geo.PV I.steps) I.PA (I.numJ / I.nP + 1) 2 I.PA I.EDG I.POOL (I.fullQ nE).numR) rfl
        (bldLOC_CA B H Dt hΛ hksT hdgT hDm μ1 hm hMf))
      (sr2lnkrtTuAsTP13ExB (I.N) (nE) (I.EDG) (CLS) (((I.split.nTag I.steps)) / ((I.split.nFam I.steps))) (I.nP) ((L.np - 1)) (sr2lnkrtTuChAE (I.B0) ((I.shape nE))))
    have hpl := bldG_place H
    have hnl : I.nl = (A.sp I.nl).nl := by
      have := Des.hnl I.nl; rw [← hAD I.nl] at this; exact this.symm
    have N := bldRPG_num H Tl hNe TF
    have heW : sr2lnkrtTuAsHSixE (sr2lnkrtTuWb6Body sr2lnkrtTuLayK Wn (sr2lnkrtTuAsWP5d_eT R.hb.Rc.sg Dt.Λ)
        (sr2lnkrtTuAsWP5d_eE R.hb.Rc.sg Dt.Λ) (sr2lnkrtTuAsWP5d_eP R.hb.Rc.sg Dt.Λ)) ∈ Tl.Ds := by
      have := GDes.hDs I.nl 15 (by norm_num) (hl := sr2lnkrtTuLayK) (e := sr2lnkrtTuAsHSixE (D.sp I.nl).fx.wb) rfl
      rw [← hAD I.nl, hwbE] at this; exact this
    have heN : sr2lnkrtTuAsHSixE (sr2lnkrtTuNb6Body sr2lnkrtTuLayK Wn (sr2lnkrtTuAsWP5d_eT R.hb.Rc.sg Dt.Λ)
        (sr2lnkrtTuAsWP5d_eE R.hb.Rc.sg Dt.Λ) (sr2lnkrtTuAsWP5d_eP R.hb.Rc.sg Dt.Λ)
        (sr2lnkrtTuNxRlB R.hb.Rc.wr0 R.hb.Rc.wr1 R.hb.Rc.wr2 Dt.Λ R.hb.Rc.sg.sig_WnT)) ∈ Tl.Ds := by
      have := GDes.hDs I.nl 16 (by norm_num) (hl := sr2lnkrtTuLayK) (e := sr2lnkrtTuAsHSixE (D.sp I.nl).fx.nb) rfl
      rw [← hAD I.nl, hnbE] at this; exact this
    have plW := bldRX_pl (bldRX_placeWb N (A.sp I.nl) I.hT hnl hpl.1 (F := sr2lnkrtTuAsTP15FBody I.hT)
      (B := sr2lnkrtTuAsTP15BBody I.hT) (fun j hj => hpl.2 j hj) hwbE heW)
    have plN := bldRX_pl (bldRX_placeNb N (A.sp I.nl) I.hT hnl hpl.1 (F := sr2lnkrtTuAsTP15FBody I.hT)
      (B := sr2lnkrtTuAsTP15BBody I.hT) (fun j hj => hpl.2 j hj) hnbE heN)
    exact
      { k15 := (R.mu μ1 hm).k15
        k16 := fun qf hv => ((R.mu μ1 hm).k16 qf hv).toRK hv C1 rfl (hbv qf) plW heW
          (fun τ hτ => bldRX_pow_le (K.hcr qf hv τ hτ) (hcrZ τ)) hcrZ
        k17 := fun qf hv => ((R.mu μ1 hm).k17 qf hv).toRK hv C1 rfl (hbv qf) plN heN
          (fun τ hτ => bldRX_pow_le' (K.hcn qf hv τ hτ) (hcnZ τ)) hcnZ
        k18 := (R.mu μ1 hm).k18
        k19 := (R.mu μ1 hm).k19 }

def bldLOC2_toRPK {Mf : (ℕ → ℤ) → Prop} {hMf : BldLOCMf I μ' nE Mf} {pB : ℕ} {B : I.Loaded r μ' CLS nE nT} {H : I.Ok} {S0 : BldBStart I r μ' CLS nE nT} {U : I.EdgeData μ' CLS nE nT}
    {Tl : Sr2lnkrtTuAsASMBldBTail D Ne'} {Dt : Sr2lnkrtTuAsASMBldBData} {hnc : 0 < nc} {hη : 0 < η} {Wn : ℕ}
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz)
    (hQc : Dt.Q0d = bldG_Q0d I (bldH_canon I U (H.nPv_eq hnc hη.le) tm) sz)
    (hΛ : Dt.Λ = sr2lnkrtTuAsASMΛt L)
    (hksT : ∀ g < L.nb, (Dt.ks g : ℤ) = (sr2lnkraPar L nc η 0 [] I.N I.es).getD (sr2lnkrmM L.nb + 32 + g) 0)
    (hdgT : ∀ i < I.split.nBlk I.steps * (I.split.nTag I.steps + I.split.nFam I.steps), Dt.dg i = (sr2lcDigits I.φ).getD i 0)
    (hDm : ∀ i < I.split.nBlk I.steps * (I.split.nTag I.steps + I.split.nFam I.steps), Dt.dg i ≤ Dt.Dm)
    (hks : Dt.ks = I.geo.ks)
    (htmT : ∀ qf κ g, tm.mkT qf κ g = sr2lnktMk I.split I.steps κ g)
    (des : BldRKDes L nc Dt.Λ (A.sp I.nl).fx) (tt : BldRKTimes I Dt.Λ Dt.ks Dt.Q0d)
    (Des : Sr2lnkrtTuAsASMBldBDes L nc D Ne') (hAD : ∀ nl, A.sp nl = D.sp nl) (GDes : Sr2lnkrtTuAsASMBldGDes D Tl.Ds)
    (TF : BldBTailFacts I Tl r μ' CLS nE nT) (hNe : Ne' ≤ I.N)
    (R : BldLOCXRes Mf hMf pB B H U S0 Tl Dt hnc hη Wn)
    (hwbE : (A.sp I.nl).fx.wb = sr2lnkrtTuWb6Body sr2lnkrtTuLayK Wn (sr2lnkrtTuAsWP5d_eT R.hb.Rc.sg Dt.Λ)
      (sr2lnkrtTuAsWP5d_eE R.hb.Rc.sg Dt.Λ) (sr2lnkrtTuAsWP5d_eP R.hb.Rc.sg Dt.Λ))
    (hnbE : (A.sp I.nl).fx.nb = sr2lnkrtTuNb6Body sr2lnkrtTuLayK Wn (sr2lnkrtTuAsWP5d_eT R.hb.Rc.sg Dt.Λ)
      (sr2lnkrtTuAsWP5d_eE R.hb.Rc.sg Dt.Λ) (sr2lnkrtTuAsWP5d_eP R.hb.Rc.sg Dt.Λ)
      (sr2lnkrtTuNxRlB R.hb.Rc.wr0 R.hb.Rc.wr1 R.hb.Rc.wr2 Dt.Λ R.hb.Rc.sg.sig_WnT)) :
    BldLOCKRes Mf hMf pB B H U Tl Dt hnc hη :=
  bldLOC2_RQ_toRPK tm sz hQc hΛ hksT hdgT hDm hks htmT des tt
    (bldLOC2_RX_toRQ7 tm sz hQc hΛ hksT hdgT hDm Des hAD GDes TF hNe R hwbE hnbE)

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


/-! # BLDRL a: the B6M residuals `hl` (lam call), `hn` (NL stage) and the cheap numeric/placement residuals (`ModSr2LayNestedKindRamTuAsASMBldRLa`)

Prefix `bldRL_`. Agent BLDRL, 2026-12-24. Backups `/tmp/asmBLDRLbak/`.

## TABLE (B6M residual -> producer, status)
| B6M field | producer here | inputs that stay residual |
|---|---|---|
| `hl` (lam call, depth `d+1+1`) | `bldRL_hl` = `sr2lnkrtTuAsGL_lam_meets` at depth `d+2` (`d+2+2 < depth` is `G.hd : (d+1)+3 < depth`), `lam := EnLamOf Γ g.t Y`, `Γ Y FT FA := sr2lnkreΓ sr2lnkreZ sr2lnkreFT sr2lnkreFA` (canonical), `Λ := ASMΛt L`, `wm := sr2lnkreWm`; `hbA hbT` from `rk_hbA/rk_hbT`; `hT hA` `rfl`; `hwA hwT` `bldRL_FA_wl/FT_wl`; `hvW hsp hsw` from `G` | `hC` (Ctx at `E`, per `μ1`, see `bldRL_ctxE`), `hXW hxX hW` (`X`, `16*EdStM ≤ word`), `hD` (`3 + dep (lamE) ≤ D`), program placement `hp hfp hq hdiv hpow hlog` (all PRODUCED by `bldRL_place` from `H.hin`) |
| `hn` (NL stage, `ChAStuff` at depth `d+1`) | `bldRL_hn` = `sr2lnkrtTuAsTL_nl` at `d_TL := d+1` (`G : TLG .. (d+1)`), `qf` forced to `bldRL_qf0` by the two `qf` hypotheses, `nl := bldRL_nl`, `TN := KT ..` | `N : TLNl` (numerics `nb nI` bounds, program `Pr`), `hC`, `hin` (the ID/Cb front tables lie in `[B0+LayK, ChAE)`) |
| `hpB1` | `rfl` after choosing `pB1 := WP1pB hT` | none |
| `hp` | `bldRL_place` (4th component), `pB := Prefill.entry hT tsz`, `pLam := Prefill.first hT tsz` | `H.hin` (`Sr2lnkraAt .. (TP17H .. ++ Prefill.extra ..)`) |
| `hbare` | `bldRL_place` (last component) | same |
| `hdl hw0 hw1 hw2 hbE` | `bldRL_cheap` from `G` + layout facts | `hlab`, `hID`, `hc37` (all from `sr2lnkrtTuAsASM_layout`) |
| `hlE` | `hlab` = `labelA g = q.nlA`, `q.nlA + nT + 1 = q.ibA ≤ liveEnd` (`sr2lnkrtTuAsASM_layout` + `Tight.ibFits`) | none beyond those |
| `hmk hnw` | `rfl`/`sr2lnkrtTuAsTP17_zties` at `z = TP17z ..` | none |
| `ht` | `T` is chosen as `240 + TL + TN + TB` | none |

Depth: no monotonicity lemma is needed (and `Meets` is NOT monotone upward in depth: `d + k ≤ lim.depth` is needed); `hl` is proved directly at `d+2`, `hn` at `d+1`.
Context at `E`: `bldRPG_C` gives `Ctx` at `E := ChAE`; `bldRL_ctxE` lifts it to any `E` with `ChAE ≤ E ≤ PB` from the ONE atom `extF` AT `E` (`E ≤ FR ∨ FR + nB (nTg + nF) ≤ B0`).
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light


section wl
variable (L : Sr2LaySpec) (nc : ℕ)

theorem bldRL_Wm_ge {g : ℕ} (hg : g < L.nb) :
    sr2lnksFT L nc g + sr2lnksFS L nc g + sr2lnksOT L nc g + sr2lnksOS L nc g + sr2lnksTG L nc g +
      sr2lnksCH L nc g + sr2lnksUS L nc g + sr2lnkreHi L nc g + sr2lnkreYi L nc g ≤ sr2lnkreWm L nc := by
  have h := Finset.single_le_sum (f := fun g => sr2lnksFT L nc g + sr2lnksFS L nc g +
    sr2lnksOT L nc g + sr2lnksOS L nc g + sr2lnksTG L nc g + sr2lnksCH L nc g + sr2lnksUS L nc g +
    sr2lnkreHi L nc g + sr2lnkreYi L nc g)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hg)
  unfold sr2lnkreWm
  exact h

theorem bldRL_FA_wl {y : ℕ} (hy : y ∈ (sr2lnkreFA L nc).wl) : y ≤ sr2lnkreWm L nc := by
  simp only [sr2lnkreFA, List.mem_map, List.mem_range] at hy
  obtain ⟨i, hi, rfl⟩ := hy
  have := bldRL_Wm_ge L nc (g := i / 5) (by omega)
  split_ifs <;> omega

theorem bldRL_FT_wl {y : ℕ} (hy : y ∈ (sr2lnkreFT L nc).wl) : y ≤ sr2lnkreWm L nc := by
  simp only [sr2lnkreFT, List.mem_map, List.mem_range] at hy
  obtain ⟨i, hi, rfl⟩ := hy
  have := bldRL_Wm_ge L nc (g := i / 2) (by omega)
  split_ifs <;> omega

end wl


/-- Cheap numeric residuals of `B6M` from the `TLG` bundle and the layout ties. -/
theorem bldRL_cheap {lim : Limits} {g : Sr2lnkrtTuHv} {z : Sr2lnkrtTuSz} {d PB D B0 E Zb : ℕ}
    (G : Sr2lnkrtTuTLG lim g z (d + 1) PB D B0 E Zb)
    (hID : Sr2lnkrtTuAsPrefill.idA g = sr2lnkrtTuChAID B0 z) (hEle : sr2lnkrtTuChAE B0 z ≤ E)
    (hlab : Sr2lnkrtTuAsPrefill.labelA g + g.nT ≤ E) :
    E ≤ PB ∧ d + 1 < lim.depth ∧ 13 ≤ lim.word ∧
    ((Sr2lnkrtTuAsPrefill.labelA g : ℕ) : ℤ) ≤ lim.word ∧ ((Sr2lnkrtTuAsPrefill.idA g : ℕ) : ℤ) ≤ lim.word := by
  have hE := G.hEPB
  have hsp := G.hsp
  have h1 := G.one
  have hWB := (sr2lnkrtTuAsF_lay_le B0 z)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hWB, _⟩ := hWB
  have hWBe : sr2lnkrtTuLayWB B0 z = sr2lnkrtTuChAID B0 z + (5 * z.nT + 2) := rfl
  have hKE := G.hKE
  refine ⟨hE, by have := G.hd; omega, ?_, G.le (by omega), G.le ?_⟩
  · have := G.le (x := 13) (by omega)
    simpa using this
  · rw [hID]
    have hz := G.hnTz
    omega

set_option maxHeartbeats 4000000 in
/-- **`hl` of `B6M`**: the lam fill stage at depth `d + 1 + 1` (canonical `Γ Y FT FA Λt`). -/
theorem bldRL_hl {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested} {hL : Sr2LaySpecOK S L} {nc : ℕ}
    {om : Sr2lnkxOm L nc} {η : ℚ} {N : ℕ} {es : List ℕ}
    {lim : Limits} {P' : Program} {d PB D B0 E Zb TL X fp q iDiv iPow iLog pLam : ℕ} {z : Sr2lnkrtTuSz} {g : Sr2lnkrtTuHv}
    {Mfr : (ℕ → ℤ) → Prop} {ks dg : ℕ → ℕ} {Dm : ℕ} {lam : ℕ → ℕ}
    (G : Sr2lnkrtTuTLG lim g z (d + 1) PB D B0 E Zb)
    (hC : ∀ μ1, Mfr μ1 → Sr2lnkrtTuCtx (sr2lnkrtTuAsASMΛt L) lim.word lim.space PB D B0 E μ1 g ks dg Dm)
    (hc37 : g.ex 37 = sr2lnkrtTuChAE B0 z) (hlab : Sr2lnkrtTuAsPrefill.labelA g + g.nT ≤ E)
    (hKc : g.Kc = (sr2lnkreΓ hk hL nc om η N es).Kc) (hks : ks = (sr2lnkreΓ hk hL nc om η N es).ks)
    (hlam : lam = fun i => sr2lnkrtEdEnLamOf (sr2lnkreΓ hk hL nc om η N es) g.t (sr2lnkreZ hk hL nc om η N es) i)
    (hxX : g.nTg ≤ X) (hXW : (X : ℤ) ≤ lim.word)
    (hW : ((16 * sr2lnkrtEdStM (g.t * (sr2lnkrtTuAsASMΛt L).G * g.Kc * 5) (g.t * (sr2lnkrtTuAsASMΛt L).G * g.Kc * 2) g.Kc
      (sr2lnkrtTuAsASMΛt L).G g.t (sr2lnkreFA L nc).wl.length (sr2lnkreFT L nc).wl.length (sr2lnkreWm L nc)
      ((sr2lnkreFA L nc).bs (sr2lnkrtTuAsASMΛt L) g.t g.Kc ks).prod ((sr2lnkreFT L nc).bs (sr2lnkrtTuAsASMΛt L) g.t g.Kc ks).prod X : ℕ) : ℤ) ≤ lim.word)
    (hp : P'[pLam]? = some (sr2lake3sStBody fp (sr2lnkrtTuHvL g 0 0 0).length)) (hfp : P'[fp]? = some (sr2lake3FillBody q))
    (hq : P'[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (Sr2lnkrtTuAsPrefill.lamE L nc)))
    (hdiv : P'[iDiv]? = some srDivNatBody) (hpow : P'[iPow]? = some paPow2Body) (hlog : P'[iLog]? = some srLog2Body)
    (hD : 3 + sr2lnkrexDep (Sr2lnkrtTuAsPrefill.lamE L nc) ≤ D)
    (hTL : TL = sr2lnkrtTuKT (sr2lnkrtTuHvL g 0 0 0).length g.nTg
        (200 + sr2lnkrtEdTtLT (g.t * (sr2lnkrtTuAsASMΛt L).G * g.Kc * 5) (g.t * (sr2lnkrtTuAsASMΛt L).G * g.Kc * 2)
          (sr2lnkreFA L nc).wl.length (sr2lnkreFT L nc).wl.length (sr2lnkreWm L nc) X
          ((sr2lnkreFA L nc).bs (sr2lnkrtTuAsASMΛt L) g.t g.Kc ks).prod ((sr2lnkreFT L nc).bs (sr2lnkrtTuAsASMΛt L) g.t g.Kc ks).prod +
          80 * (sr2lnkrtTuHvL g 0 0 0).length)) :
    ∀ μ₁, Mfr μ₁ → ∀ μ₂, Sr2lnkrtTuExt PB D B0 E μ₁ μ₂ →
      Meets lim P' pLam (d + 1 + 1) (Sr2lnkrtTuAsPrefill.lamVals g B0 PB) μ₂ TL
        (sr2lnkrtTuKPost PB D (g.ex 37) g.nTg B0 (sr2lnkrtTuHvL g 0 0 0) lam μ₂) := by
  intro μ₁ hm μ₂ hx
  subst hlam hTL
  have C := hC μ₁ hm
  have hlen := sr2lnkrtTuHvL_len g 0 0 0
  have hh := Sr2lnkrtTuAsPrefill.header_le B0 z
  have hKE := G.hKE
  have hd := G.hd
  have hl := hlab
  unfold Sr2lnkrtTuAsPrefill.labelA at hl
  have hbA := rk_hbA hk hL nc om η N es (sr2lnkrtTuAsASMΛt L) rfl g.t g.Kc ks hKc hks
  have hbT := rk_hbT hk hL nc om η N es (sr2lnkrtTuAsASMΛt L) rfl g.t g.Kc ks hKc hks
  have hq' : P'[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog
      (sr2lnkrtTuKPhE 0 (sr2lnkrtTuHvL g 0 0 0).length
        (sr2lnkrtTuAsGLlamB (sr2lnkreFT L nc) (sr2lnkreFA L nc) (sr2lnkrtTuAsASMΛt L) (sr2lnkrtTuHvL g 0 0 0).length))) := by
    rw [hlen]; exact hq
  have hD' : 3 + sr2lnkrexDep (sr2lnkrtTuKPhE 0 (sr2lnkrtTuHvL g 0 0 0).length
        (sr2lnkrtTuAsGLlamB (sr2lnkreFT L nc) (sr2lnkreFA L nc) (sr2lnkrtTuAsASMΛt L) (sr2lnkrtTuHvL g 0 0 0).length)) ≤ D := by
    rw [hlen]; exact hD
  exact sr2lnkrtTuAsGL_lam_meets (lim := lim) (P := P') (p := pLam) (d := d + 1 + 1) (fp := fp) (q := q)
    (iDiv := iDiv) (iPow := iPow) (iLog := iLog) (D := D) (Λ := sr2lnkrtTuAsASMΛt L) (PB := PB) (B0 := B0) (E := E)
    (μ0 := μ₁) (μ := μ₂) (h := g) (ks := ks) (dg := dg) (Dm := Dm) C hx (H := B0) (A := g.ex 37)
    ⟨le_rfl, by omega⟩ ⟨by omega, by omega⟩ (Or.inl (by omega))
    (Γ := sr2lnkreΓ hk hL nc om η N es) (sr2lnkreZ hk hL nc om η N es) (FT := sr2lnkreFT L nc) (FA := sr2lnkreFA L nc)
    (wm := sr2lnkreWm L nc) (X := X) hbA hbT rfl rfl (fun y hy => bldRL_FA_wl L nc hy) (fun y hy => bldRL_FT_wl L nc hy)
    hxX hp hfp hq' hdiv hpow hlog hD' G.hsp G.sw (by omega)
    (G.hvW (off := 0) (m := 0) (dv := 0) (by omega) (by omega) (by omega)) hXW hW

/-- The unique `qf` allowed by the two pointwise hypotheses of `hn`. -/
def bldRL_qf0 (tau : ℕ → ℕ) (z : Sr2lnkrtTuSz) (i : ℕ) : ℕ :=
  if i < z.nT then (sr2lnkrtTuAsASMCQf0 tau z.nE i).toNat else 0

theorem bldRL_qf_eq {tau : ℕ → ℕ} {z : Sr2lnkrtTuSz} {qf : ℕ → ℕ}
    (h2 : ∀ i, z.nT ≤ i → qf i = 0) (h3 : ∀ i < z.nT, (qf i : ℤ) = sr2lnkrtTuAsASMCQf0 tau z.nE i) :
    qf = bldRL_qf0 tau z := by
  funext i
  unfold bldRL_qf0
  by_cases hi : i < z.nT
  · rw [if_pos hi]; have := h3 i hi; omega
  · rw [if_neg hi]; exact h2 i (by omega)

/-- The NL table value (independent of `qf`: it only reads `Q.bv (bldRL_qf0 ..)`). -/
def bldRL_nl (g : Sr2lnkrtTuHv) (tau : ℕ → ℕ) (z : Sr2lnkrtTuSz) (Q : Sr2lnkrtTuAsTLFDat) : ℕ → ℕ :=
  sr2lnkrtTuBqSVal (fun c => c) g.nT 1 (fun τ _ _ => sr2lnkrtTuTlNlV (g.ex 4) (Q.bv (bldRL_qf0 tau z)) τ)

/-- **`hn` of `B6M`**: the NL stage `ChAStuff` at depth `d + 1` (`sr2lnkrtTuAsTL_nl` at `d_TL := d + 1`). -/
theorem bldRL_hn {lim : Limits} {P' : Program} {d PB D B0 E Zb TN hT nb : ℕ} {z : Sr2lnkrtTuSz} {g : Sr2lnkrtTuHv}
    {Mfr : (ℕ → ℤ) → Prop} {Λ : Sr2lnkrexrL} {ks dg : ℕ → ℕ} {Dm : ℕ} {tau : ℕ → ℕ} {Q : Sr2lnkrtTuAsTLFDat} {nl : ℕ → ℕ}
    (G : Sr2lnkrtTuTLG lim g z (d + 1) PB D B0 E Zb)
    (hC : ∀ μ1, Mfr μ1 → Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ1 g ks dg Dm)
    (N : Sr2lnkrtTuTLNl lim P' g D B0 E Zb (sr2lnkrtTuAsNU1P hT 7) (Sr2lnkrtTuAsPrefill.labelA g) nb (g.ex 4) g.Cb z.nT
      sr2lnkrtTuSlCb (sr2lnkrtTuSlEx 4) (Q.bv (bldRL_qf0 tau z)))
    (hc37 : g.ex 37 = sr2lnkrtTuChAE B0 z) (hEle : sr2lnkrtTuChAE B0 z ≤ E)
    (hID : Sr2lnkrtTuAsPrefill.idA g = sr2lnkrtTuChAID B0 z) (hCb : g.Cb = sr2lnkrtTuLayCb B0 z)
    (hin : ∀ t ∈ Sr2lnkrtTuAsPrefill.inputs B0 z (Q.bv (bldRL_qf0 tau z)),
      B0 + sr2lnkrtTuLayK ≤ t.1 ∧ t.1 + t.2.1 ≤ sr2lnkrtTuChAE B0 z)
    (hnl : nl = bldRL_nl g tau z Q)
    (hTN : TN = sr2lnkrtTuKT sr2lnkrtTuLayK g.nT (sr2lnkrtTuBqT sr2lnkrtTuLayK nb g.nT 200)) :
    ∀ μ₁, Mfr μ₁ → ∀ qf : ℕ → ℕ,
      (∀ i < z.nT, qf i < z.nE ∧ tau (qf i) = i) → (∀ i, z.nT ≤ i → qf i = 0) →
      (∀ i < z.nT, (qf i : ℤ) = sr2lnkrtTuAsASMCQf0 tau z.nE i) →
      Sr2lnkrtTuChAStuff lim P' (d + 1) PB D B0 E μ₁
        ⟨sr2lnkrtTuAsNU1P hT 7, Sr2lnkrtTuAsPrefill.labelA g, g.nT, B0, sr2lnkrtTuHvL g (Sr2lnkrtTuAsPrefill.idA g) g.nT 1, nl, TN⟩
        (Sr2lnkrtTuAsPrefill.inputs B0 z (Q.bv qf)) := by
  intro μ₁ hm qf _ h2 h3
  have hq := bldRL_qf_eq h2 h3
  subst hq hnl hTN
  have hnT := G.hnTz
  have hdone : ∀ t ∈ Sr2lnkrtTuAsPrefill.inputs B0 z (Q.bv (bldRL_qf0 tau z)),
      B0 + sr2lnkrtTuLayK ≤ t.1 ∧ t.1 + t.2.1 ≤ E ∧
        (t.1 + t.2.1 ≤ Sr2lnkrtTuAsPrefill.labelA g ∨ Sr2lnkrtTuAsPrefill.labelA g + g.nT ≤ t.1) := by
    intro t ht
    obtain ⟨a, b⟩ := hin t ht
    refine ⟨a, by omega, Or.inl ?_⟩
    unfold Sr2lnkrtTuAsPrefill.labelA
    omega
  have hmemO : (Sr2lnkrtTuAsPrefill.idA g, g.nT + 1, fun i => i) ∈
      Sr2lnkrtTuAsPrefill.inputs B0 z (Q.bv (bldRL_qf0 tau z)) := by
    rw [hID, hnT]; simp [Sr2lnkrtTuAsPrefill.inputs]
  have hmemC : (g.Cb, z.nT, Q.bv (bldRL_qf0 tau z)) ∈
      Sr2lnkrtTuAsPrefill.inputs B0 z (Q.bv (bldRL_qf0 tau z)) := by
    rw [hCb]; simp [Sr2lnkrtTuAsPrefill.inputs]
  exact sr2lnkrtTuAsTL_nl (ID := Sr2lnkrtTuAsPrefill.idA g) G (hC μ₁ hm) N (by decide) rfl (by decide)
    (sr2lnkrtTuAsTM_hvex g _ _ _ 4 _ (by norm_num) rfl) hdone hmemO hmemC

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDRS d: the BLDRL producers plugged into `BldRORes'` fields `hl`/`hn` (`ModSr2LayNestedKindRamTuAsASMBldRSd`)

Agent BLDRS. `BldRLnRes` = the residual inputs of `bldRL_hn` at the Case types; `bldRS_hn` produces the field `hn` of `BldRORes'` for `nl := bldRL_nl ..`, `TN := KT ..`.

## TABLE (`BldRLnRes`; producers elsewhere)
| field | meaning | producer |
|---|---|---|
| `nb` | NL-stage count | CHOICE (TLNl) |
| `G` | `TLG lim g z (dp+1) PB Bnd B0 liveEnd Zfront` | TLR `r4_*` data (TL0/TL1 suppliers) |
| `hC` | `Ctx Λ .. liveEnd μ1 g ks dg Dm` per `μ1` with `rpfMfr` | `bldRPG_C` + `bldRL_ctxE` (atom `extF` at `liveEnd`) |
| `N` | `TLNl` (program `Pr`, numerics) | TL1 suppliers |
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

structure BldRLnRes (I : Sr2lnkrtTuAsASMCase A) (nE CLS : ℕ) (U : I.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData) : Type where
  nb : ℕ
  G : Sr2lnkrtTuTLG I.lim (I.roG nE CLS) (I.shape nE) (I.dp + 1) I.PB I.RPGBnd I.B0 I.liveEnd I.Zfront
  hC : ∀ μ1, I.rpfMfr μ' μ1 → Sr2lnkrtTuCtx Dt.Λ I.lim.word I.lim.space I.PB I.RPGBnd I.B0 I.liveEnd μ1 (I.roG nE CLS) Dt.ks Dt.dg Dt.Dm
  N : Sr2lnkrtTuTLNl I.lim I.P (I.roG nE CLS) I.RPGBnd I.B0 I.liveEnd I.Zfront (sr2lnkrtTuAsNU1P I.hT 7)
    (Sr2lnkrtTuAsPrefill.labelA (I.roG nE CLS)) nb ((I.roG nE CLS).ex 4) (I.roG nE CLS).Cb (I.shape nE).nT
    sr2lnkrtTuSlCb (sr2lnkrtTuSlEx 4) ((Dt.Q0d).bv (bldRL_qf0 U.tau (I.shape nE)))
  hID : Sr2lnkrtTuAsPrefill.idA (I.roG nE CLS) = sr2lnkrtTuChAID I.B0 (I.shape nE)
  hCb : (I.roG nE CLS).Cb = sr2lnkrtTuLayCb I.B0 (I.shape nE)
  hin : ∀ t ∈ Sr2lnkrtTuAsPrefill.inputs I.B0 (I.shape nE) (Dt.Q0d.bv (bldRL_qf0 U.tau (I.shape nE))),
      I.B0 + sr2lnkrtTuLayK ≤ t.1 ∧ t.1 + t.2.1 ≤ sr2lnkrtTuChAE I.B0 (I.shape nE)

/-- The `hn` field of `BldRORes'` for `nl := bldRL_nl ..`, `TN := KT ..`. -/
theorem bldRS_hn (U : I.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData) (hEle : sr2lnkrtTuChAE I.B0 (I.shape nE) ≤ I.liveEnd)
    (R : BldRLnRes I nE CLS U Dt) :
    ∀ μ₁, I.rpfMfr μ' μ₁ → ∀ qf : ℕ → ℕ,
      (∀ i < (I.shape nE).nT, qf i < (I.shape nE).nE ∧ U.tau (qf i) = i) → (∀ i, (I.shape nE).nT ≤ i → qf i = 0) →
      (∀ i < (I.shape nE).nT, (qf i : ℤ) = sr2lnkrtTuAsASMCQf0 U.tau (I.shape nE).nE i) →
      Sr2lnkrtTuChAStuff I.lim I.P (I.dp + 1) I.PB I.RPGBnd I.B0 I.liveEnd μ₁
        ⟨sr2lnkrtTuAsNU1P I.hT 7, Sr2lnkrtTuAsPrefill.labelA (I.roG nE CLS), (I.roG nE CLS).nT, I.B0,
          sr2lnkrtTuHvL (I.roG nE CLS) (Sr2lnkrtTuAsPrefill.idA (I.roG nE CLS)) (I.roG nE CLS).nT 1,
          bldRL_nl (I.roG nE CLS) U.tau (I.shape nE) Dt.Q0d,
          sr2lnkrtTuKT sr2lnkrtTuLayK (I.roG nE CLS).nT (sr2lnkrtTuBqT sr2lnkrtTuLayK R.nb (I.roG nE CLS).nT 200)⟩
        (Sr2lnkrtTuAsPrefill.inputs I.B0 (I.shape nE) (Dt.Q0d.bv qf)) :=
  bldRL_hn (Mfr := I.rpfMfr μ') R.G R.hC R.N rfl hEle R.hID R.hCb R.hin rfl rfl

end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDRS b: `BldRIRes'` (saved-tables `RO'`) and `bldRIF_sy'` (`ModSr2LayNestedKindRamTuAsASMBldRSb`)

Agent BLDRS. Copy of `BldRIg` with `RO : BldRORes` replaced by `RO' : BldRORes'` (RSa); `O := bldRO_O' S0 R.RO' S0.tight hset hF`, `hdn := bldRO_hdn' R.RO'`.

## TABLE of `BldRIRes'` (change vs `BldRIRes`)
| field | status |
|---|---|
| `RO' : BldRORes'` | R (sub-record; see the TABLE of `ModSr2LayNestedKindRamTuAsASMBldRSa`; `ha`/`hlE` derived by `bldRD_ha`, the rest of the B6M hypotheses are fields, with RLa producers `bldRL_hl bldRL_hn bldRL_place bldRL_cheap`) |
| all other fields | unchanged (`hpos hΛ hksT hBud RA EA hTfin hcfgHb BC hY1 TM habs`); `hΛ hksT hBud hcfgHb` are provable by `bldRD_RIpins` for `Dt := bldRD_Dt ..` |
| `fin'` | `BldRTFin` with `hdn := bldRO_hdn' R.RO'` |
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

abbrev BldRSPF2I (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type :=
  Sr2lnkrtTuAsASMRPFRes2I I.lim I.P I.dp I.μ I.args I.post (A.T 0 I.N I.es) I.i I.Ywide (sr2lnkreDn18WnC L nc) (I.loc r) (I.mem μ') (sr2lnkrtTuAsWP1c m) (sr2lnkrmM L.nb) I.PB I.numJ I.nP (L.np - 1) I.scr I.steps I.geo.Kc (I.split.nTag I.steps) (I.split.nFam I.steps) (I.split.nBlk I.steps) I.PA (I.geo.PV I.steps) (sr2lnkrtTuAsWP1pdiv I.hT I.tsz) (sr2lnkrtTuAsWP1ppv I.hT I.tsz) (I.nl + 1) (I.nl + 2) I.nl sr2lnkrtTuAsWP3Dpv I.pvTime (sr2lnkrtTuAsWP3E L nc) I.EDG nE CLS nT I.TUP I.N I.B0 (I.shape nE) (I.hT + 61) (Sr2lnkrtTuAsPrefill.entry I.hT I.tsz) (sr2lnkrtTuAsWP1pIB I.hT) Dt.Tfr Dt.Tb Dt.Tib (I.rpfMfr μ') (I.rpfMb nE U Dt μ') (I.rpfMt nE Dt μ') (I.roMu nE Dt μ') (I.fullQ nE) (I.fullU nE).FiIB (I.fullU nE) I.PB I.RPGBnd I.liveEnd Dt.done0 I.numR I.numJ I.fam.nPv sr2lnkrtTuAsWP1jFR sr2lnkrtTuAsWP1jPOOL (sr2lnkrtTuAsWP1jPB m) (sr2lnkrtTuAsWP1K m) I.FR I.POOL (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) (bldRPpl B H U Dt) (sr2lnkrtTuAsWP1K2 m) (sr2lnkrtTuAsWP1K3 m) I.hT Dt.Q0d U.qf I.Ztail Dt.Λ Dt.ks Dt.dg Dt.Dm (sr2lnkrtTuAsWP1pS I.hT) (sr2lnkrtTuAsWP1pG I.hT) (sr2lnkrtTuAsTP6Fin (sr2lnkrtTuAsWP7Fl (sr2lnkrtTuAsWP1c m) (sr2lnkrtTuAsWP1K m + 528) 4) (I.hT + 78 + I.tsz) (sr2lnkrtTuAsWP7Js (sr2lnkrtTuAsWP1K m + 528))) (I.Tld + 5) Dt.Tfin Dt.cP Dt.cF Dt.Zc Dt.Y1 Dt.Q0 Dt.nU Dt.mE Dt.nSE Dt.nE2 Dt.mL Dt.nSL Dt.nI Dt.nT2 Dt.cR Dt.cJ I.hb m (sr2lnkrmNp L.nb 0) (sr2lnkrtTuAsASMEdC QE.c0 η) (sr2lnkrtTuAsASMEdD L nc om QE.d0 η) (sr2lnkrtTuAsWP1sb m) I.EDG I.numI I.w Dt.doneIB (sr2lnkrtTuAsWP1Lp1 I.hT) (sr2lnkrtTuAsWP1Lp2 I.hT) (sr2lnkrtTuAsWP1J1 (sr2lnkrtTuAsWP1c m) sr2lnkrtTuAsWP1jFR sr2lnkrtTuAsWP1jPOOL (sr2lnkrtTuAsWP1jPB m) (sr2lnkrtTuAsWP1K m) (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) (bldRPpl B H U Dt)) I.RPGPh (sr2lnkrtTuAsASMRPPSh I.hT I.tsz) (sr2lnkrtTuAsASMCpyJX m) (sr2lnkrtTuAsASMCpyJD m) (sr2lnkrtTuAsASMCpyJN m) (sr2lnkrtTuAsASMCpyJB m) (2 ^ (sr2lnkrtTuAsWP4eS L nc η + 6)) (sr2lnkrtTuAsASMWideK L nc om η) I.ps S L hk hL nc om η I.es I.label I.cn I.numR I.csr.T_TAB I.csr.E_OFF I.csr.E_I I.csr.E_D I.csr.L_OFF I.csr.L_VAL I.PH (I.csr.eOff I.numR) (I.csr.lOff (I.numR * I.numJ)) L.nb I.numI

/-- **THE ONE RESIDUAL** of the integrated run. See the TABLE in the file docstring. -/
structure BldRIRes' (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type where
  RO' : BldRORes' B H U Tl Dt hnc hη
  hpos : 0 < nE
  hΛ : Dt.Λ = sr2lnkrtTuAsASMΛt L
  hksT : ∀ g < L.nb, (Dt.ks g : ℤ) = (sr2lnkraPar L nc η 0 [] I.N I.es).getD (sr2lnkrmM L.nb + 32 + g) 0
  hBud : Dt.Bud = I.PB
  hNc : sr2lnkrtTuAsWP4eS L nc η + 6 ≤ I.N
  RA : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), BldRTAtI B H U Dt μ1 hm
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

@[expose] public section


/-!
# BLDRA e: fifth shrink of `BldRTAt` (primed; supersedes `BldRAd`; adds `x4_hd` = `bldG_hd4`, `i_hAr` = `NU5_lay` from `Tight.placement.1` and the residual `x4_hE`)

Agent BLDRA, 2026-12-24. `Sr2lnkrtTuAsASMBldRAeAt` = `BldRTAt` minus 20 derived = 31 residual. New canonical `Dt := bldRB_Dt` (= `bldRD_Dt` with `ks := geo.ks`, `w8 := T5w ..`, `cfg := bldRB_cfgE ..`).
`ks := geo.ks` (not `par.toNat`): `Γ.ks` is `0` beyond `nb`, so `d_hks : ks = Γ.ks` (function equality) was FALSE for `bldRD_Dt.ks` (`par.getD (kOff+g)` for `g >= nb`); `hksT` is now proved from the header (`B.header ..hks`, as in `bldRM_CA`).
## TABLE (delta to BldRAc)
| field | status | producer |
|---|---|---|
| `d_hks` `d_hcfg` | D | choice of `Dt.ks`, `Dt.cfg` (rfl) |
| `d_hG` | D | `Λt L .G = L.nb = sr2lnklG ent` (`sr2lnks_G`) |
| `d_htG` | D | `0 < steps` (`sr2lnkv_T_ge`, `H.hNall`, `H.pre.dom`) times `L.nb >= 1` |
| `d_hnP1` | D | `π : Fin numJ -> Fin nP`, `1 <= numJ` (`U.r4_h1J`): `Fin.pos` |
| `d_Wb` | D | `space <= word` from `H.hwide, H.hlim`; `1 <= space` from `H.gap` |
| `d_G` | D | `WP5dGap`: `hex54` (WP1cEx slot 54), `hWc` (`Dn18_nktW_eq`), `hnW rfl`, `hnB rfl`, `hnPv` (`Ok.nPv_eq`) |
| `d_hNW` | D | `WP5d_ex54` |
| others | as BldRAc | |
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
structure Sr2lnkrtTuAsASMBldRAeAt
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
  i_hnW : h.nW ≤ Zb
  i_hnCls : F.nCls ≤ Zb
  r5_hmV : (pl.itm.VOF, pl.itm.nV, pl.itm.vofv) ∈ done0
  r5_hmR : (pl.itm.RCL, pl.itm.nR, pl.itm.rclv) ∈ done0
  r5_hmP : pl.itm.PH = pl.ph.A
  r5_hrclLt : ∀ τ < h.nT, ∀ ρ < pl.lab.cR τ, ∀ g < pl.lab.nLab τ, (pl.lab.vOf τ ρ g).isSome → pl.lab.rcl τ ρ g < F.nCls
  r4_hHv : ∀ s, 3 ≤ s → s < sr2lnkrtTuLayK → sr2lnkrtTuHvf h 0 0 0 s ≤ lim.space + 4000 * Zb
  r4_hbv : ∀ q < pl.nE, pl.lab.eg (pl.xq q) ≤ pl.Bd ∧ (pl.F.cls ((pl.xq q).1, pl.π (pl.xq q).2.1)).val ≤ pl.Bd ∧ pl.lab.erow (pl.xq q) ≤ pl.Bd ∧ pl.lab.ename (pl.xq q) ≤ pl.Bd ∧ pl.a1q q ≤ pl.Bd ∧ h.DWE + q * h.nW ≤ lim.space ∧ pl.lab.cR (pl.lab.etup (pl.xq q)) ≤ pl.Bd ∧ pl.lab.cJ (pl.lab.etup (pl.xq q)) ≤ pl.Bd ∧ numR ≤ pl.Bd ∧ pl.nP ≤ pl.Bd ∧ numJ ≤ pl.Bd ∧ nPv ≤ pl.Bd ∧ h.nW ≤ pl.Bd
  r4_hnB : 16 * (8 * pl.nE + 10) ≤ pl.Bd
  r4_hpOutZ : pOut ≤ Zb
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

/-- The residual at the single choice of data. -/
abbrev BldRAeAtI (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Dt : Sr2lnkrtTuAsASMBldBData) (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1) : Type :=
  Sr2lnkrtTuAsASMBldRAeAt I.split I.steps (I.split.fp I.steps I.φ) I.inst (I.fam.pv I.π) (I.fam.frame I.φ) Dt.cfg
    (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) (I.shape nE) (I.rtCsr B H μ1 hm) I.ξ I.B0 0 (L.np - 1) I.nP U.lst U.qf
    I.bldBoff I.bldBpj (I.bldBER nE U.xq) U.xq Dt.a1q (I.fullQ nE).phA Dt.vofB Dt.rclB I.lim I.P I.dp I.PB I.RPGBnd I.liveEnd I.Ztail
    Dt.done0 Dt.Λ Dt.ks Dt.dg Dt.Dm (sr2lnkrtTuAsWP1pS I.hT) (sr2lnkrtTuAsWP1pG I.hT) (bldRPpl B H U Dt) Dt.w8
    (bldMJ_sg L nc om I.lim.space I.Zfront) (I.hT) (I.PH) (sr2lnkreWm L nc) (sr2lnkrtTuAsQTDbT (Sr2lnkrtTuAsBldA.sg L nc om).sig_WnT (I.geo.nktNPos I.steps) (sr2lnkreWm L nc)) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreDn18WnC L nc) (I.geo.phis) (I.TUP) (I.PH) (I.POOL) (I.EDG) (CLS) (L.nb) (U.fin) ((I.fam.tups I.φ sr2lcξ0).map fun c => (c.pop, c.sig)) (A.body I.nl I.hb (sr2lnkrmNp L.nb 0)) (QE.body η I.nl (I.hb + 1) (sr2lnkrmNp L.nb 0)) (sr2lnkrtTuAsTDPDivBody (I.nl + 1) (I.nl + 2) I.nl) (sr2lnkrexBody 3 2 (I.nl + 1) (I.nl + 2) I.nl (sr2lnkrtTuAsWP3E L nc)) (QE.H η I.nl (I.hb + 1) (sr2lnkrmNp L.nb 0)) (A.sp I.nl) (I.nl) (I.i) (I.hb) (I.cn) (nE) (I.split.nBlk I.steps) (I.split.nTag I.steps / I.split.nFam I.steps) (I.split.nFam I.steps) (I.numJ) (I.nP) (I.PA) (I.split.nTag I.steps) (fun idx => sr2lnkrtTuAsTQwe I.split I.steps (I.split.fp I.steps I.φ) (I.fam.pv I.π) U.lst (idx / (3 * I.split.nBlk I.steps)) (idx % (3 * I.split.nBlk I.steps))) (I.N) (sr2lnkraE S L η I.N I.es) (sr2lnkraE S L η I.N I.es - (S.st (I.es.map (srExchRate I.N))).A - η) (24 * (sr2lnkrtTuAsSZM L nc η : ℝ)^6) (24 * (sr2lnkrtTuAsSZHM L nc η : ℝ)^6) (24 * (sr2lnkrtTuAsSZIM L nc η : ℝ)^7) (sr2lnkrtTuFiIB I.label I.label.nT) (sr2lnkrtTuFeRB I.label I.label.nT) (sr2lnkrtTuFeSB I.label I.label.nT) (nE) (I.geo.nktNPos I.steps) (L.nb) (sr2lnkrtTuFiIB I.label I.label.nT) (I.inst.capA) (sr2lnkrtTuFiIB I.label I.label.nT)



/-- **The residual of the primed TL'/BE'** over the canonical `Dt := bldRB_Dt`. -/
structure BldRAeFin (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData) : Type where
  hdn : ∀ t ∈ (bldRB_Dt B H U hnc hη tm sz F).done0, t.1 + t.2.1 ≤ sr2lnkrtTuChAE I.B0 (I.shape nE)
  hpos : 0 < nE
  hd0 : (bldRB_Dt B H U hnc hη tm sz F).done0 = sr2lnkrtTuAsASMBldI_done0 I.B0 (I.shape nE) (I.roHx nE CLS) I.hT
    (bldRB_Dt B H U hnc hη tm sz F).Q0d (sr2lnkrtTuAsASMBldI_qfc U.tau (I.shape nE).nE (I.shape nE).nT)
  RA : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), BldRAeAtI B H U (bldRB_Dt B H U hnc hη tm sz F) μ1 hm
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
# BLDRA f: sixth shrink (adds `i_hnCls` `i_hnW` `r4_hpOutZ`; the threshold hypothesis `hNc : WP4eS L nc η + 6 ≤ I.N` comes from choosing `Ne ≥ WP4eS+6` (`Neu ≥ Ne`, `Ok.hN`), no edit of BldA). Earlier: fifth shrink of `BldRTAt` (primed; supersedes `BldRAd`; adds `x4_hd` = `bldG_hd4`, `i_hAr` = `NU5_lay` from `Tight.placement.1` and the residual `x4_hE`)

Agent BLDRA, 2026-12-24. `Sr2lnkrtTuAsASMBldRAfAt` = `BldRTAt` minus 23 derived = 28 residual. New canonical `Dt := bldRB_Dt` (= `bldRD_Dt` with `ks := geo.ks`, `w8 := T5w ..`, `cfg := bldRB_cfgE ..`).
`ks := geo.ks` (not `par.toNat`): `Γ.ks` is `0` beyond `nb`, so `d_hks : ks = Γ.ks` (function equality) was FALSE for `bldRD_Dt.ks` (`par.getD (kOff+g)` for `g >= nb`); `hksT` is now proved from the header (`B.header ..hks`, as in `bldRM_CA`).
## TABLE (delta to BldRAc)
| field | status | producer |
|---|---|---|
| `d_hks` `d_hcfg` | D | choice of `Dt.ks`, `Dt.cfg` (rfl) |
| `d_hG` | D | `Λt L .G = L.nb = sr2lnklG ent` (`sr2lnks_G`) |
| `d_htG` | D | `0 < steps` (`sr2lnkv_T_ge`, `H.hNall`, `H.pre.dom`) times `L.nb >= 1` |
| `d_hnP1` | D | `π : Fin numJ -> Fin nP`, `1 <= numJ` (`U.r4_h1J`): `Fin.pos` |
| `d_Wb` | D | `space <= word` from `H.hwide, H.hlim`; `1 <= space` from `H.gap` |
| `d_G` | D | `WP5dGap`: `hex54` (WP1cEx slot 54), `hWc` (`Dn18_nktW_eq`), `hnW rfl`, `hnB rfl`, `hnPv` (`Ok.nPv_eq`) |
| `d_hNW` | D | `WP5d_ex54` |
| others | as BldRAc | |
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
structure Sr2lnkrtTuAsASMBldRAfAt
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
  r5_hmV : (pl.itm.VOF, pl.itm.nV, pl.itm.vofv) ∈ done0
  r5_hmR : (pl.itm.RCL, pl.itm.nR, pl.itm.rclv) ∈ done0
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

theorem bldRF_nCls (S0 : BldBStart I r μ' CLS nE nT) : (I.fam.frame I.φ).nCls ≤ I.Ztail :=
  (show I.PA * I.numR ≤ I.Zb from S0.addr.c).trans I.count_le_tail

theorem bldRF_nW (H : I.Ok) (S0 : BldBStart I r μ' CLS nE nT) (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hη : 0 < η) :
    (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))).nW ≤ I.Ztail := by
  have T := S0.tight
  unfold Tight at T
  obtain ⟨_,_,_,_,cnW,_⟩ :=
    sr2lnkrtTuAsTP5_counts H.hNall.2.2.2 (sr2lnkrtTuAsWP4e_E_bounds hset hF hη H.pre.dom).1
      (by positivity) (by positivity) (by positivity) T
  have h1 : nE * (I.shape nE).nW + 1 ≤ I.Zb := cnW nE le_rfl
  have h2 : (I.shape nE).nW ≤ nE * (I.shape nE).nW := Nat.le_mul_of_pos_left _ S0.hnE0
  exact (show (I.shape nE).nW ≤ I.Zb by omega).trans I.count_le_tail

theorem bldRF_pOut (H : I.Ok) (hNc : sr2lnkrtTuAsWP4eS L nc η + 6 ≤ I.N) : L.np - 1 ≤ I.Ztail := by
  obtain ⟨_, _, hnp⟩ := wide_parameters L nc om η
  have h1 := H.small.1
  have h2 : I.N ^ sr2lnkrtTuAsTSK L nc om η ≤ I.Zfront := by
    unfold Zfront
    have : 1 ≤ (I.N ^ sr2lnkrtTuAsTSK L nc om η) ^ 2 := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ H.hNall.2.2.2)
    calc _ = (I.N ^ sr2lnkrtTuAsTSK L nc om η) * 1 := by ring
      _ ≤ (I.N ^ sr2lnkrtTuAsTSK L nc om η) * (4 * (I.N ^ sr2lnkrtTuAsTSK L nc om η) ^ 2) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have h3 : I.Zfront ≤ I.Ztail := le_max_left _ _
  omega

/-- The residual at the single choice of data. -/
abbrev BldRAfAtI (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Dt : Sr2lnkrtTuAsASMBldBData) (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1) : Type :=
  Sr2lnkrtTuAsASMBldRAfAt I.split I.steps (I.split.fp I.steps I.φ) I.inst (I.fam.pv I.π) (I.fam.frame I.φ) Dt.cfg
    (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) (I.shape nE) (I.rtCsr B H μ1 hm) I.ξ I.B0 0 (L.np - 1) I.nP U.lst U.qf
    I.bldBoff I.bldBpj (I.bldBER nE U.xq) U.xq Dt.a1q (I.fullQ nE).phA Dt.vofB Dt.rclB I.lim I.P I.dp I.PB I.RPGBnd I.liveEnd I.Ztail
    Dt.done0 Dt.Λ Dt.ks Dt.dg Dt.Dm (sr2lnkrtTuAsWP1pS I.hT) (sr2lnkrtTuAsWP1pG I.hT) (bldRPpl B H U Dt) Dt.w8
    (bldMJ_sg L nc om I.lim.space I.Zfront) (I.hT) (I.PH) (sr2lnkreWm L nc) (sr2lnkrtTuAsQTDbT (Sr2lnkrtTuAsBldA.sg L nc om).sig_WnT (I.geo.nktNPos I.steps) (sr2lnkreWm L nc)) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreDn18WnC L nc) (I.geo.phis) (I.TUP) (I.PH) (I.POOL) (I.EDG) (CLS) (L.nb) (U.fin) ((I.fam.tups I.φ sr2lcξ0).map fun c => (c.pop, c.sig)) (A.body I.nl I.hb (sr2lnkrmNp L.nb 0)) (QE.body η I.nl (I.hb + 1) (sr2lnkrmNp L.nb 0)) (sr2lnkrtTuAsTDPDivBody (I.nl + 1) (I.nl + 2) I.nl) (sr2lnkrexBody 3 2 (I.nl + 1) (I.nl + 2) I.nl (sr2lnkrtTuAsWP3E L nc)) (QE.H η I.nl (I.hb + 1) (sr2lnkrmNp L.nb 0)) (A.sp I.nl) (I.nl) (I.i) (I.hb) (I.cn) (nE) (I.split.nBlk I.steps) (I.split.nTag I.steps / I.split.nFam I.steps) (I.split.nFam I.steps) (I.numJ) (I.nP) (I.PA) (I.split.nTag I.steps) (fun idx => sr2lnkrtTuAsTQwe I.split I.steps (I.split.fp I.steps I.φ) (I.fam.pv I.π) U.lst (idx / (3 * I.split.nBlk I.steps)) (idx % (3 * I.split.nBlk I.steps))) (I.N) (sr2lnkraE S L η I.N I.es) (sr2lnkraE S L η I.N I.es - (S.st (I.es.map (srExchRate I.N))).A - η) (24 * (sr2lnkrtTuAsSZM L nc η : ℝ)^6) (24 * (sr2lnkrtTuAsSZHM L nc η : ℝ)^6) (24 * (sr2lnkrtTuAsSZIM L nc η : ℝ)^7) (sr2lnkrtTuFiIB I.label I.label.nT) (sr2lnkrtTuFeRB I.label I.label.nT) (sr2lnkrtTuFeSB I.label I.label.nT) (nE) (I.geo.nktNPos I.steps) (L.nb) (sr2lnkrtTuFiIB I.label I.label.nT) (I.inst.capA) (sr2lnkrtTuFiIB I.label I.label.nT)



/-- **The residual of the primed TL'/BE'** over the canonical `Dt := bldRB_Dt`. -/
structure BldRAfFin (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hnc : 0 < nc) (hη : 0 < η)
    (tm : Sr2lnkrtTuAsASMBldHTimes) (sz : sr2lnkrtTuAsWP6cSz) (F : Sr2lnkrtTuAsASMBldBData) : Type where
  hdn : ∀ t ∈ (bldRB_Dt B H U hnc hη tm sz F).done0, t.1 + t.2.1 ≤ sr2lnkrtTuChAE I.B0 (I.shape nE)
  hpos : 0 < nE
  hNc : sr2lnkrtTuAsWP4eS L nc η + 6 ≤ I.N
  hd0 : (bldRB_Dt B H U hnc hη tm sz F).done0 = sr2lnkrtTuAsASMBldI_done0 I.B0 (I.shape nE) (I.roHx nE CLS) I.hT
    (bldRB_Dt B H U hnc hη tm sz F).Q0d (sr2lnkrtTuAsASMBldI_qfc U.tau (I.shape nE).nE (I.shape nE).nT)
  RA : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), BldRAfAtI B H U (bldRB_Dt B H U hnc hη tm sz F) μ1 hm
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
# W16(d) nested kind: `sr2lnk_kind_done` (`ModSr2LayNestedKindKindDone`)

Prefix `sr2lnkr`. The three bundles of `Sr2lnkxHyp` come with their own constants, so they are
first moved to common ones: `sr2lnkr_dims_mono`, `sr2lnkr_tup_mono`, `sr2lnkr_link_mono`
(monotone in `C0 ≥ 0` and `K0`, for `N ≥ 1`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lnkr_pow_mono {C C' : ℝ} {K K' N : ℕ} (hC : 0 ≤ C) (hCC : C ≤ C') (hKK : K ≤ K')
    (hN : 1 ≤ N) (r : ℚ) : sr2lcPow C K N r ≤ sr2lcPow C' K' N r := by
  unfold sr2lcPow
  have hl : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have h1 : (Real.log (N : ℝ) + 1) ^ K ≤ (Real.log (N : ℝ) + 1) ^ K' :=
    pow_le_pow_right₀ (by linarith) hKK
  have h2 : (0 : ℝ) ≤ (N : ℝ) ^ ((r : ℚ) : ℝ) := by positivity
  have h3 : (0 : ℝ) ≤ (Real.log (N : ℝ) + 1) ^ K := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul hCC h1 h3 (hC.trans hCC)) h2

section Mono

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {menu : List (List IncFactor × ℕ)} {N : ℕ}
  {es : List ℕ} {η : ℚ} {C C' : ℝ} {K K' : ℕ} {numR numI numJ w nP : ℕ}
  {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nP} {rd : Sr2lcRd numI w}
  {fam : Sr2lcFam numR numJ w nP}

theorem sr2lnkr_dims_mono (hC : 0 ≤ C) (hCC : C ≤ C') (hKK : K ≤ K') (hN : 1 ≤ N)
    (H : Sr2lnkxDimsAt S L menu N es η C K inst π rd fam) :
    Sr2lnkxDimsAt S L menu N es η C' K' inst π rd fam where
  frame := H.frame
  price φ := (H.price φ).trans (sr2lnkr_pow_mono hC hCC hKK hN _)
  tlog φ := (H.tlog φ).trans (Nat.mul_le_mul_right _ hKK)
  tsz φ := ⟨(H.tsz φ).1.trans (Nat.mul_le_mul_right _ hKK),
    (H.tsz φ).2.trans (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ hKK))⟩
  hist := ⟨H.hist.1, H.hist.2.1, H.hist.2.2.1,
    H.hist.2.2.2.trans (sr2lnkr_pow_mono hC hCC hKK hN _)⟩
  isize φ := (H.isize φ).trans (sr2lnkr_pow_mono hC hCC hKK hN _)
  keycls φ D := (H.keycls φ D).trans (sr2lnkr_pow_mono hC hCC hKK hN _)
  work φ := (H.work φ).trans (sr2lnkr_pow_mono hC hCC hKK hN _)
  sz := ⟨H.sz.1.trans (Nat.pow_le_pow_right hN hKK), H.sz.2.1.trans (Nat.pow_le_pow_right hN hKK),
    fun φ => ⟨(H.sz.2.2.1 φ).1.trans (Nat.pow_le_pow_right hN hKK),
      (H.sz.2.2.1 φ).2.1.trans (Nat.pow_le_pow_right hN hKK), (H.sz.2.2.1 φ).2.2⟩,
    H.sz.2.2.2.trans (Nat.pow_le_pow_right hN hKK)⟩

theorem sr2lnkr_omega_nonneg {numR numJ w nP : ℕ} (N : ℕ) (cs : Sr2Lists)
    (c : Sr2Tup numR numJ w nP) : 0 ≤ sr2stOmega N cs c := by
  unfold sr2stOmega; positivity

theorem sr2lnkr_tup_mono (hC : 0 ≤ C) (hCC : C ≤ C') (hKK : K ≤ K') (hN : 1 ≤ N)
    {lab : (Fin fam.nd → Fin fam.rad) → Sr2ltmLab numR numJ fam.nPv}
    (H : Sr2lnkxTupAt S L N es η C K inst π fam lab) :
    Sr2lnkxTupAt S L N es η C' K' inst π fam lab where
  lab_ok := H.lab_ok
  cand φ τ hτ := (H.cand φ τ hτ).trans (mul_le_mul_of_nonneg_right
    (sr2lnkr_pow_mono hC hCC hKK hN _) (sr2lnkr_omega_nonneg _ _ _))
  pop_lt := H.pop_lt
  sig_len := H.sig_len
  sig_le φ ξ c hc σ hσ := (H.sig_le φ ξ c hc σ hσ).trans (Nat.mul_le_mul_right _ hKK)
  child_R := H.child_R
  child_G := H.child_G
  sizes := H.sizes


end Mono

/-- **The nested kind data.** -/
theorem sr2lnk_kind_of_tu_hom (tu : Sr2lnkraTuHom) : stub_pi% @sr2lnk_kind.stmt := by
  intro S L hk hL hset m har hF hlam hbd
  obtain ⟨nc, om, hom, hnc, hx, hu, hZ⟩ := sr2lnkr_zb_done S L hk hL hset hF
  obtain ⟨HT, Htup⟩ := sr2lnkr_tup_done S L hk hL hset hF nc hnc om hom
  have HD := sr2lnkw_dimsAt hk hL hset hF hnc hx om (sr2lnkiLab hk hL nc om)
    (sr2lnkiEst hk hL nc S om) HT
  obtain ⟨R⟩ := sr2lnkr_ram_of_hom tu S L hk hL hset har hF hlam hbd nc hnc om hom
  refine sr2lnkx_kind hk hL nc har om (sr2lnkiLab hk hL nc om) (sr2lnkiEst hk hL nc S om)
    (sr2lnkhT S) (sr2lnkwKeta L) (sr2lnkEmax_pos hk hL) ?_ R
  intro η hη hηm
  obtain ⟨N1, C1, K1, hN1, hC1, h1⟩ := HD η hη
  obtain ⟨N2, C2, K2, hN2, hC2, h2⟩ := Htup η hη hηm
  obtain ⟨N3, C3, K3, hN3, hC3, h3⟩ := hZ η hη hηm
  set Kw := L.np * sr2lnkesK L + 1
  refine ⟨max (max N1 N2) (max N3 2), max (max C1 C2) C3, max (max K1 K2) (max K3 Kw),
    le_max_of_le_right (le_max_of_le_right (by norm_num)),
    le_max_of_le_right hC3, fun lim N es numR numI numJ w nP inst μ csr π POOL SLOTS BASE hN
      hpre => ?_⟩
  have hNa : N1 ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN)
  have hNb : N2 ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN)
  have hNc : N3 ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hN2' : 2 ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  have hN1' : 1 ≤ N := by omega
  have hCa : C1 ≤ max (max C1 C2) C3 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hCb : C2 ≤ max (max C1 C2) C3 := le_trans (le_max_right _ _) (le_max_left _ _)
  have hCc : C3 ≤ max (max C1 C2) C3 := le_max_right _ _
  have hKa : K1 ≤ max (max K1 K2) (max K3 Kw) := le_trans (le_max_left _ _) (le_max_left _ _)
  have hKb : K2 ≤ max (max K1 K2) (max K3 Kw) := le_trans (le_max_right _ _) (le_max_left _ _)
  have hKc : K3 ≤ max (max K1 K2) (max K3 Kw) := le_trans (le_max_left _ _) (le_max_right _ _)
  have hKw : Kw ≤ max (max K1 K2) (max K3 Kw) := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨sr2lnkr_dims_mono hC1 hCa hKa hN1'
      (h1 lim N es numR numI numJ w nP inst μ csr π POOL SLOTS BASE hNa hpre),
    sr2lnkr_tup_mono hC2 hCb hKb hN1'
      (h2 lim N es numR numI numJ w nP inst μ csr π POOL SLOTS BASE hNb hpre), ?_,
    sr2lnki_est_ok hk hL nc S om η N es inst π _⟩
  refine sr2lnki_linkAt hk hL nc om (sr2lnkhT S) hN2' inst π _ hu (fun p hp α hα =>
    (h3 lim N es numR numI numJ w nP inst μ csr π POOL SLOTS BASE hNc hpre p hp α hα).trans
      (sr2lnkr_pow_mono hC3 hCc hKc hN1' _)) ?_
  calc L.np * sr2lnkesK L + 1 = Kw := rfl
    _ ≤ 2 ^ Kw := (Nat.lt_two_pow_self).le
    _ ≤ N ^ Kw := Nat.pow_le_pow_left hN2' _
    _ ≤ _ := Nat.pow_le_pow_right hN1' hKw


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
# BLDAUD a: OBSTRUCTION: `BldRP2GRes.mu.hT` and `BldRE3AtC.eTfr` (both on `Dt.Tfr`) are jointly unsatisfiable

Agent BLDAUD, 2026-12-25. New file only; no existing file edited.

`Rg.mu mu1 hm).hT` (`BldRPGMuR.hT`) says `StArgs.. + 2 + QrT + TLT PB (TDPCost fl + TLT PB 2 Lp2) Lp1 <= Tfr`,
and `RE.a.eTfr` says `Tfr <= WP6cTfrE PB B0 z h hb REP EDGE D = StArgs.. + 2 + QrT + ChACT PB (TLFL B0 z h hb D 0)`.
Both are stated at the same `Dt.Tfr`, the same `Dt.Q0d`, `z = I.shape nE`, `PB = I.PB`; `hb REP EDGE` of `eTfr` are free.
`TLT PB (c + TLT PB 2 L2) L1 = ChACT PB (L1 ++ L2) + c` (`sr2lnkrtTuAsTP11_time`) and `L1 ++ L2` has the same stage costs as
`TLFL B0 z h hb D 0` (the first 14 stages do not read `totW totN totJ`, `TP10z0`; all stage times/arg lengths ignore `h` except `h.nT`).
So the left side exceeds the right side by `TDPCost (TP11fl _) >= 1`: `False`.
REPAIR: `eTfr : Tfr <= WP6cTfrE .. + 500` (`TP11_cost`: `TDPCost <= 500`), and re-derive `WP6c_front` with `+ 500` slack.
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light

theorem aud_tlt_eq_chact (PB : ℕ) : ∀ L : List Sr2lnkrtTuChAStg, sr2lnkrtTuAsTLT PB 2 L = sr2lnkrtTuChACT PB L
  | [] => rfl
  | s :: L => by simp only [sr2lnkrtTuAsTLT, sr2lnkrtTuChACT, aud_tlt_eq_chact PB L]

theorem aud_front14 (PB B0 hb : ℕ) (z : Sr2lnkrtTuSz) (h0 h h' : Sr2lnkrtTuHv) (Q : Sr2lnkrtTuAsTLFDat) (hnT : h.nT = h'.nT) :
    sr2lnkrtTuChACT PB (sr2lnkrtTuAsTP14Lp1 B0 z h0 hb Q ++ sr2lnkrtTuAsTP14Lp2 B0 z h hb Q) =
    sr2lnkrtTuChACT PB (sr2lnkrtTuAsTLFL B0 z h' hb Q (fun _ => 0)) := by
  simp [sr2lnkrtTuAsTP14Lp1, sr2lnkrtTuAsTP14Lp2, sr2lnkrtTuAsTP10L1, sr2lnkrtTuAsTP10L2, sr2lnkrtTuAsTLFL, sr2lnkrtTuAsTP10z0,
    sr2lnkrtTuChACT, sr2lnkrtTuAsTLFsId, sr2lnkrtTuAsTLFsOnes, sr2lnkrtTuAsTLFsCol, sr2lnkrtTuAsTLFsCd, sr2lnkrtTuAsTLFsSix,
    sr2lnkrtTuAsTLFsPk, sr2lnkrtTuAsTLFsDwe, sr2lnkrtTuAsTLFsWb, sr2lnkrtTuAsTLFsNb, sr2lnkrtTuAsTLFsMkx, sr2lnkrtTuAsTLFsMkt,
    sr2lake3sStArgs, sr2lnkrtTuHvL_len, hnT]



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
# Hub redesign: the R3 bin library over merged layouts (`ModSr2Hub2BinLib`)

Copy of `ModSr2HubBinLib` (`sr2hbB_forced`, `sr2hbB_binLib_core`) for `Sr2HubLayout2`: the
proof uses only the bin clauses of `Placed` (`binMem`, `binScratch`, `aux_end`), which are
unchanged. Proves `sr2hb2_binLib`.
-/

namespace APSPResearch.Modular.SharedRows

open Light


/-- A cell that `InMem` pins to a fixed value for every frozen memory is a frozen cell. -/
lemma sr2hbB2_forced {E : Sr2PlanEnv} {nPools : ℕ} {p : ℕ → Fin nPools}
    {L : Sr2HubLayout2 E nPools p} (hPl : L.Placed) (b : Fin L.nBin) {a : ℕ} {c : ℤ}
    (hforce : ∀ μ, (L.bins b).InMem μ → μ a = c) :
    a < L.AUX_END ∧ (a < E.ctx.RAW_OUT - 3 * (E.x.n * E.x.n * 2 ^ E.B) ∨ E.ctx.NPIECES_CELL ≤ a) := by
  by_contra hna
  classical
  let μ' : ℕ → ℤ := Function.update L.img a (c + 1)
  have hfz : sr2hbFrozen E L.AUX_END L.img μ' := by
    intro a' h1 h2
    have hne : a' ≠ a := fun h => hna (h ▸ ⟨h1, h2⟩)
    simp [μ', Function.update_of_ne hne]
  have := hforce μ' (hPl.binMem b μ' hfz)
  simp [μ'] at this



/-- **R3 bin library, core** (with the pool precondition). -/
theorem sr2hbB2_binLib_core :
    ∀ (Prog : Program) (o iIP : ℕ) (T_IP : List ℕ → ℕ) (need_IP : List ℕ → Need),
      sr2hbAt Prog o (sr2hbBCode o iIP) → SolvesN incProdTask Prog iIP T_IP need_IP →
    ∀ (N0 kT : ℕ) (planNeed : List ℕ → Need) (E : Sr2PlanEnv),
      Sr2PlanEnv.Ok N0 kT planNeed E →
    ∀ (nPools : ℕ) (p : ℕ → Fin nPools) (L : Sr2HubLayout2 E nPools p) (μent : ℕ → ℤ) (d : ℕ)
      (b : Fin L.nBin),
      L.Placed → (∀ a, a < sr2hbTallyLo E → L.img a = μent a) →
      Sr2PlanCallPre E d nPools L.POOL_IN p μent → (L.bins b).Ok need_IP d →
      Sr2BinCallOK E nPools Prog (o + 0) (d + 2) (sr2hbAux E L.AUX_END L.img) μent
        (L.bins b).desc (L.bins b).val ((L.bins b).steps T_IP) := by
  intro Prog o iIP T_IP need_IP hAt hIP N0 kT planNeed E hOk nPools p L μent d b hPl hagree
    hpre hbOk raw acc μb hmem hword
  classical
  -- program lookups
  have hcode : ∀ k (hk : k < (sr2hbBCode o iIP).length),
      (Prog ++ [])[o + k]? = some ((sr2hbBCode o iIP)[k]'hk) := fun k hk => by
    rw [List.append_nil]; exact hAt k hk
  have hWrap := hcode 0 (by simp [sr2hbBCode])
  have hPack := hcode 1 (by simp [sr2hbBCode])
  have hDivMod := hcode 2 (by simp [sr2hbBCode])
  have hCopy := hcode 3 (by simp [sr2hbBCode])
  have hPackX := hcode 4 (by simp [sr2hbBCode])
  have hPackY := hcode 5 (by simp [sr2hbBCode])
  have hExtract := hcode 6 (by simp [sr2hbBCode])
  simp only [sr2hbBCode, List.getElem_cons_succ, List.getElem_cons_zero] at hWrap hPack hDivMod hCopy hPackX hPackY hExtract
  -- layout facts
  have h4 := hOk.hl4; have h5 := hOk.hl5; have h6 := hOk.hl6; have h1 := hOk.hl1
  have h2 := hOk.hl2; have h3 := hOk.hl3; have h7 := hOk.hl7
  have hRn := hOk.hRn
  have hsw : (E.lim.space : ℤ) ≤ E.lim.word := hOk.hneed.space
  have hcells := hOk.hneed.cells
  obtain ⟨_, hnP0, hnPB, _, _, _, _⟩ := hpre
  have hRP : E.R * nPools ≤ E.x.n * E.x.n * 2 ^ E.B := Nat.mul_le_mul hRn hnPB
  have hAux := hPl.aux_end
  have hRQ := hPl.binScratch b
  set B := L.bins b with hB
  -- frozen memory and the bin's inputs
  have hfz : sr2hbFrozen E L.AUX_END L.img μb := by
    intro a ha hc
    rcases hc with hc | hc
    · rw [hmem.2.2.2 a (by rw [hOk.hout]; omega)]; exact (hagree a hc).symm
    · exact hmem.1 a hc ha
  obtain ⟨⟨csr, hLV, hLO, htot, hLval⟩, hT, hPOOL, hPT, hLM, hDON, hDEC, hQ, hRD, hPHI, h3RQ,
    hc1, hc2, hc3, hORIG⟩ := hPl.binMem b μb hfz
  -- cells pinned by `InMem` are frozen
  have hfQR : ∀ q : Fin B.nQueries, B.ar.Q_READ + q.val < L.AUX_END ∧
      (B.ar.Q_READ + q.val < sr2hbTallyLo E ∨ E.ctx.NPIECES_CELL ≤ B.ar.Q_READ + q.val) :=
    fun q => sr2hbB2_forced hPl b (c := ((B.qRead q).val : ℤ)) fun μ h => (h.2.2.2.2.2.2.2.1 q).1
  have hfQP : ∀ q : Fin B.nQueries, B.ar.Q_POOL + q.val < L.AUX_END ∧
      (B.ar.Q_POOL + q.val < sr2hbTallyLo E ∨ E.ctx.NPIECES_CELL ≤ B.ar.Q_POOL + q.val) :=
    fun q => sr2hbB2_forced hPl b (c := ((B.qPool q).val : ℤ)) fun μ h => (h.2.2.2.2.2.2.2.1 q).2
  have hfOP : ∀ s : Fin L.sp.nSub, L.sp.ORIG_POOL + s.val < L.AUX_END ∧
      (L.sp.ORIG_POOL + s.val < sr2hbTallyLo E ∨ E.ctx.NPIECES_CELL ≤ L.sp.ORIG_POOL + s.val) :=
    fun s => sr2hbB2_forced hPl b (c := ((L.sp.orig s).val : ℤ)) fun μ h =>
      h.2.2.2.2.2.2.2.2.2.2.2.2.2.2 s
  have hTL : sr2hbTallyLo E ≤ E.ctx.RAW_OUT := by unfold sr2hbTallyLo; omega
  -- the menu call
  have hM := srCyclicMenuCall_ends_pres_masked (P_IP := Prog) (R := []) (dp := d + 2) hIP
    B.s B.t B.Φ_block (srRootEyMask E.x) csr hLval L.sp.sub B.pointBin B.pointFullRow
    B.pointPhase B.leftMiddle B.decodeMid E.readBlk E.readI E.readD B.qRead B.qPool B.donors
    hbOk.hnd hbOk.hen (sr2hbBArCast B.ar htot.symm) hLV hLO hT hPack hExtract hDivMod hCopy
    hPackX hPackY (by have := hbOk.hdp; omega) hsw hbOk.hw4 hbOk.hQ4_w hbOk.hBd_ge1 hbOk.hBd_w
    hbOk.hd_pos hbOk.hnI hbOk.hnBin hbOk.hnMid hbOk.hnRow hbOk.hsplit hbOk.hlenΦ hbOk.hbinΦ
    hPOOL (fun v a => (hPT v a).1) (fun v a => (hPT v a).2.1) (fun v a => (hPT v a).2.2) hLM
    hDON (fun mid => by erw [hDEC mid]; rcases B.decodeMid mid with _ | j <;> rfl) (fun q => (hQ q).1) (fun q => (hQ q).2) (fun r => (hRD r).1)
    (fun r => (hRD r).2.1) (fun r => (hRD r).2.2) hPHI hbOk.hCU_w hbOk.hABU_w hbOk.hbdX
    hbOk.hwb_ans hbOk.hneed
  rw [List.append_nil] at hM hWrap
  have hT0 := hOk.hl6
  have hRQ' : L.AUX_END = B.ar.ROW_QUOT := hRQ.symm
  have hRT : E.ctx.RAW_OUT + 2 * (E.R * nPools) ≤ B.ar.ROW_QUOT := by omega
  have hNP : E.ctx.RAW_OUT + 2 * (E.R * nPools) ≤ E.ctx.NPIECES_CELL := by omega
  have hANS : B.ar.ROW_QUOT ≤ B.ar.RAW_OUT := by
    have := B.ar.ho1; have := B.ar.ho2; have := B.ar.ho3; have := B.ar.ho4; have := B.ar.ho5
    have := B.ar.ho6; have := B.ar.ho7; have := B.ar.ho8; have := B.ar.ho9; omega
  let origF : ℕ → ℕ := fun u => if h : u < L.sp.nSub then (L.sp.orig ⟨u, h⟩).val else 0
  have hW := sr2hbB_wrap_ends (P := Prog) (d := d + 2) (iPack := o + 1) (iIP := iIP)
    (iExtract := o + 6) (sr2hbBMenuWords B) μb (ROW_QUOT := B.ar.ROW_QUOT) (ANS := B.ar.RAW_OUT)
    (nQ := B.nQueries) (QR := B.ar.Q_READ) (QP := B.ar.Q_POOL) (RAW_T := E.ctx.RAW_OUT)
    (nPools := nPools) (OP := L.sp.ORIG_POOL) (S := E.R * nPools) rfl rfl rfl rfl rfl
    (fun q => (B.qRead q).val) (fun q => (B.qPool q).val) origF B.ans
    (fun q => sr2hbSlot E nPools (B.qRead q) (L.sp.orig (B.qPool q))) raw hM
    ⟨h3RQ, hc1, hc2, hc3⟩ (fun q => by simp [sr2hbSlot, origF])
    (fun q => ⟨(hQ q).1, (hQ q).2, by simp [origF, hORIG]⟩)
    (fun s => ⟨(hmem.2.1 s).1, (hmem.2.1 s).2.1⟩)
    (fun q c hc => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · have := hfQR q; omega
      · have := hfQP q; omega
      · have := hfOP (B.qPool q); omega)
    hRT hANS B.ar.ho10 hsw (by have := hbOk.hw4; omega) hbOk.hans_nn hword
  refine Meets.of_body hWrap ?_
  rw [sr2hbB_slice_eq]
  refine hW.mono ?_ ?_
  · have e := congrArg (fun L1 => srCyclicMenuCallSteps (incMixDims B.s.1 B.s.2) B.t E.w B.nRow
      B.nMid E.x.n B.donors.length L1 B.nQueries (T_IP (incProdTask.pars B.inc))) htot
    unfold Sr2HubBin.steps
    rw [← e]
    exact Nat.add_le_add (Nat.add_le_add (le_of_eq rfl) (by omega)) (by omega)
  · rintro ⟨l', m'⟩ ⟨hR, hP⟩
    simp only at hR hP ⊢
    refine ⟨fun a h1 h2 => ?_, fun q => ?_, fun a ha => ?_, fun a ha => ?_⟩
    · rw [hP a (by omega) (Or.inr (by omega))]; exact hmem.1 a h1 h2
    · have hq := q.isLt
      refine ⟨(hR q).1, (hR q).2, ?_, ?_⟩
      · rw [hP _ (by omega) (Or.inr (by omega))]; exact (hmem.2.1 q).2.2.1
      · rw [hP _ (by omega) (Or.inr (by omega))]; exact (hmem.2.1 q).2.2.2
    · have := (hOk.hstat a).1 ha
      rw [hP a (by omega) (Or.inl (by omega))]; exact hmem.2.2.1 a ha
    · have := (hOk.hout a).not.1 ha
      rw [hP a (by omega) (Or.inl (by omega))]; exact hmem.2.2.2 a ha


theorem sr2hb2_binLib_done : stub_pi% @sr2hb2_binLib.stmt :=
  ⟨sr2hbBCode, 0, sr2hbB2_binLib_core⟩

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub redesign: the merged route into the assembly (`ModSr2Hub2Final`)
-/

namespace APSPResearch.Modular.SharedRows

/-- The merged geometry hypotheses (`ModSr2Hub2SelGeo`). -/
theorem sr2h2y_ok_done : Sr2h2sGeoOK := fun S orig p hS hlab hsub =>
  sr2h2y_ok S orig p hS hlab hsub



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
# R5 piece callee: counting facts (`ModSr2HubPieceCallMath`)

Part of `sr2hb_pieceLib_done` (task (d)). Pure facts used by the callee assembly:
* `sr2pc_root_E_card`: root `E` cells have at most one element (so the transposed child's `L`
  cells do);
* `sr2pc_card_le_of_L`: with `L` cards `≤ 1`, at most one solution per `(v, i, j)`;
* `sr2pc_masked_adapt`: the adapted instance has only masked solutions;
* `sr2pc_red_merged_le`: merged reduced solutions are at most the unmerged count;
* `Sr2HubPiece.IwM_le_Iw`, `IwM_le_RJI`, `sols_le_RJI`, `childRed_eq`;
* `sr2pc_hL1`: the lift's `hL1` (slice length = card ≤ 1) from the extractor's `L` total.
-/

namespace APSPResearch.Modular.SharedRows

open Light


section Gen

variable {numR numI numJ w : ℕ}

/-- With `L` cards `≤ 1`, a solution is determined by `(v, i, j)`. -/
lemma sr2pc_card_le_of_L (inst : SrListInst numR numI numJ w) (mask : Fin numI → Fin numJ → Bool)
    (hL : ∀ v j, (inst.L v j).card ≤ 1) :
    (srListSolsMasked inst mask).card ≤ numR * numI * numJ := by
  classical
  have h := Finset.card_le_card_of_injOn (s := srListSolsMasked inst mask)
    (t := (Finset.univ : Finset (Fin numR × Fin numI × Fin numJ)))
    (fun s => (s.v, s.i, s.j)) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
  · simpa [Finset.card_univ, Fintype.card_prod, mul_assoc] using h
  intro a ha b hb hab
  simp only [Finset.mem_coe, mem_srListSolsMasked] at ha hb
  simp only [Prod.mk.injEq] at hab
  obtain ⟨hv, hi, hj⟩ := hab
  obtain ⟨-, -, hal, has⟩ := ha
  obtain ⟨-, -, hbl, hbs⟩ := hb
  rw [hv, hj] at hal
  have hl : a.l = b.l := Finset.card_le_one.mp (hL _ _) _ hal _ hbl
  have hd : a.d = b.d := by
    have h1 : a.d = inst.T a.i a.j - a.l := by rw [← has]; ring
    have h2 : b.d = inst.T b.i b.j - b.l := by rw [← hbs]; ring
    rw [h1, h2, hi, hj, hl]
  cases a; cases b
  simp only at hv hi hj hl hd
  subst hv hi hj hl hd; rfl

/-- The adapted instance has only masked solutions. -/
lemma sr2pc_masked_adapt {s : ℕ} (hs : 1 ≤ s) (inst : SrListInst numR numI numJ w)
    (mask : Fin numI → Fin numJ → Bool) :
    srListSolsMasked (sr2maInst inst mask s) mask = srListSols (sr2maInst inst mask s) := by
  ext u
  rw [srListSolsMasked, Finset.mem_filter]
  refine ⟨And.left, fun hu => ⟨hu, ?_⟩⟩
  obtain ⟨t, ht, rfl⟩ := (sr2ma_mem_iff hs inst mask u).1 hu
  exact ((mem_srListSolsMasked _ _ _).1 ht).1


lemma sr2pc_red_L_card {w' : ℕ} (inst : SrListInst numR numI numJ w) (hw : w' ≤ w)
    (hL : ∀ v j, (inst.L v j).card ≤ 1) (v : Fin numR) (j : Fin numJ) :
    ((inst.reduce hw).L v j).card ≤ 1 :=
  le_trans Finset.card_image_le (hL v j)

/-- Merged count of the adapted instance at full order (what `SrChildSolves2` charges). -/
lemma sr2pc_adapt_count {s : ℕ} (hs : 1 ≤ s) (inst : SrListInst numR numI numJ w)
    (mask : Fin numI → Fin numJ → Bool) :
    reducedSolCountMasked (sr2maInst inst mask s) mask le_rfl = (srListSolsMasked inst mask).card := by
  have hred : ∀ (X : SrListInst numR numI numJ (w + s)), reducedSolCountMasked X mask le_rfl =
      (srListSolsMasked X mask).card := fun X => by
    unfold reducedSolCountMasked srListSolsMasked srListSols
    congr 1; ext t
    have hrm : ∀ z : ZMod (2 ^ (w + s)), reduceMod le_rfl z = z := fun z => by
      unfold reduceMod; simp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hrm]
    tauto
  rw [hred, sr2pc_masked_adapt hs, sr2ma_card_eq hs]

end Gen

/-! ## The lift's `hL1` from the extractor -/


namespace Sr2HubPiece

variable {E : Sr2PlanEnv} {nPools : ℕ} {p : ℕ → Fin nPools} (pc : Sr2HubPiece E nPools p)






end Sr2HubPiece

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
# Hub2 piece callee: counting and memory facts (`ModSr2Hub2CallMath`)

Part of `sr2hb2_pieceLib`.
* Counts of a merged piece: `IwM_le_RJI`, `sols_le_RJI`, `childRed_eq`, `red_le_Iw`
  (the unmerged reduced count, which pays the lift walk, is at most `Iw`).
* Cell-grouped CSR (`Sr2hcCellOK`, from `CellMem`): cell positions lie in their row and carry
  their column; cell membership and per-cell distinctness of the `E` keys; values in range.
* `sr2hc_hL1`: `L` slice length = card `≤ 1`, from the `L` value range.
* `Sr2HubPiece2.CsrOK`: the body of the `∃ csr` clause of `InMem`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

namespace Sr2HubPiece2

variable {E : Sr2PlanEnv} {nPools : ℕ} {p : ℕ → Fin nPools} (pc : Sr2HubPiece2 E nPools p)

lemma IwM_le_RJI : pc.IwM ≤ pc.R_rect * pc.J_rect * pc.I_slab :=
  sr2pc_card_le_of_L _ _ (sr2pc_red_L_card pc.child pc.hwRed pc.L_card_le_one)

lemma sols_le_RJI :
    (srListSolsMasked pc.child pc.childMask).card ≤ pc.R_rect * pc.J_rect * pc.I_slab :=
  sr2pc_card_le_of_L _ _ pc.L_card_le_one

/-- What the child solver is charged on the adapted instance is `IwM`. -/
lemma childRed_eq (hs : 1 ≤ pc.s) :
    reducedSolCountMasked (sr2maInst (pc.child.reduce pc.hwRed) pc.childMask pc.s) pc.childMask
      le_rfl = pc.IwM :=
  sr2pc_adapt_count hs _ _

/-- The unmerged reduced count is at most `Iw` (each term of `Iw` is `≥ 1` by `hpre`). -/
lemma red_le_Iw : reducedSolCountMasked pc.child pc.childMask pc.hwRed ≤ pc.Iw := by
  classical
  unfold reducedSolCountMasked Iw
  rw [Finset.card_eq_sum_ones]
  refine Finset.sum_le_sum fun s hs => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
  have h := (pc.hpre s.v s.i s.d).1 hs.2.1
  exact Multiset.card_pos.2 h

lemma IwM_le_Iw : pc.IwM ≤ pc.Iw := sr2hm2_IwM_le_Iw pc

/-- The body of the `∃ csr` clause of `InMem`. -/
def CsrOK (μ : ℕ → ℤ) (csr : SrListCsr pc.child μ) : Prop :=
  csr.T_TAB = pc.T_TAB ∧ csr.E_OFF = pc.E_OFF ∧ csr.E_I = pc.E_I ∧ csr.E_D = pc.E_D ∧
    csr.L_OFF = pc.L_OFF ∧ csr.L_VAL = pc.L_VAL ∧
    (∀ q < csr.lOff (pc.R_rect * pc.I_slab),
      0 ≤ μ (csr.L_VAL + q) ∧ μ (csr.L_VAL + q) < ((2 ^ E.w : ℕ) : ℤ)) ∧
    csr.eOff pc.R_rect ≤ pc.eOut ∧ csr.lOff (pc.R_rect * pc.I_slab) ≤ pc.lOut ∧
    csr.T_TAB + pc.J_rect * pc.I_slab ≤ pc.SCR ∧ csr.E_OFF + pc.R_rect + 1 ≤ pc.SCR ∧
    csr.E_I + csr.eOff pc.R_rect ≤ pc.SCR ∧ csr.E_D + csr.eOff pc.R_rect ≤ pc.SCR ∧
    csr.L_OFF + pc.R_rect * pc.I_slab + 1 ≤ pc.SCR ∧
    csr.L_VAL + csr.lOff (pc.R_rect * pc.I_slab) ≤ pc.SCR ∧
    pc.PreMem μ csr ∧ pc.CellMem μ csr

lemma InMem.csr {μ : ℕ → ℤ} (h : pc.InMem μ) : ∃ csr : SrListCsr pc.child μ, pc.CsrOK μ csr :=
  h.2.2.2.2.2.1

end Sr2HubPiece2

/-! ## Cell-grouped CSRs -/

section Cells

variable {R J I w : ℕ} {inst : SrListInst R J I w} {μ : ℕ → ℤ}

/-- The `E` records of `csr` are grouped by cell `(v, j)` with offsets `cOff`. -/
structure Sr2hcCellOK (csr : SrListCsr inst μ) (cOff : ℕ → ℕ) : Prop where
  hrow : ∀ v ≤ R, cOff (v * J) = csr.eOff v
  hmono : ∀ idx < R * J, cOff idx ≤ cOff (idx + 1)
  hcol : ∀ (v : Fin R) (j : Fin J) (q : ℕ), cOff (v.val * J + j.val) ≤ q →
    q < cOff (v.val * J + j.val + 1) → csr.eI q = j

variable {csr : SrListCsr inst μ} {cOff : ℕ → ℕ}

lemma Sr2hcCellOK.row (h : Sr2hcCellOK csr cOff) (v : Fin R) (j : Fin J) {q : ℕ}
    (h1 : cOff (v.val * J + j.val) ≤ q) (h2 : q < cOff (v.val * J + j.val + 1)) :
    csr.eOff v.val ≤ q ∧ q < csr.eOff (v.val + 1) := by
  have hj := j.isLt
  have hv := v.isLt
  have hm : (v.val + 1) * J ≤ R * J := Nat.mul_le_mul_right _ (by omega)
  have e1 : (v.val + 1) * J = v.val * J + J := by ring
  have a := sr2hpr_mono_le h.hmono (a := v.val * J) (b := v.val * J + j.val) (by omega) (by omega)
  have b := sr2hpr_mono_le h.hmono (a := v.val * J + j.val + 1) (b := (v.val + 1) * J) (by omega)
    hm
  rw [h.hrow v.val (by omega)] at a
  rw [h.hrow (v.val + 1) (by omega)] at b
  omega

lemma Sr2hcCellOK.tot (h : Sr2hcCellOK csr cOff) : cOff (R * J) = csr.eOff R := h.hrow R le_rfl

/-- `E` values are in range. -/
lemma sr2hc_ED_range (csr : SrListCsr inst μ) {p : ℕ} (hp : p < csr.eOff R) :
    0 ≤ μ (csr.E_D + p) ∧ μ (csr.E_D + p) < ((2 ^ w : ℕ) : ℤ) := by
  rw [(csr.he_mem p hp).2]; exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩

lemma Sr2hcCellOK.lt_tot (h : Sr2hcCellOK csr cOff) (v : Fin R) (j : Fin J) :
    cOff (v.val * J + j.val + 1) ≤ csr.eOff R := by
  rw [← h.tot]
  have := sr2pl_idx_lt v.isLt j.isLt
  exact sr2hpr_mono_le h.hmono (a := v.val * J + j.val + 1) (b := R * J) (by omega) le_rfl

/-- Cell membership. -/
lemma Sr2hcCellOK.mem (h : Sr2hcCellOK csr cOff) (v : Fin R) (j : Fin J) (x : ZMod (2 ^ w)) :
    x ∈ inst.E v j ↔ ∃ q, cOff (v.val * J + j.val) ≤ q ∧ q < cOff (v.val * J + j.val + 1) ∧
      μ (csr.E_D + q) = (x.val : ℤ) := by
  constructor
  · intro hx
    obtain ⟨q, hq1, hq2, hqi, hqd⟩ := csr.he_complete v j x hx
    have hR : csr.eOff (v.val + 1) ≤ csr.eOff R := csr.eOff_mono_le (by omega) le_rfl
    have h0 : cOff 0 = 0 := by
      have := h.hrow 0 (Nat.zero_le _); rw [Nat.zero_mul] at this; rw [this, csr.heOff_zero]
    obtain ⟨c, hc, hc1, hc2⟩ := sr2hpr_find h0 h.hmono (p := q) (by rw [h.tot]; omega)
    have hJ : 0 < J := j.pos
    have hcv : c / J < R := (Nat.div_lt_iff_lt_mul hJ).2 hc
    have hcd : c / J * J + c % J = c := by rw [mul_comm]; exact Nat.div_add_mod c J
    have hc1' : cOff ((⟨c / J, hcv⟩ : Fin R).val * J + (⟨c % J, Nat.mod_lt _ hJ⟩ : Fin J).val) ≤ q := by
      simp only [hcd]; exact hc1
    have hc2' : q < cOff ((⟨c / J, hcv⟩ : Fin R).val * J + (⟨c % J, Nat.mod_lt _ hJ⟩ : Fin J).val + 1) := by
      simp only [hcd]; exact hc2
    obtain ⟨s1, s2⟩ := h.row _ _ hc1' hc2'
    have hvv : c / J = v.val := by
      dsimp only at s1 s2
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hl | hl
      · have := csr.eOff_mono_le (show c / J + 1 ≤ v.val by omega) (by omega); omega
      · have := csr.eOff_mono_le (show v.val + 1 ≤ c / J by omega) (by omega); omega
    have hcq := h.hcol _ _ q hc1' hc2'
    rw [hqi] at hcq
    have hjj : c % J = j.val := by rw [hcq]
    have hcc : c = v.val * J + j.val := by rw [← hvv, ← hjj, hcd]
    subst hcc
    refine ⟨q, hc1, hc2, ?_⟩
    rw [(csr.he_mem q (by omega)).2, hqd]
  · rintro ⟨q, h1, h2, h3⟩
    obtain ⟨r1, r2⟩ := h.row v j h1 h2
    have hs := csr.he_sound v q r1 r2
    rw [h.hcol v j q h1 h2] at hs
    have hR : csr.eOff (v.val + 1) ≤ csr.eOff R := csr.eOff_mono_le (by omega) le_rfl
    have hd : csr.eD q = x := by
      have := (csr.he_mem q (by omega)).2
      exact ZMod.val_injective _ (by exact_mod_cast this.symm.trans h3)
    rwa [hd] at hs

/-- Distinct keys inside a cell. -/
lemma Sr2hcCellOK.nodup (h : Sr2hcCellOK csr cOff) (v : Fin R) (j : Fin J) (p₁ p₂ : ℕ)
    (a1 : cOff (v.val * J + j.val) ≤ p₁) (a2 : p₁ < cOff (v.val * J + j.val + 1))
    (b1 : cOff (v.val * J + j.val) ≤ p₂) (b2 : p₂ < cOff (v.val * J + j.val + 1))
    (he : μ (csr.E_D + p₁) = μ (csr.E_D + p₂)) : p₁ = p₂ := by
  obtain ⟨r1, r2⟩ := h.row v j a1 a2
  obtain ⟨s1, s2⟩ := h.row v j b1 b2
  have hR : csr.eOff (v.val + 1) ≤ csr.eOff R := csr.eOff_mono_le (by omega) le_rfl
  have e1 := (csr.he_mem p₁ (by omega)).2
  have e2 := (csr.he_mem p₂ (by omega)).2
  refine csr.he_nodup v p₁ p₂ r1 r2 s1 s2 ((h.hcol v j p₁ a1 a2).trans (h.hcol v j p₂ b1 b2).symm)
    (ZMod.val_injective _ ?_)
  have := e1.symm.trans (he.trans e2)
  exact_mod_cast this

/-- `L` slices: length = card `≤ 1`, given cards `≤ 1` and the value range. -/
lemma sr2hc_hL1 (csr : SrListCsr inst μ) (hcard : ∀ v j, (inst.L v j).card ≤ 1)
    (hLv : ∀ q < csr.lOff (R * I), 0 ≤ μ (csr.L_VAL + q) ∧ μ (csr.L_VAL + q) < ((2 ^ w : ℕ) : ℤ))
    (v : Fin R) (j : Fin I) :
    csr.lOff (v.val * I + j.val + 1) - csr.lOff (v.val * I + j.val) = (inst.L v j).card ∧
      (inst.L v j).card ≤ 1 := by
  have hidx : v.val * I + j.val < R * I := sr2pl_idx_lt v.isLt j.isLt
  have h2 := sr2hpr_card_le_len csr v j
  have hc := hcard v j
  have hle : csr.lOff (v.val * I + j.val + 1) ≤ csr.lOff (R * I) :=
    sr2ma_lOff_mono csr (by omega) le_rfl
  have hmono := csr.hlOff_mono _ hidx
  -- a slice position holds a member
  have hpos : ∀ q, csr.lOff (v.val * I + j.val) ≤ q → q < csr.lOff (v.val * I + j.val + 1) →
      ((μ (csr.L_VAL + q)).toNat : ZMod (2 ^ w)) ∈ inst.L v j ∧
      (((μ (csr.L_VAL + q)).toNat : ZMod (2 ^ w))).val = (μ (csr.L_VAL + q)).toNat := by
    intro q h1 h3
    obtain ⟨h0, hq⟩ := hLv q (by omega)
    have hxl : (((μ (csr.L_VAL + q)).toNat : ZMod (2 ^ w))).val = (μ (csr.L_VAL + q)).toNat := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    exact ⟨(csr.hl_mem_iff v j _).2 ⟨q, h1, h3, by rw [hxl]; omega⟩, hxl⟩
  refine ⟨le_antisymm ?_ h2, hc⟩
  by_contra hlt
  rw [not_le] at hlt
  set a := csr.lOff (v.val * I + j.val)
  have ha := hpos a le_rfl (by omega)
  have hcard1 : (inst.L v j).card = 1 := by
    have := Finset.card_pos.2 ⟨_, ha.1⟩; omega
  have hb := hpos (a + 1) (by omega) (by omega)
  have heq := Finset.card_le_one.mp (by omega) _ ha.1 _ hb.1
  have hs := csr.hl_sorted v j a (a + 1) le_rfl (by omega) (by omega)
  have hv := congrArg ZMod.val heq
  rw [ha.2, hb.2] at hv
  have h0a := (hLv a (by omega)).1
  have h0b := (hLv (a + 1) (by omega)).1
  omega

end Cells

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
# R5 piece callee: small procedures (`ModSr2HubPieceCallPow`)

Part of `sr2hb_pieceLib_done` (task (d)).
* `sr2pcPowBody`: argument `s`, returns `2^s` (doubling loop), memory unchanged.
* `sr2pcAcc_meets`: the accumulator `sr2hpAccBody` as a call.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- `2^s` by doubling. Locals: `0 s`, `1` the power, `2` the counter. -/
def sr2pcPowBody : Stmt :=
  .set 1 (k 1) ;;
  .set 2 (k 0) ;;
  .while (v 2 <' v 0) (.set 1 (v 1 +' v 1) ;; .set 2 (v 2 +' k 1)) ;;
  .set 0 (v 1)

set_option maxHeartbeats 800000 in
theorem sr2pcPow_meets {lim : Limits} {P : Program} {p d s : ℕ} {μ : ℕ → ℤ}
    (hp : P[p]? = some sr2pcPowBody) (hw : ((2 ^ s : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(s : ℤ)] μ (20 * s + 30) fun r μ' => r = ((2 ^ s : ℕ) : ℤ) ∧ μ' = μ := by
  refine Meets.of_body hp ?_
  unfold sr2pcPowBody
  have hw1 : (1 : ℤ) ≤ lim.word := le_trans (by exact_mod_cast Nat.one_le_two_pow) hw
  refine sr_setThen 1 ?_ (sr_gv_const (c := 1) hw1) (by light_time)
  refine sr_setThen 0 ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
  let I (c : ℕ) (σ : State) : Prop :=
    c ≤ s ∧ σ.loc 0 = (s : ℤ) ∧ σ.loc 1 = ((2 ^ c : ℕ) : ℤ) ∧ σ.loc 2 = (c : ℤ) ∧ σ.mem = μ
  refine sr_next (s * (3 + 1 + 8) + (3 + 1))
    (Ends.whileConst (Q := I s) I s 8 ⟨Nat.zero_le _, by simp [frame], by simp, by simp, rfl⟩
      ?_ ?_ le_rfl) (by simp only [Expr.cost]; omega) ?_
  · rintro c ⟨l, m⟩ hc ⟨-, h0, h1, h2, hm⟩
    dsimp only at h0 h1 h2 hm
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h0, h2]; omega, ?_⟩
    have hpw : 2 ^ (c + 1) ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hc
    have hpe : 2 ^ c + 2 ^ c = 2 ^ (c + 1) := by rw [pow_succ]; ring
    refine sr_setThen ((2 ^ (c + 1) : ℕ) : ℤ) ?_
      (by rw [← hpe]; exact sr_gv_addN (sr_gv_var h1) (sr_gv_var h1)
            (by rw [hpe]; exact le_trans (by exact_mod_cast hpw) hw)) (by light_time)
    refine sr_set ((c + 1 : ℕ) : ℤ) ⟨by omega, by simp [h0], by simp, by simp, hm⟩
      (sr_gv_addN (sr_gv_var (by simp [h2])) (sr_gv_const (c := 1) hw1)
        (le_trans (by exact_mod_cast (le_trans (Nat.lt_two_pow_self).le hpw)) hw))
      (by light_time)
  · rintro ⟨l, m⟩ hI
    have hI' := hI
    obtain ⟨-, h0, -, h2, -⟩ := hI'
    dsimp only at h0 h2
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h0, h2]; omega, hI⟩
  · rintro ⟨l, m⟩ ⟨-, -, h1, -, hm⟩
    dsimp only at h1 hm
    exact Ends.setLast ⟨by simp [Expr.val, h1], hm⟩ (by simp [Expr.Safe]) (by light_time)


end APSPResearch.Modular.SharedRows

end
end

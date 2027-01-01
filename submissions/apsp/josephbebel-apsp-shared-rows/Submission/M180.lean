module

public import Submission.M131
public import Submission.M138
public import Submission.M141
public import Submission.M155
public import Submission.M159
public import Submission.M164
public import Submission.M174
public import Submission.M176
public import Submission.M177
public import Submission.M178
public import Submission.M179
public meta import Submission.M3
public import Submission.M67
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


section

-- proof-shrink (CSE: depth-sharing compression of theorem proofs)
set_option cse true
set_option cse.minSize 8

@[expose] public section


/-!
`Sr2lnkrtTuAsASMBldRTRes` = `Sr2lnkrtTuAsASMTLBRes` with exactly three changes (generated from ASMTLBa by script):
1. `geo : TLBGeo .. (PB + D) ..`, i.e. `geo.hhP : h.P = PB + D` (primed header `h.P = Ph = PB + Bnd`; the old `hhP : h.P = PB` is FALSE at `Ph`).
2. the 7 context fields `r4_ctxR/F/nB/extF/lP/lt/lK` are replaced by the single `C : Sr2lnkrtTuCtx ..` (produced by `bldRPG_C` from the `CA` atoms).
3. `pb_hWb pb_hBW` are stated at `lim.space` (not `PB + D`) and `hsp : PB + D <= lim.space` is a field: at `I.lim` with `D := Bnd` the old `hlim : lim.space = PB + D` is FALSE
   (`lim.space = PB + I.D`, `Ph + np <= PB + I.D` and `np >= 1`), but it was only used for `hW hsp hBW` of `T3_res` (re-proved below as `sr2lnkrtTuAsASMBldRT3_res`).
-/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000

namespace APSPResearch.Modular.SharedRows

open Light Sr2lnkrexG

structure Sr2lnkrtTuAsASMBldRTRes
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
    : Type where
  -- T2 choices (the masks / times / words / `Fr` of `WP5d_toPar` are DEFINED, see `sr2lnkrtTuAsASMTLBFr`)
  sg : Sr2lnkrtTuAsWP5aFree
  hb : ℕ
  phSrc : ℕ
  Wm : ℕ
  tF : ℕ
  w0 : ℕ
  w1 : ℕ
  w2 : ℕ
  Wc : ℕ
  φs : ℕ → ℕ → ℕ → ℕ → ℤ
  -- T5 data
  TUP : ℕ
  PH : ℕ
  POOL : ℕ
  EDG : ℕ
  CLS : ℕ
  nbc : ℕ
  END : ℕ
  cls : List (ℕ × List ℕ)
  -- T3 program data
  body : Stmt
  Eb : Stmt
  pdivB : Stmt
  ppvB : Stmt
  HE : List Stmt
  sp : Sr2lnkrtTuAsHSpec
  nl : ℕ
  ip : ℕ
  hbP : ℕ
  -- T4 / SZ9 data (the `z = PSz ..` tie)
  cn : ℕ → ℕ
  nE : ℕ
  nB : ℕ
  nI : ℕ
  nF : ℕ
  numJ2 : ℕ
  nPJ : ℕ
  nPv2 : ℕ
  nTg : ℕ
  geo : Sr2lnkrtTuAsASMTLBGeo Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB (PB + D) done0 pl EDG POOL
  -- GEO-level extra tie of T5/T2
  hphSrcPH : phSrc = PH
  hcfgPH : cfg.phSrc = PH
  hcfgZb : cfg.Zb = Zb
  hzdef : z = sr2lnkrtTuAsPSz pl.lab cn nE nB nI nF numJ2 nPJ nPv2 nTg
  -- T2 (decoder)
  d_Wb : Sr2lnkrtTuAsASMT2Wb lim lim.space
  d_Wd : Sr2lnkrtTuAsASMTWord Z t h nP lim Zb Λ ks pl w8 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2)
  d_hFrame : F = sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) φs
  d_hex : h.ex 29 = nP ∧ h.ex 15 = numJ
  d_G : Sr2lnkrtTuAsWP5dGap Γ t nPv Wc h
  d_hWnT : sg.sig_WnT = Γ.nktW
  d_hNW : Γ.nktNPos t ≤ h.nW * sg.sig_WnT
  d_htF : tF = sr2lnkrtTuAsQTDbT sg.sig_WnT (Γ.nktNPos t) Wm
  d_hks : ks = Γ.ks
  d_hcfg : cfg = sr2lnkrtTuAsNU11_cfg { hb := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).cfg_hb, Zb := Zb, phSrc := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).cfg_phSrc, ec_FT := (sr2lnkrtTuAsNU11_ecFT Γ), ec_FA := (sr2lnkrtTuAsNU11_FA Γ), ec_wm := (sr2lnkrtTuAsNU11_wm Γ Z), ec_X := Zb, eg_FT := (sr2lnkrtTuAsNU11_egFT Γ Z), eg_FA := (sr2lnkrtTuAsNU11_FA Γ), eg_wm := (sr2lnkrtTuAsNU11_wm Γ Z), eg_X := Zb, eg_HY := (sr2lnkrtTuAsNU11_HY Γ Z), er_X := Zb, er_N8 := (Γ.nktNPos t), er_Cb8 := (Γ.nktNPos t), er_Y8 := (Γ.PV t), er_sPV8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).er_sPV8, er_sN8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).er_sN8, er_tS8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).er_tS8, er_tF8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).er_tF8, er_eS8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).er_eS8, er_eF8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).er_eF8, en_X := Zb, en_N8 := (Γ.nktNPos t), en_Y8 := (max nP (Γ.PA t)), en_sPOOL8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).en_sPOOL8, en_sPA8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).en_sPA8, en_snPv8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).en_snPv8, en_sN8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).en_sN8, en_snP8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).en_snP8, en_snJ8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).en_snJ8, en_tS8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).en_tS8, en_tF8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).en_tF8, en_eS8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).en_eS8, en_eF8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).en_eF8 } { sig_FT := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FT, sig_TabT := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabT, sig_MetaT := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaT, sig_WM0T := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0T, sig_WM1T := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1T, sig_WmT := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WmT, sig_RmT := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_RmT, sig_WnT := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnT, sig_mkT := (Γ.nktNPos t), sig_XT := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_XT, sig_wmT := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wmT, sig_wm0T := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm0T, sig_wm1T := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm1T, sig_FP := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FP, sig_TabP := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabP, sig_MetaP := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaP, sig_WM0P := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0P, sig_WM1P := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1P, sig_WmP := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WmP, sig_RmP := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_RmP, sig_WnP := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnP, sig_mkP := (Γ.nktNPos t), sig_XP := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_XP, sig_wmP := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wmP, sig_wm0P := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm0P, sig_wm1P := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm1P, sig_FE := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FE, sig_TabE := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabE, sig_MetaE := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaE, sig_WM0E := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0E, sig_WM1E := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1E, sig_WmE := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WmE, sig_RmE := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_RmE, sig_WnE := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnE, sig_mkE := (Γ.nktNPos t), sig_XE := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_XE, sig_wmE := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wmE, sig_wm0E := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm0E, sig_wm1E := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm1E, sig_HYE := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_HYE, sig_wyE := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wyE } Dm h Λ ks
  d_hPA : h.PA = Γ.PA t
  d_hth : h.t = t
  d_eg_hKc : h.Kc = Γ.Kc
  d_hG : Λ.G = sr2lnklG ent
  d_hnP1 : 1 ≤ nP
  d_htG : 1 ≤ t * sr2lnklG ent
  d_hKc : 1 ≤ Γ.Kc
  d_sig_NT : Sr2lnkrtTuChAMkT lim.word Λ (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FT h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm h.nT pl.xv pl.κv (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0T (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1T (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_JT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WmT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_RmT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnT (Γ.nktNPos t) (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_XT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wmT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm0T (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm1T
  d_sig_NP : Sr2lnkrtTuChAMkT lim.word Λ (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FP h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm h.nT pl.lv pl.k1 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0P (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1P (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_JP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WmP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_RmP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnP (Γ.nktNPos t) (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_XP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wmP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm0P (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm1P
  d_sig_NE : Sr2lnkrtTuChAMkE lim.word Λ (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FE h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm h.nT pl.κv (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0E (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1E (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_HYE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_JE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WmE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_RmE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_ME (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnE (Γ.nktNPos t) (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_XE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wmE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm0E (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm1E (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wyE
  d_hvT : ∀ τ < h.nT, ∀ p < (Γ.nktNPos t), pl.sig.vT τ p = sr2lnkrtTuNxMkV ks (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnT Λ.G h.Kc p (sr2lnkrtTuNxTW0 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0T (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnT Λ.G h.Kc h.nTg h.nF h.nB (pl.xv τ) (pl.κv τ) dg p) (sr2lnkrtTuNxTW1 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1T (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FT Λ h.t h.Kc ks (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnT (pl.xv τ) p)
  d_hvP : ∀ τ < h.nT, ∀ p < (Γ.nktNPos t), pl.sig.vP τ p = sr2lnkrtTuNxMkV ks (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnP Λ.G h.Kc p (sr2lnkrtTuNxTW0 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0P (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnP Λ.G h.Kc h.nTg h.nF h.nB (pl.lv τ) (pl.k1 τ) dg p) (sr2lnkrtTuNxTW1 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1P (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FP Λ h.t h.Kc ks (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnP (pl.lv τ) p)
  d_hvE : ∀ τ < h.nT, ∀ p < (Γ.nktNPos t), pl.sig.vE τ p = sr2lnkrtTuNxMkV ks (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnE Λ.G h.Kc p (sr2lnkrtTuNxEW0 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0E (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnE Λ.G h.Kc h.nTg h.nF h.nB (pl.κv τ) dg p) (sr2lnkrtTuNxEW1 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1E (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_HYE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FE Λ h.t h.Kc ks (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnE (pl.κv τ) p)
  d_hPVh : h.PV = Γ.PV t
  -- T6 (staged words / masks): atoms
  m_dweV : ℕ → ℕ
  m_hmem : (sr2lnkrtTuLayDWE B0 z, z.nE * z.nW, m_dweV) ∈ done0
  m_hdv : ∀ idx, m_dweV idx = sr2lnkrtTuAsTQwe Z t fp π lst (idx / (3 * Z.nBlk t)) (idx % (3 * Z.nBlk t))
  m_hnW3 : z.nW = 3 * Z.nBlk t
  m_hAer : sr2lnkrtTuChAE B0 z ≤ pl.er.A
  m_hAen : sr2lnkrtTuChAE B0 z ≤ pl.en.A
  m_hWmd : ∀ g < sr2lnklG ent, ∀ k < 3, 2 ^ Γ.nktWd g k ≤ Wm + 1
  m_hSp : 16 * (Wm + 2 ^ sg.sig_WnT + Γ.nktNPos t + 4) + sg.sig_WnT + (h.DWE + pl.nE * h.nW) + 2 ≤ lim.space
  m_NR : Sr2lnkrtTuChAMkR lim.word Λ h.t h.Kc h.nB (sr2lnkrtTuAsASMT6_wr Γ 0) (sr2lnkrtTuAsASMT6_wr Γ 1) (sr2lnkrtTuAsASMT6_wr Γ 2) lim.space sg.sig_WnT (Γ.nktNPos t) Wm w0 w1 w2
  -- T5 (loader memory + edge words)
  i_Room : Sr2Room csr lim TUP
  i_hTB : TUP ≤ B0
  i_hB0PB : B0 ≤ PB
  i_hEE : E ≤ EDG
  i_hEND : END ≤ PB
  i_hEDGPB : EDG ≤ PB
  i_hPBsp : PB ≤ lim.space
  i_hPHle : PH + F.nCls ≤ TUP
  i_hPH : Sr2lcPhasesAt μ0 PH F.nCls ξ
  i_hw2Z : 2 ^ w ≤ Zb
  i_hPoolIn : ∀ j : Fin numJ, μ0 (POOL + j.val) = ((π j).val : ℤ)
  i_hPoolB : POOL + numJ ≤ TUP
  i_Loc : Sr2lcEdgesLoc μ0 EDG CLS nbc END inst π F (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup cls
  i_hLst : Sr2lnkrtTuAsASMT5Lst μ0 EDG inst π F (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup lst
  i_hxq : ∀ q < lst.length, lst[q]? = some (xq q)
  i_hxqmem : ∀ q, xq q ∈ lst
  i_hLab : ∀ x ∈ sr2lcEdges inst π F, (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup x < h.nT
  i_hqf : ∀ τ < h.nT, ∃ x, lst[qf τ]? = some x ∧ (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup x = τ
  i_hnR : numR ≤ Zb
  i_hnJ : numJ ≤ Zb
  i_hnPv : nPv ≤ Zb
  i_hnW : h.nW ≤ Zb
  i_hnPz : pl.nP ≤ Zb
  i_hnCls : F.nCls ≤ Zb
  i_hw8 : w8 = sr2lnkrtTuAsASMT5w (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup xq
  i_ha1def : a1q = fun q => sr2lnkrtTuJiPv π (xq q).2.1.val
  i_hvB : sr2lnkrtTuAsASMVofOK pl.lab h.nT vofB
  i_hrB : sr2lnkrtTuAsASMRclOK pl.lab h.nT Zb rclB
  i_hdLe : pl.hdSrL = sr2lnkrtTuSrHd h.EDGE h.POOL h.DWE h.nW pl.eg.A pl.er.A pl.en.A pl.ec.A pl.CRa pl.CJa pl.sbA numR numJ pl.nP
  i_hAr : ∀ s ∈ sr2lnkrtTuTLSlots h pl, B0 + sr2lnkrtTuLayK ≤ s.1 ∧ s.1 + s.2 ≤ E
  i_hEsp : E ≤ lim.space
  i_hdoneE : ∀ t' ∈ done0, t'.1 + t'.2.1 ≤ E
  i_hDWEsp : h.DWE ≤ lim.space
  r5_hEI0 : csr.eOff numR = 0 → csr.E_I ≤ B0 ∧ csr.E_D ≤ B0
  r5_hLV0 : csr.lOff (numR * numJ) = 0 → csr.L_VAL ≤ B0
  r5_hST0 : numI * numJ = 0 → csr.T_TAB ≤ B0
  r5_hmV : (pl.itm.VOF, pl.itm.nV, pl.itm.vofv) ∈ done0
  r5_hmR : (pl.itm.RCL, pl.itm.nR, pl.itm.rclv) ∈ done0
  r5_hmP : pl.itm.PH = pl.ph.A
  r5_hrclLt : ∀ τ < h.nT, ∀ ρ < pl.lab.cR τ, ∀ g < pl.lab.nLab τ, (pl.lab.vOf τ ρ g).isSome → pl.lab.rcl τ ρ g < F.nCls
  -- T4 (ties, budget, SZ atoms)
  r4_hlow : ∀ t' ∈ done0, B0 + sr2lnkrtTuLayK ≤ t'.1
  r4_hqf : ∀ τ, qf τ ≤ z.nE
  r4_hHv : ∀ s, 3 ≤ s → s < sr2lnkrtTuLayK → sr2lnkrtTuHvf h 0 0 0 s ≤ lim.space + 4000 * Zb
  /-- the context at the primed header (`h.P = PB + D`): produced by `bldRPG_C` from the `CA` atoms -/
  C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm
  r4_hTag : Z.nTag t ≤ Zb
  r4_hFam : Z.nFam t ≤ Zb
  r4_hnI0 : 0 < h.nI
  r4_hnIdef : h.nI = sr2lnktNI Z t
  r4_h1J : 1 ≤ numJ
  r4_hbv : ∀ q < pl.nE, pl.lab.eg (pl.xq q) ≤ pl.Bd ∧ (pl.F.cls ((pl.xq q).1, pl.π (pl.xq q).2.1)).val ≤ pl.Bd ∧ pl.lab.erow (pl.xq q) ≤ pl.Bd ∧ pl.lab.ename (pl.xq q) ≤ pl.Bd ∧ pl.a1q q ≤ pl.Bd ∧ h.DWE + q * h.nW ≤ lim.space ∧ pl.lab.cR (pl.lab.etup (pl.xq q)) ≤ pl.Bd ∧ pl.lab.cJ (pl.lab.etup (pl.xq q)) ≤ pl.Bd ∧ numR ≤ pl.Bd ∧ pl.nP ≤ pl.Bd ∧ numJ ≤ pl.Bd ∧ nPv ≤ pl.Bd ∧ h.nW ≤ pl.Bd
  r4_hnB : 16 * (8 * pl.nE + 10) ≤ pl.Bd
  r4_hpInZ : pIn ≤ Zb
  r4_hpOutZ : pOut ≤ Zb
  x4_hsub : ∀ t' ∈ sr2lnkrtTuAsNU1Tabs h pl, t' ∈ done0
  x4_hS : B0 + sr2lnkrtTuLayK ≤ sr2lnkrtTuAsPL1S0 B0 z done0
  x4_hE : sr2lnkrtTuAsPL1S0 B0 z done0 + sr2lnkrtTuAsTP2Total h (sr2lnkrtTuAsASMT4Pl0 Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB) + 1 ≤ E
  x4_hEPB : E ≤ PB
  x4_hZsp : 2 * Zb ≤ lim.space
  x4_hd : d + 3 < lim.depth
  x4_hChAE : sr2lnkrtTuChAE B0 z ≤ E
  x4_hnPle : nP ≤ nPv
  x4_hnPvInv : nPv ≤ z.nInv
  -- SZ9 bundle
  SZN : ℕ
  SZE : ℚ
  SZEe : ℚ
  SZC1 : ℝ
  SZC3 : ℝ
  SZC4 : ℝ
  SZnU : ℕ
  SZnSE : ℕ
  SZnSL : ℕ
  SZnEd : ℕ
  SZnPos : ℕ
  SZnGb : ℕ
  SZnUb : ℕ
  SZcapA : ℕ
  SZeRec : ℕ
  SZ : Sr2lnkrtTuSzTightAll SZN SZE SZEe z SZC1 SZC3 SZC4 SZnU SZnSE SZnSL numR numJ numI SZnEd (csr.eOff numR) (csr.lOff (numR * numJ)) F.nCls SZnPos SZnGb SZnUb SZcapA SZeRec
  hnEd : pl.nE ≤ SZnEd
  hnGb : pl.sig.nG ≤ SZnGb
  hNpos : pl.sig.N ≤ SZnPos
  x4_hU : sr2lnkrtTuFiIB pl.lab h.nT ≤ SZnU
  x4_hEz : sr2lnkrtTuFeRB pl.lab h.nT ≤ SZnSE
  x4_hL : sr2lnkrtTuFeSB pl.lab h.nT ≤ SZnSL
  a_ : Sr2lnkrtTuAsASMTAtoms SZN SZE SZC1 SZC3 SZC4 Zb w z.totW
  -- program group (T3 `_prog` inputs)
  p_hAt : Sr2lnkraAt P nl ip hbP body (sr2lnkrtTuAsTP17H Eb HE sp hbP pdivB ppvB)
  p_hnl : sp.nl = nl
  p_hsh : sp.tail.map (·.sh) = sr2lnkrtTuAsWP1dShs (sr2lnkrtTuAsASMTLBPar ent cfg pIn pOut)
  p_hhb : cfg.hb = hbP + 1 + HE.length
  p_hpS : pS = sr2lnkrtTuAsNU1P (hbP + 1 + HE.length) 26
  p_hpG : pG = sr2lnkrtTuAsNU1P (hbP + 1 + HE.length) 32
  p_hStd : Std lim
  p_hDall : ∀ sh ∈ sr2lnkrtTuAsWP1dShs (sr2lnkrtTuAsASMTLBPar ent cfg pIn pOut), ∀ e ∈ sr2lnkrtTuAsWP1dExprs sh, 3 + sr2lnkrexDep e ≤ D
  -- bucket P words
  hsp : PB + D ≤ lim.space
  pb_hWb : ((lim.space + 4000 * Zb : ℕ) : ℤ) ≤ lim.word
  pb_hBW : ((lim.space + (Zb + h.nT * (numR * numJ)) : ℕ) : ℤ) ≤ lim.word
  -- prologue ties (WP5bOut; supplier `sr2lnkrtTuAsASMTLB_ties` / `sr2lnkrtTuAsWP5b_ties`)
  o_O : Sr2lnkrtTuAsWP5bOut h numR numJ pl



noncomputable def sr2lnkrtTuAsASMBldRT3_res {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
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
    (Dd : Sr2lnkrtTuAsWP5aDec (μ0 := μ0) Z t fp π F cfg h z B0 nP xq lim PB D E Zb done0 Λ ks dg Dm pl w8) 
    (Pg : Sr2lnkrtTuAsWP1dProg lim P D B0 E pS pG pl)
    (Sz : Sr2lnkrtTuAsASMT3Sz Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB lim P d PB D E Zb done0 Λ ks dg Dm pS pG pl w8 Dd)
    (Rs : Sr2lnkrtTuAsASMT3Rest Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB lim P d PB D E Zb done0 Λ ks dg Dm pS pG pl w8 Dd)
    (hsp0 : PB + D ≤ lim.space) (hWb : ((lim.space + 4000 * Zb : ℕ) : ℤ) ≤ lim.word) (hBd : pl.Bd = Zb + h.nT * (numR * numJ))
    (hBW : ((lim.space + (Zb + h.nT * (numR * numJ)) : ℕ) : ℤ) ≤ lim.word) :
    Sr2lnkrtTuAsASMTRes Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB lim P d PB D E Zb done0 Λ ks dg Dm pS pG pl w8 Dd :=
  {
    hpl := Rs.hpl
    hz := Rs.hz
    hsub := Rs.hsub
    hS := Rs.hS
    hE := Rs.hE
    hlow := Rs.hlow
    hZsp := Rs.hZsp
    ps0Pr := Pg.ps0Pr
    ps1Pr := Pg.ps1Pr
    ps2Pr := Pg.ps2Pr
    ps3Pr := Pg.ps3Pr
    ps4Pr := Pg.ps4Pr
    ps5Pr := Pg.ps5Pr
    ps6Pr := Pg.ps6Pr
    C := Rs.C
    eiPr := Pg.eiPr
    edPr := Pg.edPr
    oxPr := Pg.oxPr
    stPr := Pg.stPr
    phPr := Pg.phPr
    loPr := Pg.loPr
    lvPr := Pg.lvPr
    hStd := Pg.hStd
    SZN := Sz.SZN
    SZE := Sz.SZE
    SZEe := Sz.SZEe
    SZC1 := Sz.SZC1
    SZC3 := Sz.SZC3
    SZC4 := Sz.SZC4
    SZnU := Sz.SZnU
    SZnSE := Sz.SZnSE
    SZnSL := Sz.SZnSL
    SZnEd := Sz.SZnEd
    SZnPos := Sz.SZnPos
    SZnGb := Sz.SZnGb
    SZnUb := Sz.SZnUb
    SZcapA := Sz.SZcapA
    SZeRec := Sz.SZeRec
    SZ := Sz.SZ
    hnEd := Sz.hnEd
    hnGb := Sz.hnGb
    hNpos := Sz.hNpos
    hnIz := Rs.hnIz
    ei_hloc := Rs.ei_hloc
    ed_hloc := Rs.ed_hloc
    ph_hloc := Rs.ph_hloc
    hμ := Rs.hμ
    lo_hloc := Rs.lo_hloc
    lv_hloc := Rs.lv_hloc
    hLnn := Rs.hLnn
    hLw := Rs.hLw
    ox_hloc := Rs.ox_hloc
    st_hloc := Rs.st_hloc
    nl_Pr := Pg.nl_Pr
    tt_Pr := Pg.tt_Pr
    hnT1 := (by have := Rs.hxqT 0; omega)
    hRB := Rs.hRB
    hSB := Rs.hSB
    hc1 := Rs.hc1
    hpj := Rs.hpj
    hoff := Rs.hoff
    hpIn := Rs.hpIn
    hpOut := Rs.hpOut
    hJB := Rs.hJB
    hSG := Rs.hSG
    sb_Pr := Pg.sb_Pr
    ib_Pr := Pg.ib_Pr
    hIB := Rs.hIB
    hnl := Rs.hnl
    sig_Pr := Pg.sig_Pr
    hnG := Rs.hnG
    hxW := Rs.hxW
    hκW := Rs.hκW
    hlW := Rs.hlW
    hdW := Rs.hdW
    h1W := Rs.h1W
    hES := (by have := Rs.hEPB; omega)
    hmV := Rs.hmV
    hmR := Rs.hmR
    hmP := Rs.hmP
    itm_Pr := Pg.itm_Pr
    hnI := Rs.hnI
    znU := (Rs.hIB)
    zRB := (Rs.hRB)
    hnLab := Rs.hnLab
    htot := Rs.htot
    htotR := Rs.htotR
    hS4000 := Rs.hS4000
    hvofB := Rs.hvofB
    hrclB := Rs.hrclB
    hvofBW := Rs.hvofBW
    hrclBW := Rs.hrclBW
    hun := Rs.hun
    hoff0 := Rs.hoff0
    hoffS := Rs.hoffS
    hW := hWb
    hsp := hsp0
    hd := Rs.hd
    hEPB := Rs.hEPB
    hHv := Rs.hHv
    hPr := Pg.hPr
    hDW := Rs.hDW
    S := Rs.S
    hw1 := Rs.hw1
    hw5 := Rs.hw5
    hwb := Rs.hwb
    hxqE := Rs.hxqE
    hrep := Rs.hrep
    hxqT := Rs.hxqT
    hXb := (fun τ _ => Rs.hxW τ)
    hKb := (fun τ _ => Rs.hκW τ)
    hBb := Rs.hBb
    hLb := (fun τ _ => Rs.hlW τ)
    h1b := (fun τ _ => Rs.h1W τ)
    eg_hPr := Pg.eg_hPr
    hw4 := Rs.hw4
    eg_hwb := Rs.eg_hwb
    er_hPr := Pg.er_hPr
    en_hPr := Pg.en_hPr
    hw2 := Rs.hw2
    en_hwb := Rs.en_hwb
    hPool := Rs.hPool
    ha1b := Rs.ha1b
    sr_w := Rs.sr_w
    sr_hPr := Pg.sr_hPr
    hHr := Pg.hHr
    hnB := Rs.hnB
    sr_hdW := Rs.sr_hdW
    hnCR := Rs.hnCR
    hnCJ := Rs.hnCJ
    hxt := Rs.hxt
    sr_S := Rs.sr_S
    sr_hw := Rs.sr_hw
    hpool0 := Rs.hpool0
    sr_ha1 := Rs.sr_ha1
    hbK := Rs.hbK
    hBW := hBW
    hbv := Rs.hbv
    hbS := Rs.hbS
    hdSr_Pr := Pg.hdSr_Pr
    hdEt_Pr := Pg.hdEt_Pr
    hdGs_Pr := Pg.hdGs_Pr
    hER := Rs.hER
    hK := (fun c hc => (Rs.hbK c hc).1)
    hg := (fun c hc => (Rs.hbv c hc).1)
    hrow_hnP := Rs.hrow_hnP
    hs := Rs.hs
    hc := (fun c hc => (Rs.hbv c hc).2.1)
    rz_Pr := Pg.rz_Pr
    gsSt_Pr := Pg.gsSt_Pr
    et_Pr := Pg.et_Pr
    hpS_nl := Pg.hpS_nl
    hb := Pg.hb
    gsSc_nl := Pg.gsSc_nl
    hlib := Pg.hlib
    gsSc_hb := Pg.gsSc_hb
    h1 := Pg.h1
    h2 := Pg.h2
  }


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
# BLDRT b: `H`, `Num`, `TL`, `BE` from the primed record `BldRTRes` (generated from ASMTLBa, `hlim` dropped, `Cx := R.C`).
-/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000

namespace APSPResearch.Modular.SharedRows

open Light Sr2lnkrexG

noncomputable def sr2lnkrtTuAsASMBldRT_H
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

    (R : Sr2lnkrtTuAsASMBldRTRes Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB lim P d PB D E Zb done0 Λ ks dg Dm pS pG pl w8)
    :
    Sr2lnkrtTuAsWP5bHyp Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB
      lim P d PB D E Zb done0 Λ ks dg Dm pS pG pl := by
  have hpl := R.geo.hpl
  have hnE : pl.nE = lst.length := by rw [hpl]; exact R.geo.hzE
  have hnEz : pl.nE = z.nE := by rw [hpl]; rfl
  have hlab : pl.lab = sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP := by rw [hpl]; rfl
  have hw : ∀ q k, w8 q k = sr2lnkrtTuAsASMT5w (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup xq q k :=
    fun q k => by rw [R.i_hw8]
  have hwq := fun q => sr2lnkrtTuAsASMT5_wb R.i_hnR R.i_hnJ R.i_hnPv (xq q)
  have h1Zb : 1 ≤ Zb := le_trans Nat.one_le_two_pow R.i_hw2Z
  have cols := sr2lnkrtTuAsASMT4_cols Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB (sr2lnkrtTuAsPL1S0 B0 z done0) pl R.r4_hTag R.r4_hFam h1Zb hpl
  have hxE : ∀ q, xq q ∈ sr2lcEdges inst π F := fun q => by
    rw [← R.i_hLst.2.1]; exact List.mem_toFinset.mpr (R.i_hxqmem q)
  have hxqT0 : ∀ q, (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup (xq q) < h.nT :=
    fun q => R.i_hLab _ (hxE q)
  have hxt := sr2lnkrtTuAsASMT4_hxt Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB (sr2lnkrtTuAsPL1S0 B0 z done0) pl hpl hxqT0
  have hBE : B0 ≤ E := by have := R.x4_hS; have := R.x4_hE; omega
  have hlay : Sr2lnkrtTuTLLay h B0 E pl := by
    rw [hpl]; exact sr2lnkrtTuAsNU5_lay Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB
      (sr2lnkrtTuAsPL1S0 B0 z done0) R.x4_hS R.x4_hE
  have lay := sr2lnkrtTuAsASMT4_lay_le B0 z
  have addr := sr2lnkrtTuAsASMT4_addr Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB (sr2lnkrtTuAsPL1S0 B0 z done0) pl hpl hlay R.i_hEsp (le_trans lay.2.1 R.x4_hChAE) (le_trans lay.1 R.x4_hChAE) R.r4_hqf R.geo.hDWE R.geo.hnW
  have hG1 : 1 ≤ sr2lnklG ent := by
    have := R.d_htG
    exact Nat.pos_of_ne_zero (fun h0 => by simp [h0] at this)
  have Cx := R.C
  have hH : B0 + sr2lnkrtTuLayK ≤ E := by have := R.x4_hS; have := R.x4_hE; omega
  have hAx : ∀ A, (A, pl.nE) ∈ sr2lnkrtTuTLSlots h pl → B0 ≤ A ∧ A + pl.nE ≤ E := fun A hm => by
    have := R.i_hAr _ hm; simp only at this; omega
  have hteE : ∀ te : ℕ → ℕ, (∀ q, te q = pl.lab.etup (pl.xq q)) → ∀ q < pl.nE, te q = (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup (xq q) :=
    fun te hte q _ => by rw [hte q, hlab, hpl]; rfl
  have hbb : ∀ τ, pl.bb τ = sr2lnkrtTuAsTQbb Z t fp inst π F τ := fun τ => by rw [hpl]; rfl
  have hteT : ∀ te : ℕ → ℕ, (∀ q, te q = pl.lab.etup (pl.xq q)) → ∀ q < pl.nE, te q < h.nT :=
    fun te hte q hq => by rw [hte q]; exact hxt q hq
  have hteer : ∀ q, pl.er.te q = pl.lab.etup (pl.xq q) := fun q => by rw [hpl]; rfl
  have hteen : ∀ q, pl.en.te q = pl.lab.etup (pl.xq q) := fun q => by rw [hpl]; rfl
  have hvTs : ∀ τ p, pl.sig.vT τ p = if sr2lnkrtTuAsNU5_sT Z t fp inst π F lst qf τ p then 1 else 0 := fun τ p => by rw [hpl]; rfl
  have hvEs : ∀ τ p, pl.sig.vE τ p = if sr2lnkrtTuAsNU5_sE Z t fp inst π F lst qf τ p then 1 else 0 := fun τ p => by rw [hpl]; rfl
  have hvPs : ∀ τ p, pl.sig.vP τ p = if sr2lnkrtTuAsTQP Z t fp inst π F τ p then 1 else 0 := fun τ p => by rw [hpl]; rfl
  have hsT : ∀ te : ℕ → ℕ, (∀ q, te q = pl.lab.etup (pl.xq q)) → ∀ q < pl.nE, ∀ p < Γ.nktNPos t,
      (if sr2lnkrtTuAsNU5_sT Z t fp inst π F lst qf (te q) p then 1 else 0) = sr2lnkrtTuAsASMT6_vT R.sg Λ ks dg h pl.xv pl.κv (te q) p :=
    fun te hte q hq p hp => by
      have := R.d_hvT (te q) (hteT te hte q hq) p hp
      rw [hvTs] at this; exact this
  have hsE : ∀ te : ℕ → ℕ, (∀ q, te q = pl.lab.etup (pl.xq q)) → ∀ q < pl.nE, ∀ p < Γ.nktNPos t,
      (if sr2lnkrtTuAsNU5_sE Z t fp inst π F lst qf (te q) p then 1 else 0) = sr2lnkrtTuAsASMT6_vE R.sg Λ ks dg h pl.κv (te q) p :=
    fun te hte q hq p hp => by
      have := R.d_hvE (te q) (hteT te hte q hq) p hp
      rw [hvEs] at this; exact this
  have hsP : ∀ te : ℕ → ℕ, (∀ q, te q = pl.lab.etup (pl.xq q)) → ∀ q < pl.nE, ∀ p < Γ.nktNPos t,
      (if sr2lnkrtTuAsTQP Z t fp inst π F (te q) p then 1 else 0) = sr2lnkrtTuAsASMT6_vP R.sg Λ ks dg h pl.lv pl.k1 (te q) p :=
    fun te hte q hq p hp => by
      have := R.d_hvP (te q) (hteT te hte q hq) p hp
      rw [hvPs] at this; exact this
  have H2 : Sr2lnkrtTuAsASMT2Hyp Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB lim PB D E Zb done0 Λ ks dg Dm pl w8
      (sr2lnkrtTuAsASMTLBFr Γ t R.sg Λ ks Dm h R.hb R.phSrc R.Wm R.tF R.w0 R.w1 R.w2) R.sg R.hb R.phSrc (Γ.nktNPos t) R.Wm
      (sr2lnkrtTuAsASMT6_tT R.sg Λ ks Dm h (Γ.nktNPos t)) (sr2lnkrtTuAsASMT6_tE R.sg Λ ks Dm h (Γ.nktNPos t)) (sr2lnkrtTuAsASMT6_tP R.sg Λ ks Dm h (Γ.nktNPos t))
      (sr2lnkrtTuNxMkT3 (15 * (sr2lnkrtTuAsASMT6_wr Γ 0).length + 30 * R.w0 + 200)
        (15 * (sr2lnkrtTuAsASMT6_wr Γ 1).length + 30 * R.w1 + 200)
        (15 * (sr2lnkrtTuAsASMT6_wr Γ 2).length + 30 * R.w2 + 200) R.Wm R.sg.sig_WnT (Γ.nktNPos t)) R.tF
      (sr2lnkrtTuAsASMT6_wr Γ 0) (sr2lnkrtTuAsASMT6_wr Γ 1) (sr2lnkrtTuAsASMT6_wr Γ 2) R.Wc
      (fun q p => decide (sr2lnkrtTuAsASMT6_vT R.sg Λ ks dg h pl.xv pl.κv (pl.er.te q) p = 1))
      (fun q p => decide (sr2lnkrtTuAsASMT6_vE R.sg Λ ks dg h pl.κv (pl.er.te q) p = 1))
      (fun q p => decide (sr2lnkrtTuAsASMT6_vP R.sg Λ ks dg h pl.lv pl.k1 (pl.er.te q) p = 1))
      (fun q p => decide (sr2lnkrtTuAsASMT6_vT R.sg Λ ks dg h pl.xv pl.κv (pl.en.te q) p = 1))
      (fun q p => decide (sr2lnkrtTuAsASMT6_vE R.sg Λ ks dg h pl.κv (pl.en.te q) p = 1))
      (fun q p => decide (sr2lnkrtTuAsASMT6_vP R.sg Λ ks dg h pl.lv pl.k1 (pl.en.te q) p = 1))
      (fun q p => decide (p ∈ Γ.nktReal t))
      (sr2lnkrtTuAsTQwe Z t fp π lst) (sr2lnkrtTuAsTQwe Z t fp π lst) lim.space :=
    {
      hFr := rfl
      G := R.d_G
      hNn := rfl
      hWnT := R.d_hWnT
      hNW := R.d_hNW
      htF := R.d_htF
      er_hT := sr2lnkrtTuAsASMT6_hT R.sg Λ ks dg Dm h pl done0 21 pl.er.A pl.er.te Cx (hAx pl.er.A (by simp [sr2lnkrtTuTLSlots])) hH (hteT pl.er.te hteer) R.d_sig_NT
      er_hE := sr2lnkrtTuAsASMT6_hE R.sg Λ ks dg Dm h pl done0 21 pl.er.A pl.er.te Cx (hAx pl.er.A (by simp [sr2lnkrtTuTLSlots])) hH (hteT pl.er.te hteer) R.d_sig_NE
      er_hP := sr2lnkrtTuAsASMT6_hP R.sg Λ ks dg Dm h pl done0 21 pl.er.A pl.er.te Cx (hAx pl.er.A (by simp [sr2lnkrtTuTLSlots])) hH (hteT pl.er.te hteer) R.d_sig_NP
      er_hrs := sr2lnkrtTuAsASMT6_hrs Z t fp inst π F lst qf xq pl.er.te pl.bb pl.nE (sr2lnkrtTuAsASMT6_vT R.sg Λ ks dg h pl.xv pl.κv) (sr2lnkrtTuAsASMT6_vE R.sg Λ ks dg h pl.κv) (sr2lnkrtTuAsASMT6_vP R.sg Λ ks dg h pl.lv pl.k1) (fun q hq => hxE q) (hteE pl.er.te hteer) hbb (hsT pl.er.te hteer) (hsE pl.er.te hteer) (hsP pl.er.te hteer)
      en_hT := sr2lnkrtTuAsASMT6_hT R.sg Λ ks dg Dm h pl done0 22 pl.en.A pl.en.te Cx (hAx pl.en.A (by simp [sr2lnkrtTuTLSlots])) hH (hteT pl.en.te hteen) R.d_sig_NT
      en_hE := sr2lnkrtTuAsASMT6_hE R.sg Λ ks dg Dm h pl done0 22 pl.en.A pl.en.te Cx (hAx pl.en.A (by simp [sr2lnkrtTuTLSlots])) hH (hteT pl.en.te hteen) R.d_sig_NE
      en_hP := sr2lnkrtTuAsASMT6_hP R.sg Λ ks dg Dm h pl done0 22 pl.en.A pl.en.te Cx (hAx pl.en.A (by simp [sr2lnkrtTuTLSlots])) hH (hteT pl.en.te hteen) R.d_sig_NP
      en_hR := sr2lnkrtTuAsASMT6_hR Γ t Λ ks dg Dm h R.sg pl done0 22 pl.en.A pl.en.te Cx (hAx pl.en.A (by simp [sr2lnkrtTuTLSlots])) hH R.d_hG R.d_hWnT R.d_hks R.d_eg_hKc R.m_NR
      en_hns := sr2lnkrtTuAsASMT6_hns Z t fp inst π F lst qf xq pl.en.te pl.bb pl.nE (sr2lnkrtTuAsASMT6_vT R.sg Λ ks dg h pl.xv pl.κv) (sr2lnkrtTuAsASMT6_vE R.sg Λ ks dg h pl.κv) (sr2lnkrtTuAsASMT6_vP R.sg Λ ks dg h pl.lv pl.k1) (fun q hq => hxE q) (hteE pl.en.te hteen) hbb (hsT pl.en.te hteen) (hsE pl.en.te hteen) (hsP pl.en.te hteen)
      er_hwd := sr2lnkrtTuAsASMT6_hwd Z t fp π lst 21 R.m_hmem R.geo.hDWE R.geo.hnW hnEz R.m_hnW3 R.m_hdv
      er_hKeep := sr2lnkrtTuAsASMT6_hKeep R.geo.hDWE R.geo.hnW hnEz R.m_hAer R.x4_hChAE R.x4_hEPB
      er_hwm := fun q _ i _ => sr2lnkrtTuAsASMT6_hwm fp π lst hG1 R.m_hWmd q i
      er_hDS := fun q hq => by have := Nat.mul_le_mul_right h.nW (show q + 1 ≤ pl.nE by omega); have e : (q + 1) * h.nW = q * h.nW + h.nW := Nat.succ_mul q h.nW; have := R.m_hSp; omega
      er_hM := fun q hq => by have := Nat.mul_le_mul_right h.nW (show q + 1 ≤ pl.nE by omega); have e : (q + 1) * h.nW = q * h.nW + h.nW := Nat.succ_mul q h.nW; have := R.m_hSp; omega
      er_hbit := fun q hq p hp => sr2lnkrtTuAsASMT6_hbit Z t fp π lst R.d_hWnT (fun q hq => R.i_hxq q (by omega)) q hq p hp
      en_hwd := sr2lnkrtTuAsASMT6_hwd Z t fp π lst 22 R.m_hmem R.geo.hDWE R.geo.hnW hnEz R.m_hnW3 R.m_hdv
      en_hKeep := sr2lnkrtTuAsASMT6_hKeep R.geo.hDWE R.geo.hnW hnEz R.m_hAen R.x4_hChAE R.x4_hEPB
      en_hwm := fun q _ i _ => sr2lnkrtTuAsASMT6_hwm fp π lst hG1 R.m_hWmd q i
      en_hDS := fun q hq => by have := Nat.mul_le_mul_right h.nW (show q + 1 ≤ pl.nE by omega); have e : (q + 1) * h.nW = q * h.nW + h.nW := Nat.succ_mul q h.nW; have := R.m_hSp; omega
      en_hM := fun q hq => by have := Nat.mul_le_mul_right h.nW (show q + 1 ≤ pl.nE by omega); have e : (q + 1) * h.nW = q * h.nW + h.nW := Nat.succ_mul q h.nW; have := R.m_hSp; omega
      en_hbit := fun q hq p hp => sr2lnkrtTuAsASMT6_hbit Z t fp π lst R.d_hWnT (fun q hq => R.i_hxq q (by omega)) q hq p hp
      hks := R.d_hks
      hpl := hpl
      hcfg := R.d_hcfg
      hwb := fun q _ => (by rw [hw q 1]; simp [sr2lnkrtTuAsASMT5w]; exact (hwq q).1)
      eg_hwb := fun q _ => (by rw [hw q 4]; simp [sr2lnkrtTuAsASMT5w]; exact (hwq q).2.2)
      en_hwb := fun q _ => (by rw [hw q 2]; simp [sr2lnkrtTuAsASMT5w]; exact (hwq q).2.1)
      ha1b := fun q _ => (by have := (π (xq q).2.1).isLt; have := R.i_hnPv; omega)
      hlW := cols.2.2.1
      hnJZ := R.i_hnJ
      hnPvZ := R.i_hnPv
      hPA := R.d_hPA
      hth := R.d_hth
      eg_hKc := R.d_eg_hKc
      hG := R.d_hG
      hnP1 := R.d_hnP1
      htG := R.d_htG
      hKc := R.d_hKc
      sig_NT := R.d_sig_NT
      sig_NP := R.d_sig_NP
      sig_NE := R.d_sig_NE
      hvT := R.d_hvT
      hvP := R.d_hvP
      hvE := R.d_hvE
      hPVh := R.d_hPVh
    }
  have Dd := sr2lnkrtTuAsASMT2_Dd Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB lim PB D E Zb done0 Λ ks dg Dm pl w8
    H2 R.d_Wb R.d_Wd R.φs R.d_hFrame R.d_hex
  have I5 : Sr2lnkrtTuAsASMT5In Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB lim P d PB D E Zb done0 Λ ks dg Dm pS pG pl w8 Dd
      R.TUP R.PH R.POOL R.EDG R.CLS R.nbc R.END R.cls :=
    {
    hpl := hpl
    hsub := R.x4_hsub
    Room := R.i_Room
    hTB := R.i_hTB
    hB0PB := R.i_hB0PB
    hEE := R.i_hEE
    hEND := R.i_hEND
    hEDGPB := R.i_hEDGPB
    hPBsp := R.i_hPBsp
    hPHle := R.i_hPHle
    hphSrc := R.hcfgPH
    hPH := R.i_hPH
    hw2Z := R.i_hw2Z
    hPoolIn := R.i_hPoolIn
    hPoolB := R.i_hPoolB
    hhPOOL := R.geo.hPOOL
    hEDGE := R.geo.hEDGE
    Loc := R.i_Loc
    hLst := R.i_hLst
    hnE := hnE
    hxq := R.i_hxq
    hxqmem := R.i_hxqmem
    hLab := R.i_hLab
    hqf := R.i_hqf
    hnR := R.i_hnR
    hnJ := R.i_hnJ
    hnPv := R.i_hnPv
    hnW := R.i_hnW
    hnPz := R.i_hnPz
    hnCls := R.i_hnCls
    hw8 := R.i_hw8
    ha1def := R.i_ha1def
    hvB := R.i_hvB
    hrB := R.i_hrB
    hdLe := R.i_hdLe
    hAr := R.i_hAr
    hEsp := R.i_hEsp
    hdoneE := R.i_hdoneE
    hDWEsp := R.i_hDWEsp
    }
  have R5 : Sr2lnkrtTuAsASMT5Res Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB lim P d PB D E Zb done0 Λ ks dg Dm pS pG pl w8 Dd :=
    {
    hEI0 := R.r5_hEI0
    hLV0 := R.r5_hLV0
    hST0 := R.r5_hST0
    hmV := R.r5_hmV
    hmR := R.r5_hmR
    hmP := R.r5_hmP
    hrclLt := R.r5_hrclLt
    }
  have O5 := sr2lnkrtTuAsASMT5_out Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB lim P d PB D E Zb done0 Λ ks dg Dm pS pG pl w8 Dd
    R.TUP R.PH R.POOL R.EDG R.CLS R.nbc R.END R.cls I5 R5
  have at4 := sr2lnkrtTuAsWP5b_atoms R.a_.hN R.a_.h1 R.a_.h3 R.a_.hC1 R.a_.hC3 R.a_.hbig
  have hC4 : (0 : ℝ) ≤ R.SZC4 := by linarith [R.a_.hC4]
  have hp : (0 : ℝ) ≤ sr2lcPow R.SZC4 0 R.SZN R.SZE := by
    have hN1 : (1 : ℝ) ≤ R.SZN := by exact_mod_cast R.a_.hN
    have : (0 : ℝ) ≤ (R.SZN : ℝ) ^ ((R.SZE : ℚ) : ℝ) := by positivity
    simp only [sr2lcPow]; positivity
  have hZ8 : 8 * sr2lcPow R.SZC4 0 R.SZN R.SZE ≤ (Zb : ℝ) := by linarith [at4.1]
  have hoffs := sr2lnkrtTuAsASMT4_hoff Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB (sr2lnkrtTuAsPL1S0 B0 z done0) pl hpl R.geo.hoffdef
  have hnT1 : 1 ≤ h.nT := by have := O5.hxqT 0; omega
  have hc1 := sr2lnkrtTuAsASMT4_hc1 Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB (sr2lnkrtTuAsPL1S0 B0 z done0) pl hpl
  have sz4 := sr2lnkrtTuAsASMT4_sz (space := lim.space) Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB (sr2lnkrtTuAsPL1S0 B0 z done0) pl R.SZ at4.2.2.2 hZ8 R.hzdef R.geo.hznT R.geo.hnIz hnT1
    R.x4_hU R.x4_hEz R.x4_hL hc1 hoffs.1 hoffs.2 (fun τ => by rw [hlab]; exact R.geo.hpjdef τ) hpl
  have hBd : pl.Bd = Zb + h.nT * (numR * numJ) := by
    have := sr2lnkrtTuAsASMT4_Bd Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB (sr2lnkrtTuAsPL1S0 B0 z done0) pl hpl
    rw [R.hcfgZb] at this; exact this
  have hbKo := sr2lnkrtTuAsASMT4_hbK pl.lab h.nT Zb pl.nE pl.xq hxt R.r4_h1J
  have hbS := sr2lnkrtTuAsASMT4_hbS (h := h) (pl := pl) (Zb := pl.Bd) rfl hxt (by have := sz4.2.1; omega)
  have Rs : Sr2lnkrtTuAsASMT3Rest Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB lim P d PB D E Zb done0 Λ ks dg Dm pS pG pl w8 Dd :=
    { hpl := hpl
      hz := R.geo.hznT
      hsub := R.x4_hsub
      hS := R.x4_hS
      hE := R.x4_hE
      hlow := R.r4_hlow
      hZsp := R.x4_hZsp
      C := R.C
      hnIz := R.geo.hnIz
      ei_hloc := O5.ei_hloc
      ed_hloc := O5.ed_hloc
      ph_hloc := O5.ph_hloc
      hμ := O5.hμ
      lo_hloc := O5.lo_hloc
      lv_hloc := O5.lv_hloc
      hLnn := O5.hLnn
      hLw := O5.hLw
      ox_hloc := O5.ox_hloc
      st_hloc := O5.st_hloc
      hRB := sz4.1
      hSB := sz4.2.1
      hc1 := hc1
      hpj := sz4.2.2.2.1
      hoff := sz4.2.2.2.2.1
      hpIn := by rw [hpl]; exact R.r4_hpInZ
      hpOut := by rw [hpl]; exact R.r4_hpOutZ
      hJB := addr.1
      hSG := addr.2.1
      hIB := sz4.2.2.1
      hnl := sr2lnkrtTuAsASMT4_hnl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB (sr2lnkrtTuAsPL1S0 B0 z done0) pl hpl R.r4_hnIdef
      hnG := sr2lnkrtTuAsASMT4_hnG Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB (sr2lnkrtTuAsPL1S0 B0 z done0) pl hpl hG1
      hxW := cols.1
      hκW := cols.2.1
      hlW := cols.2.2.1
      hdW := addr.2.2.1
      h1W := cols.2.2.2.1
      hmV := O5.hmV
      hmR := O5.hmR
      hmP := O5.hmP
      hnI := sr2lnkrtTuAsASMT4_hnI Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB (sr2lnkrtTuAsPL1S0 B0 z done0) pl hpl R.r4_hnI0
      hnLab := sr2lnkrtTuAsASMT4_hnLab Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB (sr2lnkrtTuAsPL1S0 B0 z done0) pl hpl R.r4_hnI0 R.r4_hnIdef
      htot := sz4.2.2.2.2.2.1
      htotR := sz4.2.2.2.2.2.2.1
      hS4000 := sz4.2.2.2.2.2.2.2
      hvofB := O5.hvofB
      hrclB := O5.hrclB
      hvofBW := O5.hvofBW
      hrclBW := O5.hrclBW
      hun := O5.hun
      hoff0 := hoffs.1
      hoffS := hoffs.2
      hd := R.x4_hd
      hEPB := R.x4_hEPB
      hHv := R.r4_hHv
      hDW := addr.2.2.2
      S := O5.S
      hw1 := O5.hw1
      hw5 := O5.hw5
      hwb := O5.hwb
      hxqE := O5.hxqE
      hrep := O5.hrep
      hxqT := O5.hxqT
      hBb := fun τ _ => cols.2.2.2.2 τ
      hw4 := O5.hw4
      eg_hwb := O5.eg_hwb
      hw2 := O5.hw2
      en_hwb := O5.en_hwb
      hPool := O5.hPool
      ha1b := O5.ha1b
      sr_w := O5.sr_w
      hnB := R.r4_hnB
      sr_hdW := O5.sr_hdW
      hnCR := (sr2lnkrtTuAsASMT4_nC Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB (sr2lnkrtTuAsPL1S0 B0 z done0) pl hpl R.geo.hznT).1
      hnCJ := (sr2lnkrtTuAsASMT4_nC Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB (sr2lnkrtTuAsPL1S0 B0 z done0) pl hpl R.geo.hznT).2
      hxt := hxt
      sr_S := O5.sr_S
      sr_hw := O5.sr_hw
      hpool0 := O5.hpool0
      sr_ha1 := O5.sr_ha1
      hbK := fun q hq => by have := hbKo q hq; rw [hBd]; exact this
      hbv := R.r4_hbv
      hbS := hbS
      hER := sr2lnkrtTuAsASMT4_hER Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB (sr2lnkrtTuAsPL1S0 B0 z done0) pl hpl R.geo.hERdef
      hrow_hnP := sr2lnkrtTuAsASMT4_hnP Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB (sr2lnkrtTuAsPL1S0 B0 z done0) pl R.SZ.tight at4.2.2.2 R.x4_hnPle R.x4_hnPvInv hpl
      hs := sr2lnkrtTuAsASMT4_hs Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB (sr2lnkrtTuAsPL1S0 B0 z done0) pl hpl O5.hxqT sz4.2.1 }
  let Pg := sr2lnkrtTuAsASMT3_prog Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB lim P d PB D E Zb done0 Λ ks dg Dm pS pG pl w8 Dd
    hpl R.p_hAt R.p_hnl R.p_hsh R.p_hhb R.p_hpS R.p_hpG ⟨R.p_hStd, I5.hAr, R.p_hDall⟩
  let Sz := sr2lnkrtTuAsASMT3_szOf Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB lim P d PB D E Zb done0 Λ ks dg Dm pS pG pl w8 Dd
    R.SZ R.hnEd R.hnGb R.hNpos
  let R3 := sr2lnkrtTuAsASMBldRT3_res Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB lim P d PB D E Zb done0 Λ ks dg Dm pS pG pl w8 Dd
    Pg Sz Rs R.hsp R.pb_hWb hBd R.pb_hBW
  exact sr2lnkrtTuAsASMT_hyp Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB lim P d PB D E Zb done0 Λ ks dg Dm pS pG pl w8 Dd
    R3 R.o_O R.a_

/-- **B8 (`Num`)**: the NU9 bundle at the limits `lim` with `lim.space = PB + D`. -/
theorem sr2lnkrtTuAsASMBldRT_Num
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

    (R : Sr2lnkrtTuAsASMBldRTRes Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB lim P d PB D E Zb done0 Λ ks dg Dm pS pG pl w8)
    :
    Sr2lnkrtTuNum lim P h z d PB D B0 E Zb μ0 done0 Λ ks dg Dm pl pS pG :=
  sr2lnkrtTuAsWP5b_num Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB lim P d PB D E Zb done0 Λ ks dg Dm pS pG pl
    (sr2lnkrtTuAsASMBldRT_H Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB lim P d PB D E Zb done0 Λ ks dg Dm pS pG pl w8 R)

/-- **THE TL FIELD** of `Sr2lnkrtTuAsASMFRes2` (`TP15Tail lim P' d h z PB D B0 E Zb μ1 done0 Λ ks dg Dm pl pS pG`) at any `lim` with `lim.space = PB + D`
(`μ0 := μ1` is the loader-post memory; `P := P'`). -/
theorem sr2lnkrtTuAsASMBldRT_TL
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

    (R : Sr2lnkrtTuAsASMBldRTRes Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB lim P d PB D E Zb done0 Λ ks dg Dm pS pG pl w8)
    :
    Sr2lnkrtTuAsTP15Tail lim P d h z PB D B0 E Zb μ0 done0 Λ ks dg Dm pl pS pG :=
  ⟨sr2lnkrtTuAsASMBldRT_Num Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB lim P d PB D E Zb done0 Λ ks dg Dm pS pG pl w8 R⟩

/-- **THE BE FIELD** (B9 via `sr2lnkrtTuAsASME2_B9`), sharing the same `WP5bHyp` record `ASMTLB_H` as B8. `I`, `hT` are the unchanged inputs of ASME. -/
theorem sr2lnkrtTuAsASMBldRT_BE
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

    (R : Sr2lnkrtTuAsASMBldRTRes Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB lim P d PB D E Zb done0 Λ ks dg Dm pS pG pl w8)

    {c kb pBe jFR jPOOL jPB K RECE TUP EDG Bud : ℕ} {μ μinit : ℕ → ℤ} {cj : ℕ → ℕ}
    {rclv vofv : ℕ → ℕ → ℕ → ℕ} {inv0 : ℕ → ℕ} {jofv : ℕ → ℕ → ℕ} {Rq : ℤ → (ℕ → ℤ) → Prop}
    (I : Sr2lnkrtTuAsASMEIn lim P d csr ξ h z B0 PB D E RECE TUP EDG c kb pBe Bud pl done0 μ μinit off pj cj
      rclv vofv inv0 jofv Rq)
    {Tfin : ℕ}
    (hT : sr2lnkrtTuAsTDPCost (sr2lnkrtTuAsWP7Fl c kb 4) + ((sr2lnkrtTuAsWP7Js kb).length + 2 +
      sr2lnkrtTuAsWP7Tbe csr pl.π pl.F (Sr2lcRd.ofCsr csr) ξ (sr2lnkrtTuAsWP7cPsi ξ pl.F.nCls) pl.lab
        (sr2lnkrtTuFiIB pl.lab pl.lab.nT) (sr2lnkrtTuFeRB pl.lab pl.lab.nT) pl.nE (sr2lnkrtTuFeSB pl.lab pl.lab.nT)
        (sr2lnkrtTuFiIt pl.lab pl.sh pl.lab.nT)
        (sr2lnkrtTuFeEnt pl.lab (sr2lnkrtTuAsWP7eXs pl) pl.nE pl.R0 pl.nLm pl.cZ)) ≤ Tfin) :
    Sr2lnkrtTuAsWP7bBackEnd lim P d μ c jFR jPOOL jPB K PB D B0 E 4 RECE TUP numI w h z pl done0
      (sr2lnkrtTuAsTP6Fin (sr2lnkrtTuAsWP7Fl c kb 4) pBe (sr2lnkrtTuAsWP7Js kb)) Tfin
      (fun σ => Rq (σ.loc 0) σ.mem) :=
  sr2lnkrtTuAsASME2_B9 Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB lim P d PB D E Zb done0 Λ ks dg Dm pS pG pl
    (sr2lnkrtTuAsASMBldRT_H Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB lim P d PB D E Zb done0 Λ ks dg Dm pS pG pl w8 R) I hT

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-! # BLDD b: the TLR record: residual structure and builder (GENERATED from `ASMTLBRes`; see BldDa TABLE). -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light Sr2lnkrexG

/-- THE ONE RESIDUAL of the TLR record: the fields of `Sr2lnkrtTuAsASMTLBRes` that no finished lemma produces. -/
structure Sr2lnkrtTuAsASMBldDRes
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
  d_Wb : Sr2lnkrtTuAsASMT2Wb lim lim.space
  d_Wd : Sr2lnkrtTuAsASMTWord Z t h nP lim Zb Λ ks pl w8 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2)
  d_G : Sr2lnkrtTuAsWP5dGap Γ t nPv Wc h
  d_hNW : Γ.nktNPos t ≤ h.nW * sg.sig_WnT
  d_hks : ks = Γ.ks
  d_hcfg : cfg = sr2lnkrtTuAsNU11_cfg { hb := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).cfg_hb, Zb := Zb, phSrc := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).cfg_phSrc, ec_FT := (sr2lnkrtTuAsNU11_ecFT Γ), ec_FA := (sr2lnkrtTuAsNU11_FA Γ), ec_wm := (sr2lnkrtTuAsNU11_wm Γ Z), ec_X := Zb, eg_FT := (sr2lnkrtTuAsNU11_egFT Γ Z), eg_FA := (sr2lnkrtTuAsNU11_FA Γ), eg_wm := (sr2lnkrtTuAsNU11_wm Γ Z), eg_X := Zb, eg_HY := (sr2lnkrtTuAsNU11_HY Γ Z), er_X := Zb, er_N8 := (Γ.nktNPos t), er_Cb8 := (Γ.nktNPos t), er_Y8 := (Γ.PV t), er_sPV8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).er_sPV8, er_sN8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).er_sN8, er_tS8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).er_tS8, er_tF8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).er_tF8, er_eS8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).er_eS8, er_eF8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).er_eF8, en_X := Zb, en_N8 := (Γ.nktNPos t), en_Y8 := (max nP (Γ.PA t)), en_sPOOL8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).en_sPOOL8, en_sPA8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).en_sPA8, en_snPv8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).en_snPv8, en_sN8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).en_sN8, en_snP8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).en_snP8, en_snJ8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).en_snJ8, en_tS8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).en_tS8, en_tF8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).en_tF8, en_eS8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).en_eS8, en_eF8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).en_eF8 } { sig_FT := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FT, sig_TabT := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabT, sig_MetaT := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaT, sig_WM0T := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0T, sig_WM1T := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1T, sig_WmT := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WmT, sig_RmT := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_RmT, sig_WnT := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnT, sig_mkT := (Γ.nktNPos t), sig_XT := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_XT, sig_wmT := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wmT, sig_wm0T := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm0T, sig_wm1T := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm1T, sig_FP := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FP, sig_TabP := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabP, sig_MetaP := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaP, sig_WM0P := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0P, sig_WM1P := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1P, sig_WmP := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WmP, sig_RmP := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_RmP, sig_WnP := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnP, sig_mkP := (Γ.nktNPos t), sig_XP := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_XP, sig_wmP := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wmP, sig_wm0P := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm0P, sig_wm1P := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm1P, sig_FE := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FE, sig_TabE := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabE, sig_MetaE := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaE, sig_WM0E := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0E, sig_WM1E := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1E, sig_WmE := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WmE, sig_RmE := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_RmE, sig_WnE := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnE, sig_mkE := (Γ.nktNPos t), sig_XE := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_XE, sig_wmE := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wmE, sig_wm0E := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm0E, sig_wm1E := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm1E, sig_HYE := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_HYE, sig_wyE := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wyE } Dm h Λ ks
  d_hG : Λ.G = sr2lnklG ent
  d_hnP1 : 1 ≤ nP
  d_htG : 1 ≤ t * sr2lnklG ent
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
  i_hw8 : w8 = sr2lnkrtTuAsASMT5w (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup xq
  i_ha1def : a1q = fun q => sr2lnkrtTuJiPv π (xq q).2.1.val
  i_hvB : sr2lnkrtTuAsASMVofOK pl.lab h.nT vofB
  i_hrB : sr2lnkrtTuAsASMRclOK pl.lab h.nT Zb rclB
  i_hAr : ∀ s ∈ sr2lnkrtTuTLSlots h pl, B0 + sr2lnkrtTuLayK ≤ s.1 ∧ s.1 + s.2 ≤ E
  i_hDWEsp : h.DWE ≤ lim.space
  r5_hmV : (pl.itm.VOF, pl.itm.nV, pl.itm.vofv) ∈ done0
  r5_hmR : (pl.itm.RCL, pl.itm.nR, pl.itm.rclv) ∈ done0
  r5_hmP : pl.itm.PH = pl.ph.A
  r5_hrclLt : ∀ τ < h.nT, ∀ ρ < pl.lab.cR τ, ∀ g < pl.lab.nLab τ, (pl.lab.vOf τ ρ g).isSome → pl.lab.rcl τ ρ g < F.nCls
  r4_hlow : ∀ t' ∈ done0, B0 + sr2lnkrtTuLayK ≤ t'.1
  r4_hHv : ∀ s, 3 ≤ s → s < sr2lnkrtTuLayK → sr2lnkrtTuHvf h 0 0 0 s ≤ lim.space + 4000 * Zb
  r4_ctxR : Sr2lnkrtTuFmR Λ lim.word lim.space PB D μ0 h.P h.Kc ks
  r4_ctxF : Sr2lnkrtTuNxFr lim.space PB D μ0 h.FR h.nTg h.nF h.nB dg Dm
  r4_ctxnB : h.nB = h.t * Λ.G * h.Kc
  r4_ctxextF : E ≤ h.FR ∨ h.FR + h.nB * (h.nTg + h.nF) ≤ B0
  r4_ctxlP : Λ.lP = 3 + sr2lnkrtTuSlP
  r4_ctxlt : Λ.lt = 3 + sr2lnkrtTuSlt
  r4_ctxlK : Λ.lK = 3 + sr2lnkrtTuSlK
  r4_hnIdef : h.nI = sr2lnktNI Z t
  r4_hbv : ∀ q < pl.nE, pl.lab.eg (pl.xq q) ≤ pl.Bd ∧ (pl.F.cls ((pl.xq q).1, pl.π (pl.xq q).2.1)).val ≤ pl.Bd ∧ pl.lab.erow (pl.xq q) ≤ pl.Bd ∧ pl.lab.ename (pl.xq q) ≤ pl.Bd ∧ pl.a1q q ≤ pl.Bd ∧ h.DWE + q * h.nW ≤ lim.space ∧ pl.lab.cR (pl.lab.etup (pl.xq q)) ≤ pl.Bd ∧ pl.lab.cJ (pl.lab.etup (pl.xq q)) ≤ pl.Bd ∧ numR ≤ pl.Bd ∧ pl.nP ≤ pl.Bd ∧ numJ ≤ pl.Bd ∧ nPv ≤ pl.Bd ∧ h.nW ≤ pl.Bd
  r4_hnB : 16 * (8 * pl.nE + 10) ≤ pl.Bd
  r4_hpOutZ : pOut ≤ Zb
  x4_hsub : ∀ t' ∈ sr2lnkrtTuAsNU1Tabs h pl, t' ∈ done0
  x4_hE : sr2lnkrtTuAsPL1S0 B0 z done0 + sr2lnkrtTuAsTP2Total h (sr2lnkrtTuAsASMT4Pl0 Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB) + 1 ≤ E
  x4_hd : d + 3 < lim.depth
  x4_hnPvInv : nPv ≤ z.nInv
  hnGb : pl.sig.nG ≤ SZnGb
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
  {D : Sr2lnkrtTuAsASMDesign} {Ne' : ℕ}

/-- The residual at the single choice of data. -/
abbrev BldDResI (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Dt : Sr2lnkrtTuAsASMBldBData) : Type :=
  Sr2lnkrtTuAsASMBldDRes I.split I.steps (I.split.fp I.steps I.φ) I.inst (I.fam.pv I.π) (I.fam.frame I.φ) Dt.cfg
    (I.bldBh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) (I.shape nE) (B.csr1 H) I.ξ I.B0 0 (L.np - 1) I.nP U.lst U.qf
    I.bldBoff I.bldBpj (I.bldBER nE U.xq) U.xq Dt.a1q (I.fullQ nE).phA Dt.vofB Dt.rclB I.lim I.P I.dp I.PB I.D I.liveEnd I.Ztail
    Dt.done0 Dt.Λ Dt.ks Dt.dg Dt.Dm (sr2lnkrtTuAsWP1pS I.hT) (sr2lnkrtTuAsWP1pG I.hT) (bldBpl B H U Dt) Dt.w8
    (bldMJ_sg L nc om I.lim.space I.Zfront) (I.hT) (I.PH) (sr2lnkreWm L nc) (sr2lnkrtTuAsQTDbT (Sr2lnkrtTuAsBldA.sg L nc om).sig_WnT (I.geo.nktNPos I.steps) (sr2lnkreWm L nc)) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreDn18WnC L nc) (I.geo.phis) (I.TUP) (I.PH) (I.POOL) (I.EDG) (CLS) (L.nb) (U.fin) ((I.fam.tups I.φ sr2lcξ0).map fun c => (c.pop, c.sig)) (A.body I.nl I.hb (sr2lnkrmNp L.nb 0)) (QE.body η I.nl (I.hb + 1) (sr2lnkrmNp L.nb 0)) (sr2lnkrtTuAsTDPDivBody (I.nl + 1) (I.nl + 2) I.nl) (sr2lnkrexBody 3 2 (I.nl + 1) (I.nl + 2) I.nl (sr2lnkrtTuAsWP3E L nc)) (QE.H η I.nl (I.hb + 1) (sr2lnkrmNp L.nb 0)) (A.sp I.nl) (I.nl) (I.i) (I.hb) (I.cn) (nE) (I.split.nBlk I.steps) (I.split.nTag I.steps / I.split.nFam I.steps) (I.split.nFam I.steps) (I.numJ) (I.nP) (I.PA) (I.split.nTag I.steps) (fun idx => sr2lnkrtTuAsTQwe I.split I.steps (I.split.fp I.steps I.φ) (I.fam.pv I.π) U.lst (idx / (3 * I.split.nBlk I.steps)) (idx % (3 * I.split.nBlk I.steps))) (I.N) (sr2lnkraE S L η I.N I.es) (sr2lnkraE S L η I.N I.es - (S.st (I.es.map (srExchRate I.N))).A - η) (24 * (sr2lnkrtTuAsSZM L nc η : ℝ)^6) (24 * (sr2lnkrtTuAsSZHM L nc η : ℝ)^6) (24 * (sr2lnkrtTuAsSZIM L nc η : ℝ)^7) (sr2lnkrtTuFiIB I.label I.label.nT) (sr2lnkrtTuFeRB I.label I.label.nT) (sr2lnkrtTuFeSB I.label I.label.nT) (nE) (I.geo.nktNPos I.steps) (L.nb) (sr2lnkrtTuFiIB I.label I.label.nT) (I.inst.capA) (sr2lnkrtTuFiIB I.label I.label.nT)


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
# BLDRT c: residual `BldRTAt` and the builder `sr2lnkrtTuAsASMBldRT_rec` of the primed TL/BE record at the post-copy memory `μ1`
(TABLE: see the docstring of `ModSr2LayNestedKindRamTuAsASMBldRTd`).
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

/-- The residual (generated from `BldDRes`: the 7 `r4_ctx*` fields are replaced by the 5 `CA` atoms of `bldRPG_C`). -/
structure Sr2lnkrtTuAsASMBldRTAt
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
  d_Wb : Sr2lnkrtTuAsASMT2Wb lim lim.space
  d_Wd : Sr2lnkrtTuAsASMTWord Z t h nP lim Zb Λ ks pl w8 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2)
  d_G : Sr2lnkrtTuAsWP5dGap Γ t nPv Wc h
  d_hNW : Γ.nktNPos t ≤ h.nW * sg.sig_WnT
  d_hks : ks = Γ.ks
  d_hcfg : cfg = sr2lnkrtTuAsNU11_cfg { hb := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).cfg_hb, Zb := Zb, phSrc := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).cfg_phSrc, ec_FT := (sr2lnkrtTuAsNU11_ecFT Γ), ec_FA := (sr2lnkrtTuAsNU11_FA Γ), ec_wm := (sr2lnkrtTuAsNU11_wm Γ Z), ec_X := Zb, eg_FT := (sr2lnkrtTuAsNU11_egFT Γ Z), eg_FA := (sr2lnkrtTuAsNU11_FA Γ), eg_wm := (sr2lnkrtTuAsNU11_wm Γ Z), eg_X := Zb, eg_HY := (sr2lnkrtTuAsNU11_HY Γ Z), er_X := Zb, er_N8 := (Γ.nktNPos t), er_Cb8 := (Γ.nktNPos t), er_Y8 := (Γ.PV t), er_sPV8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).er_sPV8, er_sN8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).er_sN8, er_tS8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).er_tS8, er_tF8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).er_tF8, er_eS8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).er_eS8, er_eF8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).er_eF8, en_X := Zb, en_N8 := (Γ.nktNPos t), en_Y8 := (max nP (Γ.PA t)), en_sPOOL8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).en_sPOOL8, en_sPA8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).en_sPA8, en_snPv8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).en_snPv8, en_sN8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).en_sN8, en_snP8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).en_snP8, en_snJ8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).en_snJ8, en_tS8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).en_tS8, en_tF8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).en_tF8, en_eS8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).en_eS8, en_eF8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).en_eF8 } { sig_FT := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FT, sig_TabT := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabT, sig_MetaT := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaT, sig_WM0T := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0T, sig_WM1T := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1T, sig_WmT := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WmT, sig_RmT := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_RmT, sig_WnT := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnT, sig_mkT := (Γ.nktNPos t), sig_XT := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_XT, sig_wmT := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wmT, sig_wm0T := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm0T, sig_wm1T := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm1T, sig_FP := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FP, sig_TabP := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabP, sig_MetaP := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaP, sig_WM0P := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0P, sig_WM1P := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1P, sig_WmP := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WmP, sig_RmP := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_RmP, sig_WnP := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnP, sig_mkP := (Γ.nktNPos t), sig_XP := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_XP, sig_wmP := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wmP, sig_wm0P := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm0P, sig_wm1P := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm1P, sig_FE := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FE, sig_TabE := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabE, sig_MetaE := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaE, sig_WM0E := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0E, sig_WM1E := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1E, sig_WmE := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WmE, sig_RmE := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_RmE, sig_WnE := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnE, sig_mkE := (Γ.nktNPos t), sig_XE := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_XE, sig_wmE := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wmE, sig_wm0E := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm0E, sig_wm1E := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm1E, sig_HYE := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_HYE, sig_wyE := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wyE } Dm h Λ ks
  d_hG : Λ.G = sr2lnklG ent
  d_hnP1 : 1 ≤ nP
  d_htG : 1 ≤ t * sr2lnklG ent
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
  i_hw8 : w8 = sr2lnkrtTuAsASMT5w (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup xq
  i_ha1def : a1q = fun q => sr2lnkrtTuJiPv π (xq q).2.1.val
  i_hvB : sr2lnkrtTuAsASMVofOK pl.lab h.nT vofB
  i_hrB : sr2lnkrtTuAsASMRclOK pl.lab h.nT Zb rclB
  i_hAr : ∀ s ∈ sr2lnkrtTuTLSlots h pl, B0 + sr2lnkrtTuLayK ≤ s.1 ∧ s.1 + s.2 ≤ E
  i_hDWEsp : h.DWE ≤ lim.space
  r5_hmV : (pl.itm.VOF, pl.itm.nV, pl.itm.vofv) ∈ done0
  r5_hmR : (pl.itm.RCL, pl.itm.nR, pl.itm.rclv) ∈ done0
  r5_hmP : pl.itm.PH = pl.ph.A
  r5_hrclLt : ∀ τ < h.nT, ∀ ρ < pl.lab.cR τ, ∀ g < pl.lab.nLab τ, (pl.lab.vOf τ ρ g).isSome → pl.lab.rcl τ ρ g < F.nCls
  r4_hlow : ∀ t' ∈ done0, B0 + sr2lnkrtTuLayK ≤ t'.1
  r4_hHv : ∀ s, 3 ≤ s → s < sr2lnkrtTuLayK → sr2lnkrtTuHvf h 0 0 0 s ≤ lim.space + 4000 * Zb
  CA : Sr2lnkrtTuAsASMRPGCAt lim.space PB D B0 E μ0 h Λ ks dg Dm
  r4_hnIdef : h.nI = sr2lnktNI Z t
  r4_hbv : ∀ q < pl.nE, pl.lab.eg (pl.xq q) ≤ pl.Bd ∧ (pl.F.cls ((pl.xq q).1, pl.π (pl.xq q).2.1)).val ≤ pl.Bd ∧ pl.lab.erow (pl.xq q) ≤ pl.Bd ∧ pl.lab.ename (pl.xq q) ≤ pl.Bd ∧ pl.a1q q ≤ pl.Bd ∧ h.DWE + q * h.nW ≤ lim.space ∧ pl.lab.cR (pl.lab.etup (pl.xq q)) ≤ pl.Bd ∧ pl.lab.cJ (pl.lab.etup (pl.xq q)) ≤ pl.Bd ∧ numR ≤ pl.Bd ∧ pl.nP ≤ pl.Bd ∧ numJ ≤ pl.Bd ∧ nPv ≤ pl.Bd ∧ h.nW ≤ pl.Bd
  r4_hnB : 16 * (8 * pl.nE + 10) ≤ pl.Bd
  r4_hpOutZ : pOut ≤ Zb
  x4_hsub : ∀ t' ∈ sr2lnkrtTuAsNU1Tabs h pl, t' ∈ done0
  x4_hE : sr2lnkrtTuAsPL1S0 B0 z done0 + sr2lnkrtTuAsTP2Total h (sr2lnkrtTuAsASMT4Pl0 Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB) + 1 ≤ E
  x4_hd : d + 3 < lim.depth
  x4_hnPvInv : nPv ≤ z.nInv
  hnGb : pl.sig.nG ≤ SZnGb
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
  {D : Sr2lnkrtTuAsASMDesign} {Ne' : ℕ}

theorem rt_ag {μ1 : ℕ → ℤ} (hm : I.RPGMfr μ' μ1) : ∀ a < I.PB, μ1 a = I.mem μ' a := by
  intro a ha
  have hS : I.PB ≤ I.scr := Nat.le_add_right _ _
  have hPh : I.RPGPh = I.PB + I.RPGBnd := rfl
  exact hm.1 a (.inl (ha.trans_le hS)) (fun h => by have := h.1; omega)


def rtCsr (I : Sr2lnkrtTuAsASMCase A) (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1) :
    SrListCsr I.inst μ1 :=
  sr2lnkrtTuAsASMLM_csr_transport (B.csr1 H) (TUP := I.TUP) (EDG := I.EDG) H.pre.room.below B.hTE
    (fun a ha => rt_ag hm a (by have := B.hTE; have := B.i_hEDGPB; omega))

theorem bldRT_C (H : I.Ok) (S0 : BldBStart I r μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData)
    (hΛ : Dt.Λ = sr2lnkrtTuAsASMΛt L)
    (hksT : ∀ g < L.nb, (Dt.ks g : ℤ) = (sr2lnkraPar L nc η 0 [] I.N I.es).getD (sr2lnkrmM L.nb + 32 + g) 0)
    (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1) {h : Sr2lnkrtTuHv} (hP : h.P = I.RPGPh)
    (CA : Sr2lnkrtTuAsASMRPGCAt I.lim.space I.PB I.RPGBnd I.B0 I.liveEnd μ1 h Dt.Λ Dt.ks Dt.dg Dt.Dm) :
    Sr2lnkrtTuCtx Dt.Λ I.lim.word I.lim.space I.PB I.RPGBnd I.B0 I.liveEnd μ1 h Dt.ks Dt.dg Dt.Dm := by
  have hnp := sr2lnkrtTuAsASMCpy_kOff_G L.nb
  have hPh : I.RPGPh = I.PB + I.RPGBnd := rfl
  have hks : ∀ g < Dt.Λ.G, μ1 (h.P + (Dt.Λ.kOff + g)) = Dt.ks g := by
    intro g hg
    rw [hΛ] at hg ⊢
    change g < L.nb at hg
    have hj : sr2lnkrmM L.nb + 32 + g < sr2lnkrmNp L.nb 0 := by omega
    rw [hP]
    have e1 := hm.2 (sr2lnkrmM L.nb + 32 + g) hj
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
  have hEPB : I.liveEnd ≤ I.PB := I.liveEnd_le
  have hBE : I.B0 ≤ I.liveEnd := by have := sr2lnkrtTuAsF_lay_le I.B0 (I.shape nE); have := S0.hEge; omega
  have hR : Sr2lnkrtTuFmR Dt.Λ I.lim.word I.lim.space I.PB I.RPGBnd μ1 h.P h.Kc Dt.ks := by
    refine ⟨hks, ?_, ?_, CA.Kc0, CA.ksle, hSW⟩
    · rw [hP, hΛ]; exact hkS.1
    · rw [hP, hPh]
  refine ⟨hR, CA.F, CA.hnB, Or.inl (by rw [hP, hPh]; omega), CA.extF, ?_, ?_, ?_, hBE, hEPB⟩
  · rw [hΛ]; rfl
  · rw [hΛ]; rfl
  · rw [hΛ]; rfl


theorem bldRT_hsp (H : I.Ok) : I.PB + I.RPGBnd ≤ I.lim.space :=
  le_trans (Nat.le_add_right _ _) (bldRPG_top H)

theorem rt_pl_eq (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Dt : Sr2lnkrtTuAsASMBldBData) (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1) :
    bldRPpl B H U Dt = sr2lnkrtTuAsNU5Pl I.split I.steps (I.split.fp I.steps I.φ) I.inst (I.fam.pv I.π) (I.fam.frame I.φ)
      Dt.cfg (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) (I.shape nE) (I.rtCsr B H μ1 hm) I.ξ I.B0 0 (L.np - 1) I.nP U.lst U.qf
      I.bldBoff I.bldBpj (I.bldBER nE U.xq) U.xq Dt.a1q (I.fullQ nE).phA Dt.vofB Dt.rclB
      (sr2lnkrtTuAsPL1S0 I.B0 (I.shape nE) Dt.done0) := by
  apply Eq.symm
  apply sr2lnkrtTuAsASMBldRT_NU5Pl_congr
  all_goals try rfl
  intro p hp
  apply rt_ag hm
  have hp' := (B.i_Room H).lrange p hp
  have := B.hTE; have := B.i_hEDGPB
  have hb := (B.i_Room H).below ((B.csr1 H).L_VAL + p) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Nat.le_add_right _ _, by omega⟩)))))
  omega

theorem bldRT_geo (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Dt : Sr2lnkrtTuAsASMBldBData) (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1) :
    Sr2lnkrtTuAsASMTLBGeo I.split I.steps (I.split.fp I.steps I.φ) I.inst (I.fam.pv I.π) (I.fam.frame I.φ) Dt.cfg
      (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) (I.shape nE) (I.rtCsr B H μ1 hm) I.ξ I.B0 0 (L.np - 1) I.nP U.lst U.qf
      I.bldBoff I.bldBpj (I.bldBER nE U.xq) U.xq Dt.a1q (I.fullQ nE).phA Dt.vofB Dt.rclB (I.PB + I.RPGBnd) Dt.done0
      (bldRPpl B H U Dt) I.EDG I.POOL where
  hpl := rt_pl_eq B H U Dt μ1 hm
  hznT := rfl
  hnIz := le_rfl
  hDWE := rfl
  hnW := rfl
  hhP := rfl
  hEDGE := rfl
  hPOOL := rfl
  hzE := U.hlen.symm
  hERdef := rfl
  hoffdef := fun τ => rfl
  hpjdef := fun τ => rfl

theorem bldRT_room (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1) :
    Sr2Room (I.rtCsr B H μ1 hm) I.lim I.TUP := by
  have R := B.i_Room H
  refine ⟨fun a ha => R.below a ha, R.sentinel, ?_⟩
  intro p hp
  have hp' : p < (B.csr1 H).lOff (I.numR * I.numJ) := hp
  have hb := R.below ((B.csr1 H).L_VAL + p) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Nat.le_add_right _ _, by omega⟩)))))
  have := R.lrange p hp'
  have h1 := rt_ag hm ((B.csr1 H).L_VAL + p) (by have := B.hTE; have := B.i_hEDGPB; omega)
  change 0 ≤ μ1 ((B.csr1 H).L_VAL + p) ∧ μ1 ((B.csr1 H).L_VAL + p) < 2 ^ I.w
  rw [h1]; exact this

theorem bldRT_hPH (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1) :
    Sr2lcPhasesAt μ1 I.PH (I.fam.frame I.φ).nCls I.ξ := by
  intro c hc
  rw [rt_ag hm _ (by have := H.hpb; have := B.hTE; have := B.i_hEDGPB; omega)]
  exact B.i_hPH H c hc

theorem bldRT_hPool (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1) :
    ∀ j : Fin I.numJ, μ1 (I.POOL + j.val) = ((I.π j).val : ℤ) := by
  intro j
  rw [rt_ag hm _ (by have := H.pre.pool_below; have := j.isLt; have := B.hTE; have := B.i_hEDGPB; omega)]
  exact B.i_hPoolIn H j

theorem bldRT_loc (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1) :
    Sr2lcEdgesLoc μ1 I.EDG CLS L.nb U.fin I.inst (I.fam.pv I.π) (I.fam.frame I.φ) I.label.etup
      ((I.fam.tups I.φ sr2lcξ0).map fun c => (c.pop, c.sig)) := by
  intro μ'' h2
  refine U.i_Loc μ'' (fun a ha1 ha2 => (h2 a ha1 ha2).trans (rt_ag hm a (ha2.trans_le U.i_hEND)))

theorem bldRT_lst (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (hpos : 0 < nE)
    (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1) :
    Sr2lnkrtTuAsASMT5Lst μ1 I.EDG I.inst (I.fam.pv I.π) (I.fam.frame I.φ) I.label.etup U.lst := by
  have hc := sr2lnkrtTuAsASMT5_cell_lt U.i_Loc U.i_hLst
  have hlt : ∀ a, I.EDG ≤ a → a < U.fin → μ1 a = I.mem μ' a := fun a _ h2 => rt_ag hm a (h2.trans_le U.i_hEND)
  have hE : I.EDG < U.fin := by have := hc 0 (by rw [U.hlen]; exact hpos); omega
  obtain ⟨a, b, c, d⟩ := U.i_hLst
  refine ⟨a, b, by rw [hlt _ le_rfl hE]; exact c, fun q hq => ?_⟩
  have h4 := hc q hq
  obtain ⟨d0, d1, d2, d3, d4⟩ := d q hq
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hlt _ (by omega) (by omega)]; exact d0
  · rw [hlt _ (by omega) (by omega)]; exact d1
  · rw [hlt _ (by omega) (by omega)]; exact d2
  · rw [hlt _ (by omega) (by omega)]; exact d3
  · rw [hlt _ (by omega) (by omega)]; exact d4

/-- The residual at the single choice of data. -/
abbrev BldRTAtI (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Dt : Sr2lnkrtTuAsASMBldBData) (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1) : Type :=
  Sr2lnkrtTuAsASMBldRTAt I.split I.steps (I.split.fp I.steps I.φ) I.inst (I.fam.pv I.π) (I.fam.frame I.φ) Dt.cfg
    (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) (I.shape nE) (I.rtCsr B H μ1 hm) I.ξ I.B0 0 (L.np - 1) I.nP U.lst U.qf
    I.bldBoff I.bldBpj (I.bldBER nE U.xq) U.xq Dt.a1q (I.fullQ nE).phA Dt.vofB Dt.rclB I.lim I.P I.dp I.PB I.RPGBnd I.liveEnd I.Ztail
    Dt.done0 Dt.Λ Dt.ks Dt.dg Dt.Dm (sr2lnkrtTuAsWP1pS I.hT) (sr2lnkrtTuAsWP1pG I.hT) (bldRPpl B H U Dt) Dt.w8
    (bldMJ_sg L nc om I.lim.space I.Zfront) (I.hT) (I.PH) (sr2lnkreWm L nc) (sr2lnkrtTuAsQTDbT (Sr2lnkrtTuAsBldA.sg L nc om).sig_WnT (I.geo.nktNPos I.steps) (sr2lnkreWm L nc)) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreDn18WnC L nc) (I.geo.phis) (I.TUP) (I.PH) (I.POOL) (I.EDG) (CLS) (L.nb) (U.fin) ((I.fam.tups I.φ sr2lcξ0).map fun c => (c.pop, c.sig)) (A.body I.nl I.hb (sr2lnkrmNp L.nb 0)) (QE.body η I.nl (I.hb + 1) (sr2lnkrmNp L.nb 0)) (sr2lnkrtTuAsTDPDivBody (I.nl + 1) (I.nl + 2) I.nl) (sr2lnkrexBody 3 2 (I.nl + 1) (I.nl + 2) I.nl (sr2lnkrtTuAsWP3E L nc)) (QE.H η I.nl (I.hb + 1) (sr2lnkrmNp L.nb 0)) (A.sp I.nl) (I.nl) (I.i) (I.hb) (I.cn) (nE) (I.split.nBlk I.steps) (I.split.nTag I.steps / I.split.nFam I.steps) (I.split.nFam I.steps) (I.numJ) (I.nP) (I.PA) (I.split.nTag I.steps) (fun idx => sr2lnkrtTuAsTQwe I.split I.steps (I.split.fp I.steps I.φ) (I.fam.pv I.π) U.lst (idx / (3 * I.split.nBlk I.steps)) (idx % (3 * I.split.nBlk I.steps))) (I.N) (sr2lnkraE S L η I.N I.es) (sr2lnkraE S L η I.N I.es - (S.st (I.es.map (srExchRate I.N))).A - η) (24 * (sr2lnkrtTuAsSZM L nc η : ℝ)^6) (24 * (sr2lnkrtTuAsSZHM L nc η : ℝ)^6) (24 * (sr2lnkrtTuAsSZIM L nc η : ℝ)^7) (sr2lnkrtTuFiIB I.label I.label.nT) (sr2lnkrtTuFeRB I.label I.label.nT) (sr2lnkrtTuFeSB I.label I.label.nT) (nE) (I.geo.nktNPos I.steps) (L.nb) (sr2lnkrtTuFiIB I.label I.label.nT) (I.inst.capA) (sr2lnkrtTuFiIB I.label I.label.nT)


end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDRT d: the primed `TL'` / `BE'` over the post-copy memory, ONE residual `BldRTFin`, TABLE, and the integration STATEMENT table

## Statement
`bldRT_TL' : ∀ μ1, I.RPGMfr μ' μ1 → TP15Tail I.lim I.P I.dp (I.bldRPh ..) (I.shape nE) I.PB I.RPGBnd I.B0 I.liveEnd I.Ztail μ1 Dt.done0 Dt.Λ Dt.ks Dt.dg Dt.Dm (bldRPpl B H U Dt) pS pG`
`bldRT_BE' : ∀ μ1, I.RPGMfr μ' μ1 → WP7bBackEnd I.lim I.P I.dp μ1 .. (bldRPpl ..) Dt.done0 .. Dt.Tfin (fun σ => I.post (σ.loc 0) σ.mem)`
(the old `BldRPFRes.TL/BE` are the same statements at the single memory `I.mem μ'`, which is FALSE at the Ph header: `Ctx.R.hks` needs the params at `Ph`).
`hlim : lim.space = PB + D` is NOT used (false: `lim.space = PB + I.D`); `hsp : PB + D ≤ lim.space`, `hW/hBW` at `lim.space`.
Why `∀ μ1`: the post-copy memory is only known up to `RPGMfr`. The tail/back end read only cells `< PB` of `μ1` as original data (`rt_ag : μ1 a = I.mem μ' a` for `a < PB`), so
csr, Room, Phases, Pool, EdgesLoc, T5Lst and `lr` all transport (`rtCsr`, `bldRT_room/hPH/hPool/loc/lst`, `rt_hlr`). The copy cells `[Ph, Ph+np)` are used only through
`C : Ctx` (`bldRT_C`, from the `RPGCAt` atoms). `bldRPpl` (built from `B.csr1 H` at `I.mem μ'`) equals the `NU5Pl` of the transported csr (`rt_pl_eq`).

## TABLE of `BldRTFin` (every field; R = residual atom)
| field | status | producer / supplier |
|---|---|---|
| `hdn` | R (as before) | `done0` end bound: `Dt` choice (`BldBData.done0`, `ChACTab` of the layout) |
| `hpos : 0 < nE` | R | `Tight` positivity (Positive path; the empty branch does not reach TL) |
| `hΛ : Dt.Λ = Λt L` | R (pin of `Dt`) | choose `Dt.Λ := Λt L` |
| `hksT` | R (pin of `Dt`) | choose `Dt.ks g := par[nM+32+g]`; true by `sr2lnkraPar` |
| `hBud : Dt.Bud = I.PB` | R (pin of `Dt`) | choose `Dt.Bud := I.PB` |
| `RA` (`BldRTAt`, per `μ1`) | R, see sub-table | |
| `EA` (`BldEInAt` at primed data, per `μ1`) | R | the 19 backend atoms `hat hd4 hS hsp hkb hB PW hOK hXall hXdep DI hpjMono hpjS hpjE hoj hcj hjof hmOW hnOW howT` (WP7c word facts, back-end placement, `Tend ≤ PB`); same statements as `BldEInAtC` with `bldRPpl`, Ph header |
| `hTfin` | R (pin of `Dt.Tfin`) | `Dt.Tfin := TDPCost .. + (|Js|+2+WP7Tbe ..)` at the primed data (`le_rfl`; same pin as `BldEPin.Tfin`) |

Derived INSIDE `bldRT_ein` (no longer atoms): `hRp` (`Loaded.hRp`), `hlr` (`rt_hlr`), `hμlow` (`rt_ag`), `hB0PB`, `hEDG`, `hRECE`, `hE`, `hB0`, `hzlab`, `hzT`.
Derived INSIDE `BldRT_rec` (no longer atoms, vs `BldDRes`): `geo` (incl. `hpl` via `rt_pl_eq`), `hsp`, `pb_hWb`, `pb_hBW` (`Ok.tail_word`, `H.hlim`), `C.R.hks/hlow/..` via `bldRT_C` + `CA`,
`i_Room i_hPH i_hPoolIn i_Loc i_hLst`, plus all that `BldDb` already produced (`SZ`, `a_`, `d_hKc`, ...).

### sub-table: fields of `BldRTAt` (the fields of `BldDRes` with `r4_ctx*` (7) replaced by `CA` (5 atoms))
All fields are still RESIDUAL (NOT further shrunk in this delivery); suppliers:
* `d_Wb d_Wd d_G d_hNW d_sig_NT/NP/NE d_hvT d_hvP d_hvE`: `ASMT2Hyp` / `ASMT2_HT_sig` at the Ph header; same facts as `BldDRes`, the header enters only via `h` (word/space bounds are P-free).
* `d_hks d_hcfg d_hG`: pins of `Dt` (`ks = Γ.ks`, `cfg = NU11_cfg ..`, `Λ.G = G ent`); true by choice of `Dt`.
* `i_hw8 i_ha1def i_hvB i_hrB`: pins of `Dt` (canonical `w8 a1q vofB rclB`).
* `m_* r5_* i_hw2Z i_hnW i_hnCls i_hAr i_hDWEsp r4_h* r4_hpOutZ x4_* hnGb p_* o_O CA`: as in the `BldDa` TABLE (T4/T5/T6/P rows). `x4_hE`, `r4_hlow`, `r4_hHv` are `ASMT4_hTot/hlow/hHv` and `hnGb`
  is a `Tight` bound, but they were NOT derived here (they need `done0 = Lc.map ChACTab` and the `Tight.placement` pins, which are not hypotheses of this file). `p_hDall` converts via `bldRPG_staticDepth`.
No field of `BldRTAt` was found false at the primed data; `CA` is the same `RPGCAt` as `bldRPG_C`.
-/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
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

theorem rt_hlr (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1) :
    Sr2lkrtLR (I.rtCsr B H μ1 hm) := by
  intro p hp
  have hp' : p < (B.csr1 H).lOff (I.numR * I.numJ) := hp
  have hl := B.hlr H p hp'
  have hb := (B.i_Room H).below ((B.csr1 H).L_VAL + p) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Nat.le_add_right _ _, by omega⟩)))))
  have h1 := rt_ag hm ((B.csr1 H).L_VAL + p) (by have := B.hTE; have := B.i_hEDGPB; omega)
  change 0 ≤ μ1 ((B.csr1 H).L_VAL + p) ∧ μ1 ((B.csr1 H).L_VAL + p) < 2 ^ I.w
  rw [h1]; exact hl


/-- The `TL` type of the primed record at the post-copy memory `μ1`. -/
abbrev RTTLTy (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData) (μ1 : ℕ → ℤ) : Prop :=
  Sr2lnkrtTuAsTP15Tail I.lim I.P I.dp (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) (I.shape nE) I.PB I.RPGBnd I.B0 I.liveEnd I.Ztail
    μ1 Dt.done0 Dt.Λ Dt.ks Dt.dg Dt.Dm (bldRPpl B H U Dt) (sr2lnkrtTuAsWP1pS I.hT) (sr2lnkrtTuAsWP1pG I.hT)

/-- The `BE` type of the primed record at the post-copy memory `μ1`. -/
abbrev RTBETy (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData) (μ1 : ℕ → ℤ) : Prop :=
  Sr2lnkrtTuAsWP7bBackEnd I.lim I.P I.dp μ1 (sr2lnkrtTuAsWP1c m) sr2lnkrtTuAsWP1jFR sr2lnkrtTuAsWP1jPOOL (sr2lnkrtTuAsWP1jPB m)
    (sr2lnkrtTuAsWP1K m) I.PB I.RPGBnd I.B0 I.liveEnd 4 I.EDG I.TUP I.numI I.w (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) (I.shape nE)
    (bldRPpl B H U Dt) Dt.done0
    (sr2lnkrtTuAsTP6Fin (sr2lnkrtTuAsWP7Fl (sr2lnkrtTuAsWP1c m) (sr2lnkrtTuAsWP1K m + 528) 4) (I.hT + 78 + I.tsz) (sr2lnkrtTuAsWP7Js (sr2lnkrtTuAsWP1K m + 528)))
    Dt.Tfin (fun σ => I.post (σ.loc 0) σ.mem)

/-- The residual backend atoms (`BldEInAt`) at the primed data (Ph header, `bldRPpl`, transported csr). -/
abbrev RTEInAt (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData) (μ1 : ℕ → ℤ)
    (hm : I.RPGMfr μ' μ1) : Prop :=
  Sr2lnkrtTuAsBldEInAt I.lim I.P I.dp (I.rtCsr B H μ1 hm) I.ξ (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE)))
    (I.shape nE) I.B0 I.PB I.RPGBnd I.liveEnd I.EDG I.TUP I.EDG (sr2lnkrtTuAsWP1c m) (sr2lnkrtTuAsWP1K m + 528) (I.hT + 78 + I.tsz)
    Dt.Bud (bldRPpl B H U Dt) Dt.done0 μ1 (I.mem μ') I.bldBoff I.bldBpj Dt.cj Dt.rclv Dt.vofv Dt.inv0 Dt.jofv I.post

/-- The backend time pin: `Tfin` bounds the `WP7` back-end cost at the primed data. -/
abbrev RTTfin (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData) (μ1 : ℕ → ℤ)
    (hm : I.RPGMfr μ' μ1) : Prop :=
  sr2lnkrtTuAsTDPCost (sr2lnkrtTuAsWP7Fl (sr2lnkrtTuAsWP1c m) (sr2lnkrtTuAsWP1K m + 528) 4) +
    ((sr2lnkrtTuAsWP7Js (sr2lnkrtTuAsWP1K m + 528)).length + 2 +
      sr2lnkrtTuAsWP7Tbe (I.rtCsr B H μ1 hm) (bldRPpl B H U Dt).π (bldRPpl B H U Dt).F (Sr2lcRd.ofCsr (I.rtCsr B H μ1 hm)) I.ξ
        (sr2lnkrtTuAsWP7cPsi I.ξ (bldRPpl B H U Dt).F.nCls) (bldRPpl B H U Dt).lab
        (sr2lnkrtTuFiIB (bldRPpl B H U Dt).lab (bldRPpl B H U Dt).lab.nT) (sr2lnkrtTuFeRB (bldRPpl B H U Dt).lab (bldRPpl B H U Dt).lab.nT)
        (bldRPpl B H U Dt).nE (sr2lnkrtTuFeSB (bldRPpl B H U Dt).lab (bldRPpl B H U Dt).lab.nT)
        (sr2lnkrtTuFiIt (bldRPpl B H U Dt).lab (bldRPpl B H U Dt).sh (bldRPpl B H U Dt).lab.nT)
        (sr2lnkrtTuFeEnt (bldRPpl B H U Dt).lab (sr2lnkrtTuAsWP7eXs (bldRPpl B H U Dt)) (bldRPpl B H U Dt).nE
          (bldRPpl B H U Dt).R0 (bldRPpl B H U Dt).nLm (bldRPpl B H U Dt).cZ)) ≤ Dt.Tfin

/-- **THE ONE RESIDUAL of TL'/BE'.** See the TABLE in the file docstring. -/
structure BldRTFin (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData) : Type where
  hdn : ∀ t ∈ Dt.done0, t.1 + t.2.1 ≤ sr2lnkrtTuChAE I.B0 (I.shape nE)
  hpos : 0 < nE
  hΛ : Dt.Λ = sr2lnkrtTuAsASMΛt L
  hksT : ∀ g < L.nb, (Dt.ks g : ℤ) = (sr2lnkraPar L nc η 0 [] I.N I.es).getD (sr2lnkrmM L.nb + 32 + g) 0
  hBud : Dt.Bud = I.PB
  RA : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), BldRTAtI B H U Dt μ1 hm
  EA : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), RTEInAt B H U Dt μ1 hm
  hTfin : ∀ (μ1 : ℕ → ℤ) (hm : I.RPGMfr μ' μ1), RTTfin B H U Dt μ1 hm




end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDRI g: the ONE final residual `BldRIRes` and `bldRIF_sy` (`ModSr2LayNestedKindRamTuAsASMBldRIg`)

Agent BLDRI, 2026-12-24. New names only. Chain: `bldRIF_sy` = copy of `BldRPFc.bldRPF_sy` over `CpyEZResI`/`RPFRes2I`, with
`O := bldRO_O S0 R.RO` (class-form `BldROOutTy`), `TL/BE := bldRT_TL'/bldRT_BE' .. R.fin` (`∀ μ1, RPGMfr μ' μ1 →`),
`hpar := H.parBound hη` (BldRBc, DERIVED, no longer a field), `hdn := bldRO_hdn R.RO` (DERIVED).

## TABLE of `BldRIRes` (R = residual atom; every field with producer/owner)
| field | status | producer / owner |
|---|---|---|
| `RO : BldRORes` | R (sub-record) | BldROb: `hex`; `R0` = output of `bldRPG_R0'` (BldRPGRes/`BldRPKRes`/`BldRKRes`, `hΛ hksT hQ hNe Des GDes`); `R1` = output of `bldRPH_R1b` (`BldRPHRes`; the `BldRPHResM` saved-tables variant (BldRMf/RMg `B6M`) has NO Case-level residual yet, so ROb's `B6` is what is integrated); `hd0`, `ys hdIB` (choices of `Dt.done0/doneIB`), `IB` (`BldIIb`), `hTib`. It yields `O` (`bldRO_O`) and `hdn` (`bldRO_hdn`) |
| `hpos : 0 < nE` | R | Tight positivity (BldRTFin; empty branch does not reach TL) |
| `hΛ hksT hBud` | R (pins of `Dt`) | choose `Dt.Λ := Λt L`, `Dt.ks g := par[nM+32+g]`, `Dt.Bud := I.PB` (BldRTFin) |
| `RA : ∀ μ1 hm, BldRTAtI` | R | BldRTd sub-table (`d_*`, `i_*`, `m_*`, `r5_*`, `x4_*`, `p_*`, `o_O`, `CA`; ASMT2Hyp/ASMT4/Tight/RPGCAt suppliers) |
| `EA : ∀ μ1 hm, RTEInAt` | R | BldRTd: the 19 backend atoms of `BldEInAt` (WP7c word facts, back-end placement) |
| `hTfin : ∀ μ1 hm, RTTfin` | R (pin of `Dt.Tfin`) | `Dt.Tfin := TDPCost .. + (|Js|+2+WP7Tbe ..)` at the primed data (`le_rfl`) |
| `hcfgHb : Dt.cfg.hb = I.hT` | R (pin of `Dt`) | choice of `Dt.cfg` (formerly derived from `TLR.p_hhb`) |
| `BC`, `hY1` | R | BldEc `bldE_BC`/`bldE_hY1` at the PRIMED header (`BldEPin` / `BldEHypC` are stated at the unprimed `bldBh`, so they are not directly reusable) |
| `TM` | R | `Guard_time_j` at the primed header: statement is `bldE_TM_cpy`'s (BLDRC) with `JsFr/JsB` at `Ph`, `bldRPh`, `bldRPpl`, copy time `CpyT K0 np` (= `CpyC L nc om η` by defeq); `Dt.cP` must be `⌈A.Ce⌉₊ + 21 + CpyC L nc om η` |
| `habs` | R | `bldE_habs` (BldEc; statement unchanged) |
NOT fields any more: `hpar` (`Ok.parBound`), `hdn`, `O`, `TL`, `BE`.
NOT included: `ha` (label-table placement `later (ChAE B0 z) liveEnd (labels g nl)` of BLDRW's `BldRWRes`): it is a hypothesis of the saved-tables B6M chain only, which
has no Case-level record yet; when `BldRORes` is restated at B6M, add `ha` there (BldRWa TABLE).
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

abbrev BldRPF2I (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type :=
  Sr2lnkrtTuAsASMRPFRes2I I.lim I.P I.dp I.μ I.args I.post (A.T 0 I.N I.es) I.i I.Ywide (sr2lnkreDn18WnC L nc) (I.loc r) (I.mem μ') (sr2lnkrtTuAsWP1c m) (sr2lnkrmM L.nb) I.PB I.numJ I.nP (L.np - 1) I.scr I.steps I.geo.Kc (I.split.nTag I.steps) (I.split.nFam I.steps) (I.split.nBlk I.steps) I.PA (I.geo.PV I.steps) (sr2lnkrtTuAsWP1pdiv I.hT I.tsz) (sr2lnkrtTuAsWP1ppv I.hT I.tsz) (I.nl + 1) (I.nl + 2) I.nl sr2lnkrtTuAsWP3Dpv I.pvTime (sr2lnkrtTuAsWP3E L nc) I.EDG nE CLS nT I.TUP I.N I.B0 (I.shape nE) (I.hT + 61) (Sr2lnkrtTuAsPrefill.entry I.hT I.tsz) (sr2lnkrtTuAsWP1pIB I.hT) Dt.Tfr Dt.Tb Dt.Tib (I.rpfMfr μ') (I.rpfMb nE U Dt μ') (I.rpfMt nE Dt μ') (I.roMu nE Dt μ') (I.fullQ nE) (I.fullU nE).FiIB (I.fullU nE) I.PB I.RPGBnd I.liveEnd Dt.done0 I.numR I.numJ I.fam.nPv sr2lnkrtTuAsWP1jFR sr2lnkrtTuAsWP1jPOOL (sr2lnkrtTuAsWP1jPB m) (sr2lnkrtTuAsWP1K m) I.FR I.POOL (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) (bldRPpl B H U Dt) (sr2lnkrtTuAsWP1K2 m) (sr2lnkrtTuAsWP1K3 m) I.hT Dt.Q0d U.qf I.Ztail Dt.Λ Dt.ks Dt.dg Dt.Dm (sr2lnkrtTuAsWP1pS I.hT) (sr2lnkrtTuAsWP1pG I.hT) (sr2lnkrtTuAsTP6Fin (sr2lnkrtTuAsWP7Fl (sr2lnkrtTuAsWP1c m) (sr2lnkrtTuAsWP1K m + 528) 4) (I.hT + 78 + I.tsz) (sr2lnkrtTuAsWP7Js (sr2lnkrtTuAsWP1K m + 528))) (I.Tld + 5) Dt.Tfin Dt.cP Dt.cF Dt.Zc Dt.Y1 Dt.Q0 Dt.nU Dt.mE Dt.nSE Dt.nE2 Dt.mL Dt.nSL Dt.nI Dt.nT2 Dt.cR Dt.cJ I.hb m (sr2lnkrmNp L.nb 0) (sr2lnkrtTuAsASMEdC QE.c0 η) (sr2lnkrtTuAsASMEdD L nc om QE.d0 η) (sr2lnkrtTuAsWP1sb m) I.EDG I.numI I.w Dt.doneIB (sr2lnkrtTuAsWP1Lp1 I.hT) (sr2lnkrtTuAsWP1Lp2 I.hT) (sr2lnkrtTuAsWP1J1 (sr2lnkrtTuAsWP1c m) sr2lnkrtTuAsWP1jFR sr2lnkrtTuAsWP1jPOOL (sr2lnkrtTuAsWP1jPB m) (sr2lnkrtTuAsWP1K m) (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) (bldRPpl B H U Dt)) I.RPGPh (sr2lnkrtTuAsASMRPPSh I.hT I.tsz) (sr2lnkrtTuAsASMCpyJX m) (sr2lnkrtTuAsASMCpyJD m) (sr2lnkrtTuAsASMCpyJN m) (sr2lnkrtTuAsASMCpyJB m) (2 ^ (sr2lnkrtTuAsWP4eS L nc η + 6)) (sr2lnkrtTuAsASMWideK L nc om η) I.ps S L hk hL nc om η I.es I.label I.cn I.numR I.csr.T_TAB I.csr.E_OFF I.csr.E_I I.csr.E_D I.csr.L_OFF I.csr.L_VAL I.PH (I.csr.eOff I.numR) (I.csr.lOff (I.numR * I.numJ)) L.nb I.numI

/-- **THE ONE RESIDUAL** of the integrated run. See the TABLE in the file docstring. -/
structure BldRIRes (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type where
  RO : BldRORes B H U Tl Dt hnc hη
  hpos : 0 < nE
  hΛ : Dt.Λ = sr2lnkrtTuAsASMΛt L
  hksT : ∀ g < L.nb, (Dt.ks g : ℤ) = (sr2lnkraPar L nc η 0 [] I.N I.es).getD (sr2lnkrmM L.nb + 32 + g) 0
  hBud : Dt.Bud = I.PB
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

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# BLDRE a: primed `BC hY1 TM habs` for `BldRIRes` (`ModSr2LayNestedKindRamTuAsASMBldREa`)

Agent BLDRE. Copy of `BldEc` at the primed header: `I.bldBh -> I.bldRPh`, `bldBpl -> bldRPpl`, `JsFr/JsB` at `I.RPGPh` (their length is `P`-free by `ASMG_JsFr_eq/JsB_eq`),
`TMT/eTfr` keep `PB = I.PB`. `BldESz` (header-free) is reused from BldEc.

## TABLE of `BldREAt` (the ONE residual; fields `hz`, `P`, `a`)
| item | status | producer / what is pinned |
|---|---|---|
| `hz : BldESz A I` | R (derived by `bldE_sz_plan` when `A = Dd.plan ..`) | `Tpv Lfr Lb Lib` of the design sizes |
| `P : BldREPin` (17 Dt pins) | R (pins of `Dt`, all by choice/definition at the producer) | `Dt.cP = ceil A.Ce + 21 + CpyC L nc om eta` (= `ceil Ce + 21 + CpyT WideK np`, defeq), `Dt.cF = 125`, `Dt.Zc = TP5Zc (WP4bC L nc eta) N (sraE ..)`, `Dt.Y1 = TP5Y N`, `Dt.Q0 = WP6Q0 (A.Ysz N es)`, `Dt.nU = FiIB label label.nT`, `Dt.nSE = FeRB ..`, `Dt.nSL = FeSB ..`, `Dt.nE2 = (bldRPpl ..).nE`, `Dt.mE = |ElList ..|`, `Dt.mL = |LlList ..|` (at `bldRPpl`), `Dt.nI = numI`, `Dt.cR = label.cR`, `Dt.cJ = label.cJ`, `Dt.nT2 = label.nT`, `Dt.Tfin = TDPCost (WP7Fl ..) + (|WP7Js| + 2 + WP7Tbe ..)` (at `bldRPpl`; this is the `hTfin` pin of RIg). `Dt.Q0d` (D of the WP6c record) and `Dt.Λ Dt.ks Dt.Dm` are free data constrained only by `a`. |
| `a : BldREAtC` = `Sr2lnkrtTuAsBldEAt` at the primed header | R | the atoms of `BldEa` docstring (front `hb REP EDGE eTfr hnbW hnbN ht*`, chain B `FV..hlO eTb hB7 hB12 hnb hnbO hBQ`, IB `eTib`, tail `Ne hNe hnl..hZst hsg hEg..hEc`, counts `hmE hmL hb11`) with `P := I.PB`, `h := bldRPh`, `pl := bldRPpl`, `D := Dt.Q0d`; all polylog-shaped (`<= Zb`, `<= sz.*`, time sums) |
`BldEInAtC` (RTEInAt/`EA`) is NOT part of this file (separate field `EA` of `BldRIRes`).
No false field found: `cP` is exactly the stated value (`A.cT = cP + cF + 102648`, so `habs` is an equality up to `WP6_habs`).
-/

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

abbrev BldREAtC (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type :=
  Sr2lnkrtTuAsBldEAt I.N (sr2lnkrtTuAsWP4bEb L η) (sr2lnkrtTuAsWP4bCn L nc η) A.Ke (sr2lnkraE S L η I.N I.es)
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

abbrev BldREDerC (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type :=
  Sr2lnkrtTuAsBldEDer I.N (sr2lnkrtTuAsWP4bEb L η) (sr2lnkrtTuAsWP4bCn L nc η) A.Ke (sr2lnkraE S L η I.N I.es)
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

abbrev BldREHypC (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type :=
  Sr2lnkrtTuAsWP6cHyp I.N (sr2lnkrtTuAsWP4bEb L η) (sr2lnkrtTuAsWP4bCn L nc η) A.Ke (sr2lnkraE S L η I.N I.es)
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
    Dt.cF Dt.mE Dt.nE2 Dt.mL Dt.nI Dt.nT2 Dt.cR Dt.cJ


/-- The ONE pin structure: the data fields of `BldBData` that are fixed by CHOICE (all by `rfl`/definition at the consumer). -/
structure BldREPin (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Prop where
  cP : Dt.cP = ⌈A.Ce⌉₊ + 21 + sr2lnkrtTuAsASMCpyC L nc om η
  cF : Dt.cF = 125
  Zc : Dt.Zc = sr2lnkrtTuAsTP5Zc (sr2lnkrtTuAsWP4bC L nc η) I.N (sr2lnkraE S L η I.N I.es)
  Y1 : Dt.Y1 = sr2lnkrtTuAsTP5Y I.N
  Q0 : Dt.Q0 = sr2lnkrtTuAsWP6Q0 (A.Ysz I.N I.es)
  nU : Dt.nU = sr2lnkrtTuFiIB I.label I.label.nT
  nSE : Dt.nSE = sr2lnkrtTuFeRB I.label I.label.nT
  nSL : Dt.nSL = sr2lnkrtTuFeSB I.label I.label.nT
  nE2 : Dt.nE2 = (bldRPpl B H U Dt).nE
  mE : Dt.mE = (sr2lnkrtTuElList (Sr2lcRd.ofCsr (B.csr1 H))
    (sr2lnkrtTuFiIt (bldRPpl B H U Dt).lab (bldRPpl B H U Dt).sh (bldRPpl B H U Dt).lab.nT)
    (sr2lnkrtTuFiIB (bldRPpl B H U Dt).lab (bldRPpl B H U Dt).lab.nT)).length
  mL : Dt.mL = (sr2lnkrtTuLlList (B.csr1 H) (bldRPpl B H U Dt).π (bldRPpl B H U Dt).F I.ξ
    (sr2lnkrtTuAsWP7cPsi I.ξ (bldRPpl B H U Dt).F.nCls)
    (sr2lnkrtTuFeEnt (bldRPpl B H U Dt).lab (sr2lnkrtTuAsWP7eXs (bldRPpl B H U Dt)) (bldRPpl B H U Dt).nE
      (bldRPpl B H U Dt).R0 (bldRPpl B H U Dt).nLm (bldRPpl B H U Dt).cZ)).length
  nI : Dt.nI = I.numI
  cR : Dt.cR = I.label.cR
  cJ : Dt.cJ = I.label.cJ
  nT2 : Dt.nT2 = I.label.nT
  Tfin : Dt.Tfin = sr2lnkrtTuAsTDPCost (sr2lnkrtTuAsWP7Fl (sr2lnkrtTuAsWP1c m) (sr2lnkrtTuAsWP1K m + 528) 4) +
    ((sr2lnkrtTuAsWP7Js (sr2lnkrtTuAsWP1K m + 528)).length + 2 +
      sr2lnkrtTuAsWP7Tbe (B.csr1 H) (bldRPpl B H U Dt).π (bldRPpl B H U Dt).F (Sr2lcRd.ofCsr (B.csr1 H)) I.ξ
        (sr2lnkrtTuAsWP7cPsi I.ξ (bldRPpl B H U Dt).F.nCls) (bldRPpl B H U Dt).lab
        (sr2lnkrtTuFiIB (bldRPpl B H U Dt).lab (bldRPpl B H U Dt).lab.nT) (sr2lnkrtTuFeRB (bldRPpl B H U Dt).lab (bldRPpl B H U Dt).lab.nT)
        (bldRPpl B H U Dt).nE (sr2lnkrtTuFeSB (bldRPpl B H U Dt).lab (bldRPpl B H U Dt).lab.nT)
        (sr2lnkrtTuFiIt (bldRPpl B H U Dt).lab (bldRPpl B H U Dt).sh (bldRPpl B H U Dt).lab.nT)
        (sr2lnkrtTuFeEnt (bldRPpl B H U Dt).lab (sr2lnkrtTuAsWP7eXs (bldRPpl B H U Dt)) (bldRPpl B H U Dt).nE
          (bldRPpl B H U Dt).R0 (bldRPpl B H U Dt).nLm (bldRPpl B H U Dt).cZ))

theorem bldRE_Tbe_eq (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) (P : BldREPin B H U Tl Dt hnc hη) :
    sr2lnkrtTuAsWP7Tbe (B.csr1 H) (bldRPpl B H U Dt).π (bldRPpl B H U Dt).F (Sr2lcRd.ofCsr (B.csr1 H)) I.ξ
        (sr2lnkrtTuAsWP7cPsi I.ξ (bldRPpl B H U Dt).F.nCls) (bldRPpl B H U Dt).lab
        (sr2lnkrtTuFiIB (bldRPpl B H U Dt).lab (bldRPpl B H U Dt).lab.nT) (sr2lnkrtTuFeRB (bldRPpl B H U Dt).lab (bldRPpl B H U Dt).lab.nT)
        (bldRPpl B H U Dt).nE (sr2lnkrtTuFeSB (bldRPpl B H U Dt).lab (bldRPpl B H U Dt).lab.nT)
        (sr2lnkrtTuFiIt (bldRPpl B H U Dt).lab (bldRPpl B H U Dt).sh (bldRPpl B H U Dt).lab.nT)
        (sr2lnkrtTuFeEnt (bldRPpl B H U Dt).lab (sr2lnkrtTuAsWP7eXs (bldRPpl B H U Dt)) (bldRPpl B H U Dt).nE
          (bldRPpl B H U Dt).R0 (bldRPpl B H U Dt).nLm (bldRPpl B H U Dt).cZ) =
    sr2lnkrtTuBeT Dt.nU Dt.mE Dt.nSE Dt.nE2 Dt.mL Dt.nSL Dt.nI Dt.cR Dt.cJ Dt.nT2 := by
  unfold sr2lnkrtTuAsWP7Tbe
  rw [P.nU, P.mE, P.nSE, P.nE2, P.mL, P.nSL, P.nI, P.cR, P.cJ, P.nT2]
  rfl


/-- The derived part of the hypothesis structure. -/
def bldRE_der (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hA : A.Good)
    (S0 : BldBStart I r μ' CLS nE nT) (P : BldREPin B H U Tl Dt hnc hη) (hz : BldESz A I) :
    BldREDerC B H U Tl Dt hnc hη where
  hN := H.hNall.2.2.2
  hE0 := (sr2lnkrtTuAsWP4e_E_bounds hset hF hη H.pre.dom).1
  hEb := (sr2lnkrtTuAsWP4e_E_bounds hset hF hη H.pre.dom).2
  hC1 := by positivity
  hC3 := by positivity
  hC4 := by positivity
  hCn := Nat.le_ceil _
  T := by rw [P.nU, P.nSE, P.nSL]; exact S0.tight
  Ce := A.Ce
  hCe := hA.hCe
  hTed := hA.hTed I.N I.es ((le_max_right _ _).trans H.hN) H.pre.dom
  hTld := le_rfl
  hne := (hA.hload I.N I.es H.hN H.pre.dom).1
  hnp := (hA.hload I.N I.es H.hN H.pre.dom).2.1
  hpe := (hA.hload I.N I.es H.hN H.pre.dom).2.2
  hTpv := hz.Tpv
  hnTg := S0.counts.nTg_le.trans (Nat.le_mul_of_pos_left _ (by norm_num))
  hnF := S0.counts.nF_le.trans (Nat.le_mul_of_pos_left _ (by norm_num))
  hnP := S0.counts.nP_le.trans (Nat.le_mul_of_pos_left _ (by norm_num))
  hLfr := by rw [sr2lnkrtTuAsASMG_JsFr_eq]; exact hz.Lfr |> fun h => (sr2lnkrtTuAsASMG_len_Fr _ _ _ _ _).le.trans h
  hLb := by rw [sr2lnkrtTuAsASMG_JsB_eq]; exact hz.Lb |> fun h => (sr2lnkrtTuAsASMG_len_B _ _ _ _ _).le.trans h
  hLib := by rw [sr2lnkrtTuAsASMG_len_IB]; exact hz.Lib
  fl := sr2lnkrtTuAsWP7Fl (sr2lnkrtTuAsWP1c m) (sr2lnkrtTuAsWP1K m + 528) 4
  jsBe := sr2lnkrtTuAsWP7Js (sr2lnkrtTuAsWP1K m + 528)
  Tbe := sr2lnkrtTuBeT Dt.nU Dt.mE Dt.nSE Dt.nE2 Dt.mL Dt.nSL Dt.nI Dt.cR Dt.cJ Dt.nT2
  eTfin := by rw [P.Tfin, bldRE_Tbe_eq B H U Tl Dt hnc hη P]
  hfl := sr2lnkrtTuAsWP7_cost _ _ _
  hjs := (sr2lnkrtTuAsWP7_js_len _).le.trans (by norm_num)
  hcF := P.cF.symm.le
  hnT := rfl
  hzE := le_rfl
  hnE2 := by rw [P.nE2]; exact le_rfl
  hnT2 := by rw [P.nT2]; exact le_rfl
  hb9 := by rw [P.nI, P.nT2]; exact le_rfl
  hb8 := by
    rw [P.nI, P.cJ, P.nT2]
    exact le_of_eq (by simp [shape, sr2lnkrtTuAsTP17z, sr2lnkrtTuAsPSz, sr2lnkrtTuXpV])
  hb10 := by
    rw [P.cR, P.nT2]
    show ∑ τ ∈ Finset.range I.label.nT, I.label.cR τ ≤ (∑ j ∈ Finset.range I.label.nT, I.label.cR j * 1) * (I.shape nE).nI
    simp only [mul_one]
    exact Nat.le_mul_of_pos_right _ I.nI_pos
  hplE := le_rfl
  hplLm := le_rfl
  hplG := (sr2lnks_G _ _ _ _ _ _).le
  hplN := le_rfl
  hFiIB := by rw [P.nU]; exact le_rfl
  hcR := by
    show (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))).nI * ∑ i ∈ Finset.range _, I.label.cR i ≤ _
    simp [shape, sr2lnkrtTuAsTP17z, sr2lnkrtTuAsPSz, sr2lnkrtTuXpV, bldRPh, sr2lnkrtTuLayHv, Nat.mul_comm]
  hcO := by
    show 1 * ∑ i ∈ Finset.range _, I.label.cJ i ≤ _
    simp [shape, sr2lnkrtTuAsTP17z, sr2lnkrtTuAsPSz, sr2lnkrtTuXpV, bldRPh, sr2lnkrtTuLayHv]
  hnPJ := S0.counts.nP_le
  hcZ := S0.counts.inv_ok



theorem bldRE_hY1 (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) (P : BldREPin B H U Tl Dt hnc hη) : 1 ≤ Dt.Y1 := by
  rw [P.Y1]; exact sr2lnkrtTuAsWP6_hY1 _


theorem bldRE_habs (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) (P : BldREPin B H U Tl Dt hnc hη) :
    (Dt.cP + Dt.cF + 102648) * ((Dt.Zc + 1) * (Dt.Y1 * Dt.Q0)) ≤ A.T 0 I.N I.es := by
  rw [P.cP, P.cF, P.Zc, P.Y1, P.Q0]
  have h := sr2lnkrtTuAsWP6_habs (⌈A.Ce⌉₊ + 21 + sr2lnkrtTuAsASMCpyC L nc om η) 125 (sr2lnkrtTuAsTP5Zc (sr2lnkrtTuAsWP4bC L nc η) I.N (sr2lnkraE S L η I.N I.es))
    (sr2lnkrtTuAsTP5Y I.N) (sr2lnkrtTuAsWP6Q0 (A.Ysz I.N I.es))
  refine h.trans (le_of_eq ?_)
  unfold Sr2lnkrtTuAsASMPlan.T Sr2lnkrtTuAsASMPlan.Q Sr2lnkrtTuAsASMPlan.cT Sr2lnkrtTuAsASMPlan.Z
  simp only [Nat.add_zero]


/-- **THE ONE RESIDUAL** of the primed time/count fields (TABLE in `ModSr2LayNestedKindRamTuAsASMBldREb`). `hz` is `bldE_sz_plan` when `A = Dd.plan ..`. -/
structure BldREAt (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type where
  hz : BldESz A I
  P : BldREPin B H U Tl Dt hnc hη
  a : BldREAtC B H U Tl Dt hnc hη






end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDRE2 a: shrunk residual `BldRE2At` of `BldREAt.a` (`ModSr2LayNestedKindRamTuAsASMBldRE2a`)

Agent BLDRE2, 2026-12-24. Backup `/tmp/asmBLDRE2bak/`.  `bldRE2_toAtC` rebuilds the old `BldREAtC` (85 atoms) from the new
`BldRE2AtC` (see counts below) + the extra pins `BldRE2Pin` + `BldBStart`, so every consumer of `BldREAtC` (`bldRE_BC/_hY1/_TM/_habs`) is unchanged.

## TABLE (every one of the 85 atoms of `BldREAtC`)
| atoms | status | producer |
|---|---|---|
| `htX htK htB htL htK1 htDw htMkx htMkt htR htN htJ htWb htNb` (13) | DERIVED `le_rfl` | NEW PIN `BldRE2Pin.Q : exists base, Dt.Q0d = bldG_Q0d I base (A.sz I.N I.es)` (the producer chooses `sz := A.sz I.N I.es` in `bldRB_Dt`, already `bldRZ`'s data `sz`); `bldG_Q0d` sets the 13 times `:= sz.t*` |
| `eTib` | DERIVED | NEW PIN `BldRE2Pin.Tib : Dt.Tib = BldI_Tib (I.shape nE).nT` (definitionally `XfT (nT+1) 500 + 10*3 + 20`); the same pin ALSO gives the outer field `hTib` of `BldFinalResAt'` (`le_of_eq`) |
| `Ne hNe` | DERIVED | choose `Ne := I.geo.nktNPos I.steps` (= `nPos`; the weakest requirement of `hEg..hEc`, which are restated at `(nPos+1)`) |
| `hitmk hdSr` | DERIVED | `NU5_ties` (`itm.hv` is an 8-element literal, `hdSrL = SrHd ..` a 14-element literal) |
| `hZI1 hZI2 hZI3 hZI4 hZox hZst hsig` | DERIVED | `NU5_ties` (`psEI.c = eOff numR` etc.) + `TP5_counts` of `S0.tight` (`numR+3 <= Zb` ...; `sig.nG = sr2lnklG ent <= nGb`, `g*nT*(p+1)+1 <= Zb`) |
| `hb11` | RESIDUAL (kept) | `sum_{tau<nT2} cR tau * cJ tau <= Zb` is a PRODUCT sum; the tight bundle bounds only `totW=sum cR`, `totJ=sum cJ`, `numI*totJ`, `totW*nW`, `totW*nI`; no lemma bounds `sum cR*cJ` |
| `hnl hei hed hph hlo hlv hox hst htt` (9, all equal to `Dt.cfg.Zb = I.Ztail`) | MERGED into ONE field `hZt : Dt.cfg.Zb <= WP6cZb ..` and **FALSE at the canonical `Dt`** | `bldRE2_ZtFalse`: `I.Ztail = max I.Zfront (4*I.Zb) >= 4*I.Zb > I.Zb = WP6cZb (C1+C3+C4) N E` (`I.Zb = edgeBound`, `200 <= I.Zb`). Needs a decision of main (see report). |
| the other 51 fields | RESIDUAL, unchanged (`hEg..hEc` restated at `nPos+1`) | `hb REP EDGE eTfr hnbW hnbN`, chain B data + `eTb hB7 hB12 hnb hnbO hBQ` (+ `hlR hlV hlO` for the data lists), `hsg hEg hEr hEn hEc`, `hmE hmL`, `hb11` |
COUNT: `BldRE2AtC` = 52 fields (31 data + 21 Props incl. `hZt`) instead of 85; plus 2 pins `BldRE2Pin` (`Q`, `Tib`) next to the old 17.
-/
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
namespace APSPResearch.Modular.SharedRows
open Light

/-- The residual atoms, shrunk (`Zt` is the common table width `pl.*.nb = cfg.Zb`). -/
structure Sr2lnkrtTuAsBldE2At (N Eb Cn Ke : ℕ) (E Ee : ℚ) (C1 C3 C4 : ℝ) (sz : sr2lnkrtTuAsWP6cSz)
    (Tld Ted c ne np cE dE sb nTg nF numJ nP Tpv Lfr Tfr Lb Tb Lib Tib PB B0 : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv)
    {numR' numJ' nPv' : ℕ} (pl : Sr2lnkrtTuTLPl numR' numJ' nPv') (Tfin : ℕ)
    (nU nSE nSL numR numI nEd nEr nLv nCls nPos nGb nUb capA eRec : ℕ) (cF : ℕ)
    (mE nE2 mL nI nT2 : ℕ) (cR cJ : ℕ → ℕ)  (D : Sr2lnkrtTuAsTLFDat) (Λ : Sr2lnkrexrL) (ks : ℕ → ℕ) (Dm : ℕ) (off pj : ℕ → ℕ) (nPJ nPv : ℕ) (Zt : ℕ) : Type where
  hb : ℕ
  REP : ℕ
  EDGE : ℕ
  eTfr : Tfr ≤ sr2lnkrtTuAsWP6cTfrE PB B0 z h hb REP EDGE D
  hnbW : D.nbW ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E
  hnbN : D.nbN ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E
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
  hsg : sr2lnkrtTuTlSgMT2 pl.sig.Q pl.sig.tT pl.sig.tE pl.sig.tP ≤ sz.sg
  hEg : pl.eg.tb ≤ (nPos + 1) * sz.qe
  hEr : pl.er.tb ≤ (nPos + 1) * sz.qe
  hEn : pl.en.tb ≤ (nPos + 1) * sz.qe
  hEc : pl.ec.tb ≤ (nPos + 1) * sz.qe
  hmE : mE ≤ nUb * capA
  hmL : mL ≤ nLv
  hb11 : ∑ τ ∈ Finset.range nT2, cR τ * cJ τ ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E
  hZt : Zt ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E

namespace Sr2lnkrtTuAsASMCase
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}
  {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}
  {D : Sr2lnkrtTuAsASMDesign} {Ne' : ℕ}

abbrev BldRE2AtC (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type :=
  Sr2lnkrtTuAsBldE2At I.N (sr2lnkrtTuAsWP4bEb L η) (sr2lnkrtTuAsWP4bCn L nc η) A.Ke (sr2lnkraE S L η I.N I.es)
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
    Dt.cF Dt.mE Dt.nE2 Dt.mL Dt.nI Dt.nT2 Dt.cR Dt.cJ Dt.Q0d Dt.Λ Dt.ks Dt.Dm I.bldBoff I.bldBpj I.nP I.PA Dt.cfg.Zb

/-- The extra pins of `Dt` (choices, all satisfiable by `bldRB_Dt`): see the TABLE. -/
structure BldRE2Pin (I : Sr2lnkrtTuAsASMCase A) (nE : ℕ) (Dt : Sr2lnkrtTuAsASMBldBData) : Prop where
  Q : ∃ base, Dt.Q0d = bldG_Q0d I base (A.sz I.N I.es)
  Tib : Dt.Tib = sr2lnkrtTuAsASMBldI_Tib (I.shape nE).nT


/-- `WP6cZb (C1+C3+C4) N E` at the instance (`= I.Zb` definitionally). -/
abbrev bldRE2Zb (I : Sr2lnkrtTuAsASMCase A) : ℕ :=
  sr2lnkrtTuAsWP6cZb (24 * (sr2lnkrtTuAsSZM L nc η : ℝ)^6 + 24 * (sr2lnkrtTuAsSZHM L nc η : ℝ)^6 + 24 * (sr2lnkrtTuAsSZIM L nc η : ℝ)^7)
    I.N (sr2lnkraE S L η I.N I.es)

/-- The 9 table widths of `bldRPpl` are `Dt.cfg.Zb` (`NU5_ties`). -/
structure BldRE2Tab (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT) (Dt : Sr2lnkrtTuAsASMBldBData) : Prop where
  nlNb : (bldRPpl B H U Dt).nlNb = Dt.cfg.Zb
  ei : (bldRPpl B H U Dt).ei.nb = Dt.cfg.Zb
  ed : (bldRPpl B H U Dt).ed.nb = Dt.cfg.Zb
  ph : (bldRPpl B H U Dt).ph.nb = Dt.cfg.Zb
  lo : (bldRPpl B H U Dt).lo.nb = Dt.cfg.Zb
  lv : (bldRPpl B H U Dt).lv'.nb = Dt.cfg.Zb
  ox : (bldRPpl B H U Dt).ox.nb = Dt.cfg.Zb
  st : (bldRPpl B H U Dt).st.nb = Dt.cfg.Zb
  tt : (bldRPpl B H U Dt).tt.nb = Dt.cfg.Zb
  psEI : (bldRPpl B H U Dt).psEI.c = I.csr.eOff I.numR
  psPH : (bldRPpl B H U Dt).psPH.c = (I.fam.frame I.φ).nCls + 1
  psLO : (bldRPpl B H U Dt).psLO.c = I.numR * I.numJ + 3
  psLV : (bldRPpl B H U Dt).psLV.c = I.csr.lOff (I.numR * I.numJ)
  psST : (bldRPpl B H U Dt).psST.c = I.numI
  oxJ : (bldRPpl B H U Dt).ox.nJ = I.numR + 1
  stJ : (bldRPpl B H U Dt).st.nJ = I.numJ
  hd : (bldRPpl B H U Dt).hdSrL.length = 14
  hv : (bldRPpl B H U Dt).itm.hv.length = 8

theorem bldRE2_tab (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Dt : Sr2lnkrtTuAsASMBldBData) : BldRE2Tab B H U Dt := by
  have t := sr2lnkrtTuAsNU5_ties I.split I.steps (I.split.fp I.steps I.φ) I.inst (I.fam.pv I.π) (I.fam.frame I.φ)
    Dt.cfg (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) (I.shape nE) (B.csr1 H) I.ξ I.B0 0 (L.np - 1) I.nP
    U.lst U.qf I.bldBoff I.bldBpj (I.bldBER nE U.xq)
    U.xq Dt.a1q (I.fullQ nE).phA Dt.vofB Dt.rclB (sr2lnkrtTuAsPL1S0 I.B0 (I.shape nE) Dt.done0)
  refine ⟨t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_, ?_⟩
  · exact (congrArg List.length t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).trans rfl
  · exact (congrArg List.length t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).trans rfl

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
# BLDRE2 b: `bldRE2_toAtC` (new residual -> old `BldREAtC`) and the falsity of the 9 table widths (`ModSr2LayNestedKindRamTuAsASMBldRE2b`)

Agent BLDRE2. TABLE: see `BldRE2a`. `bldRE2_facts` = the DERIVED tail facts (`hsig hitmk hdSr hZI1..4 hZox hZst hb11`) from `NU5_ties` + `TP5_counts (S0.tight)` + pins.
`bldRE2_ZtFalse` : `I.Ztail > I.Zb`, hence `Dt.cfg.Zb = I.Ztail` (canonical `bldRB_Dt`) violates `hZt` (= the 9 old fields `hnl hei hed hph hlo hlv hox hst htt`).
-/
set_option autoImplicit false
set_option maxHeartbeats 16000000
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

/-- The derived tail facts. -/
structure BldRE2Facts (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Dt : Sr2lnkrtTuAsASMBldBData) : Prop where
  sig : (bldRPpl B H U Dt).sig.nG * (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))).nT ≤ bldRE2Zb I
  itm : (bldRPpl B H U Dt).itm.hv.length ≤ 100
  hd : (bldRPpl B H U Dt).hdSrL.length ≤ 37
  z1 : (bldRPpl B H U Dt).psEI.c ≤ bldRE2Zb I
  z2 : (bldRPpl B H U Dt).psPH.c ≤ bldRE2Zb I
  z3 : (bldRPpl B H U Dt).psLO.c ≤ bldRE2Zb I
  z4 : (bldRPpl B H U Dt).psLV.c ≤ bldRE2Zb I
  zox : ((bldRPpl B H U Dt).ox.nJ + 1) * 1 ≤ bldRE2Zb I
  zst : ((bldRPpl B H U Dt).st.nJ + 1) * (bldRPpl B H U Dt).psST.c ≤ bldRE2Zb I

theorem bldRE2_facts (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (S0 : BldBStart I r μ' CLS nE nT) : BldRE2Facts B H U Dt := by
  have tb := bldRE2_tab B H U Dt
  have T := S0.tight
  unfold Tight at T
  obtain ⟨c200, cnT1, c8T, c9, cnW, cEr, cLv, cCls, cR2, cRJ, cJ2, cJI, cIT, cIJ, c15, cG, cU, cW1, cW2, cW3, cTJ, cInv, cMK, c4U, cSE, cSL, cIJ2, cEL⟩ :=
    sr2lnkrtTuAsTP5_counts H.hNall.2.2.2 (sr2lnkrtTuAsWP4e_E_bounds hset hF hη H.pre.dom).1
      (by positivity) (by positivity) (by positivity) T
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := cG (bldRPpl B H U Dt).sig.nG 0 (sr2lnks_G _ _ _ _ _ _).le (Nat.zero_le _)
    have h2 : (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))).nT = (I.shape nE).nT := rfl
    rw [h2]
    have : (bldRPpl B H U Dt).sig.nG * (I.shape nE).nT * (0 + 1) + 1 ≤ bldRE2Zb I := h1
    omega
  · rw [tb.hv]; omega
  · rw [tb.hd]; omega
  · rw [tb.psEI]; have : I.csr.eOff I.numR + 1 ≤ bldRE2Zb I := cEr _ le_rfl
    omega
  · rw [tb.psPH]; have : (I.fam.frame I.φ).nCls + 1 + 1 ≤ bldRE2Zb I := cCls; omega
  · rw [tb.psLO]; have : I.numR * I.numJ + 3 + 1 ≤ bldRE2Zb I := cRJ
    omega
  · rw [tb.psLV]; have : I.csr.lOff (I.numR * I.numJ) + 1 ≤ bldRE2Zb I := cLv _ le_rfl
    omega
  · rw [tb.oxJ]
    have : I.numR + 2 + 1 ≤ bldRE2Zb I := cR2
    omega
  · rw [tb.stJ, tb.psST]
    have : (I.numJ + 1) * I.numI + 1 ≤ bldRE2Zb I := cJI
    omega



/-- **The shrunk `RE`** (replaces `BldREAt`): `hz`, the old 17 pins `P`, the 2 new pins `P2`, the 52-field `a`. -/
structure BldRE2At (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type where
  hz : BldESz A I
  P : BldREPin B H U Tl Dt hnc hη
  P2 : BldRE2Pin I nE Dt
  a : BldRE2AtC B H U Tl Dt hnc hη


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
# BLDRE2 c: `WP6cHypB`, `WP6c_tmtB`, `_timeB`, `_BCB` (`ModSr2LayNestedKindRamTuAsASMBldRE2c`)

Agent BLDRE2, 2026-12-24. Copy of `WP6cc`/`WP6cb` (no edits to them) where the 9 tail-table widths `pl.{nlNb,ei,ed,ph,lo,lv',ox,st,tt}.nb` are bounded by a SEPARATE `Bn`
(field `Bn`) instead of `WP6cZb`, plus ONE new field `hBn : log2 (WP6cZb + Bn + 8 + 1) <= WP6c_Ysz` (those widths are only used through `Qb B`/`log2 B`, `B := Zb + Bn + 8`).
`hsig` stays `<= WP6cZb` (true, `bldRE2_facts`).
## TABLE
| name | statement | status |
|---|---|---|
| `Sr2lnkrtTuAsWP6cHypB` | `WP6cHyp` with `Bn`, `hBn`, the 9 widths `<= Bn` | structure |
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

namespace APSPResearch.Modular.SharedRows

open Light

set_option maxHeartbeats 4000000 in
/-- `tmt` with the 9 table widths bounded by a separate `Bn` (only `log2` of it matters): `B := Zb + Bn + 8`. -/
theorem sr2lnkrtTuAsWP6c_tmtB {numR numJ nPv : ℕ} (PB : ℕ) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz) (B0 : ℕ)
    (pl : Sr2lnkrtTuTLPl numR numJ nPv) (Tfin : ℕ) {Zb Y Ne qe Bn : ℕ} (hlog : Nat.log2 (Zb + Bn + 8 + 1) ≤ Y)
    (hz : h.nT = z.nT) (hnl : pl.nlNb ≤ Bn)
    (hei : pl.ei.nb ≤ Bn) (hed : pl.ed.nb ≤ Bn) (hph : pl.ph.nb ≤ Bn) (hlo : pl.lo.nb ≤ Bn) (hlv : pl.lv'.nb ≤ Bn)
    (hox : pl.ox.nb ≤ Bn) (hst : pl.st.nb ≤ Bn) (hsig : pl.sig.nG * h.nT ≤ Zb) (htt : pl.tt.nb ≤ Bn)
    (hitmk : pl.itm.hv.length ≤ 100) (hdSr : pl.hdSrL.length ≤ 37)
    (hZ2 : 2 ≤ Zb) (hZE : pl.nE + 1 ≤ Zb) (hZT : h.nT ≤ Zb) (hZI1 : pl.psEI.c ≤ Zb) (hZI2 : pl.psPH.c ≤ Zb)
    (hZI3 : pl.psLO.c ≤ Zb) (hZI4 : pl.psLV.c ≤ Zb) (hZox : (pl.ox.nJ + 1) * 1 ≤ Zb)
    (hZst : (pl.st.nJ + 1) * pl.psST.c ≤ Zb) (hZsig : pl.sig.nG * h.nT * (pl.sig.N + 1) ≤ Zb)
    (hZtt : 8 * h.nT ≤ Zb) (hZitm : 4 * sr2lnkrtTuFiIB pl.lab h.nT ≤ Zb) (hZed : pl.nE * (Ne + 1) ≤ Zb)
    (hZsr : 8 * pl.nE ≤ Zb) (hZet : 9 * pl.nE ≤ Zb) (hZrz : pl.nLm * pl.nE + 1 ≤ Zb) (hZhd : 100 ≤ Zb)
    (hsg : sr2lnkrtTuTlSgMT2 pl.sig.Q pl.sig.tT pl.sig.tE pl.sig.tP ≤ Y) (hqe : qe ≤ Y)
    (hEg : pl.eg.tb ≤ (Ne + 1) * qe) (hEr : pl.er.tb ≤ (Ne + 1) * qe) (hEn : pl.en.tb ≤ (Ne + 1) * qe)
    (hEc : pl.ec.tb ≤ (Ne + 1) * qe) :
    sr2lnkrtTuAsTMT PB h z B0 pl Tfin ≤ 40 * ((Zb + 1) * sr2lnkrtTuAsTP5Q0 Y) + Tfin := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := sr2lnkrtTuAsWP6c_env (B := Zb + Bn + 8) hlog
  have w : ∀ {x : ℕ}, x ≤ Zb → x ≤ Zb + Bn + 8 := fun h => by omega
  have wn : ∀ {x : ℕ}, x ≤ Bn → x ≤ Zb + Bn + 8 := fun h => by omega
  have hZ' := hZ2
  have := sr2lnkrtTuAsTW_tmt_le PB h z B0 pl Tfin (B := Zb + Bn + 8) (Z := Zb) (Q := sr2lnkrtTuAsTP5Q0 Y) (Ne := Ne) (qe := qe) hz (by omega)
    (w hZT) (wn hnl) (wn hei) (wn hed) (wn hph) (wn hlo) (wn hlv)
    (wn hox) (wn hst) (w hsig) (wn htt) (by omega) (by omega) hitmk hdSr hZ2 hZE hZT hZI1 hZI2 hZI3 hZI4 hZox hZst hZsig hZtt hZitm hZed hZsr hZet hZrz hZhd
    (e8 _ _ hsg hqe) hEg hEr hEn hEc
  exact this


/-! ### The hypothesis structure -/

/-- Interface parameters: the `TM`/`BC` data of `Sr2lnkrtTuAsTP15Res` (`Tld Ted c ne np cE dE sb nTg nF numJ nP Tpv Lfr Tfr Lb Tb Lib Tib PB B0 z h pl Tfin nU mE nSE nE2 mL nSL nI nT2 cR cJ`)
and the numerics `N E Eb Cn Ke C1 C3 C4 sz`; `Ysz = sr2lnkrtTuAsWP6c_Ysz Cn Eb Ke N sz`. Internal data (front record `D`, chain-B arguments, back-end sets) are fields. -/
structure Sr2lnkrtTuAsWP6cHypB (N Eb Cn Ke : ℕ) (E Ee : ℚ) (C1 C3 C4 : ℝ) (sz : sr2lnkrtTuAsWP6cSz)
    (Tld Ted c ne np cE dE sb nTg nF numJ nP Tpv Lfr Tfr Lb Tb Lib Tib PB B0 : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv)
    {numR' numJ' nPv' : ℕ} (pl : Sr2lnkrtTuTLPl numR' numJ' nPv') (Tfin : ℕ)
    (nU nSE nSL numR numI nEd nEr nLv nCls nPos nGb nUb capA eRec : ℕ) (cF : ℕ)
    (mE nE2 mL nI nT2 : ℕ) (cR cJ : ℕ → ℕ) : Type where
  -- numerics
  hN : 1 ≤ N
  hE0 : 0 ≤ E
  hEb : E ≤ (Eb : ℚ)
  hC1 : 0 ≤ C1
  hC3 : 0 ≤ C3
  hC4 : 0 ≤ C4
  hCn : 9 * (C1 + C3 + C4) + 102 ≤ (Cn : ℝ)
  T : Sr2lnkrtTuSzTightAll N E Ee z C1 C3 C4 nU nSE nSL numR numJ numI nEd nEr nLv nCls nPos nGb nUb capA eRec
  -- loader / prologue (`Tld = TP16Time .. Ted`, `Ted <= Ce (log N+1)^Ke N^E`)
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
  -- front (TT1a)
  hb : ℕ
  REP : ℕ
  EDGE : ℕ
  D : Sr2lnkrtTuAsTLFDat
  eTfr : Tfr ≤ sr2lnkrtTuAsWP6cTfrE PB B0 z h hb REP EDGE D
  hnT : h.nT = z.nT
  hnbW : D.nbW ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E
  hnbN : D.nbN ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E
  hzE : z.nE ≤ nEd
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
  -- chain B (TT1b)
  Λ : Sr2lnkrexrL
  FV : Sr2lnkrexrF
  FT : Sr2lnkrexrF
  Tab : List ℕ
  Meta : List ℕ
  ks : ℕ → ℕ
  Dm : ℕ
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
  off : ℕ → ℕ
  pj : ℕ → ℕ
  AR : ℕ
  AV : ℕ
  AZ : ℕ
  AO : ℕ
  HR : ℕ
  HV : ℕ
  HZ : ℕ
  HO : ℕ
  POOL : ℕ
  nPJ : ℕ
  nPv : ℕ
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
  hnPJ : nPJ ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E
  hBQ : BQ ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E + 1
  hcR : h.nI * off h.nT ≤ z.totW * z.nI
  -- The inverse table has a separate certified budget. The old bound is
  -- still sufficient, and the concrete TP17 layout fits by reflexivity.
  hcZ : (numJ / nPJ + 1) * nPv ≤ max ((numJ + 1) * numI) z.nInv
  hcO : 1 * pj h.nT ≤ z.totJ
  -- IB uses the concrete prefix sum called at NU1P hT 8.
  eTib : Tib ≤ sr2lnkrtTuXfT (z.nT + 1) 500 + 10 * 3 + 20
  -- tail (TW2b)
  Ne : ℕ
  hNe : Ne ≤ nPos
  hplE : pl.nE ≤ nEd
  hplLm : pl.nLm ≤ z.nI
  hplG : pl.sig.nG ≤ nGb
  hplN : pl.sig.N ≤ nPos
  hFiIB : sr2lnkrtTuFiIB pl.lab h.nT ≤ nU
  Bn : ℕ
  hBn : Nat.log2 (sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E + Bn + 8 + 1) ≤ sr2lnkrtTuAsWP6c_Ysz Cn Eb Ke N sz
  hnl : pl.nlNb ≤ Bn
  hei : pl.ei.nb ≤ Bn
  hed : pl.ed.nb ≤ Bn
  hph : pl.ph.nb ≤ Bn
  hlo : pl.lo.nb ≤ Bn
  hlv : pl.lv'.nb ≤ Bn
  hox : pl.ox.nb ≤ Bn
  hst : pl.st.nb ≤ Bn
  htt : pl.tt.nb ≤ Bn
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
  -- back end (TP6 `_hFin`; `WP7_cost <= 100`)
  fl : List (ℕ × Expr)
  jsBe : List ℕ
  Tbe : ℕ
  eTfin : Tfin = sr2lnkrtTuAsTDPCost fl + (jsBe.length + 2 + Tbe)
  hfl : sr2lnkrtTuAsTDPCost fl ≤ 100
  hjs : jsBe.length ≤ 21
  hcF : 125 ≤ cF
  -- back-end counts (`BeCount`; `nI` is the back end's `numI`)
  hmE : mE ≤ nUb * capA
  hnE2 : nE2 ≤ nEd
  hmL : mL ≤ nLv
  hnT2 : nT2 ≤ z.nT
  hb8 : nI * ∑ τ ∈ Finset.range nT2, cJ τ ≤ numI * z.totJ
  hb9 : nI * nT2 ≤ numI * z.nT
  hb10 : ∑ τ ∈ Finset.range nT2, cR τ ≤ z.totW * z.nI
  hb11 : ∑ τ ∈ Finset.range nT2, cR τ * cJ τ ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E

theorem sr2lnkrtTuAsWP6c_self_leB (y : ℕ) : y ≤ 3000 * (y + 1) ^ 2 := by nlinarith [Nat.zero_le y]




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
# BLDRE2 d: generic pieces for the `hBn` route (`ModSr2LayNestedKindRamTuAsASMBldRE2d`)

Agent BLDRE2, 2026-12-24.
## TABLE
| name | statement |
|---|---|
| `sr2lcPow_mono_K` | `0 <= C -> 1 <= N -> K <= K' -> sr2lcPow C K N r <= sr2lcPow C K' N r` (`0 <= C` is needed: `C < 0` reverses it) |
| `bldRZ_NthKe L nc om eta` | `2 ^ (3 * TSK + 3)` : the threshold for `hBn` (merge into `bldRZ_Nth` with `max`) |
| `bldRE3_log` | `2 <= Ke`, `2^(3T+3) <= N`, `log Zb + 1 <= LZ`, `4 LZ <= Y`, `(log2 N + 2)^Ke <= Y` imply `log2 (Zb + max (4 (N^T)^3) (4 Zb) + 8 + 1) <= Y` |
| `Sr2lnkrtTuAsBldE3At` | `BldE2At` without `hZt`/`Zt` (51 fields) |
| `Sr2lnkrtTuAsBldE3Ex` | the derived fields (13 `ht*`, `eTib`, 9 widths `<= Bn`, `Bn`, `hBn`, `hsig hitmk hdSr hZI1..4 hZox hZst`); `Ne := nPos`, `hNe := le_rfl` |
| `Sr2lnkrtTuAsBldE3At.toHypB` | `E3At + E3Ex + EDer -> WP6cHypB` |
| `ASMZ_time_kappa_jB`, `ASMGuard_time_jB` | copies of `ASMZ_time_kappa_j`, `ASMGuard_time_j` at `WP6cHypB` (via `WP6c_timeB`) |
-/
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
namespace APSPResearch.Modular.SharedRows
open Light

theorem sr2lcPow_mono_K {C : ℝ} {N K K' : ℕ} {r : ℚ} (hC : 0 ≤ C) (hN : 1 ≤ N) (hK : K ≤ K') :
    sr2lcPow C K N r ≤ sr2lcPow C K' N r := by
  unfold sr2lcPow
  have h1 : (1 : ℝ) ≤ Real.log (N : ℝ) + 1 := by
    have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
    linarith
  have h2 : (Real.log (N : ℝ) + 1) ^ K ≤ (Real.log (N : ℝ) + 1) ^ K' := pow_le_pow_right₀ h1 hK
  have h3 : (0 : ℝ) ≤ (N : ℝ) ^ ((r : ℚ) : ℝ) := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC) h3

/-- The threshold of `hBn` (needs `2 <= Ke`). -/
noncomputable def bldRZ_NthKe (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) : ℕ :=
  2 ^ (3 * sr2lnkrtTuAsTSK L nc om η + 3)

theorem bldRE3_log {Zb N T Ke LZ Y : ℕ} (hZ : 1 ≤ Zb) (hLZ : Nat.log 2 Zb + 1 ≤ LZ) (hLZ3 : 3 ≤ LZ)
    (hY4 : 4 * LZ ≤ Y) (hYK : (Nat.log2 N + 2) ^ Ke ≤ Y) (hKe : 2 ≤ Ke) (hN : 2 ^ (3 * T + 3) ≤ N) :
    Nat.log2 (Zb + max (4 * (N ^ T) ^ 3) (4 * Zb) + 8 + 1) ≤ Y := by
  have hN0 : N ≠ 0 := by
    have : 0 < 2 ^ (3 * T + 3) := by positivity
    omega
  set L := Nat.log2 N with hL
  have hLge : 3 * T + 3 ≤ L := by
    rw [hL]; exact (Nat.le_log2 hN0).2 hN
  have hNlt : N < 2 ^ (L + 1) := Nat.lt_log2_self
  -- Zb part
  have hZlt : Zb < 2 ^ LZ :=
    (Nat.lt_pow_succ_log_self (by norm_num) Zb).trans_le (Nat.pow_le_pow_right (by norm_num) hLZ)
  -- Zfront part
  have hZf : 4 * (N ^ T) ^ 3 ≤ 2 ^ (2 + (L + 1) * (3 * T)) := by
    have h1 : N ^ T ≤ (2 ^ (L + 1)) ^ T := Nat.pow_le_pow_left hNlt.le T
    have h2 : (N ^ T) ^ 3 ≤ ((2 ^ (L + 1)) ^ T) ^ 3 := Nat.pow_le_pow_left h1 3
    have h3 : ((2 ^ (L + 1)) ^ T) ^ 3 = 2 ^ ((L + 1) * (3 * T)) := by
      rw [← pow_mul, ← pow_mul]; congr 1; ring
    calc 4 * (N ^ T) ^ 3 ≤ 4 * 2 ^ ((L + 1) * (3 * T)) := by rw [← h3]; omega
      _ = 2 ^ (2 + (L + 1) * (3 * T)) := by rw [pow_add]; norm_num
  have hA : 2 + (L + 1) * (3 * T) + 1 ≤ Y := by
    have h5 : (3 * T + 5) * (L + 2) ≤ (L + 2) ^ 2 := by
      rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
    have h6 : (L + 2) ^ 2 ≤ (L + 2) ^ Ke := Nat.pow_le_pow_right (by omega) hKe
    nlinarith
  have hB : LZ + 3 + 1 ≤ Y := by omega
  have e1 : 2 ^ (2 + (L + 1) * (3 * T)) * 2 ≤ 2 ^ Y := by
    rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) hA
  have e2 : 2 ^ LZ * 8 * 2 ≤ 2 ^ Y := by
    have : 2 ^ LZ * 8 * 2 = 2 ^ (LZ + 3 + 1) := by rw [pow_succ, pow_add]; norm_num
    rw [this]; exact Nat.pow_le_pow_right (by norm_num) hB
  have hx : Zb + max (4 * (N ^ T) ^ 3) (4 * Zb) + 8 + 1 < 2 ^ (Y + 1) := by
    rw [show 2 ^ (Y + 1) = 2 ^ Y * 2 from pow_succ 2 Y]
    rcases le_total (4 * (N ^ T) ^ 3) (4 * Zb) with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  have := (Nat.log2_lt (by omega)).2 hx
  omega


structure Sr2lnkrtTuAsBldE3At (N Eb Cn Ke : ℕ) (E Ee : ℚ) (C1 C3 C4 : ℝ) (sz : sr2lnkrtTuAsWP6cSz)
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
  hsg : sr2lnkrtTuTlSgMT2 pl.sig.Q pl.sig.tT pl.sig.tE pl.sig.tP ≤ sz.sg
  hEg : pl.eg.tb ≤ (nPos + 1) * sz.qe
  hEr : pl.er.tb ≤ (nPos + 1) * sz.qe
  hEn : pl.en.tb ≤ (nPos + 1) * sz.qe
  hEc : pl.ec.tb ≤ (nPos + 1) * sz.qe
  hmE : mE ≤ nUb * capA
  hmL : mL ≤ nLv
  hb11 : ∑ τ ∈ Finset.range nT2, cR τ * cJ τ ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E

structure Sr2lnkrtTuAsBldE3Ex (N Eb Cn Ke : ℕ) (E Ee : ℚ) (C1 C3 C4 : ℝ) (sz : sr2lnkrtTuAsWP6cSz)
    (Tld Ted c ne np cE dE sb nTg nF numJ nP Tpv Lfr Tfr Lb Tb Lib Tib PB B0 : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv)
    {numR' numJ' nPv' : ℕ} (pl : Sr2lnkrtTuTLPl numR' numJ' nPv') (Tfin : ℕ)
    (nU nSE nSL numR numI nEd nEr nLv nCls nPos nGb nUb capA eRec : ℕ) (cF : ℕ)
    (mE nE2 mL nI nT2 : ℕ) (cR cJ : ℕ → ℕ)  (D : Sr2lnkrtTuAsTLFDat) (Λ : Sr2lnkrexrL) (ks : ℕ → ℕ) (Dm : ℕ) (off pj : ℕ → ℕ) (nPJ nPv : ℕ) : Type where
  Bn : ℕ
  hBn : Nat.log2 (sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E + Bn + 8 + 1) ≤ sr2lnkrtTuAsWP6c_Ysz Cn Eb Ke N sz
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
  eTib : Tib ≤ sr2lnkrtTuXfT (z.nT + 1) 500 + 10 * 3 + 20
  hnl : pl.nlNb ≤ Bn
  hei : pl.ei.nb ≤ Bn
  hed : pl.ed.nb ≤ Bn
  hph : pl.ph.nb ≤ Bn
  hlo : pl.lo.nb ≤ Bn
  hlv : pl.lv'.nb ≤ Bn
  hox : pl.ox.nb ≤ Bn
  hst : pl.st.nb ≤ Bn
  htt : pl.tt.nb ≤ Bn
  hsig : pl.sig.nG * h.nT ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E
  hitmk : pl.itm.hv.length ≤ 100
  hdSr : pl.hdSrL.length ≤ 37
  hZI1 : pl.psEI.c ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E
  hZI2 : pl.psPH.c ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E
  hZI3 : pl.psLO.c ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E
  hZI4 : pl.psLV.c ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E
  hZox : (pl.ox.nJ + 1) * 1 ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E
  hZst : (pl.st.nJ + 1) * pl.psST.c ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E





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
# BLDRE2 e: `BldRE3At` = the residual RE with componentwise timing bounds (`ModSr2LayNestedKindRamTuAsASMBldRE2e`)

Agent BLDRE2, 2026-12-24.  Replaces `BldRE2At` (whose `hZt` was false) by the route
`BldE3At` (51 fields) + `BldE3Ex` (derived) -> `WP6cHypB` -> `WP6c_timeB`/`_BCB` (BldRE2c/d).
## TABLE
| name | content |
|---|---|
| `BldRE3AtC` | the concrete `BldE3At`: 51 fields (31 data + 20 Props) |
| `BldRE3Pin` | `BldRE2Pin` with the timing equality replaced by 13 upper bounds plus `Zb : Dt.cfg.Zb = I.Ztail` (true by `rfl` at `bldRB_Dt`) |
| `bldRE3_ex` | the derived part `BldE3ExC` (13 `ht*`, `eTib`, 9 widths `<= Bn := I.Ztail`, `hBn`, tail facts); hypotheses `2 <= A.Ke`, `bldRZ_NthKe L nc om eta <= I.N` |
| `bldRE3_hyp` | `WP6cHypB` |
| `BldRE3At` | `hz`, `P : BldREPin`, `P3 : BldRE3Pin`, `a : BldRE3AtC` (the new `RE`) |
| `bldRE3_BC`, `bldRE3_hY1`, `bldRE3_TM'`, `bldRE3_habs`, `bldRE3_fill` | the four `BldRIRes` fields from `BldRE3At` (extra hypotheses `hKe`, `hN`) |
-/
set_option autoImplicit false
set_option maxHeartbeats 16000000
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


abbrev BldRE3AtC (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type :=
  Sr2lnkrtTuAsBldE3At I.N (sr2lnkrtTuAsWP4bEb L η) (sr2lnkrtTuAsWP4bCn L nc η) A.Ke (sr2lnkraE S L η I.N I.es)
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

abbrev BldRE3ExC (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type :=
  Sr2lnkrtTuAsBldE3Ex I.N (sr2lnkrtTuAsWP4bEb L η) (sr2lnkrtTuAsWP4bCn L nc η) A.Ke (sr2lnkraE S L η I.N I.es)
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

/-- The pins of `Dt` (BldRE2Pin + the cfg width). -/
structure BldRE3Pin (I : Sr2lnkrtTuAsASMCase A) (nE : ℕ) (Dt : Sr2lnkrtTuAsASMBldBData) : Prop where
  -- Real stage times may differ even when charged to the same budget.
  htX : Dt.Q0d.tX ≤ (A.sz I.N I.es).tX
  htK : Dt.Q0d.tK ≤ (A.sz I.N I.es).tK
  htB : Dt.Q0d.tB ≤ (A.sz I.N I.es).tB
  htL : Dt.Q0d.tL ≤ (A.sz I.N I.es).tL
  htK1 : Dt.Q0d.tK1 ≤ (A.sz I.N I.es).tK1
  htDw : Dt.Q0d.tDw ≤ (A.sz I.N I.es).tDw
  htMkx : Dt.Q0d.tMkx ≤ (A.sz I.N I.es).tMkx
  htMkt : Dt.Q0d.tMkt ≤ (A.sz I.N I.es).tMkt
  htR : Dt.Q0d.tR ≤ (A.sz I.N I.es).tR
  htN : Dt.Q0d.tN ≤ (A.sz I.N I.es).tN
  htJ : Dt.Q0d.tJ ≤ (A.sz I.N I.es).tJ
  htWb : Dt.Q0d.tWb ≤ (A.sz I.N I.es).tWb
  htNb : Dt.Q0d.tNb ≤ (A.sz I.N I.es).tNb
  Tib : Dt.Tib = sr2lnkrtTuAsASMBldI_Tib (I.shape nE).nT
  Zb : Dt.cfg.Zb = I.Ztail

/-- `hBn` at `Bn := I.Ztail`. -/
theorem bldRE3_hBn (hnc : 0 < nc) (hη : 0 < η) (S0 : BldBStart I r μ' CLS nE nT)
    (hN1 : 1 ≤ I.N) (hE0 : 0 ≤ sr2lnkraE S L η I.N I.es) (hEb : sr2lnkraE S L η I.N I.es ≤ (sr2lnkrtTuAsWP4bEb L η : ℚ))
    (hKe : 2 ≤ A.Ke) (hN : bldRZ_NthKe L nc om η ≤ I.N) :
    Nat.log2 (bldRE2Zb I + I.Ztail + 8 + 1) ≤ sr2lnkrtTuAsWP6c_Ysz (sr2lnkrtTuAsWP4bCn L nc η) (sr2lnkrtTuAsWP4bEb L η) A.Ke I.N (A.sz I.N I.es) := by
  have hC : (0 : ℝ) ≤ 24 * (sr2lnkrtTuAsSZM L nc η : ℝ)^6 + 24 * (sr2lnkrtTuAsSZHM L nc η : ℝ)^6 + 24 * (sr2lnkrtTuAsSZIM L nc η : ℝ)^7 := by positivity
  have hLZ0 := sr2lnkrtTuAsTP5_logZ hC hN1 hE0 hEb (Nat.le_ceil _)
  have hLZ3 : 3 ≤ sr2lnkrtTuAsWP6c_LZ (sr2lnkrtTuAsWP4bCn L nc η) (sr2lnkrtTuAsWP4bEb L η) I.N := by unfold sr2lnkrtTuAsWP6c_LZ; omega
  have hY4 := sr2lnkrtTuAsWP6c_LZ_le (Cn := sr2lnkrtTuAsWP4bCn L nc η) (Eb := sr2lnkrtTuAsWP4bEb L η) (Ke := A.Ke) (N := I.N) (sz := A.sz I.N I.es)
  have hYK : (Nat.log2 I.N + 2) ^ A.Ke ≤ sr2lnkrtTuAsWP6c_Ysz (sr2lnkrtTuAsWP4bCn L nc η) (sr2lnkrtTuAsWP4bEb L η) A.Ke I.N (A.sz I.N I.es) := by
    unfold sr2lnkrtTuAsWP6c_Ysz sr2lnkrtTuAsTP5Y; omega
  have h200 : 200 ≤ I.Zb := S0.counts.c200
  exact bldRE3_log (Zb := I.Zb) (N := I.N) (T := sr2lnkrtTuAsTSK L nc om η) (Ke := A.Ke) (by omega) hLZ0 hLZ3 hY4 hYK hKe hN

/-- The derived part. -/
def bldRE3_ex (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (S0 : BldBStart I r μ' CLS nE nT)
    (P3 : BldRE3Pin I nE Dt) (hKe : 2 ≤ A.Ke) (hN : bldRZ_NthKe L nc om η ≤ I.N) :
    BldRE3ExC B H U Tl Dt hnc hη :=
  let tt := bldRE2_tab B H U Dt
  let hs := bldRE2_facts B H U Dt hnc hη hset hF S0
  let p3 := P3.Zb
  have hE := sr2lnkrtTuAsWP4e_E_bounds hset hF hη H.pre.dom
  { Bn := I.Ztail
    hBn := bldRE3_hBn hnc hη S0 H.hNall.2.2.2 hE.1 hE.2 hKe hN
    htX := P3.htX
    htK := P3.htK
    htB := P3.htB
    htL := P3.htL
    htK1 := P3.htK1
    htDw := P3.htDw
    htMkx := P3.htMkx
    htMkt := P3.htMkt
    htR := P3.htR
    htN := P3.htN
    htJ := P3.htJ
    htWb := P3.htWb
    htNb := P3.htNb
    eTib := by rw [P3.Tib]; exact le_rfl
    hnl := le_of_eq ((tt.nlNb).trans p3)
    hei := le_of_eq ((tt.ei).trans p3)
    hed := le_of_eq ((tt.ed).trans p3)
    hph := le_of_eq ((tt.ph).trans p3)
    hlo := le_of_eq ((tt.lo).trans p3)
    hlv := le_of_eq ((tt.lv).trans p3)
    hox := le_of_eq ((tt.ox).trans p3)
    hst := le_of_eq ((tt.st).trans p3)
    htt := le_of_eq ((tt.tt).trans p3)
    hsig := hs.sig
    hitmk := hs.itm
    hdSr := hs.hd
    hZI1 := hs.z1
    hZI2 := hs.z2
    hZI3 := hs.z3
    hZI4 := hs.z4
    hZox := hs.zox
    hZst := hs.zst
  }



/-- **THE ONE residual RE** (no false atom): `hz`, the 17 pins `P`, the 3 pins `P3`, the 51-field `a`. -/
structure BldRE3At (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type where
  hz : BldESz A I
  P : BldREPin B H U Tl Dt hnc hη
  P3 : BldRE3Pin I nE Dt
  a : BldRE3AtC B H U Tl Dt hnc hη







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
# BLDFIN d: primed `WP6cHypB`/`timeB`/`BCB` with the `+ 500` slack on `eTfr` (`ModSr2LayNestedKindRamTuAsASMBldRE2cP`)

Agent BLDFIN, 2026-12-25. New names only (suffix `P`). Reason (BLDAUD `aud_tfr_false`): `hT` of `BldRP2GRes`/`BldLOCGRes` (`Tfr >= LHS`, LHS = `TfrE + TDPCost (TP11fl ..)`, `TDPCost >= 1`)
and `eTfr : Tfr <= WP6cTfrE ..` were jointly false. `TP11_cost` gives `TDPCost <= 500`.
## TABLE
| name | content | status |
|---|---|---|
| `WP6cHypBP` | `WP6cHypB` with `eTfr : Tfr <= TfrE .. + 500` | structure |
-/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lnkrtTuAsWP6c_500_le (Y a : ℕ) : 500 ≤ (a + 1) * sr2lnkrtTuAsTP5Q0 Y := by
  have h1 : 8 ≤ (Y + 2) ^ 3 := by
    have : 2 ^ 3 ≤ (Y + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  have h2 : sr2lnkrtTuAsTP5Q0 Y = 400000 * (Y + 2) ^ 3 := rfl
  have h3 : sr2lnkrtTuAsTP5Q0 Y ≤ (a + 1) * sr2lnkrtTuAsTP5Q0 Y := Nat.le_mul_of_pos_left _ (by omega)
  omega

theorem sr2lnkrtTuAsWP6c_eTfrP {Tfr E Y a : ℕ} (h1 : Tfr ≤ E + 500) (h2 : E ≤ 22 * ((a + 1) * sr2lnkrtTuAsTP5Q0 Y)) :
    Tfr ≤ 23 * ((a + 1) * sr2lnkrtTuAsTP5Q0 Y) := by
  have := sr2lnkrtTuAsWP6c_500_le Y a
  omega

theorem sr2lnkrtTuAsWP6c_TMP {Tld Tpro Lfr Tfr Lb Tb Lib Tib Tmt Tfin Tbe Zc Y1 Y cP cF : ℕ} (hY1 : 1 ≤ Y1)
    (hP : Tld + Tpro + 3060 ≤ cP * ((Zc + 1) * (Y1 * sr2lnkrtTuAsWP6Q0 Y)))
    (hLfr : Lfr ≤ Y) (hLb : Lb ≤ Y)
    (hFr : Tfr ≤ 23 * ((Zc * Y1 + 1) * sr2lnkrtTuAsTP5Q0 Y))
    (hB : Tb ≤ 8 * ((Zc * Y1 + 1) * sr2lnkrtTuAsTP5Q0 Y))
    (hIB : Lib + 2 + Tib ≤ (Zc * Y1 + 1) * sr2lnkrtTuAsTP5Q0 Y)
    (hM : Tmt ≤ 40 * ((Zc * Y1 + 1) * sr2lnkrtTuAsTP5Q0 Y) + Tfin)
    (hFin : Tfin ≤ cF * ((Zc * Y1 + 1) * sr2lnkrtTuAsTP5Q0 Y) + Tbe) :
    Sr2lnkrtTuAsTP4Time (Tld + Tpro + 3060) (Lfr + 2 + Tfr) ((Lb + 2 + Tb) + (Lib + 2 + Tib)) Tmt Tfin Tbe
      ((Zc + 1) * (Y1 * sr2lnkrtTuAsWP6Q0 Y)) cP cF := by
  have hX : 2 * ((Zc * Y1 + 1) * sr2lnkrtTuAsTP5Q0 Y) ≤ (Zc + 1) * (Y1 * sr2lnkrtTuAsWP6Q0 Y) := by
    unfold sr2lnkrtTuAsWP6Q0
    calc 2 * ((Zc * Y1 + 1) * sr2lnkrtTuAsTP5Q0 Y) ≤ 2 * (((Zc + 1) * Y1) * sr2lnkrtTuAsTP5Q0 Y) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by nlinarith))
      _ = _ := by ring
  have hQ : Y + 2 ≤ sr2lnkrtTuAsTP5Q0 Y := by
    unfold sr2lnkrtTuAsTP5Q0
    have h1 : Y + 2 ≤ (Y + 2) ^ 3 := Nat.le_self_pow (by norm_num) _
    omega
  have hX1 : sr2lnkrtTuAsTP5Q0 Y ≤ (Zc * Y1 + 1) * sr2lnkrtTuAsTP5Q0 Y := Nat.le_mul_of_pos_left _ (by omega)
  have h1 : 1 ≤ sr2lnkrtTuAsTP5Q0 Y := by omega
  have hpos : 1 ≤ (Zc * Y1 + 1) * sr2lnkrtTuAsTP5Q0 Y := Nat.mul_pos (by omega) h1
  generalize (Zc * Y1 + 1) * sr2lnkrtTuAsTP5Q0 Y = X1 at *
  generalize (Zc + 1) * (Y1 * sr2lnkrtTuAsWP6Q0 Y) = X0 at *
  refine ⟨hP, by omega, by omega, by omega, ?_, by omega⟩
  have : cF * X1 ≤ cF * X0 := Nat.mul_le_mul_left _ (by omega)
  omega


structure Sr2lnkrtTuAsWP6cHypBP (N Eb Cn Ke : ℕ) (E Ee : ℚ) (C1 C3 C4 : ℝ) (sz : sr2lnkrtTuAsWP6cSz)
    (Tld Ted c ne np cE dE sb nTg nF numJ nP Tpv Lfr Tfr Lb Tb Lib Tib PB B0 : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv)
    {numR' numJ' nPv' : ℕ} (pl : Sr2lnkrtTuTLPl numR' numJ' nPv') (Tfin : ℕ)
    (nU nSE nSL numR numI nEd nEr nLv nCls nPos nGb nUb capA eRec : ℕ) (cF : ℕ)
    (mE nE2 mL nI nT2 : ℕ) (cR cJ : ℕ → ℕ) : Type where
  -- numerics
  hN : 1 ≤ N
  hE0 : 0 ≤ E
  hEb : E ≤ (Eb : ℚ)
  hC1 : 0 ≤ C1
  hC3 : 0 ≤ C3
  hC4 : 0 ≤ C4
  hCn : 9 * (C1 + C3 + C4) + 102 ≤ (Cn : ℝ)
  T : Sr2lnkrtTuSzTightAll N E Ee z C1 C3 C4 nU nSE nSL numR numJ numI nEd nEr nLv nCls nPos nGb nUb capA eRec
  -- loader / prologue (`Tld = TP16Time .. Ted`, `Ted <= Ce (log N+1)^Ke N^E`)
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
  -- front (TT1a)
  hb : ℕ
  REP : ℕ
  EDGE : ℕ
  D : Sr2lnkrtTuAsTLFDat
  eTfr : Tfr ≤ sr2lnkrtTuAsWP6cTfrE PB B0 z h hb REP EDGE D + 500
  hnT : h.nT = z.nT
  hnbW : D.nbW ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E
  hnbN : D.nbN ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E
  hzE : z.nE ≤ nEd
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
  -- chain B (TT1b)
  Λ : Sr2lnkrexrL
  FV : Sr2lnkrexrF
  FT : Sr2lnkrexrF
  Tab : List ℕ
  Meta : List ℕ
  ks : ℕ → ℕ
  Dm : ℕ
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
  off : ℕ → ℕ
  pj : ℕ → ℕ
  AR : ℕ
  AV : ℕ
  AZ : ℕ
  AO : ℕ
  HR : ℕ
  HV : ℕ
  HZ : ℕ
  HO : ℕ
  POOL : ℕ
  nPJ : ℕ
  nPv : ℕ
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
  hnPJ : nPJ ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E
  hBQ : BQ ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E + 1
  hcR : h.nI * off h.nT ≤ z.totW * z.nI
  -- The inverse table has a separate certified budget. The old bound is
  -- still sufficient, and the concrete TP17 layout fits by reflexivity.
  hcZ : (numJ / nPJ + 1) * nPv ≤ max ((numJ + 1) * numI) z.nInv
  hcO : 1 * pj h.nT ≤ z.totJ
  -- IB uses the concrete prefix sum called at NU1P hT 8.
  eTib : Tib ≤ sr2lnkrtTuXfT (z.nT + 1) 500 + 10 * 3 + 20
  -- tail (TW2b)
  Ne : ℕ
  hNe : Ne ≤ nPos
  hplE : pl.nE ≤ nEd
  hplLm : pl.nLm ≤ z.nI
  hplG : pl.sig.nG ≤ nGb
  hplN : pl.sig.N ≤ nPos
  hFiIB : sr2lnkrtTuFiIB pl.lab h.nT ≤ nU
  Bn : ℕ
  hBn : Nat.log2 (sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E + Bn + 8 + 1) ≤ sr2lnkrtTuAsWP6c_Ysz Cn Eb Ke N sz
  hnl : pl.nlNb ≤ Bn
  hei : pl.ei.nb ≤ Bn
  hed : pl.ed.nb ≤ Bn
  hph : pl.ph.nb ≤ Bn
  hlo : pl.lo.nb ≤ Bn
  hlv : pl.lv'.nb ≤ Bn
  hox : pl.ox.nb ≤ Bn
  hst : pl.st.nb ≤ Bn
  htt : pl.tt.nb ≤ Bn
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
  -- back end (TP6 `_hFin`; `WP7_cost <= 100`)
  fl : List (ℕ × Expr)
  jsBe : List ℕ
  Tbe : ℕ
  eTfin : Tfin = sr2lnkrtTuAsTDPCost fl + (jsBe.length + 2 + Tbe)
  hfl : sr2lnkrtTuAsTDPCost fl ≤ 100
  hjs : jsBe.length ≤ 21
  hcF : 125 ≤ cF
  -- back-end counts (`BeCount`; `nI` is the back end's `numI`)
  hmE : mE ≤ nUb * capA
  hnE2 : nE2 ≤ nEd
  hmL : mL ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E
  hnT2 : nT2 ≤ z.nT
  hb8 : nI * ∑ τ ∈ Finset.range nT2, cJ τ ≤ numI * z.totJ
  hb9 : nI * nT2 ≤ numI * z.nT
  hb10 : ∑ τ ∈ Finset.range nT2, cR τ ≤ z.totW * z.nI
  hb11 : ∑ τ ∈ Finset.range nT2, cR τ * cJ τ ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E


/-- **`TM` of `Sr2lnkrtTuAsTP15Res`**, fully instantiated: `Zc = TP5Zc (C1+C3+C4) N E`, `Y1 = TP5Y N`, `Q0 = WP6Q0 Ysz`, `cP = ceil Ce + 20`, `cF >= 125`.
(`H.Tbe` is set to `sr2lnkrtTuBeT ..` by the assembler.) -/
theorem sr2lnkrtTuAsWP6c_timeBP {N Eb Cn Ke : ℕ} {E Ee : ℚ} {C1 C3 C4 : ℝ} {sz : sr2lnkrtTuAsWP6cSz}
    {Tld Ted c ne np cE dE sb nTg nF numJ nP Tpv Lfr Tfr Lb Tb Lib Tib PB B0 : ℕ} {z : Sr2lnkrtTuSz} {h : Sr2lnkrtTuHv}
    {numR' numJ' nPv' : ℕ} {pl : Sr2lnkrtTuTLPl numR' numJ' nPv'} {Tfin : ℕ}
    {nU nSE nSL numR numI nEd nEr nLv nCls nPos nGb nUb capA eRec cF mE nE2 mL nI nT2 : ℕ} {cR cJ : ℕ → ℕ}
    (H : Sr2lnkrtTuAsWP6cHypBP N Eb Cn Ke E Ee C1 C3 C4 sz Tld Ted c ne np cE dE sb nTg nF numJ nP Tpv Lfr Tfr Lb Tb Lib Tib PB B0 z h pl Tfin
      nU nSE nSL numR numI nEd nEr nLv nCls nPos nGb nUb capA eRec cF mE nE2 mL nI nT2 cR cJ) :
    Sr2lnkrtTuAsTP4Time (Tld + sr2lnkrtTuAsTP4Tpro nTg nF numJ nP Tpv + 3060) (Lfr + 2 + Tfr) ((Lb + 2 + Tb) + (Lib + 2 + Tib))
      (sr2lnkrtTuAsTMT PB h z B0 pl Tfin) Tfin H.Tbe
      ((sr2lnkrtTuAsTP5Zc (C1 + C3 + C4) N E + 1) * (sr2lnkrtTuAsTP5Y N * sr2lnkrtTuAsWP6Q0 (sr2lnkrtTuAsWP6c_Ysz Cn Eb Ke N sz)))
      (⌈H.Ce⌉₊ + 20) cF := by
  have hC : 0 ≤ C1 + C3 + C4 := by linarith [H.hC1, H.hC3, H.hC4]
  obtain ⟨c200, cnT1, cnT8, cn9, cnW, cnEr, cnLv, cnCls, cnR, cnRJ, cnJ2, cnJI, cnIT, cnIJ, cnEP, cnGP, cnUb, cnWI, cnWW, cnNW,
    cnTJ, cnInv, cnMK, cnU4, cnSE, cnSL, cnIJ2, cnEL⟩ := sr2lnkrtTuAsTP5_counts H.hN H.hE0 H.hC1 H.hC3 H.hC4 H.T
  have hLZ0 := sr2lnkrtTuAsTP5_logZ hC H.hN H.hE0 H.hEb H.hCn
  set Zb := sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E with hZb
  set Y := sr2lnkrtTuAsWP6c_Ysz Cn Eb Ke N sz with hY
  have hLZ : Nat.log 2 Zb + 1 ≤ sr2lnkrtTuAsWP6c_LZ Cn Eb N := hLZ0
  replace c200 : 200 ≤ Zb := c200
  replace cnT1 : z.nT + 1 ≤ Zb := cnT1
  replace cnT8 : 8 * z.nT + 1 ≤ Zb := cnT8
  replace cn9 : ∀ n, n ≤ nEd → 9 * n + 1 ≤ Zb := cn9
  replace cnW : ∀ n, n ≤ nEd → n * z.nW + 1 ≤ Zb := cnW
  replace cnJ2 : numJ + 1 + 1 ≤ Zb := cnJ2
  replace cnJI : (numJ + 1) * numI + 1 ≤ Zb := cnJI
  replace cnInv : z.nInv + 1 ≤ Zb := cnInv
  replace cnEP : ∀ n p, n ≤ nEd → p ≤ nPos → n * (p + 1) + 1 ≤ Zb := cnEP
  replace cnGP : ∀ g p, g ≤ nGb → p ≤ nPos → g * z.nT * (p + 1) + 1 ≤ Zb := cnGP
  replace cnWI : z.totW * z.nI + 1 ≤ Zb := cnWI
  replace cnWW : z.totW * z.nW + 1 ≤ Zb := cnWW
  replace cnNW : z.totN * z.nW + 1 ≤ Zb := cnNW
  replace cnTJ : z.totJ + 1 ≤ Zb := cnTJ
  replace cnMK : z.nMK + 1 ≤ Zb := cnMK
  replace cnU4 : 4 * nU + 1 ≤ Zb := cnU4
  replace cnEL : ∀ nE nLm, nE ≤ nEd → nLm ≤ z.nI → nE * nLm + 1 ≤ Zb := cnEL
  have g : ∀ {x : ℕ}, x ∈ sz.items → x ≤ Y := fun hx => sr2lnkrtTuAsWP6c_Ysz_ge hx
  have hLZY : 4 * sr2lnkrtTuAsWP6c_LZ Cn Eb N ≤ Y := sr2lnkrtTuAsWP6c_LZ_le
  have hLZ3 : 3 ≤ sr2lnkrtTuAsWP6c_LZ Cn Eb N := by unfold sr2lnkrtTuAsWP6c_LZ; omega
  have hlg : ∀ m, m ≤ 4 * Zb → Nat.log2 m ≤ Y := fun m hm =>
    (sr2lnkrtTuAsWP6c_log2_le (by omega) hm hLZ).trans (by omega)
  have hlog1 : Nat.log2 (Zb + 1) ≤ Y := hlg _ (by omega)
  have hlog8 : Nat.log2 (Zb + 8 + 1) ≤ Y := hlg _ (by omega)
  have sY : ∀ {x : ℕ}, x ≤ sz.tX → x ≤ Y := fun hx => hx.trans (g (by simp [sr2lnkrtTuAsWP6cSz.items]))
  -- front
  have hfr := sr2lnkrtTuAsWP6c_front PB B0 z h H.hb H.REP H.EDGE H.D (Zb := Zb) (Y := Y) hlog1 H.hnT (by omega) H.hnbW H.hnbN cnT1
    (by have := cn9 _ H.hzE; omega) (cnW _ H.hzE |> fun x => by omega) (by have := cnWW; rw [Nat.mul_comm]; omega)
    (by have := cnNW; rw [Nat.mul_comm]; omega) (by omega)
    (H.htX.trans (g (by simp [sr2lnkrtTuAsWP6cSz.items]))) (H.htK.trans (g (by simp [sr2lnkrtTuAsWP6cSz.items])))
    (H.htB.trans (g (by simp [sr2lnkrtTuAsWP6cSz.items]))) (H.htL.trans (g (by simp [sr2lnkrtTuAsWP6cSz.items])))
    (H.htK1.trans (g (by simp [sr2lnkrtTuAsWP6cSz.items]))) (H.htDw.trans (g (by simp [sr2lnkrtTuAsWP6cSz.items])))
    (H.htMkx.trans (g (by simp [sr2lnkrtTuAsWP6cSz.items]))) (H.htMkt.trans (g (by simp [sr2lnkrtTuAsWP6cSz.items])))
    (H.htR.trans (g (by simp [sr2lnkrtTuAsWP6cSz.items]))) (H.htN.trans (g (by simp [sr2lnkrtTuAsWP6cSz.items])))
    (H.htJ.trans (g (by simp [sr2lnkrtTuAsWP6cSz.items]))) (H.htWb.trans (g (by simp [sr2lnkrtTuAsWP6cSz.items])))
    (H.htNb.trans (g (by simp [sr2lnkrtTuAsWP6cSz.items])))
  -- chain B
  have hch := sr2lnkrtTuAsWP6c_chain H.Λ H.FV H.FT H.Tab H.Meta h H.ks H.Dm H.Rm H.Wm H.wm H.wmV H.nb H.BR H.FA H.FTl H.OTl H.wf H.BQ
    H.nbO H.off H.pj (AR := H.AR) (AV := H.AV) (AZ := H.AZ) (AO := H.AO) (HR := H.HR) (HV := H.HV) (HZ := H.HZ) (HO := H.HO)
    (PB := PB) (B0 := B0) (numJ := numJ) (nPJ := H.nPJ) (nPv := H.nPv) (POOL := H.POOL) H.hlR H.hlV H.hlO (Zb := Zb) (Y := Y) hlog1
    H.hB7 H.hB12 H.hnb H.hnbO (by rw [H.hnT]; omega) (by omega) H.hnPJ H.hBQ (by have := H.hcR; omega)
    (H.hcZ.trans (max_le (by omega) (by omega))) (by omega) (by have := H.hcO; omega)
  -- IB
  have hib := sr2lnkrtTuAsWP6c_prefix hlog1
    (H.hLib.trans (g (by simp [sr2lnkrtTuAsWP6cSz.items]))) cnT1 H.eTib
  -- tail
  have htm := sr2lnkrtTuAsWP6c_tmtB PB h z B0 pl Tfin (Zb := Zb) (Y := Y) (Ne := H.Ne) (qe := sz.qe) (Bn := H.Bn) H.hBn H.hnT H.hnl H.hei H.hed H.hph
    H.hlo H.hlv H.hox H.hst H.hsig H.htt H.hitmk H.hdSr (by omega) (by have := cn9 _ H.hplE; omega) (by rw [H.hnT]; omega)
    H.hZI1 H.hZI2 H.hZI3 H.hZI4 H.hZox H.hZst
    (by have := cnGP pl.sig.nG pl.sig.N H.hplG H.hplN; rw [H.hnT]; omega)
    (by rw [H.hnT]; omega) (by have := H.hFiIB; omega)
    (by have := cnEP _ _ H.hplE (H.hNe); omega)
    (by have := cn9 _ H.hplE; omega) (by have := cn9 _ H.hplE; omega)
    (by have := cnEL _ _ H.hplE H.hplLm; rw [Nat.mul_comm]; omega) (by omega)
    ((H.hsg).trans (g (by simp [sr2lnkrtTuAsWP6cSz.items]))) (g (by simp [sr2lnkrtTuAsWP6cSz.items])) H.hEg H.hEr H.hEn H.hEc
  -- prologue
  have hY3 : Y ≤ 3000 * (Y + 1) ^ 2 := sr2lnkrtTuAsWP6c_self_leB Y
  have hTpro := sr2lnkrtTuAsWP6_Tpro_le (nTg := nTg) (nF := nF) (numJ := numJ) (nP := nP) (Tpv := Tpv) (Y := Y)
    (hlg _ H.hnTg) (hlg _ H.hnF) (hlg _ (by omega)) (hlg _ H.hnP)
    ((H.hTpv.trans (g (by simp [sr2lnkrtTuAsWP6cSz.items]))).trans hY3)
  have hQ0 := sr2lnkrtTuAsWP6_Q0_ge Y
  have hTedA := sr2lnkrtTuAsWP6_Ted_abs hC H.hCe H.hN H.hE0 H.hTed (K := Ke) (Q0 := sr2lnkrtTuAsWP6Q0 Y)
    (sr2lnkrtTuAsWP6c_yk_le.trans hQ0.2.1)
  have hP := sr2lnkrtTuAsWP6_hP (c := c) (ne := ne) (np := np) (cE := cE) (dE := dE) (sb := sb) (Tpro := sr2lnkrtTuAsTP4Tpro nTg nF numJ nP Tpv)
    (Y := Y) (Zc := sr2lnkrtTuAsTP5Zc (C1 + C3 + C4) N E) (Y1 := sr2lnkrtTuAsTP5Y N) (ced := ⌈H.Ce⌉₊) (sr2lnkrtTuAsWP6_hY1 N) hTedA
    (H.hne.trans (g (by simp [sr2lnkrtTuAsWP6cSz.items]))) (H.hnp.trans (g (by simp [sr2lnkrtTuAsWP6cSz.items])))
    (H.hpe.trans (g (by simp [sr2lnkrtTuAsWP6cSz.items]))) hTpro
  have hP' : Tld + sr2lnkrtTuAsTP4Tpro nTg nF numJ nP Tpv + 3060 ≤
      (⌈H.Ce⌉₊ + 20) * ((sr2lnkrtTuAsTP5Zc (C1 + C3 + C4) N E + 1) * (sr2lnkrtTuAsTP5Y N * sr2lnkrtTuAsWP6Q0 Y)) := by
    have := H.hTld
    omega
  have hX1 : 1 ≤ (sr2lnkrtTuAsTP5Zc (C1 + C3 + C4) N E * sr2lnkrtTuAsTP5Y N + 1) * sr2lnkrtTuAsTP5Q0 Y := by
    have : 1 ≤ sr2lnkrtTuAsTP5Q0 Y := by have := hQ0.1; unfold sr2lnkrtTuAsWP6Q0 at this; omega
    exact Nat.mul_pos (by omega) this
  refine sr2lnkrtTuAsWP6c_TMP (sr2lnkrtTuAsWP6_hY1 N) hP' (H.hLfr.trans (g (by simp [sr2lnkrtTuAsWP6cSz.items])))
    (H.hLb.trans (g (by simp [sr2lnkrtTuAsWP6cSz.items]))) (sr2lnkrtTuAsWP6c_eTfrP H.eTfr hfr) (H.eTb.trans (le_trans (Nat.add_le_add hch (le_refl _)) (by rw [← Nat.add_mul]))) hib htm ?_
  have e := H.eTfin
  have h1 := H.hfl
  have h2 := H.hjs
  have h3 := H.hcF
  have h4 : cF ≤ cF * ((sr2lnkrtTuAsTP5Zc (C1 + C3 + C4) N E * sr2lnkrtTuAsTP5Y N + 1) * sr2lnkrtTuAsTP5Q0 Y) :=
    Nat.le_mul_of_pos_right _ hX1
  omega

/-- **`BC`** (`Sr2lnkrtTuAsTP4BeCount` at `Z = Zc * Y1`, `Q = WP6Q0 Ysz`) from the SZ9 count lines. -/

theorem sr2lnkrtTuAsWP6c_BCBP {N Eb Cn Ke : ℕ} {E Ee : ℚ} {C1 C3 C4 : ℝ} {sz : sr2lnkrtTuAsWP6cSz}
    {Tld Ted c ne np cE dE sb nTg nF numJ nP Tpv Lfr Tfr Lb Tb Lib Tib PB B0 : ℕ} {z : Sr2lnkrtTuSz} {h : Sr2lnkrtTuHv}
    {numR' numJ' nPv' : ℕ} {pl : Sr2lnkrtTuTLPl numR' numJ' nPv'} {Tfin : ℕ}
    {nU nSE nSL numR numI nEd nEr nLv nCls nPos nGb nUb capA eRec cF mE nE2 mL nI nT2 : ℕ} {cR cJ : ℕ → ℕ}
    (H : Sr2lnkrtTuAsWP6cHypBP N Eb Cn Ke E Ee C1 C3 C4 sz Tld Ted c ne np cE dE sb nTg nF numJ nP Tpv Lfr Tfr Lb Tb Lib Tib PB B0 z h pl Tfin
      nU nSE nSL numR numI nEd nEr nLv nCls nPos nGb nUb capA eRec cF mE nE2 mL nI nT2 cR cJ) :
    Sr2lnkrtTuAsTP4BeCount nU mE nSE nE2 mL nSL nI nT2 (sr2lnkrtTuAsTP5Zc (C1 + C3 + C4) N E * sr2lnkrtTuAsTP5Y N)
      (sr2lnkrtTuAsWP6Q0 (sr2lnkrtTuAsWP6c_Ysz Cn Eb Ke N sz)) cR cJ := by
  have hC : 0 ≤ C1 + C3 + C4 := by linarith [H.hC1, H.hC3, H.hC4]
  obtain ⟨c200, cnT1, cnT8, cn9, cnW, cnEr, cnLv, cnCls, cnR, cnRJ, cnJ2, cnJI, cnIT, cnIJ, cnEP, cnGP, cnUb, cnWI, cnWW, cnNW,
    cnTJ, cnInv, cnMK, cnU4, cnSE, cnSL, cnIJ2, cnEL⟩ := sr2lnkrtTuAsTP5_counts H.hN H.hE0 H.hC1 H.hC3 H.hC4 H.T
  have hQ0 := sr2lnkrtTuAsWP6_Q0_ge (sr2lnkrtTuAsWP6c_Ysz Cn Eb Ke N sz)
  have hLZY : 4 * sr2lnkrtTuAsWP6c_LZ Cn Eb N ≤ sr2lnkrtTuAsWP6c_Ysz Cn Eb Ke N sz := sr2lnkrtTuAsWP6c_LZ_le
  refine sr2lnkrtTuAsWP6_BC hC H.hN H.hE0 H.hEb H.hCn (by unfold sr2lnkrtTuAsWP6c_LZ at hLZY; omega)
    (by omega) ?_ (by omega) ?_ ?_ (by omega) ?_ ?_ ?_ ?_ ?_
  · have := cnUb _ H.hmE; omega
  · have := cn9 _ H.hnE2; omega
  · have := H.hmL; unfold sr2lnkrtTuAsWP6cZb at this; omega
  · have := H.hnT2; omega
  · have := H.hb8; omega
  · have := H.hb9; omega
  · have := H.hb10; omega
  · exact H.hb11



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
# BLDFIN e: `BldE3AtP` (`eTfr` with `+ 500`) and its `toHypBP`, `ASMZ_time_kappa_jBP`, `ASMGuard_time_jBP` (`ModSr2LayNestedKindRamTuAsASMBldRE2dP`)

Agent BLDFIN, 2026-12-25. New names only. `BldE3Ex`/`BldEDer` are reused unchanged (they do not mention `eTfr`).
| name | content |
|---|---|
| `Sr2lnkrtTuAsBldE3AtP` | `BldE3At` with `eTfr : Tfr <= WP6cTfrE .. + 500` |
| `Sr2lnkrtTuAsBldE3AtP.toHypBP` | `WP6cHypBP` |
| `ASMZ_time_kappa_jBP`, `ASMGuard_time_jBP` | the two time consequences at `WP6cHypBP` |
-/
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
namespace APSPResearch.Modular.SharedRows
open Light

structure Sr2lnkrtTuAsBldE3AtP (N Eb Cn Ke : ℕ) (E Ee : ℚ) (C1 C3 C4 : ℝ) (sz : sr2lnkrtTuAsWP6cSz)
    (Tld Ted c ne np cE dE sb nTg nF numJ nP Tpv Lfr Tfr Lb Tb Lib Tib PB B0 : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv)
    {numR' numJ' nPv' : ℕ} (pl : Sr2lnkrtTuTLPl numR' numJ' nPv') (Tfin : ℕ)
    (nU nSE nSL numR numI nEd nEr nLv nCls nPos nGb nUb capA eRec : ℕ) (cF : ℕ)
    (mE nE2 mL nI nT2 : ℕ) (cR cJ : ℕ → ℕ)  (D : Sr2lnkrtTuAsTLFDat) (Λ : Sr2lnkrexrL) (ks : ℕ → ℕ) (Dm : ℕ) (off pj : ℕ → ℕ) (nPJ nPv : ℕ) : Type where
  hb : ℕ
  REP : ℕ
  EDGE : ℕ
  eTfr : Tfr ≤ sr2lnkrtTuAsWP6cTfrE PB B0 z h hb REP EDGE D + 500
  hnbW : D.nbW ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E
  hnbN : D.nbN ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E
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
  hsg : sr2lnkrtTuTlSgMT2 pl.sig.Q pl.sig.tT pl.sig.tE pl.sig.tP ≤ sz.sg
  hEg : pl.eg.tb ≤ (nPos + 1) * sz.qe
  hEr : pl.er.tb ≤ (nPos + 1) * sz.qe
  hEn : pl.en.tb ≤ (nPos + 1) * sz.qe
  hEc : pl.ec.tb ≤ (nPos + 1) * sz.qe
  hmE : mE ≤ nUb * capA
  hmL : mL ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E
  hb11 : ∑ τ ∈ Finset.range nT2, cR τ * cJ τ ≤ sr2lnkrtTuAsWP6cZb (C1 + C3 + C4) N E


def Sr2lnkrtTuAsBldE3AtP.toHypBP {N Eb Cn Ke : ℕ} {E Ee : ℚ} {C1 C3 C4 : ℝ} {sz : sr2lnkrtTuAsWP6cSz} {Tld Ted c ne np cE dE sb nTg nF numJ nP Tpv Lfr Tfr Lb Tb Lib Tib PB B0 : ℕ} {z : Sr2lnkrtTuSz} {h : Sr2lnkrtTuHv} {numR' numJ' nPv' : ℕ} {pl : Sr2lnkrtTuTLPl numR' numJ' nPv'} {Tfin nU nSE nSL numR numI nEd nEr nLv nCls nPos nGb nUb capA eRec cF mE nE2 mL nI nT2 : ℕ} {cR cJ : ℕ → ℕ} {D : Sr2lnkrtTuAsTLFDat} {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ} {Dm : ℕ} {off pj : ℕ → ℕ} {nPJ nPv : ℕ}
    (a : Sr2lnkrtTuAsBldE3AtP N Eb Cn Ke E Ee C1 C3 C4 sz Tld Ted c ne np cE dE sb nTg nF numJ nP Tpv Lfr Tfr Lb Tb Lib Tib PB B0 z h pl Tfin nU nSE nSL numR numI nEd nEr nLv nCls nPos nGb nUb capA eRec cF mE nE2 mL nI nT2 cR cJ D Λ ks Dm off pj nPJ nPv)
    (x : Sr2lnkrtTuAsBldE3Ex N Eb Cn Ke E Ee C1 C3 C4 sz Tld Ted c ne np cE dE sb nTg nF numJ nP Tpv Lfr Tfr Lb Tb Lib Tib PB B0 z h pl Tfin nU nSE nSL numR numI nEd nEr nLv nCls nPos nGb nUb capA eRec cF mE nE2 mL nI nT2 cR cJ D Λ ks Dm off pj nPJ nPv)
    (d : Sr2lnkrtTuAsBldEDer N Eb Cn Ke E Ee C1 C3 C4 sz Tld Ted c ne np cE dE sb nTg nF numJ nP Tpv Lfr Tfr Lb Tb Lib Tib PB B0 z h pl Tfin nU nSE nSL numR numI nEd nEr nLv nCls nPos nGb nUb capA eRec cF mE nE2 mL nI nT2 cR cJ D Λ ks Dm off pj nPJ nPv) :
    Sr2lnkrtTuAsWP6cHypBP N Eb Cn Ke E Ee C1 C3 C4 sz Tld Ted c ne np cE dE sb nTg nF numJ nP Tpv Lfr Tfr Lb Tb Lib Tib PB B0 z h pl Tfin nU nSE nSL numR numI nEd nEr nLv nCls nPos nGb nUb capA eRec cF mE nE2 mL nI nT2 cR cJ where
  Bn := x.Bn
  hb := a.hb
  REP := a.REP
  EDGE := a.EDGE
  eTfr := a.eTfr
  hnbW := a.hnbW
  hnbN := a.hnbN
  htX := x.htX
  htK := x.htK
  htB := x.htB
  htL := x.htL
  htK1 := x.htK1
  htDw := x.htDw
  htMkx := x.htMkx
  htMkt := x.htMkt
  htR := x.htR
  htN := x.htN
  htJ := x.htJ
  htWb := x.htWb
  htNb := x.htNb
  FV := a.FV
  FT := a.FT
  Tab := a.Tab
  Meta := a.Meta
  Rm := a.Rm
  Wm := a.Wm
  wm := a.wm
  wmV := a.wmV
  nb := a.nb
  BR := a.BR
  FA := a.FA
  FTl := a.FTl
  OTl := a.OTl
  wf := a.wf
  BQ := a.BQ
  nbO := a.nbO
  AR := a.AR
  AV := a.AV
  AZ := a.AZ
  AO := a.AO
  HR := a.HR
  HV := a.HV
  HZ := a.HZ
  HO := a.HO
  POOL := a.POOL
  hvR := a.hvR
  hvV := a.hvV
  hvO := a.hvO
  hlR := a.hlR
  hlV := a.hlV
  hlO := a.hlO
  eTb := a.eTb
  hB7 := a.hB7
  hB12 := a.hB12
  hnb := a.hnb
  hnbO := a.hnbO
  hBQ := a.hBQ
  eTib := x.eTib
  Ne := nPos
  hBn := x.hBn
  hNe := le_rfl
  hnl := x.hnl
  hei := x.hei
  hed := x.hed
  hph := x.hph
  hlo := x.hlo
  hlv := x.hlv
  hox := x.hox
  hst := x.hst
  htt := x.htt
  hsig := x.hsig
  hitmk := x.hitmk
  hdSr := x.hdSr
  hZI1 := x.hZI1
  hZI2 := x.hZI2
  hZI3 := x.hZI3
  hZI4 := x.hZI4
  hZox := x.hZox
  hZst := x.hZst
  hsg := a.hsg
  hEg := a.hEg
  hEr := a.hEr
  hEn := a.hEn
  hEc := a.hEc
  hmE := a.hmE
  hmL := a.hmL
  hb11 := a.hb11
  D := D
  Λ := Λ
  ks := ks
  Dm := Dm
  off := off
  pj := pj
  nPJ := nPJ
  nPv := nPv
  hN := d.hN
  hE0 := d.hE0
  hEb := d.hEb
  hC1 := d.hC1
  hC3 := d.hC3
  hC4 := d.hC4
  hCn := d.hCn
  T := d.T
  Ce := d.Ce
  hCe := d.hCe
  hTed := d.hTed
  hTld := d.hTld
  hne := d.hne
  hnp := d.hnp
  hpe := d.hpe
  hTpv := d.hTpv
  hnTg := d.hnTg
  hnF := d.hnF
  hnP := d.hnP
  hLfr := d.hLfr
  hLb := d.hLb
  hLib := d.hLib
  hnT := d.hnT
  hzE := d.hzE
  hnPJ := d.hnPJ
  hcR := d.hcR
  hcZ := d.hcZ
  hcO := d.hcO
  hplE := d.hplE
  hplLm := d.hplLm
  hplG := d.hplG
  hplN := d.hplN
  hFiIB := d.hFiIB
  fl := d.fl
  jsBe := d.jsBe
  Tbe := d.Tbe
  eTfin := d.eTfin
  hfl := d.hfl
  hjs := d.hjs
  hcF := d.hcF
  hnE2 := d.hnE2
  hnT2 := d.hnT2
  hb8 := d.hb8
  hb9 := d.hb9
  hb10 := d.hb10



/-- `ASMZ_time_kappa_j` at the primed hypothesis. -/
theorem sr2lnkrtTuAsASMZ_time_kappa_jBP {N Eb Cn Ke : ℕ} {E Ee : ℚ} {C1 C3 C4 : ℝ} {sz : sr2lnkrtTuAsWP6cSz}
    {Tld Ted c ne np cE dE sb nTg nF numJ nP Tpv Lfr Tfr Lb Tb Lib Tib PB B0 : ℕ} {z : Sr2lnkrtTuSz} {h : Sr2lnkrtTuHv}
    {numR' numJ' nPv' : ℕ} {pl : Sr2lnkrtTuTLPl numR' numJ' nPv'} {Tfin : ℕ}
    {nU nSE nSL numR numI nEd nEr nLv nCls nPos nGb nUb capA eRec cF mE nE2 mL nI nT2 : ℕ} {cR cJ : ℕ → ℕ}
    (H : Sr2lnkrtTuAsWP6cHypBP N Eb Cn Ke E Ee C1 C3 C4 sz Tld Ted c ne np cE dE sb nTg nF numJ nP Tpv Lfr Tfr Lb Tb Lib Tib PB B0 z h pl Tfin
      nU nSE nSL numR numI nEd nEr nLv nCls nPos nGb nUb capA eRec cF mE nE2 mL nI nT2 cR cJ) (j : ℕ) {κ : ℕ}
    (hκ : κ ≤ 3060 + (j + 1) * 800000) :
    Sr2lnkrtTuAsTP4Time (Tld + sr2lnkrtTuAsTP4Tpro nTg nF numJ nP Tpv + κ) (Lfr + 2 + Tfr) ((Lb + 2 + Tb) + (Lib + 2 + Tib))
      (sr2lnkrtTuAsTMT PB h z B0 pl Tfin) Tfin H.Tbe
      ((sr2lnkrtTuAsTP5Zc (C1 + C3 + C4) N E + 1) * (sr2lnkrtTuAsTP5Y N * sr2lnkrtTuAsWP6Q0 (sr2lnkrtTuAsWP6c_Ysz Cn Eb Ke N sz)))
      (⌈H.Ce⌉₊ + 20 + (j + 1)) cF := by
  have hT := sr2lnkrtTuAsWP6c_timeBP H
  have hQ := sr2lnkrtTuAsWP6_Q0_ge (sr2lnkrtTuAsWP6c_Ysz Cn Eb Ke N sz)
  have hX := sr2lnkrtTuAsWP6_X0_ge (Zc := sr2lnkrtTuAsTP5Zc (C1 + C3 + C4) N E)
    (Q0 := sr2lnkrtTuAsWP6Q0 (sr2lnkrtTuAsWP6c_Ysz Cn Eb Ke N sz)) (sr2lnkrtTuAsWP6_hY1 N)
  have h8 : 800000 ≤ (sr2lnkrtTuAsTP5Zc (C1 + C3 + C4) N E + 1) * (sr2lnkrtTuAsTP5Y N * sr2lnkrtTuAsWP6Q0 (sr2lnkrtTuAsWP6c_Ysz Cn Eb Ke N sz)) := by
    omega
  have h9 := Nat.mul_le_mul_left (j + 1) h8
  refine sr2lnkrtTuAsASMZ_TM_bumpn (j + 1) hT ?_
  omega

theorem sr2lnkrtTuAsASMGuard_time_jBP {N Eb Cn Ke : ℕ} {E Ee : ℚ} {C1 C3 C4 : ℝ} {sz : sr2lnkrtTuAsWP6cSz}
    {Tld Ted c ne np cE dE sb nTg nF numJ nP Tpv Lfr Tfr Lb Tb Lib Tib PB B0 : ℕ} {z : Sr2lnkrtTuSz} {h : Sr2lnkrtTuHv}
    {numR' numJ' nPv' : ℕ} {pl : Sr2lnkrtTuTLPl numR' numJ' nPv'} {Tfin : ℕ}
    {nU nSE nSL numR numI nEd nEr nLv nCls nPos nGb nUb capA eRec cF mE nE2 mL nI nT2 : ℕ} {cR cJ : ℕ → ℕ}
    (H : Sr2lnkrtTuAsWP6cHypBP N Eb Cn Ke E Ee C1 C3 C4 sz Tld Ted c ne np cE dE sb nTg nF numJ nP Tpv Lfr Tfr Lb Tb Lib Tib PB B0 z h pl Tfin
      nU nSE nSL numR numI nEd nEr nLv nCls nPos nGb nUb capA eRec cF mE nE2 mL nI nT2 cR cJ) (e j : ℕ) (he : e ≤ j) :
    Sr2lnkrtTuAsTP4Time (Tld + 5 + sr2lnkrtTuAsTP4Tpro nTg nF numJ nP Tpv + e + 3180) (Lfr + 2 + Tfr) ((Lb + 2 + Tb) + (Lib + 2 + Tib))
      (sr2lnkrtTuAsTMT PB h z B0 pl Tfin) Tfin H.Tbe
      ((sr2lnkrtTuAsTP5Zc (C1 + C3 + C4) N E + 1) * (sr2lnkrtTuAsTP5Y N * sr2lnkrtTuAsWP6Q0 (sr2lnkrtTuAsWP6c_Ysz Cn Eb Ke N sz)))
      (⌈H.Ce⌉₊ + 21 + j) cF := by
  have := sr2lnkrtTuAsASMZ_time_kappa_jBP H j (κ := 3185 + e) (by omega)
  rw [show ⌈H.Ce⌉₊ + 20 + (j + 1) = ⌈H.Ce⌉₊ + 21 + j by omega,
    show Tld + sr2lnkrtTuAsTP4Tpro nTg nF numJ nP Tpv + (3185 + e) =
      Tld + 5 + sr2lnkrtTuAsTP4Tpro nTg nF numJ nP Tpv + e + 3180 by omega] at this
  exact this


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
# BLDFIN f: `BldRE3AtP` (the residual RE with `eTfr : Tfr <= TfrE + 500`) (`ModSr2LayNestedKindRamTuAsASMBldRE2eP`)

Agent BLDFIN, 2026-12-25. New names only (suffix `P`); `BldRE3Pin`, `bldRE3_ex`, `BldRE3ExC`, `bldRE_der` reused.
| name | content |
|---|---|
| `BldRE3AtCP` | `BldRE3AtC` at `BldE3AtP` |
| `bldRE3_hypP` | `WP6cHypBP` |
| `BldRE3AtP` | `hz`, `P`, `P3`, `a : BldRE3AtCP` (the repaired `RE`) |
| `bldRE3_BCP`, `_hY1P`, `_TM_cpyCP`, `_TM'P`, `_habsP`, `_fillP` | the four `BldRIRes` fields from `BldRE3AtP` |
-/
set_option autoImplicit false
set_option maxHeartbeats 16000000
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


abbrev BldRE3AtCP (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type :=
  Sr2lnkrtTuAsBldE3AtP I.N (sr2lnkrtTuAsWP4bEb L η) (sr2lnkrtTuAsWP4bCn L nc η) A.Ke (sr2lnkraE S L η I.N I.es)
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


def bldRE3_hypP (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hA : A.Good) (S0 : BldBStart I r μ' CLS nE nT)
    (P : BldREPin B H U Tl Dt hnc hη) (hz : BldESz A I) (P3 : BldRE3Pin I nE Dt)
    (a : BldRE3AtCP B H U Tl Dt hnc hη) (hKe : 2 ≤ A.Ke) (hN : bldRZ_NthKe L nc om η ≤ I.N) :=
  a.toHypBP (bldRE3_ex B H U Tl Dt hnc hη hset hF S0 P3 hKe hN) (bldRE_der B H U Tl Dt hnc hη hset hF hA S0 P hz)

/-- **THE ONE residual RE** (no false atom): `hz`, the 17 pins `P`, the 3 pins `P3`, the 51-field `a`. -/
structure BldRE3AtP (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) : Type where
  hz : BldESz A I
  P : BldREPin B H U Tl Dt hnc hη
  P3 : BldRE3Pin I nE Dt
  a : BldRE3AtCP B H U Tl Dt hnc hη

theorem bldRE3_BCP (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hA : A.Good) (S0 : BldBStart I r μ' CLS nE nT)
    (R : BldRE3AtP B H U Tl Dt hnc hη) (hKe : 2 ≤ A.Ke) (hN : bldRZ_NthKe L nc om η ≤ I.N) :
    Sr2lnkrtTuAsTP15BeCount Dt.nU Dt.mE Dt.nSE Dt.nE2 Dt.mL Dt.nSL Dt.nI Dt.nT2 (Dt.Zc * Dt.Y1) Dt.Q0 Dt.cR Dt.cJ := by
  rw [R.P.Zc, R.P.Y1, R.P.Q0]
  exact sr2lnkrtTuAsWP6c_BCBP (bldRE3_hypP B H U Tl Dt hnc hη hset hF hA S0 R.P R.hz R.P3 R.a hKe hN)

theorem bldRE3_hY1P (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η)
    (R : BldRE3AtP B H U Tl Dt hnc hη) : 1 ≤ Dt.Y1 :=
  bldRE_hY1 B H U Tl Dt hnc hη R.P

theorem bldRE3_TM_cpyCP (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hA : A.Good)
    (S0 : BldBStart I r μ' CLS nE nT) (P : BldREPin B H U Tl Dt hnc hη) (hz : BldESz A I)
    (P3 : BldRE3Pin I nE Dt) (a : BldRE3AtCP B H U Tl Dt hnc hη) (hKe : 2 ≤ A.Ke) (hN : bldRZ_NthKe L nc om η ≤ I.N) :
    Sr2lnkrtTuAsTP15Time ((I.Tld + 5) + sr2lnkrtTuAsTP4Tpro (I.split.nTag I.steps) (I.split.nFam I.steps) I.numJ I.nP I.pvTime + sr2lnkrtTuAsASMCpyC L nc om η + 3180) ((sr2lnkrtTuAsTP15JsFr (sr2lnkrtTuAsWP1c m) sr2lnkrtTuAsWP1jFR sr2lnkrtTuAsWP1jPOOL (sr2lnkrtTuAsWP1jPB m) (sr2lnkrtTuAsWP1K2 m) I.B0 I.RPGPh I.steps I.geo.Kc I.FR (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) I.PA I.numJ I.nP I.EDG I.POOL I.N nE CLS (I.split.nTag I.steps) (L.np - 1) (I.shape nE) (I.fullQ nE)).length + 2 + Dt.Tfr) (((sr2lnkrtTuAsTP15JsB (sr2lnkrtTuAsWP1c m) sr2lnkrtTuAsWP1jFR sr2lnkrtTuAsWP1jPOOL (sr2lnkrtTuAsWP1jPB m) (sr2lnkrtTuAsWP1K3 m) I.B0 I.RPGPh I.steps I.geo.Kc I.FR (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) I.PA I.numJ I.nP I.EDG I.POOL I.N nE CLS (I.split.nTag I.steps) (L.np - 1) (I.shape nE) (I.fullQ nE)).length + 2 + Dt.Tb) + ((sr2lnkrtTuAsWP1cJsIB (sr2lnkrtTuAsWP1c m) (sr2lnkrtTuAsWP1K3 m) (sr2lnkrtTuAsWP1jPB m)).length + 2 + Dt.Tib)) (sr2lnkrtTuAsTMT I.PB (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) (I.shape nE) I.B0 (bldRPpl B H U Dt) Dt.Tfin) Dt.Tfin (sr2lnkrtTuBeT Dt.nU Dt.mE Dt.nSE Dt.nE2 Dt.mL Dt.nSL Dt.nI Dt.cR Dt.cJ Dt.nT2) ((Dt.Zc + 1) * (Dt.Y1 * Dt.Q0)) Dt.cP Dt.cF := by
  rw [P.cP, P.Zc, P.Y1, P.Q0]
  exact sr2lnkrtTuAsASMGuard_time_jBP (bldRE3_hypP B H U Tl Dt hnc hη hset hF hA S0 P hz P3 a hKe hN) (sr2lnkrtTuAsASMCpyC L nc om η) (sr2lnkrtTuAsASMCpyC L nc om η) le_rfl

theorem bldRE3_TM'P (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hA : A.Good) (S0 : BldBStart I r μ' CLS nE nT)
    (R : BldRE3AtP B H U Tl Dt hnc hη) (hKe : 2 ≤ A.Ke) (hN : bldRZ_NthKe L nc om η ≤ I.N) :
    Sr2lnkrtTuAsTP15Time ((I.Tld + 5) + sr2lnkrtTuAsTP4Tpro (I.split.nTag I.steps) (I.split.nFam I.steps) I.numJ I.nP I.pvTime + sr2lnkrtTuAsASMCpyT (sr2lnkrtTuAsASMWideK L nc om η) (sr2lnkrmNp L.nb 0) + 3180) ((sr2lnkrtTuAsTP15JsFr (sr2lnkrtTuAsWP1c m) sr2lnkrtTuAsWP1jFR sr2lnkrtTuAsWP1jPOOL (sr2lnkrtTuAsWP1jPB m) (sr2lnkrtTuAsWP1K2 m) I.B0 I.RPGPh I.steps I.geo.Kc I.FR (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) I.PA I.numJ I.nP I.EDG I.POOL I.N nE CLS (I.split.nTag I.steps) (L.np - 1) (I.shape nE) (I.fullQ nE)).length + 2 + Dt.Tfr) (((sr2lnkrtTuAsTP15JsB (sr2lnkrtTuAsWP1c m) sr2lnkrtTuAsWP1jFR sr2lnkrtTuAsWP1jPOOL (sr2lnkrtTuAsWP1jPB m) (sr2lnkrtTuAsWP1K3 m) I.B0 I.RPGPh I.steps I.geo.Kc I.FR (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) I.PA I.numJ I.nP I.EDG I.POOL I.N nE CLS (I.split.nTag I.steps) (L.np - 1) (I.shape nE) (I.fullQ nE)).length + 2 + Dt.Tb) + ((sr2lnkrtTuAsWP1cJsIB (sr2lnkrtTuAsWP1c m) (sr2lnkrtTuAsWP1K3 m) (sr2lnkrtTuAsWP1jPB m)).length + 2 + Dt.Tib)) (sr2lnkrtTuAsTMT I.PB (I.bldRPh nE CLS (sr2lnkrtTuChAID I.B0 (I.shape nE))) (I.shape nE) I.B0 (bldRPpl B H U Dt) Dt.Tfin) Dt.Tfin (sr2lnkrtTuBeT Dt.nU Dt.mE Dt.nSE Dt.nE2 Dt.mL Dt.nSL Dt.nI Dt.cR Dt.cJ Dt.nT2) ((Dt.Zc + 1) * (Dt.Y1 * Dt.Q0)) Dt.cP Dt.cF :=
  bldRE3_TM_cpyCP B H U Tl Dt hnc hη hset hF hA S0 R.P R.hz R.P3 R.a hKe hN

theorem bldRE3_habsP (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : I.EdgeData μ' CLS nE nT)
    (Tl : Sr2lnkrtTuAsASMBldBTail D Ne') (Dt : Sr2lnkrtTuAsASMBldBData) (hnc : 0 < nc) (hη : 0 < η) (R : BldRE3AtP B H U Tl Dt hnc hη) :
    (Dt.cP + Dt.cF + 102648) * ((Dt.Zc + 1) * (Dt.Y1 * Dt.Q0)) ≤ (A.T 0 I.N I.es) :=
  bldRE_habs B H U Tl Dt hnc hη R.P



end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups: mask values in set-indicator form (`ModSr2LayNestedKindRamTuStBv`)

Prefix `sr2lnkrtTuStBv`. The instance values `hTv / hEv / hPv` of `sr2lnkrtTuStWb_hb`:
the builder value is `if decide (p ∈ nktTgt λ) then 1 else 0` (resp. `env κ`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section GeoBv

variable {L : Sr2LaySpec} {nc : ℕ} {hcap : Sr2lnksCaps L (sr2lnkpN L nc) nc} {om : Sr2lnkxOm L nc}
  {η : ℚ} {N : ℕ} {es : List ℕ}

local notation "Γ" => sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om
local notation "Z" => sr2lnkdSplitOf L (sr2lnkpN L nc) nc hcap η N es om

set_option maxHeartbeats 4000000 in
/-- The target-mask builder value in set-indicator form. -/
theorem sr2lnkrtTuStBv_t (t : ℕ) {rad : ℕ} (φ : Fin ((Z).nd t) → Fin rad) {lam : ℕ}
    {FT FF FI : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {wm : ℕ}
    (HH : Sr2lnkretxH (Z) FT FF FI Λ (Γ).ks wm) {WM0 WM1 : List ℕ}
    (hW0 : ∀ g < L.nb, WM0.getD g 0 = (Γ).fT g) (hW1 : ∀ g < L.nb, WM1.getD g 0 = (Γ).oT g)
    {dg : ℕ → ℕ} (hdg : ∀ i < (Z).nd t, dg i = Sr2lnkdSplit.dig φ i) {p : ℕ}
    (hp : p < (Γ).nktNPos t) :
    sr2lnkrtTuNxMkV (Γ).ks (Γ).nktW Λ.G (Γ).Kc p
      (sr2lnkrtTuNxTW0 (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) WM0 (Γ).nktW Λ.G (Γ).Kc
        ((Z).nTag t) ((Z).nFam t) ((Z).nBlk t) ((Z).tagIx t lam) ((Z).famIx t lam) dg p)
      (sr2lnkrtTuNxTW1 (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) WM1 FT Λ t (Γ).Kc (Γ).ks
        (Γ).nktW ((Z).tagIx t lam) p) =
      if decide (p ∈ (Γ).nktTgt ((Z).fp t φ) t lam) = true then 1 else 0 :=
  (sr2lnkrtTuBr_tval (hcap := hcap) (om := om) (η := η) (N := N) (es := es) t φ HH hW0 hW1 hdg hp).trans
    (sr2lnkrtTuBr_tgt_ite (Γ) t _ lam hp)

set_option maxHeartbeats 4000000 in
/-- The envelope-mask builder value in set-indicator form. -/
theorem sr2lnkrtTuStBv_e (t : ℕ) {rad : ℕ} (φ : Fin ((Z).nd t) → Fin rad) {κ : ℕ}
    (hZ : ∀ g, (Z).hi g ≤ (Γ).tg g ∧ (Z).yi g ≤ (Γ).ch g)
    (hb : ∀ g, (Z).bW g ≤ (Γ).fS g) (ho : ∀ g, (Z).oi g ≤ (Γ).oS g)
    (hκf : (Z).famIx t (sr2lnktMk (Z) t κ 0) = κ) (hκ : κ < (Z).nFam t)
    (hEE : (sr2lnktYOf (Z) t ((Z).fp t φ)).env κ = sr2lnktEnvF (Z) t ((Z).fp t φ) κ)
    {FT FF FI : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {wm : ℕ}
    (HH : Sr2lnkretxH (Z) FT FF FI Λ (Γ).ks wm) {WM0 WM1 HY : List ℕ}
    (hW0 : ∀ g < L.nb, WM0.getD g 0 = (Γ).fT g + (Z).bW g)
    (hW1 : ∀ g < L.nb, WM1.getD g 0 = (Γ).oT g + (Z).oi g)
    (hHY : ∀ g < L.nb, HY.getD (g * 2 + 1) 0 = (Z).yi g)
    {dg : ℕ → ℕ} (hdg : ∀ i < (Z).nd t, dg i = Sr2lnkdSplit.dig φ i) {p : ℕ}
    (hp : p < (Γ).nktNPos t) :
    sr2lnkrtTuNxMkV (Γ).ks (Γ).nktW Λ.G (Γ).Kc p
      (sr2lnkrtTuNxEW0 (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) WM0 (Γ).nktW Λ.G (Γ).Kc
        ((Z).nTag t) ((Z).nFam t) ((Z).nBlk t) κ dg p)
      (sr2lnkrtTuNxEW1 (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) WM1 HY FF Λ t (Γ).Kc (Γ).ks
        (Γ).nktW κ p) =
      if decide (p ∈ (sr2lnktYOf (Z) t ((Z).fp t φ)).env κ) = true then 1 else 0 :=
  (sr2lnkrtTuBr_eval (hcap := hcap) (om := om) (η := η) (N := N) (es := es) t φ hZ hb ho hκf hκ HH
    hW0 hW1 hHY hdg hp).trans (sr2lnkrtTuBr_env_ite (Γ) t _ (Z) hp hEE)

end GeoBv

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups chain A: the mask-value bridges (`ModSr2LayNestedKindRamTuChAInstB`)

Prefix `sr2lnkrtTuChAB`. **`sr2lnkrtTuChAB_tv`** / **`sr2lnkrtTuChAB_ev`**: the hypotheses `hTv hEv hPv` of the chain-A WB / NB / CR / CN / CJ stages
(`vT τ p = if T τ p then 1 else 0`, with the sets `T τ = nktTgt ..` / `E' τ = env κ`) from the builder values
(the `value` of `Sr2lnkrtTuChAMkT.rule4` / `.rule6` and `Sr2lnkrtTuChAMkE.rule4`), via `sr2lnkrtTuStBv_t` / `_e`.
The per-tuple label `lam τ` is determined by the columns: `xv τ = tagIx t (lam τ)`, `κv τ = famIx t (lam τ)` (for the P mask use the
columns `lv τ`, `k1 τ` and the label `lam' τ` whose tag / family they are).
-/

namespace APSPResearch.Modular.SharedRows

section GeoB

variable {L : Sr2LaySpec} {nc : ℕ} {hcap : Sr2lnksCaps L (sr2lnkpN L nc) nc} {om : Sr2lnkxOm L nc}
  {η : ℚ} {N : ℕ} {es : List ℕ}

local notation "Γ" => sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om
local notation "Z" => sr2lnkdSplitOf L (sr2lnkpN L nc) nc hcap η N es om

/-- **The T (and P) mask values** as set indicators, for every tuple `τ < m`. -/
theorem sr2lnkrtTuChAB_tv (t : ℕ) {rad : ℕ} (φ : Fin ((Z).nd t) → Fin rad)
    {FT FF FI : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {wm : ℕ}
    (HH : Sr2lnkretxH (Z) FT FF FI Λ (Γ).ks wm) {WM0 WM1 : List ℕ}
    (hW0 : ∀ g < L.nb, WM0.getD g 0 = (Γ).fT g) (hW1 : ∀ g < L.nb, WM1.getD g 0 = (Γ).oT g)
    {dg : ℕ → ℕ} (hdg : ∀ i < (Z).nd t, dg i = Sr2lnkdSplit.dig φ i)
    {m : ℕ} {xv κv lam : ℕ → ℕ}
    (hx : ∀ τ < m, xv τ = (Z).tagIx t (lam τ)) (hκ : ∀ τ < m, κv τ = (Z).famIx t (lam τ))
    {nT nF nB : ℕ} (hnT : nT = (Z).nTag t) (hnF : nF = (Z).nFam t) (hnB : nB = (Z).nBlk t)
    {vT : ℕ → ℕ → ℕ}
    (hv : ∀ τ < m, ∀ p, vT τ p = sr2lnkrtTuNxMkV (Γ).ks (Γ).nktW Λ.G (Γ).Kc p
      (sr2lnkrtTuNxTW0 (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) WM0 (Γ).nktW Λ.G (Γ).Kc nT nF nB (xv τ) (κv τ) dg p)
      (sr2lnkrtTuNxTW1 (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) WM1 FT Λ t (Γ).Kc (Γ).ks (Γ).nktW (xv τ) p)) :
    ∀ τ < m, ∀ p < (Γ).nktNPos t,
      vT τ p = if decide (p ∈ (Γ).nktTgt ((Z).fp t φ) t (lam τ)) = true then 1 else 0 := by
  intro τ hτ p hp
  subst hnT hnF hnB
  rw [hv τ hτ p, hx τ hτ, hκ τ hτ]
  exact sr2lnkrtTuStBv_t t φ HH hW0 hW1 hdg hp

/-- **The E mask values** as set indicators (`κ τ = κv τ` the family of the envelope). -/
theorem sr2lnkrtTuChAB_ev (t : ℕ) {rad : ℕ} (φ : Fin ((Z).nd t) → Fin rad)
    (hZ : ∀ g, (Z).hi g ≤ (Γ).tg g ∧ (Z).yi g ≤ (Γ).ch g)
    (hb : ∀ g, (Z).bW g ≤ (Γ).fS g) (ho : ∀ g, (Z).oi g ≤ (Γ).oS g)
    {FT FF FI : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {wm : ℕ}
    (HH : Sr2lnkretxH (Z) FT FF FI Λ (Γ).ks wm) {WM0 WM1 HY : List ℕ}
    (hW0 : ∀ g < L.nb, WM0.getD g 0 = (Γ).fT g + (Z).bW g)
    (hW1 : ∀ g < L.nb, WM1.getD g 0 = (Γ).oT g + (Z).oi g)
    (hHY : ∀ g < L.nb, HY.getD (g * 2 + 1) 0 = (Z).yi g)
    {dg : ℕ → ℕ} (hdg : ∀ i < (Z).nd t, dg i = Sr2lnkdSplit.dig φ i)
    {m : ℕ} {κv : ℕ → ℕ}
    (hκf : ∀ τ < m, (Z).famIx t (sr2lnktMk (Z) t (κv τ) 0) = κv τ) (hκ : ∀ τ < m, κv τ < (Z).nFam t)
    (hEE : ∀ τ < m, (sr2lnktYOf (Z) t ((Z).fp t φ)).env (κv τ) = sr2lnktEnvF (Z) t ((Z).fp t φ) (κv τ))
    {nT nF nB : ℕ} (hnT : nT = (Z).nTag t) (hnF : nF = (Z).nFam t) (hnB : nB = (Z).nBlk t)
    {vE : ℕ → ℕ → ℕ}
    (hv : ∀ τ < m, ∀ p, vE τ p = sr2lnkrtTuNxMkV (Γ).ks (Γ).nktW Λ.G (Γ).Kc p
      (sr2lnkrtTuNxEW0 (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) WM0 (Γ).nktW Λ.G (Γ).Kc nT nF nB (κv τ) dg p)
      (sr2lnkrtTuNxEW1 (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) WM1 HY FF Λ t (Γ).Kc (Γ).ks (Γ).nktW (κv τ) p)) :
    ∀ τ < m, ∀ p < (Γ).nktNPos t,
      vE τ p = if decide (p ∈ (sr2lnktYOf (Z) t ((Z).fp t φ)).env (κv τ)) = true then 1 else 0 := by
  intro τ hτ p hp
  subst hnT hnF hnB
  rw [hv τ hτ p]
  exact sr2lnkrtTuStBv_e t φ hZ hb ho (hκf τ hτ) (hκ τ hτ) (hEE τ hτ) HH hW0 hW1 hHY hdg hp

end GeoB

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
# ASM bucket T6, layer d: the value bridges `hvT hvE hvP` (`ModSr2LayNestedKindRamTuAsASMT6d`)

Prefix `sr2lnkrtTuAsASMT6`. For the concrete geometry `Γ = sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om` (as `ChAB_tv/_ev`).
`_hvT_of / _hvP_of / _hvE_of`: `pl.sig.vT/vP/vE τ p = builder value (UNPADDED Meta)` for `τ < nT`, `p < nktNPos t`, given
`pl.sig.vT = if NU5_sT ..` (NU5b tie), the ChAB premises (`HH hW0 hW1 hdg ..`) and `hrep : ∀ τ < nT, TLBRep .. qf τ` (representative of every tuple).
The padded form (`Meta ++ Pad`) of Hyp follows with `sr2lnkrtTuAsASMT2_hvT_pad/_hvE_pad` (T2c).
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 8000000

namespace APSPResearch.Modular.SharedRows

open Light

section GeoB

variable {L : Sr2LaySpec} {nc : ℕ} {hcap : Sr2lnksCaps L (sr2lnkpN L nc) nc} {om : Sr2lnkxOm L nc}
  {η : ℚ} {N : ℕ} {es : List ℕ}

local notation "Γ" => sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om
local notation "Z" => sr2lnkdSplitOf L (sr2lnkpN L nc) nc hcap η N es om

variable {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
  (F : Sr2lcFrame numR numJ nPv) (lst : List (Sr2lcEdge numR numJ nPv)) (qf : ℕ → ℕ) (pIn pOut nP : ℕ)

/-- **`hvT`** (T mask): the builder value at tuple `τ` is the stage value `if sT`. -/
theorem sr2lnkrtTuAsASMT6_hvT_of (t : ℕ) {rad : ℕ} (φ : Fin ((Z).nd t) → Fin rad)
    {FT FF FI : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {wm : ℕ}
    (HH : Sr2lnkretxH (Z) FT FF FI Λ (Γ).ks wm) {WM0 WM1 : List ℕ}
    (hW0 : ∀ g < L.nb, WM0.getD g 0 = (Γ).fT g) (hW1 : ∀ g < L.nb, WM1.getD g 0 = (Γ).oT g)
    {dg : ℕ → ℕ} (hdg : ∀ i < (Z).nd t, dg i = Sr2lnkdSplit.dig φ i)
    {nT nF nB : ℕ} (hnT : nT = (Z).nTag t) (hnF : nF = (Z).nFam t) (hnB : nB = (Z).nBlk t)
    {m : ℕ} (hrep : ∀ τ < m, sr2lnkrtTuAsTLBRep (Z) t ((Z).fp t φ) inst π F lst pIn pOut nP qf τ)
    {vT : ℕ → ℕ → ℕ}
    (hvs : ∀ τ p, vT τ p = if sr2lnkrtTuAsNU5_sT (Z) t ((Z).fp t φ) inst π F lst qf τ p then 1 else 0) :
    ∀ τ < m, ∀ p < (Γ).nktNPos t, vT τ p = sr2lnkrtTuNxMkV (Γ).ks (Γ).nktW Λ.G (Γ).Kc p
      (sr2lnkrtTuNxTW0 (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) WM0 (Γ).nktW Λ.G (Γ).Kc nT nF nB
        (sr2lnkrtTuAsTLBXv (Z) t lst qf τ) (sr2lnkrtTuAsTLBKv (Z) t lst qf τ) dg p)
      (sr2lnkrtTuNxTW1 (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) WM1 FT Λ t (Γ).Kc (Γ).ks (Γ).nktW
        (sr2lnkrtTuAsTLBXv (Z) t lst qf τ) p) := by
  intro τ hτ p hp
  have hB := sr2lnkrtTuChAB_tv t φ HH hW0 hW1 hdg
    (m := m) (xv := sr2lnkrtTuAsTLBXv (Z) t lst qf) (κv := sr2lnkrtTuAsTLBKv (Z) t lst qf)
    (lam := fun τ => (Γ).tag t (sr2lnkrtTuAsTLBA lst qf τ))
    (fun τ _ => by unfold sr2lnkrtTuAsTLBXv; rw [sr2lnkrtEdW5_tx_tag])
    (fun τ _ => by unfold sr2lnkrtTuAsTLBKv; rw [sr2lnkrtEdW5_fx_tag])
    hnT hnF hnB (vT := fun τ p => sr2lnkrtTuNxMkV (Γ).ks (Γ).nktW Λ.G (Γ).Kc p
      (sr2lnkrtTuNxTW0 (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) WM0 (Γ).nktW Λ.G (Γ).Kc nT nF nB
        (sr2lnkrtTuAsTLBXv (Z) t lst qf τ) (sr2lnkrtTuAsTLBKv (Z) t lst qf τ) dg p)
      (sr2lnkrtTuNxTW1 (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) WM1 FT Λ t (Γ).Kc (Γ).ks (Γ).nktW
        (sr2lnkrtTuAsTLBXv (Z) t lst qf τ) p))
    (fun _ _ _ => rfl) τ hτ p hp
  rw [hvs]
  refine Eq.trans ?_ hB.symm
  obtain ⟨x, hx, hTr⟩ := sr2lnkrtTuAsTLB_tr_eq (hrep τ hτ)
  have hk : (sr2lnktEdgeT Γ t ((Z).fp t φ) (sr2lnktYOf (Z) t ((Z).fp t φ)) π x).2.2.1 =
      if (sr2lnktEdgeT Γ t ((Z).fp t φ) (sr2lnktYOf (Z) t ((Z).fp t φ)) π x).1 then
        (Z).famIx t ((Γ).tag t (sr2lnkrtTuAsTLBA lst qf τ)) else (Γ).tag t (sr2lnkrtTuAsTLBA lst qf τ) :=
    sr2lnkrtTuAsTLB_k hx
  have hbb : sr2lnkrtTuAsTQbb (Z) t ((Z).fp t φ) inst π F τ = (sr2lnktEdgeT Γ t ((Z).fp t φ) (sr2lnktYOf (Z) t ((Z).fp t φ)) π x).1 := by
    unfold sr2lnkrtTuAsTQbb; rw [hTr]
  unfold sr2lnkrtTuAsNU5_sT
  rw [hbb]
  cases hb : (sr2lnktEdgeT Γ t ((Z).fp t φ) (sr2lnktYOf (Z) t ((Z).fp t φ)) π x).1
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold sr2lnkrtTuAsTQT
    rw [hTr, hk, hb]
    simp
  · simp

/-- **`hvP`** (P mask, `xv κv := lv k1`). -/
theorem sr2lnkrtTuAsASMT6_hvP_of (t : ℕ) {rad : ℕ} (φ : Fin ((Z).nd t) → Fin rad)
    {FT FF FI : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {wm : ℕ}
    (HH : Sr2lnkretxH (Z) FT FF FI Λ (Γ).ks wm) {WM0 WM1 : List ℕ}
    (hW0 : ∀ g < L.nb, WM0.getD g 0 = (Γ).fT g) (hW1 : ∀ g < L.nb, WM1.getD g 0 = (Γ).oT g)
    {dg : ℕ → ℕ} (hdg : ∀ i < (Z).nd t, dg i = Sr2lnkdSplit.dig φ i)
    {nT nF nB : ℕ} (hnT : nT = (Z).nTag t) (hnF : nF = (Z).nFam t) (hnB : nB = (Z).nBlk t)
    {m : ℕ} (hrep : ∀ τ < m, sr2lnkrtTuAsTLBRep (Z) t ((Z).fp t φ) inst π F lst pIn pOut nP qf τ)
    {vP : ℕ → ℕ → ℕ}
    (hvs : ∀ τ p, vP τ p = if sr2lnkrtTuAsTQP (Z) t ((Z).fp t φ) inst π F τ p then 1 else 0) :
    ∀ τ < m, ∀ p < (Γ).nktNPos t, vP τ p = sr2lnkrtTuNxMkV (Γ).ks (Γ).nktW Λ.G (Γ).Kc p
      (sr2lnkrtTuNxTW0 (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) WM0 (Γ).nktW Λ.G (Γ).Kc nT nF nB
        (sr2lnkrtTuAsTLBLv (Z) t π lst qf τ) (sr2lnkrtTuAsTLBK1 (Z) t π lst qf τ) dg p)
      (sr2lnkrtTuNxTW1 (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) WM1 FT Λ t (Γ).Kc (Γ).ks (Γ).nktW
        (sr2lnkrtTuAsTLBLv (Z) t π lst qf τ) p) := by
  intro τ hτ p hp
  have hB := sr2lnkrtTuChAB_tv t φ HH hW0 hW1 hdg
    (m := m) (xv := sr2lnkrtTuAsTLBLv (Z) t π lst qf) (κv := sr2lnkrtTuAsTLBK1 (Z) t π lst qf)
    (lam := fun τ => (Γ).tag t (sr2lnkrtTuAsTLBA1 π lst qf τ))
    (fun τ _ => by unfold sr2lnkrtTuAsTLBLv; rw [sr2lnkrtEdW5_tx_tag])
    (fun τ _ => by unfold sr2lnkrtTuAsTLBK1; rw [sr2lnkrtEdW5_fx_tag])
    hnT hnF hnB (vT := fun τ p => sr2lnkrtTuNxMkV (Γ).ks (Γ).nktW Λ.G (Γ).Kc p
      (sr2lnkrtTuNxTW0 (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) WM0 (Γ).nktW Λ.G (Γ).Kc nT nF nB
        (sr2lnkrtTuAsTLBLv (Z) t π lst qf τ) (sr2lnkrtTuAsTLBK1 (Z) t π lst qf τ) dg p)
      (sr2lnkrtTuNxTW1 (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) WM1 FT Λ t (Γ).Kc (Γ).ks (Γ).nktW
        (sr2lnkrtTuAsTLBLv (Z) t π lst qf τ) p))
    (fun _ _ _ => rfl) τ hτ p hp
  rw [hvs]
  refine Eq.trans ?_ hB.symm
  obtain ⟨x, hx, hTr⟩ := sr2lnkrtTuAsTLB_tr_eq (hrep τ hτ)
  have hl : (sr2lnktEdgeT Γ t ((Z).fp t φ) (sr2lnktYOf (Z) t ((Z).fp t φ)) π x).2.1 =
      (Γ).tag t (sr2lnkrtTuAsTLBA1 π lst qf τ) := sr2lnkrtTuAsTLB_l hx
  unfold sr2lnkrtTuAsTQP
  rw [hTr, hl]

/-- **`hvE`** (E mask). -/
theorem sr2lnkrtTuAsASMT6_hvE_of (t : ℕ) {rad : ℕ} (φ : Fin ((Z).nd t) → Fin rad)
    (hZ : ∀ g, (Z).hi g ≤ (Γ).tg g ∧ (Z).yi g ≤ (Γ).ch g)
    (hb : ∀ g, (Z).bW g ≤ (Γ).fS g) (ho : ∀ g, (Z).oi g ≤ (Γ).oS g)
    (hE2 : Sr2lnkteTwo (Z) t ((Z).fp t φ))
    {FT FF FI : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {wm : ℕ}
    (HH : Sr2lnkretxH (Z) FT FF FI Λ (Γ).ks wm) {WM0 WM1 HY : List ℕ}
    (hW0 : ∀ g < L.nb, WM0.getD g 0 = (Γ).fT g + (Z).bW g)
    (hW1 : ∀ g < L.nb, WM1.getD g 0 = (Γ).oT g + (Z).oi g)
    (hHY : ∀ g < L.nb, HY.getD (g * 2 + 1) 0 = (Z).yi g)
    {dg : ℕ → ℕ} (hdg : ∀ i < (Z).nd t, dg i = Sr2lnkdSplit.dig φ i)
    {nT nF nB : ℕ} (hnT : nT = (Z).nTag t) (hnF : nF = (Z).nFam t) (hnB : nB = (Z).nBlk t)
    {m : ℕ} (hrep : ∀ τ < m, sr2lnkrtTuAsTLBRep (Z) t ((Z).fp t φ) inst π F lst pIn pOut nP qf τ)
    {vE : ℕ → ℕ → ℕ}
    (hvs : ∀ τ p, vE τ p = if sr2lnkrtTuAsNU5_sE (Z) t ((Z).fp t φ) inst π F lst qf τ p then 1 else 0) :
    ∀ τ < m, ∀ p < (Γ).nktNPos t, vE τ p = sr2lnkrtTuNxMkV (Γ).ks (Γ).nktW Λ.G (Γ).Kc p
      (sr2lnkrtTuNxEW0 (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) WM0 (Γ).nktW Λ.G (Γ).Kc nT nF nB
        (sr2lnkrtTuAsTLBKv (Z) t lst qf τ) dg p)
      (sr2lnkrtTuNxEW1 (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) WM1 HY FF Λ t (Γ).Kc (Γ).ks (Γ).nktW
        (sr2lnkrtTuAsTLBKv (Z) t lst qf τ) p) := by
  intro τ hτ p hp
  have hok := sr2lnkt_yOf_ok (t := t) hZ ((Z).fp t φ)
  have hB := sr2lnkrtTuChAB_ev t φ hZ hb ho HH hW0 hW1 hHY hdg
    (m := m) (κv := sr2lnkrtTuAsTLBKv (Z) t lst qf)
    (fun τ _ => by
      unfold sr2lnkrtTuAsTLBKv
      exact sr2lnkretg_fam_mk (Y := Z) hZ (sr2lnkec_famIx_lt (Z) t _) 0)
    (fun τ _ => sr2lnkec_famIx_lt (Z) t _)
    (fun τ _ => by
      unfold sr2lnkrtTuAsTLBKv
      rw [← sr2lnkrtEdW5_fx_tag (Z) t (sr2lnkrtTuAsTLBA lst qf τ)]
      exact sr2lnkte_env_eq (Z) t ((Z).fp t φ) hZ hE2 _)
    hnT hnF hnB (vE := fun τ p => sr2lnkrtTuNxMkV (Γ).ks (Γ).nktW Λ.G (Γ).Kc p
      (sr2lnkrtTuNxEW0 (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) WM0 (Γ).nktW Λ.G (Γ).Kc nT nF nB
        (sr2lnkrtTuAsTLBKv (Z) t lst qf τ) dg p)
      (sr2lnkrtTuNxEW1 (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) WM1 HY FF Λ t (Γ).Kc (Γ).ks (Γ).nktW
        (sr2lnkrtTuAsTLBKv (Z) t lst qf τ) p))
    (fun _ _ _ => rfl) τ hτ p hp
  rw [hvs]
  refine Eq.trans ?_ hB.symm
  obtain ⟨x, hx, hTr⟩ := sr2lnkrtTuAsTLB_tr_eq (hrep τ hτ)
  have hk : (sr2lnktEdgeT Γ t ((Z).fp t φ) (sr2lnktYOf (Z) t ((Z).fp t φ)) π x).2.2.1 =
      if (sr2lnktEdgeT Γ t ((Z).fp t φ) (sr2lnktYOf (Z) t ((Z).fp t φ)) π x).1 then
        (Z).famIx t ((Γ).tag t (sr2lnkrtTuAsTLBA lst qf τ)) else (Γ).tag t (sr2lnkrtTuAsTLBA lst qf τ) :=
    sr2lnkrtTuAsTLB_k hx
  have hbb : sr2lnkrtTuAsTQbb (Z) t ((Z).fp t φ) inst π F τ = (sr2lnktEdgeT Γ t ((Z).fp t φ) (sr2lnktYOf (Z) t ((Z).fp t φ)) π x).1 := by
    unfold sr2lnkrtTuAsTQbb; rw [hTr]
  have hK : sr2lnkrtTuAsTLBKv (Z) t lst qf τ = (Z).famIx t ((Γ).tag t (sr2lnkrtTuAsTLBA lst qf τ)) := by
    unfold sr2lnkrtTuAsTLBKv; rw [sr2lnkrtEdW5_fx_tag]
  unfold sr2lnkrtTuAsNU5_sE
  rw [hbb, hK]
  cases hb' : (sr2lnktEdgeT Γ t ((Z).fp t φ) (sr2lnktYOf (Z) t ((Z).fp t φ)) π x).1
  · simp
  · simp only [↓reduceIte]
    unfold sr2lnkrtTuAsTQE
    rw [hTr, hk, hb']
    simp

end GeoB

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDLOC a: locality / transport lemmas for the saved-memory class (`ModSr2LayNestedKindRamTuAsASMBldLOCa`)

Agent BLDLOC, 2026-12-24. Backups `/tmp/asmBLDLOCbak/`. Names `bldLOC_*`, `BldLOC*`.
Setting: `saved Mfr C E lam nl μ0` gives `μ1'` with `Mfr μ1'` and `μ0 x = μ1' x` for `x < C ∨ E ≤ x`
(`C = ChAE`, `E = liveEnd`). All stage records of `BldGMu2`/`TP14Stg` use `Ext PB D B0 C μ0 μ` (class of memories
equal to `μ0` off `[B0, C)`), so the two classes (`μ0`, `μ1'`) differ exactly on `[C, E)`.
## TABLE
| item | statement | status |
|---|---|---|
| `BldLOCAgree C E μ μ'` / `BldLOCIns C E Q` | agreement off `[C,E)` / `Q` insensitive to `[C,E)` | def |
| `bldLOC_ctx` | `Ctx .. C μ1' → Ctx ..
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light

def BldLOCAgree (C E : ℕ) (μ μ' : ℕ → ℤ) : Prop := ∀ x, x < C ∨ E ≤ x → μ x = μ' x

def BldLOCIns (C E : ℕ) (Q : (ℕ → ℤ) → Prop) : Prop :=
  ∀ μ μ', BldLOCAgree C E μ μ' → Q μ → Q μ'

theorem BldLOCAgree.symm {C E : ℕ} {μ μ' : ℕ → ℤ} (h : BldLOCAgree C E μ μ') : BldLOCAgree C E μ' μ :=
  fun x hx => (h x hx).symm










end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDLOC b: `TP14Stg` (R0, R1 of `BldGMu2`) transported from `μ1'` to the saved `μ0` (`ModSr2LayNestedKindRamTuAsASMBldLOCb`)

Agent BLDLOC, 2026-12-24. Backups `/tmp/asmBLDLOCbak/`.
## TABLE (the 30 fields of `TP14Stg`, which mention `μ0`?)
| field(s) | reads of `μ0` | transport |
|---|---|---|
| `CD` (data `jf af a1f` + bounds) | `src : ColSrc` reads cells `EDGE+5q+{2,4}`, `POOL+jf i` | `bldLOC_colSrc`; hyp `BldLOCCols` (cells `< C ∨ E <=`; true: `liveEnd < EDG`, pool `< B0`) |
| `hcx hck hcb hcl hc1` (`TLFHcol`) | none (`ν` quantified, no `μ0`) | unchanged |
| `hxZ .. h1Z, VR VN VJ hVR hVN hVJ, hcrZ .. hsJ` | none | unchanged |
| `hbR hbN hbJ` | `∀ μ, Ext μ0 μ → ∀ done ⊇ pre, CHolds μ done → PfQ .. μ` | `bldLOC_forall_done` + FOOTPRINT hyp `BldLOCIns C E (PfQ ..)` (3, per `qf hv`) and `pre` tables `<= C` |
Output `bldLOC_stg`: `TP14Stg .. μ1' .. → TP14Stg .. μ0 ..` (same data fields). Residual hypotheses are exactly the 3 `BldLOCIns` + `BldLOCCols` + `hpre`.
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace APSPResearch.Modular.SharedRows
open Light

/-- The cells read by `ColSrc` lie off `[C, E)`. -/
def BldLOCCols (C E : ℕ) (h : Sr2lnkrtTuHv) (qf jf : ℕ → ℕ) : Prop :=
  (∀ i < h.nT, h.EDGE + (qf i * 5 + 2) < C ∨ E ≤ h.EDGE + (qf i * 5 + 2)) ∧
  (∀ i < h.nT, h.EDGE + (qf i * 5 + 4) < C ∨ E ≤ h.EDGE + (qf i * 5 + 4)) ∧
  (∀ i < h.nT, h.POOL + jf i < C ∨ E ≤ h.POOL + jf i)


section
variable {lim : Limits} {S Zb PB D B0 EE C E : ℕ} {μ0 μ1 : ℕ → ℤ} {zz : Sr2lnkrtTuSz}
    {P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR : ℕ} {ex : ℕ → ℕ} {tau : ℕ → ℕ} {Q : Sr2lnkrtTuAsTLFDat}
    {sp : Sr2lnkrtTuAsHSpec} {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ}

/-- **Footprint bundle of one stage record** (the residual of `bldLOC_stg`). -/
structure BldLOCStgFoot (lim : Limits) (S Zb PB D B0 EE C E : ℕ) (zz : Sr2lnkrtTuSz)
    (P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR : ℕ) (ex : ℕ → ℕ) (tau : ℕ → ℕ) (Q : Sr2lnkrtTuAsTLFDat)
    (sp : Sr2lnkrtTuAsHSpec) (Λ : Sr2lnkrexrL) (ks : ℕ → ℕ) {μ1 : ℕ → ℤ}
    (R : Sr2lnkrtTuAsTP14Stg lim S Zb PB D B0 EE μ1 zz P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex tau Q sp Λ ks) : Prop where
  hcol : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf),
      BldLOCCols C E (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 zz P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) qf (R.CD qf hv).jf
  hpre : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf) k, ∀ t ∈ sr2lnkrtTuAsTLFIPre B0 zz Q qf k, t.1 + t.2.1 ≤ C
  hIR : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), BldLOCIns C E (fun μ =>
      Sr2lnkrtTuPfQ PB D (sr2lnkrtTuChACR B0 zz) zz.nT B0 sr2lnkrtTuLayK
        (sr2lnkrtTuHvf (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 zz P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (sr2lnkrtTuChAID B0 zz) zz.nT 1) μ zz.nT 1
        (fun c => c) (fun τ => [Q.xv qf τ, Q.κv qf τ, Q.bv qf τ, Q.lv qf τ, sr2lnkrtTuLayDWE B0 zz + qf τ * zz.nW, Q.k1 qf τ])
        fun ν τ ρ f env => Sr2lnkrexG lim.word lim.space PB D ν sp.fx.cr env (R.VR qf τ ρ f) Q.tR)
  hIN : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), BldLOCIns C E (fun μ =>
      Sr2lnkrtTuPfQ PB D (sr2lnkrtTuChACN B0 zz) zz.nT B0 sr2lnkrtTuLayK
        (sr2lnkrtTuHvf (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 zz P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (sr2lnkrtTuChAID B0 zz) zz.nT 1) μ zz.nT 1
        (fun c => c) (fun τ => [Q.xv qf τ, Q.κv qf τ, Q.bv qf τ, Q.lv qf τ, sr2lnkrtTuLayDWE B0 zz + qf τ * zz.nW, Q.k1 qf τ])
        fun ν τ ρ f env => Sr2lnkrexG lim.word lim.space PB D ν sp.fx.cn env (R.VN qf τ ρ f) Q.tN)
  hIJ : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), BldLOCIns C E (fun μ =>
      Sr2lnkrtTuPfQ PB D (sr2lnkrtTuChACJ B0 zz) zz.nT B0 sr2lnkrtTuLayK
        (sr2lnkrtTuHvf (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 zz P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (sr2lnkrtTuChAID B0 zz) zz.nT 1) μ zz.nT 1
        (fun c => c) (fun τ => [Q.xv qf τ, Q.κv qf τ, Q.bv qf τ, Q.lv qf τ, sr2lnkrtTuLayDWE B0 zz + qf τ * zz.nW, Q.k1 qf τ])
        fun ν τ ρ f env => Sr2lnkrexG lim.word lim.space PB D ν sp.fx.cj env (R.VJ qf τ ρ f) Q.tJ)


end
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
# Hub planner core, stage B top: arithmetic (`ModSr2Hub2PlanQCoreBTopArith`)

Prefix `sr2h2qcbd`. Meets-free numeric lemmas for the need, the extent and the time:
* `sr2h2qcbd_pb2`, `sr2h2qcbd_pb6`: the `polyBound` of a callee need at `[n, nSub]` resp.
  `[n, nSub, n, n, n, q]` (`nSub ≤ 64 n`) is at most `polyBound (s + 7k) (6k) [n, q, K]`;
* `sr2h2qcbd_exp2`: `n² ≤ 4 · srExpSizeExact n 2`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qcbd_pbX (n q K : ℕ) :
    (([n, q, K].map (· + 1)).prod) = (n + 1) * ((q + 1) * (K + 1)) := by
  simp

theorem sr2h2qcbd_pb2 (s k n q K nSub : ℕ) (h : nSub ≤ 64 * n) :
    polyBound s k [n, nSub] ≤ polyBound (s + 7 * k) (6 * k) [n, q, K] := by
  unfold polyBound
  rw [sr2h2qcbd_pbX]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  set X := (n + 1) * ((q + 1) * (K + 1)) with hX
  have h1 : 1 ≤ X := Nat.one_le_iff_ne_zero.2 (by positivity)
  clear_value X
  have h2 : (n + 1) * (nSub + 1) ≤ 128 * X ^ 6 := by
    have a1 : n + 1 ≤ X := by
      rw [hX]; exact Nat.le_mul_of_pos_right _ (by positivity)
    have a2 : nSub + 1 ≤ 65 * X := by nlinarith
    calc (n + 1) * (nSub + 1) ≤ X * (65 * X) := Nat.mul_le_mul a1 a2
      _ = 65 * X ^ 2 := by ring
      _ ≤ 65 * X ^ 6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1 (by norm_num))
      _ ≤ 128 * X ^ 6 := Nat.mul_le_mul_right _ (by norm_num)
  exact sr2pk_pow_le (a := 7) h2

theorem sr2h2qcbd_pb6 (s k n q K nSub : ℕ) (h : nSub ≤ 64 * n) :
    polyBound s k [n, nSub, n, n, n, q] ≤ polyBound (s + 7 * k) (6 * k) [n, q, K] := by
  unfold polyBound
  rw [sr2h2qcbd_pbX]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  set X := (n + 1) * ((q + 1) * (K + 1)) with hX
  have h1 : 1 ≤ X := Nat.one_le_iff_ne_zero.2 (by positivity)
  clear_value X
  have a1 : n + 1 ≤ X := by
    rw [hX]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have a3 : q + 1 ≤ X := by
    rw [hX]
    exact (Nat.le_mul_of_pos_right _ (by positivity)).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have a2 : nSub + 1 ≤ 65 * X := by omega
  have h2 : (n + 1) * ((nSub + 1) * ((n + 1) * ((n + 1) * ((n + 1) * (q + 1))))) ≤
      128 * X ^ 6 := by
    calc (n + 1) * ((nSub + 1) * ((n + 1) * ((n + 1) * ((n + 1) * (q + 1)))))
        ≤ X * ((65 * X) * (X * (X * (X * X)))) :=
          Nat.mul_le_mul a1 (Nat.mul_le_mul a2 (Nat.mul_le_mul a1 (Nat.mul_le_mul a1
            (Nat.mul_le_mul a1 a3))))
      _ = 65 * X ^ 6 := by ring
      _ ≤ 128 * X ^ 6 := Nat.mul_le_mul_right _ (by norm_num)
  exact sr2pk_pow_le (a := 7) h2

/-- `n² ≤ 4 · 2^⌊2 log₂ n⌋`. -/
theorem sr2h2qcbd_exp2 (n : ℕ) : n * n ≤ 4 * srExpSizeExact n 2 := by
  have h : srExpSizeExact n 2 = 2 ^ (2 * Nat.log2 n) := by
    unfold srExpSizeExact srDyadicExpExact
    simp [mul_comm]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hl : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  rw [h]
  calc n * n ≤ 2 ^ (Nat.log2 n + 1) * 2 ^ (Nat.log2 n + 1) := Nat.mul_le_mul hl.le hl.le
    _ = 4 * 2 ^ (2 * Nat.log2 n) := by rw [← pow_add]; ring_nf

/-- **The time of the stage body is `≤ Kc · L^kk · n²`.** -/
theorem sr2h2qcbd_time_le (n L nSub nd NTb ST R0 CL kL CM kM CP kP rad : ℕ) (hn : 1 ≤ n)
    (hL : 1 ≤ L) (hnSub : nSub ≤ 64 * n) (hnd1 : 1 ≤ nd) (hsz : nd * (NTb + 1) ≤ L ^ 2 * n ^ 2)
    (hST : ST ≤ NTb) (hrad : rad ≤ R0) :
    CL * (n + nSub + 1) * L ^ kL + CM * (n * n + n + n + nSub + ST + 1) * L ^ kM +
        sr2lcmASelSteps nd rad (CP * (NTb + 1) * L ^ kP + 20) 2 + 100 ≤
      (66 * CL + 69 * CM + R0 * CP + 66 * R0 + 114) * L ^ (kL + kM + kP + 2) * (n * n) := by
  set Q := L ^ (kL + kM + kP + 2) with hQ
  have hQ1 : 1 ≤ Q := Nat.one_le_pow _ _ hL
  have hpL : L ^ kL ≤ Q := Nat.pow_le_pow_right hL (by omega)
  have hpM : L ^ (kM + 2) ≤ Q := Nat.pow_le_pow_right hL (by omega)
  have hpP : L ^ (kP + 2) ≤ Q := Nat.pow_le_pow_right hL (by omega)
  have hpM0 : L ^ kM ≤ L ^ (kM + 2) := Nat.pow_le_pow_right hL (by omega)
  have hpP0 : L ^ kP ≤ L ^ (kP + 2) := Nat.pow_le_pow_right hL (by omega)
  have hnn : n ≤ n * n := Nat.le_mul_of_pos_left _ hn
  have hL2 : 1 ≤ L ^ 2 := Nat.one_le_pow _ _ hL
  have hsz' : nd * (NTb + 1) ≤ L ^ 2 * (n * n) := by rw [← sq]; exact hsz
  have hnd : nd ≤ L ^ 2 * (n * n) := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hsz'
  have hNT : ST + 1 ≤ L ^ 2 * (n * n) := le_trans (by omega)
    (le_trans (Nat.le_mul_of_pos_left _ hnd1) hsz')
  -- T1
  have t1 : CL * (n + nSub + 1) * L ^ kL ≤ 66 * CL * Q * (n * n) := by
    have : n + nSub + 1 ≤ 66 * (n * n) := by nlinarith
    calc CL * (n + nSub + 1) * L ^ kL ≤ CL * (66 * (n * n)) * Q :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ this) hpL
      _ = 66 * CL * Q * (n * n) := by ring
  -- T2
  have t2 : CM * (n * n + n + n + nSub + ST + 1) * L ^ kM ≤ 69 * CM * Q * (n * n) := by
    have h1 : n * n + n + n + nSub + ST + 1 ≤ 69 * (L ^ 2 * (n * n)) := by nlinarith
    calc CM * (n * n + n + n + nSub + ST + 1) * L ^ kM
        ≤ CM * (69 * (L ^ 2 * (n * n))) * L ^ kM := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)
      _ = 69 * CM * (L ^ (kM + 2)) * (n * n) := by ring
      _ ≤ 69 * CM * Q * (n * n) := by gcongr
  -- T3
  have t3 : sr2lcmASelSteps nd rad (CP * (NTb + 1) * L ^ kP + 20) 2 ≤
      (R0 * CP + 66 * R0 + 14) * Q * (n * n) := by
    unfold sr2lcmASelSteps
    have e1 : nd * (rad * (CP * (NTb + 1) * L ^ kP + 20 + 2 + 44) + 8) + 6 ≤
        nd * (R0 * (CP * (NTb + 1) * L ^ kP + 66) + 8) + 6 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right
        (Nat.mul_le_mul hrad (by omega)) _)) _
    have e2 : nd * (R0 * (CP * (NTb + 1) * L ^ kP + 66) + 8) + 6 =
        R0 * CP * (nd * (NTb + 1)) * L ^ kP + (66 * R0 + 8) * nd + 6 := by ring
    have e3 : R0 * CP * (nd * (NTb + 1)) * L ^ kP ≤ R0 * CP * (L ^ 2 * (n * n)) * L ^ kP :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsz')
    have e4 : (66 * R0 + 8) * nd ≤ (66 * R0 + 8) * (L ^ 2 * (n * n)) := Nat.mul_le_mul_left _ hnd
    have e5 : R0 * CP * (L ^ 2 * (n * n)) * L ^ kP = R0 * CP * L ^ (kP + 2) * (n * n) := by ring
    have e6 : 6 ≤ 6 * (L ^ 2 * (n * n)) := by nlinarith
    have e7 : R0 * CP * L ^ (kP + 2) * (n * n) ≤ R0 * CP * Q * (n * n) := by gcongr
    have e8 : (66 * R0 + 8) * (L ^ 2 * (n * n)) ≤ (66 * R0 + 8) * Q * (n * n) := by
      have : L ^ 2 ≤ Q := le_trans (Nat.pow_le_pow_right hL (by omega)) hpP
      calc (66 * R0 + 8) * (L ^ 2 * (n * n)) = (66 * R0 + 8) * L ^ 2 * (n * n) := by ring
        _ ≤ (66 * R0 + 8) * Q * (n * n) := by gcongr
    have e9 : 6 * (L ^ 2 * (n * n)) ≤ 6 * Q * (n * n) := by
      have : L ^ 2 ≤ Q := le_trans (Nat.pow_le_pow_right hL (by omega)) hpP
      calc 6 * (L ^ 2 * (n * n)) = 6 * L ^ 2 * (n * n) := by ring
        _ ≤ 6 * Q * (n * n) := by gcongr
    calc _ ≤ _ := e1
      _ = _ := e2
      _ ≤ R0 * CP * Q * (n * n) + (66 * R0 + 8) * Q * (n * n) + 6 * Q * (n * n) := by
          have := e3.trans_eq e5 |>.trans e7
          omega
      _ = (R0 * CP + 66 * R0 + 14) * Q * (n * n) := by ring
  have t4 : 100 ≤ 100 * Q * (n * n) := by
    have : 1 ≤ Q * (n * n) := Nat.one_le_iff_ne_zero.2 (by positivity)
    nlinarith
  calc _ ≤ 66 * CL * Q * (n * n) + 69 * CM * Q * (n * n) +
        (R0 * CP + 66 * R0 + 14) * Q * (n * n) + 100 * Q * (n * n) := by omega
    _ = _ := by ring

end APSPResearch.Modular.SharedRows

end
end
